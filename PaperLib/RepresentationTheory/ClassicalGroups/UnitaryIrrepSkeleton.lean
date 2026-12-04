/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.Koike
public import PaperLib.RepresentationTheory.ClassicalGroups.RationalPieri
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryWeylIntegration
public import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin
public import Mathlib.Data.Finsupp.Defs
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Dimension
import TauCeti.RepresentationTheory.Compact.Character.Basic
import TauCeti.RepresentationTheory.Compact.Intertwiner.Dimension
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.RepresentationTheory.Continuous.Unitary.Equivalence

/-!
# Irreducible Unitary Skeleton of `U(N)`, Composite Weights, and the Wilson Action

This module constructs an explicit skeleton of the unitary dual of the compact unitary group
$U(N)$ indexed by integer dominant weights $\lambda \in X^+(T_N)$, establishes the canonical
bijection between dominant weights and equivalence classes of irreducible unitary representations,
develops the positive/negative partition decomposition of dominant weights, identifies the
trivial, fundamental, and contragredient weights, and proves unconditional absolute character
summability for the Wilson action $\exp(t\,\mathrm{Re}\,\mathrm{tr}\,U)$ via the rational Pieri
rules under standard Lean axioms.

## Main declarations

* **Unitary dual skeleton of `U(N)`**:
  `UnitaryRep.unitaryWeylIrrepModel`, `UnitaryRep.unitaryWeylIrrepModel_dim`,
  `UnitaryRep.character_unitaryWeylIrrepModel`, `UnitaryRep.isIrrepSkeleton_unitaryWeylIrrepModel`,
  `UnitaryRep.dominantWeightEquivIrrepClass`,
  `UnitaryRep.character_model_dominantWeightEquivIrrepClass`,
  `UnitaryRep.dim_model_dominantWeightEquivIrrepClass`.
* **Positive and negative partition decomposition**:
  `UnitaryRep.posPart`, `UnitaryRep.negPart`, `UnitaryRep.rowLen_posPart`,
  `UnitaryRep.rowLen_negPart`, `UnitaryRep.posPart_colLen_add_negPart_colLen_le`,
  `UnitaryRep.composite_posPart_negPart`, `UnitaryRep.posPart_composite`,
  `UnitaryRep.negPart_composite`.
* **Trivial, fundamental, and contragredient dominant weights**:
  `UnitaryRep.unitaryWeylChar_one`,
  `UnitaryRep.trivialWeight`, `UnitaryRep.unitaryWeylChar_trivialWeight`,
  `UnitaryRep.weylDimension_trivialWeight`, `UnitaryRep.fundamentalWeight`,
  `UnitaryRep.unitaryWeylChar_fundamentalWeight`, `UnitaryRep.weylDimension_fundamentalWeight`,
  `UnitaryRep.contragredientWeight`, `UnitaryRep.unitaryWeylChar_contragredientWeight`,
  `UnitaryRep.weylDimension_contragredientWeight`.
* **Wilson action and unconditional Pieri character summability**:
  `UnitaryRep.wilsonAction`, `UnitaryRep.wilsonAction_apply`,
  `UnitaryRep.wilsonAction_eq_ofReal_exp`, `UnitaryRep.wilsonAction_eq_exp_half_trace_add_inv`,
  `UnitaryRep.isClassFunction_wilsonAction`, `UnitaryRep.norm_trace_unitary_le`,
  `UnitaryRep.wilsonStepCount`, `UnitaryRep.trace_add_trace_inv_pow_eq_sum_wilsonStepCount`,
  `UnitaryRep.sum_wilsonStepCount_mul_weylDimension`,
  `UnitaryRep.characterFourierCoeff_wilsonAction_eq_tsum`,
  `UnitaryRep.summable_dim_mul_norm_characterFourierCoeff_wilsonAction`,
  `UnitaryRep.characterFourierCoeff_wilsonAction_re_nonneg`,
  `UnitaryRep.tsum_dim_mul_norm_characterFourierCoeff_wilsonAction_le`.
* **Non-vacuity witnesses**: `UnitaryRep.posPart_negPart_two_witness`,
  `UnitaryRep.wilsonAction_two_one_witness`, `UnitaryRep.unitaryWeylIrrepModel_two_witness`.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal InnerProductSpace Matrix

namespace UnitaryRep

/-! ### Irreducible unitary models and skeleton for `U(N)` -/

section UnitarySkeleton

private noncomputable def unitaryWeylEquiv (N : ℕ) (l : TauCeti.DominantWeight N) :
    let _ : AddCommGroup ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
      inferInstance
    let hl := TauCeti.isRationalRep_rationalWeylRep N l
    let _ : Module.Finite ℂ ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
      hl.finite
    EuclideanSpace ℂ
        (Fin (Module.finrank ℂ ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule)) ≃L[ℂ]
      EuclideanSpace ℂ
        (Fin (Module.finrank ℂ ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule)) :=
  let _ : AddCommGroup ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
    inferInstance
  let hl := TauCeti.isRationalRep_rationalWeylRep N l
  let _ : Module.Finite ℂ ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
    hl.finite
  ((TauCeti.rationalToUnitaryContRep hl).exists_isUnitary_congr
    (TauCeti.continuous_rationalToUnitaryContRep hl)).choose

private theorem isUnitary_unitaryWeylEquiv (N : ℕ) (l : TauCeti.DominantWeight N) :
    let _ : AddCommGroup ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
      inferInstance
    let hl := TauCeti.isRationalRep_rationalWeylRep N l
    let _ : Module.Finite ℂ ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
      hl.finite
    ContRepresentation.IsUnitary
      (ContinuousLinearEquiv.congr (unitaryWeylEquiv N l)
        (TauCeti.rationalToUnitaryContRep hl)) := by
  let _ : AddCommGroup ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
    inferInstance
  let hl := TauCeti.isRationalRep_rationalWeylRep N l
  let _ : Module.Finite ℂ ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
    hl.finite
  exact ((TauCeti.rationalToUnitaryContRep hl).exists_isUnitary_congr
    (TauCeti.continuous_rationalToUnitaryContRep hl)).choose_spec

/-- Explicit irreducible unitary model of `U(N)` attached to a dominant weight `l`, obtained by
unitarizing `TauCeti.rationalToUnitaryContRep` on the rational Weyl module of highest weight `l`. -/
noncomputable def unitaryWeylIrrepModel (N : ℕ) (l : TauCeti.DominantWeight N) :
    TauCeti.IrrepModel ℂ (Matrix.unitaryGroup (Fin N) ℂ) :=
  let _ : AddCommGroup ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
    inferInstance
  let hl := TauCeti.isRationalRep_rationalWeylRep N l
  let _ : Module.Finite ℂ ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
    hl.finite
  let π₀ := TauCeti.rationalToUnitaryContRep hl
  let hπ₀ := TauCeti.continuous_rationalToUnitaryContRep hl
  let e := unitaryWeylEquiv N l
  { dim := Module.finrank ℂ ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule
    rep := ContinuousLinearEquiv.congr e π₀
    continuous_rep := ContinuousLinearEquiv.continuous_congr e hπ₀
    isUnitary := isUnitary_unitaryWeylEquiv N l
    isIrreducible := by
      have hirr := TauCeti.isIrreducible_rationalToUnitaryContRep hl
      refine Representation.isIrreducible_of_linearEquiv e.toLinearEquiv (fun U x ↦ ?_) hirr
      simp [ContRepresentation.toMonoidHom_apply, π₀] }

/-- The dimension of `UnitaryRep.unitaryWeylIrrepModel N l` equals the Weyl dimension
`TauCeti.weylDimension l`. -/
@[simp]
theorem unitaryWeylIrrepModel_dim (N : ℕ) (l : TauCeti.DominantWeight N) :
    (unitaryWeylIrrepModel N l).dim = TauCeti.weylDimension l :=
  TauCeti.finrank_rationalWeylFDRep ℂ N l

/-- The character of `UnitaryRep.unitaryWeylIrrepModel N l` equals the rational Weyl character
`TauCeti.unitaryWeylChar N l`. -/
@[simp]
theorem character_unitaryWeylIrrepModel (N : ℕ) (l : TauCeti.DominantWeight N) :
    ContRepresentation.character (unitaryWeylIrrepModel N l).rep
      (unitaryWeylIrrepModel N l).continuous_rep = TauCeti.unitaryWeylChar N l := by
  ext U
  let _ : AddCommGroup ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
    inferInstance
  let hl := TauCeti.isRationalRep_rationalWeylRep N l
  let _ : Module.Finite ℂ ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
    hl.finite
  let π₀ := TauCeti.rationalToUnitaryContRep hl
  let e := unitaryWeylEquiv N l
  rw [ContRepresentation.character_apply, TauCeti.unitaryWeylChar_apply,
    ← TauCeti.character_rationalToUnitaryContRep hl U, ContRepresentation.character_apply]
  change LinearMap.trace ℂ _ (ContinuousLinearEquiv.congr e π₀ U).toLinearMap =
    LinearMap.trace ℂ _ (π₀ U).toLinearMap
  have hU : (ContinuousLinearEquiv.congr e π₀ U).toLinearMap =
      e.toLinearEquiv.conj (π₀ U).toLinearMap :=
    LinearMap.ext fun x ↦ by simp [LinearEquiv.conj_apply]
  rw [hU]
  exact LinearMap.trace_conj' (π₀ U).toLinearMap e.toLinearEquiv

private theorem inner_characterLp_unitaryWeylCharSpan_eq_zero {N n : ℕ}
    {π : ContRepresentation ℂ (Matrix.unitaryGroup (Fin N) ℂ) (EuclideanSpace ℂ (Fin n))}
    (hπ : Continuous π) (hirr : π.toRepresentation.IsIrreducible)
    (hnone : ∀ l : TauCeti.DominantWeight N,
      IsEmpty (ContRepresentation.Equiv π (unitaryWeylIrrepModel N l).rep))
    {f : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)} (hf : f ∈ TauCeti.unitaryWeylCharSpan N) :
    ⟪ContRepresentation.characterLp π hπ,
      ContinuousMap.toLp 2 (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) ℂ f⟫_ℂ = 0 := by
  rw [TauCeti.unitaryWeylCharSpan_def] at hf
  refine Submodule.span_induction (p := fun g _ ↦
    ⟪ContRepresentation.characterLp π hπ,
      ContinuousMap.toLp 2 (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) ℂ g⟫_ℂ = 0)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨l, rfl⟩
    dsimp only
    rw [← character_unitaryWeylIrrepModel N l, ← ContRepresentation.characterLp_def]
    refine ContRepresentation.character_orthonormal_distinct π hπ
      (unitaryWeylIrrepModel N l).rep (unitaryWeylIrrepModel N l).continuous_rep fun T ↦ ?_
    have hne : IsEmpty (ContRepresentation.Equiv (unitaryWeylIrrepModel N l).rep π) :=
      ⟨fun φ ↦ (hnone l).false φ.symm⟩
    rw [ContRepresentation.eq_zero_of_isEmpty_equiv
      (unitaryWeylIrrepModel N l).isIrreducible hirr hne T]
    rfl
  · simp
  · intro x y _ _ hx hy
    rw [map_add, inner_add_right, hx, hy, add_zero]
  · intro c x _ hx
    rw [map_smul, inner_smul_right, hx, mul_zero]

/-- **Skeleton of the unitary dual of `U(N)`**: the family `UnitaryRep.unitaryWeylIrrepModel N`
indexed by `TauCeti.DominantWeight N` is a complete pairwise inequivalent skeleton of irreducible
unitary representations of `U(N)`. -/
theorem isIrrepSkeleton_unitaryWeylIrrepModel (N : ℕ) :
    TauCeti.IsIrrepSkeleton (unitaryWeylIrrepModel N) where
  pairwise_isEmpty_equiv l m hlm := by
    let _ : AddCommGroup ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
      inferInstance
    let _ : AddCommGroup ↥(TauCeti.weylModuleOfShape ℂ N m.detShiftShape).toSubmodule :=
      inferInstance
    let hl := TauCeti.isRationalRep_rationalWeylRep N l
    let hm := TauCeti.isRationalRep_rationalWeylRep N m
    let _ : Module.Finite ℂ ↥(TauCeti.weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
      hl.finite
    let _ : Module.Finite ℂ ↥(TauCeti.weylModuleOfShape ℂ N m.detShiftShape).toSubmodule :=
      hm.finite
    refine ⟨fun φ ↦ (TauCeti.isEmpty_equiv_rationalToUnitaryContRep_of_ne hlm).false ?_⟩
    exact (((TauCeti.rationalToUnitaryContRep hl).congrEquiv (unitaryWeylEquiv N l)).trans φ).trans
      ((TauCeti.rationalToUnitaryContRep hm).congrEquiv (unitaryWeylEquiv N m)).symm
  exists_congr_eq n π hπ hu hirr := by
    have hex : ∃ l : TauCeti.DominantWeight N,
        Nonempty (ContRepresentation.Equiv π (unitaryWeylIrrepModel N l).rep) := by
      by_contra hnone
      push Not at hnone
      let L : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) → ℂ := fun f ↦
        ⟪ContRepresentation.characterLp π hπ,
          ContinuousMap.toLp 2 (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) ℂ f⟫_ℂ
      have hL_cont : Continuous L :=
        continuous_const.inner
          (ContinuousMap.toLp 2 (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) ℂ).continuous
      have hsub : (TauCeti.unitaryWeylCharSpan N : Set C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)) ⊆
          L ⁻¹' {0} :=
        fun f hf ↦ inner_characterLp_unitaryWeylCharSpan_eq_zero hπ hirr hnone hf
      have hcl : closure (TauCeti.unitaryWeylCharSpan N : Set C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)) ⊆
          L ⁻¹' {0} :=
        closure_minimal hsub (isClosed_singleton.preimage hL_cont)
      have hmem : ContRepresentation.character π hπ ∈
          closure (TauCeti.unitaryWeylCharSpan N : Set C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)) := by
        have hcl_eq :
            closure (TauCeti.unitaryWeylCharSpan N : Set C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)) =
              (TauCeti.classFunctionSubmodule ℂ (Matrix.unitaryGroup (Fin N) ℂ) ℂ :
                Set C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)) :=
          congrArg SetLike.coe
            (TauCeti.topologicalClosure_span_unitaryWeylChar_eq_classFunctionSubmodule N)
        rw [hcl_eq]
        exact (TauCeti.mem_classFunctionSubmodule_iff).mpr
          (ContRepresentation.isClassFunction_character π hπ)
      have hzero : ⟪ContRepresentation.characterLp π hπ,
          ContRepresentation.characterLp π hπ⟫_ℂ = 0 := by
        have h0 : L (ContRepresentation.character π hπ) = 0 := hcl hmem
        simpa only [L, ← ContRepresentation.characterLp_def] using h0
      have hone : ⟪ContRepresentation.characterLp π hπ,
          ContRepresentation.characterLp π hπ⟫_ℂ = 1 :=
        ContRepresentation.character_orthonormal_self π hπ hirr
      exact one_ne_zero (hone.symm.trans hzero)
    obtain ⟨l, ⟨φ⟩⟩ := hex
    obtain ⟨e, he⟩ := ContRepresentation.exists_linearIsometryEquiv_congr_eq
      hu (unitaryWeylIrrepModel N l).isUnitary hirr φ
    exact ⟨l, e, he⟩

/-- **Canonical equivalence `DominantWeight N ≃ IrrepClass ℂ (U(N))`**: highest weights classify
the equivalence classes of finite-dimensional irreducible unitary representations of `U(N)`. -/
noncomputable def dominantWeightEquivIrrepClass (N : ℕ) :
    TauCeti.DominantWeight N ≃ TauCeti.IrrepClass ℂ (Matrix.unitaryGroup (Fin N) ℂ) where
  toFun l :=
    ((TauCeti.isIrrepSkeleton_model ℂ (Matrix.unitaryGroup (Fin N) ℂ)).exists_congr_eq
      (unitaryWeylIrrepModel N l).dim (unitaryWeylIrrepModel N l).rep
      (unitaryWeylIrrepModel N l).continuous_rep (unitaryWeylIrrepModel N l).isUnitary
      (unitaryWeylIrrepModel N l).isIrreducible).choose
  invFun c :=
    ((isIrrepSkeleton_unitaryWeylIrrepModel N).exists_congr_eq
      (TauCeti.IrrepClass.model c).dim (TauCeti.IrrepClass.model c).rep
      (TauCeti.IrrepClass.model c).continuous_rep (TauCeti.IrrepClass.model c).isUnitary
      (TauCeti.IrrepClass.model c).isIrreducible).choose
  left_inv l := by
    set h₁ := (TauCeti.isIrrepSkeleton_model ℂ (Matrix.unitaryGroup (Fin N) ℂ)).exists_congr_eq
      (unitaryWeylIrrepModel N l).dim (unitaryWeylIrrepModel N l).rep
      (unitaryWeylIrrepModel N l).continuous_rep (unitaryWeylIrrepModel N l).isUnitary
      (unitaryWeylIrrepModel N l).isIrreducible
    set c := h₁.choose
    set h₂ := (isIrrepSkeleton_unitaryWeylIrrepModel N).exists_congr_eq
      (TauCeti.IrrepClass.model c).dim (TauCeti.IrrepClass.model c).rep
      (TauCeti.IrrepClass.model c).continuous_rep (TauCeti.IrrepClass.model c).isUnitary
      (TauCeti.IrrepClass.model c).isIrreducible
    obtain ⟨e₁, he₁⟩ := h₁.choose_spec
    obtain ⟨e₂, he₂⟩ := h₂.choose_spec
    by_contra hne
    have eq₁ : Nonempty ((unitaryWeylIrrepModel N l).rep.Equiv
        (TauCeti.IrrepClass.model c).rep) := by
      rw [← he₁]
      exact ⟨(unitaryWeylIrrepModel N l).rep.congrEquiv e₁.toContinuousLinearEquiv⟩
    have eq₂ : Nonempty ((TauCeti.IrrepClass.model c).rep.Equiv
        (unitaryWeylIrrepModel N h₂.choose).rep) := by
      rw [← he₂]
      exact ⟨(TauCeti.IrrepClass.model c).rep.congrEquiv e₂.toContinuousLinearEquiv⟩
    exact ((isIrrepSkeleton_unitaryWeylIrrepModel N).pairwise_isEmpty_equiv (Ne.symm hne)).false
      (eq₁.some.trans eq₂.some)
  right_inv c := by
    set h₁ := (isIrrepSkeleton_unitaryWeylIrrepModel N).exists_congr_eq
      (TauCeti.IrrepClass.model c).dim (TauCeti.IrrepClass.model c).rep
      (TauCeti.IrrepClass.model c).continuous_rep (TauCeti.IrrepClass.model c).isUnitary
      (TauCeti.IrrepClass.model c).isIrreducible
    set l := h₁.choose
    set h₂ := (TauCeti.isIrrepSkeleton_model ℂ (Matrix.unitaryGroup (Fin N) ℂ)).exists_congr_eq
      (unitaryWeylIrrepModel N l).dim (unitaryWeylIrrepModel N l).rep
      (unitaryWeylIrrepModel N l).continuous_rep (unitaryWeylIrrepModel N l).isUnitary
      (unitaryWeylIrrepModel N l).isIrreducible
    obtain ⟨e₁, he₁⟩ := h₁.choose_spec
    obtain ⟨e₂, he₂⟩ := h₂.choose_spec
    by_contra hne
    have eq₁ : Nonempty ((TauCeti.IrrepClass.model c).rep.Equiv
        (unitaryWeylIrrepModel N l).rep) := by
      rw [← he₁]
      exact ⟨(TauCeti.IrrepClass.model c).rep.congrEquiv e₁.toContinuousLinearEquiv⟩
    have eq₂ : Nonempty ((unitaryWeylIrrepModel N l).rep.Equiv
        (TauCeti.IrrepClass.model h₂.choose).rep) := by
      rw [← he₂]
      exact ⟨(unitaryWeylIrrepModel N l).rep.congrEquiv e₂.toContinuousLinearEquiv⟩
    exact ((TauCeti.isIrrepSkeleton_model ℂ (Matrix.unitaryGroup (Fin N) ℂ)).pairwise_isEmpty_equiv
      (Ne.symm hne)).false (eq₁.some.trans eq₂.some)

/-- Under `UnitaryRep.dominantWeightEquivIrrepClass N`, the chosen representative model of `l` has
character equal to `TauCeti.unitaryWeylChar N l`. -/
@[simp]
theorem character_model_dominantWeightEquivIrrepClass (N : ℕ) (l : TauCeti.DominantWeight N) :
    ContRepresentation.character
        (TauCeti.IrrepClass.model (dominantWeightEquivIrrepClass N l)).rep
        (TauCeti.IrrepClass.model (dominantWeightEquivIrrepClass N l)).continuous_rep =
      TauCeti.unitaryWeylChar N l := by
  set h₁ := (TauCeti.isIrrepSkeleton_model ℂ (Matrix.unitaryGroup (Fin N) ℂ)).exists_congr_eq
    (unitaryWeylIrrepModel N l).dim (unitaryWeylIrrepModel N l).rep
    (unitaryWeylIrrepModel N l).continuous_rep (unitaryWeylIrrepModel N l).isUnitary
    (unitaryWeylIrrepModel N l).isIrreducible
  obtain ⟨e, he⟩ := h₁.choose_spec
  have heq : Nonempty ((unitaryWeylIrrepModel N l).rep.Equiv
      (TauCeti.IrrepClass.model (dominantWeightEquivIrrepClass N l)).rep) := by
    change Nonempty ((unitaryWeylIrrepModel N l).rep.Equiv (TauCeti.IrrepClass.model h₁.choose).rep)
    rw [← he]
    exact ⟨(unitaryWeylIrrepModel N l).rep.congrEquiv e.toContinuousLinearEquiv⟩
  ext U
  rw [← character_unitaryWeylIrrepModel N l]
  rw [congrFun (ContRepresentation.coe_character _ _) U,
    congrFun (ContRepresentation.coe_character _ _) U]
  exact (congrFun (Representation.char_iso
    (ContRepresentation.nonempty_equiv_iff.mp heq).some) U).symm

/-- Under `UnitaryRep.dominantWeightEquivIrrepClass N`, the chosen representative model of `l` has
dimension equal to `TauCeti.weylDimension l`. -/
@[simp]
theorem dim_model_dominantWeightEquivIrrepClass (N : ℕ) (l : TauCeti.DominantWeight N) :
    (TauCeti.IrrepClass.model (dominantWeightEquivIrrepClass N l)).dim =
      TauCeti.weylDimension l := by
  set h₁ := (TauCeti.isIrrepSkeleton_model ℂ (Matrix.unitaryGroup (Fin N) ℂ)).exists_congr_eq
    (unitaryWeylIrrepModel N l).dim (unitaryWeylIrrepModel N l).rep
    (unitaryWeylIrrepModel N l).continuous_rep (unitaryWeylIrrepModel N l).isUnitary
    (unitaryWeylIrrepModel N l).isIrreducible
  obtain ⟨e, _⟩ := h₁.choose_spec
  have hfin := e.toLinearEquiv.finrank_eq
  simpa [dominantWeightEquivIrrepClass, unitaryWeylIrrepModel_dim] using hfin.symm

end UnitarySkeleton

/-! ### Positive and negative partition decomposition of dominant weights -/

section CompositeDecomposition

/-- The positive-part Young diagram of a dominant weight `l : TauCeti.DominantWeight N`, whose
`i`-th row has length `max(l_i, 0)`. -/
def posPart {N : ℕ} (l : TauCeti.DominantWeight N) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin N ↦ (l.1 i).toNat)
    (fun _ _ h ↦ Int.toNat_le_toNat (l.2 h))

/-- Definitional unfolding of `UnitaryRep.posPart`. -/
theorem posPart_def {N : ℕ} (l : TauCeti.DominantWeight N) :
    posPart l = YoungDiagram.ofRowLensFin (fun i : Fin N ↦ (l.1 i).toNat)
      (fun _ _ h ↦ Int.toNat_le_toNat (l.2 h)) := by
  rfl

/-- The negative-part Young diagram of a dominant weight `l : TauCeti.DominantWeight N`, whose
`i`-th row has length `max(-l_{N - 1 - i}, 0)`. -/
def negPart {N : ℕ} (l : TauCeti.DominantWeight N) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin N ↦ (-l.1 (Fin.rev i)).toNat)
    (fun _ _ h ↦ Int.toNat_le_toNat (neg_le_neg (l.2 (Fin.rev_le_rev.mpr h))))

/-- Definitional unfolding of `UnitaryRep.negPart`. -/
theorem negPart_def {N : ℕ} (l : TauCeti.DominantWeight N) :
    negPart l = YoungDiagram.ofRowLensFin (fun i : Fin N ↦ (-l.1 (Fin.rev i)).toNat)
      (fun _ _ h ↦ Int.toNat_le_toNat (neg_le_neg (l.2 (Fin.rev_le_rev.mpr h)))) := by
  rfl

/-- Row lengths of `UnitaryRep.posPart l` within `Fin N`. -/
@[simp]
theorem rowLen_posPart {N : ℕ} (l : TauCeti.DominantWeight N) (i : Fin N) :
    (posPart l).rowLen i = (l.1 i).toNat :=
  YoungDiagram.rowLen_ofRowLensFin _ _ i

/-- Rows of `UnitaryRep.posPart l` beyond `N` are empty. -/
@[simp]
theorem rowLen_posPart_eq_zero {N : ℕ} (l : TauCeti.DominantWeight N) {i : ℕ} (hi : N ≤ i) :
    (posPart l).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- Row lengths of `UnitaryRep.negPart l` within `Fin N`. -/
@[simp]
theorem rowLen_negPart {N : ℕ} (l : TauCeti.DominantWeight N) (i : Fin N) :
    (negPart l).rowLen i = (-l.1 (Fin.rev i)).toNat :=
  YoungDiagram.rowLen_ofRowLensFin _ _ i

/-- Rows of `UnitaryRep.negPart l` beyond `N` are empty. -/
@[simp]
theorem rowLen_negPart_eq_zero {N : ℕ} (l : TauCeti.DominantWeight N) {i : ℕ} (hi : N ≤ i) :
    (negPart l).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- The positive and negative parts of a dominant weight `l : TauCeti.DominantWeight N` have
combined number of rows at most `N`. -/
theorem posPart_colLen_add_negPart_colLen_le {N : ℕ} (l : TauCeti.DominantWeight N) :
    (posPart l).colLen 0 + (negPart l).colLen 0 ≤ N := by
  have hpos_le : (posPart l).colLen 0 ≤ N := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hneg_le : (negPart l).colLen 0 ≤ N := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  by_contra hgt
  push Not at hgt
  have hpos_pos : 0 < (posPart l).colLen 0 := by omega
  have hneg_pos : 0 < (negPart l).colLen 0 := by omega
  let a : Fin N := ⟨(posPart l).colLen 0 - 1, by omega⟩
  let b : Fin N := ⟨(negPart l).colLen 0 - 1, by omega⟩
  have ha_mem : ((a : ℕ), 0) ∈ posPart l :=
    YoungDiagram.mem_iff_lt_colLen.mpr (by dsimp [a]; omega)
  have hb_mem : ((b : ℕ), 0) ∈ negPart l :=
    YoungDiagram.mem_iff_lt_colLen.mpr (by dsimp [b]; omega)
  have ha_pos : 0 < (posPart l).rowLen a := YoungDiagram.mem_iff_lt_rowLen.mp ha_mem
  have hb_pos : 0 < (negPart l).rowLen b := YoungDiagram.mem_iff_lt_rowLen.mp hb_mem
  rw [rowLen_posPart] at ha_pos
  rw [rowLen_negPart] at hb_pos
  have hle : Fin.rev b ≤ a := by
    rw [Fin.le_def, Fin.val_rev]
    dsimp [a, b]
    omega
  have hanti := l.2 hle
  omega

/-- Every dominant weight `l` is the zero-shift composite weight of its positive and negative
parts. -/
theorem composite_posPart_negPart {N : ℕ} (l : TauCeti.DominantWeight N) :
    TauCeti.DominantWeight.composite N (posPart l) (negPart l) 0
      (posPart_colLen_add_negPart_colLen_le l) = l := by
  ext i
  rw [TauCeti.DominantWeight.composite_apply_eq_add_sub, add_zero, rowLen_posPart]
  have hrev : N - 1 - (i : ℕ) = (Fin.rev i : ℕ) := by
    rw [Fin.val_rev]; have := i.isLt; omega
  rw [hrev, rowLen_negPart, Fin.rev_rev]
  omega

/-- Taking the positive part of a zero-shift composite weight recovers the first diagram. -/
theorem posPart_composite {N : ℕ} (α β : YoungDiagram) (hN : α.colLen 0 + β.colLen 0 ≤ N) :
    posPart (TauCeti.DominantWeight.composite N α β 0 hN) = α := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < N
  · change (posPart (TauCeti.DominantWeight.composite N α β 0 hN)).rowLen (⟨i, hi⟩ : Fin N) =
      α.rowLen i
    rw [rowLen_posPart, TauCeti.DominantWeight.composite_apply]
    dsimp only
    split_ifs with h1 h2
    · omega
    · rw [α.rowLen_eq_zero_of_colLen_le (not_lt.mp h1)]; simp
    · rw [α.rowLen_eq_zero_of_colLen_le (by omega)]; omega
  · rw [rowLen_posPart_eq_zero _ (not_lt.mp hi), α.rowLen_eq_zero_of_colLen_le (by omega)]

/-- Taking the negative part of a zero-shift composite weight recovers the second diagram. -/
theorem negPart_composite {N : ℕ} (α β : YoungDiagram) (hN : α.colLen 0 + β.colLen 0 ≤ N) :
    negPart (TauCeti.DominantWeight.composite N α β 0 hN) = β := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < N
  · change (negPart (TauCeti.DominantWeight.composite N α β 0 hN)).rowLen (⟨i, hi⟩ : Fin N) =
      β.rowLen i
    rw [rowLen_negPart, TauCeti.DominantWeight.composite_apply]
    have hval : (Fin.rev (⟨i, hi⟩ : Fin N) : ℕ) = N - 1 - i := by
      rw [Fin.val_rev]; dsimp only; omega
    rw [hval]
    split_ifs with h1 h2
    · have hβ : β.colLen 0 ≤ i := by omega
      rw [β.rowLen_eq_zero_of_colLen_le hβ]
      omega
    · have hβ : β.colLen 0 ≤ i := by omega
      rw [β.rowLen_eq_zero_of_colLen_le hβ]
      simp
    · have hsub : N - 1 - (N - 1 - i) = i := by omega
      rw [hsub]
      omega
  · rw [rowLen_negPart_eq_zero _ (not_lt.mp hi), β.rowLen_eq_zero_of_colLen_le (by omega)]

end CompositeDecomposition

/-! ### Trivial, fundamental, and contragredient dominant weights -/

section BasicWeights

/-- The zero dominant weight `(0, …, 0)` of `U(N)`, corresponding to the trivial one-dimensional
representation. -/
def trivialWeight (N : ℕ) : TauCeti.DominantWeight N :=
  ⟨0, antitone_const⟩

/-- Coordinate evaluation of `UnitaryRep.trivialWeight`. -/
@[simp]
theorem trivialWeight_apply (N : ℕ) (i : Fin N) : (trivialWeight N).1 i = 0 := by
  rfl

/-- Evaluating a rational Weyl character at the identity matrix yields its Weyl dimension. -/
theorem unitaryWeylChar_one (N : ℕ) (l : TauCeti.DominantWeight N) :
    TauCeti.unitaryWeylChar N l 1 = (TauCeti.weylDimension l : ℂ) := by
  rw [TauCeti.unitaryWeylChar_apply, map_one, Representation.char_one,
    TauCeti.finrank_rationalWeylFDRep]

/-- The rational Weyl character of the trivial weight is identically `1`. -/
theorem unitaryWeylChar_trivialWeight (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    TauCeti.unitaryWeylChar N (trivialWeight N) U = 1 :=
  TauCeti.unitaryWeylChar_eq_one_of_zero rfl U

/-- The Weyl dimension of the trivial weight is `1`. -/
@[simp]
theorem weylDimension_trivialWeight (N : ℕ) :
    TauCeti.weylDimension (trivialWeight N) = 1 := by
  have h := unitaryWeylChar_one N (trivialWeight N)
  rw [unitaryWeylChar_trivialWeight] at h
  exact_mod_cast h.symm

/-- The fundamental dominant weight `(1, 0, …, 0)` of `U(N)` for `0 < N`, corresponding to the
defining `N`-dimensional representation. -/
def fundamentalWeight (N : ℕ) (_hN : 0 < N) : TauCeti.DominantWeight N :=
  ⟨fun i : Fin N ↦ if i.1 = 0 then 1 else 0, fun i j hij ↦ by
    dsimp only
    have hij' : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
    split_ifs <;> omega⟩

/-- Coordinate evaluation of `UnitaryRep.fundamentalWeight`. -/
@[simp]
theorem fundamentalWeight_apply (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (fundamentalWeight N hN).1 i = if i.1 = 0 then 1 else 0 := by
  rfl

private theorem upperCovers_trivialWeight (N : ℕ) (hN : 0 < N) :
    (trivialWeight N).upperCovers = {fundamentalWeight N hN} := by
  ext μ
  rw [TauCeti.DominantWeight.mem_upperCovers, Finset.mem_singleton,
    TauCeti.DominantWeight.covers_iff]
  constructor
  · rintro ⟨i, hi, hne⟩
    have hi0 : i.1 = 0 := by
      by_contra hne0
      let z : Fin N := ⟨0, hN⟩
      have hlt : z < i := Fin.lt_def.mpr (Nat.pos_of_ne_zero hne0)
      have hanti := μ.2 hlt.le
      have hμz : μ.1 z = 0 := hne z hlt.ne
      have hμi : μ.1 i = 1 := by simpa using hi
      omega
    ext j
    rw [fundamentalWeight_apply]
    by_cases hj : j = i
    · subst hj; simpa [hi0] using hi
    · have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext (h.trans hi0.symm))
      simpa [hj0] using hne j hj
  · rintro rfl
    refine ⟨⟨0, hN⟩, by simp, fun j hj ↦ ?_⟩
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj0]

/-- The rational Weyl character of the fundamental weight is the matrix trace
`U ↦ tr(U)`. -/
theorem unitaryWeylChar_fundamentalWeight (N : ℕ) (hN : 0 < N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    TauCeti.unitaryWeylChar N (fundamentalWeight N hN) U =
      (U : Matrix (Fin N) (Fin N) ℂ).trace := by
  have h := TauCeti.trace_mul_unitaryWeylChar N (trivialWeight N) U
  rw [unitaryWeylChar_trivialWeight, mul_one, upperCovers_trivialWeight N hN,
    Finset.sum_singleton] at h
  exact h.symm

/-- The Weyl dimension of the fundamental weight is `N`. -/
@[simp]
theorem weylDimension_fundamentalWeight (N : ℕ) (hN : 0 < N) :
    TauCeti.weylDimension (fundamentalWeight N hN) = N := by
  have h := unitaryWeylChar_one N (fundamentalWeight N hN)
  rw [unitaryWeylChar_fundamentalWeight] at h
  simp only [Submonoid.coe_one, Matrix.trace_one, Fintype.card_fin] at h
  exact_mod_cast h.symm

/-- The contragredient (anti-fundamental) dominant weight `(0, …, 0, -1)` of `U(N)` for `0 < N`,
defined as the dual of `UnitaryRep.fundamentalWeight`. -/
def contragredientWeight (N : ℕ) (hN : 0 < N) : TauCeti.DominantWeight N :=
  (fundamentalWeight N hN).dual

/-- Definitional unfolding of `UnitaryRep.contragredientWeight`. -/
theorem contragredientWeight_def (N : ℕ) (hN : 0 < N) :
    contragredientWeight N hN = (fundamentalWeight N hN).dual := by
  rfl

/-- The rational Weyl character of the contragredient weight is the inverse matrix trace
`U ↦ tr(U⁻¹)`. -/
theorem unitaryWeylChar_contragredientWeight (N : ℕ) (hN : 0 < N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    TauCeti.unitaryWeylChar N (contragredientWeight N hN) U =
      ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace := by
  rw [contragredientWeight_def, TauCeti.unitaryWeylChar_dual,
    unitaryWeylChar_fundamentalWeight]

/-- The Weyl dimension of the contragredient weight is `N`. -/
@[simp]
theorem weylDimension_contragredientWeight (N : ℕ) (hN : 0 < N) :
    TauCeti.weylDimension (contragredientWeight N hN) = N := by
  rw [contragredientWeight_def, TauCeti.weylDimension_dual, weylDimension_fundamentalWeight]

end BasicWeights

/-! ### Wilson action on `U(N)` and unconditional absolute character summability -/

section WilsonAction

private theorem continuous_finset_sum_complex {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : X ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (continuous_const : Continuous fun _ : X ↦ (0 : ℂ))
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_trace_unitary (N : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      (U : Matrix (Fin N) (Fin N) ℂ).trace) := by
  change Continuous fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
    ∑ i : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) i i
  exact continuous_finset_sum_complex _ fun i _ ↦
    (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)

/-- The **Wilson action** (plaquette Boltzmann weight) on `U(N)` at real coupling `t`:
`U ↦ exp(t · Re(tr U))`. -/
noncomputable def wilsonAction (N : ℕ) (t : ℝ) :
    C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) where
  toFun U := Complex.exp ((t : ℂ) * ((U : Matrix (Fin N) (Fin N) ℂ).trace.re : ℂ))
  continuous_toFun :=
    Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (Complex.continuous_re.comp (continuous_trace_unitary N))))

/-- Pointwise evaluation of `UnitaryRep.wilsonAction`. -/
@[simp]
theorem wilsonAction_apply (N : ℕ) (t : ℝ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    wilsonAction N t U =
      Complex.exp ((t : ℂ) * ((U : Matrix (Fin N) (Fin N) ℂ).trace.re : ℂ)) := by
  rfl

/-- The Wilson action takes real positive values equal to `Real.exp (t * (tr U).re)`. -/
theorem wilsonAction_eq_ofReal_exp (N : ℕ) (t : ℝ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    wilsonAction N t U =
      (Real.exp (t * (U : Matrix (Fin N) (Fin N) ℂ).trace.re) : ℂ) := by
  rw [wilsonAction_apply, Complex.ofReal_exp, Complex.ofReal_mul]

private theorem trace_inv_unitary (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace =
      starRingEnd ℂ (U : Matrix (Fin N) (Fin N) ℂ).trace := by
  have hinv : ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := rfl
  rw [hinv, Matrix.trace_conjTranspose]
  rfl

/-- Rewrite of `UnitaryRep.wilsonAction` in terms of `tr(U) + tr(U⁻¹)`:
`exp(t · Re(tr U)) = exp((t / 2) · (tr U + tr U⁻¹))`. -/
theorem wilsonAction_eq_exp_half_trace_add_inv (N : ℕ) (t : ℝ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    wilsonAction N t U =
      Complex.exp (((t : ℂ) / 2) * ((U : Matrix (Fin N) (Fin N) ℂ).trace +
        ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace)) := by
  rw [wilsonAction_apply, trace_inv_unitary, Complex.add_conj]
  congr 1
  push_cast
  ring

/-- The Wilson action is a continuous class function on `U(N)`. -/
theorem isClassFunction_wilsonAction (N : ℕ) (t : ℝ) :
    TauCeti.IsClassFunction (wilsonAction N t) := by
  rw [TauCeti.isClassFunction_iff]
  intro U V
  simp only [wilsonAction_apply]
  have htr : ((V * U * V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace =
      (U : Matrix (Fin N) (Fin N) ℂ).trace := by
    have hmul :
        ((V * U * V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
          (V : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) *
            ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := rfl
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hVV : ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
        (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel V)
    rw [hVV, Matrix.one_mul]
  rw [htr]

/-- Every unitary matrix `U ∈ U(N)` satisfies `‖tr(U)‖ ≤ N`. -/
theorem norm_trace_unitary_le (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ‖(U : Matrix (Fin N) (Fin N) ℂ).trace‖ ≤ (N : ℝ) := by
  let A : Matrix (Fin N) (Fin N) ℂ := U
  have hentry : ∀ i : Fin N, ‖A i i‖ ≤ 1 := by
    intro i
    have hunit : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hii : (Aᴴ * A) i i = (1 : Matrix (Fin N) (Fin N) ℂ) i i :=
      congrFun (congrFun hunit i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
    have hre := congrArg Complex.re hii
    simp only [Complex.re_sum, Complex.one_re, Matrix.conjTranspose_apply] at hre
    have hterm : ∀ j : Fin N, (star (A j i) * A j i).re = ‖A j i‖ ^ 2 := fun j ↦ by
      change ((starRingEnd ℂ (A j i)) * A j i).re = ‖A j i‖ ^ 2
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hterm] at hre
    have hle : ‖A i i‖ ^ 2 ≤ 1 := by
      rw [← hre]
      exact Finset.single_le_sum (f := fun j : Fin N ↦ ‖A j i‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (A i i)]
  calc
    ‖A.trace‖ = ‖∑ i : Fin N, A i i‖ := rfl
    _ ≤ ∑ i : Fin N, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hentry i
    _ = (N : ℝ) := by simp

/-- Recursive Pieri step-count multiplicity `wilsonStepCount N n : DominantWeight N →₀ ℕ` counting
signed length-`n` paths on the dominant weight lattice of `U(N)` starting at the trivial weight
via upper and lower cover steps. -/
noncomputable def wilsonStepCount (N : ℕ) : ℕ → TauCeti.DominantWeight N →₀ ℕ
  | 0 => Finsupp.single (trivialWeight N) 1
  | n + 1 =>
      (wilsonStepCount N n).sum fun μ c ↦
        (∑ l ∈ μ.upperCovers, Finsupp.single l c) +
          (∑ l ∈ μ.lowerCovers, Finsupp.single l c)

/-- Base case of `UnitaryRep.wilsonStepCount`. -/
@[simp]
theorem wilsonStepCount_zero (N : ℕ) :
    wilsonStepCount N 0 = Finsupp.single (trivialWeight N) 1 := by
  rfl

/-- Inductive step of `UnitaryRep.wilsonStepCount`. -/
theorem wilsonStepCount_succ (N n : ℕ) :
    wilsonStepCount N (n + 1) =
      (wilsonStepCount N n).sum fun μ c ↦
        (∑ l ∈ μ.upperCovers, Finsupp.single l c) +
          (∑ l ∈ μ.lowerCovers, Finsupp.single l c) := by
  rfl

private theorem finsupp_sum_finset_sum {α β γ : Type*} [AddCommMonoid γ]
    (s : Finset β) (f : β → α →₀ ℕ) (g : α → ℕ → γ)
    (hg0 : ∀ a, g a 0 = 0) (hgadd : ∀ a b₁ b₂, g a (b₁ + b₂) = g a b₁ + g a b₂) :
    (∑ i ∈ s, f i).sum g = ∑ i ∈ s, (f i).sum g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.sum_add_index' hg0 hgadd, ih]

/-- **Iterated Pieri expansion**: for every `n : ℕ` and `U ∈ U(N)`,
`(tr U + tr U⁻¹)^n = ∑_λ wilsonStepCount N n λ · χ_λ(U)`. -/
theorem trace_add_trace_inv_pow_eq_sum_wilsonStepCount (N n : ℕ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ((U : Matrix (Fin N) (Fin N) ℂ).trace +
        ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace) ^ n =
      (wilsonStepCount N n).sum fun l c ↦ (c : ℂ) * TauCeti.unitaryWeylChar N l U := by
  have hg0 : ∀ l : TauCeti.DominantWeight N,
      ((0 : ℕ) : ℂ) * TauCeti.unitaryWeylChar N l U = 0 := fun _ ↦ by simp
  have hgadd : ∀ (l : TauCeti.DominantWeight N) (b₁ b₂ : ℕ),
      ((b₁ + b₂ : ℕ) : ℂ) * TauCeti.unitaryWeylChar N l U =
        (b₁ : ℂ) * TauCeti.unitaryWeylChar N l U + (b₂ : ℂ) * TauCeti.unitaryWeylChar N l U :=
    fun _ _ _ ↦ by simp [add_mul]
  induction n with
  | zero =>
      rw [pow_zero, wilsonStepCount_zero, Finsupp.sum_single_index (hg0 _)]
      simp only [Nat.cast_one, one_mul, unitaryWeylChar_trivialWeight]
  | succ n ih =>
      rw [pow_succ', ih, wilsonStepCount_succ]
      rw [Finsupp.sum_sum_index hg0 hgadd]
      rw [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      dsimp only
      rw [Finsupp.sum_add_index' hg0 hgadd,
        finsupp_sum_finset_sum _ _ _ hg0 hgadd,
        finsupp_sum_finset_sum _ _ _ hg0 hgadd,
        Finset.sum_congr rfl fun l _ ↦ Finsupp.sum_single_index (hg0 l),
        Finset.sum_congr rfl fun l _ ↦ Finsupp.sum_single_index (hg0 l)]
      have h1 : (U : Matrix (Fin N) (Fin N) ℂ).trace * TauCeti.unitaryWeylChar N μ U =
          ∑ l ∈ μ.upperCovers, TauCeti.unitaryWeylChar N l U :=
        TauCeti.trace_mul_unitaryWeylChar N μ U
      have h2 : ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace *
            TauCeti.unitaryWeylChar N μ U =
          ∑ l ∈ μ.lowerCovers, TauCeti.unitaryWeylChar N l U :=
        TauCeti.trace_inv_mul_unitaryWeylChar N μ U
      calc
        ((U : Matrix (Fin N) (Fin N) ℂ).trace +
            ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace) *
            ((wilsonStepCount N n μ : ℂ) * TauCeti.unitaryWeylChar N μ U)
            = (wilsonStepCount N n μ : ℂ) *
                ((U : Matrix (Fin N) (Fin N) ℂ).trace * TauCeti.unitaryWeylChar N μ U +
                  ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace *
                    TauCeti.unitaryWeylChar N μ U) := by ring
        _ = (wilsonStepCount N n μ : ℂ) *
              ((∑ l ∈ μ.upperCovers, TauCeti.unitaryWeylChar N l U) +
                (∑ l ∈ μ.lowerCovers, TauCeti.unitaryWeylChar N l U)) := by rw [h1, h2]
        _ = (∑ l ∈ μ.upperCovers, (wilsonStepCount N n μ : ℂ) * TauCeti.unitaryWeylChar N l U) +
              (∑ l ∈ μ.lowerCovers,
                (wilsonStepCount N n μ : ℂ) * TauCeti.unitaryWeylChar N l U) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]

/-- **Dimension sum rule for Pieri step counts**:
`∑_λ wilsonStepCount N n λ · d(λ) = (2 N)^n`. -/
theorem sum_wilsonStepCount_mul_weylDimension (N n : ℕ) :
    (wilsonStepCount N n).sum (fun l c ↦ c * TauCeti.weylDimension l) = (2 * N) ^ n := by
  have hg0 : ∀ l : TauCeti.DominantWeight N, 0 * TauCeti.weylDimension l = 0 := fun _ ↦ by simp
  have hgadd : ∀ (l : TauCeti.DominantWeight N) (b₁ b₂ : ℕ),
      (b₁ + b₂) * TauCeti.weylDimension l =
        b₁ * TauCeti.weylDimension l + b₂ * TauCeti.weylDimension l :=
    fun _ _ _ ↦ add_mul _ _ _
  induction n with
  | zero =>
      rw [pow_zero, wilsonStepCount_zero, Finsupp.sum_single_index (hg0 _)]
      simp only [one_mul, weylDimension_trivialWeight]
  | succ n ih =>
      rw [wilsonStepCount_succ, Finsupp.sum_sum_index hg0 hgadd]
      have hstep : ∀ μ ∈ (wilsonStepCount N n).support,
          ((∑ l ∈ μ.upperCovers, Finsupp.single l (wilsonStepCount N n μ)) +
            (∑ l ∈ μ.lowerCovers, Finsupp.single l (wilsonStepCount N n μ))).sum
              (fun l c ↦ c * TauCeti.weylDimension l) =
            (2 * N) * (wilsonStepCount N n μ * TauCeti.weylDimension μ) := by
        intro μ _
        rw [Finsupp.sum_add_index' hg0 hgadd,
          finsupp_sum_finset_sum _ _ _ hg0 hgadd,
          finsupp_sum_finset_sum _ _ _ hg0 hgadd,
          Finset.sum_congr rfl fun l _ ↦ Finsupp.sum_single_index (hg0 l),
          Finset.sum_congr rfl fun l _ ↦ Finsupp.sum_single_index (hg0 l)]
        rw [← Finset.mul_sum, ← Finset.mul_sum,
          ← TauCeti.mul_weylDimension_eq_sum_upperCovers N μ,
          ← TauCeti.mul_weylDimension_eq_sum_lowerCovers N μ]
        ring
      rw [Finsupp.sum, Finset.sum_congr rfl hstep, ← Finset.mul_sum]
      change (2 * N) * (wilsonStepCount N n).sum (fun μ c ↦ c * TauCeti.weylDimension μ) =
        (2 * N) ^ (n + 1)
      rw [ih, pow_succ']

private theorem wilsonStepCount_mul_weylDimension_le (N n : ℕ) (l : TauCeti.DominantWeight N) :
    wilsonStepCount N n l * TauCeti.weylDimension l ≤ (2 * N) ^ n := by
  rw [← sum_wilsonStepCount_mul_weylDimension N n, Finsupp.sum]
  by_cases hl : l ∈ (wilsonStepCount N n).support
  · exact Finset.single_le_sum (f := fun μ ↦ wilsonStepCount N n μ * TauCeti.weylDimension μ)
      (fun _ _ ↦ Nat.zero_le _) hl
  · rw [Finsupp.notMem_support_iff.mp hl, zero_mul]
    exact Nat.zero_le _

private theorem wilsonStepCount_le (N n : ℕ) (l : TauCeti.DominantWeight N) :
    wilsonStepCount N n l ≤ (2 * N) ^ n := by
  have hpos : 1 ≤ TauCeti.weylDimension l := TauCeti.weylDimension_pos l
  calc
    wilsonStepCount N n l = wilsonStepCount N n l * 1 := (mul_one _).symm
    _ ≤ wilsonStepCount N n l * TauCeti.weylDimension l := Nat.mul_le_mul_left _ hpos
    _ ≤ (2 * N) ^ n := wilsonStepCount_mul_weylDimension_le N n l

private theorem summable_wilson_series_bound (N : ℕ) (t : ℝ) (l : TauCeti.DominantWeight N) :
    Summable fun n : ℕ ↦
      (|t| / 2) ^ n / (n.factorial : ℝ) * (wilsonStepCount N n l : ℝ) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial (|t| * (N : ℝ)))
  have hle : (wilsonStepCount N n l : ℝ) ≤ (2 * (N : ℝ)) ^ n := by
    exact_mod_cast wilsonStepCount_le N n l
  calc
    (|t| / 2) ^ n / (n.factorial : ℝ) * (wilsonStepCount N n l : ℝ)
        ≤ (|t| / 2) ^ n / (n.factorial : ℝ) * (2 * (N : ℝ)) ^ n :=
          mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (|t| * (N : ℝ)) ^ n / (n.factorial : ℝ) := by
          rw [div_mul_eq_mul_div, ← mul_pow]; ring

/-- **Explicit Pieri power-series formula for the character Fourier coefficients of the Wilson
action**:
$$\widehat{W_t}(\lambda) = \sum_{n=0}^{\infty} \frac{(t/2)^n}{n!}\,c_N(n, \lambda),$$
where $c_N(n, \lambda) = \mathrm{wilsonStepCount}_N(n, \lambda)$. -/
theorem characterFourierCoeff_wilsonAction_eq_tsum (N : ℕ) (t : ℝ)
    (l : TauCeti.DominantWeight N) :
    TauCeti.characterFourierCoeff (unitaryWeylIrrepModel N l) (wilsonAction N t) =
      ∑' n : ℕ, ((t / 2 : ℂ) ^ n / (n.factorial : ℂ)) * (wilsonStepCount N n l : ℂ) := by
  rw [TauCeti.characterFourierCoeff_def, character_unitaryWeylIrrepModel]
  let G := Matrix.unitaryGroup (Fin N) ℂ
  let μ := TauCeti.haarProb G
  let F : ℕ → G → ℂ := fun n U ↦
    ((t / 2 : ℂ) ^ n / (n.factorial : ℂ)) *
      (((U : Matrix (Fin N) (Fin N) ℂ).trace +
          ((U⁻¹ : G) : Matrix (Fin N) (Fin N) ℂ).trace) ^ n *
        starRingEnd ℂ (TauCeti.unitaryWeylChar N l U))
  have hpoint : ∀ U : G,
      wilsonAction N t U * starRingEnd ℂ (TauCeti.unitaryWeylChar N l U) = ∑' n : ℕ, F n U := by
    intro U
    rw [wilsonAction_eq_exp_half_trace_add_inv, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]
    rw [mul_pow]
    ring
  simp_rw [hpoint]
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦ by
    refine continuous_const.mul ((Continuous.pow ?_ n).mul ?_)
    · exact (continuous_trace_unitary N).add
        ((continuous_trace_unitary N).comp continuous_inv)
    · exact Complex.continuous_conj.comp (TauCeti.unitaryWeylChar N l).continuous
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ :=
    fun n ↦ (hF_cont n).aestronglyMeasurable
  have hC_bound : ∀ U : G, ‖starRingEnd ℂ (TauCeti.unitaryWeylChar N l U)‖ ≤
      ‖TauCeti.unitaryWeylChar N l‖ := fun U ↦ by
    rw [Complex.norm_conj]
    exact ContinuousMap.norm_coe_le_norm (TauCeti.unitaryWeylChar N l) U
  have hF_norm : ∀ n : ℕ, ∀ U : G,
      ‖F n U‖ ≤ ((|t| * (N : ℝ)) ^ n / (n.factorial : ℝ)) * ‖TauCeti.unitaryWeylChar N l‖ := by
    intro n U
    dsimp only [F]
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_pow]
    have ht2 : ‖(t / 2 : ℂ)‖ = |t| / 2 := by
      rw [show (t / 2 : ℂ) = ((t / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htr : ‖(U : Matrix (Fin N) (Fin N) ℂ).trace +
        ((U⁻¹ : G) : Matrix (Fin N) (Fin N) ℂ).trace‖ ≤ 2 * (N : ℝ) := by
      calc
        ‖(U : Matrix (Fin N) (Fin N) ℂ).trace +
            ((U⁻¹ : G) : Matrix (Fin N) (Fin N) ℂ).trace‖
            ≤ ‖(U : Matrix (Fin N) (Fin N) ℂ).trace‖ +
                ‖((U⁻¹ : G) : Matrix (Fin N) (Fin N) ℂ).trace‖ := norm_add_le _ _
        _ ≤ (N : ℝ) + (N : ℝ) := add_le_add (norm_trace_unitary_le N U)
              (norm_trace_unitary_le N U⁻¹)
        _ = 2 * (N : ℝ) := by ring
    have hfact : ‖(n.factorial : ℂ)‖ = (n.factorial : ℝ) := by
      rw [Complex.norm_natCast]
    rw [ht2, hfact]
    have hpow : ‖(U : Matrix (Fin N) (Fin N) ℂ).trace +
        ((U⁻¹ : G) : Matrix (Fin N) (Fin N) ℂ).trace‖ ^ n ≤ (2 * (N : ℝ)) ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) htr n
    calc
      (|t| / 2) ^ n / (n.factorial : ℝ) *
          (‖(U : Matrix (Fin N) (Fin N) ℂ).trace +
            ((U⁻¹ : G) : Matrix (Fin N) (Fin N) ℂ).trace‖ ^ n *
            ‖starRingEnd ℂ (TauCeti.unitaryWeylChar N l U)‖)
          ≤ (|t| / 2) ^ n / (n.factorial : ℝ) *
              ((2 * (N : ℝ)) ^ n * ‖TauCeti.unitaryWeylChar N l‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hpow (hC_bound U) (norm_nonneg _) (by positivity)
      _ = ((|t| * (N : ℝ)) ^ n / (n.factorial : ℝ)) * ‖TauCeti.unitaryWeylChar N l‖ := by
            rw [← mul_assoc, div_mul_eq_mul_div, ← mul_pow]
            ring
  have hlint : (∑' n : ℕ, ∫⁻ U, ‖F n U‖ₑ ∂μ) ≠ ∞ := by
    have hbound : ∀ n : ℕ, ∫⁻ U, ‖F n U‖ₑ ∂μ ≤
        ENNReal.ofReal (((|t| * (N : ℝ)) ^ n / (n.factorial : ℝ)) *
          ‖TauCeti.unitaryWeylChar N l‖) := fun n ↦ by
      calc
        ∫⁻ U, ‖F n U‖ₑ ∂μ
            ≤ ∫⁻ _U, ENNReal.ofReal (((|t| * (N : ℝ)) ^ n / (n.factorial : ℝ)) *
                ‖TauCeti.unitaryWeylChar N l‖) ∂μ :=
              lintegral_mono fun U ↦ by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hF_norm n U)
        _ = ENNReal.ofReal (((|t| * (N : ℝ)) ^ n / (n.factorial : ℝ)) *
              ‖TauCeti.unitaryWeylChar N l‖) := by
              rw [lintegral_const, measure_univ, mul_one]
    have hsum_real : Summable fun n : ℕ ↦
        ((|t| * (N : ℝ)) ^ n / (n.factorial : ℝ)) * ‖TauCeti.unitaryWeylChar N l‖ :=
      (Real.summable_pow_div_factorial (|t| * (N : ℝ))).mul_right _
    have hne : (∑' n : ℕ, ENNReal.ofReal (((|t| * (N : ℝ)) ^ n / (n.factorial : ℝ)) *
        ‖TauCeti.unitaryWeylChar N l‖)) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hne (tsum_le_tsum hbound)
  rw [MeasureTheory.integral_tsum hF_meas hlint]
  refine tsum_congr fun n ↦ ?_
  dsimp only [F]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  simp_rw [trace_add_trace_inv_pow_eq_sum_wilsonStepCount N n, Finsupp.sum, Finset.sum_mul,
    mul_assoc]
  have hint_sum : ∀ (s : Finset (TauCeti.DominantWeight N))
      (h : TauCeti.DominantWeight N → G → ℂ),
      (∀ b ∈ s, Integrable (h b) μ) →
      Integrable (fun U ↦ ∑ b ∈ s, h b U) μ ∧
        ∫ U, (∑ b ∈ s, h b U) ∂μ = ∑ b ∈ s, ∫ U, h b U ∂μ := by
    intro s h h_int
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp
    | insert a s ha ih =>
        have hsub := ih fun b hb ↦ h_int b (Finset.mem_insert_of_mem hb)
        have ha_int := h_int a (Finset.mem_insert_self a s)
        simp_rw [Finset.sum_insert ha]
        exact ⟨ha_int.add hsub.1,
          (MeasureTheory.integral_add ha_int hsub.1).trans (congrArg _ hsub.2)⟩
  rw [(hint_sum _ _ ?_).2]
  · simp_rw [MeasureTheory.integral_const_mul]
    dsimp only [μ, G]
    simp_rw [TauCeti.integral_haarProb_unitaryWeylChar_mul_conj]
    by_cases hl : l ∈ (wilsonStepCount N n).support
    · rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hbl; simp [hbl]
      · intro hnot; exact absurd hl hnot
    · rw [Finset.sum_eq_zero]
      · simp [Finsupp.notMem_support_iff.mp hl]
      · intro b hb
        have hbl : b ≠ l := fun h ↦ hl (h ▸ hb)
        simp [hbl]
  · intro b _
    refine (continuous_const.mul ?_).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact (TauCeti.unitaryWeylChar N b).continuous.mul
      (Complex.continuous_conj.comp (TauCeti.unitaryWeylChar N l).continuous)

/-- For `t ≥ 0`, every character Fourier coefficient of the Wilson action is real and
nonnegative. -/
theorem characterFourierCoeff_wilsonAction_re_nonneg (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (l : TauCeti.DominantWeight N) :
    (TauCeti.characterFourierCoeff (unitaryWeylIrrepModel N l) (wilsonAction N t)).im = 0 ∧
      0 ≤ (TauCeti.characterFourierCoeff (unitaryWeylIrrepModel N l) (wilsonAction N t)).re := by
  rw [characterFourierCoeff_wilsonAction_eq_tsum]
  let a : ℕ → ℝ := fun n ↦ ((t / 2) ^ n / (n.factorial : ℝ)) * (wilsonStepCount N n l : ℝ)
  have hcast :
      (∑' n : ℕ, ((t / 2 : ℂ) ^ n / (n.factorial : ℂ)) * (wilsonStepCount N n l : ℂ)) =
        Complex.ofReal (∑' n : ℕ, a n) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [a]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, tsum_nonneg fun n ↦ ?_⟩
  dsimp only [a]
  positivity

private theorem tsum_ennreal_dim_mul_norm_wilson_le (N : ℕ) (t : ℝ) :
    (∑' l : TauCeti.DominantWeight N,
      ENNReal.ofReal (((unitaryWeylIrrepModel N l).dim : ℝ) *
        ‖TauCeti.characterFourierCoeff (unitaryWeylIrrepModel N l) (wilsonAction N t)‖)) ≤
      ENNReal.ofReal (Real.exp (|t| * (N : ℝ))) := by
  let g : ℕ → TauCeti.DominantWeight N → ℝ≥0∞ := fun n l ↦
    ENNReal.ofReal (((|t| / 2) ^ n / (n.factorial : ℝ)) *
      ((wilsonStepCount N n l : ℝ) * (TauCeti.weylDimension l : ℝ)))
  have hpoint : ∀ l : TauCeti.DominantWeight N,
      ENNReal.ofReal (((unitaryWeylIrrepModel N l).dim : ℝ) *
        ‖TauCeti.characterFourierCoeff (unitaryWeylIrrepModel N l) (wilsonAction N t)‖) ≤
      ∑' n : ℕ, g n l := by
    intro l
    rw [unitaryWeylIrrepModel_dim, characterFourierCoeff_wilsonAction_eq_tsum]
    have hnorm_le :
        ‖∑' n : ℕ, ((t / 2 : ℂ) ^ n / (n.factorial : ℂ)) * (wilsonStepCount N n l : ℂ)‖ ≤
          ∑' n : ℕ, ((|t| / 2) ^ n / (n.factorial : ℝ)) * (wilsonStepCount N n l : ℝ) := by
      have hterm : ∀ n : ℕ,
          ‖((t / 2 : ℂ) ^ n / (n.factorial : ℂ)) * (wilsonStepCount N n l : ℂ)‖ =
            ((|t| / 2) ^ n / (n.factorial : ℝ)) * (wilsonStepCount N n l : ℝ) := fun n ↦ by
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
          show (t / 2 : ℂ) = ((t / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsum_norm : Summable fun n : ℕ ↦
          ‖((t / 2 : ℂ) ^ n / (n.factorial : ℂ)) * (wilsonStepCount N n l : ℂ)‖ := by
        simp_rw [hterm]
        exact summable_wilson_series_bound N t l
      simpa only [hterm] using norm_tsum_le_tsum_norm hsum_norm
    have hmul_le :
        (TauCeti.weylDimension l : ℝ) *
          ‖∑' n : ℕ, ((t / 2 : ℂ) ^ n / (n.factorial : ℂ)) * (wilsonStepCount N n l : ℂ)‖ ≤
          ∑' n : ℕ, ((|t| / 2) ^ n / (n.factorial : ℝ)) *
            ((wilsonStepCount N n l : ℝ) * (TauCeti.weylDimension l : ℝ)) := by
      calc
        (TauCeti.weylDimension l : ℝ) *
            ‖∑' n : ℕ, ((t / 2 : ℂ) ^ n / (n.factorial : ℂ)) * (wilsonStepCount N n l : ℂ)‖
            ≤ (TauCeti.weylDimension l : ℝ) *
                (∑' n : ℕ, ((|t| / 2) ^ n / (n.factorial : ℝ)) * (wilsonStepCount N n l : ℝ)) :=
              mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg _)
        _ = ∑' n : ℕ, (TauCeti.weylDimension l : ℝ) *
              (((|t| / 2) ^ n / (n.factorial : ℝ)) * (wilsonStepCount N n l : ℝ)) := by
              rw [tsum_mul_left]
        _ = ∑' n : ℕ, ((|t| / 2) ^ n / (n.factorial : ℝ)) *
              ((wilsonStepCount N n l : ℝ) * (TauCeti.weylDimension l : ℝ)) :=
              tsum_congr fun n ↦ by ring
    have hsum_g : Summable fun n : ℕ ↦
        ((|t| / 2) ^ n / (n.factorial : ℝ)) *
          ((wilsonStepCount N n l : ℝ) * (TauCeti.weylDimension l : ℝ)) := by
      have := (summable_wilson_series_bound N t l).mul_right (TauCeti.weylDimension l : ℝ)
      refine this.congr fun n ↦ by ring
    calc
      ENNReal.ofReal ((TauCeti.weylDimension l : ℝ) *
          ‖∑' n : ℕ, ((t / 2 : ℂ) ^ n / (n.factorial : ℂ)) * (wilsonStepCount N n l : ℂ)‖)
          ≤ ENNReal.ofReal (∑' n : ℕ, ((|t| / 2) ^ n / (n.factorial : ℝ)) *
              ((wilsonStepCount N n l : ℝ) * (TauCeti.weylDimension l : ℝ))) :=
            ENNReal.ofReal_le_ofReal hmul_le
      _ = ∑' n : ℕ, g n l := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_g]
  have hinner : ∀ n : ℕ,
      (∑' l : TauCeti.DominantWeight N, g n l) =
        ENNReal.ofReal ((|t| * (N : ℝ)) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [tsum_eq_sum (s := (wilsonStepCount N n).support)]
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      congr 1
      rw [← Finset.mul_sum]
      have hdim : (∑ l ∈ (wilsonStepCount N n).support,
          (wilsonStepCount N n l : ℝ) * (TauCeti.weylDimension l : ℝ)) =
          (2 * (N : ℝ)) ^ n := by
        exact_mod_cast sum_wilsonStepCount_mul_weylDimension N n
      rw [hdim, div_mul_eq_mul_div, ← mul_pow]
      ring
    · intro l hl
      dsimp only [g]
      rw [Finsupp.notMem_support_iff.mp hl]
      simp
  calc
    (∑' l : TauCeti.DominantWeight N,
        ENNReal.ofReal (((unitaryWeylIrrepModel N l).dim : ℝ) *
          ‖TauCeti.characterFourierCoeff (unitaryWeylIrrepModel N l) (wilsonAction N t)‖))
        ≤ ∑' l : TauCeti.DominantWeight N, ∑' n : ℕ, g n l :=
          tsum_le_tsum hpoint
    _ = ∑' n : ℕ, ∑' l : TauCeti.DominantWeight N, g n l := tsum_comm
    _ = ∑' n : ℕ, ENNReal.ofReal ((|t| * (N : ℝ)) ^ n / (n.factorial : ℝ)) :=
          tsum_congr hinner
    _ = ENNReal.ofReal (∑' n : ℕ, (|t| * (N : ℝ)) ^ n / (n.factorial : ℝ)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
            (Real.summable_pow_div_factorial (|t| * (N : ℝ)))]
    _ = ENNReal.ofReal (Real.exp (|t| * (N : ℝ))) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- **Unconditional absolute character summability for the Wilson action**: for every `N : ℕ` and
`t : ℝ`, the weighted Fourier series `∑_λ d(λ) · ‖\widehat{W_t}(λ)‖` is summable. -/
theorem summable_dim_mul_norm_characterFourierCoeff_wilsonAction (N : ℕ) (t : ℝ) :
    Summable fun l : TauCeti.DominantWeight N ↦
      ((unitaryWeylIrrepModel N l).dim : ℝ) *
        ‖TauCeti.characterFourierCoeff (unitaryWeylIrrepModel N l) (wilsonAction N t)‖ := by
  have hne : (∑' l : TauCeti.DominantWeight N,
      ENNReal.ofReal (((unitaryWeylIrrepModel N l).dim : ℝ) *
        ‖TauCeti.characterFourierCoeff (unitaryWeylIrrepModel N l) (wilsonAction N t)‖)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tsum_ennreal_dim_mul_norm_wilson_le N t)
  refine (ENNReal.summable_toReal hne).congr fun l ↦ ?_
  exact ENNReal.toReal_ofReal (by positivity)

/-- **Quantitative exponential upper bound on the Wilson action Fourier $\ell^1$ norm**:
$$\sum_{\lambda \in X^+(T_N)} d(\lambda)\,\|\widehat{W_t}(\lambda)\| \le e^{|t| N}.$$ -/
theorem tsum_dim_mul_norm_characterFourierCoeff_wilsonAction_le (N : ℕ) (t : ℝ) :
    (∑' l : TauCeti.DominantWeight N,
      ((unitaryWeylIrrepModel N l).dim : ℝ) *
        ‖TauCeti.characterFourierCoeff (unitaryWeylIrrepModel N l) (wilsonAction N t)‖) ≤
      Real.exp (|t| * (N : ℝ)) := by
  have hsum := summable_dim_mul_norm_characterFourierCoeff_wilsonAction N t
  have hle := tsum_ennreal_dim_mul_norm_wilson_le N t
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by positivity) hsum] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hle

end WilsonAction

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness for `UnitaryRep.posPart` and `UnitaryRep.negPart` on the rank-`2`
dominant weight `(2, -1)`. -/
theorem posPart_negPart_two_witness :
    let l := TauCeti.domWeightTwo 2 (-1) (by omega)
    (posPart l).rowLen 0 = 2 ∧ (posPart l).rowLen 1 = 0 ∧
      (negPart l).rowLen 0 = 1 ∧ (negPart l).rowLen 1 = 0 ∧
      TauCeti.DominantWeight.composite 2 (posPart l) (negPart l) 0
        (posPart_colLen_add_negPart_colLen_le l) = l := by
  dsimp only
  let l := TauCeti.domWeightTwo 2 (-1) (by omega)
  refine ⟨?_, ?_, ?_, ?_, composite_posPart_negPart l⟩
  · simpa [l, TauCeti.domWeightTwo_zero] using rowLen_posPart l 0
  · simpa [l, TauCeti.domWeightTwo_one] using rowLen_posPart l 1
  · simpa [l, TauCeti.domWeightTwo_one] using rowLen_negPart l 0
  · simpa [l, TauCeti.domWeightTwo_zero] using rowLen_negPart l 1

/-- Non-vacuity witness for `UnitaryRep.wilsonAction` on `U(2)` at coupling `t = 1` and the
identity matrix. -/
theorem wilsonAction_two_one_witness :
    wilsonAction 2 1 1 = Complex.exp 2 := by
  rw [wilsonAction_apply]
  simp

/-- Non-vacuity witness for `UnitaryRep.unitaryWeylIrrepModel` on the fundamental representation
of `U(2)`. -/
theorem unitaryWeylIrrepModel_two_witness :
    (unitaryWeylIrrepModel 2 (fundamentalWeight 2 (by omega))).dim = 2 ∧
      (TauCeti.IrrepClass.model
        (dominantWeightEquivIrrepClass 2 (fundamentalWeight 2 (by omega)))).dim = 2 := by
  simp

end Witnesses

end UnitaryRep

end
