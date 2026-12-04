/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.AdicCompletion.Module
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Iterate

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Distinguished
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Weierstrass.Division
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Weierstrass.Preparation
import TauCeti.RingTheory.PowerSeries.MulDistinguished

/-!
# Interoperability Bridge Between Tate Algebras and Adic Module Completions

This module builds a five-part interoperability bridge between multivariate restricted power
series algebras (`MvPowerSeries.IsRestricted.subring`), analytic substitutions and translations
(`TauCeti.MvPowerSeries.restrictedAnalyticSubst`, `TauCeti.MvPowerSeries.restrictedTranslateEquiv`),
Weierstrass distinguishedness (`TauCeti.PowerSeries.IsDistinguished`), and `I`-adic completions
of modules (`AdicCompletion`).

All results are proved under standard Lean axioms, without `sorry`, axioms, or megatheorems.

## Main declarations

1. **Naturality of analytic substitution under variable renaming**:
   - `AlgebraicGeometry.SpaPreAdicInterop.restrictedRename_comp_analyticSubst`
   - `AlgebraicGeometry.SpaPreAdicInterop.restrictedRename_comp_analyticSubst_apply`
   - `AlgebraicGeometry.SpaPreAdicInterop.restrictedRename_postcomp_analyticSubst`
   - `AlgebraicGeometry.SpaPreAdicInterop.restrictedRename_postcomp_analyticSubst_apply`
   - `AlgebraicGeometry.SpaPreAdicInterop.restrictedAnalyticSubst_finZero`
   - `AlgebraicGeometry.SpaPreAdicInterop.restrictedAnalyticSubst_isEmpty_target_eq_algebraMap`

2. **Additive group action and renaming equivariance of restricted translations**:
   - `AlgebraicGeometry.SpaPreAdicInterop.restrictedTranslate_groupAction_simp`
   - `AlgebraicGeometry.SpaPreAdicInterop.restrictedTranslateEquiv_zero`
   - `AlgebraicGeometry.SpaPreAdicInterop.restrictedTranslateEquiv_trans`
   - `AlgebraicGeometry.SpaPreAdicInterop.restrictedTranslateEquiv_symm_eq`
   - `AlgebraicGeometry.SpaPreAdicInterop.restrictedTranslateEquiv_comm`
   - `AlgebraicGeometry.SpaPreAdicInterop.isometry_restrictedTranslateEquiv`
   - `AlgebraicGeometry.SpaPreAdicInterop.restrictedTranslateEquiv_conj_renameAlgEquiv`

3. **Adic completion truncations of modules over Tate algebras**:
   - `AlgebraicGeometry.SpaPreAdicInterop.tateAlgebraQuotientPowEquiv`
   - `AlgebraicGeometry.SpaPreAdicInterop.tateAlgebra_mapQ_of_pow_smul_top_bijective`
   - `AlgebraicGeometry.SpaPreAdicInterop.tateAlgebraQuotientPowSelfEquiv`
   - `AlgebraicGeometry.SpaPreAdicInterop.tateAlgebraQuotientPowMapIdealEquiv`
   - `AlgebraicGeometry.SpaPreAdicInterop.tateAlgebraQuotientPowBaseChangeEquiv`
   - `AlgebraicGeometry.SpaPreAdicInterop.tateAlgebraQuotientPowRenameEquiv`
   - `AlgebraicGeometry.SpaPreAdicInterop.tateAlgebraQuotientPowTranslateEquiv`
   - `AlgebraicGeometry.SpaPreAdicInterop.tateAlgebraQuotientPowIsEmptyEquiv`

4. **Finite-free base change and completed bases over Tate algebras**:
   - `AlgebraicGeometry.SpaPreAdicInterop.adicCompletionFiniteFreeTateBaseChange`
   - `AlgebraicGeometry.SpaPreAdicInterop.tateBaseChangeAdicBasis`
   - `AlgebraicGeometry.SpaPreAdicInterop.finrank_adicCompletion_tateBaseChange_of_ne_top`
   - `AlgebraicGeometry.SpaPreAdicInterop.adicCompletion_tateBaseChange_isEmpty_of_symm`

5. **Multivariate characterization of Weierstrass distinguishedness**:
   - `AlgebraicGeometry.SpaPreAdicInterop.weierstrassDistinguished_restricted_iff`
   - `AlgebraicGeometry.SpaPreAdicInterop.weierstrassDistinguished_restricted_unique`
   - `AlgebraicGeometry.SpaPreAdicInterop.exists_weierstrassDistinguished_restricted`
   - `AlgebraicGeometry.SpaPreAdicInterop.weierstrassDistinguished_restricted_mul`
   - `AlgebraicGeometry.SpaPreAdicInterop.weierstrassDistinguished_restricted_renameOption`
   - `AlgebraicGeometry.SpaPreAdicInterop.weierstrassDivision_of_restricted_distinguished_isUnit`
   - `AlgebraicGeometry.SpaPreAdicInterop.weierstrassPreparation_of_restricted_distinguished_isUnit`
   - `AlgebraicGeometry.SpaPreAdicInterop.exists_algEquiv_weierstrassDistinguished_restricted`

6. **Concrete non-vacuity witnesses**:
   - `AlgebraicGeometry.SpaPreAdicInterop.weierstrassDistinguished_X_none_pow`
   - `AlgebraicGeometry.SpaPreAdicInterop.witness_tateBaseChange_finrank_and_quotient`
   - `AlgebraicGeometry.SpaPreAdicInterop.witness_exists_padic_tateBaseChange_and_quotient`
   - `AlgebraicGeometry.SpaPreAdicInterop.witness_fin2_swap_analyticSubst_and_translate`
-/

public section

noncomputable section

open TensorProduct

namespace AlgebraicGeometry.SpaPreAdicInterop

/-! ### 1. Naturality of Restricted Analytic Substitution under Variable Renaming -/

section AnalyticSubstNaturality

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

/-- Variable renaming on multivariate restricted power series is an isometry for the Gauss norm. -/
theorem isometry_renameAlgEquiv {σ τ : Type*} (e : σ ≃ τ) (c : τ → ℝ) [∀ i, Fact (0 < c i)] :
    Isometry (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e c) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun f ↦ ?_
  exact MvPowerSeries.IsRestricted.norm_renameAlgEquiv e c f

/-- Variable renaming on multivariate restricted power series is continuous for the Gauss norm. -/
theorem continuous_renameAlgEquiv {σ τ : Type*} (e : σ ≃ τ) (c : τ → ℝ) [∀ i, Fact (0 < c i)] :
    Continuous (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e c) :=
  (isometry_renameAlgEquiv (R := R) e c).continuous

/-- The empty-variable isomorphism `R{∅} ≃ₐ[R] R` is an isometry for the Gauss norm. -/
theorem isometry_isEmptyEquiv {σ : Type*} [IsEmpty σ] (c : σ → ℝ) [∀ i, Fact (0 < c i)] :
    Isometry (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) c) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun f ↦ ?_
  exact MvPowerSeries.IsRestricted.norm_isEmptyEquiv f

/-- The empty-variable isomorphism `R{∅} ≃ₐ[R] R` is continuous for the Gauss norm. -/
theorem continuous_isEmptyEquiv {σ : Type*} [IsEmpty σ] (c : σ → ℝ) [∀ i, Fact (0 < c i)] :
    Continuous (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) c) :=
  (isometry_isEmptyEquiv (R := R) c).continuous

variable [CompleteSpace R]

/-- **Pre-composition naturality of restricted analytic substitution under variable renaming**:
renaming source variables along `e : Fin k ≃ Fin m` followed by substituting `g` agrees with
substituting the reindexed tuple `g ∘ e`. -/
theorem restrictedRename_comp_analyticSubst
    {τ : Type*} {k m : ℕ} (e : Fin k ≃ Fin m) (r : Fin m → ℝ) [∀ j, Fact (0 < r j)]
    {s : τ → ℝ} [∀ j, Fact (0 < s j)]
    (g : Fin m → MvPowerSeries.IsRestricted.subring (R := R) s)
    (hg : ∀ j, ‖g j‖ ≤ r j) :
    (TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg).comp
        (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e r).toAlgHom =
      TauCeti.MvPowerSeries.restrictedAnalyticSubst (g ∘ e) (fun i ↦ hg (e i)) := by
  refine TauCeti.MvPowerSeries.eq_restrictedAnalyticSubst (g ∘ e) (fun i ↦ hg (e i)) _
    ((TauCeti.MvPowerSeries.continuous_restrictedAnalyticSubst g hg).comp
      (continuous_renameAlgEquiv (R := R) e r))
    fun i ↦ ?_
  change TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg
      (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e r
        ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X (r ∘ e) i⟩) = g (e i)
  rw [MvPowerSeries.IsRestricted.renameAlgEquiv_X]
  exact TauCeti.MvPowerSeries.restrictedAnalyticSubst_X g hg (e i)

/-- Pointwise form of `restrictedRename_comp_analyticSubst`. -/
theorem restrictedRename_comp_analyticSubst_apply
    {τ : Type*} {k m : ℕ} (e : Fin k ≃ Fin m) (r : Fin m → ℝ) [∀ j, Fact (0 < r j)]
    {s : τ → ℝ} [∀ j, Fact (0 < s j)]
    (g : Fin m → MvPowerSeries.IsRestricted.subring (R := R) s)
    (hg : ∀ j, ‖g j‖ ≤ r j)
    (f : MvPowerSeries.IsRestricted.subring (R := R) (r ∘ e)) :
    TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg
        (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e r f) =
      TauCeti.MvPowerSeries.restrictedAnalyticSubst (g ∘ e) (fun i ↦ hg (e i)) f :=
  DFunLike.congr_fun (restrictedRename_comp_analyticSubst e r g hg) f

/-- **Post-composition naturality of restricted analytic substitution under target renaming**:
substituting `g` followed by renaming target variables along `e' : τ ≃ τ'` agrees with
substituting the renamed series `renameAlgEquiv e' s' ∘ g`. -/
theorem restrictedRename_postcomp_analyticSubst
    {τ τ' : Type*} {k : ℕ} {r : Fin k → ℝ} [∀ i, Fact (0 < r i)]
    (e' : τ ≃ τ') (s' : τ' → ℝ) [∀ j, Fact (0 < s' j)]
    (g : Fin k → MvPowerSeries.IsRestricted.subring (R := R) (s' ∘ e'))
    (hg : ∀ i, ‖g i‖ ≤ r i) :
    (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e' s').toAlgHom.comp
        (TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg) =
      TauCeti.MvPowerSeries.restrictedAnalyticSubst
        (fun i ↦ MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e' s' (g i))
        (fun i ↦ by
          rw [MvPowerSeries.IsRestricted.norm_renameAlgEquiv]
          exact hg i) := by
  refine TauCeti.MvPowerSeries.eq_restrictedAnalyticSubst _ _ _
    ((continuous_renameAlgEquiv (R := R) e' s').comp
      (TauCeti.MvPowerSeries.continuous_restrictedAnalyticSubst g hg))
    fun i ↦ ?_
  change MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e' s'
      (TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg
        ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X r i⟩) = _
  rw [TauCeti.MvPowerSeries.restrictedAnalyticSubst_X]

/-- Pointwise form of `restrictedRename_postcomp_analyticSubst`. -/
theorem restrictedRename_postcomp_analyticSubst_apply
    {τ τ' : Type*} {k : ℕ} {r : Fin k → ℝ} [∀ i, Fact (0 < r i)]
    (e' : τ ≃ τ') (s' : τ' → ℝ) [∀ j, Fact (0 < s' j)]
    (g : Fin k → MvPowerSeries.IsRestricted.subring (R := R) (s' ∘ e'))
    (hg : ∀ i, ‖g i‖ ≤ r i)
    (f : MvPowerSeries.IsRestricted.subring (R := R) r) :
    MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e' s'
        (TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg f) =
      TauCeti.MvPowerSeries.restrictedAnalyticSubst
        (fun i ↦ MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e' s' (g i))
        (fun i ↦ by
          rw [MvPowerSeries.IsRestricted.norm_renameAlgEquiv]
          exact hg i) f :=
  DFunLike.congr_fun (restrictedRename_postcomp_analyticSubst e' s' g hg) f

/-- Trivialization of `restrictedAnalyticSubst` in zero source variables: substituting an empty
tuple into `R{∅}` factors through `isEmptyEquiv` and `Algebra.ofId`. -/
theorem restrictedAnalyticSubst_finZero
    {τ : Type*} (r : Fin 0 → ℝ)
    {s : τ → ℝ} [∀ j, Fact (0 < s j)]
    (g : Fin 0 → MvPowerSeries.IsRestricted.subring (R := R) s)
    (hg : ∀ i, ‖g i‖ ≤ r i) :
    TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg =
      (Algebra.ofId R (MvPowerSeries.IsRestricted.subring (R := R) s)).comp
        (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) r).toAlgHom := by
  have : ∀ i : Fin 0, Fact (0 < r i) := fun i ↦ Fin.elim0 i
  symm
  refine TauCeti.MvPowerSeries.eq_restrictedAnalyticSubst g hg _
    ((MvPowerSeries.isometry_algebraMap_isRestrictedSubring (R := R) (c := s)).continuous.comp
      (continuous_isEmptyEquiv (R := R) r))
    fun i ↦ Fin.elim0 i

/-- Pointwise trivialization of `restrictedAnalyticSubst` in zero source variables. -/
theorem restrictedAnalyticSubst_finZero_apply
    {τ : Type*} (r : Fin 0 → ℝ)
    {s : τ → ℝ} [∀ j, Fact (0 < s j)]
    (g : Fin 0 → MvPowerSeries.IsRestricted.subring (R := R) s)
    (hg : ∀ i, ‖g i‖ ≤ r i)
    (f : MvPowerSeries.IsRestricted.subring (R := R) r) :
    TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg f =
      algebraMap R (MvPowerSeries.IsRestricted.subring (R := R) s)
        (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) r f) :=
  DFunLike.congr_fun (restrictedAnalyticSubst_finZero r g hg) f

/-- Trivialization of `restrictedAnalyticSubst` when both source and target variable sets are empty:
composing with `isEmptyEquiv` on the target yields `isEmptyEquiv` on the source. -/
theorem restrictedAnalyticSubst_finZero_isEmpty_target
    {τ : Type*} [IsEmpty τ] (r : Fin 0 → ℝ)
    (s : τ → ℝ) [∀ j, Fact (0 < s j)]
    (g : Fin 0 → MvPowerSeries.IsRestricted.subring (R := R) s)
    (hg : ∀ i, ‖g i‖ ≤ r i) :
    (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) s).toAlgHom.comp
        (TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg) =
      (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) r).toAlgHom := by
  ext f
  rw [AlgHom.comp_apply, restrictedAnalyticSubst_finZero_apply]
  exact (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) s).commutes _

/-- When the target variable type `τ` is empty, every value of `restrictedAnalyticSubst g hg`
is the constant series of its `isEmptyEquiv` image and has norm bounded by `‖f‖`. -/
theorem restrictedAnalyticSubst_isEmpty_target_eq_algebraMap
    {τ : Type*} [IsEmpty τ] {k : ℕ} {r : Fin k → ℝ} [∀ i, Fact (0 < r i)]
    (s : τ → ℝ) [∀ j, Fact (0 < s j)]
    (g : Fin k → MvPowerSeries.IsRestricted.subring (R := R) s)
    (hg : ∀ i, ‖g i‖ ≤ r i)
    (f : MvPowerSeries.IsRestricted.subring (R := R) r) :
    TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg f =
        algebraMap R (MvPowerSeries.IsRestricted.subring (R := R) s)
          (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) s
            (TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg f)) ∧
      ‖MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) s
          (TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg f)‖ ≤ ‖f‖ := by
  refine ⟨?_, ?_⟩
  · rw [← MvPowerSeries.IsRestricted.isEmptyEquiv_symm_apply, AlgEquiv.symm_apply_apply]
  · rw [MvPowerSeries.IsRestricted.norm_isEmptyEquiv]
    exact TauCeti.MvPowerSeries.norm_restrictedAnalyticSubst_le g hg f

end AnalyticSubstNaturality

/-! ### 2. Additive Group Action and Renaming Equivariance of Restricted Translations -/

section TranslateGroupAction

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R]
variable {k : ℕ} {r : Fin k → ℝ} [∀ i, Fact (0 < r i)]

/-- **Additive group action law for `restrictedTranslateEquiv`**: translating by `a` and then by
`b` equals translating by `a + b`. -/
theorem restrictedTranslate_groupAction_simp
    (a b : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i) (hb : ∀ i, ‖b i‖ ≤ r i)
    (f : MvPowerSeries.IsRestricted.subring (R := R) r) :
    TauCeti.MvPowerSeries.restrictedTranslateEquiv b hb
        (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha f) =
      TauCeti.MvPowerSeries.restrictedTranslateEquiv (a + b)
        (fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i) (hb i))) f := by
  simp only [TauCeti.MvPowerSeries.coe_restrictedTranslateEquiv]
  exact DFunLike.congr_fun (TauCeti.MvPowerSeries.restrictedTranslate_comp a b ha hb) f

/-- Translation by the zero vector is the identity algebra automorphism. -/
theorem restrictedTranslateEquiv_zero :
    TauCeti.MvPowerSeries.restrictedTranslateEquiv (R := R) (r := r) 0
        (fun i ↦ by simpa using (Fact.out : 0 < r i).le) =
      AlgEquiv.refl := by
  refine AlgEquiv.ext fun f ↦ ?_
  simp [TauCeti.MvPowerSeries.coe_restrictedTranslateEquiv]

/-- Composition of translation automorphisms corresponds to vector addition. -/
theorem restrictedTranslateEquiv_trans
    (a b : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i) (hb : ∀ i, ‖b i‖ ≤ r i) :
    (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha).trans
        (TauCeti.MvPowerSeries.restrictedTranslateEquiv b hb) =
      TauCeti.MvPowerSeries.restrictedTranslateEquiv (a + b)
        (fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i) (hb i))) := by
  refine AlgEquiv.ext fun f ↦ ?_
  exact restrictedTranslate_groupAction_simp a b ha hb f

/-- The inverse algebra automorphism of translation by `a` is translation by `-a`. -/
theorem restrictedTranslateEquiv_symm_eq
    (a : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i) :
    (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha).symm =
      TauCeti.MvPowerSeries.restrictedTranslateEquiv (-a) (fun i ↦ by simpa using ha i) := by
  refine AlgEquiv.ext fun f ↦ ?_
  simp [TauCeti.MvPowerSeries.restrictedTranslateEquiv_symm,
    TauCeti.MvPowerSeries.coe_restrictedTranslateEquiv]

/-- Restricted translations commute with one another. -/
theorem restrictedTranslateEquiv_comm
    (a b : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i) (hb : ∀ i, ‖b i‖ ≤ r i)
    (f : MvPowerSeries.IsRestricted.subring (R := R) r) :
    TauCeti.MvPowerSeries.restrictedTranslateEquiv b hb
        (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha f) =
      TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha
        (TauCeti.MvPowerSeries.restrictedTranslateEquiv b hb f) := by
  have hEq : ∀ (u v : Fin k → R) (hu : ∀ i, ‖u i‖ ≤ r i) (hv : ∀ i, ‖v i‖ ≤ r i),
      u = v → TauCeti.MvPowerSeries.restrictedTranslateEquiv u hu f =
        TauCeti.MvPowerSeries.restrictedTranslateEquiv v hv f := by
    rintro u v hu hv rfl
    rfl
  rw [restrictedTranslate_groupAction_simp, restrictedTranslate_groupAction_simp]
  exact hEq (a + b) (b + a) _ _ (add_comm a b)

/-- Every restricted translation automorphism is an isometry for the Gauss norm. -/
theorem isometry_restrictedTranslateEquiv
    (a : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i) :
    Isometry (TauCeti.MvPowerSeries.restrictedTranslateEquiv (R := R) (r := r) a ha) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun f ↦ ?_
  rw [TauCeti.MvPowerSeries.coe_restrictedTranslateEquiv]
  exact TauCeti.MvPowerSeries.norm_restrictedTranslate a ha f

/-- **Renaming equivariance of restricted translations**: renaming variables along
`e : Fin k ≃ Fin k` intertwines translation by `a ∘ e` at radii `r ∘ e` with translation by `a`
at radii `r`. -/
theorem restrictedTranslateEquiv_conj_renameAlgEquiv
    (e : Fin k ≃ Fin k) (a : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i) :
    (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e r).trans
        (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha) =
      (TauCeti.MvPowerSeries.restrictedTranslateEquiv (r := r ∘ e) (a ∘ e)
          (fun i ↦ ha (e i))).trans
        (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e r) := by
  have h1 :
      ((TauCeti.MvPowerSeries.restrictedTranslate a ha).comp
          (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e r).toAlgHom) =
        ((MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e r).toAlgHom.comp
          (TauCeti.MvPowerSeries.restrictedTranslate (r := r ∘ e) (a ∘ e)
            (fun i ↦ ha (e i)))) := by
    rw [TauCeti.MvPowerSeries.restrictedTranslate_def,
      TauCeti.MvPowerSeries.restrictedTranslate_def,
      restrictedRename_comp_analyticSubst,
      restrictedRename_postcomp_analyticSubst]
    congr 1
    funext i
    simp [map_add, MvPowerSeries.IsRestricted.renameAlgEquiv_X, AlgEquiv.commutes]
  refine AlgEquiv.ext fun f ↦ ?_
  change TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha
      (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e r f) =
    MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e r
      (TauCeti.MvPowerSeries.restrictedTranslateEquiv (r := r ∘ e) (a ∘ e)
        (fun i ↦ ha (e i)) f)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    TauCeti.MvPowerSeries.coe_restrictedTranslateEquiv] using DFunLike.congr_fun h1 f

/-- Pointwise equivariance of `restrictedTranslateEquiv` under variable renaming
`e : Fin k ≃ Fin k`. -/
theorem restrictedTranslateEquiv_renameAlgEquiv_apply
    (e : Fin k ≃ Fin k) (a : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i)
    (f : MvPowerSeries.IsRestricted.subring (R := R) (r ∘ e)) :
    TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha
        (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e r f) =
      MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e r
        (TauCeti.MvPowerSeries.restrictedTranslateEquiv (r := r ∘ e) (a ∘ e)
          (fun i ↦ ha (e i)) f) :=
  DFunLike.congr_fun (restrictedTranslateEquiv_conj_renameAlgEquiv e a ha) f

/-- Conjugation formula for `restrictedTranslateEquiv` under a radius-preserving permutation
`e : Fin k ≃ Fin k` satisfying `r ∘ e = r`. -/
theorem restrictedTranslateEquiv_conj_renameAlgEquivOfEq
    (e : Fin k ≃ Fin k) (hre : r ∘ e = r) (a : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i)
    (f : MvPowerSeries.IsRestricted.subring (R := R) r) :
    (MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := R) e r hre).symm
        (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha
          (MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := R) e r hre f)) =
      TauCeti.MvPowerSeries.restrictedTranslateEquiv (a ∘ e)
        (fun i ↦ (ha (e i)).trans_eq (congrFun hre i)) f := by
  have h1 :
      (MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := R) e r hre).symm.toAlgHom.comp
          ((TauCeti.MvPowerSeries.restrictedTranslate a ha).comp
            (MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := R) e r hre).toAlgHom) =
        TauCeti.MvPowerSeries.restrictedTranslate (a ∘ e)
          (fun i ↦ (ha (e i)).trans_eq (congrFun hre i)) := by
    rw [TauCeti.MvPowerSeries.restrictedTranslate_def (a ∘ e)]
    refine TauCeti.MvPowerSeries.eq_restrictedAnalyticSubst (R := R) (r := r) (s := r) _ _ _ ?_
      fun i ↦ ?_
    · have hIso : Isometry (MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := R) e r hre) :=
        AddMonoidHomClass.isometry_of_norm _ fun x ↦
          MvPowerSeries.IsRestricted.norm_renameAlgEquivOfEq e r hre x
      have hIsoSymm :
          Isometry (MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := R) e r hre).symm :=
        AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
          rw [← MvPowerSeries.IsRestricted.norm_renameAlgEquivOfEq e r hre,
            AlgEquiv.apply_symm_apply]
      exact hIsoSymm.continuous.comp
        ((TauCeti.MvPowerSeries.continuous_restrictedTranslate a ha).comp hIso.continuous)
    · have hX :
          MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := R) e r hre
              ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X r i⟩ =
            ⟨MvPowerSeries.X (e i), MvPowerSeries.isRestricted_X r (e i)⟩ := by
        apply Subtype.ext
        rw [MvPowerSeries.IsRestricted.coe_renameAlgEquivOfEq]
        exact MvPowerSeries.rename_X e i
      change (MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := R) e r hre).symm
          (TauCeti.MvPowerSeries.restrictedTranslate a ha
            (MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := R) e r hre
              ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X r i⟩)) = _
      rw [hX, TauCeti.MvPowerSeries.restrictedTranslate_X, map_add, AlgEquiv.commutes]
      congr 1
      rw [AlgEquiv.symm_apply_eq]
      exact hX.symm
  simpa [TauCeti.MvPowerSeries.coe_restrictedTranslateEquiv] using DFunLike.congr_fun h1 f

end TranslateGroupAction

/-! ### 3. Adic Completion Truncations of Modules over Tate Algebras -/

section TateQuotientPow

variable {σ R : Type*} [NormedCommRing R] [IsUltrametricDist R] {c : σ → ℝ}

/-- Canonical `T`-linear truncation isomorphism
`AdicCompletion I M ⧸ (I ^ n • ⊤) ≃ₗ[T] M ⧸ (I ^ n • ⊤)` for a finitely generated ideal `I` of
the multivariate restricted power series algebra `T = R{X/c}` and any `T`-module `M`. -/
def tateAlgebraQuotientPowEquiv
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) c) M]
    (n : ℕ) :
    (AdicCompletion I M ⧸
        (I ^ n • (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) c)
          (AdicCompletion I M)))) ≃ₗ[MvPowerSeries.IsRestricted.subring (R := R) c]
      (M ⧸ (I ^ n • (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) c) M))) :=
  AdicCompletion.quotientPowSMulTopLinearEquiv hI M n

/-- Definitional expansion of `tateAlgebraQuotientPowEquiv`. -/
theorem tateAlgebraQuotientPowEquiv_def
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) c) M]
    (n : ℕ) :
    tateAlgebraQuotientPowEquiv hI M n =
      AdicCompletion.quotientPowSMulTopLinearEquiv hI M n := by
  rfl

/-- Applying `tateAlgebraQuotientPowEquiv` to a coset evaluates the `n`-th truncation map. -/
@[simp]
theorem tateAlgebraQuotientPowEquiv_mk
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) c) M]
    (n : ℕ) (x : AdicCompletion I M) :
    tateAlgebraQuotientPowEquiv hI M n (Submodule.Quotient.mk x) = AdicCompletion.eval I M n x :=
  AdicCompletion.quotientPowSMulTopLinearEquiv_mk hI M n x

/-- The inverse of `tateAlgebraQuotientPowEquiv` sends the class of `m` to the class of
`AdicCompletion.of I M m`. -/
@[simp]
theorem tateAlgebraQuotientPowEquiv_symm_mk
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) c) M]
    (n : ℕ) (m : M) :
    (tateAlgebraQuotientPowEquiv hI M n).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (AdicCompletion.of I M m) :=
  AdicCompletion.quotientPowSMulTopLinearEquiv_symm_mk hI M n m

/-- The canonical reduction of `AdicCompletion.of I M` modulo `I ^ n • ⊤` is bijective for every
finitely generated ideal `I` of `R{X/c}`. -/
theorem tateAlgebra_mapQ_of_pow_smul_top_bijective
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) c) M]
    (n : ℕ) :
    Function.Bijective
      (Submodule.mapQ
        (I ^ n • (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) c) M))
        (I ^ n • (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) c)
          (AdicCompletion I M)))
        (AdicCompletion.of I M)
        (Submodule.smul_top_le_comap_smul_top (I ^ n) (AdicCompletion.of I M))) :=
  AdicCompletion.mapQ_of_pow_smul_top_bijective hI M n

/-- Specialization of `tateAlgebraQuotientPowEquiv` to the Tate algebra `T = R{X/c}` itself. -/
def tateAlgebraQuotientPowSelfEquiv
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I.FG) (n : ℕ) :
    (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c) ⧸
        (I ^ n • (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) c)
          (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c))))) ≃ₗ[
          MvPowerSeries.IsRestricted.subring (R := R) c]
      (MvPowerSeries.IsRestricted.subring (R := R) c ⧸
        (I ^ n • (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) c)
          (MvPowerSeries.IsRestricted.subring (R := R) c)))) :=
  tateAlgebraQuotientPowEquiv hI (MvPowerSeries.IsRestricted.subring (R := R) c) n

/-- Applying `tateAlgebraQuotientPowSelfEquiv` to a coset evaluates `AdicCompletion.eval`. -/
theorem tateAlgebraQuotientPowSelfEquiv_mk
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I.FG) (n : ℕ)
    (x : AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c)) :
    tateAlgebraQuotientPowSelfEquiv hI n (Submodule.Quotient.mk x) =
      AdicCompletion.eval I (MvPowerSeries.IsRestricted.subring (R := R) c) n x :=
  tateAlgebraQuotientPowEquiv_mk hI _ n x

/-- Specialization of `tateAlgebraQuotientPowEquiv` to an extended ideal
`I₀.map (algebraMap R R{X/c})` coming from a finitely generated ideal `I₀ : Ideal R`. -/
def tateAlgebraQuotientPowMapIdealEquiv
    {I₀ : Ideal R} (hI₀ : I₀.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) c) M]
    (n : ℕ) :
    (AdicCompletion
        (I₀.map (algebraMap R (MvPowerSeries.IsRestricted.subring (R := R) c))) M ⧸
        ((I₀.map (algebraMap R (MvPowerSeries.IsRestricted.subring (R := R) c))) ^ n •
          (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) c)
            (AdicCompletion
              (I₀.map (algebraMap R (MvPowerSeries.IsRestricted.subring (R := R) c))) M)))) ≃ₗ[
          MvPowerSeries.IsRestricted.subring (R := R) c]
      (M ⧸ ((I₀.map (algebraMap R (MvPowerSeries.IsRestricted.subring (R := R) c))) ^ n •
        (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) c) M))) :=
  tateAlgebraQuotientPowEquiv
    (hI₀.map (algebraMap R (MvPowerSeries.IsRestricted.subring (R := R) c))) M n

/-- Applying `tateAlgebraQuotientPowMapIdealEquiv` to a coset evaluates `AdicCompletion.eval`. -/
@[simp]
theorem tateAlgebraQuotientPowMapIdealEquiv_mk
    {I₀ : Ideal R} (hI₀ : I₀.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) c) M]
    (n : ℕ)
    (x : AdicCompletion
      (I₀.map (algebraMap R (MvPowerSeries.IsRestricted.subring (R := R) c))) M) :
    tateAlgebraQuotientPowMapIdealEquiv (c := c) hI₀ M n (Submodule.Quotient.mk x) =
      AdicCompletion.eval
        (I₀.map (algebraMap R (MvPowerSeries.IsRestricted.subring (R := R) c))) M n x :=
  tateAlgebraQuotientPowEquiv_mk _ M n x

/-- Specialization of `tateAlgebraQuotientPowEquiv` to a base-changed module `R{X/c} ⊗[R] N`. -/
def tateAlgebraQuotientPowBaseChangeEquiv
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I.FG)
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :
    (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] N) ⧸
        (I ^ n • (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) c)
          (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] N))))) ≃ₗ[
          MvPowerSeries.IsRestricted.subring (R := R) c]
      ((MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] N) ⧸
        (I ^ n • (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) c)
          (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] N)))) :=
  tateAlgebraQuotientPowEquiv hI (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] N) n

/-- Applying `tateAlgebraQuotientPowBaseChangeEquiv` to a coset evaluates `AdicCompletion.eval`.
-/
@[simp]
theorem tateAlgebraQuotientPowBaseChangeEquiv_mk
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I.FG)
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ)
    (x : AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] N)) :
    tateAlgebraQuotientPowBaseChangeEquiv hI N n (Submodule.Quotient.mk x) =
      AdicCompletion.eval I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] N) n x :=
  tateAlgebraQuotientPowEquiv_mk hI _ n x

open RingHomClass (toRingHom)

/-- Transporting a finitely generated ideal along variable renaming `renameAlgEquiv e d` yields
the truncation isomorphism on modules over the renamed Tate algebra. -/
def tateAlgebraQuotientPowRenameEquiv
    {τ : Type*} (e : σ ≃ τ) (d : τ → ℝ)
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) (d ∘ e))} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) d) M]
    (n : ℕ) :
    (AdicCompletion
        (I.map (toRingHom (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e d))) M ⧸
        ((I.map (toRingHom (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e d))) ^ n •
          (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) d)
            (AdicCompletion
              (I.map (toRingHom (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e d))) M)))) ≃ₗ[
          MvPowerSeries.IsRestricted.subring (R := R) d]
      (M ⧸ ((I.map (toRingHom (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e d))) ^ n •
        (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) d) M))) :=
  tateAlgebraQuotientPowEquiv
    (hI.map (toRingHom (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e d))) M n

/-- Applying `tateAlgebraQuotientPowRenameEquiv` to a coset evaluates `AdicCompletion.eval`. -/
@[simp]
theorem tateAlgebraQuotientPowRenameEquiv_mk
    {τ : Type*} (e : σ ≃ τ) (d : τ → ℝ)
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) (d ∘ e))} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) d) M]
    (n : ℕ)
    (x : AdicCompletion
      (I.map (toRingHom (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e d))) M) :
    tateAlgebraQuotientPowRenameEquiv e d hI M n (Submodule.Quotient.mk x) =
      AdicCompletion.eval
        (I.map (toRingHom (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e d))) M n x :=
  tateAlgebraQuotientPowEquiv_mk _ M n x

/-- The inverse of `tateAlgebraQuotientPowRenameEquiv` maps `[m]` to `[AdicCompletion.of m]`. -/
@[simp]
theorem tateAlgebraQuotientPowRenameEquiv_symm_mk
    {τ : Type*} (e : σ ≃ τ) (d : τ → ℝ)
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) (d ∘ e))} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) d) M]
    (n : ℕ) (m : M) :
    (tateAlgebraQuotientPowRenameEquiv e d hI M n).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (AdicCompletion.of
        (I.map (toRingHom (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) e d))) M m) :=
  tateAlgebraQuotientPowEquiv_symm_mk _ M n m

/-- Transporting a finitely generated ideal along a restricted translation automorphism
`restrictedTranslateEquiv a ha` yields the truncation isomorphism at the translated ideal. -/
def tateAlgebraQuotientPowTranslateEquiv
    [CompleteSpace R] [NormOneClass R]
    {k : ℕ} {r : Fin k → ℝ} [∀ i, Fact (0 < r i)]
    (a : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i)
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) r)} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) r) M]
    (n : ℕ) :
    (AdicCompletion
        (I.map (toRingHom (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha))) M ⧸
        ((I.map (toRingHom (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha))) ^ n •
          (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) r)
            (AdicCompletion
              (I.map (toRingHom (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha))) M)))) ≃ₗ[
          MvPowerSeries.IsRestricted.subring (R := R) r]
      (M ⧸ ((I.map (toRingHom (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha))) ^ n •
        (⊤ : Submodule (MvPowerSeries.IsRestricted.subring (R := R) r) M))) :=
  tateAlgebraQuotientPowEquiv
    (hI.map (toRingHom (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha))) M n

/-- Applying `tateAlgebraQuotientPowTranslateEquiv` to a coset evaluates `AdicCompletion.eval`.
-/
@[simp]
theorem tateAlgebraQuotientPowTranslateEquiv_mk
    [CompleteSpace R] [NormOneClass R]
    {k : ℕ} {r : Fin k → ℝ} [∀ i, Fact (0 < r i)]
    (a : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i)
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) r)} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) r) M]
    (n : ℕ)
    (x : AdicCompletion
      (I.map (toRingHom (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha))) M) :
    tateAlgebraQuotientPowTranslateEquiv a ha hI M n (Submodule.Quotient.mk x) =
      AdicCompletion.eval
        (I.map (toRingHom (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha))) M n x :=
  tateAlgebraQuotientPowEquiv_mk _ M n x

/-- The inverse of `tateAlgebraQuotientPowTranslateEquiv` maps `[m]` to
`[AdicCompletion.of m]`. -/
@[simp]
theorem tateAlgebraQuotientPowTranslateEquiv_symm_mk
    [CompleteSpace R] [NormOneClass R]
    {k : ℕ} {r : Fin k → ℝ} [∀ i, Fact (0 < r i)]
    (a : Fin k → R) (ha : ∀ i, ‖a i‖ ≤ r i)
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) r)} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module (MvPowerSeries.IsRestricted.subring (R := R) r) M]
    (n : ℕ) (m : M) :
    (tateAlgebraQuotientPowTranslateEquiv a ha hI M n).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (AdicCompletion.of
        (I.map (toRingHom (TauCeti.MvPowerSeries.restrictedTranslateEquiv a ha))) M m) :=
  tateAlgebraQuotientPowEquiv_symm_mk _ M n m

/-- Transporting a finitely generated ideal of `R{∅}` along `isEmptyEquiv c : R{∅} ≃ₐ[R] R` yields
the `R`-linear truncation isomorphism on any `R`-module `M`. -/
def tateAlgebraQuotientPowIsEmptyEquiv
    [IsEmpty σ]
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    (AdicCompletion
        (I.map (toRingHom (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) c))) M ⧸
        ((I.map (toRingHom (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) c))) ^ n •
          (⊤ : Submodule R
            (AdicCompletion
              (I.map (toRingHom (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) c))) M)))) ≃ₗ[R]
      (M ⧸ ((I.map (toRingHom (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) c))) ^ n •
        (⊤ : Submodule R M))) :=
  AdicCompletion.quotientPowSMulTopLinearEquiv
    (hI.map (toRingHom (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) c))) M n

/-- Applying `tateAlgebraQuotientPowIsEmptyEquiv` to a coset evaluates `AdicCompletion.eval`. -/
@[simp]
theorem tateAlgebraQuotientPowIsEmptyEquiv_mk
    [IsEmpty σ]
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ)
    (x : AdicCompletion
      (I.map (toRingHom (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) c))) M) :
    tateAlgebraQuotientPowIsEmptyEquiv hI M n (Submodule.Quotient.mk x) =
      AdicCompletion.eval
        (I.map (toRingHom (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) c))) M n x :=
  AdicCompletion.quotientPowSMulTopLinearEquiv_mk _ M n x

/-- The inverse of `tateAlgebraQuotientPowIsEmptyEquiv` maps `[m]` to `[AdicCompletion.of m]`.
-/
@[simp]
theorem tateAlgebraQuotientPowIsEmptyEquiv_symm_mk
    [IsEmpty σ]
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) (m : M) :
    (tateAlgebraQuotientPowIsEmptyEquiv hI M n).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (AdicCompletion.of
        (I.map (toRingHom (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) c))) M m) :=
  AdicCompletion.quotientPowSMulTopLinearEquiv_symm_mk _ M n m

end TateQuotientPow

/-! ### 4. Finite-Free Base Change and Completed Bases over Tate Algebras -/

section TateBaseChange

variable {σ R : Type*} [NormedCommRing R] [IsUltrametricDist R] {c : σ → ℝ}

/-- Canonical `AdicCompletion I R{X/c}`-linear isomorphism
`AdicCompletion I R{X/c} ⊗[R] M ≃ₗ[AdicCompletion I R{X/c}] AdicCompletion I (R{X/c} ⊗[R] M)`
for any ideal `I` of `R{X/c}` and any finite free `R`-module `M`, obtained by composing
`AlgebraTensorModule.cancelBaseChange` with `AdicCompletion.ofTensorProductEquivOfFiniteFree`. -/
def adicCompletionFiniteFreeTateBaseChange
    (I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c))
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M] :
    AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c) ⊗[R] M ≃ₗ[
        AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c)]
      AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] M) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R
      (MvPowerSeries.IsRestricted.subring (R := R) c)
      (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c))
      (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c)) M).symm.trans
    (AdicCompletion.ofTensorProductEquivOfFiniteFree I
      (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] M))

/-- Definitional expansion of `adicCompletionFiniteFreeTateBaseChange`. -/
theorem adicCompletionFiniteFreeTateBaseChange_def
    (I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c))
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M] :
    adicCompletionFiniteFreeTateBaseChange I M =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R
          (MvPowerSeries.IsRestricted.subring (R := R) c)
          (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c))
          (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c)) M).symm.trans
        (AdicCompletion.ofTensorProductEquivOfFiniteFree I
          (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] M)) := by
  rfl

/-- Action of `adicCompletionFiniteFreeTateBaseChange` on a pure tensor `a ⊗ₜ m`. -/
@[simp]
theorem adicCompletionFiniteFreeTateBaseChange_tmul
    (I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c))
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
    (a : AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c)) (m : M) :
    adicCompletionFiniteFreeTateBaseChange I M (a ⊗ₜ[R] m) =
      a • AdicCompletion.of I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] M)
        ((1 : MvPowerSeries.IsRestricted.subring (R := R) c) ⊗ₜ[R] m) := by
  simp [adicCompletionFiniteFreeTateBaseChange]

/-- Action of the inverse of `adicCompletionFiniteFreeTateBaseChange` on
`AdicCompletion.of I (T ⊗[R] M) (t ⊗ₜ m)`. -/
@[simp]
theorem adicCompletionFiniteFreeTateBaseChange_symm_of
    (I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c))
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
    (t : MvPowerSeries.IsRestricted.subring (R := R) c) (m : M) :
    (adicCompletionFiniteFreeTateBaseChange I M).symm
        (AdicCompletion.of I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] M) (t ⊗ₜ[R] m)) =
      algebraMap (MvPowerSeries.IsRestricted.subring (R := R) c)
          (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c)) t ⊗ₜ[R] m := by
  rw [LinearEquiv.symm_apply_eq, adicCompletionFiniteFreeTateBaseChange_tmul,
    algebraMap_smul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Given a finite `R`-basis `b : Module.Basis ι R M`, its scalar extension to `R{X/c}` induces
the completed `AdicCompletion I R{X/c}`-basis of `AdicCompletion I (R{X/c} ⊗[R] M)`. -/
def tateBaseChangeAdicBasis
    {ι M : Type*} [Finite ι] [AddCommGroup M] [Module R M]
    (I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c))
    (b : Module.Basis ι R M) :
    Module.Basis ι
      (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c))
      (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] M)) :=
  AdicCompletion.basis I (b.baseChange (MvPowerSeries.IsRestricted.subring (R := R) c))

/-- Definitional expansion of `tateBaseChangeAdicBasis`. -/
theorem tateBaseChangeAdicBasis_def
    {ι M : Type*} [Finite ι] [AddCommGroup M] [Module R M]
    (I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c))
    (b : Module.Basis ι R M) :
    tateBaseChangeAdicBasis I b =
      AdicCompletion.basis I (b.baseChange (MvPowerSeries.IsRestricted.subring (R := R) c)) := by
  rfl

/-- The `i`-th vector of `tateBaseChangeAdicBasis I b` is `of I (T ⊗[R] M) (1 ⊗ₜ b i)`. -/
@[simp]
theorem tateBaseChangeAdicBasis_apply
    {ι M : Type*} [Finite ι] [AddCommGroup M] [Module R M]
    (I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c))
    (b : Module.Basis ι R M) (i : ι) :
    tateBaseChangeAdicBasis I b i =
      AdicCompletion.of I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] M)
        ((1 : MvPowerSeries.IsRestricted.subring (R := R) c) ⊗ₜ[R] b i) := by
  simp [tateBaseChangeAdicBasis]

/-- Coordinates of `of I (T ⊗[R] M) (t ⊗ₜ m)` in `tateBaseChangeAdicBasis I b`. -/
@[simp]
theorem tateBaseChangeAdicBasis_repr_of
    {ι M : Type*} [Finite ι] [AddCommGroup M] [Module R M]
    (I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c))
    (b : Module.Basis ι R M)
    (t : MvPowerSeries.IsRestricted.subring (R := R) c) (m : M) (i : ι) :
    (tateBaseChangeAdicBasis I b).repr
        (AdicCompletion.of I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] M) (t ⊗ₜ[R] m))
        i =
      algebraMap (MvPowerSeries.IsRestricted.subring (R := R) c)
        (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c))
        (b.repr m i • t) := by
  simp [tateBaseChangeAdicBasis, Algebra.smul_def, mul_comm]

/-- For every proper ideal `I ≠ ⊤` of `R{X/c}` and every finite free `R`-module `M`, the
`I`-adic completion of `R{X/c} ⊗[R] M` has the same `Module.finrank` over `AdicCompletion I R{X/c}`
as `M` has over `R`. -/
theorem finrank_adicCompletion_tateBaseChange_of_ne_top
    {I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c)} (hI : I ≠ ⊤)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M] :
    Module.finrank (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c))
        (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] M)) =
      Module.finrank R M := by
  have : Nontrivial (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c)) :=
    AdicCompletion.nontrivial_iff.mpr hI
  have : Nontrivial (MvPowerSeries.IsRestricted.subring (R := R) c) :=
    ⟨⟨0, 1, fun h01 ↦ hI (Ideal.eq_top_of_isUnit_mem I (h01 ▸ I.zero_mem) isUnit_one)⟩⟩
  have : Nontrivial R :=
    (algebraMap R (MvPowerSeries.IsRestricted.subring (R := R) c)).domain_nontrivial
  let b := Module.Free.chooseBasis R M
  have h1 :
      Module.finrank (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c))
          (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] M)) =
        Fintype.card (Module.Free.ChooseBasisIndex R M) :=
    AdicCompletion.finrank_eq_card_basis_of_ne_top hI
      (b.baseChange (MvPowerSeries.IsRestricted.subring (R := R) c))
  rw [h1, Module.finrank_eq_card_basis b]

/-- When `σ` is empty, `R{∅} ≃ₐ[R] R` identifies the base-changed module `R{∅} ⊗[R] M` with `M`
as `R`-modules, compatibly with `adicCompletionFiniteFreeTateBaseChange`. -/
def tateBaseChangeIsEmptyLinearEquiv
    [IsEmpty σ] (M : Type*) [AddCommGroup M] [Module R M] :
    (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] M) ≃ₗ[R] M :=
  (AlgebraTensorModule.congr
      (MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) c).toLinearEquiv
      (LinearEquiv.refl R M)).trans
    (TensorProduct.lid R M)

/-- Action of `tateBaseChangeIsEmptyLinearEquiv` on a pure tensor `t ⊗ₜ m`. -/
@[simp]
theorem tateBaseChangeIsEmptyLinearEquiv_tmul
    [IsEmpty σ] (M : Type*) [AddCommGroup M] [Module R M]
    (t : MvPowerSeries.IsRestricted.subring (R := R) c) (m : M) :
    tateBaseChangeIsEmptyLinearEquiv (c := c) M (t ⊗ₜ[R] m) =
      MvPowerSeries.IsRestricted.isEmptyEquiv (R := R) c t • m := by
  simp [tateBaseChangeIsEmptyLinearEquiv]

/-- The inverse of `tateBaseChangeIsEmptyLinearEquiv` maps `m` to `1 ⊗ₜ m`. -/
@[simp]
theorem tateBaseChangeIsEmptyLinearEquiv_symm_apply
    [IsEmpty σ] (M : Type*) [AddCommGroup M] [Module R M] (m : M) :
    (tateBaseChangeIsEmptyLinearEquiv (c := c) M).symm m =
      (1 : MvPowerSeries.IsRestricted.subring (R := R) c) ⊗ₜ[R] m := by
  simp [tateBaseChangeIsEmptyLinearEquiv]

/-- Compatibility of `adicCompletionFiniteFreeTateBaseChange` with `isEmptyEquiv`: when `σ` is
empty and `M` is finite free over `R`, the inverse of `adicCompletionFiniteFreeTateBaseChange`
maps `of I (R{∅} ⊗[R] M) (t ⊗ₜ m)` to `1 ⊗ₜ (tateBaseChangeIsEmptyLinearEquiv M (t ⊗ₜ m))`. -/
theorem adicCompletion_tateBaseChange_isEmpty_of_symm
    [IsEmpty σ]
    (I : Ideal (MvPowerSeries.IsRestricted.subring (R := R) c))
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
    (t : MvPowerSeries.IsRestricted.subring (R := R) c) (m : M) :
    (adicCompletionFiniteFreeTateBaseChange I M).symm
        (AdicCompletion.of I (MvPowerSeries.IsRestricted.subring (R := R) c ⊗[R] M) (t ⊗ₜ[R] m)) =
      (1 : AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c)) ⊗ₜ[R]
        tateBaseChangeIsEmptyLinearEquiv (c := c) M (t ⊗ₜ[R] m) := by
  rw [adicCompletionFiniteFreeTateBaseChange_symm_of, tateBaseChangeIsEmptyLinearEquiv_tmul,
    ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    IsScalarTower.algebraMap_apply R (MvPowerSeries.IsRestricted.subring (R := R) c)
      (AdicCompletion I (MvPowerSeries.IsRestricted.subring (R := R) c))]
  congr 2
  rw [← MvPowerSeries.IsRestricted.isEmptyEquiv_symm_apply, AlgEquiv.symm_apply_apply]

end TateBaseChange

/-! ### 5. Multivariate Characterization of Weierstrass Distinguishedness -/

section WeierstrassDistinguished

variable {σ R : Type*} [NormedCommRing R] [IsUltrametricDist R]
variable {c : Option σ → ℝ} [∀ i, Fact (0 < c i)]

private theorem weighted_coeff_optionElim
    (f : MvPowerSeries.IsRestricted.subring (R := R) c) (n : ℕ) (u : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff u
        ((PowerSeries.coeff n
          (MvPowerSeries.restrictedOptionEquiv f :
            PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) :
          MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i))) :
          MvPowerSeries σ R)‖ *
        u.prod (fun i k ↦ c (some i) ^ k) * c none ^ n =
      ‖MvPowerSeries.coeff (u.optionElim n) (f : MvPowerSeries (Option σ) R)‖ *
        (u.optionElim n).prod (c · ^ ·) := by
  rw [MvPowerSeries.coeff_restrictedOptionEquiv]
  exact MvPowerSeries.norm_coeff_coeff_optionEquivLeft_mul_prod_mul_pow
    (f : MvPowerSeries (Option σ) R) n u

/-- **Multivariate coefficient characterization of Weierstrass distinguishedness**:
a restricted power series `f ∈ R{X/c}` in `Option σ` has iterated univariate series
`restrictedOptionEquiv f` distinguished of degree `s` at radius `c none` if and only if
(1) some monomial `t` with `t none = s` attains the Gauss norm `‖f‖`, and
(2) every monomial `t` with `t none > s` has weighted norm strictly less than `‖f‖`. -/
theorem weierstrassDistinguished_restricted_iff {s : ℕ}
    (f : MvPowerSeries.IsRestricted.subring (R := R) c) :
    TauCeti.PowerSeries.IsDistinguished (c none) s
        (MvPowerSeries.restrictedOptionEquiv f :
          PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) ↔
      (∃ t : Option σ →₀ ℕ, t none = s ∧
        ‖MvPowerSeries.coeff t (f : MvPowerSeries (Option σ) R)‖ * t.prod (c · ^ ·) = ‖f‖) ∧
      (∀ t : Option σ →₀ ℕ, s < t none →
        ‖MvPowerSeries.coeff t (f : MvPowerSeries (Option σ) R)‖ * t.prod (c · ^ ·) < ‖f‖) := by
  set F : PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i))) :=
    (MvPowerSeries.restrictedOptionEquiv f :
      PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i))))
  have hgauss : F.gaussNorm norm (c none) = ‖f‖ := by
    rw [← TauCeti.PowerSeries.norm_eq_gaussNorm (MvPowerSeries.restrictedOptionEquiv f),
      MvPowerSeries.norm_restrictedOptionEquiv]
  have hc_pos : 0 < c none := Fact.out
  constructor
  · intro hD
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu⟩ :=
        MvPowerSeries.IsRestricted.exists_achievesGaussNorm (PowerSeries.coeff s F).property
      refine ⟨u.optionElim s, Finsupp.optionElim_apply_none s u, ?_⟩
      rw [← weighted_coeff_optionElim f s u]
      have hu' :
          ‖MvPowerSeries.coeff u ((PowerSeries.coeff s F :
              MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i))) :
              MvPowerSeries σ R)‖ *
            u.prod (fun i k ↦ c (some i) ^ k) = ‖PowerSeries.coeff s F‖ := by
        simpa [MvPowerSeries.AchievesGaussNorm, ← MvPowerSeries.norm_eq_gaussNorm] using hu
      rw [hu', hD.norm_coeff_mul_pow_eq, hgauss]
    · intro t ht
      have htEq : t = t.some.optionElim (t none) := (Finsupp.optionElim_some t).symm
      rw [htEq, ← weighted_coeff_optionElim f (t none) t.some]
      have hle :
          ‖MvPowerSeries.coeff t.some ((PowerSeries.coeff (t none) F :
              MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i))) :
              MvPowerSeries σ R)‖ *
            t.some.prod (fun i k ↦ c (some i) ^ k) ≤ ‖PowerSeries.coeff (t none) F‖ :=
        MvPowerSeries.norm_coeff_mul_prod_le (PowerSeries.coeff (t none) F) t.some
      exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hc_pos.le _)).trans_lt
        (hgauss ▸ hD.norm_coeff_mul_pow_lt (t none) ht)
  · rintro ⟨⟨t, hts, htNorm⟩, hlt⟩
    refine ⟨?_, ?_⟩
    · rw [hgauss]
      refine le_antisymm ?_ ?_
      · have hle := TauCeti.PowerSeries.norm_coeff_mul_pow_le
          (MvPowerSeries.restrictedOptionEquiv f) s
        rwa [MvPowerSeries.norm_restrictedOptionEquiv] at hle
      · have htEq : t = t.some.optionElim s := by
          rw [← hts]
          exact (Finsupp.optionElim_some t).symm
        rw [← htNorm, htEq, ← weighted_coeff_optionElim f s t.some]
        exact mul_le_mul_of_nonneg_right
          (MvPowerSeries.norm_coeff_mul_prod_le (PowerSeries.coeff s F) t.some)
          (pow_nonneg hc_pos.le _)
    · intro m hm
      rw [hgauss]
      obtain ⟨u, hu⟩ :=
        MvPowerSeries.IsRestricted.exists_achievesGaussNorm (PowerSeries.coeff m F).property
      have hu' :
          ‖MvPowerSeries.coeff u ((PowerSeries.coeff m F :
              MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i))) :
              MvPowerSeries σ R)‖ *
            u.prod (fun i k ↦ c (some i) ^ k) = ‖PowerSeries.coeff m F‖ := by
        simpa [MvPowerSeries.AchievesGaussNorm, ← MvPowerSeries.norm_eq_gaussNorm] using hu
      rw [← hu', weighted_coeff_optionElim f m u]
      exact hlt (u.optionElim m) (by simpa [Finsupp.optionElim_apply_none] using hm)

/-- The Weierstrass distinguished degree of a restricted power series is unique. -/
theorem weierstrassDistinguished_restricted_unique {s₁ s₂ : ℕ}
    {f : MvPowerSeries.IsRestricted.subring (R := R) c}
    (h₁ : TauCeti.PowerSeries.IsDistinguished (c none) s₁
      (MvPowerSeries.restrictedOptionEquiv f :
        PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))))
    (h₂ : TauCeti.PowerSeries.IsDistinguished (c none) s₂
      (MvPowerSeries.restrictedOptionEquiv f :
        PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i))))) :
    s₁ = s₂ :=
  h₁.unique h₂

/-- Every nonzero restricted power series in `Option σ` is Weierstrass distinguished in the
separated variable `none` of a unique degree `s : ℕ`. -/
theorem exists_weierstrassDistinguished_restricted
    {f : MvPowerSeries.IsRestricted.subring (R := R) c} (hf : f ≠ 0) :
    ∃! s : ℕ, TauCeti.PowerSeries.IsDistinguished (c none) s
      (MvPowerSeries.restrictedOptionEquiv f :
        PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) := by
  have hF0 :
      (MvPowerSeries.restrictedOptionEquiv f :
          PowerSeries
            (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) ≠ 0 := by
    intro h0
    apply hf
    exact MvPowerSeries.restrictedOptionEquiv.injective
      (Subtype.ext (by simpa only [map_zero, ZeroMemClass.coe_zero] using h0))
  obtain ⟨s, hs⟩ := TauCeti.PowerSeries.exists_isDistinguished (Fact.out : 0 < c none)
    (MvPowerSeries.restrictedOptionEquiv f).2 hF0
  exact ⟨s, hs, fun t ht ↦ ht.unique hs⟩

/-- **Product law for Weierstrass distinguished restricted series**: over a coefficient ring with
multiplicative norm, the product of series distinguished of degrees `s₁` and `s₂` is distinguished
of degree `s₁ + s₂`. -/
theorem weierstrassDistinguished_restricted_mul [NormMulClass R] {s₁ s₂ : ℕ}
    {f g : MvPowerSeries.IsRestricted.subring (R := R) c}
    (hf : TauCeti.PowerSeries.IsDistinguished (c none) s₁
      (MvPowerSeries.restrictedOptionEquiv f :
        PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))))
    (hg : TauCeti.PowerSeries.IsDistinguished (c none) s₂
      (MvPowerSeries.restrictedOptionEquiv g :
        PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i))))) :
    TauCeti.PowerSeries.IsDistinguished (c none) (s₁ + s₂)
      (MvPowerSeries.restrictedOptionEquiv (f * g) :
        PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) := by
  have hmul :
      (MvPowerSeries.restrictedOptionEquiv (f * g) :
          PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) =
        (MvPowerSeries.restrictedOptionEquiv f :
          PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) *
        (MvPowerSeries.restrictedOptionEquiv g :
          PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) := by
    rw [map_mul, Subring.coe_mul]
  rw [hmul]
  exact hf.mul hg Fact.out (norm_mul _ _)

/-- **Invariance of Weierstrass distinguishedness under variable renaming fixing `none`**:
reindexing the remaining variables by `e : σ ≃ τ` via `Equiv.optionCongr e` preserves
Weierstrass distinguishedness and its degree. -/
theorem weierstrassDistinguished_restricted_renameOption
    {τ : Type*} (e : σ ≃ τ) (d : Option τ → ℝ) [∀ i, Fact (0 < d i)] {s : ℕ}
    (f : MvPowerSeries.IsRestricted.subring (R := R) (d ∘ Equiv.optionCongr e)) :
    TauCeti.PowerSeries.IsDistinguished (d none) s
        (MvPowerSeries.restrictedOptionEquiv
            (MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) (Equiv.optionCongr e) d f) :
          PowerSeries
            (MvPowerSeries.IsRestricted.subring (R := R) (fun i : τ ↦ d (some i)))) ↔
      TauCeti.PowerSeries.IsDistinguished ((d ∘ Equiv.optionCongr e) none) s
        (MvPowerSeries.restrictedOptionEquiv f :
          PowerSeries
            (MvPowerSeries.IsRestricted.subring (R := R)
              (fun i : σ ↦ (d ∘ Equiv.optionCongr e) (some i)))) := by
  rw [weierstrassDistinguished_restricted_iff, weierstrassDistinguished_restricted_iff]
  have hnorm :
      ‖MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) (Equiv.optionCongr e) d f‖ = ‖f‖ :=
    MvPowerSeries.IsRestricted.norm_renameAlgEquiv (Equiv.optionCongr e) d f
  have hprod (t : Option σ →₀ ℕ) :
      (t.equivMapDomain (Equiv.optionCongr e)).prod (d · ^ ·) =
        t.prod ((d ∘ Equiv.optionCongr e) · ^ ·) := by
    rw [Finsupp.prod_equivMapDomain]
    rfl
  have hcoeff (u : Option τ →₀ ℕ) :
      MvPowerSeries.coeff u
          ((MvPowerSeries.IsRestricted.renameAlgEquiv (R := R) (Equiv.optionCongr e) d f :
            MvPowerSeries.IsRestricted.subring (R := R) d) : MvPowerSeries (Option τ) R) =
        MvPowerSeries.coeff (u.equivMapDomain (Equiv.optionCongr e).symm)
          (f : MvPowerSeries (Option σ) R) :=
    MvPowerSeries.IsRestricted.coeff_renameAlgEquiv (Equiv.optionCongr e) d f u
  have hsymm_none : (Equiv.optionCongr e).symm none = none :=
    (Equiv.symm_apply_eq (Equiv.optionCongr e)).mpr rfl
  have hmap_symm (u : Option τ →₀ ℕ) :
      (u.equivMapDomain (Equiv.optionCongr e).symm).equivMapDomain (Equiv.optionCongr e) = u := by
    rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl]
  have hsymm_map (t : Option σ →₀ ℕ) :
      (t.equivMapDomain (Equiv.optionCongr e)).equivMapDomain (Equiv.optionCongr e).symm = t := by
    rw [← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm, Finsupp.equivMapDomain_refl]
  constructor
  · rintro ⟨⟨u, hu, huNorm⟩, hlt⟩
    refine ⟨⟨u.equivMapDomain (Equiv.optionCongr e).symm, ?_, ?_⟩, ?_⟩
    · simpa [Finsupp.equivMapDomain_apply] using hu
    · rw [← hprod, hmap_symm u, ← hcoeff u, huNorm, hnorm]
    · intro t ht
      have h := hlt (t.equivMapDomain (Equiv.optionCongr e))
        (by simpa [Finsupp.equivMapDomain_apply, hsymm_none] using ht)
      rw [hcoeff, hsymm_map t, hnorm, hprod] at h
      exact h
  · rintro ⟨⟨t, ht, htNorm⟩, hlt⟩
    refine ⟨⟨t.equivMapDomain (Equiv.optionCongr e), ?_, ?_⟩, ?_⟩
    · simpa [Finsupp.equivMapDomain_apply, hsymm_none] using ht
    · rw [hcoeff, hsymm_map t, hnorm, hprod, htNorm]
    · intro u hu
      have h := hlt (u.equivMapDomain (Equiv.optionCongr e).symm)
        (by simpa [Finsupp.equivMapDomain_apply] using hu)
      rw [hcoeff, hnorm]
      rwa [← hprod, hmap_symm u] at h

/-- **Weierstrass division from multivariate distinguishedness**: over a complete ultrametric
ring with multiplicative norm, a restricted series `g` satisfying the multivariate distinguishedness
condition of degree `s` with a unit `s`-th slice admits unique Weierstrass division with the exact
ultrametric norm identity `‖g * q + r‖ = max (‖g‖ * ‖q‖) ‖r‖`. -/
theorem weierstrassDivision_of_restricted_distinguished_isUnit
    [CompleteSpace R] [NormMulClass R] {s : ℕ}
    {g : MvPowerSeries.IsRestricted.subring (R := R) c}
    (hgDist :
      (∃ t : Option σ →₀ ℕ, t none = s ∧
        ‖MvPowerSeries.coeff t (g : MvPowerSeries (Option σ) R)‖ * t.prod (c · ^ ·) = ‖g‖) ∧
      (∀ t : Option σ →₀ ℕ, s < t none →
        ‖MvPowerSeries.coeff t (g : MvPowerSeries (Option σ) R)‖ * t.prod (c · ^ ·) < ‖g‖))
    (hgUnit : IsUnit (PowerSeries.coeff s
      (MvPowerSeries.restrictedOptionEquiv g :
        PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i))))))
    (f : MvPowerSeries.IsRestricted.subring (R := R) c) :
    (∃! p : MvPowerSeries.IsRestricted.subring (R := R) c ×
        MvPowerSeries.IsRestricted.subring (R := R) c,
      (∀ t : Option σ →₀ ℕ, s ≤ t none →
        MvPowerSeries.coeff t (p.2 : MvPowerSeries (Option σ) R) = 0) ∧
      g * p.1 + p.2 = f) ∧
    (∀ q r : MvPowerSeries.IsRestricted.subring (R := R) c,
      (∀ t : Option σ →₀ ℕ, s ≤ t none →
        MvPowerSeries.coeff t (r : MvPowerSeries (Option σ) R) = 0) →
      ‖g * q + r‖ = max (‖g‖ * ‖q‖) ‖r‖) := by
  have hgMul :
      TauCeti.PowerSeries.IsMulDistinguished (c none) s
        (MvPowerSeries.restrictedOptionEquiv g :
          PowerSeries
            (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) :=
    TauCeti.PowerSeries.isMulDistinguished_iff_isUnit.mpr
      ⟨(weierstrassDistinguished_restricted_iff g).mpr hgDist, hgUnit⟩
  exact ⟨TauCeti.MvPowerSeries.existsUnique_mul_add_eq_of_isMulDistinguished hgMul f,
    fun q r hr ↦ TauCeti.MvPowerSeries.norm_mul_add_eq_max_of_isMulDistinguished hgMul q hr⟩

/-- **Weierstrass preparation from multivariate distinguishedness**: over a complete ultrametric
ring with multiplicative norm, a restricted series `g` satisfying the multivariate distinguishedness
condition of degree `s` with a unit `s`-th slice factors as a unit `e` times a monic polynomial `ω`
of degree `s` in the separated variable whose Gauss norm is `c none ^ s`. -/
theorem weierstrassPreparation_of_restricted_distinguished_isUnit
    [CompleteSpace R] [NormMulClass R] {s : ℕ}
    {g : MvPowerSeries.IsRestricted.subring (R := R) c}
    (hgDist :
      (∃ t : Option σ →₀ ℕ, t none = s ∧
        ‖MvPowerSeries.coeff t (g : MvPowerSeries (Option σ) R)‖ * t.prod (c · ^ ·) = ‖g‖) ∧
      (∀ t : Option σ →₀ ℕ, s < t none →
        ‖MvPowerSeries.coeff t (g : MvPowerSeries (Option σ) R)‖ * t.prod (c · ^ ·) < ‖g‖))
    (hgUnit : IsUnit (PowerSeries.coeff s
      (MvPowerSeries.restrictedOptionEquiv g :
        PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))))) :
    ∃ (e p : MvPowerSeries.IsRestricted.subring (R := R) c)
      (ω : Polynomial (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))),
      IsUnit e ∧ ω.IsMonicOfDegree s ∧
        (MvPowerSeries.restrictedOptionEquiv p :
          PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) =
          (ω : PowerSeries
            (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) ∧
        ‖p‖ = c none ^ s ∧ e * p = g := by
  have hgMul :
      TauCeti.PowerSeries.IsMulDistinguished (c none) s
        (MvPowerSeries.restrictedOptionEquiv g :
          PowerSeries
            (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) :=
    TauCeti.PowerSeries.isMulDistinguished_iff_isUnit.mpr
      ⟨(weierstrassDistinguished_restricted_iff g).mpr hgDist, hgUnit⟩
  obtain ⟨e, ω, he, hω, hnorm, heω⟩ :=
    TauCeti.MvPowerSeries.exists_isNormMulUnit_isMonicOfDegree_mul_eq_of_isMulDistinguished hgMul
  refine ⟨e, MvPowerSeries.restrictedOptionEquiv.symm
      (TauCeti.PowerSeries.polynomialToRestricted (c none) ω), ω, he.isUnit, hω, ?_, hnorm, heω⟩
  rw [AlgEquiv.apply_symm_apply, TauCeti.PowerSeries.coe_polynomialToRestricted]

/-- **Triangular distinguishing automorphism in multivariate coefficient form** over a complete
ultrametric ring with `‖1‖ = 1`: every nonzero unit-radius restricted series in finitely many
variables `Option σ` can be carried by an isometric `R`-algebra automorphism to a series satisfying
the multivariate distinguishedness condition. -/
theorem exists_isometry_algEquiv_weierstrassDistinguished_restricted
    [NormOneClass R] [Finite σ]
    (f : MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Option σ ↦ (1 : ℝ)))
    (hf : f ≠ 0) :
    ∃ (φ : MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Option σ ↦ (1 : ℝ)) ≃ₐ[R]
        MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Option σ ↦ (1 : ℝ)))
      (s : ℕ),
      (∀ x, ‖φ x‖ = ‖x‖) ∧
      (∃ t : Option σ →₀ ℕ, t none = s ∧
        ‖MvPowerSeries.coeff t (φ f : MvPowerSeries (Option σ) R)‖ = ‖f‖) ∧
      (∀ t : Option σ →₀ ℕ, s < t none →
        ‖MvPowerSeries.coeff t (φ f : MvPowerSeries (Option σ) R)‖ < ‖f‖) := by
  obtain ⟨α, hα, s, _, _, hd, _⟩ :=
    TauCeti.MvPowerSeries.exists_restrictedTriangularEquiv_isDistinguished f hf
  refine ⟨TauCeti.MvPowerSeries.restrictedTriangularEquiv α hα, s,
    TauCeti.MvPowerSeries.norm_restrictedTriangularEquiv α hα, ?_⟩
  have hiff := (weierstrassDistinguished_restricted_iff
    (c := fun _ : Option σ ↦ (1 : ℝ)) (TauCeti.MvPowerSeries.restrictedTriangularEquiv α hα f)).mp
    hd
  have hnorm : ‖TauCeti.MvPowerSeries.restrictedTriangularEquiv α hα f‖ = ‖f‖ :=
    TauCeti.MvPowerSeries.norm_restrictedTriangularEquiv α hα f
  simpa [hnorm] using hiff

/-- **Distinguishing automorphism with unit slice over a complete nonarchimedean field**:
every nonzero element of the unit-radius Tate algebra in `Option σ` (for finite `σ`) is carried by
a `K`-algebra automorphism to a series satisfying both the multivariate distinguishedness condition
and invertibility of its distinguished slice. -/
theorem exists_algEquiv_weierstrassDistinguished_restricted
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Finite σ]
    (f : MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Option σ ↦ (1 : ℝ)))
    (hf : f ≠ 0) :
    ∃ (φ : MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Option σ ↦ (1 : ℝ)) ≃ₐ[K]
        MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Option σ ↦ (1 : ℝ)))
      (s : ℕ),
      ((∃ t : Option σ →₀ ℕ, t none = s ∧
        ‖MvPowerSeries.coeff t (φ f : MvPowerSeries (Option σ) K)‖ = ‖φ f‖) ∧
      (∀ t : Option σ →₀ ℕ, s < t none →
        ‖MvPowerSeries.coeff t (φ f : MvPowerSeries (Option σ) K)‖ < ‖φ f‖)) ∧
      IsUnit (PowerSeries.coeff s
        (MvPowerSeries.restrictedOptionEquiv (φ f) :
          PowerSeries (MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ))))) := by
  obtain ⟨φ, s, hd, hunit⟩ :=
    TauCeti.MvPowerSeries.exists_algEquiv_isDistinguished_isUnit f hf
  refine ⟨φ, s, ?_, hunit⟩
  have hiff := (weierstrassDistinguished_restricted_iff (c := fun _ : Option σ ↦ (1 : ℝ)) (φ f)).mp
    hd
  simpa using hiff

end WeierstrassDistinguished

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Witness 1**: For every ultrametric normed commutative ring `R` with `‖1‖ = 1` and every
positive polyradius `c : Option σ → ℝ`, the monomial `(X none) ^ s` is Weierstrass distinguished of
degree `s` via `weierstrassDistinguished_restricted_iff`. -/
theorem weierstrassDistinguished_X_none_pow
    {σ R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
    (c : Option σ → ℝ) [∀ i, Fact (0 < c i)] (s : ℕ) :
    TauCeti.PowerSeries.IsDistinguished (c none) s
      (MvPowerSeries.restrictedOptionEquiv
          ((⟨MvPowerSeries.X none, MvPowerSeries.isRestricted_X c none⟩ :
            MvPowerSeries.IsRestricted.subring (R := R) c) ^ s) :
        PowerSeries (MvPowerSeries.IsRestricted.subring (R := R) (fun i : σ ↦ c (some i)))) := by
  classical
  set x : MvPowerSeries.IsRestricted.subring (R := R) c :=
    ⟨MvPowerSeries.X none, MvPowerSeries.isRestricted_X c none⟩
  have hcoe : ((x ^ s : MvPowerSeries.IsRestricted.subring (R := R) c) :
      MvPowerSeries (Option σ) R) = MvPowerSeries.monomial (Finsupp.single none s) (1 : R) := by
    rw [SubmonoidClass.coe_pow]
    change (MvPowerSeries.X none : MvPowerSeries (Option σ) R) ^ s = _
    rw [MvPowerSeries.X_pow_eq]
  have hprod : (Finsupp.single none s).prod (c · ^ ·) = c none ^ s := by
    simp [Finsupp.prod_single_index]
  have hnorm : ‖x ^ s‖ = c none ^ s := by
    have hEq : x ^ s =
        ⟨MvPowerSeries.monomial (Finsupp.single none s) (1 : R),
          MvPowerSeries.isRestricted_monomial c (Finsupp.single none s) 1⟩ :=
      Subtype.ext hcoe
    rw [hEq, MvPowerSeries.norm_monomial, norm_one, one_mul, hprod]
  rw [weierstrassDistinguished_restricted_iff]
  refine ⟨⟨Finsupp.single none s, by simp, ?_⟩, fun t ht ↦ ?_⟩
  · rw [hcoe, MvPowerSeries.coeff_monomial_same, norm_one, one_mul, hprod, hnorm]
  · have hne : t ≠ Finsupp.single none s := by
      intro hEq
      have : t none = s := by simp [hEq]
      omega
    rw [hcoe, MvPowerSeries.coeff_monomial_ne hne, norm_zero, zero_mul, hnorm]
    exact pow_pos (Fact.out : 0 < c none) s

/-- **Witness 2 (parametric)**: Over any nontrivial ultrametric normed commutative ring `R`, in the
two-variable Tate algebra `T = R{X₀, X₁}`, the principal ideal `I = (X₀)` is finitely generated and
proper, the completed base change of `Fin n → R` has `Module.finrank` equal to `n`, and
`tateAlgebraQuotientPowEquiv` provides a `T`-linear truncation isomorphism for every `k : ℕ`. -/
theorem witness_tateBaseChange_finrank_and_quotient
    (R : Type*) [NormedCommRing R] [IsUltrametricDist R] [Nontrivial R] (n k : ℕ) :
    let T := MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin 2 ↦ (1 : ℝ))
    let x0 : T := ⟨MvPowerSeries.X (0 : Fin 2), MvPowerSeries.isRestricted_X _ 0⟩
    let I : Ideal T := Ideal.span {x0}
    I.FG ∧ I ≠ ⊤ ∧
      Module.finrank (AdicCompletion I T) (AdicCompletion I (T ⊗[R] (Fin n → R))) = n ∧
      Nonempty
        ((AdicCompletion I T ⧸ (I ^ k • (⊤ : Submodule T (AdicCompletion I T)))) ≃ₗ[T]
          (T ⧸ (I ^ k • (⊤ : Submodule T T)))) := by
  dsimp only
  set T := MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin 2 ↦ (1 : ℝ))
  set x0 : T := ⟨MvPowerSeries.X (0 : Fin 2), MvPowerSeries.isRestricted_X _ 0⟩
  set I : Ideal T := Ideal.span {x0}
  have hFG : I.FG := ⟨{x0}, by simp [I]⟩
  have hneTop : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : T) ∈ I := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨q, hq⟩ := h1
    have hconst := congrArg
      (fun a : T ↦ MvPowerSeries.constantCoeff (a : MvPowerSeries (Fin 2) R)) hq
    simp [x0] at hconst
  refine ⟨hFG, hneTop, ?_, ⟨tateAlgebraQuotientPowEquiv hFG T k⟩⟩
  rw [finrank_adicCompletion_tateBaseChange_of_ne_top hneTop (Fin n → R),
    Module.finrank_fin_fun]

/-- **Witness 2 (concrete non-vacuity)**: There exists a complete ultrametric normed field `K`
(instantiated by `ℚ_[2]`) satisfying the hypotheses and conclusions of
`witness_tateBaseChange_finrank_and_quotient`, together with a proper finitely generated ideal
`I = (X₀)` in `K{X₀, X₁}` and `Module.finrank = n`. -/
theorem witness_exists_padic_tateBaseChange_and_quotient (n k : ℕ) :
    ∃ (K : Type) (_ : NormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K),
      let T := MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 2 ↦ (1 : ℝ))
      let x0 : T := ⟨MvPowerSeries.X (0 : Fin 2), MvPowerSeries.isRestricted_X _ 0⟩
      let I : Ideal T := Ideal.span {x0}
      I.FG ∧ I ≠ ⊤ ∧
        Module.finrank (AdicCompletion I T) (AdicCompletion I (T ⊗[K] (Fin n → K))) = n ∧
        Nonempty
          ((AdicCompletion I T ⧸ (I ^ k • (⊤ : Submodule T (AdicCompletion I T)))) ≃ₗ[T]
            (T ⧸ (I ^ k • (⊤ : Submodule T T)))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨ℚ_[2], inferInstance, inferInstance, inferInstance,
    witness_tateBaseChange_finrank_and_quotient ℚ_[2] n k⟩

/-- **Witness 3**: Concrete `Fin 2` swap witness instantiating both
`restrictedRename_comp_analyticSubst` and `restrictedTranslate_groupAction_simp` on `X 0` over a
complete ultrametric normed field `K` (instantiated by `ℚ_[2]` with nontrivial translations
`a = ![2, 4]`, `b = ![4, 2]`). -/
theorem witness_fin2_swap_analyticSubst_and_translate :
    ∃ (K : Type) (_ : NormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (a b : Fin 2 → K) (ha : ∀ i, ‖a i‖ ≤ (1 : ℝ)) (hb : ∀ i, ‖b i‖ ≤ (1 : ℝ)),
      a 0 ≠ 0 ∧ b 0 ≠ 0 ∧ a 0 + b 0 ≠ 0 ∧
      let r : Fin 2 → ℝ := fun _ ↦ 1
      let T := MvPowerSeries.IsRestricted.subring (R := K) r
      let e : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
      let X0 : T := ⟨MvPowerSeries.X (0 : Fin 2), MvPowerSeries.isRestricted_X r 0⟩
      let X1 : T := ⟨MvPowerSeries.X (1 : Fin 2), MvPowerSeries.isRestricted_X r 1⟩
      let g : Fin 2 → T := fun i ↦ if i = 0 then X1 else X0
      (∃ hg : ∀ j : Fin 2, ‖g j‖ ≤ r j,
        TauCeti.MvPowerSeries.restrictedAnalyticSubst g hg
          (MvPowerSeries.IsRestricted.renameAlgEquiv (R := K) e r X0) = X0) ∧
      TauCeti.MvPowerSeries.restrictedTranslateEquiv (r := r) b hb
        (TauCeti.MvPowerSeries.restrictedTranslateEquiv (r := r) a ha X0) =
        X0 + algebraMap K T (a 0 + b 0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let r : Fin 2 → ℝ := fun _ ↦ 1
  let T := MvPowerSeries.IsRestricted.subring (R := ℚ_[2]) r
  let e : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
  let X0 : T := ⟨MvPowerSeries.X (0 : Fin 2), MvPowerSeries.isRestricted_X r 0⟩
  let X1 : T := ⟨MvPowerSeries.X (1 : Fin 2), MvPowerSeries.isRestricted_X r 1⟩
  let g : Fin 2 → T := fun i ↦ if i = 0 then X1 else X0
  have hg : ∀ j : Fin 2, ‖g j‖ ≤ r j := fun j ↦ by
    fin_cases j
    · change ‖X1‖ ≤ 1
      have hX1 : ‖X1‖ = 1 := MvPowerSeries.norm_X (R := ℚ_[2]) (c := r) (1 : Fin 2)
      exact hX1.le
    · change ‖X0‖ ≤ 1
      have hX0 : ‖X0‖ = 1 := MvPowerSeries.norm_X (R := ℚ_[2]) (c := r) (0 : Fin 2)
      exact hX0.le
  let a : Fin 2 → ℚ_[2] := fun i ↦ if i = 0 then (2 : ℚ_[2]) else 4
  let b : Fin 2 → ℚ_[2] := fun i ↦ if i = 0 then (4 : ℚ_[2]) else 2
  have h2norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 2))
  have h4norm : ‖(4 : ℚ_[2])‖ ≤ 1 := by
    have h4 : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
    rw [h4, norm_pow, h2norm]
    norm_num
  have ha : ∀ i : Fin 2, ‖a i‖ ≤ 1 := fun i ↦ by
    fin_cases i
    · change ‖(2 : ℚ_[2])‖ ≤ 1
      rw [h2norm]
      norm_num
    · exact h4norm
  have hb : ∀ i : Fin 2, ‖b i‖ ≤ 1 := fun i ↦ by
    fin_cases i
    · exact h4norm
    · change ‖(2 : ℚ_[2])‖ ≤ 1
      rw [h2norm]
      norm_num
  refine ⟨ℚ_[2], inferInstance, inferInstance, inferInstance, a, b, ha, hb, ?_, ?_, ?_,
    ⟨hg, ?_⟩, ?_⟩
  · change (2 : ℚ_[2]) ≠ 0
    norm_num
  · change (4 : ℚ_[2]) ≠ 0
    norm_num
  · change (2 : ℚ_[2]) + 4 ≠ 0
    norm_num
  · rw [restrictedRename_comp_analyticSubst_apply]
    simp [X0, g]
  · rw [restrictedTranslate_groupAction_simp, TauCeti.MvPowerSeries.coe_restrictedTranslateEquiv]
    simp

end NonVacuityWitnesses

end AlgebraicGeometry.SpaPreAdicInterop
