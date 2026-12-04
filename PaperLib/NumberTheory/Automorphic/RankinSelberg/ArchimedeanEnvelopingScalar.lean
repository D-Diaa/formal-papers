/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanCentralScalar

import PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanSmoothVec
import PaperLib.NumberTheory.Automorphic.RankinSelberg.EnvelopingSmoothJet
import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothAutomorphicConv
import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothCuspForm
import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothRightDeriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Archimedean Enveloping Algebra Scalars and Shift-Decomposable Endomorphisms

Establishes the holomorphic Wirtinger enveloping algebra action `admUEAEndHol`, transfers real and
complex central enveloping scalars to `smoothCuspForm` across `admBumpSubmodule F n`, and proves
finite-dimensional $K_w$-conjugation shift decomposability (`IsShiftDecomposableEnd`) for all
placewise enveloping algebra operators.

## Main declarations

- `admUEAEndHol`, `exists_central_scalar_smoothCuspForm_real`,
  `exists_central_scalar_smoothCuspForm_complex`.
- `admLeftShift`, `admLeftShift_one_apply`, `smoothCuspForm_haarWeightEquiv_admLeftShift`,
  `archInfGLScale`, `archInfGLScale_def`, `IsShiftDecomposableEnd`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm
namespace PaperLib
open AutomorphicForm.RankinSelberg
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ArchSmoothJet
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CongruenceCompact
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.GardingCasimir
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothConv
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothCuspidal
open Complex Filter Function IsDedekindDomain Matrix _root_.NumberField Set TopologicalSpace
open MeasureTheory hiding RightCosetQuotient
open Topology TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix.Norms.Operator
open scoped MatrixGroups NNReal _root_.NumberField Pointwise

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Enveloping Algebra Lifts and Central Scalars on `smoothCuspForm` -/

section EnvelopingAndCentralScalars

/-- Holomorphic Wirtinger universal enveloping algebra action of $U(\mathfrak{gl}_n(\mathbb{C}))$
on `admBumpSubmodule F n` induced by a continuous isomorphism $e : F_w \simeq_{+*} \mathbb{C}$. -/
@[expose] def admUEAEndHol {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    (e : w.Completion ≃+* ℂ) (he : Continuous e) (he_symm : Continuous e.symm) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (admBumpSubmodule F n) :=
  UniversalEnvelopingAlgebra.lift ℂ
    { toFun X := (2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm X -
        Complex.I • admPlaceLeftLie e he he_symm (Complex.I • X))
      map_add' X Y := by
        rw [smul_add, admPlaceLeftLie_add, admPlaceLeftLie_add]
        module
      map_smul' c X := by
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        have hcX : c • X = c.re • X + c.im • (Complex.I • X) :=
          Matrix.ext fun i j ↦ by
            simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
            conv_lhs => rw [hc]
            ring
        have hIcX : Complex.I • (c • X) = c.re • (Complex.I • X) + (-c.im) • X :=
          Matrix.ext fun i j ↦ by
            simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul,
              Complex.ofReal_neg]
            conv_lhs => rw [hc]
            linear_combination (c.im : ℂ) * X i j * Complex.I_sq
        rw [RingHom.id_apply, hIcX, hcX, admPlaceLeftLie_add, admPlaceLeftLie_add,
          admPlaceLeftLie_real_smul, admPlaceLeftLie_real_smul,
          admPlaceLeftLie_real_smul, admPlaceLeftLie_real_smul]
        apply LinearMap.ext fun φ ↦ Subtype.ext <| funext fun M ↦ ?_
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg]
        conv_rhs => rw [hc]
        linear_combination
          (2⁻¹ : ℂ) * c.im * (admPlaceLeftLie e he he_symm (Complex.I • X) φ).1 M * Complex.I_sq
      map_lie' {X Y} := by
        have hb1 : (Complex.I • X) * Y - Y * (Complex.I • X) = Complex.I • (X * Y - Y * X) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
        have hb2 : X * (Complex.I • Y) - (Complex.I • Y) * X = Complex.I • (X * Y - Y * X) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        have hb3 : (Complex.I • X) * (Complex.I • Y) - (Complex.I • Y) * (Complex.I • X) =
            (-1 : ℝ) • (X * Y - Y * X) :=
          Matrix.ext fun i j ↦ by
            simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
              Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            linear_combination (X i k * Y k j - Y i k * X k j) * Complex.I_sq
        change (2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm (X * Y - Y * X) -
            Complex.I • admPlaceLeftLie e he he_symm (Complex.I • (X * Y - Y * X))) =
          ((2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm X -
              Complex.I • admPlaceLeftLie e he he_symm (Complex.I • X))) *
            ((2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm Y -
              Complex.I • admPlaceLeftLie e he he_symm (Complex.I • Y))) -
          ((2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm Y -
              Complex.I • admPlaceLeftLie e he he_symm (Complex.I • Y))) *
            ((2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm X -
              Complex.I • admPlaceLeftLie e he he_symm (Complex.I • X)))
        have hc0 := admPlaceLeftLie_commutator he he_symm X Y
        have hc1 := hb1 ▸ admPlaceLeftLie_commutator he he_symm (Complex.I • X) Y
        have hc2 := hb2 ▸ admPlaceLeftLie_commutator he he_symm X (Complex.I • Y)
        have hc3 := (hb3 ▸ admPlaceLeftLie_commutator he he_symm (Complex.I • X)
          (Complex.I • Y)).trans (admPlaceLeftLie_real_smul he he_symm (-1) (X * Y - Y * X))
        have hexp :
            ((2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm X -
                Complex.I • admPlaceLeftLie e he he_symm (Complex.I • X))) *
              ((2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm Y -
                Complex.I • admPlaceLeftLie e he he_symm (Complex.I • Y))) -
            ((2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm Y -
                Complex.I • admPlaceLeftLie e he he_symm (Complex.I • Y))) *
              ((2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm X -
                Complex.I • admPlaceLeftLie e he he_symm (Complex.I • X))) =
            (4⁻¹ : ℂ) • ((admPlaceLeftLie e he he_symm X * admPlaceLeftLie e he he_symm Y -
                admPlaceLeftLie e he he_symm Y * admPlaceLeftLie e he he_symm X) -
              Complex.I • (admPlaceLeftLie e he he_symm (Complex.I • X) *
                  admPlaceLeftLie e he he_symm Y -
                admPlaceLeftLie e he he_symm Y *
                  admPlaceLeftLie e he he_symm (Complex.I • X)) -
              Complex.I • (admPlaceLeftLie e he he_symm X *
                  admPlaceLeftLie e he he_symm (Complex.I • Y) -
                admPlaceLeftLie e he he_symm (Complex.I • Y) *
                  admPlaceLeftLie e he he_symm X) +
              (Complex.I * Complex.I) • (admPlaceLeftLie e he he_symm (Complex.I • X) *
                  admPlaceLeftLie e he he_symm (Complex.I • Y) -
                admPlaceLeftLie e he he_symm (Complex.I • Y) *
                  admPlaceLeftLie e he he_symm (Complex.I • X))) := by
          apply LinearMap.ext fun φ ↦ Subtype.ext <| funext fun M ↦ ?_
          simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.add_apply,
            LinearMap.sub_apply, LinearMap.smul_apply, map_sub, LinearMap.map_smul,
            Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hexp, hc0, hc1, hc2, hc3, Complex.I_mul_I]
        apply LinearMap.ext fun φ ↦ Subtype.ext <| funext fun M ↦ ?_
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_neg, Complex.ofReal_one]
        ring }

/-- Generator evaluation formula for `admUEAEndHol`. -/
theorem admUEAEndHol_ι {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    (e : w.Completion ≃+* ℂ) (he : Continuous e) (he_symm : Continuous e.symm)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    admUEAEndHol e he he_symm (UniversalEnvelopingAlgebra.ι ℂ X) =
      (2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm X -
        Complex.I • admPlaceLeftLie e he he_symm (Complex.I • X)) :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ X

private lemma sliceSmoothUGL_admUEAEndReal {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {e : w.Completion ≃+* ℝ} (he : Continuous e) (he_symm : Continuous e.symm)
    (B : AwayMixedMat F n w) (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (φ : admBumpSubmodule F n) :
    sliceSmoothUGL he he_symm B (admUEAEndReal e he he_symm Z φ) =
      ueaMatEndReal n Z (sliceSmoothUGL he he_symm B φ) := by
  refine uea_induction
    (P := fun Z ↦ ∀ φ : admBumpSubmodule F n,
      sliceSmoothUGL he he_symm B (admUEAEndReal e he he_symm Z φ) =
        ueaMatEndReal n Z (sliceSmoothUGL he he_symm B φ))
    (fun r φ ↦ by ext M; simp [AlgHom.commutes]; rfl)
    (fun X φ ↦ by
      ext M
      simp only [admUEAEndReal_ι, ueaMatEndReal_ι,
        LinearMap.add_apply, LinearMap.smul_apply, ← sliceSmoothUGL_admPlaceLeftLie]
      rfl)
    (fun a b ha hb φ ↦ by
      simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hb φ, ha])
    (fun a b ha hb φ ↦ by
      ext M
      simp only [map_add, LinearMap.add_apply, ← ha φ, ← hb φ]
      rfl) Z φ

private lemma sliceSmoothUGL_admUEAEndHol {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {e : w.Completion ≃+* ℂ} (he : Continuous e) (he_symm : Continuous e.symm)
    (B : AwayMixedMat F n w) (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (φ : admBumpSubmodule F n) :
    sliceSmoothUGL he he_symm B (admUEAEndHol e he he_symm Z φ) =
      ueaMatEndHol n Z (sliceSmoothUGL he he_symm B φ) := by
  refine uea_induction
    (P := fun Z ↦ ∀ φ : admBumpSubmodule F n,
      sliceSmoothUGL he he_symm B (admUEAEndHol e he he_symm Z φ) =
        ueaMatEndHol n Z (sliceSmoothUGL he he_symm B φ))
    (fun r φ ↦ by ext M; simp [AlgHom.commutes]; rfl)
    (fun X φ ↦ by
      ext M
      simp only [admUEAEndHol, UniversalEnvelopingAlgebra.lift_ι_apply, ueaMatEndHol_ι,
        LinearMap.sub_apply, LinearMap.smul_apply, ← sliceSmoothUGL_admPlaceLeftLie]
      rfl)
    (fun a b ha hb φ ↦ by
      simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hb φ, ha])
    (fun a b ha hb φ ↦ by
      ext M
      simp only [map_add, LinearMap.add_apply, ← ha φ, ← hb φ]
      rfl) Z φ

/-- **Real-Place Central Enveloping Scalar Theorem on `smoothCuspForm`**: every
$\mathrm{Ad}(\mathrm{GL}_n(\mathbb{R}))$-invariant element $Z \in U(\mathfrak{gl}_n(\mathbb{C}))$
acts by a single scalar $\chi_Z \in \mathbb{C}$ on $F_{\mathrm{haar}(\varphi), K_f}(x)(g)$ across
all $\varphi \in \mathrm{admBumpSubmodule}\ F\ n$, open compact $K_f$, $x \in H$, and
$g \in \mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem exists_central_scalar_smoothCuspForm_real {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ω : HeckeCharacter F}
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {e : w.Completion ≃+* ℝ} (he : Continuous e) (he_symm : Continuous e.symm)
    {Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hZ : ∀ u : GL (Fin n) ℝ, ueaAdjointReal u Z = Z) :
    ∃ χZ : ℂ, ∀ (φ : admBumpSubmodule F n)
      {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}, IsOpenCompactSubgroup Kf →
      ∀ (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        smoothCuspForm ω π (haarWeightEquiv (admUEAEndReal e he he_symm Z φ)).1 Kf x g =
          χZ * smoothCuspForm ω π (haarWeightEquiv φ).1 Kf x g := by
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := borel _
  obtain ⟨hC₀, hposQ, hfinQ, _, _, hW_inv, _, hι_eqv, hι_props, _⟩ := repSpec hπ
  have hirr_pfd : PlancherelFormalDegree.HilbertSchurLemma.IsTopologicallyIrreducible π :=
    ⟨hπ.2.2.2.2.1.nontrivial, fun W hW ↦ hπ.2.2.2.2.1.eq_bot_or_eq_top W hW.1 hW.2⟩
  obtain ⟨χZ, _, hext⟩ := @adelicRealPlace_central_enveloping_scalar
    F _ _ n w H _ _ _ (borel _) ⟨rfl⟩ (cuspidalAdelicGLHaarMeasure F n)
    (isFiniteMeasureOnCompacts_cuspidalAdelicGLHaarMeasure n)
    (isMulLeftInvariant_cuspidalAdelicGLHaarMeasure F n)
    ω π (borel _) (@BorelSpace.mk _ _ (borel _) rfl) (repMeas hπ) hfinQ hposQ
    hπ.2.1 hirr_pfd hπ.2.2.1 hπ.2.2.2.1
    (cuspidalModelSub hπ) hW_inv (cuspidalModelEmb hπ) hι_eqv (cuspidalModel_continuous hπ)
    (fun u ↦ (hι_props u).2.1) (fun u ↦ (hι_props u).2.2.1) (repConst hπ) hC₀
    (fun u ↦ (hι_props u).2.2.2.2.1) (fun u ↦ (hι_props u).2.2.2.2.2) (cuspidalModel_dense hπ)
    e he he_symm (exists_hex_smooth_op_cuspidal hπ he he_symm) Z hZ
  have hslice_eq : ∀ (B : AwayMixedMat F n w) (ψ : admBumpSubmodule F n),
      admSliceSmoothUGL he he_symm B ψ = sliceSmoothUGL he he_symm B ψ :=
    fun B ψ ↦ Subtype.ext <| funext fun M ↦ admSliceSmoothUGL_apply he he_symm B ψ M
  exact ⟨χZ, fun φ {_} hKf x g ↦ transfer_central_scalar_to_admBumpSubmodule hπ he he_symm
    (ueaMatEndReal n Z) (admUEAEndReal e he he_symm Z)
    (fun B ψ ↦ by
      rw [hslice_eq, hslice_eq]
      exact sliceSmoothUGL_admUEAEndReal he he_symm B Z ψ) hext φ hKf x g⟩

/-- **Complex-Place Central Enveloping Scalar Theorem on `smoothCuspForm`**: every
$\mathrm{Ad}(\mathrm{GL}_n(\mathbb{C}))$-invariant element $Z \in U(\mathfrak{gl}_n(\mathbb{C}))$
acts by a single scalar $\chi_Z \in \mathbb{C}$ under `admUEAEndHol e` on
$F_{\mathrm{haar}(\varphi), K_f}(x)(g)$ across all $\varphi \in \mathrm{admBumpSubmodule}\ F\ n$,
open compact $K_f$, $x \in H$, and $g \in \mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem exists_central_scalar_smoothCuspForm_complex {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ω : HeckeCharacter F}
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {e : w.Completion ≃+* ℂ} (he : Continuous e) (he_symm : Continuous e.symm)
    {Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hZ : ∀ u : GL (Fin n) ℂ, ueaAdjoint u Z = Z) :
    ∃ χZ : ℂ, ∀ (φ : admBumpSubmodule F n)
      {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}, IsOpenCompactSubgroup Kf →
      ∀ (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        smoothCuspForm ω π (haarWeightEquiv (admUEAEndHol e he he_symm Z φ)).1 Kf x g =
          χZ * smoothCuspForm ω π (haarWeightEquiv φ).1 Kf x g := by
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := borel _
  obtain ⟨hC₀, hposQ, hfinQ, _, _, hW_inv, _, hι_eqv, hι_props, _⟩ := repSpec hπ
  have hirr_pfd : PlancherelFormalDegree.HilbertSchurLemma.IsTopologicallyIrreducible π :=
    ⟨hπ.2.2.2.2.1.nontrivial, fun W hW ↦ hπ.2.2.2.2.1.eq_bot_or_eq_top W hW.1 hW.2⟩
  obtain ⟨χZ, _, hext⟩ := @adelicComplexPlace_central_enveloping_scalar
    F _ _ n w H _ _ _ (borel _) ⟨rfl⟩ (cuspidalAdelicGLHaarMeasure F n)
    (isFiniteMeasureOnCompacts_cuspidalAdelicGLHaarMeasure n)
    (isMulLeftInvariant_cuspidalAdelicGLHaarMeasure F n)
    ω π (borel _) (@BorelSpace.mk _ _ (borel _) rfl) (repMeas hπ) hfinQ hposQ
    hπ.2.1 hirr_pfd hπ.2.2.1 hπ.2.2.2.1
    (cuspidalModelSub hπ) hW_inv (cuspidalModelEmb hπ) hι_eqv (cuspidalModel_continuous hπ)
    (fun u ↦ (hι_props u).2.1) (fun u ↦ (hι_props u).2.2.1) (repConst hπ) hC₀
    (fun u ↦ (hι_props u).2.2.2.2.1) (fun u ↦ (hι_props u).2.2.2.2.2) (cuspidalModel_dense hπ)
    e he he_symm (exists_hex_smooth_op_cuspidal hπ he he_symm) Z hZ
  have hslice_eq : ∀ (B : AwayMixedMat F n w) (ψ : admBumpSubmodule F n),
      admSliceSmoothUGL he he_symm B ψ = sliceSmoothUGL he he_symm B ψ :=
    fun B ψ ↦ Subtype.ext <| funext fun M ↦ admSliceSmoothUGL_apply he he_symm B ψ M
  exact ⟨χZ, fun φ {_} hKf x g ↦ transfer_central_scalar_to_admBumpSubmodule hπ he he_symm
    (ueaMatEndHol n Z) (admUEAEndHol e he he_symm Z)
    (fun B ψ ↦ by
      rw [hslice_eq, hslice_eq]
      exact sliceSmoothUGL_admUEAEndHol he he_symm B Z ψ) hext φ hKf x g⟩

end EnvelopingAndCentralScalars

/-! ### 2. Left Shifts and Shift-Decomposable Endomorphisms on `admBumpSubmodule` -/

section ShiftDecomposable

/-- Left-multiplication endomorphism of `admBumpSubmodule F n` by $h_\infty \in
\mathrm{GL}_n(F_\infty)$, sending $\varphi \mapsto (A' \mapsto \varphi(h_\infty^{-1} A'))$. -/
def admLeftShift {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (h_inf : GL (Fin n) (InfiniteAdeleRing F)) :
    Module.End ℂ (admBumpSubmodule F n) where
  toFun φ := admPureShift h_inf φ
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ rfl

/-- Pointwise evaluation formula for `admLeftShift`. -/
theorem admLeftShift_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (h_inf : GL (Fin n) (InfiniteAdeleRing F)) (φ : admBumpSubmodule F n) (A : ArchMixedMat F n) :
    (admLeftShift h_inf φ).1 A = φ.1 ((leftMulMixedCLE h_inf).symm A) := by
  rfl

/-- Left-shifting by `1 ∈ GL (Fin n) (InfiniteAdeleRing F)` fixes every
`φ : admBumpSubmodule F n`. -/
@[simp]
theorem admLeftShift_one_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (φ : admBumpSubmodule F n) :
    admLeftShift (1 : GL (Fin n) (InfiniteAdeleRing F)) φ = φ := by
  refine Subtype.ext (funext fun A ↦ ?_)
  change φ.1 ((leftMulMixedCLE 1).symm A) = φ.1 A
  have hid : (leftMulMixedCLE (1 : GL (Fin n) (InfiniteAdeleRing F))).symm A = A := by
    apply (leftMulMixedCLE (1 : GL (Fin n) (InfiniteAdeleRing F))).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, leftMulMixedCLE_apply]
    have hlin : mixedMatMul (archInfToMixedMat (1 : GL (Fin n) (InfiniteAdeleRing F))) A =
        leftMulMixedLin (archInfToMixedMat (1 : GL (Fin n) (InfiniteAdeleRing F))) A :=
      (leftMulMixedLin_apply _ A).symm
    rw [hlin, leftMulMixedLin_one, LinearMap.id_apply]
  rw [hid]

/-- Right-translation identity $F_{\mathrm{haar}(\mathrm{admLeftShift}\ h_\infty\ \varphi), K_f}
(x)(g) = F_{\mathrm{haar}(\varphi), K_f}(x)(g \cdot \iota_\infty(h_\infty))$. -/
theorem smoothCuspForm_haarWeightEquiv_admLeftShift {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) (φ : admBumpSubmodule F n)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (h_inf : GL (Fin n) (InfiniteAdeleRing F)) (x : H)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π (haarWeightEquiv (admLeftShift h_inf φ)).1 Kf x g =
      smoothCuspForm ω π (haarWeightEquiv φ).1 Kf x (g * glOfInfiniteAdele F n h_inf) := by
  rw [smoothCuspForm_eq_archShiftBump hπ (haarWeightEquiv φ).2 hKf h_inf x g,
    archShiftBump_haarWeightEquiv]
  rfl

/-- Bidirectional entrywise archimedean matrix scale
$1 + \sum_{i, j} (\|\iota(h_{i, j})\| + \|\iota((h^{-1})_{i, j})\|) \ge 1$ on
$\mathrm{GL}_n(\mathbb{A}_{F, \infty})$. -/
@[expose] def archInfGLScale (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (h : GL (Fin n) (InfiniteAdeleRing F)) : ℝ :=
  1 + ∑ i : Fin n, ∑ j : Fin n,
    (‖InfiniteAdeleRing.ringEquiv_mixedSpace F (h.val i j)‖ +
      ‖InfiniteAdeleRing.ringEquiv_mixedSpace F ((h⁻¹).val i j)‖)

/-- Definitional formula for `archInfGLScale`. -/
theorem archInfGLScale_def (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (h : GL (Fin n) (InfiniteAdeleRing F)) :
    archInfGLScale F n h =
      1 + ∑ i : Fin n, ∑ j : Fin n,
        (‖InfiniteAdeleRing.ringEquiv_mixedSpace F (h.val i j)‖ +
          ‖InfiniteAdeleRing.ringEquiv_mixedSpace F ((h⁻¹).val i j)‖) := rfl

/-- `archInfGLScale F n h` is bounded below by $1$. -/
theorem one_le_archInfGLScale {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (h : GL (Fin n) (InfiniteAdeleRing F)) :
    1 ≤ archInfGLScale F n h := by
  dsimp only [archInfGLScale]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      add_nonneg (norm_nonneg (InfiniteAdeleRing.ringEquiv_mixedSpace F (h.val i j)))
        (norm_nonneg (InfiniteAdeleRing.ringEquiv_mixedSpace F ((h⁻¹).val i j)))]

/-- An endomorphism $L$ of `admBumpSubmodule F n` is shift-decomposable if for every bump $\varphi$,
$L(\mathrm{admLeftShift}\ h_\infty\ \varphi)$ expands as a finite $\mathbb{C}$-linear combination
$\sum_i c_i(h_\infty)\,\mathrm{admLeftShift}\ h_\infty(\psi_i)$ with continuous scalar coefficients
$c_i : \mathrm{GL}_n(\mathbb{A}_{F, \infty}) \to \mathbb{C}$ of polynomial norm growth in
`archInfGLScale F n h_inf` and fixed bumps $\psi_i$. -/
@[expose] def IsShiftDecomposableEnd {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (L : Module.End ℂ (admBumpSubmodule F n)) : Prop :=
  ∀ φ : admBumpSubmodule F n, ∃ (N : ℕ)
    (c : Fin N → GL (Fin n) (InfiniteAdeleRing F) → ℂ)
    (ψ : Fin N → admBumpSubmodule F n)
    (C_sd : ℝ) (D_sd : ℕ),
    0 < C_sd ∧
    (∀ i : Fin N, Continuous (c i)) ∧
    (∀ (i : Fin N) (h_inf : GL (Fin n) (InfiniteAdeleRing F)),
      ‖c i h_inf‖ ≤ C_sd * archInfGLScale F n h_inf ^ D_sd) ∧
    ∀ h_inf : GL (Fin n) (InfiniteAdeleRing F),
      L (admLeftShift h_inf φ) = ∑ i : Fin N, c i h_inf • admLeftShift h_inf (ψ i)

/-- Subalgebra of shift-decomposable endomorphisms of `admBumpSubmodule F n`. -/
@[expose] def shiftDecomposableSubalgebra (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Subalgebra ℂ (Module.End ℂ (admBumpSubmodule F n)) where
  carrier := {L | IsShiftDecomposableEnd L}
  one_mem' φ := ⟨1, fun _ _ ↦ 1, fun _ ↦ φ, 1, 0, zero_lt_one,
    fun _ ↦ continuous_const, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  zero_mem' _ := ⟨0, Fin.elim0, Fin.elim0, 1, 0, zero_lt_one,
    fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ by simp⟩
  algebraMap_mem' z φ := ⟨1, fun _ _ ↦ z, fun _ ↦ φ, ‖z‖ + 1, 0, by positivity,
    fun _ ↦ continuous_const, fun _ _ ↦ by simp, fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one]⟩
  add_mem' {L₁ L₂} h₁ h₂ φ := by
    obtain ⟨N₁, c₁, ψ₁, C₁, D₁, hC₁, hc₁, hb₁, heq₁⟩ := h₁ φ
    obtain ⟨N₂, c₂, ψ₂, C₂, D₂, hC₂, hc₂, hb₂, heq₂⟩ := h₂ φ
    refine ⟨N₁ + N₂, Fin.addCases c₁ c₂, Fin.addCases ψ₁ ψ₂, C₁ + C₂, max D₁ D₂,
      add_pos hC₁ hC₂,
      fun i ↦ Fin.addCases (fun j ↦ by simpa using hc₁ j) (fun j ↦ by simpa using hc₂ j) i,
      fun i h ↦ ?_, fun h ↦ ?_⟩
    · have hS : 1 ≤ archInfGLScale F n h := one_le_archInfGLScale h
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simpa using (hb₁ j h).trans (mul_le_mul (by linarith)
          (pow_le_pow_right₀ hS (le_max_left _ _)) (pow_nonneg (by linarith) _) (by positivity))
      · simpa using (hb₂ j h).trans (mul_le_mul (by linarith)
          (pow_le_pow_right₀ hS (le_max_right _ _)) (pow_nonneg (by linarith) _) (by positivity))
    · rw [LinearMap.add_apply, heq₁ h, heq₂ h, Fin.sum_univ_add]
      simp [Fin.addCases_left, Fin.addCases_right]
  mul_mem' {L₁ L₂} h₁ h₂ φ := by
    classical
    obtain ⟨N₂, c₂, ψ₂, C₂, D₂, hC₂, hc₂, hb₂, heq₂⟩ := h₂ φ
    choose N₁ c₁ ψ₁ C₁ D₁ hC₁ hc₁ hb₁ heq₁ using fun j : Fin N₂ ↦ h₁ (ψ₂ j)
    let eqvF := Fintype.equivFin (Σ j : Fin N₂, Fin (N₁ j))
    let C_max : ℝ := 1 + ∑ j : Fin N₂, C₁ j
    let D_max : ℕ := Finset.univ.sup D₁
    have hC_max_pos : 0 < C_max :=
      by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (hC₁ j).le]
    refine ⟨Fintype.card (Σ j : Fin N₂, Fin (N₁ j)),
      fun idx h ↦ c₂ (eqvF.symm idx).1 h * c₁ (eqvF.symm idx).1 (eqvF.symm idx).2 h,
      fun idx ↦ ψ₁ (eqvF.symm idx).1 (eqvF.symm idx).2,
      C₂ * C_max, D₂ + D_max, mul_pos hC₂ hC_max_pos,
      fun idx ↦ (hc₂ _).mul (hc₁ _ _), fun idx h ↦ ?_, fun h ↦ ?_⟩
    · let q := eqvF.symm idx
      have hS : 1 ≤ archInfGLScale F n h := one_le_archInfGLScale h
      have hCj : C₁ q.1 ≤ C_max := by
        dsimp only [C_max]
        linarith [Finset.single_le_sum (fun j _ ↦ (hC₁ j).le) (Finset.mem_univ q.1)]
      have hDj : archInfGLScale F n h ^ D₁ q.1 ≤ archInfGLScale F n h ^ D_max :=
        pow_le_pow_right₀ hS (Finset.le_sup (f := D₁) (Finset.mem_univ q.1))
      calc ‖c₂ q.1 h * c₁ q.1 q.2 h‖
          = ‖c₂ q.1 h‖ * ‖c₁ q.1 q.2 h‖ := norm_mul _ _
        _ ≤ (C₂ * archInfGLScale F n h ^ D₂) * (C₁ q.1 * archInfGLScale F n h ^ D₁ q.1) :=
            mul_le_mul (hb₂ q.1 h) (hb₁ q.1 q.2 h) (norm_nonneg _) (by positivity)
        _ ≤ (C₂ * archInfGLScale F n h ^ D₂) * (C_max * archInfGLScale F n h ^ D_max) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hCj hDj (pow_nonneg (by linarith) _) hC_max_pos.le) (by positivity)
        _ = (C₂ * C_max) * archInfGLScale F n h ^ (D₂ + D_max) := by rw [pow_add]; ring
    · rw [Module.End.mul_eq_comp, LinearMap.comp_apply, heq₂ h, map_sum]
      simp_rw [LinearMap.map_smul, heq₁ _ h, Finset.smul_sum, smul_smul]
      rw [← Fintype.sum_sigma (f := fun p : Σ j : Fin N₂, Fin (N₁ j) ↦
        (c₂ p.1 h * c₁ p.1 p.2 h) • admLeftShift h (ψ₁ p.1 p.2))]
      exact (eqvF.symm.sum_comp (fun p : Σ j : Fin N₂, Fin (N₁ j) ↦
        (c₂ p.1 h * c₁ p.1 p.2 h) • admLeftShift h (ψ₁ p.1 p.2))).symm

private lemma admPlaceLeftLie_admLeftShift_conj {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (X : Matrix (Fin n) (Fin n) 𝕂) (h_inf : GL (Fin n) (InfiniteAdeleRing F))
    (φ : admBumpSubmodule F n) :
    admPlaceLeftLie e he he_symm X (admLeftShift h_inf φ) =
      admLeftShift h_inf (admPlaceLeftLie e he he_symm
        ((Matrix.of fun i j ↦ e ((h_inf⁻¹).val i j w)) * X *
          (Matrix.of fun i j ↦ e (h_inf.val i j w))) φ) := by
  let eqv := placeMixedMatEquiv n e he he_symm
  let L_inv := (leftMulMixedCLE h_inf).symm
  let Uw : Matrix (Fin n) (Fin n) 𝕂 := Matrix.of fun i j ↦ e (h_inf.val i j w)
  let Uwi : Matrix (Fin n) (Fin n) 𝕂 := Matrix.of fun i j ↦ e ((h_inf⁻¹).val i j w)
  have hfst_mul : ∀ (u : GL (Fin n) (InfiniteAdeleRing F)) (B : ArchMixedMat F n),
      (eqv (leftMulMixedCLE u B)).1 =
        (Matrix.of fun i j ↦ e (u.val i j w)) * (eqv B).1 := fun u B ↦
    Matrix.ext fun i j ↦ by
      rw [placeMixedMatEquiv_fst_apply, leftMulMixedCLE_apply, mixedMatMul_apply, map_sum,
        Finset.sum_apply, map_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, Pi.mul_apply, archInfToMixedMat_apply, RingEquiv.symm_apply_apply,
        Matrix.of_apply, placeMixedMatEquiv_fst_apply]
      exact map_mul e _ _
  have hsnd_zero : ∀ N : Matrix (Fin n) (Fin n) 𝕂,
      (eqv (leftMulMixedCLE h_inf⁻¹ (eqv.symm (N, 0)))).2 = 0 := fun N ↦ by
    have hN0 : ∀ v : InfinitePlace F, v ≠ w → ∀ l j : Fin n,
        (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (eqv.symm (N, 0) l j) v = 0 :=
      fun v hv l j ↦ by
        have hsnd : (eqv (eqv.symm (N, 0))).2 = 0 := congrArg Prod.snd (eqv.apply_symm_apply (N, 0))
        by_cases hvr : v.IsReal
        · have h := congrArg (fun B : AwayMixedMat F n w ↦ (B l j).1 ⟨v, hvr, hv⟩) hsnd
          rw [placeMixedMatEquiv_snd_apply] at h
          have hm := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.1 ⟨v, hvr⟩)
            ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply (eqv.symm (N, 0) l j))
          exact (InfinitePlace.Completion.ringEquivRealOfIsReal hvr).injective
            (hm.trans (h.trans (map_zero _).symm))
        · have hvc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hvr
          have h := congrArg (fun B : AwayMixedMat F n w ↦ (B l j).2 ⟨v, hvc, hv⟩) hsnd
          rw [placeMixedMatEquiv_snd_apply] at h
          have hm := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.2 ⟨v, hvc⟩)
            ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply (eqv.symm (N, 0) l j))
          exact (InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc).injective
            (hm.trans (h.trans (map_zero _).symm))
    have hprod0 : ∀ v : InfinitePlace F, v ≠ w → ∀ i j : Fin n,
        (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
          (leftMulMixedCLE h_inf⁻¹ (eqv.symm (N, 0)) i j) v = 0 := fun v hv i j ↦ by
      rw [leftMulMixedCLE_apply, mixedMatMul_apply, map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [map_mul, Pi.mul_apply, hN0 v hv l j, mul_zero]
    refine funext fun i ↦ funext fun j ↦ Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
    · rw [placeMixedMatEquiv_snd_apply]
      have hm := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.1 ⟨v.1, v.2.1⟩)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply
          (leftMulMixedCLE h_inf⁻¹ (eqv.symm (N, 0)) i j))
      have hM : InfinitePlace.Completion.ringEquivRealOfIsReal v.2.1
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
            (leftMulMixedCLE h_inf⁻¹ (eqv.symm (N, 0)) i j) v.1) = 0 :=
        (congrArg _ (hprod0 v.1 v.2.2 i j)).trans (map_zero _)
      exact hm.symm.trans hM
    · rw [placeMixedMatEquiv_snd_apply]
      have hm := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.2 ⟨v.1, v.2.1⟩)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply
          (leftMulMixedCLE h_inf⁻¹ (eqv.symm (N, 0)) i j))
      have hM : InfinitePlace.Completion.ringEquivComplexOfIsComplex v.2.1
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
            (leftMulMixedCLE h_inf⁻¹ (eqv.symm (N, 0)) i j) v.1) = 0 :=
        (congrArg _ (hprod0 v.1 v.2.2 i j)).trans (map_zero _)
      exact hm.symm.trans hM
  apply Subtype.ext <| funext fun A' ↦ ?_
  have hφ_diff : DifferentiableAt ℝ φ.1 (L_inv A') :=
    ((isAdmissibleArchBump_iff.mp φ.2).1.contDiffAt.differentiableAt (by simp))
  have hfderiv_comp : fderiv ℝ (admLeftShift h_inf φ).1 A' =
      (fderiv ℝ φ.1 (L_inv A')).comp L_inv.toContinuousLinearMap :=
    (hφ_diff.hasFDerivAt.comp A' L_inv.hasFDerivAt).fderiv
  have hA'_fst : (eqv A').1 = Uw * (eqv (L_inv A')).1 := by
    conv_lhs => rw [← (leftMulMixedCLE h_inf).apply_symm_apply A']
    exact hfst_mul h_inf (L_inv A')
  have hdir_eq : L_inv (eqv.symm (X * (eqv A').1, 0)) =
      eqv.symm ((Uwi * X * Uw) * (eqv (L_inv A')).1, 0) := by
    apply eqv.injective
    rw [eqv.apply_symm_apply]
    have hlhs : L_inv (eqv.symm (X * (eqv A').1, 0)) =
        leftMulMixedCLE h_inf⁻¹ (eqv.symm (X * (eqv A').1, 0)) :=
      (leftMulMixedCLE_symm_apply h_inf _).trans (leftMulMixedCLE_apply h_inf⁻¹ _).symm
    rw [hlhs]
    refine Prod.ext ?_ (hsnd_zero _)
    rw [hfst_mul h_inf⁻¹, show (eqv (eqv.symm (X * (eqv A').1, 0))).1 = X * (eqv A').1 from
      congrArg Prod.fst (eqv.apply_symm_apply _), hA'_fst]
    dsimp only [Uwi, Uw]
    simp only [Matrix.mul_assoc]
  rw [admPlaceLeftLie_apply]
  change -(fderiv ℝ (admLeftShift h_inf φ).1 A') (eqv.symm (X * (eqv A').1, 0)) =
    (admPlaceLeftLie e he he_symm (Uwi * X * Uw) φ).1 (L_inv A')
  rw [hfderiv_comp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hdir_eq,
    admPlaceLeftLie_apply]

private lemma norm_conj_entry_le_archInfGLScale {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (X : Matrix (Fin n) (Fin n) 𝕂) :
    ∃ C_X : ℝ, 0 < C_X ∧ ∀ (h : GL (Fin n) (InfiniteAdeleRing F)) (a b : Fin n),
      ‖((Matrix.of fun i j ↦ e ((h⁻¹).val i j w)) * X *
          (Matrix.of fun i j ↦ e (h.val i j w))) a b‖ ≤
        C_X * archInfGLScale F n h ^ 2 := by
  let L_w : mixedEmbedding.mixedSpace F →L[ℝ] 𝕂 :=
    (ContinuousLinearMap.fst ℝ 𝕂 _).comp (placeMixedScalarEquiv e he he_symm).toContinuousLinearMap
  have he_eq : ∀ z : InfiniteAdeleRing F,
      e (z w) = L_w (InfiniteAdeleRing.ringEquiv_mixedSpace F z) := fun z ↦ by
    change e (z w) = e ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
      (InfiniteAdeleRing.ringEquiv_mixedSpace F z) w)
    rw [RingEquiv.symm_apply_apply]
  let K_w : ℝ := ‖L_w‖ + 1
  let M_X : ℝ := 1 + ∑ r : Fin n, ∑ s : Fin n, ‖X r s‖
  have hK_pos : 0 < K_w := by positivity
  have hM_pos : 0 < M_X :=
    by linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦
      Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ norm_nonneg (X r s)]
  refine ⟨((n : ℝ) ^ 2 + 1) * K_w ^ 2 * M_X, by positivity, fun h a b ↦ ?_⟩
  let S := archInfGLScale F n h
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (one_le_archInfGLScale h)
  have hentry_le : ∀ i j : Fin n,
      ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (h.val i j)‖ +
        ‖InfiniteAdeleRing.ringEquiv_mixedSpace F ((h⁻¹).val i j)‖ ≤ S := fun i j ↦ by
    have h1 := Finset.single_le_sum
      (fun j' _ ↦ add_nonneg
        (norm_nonneg (InfiniteAdeleRing.ringEquiv_mixedSpace F (h.val i j')))
        (norm_nonneg (InfiniteAdeleRing.ringEquiv_mixedSpace F ((h⁻¹).val i j'))))
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum
      (fun i' _ ↦ Finset.sum_nonneg fun j' (_ : j' ∈ Finset.univ) ↦ add_nonneg
        (norm_nonneg (InfiniteAdeleRing.ringEquiv_mixedSpace F (h.val i' j')))
        (norm_nonneg (InfiniteAdeleRing.ringEquiv_mixedSpace F ((h⁻¹).val i' j'))))
      (Finset.mem_univ i)
    dsimp only [S, archInfGLScale]
    linarith
  have he_h : ∀ i j : Fin n, ‖e (h.val i j w)‖ ≤ K_w * S := fun i j ↦ by
    rw [he_eq]
    have hle : ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (h.val i j)‖ ≤ S :=
      by linarith [hentry_le i j,
        norm_nonneg (InfiniteAdeleRing.ringEquiv_mixedSpace F ((h⁻¹).val i j))]
    exact (L_w.le_opNorm _).trans (mul_le_mul (by dsimp [K_w]; linarith) hle
      (norm_nonneg _) hK_pos.le)
  have he_hi : ∀ i j : Fin n, ‖e ((h⁻¹).val i j w)‖ ≤ K_w * S := fun i j ↦ by
    rw [he_eq]
    have hle : ‖InfiniteAdeleRing.ringEquiv_mixedSpace F ((h⁻¹).val i j)‖ ≤ S :=
      by linarith [hentry_le i j,
        norm_nonneg (InfiniteAdeleRing.ringEquiv_mixedSpace F (h.val i j))]
    exact (L_w.le_opNorm _).trans (mul_le_mul (by dsimp [K_w]; linarith) hle
      (norm_nonneg _) hK_pos.le)
  have hX_le : ∀ r s : Fin n, ‖X r s‖ ≤ M_X := fun r s ↦ by
    have h1 := Finset.single_le_sum (fun s' _ ↦ norm_nonneg (X r s')) (Finset.mem_univ s)
    have h2 := Finset.single_le_sum
      (fun r' _ ↦ Finset.sum_nonneg fun s' (_ : s' ∈ Finset.univ) ↦ norm_nonneg (X r' s'))
      (Finset.mem_univ r)
    dsimp only [M_X]
    linarith
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ s : Fin n,
      ‖((Matrix.of fun i j ↦ e ((h⁻¹).val i j w)) * X) a s *
          (Matrix.of fun i j ↦ e (h.val i j w)) s b‖ ≤
        (n : ℝ) * (K_w * S) * M_X * (K_w * S) := fun s ↦ by
    rw [norm_mul, Matrix.mul_apply, Matrix.of_apply]
    have hinner : ‖∑ r : Fin n, (Matrix.of fun i j ↦ e ((h⁻¹).val i j w)) a r * X r s‖ ≤
        (n : ℝ) * ((K_w * S) * M_X) := by
      refine (norm_sum_le _ _).trans ?_
      have hr := Finset.sum_le_card_nsmul Finset.univ
        (fun r : Fin n ↦ ‖(Matrix.of fun i j ↦ e ((h⁻¹).val i j w)) a r * X r s‖)
        ((K_w * S) * M_X) fun r _ ↦ by
          rw [Matrix.of_apply, norm_mul]
          exact mul_le_mul (he_hi a r) (hX_le r s) (norm_nonneg _) (by positivity)
      simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hr
    calc ‖∑ r : Fin n, (Matrix.of fun i j ↦ e ((h⁻¹).val i j w)) a r * X r s‖ * ‖e (h.val s b w)‖
        ≤ ((n : ℝ) * ((K_w * S) * M_X)) * (K_w * S) :=
          mul_le_mul hinner (he_h s b) (norm_nonneg _) (by positivity)
      _ = (n : ℝ) * (K_w * S) * M_X * (K_w * S) := by ring
  have hsum := (Finset.sum_le_card_nsmul Finset.univ _
    ((n : ℝ) * (K_w * S) * M_X * (K_w * S)) fun s _ ↦ hterm s)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have h1 : (n : ℝ) * ((n : ℝ) * (K_w * S) * M_X * (K_w * S)) =
      (n : ℝ) ^ 2 * K_w ^ 2 * M_X * S ^ 2 := by ring
  rw [h1]
  nlinarith [mul_pos (mul_pos (sq_pos_of_pos hK_pos) hM_pos) (sq_pos_of_pos hS_pos)]

lemma admPlaceLeftLie_real_mem_shiftDecomposable {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {w : InfinitePlace F} {e : w.Completion ≃+* ℝ}
    (he : Continuous e) (he_symm : Continuous e.symm) (X : Matrix (Fin n) (Fin n) ℝ) :
    admPlaceLeftLie e he he_symm X ∈ shiftDecomposableSubalgebra F n := by
  intro φ
  classical
  let eqvF := Fintype.equivFin (Fin n × Fin n)
  let Y_fn : GL (Fin n) (InfiniteAdeleRing F) → Matrix (Fin n) (Fin n) ℝ := fun h ↦
    (Matrix.of fun i j ↦ e ((h⁻¹).val i j w)) * X * (Matrix.of fun i j ↦ e (h.val i j w))
  obtain ⟨C_X, hC_X_pos, hC_X_bd⟩ := norm_conj_entry_le_archInfGLScale he he_symm X
  have hY_cont : Continuous Y_fn := by
    have hc1 : Continuous (fun h : GL (Fin n) (InfiniteAdeleRing F) ↦
        Matrix.of fun i j : Fin n ↦ e ((h⁻¹).val i j w)) :=
      continuous_matrix fun i j ↦
        he.comp ((continuous_apply w).comp
          ((Units.continuous_val.comp continuous_inv).matrix_elem i j))
    have hc2 : Continuous (fun h : GL (Fin n) (InfiniteAdeleRing F) ↦
        Matrix.of fun i j : Fin n ↦ e (h.val i j w)) :=
      continuous_matrix fun i j ↦
        he.comp ((continuous_apply w).comp (Units.continuous_val.matrix_elem i j))
    exact (hc1.mul continuous_const).mul hc2
  refine ⟨Fintype.card (Fin n × Fin n),
    fun idx h ↦ ((Y_fn h (eqvF.symm idx).1 (eqvF.symm idx).2 : ℝ) : ℂ),
    fun idx ↦ admPlaceLeftLie e he he_symm
      (Matrix.single (eqvF.symm idx).1 (eqvF.symm idx).2 (1 : ℝ)) φ,
    C_X, 2, hC_X_pos,
    fun idx ↦ Complex.continuous_ofReal.comp
      (((continuous_apply _).comp ((continuous_apply _).comp hY_cont))),
    fun idx h ↦ by
      rw [Complex.norm_real]
      exact hC_X_bd h (eqvF.symm idx).1 (eqvF.symm idx).2,
    fun h ↦ ?_⟩
  have hmat_sum : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      admPlaceLeftLie e he he_symm M =
        ∑ p : Fin n × Fin n, ((M p.1 p.2 : ℝ) : ℂ) •
          admPlaceLeftLie e he he_symm (Matrix.single p.1 p.2 1) := fun M ↦ by
    have hM : M = ∑ p : Fin n × Fin n, M p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) :=
      Matrix.ext fun i j ↦ by
        rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
        · simp
        · rintro ⟨a, b⟩ _ hab
          have hne : ¬ (a = i ∧ b = j) := fun h ↦ hab (Prod.ext h.1 h.2)
          simp [Matrix.single, hne]
        · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
    conv_lhs => rw [hM]
    induction (Finset.univ : Finset (Fin n × Fin n)) using Finset.induction_on with
    | empty =>
        have h0 := admPlaceLeftLie_real_smul he he_symm 0 (1 : Matrix (Fin n) (Fin n) ℝ)
        simpa using h0
    | insert p s hp ih =>
        rw [Finset.sum_insert hp, admPlaceLeftLie_add, admPlaceLeftLie_real_smul, ih,
          Finset.sum_insert hp]
  rw [admPlaceLeftLie_admLeftShift_conj he he_symm X h φ, hmat_sum (Y_fn h),
    LinearMap.sum_apply, map_sum, ← eqvF.symm.sum_comp]
  exact Finset.sum_congr rfl fun idx _ ↦ LinearMap.map_smul _ _ _

lemma admPlaceLeftLie_complex_mem_shiftDecomposable {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {w : InfinitePlace F} {e : w.Completion ≃+* ℂ}
    (he : Continuous e) (he_symm : Continuous e.symm) (X : Matrix (Fin n) (Fin n) ℂ) :
    admPlaceLeftLie e he he_symm X ∈ shiftDecomposableSubalgebra F n := by
  intro φ
  classical
  let eqvF := Fintype.equivFin ((Fin n × Fin n) × Bool)
  let Y_fn : GL (Fin n) (InfiniteAdeleRing F) → Matrix (Fin n) (Fin n) ℂ := fun h ↦
    (Matrix.of fun i j ↦ e ((h⁻¹).val i j w)) * X * (Matrix.of fun i j ↦ e (h.val i j w))
  obtain ⟨C_X, hC_X_pos, hC_X_bd⟩ := norm_conj_entry_le_archInfGLScale he he_symm X
  have hY_cont : Continuous Y_fn := by
    have hc1 : Continuous (fun h : GL (Fin n) (InfiniteAdeleRing F) ↦
        Matrix.of fun i j : Fin n ↦ e ((h⁻¹).val i j w)) :=
      continuous_matrix fun i j ↦
        he.comp ((continuous_apply w).comp
          ((Units.continuous_val.comp continuous_inv).matrix_elem i j))
    have hc2 : Continuous (fun h : GL (Fin n) (InfiniteAdeleRing F) ↦
        Matrix.of fun i j : Fin n ↦ e (h.val i j w)) :=
      continuous_matrix fun i j ↦
        he.comp ((continuous_apply w).comp (Units.continuous_val.matrix_elem i j))
    exact (hc1.mul continuous_const).mul hc2
  refine ⟨Fintype.card ((Fin n × Fin n) × Bool),
    fun idx h ↦
      let q := eqvF.symm idx
      if q.2 then (((Y_fn h q.1.1 q.1.2).im : ℝ) : ℂ) else (((Y_fn h q.1.1 q.1.2).re : ℝ) : ℂ),
    fun idx ↦
      let q := eqvF.symm idx
      admPlaceLeftLie e he he_symm
        (if q.2 then Complex.I • Matrix.single q.1.1 q.1.2 (1 : ℂ)
         else Matrix.single q.1.1 q.1.2 (1 : ℂ)) φ,
    C_X, 2, hC_X_pos,
    fun idx ↦ by
      dsimp only
      split_ifs
      · exact Complex.continuous_ofReal.comp (Complex.continuous_im.comp
          ((continuous_apply _).comp ((continuous_apply _).comp hY_cont)))
      · exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp
          ((continuous_apply _).comp ((continuous_apply _).comp hY_cont))),
    fun idx h ↦ by
      dsimp only
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm _).trans (hC_X_bd h _ _)
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (hC_X_bd h _ _),
    fun h ↦ ?_⟩
  have hmat_sum : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      admPlaceLeftLie e he he_symm M =
        ∑ q : (Fin n × Fin n) × Bool,
          (if q.2 then (((M q.1.1 q.1.2).im : ℝ) : ℂ) else (((M q.1.1 q.1.2).re : ℝ) : ℂ)) •
            admPlaceLeftLie e he he_symm
              (if q.2 then Complex.I • Matrix.single q.1.1 q.1.2 1
               else Matrix.single q.1.1 q.1.2 1) := fun M ↦ by
    have hM : M = ∑ p : Fin n × Fin n,
        ((M p.1 p.2).re • Matrix.single p.1 p.2 (1 : ℂ) +
          (M p.1 p.2).im • (Complex.I • Matrix.single p.1 p.2 (1 : ℂ))) :=
      Matrix.ext fun i j ↦ by
        rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
        · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply_same,
            Complex.real_smul, smul_eq_mul, mul_one]
          exact (Complex.re_add_im (M i j)).symm
        · rintro ⟨a, b⟩ _ hab
          have hne : ¬ (a = i ∧ b = j) := fun h ↦ hab (Prod.ext h.1 h.2)
          simp [Matrix.single, hne]
        · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
    have hstep : ∀ s : Finset (Fin n × Fin n),
        admPlaceLeftLie e he he_symm
          (∑ p ∈ s, ((M p.1 p.2).re • Matrix.single p.1 p.2 (1 : ℂ) +
            (M p.1 p.2).im • (Complex.I • Matrix.single p.1 p.2 (1 : ℂ)))) =
        ∑ p ∈ s, ((((M p.1 p.2).re : ℝ) : ℂ) •
            admPlaceLeftLie e he he_symm (Matrix.single p.1 p.2 1) +
          (((M p.1 p.2).im : ℝ) : ℂ) •
            admPlaceLeftLie e he he_symm (Complex.I • Matrix.single p.1 p.2 1)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
          have h0 := admPlaceLeftLie_real_smul he he_symm 0 (1 : Matrix (Fin n) (Fin n) ℂ)
          simpa using h0
      | insert p s hp ih =>
          rw [Finset.sum_insert hp, admPlaceLeftLie_add, admPlaceLeftLie_add,
            admPlaceLeftLie_real_smul, admPlaceLeftLie_real_smul, ih, Finset.sum_insert hp]
    conv_lhs => rw [hM]
    rw [hstep Finset.univ]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.sum_bool, add_comm]
    simp
  rw [admPlaceLeftLie_admLeftShift_conj he he_symm X h φ, hmat_sum (Y_fn h),
    LinearMap.sum_apply, map_sum, ← eqvF.symm.sum_comp]
  exact Finset.sum_congr rfl fun idx _ ↦ LinearMap.map_smul _ _ _

lemma admUEAEndReal_mem_shiftDecomposable {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {e : w.Completion ≃+* ℝ}
    (he : Continuous e) (he_symm : Continuous e.symm)
    (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    admUEAEndReal (n := n) e he he_symm Z ∈ shiftDecomposableSubalgebra F n :=
  uea_induction
    (P := fun Z ↦ admUEAEndReal (n := n) e he he_symm Z ∈ shiftDecomposableSubalgebra F n)
    (fun r ↦ by rw [AlgHom.commutes]; exact (shiftDecomposableSubalgebra F n).algebraMap_mem r)
    (fun X ↦ by
      rw [admUEAEndReal_ι]
      exact (shiftDecomposableSubalgebra F n).add_mem
        (admPlaceLeftLie_real_mem_shiftDecomposable he he_symm _)
        ((shiftDecomposableSubalgebra F n).smul_mem
          (admPlaceLeftLie_real_mem_shiftDecomposable he he_symm _) Complex.I))
    (fun _ _ ha hb ↦ by rw [map_mul]; exact (shiftDecomposableSubalgebra F n).mul_mem ha hb)
    (fun _ _ ha hb ↦ by rw [map_add]; exact (shiftDecomposableSubalgebra F n).add_mem ha hb) Z

private lemma uea_algHom_mem_subalgebra {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}
    (f : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ] A)
    (S : Subalgebra ℂ A)
    (hι : ∀ X : Matrix (Fin n) (Fin n) ℂ, f (UniversalEnvelopingAlgebra.ι ℂ X) ∈ S)
    (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    f Z ∈ S :=
  uea_induction (P := fun Z ↦ f Z ∈ S)
    (fun r ↦ by rw [AlgHom.commutes]; exact S.algebraMap_mem r)
    hι
    (fun _ _ ha hb ↦ by rw [map_mul]; exact S.mul_mem ha hb)
    (fun _ _ ha hb ↦ by rw [map_add]; exact S.add_mem ha hb) Z

private lemma subalgebra_smul_sub_smul_mem {A : Type*} [Ring A] [Algebra ℂ A]
    (S : Subalgebra ℂ A) (c₁ c₂ : ℂ) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    c₁ • (x - c₂ • y) ∈ S := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact S.mul_mem (S.algebraMap_mem c₁) (S.sub_mem hx (S.mul_mem (S.algebraMap_mem c₂) hy))

lemma admUEAEndHol_mem_shiftDecomposable {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {e : w.Completion ≃+* ℂ}
    (he : Continuous e) (he_symm : Continuous e.symm)
    (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    admUEAEndHol (F := F) (n := n) e he he_symm Z ∈ shiftDecomposableSubalgebra F n :=
  uea_algHom_mem_subalgebra (A := Module.End ℂ (admBumpSubmodule F n))
    (admUEAEndHol (F := F) (n := n) e he he_symm) (shiftDecomposableSubalgebra F n)
    (fun X ↦ by
      rw [admUEAEndHol_ι (F := F)]
      exact subalgebra_smul_sub_smul_mem (A := Module.End ℂ (admBumpSubmodule F n))
        (shiftDecomposableSubalgebra F n) (2⁻¹ : ℂ) Complex.I
        (admPlaceLeftLie_complex_mem_shiftDecomposable (F := F) he he_symm X)
        (admPlaceLeftLie_complex_mem_shiftDecomposable (F := F) he he_symm (Complex.I • X))) Z

end ShiftDecomposable

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg
end PaperLib
