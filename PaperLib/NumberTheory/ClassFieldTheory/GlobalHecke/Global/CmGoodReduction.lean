/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.TorsionCriterion
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.WeilPairing
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Serre-Tate Good Reduction Criterion for Elliptic Curves with Complex Multiplication

This module develops the Serre-Tate good-reduction theory for elliptic curves with complex
multiplication over number fields:

1. **Abelian Galois image and abelian division fields for CM elliptic curves**:
   - `PaperLib.commute_of_commute_nonScalar_finrank_two`: two-dimensional centralizer lemma.
   - `PaperLib.endomorphismTateMap`, `PaperLib.coe_proj_endomorphismTateMap`,
     `PaperLib.endomorphismTateMap_one`, `PaperLib.endomorphismTateMap_mul`,
     `PaperLib.endomorphismTateMap_neg`, and
     `PaperLib.cmEndomorphism_commute_tateModuleGaloisRepresentation`: functorial `F`-endomorphism
     action on `T_ℓ W` and Galois equivariance.
   - `PaperLib.cmEllipticCurve_tateModule_commute`,
     `PaperLib.cmEllipticCurve_tateModule_commute_of_cmAction`,
     `PaperLib.cmEllipticCurve_divisionField_isAbelianGalois`, and
     `PaperLib.cmEllipticCurve_divisionField_isAbelianGalois_of_cmAction`: abelianness of the
     `ℓ`-adic Galois representation and of all `N`-division fields `F(E[N])` (`N ≥ 1`).
2. **Serre-Tate good-reduction criterion outside the Grossencharacter conductor**:
   - `PaperLib.hasGoodReduction_minimal_adicCompletion_iff`,
     `PaperLib.HasGrossencharacterInertiaCompat`,
     `PaperLib.cmEllipticCurve_goodReduction_iff_not_dvd_conductor`,
     `PaperLib.cmEllipticCurve_goodReduction_outside_conductor`,
     `PaperLib.cmEllipticCurve_goodReduction_outside_modulus`,
     `PaperLib.cmEllipticCurve_algorithmicConductor_prime_dvd_iff`, and
     `PaperLib.heckeCharacter_baseChange_unramified_of_unramified` (Serre-Tate 1968, Thm. 10).
3. **Good reduction over Weber ray class fields**:
   - `PaperLib.divisionFieldConductor`,
     `PaperLib.cmEllipticCurve_goodReduction_over_rayClassField_outside_level` (`N ≥ 3`),
     `PaperLib.cmEllipticCurve_goodReduction_outside_two_mul_discr` (outside `2 * Δ_K`), and
     `PaperLib.cmEllipticCurve_goodReduction_everywhere_over_rayClassField` (level `12`).
4. **Concrete ground cases and sharpness counterexamples**:
   - `PaperLib.gaussianEllipticCurve` (`y² = x³ + x`, good outside `2`, bad at `2`),
     `PaperLib.eisensteinEllipticCurve` (`y² = x³ + 1`, good outside `6`),
     `PaperLib.multiplicativeCurve_not_potentialGoodReduction_at_two` (`y² + xy = x³ + 2`), and
     `PaperLib.quadraticTwist_three_twoTorsion_badReduction_at_three` (`y² = x³ - 9x`).

## References

- J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968), 492-517.
- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, 1971, Ch. 5.
- J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, 1994, Ch. II.
- J. Neukirch, *Algebraic Number Theory*, Springer-Verlag, 1999, Ch. VI.
-/

public section

noncomputable section

namespace PaperLib

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
open WeierstrassCurve TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open TauCeti.Isogeny (Hom)
open scoped nonZeroDivisors NumberField WeierstrassCurve WithZero AdicCompletionExtension

/-! ### Two-dimensional centralizer lemma and abelianness of CM Galois representations -/

section CentralizerAndCM

/-- **Two-dimensional centralizer lemma**: in a two-dimensional vector space `V` over a field `k`,
any two linear endomorphisms commuting with a non-scalar endomorphism `X` commute with each other.
-/
theorem commute_of_commute_nonScalar_finrank_two {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] (hdim : Module.finrank k V = 2) {X A B : Module.End k V}
    (hX : ∀ c : k, X ≠ c • (LinearMap.id : Module.End k V))
    (hA : Commute A X) (hB : Commute B X) :
    Commute A B := by
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  have hv_ex : ∃ v : V, ∀ c : k, X v ≠ c • v := by
    by_contra hall
    push Not at hall
    choose c hc using hall
    let b : Module.Basis (Fin 2) k V := Module.finBasisOfFinrankEq k V hdim
    have hsum : c (b 0 + b 1) • (b 0 + b 1) = c (b 0) • b 0 + c (b 1) • b 1 := by
      rw [← hc (b 0 + b 1), map_add, hc (b 0), hc (b 1)]
    have hlin : (c (b 0 + b 1) - c (b 0)) • b 0 + (c (b 0 + b 1) - c (b 1)) • b 1 = 0 := by
      rw [sub_smul, sub_smul]
      calc
        (c (b 0 + b 1) • b 0 - c (b 0) • b 0) + (c (b 0 + b 1) • b 1 - c (b 1) • b 1)
            = c (b 0 + b 1) • (b 0 + b 1) - (c (b 0) • b 0 + c (b 1) • b 1) := by
              rw [smul_add]; abel
        _ = 0 := sub_eq_zero.mpr hsum
    have hrep0 := congrArg (fun x ↦ b.repr x 0) hlin
    have hrep1 := congrArg (fun x ↦ b.repr x 1) hlin
    simp only [map_add, map_smul, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hrep0 hrep1
    have hc01 : c (b 0) = c (b 1) :=
      (sub_eq_zero.mp hrep0).symm.trans (sub_eq_zero.mp hrep1)
    apply hX (c (b 0))
    refine b.ext fun i ↦ ?_
    fin_cases i
    · simpa using hc (b 0)
    · simpa [hc01] using hc (b 1)
  obtain ⟨v, hv⟩ := hv_ex
  have hv0 : v ≠ 0 := fun h0 ↦ hv 0 (by simp [h0])
  have hli : LinearIndependent k ![v, X v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • v + g 1 • X v = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hXv : X v = (-(g 1)⁻¹ * g 0) • v := by
        have hmul : g 1 • X v = -(g 0 • v) := eq_neg_of_add_eq_zero_right hg'
        calc
          X v = (g 1)⁻¹ • (g 1 • X v) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          _ = (g 1)⁻¹ • (-(g 0 • v)) := by rw [hmul]
          _ = (-(g 1)⁻¹ * g 0) • v := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
      exact hv (-(g 1)⁻¹ * g 0) hXv
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hg'
      exact (smul_eq_zero.mp hg').resolve_right hv0
    intro i; fin_cases i <;> assumption
  let e : Module.Basis (Fin 2) k V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have he0 : e 0 = v := by simp [e]
  have he1 : e 1 = X v := by simp [e]
  let idV : Module.End k V := LinearMap.id
  have hpoly (T : Module.End k V) (hT : Commute T X) :
      ∃ a b : k, T = a • idV + b • X := by
    let a : k := e.repr (T v) 0
    let b : k := e.repr (T v) 1
    have hTv : T v = a • v + b • X v := by
      have hsum := (e.sum_repr (T v)).symm
      rw [Fin.sum_univ_two, he0, he1] at hsum
      exact hsum
    have hTX : T (X v) = X (T v) := by
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hT.eq v
    refine ⟨a, b, e.ext fun i ↦ ?_⟩
    fin_cases i
    · change T (e 0) = (a • idV + b • X) (e 0)
      rw [he0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
      simpa [idV] using hTv
    · change T (e 1) = (a • idV + b • X) (e 1)
      rw [he1, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
      simp only [idV, LinearMap.id_apply, hTX, hTv, map_add, map_smul]
  obtain ⟨a₁, b₁, rfl⟩ := hpoly A hA
  obtain ⟨a₂, b₂, rfl⟩ := hpoly B hB
  refine LinearMap.ext fun w ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, idV, LinearMap.id_apply,
    map_add, map_smul, smul_add, smul_smul]
  rw [mul_comm a₂ a₁, mul_comm a₂ b₁, mul_comm b₂ a₁, mul_comm b₂ b₁]
  abel

/-- The `ℤ_ℓ`-linear endomorphism of `T_ℓ(W⁄K)` induced by an `F`-endomorphism `f` of `W`. -/
def endomorphismTateMap {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
    (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
    (f : Hom W.toAffine W.toAffine) :
    Module.End ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point) :=
  TateModule.mapLinearMap (f.map (algebraMap F K)).pointMapHom

/-- Evaluation of `endomorphismTateMap` at level `n`: the `n`-th component is `f` applied to the
`n`-th component. -/
@[simp]
theorem coe_proj_endomorphismTateMap {F K : Type*} [Field F] [Field K] [DecidableEq K]
    [Algebra F K] (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
    (f : Hom W.toAffine W.toAffine) (x : TateModule ℓ (W⁄K).toAffine.Point) (n : ℕ) :
    (TateModule.proj n (endomorphismTateMap W ℓ f x) : (W⁄K).toAffine.Point) =
      (f.map (algebraMap F K)).pointMap (TateModule.proj n x : (W⁄K).toAffine.Point) := by
  let x' : TateModule ℓ (W.toAffine.map (algebraMap F K)).Point := x
  change (TateModule.proj n
    (TateModule.mapLinearMap (f.map (algebraMap F K)).pointMapHom x') :
      (W.toAffine.map (algebraMap F K)).Point) = _
  rw [TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply,
    Hom.pointMapHom_apply]
  rfl

/-- The identity endomorphism acts as the identity on the `ℓ`-adic Tate module. -/
theorem endomorphismTateMap_one {F K : Type*} [Field F] [Field K] [DecidableEq K]
    [Algebra F K] (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] :
    endomorphismTateMap (K := K) W ℓ 1 = 1 := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  rw [coe_proj_endomorphismTateMap, one_apply_eq_self, Hom.one_def, Hom.id_map]
  let P : (W.toAffine.map (algebraMap F K)).Point := (TateModule.proj n x : (W⁄K).toAffine.Point)
  exact Hom.id_pointMap P

/-- Composition of `F`-endomorphisms induces composition on the `ℓ`-adic Tate module. -/
theorem endomorphismTateMap_mul {F K : Type*} [Field F] [Field K] [DecidableEq K]
    [Algebra F K] (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
    (f g : Hom W.toAffine W.toAffine) :
    endomorphismTateMap (K := K) W ℓ (f * g) =
      endomorphismTateMap (K := K) W ℓ f * endomorphismTateMap (K := K) W ℓ g := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  rw [mul_apply_eq_comp, coe_proj_endomorphismTateMap, coe_proj_endomorphismTateMap,
    coe_proj_endomorphismTateMap, ← Hom.mapRingHom_apply, map_mul, Hom.mul_def,
    Hom.mapRingHom_apply, Hom.mapRingHom_apply]
  let P : (W.toAffine.map (algebraMap F K)).Point := (TateModule.proj n x : (W⁄K).toAffine.Point)
  exact Hom.comp_pointMap (f.map (algebraMap F K)) (g.map (algebraMap F K)) P

/-- Negation of an `F`-endomorphism negates its action on the `ℓ`-adic Tate module. -/
@[simp]
theorem endomorphismTateMap_neg {F K : Type*} [Field F] [Field K] [DecidableEq K]
    [Algebra F K] (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
    (f : Hom W.toAffine W.toAffine) :
    endomorphismTateMap (K := K) W ℓ (-f) = -endomorphismTateMap (K := K) W ℓ f := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  rw [LinearMap.neg_apply, coe_proj_endomorphismTateMap, map_neg, AddSubgroup.coe_neg,
    coe_proj_endomorphismTateMap, Hom.map_neg]
  let P : (W.toAffine.map (algebraMap F K)).Point := (TateModule.proj n x : (W⁄K).toAffine.Point)
  exact Hom.neg_pointMap (f.map (algebraMap F K)) P

/-- Base change of an `F`-endomorphism commutes with the `ℓ`-adic Galois representation on
`T_ℓ(W⁄K)`. -/
theorem cmEndomorphism_commute_tateModuleGaloisRepresentation {F K : Type*} [Field F] [Field K]
    [DecidableEq K] [Algebra F K] (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
    (f : Hom W.toAffine W.toAffine) (σ : K ≃ₐ[F] K) :
    Commute (W.tateModuleGaloisRepresentation ℓ σ) (endomorphismTateMap W ℓ f) := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coe_proj_tateModuleGaloisRepresentation,
    coe_proj_endomorphismTateMap, coe_proj_endomorphismTateMap,
    coe_proj_tateModuleGaloisRepresentation]
  exact (Hom.pointMap_map_algebraMap_map f σ.toAlgHom _).symm

private theorem endomorphismTateMap_zsmul_one {F K : Type*} [Field F] [Field K] [DecidableEq K]
    [Algebra F K] (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (m : ℤ) :
    endomorphismTateMap (K := K) W ℓ (m • (1 : Hom W.toAffine W.toAffine)) =
      (m : ℤ_[ℓ]) • (1 : Module.End ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point)) := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  rw [coe_proj_endomorphismTateMap, LinearMap.smul_apply, one_apply_eq_self,
    Int.cast_smul_eq_zsmul ℤ_[ℓ] m x, map_zsmul, AddSubgroup.coe_zsmul, Hom.map_zsmul,
    Hom.one_def, Hom.id_map]
  let P : (W.toAffine.map (algebraMap F K)).Point := (TateModule.proj n x : (W⁄K).toAffine.Point)
  rw [Hom.zsmul_pointMap m (Hom.id (W.toAffine.map (algebraMap F K))) P, Hom.id_pointMap P]
  rfl

/-- **Abelianness of the `ℓ`-adic Galois representation of a CM elliptic curve**: if an elliptic
curve `W` over a field `F` of characteristic zero admits an `F`-endomorphism `f` which is not
multiplication by an integer, then for every prime `ℓ` and every algebraically closed extension
`K` of `F`, the image of `Gal(K / F)` on `T_ℓ(W⁄K)` is abelian. -/
theorem cmEllipticCurve_tateModule_commute {F K : Type*} [Field F] [CharZero F] [Field K]
    [DecidableEq K] [Algebra F K] [IsAlgClosed K] (W : WeierstrassCurve F) [W.IsElliptic]
    {f : Hom W.toAffine W.toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom W.toAffine W.toAffine))
    (ℓ : ℕ) [Fact ℓ.Prime] (σ τ : K ≃ₐ[F] K) :
    Commute (W.tateModuleGaloisRepresentation ℓ σ) (W.tateModuleGaloisRepresentation ℓ τ) := by
  obtain rfl : ‹DecidableEq K› = fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hℓK : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  let t : ℤ := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1
  let x : Hom W.toAffine W.toAffine := 2 • f - t • 1
  have hx_dual : x.dual = -x := Hom.dual_two_nsmul_sub_polar_smul_one f
  have hx_sq : x * x = -((x.degree : ℤ) • 1) :=
    Hom.mul_self_eq_neg_degree_of_dual_eq_neg hx_dual
  have hx_ne : x ≠ 0 := by
    intro h0
    have h2f : (2 : ℤ) • f ∈ Set.range (Int.castRingHom (Hom W.toAffine W.toAffine)) := by
      refine ⟨t, ?_⟩
      have heq : (2 : ℤ) • f = t • (1 : Hom W.toAffine W.toAffine) := by
        simpa [two_smul] using sub_eq_zero.mp h0
      change (t : Hom W.toAffine W.toAffine) = (2 : ℤ) • f
      rw [← zsmul_one, ← heq]
    obtain ⟨n, hn⟩ := Hom.mem_range_of_zsmul_mem_range
      (R := ℤ) (ι := Int.castRingHom (Hom W.toAffine W.toAffine))
      Int.cast_injective (by norm_num : (2 : ℤ) ≠ 0) h2f
    exact hf ⟨n, hn⟩
  have hdeg_ne : x.degree ≠ 0 := (Hom.degree_eq_zero_iff x).not.mpr hx_ne
  obtain ⟨e⟩ := (W⁄K).nonempty_linearEquiv_tateModule hℓK
  let toMat : Module.End ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point) →+*
      Matrix (Fin 2) (Fin 2) ℤ_[ℓ] :=
    (LinearMap.toMatrixAlgEquiv' (R := ℤ_[ℓ]) (n := Fin 2)).toRingHom.comp
      e.conjRingEquiv.toRingHom
  let emb : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] →+* Module.End ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]) :=
    (Matrix.toLinAlgEquiv' (R := ℚ_[ℓ]) (n := Fin 2)).toRingHom.comp
      (RingHom.mapMatrix (algebraMap ℤ_[ℓ] ℚ_[ℓ]))
  let Φ : Module.End ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point) →+*
      Module.End ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]) := emb.comp toMat
  have htoMat_inj : Function.Injective toMat :=
    (LinearMap.toMatrixAlgEquiv' (R := ℤ_[ℓ]) (n := Fin 2)).injective.comp
      e.conjRingEquiv.injective
  have htoMat_smul (c : ℤ_[ℓ]) (T : Module.End ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point)) :
      toMat (c • T) = c • toMat T := by
    have hconj : e.conjRingEquiv (c • T) = c • e.conjRingEquiv T :=
      LinearMap.ext fun y ↦ by
        change e (c • T (e.symm y)) = c • e (T (e.symm y))
        exact map_smul e c _
    change LinearMap.toMatrixAlgEquiv' (e.conjRingEquiv (c • T)) =
      c • LinearMap.toMatrixAlgEquiv' (e.conjRingEquiv T)
    rw [hconj, map_smul]
  have hΦ_inj : Function.Injective Φ := by
    have h2 : Function.Injective
        (RingHom.mapMatrix (m := Fin 2) (algebraMap ℤ_[ℓ] ℚ_[ℓ])) :=
      fun M N hMN ↦ Matrix.ext fun i j ↦
        PadicInt.coe_inj.mp (by simpa [PadicInt.algebraMap_apply] using congrFun (congrFun hMN i) j)
    exact ((Matrix.toLinAlgEquiv' (R := ℚ_[ℓ]) (n := Fin 2)).injective.comp h2).comp htoMat_inj
  have hpair_endo (g : Hom W.toAffine W.toAffine)
      (u v : TateModule ℓ (W⁄K).toAffine.Point) :
      (W⁄K).tateModuleWeilPairing hℓK (endomorphismTateMap W ℓ g u) v =
        (W⁄K).tateModuleWeilPairing hℓK u (endomorphismTateMap W ℓ g.dual v) := by
    apply PadicTateTwist.ext
    intro n
    rw [proj_tateModuleWeilPairing, proj_tateModuleWeilPairing]
    set gK := g.map (algebraMap F K)
    have hdualK : g.dual.map (algebraMap F K) = gK.dual := Hom.dual_map g (algebraMap F K)
    rcases Hom.eq_zero_or_exists_ofIsogeny gK with hg0 | ⟨φ, hφ⟩
    · have hgd0 : gK.dual = 0 := by rw [hg0, Hom.dual_zero]
      have hu : TateModule.proj n (endomorphismTateMap W ℓ g u) = 0 := Subtype.ext <| by
        rw [coe_proj_endomorphismTateMap, show g.map (algebraMap F K) = gK from rfl, hg0,
          AddSubgroup.coe_zero]
        let Pu : (W.toAffine.map (algebraMap F K)).Point :=
          (TateModule.proj n u : (W⁄K).toAffine.Point)
        exact Hom.zero_pointMap Pu
      have hv : TateModule.proj n (endomorphismTateMap W ℓ g.dual v) = 0 := Subtype.ext <| by
        rw [coe_proj_endomorphismTateMap, hdualK, hgd0, AddSubgroup.coe_zero]
        let Pv : (W.toAffine.map (algebraMap F K)).Point :=
          (TateModule.proj n v : (W⁄K).toAffine.Point)
        exact Hom.zero_pointMap Pv
      rw [hu, hv, map_zero, map_zero, AddMonoidHom.zero_apply]
    · have : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
      have hS : (Hom.ofIsogeny φ).pointMap (TateModule.proj n u : (W⁄K).toAffine.Point) =
          (TateModule.proj n (endomorphismTateMap W ℓ g u) : (W⁄K).toAffine.Point) := by
        rw [coe_proj_endomorphismTateMap, show g.map (algebraMap F K) = gK from rfl, hφ]
      have hT : (Hom.ofIsogeny φ.dual).pointMap (TateModule.proj n v : (W⁄K).toAffine.Point) =
          (TateModule.proj n (endomorphismTateMap W ℓ g.dual v) : (W⁄K).toAffine.Point) := by
        rw [coe_proj_endomorphismTateMap, hdualK, hφ, Hom.dual_ofIsogeny]
      exact φ.weilPairing_eq_weilPairing_dual (ℓ ^ n) (by simpa using pow_ne_zero n hℓK) hS hT
  have hnot_scalar : ∀ c : ℚ_[ℓ],
      Φ (endomorphismTateMap W ℓ x) ≠ c • (LinearMap.id : Module.End ℚ_[ℓ] (Fin 2 → ℚ_[ℓ])) := by
    intro c hc
    let M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := toMat (endomorphismTateMap W ℓ x)
    have hM_map : M.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) = c • (1 : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) := by
      apply (Matrix.toLinAlgEquiv' (R := ℚ_[ℓ]) (n := Fin 2)).injective
      simpa [Φ, emb, M, map_smul, map_one, Module.End.one_eq_id] using hc
    have hdiag : algebraMap ℤ_[ℓ] ℚ_[ℓ] (M 0 0) = c := by
      simpa using congrFun (congrFun hM_map 0) 0
    have hM_eq : M = (M 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) := by
      ext i j
      have hij := congrFun (congrFun hM_map i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, PadicInt.algebraMap_apply] at hij
      rw [← hdiag, PadicInt.algebraMap_apply] at hij
      by_cases h : i = j <;> simpa [h, Matrix.one_apply] using hij
    have hTx_scalar : endomorphismTateMap (K := K) W ℓ x =
        (M 0 0) • (1 : Module.End ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point)) := by
      apply htoMat_inj
      calc
        M = (M 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) := hM_eq
        _ = toMat ((M 0 0) • 1) := by rw [htoMat_smul, map_one]
    have hzero_all : ∀ u : TateModule ℓ (W⁄K).toAffine.Point,
        ((2 : ℤ_[ℓ]) * M 0 0) • u = 0 := by
      intro u
      apply (W⁄K).tateModuleWeilPairing_nondegenerate hℓK
      intro v
      have hpair := hpair_endo x u v
      rw [hx_dual, endomorphismTateMap_neg, hTx_scalar] at hpair
      simp only [LinearMap.smul_apply, LinearMap.neg_apply, one_apply_eq_self,
        map_smul, map_neg] at hpair
      have hadd : (M 0 0) • (W⁄K).tateModuleWeilPairing hℓK u v +
          (M 0 0) • (W⁄K).tateModuleWeilPairing hℓK u v = 0 := by
        conv_lhs => arg 1; rw [hpair]
        exact neg_add_cancel _
      rw [map_smul, LinearMap.smul_apply, two_mul, add_smul]
      exact hadd
    have hM00 : M 0 0 = 0 := by
      have hu := congrArg (fun z ↦ e z 0) (hzero_all (e.symm (Pi.single 0 (1 : ℤ_[ℓ]))))
      simp only [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, map_zero, Pi.zero_apply] at hu
      exact (mul_eq_zero.mp hu).resolve_left (by norm_num)
    have hTx0 : endomorphismTateMap (K := K) W ℓ x = 0 := by
      rw [hTx_scalar, hM00, zero_smul]
    have hsq0 : (-((x.degree : ℤ) : ℤ_[ℓ])) •
        (1 : Module.End ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point)) = 0 := by
      have hmul := endomorphismTateMap_mul (K := K) W ℓ x x
      rw [hx_sq, ← neg_smul, endomorphismTateMap_zsmul_one, hTx0, mul_zero] at hmul
      simpa using hmul
    have hdeg_zero : (-((x.degree : ℤ) : ℤ_[ℓ])) = 0 := by
      simpa using congrArg
        (fun g : Module.End ℤ_[ℓ] _ ↦ e (g (e.symm (Pi.single 0 (1 : ℤ_[ℓ])))) 0) hsq0
    have hdeg_pos : ((x.degree : ℕ) : ℤ_[ℓ]) = 0 := by
      have h := neg_eq_zero.mp hdeg_zero
      rwa [Int.cast_natCast] at h
    exact hdeg_ne (Nat.cast_eq_zero.mp hdeg_pos)
  have hcomm_σ : Commute (Φ (W.tateModuleGaloisRepresentation ℓ σ))
      (Φ (endomorphismTateMap W ℓ x)) :=
    (cmEndomorphism_commute_tateModuleGaloisRepresentation W ℓ x σ).map Φ
  have hcomm_τ : Commute (Φ (W.tateModuleGaloisRepresentation ℓ τ))
      (Φ (endomorphismTateMap W ℓ x)) :=
    (cmEndomorphism_commute_tateModuleGaloisRepresentation W ℓ x τ).map Φ
  have hcomm_Φ := commute_of_commute_nonScalar_finrank_two
    (k := ℚ_[ℓ]) (V := Fin 2 → ℚ_[ℓ]) (by simp) hnot_scalar hcomm_σ hcomm_τ
  exact hΦ_inj (by rw [map_mul, map_mul]; exact hcomm_Φ)

/-- **Abelianness of the `ℓ`-adic Galois representation under a `CMAction`**: if a ring `R` acts
faithfully by `F`-endomorphisms on `W` with some element `r ∈ R` outside the image of `ℤ`, then the
`ℓ`-adic Galois representation on `T_ℓ(W⁄K)` has abelian image. -/
theorem cmEllipticCurve_tateModule_commute_of_cmAction {F K R : Type*} [Field F] [CharZero F]
    [Field K] [DecidableEq K] [Algebra F K] [IsAlgClosed K] [Ring R] (W : WeierstrassCurve F)
    [W.IsElliptic] (ι : CMAction R W.toAffine) {r : R} (hr : r ∉ Set.range ((↑) : ℤ → R))
    (ℓ : ℕ) [Fact ℓ.Prime] (σ τ : K ≃ₐ[F] K) :
    Commute (W.tateModuleGaloisRepresentation ℓ σ) (W.tateModuleGaloisRepresentation ℓ τ) :=
  cmEllipticCurve_tateModule_commute W (ι.apply_mem_range_intCast_iff.not.mpr hr) ℓ σ τ

private theorem map_commutator_eq_self_of_nsmul_eq_zero {F K : Type*} [Field F] [CharZero F]
    [Field K] [DecidableEq K] [Algebra F K] [IsAlgClosed K] (W : WeierstrassCurve F)
    [W.IsElliptic] {f : Hom W.toAffine W.toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom W.toAffine W.toAffine)) (σ τ : K ≃ₐ[F] K) :
    ∀ N : ℕ, N ≠ 0 → ∀ P : (W⁄K).toAffine.Point, N • P = 0 →
      Affine.Point.map (σ * τ * σ⁻¹ * τ⁻¹).toAlgHom P = P := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN P hP
    by_cases h1 : N = 1
    · subst h1; rw [one_nsmul] at hP; rw [hP, map_zero]
    · let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have : Fact p.Prime := ⟨hp⟩
      let k := N.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd hN (Nat.minFac_dvd N)
      let M := N / p ^ k
      have hNM : p ^ k * M = N := Nat.mul_div_cancel' (Nat.ordProj_dvd N p)
      have hM_ne : M ≠ 0 := fun h0 ↦ hN (by rw [← hNM, h0, mul_zero])
      have hcop : Nat.Coprime (p ^ k) M := by
        have hndvd : ¬ p ∣ M := fun hdvd ↦ by
          have hle := (hp.pow_dvd_iff_le_factorization hN).mp
            (by rw [← hNM, pow_succ]; exact mul_dvd_mul_left (p ^ k) hdvd)
          omega
        exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      let a : ℤ := Nat.gcdA (p ^ k) M
      let b : ℤ := Nat.gcdB (p ^ k) M
      have hbez : ((p ^ k : ℕ) : ℤ) * a + (M : ℤ) * b = 1 := by
        have hgcd := Nat.gcd_eq_gcd_ab (p ^ k) M
        rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
        exact hgcd.symm
      have hsplit : P = b • (M • P) + a • (p ^ k • P) := by
        calc
          P = (1 : ℤ) • P := (one_zsmul P).symm
          _ = ((M : ℤ) * b + ((p ^ k : ℕ) : ℤ) * a) • P := by rw [add_comm, hbez]
          _ = ((M : ℤ) * b) • P + (((p ^ k : ℕ) : ℤ) * a) • P := add_zsmul _ _ _
          _ = (b * (M : ℤ)) • P + (a * ((p ^ k : ℕ) : ℤ)) • P := by
            rw [mul_comm (M : ℤ), mul_comm _ a]
          _ = b • (M • P) + a • (p ^ k • P) := by
            rw [mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
      have hMP_kill : p ^ k • (M • P) = 0 := by rw [← mul_nsmul', hNM, hP]
      have hpkP_kill : M • (p ^ k • P) = 0 := by rw [← mul_nsmul', mul_comm, hNM, hP]
      have hcomm_rep : W.tateModuleGaloisRepresentation p (σ * τ * σ⁻¹ * τ⁻¹) = 1 := by
        have hcomm := cmEllipticCurve_tateModule_commute W hf p σ τ
        calc
          W.tateModuleGaloisRepresentation p (σ * τ * σ⁻¹ * τ⁻¹)
              = W.tateModuleGaloisRepresentation p σ * W.tateModuleGaloisRepresentation p τ *
                  W.tateModuleGaloisRepresentation p σ⁻¹ *
                  W.tateModuleGaloisRepresentation p τ⁻¹ := by simp only [map_mul]
          _ = W.tateModuleGaloisRepresentation p τ * (W.tateModuleGaloisRepresentation p σ *
                W.tateModuleGaloisRepresentation p σ⁻¹) *
                W.tateModuleGaloisRepresentation p τ⁻¹ := by
              rw [hcomm.eq]; simp only [mul_assoc]
          _ = W.tateModuleGaloisRepresentation p τ *
                W.tateModuleGaloisRepresentation p τ⁻¹ := by
              rw [← map_mul, mul_inv_cancel, map_one, mul_one]
          _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hfix_pk : Affine.Point.map (σ * τ * σ⁻¹ * τ⁻¹).toAlgHom (M • P) = M • P :=
        (W.tateModuleGaloisRepresentation_eq_one_iff hpK).1 hcomm_rep k (M • P) hMP_kill
      have hM_lt : M < N := by
        have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hk_pos)
        calc
          M = 1 * M := (one_mul M).symm
          _ < p ^ k * M := Nat.mul_lt_mul_of_pos_right hpk_gt (Nat.pos_of_ne_zero hM_ne)
          _ = N := hNM
      have hfix_M := ih M hM_lt hM_ne (p ^ k • P) hpkP_kill
      conv_lhs => rw [hsplit]
      rw [map_add, map_zsmul, map_zsmul, hfix_pk, hfix_M, ← hsplit]

/-- **Abelianness of division fields of a CM elliptic curve**: if an elliptic curve `W` over a
characteristic-zero field `F` admits a non-integer `F`-endomorphism `f`, then for every `N ≥ 1`,
the `N`-division field `W.divisionField N` is an abelian Galois extension of `F`. -/
theorem cmEllipticCurve_divisionField_isAbelianGalois {F : Type*} [Field F] [CharZero F]
    (W : WeierstrassCurve F) [W.IsElliptic] {f : Hom W.toAffine W.toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom W.toAffine W.toAffine)) {N : ℕ} (hN : N ≠ 0) :
    IsAbelianGalois F (W.divisionField N) := by
  classical
  have : IsGalois F (W.divisionField N) := W.isGalois_divisionField N
  have : IsMulCommutative Gal(W.divisionField N/F) := .of_comm fun σ τ ↦ by
    let σ' : Gal(AlgebraicClosure F/F) :=
      AlgEquiv.liftNormal (σ.restrictScalars F) (AlgebraicClosure F)
    let τ' : Gal(AlgebraicClosure F/F) :=
      AlgEquiv.liftNormal (τ.restrictScalars F) (AlgebraicClosure F)
    have hlift_res (g : Gal(W.divisionField N/F)) :
        AlgEquiv.restrictNormal (AlgEquiv.liftNormal (g.restrictScalars F) (AlgebraicClosure F))
          (W.divisionField N) = g := by
      refine AlgEquiv.ext fun x ↦ ?_
      have hc := (g.restrictScalars F).liftNormal_commutes (AlgebraicClosure F) x
      have hr := AlgEquiv.restrictNormal_commutes
        (AlgEquiv.liftNormal (g.restrictScalars F) (AlgebraicClosure F)) (W.divisionField N) x
      exact (algebraMap (W.divisionField N) (AlgebraicClosure F)).injective (hr.trans hc)
    have hσ'_res : AlgEquiv.restrictNormal σ' (W.divisionField N) = σ := hlift_res σ
    have hτ'_res : AlgEquiv.restrictNormal τ' (W.divisionField N) = τ := hlift_res τ
    have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hfix : absoluteGaloisGroupRestrictEquiv F (σ' * τ' * σ'⁻¹ * τ'⁻¹) ∈
        (W.divisionField N).fixingSubgroup := by
      rw [W.mem_fixingSubgroup_divisionField_iff, W.forall_smul_torsionCoeff_eq_self_iff hNF]
      exact map_commutator_eq_self_of_nsmul_eq_zero W hf σ' τ' N hN
    have hres_one : AlgEquiv.restrictNormal (σ' * τ' * σ'⁻¹ * τ'⁻¹) (W.divisionField N) = 1 := by
      refine AlgEquiv.ext fun x ↦ ?_
      rw [AlgEquiv.one_apply]
      have hmem := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hfix x x.2
      have hcomm := (σ' * τ' * σ'⁻¹ * τ'⁻¹).restrictNormal_commutes (W.divisionField N) x
      have hcoe := coe_absoluteGaloisGroupRestrictEquiv_apply F (σ' * τ' * σ'⁻¹ * τ'⁻¹) x.1
      have hval : algebraMap (W.divisionField N) (AlgebraicClosure F)
          ((σ' * τ' * σ'⁻¹ * τ'⁻¹).restrictNormal (W.divisionField N) x) =
          algebraMap (W.divisionField N) (AlgebraicClosure F) x := by
        rw [hcomm]
        change (σ' * τ' * σ'⁻¹ * τ'⁻¹) (x.1 : AlgebraicClosure F) = (x.1 : AlgebraicClosure F)
        rw [← hcoe, hmem]
      exact (algebraMap (W.divisionField N) (AlgebraicClosure F)).injective hval
    have hcomm_eq : σ * τ * σ⁻¹ * τ⁻¹ = 1 := by
      have hhom : AlgEquiv.restrictNormalHom (W.divisionField N) (σ' * τ' * σ'⁻¹ * τ'⁻¹) = 1 :=
        hres_one
      rw [map_mul, map_mul, map_mul, map_inv, map_inv] at hhom
      change AlgEquiv.restrictNormal σ' (W.divisionField N) *
        AlgEquiv.restrictNormal τ' (W.divisionField N) *
        (AlgEquiv.restrictNormal σ' (W.divisionField N))⁻¹ *
        (AlgEquiv.restrictNormal τ' (W.divisionField N))⁻¹ = 1 at hhom
      rwa [hσ'_res, hτ'_res] at hhom
    calc
      σ * τ = (σ * τ * σ⁻¹ * τ⁻¹) * (τ * σ) := by group
      _ = 1 * (τ * σ) := by rw [hcomm_eq]
      _ = τ * σ := one_mul _
  exact {}

/-- **Abelianness of division fields under a `CMAction`**: if `R` acts faithfully by
`F`-endomorphisms on `W` with some non-integer element, then `W.divisionField N` is abelian Galois
over `F` for every `N ≥ 1`. -/
theorem cmEllipticCurve_divisionField_isAbelianGalois_of_cmAction {F R : Type*} [Field F]
    [CharZero F] [Ring R] (W : WeierstrassCurve F) [W.IsElliptic] (ι : CMAction R W.toAffine)
    {r : R} (hr : r ∉ Set.range ((↑) : ℤ → R)) {N : ℕ} (hN : N ≠ 0) :
    IsAbelianGalois F (W.divisionField N) :=
  cmEllipticCurve_divisionField_isAbelianGalois W (ι.apply_mem_range_intCast_iff.not.mpr hr) hN

end CentralizerAndCM

/-! ### Serre-Tate good-reduction criterion outside the Grossencharacter conductor -/

section SerreTateGrossencharacter

variable {F : Type} [Field F] [NumberField F]

/-- **Local completion equivalence for good reduction**: an elliptic curve `W` over a number field
`F` has good reduction at the localization `Localization.AtPrime v.asIdeal` if and only if its base
change to the completion `v.adicCompletion F` has good reduction at `𝒪[v.adicCompletion F]`. -/
theorem hasGoodReduction_minimal_adicCompletion_iff (W : WeierstrassCurve F) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 F)) :
    ((W.baseChange (v.adicCompletion F)).minimal 𝒪[v.adicCompletion F]).HasGoodReduction
        𝒪[v.adicCompletion F] ↔
      (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal) := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  set M := W.minimal (Localization.AtPrime v.asIdeal)
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal (Localization.AtPrime v.asIdeal)
  have hCv : C.baseChange (v.adicCompletion F) • W.baseChange (v.adicCompletion F) =
      M.baseChange (v.adicCompletion F) := by rw [baseChange_smul_baseChange, hC]
  have : IsMinimal 𝒪[v.adicCompletion F] (M.baseChange (v.adicCompletion F)) :=
    (isMinimal_adicCompletion_baseChange_iff v M).mpr inferInstance
  have hmin_eq :
      ((W.baseChange (v.adicCompletion F)).minimal 𝒪[v.adicCompletion F]).HasGoodReduction
          𝒪[v.adicCompletion F] ↔
        (M.baseChange (v.adicCompletion F)).HasGoodReduction 𝒪[v.adicCompletion F] := by
    rw [← hasGoodReduction_minimal_smul_iff 𝒪[v.adicCompletion F]
        (C.baseChange (v.adicCompletion F)) (W.baseChange (v.adicCompletion F)), hCv]
    obtain ⟨D, hD⟩ :=
      (M.baseChange (v.adicCompletion F)).exists_smul_eq_minimal 𝒪[v.adicCompletion F]
    rw [hasGoodReduction_minimal_iff, valuation_Δ_eq_of_isMinimal_smul 𝒪[v.adicCompletion F] D hD]
    exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.goodReduction⟩
  rw [hmin_eq, hasGoodReduction_iff_isUnit_integralModel_Δ,
    hasGoodReduction_iff_isUnit_integralModel_Δ]
  have hv₂ := v.integers_valuation_of_isLocalizationAtPrime
    (Localization.AtPrime v.asIdeal) (K := F)
  have hloc : IsUnit (M.integralModel (Localization.AtPrime v.asIdeal)).Δ ↔
      v.valuation F M.Δ = 1 := by
    rw [← integralModel_Δ_eq (Localization.AtPrime v.asIdeal) M]
    exact hv₂.isUnit_iff_valuation_eq_one
  have hcomp : IsUnit ((M.baseChange (v.adicCompletion F)).integralModel 𝒪[v.adicCompletion F]).Δ ↔
      v.valuation F M.Δ = 1 :=
    isUnit_integer_adicCompletion_iff_valuation_eq_one (𝓞 F) v <| by
      rw [integralModel_Δ_eq 𝒪[v.adicCompletion F] (M.baseChange (v.adicCompletion F)),
        WeierstrassCurve.baseChange, map_Δ]
  rw [hcomp, hloc]

/-- **Local inertia compatibility between an elliptic curve and a Hecke character**: at a finite
place `v` of a number field `F` and a prime `ℓ` invertible in the residue field `𝓀[F_v]`, the
`ℓ`-adic inertia action on `T_ℓ(W_{F_v})` matches the restriction of `ψ_v` to `U(F_v, 0) = 𝒪_{F_v}ˣ`
via local Artin reciprocity `artinMap (v.adicCompletion F)` (Serre-Tate 1968, Theorem 10). -/
def HasGrossencharacterInertiaCompat (W : WeierstrassCurve F)
    (ψ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F)) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : DecidableEq (AlgebraicClosure (v.adicCompletion F)) := Classical.decEq _
  (ℓ : 𝓀[v.adicCompletion F]) ≠ 0 ∧
    ∀ u : (v.adicCompletion F)ˣ, u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0 →
      ∀ σ : Field.absoluteGaloisGroup (v.adicCompletion F),
        (σ : Field.absoluteGaloisGroupAbelianization (v.adicCompletion F)) =
          artinMap (v.adicCompletion F) u →
        ((W.baseChange (v.adicCompletion F)).tateModuleGaloisRepresentation ℓ σ = 1 ↔
          ψ.finiteComponent v u = 1)

/-- **Serre-Tate exact good-reduction equivalence** (Serre-Tate 1968, Theorem 10 & Corollary 1):
when the local inertia action on `T_ℓ(W_{F_v})` is compatible with a Hecke character `ψ`, the curve
`W` has good reduction at `v` if and only if `v` does not divide the finite conductor of `ψ`. -/
theorem cmEllipticCurve_goodReduction_iff_not_dvd_conductor (W : WeierstrassCurve F) [W.IsElliptic]
    (ψ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F)) {ℓ : ℕ} [Fact ℓ.Prime]
    (hcompat : HasGrossencharacterInertiaCompat W ψ v ℓ) :
    (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal) ↔
      ¬ v.asIdeal ∣ ψ.finiteConductor := by
  classical
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨hℓ, hrel⟩ := hcompat
  rw [← hasGoodReduction_minimal_adicCompletion_iff W v, ψ.dvd_finiteConductor_iff v, not_not,
    ψ.conductorExponent_eq_zero_iff v]
  set Fv := v.adicCompletion F
  set Wv := W.baseChange Fv
  obtain ⟨C, hC⟩ := Wv.exists_smul_eq_minimal 𝒪[Fv]
  have hnos :=
    hasGoodReduction_iff_forall_mem_inertiaSubgroup_tateModuleGaloisRepresentation_eq_one
      (W := Wv.minimal 𝒪[Fv]) (ℓ := ℓ) hℓ
  have hC_tate (σ : Field.absoluteGaloisGroup Fv) :
      (Wv.minimal 𝒪[Fv]).tateModuleGaloisRepresentation ℓ σ = 1 ↔
        Wv.tateModuleGaloisRepresentation ℓ σ = 1 := by
    rw [← hC]
    let σ' : Gal(AlgebraicClosure Fv/Fv) := σ
    have hℓKv : (ℓ : AlgebraicClosure Fv) ≠ 0 := natCast_ne_zero_of_residueField_natCast_ne_zero hℓ
    change (C • Wv).tateModuleGaloisRepresentation ℓ σ' = 1 ↔
      Wv.tateModuleGaloisRepresentation ℓ σ' = 1
    rw [WeierstrassCurve.tateModuleGaloisRepresentation_eq_one_iff hℓKv,
      WeierstrassCurve.tateModuleGaloisRepresentation_eq_one_iff hℓKv]
    let eC := Wv.pointEquivVariableChange (AlgebraicClosure Fv) C
    constructor <;> intro h k P hP
    · have hQ : ℓ ^ k • eC.symm P = 0 := by simpa [eC] using congrArg eC.symm hP
      have hfix := h k (eC.symm P) hQ
      have hcomm := map_pointEquivVariableChange Wv (AlgebraicClosure Fv) C σ'.toAlgHom (eC.symm P)
      simpa [eC, hfix] using hcomm
    · have hQ : ℓ ^ k • eC P = 0 := by simpa [eC] using congrArg eC hP
      have hfix := h k (eC P) hQ
      have hcomm := map_pointEquivVariableChange_symm Wv (AlgebraicClosure Fv) C σ'.toAlgHom (eC P)
      simpa [eC, hfix] using hcomm
  rw [hnos]
  constructor
  · intro hI u hu
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap Fv u)
    have hσI : σ ∈ inertiaSubgroup Fv :=
      mem_inertiaSubgroup_of_mk_eq_artinMap Fv u ((mem_unitFiltration_zero _).1 hu) σ hσ
    exact (hrel u hu σ hσ).1 ((hC_tate σ).1 (hI σ hσI))
  · intro hψ σ hσI
    have hmem : (σ : Field.absoluteGaloisGroupAbelianization Fv) ∈
        (TauCeti.unitFiltration Fv 0).map (artinMap Fv) := by
      rw [map_artinMap_unitFiltration_zero]
      exact ⟨σ, hσI, rfl⟩
    obtain ⟨u, hu, huσ⟩ := hmem
    exact (hC_tate σ).2 ((hrel u hu σ huσ.symm).2 (hψ u hu))

/-- **Serre-Tate good-reduction criterion outside the Grossencharacter conductor** (Serre-Tate 1968,
Theorem 10): if `W` is an elliptic curve over a number field `F` whose local inertia action at `v`
is compatible with a Grossencharacter `ψ : Grossencharacter F 𝔪`, and `v` does not divide the
finite conductor of `ψ`, then `W` has good reduction at `v` (both over `Localization.AtPrime` and
over `𝒪[v.adicCompletion F]`) and `v` does not divide the algorithmic conductor of `W`. -/
theorem cmEllipticCurve_goodReduction_outside_conductor {𝔪 : Modulus F} (W : WeierstrassCurve F)
    [W.IsElliptic] (ψ : TauCeti.LFunctions.Grossencharacter F 𝔪) (v : HeightOneSpectrum (𝓞 F))
    {ℓ : ℕ} [Fact ℓ.Prime]
    (hcompat : HasGrossencharacterInertiaCompat W ψ.toHeckeCharacter v ℓ)
    (hv : ¬ v.asIdeal ∣ ψ.toHeckeCharacter.finiteConductor) :
    (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal) ∧
      ((W.baseChange (v.adicCompletion F)).minimal 𝒪[v.adicCompletion F]).HasGoodReduction
        𝒪[v.adicCompletion F] ∧
      ¬ v.asIdeal ∣ W.algorithmicConductor (𝓞 F) := by
  have hgood := (cmEllipticCurve_goodReduction_iff_not_dvd_conductor W ψ.toHeckeCharacter v
    hcompat).2 hv
  exact ⟨hgood, (hasGoodReduction_minimal_adicCompletion_iff W v).2 hgood,
    (W.dvd_algorithmicConductor_iff v).not.mpr (not_not.mpr hgood)⟩

/-- **Good reduction outside the modulus of definition of a Grossencharacter**: since the finite
conductor of `ψ : Grossencharacter F 𝔪` divides `𝔪.finitePart`, `W` has good reduction at every
finite place `v` not dividing `𝔪.finitePart`. -/
theorem cmEllipticCurve_goodReduction_outside_modulus {𝔪 : Modulus F} (W : WeierstrassCurve F)
    [W.IsElliptic] (ψ : TauCeti.LFunctions.Grossencharacter F 𝔪) (v : HeightOneSpectrum (𝓞 F))
    {ℓ : ℕ} [Fact ℓ.Prime]
    (hcompat : HasGrossencharacterInertiaCompat W ψ.toHeckeCharacter v ℓ)
    (hv : ¬ v.asIdeal ∣ 𝔪.finitePart) :
    (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal) ∧
      ¬ v.asIdeal ∣ W.algorithmicConductor (𝓞 F) := by
  have h := cmEllipticCurve_goodReduction_outside_conductor W ψ v hcompat
    (fun hdvd ↦ hv (dvd_trans hdvd ψ.finiteConductor_dvd_finitePart))
  exact ⟨h.1, h.2.2⟩

/-- **Prime divisors of the curve conductor match the Grossencharacter conductor**: when `W` is
locally compatible with `ψ` at every finite place, a height-one prime `v` divides
`W.algorithmicConductor (𝓞 F)` if and only if it divides `ψ.toHeckeCharacter.finiteConductor`, and
`W` has good reduction everywhere if and only if `ψ` is everywhere unramified. -/
theorem cmEllipticCurve_algorithmicConductor_prime_dvd_iff {𝔪 : Modulus F} (W : WeierstrassCurve F)
    [W.IsElliptic] (ψ : TauCeti.LFunctions.Grossencharacter F 𝔪)
    (hcompat : ∀ v : HeightOneSpectrum (𝓞 F),
      ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), HasGrossencharacterInertiaCompat W ψ.toHeckeCharacter v ℓ) :
    (∀ v : HeightOneSpectrum (𝓞 F),
        v.asIdeal ∣ W.algorithmicConductor (𝓞 F) ↔
          v.asIdeal ∣ ψ.toHeckeCharacter.finiteConductor) ∧
      (W.algorithmicConductor (𝓞 F) = ⊤ ↔ ψ.toHeckeCharacter.finiteConductor = ⊤) := by
  have hprime (v : HeightOneSpectrum (𝓞 F)) :
      v.asIdeal ∣ W.algorithmicConductor (𝓞 F) ↔
        v.asIdeal ∣ ψ.toHeckeCharacter.finiteConductor := by
    obtain ⟨ℓ, _, hcv⟩ := hcompat v
    rw [W.dvd_algorithmicConductor_iff v,
      cmEllipticCurve_goodReduction_iff_not_dvd_conductor W ψ.toHeckeCharacter v hcv, not_not]
  refine ⟨hprime, ?_⟩
  rw [W.algorithmicConductor_eq_top_iff, ψ.toHeckeCharacter.finiteConductor_eq_top_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← not_not (a := (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction _),
    ← W.dvd_algorithmicConductor_iff v, hprime v, ψ.toHeckeCharacter.dvd_finiteConductor_iff v,
    not_not]

/-- **Unramifiedness of Hecke characters persists under base change**: for an extension `L / F` of
number fields, if a Hecke character `ψ` of `F` is unramified at `v = w.under (𝓞 F)`, then its base
change `HeckeCharacter.baseChange L ψ` is unramified at `w`. -/
theorem heckeCharacter_baseChange_unramified_of_unramified {L : Type} [Field L] [NumberField L]
    [Algebra F L] (ψ : HeckeCharacter F) (w : HeightOneSpectrum (𝓞 L))
    (hv : ¬ (w.under (𝓞 F)).asIdeal ∣ ψ.finiteConductor) :
    ¬ w.asIdeal ∣ (HeckeCharacter.baseChange L ψ).finiteConductor := by
  have : Finite (𝓞 F ⧸ (w.under (𝓞 F)).asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient (w.under (𝓞 F)).ne_bot
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  rw [HeckeCharacter.dvd_finiteConductor_iff, not_not, HeckeCharacter.conductorExponent_eq_zero_iff]
  rw [HeckeCharacter.dvd_finiteConductor_iff, not_not,
    HeckeCharacter.conductorExponent_eq_zero_iff] at hv
  intro u hu
  rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.baseChange_apply,
    ideleClassNormMap_ofAdicCompletion (w.under (𝓞 F)) w, ← HeckeCharacter.finiteComponent_apply]
  exact hv _ (normUnits_mem_unitFiltration_zero_iff.2 hu)

end SerreTateGrossencharacter

/-! ### Good reduction of CM elliptic curves over Weber ray class fields -/

section RayClassFieldGoodReduction

variable {F : Type} [Field F] [NumberField F]

/-- The abelian conductor of the `N`-division field `W.divisionField N` of an elliptic curve `W`
over a number field `F`, for `N ≠ 0`. -/
def divisionFieldConductor (W : WeierstrassCurve F) [W.IsElliptic] (N : ℕ) (hN : N ≠ 0) :
    Modulus F :=
  have : NeZero N := ⟨hN⟩
  have : FiniteDimensional F (W.divisionField N) := inferInstance
  have : NumberField (W.divisionField N) := NumberField.of_module_finite F (W.divisionField N)
  abelianConductor F (W.divisionField N)

private def pointBaseChangeHom {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    [Algebra K L] (W : WeierstrassCurve K) :
    W.toAffine.Point →+ (W⁄L).toAffine.Point :=
  (Affine.Point.baseChange (W' := W.toAffine) K L).comp
    (AddEquiv.cast (M := fun V : WeierstrassCurve.Affine K ↦ V.Point)
      (Affine.baseChange_self W.toAffine).symm).toAddMonoidHom

private theorem pointBaseChangeHom_injective {K L : Type*} [Field K] [Field L] [DecidableEq K]
    [DecidableEq L] [Algebra K L] (W : WeierstrassCurve K) :
    Function.Injective (pointBaseChangeHom (L := L) W) :=
  (Affine.Point.map_injective (W' := W.toAffine) (Algebra.ofId K L)).comp
    (AddEquiv.cast (M := fun V : WeierstrassCurve.Affine K ↦ V.Point)
      (Affine.baseChange_self W.toAffine).symm).injective

private theorem map_pointBaseChangeHom {K L : Type*} [Field K] [Field L] [DecidableEq K]
    [DecidableEq L] [Algebra K L] (W : WeierstrassCurve K) (σ : L ≃ₐ[K] L) (P : W.toAffine.Point) :
    Affine.Point.map σ.toAlgHom (pointBaseChangeHom (L := L) W P) =
      pointBaseChangeHom (L := L) W P :=
  Affine.Point.map_baseChange σ.toAlgHom _

private theorem goodReduction_over_extension_of_divisionField_le (W : WeierstrassCurve F)
    [W.IsElliptic] (hj : IsLocalization.IsInteger (𝓞 F) W.j)
    {N : ℕ} (hN : 3 ≤ N) (L : IntermediateField F (SeparableClosure F))
    [NumberField L] (hdiv : W.divisionField N ≤ L)
    (w : HeightOneSpectrum (𝓞 L)) (hw : ((N : ℕ) : 𝓞 L) ∉ w.asIdeal) :
    ((W.baseChange L).minimal (Localization.AtPrime w.asIdeal)).HasGoodReduction
        (Localization.AtPrime w.asIdeal) ∧
      ¬ w.asIdeal ∣ (W.baseChange L).algorithmicConductor (𝓞 L) := by
  classical
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  set Lw := w.adicCompletion L
  set WL := W.baseChange L
  set WLw := WL.baseChange Lw
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNw : (N : 𝓀[Lw]) ≠ 0 := fun h0 ↦
    hw ((w.ringChar_residueField_adicCompletion_dvd_iff).mp ((ringChar.spec 𝓀[Lw] N).mp h0))
  have hj_Lw : IsLocalization.IsInteger 𝒪[Lw] WLw.j := by
    obtain ⟨j₀, hj₀⟩ := hj
    have hj_eq : WLw.j = algebraMap L Lw (algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) j₀)) := by
      have h1 : WL.j = algebraMap F L W.j := map_j W (algebraMap F L)
      have h2 : WLw.j = algebraMap L Lw WL.j := map_j WL (algebraMap L Lw)
      rw [h2, h1, ← hj₀, ← IsScalarTower.algebraMap_apply (𝓞 F) F L,
        IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L]
    have hmem_int : WLw.j ∈ 𝒪[Lw] := by
      rw [show 𝒪[Lw] = (ValuativeRel.valuation Lw).integer from rfl,
        w.integer_eq_adicCompletionIntegers (K := L), ValuationSubring.mem_toSubring,
        HeightOneSpectrum.mem_adicCompletionIntegers, hj_eq,
        HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact w.valuation_le_one (algebraMap (𝓞 F) (𝓞 L) j₀)
    exact ⟨⟨WLw.j, hmem_int⟩, rfl⟩
  obtain ⟨C, hC⟩ := WLw.exists_smul_eq_minimal 𝒪[Lw]
  have hmin_C : IsMinimal 𝒪[Lw] (C • WLw) := hC ▸ inferInstance
  have hpot_C : (C • WLw).HasPotentialGoodReduction 𝒪[Lw] := by
    rw [hasPotentialGoodReduction_smul]
    exact hasPotentialGoodReduction_of_isInteger_j 𝒪[Lw] hj_Lw
  have hcard_L : Nat.card (AddSubgroup.torsionBy WL.toAffine.Point N) = N ^ 2 :=
    W.natCard_torsionBy_of_divisionField_le hNF hdiv
  have hcard_alg :
      Nat.card (AddSubgroup.torsionBy (WLw⁄(AlgebraicClosure Lw)).toAffine.Point N) = N ^ 2 := by
    have hNalg : ((N : ℤ) : AlgebraicClosure Lw) ≠ 0 := by
      have hNLw : (N : Lw) ≠ 0 := natCast_ne_zero_of_residueField_natCast_ne_zero hNw
      simpa using (map_ne_zero (algebraMap Lw (AlgebraicClosure Lw))).2 hNLw
    have hc := (WLw⁄(AlgebraicClosure Lw)).natCard_torsionBy hNalg
    rwa [Int.natAbs_natCast] at hc
  let ι : WL.toAffine.Point →+ (WLw⁄(AlgebraicClosure Lw)).toAffine.Point :=
    (pointBaseChangeHom (L := AlgebraicClosure Lw) WLw).comp (pointBaseChangeHom (L := Lw) WL)
  have hsurj : ∀ P : (WLw⁄(AlgebraicClosure Lw)).toAffine.Point, N • P = 0 →
      ∃ Q : WL.toAffine.Point, ι Q = P := by
    let φ : AddSubgroup.torsionBy WL.toAffine.Point N →
        AddSubgroup.torsionBy (WLw⁄(AlgebraicClosure Lw)).toAffine.Point N :=
      fun Q ↦ ⟨ι Q.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp Q.2, map_zero]⟩
    have hφ_inj : Function.Injective φ := fun Q₁ Q₂ hQ ↦ Subtype.ext <|
      (pointBaseChangeHom_injective (L := Lw) WL) <|
        (pointBaseChangeHom_injective (L := AlgebraicClosure Lw) WLw) (congrArg Subtype.val hQ)
    have : Finite (AddSubgroup.torsionBy WL.toAffine.Point N) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_L]; positivity)
    have : Finite (AddSubgroup.torsionBy (WLw⁄(AlgebraicClosure Lw)).toAffine.Point N) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_alg]; positivity)
    have hφ_bij : Function.Bijective φ :=
      (Nat.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, hcard_L.trans hcard_alg.symm⟩
    intro P hP
    obtain ⟨Q, hQP⟩ := hφ_bij.2 ⟨P, AddSubgroup.torsionBy.nsmul_iff.2 hP⟩
    exact ⟨Q.1, congrArg Subtype.val hQP⟩
  have hfix : ∀ σ ∈ inertiaSubgroup Lw,
      ∀ P : ((C • WLw)⁄(AlgebraicClosure Lw)).toAffine.Point, N • P = 0 →
        Affine.Point.map σ.toAlgHom P = P := by
    let eC := WLw.pointEquivVariableChange (AlgebraicClosure Lw) C
    intro σ _ P hP
    have hQ0 : N • eC P = 0 := by simpa [eC] using congrArg eC hP
    obtain ⟨Q, hQ⟩ := hsurj (eC P) hQ0
    have hfix0 : Affine.Point.map σ.toAlgHom (eC P) = eC P := by
      rw [← hQ]
      exact map_pointBaseChangeHom WLw σ (pointBaseChangeHom (L := Lw) WL Q)
    have hcomm := map_pointEquivVariableChange_symm WLw (AlgebraicClosure Lw) C σ.toAlgHom (eC P)
    simpa [eC, hfix0] using hcomm
  have hgood_C : (C • WLw).HasGoodReduction 𝒪[Lw] :=
    hpot_C.hasGoodReduction_of_forall_mem_inertiaSubgroup hN hNw hfix
  have hgood_loc : (WL.minimal (Localization.AtPrime w.asIdeal)).HasGoodReduction
      (Localization.AtPrime w.asIdeal) :=
    (hasGoodReduction_minimal_adicCompletion_iff WL w).1 (hC ▸ hgood_C)
  exact ⟨hgood_loc, (WL.dvd_algorithmicConductor_iff w).not.mpr (not_not.mpr hgood_loc)⟩

/-- **Good reduction of a CM elliptic curve over a Weber ray class field outside a level `N ≥ 3`**:
let `W` be an elliptic curve over a number field `F` with integral `j`-invariant (`j ∈ 𝓞 F`) and a
non-integer `F`-endomorphism `f`. For any `N ≥ 3`, setting `𝔪 = divisionFieldConductor W N _`, the
division field `W.divisionField N` is contained in `rayClassField 𝔪`, and over `L = rayClassField 𝔪`
the base change `W.baseChange L` has good reduction at every finite place `w` of `L` not dividing
`N`. -/
theorem cmEllipticCurve_goodReduction_over_rayClassField_outside_level (W : WeierstrassCurve F)
    [W.IsElliptic] (hj : IsLocalization.IsInteger (𝓞 F) W.j)
    {f : Hom W.toAffine W.toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom W.toAffine W.toAffine))
    {N : ℕ} (hN : 3 ≤ N) :
    let 𝔪 := divisionFieldConductor W N (by omega)
    W.divisionField N ≤ rayClassField 𝔪 ∧
      ∀ w : HeightOneSpectrum (𝓞 (rayClassField 𝔪)), ((N : ℕ) : 𝓞 (rayClassField 𝔪)) ∉ w.asIdeal →
        ((W.baseChange (rayClassField 𝔪)).minimal (Localization.AtPrime w.asIdeal)).HasGoodReduction
            (Localization.AtPrime w.asIdeal) ∧
          ¬ w.asIdeal ∣ (W.baseChange (rayClassField 𝔪)).algorithmicConductor
            (𝓞 (rayClassField 𝔪)) := by
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  have : FiniteDimensional F (W.divisionField N) := inferInstance
  have : NumberField (W.divisionField N) := NumberField.of_module_finite F (W.divisionField N)
  have : IsAbelianGalois F (W.divisionField N) :=
    cmEllipticCurve_divisionField_isAbelianGalois W hf hN0
  let 𝔪 := divisionFieldConductor W N hN0
  have hle : W.divisionField N ≤ rayClassField 𝔪 := by
    rw [← IntermediateField.fieldRange_val (W.divisionField N),
      ← isAdmissibleModulus_iff_le_rayClassField 𝔪 (W.divisionField N).val]
    exact isAdmissibleModulus_abelianConductor F (W.divisionField N)
  exact ⟨hle, fun w hw ↦ goodReduction_over_extension_of_divisionField_le W hj hN
    (rayClassField 𝔪) hle w hw⟩

/-- **Good reduction of a CM elliptic curve outside `2 * Δ_K` over a Weber ray class field**:
let `W` be an elliptic curve over a number field `F` with integral `j`-invariant (`j ∈ 𝓞 F`) and a
non-integer `F`-endomorphism `f`, and let `K` be any number field with `[K : ℚ] > 1` (for example,
any imaginary quadratic CM field). Setting `N = 2 * |Δ_K|`, `𝔪 = divisionFieldConductor W N _`, and
`L = rayClassField 𝔪`, the base change `W.baseChange L` has good reduction at every finite place
`w` of `L` not dividing `2 * NumberField.discr K`. -/
theorem cmEllipticCurve_goodReduction_outside_two_mul_discr (W : WeierstrassCurve F) [W.IsElliptic]
    (hj : IsLocalization.IsInteger (𝓞 F) W.j)
    {f : Hom W.toAffine W.toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom W.toAffine W.toAffine))
    (K : Type*) [Field K] [NumberField K] (hdeg : 1 < Module.finrank ℚ K) :
    let 𝔪 := divisionFieldConductor W (2 * (NumberField.discr K).natAbs)
      (by have h := NumberField.abs_discr_gt_two hdeg; rw [← Int.natCast_natAbs] at h; omega)
    ∀ w : HeightOneSpectrum (𝓞 (rayClassField 𝔪)),
      ((2 * NumberField.discr K : ℤ) : 𝓞 (rayClassField 𝔪)) ∉ w.asIdeal →
        ((W.baseChange (rayClassField 𝔪)).minimal (Localization.AtPrime w.asIdeal)).HasGoodReduction
            (Localization.AtPrime w.asIdeal) ∧
          ¬ w.asIdeal ∣ (W.baseChange (rayClassField 𝔪)).algorithmicConductor
            (𝓞 (rayClassField 𝔪)) := by
  let N : ℕ := 2 * (NumberField.discr K).natAbs
  have hgt_nat : (2 : ℤ) < ((NumberField.discr K).natAbs : ℤ) := by
    rw [Int.natCast_natAbs]; exact NumberField.abs_discr_gt_two hdeg
  have hN : 3 ≤ N := by omega
  have hN0 : N ≠ 0 := by omega
  intro 𝔪 w hw
  have hwN : ((N : ℕ) : 𝓞 (rayClassField (divisionFieldConductor W N hN0))) ∉ w.asIdeal := by
    intro hmem
    apply hw
    rcases Int.natAbs_eq (NumberField.discr K) with hpos | hneg
    · have hEq : (2 * NumberField.discr K : ℤ) = (N : ℤ) := by dsimp only [N]; omega
      rwa [hEq, Int.cast_natCast]
    · have hEq : (2 * NumberField.discr K : ℤ) = -(N : ℤ) := by dsimp only [N]; omega
      rw [hEq, Int.cast_neg, Int.cast_natCast]
      exact w.asIdeal.neg_mem hmem
  exact (cmEllipticCurve_goodReduction_over_rayClassField_outside_level W hj hf hN).2 w hwN

/-- **Everywhere good reduction of a CM elliptic curve over a Weber ray class field**: let `W` be
an elliptic curve over a number field `F` with integral `j`-invariant (`j ∈ 𝓞 F`) and a non-integer
`F`-endomorphism `f`. Setting `𝔪 = divisionFieldConductor W 12 _` and `L = rayClassField 𝔪`, the
curve `W.baseChange L` has good reduction at every finite place of `L`, and its algorithmic
conductor is `⊤`. -/
theorem cmEllipticCurve_goodReduction_everywhere_over_rayClassField (W : WeierstrassCurve F)
    [W.IsElliptic] (hj : IsLocalization.IsInteger (𝓞 F) W.j)
    {f : Hom W.toAffine W.toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom W.toAffine W.toAffine)) :
    let 𝔪 := divisionFieldConductor W 12 (by decide)
    (∀ w : HeightOneSpectrum (𝓞 (rayClassField 𝔪)),
        ((W.baseChange (rayClassField 𝔪)).minimal (Localization.AtPrime w.asIdeal)).HasGoodReduction
          (Localization.AtPrime w.asIdeal)) ∧
      (W.baseChange (rayClassField 𝔪)).algorithmicConductor (𝓞 (rayClassField 𝔪)) = ⊤ := by
  classical
  let 𝔪 := divisionFieldConductor W 12 (by decide)
  have h12 : W.divisionField 12 ≤ rayClassField 𝔪 :=
    (cmEllipticCurve_goodReduction_over_rayClassField_outside_level W hj hf (N := 12)
      (by decide)).1
  have hdiv_le (d : ℕ) (hd : d ∣ 12) : W.divisionField d ≤ W.divisionField 12 := by
    rw [W.divisionField_le_iff]
    intro P hP
    obtain ⟨c, hc⟩ := hd
    have hP12 : P ∈ AddSubgroup.torsionBy (W⁄(SeparableClosure F)).toAffine.Point (12 : ℕ) := by
      rw [AddSubgroup.torsionBy.nsmul_iff, hc, mul_comm, mul_nsmul',
        AddSubgroup.torsionBy.nsmul_iff.mp hP, nsmul_zero]
    exact ⟨W.xCoord_mem_divisionField hP12, W.yCoord_mem_divisionField hP12⟩
  have h3 : W.divisionField 3 ≤ rayClassField 𝔪 := (hdiv_le 3 (by decide)).trans h12
  have h4 : W.divisionField 4 ≤ rayClassField 𝔪 := (hdiv_le 4 (by decide)).trans h12
  have hall : ∀ w : HeightOneSpectrum (𝓞 (rayClassField 𝔪)),
      ((W.baseChange (rayClassField 𝔪)).minimal (Localization.AtPrime w.asIdeal)).HasGoodReduction
        (Localization.AtPrime w.asIdeal) := by
    intro w
    by_cases h3w : ((3 : ℕ) : 𝓞 (rayClassField 𝔪)) ∈ w.asIdeal
    · have h4w : ((4 : ℕ) : 𝓞 (rayClassField 𝔪)) ∉ w.asIdeal := by
        intro h4mem
        have h1 : (1 : 𝓞 (rayClassField 𝔪)) ∈ w.asIdeal := by
          rw [show (1 : 𝓞 (rayClassField 𝔪)) = (4 : ℕ) - (3 : ℕ) by norm_num]
          exact w.asIdeal.sub_mem h4mem h3w
        exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      exact (goodReduction_over_extension_of_divisionField_le W hj (N := 4) (by decide)
        (rayClassField 𝔪) h4 w h4w).1
    · exact (goodReduction_over_extension_of_divisionField_le W hj (N := 3) (by decide)
        (rayClassField 𝔪) h3 w h3w).1
  exact ⟨hall, ((W.baseChange (rayClassField 𝔪)).algorithmicConductor_eq_top_iff).2 hall⟩

end RayClassFieldGoodReduction

/-! ### Concrete ground cases and sharpness counterexamples -/

section ConcreteGroundAndObstructions

/-- The integral Gaussian CM elliptic curve `y² = x³ + x` over `ℤ`. -/
def gaussianEllipticCurveInt : WeierstrassCurve ℤ := ⟨0, 0, 0, 1, 0⟩

/-- The Gaussian CM elliptic curve `y² = x³ + x` over `ℚ` (`j = 1728`, `Δ = -64`). -/
def gaussianEllipticCurve : WeierstrassCurve ℚ := gaussianEllipticCurveInt.baseChange ℚ

private theorem gaussianEllipticCurveInt_Δ : gaussianEllipticCurveInt.Δ = -64 := by decide

private theorem gaussianEllipticCurveInt_c₄ : gaussianEllipticCurveInt.c₄ = -48 := by decide

instance instIsEllipticGaussianEllipticCurve : gaussianEllipticCurve.IsElliptic := by
  rw [isElliptic_iff, gaussianEllipticCurve, WeierstrassCurve.baseChange, map_Δ,
    gaussianEllipticCurveInt_Δ]; norm_num

/-- **Ground case (`y² = x³ + x`)**: the Gaussian CM elliptic curve over `ℚ` has `j = 1728`,
geometric complex multiplication, and good reduction at every odd prime of `ℤ` (i.e., outside
`2 * Δ_{ℚ(i)} = -8`). -/
theorem gaussianEllipticCurve_goodReduction_odd_prime :
    gaussianEllipticCurve.j = 1728 ∧
      gaussianEllipticCurve.HasGeometricCM ∧
      ∀ v : HeightOneSpectrum ℤ, (2 : ℤ) ∉ v.asIdeal →
        (gaussianEllipticCurve.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
            (Localization.AtPrime v.asIdeal) ∧
          ¬ v.asIdeal ∣ gaussianEllipticCurve.algorithmicConductor ℤ := by
  have hj : gaussianEllipticCurve.j = 1728 := by
    rw [j_eq, gaussianEllipticCurve, WeierstrassCurve.baseChange, map_c₄, map_Δ,
      gaussianEllipticCurveInt_c₄, gaussianEllipticCurveInt_Δ]; norm_num
  have hcm : gaussianEllipticCurve.HasGeometricCM := by
    have : gaussianEllipticCurve.toAffine.IsShortNF := ⟨rfl, rfl, rfl⟩
    exact WeierstrassCurve.hasGeometricCM_of_a₆_eq_zero (W := gaussianEllipticCurve.toAffine) rfl
  refine ⟨hj, hcm, fun v hv ↦ ?_⟩
  have hΔ : gaussianEllipticCurveInt.Δ ∉ v.asIdeal := by
    rw [gaussianEllipticCurveInt_Δ]
    exact fun hmem ↦ hv (v.isPrime.mem_of_pow_mem 6 (by simpa using v.asIdeal.neg_mem hmem))
  have hgood := hasGoodReduction_minimal_baseChange_of_Δ_notMem (F := ℚ)
    gaussianEllipticCurveInt (v := v) hΔ
  exact ⟨hgood, (gaussianEllipticCurve.dvd_algorithmicConductor_iff v).not.mpr (not_not.mpr hgood)⟩

/-- The integral Eisenstein CM elliptic curve `y² = x³ + 1` over `ℤ`. -/
def eisensteinEllipticCurveInt : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, 1⟩

/-- The Eisenstein CM elliptic curve `y² = x³ + 1` over `ℚ` (`j = 0`, `Δ = -432`). -/
def eisensteinEllipticCurve : WeierstrassCurve ℚ := eisensteinEllipticCurveInt.baseChange ℚ

private theorem eisensteinEllipticCurveInt_Δ : eisensteinEllipticCurveInt.Δ = -432 := by decide

private theorem eisensteinEllipticCurveInt_c₄ : eisensteinEllipticCurveInt.c₄ = 0 := by decide

instance instIsEllipticEisensteinEllipticCurve : eisensteinEllipticCurve.IsElliptic := by
  rw [isElliptic_iff, eisensteinEllipticCurve, WeierstrassCurve.baseChange, map_Δ,
    eisensteinEllipticCurveInt_Δ]; norm_num

/-- **Ground case (`y² = x³ + 1`)**: the Eisenstein CM elliptic curve over `ℚ` has `j = 0` and good
reduction at every prime of `ℤ` not dividing `6 = 2 * |Δ_{ℚ(√-3)}|`. -/
theorem eisensteinEllipticCurve_goodReduction_outside_six :
    eisensteinEllipticCurve.j = 0 ∧
      ∀ v : HeightOneSpectrum ℤ, (6 : ℤ) ∉ v.asIdeal →
        (eisensteinEllipticCurve.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
            (Localization.AtPrime v.asIdeal) ∧
          ¬ v.asIdeal ∣ eisensteinEllipticCurve.algorithmicConductor ℤ := by
  have hj : eisensteinEllipticCurve.j = 0 := by
    rw [j_eq, eisensteinEllipticCurve, WeierstrassCurve.baseChange, map_c₄,
      eisensteinEllipticCurveInt_c₄]; norm_num
  refine ⟨hj, fun v hv ↦ ?_⟩
  have hΔ : eisensteinEllipticCurveInt.Δ ∉ v.asIdeal := by
    rw [eisensteinEllipticCurveInt_Δ]
    intro hmem
    have h432 : (2 : ℤ) ^ 4 * (3 : ℤ) ^ 3 ∈ v.asIdeal := by simpa using v.asIdeal.neg_mem hmem
    rcases v.isPrime.mem_or_mem h432 with h2 | h3
    · exact hv (by simpa using v.asIdeal.mul_mem_right 3 (v.isPrime.mem_of_pow_mem 4 h2))
    · exact hv (by simpa using v.asIdeal.mul_mem_left 2 (v.isPrime.mem_of_pow_mem 3 h3))
  have hgood := hasGoodReduction_minimal_baseChange_of_Δ_notMem (F := ℚ)
    eisensteinEllipticCurveInt (v := v) hΔ
  exact ⟨hgood,
    (eisensteinEllipticCurve.dvd_algorithmicConductor_iff v).not.mpr (not_not.mpr hgood)⟩

private def primeIdealOfPrime {p : ℕ} (hp : p.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))
  ne_bot := by simp [hp.ne_zero]

private def primeIdealTwo : HeightOneSpectrum ℤ := primeIdealOfPrime Nat.prime_two

private def primeIdealThree : HeightOneSpectrum ℤ := primeIdealOfPrime Nat.prime_three

private theorem irreducible_algebraMap_loc (v : HeightOneSpectrum ℤ) {p : ℕ} (hp : p.Prime)
    (hv : v.asIdeal = Ideal.span {(p : ℤ)}) :
    Irreducible (algebraMap ℤ (Localization.AtPrime v.asIdeal) (p : ℤ)) := by
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime v.asIdeal) =
      Ideal.span {algebraMap ℤ (Localization.AtPrime v.asIdeal) (p : ℤ)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    conv_lhs => arg 2; rw [hv]
    rw [Ideal.map_span, Set.image_singleton]
  have hne0 : algebraMap ℤ (Localization.AtPrime v.asIdeal) (p : ℤ) ≠ 0 := fun h0 ↦ by
    have h := congrArg (algebraMap (Localization.AtPrime v.asIdeal) ℚ) h0
    have hp0 : p = 0 := by
      simpa [← IsScalarTower.algebraMap_apply ℤ (Localization.AtPrime v.asIdeal) ℚ] using h
    exact hp.ne_zero hp0
  exact IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hne0 hmax

private theorem badReduction_at_prime_of_Δ_eq (W_int : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum ℤ) {p k : ℕ} (hp : p.Prime)
    (hv : v.asIdeal = Ideal.span {(p : ℤ)}) (u : ℤ) (hu : u ∉ v.asIdeal)
    (hk1 : 1 ≤ k) (hk12 : k < 12) (hΔ : W_int.Δ = u * (p : ℤ) ^ k) :
    IsMinimal (Localization.AtPrime v.asIdeal) (W_int.baseChange ℚ) ∧
      ¬ ((W_int.baseChange ℚ).minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
          (Localization.AtPrime v.asIdeal) := by
  let R := Localization.AtPrime v.asIdeal
  let W_R := W_int.map (algebraMap ℤ R)
  have hbase : W_R.baseChange ℚ = W_int.baseChange ℚ :=
    W_int.map_baseChange (IsScalarTower.toAlgHom ℤ R ℚ)
  have hϖ : Irreducible (algebraMap ℤ R (p : ℤ)) := irreducible_algebraMap_loc v hp hv
  have hnot12 : ¬ (algebraMap ℤ R (p : ℤ)) ^ 12 ∣ W_R.Δ := by
    rintro ⟨q, hq⟩
    have hv_int := v.integers_valuation_of_isLocalizationAtPrime R (K := ℚ)
    have hq_val : v.valuation ℚ (algebraMap R ℚ W_R.Δ) ≤
        v.valuation ℚ (algebraMap R ℚ ((algebraMap ℤ R (p : ℤ)) ^ 12)) := by
      rw [hq, map_mul, map_mul]
      exact mul_le_of_le_one_right' (hv_int.map_le_one q)
    have hΔQ : algebraMap R ℚ W_R.Δ = (u : ℚ) * (p : ℚ) ^ k := by
      rw [show algebraMap R ℚ W_R.Δ = (W_R.baseChange ℚ).Δ from (map_Δ W_R _).symm, hbase,
        WeierstrassCurve.baseChange, map_Δ, hΔ]
      push_cast; rfl
    have hpQ : algebraMap R ℚ ((algebraMap ℤ R (p : ℤ)) ^ 12) = (p : ℚ) ^ 12 := by simp
    have hvu : v.valuation ℚ (u : ℚ) = 1 := by
      simpa using (v.valuation_of_algebraMap (K := ℚ) u).trans (v.intValuation_eq_one_iff.mpr hu)
    have hvp : v.valuation ℚ (p : ℚ) = WithZero.exp (-1) := by
      have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
      have hint : v.intValuation (p : ℤ) = WithZero.exp (-1) := by
        rw [HeightOneSpectrum.intValuation_apply, v.intValuationDef_if_neg hp0]
        have hcount : (Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {(p : ℤ)})).factors = 1 := by
          rw [← hv]
          exact Associates.count_self (Associates.irreducible_mk.mpr v.irreducible)
        simp [hcount]
      simpa using (v.valuation_of_algebraMap (K := ℚ) (p : ℤ)).trans hint
    rw [hΔQ, hpQ, map_mul, map_pow, map_pow, hvu, one_mul, hvp, ← WithZero.exp_nsmul,
      ← WithZero.exp_nsmul, WithZero.exp_le_exp] at hq_val
    simp only [nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff] at hq_val
    omega
  have hmin : IsMinimal R (W_int.baseChange ℚ) := by
    rw [← hbase]
    exact isMinimal_baseChange_of_not_pow_twelve_dvd_Δ R W_R hϖ hnot12
  refine ⟨hmin, fun hgood ↦ ?_⟩
  have hunit : IsUnit ((W_int.baseChange ℚ).integralModel R).Δ := by
    rw [← hasGoodReduction_iff_isUnit_integralModel_Δ]
    obtain ⟨D, hD⟩ := (W_int.baseChange ℚ).exists_smul_eq_minimal R
    exact ⟨by rw [← valuation_Δ_eq_of_isMinimal_smul R D hD]; exact hgood.goodReduction⟩
  have hΔ_eq : ((W_int.baseChange ℚ).integralModel R).Δ = W_R.Δ := by
    apply IsFractionRing.injective R ℚ
    rw [integralModel_Δ_eq, ← hbase, WeierstrassCurve.baseChange, map_Δ]
  rw [hΔ_eq] at hunit
  have hmem : W_R.Δ ∈ IsLocalRing.maximalIdeal R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, map_Δ]
    refine Ideal.mem_map_of_mem _ ?_
    rw [hv, hΔ]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    exact Ideal.mem_span_singleton.mpr ⟨u * (p : ℤ) ^ m, by rw [pow_succ]; ring⟩
  exact IsLocalRing.notMem_maximalIdeal.mpr hunit hmem

/-- **Sharpness counterexample (omitting `v ∤ 2 * Δ_K` / `v ∤ 𝔣_ψ`)**: at the prime `(2)` of `ℤ`,
the Gaussian CM curve `y² = x³ + x` is minimal over `ℤ_{(2)}` and has bad reduction (its
algorithmic conductor is divisible by `(2)`), showing primes dividing `2 * Δ_K` cannot be omitted.
-/
theorem gaussianEllipticCurve_badReduction_at_two :
    ∃ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(2 : ℤ)} ∧
      IsMinimal (Localization.AtPrime v.asIdeal) gaussianEllipticCurve ∧
      ¬ (gaussianEllipticCurve.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
          (Localization.AtPrime v.asIdeal) ∧
      v.asIdeal ∣ gaussianEllipticCurve.algorithmicConductor ℤ := by
  refine ⟨primeIdealTwo, rfl, ?_⟩
  have hu : (-1 : ℤ) ∉ primeIdealTwo.asIdeal := fun h ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h; omega
  obtain ⟨hmin, hbad⟩ := badReduction_at_prime_of_Δ_eq gaussianEllipticCurveInt primeIdealTwo
    (k := 6) Nat.prime_two rfl (-1) hu (by decide) (by decide)
    (by rw [gaussianEllipticCurveInt_Δ]; norm_num)
  exact ⟨hmin, hbad, (gaussianEllipticCurve.dvd_algorithmicConductor_iff primeIdealTwo).2 hbad⟩

/-- The integral multiplicative-reduction curve `y² + xy = x³ + 2` over `ℤ` (`Δ = -1730`,
`c₄ = 1`). -/
def multiplicativeCurveInt : WeierstrassCurve ℤ := ⟨1, 0, 0, 0, 2⟩

/-- The curve `y² + xy = x³ + 2` over `ℚ`, having multiplicative reduction at `2`. -/
def multiplicativeCurve : WeierstrassCurve ℚ := multiplicativeCurveInt.baseChange ℚ

private theorem multiplicativeCurveInt_Δ : multiplicativeCurveInt.Δ = -1730 := by decide

private theorem multiplicativeCurveInt_c₄ : multiplicativeCurveInt.c₄ = 1 := by decide

instance instIsEllipticMultiplicativeCurve : multiplicativeCurve.IsElliptic := by
  rw [isElliptic_iff, multiplicativeCurve, WeierstrassCurve.baseChange, map_Δ,
    multiplicativeCurveInt_Δ]; norm_num

/-- **Sharpness counterexample (omitting potential good reduction / integral `j`-invariant)**: the
curve `y² + xy = x³ + 2` over `ℚ` has multiplicative reduction at `(2)`, so its `j`-invariant is
not `2`-integral and it does not have potential good reduction at `(2)`. -/
theorem multiplicativeCurve_not_potentialGoodReduction_at_two :
    ∃ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(2 : ℤ)} ∧
      multiplicativeCurve.HasMultiplicativeReduction (Localization.AtPrime v.asIdeal) ∧
      ¬ IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) multiplicativeCurve.j ∧
      ¬ multiplicativeCurve.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal) := by
  refine ⟨primeIdealTwo, rfl, ?_⟩
  let R := Localization.AtPrime primeIdealTwo.asIdeal
  let W_R := multiplicativeCurveInt.map (algebraMap ℤ R)
  have hbase : W_R.baseChange ℚ = multiplicativeCurve :=
    multiplicativeCurveInt.map_baseChange (IsScalarTower.toAlgHom ℤ R ℚ)
  have hc4_unit : IsUnit W_R.c₄ := by
    rw [map_c₄, multiplicativeCurveInt_c₄, map_one]
    exact isUnit_one
  have hΔ_not_unit : ¬ IsUnit W_R.Δ := fun hunit ↦ by
    have hmem : W_R.Δ ∈ IsLocalRing.maximalIdeal R := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, map_Δ]
      refine Ideal.mem_map_of_mem _ ?_
      rw [multiplicativeCurveInt_Δ]
      exact Ideal.mem_span_singleton.mpr ⟨-865, by norm_num⟩
    exact IsLocalRing.notMem_maximalIdeal.mpr hunit hmem
  have : IsMinimal R multiplicativeCurve := by
    rw [← hbase]
    exact isMinimal_baseChange_of_isUnit_Δ_or_isUnit_c₄ R W_R (Or.inr hc4_unit)
  have hmult : multiplicativeCurve.HasMultiplicativeReduction R := by
    rw [hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄]
    have hΔ_eq : (multiplicativeCurve.integralModel R).Δ = W_R.Δ :=
      IsFractionRing.injective R ℚ (by rw [integralModel_Δ_eq, ← hbase,
        WeierstrassCurve.baseChange, map_Δ])
    have hc4_eq : (multiplicativeCurve.integralModel R).c₄ = W_R.c₄ :=
      IsFractionRing.injective R ℚ (by rw [integralModel_c₄_eq, ← hbase,
        WeierstrassCurve.baseChange, map_c₄])
    rw [hΔ_eq, hc4_eq]
    exact ⟨hΔ_not_unit, hc4_unit⟩
  exact ⟨hmult, hmult.not_isInteger_j R, hmult.not_hasPotentialGoodReduction R⟩

/-- The integral quadratic twist `y² = x³ - 9x` over `ℤ` (`j = 1728`, `Δ = 46656 = 2⁶ · 3⁶`,
`c₄ = 432`). -/
def quadraticTwistThreeInt : WeierstrassCurve ℤ := ⟨0, 0, 0, -9, 0⟩

/-- The quadratic twist `y² = x³ - 9x` over `ℚ`: a CM curve (`j = 1728`) with full `ℚ`-rational
`2`-torsion yet bad additive reduction at `3`. -/
def quadraticTwistThree : WeierstrassCurve ℚ := quadraticTwistThreeInt.baseChange ℚ

private theorem quadraticTwistThreeInt_Δ : quadraticTwistThreeInt.Δ = 46656 := by decide

private theorem quadraticTwistThreeInt_c₄ : quadraticTwistThreeInt.c₄ = 432 := by decide

instance instIsEllipticQuadraticTwistThree : quadraticTwistThree.IsElliptic := by
  rw [isElliptic_iff, quadraticTwistThree, WeierstrassCurve.baseChange, map_Δ,
    quadraticTwistThreeInt_Δ]; norm_num

/-- **Sharpness counterexample (omitting `N ≥ 3` in the Serre-Tate torsion criterion)**: the CM
elliptic curve `y² = x³ - 9x` over `ℚ` has `j = 1728`, geometric complex multiplication, and all
`4 = 2²` of its `2`-torsion points rational over `ℚ`, yet at `(3)` (`3 ∤ 2`) it has potential good
reduction, is minimal over `ℤ_{(3)}`, and has bad reduction. -/
theorem quadraticTwist_three_twoTorsion_badReduction_at_three :
    quadraticTwistThree.j = 1728 ∧
      quadraticTwistThree.HasGeometricCM ∧
      Nat.card (AddSubgroup.torsionBy quadraticTwistThree.toAffine.Point 2) = 4 ∧
      ∃ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(3 : ℤ)} ∧
        (2 : ℤ) ∉ v.asIdeal ∧
        quadraticTwistThree.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal) ∧
        IsMinimal (Localization.AtPrime v.asIdeal) quadraticTwistThree ∧
        ¬ (quadraticTwistThree.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
            (Localization.AtPrime v.asIdeal) := by
  have hj : quadraticTwistThree.j = 1728 := by
    rw [j_eq, quadraticTwistThree, WeierstrassCurve.baseChange, map_c₄, map_Δ,
      quadraticTwistThreeInt_c₄, quadraticTwistThreeInt_Δ]; norm_num
  have hcm : quadraticTwistThree.HasGeometricCM := by
    have : quadraticTwistThree.toAffine.IsShortNF := ⟨rfl, rfl, rfl⟩
    exact WeierstrassCurve.hasGeometricCM_of_a₆_eq_zero (W := quadraticTwistThree.toAffine) rfl
  have hcard2 : Nat.card (AddSubgroup.torsionBy quadraticTwistThree.toAffine.Point 2) = 4 := by
    classical
    have hns (x : ℚ) (hx : x ^ 3 - 9 * x = 0) : quadraticTwistThree.toAffine.Nonsingular x 0 :=
      quadraticTwistThree.toAffine.equation_iff_nonsingular.mp <| by
        rw [Affine.equation_iff]
        simp only [quadraticTwistThree, quadraticTwistThreeInt, WeierstrassCurve.baseChange,
          map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_neg, map_ofNat]
        linarith
    have hns0 := hns 0 (by norm_num)
    have hns3 := hns 3 (by norm_num)
    have hnsm3 := hns (-3) (by norm_num)
    have h2kill (x : ℚ) (hnsx : quadraticTwistThree.toAffine.Nonsingular x 0) :
        2 • (Affine.Point.some _ _ hnsx : quadraticTwistThree.toAffine.Point) = 0 := by
      rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some]
      congr 1
      simp [quadraticTwistThree, quadraticTwistThreeInt, WeierstrassCurve.baseChange,
        WeierstrassCurve.Affine.negY]
    let f : Fin 4 → AddSubgroup.torsionBy quadraticTwistThree.toAffine.Point 2 := fun i ↦
      match i with
      | 0 => ⟨0, AddSubgroup.torsionBy.nsmul_iff.2 (nsmul_zero 2)⟩
      | 1 => ⟨Affine.Point.some _ _ hns0, AddSubgroup.torsionBy.nsmul_iff.2 (h2kill 0 hns0)⟩
      | 2 => ⟨Affine.Point.some _ _ hns3, AddSubgroup.torsionBy.nsmul_iff.2 (h2kill 3 hns3)⟩
      | 3 => ⟨Affine.Point.some _ _ hnsm3, AddSubgroup.torsionBy.nsmul_iff.2 (h2kill (-3) hnsm3)⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have hval := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | (simp [f] at hval; done) | (simp [f] at hval; norm_num at hval)
    have : Finite (AddSubgroup.torsionBy quadraticTwistThree.toAffine.Point 2) :=
      quadraticTwistThree.finite_torsionBy (n := (2 : ℤ)) (by norm_num)
    have hfin_ge : 4 ≤ Nat.card (AddSubgroup.torsionBy quadraticTwistThree.toAffine.Point 2) := by
      simpa using Nat.card_le_card_of_injective f hf_inj
    have hcard_sep :
        Nat.card (AddSubgroup.torsionBy
          (quadraticTwistThree⁄(SeparableClosure ℚ)).toAffine.Point (2 : ℕ)) = 4 := by
      have hc := (quadraticTwistThree⁄(SeparableClosure ℚ)).natCard_torsionBy
        (n := ((2 : ℕ) : ℤ)) (by norm_num)
      rw [show (((2 : ℕ) : ℤ).natAbs ^ 2 : ℕ) = 4 by decide] at hc
      refine Eq.trans ?_ hc
      exact congrArg (fun d : DecidableEq (SeparableClosure ℚ) ↦
        Nat.card (@AddSubgroup.torsionBy _
          (@WeierstrassCurve.Affine.Point.instAddCommGroup _ _ _ d) ((2 : ℕ) : ℤ)))
        (Subsingleton.elim _ _)
    let emb : AddSubgroup.torsionBy quadraticTwistThree.toAffine.Point (2 : ℕ) →
        AddSubgroup.torsionBy (quadraticTwistThree⁄(SeparableClosure ℚ)).toAffine.Point (2 : ℕ) :=
      fun Q ↦ ⟨pointBaseChangeHom (L := SeparableClosure ℚ) quadraticTwistThree Q.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp Q.2, map_zero]⟩
    have hemb_inj : Function.Injective emb := fun Q₁ Q₂ hQ ↦ Subtype.ext <|
      pointBaseChangeHom_injective (L := SeparableClosure ℚ) quadraticTwistThree
        (congrArg Subtype.val hQ)
    have : Finite (AddSubgroup.torsionBy
        (quadraticTwistThree⁄(SeparableClosure ℚ)).toAffine.Point (2 : ℕ)) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_sep]; decide)
    have hfin_le : Nat.card (AddSubgroup.torsionBy quadraticTwistThree.toAffine.Point 2) ≤ 4 :=
      (Nat.card_le_card_of_injective emb hemb_inj).trans_eq hcard_sep
    omega
  have hu : (64 : ℤ) ∉ primeIdealThree.asIdeal := fun h ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h; omega
  obtain ⟨hmin, hbad⟩ := badReduction_at_prime_of_Δ_eq quadraticTwistThreeInt primeIdealThree
    (k := 6) Nat.prime_three rfl 64 hu (by decide) (by decide)
    (by rw [quadraticTwistThreeInt_Δ]; norm_num)
  refine ⟨hj, hcm, hcard2, primeIdealThree, rfl, ?_, ?_, hmin, hbad⟩
  · intro h2mem; obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2mem; omega
  · refine hasPotentialGoodReduction_of_isInteger_j
      (Localization.AtPrime primeIdealThree.asIdeal) ?_
    exact ⟨algebraMap ℤ _ 1728, by rw [hj, ← IsScalarTower.algebraMap_apply ℤ _ ℚ]; norm_num⟩

end ConcreteGroundAndObstructions

end PaperLib
