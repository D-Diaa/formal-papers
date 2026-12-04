/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure.PicardFiberSpecialize
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure.TateTensorCharpoly

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularFiberIntegrality
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularInfinityChart
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularProperModel
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental

/-!
# Picard-Side Good-Reduction Hecke Bridge (`T₁₂`) on `Pic⁰(Y₁(L)_{k_Q})`

For level `L ≥ 5`, good prime `ℓ ∤ L`, and a maximal ideal `Q ∣ (ℓ)` of `𝓞 (AlgebraicClosure ℚ)`
with residue field `k_Q = ResidueFieldAt Q`, this module bridges the mod-`ℓ` characteristic
polynomial congruence `charPolyHecke_tateLinComb_mod_ell` and Kummer–Vandermonde fiber splitting
`exists_kummer_vandermonde_fiber` to the Picard-side Eichler–Shimura identity for the transposed
Hecke correspondence `span(ι₁Ω, ι₂Ω)` directly on `Pic⁰(Y₁(L)_{k_Q})` strictly under standard Lean
axioms:

1. **Local-ring characteristic-polynomial lifting** (`redPicZero_heckeSpan₁₂_polyLift`): at a good
   affine place `v` of `Y₁(L)_{ℚ̄}`, if the characteristic polynomial coefficients lift to
   `LocalRingAt Q` with mod-`Q` reduction `(X - r₁)(X^ℓ - r₂)`, then the evaluations across the
   unramified fiber `fib(v)` lift to `LocalRingAt Q` with the same mod-`Q` factorization.
2. **Point-divisor Eichler–Shimura specialization** (`redPicZero_heckeSpan₁₂_ofPoint`): applying
   `unconditional_pair_counting_mod_ell` to the three linear combinations `(a, b, a + b)` and
   `redPlace_tate_identifications` identifies `redDivisor Q (spanDivEnd ι₁Ω ι₂Ω [v])` with
   `y1EsDivEnd Q u_ℓ⁻¹ [redPlace Q v]`.
3. **Picard-side `T₁₂` congruence** (`redPicZero_heckeSpan₁₂`): applying the good-reduction moving
   lemma `exists_divisor_avoiding_redPlace` yields
   `redPicZero Q (spanPicZeroEnd ι₁Ω ι₂Ω x) = Ver (redPicZero Q x) + Frob (⟨ℓ⁻¹⟩ (redPicZero Q x))`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of the
  Mathematical Society of Japan **11**, Princeton University Press (1971), Ch. 7.
* J.-I. Igusa, *Kroneckerian model of fields of elliptic modular functions*, Amer. J. Math. **81**
  (1959), 561–577.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Ch. 12–13.
-/

public noncomputable section

open AlgebraicGeometry IsLocalRing
open PaperLib.GaloisRepresentation.ModularNewform
open AlgebraicPicardDescent CastelnuovoCorrespondence ConstantExtensionPlaces
  CorrSpanFunctoriality ModularCurveCover ModularCurveDescent ModularCurveReduction
  ModularDivisorReduction ModularFiberIntegrality ModularInfinityChart ModularInfinitySmooth
  ModularPicardReduction ModularProperModel RationalBaseModel RationalHeckeBase
  RationalHeckeModel RationalModularModel SpanDivisorAction
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
open scoped NumberField Polynomial TensorProduct
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction

namespace PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure

section PureLocalRingAndFiber

private theorem ringHom_zsmul_add {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (c₁ c₂ : ℤ) (x y : A) : f (c₁ • x + c₂ • y) = c₁ • f x + c₂ • f y := by
  rw [map_add, map_zsmul, map_zsmul]

private theorem y1CoordRingMap_injective_of_field_local (K₁ K₂ : Type) [Field K₁] [Field K₂]
    [Algebra K₁ K₂] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK₁ : IsUnit (L : K₁)) :
    Function.Injective (y1CoordRingMap (algebraMap K₁ K₂) L h4) := by
  let eBC := y1CoordRingBaseChangeEquiv K₁ K₂ L h4 hLK₁
  have hcomp : (y1CoordRingMap (algebraMap K₁ K₂) L h4 : Y1CoordRing K₁ L → Y1CoordRing K₂ L) =
      fun x ↦ eBC ((1 : K₂) ⊗ₜ[K₁] x) := funext fun x ↦ by
    rw [y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.one_mul]
  rw [hcomp]
  exact eBC.injective.comp
    (Algebra.TensorProduct.includeRight_injective (algebraMap K₁ K₂).injective)

private theorem exists_localRingAt_rootLift_of_coeffLift {α : Type*} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] [Q.IsMaximal]
    (s : Finset α) (ev : ∀ a ∈ s, AlgebraicClosure ℚ) (cΩ : ℕ → AlgebraicClosure ℚ)
    (r₁ r₂ : ResidueFieldAt Q)
    (hprod : (∑ k ∈ Finset.range (ℓ + 2), Polynomial.C (cΩ k) * Polynomial.X ^ k) =
      ∏ a ∈ s.attach, (Polynomial.X - Polynomial.C (ev a.1 a.2)))
    (hcoeff : ∀ k ∈ Finset.range (ℓ + 2), ∃ cW : LocalRingAt Q,
      localRingAtToAlgClosure Q cW = cΩ k ∧
      localRingAtToResidueFieldAt Q cW =
        ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X ^ ℓ - Polynomial.C r₂)).coeff k) :
    ∃ wR : ∀ a ∈ s, LocalRingAt Q,
      (∀ (a : α) (ha : a ∈ s), localRingAtToAlgClosure Q (wR a ha) = ev a ha) ∧
      ∏ a ∈ s.attach,
          (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (wR a.1 a.2))) =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X ^ ℓ - Polynomial.C r₂) := by
  classical
  let χW : (LocalRingAt Q)[X] := ∑ k ∈ Finset.range (ℓ + 2),
    Polynomial.C (if hk : k ∈ Finset.range (ℓ + 2) then (hcoeff k hk).choose else 0) *
      Polynomial.X ^ k
  have hχW_mapΩ : χW.map (localRingAtToAlgClosure Q) =
      ∏ a ∈ s.attach, (Polynomial.X - Polynomial.C (ev a.1 a.2)) := by
    rw [← hprod]
    simp only [χW, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [hk, ↓reduceDIte, (hcoeff k hk).choose_spec.1]
  have hχW_monic : χW.Monic := Polynomial.monic_of_injective (injective_localRingAtToAlgClosure Q)
    (hχW_mapΩ ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
  have hχW_mapkQ : χW.map (localRingAtToResidueFieldAt Q) =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X ^ ℓ - Polynomial.C r₂) := by
    have hdeg_ig : ((Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X ^ ℓ - Polynomial.C r₂)).natDegree = ℓ + 1 := by
      have hm1 : (Polynomial.X - Polynomial.C r₁).Monic := Polynomial.monic_X_sub_C _
      have hm2 : (Polynomial.X ^ ℓ - Polynomial.C r₂).Monic :=
        Polynomial.monic_X_pow_sub_C _ hℓ.out.ne_zero
      rw [hm1.natDegree_mul hm2, Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_X_pow_sub_C]; omega
    ext k
    simp only [χW, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
    change (Polynomial.lcoeff (ResidueFieldAt Q) k) _ = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k ∈ Finset.range (ℓ + 2)
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ absurd hk h)]
      simp only [↓reduceIte, _root_.mul_one, hk, ↓reduceDIte, (hcoeff k hk).choose_spec.2]
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
        simp [hjk], Polynomial.coeff_eq_zero_of_natDegree_lt (by
          have := Finset.mem_range.not.mp hk; omega)]
  have hroot : ∀ (a : α) (ha : a ∈ s), ∃ rW : LocalRingAt Q,
      localRingAtToAlgClosure Q rW = ev a ha := fun a ha ↦
    exists_localRingAt_of_isIntegral (ℓ := ℓ) Q hχW_monic <| by
      rw [Polynomial.IsRoot, hχW_mapΩ, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_attach s ⟨a, ha⟩) (by simp)
  refine ⟨fun a ha ↦ (hroot a ha).choose, fun a ha ↦ (hroot a ha).choose_spec, ?_⟩
  have hfacW : ∏ a ∈ s.attach, (Polynomial.X - Polynomial.C (hroot a.1 a.2).choose) = χW := by
    apply Polynomial.map_injective (localRingAtToAlgClosure Q)
      (injective_localRingAtToAlgClosure Q)
    rw [hχW_mapΩ, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, (hroot a.1 a.2).choose_spec]
  have hmap := congrArg (Polynomial.map (localRingAtToResidueFieldAt Q)) hfacW
  rw [hχW_mapkQ, Polynomial.map_prod] at hmap
  simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hmap

/-- Local-ring root lifting of a specialized monic degree-`ℓ + 1` polynomial along a fiber of a
finite function-field embedding `ι₁Ω : Y₁(L)_{ℚ̄} →ₐ[ℚ̄] E_alg`. -/
theorem redPicZero_heckeSpan₁₂_polyLift {E_alg : Type} [Field E_alg]
    [Algebra (AlgebraicClosure ℚ) E_alg] (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime] (h4 : 4 ≤ L)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (hE_alg : IsFunctionField (AlgebraicClosure ℚ) E_alg)
    (ι₁Ω : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ]
      E_alg)
    [FiniteDimensional ι₁Ω.fieldRange E_alg]
    (v : Place (AlgebraicClosure ℚ) (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (y : E_alg) (χ : (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)[X])
    (r₁ r₂ : ResidueFieldAt Q) (hdeg : χ.natDegree = ℓ + 1)
    (hfib_y :
      let Ω := AlgebraicClosure ℚ
      let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
      let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
        (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
      ∃ (hyR : ∀ R ∈ fib, y ∈ R.integers) (hχv : ∀ k, χ.coeff k ∈ v.integers),
        (∑ k ∈ Finset.range (χ.natDegree + 1),
            Polynomial.C (placeEval hFΩ v ⟨χ.coeff k, hχv k⟩) * Polynomial.X ^ k) =
          ∏ R ∈ fib.attach,
            (Polynomial.X - Polynomial.C (placeEval hE_alg R.1 ⟨y, hyR R.1 R.2⟩)))
    (hcoeff_W : ∀ (hχv : ∀ k, χ.coeff k ∈ v.integers), ∀ k ∈ Finset.range (ℓ + 2),
      ∃ cW : LocalRingAt Q,
        localRingAtToAlgClosure Q cW =
          placeEval (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4) v
            ⟨χ.coeff k, hχv k⟩ ∧
        localRingAtToResidueFieldAt Q cW =
          ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X ^ ℓ - Polynomial.C r₂)).coeff k) :
    let Ω := AlgebraicClosure ℚ
    let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
      (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
    ∃ (hyR : ∀ R ∈ fib, y ∈ R.integers) (wR : ∀ R ∈ fib, LocalRingAt Q),
      (∀ (R : Place Ω E_alg) (hR : R ∈ fib),
        localRingAtToAlgClosure Q (wR R hR) = placeEval hE_alg R ⟨y, hyR R hR⟩) ∧
      ∏ R ∈ fib.attach,
          (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (wR R.1 R.2))) =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X ^ ℓ - Polynomial.C r₂) := by
  classical
  let Ω := AlgebraicClosure ℚ
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
    (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
  obtain ⟨hyR, hχv, hprod_Ω⟩ := hfib_y
  have hdeg2 : χ.natDegree + 1 = ℓ + 2 := by omega
  obtain ⟨wR, hwR, hfac⟩ := exists_localRingAt_rootLift_of_coeffLift Q fib
    (fun R hR ↦ placeEval hE_alg R ⟨y, hyR R hR⟩)
    (fun k ↦ placeEval hFΩ v ⟨χ.coeff k, hχv k⟩) r₁ r₂
    (by rw [← hdeg2, hprod_Ω]) (hcoeff_W hχv)
  exact ⟨hyR, wR, hwR, hfac⟩

private theorem ofPoint_pair_counting_and_red {E_alg : Type} [Field E_alg]
    [Algebra (AlgebraicClosure ℚ) E_alg] (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) (hcop : Nat.Coprime ℓ L) [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hE_alg : IsFunctionField (AlgebraicClosure ℚ) E_alg)
    (ι₁Ω ι₂Ω : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ]
      E_alg)
    [FiniteDimensional ι₁Ω.fieldRange E_alg] [FiniteDimensional ι₂Ω.fieldRange E_alg]
    (v : Place (AlgebraicClosure ℚ) (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (φk : Y1CoordRing (ResidueFieldAt Q) L →ₐ[ResidueFieldAt Q] ResidueFieldAt Q)
    (hw_eq : localAffinePointToPlace L ℓ h4 hℓL (ResidueFieldAt Q) φk =
      redPlace L ℓ h4 hℓL Q v)
    (haLift :
      let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
      let FΩ := ModularCurveReduction.Y1FunctionField Ω L
      let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
        (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
      let y : E_alg := ι₂Ω ((1 : ℤ) • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
        (0 : ℤ) • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4))
      let g : Y1CoordRing kQ L := (1 : ℤ) • y1CoordA kQ L h4 + (0 : ℤ) • y1CoordB kQ L h4
      ∃ (hyR : ∀ R ∈ fib, y ∈ R.integers) (wR : ∀ R ∈ fib, LocalRingAt Q),
        (∀ (R : Place Ω E_alg) (hR : R ∈ fib),
          localRingAtToAlgClosure Q (wR R hR) = placeEval hE_alg R ⟨y, hyR R hR⟩) ∧
        ∏ R ∈ fib.attach,
            (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (wR R.1 R.2))) =
          (Polynomial.X - Polynomial.C (φk g ^ ℓ)) *
            (Polynomial.X ^ ℓ -
              Polynomial.C (φk (localDiamondCoordAut kQ L h4 (ZMod.unitOfCoprime ℓ hcop) g))))
    (hbLift :
      let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
      let FΩ := ModularCurveReduction.Y1FunctionField Ω L
      let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
        (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
      let y : E_alg := ι₂Ω ((0 : ℤ) • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
        (1 : ℤ) • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4))
      let g : Y1CoordRing kQ L := (0 : ℤ) • y1CoordA kQ L h4 + (1 : ℤ) • y1CoordB kQ L h4
      ∃ (hyR : ∀ R ∈ fib, y ∈ R.integers) (wR : ∀ R ∈ fib, LocalRingAt Q),
        (∀ (R : Place Ω E_alg) (hR : R ∈ fib),
          localRingAtToAlgClosure Q (wR R hR) = placeEval hE_alg R ⟨y, hyR R hR⟩) ∧
        ∏ R ∈ fib.attach,
            (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (wR R.1 R.2))) =
          (Polynomial.X - Polynomial.C (φk g ^ ℓ)) *
            (Polynomial.X ^ ℓ -
              Polynomial.C (φk (localDiamondCoordAut kQ L h4 (ZMod.unitOfCoprime ℓ hcop) g))))
    (habLift :
      let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
      let FΩ := ModularCurveReduction.Y1FunctionField Ω L
      let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
        (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
      let y : E_alg := ι₂Ω ((1 : ℤ) • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
        (1 : ℤ) • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4))
      let g : Y1CoordRing kQ L := (1 : ℤ) • y1CoordA kQ L h4 + (1 : ℤ) • y1CoordB kQ L h4
      ∃ (hyR : ∀ R ∈ fib, y ∈ R.integers) (wR : ∀ R ∈ fib, LocalRingAt Q),
        (∀ (R : Place Ω E_alg) (hR : R ∈ fib),
          localRingAtToAlgClosure Q (wR R hR) = placeEval hE_alg R ⟨y, hyR R hR⟩) ∧
        ∏ R ∈ fib.attach,
            (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (wR R.1 R.2))) =
          (Polynomial.X - Polynomial.C (φk g ^ ℓ)) *
            (Polynomial.X ^ ℓ -
              Polynomial.C (φk (localDiamondCoordAut kQ L h4 (ZMod.unitOfCoprime ℓ hcop) g)))) :
    let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
    let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
      (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
    let e₂Ω := AlgEquiv.ofInjectiveField ι₂Ω
    let u_ℓ : (ZMod L)ˣ := ZMod.unitOfCoprime ℓ hcop
    ∃ (R₀ : Place Ω E_alg) (_ : R₀ ∈ fib),
      redPlace L ℓ h4 hℓL Q ((placeEquivOfAlgEquiv e₂Ω).symm (R₀.restrict Ω ι₂Ω.fieldRange)) =
        y1FrobPlace L ℓ h4 Q (redPlace L ℓ h4 hℓL Q v) ∧
      ∀ (R : Place Ω E_alg), R ∈ fib → R ≠ R₀ →
        redPlace L ℓ h4 hℓL Q ((placeEquivOfAlgEquiv e₂Ω).symm (R.restrict Ω ι₂Ω.fieldRange)) =
          (y1FrobPlace L ℓ h4 Q).symm (placeEquivOfAlgEquiv
            (localDiamondFuncAut kQ L h4 u_ℓ⁻¹) (redPlace L ℓ h4 hℓL Q v)) := by
  classical
  intro Ω kQ fib e₂Ω u_ℓ
  let FΩ := ModularCurveReduction.Y1FunctionField Ω L
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  let aΩ : FΩ := algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4)
  let bΩ : FΩ := algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4)
  obtain ⟨haR, aW, haW, hpa⟩ := haLift
  obtain ⟨hbR, bW, hbW, hpb⟩ := hbLift
  obtain ⟨habR, abW, habW, hpab⟩ := habLift
  have haR' : ∀ R ∈ fib, ι₂Ω aΩ ∈ R.integers := fun R hR ↦ by
    simpa only [aΩ, one_zsmul, zero_zsmul, add_zero] using haR R hR
  have hbR' : ∀ R ∈ fib, ι₂Ω bΩ ∈ R.integers := fun R hR ↦ by
    simpa only [bΩ, one_zsmul, zero_zsmul, zero_add] using hbR R hR
  have haW' (R : Place Ω E_alg) (hR : R ∈ fib) :
      localRingAtToAlgClosure Q (aW R hR) = placeEval hE_alg R ⟨ι₂Ω aΩ, haR' R hR⟩ :=
    (haW R hR).trans (congrArg (placeEval hE_alg R) (Subtype.ext (by
      change ι₂Ω ((1 : ℤ) • aΩ + (0 : ℤ) • bΩ) = ι₂Ω aΩ
      rw [one_zsmul, zero_zsmul, add_zero])))
  have hbW' (R : Place Ω E_alg) (hR : R ∈ fib) :
      localRingAtToAlgClosure Q (bW R hR) = placeEval hE_alg R ⟨ι₂Ω bΩ, hbR' R hR⟩ :=
    (hbW R hR).trans (congrArg (placeEval hE_alg R) (Subtype.ext (by
      change ι₂Ω ((0 : ℤ) • aΩ + (1 : ℤ) • bΩ) = ι₂Ω bΩ
      rw [zero_zsmul, one_zsmul, zero_add])))
  have hab_add (R : Place Ω E_alg) (hR : R ∈ fib) : abW R hR = aW R hR + bW R hR :=
    injective_localRingAtToAlgClosure Q <|
      (habW R hR).trans <|
        (congrArg (placeEval hE_alg R) (Subtype.ext (by
          change ι₂Ω ((1 : ℤ) • aΩ + (1 : ℤ) • bΩ) = ι₂Ω aΩ + ι₂Ω bΩ
          rw [one_zsmul, one_zsmul]; exact RingHom.map_add ι₂Ω.toRingHom aΩ bΩ))).trans <|
          (map_add (placeEval hE_alg R) ⟨ι₂Ω aΩ, haR' R hR⟩ ⟨ι₂Ω bΩ, hbR' R hR⟩).trans <|
            (congrArg₂ (· + ·) (haW' R hR).symm (hbW' R hR).symm).trans
              (RingHom.map_add (localRingAtToAlgClosure Q) (aW R hR) (bW R hR)).symm
  obtain ⟨r_a, hr_a⟩ := IsAlgClosed.exists_pow_nat_eq
    (φk (localDiamondCoordAut kQ L h4 u_ℓ (y1CoordA kQ L h4))) hℓ.out.pos
  obtain ⟨r_b, hr_b⟩ := IsAlgClosed.exists_pow_nat_eq
    (φk (localDiamondCoordAut kQ L h4 u_ℓ (y1CoordB kQ L h4))) hℓ.out.pos
  have _ : ExpChar kQ ℓ := ExpChar.prime hℓ.out
  have hpow_sub (x : kQ) : Polynomial.X ^ ℓ - Polynomial.C (x ^ ℓ) =
      (Polynomial.X - Polynomial.C x) ^ ℓ := by
    rw [sub_pow_expChar, map_pow]
  have ha_g : (1 : ℤ) • y1CoordA kQ L h4 + (0 : ℤ) • y1CoordB kQ L h4 = y1CoordA kQ L h4 := by
    rw [one_zsmul, zero_zsmul, add_zero]
  have hb_g : (0 : ℤ) • y1CoordA kQ L h4 + (1 : ℤ) • y1CoordB kQ L h4 = y1CoordB kQ L h4 := by
    rw [zero_zsmul, one_zsmul, zero_add]
  have hpa' : ∏ R ∈ fib.attach,
      (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (aW R.1 R.2))) =
      (Polynomial.X - Polynomial.C (φk (y1CoordA kQ L h4) ^ ℓ)) *
        (Polynomial.X - Polynomial.C r_a) ^ ℓ :=
    hpa.trans (by rw [ha_g, ← hr_a, hpow_sub])
  have hpb' : ∏ R ∈ fib.attach,
      (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (bW R.1 R.2))) =
      (Polynomial.X - Polynomial.C (φk (y1CoordB kQ L h4) ^ ℓ)) *
        (Polynomial.X - Polynomial.C r_b) ^ ℓ :=
    hpb.trans (by rw [hb_g, ← hr_b, hpow_sub])
  have hpab' : ∏ R ∈ fib.attach,
      (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (aW R.1 R.2) +
        localRingAtToResidueFieldAt Q (bW R.1 R.2))) =
      (Polynomial.X - Polynomial.C (φk (y1CoordA kQ L h4) ^ ℓ + φk (y1CoordB kQ L h4) ^ ℓ)) *
        (Polynomial.X - Polynomial.C (r_a + r_b)) ^ ℓ := by
    have h1 : φk ((1 : ℤ) • y1CoordA kQ L h4 + (1 : ℤ) • y1CoordB kQ L h4) ^ ℓ =
        φk (y1CoordA kQ L h4) ^ ℓ + φk (y1CoordB kQ L h4) ^ ℓ := by
      rw [one_zsmul, one_zsmul, map_add, add_pow_expChar]
    have h2 : φk (localDiamondCoordAut kQ L h4 u_ℓ
          ((1 : ℤ) • y1CoordA kQ L h4 + (1 : ℤ) • y1CoordB kQ L h4)) = (r_a + r_b) ^ ℓ := by
      rw [add_pow_expChar, hr_a, hr_b, one_zsmul, one_zsmul, map_add, map_add]
    have h3 : ∏ R ∈ fib.attach,
        (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (abW R.1 R.2))) =
        ∏ R ∈ fib.attach, (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (aW R.1 R.2) +
          localRingAtToResidueFieldAt Q (bW R.1 R.2))) :=
      Finset.prod_congr rfl fun R _ ↦ by
        rw [hab_add R.1 R.2, RingHom.map_add]
    exact h3.symm.trans (hpab.trans (by rw [h1, h2, hpow_sub]))
  obtain ⟨R₀, hR₀_att, ⟨ha₀, hb₀⟩, hrest⟩ := unconditional_pair_counting_mod_ell ℓ hℓ.out.two_le
    fib.attach (fun R ↦ localRingAtToResidueFieldAt Q (aW R.1 R.2))
    (fun R ↦ localRingAtToResidueFieldAt Q (bW R.1 R.2))
    (φk (y1CoordA kQ L h4) ^ ℓ) r_a (φk (y1CoordB kQ L h4) ^ ℓ) r_b hpa' hpb' hpab'
  have hΔ_φk : (WeierstrassCurve.tateNormalForm (φk (y1CoordA kQ L h4))
      (φk (y1CoordB kQ L h4))).Δ ≠ 0 := by
    change (WeierstrassCurve.tateNormalForm (φk.toRingHom (y1CoordA kQ L h4))
      (φk.toRingHom (y1CoordB kQ L h4))).Δ ≠ 0
    rw [← tateNormalForm_Δ_map φk.toRingHom]
    exact ((isUnit_tateNormalForm_y1Coord_Δ kQ L h4).map φk.toRingHom).ne_zero
  have hΔ_dφk : (WeierstrassCurve.tateNormalForm
      (φk (localDiamondCoordAut kQ L h4 u_ℓ (y1CoordA kQ L h4)))
      (φk (localDiamondCoordAut kQ L h4 u_ℓ (y1CoordB kQ L h4)))).Δ ≠ 0 := by
    let ψd : Y1CoordRing kQ L →+* kQ :=
      φk.toRingHom.comp (localDiamondCoordAut kQ L h4 u_ℓ).toRingHom
    change (WeierstrassCurve.tateNormalForm (ψd (y1CoordA kQ L h4))
      (ψd (y1CoordB kQ L h4))).Δ ≠ 0
    rw [← tateNormalForm_Δ_map ψd]
    exact ((isUnit_tateNormalForm_y1Coord_Δ kQ L h4).map ψd).ne_zero
  refine ⟨R₀.1, R₀.2, ?_, ?_⟩
  · obtain ⟨haQ₀, haEv₀⟩ := placeEval_pullback_eq hFΩ hE_alg ι₂Ω R₀.1 aΩ (haR' R₀.1 R₀.2)
    obtain ⟨hbQ₀, hbEv₀⟩ := placeEval_pullback_eq hFΩ hE_alg ι₂Ω R₀.1 bΩ (hbR' R₀.1 R₀.2)
    have hΔ₀ : localRingAtToResidueFieldAt Q
        (WeierstrassCurve.tateNormalForm (aW R₀.1 R₀.2) (bW R₀.1 R₀.2)).Δ ≠ 0 := by
      rw [tateNormalForm_Δ_map, ha₀, hb₀]
      change (WeierstrassCurve.tateNormalForm ((frobenius kQ ℓ) (φk (y1CoordA kQ L h4)))
        ((frobenius kQ ℓ) (φk (y1CoordB kQ L h4)))).Δ ≠ 0
      rw [← tateNormalForm_Δ_map (frobenius kQ ℓ)]
      exact pow_ne_zero ℓ hΔ_φk
    obtain ⟨ψk, hψk_red, hψa, hψb⟩ := localRingAt_point_of_tate_integral L ℓ h4 hℓL Q _
      haQ₀ hbQ₀ (aW R₀.1 R₀.2) (bW R₀.1 R₀.2) ((haW' R₀.1 R₀.2).trans haEv₀.symm)
      ((hbW' R₀.1 R₀.2).trans hbEv₀.symm) hΔ₀
    exact (redPlace_tate_identifications L ℓ h4 hℓL Q v _ φk ψk hw_eq.symm hψk_red).1
      ⟨hψa.trans ha₀, hψb.trans hb₀⟩
  · intro R hR hne
    obtain ⟨haR_eq, hbR_eq⟩ := hrest ⟨R, hR⟩
      (Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), Finset.mem_attach _ _⟩)
    obtain ⟨haQR, haEvR⟩ := placeEval_pullback_eq hFΩ hE_alg ι₂Ω R aΩ (haR' R hR)
    obtain ⟨hbQR, hbEvR⟩ := placeEval_pullback_eq hFΩ hE_alg ι₂Ω R bΩ (hbR' R hR)
    have hΔR : localRingAtToResidueFieldAt Q
        (WeierstrassCurve.tateNormalForm (aW R hR) (bW R hR)).Δ ≠ 0 := by
      rw [tateNormalForm_Δ_map, haR_eq, hbR_eq]
      intro h0
      have hpow0 := congrArg (· ^ ℓ) h0
      rw [zero_pow hℓ.out.ne_zero] at hpow0
      change (frobenius kQ ℓ) (WeierstrassCurve.tateNormalForm r_a r_b).Δ = 0 at hpow0
      rw [tateNormalForm_Δ_map (frobenius kQ ℓ)] at hpow0
      change (WeierstrassCurve.tateNormalForm (r_a ^ ℓ) (r_b ^ ℓ)).Δ = 0 at hpow0
      rw [hr_a, hr_b] at hpow0; exact hΔ_dφk hpow0
    obtain ⟨ψk, hψk_red, hψa, hψb⟩ := localRingAt_point_of_tate_integral L ℓ h4 hℓL Q _
      haQR hbQR (aW R hR) (bW R hR) ((haW' R hR).trans haEvR.symm)
      ((hbW' R hR).trans hbEvR.symm) hΔR
    exact (redPlace_tate_identifications L ℓ h4 hℓL Q v _ φk ψk hw_eq.symm hψk_red).2
      ⟨by rw [hψa, haR_eq, hr_a], by rw [hψb, hbR_eq, hr_b]⟩

/-- Point-divisor Eichler–Shimura specialization of `spanDivEnd ι₁Ω ι₂Ω [v]` directly on
`Divisor (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)` from local-ring lifts for
`(a, b, a + b)`. -/
theorem redPicZero_heckeSpan₁₂_ofPoint {E_alg : Type} [Field E_alg]
    [Algebra (AlgebraicClosure ℚ) E_alg] (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) (hcop : Nat.Coprime ℓ L) [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hE_alg : IsFunctionField (AlgebraicClosure ℚ) E_alg)
    (ι₁Ω ι₂Ω : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ]
      E_alg)
    [FiniteDimensional ι₁Ω.fieldRange E_alg] [FiniteDimensional ι₂Ω.fieldRange E_alg]
    (v : Place (AlgebraicClosure ℚ) (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (φk : Y1CoordRing (ResidueFieldAt Q) L →ₐ[ResidueFieldAt Q] ResidueFieldAt Q)
    (hw_eq : localAffinePointToPlace L ℓ h4 hℓL (ResidueFieldAt Q) φk =
      redPlace L ℓ h4 hℓL Q v)
    (hfib_card : (Place.finite_setOf_restrict_eq (k' := AlgebraicClosure ℚ) (F' := E_alg)
      (AlgebraicClosure ℚ) ι₁Ω.fieldRange
      (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset.card = ℓ + 1)
    (hram1 : ∀ R ∈ (Place.finite_setOf_restrict_eq (k' := AlgebraicClosure ℚ) (F' := E_alg)
      (AlgebraicClosure ℚ) ι₁Ω.fieldRange
      (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset,
      Place.ramificationIdx ι₁Ω.fieldRange R = 1)
    (haLift :
      let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
      let FΩ := ModularCurveReduction.Y1FunctionField Ω L
      let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
        (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
      let y : E_alg := ι₂Ω ((1 : ℤ) • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
        (0 : ℤ) • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4))
      let g : Y1CoordRing kQ L := (1 : ℤ) • y1CoordA kQ L h4 + (0 : ℤ) • y1CoordB kQ L h4
      ∃ (hyR : ∀ R ∈ fib, y ∈ R.integers) (wR : ∀ R ∈ fib, LocalRingAt Q),
        (∀ (R : Place Ω E_alg) (hR : R ∈ fib),
          localRingAtToAlgClosure Q (wR R hR) = placeEval hE_alg R ⟨y, hyR R hR⟩) ∧
        ∏ R ∈ fib.attach,
            (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (wR R.1 R.2))) =
          (Polynomial.X - Polynomial.C (φk g ^ ℓ)) *
            (Polynomial.X ^ ℓ -
              Polynomial.C (φk (localDiamondCoordAut kQ L h4 (ZMod.unitOfCoprime ℓ hcop) g))))
    (hbLift :
      let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
      let FΩ := ModularCurveReduction.Y1FunctionField Ω L
      let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
        (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
      let y : E_alg := ι₂Ω ((0 : ℤ) • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
        (1 : ℤ) • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4))
      let g : Y1CoordRing kQ L := (0 : ℤ) • y1CoordA kQ L h4 + (1 : ℤ) • y1CoordB kQ L h4
      ∃ (hyR : ∀ R ∈ fib, y ∈ R.integers) (wR : ∀ R ∈ fib, LocalRingAt Q),
        (∀ (R : Place Ω E_alg) (hR : R ∈ fib),
          localRingAtToAlgClosure Q (wR R hR) = placeEval hE_alg R ⟨y, hyR R hR⟩) ∧
        ∏ R ∈ fib.attach,
            (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (wR R.1 R.2))) =
          (Polynomial.X - Polynomial.C (φk g ^ ℓ)) *
            (Polynomial.X ^ ℓ -
              Polynomial.C (φk (localDiamondCoordAut kQ L h4 (ZMod.unitOfCoprime ℓ hcop) g))))
    (habLift :
      let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
      let FΩ := ModularCurveReduction.Y1FunctionField Ω L
      let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
        (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
      let y : E_alg := ι₂Ω ((1 : ℤ) • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
        (1 : ℤ) • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4))
      let g : Y1CoordRing kQ L := (1 : ℤ) • y1CoordA kQ L h4 + (1 : ℤ) • y1CoordB kQ L h4
      ∃ (hyR : ∀ R ∈ fib, y ∈ R.integers) (wR : ∀ R ∈ fib, LocalRingAt Q),
        (∀ (R : Place Ω E_alg) (hR : R ∈ fib),
          localRingAtToAlgClosure Q (wR R hR) = placeEval hE_alg R ⟨y, hyR R hR⟩) ∧
        ∏ R ∈ fib.attach,
            (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (wR R.1 R.2))) =
          (Polynomial.X - Polynomial.C (φk g ^ ℓ)) *
            (Polynomial.X ^ ℓ -
              Polynomial.C (φk (localDiamondCoordAut kQ L h4 (ZMod.unitOfCoprime ℓ hcop) g)))) :
    redDivisor L ℓ h4 hℓL Q (spanDivEnd ι₁Ω ι₂Ω (WeilDivisor.ofPoint v)) =
      y1EsDivEnd L ℓ h4 Q (ZMod.unitOfCoprime ℓ hcop)⁻¹
        (WeilDivisor.ofPoint (redPlace L ℓ h4 hℓL Q v)) := by
  classical
  let Ω := AlgebraicClosure ℚ
  let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
    (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
  let e₂Ω := AlgEquiv.ofInjectiveField ι₂Ω
  obtain ⟨R₀, hR₀, hred_R₀, hred_rest⟩ :=
    ofPoint_pair_counting_and_red L ℓ h4 hℓL hcop Q hE_alg ι₁Ω ι₂Ω v φk hw_eq haLift hbLift habLift
  rw [spanDivEnd_ofPoint_of_isAlgClosed hE_alg ι₁Ω ι₂Ω v, map_sum, y1EsDivEnd_ofPoint]
  have hmap_sum : ∑ R ∈ fib, redDivisor L ℓ h4 hℓL Q
        ((Place.ramificationIdx ι₁Ω.fieldRange R : ℤ) •
          WeilDivisor.ofPoint ((placeEquivOfAlgEquiv e₂Ω).symm (R.restrict Ω ι₂Ω.fieldRange))) =
      ∑ R ∈ fib, WeilDivisor.ofPoint (redPlace L ℓ h4 hℓL Q
        ((placeEquivOfAlgEquiv e₂Ω).symm (R.restrict Ω ι₂Ω.fieldRange))) :=
    Finset.sum_congr rfl fun R hR ↦ by
      rw [map_zsmul, hram1 R hR, Nat.cast_one, one_zsmul, redDivisor_ofPoint]
  rw [hmap_sum, ← Finset.add_sum_erase _ _ hR₀, hred_R₀]
  congr 1
  rw [Finset.sum_congr rfl fun R hR ↦ congrArg WeilDivisor.ofPoint
      (hred_rest R (Finset.mem_of_mem_erase hR) (Finset.ne_of_mem_erase hR)),
    Finset.sum_const, Finset.card_erase_of_mem hR₀, hfib_card, Nat.add_sub_cancel, natCast_zsmul]

private theorem eval_ne_zero_of_not_mem_principal_support (L ℓ : ℕ) [NeZero L]
    [hℓ : Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [Algebra (ZMod ℓ) (ResidueFieldAt Q)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (φk : Y1CoordRing (ResidueFieldAt Q) L →ₐ[ResidueFieldAt Q] ResidueFieldAt Q)
    (w : Place (ResidueFieldAt Q) (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    (hw_eq : localAffinePointToPlace L ℓ h4 hℓL (ResidueFieldAt Q) φk = w)
    (d : Y1CoordRing (ZLocAt ℓ) L) (hd : y1CoordRingMap (zLocAtToZMod ℓ) L h4 d ≠ 0)
    (hav : w ∉ (Divisor.principal hFk (Units.mk0
      (algebraMap (Y1CoordRing (ResidueFieldAt Q) L)
        (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L)
        (y1CoordRingMap (algebraMap (ZMod ℓ) (ResidueFieldAt Q)) L h4
          (y1CoordRingMap (zLocAtToZMod ℓ) L h4 d)))
      ((IsFractionRing.injective (Y1CoordRing (ResidueFieldAt Q) L)
        (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L) |>.ne_iff' (map_zero _)).mpr
        fun h0 ↦ hd <| y1CoordRingMap_injective_of_field_local (ZMod ℓ) (ResidueFieldAt Q) L h4
          (isUnit_natCast_of_charP (ZMod ℓ) hℓL) (h0.trans (map_zero _).symm)))).support) :
    φk (y1CoordRingMap (algebraMap (ZMod ℓ) (ResidueFieldAt Q)) L h4
      (y1CoordRingMap (zLocAtToZMod ℓ) L h4 d)) ≠ 0 := by
  let kQ := ResidueFieldAt Q
  let Fk := ModularCurveReduction.Y1FunctionField kQ L
  let xk := y1CoordRingMap (algebraMap (ZMod ℓ) kQ) L h4 (y1CoordRingMap (zLocAtToZMod ℓ) L h4 d)
  intro h0
  have hlt : w.valuation (algebraMap (Y1CoordRing kQ L) Fk xk) < 1 := by
    rw [← hw_eq]
    exact (localAffinePointToPlace_ord_nonneg_and_pos_iff L ℓ h4 hℓL kQ φk xk).2.mpr h0
  have hne0 : algebraMap (Y1CoordRing kQ L) Fk xk ≠ 0 :=
    (IsFractionRing.injective (Y1CoordRing kQ L) Fk |>.ne_iff' (map_zero _)).mpr fun h0' ↦ hd <|
      y1CoordRingMap_injective_of_field_local (ZMod ℓ) kQ L h4
        (isUnit_natCast_of_charP (ZMod ℓ) hℓL) (h0'.trans (map_zero _).symm)
  have hpos := (w.valuation_lt_one_iff_ord_pos hne0).mp hlt
  exact hav (by
    simp only [Finsupp.mem_support_iff]
    change WeilDivisor.coeff (Divisor.principal hFk _) w ≠ 0
    rw [Divisor.coeff_principal]
    change w.ord (algebraMap (Y1CoordRing kQ L) Fk xk) ≠ 0
    exact ne_of_gt hpos)

private theorem redPicZero_spanPicZeroEnd_of_avoiding_point (L ℓ : ℕ) [NeZero L]
    [hℓ : Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    {E_alg : Type} [Field E_alg] [Algebra (AlgebraicClosure ℚ) E_alg]
    (hE_alg : IsFunctionField (AlgebraicClosure ℚ) E_alg)
    (ι₁Ω ι₂Ω : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ]
      E_alg)
    [FiniteDimensional ι₁Ω.fieldRange E_alg] [FiniteDimensional ι₂Ω.fieldRange E_alg]
    (B : Finset (Place (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L)))
    (hpoint : ∀ v : Place (AlgebraicClosure ℚ)
        (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L),
      redPlace L ℓ h4 hℓL Q v ∉ B →
      redDivisor L ℓ h4 hℓL Q (spanDivEnd ι₁Ω ι₂Ω (WeilDivisor.ofPoint v)) =
        y1EsDivEnd L ℓ h4 Q (ZMod.unitOfCoprime ℓ hcop)⁻¹
          (WeilDivisor.ofPoint (redPlace L ℓ h4 hℓL Q v)))
    (x : (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker) :
    let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
    redPicZero L ℓ h4 hℓL Q hFΩ hFk (spanPicZeroEnd hFΩ hE_alg ι₁Ω ι₂Ω x) =
      y1VerPicEnd L ℓ h4 Q hFk (redPicZero L ℓ h4 hℓL Q hFΩ hFk x) +
        y1FrobPicEnd L ℓ h4 Q hFk
          (degreeZeroClassGroupEquivOfAlgEquiv hFk hFk
            (localDiamondFuncAut (ResidueFieldAt Q) L h4 (ZMod.unitOfCoprime ℓ hcop)⁻¹)
            (redPicZero L ℓ h4 hℓL Q hFΩ hFk x)) := by
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  let u_ℓ : (ZMod L)ˣ := ZMod.unitOfCoprime ℓ hcop
  refine ((Place.orderSystem hFΩ).divisorClass_surjective x.1).elim fun D0 hD0 ↦ ?_
  have hD0_deg : Divisor.degree D0 = 0 :=
    (Divisor.degreeClass_divisorClass hFΩ D0).symm.trans ((congrArg _ hD0).trans x.2)
  refine (exists_divisor_avoiding_redPlace L ℓ h4 hℓL Q hFΩ B D0 hD0_deg).elim fun D ⟨hDcl, hDav⟩ ↦
    ?_
  have hD_deg : Divisor.degree D = 0 :=
    (Divisor.degreeClass_divisorClass hFΩ D).symm.trans
      ((congrArg _ (hDcl.trans hD0)).trans x.2)
  have hD_red_deg : Divisor.degree (redDivisor L ℓ h4 hℓL Q D) = 0 :=
    (degree_redDivisor L ℓ h4 hℓL Q D).trans hD_deg
  have hdiv_eq : redDivisor L ℓ h4 hℓL Q (spanDivEnd ι₁Ω ι₂Ω D) =
      y1EsDivEnd L ℓ h4 Q u_ℓ⁻¹ (redDivisor L ℓ h4 hℓL Q D) := by
    conv_lhs => rw [← Finsupp.sum_single D]
    conv_rhs => rw [← Finsupp.sum_single D]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      redDivisor_ofPoint, hpoint v (hDav v hv)]
  let xD : (Divisor.degreeClass hFΩ).ker :=
    ⟨(Place.orderSystem hFΩ).divisorClass D,
      (Divisor.degreeClass_divisorClass hFΩ D).trans hD_deg⟩
  have hx_eq : x = xD := Subtype.ext (hDcl.trans hD0).symm
  let xRed : (Divisor.degreeClass hFk).ker :=
    ⟨(Place.orderSystem hFk).divisorClass (redDivisor L ℓ h4 hℓL Q D),
      (Divisor.degreeClass_divisorClass hFk _).trans hD_red_deg⟩
  have hredx : redPicZero L ℓ h4 hℓL Q hFΩ hFk x = xRed := Subtype.ext <|
    (coe_redPicZero_apply L ℓ h4 hℓL Q hFΩ hFk x).trans <|
      (congrArg (redClassGroup L ℓ h4 hℓL Q hFΩ hFk) (hDcl.trans hD0).symm).trans
        (redClassGroup_divisorClass L ℓ h4 hℓL Q hFΩ hFk D)
  have hlhs : (redPicZero L ℓ h4 hℓL Q hFΩ hFk (spanPicZeroEnd hFΩ hE_alg ι₁Ω ι₂Ω x)).1 =
      (Place.orderSystem hFk).divisorClass (redDivisor L ℓ h4 hℓL Q (spanDivEnd ι₁Ω ι₂Ω D)) :=
    (coe_redPicZero_apply L ℓ h4 hℓL Q hFΩ hFk _).trans <|
      (congrArg (redClassGroup L ℓ h4 hℓL Q hFΩ hFk) <|
        (congrArg (fun z ↦ (spanPicZeroEnd hFΩ hE_alg ι₁Ω ι₂Ω z).1) hx_eq).trans
          (spanPicZeroEnd_divisorClass hFΩ hE_alg ι₁Ω ι₂Ω D hD_deg)).trans
        (redClassGroup_divisorClass L ℓ h4 hℓL Q hFΩ hFk _)
  have hrhs : (y1VerPicEnd L ℓ h4 Q hFk (redPicZero L ℓ h4 hℓL Q hFΩ hFk x) +
        y1FrobPicEnd L ℓ h4 Q hFk (degreeZeroClassGroupEquivOfAlgEquiv hFk hFk
          (localDiamondFuncAut (ResidueFieldAt Q) L h4 u_ℓ⁻¹)
          (redPicZero L ℓ h4 hℓL Q hFΩ hFk x))).1 =
      (Place.orderSystem hFk).divisorClass
        (y1EsDivEnd L ℓ h4 Q u_ℓ⁻¹ (redDivisor L ℓ h4 hℓL Q D)) :=
    (congrArg (fun z ↦ (y1VerPicEnd L ℓ h4 Q hFk z + y1FrobPicEnd L ℓ h4 Q hFk
        (degreeZeroClassGroupEquivOfAlgEquiv hFk hFk
          (localDiamondFuncAut (ResidueFieldAt Q) L h4 u_ℓ⁻¹) z)).1) hredx).trans
      (y1EsDivEnd_class L ℓ h4 hℓL Q hFk u_ℓ⁻¹ (redDivisor L ℓ h4 hℓL Q D) hD_red_deg)
  exact Subtype.ext <| hlhs.trans ((congrArg (Place.orderSystem hFk).divisorClass hdiv_eq).trans
    hrhs.symm)

end PureLocalRingAndFiber

section TensorHeckeBridge

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

private theorem exists_y1HeckeComap₁Ω (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L) (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1EllRatCoordRing hL hℓ.two_le)]
    [IsDomain (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)] :
    let _ := isDomain_y1RatCoordRing hL
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
    ∃ f : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ]
      FractionRing (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ),
      f = (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₁ hL hℓ hcop)).comp
        (y1RatTensorAlgClosureEquiv L hL).symm.toAlgHom :=
  let _ := isDomain_y1RatCoordRing hL
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  ⟨_, rfl⟩

private theorem exists_y1HeckeComap₂Ω (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L) (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1EllRatCoordRing hL hℓ.two_le)]
    [IsDomain (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)] :
    let _ := isDomain_y1RatCoordRing hL
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
    ∃ f : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ]
      FractionRing (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ),
      f = (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₂ hL hℓ hcop)).comp
        (y1RatTensorAlgClosureEquiv L hL).symm.toAlgHom :=
  let _ := isDomain_y1RatCoordRing hL
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  ⟨_, rfl⟩

/-- First Hecke projection `ι₁Ω : Y₁(L)_{ℚ̄} →ₐ[ℚ̄] Frac(ℚ(Y₁(L; ℓ)) ⊗_ℚ ℚ̄)` obtained by
base-changing `y1RatHeckeComap₁` along `ℚ → ℚ̄` and precomposing with
`(y1RatTensorAlgClosureEquiv L hL).symm`. -/
def y1HeckeComap₁Ω (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L) (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1EllRatCoordRing hL hℓ.two_le)]
    [IsDomain (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)] :
    ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ]
      FractionRing (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ) :=
  (exists_y1HeckeComap₁Ω L ℓ hL hℓ hcop).choose

/-- Second Hecke projection `ι₂Ω : Y₁(L)_{ℚ̄} →ₐ[ℚ̄] Frac(ℚ(Y₁(L; ℓ)) ⊗_ℚ ℚ̄)` obtained by
base-changing `y1RatHeckeComap₂` along `ℚ → ℚ̄` and precomposing with
`(y1RatTensorAlgClosureEquiv L hL).symm`. -/
def y1HeckeComap₂Ω (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L) (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1EllRatCoordRing hL hℓ.two_le)]
    [IsDomain (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)] :
    ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ]
      FractionRing (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ) :=
  (exists_y1HeckeComap₂Ω L ℓ hL hℓ hcop).choose

/-- Propositional unfolding of `y1HeckeComap₁Ω` as `constExtAlgHom (y1RatHeckeComap₁)` composed
with `(y1RatTensorAlgClosureEquiv L hL).symm`. -/
theorem y1HeckeComap₁Ω_eq (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L) (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1EllRatCoordRing hL hℓ.two_le)]
    [IsDomain (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)] :
    let _ := isDomain_y1RatCoordRing hL
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
    y1HeckeComap₁Ω L ℓ hL hℓ hcop =
      (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₁ hL hℓ hcop)).comp
        (y1RatTensorAlgClosureEquiv L hL).symm.toAlgHom :=
  (exists_y1HeckeComap₁Ω L ℓ hL hℓ hcop).choose_spec

/-- Propositional unfolding of `y1HeckeComap₂Ω` as `constExtAlgHom (y1RatHeckeComap₂)` composed
with `(y1RatTensorAlgClosureEquiv L hL).symm`. -/
theorem y1HeckeComap₂Ω_eq (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L) (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1EllRatCoordRing hL hℓ.two_le)]
    [IsDomain (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)] :
    let _ := isDomain_y1RatCoordRing hL
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
    y1HeckeComap₂Ω L ℓ hL hℓ hcop =
      (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatHeckeComap₂ hL hℓ hcop)).comp
        (y1RatTensorAlgClosureEquiv L hL).symm.toAlgHom :=
  (exists_y1HeckeComap₂Ω L ℓ hL hℓ hcop).choose_spec

/-- Finite-dimensionality of `Frac(ℚ(Y₁(L; ℓ)) ⊗_ℚ ℚ̄)` over the image of `y1HeckeComap₁Ω`. -/
theorem finiteDimensional_y1HeckeComap₁Ω (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L)
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1EllRatCoordRing hL hℓ.two_le)]
    [IsDomain (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)] :
    FiniteDimensional (y1HeckeComap₁Ω L ℓ hL hℓ hcop).fieldRange
      (FractionRing (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)) := by
  let _ := isDomain_y1RatCoordRing hL
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  let _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ hcop
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
    (y1RatHeckeComap₁ hL hℓ hcop)
  rw [y1HeckeComap₁Ω_eq L ℓ hL hℓ hcop]
  exact finiteDimensional_comp_algEquiv_fieldRange _ (y1RatTensorAlgClosureEquiv L hL).symm

/-- Finite-dimensionality of `Frac(ℚ(Y₁(L; ℓ)) ⊗_ℚ ℚ̄)` over the image of `y1HeckeComap₂Ω`. -/
theorem finiteDimensional_y1HeckeComap₂Ω (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L)
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1EllRatCoordRing hL hℓ.two_le)]
    [IsDomain (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)] :
    FiniteDimensional (y1HeckeComap₂Ω L ℓ hL hℓ hcop).fieldRange
      (FractionRing (Y1EllRatFunctionField hL hℓ.two_le ⊗[ℚ] AlgebraicClosure ℚ)) := by
  let _ := isDomain_y1RatCoordRing hL
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  let _ := finiteDimensional_y1RatHeckeComap₂ hL hℓ hcop
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
    (y1RatHeckeComap₂ hL hℓ hcop)
  rw [y1HeckeComap₂Ω_eq L ℓ hL hℓ hcop]
  exact finiteDimensional_comp_algEquiv_fieldRange _ (y1RatTensorAlgClosureEquiv L hL).symm

private theorem charpoly_mulLeft_baseChange_comp_algEquiv {F₀ E₀ FΩ : Type} [Field F₀] [Field E₀]
    [Field FΩ] [Algebra ℚ F₀] [Algebra ℚ E₀] [Algebra (AlgebraicClosure ℚ) FΩ]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀)
    (emb₁ emb₂ : F₀ →ₐ[ℚ] E₀) [FiniteDimensional emb₁.fieldRange E₀]
    [Algebra F₀ E₀] [FiniteDimensional F₀ E₀] [Module.Free F₀ E₀]
    (hAlg₀ : algebraMap F₀ E₀ = emb₁.toRingHom)
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)] [IsDomain (E₀ ⊗[ℚ] AlgebraicClosure ℚ)]
    (eΩ : FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ] FΩ)
    (ι₁Ω ι₂Ω : FΩ →ₐ[AlgebraicClosure ℚ] FractionRing (E₀ ⊗[ℚ] AlgebraicClosure ℚ))
    (hι₁ : ι₁Ω = (constExtAlgHom (K := AlgebraicClosure ℚ) emb₁).comp eΩ.symm.toAlgHom)
    (hι₂ : ι₂Ω = (constExtAlgHom (K := AlgebraicClosure ℚ) emb₂).comp eΩ.symm.toAlgHom)
    [Algebra FΩ (FractionRing (E₀ ⊗[ℚ] AlgebraicClosure ℚ))]
    [Module.Free FΩ (FractionRing (E₀ ⊗[ℚ] AlgebraicClosure ℚ))]
    [FiniteDimensional FΩ (FractionRing (E₀ ⊗[ℚ] AlgebraicClosure ℚ))]
    (hAlg₁ : algebraMap FΩ (FractionRing (E₀ ⊗[ℚ] AlgebraicClosure ℚ)) = ι₁Ω.toRingHom)
    (g₀ : F₀) (gΩ : FΩ)
    (hg : eΩ (algebraMap F₀ (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)) g₀) = gΩ) :
    (LinearMap.mulLeft FΩ (ι₂Ω gΩ)).charpoly =
      ((LinearMap.mulLeft F₀ (emb₂ g₀)).charpoly).map
        (eΩ.toRingHom.comp (algebraMap F₀ (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)))) ∧
    (LinearMap.mulLeft FΩ (ι₂Ω gΩ)).charpoly.natDegree = Module.finrank F₀ E₀ := by
  let Ω := AlgebraicClosure ℚ
  let F_alg := FractionRing (F₀ ⊗[ℚ] Ω); let E_alg := FractionRing (E₀ ⊗[ℚ] Ω)
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := Ω) emb₁
  let _ : Algebra F_alg E_alg := (constExtAlgHom (K := Ω) emb₁).toAlgebra
  let _ : FiniteDimensional F_alg E_alg :=
    finiteDimensional_toAlgebra_of_fieldRange (constExtAlgHom (K := Ω) emb₁) rfl
  let _ : Module.Free F_alg E_alg := Module.Free.of_divisionRing F_alg E_alg
  obtain ⟨_, hchar_bc⟩ := tensor_basis_finrank_and_charpoly hF₀ hex₀ hE₀ hexE₀ emb₁ hAlg₀
  have hy0 : ι₂Ω gΩ = algebraMap E₀ E_alg (emb₂ g₀) := by
    rw [hι₂, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← hg, AlgEquiv.symm_apply_apply]
    exact constExtAlgHom_algebraMap_base (K := Ω) emb₂ g₀
  have htr : (LinearMap.mulLeft FΩ (ι₂Ω gΩ)).charpoly =
      ((LinearMap.mulLeft F_alg (algebraMap E₀ E_alg (emb₂ g₀))).charpoly).map eΩ.toRingHom := by
    rw [hy0]
    exact charpoly_mulLeft_comp_algEquiv (constExtAlgHom (K := Ω) emb₁) eΩ rfl
      (hAlg₁.trans (congrArg AlgHom.toRingHom hι₁)) (algebraMap E₀ E_alg (emb₂ g₀))
  have hmap : (LinearMap.mulLeft FΩ (ι₂Ω gΩ)).charpoly =
      ((LinearMap.mulLeft F₀ (emb₂ g₀)).charpoly).map
        (eΩ.toRingHom.comp (algebraMap F₀ F_alg)) := by
    rw [htr, hchar_bc rfl (emb₂ g₀), Polynomial.map_map]
  refine ⟨hmap, ?_⟩
  rw [hmap, Polynomial.natDegree_map_eq_of_injective
    (eΩ.injective.comp (algebraMap F₀ F_alg).injective), LinearMap.charpoly_natDegree]

private theorem finrank_constExt_comp_algEquiv {F₀ E₀ FΩ : Type} [Field F₀] [Field E₀] [Field FΩ]
    [Algebra ℚ F₀] [Algebra ℚ E₀] [Algebra (AlgebraicClosure ℚ) FΩ]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀)
    (emb₁ : F₀ →ₐ[ℚ] E₀) [FiniteDimensional emb₁.fieldRange E₀]
    [Algebra F₀ E₀] [FiniteDimensional F₀ E₀] [Module.Free F₀ E₀]
    (hAlg₀ : algebraMap F₀ E₀ = emb₁.toRingHom)
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)] [IsDomain (E₀ ⊗[ℚ] AlgebraicClosure ℚ)]
    (eΩ : FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ] FΩ)
    (ι₁Ω : FΩ →ₐ[AlgebraicClosure ℚ] FractionRing (E₀ ⊗[ℚ] AlgebraicClosure ℚ))
    (hι₁ : ι₁Ω = (constExtAlgHom (K := AlgebraicClosure ℚ) emb₁).comp eΩ.symm.toAlgHom) :
    Module.finrank ι₁Ω.fieldRange (FractionRing (E₀ ⊗[ℚ] AlgebraicClosure ℚ)) =
      Module.finrank F₀ E₀ := by
  let Ω := AlgebraicClosure ℚ
  have hfr_alg := (tensor_basis_finrank_and_charpoly hF₀ hex₀ hE₀ hexE₀ emb₁ hAlg₀).1
  have heq : ι₁Ω.fieldRange = (constExtAlgHom (K := Ω) emb₁).fieldRange := by
    rw [hι₁]; exact fieldRange_comp_algEquiv _ _
  rw [heq, hfr_alg]

private theorem y1Rat_tateLinComb_eΩ_eq (L : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (c_a c_b : ℤ) :
    let Ω := AlgebraicClosure ℚ
    let F₀ := Y1RatFunctionField L; let F_alg := FractionRing (F₀ ⊗[ℚ] Ω)
    let FΩ := ModularCurveReduction.Y1FunctionField Ω L
    y1RatTensorAlgClosureEquiv L hL (algebraMap F₀ F_alg
      (algebraMap (Y1RatCoordRing L) F₀ (c_a • y1RatUniversalA L + c_b • y1RatUniversalB L))) =
      c_a • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
        c_b • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4) := by
  intro Ω F₀ F_alg FΩ
  obtain ⟨ha_eΩ, hb_eΩ⟩ := y1RatTensorAlgClosureEquiv_tateAB L hL
  rw [ringHom_zsmul_add (algebraMap (Y1RatCoordRing L) F₀),
    ringHom_zsmul_add (algebraMap F₀ F_alg)]
  change (y1RatTensorAlgClosureEquiv L hL).toRingHom _ = _
  rw [ringHom_zsmul_add (y1RatTensorAlgClosureEquiv L hL).toRingHom]
  exact congrArg₂ (fun x y ↦ c_a • x + c_b • y) ha_eΩ hb_eΩ

private theorem y1Hecke_charpoly_map_and_deg (L ℓ : ℕ) [NeZero L] [NeZero ℓ] [hℓ : Fact ℓ.Prime]
    (hL : 5 ≤ L) (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1RatCoordRing L)] [IsDomain (Y1EllRatCoordRing hL hℓ.out.two_le)]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ)]
    [IsDomain (Y1EllRatFunctionField hL hℓ.out.two_le ⊗[ℚ] AlgebraicClosure ℚ)]
    [Algebra (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)
      (FractionRing (Y1EllRatFunctionField hL hℓ.out.two_le ⊗[ℚ] AlgebraicClosure ℚ))]
    [Module.Free (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)
      (FractionRing (Y1EllRatFunctionField hL hℓ.out.two_le ⊗[ℚ] AlgebraicClosure ℚ))]
    [FiniteDimensional (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)
      (FractionRing (Y1EllRatFunctionField hL hℓ.out.two_le ⊗[ℚ] AlgebraicClosure ℚ))]
    (hAlg₁ : algebraMap (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)
        (FractionRing (Y1EllRatFunctionField hL hℓ.out.two_le ⊗[ℚ] AlgebraicClosure ℚ)) =
      (y1HeckeComap₁Ω L ℓ hL hℓ.out hcop).toRingHom)
    (c_a c_b : ℤ) :
    let Ω := AlgebraicClosure ℚ
    let FΩ := ModularCurveReduction.Y1FunctionField Ω L
    let F₀ := Y1RatFunctionField L
    let F_alg := FractionRing (F₀ ⊗[ℚ] Ω)
    let y := y1HeckeComap₂Ω L ℓ hL hℓ.out hcop
      (c_a • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
        c_b • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4))
    let redA := y1CoordRingMap (zLocAtToZMod ℓ) L h4
    let ιZ : Y1CoordRing (ZLocAt ℓ) L →+* F₀ :=
      (algebraMap (Y1RatCoordRing L) F₀).comp (y1CoordRingMap (algebraMap (ZLocAt ℓ) ℚ) L h4)
    let g_F : Y1CoordRing (ZMod ℓ) L := c_a • y1CoordA (ZMod ℓ) L h4 + c_b • y1CoordB (ZMod ℓ) L h4
    let igusa := (Polynomial.X - Polynomial.C (g_F ^ ℓ)) *
      (Polynomial.X ^ ℓ - Polynomial.C
        (localDiamondCoordAut (ZMod ℓ) L h4 (ZMod.unitOfCoprime ℓ hcop) g_F))
    ∃ χ₀ : F₀[X],
      (LinearMap.mulLeft FΩ y).charpoly =
        χ₀.map ((y1RatTensorAlgClosureEquiv L hL).toRingHom.comp (algebraMap F₀ F_alg)) ∧
      (LinearMap.mulLeft FΩ y).charpoly.natDegree = ℓ + 1 ∧
      ∀ k : ℕ, ∃ num den : Y1CoordRing (ZLocAt ℓ) L,
        redA den ≠ 0 ∧ χ₀.coeff k * ιZ den = ιZ num ∧ redA num = igusa.coeff k * redA den := by
  classical
  let Ω := AlgebraicClosure ℚ
  let FΩ := ModularCurveReduction.Y1FunctionField Ω L
  let F₀ := Y1RatFunctionField L; let E₀ := Y1EllRatFunctionField hL hℓ.out.two_le
  let _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ.out hcop
  let _ : Algebra F₀ E₀ := (y1RatHeckeComap₁ hL hℓ.out hcop).toAlgebra
  let _ : FiniteDimensional F₀ E₀ := finiteDimensional_y1EllRat_over_rat hL hℓ.out hcop
  let _ : Module.Free F₀ E₀ := Module.Free.of_divisionRing F₀ E₀
  let eΩ := y1RatTensorAlgClosureEquiv L hL
  let g_Q : F₀ := algebraMap (Y1RatCoordRing L) F₀
    (c_a • y1RatUniversalA L + c_b • y1RatUniversalB L)
  let gΩ : FΩ := c_a • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
    c_b • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4)
  let χ₀ : F₀[X] := (LinearMap.mulLeft F₀ (y1RatHeckeComap₂ hL hℓ.out hcop g_Q)).charpoly
  obtain ⟨hχ_map, hχ_deg⟩ :=
    charpoly_mulLeft_baseChange_comp_algEquiv (isFunctionField_y1RatFunctionField hL)
      (isIntegrallyClosedIn_y1RatFunctionField hL)
      (isFunctionField_y1EllRatFunctionField hL hℓ.out hcop)
      (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ.out hcop)
      (y1RatHeckeComap₁ hL hℓ.out hcop) (y1RatHeckeComap₂ hL hℓ.out hcop) rfl eΩ
      (y1HeckeComap₁Ω L ℓ hL hℓ.out hcop) (y1HeckeComap₂Ω L ℓ hL hℓ.out hcop)
      (y1HeckeComap₁Ω_eq L ℓ hL hℓ.out hcop) (y1HeckeComap₂Ω_eq L ℓ hL hℓ.out hcop)
      hAlg₁ g_Q gΩ (y1Rat_tateLinComb_eΩ_eq L hL h4 c_a c_b)
  let _ := isDomain_y1CoordRing_zmod L ℓ h4 hℓL
  let hch := charPolyHecke_tateLinComb_mod_ell L ℓ hL hℓL c_a c_b
  exact ⟨χ₀, hχ_map, hχ_deg.trans hch.1, hch.2⟩

private theorem exists_localRingAt_coeffLift_of_charPolyEq (L ℓ : ℕ) [NeZero L]
    [hℓ : Fact ℓ.Prime] (hL : 5 ≤ L) (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) (hcop : Nat.Coprime ℓ L)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ] [Algebra (ZMod ℓ) (ResidueFieldAt Q)]
    [IsDomain (Y1RatCoordRing L)] [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (v : Place (AlgebraicClosure ℚ) (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (φ : Y1CoordRing (LocalRingAt Q) L →ₐ[LocalRingAt Q] LocalRingAt Q)
    (φK : Y1CoordRing (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ] AlgebraicClosure ℚ)
    (φk : Y1CoordRing (ResidueFieldAt Q) L →ₐ[ResidueFieldAt Q] ResidueFieldAt Q)
    (hφK : ∀ x, localRingAtToAlgClosure Q (φ x) =
      φK (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 x))
    (hφk : ∀ x, localRingAtToResidueFieldAt Q (φ x) =
      φk (y1CoordRingMap (localRingAtToResidueFieldAt Q) L h4 x))
    (hv_eq : localAffinePointToPlace L ℓ h4 hℓL (AlgebraicClosure ℚ) φK = v)
    (c_a c_b : ℤ)
    (χ₀ : (Y1RatFunctionField L)[X])
    (χ : (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)[X])
    (hχ_map : χ = χ₀.map ((y1RatTensorAlgClosureEquiv L hL).toRingHom.comp
      (algebraMap (Y1RatFunctionField L)
        (FractionRing (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ)))))
    (hχv : ∀ k, χ.coeff k ∈ v.integers)
    (hch_k : ∀ k ∈ Finset.range (ℓ + 2), ∃ num den : Y1CoordRing (ZLocAt ℓ) L,
      let redA := y1CoordRingMap (zLocAtToZMod ℓ) L h4
      let ιZ : Y1CoordRing (ZLocAt ℓ) L →+* Y1RatFunctionField L :=
        (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L)).comp
          (y1CoordRingMap (algebraMap (ZLocAt ℓ) ℚ) L h4)
      let g_F : Y1CoordRing (ZMod ℓ) L :=
        c_a • y1CoordA (ZMod ℓ) L h4 + c_b • y1CoordB (ZMod ℓ) L h4
      let igusa := (Polynomial.X - Polynomial.C (g_F ^ ℓ)) *
        (Polynomial.X ^ ℓ - Polynomial.C (localDiamondCoordAut (ZMod ℓ) L h4
          (ZMod.unitOfCoprime ℓ hcop) g_F))
      χ₀.coeff k * ιZ den = ιZ num ∧ redA num = igusa.coeff k * redA den ∧
      φk (y1CoordRingMap (algebraMap (ZMod ℓ) (ResidueFieldAt Q)) L h4 (redA den)) ≠ 0) :
    let W := LocalRingAt Q; let kQ := ResidueFieldAt Q
    let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
    let g_kQ : Y1CoordRing kQ L := c_a • y1CoordA kQ L h4 + c_b • y1CoordB kQ L h4
    ∀ k ∈ Finset.range (ℓ + 2), ∃ cW : W,
      localRingAtToAlgClosure Q cW = placeEval hFΩ v ⟨χ.coeff k, hχv k⟩ ∧
      localRingAtToResidueFieldAt Q cW =
        ((Polynomial.X - Polynomial.C (φk g_kQ ^ ℓ)) *
          (Polynomial.X ^ ℓ - Polynomial.C
            (φk (localDiamondCoordAut kQ L h4 (ZMod.unitOfCoprime ℓ hcop) g_kQ)))).coeff k := by
  intro W kQ hFΩ g_kQ k hk
  let Ω := AlgebraicClosure ℚ
  let FΩ := ModularCurveReduction.Y1FunctionField Ω L
  let F₀ := Y1RatFunctionField L; let F_alg := FractionRing (F₀ ⊗[ℚ] Ω)
  let eΩ := y1RatTensorAlgClosureEquiv L hL
  let u_ℓ : (ZMod L)ˣ := ZMod.unitOfCoprime ℓ hcop
  let A_Z := Y1CoordRing (ZLocAt ℓ) L; let A_F := Y1CoordRing (ZMod ℓ) L
  let redA : A_Z →+* A_F := y1CoordRingMap (zLocAtToZMod ℓ) L h4
  obtain ⟨num, den, hspec_mul, hspec_red, hden_ne⟩ := hch_k k hk
  let numW : Y1CoordRing W L := y1CoordRingMap (zLocAtToLocalRingAt (ℓ := ℓ) Q) L h4 num
  let denW : Y1CoordRing W L := y1CoordRingMap (zLocAtToLocalRingAt (ℓ := ℓ) Q) L h4 den
  have hfact : zLocAtToCharP kQ ℓ = (algebraMap (ZMod ℓ) kQ).comp (zLocAtToZMod ℓ) :=
    IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl (RingHom.ext fun n ↦ by simp)
  have hden_res_ne : localRingAtToResidueFieldAt Q (φ denW) ≠ 0 := by
    rw [hφk, ← RingHom.comp_apply, ← y1CoordRingMap_comp,
      zLocAtToLocalRingAt_comp_toResidueFieldAt, hfact, y1CoordRingMap_comp, RingHom.comp_apply]
    exact hden_ne
  obtain ⟨uD, huD⟩ := (isUnit_localRingAt_iff_residue_ne_zero Q (φ denW)).mpr hden_res_ne
  refine ⟨φ numW * (↑uD⁻¹ : W), ?_, ?_⟩
  · have hmap_ιZ (x : A_Z) :
        eΩ (algebraMap F₀ F_alg (algebraMap (Y1RatCoordRing L) F₀
          (y1CoordRingMap (algebraMap (ZLocAt ℓ) ℚ) L h4 x))) =
        algebraMap (Y1CoordRing Ω L) FΩ
          (y1CoordRingMap (localRingAtToAlgClosure Q) L h4
            (y1CoordRingMap (zLocAtToLocalRingAt (ℓ := ℓ) Q) L h4 x)) := by
      rw [IsScalarTower.algebraMap_apply F₀ (F₀ ⊗[ℚ] Ω) F_alg]
      change eΩ (algebraMap (F₀ ⊗[ℚ] Ω) F_alg
        (algebraMap (Y1RatCoordRing L) F₀ _ ⊗ₜ[ℚ] 1)) = _
      rw [y1RatTensorAlgClosureEquiv_algebraMap_tmul, y1CoordRingBaseChangeEquiv_tmul,
        map_one, _root_.one_mul]
      change algebraMap (Y1CoordRing Ω L) FΩ
          ((y1CoordRingMap (algebraMap ℚ Ω) L _).comp
            (y1CoordRingMap (algebraMap (ZLocAt ℓ) ℚ) L h4) x) =
        algebraMap (Y1CoordRing Ω L) FΩ
          ((y1CoordRingMap (localRingAtToAlgClosure Q) L h4).comp
            (y1CoordRingMap (zLocAtToLocalRingAt (ℓ := ℓ) Q) L h4) x)
      have hZ_eq : (algebraMap ℚ Ω).comp (algebraMap (ZLocAt ℓ) ℚ) =
          (localRingAtToAlgClosure Q).comp (zLocAtToLocalRingAt (ℓ := ℓ) Q) :=
        IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl
          (RingHom.ext fun n ↦ by simp only [eq_intCast])
      rw [← y1CoordRingMap_comp, ← y1CoordRingMap_comp, hZ_eq]
    have hfrac_Ω : χ.coeff k * algebraMap (Y1CoordRing Ω L) FΩ
          (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 denW) =
        algebraMap (Y1CoordRing Ω L) FΩ
          (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 numW) := by
      have h1 := congrArg (eΩ.toRingHom.comp (algebraMap F₀ F_alg)) hspec_mul
      rw [map_mul] at h1
      rw [hχ_map, Polynomial.coeff_map, ← hmap_ιZ den, ← hmap_ιZ num]; exact h1
    have hdenK_ne : localRingAtToAlgClosure Q (φ denW) ≠ 0 := by
      rw [← huD]; exact (uD.map (localRingAtToAlgClosure Q).toMonoidHom).ne_zero
    apply mul_right_cancel₀ hdenK_ne
    rw [map_mul, _root_.mul_assoc, ← map_mul, ← huD, Units.inv_mul, map_one, _root_.mul_one, huD,
      hφK numW, hφK denW]
    subst hv_eq
    obtain ⟨hdenI, hdenEv⟩ := placeEval_localAffinePoint h4 hℓL Ω hFΩ φK
      (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 denW)
    obtain ⟨hnumI, hnumEv⟩ := placeEval_localAffinePoint h4 hℓL Ω hFΩ φK
      (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 numW)
    have hmulI : (⟨χ.coeff k, hχv k⟩ *
        ⟨algebraMap (Y1CoordRing Ω L) FΩ
          (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 denW), hdenI⟩ :
          (localAffinePointToPlace L ℓ h4 hℓL Ω φK).integers) =
        ⟨algebraMap (Y1CoordRing Ω L) FΩ
          (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 numW), hnumI⟩ :=
      Subtype.ext hfrac_Ω
    have hmulEv := congrArg (placeEval hFΩ _) hmulI
    rw [map_mul, hdenEv, hnumEv] at hmulEv
    exact hmulEv.symm
  · apply mul_right_cancel₀ hden_res_ne
    rw [map_mul, _root_.mul_assoc, ← map_mul, ← huD, Units.inv_mul, map_one, _root_.mul_one, huD,
      hφk numW, hφk denW, ← RingHom.comp_apply, ← y1CoordRingMap_comp, ← RingHom.comp_apply,
      ← y1CoordRingMap_comp, zLocAtToLocalRingAt_comp_toResidueFieldAt, hfact, y1CoordRingMap_comp,
      RingHom.comp_apply, RingHom.comp_apply]
    let redToKQ : A_F →+* kQ := φk.toRingHom.comp (y1CoordRingMap (algebraMap (ZMod ℓ) kQ) L h4)
    change redToKQ (redA num) = _ * redToKQ (redA den)
    rw [hspec_red, map_mul]
    congr 1
    let g_F : A_F := c_a • y1CoordA (ZMod ℓ) L h4 + c_b • y1CoordB (ZMod ℓ) L h4
    have hred_g : redToKQ g_F = φk g_kQ := by
      dsimp only [redToKQ, g_F, g_kQ]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_zsmul]
      rw [y1CoordRingMap_y1CoordA, y1CoordRingMap_y1CoordB]
    have hred_dg : redToKQ (localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ g_F) =
        φk (localDiamondCoordAut kQ L h4 u_ℓ g_kQ) := by
      dsimp only [redToKQ, g_F, g_kQ]
      rw [RingHom.comp_apply, localDiamondCoordAut_y1CoordRingMap, map_add, map_zsmul,
        map_zsmul, y1CoordRingMap_y1CoordA, y1CoordRingMap_y1CoordB]; rfl
    have hmap_ig := congrArg (fun p : kQ[X] ↦ p.coeff k)
      (show ((Polynomial.X - Polynomial.C (g_F ^ ℓ)) *
          (Polynomial.X ^ ℓ - Polynomial.C (localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ g_F))).map
            redToKQ =
          (Polynomial.X - Polynomial.C (φk g_kQ ^ ℓ)) *
            (Polynomial.X ^ ℓ - Polynomial.C (φk (localDiamondCoordAut kQ L h4 u_ℓ g_kQ))) by
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          Polynomial.map_pow, map_pow, hred_g, hred_dg])
    exact (Polynomial.coeff_map redToKQ k).symm.trans hmap_ig

private theorem polyLift_of_charPoly_avoiding {E_alg : Type} [Field E_alg]
    [Algebra (AlgebraicClosure ℚ) E_alg] (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime]
    (hL : 5 ≤ L) (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1RatCoordRing L)] [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ] [Algebra (ZMod ℓ) (ResidueFieldAt Q)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (hE_alg : IsFunctionField (AlgebraicClosure ℚ) E_alg)
    (ι₁Ω ι₂Ω : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ]
      E_alg)
    [FiniteDimensional ι₁Ω.fieldRange E_alg]
    [Algebra (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) E_alg]
    [Module.Free (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) E_alg]
    [FiniteDimensional (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) E_alg]
    (v : Place (AlgebraicClosure ℚ) (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (φ : Y1CoordRing (LocalRingAt Q) L →ₐ[LocalRingAt Q] LocalRingAt Q)
    (φK : Y1CoordRing (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ] AlgebraicClosure ℚ)
    (φk : Y1CoordRing (ResidueFieldAt Q) L →ₐ[ResidueFieldAt Q] ResidueFieldAt Q)
    (hφK : ∀ x, localRingAtToAlgClosure Q (φ x) =
      φK (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 x))
    (hφk : ∀ x, localRingAtToResidueFieldAt Q (φ x) =
      φk (y1CoordRingMap (localRingAtToResidueFieldAt Q) L h4 x))
    (hv_eq : localAffinePointToPlace L ℓ h4 hℓL (AlgebraicClosure ℚ) φK = v)
    (hw_eq : localAffinePointToPlace L ℓ h4 hℓL (ResidueFieldAt Q) φk = redPlace L ℓ h4 hℓL Q v)
    (c_a c_b : ℤ) (χ₀ : (Y1RatFunctionField L)[X])
    (hχ_map :
      let Ω := AlgebraicClosure ℚ; let FΩ := ModularCurveReduction.Y1FunctionField Ω L
      let F₀ := Y1RatFunctionField L; let F_alg := FractionRing (F₀ ⊗[ℚ] Ω)
      let y := ι₂Ω (c_a • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
        c_b • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4))
      (LinearMap.mulLeft FΩ y).charpoly =
        χ₀.map ((y1RatTensorAlgClosureEquiv L hL).toRingHom.comp (algebraMap F₀ F_alg)))
    (hdeg :
      let Ω := AlgebraicClosure ℚ; let FΩ := ModularCurveReduction.Y1FunctionField Ω L
      let y := ι₂Ω (c_a • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
        c_b • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4))
      (LinearMap.mulLeft FΩ y).charpoly.natDegree = ℓ + 1)
    (hspec : ∀ k : ℕ, ∃ num den : Y1CoordRing (ZLocAt ℓ) L,
      let redA := y1CoordRingMap (zLocAtToZMod ℓ) L h4
      let ιZ : Y1CoordRing (ZLocAt ℓ) L →+* Y1RatFunctionField L :=
        (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L)).comp
          (y1CoordRingMap (algebraMap (ZLocAt ℓ) ℚ) L h4)
      let g_F : Y1CoordRing (ZMod ℓ) L :=
        c_a • y1CoordA (ZMod ℓ) L h4 + c_b • y1CoordB (ZMod ℓ) L h4
      let igusa := (Polynomial.X - Polynomial.C (g_F ^ ℓ)) *
        (Polynomial.X ^ ℓ - Polynomial.C
          (localDiamondCoordAut (ZMod ℓ) L h4 (ZMod.unitOfCoprime ℓ hcop) g_F))
      redA den ≠ 0 ∧ χ₀.coeff k * ιZ den = ιZ num ∧ redA num = igusa.coeff k * redA den)
    (hfib_y :
      let Ω := AlgebraicClosure ℚ; let FΩ := ModularCurveReduction.Y1FunctionField Ω L
      let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
      let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
        (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
      let y := ι₂Ω (c_a • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
        c_b • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4))
      let χ := (LinearMap.mulLeft FΩ y).charpoly
      ∃ (hyR : ∀ R ∈ fib, y ∈ R.integers) (hχv : ∀ k, χ.coeff k ∈ v.integers),
        (∑ k ∈ Finset.range (χ.natDegree + 1),
            Polynomial.C (placeEval hFΩ v ⟨χ.coeff k, hχv k⟩) * Polynomial.X ^ k) =
          ∏ R ∈ fib.attach,
            (Polynomial.X - Polynomial.C (placeEval hE_alg R.1 ⟨y, hyR R.1 R.2⟩)))
    (hden_av : ∀ k ∈ Finset.range (ℓ + 2),
      redPlace L ℓ h4 hℓL Q v ∉ (Divisor.principal hFk (Units.mk0
        (algebraMap (Y1CoordRing (ResidueFieldAt Q) L)
          (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L)
          (y1CoordRingMap (algebraMap (ZMod ℓ) (ResidueFieldAt Q)) L h4
            (y1CoordRingMap (zLocAtToZMod ℓ) L h4 (hspec k).choose_spec.choose)))
        ((IsFractionRing.injective (Y1CoordRing (ResidueFieldAt Q) L)
          (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L) |>.ne_iff' (map_zero _)).mpr
          fun h0 ↦ (hspec k).choose_spec.choose_spec.1 <|
            y1CoordRingMap_injective_of_field_local (ZMod ℓ) (ResidueFieldAt Q) L h4
              (isUnit_natCast_of_charP (ZMod ℓ) hℓL) (h0.trans (map_zero _).symm)))).support) :
    let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
    let FΩ := ModularCurveReduction.Y1FunctionField Ω L
    let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E_alg) Ω ι₁Ω.fieldRange
      (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField ι₁Ω) v)).toFinset
    let y : E_alg := ι₂Ω (c_a • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
      c_b • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4))
    let g : Y1CoordRing kQ L := c_a • y1CoordA kQ L h4 + c_b • y1CoordB kQ L h4
    ∃ (hyR : ∀ R ∈ fib, y ∈ R.integers) (wR : ∀ R ∈ fib, LocalRingAt Q),
      (∀ (R : Place Ω E_alg) (hR : R ∈ fib),
        localRingAtToAlgClosure Q (wR R hR) = placeEval hE_alg R ⟨y, hyR R hR⟩) ∧
      ∏ R ∈ fib.attach,
          (Polynomial.X - Polynomial.C (localRingAtToResidueFieldAt Q (wR R.1 R.2))) =
        (Polynomial.X - Polynomial.C (φk g ^ ℓ)) *
          (Polynomial.X ^ ℓ -
            Polynomial.C (φk (localDiamondCoordAut kQ L h4 (ZMod.unitOfCoprime ℓ hcop) g))) :=
  redPicZero_heckeSpan₁₂_polyLift L ℓ h4 Q hE_alg ι₁Ω v _ _ _ _ hdeg hfib_y fun hχv ↦
    exists_localRingAt_coeffLift_of_charPolyEq L ℓ hL h4 hℓL hcop Q v φ φK φk hφK hφk hv_eq
      c_a c_b χ₀ _ hχ_map hχv fun k hk ↦
        ⟨(hspec k).choose, (hspec k).choose_spec.choose,
          (hspec k).choose_spec.choose_spec.2.1, (hspec k).choose_spec.choose_spec.2.2,
          eval_ne_zero_of_not_mem_principal_support L ℓ h4 hℓL Q hFk φk _ hw_eq
            (hspec k).choose_spec.choose (hspec k).choose_spec.choose_spec.1 (hden_av k hk)⟩

private theorem redPicZero_heckeSpan₁₂_ofThreeCharPolys {E_alg : Type} [Field E_alg]
    [Algebra (AlgebraicClosure ℚ) E_alg] (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime]
    (hL : 5 ≤ L) (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1RatCoordRing L)] [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ] [Algebra (ZMod ℓ) (ResidueFieldAt Q)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (hE_alg : IsFunctionField (AlgebraicClosure ℚ) E_alg)
    (ι₁Ω ι₂Ω : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ]
      E_alg)
    [FiniteDimensional ι₁Ω.fieldRange E_alg] [FiniteDimensional ι₂Ω.fieldRange E_alg]
    [Algebra (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) E_alg]
    [Module.Free (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) E_alg]
    [FiniteDimensional (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) E_alg]
    (hAlg₁ : algebraMap (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) E_alg =
      ι₁Ω.toRingHom)
    (hfr_ι₁Ω : Module.finrank ι₁Ω.fieldRange E_alg = ℓ + 1)
    (hchar : ∀ (c_a c_b : ℤ),
      let Ω := AlgebraicClosure ℚ
      let FΩ := ModularCurveReduction.Y1FunctionField Ω L
      let F₀ := Y1RatFunctionField L; let F_alg := FractionRing (F₀ ⊗[ℚ] Ω)
      let y := ι₂Ω (c_a • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4) +
        c_b • algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4))
      let redA := y1CoordRingMap (zLocAtToZMod ℓ) L h4
      let ιZ : Y1CoordRing (ZLocAt ℓ) L →+* F₀ :=
        (algebraMap (Y1RatCoordRing L) F₀).comp (y1CoordRingMap (algebraMap (ZLocAt ℓ) ℚ) L h4)
      let g_F : Y1CoordRing (ZMod ℓ) L :=
        c_a • y1CoordA (ZMod ℓ) L h4 + c_b • y1CoordB (ZMod ℓ) L h4
      let igusa := (Polynomial.X - Polynomial.C (g_F ^ ℓ)) *
        (Polynomial.X ^ ℓ - Polynomial.C
          (localDiamondCoordAut (ZMod ℓ) L h4 (ZMod.unitOfCoprime ℓ hcop) g_F))
      ∃ χ₀ : F₀[X],
        (LinearMap.mulLeft FΩ y).charpoly =
          χ₀.map ((y1RatTensorAlgClosureEquiv L hL).toRingHom.comp (algebraMap F₀ F_alg)) ∧
        (LinearMap.mulLeft FΩ y).charpoly.natDegree = ℓ + 1 ∧
        ∀ k : ℕ, ∃ num den : Y1CoordRing (ZLocAt ℓ) L,
          redA den ≠ 0 ∧ χ₀.coeff k * ιZ den = ιZ num ∧ redA num = igusa.coeff k * redA den)
    (x : (Divisor.degreeClass (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)).ker) :
    let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
    redPicZero L ℓ h4 hℓL Q hFΩ hFk (spanPicZeroEnd hFΩ hE_alg ι₁Ω ι₂Ω x) =
      y1VerPicEnd L ℓ h4 Q hFk (redPicZero L ℓ h4 hℓL Q hFΩ hFk x) +
        y1FrobPicEnd L ℓ h4 Q hFk
          (degreeZeroClassGroupEquivOfAlgEquiv hFk hFk
            (localDiamondFuncAut (ResidueFieldAt Q) L h4 (ZMod.unitOfCoprime ℓ hcop)⁻¹)
            (redPicZero L ℓ h4 hℓL Q hFΩ hFk x)) := by
  classical
  let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
  let FΩ := ModularCurveReduction.Y1FunctionField Ω L
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  let aΩ : FΩ := algebraMap (Y1CoordRing Ω L) FΩ (y1CoordA Ω L h4)
  let bΩ : FΩ := algebraMap (Y1CoordRing Ω L) FΩ (y1CoordB Ω L h4)
  refine (hchar 1 0).elim fun χ₀a hχa ↦ ?_
  refine (hchar 0 1).elim fun χ₀b hχb ↦ ?_
  refine (hchar 1 1).elim fun χ₀ab hχab ↦ ?_
  let ys : Finset E_alg :=
    {ι₂Ω ((1 : ℤ) • aΩ + (0 : ℤ) • bΩ), ι₂Ω ((0 : ℤ) • aΩ + (1 : ℤ) • bΩ),
      ι₂Ω ((1 : ℤ) • aΩ + (1 : ℤ) • bΩ)}
  refine (exists_kummer_vandermonde_fiber hFΩ hE_alg ι₁Ω hAlg₁ ys).elim fun S_z hS_z ↦ ?_
  refine (@exists_finset_compl_affineChart L ℓ _ _ h4 hℓL _ kQ _ _ _
    (ModularDivisorReduction.instIsIntegralX1FiberResidueFieldAt L ℓ h4 hℓL Q) _ hFk
    (isUnit_natCast_of_charP kQ hℓL)).elim fun B_aff hB_aff ↦ ?_
  let A_Z := Y1CoordRing (ZLocAt ℓ) L; let A_F := Y1CoordRing (ZMod ℓ) L
  let redA : A_Z →+* A_F := y1CoordRingMap (zLocAtToZMod ℓ) L h4
  let zeroLoc (d : A_Z) (hd : redA d ≠ 0) :
      Finset (Place kQ (ModularCurveReduction.Y1FunctionField kQ L)) :=
    (Divisor.principal hFk (Units.mk0
      (algebraMap (Y1CoordRing kQ L) (ModularCurveReduction.Y1FunctionField kQ L)
        (y1CoordRingMap (algebraMap (ZMod ℓ) kQ) L h4 (redA d)))
      ((IsFractionRing.injective (Y1CoordRing kQ L)
        (ModularCurveReduction.Y1FunctionField kQ L) |>.ne_iff' (map_zero _)).mpr fun h0 ↦ hd <|
          y1CoordRingMap_injective_of_field_local (ZMod ℓ) kQ L h4
            (isUnit_natCast_of_charP (ZMod ℓ) hℓL) (h0.trans (map_zero _).symm)))).support
  let B_den : Finset (Place kQ (ModularCurveReduction.Y1FunctionField kQ L)) :=
    (Finset.range (ℓ + 2)).biUnion fun k ↦
      zeroLoc (hχa.2.2 k).choose_spec.choose (hχa.2.2 k).choose_spec.choose_spec.1 ∪
      zeroLoc (hχb.2.2 k).choose_spec.choose (hχb.2.2 k).choose_spec.choose_spec.1 ∪
      zeroLoc (hχab.2.2 k).choose_spec.choose (hχab.2.2 k).choose_spec.choose_spec.1
  let B : Finset (Place kQ (ModularCurveReduction.Y1FunctionField kQ L)) :=
    B_aff ∪ B_den ∪ S_z.image (redPlace L ℓ h4 hℓL Q)
  refine redPicZero_spanPicZeroEnd_of_avoiding_point L ℓ h4 hℓL hcop Q hFk hE_alg ι₁Ω ι₂Ω B
    (fun v hv ↦ ?_) x
  have hv_aff : redPlace L ℓ h4 hℓL Q v ∉ B_aff := fun h ↦
    hv (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hv_den : redPlace L ℓ h4 hℓL Q v ∉ B_den := fun h ↦
    hv (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hv_Sz : v ∉ S_z := fun h ↦
    hv (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
  refine (exists_localRingAt_algHom_of_redPlace_mem_affineChart L ℓ h4 hℓL Q v
    (hB_aff _ hv_aff)).elim fun φ hφ ↦ ?_
  refine hφ.elim fun φK hφK_ex ↦ hφK_ex.elim fun φk hφk_ex ↦ ?_
  rcases hφk_ex with ⟨hφK, hφk, hv_eq, hw_eq⟩
  rcases hS_z v hv_Sz with ⟨hfib_card, hram1, hfib_ys⟩
  refine redPicZero_heckeSpan₁₂_ofPoint L ℓ h4 hℓL hcop Q hE_alg ι₁Ω ι₂Ω v φk hw_eq
    (hfib_card.trans hfr_ι₁Ω) hram1 ?_ ?_ ?_
  · exact polyLift_of_charPoly_avoiding L ℓ hL h4 hℓL hcop Q hFk hE_alg ι₁Ω ι₂Ω v φ φK φk hφK hφk
      hv_eq hw_eq 1 0 χ₀a hχa.1 hχa.2.1 hχa.2.2 (hfib_ys _ (Finset.mem_insert_self _ _))
      fun k hk h ↦ hv_den (Finset.mem_biUnion.mpr ⟨k, hk,
        Finset.mem_union_left _ (Finset.mem_union_left _ h)⟩)
  · exact polyLift_of_charPoly_avoiding L ℓ hL h4 hℓL hcop Q hFk hE_alg ι₁Ω ι₂Ω v φ φK φk hφK hφk
      hv_eq hw_eq 0 1 χ₀b hχb.1 hχb.2.1 hχb.2.2
      (hfib_ys _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) fun k hk h ↦
      hv_den (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_union_left _ (Finset.mem_union_right _ h)⟩)
  · exact polyLift_of_charPoly_avoiding L ℓ hL h4 hℓL hcop Q hFk hE_alg ι₁Ω ι₂Ω v φ φK φk hφK hφk
      hv_eq hw_eq 1 1 χ₀ab hχab.1 hχab.2.1 hχab.2.2
      (hfib_ys _ (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      fun k hk h ↦ hv_den (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_union_right _ h⟩)

/-- **Picard-side `T₁₂` Eichler–Shimura congruence directly on `Pic⁰(Y₁(L)_{k_Q})`**: for every
level `L ≥ 5`, good prime `ℓ ∤ L`, and maximal ideal `Q ∣ (ℓ)` in `𝓞 ℚ̄`, `redPicZero Q`
intertwines `spanPicZeroEnd ι₁Ω ι₂Ω` with `y1VerPicEnd + y1FrobPicEnd ∘ ⟨ℓ⁻¹⟩`. -/
theorem redPicZero_heckeSpan₁₂ (L ℓ : ℕ) [NeZero L] [NeZero ℓ] [hℓ : Fact ℓ.Prime]
    (hL : 5 ≤ L) (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) (hcop : Nat.Coprime ℓ L)
    [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ]
    [IsDomain (Y1EllRatCoordRing hL hℓ.out.two_le)]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    [IsDomain (Y1EllRatFunctionField hL hℓ.out.two_le ⊗[ℚ] AlgebraicClosure ℚ)]
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)) :
    let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
    let hE_alg := isFunctionFieldConstExt (K := AlgebraicClosure ℚ)
      (isFunctionField_y1EllRatFunctionField hL hℓ.out hcop)
    let ι₁Ω := y1HeckeComap₁Ω L ℓ hL hℓ.out hcop
    let ι₂Ω := y1HeckeComap₂Ω L ℓ hL hℓ.out hcop
    let _ : FiniteDimensional ι₁Ω.fieldRange _ :=
      finiteDimensional_y1HeckeComap₁Ω L ℓ hL hℓ.out hcop
    let _ : FiniteDimensional ι₂Ω.fieldRange _ :=
      finiteDimensional_y1HeckeComap₂Ω L ℓ hL hℓ.out hcop
    let u_ℓ : (ZMod L)ˣ := ZMod.unitOfCoprime ℓ hcop
    ∀ x : (Divisor.degreeClass hFΩ).ker,
      redPicZero L ℓ h4 hℓL Q hFΩ hFk (spanPicZeroEnd hFΩ hE_alg ι₁Ω ι₂Ω x) =
        y1VerPicEnd L ℓ h4 Q hFk (redPicZero L ℓ h4 hℓL Q hFΩ hFk x) +
          y1FrobPicEnd L ℓ h4 Q hFk
            (degreeZeroClassGroupEquivOfAlgEquiv hFk hFk
              (localDiamondFuncAut (ResidueFieldAt Q) L h4 u_ℓ⁻¹)
              (redPicZero L ℓ h4 hℓL Q hFΩ hFk x)) := by
  intro hFΩ hE_alg ι₁Ω ι₂Ω _ _ u_ℓ x
  let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
  let _ : Algebra (ZMod ℓ) kQ := ZMod.algebra kQ ℓ
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) Ω
  let E_alg := FractionRing (Y1EllRatFunctionField hL hℓ.out.two_le ⊗[ℚ] Ω)
  let FΩ := ModularCurveReduction.Y1FunctionField Ω L
  let _ : Algebra FΩ E_alg := ι₁Ω.toAlgebra
  let _ : Module.Free FΩ E_alg := Module.Free.of_divisionRing FΩ E_alg
  let _ : FiniteDimensional FΩ E_alg := finiteDimensional_toAlgebra_of_fieldRange ι₁Ω rfl
  refine redPicZero_heckeSpan₁₂_ofThreeCharPolys L ℓ hL h4 hℓL hcop Q hFk hE_alg ι₁Ω ι₂Ω rfl ?_
    (fun c_a c_b ↦ y1Hecke_charpoly_map_and_deg L ℓ hL h4 hℓL hcop rfl c_a c_b) x
  let _ := isDomain_y1CoordRing_zmod L ℓ h4 hℓL
  let F₀ := Y1RatFunctionField L; let E₀ := Y1EllRatFunctionField hL hℓ.out.two_le
  let _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ.out hcop
  let _ : Algebra F₀ E₀ := (y1RatHeckeComap₁ hL hℓ.out hcop).toAlgebra
  let _ : FiniteDimensional F₀ E₀ := finiteDimensional_y1EllRat_over_rat hL hℓ.out hcop
  let _ : Module.Free F₀ E₀ := Module.Free.of_divisionRing F₀ E₀
  exact (finrank_constExt_comp_algEquiv (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
    (isFunctionField_y1EllRatFunctionField hL hℓ.out hcop)
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ.out hcop)
    (y1RatHeckeComap₁ hL hℓ.out hcop) rfl (y1RatTensorAlgClosureEquiv L hL)
    ι₁Ω (y1HeckeComap₁Ω_eq L ℓ hL hℓ.out hcop)).trans
    (charPolyHecke_tateLinComb_mod_ell L ℓ hL hℓL 1 0).1

end TensorHeckeBridge

end PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure
