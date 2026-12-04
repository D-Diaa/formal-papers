module

public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing

import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Mod-Two Reduction of the Integral Singular Cohomology Ring

This module constructs the degreewise mod-$2$ reduction homomorphism
$H^n(X; \mathbb{Z}) \longrightarrow H^n(X; \mathbb{Z}/2\mathbb{Z})$ induced on singular cochains by
the canonical ring homomorphism $\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$, upgrades it to a graded
ring homomorphism $H^*(X; \mathbb{Z}) \longrightarrow H^*(X; \mathbb{Z}/2\mathbb{Z})$, and provides
a Kronecker-pairing criterion guaranteeing nonvanishing of mod-$2$ reductions.

## Main declarations

- `TauCeti.singularCohomologyModTwo`: additive homomorphism `Hⁿ(X; ℤ) →+ Hⁿ(X; ℤ/2ℤ)` induced by
  reducing cochain values modulo `2`, with `singularCohomologyModTwo_one` and
  `singularCohomologyModTwo_cup`.
- `TauCeti.singularCohomologyModTwoRingHom`: graded ring homomorphism
  `X.SingularCohomologyRing ℤ →+* X.ModTwoCohomologyRing`, with
  `singularCohomologyModTwoRingHom_def` and `singularCohomologyModTwoRingHom_of`.
- `TauCeti.singularKronecker_modTwoReduction_ne_zero`: any integral cohomology class pairing to `1`
  with an integral singular homology class has nonzero mod-`2` reduction.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Simplicial
open scoped DirectSum

namespace TauCeti

local instance : MonoidalLinear ℤ (ModuleCat.{0} ℤ) where
  whiskerLeft_smul X _ _ r f := whiskerLeft_zsmul r X f
  smul_whiskerRight r _ _ f X := zsmul_whiskerRight r f X

/-- Local `ℤ`-linear structure on `ModuleCat.{0} ℤ` for mod-2 cohomology reduction. -/
local instance (priority := high) instLinearIntModuleCatPaperLib :
    Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear

section ModTwoReduction

private def reduceModTwoCochainFun (X : TopCat.{0}) (n : ℕ) :
    (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).X n →+
      (X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
        (ModuleCat.of (ZMod 2) (ZMod 2))).X n where
  toFun φ :=
    (cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) (TopCat.toSSet.obj X) n).symm
      (fun s ↦ (cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj X) n φ s : ZMod 2))
  map_zero' := by
    apply (cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (TopCat.toSSet.obj X) n).injective
    rw [LinearEquiv.apply_symm_apply]
    erw [map_zero, map_zero]
    funext s
    simp
  map_add' φ ψ := by
    apply (cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (TopCat.toSSet.obj X) n).injective
    rw [LinearEquiv.apply_symm_apply]
    erw [map_add, map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    funext s
    simp

private lemma reduceModTwoCochainFun_values (X : TopCat.{0}) (n : ℕ)
    (φ : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).X n)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) (TopCat.toSSet.obj X) n
        (reduceModTwoCochainFun X n φ) s =
      (cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj X) n φ s : ZMod 2) := by
  change (cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) (TopCat.toSSet.obj X) n)
      ((cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (TopCat.toSSet.obj X) n).symm _) s = _
  rw [LinearEquiv.apply_symm_apply]

private lemma reduceModTwoCochainFun_d (X : TopCat.{0}) (n : ℕ)
    (φ : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).X n) :
    reduceModTwoCochainFun X (n + 1)
        ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).d n (n + 1) φ) =
      (X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
        (ModuleCat.of (ZMod 2) (ZMod 2))).d n (n + 1) (reduceModTwoCochainFun X n φ) := by
  apply (cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
    (TopCat.toSSet.obj X) (n + 1)).injective
  funext s
  rw [reduceModTwoCochainFun_values]
  erw [cochainValuesEquiv_linearYonedaObj_d ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj X) n φ s,
    cochainValuesEquiv_linearYonedaObj_d (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (TopCat.toSSet.obj X) n (reduceModTwoCochainFun X n φ) s]
  simp only [zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    reduceModTwoCochainFun_values]

private def reduceModTwoCycle (X : TopCat.{0}) (n : ℕ)
    (φ : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).cycles n) :
    (X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2))).cycles n :=
  let C1 := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
  let C2 := X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2))
  C2.moduleCatCyclesMk (reduceModTwoCochainFun X n (C1.iCycles n φ)) (n + 1) (by simp)
    (by rw [← reduceModTwoCochainFun_d, C1.moduleCat_d_iCycles_apply, map_zero])

private lemma reduceModTwoCycle_add (X : TopCat.{0}) (n : ℕ)
    (φ ψ : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).cycles n) :
    reduceModTwoCycle X n (φ + ψ) = reduceModTwoCycle X n φ + reduceModTwoCycle X n ψ := by
  apply (X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2))).moduleCat_iCycles_injective
  simp only [reduceModTwoCycle, HomologicalComplex.iCycles_moduleCatCyclesMk, map_add]

private lemma reduceModTwoCycle_homology_eq_zero (X : TopCat.{0}) (n : ℕ)
    (φ : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).cycles n)
    (hφ : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).homologyπ n φ =
      0) :
    (X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2))).homologyπ n (reduceModTwoCycle X n φ) = 0 := by
  let C1 := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
  let C2 := X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2))
  cases n with
  | zero =>
    have h0 : φ = 0 := C1.moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) φ hφ
    subst h0
    have hz : reduceModTwoCycle X 0 0 = 0 := by
      apply (X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
        (ModuleCat.of (ZMod 2) (ZMod 2))).moduleCat_iCycles_injective
      simp only [reduceModTwoCycle, HomologicalComplex.iCycles_moduleCatCyclesMk, map_zero]
    rw [hz, map_zero]
  | succ m =>
    obtain ⟨ψ, hψ⟩ := (C1.moduleCat_homologyπ_eq_zero_iff (m := m) (by simp) φ).1 hφ
    have hψd : C1.d m (m + 1) ψ = C1.iCycles (m + 1) φ := by
      rw [← C1.moduleCat_iCycles_toCycles_apply, hψ]
    refine (C2.moduleCat_homologyπ_eq_zero_iff (m := m) (by simp) _).2
      ⟨reduceModTwoCochainFun X m ψ, ?_⟩
    apply C2.moduleCat_iCycles_injective
    rw [C2.moduleCat_iCycles_toCycles_apply, reduceModTwoCycle,
      HomologicalComplex.iCycles_moduleCatCyclesMk, ← hψd, reduceModTwoCochainFun_d]

/-- Degree-`n` mod-`2` reduction `Hⁿ(X; ℤ) →+ Hⁿ(X; ℤ/2ℤ)` induced on singular cocycles by
`ℤ →+* ZMod 2`. -/
def singularCohomologyModTwo (X : TopCat.{0}) (n : ℕ) :
    X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n →+ X.modTwoCohomology n where
  toFun x :=
    let C1 := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
    let C2 := X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2))
    C2.homologyπ n (reduceModTwoCycle X n (C1.moduleCat_homologyπ_surjective n x).choose)
  map_zero' := by
    let C1 := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
    exact reduceModTwoCycle_homology_eq_zero X n _
      (C1.moduleCat_homologyπ_surjective n 0).choose_spec
  map_add' x y := by
    let C1 := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
    let C2 := X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2))
    let φxy := (C1.moduleCat_homologyπ_surjective n (x + y)).choose
    let φx := (C1.moduleCat_homologyπ_surjective n x).choose
    let φy := (C1.moduleCat_homologyπ_surjective n y).choose
    have hdiff : C1.homologyπ n (φxy - (φx + φy)) = 0 := by
      rw [map_sub, map_add, (C1.moduleCat_homologyπ_surjective n (x + y)).choose_spec,
        (C1.moduleCat_homologyπ_surjective n x).choose_spec,
        (C1.moduleCat_homologyπ_surjective n y).choose_spec, sub_self]
    have h0 := reduceModTwoCycle_homology_eq_zero X n (φxy - (φx + φy)) hdiff
    have hsub : reduceModTwoCycle X n φxy =
        reduceModTwoCycle X n (φxy - (φx + φy)) +
          (reduceModTwoCycle X n φx + reduceModTwoCycle X n φy) := by
      rw [← reduceModTwoCycle_add, ← reduceModTwoCycle_add, sub_add_cancel]
    change C2.homologyπ n (reduceModTwoCycle X n φxy) =
      C2.homologyπ n (reduceModTwoCycle X n φx) + C2.homologyπ n (reduceModTwoCycle X n φy)
    rw [hsub, map_add, h0, zero_add, map_add]

private lemma singularCohomologyModTwo_homologyπ (X : TopCat.{0}) (n : ℕ)
    (φ : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).cycles n) :
    singularCohomologyModTwo X n
        ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).homologyπ n φ) =
      (X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
        (ModuleCat.of (ZMod 2) (ZMod 2))).homologyπ n (reduceModTwoCycle X n φ) := by
  let C1 := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
  let C2 := X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2))
  let φ' := (C1.moduleCat_homologyπ_surjective n (C1.homologyπ n φ)).choose
  have hdiff : C1.homologyπ n (φ' - φ) = 0 := by
    rw [map_sub, (C1.moduleCat_homologyπ_surjective n (C1.homologyπ n φ)).choose_spec, sub_self]
  have h0 := reduceModTwoCycle_homology_eq_zero X n (φ' - φ) hdiff
  have hsub : reduceModTwoCycle X n φ' =
      reduceModTwoCycle X n (φ' - φ) + reduceModTwoCycle X n φ := by
    rw [← reduceModTwoCycle_add, sub_add_cancel]
  change C2.homologyπ n (reduceModTwoCycle X n φ') = C2.homologyπ n (reduceModTwoCycle X n φ)
  rw [hsub, map_add, h0, zero_add]

/-- Mod-`2` reduction sends the integral cohomology unit `1 ∈ H⁰(X; ℤ)` to `1 ∈ H⁰(X; ℤ/2ℤ)`. -/
@[simp]
theorem singularCohomologyModTwo_one (X : TopCat.{0}) :
    singularCohomologyModTwo X 0 (X.singularCohomologyOne ℤ) =
      X.singularCohomologyOne (ZMod 2) := by
  rw [TopCat.singularCohomologyOne_def, TopCat.singularCohomologyOne_def]
  erw [singularCohomologyModTwo_homologyπ]
  congr 1
  apply (X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2))).moduleCat_iCycles_injective
  dsimp only [reduceModTwoCycle]
  erw [HomologicalComplex.iCycles_moduleCatCyclesMk,
    TopCat.iCycles_constSingularCocycle, TopCat.iCycles_constSingularCocycle]
  apply (cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
    (TopCat.toSSet.obj X) 0).injective
  funext s
  erw [reduceModTwoCochainFun_values, cochainValuesEquiv_apply, cochainValuesEquiv_apply,
    ← ModuleCat.comp_apply, SSet.ιChainComplex_constCochain,
    ← ModuleCat.comp_apply, SSet.ιChainComplex_constCochain]
  rfl

/-- Mod-`2` reduction preserves Alexander–Whitney cup products. -/
theorem singularCohomologyModTwo_cup (X : TopCat.{0}) (p q : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) p)
    (b : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) q) :
    singularCohomologyModTwo X (p + q)
        (X.singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom
          p q (p + q) rfl a b) =
      X.singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q (p + q) rfl
        (singularCohomologyModTwo X p a) (singularCohomologyModTwo X q b) := by
  let C1 := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
  let C2 := X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2))
  obtain ⟨φ, rfl⟩ := C1.moduleCat_homologyπ_surjective p a
  obtain ⟨ψ, rfl⟩ := C1.moduleCat_homologyπ_surjective q b
  erw [TopCat.singularCup_homologyπ X ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
    (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom p q (p + q) rfl φ ψ]
  erw [singularCohomologyModTwo_homologyπ, singularCohomologyModTwo_homologyπ,
    singularCohomologyModTwo_homologyπ]
  erw [TopCat.singularCup_homologyπ X (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
    (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q (p + q) rfl
    (reduceModTwoCycle X p φ) (reduceModTwoCycle X q ψ)]
  congr 1
  apply C2.moduleCat_iCycles_injective
  dsimp only [reduceModTwoCycle]
  erw [HomologicalComplex.iCycles_moduleCatCyclesMk, TauCeti.ChainComplex.iCycles_cupCycles,
    TauCeti.ChainComplex.iCycles_cupCycles]
  apply (cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
    (TopCat.toSSet.obj X) (p + q)).injective
  funext s
  erw [reduceModTwoCochainFun_values, cochainValuesEquiv_apply, cochainValuesEquiv_apply]
  have hL := ConcreteCategory.congr_hom
    (X.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ℤ)
      (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom p q (p + q) rfl
      (C1.iCycles p φ) (C1.iCycles q ψ) s) (1 : ℤ)
  have hR := ConcreteCategory.congr_hom
    (X.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ZMod 2)
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q (p + q) rfl
      (C2.iCycles p (reduceModTwoCycle X p φ)) (C2.iCycles q (reduceModTwoCycle X q ψ)) s)
      (1 : ZMod 2)
  conv_lhs => arg 1; erw [hL]
  conv_rhs => erw [hR]
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul]
  erw [← cochainValuesEquiv_apply ℤ (ModuleCat.of ℤ ℤ),
    ← cochainValuesEquiv_apply (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)),
    ← cochainValuesEquiv_apply ℤ (ModuleCat.of ℤ ℤ),
    ← cochainValuesEquiv_apply (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))]
  dsimp only [reduceModTwoCycle]
  erw [HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk,
    reduceModTwoCochainFun_values, reduceModTwoCochainFun_values]
  rw [Int.cast_mul]

/-- The mod-`2` reduction ring homomorphism `H^*(X; ℤ) →+* H^*(X; ℤ/2ℤ)` induced by
`ℤ →+* ZMod 2` on singular cochain values. -/
def singularCohomologyModTwoRingHom (X : TopCat.{0}) :
    X.SingularCohomologyRing ℤ →+* X.ModTwoCohomologyRing :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.lof (ZMod 2) ℕ X.modTwoCohomology n).toAddMonoidHom.comp
      (singularCohomologyModTwo X n))
    (by
      change DirectSum.of X.modTwoCohomology 0
          (singularCohomologyModTwo X 0 (X.singularCohomologyOne ℤ)) =
        DirectSum.of X.modTwoCohomology 0 (X.singularCohomologyOne (ZMod 2))
      rw [singularCohomologyModTwo_one])
    (fun {p q} a b ↦ by
      change DirectSum.of X.modTwoCohomology (p + q)
          (singularCohomologyModTwo X (p + q)
            (X.singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
              (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom p q (p + q) rfl a b)) =
        DirectSum.of X.modTwoCohomology p (singularCohomologyModTwo X p a) *
          DirectSum.of X.modTwoCohomology q (singularCohomologyModTwo X q b)
      rw [singularCohomologyModTwo_cup, TopCat.modTwoCohomologyRing_of_mul_of])

/-- Definitional unfolding of `TauCeti.singularCohomologyModTwoRingHom`. -/
theorem singularCohomologyModTwoRingHom_def (X : TopCat.{0}) :
    singularCohomologyModTwoRingHom X =
      DirectSum.toSemiring
        (fun n ↦ (DirectSum.lof (ZMod 2) ℕ X.modTwoCohomology n).toAddMonoidHom.comp
          (singularCohomologyModTwo X n))
        (by
          change DirectSum.of X.modTwoCohomology 0
              (singularCohomologyModTwo X 0 (X.singularCohomologyOne ℤ)) =
            DirectSum.of X.modTwoCohomology 0 (X.singularCohomologyOne (ZMod 2))
          rw [singularCohomologyModTwo_one])
        (fun {p q} a b ↦ by
          change DirectSum.of X.modTwoCohomology (p + q)
              (singularCohomologyModTwo X (p + q)
                (X.singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
                  (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom p q (p + q) rfl a b)) =
            DirectSum.of X.modTwoCohomology p (singularCohomologyModTwo X p a) *
              DirectSum.of X.modTwoCohomology q (singularCohomologyModTwo X q b)
          rw [singularCohomologyModTwo_cup, TopCat.modTwoCohomologyRing_of_mul_of]) := by
  rw [singularCohomologyModTwoRingHom]

/-- Evaluation of `singularCohomologyModTwoRingHom X` on a homogeneous class
`DirectSum.of _ n a`. -/
@[simp]
theorem singularCohomologyModTwoRingHom_of (X : TopCat.{0}) (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n) :
    singularCohomologyModTwoRingHom X
        (DirectSum.of (fun m ↦
          (X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m : Type)) n a) =
      DirectSum.of X.modTwoCohomology n (singularCohomologyModTwo X n a) :=
  DirectSum.toSemiring_of
    (fun m ↦ (DirectSum.lof (ZMod 2) ℕ X.modTwoCohomology m).toAddMonoidHom.comp
      (singularCohomologyModTwo X m)) _ _ n a

/-- If an integral singular cohomology class `a ∈ Hⁿ(X; ℤ)` pairs to `1` with some integral
singular homology class `z ∈ Hₙ(X; ℤ)`, then its mod-`2` reduction in `Hⁿ(X; ℤ/2ℤ)` is nonzero. -/
theorem singularKronecker_modTwoReduction_ne_zero (X : TopCat.{0}) (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X)
    (hz : X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ n a z = 1) :
    singularCohomologyModTwo X n a ≠ 0 := by
  intro ha0
  let C1 := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
  let C2 := X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2))
  let D1 := (TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)
  let D2 := (TopCat.toSSet.obj X).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))
  obtain ⟨φ, rfl⟩ := C1.moduleCat_homologyπ_surjective n a
  obtain ⟨c, rfl⟩ := D1.moduleCat_homologyπ_surjective n z
  have h1 : (C1.iCycles n φ).hom (D1.iCycles n c) = 1 := by
    have hk := ConcreteCategory.congr_hom (X.singularKronecker_homologyπ ℤ n φ) c
    erw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hk
    exact hk.symm.trans hz
  let castChain : ∀ m, D1.X m →+ D2.X m := fun m ↦
    ((TopCat.toSSet.obj X).chainsLinearEquivFinsupp (ZMod 2) m).symm.toAddEquiv.toAddMonoidHom.comp
      ((Finsupp.mapRange.addMonoidHom (Int.castRingHom (ZMod 2)).toAddMonoidHom).comp
        ((TopCat.toSSet.obj X).chainsLinearEquivFinsupp ℤ m).toAddEquiv.toAddMonoidHom)
  have hcast_single : ∀ (m : ℕ) (s : (TopCat.toSSet.obj X) _⦋m⦌) (k : ℤ),
      castChain m ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s k) =
        (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of (ZMod 2) (ZMod 2)) s (k : ZMod 2) :=
    fun m s k ↦ by
      dsimp only [castChain, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
        LinearEquiv.coe_toAddEquiv]
      erw [SSet.chainsLinearEquivFinsupp_ιChainComplex]
      rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
      simp [SSet.chainsLinearEquivFinsupp_symm_single]
  have hcast_eval : ∀ (m : ℕ) (χ : C1.X m) (d₀ : D1.X m),
      (reduceModTwoCochainFun X m χ).hom (castChain m d₀) = ((χ.hom d₀ : ℤ) : ZMod 2) := by
    intro m χ d₀
    let g := (TopCat.toSSet.obj X).chainsLinearEquivFinsupp ℤ m d₀
    have hd₀ : d₀ = ((TopCat.toSSet.obj X).chainsLinearEquivFinsupp ℤ m).symm g := by
      simp [g]
    rw [hd₀]
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add u v ihu ihv => simp only [map_add, ihu, ihv, Int.cast_add]
    | single s k =>
      rw [SSet.chainsLinearEquivFinsupp_symm_single, hcast_single]
      have hl : (reduceModTwoCochainFun X m χ).hom
          ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of (ZMod 2) (ZMod 2)) s
            (k : ZMod 2)) =
          (k : ZMod 2) * cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
            (TopCat.toSSet.obj X) m (reduceModTwoCochainFun X m χ) s := by
        rw [← (cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
          (TopCat.toSSet.obj X) m).symm_apply_apply (reduceModTwoCochainFun X m χ),
          cochainValuesEquiv_symm_apply, LinearEquiv.apply_symm_apply, smul_eq_mul]
      have hr : χ.hom ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s k) =
          k * cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj X) m χ s := by
        rw [← (cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj X) m).symm_apply_apply χ,
          cochainValuesEquiv_symm_apply, LinearEquiv.apply_symm_apply, smul_eq_mul]
      rw [hl, reduceModTwoCochainFun_values, hr, Int.cast_mul]
  have hcast_d : ∀ (m : ℕ) (d₀ : D1.X (m + 1)),
      D2.d (m + 1) m (castChain (m + 1) d₀) = castChain m (D1.d (m + 1) m d₀) := by
    intro m d₀
    let g := (TopCat.toSSet.obj X).chainsLinearEquivFinsupp ℤ (m + 1) d₀
    have hd₀ : d₀ = ((TopCat.toSSet.obj X).chainsLinearEquivFinsupp ℤ (m + 1)).symm g := by
      simp [g]
    rw [hd₀]
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add u v ihu ihv => simp only [map_add, ihu, ihv]
    | single s k =>
      rw [SSet.chainsLinearEquivFinsupp_symm_single, hcast_single]
      have hk1 : (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of (ZMod 2) (ZMod 2)) s
          (k : ZMod 2) =
          (k : ZMod 2) • (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of (ZMod 2) (ZMod 2)) s
            1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      have hk2 : (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s k =
          k • (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s 1 := by
        erw [← map_zsmul]
        congr 1
        simp
      rw [hk1, hk2, map_smul, map_zsmul, map_zsmul, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
        SSet.ιChainComplex_d, SSet.ιChainComplex_d]
      simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sum]
      rw [← Int.cast_smul_eq_zsmul (ZMod 2), Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs1 : ((((-1 : ℤ) ^ i.val : ℤ) • (TopCat.toSSet.obj X).ιChainComplex
          (R := ModuleCat.of (ZMod 2) (ZMod 2)) ((TopCat.toSSet.obj X).δ i s) 1) : D2.X m) =
          (((-1 : ℤ) ^ i.val : ℤ) : ZMod 2) • (TopCat.toSSet.obj X).ιChainComplex
            (R := ModuleCat.of (ZMod 2) (ZMod 2)) ((TopCat.toSSet.obj X).δ i s) 1 := by
        rw [← Int.cast_smul_eq_zsmul (ZMod 2)]
      have hs2 : ((((-1 : ℤ) ^ i.val : ℤ) • ModuleCat.Hom.hom
          ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ)
            ((TopCat.toSSet.obj X).δ i s))) (1 : ℤ)) =
          ((-1 : ℤ) ^ i.val : ℤ) • ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ)
            ((TopCat.toSSet.obj X).δ i s) (1 : ℤ)) :=
        rfl
      rw [hs1, smul_smul, ← map_smul, smul_eq_mul, mul_one, hs2, map_zsmul, hcast_single,
        ← Int.cast_smul_eq_zsmul (ZMod 2), smul_smul, ← map_smul, smul_eq_mul]
      congr 1
      simp
  rw [singularCohomologyModTwo_homologyπ] at ha0
  have hzero : ((C1.iCycles n φ).hom (D1.iCycles n c) : ZMod 2) = 0 := by
    rw [← hcast_eval n (C1.iCycles n φ) (D1.iCycles n c)]
    cases n with
    | zero =>
      have hφ0 : reduceModTwoCycle X 0 φ = 0 :=
        C2.moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) _ ha0
      have hcycle0 : reduceModTwoCochainFun X 0 (C1.iCycles 0 φ) = 0 := by
        have h' := congrArg (C2.iCycles 0) hφ0
        dsimp only [C2, reduceModTwoCycle] at h'
        rwa [HomologicalComplex.iCycles_moduleCatCyclesMk, map_zero] at h'
      rw [hcycle0]
      have h0m : (0 : C2.X 0).hom = 0 := rfl
      rw [h0m, LinearMap.zero_apply]
    | succ m =>
      obtain ⟨ψ, hψ⟩ := (C2.moduleCat_homologyπ_eq_zero_iff (m := m) (by simp) _).1 ha0
      have hψd : C2.d m (m + 1) ψ = C2.iCycles (m + 1) (reduceModTwoCycle X (m + 1) φ) := by
        rw [← C2.moduleCat_iCycles_toCycles_apply, hψ]
      dsimp only [reduceModTwoCycle] at hψd
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk] at hψd
      rw [← hψd]
      erw [TauCeti.ChainComplex.linearYonedaObj_d_apply, ModuleCat.comp_apply]
      rw [hcast_d m (D1.iCycles (m + 1) c), D1.moduleCat_d_iCycles_apply, map_zero, map_zero]
  rw [h1] at hzero
  exact one_ne_zero hzero

end ModTwoReduction

end TauCeti
