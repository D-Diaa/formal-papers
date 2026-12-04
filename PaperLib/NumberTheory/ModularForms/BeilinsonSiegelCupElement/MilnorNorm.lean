/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.MilnorExactSequence
public import PaperLib.RingTheory.DiscreteValuationRing.EquicharacteristicCompletion
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Norm.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.RingTheory.Polynomial.Factors
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Bass–Tate Polynomial Norms, Weil Reciprocity, and Finite-Extension $K_2$ Norms

This module constructs the Bass–Tate polynomial transfer homomorphism
`PaperLib.MilnorK.milnorPolyNorm` via Milnor's splitting isomorphism
`PaperLib.MilnorK.ratFuncMilnorSplitEquiv` and the tame residue at $\infty$, proves general-degree
Weil reciprocity `PaperLib.MilnorK.ratFunc_weilReciprocity`, derives the projection formula and
degree-$0$/degree-$1$ identifications with `Algebra.norm`, builds the finite-separable $K_2$ norm
`PaperLib.MilnorK.milnorK2Norm`, and establishes equicharacteristic DVR tame-symbol compatibility
via `IsDiscreteValuationRing.rationalAdicJet` under standard Lean axioms.

## Main definitions

* `PaperLib.MilnorK.milnorPolyNorm`: Bass–Tate polynomial transfer homomorphism
  $N_{\kappa(p)/F} : K_n^{\mathrm{M}}(\mathrm{AdjoinRoot}\; p) \to_+ K_n^{\mathrm{M}}(F)$.
* `PaperLib.MilnorK.milnorSimpleNorm`, `PaperLib.MilnorK.milnorK2Norm`: Milnor norm for simple
  extensions and Kato's $K_2$ norm $N_{L/K} : K_2^{\mathrm{M}}(L) \to_+ K_2^{\mathrm{M}}(K)$ for
  finite separable extensions.

## Main results

* `PaperLib.MilnorK.ratFunc_weilReciprocity`, `PaperLib.MilnorK.ratFunc_weilReciprocity_two`:
  general-degree and classical degree-$2$ Weil reciprocity over $F(X)$.
* `PaperLib.MilnorK.milnorPolyNorm_mulLeft_algebraMap`,
  `PaperLib.MilnorK.milnorPolyNorm_mulRight_algebraMap`, `PaperLib.MilnorK.milnorPolyNorm_zero`,
  `PaperLib.MilnorK.milnorPolyNorm_one_symbol₁`: projection formulas and degree-$0$/degree-$1$
  identifications with `Algebra.norm`.
* `PaperLib.MilnorK.milnorK2Norm_symbol₂_algebraMap_left`,
  `PaperLib.MilnorK.milnorK2Norm_symbol₂_algebraMap_right`: projection formulas for
  `PaperLib.MilnorK.milnorK2Norm`.
* `PaperLib.MilnorK.rationalAdicJet_isLocalHom`, `PaperLib.MilnorK.dvrTame_adicCompletion`,
  `PaperLib.MilnorK.dvrTame_milnorSimpleNorm_unit_uniformizer`: equicharacteristic DVR
  tame-symbol compatibility via formal Taylor jets and unit-uniformizer norm residue formula.

## References

* [H. Bass and J. Tate, *The Milnor ring of a global field*][bass-tate1973] (1973), Lecture Notes
  in Math. 342, Springer, 349--446.
* [J. Milnor, *Algebraic $K$-theory and quadratic forms*][milnor1970] (1970), Invent. Math. 9,
  318--344.
* [P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*][gille-szamuely2017]
  (2017), 2nd ed., Cambridge Stud. Adv. Math. 165, Cambridge Univ. Press, Ch. 7.
-/

public section

open scoped DirectSum Polynomial

namespace PaperLib.MilnorK

open _root_.MilnorKTheory

section PolyNorm

private noncomputable def polyEmb {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (n : ℕ) :
    MilnorKGroup (AdjoinRoot p) n →+ MilnorKGroup (RatFunc F) (n + 1) :=
  let : DecidableEq {q : F[X] // q.Monic ∧ Irreducible q} := Classical.decEq _
  (ratFuncMilnorSplitEquiv F n).symm.toAddMonoidHom.comp
    ((AddMonoidHom.inr (MilnorKGroup F (n + 1))
        (⨁ q : {q : F[X] // q.Monic ∧ Irreducible q}, MilnorKGroup (AdjoinRoot q.1) n)).comp
      (DirectSum.of (fun q : {q : F[X] // q.Monic ∧ Irreducible q} ↦
        MilnorKGroup (AdjoinRoot q.1) n) ⟨p, hp, hq⟩))

private theorem ratFuncInftySpec_polyEmb {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (n : ℕ) (y : MilnorKGroup (AdjoinRoot p) n) :
    ratFuncInftySpec F (n + 1) (polyEmb hp hq n y) = 0 := by
  let : DecidableEq {q : F[X] // q.Monic ∧ Irreducible q} := Classical.decEq _
  have h := congrArg Prod.fst
    ((ratFuncMilnorSplitEquiv F n).apply_symm_apply
      (0, DirectSum.of (fun q : {q : F[X] // q.Monic ∧ Irreducible q} ↦
        MilnorKGroup (AdjoinRoot q.1) n) ⟨p, hp, hq⟩ y))
  rw [ratFuncMilnorSplitEquiv_apply] at h
  exact h

private theorem ratFuncTameSum_polyEmb {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (n : ℕ) (y : MilnorKGroup (AdjoinRoot p) n) :
    ratFuncTameSum F n (polyEmb hp hq n y) =
      have : DecidableEq {q : F[X] // q.Monic ∧ Irreducible q} := Classical.decEq _
      DirectSum.of (fun q : {q : F[X] // q.Monic ∧ Irreducible q} ↦
        MilnorKGroup (AdjoinRoot q.1) n) ⟨p, hp, hq⟩ y := by
  let : DecidableEq {q : F[X] // q.Monic ∧ Irreducible q} := Classical.decEq _
  have h := congrArg Prod.snd
    ((ratFuncMilnorSplitEquiv F n).apply_symm_apply
      (0, DirectSum.of (fun q : {q : F[X] // q.Monic ∧ Irreducible q} ↦
        MilnorKGroup (AdjoinRoot q.1) n) ⟨p, hp, hq⟩ y))
  rw [ratFuncMilnorSplitEquiv_apply] at h
  exact h

private theorem ratFuncTame_polyEmb_self {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (n : ℕ) (y : MilnorKGroup (AdjoinRoot p) n) :
    ratFuncTame hq n (polyEmb hp hq n y) = y := by
  have h := congrArg (fun d ↦ d ⟨p, hp, hq⟩) (ratFuncTameSum_polyEmb hp hq n y)
  rw [ratFuncTameSum_apply] at h
  simpa [DirectSum.of_apply] using h

private theorem ratFuncTame_polyEmb_ne {F : Type*} [Field F] {p q : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (hqm : q.Monic) (hqi : Irreducible q) (hne : q ≠ p) (n : ℕ)
    (y : MilnorKGroup (AdjoinRoot p) n) :
    ratFuncTame hqi n (polyEmb hp hq n y) = 0 := by
  have h := congrArg (fun d ↦ d ⟨q, hqm, hqi⟩) (ratFuncTameSum_polyEmb hp hq n y)
  rw [ratFuncTameSum_apply] at h
  have hne' : (⟨p, hp, hq⟩ : {r : F[X] // r.Monic ∧ Irreducible r}) ≠ ⟨q, hqm, hqi⟩ :=
    fun h' ↦ hne (congrArg Subtype.val h').symm
  simpa [DirectSum.of_apply, hne'] using h

/-- **Bass–Tate polynomial transfer homomorphism**
$N_{\kappa(p)/F} : K_n^{\mathrm{M}}(\mathrm{AdjoinRoot}\; p) \to_+ K_n^{\mathrm{M}}(F)$
for a monic irreducible polynomial $p \in F[X]$, defined via Milnor's canonical splitting at
$\infty$ and the tame residue $-\partial_\infty$. -/
noncomputable def milnorPolyNorm {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (n : ℕ) :
    MilnorKGroup (AdjoinRoot p) n →+ MilnorKGroup F n :=
  -(ratFuncInftyTame F n).comp (polyEmb hp hq n)

/-- Unfolding lemma for `PaperLib.MilnorK.milnorPolyNorm`. -/
theorem milnorPolyNorm_def {F : Type*} [Field F] {p : F[X]} (hp : p.Monic) (hq : Irreducible p)
    (n : ℕ) (y : MilnorKGroup (AdjoinRoot p) n) :
    milnorPolyNorm hp hq n y =
      -ratFuncInftyTame F n
        ((ratFuncMilnorSplitEquiv F n).symm
          (0, have : DecidableEq {q : F[X] // q.Monic ∧ Irreducible q} := Classical.decEq _
              DirectSum.of (fun q : {q : F[X] // q.Monic ∧ Irreducible q} ↦
                MilnorKGroup (AdjoinRoot q.1) n) ⟨p, hp, hq⟩ y)) := by
  rfl

/-- **General-degree Weil reciprocity over $F(X)$**: for every $n \in \mathbb{N}$ and
$x \in K_{n+1}^{\mathrm{M}}(F(X))$,
$$\partial_\infty(x) + \sum_{\pi} N_{\kappa(\pi)/F}(\partial_\pi(x)) = 0 \quad
\text{in } K_n^{\mathrm{M}}(F).$$ -/
theorem ratFunc_weilReciprocity {F : Type*} [Field F] (n : ℕ)
    (x : MilnorKGroup (RatFunc F) (n + 1)) :
    ratFuncInftyTame F n x +
      ∑ᶠ p : {p : F[X] // p.Monic ∧ Irreducible p},
        milnorPolyNorm p.2.1 p.2.2 n (ratFuncTame p.2.2 n x) = 0 := by
  classical
  have hfin : ∑ᶠ p : {p : F[X] // p.Monic ∧ Irreducible p},
      milnorPolyNorm p.2.1 p.2.2 n (ratFuncTame p.2.2 n x) =
      ∑ p ∈ (ratFuncTameSum F n x).support,
        milnorPolyNorm p.2.1 p.2.2 n (ratFuncTame p.2.2 n x) := by
    refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
    rw [Function.mem_support, ne_eq] at hp
    rw [Finset.mem_coe, DFinsupp.mem_support_iff, ratFuncTameSum_apply]
    intro h0
    exact hp (by rw [h0, map_zero])
  rw [hfin]
  have hx_eq : x =
      MilnorKGroup.map (n + 1) (algebraMap F (RatFunc F)) (ratFuncInftySpec F (n + 1) x) +
        ∑ p ∈ (ratFuncTameSum F n x).support,
          polyEmb p.2.1 p.2.2 n (ratFuncTame p.2.2 n x) := by
    apply (ratFuncMilnorSplitEquiv F n).injective
    apply Prod.ext
    · simp only [ratFuncMilnorSplitEquiv_apply, map_add, map_sum, Prod.fst_add, Prod.fst_sum,
        ratFuncInftySpec_map_const, ratFuncInftySpec_polyEmb, Finset.sum_const_zero, add_zero]
    · simp only [ratFuncMilnorSplitEquiv_apply, map_add, map_sum, Prod.snd_add, Prod.snd_sum,
        ratFuncTameSum_map_const, ratFuncTameSum_polyEmb, zero_add]
      conv_lhs => rw [← DirectSum.sum_support_of (ratFuncTameSum F n x)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ratFuncTameSum_apply]
      ext q
      by_cases hpq : p = q <;> simp [DirectSum.of_apply, hpq]
  have hinf_eq : ratFuncInftyTame F n x =
      ∑ p ∈ (ratFuncTameSum F n x).support,
        ratFuncInftyTame F n (polyEmb p.2.1 p.2.2 n (ratFuncTame p.2.2 n x)) := by
    conv_lhs => rw [hx_eq, map_add, ratFuncInftyTame_map_const, zero_add, map_sum]
  rw [hinf_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  dsimp only [milnorPolyNorm, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply]
  exact add_neg_cancel _

private theorem ratFuncTame_mulLeft_unit {F : Type*} [Field F] {q : F[X]} (hqi : Irreducible q)
    (n : ℕ) (u : Fˣ) (z : MilnorKGroup (RatFunc F) (n + 1)) :
    ratFuncTame hqi (n + 1)
        (mulLeft (n + 1) (Units.map (algebraMap F (RatFunc F) : F →* RatFunc F) u) z) =
      mulLeft n (Units.map (AdjoinRoot.of q : F →* AdjoinRoot q) u) (ratFuncTame hqi n z) := by
  have hcomp : Units.map (algebraMap F (RatFunc F) : F →* RatFunc F) u =
      Units.map
        (algebraMap (TauCeti.Place.adicOfIrreducible hqi).integers (RatFunc F) :
          (TauCeti.Place.adicOfIrreducible hqi).integers →* RatFunc F)
        (Units.map
          (algebraMap F (TauCeti.Place.adicOfIrreducible hqi).integers :
            F →* (TauCeti.Place.adicOfIrreducible hqi).integers) u) :=
    Units.ext (IsScalarTower.algebraMap_apply F
      (TauCeti.Place.adicOfIrreducible hqi).integers (RatFunc F) u)
  rw [ratFuncTame_def, hcomp, dvrTame_mulLeft_unit, mulLeft_map, ← ratFuncTame_def]
  have hres : Units.map ((adjoinRootEquivResidueField hqi).symm.toRingHom :
        (TauCeti.Place.adicOfIrreducible hqi).ResidueField →* AdjoinRoot q)
      (Units.map (IsLocalRing.residue (TauCeti.Place.adicOfIrreducible hqi).integers : _ →* _)
        (Units.map (algebraMap F (TauCeti.Place.adicOfIrreducible hqi).integers :
          F →* (TauCeti.Place.adicOfIrreducible hqi).integers) u)) =
      Units.map (AdjoinRoot.of q : F →* AdjoinRoot q) u := by
    ext
    change ((adjoinRootEquivResidueField hqi).symm
      (IsLocalRing.residue (TauCeti.Place.adicOfIrreducible hqi).integers
        (algebraMap F (TauCeti.Place.adicOfIrreducible hqi).integers u)) : AdjoinRoot q) =
      AdjoinRoot.of q u
    rw [← IsLocalRing.ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F
        (TauCeti.Place.adicOfIrreducible hqi).integers
        (TauCeti.Place.adicOfIrreducible hqi).ResidueField,
      AlgEquiv.commutes]
    rfl
  rw [hres]

private theorem mulLeft_polyEmb {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (n : ℕ) (u : Fˣ) (y : MilnorKGroup (AdjoinRoot p) n) :
    polyEmb hp hq (n + 1) (mulLeft n (Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) u) y) =
      mulLeft (n + 1) (Units.map (algebraMap F (RatFunc F) : F →* RatFunc F) u)
        (polyEmb hp hq n y) := by
  classical
  apply (ratFuncMilnorSplitEquiv F (n + 1)).injective
  apply Prod.ext
  · rw [ratFuncMilnorSplitEquiv_apply, ratFuncMilnorSplitEquiv_apply]
    dsimp only
    rw [ratFuncInftySpec_polyEmb]
    symm
    have hcomp : Units.map (algebraMap F (RatFunc F) : F →* RatFunc F) u =
        Units.map (algebraMap (TauCeti.Place.infty F).integers (RatFunc F) :
            (TauCeti.Place.infty F).integers →* RatFunc F)
          (Units.map (algebraMap F (TauCeti.Place.infty F).integers :
            F →* (TauCeti.Place.infty F).integers) u) :=
      Units.ext (IsScalarTower.algebraMap_apply F (TauCeti.Place.infty F).integers (RatFunc F) u)
    rw [ratFuncInftySpec_def, hcomp, dvrSpec_mulLeft_unit, mulLeft_map]
    have h0 : dvrSpec (TauCeti.Place.infty F).integers (RatFunc F)
        ⟨(RatFunc.X : RatFunc F)⁻¹, invX_mem_inftyIntegers F⟩
        (invX_irreducible_inftyIntegers F) (n + 1) (polyEmb hp hq n y) = 0 := by
      have hspec := ratFuncInftySpec_polyEmb hp hq n y
      rw [ratFuncInftySpec_def] at hspec
      have hinj : Function.Injective
          (MilnorKGroup.map (n + 1)
            (TauCeti.Place.inftyResidueFieldEquiv F).symm.toRingHom) := by
        refine Function.LeftInverse.injective (g :=
          MilnorKGroup.map (n + 1) (TauCeti.Place.inftyResidueFieldEquiv F).toRingHom) fun z ↦ ?_
        rw [← AddMonoidHom.comp_apply, ← MilnorKGroup.map_comp]
        have heq : (TauCeti.Place.inftyResidueFieldEquiv F).toRingHom.comp
            (TauCeti.Place.inftyResidueFieldEquiv F).symm.toRingHom = RingHom.id _ := by
          ext c; simp
        rw [heq, MilnorKGroup.map_id, AddMonoidHom.id_apply]
      exact hinj (hspec.trans (map_zero _).symm)
    rw [h0, map_zero, map_zero]
  · rw [ratFuncMilnorSplitEquiv_apply, ratFuncMilnorSplitEquiv_apply]
    dsimp only
    ext ⟨q, hqm, hqi⟩
    rw [ratFuncTameSum_apply, ratFuncTameSum_apply, ratFuncTame_mulLeft_unit]
    by_cases hqp : q = p
    · subst hqp
      have : hqi = hq := Subsingleton.elim _ _
      subst this
      rw [ratFuncTame_polyEmb_self, ratFuncTame_polyEmb_self]
    · rw [ratFuncTame_polyEmb_ne hp hq hqm hqi hqp,
        ratFuncTame_polyEmb_ne hp hq hqm hqi hqp, map_zero]

/-- **Projection formula (left multiplication)**: for $u \in F^\times$ and
$y \in K_n^{\mathrm{M}}(\mathrm{AdjoinRoot}\; p)$,
$$N_{\kappa(p)/F}(\{u\} \cdot y) = \{u\} \cdot N_{\kappa(p)/F}(y).$$ -/
theorem milnorPolyNorm_mulLeft_algebraMap {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (n : ℕ) (u : Fˣ) (y : MilnorKGroup (AdjoinRoot p) n) :
    milnorPolyNorm hp hq (n + 1)
        (mulLeft n (Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) u) y) =
      mulLeft n u (milnorPolyNorm hp hq n y) := by
  rw [milnorPolyNorm_def, milnorPolyNorm_def]
  change -ratFuncInftyTame F (n + 1) (polyEmb hp hq (n + 1)
    (mulLeft n (Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) u) y)) =
    mulLeft n u (-ratFuncInftyTame F n (polyEmb hp hq n y))
  rw [mulLeft_polyEmb]
  have hcomp : Units.map (algebraMap F (RatFunc F) : F →* RatFunc F) u =
      Units.map (algebraMap (TauCeti.Place.infty F).integers (RatFunc F) :
          (TauCeti.Place.infty F).integers →* RatFunc F)
        (Units.map (algebraMap F (TauCeti.Place.infty F).integers :
          F →* (TauCeti.Place.infty F).integers) u) :=
    Units.ext (IsScalarTower.algebraMap_apply F (TauCeti.Place.infty F).integers (RatFunc F) u)
  rw [ratFuncInftyTame_def, hcomp, dvrTame_mulLeft_unit, mulLeft_map]
  have hres : Units.map ((TauCeti.Place.inftyResidueFieldEquiv F).symm.toRingHom :
        (TauCeti.Place.infty F).ResidueField →* F)
      (Units.map (IsLocalRing.residue (TauCeti.Place.infty F).integers : _ →* _)
        (Units.map (algebraMap F (TauCeti.Place.infty F).integers :
          F →* (TauCeti.Place.infty F).integers) u)) = u := by
    ext
    change ((TauCeti.Place.inftyResidueFieldEquiv F).symm
      (IsLocalRing.residue (TauCeti.Place.infty F).integers
        (algebraMap F (TauCeti.Place.infty F).integers u)) : F) = u
    rw [← IsLocalRing.ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F (TauCeti.Place.infty F).integers
        (TauCeti.Place.infty F).ResidueField,
      ← TauCeti.Place.inftyResidueFieldEquiv_apply, AlgEquiv.symm_apply_apply]
  rw [hres, ← ratFuncInftyTame_def, map_neg]

private theorem mulRight_eq_zpow_smul_mulLeft {K : Type*} [Field K] (n : ℕ) (u : Kˣ)
    (x : MilnorKGroup K n) :
    mulRight n u x = (-1 : ℤ) ^ n • mulLeft n u x := by
  ext
  rw [coe_mulRight, SetLike.val_smul, coe_mulLeft]
  simpa only [mul_one] using
    MilnorKAlgebra.mul_comm_of_homogeneous x.2 (ofUnit_mem_homogeneous_one u)

/-- **Projection formula (right multiplication)**: for $u \in F^\times$ and
$y \in K_n^{\mathrm{M}}(\mathrm{AdjoinRoot}\; p)$,
$$N_{\kappa(p)/F}(y \cdot \{u\}) = N_{\kappa(p)/F}(y) \cdot \{u\}.$$ -/
theorem milnorPolyNorm_mulRight_algebraMap {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (n : ℕ) (u : Fˣ) (y : MilnorKGroup (AdjoinRoot p) n) :
    milnorPolyNorm hp hq (n + 1)
        (mulRight n (Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) u) y) =
      mulRight n u (milnorPolyNorm hp hq n y) := by
  have : Fact (Irreducible p) := ⟨hq⟩
  rw [mulRight_eq_zpow_smul_mulLeft, map_zsmul, milnorPolyNorm_mulLeft_algebraMap,
    mulRight_eq_zpow_smul_mulLeft]

private theorem monic_poly_infty_decomp {F : Type*} [Field F] {p : F[X]} (hp : p.Monic) :
    ∃ u : (TauCeti.Place.infty F).integersˣ,
      IsLocalRing.residue (TauCeti.Place.infty F).integers
          (u : (TauCeti.Place.infty F).integers) = 1 ∧
      ratFuncPolyUnit hp.ne_zero =
        Units.map (algebraMap (TauCeti.Place.infty F).integers (RatFunc F) : _ →* _) u *
          Units.mk0 (RatFunc.X : RatFunc F)⁻¹
            (inv_ne_zero RatFunc.X_ne_zero) ^ (-(p.natDegree : ℤ)) := by
  set d := p.natDegree
  have hX0 : (RatFunc.X : RatFunc F) ^ d ≠ 0 := pow_ne_zero d RatFunc.X_ne_zero
  let q : F[X] := p - Polynomial.X ^ d
  have hq_deg : q = 0 ∨ (q ≠ 0 ∧ q.natDegree < d) := by
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      refine ⟨hq0, ?_⟩
      by_cases hd0 : d = 0
      · have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hd0
        simp [q, hp1, d] at hq0
      · have hle : q.natDegree ≤ d :=
          (Polynomial.natDegree_sub_le p (Polynomial.X ^ d)).trans
            (max_le le_rfl (Polynomial.natDegree_X_pow_le d))
        have hcoeff : q.coeff d = 0 := by simp [q, d, hp.leadingCoeff]
        have hne : q.natDegree ≠ d := fun h ↦ by
          have := Polynomial.leadingCoeff_ne_zero.mpr hq0
          rw [Polynomial.leadingCoeff, h, hcoeff] at this
          exact this rfl
        omega
  let x : RatFunc F := algebraMap F[X] (RatFunc F) p * (RatFunc.X : RatFunc F)⁻¹ ^ d
  have hx_eq : x = 1 + algebraMap F[X] (RatFunc F) q / (RatFunc.X : RatFunc F) ^ d := by
    dsimp only [x, q]
    rw [map_sub, map_pow, RatFunc.algebraMap_X, inv_pow]
    field_simp
    ring
  have hrem_val : (TauCeti.Place.infty F).valuation
      (algebraMap F[X] (RatFunc F) q / (RatFunc.X : RatFunc F) ^ d) < 1 := by
    rcases hq_deg with h0 | ⟨hq0, hlt⟩
    · simp [h0]
    · have hne0 : algebraMap F[X] (RatFunc F) q / (RatFunc.X : RatFunc F) ^ d ≠ 0 := by
        intro hdiv
        rcases div_eq_zero_iff.mp hdiv with h1 | h2
        · exact hq0 (RatFunc.algebraMap_injective F (by simpa using h1))
        · exact hX0 h2
      rw [TauCeti.Place.valuation_infty_lt_one_iff hne0]
      have hdeg_Xd : ((RatFunc.X : RatFunc F) ^ d).intDegree = (d : ℤ) := by
        rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial,
          Polynomial.natDegree_X_pow]
      have hq_rat : algebraMap F[X] (RatFunc F) q ≠ 0 := by
        simpa only [map_zero] using (RatFunc.algebraMap_injective F).ne hq0
      rw [RatFunc.intDegree_div hq_rat hX0, RatFunc.intDegree_polynomial, hdeg_Xd]
      omega
  have hx_mem : x ∈ (TauCeti.Place.infty F).integers := by
    rw [hx_eq]
    exact add_mem (one_mem _) ((TauCeti.Place.infty F).mem_integers_iff.mpr hrem_val.le)
  have hx_res : IsLocalRing.residue (TauCeti.Place.infty F).integers ⟨x, hx_mem⟩ = 1 := by
    have hrem_mem : (⟨algebraMap F[X] (RatFunc F) q / (RatFunc.X : RatFunc F) ^ d,
        (TauCeti.Place.infty F).mem_integers_iff.mpr hrem_val.le⟩ :
          (TauCeti.Place.infty F).integers) ∈
        IsLocalRing.maximalIdeal (TauCeti.Place.infty F).integers := by
      rw [TauCeti.Place.mem_maximalIdeal_iff_valuation_lt_one]
      exact hrem_val
    have hsub : (⟨x, hx_mem⟩ : (TauCeti.Place.infty F).integers) =
        1 + ⟨algebraMap F[X] (RatFunc F) q / (RatFunc.X : RatFunc F) ^ d,
          (TauCeti.Place.infty F).mem_integers_iff.mpr hrem_val.le⟩ := by
      ext; exact hx_eq
    rw [hsub, map_add, map_one, (IsLocalRing.residue_eq_zero_iff _).mpr hrem_mem, add_zero]
  have hx_unit : IsUnit (⟨x, hx_mem⟩ : (TauCeti.Place.infty F).integers) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hx_res ▸ one_ne_zero)
  refine ⟨hx_unit.unit, by simpa using hx_res, Units.ext ?_⟩
  simp only [coe_ratFuncPolyUnit, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
    IsUnit.unit_spec]
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  change algebraMap F[X] (RatFunc F) p = x * (RatFunc.X : RatFunc F) ^ d
  dsimp [x]
  rw [mul_assoc, inv_pow, inv_mul_cancel₀ hX0, mul_one]

private theorem ratFuncInftyTame_zero_monic {F : Type*} [Field F] {p : F[X]} (hp : p.Monic) :
    degreeZeroAddEquiv F (ratFuncInftyTame F 0 (symbol₁ (ratFuncPolyUnit hp.ne_zero))) =
      -(p.natDegree : ℤ) := by
  obtain ⟨u, _, hu⟩ := monic_poly_infty_decomp hp
  rw [ratFuncInftyTame_def]
  have heq_deg : degreeZeroAddEquiv F
      (MilnorKGroup.map 0 (TauCeti.Place.inftyResidueFieldEquiv F).symm.toRingHom
        (dvrTame (TauCeti.Place.infty F).integers (RatFunc F) 0
          (symbol₁ (ratFuncPolyUnit hp.ne_zero)))) =
      degreeZeroAddEquiv (TauCeti.Place.infty F).ResidueField
        (dvrTame (TauCeti.Place.infty F).integers (RatFunc F) 0
          (symbol₁ (ratFuncPolyUnit hp.ne_zero))) := by
    obtain ⟨m, hm⟩ := (degreeZeroAddEquiv (TauCeti.Place.infty F).ResidueField).symm.surjective
      (dvrTame (TauCeti.Place.infty F).integers (RatFunc F) 0
        (symbol₁ (ratFuncPolyUnit hp.ne_zero)))
    rw [← hm, AddEquiv.apply_symm_apply]
    have hmap : MilnorKGroup.map 0 (TauCeti.Place.inftyResidueFieldEquiv F).symm.toRingHom
        ((degreeZeroAddEquiv (TauCeti.Place.infty F).ResidueField).symm m) =
        (degreeZeroAddEquiv F).symm m := by
      ext
      rw [MilnorKGroup.coe_map, degreeZeroAddEquiv_symm_apply_coe,
        degreeZeroAddEquiv_symm_apply_coe, map_intCast]
    rw [hmap, AddEquiv.apply_symm_apply]
  rw [heq_deg, dvrTame_zero_symbol₁, hu]
  exact TauCeti.dvrAddVal_eq_of_irreducible (TauCeti.Place.infty F).integers
    (invX_irreducible_inftyIntegers F) (inv_ne_zero RatFunc.X_ne_zero) u (-(p.natDegree : ℤ))
    rfl

private theorem ratFuncInftyTame_one_monic {F : Type*} [Field F] {q p : F[X]} (hq : q.Monic)
    (hp : p.Monic) :
    ratFuncInftyTame F 1
        (symbol₂ (ratFuncPolyUnit hq.ne_zero) (ratFuncPolyUnit hp.ne_zero)) =
      symbol₁ ((-1 : Fˣ) ^ (q.natDegree * p.natDegree)) := by
  obtain ⟨uq, huq_res, huq⟩ := monic_poly_infty_decomp hq
  obtain ⟨up, hup_res, hup⟩ := monic_poly_infty_decomp hp
  rw [ratFuncInftyTame_def, dvrTame_one_symbol₂, MilnorKGroup.map_symbol₁]
  congr 1
  have hts := TauCeti.tameSymbol_of_irreducible (TauCeti.Place.infty F).integers (RatFunc F)
    (invX_irreducible_inftyIntegers F) (inv_ne_zero RatFunc.X_ne_zero) huq hup
  rw [hts]
  have huq_one : Units.map (IsLocalRing.residue (TauCeti.Place.infty F).integers :
      (TauCeti.Place.infty F).integers →* (TauCeti.Place.infty F).ResidueField) uq = 1 :=
    Units.ext huq_res
  have hup_one : Units.map (IsLocalRing.residue (TauCeti.Place.infty F).integers :
      (TauCeti.Place.infty F).integers →* (TauCeti.Place.infty F).ResidueField) up = 1 :=
    Units.ext hup_res
  have hneg : Units.map ((TauCeti.Place.inftyResidueFieldEquiv F).symm.toRingHom :
        (TauCeti.Place.infty F).ResidueField →* F) (-1) =
      (-1 : Fˣ) :=
    Units.ext (by simp)
  rw [huq_one, hup_one, one_zpow, one_zpow, mul_one, mul_one, map_zpow, hneg,
    show (-((q.natDegree : ℤ))) * (-((p.natDegree : ℤ))) = (q.natDegree * p.natDegree : ℕ) by
      push_cast; ring,
    zpow_natCast]

/-- **Degree-$0$ evaluation of `milnorPolyNorm`**: for a monic irreducible $p \in F[X]$,
$N_{\kappa(p)/F} : K_0^{\mathrm{M}}(\mathrm{AdjoinRoot}\; p) \to K_0^{\mathrm{M}}(F)$ acts as
multiplication by $\deg p = [\kappa(p) : F]$. -/
@[simp]
theorem milnorPolyNorm_zero {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (y : MilnorKGroup (AdjoinRoot p) 0) :
    degreeZeroAddEquiv F (milnorPolyNorm hp hq 0 y) =
      (p.natDegree : ℤ) * degreeZeroAddEquiv (AdjoinRoot p) y := by
  classical
  have h1 : milnorPolyNorm hp hq 0 ((degreeZeroAddEquiv (AdjoinRoot p)).symm 1) =
      (degreeZeroAddEquiv F).symm (p.natDegree : ℤ) := by
    have hweil := ratFunc_weilReciprocity 0 (symbol₁ (ratFuncPolyUnit hp.ne_zero))
    have hfin : ∑ᶠ q : {q : F[X] // q.Monic ∧ Irreducible q},
        milnorPolyNorm q.2.1 q.2.2 0 (ratFuncTame q.2.2 0 (symbol₁ (ratFuncPolyUnit hp.ne_zero))) =
        ∑ q ∈ (ratFuncTameSum F 0 (symbol₁ (ratFuncPolyUnit hp.ne_zero))).support,
          milnorPolyNorm q.2.1 q.2.2 0
            (ratFuncTame q.2.2 0 (symbol₁ (ratFuncPolyUnit hp.ne_zero))) := by
      refine finsum_eq_sum_of_support_subset _ fun q hqm ↦ ?_
      rw [Function.mem_support, ne_eq] at hqm
      rw [Finset.mem_coe, DFinsupp.mem_support_iff, ratFuncTameSum_apply]
      intro h0
      exact hqm (by rw [h0, map_zero])
    rw [hfin] at hweil
    have hsupp : (ratFuncTameSum F 0 (symbol₁ (ratFuncPolyUnit hp.ne_zero))).support ⊆
        {⟨p, hp, hq⟩} := by
      intro q hqm
      rw [Finset.mem_singleton]
      by_contra hqp
      rw [DFinsupp.mem_support_iff, ratFuncTameSum_apply] at hqm
      apply hqm
      have hndvd : ¬ q.1 ∣ p := fun hdvd ↦ hqp <| Subtype.ext <|
        Polynomial.eq_of_monic_of_associated q.2.1 hp (q.2.2.associated_of_dvd hq hdvd)
      have hsym : symbol₁ (ratFuncPolyUnit hp.ne_zero) =
          symbol (fun _ : Fin 1 ↦ ratFuncPolyUnit hp.ne_zero) :=
        (symbol_single (fun _ : Fin 1 ↦ ratFuncPolyUnit hp.ne_zero)).symm
      rw [hsym]
      exact ratFuncTame_symbol_polynomial_of_not_dvd q.2.2 (fun _ ↦ p) fun _ ↦ hndvd
    have hsum_single : ∑ q ∈ (ratFuncTameSum F 0
        (symbol₁ (ratFuncPolyUnit hp.ne_zero))).support,
        milnorPolyNorm q.2.1 q.2.2 0
          (ratFuncTame q.2.2 0 (symbol₁ (ratFuncPolyUnit hp.ne_zero))) =
        milnorPolyNorm hp hq 0 ((degreeZeroAddEquiv (AdjoinRoot p)).symm 1) := by
      have : Fact (Irreducible p) := ⟨hq⟩
      have hr0 : ∀ i : Fin 0, ¬ p ∣ (Fin.elim0 i : F[X]) := fun i ↦ Fin.elim0 i
      have hsnoc : symbol₁ (ratFuncPolyUnit hp.ne_zero) =
          symbol (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
            (fun i : Fin 0 ↦ ratFuncPolyUnit (q := Fin.elim0 i) (fun _ ↦ Fin.elim0 i))
            (ratFuncPolyUnit hp.ne_zero)) := by
        ext
        rw [coe_symbol₁, coe_symbol_snoc, coe_symbol_zero, one_mul]
      have hp_tame : ratFuncTame hq 0 (symbol₁ (ratFuncPolyUnit hp.ne_zero)) =
          (degreeZeroAddEquiv (AdjoinRoot p)).symm 1 := by
        rw [hsnoc, ratFuncTame_symbolSnoc_polynomial_mk hq (Fin.elim0 : Fin 0 → F[X]) hr0]
        ext
        rw [coe_symbol_zero, degreeZeroAddEquiv_symm_apply_coe, Int.cast_one]
      by_cases hmem : ⟨p, hp, hq⟩ ∈
          (ratFuncTameSum F 0 (symbol₁ (ratFuncPolyUnit hp.ne_zero))).support
      · rw [Finset.sum_subset hsupp fun q _ hq_not ↦ by
            rw [DFinsupp.mem_support_iff, ratFuncTameSum_apply, not_not] at hq_not
            rw [hq_not, map_zero],
          Finset.sum_singleton, hp_tame]
      · exfalso
        apply hmem
        rw [DFinsupp.mem_support_iff, ratFuncTameSum_apply, hp_tame]
        intro h0
        have := congrArg (degreeZeroAddEquiv (AdjoinRoot p)) h0
        simp at this
    rw [hsum_single] at hweil
    have hinf := ratFuncInftyTame_zero_monic hp
    have hinf_eq : ratFuncInftyTame F 0 (symbol₁ (ratFuncPolyUnit hp.ne_zero)) =
        -((degreeZeroAddEquiv F).symm (p.natDegree : ℤ)) := by
      apply (degreeZeroAddEquiv F).injective
      rw [map_neg, AddEquiv.apply_symm_apply, hinf]
    rw [hinf_eq, neg_add_eq_zero] at hweil
    exact hweil.symm
  obtain ⟨m, rfl⟩ := (degreeZeroAddEquiv (AdjoinRoot p)).symm.surjective y
  rw [AddEquiv.apply_symm_apply, show (degreeZeroAddEquiv (AdjoinRoot p)).symm m =
    m • (degreeZeroAddEquiv (AdjoinRoot p)).symm 1 from by
      simpa only [smul_eq_mul, mul_one] using
        map_zsmul (degreeZeroAddEquiv (AdjoinRoot p)).symm m 1,
    map_zsmul, h1, map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_comm]

private noncomputable def toUnit {R : Type*} [CommRing R] : MilnorKGroup R 1 →+ Additive Rˣ :=
  AddMonoidHom.toMultiplicative.symm (degreeOneMulEquiv R).symm.toMonoidHom

private theorem toUnit_symbol₁ {R : Type*} [CommRing R] (u : Rˣ) :
    toUnit (symbol₁ u) = Additive.ofMul u := by
  change Additive.ofMul ((degreeOneMulEquiv R).symm (Multiplicative.ofAdd (symbol₁ u))) = _
  rw [degreeOneMulEquiv_symm_ofAdd_symbol₁]

private theorem symbol₁_toUnit {R : Type*} [CommRing R] (x : MilnorKGroup R 1) :
    symbol₁ (Additive.toMul (toUnit x)) = x := by
  change symbol₁ ((degreeOneMulEquiv R).symm (Multiplicative.ofAdd x)) = x
  obtain ⟨u, hu⟩ := (degreeOneAddEquiv R).surjective x
  subst hu
  rw [degreeOneAddEquiv_apply, degreeOneMulEquiv_symm_ofAdd_symbol₁]

private theorem milnorPolyNorm_one_of_forall_irred {F : Type*} [Field F] {p : F[X]}
    (hp : p.Monic) (hq : Irreducible p)
    (hirred : ∀ (q : F[X]) (_hqm : q.Monic) (hqi : Irreducible q)
      (hqdeg : q.natDegree < p.natDegree),
      have : Fact (Irreducible p) := ⟨hq⟩
      have : Module.Finite F (AdjoinRoot p) := hp.finite_adjoinRoot
      milnorPolyNorm hp hq 1 (symbol₁ (Units.mk0 (AdjoinRoot.mk p q)
        (fun h0 ↦ hp.not_dvd_of_natDegree_lt hqi.ne_zero hqdeg
          (AdjoinRoot.mk_eq_zero.mp h0)))) =
      symbol₁ (Units.mk0 (Algebra.norm F (AdjoinRoot.mk p q))
        (Algebra.norm_ne_zero_iff.mpr (fun h0 ↦
          hp.not_dvd_of_natDegree_lt hqi.ne_zero hqdeg (AdjoinRoot.mk_eq_zero.mp h0)))))
    (a : (AdjoinRoot p)ˣ) :
    milnorPolyNorm hp hq 1 (symbol₁ a) =
      symbol₁ (Units.mk0 (Algebra.norm F (a : AdjoinRoot p))
        (have : Fact (Irreducible p) := ⟨hq⟩
         have : Module.Finite F (AdjoinRoot p) := hp.finite_adjoinRoot
         Algebra.norm_ne_zero_iff.mpr a.ne_zero)) := by
  have : Fact (Irreducible p) := ⟨hq⟩
  have : Module.Finite F (AdjoinRoot p) := hp.finite_adjoinRoot
  have hconst (c : Fˣ) :
      milnorPolyNorm hp hq 1 (symbol₁ (Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) c)) =
        symbol₁ (Units.mk0 (Algebra.norm F
          ((Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) c : (AdjoinRoot p)ˣ) : AdjoinRoot p))
          (Algebra.norm_ne_zero_iff.mpr (Units.ne_zero _))) := by
    have hmul : symbol₁ (Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) c) =
        mulLeft 0 (Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) c)
          ((degreeZeroAddEquiv (AdjoinRoot p)).symm 1) := by
      ext
      rw [coe_symbol₁, coe_mulLeft, degreeZeroAddEquiv_symm_apply_coe, Int.cast_one, mul_one]
    rw [hmul, milnorPolyNorm_mulLeft_algebraMap]
    have h0 : milnorPolyNorm hp hq 0 ((degreeZeroAddEquiv (AdjoinRoot p)).symm 1) =
        (degreeZeroAddEquiv F).symm (p.natDegree : ℤ) := by
      apply (degreeZeroAddEquiv F).injective
      rw [milnorPolyNorm_zero, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, mul_one]
    rw [h0]
    have hleft : mulLeft 0 c ((degreeZeroAddEquiv F).symm (p.natDegree : ℤ)) =
        symbol₁ (c ^ p.natDegree) := by
      ext
      rw [coe_mulLeft, degreeZeroAddEquiv_symm_apply_coe, Int.cast_natCast, coe_symbol₁,
        show (p.natDegree : MilnorKAlgebra F) = p.natDegree • (1 : MilnorKAlgebra F) from by
          simp,
        mul_smul_comm, mul_one, ← ofUnit_pow]
    have hnorm : Algebra.norm F (AdjoinRoot.of p (c : F)) = (c : F) ^ p.natDegree := by
      change Algebra.norm F (algebraMap F (AdjoinRoot p) (c : F)) = _
      rw [Algebra.norm_algebraMap, (AdjoinRoot.powerBasis' hp).finrank]
      rfl
    rw [hleft]
    congr 1; ext; simpa using hnorm.symm
  let r := AdjoinRoot.modByMonicHom hp (a : AdjoinRoot p)
  have hmk_r : AdjoinRoot.mk p r = (a : AdjoinRoot p) := AdjoinRoot.mk_leftInverse hp _
  have hr0 : r ≠ 0 := fun h0 ↦ a.ne_zero (by rw [← hmk_r, h0, map_zero])
  have hr_deg : r.natDegree < p.natDegree := by
    obtain ⟨s, hs⟩ := AdjoinRoot.mk_surjective (g := p) (a : AdjoinRoot p)
    rw [show r = AdjoinRoot.modByMonicHom hp (AdjoinRoot.mk p s) from by rw [hs],
      AdjoinRoot.modByMonicHom_mk]
    exact Polynomial.natDegree_modByMonic_lt s hp hq.ne_one
  classical
  obtain ⟨u_r, hu_r⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hr0
  obtain ⟨c, hcu⟩ := Polynomial.isUnit_iff.mp u_r.isUnit
  have hc0 : c ≠ 0 := hcu.1.ne_zero
  have hmult : ∀ (L : Multiset F[X]),
      (∀ m ∈ L, Irreducible m ∧ m.Monic ∧ m.natDegree < p.natDegree) →
      ∃ uL : (AdjoinRoot p)ˣ, (uL : AdjoinRoot p) = AdjoinRoot.mk p L.prod ∧
        milnorPolyNorm hp hq 1 (symbol₁ uL) =
          symbol₁ (Units.mk0 (Algebra.norm F (uL : AdjoinRoot p))
            (Algebra.norm_ne_zero_iff.mpr uL.ne_zero)) := by
    intro L hL
    induction L using Multiset.induction_on with
    | empty =>
      refine ⟨1, by simp, by simp⟩
    | cons m s ih =>
      obtain ⟨hm_irr, hm_mon, hm_deg⟩ := hL m (Multiset.mem_cons_self m s)
      obtain ⟨u_s, hus_mk, ihs⟩ := ih fun q hq' ↦ hL q (Multiset.mem_cons_of_mem hq')
      let u_m : (AdjoinRoot p)ˣ := Units.mk0 (AdjoinRoot.mk p m)
        (fun h0 ↦ hp.not_dvd_of_natDegree_lt hm_irr.ne_zero hm_deg (AdjoinRoot.mk_eq_zero.mp h0))
      refine ⟨u_m * u_s, by simp [u_m, hus_mk, Multiset.prod_cons, map_mul], ?_⟩
      rw [symbol₁_mul, map_add, hirred m hm_mon hm_irr hm_deg, ihs, ← symbol₁_mul]
      congr 1; ext
      simp only [u_m, Units.val_mul, Units.val_mk0, map_mul]
  obtain ⟨u_L, huL_mk, huL_norm⟩ := hmult (UniqueFactorizationMonoid.normalizedFactors r)
    fun m hm ↦ by
      obtain ⟨hi, hmon, hdvd⟩ := (Polynomial.mem_normalizedFactors_iff hr0).mp hm
      exact ⟨hi, hmon, (Polynomial.natDegree_le_of_dvd hdvd hr0).trans_lt hr_deg⟩
  let u_c : (AdjoinRoot p)ˣ := Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) (Units.mk0 c hc0)
  have ha_eq : a = u_L * u_c := Units.ext <| by
    rw [Units.val_mul, huL_mk, show (u_c : AdjoinRoot p) = AdjoinRoot.mk p (Polynomial.C c) from
      rfl, ← map_mul, hcu.2, hu_r, hmk_r]
  rw [ha_eq, symbol₁_mul, map_add, huL_norm, hconst (Units.mk0 c hc0), ← symbol₁_mul]
  congr 1; ext
  simp only [u_c, Units.val_mul, Units.val_mk0, map_mul]

private theorem milnorPolyNorm_one_symbol₁_monic_irred {F : Type*} [Field F] :
    ∀ (d : ℕ) (p : F[X]) (hp : p.Monic) (hq : Irreducible p) (_ : p.natDegree = d)
      (q : F[X]) (_hqm : q.Monic) (hqi : Irreducible q) (hqdeg : q.natDegree < p.natDegree),
      have : Fact (Irreducible p) := ⟨hq⟩
      have : Module.Finite F (AdjoinRoot p) := hp.finite_adjoinRoot
      milnorPolyNorm hp hq 1
          (symbol₁ (Units.mk0 (AdjoinRoot.mk p q)
            (fun h0 ↦ hp.not_dvd_of_natDegree_lt hqi.ne_zero hqdeg
              (AdjoinRoot.mk_eq_zero.mp h0)))) =
        symbol₁ (Units.mk0 (Algebra.norm F (AdjoinRoot.mk p q))
          (Algebra.norm_ne_zero_iff.mpr (fun h0 ↦
            hp.not_dvd_of_natDegree_lt hqi.ne_zero hqdeg (AdjoinRoot.mk_eq_zero.mp h0)))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hp hq hpd q hqm hqi hqdeg
    classical
    have : Fact (Irreducible p) := ⟨hq⟩
    have : Fact (Irreducible q) := ⟨hqi⟩
    have : Module.Finite F (AdjoinRoot p) := hp.finite_adjoinRoot
    have : Module.Finite F (AdjoinRoot q) := hqm.finite_adjoinRoot
    have hne_qp : (⟨q, hqm, hqi⟩ : {r : F[X] // r.Monic ∧ Irreducible r}) ≠ ⟨p, hp, hq⟩ := by
      intro h
      have hdeg := congrArg (fun r : {r : F[X] // r.Monic ∧ Irreducible r} ↦ r.1.natDegree) h
      dsimp only at hdeg
      omega
    have hq_not_dvd_p : ¬ q ∣ p := fun hdvd ↦ hne_qp <| Subtype.ext <|
      Polynomial.eq_of_monic_of_associated hqm hp (hqi.associated_of_dvd hq hdvd)
    have hp_not_dvd_q : ¬ p ∣ q :=
      fun hdvd ↦ hqdeg.not_ge (Polynomial.natDegree_le_of_dvd hdvd hqi.ne_zero)
    let x := symbol₂ (ratFuncPolyUnit hqi.ne_zero) (ratFuncPolyUnit hp.ne_zero)
    have hweil := ratFunc_weilReciprocity 1 x
    have hfin : ∑ᶠ r : {r : F[X] // r.Monic ∧ Irreducible r},
        milnorPolyNorm r.2.1 r.2.2 1 (ratFuncTame r.2.2 1 x) =
        ∑ r ∈ (ratFuncTameSum F 1 x).support,
          milnorPolyNorm r.2.1 r.2.2 1 (ratFuncTame r.2.2 1 x) := by
      refine finsum_eq_sum_of_support_subset _ fun r hr ↦ ?_
      rw [Function.mem_support, ne_eq] at hr
      rw [Finset.mem_coe, DFinsupp.mem_support_iff, ratFuncTameSum_apply]
      intro h0
      exact hr (by rw [h0, map_zero])
    rw [hfin] at hweil
    have hsupp : (ratFuncTameSum F 1 x).support ⊆ {⟨p, hp, hq⟩, ⟨q, hqm, hqi⟩} := by
      intro r hr
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      rw [not_or] at hnot
      rw [DFinsupp.mem_support_iff, ratFuncTameSum_apply] at hr
      apply hr
      have hnd1 : ¬ r.1 ∣ q := fun hdvd ↦ hnot.2 <| Subtype.ext <|
        Polynomial.eq_of_monic_of_associated r.2.1 hqm (r.2.2.associated_of_dvd hqi hdvd)
      have hnd2 : ¬ r.1 ∣ p := fun hdvd ↦ hnot.1 <| Subtype.ext <|
        Polynomial.eq_of_monic_of_associated r.2.1 hp (r.2.2.associated_of_dvd hq hdvd)
      have hsym : x = symbol (fun i : Fin 2 ↦ ratFuncPolyUnit (q := ![q, p] i)
          (by fin_cases i <;> [exact hqi.ne_zero; exact hp.ne_zero])) := by
        ext
        rw [coe_symbol₂, coe_symbol, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
          List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
        rfl
      rw [hsym]
      refine ratFuncTame_symbol_polynomial_of_not_dvd r.2.2 ![q, p] fun k ↦ ?_
      fin_cases k <;> assumption
    have hsum : ∑ r ∈ (ratFuncTameSum F 1 x).support,
        milnorPolyNorm r.2.1 r.2.2 1 (ratFuncTame r.2.2 1 x) =
        milnorPolyNorm hp hq 1 (ratFuncTame hq 1 x) +
          milnorPolyNorm hqm hqi 1 (ratFuncTame hqi 1 x) := by
      rw [Finset.sum_subset hsupp fun r _ hr_not ↦ by
          rw [DFinsupp.mem_support_iff, ratFuncTameSum_apply, not_not] at hr_not
          rw [hr_not, map_zero],
        Finset.sum_pair hne_qp.symm]
    have hx_snoc : x = symbol (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
        (fun _ : Fin 1 ↦ ratFuncPolyUnit hqi.ne_zero) (ratFuncPolyUnit hp.ne_zero)) := by
      ext
      rw [coe_symbol₂, coe_symbol_snoc, symbol_single, coe_symbol₁]
    have hx_snoc_symm : -x = symbol (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
        (fun _ : Fin 1 ↦ ratFuncPolyUnit hp.ne_zero) (ratFuncPolyUnit hqi.ne_zero)) := by
      dsimp [x]
      rw [← symbol₂_symm (ratFuncPolyUnit hp.ne_zero) (ratFuncPolyUnit hqi.ne_zero)]
      ext
      rw [coe_symbol₂, coe_symbol_snoc, symbol_single, coe_symbol₁]
    have htame_p : ratFuncTame hq 1 x = symbol₁ (Units.mk0 (AdjoinRoot.mk p q)
        (fun h0 ↦ hp_not_dvd_q (AdjoinRoot.mk_eq_zero.mp h0))) := by
      rw [hx_snoc, ratFuncTame_symbolSnoc_polynomial_mk hq (fun _ : Fin 1 ↦ q)
        (fun _ ↦ hp_not_dvd_q), symbol_single]
    have htame_q : ratFuncTame hqi 1 x = -symbol₁ (Units.mk0 (AdjoinRoot.mk q p)
        (fun h0 ↦ hq_not_dvd_p (AdjoinRoot.mk_eq_zero.mp h0))) := by
      refine neg_eq_iff_eq_neg.mp ?_
      rw [← map_neg, hx_snoc_symm,
        ratFuncTame_symbolSnoc_polynomial_mk hqi (fun _ : Fin 1 ↦ p) (fun _ ↦ hq_not_dvd_p),
        symbol_single]
    have hnorm_qp : milnorPolyNorm hqm hqi 1
        (symbol₁ (Units.mk0 (AdjoinRoot.mk q p)
          (fun h0 ↦ hq_not_dvd_p (AdjoinRoot.mk_eq_zero.mp h0)))) =
        symbol₁ (Units.mk0 (Algebra.norm F (AdjoinRoot.mk q p))
          (Algebra.norm_ne_zero_iff.mpr (fun h0 ↦
            hq_not_dvd_p (AdjoinRoot.mk_eq_zero.mp h0)))) := by
      refine milnorPolyNorm_one_of_forall_irred hqm hqi (fun r hrm hri hrdeg ↦ ?_) _
      exact ih q.natDegree (by omega) q hqm hqi rfl r hrm hri hrdeg
    rw [hsum, htame_p, htame_q, map_neg, hnorm_qp,
      ratFuncInftyTame_one_monic hqm hp] at hweil
    have hto := congrArg (fun z : MilnorKGroup F 1 ↦ Additive.toMul (toUnit z)) hweil
    simp only [map_add, map_neg, toMul_add, toMul_neg, toUnit_symbol₁, toMul_ofMul,
      map_zero, toMul_zero] at hto
    have hnorm_res : Algebra.norm F (AdjoinRoot.mk p q) =
        (-1 : F) ^ (q.natDegree * p.natDegree) * Algebra.norm F (AdjoinRoot.mk q p) := by
      rw [AdjoinRoot.norm_mk_eq_resultant hp q, AdjoinRoot.norm_mk_eq_resultant hqm p,
        Polynomial.resultant_comm, mul_comm p.natDegree q.natDegree]
    have hunit_eq :
        Additive.toMul (toUnit (milnorPolyNorm hp hq 1 (symbol₁ (Units.mk0 (AdjoinRoot.mk p q)
          (fun h0 ↦ hp_not_dvd_q (AdjoinRoot.mk_eq_zero.mp h0)))))) =
        Units.mk0 (Algebra.norm F (AdjoinRoot.mk p q))
          (Algebra.norm_ne_zero_iff.mpr (fun h0 ↦
            hp_not_dvd_q (AdjoinRoot.mk_eq_zero.mp h0))) := by
      apply Units.ext
      simp only [Units.val_mk0]
      have hval := congrArg Units.val hto
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_one, Units.val_mk0] at hval
      have hne_q : Algebra.norm F (AdjoinRoot.mk q p) ≠ 0 :=
        Algebra.norm_ne_zero_iff.mpr (fun h0 ↦ hq_not_dvd_p (AdjoinRoot.mk_eq_zero.mp h0))
      rw [hnorm_res]
      have hmul : ((-1 : F) ^ (q.natDegree * p.natDegree)) *
          (((Additive.toMul (toUnit (milnorPolyNorm hp hq 1 (symbol₁ (Units.mk0
            (AdjoinRoot.mk p q)
            (fun h0 ↦ hp_not_dvd_q (AdjoinRoot.mk_eq_zero.mp h0)))))) : Fˣ) : F) *
            (Algebra.norm F (AdjoinRoot.mk q p))⁻¹) = 1 := by
        simpa [mul_assoc] using hval
      have heq := eq_inv_of_mul_eq_one_right hmul
      have heq' : ((Additive.toMul (toUnit (milnorPolyNorm hp hq 1 (symbol₁ (Units.mk0
            (AdjoinRoot.mk p q)
            (fun h0 ↦ hp_not_dvd_q (AdjoinRoot.mk_eq_zero.mp h0)))))) : Fˣ) : F) =
          ((-1 : F) ^ (q.natDegree * p.natDegree))⁻¹ * Algebra.norm F (AdjoinRoot.mk q p) := by
        calc
          _ = (((Additive.toMul (toUnit (milnorPolyNorm hp hq 1 (symbol₁ (Units.mk0
                (AdjoinRoot.mk p q)
                (fun h0 ↦ hp_not_dvd_q (AdjoinRoot.mk_eq_zero.mp h0)))))) : Fˣ) : F) *
              (Algebra.norm F (AdjoinRoot.mk q p))⁻¹) * Algebra.norm F (AdjoinRoot.mk q p) := by
            rw [mul_assoc, inv_mul_cancel₀ hne_q, mul_one]
          _ = ((-1 : F) ^ (q.natDegree * p.natDegree))⁻¹ * Algebra.norm F (AdjoinRoot.mk q p) := by
            rw [heq]
      have hsign : ((-1 : F) ^ (q.natDegree * p.natDegree))⁻¹ =
          (-1 : F) ^ (q.natDegree * p.natDegree) := by
        rw [← inv_pow, inv_neg, inv_one]
      rw [heq', hsign]
    dsimp only
    rw [← symbol₁_toUnit (milnorPolyNorm hp hq 1 _), hunit_eq]

/-- **Identification of `milnorPolyNorm` in degree $1$ with the field norm**: for a monic
irreducible $p \in F[X]$ and $a \in (\mathrm{AdjoinRoot}\; p)^\times$,
$$N_{\kappa(p)/F}(\{a\}) = \{N_{\kappa(p)/F}(a)\} \quad \text{in } K_1^{\mathrm{M}}(F).$$ -/
@[simp]
theorem milnorPolyNorm_one_symbol₁ {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (a : (AdjoinRoot p)ˣ) :
    milnorPolyNorm hp hq 1 (symbol₁ a) =
      symbol₁ (Units.mk0 (Algebra.norm F (a : AdjoinRoot p))
        (have : Fact (Irreducible p) := ⟨hq⟩
         have : Module.Finite F (AdjoinRoot p) := hp.finite_adjoinRoot
         Algebra.norm_ne_zero_iff.mpr a.ne_zero)) := by
  refine milnorPolyNorm_one_of_forall_irred hp hq (fun q hqm hqi hqdeg ↦ ?_) a
  exact milnorPolyNorm_one_symbol₁_monic_irred p.natDegree p hp hq rfl q hqm hqi hqdeg

/-- **Classical degree-$2$ Weil reciprocity over $F(X)$** in multiplicative form: for all
$f, g \in F(X)^\times$,
$$\partial_\infty(\{f, g\}) \cdot \prod_{\pi} N_{\kappa(\pi)/F}(\partial_\pi(\{f, g\})) = 1
\quad \text{in } F^\times.$$ -/
theorem ratFunc_weilReciprocity_two {F : Type*} [Field F] (f g : (RatFunc F)ˣ) :
    (degreeOneMulEquiv F).symm
        (Multiplicative.ofAdd (ratFuncInftyTame F 1 (symbol₂ f g))) *
      ∏ᶠ p : {p : F[X] // p.Monic ∧ Irreducible p},
        Units.mk0
          (Algebra.norm F
            (((degreeOneMulEquiv (AdjoinRoot p.1)).symm
              (Multiplicative.ofAdd (ratFuncTame p.2.2 1 (symbol₂ f g))) :
                (AdjoinRoot p.1)ˣ) : AdjoinRoot p.1))
          (have : Fact (Irreducible p.1) := ⟨p.2.2⟩
           have : Module.Finite F (AdjoinRoot p.1) := p.2.1.finite_adjoinRoot
           Algebra.norm_ne_zero_iff.mpr ((degreeOneMulEquiv (AdjoinRoot p.1)).symm
             (Multiplicative.ofAdd (ratFuncTame p.2.2 1 (symbol₂ f g)))).ne_zero) = 1 := by
  classical
  have hweil := ratFunc_weilReciprocity 1 (symbol₂ f g)
  have hfin_sum : ∑ᶠ p : {p : F[X] // p.Monic ∧ Irreducible p},
      milnorPolyNorm p.2.1 p.2.2 1 (ratFuncTame p.2.2 1 (symbol₂ f g)) =
      ∑ p ∈ (ratFuncTameSum F 1 (symbol₂ f g)).support,
        milnorPolyNorm p.2.1 p.2.2 1 (ratFuncTame p.2.2 1 (symbol₂ f g)) := by
    refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
    rw [Function.mem_support, ne_eq] at hp
    rw [Finset.mem_coe, DFinsupp.mem_support_iff, ratFuncTameSum_apply]
    intro h0
    exact hp (by rw [h0, map_zero])
  rw [hfin_sum] at hweil
  have hfin_prod : ∏ᶠ p : {p : F[X] // p.Monic ∧ Irreducible p},
      Units.mk0
        (Algebra.norm F
          (((degreeOneMulEquiv (AdjoinRoot p.1)).symm
            (Multiplicative.ofAdd (ratFuncTame p.2.2 1 (symbol₂ f g))) :
              (AdjoinRoot p.1)ˣ) : AdjoinRoot p.1))
        (have : Fact (Irreducible p.1) := ⟨p.2.2⟩
         have : Module.Finite F (AdjoinRoot p.1) := p.2.1.finite_adjoinRoot
         Algebra.norm_ne_zero_iff.mpr ((degreeOneMulEquiv (AdjoinRoot p.1)).symm
           (Multiplicative.ofAdd (ratFuncTame p.2.2 1 (symbol₂ f g)))).ne_zero) =
      ∏ p ∈ (ratFuncTameSum F 1 (symbol₂ f g)).support,
        Units.mk0
          (Algebra.norm F
            (((degreeOneMulEquiv (AdjoinRoot p.1)).symm
              (Multiplicative.ofAdd (ratFuncTame p.2.2 1 (symbol₂ f g))) :
                (AdjoinRoot p.1)ˣ) : AdjoinRoot p.1))
          (have : Fact (Irreducible p.1) := ⟨p.2.2⟩
           have : Module.Finite F (AdjoinRoot p.1) := p.2.1.finite_adjoinRoot
           Algebra.norm_ne_zero_iff.mpr ((degreeOneMulEquiv (AdjoinRoot p.1)).symm
             (Multiplicative.ofAdd (ratFuncTame p.2.2 1 (symbol₂ f g)))).ne_zero) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun p hp ↦ ?_
    rw [Function.mem_mulSupport, ne_eq] at hp
    rw [Finset.mem_coe, DFinsupp.mem_support_iff, ratFuncTameSum_apply]
    intro h0
    apply hp
    ext
    simp [h0]
  rw [hfin_prod]
  have hto := congrArg (fun z : MilnorKGroup F 1 ↦ Additive.toMul (toUnit z)) hweil
  simp only [map_add, map_sum, toMul_add, toMul_sum, map_zero, toMul_zero] at hto
  rw [← hto]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hsym := milnorPolyNorm_one_symbol₁ p.2.1 p.2.2
    ((degreeOneMulEquiv (AdjoinRoot p.1)).symm
      (Multiplicative.ofAdd (ratFuncTame p.2.2 1 (symbol₂ f g))))
  have htu : ((degreeOneMulEquiv (AdjoinRoot p.1)).symm
      (Multiplicative.ofAdd (ratFuncTame p.2.2 1 (symbol₂ f g)))) =
      Additive.toMul (toUnit (ratFuncTame p.2.2 1 (symbol₂ f g))) := by
    obtain ⟨u, hu⟩ := (degreeOneAddEquiv (AdjoinRoot p.1)).surjective
      (ratFuncTame p.2.2 1 (symbol₂ f g))
    rw [← hu, degreeOneAddEquiv_apply, toUnit_symbol₁, toMul_ofMul,
      degreeOneMulEquiv_symm_ofAdd_symbol₁]
  rw [htu, symbol₁_toUnit] at hsym
  have hsym' := congrArg (fun z : MilnorKGroup F 1 ↦ Additive.toMul (toUnit z)) hsym
  rw [toUnit_symbol₁] at hsym'
  exact hsym'.symm

private theorem mulLeft_symbol₁ {K : Type*} [Field K] (u v : Kˣ) :
    mulLeft 1 u (symbol₁ v) = symbol₂ u v := by
  ext
  rw [coe_mulLeft, coe_symbol₁, coe_symbol₂]

private theorem mulRight_symbol₁ {K : Type*} [Field K] (u v : Kˣ) :
    mulRight 1 v (symbol₁ u) = symbol₂ u v := by
  ext
  rw [coe_mulRight, coe_symbol₁, coe_symbol₂]

/-- **Degree-$2$ projection formula (left)**: for $u \in F^\times$ and
$v \in (\mathrm{AdjoinRoot}\; p)^\times$,
$$N_{\kappa(p)/F}(\{u, v\}) = \{u, N_{\kappa(p)/F}(v)\}.$$ -/
theorem milnorPolyNorm_symbol₂_algebraMap_left {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (u : Fˣ) (v : (AdjoinRoot p)ˣ) :
    milnorPolyNorm hp hq 2 (symbol₂ (Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) u) v) =
      symbol₂ u (Units.mk0 (Algebra.norm F (v : AdjoinRoot p))
        (have : Fact (Irreducible p) := ⟨hq⟩
         have : Module.Finite F (AdjoinRoot p) := hp.finite_adjoinRoot
         Algebra.norm_ne_zero_iff.mpr v.ne_zero)) := by
  have : Fact (Irreducible p) := ⟨hq⟩
  rw [← mulLeft_symbol₁ (Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) u) v,
    milnorPolyNorm_mulLeft_algebraMap, milnorPolyNorm_one_symbol₁ hp hq v, mulLeft_symbol₁]

/-- **Degree-$2$ projection formula (right)**: for $v \in (\mathrm{AdjoinRoot}\; p)^\times$ and
$u \in F^\times$,
$$N_{\kappa(p)/F}(\{v, u\}) = \{N_{\kappa(p)/F}(v), u\}.$$ -/
theorem milnorPolyNorm_symbol₂_algebraMap_right {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (v : (AdjoinRoot p)ˣ) (u : Fˣ) :
    milnorPolyNorm hp hq 2 (symbol₂ v (Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) u)) =
      symbol₂ (Units.mk0 (Algebra.norm F (v : AdjoinRoot p))
        (have : Fact (Irreducible p) := ⟨hq⟩
         have : Module.Finite F (AdjoinRoot p) := hp.finite_adjoinRoot
         Algebra.norm_ne_zero_iff.mpr v.ne_zero)) u := by
  have : Fact (Irreducible p) := ⟨hq⟩
  rw [← mulRight_symbol₁ v (Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) u),
    milnorPolyNorm_mulRight_algebraMap, milnorPolyNorm_one_symbol₁ hp hq v, mulRight_symbol₁]

end PolyNorm

/-! ### Simple and Finite-Separable Extension Norms -/

section SimpleAndSeparableNorm

/-- **Milnor norm for a simple extension** $L \simeq_K \mathrm{AdjoinRoot}\; p$ across all degrees
$n \in \mathbb{N}$. -/
noncomputable def milnorSimpleNorm {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : K[X]} (hp : p.Monic) (hq : Irreducible p) (e : AdjoinRoot p ≃ₐ[K] L) (n : ℕ) :
    MilnorKGroup L n →+ MilnorKGroup K n :=
  (milnorPolyNorm hp hq n).comp (MilnorKGroup.map n e.symm.toRingHom)

/-- Unfolding lemma for `PaperLib.MilnorK.milnorSimpleNorm`. -/
theorem milnorSimpleNorm_def {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : K[X]} (hp : p.Monic) (hq : Irreducible p) (e : AdjoinRoot p ≃ₐ[K] L) (n : ℕ)
    (x : MilnorKGroup L n) :
    milnorSimpleNorm hp hq e n x =
      milnorPolyNorm hp hq n (MilnorKGroup.map n e.symm.toRingHom x) := by
  rfl

/-- Degree-$0$ evaluation of `milnorSimpleNorm`: multiplication by $\deg p = [L : K]$. -/
@[simp]
theorem milnorSimpleNorm_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : K[X]} (hp : p.Monic) (hq : Irreducible p) (e : AdjoinRoot p ≃ₐ[K] L)
    (y : MilnorKGroup L 0) :
    degreeZeroAddEquiv K (milnorSimpleNorm hp hq e 0 y) =
      (p.natDegree : ℤ) * degreeZeroAddEquiv L y := by
  rw [milnorSimpleNorm_def, milnorPolyNorm_zero]
  congr 1
  obtain ⟨m, rfl⟩ := (degreeZeroAddEquiv L).symm.surjective y
  rw [AddEquiv.apply_symm_apply]
  have hmap : MilnorKGroup.map 0 e.symm.toRingHom ((degreeZeroAddEquiv L).symm m) =
      (degreeZeroAddEquiv (AdjoinRoot p)).symm m := by
    ext
    rw [MilnorKGroup.coe_map, degreeZeroAddEquiv_symm_apply_coe,
      degreeZeroAddEquiv_symm_apply_coe, map_intCast]
  rw [hmap, AddEquiv.apply_symm_apply]

/-- Degree-$1$ evaluation of `milnorSimpleNorm`: agreement with `Algebra.norm K`. -/
@[simp]
theorem milnorSimpleNorm_one_symbol₁ {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : K[X]} (hp : p.Monic) (hq : Irreducible p) (e : AdjoinRoot p ≃ₐ[K] L) (a : Lˣ) :
    milnorSimpleNorm hp hq e 1 (symbol₁ a) =
      symbol₁ (Units.mk0 (Algebra.norm K (a : L))
        (have : Module.Finite K (AdjoinRoot p) := hp.finite_adjoinRoot
         have : Module.Finite K L := Module.Finite.equiv e.toLinearEquiv
         Algebra.norm_ne_zero_iff.mpr a.ne_zero)) := by
  rw [milnorSimpleNorm_def, MilnorKGroup.map_symbol₁, milnorPolyNorm_one_symbol₁]
  congr 1; ext
  change Algebra.norm K (e.symm (a : L)) = Algebra.norm K (a : L)
  exact Algebra.norm_eq_of_algEquiv e.symm (a : L)

/-- **Left projection formula for `milnorSimpleNorm`**: for $u \in K^\times$ and $v \in L^\times$,
$N_{L/K}(\{u, v\}) = \{u, N_{L/K}(v)\}$. -/
theorem milnorSimpleNorm_symbol₂_algebraMap_left {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : K[X]} (hp : p.Monic) (hq : Irreducible p) (e : AdjoinRoot p ≃ₐ[K] L)
    (u : Kˣ) (v : Lˣ) :
    milnorSimpleNorm hp hq e 2 (symbol₂ (Units.map (algebraMap K L : K →* L) u) v) =
      symbol₂ u (Units.mk0 (Algebra.norm K (v : L))
        (have : Module.Finite K (AdjoinRoot p) := hp.finite_adjoinRoot
         have : Module.Finite K L := Module.Finite.equiv e.toLinearEquiv
         Algebra.norm_ne_zero_iff.mpr v.ne_zero)) := by
  rw [milnorSimpleNorm_def, MilnorKGroup.map_symbol₂]
  have hu : Units.map (e.symm.toRingHom : L →* AdjoinRoot p)
      (Units.map (algebraMap K L : K →* L) u) =
      Units.map (AdjoinRoot.of p : K →* AdjoinRoot p) u := by
    ext; change e.symm (algebraMap K L (u : K)) = AdjoinRoot.of p u
    rw [AlgEquiv.commutes]; rfl
  rw [hu, milnorPolyNorm_symbol₂_algebraMap_left]
  congr 1; ext
  change Algebra.norm K (e.symm (v : L)) = Algebra.norm K (v : L)
  exact Algebra.norm_eq_of_algEquiv e.symm (v : L)

/-- **Right projection formula for `milnorSimpleNorm`**: for $v \in L^\times$ and $u \in K^\times$,
$N_{L/K}(\{v, u\}) = \{N_{L/K}(v), u\}$. -/
theorem milnorSimpleNorm_symbol₂_algebraMap_right {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : K[X]} (hp : p.Monic) (hq : Irreducible p) (e : AdjoinRoot p ≃ₐ[K] L)
    (v : Lˣ) (u : Kˣ) :
    milnorSimpleNorm hp hq e 2 (symbol₂ v (Units.map (algebraMap K L : K →* L) u)) =
      symbol₂ (Units.mk0 (Algebra.norm K (v : L))
        (have : Module.Finite K (AdjoinRoot p) := hp.finite_adjoinRoot
         have : Module.Finite K L := Module.Finite.equiv e.toLinearEquiv
         Algebra.norm_ne_zero_iff.mpr v.ne_zero)) u := by
  rw [milnorSimpleNorm_def, MilnorKGroup.map_symbol₂]
  have hu : Units.map (e.symm.toRingHom : L →* AdjoinRoot p)
      (Units.map (algebraMap K L : K →* L) u) =
      Units.map (AdjoinRoot.of p : K →* AdjoinRoot p) u := by
    ext; change e.symm (algebraMap K L (u : K)) = AdjoinRoot.of p u
    rw [AlgEquiv.commutes]; rfl
  rw [hu, milnorPolyNorm_symbol₂_algebraMap_right]
  congr 1; ext
  change Algebra.norm K (e.symm (v : L)) = Algebra.norm K (v : L)
  exact Algebra.norm_eq_of_algEquiv e.symm (v : L)

/-- **Kato's $K_2$ norm homomorphism** $N_{L/K} : K_2^{\mathrm{M}}(L) \to_+ K_2^{\mathrm{M}}(K)$
for any finite separable field extension $L / K$, constructed via the primitive element power
basis `Field.powerBasisOfFiniteOfSeparable K L` and Bass–Tate transfer. -/
noncomputable def milnorK2Norm (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    MilnorKGroup L 2 →+ MilnorKGroup K 2 :=
  let pb := Field.powerBasisOfFiniteOfSeparable K L
  let p := minpoly K pb.gen
  let e : AdjoinRoot p ≃ₐ[K] L :=
    AdjoinRoot.equiv' p pb (by simp [p]) (minpoly.aeval K pb.gen)
  milnorSimpleNorm (minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen))
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral pb.gen)) e 2

/-- Unfolding lemma for `PaperLib.MilnorK.milnorK2Norm`. -/
theorem milnorK2Norm_def (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (x : MilnorKGroup L 2) :
    let pb := Field.powerBasisOfFiniteOfSeparable K L
    let p := minpoly K pb.gen
    let e : AdjoinRoot p ≃ₐ[K] L :=
      AdjoinRoot.equiv' p pb (by simp [p]) (minpoly.aeval K pb.gen)
    milnorK2Norm K L x =
      milnorSimpleNorm (minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen))
        (minpoly.irreducible (Algebra.IsIntegral.isIntegral pb.gen)) e 2 x := by
  rfl

/-- **Left projection formula for `milnorK2Norm`**: for any $u \in K^\times$ and $v \in L^\times$,
$$N_{L/K}(\{u, v\}) = \{u, N_{L/K}(v)\},$$
manifestly independent of the choice of primitive element. -/
theorem milnorK2Norm_symbol₂_algebraMap_left (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (u : Kˣ) (v : Lˣ) :
    milnorK2Norm K L (symbol₂ (Units.map (algebraMap K L : K →* L) u) v) =
      symbol₂ u (Units.mk0 (Algebra.norm K (v : L)) (Algebra.norm_ne_zero_iff.mpr v.ne_zero)) :=
  milnorSimpleNorm_symbol₂_algebraMap_left _ _ _ u v

/-- **Right projection formula for `milnorK2Norm`**: for any $v \in L^\times$ and $u \in K^\times$,
$$N_{L/K}(\{v, u\}) = \{N_{L/K}(v), u\},$$
manifestly independent of the choice of primitive element. -/
theorem milnorK2Norm_symbol₂_algebraMap_right (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (v : Lˣ) (u : Kˣ) :
    milnorK2Norm K L (symbol₂ v (Units.map (algebraMap K L : K →* L) u)) =
      symbol₂ (Units.mk0 (Algebra.norm K (v : L)) (Algebra.norm_ne_zero_iff.mpr v.ne_zero)) u :=
  milnorSimpleNorm_symbol₂_algebraMap_right _ _ _ v u

end SimpleAndSeparableNorm

/-! ### Equicharacteristic DVR Completion Compatibility and Non-Vacuous Witness -/

section DVRCompatibility

/-- The Cohen formal Taylor jet homomorphism `IsDiscreteValuationRing.rationalAdicJet` from an
equicharacteristic DVR $R$ into $k\llbracket X \rrbracket$ is a local ring homomorphism. -/
theorem rationalAdicJet_isLocalHom {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra k R] (ϖ : R)
    (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[k] k) :
    IsLocalHom (IsDiscreteValuationRing.rationalAdicJet ϖ hϖ eRes).toRingHom where
  map_nonunit r hr := by
    change IsUnit (IsDiscreteValuationRing.rationalAdicJet ϖ hϖ eRes r) at hr
    rw [PowerSeries.isUnit_iff_constantCoeff,
      IsDiscreteValuationRing.constantCoeff_rationalAdicJet] at hr
    exact (IsLocalRing.residue_ne_zero_iff_isUnit r).mp fun h0 ↦ by
      have hq0 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r =
          (0 : R ⧸ IsLocalRing.maximalIdeal R) := by
        rw [← IsLocalRing.residue_def]
        exact h0
      exact hr.ne_zero (hq0 ▸ map_zero eRes)

/-- **Equicharacteristic DVR tame-symbol compatibility via Cohen Taylor jets**: for any
equicharacteristic DVR $R$ over a field $k$ with uniformizer $\varpi$, residue equivalence
$e_{\mathrm{Res}} : R / \mathfrak{m}_R \simeq_k k$, fraction field $K$, and fraction-field
extension $\psi_K : K \to k((X))$ of `IsDiscreteValuationRing.rationalAdicJet ϖ hϖ eRes`, the
graded tame symbol on $K$ agrees with the graded tame symbol on $k((X))$ with ramification
index $1$. -/
theorem dvrTame_adicCompletion {k R K : Type*} [Field k] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra k R] [Field K] [Algebra R K] [IsFractionRing R K]
    (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[k] k)
    (ψK : K →+* LaurentSeries k)
    (hcompat : ∀ r : R,
      ψK (algebraMap R K r) =
        algebraMap (PowerSeries k) (LaurentSeries k)
          (IsDiscreteValuationRing.rationalAdicJet ϖ hϖ eRes r))
    (n : ℕ) (x : MilnorKGroup K (n + 1)) :
    have : IsLocalHom (IsDiscreteValuationRing.rationalAdicJet ϖ hϖ eRes).toRingHom :=
      rationalAdicJet_isLocalHom ϖ hϖ eRes
    dvrTame (PowerSeries k) (LaurentSeries k) n (MilnorKGroup.map (n + 1) ψK x) =
      MilnorKGroup.map n
        (IsLocalRing.ResidueField.map
          (IsDiscreteValuationRing.rationalAdicJet ϖ hϖ eRes).toRingHom)
        (dvrTame R K n x) := by
  have : IsLocalHom (IsDiscreteValuationRing.rationalAdicJet ϖ hϖ eRes).toRingHom :=
    rationalAdicJet_isLocalHom ϖ hϖ eRes
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mpr hϖ
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hirr.ne_zero
  have hcomp := dvrTame_map_of_localHom
    (IsDiscreteValuationRing.rationalAdicJet ϖ hϖ eRes).toRingHom ψK hcompat hirr hπ n x
  have he1 : TauCeti.dvrAddVal (PowerSeries k)
      (Units.mk0 (ψK (algebraMap R K ϖ))
        ((map_ne_zero_iff ψK ψK.injective).mpr hπ)) = 1 := by
    have hX : Units.mk0 (ψK (algebraMap R K ϖ)) ((map_ne_zero_iff ψK ψK.injective).mpr hπ) =
        Units.mk0 (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X)
          ((map_ne_zero_iff (algebraMap (PowerSeries k) (LaurentSeries k))
            (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))).mpr
            (PowerSeries.irreducible_X).ne_zero) := by
      apply Units.ext
      change ψK (algebraMap R K ϖ) = algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X
      rw [hcompat ϖ, IsDiscreteValuationRing.rationalAdicJet_uniformizer]
    rw [hX]
    exact TauCeti.dvrAddVal_irreducible (PowerSeries k) PowerSeries.irreducible_X _
  rw [hcomp, he1, one_zsmul]

/-- **DVR tame-norm compatibility on unit-uniformizer pairs**: for a DVR $R$ with fraction field
$K$, a finite simple extension $L / K$ with presentation $e : \mathrm{AdjoinRoot}\; p \simeq_K L$,
any unit $u \in R^\times$, and any $v \in L^\times$ whose norm has $R$-valuation $1$, the tame
residue $\partial_R(N_{L/K}(\{u, v\}))$ recovers $\{\bar{u}\}$. -/
theorem dvrTame_milnorSimpleNorm_unit_uniformizer {R K L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    {p : K[X]} (hp : p.Monic) (hq : Irreducible p) (e : AdjoinRoot p ≃ₐ[K] L)
    (u : Rˣ) (v : Lˣ)
    (hv : TauCeti.dvrAddVal R
      (Units.mk0 (Algebra.norm K (v : L))
        (have : Module.Finite K (AdjoinRoot p) := hp.finite_adjoinRoot
         have : Module.Finite K L := Module.Finite.equiv e.toLinearEquiv
         Algebra.norm_ne_zero_iff.mpr v.ne_zero)) = 1) :
    dvrTame R K 1
        (milnorSimpleNorm hp hq e 2
          (symbol₂ (Units.map (algebraMap R L : R →* L) u) v)) =
      symbol₁ (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u) := by
  have : Module.Finite K (AdjoinRoot p) := hp.finite_adjoinRoot
  have : Module.Finite K L := Module.Finite.equiv e.toLinearEquiv
  have huL : Units.map (algebraMap R L : R →* L) u =
      Units.map (algebraMap K L : K →* L) (Units.map (algebraMap R K : R →* K) u) := by
    ext; exact IsScalarTower.algebraMap_apply R K L u
  rw [huL, milnorSimpleNorm_symbol₂_algebraMap_left, dvrTame_one_symbol₂]
  congr 1
  set nv := Units.mk0 (Algebra.norm K (v : L)) (Algebra.norm_ne_zero_iff.mpr v.ne_zero)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  have hdv : TauCeti.dvrAddVal R (nv * (Units.mk0 (algebraMap R K ϖ) hπ)⁻¹) = 0 := by
    rw [TauCeti.dvrAddVal_mul, TauCeti.dvrAddVal_inv,
      TauCeti.dvrAddVal_irreducible R hϖ hπ, hv, add_neg_cancel]
  obtain ⟨w, hw⟩ := (TauCeti.dvrAddVal_eq_zero_iff_mem_range_units_map R _).mp hdv
  have hnv : nv = Units.map (algebraMap R K : R →* K) w *
      Units.mk0 (algebraMap R K ϖ) hπ ^ (1 : ℤ) := by
    rw [zpow_one, hw, mul_assoc, inv_mul_cancel, mul_one]
  have ha : Units.map (algebraMap R K : R →* K) u =
      Units.map (algebraMap R K : R →* K) u * Units.mk0 (algebraMap R K ϖ) hπ ^ (0 : ℤ) := by
    simp
  rw [TauCeti.tameSymbol_of_irreducible R K hϖ hπ ha hnv]
  simp

/-- Non-vacuous witness over $\mathbb{Q}(X)$ showing nontriviality of `milnorPolyNorm` on the
quadratic extension $\mathbb{Q}(X)(\sqrt{-X})$ at the Steinberg symbol $\{-1, \sqrt{-X}\}$. -/
private theorem milnorPolyNorm_witness :
    let F := RatFunc ℚ
    let p : F[X] := Polynomial.X ^ 2 + Polynomial.C (RatFunc.X : F)
    have hp : p.Monic := Polynomial.monic_X_pow_add_C _ (by decide : 2 ≠ 0)
    have hq : Irreducible p := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by
        have hdeg : p.natDegree = 2 := by
          dsimp [p]; compute_degree!
        rw [hdeg]; decide)
        fun r hr ↦ by
          have hr_eval : r ^ 2 + (RatFunc.X : F) = 0 := by
            simpa [p, Polynomial.IsRoot] using hr
          have hr0 : r ≠ 0 := by
            intro h0; rw [h0, zero_pow (by decide), zero_add] at hr_eval
            exact RatFunc.X_ne_zero hr_eval
          have hsq : r ^ 2 = -(RatFunc.X : F) := eq_neg_of_add_eq_zero_left hr_eval
          have hdeg := congrArg RatFunc.intDegree hsq
          rw [sq, RatFunc.intDegree_mul hr0 hr0, RatFunc.intDegree_neg, RatFunc.intDegree_X]
            at hdeg
          omega
    have : Fact (Irreducible p) := ⟨hq⟩
    have hrt : AdjoinRoot.root p ≠ 0 := fun h0 ↦ by
      have hev := AdjoinRoot.eval₂_root p
      simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, h0,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hev
      exact RatFunc.X_ne_zero (AdjoinRoot.coe_injective'
        ((by simpa using hev : AdjoinRoot.of p (RatFunc.X : F) = 0).trans
          (map_zero (AdjoinRoot.of p)).symm))
    milnorPolyNorm hp hq 2
        (symbol₂ (Units.map (AdjoinRoot.of p : F →* AdjoinRoot p) (-1 : Fˣ))
          (Units.mk0 (AdjoinRoot.root p) hrt)) ≠ 0 := by
  intro F p hp hq _ hrt
  have : Fact (Irreducible p) := ⟨hq⟩
  have : Module.Finite F (AdjoinRoot p) := hp.finite_adjoinRoot
  have heq := milnorPolyNorm_symbol₂_algebraMap_left hp hq (-1 : Fˣ)
    (Units.mk0 (AdjoinRoot.root p) hrt)
  rw [heq]
  have hnorm : Algebra.norm F (AdjoinRoot.root p) = (RatFunc.X : F) := by
    have h0 := AdjoinRoot.norm_algebraMap_sub_root hp (0 : F)
    rw [map_zero, zero_sub] at h0
    have hneg : -AdjoinRoot.root p = algebraMap F (AdjoinRoot p) (-1) * AdjoinRoot.root p := by
      simp
    rw [hneg, map_mul, Algebra.norm_algebraMap,
      show Module.finrank F (AdjoinRoot p) = p.natDegree from by
        rw [(AdjoinRoot.powerBasis' hp).finrank]; rfl,
      show p.natDegree = 2 from by dsimp [p]; compute_degree!] at h0
    simpa [p] using h0
  have hu : Units.mk0 (Algebra.norm F ((Units.mk0 (AdjoinRoot.root p) hrt : (AdjoinRoot p)ˣ) :
        AdjoinRoot p))
      (Algebra.norm_ne_zero_iff.mpr hrt) =
      ratFuncPolyUnit (Polynomial.X_ne_zero : (Polynomial.X : ℚ[X]) ≠ 0) :=
    Units.ext (by simp [hnorm])
  rw [show Units.mk0 (Algebra.norm F ((Units.mk0 (AdjoinRoot.root p) hrt : (AdjoinRoot p)ˣ) :
      AdjoinRoot p)) _ = ratFuncPolyUnit (Polynomial.X_ne_zero : (Polynomial.X : ℚ[X]) ≠ 0) from hu]
  intro h0
  have htame := congrArg (ratFuncTame (Polynomial.irreducible_X (R := ℚ)) 1) h0
  have hsnoc : symbol₂ (-1 : Fˣ)
      (ratFuncPolyUnit (Polynomial.X_ne_zero : (Polynomial.X : ℚ[X]) ≠ 0)) =
      symbol (Fin.snoc (α := fun _ ↦ Fˣ)
        (fun _ : Fin 1 ↦ ratFuncPolyUnit (neg_ne_zero.mpr (one_ne_zero : (1 : ℚ[X]) ≠ 0)))
        (ratFuncPolyUnit (Polynomial.X_ne_zero : (Polynomial.X : ℚ[X]) ≠ 0))) := by
    have hu1 : (-1 : Fˣ) = ratFuncPolyUnit (neg_ne_zero.mpr (one_ne_zero : (1 : ℚ[X]) ≠ 0)) :=
      Units.ext (by simp)
    ext
    rw [coe_symbol₂, coe_symbol_snoc, symbol_single, coe_symbol₁, hu1]
  have : Fact (Irreducible (Polynomial.X : ℚ[X])) := ⟨Polynomial.irreducible_X⟩
  rw [hsnoc, ratFuncTame_symbolSnoc_polynomial_mk Polynomial.irreducible_X
    (fun _ : Fin 1 ↦ (-1 : ℚ[X]))
    (fun _ hdvd ↦ by
      have := Polynomial.natDegree_le_of_dvd hdvd (neg_ne_zero.mpr one_ne_zero)
      simp at this), map_zero] at htame
  have hunit : symbol (fun _ : Fin 1 ↦ Units.mk0 (AdjoinRoot.mk (Polynomial.X : ℚ[X]) (-1))
      (fun hz ↦ by
        have := Polynomial.natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp hz)
          (neg_ne_zero.mpr one_ne_zero)
        simp at this)) =
      symbol₁ (-1 : (AdjoinRoot (Polynomial.X : ℚ[X]))ˣ) := by
    rw [symbol_single]; congr 1; ext; simp
  rw [hunit] at htame
  have hdeg1 := congrArg (degreeOneAddEquiv (AdjoinRoot (Polynomial.X : ℚ[X]))).symm htame
  simp only [degreeOneAddEquiv_symm_symbol₁, map_zero] at hdeg1
  have h1 : (-1 : (AdjoinRoot (Polynomial.X : ℚ[X]))ˣ) = 1 := congrArg Additive.toMul hdeg1
  have h2 : (-1 : AdjoinRoot (Polynomial.X : ℚ[X])) = 1 := congrArg Units.val h1
  have h3 : (2 : AdjoinRoot (Polynomial.X : ℚ[X])) = 0 := by linear_combination -h2
  have h4 := AdjoinRoot.mk_eq_zero.mp (by rw [map_ofNat]; exact h3 :
    AdjoinRoot.mk (Polynomial.X : ℚ[X]) (2 : ℚ[X]) = 0)
  have h5 := Polynomial.natDegree_le_of_dvd h4 (by norm_num : (2 : ℚ[X]) ≠ 0)
  simp at h5

end DVRCompatibility

end PaperLib.MilnorK
