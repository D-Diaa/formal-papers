/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import PaperLib.Algebra.KTheory.Determinant.Splitting
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
public import PaperLib.Algebra.KTheory.ReducedK0.Basic
public import PaperLib.Algebra.KTheory.SteinbergGroup.FiniteFieldK2
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import PaperLib.NumberTheory.AlgebraicKTheory.MatsumotoSteinbergSymbol
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.PadicInt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic

/-!
# Quillen's Algebraic K-Theory of Finite Fields and Continuous Etale Cohomology

Bridges Quillen's computation of the algebraic K-theory of finite fields to canonical K-theory
carriers (`TauCeti.ExactK0`, `TauCeti.AlgebraicK1`, `PaperLib.Algebra.KTheory.AlgebraicK2`,
`MilnorK2`,
`MilnorKTheory.MilnorKGroup`), Adams operations `ψ^l` on symmetric and weighted Chern polynomial
rings, `p`-primary Sylow and `ℤ_[p]`-tensor decompositions, and continuous Galois cohomology
`H¹(zHat, ZModTwist χ n)` of finite-field Tate twists, all under standard Lean axioms.

## Main definitions

* `finiteFieldK0EquivInt`, `finiteFieldK1EquivUnits`, `finiteFieldK1EquivZMod`: low-degree
  identifications `K₀(Fq) ≃+ ℤ` and `K₁(Fq) ≃* Fqˣ ≃* ZMod (q - 1)`.
* `adamsPolyOp`, `adamsRootPolyOp`, `adamsZModHom`: Adams operations `ψ^l` on weighted Chern
  polynomials, symmetric root polynomials, and `ZMod (q ^ i - 1)`.
* `primaryComponentQuillenOddEquiv`, `padicIntTensorZModEquiv`: `p`-primary Sylow and
  `ℤ_[p]`-tensor identifications with `ZMod (p ^ padicValNat p (q ^ i - 1))`.
* `frobCyclotomicChar`, `frobCyclotomicTwistChar`: continuous cyclotomic Frobenius characters.
* `zHatZ1Equiv`, `zHatH1ZModTwistEquiv`: evaluation at `zHat.gen` for `Z¹` and `H¹`.

## Main results

* `subsingleton_finiteFieldK2`, `subsingleton_finiteFieldMilnorK2`,
  `subsingleton_finiteFieldMilnorKGroup`: vanishing of `K₂(Fq)` and higher Milnor K-groups.
* `adamsPolyOp_isWeightedHomogeneous`, `adamsRootPolyOp_isHomogeneous`,
  `adamsZModHom_frobenius_eq_id`: Adams eigenvalue laws and `ψ^q = id`.
* `card_primaryComponentQuillenOdd`, `subsingleton_primary_and_tensor_of_dvd`: exact `p`-primary
  order `p ^ v_p(q ^ i - 1)` and characteristic-`p` vanishing.
* `tateTwistCoinvariantsEquiv`, `zHatH1FrobCyclotomicCharEquiv`,
  `zHatH1EquivPadicIntTensorZMod`, `zHatContCohomologyOneEquiv`: coinvariant and `H¹` comparison.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) 96 (1972), 552–586.
* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. 55 (1979), 251–295.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, GSM 145, AMS, 2013.

## Tags

algebraic K-theory, finite fields, Adams operations, Milnor K-theory, continuous cohomology
-/

public section

open PaperLib.Algebra.KTheory

namespace PaperLib.NumberTheory.NumberField.DedekindKTheory

open PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
open NumberTheory.AlgebraicKTheory.MatsumotoSteinbergSymbol
open TauCeti
open scoped TensorProduct

universe u v

/-! ### 1. Low-degree finite-field K-theory bridged to canonical carriers -/

section LowDegreeKTheory

/-- Projective `K₀(Fq)` of any field `Fq` is canonically additively isomorphic to `ℤ` via rank. -/
noncomputable def finiteFieldK0EquivInt (Fq : Type u) [Field Fq] :
    ExactK0.{u} (finiteProjectiveModulesExactStructure Fq) ≃+ ℤ :=
  projectiveFinrankEquiv Fq

/-- Evaluation of `finiteFieldK0EquivInt Fq` on `[P]` equals `Module.finrank Fq P.obj`. -/
@[simp] theorem finiteFieldK0EquivInt_of (Fq : Type u) [Field Fq]
    (P : (finiteProjectiveModules Fq).FullSubcategory) :
    finiteFieldK0EquivInt Fq (ExactK0.of.{u, u, u + 1} P) = (Module.finrank Fq P.obj : ℤ) :=
  projectiveFinrankEquiv_of Fq P

/-- The inverse of `finiteFieldK0EquivInt Fq` equals `freeClassHom Fq`. -/
@[simp] theorem finiteFieldK0EquivInt_symm_apply (Fq : Type u) [Field Fq] (m : ℤ) :
    (finiteFieldK0EquivInt Fq).symm m = freeClassHom Fq m :=
  projectiveFinrankEquiv_symm_apply Fq m

/-- Reduced projective `K̃₀(Fq)` vanishes for every field `Fq`. -/
theorem subsingleton_finiteFieldReducedK0 (Fq : Type u) [Field Fq] :
    Subsingleton (ReducedProjectiveK0 Fq) := inferInstance

/-- Algebraic `K₁(Fq)` of any field `Fq` is multiplicatively isomorphic to `Fqˣ` via `det`. -/
noncomputable def finiteFieldK1EquivUnits (Fq : Type u) [Field Fq] : AlgebraicK1 Fq ≃* Fqˣ :=
  AlgebraicK1.detEquivOfField Fq

/-- Evaluation of `finiteFieldK1EquivUnits Fq` equals
`PaperLib.Algebra.KTheory.AlgebraicK1.det Fq`. -/
@[simp] theorem finiteFieldK1EquivUnits_apply (Fq : Type u) [Field Fq] (x : AlgebraicK1 Fq) :
    finiteFieldK1EquivUnits Fq x = PaperLib.Algebra.KTheory.AlgebraicK1.det Fq x :=
  AlgebraicK1.detEquivOfField_apply Fq x

/-- The inverse of `finiteFieldK1EquivUnits Fq` equals `AlgebraicK1.ofUnits Fq`. -/
@[simp] theorem finiteFieldK1EquivUnits_symm_apply (Fq : Type u) [Field Fq] (w : Fqˣ) :
    (finiteFieldK1EquivUnits Fq).symm w = AlgebraicK1.ofUnits Fq w :=
  AlgebraicK1.detEquivOfField_symm_apply Fq w

/-- For any finite field `Fq`, `K₁(Fq)` is multiplicatively isomorphic to
`Multiplicative (ZMod (Fintype.card Fq - 1))`. -/
noncomputable def finiteFieldK1EquivZMod (Fq : Type u) [Field Fq] [Fintype Fq] :
    AlgebraicK1 Fq ≃* Multiplicative (ZMod (Fintype.card Fq - 1)) :=
  (finiteFieldK1EquivUnits Fq).trans ((quillenK1UnitsEquiv Fq).symm.trans
    (AddEquiv.toMultiplicative
      (ZMod.ringEquivCongr (adamsOrder_weight_one Fintype.one_lt_card).2).toAddEquiv))

/-- For every finite field `Fq`, `AlgebraicK1 Fq` is finite and cyclic of order
`Fintype.card Fq - 1`. -/
theorem isCyclic_and_card_finiteFieldK1 (Fq : Type u) [Field Fq] [Fintype Fq] :
    Finite (AlgebraicK1 Fq) ∧ IsCyclic (AlgebraicK1 Fq) ∧
      Nat.card (AlgebraicK1 Fq) = Fintype.card Fq - 1 := by
  refine ⟨Finite.of_equiv Fqˣ (finiteFieldK1EquivUnits Fq).symm.toEquiv,
    isCyclic_of_surjective (finiteFieldK1EquivUnits Fq).symm
      (finiteFieldK1EquivUnits Fq).symm.surjective, ?_⟩
  rw [Nat.card_congr (finiteFieldK1EquivUnits Fq).toEquiv, Nat.card_units, Nat.card_eq_fintype_card]

/-- Steinberg's vanishing theorem: `PaperLib.Algebra.KTheory.AlgebraicK2 Fq` is a subsingleton for
every finite
field `Fq`. -/
theorem subsingleton_finiteFieldK2 (Fq : Type u) [Field Fq] [Finite Fq] :
    Subsingleton (AlgebraicK2 Fq) :=
  PaperLib.AlgebraicKTheory.subsingleton_algebraicK2_of_finite_field_proof Fq

/-- Every element of `AlgebraicK2 Fq` equals `1` for a finite field `Fq`. -/
theorem algebraicK2_eq_one_of_finite (Fq : Type u) [Field Fq] [Finite Fq] (x : AlgebraicK2 Fq) :
    x = 1 := @Subsingleton.elim _ (subsingleton_finiteFieldK2 Fq) x 1

/-- Matsumoto–Milnor `K₂(Fq)` is a subsingleton for every finite field `Fq`. -/
theorem subsingleton_finiteFieldMilnorK2 (Fq : Type u) [Field Fq] [Finite Fq] :
    Subsingleton (MilnorK2 Fq) := subsingleton_milnorK2_of_finite Fq

/-- Every higher graded Milnor K-group `MilnorKTheory.MilnorKGroup Fq n` (`n ≥ 2`) is a
subsingleton for every finite field `Fq`. -/
theorem subsingleton_finiteFieldMilnorKGroup (Fq : Type u) [Field Fq] [Finite Fq] {n : ℕ}
    (hn : 2 ≤ n) : Subsingleton (MilnorKTheory.MilnorKGroup Fq n) :=
  ⟨fun x y ↦ (MilnorKTheory.eq_zero_of_two_le_of_finite hn x).trans
    (MilnorKTheory.eq_zero_of_two_le_of_finite hn y).symm⟩

end LowDegreeKTheory

/-! ### 2. Adams operations `ψ^l` and homotopy-fiber difference complex -/

section AdamsOperations

/-- The Adams operation `ψ^l` on the weighted Chern polynomial ring `MvPolynomial ℕ R`, acting on
the degree-`2i` generator `X i` by multiplication by `(l : R) ^ i`. -/
noncomputable def adamsPolyOp (R : Type u) [CommRing R] (l : ℕ) :
    MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  MvPolynomial.aeval (fun i ↦ (l : R) ^ i • MvPolynomial.X i)

/-- Action of `adamsPolyOp R l` on the weight-`i` generator `MvPolynomial.X i`. -/
@[simp] theorem adamsPolyOp_X (R : Type u) [CommRing R] (l i : ℕ) :
    adamsPolyOp R l (MvPolynomial.X i) = (l : R) ^ i • MvPolynomial.X i := MvPolynomial.aeval_X _ i

/-- Normalization of the Adams operation: `ψ^1 = id` on `MvPolynomial ℕ R`. -/
theorem adamsPolyOp_one (R : Type u) [CommRing R] :
    adamsPolyOp R 1 = AlgHom.id R (MvPolynomial ℕ R) :=
  MvPolynomial.algHom_ext fun i ↦ by simp

/-- Multiplicativity of Adams operations: `ψ^{l₁} ∘ ψ^{l₂} = ψ^{l₁ l₂}` on `MvPolynomial ℕ R`. -/
theorem adamsPolyOp_comp (R : Type u) [CommRing R] (l₁ l₂ : ℕ) :
    (adamsPolyOp R l₁).comp (adamsPolyOp R l₂) = adamsPolyOp R (l₁ * l₂) :=
  MvPolynomial.algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, adamsPolyOp_X, map_smul, smul_smul, Nat.cast_mul, mul_pow]
    rw [mul_comm ((l₁ : R) ^ i)]

/-- Eigenvalue law on weight-`i` (cohomological degree-`2i`) homogeneous classes:
`ψ^l(f) = l ^ i • f` whenever `MvPolynomial.IsWeightedHomogeneous id f i`. -/
theorem adamsPolyOp_isWeightedHomogeneous {R : Type u} [CommRing R]
    {f : MvPolynomial ℕ R} {i : ℕ} (hf : MvPolynomial.IsWeightedHomogeneous id f i) (l : ℕ) :
    adamsPolyOp R l f = (l : R) ^ i • f := by
  have heval_mon : ∀ d ∈ f.support,
      adamsPolyOp R l (MvPolynomial.monomial d (f.coeff d)) =
        (l : R) ^ i • MvPolynomial.monomial d (f.coeff d) := by
    intro d hd
    have hd_wt : Finsupp.weight (id : ℕ → ℕ) d = i := by
      by_contra hne; exact (MvPolynomial.mem_support_iff.mp hd) (hf.coeff_eq_zero d hne)
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, map_finsuppProd, MvPolynomial.smul_eq_C_mul, ← mul_assoc,
      mul_comm (MvPolynomial.C ((l : R) ^ i)), mul_assoc]
    congr 1
    have hterm : ∀ k e : ℕ, adamsPolyOp R l (MvPolynomial.X k ^ e) =
        MvPolynomial.C ((l : R) ^ (k * e)) * MvPolynomial.X k ^ e := fun k e ↦ by
      rw [map_pow, adamsPolyOp_X, MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow, ← pow_mul]
    simp_rw [hterm]
    rw [Finsupp.prod_mul, ← map_finsuppProd, ← hd_wt]
    congr 2; simp only [Finsupp.weight_apply, Finsupp.sum, id_eq, smul_eq_mul]
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Finset.sum_congr rfl heval_mon, ← Finset.smul_sum, ← f.as_sum]

/-- The Adams operation `ψ^l` on the polynomial ring `MvPolynomial σ R` of Chern roots, scaling
each root `X j` by `l`. -/
noncomputable def adamsRootPolyOp (R : Type u) (σ : Type v) [CommRing R] (l : ℕ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval (fun j ↦ (l : R) • MvPolynomial.X j)

/-- Action of `adamsRootPolyOp R σ l` on a Chern root generator `MvPolynomial.X j`. -/
@[simp] theorem adamsRootPolyOp_X (R : Type u) (σ : Type v) [CommRing R] (l : ℕ) (j : σ) :
    adamsRootPolyOp R σ l (MvPolynomial.X j) = (l : R) • MvPolynomial.X j :=
      MvPolynomial.aeval_X _ j

/-- Normalization of the Chern-root Adams operation: `ψ^1 = id`. -/
theorem adamsRootPolyOp_one (R : Type u) (σ : Type v) [CommRing R] :
    adamsRootPolyOp R σ 1 = AlgHom.id R (MvPolynomial σ R) :=
  MvPolynomial.algHom_ext fun j ↦ by simp

/-- Multiplicativity of the Chern-root Adams operation: `ψ^{l₁} ∘ ψ^{l₂} = ψ^{l₁ l₂}`. -/
theorem adamsRootPolyOp_comp (R : Type u) (σ : Type v) [CommRing R] (l₁ l₂ : ℕ) :
    (adamsRootPolyOp R σ l₁).comp (adamsRootPolyOp R σ l₂) = adamsRootPolyOp R σ (l₁ * l₂) :=
  MvPolynomial.algHom_ext fun j ↦ by
    simp only [AlgHom.comp_apply, adamsRootPolyOp_X, map_smul, smul_smul, Nat.cast_mul]
    rw [mul_comm (l₁ : R)]

/-- On any homogeneous polynomial `F` of degree `i` (topological degree `2i`),
`adamsRootPolyOp R σ l F = l ^ i • F`. -/
theorem adamsRootPolyOp_isHomogeneous {R : Type u} {σ : Type v} [CommRing R]
    {F : MvPolynomial σ R} {i : ℕ} (hF : F.IsHomogeneous i) (l : ℕ) :
    adamsRootPolyOp R σ l F = (l : R) ^ i • F := by
  have h := hF.aeval_smul (l : R) (MvPolynomial.X : σ → MvPolynomial σ R)
  rw [MvPolynomial.aeval_X_left, AlgHom.id_apply] at h; exact h

/-- The induced weight-`i` Adams operation `ψ^l` on `ZMod (q ^ i - 1)`, acting as multiplication by
the eigenvalue `(l : ZMod (q ^ i - 1)) ^ i`. -/
@[expose] def adamsZModHom (q i l : ℕ) : ZMod (q ^ i - 1) →+ ZMod (q ^ i - 1) :=
  AddMonoidHom.mulLeft ((l : ZMod (q ^ i - 1)) ^ i)

/-- Eigenvalue formula for `adamsZModHom`: `ψ^l(x) = l ^ i * x` on `ZMod (q ^ i - 1)`. -/
@[simp] theorem adamsZModHom_apply (q i l : ℕ) (x : ZMod (q ^ i - 1)) :
    adamsZModHom q i l x = (l : ZMod (q ^ i - 1)) ^ i * x := rfl

/-- `adamsZModHom q i 1 = id` on `ZMod (q ^ i - 1)`. -/
theorem adamsZModHom_one (q i : ℕ) :
    adamsZModHom q i 1 = AddMonoidHom.id (ZMod (q ^ i - 1)) := by ext x; simp

/-- Composition law `ψ^{l₁} ∘ ψ^{l₂} = ψ^{l₁ l₂}` on `ZMod (q ^ i - 1)`. -/
theorem adamsZModHom_comp (q i l₁ l₂ : ℕ) :
    (adamsZModHom q i l₁).comp (adamsZModHom q i l₂) = adamsZModHom q i (l₁ * l₂) := by
  ext x; simp only [AddMonoidHom.comp_apply, adamsZModHom_apply, Nat.cast_mul, mul_pow]; ring

/-- Frobenius compatibility on `K_{2i - 1}(𝔽_q) ≃ ZMod (q ^ i - 1)`: `ψ^q = id` for `2 ≤ q`
and `1 ≤ i`. -/
theorem adamsZModHom_frobenius_eq_id {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) :
    adamsZModHom q i q = AddMonoidHom.id (ZMod (q ^ i - 1)) := by
  have hadd : (adamsOrder q i : ZMod (q ^ i - 1)) + 1 = (q : ZMod (q ^ i - 1)) ^ i := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod (q ^ i - 1)) (one_le_adamsOrder hq hi).2.2
    simpa [Nat.cast_add, Nat.cast_pow] using hcast
  have hqi : (q : ZMod (q ^ i - 1)) ^ i = 1 := by
    rw [← hadd, show adamsOrder q i = q ^ i - 1 from rfl, ZMod.natCast_self, zero_add]
  ext x; simp [hqi]


end AdamsOperations

/-! ### 3. `p`-primary Sylow component and exact `ℤ_[p]`-tensor order `|q^i - 1|_p⁻¹` -/

section PrimaryAndTensor

/-- For every prime `p` and nonzero `n : ℕ`, the `p`-primary component of `ZMod n` is additively
isomorphic to `ZMod (p ^ padicValNat p n)`. -/
noncomputable def primaryComponentZModEquiv (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    AddCommGroup.primaryComponent (ZMod n) p ≃+ ZMod (p ^ padicValNat p n) := by
  classical
  have hp : p.Prime := Fact.out
  set k := padicValNat p n; set m := n.divMaxPow p
  have hmul : m * p ^ k = n := Nat.divMaxPow_mul_pow_padicValNat p n
  have hndvd : ¬ p ∣ m := Nat.not_dvd_divMaxPow hp.one_lt hn
  have hm0 : m ≠ 0 := fun hm ↦ hn (by rw [← hmul, hm, zero_mul])
  have : NeZero n := ⟨hn⟩; have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let toPrim : ZMod (p ^ k) →+ AddCommGroup.primaryComponent (ZMod n) p :=
    AddMonoidHom.codRestrict (ZMod.lift (p ^ k) ⟨zmultiplesHom (ZMod n) (m : ZMod n), by
      rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm,
        hmul, ZMod.natCast_self]⟩) (AddCommGroup.primaryComponent (ZMod n) p) fun x ↦
      AddCommGroup.mem_primaryComponent.mpr ⟨k, by
        rw [← map_nsmul, show (p ^ k) • x = 0 by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul],
          map_zero]⟩
  have hinj : Function.Injective toPrim := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    have hval : ((a : ZMod n) * (m : ZMod n)) = 0 := by
      simpa [toPrim, ZMod.lift_coe, zmultiplesHom_apply, zsmul_eq_mul] using congrArg Subtype.val hx
    have hcast : ((a * (m : ℤ) : ℤ) : ZMod n) = 0 := by simpa [Int.cast_mul] using hval
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast
    rw [show (n : ℤ) = (p ^ k : ℤ) * (m : ℤ) from
      by exact_mod_cast (hmul.symm.trans (mul_comm m (p ^ k)))] at hcast
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a (p ^ k)).mpr
      ((mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hm0)).mp hcast)
  have hsurj : Function.Surjective toPrim := by
    rintro ⟨x, hx⟩
    obtain ⟨r, hr⟩ := AddCommGroup.mem_primaryComponent.mp hx
    have hcopr : Nat.Coprime (p ^ r) m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left r
    let u := Nat.gcdA (p ^ r) m; let v := Nat.gcdB (p ^ r) m
    have hbez : (1 : ℤ) = (p ^ r : ℤ) * u + (m : ℤ) * v := by
      simpa [hcopr.gcd_eq_one] using Nat.gcd_eq_gcd_ab (p ^ r) m
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective x
    refine ⟨((v * b : ℤ) : ZMod (p ^ k)), Subtype.ext ?_⟩
    have hleft : (toPrim ((v * b : ℤ) : ZMod (p ^ k)) : ZMod n) =
        ((v * b : ℤ) : ZMod n) * (m : ZMod n) := by
      change ZMod.lift (p ^ k) _ ((v * b : ℤ) : ZMod (p ^ k)) = _
      rw [ZMod.lift_coe, zmultiplesHom_apply, zsmul_eq_mul]
    have hr' : ((p ^ r : ℤ) : ZMod n) * (b : ZMod n) = 0 := by
      rw [nsmul_eq_mul] at hr; simpa [Int.cast_natCast] using hr
    have hmv : (m : ZMod n) * (v : ZMod n) = 1 - ((p ^ r : ℤ) : ZMod n) * (u : ZMod n) := by
      have hc := congrArg (Int.cast : ℤ → ZMod n) (show (m : ℤ) * v = 1 - (p ^ r : ℤ) * u by
        linarith)
      simpa [Int.cast_mul, Int.cast_natCast, Int.cast_sub] using hc
    rw [hleft]
    calc ((v * b : ℤ) : ZMod n) * (m : ZMod n)
        = ((m : ZMod n) * (v : ZMod n)) * (b : ZMod n) := by push_cast; ring
      _ = (1 - ((p ^ r : ℤ) : ZMod n) * (u : ZMod n)) * (b : ZMod n) := by rw [hmv]
      _ = (b : ZMod n) - (u : ZMod n) * (((p ^ r : ℤ) : ZMod n) * (b : ZMod n)) := by ring
      _ = (b : ZMod n) := by rw [hr', mul_zero, sub_zero]
  exact (AddEquiv.ofBijective toPrim ⟨hinj, hsurj⟩).symm

/-- For every prime `p`, `2 ≤ q`, and `1 ≤ i`, the `p`-primary Sylow component of
`ZMod (q ^ i - 1)` is additively isomorphic to `ZMod (p ^ padicValNat p (q ^ i - 1))`. -/
noncomputable def primaryComponentQuillenOddEquiv (p : ℕ) [Fact p.Prime] {q i : ℕ}
    (hq : 2 ≤ q) (hi : 1 ≤ i) :
    AddCommGroup.primaryComponent (ZMod (q ^ i - 1)) p ≃+
      ZMod (p ^ padicValNat p (q ^ i - 1)) :=
  primaryComponentZModEquiv p (by
    have h1 := (one_le_adamsOrder hq hi).2.1; change adamsOrder q i ≠ 0; omega)

/-- Exact `p`-primary cardinality of `K_{2i - 1}(𝔽_q)`:
`Nat.card (AddCommGroup.primaryComponent (ZMod (q ^ i - 1)) p) = p ^ padicValNat p (q ^ i - 1)`. -/
theorem card_primaryComponentQuillenOdd (p : ℕ) [Fact p.Prime] {q i : ℕ}
    (hq : 2 ≤ q) (hi : 1 ≤ i) :
    Nat.card (AddCommGroup.primaryComponent (ZMod (q ^ i - 1)) p) =
      p ^ padicValNat p (q ^ i - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ padicValNat p (q ^ i - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_congr (primaryComponentQuillenOddEquiv p hq hi).toEquiv, Nat.card_zmod]

/-- Canonical additive isomorphism between the `p`-adic localization `ℤ_[p] ⊗[ℤ] ZMod (q ^ i - 1)`
and the étale Tate coinvariant quotient `ℤ_[p] ⧸ etaleTateIdeal p q i`. -/
noncomputable def padicIntTensorZModEquivEtale (p : ℕ) [Fact p.Prime] {q i : ℕ}
    (hq : 2 ≤ q) (hi : 1 ≤ i) :
    (ℤ_[p] ⊗[ℤ] ZMod (q ^ i - 1)) ≃+ (ℤ_[p] ⧸ etaleTateIdeal p q i) := by
  have hpos : 1 ≤ adamsOrder q i := (one_le_adamsOrder hq hi).2.1
  have : NeZero (q ^ i - 1) := ⟨by change adamsOrder q i ≠ 0; omega⟩
  let qMod : ZMod (q ^ i - 1) →+ (ℤ_[p] ⧸ etaleTateIdeal p q i) :=
    ZMod.lift (q ^ i - 1) ⟨zmultiplesHom _ 1, by
      rw [zmultiplesHom_apply, natCast_zsmul, nsmul_one]
      change Ideal.Quotient.mk (etaleTateIdeal p q i) ((adamsOrder q i : ℕ) : ℤ_[p]) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_singleton _)⟩
  let bil : ℤ_[p] →ₗ[ℤ] ZMod (q ^ i - 1) →ₗ[ℤ] (ℤ_[p] ⧸ etaleTateIdeal p q i) :=
    { toFun := fun r ↦
        { toFun := fun x ↦ Ideal.Quotient.mk _ r * qMod x
          map_add' := fun x y ↦ by rw [map_add, mul_add]
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply]; rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul]; ring }
      map_add' := fun r s ↦ LinearMap.ext fun x ↦ by simp [map_add, add_mul]
      map_smul' := fun c r ↦ LinearMap.ext fun x ↦ by simp [zsmul_eq_mul, mul_assoc] }
  let fwd : (ℤ_[p] ⊗[ℤ] ZMod (q ^ i - 1)) →+ (ℤ_[p] ⧸ etaleTateIdeal p q i) :=
    (TensorProduct.lift bil).toAddMonoidHom
  let bwd0 : ℤ_[p] →+ (ℤ_[p] ⊗[ℤ] ZMod (q ^ i - 1)) :=
    ⟨⟨fun r ↦ r ⊗ₜ[ℤ] (1 : ZMod (q ^ i - 1)), TensorProduct.zero_tmul _ _⟩,
      fun r s ↦ TensorProduct.add_tmul r s 1⟩
  let bwd : (ℤ_[p] ⧸ etaleTateIdeal p q i) →+ (ℤ_[p] ⊗[ℤ] ZMod (q ^ i - 1)) :=
    QuotientAddGroup.lift (etaleTateIdeal p q i).toAddSubgroup bwd0 fun r hr ↦ by
      change r ∈ Ideal.span {((adamsOrder q i : ℕ) : ℤ_[p])} at hr
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨s, rfl⟩ := hr
      change ((adamsOrder q i : ℕ) • s) ⊗ₜ[ℤ] (1 : ZMod (q ^ i - 1)) = 0
      rw [← Nat.cast_smul_eq_nsmul ℤ (adamsOrder q i) s, TensorProduct.smul_tmul,
        Nat.cast_smul_eq_nsmul, nsmul_one, show (adamsOrder q i : ZMod (q ^ i - 1)) = 0 from
          ZMod.natCast_self (q ^ i - 1), TensorProduct.tmul_zero]
  refine AddMonoidHom.toAddEquiv fwd bwd (AddMonoidHom.ext fun t ↦ ?_)
    (AddMonoidHom.ext fun qx ↦ ?_)
  · induction t using TensorProduct.inductionOn with
    | tmul r x =>
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      have hqmod : qMod (a : ZMod (q ^ i - 1)) = Ideal.Quotient.mk _ (a : ℤ_[p]) := by
        rw [ZMod.lift_coe, zmultiplesHom_apply, zsmul_one]; rfl
      have hfwd : fwd (r ⊗ₜ[ℤ] (a : ZMod (q ^ i - 1))) =
          Ideal.Quotient.mk (etaleTateIdeal p q i) (r * (a : ℤ_[p])) := by
        change Ideal.Quotient.mk _ r * qMod (a : ZMod (q ^ i - 1)) = _; rw [hqmod, ← map_mul]
      change bwd (fwd (r ⊗ₜ[ℤ] (a : ZMod (q ^ i - 1)))) = r ⊗ₜ[ℤ] (a : ZMod (q ^ i - 1))
      rw [hfwd]
      change (r * (a : ℤ_[p])) ⊗ₜ[ℤ] (1 : ZMod (q ^ i - 1)) = r ⊗ₜ[ℤ] (a : ZMod (q ^ i - 1))
      rw [mul_comm r _, ← zsmul_eq_mul, TensorProduct.smul_tmul, zsmul_one]
    | add x y hx hy => simp [map_add, hx, hy]
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective qx
    have hq1 : qMod 1 = 1 := by
      rw [show (1 : ZMod (q ^ i - 1)) = ((1 : ℤ) : ZMod (q ^ i - 1)) by simp,
        ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]
    change Ideal.Quotient.mk (etaleTateIdeal p q i) r * qMod 1 =
      Ideal.Quotient.mk (etaleTateIdeal p q i) r; rw [hq1, mul_one]

/-- Exact `ℤ_[p]`-tensor identification
`(ℤ_[p] ⊗[ℤ] ZMod (q ^ i - 1)) ≃+ ZMod (p ^ padicValNat p (q ^ i - 1))`
bridged via `quillenEtaleEquiv`. -/
noncomputable def padicIntTensorZModEquiv (p : ℕ) [Fact p.Prime] {q i : ℕ}
    (hq : 2 ≤ q) (hi : 1 ≤ i) :
    (ℤ_[p] ⊗[ℤ] ZMod (q ^ i - 1)) ≃+ ZMod (p ^ padicValNat p (q ^ i - 1)) :=
  (padicIntTensorZModEquivEtale p hq hi).trans (quillenEtaleEquiv p hq hi).toAddEquiv

/-- Exact `ℤ_[p]`-tensor order equals `p ^ padicValNat p (q ^ i - 1)`. -/
theorem card_padicIntTensorZMod (p : ℕ) [Fact p.Prime] {q i : ℕ}
    (hq : 2 ≤ q) (hi : 1 ≤ i) :
    Nat.card (ℤ_[p] ⊗[ℤ] ZMod (q ^ i - 1)) = p ^ padicValNat p (q ^ i - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ padicValNat p (q ^ i - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_congr (padicIntTensorZModEquiv p hq hi).toEquiv, Nat.card_zmod]

/-- Characteristic-`p` vanishing: when `p ∣ q`, both the `p`-primary component of
`ZMod (q ^ i - 1)` and `ℤ_[p] ⊗[ℤ] ZMod (q ^ i - 1)` are `Subsingleton`. -/
theorem subsingleton_primary_and_tensor_of_dvd (p : ℕ) [Fact p.Prime] {q i : ℕ}
    (hq : 2 ≤ q) (hi : 1 ≤ i) (hpq : p ∣ q) :
    Subsingleton (AddCommGroup.primaryComponent (ZMod (q ^ i - 1)) p) ∧
      Subsingleton (ℤ_[p] ⊗[ℤ] ZMod (q ^ i - 1)) := by
  have hndvd := (etaleTateIdeal_char_prime_vanishing p hq hi hpq).1
  have hval0 : padicValNat p (q ^ i - 1) = 0 := by
    change padicValNat p (adamsOrder q i) = 0
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd]
  have hsub_zmod : Subsingleton (ZMod (p ^ padicValNat p (q ^ i - 1))) := by
    rw [hval0, pow_zero]; infer_instance
  exact ⟨(Equiv.subsingleton_congr (primaryComponentQuillenOddEquiv p hq hi).toEquiv).mpr hsub_zmod,
    (Equiv.subsingleton_congr (padicIntTensorZModEquiv p hq hi).toEquiv).mpr hsub_zmod⟩

end PrimaryAndTensor

/-! ### 4. Cyclotomic Frobenius character, Tate-twist coinvariants, and `H¹(zHat, ZModTwist)` -/

section GaloisCohomology

private lemma isUnit_natCast_padicInt (p q : ℕ) [Fact p.Prime] (hqp : ¬ p ∣ q) :
    IsUnit (q : ℤ_[p]) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hqp))

/-- The continuous cyclotomic Frobenius character `zHat →ₜ* ℤ_[p]ˣ` sending the topological
generator `zHat.gen` to `(q : ℤ_[p])` when `¬ p ∣ q`. -/
noncomputable def frobCyclotomicChar (p q : ℕ) [Fact p.Prime] (hqp : ¬ p ∣ q) :
    zHat.{u}.toProfinite.toTop →ₜ* ℤ_[p]ˣ :=
  zHat.lift (isUnit_natCast_padicInt p q hqp).unit

/-- Evaluation of `frobCyclotomicChar p q hqp` at `zHat.gen` equals `(q : ℤ_[p])`. -/
@[simp] theorem frobCyclotomicChar_gen (p q : ℕ) [Fact p.Prime] (hqp : ¬ p ∣ q) :
    ((frobCyclotomicChar.{u} p q hqp zHat.gen : ℤ_[p]ˣ) : ℤ_[p]) = q := by
  rw [frobCyclotomicChar, zHat.lift_gen]; rfl

/-- The weight-`i` continuous cyclotomic Frobenius character `zHat →ₜ* ℤ_[p]ˣ` sending
`zHat.gen` to `(q : ℤ_[p]) ^ i` when `¬ p ∣ q`. -/
noncomputable def frobCyclotomicTwistChar (p q i : ℕ) [Fact p.Prime] (hqp : ¬ p ∣ q) :
    zHat.{u}.toProfinite.toTop →ₜ* ℤ_[p]ˣ :=
  zHat.lift ((isUnit_natCast_padicInt p q hqp).unit ^ i)

/-- Evaluation of `frobCyclotomicTwistChar p q i hqp` at `zHat.gen` equals `(q : ℤ_[p]) ^ i`. -/
@[simp]
theorem frobCyclotomicTwistChar_gen (p q i : ℕ) [Fact p.Prime] (hqp : ¬ p ∣ q) :
    ((frobCyclotomicTwistChar.{u} p q i hqp zHat.gen : ℤ_[p]ˣ) : ℤ_[p]) = (q : ℤ_[p]) ^ i := by
  rw [frobCyclotomicTwistChar, zHat.lift_gen, Units.val_pow_eq_pow_val]; rfl

/-- At weight `i = 1`, `frobCyclotomicTwistChar` coincides with `frobCyclotomicChar`. -/
theorem frobCyclotomicTwistChar_one (p q : ℕ) [Fact p.Prime] (hqp : ¬ p ∣ q) :
    frobCyclotomicTwistChar.{u} p q 1 hqp = frobCyclotomicChar.{u} p q hqp := by
  apply zHat.hom_ext; simp [frobCyclotomicTwistChar, frobCyclotomicChar]

/-- Tate-twist coinvariants `ℤ_[p](i) / (q ^ i - 1) ℤ_[p](i)` are isomorphic to
`ZMod (p ^ padicValNat p (q ^ i - 1))` for `2 ≤ q` and `1 ≤ i`. -/
noncomputable def tateTwistCoinvariantsEquiv (p q i : ℕ) [Fact p.Prime]
    (hq : 2 ≤ q) (hi : 1 ≤ i) :
    (ℤ_[p] ⧸ Ideal.span {((q : ℤ_[p]) ^ i - 1)}) ≃+ ZMod (p ^ padicValNat p (q ^ i - 1)) :=
  (Ideal.quotEquivOfEq (by
    rw [← (isUnit_adamsOrder_padicInt_iff p hq hi).1]; rfl)).toAddEquiv.trans
    (quillenEtaleEquiv p hq hi).toAddEquiv

private lemma zHat_dense_closure_gen :
    (Subgroup.closure ({zHat.gen} : Set zHat.{u}.toProfinite.toTop)).topologicalClosure = ⊤ := by
  have hsub : Set.range (zHat.ofInt.{u}) ⊆
      (Subgroup.closure ({zHat.gen} : Set zHat.{u}.toProfinite.toTop) :
        Set zHat.{u}.toProfinite.toTop) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective z
    rw [zHat.ofInt_ofAdd]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) k
  rw [eq_top_iff]; intro x _
  exact closure_mono hsub (zHat.denseRange_ofInt.closure_range ▸ Set.mem_univ x)

private lemma zHat_z1_evGen_bijective (p : ℕ) [Fact p.Prime]
    (χ : zHat.{u}.toProfinite.toTop →ₜ* ℤ_[p]ˣ) (n : ℕ) :
    Function.Bijective
      ({ toFun := fun c : ContCohomology.Z1 zHat.{u}.toProfinite.toTop (ZModTwist χ n) ↦
          c.1 zHat.gen
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl } :
        ContCohomology.Z1 zHat.{u}.toProfinite.toTop (ZModTwist χ n) →+ ZModTwist χ n) := by
  have hp : p.Prime := Fact.out; let G := zHat.{u}.toProfinite.toTop; let M := ZModTwist χ n
  let u0 : ZMod (p ^ n) := charScalar χ n zHat.gen
  let uUnit : (ZMod (p ^ n))ˣ := (isUnit_charScalar χ n zHat.gen).unit
  let d : ℕ := orderOf uUnit
  have hud : uUnit ^ d = 1 := pow_orderOf_eq_one uUnit
  have hu0_eq : u0 = (uUnit : ZMod (p ^ n)) := rfl
  have hu0_pow : u0 ^ d = 1 := by rw [hu0_eq, ← Units.val_pow_eq_pow_val, hud, Units.val_one]
  let N : ℕ+ := ⟨d * p ^ n, Nat.mul_pos (orderOf_pos uUnit) (pow_pos hp.pos n)⟩
  have hsum_d : (∑ j ∈ Finset.range (d * p ^ n), u0 ^ j) = 0 := by
    have hstep : ∀ m : ℕ, (∑ j ∈ Finset.range (d * m), u0 ^ j) =
        ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range d, u0 ^ (d * k + j) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    rw [hstep (p ^ n), Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [pow_add, pow_mul, hu0_pow, one_pow, one_mul], Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hpow_mul : ∀ t : ℕ, uUnit ^ (t * (N : ℕ)) = 1 := fun t ↦ by
    rw [mul_comm, show (N : ℕ) = d * p ^ n from rfl, pow_mul, pow_mul, hud, one_pow, one_pow]
  have hu0_mul : ∀ t : ℕ, u0 ^ (t * (N : ℕ)) = 1 := fun t ↦ by
    rw [hu0_eq, ← Units.val_pow_eq_pow_val, hpow_mul t, Units.val_one]
  let s : ZMod N → ZMod (p ^ n) := fun k ↦ ∑ j ∈ Finset.range k.val, u0 ^ j
  have hs_add : ∀ a b : ZMod N, s (a + b) = u0 ^ a.val * s b + s a := fun a b ↦ by
    have hpow_period : ∀ t : ℕ, (∑ j ∈ Finset.range (t * N), u0 ^ j) = 0 := fun t ↦ by
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Nat.succ_mul, Finset.sum_range_add, iht, zero_add]
        simp_rw [pow_add, hu0_mul t, one_mul]; exact hsum_d
    have hdiv := Nat.div_add_mod (a.val + b.val) N
    have hq : a.val + b.val = (a + b).val + ((a.val + b.val) / N) * N := by
      rw [ZMod.val_add]; linarith
    have h1 : (∑ j ∈ Finset.range (a.val + b.val), u0 ^ j) =
      ∑ j ∈ Finset.range (a + b).val, u0 ^ j := by
      rw [hq, Finset.sum_range_add]; simp_rw [pow_add, ← Finset.mul_sum, hpow_period, mul_zero,
        add_zero]
    dsimp [s]; rw [← h1, Finset.sum_range_add]; simp_rw [pow_add, ← Finset.mul_sum]; ring
  let : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  let pi : G →ₜ* Multiplicative (ZMod N) := zHat.lift (Multiplicative.ofAdd (1 : ZMod N))
  have hpi_gen : pi zHat.gen = Multiplicative.ofAdd (1 : ZMod N) := zHat.lift_gen _
  let φZ : Multiplicative (ZMod N) →* (ZMod (p ^ n))ˣ :=
    { toFun := fun k ↦ uUnit ^ (Multiplicative.toAdd k).val, map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) N
        have hq : (Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val =
            (Multiplicative.toAdd a + Multiplicative.toAdd b).val +
              (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) / N) * N := by
          rw [ZMod.val_add]; linarith
        rw [← pow_add, hq, pow_add, hpow_mul, mul_one] }
  let : TopologicalSpace (ZMod (p ^ n))ˣ := ⊥; have : DiscreteTopology (ZMod (p ^ n))ˣ := ⟨rfl⟩
  let charUnit : G →ₜ* (ZMod (p ^ n))ˣ :=
    { toFun := fun g ↦ (isUnit_charScalar χ n g).unit, map_one' := Units.ext (by simp)
      map_mul' := fun g h ↦ Units.ext (by simp)
      continuous_toFun := continuous_discrete_rng.mpr fun y ↦ by
        have hpre : ((fun g ↦ (isUnit_charScalar χ n g).unit) ⁻¹' {y}) =
            charScalar χ n ⁻¹' {(y : ZMod (p ^ n))} := by ext g; simp [Units.ext_iff]
        rw [hpre]; exact (continuous_charScalar χ n).isOpen_preimage _ (isOpen_discrete _) }
  have hval1 : ((N : ℕ) ≠ 1 → (1 : ZMod N).val = 1) := fun hN1 ↦ by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨N.ne_zero,
      hN1⟩)]
  have hsub1 : ∀ hN1 : (N : ℕ) = 1, ∀ x y : ZMod (p ^ n), x = y := fun hN1 x y ↦ by
    have : Subsingleton (ZMod (p ^ n)) := by rw [Nat.eq_one_of_mul_eq_one_left hN1]; infer_instance
    exact Subsingleton.elim x y
  have hchar_eq : ∀ g : G, charScalar χ n g = u0 ^ (Multiplicative.toAdd (pi g)).val := by
    have hhom : charUnit = ⟨φZ.comp pi.toMonoidHom,
        (continuous_of_discreteTopology (f := φZ)).comp pi.continuous⟩ := by
      apply zHat.hom_ext; apply Units.ext
      change charScalar χ n zHat.gen =
        ((uUnit ^ (Multiplicative.toAdd (pi zHat.gen)).val : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))
      rw [hpi_gen, toAdd_ofAdd, Units.val_pow_eq_pow_val]
      by_cases hN1 : (N : ℕ) = 1; · exact hsub1 hN1 _ _
      · rw [hval1 hN1, pow_one]; rfl
    intro g; rw [hu0_eq, ← Units.val_pow_eq_pow_val]
    exact congrArg (fun f : G →ₜ* (ZMod (p ^ n))ˣ ↦ (f g : ZMod (p ^ n))) hhom
  refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ Subtype.ext <|
      ContCohomology.eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top
        c.2 (zero_mem _) zHat_dense_closure_gen fun g hg ↦ by
          obtain rfl := Set.mem_singleton_iff.mp hg; exact hc,
    fun m ↦ ?_⟩
  let gFun : Multiplicative (ZMod N) → M :=
    fun k ↦ (ZModTwist.equiv χ n).symm (s (Multiplicative.toAdd k) * m.val)
  have hf_mem : (gFun ∘ pi) ∈ ContCohomology.Z1 G M := by
    rw [ContCohomology.mem_Z1_iff]
    refine ⟨(continuous_of_discreteTopology (f := gFun)).comp pi.continuous, fun g h ↦ ?_⟩
    apply ZModTwist.ext; rw [ZModTwist.val_add, ZModTwist.val_smul]
    simp only [gFun, Function.comp_apply, ZModTwist.equiv_symm_apply]
    rw [map_mul, toAdd_mul, hs_add, hchar_eq g]; ring
  refine ⟨⟨gFun ∘ pi, hf_mem⟩, ZModTwist.ext ?_⟩
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, gFun, Function.comp_apply,
    ZModTwist.equiv_symm_apply, hpi_gen, toAdd_ofAdd]
  by_cases hN1 : (N : ℕ) = 1; · exact hsub1 hN1 _ _
  · dsimp [s]; rw [hval1 hN1]; simp

/-- Evaluation at `zHat.gen` gives an additive equivalence from continuous `1`-cocycles
`Z¹(zHat, ZModTwist χ n)` onto `ZModTwist χ n`. -/
noncomputable def zHatZ1Equiv (p : ℕ) [Fact p.Prime]
    (χ : zHat.{u}.toProfinite.toTop →ₜ* ℤ_[p]ˣ) (n : ℕ) :
    ContCohomology.Z1 zHat.{u}.toProfinite.toTop (ZModTwist χ n) ≃+ ZModTwist χ n :=
  AddEquiv.ofBijective
    ({ toFun := fun c ↦ c.1 zHat.gen, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      ContCohomology.Z1 zHat.{u}.toProfinite.toTop (ZModTwist χ n) →+ ZModTwist χ n)
    (zHat_z1_evGen_bijective p χ n)

/-- Evaluation at `zHat.gen` on `zHatZ1Equiv` sends a continuous 1-cocycle `c` to `c.1 zHat.gen`. -/
@[simp] theorem zHatZ1Equiv_apply (p : ℕ) [Fact p.Prime]
    (χ : zHat.{u}.toProfinite.toTop →ₜ* ℤ_[p]ˣ) (n : ℕ)
    (c : ContCohomology.Z1 zHat.{u}.toProfinite.toTop (ZModTwist χ n)) :
    zHatZ1Equiv p χ n c = c.1 zHat.gen := by dsimp [zHatZ1Equiv]; rfl

/-- Evaluation at `zHat.gen` identifies `H¹(zHat, ZModTwist χ n)` with the coinvariant quotient
`ZMod (p ^ n) ⧸ (charScalar χ n zHat.gen - 1) ZMod (p ^ n)`. -/
noncomputable def zHatH1EquivCoinvariants (p : ℕ) [Fact p.Prime]
    (χ : zHat.{u}.toProfinite.toTop →ₜ* ℤ_[p]ˣ) (n : ℕ) :
    ContCohomology.H1 zHat.{u}.toProfinite.toTop (ZModTwist χ n) ≃+
      (ZMod (p ^ n) ⧸ AddMonoidHom.range (AddMonoidHom.mulLeft (charScalar χ n zHat.gen - 1))) := by
  let G := zHat.{u}.toProfinite.toTop; let M := ZModTwist χ n
  let actHom : ZMod (p ^ n) →+ ZMod (p ^ n) := AddMonoidHom.mulLeft (charScalar χ n zHat.gen - 1)
  let e : ContCohomology.Z1 G M ≃+ ZMod (p ^ n) := (zHatZ1Equiv p χ n).trans (ZModTwist.equiv χ n)
  have he_apply : ∀ c : ContCohomology.Z1 G M, e c = (c.1 zHat.gen).val := fun c ↦ by
    dsimp [e]; rw [zHatZ1Equiv_apply, ZModTwist.equiv_apply]
  have hB1 : ((ContCohomology.B1 G M).addSubgroupOf (ContCohomology.Z1 G M)).map
      e.toAddMonoidHom = actHom.range := by
    ext v; rw [AddSubgroup.mem_map, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨m, hm⟩ := ContCohomology.mem_B1_iff.mp (AddSubgroup.mem_addSubgroupOf.mp hc)
      refine ⟨m.val, ?_⟩
      change actHom m.val = e c; rw [he_apply, ← hm zHat.gen, ZModTwist.val_sub, ZModTwist.val_smul]
      change (charScalar χ n zHat.gen - 1) * m.val = charScalar χ n zHat.gen * m.val - m.val; ring
    · rintro ⟨w, rfl⟩
      let m : M := (ZModTwist.equiv χ n).symm w
      have hd0 : ContCohomology.d0 G M m ∈ ContCohomology.Z1 G M :=
        ContCohomology.B1_le_Z1 G M (ContCohomology.d0_mem_B1 m)
      refine ⟨⟨ContCohomology.d0 G M m, hd0⟩,
        AddSubgroup.mem_addSubgroupOf.mpr
          (ContCohomology.mem_B1_iff.mpr ⟨m, fun g ↦ (ContCohomology.d0_apply m g).symm⟩), ?_⟩
      change e ⟨ContCohomology.d0 G M m, hd0⟩ = actHom w; rw [he_apply]
      change (ContCohomology.d0 G M m zHat.gen).val = actHom w
      rw [ContCohomology.d0_apply, ZModTwist.val_sub, ZModTwist.val_smul]
      change charScalar χ n zHat.gen * m.val - m.val = (charScalar χ n zHat.gen - 1) * w
      rw [show m.val = w by dsimp [m]; rw [← ZModTwist.equiv_apply χ n, AddEquiv.apply_symm_apply]]
      ring
  exact QuotientAddGroup.congr _ actHom.range e hB1

private noncomputable def zmodQuotientMulLeftEquiv (p m n : ℕ) [Fact p.Prime]
    (hm : 1 ≤ m) (hn : padicValNat p m ≤ n) :
    (ZMod (p ^ n) ⧸ AddMonoidHom.range (AddMonoidHom.mulLeft (m : ZMod (p ^ n)))) ≃+
      ZMod (p ^ padicValNat p m) := by
  have hp : p.Prime := Fact.out
  set k := padicValNat p m; set d := m.divMaxPow p
  have hdm : d * p ^ k = m := Nat.divMaxPow_mul_pow_padicValNat p m
  have hcop : Nat.Coprime d (p ^ n) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.one_lt (by omega))).symm.pow_right n
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hdvd : p ^ k ∣ p ^ n := Nat.pow_dvd_pow p hn
  let cast : ZMod (p ^ n) →+ ZMod (p ^ k) := (ZMod.castHom hdvd (ZMod (p ^ k))).toAddMonoidHom
  have hker : cast.ker = AddMonoidHom.range (AddMonoidHom.mulLeft (m : ZMod (p ^ n))) := by
    ext x; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    change ZMod.castHom hdvd (ZMod (p ^ k)) (a : ZMod (p ^ n)) = 0 ↔
      ∃ y : ZMod (p ^ n), (m : ZMod (p ^ n)) * y = (a : ZMod (p ^ n))
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d (p ^ n)).mpr hcop
      refine ⟨(u⁻¹ : (ZMod (p ^ n))ˣ).1 * (c : ZMod (p ^ n)), ?_⟩
      have hm_eq : (m : ZMod (p ^ n)) = (u : ZMod (p ^ n)) * (p ^ k : ZMod (p ^ n)) := by
        rw [← hdm, Nat.cast_mul, hu]; push_cast; rfl
      rw [hm_eq, show ((u : ZMod (p ^ n)) * (p ^ k : ZMod (p ^ n))) *
            ((u⁻¹ : (ZMod (p ^ n))ˣ).1 * (c : ZMod (p ^ n))) =
          ((u : ZMod (p ^ n)) * (u⁻¹ : (ZMod (p ^ n))ˣ).1) *
            ((p ^ k : ZMod (p ^ n)) * (c : ZMod (p ^ n))) by ring,
        Units.mul_inv, one_mul]; push_cast; rfl
    · rintro ⟨y, hy⟩; obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
      have hcast : ((m * b - a : ℤ) : ZMod (p ^ n)) = 0 := by
        push_cast; simpa [sub_eq_zero] using hy
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast
      have hpk_m : (p ^ k : ℤ) ∣ (m : ℤ) :=
        Int.natCast_dvd_natCast.mpr ⟨d, hdm.symm.trans (mul_comm d _)⟩
      simpa using dvd_sub (dvd_mul_of_dvd_left hpk_m b)
        (dvd_trans (Int.natCast_dvd_natCast.mpr hdvd) hcast)
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective cast (ZMod.castHom_surjective hdvd))

/-- For `2 ≤ q`, `1 ≤ i`, `¬ p ∣ q`, and `padicValNat p (q ^ i - 1) ≤ n`, the continuous Galois
cohomology `H¹(zHat, ZModTwist (frobCyclotomicTwistChar p q i hqp) n)` is additively isomorphic to
`ZMod (p ^ padicValNat p (q ^ i - 1))`. -/
noncomputable def zHatH1ZModTwistEquiv (p q i n : ℕ) [Fact p.Prime]
    (hq : 2 ≤ q) (hi : 1 ≤ i) (hqp : ¬ p ∣ q) (hn : padicValNat p (q ^ i - 1) ≤ n) :
    ContCohomology.H1 zHat.{u}.toProfinite.toTop
        (ZModTwist (frobCyclotomicTwistChar.{u} p q i hqp) n) ≃+
      ZMod (p ^ padicValNat p (q ^ i - 1)) := by
  let χ := frobCyclotomicTwistChar.{u} p q i hqp
  have hchar_m : charScalar χ n zHat.gen - 1 = ((q ^ i - 1 : ℕ) : ZMod (p ^ n)) := by
    rw [charScalar_apply, frobCyclotomicTwistChar_gen, ← map_one (PadicInt.toZModPow n),
      ← map_sub, ← (isUnit_adamsOrder_padicInt_iff p hq hi).1, map_natCast]; rfl
  exact (zHatH1EquivCoinvariants p χ n).trans
    ((QuotientAddGroup.quotientAddEquivOfEq (by rw [hchar_m])).trans
      (zmodQuotientMulLeftEquiv p (q ^ i - 1) n (one_le_adamsOrder hq hi).2.1 hn))

/-- Weight-`1` specialization for `frobCyclotomicChar p q hqp`:
`H¹(zHat, ZModTwist (frobCyclotomicChar p q hqp) n) ≃+ ZMod (p ^ padicValNat p (q - 1))`. -/
noncomputable def zHatH1FrobCyclotomicCharEquiv (p q n : ℕ) [Fact p.Prime]
    (hq : 2 ≤ q) (hqp : ¬ p ∣ q) (hn : padicValNat p (q - 1) ≤ n) :
    ContCohomology.H1 zHat.{u}.toProfinite.toTop
        (ZModTwist (frobCyclotomicChar.{u} p q hqp) n) ≃+
      ZMod (p ^ padicValNat p (q - 1)) := by
  let χ := frobCyclotomicChar.{u} p q hqp
  have hchar_m : charScalar χ n zHat.gen - 1 = ((q - 1 : ℕ) : ZMod (p ^ n)) := by
    rw [charScalar_apply, frobCyclotomicChar_gen]
    have hsub := (isUnit_adamsOrder_padicInt_iff p hq le_rfl).1
    rw [pow_one, (adamsOrder_weight_one hq).2] at hsub
    rw [← map_one (PadicInt.toZModPow n), ← map_sub, ← hsub, map_natCast]
  exact (zHatH1EquivCoinvariants p χ n).trans
    ((QuotientAddGroup.quotientAddEquivOfEq (by rw [hchar_m])).trans
      (zmodQuotientMulLeftEquiv p (q - 1) n (by omega) hn))

/-- Bridge identifying `H¹(zHat, ZModTwist (frobCyclotomicTwistChar p q i hqp) n)` with
`K_{2i - 1}(𝔽_q) ⊗ ℤ_[p]` (`ℤ_[p] ⊗[ℤ] ZMod (q ^ i - 1)`) for `n ≥ padicValNat p (q ^ i - 1)`. -/
noncomputable def zHatH1EquivPadicIntTensorZMod (p q i n : ℕ) [Fact p.Prime]
    (hq : 2 ≤ q) (hi : 1 ≤ i) (hqp : ¬ p ∣ q) (hn : padicValNat p (q ^ i - 1) ≤ n) :
    ContCohomology.H1 zHat.{u}.toProfinite.toTop
        (ZModTwist (frobCyclotomicTwistChar.{u} p q i hqp) n) ≃+
      (ℤ_[p] ⊗[ℤ] ZMod (q ^ i - 1)) :=
  (zHatH1ZModTwistEquiv p q i n hq hi hqp hn).trans (padicIntTensorZModEquiv p hq hi).symm

/-- Bridge identifying TauCeti's `continuousCohomology 1` of `zHat` with coefficients in
`ZModTwist (frobCyclotomicTwistChar p q i hqp) n` with `ZMod (p ^ padicValNat p (q ^ i - 1))`. -/
noncomputable def zHatContCohomologyOneEquiv (p q i n : ℕ) [Fact p.Prime]
    (hq : 2 ≤ q) (hi : 1 ≤ i) (hqp : ¬ p ∣ q) (hn : padicValNat p (q ^ i - 1) ≤ n) :
    (_root_.continuousCohomology 1
        (TauCeti.ofDiscreteModule ℤ zHat.{u}.toProfinite.toTop
          (ZModTwist (frobCyclotomicTwistChar.{u} p q i hqp) n))).toModuleCat ≃+
      ZMod (p ^ padicValNat p (q ^ i - 1)) :=
  (ContCohomology.explicitH1AddEquivContinuousCohomology
      zHat.{u}.toProfinite.toTop
      (ZModTwist (frobCyclotomicTwistChar.{u} p q i hqp) n)).symm.trans
    (zHatH1ZModTwistEquiv p q i n hq hi hqp hn)

end GaloisCohomology

/-! ### 5. Non-vacuity and sharpness examples (`𝔽₃`, `𝔽₅`, `𝔽₉`, characteristic-`p` vanishing) -/

section Examples

private instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Non-vacuity over `𝔽₃`, `𝔽₅`, `𝔽₉`, and characteristic-`p` vanishing sharpness at `q = 3`.
example :
    Nonempty (ExactK0.{0} (finiteProjectiveModulesExactStructure (ZMod 3)) ≃+ ℤ) ∧
      Nat.card (AlgebraicK1 (ZMod 3)) = 2 ∧
      Subsingleton (AlgebraicK2 (ZMod 3)) ∧ Subsingleton (MilnorK2 (ZMod 3)) ∧
      Nat.card (AddCommGroup.primaryComponent (ZMod (3 ^ 1 - 1)) 2) = 2 ∧
      Nat.card (ℤ_[2] ⊗[ℤ] ZMod (3 ^ 1 - 1)) = 2 ∧
      Nonempty (ContCohomology.H1 zHat.{0}.toProfinite.toTop
        (ZModTwist (frobCyclotomicChar 2 3 (by decide)) 1) ≃+ ZMod 2) := by
  have hv3 : padicValNat 2 (3 ^ 1 - 1) = 1 := by
    rw [show 3 ^ 1 - 1 = 2 ^ 1 by norm_num, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  have hv3' : padicValNat 2 (3 - 1) = 1 := hv3
  refine ⟨⟨finiteFieldK0EquivInt (ZMod 3)⟩,
    by simpa using (isCyclic_and_card_finiteFieldK1 (ZMod 3)).2.2,
    subsingleton_finiteFieldK2 (ZMod 3), subsingleton_finiteFieldMilnorK2 (ZMod 3),
    by rw [card_primaryComponentQuillenOdd 2 (by decide) (by decide), hv3, pow_one],
    by rw [card_padicIntTensorZMod 2 (by decide) (by decide), hv3, pow_one],
    ⟨(zHatH1FrobCyclotomicCharEquiv 2 3 1 (by decide) (by decide) (by rw [hv3'])).trans
      (ZMod.ringEquivCongr (by rw [hv3', pow_one])).toAddEquiv⟩⟩

example :
    Nat.card (AlgebraicK1 (ZMod 5)) = 4 ∧
      Nat.card (AddCommGroup.primaryComponent (ZMod (5 ^ 1 - 1)) 2) = 4 ∧
      Nonempty (ContCohomology.H1 zHat.{0}.toProfinite.toTop
        (ZModTwist (frobCyclotomicChar 2 5 (by decide)) 2) ≃+ ZMod 4) ∧
      Nat.card (AddCommGroup.primaryComponent (ZMod (9 ^ 1 - 1)) 2) = 8 ∧
      adamsZModHom 9 1 9 = AddMonoidHom.id (ZMod (9 ^ 1 - 1)) ∧
      Nonempty (ContCohomology.H1 zHat.{0}.toProfinite.toTop
        (ZModTwist (frobCyclotomicChar 2 9 (by decide)) 3) ≃+ ZMod 8) ∧
      Subsingleton (AddCommGroup.primaryComponent (ZMod (3 ^ 2 - 1)) 3) ∧
      Subsingleton (ℤ_[3] ⊗[ℤ] ZMod (3 ^ 2 - 1)) := by
  have hv5 : padicValNat 2 (5 ^ 1 - 1) = 2 := by
    rw [show 5 ^ 1 - 1 = 2 ^ 2 by norm_num, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  have hv9 : padicValNat 2 (9 ^ 1 - 1) = 3 := by
    rw [show 9 ^ 1 - 1 = 2 ^ 3 by norm_num, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  have hv5' : padicValNat 2 (5 - 1) = 2 := hv5
  have hv9' : padicValNat 2 (9 - 1) = 3 := hv9
  refine ⟨by simpa using (isCyclic_and_card_finiteFieldK1 (ZMod 5)).2.2,
    by rw [card_primaryComponentQuillenOdd 2 (by decide) (by decide), hv5]; norm_num,
    ⟨(zHatH1FrobCyclotomicCharEquiv 2 5 2 (by decide) (by decide) (by rw [hv5'])).trans
      (ZMod.ringEquivCongr (by rw [hv5']; norm_num)).toAddEquiv⟩,
    by rw [card_primaryComponentQuillenOdd 2 (by decide) (by decide), hv9]; norm_num,
    adamsZModHom_frobenius_eq_id (by decide) (by decide),
    ⟨(zHatH1FrobCyclotomicCharEquiv 2 9 3 (by decide) (by decide) (by rw [hv9'])).trans
      (ZMod.ringEquivCongr (by rw [hv9']; norm_num)).toAddEquiv⟩,
    subsingleton_primary_and_tensor_of_dvd 3 (by decide) (by decide) dvd_rfl⟩

end Examples

end PaperLib.NumberTheory.NumberField.DedekindKTheory
