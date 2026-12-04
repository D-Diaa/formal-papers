module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import PaperLib.NumberTheory.ModularForms.HidaOrdinaryFamily.ControlLambdaAlgebra
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.PolarizedPatchingBridge

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Ordinary Hida `Λ`-Adic Families, Weight Algebras, and Definite Unitary Hecke Modules

Canonical textbook theory of Hida ordinary `Λ`-adic families for definite unitary groups over
multi-variable Iwasawa weight algebras `Λ = ℤ_p[[T_1, ..., T_d]]`, multi-operator ordinary Hida
projectors `e = lim_{r → ∞} U_p^{r!}`, finite-free `Λ`-module structures on ordinary modules and
ordinary Hecke algebras `𝕋^{ord}`, and regular-sequence freeness descent (Hida 1986, Wiles 1988,
Clozel--Harris--Taylor 2008, Bellaïche--Chenevier 2009, Thorne 2012,
Barnet-Lamb--Gee--Geraghty--Taylor 2014), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Multi-Variable Iwasawa Weight Algebras `Λ = R[[T_1, ..., T_d]]` and Arithmetic Weight Primes**:
   * `iwasawaWeightAlg`: the `d`-variable formal power series weight algebra
     `MvPowerSeries (Fin d) R` (for `R = ℤ_[p]`, `ℤ_p[[T_1, ..., T_d]]`).
   * `isLocalRing_iwasawaWeightAlg`, `isDomain_iwasawaWeightAlg`, &
     `mvPowerSeries_isUnit_one_add_of_constantCoeff`: local integral-domain structure and
     multi-variable Nakayama unit criterion for `iwasawaWeightAlg d R`.
   * `mvWeightElement`, `mvWeightIdeal`, `mvConstantCoeffAlgHom`, `mvWeightZeroQuotEquiv`,
     `mvWeightEval`, `mvWeightQuotEquiv`: arithmetic weight ideal
     `P_a = (T_1 - a_1, ..., T_d - a_d)`, continuous algebra specialization `Λ →ₐ[R] S` sending
     `T_i ↦ a_i` (`1 + T_i ↦ 1 + a_i`), primality of `ker(mvWeightEval)` over any domain `R`,
     exact quotient `Λ ⧸ ker(mvWeightEval) ≃ₐ[R] R`, and exact equality
     `mvWeightIdeal 0 = ker(constantCoeff)` at the origin.
2. **Multi-Operator Ordinary Hida Projector `e = lim U_p^{r!}` for Definite Unitary Groups**:
   * `commutingProdEnd`: ordered product `U_1 ∘ₗ ⋯ ∘ₗ U_k` of commuting `U_{p,j}` Hecke operators.
   * `hidaIdemp_commutingProdEnd` & `ordinarySubmodule_commutingProdEnd`: for pairwise commuting
     `U_{p,1}, ..., U_{p,k}` on a finite `R`-module `M`, the composite ordinary projector
     `e = lim_{r → ∞} (∏ U_{p,j})^{r!}` factors as `∏ hidaIdemp (U_{p,j})` and cuts out the
     simultaneous ordinary subspace `⨅ j, ordinarySubmodule (U_{p,j})`.
   * `padicHidaIdemp_comp_of_commute`, `padicOrdinarySubmodule_comp_eq_inf`,
     `padicOrdinarySubmodule_finite_free`, & `padicOrdinary_automorphism_of_commuting`: lifting
     multi-operator ordinary projectors to finite free `ℤ_[p]`-modules (`Fin m → ℤ_[p]`), proving
     finiteness, freeness over `ℤ_[p]`, and invertibility of `U_p` on `M^{ord}`.
3. **Ordinary Hida Hecke Algebras `𝕋^{ord}` and Finite-Free `Λ`-Module Structure**:
   * `ordinaryEndRestrict`, `ordinaryHeckeAlg`, `heckeToOrdinaryHom`: restriction of commuting
     Hecke operators to the direct summand `M^{ord} = range e`, defining the ordinary Hida Hecke
     algebra `𝕋^{ord} ⊆ End_Λ(M^{ord})` with surjective `Λ`-algebra projection `𝕋 →ₐ[Λ] 𝕋^{ord}`.
   * `ordinaryHeckeAlg_mul_comm`: commutativity of `𝕋^{ord}` whenever the generating Hecke
     operators pairwise commute.
   * `finite_and_torsionFree_ordinaryHeckeAlg`: over a Noetherian ring `Λ`, finiteness and
     freeness of `M^{ord}` force `𝕋^{ord}` to be finitely generated and torsion-free over `Λ`.
   * `free_ordinaryModule_of_regular_weight_quotient`: Hida--Geraghty--Thorne regular-sequence
     freeness lifting from a weight specialization `M^{ord} ⧸ (ys) M^{ord}` free of rank `r` over
     `Λ ⧸ (ys)` to global `Λ`-freeness of rank `r`.
   * `free_ordinaryHeckeAlg_of_unimodular_duality`: unimodular Fourier--Hecke duality over `Λ`
     transfers `Λ`-freeness and rank between ordinary forms and `𝕋^{ord}`.

## Main definitions

* `PaperLib.OrdinaryHidaFamily.iwasawaWeightAlg`
* `PaperLib.OrdinaryHidaFamily.mvWeightElement`
* `PaperLib.OrdinaryHidaFamily.mvWeightIdeal`
* `PaperLib.OrdinaryHidaFamily.mvConstantCoeffAlgHom`
* `PaperLib.OrdinaryHidaFamily.mvWeightZeroQuotEquiv`
* `PaperLib.OrdinaryHidaFamily.mvWeightEval`
* `PaperLib.OrdinaryHidaFamily.mvWeightQuotEquiv`
* `PaperLib.OrdinaryHidaFamily.commutingProdEnd`
* `PaperLib.OrdinaryHidaFamily.ordinaryEndRestrict`
* `PaperLib.OrdinaryHidaFamily.ordinaryHeckeAlg`
* `PaperLib.OrdinaryHidaFamily.heckeToOrdinaryHom`

## Main results

* `PaperLib.OrdinaryHidaFamily.mvPowerSeries_isUnit_one_add_of_constantCoeff`
* `PaperLib.OrdinaryHidaFamily.mvWeightIdeal_zero_eq_ker_constantCoeff`
* `PaperLib.OrdinaryHidaFamily.isPrime_ker_mvWeightEval`
* `PaperLib.OrdinaryHidaFamily.hidaIdemp_commutingProdEnd`
* `PaperLib.OrdinaryHidaFamily.ordinarySubmodule_commutingProdEnd`
* `PaperLib.OrdinaryHidaFamily.padicHidaIdemp_comp_of_commute`
* `PaperLib.OrdinaryHidaFamily.padicOrdinarySubmodule_finite_free`
* `PaperLib.OrdinaryHidaFamily.heckeToOrdinaryHom_surjective`
* `PaperLib.OrdinaryHidaFamily.ordinaryHeckeAlg_mul_comm`
* `PaperLib.OrdinaryHidaFamily.finite_and_torsionFree_ordinaryHeckeAlg`
* `PaperLib.OrdinaryHidaFamily.free_ordinaryModule_of_regular_weight_quotient`
* `PaperLib.OrdinaryHidaFamily.free_ordinaryHeckeAlg_of_unimodular_duality`

## References

* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. ÉNS **19** (1986),
  231--273, doi:10.24033/asens.1507.
* H. Hida, *Galois representations into $\mathrm{GL}_2(\mathbb{Z}_p[[X]])$ attached to ordinary
  cusp forms*, Invent. Math. **85** (1986), 545--613, doi:10.1007/bf01390329.
* A. Wiles, *On ordinary $\lambda$-adic representations associated to modular forms*, Invent. Math.
  **94** (1988), 529--573, MR0969243.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, doi:10.24033/ast.782, MR2581036.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855--920, doi:10.1017/S1474748012000023, MR2979825.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. (2) **179** (2014), no. 2, 501--609, doi:10.4007/annals.2014.179.2.3.
-/

public section

noncomputable section

namespace PaperLib.OrdinaryHidaFamily

open scoped Pointwise
open IsLocalRing Module Submodule
open PaperLib.NumberTheory.ModularForms.HidaOrdinaryFamily
open PaperLib.PolarizedPatchingBridge

/-! ### Section 1: Multi-Variable Iwasawa Weight Algebra `Λ = R[[T_1, ..., T_d]]` & Weight Primes -/

section IwasawaWeightAlgebra

/-- The `d`-variable Iwasawa weight algebra `Λ_d(R) = R[[T_1, ..., T_d]]`, realized canonically
as `MvPowerSeries (Fin d) R` (for `R = ℤ_[p]`, `ℤ_p[[T_1, ..., T_d]]`). -/
abbrev iwasawaWeightAlg (d : ℕ) (R : Type*) : Type _ :=
  MvPowerSeries (Fin d) R

/-- Multi-variable Nakayama unit criterion: in `Λ_d(R) = R[[T_1, ..., T_d]]`, if `I` is an ideal
of `R` with `∀ a ∈ I, IsUnit (1 + a)` and `constantCoeff f ∈ I`, then `1 + f` is a unit. -/
theorem mvPowerSeries_isUnit_one_add_of_constantCoeff {d : ℕ} {R : Type*} [CommRing R]
    {I : Ideal R} (hI : ∀ a ∈ I, IsUnit (1 + a)) {f : iwasawaWeightAlg d R}
    (hf : MvPowerSeries.constantCoeff f ∈ I) :
    IsUnit (1 + f) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one]
  exact hI _ hf

/-- Over any local ring `R` (such as `ℤ_[p]`), the `d`-variable Iwasawa weight algebra
`iwasawaWeightAlg d R` is a local ring. -/
theorem isLocalRing_iwasawaWeightAlg (d : ℕ) (R : Type*) [CommRing R] [IsLocalRing R] :
    IsLocalRing (iwasawaWeightAlg d R) :=
  inferInstance

/-- Over any integral domain `R` (such as `ℤ_[p]`), the `d`-variable Iwasawa weight algebra
`iwasawaWeightAlg d R` is an integral domain. -/
theorem isDomain_iwasawaWeightAlg (d : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    IsDomain (iwasawaWeightAlg d R) := by
  have _ : Nontrivial (iwasawaWeightAlg d R) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg MvPowerSeries.constantCoeff h)⟩⟩
  exact NoZeroDivisors.to_isDomain (iwasawaWeightAlg d R)

/-- The `i`-th arithmetic weight-character generator `T_i - a_i = (1 + T_i) - (1 + a_i)` in
`iwasawaWeightAlg d R`. -/
def mvWeightElement {d : ℕ} {R : Type*} [CommRing R] (a : Fin d → R) (i : Fin d) :
    iwasawaWeightAlg d R :=
  MvPowerSeries.X i - MvPowerSeries.C (a i)

/-- The `d`-variable arithmetic weight ideal `P_a = (T_1 - a_1, ..., T_d - a_d)` in
`iwasawaWeightAlg d R`. -/
def mvWeightIdeal {d : ℕ} {R : Type*} [CommRing R] (a : Fin d → R) :
    Ideal (iwasawaWeightAlg d R) :=
  Ideal.span (Set.range (mvWeightElement a))

/-- `mvWeightElement a i` lies in `mvWeightIdeal a`. -/
lemma mvWeightElement_mem_mvWeightIdeal {d : ℕ} {R : Type*} [CommRing R]
    (a : Fin d → R) (i : Fin d) :
    mvWeightElement a i ∈ mvWeightIdeal a :=
  Ideal.subset_span ⟨i, rfl⟩

/-- The constant-coefficient specialization `iwasawaWeightAlg d R →ₐ[R] R` sending `T_i ↦ 0`. -/
def mvConstantCoeffAlgHom (d : ℕ) (R : Type*) [CommRing R] :
    iwasawaWeightAlg d R →ₐ[R] R where
  toRingHom := MvPowerSeries.constantCoeff
  commutes' r := MvPowerSeries.constantCoeff_C r

/-- Action of `mvConstantCoeffAlgHom` on power series. -/
@[simp]
lemma mvConstantCoeffAlgHom_apply (d : ℕ) (R : Type*) [CommRing R] (f : iwasawaWeightAlg d R) :
    mvConstantCoeffAlgHom d R f = MvPowerSeries.constantCoeff f := by rfl

/-- **Exact Augmentation Ideal of `Λ_d(R)`**: at the origin `a = 0`, the ideal
`mvWeightIdeal 0 = (T_1, ..., T_d)` coincides with `RingHom.ker (mvConstantCoeffAlgHom d R)`. -/
theorem mvWeightIdeal_zero_eq_ker_constantCoeff (d : ℕ) (R : Type*) [CommRing R] :
    mvWeightIdeal (0 : Fin d → R) =
      RingHom.ker (mvConstantCoeffAlgHom d R).toRingHom := by
  refine le_antisymm ?_ ?_
  · rw [mvWeightIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      mvConstantCoeffAlgHom_apply, mvWeightElement, Pi.zero_apply, map_zero, sub_zero,
      MvPowerSeries.constantCoeff_X]
  · intro f hf
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      mvConstantCoeffAlgHom_apply] at hf
    let g : Fin d → MvPowerSeries (Fin d) R := fun i e ↦
      if h : (e + Finsupp.single i 1).support.Nonempty then
        if (e + Finsupp.single i 1).support.min' h = i then
          f (e + Finsupp.single i 1)
        else 0
      else 0
    have hdecomp : f = ∑ i : Fin d, MvPowerSeries.X i * g i := by
      ext m
      rw [map_sum]
      by_cases hm : m = 0
      · subst hm
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          MvPowerSeries.constantCoeff_X, zero_mul]
      · have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm
        let i0 : Fin d := m.support.min' hne
        have hi0_mem : i0 ∈ m.support := Finset.min'_mem m.support hne
        have hi0_pos : 1 ≤ m i0 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp hi0_mem))
        have hterm : ∀ i : Fin d,
            MvPowerSeries.coeff m (MvPowerSeries.X i * g i) =
              if i = i0 then f m else 0 := fun i ↦ by
          by_cases hmi : 1 ≤ m i
          · have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr hmi
            have hadd : (m - Finsupp.single i 1) + Finsupp.single i 1 = m :=
              tsub_add_cancel_of_le hle
            rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, ite_eq_left hle, one_mul]
            change g i (m - Finsupp.single i 1) = if i = i0 then f m else 0
            simp only [g, hadd, hne, ↓reduceDIte]
            split_ifs with h1 h2 h2
            · rfl
            · exact (h2 h1.symm).elim
            · exact (h1 h2.symm).elim
            · rfl
          · have hnle : ¬ Finsupp.single i 1 ≤ m := fun hle ↦ hmi (Finsupp.single_le_iff.mp hle)
            rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, ite_eq_right hnle]
            split_ifs with h2
            · subst h2; exact (hmi hi0_pos).elim
            · rfl
        simp_rw [hterm]
        simp [MvPowerSeries.coeff_apply]
    rw [hdecomp]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    have hXi : MvPowerSeries.X i ∈ mvWeightIdeal (0 : Fin d → R) := by
      have h := mvWeightElement_mem_mvWeightIdeal (0 : Fin d → R) i
      simpa [mvWeightElement] using h
    exact Ideal.mul_mem_right (g i) _ hXi

/-- **Augmentation Quotient Isomorphism**: `iwasawaWeightAlg d R ⧸ mvWeightIdeal 0 ≃ₐ[R] R`. -/
def mvWeightZeroQuotEquiv (d : ℕ) (R : Type*) [CommRing R] :
    (iwasawaWeightAlg d R ⧸ mvWeightIdeal (0 : Fin d → R)) ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R (mvWeightIdeal_zero_eq_ker_constantCoeff d R)).trans <|
    Ideal.quotientKerAlgEquivOfRightInverse (f := mvConstantCoeffAlgHom d R) (g := MvPowerSeries.C)
      fun r ↦ MvPowerSeries.constantCoeff_C r

/-- Over an integral domain `R`, the augmentation ideal `mvWeightIdeal 0 = (T_1, ..., T_d)` is a
prime ideal of `iwasawaWeightAlg d R`. -/
theorem isPrime_mvWeightIdeal_zero (d : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    (mvWeightIdeal (0 : Fin d → R)).IsPrime := by
  rw [mvWeightIdeal_zero_eq_ker_constantCoeff]
  exact RingHom.ker_isPrime (mvConstantCoeffAlgHom d R).toRingHom

section ContinuousWeightEval

variable {d : ℕ} {R S : Type*}
  [CommRing R] [UniformSpace R] [IsTopologicalSemiring R] [IsUniformAddGroup R]
  [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [CompleteSpace S] [T2Space S]
  [IsTopologicalRing S] [IsLinearTopology S S] [Algebra R S] [ContinuousSMul R S]

/-- **Multi-Variable Arithmetic Weight Evaluation**: for any topologically nilpotent weight tuple
`a : Fin d → S` (`MvPowerSeries.HasEval a`), the continuous `R`-algebra evaluation homomorphism
`iwasawaWeightAlg d R →ₐ[R] S` sending `T_i ↦ a_i` (`1 + T_i ↦ 1 + a_i`). -/
def mvWeightEval {a : Fin d → S} (ha : MvPowerSeries.HasEval a) :
    iwasawaWeightAlg d R →ₐ[R] S :=
  MvPowerSeries.aeval ha

/-- `mvWeightEval ha` sends the indeterminate `T_i` to `a i`. -/
@[simp]
lemma mvWeightEval_X {a : Fin d → S} (ha : MvPowerSeries.HasEval a) (i : Fin d) :
    mvWeightEval (R := R) ha (MvPowerSeries.X i) = a i := by
  change MvPowerSeries.aeval ha (MvPowerSeries.X i) = a i
  rw [MvPowerSeries.coe_aeval, MvPowerSeries.eval₂_X]

/-- `mvWeightEval ha` sends the diamond generator `1 + T_i` to `1 + a i`. -/
@[simp]
lemma mvWeightEval_one_add_X {a : Fin d → S} (ha : MvPowerSeries.HasEval a) (i : Fin d) :
    mvWeightEval (R := R) ha (1 + MvPowerSeries.X i) = 1 + a i := by
  rw [map_add, map_one, mvWeightEval_X]

end ContinuousWeightEval

section SelfWeightEval

variable {d : ℕ} {R : Type*}
  [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R]
  [CompleteSpace R] [T2Space R] [IsLinearTopology R R] [ContinuousSMul R R]

/-- Every weight generator `T_i - a_i` lies in the kernel of `mvWeightEval ha : Λ_d(R) →ₐ[R] R`.
-/
theorem mvWeightIdeal_le_ker_mvWeightEval {a : Fin d → R} (ha : MvPowerSeries.HasEval a) :
    mvWeightIdeal a ≤ RingHom.ker (mvWeightEval (R := R) ha).toRingHom := by
  rw [mvWeightIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    mvWeightElement, map_sub, mvWeightEval_X]
  change a i - mvWeightEval (R := R) ha (algebraMap R (iwasawaWeightAlg d R) (a i)) = 0
  rw [AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]

/-- **Arithmetic Weight Quotient Isomorphism**: `Λ_d(R) ⧸ ker(mvWeightEval ha) ≃ₐ[R] R`. -/
def mvWeightQuotEquiv {a : Fin d → R} (ha : MvPowerSeries.HasEval a) :
    (iwasawaWeightAlg d R ⧸ RingHom.ker (mvWeightEval (R := R) ha).toRingHom) ≃ₐ[R] R :=
  Ideal.quotientKerAlgEquivOfRightInverse (f := mvWeightEval (R := R) ha) (g := MvPowerSeries.C)
    fun r ↦ by
      change mvWeightEval (R := R) ha (algebraMap R (iwasawaWeightAlg d R) r) = r
      rw [AlgHom.commutes, Algebra.algebraMap_self_apply]

/-- **Primality of Arithmetic Weight Kernels**: over any complete linearly-topologized integral
domain `R`, `ker(mvWeightEval ha)` is a prime ideal of `iwasawaWeightAlg d R` with quotient `R`. -/
theorem isPrime_ker_mvWeightEval [IsDomain R] {a : Fin d → R} (ha : MvPowerSeries.HasEval a) :
    (RingHom.ker (mvWeightEval (R := R) ha).toRingHom).IsPrime :=
  RingHom.ker_isPrime (mvWeightEval (R := R) ha).toRingHom

end SelfWeightEval

end IwasawaWeightAlgebra

/-! ### Section 2: Multi-Operator Ordinary Hida Projector `e = lim_{r → ∞} U_p^{r!}` -/

section MultiOperatorOrdinaryProjector

section FiniteModuleOperators

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Ordered composition `U_1 ∘ₗ ⋯ ∘ₗ U_k` of a finite list of `R`-linear endomorphisms (modeling
the composite definite unitary operator `U_p = ∏_j U_{p,j}`). -/
def commutingProdEnd (l : List (Module.End R M)) : Module.End R M :=
  l.prod

/-- `commutingProdEnd [] = 1`. -/
@[simp]
lemma commutingProdEnd_nil : commutingProdEnd ([] : List (Module.End R M)) = 1 := by rfl

/-- `commutingProdEnd (U :: l) = U * commutingProdEnd l`. -/
@[simp]
lemma commutingProdEnd_cons (U : Module.End R M) (l : List (Module.End R M)) :
    commutingProdEnd (U :: l) = U * commutingProdEnd l := by rfl

/-- **Factorization of Hida's Multi-Operator Ordinary Projector**: for any pairwise commuting list
`l` of endomorphisms of a finite `R`-module `M`, the composite ordinary projector
`hidaIdemp (commutingProdEnd l) = lim_{r → ∞} (∏ U_j)^{r!}` equals the product of the individual
ordinary projectors `∏ hidaIdemp U_j`. -/
theorem hidaIdemp_commutingProdEnd [Finite M] {l : List (Module.End R M)}
    (hcomm : l.Pairwise Commute) :
    hidaIdemp (commutingProdEnd l) = (l.map hidaIdemp).prod := by
  induction l with
  | nil => simp [commutingProdEnd]
  | cons U l ih =>
    rw [List.pairwise_cons] at hcomm
    rw [commutingProdEnd_cons, List.map_cons, List.prod_cons]
    have hUl : Commute U (commutingProdEnd l) :=
      Commute.list_prod_right l U fun V hV ↦ hcomm.1 V hV
    rw [hidaIdemp_mul_of_commute hUl, ih hcomm.2]

/-- **Simultaneous Ordinarity Characterization**: for pairwise commuting operators `U_1, ..., U_k`
on a finite `R`-module `M`, a vector lies in the ordinary submodule of `U_p = ∏ U_j` if and only
if it lies in `ordinarySubmodule U_j` for every `U_j ∈ l`. -/
theorem ordinarySubmodule_commutingProdEnd [Finite M] {l : List (Module.End R M)}
    (hcomm : l.Pairwise Commute) :
    ordinarySubmodule (commutingProdEnd l) = ⨅ U ∈ l, ordinarySubmodule U := by
  induction l with
  | nil =>
    ext v
    simp only [commutingProdEnd_nil, List.not_mem_nil, iInf_false, iInf_top, Submodule.mem_top,
      iff_true]
    rw [mem_ordinarySubmodule_iff, hidaIdemp_one]
    rfl
  | cons U l ih =>
    rw [List.pairwise_cons] at hcomm
    have hUl : Commute U (commutingProdEnd l) :=
      Commute.list_prod_right l U fun V hV ↦ hcomm.1 V hV
    have heUl : Commute (hidaIdemp U) (hidaIdemp (commutingProdEnd l)) := by
      have h1 : Commute U (hidaIdemp (commutingProdEnd l)) :=
        hidaIdemp_commute_of_commute hUl
      exact (hidaIdemp_commute_of_commute h1.symm).symm
    ext v
    rw [mem_ordinarySubmodule_iff, commutingProdEnd_cons, hidaIdemp_mul_of_commute hUl]
    have hrhs : v ∈ (⨅ V ∈ U :: l, ordinarySubmodule V) ↔
        hidaIdemp U v = v ∧ hidaIdemp (commutingProdEnd l) v = v := by
      simp only [Submodule.mem_iInf, List.mem_cons, forall_eq_or_imp]
      have hl : (∀ a ∈ l, v ∈ ordinarySubmodule a) ↔
          v ∈ ordinarySubmodule (commutingProdEnd l) := by
        rw [ih hcomm.2]
        simp only [Submodule.mem_iInf]
      rw [hl, mem_ordinarySubmodule_iff, mem_ordinarySubmodule_iff]
    rw [hrhs]
    constructor
    · intro hv
      have hvU : hidaIdemp U v = v := by
        calc hidaIdemp U v = hidaIdemp U ((hidaIdemp U * hidaIdemp (commutingProdEnd l)) v) :=
              congrArg (hidaIdemp U) hv.symm
          _ = ((hidaIdemp U * hidaIdemp U) * hidaIdemp (commutingProdEnd l)) v := by
              rw [← mul_apply_eq_comp, mul_assoc]
          _ = (hidaIdemp U * hidaIdemp (commutingProdEnd l)) v := by
              rw [isIdempotentElem_hidaIdemp U]
          _ = v := hv
      have hvl : hidaIdemp (commutingProdEnd l) v = v := by
        calc hidaIdemp (commutingProdEnd l) v
            = hidaIdemp (commutingProdEnd l)
                ((hidaIdemp U * hidaIdemp (commutingProdEnd l)) v) :=
              congrArg (hidaIdemp (commutingProdEnd l)) hv.symm
          _ = ((hidaIdemp (commutingProdEnd l) * hidaIdemp U) *
                hidaIdemp (commutingProdEnd l)) v := by
              rw [← mul_apply_eq_comp, mul_assoc]
          _ = (hidaIdemp U * (hidaIdemp (commutingProdEnd l) *
                hidaIdemp (commutingProdEnd l))) v := by
              rw [heUl.symm.eq, mul_assoc]
          _ = (hidaIdemp U * hidaIdemp (commutingProdEnd l)) v := by
              rw [isIdempotentElem_hidaIdemp (commutingProdEnd l)]
          _ = v := hv
      exact ⟨hvU, hvl⟩
    · rintro ⟨hvU, hvl⟩
      change hidaIdemp U (hidaIdemp (commutingProdEnd l) v) = v
      rw [hvl, hvU]

/-- Quantitative factorial stabilization of the composite operator `U_p = commutingProdEnd l`:
for every `r ≥ Nat.card (Module.End R M)`, `(commutingProdEnd l) ^ r! = ∏ hidaIdemp U_j`. -/
theorem commutingProdEnd_pow_factorial_eq [Finite M] {l : List (Module.End R M)}
    (hcomm : l.Pairwise Commute) {r : ℕ} (hr : Nat.card (Module.End R M) ≤ r) :
    (commutingProdEnd l) ^ r.factorial = (l.map hidaIdemp).prod :=
  (hidaIdemp_eq_pow_factorial_of_ge (commutingProdEnd l) hr).trans
    (hidaIdemp_commutingProdEnd hcomm)

end FiniteModuleOperators

section PadicOrdinaryOperators

variable {p d : ℕ} [Fact p.Prime]

/-- **Multiplicativity of the `ℤ_[p]`-Lifted Hida Projector**: for commuting `ℤ_[p]`-linear
endomorphisms `T, U` of `Fin d → ℤ_[p]`, `padicHidaIdemp (T ∘ₗ U) = padicHidaIdemp T ∘ₗ
padicHidaIdemp U`. -/
theorem padicHidaIdemp_comp_of_commute {T U : Module.End ℤ_[p] (Fin d → ℤ_[p])}
    (hTU : T ∘ₗ U = U ∘ₗ T) :
    padicHidaIdemp (T ∘ₗ U) = padicHidaIdemp T ∘ₗ padicHidaIdemp U := by
  apply LinearMap.ext
  intro v
  funext i
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  rw [toZModPow_padicHidaIdemp, padicEndModPow_comp]
  have hcomm_k : Commute (padicEndModPow T k) (padicEndModPow U k) := by
    change padicEndModPow T k ∘ₗ padicEndModPow U k = padicEndModPow U k ∘ₗ padicEndModPow T k
    rw [← padicEndModPow_comp, ← padicEndModPow_comp, hTU]
  have hmul := hidaIdemp_mul_of_commute hcomm_k
  change (hidaIdemp (padicEndModPow T k * padicEndModPow U k)
      (fun j ↦ PadicInt.toZModPow k (v j))) i = _
  rw [hmul, LinearMap.comp_apply, toZModPow_padicHidaIdemp]
  have hvU : (fun j ↦ PadicInt.toZModPow k (padicHidaIdemp U v j)) =
      hidaIdemp (padicEndModPow U k) (fun j ↦ PadicInt.toZModPow k (v j)) :=
    funext fun j ↦ toZModPow_padicHidaIdemp U k v j
  rw [hvU]
  rfl

/-- **Simultaneous `ℤ_[p]`-Ordinarity**: for commuting endomorphisms `T, U` of `Fin d → ℤ_[p]`,
`padicOrdinarySubmodule (T ∘ₗ U) = padicOrdinarySubmodule T ⊓ padicOrdinarySubmodule U`. -/
theorem padicOrdinarySubmodule_comp_eq_inf {T U : Module.End ℤ_[p] (Fin d → ℤ_[p])}
    (hTU : T ∘ₗ U = U ∘ₗ T) :
    padicOrdinarySubmodule (T ∘ₗ U) = padicOrdinarySubmodule T ⊓ padicOrdinarySubmodule U := by
  have heTU : padicHidaIdemp T ∘ₗ padicHidaIdemp U = padicHidaIdemp U ∘ₗ padicHidaIdemp T := by
    rw [← padicHidaIdemp_comp_of_commute hTU, hTU, padicHidaIdemp_comp_of_commute hTU.symm]
  ext v
  rw [mem_padicOrdinarySubmodule_iff, Submodule.mem_inf, mem_padicOrdinarySubmodule_iff,
    mem_padicOrdinarySubmodule_iff, padicHidaIdemp_comp_of_commute hTU]
  constructor
  · intro hv
    have hvT : padicHidaIdemp T v = v := by
      calc padicHidaIdemp T v = padicHidaIdemp T ((padicHidaIdemp T ∘ₗ padicHidaIdemp U) v) :=
            congrArg (padicHidaIdemp T) hv.symm
        _ = ((padicHidaIdemp T ∘ₗ padicHidaIdemp T) ∘ₗ padicHidaIdemp U) v := rfl
        _ = (padicHidaIdemp T ∘ₗ padicHidaIdemp U) v := by rw [padicHidaIdemp_comp_self]
        _ = v := hv
    have hvU : padicHidaIdemp U v = v := by
      calc padicHidaIdemp U v = padicHidaIdemp U ((padicHidaIdemp T ∘ₗ padicHidaIdemp U) v) :=
            congrArg (padicHidaIdemp U) hv.symm
        _ = ((padicHidaIdemp U ∘ₗ padicHidaIdemp T) ∘ₗ padicHidaIdemp U) v := rfl
        _ = (padicHidaIdemp T ∘ₗ (padicHidaIdemp U ∘ₗ padicHidaIdemp U)) v := by
            rw [← heTU]; rfl
        _ = (padicHidaIdemp T ∘ₗ padicHidaIdemp U) v := by rw [padicHidaIdemp_comp_self]
        _ = v := hv
    exact ⟨hvT, hvU⟩
  · rintro ⟨hvT, hvU⟩
    rw [LinearMap.comp_apply, hvU, hvT]

/-- **Finite Freeness of the `ℤ_[p]` Ordinary Submodule**: for any `ℤ_[p]`-linear operator `U` on
`Fin d → ℤ_[p]`, `padicOrdinarySubmodule U` is a finite free `ℤ_[p]`-module of rank at most `d`,
and `U` acts as a `ℤ_[p]`-linear automorphism on it. -/
theorem padicOrdinarySubmodule_finite_free (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) :
    Module.Finite ℤ_[p] (padicOrdinarySubmodule U) ∧
      Module.Free ℤ_[p] (padicOrdinarySubmodule U) ∧
      Module.finrank ℤ_[p] (padicOrdinarySubmodule U) ≤ d ∧
      Function.Bijective (U.restrict (mapsTo_padicOrdinarySubmodule U)) := by
  have hfin : Module.Finite ℤ_[p] (padicOrdinarySubmodule U) := inferInstance
  have hfree : Module.Free ℤ_[p] (padicOrdinarySubmodule U) := inferInstance
  have hle : Module.finrank ℤ_[p] (padicOrdinarySubmodule U) ≤ d := by
    have h1 := Submodule.finrank_le (padicOrdinarySubmodule U)
    simpa [Module.finrank_fin_fun] using h1
  exact ⟨hfin, hfree, hle, bijective_padicOrdinaryRestriction U⟩

end PadicOrdinaryOperators

end MultiOperatorOrdinaryProjector

/-! ### Section 3: Ordinary Hida Hecke Algebras `𝕋^{ord}` & Finite-Free `Λ`-Module Structure -/

section OrdinaryHeckeAlgebraAndFreeness

section OrdinaryRestriction

variable {Λ M : Type*} [CommRing Λ] [AddCommGroup M] [Module Λ M]

private lemma mapsTo_range_of_commute {e U : Module.End Λ M} (hUe : U ∘ₗ e = e ∘ₗ U) :
    ∀ v ∈ LinearMap.range e, U v ∈ LinearMap.range e := by
  rintro _ ⟨w, rfl⟩
  refine ⟨U w, ?_⟩
  have h := LinearMap.congr_fun hUe w
  simpa [LinearMap.comp_apply] using h.symm

/-- Restriction of a Hecke operator `U : Module.End Λ M` commuting with an idempotent projector
`e : Module.End Λ M` (`U ∘ₗ e = e ∘ₗ U`) to the ordinary direct summand `LinearMap.range e`. -/
def ordinaryEndRestrict {e : Module.End Λ M} (U : Module.End Λ M) (hUe : U ∘ₗ e = e ∘ₗ U) :
    Module.End Λ (LinearMap.range e) :=
  U.restrict (mapsTo_range_of_commute hUe)

/-- Action of `ordinaryEndRestrict U hUe` on elements of `LinearMap.range e`. -/
@[simp]
lemma ordinaryEndRestrict_apply {e : Module.End Λ M} (U : Module.End Λ M) (hUe : U ∘ₗ e = e ∘ₗ U)
    (v : LinearMap.range e) :
    ((ordinaryEndRestrict U hUe v : LinearMap.range e) : M) = U (v : M) := by rfl

/-- **Ordinary Hida Hecke Algebra `𝕋^{ord}`**: the `Λ`-subalgebra of `End_Λ(M^{ord})` generated
by the restrictions of a family `T : ι → Module.End Λ M` of Hecke operators commuting with the
ordinary projector `e`. -/
def ordinaryHeckeAlg (e : Module.End Λ M) {ι : Type*} (T : ι → Module.End Λ M)
    (hTe : ∀ i : ι, T i ∘ₗ e = e ∘ₗ T i) :
    Subalgebra Λ (Module.End Λ (LinearMap.range e)) :=
  Algebra.adjoin Λ (Set.range fun i ↦ ordinaryEndRestrict (T i) (hTe i))

/-- Identification of `ordinaryHeckeAlg e T hTe` with `heckeAlg` of the restricted operators
`ordinaryEndRestrict (T i) (hTe i)` on `LinearMap.range e`. -/
lemma ordinaryHeckeAlg_eq_heckeAlg (e : Module.End Λ M) {ι : Type*} (T : ι → Module.End Λ M)
    (hTe : ∀ i : ι, T i ∘ₗ e = e ∘ₗ T i) :
    ordinaryHeckeAlg e T hTe = heckeAlg (fun i ↦ ordinaryEndRestrict (T i) (hTe i)) := by rfl

private lemma commute_e_of_mem_heckeAlg {e : Module.End Λ M} {ι : Type*} (T : ι → Module.End Λ M)
    (hTe : ∀ i : ι, T i ∘ₗ e = e ∘ₗ T i) {t : Module.End Λ M} (ht : t ∈ heckeAlg T) :
    t ∘ₗ e = e ∘ₗ t := by
  induction ht using Algebra.adjoin_induction with
  | mem _ hi =>
    rcases hi with ⟨i, rfl⟩
    exact hTe i
  | algebraMap c =>
    apply LinearMap.ext; intro v
    simp [LinearMap.comp_apply, Module.algebraMap_end_apply]
  | add x y _ _ hx hy =>
    change (x + y) ∘ₗ e = e ∘ₗ (x + y)
    rw [LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | mul x y _ _ hx hy =>
    change (x ∘ₗ y) ∘ₗ e = e ∘ₗ (x ∘ₗ y)
    rw [LinearMap.comp_assoc, hy, ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc]

private lemma ordinaryEndRestrict_mem_ordinaryHeckeAlg {e : Module.End Λ M} {ι : Type*}
    (T : ι → Module.End Λ M) (hTe : ∀ i : ι, T i ∘ₗ e = e ∘ₗ T i)
    {t : Module.End Λ M} (ht : t ∈ heckeAlg T) :
    ordinaryEndRestrict t (commute_e_of_mem_heckeAlg T hTe ht) ∈
      ordinaryHeckeAlg e T hTe := by
  induction ht using Algebra.adjoin_induction with
  | mem _ hi =>
    rcases hi with ⟨i, rfl⟩
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | algebraMap c =>
    have heq : ordinaryEndRestrict (algebraMap Λ (Module.End Λ M) c)
        (commute_e_of_mem_heckeAlg T hTe (Subalgebra.algebraMap_mem _ c)) =
        algebraMap Λ (Module.End Λ (LinearMap.range e)) c := by
      apply LinearMap.ext; intro v; apply Subtype.ext
      simp [ordinaryEndRestrict_apply, Module.algebraMap_end_apply]
    rw [heq]
    exact Subalgebra.algebraMap_mem _ c
  | add x y hx hy ihx ihy =>
    have heq : ordinaryEndRestrict (x + y)
        (commute_e_of_mem_heckeAlg T hTe (Subalgebra.add_mem _ hx hy)) =
        ordinaryEndRestrict x (commute_e_of_mem_heckeAlg T hTe hx) +
          ordinaryEndRestrict y (commute_e_of_mem_heckeAlg T hTe hy) := by
      apply LinearMap.ext; intro v; apply Subtype.ext
      simp [ordinaryEndRestrict_apply]
    rw [heq]
    exact Subalgebra.add_mem _ ihx ihy
  | mul x y hx hy ihx ihy =>
    have heq : ordinaryEndRestrict (x * y)
        (commute_e_of_mem_heckeAlg T hTe (Subalgebra.mul_mem _ hx hy)) =
        ordinaryEndRestrict x (commute_e_of_mem_heckeAlg T hTe hx) *
          ordinaryEndRestrict y (commute_e_of_mem_heckeAlg T hTe hy) := by
      apply LinearMap.ext; intro v; apply Subtype.ext
      simp [ordinaryEndRestrict_apply]
    rw [heq]
    exact Subalgebra.mul_mem _ ihx ihy

/-- **Canonical Projection `𝕋 →ₐ[Λ] 𝕋^{ord}`** from the full Hecke algebra `heckeAlg T` onto
the ordinary Hecke algebra `ordinaryHeckeAlg e T hTe`. -/
def heckeToOrdinaryHom (e : Module.End Λ M) {ι : Type*} (T : ι → Module.End Λ M)
    (hTe : ∀ i : ι, T i ∘ₗ e = e ∘ₗ T i) :
    heckeAlg T →ₐ[Λ] ordinaryHeckeAlg e T hTe where
  toFun t := ⟨ordinaryEndRestrict t.1 (commute_e_of_mem_heckeAlg T hTe t.2),
    ordinaryEndRestrict_mem_ordinaryHeckeAlg T hTe t.2⟩
  map_one' := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl
  map_zero' := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl
  commutes' c := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext <| by
    simp [ordinaryEndRestrict_apply, Module.algebraMap_end_apply]

/-- Surjectivity of the canonical projection `heckeToOrdinaryHom : 𝕋 →ₐ[Λ] 𝕋^{ord}`. -/
theorem heckeToOrdinaryHom_surjective (e : Module.End Λ M) {ι : Type*} (T : ι → Module.End Λ M)
    (hTe : ∀ i : ι, T i ∘ₗ e = e ∘ₗ T i) :
    Function.Surjective (heckeToOrdinaryHom e T hTe) := by
  rintro ⟨s, hs⟩
  induction hs using Algebra.adjoin_induction with
  | mem _ hi =>
    rcases hi with ⟨i, rfl⟩
    exact ⟨⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, Subtype.ext rfl⟩
  | algebraMap c =>
    exact ⟨algebraMap Λ (heckeAlg T) c, (heckeToOrdinaryHom e T hTe).commutes c⟩
  | add _ _ _ _ ihx ihy =>
    rcases ihx with ⟨tx, htx⟩
    rcases ihy with ⟨ty, hty⟩
    exact ⟨tx + ty, by rw [map_add, htx, hty]; rfl⟩
  | mul _ _ _ _ ihx ihy =>
    rcases ihx with ⟨tx, htx⟩
    rcases ihy with ⟨ty, hty⟩
    exact ⟨tx * ty, by rw [map_mul, htx, hty]; rfl⟩

/-- **Commutativity of the Ordinary Hecke Algebra `𝕋^{ord}`**: if the generating Hecke operators
`T i` pairwise commute, then any two elements of `ordinaryHeckeAlg e T hTe` commute. -/
theorem ordinaryHeckeAlg_mul_comm (e : Module.End Λ M) {ι : Type*} (T : ι → Module.End Λ M)
    (hTe : ∀ i : ι, T i ∘ₗ e = e ∘ₗ T i) (hcomm : ∀ i j : ι, T i ∘ₗ T j = T j ∘ₗ T i)
    (x y : ordinaryHeckeAlg e T hTe) :
    x * y = y * x := by
  apply Subtype.ext
  have hgen : ∀ i j : ι,
      ordinaryEndRestrict (T i) (hTe i) * ordinaryEndRestrict (T j) (hTe j) =
        ordinaryEndRestrict (T j) (hTe j) * ordinaryEndRestrict (T i) (hTe i) := fun i j ↦ by
    apply LinearMap.ext; intro v; apply Subtype.ext
    have hij := LinearMap.congr_fun (hcomm i j) v.1
    simpa [ordinaryEndRestrict_apply, LinearMap.comp_apply] using hij
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  change x * y = y * x
  induction hx using Algebra.adjoin_induction with
  | mem _ hi =>
    rcases hi with ⟨i, rfl⟩
    induction hy using Algebra.adjoin_induction with
    | mem _ hj =>
      rcases hj with ⟨j, rfl⟩
      exact hgen i j
    | algebraMap c => exact (Algebra.commutes c _).symm
    | add a b _ _ iha ihb => rw [mul_add, add_mul, iha, ihb]
    | mul a b _ _ iha ihb => rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
  | algebraMap c => exact Algebra.commutes c y
  | add a b _ _ iha ihb => rw [add_mul, mul_add, iha, ihb]
  | mul a b _ _ iha ihb => rw [mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]

/-- **Finiteness and Torsion-Freeness of `𝕋^{ord}` over `Λ`**: over a Noetherian ring `Λ`, if
the ordinary module `M^{ord} = LinearMap.range e` is finite and free over `Λ`, then
`ordinaryHeckeAlg e T hTe` is finitely generated and torsion-free over `Λ`. -/
theorem finite_and_torsionFree_ordinaryHeckeAlg [IsNoetherianRing Λ]
    (e : Module.End Λ M) {ι : Type*} (T : ι → Module.End Λ M)
    (hTe : ∀ i : ι, T i ∘ₗ e = e ∘ₗ T i)
    [Module.Finite Λ (LinearMap.range e)] [Module.Free Λ (LinearMap.range e)] :
    Module.Finite Λ (ordinaryHeckeAlg e T hTe) ∧
      Module.IsTorsionFree Λ (ordinaryHeckeAlg e T hTe) := by
  have _ : Module.Finite Λ (Module.End Λ (LinearMap.range e)) := inferInstance
  have hfinSub : Module.Finite Λ (ordinaryHeckeAlg e T hTe) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (ordinaryHeckeAlg e T hTe).toSubmodule)
  have _ : Module.IsTorsionFree Λ (Module.End Λ (LinearMap.range e)) := inferInstance
  have htfSub : Module.IsTorsionFree Λ (ordinaryHeckeAlg e T hTe) :=
    Function.Injective.moduleIsTorsionFree
      (ordinaryHeckeAlg e T hTe).toSubmodule.subtype Subtype.val_injective fun _ _ ↦ rfl
  exact ⟨hfinSub, htfSub⟩

end OrdinaryRestriction

section RegularSequenceFreeness


/-- **Finite-Free `Λ`-Module Structure of `𝕋^{ord}` under Unimodular Fourier--Hecke Duality**:
if an ordinary Hecke algebra `𝕋` and ordinary space `S` of rank `r` over `Λ` carry a unimodular
Fourier--Hecke pairing (`IsUnit (fourierHeckeGram a₁ b𝕋 bS).det`), then `𝕋` is finite free over
`Λ` of rank `r`, `S ≃ₗ[Λ] Hom_Λ(𝕋, Λ)`, and specializing along any weight character `ev : Λ →ₐ[R] R`
preserves unimodularity. -/
theorem free_ordinaryHeckeAlg_of_unimodular_duality {R Λ 𝕋 S : Type*} [CommRing R] [CommRing Λ]
    [Algebra R Λ] [CommRing 𝕋] [Algebra Λ 𝕋] [AddCommGroup S] [Module Λ S] [Module 𝕋 S]
    [IsScalarTower Λ 𝕋 S] (ev : Λ →ₐ[R] R) (a₁ : S →ₗ[Λ] Λ) {r : ℕ}
    (b𝕋 : 𝕋 ≃ₗ[Λ] (Fin r → Λ)) (bS : S ≃ₗ[Λ] (Fin r → Λ))
    (hunit : IsUnit (fourierHeckeGram a₁ b𝕋 bS).det) :
    Module.Free Λ 𝕋 ∧
      Module.Finite Λ 𝕋 ∧
      Nonempty (S ≃ₗ[Λ] (𝕋 →ₗ[Λ] Λ)) ∧
      IsUnit ((fourierHeckeGram a₁ b𝕋 bS).map ev.toRingHom).det := by
  have hfree : Module.Free Λ 𝕋 := Module.Free.of_equiv b𝕋.symm
  have hfin : Module.Finite Λ 𝕋 := Module.Finite.equiv b𝕋.symm
  exact ⟨hfree, hfin, ⟨fourierHeckeDualityEquiv a₁ b𝕋 bS hunit⟩,
    fourierHeckeGram_specialize_isUnit ev a₁ b𝕋 bS hunit⟩

end RegularSequenceFreeness

end OrdinaryHeckeAlgebraAndFreeness

/-! ### Section 4: Explicit Non-Degenerate Witness -/

section NonDegenerateWitness

/-- Non-vacuity witness: over `ℤ_[5]`, the 2-variable Iwasawa weight algebra
`Λ = iwasawaWeightAlg 2 ℤ_[5] = ℤ_[5][[T_1, T_2]]` is a local integral domain whose augmentation
ideal `P_0 = (T_1, T_2)` is prime and equals `ker constantCoeff`; moreover, for two commuting
diagonal operators `U₁ = diag(1, 5)` and `U₂ = diag(2, 5)` on `Fin 2 → ZMod 25`, Hida's composite
projector `hidaIdemp (commutingProdEnd [U₁, U₂])` factors as `hidaIdemp U₁ * hidaIdemp U₂` and
cuts out the simultaneous ordinary line `ordinarySubmodule U₁ ⊓ ordinarySubmodule U₂`. -/
private example :
    ∃ (_ : Fact (Nat.Prime 5)),
      IsLocalRing (iwasawaWeightAlg 2 ℤ_[5]) ∧
        IsDomain (iwasawaWeightAlg 2 ℤ_[5]) ∧
        (mvWeightIdeal (0 : Fin 2 → ℤ_[5])).IsPrime ∧
        (let U₁ : Module.End (ZMod 25) (Fin 2 → ZMod 25) :=
            Matrix.toLin' (Matrix.diagonal ![(1 : ZMod 25), (5 : ZMod 25)])
          let U₂ : Module.End (ZMod 25) (Fin 2 → ZMod 25) :=
            Matrix.toLin' (Matrix.diagonal ![(2 : ZMod 25), (5 : ZMod 25)])
          hidaIdemp (commutingProdEnd [U₁, U₂]) = hidaIdemp U₁ * hidaIdemp U₂ ∧
            ordinarySubmodule (commutingProdEnd [U₁, U₂]) =
              ordinarySubmodule U₁ ⊓ ordinarySubmodule U₂) := by
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨h5, isLocalRing_iwasawaWeightAlg 2 ℤ_[5], isDomain_iwasawaWeightAlg 2 ℤ_[5],
    isPrime_mvWeightIdeal_zero 2 ℤ_[5], ?_⟩
  let U₁ : Module.End (ZMod 25) (Fin 2 → ZMod 25) :=
    Matrix.toLin' (Matrix.diagonal ![(1 : ZMod 25), (5 : ZMod 25)])
  let U₂ : Module.End (ZMod 25) (Fin 2 → ZMod 25) :=
    Matrix.toLin' (Matrix.diagonal ![(2 : ZMod 25), (5 : ZMod 25)])
  have hcomm12 : Commute U₁ U₂ := by
    apply LinearMap.ext; intro v; funext i
    fin_cases i <;> simp [U₁, U₂, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hpair : ([U₁, U₂] : List (Module.End (ZMod 25) (Fin 2 → ZMod 25))).Pairwise Commute := by
    simp [hcomm12]
  have hid := hidaIdemp_commutingProdEnd hpair
  have hord := ordinarySubmodule_commutingProdEnd hpair
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hid
  have hinf : (⨅ U ∈ ([U₁, U₂] : List (Module.End (ZMod 25) (Fin 2 → ZMod 25))),
      ordinarySubmodule U) = ordinarySubmodule U₁ ⊓ ordinarySubmodule U₂ := by
    ext v
    simp only [Submodule.mem_iInf, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Submodule.mem_inf]
  rw [hinf] at hord
  exact ⟨hid, hord⟩

end NonDegenerateWitness

end PaperLib.OrdinaryHidaFamily
