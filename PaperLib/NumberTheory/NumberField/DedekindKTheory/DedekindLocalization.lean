module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.Algebra.KTheory.Determinant.Splitting
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import PaperLib.NumberTheory.AlgebraicKTheory.MatsumotoSteinbergSymbol
public import PaperLib.NumberTheory.KTheory.QuillenFiniteGeneration.SteinitzProjectiveClass
public import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.FractionalIdeal.Operations
import TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.Rank

/-!
# $S$-Integer Localization Exact Sequences in Algebraic $K$-Theory

This module establishes $S$-integer localization exact sequences, determinant splittings, and
rank formulas for Dedekind domains and number fields under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.NumberField.DedekindKTheory.sIntegerK0Extend`:
  $K_0(R) \to_+ K_0(\mathcal{O}_{R,S})$.
* `PaperLib.NumberTheory.NumberField.DedekindKTheory.divisorClassMap`:
  $(S \to_0 \mathbb{Z}) \to_+ \widetilde{K}_0(R)$.
* `PaperLib.NumberTheory.NumberField.DedekindKTheory.sIntegerUnitsEquiv`:
  $\mathcal{O}_{R,S}^\times \simeq^* U_S(K)$.
* `PaperLib.NumberTheory.NumberField.DedekindKTheory.sIntegerK1EquivSUnitProdSpecialK1`:
  $K_1(\mathcal{O}_{R,S}) \simeq^* U_S(K) \times SK_1(\mathcal{O}_{R,S})$.
* `PaperLib.NumberTheory.NumberField.DedekindKTheory.milnorK2EquivMilnorKGroup`:
  `MilnorK2 F ≃+ MilnorKGroup F 2`.
* `PaperLib.NumberTheory.NumberField.DedekindKTheory.integralMilnorK2EmptyEquivZModTwo`:
  $K_2(\mathbb{Z}) \simeq_+ \mathbb{Z}/2\mathbb{Z}$.

## Main results

* `PaperLib.NumberTheory.NumberField.DedekindKTheory.exact_divisorClassMap_reducedK0Map`,
  `PaperLib.NumberTheory.NumberField.DedekindKTheory.surjective_reducedK0Map_sInteger`:
  exactness of $K_0$ localization.
* `PaperLib.NumberTheory.NumberField.DedekindKTheory.finrank_exactK0_sInteger`,
  `PaperLib.NumberTheory.NumberField.DedekindKTheory.finite_reducedProjectiveK0_sInteger`:
  rank-$1$ and finiteness of $\widetilde{K}_0$.
* `PaperLib.NumberTheory.NumberField.DedekindKTheory.finrank_additive_sInteger_units_numberField`:
  Dirichlet $S$-unit rank.
* `PaperLib.NumberTheory.NumberField.DedekindKTheory.finite_supp_dedekindTameResidueHom`:
  finite tame support.
* `PaperLib.NumberTheory.NumberField.DedekindKTheory.tateExactSeq_rat`,
  `PaperLib.NumberTheory.NumberField.DedekindKTheory.tateSIntegerExactSeq_rat`:
  Tate--Gauss exact sequences.

## References

* J. Milnor, *Introduction to Algebraic $K$-Theory*, Ann. of Math. Stud. 72, Princeton, 1971.
* D. Quillen, *Higher algebraic $K$-theory: I*, Lecture Notes in Math. 341, Springer, 1973, 85--147.
* C. A. Weibel, *The $K$-Book*, Grad. Stud. Math. 145, AMS, 2013.

## Tags

algebraic K-theory, Dedekind domain, S-integers, S-units, Milnor K-theory, localization sequence
-/

public section

namespace PaperLib.NumberTheory.NumberField.DedekindKTheory

open NumberTheory.KTheory.QuillenFiniteGeneration
open NumberTheory.AlgebraicKTheory.MatsumotoSteinbergSymbol
open scoped BigOperators TensorProduct nonZeroDivisors _root_.NumberField

universe u

/-! ### 1. $S$-Integer $K_0$ Localization Exact Sequence -/

section SIntegerK0

variable (R : Type u) (K : Type u) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (S : Set (IsDedekindDomain.HeightOneSpectrum R))

/-- Extension-of-scalars homomorphism `K₀(R) →+ K₀(S.integer K)`. -/
@[expose] noncomputable def sIntegerK0Extend :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) →+
      TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure ↥(S.integer K)) :=
  (algebraMap R ↥(S.integer K)).finiteProjectiveModulesK0Extend

@[simp] theorem sIntegerK0Extend_of (P : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    sIntegerK0Extend R K S (TauCeti.ExactK0.of.{u, u, u + 1} P) = TauCeti.ExactK0.of.{u, u, u + 1}
      ((algebraMap R ↥(S.integer K)).finiteProjectiveModulesExtendScalars.obj P) :=
  (algebraMap R ↥(S.integer K)).finiteProjectiveModulesK0Extend_of P

theorem sIntegerK0Extend_freeClassHom (m : ℤ) :
    sIntegerK0Extend R K S (TauCeti.freeClassHom R m) = TauCeti.freeClassHom ↥(S.integer K) m :=
  (algebraMap R ↥(S.integer K)).finiteProjectiveModulesK0Extend_freeClassHom m

/-- Divisor-to-class homomorphism `(S →₀ ℤ) →+ ReducedProjectiveK0 R`. -/
noncomputable def divisorClassMap : (↥S →₀ ℤ) →+ TauCeti.ReducedProjectiveK0 R :=
  Finsupp.liftAddHom fun v : ↥S ↦ zmultiplesHom (TauCeti.ReducedProjectiveK0 R)
    ((reducedProjectiveK0DedekindEquiv R).symm (Additive.ofMul v.1.classGroupMk))

@[simp] theorem divisorClassMap_single (v : ↥S) (n : ℤ) :
    divisorClassMap R S (Finsupp.single v n) =
      n • (reducedProjectiveK0DedekindEquiv R).symm (Additive.ofMul v.1.classGroupMk) := by
  simp [divisorClassMap]

private lemma exists_dual_generators_ideal (I : (Ideal R)⁰) :
    ∃ (n : ℕ) (c : Fin n → ↥(I : Ideal R)) (d : Fin n → K),
      (∀ i, ∀ x ∈ (I : Ideal R), algebraMap R K x * d i ∈ (1 : FractionalIdeal R⁰ K)) ∧
      ∑ i, algebraMap R K (c i : R) * d i = 1 := by
  have hI0 : (I : Ideal R) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  let J : FractionalIdeal R⁰ K := ((I : Ideal R) : FractionalIdeal R⁰ K)
  have hInv : J ≠ 0 := fun h0 ↦ hI0 ((FractionalIdeal.coeIdeal_eq_zero).mp h0)
  have hmul : (1 : K) ∈ (J : Submodule R K) * ((J⁻¹ : FractionalIdeal R⁰ K) : Submodule R K) :=
    (FractionalIdeal.coeToSubmodule_mul J J⁻¹).symm ▸ (by
      change (1 : K) ∈ (J * J⁻¹ : FractionalIdeal R⁰ K)
      rw [FractionalIdeal.coeIdeal_mul_inv (I : Ideal R) hI0]; exact FractionalIdeal.one_mem_one R⁰)
  refine Submodule.mul_induction_on hmul ?_ ?_
  · intro m hm y hy; obtain ⟨c0, hcI, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hm
    refine ⟨1, fun _ ↦ ⟨c0, hcI⟩, fun _ ↦ y, fun _ x hx ↦ ?_, by simp⟩
    simpa [mul_comm] using (FractionalIdeal.mem_inv_iff hInv).mp hy (algebraMap R K x)
      ((FractionalIdeal.mem_coeIdeal R⁰).mpr ⟨x, hx, rfl⟩)
  · intro x y ⟨n₁, c₁, d₁, hd₁, hs₁⟩ ⟨n₂, c₂, d₂, hd₂, hs₂⟩
    refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append d₁ d₂, fun i z hz ↦ Fin.addCases
        (fun j ↦ by simpa using hd₁ j z hz) (fun j ↦ by simpa using hd₂ j z hz) i, ?_⟩
    rw [Fin.sum_univ_add,
      show (∑ i : Fin n₁, algebraMap R K ((Fin.append c₁ c₂ (Fin.castAdd n₂ i) :
          ↥(I : Ideal R)) : R) * Fin.append d₁ d₂ (Fin.castAdd n₂ i)) = x by
        simpa [Fin.append_left] using hs₁,
      show (∑ j : Fin n₂, algebraMap R K ((Fin.append c₁ c₂ (Fin.natAdd n₁ j) :
          ↥(I : Ideal R)) : R) * Fin.append d₁ d₂ (Fin.natAdd n₁ j)) = y by
        simpa [Fin.append_right] using hs₂]

private lemma nonempty_balancedExtension_ideal_equiv (I : (Ideal R)⁰) :
    Nonempty (TauCeti.BalancedExtension (algebraMap R ↥(S.integer K))
      (I : Ideal R) ≃ₗ[↥(S.integer K)]
      (ClassGroup.extendedIdeal R ↥(S.integer K) I : Ideal ↥(S.integer K))) := by
  let B := ↥(S.integer K); let f : R →+* B := algebraMap R B
  let J : Ideal B := (ClassGroup.extendedIdeal R B I : Ideal B)
  let fwdS : (I : Ideal R) →ₛₗ[f] J :=
    { toFun := fun x ↦ ⟨f x.1, Ideal.mem_map_of_mem f x.2⟩,
      map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1),
      map_smul' := fun r x ↦ Subtype.ext (by
        change f (r * x.1) = f r • f x.1; rw [map_mul, smul_eq_mul]) }
  let fwd : TauCeti.BalancedExtension f (I : Ideal R) →ₗ[B] J := TauCeti.BalancedExtension.lift fwdS
  obtain ⟨n, c, d, hdInv, hdSum⟩ := exists_dual_generators_ideal R K I
  have hElem : ∀ i (y : B), y ∈ J → (y : K) * d i ∈ S.integer K := fun i y hyJ ↦ by
    have hySpan : y ∈ Submodule.span B (f '' (I : Ideal R)) := hyJ
    refine Submodule.span_induction (p := fun (z : B) _ ↦ (z : K) * d i ∈ S.integer K)
      ?_ ?_ ?_ ?_ hySpan
    · rintro _ ⟨x, hxI, rfl⟩
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff R⁰).mp (hdInv i x hxI)
      have hrf : ((f r : B) : K) = (f x : K) * d i := hr; rw [← hrf]; exact (f r).2
    · change (0 : K) * d i ∈ _; rw [zero_mul]; exact (S.integer K).zero_mem
    · intro u v _ _ hu hv
      change ((u : K) + (v : K)) * d i ∈ _; rw [add_mul]; exact (S.integer K).add_mem hu hv
    · intro b u _ hu
      change ((b : K) * (u : K)) * d i ∈ _; rw [mul_assoc]; exact (S.integer K).mul_mem b.2 hu
  let term : Fin n → J →ₗ[B] TauCeti.BalancedExtension f (I : Ideal R) := fun i ↦
    { toFun := fun y ↦ TauCeti.BalancedExtension.tmul f ⟨(y.1 : K) * d i, hElem i y.1 y.2⟩ (c i)
      map_add' := fun y₁ y₂ ↦ by
        rw [show (⟨((y₁ + y₂ : J).1 : K) * d i, hElem i _ (y₁ + y₂).2⟩ : B) =
            ⟨(y₁.1 : K) * d i, hElem i y₁.1 y₁.2⟩ + ⟨(y₂.1 : K) * d i, hElem i y₂.1 y₂.2⟩ from
          Subtype.ext (by change ((y₁.1 : K) + (y₂.1 : K)) * d i = (y₁.1 : K) * d i +
            (y₂.1 : K) * d i; ring), TauCeti.BalancedExtension.add_tmul]
      map_smul' := fun b y ↦ by
        rw [RingHom.id_apply, show (⟨((b • y : J).1 : K) * d i, hElem i _ (b • y).2⟩ : B) =
            b * ⟨(y.1 : K) * d i, hElem i y.1 y.2⟩ from
          Subtype.ext (by change ((b : K) * (y.1 : K)) * d i = (b : K) * ((y.1 : K) * d i); ring),
          TauCeti.BalancedExtension.smul_tmul] }
  refine ⟨LinearEquiv.ofLinearMap fwd (∑ i,
    term i) (LinearMap.ext fun y ↦ Subtype.ext (Subtype.ext ?_)) ?_⟩
  · change ((S.integer K).subtype (J.subtype (fwd ((∑ i, term i) y))) : K) = (y.1 : K)
    rw [LinearMap.sum_apply, map_sum, map_sum, map_sum]
    have hterm : ∀ i : Fin n, ((S.integer K).subtype (J.subtype (fwd (term i y))) : K) =
        (y.1 : K) * (algebraMap R K (c i : R) * d i) := fun i ↦ by
      simp only [term, fwd, LinearMap.coe_mk, AddHom.coe_mk, TauCeti.BalancedExtension.lift_tmul,
        fwdS]
      change ((y.1 : K) * d i) * algebraMap R K (c i : R) =
        (y.1 : K) * (algebraMap R K (c i : R) * d i); ring
    simp_rw [hterm, ← Finset.mul_sum, hdSum, mul_one]
  · apply TauCeti.BalancedExtension.hom_ext; intro x
    let r : Fin n → R := fun i ↦ ((FractionalIdeal.mem_one_iff R⁰).mp (hdInv i x.1 x.2)).choose
    have hr : ∀ i, algebraMap R K (r i) = algebraMap R K x.1 * d i := fun i ↦
      ((FractionalIdeal.mem_one_iff R⁰).mp (hdInv i x.1 x.2)).choose_spec
    have hsum_eq : ∑ i, r i • c i = x := Subtype.ext <| IsFractionRing.injective R K <| by
      rw [show ((∑ i, r i • c i : (I : Ideal R)) : R) = ∑ i, r i * (c i : R) by simp, map_sum]
      simp only [map_mul, hr, show ∀ i, (algebraMap R K x.1 * d i) * algebraMap R K (c i : R) =
        algebraMap R K x.1 * (algebraMap R K (c i : R) * d i) from fun i ↦ by ring,
        ← Finset.mul_sum, hdSum, mul_one]
    have hterm : ∀ i, term i (fwd (TauCeti.BalancedExtension.tmul f 1 x)) =
        TauCeti.BalancedExtension.tmul f 1 (r i • c i) := fun i ↦ by
      dsimp only [fwd]; rw [TauCeti.BalancedExtension.lift_tmul, one_smul]
      simp only [term, LinearMap.coe_mk, AddHom.coe_mk]
      rw [show (⟨((fwdS x : J).1 : K) * d i, hElem i _ (fwdS x).2⟩ : B) = f (r i) from
        Subtype.ext (hr i).symm, TauCeti.BalancedExtension.tmul_smul, one_mul]
    let tAdd : (I : Ideal R) →+ TauCeti.BalancedExtension f (I : Ideal R) :=
      { toFun := TauCeti.BalancedExtension.tmul f 1,
        map_zero' := TauCeti.BalancedExtension.tmul_zero (1 : B),
        map_add' := TauCeti.BalancedExtension.tmul_add (f := f) (1 : B) }
    change (∑ i, term i) (fwd (TauCeti.BalancedExtension.tmul f 1 x)) = tAdd x
    rw [LinearMap.sum_apply]; simp_rw [hterm]; change ∑ i, tAdd (r i • c i) = tAdd x
    rw [← map_sum, hsum_eq]

private lemma sIntegerK0Extend_steinitzModelObj (I : (Ideal R)⁰) :
    sIntegerK0Extend R K S (TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 I)) =
      TauCeti.ExactK0.of.{u, u, u + 1}
        (steinitzModelObj ↥(S.integer K) 0 (ClassGroup.extendedIdeal R ↥(S.integer K) I)) := by
  let B := ↥(S.integer K); let f : R →+* B := algebraMap R B
  obtain ⟨eIdeal⟩ := nonempty_balancedExtension_ideal_equiv R K S I
  let e0 : (steinitzModelObj R 0 I).obj ≃ₗ[R] (I : Ideal R) :=
    { toFun := fun p ↦ p.2, invFun := fun y ↦ ((0 : Fin 0 → R), y), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl,
      right_inv := fun _ ↦ rfl }
  let eMid : TauCeti.BalancedExtension f (steinitzModelObj R 0 I).obj ≃ₗ[B]
      TauCeti.BalancedExtension f (I : Ideal R) :=
    LinearEquiv.ofLinearMap (TauCeti.BalancedExtension.map f e0.toLinearMap)
      (TauCeti.BalancedExtension.map f e0.symm.toLinearMap)
      (by rw [← TauCeti.BalancedExtension.map_comp, show e0.toLinearMap.comp e0.symm.toLinearMap =
        LinearMap.id from LinearMap.ext fun _ ↦ rfl, TauCeti.BalancedExtension.map_id (f := f)])
      (by rw [← TauCeti.BalancedExtension.map_comp, show e0.symm.toLinearMap.comp e0.toLinearMap =
        LinearMap.id from LinearMap.ext fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl,
        TauCeti.BalancedExtension.map_id (f := f)])
  let eB0 : (ClassGroup.extendedIdeal R B I : Ideal B) ≃ₗ[B]
      (steinitzModelObj B 0 (ClassGroup.extendedIdeal R B I)).obj :=
    { toFun := fun y ↦ ((0 : Fin 0 → B), y), invFun := fun p ↦ p.2,
      map_add' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl,
      map_smul' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl }
  exact f.finiteProjectiveModulesK0Extend_of_linearEquiv (steinitzModelObj R 0 I)
    (steinitzModelObj B 0 (ClassGroup.extendedIdeal R B I)) (eMid.trans (eIdeal.trans eB0))

theorem reducedProjectiveK0DedekindEquiv_sInteger_map (w : TauCeti.ReducedProjectiveK0 R) :
    reducedProjectiveK0DedekindEquiv ↥(S.integer K)
        (TauCeti.ReducedProjectiveK0.map (algebraMap R ↥(S.integer K)) w) =
      Additive.ofMul (ClassGroup.extendedHom R ↥(S.integer K)
        (Additive.toMul (reducedProjectiveK0DedekindEquiv R w))) := by
  let c := reducedProjectiveK0DedekindEquiv R w
  let I := Function.surjInv ClassGroup.mk0_surjective (Additive.toMul c)
  have hI : ClassGroup.mk0 I = Additive.toMul c := Function.surjInv_eq ClassGroup.mk0_surjective _
  have hw : w = TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of.{u, u, u +
    1} (steinitzModelObj R 0 I)) :=
    (reducedProjectiveK0DedekindEquiv R).injective <| by
      rw [reducedProjectiveK0DedekindEquiv_mk, steinitzK0Hom_of,
        moduleSteinitzClass_steinitzModelObj, hI, ofMul_toMul]
  rw [hw, TauCeti.ReducedProjectiveK0.map_mk]
  change reducedProjectiveK0DedekindEquiv ↥(S.integer K)
      (TauCeti.ReducedProjectiveK0.mk ↥(S.integer K) (sIntegerK0Extend R K S _)) = _
  rw [sIntegerK0Extend_steinitzModelObj, reducedProjectiveK0DedekindEquiv_mk, steinitzK0Hom_of,
    moduleSteinitzClass_steinitzModelObj, ← ClassGroup.extendedHom_mk0, hI,
    reducedProjectiveK0DedekindEquiv_mk, steinitzK0Hom_of, moduleSteinitzClass_steinitzModelObj, hI,
      toMul_ofMul]

theorem dedekindRankHom_sIntegerK0Extend
    (x : TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) :
    dedekindRankHom ↥(S.integer K) (sIntegerK0Extend R K S x) = dedekindRankHom R x := by
  let p := exactK0DedekindEquiv R x
  let I := Function.surjInv ClassGroup.mk0_surjective (Additive.toMul p.2)
  have hI : ClassGroup.mk0 I = Additive.toMul p.2 := Function.surjInv_eq ClassGroup.mk0_surjective _
  have hx : x = TauCeti.freeClassHom R (p.1 - 1) + TauCeti.ExactK0.of.{u, u, u +
    1} (steinitzModelObj R 0 I) := by
    apply (exactK0DedekindEquiv R).injective
    rw [map_add, exactK0DedekindEquiv_of, projectiveRank_steinitzModelObj,
      moduleSteinitzClass_steinitzModelObj,
      hI, ofMul_toMul]
    have h1 : exactK0DedekindEquiv R (TauCeti.freeClassHom R 1) = (1, 0) := by
      rw [TauCeti.freeClassHom_one, exactK0DedekindEquiv_of]
      exact Prod.ext (by rw [projectiveRank_congr (CategoryTheory.eqToIso
        (TauCeti.freeUnitObj_obj R)).toLinearEquiv, projectiveRank_self, Nat.cast_one])
        (by rw [moduleSteinitzClass_congr (CategoryTheory.eqToIso
          (TauCeti.freeUnitObj_obj R)).toLinearEquiv, moduleSteinitzClass_self, ofMul_one])
    have hfree : exactK0DedekindEquiv R (TauCeti.freeClassHom R (p.1 - 1)) = (p.1 - 1, 0) := by
      have hz := map_zsmul (exactK0DedekindEquiv R) (p.1 - 1) (TauCeti.freeClassHom R 1)
      rw [show (p.1 - 1) • TauCeti.freeClassHom R 1 = TauCeti.freeClassHom R (p.1 - 1) by
        rw [TauCeti.freeClassHom_one, TauCeti.freeClassHom_apply], h1] at hz; simpa using hz
    change p = exactK0DedekindEquiv R (TauCeti.freeClassHom R (p.1 - 1)) + (1, p.2)
    rw [hfree, Prod.mk_add_mk, sub_add_cancel, zero_add]
  rw [hx, map_add, sIntegerK0Extend_freeClassHom, sIntegerK0Extend_steinitzModelObj, map_add,
    map_add,
    dedekindRankHom_freeClassHom, dedekindRankHom_freeClassHom, dedekindRankHom_of,
      dedekindRankHom_of,
    projectiveRank_steinitzModelObj, projectiveRank_steinitzModelObj]

theorem steinitzK0Hom_sIntegerK0Extend
    (x : TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) :
    steinitzK0Hom ↥(S.integer K) (sIntegerK0Extend R K S x) =
      Additive.ofMul (ClassGroup.extendedHom R ↥(S.integer K) (Additive.toMul (steinitzK0Hom R x)))
        := by
  have h1 := reducedProjectiveK0DedekindEquiv_sInteger_map R K S
    (TauCeti.ReducedProjectiveK0.mk R x)
  rw [TauCeti.ReducedProjectiveK0.map_mk] at h1
  change reducedProjectiveK0DedekindEquiv ↥(S.integer K)
      (TauCeti.ReducedProjectiveK0.mk ↥(S.integer K) (sIntegerK0Extend R K S x)) = _ at h1
  rwa [reducedProjectiveK0DedekindEquiv_mk, reducedProjectiveK0DedekindEquiv_mk] at h1

/-- Exactness at `ReducedProjectiveK0 R` of the $S$-integer $K_0$-localization sequence. -/
theorem exact_divisorClassMap_reducedK0Map :
    Function.Exact (divisorClassMap R S)
      (TauCeti.ReducedProjectiveK0.map (algebraMap R ↥(S.integer K))) := by
  intro w
  rw [← map_eq_zero_iff (reducedProjectiveK0DedekindEquiv ↥(S.integer K))
    (reducedProjectiveK0DedekindEquiv ↥(S.integer K)).injective,
      reducedProjectiveK0DedekindEquiv_sInteger_map]
  change Additive.ofMul (ClassGroup.extendedHom R ↥(S.integer K)
    (Additive.toMul (reducedProjectiveK0DedekindEquiv R w))) = 0 ↔ _
  rw [ofMul_eq_zero, ← MonoidHom.mem_ker, IsDedekindDomain.ker_integer_extendedHom K S,
    Set.mem_range]
  constructor
  · intro hw
    have hgen : ∀ c ∈ Subgroup.closure (IsDedekindDomain.HeightOneSpectrum.classGroupMk '' S),
        ∃ d : ↥S →₀ ℤ, reducedProjectiveK0DedekindEquiv R (divisorClassMap R S d) =
          Additive.ofMul c := by
      intro c hc; induction hc using Subgroup.closure_induction with
      | mem x hx => rcases hx with ⟨v, hvS, rfl⟩; exact ⟨Finsupp.single ⟨v, hvS⟩ 1, by simp⟩
      | one => exact ⟨0, by simp⟩
      | mul _ _ _ _ hx hy => rcases hx with ⟨dx, hdx⟩; rcases hy with ⟨dy, hdy⟩
                             exact ⟨dx + dy, by rw [map_add, map_add, hdx, hdy, ofMul_mul]⟩
      | inv _ _ hx => rcases hx with ⟨dx, hdx⟩; exact ⟨-dx, by rw [map_neg, map_neg, hdx,
        ofMul_inv]⟩
    obtain ⟨d, hd⟩ := hgen _ hw
    exact ⟨d, (reducedProjectiveK0DedekindEquiv R).injective (hd.trans (ofMul_toMul _))⟩
  · rintro ⟨d, rfl⟩; induction d using Finsupp.induction with
    | zero => simp
    | single_add v n d _ _ hd =>
      rw [map_add, map_add, divisorClassMap_single, map_zsmul, AddEquiv.apply_symm_apply,
        toMul_add, toMul_zsmul, toMul_ofMul]
      refine (Subgroup.closure (IsDedekindDomain.HeightOneSpectrum.classGroupMk '' S)).mul_mem ?_ hd
      refine (Subgroup.closure _).zpow_mem ?_ n; exact Subgroup.subset_closure ⟨v.1, v.2, rfl⟩

/-- Surjectivity of `ReducedProjectiveK0.map (algebraMap R (S.integer K))`. -/
theorem surjective_reducedK0Map_sInteger :
    Function.Surjective (TauCeti.ReducedProjectiveK0.map (algebraMap R ↥(S.integer K))) := by
  intro y
  obtain ⟨c, hc⟩ := IsDedekindDomain.integer_extendedHom_surjective K S
    (Additive.toMul (reducedProjectiveK0DedekindEquiv ↥(S.integer K) y))
  refine ⟨(reducedProjectiveK0DedekindEquiv R).symm (Additive.ofMul c), ?_⟩
  apply (reducedProjectiveK0DedekindEquiv ↥(S.integer K)).injective
  rw [reducedProjectiveK0DedekindEquiv_sInteger_map, AddEquiv.apply_symm_apply, toMul_ofMul, hc,
    ofMul_toMul]

/-- Identification `ReducedProjectiveK0 (S.integer K) ≃+ Additive (ClassGroup R ⧸ ...)`. -/
noncomputable def reducedProjectiveK0SIntegerEquiv :
    TauCeti.ReducedProjectiveK0 ↥(S.integer K) ≃+
      Additive (ClassGroup R ⧸
        Subgroup.closure (IsDedekindDomain.HeightOneSpectrum.classGroupMk '' S)) :=
  (reducedProjectiveK0DedekindEquiv ↥(S.integer K)).trans
    (MulEquiv.toAdditive (IsDedekindDomain.integerClassGroupEquiv K S))

end SIntegerK0

section SIntegerK0NumberField

variable (F : Type u) [Field F] [NumberField F] (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

private lemma finrank_int_prod_of_finite (T : Type u) [AddCommGroup T] [Finite T] :
    Module.finrank ℤ (ℤ × T) = 1 := by
  have hle1 : Module.rank ℤ (ℤ × T) ≤ 1 := by
    rw [Module.rank_def]; refine ciSup_le fun ι ↦ ?_
    rw [Cardinal.mk_le_one_iff_set_subsingleton]; rintro p hp q hq; by_contra hpq
    let n : ℕ := Nat.card T
    have hpt : n • p.2 = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard p.2)
    have hqt : n • q.2 = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard q.2)
    let f : ↥ι.1 →₀ ℤ := if hp0 : p.1 = 0 then (n : ℤ) • Finsupp.single ⟨p, hp⟩ 1
      else ((n : ℤ) * q.1) • Finsupp.single ⟨p, hp⟩ 1 + (-(n : ℤ) * p.1) • Finsupp.single ⟨q, hq⟩ 1
    have hcomb : Finsupp.linearCombination ℤ (fun x : ↥ι.1 ↦ x.1) f = 0 := by
      by_cases hp0 : p.1 = 0 <;> simp only [f, hp0, ↓reduceDIte, map_add, map_smul,
        Finsupp.linearCombination_single, one_smul]
      · exact Prod.ext (by simp [hp0]) (by simpa [natCast_zsmul] using hpt)
      · refine Prod.ext (by simp; ring) ?_; simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero]
        rw [show ((n : ℤ) * q.1) • p.2 = q.1 • ((n : ℤ) • p.2) by rw [mul_comm, mul_zsmul],
          show (-(n : ℤ) * p.1) • q.2 = (-p.1) • ((n : ℤ) • q.2) by
            rw [show -(n : ℤ) * p.1 = (-p.1) * (n : ℤ) by ring, mul_zsmul],
          natCast_zsmul, natCast_zsmul, hpt, hqt, smul_zero, smul_zero, add_zero]
    have hf0 := linearIndependent_iff.mp ι.2.linearIndependent f hcomb
    by_cases hp0 : p.1 = 0
    · have hc := DFunLike.congr_fun hf0 ⟨p, hp⟩
      simp only [f, hp0, ↓reduceDIte, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
        mul_one, Finsupp.zero_apply] at hc; have hn : 0 < n := Nat.card_pos; omega
    · have hne : (⟨p, hp⟩ : ↥ι.1) ≠ ⟨q, hq⟩ := fun h ↦ hpq (congrArg Subtype.val h)
      have hc := DFunLike.congr_fun hf0 ⟨q, hq⟩
      simp only [f, hp0, ↓reduceDIte, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same, smul_eq_mul, mul_zero, zero_add,
        mul_one, Finsupp.zero_apply] at hc
      exact hp0 ((mul_eq_zero.mp (by linear_combination -hc)).resolve_left
        (Int.natCast_ne_zero.mpr (Nat.card_pos (α := T)).ne'))
  have hge1 : (1 : Cardinal) ≤ Module.rank ℤ (ℤ × T) := by
    have hli : LinearIndependent ℤ (fun _ : PUnit.{u + 1} ↦ ((1 : ℤ), (0 : T))) := by
      rw [Fintype.linearIndependent_iff]; intro g hg _; simpa using congrArg Prod.fst hg
    simpa using hli.cardinal_le_rank
  rw [Module.finrank, le_antisymm hle1 hge1]; simp

/-- Finiteness of `ClassGroup (S.integer F)` for every number field `F` and place set `S`. -/
theorem finite_classGroup_sInteger : Finite (ClassGroup ↥(S.integer F)) :=
  Finite.of_equiv _ (IsDedekindDomain.integerClassGroupEquiv F S).symm.toEquiv

/-- Finiteness of `ReducedProjectiveK0 (S.integer F)` for every number field `F`. -/
theorem finite_reducedProjectiveK0_sInteger : Finite (TauCeti.ReducedProjectiveK0 ↥(S.integer F))
    := by
  have _ : Finite (Additive (ClassGroup ↥(S.integer F))) := Finite.of_equiv _ Additive.ofMul
  exact Finite.of_equiv _ (reducedProjectiveK0DedekindEquiv ↥(S.integer F)).symm.toEquiv

/-- For every number field `F` and place set `S`, `ExactK0 (S.integer F)` has `ℤ`-rank `1`. -/
theorem finrank_exactK0_sInteger :
    Module.finrank ℤ
      (TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure ↥(S.integer F))) = 1 := by
  have _ : Finite (ClassGroup ↥(S.integer F)) := finite_classGroup_sInteger F S
  have _ : Finite (Additive (ClassGroup ↥(S.integer F))) := Finite.of_equiv _ Additive.ofMul
  rw [(exactK0DedekindEquiv ↥(S.integer F)).toIntLinearEquiv.finrank_eq]
  exact finrank_int_prod_of_finite (Additive (ClassGroup ↥(S.integer F)))

/-- Finite generation of `K₀(S.integer F)` for every number field `F` and place set `S`. -/
theorem fg_exactK0_sInteger :
    AddGroup.FG (TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure ↥(S.integer F)))
      := by
  have _ : Finite (ClassGroup ↥(S.integer F)) := finite_classGroup_sInteger F S
  have _ : Finite (Additive (ClassGroup ↥(S.integer F))) := Finite.of_equiv _ Additive.ofMul
  exact (isAddFG_congr (exactK0DedekindEquiv ↥(S.integer F))).mpr inferInstance

end SIntegerK0NumberField

/-! ### 2. $K_1(\mathcal{O}_{R,S})$ Determinant Splitting and $S$-Unit Rank -/

section SIntegerK1

variable (R : Type*) (K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (S : Set (IsDedekindDomain.HeightOneSpectrum R))

/-- Canonical multiplicative isomorphism `(S.integer K)ˣ ≃* S.unit K`. -/
@[expose] noncomputable def sIntegerUnitsEquiv : (↥(S.integer K))ˣ ≃* ↥(S.unit K) where
  toFun u := ⟨Units.map (S.integer K).subtype.toMonoidHom u, by
    rw [Set.mem_unit_iff]; intro v hv
    have hle : ∀ x : ↥(S.integer K), v.valuation K (x : K) ≤ 1 := fun x ↦ by
      have hmem : (x : K) ∈ (S.integer K).toSubring := x.2
      rw [Set.integer_eq S K, Subring.mem_iInf] at hmem
      exact (Valuation.mem_valuationSubring_iff (v.valuation K) _).mp
        ((Subring.mem_iInf.mp (hmem v)) hv)
    have hinv : v.valuation K ((↑u⁻¹ : ↥(S.integer K)) : K) =
      (v.valuation K ((u : ↥(S.integer K)) : K))⁻¹ := by
      have hval := congrArg (v.valuation K) (show ((u : ↥(S.integer K)) : K) *
        ((↑u⁻¹ : ↥(S.integer K)) : K) = 1 by exact_mod_cast Units.mul_inv u)
      rw [map_mul, map_one] at hval; exact eq_inv_of_mul_eq_one_right hval
    have hu2 := hle ↑u⁻¹
    rw [hinv, inv_le_one₀ (pos_iff_ne_zero.mpr (by rw [ne_eq, Valuation.zero_iff]; exact
      (Units.map (S.integer K).subtype.toMonoidHom u).ne_zero))] at hu2
    exact le_antisymm (hle u) hu2⟩
  invFun u :=
    let memInt : ∀ z : Kˣ, z ∈ S.unit K → (z : K) ∈ S.integer K := fun z hz ↦ by
      change (z : K) ∈ (S.integer K).toSubring
      rw [Set.integer_eq S K, Subring.mem_iInf]; intro v; rw [Subring.mem_iInf]; intro hv
      change (z : K) ∈ (v.valuation K).valuationSubring
      rw [Valuation.mem_valuationSubring_iff, (Set.mem_unit_iff S K).mp hz v hv]
    { val := ⟨(u.1 : K), memInt u.1 u.2⟩, inv :=
      ⟨((u.1⁻¹ : Kˣ) : K), memInt u.1⁻¹ ((S.unit K).inv_mem u.2)⟩,
      val_inv := Subtype.ext (Units.mul_inv u.1), inv_val := Subtype.ext (Units.inv_mul u.1) }
  left_inv u := Units.ext (Subtype.ext rfl)
  right_inv u := Subtype.ext (Units.ext rfl)
  map_mul' u₁ u₂ := Subtype.ext (map_mul _ u₁ u₂)

@[simp] theorem sIntegerUnitsEquiv_coe (u : (↥(S.integer K))ˣ) :
    (((sIntegerUnitsEquiv R K S u : ↥(S.unit K)) : Kˣ) : K) = ((u : ↥(S.integer K)) : K) := rfl

@[simp] theorem sIntegerUnitsEquiv_symm_coe (u : ↥(S.unit K)) :
    (((sIntegerUnitsEquiv R K S).symm u : ↥(S.integer K)) : K) = ((u : Kˣ) : K) := rfl

/-- Determinant splitting `AlgebraicK1 (S.integer K) ≃* S.unit K ×`
`PaperLib.Algebra.KTheory.SpecialK1 (S.integer K)`. -/
noncomputable def sIntegerK1EquivSUnitProdSpecialK1 :
    TauCeti.AlgebraicK1 ↥(S.integer K) ≃*
      ↥(S.unit K) × PaperLib.Algebra.KTheory.SpecialK1 ↥(S.integer K) :=
  (TauCeti.AlgebraicK1.detProdSpecialK1Equiv ↥(S.integer K)).trans
    ((sIntegerUnitsEquiv R K S).prodCongr (MulEquiv.refl _))

@[simp] theorem sIntegerK1EquivSUnitProdSpecialK1_fst (x : TauCeti.AlgebraicK1 ↥(S.integer K)) :
    (sIntegerK1EquivSUnitProdSpecialK1 R K S x).1 =
      sIntegerUnitsEquiv R K S
        (PaperLib.Algebra.KTheory.AlgebraicK1.det ↥(S.integer K) x) := by
  rw [sIntegerK1EquivSUnitProdSpecialK1, MulEquiv.trans_apply,
    TauCeti.AlgebraicK1.detProdSpecialK1Equiv_apply]; rfl

/-- When `PaperLib.Algebra.KTheory.SpecialK1 (S.integer K)` is trivial,
`AlgebraicK1 (S.integer K) ≃* S.unit K`. -/
noncomputable def sIntegerK1EquivSUnit
    [Subsingleton (PaperLib.Algebra.KTheory.SpecialK1 ↥(S.integer K))] :
    TauCeti.AlgebraicK1 ↥(S.integer K) ≃* ↥(S.unit K) :=
  (sIntegerK1EquivSUnitProdSpecialK1 R K S).trans
    { toFun := fun p ↦ p.1, invFun := fun u ↦ (u, 1),
      left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim 1 p.2),
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

/-- Dirichlet $S$-unit rank formula for a Dedekind domain `R`. -/
theorem finrank_additive_sInteger_units [Finite (ClassGroup R)] [Monoid.FG Rˣ] [Finite S] :
    Module.finrank ℤ (Additive (↥(S.integer K))ˣ) =
      Module.finrank ℤ (Additive Rˣ) + Nat.card S := by
  rw [((MulEquiv.toAdditive (sIntegerUnitsEquiv R K S)).toIntLinearEquiv).finrank_eq]
  exact TauCeti.finrank_sUnits R K S

/-- Dirichlet $S$-unit rank formula for a number field `F` and finite place set `S`. -/
theorem finrank_additive_sInteger_units_numberField (F : Type*) [Field F] [NumberField F]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) [Finite S] :
    Module.finrank ℤ (Additive (↥(S.integer F))ˣ) = NumberField.Units.rank F + Nat.card S := by
  rw [((MulEquiv.toAdditive (sIntegerUnitsEquiv (𝓞 F) F S)).toIntLinearEquiv).finrank_eq]
  exact TauCeti.finrank_sUnits_numberField F S

/-- Explicit place-count form of the Dirichlet $S$-unit rank formula for a number field `F`. -/
theorem finrank_additive_sInteger_units_numberField_places (F : Type*) [Field F] [NumberField F]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) [Finite S] :
    Module.finrank ℤ (Additive (↥(S.integer F))ˣ) =
      NumberField.InfinitePlace.nrRealPlaces F + NumberField.InfinitePlace.nrComplexPlaces F +
        Nat.card S - 1 := by
  rw [finrank_additive_sInteger_units_numberField F S, NumberField.Units.rank,
    NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  have hpos : 0 < Fintype.card (NumberField.InfinitePlace F) := by
    rw [Fintype.card_pos_iff]
    obtain ⟨φ⟩ := Fintype.card_pos_iff.mp
      (by rw [NumberField.Embeddings.card (K := F) (A := ℂ)]; exact Module.finrank_pos)
    exact ⟨NumberField.InfinitePlace.mk φ⟩
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces] at hpos; omega

end SIntegerK1

/-! ### 3. Milnor $K_2^M$ Isomorphism and Tate/Gauss Exact Sequences -/

section MilnorK2AndTate

private lemma isSteinbergSymbol_symbol₂ (F : Type*) [Field F] :
    IsSteinbergSymbol (MilnorKTheory.symbol₂ (R := F)) :=
  ⟨MilnorKTheory.symbol₂_mul_left, MilnorKTheory.symbol₂_mul_right,
    fun _ _ ↦ MilnorKTheory.symbol₂_eq_zero_of_add_eq_one⟩

/-- Canonical additive equivalence `MilnorK2 F ≃+ MilnorKGroup F 2` over any field `F`. -/
noncomputable def milnorK2EquivMilnorKGroup (F : Type*) [Field F] :
    MilnorK2 F ≃+ MilnorKTheory.MilnorKGroup F 2 :=
  let toFun : MilnorK2 F →+ MilnorKTheory.MilnorKGroup F 2 :=
    liftSteinbergSymbol MilnorKTheory.symbol₂ (isSteinbergSymbol_symbol₂ F)
  let hStein : TauCeti.IsSteinbergSymbol (fun a b : Fˣ ↦ Multiplicative.ofAdd (steinbergSymbol a b))
    := by
    rw [TauCeti.isSteinbergSymbol_iff]
    exact ⟨fun a₁ a₂ b ↦ by rw [steinbergSymbol_mul_left, ofAdd_add],
      fun a b₁ b₂ ↦ by rw [steinbergSymbol_mul_right, ofAdd_add],
      fun a h ↦ by rw [steinbergSymbol_of_add_eq_one (by simp), ofAdd_zero]⟩
  let invFun : MilnorKTheory.MilnorKGroup F 2 →+ MilnorK2 F :=
    (MilnorKTheory.steinbergSymbolAddEquiv F (MilnorK2 F)).symm
      ⟨fun a b : Fˣ ↦ Multiplicative.ofAdd (steinbergSymbol a b), hStein⟩
  AddMonoidHom.toAddEquiv toFun invFun
    (MilnorK2.hom_ext fun a b ↦ by
      change invFun (toFun (steinbergSymbol a b)) = steinbergSymbol a b
      rw [show toFun (steinbergSymbol a b) = MilnorKTheory.symbol₂ a b from
        liftSteinbergSymbol_steinbergSymbol _ _ a b]
      exact MilnorKTheory.steinbergSymbolAddEquiv_symm_apply_symbol₂ F (MilnorK2 F) _ a b)
    (MilnorKTheory.hom_ext_symbol₂ fun a b ↦ by
      change toFun (invFun (MilnorKTheory.symbol₂ a b)) = MilnorKTheory.symbol₂ a b
      rw [show invFun (MilnorKTheory.symbol₂ a b) = steinbergSymbol a b from
        MilnorKTheory.steinbergSymbolAddEquiv_symm_apply_symbol₂ F (MilnorK2 F) _ a b]
      exact liftSteinbergSymbol_steinbergSymbol _ _ a b)

@[simp] theorem milnorK2EquivMilnorKGroup_steinbergSymbol (F : Type*) [Field F] (a b : Fˣ) :
    milnorK2EquivMilnorKGroup F (steinbergSymbol a b) = MilnorKTheory.symbol₂ a b :=
  liftSteinbergSymbol_steinbergSymbol _ (isSteinbergSymbol_symbol₂ F) a b

@[simp] theorem milnorK2EquivMilnorKGroup_symm_symbol₂ (F : Type*) [Field F] (a b : Fˣ) :
    (milnorK2EquivMilnorKGroup F).symm (MilnorKTheory.symbol₂ a b) = steinbergSymbol a b := by
  apply (milnorK2EquivMilnorKGroup F).injective; simp

/-- Finite support of `dedekindTameResidueHom` on every element of `MilnorK2 F`. -/
theorem finite_supp_dedekindTameResidueHom {O F : Type*} [CommRing O] [IsDedekindDomain O]
    [Field F] [Algebra O F] [IsFractionRing O F] (x : MilnorK2 F) :
    ({v : IsDedekindDomain.HeightOneSpectrum O | dedekindTameResidueHom (F :=
      F) v x ≠ 0}).Finite := by
  let H : AddSubgroup (MilnorK2 F) :=
    { carrier := {z : MilnorK2 F |
        ({v : IsDedekindDomain.HeightOneSpectrum O | dedekindTameResidueHom (F :=
          F) v z ≠ 0}).Finite},
      zero_mem' := by simp,
      add_mem' := fun {y z} hy hz ↦ (hy.union hz).subset fun v hv ↦ by
        simp only [Set.mem_union, Set.mem_ofPred_eq, map_add] at hv ⊢
        by_contra hnot; push Not at hnot; exact hv (by simp [hnot.1, hnot.2]),
      neg_mem' := fun {y} hy ↦ hy.subset fun v hv ↦ by
        simpa only [Set.mem_ofPred_eq, map_neg, neg_ne_zero] using hv }
  have hgen : AddSubgroup.closure (Set.range fun p : Fˣ × Fˣ ↦ steinbergSymbol p.1 p.2) ≤ H := by
    rw [AddSubgroup.closure_le]; rintro _ ⟨⟨a, b⟩, rfl⟩
    simpa [H, dedekindTameHom_steinbergSymbol] using finite_supp_dedekindTameSymbol (O := O) a b
  have hmem : x ∈ AddSubgroup.closure (Set.range fun p : Fˣ × Fˣ ↦ steinbergSymbol p.1 p.2) := by
    induction x using MilnorK2.induction_on with
    | zero => exact AddSubgroup.zero_mem _
    | symbol a b => exact AddSubgroup.subset_closure ⟨(a, b), rfl⟩
    | neg y hy => exact AddSubgroup.neg_mem _ hy
    | add y z hy hz => exact AddSubgroup.add_mem _ hy hz
  exact hgen hmem

theorem mem_integralMilnorK2_empty_iff_ratTameBoundary_eq_zero (x : MilnorK2 ℚ) :
    x ∈ integralMilnorK2 ℤ ℚ ∅ ↔ ratTameBoundary x = 0 := by
  rw [mem_integralMilnorK2]; constructor
  · intro h; refine DFinsupp.ext fun p ↦ ?_
    rw [ratTameBoundary_apply, ratPrimeTameHom_apply,
      ← mooreGarlandBoundary_apply ∅ x ⟨intSpecOfPrime p, Finset.notMem_empty _⟩, h]; simp
  · intro h; refine DFinsupp.ext fun v ↦ ?_
    have h' := congrFun (congrArg DFunLike.coe h) (intSpecEquivPrimes v.1)
    rw [ratTameBoundary_apply, ratPrimeTameHom_apply, DFinsupp.zero_apply] at h'
    have hres : dedekindTameResidueHom (intSpecOfPrime (intSpecEquivPrimes v.1)) x = 0 :=
      (MulEquiv.toAdditive (Units.mapEquiv (intQuotEquivMod _).toMulEquiv)).injective
        (h'.trans (map_zero _).symm)
    have hv_eq : intSpecOfPrime (intSpecEquivPrimes v.1) = v.1 := by
      rw [← intSpecEquivPrimes_symm_apply, Equiv.symm_apply_apply]
    rw [mooreGarlandBoundary_apply, DFinsupp.zero_apply, ← hv_eq]; exact hres

theorem integralMilnorK2_empty_eq_zmultiples :
    integralMilnorK2 ℤ ℚ ∅ = AddSubgroup.zmultiples (steinbergSymbol (-1 : ℚˣ) (-1 : ℚˣ)) := by
  ext x; rw [mem_integralMilnorK2_empty_iff_ratTameBoundary_eq_zero, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hx; refine ⟨(realHilbertSignHom x).val, tateRatK2Equiv.injective ?_⟩
    rw [map_zsmul, tateRatK2Equiv_apply, tateRatK2Equiv_apply, hx, ratTameBoundary_neg_one_self,
      Prod.smul_mk, smul_zero, zsmul_eq_mul, realHilbertSignHom_neg_one_self, mul_one]
    exact Prod.ext (by simp) rfl
  · rintro ⟨k, rfl⟩; rw [map_zsmul, ratTameBoundary_neg_one_self, smul_zero]

/-- Canonical identification `integralMilnorK2 ℤ ℚ ∅ ≃+ ZMod 2`, generated by `{-1, -1}`. -/
noncomputable def integralMilnorK2EmptyEquivZModTwo : integralMilnorK2 ℤ ℚ ∅ ≃+ ZMod 2 where
  toFun x := realHilbertSignHom x.1
  invFun s := ⟨tateRatK2Equiv.symm (s, 0),
    (mem_integralMilnorK2_empty_iff_ratTameBoundary_eq_zero _).mpr <| by
      have h := tateRatK2Equiv.apply_symm_apply (s, 0)
      rw [tateRatK2Equiv_apply] at h; exact congrArg Prod.snd h⟩
  left_inv x := Subtype.ext <| tateRatK2Equiv.injective <| by
    rw [tateRatK2Equiv.apply_symm_apply, tateRatK2Equiv_apply,
      (mem_integralMilnorK2_empty_iff_ratTameBoundary_eq_zero x.1).mp x.2]
  right_inv s := by
    have h := tateRatK2Equiv.apply_symm_apply (s, 0)
    rw [tateRatK2Equiv_apply] at h; exact congrArg Prod.fst h
  map_add' x y := map_add realHilbertSignHom x.1 y.1

@[simp] theorem integralMilnorK2EmptyEquivZModTwo_neg_one_self :
    integralMilnorK2EmptyEquivZModTwo ⟨steinbergSymbol (-1 : ℚˣ) (-1 : ℚˣ),
      (mem_integralMilnorK2_empty_iff_ratTameBoundary_eq_zero _).mpr ratTameBoundary_neg_one_self⟩ =
      1 := realHilbertSignHom_neg_one_self

@[simp] theorem integralMilnorK2EmptyEquivZModTwo_symm_one :
    ((integralMilnorK2EmptyEquivZModTwo.symm 1 : integralMilnorK2 ℤ ℚ ∅) : MilnorK2 ℚ) =
      steinbergSymbol (-1 : ℚˣ) (-1 : ℚˣ) := by
  apply tateRatK2Equiv.injective
  have h1 : tateRatK2Equiv ((integralMilnorK2EmptyEquivZModTwo.symm 1 : integralMilnorK2 ℤ ℚ ∅) :
      MilnorK2 ℚ) = (1, 0) := tateRatK2Equiv.apply_symm_apply (1, 0)
  rw [h1, tateRatK2Equiv_apply, realHilbertSignHom_neg_one_self, ratTameBoundary_neg_one_self]

/-- Complete Tate--Gauss short exact sequence for `K₂(ℚ)`. -/
theorem tateExactSeq_rat :
    Function.Injective (integralMilnorK2 ℤ ℚ ∅).subtype ∧
      Function.Exact (integralMilnorK2 ℤ ℚ ∅).subtype ratTameBoundary ∧
      Function.Surjective ratTameBoundary := by
  refine ⟨Subtype.val_injective, ?_, ?_⟩
  · intro x; rw [← mem_integralMilnorK2_empty_iff_ratTameBoundary_eq_zero]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  · intro f; refine ⟨tateRatK2Equiv.symm (0, f), ?_⟩
    have h := tateRatK2Equiv.apply_symm_apply (0, f)
    rw [tateRatK2Equiv_apply] at h; exact congrArg Prod.snd h

/-- Inclusion `K₂(ℤ) →+ K₂(ℤ[1/S])` for any finite set of rational primes `S`. -/
@[expose] noncomputable def sIntegralK2Inclusion (S : Finset {p : ℕ // Nat.Prime p}) :
    integralMilnorK2 ℤ ℚ ∅ →+ integralMilnorK2 ℤ ℚ (S.map intSpecEquivPrimes.symm.toEmbedding) :=
  AddSubgroup.inclusion fun x hx ↦ by
    rw [mem_integralMilnorK2] at hx ⊢; refine DFinsupp.ext fun v ↦ ?_
    simpa [mooreGarlandBoundary_apply] using congrFun (congrArg DFunLike.coe hx) ⟨v.1,
      Finset.notMem_empty _⟩

private lemma dfinsupp_equiv_symm_apply {α : Type*} [Fintype α] {β : α → Type*}
    [∀ a, Zero (β a)] (f : ∀ a, β a) (a : α) : DFinsupp.equivFunOnFintype.symm f a = f a := by
  classical
  simpa [DFinsupp.equivFunOnFintype_apply] using
    congrFun (DFinsupp.equivFunOnFintype.apply_symm_apply f) a

/-- Restricted tame boundary `K₂(ℤ[1/S]) →+ ⨁_{p ∈ S} Additive (ZMod p)ˣ`. -/
noncomputable def sIntegralRatTameBoundary (S : Finset {p : ℕ // Nat.Prime p}) :
    integralMilnorK2 ℤ ℚ (S.map intSpecEquivPrimes.symm.toEmbedding) →+
      (Π₀ p : ↥S, Additive (ZMod p.1.1)ˣ) where
  toFun x := DFinsupp.equivFunOnFintype.symm fun p : ↥S ↦ ratPrimeTameHom p.1 x.1
  map_zero' := DFinsupp.ext fun p ↦ by rw [dfinsupp_equiv_symm_apply]; simp
  map_add' x y := DFinsupp.ext fun p ↦ by
    rw [DFinsupp.coe_add, Pi.add_apply, dfinsupp_equiv_symm_apply, dfinsupp_equiv_symm_apply,
      dfinsupp_equiv_symm_apply, AddSubgroup.coe_add, map_add]

@[simp] theorem sIntegralRatTameBoundary_apply (S : Finset {p : ℕ // Nat.Prime p})
    (x : integralMilnorK2 ℤ ℚ (S.map intSpecEquivPrimes.symm.toEmbedding)) (p : ↥S) :
    sIntegralRatTameBoundary S x p = ratPrimeTameHom p.1 x.1 := by
  dsimp [sIntegralRatTameBoundary]; exact dfinsupp_equiv_symm_apply _ p

/-- Complete $S$-integer Tate--Gauss short exact sequence for any finite set of primes `S`. -/
theorem tateSIntegerExactSeq_rat (S : Finset {p : ℕ // Nat.Prime p}) :
    Function.Injective (sIntegralK2Inclusion S) ∧
      Function.Exact (sIntegralK2Inclusion S) (sIntegralRatTameBoundary S) ∧
      Function.Surjective (sIntegralRatTameBoundary S) := by
  classical
  refine ⟨AddSubgroup.inclusion_injective _, ?_, ?_⟩
  · intro x; constructor
    · intro hx
      have hx_all : ratTameBoundary x.1 = 0 := by
        refine DFinsupp.ext fun q ↦ ?_; by_cases hq : q ∈ S
        · simpa [ratTameBoundary_apply] using congrFun (congrArg DFunLike.coe hx) ⟨q, hq⟩
        · have hv : intSpecOfPrime q ∉ S.map intSpecEquivPrimes.symm.toEmbedding := by
            rintro himg; rcases Finset.mem_map.mp himg with ⟨q', hq'S, hq'eq⟩
            exact hq (intSpecEquivPrimes.symm.injective hq'eq ▸ hq'S)
          simpa [ratTameBoundary_apply, ratPrimeTameHom_apply, mooreGarlandBoundary_apply] using
            congrFun (congrArg DFunLike.coe ((mem_integralMilnorK2 _ _).mp x.2)) ⟨intSpecOfPrime q,
              hv⟩
      exact ⟨⟨x.1, (mem_integralMilnorK2_empty_iff_ratTameBoundary_eq_zero x.1).mpr hx_all⟩, rfl⟩
    · rintro ⟨y, hy⟩; refine DFinsupp.ext fun p ↦ ?_
      have hy0 := (mem_integralMilnorK2_empty_iff_ratTameBoundary_eq_zero y.1).mp y.2
      have hsub : (y : MilnorK2 ℚ) = x := congrArg Subtype.val hy
      rw [sIntegralRatTameBoundary_apply, ← hsub, ← ratTameBoundary_apply, hy0,
        DFinsupp.zero_apply, DFinsupp.zero_apply]
  · intro g
    let gExt : Π₀ q : {q : ℕ // Nat.Prime q}, Additive (ZMod q.1)ˣ := DFinsupp.mk S fun q ↦ g q
    have hgExt_apply : ∀ q : {q : ℕ // Nat.Prime q},
        gExt q = if hq : q ∈ S then g ⟨q, hq⟩ else 0 :=
          fun q ↦ by by_cases hq : q ∈ S <;> simp [gExt, hq]
    let x : MilnorK2 ℚ := tateRatK2Equiv.symm (0, gExt)
    have hxtame : ratTameBoundary x = gExt := by
      have h := tateRatK2Equiv.apply_symm_apply (0,
        gExt); rw [tateRatK2Equiv_apply] at h; exact congrArg Prod.snd h
    have hxMem : x ∈ integralMilnorK2 ℤ ℚ (S.map intSpecEquivPrimes.symm.toEmbedding) := by
      rw [mem_integralMilnorK2]; refine DFinsupp.ext fun v ↦ ?_
      have hnq : intSpecEquivPrimes v.1 ∉ S := fun hq ↦
        v.2 (Finset.mem_map.mpr ⟨intSpecEquivPrimes v.1, hq, Equiv.symm_apply_apply _ _⟩)
      have h0 : ratPrimeTameHom (intSpecEquivPrimes v.1) x = 0 := by
        rw [← ratTameBoundary_apply, hxtame, hgExt_apply]; simp [hnq]
      have hres : dedekindTameResidueHom (intSpecOfPrime (intSpecEquivPrimes v.1)) x = 0 :=
        (MulEquiv.toAdditive (Units.mapEquiv (intQuotEquivMod _).toMulEquiv)).injective
          (h0.trans (map_zero _).symm)
      have hv_eq : intSpecOfPrime (intSpecEquivPrimes v.1) = v.1 := by
        rw [← intSpecEquivPrimes_symm_apply, Equiv.symm_apply_apply]
      rw [mooreGarlandBoundary_apply, DFinsupp.zero_apply, ← hv_eq]; exact hres
    refine ⟨⟨x, hxMem⟩, DFinsupp.ext fun p ↦ ?_⟩
    rw [sIntegralRatTameBoundary_apply, ← ratTameBoundary_apply, hxtame, hgExt_apply]; simp [p.2]

end MilnorK2AndTate

/-! ### 4. Private Non-Vacuity Witnesses -/

section Witnesses

private lemma sInteger_rat_rank_and_k2_witness :
    let S : Set (IsDedekindDomain.HeightOneSpectrum ℤ) :=
      {intSpecOfPrime ⟨2, Nat.prime_two⟩, intSpecOfPrime ⟨3, Nat.prime_three⟩}
    Module.finrank ℤ (Additive (↥(S.integer ℚ))ˣ) = 2 ∧
      integralMilnorK2EmptyEquivZModTwo ⟨steinbergSymbol (-1 : ℚˣ) (-1 : ℚˣ),
        (mem_integralMilnorK2_empty_iff_ratTameBoundary_eq_zero _).mpr
          ratTameBoundary_neg_one_self⟩ ≠ 0 := by
  intro S; classical
  have hne : intSpecOfPrime ⟨2, Nat.prime_two⟩ ≠ intSpecOfPrime ⟨3, Nat.prime_three⟩ := by
    intro h; have hp := congrArg intSpecEquivPrimes h
    rw [← intSpecEquivPrimes_symm_apply, Equiv.apply_symm_apply,
      ← intSpecEquivPrimes_symm_apply, Equiv.apply_symm_apply] at hp
    exact absurd (congrArg Subtype.val hp) (by decide)
  have _ : Finite S :=
    Set.Finite.to_subtype ((Set.finite_singleton _).union (Set.finite_singleton _))
  have hcard : Nat.card S = 2 := by rw [Nat.card_coe_set_eq, Set.ncard_pair hne]
  have _ : Finite (ClassGroup ℤ) := inferInstance; have _ : Monoid.FG ℤˣ := inferInstance
  have hfin0 : Module.finrank ℤ (Additive ℤˣ) = 0 := by
    have h2 : ∀ u : Additive ℤˣ, (2 : ℤ) • u = 0 := fun u ↦ by
      apply Additive.toMul.injective; change (Additive.toMul u) ^ (2 : ℤ) = 1
      rcases Int.units_eq_one_or (Additive.toMul u) with h | h <;> simp [h]
    have hr0 : Module.rank ℤ (Additive ℤˣ) = 0 := by
      rw [Module.rank_def]; refine le_zero_iff.mp (ciSup_le fun ⟨s, hs⟩ ↦ nonpos_iff_eq_zero.mpr ?_)
      rw [Cardinal.mk_eq_zero_iff, Set.isEmpty_coe_sort, Set.eq_empty_iff_forall_notMem]
      intro x hx; have hlin := linearIndependent_iff.mp hs.linearIndependent
        ((2 : ℤ) • Finsupp.single ⟨x, hx⟩ 1) (by simpa [map_smul] using h2 x)
      exact (by decide : (2 : ℤ) ≠ 0) (by simpa using DFunLike.congr_fun hlin ⟨x, hx⟩)
    simp [Module.finrank, hr0]
  refine ⟨?_, by simp⟩; rw [finrank_additive_sInteger_units ℤ ℚ S, hfin0, zero_add, hcard]

example :
    let S : Finset {p : ℕ // Nat.Prime p} := {⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩}
    Function.Surjective (sIntegralRatTameBoundary S) ∧
      milnorK2EquivMilnorKGroup ℚ (steinbergSymbol (-1 : ℚˣ) (-1 : ℚˣ)) ≠ 0 := by
  intro S; refine ⟨(tateSIntegerExactSeq_rat S).2.2, ?_⟩
  rw [milnorK2EquivMilnorKGroup_steinbergSymbol]; intro h0
  have h1 := congrArg (milnorK2EquivMilnorKGroup ℚ).symm h0
  rw [milnorK2EquivMilnorKGroup_symm_symbol₂, AddEquiv.map_zero] at h1
  exact steinbergSymbol_rat_neg_one_ne_zero h1


end Witnesses

end PaperLib.NumberTheory.NumberField.DedekindKTheory

end
