/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveKummer
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveModel
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularSymbolFreeness

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv

/-!
# Galois Equivariance, Algebraic-to-Analytic Torsion Comparison, and Modular Realization

Bridges algebraic `ℚ`-models of `X₁(L)` to `ModularCurveKummer` and `ModularSymbolFreeness` under
standard Lean axioms: constant-field base change of spans (`constExtAlgHom`,
`conormPicZero_algHomConorm_and_norm`, `conormPicZero_spanPicZeroEnd`), Galois equivariance of
`ℚ`-defined spans and automorphisms (`galoisActionPicZeroTorsion_comm_span`,
`galoisActionPicZeroTorsion_comm_aut`), the `ℚ̄`-to-dual-modular-symbols torsion isomorphism
(`finite_picZero_algClosure_torsionBy`, `picZeroAlgClosureEquivDualSymbols`,
`isOpen_ker_galoisAction_of_meromorphicIso`), and Target-1 modular realization assembly
(`exists_galoisRep_adicCompletion_of_algModel_and_igusa`).

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
  Japan **11**, Princeton Univ. Press (1971), Ch. 6–7.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009).
* M. Rosen, *Number Theory in Function Fields*, GTM **210**, Springer-Verlag (2002), Ch. 5, 8.
-/

public section

open CongruenceSubgroup IsDedekindDomain Matrix.SpecialLinearGroup
open PaperLib.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveKummer
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularSymbolFreeness
open TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField MatrixGroups NumberField TensorProduct
namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveDescent

universe v

/-! ### 1. Torsion-Restriction Helpers and `ZMod n`-Module Structure -/

section TorsionHelpers
variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F'] [Algebra K F] [Algebra K' F']
/-- Restrict any endomorphism of `Pic⁰(F)` to the `n`-torsion subgroup `Pic⁰(F)[n]`. -/
noncomputable def restrictPicZeroEndToTorsion (hF : IsFunctionField K F) (n : ℕ)
    (φ : (Divisor.degreeClass hF).ker →+ (Divisor.degreeClass hF).ker) :
    AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ) →+
      AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ) :=
  AddMonoidHom.codRestrict
    (φ.comp (AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ)).subtype) _ fun ⟨_, hx⟩ ↦ by
      rw [AddSubgroup.torsionBy.nsmul_iff] at hx ⊢
      rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, ← map_nsmul, hx, map_zero]
@[simp]
theorem coe_restrictPicZeroEndToTorsion_apply (hF : IsFunctionField K F) (n : ℕ)
    (φ : (Divisor.degreeClass hF).ker →+ (Divisor.degreeClass hF).ker)
    (x : AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ)) :
    (restrictPicZeroEndToTorsion hF n φ x : (Divisor.degreeClass hF).ker) = φ x.1 := by rfl
/-- Restrict an additive isomorphism `Pic⁰(F) ≃+ Pic⁰(F')` to `n`-torsion subgroups. -/
noncomputable def restrictPicZeroEquivToTorsion (hF : IsFunctionField K F)
    (hF' : IsFunctionField K' F') (n : ℕ)
    (e : (Divisor.degreeClass hF).ker ≃+ (Divisor.degreeClass hF').ker) :
    AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ) ≃+
      AddSubgroup.torsionBy (Divisor.degreeClass hF').ker (n : ℤ) where
  toFun x := ⟨e x.1, by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2,
      map_zero]⟩
  invFun y := ⟨e.symm y.1, by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp y.2,
      map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
@[simp]
theorem coe_restrictPicZeroEquivToTorsion_apply (hF : IsFunctionField K F)
    (hF' : IsFunctionField K' F') (n : ℕ)
    (e : (Divisor.degreeClass hF).ker ≃+ (Divisor.degreeClass hF').ker)
    (x : AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ)) :
    (restrictPicZeroEquivToTorsion hF hF' n e x : (Divisor.degreeClass hF').ker) = e x.1 := by rfl
end TorsionHelpers

/-- Canonical `ZMod n`-module structure on `AddSubgroup.torsionBy G n` (`NeZero n`). -/
@[instance_reducible]
def zmodModuleTorsionBy {G : Type*} [AddCommGroup G] (n : ℕ) [NeZero n] :
    Module (ZMod n) (AddSubgroup.torsionBy G (n : ℤ)) :=
  have hmod : ∀ (a : ℕ) (x : AddSubgroup.torsionBy G (n : ℤ)), (a % n) • x = a • x := fun a x ↦ by
    have hnx : n • x = 0 := Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp x.2)
    conv_rhs => rw [← Nat.mod_add_div a n, add_nsmul, mul_nsmul, hnx, smul_zero, add_zero]
  { smul := fun r x ↦ r.val • x, smul_zero := fun _ ↦ nsmul_zero _
    smul_add := fun _ _ _ ↦ nsmul_add _ _ _
    one_smul := fun x ↦ by
      change (1 : ZMod n).val • x = x; rw [← Nat.cast_one, ZMod.val_natCast, hmod, one_nsmul]
    mul_smul := fun r s x ↦ by
      change (r * s).val • x = r.val • (s.val • x); rw [ZMod.val_mul, hmod, mul_nsmul']
    add_smul := fun r s x ↦ by
      change (r + s).val • x = r.val • x + s.val • x; rw [ZMod.val_add, hmod, add_nsmul]
    zero_smul := fun x ↦ by change (0 : ZMod n).val • x = 0; rw [ZMod.val_zero, zero_nsmul] }
private noncomputable def fieldRangeEquiv' {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (ι : F →ₐ[K] E) : F ≃ₐ[K] ι.fieldRange :=
  AlgEquiv.ofInjectiveField ι
private theorem isFunctionField_of_algEquiv {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] (hF : IsFunctionField K F) (e : F ≃ₐ[K] F') :
    IsFunctionField K F' :=
  let _ : Algebra F F' := e.toRingHom.toAlgebra
  let _ : IsScalarTower K F F' := IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  let _ : FiniteDimensional F F' :=
    Module.Finite.of_equiv_equiv (RingEquiv.refl F) e.toRingEquiv (RingHom.ext fun _ ↦ rfl)
  hF.finite_extension
private theorem spanPicZeroEnd_apply {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (ι₁ ι₂ : F →ₐ[K] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (x : (Divisor.degreeClass hF).ker) :
    spanPicZeroEnd hF hE ι₁ ι₂ x = algHomNormPicZero hF hE ι₂ (algHomConormPicZero hF hE ι₁ x) :=
  DFunLike.congr_fun (spanPicZeroEnd_eq_comp hF hE ι₁ ι₂) x
private theorem ringHom_eq_on_fractionRing {R A : Type*} [CommRing R] [IsDomain R] [Field A]
    (f g : FractionRing R →+* A) (h : ∀ r : R, f (algebraMap R (FractionRing R) r) =
      g (algebraMap R (FractionRing R) r)) (z : FractionRing R) : f z = g z := by
  obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) z
  have hs0 : algebraMap R (FractionRing R) s.1 ≠ 0 := (IsFractionRing.injective R (FractionRing R)
    |>.ne_iff' (map_zero _)).mpr (nonZeroDivisors.ne_zero s.2)
  have h1 := congrArg f hs; have h2 := congrArg g hs
  rw [map_mul, h r, h s.1] at h1; rw [map_mul] at h2
  exact mul_right_cancel₀ ((_root_.map_ne_zero g).mpr hs0) (h1.trans h2.symm)

/-! ### 2. Constant-Field Base Change of Spans Along `k →+* K` -/

section AlgClosedSpanBaseChange
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower
section BaseChangeMap
variable {k K F E : Type*} [Field k] [Field K] [Field F] [Field E]
  [Algebra k K] [Algebra k F] [Algebra k E]
private theorem tensorMap_injective_of_field (ι : F →ₐ[k] E) :
    Function.Injective (Algebra.TensorProduct.map ι (AlgHom.id k K)) := by
  let b := Module.Basis.ofVectorSpace k K; let bF := b.baseChange F; let bE := b.baseChange E
  have hrepr : ∀ (x : F ⊗[k] K) (i : _),
      bE.repr (Algebra.TensorProduct.map ι (AlgHom.id k K) x) i = ι (bF.repr x i) := fun x ↦
    TensorProduct.inductionOn x (fun f c i ↦ by
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, bF, bE,
        Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul, AlgHom.commutes])
      (fun _ _ hx hy i ↦ by simp only [map_add, Finsupp.add_apply, hx i, hy i])
  intro x₁ x₂ h; apply bF.repr.injective; ext i
  exact ι.injective (by change ι _ = ι _; rw [← hrepr x₁ i, ← hrepr x₂ i, h])
/-- Constant-field extension `Frac(F ⊗[k] K) →ₐ[K] Frac(E ⊗[k] K)` of `ι : F →ₐ[k] E`. -/
noncomputable def constExtAlgHom [IsDomain (E ⊗[k] K)] (ι : F →ₐ[k] E) :
    FractionRing (F ⊗[k] K) →ₐ[K] FractionRing (E ⊗[k] K) := by
  let φT : (F ⊗[k] K) →+* (E ⊗[k] K) := (Algebra.TensorProduct.map ι (AlgHom.id k K)).toRingHom
  have hmaps : nonZeroDivisors (F ⊗[k] K) ≤ Submonoid.comap φT (nonZeroDivisors (E ⊗[k] K)) :=
    fun _ hy ↦ mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
      nonZeroDivisors.ne_zero hy (tensorMap_injective_of_field ι (h0.trans (map_zero φT).symm))
  refine { IsLocalization.map (FractionRing (E ⊗[k] K)) φT hmaps with commutes' := fun c ↦ ?_ }
  rw [IsScalarTower.algebraMap_apply K (F ⊗[k] K) (FractionRing (F ⊗[k] K)),
    IsScalarTower.algebraMap_apply K (E ⊗[k] K) (FractionRing (E ⊗[k] K))]
  change IsLocalization.map _ φT hmaps (algebraMap (F ⊗[k] K) _ ((1 : F) ⊗ₜ[k] c)) =
    algebraMap (E ⊗[k] K) _ ((1 : E) ⊗ₜ[k] c)
  rw [IsLocalization.map_eq]; change algebraMap (E ⊗[k] K) _ (ι 1 ⊗ₜ[k] c) = _; rw [map_one]
theorem constExtAlgHom_algebraMap_tensor [IsDomain (E ⊗[k] K)]
    (ι : F →ₐ[k] E) (a : F) (c : K) :
    constExtAlgHom (K := K) ι (algebraMap (F ⊗[k] K) (FractionRing (F ⊗[k] K)) (a ⊗ₜ[k] c)) =
      algebraMap (E ⊗[k] K) (FractionRing (E ⊗[k] K)) (ι a ⊗ₜ[k] c) := by
  dsimp only [constExtAlgHom, AlgHom.coe_mk, RingHom.coe_mk]; exact IsLocalization.map_eq _ (a ⊗ₜ c)
theorem constExtAlgHom_algebraMap_base [IsDomain (E ⊗[k] K)]
    (ι : F →ₐ[k] E) (a : F) :
    constExtAlgHom (K := K) ι (algebraMap F (FractionRing (F ⊗[k] K)) a) =
      algebraMap E (FractionRing (E ⊗[k] K)) (ι a) := by
  rw [IsScalarTower.algebraMap_apply F (F ⊗[k] K) (FractionRing (F ⊗[k] K)),
    IsScalarTower.algebraMap_apply E (E ⊗[k] K) (FractionRing (E ⊗[k] K))]
  exact constExtAlgHom_algebraMap_tensor (K := K) ι a 1
/-- Finite-dimensionality of `Frac(E ⊗[k] K)` over `(constExtAlgHom ι).fieldRange`. -/
theorem finiteDimensional_constExtAlgHom_fieldRange [IsDomain (F ⊗[k] K)] [IsDomain (E ⊗[k] K)]
    (ι : F →ₐ[k] E) [FiniteDimensional ι.fieldRange E] :
    FiniteDimensional (constExtAlgHom (K := K) ι).fieldRange (FractionRing (E ⊗[k] K)) := by
  let F_K := FractionRing (F ⊗[k] K); let E_K := FractionRing (E ⊗[k] K)
  let ι_K := constExtAlgHom (K := K) ι; let b := Module.finBasis ι.fieldRange E
  let eι : F ≃ₐ[k] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  let v : Fin (Module.finrank ι.fieldRange E) → E_K := fun i ↦ algebraMap E E_K (b i)
  have hmem_E : ∀ e : E, algebraMap E E_K e ∈ Submodule.span ι_K.fieldRange (Set.range v) := fun e ↦
    (show algebraMap E E_K e = ∑ m,
        (⟨ι_K (algebraMap F F_K (eι.symm (b.repr e m))), ⟨_, rfl⟩⟩ : ι_K.fieldRange) • v m by
      conv_lhs => rw [← b.sum_repr e]
      rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Algebra.smul_def, map_mul]
      change algebraMap E E_K (b.repr e m).1 * v m = ι_K (algebraMap F F_K (eι.symm _)) * v m
      rw [constExtAlgHom_algebraMap_base]; congr 2
      exact (congrArg Subtype.val (eι.apply_symm_apply _)).symm) ▸
      Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  let S : Subalgebra ι_K.fieldRange E_K :=
    { carrier := (Submodule.span ι_K.fieldRange (Set.range v) : Set E_K)
      mul_mem' := fun {x y} hx hy ↦ Submodule.span_induction (p := fun z _ ↦ z * y ∈
          Submodule.span ι_K.fieldRange (Set.range v))
        (by rintro _ ⟨i, rfl⟩
            exact Submodule.span_induction (p := fun z _ ↦ v i * z ∈
              Submodule.span ι_K.fieldRange (Set.range v))
              (by rintro _ ⟨j, rfl⟩; change algebraMap E E_K (b i) * _ ∈ _
                  rw [← map_mul]; exact hmem_E (b i * b j)) (by simp)
              (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
              (fun c _ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁) hy)
        (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
        (fun c _ _ h₁ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁) hx
      one_mem' := (map_one (algebraMap E E_K)).symm ▸ hmem_E 1
      add_mem' := Submodule.add_mem _, zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun a ↦ by
        rw [Algebra.algebraMap_eq_smul_one, ← map_one (algebraMap E E_K)]
        exact Submodule.smul_mem _ a (hmem_E 1) }
  let _ : FiniteDimensional ι_K.fieldRange S :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range v))
  have hS_inv : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0; · rw [inv_zero]; exact S.zero_mem
    obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective (f := Algebra.lmul ι_K.fieldRange S
      ⟨x, hx⟩)).mp (fun _ _ h ↦ Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val h))) 1
    exact (inv_eq_of_mul_eq_one_right (congrArg Subtype.val hy)).symm ▸ y.2
  have hT_mem : ∀ t : E ⊗[k] K, algebraMap (E ⊗[k] K) E_K t ∈ S := fun t ↦
    TensorProduct.inductionOn t (fun e c ↦
      (show algebraMap (E ⊗[k] K) E_K (e ⊗ₜ[k] c) =
          (⟨ι_K (algebraMap K F_K c), ⟨_, rfl⟩⟩ : ι_K.fieldRange) • algebraMap E E_K e by
        change algebraMap (E ⊗[k] K) E_K (e ⊗ₜ[k] c) = ι_K (algebraMap K F_K c) * algebraMap E E_K e
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K (E ⊗[k] K) E_K,
          IsScalarTower.algebraMap_apply E (E ⊗[k] K) E_K, ← map_mul]
        change _ = algebraMap (E ⊗[k] K) E_K (((1 : E) ⊗ₜ[k] c) * (e ⊗ₜ[k] (1 : K)))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]) ▸
        Submodule.smul_mem _ _ (hmem_E e))
      (fun _ _ hx hy ↦ by rw [map_add]; exact S.add_mem hx hy)
  have hStop : Submodule.span ι_K.fieldRange (Set.range v) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors (E ⊗[k] K)) z
    have hs0 : algebraMap (E ⊗[k] K) E_K s.1 ≠ 0 := (IsFractionRing.injective (E ⊗[k] K) E_K
      |>.ne_iff' (map_zero _)).mpr (nonZeroDivisors.ne_zero s.2)
    rw [(eq_mul_inv_iff_mul_eq₀ hs0).mpr hs]; exact S.mul_mem (hT_mem r) (hS_inv _ (hT_mem s.1))
  exact Module.finite_def.mpr (hStop ▸ Submodule.fg_span (Set.finite_range v))
private theorem isIntegral_constExtAlgHom_fieldRange [IsDomain (F ⊗[k] K)] [IsDomain (E ⊗[k] K)]
    (ι : F →ₐ[k] E) [FiniteDimensional ι.fieldRange E] :
    Algebra.IsIntegral (constExtAlgHom (K := K) ι).fieldRange (FractionRing (E ⊗[k] K)) :=
  @Algebra.IsIntegral.of_finite _ _ _ _ _ (finiteDimensional_constExtAlgHom_fieldRange (K := K) ι)
end BaseChangeMap

private theorem conormPicZero_divisorClass {k K A : Type*} [Field k] [IsAlgClosed k] [Field K]
    [IsAlgClosed K] [Algebra k K] [Field A] [Algebra k A] [IsDomain (A ⊗[k] K)]
    (hA : IsFunctionField k A) (D : Divisor k A) (hD : Divisor.degree D = 0)
    (hc : (Place.orderSystem hA).divisorClass D ∈ (Divisor.degreeClass hA).ker) :
    conormPicZero (K := K) hA ⟨(Place.orderSystem hA).divisorClass D, hc⟩ =
      ⟨(Place.orderSystem (isFunctionFieldConstExt (K := K) hA)).divisorClass
        (divisorConorm (K := K) hA D), by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, degree_divisorConorm, hD]⟩ :=
  Subtype.ext ((coe_conormPicZero_apply hA _).trans (conormClassGroup_divisorClass hA D))

section AlgClosedPlaceCompat
variable {k K F E : Type*} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K]
  [Field F] [Field E] [Algebra k F] [Algebra k E] [IsDomain (F ⊗[k] K)] [IsDomain (E ⊗[k] K)]
  (hF : IsFunctionField k F) (hE : IsFunctionField k E) (ι : F →ₐ[k] E)
  [FiniteDimensional ι.fieldRange E]
omit [IsAlgClosed K] in
private theorem placeConorm_restrict_iff
    [Algebra.IsIntegral (constExtAlgHom (K := K) ι).fieldRange (FractionRing (E ⊗[k] K))]
    (P : Place k F) (R : Place k E) :
    (placeConorm (K := K) hE R).restrict K (constExtAlgHom (K := K) ι).fieldRange =
        (placeConorm (K := K) hF P).map (fieldRangeEquiv' (constExtAlgHom (K := K) ι)) ↔
      R.restrict k ι.fieldRange = P.map (fieldRangeEquiv' ι) := by
  let ι_K := constExtAlgHom (K := K) ι; let eι := fieldRangeEquiv' ι
  let eιK := fieldRangeEquiv' ι_K
  have hval_E : ∀ f : F, (placeConorm (K := K) hE R).valuation
      (algebraMap ι_K.fieldRange (FractionRing (E ⊗[k] K))
        (eιK (algebraMap F (FractionRing (F ⊗[k] K)) f))) = R.valuation (ι f) := fun f ↦ by
    change (placeConorm (K := K) hE R).valuation (ι_K (algebraMap F _ f)) = _
    rw [constExtAlgHom_algebraMap_base, placeConorm_valuation_algebraMap]
  constructor
  · intro h; rw [Place.restrict_eq_iff_isEquiv_comap] at h ⊢; intro a b
    obtain ⟨f₁, rfl⟩ := eι.surjective a; obtain ⟨f₂, rfl⟩ := eι.surjective b
    have h1 := h (eιK (algebraMap F (FractionRing (F ⊗[k] K)) f₁))
      (eιK (algebraMap F (FractionRing (F ⊗[k] K)) f₂))
    dsimp only [eι, eιK, ι_K] at h1 ⊢
    simp only [Valuation.comap_apply, Place.valuation_map, AlgEquiv.symm_apply_apply,
      placeConorm_valuation_algebraMap] at h1 ⊢
    change R.valuation (ι f₁) ≤ R.valuation (ι f₂) ↔ _; rwa [hval_E f₁, hval_E f₂] at h1
  · intro h; let Q := ((placeConorm (K := K) hE R).restrict K ι_K.fieldRange).map eιK.symm
    obtain ⟨t, ht⟩ := P.exists_isUniformizer
    have ht1 : P.ord t = 1 := (Place.isUniformizer_iff_ord_eq_one P).mp ht
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht1
    have hRt_ne : R.valuation (ι t) ≠ 1 := fun h1 ↦ by
      have hpow : R.valuation (algebraMap ι.fieldRange E (eι t)) =
          P.valuation t ^ Place.ramificationIdx ι.fieldRange R := by
        rw [Place.valuation_algebraMap_restrict k ι.fieldRange R, h, Place.valuation_map,
          AlgEquiv.symm_apply_apply]
      exact ((P.valuation_lt_one_iff_ord_pos ht0).mpr (by omega)).ne
        ((pow_eq_one_iff_left (Place.ramificationIdx_pos ι.fieldRange R).ne').mp
          (hpow.symm.trans h1))
    obtain ⟨P', hP'⟩ := exists_placeConorm_eq_of_not_trivialOn_base hF Q ⟨t, ht0, fun h1 ↦ by
      have hpow : (placeConorm (K := K) hE R).valuation (algebraMap ι_K.fieldRange _
          (eιK (algebraMap F (FractionRing (F ⊗[k] K)) t))) =
          Q.valuation (algebraMap F (FractionRing (F ⊗[k] K)) t) ^
            Place.ramificationIdx ι_K.fieldRange (placeConorm (K := K) hE R) := by
        rw [Place.valuation_algebraMap_restrict K ι_K.fieldRange (placeConorm (K := K) hE R)]
        simp only [Q, Place.valuation_map, AlgEquiv.symm_symm]
      rw [hval_E t, h1, one_pow] at hpow; exact hRt_ne hpow⟩
    have hPP' : P' = P := Place.valuation_isEquiv_iff.mp fun f₁ f₂ ↦ by
      have hQR := (Place.restrict_eq_iff_isEquiv_comap K ι_K.fieldRange (placeConorm (K := K) hE R)
        ((placeConorm (K := K) hE R).restrict K ι_K.fieldRange)).mp rfl
        (eιK (algebraMap F (FractionRing (F ⊗[k] K)) f₁))
        (eιK (algebraMap F (FractionRing (F ⊗[k] K)) f₂))
      have hRP := (Place.restrict_eq_iff_isEquiv_comap k ι.fieldRange R (P.map eι)).mp h
        (eι f₁) (eι f₂)
      simp only [Valuation.comap_apply, Place.valuation_map, AlgEquiv.symm_apply_apply] at hRP
      rw [← placeConorm_valuation_algebraMap (K := K) hF P' f₁,
        ← placeConorm_valuation_algebraMap (K := K) hF P' f₂, hP']
      simp only [Q, Place.valuation_map, AlgEquiv.symm_symm]
      rw [← hQR, Valuation.comap_apply, Valuation.comap_apply, hval_E f₁, hval_E f₂]; exact hRP
    rw [← hPP', hP']
    exact Place.ext <| Valuation.ext fun a ↦ by
      simp only [Q, eιK, ι_K, Place.valuation_map, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]
omit [IsAlgClosed K] [FiniteDimensional ι.fieldRange E] in
private theorem exists_placeConorm_of_restrict_eq
    [Algebra.IsIntegral (constExtAlgHom (K := K) ι).fieldRange (FractionRing (E ⊗[k] K))]
    (P : Place k F) {Q_E : Place K (FractionRing (E ⊗[k] K))}
    (hQ : Q_E.restrict K (constExtAlgHom (K := K) ι).fieldRange =
      (placeConorm (K := K) hF P).map (fieldRangeEquiv' (constExtAlgHom (K := K) ι))) :
    ∃ R : Place k E, placeConorm (K := K) hE R = Q_E := by
  let ι_K := constExtAlgHom (K := K) ι; let eιK := fieldRangeEquiv' ι_K
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have ht1 : P.ord t = 1 := (Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht1
  refine exists_placeConorm_eq_of_not_trivialOn_base hE Q_E ⟨ι t, (_root_.map_ne_zero ι).mpr ht0,
    fun h1 ↦ ?_⟩
  have hpow : Q_E.valuation (algebraMap ι_K.fieldRange (FractionRing (E ⊗[k] K))
      (eιK (algebraMap F (FractionRing (F ⊗[k] K)) t))) =
      P.valuation t ^ Place.ramificationIdx ι_K.fieldRange Q_E := by
    rw [Place.valuation_algebraMap_restrict K ι_K.fieldRange Q_E, hQ, Place.valuation_map,
      AlgEquiv.symm_apply_apply, placeConorm_valuation_algebraMap]
  change Q_E.valuation (ι_K (algebraMap F (FractionRing (F ⊗[k] K)) t)) = _ at hpow
  rw [constExtAlgHom_algebraMap_base, h1] at hpow
  exact ((P.valuation_lt_one_iff_ord_pos ht0).mpr (by omega)).ne
    ((pow_eq_one_iff_left (Place.ramificationIdx_pos ι_K.fieldRange Q_E).ne').mp hpow.symm)
include hF in omit [IsAlgClosed K] in
private theorem ramificationIdx_placeConorm
    [Algebra.IsIntegral (constExtAlgHom (K := K) ι).fieldRange (FractionRing (E ⊗[k] K))]
    (R : Place k E) :
    Place.ramificationIdx (constExtAlgHom (K := K) ι).fieldRange (placeConorm (K := K) hE R) =
      Place.ramificationIdx ι.fieldRange R := by
  let ι_K := constExtAlgHom (K := K) ι; let eι := fieldRangeEquiv' ι
  let eιK := fieldRangeEquiv' ι_K
  let P : Place k F := (Place.mapEquiv eι).symm (R.restrict k ι.fieldRange)
  have hRP : R.restrict k ι.fieldRange = P.map eι := by
    rw [← Place.mapEquiv_apply eι]; exact ((Place.mapEquiv eι).apply_symm_apply _).symm
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have ht1 : P.ord t = 1 := (Place.isUniformizer_iff_ord_eq_one P).mp ht
  have h1 : R.ord (algebraMap ι.fieldRange E (eι t)) = (Place.ramificationIdx ι.fieldRange R : ℤ) :=
    by rw [Place.ord_algebraMap_restrict k ι.fieldRange R (eι t), hRP, Place.ord_map_apply, ht1,
      mul_one]
  have h2 : (placeConorm (K := K) hE R).ord (algebraMap ι_K.fieldRange (FractionRing (E ⊗[k] K))
      (eιK (algebraMap F (FractionRing (F ⊗[k] K)) t))) =
      (Place.ramificationIdx ι_K.fieldRange (placeConorm (K := K) hE R) : ℤ) := by
    rw [Place.ord_algebraMap_restrict K ι_K.fieldRange (placeConorm (K := K) hE R),
      (placeConorm_restrict_iff (K := K) hF hE ι P R).mpr hRP, Place.ord_map_apply,
      placeConorm_ord_algebraMap, ht1, mul_one]
  have h3 : (placeConorm (K := K) hE R).ord (algebraMap ι_K.fieldRange (FractionRing (E ⊗[k] K))
      (eιK (algebraMap F (FractionRing (F ⊗[k] K)) t))) =
      R.ord (algebraMap ι.fieldRange E (eι t)) := by
    change (placeConorm (K := K) hE R).ord (ι_K (algebraMap F _ t)) = R.ord (ι t)
    rw [constExtAlgHom_algebraMap_base, placeConorm_ord_algebraMap]
  exact Int.natCast_inj.mp (h2.symm.trans (h3.trans h1))

private theorem conormPicZero_algHomConorm
    [Algebra.IsIntegral (constExtAlgHom (K := K) ι).fieldRange (FractionRing (E ⊗[k] K))]
    (x : (Divisor.degreeClass hF).ker) :
    let _ := finiteDimensional_constExtAlgHom_fieldRange (K := K) ι
    conormPicZero (K := K) hE (algHomConormPicZero hF hE ι x) =
      algHomConormPicZero (isFunctionFieldConstExt (K := K) hF)
        (isFunctionFieldConstExt (K := K) hE) (constExtAlgHom (K := K) ι)
        (conormPicZero (K := K) hF x) := by
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := K) ι
  let ι_K := constExtAlgHom (K := K) ι; let eι := fieldRangeEquiv' ι
  let eιK := fieldRangeEquiv' ι_K
  let hFK := isFunctionFieldConstExt (K := K) hF; let hEK := isFunctionFieldConstExt (K := K) hE
  rcases x with ⟨c, hc⟩; obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  have hD : Divisor.degree D = 0 := by
    rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
  apply Subtype.ext
  rw [coe_conormPicZero_apply hE, algHomConormPicZero_divisorClass hF hE ι D hD,
    conormClassGroup_divisorClass hE, conormPicZero_divisorClass hF D hD hc,
    algHomConormPicZero_divisorClass hFK hEK ι_K (divisorConorm (K := K) hF D)
      (by rw [degree_divisorConorm, hD])]
  congr 1; refine WeilDivisor.ext fun Q_E ↦ ?_
  by_cases hQr : Q_E ∈ Set.range (placeConorm (K := K) hE)
  · obtain ⟨R, rfl⟩ := hQr
    have hram : Place.ramificationIdx ι_K.fieldRange (placeConorm (K := K) hE R) =
        Place.ramificationIdx ι.fieldRange R := ramificationIdx_placeConorm (K := K) hF hE ι R
    rw [coeff_divisorConorm_placeConorm, Divisor.coeff_conorm, Divisor.coeff_conorm, hram]
    let P : Place k F := (Place.mapEquiv eι).symm (R.restrict k ι.fieldRange)
    have hQ_res := (placeConorm_restrict_iff (K := K) hF hE ι P R).mpr
      (by rw [← Place.mapEquiv_apply eι]; exact ((Place.mapEquiv eι).apply_symm_apply _).symm)
    change _ * D.coeff P = _ * (Finsupp.domCongr (Place.mapEquiv eιK)
      (divisorConorm (K := K) hF D)) ((placeConorm (K := K) hE R).restrict K ι_K.fieldRange)
    rw [hQ_res, ← Place.mapEquiv_apply eιK]
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    congr 1; exact (coeff_divisorConorm_placeConorm hF D P).symm
  · rw [coeff_divisorConorm_of_notMem_range hE _ hQr, Divisor.coeff_conorm]
    have hnot : (Place.mapEquiv eιK).symm (Q_E.restrict K ι_K.fieldRange) ∉
        Set.range (placeConorm (K := K) hF) := fun ⟨P, hP⟩ ↦ hQr <|
      exists_placeConorm_of_restrict_eq hF hE ι P (by
        rw [← Place.mapEquiv_apply eιK, hP]; exact ((Place.mapEquiv eιK).apply_symm_apply _).symm)
    change 0 = _ * (Finsupp.domCongr (Place.mapEquiv eιK) (divisorConorm (K := K) hF D))
      (Q_E.restrict K ι_K.fieldRange)
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    change 0 = _ * (divisorConorm (K := K) hF D).coeff _
    rw [coeff_divisorConorm_of_notMem_range hF D hnot, mul_zero]
private theorem conormPicZero_algHomNorm
    [Algebra.IsIntegral (constExtAlgHom (K := K) ι).fieldRange (FractionRing (E ⊗[k] K))]
    (y : (Divisor.degreeClass hE).ker) :
    let _ := finiteDimensional_constExtAlgHom_fieldRange (K := K) ι
    conormPicZero (K := K) hF (algHomNormPicZero hF hE ι y) =
      algHomNormPicZero (isFunctionFieldConstExt (K := K) hF)
        (isFunctionFieldConstExt (K := K) hE) (constExtAlgHom (K := K) ι)
        (conormPicZero (K := K) hE y) := by
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := K) ι
  let ι_K := constExtAlgHom (K := K) ι; let eι := fieldRangeEquiv' ι
  let eιK := fieldRangeEquiv' ι_K
  let hFK := isFunctionFieldConstExt (K := K) hF; let hEK := isFunctionFieldConstExt (K := K) hE
  rcases y with ⟨c, hc⟩; obtain ⟨D', rfl⟩ := (Place.orderSystem hE).divisorClass_surjective c
  have hD' : Divisor.degree D' = 0 := by
    rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
  apply Subtype.ext
  rw [coe_conormPicZero_apply hF, algHomNormPicZero_divisorClass hF hE ι D' hD',
    conormClassGroup_divisorClass hF, conormPicZero_divisorClass hE D' hD' hc,
    algHomNormPicZero_divisorClass hFK hEK ι_K (divisorConorm (K := K) hE D')
      (by rw [degree_divisorConorm, hD'])]
  congr 1; clear hc hD'; induction D' using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single R m =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      map_zsmul, map_zsmul, Divisor.norm_ofPoint,
      relativeDegree_eq_one_of_isAlgClosed (isFunctionField_of_algEquiv hF eι) hE R,
      Nat.cast_one, one_zsmul, WeilDivisor.domCongr_ofPoint, divisorConorm_ofPoint,
      divisorConorm_ofPoint, Divisor.norm_ofPoint,
      relativeDegree_eq_one_of_isAlgClosed (isFunctionField_of_algEquiv hFK eιK) hEK,
      Nat.cast_one, one_zsmul, WeilDivisor.domCongr_ofPoint]
    congr 2; let P : Place k F := (Place.mapEquiv eι).symm (R.restrict k ι.fieldRange)
    rw [(placeConorm_restrict_iff (K := K) hF hE ι P R).mpr (by
        rw [← Place.mapEquiv_apply eι]; exact ((Place.mapEquiv eι).apply_symm_apply _).symm),
      ← Place.mapEquiv_apply eιK]
    change placeConorm (K := K) hF P =
      (Place.mapEquiv eιK).symm ((Place.mapEquiv eιK) (placeConorm (K := K) hF P))
    exact ((Place.mapEquiv eιK).symm_apply_apply _).symm
/-- `conormPicZero` intertwines both `algHomConormPicZero` and `algHomNormPicZero` with their
constant-field base changes along `k →+* K` (`k, K` algebraically closed). -/
theorem conormPicZero_algHomConorm_and_norm :
    let _ := finiteDimensional_constExtAlgHom_fieldRange (K := K) ι
    (∀ x : (Divisor.degreeClass hF).ker,
      conormPicZero (K := K) hE (algHomConormPicZero hF hE ι x) =
        algHomConormPicZero (isFunctionFieldConstExt (K := K) hF)
          (isFunctionFieldConstExt (K := K) hE) (constExtAlgHom (K := K) ι)
          (conormPicZero (K := K) hF x)) ∧
    (∀ y : (Divisor.degreeClass hE).ker,
      conormPicZero (K := K) hF (algHomNormPicZero hF hE ι y) =
        algHomNormPicZero (isFunctionFieldConstExt (K := K) hF)
          (isFunctionFieldConstExt (K := K) hE) (constExtAlgHom (K := K) ι)
          (conormPicZero (K := K) hE y)) :=
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := K) ι
  let _ := isIntegral_constExtAlgHom_fieldRange (K := K) ι
  ⟨conormPicZero_algHomConorm hF hE ι, conormPicZero_algHomNorm hF hE ι⟩
end AlgClosedPlaceCompat

/-- `conormPicZero` intertwines `spanPicZeroEnd` with its constant-field base change. -/
theorem conormPicZero_spanPicZeroEnd {k K F E : Type*} [Field k] [IsAlgClosed k] [Field K]
    [IsAlgClosed K] [Algebra k K] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [IsDomain (F ⊗[k] K)] [IsDomain (E ⊗[k] K)] (hF : IsFunctionField k F)
    (hE : IsFunctionField k E) (ι₁ ι₂ : F →ₐ[k] E) [FiniteDimensional ι₁.fieldRange E]
    [FiniteDimensional ι₂.fieldRange E] (x : (Divisor.degreeClass hF).ker) :
    let _ := finiteDimensional_constExtAlgHom_fieldRange (K := K) ι₁
    let _ := finiteDimensional_constExtAlgHom_fieldRange (K := K) ι₂
    conormPicZero (K := K) hF (spanPicZeroEnd hF hE ι₁ ι₂ x) =
      spanPicZeroEnd (isFunctionFieldConstExt (K := K) hF) (isFunctionFieldConstExt (K := K) hE)
        (constExtAlgHom (K := K) ι₁) (constExtAlgHom (K := K) ι₂)
        (conormPicZero (K := K) hF x) := by
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := K) ι₁
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := K) ι₂
  change conormPicZero (K := K) hF (spanPicZeroEnd hF hE ι₁ ι₂ x) =
    spanPicZeroEnd (isFunctionFieldConstExt (K := K) hF) (isFunctionFieldConstExt (K := K) hE)
      (constExtAlgHom (K := K) ι₁) (constExtAlgHom (K := K) ι₂) (conormPicZero (K := K) hF x)
  rw [spanPicZeroEnd_apply, spanPicZeroEnd_apply,
    (conormPicZero_algHomConorm_and_norm hF hE ι₂).2,
    (conormPicZero_algHomConorm_and_norm hF hE ι₁).1]
end AlgClosedSpanBaseChange

/-! ### 3. Galois Equivariance of `ℚ`-Defined Spans and Automorphisms on `Pic⁰(F₀ ⊗_ℚ ℚ̄)[n]` -/

section GaloisEquivariance
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower
private theorem domCongr_comm {α β : Type*} (e : α ≃ β) (σ₁ : α ≃ α) (σ₂ : β ≃ β)
    (h : ∀ x, σ₂ (e x) = e (σ₁ x)) (D : WeilDivisor α) :
    Finsupp.domCongr σ₂ (Finsupp.domCongr e D) = Finsupp.domCongr e (Finsupp.domCongr σ₁ D) :=
  Finsupp.induction_linear D (by simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
    fun P _ ↦ by simp only [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul,
      WeilDivisor.domCongr_ofPoint, h P]

section RingEquivDivisors
variable {K A A' B B' : Type*} [Field K] [Field A] [Field A'] [Field B] [Field B']
  [Algebra K A] [Algebra K A'] [Algebra K B] [Algebra K B'] [Algebra A B] [Algebra A' B']
  [IsScalarTower K A B] [IsScalarTower K A' B']
private theorem domCongr_equivOfRingEquiv_conorm [FiniteDimensional A B] [FiniteDimensional A' B']
    (g : K ≃+* K) (σ : A ≃+* A') (τ : B ≃+* B')
    (hσK : ∀ c : K, σ (algebraMap K A c) = algebraMap K A' (g c))
    (hτK : ∀ c : K, τ (algebraMap K B c) = algebraMap K B' (g c))
    (hcomm : ∀ x : A, τ (algebraMap A B x) = algebraMap A' B' (σ x)) (D : Divisor K A) :
    Divisor.conorm K B' (Finsupp.domCongr (Place.equivOfRingEquiv g σ hσK) D) =
      Finsupp.domCongr (Place.equivOfRingEquiv g τ hτK) (Divisor.conorm K B D) := by
  refine WeilDivisor.ext fun Q' ↦ ?_
  obtain ⟨Q, rfl⟩ := (Place.equivOfRingEquiv g τ hτK).surjective Q'
  rw [Divisor.coeff_conorm, Place.ramificationIdx_equivOfRingEquiv_of_comm g τ hτK σ hcomm Q,
    Place.restrict_equivOfRingEquiv g τ hτK σ hcomm hσK Q]
  simp only [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]; exact (Divisor.coeff_conorm K B D Q).symm
private theorem domCongr_equivOfRingEquiv_norm [Algebra.IsIntegral A B] [Algebra.IsIntegral A' B']
    (g : K ≃+* K) (σ : A ≃+* A') (τ : B ≃+* B')
    (hσK : ∀ c : K, σ (algebraMap K A c) = algebraMap K A' (g c))
    (hτK : ∀ c : K, τ (algebraMap K B c) = algebraMap K B' (g c))
    (hcomm : ∀ x : A, τ (algebraMap A B x) = algebraMap A' B' (σ x)) (D' : Divisor K B) :
    Divisor.norm A' (Finsupp.domCongr (Place.equivOfRingEquiv g τ hτK) D') =
      Finsupp.domCongr (Place.equivOfRingEquiv g σ hσK) (Divisor.norm A D') := by
  induction D' using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | single Q _ =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      WeilDivisor.domCongr_ofPoint, Divisor.norm_ofPoint, Divisor.norm_ofPoint, map_zsmul,
      WeilDivisor.domCongr_ofPoint, Place.relativeDegree_equivOfRingEquiv_of_comm g τ hτK σ hcomm Q,
      Place.restrict_equivOfRingEquiv g τ hτK σ hcomm hσK Q]
end RingEquivDivisors

private theorem place_equivOfRingEquiv_comp_mapEquiv {K F A : Type*} [Field K] [Field F] [Field A]
    [Algebra K F] [Algebra K A] (g : K ≃+* K) (σF : F ≃+* F) (σA : A ≃+* A) (e : F ≃ₐ[K] A)
    (hσF : ∀ c : K, σF (algebraMap K F c) = algebraMap K F (g c))
    (hσA : ∀ c : K, σA (algebraMap K A c) = algebraMap K A (g c))
    (he : ∀ x : F, σA (e x) = e (σF x)) (P : Place K F) :
    Place.equivOfRingEquiv g σA hσA (Place.mapEquiv e P) =
      Place.mapEquiv e (Place.equivOfRingEquiv g σF hσF P) := by
  refine Place.ext <| Valuation.ext fun a ↦ ?_
  rw [Place.valuation_equivOfRingEquiv, Place.mapEquiv_apply, Place.mapEquiv_apply,
    Place.valuation_map, Place.valuation_map, Place.valuation_equivOfRingEquiv]
  congr 1; apply e.injective; apply σA.injective
  rw [e.apply_symm_apply, σA.apply_symm_apply, he, σF.apply_symm_apply, e.apply_symm_apply]
private theorem autConstExt_algebraMap_tensor {k K A : Type*} [Field k] [Field K] [Algebra k K]
    [Field A] [Algebra k A] (g : K ≃ₐ[k] K) (a : A) (c : K) :
    autConstExt (F := A) g (algebraMap (A ⊗[k] K) (FractionRing (A ⊗[k] K)) (a ⊗ₜ[k] c)) =
      algebraMap (A ⊗[k] K) (FractionRing (A ⊗[k] K)) (a ⊗ₜ[k] g c) := by
  have hsplit : ∀ (x : A) (y : K), algebraMap (A ⊗[k] K) (FractionRing (A ⊗[k] K)) (x ⊗ₜ[k] y) =
      algebraMap A (FractionRing (A ⊗[k] K)) x * algebraMap K (FractionRing (A ⊗[k] K)) y :=
    fun x y ↦ by
      rw [IsScalarTower.algebraMap_apply A (A ⊗[k] K) (FractionRing (A ⊗[k] K)),
        IsScalarTower.algebraMap_apply K (A ⊗[k] K) (FractionRing (A ⊗[k] K)), ← map_mul]
      change _ = algebraMap _ _ ((x ⊗ₜ[k] (1 : K)) * ((1 : A) ⊗ₜ[k] y))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hsplit a c, hsplit a (g c), map_mul, (autConstExt (F := A) g).commutes a,
    autConstExt_algebraMap_const (F := A) g c]
/-- Constant-field Galois automorphisms `id ⊗ g` commute with `constExtAlgHom ι`. -/
theorem autConstExt_comp_constExtAlgHom {k K F₀ E₀ : Type*} [Field k] [Field K] [Algebra k K]
    [Field F₀] [Field E₀] [Algebra k F₀] [Algebra k E₀] [IsDomain (F₀ ⊗[k] K)]
    [IsDomain (E₀ ⊗[k] K)] (ι : F₀ →ₐ[k] E₀) (g : K ≃ₐ[k] K) (z : FractionRing (F₀ ⊗[k] K)) :
    autConstExt (F := E₀) g (constExtAlgHom (K := K) ι z) =
      constExtAlgHom (K := K) ι (autConstExt (F := F₀) g z) :=
  ringHom_eq_on_fractionRing
    ((autConstExt (F := E₀) g).toRingHom.comp (constExtAlgHom (K := K) ι).toRingHom)
    ((constExtAlgHom (K := K) ι).toRingHom.comp (autConstExt (F := F₀) g).toRingHom) (fun t ↦
      TensorProduct.inductionOn t (fun a c ↦ by
        change autConstExt (F := E₀) g (constExtAlgHom (K := K) ι _) =
          constExtAlgHom (K := K) ι (autConstExt (F := F₀) g _)
        rw [constExtAlgHom_algebraMap_tensor, autConstExt_algebraMap_tensor,
          autConstExt_algebraMap_tensor, constExtAlgHom_algebraMap_tensor])
        (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])) z
private theorem degreeZeroClassGroupEquivOfRingEquiv_divisorClass {K A : Type*} [Field K]
    [Field A] [Algebra K A] (g : K ≃+* K) (hA : IsFunctionField K A) (σ : A ≃+* A)
    (hσ : ∀ c : K, σ (algebraMap K A c) = algebraMap K A (g c)) (D : Divisor K A)
    (hD : Divisor.degree D = 0)
    (hc : (Place.orderSystem hA).divisorClass D ∈ (Divisor.degreeClass hA).ker) :
    Divisor.degreeZeroClassGroupEquivOfRingEquiv g σ hσ hA hA
        ⟨(Place.orderSystem hA).divisorClass D, hc⟩ =
      ⟨(Place.orderSystem hA).divisorClass (Finsupp.domCongr (Place.equivOfRingEquiv g σ hσ) D),
        by rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass,
          Divisor.degree_domCongr_equivOfRingEquiv, hD]⟩ :=
  Subtype.ext ((Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply _ _ _ _ _ _).trans
    (Divisor.classGroupEquivOfRingEquiv_divisorClass _ _ _ _ _ D))
private theorem degreeZeroClassGroupEquivOfRingEquiv_algHomConorm_and_norm
    {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    (hF : IsFunctionField K F) (hE : IsFunctionField K E) (ι : F →ₐ[K] E)
    [FiniteDimensional ι.fieldRange E] (g : K ≃+* K) (σF : F ≃+* F) (σE : E ≃+* E)
    (hσF : ∀ c : K, σF (algebraMap K F c) = algebraMap K F (g c))
    (hσE : ∀ c : K, σE (algebraMap K E c) = algebraMap K E (g c))
    (hcomm : ∀ z : F, σE (ι z) = ι (σF z)) :
    (∀ x : (Divisor.degreeClass hF).ker,
      Divisor.degreeZeroClassGroupEquivOfRingEquiv g σE hσE hE hE (algHomConormPicZero hF hE ι x) =
        algHomConormPicZero hF hE ι
          (Divisor.degreeZeroClassGroupEquivOfRingEquiv g σF hσF hF hF x)) ∧
    (∀ y : (Divisor.degreeClass hE).ker,
      Divisor.degreeZeroClassGroupEquivOfRingEquiv g σF hσF hF hF (algHomNormPicZero hF hE ι y) =
        algHomNormPicZero hF hE ι
          (Divisor.degreeZeroClassGroupEquivOfRingEquiv g σE hσE hE hE y)) := by
  let eι : F ≃ₐ[K] ι.fieldRange := fieldRangeEquiv' ι
  let σA := eι.symm.toRingEquiv.trans (σF.trans eι.toRingEquiv)
  have hσA : ∀ c : K, σA (algebraMap K ι.fieldRange c) = algebraMap K ι.fieldRange (g c) :=
    fun c ↦ by change eι (σF (eι.symm _)) = _; rw [AlgEquiv.commutes, hσF, AlgEquiv.commutes]
  have hcomm_AE : ∀ a : ι.fieldRange,
      σE (algebraMap ι.fieldRange E a) = algebraMap ι.fieldRange E (σA a) := fun a ↦ by
    obtain ⟨z, rfl⟩ := eι.surjective a
    change σE (ι z) = ι (σF (eι.symm (eι z))); rw [eι.symm_apply_apply]; exact hcomm z
  have hpcomm := place_equivOfRingEquiv_comp_mapEquiv g σF σA eι hσF hσA fun z ↦ by
    change eι (σF (eι.symm (eι z))) = eι (σF z); rw [eι.symm_apply_apply]
  constructor
  · rintro ⟨c, hc⟩; obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
    have hD : Divisor.degree D = 0 := by
      rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
    apply Subtype.ext
    rw [degreeZeroClassGroupEquivOfRingEquiv_divisorClass g hF σF hσF D hD hc,
      Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
      algHomConormPicZero_divisorClass hF hE ι D hD, algHomConormPicZero_divisorClass hF hE ι _
        (by rw [Divisor.degree_domCongr_equivOfRingEquiv, hD]),
      Divisor.classGroupEquivOfRingEquiv_divisorClass]
    congr 1; rw [← domCongr_equivOfRingEquiv_conorm g σA σE hσA hσE hcomm_AE]
    congr 1; exact domCongr_comm (Place.mapEquiv eι) _ _ hpcomm D
  · rintro ⟨c, hc⟩; obtain ⟨D', rfl⟩ := (Place.orderSystem hE).divisorClass_surjective c
    have hD' : Divisor.degree D' = 0 := by
      rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
    apply Subtype.ext
    rw [degreeZeroClassGroupEquivOfRingEquiv_divisorClass g hE σE hσE D' hD' hc,
      Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
      algHomNormPicZero_divisorClass hF hE ι D' hD', algHomNormPicZero_divisorClass hF hE ι _
        (by rw [Divisor.degree_domCongr_equivOfRingEquiv, hD']),
      Divisor.classGroupEquivOfRingEquiv_divisorClass]
    congr 1; rw [domCongr_equivOfRingEquiv_norm g σA σE hσA hσE hcomm_AE]
    refine domCongr_comm (Place.mapEquiv eι).symm _ _ (fun Q ↦ (Place.mapEquiv eι).injective ?_) _
    rw [Equiv.apply_symm_apply, ← hpcomm, Equiv.apply_symm_apply]
/-- `autPicZeroEquiv` commutes with both `algHomConormPicZero` and `algHomNormPicZero` along the
constant-field base change of any finite `k`-algebra homomorphism `ι : F₀ →ₐ[k] E₀`. -/
theorem autPicZeroEquiv_algHomConorm_and_norm {k K F₀ E₀ : Type*} [Field k] [Field K] [Algebra k K]
    [Field F₀] [Field E₀] [Algebra k F₀] [Algebra k E₀]
    [IsDomain (F₀ ⊗[k] K)] [IsDomain (E₀ ⊗[k] K)]
    (hF₀ : IsFunctionField k F₀) (hE₀ : IsFunctionField k E₀)
    (ι : F₀ →ₐ[k] E₀) [FiniteDimensional ι.fieldRange E₀] (g : K ≃ₐ[k] K) :
    let _ := finiteDimensional_constExtAlgHom_fieldRange (K := K) ι
    (∀ x : (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF₀)).ker,
      autPicZeroEquiv (K := K) hE₀ g
          (algHomConormPicZero (isFunctionFieldConstExt (K := K) hF₀)
            (isFunctionFieldConstExt (K := K) hE₀) (constExtAlgHom (K := K) ι) x) =
        algHomConormPicZero (isFunctionFieldConstExt (K := K) hF₀)
          (isFunctionFieldConstExt (K := K) hE₀) (constExtAlgHom (K := K) ι)
          (autPicZeroEquiv (K := K) hF₀ g x)) ∧
    (∀ y : (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hE₀)).ker,
      autPicZeroEquiv (K := K) hF₀ g
          (algHomNormPicZero (isFunctionFieldConstExt (K := K) hF₀)
            (isFunctionFieldConstExt (K := K) hE₀) (constExtAlgHom (K := K) ι) y) =
        algHomNormPicZero (isFunctionFieldConstExt (K := K) hF₀)
          (isFunctionFieldConstExt (K := K) hE₀) (constExtAlgHom (K := K) ι)
          (autPicZeroEquiv (K := K) hE₀ g y)) :=
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := K) ι
  degreeZeroClassGroupEquivOfRingEquiv_algHomConorm_and_norm
    (isFunctionFieldConstExt (K := K) hF₀) (isFunctionFieldConstExt (K := K) hE₀) _ g.toRingEquiv
    (autConstExt (F := F₀) g).toRingEquiv (autConstExt (F := E₀) g).toRingEquiv
    (autConstExt_algebraMap_const (F := F₀) g) (autConstExt_algebraMap_const (F := E₀) g)
    (autConstExt_comp_constExtAlgHom ι g)

section GaloisMaps
variable {F₀ E₀ : Type v} [Field F₀] [Field E₀] [Algebra ℚ F₀] [Algebra ℚ E₀]
  (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
/-- Torsion endomorphism of `Pic⁰(FractionRing (F₀ ⊗[ℚ] ℚ̄))[n]` induced by `(E₀, ι₁, ι₂)`. -/
noncomputable def algSpanPicZeroTorsionEnd (hE₀ : IsFunctionField ℚ E₀)
    (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (n : ℕ) (ι₁ ι₂ : F₀ →ₐ[ℚ] E₀)
    [FiniteDimensional ι₁.fieldRange E₀] [FiniteDimensional ι₂.fieldRange E₀] :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)
      →+ AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ) :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hexE₀ (AlgebraicClosure ℚ)
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ) ι₁
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ) ι₂
  restrictPicZeroEndToTorsion (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀) n
    (spanPicZeroEnd (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)
      (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hE₀)
      (constExtAlgHom (K := AlgebraicClosure ℚ) ι₁) (constExtAlgHom (K := AlgebraicClosure ℚ) ι₂))
/-- Torsion endomorphism of `Pic⁰(FractionRing (F₀ ⊗[ℚ] ℚ̄))[n]` induced by `σ : F₀ ≃ₐ[ℚ] F₀`. -/
noncomputable def algAutPicZeroTorsionEnd (n : ℕ) (σ : F₀ ≃ₐ[ℚ] F₀) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)
      →+ AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ) :=
  let _ := finiteDimensional_algEquiv_fieldRange σ; let _ := finiteDimensional_id_fieldRange ℚ F₀
  algSpanPicZeroTorsionEnd hF₀ hex₀ hF₀ hex₀ n σ.toAlgHom (AlgHom.id ℚ F₀)
/-- **Galois Equivariance of `ℚ`-Defined Finite Spans on `Pic⁰(F₀ ⊗_ℚ ℚ̄)[n]`**: for every
`ℚ`-defined finite span `(E₀, ι₁, ι₂)` and `g : Gal(ℚ̄/ℚ)`, `norm_{ι₂} ∘ conorm_{ι₁}` commutes
with `galoisActionPicZeroTorsion`. -/
theorem galoisActionPicZeroTorsion_comm_span (hE₀ : IsFunctionField ℚ E₀)
    (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (n : ℕ) (ι₁ ι₂ : F₀ →ₐ[ℚ] E₀)
    [FiniteDimensional ι₁.fieldRange E₀] [FiniteDimensional ι₂.fieldRange E₀]
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (t : let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n g)
        (algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ t) =
      algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂
        (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n g) t) := by
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hexE₀ (AlgebraicClosure ℚ)
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ) ι₁
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ) ι₂
  let hF := isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀
  let hE := isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hE₀
  apply Subtype.ext
  change autPicZeroEquiv (K := AlgebraicClosure ℚ) hF₀ g
      (spanPicZeroEnd hF hE (constExtAlgHom (K := AlgebraicClosure ℚ) ι₁)
        (constExtAlgHom (K := AlgebraicClosure ℚ) ι₂) t.1) =
    spanPicZeroEnd hF hE (constExtAlgHom (K := AlgebraicClosure ℚ) ι₁)
      (constExtAlgHom (K := AlgebraicClosure ℚ) ι₂)
      (autPicZeroEquiv (K := AlgebraicClosure ℚ) hF₀ g t.1)
  rw [spanPicZeroEnd_apply, spanPicZeroEnd_apply,
    (autPicZeroEquiv_algHomConorm_and_norm hF₀ hE₀ ι₂ g).2,
    (autPicZeroEquiv_algHomConorm_and_norm hF₀ hE₀ ι₁ g).1]
/-- **Galois Equivariance of `ℚ`-Automorphisms on `Pic⁰(F₀ ⊗_ℚ ℚ̄)[n]`**: every `σ : F₀ ≃ₐ[ℚ] F₀`
commutes with `galoisActionPicZeroTorsion`. -/
theorem galoisActionPicZeroTorsion_comm_aut (n : ℕ) (σ : F₀ ≃ₐ[ℚ] F₀)
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (t : let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n g)
        (algAutPicZeroTorsionEnd hF₀ hex₀ n σ t) =
      algAutPicZeroTorsionEnd hF₀ hex₀ n σ
        (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n g) t) :=
  let _ := finiteDimensional_algEquiv_fieldRange σ; let _ := finiteDimensional_id_fieldRange ℚ F₀
  galoisActionPicZeroTorsion_comm_span hF₀ hex₀ hF₀ hex₀ n σ.toAlgHom (AlgHom.id ℚ F₀) g t
end GaloisMaps
end GaloisEquivariance

/-! ### 4. Canonical `ℚ̄`-to-Dual-Modular-Symbols Torsion Isomorphism -/

section ComplexComparison
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower
/-- Chosen `ℚ`-algebra embedding `AlgebraicClosure ℚ →ₐ[ℚ] ℂ` via `IsAlgClosed.lift`. -/
noncomputable def ratAlgClosureToComplex : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift

section ComplexBase
variable {F₀ : Type*} [Field F₀] [Algebra ℚ F₀] (hF₀ : IsFunctionField ℚ F₀)
  (hex₀ : IsIntegrallyClosedIn ℚ F₀)
include hF₀ hex₀
private theorem isDomain_tensorProduct_complex : IsDomain (F₀ ⊗[ℚ] ℂ) :=
  let _ := isGeometricallyReduced_of_perfectField hF₀
  isDomain_tensorProduct_of_isGeometricallyReduced hex₀ ℂ
/-- `ℂ ⊗[ℚ] F₀` is an integral domain for a function field `F₀ / ℚ` with exact constants. -/
theorem isDomain_complex_tensorProduct : IsDomain (ℂ ⊗[ℚ] F₀) :=
  let _ := isDomain_tensorProduct_complex hF₀ hex₀
  (Algebra.TensorProduct.comm ℚ ℂ F₀).toRingEquiv.injective.isDomain
    (Algebra.TensorProduct.comm ℚ ℂ F₀).toRingEquiv.toRingHom
private noncomputable def tensorCommComplexEquiv :
    let _ := isDomain_tensorProduct_complex hF₀ hex₀
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    FractionRing (F₀ ⊗[ℚ] ℂ) ≃ₐ[ℂ] FractionRing (ℂ ⊗[ℚ] F₀) := by
  let _ := isDomain_tensorProduct_complex hF₀ hex₀; let _ := isDomain_complex_tensorProduct hF₀ hex₀
  refine AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv
    (Algebra.TensorProduct.comm ℚ F₀ ℂ).toRingEquiv) fun c ↦ ?_
  rw [IsScalarTower.algebraMap_apply ℂ (F₀ ⊗[ℚ] ℂ) (FractionRing (F₀ ⊗[ℚ] ℂ)),
    IsScalarTower.algebraMap_apply ℂ (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀))]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ ((1 : F₀) ⊗ₜ[ℚ] c)
/-- `FractionRing (ℂ ⊗[ℚ] F₀)` is a one-variable algebraic function field over `ℂ`. -/
theorem isFunctionField_complex_tensorProduct :
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    IsFunctionField ℂ (FractionRing (ℂ ⊗[ℚ] F₀)) :=
  let _ := isDomain_tensorProduct_complex hF₀ hex₀; let _ := isDomain_complex_tensorProduct hF₀ hex₀
  isFunctionField_of_algEquiv (isFunctionFieldConstExt (K := ℂ) hF₀)
    (tensorCommComplexEquiv hF₀ hex₀)
end ComplexBase

section ComplexMaps
variable {F₀ E₀ : Type*} [Field F₀] [Field E₀] [Algebra ℚ F₀] [Algebra ℚ E₀]
  (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
/-- Complex base change `FractionRing (ℂ ⊗[ℚ] F₀) →ₐ[ℂ] FractionRing (ℂ ⊗[ℚ] E₀)` of `ι`. -/
noncomputable def complexBaseChangeAlgHom (hE₀ : IsFunctionField ℚ E₀)
    (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (ι : F₀ →ₐ[ℚ] E₀) :
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    let _ := isDomain_complex_tensorProduct hE₀ hexE₀
    FractionRing (ℂ ⊗[ℚ] F₀) →ₐ[ℂ] FractionRing (ℂ ⊗[ℚ] E₀) :=
  let _ := isDomain_tensorProduct_complex hF₀ hex₀
  let _ := isDomain_tensorProduct_complex hE₀ hexE₀
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hE₀ hexE₀
  (tensorCommComplexEquiv hE₀ hexE₀).toAlgHom.comp
    ((constExtAlgHom (K := ℂ) ι).comp (tensorCommComplexEquiv hF₀ hex₀).symm.toAlgHom)
theorem complexBaseChangeAlgHom_algebraMap_tensor (hE₀ : IsFunctionField ℚ E₀)
    (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (ι : F₀ →ₐ[ℚ] E₀) (c : ℂ) (a : F₀) :
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    let _ := isDomain_complex_tensorProduct hE₀ hexE₀
    complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι
        (algebraMap (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀)) (c ⊗ₜ[ℚ] a)) =
      algebraMap (ℂ ⊗[ℚ] E₀) (FractionRing (ℂ ⊗[ℚ] E₀)) (c ⊗ₜ[ℚ] ι a) := by
  let _ := isDomain_tensorProduct_complex hF₀ hex₀; let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let _ := isDomain_tensorProduct_complex hE₀ hexE₀
  let _ := isDomain_complex_tensorProduct hE₀ hexE₀
  have h1 : (tensorCommComplexEquiv hF₀ hex₀).symm
      (algebraMap (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀)) (c ⊗ₜ[ℚ] a)) =
      algebraMap (F₀ ⊗[ℚ] ℂ) (FractionRing (F₀ ⊗[ℚ] ℂ)) (a ⊗ₜ[ℚ] c) :=
    (tensorCommComplexEquiv hF₀ hex₀).injective <| by
      rw [AlgEquiv.apply_symm_apply]
      change algebraMap (ℂ ⊗[ℚ] F₀) _ ((Algebra.TensorProduct.comm ℚ F₀ ℂ).toRingEquiv (a ⊗ₜ c)) =
        IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (F₀ ⊗[ℚ] ℂ))
          (L := FractionRing (ℂ ⊗[ℚ] F₀)) (Algebra.TensorProduct.comm ℚ F₀ ℂ).toRingEquiv
          (algebraMap (F₀ ⊗[ℚ] ℂ) _ (a ⊗ₜ[ℚ] c))
      exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ (a ⊗ₜ[ℚ] c)).symm
  change tensorCommComplexEquiv hE₀ hexE₀
    (constExtAlgHom (K := ℂ) ι ((tensorCommComplexEquiv hF₀ hex₀).symm _)) = _
  rw [h1, constExtAlgHom_algebraMap_tensor]
  change IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (E₀ ⊗[ℚ] ℂ))
      (L := FractionRing (ℂ ⊗[ℚ] E₀)) (Algebra.TensorProduct.comm ℚ E₀ ℂ).toRingEquiv
      (algebraMap (E₀ ⊗[ℚ] ℂ) _ (ι a ⊗ₜ[ℚ] c)) =
    algebraMap (ℂ ⊗[ℚ] E₀) _ ((Algebra.TensorProduct.comm ℚ E₀ ℂ).toRingEquiv (ι a ⊗ₜ[ℚ] c))
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ (ι a ⊗ₜ[ℚ] c)
theorem finiteDimensional_complexBaseChangeAlgHom_fieldRange (hE₀ : IsFunctionField ℚ E₀)
    (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (ι : F₀ →ₐ[ℚ] E₀) [FiniteDimensional ι.fieldRange E₀] :
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    let _ := isDomain_complex_tensorProduct hE₀ hexE₀
    FiniteDimensional (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι).fieldRange
      (FractionRing (ℂ ⊗[ℚ] E₀)) := by
  let _ := isDomain_tensorProduct_complex hF₀ hex₀; let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let _ := isDomain_tensorProduct_complex hE₀ hexE₀
  let _ := isDomain_complex_tensorProduct hE₀ hexE₀
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := ℂ) ι
  let eE := tensorCommComplexEquiv hE₀ hexE₀
  have hrange : (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι).fieldRange =
      ((constExtAlgHom (K := ℂ) ι).fieldRange).map eE.toAlgHom := by
    ext w
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨constExtAlgHom (K := ℂ) ι ((tensorCommComplexEquiv hF₀ hex₀).symm x),
        ⟨_, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hw⟩ ↦ ⟨tensorCommComplexEquiv hF₀ hex₀ x, ?_⟩⟩
    change eE (constExtAlgHom (K := ℂ) ι ((tensorCommComplexEquiv hF₀ hex₀).symm
      (tensorCommComplexEquiv hF₀ hex₀ x))) = w; rwa [AlgEquiv.symm_apply_apply]
  let eRng : (constExtAlgHom (K := ℂ) ι).fieldRange ≃+*
      (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι).fieldRange :=
    { toFun := fun a ↦ ⟨eE a.1, hrange ▸ ⟨a.1, a.2, rfl⟩⟩
      invFun := fun b ↦ ⟨eE.symm b.1, by
        have hb : b.1 ∈ ((constExtAlgHom (K := ℂ) ι).fieldRange).map eE.toAlgHom := hrange ▸ b.2
        rcases hb with ⟨y, hy, hyb⟩; change eE y = b.1 at hyb
        rw [← hyb, eE.symm_apply_apply]; exact hy⟩
      left_inv := fun a ↦ Subtype.ext (eE.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (eE.apply_symm_apply b.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eE _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eE _ _) }
  exact Module.Finite.of_equiv_equiv eRng eE.toRingEquiv (RingHom.ext fun _ ↦ rfl)
/-- Complex base-change span endomorphism on `Pic⁰(FractionRing (ℂ ⊗[ℚ] F₀))[n]` attached to
`(E₀, ι₁, ι₂)`. -/
noncomputable def complexSpanPicZeroTorsionEnd (hE₀ : IsFunctionField ℚ E₀)
    (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (n : ℕ) (ι₁ ι₂ : F₀ →ₐ[ℚ] E₀)
    [FiniteDimensional ι₁.fieldRange E₀] [FiniteDimensional ι₂.fieldRange E₀] :
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionField_complex_tensorProduct hF₀ hex₀)).ker (n : ℤ)
      →+ AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionField_complex_tensorProduct hF₀ hex₀)).ker (n : ℤ) :=
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hE₀ hexE₀
  let _ := finiteDimensional_complexBaseChangeAlgHom_fieldRange hF₀ hex₀ hE₀ hexE₀ ι₁
  let _ := finiteDimensional_complexBaseChangeAlgHom_fieldRange hF₀ hex₀ hE₀ hexE₀ ι₂
  restrictPicZeroEndToTorsion (isFunctionField_complex_tensorProduct hF₀ hex₀) n
    (spanPicZeroEnd (isFunctionField_complex_tensorProduct hF₀ hex₀)
      (isFunctionField_complex_tensorProduct hE₀ hexE₀)
      (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₁)
      (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₂))
/-- Complex base-change automorphism on `Pic⁰(FractionRing (ℂ ⊗[ℚ] F₀))[n]` attached to `σ`. -/
noncomputable def complexAutPicZeroTorsionEnd (n : ℕ) (σ : F₀ ≃ₐ[ℚ] F₀) :
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionField_complex_tensorProduct hF₀ hex₀)).ker (n : ℤ)
      →+ AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionField_complex_tensorProduct hF₀ hex₀)).ker (n : ℤ) :=
  let _ := finiteDimensional_algEquiv_fieldRange σ; let _ := finiteDimensional_id_fieldRange ℚ F₀
  complexSpanPicZeroTorsionEnd hF₀ hex₀ hF₀ hex₀ n σ.toAlgHom (AlgHom.id ℚ F₀)
end ComplexMaps

section WithComplexEmbedding
private noncomputable local instance instAlgRatClosureComplex : Algebra (AlgebraicClosure ℚ) ℂ :=
  ratAlgClosureToComplex.toRingHom.toAlgebra
private local instance instScalarTowerRatClosureComplex :
    IsScalarTower ℚ (AlgebraicClosure ℚ) ℂ :=
  IsScalarTower.of_algebraMap_eq fun q ↦ (ratAlgClosureToComplex.commutes q).symm

section ComplexTensorBase
variable {F₀ : Type*} [Field F₀] [Algebra ℚ F₀] (hF₀ : IsFunctionField ℚ F₀)
  (hex₀ : IsIntegrallyClosedIn ℚ F₀)
include hF₀ hex₀
private noncomputable def constExtComplexTensorEquiv :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ⊗[AlgebraicClosure ℚ] ℂ) ≃+* (ℂ ⊗[ℚ] F₀) :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let F := FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
  let j := RingEquiv.ofBijective (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F)
    (algebraMap_tensor_geomFunctionField_bijective hF₀ hex₀)
  let jAlg : (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ] F := AlgEquiv.ofRingEquiv (f := j)
    fun c ↦ (IsScalarTower.algebraMap_apply (AlgebraicClosure ℚ)
      (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F c).symm
  let commF : (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ] (AlgebraicClosure ℚ ⊗[ℚ] F₀) :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm ℚ F₀ (AlgebraicClosure ℚ)).toRingEquiv)
      fun _ ↦ rfl
  (Algebra.TensorProduct.comm (AlgebraicClosure ℚ) F ℂ).toRingEquiv.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := AlgebraicClosure ℚ) (A₁ := ℂ))
      (jAlg.symm.trans commF)).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange ℚ (AlgebraicClosure ℚ) ℂ ℂ F₀).toRingEquiv
private theorem constExtComplexTensorEquiv_apply (a : F₀) (b : AlgebraicClosure ℚ) (c : ℂ) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    constExtComplexTensorEquiv hF₀ hex₀
        ((algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
            (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)) (a ⊗ₜ[ℚ] b))
          ⊗ₜ[AlgebraicClosure ℚ] c) = (ratAlgClosureToComplex b * c) ⊗ₜ[ℚ] a := by
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let j := RingEquiv.ofBijective (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
    (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)))
    (algebraMap_tensor_geomFunctionField_bijective hF₀ hex₀)
  dsimp only [constExtComplexTensorEquiv, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
  rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  change Algebra.TensorProduct.cancelBaseChange ℚ (AlgebraicClosure ℚ) ℂ ℂ F₀
    (c ⊗ₜ[AlgebraicClosure ℚ] (Algebra.TensorProduct.comm ℚ F₀ (AlgebraicClosure ℚ)
      (j.symm (j (a ⊗ₜ[ℚ] b))))) = _
  rw [j.symm_apply_apply, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.cancelBaseChange_tmul]; rfl
private theorem isDomain_geom_complex :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    IsDomain (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ⊗[AlgebraicClosure ℚ] ℂ) :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isGeometricallyReduced_of_perfectField
    (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)
  isDomain_tensorProduct_of_isGeometricallyReduced (isIntegrallyClosedIn_of_isAlgClosed
    (k := AlgebraicClosure ℚ) (A := FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ))) ℂ
private noncomputable def constExtComplexEquiv :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    let _ := isDomain_geom_complex hF₀ hex₀; let _ := isDomain_complex_tensorProduct hF₀ hex₀
    FractionRing (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ⊗[AlgebraicClosure ℚ] ℂ) ≃ₐ[ℂ]
      FractionRing (ℂ ⊗[ℚ] F₀) := by
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_geom_complex hF₀ hex₀; let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let F := FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
  refine AlgEquiv.ofRingEquiv
    (f := IsFractionRing.ringEquivOfRingEquiv (constExtComplexTensorEquiv hF₀ hex₀)) fun c ↦ ?_
  rw [IsScalarTower.algebraMap_apply ℂ (F ⊗[AlgebraicClosure ℚ] ℂ)
      (FractionRing (F ⊗[AlgebraicClosure ℚ] ℂ)),
    IsScalarTower.algebraMap_apply ℂ (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀)),
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1; change constExtComplexTensorEquiv hF₀ hex₀ ((1 : F) ⊗ₜ[AlgebraicClosure ℚ] c) = _
  have h1 : (1 : F) = algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F ((1 : F₀) ⊗ₜ 1) := (map_one _).symm
  rw [h1, constExtComplexTensorEquiv_apply, map_one, one_mul]; rfl
private theorem constExtComplexEquiv_algebraMap
    (x : FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ⊗[AlgebraicClosure ℚ] ℂ) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    let _ := isDomain_geom_complex hF₀ hex₀; let _ := isDomain_complex_tensorProduct hF₀ hex₀
    constExtComplexEquiv hF₀ hex₀ (algebraMap _ _ x) =
      algebraMap (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀))
        (constExtComplexTensorEquiv hF₀ hex₀ x) := by
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_geom_complex hF₀ hex₀; let _ := isDomain_complex_tensorProduct hF₀ hex₀
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (constExtComplexTensorEquiv hF₀ hex₀) x
private theorem exists_algClosure_place (basePlace : Place ℚ F₀) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    ∃ Q₀ : Place (AlgebraicClosure ℚ) (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)),
      Q₀.degree = 1 := by
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let F := FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
  have _ : Algebra.IsAlgebraic F₀ F := isAlgebraic_of_constantCompositum_eq_top (k := ℚ)
    (k' := AlgebraicClosure ℚ) (F := F₀) (F' := F) (by
      rw [constantCompositum_def]
      exact adjoin_range_right_eq_top_of_isFractionRing_tensorProduct (k := ℚ))
  have _ : Algebra.IsIntegral F₀ F := Algebra.IsAlgebraic.isIntegral
  have hF := isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀
  obtain ⟨Q₀, _⟩ := Place.restrict_surjective (k := ℚ) (k' := AlgebraicClosure ℚ) hF basePlace
  exact ⟨Q₀, Q₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hF⟩
end ComplexTensorBase

private theorem constExtComplexEquiv_comp_constExtAlgHom {F₀ E₀ : Type v} [Field F₀] [Field E₀]
    [Algebra ℚ F₀] [Algebra ℚ E₀] (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (ι : F₀ →ₐ[ℚ] E₀) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hexE₀ (AlgebraicClosure ℚ)
    let _ := isDomain_geom_complex hF₀ hex₀; let _ := isDomain_geom_complex hE₀ hexE₀
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    let _ := isDomain_complex_tensorProduct hE₀ hexE₀
    (constExtComplexEquiv hE₀ hexE₀).toAlgHom.comp
        (constExtAlgHom (K := ℂ) (constExtAlgHom (K := AlgebraicClosure ℚ) ι)) =
      (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι).comp
        (constExtComplexEquiv hF₀ hex₀).toAlgHom := by
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hexE₀ (AlgebraicClosure ℚ)
  let _ := isDomain_geom_complex hF₀ hex₀; let _ := isDomain_geom_complex hE₀ hexE₀
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hE₀ hexE₀
  let F := FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
  let ιbar := constExtAlgHom (K := AlgebraicClosure ℚ) ι
  have hbij : Function.Bijective (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F) :=
    algebraMap_tensor_geomFunctionField_bijective hF₀ hex₀
  let φ₁ : FractionRing (F ⊗[AlgebraicClosure ℚ] ℂ) →+* FractionRing (ℂ ⊗[ℚ] E₀) :=
    (constExtComplexEquiv hE₀ hexE₀).toRingHom.comp (constExtAlgHom (K := ℂ) ιbar).toRingHom
  let φ₂ : FractionRing (F ⊗[AlgebraicClosure ℚ] ℂ) →+* FractionRing (ℂ ⊗[ℚ] E₀) :=
    (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι).toRingHom.comp
      (constExtComplexEquiv hF₀ hex₀).toRingHom
  let ιF := algebraMap (F ⊗[AlgebraicClosure ℚ] ℂ) (FractionRing (F ⊗[AlgebraicClosure ℚ] ℂ))
  refine AlgHom.ext fun w ↦ ringHom_eq_on_fractionRing φ₁ φ₂ (fun x ↦
    TensorProduct.inductionOn x (fun z c ↦ by
      obtain ⟨t, rfl⟩ := hbij.2 z
      refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by
        have heq : ιF (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F (t₁ + t₂) ⊗ₜ c) =
            ιF (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F t₁ ⊗ₜ c) +
            ιF (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) F t₂ ⊗ₜ c) := by
          rw [RingHom.map_add, TensorProduct.add_tmul, RingHom.map_add]
        exact (congrArg φ₁ heq).trans ((φ₁.map_add _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans
          ((φ₂.map_add _ _).symm.trans (congrArg φ₂ heq.symm)))))
      change constExtComplexEquiv hE₀ hexE₀ (constExtAlgHom (K := ℂ) ιbar _) =
        complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι (constExtComplexEquiv hF₀ hex₀ _)
      rw [constExtAlgHom_algebraMap_tensor, constExtAlgHom_algebraMap_tensor,
        constExtComplexEquiv_algebraMap, constExtComplexEquiv_algebraMap,
        constExtComplexTensorEquiv_apply, constExtComplexTensorEquiv_apply,
        complexBaseChangeAlgHom_algebraMap_tensor])
      (fun x₁ x₂ hx hy ↦ (congrArg φ₁ (ιF.map_add x₁ x₂)).trans ((φ₁.map_add _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans
          ((φ₂.map_add _ _).symm.trans (congrArg φ₂ (ιF.map_add x₁ x₂).symm)))))) w
private theorem degreeZeroClassGroupEquivOfAlgEquiv_spanPicZeroEnd
    {K F E F' E' : Type*} [Field K] [Field F] [Field E] [Field F'] [Field E']
    [Algebra K F] [Algebra K E] [Algebra K F'] [Algebra K E']
    (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (hF' : IsFunctionField K F') (hE' : IsFunctionField K E')
    (ι₁ ι₂ : F →ₐ[K] E) (ι₁' ι₂' : F' →ₐ[K] E')
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    [FiniteDimensional ι₁'.fieldRange E'] [FiniteDimensional ι₂'.fieldRange E']
    (eF : F ≃ₐ[K] F') (eE : E ≃ₐ[K] E') (hcomm₁ : eE.toAlgHom.comp ι₁ = ι₁'.comp eF.toAlgHom)
    (hcomm₂ : eE.toAlgHom.comp ι₂ = ι₂'.comp eF.toAlgHom) (x : (Divisor.degreeClass hF).ker) :
    degreeZeroClassGroupEquivOfAlgEquiv hF hF' eF (spanPicZeroEnd hF hE ι₁ ι₂ x) =
      spanPicZeroEnd hF' hE' ι₁' ι₂' (degreeZeroClassGroupEquivOfAlgEquiv hF hF' eF x) := by
  let _ := finiteDimensional_algEquiv_fieldRange_of_ne eF
  let _ := finiteDimensional_algEquiv_fieldRange_of_ne eE
  let _ := finiteDimensional_comp_fieldRange ι₁ eE.toAlgHom
  let _ := finiteDimensional_comp_fieldRange eF.toAlgHom ι₁'
  let _ := finiteDimensional_comp_fieldRange ι₂ eE.toAlgHom
  let _ := finiteDimensional_comp_fieldRange eF.toAlgHom ι₂'
  have hcon : (degreeZeroClassGroupEquivOfAlgEquiv hE hE' eE).toAddMonoidHom.comp
      (algHomConormPicZero hF hE ι₁) = (algHomConormPicZero hF' hE' ι₁').comp
      (degreeZeroClassGroupEquivOfAlgEquiv hF hF' eF).toAddMonoidHom := by
    rw [← algHomConormPicZero_algEquiv hE hE' eE, ← algHomConormPicZero_comp hF hE hE' ι₁
        eE.toAlgHom, algHomConormPicZero_congr hF hE' hcomm₁,
      algHomConormPicZero_comp hF hF' hE' eF.toAlgHom ι₁',
      algHomConormPicZero_algEquiv hF hF' eF]
  have hconx := DFunLike.congr_fun hcon x
  have hn := algHomNormPicZero_congr hF hE' hcomm₂
  rw [algHomNormPicZero_comp hF hE hE' ι₂ eE.toAlgHom, algHomNormPicZero_comp hF hF' hE'
    eF.toAlgHom ι₂', algHomNormPicZero_algEquiv hE hE' eE,
    algHomNormPicZero_algEquiv hF hF' eF] at hn
  have hnorm : degreeZeroClassGroupEquivOfAlgEquiv hF hF' eF
      (algHomNormPicZero hF hE ι₂ (algHomConormPicZero hF hE ι₁ x)) =
      algHomNormPicZero hF' hE' ι₂' (degreeZeroClassGroupEquivOfAlgEquiv hE hE' eE
        (algHomConormPicZero hF hE ι₁ x)) :=
    (degreeZeroClassGroupEquivOfAlgEquiv hF hF' eF).symm.injective <| by
      simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply] using DFunLike.congr_fun hn
          (degreeZeroClassGroupEquivOfAlgEquiv hE hE' eE (algHomConormPicZero hF hE ι₁ x))
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hconx
  rw [spanPicZeroEnd_apply, spanPicZeroEnd_apply, hnorm, hconx]
private theorem coe_trans_restrict_conorm {k K F F' : Type*} [Field k] [IsAlgClosed k] [Field K]
    [IsAlgClosed K] [Algebra k K] [Field F] [Field F'] [Algebra k F] [Algebra K F']
    [IsDomain (F ⊗[k] K)] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (basePlace : Place k F) (hbasePlace : basePlace.degree = 1) (hF' : IsFunctionField K F')
    (e : (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker ≃+
      (Divisor.degreeClass hF').ker) {n : ℕ} (hn : 1 ≤ n)
    [Finite (AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker (n : ℤ))]
    (t : AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ)) :
    (((picZeroTorsionConormEquiv (K := K) hF hex basePlace hbasePlace hn).trans
      (restrictPicZeroEquivToTorsion (isFunctionFieldConstExt (K := K) hF) hF' n e)) t).1 =
      e (conormPicZero (K := K) hF t.1) := rfl
private theorem finite_picZero_geom_complex {F₀ : Type*} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) {L : ℕ} (hL : 5 ≤ L)
    (e_ℂ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L))
    {n : ℕ} (hn : 1 ≤ n) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    let _ := isDomain_geom_complex hF₀ hex₀
    Finite (AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionFieldConstExt (K := ℂ)
      (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀))).ker (n : ℤ)) :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_geom_complex hF₀ hex₀; let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let hFC := isFunctionFieldConstExt (K := ℂ)
    (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)
  let hCF := isFunctionField_complex_tensorProduct hF₀ hex₀
  let _ := finite_torsionBy_picZero_X1 hL hn
  Finite.of_equiv _ (restrictPicZeroEquivToTorsion hFC (isFunctionField_X1 hL) n
    ((degreeZeroClassGroupEquivOfAlgEquiv hFC hCF (constExtComplexEquiv hF₀ hex₀)).trans
      (degreeZeroClassGroupEquivOfAlgEquiv hCF _ e_ℂ))).symm.toEquiv
/-- Canonical additive isomorphism
`Pic⁰(FractionRing (F₀ ⊗[ℚ] ℚ̄))[n] ≃+ Pic⁰(FractionRing (ℂ ⊗[ℚ] F₀))[n]` via constant-field
torsion descent along `ratAlgClosureToComplex : ℚ̄ →ₐ[ℚ] ℂ`. -/
noncomputable def picZeroAlgClosureEquivComplex {F₀ : Type*} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) (basePlace : Place ℚ F₀)
    {L : ℕ} (hL : 5 ≤ L) (e_ℂ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L))
    {n : ℕ} (hn : 1 ≤ n) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)
      ≃+ AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionField_complex_tensorProduct hF₀ hex₀)).ker (n : ℤ) :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_geom_complex hF₀ hex₀; let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let _ := finite_picZero_geom_complex hF₀ hex₀ hL e_ℂ hn
  let hF := isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀
  let hFC := isFunctionFieldConstExt (K := ℂ) hF
  let hCF := isFunctionField_complex_tensorProduct hF₀ hex₀
  (picZeroTorsionConormEquiv (K := ℂ) hF isIntegrallyClosedIn_of_isAlgClosed
    (exists_algClosure_place hF₀ hex₀ basePlace).choose
    (exists_algClosure_place hF₀ hex₀ basePlace).choose_spec hn).trans
    (restrictPicZeroEquivToTorsion hFC hCF n
      (degreeZeroClassGroupEquivOfAlgEquiv hFC hCF (constExtComplexEquiv hF₀ hex₀)))
/-- `picZeroAlgClosureEquivComplex` intertwines every `ℚ`-defined finite span with its `ℂ`-base
change. -/
theorem picZeroAlgClosureEquivComplex_span {F₀ E₀ : Type v} [Field F₀] [Field E₀]
    [Algebra ℚ F₀] [Algebra ℚ E₀] (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (basePlace : Place ℚ F₀)
    {L : ℕ} (hL : 5 ≤ L) (e_ℂ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L))
    {n : ℕ} (hn : 1 ≤ n) (ι₁ ι₂ : F₀ →ₐ[ℚ] E₀)
    [FiniteDimensional ι₁.fieldRange E₀] [FiniteDimensional ι₂.fieldRange E₀]
    (t : let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    picZeroAlgClosureEquivComplex hF₀ hex₀ basePlace hL e_ℂ hn
        (algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ t) =
      complexSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂
        (picZeroAlgClosureEquivComplex hF₀ hex₀ basePlace hL e_ℂ hn t) := by
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hexE₀ (AlgebraicClosure ℚ)
  let _ := isDomain_geom_complex hF₀ hex₀; let _ := isDomain_geom_complex hE₀ hexE₀
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hE₀ hexE₀
  let _ := finite_picZero_geom_complex hF₀ hex₀ hL e_ℂ hn
  let hF := isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀
  let hE := isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hE₀
  let hFC := isFunctionFieldConstExt (K := ℂ) hF; let hEC := isFunctionFieldConstExt (K := ℂ) hE
  let hCF := isFunctionField_complex_tensorProduct hF₀ hex₀
  let hCE := isFunctionField_complex_tensorProduct hE₀ hexE₀
  let ι₁bar := constExtAlgHom (K := AlgebraicClosure ℚ) ι₁
  let ι₂bar := constExtAlgHom (K := AlgebraicClosure ℚ) ι₂
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ) ι₁
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ) ι₂
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := ℂ) ι₁bar
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := ℂ) ι₂bar
  let _ := finiteDimensional_complexBaseChangeAlgHom_fieldRange hF₀ hex₀ hE₀ hexE₀ ι₁
  let _ := finiteDimensional_complexBaseChangeAlgHom_fieldRange hF₀ hex₀ hE₀ hexE₀ ι₂
  have hcoe : ∀ u, (picZeroAlgClosureEquivComplex hF₀ hex₀ basePlace hL e_ℂ hn u).1 =
      degreeZeroClassGroupEquivOfAlgEquiv hFC hCF (constExtComplexEquiv hF₀ hex₀)
        (conormPicZero (K := ℂ) hF u.1) := fun u ↦
    coe_trans_restrict_conorm hF isIntegrallyClosedIn_of_isAlgClosed
      (exists_algClosure_place hF₀ hex₀ basePlace).choose
      (exists_algClosure_place hF₀ hex₀ basePlace).choose_spec hCF
      (degreeZeroClassGroupEquivOfAlgEquiv hFC hCF (constExtComplexEquiv hF₀ hex₀)) hn u
  apply Subtype.ext
  exact (hcoe _).trans (((congrArg (degreeZeroClassGroupEquivOfAlgEquiv hFC hCF
      (constExtComplexEquiv hF₀ hex₀)) (conormPicZero_spanPicZeroEnd hF hE ι₁bar ι₂bar t.1)).trans
    (degreeZeroClassGroupEquivOfAlgEquiv_spanPicZeroEnd hFC hEC hCF hCE
      (constExtAlgHom (K := ℂ) ι₁bar) (constExtAlgHom (K := ℂ) ι₂bar)
      (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₁)
      (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₂)
      (constExtComplexEquiv hF₀ hex₀) (constExtComplexEquiv hE₀ hexE₀)
      (constExtComplexEquiv_comp_constExtAlgHom hF₀ hex₀ hE₀ hexE₀ ι₁)
      (constExtComplexEquiv_comp_constExtAlgHom hF₀ hex₀ hE₀ hexE₀ ι₂)
      (conormPicZero (K := ℂ) hF t.1))).trans (congrArg (spanPicZeroEnd hCF hCE
        (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₁)
        (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₂)) (hcoe t)).symm)
end WithComplexEmbedding

section DualSymbolsComparison
variable {F₀ : Type*} [Field F₀] [Algebra ℚ F₀] (hF₀ : IsFunctionField ℚ F₀)
  (hex₀ : IsIntegrallyClosedIn ℚ F₀)
/-- Finiteness of `Pic⁰(FractionRing (F₀ ⊗[ℚ] ℚ̄))[n]` from a complex meromorphic isomorphism. -/
theorem finite_picZero_algClosure_torsionBy (basePlace : Place ℚ F₀) {L : ℕ} (hL : 5 ≤ L)
    (e_ℂ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L))
    {n : ℕ} (hn : 1 ≤ n) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    Finite (AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)) :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_complex_tensorProduct hF₀ hex₀; let _ := finite_torsionBy_picZero_X1 hL hn
  Finite.of_equiv _ ((picZeroAlgClosureEquivComplex hF₀ hex₀ basePlace hL e_ℂ hn).trans
    (restrictPicZeroEquivToTorsion (isFunctionField_complex_tensorProduct hF₀ hex₀)
      (isFunctionField_X1 hL) n (degreeZeroClassGroupEquivOfAlgEquiv _ _ e_ℂ))).symm.toEquiv
/-- Canonical `ℂ`-model to dual-modular-symbols torsion isomorphism. -/
noncomputable def picZeroComplexEquivDualSymbols {L : ℕ} (hL : 5 ≤ L)
    (e_ℂ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L))
    {n : ℕ} (hn : 1 ≤ n) :
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionField_complex_tensorProduct hF₀ hex₀)).ker (n : ℤ)
      ≃+ (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n) :=
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  (restrictPicZeroEquivToTorsion (isFunctionField_complex_tensorProduct hF₀ hex₀)
    (isFunctionField_X1 hL) n (degreeZeroClassGroupEquivOfAlgEquiv _ _ e_ℂ)).trans
    (analyticKummerPicardEquiv hL hn)
/-- Canonical `ℚ̄`-model to dual-modular-symbols torsion isomorphism. -/
noncomputable def picZeroAlgClosureEquivDualSymbols (basePlace : Place ℚ F₀) {L : ℕ} (hL : 5 ≤ L)
    (e_ℂ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L))
    {n : ℕ} (hn : 1 ≤ n) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)
      ≃+ (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n) :=
  (picZeroAlgClosureEquivComplex hF₀ hex₀ basePlace hL e_ℂ hn).trans
    (picZeroComplexEquivDualSymbols hF₀ hex₀ hL e_ℂ hn)
/-- Openness of `(galoisActionPicZeroTorsion hF₀ hex₀ n).ker` in the Krull topology. -/
theorem isOpen_ker_galoisAction_of_meromorphicIso (basePlace : Place ℚ F₀)
    (hbasePlace : basePlace.degree = 1) {L : ℕ} (hL : 5 ≤ L)
    (e_ℂ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L))
    {n : ℕ} (hn : 1 ≤ n) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    IsOpen (galoisActionPicZeroTorsion hF₀ hex₀ n).ker.carrier :=
  isOpen_ker_galoisActionPicZeroTorsion hF₀ hex₀ basePlace hbasePlace n
    (finite_picZero_algClosure_torsionBy hF₀ hex₀ basePlace hL e_ℂ hn)
end DualSymbolsComparison

section DualSymbolsIntertwining
variable {F₀ E₀ : Type} [Field F₀] [Field E₀] [Algebra ℚ F₀] [Algebra ℚ E₀]
  (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
/-- Intertwining of `ℚ`-defined finite spans under `picZeroAlgClosureEquivDualSymbols`. -/
theorem picZeroAlgClosureEquivDualSymbols_span (hE₀ : IsFunctionField ℚ E₀)
    (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (basePlace : Place ℚ F₀) {L : ℕ} (hL : 5 ≤ L)
    (e_ℂ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L))
    {n : ℕ} (hn : 1 ≤ n) (ι₁ ι₂ : F₀ →ₐ[ℚ] E₀)
    [FiniteDimensional ι₁.fieldRange E₀] [FiniteDimensional ι₂.fieldRange E₀]
    (opDual : (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n) →+
      (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n))
    (hcompat : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      ∀ x, picZeroComplexEquivDualSymbols hF₀ hex₀ hL e_ℂ hn
          (complexSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ x) =
        opDual (picZeroComplexEquivDualSymbols hF₀ hex₀ hL e_ℂ hn x))
    (t : let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    picZeroAlgClosureEquivDualSymbols hF₀ hex₀ basePlace hL e_ℂ hn
        (algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ t) =
      opDual (picZeroAlgClosureEquivDualSymbols hF₀ hex₀ basePlace hL e_ℂ hn t) := by
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  simp only [picZeroAlgClosureEquivDualSymbols, AddEquiv.trans_apply,
    picZeroAlgClosureEquivComplex_span hF₀ hex₀ hE₀ hexE₀ basePlace hL e_ℂ hn ι₁ ι₂ t, hcompat]
/-- Intertwining of `ℚ`-automorphisms under `picZeroAlgClosureEquivDualSymbols`. -/
theorem picZeroAlgClosureEquivDualSymbols_aut (basePlace : Place ℚ F₀) {L : ℕ} (hL : 5 ≤ L)
    (e_ℂ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L))
    {n : ℕ} (hn : 1 ≤ n) (σ : F₀ ≃ₐ[ℚ] F₀)
    (opDual : (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n) →+
      (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n))
    (hcompat : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      ∀ x, picZeroComplexEquivDualSymbols hF₀ hex₀ hL e_ℂ hn
          (complexAutPicZeroTorsionEnd hF₀ hex₀ n σ x) =
        opDual (picZeroComplexEquivDualSymbols hF₀ hex₀ hL e_ℂ hn x))
    (t : let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    picZeroAlgClosureEquivDualSymbols hF₀ hex₀ basePlace hL e_ℂ hn
        (algAutPicZeroTorsionEnd hF₀ hex₀ n σ t) =
      opDual (picZeroAlgClosureEquivDualSymbols hF₀ hex₀ basePlace hL e_ℂ hn t) :=
  let _ := finiteDimensional_algEquiv_fieldRange σ; let _ := finiteDimensional_id_fieldRange ℚ F₀
  picZeroAlgClosureEquivDualSymbols_span hF₀ hex₀ hF₀ hex₀ basePlace hL e_ℂ hn σ.toAlgHom
    (AlgHom.id ℚ F₀) opDual hcompat t
end DualSymbolsIntertwining
end ComplexComparison

/-! ### 5. Target-1 Modular Realization Assembly -/

section ModularRealizationAssembly
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower
private theorem mk_weightTwoTorsionRealization {L s p : ℕ} [NeZero L] (hp : p.Prime)
    {G : Type} [AddCommGroup G] [Finite (AddSubgroup.torsionBy G ((p ^ s : ℕ) : ℤ))]
    (Φ : AddSubgroup.torsionBy G ((p ^ s : ℕ) : ℤ) ≃+
      (LinearMap.ker (ModularCurveModel.cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod (p ^ s)))
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      Multiplicative (AddAut (AddSubgroup.torsionBy G ((p ^ s : ℕ) : ℤ))))
    (heckeT diam : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ L * p →
      (AddSubgroup.torsionBy G ((p ^ s : ℕ) : ℤ) →+ AddSubgroup.torsionBy G ((p ^ s : ℕ) : ℤ)))
    (hopen : IsOpen ρ.ker.carrier)
    (hspec : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓLp : ¬ ℓ ∣ L * p),
      have hcopL : Nat.Coprime ℓ L :=
        hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓLp (dvd_mul_of_dvd_left hd p)
      (∀ t, Φ (heckeT ℓ hℓ hℓLp t) = cuspidalHeckeTDual L ℓ (p ^ s) (Φ t)) ∧
      (∀ t, Φ (diam ℓ hℓ hℓLp t) =
        cuspidalDiamondDual L (p ^ s) (ZMod.unitOfCoprime ℓ hcopL) (Φ t)) ∧
      (∀ g t, Multiplicative.toAdd (ρ g) (heckeT ℓ hℓ hℓLp t) =
        heckeT ℓ hℓ hℓLp (Multiplicative.toAdd (ρ g) t)) ∧
      (∀ g t, Multiplicative.toAdd (ρ g) (diam ℓ hℓ hℓLp t) =
        diam ℓ hℓ hℓLp (Multiplicative.toAdd (ρ g) t)) ∧
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
        ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), IsArithFrobAt ℤ σ Q → ∀ t,
          Multiplicative.toAdd (ρ σ) (Multiplicative.toAdd (ρ σ) t) -
            heckeT ℓ hℓ hℓLp (Multiplicative.toAdd (ρ σ) t) + ℓ • diam ℓ hℓ hℓLp t = 0) :
    HasWeightTwoTorsionRealization L s p := by
  let _ : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  let T : Type := AddSubgroup.torsionBy G ((p ^ s : ℕ) : ℤ)
  let _ : Module (ZMod (p ^ s)) T := zmodModuleTorsionBy (p ^ s)
  let ρ_T : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (T ≃ₗ[ZMod (p ^ s)] T) :=
    { toFun := fun g ↦ addEquivToZModLinearEquiv (p ^ s) (Multiplicative.toAdd (ρ g))
      map_one' := LinearEquiv.ext fun _ ↦ by simp [addEquivToZModLinearEquiv_apply]
      map_mul' := fun _ _ ↦ LinearEquiv.ext fun _ ↦ by simp [addEquivToZModLinearEquiv_apply] }
  have hρ : ∀ g (t : T), ρ_T g t = Multiplicative.toAdd (ρ g) t :=
    fun _ t ↦ addEquivToZModLinearEquiv_apply (p ^ s) _ t
  have hker : ρ_T.ker = ρ.ker := by
    ext g; simp only [MonoidHom.mem_ker]
    exact ⟨fun hg ↦ Multiplicative.toAdd.injective (AddEquiv.ext fun t ↦ by
        simpa [hρ] using LinearEquiv.congr_fun hg t),
      fun hg ↦ LinearEquiv.ext fun t ↦ by simp [hρ, hg]⟩
  refine ⟨T, inferInstance, inferInstance, inferInstance, Φ, ρ_T, heckeT, diam, hker.symm ▸ hopen,
    fun ℓ hℓ hℓLp ↦ ?_⟩
  rcases hspec ℓ hℓ hℓLp with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, fun g t ↦ (hρ g _).trans ((h3 g t).trans (congrArg _ (hρ g t).symm)),
    fun g t ↦ (hρ g _).trans ((h4 g t).trans (congrArg _ (hρ g t).symm)), fun Q _ _ ↦
      ⟨hker.symm ▸ (h5 Q).1, fun σ hσ t ↦
        (congrArg (· + _) (congrArg₂ (· - ·) ((hρ σ _).trans (congrArg _ (hρ σ t)))
          (congrArg _ (hρ σ t)))).trans ((h5 Q).2 σ hσ t)⟩⟩
/-- Algebraic `ℚ`-model of `X₁(L)`, complex meromorphic comparison, `ℚ`-defined diamond/Hecke spans,
and good-reduction Igusa–Kronecker congruence at modulus `p^s`. -/
def HasAlgModelAndIgusa (L s p : ℕ) [NeZero L] (hL : 5 ≤ L) (hp : p.Prime) : Prop :=
  ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra ℚ F₀)
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (basePlace : Place ℚ F₀) (_ : basePlace.degree = 1)
    (e_ℂ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L))
    (diamondAut : (ZMod L)ˣ → (F₀ ≃ₐ[ℚ] F₀)),
    (∀ u : (ZMod L)ˣ, let _ := isDomain_complex_tensorProduct hF₀ hex₀
      ∀ x, picZeroComplexEquivDualSymbols hF₀ hex₀ hL e_ℂ (Nat.one_le_pow s p hp.pos)
          (complexAutPicZeroTorsionEnd hF₀ hex₀ (p ^ s) (diamondAut u) x) =
        cuspidalDiamondDual L (p ^ s) u
          (picZeroComplexEquivDualSymbols hF₀ hex₀ hL e_ℂ (Nat.one_le_pow s p hp.pos) x)) ∧
    ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓLp : ¬ ℓ ∣ L * p),
      have hcopL : Nat.Coprime ℓ L :=
        hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓLp (dvd_mul_of_dvd_left hd p)
      ∃ (E₀ : Type) (_ : Field E₀) (_ : Algebra ℚ E₀)
        (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀)
        (ι₁ ι₂ : F₀ →ₐ[ℚ] E₀) (_ : FiniteDimensional ι₁.fieldRange E₀)
        (_ : FiniteDimensional ι₂.fieldRange E₀),
        (let _ := isDomain_complex_tensorProduct hF₀ hex₀
          ∀ x, picZeroComplexEquivDualSymbols hF₀ hex₀ hL e_ℂ (Nat.one_le_pow s p hp.pos)
              (complexSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ (p ^ s) ι₁ ι₂ x) =
            cuspidalHeckeTDual L ℓ (p ^ s)
              (picZeroComplexEquivDualSymbols hF₀ hex₀ hL e_ℂ (Nat.one_le_pow s p hp.pos) x)) ∧
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤
              (galoisActionPicZeroTorsion hF₀ hex₀ (p ^ s)).ker ∧
          ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), IsArithFrobAt ℤ σ Q → ∀ t,
            Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ (p ^ s) σ)
                (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ (p ^ s) σ) t) -
              algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ (p ^ s) ι₁ ι₂
                (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ (p ^ s) σ) t) +
              ℓ • algAutPicZeroTorsionEnd hF₀ hex₀ (p ^ s)
                (diamondAut (ZMod.unitOfCoprime ℓ hcopL)) t = 0
/-- `HasAlgModelAndIgusa` yields a weight-2 torsion realization for `ModularSymbolFreeness`. -/
theorem hasWeightTwoTorsionRealization_of_algModel {L s p : ℕ} [NeZero L] (hL : 5 ≤ L)
    (hp : p.Prime) (h : HasAlgModelAndIgusa L s p hL hp) :
    HasWeightTwoTorsionRealization L s p := by
  classical
  obtain ⟨F₀, _, _, hF₀, hex₀, basePlace, hbasePlace, e_ℂ, diamondAut, hD_compat, hHecke⟩ := h
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
  have _ := finite_picZero_algClosure_torsionBy hF₀ hex₀ basePlace hL e_ℂ hps
  choose E₀ hFE hAE hE₀ hexE₀ ι₁ ι₂ hfd₁ hfd₂ hspec using hHecke
  refine mk_weightTwoTorsionRealization hp
    (picZeroAlgClosureEquivDualSymbols hF₀ hex₀ basePlace hL e_ℂ hps)
    (galoisActionPicZeroTorsion hF₀ hex₀ (p ^ s))
    (fun ℓ hℓ hℓLp ↦ @algSpanPicZeroTorsionEnd F₀ (E₀ ℓ hℓ hℓLp) _ (hFE ℓ hℓ hℓLp) _
      (hAE ℓ hℓ hℓLp) hF₀ hex₀ (hE₀ ℓ hℓ hℓLp) (hexE₀ ℓ hℓ hℓLp) (p ^ s) (ι₁ ℓ hℓ hℓLp)
      (ι₂ ℓ hℓ hℓLp) (hfd₁ ℓ hℓ hℓLp) (hfd₂ ℓ hℓ hℓLp))
    (fun ℓ hℓ hℓLp ↦ algAutPicZeroTorsionEnd hF₀ hex₀ (p ^ s) (diamondAut (ZMod.unitOfCoprime ℓ
      (hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓLp (dvd_mul_of_dvd_left hd p)))))
    (isOpen_ker_galoisAction_of_meromorphicIso hF₀ hex₀ basePlace hbasePlace hL e_ℂ hps)
    fun ℓ hℓ hℓLp ↦ ?_
  let _ := hFE ℓ hℓ hℓLp; let _ := hAE ℓ hℓ hℓLp; let _ := hfd₁ ℓ hℓ hℓLp; let _ := hfd₂ ℓ hℓ hℓLp
  exact ⟨fun t ↦ picZeroAlgClosureEquivDualSymbols_span hF₀ hex₀ (hE₀ ℓ hℓ hℓLp) (hexE₀ ℓ hℓ hℓLp)
      basePlace hL e_ℂ hps (ι₁ ℓ hℓ hℓLp) (ι₂ ℓ hℓ hℓLp)
      (cuspidalHeckeTDual L ℓ (p ^ s)) (hspec ℓ hℓ hℓLp).1 t,
    fun t ↦ picZeroAlgClosureEquivDualSymbols_aut hF₀ hex₀ basePlace hL e_ℂ hps
      (diamondAut (ZMod.unitOfCoprime ℓ _)) (cuspidalDiamondDual L (p ^ s) _) (hD_compat _) t,
    fun g t ↦ galoisActionPicZeroTorsion_comm_span hF₀ hex₀ (hE₀ ℓ hℓ hℓLp) (hexE₀ ℓ hℓ hℓLp)
      (p ^ s) (ι₁ ℓ hℓ hℓLp) (ι₂ ℓ hℓ hℓLp) g t,
    fun g t ↦ galoisActionPicZeroTorsion_comm_aut hF₀ hex₀ (p ^ s) _ g t,
    fun Q _ _ ↦ (hspec ℓ hℓ hℓLp).2 Q⟩
/-- **Target-1 Modular Realization Assembly from Algebraic `ℚ`-Models and Igusa–Kronecker**:
wires `HasAlgModelAndIgusa` into
`ModularSymbolFreeness.exists_galoisRep_adicCompletion_of_galoisPicZero_data`. -/
theorem exists_galoisRep_adicCompletion_of_algModel_and_igusa
    {N k : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hmodel : ∀ (L s : ℕ) [NeZero L] (hL : 5 ≤ L), 1 ≤ s →
      HasAlgModelAndIgusa L s (residuePrime 𝔭) hL (prime_residuePrime 𝔭)) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦
        (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))) ∧
      Matrix.GeneralLinearGroup.IsTotallyOddRep
        (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
        (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
            Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) :=
  exists_galoisRep_adicCompletion_of_galoisPicZero_data f hk 𝔭 fun L s _ hL hs ↦
    hasWeightTwoTorsionRealization_of_algModel hL (prime_residuePrime 𝔭) (hmodel L s hL hs)
end ModularRealizationAssembly
end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveDescent
