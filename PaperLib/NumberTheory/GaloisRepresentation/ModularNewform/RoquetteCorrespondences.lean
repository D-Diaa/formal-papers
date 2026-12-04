module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteDivCorr

import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import TauCeti.FieldTheory.FunctionField.AffineModel.Extension

/-!
# Fiber-Ring Symmetry, Transpose Anti-Multiplicativity, and `StarRing (DivCorr hF)`

Building on `RoquetteDivCorr`, this module proves divisor-level and class-level transpose
anti-multiplicativity `(ξ ∘ η)ᵀ = ηᵀ ∘ ξᵀ` via fiber-ring symmetry of
`PrimeCorrField v ⊗[F₁] PrimeCorrField u`, establishing the canonical `StarRing (DivCorr hF)`
instance together with the automorphism and endomorphism transpose identities.

## References
* M. Deuring, *Arithmetische Theorie der Korrespondenzen algebraischer Funktionenkörper I*,
  J. Reine Angew. Math. **177** (1937), 161–191.
* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Actualités Sci. Ind.
  **1041**, Hermann, Paris (1948).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

universe u

section StarRingStructure

variable {Ω M F₁ F₂ : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F₁] [Field F₂]
  [Algebra Ω M] [Algebra Ω F₁] [Algebra Ω F₂]

private theorem length_self_eq_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  exact (LinearEquiv.length_eq ({ e with map_smul' := fun r x ↦ map_mul e r x } : A ≃ₗ[A] B)).trans
    (Module.length_eq_of_surjective e.surjective)

private noncomputable def locAtPrimeEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (q : Ideal A) [q.IsPrime] (q' : Ideal B) [q'.IsPrime] (hq : q = q'.comap e.toRingHom) :
    Localization.AtPrime q ≃+* Localization.AtPrime q' :=
  IsLocalization.ringEquivOfRingEquiv (S := Localization.AtPrime q) (Q := Localization.AtPrime q') e
    (show Submonoid.map e.toMonoidHom q.primeCompl = q'.primeCompl by
      ext b
      refine ⟨?_, fun hb ↦ ⟨e.symm b, (Ideal.mem_primeCompl_iff (P := q)).mpr fun h ↦
        (Ideal.mem_primeCompl_iff (P := q')).mp hb ?_, e.apply_symm_apply b⟩⟩
      · rintro ⟨a, ha, rfl⟩; exact (Ideal.mem_primeCompl_iff (P := q')).mpr fun h ↦
          (Ideal.mem_primeCompl_iff (P := q)).mp ha (hq ▸ Ideal.mem_comap.mpr h)
      · have h1 : e (e.symm b) ∈ q' := Ideal.mem_comap.mp (hq ▸ h)
        rwa [e.apply_symm_apply] at h1)

private theorem swapNonConstPlace_center_map (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F₁)
    [IsDomain (M ⊗[Ω] F₁)] [IsDomain (F₁ ⊗[Ω] M)] (v : NonConstPlace Ω M F₁) :
    let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF
    let _ : IsDedekindDomain (F₁ ⊗[Ω] M) := isDedekindDomain_tensorProduct hM
    let v' := swapNonConstPlace hM hF v
    (v.1.center v.2).asIdeal.map (Algebra.TensorProduct.comm Ω M F₁).toRingEquiv.toRingHom =
      (v'.1.center v'.2).asIdeal := by
  let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF
  let _ : IsDedekindDomain (F₁ ⊗[Ω] M) := isDedekindDomain_tensorProduct hM
  let v' := swapNonConstPlace hM hF v
  have h1 : (nonConstPlaceEquivPrime hM v').asIdeal = (nonConstPlaceEquivPrime hF v).asIdeal.map
      (Algebra.TensorProduct.comm Ω M F₁).toRingEquiv.toRingHom :=
    nonConstPlaceEquivPrime_swapNonConstPlace hM hF v
  change (v.1.center v.2).asIdeal.map _ = (v'.1.center v'.2).asIdeal
  rw [← Place.heightOneSpectrumEquiv_apply M (DoubleField Ω M F₁) v,
    ← Place.heightOneSpectrumEquiv_apply F₁ (DoubleField Ω F₁ M) v']
  exact h1.symm

/-- Canonical `Ω`-algebra isomorphism `PrimeCorrField v ≃ₐ[Ω] PrimeCorrField (swap v)`. -/
noncomputable def swapPrimeCorrField (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F₁)
    [IsDomain (M ⊗[Ω] F₁)] [IsDomain (F₁ ⊗[Ω] M)] (v : NonConstPlace Ω M F₁) :
    PrimeCorrField v ≃ₐ[Ω] PrimeCorrField (swapNonConstPlace hM hF v) := by
  let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF
  let _ : IsDedekindDomain (F₁ ⊗[Ω] M) := isDedekindDomain_tensorProduct hM
  let v' := swapNonConstPlace hM hF v
  let eC := (Algebra.TensorProduct.comm Ω M F₁).toRingEquiv
  let eQ := Ideal.quotientEquiv _ _ eC (swapNonConstPlace_center_map hM hF v).symm
  refine AlgEquiv.ofRingEquiv (f := (v.1.quotientRingEquivResidueField v.2).symm.trans
    (eQ.trans (v'.1.quotientRingEquivResidueField v'.2))) fun c ↦ ?_
  have hc1 : algebraMap Ω (PrimeCorrField v) c =
      v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ (algebraMap Ω M c ⊗ₜ[Ω] 1)) := by
    rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply,
      ← Place.residueHom_apply]
    exact ((v.1.residueHom v.2).commutes (algebraMap Ω M c)).symm
  have hc2 : algebraMap Ω (PrimeCorrField v') c =
      v'.1.quotientRingEquivResidueField v'.2 (Ideal.Quotient.mk _ (1 ⊗ₜ[Ω] algebraMap Ω M c)) := by
    rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply,
      ← Place.residueHom_apply, ← PrimeCorrField.rightHom_apply,
      (PrimeCorrField.rightHom v').commutes]
  rw [hc1, hc2]
  change v'.1.quotientRingEquivResidueField v'.2 (eQ ((v.1.quotientRingEquivResidueField v.2).symm
    (v.1.quotientRingEquivResidueField v.2 _))) = _
  rw [RingEquiv.symm_apply_apply]; rfl

theorem swapPrimeCorrField_apply_mk (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F₁)
    [IsDomain (M ⊗[Ω] F₁)] [IsDomain (F₁ ⊗[Ω] M)] (v : NonConstPlace Ω M F₁) (u : M ⊗[Ω] F₁) :
    let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF
    let _ : IsDedekindDomain (F₁ ⊗[Ω] M) := isDedekindDomain_tensorProduct hM
    let v' := swapNonConstPlace hM hF v
    swapPrimeCorrField hM hF v (v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ u)) =
      v'.1.quotientRingEquivResidueField v'.2
        (Ideal.Quotient.mk _ (Algebra.TensorProduct.comm Ω M F₁ u)) := by
  let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF
  let _ : IsDedekindDomain (F₁ ⊗[Ω] M) := isDedekindDomain_tensorProduct hM
  let v' := swapNonConstPlace hM hF v
  let eQ := Ideal.quotientEquiv _ _ (Algebra.TensorProduct.comm Ω M F₁).toRingEquiv
    (swapNonConstPlace_center_map hM hF v).symm
  change v'.1.quotientRingEquivResidueField v'.2 (eQ ((v.1.quotientRingEquivResidueField v.2).symm
    (v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ u)))) = _
  rw [RingEquiv.symm_apply_apply]; rfl

theorem swapPrimeCorrField_leftHom (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F₁)
    [IsDomain (M ⊗[Ω] F₁)] [IsDomain (F₁ ⊗[Ω] M)] (v : NonConstPlace Ω M F₁) (m : M) :
    swapPrimeCorrField hM hF v (PrimeCorrField.leftHom v m) =
      PrimeCorrField.rightHom (swapNonConstPlace hM hF v) m := by
  let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF
  let _ : IsDedekindDomain (F₁ ⊗[Ω] M) := isDedekindDomain_tensorProduct hM
  have hm : PrimeCorrField.leftHom v m =
      v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ (m ⊗ₜ[Ω] 1)) := by
    rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply,
      ← Place.residueHom_apply]; exact ((v.1.residueHom v.2).commutes m).symm
  rw [hm, swapPrimeCorrField_apply_mk, Algebra.TensorProduct.comm_tmul,
    Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply, ← Place.residueHom_apply,
    PrimeCorrField.rightHom_apply]

theorem swapPrimeCorrField_rightHom (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F₁)
    [IsDomain (M ⊗[Ω] F₁)] [IsDomain (F₁ ⊗[Ω] M)] (v : NonConstPlace Ω M F₁) (x : F₁) :
    swapPrimeCorrField hM hF v (PrimeCorrField.rightHom v x) =
      PrimeCorrField.leftHom (swapNonConstPlace hM hF v) x := by
  let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF
  let _ : IsDedekindDomain (F₁ ⊗[Ω] M) := isDedekindDomain_tensorProduct hM
  have hx : PrimeCorrField.rightHom v x =
      v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ (1 ⊗ₜ[Ω] x)) := by
    rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply,
      ← Place.residueHom_apply, PrimeCorrField.rightHom_apply]
  rw [hx, swapPrimeCorrField_apply_mk, Algebra.TensorProduct.comm_tmul,
    Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply, ← Place.residueHom_apply]
  exact ((swapNonConstPlace hM hF v).1.residueHom (swapNonConstPlace hM hF v).2).commutes x

omit [IsAlgClosed Ω] in
private theorem moduleFinite_tensorProduct_right {E : Type u} [Field E] [Algebra Ω E]
    (hF₁ : IsFunctionField Ω F₁) (hE : IsFunctionField Ω E) (α : F₁ →ₐ[Ω] E) :
    let _ := (Algebra.TensorProduct.map (AlgHom.id Ω M) α).toRingHom.toAlgebra
    Module.Finite (M ⊗[Ω] F₁) (M ⊗[Ω] E) := by
  let _ := α.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F₁ E := IsScalarTower.of_algebraMap_eq fun c ↦ (α.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF₁ hE α
  let b := Module.finBasis F₁ E
  let _ := (Algebra.TensorProduct.map (AlgHom.id Ω M) α).toRingHom.toAlgebra
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨Set.range (fun i ↦ (1 : M) ⊗ₜ[Ω] b i),
    Set.finite_range _, eq_top_iff.mpr fun z _ ↦ ?_⟩)
  induction z using TensorProduct.inductionOn with
  | tmul m e =>
    have hre : m ⊗ₜ[Ω] e = ∑ i, (m ⊗ₜ[Ω] b.repr e i) • ((1 : M) ⊗ₜ[Ω] b i) := by
      conv_lhs => rw [← b.sum_repr e]
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change m ⊗ₜ[Ω] (α (b.repr e i) * b i) = (m ⊗ₜ[Ω] α (b.repr e i)) * (1 ⊗ₜ[Ω] b i)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [hre]; exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  | add _ _ hx hy => exact add_mem (hx trivial) (hy trivial)

omit [IsAlgClosed Ω] in
private theorem isScalarTower_tensor_double {E : Type u} [Field E] [Algebra Ω E]
    [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] E)] (α : F₁ →ₐ[Ω] E) :
    let _ := (Algebra.TensorProduct.map (AlgHom.id Ω M) α).toRingHom.toAlgebra
    let _ := (doubleMapRight (M := M) α).toRingHom.toAlgebra
    IsScalarTower (M ⊗[Ω] F₁) (DoubleField Ω M F₁) (DoubleField Ω M E) := by
  let _ := (Algebra.TensorProduct.map (AlgHom.id Ω M) α).toRingHom.toAlgebra
  let _ := (doubleMapRight (M := M) α).toRingHom.toAlgebra
  refine ⟨fun r x y ↦ ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]; congr 1; symm
  change algebraMap (M ⊗[Ω] E) (DoubleField Ω M E)
      (Algebra.TensorProduct.map (AlgHom.id Ω M) α r) =
    doubleMapRight (M := M) α (algebraMap (M ⊗[Ω] F₁) (DoubleField Ω M F₁) r)
  induction r using TensorProduct.inductionOn with
  | tmul m a => exact (doubleMapRight_algebraMap_tmul (M := M) α m a).symm
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Constant part of `compDivPrime u (ofPoint v.1)` vanishes. -/
theorem coeff_compDivPrime_constPlace (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] F₂)] (u : NonConstPlace Ω F₁ F₂) (v : NonConstPlace Ω M F₁)
    (Q : Place Ω F₂) :
    (compDivPrime hM hF₁ hF₂ u (WeilDivisor.ofPoint v.1)).coeff (constPlace M hF₂ Q) = 0 := by
  classical
  let E := PrimeCorrField u; have hE := PrimeCorrField.isFunctionField u hF₁ hF₂
  have _ : IsDomain (M ⊗[Ω] E) := isDomain_tensorProduct_of_isAlgClosed (K := M) hE
  let hEF₁ := isFunctionField_doubleField (K := M) hF₁
  let hEF₂ := isFunctionField_doubleField (K := M) hF₂
  let hEE := isFunctionField_doubleField (K := M) hE
  let α := doubleMapRight (M := M) (PrimeCorrField.leftHom u)
  let β := doubleMapRight (M := M) (PrimeCorrField.rightHom u)
  let _ := β.toRingHom.toAlgebra
  have _ : IsScalarTower M (DoubleField Ω M F₂) (DoubleField Ω M E) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (β.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hEF₂ hEE β
  change (Divisor.norm (DoubleField Ω M F₂)
    (algConormDiv hEF₁ hEE α (WeilDivisor.ofPoint v.1))).coeff (constPlace M hF₂ Q) = 0
  rw [Divisor.coeff_norm]; refine Finset.sum_eq_zero fun w hw ↦ ?_; rw [Finset.mem_filter] at hw
  have hw_int : ∀ s : M ⊗[Ω] E, algebraMap (M ⊗[Ω] E) (DoubleField Ω M E) s ∈ w.integers := by
    let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF₁
    let _ := (Algebra.TensorProduct.map (AlgHom.id Ω M)
      (PrimeCorrField.leftHom u)).toRingHom.toAlgebra
    let _ := α.toRingHom.toAlgebra
    have _ : IsScalarTower M (DoubleField Ω M F₁) (DoubleField Ω M E) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (α.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hEF₁ hEE α
    have _ := isScalarTower_tensor_double (M := M) (PrimeCorrField.leftHom u)
    have _ := moduleFinite_tensorProduct_right (M := M) hF₁ hE (PrimeCorrField.leftHom u)
    have hres : w.restrict M (DoubleField Ω M F₁) = v.1 := by
      have hsupp := WeilDivisor.mem_support_iff.mp hw.1
      change (Divisor.conorm M (DoubleField Ω M E) (WeilDivisor.ofPoint v.1)).coeff w ≠ 0 at hsupp
      rw [Divisor.coeff_conorm] at hsupp
      by_contra hne; rw [WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero] at hsupp; exact hsupp rfl
    exact Place.algebraMap_mem_integers_of_restrict_eq_ofPrime (R := M ⊗[Ω] F₁) (S := M ⊗[Ω] E) M
      (DoubleField Ω M F₁) (v.1.center v.2)
      (hres.trans (Place.ofPrime_center M (DoubleField Ω M F₁) v.1 v.2).symm)
  have hQ_not : constPlace M hF₂ Q ∉ Set.range (constPlace M hF₂) := by
    rw [← mem_nonConstPlace_iff hF₂, ← hw.2]; intro r; rw [Place.mem_integers_restrict_iff]
    change β (algebraMap (M ⊗[Ω] F₂) _ r) ∈ w.integers
    induction r using TensorProduct.inductionOn with
    | tmul m y => rw [doubleMapRight_algebraMap_tmul]; exact hw_int (m ⊗ₜ[Ω] _)
    | add _ _ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
  exact (hQ_not ⟨Q, rfl⟩).elim

omit [IsAlgClosed Ω] in
private noncomputable def tensorOuterHom [IsDomain (M ⊗[Ω] F₁)] [IsDomain (F₁ ⊗[Ω] F₂)]
    (v : NonConstPlace Ω M F₁) (u : NonConstPlace Ω F₁ F₂) :
    let _ := (PrimeCorrField.rightHom v).toRingHom.toAlgebra
    let _ := (PrimeCorrField.leftHom u).toRingHom.toAlgebra
    (M ⊗[Ω] F₂) →+* (PrimeCorrField v ⊗[F₁] PrimeCorrField u) :=
  let _ := (PrimeCorrField.rightHom v).toRingHom.toAlgebra
  let _ := (PrimeCorrField.leftHom u).toRingHom.toAlgebra
  have _ : IsScalarTower Ω F₁ (PrimeCorrField v) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.rightHom v).commutes c).symm
  (Algebra.TensorProduct.lift
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom.comp
        (PrimeCorrField.leftHom v).toRingHom
      commutes' := fun c ↦ congrArg (· ⊗ₜ[F₁] (1 : PrimeCorrField u))
        ((PrimeCorrField.leftHom v).commutes c) }
    { toRingHom := (Algebra.TensorProduct.includeRight : PrimeCorrField u →ₐ[F₁] _).toRingHom.comp
        (PrimeCorrField.rightHom u).toRingHom
      commutes' := fun c ↦ by
        change (1 : PrimeCorrField v) ⊗ₜ[F₁] PrimeCorrField.rightHom u (algebraMap Ω F₂ c) =
          algebraMap Ω (PrimeCorrField v) c ⊗ₜ[F₁] (1 : PrimeCorrField u)
        rw [(PrimeCorrField.rightHom u).commutes, ← (PrimeCorrField.leftHom u).commutes,
          show PrimeCorrField.leftHom u (algebraMap Ω F₁ c) =
            algebraMap Ω F₁ c • (1 : PrimeCorrField u) by rw [Algebra.smul_def, mul_one]; rfl,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
        exact congrArg (· ⊗ₜ[F₁] (1 : PrimeCorrField u)) ((PrimeCorrField.rightHom v).commutes c) }
    (fun _ _ ↦ Commute.all _ _)).toRingHom

omit [IsAlgClosed Ω] in
private theorem tensorOuterHom_tmul [IsDomain (M ⊗[Ω] F₁)] [IsDomain (F₁ ⊗[Ω] F₂)]
    (v : NonConstPlace Ω M F₁) (u : NonConstPlace Ω F₁ F₂) (m : M) (y : F₂) :
    let _ := (PrimeCorrField.rightHom v).toRingHom.toAlgebra
    let _ := (PrimeCorrField.leftHom u).toRingHom.toAlgebra
    tensorOuterHom v u (m ⊗ₜ[Ω] y) =
      PrimeCorrField.leftHom v m ⊗ₜ[F₁] PrimeCorrField.rightHom u y := by
  let _ := (PrimeCorrField.rightHom v).toRingHom.toAlgebra
  let _ := (PrimeCorrField.leftHom u).toRingHom.toAlgebra
  have _ : IsScalarTower Ω F₁ (PrimeCorrField v) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.rightHom v).commutes c).symm
  change (PrimeCorrField.leftHom v m ⊗ₜ[F₁] (1 : PrimeCorrField u)) *
    ((1 : PrimeCorrField v) ⊗ₜ[F₁] PrimeCorrField.rightHom u y) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private noncomputable def resFieldEquivCorr (hF₁ : IsFunctionField Ω F₁) [IsDomain (M ⊗[Ω] F₁)]
    (v : NonConstPlace Ω M F₁) :
    let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF₁
    (v.1.center v.2).asIdeal.ResidueField ≃+* PrimeCorrField v :=
  let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF₁
  let 𝔭 := (v.1.center v.2).asIdeal; let _ : 𝔭.IsMaximal := (v.1.center v.2).isMaximal
  (RingEquiv.ofBijective (algebraMap ((M ⊗[Ω] F₁) ⧸ 𝔭) 𝔭.ResidueField)
    𝔭.bijective_algebraMap_quotient_residueField).symm.trans (v.1.quotientRingEquivResidueField v.2)

private theorem resFieldEquivCorr_tmul (hF₁ : IsFunctionField Ω F₁) [IsDomain (M ⊗[Ω] F₁)]
    (v : NonConstPlace Ω M F₁) (m : M) (x : F₁) :
    let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF₁
    resFieldEquivCorr hF₁ v (algebraMap (M ⊗[Ω] F₁) (v.1.center v.2).asIdeal.ResidueField
      (m ⊗ₜ[Ω] x)) = PrimeCorrField.leftHom v m * PrimeCorrField.rightHom v x := by
  let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF₁
  let 𝔭 := (v.1.center v.2).asIdeal; let _ : 𝔭.IsMaximal := (v.1.center v.2).isMaximal
  have he : ∀ r : M ⊗[Ω] F₁,
      resFieldEquivCorr hF₁ v (algebraMap (M ⊗[Ω] F₁) 𝔭.ResidueField r) =
        v.1.residueRingHom v.2 r := fun r ↦ by
    let eBi := RingEquiv.ofBijective (algebraMap ((M ⊗[Ω] F₁) ⧸ 𝔭) 𝔭.ResidueField)
      𝔭.bijective_algebraMap_quotient_residueField
    change v.1.quotientRingEquivResidueField v.2 (eBi.symm (eBi (Ideal.Quotient.mk 𝔭 r))) = _
    rw [RingEquiv.symm_apply_apply, Place.quotientRingEquivResidueField_mk]
  rw [he, show (m ⊗ₜ[Ω] x : M ⊗[Ω] F₁) = (m ⊗ₜ[Ω] (1 : F₁)) * ((1 : M) ⊗ₜ[Ω] x) by simp, map_mul]
  congr 1
  · rw [Place.residueRingHom_apply, ← Place.residueHom_apply]; exact (v.1.residueHom v.2).commutes m
  · rw [Place.residueRingHom_apply, ← Place.residueHom_apply, PrimeCorrField.rightHom_apply]

omit [IsAlgClosed Ω] in
/-- Abstract fiber-ring isomorphism `𝔭.Fiber (M ⊗[Ω] Eu) ≃+* Ev ⊗[F₁] Eu`. -/
private theorem exists_fiberEquivTensor_abstract {Ev Eu : Type u} [Field Ev] [Field Eu]
    [Algebra Ω Ev] [Algebra Ω Eu] [Algebra F₁ Ev] [Algebra F₁ Eu] [IsScalarTower Ω F₁ Ev]
    [IsScalarTower Ω F₁ Eu] [Algebra (M ⊗[Ω] F₁) (M ⊗[Ω] Eu)]
    (𝔭 : Ideal (M ⊗[Ω] F₁)) [𝔭.IsMaximal]
    (eRes : 𝔭.ResidueField ≃+* Ev)
    (jL : M →ₐ[Ω] Ev) (jR : F₁ →ₐ[Ω] Ev) (ιL : F₁ →ₐ[Ω] Eu) (ιR : F₂ →ₐ[Ω] Eu)
    (hjR : ∀ x : F₁, algebraMap F₁ Ev x = jR x)
    (hιL : ∀ x : F₁, algebraMap F₁ Eu x = ιL x)
    (hS : ∀ (m : M) (x : F₁),
      algebraMap (M ⊗[Ω] F₁) (M ⊗[Ω] Eu) (m ⊗ₜ[Ω] x) = m ⊗ₜ[Ω] ιL x)
    (hRes : ∀ (m : M) (x : F₁),
      eRes (algebraMap (M ⊗[Ω] F₁) 𝔭.ResidueField (m ⊗ₜ[Ω] x)) = jL m * jR x)
    (outer : (M ⊗[Ω] F₂) →+* (Ev ⊗[F₁] Eu))
    (hOuter : ∀ (m : M) (y : F₂), outer (m ⊗ₜ[Ω] y) = jL m ⊗ₜ[F₁] ιR y) :
    ∃ eF : 𝔭.Fiber (M ⊗[Ω] Eu) ≃+* (Ev ⊗[F₁] Eu),
      ∀ r : M ⊗[Ω] F₂, eF (Algebra.TensorProduct.includeRight
        (Algebra.TensorProduct.map (AlgHom.id Ω M) ιR r)) = outer r := by
  let R := M ⊗[Ω] F₁
  let S := M ⊗[Ω] Eu
  let toL : 𝔭.ResidueField →+* (Ev ⊗[F₁] Eu) :=
    Algebra.TensorProduct.includeLeftRingHom.comp eRes.toRingHom
  let toR : S →ₐ[Ω] (Ev ⊗[F₁] Eu) := Algebra.TensorProduct.lift
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom.comp jL.toRingHom
      commutes' := fun c ↦ congrArg (· ⊗ₜ[F₁] (1 : Eu)) (jL.commutes c) }
    { toRingHom := (Algebra.TensorProduct.includeRight : Eu →ₐ[F₁] _).toRingHom
      commutes' := fun c ↦ by
        change (1 : Ev) ⊗ₜ[F₁] algebraMap Ω Eu c = algebraMap Ω Ev c ⊗ₜ[F₁] (1 : Eu)
        rw [IsScalarTower.algebraMap_apply Ω F₁ Eu, IsScalarTower.algebraMap_apply Ω F₁ Ev,
          show algebraMap F₁ Eu (algebraMap Ω F₁ c) = algebraMap Ω F₁ c • (1 : Eu) by
            rw [Algebra.smul_def, mul_one],
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one] }
    (fun _ _ ↦ Commute.all _ _)
  have htoR : ∀ (m : M) (e : Eu), toR (m ⊗ₜ[Ω] e) = jL m ⊗ₜ[F₁] e := fun m e ↦ by
    rw [Algebra.TensorProduct.lift_tmul]
    change (jL m ⊗ₜ[F₁] (1 : Eu)) * ((1 : Ev) ⊗ₜ[F₁] e) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hto_eq : toL.comp (algebraMap R 𝔭.ResidueField) = toR.toRingHom.comp (algebraMap R S) := by
    refine RingHom.ext fun r ↦ ?_
    induction r using TensorProduct.inductionOn with
    | tmul m x =>
      change (eRes (algebraMap R 𝔭.ResidueField (m ⊗ₜ[Ω] x))) ⊗ₜ[F₁] (1 : Eu) =
        toR (algebraMap R S (m ⊗ₜ[Ω] x))
      rw [hRes, hS, htoR, ← hιL, ← hjR,
        show algebraMap F₁ Eu x = x • (1 : Eu) by rw [Algebra.smul_def, mul_one],
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
    | add _ _ h₁ h₂ => simp only [RingHom.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  let _ : Algebra R (Ev ⊗[F₁] Eu) := (toL.comp (algebraMap R 𝔭.ResidueField)).toAlgebra
  let f : 𝔭.Fiber S →+* (Ev ⊗[F₁] Eu) := (Algebra.TensorProduct.lift
    ({ toRingHom := toL, commutes' := fun _ ↦ rfl } : 𝔭.ResidueField →ₐ[R] _)
    ({ toRingHom := toR.toRingHom, commutes' := fun r ↦ (RingHom.congr_fun hto_eq r).symm } :
      S →ₐ[R] _) (fun _ _ ↦ Commute.all _ _)).toRingHom
  have hf_tmul : ∀ (a : 𝔭.ResidueField) (m : M) (e : Eu),
      f (a ⊗ₜ[R] (m ⊗ₜ[Ω] e)) = (eRes a * jL m) ⊗ₜ[F₁] e := fun a m e ↦ by
    change (eRes a ⊗ₜ[F₁] (1 : Eu)) * toR (m ⊗ₜ[Ω] e) = _
    rw [htoR, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  let invL : Ev →+* 𝔭.Fiber S :=
    Algebra.TensorProduct.includeLeftRingHom.comp eRes.symm.toRingHom
  let invR : Eu →+* 𝔭.Fiber S :=
    (Algebra.TensorProduct.includeRight : S →ₐ[R] 𝔭.Fiber S).toRingHom.comp
      (Algebra.TensorProduct.includeRight : Eu →ₐ[Ω] S).toRingHom
  have hinv_eq : invL.comp (algebraMap F₁ Ev) = invR.comp (algebraMap F₁ Eu) := by
    refine RingHom.ext fun x ↦ ?_
    change eRes.symm (algebraMap F₁ Ev x) ⊗ₜ[R] (1 : S) =
      (1 : 𝔭.ResidueField) ⊗ₜ[R] ((1 : M) ⊗ₜ[Ω] algebraMap F₁ Eu x)
    have hx : eRes.symm (algebraMap F₁ Ev x) = algebraMap R 𝔭.ResidueField ((1 : M) ⊗ₜ[Ω] x) := by
      apply eRes.injective
      rw [RingEquiv.apply_symm_apply, hRes, map_one, one_mul, hjR]
    rw [hx, show algebraMap R 𝔭.ResidueField ((1 : M) ⊗ₜ[Ω] x) =
      ((1 : M) ⊗ₜ[Ω] x) • (1 : 𝔭.ResidueField) by rw [Algebra.smul_def, mul_one],
      TensorProduct.smul_tmul, Algebra.smul_def, hS, hιL, mul_one]
  let _ : Algebra F₁ (𝔭.Fiber S) := (invL.comp (algebraMap F₁ Ev)).toAlgebra
  let g : (Ev ⊗[F₁] Eu) →+* 𝔭.Fiber S := (Algebra.TensorProduct.lift
    ({ toRingHom := invL, commutes' := fun _ ↦ rfl } : Ev →ₐ[F₁] _)
    ({ toRingHom := invR, commutes' := fun x ↦ (RingHom.congr_fun hinv_eq x).symm } : Eu →ₐ[F₁] _)
    (fun _ _ ↦ Commute.all _ _)).toRingHom
  have hg_tmul : ∀ (a : Ev) (e : Eu),
      g (a ⊗ₜ[F₁] e) = eRes.symm a ⊗ₜ[R] ((1 : M) ⊗ₜ[Ω] e) := fun a e ↦ by
    change (eRes.symm a ⊗ₜ[R] (1 : S)) * ((1 : 𝔭.ResidueField) ⊗ₜ[R] ((1 : M) ⊗ₜ[Ω] e)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h1s : ∀ s' : S, g (f ((1 : 𝔭.ResidueField) ⊗ₜ[R] s')) = (1 : 𝔭.ResidueField) ⊗ₜ[R] s' := by
    intro s'; induction s' using TensorProduct.inductionOn with
    | tmul m e =>
      rw [hf_tmul, map_one, one_mul, hg_tmul]
      have hm : eRes.symm (jL m) = algebraMap R 𝔭.ResidueField (m ⊗ₜ[Ω] (1 : F₁)) := by
        apply eRes.injective
        rw [RingEquiv.apply_symm_apply, hRes, map_one, mul_one]
      rw [hm, show algebraMap R 𝔭.ResidueField (m ⊗ₜ[Ω] (1 : F₁)) =
          (m ⊗ₜ[Ω] (1 : F₁)) • (1 : 𝔭.ResidueField) by rw [Algebra.smul_def, mul_one],
        TensorProduct.smul_tmul, Algebra.smul_def, hS, map_one,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add _ _ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
  let eF : 𝔭.Fiber S ≃+* (Ev ⊗[F₁] Eu) :=
    { toFun := f, invFun := g, map_mul' := map_mul f, map_add' := map_add f,
      left_inv := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a s =>
          obtain ⟨r, rfl⟩ := 𝔭.algebraMap_residueField_surjective a
          rw [show algebraMap R 𝔭.ResidueField r ⊗ₜ[R] s =
              (1 : 𝔭.ResidueField) ⊗ₜ[R] (algebraMap R S r * s) by
            rw [show algebraMap R 𝔭.ResidueField r = r • (1 : 𝔭.ResidueField) by
                rw [Algebra.smul_def, mul_one], TensorProduct.smul_tmul, Algebra.smul_def]]
          exact h1s _
        | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      right_inv := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a e =>
          rw [hg_tmul, hf_tmul, RingEquiv.apply_symm_apply, map_one, mul_one]
        | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂] }
  refine ⟨eF, fun r ↦ ?_⟩
  induction r using TensorProduct.inductionOn with
  | tmul m y =>
    change f ((1 : 𝔭.ResidueField) ⊗ₜ[R] (m ⊗ₜ[Ω] ιR y)) = outer (m ⊗ₜ[Ω] y)
    rw [hf_tmul, map_one, one_mul, hOuter]
  | add _ _ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]

/-- Existence of the fiber-ring isomorphism `𝔭_v.Fiber (M ⊗[Ω] E_u) ≃+* E_v ⊗[F₁] E_u`. -/
private theorem exists_fiberEquivTensor (hF₁ : IsFunctionField Ω F₁)
    [IsDomain (M ⊗[Ω] F₁)] [IsDomain (F₁ ⊗[Ω] F₂)]
    (v : NonConstPlace Ω M F₁) (u : NonConstPlace Ω F₁ F₂) :
    let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF₁
    let _ := (Algebra.TensorProduct.map (AlgHom.id Ω M)
      (PrimeCorrField.leftHom u)).toRingHom.toAlgebra
    let _ := (PrimeCorrField.rightHom v).toRingHom.toAlgebra
    let _ := (PrimeCorrField.leftHom u).toRingHom.toAlgebra
    ∃ eF : (v.1.center v.2).asIdeal.Fiber (M ⊗[Ω] PrimeCorrField u) ≃+*
        (PrimeCorrField v ⊗[F₁] PrimeCorrField u),
      ∀ r : M ⊗[Ω] F₂, eF (Algebra.TensorProduct.includeRight
        (Algebra.TensorProduct.map (AlgHom.id Ω M) (PrimeCorrField.rightHom u) r)) =
        tensorOuterHom v u r := by
  intro _ _ _ _
  have _ : (v.1.center v.2).asIdeal.IsMaximal := (v.1.center v.2).isMaximal
  have _ : IsScalarTower Ω F₁ (PrimeCorrField v) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.rightHom v).commutes c).symm
  have _ : IsScalarTower Ω F₁ (PrimeCorrField u) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.leftHom u).commutes c).symm
  exact exists_fiberEquivTensor_abstract (v.1.center v.2).asIdeal (resFieldEquivCorr hF₁ v)
    (PrimeCorrField.leftHom v) (PrimeCorrField.rightHom v)
    (PrimeCorrField.leftHom u) (PrimeCorrField.rightHom u)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (resFieldEquivCorr_tmul hF₁ v)
    (tensorOuterHom v u) (tensorOuterHom_tmul v u)

/-- Abstract Dedekind-fiber prime bijection & length equality, keeping `eF` opaque to `whnf`. -/
private theorem fiberBijection_abstract {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    [IsDedekindDomain R] [Algebra R S]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum R) (eF : 𝔭.asIdeal.Fiber S ≃+* A) :
    let incR : S →+* 𝔭.asIdeal.Fiber S := Algebra.TensorProduct.includeRight.toRingHom
    ∃ e : 𝔭.asIdeal.primesOver S ≃ PrimeSpectrum A,
      ∀ P : 𝔭.asIdeal.primesOver S,
        (e P).asIdeal.comap (eF.toRingHom.comp incR) = P.1 ∧
        P.1.ramificationIdx R =
          (Module.length (Localization.AtPrime (e P).asIdeal)
            (Localization.AtPrime (e P).asIdeal)).toNat := by
  let _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let incR : S →+* 𝔭.asIdeal.Fiber S := Algebra.TensorProduct.includeRight.toRingHom
  let e₂ : 𝔭.asIdeal.primesOver S ≃
      PrimeSpectrum.comap (algebraMap R S) ⁻¹' {⟨𝔭.asIdeal, 𝔭.isPrime⟩} :=
    { toFun := fun P ↦ ⟨⟨P.1, P.2.1⟩, PrimeSpectrum.ext P.2.2.over.symm⟩
      invFun := fun P ↦ ⟨P.1.asIdeal, P.1.isPrime, ⟨(congrArg PrimeSpectrum.asIdeal P.2).symm⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e₃ := PrimeSpectrum.preimageEquivFiber R S ⟨𝔭.asIdeal, 𝔭.isPrime⟩
  let e₄ := (PrimeSpectrum.comapEquiv eF).toEquiv
  refine ⟨e₂.trans (e₃.trans e₄), fun P ↦ ?_⟩
  set qF := e₃ (e₂ P)
  have hqF_comap : qF.asIdeal.comap incR = P.1 :=
    congrArg (fun x ↦ x.1.asIdeal) (e₃.symm_apply_apply (e₂ P))
  have h1 : (e₄ qF).asIdeal.comap eF.toRingHom = qF.asIdeal :=
    congrArg PrimeSpectrum.asIdeal ((PrimeSpectrum.comapEquiv eF).symm_apply_apply qF)
  refine ⟨by change (e₄ qF).asIdeal.comap (eF.toRingHom.comp incR) = P.1
             rw [← Ideal.comap_comap, h1, hqF_comap], ?_⟩
  have _ : P.1.LiesOver 𝔭.asIdeal := P.2.2; have _ : P.1.IsPrime := P.2.1
  have hr : qF.asIdeal.comap Algebra.TensorProduct.includeRight = P.1 := hqF_comap
  rw [← hr, Ideal.ramificationIdx_eq 𝔭.asIdeal
    (qF.asIdeal.comap Algebra.TensorProduct.includeRight)]
  set Sq := Localization.AtPrime (qF.asIdeal.comap Algebra.TensorProduct.includeRight)
  rw [Module.length_eq_of_surjective (R := Sq ⧸ 𝔭.asIdeal.map (algebraMap R Sq))
    Ideal.Quotient.mk_surjective]
  have hmap_eq : (𝔭.asIdeal.map (algebraMap R S)).map (algebraMap S Sq) =
      𝔭.asIdeal.map (algebraMap R Sq) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S Sq]
  let eLoc1 : Localization.AtPrime qF.asIdeal ≃+* (Sq ⧸ 𝔭.asIdeal.map (algebraMap R Sq)) :=
    (Ideal.Fiber.algEquivAux₂ 𝔭.asIdeal qF.asIdeal).toRingEquiv.trans (Ideal.quotEquivOfEq hmap_eq)
  let eLoc2 := locAtPrimeEquiv eF qF.asIdeal (e₄ qF).asIdeal h1.symm
  exact congrArg ENat.toNat (length_self_eq_of_ringEquiv (eLoc1.symm.trans eLoc2))

private theorem maximal_and_inertiaDeg_of_surj {R S A : Type u} [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra R A] (f : S →+* A) (hf : Function.Surjective f)
    (hcomm : ∀ r : R, f (algebraMap R S r) = algebraMap R A r)
    (𝔭 : Ideal R) [𝔭.IsMaximal] (P : Ideal S) [P.IsMaximal] [P.LiesOver 𝔭]
    (q : Ideal A) (hq : q.comap f = P) : q.IsMaximal ∧ P.inertiaDeg R = q.inertiaDeg R := by
  let g : S →+* (A ⧸ q) := (Ideal.Quotient.mk q).comp f
  have hgsurj : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hf
  have hgker : RingHom.ker g = P := by
    ext t; simp [g, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hq]
  let eQ : (S ⧸ P) ≃+* (A ⧸ q) :=
    (Ideal.quotEquivOfEq hgker.symm).trans (RingHom.quotientKerEquivOfSurjective hgsurj)
  have hmax : q.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient q).mpr
    (eQ.symm.toMulEquiv.isField (Ideal.Quotient.field P).toIsField)
  have hlies : q.LiesOver 𝔭 := ⟨by
    have h1 : P.comap (algebraMap R S) = 𝔭 := (Ideal.LiesOver.over (P := P) (p := 𝔭)).symm
    rw [← h1, ← hq, Ideal.comap_comap]; exact congrArg (q.comap ·) (RingHom.ext hcomm)⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal 𝔭 P, Ideal.inertiaDeg_eq_of_isMaximal 𝔭 q]
  refine ⟨hmax, Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl (R ⧸ 𝔭)) eQ <|
    Ideal.Quotient.ringHom_ext <| RingHom.ext fun r ↦ ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.refl_apply,
    Ideal.Quotient.algebraMap_mk_of_liesOver]
  change Ideal.Quotient.mk q (algebraMap R A r) = Ideal.Quotient.mk q (f (algebraMap R S r))
  rw [hcomm r]

private theorem conorm_fiber_equiv_abstract {K₁ K₂ R₁ T A : Type u} [Field K₁] [Field K₂]
    [CommRing R₁] [CommRing T] [CommRing A] [IsDedekindDomain R₁] [IsDedekindDomain T]
    [Algebra M K₁] [Algebra M K₂] [Algebra K₁ K₂] [IsScalarTower M K₁ K₂] [FiniteDimensional K₁ K₂]
    [Algebra M R₁] [Algebra M T] [Algebra R₁ T] [Module.Finite R₁ T]
    [Algebra R₁ K₁] [IsFractionRing R₁ K₁] [IsScalarTower M R₁ K₁]
    [Algebra T K₂] [IsFractionRing T K₂] [IsScalarTower M T K₂]
    [Algebra R₁ K₂] [IsScalarTower R₁ K₁ K₂] [IsScalarTower R₁ T K₂]
    (v : Place M K₁) (hv : ∀ r : R₁, algebraMap R₁ K₁ r ∈ v.integers)
    (eF : (v.center hv).asIdeal.Fiber T ≃+* A) :
    let incR : T →+* (v.center hv).asIdeal.Fiber T := Algebra.TensorProduct.includeRight.toRingHom
    let f : T →+* A := eF.toRingHom.comp incR
    let suppCon := (Divisor.conorm M K₂ (WeilDivisor.ofPoint v)).support
    ∃ e : {w // w ∈ suppCon} ≃ PrimeSpectrum A,
      Function.Surjective f ∧
      (∀ w : {w // w ∈ suppCon},
        ∃ hw_int : ∀ s : T, algebraMap T K₂ s ∈ w.1.integers,
          (e w).asIdeal.comap f = (w.1.center hw_int).asIdeal ∧
          (Divisor.conorm M K₂ (WeilDivisor.ofPoint v)).coeff w.1 =
            ((Module.length (Localization.AtPrime (e w).asIdeal)
              (Localization.AtPrime (e w).asIdeal)).toNat : ℤ)) := by
  classical
  intro incR f suppCon
  let 𝔭v := v.center hv
  have _ : 𝔭v.asIdeal.IsMaximal := 𝔭v.isMaximal
  have hincR_surj : Function.Surjective incR := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a s =>
      obtain ⟨r, rfl⟩ := 𝔭v.asIdeal.algebraMap_residueField_surjective a
      refine ⟨algebraMap R₁ T r * s, ?_⟩
      change (1 : 𝔭v.asIdeal.ResidueField) ⊗ₜ[R₁] (algebraMap R₁ T r * s) =
        algebraMap R₁ 𝔭v.asIdeal.ResidueField r ⊗ₜ[R₁] s
      rw [show algebraMap R₁ 𝔭v.asIdeal.ResidueField r = r • (1 : 𝔭v.asIdeal.ResidueField) by
        rw [Algebra.smul_def, mul_one], TensorProduct.smul_tmul, Algebra.smul_def]
    | add _ _ h₁ h₂ =>
      obtain ⟨s₁, hs₁⟩ := h₁; obtain ⟨s₂, hs₂⟩ := h₂; exact ⟨s₁ + s₂, by rw [map_add, hs₁, hs₂]⟩
  obtain ⟨eA, heA⟩ := fiberBijection_abstract 𝔭v eF
  have hsupp : ∀ w : Place M K₂,
      w ∈ suppCon ↔ w.restrict M K₁ = Place.ofPrime M K₁ 𝔭v := fun w ↦ by
    rw [WeilDivisor.mem_support_iff, Place.ofPrime_center M K₁ v hv, Divisor.coeff_conorm]
    exact ⟨fun hne ↦ by by_contra h; rw [WeilDivisor.coeff_ofPoint_of_ne h, mul_zero] at hne
                        exact hne rfl,
      fun hr ↦ by rw [hr, WeilDivisor.coeff_ofPoint_self, mul_one]
                  exact_mod_cast (Place.ramificationIdx_pos _ w).ne'⟩
  let e₁ := (Equiv.subtypeEquivRight hsupp).trans
    (Place.restrictOfPrimeEquivPrimesOver (R := R₁) (S := T) M K₁ 𝔭v)
  refine ⟨e₁.trans eA, eF.surjective.comp hincR_surj, fun w ↦ ?_⟩
  have hw_int := Place.algebraMap_mem_integers_of_restrict_eq_ofPrime (S := T) M K₁ 𝔭v
    ((hsupp w.1).mp w.2)
  have hP : (e₁ w).1 = (w.1.center hw_int).asIdeal :=
    Place.restrictOfPrimeEquivPrimesOver_apply_coe M K₁ 𝔭v ⟨w.1, (hsupp w.1).mp w.2⟩
  refine ⟨hw_int, (heA (e₁ w)).1.trans hP, ?_⟩
  rw [Divisor.coeff_conorm, (hsupp w.1).mp w.2, Place.ofPrime_center,
    WeilDivisor.coeff_ofPoint_self, mul_one,
    Place.ramificationIdx_eq_ramificationIdx_center (R := R₁) (S := T) M K₁ w.1 hw_int, ← hP]
  exact_mod_cast (heA (e₁ w)).2

private theorem norm_fiber_sum_abstract {K₂ K₃ R₂ T A : Type u} [Field K₂] [Field K₃]
    [CommRing R₂] [CommRing T] [CommRing A] [IsDedekindDomain R₂] [IsDedekindDomain T]
    [Algebra M K₂] [Algebra M K₃] [Algebra K₂ K₃] [IsScalarTower M K₂ K₃] [FiniteDimensional K₂ K₃]
    [Algebra M R₂] [Algebra R₂ T]
    [Algebra R₂ K₂] [IsFractionRing R₂ K₂] [IsScalarTower M R₂ K₂]
    [Algebra T K₃] [IsFractionRing T K₃]
    [Algebra R₂ K₃] [IsScalarTower R₂ K₂ K₃] [IsScalarTower R₂ T K₃] [Algebra R₂ A]
    (D : Divisor M K₃) (z : Place M K₂) (hz : ∀ r : R₂, algebraMap R₂ K₂ r ∈ z.integers)
    (f : T →+* A) (hfsurj : Function.Surjective f)
    (hfR : ∀ r : R₂, f (algebraMap R₂ T r) = algebraMap R₂ A r)
    (e : {w // w ∈ D.support} ≃ PrimeSpectrum A)
    (he : ∀ w : {w // w ∈ D.support},
      ∃ hw_int : ∀ s : T, algebraMap T K₃ s ∈ w.1.integers,
        (e w).asIdeal.comap f = (w.1.center hw_int).asIdeal ∧
        D.coeff w.1 = ((Module.length (Localization.AtPrime (e w).asIdeal)
          (Localization.AtPrime (e w).asIdeal)).toNat : ℤ)) :
    ∃ (S : Finset (PrimeSpectrum A)),
      (∀ q, q ∈ S ↔ q.asIdeal.comap (algebraMap R₂ A) = (z.center hz).asIdeal) ∧
      (∀ q ∈ S, q.asIdeal.IsMaximal) ∧
      (Divisor.norm K₂ D).coeff z =
        ∑ q ∈ S,
          ((Module.length (Localization.AtPrime q.asIdeal)
            (Localization.AtPrime q.asIdeal)).toNat : ℤ) *
          (q.asIdeal.inertiaDeg R₂ : ℤ) := by
  classical
  let 𝔭z := z.center hz
  have _ : 𝔭z.asIdeal.IsMaximal := 𝔭z.isMaximal
  let fibW := D.support.attach.filter fun w ↦ w.1.restrict M K₂ = z
  have hq_iff : ∀ w : {w // w ∈ D.support},
      (e w).asIdeal.comap (algebraMap R₂ A) = 𝔭z.asIdeal ↔ w.1.restrict M K₂ = z := by
    intro w; obtain ⟨hw_int, hhw, _⟩ := he w
    have hcom : (e w).asIdeal.comap (algebraMap R₂ A) =
        (w.1.center hw_int).asIdeal.comap (algebraMap R₂ T) := by
      ext r; rw [Ideal.mem_comap, Ideal.mem_comap, ← hhw, Ideal.mem_comap]
      exact iff_of_eq (congrArg (· ∈ (e w).asIdeal) (hfR r).symm)
    rw [hcom]
    have hlies := Place.center_liesOver (R := R₂) (S := T) M K₂ w.1 hw_int
    rw [show (w.1.center hw_int).asIdeal.comap (algebraMap R₂ T) =
      ((w.1.restrict M K₂).center _).asIdeal from hlies.over.symm]
    have h1 := Place.ofPrime_center (R := R₂) M K₂ (w.1.restrict M K₂)
      (Place.algebraMap_mem_integers_restrict (R := R₂) (S := T) M K₂ w.1 hw_int)
    have h2 := Place.ofPrime_center (R := R₂) M K₂ z hz
    exact ⟨fun h ↦ by rw [← h1, IsDedekindDomain.HeightOneSpectrum.ext h, h2],
      fun h ↦ congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
        (Place.ofPrime_injective M K₂ (h1.trans (h.trans h2.symm)))⟩
  have hmax_rel : ∀ w ∈ fibW, (e w).asIdeal.IsMaximal ∧
      Place.relativeDegree M K₂ w.1 = (e w).asIdeal.inertiaDeg R₂ := by
    intro w hw; obtain ⟨hw_int, hhw, _⟩ := he w
    have hwz : w.1.restrict M K₂ = z := (Finset.mem_filter.mp hw).2
    have hlies1 : (w.1.center hw_int).asIdeal.LiesOver 𝔭z.asIdeal := by
      have hl := Place.center_liesOver (R := R₂) (S := T) M K₂ w.1 hw_int
      have h1 := Place.ofPrime_center (R := R₂) M K₂ (w.1.restrict M K₂)
        (Place.algebraMap_mem_integers_restrict (R := R₂) (S := T) M K₂ w.1 hw_int)
      have h2 := Place.ofPrime_center (R := R₂) M K₂ z hz
      rwa [Place.ofPrime_injective M K₂ (h1.trans (hwz.trans h2.symm))] at hl
    have _ : (w.1.center hw_int).asIdeal.IsMaximal := (w.1.center hw_int).isMaximal
    have ⟨hmax, hdeg⟩ := maximal_and_inertiaDeg_of_surj f hfsurj hfR 𝔭z.asIdeal
      (w.1.center hw_int).asIdeal (e w).asIdeal hhw
    rw [Place.relativeDegree_eq_inertiaDeg_center (R := R₂) (S := T) M K₂ w.1 hw_int]
    exact ⟨hmax, hdeg⟩
  refine ⟨fibW.image e, fun q ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · rw [Finset.mem_image]
    refine ⟨fun ⟨w, hw, hwq⟩ ↦ hwq ▸ (hq_iff w).mpr (Finset.mem_filter.mp hw).2, fun hq ↦
      ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        (hq_iff (e.symm q)).mp (by rwa [e.apply_symm_apply])⟩, e.apply_symm_apply q⟩⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq; exact (hmax_rel w hw).1
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h), Divisor.coeff_norm]
    refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).1⟩)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ ⟨w.1, Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
      fun w hw ↦ ?_
    let w' : {w // w ∈ D.support} := ⟨w, (Finset.mem_filter.mp hw).1⟩
    have hw' : w' ∈ fibW :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hw).2⟩
    obtain ⟨_, _, hram⟩ := he w'
    rw [hram, (hmax_rel w' hw').2, mul_comm]

/-- Tensor-fiber formula for `(compDivPrime u (ofPoint v.1)).coeff z.1`. -/
private theorem coeff_compDivPrime_nonConst_eq (hM : IsFunctionField Ω M)
    (hF₁ : IsFunctionField Ω F₁) (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)]
    [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₁ ⊗[Ω] F₂)] (v : NonConstPlace Ω M F₁)
    (u : NonConstPlace Ω F₁ F₂) (z : NonConstPlace Ω M F₂) :
    let _ : IsDedekindDomain (M ⊗[Ω] F₂) := isDedekindDomain_tensorProduct hF₂
    let _ := (PrimeCorrField.rightHom v).toRingHom.toAlgebra
    let _ := (PrimeCorrField.leftHom u).toRingHom.toAlgebra
    let ψ := tensorOuterHom v u
    let _ : Algebra (M ⊗[Ω] F₂) (PrimeCorrField v ⊗[F₁] PrimeCorrField u) := ψ.toAlgebra
    ∃ (S : Finset (PrimeSpectrum (PrimeCorrField v ⊗[F₁] PrimeCorrField u))),
      (∀ q, q ∈ S ↔ q.asIdeal.comap ψ = (z.1.center z.2).asIdeal) ∧
      (∀ q ∈ S, q.asIdeal.IsMaximal) ∧
      (compDivPrime hM hF₁ hF₂ u (WeilDivisor.ofPoint v.1)).coeff z.1 =
        ∑ q ∈ S,
          ((Module.length (Localization.AtPrime q.asIdeal)
            (Localization.AtPrime q.asIdeal)).toNat : ℤ) *
          (q.asIdeal.inertiaDeg (M ⊗[Ω] F₂) : ℤ) := by
  intro _ _ _ ψ _
  let E := PrimeCorrField u; have hE := PrimeCorrField.isFunctionField u hF₁ hF₂
  have _ : IsDomain (M ⊗[Ω] E) := isDomain_tensorProduct_of_isAlgClosed (K := M) hE
  let _ : IsDedekindDomain (M ⊗[Ω] F₁) := isDedekindDomain_tensorProduct hF₁
  let _ : IsDedekindDomain (M ⊗[Ω] E) := isDedekindDomain_tensorProduct hE
  let hEF₁ := isFunctionField_doubleField (K := M) hF₁
  let hEF₂ := isFunctionField_doubleField (K := M) hF₂
  let hEE := isFunctionField_doubleField (K := M) hE
  let Dcon : Divisor M (DoubleField Ω M E) :=
    algConormDiv hEF₁ hEE (doubleMapRight (M := M) (PrimeCorrField.leftHom u))
      (WeilDivisor.ofPoint v.1)
  have hstep1 : ∃ (f : (M ⊗[Ω] E) →+* (PrimeCorrField v ⊗[F₁] E))
      (e : {w // w ∈ Dcon.support} ≃ PrimeSpectrum (PrimeCorrField v ⊗[F₁] E)),
      Function.Surjective f ∧
      (∀ r : M ⊗[Ω] F₂, f (Algebra.TensorProduct.map (AlgHom.id Ω M)
        (PrimeCorrField.rightHom u) r) = ψ r) ∧
      (∀ w : {w // w ∈ Dcon.support},
        ∃ hw_int : ∀ s : M ⊗[Ω] E, algebraMap (M ⊗[Ω] E) (DoubleField Ω M E) s ∈ w.1.integers,
          (e w).asIdeal.comap f = (w.1.center hw_int).asIdeal ∧
          Dcon.coeff w.1 = ((Module.length (Localization.AtPrime (e w).asIdeal)
            (Localization.AtPrime (e w).asIdeal)).toNat : ℤ)) := by
    let α := doubleMapRight (M := M) (PrimeCorrField.leftHom u)
    let _ := (Algebra.TensorProduct.map (AlgHom.id Ω M)
      (PrimeCorrField.leftHom u)).toRingHom.toAlgebra
    have _ := moduleFinite_tensorProduct_right (M := M) hF₁ hE (PrimeCorrField.leftHom u)
    obtain ⟨eF, heF_β⟩ := exists_fiberEquivTensor hF₁ v u
    let _ := α.toRingHom.toAlgebra
    have _ : IsScalarTower M (DoubleField Ω M F₁) (DoubleField Ω M E) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (α.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hEF₁ hEE α
    have _ := isScalarTower_tensor_double (M := M) (PrimeCorrField.leftHom u)
    obtain ⟨e, hsurj, he⟩ := conorm_fiber_equiv_abstract (M := M)
      (K₁ := DoubleField Ω M F₁) (K₂ := DoubleField Ω M E)
      (R₁ := M ⊗[Ω] F₁) (T := M ⊗[Ω] E) v.1 v.2 eF
    exact ⟨eF.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom, e, hsurj, heF_β, he⟩
  obtain ⟨f, e, hfsurj, hfβ, he⟩ := hstep1
  let β := doubleMapRight (M := M) (PrimeCorrField.rightHom u)
  let _ := β.toRingHom.toAlgebra
  have _ : IsScalarTower M (DoubleField Ω M F₂) (DoubleField Ω M E) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (β.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hEF₂ hEE β
  let _ := (Algebra.TensorProduct.map (AlgHom.id Ω M)
    (PrimeCorrField.rightHom u)).toRingHom.toAlgebra
  have _ := isScalarTower_tensor_double (M := M) (PrimeCorrField.rightHom u)
  have _ := moduleFinite_tensorProduct_right (M := M) hF₂ hE (PrimeCorrField.rightHom u)
  exact norm_fiber_sum_abstract (M := M) (K₂ := DoubleField Ω M F₂) (K₃ := DoubleField Ω M E)
    (R₂ := M ⊗[Ω] F₂) (T := M ⊗[Ω] E) Dcon z.1 z.2 f hfsurj hfβ e he

/-- **Divisor-level transpose anti-multiplicativity**: `(u ∘ v)ᵀ = vᵀ ∘ uᵀ` on the nose. -/
theorem transposeDiv_compDivPrime (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (F₂ ⊗[Ω] M)] [IsDomain (F₂ ⊗[Ω] F₁)]
    (v : NonConstPlace Ω M F₁) (u : NonConstPlace Ω F₁ F₂) :
    transposeDiv hM hF₂ (compDivPrime hM hF₁ hF₂ u (WeilDivisor.ofPoint v.1)) =
      compDivPrime hF₂ hF₁ hM (swapNonConstPlace hM hF₁ v)
        (WeilDivisor.ofPoint (swapNonConstPlace hF₁ hF₂ u).1) := by
  classical
  let v' := swapNonConstPlace hM hF₁ v; let u' := swapNonConstPlace hF₁ hF₂ u
  refine WeilDivisor.ext fun w ↦ ?_
  by_cases hw : w ∈ Set.range (constPlace F₂ hM)
  · rcases hw with ⟨P, rfl⟩; rw [coeff_transposeDiv_constPlace, coeff_compDivPrime_constPlace]
  · let z : NonConstPlace Ω F₂ M := ⟨w, (mem_nonConstPlace_iff hM w).mpr hw⟩
    let z' : NonConstPlace Ω M F₂ := swapNonConstPlace hF₂ hM z
    change (transposeDiv hM hF₂ _).coeff z.1 = (compDivPrime hF₂ hF₁ hM v' _).coeff z.1
    rw [coeff_transposeDiv_nonConst]
    let _ : IsDedekindDomain (M ⊗[Ω] F₂) := isDedekindDomain_tensorProduct hF₂
    let _ : IsDedekindDomain (F₂ ⊗[Ω] M) := isDedekindDomain_tensorProduct hM
    let _ := (PrimeCorrField.rightHom v).toRingHom.toAlgebra
    let _ := (PrimeCorrField.leftHom u).toRingHom.toAlgebra
    let _ := (PrimeCorrField.rightHom u').toRingHom.toAlgebra
    let _ := (PrimeCorrField.leftHom v').toRingHom.toAlgebra
    let ψL := tensorOuterHom v u; let ψR := tensorOuterHom u' v'
    let _ : Algebra (M ⊗[Ω] F₂) (PrimeCorrField v ⊗[F₁] PrimeCorrField u) := ψL.toAlgebra
    let _ : Algebra (F₂ ⊗[Ω] M) (PrimeCorrField u' ⊗[F₁] PrimeCorrField v') := ψR.toAlgebra
    obtain ⟨SL, hSL, hSLmax, hL⟩ := coeff_compDivPrime_nonConst_eq hM hF₁ hF₂ v u z'
    obtain ⟨SR, hSR, hSRmax, hR⟩ := coeff_compDivPrime_nonConst_eq hF₂ hF₁ hM u' v' z
    rw [hL, hR]
    let ev : PrimeCorrField v ≃ₐ[F₁] PrimeCorrField v' :=
      { swapPrimeCorrField hM hF₁ v with
        commutes' := fun x ↦ swapPrimeCorrField_rightHom hM hF₁ v x }
    let eu : PrimeCorrField u ≃ₐ[F₁] PrimeCorrField u' :=
      { swapPrimeCorrField hF₁ hF₂ u with
        commutes' := fun x ↦ swapPrimeCorrField_leftHom hF₁ hF₂ u x }
    let eSym := ((Algebra.TensorProduct.congr ev eu).trans
      (Algebra.TensorProduct.comm F₁ _ _)).toRingEquiv
    let eBase : (M ⊗[Ω] F₂) ≃+* (F₂ ⊗[Ω] M) := (Algebra.TensorProduct.comm Ω M F₂).toRingEquiv
    have hψ_sym : ∀ r : M ⊗[Ω] F₂, eSym (ψL r) = ψR (eBase r) := fun r ↦ by
      induction r using TensorProduct.inductionOn with
      | tmul m y =>
        rw [tensorOuterHom_tmul, show eBase (m ⊗ₜ[Ω] y) = y ⊗ₜ[Ω] m from rfl, tensorOuterHom_tmul]
        change eu (PrimeCorrField.rightHom u y) ⊗ₜ[F₁] ev (PrimeCorrField.leftHom v m) = _
        rw [show eu (PrimeCorrField.rightHom u y) = PrimeCorrField.leftHom u' y from
            swapPrimeCorrField_rightHom hF₁ hF₂ u y,
          show ev (PrimeCorrField.leftHom v m) = PrimeCorrField.rightHom v' m from
            swapPrimeCorrField_leftHom hM hF₁ v m]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    have hmapB : (z'.1.center z'.2).asIdeal.map eBase.toRingHom = (z.1.center z.2).asIdeal := by
      have hzz : swapNonConstPlace hM hF₂ z' = z := by
        dsimp only [z']; rw [← swapNonConstPlace_symm hF₂ hM, Equiv.symm_apply_apply]
      simpa [hzz, eBase] using swapNonConstPlace_center_map hM hF₂ z'
    have h𝔭z : (z'.1.center z'.2).asIdeal = (z.1.center z.2).asIdeal.comap eBase.toRingHom := by
      ext r; rw [Ideal.mem_comap, ← hmapB,
        Ideal.mem_map_iff_of_surjective eBase.toRingHom eBase.surjective]
      exact ⟨fun hr ↦ ⟨r, hr, rfl⟩, fun ⟨r', hr', hrr⟩ ↦ eBase.injective hrr ▸ hr'⟩
    have hmem_iff : ∀ q, q ∈ SL ↔ PrimeSpectrum.comapEquiv eSym q ∈ SR := fun q ↦ by
      rw [hSL, hSR]; refine ⟨fun hqL ↦ ?_, fun hqR ↦ ?_⟩
      · ext s; rw [Ideal.mem_comap]
        change eSym.symm (ψR s) ∈ q.asIdeal ↔ s ∈ (z.1.center z.2).asIdeal
        have hs : eSym.symm (ψR s) = ψL (eBase.symm s) := by
          apply eSym.injective; rw [RingEquiv.apply_symm_apply, hψ_sym, RingEquiv.apply_symm_apply]
        rw [hs, ← Ideal.mem_comap, hqL, h𝔭z, Ideal.mem_comap]
        change eBase (eBase.symm s) ∈ (z.1.center z.2).asIdeal ↔ _
        rw [RingEquiv.apply_symm_apply]
      · ext r; rw [Ideal.mem_comap, h𝔭z, Ideal.mem_comap]
        have hr : eSym (ψL r) ∈ (PrimeSpectrum.comapEquiv eSym q).asIdeal ↔ ψL r ∈ q.asIdeal := by
          change eSym.symm (eSym (ψL r)) ∈ q.asIdeal ↔ _; rw [RingEquiv.symm_apply_apply]
        rw [← hr, hψ_sym, ← Ideal.mem_comap, hqR]; rfl
    refine Finset.sum_bij (fun q _ ↦ PrimeSpectrum.comapEquiv eSym q)
      (fun q hq ↦ (hmem_iff q).mp hq) (fun _ _ _ _ h ↦ (PrimeSpectrum.comapEquiv eSym).injective h)
      (fun q' hq' ↦ ⟨(PrimeSpectrum.comapEquiv eSym).symm q',
        (hmem_iff _).mpr (by rwa [(PrimeSpectrum.comapEquiv eSym).apply_symm_apply]),
        (PrimeSpectrum.comapEquiv eSym).apply_symm_apply q'⟩) fun q hq ↦ ?_
    set q' := PrimeSpectrum.comapEquiv eSym q; have hq' : q' ∈ SR := (hmem_iff q).mp hq
    have hq_com : q.asIdeal = q'.asIdeal.comap eSym.toRingHom :=
      congrArg PrimeSpectrum.asIdeal ((PrimeSpectrum.comapEquiv eSym).symm_apply_apply q).symm
    have hlen := length_self_eq_of_ringEquiv (locAtPrimeEquiv eSym q.asIdeal q'.asIdeal hq_com)
    have _ : q.asIdeal.IsMaximal := hSLmax q hq; have _ : q'.asIdeal.IsMaximal := hSRmax q' hq'
    have _ : q.asIdeal.LiesOver (z'.1.center z'.2).asIdeal := ⟨((hSL q).mp hq).symm⟩
    have _ : q'.asIdeal.LiesOver (z.1.center z.2).asIdeal := ⟨((hSR q').mp hq').symm⟩
    have _ : (z'.1.center z'.2).asIdeal.IsMaximal := (z'.1.center z'.2).isMaximal
    have _ : (z.1.center z.2).asIdeal.IsMaximal := (z.1.center z.2).isMaximal
    have hmapQ : q.asIdeal.map eSym.toRingHom = q'.asIdeal := by
      ext x; rw [Ideal.mem_map_iff_of_surjective eSym.toRingHom eSym.surjective]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ Ideal.mem_comap.mp (hq_com ▸ ha),
        fun hx ↦ ⟨eSym.symm x, hq_com ▸ (Ideal.mem_comap.mpr (by simpa using hx)),
          eSym.apply_symm_apply x⟩⟩
    have hdeg : q.asIdeal.inertiaDeg (M ⊗[Ω] F₂) = q'.asIdeal.inertiaDeg (F₂ ⊗[Ω] M) := by
      rw [Ideal.inertiaDeg_eq_of_isMaximal (z'.1.center z'.2).asIdeal q.asIdeal,
        Ideal.inertiaDeg_eq_of_isMaximal (z.1.center z.2).asIdeal q'.asIdeal]
      exact Algebra.finrank_eq_of_equiv_equiv (Ideal.quotientEquiv _ _ eBase hmapB.symm)
        (Ideal.quotientEquiv _ _ eSym hmapQ.symm) <| Ideal.Quotient.ringHom_ext <|
          RingHom.ext fun r ↦ by
            simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
              Ideal.Quotient.algebraMap_mk_of_liesOver]
            exact congrArg (Ideal.Quotient.mk q'.asIdeal) (hψ_sym r).symm
    rw [hlen, hdeg]

/-- **Transpose anti-multiplicativity**: `(ξ ∘ η)ᵀ = ηᵀ ∘ ξᵀ` on divisorial correspondences. -/
theorem transpose_compCorr (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (F₂ ⊗[Ω] M)] [IsDomain (F₂ ⊗[Ω] F₁)]
    (ξ : DivCorrHom hF₁ hF₂) (η : DivCorrHom hM hF₁) :
    transpose hM hF₂ (compCorr hM hF₁ hF₂ ξ η) =
      compCorr hF₂ hF₁ hM (transpose hM hF₁ η) (transpose hF₁ hF₂ ξ) := by
  obtain ⟨D₁, rfl⟩ := mkDivCorr_surjective hF₁ hF₂ ξ
  obtain ⟨D₂, rfl⟩ := mkDivCorr_surjective hM hF₁ η
  rw [compCorr_mkDivCorr, transpose_mkDivCorr, transpose_mkDivCorr, transpose_mkDivCorr,
    compCorr_mkDivCorr]
  induction D₁ using Finsupp.induction_linear with
  | zero => simp
  | add A B hA hB => simp only [map_add, AddMonoidHom.add_apply] at hA hB ⊢; rw [hA, hB]
  | single u n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul,
      map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
    by_cases hu : u ∈ Set.range (constPlace F₁ hF₂)
    · rcases hu with ⟨Q, rfl⟩; simp
    · let unc : NonConstPlace Ω F₁ F₂ := ⟨u, (mem_nonConstPlace_iff hF₂ u).mpr hu⟩
      change mkDivCorr hF₂ hM (transposeDiv hM hF₂ (compDiv hM hF₁ hF₂
          (WeilDivisor.ofPoint unc.1) D₂)) =
        mkDivCorr hF₂ hM (compDiv hF₂ hF₁ hM (transposeDiv hM hF₁ D₂)
          (transposeDiv hF₁ hF₂ (WeilDivisor.ofPoint unc.1)))
      rw [compDiv_ofPoint_nonConst, transposeDiv_ofPoint_nonConst]
      induction D₂ using Finsupp.induction_linear with
      | zero => simp
      | add A B hA hB => simp only [map_add, AddMonoidHom.add_apply] at hA hB ⊢; rw [hA, hB]
      | single v m =>
        rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
          map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul]; congr 1
        by_cases hv : v ∈ Set.range (constPlace M hF₁)
        · rcases hv with ⟨P, rfl⟩
          rw [transposeDiv_ofPoint_constPlace, map_zero, AddMonoidHom.zero_apply, map_zero,
            ← transpose_mkDivCorr, show mkDivCorr hM hF₂ (compDivPrime hM hF₁ hF₂ unc
              (WeilDivisor.ofPoint (constPlace M hF₁ P))) = 0 by
            rw [← constConorm_ofPoint, ← compDiv_ofPoint_nonConst, ← compCorr_mkDivCorr,
              mkDivCorr_constConorm, map_zero], map_zero]
        · let vnc : NonConstPlace Ω M F₁ := ⟨v, (mem_nonConstPlace_iff hF₁ v).mpr hv⟩
          change mkDivCorr hF₂ hM (transposeDiv hM hF₂ (compDivPrime hM hF₁ hF₂ unc
              (WeilDivisor.ofPoint vnc.1))) =
            mkDivCorr hF₂ hM (compDiv hF₂ hF₁ hM (transposeDiv hM hF₁ (WeilDivisor.ofPoint vnc.1))
              (WeilDivisor.ofPoint (swapNonConstPlace hF₁ hF₂ unc).1))
          rw [transposeDiv_ofPoint_nonConst, compDiv_ofPoint_nonConst,
            transposeDiv_compDivPrime hM hF₁ hF₂ vnc unc]

noncomputable instance instStarRingDivCorr (hF : IsFunctionField Ω F₁) [IsDomain (F₁ ⊗[Ω] F₁)] :
    StarRing (DivCorr hF) where
  star := transpose hF hF
  star_involutive := transpose_transpose hF hF
  star_mul ξ η := transpose_compCorr hF hF hF ξ η
  star_add := map_add (transpose hF hF)

@[simp]
theorem star_spanCorr (hF : IsFunctionField Ω F₁) {L : Type u} [Field L] [Algebra Ω L]
    (hL : IsFunctionField Ω L) [IsDomain (F₁ ⊗[Ω] F₁)] (ι₁ ι₂ : F₁ →ₐ[Ω] L) :
    star (spanCorr hF hF hL ι₁ ι₂) = spanCorr hF hF hL ι₂ ι₁ :=
  transpose_spanCorr hF hF hL ι₁ ι₂

/-- Automorphism correspondence `autDivCorr hF σ = spanCorr hF hF hF σ id`. -/
@[expose] noncomputable def autDivCorr (hF : IsFunctionField Ω F₁) [IsDomain (F₁ ⊗[Ω] F₁)]
    (σ : F₁ ≃ₐ[Ω] F₁) : DivCorr hF := spanCorr hF hF hF σ.toAlgHom (AlgHom.id Ω F₁)

@[simp]
theorem star_autDivCorr (hF : IsFunctionField Ω F₁) [IsDomain (F₁ ⊗[Ω] F₁)] (σ : F₁ ≃ₐ[Ω] F₁) :
    star (autDivCorr hF σ) = autDivCorr hF σ⁻¹ := by
  rw [autDivCorr, autDivCorr, star_spanCorr]
  have h := spanCorr_of_algEquiv hF hF hF hF (AlgHom.id Ω F₁) σ.toAlgHom σ.symm
  have hc1 : σ.symm.toAlgHom.comp (AlgHom.id Ω F₁) = σ⁻¹.toAlgHom := rfl
  have hc2 : σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id Ω F₁ :=
    AlgHom.ext fun x ↦ σ.symm_apply_apply x
  rw [hc1, hc2] at h; exact h.symm

/-- Endomorphism graph correspondence `endoDivCorr hF φ = spanCorr hF hF hF φ id`. -/
@[expose] noncomputable def endoDivCorr (hF : IsFunctionField Ω F₁) [IsDomain (F₁ ⊗[Ω] F₁)]
    (φ : F₁ →ₐ[Ω] F₁) : DivCorr hF := spanCorr hF hF hF φ (AlgHom.id Ω F₁)

/-- Transpose of `endoDivCorr hF φ`: `endoDivCorrTranspose hF φ = spanCorr hF hF hF id φ`. -/
@[expose] noncomputable def endoDivCorrTranspose (hF : IsFunctionField Ω F₁)
    [IsDomain (F₁ ⊗[Ω] F₁)] (φ : F₁ →ₐ[Ω] F₁) : DivCorr hF :=
  spanCorr hF hF hF (AlgHom.id Ω F₁) φ

@[simp]
theorem star_endoDivCorr (hF : IsFunctionField Ω F₁) [IsDomain (F₁ ⊗[Ω] F₁)] (φ : F₁ →ₐ[Ω] F₁) :
    star (endoDivCorr hF φ) = endoDivCorrTranspose hF φ := star_spanCorr hF hF φ (AlgHom.id Ω F₁)

end StarRingStructure

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
