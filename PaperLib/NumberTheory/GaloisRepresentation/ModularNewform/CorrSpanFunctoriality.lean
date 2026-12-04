module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.PurelyInseparable

/-!
# Functoriality, Frobenius Commutativity, and Transpose Symmetry of Divisorial Correspondences

Building on `CastelnuovoCorrespondence`, this module develops the functoriality of pullback
(`algHomConormPicZero`) and pushforward (`algHomNormPicZero`) on degree-zero divisor class groups
`Cl⁰(F / K)` and proves two universal structural theorems inside `CorrZero hF hex` under standard
Lean axioms:

1. **Universal Frobenius commutativity for `ZMod ℓ`-defined spans**: constructing the geometric
   base change `geomBaseChangeAlgHom` and `baseChangeSpanCorr` of any finite function-field span
   `(E, ι₁, ι₂)` over a perfect field `k`, we prove that over `ZMod ℓ` the relative `ℓ`-power
   Frobenius commutes with every `ZMod ℓ`-defined correspondence span
   (`baseChangeSpanCorr_comm_frobCorr`) and in particular with every `autCorr hF hex σ`
   (`autCorr_comm_frobCorr`).
2. **Automorphism group homomorphism and dual-isogeny transpose symmetry**: we prove that
   `autCorr hF hex` defines a group homomorphism `(F ≃ₐ[k] F) →* CorrZero hF hex` satisfying
   `autCorrTranspose hF hex σ = autCorr hF hex σ⁻¹`, and prove the universal dual-isogeny
   transpose identity for any finite span `(E, ι₁, ι₂)` equipped with `w : E ≃ₐ E` and
   `u : F ≃ₐ F` intertwining `(ι₁, ι₂)` with `(ι₂, ι₁ ∘ u)`.

## References

* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Actualités Sci. Ind.
  **1041**, Hermann, Paris (1948).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), §3.1, §3.6, and §3.10.
-/

public section

open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality

/-! ### 1. Functoriality of Divisor Conorm, Norm, and Correspondence Spans -/

section SpanFunctoriality

private theorem domCongr_mapEquiv_conorm {K A A' B B' : Type*} [Field K] [Field A] [Field A']
    [Field B] [Field B'] [Algebra K A] [Algebra K A'] [Algebra K B] [Algebra K B']
    [Algebra A B] [Algebra A' B'] [IsScalarTower K A B] [IsScalarTower K A' B']
    [FiniteDimensional A B] [FiniteDimensional A' B']
    (σ : A ≃ₐ[K] A') (τ : B ≃ₐ[K] B')
    (hcomm : ∀ x : A, τ (algebraMap A B x) = algebraMap A' B' (σ x))
    (D : Divisor K A) :
    Divisor.conorm K B' (Finsupp.domCongr (Place.mapEquiv σ) D) =
      Finsupp.domCongr (Place.mapEquiv τ) (Divisor.conorm K B D) := by
  refine WeilDivisor.ext fun Q' ↦ ?_
  obtain ⟨Q, rfl⟩ := (Place.mapEquiv τ).surjective Q'
  rw [Divisor.coeff_conorm, Place.mapEquiv_apply,
    Place.ramificationIdx_map τ σ.toRingEquiv hcomm Q, Place.restrict_map τ σ hcomm Q,
    ← Place.mapEquiv_apply σ, ← Place.mapEquiv_apply τ]
  simp only [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]
  exact (Divisor.coeff_conorm K B D Q).symm

private theorem domCongr_mapEquiv_norm {K A A' B B' : Type*} [Field K] [Field A] [Field A']
    [Field B] [Field B'] [Algebra K A] [Algebra K A'] [Algebra K B] [Algebra K B']
    [Algebra A B] [Algebra A' B'] [IsScalarTower K A B] [IsScalarTower K A' B']
    [Algebra.IsIntegral A B] [Algebra.IsIntegral A' B']
    (σ : A ≃ₐ[K] A') (τ : B ≃ₐ[K] B')
    (hcomm : ∀ x : A, τ (algebraMap A B x) = algebraMap A' B' (σ x))
    (D' : Divisor K B) :
    Divisor.norm A' (Finsupp.domCongr (Place.mapEquiv τ) D') =
      Finsupp.domCongr (Place.mapEquiv σ) (Divisor.norm A D') := by
  induction D' using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | single Q n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      WeilDivisor.domCongr_ofPoint, Place.mapEquiv_apply, Divisor.norm_ofPoint,
      Divisor.norm_ofPoint, map_zsmul, WeilDivisor.domCongr_ofPoint, Place.mapEquiv_apply,
      Place.relativeDegree_map τ σ.toRingEquiv hcomm Q, Place.restrict_map τ σ hcomm Q]

private theorem degreeZeroClassGroupEquivOfAlgEquiv_divisorClass {K F F' : Type*} [Field K]
    [Field F] [Field F'] [Algebra K F] [Algebra K F']
    (hF : IsFunctionField K F) (hF' : IsFunctionField K F') (e : F ≃ₐ[K] F')
    (D : Divisor K F) (hD : Divisor.degree D = 0) :
    (degreeZeroClassGroupEquivOfAlgEquiv hF hF' e
      ⟨(Place.orderSystem hF).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ :
      (Place.orderSystem hF').ClassGroup) =
      (Place.orderSystem hF').divisorClass (Finsupp.domCongr (Place.mapEquiv e) D) := by
  refine (Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply
    (RingEquiv.refl K) e.toRingEquiv (fun c ↦ e.commutes c) hF hF' _).trans ?_
  refine (Divisor.classGroupEquivOfRingEquiv_divisorClass
    (RingEquiv.refl K) e.toRingEquiv (fun c ↦ e.commutes c) hF hF' D).trans ?_
  rw [← Place.mapEquiv_eq_equivOfRingEquiv e]

private theorem degreeZeroClassGroupEquivOfAlgEquiv_symm_divisorClass {K F F' : Type*} [Field K]
    [Field F] [Field F'] [Algebra K F] [Algebra K F']
    (hF : IsFunctionField K F) (hF' : IsFunctionField K F') (e : F ≃ₐ[K] F')
    (D' : Divisor K F') (hD' : Divisor.degree D' = 0) :
    ((degreeZeroClassGroupEquivOfAlgEquiv hF hF' e).symm
      ⟨(Place.orderSystem hF').divisorClass D', by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD'⟩ :
      (Place.orderSystem hF).ClassGroup) =
      (Place.orderSystem hF).divisorClass (Finsupp.domCongr (Place.mapEquiv e).symm D') := by
  refine (Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_symm_apply
    (RingEquiv.refl K) e.toRingEquiv (fun c ↦ e.commutes c) hF hF' _).trans ?_
  refine (Divisor.classGroupEquivOfRingEquiv_symm_divisorClass
    (RingEquiv.refl K) e.toRingEquiv (fun c ↦ e.commutes c) hF hF' D').trans ?_
  rw [← Place.mapEquiv_eq_equivOfRingEquiv e]

theorem degreeZeroClassGroupEquivOfAlgEquiv_refl {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hF : IsFunctionField K F) :
    degreeZeroClassGroupEquivOfAlgEquiv hF hF (AlgEquiv.refl : F ≃ₐ[K] F) = AddEquiv.refl _ := by
  ext ⟨c, hc⟩
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  have hD : Divisor.degree D = 0 := by
    rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
  rw [degreeZeroClassGroupEquivOfAlgEquiv_divisorClass hF hF AlgEquiv.refl D hD]
  have hmap : Place.mapEquiv (AlgEquiv.refl : F ≃ₐ[K] F) = Equiv.refl (Place K F) :=
    Equiv.ext fun P ↦ by rw [Place.mapEquiv_apply, Place.map_refl]; rfl
  rw [hmap, Finsupp.domCongr_refl]
  rfl

theorem degreeZeroClassGroupEquivOfAlgEquiv_trans {K F₁ F₂ F₃ : Type*} [Field K] [Field F₁]
    [Field F₂] [Field F₃] [Algebra K F₁] [Algebra K F₂] [Algebra K F₃]
    (hF₁ : IsFunctionField K F₁) (hF₂ : IsFunctionField K F₂) (hF₃ : IsFunctionField K F₃)
    (e₁ : F₁ ≃ₐ[K] F₂) (e₂ : F₂ ≃ₐ[K] F₃) :
    degreeZeroClassGroupEquivOfAlgEquiv hF₁ hF₃ (e₁.trans e₂) =
      (degreeZeroClassGroupEquivOfAlgEquiv hF₁ hF₂ e₁).trans
        (degreeZeroClassGroupEquivOfAlgEquiv hF₂ hF₃ e₂) := by
  ext ⟨c, hc⟩
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF₁).divisorClass_surjective c
  have hD : Divisor.degree D = 0 := by
    rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
  have hD₂ : Divisor.degree (Finsupp.domCongr (Place.mapEquiv e₁) D) = 0 := by
    rw [Place.mapEquiv_eq_equivOfRingEquiv, Divisor.degree_domCongr_equivOfRingEquiv, hD]
  have h1 : degreeZeroClassGroupEquivOfAlgEquiv hF₁ hF₂ e₁
      ⟨(Place.orderSystem hF₁).divisorClass D, hc⟩ =
      ⟨(Place.orderSystem hF₂).divisorClass (Finsupp.domCongr (Place.mapEquiv e₁) D), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD₂⟩ :=
    Subtype.ext (degreeZeroClassGroupEquivOfAlgEquiv_divisorClass hF₁ hF₂ e₁ D hD)
  change ((degreeZeroClassGroupEquivOfAlgEquiv hF₁ hF₃ (e₁.trans e₂)
      ⟨(Place.orderSystem hF₁).divisorClass D, hc⟩ : (Divisor.degreeClass hF₃).ker) :
        (Place.orderSystem hF₃).ClassGroup) =
    ((degreeZeroClassGroupEquivOfAlgEquiv hF₂ hF₃ e₂
      (degreeZeroClassGroupEquivOfAlgEquiv hF₁ hF₂ e₁
        ⟨(Place.orderSystem hF₁).divisorClass D, hc⟩) : (Divisor.degreeClass hF₃).ker) :
        (Place.orderSystem hF₃).ClassGroup)
  rw [h1, degreeZeroClassGroupEquivOfAlgEquiv_divisorClass hF₁ hF₃ (e₁.trans e₂) D hD,
    degreeZeroClassGroupEquivOfAlgEquiv_divisorClass hF₂ hF₃ e₂ _ hD₂]
  have hmap : Place.mapEquiv (e₁.trans e₂) = (Place.mapEquiv e₁).trans (Place.mapEquiv e₂) :=
    Equiv.ext fun P ↦ by
      rw [Place.mapEquiv_apply, Equiv.trans_apply, Place.mapEquiv_apply, Place.mapEquiv_apply,
        Place.map_map]
  rw [hmap, ← Finsupp.domCongr_trans]
  rfl

theorem degreeZeroClassGroupEquivOfAlgEquiv_symm {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] (hF : IsFunctionField K F) (hF' : IsFunctionField K F')
    (e : F ≃ₐ[K] F') :
    degreeZeroClassGroupEquivOfAlgEquiv hF' hF e.symm =
      (degreeZeroClassGroupEquivOfAlgEquiv hF hF' e).symm := by
  refine AddEquiv.ext fun x ↦ ?_
  have h := congrArg (fun φ : (Divisor.degreeClass hF').ker ≃+ (Divisor.degreeClass hF').ker ↦ φ x)
    ((degreeZeroClassGroupEquivOfAlgEquiv_trans hF' hF hF' e.symm e).symm.trans
      (by rw [AlgEquiv.symm_trans_self, degreeZeroClassGroupEquivOfAlgEquiv_refl]))
  simp only [AddEquiv.trans_apply, AddEquiv.refl_apply] at h
  exact (degreeZeroClassGroupEquivOfAlgEquiv hF hF' e).injective
    (h.trans (AddEquiv.apply_symm_apply _ x).symm)

private theorem conormDegreeZeroClassGroup_natural {K A A' B B' : Type*} [Field K] [Field A]
    [Field A'] [Field B] [Field B'] [Algebra K A] [Algebra K A'] [Algebra K B] [Algebra K B']
    [Algebra A B] [Algebra A' B'] [IsScalarTower K A B] [IsScalarTower K A' B']
    [FiniteDimensional A B] [FiniteDimensional A' B']
    (hA : IsFunctionField K A) (hA' : IsFunctionField K A')
    (hB : IsFunctionField K B) (hB' : IsFunctionField K B')
    (σ : A ≃ₐ[K] A') (τ : B ≃ₐ[K] B')
    (hcomm : ∀ x : A, τ (algebraMap A B x) = algebraMap A' B' (σ x))
    (c : (Divisor.degreeClass hA).ker) :
    PaperLib.FunctionField.conormDegreeZeroClassGroup hA' hB'
        (degreeZeroClassGroupEquivOfAlgEquiv hA hA' σ c) =
      degreeZeroClassGroupEquivOfAlgEquiv hB hB' τ
        (PaperLib.FunctionField.conormDegreeZeroClassGroup hA hB c) := by
  rcases c with ⟨c, hc⟩
  obtain ⟨D, rfl⟩ := (Place.orderSystem hA).divisorClass_surjective c
  have hD : Divisor.degree D = 0 := by
    rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
  have hD' : Divisor.degree (Finsupp.domCongr (Place.mapEquiv σ) D) = 0 := by
    rw [Place.mapEquiv_eq_equivOfRingEquiv, Divisor.degree_domCongr_equivOfRingEquiv, hD]
  have hDc : Divisor.degree (Divisor.conorm K B D) = 0 := by
    rw [Divisor.degree_conorm_of_finrank_eq_one K B hA (Module.finrank_self K), hD, mul_zero]
  have hσ : degreeZeroClassGroupEquivOfAlgEquiv hA hA' σ
      ⟨(Place.orderSystem hA).divisorClass D, hc⟩ =
      ⟨(Place.orderSystem hA').divisorClass (Finsupp.domCongr (Place.mapEquiv σ) D), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD'⟩ :=
    Subtype.ext (degreeZeroClassGroupEquivOfAlgEquiv_divisorClass hA hA' σ D hD)
  have hcon : PaperLib.FunctionField.conormDegreeZeroClassGroup hA hB
      ⟨(Place.orderSystem hA).divisorClass D, hc⟩ =
      ⟨(Place.orderSystem hB).divisorClass (Divisor.conorm K B D), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hDc⟩ :=
    Subtype.ext (by
      rw [PaperLib.FunctionField.coe_conormDegreeZeroClassGroup_apply,
        Divisor.conormClassGroup_divisorClass])
  apply Subtype.ext
  rw [hσ, hcon, PaperLib.FunctionField.coe_conormDegreeZeroClassGroup_apply,
    Divisor.conormClassGroup_divisorClass,
    degreeZeroClassGroupEquivOfAlgEquiv_divisorClass hB hB' τ _ hDc,
    domCongr_mapEquiv_conorm σ τ hcomm D]

private theorem normDegreeZeroClassGroup_natural {K A A' B B' : Type*} [Field K] [Field A]
    [Field A'] [Field B] [Field B'] [Algebra K A] [Algebra K A'] [Algebra K B] [Algebra K B']
    [Algebra A B] [Algebra A' B'] [IsScalarTower K A B] [IsScalarTower K A' B']
    [FiniteDimensional A B] [FiniteDimensional A' B']
    (hA : IsFunctionField K A) (hA' : IsFunctionField K A')
    (hB : IsFunctionField K B) (hB' : IsFunctionField K B')
    (σ : A ≃ₐ[K] A') (τ : B ≃ₐ[K] B')
    (hcomm : ∀ x : A, τ (algebraMap A B x) = algebraMap A' B' (σ x))
    (c : (Divisor.degreeClass hB).ker) :
    Divisor.normDegreeZeroClassGroup A' hA' hB'
        (degreeZeroClassGroupEquivOfAlgEquiv hB hB' τ c) =
      degreeZeroClassGroupEquivOfAlgEquiv hA hA' σ
        (Divisor.normDegreeZeroClassGroup A hA hB c) := by
  rcases c with ⟨c, hc⟩
  obtain ⟨D', rfl⟩ := (Place.orderSystem hB).divisorClass_surjective c
  have hD' : Divisor.degree D' = 0 := by
    rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
  have hD'τ : Divisor.degree (Finsupp.domCongr (Place.mapEquiv τ) D') = 0 := by
    rw [Place.mapEquiv_eq_equivOfRingEquiv, Divisor.degree_domCongr_equivOfRingEquiv, hD']
  have hDn : Divisor.degree (Divisor.norm A D') = 0 := by
    rw [Divisor.degree_norm, hD']
  have hτ : degreeZeroClassGroupEquivOfAlgEquiv hB hB' τ
      ⟨(Place.orderSystem hB).divisorClass D', hc⟩ =
      ⟨(Place.orderSystem hB').divisorClass (Finsupp.domCongr (Place.mapEquiv τ) D'), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD'τ⟩ :=
    Subtype.ext (degreeZeroClassGroupEquivOfAlgEquiv_divisorClass hB hB' τ D' hD')
  have hnorm : Divisor.normDegreeZeroClassGroup A hA hB
      ⟨(Place.orderSystem hB).divisorClass D', hc⟩ =
      ⟨(Place.orderSystem hA).divisorClass (Divisor.norm A D'), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hDn⟩ :=
    Subtype.ext (by
      rw [Divisor.coe_normDegreeZeroClassGroup_apply, Divisor.normClassGroup_divisorClass])
  apply Subtype.ext
  rw [hτ, hnorm, Divisor.coe_normDegreeZeroClassGroup_apply, Divisor.normClassGroup_divisorClass,
    degreeZeroClassGroupEquivOfAlgEquiv_divisorClass hA hA' σ _ hDn,
    domCongr_mapEquiv_norm σ τ hcomm D']

private noncomputable def fieldRangeEquiv {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (ι : F →ₐ[K] E) : F ≃ₐ[K] ι.fieldRange :=
  AlgEquiv.ofInjectiveField ι

/-- Conorm pullback homomorphism `Cl⁰(F / K) →+ Cl⁰(E / K)` induced by a finite `K`-algebra
homomorphism `ι : F →ₐ[K] E`. -/
noncomputable def algHomConormPicZero {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (ι : F →ₐ[K] E) [FiniteDimensional ι.fieldRange E] :
    (Divisor.degreeClass hF).ker →+ (Divisor.degreeClass hE).ker :=
  (PaperLib.FunctionField.conormDegreeZeroClassGroup (E := ι.fieldRange)
    hE.of_isAlgebraic_top hE).comp
    (degreeZeroClassGroupEquivOfAlgEquiv hF hE.of_isAlgebraic_top
      (fieldRangeEquiv ι)).toAddMonoidHom

/-- Norm pushforward homomorphism `Cl⁰(E / K) →+ Cl⁰(F / K)` induced by a finite `K`-algebra
homomorphism `ι : F →ₐ[K] E`. -/
noncomputable def algHomNormPicZero {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (ι : F →ₐ[K] E) [FiniteDimensional ι.fieldRange E] :
    (Divisor.degreeClass hE).ker →+ (Divisor.degreeClass hF).ker :=
  (degreeZeroClassGroupEquivOfAlgEquiv hF hE.of_isAlgebraic_top
    (fieldRangeEquiv ι)).symm.toAddMonoidHom.comp
    (Divisor.normDegreeZeroClassGroup ι.fieldRange hE.of_isAlgebraic_top hE)

private theorem algHomConormPicZero_divisorClass {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (ι : F →ₐ[K] E) [FiniteDimensional ι.fieldRange E]
    (D : Divisor K F) (hD : Divisor.degree D = 0) :
    (algHomConormPicZero hF hE ι
      ⟨(Place.orderSystem hF).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ :
      (Place.orderSystem hE).ClassGroup) =
      (Place.orderSystem hE).divisorClass
        (Divisor.conorm K E (Finsupp.domCongr (Place.mapEquiv (fieldRangeEquiv ι)) D)) := by
  let eι := fieldRangeEquiv ι
  let hι : IsFunctionField K ι.fieldRange := hE.of_isAlgebraic_top
  have hD' : Divisor.degree (Finsupp.domCongr (Place.mapEquiv eι) D) = 0 := by
    rw [Place.mapEquiv_eq_equivOfRingEquiv, Divisor.degree_domCongr_equivOfRingEquiv, hD]
  have h1 : degreeZeroClassGroupEquivOfAlgEquiv hF hι eι
      ⟨(Place.orderSystem hF).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ =
      ⟨(Place.orderSystem hι).divisorClass (Finsupp.domCongr (Place.mapEquiv eι) D), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD'⟩ :=
    Subtype.ext (degreeZeroClassGroupEquivOfAlgEquiv_divisorClass hF hι eι D hD)
  change (PaperLib.FunctionField.conormDegreeZeroClassGroup hι hE
    (degreeZeroClassGroupEquivOfAlgEquiv hF hι eι _) : (Place.orderSystem hE).ClassGroup) = _
  rw [h1, PaperLib.FunctionField.coe_conormDegreeZeroClassGroup_apply,
    Divisor.conormClassGroup_divisorClass]

private theorem algHomNormPicZero_divisorClass {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (ι : F →ₐ[K] E) [FiniteDimensional ι.fieldRange E]
    (D' : Divisor K E) (hD' : Divisor.degree D' = 0) :
    (algHomNormPicZero hF hE ι
      ⟨(Place.orderSystem hE).divisorClass D', by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD'⟩ :
      (Place.orderSystem hF).ClassGroup) =
      (Place.orderSystem hF).divisorClass
        (Finsupp.domCongr (Place.mapEquiv (fieldRangeEquiv ι)).symm
          (Divisor.norm ι.fieldRange D')) := by
  let eι := fieldRangeEquiv ι
  let hι : IsFunctionField K ι.fieldRange := hE.of_isAlgebraic_top
  have hDn : Divisor.degree (Divisor.norm ι.fieldRange D') = 0 := by
    rw [Divisor.degree_norm, hD']
  have h1 : Divisor.normDegreeZeroClassGroup ι.fieldRange hι hE
      ⟨(Place.orderSystem hE).divisorClass D', by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD'⟩ =
      ⟨(Place.orderSystem hι).divisorClass (Divisor.norm ι.fieldRange D'), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hDn⟩ :=
    Subtype.ext (by
      rw [Divisor.coe_normDegreeZeroClassGroup_apply, Divisor.normClassGroup_divisorClass])
  change ((degreeZeroClassGroupEquivOfAlgEquiv hF hι eι).symm
    (Divisor.normDegreeZeroClassGroup ι.fieldRange hι hE _) :
      (Place.orderSystem hF).ClassGroup) = _
  rw [h1, degreeZeroClassGroupEquivOfAlgEquiv_symm_divisorClass hF hι eι _ hDn]

theorem spanPicZeroEnd_eq_comp {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (ι₁ ι₂ : F →ₐ[K] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E] :
    spanPicZeroEnd hF hE ι₁ ι₂ =
      (algHomNormPicZero hF hE ι₂).comp (algHomConormPicZero hF hE ι₁) := by
  rfl

theorem algHomConormPicZero_congr {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    {ι ι' : F →ₐ[K] E} [FiniteDimensional ι.fieldRange E] [FiniteDimensional ι'.fieldRange E]
    (h : ι = ι') :
    algHomConormPicZero hF hE ι = algHomConormPicZero hF hE ι' := by
  subst h; rfl

theorem algHomNormPicZero_congr {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    {ι ι' : F →ₐ[K] E} [FiniteDimensional ι.fieldRange E] [FiniteDimensional ι'.fieldRange E]
    (h : ι = ι') :
    algHomNormPicZero hF hE ι = algHomNormPicZero hF hE ι' := by
  subst h; rfl

theorem finiteDimensional_algEquiv_fieldRange_of_ne {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (e : F ≃ₐ[K] E) : FiniteDimensional e.toAlgHom.fieldRange E := by
  have htop : e.toAlgHom.fieldRange = ⊤ := by
    ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm z, e.apply_symm_apply z⟩⟩
  rw [htop]; exact Module.Finite.top_left E E

theorem algHomConormPicZero_algEquiv {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (e : F ≃ₐ[K] E) [FiniteDimensional e.toAlgHom.fieldRange E] :
    algHomConormPicZero hF hE e.toAlgHom =
      (degreeZeroClassGroupEquivOfAlgEquiv hF hE e).toAddMonoidHom := by
  have htop : e.toAlgHom.fieldRange = ⊤ := by
    ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm z, e.apply_symm_apply z⟩⟩
  let j : e.toAlgHom.fieldRange ≃ₐ[K] E :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  have he : (fieldRangeEquiv e.toAlgHom).trans j = e := by ext x; rfl
  refine AddMonoidHom.ext fun c ↦ ?_
  have hnat := conormDegreeZeroClassGroup_natural
    hE.of_isAlgebraic_top hE hE hE j AlgEquiv.refl (fun _ ↦ rfl)
    (degreeZeroClassGroupEquivOfAlgEquiv hF hE.of_isAlgebraic_top
      (fieldRangeEquiv e.toAlgHom) c)
  have hcon_self : ∀ y : (Divisor.degreeClass hE).ker,
      PaperLib.FunctionField.conormDegreeZeroClassGroup hE hE y = y := fun ⟨y, hy⟩ ↦ by
    obtain ⟨D, rfl⟩ := (Place.orderSystem hE).divisorClass_surjective y
    exact Subtype.ext (by
      rw [PaperLib.FunctionField.coe_conormDegreeZeroClassGroup_apply,
        Divisor.conormClassGroup_divisorClass, Divisor.conorm_self])
  rw [hcon_self, degreeZeroClassGroupEquivOfAlgEquiv_refl, AddEquiv.refl_apply] at hnat
  change PaperLib.FunctionField.conormDegreeZeroClassGroup (E := e.toAlgHom.fieldRange)
      hE.of_isAlgebraic_top hE
      (degreeZeroClassGroupEquivOfAlgEquiv hF hE.of_isAlgebraic_top
        (fieldRangeEquiv e.toAlgHom) c) =
    degreeZeroClassGroupEquivOfAlgEquiv hF hE e c
  rw [← hnat]
  have htrans := degreeZeroClassGroupEquivOfAlgEquiv_trans hF hE.of_isAlgebraic_top hE
    (fieldRangeEquiv e.toAlgHom) j
  rw [he] at htrans
  exact (congrArg (fun φ : (Divisor.degreeClass hF).ker ≃+ (Divisor.degreeClass hE).ker ↦ φ c)
    htrans).symm

theorem algHomNormPicZero_algEquiv {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (e : F ≃ₐ[K] E) [FiniteDimensional e.toAlgHom.fieldRange E] :
    algHomNormPicZero hF hE e.toAlgHom =
      (degreeZeroClassGroupEquivOfAlgEquiv hF hE e).symm.toAddMonoidHom := by
  have htop : e.toAlgHom.fieldRange = ⊤ := by
    ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm z, e.apply_symm_apply z⟩⟩
  let j : e.toAlgHom.fieldRange ≃ₐ[K] E :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  have he : (fieldRangeEquiv e.toAlgHom).trans j = e := by ext x; rfl
  refine AddMonoidHom.ext fun c ↦ ?_
  have hnat := normDegreeZeroClassGroup_natural
    hE.of_isAlgebraic_top hE hE hE j AlgEquiv.refl (fun _ ↦ rfl) c
  have hnorm_self : ∀ y : (Divisor.degreeClass hE).ker,
      Divisor.normDegreeZeroClassGroup E hE hE y = y := fun ⟨y, hy⟩ ↦ by
    obtain ⟨D, rfl⟩ := (Place.orderSystem hE).divisorClass_surjective y
    exact Subtype.ext (by
      rw [Divisor.coe_normDegreeZeroClassGroup_apply, Divisor.normClassGroup_divisorClass,
        Divisor.norm_self])
  rw [degreeZeroClassGroupEquivOfAlgEquiv_refl, AddEquiv.refl_apply, hnorm_self] at hnat
  have htrans := degreeZeroClassGroupEquivOfAlgEquiv_trans hF hE.of_isAlgebraic_top hE
    (fieldRangeEquiv e.toAlgHom) j
  rw [he] at htrans
  apply (degreeZeroClassGroupEquivOfAlgEquiv hF hE e).injective
  rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, htrans, AddEquiv.trans_apply]
  change degreeZeroClassGroupEquivOfAlgEquiv hE.of_isAlgebraic_top hE j
      (degreeZeroClassGroupEquivOfAlgEquiv hF hE.of_isAlgebraic_top
        (fieldRangeEquiv e.toAlgHom)
        ((degreeZeroClassGroupEquivOfAlgEquiv hF hE.of_isAlgebraic_top
          (fieldRangeEquiv e.toAlgHom)).symm
          (Divisor.normDegreeZeroClassGroup e.toAlgHom.fieldRange hE.of_isAlgebraic_top hE c))) = c
  rw [AddEquiv.apply_symm_apply, ← hnat]

@[simp]
theorem algHomConormPicZero_id {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hF : IsFunctionField K F) [FiniteDimensional (AlgHom.id K F).fieldRange F] :
    algHomConormPicZero hF hF (AlgHom.id K F) = AddMonoidHom.id _ := by
  let _ := finiteDimensional_algEquiv_fieldRange (AlgEquiv.refl : F ≃ₐ[K] F)
  have hid : AlgHom.id K F = (AlgEquiv.refl : F ≃ₐ[K] F).toAlgHom := rfl
  rw [algHomConormPicZero_congr hF hF hid, algHomConormPicZero_algEquiv,
    degreeZeroClassGroupEquivOfAlgEquiv_refl]
  rfl

@[simp]
theorem algHomNormPicZero_id {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hF : IsFunctionField K F) [FiniteDimensional (AlgHom.id K F).fieldRange F] :
    algHomNormPicZero hF hF (AlgHom.id K F) = AddMonoidHom.id _ := by
  let _ := finiteDimensional_algEquiv_fieldRange (AlgEquiv.refl : F ≃ₐ[K] F)
  have hid : AlgHom.id K F = (AlgEquiv.refl : F ≃ₐ[K] F).toAlgHom := rfl
  rw [algHomNormPicZero_congr hF hF hid, algHomNormPicZero_algEquiv,
    degreeZeroClassGroupEquivOfAlgEquiv_refl]
  rfl

private theorem comp_fieldRange_le {K F L E : Type*} [Field K] [Field F] [Field L] [Field E]
    [Algebra K F] [Algebra K L] [Algebra K E] (φ : F →ₐ[K] L) (ψ : L →ₐ[K] E) :
    (ψ.comp φ).fieldRange ≤ ψ.fieldRange := by
  rintro _ ⟨x, rfl⟩; exact ⟨φ x, rfl⟩

@[instance_reducible]
private noncomputable def compFieldRangeAlgebra {K F L E : Type*} [Field K] [Field F] [Field L]
    [Field E] [Algebra K F] [Algebra K L] [Algebra K E] (φ : F →ₐ[K] L) (ψ : L →ₐ[K] E) :
    Algebra (ψ.comp φ).fieldRange ψ.fieldRange :=
  (IntermediateField.inclusion (comp_fieldRange_le φ ψ)).toRingHom.toAlgebra

private noncomputable def compRangeEquiv {K F L E : Type*} [Field K] [Field F] [Field L] [Field E]
    [Algebra K F] [Algebra K L] [Algebra K E] (φ : F →ₐ[K] L) (ψ : L →ₐ[K] E) :
    φ.fieldRange ≃ₐ[K] (ψ.comp φ).fieldRange :=
  let eL : L ≃ₐ[K] ψ.fieldRange := AlgEquiv.ofInjectiveField ψ
  let hle := comp_fieldRange_le φ ψ
  { toFun := fun y ↦ ⟨ψ y.1, by obtain ⟨x, hx⟩ := y.2; exact ⟨x, congrArg ψ hx⟩⟩
    invFun := fun z ↦ ⟨eL.symm ⟨z.1, hle z.2⟩, by
      obtain ⟨x, hx⟩ := z.2
      refine ⟨x, ?_⟩
      apply eL.injective
      rw [AlgEquiv.apply_symm_apply]
      exact Subtype.ext hx⟩
    left_inv := fun y ↦ Subtype.ext (by
      apply eL.injective; rw [AlgEquiv.apply_symm_apply]; rfl)
    right_inv := fun z ↦ Subtype.ext (by
      change (eL (eL.symm ⟨z.1, hle z.2⟩) : E) = z.1; rw [AlgEquiv.apply_symm_apply])
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul ψ _ _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add ψ _ _)
    commutes' := fun c ↦ Subtype.ext (ψ.commutes c) }

/-- Composition of two finite `K`-algebra homomorphisms of fields has finite-dimensional range. -/
theorem finiteDimensional_comp_fieldRange {K F L E : Type*} [Field K] [Field F] [Field L] [Field E]
    [Algebra K F] [Algebra K L] [Algebra K E] (φ : F →ₐ[K] L) (ψ : L →ₐ[K] E)
    [FiniteDimensional φ.fieldRange L] [FiniteDimensional ψ.fieldRange E] :
    FiniteDimensional (ψ.comp φ).fieldRange E := by
  let _ := compFieldRangeAlgebra φ ψ
  have _ : IsScalarTower (ψ.comp φ).fieldRange ψ.fieldRange E :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eL : L ≃ₐ[K] ψ.fieldRange := AlgEquiv.ofInjectiveField ψ
  let eF := compRangeEquiv φ ψ
  have hfd_mid : FiniteDimensional (ψ.comp φ).fieldRange ψ.fieldRange := by
    let b := Module.finBasis φ.fieldRange L
    let v : Fin (Module.finrank φ.fieldRange L) → ψ.fieldRange := fun i ↦ eL (b i)
    have hspan : Submodule.span (ψ.comp φ).fieldRange (Set.range v) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : eL.symm z = ∑ i, b.repr (eL.symm z) i • b i := (b.sum_repr (eL.symm z)).symm
      have hz' : z = ∑ i, eF (b.repr (eL.symm z) i) • v i := by
        have h := congrArg eL hz
        rw [AlgEquiv.apply_symm_apply, map_sum] at h
        refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        apply Subtype.ext
        change ψ ((b.repr (eL.symm z) i : L) * b i) = ψ (b.repr (eL.symm z) i : L) * ψ (b i)
        rw [map_mul]
      rw [hz']
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have _ : FiniteDimensional (ψ.comp φ).fieldRange
        (⊤ : Submodule (ψ.comp φ).fieldRange ψ.fieldRange) :=
      Module.Finite.iff_fg.mpr (hspan ▸ Submodule.fg_span (Set.finite_range v))
    exact (Submodule.topEquiv (R := (ψ.comp φ).fieldRange) (M := ψ.fieldRange)).finiteDimensional
  exact Module.Finite.trans ψ.fieldRange E

/-- Contravariant functoriality of `algHomConormPicZero`: `(ψ ∘ φ)^* = ψ^* ∘ φ^*`. -/
theorem algHomConormPicZero_comp {K F L E : Type*} [Field K] [Field F] [Field L] [Field E]
    [Algebra K F] [Algebra K L] [Algebra K E] (hF : IsFunctionField K F)
    (hL : IsFunctionField K L) (hE : IsFunctionField K E)
    (φ : F →ₐ[K] L) (ψ : L →ₐ[K] E)
    [FiniteDimensional φ.fieldRange L] [FiniteDimensional ψ.fieldRange E]
    [FiniteDimensional (ψ.comp φ).fieldRange E] :
    algHomConormPicZero hF hE (ψ.comp φ) =
      (algHomConormPicZero hL hE ψ).comp (algHomConormPicZero hF hL φ) := by
  let _ := compFieldRangeAlgebra φ ψ
  have _ : IsScalarTower (ψ.comp φ).fieldRange ψ.fieldRange E :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K (ψ.comp φ).fieldRange ψ.fieldRange :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional (ψ.comp φ).fieldRange ψ.fieldRange :=
    FiniteDimensional.left (ψ.comp φ).fieldRange ψ.fieldRange E
  let eL : L ≃ₐ[K] ψ.fieldRange := fieldRangeEquiv ψ
  let eF := compRangeEquiv φ ψ
  have hcomm : ∀ y : φ.fieldRange, eL (algebraMap φ.fieldRange L y) =
      algebraMap (ψ.comp φ).fieldRange ψ.fieldRange (eF y) := fun _ ↦ Subtype.ext rfl
  have hcomp_eq : (fieldRangeEquiv φ).trans eF = fieldRangeEquiv (ψ.comp φ) := by ext x; rfl
  let hS₁ : IsFunctionField K (ψ.comp φ).fieldRange := hE.of_isAlgebraic_top
  let hS₂ : IsFunctionField K ψ.fieldRange := hE.of_isAlgebraic_top
  have htower : ∀ c : (Divisor.degreeClass hS₁).ker,
      PaperLib.FunctionField.conormDegreeZeroClassGroup (E := ψ.fieldRange) hS₂ hE
          (PaperLib.FunctionField.conormDegreeZeroClassGroup
            (E := (ψ.comp φ).fieldRange) (F := ψ.fieldRange) hS₁ hS₂ c) =
        PaperLib.FunctionField.conormDegreeZeroClassGroup
          (E := (ψ.comp φ).fieldRange) hS₁ hE c := fun ⟨c, hc⟩ ↦ by
    obtain ⟨D, rfl⟩ := (Place.orderSystem hS₁).divisorClass_surjective c
    exact Subtype.ext (by
      rw [PaperLib.FunctionField.coe_conormDegreeZeroClassGroup_apply,
        PaperLib.FunctionField.coe_conormDegreeZeroClassGroup_apply,
        PaperLib.FunctionField.coe_conormDegreeZeroClassGroup_apply,
        Divisor.conormClassGroup_divisorClass, Divisor.conormClassGroup_divisorClass,
        Divisor.conormClassGroup_divisorClass, Divisor.conorm_conorm K K ψ.fieldRange E D])
  refine AddMonoidHom.ext fun c ↦ ?_
  change PaperLib.FunctionField.conormDegreeZeroClassGroup hS₁ hE
      (degreeZeroClassGroupEquivOfAlgEquiv hF hS₁ (fieldRangeEquiv (ψ.comp φ)) c) =
    PaperLib.FunctionField.conormDegreeZeroClassGroup hS₂ hE
      (degreeZeroClassGroupEquivOfAlgEquiv hL hS₂ eL
        (PaperLib.FunctionField.conormDegreeZeroClassGroup hL.of_isAlgebraic_top hL
          (degreeZeroClassGroupEquivOfAlgEquiv hF hL.of_isAlgebraic_top
            (fieldRangeEquiv φ) c)))
  rw [← conormDegreeZeroClassGroup_natural hL.of_isAlgebraic_top hS₁ hL hS₂ eF eL hcomm, htower]
  congr 1
  rw [← hcomp_eq, degreeZeroClassGroupEquivOfAlgEquiv_trans]
  rfl

/-- Covariant functoriality of `algHomNormPicZero`: `(ψ ∘ φ)_* = φ_* ∘ ψ_*`. -/
theorem algHomNormPicZero_comp {K F L E : Type*} [Field K] [Field F] [Field L] [Field E]
    [Algebra K F] [Algebra K L] [Algebra K E] (hF : IsFunctionField K F)
    (hL : IsFunctionField K L) (hE : IsFunctionField K E)
    (φ : F →ₐ[K] L) (ψ : L →ₐ[K] E)
    [FiniteDimensional φ.fieldRange L] [FiniteDimensional ψ.fieldRange E]
    [FiniteDimensional (ψ.comp φ).fieldRange E] :
    algHomNormPicZero hF hE (ψ.comp φ) =
      (algHomNormPicZero hF hL φ).comp (algHomNormPicZero hL hE ψ) := by
  let _ := compFieldRangeAlgebra φ ψ
  have _ : IsScalarTower (ψ.comp φ).fieldRange ψ.fieldRange E :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K (ψ.comp φ).fieldRange ψ.fieldRange :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional (ψ.comp φ).fieldRange ψ.fieldRange :=
    FiniteDimensional.left (ψ.comp φ).fieldRange ψ.fieldRange E
  let eL : L ≃ₐ[K] ψ.fieldRange := fieldRangeEquiv ψ
  let eF := compRangeEquiv φ ψ
  have hcomm : ∀ y : φ.fieldRange, eL (algebraMap φ.fieldRange L y) =
      algebraMap (ψ.comp φ).fieldRange ψ.fieldRange (eF y) := fun _ ↦ Subtype.ext rfl
  have hcomp_eq : (fieldRangeEquiv φ).trans eF = fieldRangeEquiv (ψ.comp φ) := by ext x; rfl
  let hS₁ : IsFunctionField K (ψ.comp φ).fieldRange := hE.of_isAlgebraic_top
  let hS₂ : IsFunctionField K ψ.fieldRange := hE.of_isAlgebraic_top
  have htower : ∀ c : (Divisor.degreeClass hE).ker,
      Divisor.normDegreeZeroClassGroup (ψ.comp φ).fieldRange hS₁ hS₂
          (Divisor.normDegreeZeroClassGroup ψ.fieldRange hS₂ hE c) =
        Divisor.normDegreeZeroClassGroup (ψ.comp φ).fieldRange hS₁ hE c :=
    fun ⟨c, hc⟩ ↦ by
      obtain ⟨D, rfl⟩ := (Place.orderSystem hE).divisorClass_surjective c
      exact Subtype.ext (by
        rw [Divisor.coe_normDegreeZeroClassGroup_apply,
          Divisor.coe_normDegreeZeroClassGroup_apply,
          Divisor.coe_normDegreeZeroClassGroup_apply,
          Divisor.normClassGroup_divisorClass, Divisor.normClassGroup_divisorClass,
          Divisor.normClassGroup_divisorClass, Divisor.norm_norm])
  refine AddMonoidHom.ext fun c ↦ ?_
  apply (degreeZeroClassGroupEquivOfAlgEquiv hF hS₁ (fieldRangeEquiv (ψ.comp φ))).injective
  change degreeZeroClassGroupEquivOfAlgEquiv hF hS₁ (fieldRangeEquiv (ψ.comp φ))
      ((degreeZeroClassGroupEquivOfAlgEquiv hF hS₁ (fieldRangeEquiv (ψ.comp φ))).symm
        (Divisor.normDegreeZeroClassGroup (ψ.comp φ).fieldRange hS₁ hE c)) =
    degreeZeroClassGroupEquivOfAlgEquiv hF hS₁ (fieldRangeEquiv (ψ.comp φ))
      ((degreeZeroClassGroupEquivOfAlgEquiv hF hL.of_isAlgebraic_top (fieldRangeEquiv φ)).symm
        (Divisor.normDegreeZeroClassGroup φ.fieldRange hL.of_isAlgebraic_top hL
          ((degreeZeroClassGroupEquivOfAlgEquiv hL hS₂ eL).symm
            (Divisor.normDegreeZeroClassGroup ψ.fieldRange hS₂ hE c))))
  rw [AddEquiv.apply_symm_apply, ← hcomp_eq,
    degreeZeroClassGroupEquivOfAlgEquiv_trans hF hL.of_isAlgebraic_top hS₁ (fieldRangeEquiv φ) eF,
    AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    ← normDegreeZeroClassGroup_natural hL.of_isAlgebraic_top hS₁ hL hS₂ eF eL hcomm,
    AddEquiv.apply_symm_apply, htower]

end SpanFunctoriality

/-! ### 2. Geometric Base Change and Universal Frobenius Commutativity -/

section FrobeniusCommutativity

universe u v

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- Geometric base change `Frac(F ⊗[k] k̄) →ₐ[k̄] Frac(E ⊗[k] k̄)` of a `k`-algebra homomorphism
`ι : F →ₐ[k] E` between algebraic function fields with exact constant field `k` over a perfect
field `k`. -/
noncomputable def geomBaseChangeAlgHom {k : Type u} {F E : Type v} [Field k] [PerfectField k]
    [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F)
    (hE : IsFunctionField k E) (hexE : IsIntegrallyClosedIn k E)
    (ι : F →ₐ[k] E) :
    GeomFunctionField k F hF hexF →ₐ[AlgebraicClosure k] GeomFunctionField k E hE hexE := by
  let jF := RingEquiv.ofBijective
    (algebraMap (F ⊗[k] AlgebraicClosure k) (GeomFunctionField k F hF hexF))
    (algebraMap_tensor_geomFunctionField_bijective hF hexF)
  let jE := RingEquiv.ofBijective
    (algebraMap (E ⊗[k] AlgebraicClosure k) (GeomFunctionField k E hE hexE))
    (algebraMap_tensor_geomFunctionField_bijective hE hexE)
  let ιT : (F ⊗[k] AlgebraicClosure k) →+* (E ⊗[k] AlgebraicClosure k) :=
    (Algebra.TensorProduct.map ι (AlgHom.id k (AlgebraicClosure k))).toRingHom
  refine { jE.toRingHom.comp (ιT.comp jF.symm.toRingHom) with commutes' := fun c ↦ ?_ }
  have hcF : algebraMap (AlgebraicClosure k) (GeomFunctionField k F hF hexF) c = jF (1 ⊗ₜ[k] c) :=
    IsScalarTower.algebraMap_apply (AlgebraicClosure k) (F ⊗[k] AlgebraicClosure k)
      (GeomFunctionField k F hF hexF) c
  have hcE : algebraMap (AlgebraicClosure k) (GeomFunctionField k E hE hexE) c = jE (1 ⊗ₜ[k] c) :=
    IsScalarTower.algebraMap_apply (AlgebraicClosure k) (E ⊗[k] AlgebraicClosure k)
      (GeomFunctionField k E hE hexE) c
  rw [hcF, hcE]
  change jE (ιT (jF.symm (jF (1 ⊗ₜ[k] c)))) = jE (1 ⊗ₜ[k] c)
  rw [RingEquiv.symm_apply_apply]
  change jE (ι 1 ⊗ₜ[k] c) = jE (1 ⊗ₜ[k] c)
  rw [map_one]

@[simp]
theorem geomBaseChangeAlgHom_apply_tensor {k : Type u} {F E : Type v} [Field k] [PerfectField k]
    [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F)
    (hE : IsFunctionField k E) (hexE : IsIntegrallyClosedIn k E)
    (ι : F →ₐ[k] E) (a : F) (c : AlgebraicClosure k) :
    geomBaseChangeAlgHom hF hexF hE hexE ι
        (algebraMap (F ⊗[k] AlgebraicClosure k) (GeomFunctionField k F hF hexF) (a ⊗ₜ[k] c)) =
      algebraMap (E ⊗[k] AlgebraicClosure k) (GeomFunctionField k E hE hexE) (ι a ⊗ₜ[k] c) := by
  let jF := RingEquiv.ofBijective
    (algebraMap (F ⊗[k] AlgebraicClosure k) (GeomFunctionField k F hF hexF))
    (algebraMap_tensor_geomFunctionField_bijective hF hexF)
  change algebraMap (E ⊗[k] AlgebraicClosure k) (GeomFunctionField k E hE hexE)
      ((Algebra.TensorProduct.map ι (AlgHom.id k (AlgebraicClosure k)))
        (jF.symm (jF (a ⊗ₜ[k] c)))) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

@[simp]
theorem geomBaseChangeAlgHom_id {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F) :
    geomBaseChangeAlgHom hF hexF hF hexF (AlgHom.id k F) =
      AlgHom.id (AlgebraicClosure k) (GeomFunctionField k F hF hexF) := by
  ext z
  obtain ⟨t, rfl⟩ := (algebraMap_tensor_geomFunctionField_bijective hF hexF).2 z
  refine TensorProduct.inductionOn t
    (fun a c ↦ geomBaseChangeAlgHom_apply_tensor hF hexF hF hexF (AlgHom.id k F) a c)
    (fun x y hx hy ↦ by simp [map_add, hx, hy])

theorem geomBaseChangeAlgHom_comp {k : Type u} {F L E : Type v} [Field k] [PerfectField k]
    [Field F] [Field L] [Field E] [Algebra k F] [Algebra k L] [Algebra k E]
    (hF : IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F)
    (hL : IsFunctionField k L) (hexL : IsIntegrallyClosedIn k L)
    (hE : IsFunctionField k E) (hexE : IsIntegrallyClosedIn k E)
    (φ : F →ₐ[k] L) (ψ : L →ₐ[k] E) :
    geomBaseChangeAlgHom hF hexF hE hexE (ψ.comp φ) =
      (geomBaseChangeAlgHom hL hexL hE hexE ψ).comp
        (geomBaseChangeAlgHom hF hexF hL hexL φ) := by
  ext z
  obtain ⟨t, rfl⟩ := (algebraMap_tensor_geomFunctionField_bijective hF hexF).2 z
  refine TensorProduct.inductionOn t
    (fun a c ↦ by
      rw [AlgHom.comp_apply, geomBaseChangeAlgHom_apply_tensor, geomBaseChangeAlgHom_apply_tensor,
        geomBaseChangeAlgHom_apply_tensor, AlgHom.comp_apply])
    (fun x y hx hy ↦ by simp [map_add, hx, hy])

theorem geomBaseChangeAlgHom_algEquiv {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (σ : F ≃ₐ[k] F) :
    geomBaseChangeAlgHom hF hex hF hex σ.toAlgHom = (geomBaseChangeAut hF hex σ).toAlgHom := by
  ext z
  obtain ⟨t, rfl⟩ := (algebraMap_tensor_geomFunctionField_bijective hF hex).2 z
  let j := RingEquiv.ofBijective
    (algebraMap (F ⊗[k] AlgebraicClosure k) (GeomFunctionField k F hF hex))
    (algebraMap_tensor_geomFunctionField_bijective hF hex)
  refine TensorProduct.inductionOn t (fun a c ↦ ?_) (fun x y hx hy ↦ by simp [map_add, hx, hy])
  rw [geomBaseChangeAlgHom_apply_tensor]
  change j (σ a ⊗ₜ[k] c) =
    j ((Algebra.TensorProduct.congr σ
      (AlgEquiv.refl : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
        (j.symm (j (a ⊗ₜ[k] c))))
  rw [RingEquiv.symm_apply_apply]
  rfl

/-- If `E / ι(F)` is finite-dimensional over a perfect field `k`, then its geometric base change
`GeomFunctionField k E / (geomBaseChangeAlgHom ι)(GeomFunctionField k F)` is finite-dimensional. -/
theorem finiteDimensional_geomBaseChangeAlgHom_fieldRange {k : Type u} {F E : Type v}
    [Field k] [PerfectField k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F)
    (hE : IsFunctionField k E) (hexE : IsIntegrallyClosedIn k E)
    (ι : F →ₐ[k] E) [FiniteDimensional ι.fieldRange E] :
    FiniteDimensional (geomBaseChangeAlgHom hF hexF hE hexE ι).fieldRange
      (GeomFunctionField k E hE hexE) := by
  let ιbar := geomBaseChangeAlgHom hF hexF hE hexE ι
  let jF := algebraMap (F ⊗[k] AlgebraicClosure k) (GeomFunctionField k F hF hexF)
  let jE := algebraMap (E ⊗[k] AlgebraicClosure k) (GeomFunctionField k E hE hexE)
  let b := Module.finBasis ι.fieldRange E
  let v : Fin (Module.finrank ι.fieldRange E) → GeomFunctionField k E hE hexE :=
    fun i ↦ jE (b i ⊗ₜ[k] 1)
  have hspan : Submodule.span ιbar.fieldRange (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨t, rfl⟩ := (algebraMap_tensor_geomFunctionField_bijective hE hexE).2 z
    refine TensorProduct.inductionOn t (fun e c ↦ ?_)
      (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    have he : e = ∑ i, (b.repr e i : E) * b i := (b.sum_repr e).symm
    have ht : jE (e ⊗ₜ[k] c) = ∑ i,
        (⟨ιbar (jF ((AlgEquiv.ofInjectiveField ι : F ≃ₐ[k] ι.fieldRange).symm (b.repr e i) ⊗ₜ[k]
          c)), ⟨_, rfl⟩⟩ : ιbar.fieldRange) • v i := by
      conv_lhs => rw [he]
      rw [TensorProduct.sum_tmul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hι : ι ((AlgEquiv.ofInjectiveField ι : F ≃ₐ[k] ι.fieldRange).symm (b.repr e i)) =
          (b.repr e i : E) :=
        congrArg Subtype.val
          ((AlgEquiv.ofInjectiveField ι : F ≃ₐ[k] ι.fieldRange).apply_symm_apply (b.repr e i))
      change jE (((b.repr e i : E) * b i) ⊗ₜ[k] c) =
        ιbar (jF ((AlgEquiv.ofInjectiveField ι : F ≃ₐ[k] ι.fieldRange).symm (b.repr e i) ⊗ₜ[k] c)) *
          jE (b i ⊗ₜ[k] 1)
      rw [geomBaseChangeAlgHom_apply_tensor, hι, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [ht]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have _ : FiniteDimensional ιbar.fieldRange (⊤ : Submodule ιbar.fieldRange _) :=
    Module.Finite.iff_fg.mpr (hspan ▸ Submodule.fg_span (Set.finite_range v))
  exact (Submodule.topEquiv
    (R := ιbar.fieldRange) (M := GeomFunctionField k E hE hexE)).finiteDimensional

/-- Geometric base-change correspondence `baseChangeSpanCorr hF hexF hE hexE ι₁ ι₂ : CorrZero`
attached to any finite function-field span `(E, ι₁, ι₂)` defined over a perfect field `k`. -/
noncomputable def baseChangeSpanCorr {k : Type u} {F E : Type v} [Field k] [PerfectField k]
    [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F)
    (hE : IsFunctionField k E) (hexE : IsIntegrallyClosedIn k E)
    (ι₁ ι₂ : F →ₐ[k] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E] :
    CorrZero hF hexF :=
  let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hexF hE hexE ι₁
  let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hexF hE hexE ι₂
  mkSpanCorr hF hexF (isFunctionField_geomFunctionField hE hexE)
    (geomBaseChangeAlgHom hF hexF hE hexE ι₁)
    (geomBaseChangeAlgHom hF hexF hE hexE ι₂)

theorem autCorr_eq_baseChangeSpanCorr {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (σ : F ≃ₐ[k] F) :
    let _ := finiteDimensional_algEquiv_fieldRange σ
    let _ := finiteDimensional_id_fieldRange k F
    autCorr hF hex σ = baseChangeSpanCorr hF hex hF hex σ.toAlgHom (AlgHom.id k F) := by
  let _ := finiteDimensional_algEquiv_fieldRange σ
  let _ := finiteDimensional_id_fieldRange k F
  let _ := finiteDimensional_algEquiv_fieldRange (geomBaseChangeAut hF hex σ)
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure k) (GeomFunctionField k F hF hex)
  let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hex hF hex σ.toAlgHom
  let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hex hF hex (AlgHom.id k F)
  apply corrZeroToEnd_injective hF hex
  change spanPicZeroEnd (isFunctionField_geomFunctionField hF hex)
      (isFunctionField_geomFunctionField hF hex)
      (geomBaseChangeAut hF hex σ).toAlgHom (AlgHom.id _ _) =
    spanPicZeroEnd (isFunctionField_geomFunctionField hF hex)
      (isFunctionField_geomFunctionField hF hex)
      (geomBaseChangeAlgHom hF hex hF hex σ.toAlgHom)
      (geomBaseChangeAlgHom hF hex hF hex (AlgHom.id k F))
  rw [spanPicZeroEnd_eq_comp, spanPicZeroEnd_eq_comp,
    algHomConormPicZero_congr _ _ (geomBaseChangeAlgHom_algEquiv hF hex σ).symm,
    algHomNormPicZero_congr _ _ (geomBaseChangeAlgHom_id hF hex).symm]

/-- Over an algebraically closed constant field `K`, every place of a function field `F / K`
has degree `1`. -/
theorem place_degree_eq_one_of_isAlgClosed {K F : Type*} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] (hF : IsFunctionField K F) (P : Place K F) : P.degree = 1 := by
  have _ : FiniteDimensional K P.ResidueField := P.finiteDimensional_residueField hF
  rw [Place.degree_eq_finrank]
  have hsurj : Function.Surjective (algebraMap K P.ResidueField) := fun x ↦ by
    have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (minpoly K x) (ne_of_gt (minpoly.degree_pos hint))
    have hdvd : Polynomial.X - Polynomial.C a ∣ minpoly K x := Polynomial.dvd_iff_isRoot.mpr ha
    have hnotu : ¬ IsUnit (Polynomial.X - Polynomial.C a) := fun hu ↦ by
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp at hdeg
    obtain ⟨q, hq⟩ := hdvd
    have hqu : IsUnit q := (minpoly.irreducible hint).isUnit_or_isUnit hq |>.resolve_left hnotu
    have hassoc : Associated (Polynomial.X - Polynomial.C a) (minpoly K x) :=
      ⟨hqu.unit, by rw [IsUnit.unit_spec, ← hq]⟩
    have heq : minpoly K x = Polynomial.X - Polynomial.C a :=
      (Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C a) (minpoly.monic hint)
        hassoc).symm
    have h0 := minpoly.aeval K x
    rw [heq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
    exact ⟨a, h0.symm⟩
  exact ((AlgEquiv.ofBijective (Algebra.ofId K P.ResidueField)
    ⟨(algebraMap K P.ResidueField).injective, hsurj⟩).toLinearEquiv.finrank_eq.symm.trans
    (Module.finrank_self K))

/-- Over an algebraically closed constant field `K`, every place of an algebraic extension `E / F`
of function fields has relative residue degree `1`. -/
theorem relativeDegree_eq_one_of_isAlgClosed {K F E : Type*} [Field K] [IsAlgClosed K] [Field F]
    [Field E] [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [Algebra.IsIntegral F E] (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (Q : Place K E) : Place.relativeDegree K F Q = 1 := by
  have h := Place.degree_eq_degree_restrict_mul_relativeDegree K F Q
  rw [place_degree_eq_one_of_isAlgClosed hE Q,
    place_degree_eq_one_of_isAlgClosed hF (Q.restrict K F), one_mul] at h
  exact h.symm

private theorem mem_integers_iff_pow_mem_integers {K L : Type*} [Field K] [Field L] [Algebra K L]
    (P : Place K L) {x : L} {m : ℕ} (hm : m ≠ 0) :
    x ∈ P.integers ↔ x ^ m ∈ P.integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.mem_integers_iff_ord_nonneg, Place.ord_pow]
  have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
  exact ⟨fun hx ↦ mul_nonneg hm_pos.le hx, fun hx ↦ nonneg_of_mul_nonneg_right hx hm_pos⟩

/-- Over an algebraically closed constant field `K`, if two finite purely inseparable endomorphisms
`φF` and `φE` of equal degree commute with a finite `K`-algebra hom `ι : F →ₐ[K] E`, then
`conorm(φF) ∘ norm(ι) = norm(ι) ∘ conorm(φE)` on `Cl⁰`. -/
theorem algHomConormPicZero_comp_algHomNormPicZero_of_isPurelyInseparable
    {K F E : Type*} [Field K] [IsAlgClosed K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (ι : F →ₐ[K] E) [FiniteDimensional ι.fieldRange E]
    (φF : F →ₐ[K] F) [FiniteDimensional φF.fieldRange F] [IsPurelyInseparable φF.fieldRange F]
    (φE : E →ₐ[K] E) [FiniteDimensional φE.fieldRange E] [IsPurelyInseparable φE.fieldRange E]
    (hdeg : Module.finrank φF.fieldRange F = Module.finrank φE.fieldRange E)
    (hcomm : φE.comp ι = ι.comp φF) :
    (algHomConormPicZero hF hF φF).comp (algHomNormPicZero hF hE ι) =
      (algHomNormPicZero hF hE ι).comp (algHomConormPicZero hE hE φE) := by
  let eι := fieldRangeEquiv ι
  let eφF := fieldRangeEquiv φF
  let eφE := fieldRangeEquiv φE
  let hι : IsFunctionField K ι.fieldRange := hE.of_isAlgebraic_top
  let hφF : IsFunctionField K φF.fieldRange := hF.of_isAlgebraic_top
  let hφE : IsFunctionField K φE.fieldRange := hE.of_isAlgebraic_top
  let resF : Place K F ≃ Place K φF.fieldRange :=
    Equiv.ofBijective (fun P ↦ P.restrict K φF.fieldRange)
      (Place.restrict_bijective_of_isPurelyInseparable K φF.fieldRange hF)
  let resE : Place K E ≃ Place K φE.fieldRange :=
    Equiv.ofBijective (fun Q ↦ Q.restrict K φE.fieldRange)
      (Place.restrict_bijective_of_isPurelyInseparable K φE.fieldRange hE)
  let frobF : Place K F → Place K F := fun P ↦ resF.symm (P.map eφF)
  let frobE : Place K E → Place K E := fun Q ↦ resE.symm (Q.map eφE)
  let down : Place K E → Place K F := fun Q ↦ (Q.restrict K ι.fieldRange).map eι.symm
  have hdown_mem (Q : Place K E) (x : F) : x ∈ (down Q).integers ↔ ι x ∈ Q.integers := by
    rw [Place.mem_integers_map_iff, AlgEquiv.symm_symm, Place.mem_integers_restrict_iff]; rfl
  have hfrobF_mem (P : Place K F) (x : F) : φF x ∈ (frobF P).integers ↔ x ∈ P.integers := by
    have hres : (frobF P).restrict K φF.fieldRange = P.map eφF := resF.apply_symm_apply _
    change algebraMap φF.fieldRange F (eφF x) ∈ (frobF P).integers ↔ x ∈ P.integers
    rw [← Place.mem_integers_restrict_iff (k := K) (F := φF.fieldRange), hres,
      Place.mem_integers_map_iff, AlgEquiv.symm_apply_apply]
  have hfrobE_mem (Q : Place K E) (y : E) : φE y ∈ (frobE Q).integers ↔ y ∈ Q.integers := by
    have hres : (frobE Q).restrict K φE.fieldRange = Q.map eφE := resE.apply_symm_apply _
    change algebraMap φE.fieldRange E (eφE y) ∈ (frobE Q).integers ↔ y ∈ Q.integers
    rw [← Place.mem_integers_restrict_iff (k := K) (F := φE.fieldRange), hres,
      Place.mem_integers_map_iff, AlgEquiv.symm_apply_apply]
  have hplace_comm (Q : Place K E) : down (frobE Q) = frobF (down Q) := by
    refine Place.eq_of_integers_le fun x hx ↦ ?_
    let q := ringExpChar φF.fieldRange
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem φF.fieldRange q x
    obtain ⟨y, hy⟩ : ∃ y : F, φF y = x ^ (q ^ n) := by
      obtain ⟨y, hy⟩ := a.2; exact ⟨y, hy.trans ha⟩
    have hm : q ^ n ≠ 0 := pow_ne_zero n (expChar_pos φF.fieldRange q).ne'
    have hcomm_y : φE (ι y) = ι (φF y) := AlgHom.congr_fun hcomm y
    rw [mem_integers_iff_pow_mem_integers (down (frobE Q)) hm, ← hy, hdown_mem, ← hcomm_y,
      hfrobE_mem, ← hdown_mem, ← hfrobF_mem, hy,
      ← mem_integers_iff_pow_mem_integers (frobF (down Q)) hm] at hx
    exact hx
  have hramF (P : Place K F) :
      Place.ramificationIdx φF.fieldRange P = Module.finrank φF.fieldRange F := by
    have h := Place.ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable
      K φF.fieldRange hφF P
    rwa [relativeDegree_eq_one_of_isAlgClosed hφF hF P, mul_one] at h
  have hramE (Q : Place K E) :
      Place.ramificationIdx φE.fieldRange Q = Module.finrank φE.fieldRange E := by
    have h := Place.ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable
      K φE.fieldRange hφE Q
    rwa [relativeDegree_eq_one_of_isAlgClosed hφE hE Q, mul_one] at h
  have hconF (P : Place K F) :
      Divisor.conorm K F (Finsupp.domCongr (Place.mapEquiv eφF) (WeilDivisor.ofPoint P)) =
        (Module.finrank φF.fieldRange F : ℤ) • WeilDivisor.ofPoint (frobF P) := by
    refine WeilDivisor.ext fun R ↦ ?_
    rw [Divisor.coeff_conorm, WeilDivisor.domCongr_ofPoint, Place.mapEquiv_apply, hramF R,
      WeilDivisor.coeff_zsmul]
    by_cases hR : R = frobF P
    · subst hR
      have hres : (frobF P).restrict K φF.fieldRange = P.map eφF := resF.apply_symm_apply _
      rw [hres, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self]
    · have hne : R.restrict K φF.fieldRange ≠ P.map eφF := fun hEq ↦
        hR (resF.injective (hEq.trans (resF.apply_symm_apply _).symm))
      rw [WeilDivisor.coeff_ofPoint_of_ne hne, WeilDivisor.coeff_ofPoint_of_ne hR]
  have hconE (Q : Place K E) :
      Divisor.conorm K E (Finsupp.domCongr (Place.mapEquiv eφE) (WeilDivisor.ofPoint Q)) =
        (Module.finrank φE.fieldRange E : ℤ) • WeilDivisor.ofPoint (frobE Q) := by
    refine WeilDivisor.ext fun R ↦ ?_
    rw [Divisor.coeff_conorm, WeilDivisor.domCongr_ofPoint, Place.mapEquiv_apply, hramE R,
      WeilDivisor.coeff_zsmul]
    by_cases hR : R = frobE Q
    · subst hR
      have hres : (frobE Q).restrict K φE.fieldRange = Q.map eφE := resE.apply_symm_apply _
      rw [hres, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self]
    · have hne : R.restrict K φE.fieldRange ≠ Q.map eφE := fun hEq ↦
        hR (resE.injective (hEq.trans (resE.apply_symm_apply _).symm))
      rw [WeilDivisor.coeff_ofPoint_of_ne hne, WeilDivisor.coeff_ofPoint_of_ne hR]
  have hnormι (Q : Place K E) :
      Finsupp.domCongr (Place.mapEquiv eι).symm
          (Divisor.norm ι.fieldRange (WeilDivisor.ofPoint Q)) =
        WeilDivisor.ofPoint (down Q) := by
    rw [Divisor.norm_ofPoint, relativeDegree_eq_one_of_isAlgClosed hι hE Q, Nat.cast_one, one_zsmul,
      WeilDivisor.domCongr_ofPoint, Place.mapEquiv_symm_apply]
  have hdiv (D' : Divisor K E) :
      Divisor.conorm K F (Finsupp.domCongr (Place.mapEquiv eφF)
        (Finsupp.domCongr (Place.mapEquiv eι).symm (Divisor.norm ι.fieldRange D'))) =
      Finsupp.domCongr (Place.mapEquiv eι).symm (Divisor.norm ι.fieldRange
        (Divisor.conorm K E (Finsupp.domCongr (Place.mapEquiv eφE) D'))) := by
    induction D' using Finsupp.induction_linear with
    | zero => simp
    | add D₁ D₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | single Q n =>
      rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
        map_zsmul, map_zsmul, map_zsmul, map_zsmul, hnormι, hconF, hconE, map_zsmul, map_zsmul,
        hnormι, hplace_comm, hdeg]
  refine AddMonoidHom.ext fun ⟨c, hc⟩ ↦ Subtype.ext ?_
  obtain ⟨D', rfl⟩ := (Place.orderSystem hE).divisorClass_surjective c
  have hD' : Divisor.degree D' = 0 := by
    rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
  have hDdown : Divisor.degree (Finsupp.domCongr (Place.mapEquiv eι).symm
      (Divisor.norm ι.fieldRange D')) = 0 := by
    have hsymm : (Place.mapEquiv eι).symm = Place.mapEquiv eι.symm :=
      Equiv.ext fun P ↦ by rw [Place.mapEquiv_symm_apply, Place.mapEquiv_apply]
    rw [hsymm, Place.mapEquiv_eq_equivOfRingEquiv, Divisor.degree_domCongr_equivOfRingEquiv,
      Divisor.degree_norm, hD']
  have hDconE : Divisor.degree (Divisor.conorm K E
      (Finsupp.domCongr (Place.mapEquiv eφE) D')) = 0 := by
    rw [Divisor.degree_conorm_of_finrank_eq_one K E hφE (Module.finrank_self K),
      Place.mapEquiv_eq_equivOfRingEquiv, Divisor.degree_domCongr_equivOfRingEquiv, hD', mul_zero]
  have hlhs_norm : algHomNormPicZero hF hE ι
      ⟨(Place.orderSystem hE).divisorClass D', hc⟩ =
      ⟨(Place.orderSystem hF).divisorClass
        (Finsupp.domCongr (Place.mapEquiv eι).symm (Divisor.norm ι.fieldRange D')), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hDdown⟩ :=
    Subtype.ext (algHomNormPicZero_divisorClass hF hE ι D' hD')
  have hrhs_con : algHomConormPicZero hE hE φE
      ⟨(Place.orderSystem hE).divisorClass D', hc⟩ =
      ⟨(Place.orderSystem hE).divisorClass
        (Divisor.conorm K E (Finsupp.domCongr (Place.mapEquiv eφE) D')), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hDconE⟩ :=
    Subtype.ext (algHomConormPicZero_divisorClass hE hE φE D' hD')
  simp only [AddMonoidHom.comp_apply]
  rw [hlhs_norm, hrhs_con, algHomConormPicZero_divisorClass hF hF φF _ hDdown,
    algHomNormPicZero_divisorClass hF hE ι _ hDconE, hdiv D']

/-- Relative `ℓ`-power Frobenius commutes with the geometric base change of every
`ZMod ℓ`-algebra homomorphism `ι : F →ₐ[ZMod ℓ] E`. -/
theorem geomRelFrobeniusAlgHom_comp_geomBaseChangeAlgHom {ℓ : ℕ} [Fact ℓ.Prime]
    {F E : Type v} [Field F] [Field E] [Algebra (ZMod ℓ) F] [Algebra (ZMod ℓ) E]
    (hF : IsFunctionField (ZMod ℓ) F) (hexF : IsIntegrallyClosedIn (ZMod ℓ) F)
    (hE : IsFunctionField (ZMod ℓ) E) (hexE : IsIntegrallyClosedIn (ZMod ℓ) E)
    (ι : F →ₐ[ZMod ℓ] E) :
    (geomRelFrobeniusAlgHom hE hexE).comp (geomBaseChangeAlgHom hF hexF hE hexE ι) =
      (geomBaseChangeAlgHom hF hexF hE hexE ι).comp (geomRelFrobeniusAlgHom hF hexF) := by
  let _ : CharP F ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) F).injective ℓ
  let _ : CharP E ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) E).injective ℓ
  let jF := RingEquiv.ofBijective
    (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hexF))
    (algebraMap_tensor_geomFunctionField_bijective hF hexF)
  let jE := RingEquiv.ofBijective
    (algebraMap (E ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) E hE hexE))
    (algebraMap_tensor_geomFunctionField_bijective hE hexE)
  ext z
  obtain ⟨t, rfl⟩ := jF.surjective z
  refine TensorProduct.inductionOn t (fun a c ↦ ?_) (fun x y hx hy ↦ by
    simp only [AlgHom.comp_apply, map_add] at hx hy ⊢; rw [hx, hy])
  have hφF : geomRelFrobeniusAlgHom hF hexF (jF (a ⊗ₜ[ZMod ℓ] c)) =
      jF ((a ^ ℓ) ⊗ₜ[ZMod ℓ] c) := by
    change jF ((Algebra.TensorProduct.map (zmodFrobeniusAlgHom (ℓ := ℓ) (F := F))
      (AlgHom.id (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)))) (jF.symm (jF (a ⊗ₜ[ZMod ℓ] c)))) = _
    rw [RingEquiv.symm_apply_apply]; rfl
  have hφE : geomRelFrobeniusAlgHom hE hexE (jE (ι a ⊗ₜ[ZMod ℓ] c)) =
      jE (((ι a) ^ ℓ) ⊗ₜ[ZMod ℓ] c) := by
    change jE ((Algebra.TensorProduct.map (zmodFrobeniusAlgHom (ℓ := ℓ) (F := E))
      (AlgHom.id (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)))) (jE.symm (jE (ι a ⊗ₜ[ZMod ℓ] c)))) = _
    rw [RingEquiv.symm_apply_apply]; rfl
  change geomRelFrobeniusAlgHom hE hexE (geomBaseChangeAlgHom hF hexF hE hexE ι
      (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) _ (a ⊗ₜ[ZMod ℓ] c))) =
    geomBaseChangeAlgHom hF hexF hE hexE ι
      (geomRelFrobeniusAlgHom hF hexF (jF (a ⊗ₜ[ZMod ℓ] c)))
  rw [geomBaseChangeAlgHom_apply_tensor, hφF]
  change geomRelFrobeniusAlgHom hE hexE (jE (ι a ⊗ₜ[ZMod ℓ] c)) =
    geomBaseChangeAlgHom hF hexF hE hexE ι
      (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) _ ((a ^ ℓ) ⊗ₜ[ZMod ℓ] c))
  rw [hφE, geomBaseChangeAlgHom_apply_tensor, map_pow]; rfl

/-- **Universal Frobenius Commutativity (Geometric Form)**: any geometric span `(E, ι₁, ι₂)` over
`AlgebraicClosure (ZMod ℓ)` equipped with a degree-`ℓ` purely inseparable endomorphism `φE`
commuting with both `ι₁` and `ι₂` commutes with `frobCorr hF hex` in `CorrZero hF hex`. -/
theorem mkSpanCorr_comm_frobCorr {ℓ : ℕ} [Fact ℓ.Prime] {F : Type v} [Field F]
    [Algebra (ZMod ℓ) F] (hF : IsFunctionField (ZMod ℓ) F)
    (hex : IsIntegrallyClosedIn (ZMod ℓ) F)
    {E : Type v} [Field E] [Algebra (AlgebraicClosure (ZMod ℓ)) E]
    (hE : IsFunctionField (AlgebraicClosure (ZMod ℓ)) E)
    (ι₁ ι₂ : GeomFunctionField (ZMod ℓ) F hF hex →ₐ[AlgebraicClosure (ZMod ℓ)] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (φE : E →ₐ[AlgebraicClosure (ZMod ℓ)] E)
    [FiniteDimensional φE.fieldRange E] [IsPurelyInseparable φE.fieldRange E]
    (hdegE : Module.finrank φE.fieldRange E = ℓ)
    (hcomm₁ : φE.comp ι₁ = ι₁.comp (geomRelFrobeniusAlgHom hF hex))
    (hcomm₂ : φE.comp ι₂ = ι₂.comp (geomRelFrobeniusAlgHom hF hex)) :
    mkSpanCorr hF hex hE ι₁ ι₂ * frobCorr hF hex =
      frobCorr hF hex * mkSpanCorr hF hex hE ι₁ ι₂ := by
  obtain ⟨hfdF, hpiF, hdegF⟩ := finrank_and_purelyInseparable_geomRelFrobenius hF hex
  let _ := hfdF; let _ := hpiF
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
    (GeomFunctionField (ZMod ℓ) F hF hex)
  let _ := finiteDimensional_comp_fieldRange (geomRelFrobeniusAlgHom hF hex) ι₁
  let _ := finiteDimensional_comp_fieldRange ι₁ φE
  let hFbar := isFunctionField_geomFunctionField hF hex
  have hfrob : corrZeroToEnd hF hex (frobCorr hF hex) =
      algHomConormPicZero hFbar hFbar (geomRelFrobeniusAlgHom hF hex) := by
    change spanPicZeroEnd hFbar hFbar (geomRelFrobeniusAlgHom hF hex) (AlgHom.id _ _) = _
    rw [spanPicZeroEnd_eq_comp, algHomNormPicZero_id, AddMonoidHom.id_comp]
  apply corrZeroToEnd_injective hF hex
  rw [map_mul, map_mul, hfrob]
  change (spanPicZeroEnd hFbar hE ι₁ ι₂).comp
      (algHomConormPicZero hFbar hFbar (geomRelFrobeniusAlgHom hF hex)) =
    (algHomConormPicZero hFbar hFbar (geomRelFrobeniusAlgHom hF hex)).comp
      (spanPicZeroEnd hFbar hE ι₁ ι₂)
  rw [spanPicZeroEnd_eq_comp, AddMonoidHom.comp_assoc,
    ← algHomConormPicZero_comp hFbar hFbar hE (geomRelFrobeniusAlgHom hF hex) ι₁,
    algHomConormPicZero_congr hFbar hE hcomm₁.symm,
    algHomConormPicZero_comp hFbar hE hE ι₁ φE,
    ← AddMonoidHom.comp_assoc, ← AddMonoidHom.comp_assoc,
    algHomConormPicZero_comp_algHomNormPicZero_of_isPurelyInseparable hFbar hE ι₂
      (geomRelFrobeniusAlgHom hF hex) φE (hdegF.trans hdegE.symm) hcomm₂]

/-- **Universal Frobenius Commutativity for `ZMod ℓ`-Defined Spans**: for any finite span
`(E, ι₁, ι₂)` defined over `ZMod ℓ`, its geometric base-change correspondence
`baseChangeSpanCorr hF hexF hE hexE ι₁ ι₂` commutes with `frobCorr hF hexF`. -/
theorem baseChangeSpanCorr_comm_frobCorr {ℓ : ℕ} [Fact ℓ.Prime] {F E : Type v}
    [Field F] [Field E] [Algebra (ZMod ℓ) F] [Algebra (ZMod ℓ) E]
    (hF : IsFunctionField (ZMod ℓ) F) (hexF : IsIntegrallyClosedIn (ZMod ℓ) F)
    (hE : IsFunctionField (ZMod ℓ) E) (hexE : IsIntegrallyClosedIn (ZMod ℓ) E)
    (ι₁ ι₂ : F →ₐ[ZMod ℓ] E) [FiniteDimensional ι₁.fieldRange E]
    [FiniteDimensional ι₂.fieldRange E] :
    baseChangeSpanCorr hF hexF hE hexE ι₁ ι₂ * frobCorr hF hexF =
      frobCorr hF hexF * baseChangeSpanCorr hF hexF hE hexE ι₁ ι₂ := by
  obtain ⟨hfdE, hpiE, hdegE⟩ := finrank_and_purelyInseparable_geomRelFrobenius hE hexE
  let _ := hfdE; let _ := hpiE
  let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hexF hE hexE ι₁
  let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hexF hE hexE ι₂
  exact mkSpanCorr_comm_frobCorr hF hexF (isFunctionField_geomFunctionField hE hexE)
    (geomBaseChangeAlgHom hF hexF hE hexE ι₁)
    (geomBaseChangeAlgHom hF hexF hE hexE ι₂)
    (geomRelFrobeniusAlgHom hE hexE) hdegE
    (geomRelFrobeniusAlgHom_comp_geomBaseChangeAlgHom hF hexF hE hexE ι₁)
    (geomRelFrobeniusAlgHom_comp_geomBaseChangeAlgHom hF hexF hE hexE ι₂)

/-- Every `ZMod ℓ`-automorphism correspondence `autCorr hF hex σ` commutes with
`frobCorr hF hex`. -/
theorem autCorr_comm_frobCorr {ℓ : ℕ} [Fact ℓ.Prime] {F : Type v} [Field F]
    [Algebra (ZMod ℓ) F] (hF : IsFunctionField (ZMod ℓ) F)
    (hex : IsIntegrallyClosedIn (ZMod ℓ) F) (σ : F ≃ₐ[ZMod ℓ] F) :
    autCorr hF hex σ * frobCorr hF hex = frobCorr hF hex * autCorr hF hex σ := by
  let _ := finiteDimensional_algEquiv_fieldRange σ
  let _ := finiteDimensional_id_fieldRange (ZMod ℓ) F
  rw [autCorr_eq_baseChangeSpanCorr hF hex σ]
  exact baseChangeSpanCorr_comm_frobCorr hF hex hF hex σ.toAlgHom (AlgHom.id (ZMod ℓ) F)

end FrobeniusCommutativity

/-! ### 3. Automorphism Group Homomorphism and Dual-Isogeny Transpose Symmetry -/

section TransposeSymmetry

universe u v

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

theorem geomBaseChangeAut_one {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    geomBaseChangeAut hF hex (1 : F ≃ₐ[k] F) = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  rw [← geomBaseChangeAlgHom_algEquiv hF hex 1]
  exact geomBaseChangeAlgHom_id hF hex

theorem geomBaseChangeAut_mul {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (σ τ : F ≃ₐ[k] F) :
    geomBaseChangeAut hF hex (σ * τ) =
      geomBaseChangeAut hF hex σ * geomBaseChangeAut hF hex τ := by
  apply AlgEquiv.coe_toAlgHom_injective
  rw [← geomBaseChangeAlgHom_algEquiv hF hex (σ * τ)]
  change geomBaseChangeAlgHom hF hex hF hex (σ.toAlgHom.comp τ.toAlgHom) =
    (geomBaseChangeAut hF hex σ).toAlgHom.comp (geomBaseChangeAut hF hex τ).toAlgHom
  rw [geomBaseChangeAlgHom_comp hF hex hF hex hF hex τ.toAlgHom σ.toAlgHom,
    geomBaseChangeAlgHom_algEquiv, geomBaseChangeAlgHom_algEquiv]

theorem geomBaseChangeAut_inv {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (σ : F ≃ₐ[k] F) :
    geomBaseChangeAut hF hex σ⁻¹ = (geomBaseChangeAut hF hex σ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← geomBaseChangeAut_mul, inv_mul_cancel, geomBaseChangeAut_one]

theorem corrZeroToEnd_autCorr {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (σ : F ≃ₐ[k] F) :
    corrZeroToEnd hF hex (autCorr hF hex σ) =
      (degreeZeroClassGroupEquivOfAlgEquiv (isFunctionField_geomFunctionField hF hex)
        (isFunctionField_geomFunctionField hF hex)
        (geomBaseChangeAut hF hex σ)).toAddMonoidHom := by
  let _ := finiteDimensional_algEquiv_fieldRange (geomBaseChangeAut hF hex σ)
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure k) (GeomFunctionField k F hF hex)
  let hFbar := isFunctionField_geomFunctionField hF hex
  change spanPicZeroEnd hFbar hFbar (geomBaseChangeAut hF hex σ).toAlgHom (AlgHom.id _ _) = _
  rw [spanPicZeroEnd_eq_comp, algHomNormPicZero_id, algHomConormPicZero_algEquiv,
    AddMonoidHom.id_comp]

theorem corrZeroToEnd_autCorrTranspose {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (σ : F ≃ₐ[k] F) :
    corrZeroToEnd hF hex (autCorrTranspose hF hex σ) =
      (degreeZeroClassGroupEquivOfAlgEquiv (isFunctionField_geomFunctionField hF hex)
        (isFunctionField_geomFunctionField hF hex)
        (geomBaseChangeAut hF hex σ)).symm.toAddMonoidHom := by
  let _ := finiteDimensional_algEquiv_fieldRange (geomBaseChangeAut hF hex σ)
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure k) (GeomFunctionField k F hF hex)
  let hFbar := isFunctionField_geomFunctionField hF hex
  change spanPicZeroEnd hFbar hFbar (AlgHom.id _ _) (geomBaseChangeAut hF hex σ).toAlgHom = _
  rw [spanPicZeroEnd_eq_comp, algHomConormPicZero_id, algHomNormPicZero_algEquiv,
    AddMonoidHom.comp_id]

@[simp]
theorem autCorr_one {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    autCorr hF hex (1 : F ≃ₐ[k] F) = 1 := by
  apply corrZeroToEnd_injective hF hex
  rw [corrZeroToEnd_autCorr, geomBaseChangeAut_one, map_one]
  exact congrArg AddEquiv.toAddMonoidHom
    (degreeZeroClassGroupEquivOfAlgEquiv_refl (isFunctionField_geomFunctionField hF hex))

theorem autCorr_mul {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (σ τ : F ≃ₐ[k] F) :
    autCorr hF hex (σ * τ) = autCorr hF hex σ * autCorr hF hex τ := by
  let hFbar := isFunctionField_geomFunctionField hF hex
  apply corrZeroToEnd_injective hF hex
  rw [map_mul, corrZeroToEnd_autCorr, corrZeroToEnd_autCorr, corrZeroToEnd_autCorr,
    geomBaseChangeAut_mul]
  change (degreeZeroClassGroupEquivOfAlgEquiv hFbar hFbar
      ((geomBaseChangeAut hF hex τ).trans (geomBaseChangeAut hF hex σ))).toAddMonoidHom = _
  rw [degreeZeroClassGroupEquivOfAlgEquiv_trans]
  rfl

/-- **Automorphism Transpose Identity**: for any `σ : F ≃ₐ[k] F`,
`autCorrTranspose hF hex σ = autCorr hF hex σ⁻¹` in `CorrZero hF hex`. -/
@[simp]
theorem autCorrTranspose_eq_inv {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (σ : F ≃ₐ[k] F) :
    autCorrTranspose hF hex σ = autCorr hF hex σ⁻¹ := by
  let hFbar := isFunctionField_geomFunctionField hF hex
  apply corrZeroToEnd_injective hF hex
  rw [corrZeroToEnd_autCorrTranspose, corrZeroToEnd_autCorr, geomBaseChangeAut_inv]
  change (degreeZeroClassGroupEquivOfAlgEquiv hFbar hFbar
      (geomBaseChangeAut hF hex σ)).symm.toAddMonoidHom =
    (degreeZeroClassGroupEquivOfAlgEquiv hFbar hFbar
      (geomBaseChangeAut hF hex σ).symm).toAddMonoidHom
  rw [degreeZeroClassGroupEquivOfAlgEquiv_symm]

/-- Bundled monoid homomorphism `autCorrHom hF hex : (F ≃ₐ[k] F) →* CorrZero hF hex`. -/
noncomputable def autCorrHom {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    (F ≃ₐ[k] F) →* CorrZero hF hex where
  toFun := autCorr hF hex
  map_one' := autCorr_one hF hex
  map_mul' := autCorr_mul hF hex

/-- Any geometric span `(E, ι₁, ι₂)` commutes with `autCorr hF hex σ` whenever `σ̄` lifts to an
automorphism `σE` of `E` intertwining both `ι₁` and `ι₂`. -/
theorem mkSpanCorr_comm_autCorr_of_lift {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {E : Type (max u v)} [Field E] [Algebra (AlgebraicClosure k) E]
    (hE : IsFunctionField (AlgebraicClosure k) E)
    (ι₁ ι₂ : GeomFunctionField k F hF hex →ₐ[AlgebraicClosure k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (σ : F ≃ₐ[k] F) (σE : E ≃ₐ[AlgebraicClosure k] E)
    (h₁ : σE.toAlgHom.comp ι₁ = ι₁.comp (geomBaseChangeAut hF hex σ).toAlgHom)
    (h₂ : σE.toAlgHom.comp ι₂ = ι₂.comp (geomBaseChangeAut hF hex σ).toAlgHom) :
    mkSpanCorr hF hex hE ι₁ ι₂ * autCorr hF hex σ =
      autCorr hF hex σ * mkSpanCorr hF hex hE ι₁ ι₂ := by
  let hFbar := isFunctionField_geomFunctionField hF hex
  let σbar := geomBaseChangeAut hF hex σ
  let _ := finiteDimensional_algEquiv_fieldRange σbar
  let _ := finiteDimensional_algEquiv_fieldRange σE
  let _ := finiteDimensional_comp_fieldRange σbar.toAlgHom ι₁
  let _ := finiteDimensional_comp_fieldRange ι₁ σE.toAlgHom
  let _ := finiteDimensional_comp_fieldRange σbar.toAlgHom ι₂
  let _ := finiteDimensional_comp_fieldRange ι₂ σE.toAlgHom
  have hnorm_comm :
      (algHomNormPicZero hFbar hE ι₂).comp
        (degreeZeroClassGroupEquivOfAlgEquiv hE hE σE).toAddMonoidHom =
      (degreeZeroClassGroupEquivOfAlgEquiv hFbar hFbar σbar).toAddMonoidHom.comp
        (algHomNormPicZero hFbar hE ι₂) := by
    have hn := algHomNormPicZero_congr hFbar hE h₂
    rw [algHomNormPicZero_comp hFbar hE hE ι₂ σE.toAlgHom,
      algHomNormPicZero_comp hFbar hFbar hE σbar.toAlgHom ι₂,
      algHomNormPicZero_algEquiv hE hE σE,
      algHomNormPicZero_algEquiv hFbar hFbar σbar] at hn
    refine AddMonoidHom.ext fun x ↦ ?_
    apply (degreeZeroClassGroupEquivOfAlgEquiv hFbar hFbar σbar).symm.injective
    have hx := DFunLike.congr_fun hn ((degreeZeroClassGroupEquivOfAlgEquiv hE hE σE) x)
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      at hx ⊢
    exact hx.symm
  apply corrZeroToEnd_injective hF hex
  rw [map_mul, map_mul, corrZeroToEnd_autCorr]
  change (spanPicZeroEnd hFbar hE ι₁ ι₂).comp
      (degreeZeroClassGroupEquivOfAlgEquiv hFbar hFbar σbar).toAddMonoidHom =
    (degreeZeroClassGroupEquivOfAlgEquiv hFbar hFbar σbar).toAddMonoidHom.comp
      (spanPicZeroEnd hFbar hE ι₁ ι₂)
  rw [spanPicZeroEnd_eq_comp, AddMonoidHom.comp_assoc,
    ← algHomConormPicZero_algEquiv hFbar hFbar σbar,
    ← algHomConormPicZero_comp hFbar hFbar hE σbar.toAlgHom ι₁,
    algHomConormPicZero_congr hFbar hE h₁.symm,
    algHomConormPicZero_comp hFbar hE hE ι₁ σE.toAlgHom,
    algHomConormPicZero_algEquiv hE hE σE,
    ← AddMonoidHom.comp_assoc, hnorm_comm, AddMonoidHom.comp_assoc,
    algHomConormPicZero_algEquiv hFbar hFbar σbar]

/-- **Universal Dual-Isogeny Transpose Symmetry**: for any finite geometric span `(E, ι₁, ι₂)`
equipped with `w : E ≃ₐ[k̄] E` and `u : F ≃ₐ[k] F` satisfying `w ∘ ι₁ = ι₂` and `w ∘ ι₂ = ι₁ ∘ ū`,
we have:
1. `mkSpanCorr hF hex hE ι₂ ι₁ = autCorr hF hex u * mkSpanCorr hF hex hE ι₁ ι₂`,
2. `mkSpanCorr hF hex hE ι₁ ι₂ = autCorr hF hex u⁻¹ * mkSpanCorr hF hex hE ι₂ ι₁`,
3. `mkSpanCorr hF hex hE ι₁ ι₂` commutes with both `autCorr hF hex u` and `autCorr hF hex u⁻¹`
   (since `w ^ 2` lifts `ū` to `E`). -/
theorem spanCorr_transpose_of_dual_involution {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {E : Type (max u v)} [Field E] [Algebra (AlgebraicClosure k) E]
    (hE : IsFunctionField (AlgebraicClosure k) E)
    (ι₁ ι₂ : GeomFunctionField k F hF hex →ₐ[AlgebraicClosure k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (w : E ≃ₐ[AlgebraicClosure k] E) (u : F ≃ₐ[k] F)
    (hw₁ : w.toAlgHom.comp ι₁ = ι₂)
    (hw₂ : w.toAlgHom.comp ι₂ = ι₁.comp (geomBaseChangeAut hF hex u).toAlgHom) :
    mkSpanCorr hF hex hE ι₂ ι₁ = autCorr hF hex u * mkSpanCorr hF hex hE ι₁ ι₂ ∧
      mkSpanCorr hF hex hE ι₁ ι₂ = autCorr hF hex u⁻¹ * mkSpanCorr hF hex hE ι₂ ι₁ ∧
      mkSpanCorr hF hex hE ι₁ ι₂ * autCorr hF hex u =
        autCorr hF hex u * mkSpanCorr hF hex hE ι₁ ι₂ ∧
      mkSpanCorr hF hex hE ι₁ ι₂ * autCorr hF hex u⁻¹ =
        autCorr hF hex u⁻¹ * mkSpanCorr hF hex hE ι₁ ι₂ := by
  let hFbar := isFunctionField_geomFunctionField hF hex
  let ubar := geomBaseChangeAut hF hex u
  let _ := finiteDimensional_algEquiv_fieldRange w
  let _ := finiteDimensional_algEquiv_fieldRange ubar
  let _ := finiteDimensional_comp_fieldRange ι₁ w.toAlgHom
  let _ := finiteDimensional_comp_fieldRange ι₂ w.toAlgHom
  let _ := finiteDimensional_comp_fieldRange ubar.toAlgHom ι₁
  have hmain : mkSpanCorr hF hex hE ι₂ ι₁ = autCorr hF hex u * mkSpanCorr hF hex hE ι₁ ι₂ := by
    have hcon : algHomConormPicZero hFbar hE ι₂ =
        (degreeZeroClassGroupEquivOfAlgEquiv hE hE w).toAddMonoidHom.comp
          (algHomConormPicZero hFbar hE ι₁) := by
      rw [algHomConormPicZero_congr hFbar hE hw₁.symm,
        algHomConormPicZero_comp hFbar hE hE ι₁ w.toAlgHom,
        algHomConormPicZero_algEquiv hE hE w]
    have hnorm : (algHomNormPicZero hFbar hE ι₁).comp
        (degreeZeroClassGroupEquivOfAlgEquiv hE hE w).toAddMonoidHom =
        (degreeZeroClassGroupEquivOfAlgEquiv hFbar hFbar ubar).toAddMonoidHom.comp
          (algHomNormPicZero hFbar hE ι₂) := by
      have hn := algHomNormPicZero_congr hFbar hE hw₂
      rw [algHomNormPicZero_comp hFbar hE hE ι₂ w.toAlgHom,
        algHomNormPicZero_comp hFbar hFbar hE ubar.toAlgHom ι₁,
        algHomNormPicZero_algEquiv hE hE w,
        algHomNormPicZero_algEquiv hFbar hFbar ubar] at hn
      refine AddMonoidHom.ext fun x ↦ ?_
      apply (degreeZeroClassGroupEquivOfAlgEquiv hFbar hFbar ubar).symm.injective
      have hx := DFunLike.congr_fun hn ((degreeZeroClassGroupEquivOfAlgEquiv hE hE w) x)
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
        at hx ⊢
      exact hx.symm
    apply corrZeroToEnd_injective hF hex
    rw [map_mul, corrZeroToEnd_autCorr]
    change spanPicZeroEnd hFbar hE ι₂ ι₁ =
      (degreeZeroClassGroupEquivOfAlgEquiv hFbar hFbar ubar).toAddMonoidHom.comp
        (spanPicZeroEnd hFbar hE ι₁ ι₂)
    rw [spanPicZeroEnd_eq_comp, spanPicZeroEnd_eq_comp, hcon, ← AddMonoidHom.comp_assoc, hnorm,
      AddMonoidHom.comp_assoc]
  have hinv : mkSpanCorr hF hex hE ι₁ ι₂ = autCorr hF hex u⁻¹ * mkSpanCorr hF hex hE ι₂ ι₁ := by
    rw [hmain, ← mul_assoc, ← autCorr_mul, inv_mul_cancel, autCorr_one, one_mul]
  have hw2_1 : (w * w).toAlgHom.comp ι₁ = ι₁.comp ubar.toAlgHom := by
    ext x
    have h1 : w (ι₁ x) = ι₂ x := AlgHom.congr_fun hw₁ x
    have h2 : w (ι₂ x) = ι₁ (ubar x) := AlgHom.congr_fun hw₂ x
    change w (w (ι₁ x)) = ι₁ (ubar x)
    rw [h1, h2]
  have hw2_2 : (w * w).toAlgHom.comp ι₂ = ι₂.comp ubar.toAlgHom := by
    ext x
    have h2 : w (ι₂ x) = ι₁ (ubar x) := AlgHom.congr_fun hw₂ x
    have h1 : w (ι₁ (ubar x)) = ι₂ (ubar x) := AlgHom.congr_fun hw₁ (ubar x)
    change w (w (ι₂ x)) = ι₂ (ubar x)
    rw [h2, h1]
  have hcomm_u := mkSpanCorr_comm_autCorr_of_lift hF hex hE ι₁ ι₂ u (w * w) hw2_1 hw2_2
  have hcomm_uinv : mkSpanCorr hF hex hE ι₁ ι₂ * autCorr hF hex u⁻¹ =
      autCorr hF hex u⁻¹ * mkSpanCorr hF hex hE ι₁ ι₂ := by
    calc
      mkSpanCorr hF hex hE ι₁ ι₂ * autCorr hF hex u⁻¹
          = autCorr hF hex u⁻¹ * (autCorr hF hex u * mkSpanCorr hF hex hE ι₁ ι₂) *
              autCorr hF hex u⁻¹ := by
            rw [← mul_assoc (autCorr hF hex u⁻¹), ← autCorr_mul, inv_mul_cancel, autCorr_one,
              one_mul]
      _ = autCorr hF hex u⁻¹ * (mkSpanCorr hF hex hE ι₁ ι₂ * autCorr hF hex u) *
              autCorr hF hex u⁻¹ := by rw [hcomm_u]
      _ = autCorr hF hex u⁻¹ * mkSpanCorr hF hex hE ι₁ ι₂ := by
            rw [mul_assoc, mul_assoc, ← autCorr_mul, mul_inv_cancel, autCorr_one, mul_one]
  exact ⟨hmain, hinv, hcomm_u, hcomm_uinv⟩

/-- Inverse-oriented form of `spanCorr_transpose_of_dual_involution`: when `w ∘ ι₂ = ι₁` and
`w ∘ ι₁ = ι₂ ∘ ū`, we have
`mkSpanCorr hF hex hE ι₂ ι₁ = autCorr hF hex u⁻¹ * mkSpanCorr hF hex hE ι₁ ι₂`. -/
theorem spanCorr_transpose_of_dual_involution_inv {k : Type u} {F : Type v} [Field k]
    [PerfectField k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F)
    {E : Type (max u v)} [Field E] [Algebra (AlgebraicClosure k) E]
    (hE : IsFunctionField (AlgebraicClosure k) E)
    (ι₁ ι₂ : GeomFunctionField k F hF hex →ₐ[AlgebraicClosure k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (w : E ≃ₐ[AlgebraicClosure k] E) (u : F ≃ₐ[k] F)
    (hw₁ : w.toAlgHom.comp ι₂ = ι₁)
    (hw₂ : w.toAlgHom.comp ι₁ = ι₂.comp (geomBaseChangeAut hF hex u).toAlgHom) :
    mkSpanCorr hF hex hE ι₂ ι₁ = autCorr hF hex u⁻¹ * mkSpanCorr hF hex hE ι₁ ι₂ ∧
      mkSpanCorr hF hex hE ι₁ ι₂ * autCorr hF hex u⁻¹ =
        autCorr hF hex u⁻¹ * mkSpanCorr hF hex hE ι₁ ι₂ := by
  have h := spanCorr_transpose_of_dual_involution hF hex hE ι₂ ι₁ w u hw₁ hw₂
  refine ⟨h.2.1, ?_⟩
  calc
    mkSpanCorr hF hex hE ι₁ ι₂ * autCorr hF hex u⁻¹
        = autCorr hF hex u * mkSpanCorr hF hex hE ι₂ ι₁ * autCorr hF hex u⁻¹ := by rw [h.1]
    _ = autCorr hF hex u * (autCorr hF hex u⁻¹ * mkSpanCorr hF hex hE ι₂ ι₁) := by
          rw [mul_assoc, h.2.2.2]
    _ = mkSpanCorr hF hex hE ι₂ ι₁ := by
          rw [← mul_assoc, ← autCorr_mul, mul_inv_cancel, autCorr_one, one_mul]
    _ = autCorr hF hex u⁻¹ * mkSpanCorr hF hex hE ι₁ ι₂ := h.2.1

/-- `k`-defined span version of `spanCorr_transpose_of_dual_involution`: if a finite `k`-span
`(E, ι₁, ι₂)` admits `w : E ≃ₐ[k] E` and `u : F ≃ₐ[k] F` with `w ∘ ι₁ = ι₂` and `w ∘ ι₂ = ι₁ ∘ u`,
then `baseChangeSpanCorr ... ι₂ ι₁ = autCorr hF hexF u * baseChangeSpanCorr ... ι₁ ι₂` and
`baseChangeSpanCorr ... ι₁ ι₂ = autCorr hF hexF u⁻¹ * baseChangeSpanCorr ... ι₂ ι₁`. -/
theorem baseChangeSpanCorr_transpose_of_dual_involution {k : Type u} {F E : Type v}
    [Field k] [PerfectField k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F)
    (hE : IsFunctionField k E) (hexE : IsIntegrallyClosedIn k E)
    (ι₁ ι₂ : F →ₐ[k] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (w : E ≃ₐ[k] E) (u : F ≃ₐ[k] F)
    (hw₁ : w.toAlgHom.comp ι₁ = ι₂) (hw₂ : w.toAlgHom.comp ι₂ = ι₁.comp u.toAlgHom) :
    baseChangeSpanCorr hF hexF hE hexE ι₂ ι₁ =
        autCorr hF hexF u * baseChangeSpanCorr hF hexF hE hexE ι₁ ι₂ ∧
      baseChangeSpanCorr hF hexF hE hexE ι₁ ι₂ =
        autCorr hF hexF u⁻¹ * baseChangeSpanCorr hF hexF hE hexE ι₂ ι₁ := by
  let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hexF hE hexE ι₁
  let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hexF hE hexE ι₂
  have hw₁' : (geomBaseChangeAut hE hexE w).toAlgHom.comp
      (geomBaseChangeAlgHom hF hexF hE hexE ι₁) =
      geomBaseChangeAlgHom hF hexF hE hexE ι₂ := by
    rw [← geomBaseChangeAlgHom_algEquiv hE hexE w,
      ← geomBaseChangeAlgHom_comp hF hexF hE hexE hE hexE ι₁ w.toAlgHom, hw₁]
  have hw₂' : (geomBaseChangeAut hE hexE w).toAlgHom.comp
      (geomBaseChangeAlgHom hF hexF hE hexE ι₂) =
      (geomBaseChangeAlgHom hF hexF hE hexE ι₁).comp
        (geomBaseChangeAut hF hexF u).toAlgHom := by
    rw [← geomBaseChangeAlgHom_algEquiv hE hexE w, ← geomBaseChangeAlgHom_algEquiv hF hexF u,
      ← geomBaseChangeAlgHom_comp hF hexF hE hexE hE hexE ι₂ w.toAlgHom,
      ← geomBaseChangeAlgHom_comp hF hexF hF hexF hE hexE u.toAlgHom ι₁, hw₂]
  have h := spanCorr_transpose_of_dual_involution hF hexF
    (isFunctionField_geomFunctionField hE hexE)
    (geomBaseChangeAlgHom hF hexF hE hexE ι₁) (geomBaseChangeAlgHom hF hexF hE hexE ι₂)
    (geomBaseChangeAut hE hexE w) u hw₁' hw₂'
  exact ⟨h.1, h.2.1⟩

end TransposeSymmetry

end PaperLib.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
