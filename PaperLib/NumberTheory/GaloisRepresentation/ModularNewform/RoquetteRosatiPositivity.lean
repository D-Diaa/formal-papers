/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.Algebra.Field.ULift
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteGraphPositivity

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import Mathlib.Algebra.CharP.Reduced
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SplittingField.Construction
import TauCeti.FieldTheory.FunctionField.Place.Adic

/-!
# Weil–Roquette–Castelnuovo Rosati Positivity on Correspondence Rings

This module completes Roquette's arithmetic proof of the Castelnuovo–Severi / Rosati positivity
theorem for one-variable algebraic function fields and transports it to the Weil–Deuring
correspondence ring `CastelnuovoCorrespondence.CorrZero`:

1. **Splitting covers (`exists_splitting_cover`)**: for any finite set `S` of prime correspondences
   on `F / Ω` (with `Ω` algebraically closed), there exists a finite cover `π : F →ₐ[Ω] M` splitting
   every `v ∈ S` into a `ℤ`-linear combination of graphs `Γ_f` via a separable splitting field
   followed by a Frobenius twist for the purely inseparable top.
2. **Positivity on `DivCorr hF` (`rosatiTrace_pos`)**: for every nonzero correspondence
   `ξ : DivCorr hF`, `0 < rosatiTrace hF (star ξ * ξ)`.
3. **Specialization to `CastelnuovoCorrespondence.CorrZero hF hex`**: for any algebraic function
   field `F / k` with exact constant field `k` over a perfect field `k` (including `k = ZMod ℓ`),
   we establish a canonical ring isomorphism `divCorrEquivCorrZero`, transport the Rosati involution
   `StarRing (CorrZero hF hex)` and additive trace `corrZeroRosatiTrace : CorrZero hF hex →+ ℤ`,
   prove strict positivity `∀ ξ ≠ 0, 0 < corrZeroRosatiTrace hF hex (star ξ * ξ)`, and verify
   `star_mkSpanCorr`, `star_autCorr`, and `star_frobCorr`.

## References

* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Actualités Sci. Ind.
  **1041**, Hermann, Paris (1948).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), §3.10–§3.11.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField Polynomial TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

/-! ### 1. Base-Field Transport and Splitting Covers -/

section SplittingCover

universe u

/-- Transporting an algebraic function field along a pair of compatible ring isomorphisms
`(σ, τ)` preserves `IsFunctionField`. -/
theorem isFunctionField_of_ringEquiv {K₁ K₂ E₁ E₂ : Type*} [Field K₁] [Field K₂] [Field E₁]
    [Field E₂] [Algebra K₁ E₁] [Algebra K₂ E₂] (σ : K₁ ≃+* K₂) (τ : E₁ ≃+* E₂)
    (h : ∀ c : K₁, τ (algebraMap K₁ E₁ c) = algebraMap K₂ E₂ (σ c))
    (hE₁ : IsFunctionField K₁ E₁) : IsFunctionField K₂ E₂ := by
  obtain ⟨t, ht⟩ := hE₁.exists_transcendental
  have hfin : FiniteDimensional K₁⟮t⟯ E₁ := hE₁.finiteDimensional_adjoin ht
  have ht₂ : Transcendental K₂ (τ t) := by
    rw [transcendental_iff] at ht ⊢
    intro p hp
    have hmap : Polynomial.aeval (R := K₁) t (p.map σ.symm.toRingHom) = 0 := by
      apply τ.injective
      rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map]
      change τ.toRingHom _ = 0
      rw [Polynomial.hom_eval₂]
      have hcomp : τ.toRingHom.comp ((algebraMap K₁ E₁).comp σ.symm.toRingHom) =
          algebraMap K₂ E₂ := RingHom.ext fun c ↦ by
        change τ (algebraMap K₁ E₁ (σ.symm c)) = algebraMap K₂ E₂ c
        rw [h (σ.symm c), σ.apply_symm_apply]
      rw [hcomp]; exact hp
    have h0 := ht (p.map σ.symm.toRingHom) hmap
    exact Polynomial.map_injective _ σ.symm.injective (h0.trans (Polynomial.map_zero _).symm)
  have hmem_fwd : ∀ x ∈ K₁⟮t⟯, τ x ∈ K₂⟮τ t⟯ := fun x hx ↦ by
    have hle : K₁⟮t⟯.toSubfield ≤ (K₂⟮τ t⟯.toSubfield).comap τ.toRingHom := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | hy)
      · change τ (algebraMap K₁ E₁ c) ∈ K₂⟮τ t⟯
        rw [h c]; exact (K₂⟮τ t⟯).algebraMap_mem (σ c)
      · change τ y ∈ K₂⟮τ t⟯
        rw [Set.mem_singleton_iff.mp hy]
        exact IntermediateField.subset_adjoin K₂ {τ t} rfl
    exact hle hx
  have hmem_bwd : ∀ x ∈ K₂⟮τ t⟯, τ.symm x ∈ K₁⟮t⟯ := fun x hx ↦ by
    have hle : K₂⟮τ t⟯.toSubfield ≤ (K₁⟮t⟯.toSubfield).comap τ.symm.toRingHom := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | hy)
      · change τ.symm (algebraMap K₂ E₂ c) ∈ K₁⟮t⟯
        rw [← σ.apply_symm_apply c, ← h (σ.symm c), τ.symm_apply_apply]
        exact (K₁⟮t⟯).algebraMap_mem (σ.symm c)
      · change τ.symm y ∈ K₁⟮t⟯
        rw [Set.mem_singleton_iff.mp hy, τ.symm_apply_apply]
        exact IntermediateField.subset_adjoin K₁ {t} rfl
    exact hle hx
  let eSub : K₁⟮t⟯ ≃+* K₂⟮τ t⟯ :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨τ x, hmem_fwd x hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨τ.symm x, hmem_bwd x hx⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (τ.symm_apply_apply x)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (τ.apply_symm_apply x)
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (map_mul τ _ _)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (map_add τ _ _) }
  let _ : FiniteDimensional K₁⟮t⟯ E₁ := hfin
  let b := Module.finBasis K₁⟮t⟯ E₁
  let f : (Fin (Module.finrank K₁⟮t⟯ E₁) → K₂⟮τ t⟯) →ₗ[K₂⟮τ t⟯] E₂ :=
    { toFun := fun g ↦ ∑ i, (g i : E₂) * τ (b i)
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [Algebra.smul_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ((c * g i : K₂⟮τ t⟯) : E₂) * τ (b i) = (c : E₂) * ((g i : E₂) * τ (b i))
        rw [MulMemClass.coe_mul, mul_assoc] }
  have hfin₂ : FiniteDimensional K₂⟮τ t⟯ E₂ :=
    Module.Finite.of_surjective f fun x ↦ ⟨fun i ↦ eSub (b.repr (τ.symm x) i), by
      change ∑ i, τ (b.repr (τ.symm x) i : E₁) * τ (b i) = x
      simp_rw [← map_mul, ← map_sum]
      conv_rhs => rw [← τ.apply_symm_apply x]
      congr 1
      change ∑ i, (b.repr (τ.symm x) i) • b i = τ.symm x
      exact b.sum_repr (τ.symm x)⟩
  exact IsFunctionField.of_finiteDimensional_adjoin ht₂

/-- Reindexing the constant field of an algebraic function field along a ring isomorphism `σ`
preserves `IsFunctionField`. -/
theorem isFunctionField_of_baseRingEquiv {K₁ K₂ E : Type*} [Field K₁] [Field K₂] [Field E]
    [Algebra K₁ E] [Algebra K₂ E] (σ : K₁ ≃+* K₂)
    (hσ : ∀ c : K₁, algebraMap K₂ E (σ c) = algebraMap K₁ E c)
    (hE : IsFunctionField K₁ E) : IsFunctionField K₂ E :=
  isFunctionField_of_ringEquiv σ (RingEquiv.refl E) (fun c ↦ (hσ c).symm) hE

variable {Ω F M₁ M₂ : Type u} [Field Ω] [IsAlgClosed Ω]
  [Field F] [Algebra Ω F] [Field M₁] [Algebra Ω M₁] [Field M₂] [Algebra Ω M₂]

/-- If `w : NonConstPlace Ω M₂ F` lies above `v : NonConstPlace Ω M₁ F` under `doubleMapRight φ`
(on swapped double fields), there is an induced `Ω`-algebra embedding
`PrimeCorrField v →ₐ[Ω] PrimeCorrField w` intertwining `leftHom` (along `φ`) and `rightHom`. -/
theorem exists_primeCorrField_embed_of_restrict_swap (hM₁ : IsFunctionField Ω M₁)
    (hM₂ : IsFunctionField Ω M₂) (hF : IsFunctionField Ω F) [IsDomain (M₁ ⊗[Ω] F)]
    [IsDomain (M₂ ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M₁)] [IsDomain (F ⊗[Ω] M₂)]
    (φ : M₁ →ₐ[Ω] M₂) (v : NonConstPlace Ω M₁ F) (w : NonConstPlace Ω M₂ F)
    (hres : placeRestrictAlgHom (isFunctionField_doubleField (K := F) hM₁)
        (isFunctionField_doubleField (K := F) hM₂) (doubleMapRight (M := F) φ)
        (swapNonConstPlace hM₂ hF w).1 = (swapNonConstPlace hM₁ hF v).1) :
    ∃ ψ : PrimeCorrField v →ₐ[Ω] PrimeCorrField w,
      ψ.comp (PrimeCorrField.leftHom v) = (PrimeCorrField.leftHom w).comp φ ∧
      ψ.comp (PrimeCorrField.rightHom v) = PrimeCorrField.rightHom w := by
  let _ : IsDedekindDomain (M₁ ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let _ : IsDedekindDomain (M₂ ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let μ : (M₁ ⊗[Ω] F) →ₐ[Ω] PrimeCorrField w :=
    Algebra.TensorProduct.lift ((PrimeCorrField.leftHom w).comp φ) (PrimeCorrField.rightHom w)
      fun _ _ ↦ Commute.all _ _
  have hμ_eq : ∀ r : M₁ ⊗[Ω] F,
      μ r = w.1.residueHom w.2 (Algebra.TensorProduct.map φ (AlgHom.id Ω F) r) := fun r ↦ by
    induction r using TensorProduct.inductionOn with
    | tmul m x =>
      rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgHom.comp_apply]
      have h1 : φ m ⊗ₜ[Ω] x = (φ m ⊗ₜ[Ω] (1 : F)) * ((1 : M₂) ⊗ₜ[Ω] x) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h1, map_mul, PrimeCorrField.rightHom_apply]
      congr 1
      exact ((w.1.residueHom w.2).commutes (φ m)).symm
    | add _ _ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂]
      exact (map_add (w.1.residueHom w.2) _ _).symm
  have hcomm_all : ∀ r : M₁ ⊗[Ω] F,
      doubleMapRight (M := F) φ
          (swapDF Ω M₁ F (algebraMap (M₁ ⊗[Ω] F) (DoubleField Ω M₁ F) r)) =
        swapDF Ω M₂ F (algebraMap (M₂ ⊗[Ω] F) (DoubleField Ω M₂ F)
          (Algebra.TensorProduct.map φ (AlgHom.id Ω F) r)) := fun r ↦ by
    rw [← swapDF_doubleMapLeft (F₂ := F) φ]
    congr 1
    induction r using TensorProduct.inductionOn with
    | tmul m x => rw [doubleMapLeft_algebraMap_tmul, Algebra.TensorProduct.map_tmul]; rfl
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  have hker : ∀ r ∈ (v.1.center v.2).asIdeal, μ r = 0 := fun r hr ↦ by
    rw [hμ_eq]
    have hlt_v : v.1.valuation (algebraMap (M₁ ⊗[Ω] F) (DoubleField Ω M₁ F) r) < 1 := by
      rw [← Place.ofPrime_center (R := M₁ ⊗[Ω] F) M₁ (DoubleField Ω M₁ F) v.1 v.2]
      exact (Place.valuation_ofPrime_algebraMap_lt_one_iff (k := M₁) (F := DoubleField Ω M₁ F)
        (v.1.center v.2)).mpr hr
    have hlt_swv : (swapNonConstPlace hM₁ hF v).1.valuation
        (swapDF Ω M₁ F (algebraMap (M₁ ⊗[Ω] F) (DoubleField Ω M₁ F) r)) < 1 := by
      rwa [swapNonConstPlace_valuation hM₁ hF v]
    let _ := (doubleMapRight (M := F) φ).toRingHom.toAlgebra
    have _ : IsScalarTower F (DoubleField Ω F M₁) (DoubleField Ω F M₂) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := F) φ).commutes c).symm
    have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := F) hM₁)
      (isFunctionField_doubleField (K := F) hM₂) (doubleMapRight (M := F) φ)
    have hval := Place.valuation_algebraMap_restrict (k := F) (F := DoubleField Ω F M₁)
      (P' := (swapNonConstPlace hM₂ hF w).1)
      (swapDF Ω M₁ F (algebraMap (M₁ ⊗[Ω] F) (DoubleField Ω M₁ F) r))
    have hlt_sww : (swapNonConstPlace hM₂ hF w).1.valuation
        (doubleMapRight (M := F) φ
          (swapDF Ω M₁ F (algebraMap (M₁ ⊗[Ω] F) (DoubleField Ω M₁ F) r))) < 1 := by
      change (swapNonConstPlace hM₂ hF w).1.valuation (doubleMapRight (M := F) φ _) =
        (placeRestrictAlgHom (isFunctionField_doubleField (K := F) hM₁)
          (isFunctionField_doubleField (K := F) hM₂) (doubleMapRight (M := F) φ)
          (swapNonConstPlace hM₂ hF w).1).valuation _ ^ _ at hval
      rw [hval, hres]
      exact pow_lt_one₀ zero_le hlt_swv (Place.ramificationIdx_pos _ _).ne'
    rw [hcomm_all r, swapNonConstPlace_valuation hM₂ hF w] at hlt_sww
    have hmem_w : Algebra.TensorProduct.map φ (AlgHom.id Ω F) r ∈ (w.1.center w.2).asIdeal := by
      rw [← Place.ofPrime_center (R := M₂ ⊗[Ω] F) M₂ (DoubleField Ω M₂ F) w.1 w.2] at hlt_sww
      exact (Place.valuation_ofPrime_algebraMap_lt_one_iff (k := M₂) (F := DoubleField Ω M₂ F)
        (w.1.center w.2)).mp hlt_sww
    rw [Place.residueHom_apply, ← Place.residueRingHom_apply,
      ← Place.quotientRingEquivResidueField_mk]
    have hq0 : Ideal.Quotient.mk (w.1.center w.2).asIdeal
        (Algebra.TensorProduct.map φ (AlgHom.id Ω F) r) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem_w
    rw [hq0, map_zero]; rfl
  let qLift : ((M₁ ⊗[Ω] F) ⧸ (v.1.center v.2).asIdeal) →+* PrimeCorrField w :=
    Ideal.Quotient.lift (v.1.center v.2).asIdeal μ.toRingHom hker
  let ψ : PrimeCorrField v →ₐ[Ω] PrimeCorrField w :=
    { qLift.comp (v.1.quotientRingEquivResidueField v.2).symm.toRingHom with
      commutes' := fun c ↦ by
        have hc : algebraMap Ω (PrimeCorrField v) c =
            v.1.quotientRingEquivResidueField v.2
              (Ideal.Quotient.mk _ (algebraMap Ω M₁ c ⊗ₜ[Ω] (1 : F))) := by
          change algebraMap M₁ v.1.ResidueField (algebraMap Ω M₁ c) = _
          rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply,
            ← Place.residueHom_apply]
          exact ((v.1.residueHom v.2).commutes (algebraMap Ω M₁ c)).symm
        change qLift ((v.1.quotientRingEquivResidueField v.2).symm _) =
          algebraMap Ω (PrimeCorrField w) c
        rw [hc, RingEquiv.symm_apply_apply]
        change μ (algebraMap Ω M₁ c ⊗ₜ[Ω] (1 : F)) = _
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, AlgHom.comp_apply, φ.commutes,
          (PrimeCorrField.leftHom w).commutes] }
  refine ⟨ψ, AlgHom.ext fun m ↦ ?_, AlgHom.ext fun x ↦ ?_⟩
  · have hm : PrimeCorrField.leftHom v m =
        v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ (m ⊗ₜ[Ω] (1 : F))) := by
      change algebraMap M₁ v.1.ResidueField m = _
      rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply,
        ← Place.residueHom_apply]
      exact ((v.1.residueHom v.2).commutes m).symm
    change qLift ((v.1.quotientRingEquivResidueField v.2).symm (PrimeCorrField.leftHom v m)) = _
    rw [hm, RingEquiv.symm_apply_apply]
    change μ (m ⊗ₜ[Ω] (1 : F)) = PrimeCorrField.leftHom w (φ m)
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, AlgHom.comp_apply]
  · have hx : PrimeCorrField.rightHom v x =
        v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ ((1 : M₁) ⊗ₜ[Ω] x)) := by
      rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply,
        ← Place.residueHom_apply, PrimeCorrField.rightHom_apply]
    change qLift ((v.1.quotientRingEquivResidueField v.2).symm (PrimeCorrField.rightHom v x)) = _
    rw [hx, RingEquiv.symm_apply_apply]
    change μ ((1 : M₁) ⊗ₜ[Ω] x) = PrimeCorrField.rightHom w x
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- A cover `π : F →ₐ[Ω] M` *splits* `v : NonConstPlace Ω F F` if every non-constant place of
`DoubleField Ω M F` lying over `v` is the graph of an `Ω`-algebra hom `F →ₐ[Ω] M`. -/
def SplitsPlace (hF : IsFunctionField Ω F) (hM : IsFunctionField Ω M₁) [IsDomain (F ⊗[Ω] F)]
    [IsDomain (M₁ ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M₁)] (π : F →ₐ[Ω] M₁) (v : NonConstPlace Ω F F) :
    Prop :=
  ∀ w : NonConstPlace Ω M₁ F,
    placeRestrictAlgHom (isFunctionField_doubleField (K := F) hF)
        (isFunctionField_doubleField (K := F) hM) (doubleMapRight (M := F) π)
        (swapNonConstPlace hM hF w).1 = (swapNonConstPlace hF hF v).1 →
      w ∈ Set.range (graphPlace hM hF)

/-- Splitting persists under composing with any further cover `φ : M₁ →ₐ[Ω] M₂`. -/
theorem splitsPlace_comp (hF : IsFunctionField Ω F) (hM₁ : IsFunctionField Ω M₁)
    (hM₂ : IsFunctionField Ω M₂) [IsDomain (F ⊗[Ω] F)] [IsDomain (M₁ ⊗[Ω] F)]
    [IsDomain (M₂ ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M₁)] [IsDomain (F ⊗[Ω] M₂)]
    {π : F →ₐ[Ω] M₁} {v : NonConstPlace Ω F F} (hsplit : SplitsPlace hF hM₁ π v)
    (φ : M₁ →ₐ[Ω] M₂) : SplitsPlace hF hM₂ (φ.comp π) v := by
  intro w hres
  have hdm_comp : doubleMapRight (M := F) (φ.comp π) =
      (doubleMapRight (M := F) φ).comp (doubleMapRight (M := F) π) := by
    apply AlgHom.ext; intro z
    have hring : (doubleMapRight (M := F) (φ.comp π)).toRingHom =
        ((doubleMapRight (M := F) φ).comp (doubleMapRight (M := F) π)).toRingHom := by
      apply IsFractionRing.ringHom_ext (A := F ⊗[Ω] F)
      intro r
      induction r using TensorProduct.inductionOn with
      | tmul x y =>
        change doubleMapRight (M := F) (φ.comp π) (algebraMap _ _ (x ⊗ₜ[Ω] y)) =
          doubleMapRight (M := F) φ (doubleMapRight (M := F) π (algebraMap _ _ (x ⊗ₜ[Ω] y)))
        simp only [doubleMapRight_algebraMap_tmul, AlgHom.comp_apply]
      | add a b h₁ h₂ =>
        change doubleMapRight (M := F) (φ.comp π) (algebraMap _ _ (a + b)) =
          doubleMapRight (M := F) φ (doubleMapRight (M := F) π (algebraMap _ _ (a + b)))
        rw [map_add (algebraMap (F ⊗[Ω] F) (DoubleField Ω F F)),
          map_add (doubleMapRight (M := F) (φ.comp π)),
          map_add (doubleMapRight (M := F) π), map_add (doubleMapRight (M := F) φ)]
        exact congrArg₂ (· + ·) h₁ h₂
    exact RingHom.congr_fun hring z
  let w₁' : Place F (DoubleField Ω F M₁) :=
    placeRestrictAlgHom (isFunctionField_doubleField (K := F) hM₁)
      (isFunctionField_doubleField (K := F) hM₂) (doubleMapRight (M := F) φ)
      (swapNonConstPlace hM₂ hF w).1
  have hw₁'_res : placeRestrictAlgHom (isFunctionField_doubleField (K := F) hF)
      (isFunctionField_doubleField (K := F) hM₁) (doubleMapRight (M := F) π) w₁' =
      (swapNonConstPlace hF hF v).1 := by
    rw [← placeRestrictAlgHom_comp (isFunctionField_doubleField (K := F) hF)
      (isFunctionField_doubleField (K := F) hM₁) (isFunctionField_doubleField (K := F) hM₂)
      (doubleMapRight (M := F) π) (doubleMapRight (M := F) φ), ← hdm_comp]
    exact hres
  have hw₁'_nc : w₁' ∉ Set.range (constPlace F hM₁) := by
    rintro ⟨Q, hQ⟩
    have hc := constPlace_restrict_doubleMapRight hF hF hM₁ π Q
    change placeRestrictAlgHom (isFunctionField_doubleField (K := F) hF)
      (isFunctionField_doubleField (K := F) hM₁) (doubleMapRight (M := F) π)
      (constPlace F hM₁ Q) = constPlace F hF (placeRestrictAlgHom hF hM₁ π Q) at hc
    rw [← hQ, hc] at hw₁'_res
    exact ((mem_nonConstPlace_iff hF (swapNonConstPlace hF hF v).1).mp
      (swapNonConstPlace hF hF v).2) ⟨_, hw₁'_res⟩
  let w₁_sw : NonConstPlace Ω F M₁ := ⟨w₁', (mem_nonConstPlace_iff hM₁ w₁').mpr hw₁'_nc⟩
  let w₁ : NonConstPlace Ω M₁ F := swapNonConstPlace hF hM₁ w₁_sw
  have hw₁_sw_eq : swapNonConstPlace hM₁ hF w₁ = w₁_sw := by
    dsimp only [w₁]; rw [← swapNonConstPlace_symm hF hM₁, Equiv.symm_apply_apply]
  have hw₁_res' : placeRestrictAlgHom (isFunctionField_doubleField (K := F) hF)
      (isFunctionField_doubleField (K := F) hM₁) (doubleMapRight (M := F) π)
      (swapNonConstPlace hM₁ hF w₁).1 = (swapNonConstPlace hF hF v).1 := by
    rw [hw₁_sw_eq]; exact hw₁'_res
  obtain ⟨f, hf⟩ := hsplit w₁ hw₁_res'
  obtain ⟨ψ, hψL, hψR⟩ := exists_primeCorrField_embed_of_restrict_swap hM₁ hM₂ hF φ w₁ w
    (by rw [hw₁_sw_eq])
  refine ⟨φ.comp f, ((graphPlace_eq_iff hM₂ hF (φ.comp f) w).mpr (AlgHom.ext fun x ↦ ?_)).symm⟩
  have hΓ := (graphPlace_eq_iff hM₁ hF f w₁).mp hf.symm
  calc PrimeCorrField.rightHom w x
      = ψ (PrimeCorrField.rightHom w₁ x) := (AlgHom.congr_fun hψR x).symm
    _ = ψ (PrimeCorrField.leftHom w₁ (f x)) := by rw [AlgHom.congr_fun hΓ x]; rfl
    _ = PrimeCorrField.leftHom w (φ (f x)) := AlgHom.congr_fun hψL (f x)

private def FrobTwist (M : Type u) : Type u := M

private instance instFieldFrobTwist (M : Type u) [Field M] : Field (FrobTwist M) :=
  inferInstanceAs (Field M)

/-- Single-place splitting step: given `π₀ : F →ₐ[Ω] M₀` and `v : NonConstPlace Ω F F`, there
exists a further cover `φ : M₀ →ₐ[Ω] M₂` such that `φ.comp π₀` splits `v`. -/
theorem exists_splitting_step (hF : IsFunctionField Ω F) (hM₀ : IsFunctionField Ω M₁)
    [IsDomain (F ⊗[Ω] F)]
    (π₀ : F →ₐ[Ω] M₁) (v : NonConstPlace Ω F F) :
    ∃ (M₂ : Type u) (_ : Field M₂) (_ : Algebra Ω M₂) (hM₂ : IsFunctionField Ω M₂)
      (_ : IsDomain (M₂ ⊗[Ω] F)) (_ : IsDomain (F ⊗[Ω] M₂)) (φ : M₁ →ₐ[Ω] M₂),
      SplitsPlace hF hM₂ (φ.comp π₀) v := by
  let E := PrimeCorrField v
  have hE : IsFunctionField Ω E := PrimeCorrField.isFunctionField v hF hF
  let _ : Algebra F E := (PrimeCorrField.leftHom v).toRingHom.toAlgebra
  have _ : IsScalarTower Ω F E :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.leftHom v).commutes c).symm
  have _ : FiniteDimensional F E :=
    finiteDimensional_of_isFunctionField hF hE (PrimeCorrField.leftHom v)
  have _ : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  let Esep : IntermediateField F E := separableClosure F E
  have _ : FiniteDimensional F Esep := inferInstance
  have _ : Algebra.IsSeparable F Esep := separableClosure.isSeparable F E
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F Esep
  let p : Polynomial F := minpoly F α
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
  let M_sep : Type u := Polynomial.SplittingField (p.map π₀.toRingHom)
  have _ : FiniteDimensional M₁ M_sep := inferInstance
  have hM_sep : IsFunctionField Ω M_sep := hM₀.finite_extension
  let ι₁ : M₁ →ₐ[Ω] M_sep := IsScalarTower.toAlgHom Ω M₁ M_sep
  let π₁ : F →ₐ[Ω] M_sep := ι₁.comp π₀
  have hsplits₁ : (p.map π₁.toRingHom).Splits := by
    have h1 : p.map π₁.toRingHom = (p.map π₀.toRingHom).map (algebraMap M₁ M_sep) := by
      rw [Polynomial.map_map]; rfl
    rw [h1]; exact Polynomial.SplittingField.splits (p.map π₀.toRingHom)
  -- Uniform purely-inseparable exponent `r` for `E / Esep`.
  let q : ℕ := ringExpChar F
  have _ : ExpChar F q := ringExpChar.expChar F
  have hΩq : ExpChar Ω q := (algebraMap Ω F).expChar (algebraMap Ω F).injective q
  have _ : ExpChar E q := expChar_of_injective_algebraMap (PrimeCorrField.leftHom v).injective q
  have _ : ExpChar M_sep q := expChar_of_injective_ringHom π₁.injective q
  have _ : IsPurelyInseparable Esep E := separableClosure.isPurelyInseparable F E
  have _ : FiniteDimensional Esep E := inferInstance
  let bE := Module.finBasis Esep E
  have hex_r : ∀ i, ∃ ri : ℕ, (bE i) ^ (q ^ ri) ∈ Esep := fun i ↦ by
    obtain ⟨ri, a, ha⟩ := (isPurelyInseparable_iff_pow_mem Esep q).mp inferInstance (bE i)
    exact ⟨ri, ha ▸ a.2⟩
  choose rfun hrfun using hex_r
  let r : ℕ := Finset.univ.sup rfun
  have hpow_Esep : ∀ y : E, y ^ (q ^ r) ∈ Esep := fun y ↦ by
    have hb_r : ∀ i, (bE i) ^ (q ^ r) ∈ Esep := fun i ↦ by
      have hle : rfun i ≤ r := Finset.le_sup (Finset.mem_univ i)
      have hpow : q ^ r = q ^ (rfun i) * q ^ (r - rfun i) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow, pow_mul]
      exact pow_mem (hrfun i) _
    rw [← bE.sum_repr y]
    change iterateFrobenius E q r (∑ i, (bE.repr y i : E) * bE i) ∈ Esep
    rw [map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_mul]
    exact mul_mem (pow_mem (bE.repr y i).2 _) (hb_r i)
  -- Frobenius twist `M₂ = FrobTwist M_sep` with `Ω` acting via `iterateFrobenius Ω q r`.
  have hq_pos : 0 < q := by
    clear_value q
    cases hΩq with
    | zero => exact one_pos
    | prime hp => exact hp.pos
  have hbij_Ω : Function.Bijective (iterateFrobenius Ω q r) := by
    have h1 : Function.Bijective (frobenius Ω q) := by
      have _ : PerfectRing Ω q := PerfectRing.ofSurjective Ω q fun c ↦ by
        obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq c hq_pos
        exact ⟨x, hx⟩
      exact bijective_frobenius Ω q
    have hiter : ⇑(iterateFrobenius Ω q r) = (frobenius Ω q)^[r] := by
      ext c
      induction r with
      | zero => simp [iterateFrobenius_zero]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← ih, iterateFrobenius_def, iterateFrobenius_def,
          frobenius_def, ← pow_mul, ← pow_succ]
    rw [hiter]; exact h1.iterate r
  let eΩ : Ω ≃+* Ω := RingEquiv.ofBijective (iterateFrobenius Ω q r) hbij_Ω
  let M₂ : Type u := FrobTwist M_sep
  let eTw : M_sep ≃+* M₂ := RingEquiv.refl M_sep
  let _ : Algebra Ω M₂ := ((eTw.toRingHom.comp (algebraMap Ω M_sep)).comp eΩ.toRingHom).toAlgebra
  have hM₂ : IsFunctionField Ω M₂ :=
    isFunctionField_of_ringEquiv eΩ.symm eTw (fun c ↦ by
      change eTw (algebraMap Ω M_sep c) = eTw (algebraMap Ω M_sep (eΩ (eΩ.symm c)))
      rw [eΩ.apply_symm_apply]) hM_sep
  have _ : IsDomain (M₂ ⊗[Ω] F) := isDomain_tensorProduct_of_isAlgClosed (K := M₂) hF
  have _ : IsDomain (F ⊗[Ω] M₂) := isDomain_tensorProduct_of_isAlgClosed (K := F) hM₂
  let φ_tw : M_sep →+* M₂ := eTw.toRingHom.comp (iterateFrobenius M_sep q r)
  let φ : M₁ →ₐ[Ω] M₂ :=
    { φ_tw.comp ι₁.toRingHom with
      commutes' := fun c ↦ by
        change eTw ((ι₁ (algebraMap Ω M₁ c)) ^ (q ^ r)) = eTw (algebraMap Ω M_sep (c ^ (q ^ r)))
        rw [ι₁.commutes, ← map_pow] }
  refine ⟨M₂, inferInstance, inferInstance, hM₂, inferInstance, inferInstance, φ, fun w hres ↦ ?_⟩
  obtain ⟨ψ, hψL, hψR⟩ := exists_primeCorrField_embed_of_restrict_swap hF hM₂ hF (φ.comp π₀) v w
    hres
  -- Show `ψ (α : E)` lies in `(PrimeCorrField.leftHom w) '' (φ_tw '' M_sep)`.
  have hα_root : Polynomial.eval (ψ (α : E))
      (p.map ((PrimeCorrField.leftHom w).comp (φ.comp π₀)).toRingHom) = 0 := by
    have h1 : Polynomial.aeval (R := F) (α : E) p = 0 := by
      rw [show (α : E) = Esep.val α from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval,
        map_zero]
    have h2 : ψ.toRingHom (Polynomial.eval₂ (algebraMap F E) (α : E) p) = 0 := by
      change ψ (Polynomial.aeval (R := F) (α : E) p) = 0; rw [h1, map_zero]
    rw [Polynomial.hom_eval₂] at h2
    rw [← Polynomial.eval₂_eq_eval_map]
    convert h2 using 2
    ext x
    change PrimeCorrField.leftHom w (φ (π₀ x)) = ψ (PrimeCorrField.leftHom v x)
    exact (AlgHom.congr_fun hψL x).symm
  obtain ⟨ms, hms⟩ := Polynomial.splits_iff_exists_multiset.mp hsplits₁
  have hlead0 : (p.map π₁.toRingHom).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_ne_zero]
    intro h0
    exact hp0 (Polynomial.map_injective _ π₁.injective (h0.trans (Polynomial.map_zero _).symm))
  have hψα_mem : ∃ m₁ : M_sep, ψ (α : E) = PrimeCorrField.leftHom w (φ_tw m₁) := by
    let gHom : M_sep →+* PrimeCorrField w :=
      (PrimeCorrField.leftHom w).toRingHom.comp φ_tw
    have hmap_eq : p.map ((PrimeCorrField.leftHom w).comp (φ.comp π₀)).toRingHom =
        (p.map π₁.toRingHom).map gHom := by
      rw [Polynomial.map_map]; rfl
    rw [hmap_eq, hms, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hα_root
    have hg0 : gHom (p.map π₁.toRingHom).leadingCoeff ≠ 0 := (map_ne_zero gHom).mpr hlead0
    have hprod0 : (Multiset.map (fun x ↦ Polynomial.eval (ψ (α : E))
        (Polynomial.map gHom (Polynomial.X - Polynomial.C x))) ms).prod = 0 := by
      simpa [Multiset.map_map, Function.comp_def] using (mul_eq_zero.mp hα_root).resolve_left hg0
    obtain ⟨m₁, _hm₁_mem, hm₁_eq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hm₁_eq
    exact ⟨m₁, hm₁_eq⟩
  obtain ⟨mα, hmα⟩ := hψα_mem
  have hEsep_range : ∀ z : Esep, ∃ m₁ : M_sep, ψ (z : E) = PrimeCorrField.leftHom w (φ_tw m₁) := by
    intro z
    have hmem_top : z ∈ F⟮α⟯ := hα.symm ▸ IntermediateField.mem_top
    have hmem_alg : z ∈ Algebra.adjoin F ({α} : Set Esep) := by
      have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic (R := F) α)
      exact hsub ▸ hmem_top
    refine Algebra.adjoin_induction (fun y hy ↦ ?_) (fun x ↦ ?_)
      (fun _ _ _ _ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ + m₂, by
        change ψ (_ + _) = _; rw [map_add, h₁, h₂, ← map_add, ← map_add]⟩)
      (fun _ _ _ _ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ * m₂, by
        change ψ (_ * _) = _; rw [map_mul, h₁, h₂, ← map_mul, ← map_mul]⟩) hmem_alg
    · rcases Set.mem_singleton_iff.mp hy with rfl; exact ⟨mα, hmα⟩
    · refine ⟨π₁ x, ?_⟩
      change ψ (PrimeCorrField.leftHom v x) = PrimeCorrField.leftHom w (φ (π₀ x))
      exact AlgHom.congr_fun hψL x
  have _ : ExpChar M₂ q := expChar_of_injective_ringHom (f := eTw.toRingHom) eTw.injective q
  have _ : ExpChar (PrimeCorrField w) q :=
    expChar_of_injective_ringHom (PrimeCorrField.leftHom w).toRingHom.injective q
  have hE_range : ∀ y : E, ψ y ∈ Set.range (PrimeCorrField.leftHom w) := fun y ↦ by
    obtain ⟨m₁, hm₁⟩ := hEsep_range ⟨y ^ (q ^ r), hpow_Esep y⟩
    refine ⟨eTw m₁, ?_⟩
    apply iterateFrobenius_inj (PrimeCorrField w) q r
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← map_pow]
    exact hm₁.symm
  have hR_range : ∀ x : F, PrimeCorrField.rightHom w x ∈ Set.range (PrimeCorrField.leftHom w) :=
    fun x ↦ by
      rw [← AlgHom.congr_fun hψR x]
      exact hE_range (PrimeCorrField.rightHom v x)
  choose f_fun hf_fun using hR_range
  let f : F →ₐ[Ω] M₂ :=
    { toFun := f_fun
      map_one' := (PrimeCorrField.leftHom w).injective (by
        change PrimeCorrField.leftHom w (f_fun 1) = PrimeCorrField.leftHom w 1
        rw [hf_fun 1, map_one, map_one])
      map_mul' := fun x y ↦ (PrimeCorrField.leftHom w).injective (by
        change PrimeCorrField.leftHom w (f_fun (x * y)) =
          PrimeCorrField.leftHom w (f_fun x * f_fun y)
        rw [hf_fun (x * y), map_mul, map_mul, hf_fun x, hf_fun y])
      map_zero' := (PrimeCorrField.leftHom w).injective (by
        change PrimeCorrField.leftHom w (f_fun 0) = PrimeCorrField.leftHom w 0
        rw [hf_fun 0, map_zero, map_zero])
      map_add' := fun x y ↦ (PrimeCorrField.leftHom w).injective (by
        change PrimeCorrField.leftHom w (f_fun (x + y)) =
          PrimeCorrField.leftHom w (f_fun x + f_fun y)
        rw [hf_fun (x + y), map_add, map_add, hf_fun x, hf_fun y])
      commutes' := fun c ↦ (PrimeCorrField.leftHom w).injective (by
        change PrimeCorrField.leftHom w (f_fun (algebraMap Ω F c)) =
          PrimeCorrField.leftHom w (algebraMap Ω M₂ c)
        rw [hf_fun (algebraMap Ω F c), (PrimeCorrField.rightHom w).commutes,
          (PrimeCorrField.leftHom w).commutes]) }
  exact ⟨f, ((graphPlace_eq_iff hM₂ hF f w).mpr (AlgHom.ext fun x ↦ (hf_fun x).symm)).symm⟩

/-- **Splitting cover theorem**: for any finite set `S` of prime correspondences on `F / Ω`,
there exists a finite cover `π : F →ₐ[Ω] M` splitting every `v ∈ S`. -/
theorem exists_splitting_cover (hF : IsFunctionField Ω F) [IsDomain (F ⊗[Ω] F)]
    (S : Finset (NonConstPlace Ω F F)) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra Ω M) (hM : IsFunctionField Ω M)
      (_ : IsDomain (M ⊗[Ω] F)) (_ : IsDomain (F ⊗[Ω] M)) (_ : IsDomain (M ⊗[Ω] M))
      (π : F →ₐ[Ω] M), ∀ v ∈ S, SplitsPlace hF hM π v := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨F, inferInstance, inferInstance, hF, inferInstance, inferInstance, inferInstance,
      AlgHom.id Ω F, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert v S _ ih =>
    obtain ⟨M₁, _, _, hM₁, _, _, _, π₁, hS₁⟩ := ih
    obtain ⟨M₂, _, _, hM₂, _, _, φ, hv₂⟩ := exists_splitting_step hF hM₁ π₁ v
    have _ : IsDomain (M₂ ⊗[Ω] M₂) := isDomain_tensorProduct_of_isAlgClosed (K := M₂) hM₂
    refine ⟨M₂, inferInstance, inferInstance, hM₂, inferInstance, inferInstance, inferInstance,
      φ.comp π₁, fun u hu ↦ ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact hv₂
    · exact splitsPlace_comp hF hM₁ hM₂ (hS₁ u huS) φ

/-- If `π : F →ₐ[Ω] M` splits every non-constant place in `D.support`, then
`compCorr hM hF hF (mkDivCorr hF hF D) (graphCorr hM hF π)` is a finite `ℤ`-linear combination of
graphs `graphCorr hM hF f_i`. -/
theorem exists_sum_graphs_of_splits (hF : IsFunctionField Ω F) (hM : IsFunctionField Ω M₁)
    [IsDomain (F ⊗[Ω] F)] [IsDomain (M₁ ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M₁)]
    (π : F →ₐ[Ω] M₁) (D : Divisor F (DoubleField Ω F F))
    (hsplit : ∀ v : NonConstPlace Ω F F, v.1 ∈ D.support → SplitsPlace hF hM π v) :
    ∃ (n : ℕ) (c : Fin n → ℤ) (fs : Fin n → (F →ₐ[Ω] M₁)),
      compCorr hM hF hF (mkDivCorr hF hF D) (graphCorr hM hF π) =
        ∑ i : Fin n, c i • graphCorr hM hF (fs i) := by
  classical
  rw [← mkDivCorr_conormDoubleMapLeft hF hM hF π D]
  let D' := nonConstPart (M := M₁) hF (conormDoubleMapLeft hF hM hF π D)
  have hmk : mkDivCorr hM hF (conormDoubleMapLeft hF hM hF π D) = mkDivCorr hM hF D' :=
    (mkDivCorr_nonConstPart hM hF _).symm
  have hsupp_graph : ∀ w ∈ D'.support, ∃ f : F →ₐ[Ω] M₁, w = (graphPlace hM hF f).1 := by
    intro w hw
    have hw_nc : w ∉ Set.range (constPlace M₁ hF) := by
      rintro ⟨Q, rfl⟩
      exact (Finsupp.mem_support_iff.mp hw) (coeff_nonConstPart_constPlace hF _ Q)
    let wnc : NonConstPlace Ω M₁ F := ⟨w, (mem_nonConstPlace_iff hF w).mpr hw_nc⟩
    have hcoeff_ne : (conormDoubleMapLeft hF hM hF π D).coeff wnc.1 ≠ 0 := by
      have h1 : D'.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
      rwa [show D'.coeff w = (conormDoubleMapLeft hF hM hF π D).coeff wnc.1 from
        coeff_nonConstPart_nonConst hF _ wnc] at h1
    have htr_ne : (algConormDiv (isFunctionField_doubleField (K := F) hF)
        (isFunctionField_doubleField (K := F) hM) (doubleMapRight (M := F) π)
        (transposeDiv hF hF D)).coeff (swapNonConstPlace hM hF wnc).1 ≠ 0 := by
      intro h0
      apply hcoeff_ne
      rw [conormDoubleMapLeft_apply, WeilDivisor.coeff_add,
        coeff_constConorm_of_not_mem_range hF _ hw_nc, zero_add,
        coeff_transposeDiv_nonConst hF hM _ wnc]
      exact h0
    have hres_mem : placeRestrictAlgHom (isFunctionField_doubleField (K := F) hF)
        (isFunctionField_doubleField (K := F) hM) (doubleMapRight (M := F) π)
        (swapNonConstPlace hM hF wnc).1 ∈ (transposeDiv hF hF D).support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      apply htr_ne
      let _ := (doubleMapRight (M := F) π).toRingHom.toAlgebra
      have _ : IsScalarTower F (DoubleField Ω F F) (DoubleField Ω F M₁) :=
        IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := F) π).commutes c).symm
      have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := F) hF)
        (isFunctionField_doubleField (K := F) hM) (doubleMapRight (M := F) π)
      change (Divisor.conorm F (DoubleField Ω F M₁) (transposeDiv hF hF D)).coeff
        (swapNonConstPlace hM hF wnc).1 = 0
      rw [Divisor.coeff_conorm]
      change (_ : ℤ) * (transposeDiv hF hF D).coeff
        (placeRestrictAlgHom (isFunctionField_doubleField (K := F) hF)
          (isFunctionField_doubleField (K := F) hM) (doubleMapRight (M := F) π)
          (swapNonConstPlace hM hF wnc).1) = 0
      rw [show (transposeDiv hF hF D).coeff _ = 0 from h0, mul_zero]
    let vsw_p := placeRestrictAlgHom (isFunctionField_doubleField (K := F) hF)
      (isFunctionField_doubleField (K := F) hM) (doubleMapRight (M := F) π)
      (swapNonConstPlace hM hF wnc).1
    have hvsw_nc : vsw_p ∉ Set.range (constPlace F hF) := by
      rintro ⟨Q, hQ⟩
      have hmem : (transposeDiv hF hF D).coeff vsw_p ≠ 0 := Finsupp.mem_support_iff.mp hres_mem
      rw [← hQ] at hmem
      exact hmem (coeff_transposeDiv_constPlace hF hF D Q)
    let vsw : NonConstPlace Ω F F := ⟨vsw_p, (mem_nonConstPlace_iff hF vsw_p).mpr hvsw_nc⟩
    let v : NonConstPlace Ω F F := swapNonConstPlace hF hF vsw
    have hv_sw : swapNonConstPlace hF hF v = vsw := by
      change swapNonConstPlace hF hF ((swapNonConstPlace hF hF) vsw) = vsw
      conv_lhs => arg 2; rw [← swapNonConstPlace_symm hF hF]
      exact Equiv.apply_symm_apply _ _
    have hv_mem : v.1 ∈ D.support := by
      rw [Finsupp.mem_support_iff]
      have h1 := Finsupp.mem_support_iff.mp hres_mem
      change (transposeDiv hF hF D).coeff vsw.1 ≠ 0 at h1
      rwa [coeff_transposeDiv_nonConst hF hF D vsw] at h1
    obtain ⟨f, hf⟩ := hsplit v hv_mem wnc (by rw [hv_sw])
    exact ⟨f, congrArg Subtype.val hf.symm⟩
  let eFin : Fin (Fintype.card D'.support) ≃ D'.support := (Fintype.equivFin D'.support).symm
  choose f_supp hf_supp using hsupp_graph
  refine ⟨Fintype.card D'.support, fun i ↦ D'.coeff (eFin i).1,
    fun i ↦ f_supp (eFin i).1 (eFin i).2, ?_⟩
  rw [hmk]
  conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D', map_sum]
  rw [← Finset.sum_attach D'.support]
  change ∑ x : D'.support, mkDivCorr hM hF (D'.coeff x.1 • WeilDivisor.ofPoint x.1) = _
  rw [← Fintype.sum_equiv eFin _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, graphCorr_def, ← hf_supp (eFin i).1 (eFin i).2]

/-- **Weil–Roquette–Castelnuovo Rosati Positivity on `DivCorr hF`**:
for every nonzero divisorial correspondence `ξ : DivCorr hF` over an algebraically closed field
`Ω`, its Rosati trace satisfies `0 < rosatiTrace hF (star ξ * ξ)`. -/
theorem rosatiTrace_pos (hF : IsFunctionField Ω F) [IsDomain (F ⊗[Ω] F)]
    (ξ : DivCorr hF) (hξ : ξ ≠ 0) : 0 < rosatiTrace hF (star ξ * ξ) := by
  classical
  obtain ⟨D, rfl⟩ := mkDivCorr_surjective hF hF ξ
  let S : Finset (NonConstPlace Ω F F) :=
    D.support.attach.filterMap
      (fun x ↦ if h : x.1 ∉ Set.range (constPlace F hF) then
        some ⟨x.1, (mem_nonConstPlace_iff hF x.1).mpr h⟩ else none)
      fun a b c ha hb ↦ by
        by_cases ha' : a.1 ∈ Set.range (constPlace F hF)
        · simp [ha'] at ha
        · by_cases hb' : b.1 ∈ Set.range (constPlace F hF)
          · simp [hb'] at hb
          · simp only [ha', hb', not_false_eq_true, ↓reduceDIte, Option.mem_def,
              Option.some.injEq] at ha hb
            exact Subtype.ext (congrArg (fun p : NonConstPlace Ω F F ↦ p.1) (ha.trans hb.symm))
  obtain ⟨M, _, _, hM, _, _, _, π, hS⟩ := exists_splitting_cover hF S
  have hsplit : ∀ v : NonConstPlace Ω F F, v.1 ∈ D.support → SplitsPlace hF hM π v := fun v hv ↦ by
    refine hS v ?_
    rw [Finset.mem_filterMap]
    refine ⟨⟨v.1, hv⟩, Finset.mem_attach _ _, ?_⟩
    simp [(mem_nonConstPlace_iff hF v.1).mp v.2]
  obtain ⟨n, c, fs, hψ_eq⟩ := exists_sum_graphs_of_splits hF hM π D hsplit
  let ψ : DivCorrHom hM hF := compCorr hM hF hF (mkDivCorr hF hF D) (graphCorr hM hF π)
  have hψ_ne : (∑ i : Fin n, c i • graphCorr hM hF (fs i)) ≠ 0 := by
    rw [← hψ_eq]
    intro h0
    exact hξ (compCorr_graphCorr_injective hM hF π h0)
  have hpos : 0 < rosatiTrace hM (compCorr hM hF hM (transpose hM hF ψ) ψ) := by
    dsimp only [ψ]; rw [hψ_eq]; exact rosatiTrace_pos_of_sum_graphs hM hF c fs hψ_ne
  have hcomp_eq : compCorr hM hF hM (transpose hM hF ψ) ψ =
      compCorr hM hF hM (transpose hM hF (graphCorr hM hF π))
        (compCorr hM hF hF (star (mkDivCorr hF hF D) * mkDivCorr hF hF D) (graphCorr hM hF π)) := by
    apply toPicZeroHom_injective hM hM
    rw [transpose_compCorr hM hF hF, toPicZeroHom_compCorr, toPicZeroHom_compCorr,
      toPicZeroHom_compCorr, toPicZeroHom_compCorr, toPicZeroHom_compCorr,
      show star (mkDivCorr hF hF D) * mkDivCorr hF hF D =
        compCorr hF hF hF (transpose hF hF (mkDivCorr hF hF D)) (mkDivCorr hF hF D) from rfl,
      toPicZeroHom_compCorr]
    rfl
  rw [hcomp_eq, rosatiTrace_pullback hF hM π] at hpos
  have hdeg_pos : (0 : ℤ) < (algFinrank π : ℤ) := by
    let _ := π.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (π.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hM π
    exact_mod_cast (Module.finrank_pos (R := F) (M := M))
  exact (mul_pos_iff_of_pos_left hdeg_pos).mp hpos

end SplittingCover

/-! ### 2. Transport to `CastelnuovoCorrespondence.CorrZero` (Including `ZMod ℓ`) -/

section CorrZeroSpecialization

universe u v

open CastelnuovoCorrespondence

/-- Universe-lifted algebraically closed constant field matching the universe `max u v` of
`GeomFunctionField k F hF hex`. -/
def LiftAlgClosure (k : Type u) [Field k] : Type (max u v) :=
  ULift.{v} (AlgebraicClosure k)

/-- `LiftAlgClosure k` is a field. -/
@[instance_reducible]
noncomputable instance instFieldLiftAlgClosure (k : Type u) [Field k] :
    Field (LiftAlgClosure.{u, v} k) :=
  inferInstanceAs (Field (ULift.{v} (AlgebraicClosure k)))

/-- Canonical ring isomorphism `LiftAlgClosure.{u, v} k ≃+* AlgebraicClosure k`. -/
noncomputable def liftAlgClosureEquiv (k : Type u) [Field k] :
    LiftAlgClosure.{u, v} k ≃+* AlgebraicClosure k :=
  { toEquiv := Equiv.ulift
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

/-- `LiftAlgClosure k` is algebraically closed. -/
instance instIsAlgClosedLiftAlgClosure (k : Type u) [Field k] :
    IsAlgClosed (LiftAlgClosure.{u, v} k) :=
  IsAlgClosed.of_exists_root _ fun p _ hirr ↦ by
    let e := liftAlgClosureEquiv.{u, v} k
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map e.toRingHom) (by
      rw [Polynomial.degree_map_eq_of_injective e.injective]
      exact (Polynomial.degree_pos_of_irreducible hirr).ne')
    refine ⟨e.symm r, ?_⟩
    apply e.injective
    rw [map_zero, ← hr, Polynomial.eval_map]
    change e.toRingHom (Polynomial.eval₂ (RingHom.id _) (e.symm r) p) =
      Polynomial.eval₂ e.toRingHom r p
    rw [Polynomial.hom_eval₂]
    simp [e]

/-- Lift any `AlgebraicClosure k`-algebra `E` to a `LiftAlgClosure k`-algebra. -/
@[expose, instance_reducible]
noncomputable def liftAlgClosureAlgebra {k : Type u} [Field k] (E : Type (max u v))
    [Field E] [Algebra (AlgebraicClosure k) E] : Algebra (LiftAlgClosure.{u, v} k) E :=
  ((algebraMap (AlgebraicClosure k) E).comp (liftAlgClosureEquiv.{u, v} k).toRingHom).toAlgebra

/-- Transport `IsFunctionField (AlgebraicClosure k) E` to `LiftAlgClosure k`. -/
theorem isFunctionField_liftAlgClosure {k : Type u} [Field k] {E : Type (max u v)} [Field E]
    [Algebra (AlgebraicClosure k) E] (hE : IsFunctionField (AlgebraicClosure k) E) :
    @IsFunctionField (LiftAlgClosure.{u, v} k) E _ _ (liftAlgClosureAlgebra E) :=
  @isFunctionField_of_baseRingEquiv (AlgebraicClosure k) (LiftAlgClosure.{u, v} k) E _ _ _ _
    (liftAlgClosureAlgebra E) (liftAlgClosureEquiv.{u, v} k).symm (fun c ↦ by
      change algebraMap (AlgebraicClosure k) E
        (liftAlgClosureEquiv.{u, v} k ((liftAlgClosureEquiv.{u, v} k).symm c)) = _
      rw [(liftAlgClosureEquiv.{u, v} k).apply_symm_apply]) hE

/-- Canonical `LiftAlgClosure k`-algebra structure on `GeomFunctionField k F hF hex`. -/
@[instance_reducible]
noncomputable instance instAlgebraLiftAlgClosureGeom {k : Type u} {F : Type v} [Field k]
    [PerfectField k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    Algebra (LiftAlgClosure.{u, v} k) (GeomFunctionField k F hF hex) :=
  liftAlgClosureAlgebra (GeomFunctionField k F hF hex)

/-- The geometric double tensor product over `LiftAlgClosure k` is an integral domain. -/
noncomputable instance instIsDomainTensorGeomLift {k : Type u} {F : Type v} [Field k]
    [PerfectField k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    IsDomain (GeomFunctionField k F hF hex ⊗[LiftAlgClosure.{u, v} k]
      GeomFunctionField k F hF hex) :=
  isDomain_tensorProduct_of_isAlgClosed (K := GeomFunctionField k F hF hex)
    (isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex))

/-- Canonical place bijection between places over `LiftAlgClosure k` and places over
`AlgebraicClosure k` on the same field `E` with compatible algebra structures. -/
noncomputable def placeEquivLiftAlgClosure {k : Type u} [Field k] (E : Type (max u v)) [Field E]
    [Algebra (LiftAlgClosure.{u, v} k) E] [Algebra (AlgebraicClosure k) E]
    (hcompat : ∀ c : LiftAlgClosure.{u, v} k,
      algebraMap (LiftAlgClosure.{u, v} k) E c =
        algebraMap (AlgebraicClosure k) E (liftAlgClosureEquiv.{u, v} k c)) :
    Place (LiftAlgClosure.{u, v} k) E ≃ Place (AlgebraicClosure k) E :=
  Place.equivOfRingEquiv (liftAlgClosureEquiv.{u, v} k) (RingEquiv.refl E) hcompat

private theorem algebraMap_liftAlgClosureGeom {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (c : LiftAlgClosure.{u, v} k) :
    (RingEquiv.refl (GeomFunctionField k F hF hex))
        (algebraMap (LiftAlgClosure.{u, v} k) (GeomFunctionField k F hF hex) c) =
      algebraMap (AlgebraicClosure k) (GeomFunctionField k F hF hex)
        (liftAlgClosureEquiv.{u, v} k c) :=
  rfl

private theorem placeEquivLiftAlgClosure_valuation {k : Type u} [Field k] (E : Type (max u v))
    [Field E] [Algebra (LiftAlgClosure.{u, v} k) E] [Algebra (AlgebraicClosure k) E]
    (hcompat : ∀ c : LiftAlgClosure.{u, v} k,
      algebraMap (LiftAlgClosure.{u, v} k) E c =
        algebraMap (AlgebraicClosure k) E (liftAlgClosureEquiv.{u, v} k c))
    (P : Place (LiftAlgClosure.{u, v} k) E) (z : E) :
    (placeEquivLiftAlgClosure E hcompat P).valuation z = P.valuation z :=
  Place.valuation_equivOfRingEquiv (liftAlgClosureEquiv.{u, v} k) (RingEquiv.refl E) hcompat P z

private theorem placeEquivLiftAlgClosure_ord {k : Type u} [Field k] (E : Type (max u v))
    [Field E] [Algebra (LiftAlgClosure.{u, v} k) E] [Algebra (AlgebraicClosure k) E]
    (hcompat : ∀ c : LiftAlgClosure.{u, v} k,
      algebraMap (LiftAlgClosure.{u, v} k) E c =
        algebraMap (AlgebraicClosure k) E (liftAlgClosureEquiv.{u, v} k c))
    (P : Place (LiftAlgClosure.{u, v} k) E) (z : E) :
    (placeEquivLiftAlgClosure E hcompat P).ord z = P.ord z :=
  Place.ord_equivOfRingEquiv (liftAlgClosureEquiv.{u, v} k) (RingEquiv.refl E) hcompat P z

private theorem finiteDimensional_fieldRange_of_lift {k : Type u} {F : Type v} [Field k]
    [PerfectField k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {E : Type (max u v)} [Field E]
    [Algebra (LiftAlgClosure.{u, v} k) E] [Algebra (AlgebraicClosure k) E]
    (hE_Ω : IsFunctionField (LiftAlgClosure.{u, v} k) E)
    (ι_Ω : GeomFunctionField k F hF hex →ₐ[LiftAlgClosure.{u, v} k] E)
    (ι_k : GeomFunctionField k F hF hex →ₐ[AlgebraicClosure k] E)
    (hfun : ∀ x, ι_k x = ι_Ω x) :
    FiniteDimensional ι_k.fieldRange E := by
  let Fbar := GeomFunctionField k F hF hex
  let hFbar := isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex)
  let _ : Algebra Fbar E := ι_Ω.toRingHom.toAlgebra
  have _ : IsScalarTower (LiftAlgClosure.{u, v} k) Fbar E :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (ι_Ω.commutes c).symm
  have _ : FiniteDimensional Fbar E := finiteDimensional_of_isFunctionField hFbar hE_Ω ι_Ω
  let e : Fbar ≃+* ι_k.fieldRange := (AlgEquiv.ofInjectiveField ι_k).toRingEquiv
  let b := Module.finBasis Fbar E
  let g : (Fin (Module.finrank Fbar E) → ι_k.fieldRange) →ₗ[ι_k.fieldRange] E :=
    { toFun := fun f ↦ ∑ i, (f i : E) * b i
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [Algebra.smul_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ((c * f i : ι_k.fieldRange) : E) * b i = (c : E) * ((f i : E) * b i)
        rw [MulMemClass.coe_mul, mul_assoc] }
  exact Module.Finite.of_surjective g fun x ↦ ⟨fun i ↦ e (b.repr x i), by
    change ∑ i, ((e (b.repr x i) : ι_k.fieldRange) : E) * b i = x
    conv_rhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ι_k (b.repr x i) * b i = ι_Ω (b.repr x i) * b i
    rw [hfun]⟩

/-- Transporting divisors along `placeEquivLiftAlgClosure` commutes with `algConormDiv` and
`algNormDiv` for any `(AlgebraicClosure k)`-algebra homomorphism `ι : F̄ →ₐ[k̄] E`. -/
private theorem domCongr_placeEquivLift_spanDivisor {k : Type u} {F : Type v} [Field k]
    [PerfectField k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {E : Type (max u v)} [Field E]
    [Algebra (LiftAlgClosure.{u, v} k) E] [Algebra (AlgebraicClosure k) E]
    (hcompat : ∀ c : LiftAlgClosure.{u, v} k,
      algebraMap (LiftAlgClosure.{u, v} k) E c =
        algebraMap (AlgebraicClosure k) E (liftAlgClosureEquiv.{u, v} k c))
    (hE : IsFunctionField (AlgebraicClosure k) E)
    (hE_Ω : IsFunctionField (LiftAlgClosure.{u, v} k) E)
    (ι₁ ι₂ : GeomFunctionField k F hF hex →ₐ[AlgebraicClosure k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (A : Divisor (LiftAlgClosure.{u, v} k) (GeomFunctionField k F hF hex)) :
    let Fbar := GeomFunctionField k F hF hex
    let hFbar_Ω := isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex)
    let ι₁_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
      { ι₁.toRingHom with
        commutes' := fun c ↦ by
          rw [hcompat c]; exact ι₁.commutes (liftAlgClosureEquiv.{u, v} k c) }
    let ι₂_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
      { ι₂.toRingHom with
        commutes' := fun c ↦ by
          rw [hcompat c]; exact ι₂.commutes (liftAlgClosureEquiv.{u, v} k c) }
    let eP := placeEquivLiftAlgClosure (k := k) Fbar (algebraMap_liftAlgClosureGeom hF hex)
    let e₁ : Fbar ≃ₐ[AlgebraicClosure k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
    let e₂ : Fbar ≃ₐ[AlgebraicClosure k] ι₂.fieldRange := AlgEquiv.ofInjectiveField ι₂
    Finsupp.domCongr eP (spanDivisorHom hFbar_Ω hFbar_Ω hE_Ω ι₁_Ω ι₂_Ω A) =
      Finsupp.domCongr (Place.mapEquiv e₂).symm
        (Divisor.norm ι₂.fieldRange
          (Divisor.conorm (AlgebraicClosure k) E
            (Finsupp.domCongr (Place.mapEquiv e₁) (Finsupp.domCongr eP A)))) := by
  classical
  dsimp only
  let Fbar := GeomFunctionField k F hF hex
  let hFbar_k := isFunctionField_geomFunctionField hF hex
  let hFbar_Ω := isFunctionField_liftAlgClosure hFbar_k
  let ι₁_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
    { ι₁.toRingHom with
      commutes' := fun c ↦ by
        rw [hcompat c]; exact ι₁.commutes (liftAlgClosureEquiv.{u, v} k c) }
  let ι₂_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
    { ι₂.toRingHom with
      commutes' := fun c ↦ by
        rw [hcompat c]; exact ι₂.commutes (liftAlgClosureEquiv.{u, v} k c) }
  let eP := placeEquivLiftAlgClosure (k := k) Fbar (algebraMap_liftAlgClosureGeom hF hex)
  have heP_val : ∀ (P : Place (LiftAlgClosure.{u, v} k) Fbar) (z : Fbar),
      (eP P).valuation z = P.valuation z :=
    fun P z ↦ Place.valuation_equivOfRingEquiv (liftAlgClosureEquiv.{u, v} k)
      (RingEquiv.refl Fbar) (algebraMap_liftAlgClosureGeom hF hex) P z
  have heP_ord : ∀ (P : Place (LiftAlgClosure.{u, v} k) Fbar) (z : Fbar),
      (eP P).ord z = P.ord z :=
    fun P z ↦ Place.ord_equivOfRingEquiv (liftAlgClosureEquiv.{u, v} k)
      (RingEquiv.refl Fbar) (algebraMap_liftAlgClosureGeom hF hex) P z
  let ePE := placeEquivLiftAlgClosure (k := k) E hcompat
  let e₁ : Fbar ≃ₐ[AlgebraicClosure k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
  let e₂ : Fbar ≃ₐ[AlgebraicClosure k] ι₂.fieldRange := AlgEquiv.ofInjectiveField ι₂
  have hconorm_eq : ∀ B : Divisor (LiftAlgClosure.{u, v} k) Fbar,
      Finsupp.domCongr ePE (algConormDiv hFbar_Ω hE_Ω ι₁_Ω B) =
        Divisor.conorm (AlgebraicClosure k) E
          (Finsupp.domCongr (Place.mapEquiv e₁) (Finsupp.domCongr eP B)) := fun B ↦ by
    refine WeilDivisor.ext fun Q ↦ ?_
    obtain ⟨Q₀, rfl⟩ := ePE.surjective Q
    change (Finsupp.domCongr ePE (algConormDiv hFbar_Ω hE_Ω ι₁_Ω B)) (ePE Q₀) = _
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, ePE.symm_apply_apply]
    let _ := ι₁_Ω.toRingHom.toAlgebra
    have _ : IsScalarTower (LiftAlgClosure.{u, v} k) Fbar E :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (ι₁_Ω.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hFbar_Ω hE_Ω ι₁_Ω
    change (Divisor.conorm (LiftAlgClosure.{u, v} k) E B).coeff Q₀ =
      (Divisor.conorm (AlgebraicClosure k) E _).coeff (ePE Q₀)
    rw [Divisor.coeff_conorm, Divisor.coeff_conorm]
    have hres_eq : (ePE Q₀).restrict (AlgebraicClosure k) ι₁.fieldRange =
        Place.mapEquiv e₁ (eP (Q₀.restrict (LiftAlgClosure.{u, v} k) Fbar)) := by
      refine Place.eq_of_integers_le fun x hx ↦ ?_
      obtain ⟨a, rfl⟩ := e₁.surjective x
      have h1 := (Place.mem_integers_restrict_iff (k := AlgebraicClosure k)
        (F := ι₁.fieldRange) (ePE Q₀) (e₁ a)).mp hx
      change ι₁ a ∈ (ePE Q₀).integers at h1
      have h2 : ι₁_Ω a ∈ Q₀.integers := by
        rw [Place.mem_integers_iff, placeEquivLiftAlgClosure_valuation] at h1
        exact Q₀.mem_integers_iff.mpr h1
      have h3 : a ∈ (Q₀.restrict (LiftAlgClosure.{u, v} k) Fbar).integers :=
        (Place.mem_integers_restrict_iff (k := LiftAlgClosure.{u, v} k) (F := Fbar) Q₀ a).mpr h2
      rw [Place.mem_integers_iff, Place.mapEquiv_apply, Place.valuation_map, e₁.symm_apply_apply,
        heP_val]
      exact (Q₀.restrict (LiftAlgClosure.{u, v} k) Fbar).mem_integers_iff.mp h3
    have hcoeff_eq : WeilDivisor.coeff
        (Finsupp.domCongr (Place.mapEquiv e₁) (Finsupp.domCongr eP B))
        ((ePE Q₀).restrict (AlgebraicClosure k) ι₁.fieldRange) =
        B.coeff (Q₀.restrict (LiftAlgClosure.{u, v} k) Fbar) := by
      rw [hres_eq]
      change (Finsupp.domCongr (Place.mapEquiv e₁) (Finsupp.domCongr eP B))
        (Place.mapEquiv e₁ (eP _)) = _
      rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply,
        Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]; rfl
    have hram_eq : Q₀.ramificationIdx Fbar = (ePE Q₀).ramificationIdx ι₁.fieldRange := by
      let P₀ := Q₀.restrict (LiftAlgClosure.{u, v} k) Fbar
      obtain ⟨π, _, hπ_ord⟩ := P₀.exists_ne_zero_ord_eq 1
      have h1 : Q₀.ord (ι₁_Ω π) = (Q₀.ramificationIdx Fbar : ℤ) := by
        have hord := Place.ord_algebraMap_restrict (k := LiftAlgClosure.{u, v} k) (F := Fbar)
          (P' := Q₀) π
        change Q₀.ord (ι₁_Ω π) = (Q₀.ramificationIdx Fbar : ℤ) * P₀.ord π at hord
        rw [hord, hπ_ord, mul_one]
      have h2 : (ePE Q₀).ord (algebraMap ι₁.fieldRange E (e₁ π)) =
          ((ePE Q₀).ramificationIdx ι₁.fieldRange : ℤ) := by
        have hord := Place.ord_algebraMap_restrict (k := AlgebraicClosure k) (F := ι₁.fieldRange)
          (P' := ePE Q₀) (e₁ π)
        rw [hord, hres_eq, Place.mapEquiv_apply, Place.ord_map, e₁.symm_apply_apply,
          heP_ord, hπ_ord, mul_one]
      have h3 : (ePE Q₀).ord (algebraMap ι₁.fieldRange E (e₁ π)) = Q₀.ord (ι₁_Ω π) :=
        placeEquivLiftAlgClosure_ord E hcompat Q₀ (ι₁_Ω π)
      omega
    rw [hcoeff_eq, hram_eq]
  have hnorm_eq : ∀ C : Divisor (LiftAlgClosure.{u, v} k) E,
      Finsupp.domCongr eP (algNormDiv hFbar_Ω hE_Ω ι₂_Ω C) =
        Finsupp.domCongr (Place.mapEquiv e₂).symm
          (Divisor.norm ι₂.fieldRange (Finsupp.domCongr ePE C)) := fun C ↦ by
    refine WeilDivisor.ext fun P ↦ ?_
    obtain ⟨P₀, rfl⟩ := eP.surjective P
    change (Finsupp.domCongr eP (algNormDiv hFbar_Ω hE_Ω ι₂_Ω C)) (eP P₀) =
      (Finsupp.domCongr (Place.mapEquiv e₂).symm _) (eP P₀)
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, eP.symm_apply_apply,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    let _ := ι₂_Ω.toRingHom.toAlgebra
    have _ : IsScalarTower (LiftAlgClosure.{u, v} k) Fbar E :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (ι₂_Ω.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hFbar_Ω hE_Ω ι₂_Ω
    change (Divisor.norm Fbar C).coeff P₀ =
      (Divisor.norm ι₂.fieldRange (Finsupp.domCongr ePE C)).coeff (Place.mapEquiv e₂ (eP P₀))
    rw [Divisor.coeff_norm, Divisor.coeff_norm]
    let S₁ := C.support.filter fun Q₀ ↦ Q₀.restrict (LiftAlgClosure.{u, v} k) Fbar = P₀
    let S₂ := (Finsupp.domCongr ePE C).support.filter fun Q ↦
      Q.restrict (AlgebraicClosure k) ι₂.fieldRange = Place.mapEquiv e₂ (eP P₀)
    have hS_eq : S₂ = S₁.image ePE := by
      ext Q
      obtain ⟨Q₀, rfl⟩ := ePE.surjective Q
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_image, ePE.injective.eq_iff, exists_eq_right,
        Finsupp.mem_support_iff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
        ePE.symm_apply_apply]
      refine and_congr Iff.rfl ?_
      have hresQ : (ePE Q₀).restrict (AlgebraicClosure k) ι₂.fieldRange =
          Place.mapEquiv e₂ (eP (Q₀.restrict (LiftAlgClosure.{u, v} k) Fbar)) := by
        refine Place.eq_of_integers_le fun x hx ↦ ?_
        obtain ⟨a, rfl⟩ := e₂.surjective x
        have h1 := (Place.mem_integers_restrict_iff (k := AlgebraicClosure k)
          (F := ι₂.fieldRange) (ePE Q₀) (e₂ a)).mp hx
        change ι₂ a ∈ (ePE Q₀).integers at h1
        have h2 : ι₂_Ω a ∈ Q₀.integers := by
          rw [Place.mem_integers_iff, placeEquivLiftAlgClosure_valuation] at h1
          exact Q₀.mem_integers_iff.mpr h1
        have h3 : a ∈ (Q₀.restrict (LiftAlgClosure.{u, v} k) Fbar).integers :=
          (Place.mem_integers_restrict_iff (k := LiftAlgClosure.{u, v} k) (F := Fbar) Q₀ a).mpr h2
        rw [Place.mem_integers_iff, Place.mapEquiv_apply, Place.valuation_map, e₂.symm_apply_apply,
          heP_val]
        exact (Q₀.restrict (LiftAlgClosure.{u, v} k) Fbar).mem_integers_iff.mp h3
      rw [hresQ]
      exact ⟨fun h ↦ eP.injective ((Place.mapEquiv e₂).injective h), fun h ↦ by rw [h]⟩
    change ∑ Q₀ ∈ S₁, (Q₀.relativeDegree (LiftAlgClosure.{u, v} k) Fbar : ℤ) * C.coeff Q₀ =
      ∑ Q ∈ S₂, (Q.relativeDegree (AlgebraicClosure k) ι₂.fieldRange : ℤ) *
        WeilDivisor.coeff (Finsupp.domCongr ePE C) Q
    rw [hS_eq, Finset.sum_image fun _ _ _ _ h ↦ ePE.injective h]
    refine Finset.sum_congr rfl fun Q₀ _ ↦ ?_
    have hc : WeilDivisor.coeff (Finsupp.domCongr ePE C) (ePE Q₀) = C.coeff Q₀ := by
      change (Finsupp.domCongr ePE C) (ePE Q₀) = _
      rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, ePE.symm_apply_apply]; rfl
    have hf1 : Q₀.relativeDegree (LiftAlgClosure.{u, v} k) Fbar = 1 := by
      have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree
        (LiftAlgClosure.{u, v} k) Fbar Q₀
      rw [Q₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hE_Ω,
        (Q₀.restrict (LiftAlgClosure.{u, v} k) Fbar).degree_eq_one_of_isAlgClosed_of_isFunctionField
          hFbar_Ω, one_mul] at hdeg
      exact hdeg.symm
    have hf2 : (ePE Q₀).relativeDegree (AlgebraicClosure k) ι₂.fieldRange = 1 := by
      have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree
        (AlgebraicClosure k) ι₂.fieldRange (ePE Q₀)
      rw [(ePE Q₀).degree_eq_one_of_isAlgClosed_of_isFunctionField hE,
        ((ePE Q₀).restrict (AlgebraicClosure k)
          ι₂.fieldRange).degree_eq_one_of_isAlgClosed_of_isFunctionField hE.of_isAlgebraic_top,
        one_mul] at hdeg
      exact hdeg.symm
    rw [hc, hf1, hf2]
  rw [spanDivisorHom_apply, hnorm_eq, hconorm_eq]

private noncomputable def corrZeroPicEquiv {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    PicZero (isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex)) ≃+
      GeomPicZero hF hex :=
  Divisor.degreeZeroClassGroupEquivOfRingEquiv (liftAlgClosureEquiv.{u, v} k)
    (RingEquiv.refl (GeomFunctionField k F hF hex)) (algebraMap_liftAlgClosureGeom hF hex)
    (isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex))
    (isFunctionField_geomFunctionField hF hex)

private noncomputable def corrZeroConjEnd {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    AddMonoid.End
        (PicZero (isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex))) ≃+*
      AddMonoid.End (GeomPicZero hF hex) :=
  let ePic := corrZeroPicEquiv hF hex
  { toFun := fun f ↦ (ePic.toAddMonoidHom.comp f).comp ePic.symm.toAddMonoidHom
    invFun := fun g ↦ (ePic.symm.toAddMonoidHom.comp g).comp ePic.toAddMonoidHom
    left_inv := fun f ↦ AddMonoidHom.ext fun x ↦ by
      change ePic.symm (ePic (f (ePic.symm (ePic x)))) = f x
      rw [ePic.symm_apply_apply, ePic.symm_apply_apply]
    right_inv := fun g ↦ AddMonoidHom.ext fun x ↦ by
      change ePic (ePic.symm (g (ePic (ePic.symm x)))) = g x
      rw [ePic.apply_symm_apply, ePic.apply_symm_apply]
    map_mul' := fun f₁ f₂ ↦ AddMonoidHom.ext fun x ↦ by
      change ePic (f₁ (f₂ (ePic.symm x))) =
        ePic (f₁ (ePic.symm (ePic (f₂ (ePic.symm x)))))
      rw [ePic.symm_apply_apply]
    map_add' := fun f₁ f₂ ↦ AddMonoidHom.ext fun x ↦ by
      change ePic (f₁ (ePic.symm x) + f₂ (ePic.symm x)) =
        ePic (f₁ (ePic.symm x)) + ePic (f₂ (ePic.symm x))
      exact map_add ePic _ _ }

private theorem corrZeroConjEnd_spanCorr {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {E : Type (max u v)} [Field E]
    [Algebra (LiftAlgClosure.{u, v} k) E] [Algebra (AlgebraicClosure k) E]
    (hcompat : ∀ c : LiftAlgClosure.{u, v} k,
      algebraMap (LiftAlgClosure.{u, v} k) E c =
        algebraMap (AlgebraicClosure k) E (liftAlgClosureEquiv.{u, v} k c))
    (hE : IsFunctionField (AlgebraicClosure k) E)
    (hE_Ω : IsFunctionField (LiftAlgClosure.{u, v} k) E)
    (ι₁ ι₂ : GeomFunctionField k F hF hex →ₐ[AlgebraicClosure k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E] :
    let Fbar := GeomFunctionField k F hF hex
    let hFbar := isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex)
    let ι₁_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
      { ι₁.toRingHom with
        commutes' := fun c ↦ by
          rw [hcompat c]; exact ι₁.commutes (liftAlgClosureEquiv.{u, v} k c) }
    let ι₂_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
      { ι₂.toRingHom with
        commutes' := fun c ↦ by
          rw [hcompat c]; exact ι₂.commutes (liftAlgClosureEquiv.{u, v} k c) }
    corrZeroConjEnd hF hex (toPicZeroRingHom hFbar (spanCorr hFbar hFbar hE_Ω ι₁_Ω ι₂_Ω)) =
      spanPicZeroEnd (isFunctionField_geomFunctionField hF hex) hE ι₁ ι₂ := by
  dsimp only
  let Fbar := GeomFunctionField k F hF hex
  let hFbar_k := isFunctionField_geomFunctionField hF hex
  let hFbar := isFunctionField_liftAlgClosure hFbar_k
  let ι₁_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
    { ι₁.toRingHom with
      commutes' := fun c ↦ by
        rw [hcompat c]; exact ι₁.commutes (liftAlgClosureEquiv.{u, v} k c) }
  let ι₂_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
    { ι₂.toRingHom with
      commutes' := fun c ↦ by
        rw [hcompat c]; exact ι₂.commutes (liftAlgClosureEquiv.{u, v} k c) }
  let ePic := corrZeroPicEquiv hF hex
  let e₁ : Fbar ≃ₐ[AlgebraicClosure k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
  let e₂ : Fbar ≃ₐ[AlgebraicClosure k] ι₂.fieldRange := AlgEquiv.ofInjectiveField ι₂
  refine AddMonoidHom.ext fun x ↦ Subtype.ext ?_
  obtain ⟨A, hA_deg, hxA⟩ : ∃ A : Divisor (LiftAlgClosure.{u, v} k) Fbar,
      Divisor.degree A = 0 ∧
      (ePic.symm x : (Place.orderSystem hFbar).ClassGroup) =
        (Place.orderSystem hFbar).divisorClass A := by
    obtain ⟨A, hA⟩ := (Place.orderSystem hFbar).divisorClass_surjective (ePic.symm x).1
    have hdeg : Divisor.degree A = 0 := by
      have hx0 := (ePic.symm x).2
      rw [AddMonoidHom.mem_ker, ← hA, Divisor.degreeClass_divisorClass] at hx0
      exact hx0
    exact ⟨A, hdeg, hA.symm⟩
  have hx_eq : (x : (Place.orderSystem hFbar_k).ClassGroup) =
      (Place.orderSystem hFbar_k).divisorClass
        (Finsupp.domCongr
          (placeEquivLiftAlgClosure (k := k) Fbar (algebraMap_liftAlgClosureGeom hF hex)) A) := by
    have h1 : x = ePic (ePic.symm x) := (ePic.apply_symm_apply x).symm
    rw [h1]
    change (Divisor.degreeZeroClassGroupEquivOfRingEquiv (liftAlgClosureEquiv.{u, v} k)
      (RingEquiv.refl Fbar) (algebraMap_liftAlgClosureGeom hF hex) hFbar hFbar_k
      (ePic.symm x) : (Place.orderSystem hFbar_k).ClassGroup) = _
    rw [Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply, hxA,
      Divisor.classGroupEquivOfRingEquiv_divisorClass]
    rfl
  have hLHS : ((corrZeroConjEnd hF hex (toPicZeroRingHom hFbar
      (spanCorr hFbar hFbar hE_Ω ι₁_Ω ι₂_Ω)) x :
      GeomPicZero hF hex) : (Place.orderSystem hFbar_k).ClassGroup) =
      (Place.orderSystem hFbar_k).divisorClass
        (Finsupp.domCongr
          (placeEquivLiftAlgClosure (k := k) Fbar (algebraMap_liftAlgClosureGeom hF hex))
          (spanDivisorHom hFbar hFbar hE_Ω ι₁_Ω ι₂_Ω A)) := by
    change (Divisor.degreeZeroClassGroupEquivOfRingEquiv (liftAlgClosureEquiv.{u, v} k)
      (RingEquiv.refl Fbar) (algebraMap_liftAlgClosureGeom hF hex) hFbar hFbar_k
      (toPicZeroHom hFbar hFbar (spanCorr hFbar hFbar hE_Ω ι₁_Ω ι₂_Ω) (ePic.symm x)) :
        (Place.orderSystem hFbar_k).ClassGroup) = _
    rw [Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply, toPicZeroHom_spanCorr]
    have hsub : ePic.symm x = ⟨(Place.orderSystem hFbar).divisorClass A, by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hA_deg]⟩ := Subtype.ext hxA
    rw [hsub, coe_spanPicZeroHom_mk hFbar hFbar hE_Ω ι₁_Ω ι₂_Ω A hA_deg,
      Divisor.classGroupEquivOfRingEquiv_divisorClass]
    rfl
  have hRHS : ((spanPicZeroEnd hFbar_k hE ι₁ ι₂ x : GeomPicZero hF hex) :
      (Place.orderSystem hFbar_k).ClassGroup) =
      (Place.orderSystem hFbar_k).divisorClass
        (Finsupp.domCongr (Place.mapEquiv e₂).symm
          (Divisor.norm ι₂.fieldRange
            (Divisor.conorm (AlgebraicClosure k) E
              (Finsupp.domCongr (Place.mapEquiv e₁)
                (Finsupp.domCongr
                  (placeEquivLiftAlgClosure (k := k) Fbar
                    (algebraMap_liftAlgClosureGeom hF hex)) A))))) :=
    by
      rw [spanPicZeroEnd_apply]
      have he₁ : ∀ c : AlgebraicClosure k,
          e₁.toRingEquiv (algebraMap (AlgebraicClosure k) Fbar c) =
            algebraMap (AlgebraicClosure k) ι₁.fieldRange
              (RingEquiv.refl (AlgebraicClosure k) c) :=
        fun c ↦ e₁.commutes c
      have he₂ : ∀ c : AlgebraicClosure k,
          e₂.toRingEquiv (algebraMap (AlgebraicClosure k) Fbar c) =
            algebraMap (AlgebraicClosure k) ι₂.fieldRange
              (RingEquiv.refl (AlgebraicClosure k) c) :=
        fun c ↦ e₂.commutes c
      change ((Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl (AlgebraicClosure k))
        e₂.toRingEquiv he₂ hFbar_k hE.of_isAlgebraic_top).symm
        (Divisor.normDegreeZeroClassGroup ι₂.fieldRange hE.of_isAlgebraic_top hE
          (PaperLib.FunctionField.conormDegreeZeroClassGroup (E := ι₁.fieldRange)
            hE.of_isAlgebraic_top hE
            (Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl (AlgebraicClosure k))
              e₁.toRingEquiv he₁ hFbar_k hE.of_isAlgebraic_top x))) :
        (Place.orderSystem hFbar_k).ClassGroup) = _
      rw [Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_symm_apply,
        Divisor.coe_normDegreeZeroClassGroup_apply,
        PaperLib.FunctionField.coe_conormDegreeZeroClassGroup_apply,
        Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply, hx_eq,
        Divisor.classGroupEquivOfRingEquiv_divisorClass, Divisor.conormClassGroup_divisorClass,
        Divisor.normClassGroup_divisorClass, Divisor.classGroupEquivOfRingEquiv_symm_divisorClass]
      congr 1
      rw [Place.mapEquiv_eq_equivOfRingEquiv, Place.mapEquiv_eq_equivOfRingEquiv]
  exact (hLHS.trans (congrArg (Place.orderSystem hFbar_k).divisorClass
    (domCongr_placeEquivLift_spanDivisor hF hex hcompat hE hE_Ω ι₁ ι₂ A))).trans hRHS.symm

/-- Canonical ring isomorphism between `DivCorr` over `LiftAlgClosure k` and
`CastelnuovoCorrespondence.CorrZero hF hex` for any function field `F / k` with exact constant
field `k` over a perfect field `k`. -/
noncomputable def divCorrEquivCorrZero {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    DivCorr (isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex)) ≃+*
      CorrZero hF hex := by
  let Fbar := GeomFunctionField k F hF hex
  let hFbar_k := isFunctionField_geomFunctionField hF hex
  let hFbar := isFunctionField_liftAlgClosure hFbar_k
  let Φ : DivCorr hFbar →+* AddMonoid.End (GeomPicZero hF hex) :=
    (corrZeroConjEnd hF hex).toRingHom.comp (toPicZeroRingHom hFbar)
  have hΦ_inj : Function.Injective Φ :=
    (corrZeroConjEnd hF hex).injective.comp (toPicZeroRingHom_injective hFbar)
  have hrange_eq : Φ.range = Subring.closure (geomSpanGeneratorSet hF hex) := by
    apply le_antisymm
    · rintro _ ⟨ξ, rfl⟩
      obtain ⟨D, rfl⟩ := mkDivCorr_surjective hFbar hFbar ξ
      induction D using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero]; exact zero_mem _
      | add _ _ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
      | single v n =>
        rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul]
        refine zsmul_mem ?_ n
        by_cases hv : v ∈ Set.range (constPlace Fbar hFbar)
        · rcases hv with ⟨Q, rfl⟩
          rw [← constConorm_ofPoint, mkDivCorr_constConorm, map_zero]; exact zero_mem _
        · let vnc : NonConstPlace (LiftAlgClosure.{u, v} k) Fbar Fbar :=
            ⟨v, (mem_nonConstPlace_iff hFbar v).mpr hv⟩
          change Φ (mkDivCorr hFbar hFbar (WeilDivisor.ofPoint vnc.1)) ∈ _
          rw [← spanCorr_primeCorrField hFbar hFbar vnc]
          let E := PrimeCorrField vnc
          let alg_k : Algebra (AlgebraicClosure k) E :=
            ((algebraMap (LiftAlgClosure.{u, v} k) E).comp
              (liftAlgClosureEquiv.{u, v} k).symm.toRingHom).toAlgebra
          have hE_Ω : IsFunctionField (LiftAlgClosure.{u, v} k) E :=
            PrimeCorrField.isFunctionField vnc hFbar hFbar
          have hcompat_E : ∀ c : LiftAlgClosure.{u, v} k,
              algebraMap (LiftAlgClosure.{u, v} k) E c =
                @algebraMap (AlgebraicClosure k) E _ _ alg_k (liftAlgClosureEquiv.{u, v} k c) :=
            fun c ↦ by
              change algebraMap (LiftAlgClosure.{u, v} k) E c =
                algebraMap (LiftAlgClosure.{u, v} k) E
                  ((liftAlgClosureEquiv.{u, v} k).symm (liftAlgClosureEquiv.{u, v} k c))
              rw [(liftAlgClosureEquiv.{u, v} k).symm_apply_apply]
          have hE_k : @IsFunctionField (AlgebraicClosure k) E _ _ alg_k :=
            @isFunctionField_of_baseRingEquiv (LiftAlgClosure.{u, v} k) (AlgebraicClosure k) E
              _ _ _ _ alg_k (liftAlgClosureEquiv.{u, v} k) (fun c ↦ (hcompat_E c).symm) hE_Ω
          let ι₁_k : @AlgHom (AlgebraicClosure k) Fbar E _ _ _ _ alg_k :=
            { (PrimeCorrField.leftHom vnc).toRingHom with
              commutes' := fun c ↦ by
                rw [← (liftAlgClosureEquiv.{u, v} k).apply_symm_apply c,
                  ← algebraMap_liftAlgClosureGeom hF hex, RingEquiv.refl_apply]
                exact (PrimeCorrField.leftHom vnc).commutes
                  ((liftAlgClosureEquiv.{u, v} k).symm c) }
          let ι₂_k : @AlgHom (AlgebraicClosure k) Fbar E _ _ _ _ alg_k :=
            { (PrimeCorrField.rightHom vnc).toRingHom with
              commutes' := fun c ↦ by
                rw [← (liftAlgClosureEquiv.{u, v} k).apply_symm_apply c,
                  ← algebraMap_liftAlgClosureGeom hF hex, RingEquiv.refl_apply]
                exact (PrimeCorrField.rightHom vnc).commutes
                  ((liftAlgClosureEquiv.{u, v} k).symm c) }
          have hfd₁ : FiniteDimensional ι₁_k.fieldRange E :=
            @finiteDimensional_fieldRange_of_lift k F _ _ _ _ hF hex E _ _ alg_k hE_Ω
              (PrimeCorrField.leftHom vnc) ι₁_k (fun _ ↦ rfl)
          have hfd₂ : FiniteDimensional ι₂_k.fieldRange E :=
            @finiteDimensional_fieldRange_of_lift k F _ _ _ _ hF hex E _ _ alg_k hE_Ω
              (PrimeCorrField.rightHom vnc) ι₂_k (fun _ ↦ rfl)
          have hΦ_v := @corrZeroConjEnd_spanCorr k F _ _ _ _ hF hex E _ _ alg_k hcompat_E hE_k hE_Ω
            ι₁_k ι₂_k hfd₁ hfd₂
          have hspan_eq : spanCorr hFbar hFbar hE_Ω (PrimeCorrField.leftHom vnc)
              (PrimeCorrField.rightHom vnc) =
              spanCorr hFbar hFbar hE_Ω
                { ι₁_k.toRingHom with
                  commutes' := fun c ↦ by
                    rw [hcompat_E c]; exact ι₁_k.commutes (liftAlgClosureEquiv.{u, v} k c) }
                { ι₂_k.toRingHom with
                  commutes' := fun c ↦ by
                    rw [hcompat_E c]; exact ι₂_k.commutes (liftAlgClosureEquiv.{u, v} k c) } :=
            congrArg₂ (spanCorr hFbar hFbar hE_Ω) (AlgHom.ext fun _ ↦ rfl) (AlgHom.ext fun _ ↦ rfl)
          change corrZeroConjEnd hF hex (toPicZeroRingHom hFbar _) ∈ _
          rw [hspan_eq, hΦ_v]
          exact Subring.subset_closure
            ⟨E, inferInstance, alg_k, hE_k, ι₁_k, ι₂_k, hfd₁, hfd₂, rfl⟩
    · rw [Subring.closure_le]
      rintro f ⟨E, _, _, hE, ι₁, ι₂, _, _, rfl⟩
      let _ : Algebra (LiftAlgClosure.{u, v} k) E := liftAlgClosureAlgebra E
      let ι₁_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
        { ι₁.toRingHom with commutes' := fun c ↦ ι₁.commutes (liftAlgClosureEquiv.{u, v} k c) }
      let ι₂_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
        { ι₂.toRingHom with commutes' := fun c ↦ ι₂.commutes (liftAlgClosureEquiv.{u, v} k c) }
      exact ⟨spanCorr hFbar hFbar (isFunctionField_liftAlgClosure hE) ι₁_Ω ι₂_Ω,
        corrZeroConjEnd_spanCorr hF hex (fun _ ↦ rfl) hE (isFunctionField_liftAlgClosure hE) ι₁ ι₂⟩
  exact (RingEquiv.ofBijective Φ.rangeRestrict
    ⟨fun a b h ↦ hΦ_inj (congrArg Subtype.val h), Φ.rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr hrange_eq)

/-- `divCorrEquivCorrZero` sends every `spanCorr` to `CastelnuovoCorrespondence.mkSpanCorr`. -/
theorem divCorrEquivCorrZero_spanCorr {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {E : Type (max u v)} [Field E] [Algebra (AlgebraicClosure k) E]
    (hE : IsFunctionField (AlgebraicClosure k) E)
    (ι₁ ι₂ : GeomFunctionField k F hF hex →ₐ[AlgebraicClosure k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E] :
    let Fbar := GeomFunctionField k F hF hex
    let _ : Algebra (LiftAlgClosure.{u, v} k) E := liftAlgClosureAlgebra E
    let hFbar := isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex)
    let ι₁_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
      { ι₁.toRingHom with commutes' := fun c ↦ ι₁.commutes (liftAlgClosureEquiv.{u, v} k c) }
    let ι₂_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
      { ι₂.toRingHom with commutes' := fun c ↦ ι₂.commutes (liftAlgClosureEquiv.{u, v} k c) }
    divCorrEquivCorrZero hF hex
        (spanCorr hFbar hFbar (isFunctionField_liftAlgClosure hE) ι₁_Ω ι₂_Ω) =
      mkSpanCorr hF hex hE ι₁ ι₂ := by
  dsimp only
  let _ : Algebra (LiftAlgClosure.{u, v} k) E := liftAlgClosureAlgebra E
  apply corrZeroToEnd_injective hF hex
  change corrZeroConjEnd hF hex
    (toPicZeroRingHom (isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex))
      _) = spanPicZeroEnd (isFunctionField_geomFunctionField hF hex) hE ι₁ ι₂
  exact corrZeroConjEnd_spanCorr hF hex (fun _ ↦ rfl) hE (isFunctionField_liftAlgClosure hE) ι₁ ι₂

/-- Canonical Rosati involution `[StarRing (CastelnuovoCorrespondence.CorrZero hF hex)]`
transported from `DivCorr` along `divCorrEquivCorrZero`. -/
noncomputable instance instStarRingCorrZero {k : Type u} {F : Type v}
    [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    StarRing (CorrZero hF hex) :=
  let e := divCorrEquivCorrZero hF hex
  { star := fun ξ ↦ e (star (e.symm ξ))
    star_involutive := fun ξ ↦ by simp [e]
    star_mul := fun ξ η ↦ by simp [e, map_mul, star_mul]
    star_add := fun ξ η ↦ by simp [e, map_add, star_add] }

/-- Additive Rosati trace `d' : CastelnuovoCorrespondence.CorrZero hF hex →+ ℤ`. -/
noncomputable def corrZeroRosatiTrace {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    CorrZero hF hex →+ ℤ :=
  (rosatiTrace (isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex))).comp
    (divCorrEquivCorrZero hF hex).symm.toRingHom.toAddMonoidHom

/-- **Strict Rosati Positivity on `CastelnuovoCorrespondence.CorrZero`**: for every perfect field
`k` (in particular `ZMod ℓ`), every algebraic function field `F / k` with exact constant field `k`,
and every nonzero `ξ : CorrZero hF hex`, `0 < corrZeroRosatiTrace hF hex (star ξ * ξ)`. -/
theorem corrZeroRosatiTrace_pos {k : Type u} {F : Type v} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (ξ : CorrZero hF hex) (hξ : ξ ≠ 0) :
    0 < corrZeroRosatiTrace hF hex (star ξ * ξ) := by
  let hFbar := isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex)
  let e := divCorrEquivCorrZero hF hex
  have he_ne : e.symm ξ ≠ 0 := fun h0 ↦ hξ (e.symm.injective (h0.trans (map_zero e.symm).symm))
  have h1 : e.symm (star ξ * ξ) = star (e.symm ξ) * e.symm ξ := by
    rw [map_mul]; congr 1
    change e.symm (e (star (e.symm ξ))) = star (e.symm ξ)
    exact e.symm_apply_apply _
  change 0 < rosatiTrace hFbar (e.symm (star ξ * ξ))
  rw [h1]
  exact rosatiTrace_pos hFbar (e.symm ξ) he_ne

/-- Rosati involution swaps the two projections of any span generator `mkSpanCorr`. -/
@[simp]
theorem star_mkSpanCorr {k : Type u} {F : Type v} [Field k] [PerfectField k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {E : Type (max u v)} [Field E] [Algebra (AlgebraicClosure k) E]
    (hE : IsFunctionField (AlgebraicClosure k) E)
    (ι₁ ι₂ : GeomFunctionField k F hF hex →ₐ[AlgebraicClosure k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E] :
    star (mkSpanCorr hF hex hE ι₁ ι₂) = mkSpanCorr hF hex hE ι₂ ι₁ := by
  let Fbar := GeomFunctionField k F hF hex
  let _ : Algebra (LiftAlgClosure.{u, v} k) E := liftAlgClosureAlgebra E
  let hFbar := isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex)
  let ι₁_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
    { ι₁.toRingHom with commutes' := fun c ↦ ι₁.commutes (liftAlgClosureEquiv.{u, v} k c) }
  let ι₂_Ω : Fbar →ₐ[LiftAlgClosure.{u, v} k] E :=
    { ι₂.toRingHom with commutes' := fun c ↦ ι₂.commutes (liftAlgClosureEquiv.{u, v} k c) }
  let e := divCorrEquivCorrZero hF hex
  change e (star (e.symm (mkSpanCorr hF hex hE ι₁ ι₂))) = mkSpanCorr hF hex hE ι₂ ι₁
  rw [← divCorrEquivCorrZero_spanCorr hF hex hE ι₁ ι₂, e.symm_apply_apply,
    star_spanCorr hFbar (isFunctionField_liftAlgClosure hE) ι₁_Ω ι₂_Ω,
    divCorrEquivCorrZero_spanCorr hF hex hE ι₂ ι₁]

/-- The Rosati involution of an automorphism correspondence `autCorr hF hex σ` is
`autCorr hF hex σ⁻¹`. -/
@[simp]
theorem star_autCorr {k : Type u} {F : Type v} [Field k] [PerfectField k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (σ : F ≃ₐ[k] F) :
    star (autCorr hF hex σ) = autCorr hF hex σ⁻¹ := by
  let Fbar := GeomFunctionField k F hF hex
  let hFbar_k := isFunctionField_geomFunctionField hF hex
  let hFbar := isFunctionField_liftAlgClosure hFbar_k
  let σbar := geomBaseChangeAut hF hex σ
  let σbar_Ω : Fbar ≃ₐ[LiftAlgClosure.{u, v} k] Fbar :=
    { σbar.toRingEquiv with commutes' := fun c ↦ σbar.commutes (liftAlgClosureEquiv.{u, v} k c) }
  have hinv_eq : geomBaseChangeAut hF hex σ⁻¹ = σbar.symm := by
    apply AlgEquiv.ext; intro z
    let j := RingEquiv.ofBijective
      (algebraMap (F ⊗[k] AlgebraicClosure k) Fbar)
      (algebraMap_tensor_geomFunctionField_bijective hF hex)
    obtain ⟨t, rfl⟩ := j.surjective z
    apply σbar.injective
    rw [σbar.apply_symm_apply]
    induction t using TensorProduct.inductionOn with
    | tmul a c =>
      change σbar (geomBaseChangeAut hF hex σ⁻¹ (j (a ⊗ₜ[k] c))) = j (a ⊗ₜ[k] c)
      change j ((Algebra.TensorProduct.congr σ AlgEquiv.refl)
        (j.symm (j ((Algebra.TensorProduct.congr σ⁻¹ AlgEquiv.refl)
          (j.symm (j (a ⊗ₜ[k] c))))))) = j (a ⊗ₜ[k] c)
      rw [j.symm_apply_apply, j.symm_apply_apply]
      change j (σ (σ.symm a) ⊗ₜ[k] c) = j (a ⊗ₜ[k] c)
      rw [σ.apply_symm_apply]
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  let _ := finiteDimensional_algEquiv_fieldRange σbar
  let _ := finiteDimensional_algEquiv_fieldRange (geomBaseChangeAut hF hex σ⁻¹)
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure k) Fbar
  let e := divCorrEquivCorrZero hF hex
  have hσ_eq : autCorr hF hex σ = e (autDivCorr hFbar σbar_Ω) :=
    (divCorrEquivCorrZero_spanCorr hF hex hFbar_k σbar.toAlgHom
      (AlgHom.id (AlgebraicClosure k) Fbar)).symm
  have hσinv_eq : autCorr hF hex σ⁻¹ = e (autDivCorr hFbar σbar_Ω⁻¹) := by
    have h1 := divCorrEquivCorrZero_spanCorr hF hex hFbar_k
      (geomBaseChangeAut hF hex σ⁻¹).toAlgHom (AlgHom.id (AlgebraicClosure k) Fbar)
    dsimp only at h1
    change mkSpanCorr hF hex hFbar_k (geomBaseChangeAut hF hex σ⁻¹).toAlgHom
      (AlgHom.id (AlgebraicClosure k) Fbar) = _
    rw [← h1]
    exact congrArg e (congrArg (fun f ↦ spanCorr hFbar hFbar hFbar f (AlgHom.id _ _))
      (AlgHom.ext fun z ↦ AlgEquiv.congr_fun hinv_eq z))
  change e (star (e.symm (autCorr hF hex σ))) = autCorr hF hex σ⁻¹
  rw [hσ_eq, e.symm_apply_apply, star_autDivCorr hFbar σbar_Ω, ← hσinv_eq]

/-- Over a prime field `ZMod ℓ`, the Rosati involution sends the relative `ℓ`-power Frobenius
correspondence `frobCorr hF hex` to the Verschiebung correspondence `verschiebungCorr hF hex`. -/
@[simp]
theorem star_frobCorr {ℓ : ℕ} [Fact ℓ.Prime] {F : Type v} [Field F] [Algebra (ZMod ℓ) F]
    (hF : IsFunctionField (ZMod ℓ) F) (hex : IsIntegrallyClosedIn (ZMod ℓ) F) :
    star (frobCorr hF hex) = verschiebungCorr hF hex := by
  let _ := (finrank_and_purelyInseparable_geomRelFrobenius hF hex).1
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
    (GeomFunctionField (ZMod ℓ) F hF hex)
  exact star_mkSpanCorr hF hex (isFunctionField_geomFunctionField hF hex)
    (geomRelFrobeniusAlgHom hF hex)
    (AlgHom.id (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))

/-- Over `ZMod ℓ`, `star (verschiebungCorr hF hex) = frobCorr hF hex`. -/
@[simp]
theorem star_verschiebungCorr {ℓ : ℕ} [Fact ℓ.Prime] {F : Type v} [Field F] [Algebra (ZMod ℓ) F]
    (hF : IsFunctionField (ZMod ℓ) F) (hex : IsIntegrallyClosedIn (ZMod ℓ) F) :
    star (verschiebungCorr hF hex) = frobCorr hF hex := by
  rw [← star_frobCorr hF hex, star_star]

end CorrZeroSpecialization

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
