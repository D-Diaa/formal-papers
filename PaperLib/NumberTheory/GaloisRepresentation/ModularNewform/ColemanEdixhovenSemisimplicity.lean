module

public import Mathlib.Algebra.Module.End
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ColemanEdixhovenCore
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Differential
public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
public import TauCeti.FieldTheory.FunctionField.Consequences.Nonspecial
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.FractionField
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.RiemannRoch
public import TauCeti.FieldTheory.FunctionField.Differential.Residue
public import TauCeti.FieldTheory.FunctionField.Differential.TraceResidue
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.RingTheory.Derivation.BaseChange
public import TauCeti.RingTheory.Derivation.Localization

import Mathlib.FieldTheory.Separable
import TauCeti.FieldTheory.FunctionField.Differential.LocalComponent
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Coleman–Edixhoven Weight-Two Semisimplicity Obstruction Engine

Geometric function-field, correspondence, horizontal-derivation residue, and formal Tate curve
machinery completing Coleman and Edixhoven's (1998) weight-two Frobenius semisimplicity obstruction
under standard Lean axioms on top of `ColemanEdixhovenCore`:
1. Functorial `Pic⁰` correspondences (`CorrZero`, `frobeniusCorr`) and principality from
   `E₁ * Frob^s = ℓ^{s/2} • E₁`.
2. Nonspecial degree-`g` divisor representation and mod-`ℓ` tube pinning.
3. Characteristic-`0` horizontal `dlog` Residue Theorem on constant extensions.
4. Formal Tate curve canonical differential bridge, bounded `ℓ`-denominators from principal
   divisor pullback, and conditional closure of `coleman_edixhoven_weight_two`.

## References
* R. F. Coleman and B. Edixhoven, Math. Ann. **310** (1998), 119–127.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009).
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry CongruenceSubgroup HeckeRing.GL2 IsDedekindDomain
open Matrix.SpecialLinearGroup PowerSeries UpperHalfPlane
open scoped BigOperators IntermediateField LaurentSeries MatrixGroups ModularForm NumberField
  TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity

universe u v

/-! ### 3a. Degree-Zero Picard Correspondences `CorrZero` & Relative Frobenius `frobeniusCorr` -/

section CorrZeroAndFrobenius

/-- Subgroup of principal divisors inside `Divisor k F`. -/
noncomputable def principalDivisorSubgroup (k : Type u) (F : Type v) [Field k] [Field F]
    [Algebra k F] : AddSubgroup (Divisor k F) :=
  AddSubgroup.closure
    {D : Divisor k F | ∃ (hF : IsFunctionField k F) (z : Fˣ), Divisor.principal hF z = D}

private theorem mem_principalDivisorSubgroup_iff {k : Type u} {F : Type v} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {D : Divisor k F} :
    D ∈ principalDivisorSubgroup k F ↔ ∃ z : Fˣ, Divisor.principal hF z = D := by
  have hset : {D : Divisor k F | ∃ (hF' : IsFunctionField k F) (z : Fˣ),
      Divisor.principal hF' z = D} = ((Place.orderSystem hF).principalSubgroup : Set _) := by
    ext E; rw [SetLike.mem_coe, Divisor.mem_principalSubgroup_iff hF]
    exact ⟨fun ⟨_, z, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨hF, z, hz⟩⟩
  rw [principalDivisorSubgroup, hset, AddSubgroup.closure_eq, Divisor.mem_principalSubgroup_iff hF]

/-- Degree-zero Picard group `Pic⁰(F / k)` of a function field `F / k`. -/
noncomputable abbrev PicZero (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F] : Type v :=
  (Divisor.degree (k := k) (F := F)).ker ⧸
    (principalDivisorSubgroup k F).comap (Divisor.degree (k := k) (F := F)).ker.subtype

/-- Class in `PicZero k F` of a degree-zero divisor `D : Divisor k F`. -/
@[expose]
noncomputable def picZeroMk {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (D : Divisor k F) (hdeg : Divisor.degree D = 0) : PicZero k F :=
  QuotientAddGroup.mk ⟨D, hdeg⟩

theorem picZeroMk_sub {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (D₁ D₂ : Divisor k F) (h₁ : Divisor.degree D₁ = 0) (h₂ : Divisor.degree D₂ = 0) :
    picZeroMk (D₁ - D₂) (by rw [Divisor.degree_sub, h₁, h₂, sub_self]) =
      picZeroMk D₁ h₁ - picZeroMk D₂ h₂ := rfl

theorem picZeroMk_nsmul {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (n : ℕ) (D : Divisor k F) (hD : Divisor.degree D = 0) :
    picZeroMk (n • D) (by rw [← natCast_zsmul, Divisor.degree_zsmul, hD, mul_zero]) =
      n • picZeroMk D hD := rfl

theorem picZeroMk_eq_zero_iff {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {D : Divisor k F} (hdeg : Divisor.degree D = 0) :
    picZeroMk D hdeg = 0 ↔ ∃ z : Fˣ, Divisor.principal hF z = D := by
  rw [picZeroMk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
    mem_principalDivisorSubgroup_iff hF]

/-- Ring of functorial degree-zero Picard correspondences on `F / k`, acting on
`PicZero K (FractionRing (K ⊗[k] F))` across perfect constant field extensions `K / k`. -/
@[ext]
structure CorrZero (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F] where
  /-- Component endomorphism on `PicZero K (FractionRing (K ⊗[k] F))`. -/
  toEnd : ∀ (K : Type v) [Field K] [PerfectField K] [Algebra k K] [IsDomain (K ⊗[k] F)],
    AddMonoid.End (PicZero K (FractionRing (K ⊗[k] F)))

namespace CorrZero

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

noncomputable instance : Ring (CorrZero k F) where
  zero := ⟨fun _ _ _ _ _ ↦ 0⟩; one := ⟨fun _ _ _ _ _ ↦ 1⟩
  add a b := ⟨fun K _ _ _ _ ↦ a.toEnd K + b.toEnd K⟩
  neg a := ⟨fun K _ _ _ _ ↦ -a.toEnd K⟩
  mul a b := ⟨fun K _ _ _ _ ↦ a.toEnd K * b.toEnd K⟩
  nsmul n a := ⟨fun K _ _ _ _ ↦ n • a.toEnd K⟩
  zsmul n a := ⟨fun K _ _ _ _ ↦ n • a.toEnd K⟩
  nsmul_zero a := by
    apply CorrZero.ext; funext K _ _ _ _; exact zero_nsmul (a.toEnd K)
  nsmul_succ n a := by
    apply CorrZero.ext; funext K _ _ _ _; exact succ_nsmul (a.toEnd K) n
  zsmul_zero' a := by
    apply CorrZero.ext; funext K _ _ _ _; exact SubNegMonoid.zsmul_zero' (a.toEnd K)
  zsmul_succ' n a := by
    apply CorrZero.ext; funext K _ _ _ _; exact SubNegMonoid.zsmul_succ' n (a.toEnd K)
  zsmul_neg' n a := by
    apply CorrZero.ext; funext K _ _ _ _; exact SubNegMonoid.zsmul_neg' n (a.toEnd K)
  add_assoc a b c := by
    apply CorrZero.ext; funext K _ _ _ _; exact add_assoc (a.toEnd K) (b.toEnd K) (c.toEnd K)
  zero_add a := by
    apply CorrZero.ext; funext K _ _ _ _; exact zero_add (a.toEnd K)
  add_zero a := by
    apply CorrZero.ext; funext K _ _ _ _; exact add_zero (a.toEnd K)
  add_comm a b := by
    apply CorrZero.ext; funext K _ _ _ _; exact add_comm (a.toEnd K) (b.toEnd K)
  neg_add_cancel a := by
    apply CorrZero.ext; funext K _ _ _ _; exact neg_add_cancel (a.toEnd K)
  left_distrib a b c := by
    apply CorrZero.ext; funext K _ _ _ _
    exact AddMonoidHom.ext fun x ↦ map_add (a.toEnd K) (b.toEnd K x) (c.toEnd K x)
  right_distrib a b c := by
    apply CorrZero.ext; funext K _ _ _ _
    exact AddMonoidHom.ext fun _ ↦ rfl
  zero_mul a := by
    apply CorrZero.ext; funext K _ _ _ _; exact zero_mul (a.toEnd K)
  mul_zero a := by
    apply CorrZero.ext; funext K _ _ _ _; exact mul_zero (a.toEnd K)
  mul_assoc a b c := by
    apply CorrZero.ext; funext K _ _ _ _; exact mul_assoc (a.toEnd K) (b.toEnd K) (c.toEnd K)
  one_mul a := by
    apply CorrZero.ext; funext K _ _ _ _; exact one_mul (a.toEnd K)
  mul_one a := by
    apply CorrZero.ext; funext K _ _ _ _; exact mul_one (a.toEnd K)

@[simp]
theorem toEnd_mul_apply (a b : CorrZero k F) (K : Type v) [Field K] [PerfectField K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (x : PicZero K (FractionRing (K ⊗[k] F))) :
    (a * b).toEnd K x = a.toEnd K (b.toEnd K x) := rfl

@[simp]
theorem toEnd_nsmul_apply (n : ℕ) (a : CorrZero k F) (K : Type v) [Field K] [PerfectField K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] (x : PicZero K (FractionRing (K ⊗[k] F))) :
    (n • a).toEnd K x = n • a.toEnd K x := rfl

end CorrZero

private noncomputable def semilinearPicZeroEnd {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hFE : IsFunctionField K E) (σ : K ≃+* K) (τ : E ≃+* E)
    (hcomm : ∀ c, τ (algebraMap K E c) = algebraMap K E (σ c)) : AddMonoid.End (PicZero K E) :=
  QuotientAddGroup.map _ _
    (((Finsupp.domCongr (Place.equivOfRingEquiv σ τ hcomm)).toAddMonoidHom.comp
        (Divisor.degree (k := K) (F := E)).ker.subtype).codRestrict
      (Divisor.degree (k := K) (F := E)).ker fun D ↦ by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddSubgroup.coe_subtype, Divisor.degree_domCongr_equivOfRingEquiv]
        exact D.2)
    (fun x hmem ↦ by
      rcases x with ⟨D, _⟩; rw [AddSubgroup.mem_comap] at hmem ⊢
      change D ∈ principalDivisorSubgroup K E at hmem
      change Finsupp.domCongr (Place.equivOfRingEquiv σ τ hcomm) D ∈ principalDivisorSubgroup K E
      rw [mem_principalDivisorSubgroup_iff hFE] at hmem ⊢
      obtain ⟨z, rfl⟩ := hmem
      exact ⟨Units.map (τ : E →* E) z,
        (Divisor.domCongr_equivOfRingEquiv_principal σ τ hcomm hFE hFE z).symm⟩)

private theorem semilinearPicZeroEnd_picZeroMk {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hFE : IsFunctionField K E) (σ : K ≃+* K) (τ : E ≃+* E)
    (hcomm : ∀ c, τ (algebraMap K E c) = algebraMap K E (σ c))
    (D : Divisor K E) (hdeg : Divisor.degree D = 0) :
    semilinearPicZeroEnd hFE σ τ hcomm (picZeroMk D hdeg) =
      picZeroMk (Finsupp.domCongr (Place.equivOfRingEquiv σ τ hcomm) D)
        (by rw [Divisor.degree_domCongr_equivOfRingEquiv, hdeg]) := rfl

private noncomputable def zmodFrobeniusAlgEquiv (ℓ : ℕ) [Fact ℓ.Prime] (K : Type*) [Field K]
    [PerfectField K] [Algebra (ZMod ℓ) K] : K ≃ₐ[ZMod ℓ] K :=
  let _ : CharP K ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) K).injective ℓ
  let _ : ExpChar K ℓ := .prime Fact.out
  { __ := frobeniusEquiv K ℓ
    commutes' c := by
      change (algebraMap (ZMod ℓ) K c) ^ ℓ = algebraMap (ZMod ℓ) K c
      rw [← map_pow, ZMod.pow_card] }

/-- Semilinear `ℓ`-Frobenius automorphism `c ⊗ f ↦ c^ℓ ⊗ f` on `FractionRing (K ⊗[ZMod ℓ] F)` for a
perfect field `K` over `ZMod ℓ`. -/
noncomputable def coeffFrobeniusEquiv (ℓ : ℕ) [Fact ℓ.Prime] (F : Type v) [Field F]
    [Algebra (ZMod ℓ) F] (K : Type v) [Field K] [PerfectField K] [Algebra (ZMod ℓ) K] :
    FractionRing (K ⊗[ZMod ℓ] F) ≃+* FractionRing (K ⊗[ZMod ℓ] F) :=
  let e : (K ⊗[ZMod ℓ] F) ≃+* (K ⊗[ZMod ℓ] F) :=
    (Algebra.TensorProduct.congr (zmodFrobeniusAlgEquiv ℓ K)
      (AlgEquiv.refl : F ≃ₐ[ZMod ℓ] F)).toRingEquiv
  IsFractionRing.ringEquivOfRingEquiv e

@[simp]
theorem coeffFrobeniusEquiv_algebraMap {ℓ : ℕ} [Fact ℓ.Prime] (F : Type v) [Field F]
    [Algebra (ZMod ℓ) F] (K : Type v) [Field K] [PerfectField K] [Algebra (ZMod ℓ) K]
    (c : K) (x : F) :
    coeffFrobeniusEquiv ℓ F K
        (algebraMap (K ⊗[ZMod ℓ] F) (FractionRing (K ⊗[ZMod ℓ] F)) (c ⊗ₜ[ZMod ℓ] x)) =
      algebraMap (K ⊗[ZMod ℓ] F) (FractionRing (K ⊗[ZMod ℓ] F)) ((c ^ ℓ) ⊗ₜ[ZMod ℓ] x) := by
  rw [coeffFrobeniusEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl

private theorem coeffFrobeniusEquiv_algebraMap_left {ℓ : ℕ} [Fact ℓ.Prime] (F : Type v) [Field F]
    [Algebra (ZMod ℓ) F] (K : Type v) [Field K] [PerfectField K] [Algebra (ZMod ℓ) K] (c : K) :
    coeffFrobeniusEquiv ℓ F K (algebraMap K (FractionRing (K ⊗[ZMod ℓ] F)) c) =
      algebraMap K (FractionRing (K ⊗[ZMod ℓ] F)) ((zmodFrobeniusAlgEquiv ℓ K).toRingEquiv c) := by
  simp_rw [IsScalarTower.algebraMap_apply K (K ⊗[ZMod ℓ] F) (FractionRing (K ⊗[ZMod ℓ] F)),
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [coeffFrobeniusEquiv_algebraMap]; rfl

section TensorRightInstances

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- `FractionRing (K ⊗[k] F)` is a function field over `K` whenever `F / k` is. -/
theorem isFunctionField_fractionRing_tensorProduct {k : Type u} {F : Type v} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] : IsFunctionField K (FractionRing (K ⊗[k] F)) := by
  set A := K ⊗[k] F; set E := FractionRing A
  have H_disj : (IsScalarTower.toAlgHom k K E).fieldRange.LinearDisjoint F := by
    let i := IsScalarTower.toAlgHom k A E
    have H := (Subalgebra.LinearDisjoint.include_range k K F).map i (IsFractionRing.injective A E)
    rw [IntermediateField.linearDisjoint_iff, AlgHom.fieldRange_toSubalgebra]
    simpa only [← AlgHom.range_comp,
      show i.comp Algebra.TensorProduct.includeLeft = IsScalarTower.toAlgHom k K E from
        AlgHom.toRingHom_injective (IsScalarTower.algebraMap_eq K A E).symm,
      show i.comp Algebra.TensorProduct.includeRight = IsScalarTower.toAlgHom k F E from
        AlgHom.toRingHom_injective (IsScalarTower.algebraMap_eq F A E).symm] using H
  have hcomp_top : constantCompositum F K E = ⊤ := by
    rw [constantCompositum_def]
    have hs : (algebraMap A E).range =
        Subring.closure (Set.range (algebraMap F E) ∪ Set.range (algebraMap K E)) := by
      rw [RingHom.range_eq_map, ← Algebra.TensorProduct.closure_range_union_range_eq_top k K F,
        RingHom.map_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp,
        show (algebraMap A E) ∘ (Algebra.TensorProduct.includeLeft : K →ₐ[k] A) = algebraMap K E
          from funext fun x ↦ (IsScalarTower.algebraMap_apply K A E x).symm,
        show (algebraMap A E) ∘ (Algebra.TensorProduct.includeRight : F →ₐ[k] A) = algebraMap F E
          from funext fun x ↦ (IsScalarTower.algebraMap_apply F A E x).symm, Set.union_comm]
    apply IntermediateField.toSubfield_injective
    rw [IntermediateField.adjoin_toSubfield,
      ← IsFractionRing.ringHom_fieldRange_eq_of_comp_eq_of_range_eq
        (f := RingHom.id E) (g := algebraMap A E) rfl hs]
    exact RingHom.fieldRange_eq_top_iff.mpr Function.surjective_id
  exact hF.of_constantCompositum_eq_top_of_linearDisjoint H_disj hcomp_top

end TensorRightInstances

/-- Geometric `ℓ`-Frobenius correspondence in `CorrZero (ZMod ℓ) F` on a curve over `ZMod ℓ`. -/
noncomputable def frobeniusCorr (ℓ : ℕ) [Fact ℓ.Prime] (F : Type v) [Field F]
    [Algebra (ZMod ℓ) F] : CorrZero (ZMod ℓ) F where
  toEnd K _ _ _ _ := by
    classical
    exact if hF : IsFunctionField (ZMod ℓ) F then
      semilinearPicZeroEnd (isFunctionField_fractionRing_tensorProduct hF K)
        (zmodFrobeniusAlgEquiv ℓ K).toRingEquiv (coeffFrobeniusEquiv ℓ F K)
        (coeffFrobeniusEquiv_algebraMap_left F K)
    else 0

/-- Iterating `frobeniusCorr ℓ F` `s` times sends `[Q_q] - [Q_∞]` to `[Q_s] - [Q_∞]` whenever
`(coeffFrobeniusEquiv)^[s]` transports `Q_q` to `Q_s` and fixes `Q_∞`. -/
theorem frobeniusCorr_pow_cusp_diff {ℓ : ℕ} [Fact ℓ.Prime] {F : Type v} [Field F]
    [Algebra (ZMod ℓ) F] (hF : IsFunctionField (ZMod ℓ) F)
    (K : Type v) [Field K] [PerfectField K] [Algebra (ZMod ℓ) K] [IsDomain (K ⊗[ZMod ℓ] F)]
    {Q_q Q_s Q_inf : Place K (FractionRing (K ⊗[ZMod ℓ] F))}
    (hQq : Q_q.degree = 1) (hQs : Q_s.degree = 1) (hQinf : Q_inf.degree = 1) (s : ℕ)
    (hshift : ∀ g : FractionRing (K ⊗[ZMod ℓ] F),
      g ∈ Q_q.integers ↔ (coeffFrobeniusEquiv ℓ F K)^[s] g ∈ Q_s.integers)
    (hinf : ∀ g : FractionRing (K ⊗[ZMod ℓ] F),
      g ∈ Q_inf.integers ↔ coeffFrobeniusEquiv ℓ F K g ∈ Q_inf.integers) :
    ((frobeniusCorr ℓ F ^ s).toEnd K)
        (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf) (by simp [hQq, hQinf])) =
      picZeroMk (WeilDivisor.ofPoint Q_s - WeilDivisor.ofPoint Q_inf) (by simp [hQs, hQinf]) := by
  classical
  set σ := (zmodFrobeniusAlgEquiv ℓ K).toRingEquiv
  set τ := coeffFrobeniusEquiv ℓ F K
  set e := Place.equivOfRingEquiv σ τ (coeffFrobeniusEquiv_algebraMap_left F K)
  have he_int : ∀ (P : Place K (FractionRing (K ⊗[ZMod ℓ] F))) (w : _),
      w ∈ (e P).integers ↔ τ.symm w ∈ P.integers := fun P w ↦ by
    rw [Place.mem_integers_iff, Place.mem_integers_iff, Place.valuation_equivOfRingEquiv]
  have hinf_fix : e Q_inf = Q_inf := Place.eq_of_integers_le fun z hz ↦ by
    rw [he_int, hinf, RingEquiv.apply_symm_apply] at hz; exact hz
  have hstep : ∀ (P : Place K (FractionRing (K ⊗[ZMod ℓ] F))) (hP : P.degree = 1),
      (frobeniusCorr ℓ F).toEnd K
        (picZeroMk (WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q_inf) (by simp [hP, hQinf])) =
      picZeroMk (WeilDivisor.ofPoint (e P) - WeilDivisor.ofPoint Q_inf)
        (by simp [e, Place.degree_equivOfRingEquiv, hP, hQinf]) := fun P hP ↦ by
    dsimp only [frobeniusCorr]; simp only [hF, ↓reduceDIte]
    rw [semilinearPicZeroEnd_picZeroMk]; congr 1
    simp only [map_sub, WeilDivisor.domCongr_ofPoint]
    change WeilDivisor.ofPoint (e P) - WeilDivisor.ofPoint (e Q_inf) = _
    rw [hinf_fix]
  have hiter_end : ∀ k, ∃ hPk : (e^[k] Q_q).degree = 1,
      ((frobeniusCorr ℓ F ^ k).toEnd K)
        (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf) (by simp [hQq, hQinf])) =
      picZeroMk (WeilDivisor.ofPoint (e^[k] Q_q) - WeilDivisor.ofPoint Q_inf)
        (by simp [hPk, hQinf]) := fun k ↦ by
    induction k with
    | zero => exact ⟨hQq, rfl⟩
    | succ k ih =>
      obtain ⟨hPk, heqk⟩ := ih
      refine ⟨by rw [Function.iterate_succ_apply']; simp [e, hPk], ?_⟩
      rw [pow_succ', CorrZero.toEnd_mul_apply, heqk, hstep _ hPk]
      simp only [Function.iterate_succ_apply']
  obtain ⟨_, heqs⟩ := hiter_end s
  have heq_s : e^[s] Q_q = Q_s := Place.eq_of_integers_le fun z hz ↦ by
    have hmem_iter : ∀ k (P : Place K _) (w : _),
        w ∈ P.integers ↔ (⇑τ)^[k] w ∈ (e^[k] P).integers := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => intro P w; rw [Function.iterate_succ_apply', he_int,
          Function.iterate_succ_apply', RingEquiv.symm_apply_apply, ← ih P]
    have hinv : ∀ k w, (⇑τ)^[k] ((⇑τ.symm)^[k] w) = w := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => intro w; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih,
          RingEquiv.apply_symm_apply]
    have hz' : (⇑τ)^[s] ((⇑τ.symm)^[s] z) ∈ (e^[s] Q_q).integers := by rwa [hinv]
    rw [← hmem_iter, hshift, hinv] at hz'; exact hz'
  rw [heqs]; congr 1; rw [heq_s]

/-- **Principality from the Mod-`ℓ` Hecke–Frobenius Relation**: if `E₁ * frobeniusCorr ℓ F ^ s =
(ℓ ^ (s / 2)) • E₁`, then `(ℓ ^ (s / 2)) • D_q - D_s` vanishes in `PicZero` and is principal. -/
theorem exists_principal_of_corrZero_frobenius_rel {ℓ : ℕ} [Fact ℓ.Prime] {F : Type v} [Field F]
    [Algebra (ZMod ℓ) F] (hF : IsFunctionField (ZMod ℓ) F)
    (K : Type v) [Field K] [PerfectField K] [Algebra (ZMod ℓ) K] [IsDomain (K ⊗[ZMod ℓ] F)]
    (E₁ : CorrZero (ZMod ℓ) F) (s : ℕ) (hrel : E₁ * frobeniusCorr ℓ F ^ s = (ℓ ^ (s / 2)) • E₁)
    {Q_q Q_s Q_inf : Place K (FractionRing (K ⊗[ZMod ℓ] F))}
    (hQq : Q_q.degree = 1) (hQs : Q_s.degree = 1) (hQinf : Q_inf.degree = 1)
    (hshift : ∀ g : FractionRing (K ⊗[ZMod ℓ] F),
      g ∈ Q_q.integers ↔ (coeffFrobeniusEquiv ℓ F K)^[s] g ∈ Q_s.integers)
    (hinf : ∀ g : FractionRing (K ⊗[ZMod ℓ] F),
      g ∈ Q_inf.integers ↔ coeffFrobeniusEquiv ℓ F K g ∈ Q_inf.integers)
    {D_q D_s : Divisor K (FractionRing (K ⊗[ZMod ℓ] F))}
    (hdeg_q : Divisor.degree D_q = 0) (hdeg_s : Divisor.degree D_s = 0)
    (hDq : picZeroMk D_q hdeg_q = E₁.toEnd K
      (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf) (by simp [hQq, hQinf])))
    (hDs : picZeroMk D_s hdeg_s = E₁.toEnd K
      (picZeroMk (WeilDivisor.ofPoint Q_s - WeilDivisor.ofPoint Q_inf) (by simp [hQs, hQinf]))) :
    picZeroMk ((ℓ ^ (s / 2)) • D_q - D_s)
        (by rw [Divisor.degree_sub, ← natCast_zsmul, Divisor.degree_zsmul, hdeg_q, hdeg_s]; simp) =
      0 ∧
    ∃ H_mod : (FractionRing (K ⊗[ZMod ℓ] F))ˣ,
      Divisor.principal (isFunctionField_fractionRing_tensorProduct hF K) H_mod =
        (ℓ ^ (s / 2)) • D_q - D_s := by
  have hfrob := frobeniusCorr_pow_cusp_diff hF K hQq hQs hQinf s hshift hinf
  have heval := congrArg (fun C : CorrZero (ZMod ℓ) F ↦
    C.toEnd K (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf)
      (by simp [hQq, hQinf]))) hrel
  simp only [CorrZero.toEnd_mul_apply, CorrZero.toEnd_nsmul_apply] at heval
  rw [hfrob, ← hDs, ← hDq] at heval
  have hdeg_mul : Divisor.degree ((ℓ ^ (s / 2)) • D_q) = 0 := by
    rw [← natCast_zsmul, Divisor.degree_zsmul, hdeg_q, mul_zero]
  have hpic0 : picZeroMk ((ℓ ^ (s / 2)) • D_q - D_s)
      (by rw [Divisor.degree_sub, hdeg_mul, hdeg_s, sub_self]) = 0 := by
    rw [picZeroMk_sub _ _ hdeg_mul hdeg_s, picZeroMk_nsmul _ _ hdeg_q, ← heval, sub_self]
  exact ⟨hpic0,
    (picZeroMk_eq_zero_iff (isFunctionField_fractionRing_tensorProduct hF K) _).mp hpic0⟩

end CorrZeroAndFrobenius

/-! ### 3b. Nonspecial Degree-`g` Divisor Representation & Mod-`ℓ` Tube Pinning -/

section NonspecialDivisorPinning

/-- **Reduced Nonspecial Divisors of Degree `g`**: from any set `T` of `≥ 2 * genus k F` rational
places on `F / k`, there is `S ⊆ T` of cardinality `genus k F` whose reduced divisor
`WeilDivisor.ofFinset S` has `deg = genus k F`, `dim = 1`, and `indexOfSpecialty = 0`. -/
theorem exists_ofFinset_degree_eq_genus_dim_eq_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {T : Finset (Place k F)}
    (hT : ∀ P ∈ T, P.degree = 1) (hcard : 2 * genus k F ≤ T.card) :
    ∃ S : Finset (Place k F), S ⊆ T ∧ S.card = genus k F ∧
      Divisor.degree (WeilDivisor.ofFinset S : Divisor k F) = genus k F ∧
      Divisor.dim (WeilDivisor.ofFinset S : Divisor k F) = 1 ∧
      Divisor.indexOfSpecialty (WeilDivisor.ofFinset S : Divisor k F) = 0 := by
  classical
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have hind : ∀ j ≤ genus k F, ∃ S : Finset (Place k F), S ⊆ T ∧ S.card = j ∧
      Divisor.degree (WeilDivisor.ofFinset S : Divisor k F) = j ∧
      Divisor.dim (W - WeilDivisor.ofFinset S) + j = genus k F := fun j ↦ by
    induction j with
    | zero =>
      intro _; refine ⟨∅, Finset.empty_subset T, rfl, by simp, ?_⟩; simpa using hW.dim_eq hF hex
    | succ j ih =>
      intro hj; obtain ⟨S, hST, hScard, hSdeg, hSdim⟩ := ih (by omega)
      have hdegW := hW.degree_eq hF hex
      have hsum : ∑ P ∈ T \ S, (P.degree : ℤ) = (T \ S).card := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        exact Finset.sum_congr rfl fun P hP ↦ by simp [hT P (Finset.sdiff_subset hP)]
      obtain ⟨P, hPTs, hlt⟩ := Divisor.exists_mem_dim_sub_ofPoint_lt hF
        (D := W - WeilDivisor.ofFinset S) (T := T \ S) (by omega) (by
          rw [hsum, Finset.card_sdiff_of_subset hST, hScard, Divisor.degree_sub, hdegW, hSdeg,
            isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex]; omega)
      have hPT : P ∈ T := (Finset.mem_sdiff.mp hPTs).1
      have hPS : P ∉ S := (Finset.mem_sdiff.mp hPTs).2
      have hle := Divisor.dim_le_dim_add_degree_sub hF
        (sub_le_self (W - WeilDivisor.ofFinset S) (WeilDivisor.ofPoint_nonneg P))
      simp only [Divisor.degree_sub, Divisor.degree_ofPoint, hT P hPT] at hle
      refine ⟨insert P S, Finset.insert_subset hPT hST, by simp [hPS, hScard], ?_, ?_⟩
      · rw [WeilDivisor.ofFinset_insert hPS, Divisor.degree_add, Divisor.degree_ofPoint,
          hT P hPT, hSdeg]; push_cast; ring
      · rw [WeilDivisor.ofFinset_insert hPS, add_comm (WeilDivisor.ofPoint P), ← sub_sub]; omega
  obtain ⟨S, hST, hScard, hSdeg, hSdim⟩ := hind (genus k F) le_rfl
  have hRR := Divisor.isRiemannRochDivisor_iff.mp hW (WeilDivisor.ofFinset S)
  have hdim : Divisor.dim (WeilDivisor.ofFinset S : Divisor k F) = 1 := by omega
  refine ⟨S, hST, hScard, hSdeg, hdim, ?_⟩; rw [Divisor.indexOfSpecialty_def, hdim, hSdeg]; omega

/-- **Riemann–Roch Effective Representation**: for `deg B = genus K E` and `deg D = 0`, there exist
`0 ≤ A` of degree `genus K E` and `H : Eˣ` with `D + B - A = Divisor.principal hFE H`. -/
theorem exists_effective_divisor_and_principal_of_degree_zero {K E : Type*} [Field K] [Field E]
    [Algebra K E] (hFE : IsFunctionField K E) {B D : Divisor K E}
    (hBdeg : Divisor.degree B = genus K E) (hDdeg : Divisor.degree D = 0) :
    ∃ (A : Divisor K E) (H : Eˣ),
      0 ≤ A ∧ Divisor.degree A = genus K E ∧ D + B - A = Divisor.principal hFE H := by
  have hdeg_DB : Divisor.degree (D + B) = genus K E := by
    rw [Divisor.degree_add, hDdeg, zero_add, hBdeg]
  have hdim_pos : 1 ≤ Divisor.dim (D + B) := by
    have := Divisor.degree_add_one_sub_genus_le_dim hFE (D + B); omega
  have hne_bot := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hFE (D + B)).mp hdim_pos
  rw [Submodule.ne_bot_iff] at hne_bot; obtain ⟨h, hh_mem, hh_ne⟩ := hne_bot
  set u : Eˣ := Units.mk0 h hh_ne
  refine ⟨Divisor.principal hFE u + (D + B), u⁻¹, (mem_riemannRochSpace_units_iff hFE).mp hh_mem,
    by rw [Divisor.degree_add, Divisor.degree_principal hFE u, zero_add, hdeg_DB], ?_⟩
  rw [Divisor.principal_inv]; abel

/-- **Mod-`ℓ` Nonspecial Divisor Uniqueness (Tube Pinning)**: if `D + B - A = div H` (`0 ≤ A`),
`red B ≥ 0` has `dim (red B) = 1`, and `picZeroMk (red D) _ = 0`, then `red A = red B`. -/
theorem eq_nonspecial_of_reduction_principal {K E K' E' : Type*} [Field K] [Field E] [Algebra K E]
    [Field K'] [Field E'] [Algebra K' E'] (hFE : IsFunctionField K E) (hFE' : IsFunctionField K' E')
    (red : Divisor K E →+ Divisor K' E') (hred_nonneg : ∀ C : Divisor K E, 0 ≤ C → 0 ≤ red C)
    (hred_prin : ∀ u : Eˣ, ∃ u' : E'ˣ, Divisor.principal hFE' u' = red (Divisor.principal hFE u))
    {B D A : Divisor K E} {H : Eˣ} (hA : 0 ≤ A) (hB' : 0 ≤ red B)
    (hB'_dim : Divisor.dim (red B) = 1) (hDBA : D + B - A = Divisor.principal hFE H)
    (hD'_deg : Divisor.degree (red D) = 0) (hD'_zero : picZeroMk (red D) hD'_deg = 0) :
    red A = red B := by
  obtain ⟨zD, hzD⟩ := (picZeroMk_eq_zero_iff hFE' hD'_deg).mp hD'_zero
  obtain ⟨zH, hzH⟩ := hred_prin H
  have hlin : (Place.orderSystem hFE').LinearlyEquivalent (red B) (red A) := by
    rw [Divisor.linearlyEquivalent_iff hFE']
    exact ⟨zH / zD, by rw [Divisor.principal_div, hzH, ← hDBA, map_sub, map_add, hzD]; abel⟩
  exact (Divisor.eq_of_linearlyEquivalent_of_dim_eq_one hFE' hB' (hred_nonneg A hA) hB'_dim
    hlin).symm

end NonspecialDivisorPinning

/-! ### 3c. Characteristic-`0` Horizontal `dlog` Residue Theorem -/

section HorizontalDlogResidueTheorem

private noncomputable def leftTensorDerivation {L K F : Type*} [CommRing L] [CommRing K]
    [CommRing F] [Algebra L K] [Algebra L F] (derK : Derivation L K K) :
    Derivation L (K ⊗[L] F) (K ⊗[L] F) where
  __ := LinearMap.rTensor F derK.toLinearMap
  map_one_eq_zero' := by simp [Algebra.TensorProduct.one_def]
  leibniz' a b := by
    induction a using TensorProduct.inductionOn with
    | add a₁ a₂ h₁ h₂ => simp only [add_mul, map_add, add_smul, smul_add, h₁, h₂]; abel
    | tmul c₁ x₁ =>
      induction b using TensorProduct.inductionOn with
      | add b₁ b₂ h₁ h₂ => simp only [mul_add, map_add, smul_add, add_smul, h₁, h₂]; abel
      | tmul c₂ x₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          Derivation.coeFn_coe, derK.leibniz, smul_eq_mul, TensorProduct.add_tmul]
        rw [mul_comm c₂ (derK c₁), show x₂ * x₁ = x₁ * x₂ from mul_comm x₂ x₁]

/-- Horizontal `L`-derivation on `FractionRing (K ⊗[L] F)` extending `derK : Derivation L K K`. -/
noncomputable def horizontalDerivation {L K F : Type*} [Field L] [Field K] [Field F]
    [Algebra L K] [Algebra L F] (derK : Derivation L K K) :
    Derivation L (FractionRing (K ⊗[L] F)) (FractionRing (K ⊗[L] F)) :=
  ((Algebra.linearMap (K ⊗[L] F) (FractionRing (K ⊗[L] F))).compDer
    (leftTensorDerivation derK)).extendOfIsLocalization (nonZeroDivisors (K ⊗[L] F))

@[simp]
theorem horizontalDerivation_algebraMap {L K F : Type*} [Field L] [Field K] [Field F]
    [Algebra L K] [Algebra L F] (derK : Derivation L K K) (c : K) (y : F) :
    horizontalDerivation derK (algebraMap (K ⊗[L] F) (FractionRing (K ⊗[L] F)) (c ⊗ₜ[L] y)) =
      algebraMap (K ⊗[L] F) (FractionRing (K ⊗[L] F)) ((derK c) ⊗ₜ[L] y) := by
  simp [horizontalDerivation, leftTensorDerivation]

@[simp]
theorem horizontalDerivation_algebraMap_left {L K F : Type*} [Field L] [Field K] [Field F]
    [Algebra L K] [Algebra L F] (derK : Derivation L K K) (c : K) :
    horizontalDerivation derK (algebraMap K (FractionRing (K ⊗[L] F)) c) =
      algebraMap K (FractionRing (K ⊗[L] F)) (derK c) := by
  rw [IsScalarTower.algebraMap_apply K (K ⊗[L] F) (FractionRing (K ⊗[L] F)),
    IsScalarTower.algebraMap_apply K (K ⊗[L] F) (FractionRing (K ⊗[L] F))]
  simp [Algebra.TensorProduct.algebraMap_apply]

/-- Coefficientwise `L`-derivation on `LaurentSeries K` applying `derK` to each coefficient. -/
@[expose]
noncomputable def laurentSeriesMapDerivation {L K : Type*} [CommRing L] [CommRing K] [Algebra L K]
    (derK : Derivation L K K) : Derivation L (LaurentSeries K) (LaurentSeries K) where
  toFun f := { coeff n := derK (f.coeff n)
               isPWO_support' := f.isPWO_support.mono fun _ hn h0 ↦ hn (by simp [h0]) }
  map_add' f g := by ext n; simp
  map_smul' c f := by
    ext n; simp only [RingHom.id_apply, HahnSeries.coeff_smul]
    rw [Algebra.smul_def, TauCeti.laurentSeries_algebraMap_mul_eq_smul, HahnSeries.coeff_smul,
      derK.map_smul]
  map_one_eq_zero' := by ext n; by_cases hn : n = 0 <;> simp [HahnSeries.coeff_one, hn]
  leibniz' f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    have hsub (h : LaurentSeries K) :
        ({ coeff := fun n ↦ derK (h.coeff n)
           isPWO_support' := h.isPWO_support.mono fun _ hn h0 ↦ hn (by simp [h0]) } :
          LaurentSeries K).support ⊆ h.support := fun _ hn h0 ↦ hn (by simp [h0])
    ext n; simp only [HahnSeries.coeff_add]
    rw [HahnSeries.coeff_mul, map_sum, HahnSeries.coeff_mul_right' g.isPWO_support (hsub g),
      mul_comm g, HahnSeries.coeff_mul_left' f.isPWO_support (hsub f), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [derK.leibniz, mul_comm]

@[simp]
theorem coeff_laurentSeriesMapDerivation {L K : Type*} [CommRing L] [CommRing K] [Algebra L K]
    (derK : Derivation L K K) (f : LaurentSeries K) (n : ℤ) :
    (laurentSeriesMapDerivation derK f).coeff n = derK (f.coeff n) := by
  simp [laurentSeriesMapDerivation]

private theorem laurentSeriesMapDerivation_single_one {L K : Type*} [CommRing L] [CommRing K]
    [Algebra L K] (derK : Derivation L K K) (m : ℤ) :
    laurentSeriesMapDerivation derK (HahnSeries.single m 1) = 0 := by
  ext n; by_cases h : n = m <;> simp [h]

private theorem laurentSeriesMapDerivation_algebraMap {L K : Type*} [CommRing L] [CommRing K]
    [Algebra L K] (derK : Derivation L K K) (c : K) :
    laurentSeriesMapDerivation derK (algebraMap K (LaurentSeries K) c) =
      algebraMap K (LaurentSeries K) (derK c) := by
  ext n; rw [coeff_laurentSeriesMapDerivation, ← mul_one (algebraMap K _ c),
    ← mul_one (algebraMap K _ (derK c)), TauCeti.LaurentSeries.coeff_algebraMap_mul,
    TauCeti.LaurentSeries.coeff_algebraMap_mul]
  by_cases h : n = 0 <;> simp [HahnSeries.coeff_one, h]

private theorem laurentSeries_derivative_single_one {K : Type*} [CommRing K] (m : ℤ) :
    _root_.LaurentSeries.derivative K (HahnSeries.single m (1 : K)) =
      HahnSeries.single (m - 1) (m : K) := by
  ext n; rw [_root_.LaurentSeries.coeff_derivative, HahnSeries.coeff_single,
    HahnSeries.coeff_single]
  by_cases hn : n = m - 1
  · subst hn; simp [sub_add_cancel]
  · simp [hn, show n + 1 ≠ m by omega]

/-- **Universal Laurent Horizontal-Leibniz Formula**: in characteristic zero, at any rational place
`Q` with uniformizer `t_Q = (1 ⊗ x_Q) - a_Q` (`x_Q ∈ F`, `a_Q ∈ K`), Laurent expansion intertwines
`horizontalDerivation derK` with `laurentSeriesMapDerivation derK - derK(a_Q) * d/dT`. -/
theorem laurentSeriesExpansion_horizontalDerivation {L K F : Type*} [Field L] [CharZero L]
    [Field K] [Field F] [Algebra L K] [Algebra L F] [IsDomain (K ⊗[L] F)]
    (hF : IsFunctionField L F) (derK : Derivation L K K)
    {Q : Place K (FractionRing (K ⊗[L] F))} (hQ : Q.degree = 1) {x_Q : F} {a_Q : K}
    (ht_Q : Q.ord (algebraMap (K ⊗[L] F) (FractionRing (K ⊗[L] F)) (1 ⊗ₜ[L] x_Q) -
      algebraMap K (FractionRing (K ⊗[L] F)) a_Q) = 1) (z : FractionRing (K ⊗[L] F)) :
    Q.laurentSeriesExpansion hQ ht_Q (horizontalDerivation derK z) =
      laurentSeriesMapDerivation derK (Q.laurentSeriesExpansion hQ ht_Q z) -
        algebraMap K (LaurentSeries K) (derK a_Q) *
          _root_.LaurentSeries.derivative K (Q.laurentSeriesExpansion hQ ht_Q z) := by
  let A := K ⊗[L] F; let E := FractionRing A; let ι := Q.laurentSeriesExpansion hQ ht_Q
  let _ : Algebra E (LaurentSeries K) := ι.toRingHom.toAlgebra
  let D₁ : E → LaurentSeries K := fun w ↦ ι (horizontalDerivation derK w)
  let δ : LaurentSeries K → LaurentSeries K := fun f ↦ laurentSeriesMapDerivation derK f -
    algebraMap K (LaurentSeries K) (derK a_Q) * _root_.LaurentSeries.derivative K f
  let D₂ : E → LaurentSeries K := fun w ↦ δ (ι w)
  have hδ_add (f g) : δ (f + g) = δ f + δ g := by
    dsimp only [δ]; rw [map_add, map_add, mul_add]; abel
  have hδ_leib (f g) : δ (f * g) = f * δ g + g * δ f := by
    dsimp only [δ]; rw [(laurentSeriesMapDerivation derK).leibniz,
      _root_.LaurentSeries.derivative_mul]; simp only [smul_eq_mul]; ring
  have hδ_zero : δ 0 = 0 := by simp [δ]
  have hδ_const (c : K) : δ (algebraMap K (LaurentSeries K) c) = algebraMap K _ (derK c) := by
    dsimp only [δ]
    rw [laurentSeriesMapDerivation_algebraMap, ← TauCeti.laurentSeriesDerivation_apply,
      (TauCeti.laurentSeriesDerivation K).map_algebraMap, mul_zero, sub_zero]
  have hδ_one : δ 1 = 0 := by
    simpa [derK.map_one_eq_zero] using hδ_const 1
  have hL₁ (z₁ z₂ : E) : D₁ (z₁ * z₂) = z₁ • D₁ z₂ + z₂ • D₁ z₁ := by
    dsimp only [D₁]
    rw [(horizontalDerivation derK).leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    rfl
  have hL₂ (z₁ z₂ : E) : D₂ (z₁ * z₂) = z₁ • D₂ z₂ + z₂ • D₂ z₁ := by
    dsimp only [D₂]; rw [map_mul, hδ_leib]; rfl
  refine congrFun (IsLocalization.eq_of_leibniz (nonZeroDivisors A) hL₁ hL₂ fun u ↦ ?_) z
  have hconst (c : K) : D₁ (algebraMap K E c) = D₂ (algebraMap K E c) := by
    dsimp only [D₁, D₂]; rw [horizontalDerivation_algebraMap_left, ι.commutes, ι.commutes, hδ_const]
  have hhoriz (y : F) : δ (ι (algebraMap A E (1 ⊗ₜ[L] y))) = 0 := by
    let j : F →+* LaurentSeries K := ι.toRingHom.comp
      ((algebraMap A E).comp (Algebra.TensorProduct.includeRight : F →ₐ[L] A).toRingHom)
    let kerδ : Subfield (LaurentSeries K) :=
      { carrier := {f | δ f = 0}, one_mem' := hδ_one, zero_mem' := hδ_zero
        mul_mem' := fun {f g} hf hg ↦ by change δ (f * g) = 0; rw [hδ_leib, hf, hg]; ring
        add_mem' := fun {f g} hf hg ↦ by change δ (f + g) = 0; rw [hδ_add, hf, hg, add_zero]
        neg_mem' := fun {f} hf ↦ by
          have := hδ_add f (-f); rw [add_neg_cancel, hδ_zero, hf, zero_add] at this; exact this.symm
        inv_mem' := fun {f} hf ↦ by
          by_cases hf0 : f = 0
          · subst hf0; simp [hδ_zero]
          · have h1 := hδ_leib f f⁻¹; rw [mul_inv_cancel₀ hf0, hδ_one, hf, mul_zero, add_zero] at h1
            exact (mul_eq_zero.mp h1.symm).resolve_left hf0 }
    let K₀ : IntermediateField L F :=
      { __ := kerδ.comap j
        algebraMap_mem' c := by
          change δ (ι (algebraMap A E ((Algebra.TensorProduct.includeRight : F →ₐ[L] A)
            (algebraMap L F c)))) = 0
          rw [AlgHom.commutes, IsScalarTower.algebraMap_apply L K A,
            ← IsScalarTower.algebraMap_apply K A E, ι.commutes, hδ_const, derK.map_algebraMap,
            map_zero] }
    have hx_mem : x_Q ∈ K₀ := by
      change δ (ι (algebraMap A E (1 ⊗ₜ[L] x_Q))) = 0
      rw [show algebraMap A E (1 ⊗ₜ[L] x_Q) =
            (algebraMap A E (1 ⊗ₜ[L] x_Q) - algebraMap K E a_Q) + algebraMap K E a_Q from
          (sub_add_cancel _ _).symm,
        map_add, Q.laurentSeriesExpansion_uniformizer hQ ht_Q, ι.commutes, hδ_add, hδ_const]
      dsimp only [δ]; rw [laurentSeriesMapDerivation_single_one, zero_sub,
        laurentSeries_derivative_single_one]; simp [HahnSeries.single_zero_one]
    have _ : IsScalarTower L K E := .of_algebraMap_eq fun c ↦ by
      rw [IsScalarTower.algebraMap_apply L A E, IsScalarTower.algebraMap_apply L K A,
        ← IsScalarTower.algebraMap_apply K A E]
    have hx_tr : Transcendental L x_Q := fun halg ↦ by
      let f : F →ₐ[L] E := (IsScalarTower.toAlgHom L A E).comp Algebra.TensorProduct.includeRight
      have h1 : IsIntegral K (f x_Q) :=
        (((isAlgebraic_algHom_iff f f.injective).mpr halg).tower_top K).isIntegral
      exact one_ne_zero (ht_Q.symm.trans
        (Q.ord_eq_zero_of_isAlgebraic ((h1.sub isIntegral_algebraMap).isAlgebraic)))
    let _ : FiniteDimensional L⟮x_Q⟯ F := hF.finiteDimensional_adjoin hx_tr
    have hle : L⟮x_Q⟯ ≤ K₀ :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx_mem)
    let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
    let _ : CharZero L⟮x_Q⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮x_Q⟯).injective
    let ψ_sub : L⟮x_Q⟯ →+* LaurentSeries K := j.comp (L⟮x_Q⟯).val.toRingHom
    have hpow_δ (n : ℕ) (w : LaurentSeries K) :
        δ (w ^ n) = (n : LaurentSeries K) * w ^ (n - 1) * δ w := by
      induction n with
      | zero => simp [hδ_one]
      | succ n ih => cases n with
        | zero => simp
        | succ k => rw [pow_succ, hδ_leib, ih, pow_succ w k]; push_cast; ring
    have hpoly_δ (P : Polynomial L⟮x_Q⟯) (w : LaurentSeries K) :
        δ ((P.map ψ_sub).eval w) = ((Polynomial.derivative P).map ψ_sub).eval w * δ w := by
      induction P using Polynomial.induction_on' with
      | add _ _ ih₁ ih₂ => rw [Polynomial.map_add, Polynomial.eval_add, hδ_add, ih₁, ih₂,
          Polynomial.derivative_add, Polynomial.map_add, Polynomial.eval_add, add_mul]
      | monomial n c => rw [Polynomial.map_monomial, Polynomial.eval_monomial, hδ_leib,
          show δ (ψ_sub c) = 0 from hle c.2, mul_zero, add_zero, hpow_δ,
          Polynomial.derivative_monomial, Polynomial.map_monomial, Polynomial.eval_monomial,
          map_mul, map_natCast]; ring
    set P := minpoly L⟮x_Q⟯ y
    have heval (Qp : Polynomial L⟮x_Q⟯) :
        (Qp.map ψ_sub).eval (j y) = j (Polynomial.aeval y Qp) := by
      rw [Polynomial.eval_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ Qp (algebraMap L⟮x_Q⟯ F) j y).symm
    have h0 := hpoly_δ P (j y)
    rw [heval P, minpoly.aeval L⟮x_Q⟯ y, map_zero, hδ_zero, heval P.derivative] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left ((map_ne_zero_iff j j.injective).mpr
      ((_root_.IsSeparable.of_integral (F := L⟮x_Q⟯) y).aeval_derivative_ne_zero
        (minpoly.aeval L⟮x_Q⟯ y)))
  induction u using TensorProduct.inductionOn with
  | tmul c y =>
    have hsplit : algebraMap A E (c ⊗ₜ[L] y) = algebraMap K E c * algebraMap A E (1 ⊗ₜ[L] y) := by
      rw [IsScalarTower.algebraMap_apply K A E, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_self,
        RingHom.id_apply]
    have hD₁0 : D₁ (algebraMap A E (1 ⊗ₜ[L] y)) = 0 := by
      dsimp only [D₁]; rw [horizontalDerivation_algebraMap, derK.map_one_eq_zero,
        TensorProduct.zero_tmul, map_zero, map_zero]
    rw [hsplit, hL₁, hL₂, hconst c, hD₁0, show D₂ (algebraMap A E (1 ⊗ₜ[L] y)) = 0 from hhoriz y,
      smul_zero, zero_add]
  | add _ _ hu₁ hu₂ =>
    dsimp only [D₁, D₂] at hu₁ hu₂ ⊢; rw [map_add, map_add, map_add, map_add, hδ_add, hu₁, hu₂]

/-- Leading Taylor value `g_Q(Q) ∈ K` of a Weil differential `ω = g_Q dt_Q` at a degree-`1` place
`Q` with uniformizer `t_Q` (`Q.ord t_Q = 1`) in characteristic zero. -/
noncomputable def weilDiffLeadingCoeff {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
    (hFE : IsFunctionField K E) (hex : IsIntegrallyClosedIn K E) {Q : Place K E}
    (hQ : Q.degree = 1) {t_Q : E} (ht_Q : Q.ord t_Q = 1) (ω : ↥(weilDifferentialSpace K E)) : K :=
  let _ : PerfectField K := PerfectField.ofCharZero
  let _ := weilDifferentialSpaceModule hFE
  let _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE ht_Q).2
  let htr := Q.transcendental_of_ord_ne_zero (by rw [ht_Q]; exact one_ne_zero)
  (Q.laurentSeriesExpansion hQ ht_Q
    ((weilDifferentialBasisOfSeparating hFE hex htr).coord () ω)).coeff 0

private theorem coeff_neg_one_horizontal_dlog_laurent {L K : Type*} [Field L] [Field K]
    [Algebra L K] (derK : Derivation L K K) (a_Q : K) (m : ℤ) (U U_inv G : K⟦X⟧)
    (hUU : (U : LaurentSeries K) * (U_inv : LaurentSeries K) = 1) :
    ((G : LaurentSeries K) *
      ((laurentSeriesMapDerivation derK (HahnSeries.single m 1 * (U : LaurentSeries K)) -
          algebraMap K (LaurentSeries K) (derK a_Q) *
            _root_.LaurentSeries.derivative K (HahnSeries.single m 1 * (U : LaurentSeries K))) *
        (HahnSeries.single (-m) 1 * (U_inv : LaurentSeries K)))).coeff (-1) =
    - (m : K) * (G : LaurentSeries K).coeff 0 * derK a_Q := by
  have hps (P : K⟦X⟧) : (P : LaurentSeries K) ∈ Set.range (HahnSeries.ofPowerSeries ℤ K) := ⟨P, rfl⟩
  have hmapU : laurentSeriesMapDerivation derK (U : LaurentSeries K) ∈
      Set.range (HahnSeries.ofPowerSeries ℤ K) := by
    rw [TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff]; intro n hn
    rw [coeff_laurentSeriesMapDerivation,
      (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp (hps U)) n hn, map_zero]
  have hderU : _root_.LaurentSeries.derivative K (U : LaurentSeries K) ∈
      Set.range (HahnSeries.ofPowerSeries ℤ K) := by
    rw [← PowerSeries.coe_derivative]; exact hps _
  have hprod : ∀ {f₁ f₂ f₃ : LaurentSeries K},
      f₁ ∈ Set.range (HahnSeries.ofPowerSeries ℤ K) →
      f₂ ∈ Set.range (HahnSeries.ofPowerSeries ℤ K) →
      f₃ ∈ Set.range (HahnSeries.ofPowerSeries ℤ K) → (f₁ * f₂ * f₃).coeff (-1) = 0 := by
    rintro _ _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩ ⟨p₃, rfl⟩
    have hm : ((p₁ * p₂ * p₃ : K⟦X⟧) : LaurentSeries K) ∈
        Set.range (HahnSeries.ofPowerSeries ℤ K) := ⟨p₁ * p₂ * p₃, rfl⟩
    rw [map_mul, map_mul] at hm
    exact (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp hm) (-1) (by omega)
  rw [(laurentSeriesMapDerivation derK).leibniz, laurentSeriesMapDerivation_single_one, smul_zero,
    add_zero, smul_eq_mul, _root_.LaurentSeries.derivative_mul, laurentSeries_derivative_single_one]
  set Sm := HahnSeries.single m (1 : K); set Snm := HahnSeries.single (-m) (1 : K)
  set Sm1 := HahnSeries.single (m - 1) (m : K); set da := algebraMap K (LaurentSeries K) (derK a_Q)
  set dU := laurentSeriesMapDerivation derK (U : LaurentSeries K)
  set U' := _root_.LaurentSeries.derivative K (U : LaurentSeries K)
  have hSm : Sm * Snm = 1 := by
    dsimp only [Sm, Snm]; rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl
  have hsplit : (G : LaurentSeries K) * ((Sm * dU - da * (Sm1 * ↑U + Sm * U')) * (Snm * ↑U_inv)) =
      dU * ↑U_inv * ↑G - da * (U' * ↑U_inv * ↑G) - da * ((Sm1 * Snm) * (↑U * ↑U_inv) * ↑G) := by
    calc _ = (Sm * Snm) * (dU * ↑U_inv * ↑G) - da * ((Sm * Snm) * (U' * ↑U_inv * ↑G)) -
            da * ((Sm1 * Snm) * (↑U * ↑U_inv) * ↑G) := by ring
      _ = _ := by rw [hSm, one_mul, one_mul]
  rw [hsplit, show Sm1 * Snm = HahnSeries.single (-1) (m : K) by
      dsimp only [Sm1, Snm]; rw [HahnSeries.single_mul_single, show m - 1 + -m = -1 by omega,
        mul_one],
    hUU, mul_one, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
    hprod hmapU (hps U_inv) (hps G), TauCeti.LaurentSeries.coeff_algebraMap_mul,
    hprod hderU (hps U_inv) (hps G), mul_zero, sub_zero, zero_sub,
    TauCeti.LaurentSeries.coeff_algebraMap_mul, HahnSeries.coeff_single_mul, sub_self]; ring

private theorem exists_powerSeries_unit_decomp_of_regular_diff {K E : Type*} [Field K] [CharZero K]
    [Field E] [Algebra K E] (hFE : IsFunctionField K E) (hex : IsIntegrallyClosedIn K E)
    {Q : Place K E} (hQ : Q.degree = 1) {t_Q : E} (ht_Q : Q.ord t_Q = 1)
    (ω : ↥(weilDifferentialSpace K E))
    (hω_reg : (ω : Module.Dual K _) ∈ weilDifferentialFiltration (0 : Divisor K E)) (H : Eˣ) :
    let _ : PerfectField K := PerfectField.ofCharZero
    let _ := weilDifferentialSpaceModule hFE
    let _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE ht_Q).2
    let htr := Q.transcendental_of_ord_ne_zero (by rw [ht_Q]; exact one_ne_zero)
    ∃ U U_inv G : K⟦X⟧,
      (U : LaurentSeries K) * (U_inv : LaurentSeries K) = 1 ∧
      Q.laurentSeriesExpansion hQ ht_Q (H : E) =
        HahnSeries.single (Q.ord (H : E)) 1 * (U : LaurentSeries K) ∧
      Q.laurentSeriesExpansion hQ ht_Q (↑H⁻¹ : E) =
        HahnSeries.single (-Q.ord (H : E)) 1 * (U_inv : LaurentSeries K) ∧
      Q.laurentSeriesExpansion hQ ht_Q
        ((weilDifferentialBasisOfSeparating hFE hex htr).coord () ω) = (G : LaurentSeries K) := by
  let _ : PerfectField K := PerfectField.ofCharZero
  let _ := weilDifferentialSpaceModule hFE
  let _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE ht_Q).2
  let _ := Q.isSeparable_residueField_of_degree_eq_one hQ
  let htr := Q.transcendental_of_ord_ne_zero (by rw [ht_Q]; exact one_ne_zero)
  let g_Q : E := (weilDifferentialBasisOfSeparating hFE hex htr).coord () ω
  have ht_ne : t_Q ≠ 0 := by intro h0; rw [h0, Place.ord_zero] at ht_Q; norm_num at ht_Q
  have hg_int : g_Q ∈ Q.integers := by
    rw [Place.mem_integers_iff_ord_nonneg]; by_contra hneg; push Not at hneg
    have hg_ne : g_Q ≠ 0 := by intro h0; rw [h0, Place.ord_zero] at hneg; omega
    set k : ℤ := -1 - Q.ord g_Q
    have htk_int : t_Q ^ k ∈ Q.integers := by
      rw [Place.mem_integers_iff_ord_nonneg, Q.ord_zpow, ht_Q, mul_one]; omega
    have hkill : repartitionDualComponent (ω : Module.Dual K _) Q (t_Q ^ k) = 0 :=
      repartitionDualComponent_apply_eq_zero_of_le hω_reg Q
        (by simpa using Q.mem_integers_iff.mp htk_int)
    rw [repartitionDualComponent_eq_traceResidue_coord hFE hex ht_Q ω (t_Q ^ k),
      Q.traceResidue_eq_residue ht_Q hQ, Q.residue_apply hQ ht_Q, ← Q.laurentCoeff_apply] at hkill
    have hord_m1 : Q.ord (g_Q * t_Q ^ k) = -1 := by
      rw [Q.ord_mul hg_ne (zpow_ne_zero k ht_ne), Q.ord_zpow, ht_Q, mul_one]; omega
    exact Q.laurentCoeff_ord_ne_zero hQ ht_Q (mul_ne_zero hg_ne (zpow_ne_zero k ht_ne))
      (hord_m1 ▸ hkill)
  set m : ℤ := Q.ord (H : E); set u_H : E := t_Q ^ (-m) * (H : E)
  have hu_ne : u_H ≠ 0 := mul_ne_zero (zpow_ne_zero (-m) ht_ne) H.ne_zero
  have hu_ord : Q.ord u_H = 0 := by
    rw [Q.ord_mul (zpow_ne_zero (-m) ht_ne) H.ne_zero, Q.ord_zpow, ht_Q, mul_one]; omega
  have hu_int : u_H ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hu_inv_int : u_H⁻¹ ∈ Q.integers := by
    rw [Place.mem_integers_iff_ord_nonneg, Q.ord_inv, hu_ord]; simp
  refine ⟨Q.powerSeriesExpansion hQ ht_Q ⟨u_H, hu_int⟩,
    Q.powerSeriesExpansion hQ ht_Q ⟨u_H⁻¹, hu_inv_int⟩,
    Q.powerSeriesExpansion hQ ht_Q ⟨g_Q, hg_int⟩, ?_, ?_, ?_,
    Q.laurentSeriesExpansion_coe hQ ht_Q ⟨g_Q, hg_int⟩⟩
  · rw [← Q.laurentSeriesExpansion_coe hQ ht_Q ⟨u_H, hu_int⟩,
      ← Q.laurentSeriesExpansion_coe hQ ht_Q ⟨u_H⁻¹, hu_inv_int⟩, ← map_mul,
      mul_inv_cancel₀ hu_ne, map_one]
  · have hH : (H : E) = t_Q ^ m * u_H := by
      dsimp only [u_H]; rw [← mul_assoc, ← zpow_add₀ ht_ne, add_neg_cancel, zpow_zero, one_mul]
    rw [hH, map_mul, Q.laurentSeriesExpansion_zpow_uniformizer hQ ht_Q,
      Q.laurentSeriesExpansion_coe hQ ht_Q ⟨u_H, hu_int⟩]
  · have hHi : (↑H⁻¹ : E) = t_Q ^ (-m) * u_H⁻¹ := by
      rw [Units.val_inv_eq_inv_val]; dsimp only [u_H]
      rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero (-m) ht_ne), mul_one]
    rw [hHi, map_mul, Q.laurentSeriesExpansion_zpow_uniformizer hQ ht_Q,
      Q.laurentSeriesExpansion_coe hQ ht_Q ⟨u_H⁻¹, hu_inv_int⟩]

/-- Local component of an everywhere-regular Weil differential `ω` at `derK_E(H) * H⁻¹` at a
rational place `Q` with horizontal-translate uniformizer `t_Q = (1 ⊗ x_Q) - a_Q`. -/
theorem repartitionDualComponent_horizontal_dlog_eq {L K F : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [Field F] [Algebra L K] [Algebra L F] [IsDomain (K ⊗[L] F)]
    (hF : IsFunctionField L F) (hFE : IsFunctionField K (FractionRing (K ⊗[L] F)))
    (hex : IsIntegrallyClosedIn K (FractionRing (K ⊗[L] F))) (derK : Derivation L K K)
    {Q : Place K (FractionRing (K ⊗[L] F))} (hQ : Q.degree = 1) {x_Q : F} {a_Q : K}
    (ht_Q : Q.ord (algebraMap (K ⊗[L] F) (FractionRing (K ⊗[L] F)) (1 ⊗ₜ[L] x_Q) -
      algebraMap K (FractionRing (K ⊗[L] F)) a_Q) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F))))
    (H : (FractionRing (K ⊗[L] F))ˣ) :
    repartitionDualComponent (ω : Module.Dual K _) Q
        (horizontalDerivation derK (H : FractionRing (K ⊗[L] F)) * (↑H⁻¹ : _)) =
      - ((Divisor.principal hFE H).coeff Q : K) *
        weilDiffLeadingCoeff hFE hex hQ ht_Q ω * derK a_Q := by
  let _ : PerfectField K := PerfectField.ofCharZero
  let _ := weilDifferentialSpaceModule hFE
  let _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE ht_Q).2
  let _ := Q.isSeparable_residueField_of_degree_eq_one hQ
  obtain ⟨U, U_inv, G, hUU, hι_H, hι_Hinv, hι_G⟩ :=
    exists_powerSeries_unit_decomp_of_regular_diff hFE hex hQ ht_Q ω hω_reg H
  rw [repartitionDualComponent_eq_traceResidue_coord hFE hex ht_Q,
    Q.traceResidue_eq_residue ht_Q hQ, Q.residue_apply hQ ht_Q, Divisor.coeff_principal hFE H Q,
    map_mul, map_mul, laurentSeriesExpansion_horizontalDerivation hF derK hQ ht_Q (H : _)]
  dsimp only [weilDiffLeadingCoeff]
  rw [hι_H, hι_Hinv, hι_G]
  exact coeff_neg_one_horizontal_dlog_laurent derK a_Q (Q.ord (H : _)) U U_inv G hUU

/-- **Characteristic-`0` Horizontal `dlog` Residue Theorem**: over an algebraically closed field
`K` of characteristic `0`, for an everywhere-regular Weil differential `ω` on
`E = FractionRing (K ⊗[L] F)` and horizontal-translate uniformizers `t_Q = (1 ⊗ x_Q) - a_Q`, the
weighted finite sum of `(div H).coeff Q * g_Q(Q) * derK(a_Q)` vanishes identically. -/
theorem horizontal_dlog_residue_sum_eq_zero {L K F : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra L K] [Algebra L F]
    [IsDomain (K ⊗[L] F)] (hF : IsFunctionField L F)
    (hFE : IsFunctionField K (FractionRing (K ⊗[L] F))) (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F)) → F)
    (a_unif : Place K (FractionRing (K ⊗[L] F)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F)),
      Q.ord (algebraMap (K ⊗[L] F) (FractionRing (K ⊗[L] F)) (1 ⊗ₜ[L] x_unif Q) -
        algebraMap K (FractionRing (K ⊗[L] F)) (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F))))
    (H : (FractionRing (K ⊗[L] F))ˣ) :
    ∑ Q ∈ (Divisor.principal hFE H).support,
        ((Divisor.principal hFE H).coeff Q : K) *
          weilDiffLeadingCoeff hFE isIntegrallyClosedIn_of_isAlgClosed
            (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) (ht_unif Q) ω *
          derK (a_unif Q) = 0 := by
  have hsum0 := finsum_repartitionDualComponent_eq_zero hFE ω.2
    (horizontalDerivation derK (H : FractionRing (K ⊗[L] F)) * (↑H⁻¹ : _))
  let term : Place K (FractionRing (K ⊗[L] F)) → K := fun Q ↦
    ((Divisor.principal hFE H).coeff Q : K) *
      weilDiffLeadingCoeff hFE isIntegrallyClosedIn_of_isAlgClosed
        (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) (ht_unif Q) ω * derK (a_unif Q)
  have hloc : ∀ Q, repartitionDualComponent (ω : Module.Dual K _) Q
      (horizontalDerivation derK (H : FractionRing (K ⊗[L] F)) * (↑H⁻¹ : _)) = - term Q := by
    intro Q
    rw [repartitionDualComponent_horizontal_dlog_eq hF hFE isIntegrallyClosedIn_of_isAlgClosed derK
      (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) (ht_unif Q) ω hω_reg H]
    dsimp only [term]; ring
  simp_rw [hloc] at hsum0
  have hsupp : (Function.support fun Q ↦ - term Q) ⊆ (Divisor.principal hFE H).support :=
    fun Q hQmem ↦ by
      rw [Finset.mem_coe, WeilDivisor.mem_support_iff]; intro h0; apply hQmem; dsimp only [term]
      rw [h0, Int.cast_zero, zero_mul, zero_mul, neg_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_neg_distrib, neg_eq_zero] at hsum0
  exact hsum0

end HorizontalDlogResidueTheorem

/-! ### 3d. Tate Curve Differential Bridge, Bounded `ℓ`-Denominators & Conditional Closure -/

section TateCuspBridgeAndClosure

/-- Injectivity of `d⁄dX` on zero-constant-term formal power series over a `ℚ`-algebra `A`. -/
theorem eq_of_constantCoeff_eq_zero_of_derivative_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    {F₁ F₂ : A⟦X⟧} (h₁ : PowerSeries.constantCoeff F₁ = 0)
    (h₂ : PowerSeries.constantCoeff F₂ = 0) (hd : d⁄dX F₁ = d⁄dX F₂) : F₁ = F₂ := by
  ext n; cases n with
  | zero => simp [h₁, h₂]
  | succ n =>
    have hcoeff := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hcoeff
    have hinv : ((n : A) + 1) * algebraMap ℚ A ((n + 1 : ℕ) : ℚ)⁻¹ = 1 := by
      rw [show ((n : A) + 1) = algebraMap ℚ A ((n + 1 : ℕ) : ℚ) by simp, ← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), map_one]
    calc PowerSeries.coeff (n + 1) F₁
        = (PowerSeries.coeff (n + 1) F₁ * ((n : A) + 1)) *
            algebraMap ℚ A ((n + 1 : ℕ) : ℚ)⁻¹ := by rw [mul_assoc, hinv, mul_one]
      _ = PowerSeries.coeff (n + 1) F₂ := by rw [hcoeff, mul_assoc, hinv, mul_one]

/-- **Tate Curve Canonical Differential Bridge**: on the universal formal Tate curve
`tateCurve.map (tateParamHom R)` over `R⟦u⟧⟦v⟧` (`q = u v`, all characteristics including `2, 3`),
`W_Y(X, Y) = (u ∂_u - v ∂_v) X = 2 Y + X` and `W_X(X, Y) = -(u ∂_u - v ∂_v) Y`. -/
theorem tateCurve_canonical_differential_bridge (R : Type*) [CommRing R] :
    (tateCurve.map (tateParamHom R)).toAffine.polynomialY.evalEval (tateFormalX R)
        (tateFormalY R) = eulerDiffDerivation R (tateFormalX R) ∧
      eulerDiffDerivation R (tateFormalX R) = 2 * tateFormalY R + tateFormalX R ∧
      (tateCurve.map (tateParamHom R)).toAffine.polynomialX.evalEval (tateFormalX R)
        (tateFormalY R) = -eulerDiffDerivation R (tateFormalY R) :=
  ⟨evalEval_polynomialY_tateFormalX_tateFormalY, eulerDiffDerivation_tateFormalX,
    evalEval_polynomialX_tateFormalX_tateFormalY⟩

/-- **Bounded `ℓ`-Denominators from Formal Divisor Pullback**: if `(ℓ ^ B₀) • N₁` times the formal
cuspidal differential difference along `q = X^e` (`e ≥ 1`) equals an integer combination of
`ℓ`-divisible residue-tube pullbacks, then EVERY `q^n`-coefficient of
`N₁ * (ℓ ^ (s / 2) * I_f(X) - I_f(X ^ (ℓ ^ s)))` lies in `ℓ ^ (1 - B₀) φ(R)`. -/
theorem bounded_prime_denom_of_principal_divisor_pullback {R A : Type*} [CommRing R] [CommRing A]
    [Algebra ℚ A] (φ : R →+* A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hinv : ∀ q : ℕ, q.Prime → q ≠ ℓ → IsUnit (q : R)) (g_f : R⟦X⟧) {N₁ s e B₀ r : ℕ}
    (he : 1 ≤ e) (m : Fin r → ℤ) (h V : Fin r → R⟦X⟧)
    (hV : ∀ i, PowerSeries.constantCoeff (V i) = 0)
    (hpull : ((ℓ : A) ^ B₀ * (N₁ : A)) •
        ((ℓ : A) ^ (s / 2) • ((PowerSeries.map φ g_f).subst (X ^ e) * d⁄dX (X ^ e)) -
          (PowerSeries.map φ g_f).subst ((X ^ e) ^ (ℓ ^ s)) * d⁄dX ((X ^ e) ^ (ℓ ^ s))) =
      ∑ i : Fin r, (m i : A) •
        ((PowerSeries.map φ (h i)).subst (PowerSeries.map φ ((ℓ : R) • V i)) *
          d⁄dX (PowerSeries.map φ ((ℓ : R) • V i)))) (n : ℕ) :
    ∃ d : R, ((ℓ : A) ^ B₀ * (N₁ : A)) *
      ((ℓ : A) ^ (s / 2) * PowerSeries.coeff n (formalPrimitiveOfHom φ g_f) -
        PowerSeries.coeff n
          (PowerSeries.expand (ℓ ^ s) (pow_ne_zero s hℓ.ne_zero) (formalPrimitiveOfHom φ g_f))) =
      φ ((ℓ : R) * d) := by
  have he0 : e ≠ 0 := by omega
  have hℓs0 : ℓ ^ s ≠ 0 := pow_ne_zero s hℓ.ne_zero
  have hXe0 : PowerSeries.constantCoeff (X ^ e : A⟦X⟧) = 0 := by simp [he0]
  have hXes0 : PowerSeries.constantCoeff ((X ^ e : A⟦X⟧) ^ (ℓ ^ s)) = 0 := by
    rw [map_pow, hXe0, zero_pow hℓs0]
  have hVi0 (i) : PowerSeries.constantCoeff (PowerSeries.map φ ((ℓ : R) • V i)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, PowerSeries.coeff_smul,
      PowerSeries.coeff_zero_eq_constantCoeff, hV i, smul_zero, map_zero]
  have hchain (g : R⟦X⟧) {W : A⟦X⟧} (hW : PowerSeries.constantCoeff W = 0) :
      d⁄dX ((formalPrimitiveOfHom φ g).subst W) = (PowerSeries.map φ g).subst W * d⁄dX W := by
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hW),
      derivative_formalPrimitiveOfHom]
  have hD_ex := fun i ↦ exists_formalPrimitiveOfHom_subst_sub_eq_prime_smul φ hℓ hinv (h i)
    PowerSeries.constantCoeff_zero (hV i)
  let D : Fin r → R⟦X⟧ := fun i ↦ (hD_ex i).choose
  have hD_spec (i) : (formalPrimitiveOfHom φ (h i)).subst (PowerSeries.map φ ((ℓ : R) • V i)) =
      PowerSeries.map φ ((ℓ : R) • D i) := by
    have hsub0 : (formalPrimitiveOfHom φ (h i)).subst (PowerSeries.map φ (0 : R⟦X⟧)) = 0 := by
      rw [map_zero]; ext k
      rw [PowerSeries.coeff_subst_eq_sum_range _ PowerSeries.constantCoeff_zero, map_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by
        cases j with | zero => simp | succ j => simp [zero_pow]
    dsimp only [D]; simpa [zero_add, hsub0] using (hD_ex i).choose_spec
  have hconst_subst {F W : A⟦X⟧} (hF0 : PowerSeries.constantCoeff F = 0)
      (hW0 : PowerSeries.constantCoeff W = 0) : PowerSeries.constantCoeff (F.subst W) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst_eq_sum_range _ hW0,
      Finset.range_one, Finset.sum_singleton, pow_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_one, hF0, zero_smul]
  set I_f := formalPrimitiveOfHom φ g_f
  set LHS : A⟦X⟧ := ((ℓ : A) ^ B₀ * (N₁ : A)) •
    ((ℓ : A) ^ (s / 2) • I_f.subst (X ^ e) - I_f.subst ((X ^ e) ^ (ℓ ^ s)))
  set RHS : A⟦X⟧ := ∑ i : Fin r, (m i : A) • PowerSeries.map φ ((ℓ : R) • D i)
  have heq_series : LHS = RHS := eq_of_constantCoeff_eq_zero_of_derivative_eq
    (by dsimp only [LHS]; rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul,
          map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff,
          hconst_subst (constantCoeff_formalPrimitiveOfHom φ g_f) hXe0,
          hconst_subst (constantCoeff_formalPrimitiveOfHom φ g_f) hXes0]; simp)
    (by dsimp only [RHS]; rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← hD_spec i, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul,
          PowerSeries.coeff_zero_eq_constantCoeff,
          hconst_subst (constantCoeff_formalPrimitiveOfHom φ (h i)) (hVi0 i), smul_zero])
    (by
      have hL : d⁄dX LHS = ((ℓ : A) ^ B₀ * (N₁ : A)) •
          ((ℓ : A) ^ (s / 2) • ((PowerSeries.map φ g_f).subst (X ^ e) * d⁄dX (X ^ e)) -
            (PowerSeries.map φ g_f).subst ((X ^ e) ^ (ℓ ^ s)) * d⁄dX ((X ^ e) ^ (ℓ ^ s))) := by
        dsimp only [LHS]; ext k
        simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_smul, map_sub, smul_eq_mul]
        have hd1 := congrArg (PowerSeries.coeff k) (hchain g_f hXe0)
        have hd2 := congrArg (PowerSeries.coeff k) (hchain g_f hXes0)
        rw [PowerSeries.coeff_derivative] at hd1 hd2; rw [← hd1, ← hd2]; ring
      have hR : d⁄dX RHS = ∑ i : Fin r, (m i : A) •
          ((PowerSeries.map φ (h i)).subst (PowerSeries.map φ ((ℓ : R) • V i)) *
            d⁄dX (PowerSeries.map φ ((ℓ : R) • V i))) := by
        dsimp only [RHS]; ext k
        simp only [PowerSeries.coeff_derivative, map_sum, PowerSeries.coeff_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hd := congrArg (PowerSeries.coeff k) (hchain (h i) (hVi0 i))
          rw [hD_spec i, PowerSeries.coeff_derivative] at hd; rw [mul_assoc, hd]
      rw [hL, hR, hpull])
  have hcoeff_eq := congrArg (PowerSeries.coeff (e * n)) heq_series
  dsimp only [LHS, RHS] at hcoeff_eq
  have hexp2 : I_f.subst ((X ^ e) ^ (ℓ ^ s)) =
      PowerSeries.expand e he0 (PowerSeries.expand (ℓ ^ s) hℓs0 I_f) := by
    rw [← PowerSeries.subst_expand (ℓ ^ s) hℓs0 (PowerSeries.HasSubst.of_constantCoeff_zero' hXe0),
      ← PowerSeries.expand_apply e he0]
  rw [(PowerSeries.expand_apply e he0 I_f).symm, hexp2, PowerSeries.coeff_smul, map_sub,
    PowerSeries.coeff_smul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
    map_sum] at hcoeff_eq
  refine ⟨∑ i : Fin r, (m i : R) * PowerSeries.coeff (e * n) (D i), ?_⟩
  simpa only [smul_eq_mul, PowerSeries.coeff_map, PowerSeries.coeff_smul, Finset.mul_sum,
    map_sum, map_mul, map_intCast, mul_left_comm (φ ℓ)] using hcoeff_eq

/-- **Auxiliary Good-Prime Level Raising**: for `N` (`[NeZero N]`) and `ℓ ∤ N`,
`M := (if ℓ = 2 then 5 else 8) * N` satisfies `M ≠ 0`, `5 ≤ M`, `N ∣ M`, `¬ ℓ ∣ M`, and
restriction to `Γ₁(M)` preserves `qExpansion 1`. -/
theorem exists_good_aux_level_restrict_qExpansion {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) :
    let M : ℕ := (if ℓ = 2 then 5 else 8) * N
    M ≠ 0 ∧ 5 ≤ M ∧ N ∣ M ∧ ¬ ℓ ∣ M ∧
      qExpansion 1
        (_root_.CuspForm.restrict
          (Gamma1_map_le_Gamma1_map_of_dvd (dvd_mul_left N (if ℓ = 2 then 5 else 8)))
          f.toCuspForm) = qExpansion 1 f.toCuspForm := by
  intro M; have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hfac_ge : 5 ≤ if ℓ = 2 then 5 else 8 := by split_ifs <;> omega
  have hM_ge : 5 ≤ M := (by omega : 5 ≤ (if ℓ = 2 then 5 else 8) * 1).trans
    (Nat.mul_le_mul_left _ hN_pos)
  have hℓ_ndvd_fac : ¬ ℓ ∣ (if ℓ = 2 then 5 else 8) := by
    by_cases h2 : ℓ = 2
    · subst h2; simp
    · simp only [h2, ↓reduceIte]; intro hd8
      exact h2 ((Nat.dvd_prime Nat.prime_two).mp
        (hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 3 from hd8)) |>.resolve_left hℓ.ne_one)
  refine ⟨by omega, hM_ge, dvd_mul_left N _, fun hdM ↦ ?_, by rw [_root_.CuspForm.coe_restrict]⟩
  rcases hℓ.dvd_mul.mp hdM with hd1 | hd2
  · exact hℓ_ndvd_fac hd1
  · exact hℓN hd2

/-- **Conditional Closure of `coleman_edixhoven_weight_two`**: for a weight-`2` normalized cuspidal
newform `f : HeckeRing.GL2.Newform N 2` and a good prime `ℓ ∤ N`, given at auxiliary level
`M = (if ℓ = 2 then 5 else 8) * N` (`s = 4 * Nat.totient M`) a mod-`ℓ` correspondence
`E₁ : CorrZero (ZMod ℓ) F_mod` satisfying `E₁ * frobeniusCorr ℓ F_mod ^ s = (ℓ ^ (s / 2)) • E₁`
with principal divisor witness `H_mod` and integral formal pullback witness (`0 < N₁`), we have
`(qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠ 4 * χ_f(ℓ) * ℓ`. -/
theorem coleman_edixhoven_weight_two_of_corrZero_frobenius_rel {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) {ℓ : ℕ} [Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N)
    {R : Type*} [CommRing R] [Algebra (𝓞 (TauCeti.CoefficientField f)) R]
    (φ : R →+* TauCeti.CoefficientField f)
    (hφ_coe : ∀ x : 𝓞 (TauCeti.CoefficientField f), φ (algebraMap _ R x) = (x : _))
    (hinv : ∀ q : ℕ, q.Prime → q ≠ ℓ → IsUnit (q : R))
    (hint_R : ∀ d : R, ∃ u : ℕ, ¬ ℓ ∣ u ∧ IsIntegral ℤ ((u : TauCeti.CoefficientField f) * φ d))
    {F_mod K_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod)
    [Field K_mod] [PerfectField K_mod] [Algebra (ZMod ℓ) K_mod] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    (T_pts : Finset (Place (ZMod ℓ) F_mod))
    (hT_deg : ∀ P ∈ T_pts, P.degree = 1) (hT_card : 2 * genus (ZMod ℓ) F_mod ≤ T_pts.card)
    (E₁ : CorrZero (ZMod ℓ) F_mod)
    (hrel : E₁ * frobeniusCorr ℓ F_mod ^ (4 * Nat.totient ((if ℓ = 2 then 5 else 8) * N)) =
      (ℓ ^ (4 * Nat.totient ((if ℓ = 2 then 5 else 8) * N) / 2)) • E₁)
    {Q_q Q_s Q_inf : Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))}
    (hQq : Q_q.degree = 1) (hQs : Q_s.degree = 1) (hQinf : Q_inf.degree = 1)
    (hshift : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] F_mod), g ∈ Q_q.integers ↔
      (coeffFrobeniusEquiv ℓ F_mod K_mod)^[4 * Nat.totient ((if ℓ = 2 then 5 else 8) * N)] g ∈
        Q_s.integers)
    (hinf : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] F_mod),
      g ∈ Q_inf.integers ↔ coeffFrobeniusEquiv ℓ F_mod K_mod g ∈ Q_inf.integers)
    {D_q D_s : Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))}
    (hdeg_q : Divisor.degree D_q = 0) (hdeg_s : Divisor.degree D_s = 0)
    (hDq : picZeroMk D_q hdeg_q = E₁.toEnd K_mod
      (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf) (by simp [hQq, hQinf])))
    (hDs : picZeroMk D_s hdeg_s = E₁.toEnd K_mod
      (picZeroMk (WeilDivisor.ofPoint Q_s - WeilDivisor.ofPoint Q_inf) (by simp [hQs, hQinf])))
    {N₁ e B₀ r : ℕ} (hN₁ : 0 < N₁) (he : 1 ≤ e)
    (hwitness : ∀ (S : Finset (Place (ZMod ℓ) F_mod)),
      S ⊆ T_pts → Divisor.dim (WeilDivisor.ofFinset S : Divisor (ZMod ℓ) F_mod) = 1 →
      ∀ H_mod : (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))ˣ,
      Divisor.principal (isFunctionField_fractionRing_tensorProduct hF_mod K_mod) H_mod =
        (ℓ ^ (4 * Nat.totient ((if ℓ = 2 then 5 else 8) * N) / 2)) • D_q - D_s →
      ∃ (m : Fin r → ℤ) (h V : Fin r → R⟦X⟧), (∀ i, PowerSeries.constantCoeff (V i) = 0) ∧
        let g_f : R⟦X⟧ := PowerSeries.mk fun k ↦ algebraMap (𝓞 (TauCeti.CoefficientField f)) R
          (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1))
        let s := 4 * Nat.totient ((if ℓ = 2 then 5 else 8) * N)
        ((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
            ((ℓ : TauCeti.CoefficientField f) ^ (s / 2) •
                ((PowerSeries.map φ g_f).subst (X ^ e) * d⁄dX (X ^ e)) -
              (PowerSeries.map φ g_f).subst ((X ^ e) ^ (ℓ ^ s)) * d⁄dX ((X ^ e) ^ (ℓ ^ s))) =
          ∑ i : Fin r, (m i : TauCeti.CoefficientField f) •
            ((PowerSeries.map φ (h i)).subst (PowerSeries.map φ ((ℓ : R) • V i)) *
              d⁄dX (PowerSeries.map φ ((ℓ : R) • V i)))) :
    (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime ℓ ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hℓN)) : ℂ) *
        (ℓ : ℂ) := by
  have hℓ : ℓ.Prime := Fact.out; intro hdeg
  obtain ⟨hM_ne, _, hNM, _, _⟩ := exists_good_aux_level_restrict_qExpansion f hℓ hℓN
  let M : ℕ := (if ℓ = 2 then 5 else 8) * N; let _ : NeZero M := ⟨hM_ne⟩; set s := 4 * Nat.totient M
  obtain ⟨hs4, _⟩ := halfHeckeEigenvalue_pow_four_mul_totient f hℓ hℓN hdeg M hNM
  obtain ⟨_, H_mod, hH_mod⟩ := exists_principal_of_corrZero_frobenius_rel hF_mod K_mod E₁ s hrel
    hQq hQs hQinf hshift hinf hdeg_q hdeg_s hDq hDs
  obtain ⟨S, hST, _, _, hSdim, _⟩ :=
    exists_ofFinset_degree_eq_genus_dim_eq_one hF_mod hex_mod hT_deg hT_card
  obtain ⟨m_vec, h_vec, V_vec, hV0, hpull⟩ := hwitness S hST hSdim H_mod hH_mod
  let g_f : R⟦X⟧ := PowerSeries.mk fun k ↦ algebraMap (𝓞 (TauCeti.CoefficientField f)) R
    (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1))
  have hcoeff_If : ∀ k : ℕ, 1 ≤ k →
      PowerSeries.coeff k (formalPrimitiveOfHom φ g_f) = newformFormalIntegralCoeff f k := by
    intro k hk; have hk0 : k ≠ 0 := by omega
    rw [coeff_formalPrimitiveOfHom, newformFormalIntegralCoeff_of_pos f hk]
    simp only [hk0, ↓reduceIte, g_f, PowerSeries.coeff_mk, Nat.sub_add_cancel hk, hφ_coe,
      Algebra.smul_def, show algebraMap ℚ (TauCeti.CoefficientField f) (k : ℚ)⁻¹ =
        (k : TauCeti.CoefficientField f)⁻¹ by simp, div_eq_inv_mul]
  refine not_exists_bounded_prime_denom_telescopic hℓ hs4 hN₁ ⟨B₀, fun m hm ↦ ?_⟩
  obtain ⟨d, hd⟩ := bounded_prime_denom_of_principal_divisor_pullback φ hℓ hinv g_f he
    m_vec h_vec V_vec hV0 hpull (ℓ ^ (s * m))
  have hexp_sm : ℓ ^ (s * m) = ℓ ^ s * ℓ ^ (s * (m - 1)) := by
    rw [← pow_add]; congr 1
    cases m with | zero => omega | succ k => simp [Nat.mul_succ, add_comm]
  rw [hcoeff_If (ℓ ^ (s * m)) (Nat.one_le_pow _ _ hℓ.pos),
    show PowerSeries.coeff (ℓ ^ (s * m))
      (PowerSeries.expand (ℓ ^ s) (pow_ne_zero s hℓ.ne_zero) (formalPrimitiveOfHom φ g_f)) =
      newformFormalIntegralCoeff f (ℓ ^ (s * (m - 1))) by
        rw [hexp_sm, PowerSeries.coeff_expand_mul]; exact hcoeff_If _ (Nat.one_le_pow _ _ hℓ.pos),
    mul_assoc, telescopic_formalIntegralCoeff_eq f hℓ hℓN hdeg M hNM N₁ hm] at hd
  obtain ⟨u, hu_ndvd, hu_int⟩ := hint_R ((ℓ : R) * d)
  set q_val : ℚ := (u : ℚ) * (ℓ : ℚ) ^ B₀ * (((N₁ * s : ℕ) : ℚ) / (ℓ : ℚ) ^ (s * (m - 1) / 2))
  have hq_map : algebraMap ℚ (TauCeti.CoefficientField f) q_val =
      (u : TauCeti.CoefficientField f) * φ ((ℓ : R) * d) := by
    dsimp only [q_val]; rw [map_mul, map_mul, map_natCast, map_pow, map_natCast, mul_assoc, hd]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ (TauCeti.CoefficientField f))
      (algebraMap ℚ (TauCeti.CoefficientField f)).injective).mp (hq_map ▸ hu_int))
  exact ⟨z, u, hu_ndvd, hz.symm⟩

end TateCuspBridgeAndClosure

end PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
