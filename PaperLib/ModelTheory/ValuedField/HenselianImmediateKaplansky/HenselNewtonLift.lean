module

public import PaperLib.ModelTheory.MultiSorted.Defs
public import PaperLib.RingTheory.Henselian.Valuation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Sorted Denef–Pas Language and Multi-Step Hensel–Newton Root Lifting

This module develops two foundational pillars for valued fields under standard Lean axioms:

1. **Three-sorted Denef–Pas language (`ValuedFieldSort`, `denefPasLang`, `denefPasStructure`,
   `denefPasEquivOfRingEquiv`)**: the three-sorted language `(K, Γ₀, k)` of Krull valued fields
   with field, residue-field, and ordered-value-group-with-zero operations together with the
   valuation `val` and totalized residue map `res`, functoriality of `denefPasEquivOfRingEquiv`
   under identity and composition, and a concrete non-vacuity witness on `ℚ⸨X⸩`
   (`denefPas_laurentSeries_witness`).
2. **Multi-step Hensel–Newton root lifting (`newtonStep`, `newtonIter`,
   `henselianValuedField_newtonIter_converges`, `henselianValuedField_newtonPolygon_lift`)**:
   explicit quadratic Newton-iteration convergence bounds and unique Henselian root lifting over
   arbitrary Krull valuation rings, accompanied by a non-unit-derivative witness on `ℚ⸨X⸩`
   (`henselianValuedField_laurentSeries_witness`) and a non-Henselian sharpness witness on
   `ℤ_{(5)} ⊂ ℚ` (`henselianValuedField_ratFive_negative_witness`).
-/

public section

namespace ModelTheory.MorleyKPTValued

open Polynomial FirstOrder IsLocalRing
open scoped LaurentSeries PowerSeries

/-! ### 1. Three-Sorted Denef–Pas Language for Krull Valued Fields -/

section DenefPas
open FirstOrder.MSLanguage

/-- The three sorts of a Krull valued field: valued field, value group, and residue field. -/
inductive ValuedFieldSort : Type | vf | vg | rf deriving DecidableEq

/-- Function symbols of the three-sorted Denef–Pas valued-field language. -/
inductive DenefPasFunc : (n : ℕ) → (Fin n → ValuedFieldSort) → ValuedFieldSort → Type
  | vfZero : DenefPasFunc 0 Fin.elim0 .vf
  | vfOne : DenefPasFunc 0 Fin.elim0 .vf
  | vfNeg : DenefPasFunc 1 (fun _ ↦ .vf) .vf
  | vfAdd : DenefPasFunc 2 (fun _ ↦ .vf) .vf
  | vfMul : DenefPasFunc 2 (fun _ ↦ .vf) .vf
  | rfZero : DenefPasFunc 0 Fin.elim0 .rf
  | rfOne : DenefPasFunc 0 Fin.elim0 .rf
  | rfNeg : DenefPasFunc 1 (fun _ ↦ .rf) .rf
  | rfAdd : DenefPasFunc 2 (fun _ ↦ .rf) .rf
  | rfMul : DenefPasFunc 2 (fun _ ↦ .rf) .rf
  | vgOne : DenefPasFunc 0 Fin.elim0 .vg
  | vgZero : DenefPasFunc 0 Fin.elim0 .vg
  | vgMul : DenefPasFunc 2 (fun _ ↦ .vg) .vg
  | val : DenefPasFunc 1 (fun _ ↦ .vf) .vg
  | res : DenefPasFunc 1 (fun _ ↦ .vf) .rf

/-- Relation symbols of the three-sorted Denef–Pas valued-field language. -/
inductive DenefPasRel : (n : ℕ) → (Fin n → ValuedFieldSort) → Type
  | vgLe : DenefPasRel 2 (fun _ ↦ .vg)

/-- The three-sorted Denef–Pas / Robinson language of Krull valued fields `(K, Γ₀, k)`. -/
@[expose] def denefPasLang : MSLanguage.{0, 0, 0} ValuedFieldSort :=
  ⟨DenefPasFunc, DenefPasRel⟩

/-- Canonical three-sorted carrier family for a Krull valued field `(K, O)`. -/
abbrev denefPasCarrier {K : Type*} [Field K] (O : ValuationSubring K) :
    ValuedFieldSort → Type _
  | .vf => K
  | .vg => O.ValueGroup
  | .rf => ResidueField O

/-- Canonical residue map `K → ResidueField O` (sending `x ∉ O` to `0`). -/
noncomputable def denefPasResMap {K : Type*} [Field K] (O : ValuationSubring K) (x : K) :
    ResidueField O := by
  classical exact if h : x ∈ O then residue O ⟨x, h⟩ else 0

/-- Canonical `denefPasLang`-structure on `denefPasCarrier O` for `O : ValuationSubring K`. -/
noncomputable instance denefPasStructure {K : Type*} [Field K] (O : ValuationSubring K) :
    denefPasLang.MSStructure (denefPasCarrier O) where
  funMap := fun f x ↦ match f with
    | .vfZero => (0 : K)
    | .vfOne => (1 : K)
    | .vfNeg => -(x 0)
    | .vfAdd => x 0 + x 1
    | .vfMul => x 0 * x 1
    | .rfZero => (0 : ResidueField O)
    | .rfOne => (1 : ResidueField O)
    | .rfNeg => -(x 0)
    | .rfAdd => x 0 + x 1
    | .rfMul => x 0 * x 1
    | .vgOne => (1 : O.ValueGroup)
    | .vgZero => (0 : O.ValueGroup)
    | .vgMul => x 0 * x 1
    | .val => O.valuation (x 0)
    | .res => denefPasResMap O (x 0)
  relMap := fun r ↦ match r with | .vgLe => {x | x 0 ≤ x 1}

/-- Evaluation of `denefPasResMap` on an element of the valuation subring `O`. -/
@[simp] theorem denefPasResMap_of_mem {K : Type*} [Field K] (O : ValuationSubring K) {x : K}
    (hx : x ∈ O) : denefPasResMap O x = residue O ⟨x, hx⟩ := by
  classical unfold denefPasResMap; split_ifs; rfl

/-- Evaluation of `denefPasResMap` outside the valuation subring `O`. -/
@[simp] theorem denefPasResMap_of_not_mem {K : Type*} [Field K] (O : ValuationSubring K) {x : K}
    (hx : x ∉ O) : denefPasResMap O x = 0 := by
  classical unfold denefPasResMap; split_ifs; rfl

/-- Interpretation of the valuation function symbol in `denefPasStructure`. -/
@[simp] theorem denefPasStructure_val {K : Type*} [Field K] (O : ValuationSubring K) (x : K) :
    MSStructure.funMap (L := denefPasLang) (M := denefPasCarrier O) DenefPasFunc.val
      (fun _ ↦ x) = O.valuation x := rfl

/-- Interpretation of the residue function symbol in `denefPasStructure`. -/
@[simp] theorem denefPasStructure_res {K : Type*} [Field K] (O : ValuationSubring K) (x : K) :
    MSStructure.funMap (L := denefPasLang) (M := denefPasCarrier O) DenefPasFunc.res
      (fun _ ↦ x) = denefPasResMap O x := rfl

/-- Interpretation of the value-group order relation symbol in `denefPasStructure`. -/
@[simp] theorem denefPasStructure_vgLe {K : Type*} [Field K] (O : ValuationSubring K)
    (γ : Fin 2 → O.ValueGroup) :
    γ ∈ MSStructure.relMap (L := denefPasLang) (M := denefPasCarrier O) DenefPasRel.vgLe ↔
      γ 0 ≤ γ 1 := Iff.rfl

/-- Valuation divisibility `O.valuation a ≤ O.valuation b` for `b ≠ 0` iff `a / b ∈ O`. -/
theorem val_le_iff_div_mem {L : Type*} [Field L] (O : ValuationSubring L) (a : L)
    {b : L} (hb : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀,
    div_le_one₀ (zero_lt_iff.mpr (O.valuation.ne_zero_iff.mpr hb))]

/-- Compatibility of valuation comparison with `ValuationSubring.comap`. -/
theorem val_le_of_comap {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {O₁ : ValuationSubring K₁} {O₂ : ValuationSubring K₂}
    (e : K₁ →+* K₂) (he : O₂.comap e = O₁) (x y : K₁) :
    O₂.valuation (e x) ≤ O₂.valuation (e y) ↔ O₁.valuation x ≤ O₁.valuation y := by
  by_cases hy : y = 0; · subst hy; simp
  rw [val_le_iff_div_mem O₂ (e x) (by simpa using hy), val_le_iff_div_mem O₁ x hy, ← map_div₀]
  change x / y ∈ O₂.comap e ↔ x / y ∈ O₁; rw [he]

private noncomputable def denefPasValRingEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {O₁ : ValuationSubring K₁} {O₂ : ValuationSubring K₂}
    (e : K₁ ≃+* K₂) (he : O₂.comap e.toRingHom = O₁) : O₁ ≃+* O₂ where
  toFun x := ⟨e x.1, he ▸ x.2⟩
  invFun y := ⟨e.symm y.1, by rw [← he]; change e (e.symm y.1) ∈ O₂; simp⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add e _ _)

private noncomputable def denefPasVGMap {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {O₁ : ValuationSubring K₁} {O₂ : ValuationSubring K₂}
    (e : K₁ ≃+* K₂) (γ : O₁.ValueGroup) : O₂.ValueGroup :=
  O₂.valuation (e (O₁.valuation_surjective γ).choose)

private theorem denefPasVGMap_val {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {O₁ : ValuationSubring K₁} {O₂ : ValuationSubring K₂}
    (e : K₁ ≃+* K₂) (he : O₂.comap e.toRingHom = O₁) (x : K₁) :
    denefPasVGMap (O₁ := O₁) (O₂ := O₂) e (O₁.valuation x) = O₂.valuation (e x) := by
  have hx' := (O₁.valuation_surjective (O₁.valuation x)).choose_spec
  have hle := val_le_of_comap e.toRingHom he
  exact le_antisymm ((hle _ _).mpr hx'.le) ((hle _ _).mpr hx'.ge)

private theorem res_mapEquiv_residue {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) (x : A) :
    ResidueField.mapEquiv e (residue A x) = residue B (e x) := by
  have : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  exact ResidueField.map_residue e.toRingHom x

/-- Functorial `denefPasLang`-isomorphism induced by a valued-field ring isomorphism. -/
noncomputable def denefPasEquivOfRingEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {O₁ : ValuationSubring K₁} {O₂ : ValuationSubring K₂}
    (e : K₁ ≃+* K₂) (he : O₂.comap e.toRingHom = O₁) :
    denefPasCarrier O₁ ≃[denefPasLang] denefPasCarrier O₂ := by
  have he' : O₁.comap e.symm.toRingHom = O₂ := by
    ext y; rw [← he]; change e (e.symm y) ∈ O₂ ↔ y ∈ O₂; simp
  let eRes := ResidueField.mapEquiv (denefPasValRingEquiv e he)
  refine
    { toEquiv := fun s ↦ match s with
        | .vf => e.toEquiv | .rf => eRes.toEquiv
        | .vg => ⟨denefPasVGMap e, denefPasVGMap e.symm,
            fun γ ↦ by obtain ⟨x, rfl⟩ := O₁.valuation_surjective γ
                       rw [denefPasVGMap_val e he, denefPasVGMap_val e.symm he',
                         e.symm_apply_apply],
            fun γ ↦ by obtain ⟨y, rfl⟩ := O₂.valuation_surjective γ
                       rw [denefPasVGMap_val e.symm he', denefPasVGMap_val e he,
                         e.apply_symm_apply]⟩
      map_fun' := fun f x ↦ ?_, map_rel' := fun r x ↦ ?_ }
  · cases f with
    | vfZero => exact map_zero e
    | vfOne => exact map_one e
    | vfNeg => exact map_neg e _
    | vfAdd => exact map_add e _ _
    | vfMul => exact map_mul e _ _
    | rfZero => exact map_zero eRes
    | rfOne => exact map_one eRes
    | rfNeg => exact map_neg eRes _
    | rfAdd => exact map_add eRes _ _
    | rfMul => exact map_mul eRes _ _
    | vgOne =>
      change denefPasVGMap e 1 = 1
      rw [← map_one O₁.valuation, denefPasVGMap_val e he, map_one, map_one]
    | vgZero =>
      change denefPasVGMap e 0 = 0
      rw [← map_zero O₁.valuation, denefPasVGMap_val e he, map_zero, map_zero]
    | vgMul =>
      obtain ⟨a, ha⟩ := O₁.valuation_surjective (x 0)
      obtain ⟨b, hb⟩ := O₁.valuation_surjective (x 1)
      change denefPasVGMap e (x 0 * x 1) = denefPasVGMap e (x 0) * denefPasVGMap e (x 1)
      rw [← ha, ← hb, ← map_mul, denefPasVGMap_val e he, denefPasVGMap_val e he,
        denefPasVGMap_val e he, map_mul, map_mul]
    | val => exact denefPasVGMap_val e he (x 0)
    | res =>
      change eRes (denefPasResMap O₁ (x 0)) = denefPasResMap O₂ (e (x 0))
      by_cases hx : x 0 ∈ O₁
      · rw [denefPasResMap_of_mem O₁ hx, denefPasResMap_of_mem O₂ (by rw [← he] at hx; exact hx)]
        exact res_mapEquiv_residue (denefPasValRingEquiv e he) ⟨x 0, hx⟩
      · rw [denefPasResMap_of_not_mem O₁ hx,
          denefPasResMap_of_not_mem O₂ (fun h ↦ hx (by rw [← he]; exact h)), map_zero]
  · cases r with | vgLe =>
    obtain ⟨a, ha⟩ := O₁.valuation_surjective (x 0)
    obtain ⟨b, hb⟩ := O₁.valuation_surjective (x 1)
    change denefPasVGMap e (x 0) ≤ denefPasVGMap e (x 1) ↔ x 0 ≤ x 1
    rw [← ha, ← hb, denefPasVGMap_val e he, denefPasVGMap_val e he]
    exact val_le_of_comap e.toRingHom he a b

/-- Action of `denefPasEquivOfRingEquiv` on the valued-field sort. -/
@[simp] theorem denefPasEquivOfRingEquiv_vf {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {O₁ : ValuationSubring K₁} {O₂ : ValuationSubring K₂}
    (e : K₁ ≃+* K₂) (he : O₂.comap e.toRingHom = O₁) (x : K₁) :
    denefPasEquivOfRingEquiv e he .vf x = e x := by
  unfold denefPasEquivOfRingEquiv; rfl

/-- Action of `denefPasEquivOfRingEquiv` on value-group elements `O₁.valuation x`. -/
@[simp] theorem denefPasEquivOfRingEquiv_vg_val {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {O₁ : ValuationSubring K₁} {O₂ : ValuationSubring K₂}
    (e : K₁ ≃+* K₂) (he : O₂.comap e.toRingHom = O₁) (x : K₁) :
    denefPasEquivOfRingEquiv e he .vg (O₁.valuation x) = O₂.valuation (e x) :=
  denefPasVGMap_val e he x

/-- Action of `denefPasEquivOfRingEquiv` on residue elements `residue O₁ x`. -/
@[simp] theorem denefPasEquivOfRingEquiv_rf_residue {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {O₁ : ValuationSubring K₁} {O₂ : ValuationSubring K₂}
    (e : K₁ ≃+* K₂) (he : O₂.comap e.toRingHom = O₁) (x : O₁) :
    denefPasEquivOfRingEquiv e he .rf (residue O₁ x) =
      residue O₂ ⟨e x.1, he ▸ x.2⟩ :=
  res_mapEquiv_residue (denefPasValRingEquiv e he) x

/-- Identity functoriality for `denefPasEquivOfRingEquiv`. -/
theorem denefPasEquivOfRingEquiv_refl {K : Type*} [Field K] (O : ValuationSubring K) :
    denefPasEquivOfRingEquiv (RingEquiv.refl K) (by ext x; rfl) =
      MSLanguage.Equiv.refl denefPasLang (denefPasCarrier O) := by
  ext s x; cases s with
  | vf => rfl
  | vg => obtain ⟨a, rfl⟩ := O.valuation_surjective x
          exact denefPasVGMap_val (RingEquiv.refl K) (by ext y; rfl) a
  | rf => obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := O) x
          exact res_mapEquiv_residue (denefPasValRingEquiv (RingEquiv.refl K) _) a

/-- Composition functoriality for `denefPasEquivOfRingEquiv`. -/
theorem denefPasEquivOfRingEquiv_comp {K₁ K₂ K₃ : Type*} [Field K₁] [Field K₂] [Field K₃]
    {O₁ : ValuationSubring K₁} {O₂ : ValuationSubring K₂} {O₃ : ValuationSubring K₃}
    (e₁ : K₁ ≃+* K₂) (h₁ : O₂.comap e₁.toRingHom = O₁)
    (e₂ : K₂ ≃+* K₃) (h₂ : O₃.comap e₂.toRingHom = O₂) :
    denefPasEquivOfRingEquiv (e₁.trans e₂)
      (by ext x; change e₂ (e₁ x) ∈ O₃ ↔ x ∈ O₁; rw [← h₁, ← h₂]; rfl) =
    (denefPasEquivOfRingEquiv e₂ h₂).comp (denefPasEquivOfRingEquiv e₁ h₁) := by
  have h₁₂ : O₃.comap (e₁.trans e₂).toRingHom = O₁ := by
    ext x; change e₂ (e₁ x) ∈ O₃ ↔ x ∈ O₁; rw [← h₁, ← h₂]; rfl
  ext s x; cases s with
  | vf => rfl
  | vg => obtain ⟨a, rfl⟩ := O₁.valuation_surjective x
          change denefPasVGMap (e₁.trans e₂) _ = denefPasVGMap e₂ (denefPasVGMap e₁ _)
          rw [denefPasVGMap_val (e₁.trans e₂) h₁₂, denefPasVGMap_val e₁ h₁,
            denefPasVGMap_val e₂ h₂]; rfl
  | rf => obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := O₁) x
          change ResidueField.mapEquiv _ (residue O₁ a) =
            ResidueField.mapEquiv _ (ResidueField.mapEquiv _ (residue O₁ a))
          rw [res_mapEquiv_residue, res_mapEquiv_residue, res_mapEquiv_residue]; rfl

/-- Concrete non-vacuity witness for the Denef–Pas language and structure on `ℚ⸨X⸩`. -/
theorem denefPas_laurentSeries_witness :
    let v : Valuation ℚ⸨X⸩ (WithZero (Multiplicative ℤ)) := Valued.v
    let O := v.valuationSubring
    let T : ℚ⸨X⸩ := ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩)
    O.valuation T < O.valuation (1 : ℚ⸨X⸩) ∧
      denefPasResMap O (1 : ℚ⸨X⸩) ≠ 0 ∧
      denefPasResMap O T⁻¹ = 0 ∧
      (![O.valuation T, O.valuation (1 : ℚ⸨X⸩)] ∈
        MSStructure.relMap (L := denefPasLang) (M := denefPasCarrier O) DenefPasRel.vgLe) ∧
      (![O.valuation (1 : ℚ⸨X⸩), O.valuation T] ∉
        MSStructure.relMap (L := denefPasLang) (M := denefPasCarrier O) DenefPasRel.vgLe) := by
  intro v O T
  have hvT : v T = WithZero.exp (-1 : ℤ) := by
    simpa [v, T] using LaurentSeries.valuation_X_pow (K := ℚ) 1
  have hT_ne : T ≠ 0 := fun h0 ↦
    WithZero.coe_ne_zero (hvT.symm.trans (by rw [h0, map_zero]))
  have hT_inv_nmem : T⁻¹ ∉ O := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvT, ← WithZero.exp_neg, neg_neg,
      ← WithZero.exp_zero]
    exact not_le_of_gt (WithZero.exp_lt_exp.mpr (by omega))
  have hT_lt : O.valuation T < O.valuation (1 : ℚ⸨X⸩) := by
    have hgt : 1 < O.valuation T⁻¹ := by
      rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hT_inv_nmem
    rw [map_inv₀, one_lt_inv₀ (zero_lt_iff.mpr (O.valuation.ne_zero_iff.mpr hT_ne))] at hgt
    simpa [map_one] using hgt
  refine ⟨hT_lt, ?_, denefPasResMap_of_not_mem O hT_inv_nmem, ?_, ?_⟩
  · rw [denefPasResMap_of_mem O O.one_mem]
    change residue O (1 : O) ≠ 0
    rw [map_one]; exact one_ne_zero
  · exact (denefPasStructure_vgLe O ![O.valuation T, O.valuation (1 : ℚ⸨X⸩)]).mpr hT_lt.le
  · exact fun h ↦ not_le_of_gt hT_lt
      ((denefPasStructure_vgLe O ![O.valuation (1 : ℚ⸨X⸩), O.valuation T]).mp h)

end DenefPas

/-! ### 2. Multi-Step Hensel–Newton Root Lifting -/

section HenselNewton

/-- One Newton–Raphson step `a - f(a) / f'(a)` for `f : K[X]` at `a : K`. -/
noncomputable def newtonStep {K : Type*} [Field K] (f : K[X]) (a : K) : K :=
  a - f.eval a / f.derivative.eval a

/-- Defining formula for `newtonStep`. -/
theorem newtonStep_def {K : Type*} [Field K] (f : K[X]) (a : K) :
    newtonStep f a = a - f.eval a / f.derivative.eval a := by
  unfold newtonStep; rfl

/-- The `n`-th Newton iterate starting from `a₀ : K` for `f : K[X]`. -/
noncomputable def newtonIter {K : Type*} [Field K] (f : K[X]) (a₀ : K) : ℕ → K
  | 0 => a₀
  | n + 1 => newtonStep f (newtonIter f a₀ n)

/-- Base case of `newtonIter`. -/
@[simp] theorem newtonIter_zero {K : Type*} [Field K] (f : K[X]) (a₀ : K) :
    newtonIter f a₀ 0 = a₀ := by
  unfold newtonIter; rfl

/-- Recursive step of `newtonIter`. -/
@[simp] theorem newtonIter_succ {K : Type*} [Field K] (f : K[X]) (a₀ : K) (n : ℕ) :
    newtonIter f a₀ (n + 1) = newtonStep f (newtonIter f a₀ n) := by
  conv_lhs => unfold newtonIter

private theorem taylor_tail_bound {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (p : v.valuationSubring[X]) (a : v.valuationSubring) {h : K}
    (hh : v h ≤ 1) :
    v ((p.map v.valuationSubring.subtype).eval ((a : K) + h) -
        (((p.eval a : v.valuationSubring) : K) +
          ((p.derivative.eval a : v.valuationSubring) : K) * h)) ≤ v h ^ 2 ∧
    v ((p.map v.valuationSubring.subtype).eval ((a : K) + h) -
        ((p.eval a : v.valuationSubring) : K)) ≤ v h := by
  let O := v.valuationSubring; let g := Polynomial.taylor a p
  have htg : (p.map O.subtype).eval ((a : K) + h) = (g.map O.subtype).eval h := by
    rw [show g.map O.subtype = Polynomial.taylor (a : K) (p.map O.subtype) from
      Polynomial.map_taylor p a O.subtype, Polynomial.taylor_eval, add_comm]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (le_max_left 2 (g.natDegree + 1))
  have hsum : (g.map O.subtype).eval h =
      ∑ i ∈ Finset.range (k + 2), ((g.coeff i : O) : K) * h ^ i := by
    rw [← hk, Polynomial.eval_eq_sum_range' (n := max 2 (g.natDegree + 1))]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.coeff_map, O.subtype_apply]
    · exact lt_of_le_of_lt Polynomial.natDegree_map_le
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hterm : ∀ j d, v (((g.coeff (j + d) : O) : K) * h ^ (j + d)) ≤ v h ^ d := fun j d ↦ by
    rw [map_mul, map_pow, pow_add]
    exact (mul_le_mul ((v.mem_valuationSubring_iff _).mp (g.coeff _).2)
      (mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hh) zero_le) zero_le zero_le_one).trans
      (by rw [one_mul, one_mul])
  refine ⟨?_, ?_⟩
  · rw [htg, hsum, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, pow_zero, mul_one, pow_one, g, Polynomial.taylor_coeff_zero,
      Polynomial.taylor_coeff_one]
    rw [show (∑ i ∈ Finset.range k, ((g.coeff (i + 1 + 1) : O) : K) * h ^ (i + 1 + 1)) +
        ((p.derivative.eval a : O) : K) * h + ((p.eval a : O) : K) -
        (((p.eval a : O) : K) + ((p.derivative.eval a : O) : K) * h) =
        ∑ i ∈ Finset.range k, ((g.coeff (i + 2) : O) : K) * h ^ (i + 2) by ring]
    exact v.map_sum_le fun i _ ↦ hterm i 2
  · rw [htg, hsum, show k + 2 = (k + 1) + 1 by omega, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, g, Polynomial.taylor_coeff_zero, add_sub_cancel_right]
    exact v.map_sum_le fun i _ ↦ by simpa using hterm i 1

private theorem newtonStep_single {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (f : v.valuationSubring[X]) (a : v.valuationSubring)
    (hlt : v (f.eval a : v.valuationSubring) < v (f.derivative.eval a : v.valuationSubring) ^ 2) :
    let fK := f.map v.valuationSubring.subtype
    let a' := newtonStep fK (a : K)
    a' ∈ v.valuationSubring ∧
      v (a' - (a : K)) * v ((f.derivative.eval a : v.valuationSubring) : K) =
        v ((f.eval a : v.valuationSubring) : K) ∧
      v (a' - (a : K)) < v ((f.derivative.eval a : v.valuationSubring) : K) ∧
      v (fK.derivative.eval a') = v ((f.derivative.eval a : v.valuationSubring) : K) ∧
      v (fK.eval a') * v ((f.derivative.eval a : v.valuationSubring) : K) ^ 2 ≤
        v ((f.eval a : v.valuationSubring) : K) ^ 2 ∧
      v (fK.eval a') < v (fK.derivative.eval a') ^ 2 := by
  let O := v.valuationSubring; let fK := f.map O.subtype
  let y : K := (f.eval a : O); let d : K := (f.derivative.eval a : O)
  have hd_ne : d ≠ 0 := v.coe_eval_derivative_ne_zero_of_lt_sq hlt
  have hvd_pos : (0 : Γ₀) < v d := zero_lt_iff.mpr (v.ne_zero_iff.mpr hd_ne)
  have hfK_d : fK.derivative = f.derivative.map O.subtype := Polynomial.derivative_map f O.subtype
  have hev_a : fK.eval (a : K) = y := Polynomial.eval_map_apply O.subtype a
  have hder_a : fK.derivative.eval (a : K) = d := by
    rw [hfK_d]; exact Polynomial.eval_map_apply O.subtype a
  set h : K := -y / d
  have ha'_eq : newtonStep fK (a : K) = (a : K) + h := by
    rw [newtonStep_def, hev_a, hder_a]; ring
  have hvh_mul : v h * v d = v y := by
    rw [show h = -y / d from rfl, map_div₀, v.map_neg]
    exact div_mul_cancel₀ _ (ne_of_gt hvd_pos)
  have hvh_lt : v h < v d := by
    rw [← mul_lt_mul_iff_left₀ hvd_pos, mul_comm (v d), hvh_mul, ← sq]; exact hlt
  have hvh_le : v h ≤ 1 :=
    hvh_lt.le.trans ((v.mem_valuationSubring_iff _).mp (f.derivative.eval a).2)
  have hval_f' : v (fK.eval (newtonStep fK (a : K))) ≤ v h ^ 2 := by
    have h1 := (taylor_tail_bound v f a hvh_le).1
    change v (fK.eval ((a : K) + h) - (y + d * h)) ≤ v h ^ 2 at h1
    rwa [← ha'_eq, show y + d * h = 0 by simp only [h]; field_simp [hd_ne]; ring, sub_zero] at h1
  have hder_eq : v (fK.derivative.eval (newtonStep fK (a : K))) = v d := by
    have h1 := (taylor_tail_bound v f.derivative a hvh_le).2
    change v ((f.derivative.map O.subtype).eval ((a : K) + h) - d) ≤ v h at h1
    rw [← ha'_eq, ← hfK_d] at h1; have hlt_d := lt_of_le_of_lt h1 hvh_lt
    rw [show fK.derivative.eval (newtonStep fK (a : K)) =
        (fK.derivative.eval (newtonStep fK (a : K)) - d) + d by ring,
      v.map_add_of_distinct_val (ne_of_lt hlt_d), max_eq_right hlt_d.le]
  refine ⟨by rw [ha'_eq]; exact add_mem a.2 ((v.mem_valuationSubring_iff _).mpr hvh_le),
    by rw [ha'_eq, add_sub_cancel_left]; exact hvh_mul,
    by rw [ha'_eq, add_sub_cancel_left]; exact hvh_lt, hder_eq,
    (mul_le_mul_of_nonneg_right hval_f' zero_le).trans (by rw [← mul_pow, hvh_mul]), ?_⟩
  rw [hder_eq]; refine hval_f'.trans_lt ?_; rw [sq, sq]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hvh_lt.le zero_le)
    ((mul_lt_mul_iff_right₀ hvd_pos).mpr hvh_lt)

/-- Multi-step quadratic Hensel–Newton convergence for any valuation `v : Valuation K Γ₀`. -/
theorem henselianValuedField_newtonIter_converges {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (f : v.valuationSubring[X])
    (a₀ : v.valuationSubring)
    (hlt : v (f.eval a₀ : v.valuationSubring) < v (f.derivative.eval a₀ : v.valuationSubring) ^ 2)
    (n : ℕ) :
    let fK := f.map v.valuationSubring.subtype
    let d₀ : K := (f.derivative.eval a₀ : v.valuationSubring)
    newtonIter fK (a₀ : K) n ∈ v.valuationSubring ∧
      v (fK.derivative.eval (newtonIter fK (a₀ : K) n)) = v d₀ ∧
      v (fK.eval (newtonIter fK (a₀ : K) n)) < v d₀ ^ 2 ∧
      v (fK.eval (newtonIter fK (a₀ : K) (n + 1))) * v d₀ ^ 2 ≤
        v (fK.eval (newtonIter fK (a₀ : K) n)) ^ 2 ∧
      v (newtonIter fK (a₀ : K) (n + 1) - newtonIter fK (a₀ : K) n) * v d₀ =
        v (fK.eval (newtonIter fK (a₀ : K) n)) ∧
      v (newtonIter fK (a₀ : K) n - (a₀ : K)) < v d₀ := by
  let O := v.valuationSubring; let fK := f.map O.subtype
  let d₀ : K := (f.derivative.eval a₀ : O)
  have hvfd_pos : (0 : Γ₀) < v d₀ :=
    zero_lt_iff.mpr (v.ne_zero_iff.mpr (v.coe_eval_derivative_ne_zero_of_lt_sq hlt))
  have hfK_d : fK.derivative = f.derivative.map O.subtype := Polynomial.derivative_map f O.subtype
  have hbase : ∀ m : ℕ,
      newtonIter fK (a₀ : K) m ∈ O ∧
        v (fK.derivative.eval (newtonIter fK (a₀ : K) m)) = v d₀ ∧
        v (fK.eval (newtonIter fK (a₀ : K) m)) < v d₀ ^ 2 ∧
        v (newtonIter fK (a₀ : K) m - (a₀ : K)) < v d₀ := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨a₀.2,
        by rw [newtonIter_zero, hfK_d]; exact congrArg v (Polynomial.eval_map_apply O.subtype a₀),
        by rw [newtonIter_zero, show fK.eval (a₀ : K) = (f.eval a₀ : O) from
            Polynomial.eval_map_apply O.subtype a₀]; exact hlt,
        by rw [newtonIter_zero, sub_self, map_zero]; exact hvfd_pos⟩
    | succ m ih =>
      obtain ⟨hmem, hder, hltm, hball⟩ := ih
      let am : O := ⟨newtonIter fK (a₀ : K) m, hmem⟩
      have hder_am : v ((f.derivative.eval am : O) : K) = v d₀ := by
        rw [← O.subtype_apply, ← Polynomial.eval_map_apply, ← hfK_d]; exact hder
      obtain ⟨hmem', _, hstep_lt, hder', _, hnext_lt⟩ := newtonStep_single v f am
        (by rw [← O.subtype_apply, ← Polynomial.eval_map_apply, hder_am]; exact hltm)
      refine ⟨hmem', by rw [newtonIter_succ]; exact hder'.trans hder_am,
        by rw [newtonIter_succ]; rw [hder', hder_am] at hnext_lt; exact hnext_lt, ?_⟩
      rw [newtonIter_succ, show newtonStep fK (am : K) - (a₀ : K) =
        (newtonStep fK (am : K) - (am : K)) + ((am : K) - (a₀ : K)) by ring]
      exact v.map_add_lt (hder_am ▸ hstep_lt) hball
  obtain ⟨hmem, hder, hlt_n, hball⟩ := hbase n
  let an : O := ⟨newtonIter fK (a₀ : K) n, hmem⟩
  have hder_an : v ((f.derivative.eval an : O) : K) = v d₀ := by
    rw [← O.subtype_apply, ← Polynomial.eval_map_apply, ← hfK_d]; exact hder
  have heval_an : ((f.eval an : O) : K) = fK.eval (newtonIter fK (a₀ : K) n) :=
    (Polynomial.eval_map_apply O.subtype an).symm
  obtain ⟨_, hstep_mul, _, _, hquad, _⟩ :=
    newtonStep_single v f an (by rw [heval_an, hder_an]; exact hlt_n)
  rw [hder_an, heval_an] at hstep_mul hquad
  exact ⟨hmem, hder, hlt_n, hquad, hstep_mul, hball⟩

/-- **Multi-Step Hensel–Newton Root Lifting (`henselianValuedField_newtonPolygon_lift`)**. -/
theorem henselianValuedField_newtonPolygon_lift {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [HenselianLocalRing v.valuationSubring]
    (f : v.valuationSubring[X]) (a₀ : v.valuationSubring)
    (hlt : v (f.eval a₀ : v.valuationSubring) < v (f.derivative.eval a₀ : v.valuationSubring) ^ 2) :
    let fK := f.map v.valuationSubring.subtype
    let d₀ : K := (f.derivative.eval a₀ : v.valuationSubring)
    ∃! a : v.valuationSubring,
      f.IsRoot a ∧ v ((a : K) - (a₀ : K)) < v d₀ ∧
      v ((a : K) - (a₀ : K)) * v d₀ = v ((f.eval a₀ : v.valuationSubring) : K) ∧
      v ((f.derivative.eval a : v.valuationSubring) : K) = v d₀ ∧
      ∀ n : ℕ,
        newtonIter fK (a₀ : K) n ∈ v.valuationSubring ∧
        v (fK.derivative.eval (newtonIter fK (a₀ : K) n)) = v d₀ ∧
        v (fK.eval (newtonIter fK (a₀ : K) (n + 1))) * v d₀ ^ 2 ≤
          v (fK.eval (newtonIter fK (a₀ : K) n)) ^ 2 ∧
        v ((a : K) - newtonIter fK (a₀ : K) n) * v d₀ =
          v (fK.eval (newtonIter fK (a₀ : K) n)) := by
  let O := v.valuationSubring; let fK := f.map O.subtype
  let d₀ : K := (f.derivative.eval a₀ : O)
  have hvfd_ne : v d₀ ≠ 0 := v.ne_zero_iff.mpr (v.coe_eval_derivative_ne_zero_of_lt_sq hlt)
  obtain ⟨a, ⟨ha_root, ha_ball⟩, ha_uniq⟩ := v.existsUnique_isRoot_valuation_sub_lt f a₀ hlt
  refine ⟨a, ⟨ha_root, ha_ball,
    by rw [v.valuation_sub_eq_div_of_isRoot hlt ha_root ha_ball]; exact div_mul_cancel₀ _ hvfd_ne,
    v.valuation_derivative_eval_eq_of_isRoot hlt ha_root ha_ball, fun n ↦ ?_⟩,
    fun b hb ↦ ha_uniq b ⟨hb.1, hb.2.1⟩⟩
  obtain ⟨hmem, hder, hlt_n, hquad, _, hball_n⟩ :=
    henselianValuedField_newtonIter_converges v f a₀ hlt n
  let an : O := ⟨newtonIter fK (a₀ : K) n, hmem⟩
  have hder_an : v ((f.derivative.eval an : O) : K) = v d₀ := by
    rw [← O.subtype_apply, ← Polynomial.eval_map_apply, ← Polynomial.derivative_map]; exact hder
  have heval_an : ((f.eval an : O) : K) = fK.eval (newtonIter fK (a₀ : K) n) :=
    (Polynomial.eval_map_apply O.subtype an).symm
  have hball_a_an : v ((a : K) - (an : K)) < v ((f.derivative.eval an : O) : K) := by
    rw [hder_an, show (a : K) - (an : K) = ((a : K) - (a₀ : K)) + -((an : K) - (a₀ : K)) by ring]
    exact v.map_add_lt ha_ball (by rw [v.map_neg]; exact hball_n)
  have hdiv := v.valuation_sub_eq_div_of_isRoot (by rw [heval_an, hder_an]; exact hlt_n)
    ha_root hball_a_an
  rw [hder_an, heval_an] at hdiv
  exact ⟨hmem, hder, hquad, by
    change v ((a : K) - (an : K)) * v d₀ = _; rw [hdiv]; exact div_mul_cancel₀ _ hvfd_ne⟩

/-- Positive witness for `henselianValuedField_newtonPolygon_lift` on `ℚ⸨X⸩`. -/
theorem henselianValuedField_laurentSeries_witness :
    let v : Valuation ℚ⸨X⸩ (WithZero (Multiplicative ℤ)) := Valued.v
    HenselianLocalRing v.valuationSubring ∧
      ∃ (f : v.valuationSubring[X]) (a₀ : v.valuationSubring),
        v (f.eval a₀ : v.valuationSubring) < v (f.derivative.eval a₀ : v.valuationSubring) ^ 2 ∧
        ∃! a : v.valuationSubring, f.IsRoot a ∧
          v ((a : ℚ⸨X⸩) - (a₀ : ℚ⸨X⸩)) <
            v ((f.derivative.eval a₀ : v.valuationSubring) : ℚ⸨X⸩) := by
  refine ⟨LaurentSeries.henselianLocalRing_valuationSubring ℚ, ?_⟩
  have h := LaurentSeries.existsUnique_isRoot_nonunit_derivative_rat
  exact ⟨_, 0, h.2.1, Valuation.existsUnique_isRoot_valuation_sub_lt _ _ 0 h.2.1⟩

/-- Negative sharpness witness on `ValuationSubring.ratFiveValuationSubring` of `ℚ`. -/
theorem henselianValuedField_ratFive_negative_witness :
    ¬ HenselianLocalRing ValuationSubring.ratFiveValuationSubring ∧
      ∃ (f : ValuationSubring.ratFiveValuationSubring[X])
        (a₀ : ValuationSubring.ratFiveValuationSubring),
        ValuationSubring.ratFiveValuationSubring.valuation
            ((f.eval a₀ : ValuationSubring.ratFiveValuationSubring) : ℚ) <
          ValuationSubring.ratFiveValuationSubring.valuation
            ((f.derivative.eval a₀ : ValuationSubring.ratFiveValuationSubring) : ℚ) ^ 2 ∧
        ∀ a : ValuationSubring.ratFiveValuationSubring, ¬ f.IsRoot a := by
  refine ⟨ValuationSubring.not_henselianLocalRing_ratFiveValuationSubring, ?_⟩
  let O := ValuationSubring.ratFiveValuationSubring
  let f : O[X] := Polynomial.X ^ 2 - Polynomial.C 6; let a₀ : O := 1
  have h2 : ((2 : O) : ℚ) = 2 := map_ofNat O.subtype 2
  have h5 : ((5 : O) : ℚ) = 5 := map_ofNat O.subtype 5
  have h6 : ((6 : O) : ℚ) = 6 := map_ofNat O.subtype 6
  have hlt : O.valuation ((f.eval a₀ : O) : ℚ) <
      O.valuation ((f.derivative.eval a₀ : O) : ℚ) ^ 2 := by
    have hfe : ((f.eval a₀ : O) : ℚ) = -5 := by
      have h : f.eval a₀ = -(5 : O) := by simp [f, a₀]; norm_num
      rw [h, NegMemClass.coe_neg, h5]
    have hfde : ((f.derivative.eval a₀ : O) : ℚ) = 2 := by
      have h : f.derivative.eval a₀ = (2 : O) := by simp [f, a₀, Polynomial.derivative_pow]
      rw [h, h2]
    rw [hfe, hfde, O.valuation.map_neg]
    have h2u : IsUnit (2 : O) := isUnit_iff_exists_inv.mpr
      ⟨⟨(2 : ℚ)⁻¹, by rw [ValuationSubring.mem_ratFiveValuationSubring_iff]; norm_num⟩,
        Subtype.ext (by change ((2 : O) : ℚ) * (2 : ℚ)⁻¹ = 1; rw [h2]; norm_num)⟩
    have hv2 : O.valuation (2 : ℚ) = 1 := by
      rw [← h2]; exact (O.valuation_eq_one_iff (2 : O)).mp h2u
    have hv5 : O.valuation (5 : ℚ) < 1 := by
      rw [← h5]; exact (O.valuation_lt_one_iff (5 : O)).mp
        (by rw [ValuationSubring.maximalIdeal_ratFiveValuationSubring]; exact Ideal.subset_span rfl)
    rw [hv2, one_pow]; exact hv5
  refine ⟨f, a₀, hlt, fun a ha ↦ ?_⟩
  have hroot : (Polynomial.X ^ 2 - Polynomial.C (6 : ℚ)).IsRoot (a : ℚ) := by
    have h := congrArg (fun x : O ↦ (x : ℚ)) ha
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      ZeroMemClass.coe_zero] at h
    simpa [h6] using h
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases ValuationSubring.irreducible_X_sq_sub_six_rat.isUnit_or_isUnit hq with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; simp at this
  · have hmul := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _)
      hu.ne_zero, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu] at hmul
    omega

end HenselNewton

end ModelTheory.MorleyKPTValued
