module

public import PaperLib.FieldTheory.DifferentialGalois.Liouvillian
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.FieldTheory.RatFunc.Derivative
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.Localization

/-!
# Elementary Differential Extensions and Algebraic Liouville Descent

This module develops logarithmic and exponential elementary differential steps, general elementary
differential field extensions, elementary integrability and its algebraic closure properties
(including additive closure in arbitrary characteristic), constant-field algebraic rigidity,
logarithmic-derivative trace/norm formulas, and algebraic single-step Liouville descent in
characteristic zero (Liouville 1835; Rosenlicht 1968, 1976; Bronstein, Section 5.1 and
Theorem 5.5.2).

## Main declarations

- `Derivation.IsLogarithmicElemOver`, `Derivation.isLogarithmicElemOver_def`,
  `Derivation.isLogarithmicElemOver_iff`, `Derivation.IsLogarithmicElemOver.isPrimitiveElemOver`:
  logarithmic elementary step predicate `D_E t = u⁻¹ * D_F u` (`u ≠ 0` in `F`).
- `Derivation.IsExponentialOfDerivOver`, `Derivation.isExponentialOfDerivOver_def`,
  `Derivation.isExponentialOfDerivOver_iff`,
  `Derivation.IsExponentialOfDerivOver.isExponentialElemOver`: exponential elementary step
  predicate `t ≠ 0 ∧ t⁻¹ * D_E t = D_F u` (`u ∈ F`).
- `Derivation.IsRischElementaryStepOver`, `Derivation.isRischElementaryStepOver_def`,
  `Derivation.isRischElementaryStepOver_iff`,
  `Derivation.IsRischElementaryStepOver.isElementaryStepOver`,
  `Derivation.isDifferential_adjoin_of_isRischElementaryStep`: Risch elementary step predicate
  (algebraic, logarithmic, or exponential) and differential closure under adjunction.
- `Derivation.IsElementaryExtension`, `Derivation.isElementaryExtension_def`,
  `Derivation.isElementaryExtension_iff`, `Derivation.IsElementaryExtension.refl`,
  `Derivation.IsElementaryExtension.of_single_step`,
  `Derivation.IsElementaryExtension.isLiouvillianExtension`: elementary differential extension
  towers (without forbidding new constants).
- `Derivation.HasElementaryIntegral`, `Derivation.hasElementaryIntegral_def`,
  `Derivation.hasElementaryIntegral_iff_exists`,
  `Derivation.HasElementaryIntegral.of_isElementaryExtension`,
  `Derivation.HasElementaryIntegral.zero`, `Derivation.HasElementaryIntegral.of_mem_range`,
  `Derivation.HasElementaryIntegral.neg`, `Derivation.HasElementaryIntegral.const_smul`,
  `Derivation.HasElementaryIntegral.add`, `Derivation.HasElementaryIntegral.sub`: elementary
  integrability predicate, linearity closure, and universe-polymorphic invariance.
- `Derivation.isIntegrallyClosedIn_constantSubfield`, `Derivation.hasNoNewConstants_of_isAlgebraic`,
  `Derivation.log_deriv_finset_prod`, `Derivation.algHom_comm_derivation`,
  `Derivation.descent_algebraic`: constant-subfield integral closure in characteristic zero,
  no-new-constants persistence under algebraic extensions, logarithmic derivative of a finite
  product, derivation-embedding equivariance, and single-step algebraic Liouville descent.
-/

public section

open scoped Polynomial LaurentPolynomial IntermediateField TensorProduct
noncomputable section

namespace Derivation

/-! ### Logarithmic, exponential, and Risch elementary step predicates -/

section RischElementarySteps

/-- `t : E` is logarithmic over `(F, D_F)` with respect to `D_E` if there exists a nonzero
`u : F` such that `D_E t = algebraMap F E (u⁻¹ * D_F u)`. -/
@[expose] def IsLogarithmicElemOver (F : Type*) [Field F] {k E : Type*} [CommSemiring k] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] (D_F : Derivation k F F)
    (D_E : Derivation k E E) (t : E) : Prop :=
  ∃ u : F, u ≠ 0 ∧ D_E t = algebraMap F E (u⁻¹ * D_F u)

/-- Definitional formula for `IsLogarithmicElemOver`. -/
theorem isLogarithmicElemOver_def (F : Type*) [Field F] {k E : Type*} [CommSemiring k] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] (D_F : Derivation k F F)
    (D_E : Derivation k E E) (t : E) :
    IsLogarithmicElemOver F D_F D_E t =
      (∃ u : F, u ≠ 0 ∧ D_E t = algebraMap F E (u⁻¹ * D_F u)) := rfl

/-- Characterization of `IsLogarithmicElemOver`. -/
@[simp, grind =] theorem isLogarithmicElemOver_iff {F k E : Type*} [Field F] [CommSemiring k]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] {D_F : Derivation k F F}
    {D_E : Derivation k E E} {t : E} :
    IsLogarithmicElemOver F D_F D_E t ↔
      ∃ u : F, u ≠ 0 ∧ D_E t = algebraMap F E (u⁻¹ * D_F u) := Iff.rfl

/-- Every logarithmic element over `F` is a primitive element over `F`. -/
theorem IsLogarithmicElemOver.isPrimitiveElemOver {F k E : Type*} [Field F] [CommSemiring k]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] {D_F : Derivation k F F}
    {D_E : Derivation k E E} {t : E} (ht : IsLogarithmicElemOver F D_F D_E t) :
    IsPrimitiveElemOver F D_E t := by
  obtain ⟨u, _, hu⟩ := ht
  exact ⟨u⁻¹ * D_F u, hu.symm⟩

/-- `t : E` is exponential over `(F, D_F)` with respect to `D_E` if `t ≠ 0` and there exists
`u : F` such that `t⁻¹ * D_E t = algebraMap F E (D_F u)`. -/
@[expose] def IsExponentialOfDerivOver (F : Type*) [Field F] {k E : Type*} [CommSemiring k]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] (D_F : Derivation k F F)
    (D_E : Derivation k E E) (t : E) : Prop :=
  t ≠ 0 ∧ ∃ u : F, t⁻¹ * D_E t = algebraMap F E (D_F u)

/-- Definitional formula for `IsExponentialOfDerivOver`. -/
theorem isExponentialOfDerivOver_def (F : Type*) [Field F] {k E : Type*} [CommSemiring k]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] (D_F : Derivation k F F)
    (D_E : Derivation k E E) (t : E) :
    IsExponentialOfDerivOver F D_F D_E t =
      (t ≠ 0 ∧ ∃ u : F, t⁻¹ * D_E t = algebraMap F E (D_F u)) := rfl

/-- Characterization of `IsExponentialOfDerivOver`. -/
@[simp, grind =] theorem isExponentialOfDerivOver_iff {F k E : Type*} [Field F] [CommSemiring k]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] {D_F : Derivation k F F}
    {D_E : Derivation k E E} {t : E} :
    IsExponentialOfDerivOver F D_F D_E t ↔
      t ≠ 0 ∧ ∃ u : F, t⁻¹ * D_E t = algebraMap F E (D_F u) := Iff.rfl

/-- Every `IsExponentialOfDerivOver` element over `F` is an `IsExponentialElemOver` element. -/
theorem IsExponentialOfDerivOver.isExponentialElemOver {F k E : Type*} [Field F] [CommSemiring k]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] {D_F : Derivation k F F}
    {D_E : Derivation k E E} {t : E} (ht : IsExponentialOfDerivOver F D_F D_E t) :
    IsExponentialElemOver F D_E t := by
  obtain ⟨ht0, u, hu⟩ := ht
  exact ⟨ht0, D_F u, hu.symm⟩

/-- `t : E` is a Risch elementary step over `(F, D_F)` with respect to `D_E` if `t` is algebraic,
logarithmic, or exponential of a derivative over `F`. -/
@[expose] def IsRischElementaryStepOver (F : Type*) [Field F] {k E : Type*} [CommSemiring k]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] (D_F : Derivation k F F)
    (D_E : Derivation k E E) (t : E) : Prop :=
  IsAlgebraic F t ∨ IsLogarithmicElemOver F D_F D_E t ∨ IsExponentialOfDerivOver F D_F D_E t

/-- Definitional formula for `IsRischElementaryStepOver`. -/
theorem isRischElementaryStepOver_def (F : Type*) [Field F] {k E : Type*} [CommSemiring k]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] (D_F : Derivation k F F)
    (D_E : Derivation k E E) (t : E) :
    IsRischElementaryStepOver F D_F D_E t =
      (IsAlgebraic F t ∨ IsLogarithmicElemOver F D_F D_E t ∨
        IsExponentialOfDerivOver F D_F D_E t) := rfl

/-- Unfolding characterization of `IsRischElementaryStepOver`. -/
@[simp, grind =] theorem isRischElementaryStepOver_iff {F k E : Type*} [Field F] [CommSemiring k]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] {D_F : Derivation k F F}
    {D_E : Derivation k E E} {t : E} :
    IsRischElementaryStepOver F D_F D_E t ↔
      IsAlgebraic F t ∨ IsLogarithmicElemOver F D_F D_E t ∨
        IsExponentialOfDerivOver F D_F D_E t := Iff.rfl

/-- Every Risch elementary step over `(F, D_F)` is an elementary Liouvillian step over `F`. -/
theorem IsRischElementaryStepOver.isElementaryStepOver {F k E : Type*} [Field F] [CommSemiring k]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] {D_F : Derivation k F F}
    {D_E : Derivation k E E} {t : E} (ht : IsRischElementaryStepOver F D_F D_E t) :
    IsElementaryStepOver F D_E t := by
  rcases ht with halg | hlog | hexp
  · exact Or.inl halg
  · exact Or.inr (Or.inl hlog.isPrimitiveElemOver)
  · exact Or.inr (Or.inr hexp.isExponentialElemOver)

/-- In characteristic zero, adjoining any Risch elementary element `t` over a differential
intermediate field `K` preserves `IsDifferentialIntermediateField`. -/
theorem isDifferential_adjoin_of_isRischElementaryStep {k F E : Type*} [CommSemiring k] [Field F]
    [Field E] [CharZero E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {K : IntermediateField F E} {D_E : Derivation k E E}
    (hK : K.IsDifferentialIntermediateField D_E) {t : E}
    (ht : IsRischElementaryStepOver K hK.restrictDerivation D_E t) :
    (IntermediateField.adjoin F ((K : Set E) ∪ {t})).IsDifferentialIntermediateField D_E := by
  let D_Eℤ : Derivation ℤ E E := D_E.restrictScalars ℤ
  have hKℤ : K.IsDifferentialIntermediateField D_Eℤ := fun _ hx ↦ hK hx
  have ht_elem : IsElementaryStepOver K D_Eℤ t := by
    rcases ht.isElementaryStepOver with halg | ⟨a, ha⟩ | ⟨ht0, a, ha⟩
    · exact Or.inl halg
    · exact Or.inr (Or.inl ⟨a, ha⟩)
    · exact Or.inr (Or.inr ⟨ht0, a, ha⟩)
  exact isDifferential_adjoin_of_isElementaryStep hKℤ ht_elem

end RischElementarySteps

/-! ### Elementary differential extensions and elementary integrability -/

section ElementaryExtensions

private lemma isRischElementaryStepOver_bot_iff {k F E : Type*} [CommSemiring k] [Field F]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (hbot : (⊥ : IntermediateField F E).IsDifferentialIntermediateField D_E) (t : E) :
    IsRischElementaryStepOver F D_F D_E t ↔
      IsRischElementaryStepOver (⊥ : IntermediateField F E) hbot.restrictDerivation D_E t := by
  let toBot : F → (⊥ : IntermediateField F E) :=
    fun u ↦ ⟨algebraMap F E u, IntermediateField.algebraMap_mem ⊥ u⟩
  have hbot_der : ∀ u : F,
      ((hbot.restrictDerivation (toBot u) : (⊥ : IntermediateField F E)) : E) =
        algebraMap F E (D_F u) := fun u ↦ by
    rw [IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
    exact h_ext u
  constructor
  · rintro (halg | ⟨u, hu0, hu⟩ | ⟨ht0, u, hu⟩)
    · exact Or.inl (IsAlgebraic.tower_top (⊥ : IntermediateField F E) halg)
    · refine Or.inr (Or.inl ⟨toBot u, fun h0 ↦ hu0
        ((algebraMap F E).injective ((congrArg Subtype.val h0).trans (map_zero _).symm)), ?_⟩)
      rw [hu]
      change algebraMap F E (u⁻¹ * D_F u) =
        ((toBot u : (⊥ : IntermediateField F E)) : E)⁻¹ *
          ((hbot.restrictDerivation (toBot u) : (⊥ : IntermediateField F E)) : E)
      rw [hbot_der, map_mul, map_inv₀]
    · refine Or.inr (Or.inr ⟨ht0, toBot u, ?_⟩)
      rw [hu, ← hbot_der u]; rfl
  · rintro (halg | ⟨u, hu0, hu⟩ | ⟨ht0, u, hu⟩)
    · refine Or.inl (isAlgebraic_iff_isIntegral.mpr ?_)
      have : Algebra.IsIntegral F (⊥ : IntermediateField F E) := ⟨fun x ↦ by
        obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp x.2
        exact ⟨Polynomial.X - Polynomial.C y, Polynomial.monic_X_sub_C y, by
          ext; simp [hy]⟩⟩
      exact isIntegral_trans (R := F) (A := (⊥ : IntermediateField F E)) t
        (isAlgebraic_iff_isIntegral.mp halg)
    · obtain ⟨u₀, hu₀⟩ := IntermediateField.mem_bot.mp u.2
      have hu_eq : u = toBot u₀ := Subtype.ext hu₀.symm
      refine Or.inr (Or.inl ⟨u₀, fun h0 ↦ hu0 (by rw [hu_eq, h0]; exact Subtype.ext (map_zero _)),
        ?_⟩)
      rw [hu, hu_eq]; change ((toBot u₀ : (⊥ : IntermediateField F E)) : E)⁻¹ *
        ((hbot.restrictDerivation (toBot u₀) : (⊥ : IntermediateField F E)) : E) =
        algebraMap F E (u₀⁻¹ * D_F u₀)
      rw [hbot_der, map_mul, map_inv₀]
    · obtain ⟨u₀, hu₀⟩ := IntermediateField.mem_bot.mp u.2
      have hu_eq : u = toBot u₀ := Subtype.ext hu₀.symm
      refine Or.inr (Or.inr ⟨ht0, u₀, ?_⟩)
      rw [hu, hu_eq]; exact hbot_der u₀

/-- A differential field extension `(E, D_E)` of `(F, D_F)` is an elementary differential extension
if `D_E` extends `D_F` and `E/F` admits a finite chain of differential intermediate fields from `⊥`
to `⊤` in which each step is generated by a single Risch elementary element (algebraic,
logarithmic, or exponential of a derivative). Unlike `IsLiouvillianExtension`, new constants are
permitted. -/
@[expose] def IsElementaryExtension {k F E : Type*} [CommSemiring k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (D_F : Derivation k F F) (D_E : Derivation k E E) : Prop :=
  (∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f)) ∧
  ∃ (m : ℕ) (K : Fin (m + 1) → IntermediateField F E)
    (hK : ∀ r : Fin (m + 1), (K r).IsDifferentialIntermediateField D_E),
    K 0 = ⊥ ∧ K (Fin.last m) = ⊤ ∧
    ∀ i : Fin m, K i.castSucc ≤ K i.succ ∧
      ∃ t ∈ K i.succ,
        IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t}) = K i.succ ∧
        IsRischElementaryStepOver (K i.castSucc) (hK i.castSucc).restrictDerivation D_E t

/-- Definitional formula for `IsElementaryExtension`. -/
theorem isElementaryExtension_def {k F E : Type*} [CommSemiring k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (D_F : Derivation k F F) (D_E : Derivation k E E) :
    IsElementaryExtension D_F D_E =
      ((∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f)) ∧
      ∃ (m : ℕ) (K : Fin (m + 1) → IntermediateField F E)
        (hK : ∀ r : Fin (m + 1), (K r).IsDifferentialIntermediateField D_E),
        K 0 = ⊥ ∧ K (Fin.last m) = ⊤ ∧
        ∀ i : Fin m, K i.castSucc ≤ K i.succ ∧
          ∃ t ∈ K i.succ,
            IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t}) = K i.succ ∧
            IsRischElementaryStepOver (K i.castSucc) (hK i.castSucc).restrictDerivation D_E t) :=
  rfl

/-- Unfolding characterization of `IsElementaryExtension`. -/
@[grind =] theorem isElementaryExtension_iff {k F E : Type*} [CommSemiring k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {D_F : Derivation k F F} {D_E : Derivation k E E} :
    IsElementaryExtension D_F D_E ↔
      (∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f)) ∧
      ∃ (m : ℕ) (K : Fin (m + 1) → IntermediateField F E)
        (hK : ∀ r : Fin (m + 1), (K r).IsDifferentialIntermediateField D_E),
        K 0 = ⊥ ∧ K (Fin.last m) = ⊤ ∧
        ∀ i : Fin m, K i.castSucc ≤ K i.succ ∧
          ∃ t ∈ K i.succ,
            IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t}) = K i.succ ∧
            IsRischElementaryStepOver (K i.castSucc) (hK i.castSucc).restrictDerivation D_E t :=
  Iff.rfl

/-- Every differential field `(F, D_F)` is an elementary extension of itself (`m = 0`). -/
theorem IsElementaryExtension.refl {k F : Type*} [CommSemiring k] [Field F] [Algebra k F]
    (D_F : Derivation k F F) : IsElementaryExtension D_F D_F :=
  ⟨fun _ ↦ rfl, 0, fun _ ↦ ⊥,
    fun _ ↦ IntermediateField.isDifferentialIntermediateField_bot fun _ ↦ rfl,
    rfl, Subsingleton.elim _ _, fun i ↦ Fin.elim0 i⟩

/-- Single-step constructor for `IsElementaryExtension` when `E = F(t)` for a single Risch
elementary generator `t : E` over `(F, D_F)`. -/
theorem IsElementaryExtension.of_single_step {k F E : Type*} [CommSemiring k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    {t : E} (hgen : F⟮t⟯ = ⊤) (ht : IsRischElementaryStepOver F D_F D_E t) :
    IsElementaryExtension D_F D_E := by
  have hbot := IntermediateField.isDifferentialIntermediateField_bot h_ext
  have htop := IntermediateField.isDifferentialIntermediateField_top (F := F) D_E
  have ht_bot := (isRischElementaryStepOver_bot_iff h_ext hbot t).mp ht
  have hadj : IntermediateField.adjoin F (((⊥ : IntermediateField F E) : Set E) ∪ {t}) = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin F _ (Or.inr rfl)
  refine ⟨h_ext, 1, Fin.cases ⊥ (fun _ ↦ ⊤), fun r ↦ Fin.cases hbot (fun _ ↦ htop) r,
    rfl, rfl, fun i ↦ ?_⟩
  rcases Fin.eq_zero i with rfl
  exact ⟨bot_le, t, IntermediateField.mem_top, hadj, ht_bot⟩

/-- Every elementary differential extension with no new constants is a Liouvillian extension. -/
theorem IsElementaryExtension.isLiouvillianExtension {k F E : Type*} [CommSemiring k] [Field F]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {D_F : Derivation k F F} {D_E : Derivation k E E}
    (hext : IsElementaryExtension D_F D_E) (h_nnc : HasNoNewConstants D_F D_E) :
    IsLiouvillianExtension D_F D_E := by
  obtain ⟨h_ext, m, K, hK, hK0, hKm, hstep⟩ := hext
  refine ⟨h_ext, h_nnc, m, K, hK0, hKm, hK, fun i ↦ ?_⟩
  obtain ⟨hle, t, ht_mem, hadj, hstep_t⟩ := hstep i
  exact ⟨hle, t, ht_mem, hadj, hstep_t.isElementaryStepOver⟩

end ElementaryExtensions

section ElementaryIntegrals
universe u

/-- `f : F` has an elementary integral with respect to `D_F : Derivation k F F` if there exists an
elementary differential field extension `(E, D_E)` of `(F, D_F)` (in the same universe as `F`) and
an element `g : E` such that `D_E g = algebraMap F E f`. -/
@[expose] def HasElementaryIntegral {k : Type*} {F : Type u} [CommSemiring k] [Field F]
    [Algebra k F] (D_F : Derivation k F F) (f : F) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Algebra F E) (_ : IsScalarTower k F E)
    (D_E : Derivation k E E), IsElementaryExtension D_F D_E ∧ ∃ g : E, D_E g = algebraMap F E f

/-- Definitional formula for `HasElementaryIntegral`. -/
theorem hasElementaryIntegral_def {k : Type*} {F : Type u} [CommSemiring k] [Field F] [Algebra k F]
    (D_F : Derivation k F F) (f : F) :
    HasElementaryIntegral D_F f =
      (∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Algebra F E) (_ : IsScalarTower k F E)
        (D_E : Derivation k E E),
        IsElementaryExtension D_F D_E ∧ ∃ g : E, D_E g = algebraMap F E f) := rfl

/-- Unfolding characterization of `HasElementaryIntegral`. -/
@[simp] theorem hasElementaryIntegral_iff_exists {k : Type*} {F : Type u} [CommSemiring k]
    [Field F] [Algebra k F] {D_F : Derivation k F F} {f : F} :
    HasElementaryIntegral D_F f ↔
      ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Algebra F E) (_ : IsScalarTower k F E)
        (D_E : Derivation k E E),
        IsElementaryExtension D_F D_E ∧ ∃ g : E, D_E g = algebraMap F E f := Iff.rfl

private lemma isRischElementaryStepOver_map {k F L E₁ : Type*} [CommSemiring k] [Field F]
    [Field L] [Field E₁] [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [Algebra k E₁] [Algebra F E₁] [IsScalarTower k F E₁]
    {D₁ : Derivation k E₁ E₁} {D_L : Derivation k L L}
    (ι : E₁ →ₐ[F] L) (hι : ∀ x : E₁, D_L (ι x) = ι (D₁ x))
    {A : IntermediateField F E₁} {C : IntermediateField F L}
    (hA : A.IsDifferentialIntermediateField D₁) (hC : C.IsDifferentialIntermediateField D_L)
    (hAC : ∀ a ∈ A, ι a ∈ C) {t : E₁}
    (ht : IsRischElementaryStepOver A hA.restrictDerivation D₁ t) :
    IsRischElementaryStepOver C hC.restrictDerivation D_L (ι t) := by
  let φ : A →ₐ[F] C :=
    { toFun := fun a ↦ ⟨ι a.1, hAC a.1 a.2⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ι a.1 b.1)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b ↦ Subtype.ext (map_add ι a.1 b.1)
      commutes' := fun f ↦ Subtype.ext (ι.commutes f) }
  rcases ht with ⟨p, hp0, hp⟩ | ⟨u, hu0, hu⟩ | ⟨ht0, u, hu⟩
  · refine Or.inl ⟨p.map φ.toRingHom, Polynomial.map_ne_zero hp0, ?_⟩
    have hcomp : (algebraMap C L).comp φ.toRingHom =
        (ι : E₁ →+* L).comp (algebraMap A E₁) := RingHom.ext fun _ ↦ rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp,
      show ι t = (ι : E₁ →+* L) t from rfl, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, hp, map_zero]
  · refine Or.inr (Or.inl ⟨φ u, fun h0 ↦ hu0 (Subtype.ext (ι.injective
      ((congrArg Subtype.val h0).trans (map_zero ι).symm))), ?_⟩)
    rw [hι, hu]
    change ι ((u : E₁)⁻¹ * D₁ (u : E₁)) = ((φ u : L)⁻¹ * D_L (φ u : L))
    simp [φ, map_mul, map_inv₀, hι]
  · refine Or.inr (Or.inr ⟨fun h0 ↦ ht0 (ι.injective (h0.trans (map_zero ι).symm)), φ u, ?_⟩)
    rw [hι]; change (ι t)⁻¹ * ι (D₁ t) = ((hC.restrictDerivation (φ u) : C) : L)
    rw [← map_inv₀, ← map_mul, hu,
      IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
    exact (hι u.1).symm

private lemma isRischElementaryStepOver_congr_base {k F E : Type*} [CommSemiring k] [Field F]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {D_E : Derivation k E E} {A B : IntermediateField F E} (hAB : A = B)
    (hA : A.IsDifferentialIntermediateField D_E) (hB : B.IsDifferentialIntermediateField D_E)
    {t : E} (ht : IsRischElementaryStepOver A hA.restrictDerivation D_E t) :
    IsRischElementaryStepOver B hB.restrictDerivation D_E t := by
  subst hAB; exact ht

private lemma isElementaryExtension_of_algEquiv {k F E E' : Type*} [CommSemiring k] [Field F]
    [Field E] [Field E'] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [Algebra k E'] [Algebra F E'] [IsScalarTower k F E']
    {D_F : Derivation k F F} {D_E : Derivation k E E}
    (hext : IsElementaryExtension D_F D_E) (e : E ≃ₐ[F] E')
    (he_k : ∀ (c : k) (x : E), e (c • x) = c • e x) :
    let e_k : E ≃ₐ[k] E' :=
      { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
        map_mul' := e.map_mul, map_add' := e.map_add,
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, he_k, map_one] }
    IsElementaryExtension D_F (conjAlgEquiv e_k D_E) := by
  intro e_k
  let D' : Derivation k E' E' := conjAlgEquiv e_k D_E
  have he_ext : ∀ x : E, D' (e x) = e (D_E x) := fun x ↦ by
    change e_k (D_E (e_k.symm (e_k x))) = e_k (D_E x); rw [e_k.symm_apply_apply]
  obtain ⟨h_ext, m, K, hK, hK0, hKm, hstep⟩ := hext
  let K' : Fin (m + 1) → IntermediateField F E' := fun r ↦ (K r).map e.toAlgHom
  have hK' : ∀ r : Fin (m + 1), (K' r).IsDifferentialIntermediateField D' := by
    rintro r _ ⟨x, hx, rfl⟩; change D' (e x) ∈ K' r; rw [he_ext]; exact ⟨D_E x, hK r hx, rfl⟩
  have hmap_top : (⊤ : IntermediateField F E).map e.toAlgHom = ⊤ := by
    rw [← AlgHom.fieldRange_eq_map]; exact AlgEquiv.fieldRange_eq_top e
  refine ⟨fun f ↦ ?_, m, K', hK', ?_, ?_, fun i ↦ ?_⟩
  · change D' (algebraMap F E' f) = algebraMap F E' (D_F f)
    rw [← e.commutes f, he_ext, h_ext, e.commutes]
  · change (K 0).map e.toAlgHom = ⊥; rw [hK0, IntermediateField.map_bot]
  · change (K (Fin.last m)).map e.toAlgHom = ⊤; rw [hKm, hmap_top]
  · obtain ⟨hle, t, ht_mem, hadj, hstep_t⟩ := hstep i
    refine ⟨IntermediateField.map_mono e.toAlgHom hle, e t, ⟨t, ht_mem, rfl⟩, ?_, ?_⟩
    · change IntermediateField.adjoin F (((K i.castSucc).map e.toAlgHom : Set E') ∪ {e t}) =
        (K i.succ).map e.toAlgHom
      have himg : ((K i.castSucc).map e.toAlgHom : Set E') ∪ {e t} =
          ⇑(e : E →ₐ[F] E') '' ((K i.castSucc : Set E) ∪ {t}) := by
        rw [IntermediateField.coe_map, Set.image_union, Set.image_singleton]; rfl
      rw [himg, ← IntermediateField.adjoin_map, hadj]
    · exact isRischElementaryStepOver_map e.toAlgHom he_ext (hK i.castSucc) (hK' i.castSucc)
        (fun a ha ↦ ⟨a, ha, rfl⟩) hstep_t

private lemma small_of_isElementaryExtension {k : Type*} {F : Type u} {E : Type*} [CommSemiring k]
    [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {D_F : Derivation k F F} {D_E : Derivation k E E} (hext : IsElementaryExtension D_F D_E) :
    Small.{u} E := by
  classical
  obtain ⟨_, m, K, hK, hK0, hKm, hstep⟩ := hext
  let t : Fin m → E := fun i ↦ (hstep i).2.choose
  have ht_eq : ∀ i : Fin m,
      IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t i}) = K i.succ :=
    fun i ↦ (hstep i).2.choose_spec.2.1
  let φ : MvPolynomial (Fin m) F × MvPolynomial (Fin m) F → E :=
    fun pq ↦ MvPolynomial.aeval t pq.1 / MvPolynomial.aeval t pq.2
  let L : IntermediateField F E :=
    { carrier := Set.range φ
      zero_mem' := ⟨(0, 1), by simp [φ]⟩
      one_mem' := ⟨(1, 1), by simp [φ]⟩
      add_mem' := by
        rintro _ _ ⟨⟨p₁, q₁⟩, rfl⟩ ⟨⟨p₂, q₂⟩, rfl⟩
        by_cases hq₁ : MvPolynomial.aeval t q₁ = 0
        · exact ⟨(p₂, q₂), by simp [φ, hq₁]⟩
        · by_cases hq₂ : MvPolynomial.aeval t q₂ = 0
          · exact ⟨(p₁, q₁), by simp [φ, hq₂]⟩
          · refine ⟨(p₁ * q₂ + p₂ * q₁, q₁ * q₂), ?_⟩
            simp only [φ, map_add, map_mul]; field_simp [hq₁, hq₂]
      mul_mem' := by
        rintro _ _ ⟨⟨p₁, q₁⟩, rfl⟩ ⟨⟨p₂, q₂⟩, rfl⟩
        exact ⟨(p₁ * p₂, q₁ * q₂), by simp [φ, div_mul_div_comm]⟩
      inv_mem' := by
        rintro _ ⟨⟨p, q⟩, rfl⟩; exact ⟨(q, p), by simp [φ, inv_div]⟩
      algebraMap_mem' := fun c ↦ ⟨(MvPolynomial.C c, 1), by simp [φ]⟩ }
  have hsub : ∀ r : ℕ, (hr : r ≤ m) → K ⟨r, Nat.lt_succ_of_le hr⟩ ≤ L := by
    intro r; induction r with
    | zero =>
      intro _ x hx
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp (by simpa [hK0] using hx)
      exact L.algebraMap_mem c
    | succ r ih =>
      intro hr; let i : Fin m := ⟨r, hr⟩
      have hsub_r : K i.castSucc ≤ L := ih (Nat.le_of_lt hr)
      change K i.succ ≤ L
      rw [← ht_eq i, IntermediateField.adjoin_le_iff]
      rintro y (hy | rfl)
      · exact hsub_r hy
      · exact ⟨(MvPolynomial.X i, 1), by simp [φ]⟩
  refine small_of_surjective fun x ↦ hsub m le_rfl ?_
  have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hlast, hKm]; exact IntermediateField.mem_top

/-- Universe-polymorphic constructor for `HasElementaryIntegral`: if `(E, D_E)` is an elementary
differential extension of `(F, D_F)` in any universe `v` containing an antiderivative `g` of `f`,
then `HasElementaryIntegral D_F f` holds. -/
theorem HasElementaryIntegral.of_isElementaryExtension {k : Type*} {F : Type u} {E : Type*}
    [CommSemiring k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] {D_F : Derivation k F F} {D_E : Derivation k E E}
    (hext : IsElementaryExtension D_F D_E) {f : F} {g : E} (hg : D_E g = algebraMap F E f) :
    HasElementaryIntegral D_F f := by
  have : Small.{u} E := small_of_isElementaryExtension hext
  let E' := Shrink.{u} E
  have : IsScalarTower k F E' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change equivShrink E (algebraMap k E c) =
      equivShrink E (algebraMap F E (algebraMap k F c))
    rw [← IsScalarTower.algebraMap_apply k F E]
  let e : E ≃ₐ[F] E' := (Shrink.algEquiv F E).symm
  let e_k : E ≃ₐ[k] E' :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_mul' := e.map_mul, map_add' := e.map_add,
      commutes' := fun _ ↦ rfl }
  refine ⟨E', inferInstance, inferInstance, inferInstance, inferInstance, conjAlgEquiv e_k D_E,
    isElementaryExtension_of_algEquiv hext e (fun c x ↦ equivShrink_smul c x), e g, ?_⟩
  change e_k (D_E (e_k.symm (e_k g))) = algebraMap F E' f
  rw [e_k.symm_apply_apply, hg]; exact e.commutes f

/-- `0` always has an elementary integral. -/
theorem HasElementaryIntegral.zero {k : Type*} {F : Type u} [CommSemiring k] [Field F]
    [Algebra k F] (D_F : Derivation k F F) : HasElementaryIntegral D_F 0 :=
  ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, D_F,
    IsElementaryExtension.refl D_F, 0, by simp⟩

/-- Every element in the range of `D_F` has an elementary integral. -/
theorem HasElementaryIntegral.of_mem_range {k : Type*} {F : Type u} [CommSemiring k] [Field F]
    [Algebra k F] {D_F : Derivation k F F} {f : F} (hf : f ∈ Set.range D_F) :
    HasElementaryIntegral D_F f := by
  obtain ⟨g, rfl⟩ := hf
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, D_F,
    IsElementaryExtension.refl D_F, g, rfl⟩

/-- Elementary integrability is closed under negation. -/
theorem HasElementaryIntegral.neg {k : Type*} {F : Type u} [CommSemiring k] [Field F]
    [Algebra k F] {D_F : Derivation k F F} {f : F} (hf : HasElementaryIntegral D_F f) :
    HasElementaryIntegral D_F (-f) := by
  obtain ⟨E, _, _, _, _, D_E, hext, g, hg⟩ := hf
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, D_E, hext, -g,
    by rw [map_neg, hg, map_neg]⟩

/-- Elementary integrability is closed under scaling by constants in `D_F.constantSubfield`. -/
theorem HasElementaryIntegral.const_smul {k : Type*} {F : Type u} [CommSemiring k] [Field F]
    [Algebra k F] {D_F : Derivation k F F} (c : D_F.constantSubfield) {f : F}
    (hf : HasElementaryIntegral D_F f) :
    HasElementaryIntegral D_F (c • f) := by
  obtain ⟨E, _, _, _, _, D_E, hext, g, hg⟩ := hf
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, D_E, hext,
    algebraMap F E (c : F) * g, ?_⟩
  rw [D_E.leibniz, hext.1, mem_constantSubfield_iff.mp c.2, map_zero, smul_zero, add_zero, hg,
    smul_eq_mul, ← map_mul, ← smul_eq_mul]; rfl

private def liftDerivationOfZero {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A]
    {D : A → A} (hadd : ∀ x y, D (x + y) = D x + D y)
    (h1 : D 1 = 0) (hleib : ∀ x y, D (x * y) = x * D y + y * D x)
    (hk : ∀ c : k, D (algebraMap k A c) = 0) : Derivation k A A where
  toFun := D
  map_add' := hadd
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, hleib, hk c, mul_zero, add_zero, ← Algebra.smul_def]
  map_one_eq_zero' := h1
  leibniz' x y := by
    change D (x * y) = x • D y + y • D x
    rw [hleib, smul_eq_mul, smul_eq_mul]

private lemma isDifferential_sup {k F E : Type*} [CommSemiring k] [Field F] [Field E]
    [Algebra k E] [Algebra F E] {D_E : Derivation k E E} {A B : IntermediateField F E}
    (hA : A.IsDifferentialIntermediateField D_E) (hB : B.IsDifferentialIntermediateField D_E) :
    (A ⊔ B).IsDifferentialIntermediateField D_E := by
  let S : IntermediateField F E :=
    { carrier := {x ∈ A ⊔ B | D_E x ∈ A ⊔ B}
      zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
      one_mem' := ⟨one_mem _, by rw [D_E.map_one_eq_zero]; exact zero_mem _⟩
      add_mem' := fun hx hy ↦ ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
      mul_mem' := fun hx hy ↦ ⟨mul_mem hx.1 hy.1, by
        rw [D_E.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
      inv_mem' := fun {x} hx ↦ by
        refine ⟨inv_mem hx.1, ?_⟩
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero, map_zero]; exact zero_mem _
        · have h1 := congrArg D_E (mul_inv_cancel₀ hx0)
          rw [D_E.leibniz, D_E.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h1
          have hinv : D_E x⁻¹ = -(x⁻¹ * (x⁻¹ * D_E x)) := by
            have hx_eq : x * D_E x⁻¹ = -(x⁻¹ * D_E x) := eq_neg_of_add_eq_zero_left h1
            calc D_E x⁻¹ = x⁻¹ * (x * D_E x⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
              _ = -(x⁻¹ * (x⁻¹ * D_E x)) := by rw [hx_eq, mul_neg]
          rw [hinv]; exact neg_mem (mul_mem (inv_mem hx.1) (mul_mem (inv_mem hx.1) hx.2))
      algebraMap_mem' := fun f ↦
        ⟨IntermediateField.algebraMap_mem (A ⊔ B) f,
          (le_sup_left : A ≤ A ⊔ B) (hA (IntermediateField.algebraMap_mem A f))⟩ }
  have hle : A ⊔ B ≤ S := sup_le
    (fun _ hx ↦ ⟨(le_sup_left : A ≤ A ⊔ B) hx, (le_sup_left : A ≤ A ⊔ B) (hA hx)⟩)
    (fun _ hx ↦ ⟨(le_sup_right : B ≤ A ⊔ B) hx, (le_sup_right : B ≤ A ⊔ B) (hB hx)⟩)
  exact fun _ hx ↦ (hle hx).2

private lemma isElementaryExtension_adjoin_chain {k F L E₁ E₂ : Type*} [CommSemiring k]
    [Field F] [Field L] [Field E₁] [Field E₂] [Algebra k F] [Algebra k L] [Algebra F L]
    [IsScalarTower k F L] [Algebra k E₁] [Algebra F E₁] [IsScalarTower k F E₁]
    [Algebra k E₂] [Algebra F E₂] [IsScalarTower k F E₂]
    {D_F : Derivation k F F} {D_L : Derivation k L L}
    {D₁ : Derivation k E₁ E₁} {D₂ : Derivation k E₂ E₂}
    (h_ext : ∀ f : F, D_L (algebraMap F L f) = algebraMap F L (D_F f))
    (hext₁ : IsElementaryExtension D_F D₁) (hext₂ : IsElementaryExtension D_F D₂)
    (ι₁ : E₁ →ₐ[F] L) (hι₁ : ∀ x : E₁, D_L (ι₁ x) = ι₁ (D₁ x))
    (ι₂ : E₂ →ₐ[F] L) (hι₂ : ∀ y : E₂, D_L (ι₂ y) = ι₂ (D₂ y))
    (hgen : ι₁.fieldRange ⊔ ι₂.fieldRange = ⊤) :
    IsElementaryExtension D_F D_L := by
  obtain ⟨_, m₁, K₁, hK₁, hK₁0, hK₁m, hstep₁⟩ := hext₁
  obtain ⟨_, m₂, K₂, hK₂, hK₂0, hK₂m, hstep₂⟩ := hext₂
  let M₁ : Fin (m₁ + 1) → IntermediateField F L := fun r ↦ (K₁ r).map ι₁
  let M₂ : Fin (m₂ + 1) → IntermediateField F L := fun r ↦ ι₁.fieldRange ⊔ (K₂ r).map ι₂
  have hM₁_diff : ∀ r : Fin (m₁ + 1), (M₁ r).IsDifferentialIntermediateField D_L := by
    rintro r _ ⟨x, hx, rfl⟩; change D_L (ι₁ x) ∈ M₁ r
    rw [hι₁]; exact ⟨D₁ x, hK₁ r hx, rfl⟩
  have hK₂_map_diff : ∀ r : Fin (m₂ + 1), ((K₂ r).map ι₂).IsDifferentialIntermediateField D_L := by
    rintro r _ ⟨y, hy, rfl⟩; change D_L (ι₂ y) ∈ (K₂ r).map ι₂
    rw [hι₂]; exact ⟨D₂ y, hK₂ r hy, rfl⟩
  have hι₁_diff : ι₁.fieldRange.IsDifferentialIntermediateField D_L := by
    rintro _ ⟨x, rfl⟩; exact ⟨D₁ x, (hι₁ x).symm⟩
  have hM₂_diff : ∀ r : Fin (m₂ + 1), (M₂ r).IsDifferentialIntermediateField D_L :=
    fun r ↦ isDifferential_sup hι₁_diff (hK₂_map_diff r)
  let M : Fin (m₁ + m₂ + 1) → IntermediateField F L := fun r ↦
    if hr : r.val ≤ m₁ then M₁ ⟨r.val, Nat.lt_succ_of_le hr⟩ else M₂ ⟨r.val - m₁, by omega⟩
  have hM_diff : ∀ r : Fin (m₁ + m₂ + 1), (M r).IsDifferentialIntermediateField D_L := fun r ↦ by
    dsimp only [M]; split_ifs <;> [exact hM₁_diff _; exact hM₂_diff _]
  have hM₁_last : M₁ (Fin.last m₁) = ι₁.fieldRange := by
    change (K₁ (Fin.last m₁)).map ι₁ = ι₁.fieldRange; rw [hK₁m, AlgHom.fieldRange_eq_map]
  have hM₂_zero : M₂ 0 = ι₁.fieldRange := by
    change ι₁.fieldRange ⊔ (K₂ 0).map ι₂ = ι₁.fieldRange
    rw [hK₂0, IntermediateField.map_bot, sup_bot_eq]
  have hM₂_last : M₂ (Fin.last m₂) = ⊤ := by
    change ι₁.fieldRange ⊔ (K₂ (Fin.last m₂)).map ι₂ = ⊤
    rw [hK₂m, ← AlgHom.fieldRange_eq_map, hgen]
  refine ⟨h_ext, m₁ + m₂, M, hM_diff, ?_, ?_, fun i ↦ ?_⟩
  · simp only [M, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    change (K₁ 0).map ι₁ = ⊥; rw [hK₁0, IntermediateField.map_bot]
  · by_cases hm₂ : m₂ = 0
    · subst hm₂
      have hM_last : M (Fin.last (m₁ + 0)) = M₁ (Fin.last m₁) := by
        simp only [M, Fin.val_last, Nat.add_zero, le_refl, ↓reduceDIte]; rfl
      rw [hM_last, hM₁_last, ← hM₂_zero, show (0 : Fin 1) = Fin.last 0 from rfl, hM₂_last]
    · have hnot : ¬ m₁ + m₂ ≤ m₁ := by omega
      have hM_last : M (Fin.last (m₁ + m₂)) = M₂ (Fin.last m₂) := by
        simp only [M, Fin.val_last, hnot, ↓reduceDIte]; congr 1; ext; simp
      rw [hM_last, hM₂_last]
  · by_cases hi : i.val < m₁
    · let j : Fin m₁ := ⟨i.val, hi⟩
      have hcs : i.castSucc.val ≤ m₁ := by simp [Fin.val_castSucc]; omega
      have hs : i.succ.val ≤ m₁ := by simp [Fin.val_succ]; omega
      have h1 : M₁ j.castSucc = M i.castSucc := by simp only [M, hcs, ↓reduceDIte]; rfl
      have h2 : M i.succ = M₁ j.succ := by simp only [M, hs, ↓reduceDIte]; rfl
      obtain ⟨hle, t, ht_mem, hadj, hstep_t⟩ := hstep₁ j
      refine ⟨by rw [← h1, h2]; exact IntermediateField.map_mono ι₁ hle, ι₁ t,
        by rw [h2]; exact ⟨t, ht_mem, rfl⟩, ?_, ?_⟩
      · rw [← h1, h2]
        have himg : ((K₁ j.castSucc).map ι₁ : Set L) ∪ {ι₁ t} =
            ⇑ι₁ '' ((K₁ j.castSucc : Set E₁) ∪ {t}) := by
          rw [IntermediateField.coe_map, Set.image_union, Set.image_singleton]
        change IntermediateField.adjoin F (((K₁ j.castSucc).map ι₁ : Set L) ∪ {ι₁ t}) =
          (K₁ j.succ).map ι₁
        rw [himg, ← IntermediateField.adjoin_map, hadj]
      · exact isRischElementaryStepOver_congr_base h1 (hM₁_diff j.castSucc) (hM_diff i.castSucc)
          (isRischElementaryStepOver_map ι₁ hι₁ (hK₁ j.castSucc) (hM₁_diff j.castSucc)
            (fun a ha ↦ ⟨a, ha, rfl⟩) hstep_t)
    · let j : Fin m₂ := ⟨i.val - m₁, by omega⟩
      have h1 : M₂ j.castSucc = M i.castSucc := by
        by_cases h_eq : i.val = m₁
        · have hcs : i.castSucc.val ≤ m₁ := by simp [Fin.val_castSucc, h_eq]
          simp only [M, hcs, ↓reduceDIte]
          have hidx₁ : (⟨i.castSucc.val, Nat.lt_succ_of_le hcs⟩ : Fin (m₁ + 1)) =
              Fin.last m₁ := by ext; simp [h_eq]
          have hj0 : j.castSucc = 0 := by ext; simp [j, h_eq]
          rw [hidx₁, hj0, hM₁_last, hM₂_zero]
        · have hnot : ¬ i.castSucc.val ≤ m₁ := by simp [Fin.val_castSucc]; omega
          simp only [M, hnot, ↓reduceDIte]; congr 1
      have h2 : M i.succ = M₂ j.succ := by
        have hnot : ¬ i.succ.val ≤ m₁ := by simp [Fin.val_succ]; omega
        simp only [M, hnot, ↓reduceDIte]; congr 1; ext; simp [j]; omega
      obtain ⟨hle, t, ht_mem, hadj, hstep_t⟩ := hstep₂ j
      have hle_M₂ : M₂ j.castSucc ≤ M₂ j.succ :=
        sup_le_sup_left (IntermediateField.map_mono ι₂ hle) _
      have hadj_map : IntermediateField.adjoin F
          (((K₂ j.castSucc).map ι₂ : Set L) ∪ {ι₂ t}) = (K₂ j.succ).map ι₂ := by
        have himg : ((K₂ j.castSucc).map ι₂ : Set L) ∪ {ι₂ t} =
            ⇑ι₂ '' ((K₂ j.castSucc : Set E₂) ∪ {t}) := by
          rw [IntermediateField.coe_map, Set.image_union, Set.image_singleton]
        rw [himg, ← IntermediateField.adjoin_map, hadj]
      have hsub_union : ((K₂ j.castSucc).map ι₂ : Set L) ∪ {ι₂ t} ⊆
          (M₂ j.castSucc : Set L) ∪ {ι₂ t} := by
        rintro x (hx | rfl)
        · exact Or.inl ((le_sup_right : (K₂ j.castSucc).map ι₂ ≤ M₂ j.castSucc) hx)
        · exact Or.inr rfl
      have hadj_M₂ : IntermediateField.adjoin F ((M₂ j.castSucc : Set L) ∪ {ι₂ t}) =
          M₂ j.succ := by
        refine le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.union_subset hle_M₂
          (Set.singleton_subset_iff.mpr ((le_sup_right : (K₂ j.succ).map ι₂ ≤ M₂ j.succ)
            ⟨t, ht_mem, rfl⟩)))) (sup_le ?_ ?_)
        · intro x hx
          exact IntermediateField.subset_adjoin F ((M₂ j.castSucc : Set L) ∪ {ι₂ t})
            (Or.inl ((le_sup_left : ι₁.fieldRange ≤ M₂ j.castSucc) hx))
        · rw [← hadj_map]; exact IntermediateField.adjoin.mono F _ _ hsub_union
      refine ⟨by rw [← h1, h2]; exact hle_M₂, ι₂ t,
        by rw [h2]; exact (le_sup_right : (K₂ j.succ).map ι₂ ≤ M₂ j.succ) ⟨t, ht_mem, rfl⟩,
        by rw [← h1, h2]; exact hadj_M₂,
        isRischElementaryStepOver_congr_base h1 (hM₂_diff j.castSucc) (hM_diff i.castSucc)
          (isRischElementaryStepOver_map ι₂ hι₂ (hK₂ j.castSucc) (hM₂_diff j.castSucc)
            (fun a ha ↦ (le_sup_right : (K₂ j.castSucc).map ι₂ ≤ M₂ j.castSucc) ⟨a, ha, rfl⟩)
            hstep_t)⟩

private lemma hasElementaryIntegral_charZero_add {k : Type*} {F : Type u} [CommSemiring k]
    [Field F] [CharZero F] [Algebra k F] {D_F : Derivation k F F} {f₁ f₂ : F}
    (hf₁ : HasElementaryIntegral D_F f₁) (hf₂ : HasElementaryIntegral D_F f₂) :
    HasElementaryIntegral D_F (f₁ + f₂) := by
  obtain ⟨E₁, _, _, _, _, D₁, hext₁, g₁, hg₁⟩ := hf₁
  obtain ⟨E₂, _, _, _, _, D₂, hext₂, g₂, hg₂⟩ := hf₂
  let T := E₁ ⊗[F] E₂
  let D_T : Derivation k T T := tensorDerivation hext₁.1 hext₂.1
  let D_T₀ := D_T.toConstantSubring
  let _ : Algebra ℚ T := RingHom.toAlgebra ((algebraMap F T).comp (algebraMap ℚ F))
  have : Nontrivial T := (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_left (R := F)
    (M := E₁) (N := E₂)).mpr inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_isMaximalDifferential D_T₀
  have : m.IsPrime := hm.isPrime
  let Q := T ⧸ m
  have : IsDomain Q := Ideal.Quotient.isDomain m
  let L := FractionRing Q
  let _ : Algebra F Q := Ideal.Quotient.algebra F
  let _ : Algebra k Q := Ideal.Quotient.algebra k
  let _ : Algebra ℚ Q := Ideal.Quotient.algebra ℚ
  have : IsScalarTower k F Q := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change Ideal.Quotient.mk m (algebraMap k T c) =
      Ideal.Quotient.mk m (algebraMap F T (algebraMap k F c))
    rw [← IsScalarTower.algebraMap_apply k F T]
  let D_Tℚ : Derivation ℚ T T :=
    liftDerivationOfZero D_T.map_add D_T.map_one_eq_zero
      (fun x y ↦ by rw [D_T.leibniz, smul_eq_mul, smul_eq_mul]) fun q ↦ by
      change D_T (algebraMap F E₁ (q : F) ⊗ₜ[F] 1) = 0
      have hDq : D_F (q : F) = 0 := by
        rw [Rat.cast_def]
        change D_F.toConstantSubring ((q.num : F) / (q.den : F)) = 0
        rw [D_F.toConstantSubring.leibniz_div, D_F.toConstantSubring.map_intCast,
          D_F.toConstantSubring.map_natCast, smul_zero, smul_zero, sub_self, smul_zero]
      rw [tensorDerivation_tmul, hext₁.1, hDq, map_zero,
        TensorProduct.zero_tmul, D₂.map_one_eq_zero, TensorProduct.tmul_zero, add_zero]
  have hmℚ : m.IsDifferential D_Tℚ := hm.isDifferential
  let D_Qℚ := D_Tℚ.quotient m hmℚ
  let D_Lℚ := D_Qℚ.localization (nonZeroDivisors Q) L
  let D_L : Derivation k L L :=
    liftDerivationOfZero D_Lℚ.map_add D_Lℚ.map_one_eq_zero
      (fun x y ↦ by rw [D_Lℚ.leibniz, smul_eq_mul, smul_eq_mul]) fun c ↦ by
      have h1 : algebraMap k L c = algebraMap Q L (Ideal.Quotient.mk m (algebraMap k T c)) := by
        rw [IsScalarTower.algebraMap_apply k F L, IsScalarTower.algebraMap_apply F Q L,
          ← IsScalarTower.algebraMap_apply k F Q]; rfl
      rw [h1, D_Qℚ.localization_algebraMap (nonZeroDivisors Q) L,
        D_Tℚ.quotient_mk m hmℚ]
      change algebraMap Q L (Ideal.Quotient.mk m (D_T (algebraMap k T c))) = 0
      rw [D_T.map_algebraMap, map_zero, map_zero]
  let mkL : T →ₐ[F] L := (IsScalarTower.toAlgHom F Q L).comp (Ideal.Quotient.mkₐ F m)
  let ι₁ : E₁ →ₐ[F] L := mkL.comp Algebra.TensorProduct.includeLeft
  let ι₂ : E₂ →ₐ[F] L := mkL.comp Algebra.TensorProduct.includeRight
  have hmkL : ∀ z : T, D_L (mkL z) = mkL (D_T z) := fun z ↦ by
    change D_Qℚ.localization (nonZeroDivisors Q) L (algebraMap Q L (Ideal.Quotient.mk m z)) =
      algebraMap Q L (Ideal.Quotient.mk m (D_Tℚ z))
    rw [D_Qℚ.localization_algebraMap (nonZeroDivisors Q) L, D_Tℚ.quotient_mk m hmℚ]
  have hι₁ : ∀ x : E₁, D_L (ι₁ x) = ι₁ (D₁ x) := fun x ↦ by
    change D_L (mkL (x ⊗ₜ[F] 1)) = mkL (D₁ x ⊗ₜ[F] 1)
    rw [hmkL, tensorDerivation_tmul, D₂.map_one_eq_zero, TensorProduct.tmul_zero, add_zero]
  have hι₂ : ∀ y : E₂, D_L (ι₂ y) = ι₂ (D₂ y) := fun y ↦ by
    change D_L (mkL (1 ⊗ₜ[F] y)) = mkL (1 ⊗ₜ[F] D₂ y)
    rw [hmkL, tensorDerivation_tmul, D₁.map_one_eq_zero, TensorProduct.zero_tmul, zero_add]
  have h_ext : ∀ f : F, D_L (algebraMap F L f) = algebraMap F L (D_F f) := fun f ↦ by
    rw [← ι₁.commutes f, hι₁, hext₁.1, ι₁.commutes]
  have hgen : ι₁.fieldRange ⊔ ι₂.fieldRange = ⊤ := by
    rw [eq_top_iff]; intro z _
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Q) z
    have hQ_mem : ∀ q : Q, algebraMap Q L q ∈ ι₁.fieldRange ⊔ ι₂.fieldRange := by
      intro q; obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
      induction t using TensorProduct.inductionOn with
      | tmul e₁ e₂ =>
        change mkL (e₁ ⊗ₜ[F] e₂) ∈ ι₁.fieldRange ⊔ ι₂.fieldRange
        have heq : mkL (e₁ ⊗ₜ[F] e₂) = ι₁ e₁ * ι₂ e₂ := by
          change mkL (e₁ ⊗ₜ[F] e₂) = mkL (e₁ ⊗ₜ[F] 1) * mkL (1 ⊗ₜ[F] e₂)
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [heq]; exact mul_mem ((le_sup_left : ι₁.fieldRange ≤ _) ⟨e₁, rfl⟩)
          ((le_sup_right : ι₂.fieldRange ≤ _) ⟨e₂, rfl⟩)
      | add t₁ t₂ ht₁ ht₂ =>
        change mkL (t₁ + t₂) ∈ ι₁.fieldRange ⊔ ι₂.fieldRange
        rw [map_add]; exact add_mem ht₁ ht₂
    have hz_eq : z = algebraMap Q L a / algebraMap Q L b.1 :=
      eq_div_of_mul_eq (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2) hab
    rw [hz_eq]; exact div_mem (hQ_mem a) (hQ_mem b.1)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, D_L,
    isElementaryExtension_adjoin_chain h_ext hext₁ hext₂ ι₁ hι₁ ι₂ hι₂ hgen,
    ι₁ g₁ + ι₂ g₂, ?_⟩
  rw [map_add, hι₁, hι₂, hg₁, hg₂, ι₁.commutes, ι₂.commutes, ← map_add]

private lemma hasElementaryIntegral_charP_any {k : Type*} {F : Type u} [CommSemiring k]
    [Field F] (hp : (ringChar F).Prime) [Algebra k F] (D_F : Derivation k F F) (f : F) :
    HasElementaryIntegral D_F f := by
  let p := ringChar F
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := ringChar.charP F
  let D_F₀ := D_F.toConstantSubring
  let D₁₀ := primRatFuncDerivation D_F₀ 0
  let D₁ : Derivation k (RatFunc F) (RatFunc F) :=
    liftDerivationOfZero D₁₀.map_add D₁₀.map_one_eq_zero
      (fun x y ↦ by rw [D₁₀.leibniz, smul_eq_mul, smul_eq_mul]) fun c ↦ by
      rw [IsScalarTower.algebraMap_apply k F (RatFunc F)]
      change D₁₀ (algebraMap F (RatFunc F) (algebraMap k F c)) = 0
      rw [primRatFuncDerivation_extends]
      change algebraMap F (RatFunc F) (D_F (algebraMap k F c)) = 0
      rw [D_F.map_algebraMap, map_zero]
  have hD₁_ext : ∀ x : F, D₁ (algebraMap F (RatFunc F) x) = algebraMap F (RatFunc F) (D_F x) :=
    fun x ↦ primRatFuncDerivation_extends D_F₀ 0 x
  have hD₁_X : D₁ (RatFunc.X : RatFunc F) = 0 :=
    (primRatFuncDerivation_X D_F₀ 0).trans (map_zero _)
  let g_poly : (RatFunc F)[X] := Polynomial.X ^ p - Polynomial.C (RatFunc.X : RatFunc F)
  have hg_irr : Irreducible g_poly := by
    refine irreducible_X_pow_sub_C_of_prime hp fun b hb ↦ ?_
    let P := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := F))
    have hb0 : b ≠ 0 := fun h0 ↦ RatFunc.X_ne_zero (by rw [← hb, h0, zero_pow hp.ne_zero])
    have hord := congrArg P.ord hb
    rw [TauCeti.Place.ord_pow, TauCeti.Place.ord_adicOfIrreducible_X_self] at hord
    have hle := Int.le_of_dvd one_pos ⟨P.ord b, hord.symm⟩
    have := hp.two_le; omega
  have : Fact (Irreducible g_poly) := ⟨hg_irr⟩
  let E₂ := AdjoinRoot g_poly
  let D₂poly₀ := primPolyDerivation D₁.toConstantSubring (algebraMap F (RatFunc F) f)
  have hI_diff : (Ideal.span {g_poly}).IsDifferential D₂poly₀ := by
    refine Ideal.isDifferential_span_singleton_of_apply_eq_zero ?_
    dsimp only [g_poly]
    rw [map_sub, D₂poly₀.leibniz_pow, primPolyDerivation_X, primPolyDerivation_C,
      show D₁.toConstantSubring (RatFunc.X : RatFunc F) = 0 from hD₁_X, map_zero, sub_zero,
      smul_eq_mul, nsmul_eq_mul,
      show ((p : ℕ) : (RatFunc F)[X]) = Polynomial.C ((p : ℕ) : RatFunc F) from
        (Polynomial.C_eq_natCast _).symm,
      show ((p : ℕ) : RatFunc F) = algebraMap F (RatFunc F) ((p : ℕ) : F) from
        (_root_.map_natCast (algebraMap F (RatFunc F)) p).symm,
      CharP.cast_eq_zero (R := F) p, map_zero, map_zero, zero_mul]
  let D₂₀ := D₂poly₀.quotient (Ideal.span {g_poly}) hI_diff
  let d₂ : E₂ → E₂ := fun z ↦ D₂₀ z
  have hd₂_mk : ∀ q : (RatFunc F)[X], d₂ (AdjoinRoot.mk g_poly q) =
      AdjoinRoot.mk g_poly (D₂poly₀ q) := fun q ↦
    D₂poly₀.quotient_mk (Ideal.span {g_poly}) hI_diff q
  have hd₂_leib : ∀ x y : E₂, d₂ (x * y) = x * d₂ y + y * d₂ x := fun x y ↦ by
    obtain ⟨px, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨py, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [← map_mul, hd₂_mk, hd₂_mk, hd₂_mk, D₂poly₀.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul]
  let D₂ : Derivation k E₂ E₂ :=
    liftDerivationOfZero (D := d₂) (fun x y ↦ D₂₀.map_add x y) D₂₀.map_one_eq_zero hd₂_leib
      fun c ↦ by
      have h1 : algebraMap k E₂ c =
          AdjoinRoot.mk g_poly (Polynomial.C (algebraMap k (RatFunc F) c)) := by
        rw [IsScalarTower.algebraMap_apply k (RatFunc F) E₂, AdjoinRoot.algebraMap_eq]; rfl
      rw [h1]; change d₂ (AdjoinRoot.mk g_poly _) = 0
      rw [hd₂_mk, primPolyDerivation_C]
      change AdjoinRoot.mk g_poly (Polynomial.C (D₁ (algebraMap k (RatFunc F) c))) = 0
      rw [IsScalarTower.algebraMap_apply k F (RatFunc F), hD₁_ext, D_F.map_algebraMap,
        map_zero, map_zero, map_zero]
  have hD₂_ext₁ : ∀ x : RatFunc F, D₂ (algebraMap (RatFunc F) E₂ x) =
      algebraMap (RatFunc F) E₂ (D₁ x) := fun x ↦ by
    change D₂poly₀.quotient (Ideal.span {g_poly}) hI_diff
      (Ideal.Quotient.mk _ (Polynomial.C x)) = Ideal.Quotient.mk _ (Polynomial.C (D₁ x))
    rw [D₂poly₀.quotient_mk (Ideal.span {g_poly}) hI_diff, primPolyDerivation_C]; rfl
  have hD₂_ext : ∀ x : F, D₂ (algebraMap F E₂ x) = algebraMap F E₂ (D_F x) := fun x ↦ by
    rw [IsScalarTower.algebraMap_apply F (RatFunc F) E₂, hD₂_ext₁, hD₁_ext]
    exact (IsScalarTower.algebraMap_apply F (RatFunc F) E₂ (D_F x)).symm
  have hD₂_root : D₂ (AdjoinRoot.root g_poly) = algebraMap F E₂ f := by
    have h1 : D₂poly₀.quotient (Ideal.span {g_poly}) hI_diff
        (Ideal.Quotient.mk (Ideal.span {g_poly}) Polynomial.X) =
        Ideal.Quotient.mk (Ideal.span {g_poly}) (Polynomial.C (algebraMap F (RatFunc F) f)) := by
      rw [D₂poly₀.quotient_mk (Ideal.span {g_poly}) hI_diff, primPolyDerivation_X]
    have h2 : (AdjoinRoot.mk g_poly (Polynomial.C (algebraMap F (RatFunc F) f)) : E₂) =
        algebraMap F E₂ f := by
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F (RatFunc F) E₂]
    exact h1.trans h2
  let K₁ : IntermediateField F E₂ := (IsScalarTower.toAlgHom F (RatFunc F) E₂).fieldRange
  have hbot_diff := IntermediateField.isDifferentialIntermediateField_bot hD₂_ext
  have hK₁_diff : K₁.IsDifferentialIntermediateField D₂ := by
    rintro _ ⟨x, rfl⟩; exact ⟨D₁ x, (hD₂_ext₁ x).symm⟩
  have htop_diff := IntermediateField.isDifferentialIntermediateField_top (F := F) D₂
  let K : Fin 3 → IntermediateField F E₂ := ![⊥, K₁, ⊤]
  have hK : ∀ r : Fin 3, (K r).IsDifferentialIntermediateField D₂ := fun r ↦ by
    fin_cases r <;> [exact hbot_diff; exact hK₁_diff; exact htop_diff]
  have hadj₁ : IntermediateField.adjoin F
      ((K 0 : Set E₂) ∪ {algebraMap (RatFunc F) E₂ RatFunc.X}) = K₁ := by
    have hrat : (IntermediateField.adjoin F ({RatFunc.X} : Set (RatFunc F))).map
        (IsScalarTower.toAlgHom F (RatFunc F) E₂) = K₁ := by
      rw [RatFunc.adjoin_X]; exact (AlgHom.fieldRange_eq_map _).symm
    rw [← hrat, IntermediateField.adjoin_map, Set.image_singleton]
    change IntermediateField.adjoin F (((⊥ : IntermediateField F E₂) : Set E₂) ∪
      {algebraMap (RatFunc F) E₂ RatFunc.X}) = _
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr fun _ h ↦ ?_)
      (IntermediateField.adjoin_le_iff.mpr fun _ h ↦ ?_)
    · rcases h with hx | rfl
      · obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hx
        exact IntermediateField.algebraMap_mem _ y
      · exact IntermediateField.subset_adjoin F _ rfl
    · obtain rfl := h; exact IntermediateField.subset_adjoin F _ (Or.inr rfl)
  have hadj₂ : IntermediateField.adjoin F ((K₁ : Set E₂) ∪ {AdjoinRoot.root g_poly}) = ⊤ := by
    rw [eq_top_iff]; intro z _
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    have haev : ∀ q : (RatFunc F)[X], Polynomial.aeval (AdjoinRoot.root g_poly) q ∈
        IntermediateField.adjoin F ((K₁ : Set E₂) ∪ {AdjoinRoot.root g_poly}) := by
      intro q; induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact add_mem hp₁ hp₂
      | monomial n a =>
        rw [Polynomial.aeval_monomial]
        exact mul_mem (IntermediateField.subset_adjoin F _ (Or.inl ⟨a, rfl⟩))
          (pow_mem (IntermediateField.subset_adjoin F _ (Or.inr rfl)) n)
    exact haev q
  have hext₂ : IsElementaryExtension D_F D₂ := by
    refine ⟨hD₂_ext, 2, K, hK, rfl, rfl, fun i ↦ ?_⟩
    fin_cases i
    · refine ⟨bot_le, algebraMap (RatFunc F) E₂ RatFunc.X, ⟨RatFunc.X, rfl⟩, hadj₁, ?_⟩
      refine Or.inr (Or.inl ⟨1, one_ne_zero, ?_⟩)
      rw [hD₂_ext₁, hD₁_X, map_zero, map_one_eq_zero, mul_zero, map_zero]
    · refine ⟨le_top, AdjoinRoot.root g_poly, IntermediateField.mem_top, hadj₂, ?_⟩
      change IsRischElementaryStepOver K₁ hK₁_diff.restrictDerivation D₂ (AdjoinRoot.root g_poly)
      let e₁ : RatFunc F ≃ₐ[F] K₁ := (IsScalarTower.toAlgHom F (RatFunc F) E₂).equivFieldRange
      refine Or.inl ⟨g_poly.map e₁.toRingHom, Polynomial.map_ne_zero hg_irr.ne_zero, ?_⟩
      have hcomp : (algebraMap K₁ E₂).comp e₁.toRingHom = algebraMap (RatFunc F) E₂ := by
        ext x; rfl
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      change Polynomial.aeval (AdjoinRoot.root g_poly) g_poly = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  exact ⟨E₂, inferInstance, inferInstance, inferInstance, inferInstance, D₂, hext₂,
    AdjoinRoot.root g_poly, hD₂_root⟩

/-- Elementary integrability is closed under addition. -/
theorem HasElementaryIntegral.add {k : Type*} {F : Type u} [CommSemiring k] [Field F]
    [Algebra k F] {D_F : Derivation k F F} {f₁ f₂ : F}
    (hf₁ : HasElementaryIntegral D_F f₁) (hf₂ : HasElementaryIntegral D_F f₂) :
    HasElementaryIntegral D_F (f₁ + f₂) := by
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hz
  · exact hasElementaryIntegral_charP_any hp D_F (f₁ + f₂)
  · have : CharZero F := charZero_of_inj_zero fun n hn ↦ by
      have := (ringChar.spec F n).mp hn
      rwa [hz, zero_dvd_iff] at this
    exact hasElementaryIntegral_charZero_add hf₁ hf₂

/-- Elementary integrability is closed under subtraction. -/
theorem HasElementaryIntegral.sub {k : Type*} {F : Type u} [CommSemiring k] [Field F]
    [Algebra k F] {D_F : Derivation k F F} {f₁ f₂ : F}
    (hf₁ : HasElementaryIntegral D_F f₁) (hf₂ : HasElementaryIntegral D_F f₂) :
    HasElementaryIntegral D_F (f₁ - f₂) := by
  rw [sub_eq_add_neg]; exact hf₁.add hf₂.neg

end ElementaryIntegrals

/-! ### Single-step Liouville descent -/

section SingleStepDescent

/-- Over a characteristic-zero differential field `(E, D_E)`, its constant subfield
`D_E.constantSubfield` is integrally closed in `E`. -/
theorem isIntegrallyClosedIn_constantSubfield {k E : Type*} [CommSemiring k] [Field E]
    [CharZero E] [Algebra k E] (D_E : Derivation k E E) :
    IsIntegrallyClosedIn D_E.constantSubfield E := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨Subfield.subtype_injective _, fun {x} hx ↦ ?_⟩
  let P := minpoly D_E.constantSubfield x
  have hP_irr : Irreducible P := minpoly.irreducible hx
  have hP_sep : P.Separable := hP_irr.separable
  obtain ⟨u, v, huv⟩ := hP_sep
  have haev_ne : Polynomial.aeval x P.derivative ≠ 0 := fun h0 ↦ one_ne_zero (α := E) <| by
    have h1 := congrArg (Polynomial.aeval x) huv
    rw [map_add, map_mul, map_mul, minpoly.aeval, h0, mul_zero, mul_zero, add_zero,
      map_one] at h1
    exact h1.symm
  let D₀ : Derivation ℤ D_E.constantSubfield D_E.constantSubfield := 0
  let D₁ : Derivation ℤ E E := D_E.restrictScalars ℤ
  have h_ext : ∀ c : D_E.constantSubfield, D₁ (algebraMap _ E c) = algebraMap _ E (D₀ c) :=
    fun c ↦ (mem_constantSubfield_iff.mp c.2).trans (map_zero _).symm
  have h0 := congrArg D₁ (minpoly.aeval D_E.constantSubfield x)
  rw [map_zero, apply_aeval_eq_polyMapCoeffs D₀ D₁ h_ext x P,
    show D₀.polyMapCoeffs P = 0 by ext n; simp [D₀], map_zero, zero_add] at h0
  have hDx : D_E x = 0 := (mul_eq_zero.mp h0).resolve_left haev_ne
  exact ⟨⟨x, mem_constantSubfield_iff.mpr hDx⟩, rfl⟩

/-- In characteristic zero, an algebraic extension `(L, D_L)` of a differential field `(K, D_K)`
whose constant subfield `D_K.constantSubfield` is algebraically closed introduces no new
constants (`HasNoNewConstants D_K D_L`). -/
theorem hasNoNewConstants_of_isAlgebraic {k K L : Type*} [CommRing k] [Field K] [Field L]
    [CharZero K] [Algebra k K] [Algebra k L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {D_K : Derivation k K K} {D_L : Derivation k L L}
    (h_ext : ∀ f : K, D_L (algebraMap K L f) = algebraMap K L (D_K f))
    [IsAlgClosed D_K.constantSubfield] :
    HasNoNewConstants D_K D_L := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  intro c hc
  have hc_int : IsIntegral K c := (Algebra.IsAlgebraic.isAlgebraic (R := K) c).isIntegral
  have hc0 : D_L c = 0 := mem_constantSubfield_iff.mp hc
  let P := minpoly K c; let d := P.natDegree
  have hP_monic : P.Monic := minpoly.monic hc_int
  have hP_irr : Irreducible P := minpoly.irreducible hc_int
  have hDP_aeval : Polynomial.aeval c (D_K.polyMapCoeffs P) = 0 := by
    have h1 := congrArg D_L (minpoly.aeval K c)
    rw [map_zero, apply_aeval_eq_polyMapCoeffs D_K D_L h_ext c P, hc0, mul_zero, add_zero] at h1
    exact h1
  have hDP_zero : D_K.polyMapCoeffs P = 0 := by
    by_contra hne
    refine not_lt_of_ge (Polynomial.natDegree_le_of_dvd (minpoly.dvd K c hDP_aeval) hne) ?_
    change (D_K.polyMapCoeffs P).natDegree < P.natDegree
    have hP_pos : 0 < P.natDegree := minpoly.natDegree_pos hc_int
    refine Nat.lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (Nat.pred_lt hP_pos.ne')
    rw [coeff_polyMapCoeffs]
    have hle : P.natDegree ≤ m := by
      have : P.natDegree - 1 < m := hm
      omega
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [show P.coeff P.natDegree = 1 from hP_monic.leadingCoeff, D_K.map_one_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
  have hcoeff : ∀ j : ℕ, D_K (P.coeff j) = 0 := fun j ↦ by
    simpa using congrArg (fun q : K[X] ↦ q.coeff j) hDP_zero
  let Q : D_K.constantSubfield[X] := ∑ j ∈ Finset.range (d + 1),
    Polynomial.monomial j ⟨P.coeff j, mem_constantSubfield_iff.mpr (hcoeff j)⟩
  have hQ_map : Q.map D_K.constantSubfield.subtype = P :=
    (by simp [Q, Polynomial.map_sum] : Q.map D_K.constantSubfield.subtype = _).trans
      (P.as_sum_range' (d + 1) (Nat.lt_succ_self d)).symm
  have hQ_deg : Q.degree ≠ 0 := by
    rw [← Polynomial.degree_map_eq_of_injective D_K.constantSubfield.subtype_injective, hQ_map]
    exact (minpoly.degree_pos hc_int).ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q hQ_deg
  have hr_map : P.eval (r : K) = 0 := by
    rw [← hQ_map, Polynomial.eval_map, ← Subfield.coe_subtype, Polynomial.eval₂_at_apply,
      Subfield.coe_subtype, hr.eq_zero, ZeroMemClass.coe_zero]
  have hP_lin : P = Polynomial.X - Polynomial.C (r : K) := by
    have hlin := Polynomial.eq_X_add_C_of_degree_eq_one
      (Polynomial.degree_eq_one_of_irreducible_of_root hP_irr hr_map)
    rw [hP_monic.leadingCoeff, Polynomial.C_1, one_mul] at hlin
    have hev := hr_map; rw [hlin, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hev
    rw [hlin, eq_neg_of_add_eq_zero_right hev, map_neg, sub_eq_add_neg]
  have haev : Polynomial.aeval c P = 0 := minpoly.aeval K c
  rw [hP_lin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at haev
  exact ⟨(r : K), r.2, haev.symm⟩

/-- Logarithmic derivative of a finite product of nonzero field elements equals the sum of the
logarithmic derivatives `D (f i) / f i`. -/
theorem log_deriv_finset_prod {k F : Type*} [CommSemiring k] [Field F] [Algebra k F]
    (D : Derivation k F F) {ι : Type*} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, D.leibniz, smul_eq_mul, smul_eq_mul,
      ← ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    field_simp [hfa, hfs]; ring

/-- Any `K`-algebra homomorphism `σ : L →ₐ[K] M` out of a finite extension `L / K` in
characteristic zero commutes with derivations `D_L` and `D_M` that both extend `D_K`. -/
theorem algHom_comm_derivation {k K L M : Type*} [CommRing k] [Field K] [Field L] [Field M]
    [CharZero K] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Algebra k M] [Algebra K M] [IsScalarTower k K M] [FiniteDimensional K L]
    {D_K : Derivation k K K} {D_L : Derivation k L L} {D_M : Derivation k M M}
    (h_extL : ∀ f : K, D_L (algebraMap K L f) = algebraMap K L (D_K f))
    (h_extM : ∀ f : K, D_M (algebraMap K M f) = algebraMap K M (D_K f))
    (σ : L →ₐ[K] M) (x : L) :
    σ (D_L x) = D_M (σ x) := by
  let _ : Algebra L M := σ.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun f ↦ (σ.commutes f).symm
  have : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k M c = σ (algebraMap k L c)
    rw [IsScalarTower.algebraMap_apply k K M, IsScalarTower.algebraMap_apply k K L, σ.commutes]
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  let δ₁ : Derivation k L M := (Algebra.linearMap L M).compDer D_L
  let δ₂ : Derivation k L M := D_M.compAlgebraMap L
  have heq : δ₁ = δ₂ := Derivation.eq_of_formallyUnramified (S := K) fun f ↦ by
    change σ (D_L (algebraMap K L f)) = D_M (σ (algebraMap K L f))
    rw [h_extL, σ.commutes, σ.commutes, h_extM]
  exact DFunLike.congr_fun heq x

/-- Single-step algebraic Liouville descent: in characteristic zero, if `L / K` is a finite
extension with `D_L` extending `D_K` and `[IsAlgClosed D_K.constantSubfield]`, then an elementary
integrability identity `algebraMap K L f = D_L g + ∑ c_j * (D_L w_j / w_j)` in `L` descends via
trace and norm to an elementary integrability identity for `f` in `K`. -/
theorem descent_algebraic {k K L : Type*} [CommRing k] [Field K] [Field L]
    [CharZero K] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] {D_K : Derivation k K K} {D_L : Derivation k L L}
    (h_ext : ∀ f : K, D_L (algebraMap K L f) = algebraMap K L (D_K f))
    [IsAlgClosed D_K.constantSubfield]
    {f : K} {g : L} {s : ℕ} {c : Fin s → D_L.constantSubfield} {w : Fin s → L}
    (hw : ∀ j, w j ≠ 0)
    (hg : algebraMap K L f = D_L g + ∑ j : Fin s, ((c j : L) * (D_L (w j) / w j))) :
    ∃ (v : K) (n : ℕ) (c' : Fin n → D_K.constantSubfield) (u : Fin n → K),
      (∀ i, u i ≠ 0) ∧ f = D_K v + ∑ i : Fin n, (c' i : K) * (D_K (u i) / u i) := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hnnc := hasNoNewConstants_of_isAlgebraic h_ext
  have hc_ex : ∀ j : Fin s, ∃ c₀ ∈ D_K.constantSubfield, algebraMap K L c₀ = (c j : L) :=
    fun j ↦ (hasNoNewConstants_iff.mp hnnc) (c j : L)
      (mem_constantSubring_iff.mpr (mem_constantSubfield_iff.mp (c j).2))
  let c₀ : Fin s → D_K.constantSubfield := fun j ↦
    ⟨(hc_ex j).choose, (hc_ex j).choose_spec.1⟩
  have hc₀ : ∀ j, algebraMap K L (c₀ j : K) = (c j : L) :=
    fun j ↦ (hc_ex j).choose_spec.2
  let M := AlgebraicClosure L
  have : Algebra.FormallyEtale L M := Algebra.FormallyEtale.of_isSeparable L M
  let D_M : Derivation k M M :=
    ((Algebra.linearMap L M).compDer D_L).extendOfFormallyEtale M
  have h_extLM : ∀ x : L, D_M (algebraMap L M x) = algebraMap L M (D_L x) := fun x ↦
    extendOfFormallyEtale_algebraMap (T := M) ((Algebra.linearMap L M).compDer D_L) x
  have h_extKM : ∀ x : K, D_M (algebraMap K M x) = algebraMap K M (D_K x) := fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K L M, h_extLM, h_ext,
      ← IsScalarTower.algebraMap_apply K L M]
  have htr_der : ∀ x : L, D_K (Algebra.trace K L x) = Algebra.trace K L (D_L x) := fun x ↦ by
    apply (algebraMap K M).injective
    rw [← h_extKM, trace_eq_sum_embeddings (E := M), trace_eq_sum_embeddings (E := M), map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ (algHom_comm_derivation h_ext h_extKM σ x).symm
  have hnorm_der : ∀ y : L, y ≠ 0 →
      D_K (Algebra.norm K y) / Algebra.norm K y = Algebra.trace K L (D_L y / y) := fun y hy ↦ by
    apply (algebraMap K M).injective
    rw [map_div₀, ← h_extKM, Algebra.norm_eq_prod_embeddings K M y,
      log_deriv_finset_prod D_M Finset.univ (fun σ : L →ₐ[K] M ↦ σ y)
        (fun σ _ ↦ (_root_.map_ne_zero σ).mpr hy),
      trace_eq_sum_embeddings (E := M)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_div₀, algHom_comm_derivation h_ext h_extKM σ y]
  let d : ℕ := Module.finrank K L
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hd_const : D_K (d : K) = 0 := D_K.map_natCast d
  have htr_eq := congrArg (Algebra.trace K L) hg
  rw [Algebra.trace_algebraMap, nsmul_eq_mul, map_add, map_sum] at htr_eq
  have hsum_eq : ∑ j : Fin s, Algebra.trace K L ((c j : L) * (D_L (w j) / w j)) =
      ∑ j : Fin s, (c₀ j : K) * (D_K (Algebra.norm K (w j)) / Algebra.norm K (w j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hc₀ j, ← Algebra.smul_def (c₀ j : K) (D_L (w j) / w j), LinearMap.map_smul,
      smul_eq_mul, hnorm_der (w j) (hw j)]
  rw [← htr_der g, hsum_eq] at htr_eq
  refine ⟨Algebra.trace K L g / (d : K), s, fun j ↦ ⟨(c₀ j : K) / (d : K),
      mem_constantSubfield_iff.mpr ?_⟩, fun j ↦ Algebra.norm K (w j),
    fun j ↦ mt Algebra.norm_eq_zero_iff.mp (hw j), ?_⟩
  · rw [D_K.leibniz_div_const _ _ hd_const, mem_constantSubfield_iff.mp (c₀ j).2, smul_zero]
  · rw [D_K.leibniz_div_const _ _ hd_const, smul_eq_mul]
    have hmul : (d : K) * f = (d : K) *
        ((d : K)⁻¹ * D_K (Algebra.trace K L g) +
          ∑ j : Fin s, ((c₀ j : K) / (d : K)) *
            (D_K (Algebra.norm K (w j)) / Algebra.norm K (w j))) := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul, Finset.mul_sum]
      refine htr_eq.trans (congrArg (D_K (Algebra.trace K L g) + ·) (Finset.sum_congr rfl
        fun j _ ↦ ?_))
      field_simp [hd_ne]
    exact mul_left_cancel₀ hd_ne hmul

end SingleStepDescent

end Derivation

