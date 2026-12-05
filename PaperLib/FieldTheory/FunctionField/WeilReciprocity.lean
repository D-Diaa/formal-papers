module

public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Divisor.Eval

import Mathlib.RingTheory.Ideal.Norm.RelNorm
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.FieldTheory.FunctionField.Consequences.Conic
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Divisor.WeilReciprocity
import TauCeti.FieldTheory.FunctionField.Place.Extension.PurelyInseparable
import TauCeti.RingTheory.DedekindDomain.Ideal.QuotientPow
import TauCeti.RingTheory.Norm.Quotient
import TauCeti.RingTheory.NormTrace.Pi

/-!
# Divisor Norms, Norm-Evaluation Adjointness, and Global Weil Reciprocity

Along any algebraic extension `F' / F` sharing a constant field `k`, weighting prime pushforwards
along `Place.restrict k F` by `Place.relativeDegree k F P'` defines `Divisor.norm F`. We establish
order, support, degree, tower, conorm, base-evaluation, field-norm valuation, principal divisor,
divisor class group, and conorm-evaluation adjointness properties across arbitrary finite
extensions, and deduce global Weil reciprocity `f(div g) = g(div f)` on every algebraic function
field `F / k`.

## Main declarations

* `TauCeti.Divisor.norm`: divisor norm `Divisor k F' →+ Divisor k F`, with degree, tower, conorm
  (`norm_conorm`, `norm_conorm_of_isSeparable`), and base-evaluation (`eval_unitsMap_algebraMap`).
* `TauCeti.Place.ord_norm`, `TauCeti.Divisor.norm_principal`, `TauCeti.Divisor.normClassGroup`,
  `TauCeti.Divisor.normDegreeZeroClassGroup`, and `TauCeti.Divisor.eval_conorm`.
* `TauCeti.Divisor.eval_principal_comm` and
  `TauCeti.Divisor.exists_nonrational_conic_weil_reciprocity`.
-/

public section

open IntermediateField IsDedekindDomain Polynomial UniqueFactorizationMonoid
open scoped IntermediateField nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace TauCeti
open AlgebraicGeometry

namespace Place
/-- Along the trivial extension `F / F`, the relative residue degree of every place is `1`. -/
@[simp] theorem relativeDegree_self {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) : relativeDegree k F P = 1 :=
  le_antisymm (by simpa using ramificationIdx_mul_relativeDegree_le_finrank k F P)
    (one_le_relativeDegree k F P)

/-- Transporting a place and a unit along `e : F ≃ₐ[k] F'` preserves `Place.normResidueOrOne`. -/
@[simp] theorem normResidueOrOne_map {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') (P : Place k F) (f : Fˣ) :
    (P.map e).normResidueOrOne (Units.map (e : F →* F') f) = P.normResidueOrOne f := by
  have hord : (P.map e).ord ((Units.map (e : F →* F') f : F'ˣ) : F') = P.ord (f : F) := by
    rw [Units.coe_map, MonoidHom.coe_ofClass, ord_map_apply]
  by_cases hf : P.ord (f : F) = 0
  · rw [normResidueOrOne_of_ord_eq_zero (hord.trans hf), normResidueOrOne_of_ord_eq_zero hf]; ext
    rw [coe_normResidue, coe_normResidue, ← Algebra.norm_eq_of_algEquiv (residueFieldEquivMap e P),
      coe_residueUnit, coe_residueUnit, residueFieldEquivMap_residue]
    refine congrArg (Algebra.norm k ∘ IsLocalRing.residue (P.map e).integers) (Subtype.ext ?_)
    change ((Units.map (e : F →* F') f : F'ˣ) : F') = ((integersEquivMap e P ⟨f.1, _⟩).1 : F')
    rw [coe_integersEquivMap, Units.coe_map, MonoidHom.coe_ofClass]
  · rw [normResidueOrOne_of_ord_ne_zero (hord ▸ hf), normResidueOrOne_of_ord_ne_zero hf]
end Place

namespace Divisor
section NormDef
universe u v v'
variable {k : Type u} (F : Type v) {F' : Type v'} [Field k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
/-- **Divisor norm** along an algebraic extension `F' / F` sharing a constant field `k`: the unique
additive homomorphism `Divisor k F' →+ Divisor k F` sending `P'` to `f(P' ∣ P'|_F) • (P'|_F)`. -/
noncomputable def norm : Divisor k F' →+ Divisor k F := Finsupp.liftAddHom fun P' : Place k F' ↦
  { toFun := fun n ↦ (n * (Place.relativeDegree k F P' : ℤ)) • WeilDivisor.ofPoint (P'.restrict k F)
    map_zero' := by simp, map_add' := fun _ _ ↦ by rw [add_mul, add_smul] }
end NormDef

section Norm
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'} [Field k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
/-- Explicit finite-support sum expansion of `Divisor.norm`. -/
theorem norm_def (D' : Divisor k F') : norm F D' = D'.sum fun P' n ↦
    (n * (Place.relativeDegree k F P' : ℤ)) • WeilDivisor.ofPoint (P'.restrict k F) := by
  rw [norm, Finsupp.liftAddHom_apply]; rfl

/-- On `single P' n`, `Divisor.norm` scales `P'.restrict k F` by `n * f(P' ∣ P'|_F)`. -/
@[simp, grind =] theorem norm_single (P' : Place k F') (n : ℤ) :
    norm F (Finsupp.single P' n : Divisor k F') =
      (n * (Place.relativeDegree k F P' : ℤ)) • WeilDivisor.ofPoint (P'.restrict k F) :=
  Finsupp.liftAddHom_apply_single _ P' n

/-- On a prime divisor `P'`, `Divisor.norm` sends `P'` to `f(P' ∣ P'|_F) • (P'|_F)`. -/
@[simp, grind =] theorem norm_ofPoint (P' : Place k F') :
    norm F (WeilDivisor.ofPoint P' : Divisor k F') =
      (Place.relativeDegree k F P' : ℤ) • WeilDivisor.ofPoint (P'.restrict k F) := by
  rw [← one_zsmul (WeilDivisor.ofPoint P'), ← WeilDivisor.single_eq_zsmul_ofPoint, norm_single,
    one_mul]

/-- Support-filtered fiber-sum formula for `(norm F D').coeff P`. -/
theorem coeff_norm [DecidableEq (Place k F)] (D' : Divisor k F') (P : Place k F) :
    (norm F D').coeff P = ∑ P' ∈ D'.support with P'.restrict k F = P,
      (Place.relativeDegree k F P' : ℤ) * D'.coeff P' := by
  rw [norm_def, Finsupp.sum, WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P' _ ↦ ?_; rw [← WeilDivisor.coeff, WeilDivisor.coeff_zsmul]
  rcases eq_or_ne (P'.restrict k F) P with h | h
  · rw [ite_eq_left h, h, WeilDivisor.coeff_ofPoint_self, mul_one, mul_comm, WeilDivisor.coeff]
  · rw [ite_eq_right h, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm h), mul_zero]

/-- Full restriction-fiber sum formula for `(norm F D').coeff P` when fibers are finite. -/
theorem coeff_norm_eq_sum_fibre
    [hfinite : ∀ P : Place k F, Finite {P' : Place k F' // P'.restrict k F = P}]
    (D' : Divisor k F') (P : Place k F) : (norm F D').coeff P =
      ∑ P' ∈ (@Set.toFinite _ {P' : Place k F' | P'.restrict k F = P} (hfinite P)).toFinset,
        (Place.relativeDegree k F P' : ℤ) * D'.coeff P' := by
  classical
  rw [coeff_norm]; refine Finset.sum_subset
    (fun P' hP' ↦ (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hP').2) fun P' hP' hnot ↦ ?_
  have hnot' : P' ∉ D'.support :=
    fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hm, (Set.Finite.mem_toFinset _).mp hP'⟩)
  rw [WeilDivisor.mem_support_iff.not_left.mp hnot', mul_zero]

/-- Monotonicity of `Divisor.norm` with respect to the coefficientwise order. -/
theorem norm_mono : Monotone (norm F : Divisor k F' → Divisor k F) := fun _ _ h ↦ by
  classical
  refine WeilDivisor.le_iff.mpr fun P ↦ ?_
  rw [← sub_nonneg, ← WeilDivisor.coeff_sub, ← map_sub, coeff_norm]; exact Finset.sum_nonneg
    fun P' _ ↦ mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (WeilDivisor.coeff_le_coeff h P'))

/-- The divisor norm of an effective divisor is effective. -/
theorem norm_nonneg {D' : Divisor k F'} (hD' : 0 ≤ D') : 0 ≤ norm F D' := by
  simpa using norm_mono (k := k) (F := F) (F' := F') hD'

/-- Every place in `(norm F D').support` is the restriction of a place in `D'.support`. -/
theorem exists_mem_support_of_mem_support_norm {D' : Divisor k F'} {P : Place k F}
    (hP : P ∈ (norm F D').support) : ∃ P' ∈ D'.support, P'.restrict k F = P := by
  classical
  obtain ⟨P', hP', _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (coeff_norm D' P ▸ WeilDivisor.mem_support_iff.mp hP)
  exact ⟨P', (Finset.mem_filter.mp hP').1, (Finset.mem_filter.mp hP').2⟩

/-- `supp(norm F D')` is contained in the image of `supp(D')` under `Place.restrict`. -/
theorem support_norm_subset (D' : Divisor k F') : ((norm F D').support : Set (Place k F)) ⊆
    (fun P' : Place k F' ↦ P'.restrict k F) '' (D'.support : Set (Place k F')) := fun _ hP ↦
  let ⟨P', hP', hEq⟩ := exists_mem_support_of_mem_support_norm (Finset.mem_coe.mp hP)
  ⟨P', Finset.mem_coe.mpr hP', hEq⟩

private theorem mem_support_norm_iff_of_nonneg_aux
    (hf_pos : ∀ P' : Place k F', 1 ≤ Place.relativeDegree k F P') {D' : Divisor k F'}
    (hD' : 0 ≤ D') {P : Place k F} :
    P ∈ (norm F D').support ↔ ∃ P' ∈ D'.support, P'.restrict k F = P := by
  classical
  refine ⟨exists_mem_support_of_mem_support_norm, ?_⟩; rintro ⟨P', hP's, rfl⟩
  rw [WeilDivisor.mem_support_iff, coeff_norm]
  have hf : (1 : ℤ) ≤ Place.relativeDegree k F P' := by exact_mod_cast hf_pos P'
  have hc := lt_of_le_of_ne (WeilDivisor.coeff_nonneg hD' P')
    (Ne.symm (WeilDivisor.mem_support_iff.mp hP's))
  have hmem : P' ∈ {Q' ∈ D'.support | Q'.restrict k F = P'.restrict k F} :=
    Finset.mem_filter.mpr ⟨hP's, rfl⟩
  exact (lt_of_lt_of_le (mul_pos (by omega) hc) (Finset.single_le_sum (f := fun Q' ↦
    (Place.relativeDegree k F Q' : ℤ) * D'.coeff Q') (fun Q' _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (WeilDivisor.coeff_nonneg hD' Q')) hmem)).ne'

/-- When `D' ≥ 0` and `F' / k` is a function field, `P ∈ supp(norm F D')` iff `P = P'|_F` for
some `P' ∈ D'.support`. -/
theorem mem_support_norm_iff_of_nonneg (hF' : IsFunctionField k F') {D' : Divisor k F'}
    (hD' : 0 ≤ D') {P : Place k F} :
    P ∈ (norm F D').support ↔ ∃ P' ∈ D'.support, P'.restrict k F = P :=
  mem_support_norm_iff_of_nonneg_aux (fun P' ↦ by
    have := P'.finiteDimensional_residueField hF'
    have := FiniteDimensional.right k (P'.restrict k F).ResidueField P'.ResidueField
    rw [Place.relativeDegree_def]; exact Module.finrank_pos) hD'

/-- Set-level support equality `supp(Norm_{F'/F}(D')) = {P'|_F | P' ∈ supp(D')}` when `D' ≥ 0`. -/
theorem support_norm_eq_image_of_nonneg (hF' : IsFunctionField k F') {D' : Divisor k F'}
    (hD' : 0 ≤ D') : ((norm F D').support : Set (Place k F)) =
      (fun P' : Place k F' ↦ P'.restrict k F) '' (D'.support : Set (Place k F')) := by
  ext P; simp only [Finset.mem_coe, Set.mem_image, mem_support_norm_iff_of_nonneg hF' hD']

/-- Support characterization for `norm F D'` when `D' ≥ 0` and `F' / F` is finite-dimensional. -/
theorem mem_support_norm_iff_of_nonneg_of_finiteDimensional [FiniteDimensional F F']
    {D' : Divisor k F'} (hD' : 0 ≤ D') {P : Place k F} :
    P ∈ (norm F D').support ↔ ∃ P' ∈ D'.support, P'.restrict k F = P :=
  mem_support_norm_iff_of_nonneg_aux (fun P' ↦ Place.one_le_relativeDegree k F P') hD'

/-- **Unconditional degree preservation**: `deg (norm F D') = deg D'`. -/
@[simp] theorem degree_norm (D' : Divisor k F') : degree (norm F D') = degree D' := by
  induction D' using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single P' n => rw [norm_single, degree_zsmul, degree_ofPoint, degree_single,
      Place.degree_eq_degree_restrict_mul_relativeDegree k F P']; push_cast; ring

/-- Along the identity extension `F / F`, the divisor norm is the identity map. -/
@[simp] theorem norm_self (D : Divisor k F) : norm F D = D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single P n => rw [norm_single, Place.relativeDegree_self, Place.restrict_self, Nat.cast_one,
      mul_one, ← WeilDivisor.single_eq_zsmul_ofPoint]
end Norm
section Tower
universe u v₀ v₁ v₂
variable {k : Type u} {F : Type v₀} {F' : Type v₁} {F'' : Type v₂}
  [Field k] [Field F] [Field F'] [Field F''] [Algebra k F] [Algebra k F'] [Algebra k F'']
  [Algebra F F'] [Algebra F' F''] [Algebra F F''] [IsScalarTower F F' F'']
  [IsScalarTower k F F'] [IsScalarTower k F' F''] [IsScalarTower k F F'']
  [Algebra.IsIntegral F F'] [Algebra.IsIntegral F' F'']
/-- **Tower transitivity of divisor norms**: `norm F (norm F' D'') = norm F D''`. -/
@[simp] theorem norm_norm (D'' : Divisor k F'') :
    let _ : Algebra.IsIntegral F F'' := Algebra.IsIntegral.trans F'
    norm F (norm F' D'') = norm F D'' := by
  intro
  induction D'' using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single P'' n => rw [norm_single, map_zsmul, norm_ofPoint, smul_smul, norm_single,
      Place.restrict_restrict (k₀ := k) (k₁ := k) (k₂ := k) (F₀ := F) (F₁ := F') P'',
      Place.relativeDegree_restrict_mul (k₀ := k) (k₁ := k) (k₂ := k) (F₀ := F) (F₁ := F') P'']
                    push_cast; ring_nf
end Tower
section ConormAndBaseEval
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'} [Field k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
private theorem norm_conorm_of_fundamental_identity (hfund : ∀ P : Place k F,
    ∑ P' ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset,
      Place.ramificationIdx F P' * Place.relativeDegree k F P' = Module.finrank F F')
    (D : Divisor k F) : norm F (conorm k F' D) = (Module.finrank F F' : ℤ) • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂, smul_add]
  | single P n => rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, smul_comm]; congr 1
                  rw [conorm_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum, map_sum,
                    Finset.sum_congr rfl fun P' hP' ↦ by
                      rw [map_zsmul, norm_ofPoint, smul_smul, (Set.Finite.mem_toFinset _).mp hP',
                        ← Nat.cast_mul], ← Finset.sum_smul, ← Nat.cast_sum, hfund P]

/-- **Separable norm-conorm identity**: `norm F (conorm k F' D) = [F' : F] • D`. -/
theorem norm_conorm_of_isSeparable [Algebra.IsSeparable F F'] (D : Divisor k F) :
    norm F (conorm k F' D) = (Module.finrank F F' : ℤ) • D :=
  norm_conorm_of_fundamental_identity (F' := F') (fun P ↦
    Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable k F P
      fun _ ↦ Set.Finite.mem_toFinset _) D

/-- **Composition of divisor norm and conorm**: `norm F (conorm k F' D) = [F' : F] • D`. -/
theorem norm_conorm (hF : IsFunctionField k F) (D : Divisor k F) :
    norm F (conorm k F' D) = (Module.finrank F F' : ℤ) • D :=
  norm_conorm_of_fundamental_identity (F' := F') (fun P ↦
    Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField k F hF P
      fun _ ↦ Set.Finite.mem_toFinset _) D

/-- **Base-function evaluation projection**: `(ι f)(D') = f(Norm_{F'/F}(D'))` in `kˣ`. -/
theorem eval_unitsMap_algebraMap (hF : IsFunctionField k F) (D' : Divisor k F') (f : Fˣ) :
    eval D' (Units.map (algebraMap F F' : F →* F') f) = eval (norm F D') f := by
  have hF' : IsFunctionField k F' := hF.finite_extension
  induction D' using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single P' n =>
    rw [eval_single, norm_single, eval_zsmul, eval_ofPoint, mul_comm n, zpow_mul]; congr 1
    set P := P'.restrict k F; have hord : P'.ord ((Units.map (algebraMap F F' : F →* F') f).1) =
        Place.ramificationIdx F P' * P.ord (f : F) := Place.ord_algebraMap_restrict k F P' (f : F)
    by_cases hf0 : P.ord (f : F) = 0
    · have hf0' : P'.ord ((Units.map (algebraMap F F' : F →* F') f).1) = 0 := by
        rw [hord, hf0, mul_zero]
      rw [Place.normResidueOrOne_of_ord_eq_zero hf0', Place.normResidueOrOne_of_ord_eq_zero hf0]
      ext; rw [Units.val_zpow_eq_zpow_val, zpow_natCast, Place.coe_normResidue,
        Place.coe_normResidue]
      have := P.finiteDimensional_residueField hF; have := P'.finiteDimensional_residueField hF'
      have := FiniteDimensional.right k P.ResidueField P'.ResidueField
      rw [show (P'.residueUnit _ hf0' : P'.ResidueField) =
            algebraMap P.ResidueField P'.ResidueField (P.residueUnit f hf0) by
          rw [Place.coe_residueUnit, Place.coe_residueUnit,
            IsLocalRing.ResidueField.algebraMap_residue]; rfl,
        ← Algebra.norm_norm (S := P.ResidueField), Algebra.norm_algebraMap,
        ← Place.relativeDegree_def, map_pow]
    · rw [Place.normResidueOrOne_of_ord_ne_zero
          (hord ▸ mul_ne_zero (Nat.cast_ne_zero.mpr (Place.ramificationIdx_pos F P').ne') hf0),
        Place.normResidueOrOne_of_ord_ne_zero hf0, one_zpow]

/-- If `ι f` is admissible for `D'`, then `f` is admissible for `norm F D'`. -/
theorem IsUnitAtSupport.norm_of_unitsMap {D' : Divisor k F'} {f : Fˣ}
    (hf : IsUnitAtSupport D' (Units.map (algebraMap F F' : F →* F') f)) :
    IsUnitAtSupport (norm F D') f := isUnitAtSupport_iff.mpr fun _ hP ↦ by
  obtain ⟨P', hP's, rfl⟩ := exists_mem_support_of_mem_support_norm hP
  have hord := isUnitAtSupport_iff.mp hf P' hP's
  rw [Units.coe_map, MonoidHom.coe_ofClass, Place.ord_algebraMap_restrict k F P'] at hord
  exact (mul_eq_zero.mp hord).resolve_left
    (Nat.cast_ne_zero.mpr (Place.ramificationIdx_pos F P').ne')

/-- For `D' ≥ 0` in a finite extension `F' / F`, `f` is admissible for `norm F D'` iff `ι f` is. -/
theorem isUnitAtSupport_norm_iff_of_nonneg {D' : Divisor k F'} (hD' : 0 ≤ D') {f : Fˣ} :
    IsUnitAtSupport (norm F D') f ↔
      IsUnitAtSupport D' (Units.map (algebraMap F F' : F →* F') f) := by
  refine ⟨fun hf ↦ isUnitAtSupport_iff.mpr fun P' hP' ↦ ?_, IsUnitAtSupport.norm_of_unitsMap⟩
  have hmem := (mem_support_norm_iff_of_nonneg_of_finiteDimensional (F := F) hD').mpr ⟨P', hP', rfl⟩
  rw [Units.coe_map, MonoidHom.coe_ofClass, Place.ord_algebraMap_restrict k F P',
    isUnitAtSupport_iff.mp hf (P'.restrict k F) hmem, mul_zero]
end ConormAndBaseEval
section PurelyInseparableHelpers
private theorem algebraMap_norm_eq_pow_finrank_of_isPurelyInseparable {F F' : Type*} [Field F]
    [Field F'] [Algebra F F'] [IsPurelyInseparable F F'] [FiniteDimensional F F'] (z : F') :
    algebraMap F F' (Algebra.norm F z) = z ^ Module.finrank F F' := by
  let q := ringExpChar F
  obtain ⟨m, a, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C F q (AdjoinSimple.gen F z)
  have hdeg : Module.finrank F F⟮z⟯ = q ^ m := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F) z), ← minpoly_gen,
      hmin, natDegree_X_pow_sub_C]
  have ha : algebraMap F F' a = z ^ (q ^ m) := by
    have h0 := minpoly.aeval F (AdjoinSimple.gen F z)
    rw [hmin, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h0
    simpa [← IsScalarTower.algebraMap_apply F F⟮z⟯ F', eq_comm] using
      congrArg (algebraMap F⟮z⟯ F') h0
  have hnorm_gen : Algebra.norm F (AdjoinSimple.gen F z) = a := (frobenius_inj F q).iterate m <| by
    have hpow : (AdjoinSimple.gen F z) ^ (q ^ m) = algebraMap F F⟮z⟯ a :=
      (algebraMap F⟮z⟯ F').injective <| by
        rw [map_pow, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply F F⟮z⟯ F', ha]
    rw [iterate_frobenius, iterate_frobenius, ← map_pow, hpow, Algebra.norm_algebraMap, hdeg]
  have := FiniteDimensional.right F F⟮z⟯ F'
  rw [Algebra.norm_eq_norm_adjoin F z, map_pow, hnorm_gen, ha, ← pow_mul, ← hdeg,
    Module.finrank_mul_finrank F F⟮z⟯ F']

private theorem ord_norm_of_isPurelyInseparable {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
    [IsPurelyInseparable F F'] [FiniteDimensional F F'] (hF : IsFunctionField k F)
    (P : Place k F) (z : F'ˣ) : P.ord (Algebra.norm F (z : F')) =
      ∑ P' ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset,
        (Place.relativeDegree k F P' : ℤ) * P'.ord (z : F') := by
  obtain ⟨P', hP'⟩ := (Place.restrict_bijective_of_isPurelyInseparable (k' := k) (F' := F') k F
    hF.finite_extension).2 P; have hP'eq : P'.restrict k F = P := hP'
  have hs : (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset = {P'} := by
    ext Q'; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    exact ⟨fun hQ' ↦ Place.restrict_injective_of_isPurelyInseparable k F (hQ'.trans hP'eq.symm),
      fun h ↦ h ▸ hP'eq⟩
  rw [hs, Finset.sum_singleton]; refine mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (Place.ramificationIdx_pos F P').ne') ?_
  have hord := Place.ord_algebraMap_restrict k F P' (Algebra.norm F (z : F'))
  rw [hP'eq, algebraMap_norm_eq_pow_finrank_of_isPurelyInseparable (F := F) (z : F'),
    Place.ord_pow, ← Place.ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable
      (k' := k) k F hF P'] at hord; push_cast at hord; linarith

private theorem eval_conorm_of_isPurelyInseparable {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
    [IsPurelyInseparable F F'] [FiniteDimensional F F'] (hF : IsFunctionField k F)
    (D : Divisor k F) (z : F'ˣ) : eval (conorm k F' D) z = eval D (Algebra.normUnits F z) := by
  let q := ringExpChar k
  have : ExpChar F q := expChar_of_injective_algebraMap (algebraMap k F).injective q
  obtain ⟨m, hm⟩ := IsPurelyInseparable.finrank_eq_pow (F := F) F' q
  have hunit : Units.map (algebraMap F F' : F →* F') (Algebra.normUnits F z) =
      z ^ Module.finrank F F' :=
    Units.ext (by simpa using algebraMap_norm_eq_pow_finrank_of_isPurelyInseparable (F := F) z.1)
  have hpow : eval (conorm k F' D) z ^ Module.finrank F F' =
      eval D (Algebra.normUnits F z) ^ Module.finrank F F' := by
    rw [← zpow_natCast, ← eval_zpow, zpow_natCast, ← hunit,
      eval_unitsMap_algebraMap hF (conorm k F' D) (Algebra.normUnits F z),
      norm_conorm hF D, eval_zsmul, zpow_natCast]
  rw [hm] at hpow; ext; apply (frobenius_inj k q).iterate m
  rw [iterate_frobenius, iterate_frobenius]; exact_mod_cast congrArg Units.val hpow
end PurelyInseparableHelpers
section SeparableHelpers
private theorem det_eq_mul_of_exact {K M N Q : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [AddCommGroup N] [Module K N] [AddCommGroup Q] [Module K Q]
    {i : N →ₗ[K] M} {π : M →ₗ[K] Q} (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : Function.Exact i π) {f : M →ₗ[K] M} {fN : N →ₗ[K] N} {fQ : Q →ₗ[K] Q}
    (hN : f ∘ₗ i = i ∘ₗ fN) (hQ : π ∘ₗ f = fQ ∘ₗ π) :
    LinearMap.det f = LinearMap.det fN * LinearMap.det fQ := by
  have hW : LinearMap.range i ≤ (LinearMap.range i).comap f := by
    rintro _ ⟨n, rfl⟩; exact ⟨fN n, (LinearMap.congr_fun hN n).symm⟩
  let eN := LinearEquiv.ofInjective i hi; let eQ := (Submodule.quotEquivOfEq _ _
    hex.linearMap_ker_eq.symm).trans (π.quotKerEquivOfSurjective hπ)
  rw [LinearMap.det_eq_det_mul_det _ f hW, ← LinearMap.det_conj _ eN.symm,
    ← LinearMap.det_conj _ eQ]; congr 2
  · ext n; apply hi; simpa [eN, show i (eN.symm _) = _ from
      congrArg Subtype.val (eN.apply_symm_apply _)] using LinearMap.congr_fun hN n
  · ext q; obtain ⟨m, rfl⟩ := hπ q
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      show eQ.symm (π m) = Submodule.Quotient.mk m from eQ.injective (by simp [eQ])]
    simpa [eQ] using LinearMap.congr_fun hQ m

private theorem norm_quotient_pow_mk {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsDedekindDomain B] [Module.Finite A B] {p : Ideal A} [p.IsMaximal] {P : Ideal B} [P.IsMaximal]
    (hP : P ≠ ⊥) (n : ℕ) [instA : Algebra (A ⧸ p) (B ⧸ P ^ n)]
    [instT : IsScalarTower A (A ⧸ p) (B ⧸ P ^ n)] [Algebra (A ⧸ p) (B ⧸ P)]
    [IsScalarTower A (A ⧸ p) (B ⧸ P)] (z : B) : Algebra.norm (A ⧸ p) (Ideal.Quotient.mk (P ^ n) z) =
      Algebra.norm (A ⧸ p) (Ideal.Quotient.mk P z) ^ n := by
  let _ : Field (A ⧸ p) := Ideal.Quotient.field p; induction n generalizing instA instT with
  | zero => have : Subsingleton (B ⧸ P ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
            rw [Subsingleton.elim (Ideal.Quotient.mk (P ^ 0) z) 1, map_one, pow_zero]
  | succ n ih =>
    have : Nontrivial (B ⧸ P ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr <|
      ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.pow_le_self n.succ_ne_zero)
    let _ : Algebra (A ⧸ p) (B ⧸ P ^ n) := Ideal.Quotient.algebraQuotientOfLEComap <|
      (Ideal.comap_eq_of_scalar_tower_quotient (algebraMap (A ⧸ p) _).injective).ge.trans
        (Ideal.comap_mono (Ideal.pow_le_pow_right n.le_succ))
    have : IsScalarTower A (A ⧸ p) (B ⧸ P ^ n) := .of_algebraMap_eq fun _ ↦ by
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.algebraMap_eq]
      exact Ideal.quotientMap_mk.symm
    have := Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ P ^ (n + 1))
    obtain ⟨a, ha, ha'⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP Ideal.IsPrime.ne_top' n
    have hsurj : Function.Surjective (algebraMap A (A ⧸ p)) :=
      Ideal.Quotient.algebraMap_eq p ▸ Ideal.Quotient.mk_surjective
    let g := Submodule.mapQ P (P ^ (n + 1)) (LinearMap.mulLeft B a)
      (Ideal.le_comap_mulLeft_pow_succ ha)
    let π := Submodule.factor (Ideal.pow_le_pow_right (I := P) (n.le_add_right 1))
    let i := (g.restrictScalars A).extendScalarsOfSurjective hsurj
    let pi := (π.restrictScalars A).extendScalarsOfSurjective hsurj
    have hi : ⇑i = g := funext fun _ ↦ by
      rw [LinearMap.extendScalarsOfSurjective_apply, LinearMap.restrictScalars_apply]
    have hpi : ⇑pi = π := funext fun _ ↦ by
      rw [LinearMap.extendScalarsOfSurjective_apply, LinearMap.restrictScalars_apply]
    rw [show Algebra.norm (A ⧸ p) (Ideal.Quotient.mk (P ^ (n + 1)) z) =
        Algebra.norm (A ⧸ p) (Ideal.Quotient.mk P z) *
          Algebra.norm (A ⧸ p) (Ideal.Quotient.mk (P ^ n) z) from ?_, ih, pow_succ']
    simp only [Algebra.norm_apply]; refine det_eq_mul_of_exact (i := i) (π := pi)
      (by rw [hi]; exact (Ideal.mapQ_mulLeft_pow_succ_injective_iff ha).2 ha')
      (by rw [hpi]; exact Submodule.factor_surjective _)
      (by rw [hi, hpi]; exact (Ideal.exact_mapQ_mulLeft_pow_succ_iff hP ha).2 ha') ?_ ?_
    all_goals simp only [LinearMap.ext_iff, LinearMap.comp_apply, Algebra.coe_lmul_eq_mul,
      LinearMap.mul_apply', hi, hpi, ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def,
      map_smul, implies_true]

private noncomputable def primesOverQuotientNorm {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [IsDedekindDomain B] [Module.IsTorsionFree A B]
    {p : Ideal A} (hp : p ≠ ⊥) (Q : Ideal B) (hQ : Q ∈ p.primesOver B) (b : B) : A ⧸ p :=
  let _ : Q.IsPrime := hQ.1; let _ : Q.LiesOver p := hQ.2
  let _ : Q.IsMaximal := hQ.1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hp Q)
  Algebra.norm (A ⧸ p) (Ideal.Quotient.mk Q b)

private theorem norm_quotient_mk_eq_prod_primesOver {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Free A B] [Module.Finite A B]
    [Module.IsTorsionFree A B] {p : Ideal A} [p.IsMaximal] (hp : p ≠ ⊥) (b : B)
    [Fintype (p.primesOver B)] : Ideal.Quotient.mk p (Algebra.norm A b) =
      ∏ Q : p.primesOver B, primesOverQuotientNorm hp Q.1 Q.2 b ^ (Q.1.ramificationIdx A) := by
  classical
  let _ : Field (A ⧸ p) := Ideal.Quotient.field p
  have hpB : p.map (algebraMap A B) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp
  let factorsSet := (factors (p.map (algebraMap A B))).toFinset
  have hmem_iff (Q : Ideal B) : Q ∈ factorsSet ↔ Q ∈ p.primesOver B := by
    rw [Multiset.mem_toFinset]; refine ⟨fun hmem ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
    · have hQp := Ideal.isPrime_of_prime (prime_of_factor _ hmem)
      exact ⟨hQp, ⟨Ideal.IsMaximal.eq_of_le inferInstance (hQp.comap (algebraMap A B)).ne_top
        (Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp (dvd_of_mem_factors hmem)))⟩⟩
    · have hpos := Ideal.ramificationIdx_pos_of_isDedekindDomain Q hpB
      rwa [Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count p Q hpB,
        Multiset.count_pos] at hpos
  let fpow (Q : factorsSet) : Type _ :=
    B ⧸ (Q.1 : Ideal B) ^ (Multiset.count Q.1 (factors (p.map (algebraMap A B))))
  let _ (Q : factorsSet) : Algebra (A ⧸ p) (fpow Q) := Ideal.Quotient.algebraQuotientOfLEComap <| by
    rw [← Ideal.map_le_iff_le_comap, ← Ideal.dvd_iff_le, Multiset.pow_count]
    exact (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
      (associated_iff_eq.mp (factors_prod hpB)).dvd
  have _ (Q : factorsSet) : IsScalarTower A (A ⧸ p) (fpow Q) := .of_algebraMap_eq fun _ ↦ by
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.algebraMap_eq]
    exact Ideal.quotientMap_mk.symm
  have _ (Q : factorsSet) : Module.Finite (A ⧸ p) (fpow Q) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ p) (fpow Q)
  have _ (Q : factorsSet) : Module.Free (A ⧸ p) (fpow Q) := inferInstance
  let crt : (B ⧸ p.map (algebraMap A B)) ≃ₐ[A ⧸ p] ∀ Q : factorsSet, fpow Q :=
    { IsDedekindDomain.quotientEquivPiFactors hpB with
      commutes' := Quotient.ind fun a ↦ by
        ext Q; change Ideal.Quotient.mk _ (algebraMap A B a) =
          algebraMap (A ⧸ p) (fpow Q) (algebraMap A (A ⧸ p) a)
        rw [← IsScalarTower.algebraMap_apply A (A ⧸ p) (fpow Q), Ideal.Quotient.mk_algebraMap] }
  rw [← Algebra.norm_quotient_mk p b, ← Algebra.norm_eq_of_algEquiv crt,
    show crt (Ideal.Quotient.mk (p.map (algebraMap A B)) b) = fun _ ↦ Ideal.Quotient.mk _ b
      from rfl, Algebra.norm_pi]
  refine Fintype.prod_equiv (Equiv.subtypeEquivRight hmem_iff) _ _ fun Q ↦ ?_
  have hQmem := (hmem_iff Q.1).mp Q.2; let _ := hQmem.1; let _ := hQmem.2
  have hQ0 := Ideal.ne_bot_of_liesOver_of_ne_bot hp Q.1; let _ := hQmem.1.isMaximal hQ0
  rw [norm_quotient_pow_mk hQ0 _ b,
    (Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count p Q.1 hpB).symm]; rfl

private theorem multiplicity_relNorm_of_isSeparable {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)] (p : Ideal A) [p.IsMaximal]
    (hp : p ≠ ⊥) {I : Ideal B} (hI : I ≠ ⊥) : multiplicity p (Ideal.relNorm A I) =
      ∑ P ∈ (p.primesOver B).toFinset, P.inertiaDeg A * multiplicity P I := by
  classical
  have hpp := Ideal.prime_of_isPrime hp inferInstance
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx => obtain rfl := Ideal.isUnit_iff.mp hx
               rw [Ideal.relNorm_top, multiplicity_eq_zero_of_not_dvd fun hdvd ↦
                 (Ideal.IsPrime.ne_top inferInstance) (top_le_iff.mp (Ideal.dvd_iff_le.mp hdvd)),
                 Finset.sum_eq_zero fun Q hQ ↦ by rw [multiplicity_eq_zero_of_not_dvd fun hdvd ↦
                   (Set.mem_toFinset.mp hQ).1.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hdvd)),
                   Nat.mul_zero]]
  | h₃ J P hJ hP ih =>
    have hP0 := hP.ne_zero; have hPpr := Ideal.isPrime_of_prime hP; have _ := hPpr.isMaximal hP0
    rw [map_mul, multiplicity_mul hpp (FiniteMultiplicity.of_prime_left hpp (mul_ne_zero
      (mt Ideal.relNorm_eq_bot_iff.mp hP0) (mt Ideal.relNorm_eq_bot_iff.mp hJ))), ih hJ,
      show multiplicity p (Ideal.relNorm A P) =
        ∑ Q ∈ (p.primesOver B).toFinset, Q.inertiaDeg A * multiplicity Q P by
        by_cases hl : P.LiesOver p
        · rw [Finset.sum_eq_single P (fun Q hQ hQP ↦ by have := (Set.mem_toFinset.mp hQ).1
                                                        rw [Ideal.multiplicity_eq_zero_of_isPrime_ne
                                                          hP0 hQP, Nat.mul_zero])
            (fun h ↦ absurd ((p.primesOver B).mem_toFinset.mpr ⟨hPpr, hl⟩) h),
            multiplicity_self (FiniteMultiplicity.of_prime_left hP hP0), Nat.mul_one,
            Ideal.relNorm_eq_pow_of_isMaximal P p, multiplicity_pow_self_of_prime hpp]
        · rw [Ideal.relNorm_eq_pow_of_isMaximal P (P.under A),
            multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hl ⟨(Ideal.IsMaximal.eq_of_le inferInstance
              (Ideal.IsPrime.ne_top inferInstance)
              (Ideal.dvd_iff_le.mp (hpp.dvd_of_dvd_pow hdvd))).symm⟩,
            Finset.sum_eq_zero fun Q hQ ↦ by have := (Set.mem_toFinset.mp hQ).1
                                             rw [Ideal.multiplicity_eq_zero_of_isPrime_ne hP0
                                               (fun e ↦ hl (e ▸ (Set.mem_toFinset.mp hQ).2)),
                                               Nat.mul_zero]],
      ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    have hQp := (Set.mem_toFinset.mp hQ).1; have := (Set.mem_toFinset.mp hQ).2
    have hQpr := Ideal.prime_of_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot hp Q) hQp
    rw [multiplicity_mul hQpr (FiniteMultiplicity.of_prime_left hQpr (mul_ne_zero hP0 hJ)),
      Nat.mul_add]
section LocalSeparable
attribute [local instance 10] Place.algebraIntegersExtension Place.isScalarTowerIntegersExtension
variable {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
private instance instTowerIntegersExt (P : Place k F) : IsScalarTower k P.integers F' :=
  .of_algebraMap_eq fun c ↦ by rw [IsScalarTower.algebraMap_apply P.integers F F',
    ← IsScalarTower.algebraMap_apply k P.integers F, ← IsScalarTower.algebraMap_apply k F F']

private noncomputable instance instAlgIntClosure (P : Place k F) :
    Algebra k (integralClosure P.integers F') := ((algebraMap k F').codRestrict _ fun c ↦
      (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := k) c)).tower_top).toAlgebra

private instance instTowerIntClosure (P : Place k F) :
    IsScalarTower k (integralClosure P.integers F') F' := .of_algebraMap_eq fun _ ↦ rfl

private instance instTorsionFreeIntClosure (P : Place k F) :
    Module.IsTorsionFree P.integers (integralClosure P.integers F') :=
  .of_smul_eq_zero fun r s hrs ↦ (mul_eq_zero.mp (Algebra.smul_def r s ▸ hrs)).imp
    (fun h ↦ algebraMap_injective_of_field_isFractionRing P.integers _ F F' (by rw [h, map_zero]))
    id

private theorem ord_norm_of_isSeparable (P : Place k F) (z : F'ˣ) : P.ord (Algebra.norm F z.1) =
    ∑ P' ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset,
      (Place.relativeDegree k F P' : ℤ) * P'.ord (z : F') := by
  classical
  let A := P.integers; let B := integralClosure A F'; let 𝔭 := P.center fun r : A ↦ r.2
  have hP_eq : P = Place.ofPrime k F 𝔭 := (Place.ofPrime_center k F P _).symm
  let eqv := Place.restrictOfPrimeEquivPrimesOver (k' := k) (F' := F') (S := B) k F 𝔭
  have hb_ord {b : B} (hb : b ≠ 0) : P.ord (Algebra.norm F (algebraMap B F' b)) =
      ∑ P' ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset,
        (Place.relativeDegree k F P' : ℤ) * P'.ord (algebraMap B F' b) := by
    let r := Algebra.intNorm A B b
    have hLHS : P.ord (algebraMap A F r) = (multiplicity 𝔭.asIdeal (Ideal.span {r}) : ℤ) := by
      rw [hP_eq, Place.ord_ofPrime_algebraMap]
    rw [← Algebra.algebraMap_intNorm (A := A) (K := F) (L := F') b, hLHS, ← Ideal.relNorm_singleton,
      multiplicity_relNorm_of_isSeparable (A := A) (B := B) 𝔭.asIdeal 𝔭.ne_bot (by simpa using hb),
      Nat.cast_sum, Finset.sum_subtype (p := (· ∈ 𝔭.asIdeal.primesOver B)) (F := inferInstance)
        _ fun _ ↦ Set.mem_toFinset]
    let s := (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset
    have hs (P' : Place k F') : P' ∈ s ↔ P'.restrict k F = Place.ofPrime k F 𝔭 := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← hP_eq]
    rw [← Finset.sum_coe_sort s]; symm
    refine Fintype.sum_equiv ((Equiv.subtypeEquivRight hs).trans eqv) _ _ fun P' ↦ ?_
    have hP'res := (hs P'.1).mp P'.2
    let Q : HeightOneSpectrum B := ⟨(eqv ⟨P'.1, hP'res⟩).1, (eqv ⟨P'.1, hP'res⟩).2.1,
      Ideal.ne_bot_of_mem_primesOver (A := A) 𝔭.ne_bot (eqv ⟨P'.1, hP'res⟩).2⟩
    have hQ_place : Place.ofPrime k F' Q = P'.1 :=
      (Place.restrictOfPrimeEquivPrimesOver_symm_apply_coe
        (k' := k) (F' := F') (S := B) k F 𝔭 Q (eqv ⟨P'.1, hP'res⟩).2).symm.trans
        (congrArg Subtype.val (eqv.symm_apply_apply ⟨P'.1, hP'res⟩))
    rw [← hQ_place, Place.relativeDegree_ofPrime (R := A) (S := B) k F Q,
      Place.ord_ofPrime_algebraMap, Nat.cast_mul]; rfl
  obtain ⟨b, sB, hsB, hz_div⟩ := IsFractionRing.div_surjective (A := B) (z : F')
  have hsB0 := nonZeroDivisors.ne_zero hsB
  have hb0 : b ≠ 0 := fun h0 ↦ z.ne_zero (by rw [← hz_div, h0, map_zero, zero_div])
  have hsF'0 := (IsFractionRing.to_map_eq_zero_iff (R := B) (K := F')).not.mpr hsB0
  have hbF'0 := (IsFractionRing.to_map_eq_zero_iff (R := B) (K := F')).not.mpr hb0
  rw [← hz_div, div_eq_mul_inv, map_mul, Algebra.norm_inv, ← div_eq_mul_inv,
    P.ord_div (Algebra.norm_ne_zero_iff.mpr hbF'0) (Algebra.norm_ne_zero_iff.mpr hsF'0),
    hb_ord hb0, hb_ord hsB0, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun P' _ ↦ by rw [← mul_sub, ← P'.ord_div hbF'0 hsF'0, div_eq_mul_inv]

private theorem eval_conorm_ofPoint_of_isSeparable (hF : IsFunctionField k F) (P : Place k F)
    (z : F'ˣ) (hz : IsUnitAtSupport (conorm k F' (WeilDivisor.ofPoint P)) z) :
    eval (conorm k F' (WeilDivisor.ofPoint P)) z =
      eval (WeilDivisor.ofPoint P) (Algebra.normUnits F z) := by
  classical
  have hF' : IsFunctionField k F' := hF.finite_extension
  have hzP' (P' : Place k F') (hP' : P'.restrict k F = P) : P'.ord (z : F') = 0 :=
    isUnitAtSupport_iff.mp hz P' ((mem_support_conorm_iff (k' := k) (F' := F')).mpr
      (by rw [hP', WeilDivisor.support_ofPoint, Finset.mem_singleton]))
  have hzN : P.ord ((Algebra.normUnits F z : Fˣ) : F) = 0 := by
    rw [Algebra.coe_normUnits, ord_norm_of_isSeparable P z]
    exact Finset.sum_eq_zero fun P' hP' ↦ by
      rw [hzP' P' ((Set.Finite.mem_toFinset _).mp hP'), mul_zero]
  let A := P.integers; let B := integralClosure A F'
  have : Module.Free A B := Module.free_of_finite_type_torsion_free'
  have := Place.isLocalization_integralClosure F' P; have hR (r : A) : algebraMap A F r ∈ A := r.2
  let 𝔭 := P.center hR; have hP_eq : P = Place.ofPrime k F 𝔭 := (Place.ofPrime_center k F P hR).symm
  let b : B := ⟨(z : F'), (mem_integralClosure_iff _ _).mpr <|
    (Place.isIntegral_iff_forall_restrict_eq_mem_integers hF' P).mpr fun P' hP' ↦
      P'.mem_integers_iff_ord_nonneg.mpr (hzP' P' hP').ge⟩
  have hN_eq : ((Algebra.normUnits F z : Fˣ) : F) = algebraMap A F (Algebra.norm A b) :=
    Algebra.coe_normUnits F z ▸ Algebra.norm_localization A (Rₘ := F) (Sₘ := F') A⁰ b
  have hres_RHS : (P.residueUnit (Algebra.normUnits F z) hzN : P.ResidueField) =
      P.quotientAlgEquivResidueField hR (Ideal.Quotient.mk 𝔭.asIdeal (Algebra.norm A b)) := by
    rw [Place.coe_residueUnit, Place.quotientAlgEquivResidueField_mk, Place.residueHom_apply]
    exact congrArg (IsLocalRing.residue P.integers) (Subtype.ext hN_eq)
  let eqv := Place.restrictOfPrimeEquivPrimesOver (k' := k) (F' := F') (S := B) k F 𝔭
  have := (Algebra.QuasiFinite.finite_primesOver (S := B) 𝔭.asIdeal).fintype
  let s := (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset
  have hs (P' : Place k F') : P' ∈ s ↔ P'.restrict k F = Place.ofPrime k F 𝔭 := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← hP_eq]
  have hLHS_sum : eval (conorm k F' (WeilDivisor.ofPoint P)) z =
      ∏ P' ∈ s, eval ((Place.ramificationIdx F P' : ℤ) • WeilDivisor.ofPoint P') z := by
    rw [conorm_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum]
    change eval (∑ P' ∈ s, (Place.ramificationIdx F P' : ℤ) • WeilDivisor.ofPoint P') z = _
    induction s using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ ih => rw [Finset.sum_cons, eval_add, ih, Finset.prod_cons]
  rw [hLHS_sum, eval_ofPoint, Place.normResidueOrOne_of_ord_eq_zero hzN]; ext
  rw [Units.coe_prod, Place.coe_normResidue, hres_RHS, norm_quotient_mk_eq_prod_primesOver
      𝔭.ne_bot b, map_prod, Finset.prod_congr rfl fun _ _ ↦ map_pow _ _ _, map_prod,
    ← Finset.prod_coe_sort s]
  refine Fintype.prod_equiv ((Equiv.subtypeEquivRight hs).trans eqv) _ _ fun P' ↦ ?_
  have hP'res := (hs P'.1).mp P'.2; have hz0 := hzP' P'.1 ((Set.Finite.mem_toFinset _).mp P'.2)
  rw [eval_zsmul, eval_ofPoint, zpow_natCast, Units.val_pow_eq_pow_val,
    Place.normResidueOrOne_of_ord_eq_zero hz0, Place.coe_normResidue, map_pow]
  let Qsub := eqv ⟨P'.1, hP'res⟩
  have hSint := Place.algebraMap_mem_integers_of_restrict_eq_ofPrime (S := B) k F 𝔭 hP'res
  have hQ_eq : Qsub.1 = (P'.1.center hSint).asIdeal :=
    Place.restrictOfPrimeEquivPrimesOver_apply_coe
      (k' := k) (F' := F') (S := B) k F 𝔭 ⟨P'.1, hP'res⟩
  rw [Place.ramificationIdx_eq_ramificationIdx_center (R := A) k F P'.1 hSint]
  refine congrArg₂ (· ^ ·) ?_ (congrArg (fun I : Ideal B ↦ I.ramificationIdx A) hQ_eq.symm)
  let _ : Qsub.1.IsPrime := Qsub.2.1; let _ : Qsub.1.LiesOver 𝔭.asIdeal := Qsub.2.2
  let _ : Qsub.1.IsMaximal := Qsub.2.1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot _)
  have : IsScalarTower k A B := .of_algebraMap_eq fun c ↦
    Subtype.ext (IsScalarTower.algebraMap_apply k A F' c)
  let eP' := (Ideal.quotientEquivAlgOfEq k hQ_eq).trans (P'.1.quotientAlgEquivResidueField hSint)
  have hres : (P'.1.residueUnit z hz0 : P'.1.ResidueField) = eP' (Ideal.Quotient.mk Qsub.1 b) := by
    simp only [eP', AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
      Place.quotientAlgEquivResidueField_mk, Place.coe_residueUnit, Place.residueHom_apply]; rfl
  rw [hres, Algebra.norm_eq_of_algEquiv eP',
    Algebra.norm_eq_of_algEquiv (P.quotientAlgEquivResidueField hR)]
  have := P.finiteDimensional_residueField hF; have := P'.1.finiteDimensional_residueField hF'
  have := (P.quotientAlgEquivResidueField hR).symm.toLinearEquiv.finiteDimensional
  have := eP'.symm.toLinearEquiv.finiteDimensional
  let _ : Field (A ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field (B ⧸ Qsub.1) := Ideal.Quotient.field Qsub.1
  have : IsScalarTower k (A ⧸ 𝔭.asIdeal) (B ⧸ Qsub.1) := .of_algebraMap_eq fun c ↦ by
    change Ideal.Quotient.mk Qsub.1 (algebraMap k B c) = _
    rw [IsScalarTower.algebraMap_apply k A B, IsScalarTower.algebraMap_apply k A (A ⧸ 𝔭.asIdeal),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_mk_of_liesOver]
  have := FiniteDimensional.right k (A ⧸ 𝔭.asIdeal) (B ⧸ Qsub.1)
  exact (Algebra.norm_norm (R := k) (S := A ⧸ 𝔭.asIdeal) (a := Ideal.Quotient.mk Qsub.1 b)).symm
end LocalSeparable
end SeparableHelpers
end Divisor
section FiniteExtensionNormExplicit
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'} [Field k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
private instance instTowerSeparableClosure : IsScalarTower k (separableClosure F F') F' :=
  .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k F F',
      IsScalarTower.algebraMap_apply k F (separableClosure F F'),
      ← IsScalarTower.algebraMap_apply F (separableClosure F F') F']

private theorem norm_principal_of_ord_norm
    (hord : ∀ (P : Place k F) (z : F'ˣ), P.ord (Algebra.norm F (z : F')) =
      ∑ P' ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset,
        (Place.relativeDegree k F P' : ℤ) * P'.ord (z : F'))
    (hF : IsFunctionField k F) (hF' : IsFunctionField k F') (z : F'ˣ) :
    Divisor.norm F (Divisor.principal hF' z) = Divisor.principal hF (Algebra.normUnits F z) :=
  WeilDivisor.ext fun P ↦ by
    rw [Divisor.coeff_norm_eq_sum_fibre, Divisor.coeff_principal, Algebra.coe_normUnits, hord P z]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Divisor.coeff_principal]
variable (F)
namespace Divisor
/-- **Norm of a principal divisor**: `norm F (principal hF' z) = principal hF (normUnits F z)`. -/
theorem norm_principal (hF : IsFunctionField k F) (hF' : IsFunctionField k F') (z : F'ˣ) :
    norm F (principal hF' z) = principal hF (Algebra.normUnits F z) := by
  let E := separableClosure F F'
  have := separableClosure.isSeparable F F'; have := separableClosure.isPurelyInseparable F F'
  have := FiniteDimensional.left F E F'; have := FiniteDimensional.right F E F'
  have hE : IsFunctionField k E := hF.finite_extension
  rw [← norm_norm (F := F) (F' := E) (principal hF' z),
    norm_principal_of_ord_norm (ord_norm_of_isPurelyInseparable hE) hE hF' z,
    norm_principal_of_ord_norm ord_norm_of_isSeparable hF hE (Algebra.normUnits E z)]
  exact congrArg (principal hF) (Units.ext (by simp [Algebra.norm_norm (S := E)]))
end Divisor
namespace Place
/-- **Valuation order of a field norm**: `ord_P(N_{F'/F}(z)) = ∑ f(P' ∣ P) · ord_{P'}(z)`. -/
theorem ord_norm (hF : IsFunctionField k F) (P : Place k F) (z : F'ˣ) :
    P.ord (Algebra.norm F (z : F')) =
      ∑ P' ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset,
        (Place.relativeDegree k F P' : ℤ) * P'.ord (z : F') := by
  have h := congrArg (fun D ↦ D.coeff P) (Divisor.norm_principal F hF hF.finite_extension z)
  rw [Divisor.coeff_norm_eq_sum_fibre, Divisor.coeff_principal, Algebra.coe_normUnits] at h
  rw [← h]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Divisor.coeff_principal]

/-- Unit-valued variant of `Place.ord_norm` for `Algebra.normUnits F z`. -/
theorem ord_normUnits (hF : IsFunctionField k F) (P : Place k F) (z : F'ˣ) :
    P.ord ((Algebra.normUnits F z : Fˣ) : F) =
      ∑ P' ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset,
        (Place.relativeDegree k F P' : ℤ) * P'.ord (z : F') := by
  rw [Algebra.coe_normUnits, ord_norm F hF P z]
end Place
namespace Divisor
/-- `Divisor.norm` carries principal divisors into the principal subgroup. -/
theorem norm_mem_principalSubgroup (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    {D' : Divisor k F'} (hD' : D' ∈ (Place.orderSystem hF').principalSubgroup) :
    norm F D' ∈ (Place.orderSystem hF).principalSubgroup := by
  obtain ⟨z, rfl⟩ := (mem_principalSubgroup_iff hF').mp hD'
  exact (mem_principalSubgroup_iff hF).mpr ⟨Algebra.normUnits F z, (norm_principal F hF hF' z).symm⟩

/-- `Divisor.norm` respects linear equivalence of divisors. -/
theorem linearlyEquivalent_norm (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    {A' B' : Divisor k F'} (h : (Place.orderSystem hF').LinearlyEquivalent A' B') :
    (Place.orderSystem hF).LinearlyEquivalent (norm F A') (norm F B') := by
  rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff] at h ⊢
  rw [← map_sub]; exact norm_mem_principalSubgroup F hF hF' h

/-- **Induced norm homomorphism on divisor class groups** `Cl(F' / k) →+ Cl(F / k)`. -/
noncomputable def normClassGroup (hF : IsFunctionField k F) (hF' : IsFunctionField k F') :
    (Place.orderSystem hF').ClassGroup →+ (Place.orderSystem hF).ClassGroup :=
  WeilDivisor.OrderSystem.ClassGroup.lift (Place.orderSystem hF')
    ((Place.orderSystem hF).divisorClass.comp (norm F)) fun z ↦ by
      rw [AddMonoidHom.coe_comp, Function.comp_apply,
        WeilDivisor.OrderSystem.divisorClass_eq_zero_iff]; exact norm_mem_principalSubgroup F hF hF'
        ((Place.orderSystem hF').principalDivisor_mem_principalSubgroup z)

/-- `normClassGroup` sends the class of `D'` to the class of `norm F D'`. -/
@[simp] theorem normClassGroup_divisorClass (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (D' : Divisor k F') : normClassGroup F hF hF' ((Place.orderSystem hF').divisorClass D') =
      (Place.orderSystem hF).divisorClass (norm F D') :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass _ _ _ D'

/-- Composition of `normClassGroup` and `conormClassGroup` multiplies classes by `[F' : F]`. -/
@[simp] theorem normClassGroup_conormClassGroup (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') (c : (Place.orderSystem hF).ClassGroup) :
    normClassGroup F hF hF' (conormClassGroup k F' hF hF' c) = Module.finrank F F' • c := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [conormClassGroup_divisorClass, normClassGroup_divisorClass, norm_conorm hF, map_zsmul,
    natCast_zsmul]

/-- Bundled identity `normClassGroup ∘ conormClassGroup = [F' : F] • id` on `Cl(F / k)`. -/
theorem normClassGroup_comp_conormClassGroup (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') : (normClassGroup F hF hF').comp (conormClassGroup k F' hF hF') =
      Module.finrank F F' • AddMonoidHom.id (Place.orderSystem hF).ClassGroup := by
  ext c; simp [normClassGroup_conormClassGroup]

/-- `normClassGroup` preserves the degree of every divisor class. -/
@[simp] theorem degreeClass_normClassGroup (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (c' : (Place.orderSystem hF').ClassGroup) :
    degreeClass hF (normClassGroup F hF hF' c') = degreeClass hF' c' := by
  obtain ⟨D', rfl⟩ := (Place.orderSystem hF').divisorClass_surjective c'
  rw [normClassGroup_divisorClass, degreeClass_divisorClass, degreeClass_divisorClass, degree_norm]

/-- **Induced norm homomorphism on degree-zero class groups** `Cl⁰(F' / k) →+ Cl⁰(F / k)`. -/
noncomputable def normDegreeZeroClassGroup (hF : IsFunctionField k F) (hF' : IsFunctionField k F') :
    (degreeClass hF').ker →+ (degreeClass hF).ker where
  toFun c' := ⟨normClassGroup F hF hF' c'.1, by
    rw [AddMonoidHom.mem_ker, degreeClass_normClassGroup]; exact c'.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

/-- `normDegreeZeroClassGroup` agrees with `normClassGroup` on underlying divisor classes. -/
@[simp] theorem coe_normDegreeZeroClassGroup_apply (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') (c' : (degreeClass hF').ker) :
    (normDegreeZeroClassGroup F hF hF' c' : (Place.orderSystem hF).ClassGroup) =
      normClassGroup F hF hF' (c' : (Place.orderSystem hF').ClassGroup) := by
  rw [normDegreeZeroClassGroup]; rfl
end Divisor
namespace Divisor
variable {F}
/-- If `z : F'ˣ` is admissible for `conorm k F' D`, then `normUnits F z` is admissible for `D`. -/
theorem isUnitAtSupport_normUnits_of_conorm (hF : IsFunctionField k F)
    {D : Divisor k F} {z : F'ˣ} (hz : IsUnitAtSupport (conorm k F' D) z) :
    IsUnitAtSupport D (Algebra.normUnits F z) := isUnitAtSupport_iff.mpr fun P hP ↦ by
  rw [Place.ord_normUnits F hF P z]; refine Finset.sum_eq_zero fun P' hP' ↦ ?_
  have hP'res : P'.restrict k F = P := (Set.Finite.mem_toFinset _).mp hP'
  rw [isUnitAtSupport_iff.mp hz P' ((mem_support_conorm_iff k F').mpr (hP'res.symm ▸ hP)), mul_zero]

/-- **Conorm-evaluation adjointness**: `z(Con_{F'/F}(D)) = (N_{F'/F}(z))(D)` in `kˣ`. -/
theorem eval_conorm (hF : IsFunctionField k F) {D : Divisor k F} {z : F'ˣ}
    (hz : IsUnitAtSupport (conorm k F' D) z) :
    eval (conorm k F' D) z = eval D (Algebra.normUnits F z) := by
  classical
  let E := separableClosure F F'
  have := separableClosure.isSeparable F F'; have := separableClosure.isPurelyInseparable F F'
  have := FiniteDimensional.left F E F'; have := FiniteDimensional.right F E F'
  have hE : IsFunctionField k E := hF.finite_extension
  have hconorm_eq : conorm k F' D = conorm k F' (conorm k E D) := (conorm_conorm k k E F' D).symm
  have hzE := isUnitAtSupport_normUnits_of_conorm hE (hconorm_eq ▸ hz)
  have hsep (s : Finset (Place k F))
      (hs : ∀ P ∈ s, IsUnitAtSupport (conorm k E (WeilDivisor.ofPoint P)) (Algebra.normUnits E z)) :
      eval (conorm k E (∑ P ∈ s, D.coeff P • WeilDivisor.ofPoint P)) (Algebra.normUnits E z) =
        eval (∑ P ∈ s, D.coeff P • WeilDivisor.ofPoint P)
          (Algebra.normUnits F (Algebra.normUnits E z)) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons P t _ ih => rw [Finset.sum_cons, map_add, eval_add, eval_add, map_zsmul, eval_zsmul,
        eval_zsmul, eval_conorm_ofPoint_of_isSeparable hF P _ (hs P (Finset.mem_cons_self P t)),
        ih (fun Q hQ ↦ hs Q (Finset.mem_cons_of_mem hQ))]
  have heval_sep : eval (conorm k E D) (Algebra.normUnits E z) =
      eval D (Algebra.normUnits F (Algebra.normUnits E z)) := by
    conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D]
    conv_rhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D]
    refine hsep D.support fun P hP ↦ isUnitAtSupport_iff.mpr fun P' hP' ↦ ?_
    rw [mem_support_conorm_iff, WeilDivisor.support_ofPoint, Finset.mem_singleton] at hP'
    exact isUnitAtSupport_iff.mp hzE P' ((mem_support_conorm_iff k E).mpr (hP' ▸ hP))
  rw [hconorm_eq, eval_conorm_of_isPurelyInseparable hE (conorm k E D) z, heval_sep]
  exact congrArg (eval D) (Units.ext (by simp [Algebra.norm_norm (S := E)]))
end Divisor
end FiniteExtensionNormExplicit

namespace Divisor
section WeilReciprocity
/-- Reindexing a divisor and mapping a function along `e : F ≃ₐ[k] F'` preserves `eval`. -/
@[simp↓] theorem eval_domCongr_mapEquiv {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') (D : Divisor k F) (f : Fˣ) :
    eval (Finsupp.domCongr (Place.mapEquiv e) D) (Units.map (e : F →* F') f) = eval D f := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, eval_add, eval_add, h₁, h₂]
  | single P n => rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, WeilDivisor.domCongr_ofPoint,
      Place.mapEquiv_apply, eval_zsmul, eval_zsmul, eval_ofPoint, eval_ofPoint,
      Place.normResidueOrOne_map]

/-- Reindexing `principal hF z` along `Place.mapEquiv e` gives `principal hF' (e z)`. -/
theorem domCongr_mapEquiv_principal {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') (z : Fˣ) : Finsupp.domCongr (Place.mapEquiv e) (principal hF z) =
      principal hF' (Units.map (e : F →* F') z) := by
  rw [Place.mapEquiv_eq_equivOfRingEquiv, domCongr_equivOfRingEquiv_principal]
  exact congrArg _ (Units.ext rfl)

private theorem eval_principal_comm_of_algEquiv_ratFunc {k F : Type*} [Field k] [Field F]
    [Algebra k F] (e : RatFunc k ≃ₐ[k] F) (hF : IsFunctionField k F) {f g : Fˣ}
    (h : Disjoint (principal hF f).support (principal hF g).support) :
    eval (principal hF g) f = eval (principal hF f) g := by
  let f₀ : (RatFunc k)ˣ := Units.map (e.symm : F →* RatFunc k) f
  let g₀ : (RatFunc k)ˣ := Units.map (e.symm : F →* RatFunc k) g
  have hf₀ : Units.map (e : RatFunc k →* F) f₀ = f := by ext; simp [f₀]
  have hg₀ : Units.map (e : RatFunc k →* F) g₀ = g := by ext; simp [g₀]
  have hmem (u₀ : (RatFunc k)ˣ) (u : Fˣ) (hu : Units.map (e : RatFunc k →* F) u₀ = u) {P}
      (hPu : P ∈ (principal (IsFunctionField.ratFunc k) u₀).support) :
      Place.mapEquiv e P ∈ (principal hF u).support := by
    rw [← hu, ← domCongr_mapEquiv_principal e (IsFunctionField.ratFunc k) hF u₀,
      Finsupp.mem_support_iff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      Equiv.symm_apply_apply]; exact Finsupp.mem_support_iff.mp hPu
  rw [← hf₀, ← hg₀, ← domCongr_mapEquiv_principal e (IsFunctionField.ratFunc k) hF g₀,
    ← domCongr_mapEquiv_principal e (IsFunctionField.ratFunc k) hF f₀, eval_domCongr_mapEquiv,
    eval_domCongr_mapEquiv, eval_principal_comm_ratFunc (Finset.disjoint_left.mpr fun P hPf hPg ↦
      Finset.disjoint_left.mp h (hmem f₀ f hf₀ hPf) (hmem g₀ g hg₀ hPg))]

private lemma conorm_principal_adjoinSimple {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {u : Fˣ} (htr : Transcendental k (u : F)) :
    let _ := hF.finiteDimensional_adjoin htr
    ∃ u₀ : k⟮(u : F)⟯ˣ,
      Units.map (algebraMap k⟮(u : F)⟯ F : k⟮(u : F)⟯ →* F) u₀ = u ∧
      conorm k F (principal htr.isFunctionField_adjoin u₀) = principal hF u := by
  intro
  let u₀ : k⟮(u : F)⟯ˣ := Units.mk0 (AdjoinSimple.gen k (u : F)) fun h0 ↦
    u.ne_zero (by simpa using congrArg (algebraMap k⟮(u : F)⟯ F) h0)
  have hu₀ : Units.map (algebraMap k⟮(u : F)⟯ F : k⟮(u : F)⟯ →* F) u₀ = u :=
    Units.ext (AdjoinSimple.algebraMap_gen k (u : F))
  exact ⟨u₀, hu₀, (conorm_principal k F htr.isFunctionField_adjoin hF u₀).trans (congrArg _ hu₀)⟩

/-- Evaluating any `g : Fˣ` algebraic over `k` on `principal hF f` yields `1 : kˣ`. -/
theorem eval_principal_eq_one_of_isAlgebraic {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (f : Fˣ) {g : Fˣ} (hg : IsAlgebraic k (g : F)) :
    eval (principal hF f) g = 1 := by
  by_cases hf : IsAlgebraic k (f : F)
  · rw [principal_eq_zero_of_isAlgebraic hF hf, eval_zero]
  · have htr : Transcendental k (f : F) := hf
    have hF₀ := htr.isFunctionField_adjoin; have := hF.finiteDimensional_adjoin htr
    obtain ⟨f₀, -, hf₀⟩ := conorm_principal_adjoinSimple hF htr
    have hNg : principal hF₀ (Algebra.normUnits k⟮(f : F)⟯ g) = 0 := by
      rw [← norm_principal k⟮(f : F)⟯ hF₀ hF g, principal_eq_zero_of_isAlgebraic hF hg, map_zero]
    rw [← hf₀, eval_conorm hF₀ (isUnitAtSupport_iff.mpr fun P _ ↦ P.ord_eq_zero_of_isAlgebraic hg),
      ← eval_principal_comm_of_algEquiv_ratFunc (RatFunc.algEquivOfTranscendental (f : F) htr) hF₀
        (by rw [hNg, Finsupp.support_zero]; exact Finset.disjoint_empty_right _), hNg, eval_zero]

/-- **Global Weil reciprocity**: on any algebraic function field of one variable `F / k`, for all
`f, g : Fˣ` whose principal divisors have disjoint supports, `f(div g) = g(div f)` in `kˣ`. -/
theorem eval_principal_comm {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {f g : Fˣ}
    (h : Disjoint (principal hF f).support (principal hF g).support) :
    eval (principal hF g) f = eval (principal hF f) g := by
  by_cases hg : IsAlgebraic k (g : F)
  · rw [principal_eq_zero_of_isAlgebraic hF hg, eval_zero,
      eval_principal_eq_one_of_isAlgebraic hF f hg]
  · have htr : Transcendental k (g : F) := hg
    have hF₀ := htr.isFunctionField_adjoin; have := hF.finiteDimensional_adjoin htr
    obtain ⟨g₀, hg₀_map, hconorm_g⟩ := conorm_principal_adjoinSimple hF htr
    have hf_adm : IsUnitAtSupport (conorm k F (principal hF₀ g₀)) f := by
      rw [hconorm_g, isUnitAtSupport_iff]; intro P hPg; by_contra hPf0
      exact Finset.disjoint_left.mp h ((mem_support_principal_iff hF).mpr hPf0) hPg
    have hNf_adm := isUnitAtSupport_normUnits_of_conorm hF₀ hf_adm
    have hdisj₀ : Disjoint (principal hF₀ (Algebra.normUnits k⟮(g : F)⟯ f)).support
        (principal hF₀ g₀).support := Finset.disjoint_left.mpr fun P₀ hPf₀ hPg₀ ↦
      (mem_support_principal_iff hF₀).mp hPf₀ (isUnitAtSupport_iff.mp hNf_adm P₀ hPg₀)
    rw [← hconorm_g, eval_conorm hF₀ hf_adm, eval_principal_comm_of_algEquiv_ratFunc
        (RatFunc.algEquivOfTranscendental (g : F) htr) hF₀ hdisj₀,
      ← norm_principal k⟮(g : F)⟯ hF₀ hF f, ← eval_unitsMap_algebraMap hF₀ (principal hF f) g₀,
      hg₀_map]
end WeilReciprocity

section Witness
/-- Concrete non-vacuity witness on the pointless genus-zero conic `x² + y² + 1 = 0` over any
strictly ordered field `K`: `F` is non-rational (`IsEmpty (F ≃ₐ[K] RatFunc K)`), and `f = y`,
`g = (x - 2) / (x - 1)` have nonzero disjointly supported principal divisors with `5 / 2 ∈ Kˣ`. -/
theorem exists_nonrational_conic_weil_reciprocity.{u} (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : ∃ (F : Type u) (instF : Field F) (instAlg : Algebra K F)
      (hF : @IsFunctionField K F _ instF instAlg), @IsEmpty (F ≃ₐ[K] RatFunc K) ∧ ∃ f g : Fˣ,
        @principal K F _ instF instAlg hF f ≠ 0 ∧ @principal K F _ instF instAlg hF g ≠ 0 ∧
        Disjoint (@principal K F _ instF instAlg hF f).support
          (@principal K F _ instF instAlg hF g).support ∧
        @eval K F _ instF instAlg (@principal K F _ instF instAlg hF g) f =
          Units.mk0 (5 / 2 : K) (by norm_num) ∧
        @eval K F _ instF instAlg (@principal K F _ instF instAlg hF f) g =
          Units.mk0 (5 / 2 : K) (by norm_num) := by
  let p : (RatFunc K)[X] := X ^ 2 - C (-(RatFunc.X ^ 2 + 1) : RatFunc K)
  have hp : Irreducible p := _root_.irreducible_X_pow_sub_C_of_prime Nat.prime_two fun r hr ↦ by
    have hirr := Polynomial.irreducible_X_sq_add_one K
    have hord := congrArg (Place.adicOfIrreducible hirr).ord (show r ^ 2 =
      -(algebraMap K[X] (RatFunc K) (X ^ 2 + 1)) by
        simpa only [map_add, map_pow, map_one, RatFunc.algebraMap_X] using hr)
    rw [Place.ord_pow, Place.ord_neg,
      Place.ord_adicOfIrreducible_algebraMap_irreducible hirr hirr] at hord
    simp [Associated.rfl] at hord; omega
  let _ : Fact (Irreducible p) := ⟨hp⟩; let F := AdjoinRoot p; let y : F := AdjoinRoot.root p
  have hy_rel : algebraMap (RatFunc K) F RatFunc.X ^ 2 + y ^ 2 + 1 = 0 := by
    have h0 := AdjoinRoot.eval₂_root p; rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h0
    change y ^ 2 - algebraMap (RatFunc K) F _ = 0 at h0
    rw [map_neg, map_add, map_pow, map_one] at h0; linear_combination h0
  have hF := isFunctionField_of_sq_add_sq_add_one_eq_zero
    (IntermediateField.adjoin_root_eq_top p) hy_rel
  have : FiniteDimensional (RatFunc K) F :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hp.ne_zero).basis
  have hnorm_y : Algebra.norm (RatFunc K) y = RatFunc.X ^ 2 + 1 := by
    have h := AdjoinRoot.norm_algebraMap_sub_root (monic_X_pow_sub_C _ two_ne_zero : p.Monic) 0
    have hn1 : Algebra.norm (RatFunc K) (-1 : F) = 1 := by
      rw [show (-1 : F) = algebraMap (RatFunc K) F (-1) by simp, Algebra.norm_algebraMap,
        (AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
        natDegree_X_pow_sub_C (n := 2)]; norm_num
    rw [map_zero, zero_sub, show -AdjoinRoot.root p = (-1 : F) * y by change -y = _; ring,
      map_mul, hn1, one_mul] at h; simpa [p] using h
  let f : Fˣ := Units.mk0 y fun h0 ↦ RatFunc.algebraMap_ne_zero
    (Polynomial.irreducible_X_sq_add_one K).ne_zero
    (by simpa [h0, RatFunc.algebraMap_X] using hnorm_y.symm)
  let g₀ : (RatFunc K)ˣ := Units.mk0 (algebraMap K[X] (RatFunc K) (X - C 2))
      (RatFunc.algebraMap_ne_zero (irreducible_X_sub_C 2).ne_zero) /
    Units.mk0 (algebraMap K[X] (RatFunc K) (X - C 1))
      (RatFunc.algebraMap_ne_zero (irreducible_X_sub_C 1).ne_zero)
  let g : Fˣ := Units.map (algebraMap (RatFunc K) F : RatFunc K →* F) g₀
  have hF₀ := IsFunctionField.ratFunc K; have hdiv_g₀ : principal hF₀ g₀ =
      WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C 2)) -
      WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C 1)) := by
    rw [principal_div, principal_irreducible (irreducible_X_sub_C 2),
      principal_irreducible (irreducible_X_sub_C 1), natDegree_X_sub_C, natDegree_X_sub_C]; abel
  have hNf : Algebra.normUnits (RatFunc K) f = Units.mk0 (algebraMap K[X] (RatFunc K) (X ^ 2 + 1))
      (RatFunc.algebraMap_ne_zero (Polynomial.irreducible_X_sq_add_one K).ne_zero) := by
    ext; rw [Algebra.coe_normUnits, Units.val_mk0, Units.val_mk0, hnorm_y]
    simp [RatFunc.algebraMap_X]
  have hf_adm : IsUnitAtSupport (conorm K F (principal hF₀ g₀)) f := by
    rw [isUnitAtSupport_iff]; intro P' hP'; rw [mem_support_conorm_iff, hdiv_g₀] at hP'
    obtain ⟨c, hc⟩ : ∃ c : K, P'.restrict K (RatFunc K) =
        Place.adicOfIrreducible (irreducible_X_sub_C c) := by
      by_contra! hne; rw [WeilDivisor.mem_support_iff, WeilDivisor.coeff_sub,
        WeilDivisor.coeff_ofPoint_of_ne (hne 2), WeilDivisor.coeff_ofPoint_of_ne (hne 1),
        sub_zero] at hP'; exact hP' rfl
    have hN0 : (P'.restrict K (RatFunc K)).ord ((Algebra.normUnits (RatFunc K) f).1) = 0 := by
      rw [hc, hNf, Units.val_mk0, Place.ord_adicOfIrreducible_algebraMap_irreducible _
        (Polynomial.irreducible_X_sq_add_one K)]
      have hnot : ¬ Associated (X - C c) (X ^ 2 + 1) := fun ha ↦ by
        have hd := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha)
        rw [natDegree_X_sub_C, ← C_1, natDegree_X_pow_add_C] at hd; omega
      simp [hnot]
    have h2ord := congrArg P'.ord (show (f : F) ^ 2 = -(algebraMap (RatFunc K) F
        ((Algebra.normUnits (RatFunc K) f).1)) by
      rw [Algebra.coe_normUnits]; change y ^ 2 = -(algebraMap (RatFunc K) F (Algebra.norm _ y))
      rw [hnorm_y, map_add, map_pow, map_one]; linear_combination hy_rel)
    rw [P'.ord_pow, P'.ord_neg, Place.ord_algebraMap_restrict K (RatFunc K) P', hN0,
      mul_zero] at h2ord; omega
  have hdisj : Disjoint (principal hF f).support (principal hF g).support :=
    conorm_principal K F hF₀ hF g₀ ▸ Finset.disjoint_left.mpr fun P' hPf hPg ↦
      (mem_support_principal_iff hF).mp hPf (isUnitAtSupport_iff.mp hf_adm P' hPg)
  have hloc_c (c : K) : ((Place.adicOfIrreducible (irreducible_X_sub_C c)).normResidueOrOne
      (Algebra.normUnits (RatFunc K) f) : K) = c ^ 2 + 1 := by
    rw [hNf, Place.coe_normResidueOrOne_adicOfIrreducible (irreducible_X_sub_C c) (monic_X_sub_C c)
      (by rw [Units.val_mk0, RatFunc.num_algebraMap, dvd_iff_isRoot]; simp; nlinarith [sq_nonneg c])
      (by rw [Units.val_mk0, RatFunc.denom_algebraMap, dvd_iff_isRoot]; simp),
      Units.val_mk0, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_X_sub_C,
      resultant_X_sub_C_left (X ^ 2 + 1) _ c le_rfl, natDegree_one, resultant_one_right]; simp
  have heval_fg : eval (principal hF g) f = Units.mk0 (5 / 2 : K) (by norm_num) := by
    rw [← conorm_principal K F hF₀ hF g₀, eval_conorm hF₀ hf_adm, hdiv_g₀, eval_sub,
      eval_ofPoint, eval_ofPoint]
    ext; rw [Units.val_div_eq_div_val, Units.val_mk0, hloc_c 2, hloc_c 1]; norm_num
  have hne1 : Units.mk0 (5 / 2 : K) (by norm_num) ≠ 1 :=
    fun h ↦ by have h' := congrArg Units.val h; norm_num at h'
  exact ⟨F, inferInstance, inferInstance, hF, isEmpty_algEquiv_ratFunc_of_sq_add_sq_add_one_eq_zero
      (fun a b h ↦ by nlinarith [sq_nonneg a, sq_nonneg b]) hy_rel, f, g,
    fun h0 ↦ hne1 (by rw [← (eval_principal_comm hF hdisj).symm.trans heval_fg, h0, eval_zero]),
    fun h0 ↦ hne1 (by rw [← heval_fg, h0, eval_zero]),
    hdisj, heval_fg, (eval_principal_comm hF hdisj).symm.trans heval_fg⟩
end Witness
end Divisor
end TauCeti
