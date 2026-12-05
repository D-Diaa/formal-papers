module

public import PaperLib.GroupTheory.Presentation.Tietze.Equivalence
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.KnotTheory.BraidWord.PDCode
public import TauCeti.KnotTheory.Burau.Normalization
public import TauCeti.KnotTheory.PDCode.Alexander.Equivalence
public import TauCeti.KnotTheory.PDCode.Trefoil

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Symmetric
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Presentation.Tietze
import TauCeti.GroupTheory.PresentedGroup
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import TauCeti.GroupTheory.SpecificGroups.Braid.Word
import TauCeti.KnotTheory.Alexander
import TauCeti.KnotTheory.BraidWord.Alexander.Basic
import TauCeti.KnotTheory.BraidWord.Alexander.Ideal
import TauCeti.KnotTheory.Burau.Alexander
import TauCeti.KnotTheory.Burau.Basic
import TauCeti.KnotTheory.Burau.Skein
import TauCeti.KnotTheory.Markov.Skein
import TauCeti.KnotTheory.PDCode.Alexander.Trefoil
import TauCeti.RingTheory.FittingIdeal.Basic
import TauCeti.RingTheory.FittingIdeal.Determinant
import all TauCeti.KnotTheory.Markov.Basic

/-!
# Fox Free Differential Calculus, Alexander Modules, and Torres–Seifert Reciprocity

This module develops Fox free differential calculus over the integral group ring of a free group
without decidable-equality assumptions on the generator alphabet, the Blanchfield–Fox
augmentation-ideal presentation, the Alexander module and elementary Fitting ideals of finite group
presentations, compatible finite Tietze and Reidemeister invariance, the Wirtinger presentation of
an oriented PD-code, and Torres–Seifert symmetry and unit evaluation of the Alexander polynomial for
Seifert matrices, closed-braid knots, and oriented link reversals, using standard Lean axioms.

## Main declarations

- `foxGroupDeriv`, `foxFreeDerivative`, `foxFreeDerivative_mul`, `foxGroupDeriv_lift`,
  `foxFreeDerivative_lift`, `foxFreeDerivative_uniqueAugmentation_leibniz`: semidirect-product
  Fox free derivatives, twisted Leibniz rule, chain rule, and uniqueness.
- `augIdeal`, `foxFreeDerivativeAugLinear`, `fundamentalFormula`, `augIdealFreeEquiv`,
  `blanchfieldFox_fundamentalFormula_augIdeal`: Blanchfield–Fox freeness of the augmentation ideal.
- `laurentAbelianization`, `foxJacobianLaurent`, `FoxAlexanderModule`,
  `foxAlexanderFittingIdeal`, `PresentedAlexanderModule`, `foxAlexanderModuleEquivPresented`:
  abelianized Fox Jacobian and presentation modules.
- `CompatibleTietzeEquiv`, `CompatibleTietzeEquiv.nonempty_alexanderModuleEquiv`,
  `wirtingerRelator`, `wirtingerAlexanderModuleEquiv`,
  `alexanderIdeal_elementaryFitting_invariance`: Tietze, Wirtinger, and Reidemeister invariance
  of elementary ideals.
- `alexanderWeight_reverse`, `elementaryIdeal_reverse`, `normalizedBurauAlexander_invert`,
  `normalizedBurauAlexander_one`, `alexanderPoly_symmetric_evalOne_pmOne`: orientation-reversal
  conjugation, closed-braid Conway–Alexander reciprocity, and Torres–Seifert normalization.
-/

public section

noncomputable section

universe u

open LaurentPolynomial
open scoped Matrix

namespace KnotTheory.ZeckendorfTaitFox

/-! ## Section 1: Fox Free Differential Calculus and the Augmentation Ideal -/

@[ext] private structure FoxSemidirect (α : Type*) where
  val : MonoidAlgebra ℤ (FreeGroup α)
  word : FreeGroup α

private instance instOneFoxSemidirect (α : Type*) : One (FoxSemidirect α) := ⟨⟨0, 1⟩⟩

private instance instMulFoxSemidirect (α : Type*) : Mul (FoxSemidirect α) :=
  ⟨fun p q ↦ ⟨p.val + MonoidAlgebra.single p.word 1 * q.val, p.word * q.word⟩⟩

private instance instInvFoxSemidirect (α : Type*) : Inv (FoxSemidirect α) :=
  ⟨fun p ↦ ⟨-(MonoidAlgebra.single p.word⁻¹ 1 * p.val), p.word⁻¹⟩⟩

@[simp] private theorem FoxSemidirect.one_val {α : Type*} : (1 : FoxSemidirect α).val = 0 := rfl

@[simp] private theorem FoxSemidirect.one_word {α : Type*} : (1 : FoxSemidirect α).word = 1 := rfl

@[simp] private theorem FoxSemidirect.mul_val {α : Type*} (p q : FoxSemidirect α) :
    (p * q).val = p.val + MonoidAlgebra.single p.word 1 * q.val := rfl

@[simp] private theorem FoxSemidirect.mul_word {α : Type*} (p q : FoxSemidirect α) :
    (p * q).word = p.word * q.word := rfl

@[simp] private theorem FoxSemidirect.inv_val {α : Type*} (p : FoxSemidirect α) :
    p⁻¹.val = -(MonoidAlgebra.single p.word⁻¹ 1 * p.val) := rfl

@[simp] private theorem FoxSemidirect.inv_word {α : Type*} (p : FoxSemidirect α) :
    p⁻¹.word = p.word⁻¹ := rfl

private instance instGroupFoxSemidirect (α : Type*) : Group (FoxSemidirect α) where
  mul_assoc a b c := by ext <;> simp [mul_add, add_assoc, mul_assoc]
  one_mul a := by ext <;> simp [← MonoidAlgebra.one_def]
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

private def foxSemidirectLift {α : Type*} (i : α) : FreeGroup α →* FoxSemidirect α :=
  FreeGroup.lift fun j ↦ ⟨by classical exact if j = i then 1 else 0, FreeGroup.of j⟩

private theorem foxSemidirectLift_word {α : Type*} (i : α) (x : FreeGroup α) :
    (foxSemidirectLift i x).word = x :=
  DFunLike.congr_fun (FreeGroup.ext_hom
    ((MonoidHom.mk' FoxSemidirect.word fun _ _ ↦ rfl).comp (foxSemidirectLift i))
    (MonoidHom.id (FreeGroup α)) fun a ↦ by simp [foxSemidirectLift]) x

/-- The group-level Fox free derivative `∂/∂x_i : FreeGroup α → ℤ[FreeGroup α]`. -/
def foxGroupDeriv {α : Type*} (i : α) (x : FreeGroup α) : MonoidAlgebra ℤ (FreeGroup α) :=
  (foxSemidirectLift i x).val

/-- Generator evaluation for `foxGroupDeriv` with `[DecidableEq α]`. -/
@[simp] theorem foxGroupDeriv_of {α : Type*} [DecidableEq α] (i j : α) :
    foxGroupDeriv i (FreeGroup.of j) = if j = i then 1 else 0 := by
  simp only [foxGroupDeriv, foxSemidirectLift, FreeGroup.lift_apply_of]; split_ifs <;> rfl

/-- Diagonal generator evaluation `foxGroupDeriv i (FreeGroup.of i) = 1`. -/
@[simp] theorem foxGroupDeriv_of_self {α : Type*} (i : α) :
    foxGroupDeriv i (FreeGroup.of i) = 1 := by classical simp [foxGroupDeriv_of]

/-- Off-diagonal generator evaluation `foxGroupDeriv i (FreeGroup.of j) = 0` for `j ≠ i`. -/
theorem foxGroupDeriv_of_ne {α : Type*} {i j : α} (h : j ≠ i) :
    foxGroupDeriv i (FreeGroup.of j) = 0 := by classical simp [foxGroupDeriv_of, h]

/-- Identity evaluation `foxGroupDeriv i 1 = 0`. -/
@[simp] theorem foxGroupDeriv_one {α : Type*} (i : α) :
    foxGroupDeriv i (1 : FreeGroup α) = 0 := by rw [foxGroupDeriv, map_one]; rfl

/-- Product `1`-cocycle rule for `foxGroupDeriv`. -/
@[simp] theorem foxGroupDeriv_mul {α : Type*} (i : α) (x y : FreeGroup α) :
    foxGroupDeriv i (x * y) = foxGroupDeriv i x + MonoidAlgebra.single x 1 * foxGroupDeriv i y := by
  simp [foxGroupDeriv, foxSemidirectLift_word]

/-- Inverse evaluation rule for `foxGroupDeriv`. -/
@[simp] theorem foxGroupDeriv_inv {α : Type*} (i : α) (x : FreeGroup α) :
    foxGroupDeriv i x⁻¹ = -(MonoidAlgebra.single x⁻¹ 1 * foxGroupDeriv i x) := by
  simp [foxGroupDeriv, foxSemidirectLift_word]

private theorem exists_finset_foxGroupDeriv_eq_zero {α : Type*} (w : FreeGroup α) :
    ∃ S : Finset α, ∀ j ∉ S, foxGroupDeriv j w = 0 := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, fun j _ ↦ foxGroupDeriv_one j⟩
  | of a => exact ⟨{a}, fun j hj ↦ foxGroupDeriv_of_ne (Finset.notMem_singleton.mp hj).symm⟩
  | inv_of a _ => exact ⟨{a}, fun j hj ↦ by
      rw [foxGroupDeriv_inv, foxGroupDeriv_of_ne (Finset.notMem_singleton.mp hj).symm]; simp⟩
  | mul x y hx hy =>
    classical
    obtain ⟨Sx, hSx⟩ := hx; obtain ⟨Sy, hSy⟩ := hy
    exact ⟨Sx ∪ Sy, fun j hj ↦ by
      rw [foxGroupDeriv_mul, hSx j (fun h ↦ hj (Finset.mem_union_left _ h)),
        hSy j (fun h ↦ hj (Finset.mem_union_right _ h)), mul_zero, add_zero]⟩

/-- The `ℤ`-linear Fox free derivative on the integral group ring `ℤ[FreeGroup α]`. -/
def foxFreeDerivative {α : Type*} (i : α) :
    MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α) :=
  (Finsupp.linearCombination ℤ (foxGroupDeriv i)).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

/-- Definitional equation for `foxFreeDerivative`. -/
theorem foxFreeDerivative_def {α : Type*} (i : α) :
    foxFreeDerivative i = (Finsupp.linearCombination ℤ (foxGroupDeriv i)).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap := by rfl

/-- Evaluation of `foxFreeDerivative` on a single monomial `MonoidAlgebra.single x c`. -/
@[simp] theorem foxFreeDerivative_single {α : Type*} (i : α) (x : FreeGroup α) (c : ℤ) :
    foxFreeDerivative i (MonoidAlgebra.single x c) = c • foxGroupDeriv i x := by
  simp [foxFreeDerivative, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]

/-- Identity evaluation `foxFreeDerivative i 1 = 0`. -/
@[simp] theorem foxFreeDerivative_one {α : Type*} (i : α) :
    foxFreeDerivative i (1 : MonoidAlgebra ℤ (FreeGroup α)) = 0 := by
  rw [MonoidAlgebra.one_def, foxFreeDerivative_single, foxGroupDeriv_one, smul_zero]

/-- Inverse evaluation rule for `foxFreeDerivative`. -/
theorem foxFreeDerivative_inv {α : Type*} (i : α) (x : FreeGroup α) :
    foxFreeDerivative i (MonoidAlgebra.single x⁻¹ 1) =
      -(MonoidAlgebra.single x⁻¹ 1 * foxFreeDerivative i (MonoidAlgebra.single x 1)) := by simp

/-- The ring-level twisted Leibniz rule for `foxFreeDerivative`. -/
theorem foxFreeDerivative_mul {α : Type*} (i : α) (u v : MonoidAlgebra ℤ (FreeGroup α)) :
    foxFreeDerivative i (u * v) =
      MonoidAlgebra.augmentation ℤ (FreeGroup α) v • foxFreeDerivative i u +
        u * foxFreeDerivative i v := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hu₁ hu₂ => rw [add_mul, map_add, map_add, smul_add, hu₁, hu₂, add_mul]; abel
  | single x a =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hv₁ hv₂ => rw [mul_add, map_add, map_add, map_add, add_smul, hv₁, hv₂, mul_add]; abel
    | single y b =>
      rw [MonoidAlgebra.single_mul_single, foxFreeDerivative_single, foxGroupDeriv_mul,
        MonoidAlgebra.augmentation_single, foxFreeDerivative_single, foxFreeDerivative_single,
        smul_add, show MonoidAlgebra.single x a = a • MonoidAlgebra.single x (1 : ℤ) from by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm a b]

/-- Chain rule for `foxGroupDeriv` along a group homomorphism `FreeGroup α →* FreeGroup β`. -/
theorem foxGroupDeriv_lift {α β : Type*} [Fintype α] (f : α → FreeGroup β) (j : β)
    (w : FreeGroup α) :
    foxGroupDeriv j (FreeGroup.lift f w) =
      ∑ i : α, MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.lift f) (foxGroupDeriv i w) *
        foxGroupDeriv j (f i) := by
  classical
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a =>
    simp only [FreeGroup.lift_apply_of, foxGroupDeriv_of]
    rw [Finset.sum_eq_single a (fun _ _ hia ↦ by simp [hia.symm]) (by simp)]; simp
  | inv_of a _ =>
    simp only [map_inv, FreeGroup.lift_apply_of, foxGroupDeriv_inv]
    rw [Finset.sum_eq_single a (fun _ _ hia ↦ by simp [hia.symm]) (by simp)]
    simp only [foxGroupDeriv_of, ↓reduceIte, mul_one, map_neg, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, map_inv, FreeGroup.lift_apply_of, neg_mul]
  | mul x y hx hy =>
    simp only [map_mul, foxGroupDeriv_mul, hx, hy, map_add, map_mul,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

/-- Chain rule for `foxFreeDerivative` along a free-group lift. -/
theorem foxFreeDerivative_lift {α β : Type*} [Fintype α] (f : α → FreeGroup β) (j : β)
    (u : MonoidAlgebra ℤ (FreeGroup α)) :
    foxFreeDerivative j (MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.lift f) u) =
      ∑ i : α, MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.lift f) (foxFreeDerivative i u) *
        foxGroupDeriv j (f i) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hu₁ hu₂ => simp only [map_add, hu₁, hu₂, add_mul, Finset.sum_add_distrib]
  | single x c =>
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      foxFreeDerivative_single, foxGroupDeriv_lift, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [foxFreeDerivative_single, map_zsmul, smul_mul_assoc]

/-- **Existence and uniqueness of Fox free derivatives**: `foxFreeDerivative i` is the unique
`ℤ`-linear map on `ℤ[FreeGroup α]` taking Kronecker-delta values on free generators and
satisfying the ring-level twisted Leibniz rule with respect to `MonoidAlgebra.augmentation`. -/
theorem foxFreeDerivative_uniqueAugmentation_leibniz {α : Type*} (i : α)
    (D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α))
    (hof_self : D (MonoidAlgebra.single (FreeGroup.of i) 1) = 1)
    (hof_ne : ∀ j : α, j ≠ i → D (MonoidAlgebra.single (FreeGroup.of j) 1) = 0)
    (hleibniz : ∀ u v, D (u * v) =
      MonoidAlgebra.augmentation ℤ (FreeGroup α) v • D u + u * D v) :
    D = foxFreeDerivative i := by
  have h1 : D (1 : MonoidAlgebra ℤ (FreeGroup α)) = 0 := by
    have h := hleibniz 1 1
    rw [mul_one, map_one (MonoidAlgebra.augmentation ℤ (FreeGroup α)), one_smul, one_mul] at h
    exact add_eq_right.mp h.symm
  have hword (x : FreeGroup α) : D (MonoidAlgebra.single x 1) = foxGroupDeriv i x := by
    induction x using FreeGroup.induction_on with
    | one => rw [← MonoidAlgebra.one_def, h1, foxGroupDeriv_one]
    | of a => by_cases hai : a = i
              · subst hai; rw [hof_self, foxGroupDeriv_of_self]
              · rw [hof_ne a hai, foxGroupDeriv_of_ne hai]
    | inv_of a _ =>
      have h := hleibniz (MonoidAlgebra.single (FreeGroup.of a)⁻¹ 1)
        (MonoidAlgebra.single (FreeGroup.of a) 1)
      rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul, ← MonoidAlgebra.one_def, h1,
        MonoidAlgebra.augmentation_single, one_smul] at h
      by_cases hai : a = i
      · subst hai; rw [hof_self] at h; rw [foxGroupDeriv_inv, foxGroupDeriv_of_self]
        exact eq_neg_of_add_eq_zero_left h.symm
      · rw [hof_ne a hai] at h; rw [foxGroupDeriv_inv, foxGroupDeriv_of_ne hai]; simpa using h.symm
    | mul x y hx hy =>
      have h := hleibniz (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1)
      rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.augmentation_single, one_smul,
        hx, hy] at h; rw [h, foxGroupDeriv_mul]
  refine LinearMap.ext fun u ↦ ?_
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hu₁ hu₂ => simp [hu₁, hu₂]
  | single x c =>
    rw [show MonoidAlgebra.single x c = c • MonoidAlgebra.single x (1 : ℤ) from by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
      map_smul, map_smul, hword x, foxFreeDerivative_single, one_smul]

/-- The augmentation ideal of `ℤ[FreeGroup α]`: the kernel of `MonoidAlgebra.augmentation`. -/
def augIdeal (α : Type*) : Ideal (MonoidAlgebra ℤ (FreeGroup α)) :=
  RingHom.ker (MonoidAlgebra.augmentation ℤ (FreeGroup α))

/-- Definitional equation for `augIdeal`. -/
theorem augIdeal_def (α : Type*) :
    augIdeal α = RingHom.ker (MonoidAlgebra.augmentation ℤ (FreeGroup α)) := by rfl

/-- Membership criterion for `augIdeal α`. -/
@[simp] theorem mem_augIdeal {α : Type*} (u : MonoidAlgebra ℤ (FreeGroup α)) :
    u ∈ augIdeal α ↔ MonoidAlgebra.augmentation ℤ (FreeGroup α) u = 0 := RingHom.mem_ker

/-- On `augIdeal α`, `foxFreeDerivative i` is left `ℤ[FreeGroup α]`-linear. -/
theorem foxFreeDerivative_leftMul_of_mem_augIdeal {α : Type*} (i : α)
    (a : MonoidAlgebra ℤ (FreeGroup α)) {u : MonoidAlgebra ℤ (FreeGroup α)}
    (hu : u ∈ augIdeal α) : foxFreeDerivative i (a * u) = a * foxFreeDerivative i u := by
  rw [foxFreeDerivative_mul, (mem_augIdeal u).1 hu, zero_smul, zero_add]

/-- Restriction of `foxFreeDerivative i` to `augIdeal α` as a left `ℤ[FreeGroup α]`-linear map. -/
def foxFreeDerivativeAugLinear {α : Type*} (i : α) :
    augIdeal α →ₗ[MonoidAlgebra ℤ (FreeGroup α)] MonoidAlgebra ℤ (FreeGroup α) where
  toFun u := foxFreeDerivative i u.1
  map_add' u v := map_add _ u.1 v.1
  map_smul' a u := foxFreeDerivative_leftMul_of_mem_augIdeal i a u.2

/-- Application equation for `foxFreeDerivativeAugLinear`. -/
@[simp] theorem foxFreeDerivativeAugLinear_apply {α : Type*} (i : α) (u : augIdeal α) :
    foxFreeDerivativeAugLinear i u = foxFreeDerivative i u.1 := by rfl

/-- **Fundamental formula of Fox free calculus**: for any finite alphabet `α`, every element
`u ∈ ℤ[FreeGroup α]` satisfies `u - ε(u) • 1 = ∑ i, ∂u/∂x_i * (x_i - 1)`. -/
theorem fundamentalFormula {α : Type*} [Fintype α] (u : MonoidAlgebra ℤ (FreeGroup α)) :
    u - MonoidAlgebra.augmentation ℤ (FreeGroup α) u • (1 : MonoidAlgebra ℤ (FreeGroup α)) =
      ∑ i : α, foxFreeDerivative i u * (MonoidAlgebra.single (FreeGroup.of i) 1 - 1) := by
  classical
  have hword (x : FreeGroup α) : MonoidAlgebra.single x (1 : ℤ) - 1 =
      ∑ i : α, foxGroupDeriv i x * (MonoidAlgebra.single (FreeGroup.of i) 1 - 1) := by
    induction x using FreeGroup.induction_on with
    | one => rw [← MonoidAlgebra.one_def, sub_self]; simp
    | of a => rw [Finset.sum_eq_single a (fun _ _ hia ↦ by simp [hia.symm]) (by simp)]; simp
    | inv_of a _ =>
      rw [Finset.sum_eq_single a (fun _ _ hia ↦ by simp [hia.symm]) (by simp)]
      simp only [foxGroupDeriv_inv, foxGroupDeriv_of, ↓reduceIte, mul_one, neg_mul]
      rw [mul_sub, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
        ← MonoidAlgebra.one_def, mul_one]; abel
    | mul x y hx hy =>
      simp only [foxGroupDeriv_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [← hx, ← hy, mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul]; abel
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hu₁ hu₂ =>
    simp only [map_add, add_smul, add_mul, Finset.sum_add_distrib]; rw [← hu₁, ← hu₂]; abel
  | single x c =>
    simp only [MonoidAlgebra.augmentation_single, foxFreeDerivative_single]
    rw [show MonoidAlgebra.single x c = c • MonoidAlgebra.single x (1 : ℤ) from by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], ← smul_sub, hword x, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_mul_assoc _ _ _).symm

/-- Explicit left `ℤ[FreeGroup α]`-linear isomorphism `(α → ℤ[FreeGroup α]) ≃ₗ augIdeal α`. -/
def augIdealFreeEquiv (α : Type*) [Fintype α] :
    (α → MonoidAlgebra ℤ (FreeGroup α)) ≃ₗ[MonoidAlgebra ℤ (FreeGroup α)] augIdeal α where
  toFun f := ⟨∑ i : α, f i * (MonoidAlgebra.single (FreeGroup.of i) 1 - 1),
    (mem_augIdeal _).2 (by simp)⟩
  map_add' f g := Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
  map_smul' a f := Subtype.ext (by
    change ∑ i : α, (a * f i) * (MonoidAlgebra.single (FreeGroup.of i) 1 - 1) =
      a * ∑ i : α, f i * (MonoidAlgebra.single (FreeGroup.of i) 1 - 1)
    simp only [mul_assoc, Finset.mul_sum])
  invFun u j := foxFreeDerivative j u.1
  left_inv f := by
    ext j; simp only [map_sum]; rw [Finset.sum_eq_single j _ (by simp)]
    · rw [foxFreeDerivative_leftMul_of_mem_augIdeal j (f j) ((mem_augIdeal _).2 (by simp))]; simp
    · intro i _ hij
      rw [foxFreeDerivative_leftMul_of_mem_augIdeal j (f i) ((mem_augIdeal _).2 (by simp))]
      simp [foxGroupDeriv_of_ne hij]
  right_inv u := Subtype.ext (by
    have hu := fundamentalFormula u.1
    rw [(mem_augIdeal u.1).1 u.2, zero_smul, sub_zero] at hu; exact hu.symm)

/-- Forward evaluation of `augIdealFreeEquiv`. -/
@[simp] theorem augIdealFreeEquiv_apply {α : Type*} [Fintype α]
    (f : α → MonoidAlgebra ℤ (FreeGroup α)) :
    (augIdealFreeEquiv α f : MonoidAlgebra ℤ (FreeGroup α)) =
      ∑ i : α, f i * (MonoidAlgebra.single (FreeGroup.of i) 1 - 1) := by rfl

/-- Inverse evaluation of `augIdealFreeEquiv`. -/
@[simp] theorem augIdealFreeEquiv_symm_apply {α : Type*} [Fintype α]
    (u : augIdeal α) (j : α) : (augIdealFreeEquiv α).symm u j = foxFreeDerivative j u.1 := by rfl

/-- **Blanchfield–Fox Augmentation-Ideal Theorem**: on `ℤ[FreeGroup α]` for `[Fintype α]`,
the fundamental formula holds, each Fox derivative `foxFreeDerivative i` is left `ℤ[FreeGroup α]`-
linear on `augIdeal α`, and `augIdeal α` is freely generated by `{x_i - 1}`. -/
theorem blanchfieldFox_fundamentalFormula_augIdeal {α : Type*} [Fintype α] :
    (∀ u : MonoidAlgebra ℤ (FreeGroup α),
      u - MonoidAlgebra.augmentation ℤ (FreeGroup α) u • (1 : MonoidAlgebra ℤ (FreeGroup α)) =
        ∑ i : α, foxFreeDerivative i u * (MonoidAlgebra.single (FreeGroup.of i) 1 - 1)) ∧
    (∀ (i : α) (a : MonoidAlgebra ℤ (FreeGroup α)) {u : MonoidAlgebra ℤ (FreeGroup α)},
      u ∈ augIdeal α → foxFreeDerivative i (a * u) = a * foxFreeDerivative i u) ∧
    Nonempty ((α → MonoidAlgebra ℤ (FreeGroup α)) ≃ₗ[MonoidAlgebra ℤ (FreeGroup α)] augIdeal α) :=
  ⟨fundamentalFormula, fun i a _ hu ↦ foxFreeDerivative_leftMul_of_mem_augIdeal i a hu,
    ⟨augIdealFreeEquiv α⟩⟩

/-! ## Section 2: Fox Jacobian, Wirtinger Presentation, Tietze and Reidemeister Invariance -/

private def freeToLaurent {α : Type*} (ε : FreeGroup α →* Multiplicative ℤ) :
    FreeGroup α →* ℤ[T;T⁻¹] where
  toFun x := T (Multiplicative.toAdd (ε x))
  map_one' := by rw [map_one, toAdd_one, T_zero]
  map_mul' x y := by rw [map_mul, toAdd_mul, T_add]

/-- Ring homomorphism `ℤ[FreeGroup α] →+* ℤ[T;T⁻¹]` induced by a cyclic abelianization `ε`. -/
def laurentAbelianization {α : Type*} (ε : FreeGroup α →* Multiplicative ℤ) :
    MonoidAlgebra ℤ (FreeGroup α) →+* ℤ[T;T⁻¹] :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom ℤ[T;T⁻¹]) (freeToLaurent ε) fun _ _ ↦ Commute.all _ _

/-- Definitional equation for `laurentAbelianization`. -/
theorem laurentAbelianization_def {α : Type*} (ε : FreeGroup α →* Multiplicative ℤ) :
    laurentAbelianization ε =
      MonoidAlgebra.liftNCRingHom (Int.castRingHom ℤ[T;T⁻¹])
        { toFun := fun x ↦ T (Multiplicative.toAdd (ε x))
          map_one' := by rw [map_one, toAdd_one, T_zero]
          map_mul' := fun x y ↦ by rw [map_mul, toAdd_mul, T_add] }
        (fun _ _ ↦ Commute.all _ _) := by rfl

/-- Evaluation of `laurentAbelianization` on a single monomial `MonoidAlgebra.single x c`. -/
@[simp] theorem laurentAbelianization_single {α : Type*} (ε : FreeGroup α →* Multiplicative ℤ)
    (x : FreeGroup α) (c : ℤ) :
    laurentAbelianization ε (MonoidAlgebra.single x c) = C c * T (Multiplicative.toAdd (ε x)) := by
  rw [laurentAbelianization, MonoidAlgebra.liftNCRingHom_single]
  change (c : ℤ[T;T⁻¹]) * T (Multiplicative.toAdd (ε x)) = _
  rw [← map_intCast (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]), Int.cast_id]

/-- Evaluation of `laurentAbelianization` on a basis element `MonoidAlgebra.single x 1`. -/
theorem laurentAbelianization_single_one {α : Type*} (ε : FreeGroup α →* Multiplicative ℤ)
    (x : FreeGroup α) :
    laurentAbelianization ε (MonoidAlgebra.single x 1) = T (Multiplicative.toAdd (ε x)) := by
  rw [laurentAbelianization_single, map_one, one_mul]

/-- Evaluation of `laurentAbelianization` on `MonoidAlgebra.of ℤ (FreeGroup α) x`. -/
@[grind =] theorem laurentAbelianization_of {α : Type*} (ε : FreeGroup α →* Multiplicative ℤ)
    (x : FreeGroup α) :
    laurentAbelianization ε (MonoidAlgebra.of ℤ (FreeGroup α) x) =
      T (Multiplicative.toAdd (ε x)) := by
  rw [MonoidAlgebra.of_apply, laurentAbelianization_single_one]

/-- The abelianized Fox Jacobian matrix over `ℤ[T;T⁻¹]`. -/
def foxJacobianLaurent {α β : Type*} (r : β → FreeGroup α)
    (ε : FreeGroup α →* Multiplicative ℤ) : Matrix β α ℤ[T;T⁻¹] :=
  Matrix.of fun j a ↦ laurentAbelianization ε (foxGroupDeriv a (r j))

/-- Definitional equation for `foxJacobianLaurent`. -/
theorem foxJacobianLaurent_def {α β : Type*} (r : β → FreeGroup α)
    (ε : FreeGroup α →* Multiplicative ℤ) :
    foxJacobianLaurent r ε =
      Matrix.of fun j a ↦ laurentAbelianization ε (foxGroupDeriv a (r j)) := by rfl

/-- Entrywise evaluation of `foxJacobianLaurent`. -/
theorem foxJacobianLaurent_apply {α β : Type*} (r : β → FreeGroup α)
    (ε : FreeGroup α →* Multiplicative ℤ) (j : β) (a : α) :
    foxJacobianLaurent r ε j a = laurentAbelianization ε (foxGroupDeriv a (r j)) := by rfl

/-- The Alexander module of a finite group presentation `(α, r)` with respect to `ε`. -/
abbrev FoxAlexanderModule {α β : Type*} [Fintype β]
    (r : β → FreeGroup α) (ε : FreeGroup α →* Multiplicative ℤ) : Type _ :=
  (α → ℤ[T;T⁻¹]) ⧸ LinearMap.range (foxJacobianLaurent r ε)ᵀ.mulVecLin

/-- The `k`-th elementary Fitting ideal of the Fox Alexander module of `(r, ε)`. -/
def foxAlexanderFittingIdeal {α β : Type*} [Fintype α] [Fintype β]
    (r : β → FreeGroup α) (ε : FreeGroup α →* Multiplicative ℤ) (k : ℕ) : Ideal ℤ[T;T⁻¹] :=
  TauCeti.fittingIdeal ℤ[T;T⁻¹] (FoxAlexanderModule r ε) k

/-- Definitional equation for `foxAlexanderFittingIdeal`. -/
theorem foxAlexanderFittingIdeal_def {α β : Type*} [Fintype α] [Fintype β]
    (r : β → FreeGroup α) (ε : FreeGroup α →* Multiplicative ℤ) (k : ℕ) :
    foxAlexanderFittingIdeal r ε k =
      TauCeti.fittingIdeal ℤ[T;T⁻¹] (FoxAlexanderModule r ε) k := by rfl

/-- The finitely supported vector of abelianized Fox derivatives of a word `x : FreeGroup α`. -/
def foxDerivLaurentVec {α : Type*} (ε : FreeGroup α →* Multiplicative ℤ)
    (x : FreeGroup α) : α →₀ ℤ[T;T⁻¹] :=
  Finsupp.ofSupportFinite (fun i ↦ laurentAbelianization ε (foxGroupDeriv i x)) <| by
    obtain ⟨S, hS⟩ := exists_finset_foxGroupDeriv_eq_zero x
    exact S.finite_toSet.subset fun i hi ↦ by
      by_contra hiS; simp only [Function.mem_support, ne_eq] at hi
      exact hi (by rw [hS i hiS, map_zero])

/-- Unapplied definitional equation for `foxDerivLaurentVec`. -/
theorem foxDerivLaurentVec_def {α : Type*} (ε : FreeGroup α →* Multiplicative ℤ)
    (x : FreeGroup α) :
    (foxDerivLaurentVec ε x : α → ℤ[T;T⁻¹]) =
      fun i ↦ laurentAbelianization ε (foxGroupDeriv i x) := by rfl

/-- Entrywise evaluation of `foxDerivLaurentVec`. -/
@[simp] theorem foxDerivLaurentVec_apply {α : Type*}
    (ε : FreeGroup α →* Multiplicative ℤ) (x : FreeGroup α) (i : α) :
    foxDerivLaurentVec ε x i = laurentAbelianization ε (foxGroupDeriv i x) := by rfl

private theorem foxDerivLaurentVec_of {α : Type*} (ε : FreeGroup α →* Multiplicative ℤ) (a : α) :
    foxDerivLaurentVec ε (FreeGroup.of a) = Finsupp.single a 1 := by
  classical ext b; simp [Finsupp.single_apply]

private theorem foxDerivLaurentVec_one {α : Type*} (ε : FreeGroup α →* Multiplicative ℤ) :
    foxDerivLaurentVec ε (1 : FreeGroup α) = 0 := by ext b; simp

private theorem foxDerivLaurentVec_mul {α : Type*} (ε : FreeGroup α →* Multiplicative ℤ)
    (x y : FreeGroup α) :
    foxDerivLaurentVec ε (x * y) = foxDerivLaurentVec ε x +
      (T (Multiplicative.toAdd (ε x)) : ℤ[T;T⁻¹]) • foxDerivLaurentVec ε y := by
  ext b; simp only [foxDerivLaurentVec_apply, foxGroupDeriv_mul, map_add, map_mul,
    laurentAbelianization_single_one, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

/-- The Alexander module of a general group presentation `(α, R)` with respect to `ε`. -/
abbrev PresentedAlexanderModule {α : Type*} (R : Set (FreeGroup α))
    (ε : FreeGroup α →* Multiplicative ℤ) : Type _ :=
  (α →₀ ℤ[T;T⁻¹]) ⧸ Submodule.span ℤ[T;T⁻¹] (foxDerivLaurentVec ε '' R)

/-- `ℤ[T;T⁻¹]`-linear isomorphism between `FoxAlexanderModule r ε` and
`PresentedAlexanderModule (Set.range r) ε`. -/
def foxAlexanderModuleEquivPresented {α β : Type*} [Fintype α] [Fintype β]
    (r : β → FreeGroup α) (ε : FreeGroup α →* Multiplicative ℤ) :
    FoxAlexanderModule r ε ≃ₗ[ℤ[T;T⁻¹]] PresentedAlexanderModule (Set.range r) ε := by
  classical
  let e := Finsupp.linearEquivFunOnFinite ℤ[T;T⁻¹] ℤ[T;T⁻¹] α
  let S₁ := LinearMap.range (foxJacobianLaurent r ε)ᵀ.mulVecLin
  let S₂ := Submodule.span ℤ[T;T⁻¹] (foxDerivLaurentVec ε '' Set.range r)
  have he_row (j : β) : e (foxDerivLaurentVec ε (r j)) =
      (foxJacobianLaurent r ε)ᵀ.mulVecLin (Pi.single j 1) := by
    funext a; simp [e, foxJacobianLaurent_apply, foxDerivLaurentVec_apply]
  have hS₁ : S₁ ≤ S₂.map (e : (α →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (α → ℤ[T;T⁻¹])) := by
    rintro _ ⟨v, rfl⟩
    rw [show v = ∑ j : β, v j • Pi.single j (1 : ℤ[T;T⁻¹]) from by
      ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_; rw [map_smul, ← he_row j]
    exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, ⟨j, rfl⟩,
      rfl⟩))
  have hS₂ : S₂.map (e : (α →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (α → ℤ[T;T⁻¹])) ≤ S₁ := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨Pi.single j 1, (he_row j).symm⟩
  let toFun := S₁.liftQ (S₂.mkQ.comp (e.symm : (α → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (α →₀ ℤ[T;T⁻¹])))
    fun v hv ↦ by
      obtain ⟨w, hw, rfl⟩ := hS₁ hv
      simpa [Submodule.Quotient.mk_eq_zero] using hw
  let invFun := S₂.liftQ (S₁.mkQ.comp (e : (α →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (α → ℤ[T;T⁻¹])))
    fun w hw ↦ by
      simpa [Submodule.Quotient.mk_eq_zero] using hS₂ (Submodule.mem_map_of_mem hw)
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply S₂.linearMap_qext; apply Finsupp.lhom_ext'; intro _; apply LinearMap.ext_ring
    simp [toFun, invFun]
  · apply S₁.linearMap_qext; apply LinearMap.pi_ext'; intro _; apply LinearMap.ext_ring
    simp [toFun, invFun]

/-- Forward evaluation of `foxAlexanderModuleEquivPresented` on quotient classes. -/
@[simp] theorem foxAlexanderModuleEquivPresented_apply_mk {α β : Type*} [Fintype α] [Fintype β]
    (r : β → FreeGroup α) (ε : FreeGroup α →* Multiplicative ℤ) (v : α → ℤ[T;T⁻¹]) :
    foxAlexanderModuleEquivPresented r ε (Submodule.Quotient.mk v : FoxAlexanderModule r ε) =
      (Submodule.Quotient.mk ((Finsupp.linearEquivFunOnFinite ℤ[T;T⁻¹] ℤ[T;T⁻¹] α).symm v) :
        PresentedAlexanderModule (Set.range r) ε) := by dsimp [foxAlexanderModuleEquivPresented]

/-- Inverse evaluation of `foxAlexanderModuleEquivPresented` on quotient classes. -/
@[simp] theorem foxAlexanderModuleEquivPresented_symm_apply_mk {α β : Type*} [Fintype α] [Fintype β]
    (r : β → FreeGroup α) (ε : FreeGroup α →* Multiplicative ℤ) (w : α →₀ ℤ[T;T⁻¹]) :
    (foxAlexanderModuleEquivPresented r ε).symm
        (Submodule.Quotient.mk w : PresentedAlexanderModule (Set.range r) ε) =
      (Submodule.Quotient.mk (Finsupp.linearEquivFunOnFinite ℤ[T;T⁻¹] ℤ[T;T⁻¹] α w) :
        FoxAlexanderModule r ε) := by dsimp [foxAlexanderModuleEquivPresented]

/-- Forward evaluation of `foxAlexanderModuleEquivPresented` on coordinate generators. -/
theorem foxAlexanderModuleEquivPresented_apply_single {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (r : β → FreeGroup α) (ε : FreeGroup α →* Multiplicative ℤ) (a : α) :
    foxAlexanderModuleEquivPresented r ε
        (Submodule.Quotient.mk (Pi.single a 1) : FoxAlexanderModule r ε) =
      (Submodule.Quotient.mk (Finsupp.single a 1) : PresentedAlexanderModule (Set.range r) ε) := by
  rw [foxAlexanderModuleEquivPresented_apply_mk]; congr 1; ext b; simp [Finsupp.single_apply]

/-- Inverse evaluation of `foxAlexanderModuleEquivPresented` on coordinate generators. -/
theorem foxAlexanderModuleEquivPresented_symm_apply_single {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (r : β → FreeGroup α) (ε : FreeGroup α →* Multiplicative ℤ) (a : α) :
    (foxAlexanderModuleEquivPresented r ε).symm
        (Submodule.Quotient.mk (Finsupp.single a 1) : PresentedAlexanderModule (Set.range r) ε) =
      (Submodule.Quotient.mk (Pi.single a 1) : FoxAlexanderModule r ε) := by
  rw [foxAlexanderModuleEquivPresented_symm_apply_mk]
  congr 1; ext b; simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

private def foxCocycle {α N : Type*} [AddCommGroup N] [Module ℤ[T;T⁻¹] N]
    (ε : FreeGroup α →* Multiplicative ℤ) (v : α → N) (x : FreeGroup α) : N :=
  Finsupp.linearCombination ℤ[T;T⁻¹] v (foxDerivLaurentVec ε x)

private lemma foxCocycle_of {α N : Type*} [AddCommGroup N] [Module ℤ[T;T⁻¹] N]
    (ε : FreeGroup α →* Multiplicative ℤ) (v : α → N) (a : α) :
    foxCocycle ε v (FreeGroup.of a) = v a := by
  rw [foxCocycle, foxDerivLaurentVec_of, Finsupp.linearCombination_single, one_smul]

private lemma foxCocycle_one {α N : Type*} [AddCommGroup N] [Module ℤ[T;T⁻¹] N]
    (ε : FreeGroup α →* Multiplicative ℤ) (v : α → N) : foxCocycle ε v 1 = 0 := by
  rw [foxCocycle, foxDerivLaurentVec_one, map_zero]

private lemma foxCocycle_mul {α N : Type*} [AddCommGroup N] [Module ℤ[T;T⁻¹] N]
    (ε : FreeGroup α →* Multiplicative ℤ) (v : α → N) (x y : FreeGroup α) :
    foxCocycle ε v (x * y) =
      foxCocycle ε v x + (T (Multiplicative.toAdd (ε x)) : ℤ[T;T⁻¹]) • foxCocycle ε v y := by
  rw [foxCocycle, foxDerivLaurentVec_mul, map_add, map_smul]; rfl

private lemma foxCocycle_inv {α N : Type*} [AddCommGroup N] [Module ℤ[T;T⁻¹] N]
    (ε : FreeGroup α →* Multiplicative ℤ) (v : α → N) (x : FreeGroup α) :
    foxCocycle ε v x⁻¹ = -((T (-(Multiplicative.toAdd (ε x))) : ℤ[T;T⁻¹]) • foxCocycle ε v x) := by
  have h0 : foxCocycle ε v (x⁻¹ * x) = 0 := by rw [inv_mul_cancel, foxCocycle_one]
  rw [foxCocycle_mul, map_inv, toAdd_inv] at h0; exact eq_neg_of_add_eq_zero_left h0

private lemma foxCocycle_eq_zero_of_mk_eq_one {α N : Type*} [AddCommGroup N] [Module ℤ[T;T⁻¹] N]
    {R : Set (FreeGroup α)} {ε : FreeGroup α →* Multiplicative ℤ} {v : α → N}
    (hR : ∀ r ∈ R, ε r = 1) (hv : ∀ r ∈ R, foxCocycle ε v r = 0)
    {w : FreeGroup α} (hw : PresentedGroup.mk R w = 1) : ε w = 1 ∧ foxCocycle ε v w = 0 := by
  let K : Subgroup (FreeGroup α) :=
    { carrier := {x | ε x = 1 ∧ foxCocycle ε v x = 0}
      one_mem' := ⟨map_one ε, foxCocycle_one ε v⟩
      mul_mem' := fun hx hy ↦ ⟨by rw [map_mul, hx.1, hy.1, mul_one],
        by rw [foxCocycle_mul, hx.2, hy.2, smul_zero, add_zero]⟩
      inv_mem' := fun hx ↦ ⟨by rw [map_inv, hx.1, inv_one],
        by rw [foxCocycle_inv, hx.2, smul_zero, neg_zero]⟩ }
  have hKnorm : K.Normal :=
    { conj_mem := fun {n} hn g ↦ ⟨by rw [map_mul, map_mul, map_inv, hn.1, mul_one, mul_inv_cancel],
        by rw [foxCocycle_mul, foxCocycle_mul, hn.2, smul_zero, add_zero, map_mul, toAdd_mul,
          hn.1, toAdd_one, add_zero, foxCocycle_inv, smul_neg, smul_smul, ← T_add, add_neg_cancel,
          T_zero, one_smul, add_neg_cancel]⟩ }
  rw [PresentedGroup.mk_eq_one_iff] at hw
  exact (Subgroup.normalClosure_le_normal fun r hr ↦ ⟨hR r hr, hv r hr⟩ :
    Subgroup.normalClosure R ≤ K) hw

private lemma foxCocycle_lift {α₁ α₂ N : Type*} [AddCommGroup N] [Module ℤ[T;T⁻¹] N]
    (φ : FreeGroup α₁ →* FreeGroup α₂) (ε₁ : FreeGroup α₁ →* Multiplicative ℤ)
    (ε₂ : FreeGroup α₂ →* Multiplicative ℤ) (hε : ∀ w, ε₂ (φ w) = ε₁ w)
    (v : α₂ → N) (w : FreeGroup α₁) :
    foxCocycle ε₂ v (φ w) = foxCocycle ε₁ (fun a ↦ foxCocycle ε₂ v (φ (FreeGroup.of a))) w := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one, foxCocycle_one, foxCocycle_one]
  | of a => rw [foxCocycle_of]
  | inv_of a ha => rw [map_inv, foxCocycle_inv, foxCocycle_inv, hε (FreeGroup.of a), ha]
  | mul x y hx hy => rw [map_mul, foxCocycle_mul, foxCocycle_mul, hx, hy, hε x]

/-- Group homomorphism on `PresentedGroup R` induced by a cyclic abelianization `ε` vanishing on
`R`. -/
def quotientAbelianization {α : Type*} {R : Set (FreeGroup α)}
    (ε : FreeGroup α →* Multiplicative ℤ) (hR : ∀ r ∈ R, ε r = 1) :
    PresentedGroup R →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun a ↦ ε (FreeGroup.of a)) fun r hr ↦ by
    rw [FreeGroup.ext_hom (FreeGroup.lift fun a ↦ ε (FreeGroup.of a)) ε
      fun a ↦ FreeGroup.lift_apply_of (x := a)]; exact hR r hr

/-- Evaluation of `quotientAbelianization` on `PresentedGroup.mk R w`. -/
@[simp] theorem quotientAbelianization_mk {α : Type*} {R : Set (FreeGroup α)}
    (ε : FreeGroup α →* Multiplicative ℤ) (hR : ∀ r ∈ R, ε r = 1) (w : FreeGroup α) :
    quotientAbelianization ε hR (PresentedGroup.mk R w) = ε w := by
  rw [quotientAbelianization, PresentedGroup.toGroup_mk, FreeGroup.ext_hom
    (FreeGroup.lift fun a ↦ ε (FreeGroup.of a)) ε fun a ↦ FreeGroup.lift_apply_of (x := a)]

/-- Characterization of `quotientAbelianization` via composition with `PresentedGroup.mk R`. -/
theorem quotientAbelianization_comp_mk {α : Type*} {R : Set (FreeGroup α)}
    (ε : FreeGroup α →* Multiplicative ℤ) (hR : ∀ r ∈ R, ε r = 1) :
    (quotientAbelianization ε hR).comp (PresentedGroup.mk R) = ε :=
  MonoidHom.ext fun w ↦ quotientAbelianization_mk ε hR w

private lemma linearCombination_mkQ {α : Type*} (S : Submodule ℤ[T;T⁻¹] (α →₀ ℤ[T;T⁻¹]))
    (w : α →₀ ℤ[T;T⁻¹]) :
    Finsupp.linearCombination ℤ[T;T⁻¹] (fun a ↦ S.mkQ (Finsupp.single a 1)) w = S.mkQ w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, map_add]
  | single a c =>
    rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma foxCocycle_mkQ_eq_zero {α : Type*} {R : Set (FreeGroup α)}
    {ε : FreeGroup α →* Multiplicative ℤ} (hR : ∀ r ∈ R, ε r = 1) {w : FreeGroup α}
    (hw : PresentedGroup.mk R w = 1) :
    foxCocycle ε (fun a ↦ (Submodule.span ℤ[T;T⁻¹] (foxDerivLaurentVec ε '' R)).mkQ
      (Finsupp.single a 1)) w = 0 := by
  refine (foxCocycle_eq_zero_of_mk_eq_one hR (fun r hr ↦ ?_) hw).2
  rw [foxCocycle, linearCombination_mkQ]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨r, hr, rfl⟩)

private lemma foxCocycle_lift_eq_zero_of_mk {α₁ α₂ : Type*}
    {R₁ : Set (FreeGroup α₁)} {R₂ : Set (FreeGroup α₂)}
    {ε₁ : FreeGroup α₁ →* Multiplicative ℤ} {ε₂ : FreeGroup α₂ →* Multiplicative ℤ}
    (hR₂ : ∀ r ∈ R₂, ε₂ r = 1) (φ : FreeGroup α₁ →* FreeGroup α₂)
    (ψ : FreeGroup α₂ →* FreeGroup α₁) (e : PresentedGroup R₁ ≃* PresentedGroup R₂)
    (hφ_mk : ∀ w, PresentedGroup.mk R₂ (φ w) = e (PresentedGroup.mk R₁ w))
    (hψ_mk : ∀ w, PresentedGroup.mk R₁ (ψ w) = e.symm (PresentedGroup.mk R₂ w))
    (hεφ : ∀ w, ε₂ (φ w) = ε₁ w) (hεψ : ∀ w, ε₁ (ψ w) = ε₂ w) (b : α₂) :
    let S₂ := Submodule.span ℤ[T;T⁻¹] (foxDerivLaurentVec ε₂ '' R₂)
    let gen₂ : α₂ → PresentedAlexanderModule R₂ ε₂ := fun b ↦ S₂.mkQ (Finsupp.single b 1)
    foxCocycle ε₂ gen₂ (φ (ψ (FreeGroup.of b))) = gen₂ b := by
  intro S₂ gen₂
  have h0 := foxCocycle_mkQ_eq_zero hR₂ (show PresentedGroup.mk R₂
    (φ (ψ (FreeGroup.of b)) * (FreeGroup.of b)⁻¹) = 1 by
    rw [map_mul, map_inv, hφ_mk, hψ_mk, MulEquiv.apply_symm_apply, mul_inv_cancel])
  rw [foxCocycle_mul, hεφ, hεψ, foxCocycle_inv, foxCocycle_of, smul_neg, smul_smul,
    ← T_add, add_neg_cancel, T_zero, one_smul] at h0; exact add_neg_eq_zero.mp h0

/-- Any group isomorphism `PresentedGroup R₁ ≃* PresentedGroup R₂` compatible with cyclic
abelianizations `ε₁, ε₂` induces a `ℤ[T;T⁻¹]`-linear equivalence between Alexander modules. -/
theorem presentedAlexanderModuleEquiv_of_mulEquiv {α₁ α₂ : Type*}
    {R₁ : Set (FreeGroup α₁)} {R₂ : Set (FreeGroup α₂)}
    {ε₁ : FreeGroup α₁ →* Multiplicative ℤ} {ε₂ : FreeGroup α₂ →* Multiplicative ℤ}
    (hR₁ : ∀ r ∈ R₁, ε₁ r = 1) (hR₂ : ∀ r ∈ R₂, ε₂ r = 1)
    (e : PresentedGroup R₁ ≃* PresentedGroup R₂)
    (he : ∀ w : FreeGroup α₁,
      quotientAbelianization ε₂ hR₂ (e (PresentedGroup.mk R₁ w)) = ε₁ w) :
    Nonempty (PresentedAlexanderModule R₁ ε₁ ≃ₗ[ℤ[T;T⁻¹]] PresentedAlexanderModule R₂ ε₂) := by
  choose u hu using fun a : α₁ ↦ PresentedGroup.mk_surjective R₂ (e (PresentedGroup.of a))
  choose v hv using fun b : α₂ ↦ PresentedGroup.mk_surjective R₁ (e.symm (PresentedGroup.of b))
  let φ : FreeGroup α₁ →* FreeGroup α₂ := FreeGroup.lift u
  let ψ : FreeGroup α₂ →* FreeGroup α₁ := FreeGroup.lift v
  have hφ_mk (w : FreeGroup α₁) : PresentedGroup.mk R₂ (φ w) = e (PresentedGroup.mk R₁ w) :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((PresentedGroup.mk R₂).comp φ)
      (e.toMonoidHom.comp (PresentedGroup.mk R₁)) fun a ↦ by simp [φ, hu a]; rfl) w
  have hψ_mk (w : FreeGroup α₂) : PresentedGroup.mk R₁ (ψ w) = e.symm (PresentedGroup.mk R₂ w) :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((PresentedGroup.mk R₁).comp ψ)
      (e.symm.toMonoidHom.comp (PresentedGroup.mk R₂)) fun b ↦ by simp [ψ, hv b]; rfl) w
  have hεφ (w : FreeGroup α₁) : ε₂ (φ w) = ε₁ w := by
    rw [← quotientAbelianization_mk ε₂ hR₂ (φ w), hφ_mk w, he w]
  have hεψ (w : FreeGroup α₂) : ε₁ (ψ w) = ε₂ w := by
    obtain ⟨w₁, hw₁⟩ := PresentedGroup.mk_surjective R₁ (e.symm (PresentedGroup.mk R₂ w))
    rw [← quotientAbelianization_mk ε₁ hR₁ (ψ w), hψ_mk w, ← hw₁, quotientAbelianization_mk,
      ← he w₁, hw₁, MulEquiv.apply_symm_apply, quotientAbelianization_mk]
  let S₁ := Submodule.span ℤ[T;T⁻¹] (foxDerivLaurentVec ε₁ '' R₁)
  let S₂ := Submodule.span ℤ[T;T⁻¹] (foxDerivLaurentVec ε₂ '' R₂)
  let gen₁ (a : α₁) : PresentedAlexanderModule R₁ ε₁ := S₁.mkQ (Finsupp.single a 1)
  let gen₂ (b : α₂) : PresentedAlexanderModule R₂ ε₂ := S₂.mkQ (Finsupp.single b 1)
  let F := S₁.liftQ (Finsupp.linearCombination ℤ[T;T⁻¹] fun a ↦ foxCocycle ε₂ gen₂ (φ (.of a)))
    (Submodule.span_le.2 <| by
      rintro _ ⟨r, hr, rfl⟩
      change foxCocycle ε₁ (fun a ↦ foxCocycle ε₂ gen₂ (φ (.of a))) r = 0
      rw [← foxCocycle_lift φ ε₁ ε₂ hεφ gen₂ r]
      exact foxCocycle_mkQ_eq_zero hR₂ (by rw [hφ_mk, PresentedGroup.one_of_mem hr, map_one]))
  let G := S₂.liftQ (Finsupp.linearCombination ℤ[T;T⁻¹] fun b ↦ foxCocycle ε₁ gen₁ (ψ (.of b)))
    (Submodule.span_le.2 <| by
      rintro _ ⟨r, hr, rfl⟩
      change foxCocycle ε₂ (fun b ↦ foxCocycle ε₁ gen₁ (ψ (.of b))) r = 0
      rw [← foxCocycle_lift ψ ε₂ ε₁ hεψ gen₁ r]
      exact foxCocycle_mkQ_eq_zero hR₁ (by rw [hψ_mk, PresentedGroup.one_of_mem hr, map_one]))
  have hF (w : FreeGroup α₁) : F (foxCocycle ε₁ gen₁ w) = foxCocycle ε₂ gen₂ (φ w) := by
    rw [foxCocycle, LinearMap.map_finsupp_linearCombination,
      show F ∘ gen₁ = fun a ↦ foxCocycle ε₂ gen₂ (φ (.of a)) from funext fun a ↦ by simp [F, gen₁]]
    exact (foxCocycle_lift φ ε₁ ε₂ hεφ gen₂ w).symm
  have hG (w : FreeGroup α₂) : G (foxCocycle ε₂ gen₂ w) = foxCocycle ε₁ gen₁ (ψ w) := by
    rw [foxCocycle, LinearMap.map_finsupp_linearCombination,
      show G ∘ gen₂ = fun b ↦ foxCocycle ε₁ gen₁ (ψ (.of b)) from funext fun b ↦ by simp [G, gen₂]]
    exact (foxCocycle_lift ψ ε₂ ε₁ hεψ gen₁ w).symm
  refine ⟨LinearEquiv.ofLinearMap F G ?_ ?_⟩
  · apply S₂.linearMap_qext; apply Finsupp.lhom_ext'; intro b; apply LinearMap.ext_ring
    change F (G (gen₂ b)) = gen₂ b; conv_lhs => rw [← foxCocycle_of ε₂ gen₂ b, hG, hF]
    exact foxCocycle_lift_eq_zero_of_mk hR₂ φ ψ e hφ_mk hψ_mk hεφ hεψ b
  · apply S₁.linearMap_qext; apply Finsupp.lhom_ext'; intro a; apply LinearMap.ext_ring
    change G (F (gen₁ a)) = gen₁ a; conv_lhs => rw [← foxCocycle_of ε₁ gen₁ a, hF, hG]
    exact foxCocycle_lift_eq_zero_of_mk hR₁ ψ φ e.symm hψ_mk hφ_mk hεψ hεφ a

/-- Compatible isomorphism of finite group presentations preserves all Fitting ideals. -/
theorem foxAlexanderFittingIdeal_eq_of_mulEquiv {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    {r₁ : β₁ → FreeGroup α₁} {r₂ : β₂ → FreeGroup α₂}
    {ε₁ : FreeGroup α₁ →* Multiplicative ℤ} {ε₂ : FreeGroup α₂ →* Multiplicative ℤ}
    (hR₁ : ∀ j, ε₁ (r₁ j) = 1) (hR₂ : ∀ j, ε₂ (r₂ j) = 1)
    (e : PresentedGroup (Set.range r₁) ≃* PresentedGroup (Set.range r₂))
    (he : ∀ w : FreeGroup α₁, quotientAbelianization ε₂ (Set.forall_mem_range.2 hR₂)
      (e (PresentedGroup.mk (Set.range r₁) w)) = ε₁ w) (k : ℕ) :
    foxAlexanderFittingIdeal r₁ ε₁ k = foxAlexanderFittingIdeal r₂ ε₂ k := by
  obtain ⟨eP⟩ := presentedAlexanderModuleEquiv_of_mulEquiv
    (Set.forall_mem_range.2 hR₁) (Set.forall_mem_range.2 hR₂) e he
  rw [foxAlexanderFittingIdeal, foxAlexanderFittingIdeal,
    TauCeti.fittingIdeal_congr (foxAlexanderModuleEquivPresented r₁ ε₁) k,
    TauCeti.fittingIdeal_congr eP k,
    ← TauCeti.fittingIdeal_congr (foxAlexanderModuleEquivPresented r₂ ε₂) k]

/-- Reindexing elementary Tietze move invariance for `PresentedAlexanderModule`. -/
theorem presentedAlexanderModule_reindex {α β : Type*} (R : Set (FreeGroup α))
    (ε : FreeGroup α →* Multiplicative ℤ) (hR : ∀ r ∈ R, ε r = 1) (e : α ≃ β) :
    Nonempty (PresentedAlexanderModule R ε ≃ₗ[ℤ[T;T⁻¹]]
      PresentedAlexanderModule (FreeGroup.freeGroupCongr e '' R)
        (ε.comp (FreeGroup.freeGroupCongr e.symm).toMonoidHom)) := by
  refine presentedAlexanderModuleEquiv_of_mulEquiv hR ?_ (PresentedGroup.equivPresentedGroup R e)
    fun w ↦ ?_
  · rintro _ ⟨r, hr, rfl⟩
    change ε ((FreeGroup.freeGroupCongr e).symm (FreeGroup.freeGroupCongr e r)) = 1
    rw [MulEquiv.symm_apply_apply]; exact hR r hr
  · rw [PresentedGroup.equivPresentedGroup_mk, quotientAbelianization_mk]
    exact DFunLike.congr_fun (FreeGroup.ext_hom
      ((ε.comp (FreeGroup.freeGroupCongr e.symm).toMonoidHom).comp
        (FreeGroup.freeGroupCongr e).toMonoidHom) ε fun a ↦ by simp) w

/-- Adjoining consequence relators elementary Tietze move invariance. -/
theorem presentedAlexanderModule_adjoinConsequences {α : Type*} {R S : Set (FreeGroup α)}
    (ε : FreeGroup α →* Multiplicative ℤ) (hR : ∀ r ∈ R, ε r = 1)
    (hS : ∀ s ∈ S, PresentedGroup.mk R s = 1) :
    Nonempty (PresentedAlexanderModule R ε ≃ₗ[ℤ[T;T⁻¹]] PresentedAlexanderModule (R ∪ S) ε) := by
  have hRS : ∀ r ∈ R ∪ S, ε r = 1 := by
    rintro r (hr | hr); · exact hR r hr
    · have := quotientAbelianization_mk ε hR r; rw [hS r hr, map_one] at this; exact this.symm
  exact presentedAlexanderModuleEquiv_of_mulEquiv hR hRS (PresentedGroup.adjoinConsequences hS)
    fun w ↦ by rw [PresentedGroup.adjoinConsequences_mk, quotientAbelianization_mk]

/-- Adjoining auxiliary generators elementary Tietze move invariance. -/
theorem presentedAlexanderModule_adjoinGenerators {α β : Type*} (R : Set (FreeGroup α))
    (w : β → FreeGroup α) (ε : FreeGroup α →* Multiplicative ℤ) (hR : ∀ r ∈ R, ε r = 1) :
    Nonempty (PresentedAlexanderModule R ε ≃ₗ[ℤ[T;T⁻¹]]
      PresentedAlexanderModule
        (Set.range (fun b ↦ FreeGroup.of (Sum.inr b) * (FreeGroup.map Sum.inl (w b))⁻¹) ∪
          FreeGroup.map Sum.inl '' R)
        (FreeGroup.lift (Sum.elim (fun a ↦ ε (FreeGroup.of a)) fun b ↦ ε (w b)))) := by
  let ε' := FreeGroup.lift (Sum.elim (fun a ↦ ε (FreeGroup.of a)) fun b ↦ ε (w b))
  have hε'_inl (x : FreeGroup α) : ε' (FreeGroup.map Sum.inl x) = ε x := DFunLike.congr_fun
    (FreeGroup.ext_hom (ε'.comp (FreeGroup.map Sum.inl)) ε fun a ↦ by simp [ε']) x
  have hR' : ∀ r ∈ Set.range (fun b ↦ FreeGroup.of (Sum.inr b) *
      (FreeGroup.map Sum.inl (w b))⁻¹) ∪ FreeGroup.map Sum.inl '' R, ε' r = 1 := by
    rintro r (⟨b, rfl⟩ | ⟨r₀, hr₀, rfl⟩)
    · simp only [map_mul, map_inv, hε'_inl]; simp [ε']
    · rw [hε'_inl, hR r₀ hr₀]
  exact presentedAlexanderModuleEquiv_of_mulEquiv hR hR' (PresentedGroup.adjoinGenerators w R)
    fun x ↦ by rw [PresentedGroup.adjoinGenerators_mk, quotientAbelianization_mk]; exact hε'_inl x

/-- Elementary finite Tietze equivalence on cyclic-abelianized presentations `(R, ε)` in universe
`u`, generated by generator reindexing, adjoining finitely many consequence relators, adjoining
finitely many auxiliary generators with compatible abelianization, and equivalence closures. -/
inductive CompatibleTietzeEquiv :
    {α₁ α₂ : Type u} → Set (FreeGroup α₁) → (FreeGroup α₁ →* Multiplicative ℤ) →
      Set (FreeGroup α₂) → (FreeGroup α₂ →* Multiplicative ℤ) → Prop
  | reindex {α β : Type u} (R : Set (FreeGroup α)) (ε : FreeGroup α →* Multiplicative ℤ)
      (hR : ∀ r ∈ R, ε r = 1) (e : α ≃ β) : CompatibleTietzeEquiv R ε
        (FreeGroup.freeGroupCongr e '' R) (ε.comp (FreeGroup.freeGroupCongr e.symm).toMonoidHom)
  | adjoinConsequences {α : Type u} (R S : Set (FreeGroup α))
      (ε : FreeGroup α →* Multiplicative ℤ) (hR : ∀ r ∈ R, ε r = 1)
      (hSfin : S.Finite) (hS : ∀ s ∈ S, PresentedGroup.mk R s = 1) :
      CompatibleTietzeEquiv R ε (R ∪ S) ε
  | adjoinGenerators {α β : Type u} [Finite β] (R : Set (FreeGroup α)) (w : β → FreeGroup α)
      (ε : FreeGroup α →* Multiplicative ℤ) (hR : ∀ r ∈ R, ε r = 1) :
      CompatibleTietzeEquiv R ε (Set.range (fun b ↦ FreeGroup.of (Sum.inr b) *
        (FreeGroup.map Sum.inl (w b))⁻¹) ∪ FreeGroup.map Sum.inl '' R)
        (FreeGroup.lift (Sum.elim (fun a ↦ ε (FreeGroup.of a)) fun b ↦ ε (w b)))
  | refl {α : Type u} (R : Set (FreeGroup α)) (ε : FreeGroup α →* Multiplicative ℤ)
      (hR : ∀ r ∈ R, ε r = 1) : CompatibleTietzeEquiv R ε R ε
  | symm {α₁ α₂ : Type u} {R₁ : Set (FreeGroup α₁)} {ε₁ : FreeGroup α₁ →* Multiplicative ℤ}
      {R₂ : Set (FreeGroup α₂)} {ε₂ : FreeGroup α₂ →* Multiplicative ℤ} :
      CompatibleTietzeEquiv R₁ ε₁ R₂ ε₂ → CompatibleTietzeEquiv R₂ ε₂ R₁ ε₁
  | trans {α₁ α₂ α₃ : Type u} {R₁ : Set (FreeGroup α₁)} {ε₁ : FreeGroup α₁ →* Multiplicative ℤ}
      {R₂ : Set (FreeGroup α₂)} {ε₂ : FreeGroup α₂ →* Multiplicative ℤ}
      {R₃ : Set (FreeGroup α₃)} {ε₃ : FreeGroup α₃ →* Multiplicative ℤ} :
      CompatibleTietzeEquiv R₁ ε₁ R₂ ε₂ → CompatibleTietzeEquiv R₂ ε₂ R₃ ε₃ →
        CompatibleTietzeEquiv R₁ ε₁ R₃ ε₃

attribute [symm] CompatibleTietzeEquiv.symm
attribute [trans] CompatibleTietzeEquiv.trans

/-- Every `CompatibleTietzeEquiv` induces a `PresentedGroup.IsFiniteTietzeEquiv`. -/
theorem CompatibleTietzeEquiv.toIsFiniteTietzeEquiv {α₁ α₂ : Type u}
    {R₁ : Set (FreeGroup α₁)} {ε₁ : FreeGroup α₁ →* Multiplicative ℤ}
    {R₂ : Set (FreeGroup α₂)} {ε₂ : FreeGroup α₂ →* Multiplicative ℤ}
    (h : CompatibleTietzeEquiv R₁ ε₁ R₂ ε₂) : PresentedGroup.IsFiniteTietzeEquiv R₁ R₂ := by
  induction h with
  | reindex R _ _ e => exact .reindex R e
  | adjoinConsequences _ _ _ _ hSfin hS => exact .adjoinConsequences hSfin hS
  | adjoinGenerators R w _ _ => exact .adjoinGenerators R w
  | refl R _ _ => exact .refl R
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Elementary Tietze invariance of the Alexander module**: any `CompatibleTietzeEquiv` induces
a `ℤ[T;T⁻¹]`-linear equivalence between `PresentedAlexanderModule`s. -/
theorem CompatibleTietzeEquiv.nonempty_alexanderModuleEquiv {α₁ α₂ : Type u}
    {R₁ : Set (FreeGroup α₁)} {ε₁ : FreeGroup α₁ →* Multiplicative ℤ}
    {R₂ : Set (FreeGroup α₂)} {ε₂ : FreeGroup α₂ →* Multiplicative ℤ}
    (h : CompatibleTietzeEquiv R₁ ε₁ R₂ ε₂) :
    Nonempty (PresentedAlexanderModule R₁ ε₁ ≃ₗ[ℤ[T;T⁻¹]] PresentedAlexanderModule R₂ ε₂) := by
  induction h with
  | reindex R ε hR e => exact presentedAlexanderModule_reindex R ε hR e
  | adjoinConsequences _ _ ε hR _ hS => exact presentedAlexanderModule_adjoinConsequences ε hR hS
  | adjoinGenerators R w ε hR => exact presentedAlexanderModule_adjoinGenerators R w ε hR
  | refl _ _ _ => exact ⟨LinearEquiv.refl _ _⟩
  | symm _ ih => exact ih.map LinearEquiv.symm
  | trans _ _ ih₁ ih₂ => obtain ⟨e₁⟩ := ih₁; obtain ⟨e₂⟩ := ih₂; exact ⟨e₁.trans e₂⟩

/-- Compatible elementary finite Tietze equivalence preserves all Fitting ideals. -/
theorem foxAlexanderFittingIdeal_eq_of_compatibleTietzeEquiv {α₁ α₂ : Type u} {β₁ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    {r₁ : β₁ → FreeGroup α₁} {r₂ : β₂ → FreeGroup α₂}
    {ε₁ : FreeGroup α₁ →* Multiplicative ℤ} {ε₂ : FreeGroup α₂ →* Multiplicative ℤ}
    (hT : CompatibleTietzeEquiv (Set.range r₁) ε₁ (Set.range r₂) ε₂) (k : ℕ) :
    foxAlexanderFittingIdeal r₁ ε₁ k = foxAlexanderFittingIdeal r₂ ε₂ k := by
  obtain ⟨eP⟩ := hT.nonempty_alexanderModuleEquiv
  rw [foxAlexanderFittingIdeal, foxAlexanderFittingIdeal,
    TauCeti.fittingIdeal_congr (foxAlexanderModuleEquivPresented r₁ ε₁) k,
    TauCeti.fittingIdeal_congr eP k,
    ← TauCeti.fittingIdeal_congr (foxAlexanderModuleEquivPresented r₂ ε₂) k]

/-- Non-vacuity witness for `CompatibleTietzeEquiv` on the commutator presentation. -/
theorem compatibleTietzeEquiv_commutator_witness :
    let R : Set (FreeGroup (Fin 2)) :=
      {FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹}
    let ε : FreeGroup (Fin 2) →* Multiplicative ℤ := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
    CompatibleTietzeEquiv R ε (FreeGroup.freeGroupCongr (Equiv.swap 0 1) '' R)
      (ε.comp (FreeGroup.freeGroupCongr (Equiv.swap 0 1).symm).toMonoidHom) :=
  CompatibleTietzeEquiv.reindex _ _ (by simp) (Equiv.swap 0 1)

/-- The Wirtinger relators of an oriented PD-code `D` (one meridian per half-edge and crossingless
component). -/
def wirtingerRelator {n : ℕ} (D : TauCeti.OrientedPDCode n) :
    Fin (4 * n) ⊕ Fin n × Fin 4 → FreeGroup (Fin (4 * n) ⊕ Fin D.crossinglessComponentCount)
  | .inl h => FreeGroup.of (.inl (D.edgePair.val h)) * (FreeGroup.of (.inl h))⁻¹
  | .inr (i, s) =>
      if D.isOver i s then
        FreeGroup.of (.inl (D.crossing i (s + 2))) * (FreeGroup.of (.inl (D.crossing i s)))⁻¹
      else
        let e : ℤ := if D.orientation (D.crossing i s) then -D.crossingSign i else D.crossingSign i
        FreeGroup.of (.inl (D.crossing i (s + 2))) * FreeGroup.of (.inl (D.crossing i (s + 1))) ^ e
          * (FreeGroup.of (.inl (D.crossing i s)))⁻¹
          * FreeGroup.of (.inl (D.crossing i (s + 1))) ^ (-e)

/-- The Wirtinger link group of an oriented PD-code `D`. -/
abbrev wirtingerGroup {n : ℕ} (D : TauCeti.OrientedPDCode n) : Type :=
  PresentedGroup (Set.range (wirtingerRelator D))

/-- Edge-pairing relator of `wirtingerRelator D` at half-edge `h`. -/
theorem wirtingerRelator_inl {n : ℕ} (D : TauCeti.OrientedPDCode n) (h : Fin (4 * n)) :
    wirtingerRelator D (.inl h) =
      FreeGroup.of (.inl (D.edgePair.val h)) * (FreeGroup.of (.inl h))⁻¹ := by rfl

/-- Crossing relator of `wirtingerRelator D` at crossing `i` and slot `s`. -/
theorem wirtingerRelator_inr {n : ℕ} (D : TauCeti.OrientedPDCode n) (i : Fin n) (s : Fin 4) :
    wirtingerRelator D (.inr (i, s)) =
      if D.isOver i s then
        FreeGroup.of (.inl (D.crossing i (s + 2))) * (FreeGroup.of (.inl (D.crossing i s)))⁻¹
      else
        let e : ℤ := if D.orientation (D.crossing i s) then -D.crossingSign i else D.crossingSign i
        FreeGroup.of (.inl (D.crossing i (s + 2))) * FreeGroup.of (.inl (D.crossing i (s + 1))) ^ e
          * (FreeGroup.of (.inl (D.crossing i s)))⁻¹
          * FreeGroup.of (.inl (D.crossing i (s + 1))) ^ (-e) := by rfl

/-- The canonical cyclic meridian abelianization of `D`, sending every generator to `T`. -/
def wirtingerAbelianization {n : ℕ} (D : TauCeti.OrientedPDCode n) :
    FreeGroup (Fin (4 * n) ⊕ Fin D.crossinglessComponentCount) →* Multiplicative ℤ :=
  FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1

/-- Definitional equation for `wirtingerAbelianization`. -/
theorem wirtingerAbelianization_def {n : ℕ} (D : TauCeti.OrientedPDCode n) :
    wirtingerAbelianization D = FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1 := by rfl

/-- Generator evaluation of `wirtingerAbelianization`. -/
@[simp] theorem wirtingerAbelianization_of {n : ℕ} (D : TauCeti.OrientedPDCode n)
    (g : Fin (4 * n) ⊕ Fin D.crossinglessComponentCount) :
    wirtingerAbelianization D (FreeGroup.of g) = Multiplicative.ofAdd 1 := by
  simp [wirtingerAbelianization]

/-- Vanishing of `wirtingerAbelianization D` on every Wirtinger relator. -/
theorem wirtingerAbelianization_wirtingerRelator {n : ℕ} (D : TauCeti.OrientedPDCode n)
    (j : Fin (4 * n) ⊕ Fin n × Fin 4) : wirtingerAbelianization D (wirtingerRelator D j) = 1 := by
  rcases j with h | ⟨i, s⟩
  · simp [wirtingerRelator]
  · simp only [wirtingerRelator]; split_ifs <;> simp [← ofAdd_zsmul]

private theorem foxDerivLaurentVec_pair {α : Type*} (ε : FreeGroup α →* Multiplicative ℤ)
    (hε : ∀ g, ε (FreeGroup.of g) = Multiplicative.ofAdd 1) (u v : α) :
    foxDerivLaurentVec ε (FreeGroup.of u * (FreeGroup.of v)⁻¹) =
      Finsupp.single u 1 - Finsupp.single v 1 := by
  classical
  apply Finsupp.ext; intro a
  rw [foxDerivLaurentVec_apply, foxGroupDeriv_mul, foxGroupDeriv_inv, foxGroupDeriv_of,
    foxGroupDeriv_of, map_add, mul_neg, map_neg]
  simp only [map_mul, laurentAbelianization_single_one, apply_ite (laurentAbelianization ε),
    map_one, map_zero, hε u, toAdd_ofAdd, Finsupp.sub_apply, Finsupp.single_apply, eq_comm]
  rw [show (T (Multiplicative.toAdd (ε (FreeGroup.of v)⁻¹)) : ℤ[T;T⁻¹]) = T (-1) from by
    rw [map_inv, hε v, toAdd_inv, toAdd_ofAdd], ← mul_assoc, ← T_add, add_neg_cancel, T_zero]
  ring

private theorem foxDerivLaurentVec_wirtingerConjugate {α : Type*}
    (ε : FreeGroup α →* Multiplicative ℤ) (hε : ∀ g, ε (FreeGroup.of g) = Multiplicative.ofAdd 1)
    (u o v : α) {e : ℤ} (he : e = 1 ∨ e = -1) :
    foxDerivLaurentVec ε
        (FreeGroup.of u * FreeGroup.of o ^ e * (FreeGroup.of v)⁻¹ * FreeGroup.of o ^ (-e)) =
      Finsupp.single u (1 : ℤ[T;T⁻¹]) - (T e : ℤ[T;T⁻¹]) • Finsupp.single v (1 : ℤ[T;T⁻¹]) -
        (1 - (T e : ℤ[T;T⁻¹])) • Finsupp.single o (1 : ℤ[T;T⁻¹]) := by
  classical
  apply Finsupp.ext; intro a; have hεo := hε o; have hεu := hε u; have hεv := hε v
  rcases he with rfl | rfl <;>
  · simp only [zpow_one, zpow_neg_one, neg_neg, foxDerivLaurentVec_apply, foxGroupDeriv_mul,
      foxGroupDeriv_inv, foxGroupDeriv_of, map_add, mul_neg, map_neg, map_mul,
      laurentAbelianization_single_one, apply_ite (laurentAbelianization ε), map_one, map_zero,
      map_inv, hεu, hεo, hεv, toAdd_ofAdd, toAdd_inv, toAdd_mul, Finsupp.sub_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, ← mul_assoc, ← T_add]
    norm_num only; rw [T_zero]; ring

/-- Each row of the Wirtinger Fox Jacobian agrees entrywise with `D.alexanderRelation`. -/
theorem foxJacobianLaurent_wirtingerRelator {n : ℕ} (D : TauCeti.OrientedPDCode n)
    (j : Fin (4 * n) ⊕ Fin n × Fin 4) :
    foxJacobianLaurent (wirtingerRelator D) (wirtingerAbelianization D) j =
      D.alexanderRelation j := by
  funext a
  rw [show foxJacobianLaurent (wirtingerRelator D) (wirtingerAbelianization D) j a =
    foxDerivLaurentVec (wirtingerAbelianization D) (wirtingerRelator D j) a from rfl]
  have hε := wirtingerAbelianization_of D
  rcases j with h | ⟨i, s⟩
  · rw [wirtingerRelator, foxDerivLaurentVec_pair _ hε, D.alexanderRelation_inl]
    simp only [Finsupp.sub_apply, Finsupp.single_apply, Pi.sub_apply, Pi.single_apply, eq_comm]
  · by_cases hover : D.isOver i s = true
    · simp only [wirtingerRelator, hover, ↓reduceIte]
      rw [foxDerivLaurentVec_pair _ hε, D.alexanderRelation_inr, D.alexanderWeight_of_isOver hover]
      simp only [Finsupp.sub_apply, Finsupp.single_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, eq_comm]; ring
    · have hoverF := Bool.eq_false_iff.mpr hover
      simp only [wirtingerRelator, hover, Bool.false_eq_true, ↓reduceIte]
      have hsign : (if D.orientation (D.crossing i s) then -D.crossingSign i else
          D.crossingSign i) = 1 ∨ (if D.orientation (D.crossing i s) then -D.crossingSign i else
            D.crossingSign i) = -1 := by
        rcases D.crossingSign_eq_one_or_neg_one i with hs | hs <;>
          cases D.orientation (D.crossing i s) <;> simp [hs]
      rw [foxDerivLaurentVec_wirtingerConjugate _ hε _ _ _ hsign, D.alexanderRelation_inr,
        D.alexanderWeight_of_not_isOver hoverF]
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul, eq_comm]

private theorem alexanderModuleMk_single {n : ℕ} (D : TauCeti.OrientedPDCode n)
    (g : Fin (4 * n) ⊕ Fin D.crossinglessComponentCount) :
    D.alexanderModuleMk (Pi.single g 1) = D.alexanderGenerator g := by
  rw [D.alexanderModuleMk_eq_linearCombination, Fintype.linearCombination_apply,
    Finset.sum_eq_single g (fun _ _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]; simp

/-- Explicit `ℤ[T;T⁻¹]`-linear isomorphism between the Fox Alexander module of the Wirtinger
presentation `wirtingerRelator D` and `D.AlexanderModule`. -/
def wirtingerAlexanderModuleEquiv {n : ℕ} (D : TauCeti.OrientedPDCode n) :
    FoxAlexanderModule (wirtingerRelator D) (wirtingerAbelianization D) ≃ₗ[ℤ[T;T⁻¹]]
      D.AlexanderModule := by
  let S := LinearMap.range
    (foxJacobianLaurent (wirtingerRelator D) (wirtingerAbelianization D))ᵀ.mulVecLin
  have hS : S = Submodule.span ℤ[T;T⁻¹] (Set.range D.alexanderRelation) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [show v = ∑ j, v j • Pi.single j (1 : ℤ[T;T⁻¹]) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨j, funext fun _ ↦ by simp [foxJacobianLaurent_wirtingerRelator]⟩)
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, funext fun _ ↦ by simp [foxJacobianLaurent_wirtingerRelator]⟩
  have harc (h : Fin (4 * n)) : S.mkQ (Pi.single (.inl (D.edgePair.val h)) 1) =
      S.mkQ (Pi.single (.inl h) 1) := by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hS]
    exact Submodule.subset_span ⟨.inl h, D.alexanderRelation_inl h⟩
  have hcross (i : Fin n) (slot : Fin 4) : S.mkQ (Pi.single (.inl (D.crossing i (slot + 2))) 1) =
      D.alexanderWeight i slot • S.mkQ (Pi.single (.inl (D.crossing i slot)) 1) +
        (1 - D.alexanderWeight i slot) • S.mkQ (Pi.single (.inl (D.crossing i (slot + 1))) 1) := by
    rw [← sub_eq_zero, ← sub_sub, ← map_smul, ← map_smul, ← map_sub, ← map_sub,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hS]
    exact Submodule.subset_span ⟨.inr (i, slot), D.alexanderRelation_inr i slot⟩
  refine LinearEquiv.ofLinearMap (S.liftQ D.alexanderModuleMk (by rw [hS, D.ker_alexanderModuleMk]))
    (D.alexanderLift (fun g ↦ S.mkQ (Pi.single g 1)) harc hcross) ?_ ?_
  · apply TauCeti.OrientedPDCode.AlexanderModule.hom_ext; intro g
    rw [LinearMap.comp_apply, LinearMap.id_apply, D.alexanderLift_alexanderGenerator,
      Submodule.mkQ_apply, Submodule.liftQ_apply, alexanderModuleMk_single]
  · apply S.linearMap_qext; apply LinearMap.pi_ext'; intro g; apply LinearMap.ext_ring
    change (D.alexanderLift _ harc hcross) (S.liftQ D.alexanderModuleMk _ (S.mkQ (Pi.single g 1))) =
      S.mkQ (Pi.single g 1)
    conv_lhs => rw [Submodule.mkQ_apply, Submodule.liftQ_apply, alexanderModuleMk_single]
    rw [D.alexanderLift_alexanderGenerator]

/-- Forward evaluation of `wirtingerAlexanderModuleEquiv` on quotient classes. -/
@[simp] theorem wirtingerAlexanderModuleEquiv_apply_mk {n : ℕ} (D : TauCeti.OrientedPDCode n)
    (v : Fin (4 * n) ⊕ Fin D.crossinglessComponentCount → ℤ[T;T⁻¹]) :
    wirtingerAlexanderModuleEquiv D (Submodule.Quotient.mk v :
      FoxAlexanderModule (wirtingerRelator D) (wirtingerAbelianization D)) =
      D.alexanderModuleMk v := by dsimp [wirtingerAlexanderModuleEquiv]; rfl

/-- Forward evaluation of `wirtingerAlexanderModuleEquiv` on coordinate generators. -/
theorem wirtingerAlexanderModuleEquiv_apply_single {n : ℕ} (D : TauCeti.OrientedPDCode n)
    (g : Fin (4 * n) ⊕ Fin D.crossinglessComponentCount) :
    wirtingerAlexanderModuleEquiv D (Submodule.Quotient.mk (Pi.single g 1) :
      FoxAlexanderModule (wirtingerRelator D) (wirtingerAbelianization D)) =
      D.alexanderGenerator g := by
  rw [wirtingerAlexanderModuleEquiv_apply_mk, alexanderModuleMk_single]

/-- Inverse evaluation of `wirtingerAlexanderModuleEquiv` on `D.alexanderGenerator`. -/
@[simp] theorem wirtingerAlexanderModuleEquiv_symm_apply_alexanderGenerator {n : ℕ}
    (D : TauCeti.OrientedPDCode n) (g : Fin (4 * n) ⊕ Fin D.crossinglessComponentCount) :
    (wirtingerAlexanderModuleEquiv D).symm (D.alexanderGenerator g) =
      (Submodule.Quotient.mk (Pi.single g 1) :
        FoxAlexanderModule (wirtingerRelator D) (wirtingerAbelianization D)) := by
  dsimp [wirtingerAlexanderModuleEquiv]; exact D.alexanderLift_alexanderGenerator _ _ _ g

/-- Equality of the `k`-th Fitting ideal of the Wirtinger Fox Alexander module with
`D.elementaryIdeal k`. -/
theorem foxAlexanderFittingIdeal_wirtinger {n : ℕ} (D : TauCeti.OrientedPDCode n) (k : ℕ) :
    foxAlexanderFittingIdeal (wirtingerRelator D) (wirtingerAbelianization D) k =
      D.elementaryIdeal k := by
  rw [foxAlexanderFittingIdeal, TauCeti.fittingIdeal_congr (wirtingerAlexanderModuleEquiv D) k,
    TauCeti.OrientedPDCode.elementaryIdeal_def]

/-- **Alexander Ideal and Elementary Fitting Invariance**: Tietze invariance, compatible
presentation invariance, Wirtinger identification, and Reidemeister invariance. -/
theorem alexanderIdeal_elementaryFitting_invariance :
    (∀ {α₁ α₂ : Type u} {β₁ β₂ : Type*} [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
        {r₁ : β₁ → FreeGroup α₁} {r₂ : β₂ → FreeGroup α₂}
        {ε₁ : FreeGroup α₁ →* Multiplicative ℤ} {ε₂ : FreeGroup α₂ →* Multiplicative ℤ},
        CompatibleTietzeEquiv (Set.range r₁) ε₁ (Set.range r₂) ε₂ →
        ∀ k : ℕ, foxAlexanderFittingIdeal r₁ ε₁ k = foxAlexanderFittingIdeal r₂ ε₂ k) ∧
    (∀ {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
        (r₁ : β₁ → FreeGroup α₁) (r₂ : β₂ → FreeGroup α₂)
        (ε₁ : FreeGroup α₁ →* Multiplicative ℤ) (ε₂ : FreeGroup α₂ →* Multiplicative ℤ),
        (∀ j, ε₁ (r₁ j) = 1) → ∀ (hR₂ : ∀ j, ε₂ (r₂ j) = 1)
          (e : PresentedGroup (Set.range r₁) ≃* PresentedGroup (Set.range r₂)),
        (∀ w : FreeGroup α₁, quotientAbelianization ε₂ (Set.forall_mem_range.2 hR₂)
          (e (PresentedGroup.mk (Set.range r₁) w)) = ε₁ w) →
        ∀ k : ℕ, foxAlexanderFittingIdeal r₁ ε₁ k = foxAlexanderFittingIdeal r₂ ε₂ k) ∧
    (∀ {n : ℕ} (D : TauCeti.OrientedPDCode n) (k : ℕ),
      foxAlexanderFittingIdeal (wirtingerRelator D) (wirtingerAbelianization D) k =
        D.elementaryIdeal k) ∧
    (∀ {n m : ℕ} {D : TauCeti.OrientedPDCode n} {D' : TauCeti.OrientedPDCode m},
      D.ReidemeisterEquiv D' → ∀ k : ℕ, D.elementaryIdeal k = D'.elementaryIdeal k) :=
  ⟨fun hT k ↦ foxAlexanderFittingIdeal_eq_of_compatibleTietzeEquiv hT k,
    fun _ _ _ _ hR₁ hR₂ e he k ↦ foxAlexanderFittingIdeal_eq_of_mulEquiv hR₁ hR₂ e he k,
    fun D k ↦ foxAlexanderFittingIdeal_wirtinger D k, fun h k ↦ h.elementaryIdeal_eq k⟩

/-! ## Section 3: Orientation Reversal, Knot Symmetry, and Torres–Seifert Unit Normalization -/

section TorresSeifertReciprocity

open TauCeti
open scoped Polynomial

/-- Reversing orientation conjugates every Alexander weight by `LaurentPolynomial.invert`. -/
theorem alexanderWeight_reverse {n : ℕ} (D : OrientedPDCode n) (i : Fin n) (slot : Fin 4) :
    D.reverse.alexanderWeight i slot = invert (D.alexanderWeight i slot) := by
  have hisOver : D.reverse.isOver i slot = D.isOver i slot := by
    rw [PDCode.isOver_def, PDCode.isOver_def, D.reverse_toPDCode]
  have hcr : D.reverse.crossing i slot = D.crossing i slot := by
    rw [PDCode.crossing_apply, PDCode.crossing_apply, D.reverse_toPDCode]
  by_cases ho : D.isOver i slot = true
  · rw [D.alexanderWeight_of_isOver ho, D.reverse.alexanderWeight_of_isOver (hisOver.trans ho),
      map_one]
  · have hoF := Bool.eq_false_iff.mpr ho
    rw [D.alexanderWeight_of_not_isOver hoF,
      D.reverse.alexanderWeight_of_not_isOver (hisOver.trans hoF),
      invert_T, hcr, D.reverse_orientation, D.crossingSign_reverse]
    cases D.orientation (D.crossing i slot) <;> simp

private lemma mem_span_pullback_ringEquiv {R α β γ : Type*} [CommRing R] (e : R ≃+* R) (ι : α ≃ β)
    (u₁ : γ → (α → R)) (u₂ : γ → (β → R)) (hrel : ∀ j a, u₂ j (ι a) = e (u₁ j a))
    {v : β → R} (hv : v ∈ Submodule.span R (Set.range u₂)) :
    (fun a ↦ e.symm (v (ι a))) ∈ Submodule.span R (Set.range u₁) := by
  let S₁ := Submodule.span R (Set.range u₁)
  let K : Submodule R (β → R) :=
    { carrier := {w | (fun a ↦ e.symm (w (ι a))) ∈ S₁}
      zero_mem' := by change (fun a ↦ e.symm (0 : R)) ∈ S₁; simp only [map_zero]; exact S₁.zero_mem
      add_mem' := fun {x y} hx hy ↦ by
        change (fun a ↦ e.symm (x (ι a) +
          y (ι a))) ∈ S₁; simp only [map_add]; exact S₁.add_mem hx hy
      smul_mem' := fun c {x} hx ↦ by
        change (fun a ↦ e.symm (c * x (ι a))) ∈ S₁; simp only [map_mul]; exact S₁.smul_mem _ hx }
  exact (Submodule.span_le.2 (by
    rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, funext fun a ↦ by simp [hrel]⟩) :
    Submodule.span R (Set.range u₂) ≤ K) hv

private theorem minorsIdeal_le_map_ringEquiv {R α β : Type*} [CommRing R]
    (e : R ≃+* R) (ι : α ≃ β) (p : ℕ) {N₁ : Submodule R (α → R)} {N₂ : Submodule R (β → R)}
    (hmem : ∀ v : β → R, v ∈ N₂ → (fun a ↦ e.symm (v (ι a))) ∈ N₁) :
    N₂.minorsIdeal p ≤ (N₁.minorsIdeal p).map e.toRingHom := by
  classical
  rw [Submodule.minorsIdeal_le_iff]; intro f v hv
  let Φ : (α → R) → (β → R) := fun w b ↦ e (w (ι.symm b))
  let f' : Fin p → Module.Dual R (α → R) := fun j ↦
    { toFun := fun w ↦ e.symm (f j (Φ w))
      map_add' := fun x y ↦ by
        rw [show Φ (x + y) = Φ x + Φ y from funext fun _ ↦ e.map_add _ _, map_add, e.symm.map_add]
      map_smul' := fun c x ↦ by
        rw [show Φ (c • x) = e c • Φ x from funext fun _ ↦ e.map_mul _ _, map_smul,
          smul_eq_mul, e.symm.map_mul, e.symm_apply_apply]; rfl }
  let v' : Fin p → (α → R) := fun i a ↦ e.symm (v i (ι a))
  have hdet : e ((Matrix.of fun i j ↦ f' j (v' i)).det) = (Matrix.of fun i j ↦ f j (v i)).det := by
    change e.toRingHom (Matrix.of fun i j ↦ f' j (v' i)).det = _; rw [RingHom.map_det]
    congr 1; ext i j
    have hΦv : Φ (v' i) = v i := funext fun b ↦ by simp [Φ, v']
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, f', hΦv]
  rw [← hdet]
  exact Ideal.mem_map_of_mem e.toRingHom (Submodule.det_mem_minorsIdeal f' fun i ↦ hmem _ (hv i))

private theorem minorsIdeal_eq_map_of_gen {R α β γ : Type*} [CommRing R]
    (e : R ≃+* R) (ι : α ≃ β) (u₁ : γ → (α → R)) (u₂ : γ → (β → R))
    (hrel : ∀ j a, u₂ j (ι a) = e (u₁ j a)) (p q : ℕ) (hpq : p = q) :
    (Submodule.span R (Set.range u₂)).minorsIdeal p =
      ((Submodule.span R (Set.range u₁)).minorsIdeal q).map e.toRingHom := by
  subst hpq
  refine le_antisymm (minorsIdeal_le_map_ringEquiv e ι p fun _ hv ↦
    mem_span_pullback_ringEquiv e ι u₁ u₂ hrel hv) ?_
  have hrel' : ∀ j b, u₁ j (ι.symm b) = e.symm (u₂ j b) := fun j b ↦ by
    have h := hrel j (ι.symm b); rw [Equiv.apply_symm_apply] at h; rw [h, e.symm_apply_apply]
  have h2 := Ideal.map_mono (minorsIdeal_le_map_ringEquiv e.symm ι.symm p fun _ hv ↦
    mem_span_pullback_ringEquiv e.symm ι.symm u₂ u₁ hrel' hv) (f := e.toRingHom)
  rw [Ideal.map_map] at h2
  have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id R := by ext x; simp
  simpa [hid] using h2

/-- Orientation reversal conjugates every elementary Fitting ideal of an oriented PD-code by
`LaurentPolynomial.invert`: `D.reverse.elementaryIdeal k = (D.elementaryIdeal k).map invert`. -/
theorem elementaryIdeal_reverse {n : ℕ} (D : OrientedPDCode n) (k : ℕ) :
    D.reverse.elementaryIdeal k =
      (D.elementaryIdeal k).map (LaurentPolynomial.invert (R := ℤ)).toRingHom := by
  let e : ℤ[T;T⁻¹] ≃+* ℤ[T;T⁻¹] := LaurentPolynomial.invert (R := ℤ)
  have hcc : D.reverse.crossinglessComponentCount = D.crossinglessComponentCount :=
    congrArg PDCode.crossinglessComponentCount D.reverse_toPDCode
  let ι := Equiv.sumCongr (Equiv.refl (Fin (4 * n))) (finCongr hcc.symm)
  have hι_inl (x : Fin (4 * n)) : ι (.inl x) = .inl x := by simp [ι, Equiv.sumCongr_apply]
  have hrel (j : Fin (4 * n) ⊕ Fin n × Fin 4) (g : Fin (4 * n) ⊕ Fin D.crossinglessComponentCount) :
      D.reverse.alexanderRelation j (ι g) = e (D.alexanderRelation j g) := by
    let T₁ := Fin (4 * n) ⊕ Fin D.crossinglessComponentCount
    let T₂ := Fin (4 * n) ⊕ Fin D.reverse.crossinglessComponentCount
    have hpt (x : Fin (4 * n)) : (Pi.single (.inl x) (1 : ℤ[T;T⁻¹]) : T₂ → ℤ[T;T⁻¹]) (ι g) =
        (Pi.single (.inl x) (1 : ℤ[T;T⁻¹]) : T₁ → ℤ[T;T⁻¹]) g := by
      by_cases hg : g = .inl x
      · subst hg; rw [hι_inl, Pi.single_eq_same, Pi.single_eq_same]
      · have hg' : ι g ≠ .inl x := fun h ↦ hg (ι.injective (h.trans (hι_inl x).symm))
        simp [Pi.single_eq_of_ne hg, Pi.single_eq_of_ne hg']
    have he_pt (x : Fin (4 * n)) : e ((Pi.single (.inl x) (1 : ℤ[T;T⁻¹]) : T₁ → ℤ[T;T⁻¹]) g) =
        (Pi.single (.inl x) (1 : ℤ[T;T⁻¹]) : T₁ → ℤ[T;T⁻¹]) g := by
      by_cases hg : g = .inl x <;> simp [hg]
    rcases j with h | ⟨i, slot⟩
    · have hep : D.reverse.edgePair.val h = D.edgePair.val h :=
        congrArg (fun E : PDCode n ↦ E.edgePair.val h) D.reverse_toPDCode
      simp only [OrientedPDCode.alexanderRelation_inl, hep, Pi.sub_apply, hpt, map_sub, he_pt]
    · have hcr (s : Fin 4) : D.reverse.crossing i s = D.crossing i s := by
        rw [PDCode.crossing_apply, PDCode.crossing_apply, D.reverse_toPDCode]
      simp only [OrientedPDCode.alexanderRelation_inr, hcr, alexanderWeight_reverse, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hpt, map_sub, map_mul, map_one, he_pt]; rfl
  rw [OrientedPDCode.elementaryIdeal_eq_minorsIdeal, OrientedPDCode.elementaryIdeal_eq_minorsIdeal]
  exact minorsIdeal_eq_map_of_gen e ι D.alexanderRelation D.reverse.alexanderRelation hrel _ _
    (congrArg (fun c ↦ 4 * n + c - k) hcc)

private lemma componentCount_mul_sigma_eq_mul_sigma_inv {n : ℕ}
    (b c : BraidGroup (n + 1)) (i : Fin n) :
    MarkovBraid.componentCount ⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩ =
      MarkovBraid.componentCount ⟨n, b * (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ := by
  simp only [MarkovBraid.componentCount, map_mul, map_inv, BraidGroup.permHom_sigma,
    BraidGroup.transposition_eq_swap, Equiv.swap_inv]

private lemma neg_one_pow_componentCount_skein_flip {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    (-1 : ℤ) ^ (MarkovBraid.componentCount ⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩ - 1) =
      -((-1 : ℤ) ^ (MarkovBraid.componentCount ⟨n, b * c⟩ - 1)) := by
  rw [show b * BraidGroup.sigma (n := n + 1) i * c =
      b * (BraidGroup.sigma (n := n + 1) i * (c * b)) * b⁻¹ by group,
    MarkovBraid.componentCount_conj, show b * c = b * (c * b) * b⁻¹ by group,
    MarkovBraid.componentCount_conj]
  let j : Fin (n + 1 - 1) := i; unfold MarkovBraid.componentCount
  rw [map_mul, BraidGroup.permHom_sigma, BraidGroup.transposition_eq_swap]
  set σ := BraidGroup.permHom (n + 1) (c * b)
  change (-1 : ℤ) ^ (orbitCount (Equiv.swap (BraidGroup.strand j)
    (BraidGroup.strandSucc j) * σ) - 1) = -((-1 : ℤ) ^ (orbitCount σ - 1))
  by_cases hcyc : σ.SameCycle (BraidGroup.strand j) (BraidGroup.strandSucc j)
  · rw [orbitCount_swap_mul_of_sameCycle (BraidGroup.strand_ne_strandSucc j) hcyc]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Equiv.Perm.orbitCount_pos σ).ne'
    rw [hk]; simp [pow_succ]
  · have h := orbitCount_swap_mul_add_one_of_not_sameCycle hcyc
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Equiv.Perm.orbitCount_pos
      (Equiv.swap (BraidGroup.strand j) (BraidGroup.strandSucc j) * σ)).ne'
    rw [hk, show orbitCount σ = k + 2 by omega]; simp [pow_succ]

private lemma componentCount_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    MarkovBraid.componentCount ⟨n + 1, BraidGroup.strandIncl b⟩ =
      MarkovBraid.componentCount ⟨n, b⟩ + 1 := by
  simp only [MarkovBraid.componentCount]
  exact (orbitCount_add_one_eq_of_semiconj (Fin.castSucc_injective _)
    (fun i ↦ (Fin.castSucc_lt_last i).ne) (fun _ hy ↦ Fin.eq_castSucc_of_ne_last hy)
    fun i ↦ (BraidGroup.permHom_strandIncl_castSucc b i).symm).symm

/-- **Normalized Burau–Conway sign-symmetry theorem**:
`invert (Δ_β(t)) = (-1)^(c(β) - 1) • Δ_β(t)` for every closed braid `β`. -/
theorem normalizedBurauAlexander_invert (β : MarkovBraid) :
    invert (β.normalizedBurauAlexander (genericUnit ℤ)) =
      (-1 : ℤ) ^ (β.componentCount - 1) • β.normalizedBurauAlexander (genericUnit ℤ) := by
  let s := genericUnit ℤ
  let G : MarkovBraid → ℤ[T;T⁻¹] := fun γ ↦
    (-1 : ℤ) ^ (γ.componentCount - 1) • invert (γ.normalizedBurauAlexander s)
  have hFG : (fun γ : MarkovBraid ↦ γ.normalizedBurauAlexander s) = G :=
    MarkovBraid.eq_of_skein (R := ℤ[T;T⁻¹]) (M := ℤ[T;T⁻¹]) 1
      (((s⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) - (s : ℤ[T;T⁻¹])) 0
      (fun _ _ h ↦ h.normalizedBurauAlexander_eq s)
      (fun _ _ h ↦ by dsimp only [G]; rw [h.componentCount_eq, h.normalizedBurauAlexander_eq s])
      (fun _ c i ↦ by simpa using MarkovBraid.normalizedBurauAlexander_skein 1 c i s)
      (fun _ c i ↦ by
        dsimp only [G]
        have hs := congrArg (LaurentPolynomial.invert (R := ℤ))
          (MarkovBraid.normalizedBurauAlexander_skein 1 c i s)
        have hsinv : invert (((s⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) - (s : ℤ[T;T⁻¹])) =
            -(((s⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) - (s : ℤ[T;T⁻¹])) := by
          simp [s, genericUnit_inv, genericUnit_val]
        simp only [one_mul, map_sub, map_mul, hsinv] at hs
        have hce := componentCount_mul_sigma_eq_mul_sigma_inv 1 c i
        have hfl := neg_one_pow_componentCount_skein_flip 1 c i
        simp only [one_mul, inv_one, Units.val_one, smul_eq_mul] at hce hfl ⊢
        rw [← hce, ← smul_sub, hs, hfl]; ring)
      (fun _ _ ↦ by simp [MarkovBraid.normalizedBurauAlexander_strandIncl])
      (fun _ _ ↦ by simp [G, MarkovBraid.normalizedBurauAlexander_strandIncl])
      (by simp [G, MarkovBraid.normalizedBurauAlexander_one_strand])
  have hmul := congrArg (fun p : ℤ[T;T⁻¹] ↦ (-1 : ℤ) ^ (β.componentCount - 1) • p) (congrFun hFG β)
  dsimp only [G] at hmul; rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at hmul
  exact hmul.symm

/-- **Normalized Burau evaluation at `1`** over an arbitrary commutative ring `R`:
`Δ_β(1) = 1` for knots (`c(β) = 1`) and `0` for multi-component links. -/
theorem normalizedBurauAlexander_one {R : Type*} [CommRing R] (β : MarkovBraid) :
    β.normalizedBurauAlexander (1 : Rˣ) = if β.componentCount = 1 then 1 else 0 := by
  let F : MarkovBraid → R := fun γ ↦ γ.normalizedBurauAlexander (1 : Rˣ)
  let G : MarkovBraid → R := fun γ ↦ if γ.componentCount = 1 then 1 else 0
  have hFG : F = G := MarkovBraid.eq_of_skein (R := R) (M := R) 1 0 0
    (fun _ _ h ↦ by dsimp only [F]; rw [h.normalizedBurauAlexander_eq])
    (fun _ _ h ↦ by dsimp only [G]; rw [h.componentCount_eq])
    (fun _ c i ↦ by
      have hs := MarkovBraid.normalizedBurauAlexander_skein 1 c i (1 : Rˣ)
      simp only [one_mul, inv_one, Units.val_one, sub_self, zero_mul] at hs; simpa [F] using hs)
    (fun _ c i ↦ by
      have hce := componentCount_mul_sigma_eq_mul_sigma_inv 1 c i
      simp only [one_mul] at hce; simp [G, hce])
    (fun _ _ ↦ by simp [F, MarkovBraid.normalizedBurauAlexander_strandIncl])
    (fun n b ↦ by
      dsimp only [G]; rw [zero_smul, componentCount_strandIncl]
      simp [MarkovBraid.componentCount, (Equiv.Perm.orbitCount_pos _).ne'])
    (by simp [F, G, MarkovBraid.normalizedBurauAlexander_one_strand])
  exact congrFun hFG β

open BraidGroup KnotTheory in
private lemma burauAlexander_figureEight {R : Type*} [CommRing R] (t : Rˣ) :
    MarkovBraid.burauAlexander (MarkovBraid.mk 2
      (BraidWord.toBraid (n := 3) [(0, 1), (1, -1), (0, 1), (1, -1)])) t =
      (t : R) * (-(t : R) + 3 - ((t⁻¹ : Rˣ) : R)) := by
  have hB0 : burauMatrix (t : R) (0 : Fin 2) = !![1 - (t : R), (t : R), 0; 1, 0, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [burauMatrix_apply, burauCol_apply,
      burauRow_apply, Fin.ext_iff, val_strand, val_strandSucc]
  have hB1i : (burauMatrix (t : R) (1 : Fin 2))⁻¹ =
      !![1, 0, 0; 0, 0, 1; 0, ((t⁻¹ : Rˣ) : R), 1 - ((t⁻¹ : Rˣ) : R)] := by
    rw [inv_burauMatrix t (1 : Fin (3 - 1))]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, burauCol_apply,
      burauRow_apply, Fin.ext_iff, val_strand, val_strandSucc]
  have hw : BraidWord.toBraid (n := 3) [(0, 1), (1, -1), (0, 1), (1, -1)] =
      sigma 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹ := by
    simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, Units.val_neg, Units.val_one]; group
  rw [MarkovBraid.burauAlexander_def, hw]; simp only [map_mul, map_inv]
  simp [Matrix.coe_units_inv, burau_sigma, coe_burauGL, hB0, hB1i, Matrix.det_fin_two]
  linear_combination t.mul_inv

/-- **Torres–Seifert Reciprocity and Unit Normalization**. -/
theorem alexanderPoly_symmetric_evalOne_pmOne :
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {g : ℕ} (V : Matrix ι ι ℤ),
      Fintype.card ι = 2 * g → invert (KnotTheory.alexander V) = KnotTheory.alexander V ∧
        eval₂ (RingHom.id ℤ) 1 (KnotTheory.alexander V) = (V - Vᵀ).det ∧
        (IsUnit (V - Vᵀ).det →
          (eval₂ (RingHom.id ℤ) 1 (KnotTheory.alexander V)).natAbs = 1)) ∧
    (∀ β : MarkovBraid, β.componentCount = 1 →
      invert (β.normalizedBurauAlexander (genericUnit ℤ)) =
        β.normalizedBurauAlexander (genericUnit ℤ) ∧
      β.normalizedBurauAlexander (1 : ℤˣ) = 1) ∧
    (KnotTheory.alexander KnotTheory.trefoilSeifertMatrix = T 1 - 1 + T (-1) ∧
      KnotTheory.alexander KnotTheory.figureEightSeifertMatrix = -T 1 + 3 - T (-1) ∧
      rightHandedTrefoilPDCode.elementaryIdeal 1 = Ideal.span {(T 1 - 1 + T (-1) : ℤ[T;T⁻¹])} ∧
      (BraidWord.closure (n := 3) [(0, 1), (1, -1), (0, 1), (1, -1)]).elementaryIdeal 1 =
        Ideal.span {(-T 1 + 3 - T (-1) : ℤ[T;T⁻¹])} ∧
      OrientedPDCode.positiveKink.elementaryIdeal 1 = ⊤) ∧
    (∀ {n : ℕ} (D : OrientedPDCode n) (k : ℕ),
      D.reverse.elementaryIdeal k =
        (D.elementaryIdeal k).map (LaurentPolynomial.invert (R := ℤ)).toRingHom) := by
  refine ⟨fun V hV ↦ ⟨KnotTheory.invert_alexander V hV, KnotTheory.eval₂_one_alexander V,
      fun hu ↦ ?_⟩, fun β hβ ↦ ⟨?_, ?_⟩,
    ⟨KnotTheory.alexander_trefoilSeifertMatrix, KnotTheory.alexander_figureEightSeifertMatrix,
      OrientedPDCode.elementaryIdeal_rightHandedTrefoilPDCode_one, ?_,
      OrientedPDCode.elementaryIdeal_positiveKink_one⟩, elementaryIdeal_reverse⟩
  · rw [KnotTheory.eval₂_one_alexander]; rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]
  · simp [normalizedBurauAlexander_invert β, hβ]
  · simp [normalizedBurauAlexander_one (R := ℤ) β, hβ]
  · let u := (isUnit_T (R := ℤ) 1).unit
    have hu : (u : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
    have hui : ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
      simpa [u] using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
    rw [BraidWord.elementaryIdeal_closure_one_eq_span_burauAlexander _,
      burauAlexander_figureEight u, hui, hu, ← hu]
    exact Ideal.span_singleton_mul_left_unit u.isUnit _

end TorresSeifertReciprocity

end KnotTheory.ZeckendorfTaitFox

end
