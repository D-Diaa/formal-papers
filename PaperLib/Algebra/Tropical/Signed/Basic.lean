module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Signed Tropical Numbers, Determinants, Monomial Lifts, and Cramer's Rule

Algebra, determinants, monomial lifts, and Cramer's rule for signed tropical numbers over an
ordered additive commutative monoid or group $R$, specialized over $\mathbb{R}$ under standard
Lean axioms.

## Main definitions

- `PaperLib.SignedTropical`, `PaperLib.SignedTropical.signVal`, `PaperLib.SignedTropical.modulus`,
  `PaperLib.SignedTropical.pos`, `PaperLib.SignedTropical.neg`, `PaperLib.SignedTropical.negSign`,
  `PaperLib.SignedTropical.mul`, `PaperLib.SignedTropical.inv`,
  `PaperLib.SignedTropical.maxModulus`, `PaperLib.SignedTropical.IsBalancedSum`,
  `PaperLib.SignedTropical.tropSum`, `PaperLib.SignedTropical.monomialLift`,
  `PaperLib.SignedTropical.signedLog`, `PaperLib.SignedTropical.signedMaxTropHyperplane`,
  `PaperLib.SignedTropical.signChart`, `PaperLib.SignedTropical.homogenize`,
  `PaperLib.SignedTropical.signedMaxTropHyperplaneAffine`, `PaperLib.SignedTropical.exampleLineApex`
- `PaperLib.Matrix.signedTropDetTerm`, `PaperLib.Matrix.signedTropDet`,
  `PaperLib.Matrix.IsSignedTropNonsingular`, `PaperLib.Matrix.signedTropCramerVec`

## Main results

- `PaperLib.Matrix.signedTropDet_swap_rows`,
  `PaperLib.Matrix.isSignedTropNonsingular_of_unique_max_modulus`,
  `PaperLib.Matrix.signedTropDet_fin_succ_last`,
  `PaperLib.Matrix.isBalancedSum_signedTropDet_fin_succ_last_iff`
- `PaperLib.SignedTropical.eventually_weighted_sum_sign_and_log`,
  `PaperLib.Matrix.eventually_det_monomialLift_sign`,
  `PaperLib.Matrix.eventually_det_monomialLift_sign_one`
- `PaperLib.Matrix.signedTropCramerVec_ne_zero`,
  `PaperLib.Matrix.signedTropCramerVec_isBalanced`, `PaperLib.Matrix.signedTropCramerVec_unique`,
  `PaperLib.SignedTropical.exampleLine_mem_posPos`,
  `PaperLib.SignedTropical.exampleLine_not_mem_posNeg`

## References

* M. Akian, S. Gaubert, A. Guterman, *Tropical Cramer determinants revisited*, Contemp. Math. 616
  (2014), 1–45, `doi:10.1090/conm/616/12324`.
* B. De Schutter, B. De Moor, *The QR Decomposition and the Singular Value Decomposition in the
  Symmetrized Max-Plus Algebra Revisited*, SIAM Rev. 44 (2002), 417–454,
  `doi:10.1137/s00361445024039`.
* D. Maclagan, B. Sturmfels, *Introduction to Tropical Geometry*, AMS, 2015,
  `doi:10.1090/gsm/161`.
* J. S. Golan, *Semirings and their Applications*, Kluwer, 1999,
  `doi:10.1007/978-94-015-9333-5`.
-/

public section

open scoped BigOperators
open Filter Topology

namespace PaperLib

/-! ### Signed Tropical Numbers -/

/-- A signed tropical number over `R`: either tropical zero (`zero`, representing $-\infty$) or a
nonzero element `of sign mod` with sign `sign : ℤˣ` ($\pm 1$) and modulus `mod : R`. -/
inductive SignedTropical (R : Type*) : Type _
  | zero : SignedTropical R
  | of (sign : ℤˣ) (mod : R) : SignedTropical R
  deriving DecidableEq

namespace SignedTropical

section Basic

variable {R : Type*}

/-- Tropical zero as the `Zero` instance on `SignedTropical R`. -/
instance instZero : Zero (SignedTropical R) := ⟨.zero⟩

/-- Default value on `SignedTropical R` is tropical zero. -/
instance instInhabited : Inhabited (SignedTropical R) := ⟨0⟩

/-- Multiplicative unit `of 1 0` on `SignedTropical R`. -/
instance instOne [Zero R] : One (SignedTropical R) := ⟨.of 1 0⟩

lemma zero_eq : (SignedTropical.zero : SignedTropical R) = 0 := by rfl
@[simp] lemma of_ne_zero (ε : ℤˣ) (a : R) : SignedTropical.of ε a ≠ 0 := fun h ↦ by cases h
@[simp] lemma zero_ne_of (ε : ℤˣ) (a : R) : (0 : SignedTropical R) ≠ SignedTropical.of ε a :=
  (of_ne_zero ε a).symm
lemma one_def [Zero R] : (1 : SignedTropical R) = SignedTropical.of 1 0 := by rfl

/-- `SignedTropical R` is nontrivial whenever `R` is nonempty. -/
instance instNontrivial [Nonempty R] : Nontrivial (SignedTropical R) :=
  let ⟨a⟩ := ‹Nonempty R›; ⟨⟨0, .of 1 a, zero_ne_of 1 a⟩⟩

/-- Integer sign of a signed tropical number: `0` for tropical zero and `(ε : ℤ)` for `of ε a`. -/
@[expose] def signVal : SignedTropical R → ℤ | .zero => 0 | .of ε _ => (ε : ℤ)

/-- Modulus of a signed tropical number in `WithBot R`: `⊥` for `zero` and `↑a` for `of ε a`. -/
@[expose] def modulus : SignedTropical R → WithBot R | .zero => ⊥ | .of _ a => (a : WithBot R)

/-- Positive signed tropical number with modulus `a`. -/
@[expose] def pos (a : R) : SignedTropical R := .of 1 a

/-- Negative signed tropical number with modulus `a`. -/
@[expose] def neg (a : R) : SignedTropical R := .of (-1) a

/-- Sign negation on `SignedTropical R`: fixes `0` and maps `of ε a` to `of (-ε) a`. -/
@[expose] def negSign : SignedTropical R → SignedTropical R | .zero => .zero | .of ε a => .of (-ε) a

@[simp] lemma signVal_zero : (0 : SignedTropical R).signVal = 0 := by rfl
@[simp] lemma signVal_of (ε : ℤˣ) (a : R) : (SignedTropical.of ε a).signVal = (ε : ℤ) := rfl
@[simp] lemma signVal_pos (a : R) : (pos a).signVal = 1 := rfl
@[simp] lemma signVal_neg (a : R) : (neg a).signVal = -1 := rfl
@[simp] lemma signVal_one [Zero R] : (1 : SignedTropical R).signVal = 1 := by rfl
@[simp] lemma modulus_zero : (0 : SignedTropical R).modulus = ⊥ := by rfl
@[simp] lemma modulus_of (ε : ℤˣ) (a : R) : (SignedTropical.of ε a).modulus = (a : WithBot R) := rfl
@[simp] lemma modulus_pos (a : R) : (pos a).modulus = (a : WithBot R) := rfl
@[simp] lemma modulus_neg (a : R) : (neg a).modulus = (a : WithBot R) := rfl
@[simp] lemma modulus_one [Zero R] : (1 : SignedTropical R).modulus = ((0 : R) : WithBot R) := by
  rfl
@[simp] lemma negSign_zero : (0 : SignedTropical R).negSign = 0 := by rfl
@[simp] lemma negSign_of (ε : ℤˣ) (a : R) : (SignedTropical.of ε a).negSign = .of (-ε) a := rfl
@[simp] lemma negSign_pos (a : R) : (pos a).negSign = neg a := rfl
@[simp] lemma negSign_neg (a : R) : (neg a).negSign = pos a := by simp [pos, neg, negSign]
@[simp] lemma negSign_negSign (x : SignedTropical R) : x.negSign.negSign = x := by
  cases x with | zero => rfl | of ε a => simp [negSign]
@[simp] lemma signVal_negSign (x : SignedTropical R) : x.negSign.signVal = -x.signVal := by
  cases x <;> simp [zero_eq]
@[simp] lemma modulus_negSign (x : SignedTropical R) : x.negSign.modulus = x.modulus := by
  cases x <;> rfl
@[simp] lemma negSign_eq_zero_iff {x : SignedTropical R} : x.negSign = 0 ↔ x = 0 := by
  cases x <;> simp [zero_eq]
lemma eq_zero_iff_modulus_eq_bot {x : SignedTropical R} : x = 0 ↔ x.modulus = ⊥ := by
  cases x <;> simp [zero_eq]
lemma eq_zero_iff_signVal_eq_zero {x : SignedTropical R} : x = 0 ↔ x.signVal = 0 := by
  cases x with | zero => simp [zero_eq] | of ε a => simp [Units.ne_zero ε]

lemma signVal_eq_one_or_neg_one {x : SignedTropical R} (hx : x ≠ 0) :
    x.signVal = 1 ∨ x.signVal = -1 := by
  cases x with
  | zero => exact (hx rfl).elim
  | of ε _ => rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

lemma ext_signVal_modulus {x y : SignedTropical R} (hs : x.signVal = y.signVal)
    (hm : x.modulus = y.modulus) : x = y := by
  cases x with
  | zero => cases y with | zero => rfl | of _ _ => simp [zero_eq] at hm
  | of ε a =>
    cases y with
    | zero => simp [zero_eq] at hm
    | of δ b =>
      simp only [signVal_of, Units.val_inj] at hs
      simp only [modulus_of, WithBot.coe_inj] at hm
      rw [hs, hm]

lemma exists_of_ne_zero {x : SignedTropical R} (hx : x ≠ 0) : ∃ (ε : ℤˣ) (a : R), x = .of ε a := by
  cases x with | zero => exact (hx rfl).elim | of ε a => exact ⟨ε, a, rfl⟩

end Basic

section Monoid

variable {R : Type*} [AddCommMonoid R]

/-- Tropical multiplication on `SignedTropical R`: `0` absorbs, and `of ε a * of δ b =
of (ε * δ) (a + b)`. -/
@[expose] def mul : SignedTropical R → SignedTropical R → SignedTropical R
  | .zero, _ => .zero
  | _, .zero => .zero
  | .of ε a, .of δ b => .of (ε * δ) (a + b)

/-- `CommMonoidWithZero` structure on `SignedTropical R` for an additive commutative monoid `R`. -/
instance instCommMonoidWithZero : CommMonoidWithZero (SignedTropical R) where
  mul := SignedTropical.mul
  mul_assoc x y z := by
    cases x <;> cases y <;> cases z <;>
      first | rfl | exact congrArg₂ SignedTropical.of (mul_assoc _ _ _) (add_assoc _ _ _)
  one := 1
  one_mul x := by
    cases x with | zero => rfl | of ε a => exact congrArg₂ _ (one_mul ε) (zero_add a)
  mul_one x := by
    cases x with | zero => rfl | of ε a => exact congrArg₂ _ (mul_one ε) (add_zero a)
  mul_comm x y := by
    cases x <;> cases y <;>
      first | rfl | exact congrArg₂ SignedTropical.of (mul_comm _ _) (add_comm _ _)
  zero := 0
  zero_mul x := by cases x <;> rfl
  mul_zero x := by cases x <;> rfl

@[simp] lemma of_mul_of (ε δ : ℤˣ) (a b : R) :
    SignedTropical.of ε a * SignedTropical.of δ b = SignedTropical.of (ε * δ) (a + b) := by rfl
@[simp] lemma signVal_mul (x y : SignedTropical R) : (x * y).signVal = x.signVal * y.signVal := by
  cases x <;> cases y <;> simp [zero_eq]
@[simp] lemma modulus_mul (x y : SignedTropical R) : (x * y).modulus = x.modulus + y.modulus := by
  cases x <;> cases y <;> simp [zero_eq, WithBot.coe_add]
@[simp] lemma negSign_mul_left (x y : SignedTropical R) : x.negSign * y = (x * y).negSign := by
  cases x <;> cases y <;> simp [zero_eq]
@[simp] lemma mul_negSign_right (x y : SignedTropical R) : x * y.negSign = (x * y).negSign := by
  cases x <;> cases y <;> simp [zero_eq]
lemma negSign_eq_neg_one_mul (x : SignedTropical R) :
    x.negSign = SignedTropical.of (-1) 0 * x := by cases x <;> simp [zero_eq]

/-- `SignedTropical R` has no zero divisors. -/
instance instNoZeroDivisors : NoZeroDivisors (SignedTropical R) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    cases x with
    | zero => exact Or.inl rfl
    | of _ _ => cases y with | zero => exact Or.inr rfl | of _ _ => simp at h

@[simp] lemma signVal_prod {ι : Type*} (s : Finset ι) (f : ι → SignedTropical R) :
    (∏ i ∈ s, f i).signVal = ∏ i ∈ s, (f i).signVal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.prod_insert ha, ih]

@[simp] lemma modulus_prod {ι : Type*} (s : Finset ι) (f : ι → SignedTropical R) :
    (∏ i ∈ s, f i).modulus = ∑ i ∈ s, (f i).modulus := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.prod_insert ha, Finset.sum_insert ha, ih]

end Monoid

section Group

variable {R : Type*} [AddCommGroup R]

/-- Multiplicative inverse on `SignedTropical R`: fixes `0` and maps `of ε a` to `of ε (-a)`. -/
@[expose] def inv : SignedTropical R → SignedTropical R | .zero => .zero | .of ε a => .of ε (-a)

/-- `CommGroupWithZero` structure on `SignedTropical R` for an additive commutative group `R`. -/
instance instCommGroupWithZero : CommGroupWithZero (SignedTropical R) where
  inv := SignedTropical.inv
  inv_zero := rfl
  mul_inv_cancel x hx := by
    cases x with
    | zero => exact (hx rfl).elim | of ε a =>
      change SignedTropical.of (ε * ε) (a + -a) = SignedTropical.of 1 0
      rw [Int.units_mul_self, add_neg_cancel]
  exists_pair_ne := ⟨0, 1, zero_ne_of 1 0⟩

@[simp] lemma inv_of (ε : ℤˣ) (a : R) : (SignedTropical.of ε a)⁻¹ = SignedTropical.of ε (-a) := by
  rfl
@[simp] lemma signVal_inv (x : SignedTropical R) : x⁻¹.signVal = x.signVal := by cases x <;> rfl
lemma modulus_inv_of (ε : ℤˣ) (a : R) :
    (SignedTropical.of ε a)⁻¹.modulus = ((-a : R) : WithBot R) := by rfl
@[simp] lemma inv_negSign (x : SignedTropical R) : x.negSign⁻¹ = x⁻¹.negSign := by cases x <;> rfl

end Group

section TropSum

variable {R : Type*} [LinearOrder R] {ι : Type*} [Fintype ι]

/-- Maximum modulus attained among a finite family `f : ι → SignedTropical R` in `WithBot R`. -/
def maxModulus (f : ι → SignedTropical R) : WithBot R := Finset.univ.sup fun i ↦ (f i).modulus

lemma maxModulus_def (f : ι → SignedTropical R) :
    maxModulus f = Finset.univ.sup fun i ↦ (f i).modulus := by rfl

lemma modulus_le_maxModulus (f : ι → SignedTropical R) (i : ι) : (f i).modulus ≤ maxModulus f :=
  Finset.le_sup (f := fun j ↦ (f j).modulus) (Finset.mem_univ i)

lemma maxModulus_eq_bot_iff (f : ι → SignedTropical R) : maxModulus f = ⊥ ↔ ∀ i, f i = 0 := by
  simp [maxModulus, Finset.sup_eq_bot_iff, eq_zero_iff_modulus_eq_bot]

lemma exists_modulus_eq_maxModulus {f : ι → SignedTropical R} (hf : ∃ i, f i ≠ 0) :
    ∃ i, (f i).modulus = maxModulus f := by
  classical
  have hne : (Finset.univ : Finset ι).Nonempty := let ⟨i, _⟩ := hf; ⟨i, Finset.mem_univ i⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j ↦ (f j).modulus)
  exact ⟨i, hi.symm⟩

/-- A finite signed tropical sum is *balanced* if either every term is `0` or the maximum modulus
is attained by both a positive term and a negative term. -/
def IsBalancedSum (f : ι → SignedTropical R) : Prop :=
  (∀ i, f i = 0) ∨
    ((∃ i, (f i).modulus = maxModulus f ∧ (f i).signVal = 1) ∧
     (∃ j, (f j).modulus = maxModulus f ∧ (f j).signVal = -1))

lemma isBalancedSum_def (f : ι → SignedTropical R) :
    IsBalancedSum f ↔
      (∀ i, f i = 0) ∨
        ((∃ i, (f i).modulus = maxModulus f ∧ (f i).signVal = 1) ∧
         (∃ j, (f j).modulus = maxModulus f ∧ (f j).signVal = -1)) := Iff.rfl

lemma not_isBalancedSum_iff (f : ι → SignedTropical R) :
    ¬ IsBalancedSum f ↔
      ∃ s : SignedTropical R, s ≠ 0 ∧ s.modulus = maxModulus f ∧
        (∃ i, f i = s) ∧ ∀ j, (f j).modulus = maxModulus f → f j = s := by
  constructor
  · intro hnb
    have hnz : ∃ i, f i ≠ 0 := by by_contra h; push Not at h; exact hnb (Or.inl h)
    obtain ⟨i₀, hi₀⟩ := exists_modulus_eq_maxModulus hnz
    have hfi₀_ne : f i₀ ≠ 0 := fun h0 ↦ by
      have hbot : maxModulus f = ⊥ := by rw [← hi₀, h0, modulus_zero]
      obtain ⟨j, hj⟩ := hnz; exact hj ((maxModulus_eq_bot_iff f).mp hbot j)
    refine ⟨f i₀, hfi₀_ne, hi₀, ⟨i₀, rfl⟩, fun j hj ↦ ?_⟩
    have hfj_ne : f j ≠ 0 := fun h0 ↦
      hfi₀_ne ((maxModulus_eq_bot_iff f).mp (by rw [← hj, h0, modulus_zero]) i₀)
    have hsign : (f j).signVal = (f i₀).signVal := by
      rcases signVal_eq_one_or_neg_one hfi₀_ne with h1 | h1 <;>
        rcases signVal_eq_one_or_neg_one hfj_ne with h2 | h2
      · rw [h2, h1]
      · exact (hnb (Or.inr ⟨⟨i₀, hi₀, h1⟩, ⟨j, hj, h2⟩⟩)).elim
      · exact (hnb (Or.inr ⟨⟨j, hj, h2⟩, ⟨i₀, hi₀, h1⟩⟩)).elim
      · rw [h2, h1]
    exact ext_signVal_modulus hsign (hj.trans hi₀.symm)
  · rintro ⟨s, hs, _, ⟨i₀, hi₀⟩, hall⟩ (h0 | ⟨⟨i, hi, his⟩, ⟨j, hj, hjs⟩⟩)
    · exact hs (hi₀ ▸ h0 i₀)
    · rw [hall i hi] at his; rw [hall j hj] at hjs; omega

/-- The signed tropical sum of a finite family `f : ι → SignedTropical R`: returns `0` when the
sum is balanced, and otherwise returns the unique nonzero element attaining `maxModulus f`. -/
noncomputable def tropSum (f : ι → SignedTropical R) : SignedTropical R := by
  classical
  exact if h : IsBalancedSum f then 0 else ((not_isBalancedSum_iff f).mp h).choose

lemma tropSum_of_isBalancedSum {f : ι → SignedTropical R} (h : IsBalancedSum f) :
    tropSum f = 0 := by classical simp [tropSum, h]

lemma tropSum_spec {f : ι → SignedTropical R} (h : ¬ IsBalancedSum f) :
    tropSum f ≠ 0 ∧ (tropSum f).modulus = maxModulus f ∧
      (∃ i, f i = tropSum f) ∧ ∀ j, (f j).modulus = maxModulus f → f j = tropSum f := by
  classical
  rw [show tropSum f = ((not_isBalancedSum_iff f).mp h).choose by simp [tropSum, h]]
  exact ((not_isBalancedSum_iff f).mp h).choose_spec

@[simp] lemma tropSum_eq_zero_iff (f : ι → SignedTropical R) :
    tropSum f = 0 ↔ IsBalancedSum f := by
  by_cases h : IsBalancedSum f
  · simp [tropSum_of_isBalancedSum h, h]
  · simp [h, (tropSum_spec h).1]

lemma tropSum_eq_of_not_isBalancedSum {f : ι → SignedTropical R} {s : SignedTropical R}
    (h : ¬ IsBalancedSum f) (i : ι) (hi : (f i).modulus = maxModulus f) (hfi : f i = s) :
    tropSum f = s := by rw [← hfi]; exact ((tropSum_spec h).2.2.2 i hi).symm

lemma tropSum_eq_of_unique_max {f : ι → SignedTropical R} {i₀ : ι} (h0 : f i₀ ≠ 0)
    (hmax : ∀ j, j ≠ i₀ → (f j).modulus < (f i₀).modulus) :
    tropSum f = f i₀ := by
  have hm : maxModulus f = (f i₀).modulus :=
    le_antisymm (Finset.sup_le fun j _ ↦ by
      by_cases hj : j = i₀
      · rw [hj]
      · exact (hmax j hj).le) (modulus_le_maxModulus f i₀)
  have hnb : ¬ IsBalancedSum f := (not_isBalancedSum_iff f).mpr
    ⟨f i₀, h0, hm.symm, ⟨i₀, rfl⟩, fun j hj ↦ by
      by_cases hji : j = i₀
      · rw [hji]
      · exact ((hmax j hji).ne (hj.trans hm)).elim⟩
  exact tropSum_eq_of_not_isBalancedSum hnb i₀ hm.symm rfl

lemma maxModulus_congr_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (f : ι → SignedTropical R) : maxModulus (f ∘ e) = maxModulus f := by
  simp only [maxModulus, Function.comp_apply]
  exact le_antisymm
    (Finset.sup_le fun _ _ ↦ Finset.le_sup (f := fun j ↦ (f j).modulus) (Finset.mem_univ _))
    (Finset.sup_le fun j _ ↦ by
      simpa using Finset.le_sup (f := fun i ↦ (f (e i)).modulus) (Finset.mem_univ (e.symm j)))

lemma isBalancedSum_congr_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (f : ι → SignedTropical R) : IsBalancedSum (f ∘ e) ↔ IsBalancedSum f := by
  simp only [IsBalancedSum, Function.comp_apply, maxModulus_congr_equiv]
  constructor
  · rintro (h0 | ⟨⟨i, hi, his⟩, ⟨j, hj, hjs⟩⟩)
    · exact Or.inl fun j ↦ by simpa using h0 (e.symm j)
    · exact Or.inr ⟨⟨e i, hi, his⟩, ⟨e j, hj, hjs⟩⟩
  · rintro (h0 | ⟨⟨i, hi, his⟩, ⟨j, hj, hjs⟩⟩)
    · exact Or.inl fun i ↦ h0 (e i)
    · exact Or.inr ⟨⟨e.symm i, by simpa using hi, by simpa using his⟩,
        ⟨e.symm j, by simpa using hj, by simpa using hjs⟩⟩

lemma tropSum_congr_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (f : ι → SignedTropical R) : tropSum (f ∘ e) = tropSum f := by
  by_cases hb : IsBalancedSum f
  · rw [tropSum_of_isBalancedSum hb,
      tropSum_of_isBalancedSum ((isBalancedSum_congr_equiv e f).mpr hb)]
  · have hb' : ¬ IsBalancedSum (f ∘ e) := fun h ↦ hb ((isBalancedSum_congr_equiv e f).mp h)
    obtain ⟨_, hms, ⟨i, hi⟩, _⟩ := tropSum_spec hb
    exact tropSum_eq_of_not_isBalancedSum hb' (e.symm i) (by simp [maxModulus_congr_equiv, hi, hms])
      (by simp [hi])

lemma maxModulus_negSign (f : ι → SignedTropical R) :
    maxModulus (fun i ↦ (f i).negSign) = maxModulus f := by simp [maxModulus]

lemma isBalancedSum_negSign (f : ι → SignedTropical R) :
    IsBalancedSum (fun i ↦ (f i).negSign) ↔ IsBalancedSum f := by
  simp only [IsBalancedSum, maxModulus_negSign, modulus_negSign, signVal_negSign,
    negSign_eq_zero_iff]
  constructor
  · rintro (h0 | ⟨⟨i, hi, his⟩, ⟨j, hj, hjs⟩⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨⟨j, hj, by omega⟩, ⟨i, hi, by omega⟩⟩
  · rintro (h0 | ⟨⟨i, hi, his⟩, ⟨j, hj, hjs⟩⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨⟨j, hj, by omega⟩, ⟨i, hi, by omega⟩⟩

lemma tropSum_negSign (f : ι → SignedTropical R) :
    tropSum (fun i ↦ (f i).negSign) = (tropSum f).negSign := by
  by_cases hb : IsBalancedSum f
  · rw [tropSum_of_isBalancedSum hb, tropSum_of_isBalancedSum ((isBalancedSum_negSign f).mpr hb),
      negSign_zero]
  · have hb' : ¬ IsBalancedSum (fun i ↦ (f i).negSign) :=
      fun h ↦ hb ((isBalancedSum_negSign f).mp h)
    obtain ⟨_, hms, ⟨i, hi⟩, _⟩ := tropSum_spec hb
    exact tropSum_eq_of_not_isBalancedSum hb' i
      (by simp [maxModulus_negSign, hi, hms]) (by simp [hi])

private lemma maxModulus_prod_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (g : ι₁ → ι₂ → SignedTropical R) (hrow : ∀ i, (∀ j, g i j = 0) ∨ ¬ IsBalancedSum (g i)) :
    maxModulus (fun p : ι₁ × ι₂ ↦ g p.1 p.2) = maxModulus (fun i : ι₁ ↦ tropSum (g i)) := by
  apply le_antisymm
  · refine Finset.sup_le fun p _ ↦ ?_
    have hrm : (tropSum (g p.1)).modulus = maxModulus (g p.1) := by
      rcases hrow p.1 with h0 | hnb
      · rw [tropSum_of_isBalancedSum (Or.inl h0), modulus_zero,
          (maxModulus_eq_bot_iff (g p.1)).mpr h0]
      · exact (tropSum_spec hnb).2.1
    exact (modulus_le_maxModulus (g p.1) p.2).trans
      (hrm.symm.trans_le (modulus_le_maxModulus (fun i ↦ tropSum (g i)) p.1))
  · refine Finset.sup_le fun i _ ↦ ?_
    dsimp only
    rcases hrow i with h0 | hnb
    · rw [tropSum_of_isBalancedSum (Or.inl h0), modulus_zero]; exact bot_le
    · obtain ⟨_, _, ⟨j, hj⟩, _⟩ := tropSum_spec hnb
      rw [← hj]; exact modulus_le_maxModulus (fun p : ι₁ × ι₂ ↦ g p.1 p.2) (i, j)

lemma isBalancedSum_prod_of_row_all_zero_or_unbalanced {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (g : ι₁ → ι₂ → SignedTropical R) (hrow : ∀ i, (∀ j, g i j = 0) ∨ ¬ IsBalancedSum (g i)) :
    IsBalancedSum (fun p : ι₁ × ι₂ ↦ g p.1 p.2) ↔ IsBalancedSum (fun i : ι₁ ↦ tropSum (g i)) := by
  have hmax := maxModulus_prod_eq g hrow
  have hmatch : ∀ i j, (g i j).modulus = maxModulus (fun p : ι₁ × ι₂ ↦ g p.1 p.2) →
      (g i j).signVal ≠ 0 → (tropSum (g i)).modulus = maxModulus (fun k ↦ tropSum (g k)) ∧
        (tropSum (g i)).signVal = (g i j).signVal := fun i j hmj hsj ↦ by
    have hnb : ¬ IsBalancedSum (g i) :=
      (hrow i).resolve_left fun h0 ↦ hsj (by rw [h0 j, signVal_zero])
    have hrm := (tropSum_spec hnb).2.1
    have heq : maxModulus (g i) = maxModulus (fun k ↦ tropSum (g k)) :=
      le_antisymm (hrm ▸ modulus_le_maxModulus (fun k ↦ tropSum (g k)) i)
        (by rw [← hmax, ← hmj]; exact modulus_le_maxModulus (g i) j)
    exact ⟨by rw [hrm, heq], by rw [(tropSum_spec hnb).2.2.2 j (by rw [hmj, hmax, ← heq])]⟩
  have hlift : ∀ i, ((tropSum (g i)).modulus = maxModulus (fun k ↦ tropSum (g k))) →
      (tropSum (g i)).signVal ≠ 0 →
      ∃ j, (g i j).modulus = maxModulus (fun p : ι₁ × ι₂ ↦ g p.1 p.2) ∧
        (g i j).signVal = (tropSum (g i)).signVal := fun i hm hs ↦ by
    have hnb : ¬ IsBalancedSum (g i) := (hrow i).resolve_left fun h0 ↦
      hs (by rw [tropSum_of_isBalancedSum (Or.inl h0), signVal_zero])
    obtain ⟨_, _, ⟨j, hj⟩, _⟩ := tropSum_spec hnb
    exact ⟨j, by rw [hj, hm, hmax], by rw [hj]⟩
  constructor
  · rintro (h0 | ⟨⟨⟨i₁, j₁⟩, hm₁, hs₁⟩, ⟨⟨i₂, j₂⟩, hm₂, hs₂⟩⟩)
    · exact Or.inl fun i ↦ tropSum_of_isBalancedSum (Or.inl fun j ↦ h0 (i, j))
    · dsimp only at hm₁ hs₁ hm₂ hs₂
      obtain ⟨h1m, h1s⟩ := hmatch i₁ j₁ hm₁ (by omega)
      obtain ⟨h2m, h2s⟩ := hmatch i₂ j₂ hm₂ (by omega)
      exact Or.inr ⟨⟨i₁, h1m, h1s.trans hs₁⟩, ⟨i₂, h2m, h2s.trans hs₂⟩⟩
  · rintro (h0 | ⟨⟨i₁, hm₁, hs₁⟩, ⟨i₂, hm₂, hs₂⟩⟩)
    · exact Or.inl fun p ↦ (hrow p.1).elim (fun hp0 ↦ hp0 p.2) fun hnb ↦
        ((tropSum_spec hnb).1 (h0 p.1)).elim
    · dsimp only at hm₁ hs₁ hm₂ hs₂
      obtain ⟨j₁, hj1m, hj1s⟩ := hlift i₁ hm₁ (by omega)
      obtain ⟨j₂, hj2m, hj2s⟩ := hlift i₂ hm₂ (by omega)
      exact Or.inr ⟨⟨(i₁, j₁), hj1m, hj1s.trans hs₁⟩, ⟨(i₂, j₂), hj2m, hj2s.trans hs₂⟩⟩

lemma tropSum_prod_of_row_all_zero_or_unbalanced {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (g : ι₁ → ι₂ → SignedTropical R) (hrow : ∀ i, (∀ j, g i j = 0) ∨ ¬ IsBalancedSum (g i)) :
    tropSum (fun p : ι₁ × ι₂ ↦ g p.1 p.2) = tropSum (fun i : ι₁ ↦ tropSum (g i)) := by
  by_cases hb : IsBalancedSum (fun i : ι₁ ↦ tropSum (g i))
  · rw [tropSum_of_isBalancedSum hb,
      tropSum_of_isBalancedSum ((isBalancedSum_prod_of_row_all_zero_or_unbalanced g hrow).mpr hb)]
  · have hb' : ¬ IsBalancedSum (fun p : ι₁ × ι₂ ↦ g p.1 p.2) :=
      fun h ↦ hb ((isBalancedSum_prod_of_row_all_zero_or_unbalanced g hrow).mp h)
    obtain ⟨hne, hms, ⟨i, hi⟩, _⟩ := tropSum_spec hb
    have hnbi : ¬ IsBalancedSum (g i) := (hrow i).resolve_left fun h0 ↦
      hne (by rw [← hi, tropSum_of_isBalancedSum (Or.inl h0)])
    obtain ⟨_, _, ⟨j, hj⟩, _⟩ := tropSum_spec hnbi
    exact tropSum_eq_of_not_isBalancedSum hb' (i, j)
      (by dsimp only; rw [maxModulus_prod_eq g hrow, hj, hi, hms]) (by dsimp only; rw [hj, hi])

end TropSum

section TropSumSmul

variable {R : Type*} [LinearOrder R] [AddCommMonoid R] [IsOrderedCancelAddMonoid R]
  {ι : Type*} [Fintype ι]

lemma maxModulus_smul {c : SignedTropical R} (hc : c ≠ 0) (f : ι → SignedTropical R) :
    maxModulus (fun i ↦ c * f i) = c.modulus + maxModulus f := by
  obtain ⟨ε, a, rfl⟩ := exists_of_ne_zero hc
  apply le_antisymm
  · exact Finset.sup_le fun i _ ↦ (modulus_mul _ _).trans_le
      (add_le_add_right (modulus_le_maxModulus f i) _)
  · by_cases h0 : ∀ i, f i = 0
    · rw [(maxModulus_eq_bot_iff f).mpr h0, WithBot.add_bot]; exact bot_le
    · push Not at h0
      obtain ⟨i, hi⟩ := exists_modulus_eq_maxModulus h0
      rw [← hi, ← modulus_mul]; exact modulus_le_maxModulus (fun j ↦ SignedTropical.of ε a * f j) i

lemma isBalancedSum_smul {c : SignedTropical R} (hc : c ≠ 0) (f : ι → SignedTropical R) :
    IsBalancedSum (fun i ↦ c * f i) ↔ IsBalancedSum f := by
  obtain ⟨ε, a, rfl⟩ := exists_of_ne_zero hc
  have hmod_iff : ∀ i, (SignedTropical.of ε a * f i).modulus =
      maxModulus (fun j ↦ SignedTropical.of ε a * f j) ↔ (f i).modulus = maxModulus f := by
    intro i
    rw [maxModulus_smul (of_ne_zero ε a), modulus_mul, modulus_of]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    cases hm : (f i).modulus with
    | bot => cases hM : maxModulus f with
      | bot => rfl
      | coe m => simp [hm, hM, ← WithBot.coe_add] at h
    | coe x => cases hM : maxModulus f with
      | bot => simp [hm, hM, ← WithBot.coe_add] at h
      | coe m =>
        simp only [hm, hM, ← WithBot.coe_add, WithBot.coe_inj] at h
        exact congrArg WithBot.some (add_left_cancel h)
  simp only [IsBalancedSum, mul_eq_zero, of_ne_zero, false_or, hmod_iff, signVal_mul, signVal_of]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
    constructor <;> rintro (h0 | ⟨⟨i, hi, his⟩, ⟨j, hj, hjs⟩⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨⟨j, hj, by omega⟩, ⟨i, hi, by omega⟩⟩
    · exact Or.inl h0
    · exact Or.inr ⟨⟨j, hj, by omega⟩, ⟨i, hi, by omega⟩⟩

lemma tropSum_smul (c : SignedTropical R) (f : ι → SignedTropical R) :
    tropSum (fun i ↦ c * f i) = c * tropSum f := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_mul]; exact tropSum_of_isBalancedSum (Or.inl fun _ ↦ rfl)
  · by_cases hb : IsBalancedSum f
    · rw [tropSum_of_isBalancedSum hb, mul_zero,
        tropSum_of_isBalancedSum ((isBalancedSum_smul hc f).mpr hb)]
    · have hb' : ¬ IsBalancedSum (fun i ↦ c * f i) := fun h ↦ hb ((isBalancedSum_smul hc f).mp h)
      obtain ⟨_, hms, ⟨i, hi⟩, _⟩ := tropSum_spec hb
      exact tropSum_eq_of_not_isBalancedSum hb' i (by rw [maxModulus_smul hc, modulus_mul, hi, hms])
        (by rw [hi])

end TropSumSmul

end SignedTropical

/-! ### Signed Tropical Determinant -/

namespace Matrix

section SignedTropDet

variable {R : Type*} {q : Type*} [Fintype q] [DecidableEq q]

/-- The summand corresponding to permutation `σ` in the signed tropical determinant of `A`. -/
def signedTropDetTerm [AddCommMonoid R] (A : Matrix q q (SignedTropical R))
    (σ : Equiv.Perm q) : SignedTropical R :=
  SignedTropical.of (Equiv.Perm.sign σ) 0 * ∏ i : q, A i (σ i)

lemma signedTropDetTerm_def [AddCommMonoid R] (A : Matrix q q (SignedTropical R))
    (σ : Equiv.Perm q) :
    signedTropDetTerm A σ = SignedTropical.of (Equiv.Perm.sign σ) 0 * ∏ i : q, A i (σ i) := by rfl

/-- The signed tropical determinant of a square matrix over `SignedTropical R`. -/
noncomputable def signedTropDet [LinearOrder R] [AddCommMonoid R]
    (A : Matrix q q (SignedTropical R)) : SignedTropical R :=
  SignedTropical.tropSum (signedTropDetTerm A)

lemma signedTropDet_def [LinearOrder R] [AddCommMonoid R] (A : Matrix q q (SignedTropical R)) :
    signedTropDet A = SignedTropical.tropSum (signedTropDetTerm A) := by rfl

/-- A square signed tropical matrix is *non-singular* when its determinant sum is not balanced. -/
class IsSignedTropNonsingular [LinearOrder R] [AddCommMonoid R]
    (A : Matrix q q (SignedTropical R)) : Prop where
  not_isBalancedSum : ¬ SignedTropical.IsBalancedSum (signedTropDetTerm A)

lemma isSignedTropNonsingular_iff [LinearOrder R] [AddCommMonoid R]
    (A : Matrix q q (SignedTropical R)) : IsSignedTropNonsingular A ↔ (signedTropDet A) ≠ 0 :=
  ⟨fun ⟨h⟩ ↦ by rwa [signedTropDet, ne_eq, SignedTropical.tropSum_eq_zero_iff],
   fun h ↦ ⟨by rwa [signedTropDet, ne_eq, SignedTropical.tropSum_eq_zero_iff] at h⟩⟩

lemma isSignedTropNonsingular_iff_not_isBalancedSum [LinearOrder R] [AddCommMonoid R]
    (A : Matrix q q (SignedTropical R)) :
    IsSignedTropNonsingular A ↔ ¬ SignedTropical.IsBalancedSum (signedTropDetTerm A) :=
  ⟨fun h ↦ h.not_isBalancedSum, fun h ↦ ⟨h⟩⟩

/-- Swapping two distinct rows negates the sign of `signedTropDet`. -/
theorem signedTropDet_swap_rows [LinearOrder R] [AddCommMonoid R]
    (A : Matrix q q (SignedTropical R)) {i j : q} (hij : i ≠ j) :
    signedTropDet (A.submatrix (Equiv.swap i j) id) = (signedTropDet A).negSign := by
  let τ : Equiv.Perm q := Equiv.swap i j
  have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hij
  have heq : signedTropDetTerm (A.submatrix τ id) =
      (fun σ ↦ ((signedTropDetTerm A) σ).negSign) ∘ (Equiv.mulRight τ) := funext fun σ ↦ by
    change SignedTropical.of (Equiv.Perm.sign σ) 0 * ∏ k : q, A (τ k) (σ k) =
      (SignedTropical.of (Equiv.Perm.sign (σ * τ)) 0 * ∏ k : q, A k ((σ * τ) k)).negSign
    have hprod : ∏ k : q, A (τ k) (σ k) = ∏ k : q, A k ((σ * τ) k) :=
      Fintype.prod_equiv τ _ _ fun k ↦ by simp [τ, Equiv.Perm.mul_apply]
    rw [hprod, Equiv.Perm.sign_mul, hτ, mul_neg_one, ← SignedTropical.negSign_of,
      SignedTropical.negSign_mul_left, SignedTropical.negSign_negSign]
  rw [signedTropDet, heq, SignedTropical.tropSum_congr_equiv (Equiv.mulRight τ),
    SignedTropical.tropSum_negSign, signedTropDet]

/-- If a unique permutation achieves a finite strict maximum of the modulus sum, then the matrix is
signed-tropically non-singular. -/
theorem isSignedTropNonsingular_of_unique_max_modulus [LinearOrder R] [AddCommMonoid R]
    (A : Matrix q q (SignedTropical R)) {σ₀ : Equiv.Perm q} (hfin : ∀ i, A i (σ₀ i) ≠ 0)
    (hmax : ∀ σ : Equiv.Perm q, σ ≠ σ₀ →
      ∑ i : q, (A i (σ i)).modulus < ∑ i : q, (A i (σ₀ i)).modulus) :
    IsSignedTropNonsingular A := by
  have h0 : (signedTropDetTerm A) σ₀ ≠ 0 :=
    mul_ne_zero (SignedTropical.of_ne_zero _ _) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hfin i)
  have hsum : (signedTropDet A) = (signedTropDetTerm A) σ₀ :=
    SignedTropical.tropSum_eq_of_unique_max h0 fun σ hσ ↦ by
      simpa [signedTropDetTerm] using hmax σ hσ
  rw [isSignedTropNonsingular_iff, hsum]; exact h0

end SignedTropDet

section LaplaceLast

variable {R : Type*} [LinearOrder R] [AddCommMonoid R] [IsOrderedCancelAddMonoid R]

private noncomputable def permFinSuccLastEquiv (d : ℕ) :
    Fin (d + 1) × Equiv.Perm (Fin d) ≃ Equiv.Perm (Fin (d + 1)) :=
  match d with
  | 0 =>
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ (0, 1)
      left_inv := fun ⟨j, σ⟩ ↦ Prod.ext (Fin.eq_zero j).symm (Subsingleton.elim _ _)
      right_inv := fun σ ↦ by ext i; simp [Fin.eq_zero i] }
  | k + 1 =>
    Equiv.Perm.decomposeFin'.symm.trans (Equiv.mulRight (Fin.cycleRange (Fin.last (k + 1))))

private lemma permFinSuccLastEquiv_apply_last (d : ℕ) (j : Fin (d + 1))
    (σ : Equiv.Perm (Fin d)) :
    permFinSuccLastEquiv d (j, σ) (Fin.last d) = j := by
  cases d with
  | zero => exact (Fin.eq_zero _).trans (Fin.eq_zero j).symm
  | succ k =>
    change (Equiv.Perm.decomposeFin'Symm j σ * Fin.cycleRange (Fin.last (k + 1)))
      (Fin.last (k + 1)) = j
    rw [Equiv.Perm.mul_apply, Fin.cycleRange_self, Equiv.Perm.decomposeFin'Symm_zero]

private lemma permFinSuccLastEquiv_apply_castSucc (d : ℕ) (j : Fin (d + 1))
    (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    permFinSuccLastEquiv d (j, σ) i.castSucc = j.succAbove (σ i) := by
  cases d with
  | zero => exact i.elim0
  | succ k =>
    have hcyc : Fin.cycleRange (Fin.last (k + 1)) i.castSucc = i.succ := by
      rw [Fin.cycleRange_of_lt (Fin.castSucc_lt_last i)]
      ext; simp
    change (Equiv.Perm.decomposeFin'Symm j σ * Fin.cycleRange (Fin.last (k + 1))) i.castSucc =
      j.succAbove (σ i)
    rw [Equiv.Perm.mul_apply, hcyc, Equiv.Perm.decomposeFin'Symm_succ]

private lemma sign_permFinSuccLastEquiv (d : ℕ) (j : Fin (d + 1))
    (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm.sign (permFinSuccLastEquiv d (j, σ)) =
      (-1 : ℤˣ) ^ (d + j.1) * Equiv.Perm.sign σ := by
  cases d with
  | zero =>
    have hj : j = 0 := Fin.eq_zero j
    have hσ : σ = 1 := Subsingleton.elim _ _
    simp [permFinSuccLastEquiv, hj, hσ]
  | succ k =>
    change Equiv.Perm.sign
        (Equiv.Perm.decomposeFin'Symm j σ * Fin.cycleRange (Fin.last (k + 1))) = _
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_decomposeFin'Symm, Fin.sign_cycleRange, Fin.val_last]
    rw [pow_add (-1 : ℤˣ) (k + 1) j.1]
    ac_rfl

/-- Last-row Laplace expansion of the signed tropical determinant when every `d × d` minor along
the last row is non-singular. -/
theorem signedTropDet_fin_succ_last {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (SignedTropical R))
    (hminor : ∀ j : Fin (d + 1), IsSignedTropNonsingular (A.submatrix Fin.castSucc j.succAbove)) :
    (signedTropDet A) = SignedTropical.tropSum fun j : Fin (d + 1) ↦
      SignedTropical.of ((-1 : ℤˣ) ^ (d + j.1)) 0 * A (Fin.last d) j *
        signedTropDet (A.submatrix Fin.castSucc j.succAbove) := by
  let g : Fin (d + 1) → Equiv.Perm (Fin d) → SignedTropical R := fun j σ ↦
    SignedTropical.of ((-1 : ℤˣ) ^ (d + j.1)) 0 * A (Fin.last d) j *
      (signedTropDetTerm (A.submatrix Fin.castSucc j.succAbove)) σ
  have hcomp : (signedTropDetTerm A) ∘ permFinSuccLastEquiv d = fun p ↦ g p.1 p.2 := by
    funext ⟨j, σ⟩
    simp only [Function.comp_apply, signedTropDetTerm, g, Fin.prod_univ_castSucc,
      permFinSuccLastEquiv_apply_last, permFinSuccLastEquiv_apply_castSucc,
      sign_permFinSuccLastEquiv, Matrix.submatrix_apply]
    have hsign : SignedTropical.of ((-1 : ℤˣ) ^ (d + j.1) * Equiv.Perm.sign σ) (0 : R) =
        SignedTropical.of ((-1 : ℤˣ) ^ (d + j.1)) 0 * SignedTropical.of (Equiv.Perm.sign σ) 0 := by
      simp
    rw [hsign]; ac_rfl
  have hrow : ∀ j : Fin (d + 1), (∀ σ, g j σ = 0) ∨ ¬ SignedTropical.IsBalancedSum (g j) := by
    intro j
    by_cases haj : A (Fin.last d) j = 0
    · exact Or.inl fun σ ↦ by simp [g, haj]
    · right
      have hc : SignedTropical.of ((-1 : ℤˣ) ^ (d + j.1)) 0 * A (Fin.last d) j ≠ 0 :=
        mul_ne_zero (SignedTropical.of_ne_zero _ _) haj
      rw [show g j = fun σ ↦ (SignedTropical.of ((-1 : ℤˣ) ^ (d + j.1)) 0 * A (Fin.last d) j) *
          (signedTropDetTerm (A.submatrix Fin.castSucc j.succAbove)) σ from rfl,
        SignedTropical.isBalancedSum_smul hc]
      exact (hminor j).not_isBalancedSum
  rw [signedTropDet, ← SignedTropical.tropSum_congr_equiv (permFinSuccLastEquiv d), hcomp,
    SignedTropical.tropSum_prod_of_row_all_zero_or_unbalanced g hrow]
  congr 1; funext j; exact SignedTropical.tropSum_smul
    (SignedTropical.of ((-1 : ℤˣ) ^ (d + j.1)) 0 * A (Fin.last d) j)
    (signedTropDetTerm (A.submatrix Fin.castSucc j.succAbove))

/-- Balancing characterization of the last-row Laplace expansion when every `d × d` minor along the
last row is non-singular. -/
theorem isBalancedSum_signedTropDet_fin_succ_last_iff {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (SignedTropical R))
    (hminor : ∀ j : Fin (d + 1), IsSignedTropNonsingular (A.submatrix Fin.castSucc j.succAbove)) :
    SignedTropical.IsBalancedSum (signedTropDetTerm A) ↔
      SignedTropical.IsBalancedSum fun j : Fin (d + 1) ↦
        SignedTropical.of ((-1 : ℤˣ) ^ (d + j.1)) 0 * A (Fin.last d) j *
          signedTropDet (A.submatrix Fin.castSucc j.succAbove) := by
  rw [← SignedTropical.tropSum_eq_zero_iff, ← SignedTropical.tropSum_eq_zero_iff,
    ← signedTropDet_def, signedTropDet_fin_succ_last A hminor]

end LaplaceLast

end Matrix

/-! ### Monomial Lift and Asymptotic Sign Stabilization -/

namespace SignedTropical

/-- Monomial lift of a signed tropical real number at base `t`: `zero ↦ 0` and
`of ε a ↦ (ε : ℝ) * t ^ a`. -/
@[expose] noncomputable def monomialLift (t : ℝ) : SignedTropical ℝ → ℝ
  | .zero => 0
  | .of ε a => (ε : ℝ) * t ^ a

/-- Signed base-`t` logarithm map from `ℝ` to `SignedTropical ℝ`: `0 ↦ zero`, `x > 0 ↦
of 1 (Real.logb t |x|)`, and `x < 0 ↦ of (-1) (Real.logb t |x|)`. -/
@[expose] noncomputable def signedLog (t : ℝ) (x : ℝ) : SignedTropical ℝ :=
  if 0 < x then .of 1 (Real.logb t |x|)
  else if x < 0 then .of (-1) (Real.logb t |x|)
  else .zero

@[simp] lemma monomialLift_zero (t : ℝ) : (0 : SignedTropical ℝ).monomialLift t = 0 := by rfl
@[simp] lemma monomialLift_of (t : ℝ) (ε : ℤˣ) (a : ℝ) :
    (SignedTropical.of ε a).monomialLift t = (ε : ℝ) * t ^ a := rfl
@[simp] lemma monomialLift_one (t : ℝ) : (1 : SignedTropical ℝ).monomialLift t = 1 := by
  simp [one_def]

lemma monomialLift_mul {t : ℝ} (ht : 0 < t) (x y : SignedTropical ℝ) :
    (x * y).monomialLift t = x.monomialLift t * y.monomialLift t := by
  cases x with
  | zero => change (0 * y).monomialLift t = 0 * y.monomialLift t; simp
  | of ε a =>
    cases y with
    | zero => change (SignedTropical.of ε a * 0).monomialLift t = _ * 0; simp
    | of δ b =>
      change (SignedTropical.of (ε * δ) (a + b)).monomialLift t = _
      simp only [monomialLift_of, Units.val_mul, Int.cast_mul, Real.rpow_add ht]; ring

lemma monomialLift_prod {ι : Type*} {t : ℝ} (ht : 0 < t) (s : Finset ι)
    (f : ι → SignedTropical ℝ) :
    (∏ i ∈ s, f i).monomialLift t = ∏ i ∈ s, (f i).monomialLift t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, monomialLift_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, monomialLift_mul ht, ih]

lemma monomialLift_negSign (t : ℝ) (x : SignedTropical ℝ) :
    x.negSign.monomialLift t = -x.monomialLift t := by
  cases x with | zero => simp [zero_eq] | of ε a => simp [negSign]

lemma signedLog_zero (t : ℝ) : signedLog t 0 = 0 := by simp [signedLog, zero_eq]

lemma signedLog_monomialLift {t : ℝ} (ht : 1 < t) (x : SignedTropical ℝ) :
    signedLog t (x.monomialLift t) = x := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  cases x with
  | zero => simp [zero_eq, signedLog]
  | of ε a =>
    have hpow : 0 < t ^ a := Real.rpow_pos_of_pos ht0 a
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [monomialLift_of, Units.val_one, Int.cast_one, one_mul, signedLog, hpow, ↓reduceIte,
        abs_of_pos hpow, Real.logb_rpow ht0 ht.ne']
    · have hneg : -t ^ a < 0 := neg_lt_zero.mpr hpow
      simp only [monomialLift_of, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, signedLog, not_lt.mpr hneg.le, ↓reduceIte, hneg, abs_neg,
        abs_of_pos hpow, Real.logb_rpow ht0 ht.ne']

lemma monomialLift_signedLog {t : ℝ} (ht : 1 < t) (x : ℝ) :
    (signedLog t x).monomialLift t = x := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  by_cases hx : 0 < x
  · simp [signedLog, hx, abs_of_pos hx, Real.rpow_logb ht0 ht.ne' hx]
  · by_cases hxn : x < 0
    · simp only [signedLog, hx, ↓reduceIte, hxn, monomialLift_of, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_mul, one_mul, abs_of_neg hxn]
      rw [Real.rpow_logb ht0 ht.ne' (neg_pos.mpr hxn), neg_neg]
    · have hx0 : x = 0 := le_antisymm (not_lt.mp hx) (not_lt.mp hxn)
      simp [hx0, signedLog, zero_eq]

private lemma tendsto_low_term_div_rpow {M : ℝ} {x : SignedTropical ℝ}
    (hx : x.modulus < (M : WithBot ℝ)) (w : ℝ → ℝ) {cmin cmax : ℝ} (hcmin : 0 < cmin)
    (hw : ∀ᶠ t in atTop, cmin ≤ w t ∧ w t ≤ cmax) :
    Tendsto (fun t : ℝ ↦ w t * x.monomialLift t / t ^ M) atTop (𝓝 0) := by
  cases x with
  | zero => simp only [zero_eq, monomialLift_zero, mul_zero, zero_div]; exact tendsto_const_nhds
  | of δ a =>
    have hdecay : Tendsto (fun t : ℝ ↦ t ^ (a - M)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr (WithBot.coe_lt_coe.mp hx))
    have hmul : Tendsto (fun t : ℝ ↦ (|cmax| + 1) * t ^ (a - M)) atTop (𝓝 0) := by
      simpa using hdecay.const_mul (|cmax| + 1)
    have hneg : Tendsto (fun t : ℝ ↦ -((|cmax| + 1) * t ^ (a - M))) atTop (𝓝 0) := by
      simpa using hmul.neg
    have hbound : ∀ᶠ t in atTop,
        |w t * (SignedTropical.of δ a).monomialLift t / t ^ M| ≤ (|cmax| + 1) * t ^ (a - M) := by
      filter_upwards [hw, eventually_gt_atTop (0 : ℝ)] with t ⟨hlo, hhi⟩ ht
      have hpow_pos : 0 ≤ t ^ (a - M) := (Real.rpow_pos_of_pos ht _).le
      have hδ : |(δ : ℝ)| = 1 := by rcases Int.units_eq_one_or δ with rfl | rfl <;> simp
      have hrew : w t * ((δ : ℝ) * t ^ a) / t ^ M = w t * (δ : ℝ) * (t ^ a / t ^ M) := by ring
      rw [monomialLift_of, hrew, ← Real.rpow_sub ht a M, abs_mul, abs_mul, hδ, mul_one,
        abs_of_nonneg (hcmin.le.trans hlo), abs_of_nonneg hpow_pos]
      exact mul_le_mul_of_nonneg_right (hhi.trans ((le_abs_self cmax).trans (by linarith))) hpow_pos
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hmul
      (hbound.mono fun _ h ↦ (abs_le.mp h).1) (hbound.mono fun _ h ↦ (abs_le.mp h).2)

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∑ i ∈ s, g i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Asymptotic weighted sum stabilization: for an unbalanced finite family
`f : ι → SignedTropical ℝ` and uniformly bounded positive weight functions `c i t`, the weighted
monomial lift `∑ i, c i t * (f i).monomialLift t` eventually has strict sign matching
`(tropSum f).signVal`, and its base-`t` logarithm converges to the modulus `M` of `tropSum f` as
`t → ∞`. -/
theorem eventually_weighted_sum_sign_and_log {ι : Type*} [Fintype ι]
    (f : ι → SignedTropical ℝ) (hnb : ¬ IsBalancedSum f)
    (c : ι → ℝ → ℝ)
    (hc : ∃ cmin cmax : ℝ, 0 < cmin ∧ ∀ i, ∀ᶠ t in atTop, cmin ≤ c i t ∧ c i t ≤ cmax) :
    let s := tropSum f
    ∃ M : ℝ, s.modulus = (M : WithBot ℝ) ∧
      (∀ᶠ t in atTop,
        (s.signVal = 1 → 0 < ∑ i : ι, c i t * (f i).monomialLift t) ∧
        (s.signVal = -1 → ∑ i : ι, c i t * (f i).monomialLift t < 0) ∧
        ∑ i : ι, c i t * (f i).monomialLift t ≠ 0) ∧
      Tendsto (fun t ↦ Real.logb t |∑ i : ι, c i t * (f i).monomialLift t|) atTop (𝓝 M) := by
  classical
  obtain ⟨hne, hms, ⟨i₀, hi₀⟩, hall⟩ := tropSum_spec hnb
  obtain ⟨ε, M, hs_eq⟩ := exists_of_ne_zero hne
  have hM_mod : (tropSum f).modulus = (M : WithBot ℝ) := by rw [hs_eq, modulus_of]
  have hmax_eq : maxModulus f = (M : WithBot ℝ) := by rw [← hms, hM_mod]
  obtain ⟨cmin, cmax, hcmin, hcbnd⟩ := hc
  let S_top : Finset ι := Finset.univ.filter fun i ↦ (f i).modulus = (M : WithBot ℝ)
  let S_low : Finset ι := Finset.univ.filter fun i ↦ (f i).modulus ≠ (M : WithBot ℝ)
  have hS_top_card : (1 : ℝ) ≤ (S_top.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨i₀, by simp [S_top, hi₀, hM_mod]⟩
  have htop_eq : ∀ i ∈ S_top, f i = .of ε M := fun i hi ↦ by
    simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [← hs_eq]; exact hall i (hi.trans hmax_eq.symm)
  have hlow_sum : Tendsto (fun t : ℝ ↦ ∑ i ∈ S_low, c i t * (f i).monomialLift t / t ^ M)
      atTop (𝓝 0) :=
    tendsto_finset_sum_zero S_low (fun i t ↦ c i t * (f i).monomialLift t / t ^ M) fun i hi ↦ by
      simp only [S_low, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact tendsto_low_term_div_rpow (lt_of_le_of_ne (hmax_eq ▸ modulus_le_maxModulus f i) hi)
        (c i) hcmin (hcbnd i)
  have hlow_small : ∀ᶠ t in atTop,
      |∑ i ∈ S_low, c i t * (f i).monomialLift t / t ^ M| ≤ cmin / 2 :=
    (hlow_sum.eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono fun _ ht ↦
      (abs_lt.mpr ht).le
  have hεsq : (ε : ℝ) * (ε : ℝ) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  have hεabs : |(ε : ℝ)| = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  have hnorm_bounds : ∀ᶠ t in atTop,
      1 < t ∧
      cmin / 2 ≤ (ε : ℝ) * (∑ i : ι, c i t * (f i).monomialLift t) / t ^ M ∧
      (ε : ℝ) * (∑ i : ι, c i t * (f i).monomialLift t) / t ^ M ≤
        (S_top.card : ℝ) * cmax + cmin / 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), Filter.eventually_all.mpr hcbnd, hlow_small]
      with t ht hct hls
    have htM : 0 < t ^ M := Real.rpow_pos_of_pos (zero_lt_one.trans ht) M
    have hsplit : ∑ i : ι, c i t * (f i).monomialLift t =
        (∑ i ∈ S_top, c i t * (f i).monomialLift t) +
        (∑ i ∈ S_low, c i t * (f i).monomialLift t) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i ↦ (f i).modulus = (M : WithBot ℝ))
        (fun i ↦ c i t * (f i).monomialLift t)).symm
    have htop_sum : ∑ i ∈ S_top, c i t * (f i).monomialLift t =
        (ε : ℝ) * t ^ M * ∑ i ∈ S_top, c i t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [htop_eq i hi, monomialLift_of]; ring
    have hsum_top_lo : cmin ≤ ∑ i ∈ S_top, c i t :=
      calc cmin = 1 * cmin := (one_mul _).symm
        _ ≤ (S_top.card : ℝ) * cmin := mul_le_mul_of_nonneg_right hS_top_card hcmin.le
        _ = ∑ _i ∈ S_top, cmin := by simp
        _ ≤ ∑ i ∈ S_top, c i t := Finset.sum_le_sum fun i _ ↦ (hct i).1
    have hsum_top_hi : ∑ i ∈ S_top, c i t ≤ (S_top.card : ℝ) * cmax :=
      (Finset.sum_le_sum fun i _ ↦ (hct i).2).trans (by simp)
    have hdecomp : (ε : ℝ) * (∑ i : ι, c i t * (f i).monomialLift t) / t ^ M =
        (∑ i ∈ S_top, c i t) + (ε : ℝ) * (∑ i ∈ S_low, c i t * (f i).monomialLift t / t ^ M) := by
      rw [hsplit, htop_sum, mul_add, add_div]
      congr 1
      · calc (ε : ℝ) * ((ε : ℝ) * t ^ M * ∑ i ∈ S_top, c i t) / t ^ M
            = ((ε : ℝ) * (ε : ℝ)) * (t ^ M / t ^ M) * ∑ i ∈ S_top, c i t := by ring
          _ = ∑ i ∈ S_top, c i t := by rw [hεsq, div_self htM.ne', one_mul, one_mul]
      · rw [mul_div_assoc, Finset.sum_div]
    have hls' : |(ε : ℝ) * (∑ i ∈ S_low, c i t * (f i).monomialLift t / t ^ M)| ≤ cmin / 2 := by
      rwa [abs_mul, hεabs, one_mul]
    exact ⟨ht, by rw [hdecomp]; linarith [(abs_le.mp hls').1],
      by rw [hdecomp]; linarith [(abs_le.mp hls').2]⟩
  refine ⟨M, hM_mod, ?_, ?_⟩
  · filter_upwards [hnorm_bounds] with t ⟨ht, hlo, _⟩
    have hprod_pos : 0 < (ε : ℝ) * (∑ i : ι, c i t * (f i).monomialLift t) :=
      (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos (zero_lt_one.trans ht) M)).mp (by linarith)
    refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_,
      fun h0 ↦ by rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos⟩
    · have hε1 : (ε : ℝ) = 1 := by rw [hs_eq, signVal_of] at h1; exact_mod_cast h1
      simpa [hε1] using hprod_pos
    · have hεm1 : (ε : ℝ) = -1 := by rw [hs_eq, signVal_of] at hm1; exact_mod_cast hm1
      rw [hεm1, neg_one_mul] at hprod_pos; linarith
  · let B : ℝ := (S_top.card : ℝ) * cmax + cmin / 2
    have hconst_tendsto : ∀ K : ℝ,
        Tendsto (fun t : ℝ ↦ M + Real.log K / Real.log t) atTop (𝓝 M) := fun K ↦ by
      simpa using (tendsto_const_nhds (x := M)).add
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have hlog_eq : ∀ t : ℝ, 1 < t →
        cmin / 2 ≤ (ε : ℝ) * (∑ i : ι, c i t * (f i).monomialLift t) / t ^ M →
        Real.logb t |∑ i : ι, c i t * (f i).monomialLift t| =
          M + Real.log ((ε : ℝ) * (∑ i : ι, c i t * (f i).monomialLift t) / t ^ M) /
            Real.log t := by
      intro t ht hlo
      have ht0 : 0 < t := zero_lt_one.trans ht
      have htM : 0 < t ^ M := Real.rpow_pos_of_pos ht0 M
      have hq_pos : 0 < (ε : ℝ) * (∑ i : ι, c i t * (f i).monomialLift t) / t ^ M := by linarith
      have habs_eq : |∑ i : ι, c i t * (f i).monomialLift t| =
          ((ε : ℝ) * (∑ i : ι, c i t * (f i).monomialLift t) / t ^ M) * t ^ M := by
        have h1 : |(ε : ℝ) * (∑ i : ι, c i t * (f i).monomialLift t)| =
            |∑ i : ι, c i t * (f i).monomialLift t| := by rw [abs_mul, hεabs, one_mul]
        rw [← h1, abs_of_pos ((div_pos_iff_of_pos_right htM).mp hq_pos),
          div_mul_cancel₀ _ htM.ne']
      rw [habs_eq, Real.logb_mul hq_pos.ne' htM.ne', Real.logb_rpow ht0 ht.ne', add_comm, Real.logb]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hconst_tendsto (cmin / 2)) (hconst_tendsto B)
      (hnorm_bounds.mono fun t ⟨ht, hlo, _⟩ ↦ by
        rw [hlog_eq t ht hlo]
        exact add_le_add_right
          (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hlo) (Real.log_pos ht).le) M)
      (hnorm_bounds.mono fun t ⟨ht, hlo, hhi⟩ ↦ by
        rw [hlog_eq t ht hlo]
        exact add_le_add_right
          (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hhi) (Real.log_pos ht).le) M)

end SignedTropical

namespace Matrix

/-- Asymptotic determinant sign and logarithm stabilization for a signed-tropically non-singular
matrix lifted with uniformly bounded positive weight functions `c i j t`. -/
theorem eventually_det_monomialLift_sign {q : ℕ}
    (A : Matrix (Fin q) (Fin q) (SignedTropical ℝ)) (hA : IsSignedTropNonsingular A)
    (c : Fin q → Fin q → ℝ → ℝ)
    (hc : ∃ cmin cmax : ℝ, 0 < cmin ∧
      ∀ i j, ∀ᶠ t in atTop, cmin ≤ c i j t ∧ c i j t ≤ cmax) :
    ∃ M : ℝ, (signedTropDet A).modulus = (M : WithBot ℝ) ∧
      (∀ᶠ t in atTop,
        ((signedTropDet A).signVal = 1 →
          0 < (Matrix.of fun i j ↦ c i j t * (A i j).monomialLift t).det) ∧
        ((signedTropDet A).signVal = -1 →
          (Matrix.of fun i j ↦ c i j t * (A i j).monomialLift t).det < 0) ∧
        (Matrix.of fun i j ↦ c i j t * (A i j).monomialLift t).det ≠ 0) ∧
      Tendsto (fun t ↦
        Real.logb t |(Matrix.of fun i j ↦ c i j t * (A i j).monomialLift t).det|)
        atTop (𝓝 M) := by
  obtain ⟨cmin, cmax, hcmin, hcbnd⟩ := hc
  let w : Equiv.Perm (Fin q) → ℝ → ℝ := fun σ t ↦ ∏ i : Fin q, c i (σ i) t
  have hw : ∃ wmin wmax : ℝ, 0 < wmin ∧
      ∀ σ : Equiv.Perm (Fin q), ∀ᶠ t in atTop, wmin ≤ w σ t ∧ w σ t ≤ wmax := by
    refine ⟨cmin ^ q, cmax ^ q, pow_pos hcmin q, fun σ ↦ ?_⟩
    filter_upwards [Filter.eventually_all.mpr fun i ↦ hcbnd i (σ i)] with t ht
    refine ⟨?_, ?_⟩
    · calc cmin ^ q = ∏ _i : Fin q, cmin := by simp
        _ ≤ ∏ i : Fin q, c i (σ i) t :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hcmin.le) (fun i _ ↦ (ht i).1)
    · calc ∏ i : Fin q, c i (σ i) t ≤ ∏ _i : Fin q, cmax :=
          Finset.prod_le_prod₀ (fun i _ ↦ hcmin.le.trans (ht i).1) (fun i _ ↦ (ht i).2)
        _ = cmax ^ q := by simp
  have hdet_eq : ∀ t : ℝ, 0 < t →
      (Matrix.of fun i j ↦ c i j t * (A i j).monomialLift t).det =
      ∑ σ : Equiv.Perm (Fin q), w σ t * ((signedTropDetTerm A) σ).monomialLift t := by
    intro t ht
    rw [Matrix.det_apply']
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin q))) _ _ fun σ ↦ ?_
    have hprod1 : ∏ i : Fin q, c (σ i) i t = ∏ i : Fin q, c i (σ⁻¹ i) t :=
      Fintype.prod_equiv σ _ _ fun i ↦ by simp
    have hprod2 : ∏ i : Fin q, (A (σ i) i).monomialLift t =
        ∏ i : Fin q, (A i (σ⁻¹ i)).monomialLift t :=
      Fintype.prod_equiv σ _ _ fun i ↦ by simp
    simp only [Matrix.of_apply, signedTropDetTerm, SignedTropical.monomialLift_mul ht,
      SignedTropical.monomialLift_of, Real.rpow_zero, mul_one,
      SignedTropical.monomialLift_prod ht, Finset.prod_mul_distrib, w, Equiv.inv_apply,
      Equiv.Perm.sign_inv, hprod1, hprod2]
    ring
  obtain ⟨M, hM, hsign, hlog⟩ :=
    SignedTropical.eventually_weighted_sum_sign_and_log (signedTropDetTerm A) hA.not_isBalancedSum
      w hw
  refine ⟨M, hM, ?_, ?_⟩
  · filter_upwards [hsign, eventually_gt_atTop (0 : ℝ)] with t ht ht0; rwa [hdet_eq t ht0]
  · refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0; rw [hdet_eq t ht0]

/-- Specialization of `PaperLib.Matrix.eventually_det_monomialLift_sign` to constant unit weights
`c ≡ 1`. -/
theorem eventually_det_monomialLift_sign_one {q : ℕ}
    (A : Matrix (Fin q) (Fin q) (SignedTropical ℝ)) (hA : IsSignedTropNonsingular A) :
    ∃ M : ℝ, (signedTropDet A).modulus = (M : WithBot ℝ) ∧
      (∀ᶠ t in atTop,
        ((signedTropDet A).signVal = 1 →
          0 < (Matrix.of fun i j ↦ (A i j).monomialLift t).det) ∧
        ((signedTropDet A).signVal = -1 →
          (Matrix.of fun i j ↦ (A i j).monomialLift t).det < 0) ∧
        (Matrix.of fun i j ↦ (A i j).monomialLift t).det ≠ 0) ∧
      Tendsto (fun t ↦
        Real.logb t |(Matrix.of fun i j ↦ (A i j).monomialLift t).det|)
        atTop (𝓝 M) := by
  have hc : ∃ cmin cmax : ℝ, 0 < cmin ∧
      ∀ (_i _j : Fin q), ∀ᶠ _t : ℝ in atTop, cmin ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ cmax :=
    ⟨1, 1, one_pos, fun _ _ ↦ Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  simpa using eventually_det_monomialLift_sign A hA (fun _ _ _ ↦ 1) hc

end Matrix

/-! ### Signed Tropical Hyperplanes and Signed Tropical Cramer Rule -/

namespace SignedTropical

/-- The projective signed max-tropical hyperplane with apex `w : Fin (d + 1) → SignedTropical ℝ`:
the locus where `⨁ j, (w j)⁻¹ * x j` is balanced. -/
def signedMaxTropHyperplane {d : ℕ} (w : Fin (d + 1) → SignedTropical ℝ) :
    Set (Fin (d + 1) → SignedTropical ℝ) :=
  {x | IsBalancedSum fun j ↦ (w j)⁻¹ * x j}

lemma mem_signedMaxTropHyperplane_iff {d : ℕ} (w x : Fin (d + 1) → SignedTropical ℝ) :
    x ∈ signedMaxTropHyperplane w ↔ IsBalancedSum fun j ↦ (w j)⁻¹ * x j := Iff.rfl

/-- The sign chart `s : Fin d → ℤˣ` in `Fin d → SignedTropical ℝ`: points with all coordinates
nonzero and matching signs `s`. -/
def signChart {d : ℕ} (s : Fin d → ℤˣ) : Set (Fin d → SignedTropical ℝ) :=
  {x | ∀ i, x i ≠ 0 ∧ (x i).signVal = s i}

lemma mem_signChart_iff {d : ℕ} (s : Fin d → ℤˣ) (x : Fin d → SignedTropical ℝ) :
    x ∈ signChart s ↔ ∀ i, x i ≠ 0 ∧ (x i).signVal = s i := Iff.rfl

/-- Homogenization of an affine point `x : Fin d → SignedTropical ℝ` by appending `1` as the
last coordinate. -/
@[expose] def homogenize {d : ℕ} (x : Fin d → SignedTropical ℝ) : Fin (d + 1) → SignedTropical ℝ :=
  Fin.snoc x 1

@[simp] lemma homogenize_castSucc {d : ℕ} (x : Fin d → SignedTropical ℝ) (i : Fin d) :
    homogenize x i.castSucc = x i := by simp [homogenize]

@[simp] lemma homogenize_last {d : ℕ} (x : Fin d → SignedTropical ℝ) :
    homogenize x (Fin.last d) = 1 := by simp [homogenize]

/-- Affine signed max-tropical hyperplane with apex `w : Fin (d + 1) → SignedTropical ℝ`. -/
def signedMaxTropHyperplaneAffine {d : ℕ} (w : Fin (d + 1) → SignedTropical ℝ) :
    Set (Fin d → SignedTropical ℝ) :=
  {x | homogenize x ∈ signedMaxTropHyperplane w}

lemma mem_signedMaxTropHyperplaneAffine_iff {d : ℕ} (w : Fin (d + 1) → SignedTropical ℝ)
    (x : Fin d → SignedTropical ℝ) :
    x ∈ signedMaxTropHyperplaneAffine w ↔ homogenize x ∈ signedMaxTropHyperplane w := Iff.rfl

end SignedTropical

namespace Matrix

/-- The signed tropical Cramer vector of a `d × (d + 1)` matrix `A`, with `j`-th coordinate
`(-1)^(d + j) * signedTropDet (A_{\widehat j})`. -/
noncomputable def signedTropCramerVec {d : ℕ}
    (A : Matrix (Fin d) (Fin (d + 1)) (SignedTropical ℝ)) : Fin (d + 1) → SignedTropical ℝ :=
  fun j ↦ SignedTropical.of ((-1 : ℤˣ) ^ (d + j.1)) 0 * signedTropDet (A.submatrix id j.succAbove)

lemma signedTropCramerVec_apply {d : ℕ}
    (A : Matrix (Fin d) (Fin (d + 1)) (SignedTropical ℝ)) (j : Fin (d + 1)) :
    (signedTropCramerVec A) j =
      SignedTropical.of ((-1 : ℤˣ) ^ (d + j.1)) 0 *
        signedTropDet (A.submatrix id j.succAbove) := by rfl

/-- Every coordinate of `signedTropCramerVec A` is nonzero when every `d × d` minor of `A` is
non-singular. -/
theorem signedTropCramerVec_ne_zero {d : ℕ}
    (A : Matrix (Fin d) (Fin (d + 1)) (SignedTropical ℝ))
    (hA : ∀ j : Fin (d + 1), IsSignedTropNonsingular (A.submatrix id j.succAbove))
    (j : Fin (d + 1)) : (signedTropCramerVec A) j ≠ 0 := by
  rw [signedTropCramerVec_apply]
  exact mul_ne_zero (SignedTropical.of_ne_zero _ _) ((isSignedTropNonsingular_iff _).mp (hA j))

/-- The signed tropical Cramer vector satisfies the homogeneous balance system
`⨁_j A_{i, j} * cr_j ∇ 0` for every row `i`. -/
theorem signedTropCramerVec_isBalanced {d : ℕ}
    (A : Matrix (Fin d) (Fin (d + 1)) (SignedTropical ℝ))
    (hA : ∀ j : Fin (d + 1), IsSignedTropNonsingular (A.submatrix id j.succAbove))
    (i : Fin d) :
    SignedTropical.IsBalancedSum fun j : Fin (d + 1) ↦ A i j * (signedTropCramerVec A) j := by
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) (SignedTropical ℝ) :=
    Matrix.of fun r c ↦ Fin.lastCases (A i c) (fun k ↦ A k c) r
  have hB_minor : ∀ j : Fin (d + 1),
      IsSignedTropNonsingular (B.submatrix Fin.castSucc j.succAbove) := fun j ↦ by
    have heq : B.submatrix Fin.castSucc j.succAbove = A.submatrix id j.succAbove := by
      ext r c; simp [B]
    rw [heq]; exact hA j
  have hB_swap : B.submatrix (Equiv.swap i.castSucc (Fin.last d)) id = B := by
    ext r c
    by_cases hr1 : r = i.castSucc
    · subst hr1; simp [B]
    · by_cases hr2 : r = Fin.last d
      · subst hr2; simp [B]
      · simp [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
  have hB_det_zero : (signedTropDet B) = 0 := by
    have hsw := signedTropDet_swap_rows B (Fin.castSucc_lt_last i).ne
    rw [hB_swap] at hsw
    cases h : (signedTropDet B) with
    | zero => rfl
    | of ε a =>
      rw [h, SignedTropical.negSign_of] at hsw
      have hε : (ε : ℤ) = -(ε : ℤ) := by
        simpa [SignedTropical.signVal_of] using congrArg SignedTropical.signVal hsw
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at hε
  have hbal : SignedTropical.IsBalancedSum (signedTropDetTerm B) :=
    (SignedTropical.tropSum_eq_zero_iff _).mp hB_det_zero
  rw [isBalancedSum_signedTropDet_fin_succ_last_iff B hB_minor] at hbal
  have heq_fun : (fun j : Fin (d + 1) ↦
      SignedTropical.of ((-1 : ℤˣ) ^ (d + j.1)) 0 * B (Fin.last d) j *
        signedTropDet (B.submatrix Fin.castSucc j.succAbove)) =
      (fun j : Fin (d + 1) ↦ A i j * (signedTropCramerVec A) j) := by
    funext j
    have hsub : B.submatrix Fin.castSucc j.succAbove = A.submatrix id j.succAbove := by
      ext r c; simp [B]
    rw [hsub]
    simp only [B, Matrix.of_apply, Fin.lastCases_last, signedTropCramerVec_apply]; ac_rfl
  rwa [heq_fun] at hbal

private lemma exists_balanced_weights {ι : Type*} [Fintype ι]
    (f : ι → SignedTropical ℝ) (hb : SignedTropical.IsBalancedSum f) :
    ∃ (c : ι → ℝ → ℝ) (cmin cmax : ℝ), 0 < cmin ∧
      (∀ j, ∀ᶠ t in atTop, cmin ≤ c j t ∧ c j t ≤ cmax) ∧
      (∀ᶠ t in atTop, ∑ j : ι, c j t * (f j).monomialLift t = 0) := by
  classical
  rcases hb with h0 | ⟨⟨jpos, hpos_m, hpos_s⟩, ⟨jneg, hneg_m, hneg_s⟩⟩
  · exact ⟨fun _ _ ↦ 1, 1, 1, one_pos, fun _ ↦ Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩,
      Eventually.of_forall fun _ ↦ by simp [h0]⟩
  · have hpos_ne : f jpos ≠ 0 := fun h ↦ by rw [h, SignedTropical.signVal_zero] at hpos_s; omega
    have hneg_ne : f jneg ≠ 0 := fun h ↦ by rw [h, SignedTropical.signVal_zero] at hneg_s; omega
    obtain ⟨εp, M, hp_eq⟩ := SignedTropical.exists_of_ne_zero hpos_ne
    obtain ⟨εn, Mn, hn_eq⟩ := SignedTropical.exists_of_ne_zero hneg_ne
    have hεp : εp = 1 := Units.ext (by rwa [hp_eq, SignedTropical.signVal_of] at hpos_s)
    have hεn : εn = -1 := Units.ext (by rwa [hn_eq, SignedTropical.signVal_of] at hneg_s)
    subst hεp hεn
    have hM_max : SignedTropical.maxModulus f = (M : WithBot ℝ) := by
      rw [← hpos_m, hp_eq, SignedTropical.modulus_of]
    have hMn : Mn = M := by
      have h := hneg_m.trans hM_max; rwa [hn_eq, SignedTropical.modulus_of, WithBot.coe_inj] at h
    rw [hMn] at hn_eq
    have hne_pn : jpos ≠ jneg := fun h ↦ by
      rw [h, hn_eq] at hp_eq; have h1 := congrArg SignedTropical.signVal hp_eq; simp at h1
    let N : ℝ := (Fintype.card ι : ℝ) + 2
    let S_rest : Finset ι := Finset.univ.filter fun j ↦ j ≠ jpos ∧ j ≠ jneg
    let R_rest : ℝ → ℝ := fun t ↦ ∑ j ∈ S_rest, (f j).monomialLift t / t ^ M
    have hR_bound : ∀ᶠ t in atTop, |R_rest t| ≤ (Fintype.card ι : ℝ) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      calc |R_rest t| ≤ ∑ j ∈ S_rest, |(f j).monomialLift t / t ^ M| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ S_rest, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            cases hfj : f j with
            | zero => simp [SignedTropical.zero_eq]
            | of δ a =>
              have ha_le : a ≤ M := WithBot.coe_le_coe.mp
                (by rw [← SignedTropical.modulus_of δ a, ← hfj, ← hM_max]
                    exact SignedTropical.modulus_le_maxModulus f j)
              have hδ : |(δ : ℝ)| = 1 := by rcases Int.units_eq_one_or δ with rfl | rfl <;> simp
              rw [SignedTropical.monomialLift_of, mul_div_assoc, abs_mul, hδ, one_mul,
                ← Real.rpow_sub ht0, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
              exact Real.rpow_le_one_of_one_le_of_nonpos ht.le (sub_nonpos.mpr ha_le)
        _ ≤ (Fintype.card ι : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_le_univ _
    let c : ι → ℝ → ℝ := fun j t ↦
      if j = jpos then N - R_rest t else if j = jneg then N else 1
    refine ⟨c, 1, 2 * N, one_pos, fun j ↦ hR_bound.mono fun t hRt ↦ ?_, ?_⟩
    · have hN_ge : (2 : ℝ) ≤ N := by
        have : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _; dsimp [N]; linarith
      by_cases h1 : j = jpos
      · simp only [c, h1, ↓reduceIte]
        have hlo := (abs_le.mp hRt).1; have hhi := (abs_le.mp hRt).2
        dsimp [N] at *; constructor <;> linarith [hN_ge]
      · by_cases h2 : j = jneg
        · simp only [c, ite_eq_right h1, ite_eq_left h2]; constructor <;> linarith [hN_ge]
        · simp only [c, ite_eq_right h1, ite_eq_right h2]; constructor <;> linarith [hN_ge]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have htM : t ^ M ≠ 0 := (Real.rpow_pos_of_pos ht M).ne'
      have huniv : (Finset.univ : Finset ι) = insert jpos (insert jneg S_rest) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, S_rest, Finset.mem_filter,
          true_and, true_iff]; tauto
      have hrest : ∑ j ∈ S_rest, c j t * (f j).monomialLift t = R_rest t * t ^ M := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [S_rest, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [c, hj.1, hj.2, div_mul_cancel₀ _ htM]
      rw [huniv, Finset.sum_insert (by simp [S_rest, hne_pn]),
        Finset.sum_insert (by simp [S_rest]), hrest]
      simp only [c, ↓reduceIte, hne_pn.symm, hp_eq, hn_eq, SignedTropical.monomialLift_of,
        Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]
      ring

private lemma real_cramer_cross_identity {d : ℕ} (B : Matrix (Fin d) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (hmul : ∀ i : Fin d, ∑ k : Fin (d + 1), B i k * v k = 0)
    (j₀ j : Fin (d + 1)) :
    ((-1 : ℝ) ^ (d + j₀.1) * (B.submatrix id j₀.succAbove).det) * v j =
      ((-1 : ℝ) ^ (d + j.1) * (B.submatrix id j.succAbove).det) * v j₀ := by
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun r c ↦ Fin.lastCases (if c = j₀ then 1 else 0) (fun i ↦ B i c) r
  have hM_mul : M.mulVec v = Pi.single (Fin.last d) (v j₀) := by
    ext r; refine Fin.lastCases (by simp [M, Matrix.mulVec, dotProduct]) (fun i ↦ by
      simp [M, Matrix.mulVec, dotProduct, hmul i, (Fin.castSucc_lt_last i).ne]) r
  have hM_det : M.det = (-1 : ℝ) ^ (d + j₀.1) * (B.submatrix id j₀.succAbove).det := by
    rw [Matrix.det_succ_row M (Fin.last d)]
    simp only [M, Matrix.of_apply, Fin.lastCases_last, Fin.val_last, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 2; ext r c; simp [Fin.succAbove_last]
  have hadj_col : M.adjugate j (Fin.last d) =
      (-1 : ℝ) ^ (d + j.1) * (B.submatrix id j.succAbove).det := by
    rw [Matrix.adjugate_apply, Matrix.det_succ_row _ (Fin.last d)]
    simp only [Matrix.updateRow_self, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_last]
    congr 2; ext r c; simp [M, Matrix.submatrix_apply, Fin.succAbove_last]
  have hkey := congrFun (congrArg (fun N ↦ N.mulVec v) (Matrix.adjugate_mul M)) j
  rw [← Matrix.mulVec_mulVec, hM_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul, hM_det] at hkey
  have hlhs : (M.adjugate.mulVec (Pi.single (Fin.last d) (v j₀))) j =
      M.adjugate j (Fin.last d) * v j₀ := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hlhs, hadj_col] at hkey; exact hkey.symm

private lemma sign_mul_eq_of_real_cross {s1 s2 s3 s4 : ℤ} {r1 r2 r3 r4 : ℝ}
    (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1)
    (h3 : s3 = 1 ∨ s3 = -1) (h4 : s4 = 1 ∨ s4 = -1)
    (hr1 : (s1 = 1 → 0 < r1) ∧ (s1 = -1 → r1 < 0))
    (hr2 : (s2 = 1 → 0 < r2) ∧ (s2 = -1 → r2 < 0))
    (hr3 : (s3 = 1 → 0 < r3) ∧ (s3 = -1 → r3 < 0))
    (hr4 : (s4 = 1 → 0 < r4) ∧ (s4 = -1 → r4 < 0))
    (heq : r1 * r2 = r3 * r4) : s1 * s2 = s3 * s4 := by
  have hprod : ∀ {s t : ℤ} {a b : ℝ},
      ((s = 1 → 0 < a) ∧ (s = -1 → a < 0)) → ((t = 1 → 0 < b) ∧ (t = -1 → b < 0)) →
      (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      (s * t = 1 → 0 < a * b) ∧ (s * t = -1 → a * b < 0) := by
    rintro s t a b ha hb (rfl | rfl) (rfl | rfl)
    · exact ⟨fun _ ↦ mul_pos (ha.1 rfl) (hb.1 rfl), by omega⟩
    · exact ⟨by omega, fun _ ↦ mul_neg_of_pos_of_neg (ha.1 rfl) (hb.2 rfl)⟩
    · exact ⟨by omega, fun _ ↦ mul_neg_of_neg_of_pos (ha.2 rfl) (hb.1 rfl)⟩
    · exact ⟨fun _ ↦ mul_pos_of_neg_of_neg (ha.2 rfl) (hb.2 rfl), by omega⟩
  have hL := hprod hr1 hr2 h1 h2; have hR := hprod hr3 hr4 h3 h4
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> try rfl
  all_goals
    exfalso; first
    | exact absurd (hL.1 rfl) (not_lt.mpr (heq ▸ (hR.2 rfl).le))
    | exact absurd (hR.1 rfl) (not_lt.mpr (heq.symm ▸ (hL.2 rfl).le))

private lemma cramer_cofactor_asymp {d : ℕ}
    (A : Matrix (Fin d) (Fin (d + 1)) (SignedTropical ℝ))
    (hA : ∀ j : Fin (d + 1), IsSignedTropNonsingular (A.submatrix id j.succAbove))
    (w : Fin d → Fin (d + 1) → ℝ → ℝ) {gmin gmax : ℝ} (hgmin : 0 < gmin)
    (hgbnd : ∀ (i : Fin d) (j : Fin (d + 1)), ∀ᶠ t in atTop, gmin ≤ w i j t ∧ w i j t ≤ gmax)
    (k : Fin (d + 1)) :
    let At : ℝ → Matrix (Fin d) (Fin (d + 1)) ℝ :=
      fun t ↦ Matrix.of fun i j ↦ w i j t * (A i j).monomialLift t
    ∃ Mk : ℝ, ((signedTropCramerVec A) k).modulus = (Mk : WithBot ℝ) ∧
      (∀ᶠ t in atTop,
        (((signedTropCramerVec A) k).signVal = 1 →
          0 < (-1 : ℝ) ^ (d + k.1) * ((At t).submatrix id k.succAbove).det) ∧
        (((signedTropCramerVec A) k).signVal = -1 →
          (-1 : ℝ) ^ (d + k.1) * ((At t).submatrix id k.succAbove).det < 0) ∧
        (-1 : ℝ) ^ (d + k.1) * ((At t).submatrix id k.succAbove).det ≠ 0) ∧
      Tendsto (fun t ↦
        Real.logb t |(-1 : ℝ) ^ (d + k.1) * ((At t).submatrix id k.succAbove).det|)
        atTop (𝓝 Mk) := by
  intro At
  have hsub_eq : ∀ t, (At t).submatrix id k.succAbove = Matrix.of fun r c ↦
      w r (k.succAbove c) t * ((A.submatrix id k.succAbove) r c).monomialLift t :=
    fun t ↦ by ext r c; simp [At]
  obtain ⟨Mk, hMk, hsign_k, hlog_k⟩ := eventually_det_monomialLift_sign
    (A.submatrix id k.succAbove) (hA k) (fun r c t ↦ w r (k.succAbove c) t)
    ⟨gmin, gmax, hgmin, fun r c ↦ hgbnd r (k.succAbove c)⟩
  simp_rw [← hsub_eq] at hsign_k hlog_k
  have hmod : ((signedTropCramerVec A) k).modulus = (Mk : WithBot ℝ) := by
    rw [signedTropCramerVec_apply, SignedTropical.modulus_mul, SignedTropical.modulus_of, hMk,
      ← WithBot.coe_add, zero_add]
  have hsign_eq : ((signedTropCramerVec A) k).signVal =
      (((-1 : ℤˣ) ^ (d + k.1) : ℤˣ) : ℤ) *
        (signedTropDet (A.submatrix id k.succAbove)).signVal := by
    rw [signedTropCramerVec_apply, SignedTropical.signVal_mul, SignedTropical.signVal_of]
  have hpow_cast : ((((-1 : ℤˣ) ^ (d + k.1) : ℤˣ) : ℤ) : ℝ) = (-1 : ℝ) ^ (d + k.1) := by simp
  refine ⟨Mk, hmod, ?_, hlog_k.congr fun t ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]⟩
  filter_upwards [hsign_k] with t ⟨hp, hm, hnz⟩
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (d + k.1)) with hu | hu
  · have hr : (-1 : ℝ) ^ (d + k.1) = 1 := by rw [← hpow_cast, hu]; simp
    have hs : ((signedTropCramerVec A) k).signVal =
        (signedTropDet (A.submatrix id k.succAbove)).signVal := by
      rw [hsign_eq, hu, Units.val_one, one_mul]
    exact ⟨fun h1 ↦ by simpa [hr] using hp (hs.symm.trans h1),
      fun hm1 ↦ by simpa [hr] using hm (hs.symm.trans hm1), by simp [hr, hnz]⟩
  · have hr : (-1 : ℝ) ^ (d + k.1) = -1 := by rw [← hpow_cast, hu]; simp
    have hs : ((signedTropCramerVec A) k).signVal =
        -(signedTropDet (A.submatrix id k.succAbove)).signVal := by
      rw [hsign_eq, hu, Units.val_neg, Units.val_one, neg_one_mul]
    refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_, by simp [hr, hnz]⟩
    · rw [hr, neg_one_mul, neg_pos]; exact hm (by omega)
    · rw [hr, neg_one_mul, neg_lt_zero]; exact hp (by omega)

/-- Uniqueness part of the signed tropical Cramer rule: if every `d × d` minor of `A` is
non-singular, then every nonzero solution `y` of the homogeneous balance system
`⨁_j A_{i, j} * y_j ∇ 0` is a nonzero signed tropical scalar multiple of `(signedTropCramerVec A)`.
-/
theorem signedTropCramerVec_unique {d : ℕ}
    (A : Matrix (Fin d) (Fin (d + 1)) (SignedTropical ℝ))
    (hA : ∀ j : Fin (d + 1), IsSignedTropNonsingular (A.submatrix id j.succAbove))
    (y : Fin (d + 1) → SignedTropical ℝ) (hy_nz : ∃ j, y j ≠ 0)
    (hy_bal : ∀ i : Fin d, SignedTropical.IsBalancedSum fun j : Fin (d + 1) ↦ A i j * y j) :
    ∃ c : SignedTropical ℝ, c ≠ 0 ∧ ∀ j : Fin (d + 1), y j = c * (signedTropCramerVec A) j := by
  classical
  choose w wmin wmax hwmin hwbnd hwzero using
    fun i : Fin d ↦ exists_balanced_weights (fun j ↦ A i j * y j) (hy_bal i)
  have hglobal : ∃ gmin gmax : ℝ, 0 < gmin ∧
      ∀ (i : Fin d) (j : Fin (d + 1)), ∀ᶠ t in atTop, gmin ≤ w i j t ∧ w i j t ≤ gmax := by
    by_cases hd : d = 0
    · subst hd; exact ⟨1, 1, one_pos, fun i ↦ i.elim0⟩
    · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
      exact ⟨Finset.univ.inf' hne wmin, Finset.univ.sup' hne wmax,
        (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hwmin i, fun i j ↦
          (hwbnd i j).mono fun _ ⟨h1, h2⟩ ↦
            ⟨(Finset.inf'_le wmin (Finset.mem_univ i)).trans h1,
             h2.trans (Finset.le_sup' wmax (Finset.mem_univ i))⟩⟩
  obtain ⟨gmin, gmax, hgmin_pos, hgbnd⟩ := hglobal
  let At : ℝ → Matrix (Fin d) (Fin (d + 1)) ℝ :=
    fun t ↦ Matrix.of fun i j ↦ w i j t * (A i j).monomialLift t
  let yt : ℝ → Fin (d + 1) → ℝ := fun t j ↦ (y j).monomialLift t
  have hAt_yt : ∀ᶠ t in atTop, ∀ i : Fin d, ∑ j : Fin (d + 1), At t i j * yt t j = 0 := by
    filter_upwards [Filter.eventually_all.mpr hwzero, eventually_gt_atTop (0 : ℝ)] with t ht ht0 i
    convert ht i using 2 with j
    simp only [At, yt, Matrix.of_apply, SignedTropical.monomialLift_mul ht0]; ring
  choose Mj hcr_mod hcr_sign hcr_log using
    fun k : Fin (d + 1) ↦ cramer_cofactor_asymp A hA w hgmin_pos hgbnd k
  obtain ⟨j₀, hj₀_ne⟩ := hy_nz
  let cr := (signedTropCramerVec A)
  have hcr_ne : ∀ j, cr j ≠ 0 := signedTropCramerVec_ne_zero A hA
  refine ⟨y j₀ * (cr j₀)⁻¹, mul_ne_zero hj₀_ne (inv_ne_zero (hcr_ne j₀)), fun j ↦ ?_⟩
  suffices hcross : cr j₀ * y j = cr j * y j₀ by
    calc y j = (cr j₀)⁻¹ * (cr j₀ * y j) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hcr_ne j₀), one_mul]
      _ = (cr j₀)⁻¹ * (cr j * y j₀) := by rw [hcross]
      _ = y j₀ * (cr j₀)⁻¹ * cr j := by ac_rfl
  have hyj_ne : y j ≠ 0 := by
    intro hyj0
    obtain ⟨ε₀, a₀, hy₀_eq⟩ := SignedTropical.exists_of_ne_zero hj₀_ne
    obtain ⟨t, hmul, ⟨_, _, hcj_ne⟩, ht0⟩ :=
      (hAt_yt.and ((hcr_sign j).and (eventually_gt_atTop (0 : ℝ)))).exists
    have hcr_eq := real_cramer_cross_identity (At t) (yt t) hmul j₀ j
    have hytj₀ : yt t j₀ ≠ 0 := by
      simp only [yt, hy₀_eq, SignedTropical.monomialLift_of]
      refine mul_ne_zero ?_ (Real.rpow_pos_of_pos ht0 a₀).ne'
      rcases Int.units_eq_one_or ε₀ with rfl | rfl <;> norm_num
    rw [show yt t j = 0 by simp [yt, hyj0], mul_zero] at hcr_eq
    exact mul_ne_zero hcj_ne hytj₀ hcr_eq.symm
  obtain ⟨ε₀, a₀, hy₀_eq⟩ := SignedTropical.exists_of_ne_zero hj₀_ne
  obtain ⟨ε₁, a₁, hy₁_eq⟩ := SignedTropical.exists_of_ne_zero hyj_ne
  have hlog_prod : ∀ (k l : Fin (d + 1)) (ε : ℤˣ) (a : ℝ), y l = .of ε a →
      Tendsto (fun t ↦ Real.logb t
        |((-1 : ℝ) ^ (d + k.1) * ((At t).submatrix id k.succAbove).det) * yt t l|)
        atTop (𝓝 (Mj k + a)) := fun k l ε a hyl ↦ by
    refine ((hcr_log k).add (tendsto_const_nhds (x := a))).congr' ?_
    filter_upwards [hcr_sign k, eventually_gt_atTop (1 : ℝ)] with t ⟨_, _, hnz⟩ ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hε : |(ε : ℝ)| = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    have hyt : |yt t l| = t ^ a := by
      simp [yt, hyl, abs_mul, hε, abs_of_pos (Real.rpow_pos_of_pos ht0 a)]
    symm; rw [abs_mul, hyt, Real.logb_mul (abs_ne_zero.mpr hnz) (Real.rpow_pos_of_pos ht0 a).ne',
      Real.logb_rpow ht0 ht.ne']
  have hmod_real : Mj j₀ + a₁ = Mj j + a₀ :=
    tendsto_nhds_unique (hlog_prod j₀ j ε₁ a₁ hy₁_eq)
      ((hlog_prod j j₀ ε₀ a₀ hy₀_eq).congr' (hAt_yt.mono fun t hmul ↦ by
        dsimp only; rw [real_cramer_cross_identity (At t) (yt t) hmul j₀ j]))
  have hsign_eq : (cr j₀ * y j).signVal = (cr j * y j₀).signVal := by
    obtain ⟨t, hmul, ⟨hp0, hm0, _⟩, ⟨hp1, hm1, _⟩, ht0⟩ :=
      (hAt_yt.and ((hcr_sign j₀).and ((hcr_sign j).and (eventually_gt_atTop (0 : ℝ))))).exists
    have hyt_sgn : ∀ (l : Fin (d + 1)) (ε : ℤˣ) (a : ℝ), y l = .of ε a →
        ((y l).signVal = 1 → 0 < yt t l) ∧ ((y l).signVal = -1 → yt t l < 0) :=
      fun l ε a hyl ↦ ⟨fun hs ↦ by
        have hε : (ε : ℝ) = 1 := by rw [hyl, SignedTropical.signVal_of] at hs; exact_mod_cast hs
        simpa [yt, hyl, hε] using Real.rpow_pos_of_pos ht0 a, fun hs ↦ by
        have hε : (ε : ℝ) = -1 := by rw [hyl, SignedTropical.signVal_of] at hs; exact_mod_cast hs
        simp [yt, hyl, hε, Real.rpow_pos_of_pos ht0 a]⟩
    rw [SignedTropical.signVal_mul, SignedTropical.signVal_mul]
    exact sign_mul_eq_of_real_cross (SignedTropical.signVal_eq_one_or_neg_one (hcr_ne j₀))
      (SignedTropical.signVal_eq_one_or_neg_one hyj_ne)
      (SignedTropical.signVal_eq_one_or_neg_one (hcr_ne j))
      (SignedTropical.signVal_eq_one_or_neg_one hj₀_ne)
      ⟨hp0, hm0⟩ (hyt_sgn j ε₁ a₁ hy₁_eq) ⟨hp1, hm1⟩ (hyt_sgn j₀ ε₀ a₀ hy₀_eq)
      (real_cramer_cross_identity (At t) (yt t) hmul j₀ j)
  refine SignedTropical.ext_signVal_modulus hsign_eq ?_
  rw [SignedTropical.modulus_mul, SignedTropical.modulus_mul, hcr_mod j₀, hcr_mod j,
    hy₁_eq, hy₀_eq, SignedTropical.modulus_of, SignedTropical.modulus_of,
    ← WithBot.coe_add, ← WithBot.coe_add, hmod_real]

end Matrix

/-! ### Concrete Signed Max-Tropical Line Witness -/

namespace SignedTropical

/-- Apex `w = (⊖ 1, 2, ⊖ 0)` of a concrete signed max-tropical line in `Fin 2 → SignedTropical ℝ`.
-/
@[expose] def exampleLineApex : Fin 3 → SignedTropical ℝ := ![neg 1, pos 2, neg 0]

/-- Non-vacuity positive witness: `(pos 1, pos 2)` lies in both the `(+, +)` sign chart and the
affine signed max-tropical line with apex `exampleLineApex`. -/
theorem exampleLine_mem_posPos :
    ![pos (1 : ℝ), pos (2 : ℝ)] ∈
      signChart ![(1 : ℤˣ), (1 : ℤˣ)] ∩ signedMaxTropHyperplaneAffine exampleLineApex := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [pos], ?_⟩
  rw [mem_signedMaxTropHyperplaneAffine_iff, mem_signedMaxTropHyperplane_iff]
  set f : Fin 3 → SignedTropical ℝ := fun j ↦
    (exampleLineApex j)⁻¹ * homogenize ![pos (1 : ℝ), pos (2 : ℝ)] j
  have hf0 : f 0 = neg 0 := by
    change (neg (1 : ℝ))⁻¹ * homogenize ![pos (1 : ℝ), pos (2 : ℝ)] (0 : Fin 2).castSucc = neg 0
    rw [homogenize_castSucc]; simp [neg, pos]
  have hf1 : f 1 = pos 0 := by
    change (pos (2 : ℝ))⁻¹ * homogenize ![pos (1 : ℝ), pos (2 : ℝ)] (1 : Fin 2).castSucc = pos 0
    rw [homogenize_castSucc]; simp [pos]
  have hf2 : f 2 = neg 0 := by
    change (neg (0 : ℝ))⁻¹ * homogenize ![pos (1 : ℝ), pos (2 : ℝ)] (Fin.last 2) = neg 0
    rw [homogenize_last]; simp [neg, one_def]
  have hmax : maxModulus f = ((0 : ℝ) : WithBot ℝ) := le_antisymm
    (Finset.sup_le fun j _ ↦ by fin_cases j <;> simp [hf0, hf1, hf2])
    (by simpa [hf1] using modulus_le_maxModulus f 1)
  exact Or.inr ⟨⟨1, by rw [hf1, hmax]; rfl, by rw [hf1]; rfl⟩,
    ⟨0, by rw [hf0, hmax]; rfl, by rw [hf0]; rfl⟩⟩

/-- Negative witness: the affine signed max-tropical line with apex `exampleLineApex` has empty
intersection with the `(+, -)` sign chart. -/
theorem exampleLine_not_mem_posNeg :
    signChart ![(1 : ℤˣ), (-1 : ℤˣ)] ∩ signedMaxTropHyperplaneAffine exampleLineApex = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx_chart hx_hyp
  rw [mem_signChart_iff] at hx_chart
  rw [mem_signedMaxTropHyperplaneAffine_iff, mem_signedMaxTropHyperplane_iff] at hx_hyp
  set f : Fin 3 → SignedTropical ℝ := fun j ↦ (exampleLineApex j)⁻¹ * homogenize x j
  have hf_neg : ∀ j : Fin 3, (f j).signVal = -1 := fun j ↦ by
    fin_cases j
    · change ((neg (1 : ℝ))⁻¹ * homogenize x (0 : Fin 2).castSucc).signVal = -1
      rw [homogenize_castSucc, signVal_mul, signVal_inv, signVal_neg, (hx_chart 0).2]; simp
    · change ((pos (2 : ℝ))⁻¹ * homogenize x (1 : Fin 2).castSucc).signVal = -1
      rw [homogenize_castSucc, signVal_mul, signVal_inv, signVal_pos, (hx_chart 1).2]; simp
    · change ((neg (0 : ℝ))⁻¹ * homogenize x (Fin.last 2)).signVal = -1
      rw [homogenize_last, signVal_mul, signVal_inv, signVal_neg, signVal_one]; norm_num
  rcases hx_hyp with h0 | ⟨⟨i, _, his⟩, _⟩
  · have h2 := hf_neg 2; rw [show f 2 = 0 from h0 2, signVal_zero] at h2; omega
  · have hi := hf_neg i; change (f i).signVal = 1 at his; omega

end SignedTropical

end PaperLib
