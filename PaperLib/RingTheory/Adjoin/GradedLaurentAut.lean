module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.Units

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Graded Automorphisms of the Two-Variable Laurent Algebra `k[x±¹, u±¹]`

Given a commutative ring `k`, we model `k[x±¹, u±¹]` as `GradedLaurentTwo k :=
AddMonoidAlgebra k (ℤ × ℤ)` (`deg varX = 0`, `deg varU = 2`), construct `upperSignShearSubgroup ≤
GL (Fin 2) ℤ`, prove `gradedAutGroup k ≃* (kˣ × kˣ) ⋊ upperSignShearSubgroup` over any integral
domain `k` via `TauCeti`'s `AddMonoidAlgebra.unitsEquiv`, and establish `shearAlgEquiv`, the
degree-`2` unit torsor, and `stabilizerVarU k ≃* (LaurentPolynomial k ≃ₐ[k] LaurentPolynomial k)`.

## Main declarations

* `LaurentPolynomial.GradedLaurentTwo`, `LaurentPolynomial.varX`, `LaurentPolynomial.varU`,
  `LaurentPolynomial.unitX`, `LaurentPolynomial.unitU`, `LaurentPolynomial.monomial`,
  `LaurentPolynomial.gradedLaurentTwoGrading`, `LaurentPolynomial.IsGradedAlgEquiv`,
  `LaurentPolynomial.gradedAutGroup`: two-variable Laurent algebra, grading, and graded `Aut`.
* `Matrix.upperSignShearGL`, `Matrix.upperSignShearSubgroup`, `Matrix.upperSignShearUnipotent`,
  `Matrix.upperSignShearReflection`, `Matrix.upperSignShearInvolution`: sign-shear matrix subgroup.
* `LaurentPolynomial.gradedLaurentAut`, `LaurentPolynomial.gradedAutGroupMulEquiv`,
  `LaurentPolynomial.shearAlgEquiv`, `LaurentPolynomial.degTwoUnit_existsUnique_degZeroUnit_mul`,
  `LaurentPolynomial.stabilizerVarUMulEquiv`: graded automorphisms, `(kˣ)² ⋊ H` classification,
  shears, degree-`2` unit torsor, `varU`-stabilizer, and concrete witnesses over `ℚ`.
-/

@[expose] public section
open scoped DirectSum Pointwise
universe u

private lemma int_units_sq_val (ε : ℤˣ) : (ε : ℤ) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

private lemma int_units_mul_neg_mul_add (ε : ℤˣ) (n : ℤ) :
    (ε : ℤ) * -((ε : ℤ) * n) + n = 0 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

namespace Matrix

/-- The integer `2 × 2` matrix `[[(ε : ℤ), n], [0, 1]]` for `ε : ℤˣ` and `n : ℤ`. -/
def upperSignShearMat (ε : ℤˣ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (ε : ℤ) | ⟨0, _⟩, ⟨1, _⟩ => n | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1

/-- Definitional entry formula for `Matrix.upperSignShearMat`. -/
theorem upperSignShearMat_def (ε : ℤˣ) (n : ℤ) :
    upperSignShearMat ε n = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => (ε : ℤ) | ⟨0, _⟩, ⟨1, _⟩ => n
      | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 := rfl

@[simp, grind =] theorem upperSignShearMat_apply_00 (ε : ℤˣ) (n : ℤ) :
    upperSignShearMat ε n 0 0 = (ε : ℤ) := rfl

@[simp, grind =] theorem upperSignShearMat_apply_01 (ε : ℤˣ) (n : ℤ) :
    upperSignShearMat ε n 0 1 = n := rfl

@[simp, grind =] theorem upperSignShearMat_apply_10 (ε : ℤˣ) (n : ℤ) :
    upperSignShearMat ε n 1 0 = 0 := rfl

@[simp, grind =] theorem upperSignShearMat_apply_11 (ε : ℤˣ) (n : ℤ) :
    upperSignShearMat ε n 1 1 = 1 := rfl

@[simp] theorem upperSignShearMat_one_zero : upperSignShearMat 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem upperSignShearMat_mul (ε₁ ε₂ : ℤˣ) (n₁ n₂ : ℤ) :
    upperSignShearMat ε₁ n₁ * upperSignShearMat ε₂ n₂ =
      upperSignShearMat (ε₁ * ε₂) ((ε₁ : ℤ) * n₂ + n₁) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The invertible integer matrix `[[ε, n], [0, 1]]` in `GL (Fin 2) ℤ`. -/
def upperSignShearGL (ε : ℤˣ) (n : ℤ) : GeneralLinearGroup (Fin 2) ℤ :=
  ⟨upperSignShearMat ε n, upperSignShearMat ε (-((ε : ℤ) * n)),
    by rw [upperSignShearMat_mul, Int.units_mul_self, int_units_mul_neg_mul_add,
         upperSignShearMat_one_zero],
    by rw [upperSignShearMat_mul, Int.units_mul_self, add_neg_cancel, upperSignShearMat_one_zero]⟩

/-- Definitional unfolding of `Matrix.upperSignShearGL`. -/
theorem upperSignShearGL_def (ε : ℤˣ) (n : ℤ) :
    (upperSignShearGL ε n : Matrix (Fin 2) (Fin 2) ℤ) = upperSignShearMat ε n := rfl

@[simp, grind =] theorem coe_upperSignShearGL (ε : ℤˣ) (n : ℤ) :
    (upperSignShearGL ε n : Matrix (Fin 2) (Fin 2) ℤ) = upperSignShearMat ε n := rfl

@[simp, grind =] theorem upperSignShearGL_apply_00 (ε : ℤˣ) (n : ℤ) :
    upperSignShearGL ε n 0 0 = (ε : ℤ) := rfl

@[simp, grind =] theorem upperSignShearGL_apply_01 (ε : ℤˣ) (n : ℤ) :
    upperSignShearGL ε n 0 1 = n := rfl

@[simp, grind =] theorem upperSignShearGL_apply_10 (ε : ℤˣ) (n : ℤ) :
    upperSignShearGL ε n 1 0 = 0 := rfl

@[simp, grind =] theorem upperSignShearGL_apply_11 (ε : ℤˣ) (n : ℤ) :
    upperSignShearGL ε n 1 1 = 1 := rfl

@[simp] theorem upperSignShearGL_one_zero : upperSignShearGL 1 0 = 1 :=
  Units.ext upperSignShearMat_one_zero

@[simp] theorem upperSignShearGL_mul (ε₁ ε₂ : ℤˣ) (n₁ n₂ : ℤ) :
    upperSignShearGL ε₁ n₁ * upperSignShearGL ε₂ n₂ =
      upperSignShearGL (ε₁ * ε₂) ((ε₁ : ℤ) * n₂ + n₁) :=
  Units.ext (upperSignShearMat_mul ε₁ ε₂ n₁ n₂)

@[simp] theorem upperSignShearGL_inv (ε : ℤˣ) (n : ℤ) :
    (upperSignShearGL ε n)⁻¹ = upperSignShearGL ε (-((ε : ℤ) * n)) := Units.ext rfl

@[simp] theorem det_upperSignShearGL (ε : ℤˣ) (n : ℤ) :
    GeneralLinearGroup.det (upperSignShearGL ε n) = ε := by
  ext; simp [GeneralLinearGroup.det, Matrix.det_fin_two]

/-- `Matrix.upperSignShearGL` is injective in `(ε, n)`. -/
theorem upperSignShearGL_inj {ε₁ ε₂ : ℤˣ} {n₁ n₂ : ℤ} :
    upperSignShearGL ε₁ n₁ = upperSignShearGL ε₂ n₂ ↔ ε₁ = ε₂ ∧ n₁ = n₂ :=
  ⟨fun h ↦ ⟨Units.ext (congrArg (fun g : GeneralLinearGroup (Fin 2) ℤ ↦ g 0 0) h),
    congrArg (fun g : GeneralLinearGroup (Fin 2) ℤ ↦ g 0 1) h⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- The subgroup `H ≤ GL (Fin 2) ℤ` of integer upper-triangular sign-shear matrices. -/
def upperSignShearSubgroup : Subgroup (GeneralLinearGroup (Fin 2) ℤ) where
  carrier := {g | ∃ (ε : ℤˣ) (n : ℤ), g = upperSignShearGL ε n}
  one_mem' := ⟨1, 0, upperSignShearGL_one_zero.symm⟩
  mul_mem' := by rintro _ _ ⟨ε₁, n₁, rfl⟩ ⟨ε₂, n₂, rfl⟩; exact ⟨_, _, upperSignShearGL_mul _ _ _ _⟩
  inv_mem' := by rintro _ ⟨ε, n, rfl⟩; exact ⟨_, _, upperSignShearGL_inv _ _⟩

@[simp, grind =] theorem mem_upperSignShearSubgroup_iff {g : GeneralLinearGroup (Fin 2) ℤ} :
    g ∈ upperSignShearSubgroup ↔ ∃ (ε : ℤˣ) (n : ℤ), g = upperSignShearGL ε n := Iff.rfl

/-- Entry characterization of membership in `Matrix.upperSignShearSubgroup`. -/
theorem mem_upperSignShearSubgroup_iff_entries {g : GeneralLinearGroup (Fin 2) ℤ} :
    g ∈ upperSignShearSubgroup ↔ g 1 0 = 0 ∧ g 1 1 = 1 := by
  refine ⟨fun ⟨_, _, h⟩ ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h10, h11⟩ ↦ ?_⟩
  have hdet : (g.det : ℤ) = g 0 0 := by simp [GeneralLinearGroup.det, Matrix.det_fin_two, h10, h11]
  refine ⟨g.det, g 0 1, GeneralLinearGroup.ext fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [hdet, h10, h11]

/-- Canonical element of `Matrix.upperSignShearSubgroup` given by `(ε, n)`. -/
def upperSignShearElem (ε : ℤˣ) (n : ℤ) : upperSignShearSubgroup :=
  ⟨upperSignShearGL ε n, ε, n, rfl⟩

@[simp, grind =] theorem coe_upperSignShearElem (ε : ℤˣ) (n : ℤ) :
    (upperSignShearElem ε n : GeneralLinearGroup (Fin 2) ℤ) = upperSignShearGL ε n := rfl

@[simp] theorem upperSignShearElem_one_zero : upperSignShearElem 1 0 = 1 :=
  Subtype.ext upperSignShearGL_one_zero

@[simp] theorem upperSignShearElem_mul (ε₁ ε₂ : ℤˣ) (n₁ n₂ : ℤ) :
    upperSignShearElem ε₁ n₁ * upperSignShearElem ε₂ n₂ =
      upperSignShearElem (ε₁ * ε₂) ((ε₁ : ℤ) * n₂ + n₁) :=
  Subtype.ext (upperSignShearGL_mul ε₁ ε₂ n₁ n₂)

@[simp] theorem upperSignShearElem_inv (ε : ℤˣ) (n : ℤ) :
    (upperSignShearElem ε n)⁻¹ = upperSignShearElem ε (-((ε : ℤ) * n)) :=
  Subtype.ext (upperSignShearGL_inv ε n)

/-- Sign projection `ε : upperSignShearSubgroup →* ℤˣ` given by the determinant. -/
def upperSignShearDet : upperSignShearSubgroup →* ℤˣ :=
  GeneralLinearGroup.det.comp upperSignShearSubgroup.subtype

@[simp, grind =] theorem upperSignShearDet_elem (ε : ℤˣ) (n : ℤ) :
    upperSignShearDet (upperSignShearElem ε n) = ε := det_upperSignShearGL ε n

/-- The unipotent normal subgroup `U = {[[1, n], [0, 1]] | n ∈ ℤ} ◁ H`. -/
def upperSignShearUnipotent : Subgroup upperSignShearSubgroup := upperSignShearDet.ker

@[simp, grind =] theorem mem_upperSignShearUnipotent_iff (g : upperSignShearSubgroup) :
    g ∈ upperSignShearUnipotent ↔ ∃ n : ℤ, g = upperSignShearElem 1 n := by
  refine ⟨fun hg ↦ ?_, fun ⟨n, hn⟩ ↦ by subst hn; simp [upperSignShearUnipotent]⟩
  obtain ⟨ε, n, hε⟩ := g.2; have hg' : g = upperSignShearElem ε n := Subtype.ext hε; subst hg'
  exact ⟨n, by rw [show ε = 1 by simpa [upperSignShearUnipotent] using hg]⟩

/-- The unipotent subgroup `U` is normal in `Matrix.upperSignShearSubgroup`. -/
instance upperSignShearUnipotent_normal : upperSignShearUnipotent.Normal :=
  MonoidHom.normal_ker upperSignShearDet

/-- The reflection `τ = [[-1, 0], [0, 1]]` in `Matrix.upperSignShearSubgroup`. -/
def upperSignShearReflection : upperSignShearSubgroup := upperSignShearElem (-1) 0

/-- Definitional unfolding of `Matrix.upperSignShearReflection`. -/
theorem upperSignShearReflection_def : upperSignShearReflection = upperSignShearElem (-1) 0 := rfl

@[simp] theorem upperSignShearReflection_sq :
    upperSignShearReflection * upperSignShearReflection = 1 := by simp [upperSignShearReflection]

/-- The shear involution `φ_n = [[-1, n], [0, 1]]` in `Matrix.upperSignShearSubgroup`. -/
def upperSignShearInvolution (n : ℤ) : upperSignShearSubgroup := upperSignShearElem (-1) n

/-- Definitional unfolding of `Matrix.upperSignShearInvolution`. -/
theorem upperSignShearInvolution_def (n : ℤ) :
    upperSignShearInvolution n = upperSignShearElem (-1) n := rfl

/-- Factoring the shear involution `φ_n` as `τ * u_{-n}`. -/
theorem upperSignShearInvolution_eq_reflection_mul (n : ℤ) :
    upperSignShearInvolution n = upperSignShearReflection * upperSignShearElem 1 (-n) := by
  simp [upperSignShearInvolution, upperSignShearReflection]

@[simp] theorem upperSignShearInvolution_sq (n : ℤ) :
    upperSignShearInvolution n * upperSignShearInvolution n = 1 := by
  simp [upperSignShearInvolution]

/-- Every shear involution `φ_n` belongs to the left coset `τ • U`. -/
theorem upperSignShearInvolution_mem_coset (n : ℤ) :
    upperSignShearInvolution n ∈
      upperSignShearReflection • (upperSignShearUnipotent : Set upperSignShearSubgroup) :=
  ⟨upperSignShearElem 1 (-n), (mem_upperSignShearUnipotent_iff _).mpr ⟨-n, rfl⟩,
    (upperSignShearInvolution_eq_reflection_mul n).symm⟩

end Matrix

namespace LaurentPolynomial

/-- The two-variable Laurent polynomial `k`-algebra `k[x±¹, u±¹] := AddMonoidAlgebra k (ℤ × ℤ)`. -/
abbrev GradedLaurentTwo (k : Type u) [CommRing k] := AddMonoidAlgebra k (ℤ × ℤ)

section Basic
variable {k : Type u} [CommRing k]

/-- The Laurent monomial `x^m u^d` in `GradedLaurentTwo k`. -/
noncomputable def monomial (m d : ℤ) : GradedLaurentTwo k := AddMonoidAlgebra.single (m, d) 1

/-- Definitional unfolding of `LaurentPolynomial.monomial`. -/
theorem monomial_def (m d : ℤ) :
    (monomial m d : GradedLaurentTwo k) = AddMonoidAlgebra.single (m, d) 1 := rfl

/-- The degree-`0` Laurent variable `x = x^1 u^0` in `GradedLaurentTwo k`. -/
noncomputable def varX : GradedLaurentTwo k := AddMonoidAlgebra.single (1, 0) 1

/-- The degree-`2` Laurent variable `u = x^0 u^1` in `GradedLaurentTwo k`. -/
noncomputable def varU : GradedLaurentTwo k := AddMonoidAlgebra.single (0, 1) 1

/-- Definitional unfolding of `LaurentPolynomial.varX`. -/
theorem varX_def : (varX : GradedLaurentTwo k) = AddMonoidAlgebra.single (1, 0) 1 := rfl

/-- Definitional unfolding of `LaurentPolynomial.varU`. -/
theorem varU_def : (varU : GradedLaurentTwo k) = AddMonoidAlgebra.single (0, 1) 1 := rfl

@[simp] theorem monomial_zero_zero : (monomial 0 0 : GradedLaurentTwo k) = 1 := rfl

theorem monomial_one_zero : (monomial 1 0 : GradedLaurentTwo k) = varX := rfl

theorem monomial_zero_one : (monomial 0 1 : GradedLaurentTwo k) = varU := rfl

@[simp, grind =] theorem monomial_mul_monomial (m₁ d₁ m₂ d₂ : ℤ) :
    (monomial m₁ d₁ : GradedLaurentTwo k) * monomial m₂ d₂ = monomial (m₁ + m₂) (d₁ + d₂) := by
  simp [monomial, AddMonoidAlgebra.single_mul_single]

/-- Additive-to-multiplicative splitting of Laurent monomials. -/
theorem monomial_add (m₁ d₁ m₂ d₂ : ℤ) :
    (monomial (m₁ + m₂) (d₁ + d₂) : GradedLaurentTwo k) = monomial m₁ d₁ * monomial m₂ d₂ :=
  (monomial_mul_monomial m₁ d₁ m₂ d₂).symm

/-- Scalar multiple of a Laurent monomial equals `AddMonoidAlgebra.single (m, d) c`. -/
theorem smul_monomial (c : k) (m d : ℤ) :
    c • (monomial m d : GradedLaurentTwo k) = AddMonoidAlgebra.single (m, d) c := by simp [monomial]

/-- The monomial `monomial m d` bundled as a unit of `GradedLaurentTwo k`. -/
noncomputable def monomialUnit (m d : ℤ) : (GradedLaurentTwo k)ˣ :=
  ⟨monomial m d, monomial (-m) (-d), by rw [monomial_mul_monomial]; simp,
    by rw [monomial_mul_monomial]; simp⟩

@[simp, grind =] theorem coe_monomialUnit (m d : ℤ) :
    ((monomialUnit m d : (GradedLaurentTwo k)ˣ) : GradedLaurentTwo k) = monomial m d := rfl

@[simp] theorem monomialUnit_mul (m₁ d₁ m₂ d₂ : ℤ) :
    (monomialUnit m₁ d₁ : (GradedLaurentTwo k)ˣ) * monomialUnit m₂ d₂ =
      monomialUnit (m₁ + m₂) (d₁ + d₂) := Units.ext (monomial_mul_monomial m₁ d₁ m₂ d₂)

@[simp] theorem monomialUnit_inv (m d : ℤ) :
    (monomialUnit m d : (GradedLaurentTwo k)ˣ)⁻¹ = monomialUnit (-m) (-d) := Units.ext rfl

/-- The generator `varX` bundled as a unit of `GradedLaurentTwo k`. -/
noncomputable def unitX : (GradedLaurentTwo k)ˣ := monomialUnit 1 0

/-- The generator `varU` bundled as a unit of `GradedLaurentTwo k`. -/
noncomputable def unitU : (GradedLaurentTwo k)ˣ := monomialUnit 0 1

@[simp, grind =] theorem coe_unitX :
    ((unitX : (GradedLaurentTwo k)ˣ) : GradedLaurentTwo k) = varX := rfl

@[simp, grind =] theorem coe_unitU :
    ((unitU : (GradedLaurentTwo k)ˣ) : GradedLaurentTwo k) = varU := rfl

private lemma monomialUnit_zpow (e f a : ℤ) :
    (monomialUnit e f ^ a : (GradedLaurentTwo k)ˣ) = monomialUnit (e * a) (f * a) := by
  induction a using Int.induction_on with
  | zero => exact Units.ext (by simp)
  | succ m ih => rw [zpow_add_one, ih, monomialUnit_mul]; simp [mul_add]
  | pred m ih =>
    rw [zpow_sub_one, ih, monomialUnit_inv, monomialUnit_mul]; simp [sub_eq_add_neg, mul_add]

@[simp] theorem unitX_zpow (m : ℤ) : (unitX ^ m : (GradedLaurentTwo k)ˣ) = monomialUnit m 0 := by
  simpa [unitX] using monomialUnit_zpow (k := k) 1 0 m

@[simp] theorem unitU_zpow (d : ℤ) : (unitU ^ d : (GradedLaurentTwo k)ˣ) = monomialUnit 0 d := by
  simpa [unitU] using monomialUnit_zpow (k := k) 0 1 d

/-- Every Laurent monomial factors as `unitX ^ m * unitU ^ d`. -/
theorem monomial_eq_zpow (m d : ℤ) :
    (monomial m d : GradedLaurentTwo k) =
      ((unitX ^ m : (GradedLaurentTwo k)ˣ) : GradedLaurentTwo k) *
        ((unitU ^ d : (GradedLaurentTwo k)ˣ) : GradedLaurentTwo k) := by
  rw [unitX_zpow, unitU_zpow, coe_monomialUnit, coe_monomialUnit, monomial_mul_monomial, add_zero,
    zero_add]

/-- Monomials with distinct exponent pairs are distinct over any nontrivial ring `k`. -/
theorem monomial_inj [Nontrivial k] {m₁ d₁ m₂ d₂ : ℤ} :
    (monomial m₁ d₁ : GradedLaurentTwo k) = monomial m₂ d₂ ↔ m₁ = m₂ ∧ d₁ = d₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp
    ((AddMonoidAlgebra.single_inj.mp h).resolve_right (fun hc ↦ one_ne_zero hc.1)).1,
   fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

private lemma gradedLaurentTwo_algHom_ext {A : Type*} [Semiring A] [Algebra k A]
    {f g : GradedLaurentTwo k →ₐ[k] A}
    (h : ∀ m d : ℤ, f (monomial m d) = g (monomial m d)) : f = g := by
  rw [AddMonoidAlgebra.lift_unique' f, AddMonoidAlgebra.lift_unique' g]
  congr 1; ext ⟨m, d⟩; exact h m d

end Basic

section Grading
variable (k : Type u) [CommRing k]

/-- Additive degree homomorphism `ℤ × ℤ →+ ℤ` sending `(m, d) ↦ 2 * d`. -/
def gradedLaurentTwoDeg : ℤ × ℤ →+ ℤ := ⟨⟨fun p ↦ 2 * p.2, by simp⟩, fun _ _ ↦ by simp [mul_add]⟩

@[simp, grind =] theorem gradedLaurentTwoDeg_apply (m d : ℤ) :
    gradedLaurentTwoDeg (m, d) = 2 * d := rfl

/-- Explicit `ℤ`-grading on `GradedLaurentTwo k` supported on `{(m, d) | 2 * d = n}`. -/
noncomputable def gradedLaurentTwoGrading : ℤ → Submodule k (GradedLaurentTwo k) :=
  AddMonoidAlgebra.gradeBy k gradedLaurentTwoDeg

/-- Definitional unfolding of `LaurentPolynomial.gradedLaurentTwoGrading`. -/
theorem gradedLaurentTwoGrading_def (n : ℤ) :
    gradedLaurentTwoGrading k n = AddMonoidAlgebra.gradeBy k gradedLaurentTwoDeg n := rfl

@[simp, grind =] theorem mem_gradedLaurentTwoGrading_iff {n : ℤ} {f : GradedLaurentTwo k} :
    f ∈ gradedLaurentTwoGrading k n ↔ ∀ m d : ℤ, (m, d) ∈ f.coeff.support → 2 * d = n :=
  ⟨fun hf m d hmd ↦ hf (m, d) hmd, fun hf p hp ↦ hf p.1 p.2 hp⟩

/-- Canonical `GradedAlgebra` instance on `GradedLaurentTwo k`. -/
noncomputable instance instGradedAlgebraGradedLaurentTwo :
    GradedAlgebra (gradedLaurentTwoGrading k) :=
  AddMonoidAlgebra.gradeBy.gradedAlgebra gradedLaurentTwoDeg

/-- A single term `single (m, d) c` has homogeneous degree `2 * d`. -/
theorem single_mem_gradedLaurentTwoGrading (m d : ℤ) (c : k) :
    (AddMonoidAlgebra.single (m, d) c : GradedLaurentTwo k) ∈ gradedLaurentTwoGrading k (2 * d) :=
  AddMonoidAlgebra.single_mem_gradeBy gradedLaurentTwoDeg (m, d) c

/-- The monomial `monomial m d` has homogeneous degree `2 * d`. -/
theorem monomial_mem_gradedLaurentTwoGrading (m d : ℤ) :
    (monomial m d : GradedLaurentTwo k) ∈ gradedLaurentTwoGrading k (2 * d) :=
  single_mem_gradedLaurentTwoGrading k m d 1

theorem varX_mem_grading_zero :
    (varX : GradedLaurentTwo k) ∈ gradedLaurentTwoGrading k 0 :=
  monomial_mem_gradedLaurentTwoGrading k 1 0

theorem varU_mem_grading_two :
    (varU : GradedLaurentTwo k) ∈ gradedLaurentTwoGrading k 2 :=
  monomial_mem_gradedLaurentTwoGrading k 0 1

/-- Every odd-degree graded piece of `GradedLaurentTwo k` is `⊥`. -/
theorem gradedLaurentTwoGrading_odd_eq_bot {n : ℤ} (hn : Odd n) :
    gradedLaurentTwoGrading k n = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf; apply AddMonoidAlgebra.coeff_inj.mp; ext ⟨m, d⟩
  by_contra hne
  have := (mem_gradedLaurentTwoGrading_iff k).mp hf m d (Finsupp.mem_support_iff.mpr hne)
  obtain ⟨r, rfl⟩ := hn; omega

/-- A `k`-algebra automorphism of `GradedLaurentTwo k` is *graded* if it preserves each graded
submodule `gradedLaurentTwoGrading k n`. -/
def IsGradedAlgEquiv (φ : GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k) : Prop :=
  ∀ n : ℤ, ∀ x : GradedLaurentTwo k,
    x ∈ gradedLaurentTwoGrading k n → φ x ∈ gradedLaurentTwoGrading k n

@[simp, grind =] theorem isGradedAlgEquiv_iff {φ : GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k} :
    IsGradedAlgEquiv k φ ↔ ∀ n x, x ∈ gradedLaurentTwoGrading k n →
      φ x ∈ gradedLaurentTwoGrading k n := Iff.rfl

/-- The identity automorphism is graded. -/
theorem isGradedAlgEquiv_refl :
    IsGradedAlgEquiv k (AlgEquiv.refl : GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k) :=
  fun _ _ hx ↦ hx

/-- The composition of two graded automorphisms is graded. -/
theorem isGradedAlgEquiv_trans {φ ψ : GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k}
    (hφ : IsGradedAlgEquiv k φ) (hψ : IsGradedAlgEquiv k ψ) :
    IsGradedAlgEquiv k (φ.trans ψ) := fun n x hx ↦ hψ n (φ x) (hφ n x hx)

/-- The inverse of a graded automorphism is graded. -/
theorem isGradedAlgEquiv_symm {φ : GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k}
    (hφ : IsGradedAlgEquiv k φ) : IsGradedAlgEquiv k φ.symm := by
  classical
  intro n y hy
  let dx := DirectSum.decompose (gradedLaurentTwoGrading k) (φ.symm y)
  have hdecomp : ∑ i ∈ dx.support, (dx i : GradedLaurentTwo k) = φ.symm y :=
    DirectSum.sum_support_decompose (gradedLaurentTwoGrading k) (φ.symm y)
  let rhs : ⨁ i : ℤ, gradedLaurentTwoGrading k i :=
    ∑ i ∈ dx.support, DirectSum.of (fun j ↦ gradedLaurentTwoGrading k j) i
      ⟨φ (dx i : GradedLaurentTwo k), hφ i _ (dx i).2⟩
  have hEq : DirectSum.decompose (gradedLaurentTwoGrading k) y = rhs := by
    apply (DirectSum.decompose (gradedLaurentTwoGrading k)).symm.injective
    rw [Equiv.symm_apply_apply]
    change y = DirectSum.coeAddMonoidHom (gradedLaurentTwoGrading k) rhs
    rw [map_sum, ← show ∑ i ∈ dx.support, φ (dx i : GradedLaurentTwo k) = y by
      rw [← map_sum, hdecomp, φ.apply_symm_apply]]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hzero : ∀ i ∈ dx.support, i ≠ n → (dx i : GradedLaurentTwo k) = 0 := by
    intro i hi hin; have hval := congrArg (fun d ↦ (d i : GradedLaurentTwo k)) hEq
    rw [show (DirectSum.decompose (gradedLaurentTwoGrading k) y i : GradedLaurentTwo k) = 0 by
        rw [DirectSum.decompose_of_mem (gradedLaurentTwoGrading k) hy,
          DirectSum.of_eq_of_ne _ _ _ hin]; rfl,
      show (rhs i : GradedLaurentTwo k) = φ (dx i : GradedLaurentTwo k) by
        rw [show rhs i = ∑ j ∈ dx.support, (DirectSum.of (fun r ↦ gradedLaurentTwoGrading k r) j
          ⟨φ (dx j : GradedLaurentTwo k), hφ j _ (dx j).2⟩) i by simp [rhs],
          Submodule.coe_sum, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; rw [DirectSum.of_eq_of_ne _ _ _ hji.symm]; rfl
        · exact fun hni ↦ (hni hi).elim] at hval
    exact φ.injective (hval.symm.trans (map_zero φ).symm)
  rw [← hdecomp]
  by_cases hn : n ∈ dx.support
  · rw [Finset.sum_eq_single n hzero (fun hnn ↦ (hnn hn).elim)]; exact (dx n).2
  · rw [Finset.sum_eq_zero fun i hi ↦ hzero i hi (fun h ↦ hn (h ▸ hi))]; exact Submodule.zero_mem _

/-- The subgroup `Aut^gr_k(k[x±¹, u±¹])` of degree-preserving `k`-algebra automorphisms. -/
def gradedAutGroup : Subgroup (GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k) where
  carrier := {φ | IsGradedAlgEquiv k φ}
  one_mem' := isGradedAlgEquiv_refl k
  mul_mem' := fun hφ hψ ↦ isGradedAlgEquiv_trans k hψ hφ
  inv_mem' := fun hφ ↦ isGradedAlgEquiv_symm k hφ

@[simp, grind =] theorem mem_gradedAutGroup_iff {φ : GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k} :
    φ ∈ gradedAutGroup k ↔ IsGradedAlgEquiv k φ := Iff.rfl

end Grading

section GradedAut
variable {k : Type u} [CommRing k]

/-- Algebra endomorphism of `GradedLaurentTwo k` sending `x ↦ α • x^ε` and `u ↦ β • x^n * u`. -/
noncomputable def gradedLaurentAutHom (α β : kˣ) (ε : ℤˣ) (n : ℤ) :
    GradedLaurentTwo k →ₐ[k] GradedLaurentTwo k :=
  AddMonoidAlgebra.lift k (GradedLaurentTwo k) (ℤ × ℤ)
    ⟨⟨fun p ↦ (((α ^ p.toAdd.1 * β ^ p.toAdd.2 : kˣ) : k) •
        monomial ((ε : ℤ) * p.toAdd.1 + n * p.toAdd.2) p.toAdd.2), by
      change (((α ^ (0 : ℤ) * β ^ (0 : ℤ) : kˣ) : k) • monomial ((ε : ℤ) * 0 + n * 0) 0) = 1; simp⟩,
      fun p q ↦ by
        change (((α ^ (p.toAdd.1 + q.toAdd.1) * β ^ (p.toAdd.2 + q.toAdd.2) : kˣ) : k) •
            monomial ((ε : ℤ) * (p.toAdd.1 + q.toAdd.1) + n * (p.toAdd.2 + q.toAdd.2))
              (p.toAdd.2 + q.toAdd.2)) =
          (((α ^ p.toAdd.1 * β ^ p.toAdd.2 : kˣ) : k) •
              monomial ((ε : ℤ) * p.toAdd.1 + n * p.toAdd.2) p.toAdd.2) *
            (((α ^ q.toAdd.1 * β ^ q.toAdd.2 : kˣ) : k) •
              monomial ((ε : ℤ) * q.toAdd.1 + n * q.toAdd.2) q.toAdd.2)
        rw [smul_mul_smul_comm, monomial_mul_monomial,
          show ((α ^ (p.toAdd.1 + q.toAdd.1) * β ^ (p.toAdd.2 + q.toAdd.2) : kˣ) : k) =
            ((α ^ p.toAdd.1 * β ^ p.toAdd.2 : kˣ) : k) *
              ((α ^ q.toAdd.1 * β ^ q.toAdd.2 : kˣ) : k) by
            rw [← Units.val_mul, zpow_add, zpow_add]; congr 1; ac_rfl,
          show (ε : ℤ) * (p.toAdd.1 + q.toAdd.1) + n * (p.toAdd.2 + q.toAdd.2) =
            ((ε : ℤ) * p.toAdd.1 + n * p.toAdd.2) + ((ε : ℤ) * q.toAdd.1 + n * q.toAdd.2) by ring]⟩

private theorem gradedLaurentAutHom_single (α β : kˣ) (ε : ℤˣ) (n m d : ℤ) (c : k) :
    gradedLaurentAutHom α β ε n (AddMonoidAlgebra.single (m, d) c) =
      (c * ((α ^ m * β ^ d : kˣ) : k)) • monomial ((ε : ℤ) * m + n * d) d := by
  simp [gradedLaurentAutHom, smul_smul]

private theorem gradedLaurentAutHom_monomial (α β : kˣ) (ε : ℤˣ) (n m d : ℤ) :
    gradedLaurentAutHom α β ε n (monomial m d) =
      ((α ^ m * β ^ d : kˣ) : k) • monomial ((ε : ℤ) * m + n * d) d := by
  simpa [monomial] using gradedLaurentAutHom_single α β ε n m d 1

private theorem gradedLaurentAutHom_comp (α₁ β₁ α₂ β₂ : kˣ) (ε₁ ε₂ : ℤˣ) (n₁ n₂ : ℤ) :
    (gradedLaurentAutHom α₁ β₁ ε₁ n₁).comp (gradedLaurentAutHom α₂ β₂ ε₂ n₂) =
      gradedLaurentAutHom
        (α₂ * α₁ ^ (ε₂ : ℤ)) (β₂ * α₁ ^ n₂ * β₁) (ε₁ * ε₂) ((ε₁ : ℤ) * n₂ + n₁) := by
  apply gradedLaurentTwo_algHom_ext; intro m d
  rw [AlgHom.comp_apply, gradedLaurentAutHom_monomial, map_smul, gradedLaurentAutHom_monomial,
    smul_smul, gradedLaurentAutHom_monomial,
    show ((α₂ ^ m * β₂ ^ d : kˣ) : k) * ((α₁ ^ ((ε₂ : ℤ) * m + n₂ * d) * β₁ ^ d : kˣ) : k) =
      (((α₂ * α₁ ^ (ε₂ : ℤ)) ^ m * (β₂ * α₁ ^ n₂ * β₁) ^ d : kˣ) : k) by
      rw [← Units.val_mul]; congr 1
      rw [mul_zpow, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, zpow_add]; ac_rfl,
    show (ε₁ : ℤ) * ((ε₂ : ℤ) * m + n₂ * d) + n₁ * d =
      (((ε₁ * ε₂ : ℤˣ) : ℤ) * m + ((ε₁ : ℤ) * n₂ + n₁) * d) by simp only [Units.val_mul]; ring]

private theorem gradedLaurentAutHom_id :
    gradedLaurentAutHom (1 : kˣ) (1 : kˣ) (1 : ℤˣ) 0 = AlgHom.id k (GradedLaurentTwo k) := by
  apply gradedLaurentTwo_algHom_ext; intro m d
  rw [AlgHom.id_apply, gradedLaurentAutHom_monomial]; simp

/-- The genuine degree-preserving `k`-algebra automorphism of `GradedLaurentTwo k` sending
`x ↦ α • x^ε` and `u ↦ β • x^n * u`. -/
noncomputable def gradedLaurentAut (α β : kˣ) (ε : ℤˣ) (n : ℤ) :
    GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k :=
  AlgEquiv.ofAlgHom (gradedLaurentAutHom α β ε n)
    (gradedLaurentAutHom (α⁻¹ ^ (ε : ℤ)) (β⁻¹ * α ^ ((ε : ℤ) * n)) ε (-((ε : ℤ) * n)))
    (by rw [gradedLaurentAutHom_comp, int_units_mul_neg_mul_add, Int.units_mul_self,
          show α⁻¹ ^ (ε : ℤ) * α ^ (ε : ℤ) = 1 by rw [← mul_zpow, inv_mul_cancel, one_zpow],
          show β⁻¹ * α ^ ((ε : ℤ) * n) * α ^ (-((ε : ℤ) * n)) * β = 1 by
            rw [mul_assoc β⁻¹, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, inv_mul_cancel],
          gradedLaurentAutHom_id])
    (by rw [gradedLaurentAutHom_comp, Int.units_mul_self,
          show α * (α⁻¹ ^ (ε : ℤ)) ^ (ε : ℤ) = 1 by
            rw [← zpow_mul, int_units_sq_val ε, zpow_one, mul_inv_cancel],
          show β * (α⁻¹ ^ (ε : ℤ)) ^ n * (β⁻¹ * α ^ ((ε : ℤ) * n)) = 1 by
            rw [← zpow_mul, inv_zpow, mul_comm β, mul_assoc, ← mul_assoc β, mul_inv_cancel,
              one_mul, inv_mul_cancel],
          show (ε : ℤ) * n + -((ε : ℤ) * n) = 0 by ring, gradedLaurentAutHom_id])

@[simp, grind =] theorem gradedLaurentAut_monomial (α β : kˣ) (ε : ℤˣ) (n m d : ℤ) :
    gradedLaurentAut α β ε n (monomial m d) =
      ((α ^ m * β ^ d : kˣ) : k) • monomial ((ε : ℤ) * m + n * d) d :=
  gradedLaurentAutHom_monomial α β ε n m d

@[simp] theorem gradedLaurentAut_single (α β : kˣ) (ε : ℤˣ) (n m d : ℤ) (c : k) :
    gradedLaurentAut α β ε n (AddMonoidAlgebra.single (m, d) c) =
      (c * ((α ^ m * β ^ d : kˣ) : k)) • monomial ((ε : ℤ) * m + n * d) d :=
  gradedLaurentAutHom_single α β ε n m d c

@[simp, grind =] theorem gradedLaurentAut_varX (α β : kˣ) (ε : ℤˣ) (n : ℤ) :
    gradedLaurentAut α β ε n varX = (α : k) • monomial (ε : ℤ) 0 := by simp [varX, monomial]

@[simp, grind =] theorem gradedLaurentAut_varU (α β : kˣ) (ε : ℤˣ) (n : ℤ) :
    gradedLaurentAut α β ε n varU = (β : k) • (monomial n 0 * varU) := by
  rw [← monomial_zero_one, gradedLaurentAut_monomial]; simp

@[simp] theorem gradedLaurentAut_one :
    gradedLaurentAut (1 : kˣ) (1 : kˣ) (1 : ℤˣ) 0 = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective gradedLaurentAutHom_id

/-- Multiplication law for `gradedLaurentAut`. -/
theorem gradedLaurentAut_mul (α₁ β₁ α₂ β₂ : kˣ) (ε₁ ε₂ : ℤˣ) (n₁ n₂ : ℤ) :
    gradedLaurentAut α₁ β₁ ε₁ n₁ * gradedLaurentAut α₂ β₂ ε₂ n₂ =
      gradedLaurentAut
        (α₂ * α₁ ^ (ε₂ : ℤ)) (β₂ * α₁ ^ n₂ * β₁) (ε₁ * ε₂) ((ε₁ : ℤ) * n₂ + n₁) :=
  AlgEquiv.coe_toAlgHom_injective (gradedLaurentAutHom_comp α₁ β₁ α₂ β₂ ε₁ ε₂ n₁ n₂)

/-- `AlgEquiv.trans` composition law for `gradedLaurentAut`. -/
theorem gradedLaurentAut_trans (α₁ β₁ α₂ β₂ : kˣ) (ε₁ ε₂ : ℤˣ) (n₁ n₂ : ℤ) :
    (gradedLaurentAut α₁ β₁ ε₁ n₁).trans (gradedLaurentAut α₂ β₂ ε₂ n₂) =
      gradedLaurentAut
        (α₁ * α₂ ^ (ε₁ : ℤ)) (β₁ * α₂ ^ n₁ * β₂) (ε₂ * ε₁) ((ε₂ : ℤ) * n₁ + n₂) :=
  gradedLaurentAut_mul α₂ β₂ α₁ β₁ ε₂ ε₁ n₂ n₁

/-- Explicit inverse formula for `gradedLaurentAut`. -/
@[simp] theorem gradedLaurentAut_symm (α β : kˣ) (ε : ℤˣ) (n : ℤ) :
    (gradedLaurentAut α β ε n).symm =
      gradedLaurentAut (α⁻¹ ^ (ε : ℤ)) (β⁻¹ * α ^ ((ε : ℤ) * n)) ε (-((ε : ℤ) * n)) :=
  AlgEquiv.coe_toAlgHom_injective rfl

/-- Every `gradedLaurentAut α β ε n` preserves `gradedLaurentTwoGrading k`. -/
theorem isGradedAlgEquiv_gradedLaurentAut (α β : kˣ) (ε : ℤˣ) (n : ℤ) :
    IsGradedAlgEquiv k (gradedLaurentAut α β ε n) := by
  intro r f hf; rw [(AddMonoidAlgebra.sum_coeff_single f).symm, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun ⟨m, d⟩ hp ↦ ?_
  rw [gradedLaurentAut_single, ← (mem_gradedLaurentTwoGrading_iff k).mp hf m d hp]
  exact Submodule.smul_mem _ _ (monomial_mem_gradedLaurentTwoGrading k ((ε : ℤ) * m + n * d) d)

/-- `gradedLaurentAut α β ε n` lies in `gradedAutGroup k`. -/
theorem gradedLaurentAut_mem_gradedAutGroup (α β : kˣ) (ε : ℤˣ) (n : ℤ) :
    gradedLaurentAut α β ε n ∈ gradedAutGroup k := isGradedAlgEquiv_gradedLaurentAut α β ε n

/-- Over any nontrivial commutative ring `k`, `gradedLaurentAut` is injective in `(α, β, ε, n)`. -/
theorem gradedLaurentAut_injective [Nontrivial k] {α₁ β₁ α₂ β₂ : kˣ} {ε₁ ε₂ : ℤˣ} {n₁ n₂ : ℤ}
    (h : gradedLaurentAut α₁ β₁ ε₁ n₁ = gradedLaurentAut α₂ β₂ ε₂ n₂) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ ε₁ = ε₂ ∧ n₁ = n₂ := by
  have hx := congrArg (fun φ : GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k ↦ φ varX) h
  have hu := congrArg (fun φ : GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k ↦ φ varU) h
  rw [gradedLaurentAut_varX, gradedLaurentAut_varX, smul_monomial, smul_monomial] at hx
  rw [gradedLaurentAut_varU, gradedLaurentAut_varU, ← monomial_zero_one, monomial_mul_monomial,
    monomial_mul_monomial, add_zero, add_zero, zero_add, smul_monomial, smul_monomial] at hu
  obtain ⟨hεp, hα⟩ := (AddMonoidAlgebra.single_inj.mp hx).resolve_right (fun hc ↦ α₁.ne_zero hc.1)
  obtain ⟨hnp, hβ⟩ := (AddMonoidAlgebra.single_inj.mp hu).resolve_right (fun hc ↦ β₁.ne_zero hc.1)
  exact ⟨Units.ext hα, Units.ext hβ, Units.ext (congrArg Prod.fst hεp), congrArg Prod.fst hnp⟩

variable (k) in
/-- Automorphism of `kˣ × kˣ` induced by conjugation by `g ∈ upperSignShearSubgroup`. -/
def gradedAutActionAut (g : Matrix.upperSignShearSubgroup) : MulAut (kˣ × kˣ) :=
  ⟨⟨fun p ↦ (p.1 ^ (Matrix.upperSignShearDet g : ℤ),
      p.1 ^ (-((Matrix.upperSignShearDet g : ℤ) * (g.1 0 1))) * p.2),
    fun p ↦ (p.1 ^ (Matrix.upperSignShearDet g : ℤ), p.1 ^ (g.1 0 1) * p.2),
    fun p ↦ Prod.ext (by simp only [← zpow_mul, int_units_sq_val, zpow_one])
      (by simp only [← zpow_mul, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]),
    fun p ↦ Prod.ext (by simp only [← zpow_mul, int_units_sq_val, zpow_one])
      (by simp only [← zpow_mul, ← mul_assoc, ← zpow_add, int_units_mul_neg_mul_add, zpow_zero,
        one_mul])⟩,
   fun p q ↦ Prod.ext (mul_zpow p.1 q.1 _)
     (by simp only [Prod.fst_mul, Prod.snd_mul, mul_zpow]; ac_rfl)⟩

variable (k) in
/-- Conjugation action `H →* MulAut (kˣ × kˣ)` of `H = Matrix.upperSignShearSubgroup` on `(kˣ)²`. -/
def gradedAutAction : Matrix.upperSignShearSubgroup →* MulAut (kˣ × kˣ) where
  toFun := gradedAutActionAut k
  map_one' := by ext p : 1; apply Prod.ext <;> simp [gradedAutActionAut]
  map_mul' g₁ g₂ := by
    obtain ⟨ε₁, n₁, h₁⟩ := g₁.2; obtain ⟨ε₂, n₂, h₂⟩ := g₂.2
    have hg₁ : g₁ = Matrix.upperSignShearElem ε₁ n₁ := Subtype.ext h₁
    have hg₂ : g₂ = Matrix.upperSignShearElem ε₂ n₂ := Subtype.ext h₂
    subst hg₁ hg₂; ext p : 1; apply Prod.ext
    · simp [gradedAutActionAut, ← zpow_mul, mul_comm]
    · simp only [gradedAutActionAut, MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        Matrix.upperSignShearElem_mul, Matrix.upperSignShearDet_elem, Matrix.coe_upperSignShearElem,
        Matrix.upperSignShearGL_apply_01, ← zpow_mul, ← mul_assoc, ← zpow_add]
      congr 2; rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> simp <;> ring

theorem gradedAutAction_elem_apply (ε : ℤˣ) (n : ℤ) (α β : kˣ) :
    gradedAutAction k (Matrix.upperSignShearElem ε n) (α, β) =
      (α ^ (ε : ℤ), α ^ (-((ε : ℤ) * n)) * β) := by
  change (α ^ (Matrix.upperSignShearDet (Matrix.upperSignShearElem ε n) : ℤ),
    α ^ (-((Matrix.upperSignShearDet (Matrix.upperSignShearElem ε n) : ℤ) *
      ((Matrix.upperSignShearElem ε n).1 0 1))) * β) = _
  rw [Matrix.upperSignShearDet_elem, Matrix.coe_upperSignShearElem,
    Matrix.upperSignShearGL_apply_01]

/-- Canonical homomorphism `(kˣ × kˣ) ⋊ upperSignShearSubgroup →* gradedAutGroup k`. -/
noncomputable def semidirectToGradedAutGroup :
    (kˣ × kˣ) ⋊[gradedAutAction k] Matrix.upperSignShearSubgroup →* gradedAutGroup k :=
  SemidirectProduct.lift
    ⟨⟨fun p ↦ ⟨gradedLaurentAut p.1 p.2 1 0, gradedLaurentAut_mem_gradedAutGroup _ _ _ _⟩,
      Subtype.ext gradedLaurentAut_one⟩, fun p q ↦ Subtype.ext <| by
        change gradedLaurentAut (p.1 * q.1) (p.2 * q.2) 1 0 =
          gradedLaurentAut p.1 p.2 1 0 * gradedLaurentAut q.1 q.2 1 0
        rw [gradedLaurentAut_mul]; simp [mul_comm]⟩
    ⟨⟨fun g ↦ ⟨gradedLaurentAut 1 1 (Matrix.upperSignShearDet g) (g.1 0 1),
        gradedLaurentAut_mem_gradedAutGroup _ _ _ _⟩, Subtype.ext <| by
        change gradedLaurentAut (1 : kˣ) 1 (Matrix.upperSignShearDet 1)
          ((1 : Matrix.upperSignShearSubgroup).1 0 1) = AlgEquiv.refl; simp⟩,
      fun g₁ g₂ ↦ Subtype.ext <| by
        obtain ⟨ε₁, n₁, h₁⟩ := g₁.2; obtain ⟨ε₂, n₂, h₂⟩ := g₂.2
        have hg₁ : g₁ = Matrix.upperSignShearElem ε₁ n₁ := Subtype.ext h₁
        have hg₂ : g₂ = Matrix.upperSignShearElem ε₂ n₂ := Subtype.ext h₂
        subst hg₁ hg₂
        simp only [Matrix.upperSignShearElem_mul, Matrix.upperSignShearDet_elem,
          Matrix.coe_upperSignShearElem, Matrix.upperSignShearGL_apply_01, Subgroup.coe_mul,
          gradedLaurentAut_mul]; simp⟩
    (fun g ↦ by
      obtain ⟨ε, n, hg⟩ := g.2; have hg' : g = Matrix.upperSignShearElem ε n := Subtype.ext hg
      subst hg'; ext ⟨α, β⟩ : 1; apply Subtype.ext
      simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, MulAut.conj_apply,
        MulEquiv.coe_toMonoidHom, Subgroup.coe_mul, InvMemClass.coe_inv,
        Matrix.upperSignShearDet_elem, Matrix.coe_upperSignShearElem,
        Matrix.upperSignShearGL_apply_01]
      rw [gradedAutAction_elem_apply ε n α β,
        show (gradedLaurentAut (1 : kˣ) 1 ε n)⁻¹ =
          gradedLaurentAut (1 : kˣ) 1 ε (-((ε : ℤ) * n)) by
          change (gradedLaurentAut (1 : kˣ) 1 ε n).symm = _; simp,
        gradedLaurentAut_mul, gradedLaurentAut_mul]
      simp only [one_zpow, mul_one, one_mul, zpow_zero, mul_zero, zero_add, Units.val_one,
        Int.units_mul_self, mul_comm β, int_units_mul_neg_mul_add])

theorem coe_semidirectToGradedAutGroup (α β : kˣ) (ε : ℤˣ) (n : ℤ) :
    (semidirectToGradedAutGroup ⟨(α, β), Matrix.upperSignShearElem ε n⟩ :
        GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k) =
      gradedLaurentAut (α ^ (ε : ℤ)) (α ^ n * β) ε n := by
  change gradedLaurentAut α β 1 0 *
      gradedLaurentAut 1 1 (Matrix.upperSignShearDet (Matrix.upperSignShearElem ε n))
        ((Matrix.upperSignShearElem ε n).1 0 1) = _
  rw [Matrix.upperSignShearDet_elem, Matrix.coe_upperSignShearElem,
    Matrix.upperSignShearGL_apply_01, gradedLaurentAut_mul]; simp

/-- Over any nontrivial ring `k`, `semidirectToGradedAutGroup` is injective. -/
theorem semidirectToGradedAutGroup_injective [Nontrivial k] :
    Function.Injective (semidirectToGradedAutGroup (k := k)) := by
  rintro ⟨⟨α₁, β₁⟩, g₁⟩ ⟨⟨α₂, β₂⟩, g₂⟩ h
  obtain ⟨ε₁, n₁, h₁⟩ := g₁.2; obtain ⟨ε₂, n₂, h₂⟩ := g₂.2
  have hg₁ : g₁ = Matrix.upperSignShearElem ε₁ n₁ := Subtype.ext h₁
  have hg₂ : g₂ = Matrix.upperSignShearElem ε₂ n₂ := Subtype.ext h₂
  subst hg₁ hg₂
  have hval := congrArg Subtype.val h; simp only [coe_semidirectToGradedAutGroup] at hval
  obtain ⟨hαp, hβp, rfl, rfl⟩ := gradedLaurentAut_injective hval
  have hα : α₁ = α₂ := by simpa [← zpow_mul, int_units_sq_val] using congrArg (· ^ (ε₁ : ℤ)) hαp
  subst hα; have hβ : β₁ = β₂ := mul_left_cancel hβp; subst hβ; rfl

private lemma smul_monomial_unit_val (c : kˣ) (m d : ℤ) :
    ((Units.map (Algebra.ofId k (GradedLaurentTwo k)).toMonoidHom c * monomialUnit m d :
        (GradedLaurentTwo k)ˣ) : GradedLaurentTwo k) = (c : k) • monomial m d := by
  rw [Units.val_mul, Units.coe_map]
  change algebraMap k (GradedLaurentTwo k) (c : k) * monomial m d = _
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

section Domain
variable [IsDomain k]

/-- Over an integral domain `k`, every unit of `GradedLaurentTwo k` is a single monomial. -/
theorem isUnit_iff_exists_smul_monomial (f : GradedLaurentTwo k) :
    IsUnit f ↔ ∃ (c : kˣ) (m d : ℤ), f = (c : k) • monomial m d := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨c, m, d, hf⟩ ↦
    ⟨Units.map (Algebra.ofId k (GradedLaurentTwo k)).toMonoidHom c * monomialUnit m d,
      (smul_monomial_unit_val c m d).trans hf.symm⟩⟩
  let p := AddMonoidAlgebra.unitsEquiv u
  exact ⟨p.1, (p.2.toAdd : ℤ × ℤ).1, (p.2.toAdd : ℤ × ℤ).2, by
    rw [← hu, AddMonoidAlgebra.val_eq_single_unitsEquiv u, smul_monomial]⟩

/-- Over an integral domain `k`, every homogeneous unit of degree `2 * d` is `c • monomial m d`. -/
theorem exists_smul_monomial_of_isUnit_of_mem_grading {f : GradedLaurentTwo k} {d : ℤ}
    (hu : IsUnit f) (hdeg : f ∈ gradedLaurentTwoGrading k (2 * d)) :
    ∃ (c : kˣ) (m : ℤ), f = (c : k) • monomial m d := by
  obtain ⟨c, m, d', rfl⟩ := (isUnit_iff_exists_smul_monomial f).mp hu
  have hmem : (m, d') ∈ (((c : k) • monomial m d' : GradedLaurentTwo k)).coeff.support := by
    rw [smul_monomial, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single]; simp [c.ne_zero]
  have := (mem_gradedLaurentTwoGrading_iff k).mp hdeg m d' hmem
  exact ⟨c, m, (show d' = d by omega) ▸ rfl⟩

/-- **Classification of graded automorphisms over an integral domain**: every degree-preserving
`k`-algebra automorphism equals `gradedLaurentAut α β ε n` for unique `(α, β, ε, n)`. -/
theorem existsUnique_gradedLaurentAut_of_isGradedAlgEquiv
    (φ : GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k) (hφ : IsGradedAlgEquiv k φ) :
    ∃! t : (kˣ × kˣ) × (ℤˣ × ℤ), φ = gradedLaurentAut t.1.1 t.1.2 t.2.1 t.2.2 := by
  obtain ⟨α, e, hx⟩ := exists_smul_monomial_of_isUnit_of_mem_grading
    (unitX.map (φ : GradedLaurentTwo k →* GradedLaurentTwo k)).isUnit
    (by simpa using hφ 0 varX (varX_mem_grading_zero k))
  obtain ⟨β, n, hu⟩ := exists_smul_monomial_of_isUnit_of_mem_grading
    (unitU.map (φ : GradedLaurentTwo k →* GradedLaurentTwo k)).isUnit
    (by simpa using hφ 2 varU (varU_mem_grading_two k))
  obtain ⟨γ, e', hx'⟩ := exists_smul_monomial_of_isUnit_of_mem_grading
    (unitX.map (φ.symm : GradedLaurentTwo k →* GradedLaurentTwo k)).isUnit
    (by simpa using isGradedAlgEquiv_symm k hφ 0 varX (varX_mem_grading_zero k))
  have hmapX : Units.map (φ : GradedLaurentTwo k →* GradedLaurentTwo k) unitX =
      Units.map (Algebra.ofId k (GradedLaurentTwo k)).toMonoidHom α * monomialUnit e 0 :=
    Units.ext (hx.trans (smul_monomial_unit_val α e 0).symm)
  have hφ_mon : ∀ a : ℤ, φ (monomial a 0) = ((α ^ a : kˣ) : k) • monomial (e * a) 0 := fun a ↦ by
    have hpow := congrArg (fun w : (GradedLaurentTwo k)ˣ ↦
      ((w ^ a : (GradedLaurentTwo k)ˣ) : GradedLaurentTwo k)) hmapX
    rw [show (((Units.map (φ : GradedLaurentTwo k →* GradedLaurentTwo k) unitX) ^ a :
        (GradedLaurentTwo k)ˣ) : GradedLaurentTwo k) = φ (monomial a 0) by
      rw [← map_zpow, Units.coe_map, unitX_zpow]; rfl,
      show (((Units.map (Algebra.ofId k (GradedLaurentTwo k)).toMonoidHom α *
        monomialUnit e 0) ^ a : (GradedLaurentTwo k)ˣ) : GradedLaurentTwo k) =
        ((α ^ a : kˣ) : k) • monomial (e * a) 0 by
      rw [mul_zpow, ← map_zpow, monomialUnit_zpow, zero_mul]; exact smul_monomial_unit_val _ _ _]
      at hpow
    exact hpow
  have hcomp : (varX : GradedLaurentTwo k) = ((γ * α ^ e' : kˣ) : k) • monomial (e * e') 0 := by
    have h1 := congrArg φ hx'; change φ (φ.symm varX) = _ at h1
    rw [φ.apply_symm_apply, map_smul, hφ_mon e', smul_smul] at h1; simpa [Units.val_mul] using h1
  rw [varX_def, smul_monomial] at hcomp
  have hee' : 1 = e * e' := congrArg Prod.fst
    ((AddMonoidAlgebra.single_inj.mp hcomp).resolve_right (fun hc ↦ one_ne_zero hc.1)).1
  let ε : ℤˣ := ⟨e, e', hee'.symm, (mul_comm e' e).trans hee'.symm⟩
  have hφ_eq : φ = gradedLaurentAut α β ε n := by
    apply AlgEquiv.coe_toAlgHom_injective; apply gradedLaurentTwo_algHom_ext; intro m d
    change φ (monomial m d) = gradedLaurentAut α β ε n (monomial m d)
    rw [monomial_eq_zpow m d, map_mul, map_mul]
    refine congrArg₂ (· * ·) (by rw [unitX_zpow, coe_monomialUnit, hφ_mon m,
      gradedLaurentAut_monomial]; simp [ε]) ?_
    have hmapU : Units.map (φ : GradedLaurentTwo k →* GradedLaurentTwo k) unitU =
        Units.map (gradedLaurentAut α β ε n : GradedLaurentTwo k →* GradedLaurentTwo k) unitU :=
      Units.ext (hu.trans (by
        change (β : k) • monomial n 1 = gradedLaurentAut α β ε n varU
        rw [gradedLaurentAut_varU, ← monomial_zero_one, monomial_mul_monomial, add_zero, zero_add]))
    simpa [← map_zpow] using congrArg (fun w : (GradedLaurentTwo k)ˣ ↦
      ((w ^ d : (GradedLaurentTwo k)ˣ) : GradedLaurentTwo k)) hmapU
  refine ⟨((α, β), (ε, n)), hφ_eq, fun ⟨⟨α', β'⟩, ⟨ε', n'⟩⟩ h' ↦ ?_⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := gradedLaurentAut_injective (h'.symm.trans hφ_eq); rfl

/-- Over an integral domain `k`, `semidirectToGradedAutGroup` is surjective. -/
theorem semidirectToGradedAutGroup_surjective :
    Function.Surjective (semidirectToGradedAutGroup (k := k)) := by
  intro ⟨φ, hφ⟩
  obtain ⟨⟨⟨α, β⟩, ⟨ε, n⟩⟩, rfl, -⟩ := existsUnique_gradedLaurentAut_of_isGradedAlgEquiv φ hφ
  refine ⟨⟨(α ^ (ε : ℤ), (α ^ (ε : ℤ))⁻¹ ^ n * β), Matrix.upperSignShearElem ε n⟩, Subtype.ext ?_⟩
  rw [coe_semidirectToGradedAutGroup]; simp [← zpow_mul, ← mul_assoc]

variable (k) in
/-- **Semidirect product classification**: over any integral domain `k`,
`Aut^gr_k(k[x±¹, u±¹]) ≃* (kˣ × kˣ) ⋊ upperSignShearSubgroup`. -/
noncomputable def gradedAutGroupMulEquiv :
    (kˣ × kˣ) ⋊[gradedAutAction k] Matrix.upperSignShearSubgroup ≃* gradedAutGroup k :=
  MulEquiv.ofBijective (semidirectToGradedAutGroup (k := k))
    ⟨semidirectToGradedAutGroup_injective, semidirectToGradedAutGroup_surjective⟩

theorem coe_gradedAutGroupMulEquiv_apply (α β : kˣ) (ε : ℤˣ) (n : ℤ) :
    (gradedAutGroupMulEquiv k ⟨(α, β), Matrix.upperSignShearElem ε n⟩ :
        GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k) =
      gradedLaurentAut (α ^ (ε : ℤ)) (α ^ n * β) ε n :=
  coe_semidirectToGradedAutGroup α β ε n

end Domain
end GradedAut

section ShearAndStabilizer
variable (k : Type u) [CommRing k]

/-- The shear automorphism `φ_n` fixing `varX` and sending `varU ↦ x^n * varU`. -/
noncomputable def shearAlgEquiv (n : ℤ) : GradedLaurentTwo k ≃ₐ[k] GradedLaurentTwo k :=
  gradedLaurentAut 1 1 1 n

/-- Definitional unfolding of `LaurentPolynomial.shearAlgEquiv`. -/
theorem shearAlgEquiv_def (n : ℤ) : shearAlgEquiv k n = gradedLaurentAut 1 1 1 n := rfl

@[simp] theorem shearAlgEquiv_zero : shearAlgEquiv k 0 = AlgEquiv.refl := gradedLaurentAut_one

@[simp] theorem shearAlgEquiv_varX (n : ℤ) : shearAlgEquiv k n varX = varX := by
  simp [shearAlgEquiv, varX, monomial]

@[simp] theorem shearAlgEquiv_varU (n : ℤ) : shearAlgEquiv k n varU = monomial n 0 * varU := by
  simp [shearAlgEquiv]

@[simp] theorem shearAlgEquiv_monomial (n m d : ℤ) :
    shearAlgEquiv k n (monomial m d) = monomial (m + n * d) d := by simp [shearAlgEquiv]

/-- Additive law `shearAlgEquiv k (n₁ + n₂) = shearAlgEquiv k n₁ * shearAlgEquiv k n₂`. -/
theorem shearAlgEquiv_add (n₁ n₂ : ℤ) :
    shearAlgEquiv k (n₁ + n₂) = shearAlgEquiv k n₁ * shearAlgEquiv k n₂ := by
  rw [shearAlgEquiv, shearAlgEquiv, shearAlgEquiv, gradedLaurentAut_mul]; simp [add_comm]

/-- `shearAlgEquiv k n` is degree-preserving. -/
theorem isGradedAlgEquiv_shearAlgEquiv (n : ℤ) : IsGradedAlgEquiv k (shearAlgEquiv k n) :=
  isGradedAlgEquiv_gradedLaurentAut 1 1 1 n

/-- **2-periodicity stabilizer criterion**: `gradedLaurentAut α β ε n` fixes `varU` iff
`β = 1 ∧ n = 0`. -/
theorem gradedLaurentAut_varU_eq_varU_iff [Nontrivial k] (α β : kˣ) (ε : ℤˣ) (n : ℤ) :
    gradedLaurentAut α β ε n varU = varU ↔ β = 1 ∧ n = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; simp⟩
  rw [gradedLaurentAut_varU, ← monomial_zero_one, monomial_mul_monomial, add_zero, zero_add,
    smul_monomial, monomial_def] at h
  obtain ⟨hnp, hβ⟩ := (AddMonoidAlgebra.single_inj.mp h).resolve_right (fun hc ↦ β.ne_zero hc.1)
  exact ⟨Units.ext hβ, congrArg Prod.fst hnp⟩

/-- Over any nontrivial commutative ring `k`, `shearAlgEquiv k n` fixes `varU` iff `n = 0`. -/
theorem shearAlgEquiv_varU_eq_varU_iff [Nontrivial k] (n : ℤ) :
    shearAlgEquiv k n varU = varU ↔ n = 0 := by
  rw [shearAlgEquiv_def, gradedLaurentAut_varU_eq_varU_iff]; simp

/-- **Free transitive torsor action on homogeneous degree-`2` units** over an integral domain. -/
theorem degTwoUnit_existsUnique_degZeroUnit_mul [IsDomain k] {u₁ u₂ : GradedLaurentTwo k}
    (hu₁ : IsUnit u₁) (hd₁ : u₁ ∈ gradedLaurentTwoGrading k 2)
    (hu₂ : IsUnit u₂) (hd₂ : u₂ ∈ gradedLaurentTwoGrading k 2) :
    ∃! p : kˣ × ℤ, ((p.1 : k) • monomial p.2 0) * u₁ = u₂ := by
  obtain ⟨c₁, m₁, rfl⟩ := exists_smul_monomial_of_isUnit_of_mem_grading hu₁ (by simpa using hd₁)
  obtain ⟨c₂, m₂, rfl⟩ := exists_smul_monomial_of_isUnit_of_mem_grading hu₂ (by simpa using hd₂)
  refine ⟨(c₂ * c₁⁻¹, m₂ - m₁), by dsimp only; rw [smul_mul_smul_comm, monomial_mul_monomial]; simp,
    fun ⟨c, m⟩ h ↦ ?_⟩
  dsimp only at h
  rw [smul_mul_smul_comm, monomial_mul_monomial, zero_add, smul_monomial, smul_monomial] at h
  obtain ⟨hmp, hcp⟩ := (AddMonoidAlgebra.single_inj.mp h).resolve_right
    (fun hc ↦ mul_ne_zero c.ne_zero c₁.ne_zero hc.1)
  exact Prod.ext (eq_mul_inv_of_mul_eq (Units.ext hcp)) (eq_sub_of_add_eq (congrArg Prod.fst hmp))

/-- The stabilizer subgroup of `varU` inside `gradedAutGroup k`. -/
def stabilizerVarU : Subgroup (gradedAutGroup k) where
  carrier := {φ | φ.1 varU = varU}
  one_mem' := rfl
  mul_mem' := fun {φ ψ} (hφ : φ.1 varU = varU) (hψ : ψ.1 varU = varU) ↦ by
    change φ.1 (ψ.1 varU) = varU; rw [hψ, hφ]
  inv_mem' := fun {φ} (hφ : φ.1 varU = varU) ↦ by
    change φ.1.symm varU = varU; exact φ.1.injective (by rw [φ.1.apply_symm_apply, hφ])

@[simp, grind =] theorem mem_stabilizerVarU_iff (φ : gradedAutGroup k) :
    φ ∈ stabilizerVarU k ↔ φ.1 varU = varU := Iff.rfl

/-- Canonical embedding `k[T, T⁻¹] →ₐ[k] GradedLaurentTwo k` as the degree-`0` subalgebra. -/
noncomputable def laurentToDegZero : LaurentPolynomial k →ₐ[k] GradedLaurentTwo k :=
  AddMonoidAlgebra.lift k (GradedLaurentTwo k) ℤ
    ⟨⟨fun m ↦ monomial m.toAdd 0, monomial_zero_zero⟩,
      fun a b ↦ (monomial_mul_monomial a.toAdd 0 b.toAdd 0).symm⟩

/-- Canonical projection `GradedLaurentTwo k →ₐ[k] k[T, T⁻¹]` sending `varX ↦ T 1, varU ↦ 1`. -/
noncomputable def degZeroProj : GradedLaurentTwo k →ₐ[k] LaurentPolynomial k :=
  AddMonoidAlgebra.lift k (LaurentPolynomial k) (ℤ × ℤ)
    ⟨⟨fun p ↦ LaurentPolynomial.T p.toAdd.1, LaurentPolynomial.T_zero⟩,
      fun p q ↦ LaurentPolynomial.T_add p.toAdd.1 q.toAdd.1⟩

private lemma laurentOne_algHom_ext {A : Type*} [Semiring A] [Algebra k A]
    {f g : LaurentPolynomial k →ₐ[k] A}
    (h : ∀ m : ℤ, f (LaurentPolynomial.T m) = g (LaurentPolynomial.T m)) : f = g := by
  rw [AddMonoidAlgebra.lift_unique' f, AddMonoidAlgebra.lift_unique' g]
  congr 1; apply MonoidHom.ext; intro m; exact h m.toAdd

private lemma laurentToDegZero_T (m : ℤ) :
    laurentToDegZero k (LaurentPolynomial.T m) = monomial m 0 := by
  change AddMonoidAlgebra.lift k _ ℤ _ (AddMonoidAlgebra.single m 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]; rfl

private lemma degZeroProj_monomial (m d : ℤ) :
    degZeroProj k (monomial m d) = LaurentPolynomial.T m := by
  change AddMonoidAlgebra.lift k _ (ℤ × ℤ) _ (AddMonoidAlgebra.single (m, d) 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]; rfl

private lemma laurentToDegZero_mem_grading_zero (g : LaurentPolynomial k) :
    laurentToDegZero k g ∈ gradedLaurentTwoGrading k 0 := by
  rw [(AddMonoidAlgebra.sum_coeff_single g).symm, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun a _ ↦ ?_; rw [laurentToDegZero, AddMonoidAlgebra.lift_single]
  exact Submodule.smul_mem _ _ (monomial_mem_gradedLaurentTwoGrading k a 0)

private lemma degZeroProj_laurentToDegZero (g : LaurentPolynomial k) :
    degZeroProj k (laurentToDegZero k g) = g := by
  have h : (degZeroProj k).comp (laurentToDegZero k) = AlgHom.id k (LaurentPolynomial k) := by
    apply laurentOne_algHom_ext; intro m
    rw [AlgHom.comp_apply, AlgHom.id_apply, laurentToDegZero_T, degZeroProj_monomial]
  exact AlgHom.congr_fun h g

private lemma laurentToDegZero_degZeroProj_of_mem_zero {f : GradedLaurentTwo k}
    (hf : f ∈ gradedLaurentTwoGrading k 0) : laurentToDegZero k (degZeroProj k f) = f := by
  conv_lhs => rw [(AddMonoidAlgebra.sum_coeff_single f).symm, Finsupp.sum, map_sum, map_sum]
  conv_rhs => rw [(AddMonoidAlgebra.sum_coeff_single f).symm, Finsupp.sum]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  have hb : b = 0 := by have := (mem_gradedLaurentTwoGrading_iff k).mp hf a b hab; omega
  subst hb; rw [← smul_monomial, map_smul, map_smul, degZeroProj_monomial, laurentToDegZero_T]

/-- Auxiliary `k`-algebra endomorphism extending `ψ` by fixing `varU`. -/
noncomputable def extendLaurentOneHom (ψ : LaurentPolynomial k →ₐ[k] LaurentPolynomial k) :
    GradedLaurentTwo k →ₐ[k] GradedLaurentTwo k :=
  AddMonoidAlgebra.lift k (GradedLaurentTwo k) (ℤ × ℤ)
    ⟨⟨fun p ↦ laurentToDegZero k (ψ (LaurentPolynomial.T p.toAdd.1)) * monomial 0 p.toAdd.2,
      by change laurentToDegZero k (ψ (LaurentPolynomial.T 0)) * monomial 0 0 = 1; simp⟩,
      fun p q ↦ by
        change laurentToDegZero k (ψ (LaurentPolynomial.T (p.toAdd.1 + q.toAdd.1))) *
            monomial 0 (p.toAdd.2 + q.toAdd.2) =
          (laurentToDegZero k (ψ (LaurentPolynomial.T p.toAdd.1)) * monomial 0 p.toAdd.2) *
          (laurentToDegZero k (ψ (LaurentPolynomial.T q.toAdd.1)) * monomial 0 q.toAdd.2)
        rw [LaurentPolynomial.T_add, map_mul, map_mul, show
          (monomial 0 (p.toAdd.2 + q.toAdd.2) : GradedLaurentTwo k) =
            monomial 0 p.toAdd.2 * monomial 0 q.toAdd.2 by rw [monomial_mul_monomial, zero_add]]
        ring⟩

private lemma extendLaurentOneHom_monomial (ψ : LaurentPolynomial k →ₐ[k] LaurentPolynomial k)
    (m d : ℤ) : extendLaurentOneHom k ψ (monomial m d) =
      laurentToDegZero k (ψ (LaurentPolynomial.T m)) * monomial 0 d := by
  change AddMonoidAlgebra.lift k _ (ℤ × ℤ) _ (AddMonoidAlgebra.single (m, d) 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]; rfl

private lemma extendLaurentOneHom_comp (ψ₁ ψ₂ : LaurentPolynomial k →ₐ[k] LaurentPolynomial k) :
    (extendLaurentOneHom k ψ₁).comp (extendLaurentOneHom k ψ₂) =
      extendLaurentOneHom k (ψ₁.comp ψ₂) := by
  apply gradedLaurentTwo_algHom_ext; intro m d
  rw [AlgHom.comp_apply, extendLaurentOneHom_monomial, map_mul, extendLaurentOneHom_monomial,
    extendLaurentOneHom_monomial]
  have hEmbed : (extendLaurentOneHom k ψ₁).comp (laurentToDegZero k) =
      (laurentToDegZero k).comp ψ₁ := by
    apply laurentOne_algHom_ext; intro r
    rw [AlgHom.comp_apply, AlgHom.comp_apply, laurentToDegZero_T, extendLaurentOneHom_monomial,
      monomial_zero_zero, mul_one]
  rw [LaurentPolynomial.T_zero, map_one, map_one, one_mul, ← AlgHom.comp_apply, hEmbed,
    AlgHom.comp_apply, AlgHom.comp_apply]

private lemma extendLaurentOneHom_id :
    extendLaurentOneHom k (AlgHom.id k (LaurentPolynomial k)) =
      AlgHom.id k (GradedLaurentTwo k) := by
  apply gradedLaurentTwo_algHom_ext; intro m d
  rw [AlgHom.id_apply, extendLaurentOneHom_monomial, AlgHom.id_apply, laurentToDegZero_T,
    monomial_mul_monomial, add_zero, zero_add]

/-- **Stabilizer identification**: over any commutative ring `k`, `stabilizerVarU k ≃*
Aut_k(k[T, T⁻¹])`. -/
noncomputable def stabilizerVarUMulEquiv :
    stabilizerVarU k ≃* (LaurentPolynomial k ≃ₐ[k] LaurentPolynomial k) where
  toFun φ := AlgEquiv.ofAlgHom
    ((degZeroProj k).comp (φ.1.1.toAlgHom.comp (laurentToDegZero k)))
    ((degZeroProj k).comp (φ.1.1.symm.toAlgHom.comp (laurentToDegZero k)))
    (by apply laurentOne_algHom_ext; intro m
        simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgEquiv.coe_toAlgHom, laurentToDegZero_T]
        rw [laurentToDegZero_degZeroProj_of_mem_zero k
            (isGradedAlgEquiv_symm k φ.1.2 0 _ (monomial_mem_gradedLaurentTwoGrading k m 0)),
          φ.1.1.apply_symm_apply, degZeroProj_monomial])
    (by apply laurentOne_algHom_ext; intro m
        simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgEquiv.coe_toAlgHom, laurentToDegZero_T]
        rw [laurentToDegZero_degZeroProj_of_mem_zero k
            (φ.1.2 0 _ (monomial_mem_gradedLaurentTwoGrading k m 0)),
          φ.1.1.symm_apply_apply, degZeroProj_monomial])
  invFun ψ :=
    ⟨⟨AlgEquiv.ofAlgHom (extendLaurentOneHom k ψ.toAlgHom) (extendLaurentOneHom k ψ.symm.toAlgHom)
        (by rw [extendLaurentOneHom_comp,
              show ψ.toAlgHom.comp ψ.symm.toAlgHom = AlgHom.id k (LaurentPolynomial k) from
                AlgHom.ext ψ.apply_symm_apply, extendLaurentOneHom_id])
        (by rw [extendLaurentOneHom_comp,
              show ψ.symm.toAlgHom.comp ψ.toAlgHom = AlgHom.id k (LaurentPolynomial k) from
                AlgHom.ext ψ.symm_apply_apply, extendLaurentOneHom_id]),
      fun r f hf ↦ by
        rw [(AddMonoidAlgebra.sum_coeff_single f).symm, Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun ⟨m, d⟩ hp ↦ ?_
        rw [← smul_monomial, map_smul, ← (mem_gradedLaurentTwoGrading_iff k).mp hf m d hp]
        refine Submodule.smul_mem _ _ ?_
        change extendLaurentOneHom k ψ.toAlgHom (monomial m d) ∈ gradedLaurentTwoGrading k (2 * d)
        rw [extendLaurentOneHom_monomial]
        simpa using SetLike.GradedMul.mul_mem (laurentToDegZero_mem_grading_zero k _)
          (monomial_mem_gradedLaurentTwoGrading k 0 d)⟩,
     by change extendLaurentOneHom k ψ.toAlgHom (monomial 0 1) = varU
        rw [extendLaurentOneHom_monomial, LaurentPolynomial.T_zero, map_one, map_one, one_mul,
          monomial_zero_one]⟩
  left_inv φ := by
    apply Subtype.ext; apply Subtype.ext; apply AlgEquiv.coe_toAlgHom_injective
    apply gradedLaurentTwo_algHom_ext; intro m d
    change extendLaurentOneHom k _ (monomial m d) = φ.1.1 (monomial m d)
    have hmapU : Units.map (φ.1.1 : GradedLaurentTwo k →* GradedLaurentTwo k) unitU = unitU :=
      Units.ext φ.2
    have hφU : φ.1.1 (monomial 0 d) = monomial 0 d := by
      simpa [← map_zpow] using congrArg (fun w : (GradedLaurentTwo k)ˣ ↦
        ((w ^ d : (GradedLaurentTwo k)ˣ) : GradedLaurentTwo k)) hmapU
    rw [extendLaurentOneHom_monomial, show (monomial m d : GradedLaurentTwo k) =
        monomial m 0 * monomial 0 d by rw [monomial_mul_monomial, add_zero, zero_add], map_mul, hφU]
    congr 1
    change laurentToDegZero k
      (degZeroProj k (φ.1.1 (laurentToDegZero k (LaurentPolynomial.T m)))) = _
    rw [laurentToDegZero_T]
    exact laurentToDegZero_degZeroProj_of_mem_zero k
      (φ.1.2 0 _ (monomial_mem_gradedLaurentTwoGrading k m 0))
  right_inv ψ := by
    apply AlgEquiv.coe_toAlgHom_injective; apply laurentOne_algHom_ext; intro m
    change degZeroProj k
      (extendLaurentOneHom k ψ.toAlgHom (laurentToDegZero k (LaurentPolynomial.T m))) =
      ψ (LaurentPolynomial.T m)
    rw [laurentToDegZero_T, extendLaurentOneHom_monomial, monomial_zero_zero, mul_one,
      degZeroProj_laurentToDegZero]; rfl
  map_mul' φ₁ φ₂ := by
    apply AlgEquiv.coe_toAlgHom_injective; apply laurentOne_algHom_ext; intro m
    change degZeroProj k ((φ₁.1.1 * φ₂.1.1) (laurentToDegZero k (LaurentPolynomial.T m))) =
      degZeroProj k (φ₁.1.1 (laurentToDegZero k
        (degZeroProj k (φ₂.1.1 (laurentToDegZero k (LaurentPolynomial.T m))))))
    rw [laurentToDegZero_T, AlgEquiv.mul_apply, laurentToDegZero_degZeroProj_of_mem_zero k
      (φ₂.1.2 0 _ (monomial_mem_gradedLaurentTwoGrading k m 0))]

@[simp] theorem stabilizerVarUMulEquiv_apply_T (φ : stabilizerVarU k) (m : ℤ) :
    stabilizerVarUMulEquiv k φ (LaurentPolynomial.T m) = degZeroProj k (φ.1.1 (monomial m 0)) := by
  change degZeroProj k (φ.1.1 (laurentToDegZero k (LaurentPolynomial.T m))) = _
  rw [laurentToDegZero_T]

end ShearAndStabilizer

section Witnesses

/-- Concrete nontrivial shear witness over `ℚ`: `shearAlgEquiv ℚ 1` moves `varU`. -/
theorem shearAlgEquiv_rat_one_varU_ne_varU : shearAlgEquiv ℚ 1 varU ≠ varU := by
  intro h; have h0 : (1 : ℤ) = 0 := (shearAlgEquiv_varU_eq_varU_iff ℚ 1).mp h; omega

/-- Concrete trivial shear witness over `ℚ`: `shearAlgEquiv ℚ 0` is the identity automorphism. -/
theorem shearAlgEquiv_rat_zero_eq_refl : shearAlgEquiv ℚ 0 = AlgEquiv.refl := shearAlgEquiv_zero ℚ

/-- Negative witness for `IsGradedAlgEquiv`: swapping `varX` and `varU` is not graded over `ℚ`. -/
theorem exists_not_isGradedAlgEquiv_rat :
    ∃ φ : GradedLaurentTwo ℚ ≃ₐ[ℚ] GradedLaurentTwo ℚ, ¬ IsGradedAlgEquiv ℚ φ := by
  let swapHom : GradedLaurentTwo ℚ →ₐ[ℚ] GradedLaurentTwo ℚ :=
    AddMonoidAlgebra.lift ℚ (GradedLaurentTwo ℚ) (ℤ × ℤ)
      ⟨⟨fun p ↦ monomial p.toAdd.2 p.toAdd.1, monomial_zero_zero⟩,
        fun p q ↦ (monomial_mul_monomial p.toAdd.2 p.toAdd.1 q.toAdd.2 q.toAdd.1).symm⟩
  have hcomp : swapHom.comp swapHom = AlgHom.id ℚ (GradedLaurentTwo ℚ) := by
    apply gradedLaurentTwo_algHom_ext; intro m d; simp [swapHom, monomial]
  refine ⟨AlgEquiv.ofAlgHom swapHom swapHom hcomp hcomp, fun hgr ↦ ?_⟩
  have hx := hgr 0 varX (varX_mem_grading_zero ℚ)
  rw [show AlgEquiv.ofAlgHom swapHom swapHom hcomp hcomp varX = varU by
    simp [swapHom, varX, varU, monomial]] at hx
  have hmem : (0, 1) ∈ (varU : GradedLaurentTwo ℚ).coeff.support := by
    rw [varU_def, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single]; simp
  have h20 : (2 : ℤ) * 1 = 0 := (mem_gradedLaurentTwoGrading_iff ℚ).mp hx 0 1 hmem
  omega

end Witnesses

end LaurentPolynomial
end
