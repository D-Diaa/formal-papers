/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.SectionRing

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.LinearDisjoint
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RiemannRoch
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Section Rings of Divisors, Asymptotic Riemann--Roch Growth, and Genus-Zero Constant Descent

This module develops properties of the graded section ring
`TauCeti.Divisor.sectionRing D = ⨁ₙ L(nD)` of a divisor on an algebraic function field `F / k`,
asymptotic Riemann--Roch dimension formulas, vanishing of the index of specialty in genus zero,
and Chevalley's genus-zero constant-descent theorem over a perfect base field.

## Main definitions

* `PaperLib.FieldTheory.RiemannRochSectionDescentInterop.sectionRingGradeEquiv`: the `k`-linear
  isomorphism `L(nD) ≃ₗ[k] Divisor.sectionRingGrade D n` for every `n : ℕ`.
* `PaperLib.FieldTheory.RiemannRochSectionDescentInterop.monomialDegreeOneMulGradeMap`: the
  `k`-linear shift map `sectionRingGrade D n →ₗ[k] sectionRingGrade D (n + 1)` given by
  multiplication by `s X` for `s ∈ L(D)`.
* `PaperLib.FieldTheory.RiemannRochSectionDescentInterop.sectionRingPolesMap`: the injective
  `k`-algebra homomorphism `sectionRing (z)_∞ →ₐ[k] sectionRing (z)_∞'` induced by a
  function-field extension `F' / k'` over `F / k`.

## Main results

* `sectionRingGrade_dim_eq_divisorDim`: `finrank k (sectionRingGrade D n) = Divisor.dim (n • D)`,
  together with degree-zero, degree-one, monotonicity, linear-equivalence invariance, positive-part
  upper bound, and Riemann lower bound corollaries.
* `monomialDegreeOne_gradedMul_injective`, `sectionRingGrade_dim_mono_degree`,
  `dim_add_le_one_add_finrank_mul_riemannRochSpace`, `sectionRingGrade_mul_superadditive`, and
  `sectionRingGrade_poles_superadditive`: injectivity of multiplication by nonzero degree-one
  sections and superadditivity of graded dimensions under boundary-attaining sections.
* `sectionRingGrade_dim_eq_of_two_mul_genus_sub_one_le` and
  `sectionRing_hilbertGrowth_riemannRoch`: for `deg D > 0` over an exact constant field,
  `finrank k (sectionRingGrade D n) = n * deg D + 1 - g` whenever `2g - 1 ≤ n * deg D` (and in
  particular eventually for large `n`), with Hilbert slope and nonspeciality corollaries.
* `genusZero_indexOfSpecialty_vanishing` and `genusZero_indexOfSpecialty_eq_zero_iff`: in genus
  zero over an exact constant field, `i(D) = 0 ↔ -1 ≤ deg D`, yielding exact linear growth
  `finrank k (sectionRingGrade D n) = n * deg D + 1` for every divisor with `0 ≤ deg D`.
* `genusZeroDescent_sectionRing_polyBound`, `genusZeroDescent_indexOfSpecialty_vanishing`, and
  `genusZeroDescent_sectionRing_poles_eq`: over a perfect base field `k`, if a linearly disjoint
  constant extension `M / k` trivializes `F · M ≃ₐ[M] RatFunc M`, then `k` is exact in `F`,
  `i(D) = 0` for `deg D ≥ -1`, and `finrank k (sectionRingGrade D n) = n * deg D + 1` for every
  divisor `D` with `deg D ≥ 0`.
* Examples over `RatFunc ℚ` illustrating the dimension formulas and sharpness bounds.

All results are proved under standard Lean axioms.
-/

public section

open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin Polynomial WithZero

namespace PaperLib.FieldTheory.RiemannRochSectionDescentInterop

open TauCeti AlgebraicGeometry Polynomial

section GradedEquivAndDim

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### 1. Graded linear isomorphism `L(nD) ≃ₗ[k] sectionRingGrade D n` -/

/-- The `k`-linear isomorphism `f ↦ f Xⁿ` identifying the Riemann--Roch space `L(nD)` with the
degree-`n` graded piece of the section ring of `D`. -/
noncomputable def sectionRingGradeEquiv (D : Divisor k F) (n : ℕ) :
    riemannRochSpace (n • D) ≃ₗ[k] Divisor.sectionRingGrade D n :=
  coeffSubalgebra.gradeEquiv (fun m : ℕ ↦ riemannRochSpace (m • D)) n

@[simp]
theorem coe_sectionRingGradeEquiv_apply (D : Divisor k F) (n : ℕ)
    (s : riemannRochSpace (n • D)) :
    ((sectionRingGradeEquiv D n s : Divisor.sectionRing D) : F[X]) =
      Polynomial.monomial n (s : F) := by
  simp [sectionRingGradeEquiv]

@[simp]
theorem coe_sectionRingGradeEquiv_symm_apply (D : Divisor k F) (n : ℕ)
    (f : Divisor.sectionRingGrade D n) :
    ((sectionRingGradeEquiv D n).symm f : F) =
      ((f : Divisor.sectionRing D) : F[X]).coeff n := by
  simp [sectionRingGradeEquiv]

/-- Every graded piece of the section ring of a divisor on a function field is
finite-dimensional over the constant field. -/
theorem finiteDimensional_sectionRingGrade (hF : IsFunctionField k F) (D : Divisor k F)
    (n : ℕ) : FiniteDimensional k (Divisor.sectionRingGrade D n) := by
  have := finiteDimensional_riemannRochSpace hF (n • D)
  exact (sectionRingGradeEquiv D n).finiteDimensional

/-! ### 2. Dimension identities and basic bounds for graded pieces -/

/-- The `k`-vector space dimension of the degree-`n` graded piece of the section ring of `D`
equals the Riemann--Roch dimension `ℓ(nD)`. -/
theorem sectionRingGrade_dim_eq_divisorDim (D : Divisor k F) (n : ℕ) :
    Module.finrank k (Divisor.sectionRingGrade D n) = Divisor.dim (n • D) := by
  rw [Divisor.dim_def, (sectionRingGradeEquiv D n).finrank_eq]

/-- The degree-zero piece of the section ring has dimension equal to the degree of the full
constant field over `k`. -/
theorem sectionRingGrade_zero_dim_eq_finrank_algebraicClosure (hF : IsFunctionField k F)
    (D : Divisor k F) :
    Module.finrank k (Divisor.sectionRingGrade D 0) = Module.finrank k (algebraicClosure k F) := by
  rw [sectionRingGrade_dim_eq_divisorDim, zero_nsmul, Divisor.dim_zero hF]

/-- Over an exact constant field, the degree-zero piece of the section ring is one-dimensional. -/
theorem sectionRingGrade_zero_dim_of_isIntegrallyClosedIn (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    Module.finrank k (Divisor.sectionRingGrade D 0) = 1 := by
  rw [sectionRingGrade_dim_eq_divisorDim, zero_nsmul,
    Divisor.dim_zero_of_isIntegrallyClosedIn hF hex]

/-- The degree-one piece of the section ring has dimension `ℓ(D)`. -/
theorem sectionRingGrade_one_dim_eq_divisorDim (D : Divisor k F) :
    Module.finrank k (Divisor.sectionRingGrade D 1) = Divisor.dim D := by
  rw [sectionRingGrade_dim_eq_divisorDim, one_nsmul]

/-- Scalar multiplication by a natural number preserves the order on divisors. -/
theorem nsmul_divisor_le {D E : Divisor k F} (h : D ≤ E) (n : ℕ) :
    n • D ≤ n • E := by
  refine WeilDivisor.le_iff.mpr fun P ↦ ?_
  rw [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_nsmul]
  exact mul_le_mul_of_nonneg_left (WeilDivisor.le_iff.mp h P) (Nat.cast_nonneg n)

/-- Graded section-ring dimensions are monotone in the divisor. -/
theorem sectionRingGrade_dim_mono (hF : IsFunctionField k F) {D E : Divisor k F} (h : D ≤ E)
    (n : ℕ) :
    Module.finrank k (Divisor.sectionRingGrade D n) ≤
      Module.finrank k (Divisor.sectionRingGrade E n) := by
  rw [sectionRingGrade_dim_eq_divisorDim, sectionRingGrade_dim_eq_divisorDim]
  exact Divisor.dim_mono hF (nsmul_divisor_le h n)

private theorem principal_pow (hF : IsFunctionField k F) (z : Fˣ) (n : ℕ) :
    Divisor.principal hF (z ^ n) = n • Divisor.principal hF z := by
  induction n with
  | zero => simp [Divisor.principal_one]
  | succ n ih => rw [pow_succ, Divisor.principal_mul, ih, succ_nsmul]

/-- Linear equivalence of divisors is preserved under natural-number scalar multiplication. -/
theorem linearlyEquivalent_nsmul (hF : IsFunctionField k F) {D E : Divisor k F}
    (h : (Place.orderSystem hF).LinearlyEquivalent D E) (n : ℕ) :
    (Place.orderSystem hF).LinearlyEquivalent (n • D) (n • E) := by
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp h
  refine (Divisor.linearlyEquivalent_iff hF).mpr ⟨z ^ n, ?_⟩
  rw [principal_pow, hz]
  simp only [nsmul_sub]

/-- Linearly equivalent divisors have the same graded section-ring dimensions in every degree. -/
theorem sectionRingGrade_dim_eq_of_linearlyEquivalent (hF : IsFunctionField k F)
    {D E : Divisor k F} (h : (Place.orderSystem hF).LinearlyEquivalent D E) (n : ℕ) :
    Module.finrank k (Divisor.sectionRingGrade D n) =
      Module.finrank k (Divisor.sectionRingGrade E n) := by
  rw [sectionRingGrade_dim_eq_divisorDim, sectionRingGrade_dim_eq_divisorDim]
  exact Divisor.dim_eq_of_linearlyEquivalent hF (linearlyEquivalent_nsmul hF h n)

/-- The positive part of a divisor commutes with natural-number scalar multiplication. -/
theorem posPart_nsmul_divisor (D : Divisor k F) (n : ℕ) :
    (n • D)⁺ = n • D⁺ := by
  refine WeilDivisor.ext fun P ↦ ?_
  change ((n • D).coeff P) ⊔ 0 = (n • D⁺).coeff P
  rw [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_nsmul]
  change ((n : ℤ) * D.coeff P) ⊔ 0 = (n : ℤ) * (D.coeff P ⊔ 0)
  by_cases hP : 0 ≤ D.coeff P
  · rw [sup_eq_left.mpr (mul_nonneg (Nat.cast_nonneg n) hP), sup_eq_left.mpr hP]
  · have hP' : D.coeff P ≤ 0 := le_of_not_ge hP
    rw [sup_eq_right.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hP'),
      sup_eq_right.mpr hP', mul_zero]

/-- Over an exact constant field, the degree-`n` piece of the section ring of `D` has dimension
at most `n · deg(D⁺) + 1`. -/
theorem sectionRingGrade_dim_le_nsmul_degree_posPart_add_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) (n : ℕ) :
    (Module.finrank k (Divisor.sectionRingGrade D n) : ℤ) ≤
      (n : ℤ) * Divisor.degree D⁺ + 1 := by
  rw [sectionRingGrade_dim_eq_divisorDim]
  have h := Divisor.dim_le_degree_posPart_add_one hF hex (n • D)
  rwa [posPart_nsmul_divisor, map_nsmul, nsmul_eq_mul] at h

/-- **Riemann's inequality for graded pieces of the section ring**:
`n · deg D + 1 - g ≤ dim_k (sectionRingGrade D n)` for every `n : ℕ`. -/
theorem sectionRingGrade_dim_ge_riemann (hF : IsFunctionField k F) (D : Divisor k F) (n : ℕ) :
    (n : ℤ) * Divisor.degree D + 1 - (genus k F : ℤ) ≤
      Module.finrank k (Divisor.sectionRingGrade D n) := by
  rw [sectionRingGrade_dim_eq_divisorDim]
  have h := Divisor.degree_add_one_sub_genus_le_dim hF (n • D)
  rwa [map_nsmul, nsmul_eq_mul] at h

/-! ### 3. Degree-one multiplication, monotonicity in degree, and superadditivity -/

/-- Multiplication in the section ring by a nonzero degree-one monomial `s X` is injective. -/
theorem monomialDegreeOne_gradedMul_injective {D : Divisor k F} {s : F}
    (hs : s ∈ riemannRochSpace D) (hs0 : s ≠ 0) :
    Function.Injective (fun f : Divisor.sectionRing D ↦ Divisor.monomialDegreeOne hs * f) := by
  intro f g hfg
  apply Subtype.ext
  have hpoly : (Divisor.monomialDegreeOne hs : F[X]) * (f : F[X]) =
      (Divisor.monomialDegreeOne hs : F[X]) * (g : F[X]) := by
    simpa only [Subalgebra.coe_mul] using congrArg Subtype.val hfg
  have hmon : (Divisor.monomialDegreeOne hs : F[X]) ≠ 0 := by
    rw [Divisor.coe_monomialDegreeOne]
    intro h0
    exact hs0 (by simpa using congrArg (fun p : F[X] ↦ p.coeff 1) h0)
  exact mul_left_cancel₀ hmon hpoly

/-- The `k`-linear map shifting degree `n` to degree `n + 1` in the section ring via
multiplication by `s X` for `s ∈ L(D)`. -/
noncomputable def monomialDegreeOneMulGradeMap {D : Divisor k F} {s : F}
    (hs : s ∈ riemannRochSpace D) (n : ℕ) :
    Divisor.sectionRingGrade D n →ₗ[k] Divisor.sectionRingGrade D (n + 1) where
  toFun f :=
    ⟨Divisor.monomialDegreeOne hs * (f : Divisor.sectionRing D), by
      have hmem := SetLike.mul_mem_graded (Divisor.monomialDegreeOne_mem_sectionRingGrade hs) f.2
      rwa [Nat.add_comm] at hmem⟩
  map_add' f g := by ext1; simp [mul_add]
  map_smul' c f := by ext1; simp

@[simp]
theorem coe_monomialDegreeOneMulGradeMap_apply {D : Divisor k F} {s : F}
    (hs : s ∈ riemannRochSpace D) (n : ℕ) (f : Divisor.sectionRingGrade D n) :
    (monomialDegreeOneMulGradeMap hs n f : Divisor.sectionRing D) =
      Divisor.monomialDegreeOne hs * (f : Divisor.sectionRing D) := by
  simp [monomialDegreeOneMulGradeMap]

/-- Multiplication by a nonzero degree-one section induces an injective linear map from grade `n`
to grade `n + 1`. -/
theorem monomialDegreeOneMulGradeMap_injective {D : Divisor k F} {s : F}
    (hs : s ∈ riemannRochSpace D) (hs0 : s ≠ 0) (n : ℕ) :
    Function.Injective (monomialDegreeOneMulGradeMap hs n) := by
  intro f g hfg
  apply Subtype.ext
  exact monomialDegreeOne_gradedMul_injective hs hs0 (congrArg Subtype.val hfg)

/-- Whenever `L(D) ≠ ⊥`, the graded section-ring dimensions are monotone nondecreasing in the
degree: `dim_k (sectionRingGrade D m) ≤ dim_k (sectionRingGrade D (m + n))`. -/
theorem sectionRingGrade_dim_mono_degree (hF : IsFunctionField k F) {D : Divisor k F}
    (hD : riemannRochSpace D ≠ ⊥) (m n : ℕ) :
    Module.finrank k (Divisor.sectionRingGrade D m) ≤
      Module.finrank k (Divisor.sectionRingGrade D (m + n)) := by
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := finiteDimensional_sectionRingGrade hF D (m + n)
    have := finiteDimensional_sectionRingGrade hF D (m + n + 1)
    have hstep :=
      LinearMap.finrank_le_finrank_of_injective
        (monomialDegreeOneMulGradeMap_injective hs hs0 (m + n))
    exact ih.trans (by rw [← Nat.add_assoc]; exact hstep)

private noncomputable def mulQuotMap {A B : Divisor k F} {W : Submodule k F}
    {s : F} (hmul : ∀ x ∈ riemannRochSpace B, s * x ∈ W) :
    riemannRochSpace B →ₗ[k] W ⧸ (riemannRochSpace A).submoduleOf W where
  toFun x := Submodule.Quotient.mk ⟨s * x, hmul x x.2⟩
  map_add' x y := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]
    congr 1; ext; simp [mul_add]
  map_smul' c x := by
    change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul]
    congr 1; ext; simp

private theorem finrank_ker_mulQuotMap_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {A B : Divisor k F} (hB : 0 ≤ B) {W : Submodule k F}
    {s : F} (hs : s ∈ riemannRochSpace A) (hs0 : s ≠ 0)
    (hsord : ∀ P ∈ B.support, P.ord s = -A.coeff P)
    (hmul : ∀ x ∈ riemannRochSpace B, s * x ∈ W) :
    Module.finrank k (mulQuotMap (A := A) (B := B) hmul).ker = 1 := by
  have h1B : (1 : F) ∈ riemannRochSpace B := one_mem_riemannRochSpace_iff.mpr hB
  let u : riemannRochSpace B := ⟨1, h1B⟩
  have hu0 : u ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
  have hker : (mulQuotMap (A := A) (B := B) hmul).ker = Submodule.span k {u} := by
    ext x
    rw [LinearMap.mem_ker, mulQuotMap, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.mem_span_singleton]
    constructor
    · intro hsx
      have hxalg : (x : F) ∈ algebraicClosure k F :=
        mem_algebraicClosure_of_mul_mem_riemannRochSpace hF hs0 hsord x.2 hsx
      have hx0 : (x : F) ∈ riemannRochSpace (0 : Divisor k F) :=
        (mem_riemannRochSpace_zero_iff hF).mpr hxalg
      rw [riemannRochSpace_zero_of_isIntegrallyClosedIn hF hex] at hx0
      obtain ⟨c, hc⟩ := hx0
      refine ⟨c, Subtype.ext ?_⟩
      change c • (1 : F) = (x : F)
      rw [Algebra.smul_def, mul_one]; exact hc
    · rintro ⟨c, rfl⟩
      change s * (c • (1 : F)) ∈ riemannRochSpace A
      rw [mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ c hs
  rw [hker, finrank_span_singleton hu0]

/-- **Product-space superadditivity under a boundary-attaining section**: if `B ≥ 0` and
`s ∈ L(A)` is nonzero with `ord_P s = -A(P)` at every place `P ∈ supp(B)`, then over an exact
constant field `ℓ(A) + ℓ(B) ≤ 1 + dim_k (L(A) · L(B))`. -/
theorem dim_add_le_one_add_finrank_mul_riemannRochSpace (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {A B : Divisor k F} (hB : 0 ≤ B)
    {s : F} (hs : s ∈ riemannRochSpace A) (hs0 : s ≠ 0)
    (hsord : ∀ P ∈ B.support, P.ord s = -A.coeff P) :
    Divisor.dim A + Divisor.dim B ≤
      1 + Module.finrank k (riemannRochSpace A * riemannRochSpace B) := by
  set W : Submodule k F := riemannRochSpace A * riemannRochSpace B
  have h1B : (1 : F) ∈ riemannRochSpace B := one_mem_riemannRochSpace_iff.mpr hB
  have hAW : riemannRochSpace A ≤ W := fun a ha ↦ by
    simpa only [mul_one] using Submodule.mul_mem_mul ha h1B
  have hWle : W ≤ riemannRochSpace (A + B) := riemannRochSpace_mul_le_riemannRochSpace_add A B
  have hfdAB : FiniteDimensional k (riemannRochSpace (A + B)) :=
    finiteDimensional_riemannRochSpace hF (A + B)
  have hfdW : FiniteDimensional k W :=
    Module.Finite.of_injective (Submodule.inclusion hWle) (Submodule.inclusion_injective hWle)
  have hfdB : FiniteDimensional k (riemannRochSpace B) :=
    finiteDimensional_riemannRochSpace hF B
  let T := mulQuotMap (A := A) (B := B) (W := W) (s := s) fun x hx ↦
    Submodule.mul_mem_mul hs hx
  have hker : Module.finrank k T.ker = 1 :=
    finrank_ker_mulQuotMap_eq_one hF hex hB hs hs0 hsord fun x hx ↦
      Submodule.mul_mem_mul hs hx
  have hrank := LinearMap.finrank_range_add_finrank_ker T
  have hrange := Submodule.finrank_le T.range
  have hquot := Submodule.finrank_quotient_add_finrank ((riemannRochSpace A).submoduleOf W)
  have hsubEq : Module.finrank k ((riemannRochSpace A).submoduleOf W) = Divisor.dim A := by
    rw [Divisor.dim_def]
    exact (Submodule.comapSubtypeEquivOfLe hAW).finrank_eq
  rw [hsubEq] at hquot
  rw [hker, ← Divisor.dim_def B] at hrank
  omega

/-- **Divisor-sum superadditivity under a boundary-attaining section**: if `B ≥ 0` and
`s ∈ L(A)` is nonzero with `ord_P s = -A(P)` at every place `P ∈ supp(B)`, then over an exact
constant field `ℓ(A) + ℓ(B) ≤ 1 + ℓ(A + B)`. -/
theorem dim_add_le_one_add_dim_add_of_ord_eq_neg_coeff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {A B : Divisor k F} (hB : 0 ≤ B)
    {s : F} (hs : s ∈ riemannRochSpace A) (hs0 : s ≠ 0)
    (hsord : ∀ P ∈ B.support, P.ord s = -A.coeff P) :
    Divisor.dim A + Divisor.dim B ≤ 1 + Divisor.dim (A + B) := by
  let T := mulQuotMap (A := A) (B := B) (W := riemannRochSpace (A + B)) (s := s) fun x hx ↦
    mul_mem_riemannRochSpace_add hs hx
  have hker : Module.finrank k T.ker = 1 :=
    finrank_ker_mulQuotMap_eq_one hF hex hB hs hs0 hsord fun x hx ↦
      mul_mem_riemannRochSpace_add hs hx
  exact dim_add_le_one_add_dim_add_of_finrank_ker_eq_one hF hB T hker

/-- **Graded superadditivity in the section ring**: if `D ≥ 0` admits a nonzero section
`s ∈ L(D)` attaining `ord_P s = -D(P)` at every place `P ∈ supp(D)`, then over an exact constant
field `dim_k (sectionRingGrade D m) + dim_k (sectionRingGrade D n) ≤
1 + dim_k (sectionRingGrade D (m + n))` for all `m, n : ℕ`. -/
theorem sectionRingGrade_mul_superadditive (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} (hD : 0 ≤ D)
    {s : F} (hs : s ∈ riemannRochSpace D) (hs0 : s ≠ 0)
    (hsord : ∀ P ∈ D.support, P.ord s = -D.coeff P) (m n : ℕ) :
    Module.finrank k (Divisor.sectionRingGrade D m) +
      Module.finrank k (Divisor.sectionRingGrade D n) ≤
      1 + Module.finrank k (Divisor.sectionRingGrade D (m + n)) := by
  rw [sectionRingGrade_dim_eq_divisorDim, sectionRingGrade_dim_eq_divisorDim,
    sectionRingGrade_dim_eq_divisorDim, add_nsmul]
  have hnD : 0 ≤ n • D := nsmul_nonneg hD n
  have hsm : s ^ m ∈ riemannRochSpace (m • D) := by
    simpa only [natCast_zsmul] using pow_mem_riemannRochSpace_zsmul hs m
  have hsm0 : s ^ m ≠ 0 := pow_ne_zero m hs0
  have hsmord : ∀ P ∈ (n • D).support, P.ord (s ^ m) = -(m • D).coeff P := by
    intro P hP
    have hPD : P ∈ D.support := by
      rw [WeilDivisor.mem_support_iff] at hP ⊢
      rw [WeilDivisor.coeff_nsmul] at hP
      exact fun h0 ↦ hP (by simp [h0])
    rw [P.ord_pow s m, hsord P hPD, WeilDivisor.coeff_nsmul]
    ring
  exact dim_add_le_one_add_dim_add_of_ord_eq_neg_coeff hF hex hnD hsm hsm0 hsmord

/-- **Unconditional graded superadditivity for pole-divisor section rings**: for any nonzero
function `z : Fˣ` over an exact constant field, `z` automatically attains its pole bound at every
place in the support of `(z)_∞`, so `dim_k (sectionRingGrade (z)_∞ m) +
dim_k (sectionRingGrade (z)_∞ n) ≤ 1 + dim_k (sectionRingGrade (z)_∞ (m + n))`. -/
theorem sectionRingGrade_poles_superadditive (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (z : Fˣ) (m n : ℕ) :
    Module.finrank k (Divisor.sectionRingGrade (Divisor.poles hF z) m) +
      Module.finrank k (Divisor.sectionRingGrade (Divisor.poles hF z) n) ≤
      1 + Module.finrank k (Divisor.sectionRingGrade (Divisor.poles hF z) (m + n)) := by
  refine sectionRingGrade_mul_superadditive hF hex (Divisor.poles_nonneg hF z)
    (mem_riemannRochSpace_poles hF z) (Units.ne_zero z) ?_ m n
  intro P hP
  rw [WeilDivisor.mem_support_iff, Divisor.coeff_poles] at hP
  rw [Divisor.coeff_poles]
  have hpos : 0 < -P.ord (z : F) := by
    by_contra hle
    exact hP (sup_eq_right.mpr (le_of_not_gt hle))
  rw [sup_eq_left.mpr (le_of_lt hpos), neg_neg]

/-! ### 4. Asymptotic Riemann--Roch Hilbert growth for section rings -/

/-- **Sharp high-degree Riemann--Roch formula for graded pieces of the section ring**:
whenever `2g - 1 ≤ n · deg D` over an exact constant field,
`dim_k (sectionRingGrade D n) = n · deg D + 1 - g`. -/
theorem sectionRingGrade_dim_eq_of_two_mul_genus_sub_one_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} {n : ℕ}
    (hn : 2 * (genus k F : ℤ) - 1 ≤ (n : ℤ) * Divisor.degree D) :
    (Module.finrank k (Divisor.sectionRingGrade D n) : ℤ) =
      (n : ℤ) * Divisor.degree D + 1 - (genus k F : ℤ) := by
  rw [sectionRingGrade_dim_eq_divisorDim]
  have hdeg : Divisor.degree (n • D) = (n : ℤ) * Divisor.degree D := by
    rw [map_nsmul, nsmul_eq_mul]
  have h := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := n • D) (by rwa [hdeg])
  rwa [hdeg] at h

/-- **Asymptotic Riemann--Roch Hilbert growth for section rings**: for any positive-degree
divisor `D` over an exact constant field, the graded dimension function `n ↦ dim_k L(nD)` is
eventually linear of slope `deg D` and intercept `1 - g`. This existential asymptotic form is
derived from `sectionRingGrade_dim_eq_of_two_mul_genus_sub_one_le` using `N = 2g`. -/
theorem sectionRing_hilbertGrowth_riemannRoch (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} (hD : 0 < Divisor.degree D) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank k (Divisor.sectionRingGrade D n) : ℤ) =
        (n : ℤ) * Divisor.degree D + 1 - (genus k F : ℤ) := by
  refine ⟨2 * genus k F, fun n hn ↦ ?_⟩
  apply sectionRingGrade_dim_eq_of_two_mul_genus_sub_one_le hF hex
  have hmul : (n : ℤ) ≤ (n : ℤ) * Divisor.degree D :=
    le_mul_of_one_le_right (Nat.cast_nonneg n) hD
  have : 2 * (genus k F : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  linarith

/-- **Hilbert slope in the high-degree range**: once `2g - 1 ≤ n · deg D` (with `0 ≤ deg D`),
passing from grade `n` to grade `n + 1` increases the section-ring dimension by `deg D`. -/
theorem sectionRingGrade_dim_succ_sub_eq_degree (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} {n : ℕ}
    (hD : 0 ≤ Divisor.degree D)
    (hn : 2 * (genus k F : ℤ) - 1 ≤ (n : ℤ) * Divisor.degree D) :
    (Module.finrank k (Divisor.sectionRingGrade D (n + 1)) : ℤ) -
      (Module.finrank k (Divisor.sectionRingGrade D n) : ℤ) = Divisor.degree D := by
  have hn1 : 2 * (genus k F : ℤ) - 1 ≤ ((n + 1 : ℕ) : ℤ) * Divisor.degree D := by
    push_cast; nlinarith
  rw [sectionRingGrade_dim_eq_of_two_mul_genus_sub_one_le hF hex hn1,
    sectionRingGrade_dim_eq_of_two_mul_genus_sub_one_le hF hex hn]
  push_cast; ring

/-- In the high-degree range `2g - 1 ≤ n · deg D`, the multiple `n • D` is nonspecial. -/
theorem sectionRingGrade_indexOfSpecialty_eq_zero_of_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} {n : ℕ}
    (hn : 2 * (genus k F : ℤ) - 1 ≤ (n : ℤ) * Divisor.degree D) :
    Divisor.indexOfSpecialty (n • D) = 0 := by
  refine Divisor.indexOfSpecialty_eq_zero_of_two_mul_genus_sub_one_le_degree hF hex ?_
  rwa [map_nsmul, nsmul_eq_mul]

/-! ### 5. Genus-zero index-of-specialty vanishing and exact linear growth -/

/-- **Genus-zero index-of-specialty vanishing**: on a genus-zero function field with exact
constant field, every divisor of degree at least `-1` is nonspecial (`i(D) = 0`). -/
theorem genusZero_indexOfSpecialty_vanishing (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0)
    {D : Divisor k F} (hD : -1 ≤ Divisor.degree D) :
    Divisor.indexOfSpecialty D = 0 := by
  refine Divisor.indexOfSpecialty_eq_zero_of_two_mul_genus_sub_one_le_degree hF hex ?_
  rw [hg]; simpa using hD

/-- **Exact characterization of nonspecial divisors in genus zero**: on a genus-zero function
field with exact constant field, `i(D) = 0` if and only if `-1 ≤ deg D`. -/
theorem genusZero_indexOfSpecialty_eq_zero_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0) (D : Divisor k F) :
    Divisor.indexOfSpecialty D = 0 ↔ -1 ≤ Divisor.degree D := by
  refine ⟨fun hi ↦ ?_, genusZero_indexOfSpecialty_vanishing hF hex hg⟩
  rw [Divisor.indexOfSpecialty_def, hg] at hi
  have : (0 : ℤ) ≤ Divisor.dim D := Nat.cast_nonneg _
  omega

/-- On a genus-zero function field with exact constant field, every divisor with `-1 ≤ deg D`
satisfies `ℓ(D) = deg D + 1`. -/
theorem genusZero_dim_eq_degree_add_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0)
    {D : Divisor k F} (hD : -1 ≤ Divisor.degree D) :
    (Divisor.dim D : ℤ) = Divisor.degree D + 1 := by
  have hi := genusZero_indexOfSpecialty_vanishing hF hex hg hD
  rw [Divisor.indexOfSpecialty_def, hg] at hi
  omega

/-- On a genus-zero function field with exact constant field, the section ring of any divisor
with `0 ≤ deg D` has exact linear graded dimensions `dim_k (sectionRingGrade D n) = n · deg D + 1`
in every degree `n : ℕ`. -/
theorem genusZero_sectionRingGrade_dim_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0)
    {D : Divisor k F} (hD : 0 ≤ Divisor.degree D) (n : ℕ) :
    (Module.finrank k (Divisor.sectionRingGrade D n) : ℤ) =
      (n : ℤ) * Divisor.degree D + 1 := by
  rw [sectionRingGrade_dim_eq_divisorDim]
  have hnD : -1 ≤ Divisor.degree (n • D) := by
    rw [map_nsmul, nsmul_eq_mul]
    have hmul : (0 : ℤ) ≤ (n : ℤ) * Divisor.degree D := mul_nonneg (Nat.cast_nonneg n) hD
    linarith
  have h := genusZero_dim_eq_degree_add_one hF hex hg hnD
  rwa [map_nsmul, nsmul_eq_mul] at h

end GradedEquivAndDim

/-! ### 6. Section-ring descent maps and Chevalley genus-zero descent polynomial bound -/

section SectionRingDescent

section PolesMap

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
  [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
  [IsScalarTower k k' F'] [IsScalarTower k F F']

private theorem mem_riemannRochSpace_nsmul_poles_map
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (n : ℕ) (z : Fˣ) {f : F}
    (hf : f ∈ riemannRochSpace (n • Divisor.poles hF z)) :
    algebraMap F F' f ∈
      riemannRochSpace (n • Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z)) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have hf' : algebraMap F F' f ≠ 0 := by simpa using (algebraMap F F').injective.ne hf0
  rw [mem_riemannRochSpace_iff_neg_le_ord hf0] at hf
  rw [mem_riemannRochSpace_iff_neg_le_ord hf']
  intro P'
  let v₀ : Valuation F ℤᵐ⁰ := P'.valuation.comap (algebraMap F F')
  have hv₀_triv : v₀.IsTrivialOn k :=
    { eq_one := fun c hc ↦ by
        simp only [v₀, Valuation.comap_apply, ← IsScalarTower.algebraMap_apply k F F',
          IsScalarTower.algebraMap_apply k k' F']
        exact P'.isTrivialOn.eq_one (algebraMap k k' c) ((map_ne_zero (algebraMap k k')).mpr hc) }
  rcases eq_or_ne v₀.ordIndex 0 with hind0 | hind_ne
  · have hord_zero : ∀ x : F, P'.ord (algebraMap F F' x) = 0 := fun x ↦ by
      have h1 : Valuation.ord v₀ x = 0 := by
        obtain ⟨m, hm⟩ := v₀.ordIndex_dvd_ord x
        rw [hind0, Nat.cast_zero, zero_mul] at hm; exact hm
      rwa [Valuation.ord_def, Valuation.comap_apply, ← Place.ord_def] at h1
    rw [WeilDivisor.coeff_nsmul, Divisor.coeff_poles]
    change -(n • (-P'.ord (algebraMap F F' (z : F)) ⊔ 0)) ≤ P'.ord (algebraMap F F' f)
    simp [hord_zero]
  · let P : Place k F :=
      { valuation := v₀.normalization
        valuation_surjective := v₀.normalization_surjective hind_ne
        isTrivialOn := hv₀_triv.normalization }
    have hscale : ∀ x : F, P'.ord (algebraMap F F' x) = (v₀.ordIndex : ℤ) * P.ord x := fun x ↦ by
      have h1 := v₀.ord_normalization_mul_ordIndex x
      have h2 : Valuation.ord v₀ x = P'.ord (algebraMap F F' x) := by
        rw [Valuation.ord_def, Valuation.comap_apply, ← Place.ord_def]
      have h3 : Valuation.ord v₀.normalization x = P.ord x := by
        rw [Valuation.ord_def, ← P.ord_def]
      rw [← h2, ← h1, h3, mul_comm]
    have hP := hf P
    rw [WeilDivisor.coeff_nsmul, Divisor.coeff_poles] at hP
    rw [WeilDivisor.coeff_nsmul, Divisor.coeff_poles]
    change -((n : ℤ) * (-P'.ord (algebraMap F F' (z : F)) ⊔ 0)) ≤ P'.ord (algebraMap F F' f)
    rw [hscale (z : F), hscale f]
    have he : (0 : ℤ) ≤ v₀.ordIndex := Nat.cast_nonneg _
    by_cases hz : P.ord (z : F) < 0
    · rw [sup_eq_left.mpr (by omega : 0 ≤ -P.ord (z : F))] at hP
      rw [sup_eq_left.mpr (by nlinarith : 0 ≤ -((v₀.ordIndex : ℤ) * P.ord (z : F)))]
      nlinarith
    · rw [sup_eq_right.mpr (by omega : -P.ord (z : F) ≤ 0)] at hP
      rw [sup_eq_right.mpr (by nlinarith : -((v₀.ordIndex : ℤ) * P.ord (z : F)) ≤ 0)]
      nlinarith

private theorem dim_nsmul_poles_le_of_linearDisjoint
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F) (n : ℕ) (z : Fˣ) :
    (n • Divisor.poles hF z).dim ≤
      (n • Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z)).dim := by
  set D := n • Divisor.poles hF z
  set D' := n • Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z)
  have := finiteDimensional_riemannRochSpace hF D
  have := finiteDimensional_riemannRochSpace hF' D'
  let b := Module.finBasis k (riemannRochSpace D)
  have hli : LinearIndependent k' (algebraMap F F' ∘ (Subtype.val ∘ b)) :=
    H.linearIndependent_algebraMap_comp
      (b.linearIndependent.map' (riemannRochSpace D).subtype (Submodule.ker_subtype _))
  let v : Fin (Module.finrank k (riemannRochSpace D)) → riemannRochSpace D' :=
    fun i ↦ ⟨algebraMap F F' (b i), mem_riemannRochSpace_nsmul_poles_map hF hF' n z (b i).2⟩
  have hv : LinearIndependent k' v := .of_comp (riemannRochSpace D').subtype hli
  simpa [Divisor.dim_def] using hv.fintype_card_le_finrank

/-- The `k`-algebra homomorphism `sectionRing (z)_∞ →ₐ[k] sectionRing (z)_∞'` induced on
pole-divisor section rings by a function-field extension `F' / k'` over `F / k`, acting
coefficientwise via `algebraMap F F'`. -/
noncomputable def sectionRingPolesMap
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (z : Fˣ) :
    Divisor.sectionRing (Divisor.poles hF z) →ₐ[k]
      Divisor.sectionRing (Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z)) where
  toFun f :=
    ⟨(f : F[X]).map (algebraMap F F'), mem_coeffSubalgebra_iff.mpr fun n ↦ by
      rw [Polynomial.coeff_map]
      exact mem_riemannRochSpace_nsmul_poles_map hF hF' n z (mem_coeffSubalgebra_iff.mp f.2 n)⟩
  map_one' := by ext1; simp
  map_mul' f g := by ext1; simp [Polynomial.map_mul]
  map_zero' := by ext1; simp
  map_add' f g := by ext1; simp [Polynomial.map_add]
  commutes' c := by
    ext1
    change (algebraMap k (Divisor.sectionRing (Divisor.poles hF z)) c : F[X]).map
        (algebraMap F F') =
      (algebraMap k
        (Divisor.sectionRing
          (Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z))) c : F'[X])
    rw [IsScalarTower.algebraMap_apply k k'
      (Divisor.sectionRing (Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z)))]
    simp only [Subalgebra.coe_algebraMap, Polynomial.algebraMap_apply, Polynomial.map_C,
      ← IsScalarTower.algebraMap_apply k F F', ← IsScalarTower.algebraMap_apply k k' F']

@[simp]
theorem coe_sectionRingPolesMap_apply
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (z : Fˣ)
    (f : Divisor.sectionRing (Divisor.poles hF z)) :
    (sectionRingPolesMap hF hF' z f : F'[X]) = (f : F[X]).map (algebraMap F F') := by
  simp [sectionRingPolesMap]

/-- The pole-divisor section-ring extension map is injective. -/
theorem sectionRingPolesMap_injective
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (z : Fˣ) :
    Function.Injective (sectionRingPolesMap hF hF' z) := by
  intro f g hfg
  apply Subtype.ext
  exact Polynomial.map_injective (algebraMap F F') (algebraMap F F').injective
    (congrArg Subtype.val hfg)

/-- The pole-divisor section-ring extension map preserves homogeneous grades. -/
theorem sectionRingPolesMap_mem_grade
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (z : Fˣ)
    {n : ℕ} {f : Divisor.sectionRing (Divisor.poles hF z)}
    (hf : f ∈ Divisor.sectionRingGrade (Divisor.poles hF z) n) :
    sectionRingPolesMap hF hF' z f ∈
      Divisor.sectionRingGrade
        (Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z)) n := by
  obtain ⟨b, hb, hfb⟩ := coeffSubalgebra.mem_grade_iff.mp hf
  refine coeffSubalgebra.mem_grade_iff.mpr ⟨algebraMap F F' b,
    mem_riemannRochSpace_nsmul_poles_map hF hF' n z hb, ?_⟩
  rw [coe_sectionRingPolesMap_apply, ← hfb, Polynomial.map_monomial]

@[simp]
theorem sectionRingPolesMap_monomialDegreeOne
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (z : Fˣ)
    {s : F} (hs : s ∈ riemannRochSpace (Divisor.poles hF z)) :
    sectionRingPolesMap hF hF' z (Divisor.monomialDegreeOne hs) =
      Divisor.monomialDegreeOne
        (show algebraMap F F' s ∈
            riemannRochSpace (Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z)) by
          simpa only [one_nsmul] using
            mem_riemannRochSpace_nsmul_poles_map hF hF' 1 z (by rwa [one_nsmul])) := by
  ext1
  simp [Polynomial.map_monomial]

/-- Under linear disjointness of `k'` and `F` over `k`, the graded section-ring dimensions of a
pole divisor do not drop under base change to `F' / k'`. -/
theorem sectionRingGrade_poles_finrank_le_of_linearDisjoint
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F) (n : ℕ) (z : Fˣ) :
    Module.finrank k (Divisor.sectionRingGrade (Divisor.poles hF z) n) ≤
      Module.finrank k'
        (Divisor.sectionRingGrade
          (Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z)) n) := by
  rw [sectionRingGrade_dim_eq_divisorDim, sectionRingGrade_dim_eq_divisorDim]
  exact dim_nsmul_poles_le_of_linearDisjoint hF hF' H n z

end PolesMap

section ChevalleyDescent

private lemma zariski_algHom_of_fg {K Ω : Type*} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω]
    (S : Finset Ω) : Nonempty (Algebra.adjoin K (S : Set Ω) →ₐ[K] K) := by
  classical
  let A := Algebra.adjoin K (S : Set Ω)
  let eqv : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let π : MvPolynomial (Fin S.card) K →ₐ[K] A :=
    MvPolynomial.aeval fun i ↦ (⟨(eqv i : Ω), Algebra.subset_adjoin (eqv i).2⟩ : A)
  have hπ_surj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact ⟨MvPolynomial.X (eqv.symm ⟨y, hy⟩), Subtype.ext (by simp [π])⟩
    | algebraMap r => exact ⟨MvPolynomial.C r, Subtype.ext (by simp [π])⟩
    | add y z _ _ ihy ihz =>
      obtain ⟨py, hpy⟩ := ihy; obtain ⟨pz, hpz⟩ := ihz
      exact ⟨py + pz, Subtype.ext (by
        simp [map_add, congrArg Subtype.val hpy, congrArg Subtype.val hpz])⟩
    | mul y z _ _ ihy ihz =>
      obtain ⟨py, hpy⟩ := ihy; obtain ⟨pz, hpz⟩ := ihz
      exact ⟨py * pz, Subtype.ext (by
        simp [map_mul, congrArg Subtype.val hpy, congrArg Subtype.val hpz])⟩
  have hker_ne_top : RingHom.ker π.toRingHom ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin S.card) K) ∈ RingHom.ker π.toRingHom :=
      htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1
  obtain ⟨𝔪, h𝔪_max, hker_le⟩ := Ideal.exists_le_maximal _ hker_ne_top
  obtain ⟨pt, h𝔪_eq⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K h𝔪_max
  have hker_eval : RingHom.ker π.toRingHom ≤ RingHom.ker (MvPolynomial.aeval pt).toRingHom := by
    intro p hp
    have hp𝔪 : p ∈ 𝔪 := hker_le hp
    rwa [h𝔪_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hp𝔪
  let liftRing : A →+* K := RingHom.liftOfSurjective π.toRingHom hπ_surj
    ⟨(MvPolynomial.aeval pt).toRingHom, hker_eval⟩
  exact ⟨{ liftRing with
    commutes' := fun r ↦ by
      have h : π (MvPolynomial.C r) = algebraMap K A r := by simp [π]
      rw [← h]; change liftRing (π.toRingHom (MvPolynomial.C r)) = r
      rw [RingHom.liftOfSurjective_comp_apply]; simp }⟩

private lemma exists_algHom_ratFunc_of_sub_ratFunc_isAlgClosed
    {K Ω_bar E : Type*} [Field K] [IsAlgClosed K] [Field Ω_bar]
    [Field E] [Algebra K Ω_bar] [Algebra K E]
    (ιE : E →ₐ[K] _root_.RatFunc Ω_bar) (T : Finset E) {zE : E} (hzE_T : zE ∈ T)
    (hzR_ne_C : ∀ c : Ω_bar, ιE zE ≠ _root_.RatFunc.C c) :
    ∃ f : Algebra.adjoin K (T : Set E) →ₐ[K] _root_.RatFunc K,
      Transcendental K (f ⟨zE, Algebra.subset_adjoin hzE_T⟩) := by
  classical
  let R_Ω := _root_.RatFunc Ω_bar; let zR : R_Ω := ιE zE
  let Pz : Ω_bar[X] := zR.num; let Qz : Ω_bar[X] := zR.denom
  have hQz_mon : Qz.Monic := _root_.RatFunc.monic_denom zR
  have hex_i₀ : ∃ i₀ : ℕ, Pz.coeff i₀ - Pz.coeff Qz.natDegree * Qz.coeff i₀ ≠ 0 := by
    by_contra! hall
    have hPz_eq : Pz = Polynomial.C (Pz.coeff Qz.natDegree) * Qz := by
      ext m; rw [Polynomial.coeff_C_mul]; exact sub_eq_zero.mp (hall m)
    apply hzR_ne_C (Pz.coeff Qz.natDegree)
    conv_lhs =>
      rw [← (ιE zE).num_div_denom]
      change algebraMap Ω_bar[X] R_Ω Pz / algebraMap Ω_bar[X] R_Ω Qz
      rw [hPz_eq, map_mul, _root_.RatFunc.algebraMap_C]
    exact mul_div_cancel_right₀ _ (_root_.RatFunc.algebraMap_ne_zero hQz_mon.ne_zero)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  let δ : Ω_bar := Pz.coeff i₀ - Pz.coeff Qz.natDegree * Qz.coeff i₀
  let S : Finset Ω_bar := {δ, δ⁻¹} ∪ T.biUnion fun g ↦
    let rg : R_Ω := ιE g
    (rg.num.support.image rg.num.coeff) ∪ (rg.denom.support.image rg.denom.coeff)
  obtain ⟨φ⟩ := zariski_algHom_of_fg (K := K) S
  let A := Algebra.adjoin K (S : Set Ω_bar)
  have hδ_mem : δ ∈ A := Algebra.subset_adjoin (by simp [S])
  have hδ_inv_mem : δ⁻¹ ∈ A := Algebra.subset_adjoin (by simp [S])
  have hφ_δ_ne : φ ⟨δ, hδ_mem⟩ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg φ (Subtype.ext (mul_inv_cancel₀ hi₀) :
      (⟨δ, hδ_mem⟩ : A) * ⟨δ⁻¹, hδ_inv_mem⟩ = 1)
    rw [map_mul, h0, zero_mul, map_one] at h1; exact zero_ne_one h1
  let ι_AX : A[X] →+* R_Ω :=
    (algebraMap Ω_bar[X] R_Ω).comp (Polynomial.mapRingHom A.val.toRingHom)
  have hι_AX_inj : Function.Injective ι_AX :=
    (_root_.RatFunc.algebraMap_injective Ω_bar).comp
      (Polynomial.map_injective _ Subtype.val_injective)
  have hι_monic_ne : ∀ {q : A[X]}, q.Monic → ι_AX q ≠ 0 := fun hq ↦
    _root_.RatFunc.algebraMap_ne_zero (hq.map A.val.toRingHom).ne_zero
  let Φ_AX : A[X] →+* _root_.RatFunc K :=
    (algebraMap K[X] (_root_.RatFunc K)).comp (Polynomial.mapRingHom φ.toRingHom)
  have hΦ_monic_ne : ∀ {q : A[X]}, q.Monic → Φ_AX q ≠ 0 := fun hq ↦
    _root_.RatFunc.algebraMap_ne_zero (hq.map φ.toRingHom).ne_zero
  let liftPoly (p : Ω_bar[X]) (hp : ∀ n, p.coeff n ∈ A) : A[X] :=
    ∑ n ∈ p.support, Polynomial.monomial n ⟨p.coeff n, hp n⟩
  have hliftPoly_map : ∀ (p : Ω_bar[X]) (hp : ∀ n, p.coeff n ∈ A),
      (liftPoly p hp).map A.val.toRingHom = p := fun p hp ↦ by
    simp only [liftPoly, Polynomial.map_sum, Polynomial.map_monomial]; exact p.as_sum_support.symm
  have hliftPoly_monic : ∀ (p : Ω_bar[X]) (hp : ∀ n, p.coeff n ∈ A),
      p.Monic → (liftPoly p hp).Monic := fun p hp hmon ↦ by
    have hmap := hliftPoly_map p hp
    have hdeg : (liftPoly p hp).natDegree = p.natDegree := by
      conv_rhs => rw [← hmap]
      exact (Polynomial.natDegree_map_eq_of_injective (f := A.val.toRingHom)
        Subtype.val_injective (liftPoly p hp)).symm
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]; apply Subtype.ext
    simpa [Polynomial.coeff_map] using
      (congrArg (fun q ↦ q.coeff p.natDegree) hmap).trans hmon.leadingCoeff
  have hT_num_mem : ∀ g ∈ T, ∀ n, ((ιE g).num).coeff n ∈ A := fun g hg n ↦ by
    by_cases hn : ((ιE g).num).coeff n = 0
    · simp [hn]
    · apply Algebra.subset_adjoin
      simp only [S, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
        Finset.mem_coe, Finset.mem_image, Polynomial.mem_support_iff]
      exact Or.inr ⟨g, hg, Or.inl ⟨n, hn, rfl⟩⟩
  have hT_den_mem : ∀ g ∈ T, ∀ n, ((ιE g).denom).coeff n ∈ A := fun g hg n ↦ by
    by_cases hn : ((ιE g).denom).coeff n = 0
    · simp [hn]
    · apply Algebra.subset_adjoin
      simp only [S, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
        Finset.mem_coe, Finset.mem_image, Polynomial.mem_support_iff]
      exact Or.inr ⟨g, hg, Or.inr ⟨n, hn, rfl⟩⟩
  let R₀ := Algebra.adjoin K (T : Set E)
  have hR₀_rep : ∀ r : R₀, ∃ (p q : A[X]), q.Monic ∧ ιE (r : E) = ι_AX p / ι_AX q := by
    rintro ⟨r, hr⟩
    induction hr using Algebra.adjoin_induction with
    | mem g hg =>
      let pg := liftPoly (ιE g).num (hT_num_mem g hg)
      let qg := liftPoly (ιE g).denom (hT_den_mem g hg)
      refine ⟨pg, qg, hliftPoly_monic _ _ (_root_.RatFunc.monic_denom (ιE g)), ?_⟩
      change ιE g = algebraMap Ω_bar[X] R_Ω (pg.map A.val.toRingHom) /
        algebraMap Ω_bar[X] R_Ω (qg.map A.val.toRingHom)
      rw [hliftPoly_map, hliftPoly_map, (ιE g).num_div_denom]
    | algebraMap c =>
      refine ⟨Polynomial.C ⟨algebraMap K Ω_bar c, A.algebraMap_mem c⟩, 1, Polynomial.monic_one, ?_⟩
      simp only [ι_AX, map_one, div_one, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_C]
      rw [_root_.RatFunc.algebraMap_C, ← _root_.RatFunc.algebraMap_eq_C]
      change ιE (algebraMap K E c) = algebraMap Ω_bar R_Ω (algebraMap K Ω_bar c)
      rw [← IsScalarTower.algebraMap_apply K Ω_bar R_Ω]; exact ιE.commutes c
    | add x y _ _ ihx ihy =>
      obtain ⟨p₁, q₁, hq₁, hx⟩ := ihx; obtain ⟨p₂, q₂, hq₂, hy⟩ := ihy
      refine ⟨p₁ * q₂ + q₁ * p₂, q₁ * q₂, hq₁.mul hq₂, ?_⟩
      rw [map_add, hx, hy, div_add_div _ _ (hι_monic_ne hq₁) (hι_monic_ne hq₂),
        map_add, map_mul, map_mul, map_mul]
    | mul x y _ _ ihx ihy =>
      obtain ⟨p₁, q₁, hq₁, hx⟩ := ihx; obtain ⟨p₂, q₂, hq₂, hy⟩ := ihy
      refine ⟨p₁ * p₂, q₁ * q₂, hq₁.mul hq₂, ?_⟩
      rw [map_mul, hx, hy, div_mul_div_comm, map_mul, map_mul]
  choose pR qR hqR_mon hR₀_eq using hR₀_rep
  have hrep_wd : ∀ {p₁ q₁ p₂ q₂ : A[X]}, q₁.Monic → q₂.Monic →
      ι_AX p₁ / ι_AX q₁ = ι_AX p₂ / ι_AX q₂ → Φ_AX p₁ / Φ_AX q₁ = Φ_AX p₂ / Φ_AX q₂ := by
    intro p₁ q₁ p₂ q₂ hq₁ hq₂ heq
    have hmul : p₁ * q₂ = p₂ * q₁ := hι_AX_inj (by
      rw [map_mul, map_mul]; exact (div_eq_div_iff (hι_monic_ne hq₁) (hι_monic_ne hq₂)).mp heq)
    rw [div_eq_div_iff (hΦ_monic_ne hq₁) (hΦ_monic_ne hq₂), ← map_mul, ← map_mul, hmul]
  let f : R₀ →ₐ[K] _root_.RatFunc K :=
    { toFun := fun r ↦ Φ_AX (pR r) / Φ_AX (qR r)
      map_one' := by
        have h1 : ιE ((1 : R₀) : E) = ι_AX 1 / ι_AX 1 := by simp
        rw [hrep_wd (hqR_mon 1) Polynomial.monic_one ((hR₀_eq 1).symm.trans h1)]; simp
      map_mul' := fun x y ↦ by
        have hxy : ιE ((x * y : R₀) : E) = ι_AX (pR x * pR y) / ι_AX (qR x * qR y) := by
          rw [Subalgebra.coe_mul, map_mul, hR₀_eq x, hR₀_eq y, div_mul_div_comm, map_mul, map_mul]
        rw [hrep_wd (hqR_mon (x * y)) ((hqR_mon x).mul (hqR_mon y))
          ((hR₀_eq (x * y)).symm.trans hxy), map_mul, map_mul, div_mul_div_comm]
      map_zero' := by
        have h0 : ιE ((0 : R₀) : E) = ι_AX 0 / ι_AX 1 := by simp
        rw [hrep_wd (hqR_mon 0) Polynomial.monic_one ((hR₀_eq 0).symm.trans h0)]; simp
      map_add' := fun x y ↦ by
        have hxy : ιE ((x + y : R₀) : E) =
            ι_AX (pR x * qR y + qR x * pR y) / ι_AX (qR x * qR y) := by
          rw [Subalgebra.coe_add, map_add, hR₀_eq x, hR₀_eq y,
            div_add_div _ _ (hι_monic_ne (hqR_mon x)) (hι_monic_ne (hqR_mon y)),
            map_add, map_mul, map_mul, map_mul]
        rw [hrep_wd (hqR_mon (x + y)) ((hqR_mon x).mul (hqR_mon y))
          ((hR₀_eq (x + y)).symm.trans hxy), map_add, map_mul, map_mul, map_mul,
          ← div_add_div _ _ (hΦ_monic_ne (hqR_mon x)) (hΦ_monic_ne (hqR_mon y))]
      commutes' := fun c ↦ by
        let pc : A[X] := Polynomial.C ⟨algebraMap K Ω_bar c, A.algebraMap_mem c⟩
        have hc : ιE ((algebraMap K R₀ c : R₀) : E) = ι_AX pc / ι_AX 1 := by
          simp only [pc, ι_AX, map_one, div_one, RingHom.comp_apply, Polynomial.coe_mapRingHom,
            Polynomial.map_C]
          rw [_root_.RatFunc.algebraMap_C, ← _root_.RatFunc.algebraMap_eq_C]
          change ιE (algebraMap K E c) = algebraMap Ω_bar R_Ω (algebraMap K Ω_bar c)
          rw [← IsScalarTower.algebraMap_apply K Ω_bar R_Ω]; exact ιE.commutes c
        rw [hrep_wd (hqR_mon _) Polynomial.monic_one ((hR₀_eq _).symm.trans hc)]
        simp [pc, Φ_AX, _root_.RatFunc.algebraMap_C, _root_.RatFunc.algebraMap_eq_C] }
  let zR₀ : R₀ := ⟨zE, Algebra.subset_adjoin hzE_T⟩
  refine ⟨f, _root_.RatFunc.transcendental_of_ne_C (f zR₀) ?_⟩
  rintro ⟨c, hc⟩
  let pz := liftPoly Pz (hT_num_mem zE hzE_T); let qz := liftPoly Qz (hT_den_mem zE hzE_T)
  have hqz : qz.Monic := hliftPoly_monic _ _ hQz_mon
  have hzR_rep : ιE (zR₀ : E) = ι_AX pz / ι_AX qz := by
    change zR = algebraMap Ω_bar[X] R_Ω (pz.map A.val.toRingHom) /
      algebraMap Ω_bar[X] R_Ω (qz.map A.val.toRingHom)
    rw [hliftPoly_map, hliftPoly_map, zR.num_div_denom]
  have hfz_eq : f zR₀ = algebraMap K[X] (_root_.RatFunc K) (pz.map φ.toRingHom) /
      algebraMap K[X] (_root_.RatFunc K) (qz.map φ.toRingHom) :=
    hrep_wd (hqR_mon zR₀) hqz ((hR₀_eq zR₀).symm.trans hzR_rep)
  have hpoly_K : pz.map φ.toRingHom = Polynomial.C c * (qz.map φ.toRingHom) := by
    apply _root_.RatFunc.algebraMap_injective K; rw [map_mul, _root_.RatFunc.algebraMap_C]
    exact (div_eq_iff (_root_.RatFunc.algebraMap_ne_zero (hqz.map φ.toRingHom).ne_zero)).mp
      (hfz_eq.symm.trans hc)
  have hlift_coeff : ∀ (p : Ω_bar[X]) (hp : ∀ n, p.coeff n ∈ A) (m : ℕ),
      ((liftPoly p hp).map φ.toRingHom).coeff m = φ ⟨p.coeff m, hp m⟩ := fun p hp m ↦ by
    rw [Polynomial.coeff_map]
    exact congrArg φ (Subtype.ext (by
      simpa [Polynomial.coeff_map] using congrArg (fun q ↦ q.coeff m) (hliftPoly_map p hp)))
  have hq_top : φ ⟨Qz.coeff Qz.natDegree, hT_den_mem zE hzE_T Qz.natDegree⟩ = 1 := by
    rw [(Subtype.ext hQz_mon.leadingCoeff :
      (⟨Qz.coeff Qz.natDegree, hT_den_mem zE hzE_T Qz.natDegree⟩ : A) = 1), map_one]
  have hc_eq : c = φ ⟨Pz.coeff Qz.natDegree, hT_num_mem zE hzE_T Qz.natDegree⟩ := by
    have h := congrArg (fun q ↦ q.coeff Qz.natDegree) hpoly_K
    rw [Polynomial.coeff_C_mul, hlift_coeff, hlift_coeff, hq_top, mul_one] at h; exact h.symm
  have hi₀_eq : φ ⟨Pz.coeff i₀, hT_num_mem zE hzE_T i₀⟩ =
      c * φ ⟨Qz.coeff i₀, hT_den_mem zE hzE_T i₀⟩ := by
    have h := congrArg (fun q ↦ q.coeff i₀) hpoly_K
    rwa [Polynomial.coeff_C_mul, hlift_coeff, hlift_coeff] at h
  apply hφ_δ_ne
  have hδ_sub : (⟨δ, hδ_mem⟩ : A) = ⟨Pz.coeff i₀, hT_num_mem zE hzE_T i₀⟩ -
      ⟨Pz.coeff Qz.natDegree, hT_num_mem zE hzE_T Qz.natDegree⟩ *
      ⟨Qz.coeff i₀, hT_den_mem zE hzE_T i₀⟩ := Subtype.ext rfl
  rw [hδ_sub, map_sub, map_mul, ← hc_eq, hi₀_eq, sub_self]

private lemma algHom_injective_of_transcendental_image
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    {zE : E} (hzE : Transcendental K zE) [FiniteDimensional K⟮zE⟯ E]
    {R₀ : Subalgebra K E} (hzR₀ : zE ∈ R₀) (f : R₀ →ₐ[K] L)
    (hfz_tr : Transcendental K (f ⟨zE, hzR₀⟩)) :
    Function.Injective f := by
  classical
  have : Algebra.IsIntegral K⟮zE⟯ E := Algebra.IsIntegral.of_finite K⟮zE⟯ E
  let zR₀ : R₀ := ⟨zE, hzR₀⟩
  rw [injective_iff_map_eq_zero]
  intro r hr0; by_contra hr_ne
  have hrE_ne : (r : E) ≠ 0 := Subtype.coe_ne_coe.mpr hr_ne
  let μ := minpoly K⟮zE⟯ (r : E)
  have hμ_irr : Irreducible μ :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K⟮zE⟯) (r : E))
  have hμ_mon : μ.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K⟮zE⟯) (r : E))
  have hμ_aeval : Polynomial.aeval (r : E) μ = 0 := minpoly.aeval K⟮zE⟯ (r : E)
  have hμ_c0 : μ.coeff 0 ≠ 0 := fun hc0 ↦ by
    obtain ⟨u, hu⟩ := Polynomial.X_dvd_iff.mpr hc0
    rcases hμ_irr.isUnit_or_isUnit hu with hX | hu_unit
    · exact Polynomial.not_isUnit_X hX
    · have hdeg : μ.natDegree = 1 := by
        rw [hu, Polynomial.natDegree_mul Polynomial.X_ne_zero hu_unit.ne_zero,
          Polynomial.natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit hu_unit, add_zero]
      have hμ_X : μ = Polynomial.X := by
        ext m; rcases m with _ | _ | m
        · simp [hc0]
        · simp [show μ.coeff 1 = 1 from hdeg ▸ hμ_mon.coeff_natDegree]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_X_of_ne_one (by omega)]
      rw [hμ_X, Polynomial.aeval_X] at hμ_aeval; exact hrE_ne hμ_aeval
  let ez := (_root_.RatFunc.algEquivOfTranscendental zE hzE).symm
  have hez_symm_poly : ∀ p : K[X],
      (ez.symm (algebraMap K[X] (_root_.RatFunc K) p) : E) = Polynomial.aeval zE p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n c =>
      simp [ez, ← Polynomial.C_mul_X_pow_eq_monomial, _root_.RatFunc.algebraMap_C,
        _root_.RatFunc.algebraMap_X, ← _root_.RatFunc.algebraMap_eq_C,
        _root_.RatFunc.algEquivOfTranscendental_X]
  let m_deg := μ.natDegree
  let Dz : K[X] := ∏ k ∈ Finset.range (m_deg + 1), (ez (μ.coeff k)).denom
  let Ck : ℕ → K[X] := fun k ↦
    (ez (μ.coeff k)).num * ∏ j ∈ (Finset.range (m_deg + 1)).erase k, (ez (μ.coeff j)).denom
  have hCk_eq : ∀ k ∈ Finset.range (m_deg + 1),
      Polynomial.aeval zE (Ck k) = Polynomial.aeval zE Dz * (μ.coeff k : E) := fun k hk ↦ by
    have hrat : algebraMap K[X] (_root_.RatFunc K) (Ck k) =
        algebraMap K[X] (_root_.RatFunc K) Dz * ez (μ.coeff k) := by
      dsimp [Ck, Dz]
      rw [← Finset.mul_prod_erase (Finset.range (m_deg + 1)) _ hk, map_mul, map_mul]
      have hden := _root_.RatFunc.algebraMap_ne_zero (ez (μ.coeff k)).denom_ne_zero
      rw [(div_eq_iff hden).mp (ez (μ.coeff k)).num_div_denom]; ring
    simpa [map_mul, hez_symm_poly] using congrArg (fun w ↦ (ez.symm w : E)) hrat
  have hC0_ne : Ck 0 ≠ 0 := mul_ne_zero
    (_root_.RatFunc.num_ne_zero ((map_ne_zero ez).mpr hμ_c0))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ez (μ.coeff j)).denom_ne_zero)
  have hsum_R₀ : ∑ k ∈ Finset.range (m_deg + 1), Polynomial.aeval zR₀ (Ck k) * r ^ k = 0 := by
    apply Subtype.ext; push_cast
    change ∑ k ∈ Finset.range (m_deg + 1), Polynomial.aeval zE (Ck k) * (r : E) ^ k = 0
    have hrew : ∑ k ∈ Finset.range (m_deg + 1), Polynomial.aeval zE (Ck k) * (r : E) ^ k =
        Polynomial.aeval zE Dz * ∑ k ∈ Finset.range (m_deg + 1), (μ.coeff k : E) * (r : E) ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hCk_eq k hk, mul_assoc]
    rw [hrew, show (∑ k ∈ Finset.range (m_deg + 1), (μ.coeff k : E) * (r : E) ^ k) = 0 from by
      rw [← hμ_aeval, Polynomial.aeval_eq_sum_range]; rfl, mul_zero]
  have hf_sum := congrArg f hsum_R₀
  rw [map_zero, map_sum] at hf_sum
  have hf_aeval : ∀ p : K[X], f (Polynomial.aeval zR₀ p) = Polynomial.aeval (f zR₀) p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
  have hsplit : ∑ k ∈ Finset.range (m_deg + 1), f (Polynomial.aeval zR₀ (Ck k) * r ^ k) =
      Polynomial.aeval (f zR₀) (Ck 0) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, map_mul, map_pow, hr0, zero_pow (Nat.succ_ne_zero _),
      mul_zero, Finset.sum_const_zero, zero_add, hf_aeval]
  rw [hsplit] at hf_sum; exact hfz_tr ⟨Ck 0, hC0_ne, hf_sum⟩

variable {k F M Ω : Type*} [Field k] [Field F] [Field M] [Field Ω]
  [Algebra k F] [Algebra k M] [Algebra k Ω] [Algebra F Ω] [Algebra M Ω]
  [IsScalarTower k F Ω] [IsScalarTower k M Ω]

attribute [local instance] TauCeti.constantCompositumAlgebra in
/-- If a linearly disjoint constant extension `M / k` inside `Ω` trivializes the compositum
`F · M ≃ₐ[M] RatFunc M`, then `k` is integrally closed (exact) in `F`. -/
theorem isIntegrallyClosedIn_of_constantCompositum_algEquiv_ratFunc
    (hdisj : (IsScalarTower.toAlgHom k M Ω).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (e : constantCompositum F M Ω ≃ₐ[M] _root_.RatFunc M) :
    IsIntegrallyClosedIn k F := by
  let F' := constantCompositum F M Ω
  have hMF'Ω : IsScalarTower M F' Ω := isScalarTower_constantCompositum F M Ω
  rw [isIntegrallyClosedIn_iff]
  refine ⟨(algebraMap k F).injective, fun {α} hα ↦ ?_⟩
  obtain ⟨p, hp0, hp⟩ := hα.isAlgebraic
  let rM : _root_.RatFunc M := e (algebraMap F F' α)
  have hrM_alg : IsAlgebraic M rM := by
    refine ⟨p.map (algebraMap k M), Polynomial.map_ne_zero hp0, ?_⟩
    have haeval : ∀ q : k[X], Polynomial.aeval rM (q.map (algebraMap k M)) =
        e (algebraMap F F' (Polynomial.aeval α q)) := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add a b ha hb => simp [Polynomial.map_add, map_add, ha, hb]
      | monomial n c =>
        have hc : algebraMap M (_root_.RatFunc M) (algebraMap k M c) =
            e (algebraMap F F' (algebraMap k F c)) := by
          rw [← e.commutes]; congr 1
          exact (algebraMap F' Ω).injective (by
            rw [← IsScalarTower.algebraMap_apply M F' Ω, ← IsScalarTower.algebraMap_apply k M Ω,
              ← IsScalarTower.algebraMap_apply F F' Ω, ← IsScalarTower.algebraMap_apply k F Ω])
        simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow, hc, rM]
    rw [haeval p, hp, map_zero, map_zero]
  have ⟨m, hm⟩ : ∃ m : M, rM = _root_.RatFunc.C m := by
    by_contra hne; exact _root_.RatFunc.transcendental_of_ne_C rM hne hrM_alg
  have hα_eq_m : algebraMap F Ω α = algebraMap M Ω m := by
    have h1 : algebraMap F F' α = algebraMap M F' m :=
      e.injective (by rw [e.commutes, _root_.RatFunc.algebraMap_eq_C]; exact hm)
    have hval := congrArg (algebraMap F' Ω) h1
    rwa [← IsScalarTower.algebraMap_apply F F' Ω, ← IsScalarTower.algebraMap_apply M F' Ω] at hval
  have hmem_inf : algebraMap F Ω α ∈
      (IsScalarTower.toAlgHom k M Ω).fieldRange ⊓ (IsScalarTower.toAlgHom k F Ω).fieldRange :=
    ⟨⟨m, hα_eq_m.symm⟩, ⟨α, rfl⟩⟩
  rw [hdisj.inf_eq_bot, IntermediateField.mem_bot] at hmem_inf
  obtain ⟨c, hc⟩ := hmem_inf
  exact ⟨c, (algebraMap F Ω).injective (by rwa [← IsScalarTower.algebraMap_apply k F Ω])⟩

attribute [local instance] TauCeti.constantCompositumAlgebra in
private theorem genus_eq_zero_of_constantCompositum_algEquiv_ratFunc [PerfectField k]
    (hF : IsFunctionField k F)
    (hdisj : (IsScalarTower.toAlgHom k M Ω).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (e : constantCompositum F M Ω ≃ₐ[M] _root_.RatFunc M) :
    genus k F = 0 := by
  classical
  have hex := isIntegrallyClosedIn_of_constantCompositum_algEquiv_ratFunc hdisj e
  let F' := constantCompositum F M Ω
  have hMF'Ω : IsScalarTower M F' Ω := isScalarTower_constantCompositum F M Ω
  have hkF'Ω : IsScalarTower k F' Ω := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k F F', ← IsScalarTower.algebraMap_apply F F' Ω,
      ← IsScalarTower.algebraMap_apply k F Ω]
  have hkMF' : IsScalarTower k M F' := IsScalarTower.of_algebraMap_eq fun a ↦
    (algebraMap F' Ω).injective (by
      rw [IsScalarTower.algebraMap_apply k F F', ← IsScalarTower.algebraMap_apply F F' Ω,
        ← IsScalarTower.algebraMap_apply k F Ω, ← IsScalarTower.algebraMap_apply M F' Ω,
        ← IsScalarTower.algebraMap_apply k M Ω])
  have hdisj' : (IsScalarTower.toAlgHom k M F').fieldRange.LinearDisjoint F := by
    have hdisj_F : (IsScalarTower.toAlgHom k M Ω).fieldRange.LinearDisjoint F := by
      rw [IntermediateField.linearDisjoint_iff]
      rw [IntermediateField.linearDisjoint_iff', AlgHom.fieldRange_toSubalgebra] at hdisj
      exact hdisj
    let aM := Module.Basis.ofVectorSpace k M; let bF := Module.Basis.ofVectorSpace k F
    let a_F' := aM.map (IsScalarTower.toAlgHom k M F').equivFieldRange.toLinearEquiv
    let a_Ω := aM.map (IsScalarTower.toAlgHom k M Ω).equivFieldRange.toLinearEquiv
    refine .of_basis_mul' a_F' bF (.of_comp (IsScalarTower.toAlgHom k F' Ω).toLinearMap ?_)
    convert hdisj_F.linearIndependent_mul' a_Ω.linearIndependent bF.linearIndependent using 1
    ext ⟨i, j⟩
    simp only [Function.comp_apply, a_F', a_Ω, Module.Basis.map_apply,
      AlgEquiv.toLinearEquiv_apply, AlgHom.equivFieldRange_apply_coe]
    change algebraMap F' Ω (algebraMap M F' (aM i) * algebraMap F F' (bF j)) = _
    rw [map_mul, ← IsScalarTower.algebraMap_apply M F' Ω, ← IsScalarTower.algebraMap_apply F F' Ω]
    rfl
  let Ω_bar := AlgebraicClosure M; let K_bar := AlgebraicClosure k
  let ιK : K_bar →ₐ[k] Ω_bar := IsAlgClosed.lift
  let _ : Algebra K_bar Ω_bar := ιK.toAlgebra
  have hkKΩ_bar : IsScalarTower k K_bar Ω_bar :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (ιK.commutes a).symm
  let R_Ω := _root_.RatFunc Ω_bar
  have hkKR_Ω : IsScalarTower k K_bar R_Ω := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k Ω_bar R_Ω, IsScalarTower.algebraMap_apply k K_bar Ω_bar,
      ← IsScalarTower.algebraMap_apply K_bar Ω_bar R_Ω]
  have hX_tr_M : Transcendental M (_root_.RatFunc.X : R_Ω) := fun ⟨p, hp0, hp⟩ ↦
    _root_.RatFunc.transcendental_X (K := Ω_bar)
      ⟨p.map (algebraMap M Ω_bar), Polynomial.map_ne_zero hp0, by
        rwa [Polynomial.aeval_map_algebraMap]⟩
  let μM : _root_.RatFunc M →ₐ[M] R_Ω :=
    (IntermediateField.val M⟮(_root_.RatFunc.X : R_Ω)⟯).comp
      (_root_.RatFunc.algEquivOfTranscendental (_root_.RatFunc.X : R_Ω) hX_tr_M).toAlgHom
  have hμM_X : μM _root_.RatFunc.X = _root_.RatFunc.X := by
    simp [μM, _root_.RatFunc.algEquivOfTranscendental_X]
  have hμM_poly : ∀ p : M[X], μM (algebraMap M[X] (_root_.RatFunc M) p) =
      algebraMap Ω_bar[X] R_Ω (p.map (algebraMap M Ω_bar)) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, Polynomial.map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, _root_.RatFunc.algebraMap_C,
        _root_.RatFunc.algebraMap_X, ← _root_.RatFunc.algebraMap_eq_C, map_mul, map_pow,
        μM.commutes, hμM_X, map_mul, map_pow, _root_.RatFunc.algebraMap_C,
        _root_.RatFunc.algebraMap_X, ← _root_.RatFunc.algebraMap_eq_C,
        IsScalarTower.algebraMap_apply M Ω_bar R_Ω]
  let ψ_F : F →+* R_Ω := μM.toRingHom.comp (e.toRingHom.comp (algebraMap F F'))
  let _ : Algebra F R_Ω := ψ_F.toAlgebra
  have hkFR_Ω : IsScalarTower k F R_Ω := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap k R_Ω a = μM (e (algebraMap F F' (algebraMap k F a)))
    have h1 : algebraMap F F' (algebraMap k F a) = algebraMap M F' (algebraMap k M a) :=
      (algebraMap F' Ω).injective (by
        rw [← IsScalarTower.algebraMap_apply F F' Ω, ← IsScalarTower.algebraMap_apply k F Ω,
          ← IsScalarTower.algebraMap_apply M F' Ω, ← IsScalarTower.algebraMap_apply k M Ω])
    rw [h1, e.commutes, μM.commutes, IsScalarTower.algebraMap_apply M Ω_bar R_Ω,
      ← IsScalarTower.algebraMap_apply k M Ω_bar, ← IsScalarTower.algebraMap_apply k Ω_bar R_Ω]
  let E_bar := constantCompositum F K_bar R_Ω
  have hKER : IsScalarTower K_bar E_bar R_Ω := isScalarTower_constantCompositum F K_bar R_Ω
  have hkKE : IsScalarTower k K_bar E_bar := IsScalarTower.of_algebraMap_eq fun a ↦
    (algebraMap E_bar R_Ω).injective (by
      rw [IsScalarTower.algebraMap_apply k F E_bar, ← IsScalarTower.algebraMap_apply F E_bar R_Ω,
        ← IsScalarTower.algebraMap_apply k F R_Ω,
        ← IsScalarTower.algebraMap_apply K_bar E_bar R_Ω,
        ← IsScalarTower.algebraMap_apply k K_bar R_Ω])
  have hcomp_E : constantCompositum F K_bar E_bar = ⊤ :=
    (constantCompositum_eq_top_iff F K_bar R_Ω E_bar).mpr rfl
  have hE_bar : IsFunctionField K_bar E_bar := hF.of_constantCompositum_eq_top hcomp_E
  have hg_eq : genus K_bar E_bar = genus k F :=
    genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp_E
  obtain ⟨z₀, hz₀⟩ := hF.exists_transcendental
  let zE : E_bar := algebraMap F E_bar z₀
  have : FaithfulSMul F E_bar :=
    (faithfulSMul_iff_algebraMap_injective F E_bar).mpr (RingHom.injective _)
  have hzE : Transcendental K_bar zE := hz₀.algebraMap_of_isAlgebraic
  have := hE_bar.finiteDimensional_adjoin hzE
  let zR : R_Ω := (zE : R_Ω)
  have hzR_ne_C : ∀ c : Ω_bar, zR ≠ _root_.RatFunc.C c := fun c hc ↦ by
    let rM : _root_.RatFunc M := e (algebraMap F F' z₀)
    have hrM_tr : Transcendental M rM := by
      have hz₀' : Transcendental M (algebraMap F F' z₀) := hdisj'.transcendental_algebraMap hz₀
      have heval_rM : ∀ q : M[X],
          e (Polynomial.aeval (algebraMap F F' z₀) q) = Polynomial.aeval rM q := fun q ↦ by
        induction q using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, map_mul, map_pow, e.commutes, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X]
      rintro ⟨p, hp0, hp⟩
      exact hz₀' ⟨p, hp0, e.injective (by rw [map_zero, heval_rM p, hp])⟩
    have hzR_eq : zR = algebraMap Ω_bar[X] R_Ω (rM.num.map (algebraMap M Ω_bar)) /
        algebraMap Ω_bar[X] R_Ω (rM.denom.map (algebraMap M Ω_bar)) := by
      change μM rM = _; conv_lhs => rw [← rM.num_div_denom]
      rw [map_div₀, hμM_poly, hμM_poly]
    have hden_mon : (rM.denom.map (algebraMap M Ω_bar)).Monic :=
      (_root_.RatFunc.monic_denom rM).map (algebraMap M Ω_bar)
    have hmul : rM.num.map (algebraMap M Ω_bar) =
        Polynomial.C c * (rM.denom.map (algebraMap M Ω_bar)) := by
      apply _root_.RatFunc.algebraMap_injective Ω_bar; rw [map_mul, _root_.RatFunc.algebraMap_C]
      exact (div_eq_iff (_root_.RatFunc.algebraMap_ne_zero hden_mon.ne_zero)).mp
        (hzR_eq.symm.trans hc)
    have hcop :
        IsCoprime (rM.num.map (algebraMap M Ω_bar)) (rM.denom.map (algebraMap M Ω_bar)) := by
      simpa using (_root_.RatFunc.isCoprime_num_denom rM).map
        (Polynomial.mapRingHom (algebraMap M Ω_bar))
    have hdvd : rM.denom.map (algebraMap M Ω_bar) ∣ rM.num.map (algebraMap M Ω_bar) :=
      ⟨Polynomial.C c, by rw [hmul, mul_comm]⟩
    have hunit : IsUnit (rM.denom.map (algebraMap M Ω_bar)) :=
      isUnit_of_dvd_one (hcop.symm.dvd_of_dvd_mul_left (by simpa using hdvd))
    have hden1 : rM.denom = 1 := by
      apply Polynomial.map_injective (algebraMap M Ω_bar) (algebraMap M Ω_bar).injective
      simpa using Polynomial.eq_one_of_monic_natDegree_zero hden_mon
        (Polynomial.natDegree_eq_zero_of_isUnit hunit)
    have hdeg_num : rM.num.natDegree = 0 := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap M Ω_bar).injective, hmul,
        hden1, Polynomial.map_one, mul_one, Polynomial.natDegree_C]
    let c₀ : M := rM.num.coeff 0
    have hrM_C : rM = _root_.RatFunc.C c₀ := by
      conv_lhs => rw [← rM.num_div_denom, hden1, map_one, div_one,
        Polynomial.eq_C_of_natDegree_eq_zero hdeg_num, _root_.RatFunc.algebraMap_C]
    exact hrM_tr ⟨Polynomial.X - Polynomial.C c₀, Polynomial.X_sub_C_ne_zero _, by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hrM_C,
        _root_.RatFunc.algebraMap_eq_C, sub_self]⟩
  have := hE_bar.essFiniteType
  obtain ⟨T₀, hT₀⟩ := IntermediateField.fg_top K_bar E_bar
  let T : Finset E_bar := insert zE T₀; have hzE_T : zE ∈ T := Finset.mem_insert_self zE T₀
  have hT_top : IntermediateField.adjoin K_bar (T : Set E_bar) = ⊤ :=
    top_unique (hT₀ ▸ IntermediateField.adjoin_le_iff.mpr fun x hx ↦
      IntermediateField.subset_adjoin K_bar (T : Set E_bar)
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))))
  let R₀ := Algebra.adjoin K_bar (T : Set E_bar); let zR₀ : R₀ := ⟨zE, Algebra.subset_adjoin hzE_T⟩
  obtain ⟨f, hfz_tr⟩ := exists_algHom_ratFunc_of_sub_ratFunc_isAlgClosed
    (IsScalarTower.toAlgHom K_bar E_bar R_Ω) T hzE_T hzR_ne_C
  have hf_inj : Function.Injective f :=
    algHom_injective_of_transcendental_image hzE (Algebra.subset_adjoin hzE_T) f hfz_tr
  let f_lift : IntermediateField.adjoin K_bar (T : Set E_bar) →ₐ[K_bar] _root_.RatFunc K_bar :=
    IsFractionRing.liftAlgHom hf_inj
  let F_hom : E_bar →ₐ[K_bar] _root_.RatFunc K_bar :=
    f_lift.comp ((IntermediateField.equivOfEq hT_top).symm.toAlgHom.comp
      IntermediateField.topEquiv.symm.toAlgHom)
  have hF_hom_zE : F_hom zE = f zR₀ := by
    have h1 : ((IntermediateField.equivOfEq hT_top).symm (IntermediateField.topEquiv.symm zE)) =
        algebraMap R₀ (IntermediateField.adjoin K_bar (T : Set E_bar)) zR₀ := Subtype.ext rfl
    change f_lift ((IntermediateField.equivOfEq hT_top).symm (IntermediateField.topEquiv.symm zE))
      = f zR₀
    rw [h1, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
  have hne_bot : F_hom.fieldRange ≠ ⊥ := fun hbot ↦ by
    have hmem : F_hom zE ∈ F_hom.fieldRange := ⟨zE, rfl⟩
    rw [hbot, IntermediateField.mem_bot, hF_hom_zE] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact hfz_tr ⟨Polynomial.X - Polynomial.C c, Polynomial.X_sub_C_ne_zero c, by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hc]; exact sub_self _⟩
  let e_E_range : E_bar ≃ₐ[K_bar] F_hom.fieldRange :=
    (AlgEquiv.ofInjectiveField F_hom).trans
      (Subalgebra.equivOfEq _ _ F_hom.fieldRange_toSubalgebra.symm)
  let e_rat : E_bar ≃ₐ[K_bar] _root_.RatFunc K_bar :=
    e_E_range.trans (_root_.RatFunc.Luroth.algEquiv hne_bot).symm
  have hgE_zero : genus K_bar E_bar = 0 :=
    (genus_eq_of_ringEquiv (RingEquiv.refl K_bar) e_rat.symm.toRingEquiv
      (fun c ↦ e_rat.symm.commutes c)).trans (genus_ratFunc K_bar)
  exact hg_eq.symm.trans hgE_zero

attribute [local instance] TauCeti.constantCompositumAlgebra in
/-- **Chevalley genus-zero constant-descent section-ring formula**: over a perfect field `k`,
if a linearly disjoint constant extension `M / k` trivializes `F · M ≃ₐ[M] RatFunc M`, then for
every divisor `D` of `F / k` with `0 ≤ deg D` and every `n : ℕ`,
`dim_k (sectionRingGrade D n) = n · deg D + 1`. -/
theorem genusZeroDescent_sectionRing_polyBound [PerfectField k]
    (hF : IsFunctionField k F)
    (hdisj : (IsScalarTower.toAlgHom k M Ω).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (e : constantCompositum F M Ω ≃ₐ[M] _root_.RatFunc M)
    {D : Divisor k F} (hD : 0 ≤ Divisor.degree D) (n : ℕ) :
    (Module.finrank k (Divisor.sectionRingGrade D n) : ℤ) =
      (n : ℤ) * Divisor.degree D + 1 := by
  have hex := isIntegrallyClosedIn_of_constantCompositum_algEquiv_ratFunc hdisj e
  have hg := genus_eq_zero_of_constantCompositum_algEquiv_ratFunc hF hdisj e
  exact genusZero_sectionRingGrade_dim_eq hF hex hg hD n

attribute [local instance] TauCeti.constantCompositumAlgebra in
/-- Under Chevalley's genus-zero constant-descent hypotheses, every divisor of `F / k` with
`-1 ≤ deg D` is nonspecial (`i(D) = 0`). -/
theorem genusZeroDescent_indexOfSpecialty_vanishing [PerfectField k]
    (hF : IsFunctionField k F)
    (hdisj : (IsScalarTower.toAlgHom k M Ω).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (e : constantCompositum F M Ω ≃ₐ[M] _root_.RatFunc M)
    {D : Divisor k F} (hD : -1 ≤ Divisor.degree D) :
    Divisor.indexOfSpecialty D = 0 := by
  have hex := isIntegrallyClosedIn_of_constantCompositum_algEquiv_ratFunc hdisj e
  have hg := genus_eq_zero_of_constantCompositum_algEquiv_ratFunc hF hdisj e
  exact genusZero_indexOfSpecialty_vanishing hF hex hg hD

attribute [local instance] TauCeti.constantCompositumAlgebra in
/-- Under Chevalley's genus-zero constant-descent hypotheses, for any transcendental `z : Fˣ`,
the degree-`n` piece of the section ring of `(z)_∞` has exact dimension
`n · [F : k(z)] + 1`. -/
theorem genusZeroDescent_sectionRing_poles_eq [PerfectField k]
    (hF : IsFunctionField k F)
    (hdisj : (IsScalarTower.toAlgHom k M Ω).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (e : constantCompositum F M Ω ≃ₐ[M] _root_.RatFunc M)
    (z : Fˣ) (hz : Transcendental k (z : F)) (n : ℕ) :
    Module.finrank k (Divisor.sectionRingGrade (Divisor.poles hF z) n) =
      n * Module.finrank k⟮(z : F)⟯ F + 1 := by
  have hdeg : Divisor.degree (Divisor.poles hF z) = (Module.finrank k⟮(z : F)⟯ F : ℤ) :=
    Divisor.degree_poles hF z hz
  have hD : 0 ≤ Divisor.degree (Divisor.poles hF z) := by rw [hdeg]; exact Nat.cast_nonneg _
  have h := genusZeroDescent_sectionRing_polyBound hF hdisj e hD n
  rw [hdeg] at h; exact_mod_cast h

end ChevalleyDescent

end SectionRingDescent

/-! ### 7. Concrete non-vacuity and sharpness witnesses over `RatFunc ℚ` -/

section RatFuncWitnesses

private theorem algebra_rat_ratFunc_eq :
    (RatFunc.instAlgebraOfPolynomial ℚ ℚ : Algebra ℚ (_root_.RatFunc ℚ)) =
      (inferInstance : Algebra ℚ (_root_.RatFunc ℚ)) :=
  Algebra.algebra_ext _ _ fun c ↦
    RingHom.congr_fun (Subsingleton.elim (_ : ℚ →+* _root_.RatFunc ℚ) _) c

/-- The rational function field `RatFunc ℚ` is an algebraic function field over `ℚ` with respect
to its canonical `ℚ`-algebra structure. -/
theorem isFunctionField_ratFunc_rat : IsFunctionField ℚ (_root_.RatFunc ℚ) := by
  convert IsFunctionField.ratFunc ℚ using 1
  exact algebra_rat_ratFunc_eq.symm

private theorem isIntegrallyClosedIn_ratFunc_rat :
    IsIntegrallyClosedIn ℚ (_root_.RatFunc ℚ) := by
  convert isIntegrallyClosedIn_ratFunc (k := ℚ) using 1
  exact algebra_rat_ratFunc_eq.symm

private theorem genus_ratFunc_rat : genus ℚ (_root_.RatFunc ℚ) = 0 := by
  have h : ∀ (inst : Algebra ℚ (_root_.RatFunc ℚ)),
      inst = RatFunc.instAlgebraOfPolynomial ℚ ℚ →
      @genus ℚ (_root_.RatFunc ℚ) _ _ inst = 0 := by
    rintro _ rfl; exact genus_ratFunc ℚ
  exact h inferInstance algebra_rat_ratFunc_eq.symm

private noncomputable abbrev ratFuncXUnit : (_root_.RatFunc ℚ)ˣ :=
  Units.mk0 (_root_.RatFunc.X : _root_.RatFunc ℚ) _root_.RatFunc.X_ne_zero

private noncomputable abbrev ratFuncPolesX : Divisor ℚ (_root_.RatFunc ℚ) :=
  Divisor.poles isFunctionField_ratFunc_rat ratFuncXUnit

private theorem degree_ratFuncPolesX : Divisor.degree ratFuncPolesX = 1 := by
  have h : ∀ (inst : Algebra ℚ (_root_.RatFunc ℚ))
      (hF : @IsFunctionField ℚ (_root_.RatFunc ℚ) _ _ inst),
      inst = RatFunc.instAlgebraOfPolynomial ℚ ℚ →
      @Divisor.degree ℚ (_root_.RatFunc ℚ) _ _ inst
        (@Divisor.poles ℚ (_root_.RatFunc ℚ) _ _ inst hF ratFuncXUnit) = 1 := by
    rintro _ hF rfl
    rw [@Divisor.poles_X ℚ _, @Divisor.degree_ofPoint ℚ (_root_.RatFunc ℚ) _ _
      (RatFunc.instAlgebraOfPolynomial ℚ ℚ) (@Place.infty ℚ _), @Place.degree_infty ℚ _]
    rfl
  exact h inferInstance isFunctionField_ratFunc_rat algebra_rat_ratFunc_eq.symm

/-- Concrete witness for `sectionRingGrade_dim_eq_divisorDim` and
`genusZero_sectionRingGrade_dim_eq` on `RatFunc ℚ` at `D = (X)_∞`. -/
theorem ratFunc_rat_sectionRingGrade_dim_eq (n : ℕ) :
    Module.finrank ℚ (Divisor.sectionRingGrade
      (Divisor.poles isFunctionField_ratFunc_rat
        (Units.mk0 (_root_.RatFunc.X : _root_.RatFunc ℚ) _root_.RatFunc.X_ne_zero)) n) =
      n + 1 := by
  have h := genusZero_sectionRingGrade_dim_eq isFunctionField_ratFunc_rat
    isIntegrallyClosedIn_ratFunc_rat genus_ratFunc_rat
    (D := ratFuncPolesX) (by rw [degree_ratFuncPolesX]; norm_num) n
  rw [degree_ratFuncPolesX, mul_one] at h; exact_mod_cast h

-- Concrete witness for `sectionRing_hilbertGrowth_riemannRoch` on `RatFunc ℚ` at `D = (X)_∞`.
example :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank ℚ (Divisor.sectionRingGrade
        (Divisor.poles isFunctionField_ratFunc_rat
          (Units.mk0 (_root_.RatFunc.X : _root_.RatFunc ℚ) _root_.RatFunc.X_ne_zero)) n) : ℤ) =
        (n : ℤ) * Divisor.degree (Divisor.poles isFunctionField_ratFunc_rat
          (Units.mk0 (_root_.RatFunc.X : _root_.RatFunc ℚ) _root_.RatFunc.X_ne_zero)) + 1 -
          (genus ℚ (_root_.RatFunc ℚ) : ℤ) :=
  sectionRing_hilbertGrowth_riemannRoch isFunctionField_ratFunc_rat
    isIntegrallyClosedIn_ratFunc_rat (D := ratFuncPolesX)
    (by rw [degree_ratFuncPolesX]; norm_num)

-- Concrete witness for `genusZero_indexOfSpecialty_vanishing` on `RatFunc ℚ` at `D = -(X)_∞`.
example :
    Divisor.indexOfSpecialty
      (-(Divisor.poles isFunctionField_ratFunc_rat
        (Units.mk0 (_root_.RatFunc.X : _root_.RatFunc ℚ) _root_.RatFunc.X_ne_zero))) = 0 := by
  refine genusZero_indexOfSpecialty_vanishing isFunctionField_ratFunc_rat
    isIntegrallyClosedIn_ratFunc_rat genus_ratFunc_rat (D := -ratFuncPolesX) ?_
  rw [map_neg, degree_ratFuncPolesX]

-- Concrete sharpness witness for `genusZero_indexOfSpecialty_eq_zero_iff` on `RatFunc ℚ`.
example :
    Divisor.indexOfSpecialty
      (-(2 • Divisor.poles isFunctionField_ratFunc_rat
        (Units.mk0 (_root_.RatFunc.X : _root_.RatFunc ℚ) _root_.RatFunc.X_ne_zero))) ≠ 0 := by
  rw [ne_eq, genusZero_indexOfSpecialty_eq_zero_iff isFunctionField_ratFunc_rat
    isIntegrallyClosedIn_ratFunc_rat genus_ratFunc_rat]
  change ¬ (-1 ≤ Divisor.degree (-(2 • ratFuncPolesX)))
  rw [map_neg, map_nsmul, degree_ratFuncPolesX]; norm_num

-- Concrete witness for `sectionRingGrade_poles_superadditive` on `RatFunc ℚ` at `D = (X)_∞`.
example (m n : ℕ) :
    Module.finrank ℚ (Divisor.sectionRingGrade
        (Divisor.poles isFunctionField_ratFunc_rat
          (Units.mk0 (_root_.RatFunc.X : _root_.RatFunc ℚ) _root_.RatFunc.X_ne_zero)) m) +
      Module.finrank ℚ (Divisor.sectionRingGrade
        (Divisor.poles isFunctionField_ratFunc_rat
          (Units.mk0 (_root_.RatFunc.X : _root_.RatFunc ℚ) _root_.RatFunc.X_ne_zero)) n) ≤
      1 + Module.finrank ℚ (Divisor.sectionRingGrade
        (Divisor.poles isFunctionField_ratFunc_rat
          (Units.mk0 (_root_.RatFunc.X : _root_.RatFunc ℚ) _root_.RatFunc.X_ne_zero)) (m + n)) :=
  sectionRingGrade_poles_superadditive isFunctionField_ratFunc_rat
    isIntegrallyClosedIn_ratFunc_rat ratFuncXUnit m n

-- Concrete witness exercising `genusZeroDescent_sectionRing_polyBound` over `RatFunc ℚ`.
example (n : ℕ) :
    (Module.finrank ℚ (Divisor.sectionRingGrade
      (Divisor.poles isFunctionField_ratFunc_rat
        (Units.mk0 (_root_.RatFunc.X : _root_.RatFunc ℚ) _root_.RatFunc.X_ne_zero)) n) : ℤ) =
      (n : ℤ) * Divisor.degree (Divisor.poles isFunctionField_ratFunc_rat
        (Units.mk0 (_root_.RatFunc.X : _root_.RatFunc ℚ) _root_.RatFunc.X_ne_zero)) + 1 := by
  have hdisj :
      (IsScalarTower.toAlgHom ℚ ℚ (_root_.RatFunc ℚ)).fieldRange.LinearDisjoint
        (IsScalarTower.toAlgHom ℚ (_root_.RatFunc ℚ) (_root_.RatFunc ℚ)).fieldRange := by
    have hbot : (IsScalarTower.toAlgHom ℚ ℚ (_root_.RatFunc ℚ)).fieldRange = ⊥ := by
      ext x; simp [AlgHom.mem_fieldRange, IntermediateField.mem_bot]
    rw [hbot]
    exact IntermediateField.LinearDisjoint.bot_left ℚ (_root_.RatFunc ℚ)
      (IsScalarTower.toAlgHom ℚ (_root_.RatFunc ℚ) (_root_.RatFunc ℚ)).fieldRange
  have htop : constantCompositum (_root_.RatFunc ℚ) ℚ (_root_.RatFunc ℚ) = ⊤ := by
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    exact IntermediateField.algebraMap_mem _ x
  let eRing : constantCompositum (_root_.RatFunc ℚ) ℚ (_root_.RatFunc ℚ) ≃+* _root_.RatFunc ℚ :=
    { toFun := fun x ↦ (x : _root_.RatFunc ℚ)
      invFun := fun x ↦ ⟨x, htop ▸ IntermediateField.mem_top⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let e : @AlgEquiv ℚ (constantCompositum (_root_.RatFunc ℚ) ℚ (_root_.RatFunc ℚ))
      (_root_.RatFunc ℚ) _ _ _
      (TauCeti.constantCompositumAlgebra (_root_.RatFunc ℚ) ℚ (_root_.RatFunc ℚ))
      (RatFunc.instAlgebraOfPolynomial ℚ ℚ) :=
    @AlgEquiv.mk ℚ (constantCompositum (_root_.RatFunc ℚ) ℚ (_root_.RatFunc ℚ))
      (_root_.RatFunc ℚ) _ _ _
      (TauCeti.constantCompositumAlgebra (_root_.RatFunc ℚ) ℚ (_root_.RatFunc ℚ))
      (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
      eRing.toEquiv eRing.map_mul' eRing.map_add' fun c ↦
        RingHom.congr_fun (Subsingleton.elim (_ : ℚ →+* _root_.RatFunc ℚ) _) c
  exact genusZeroDescent_sectionRing_polyBound isFunctionField_ratFunc_rat hdisj e
    (D := ratFuncPolesX) (by rw [degree_ratFuncPolesX]; norm_num) n

end RatFuncWitnesses

end PaperLib.FieldTheory.RiemannRochSectionDescentInterop
