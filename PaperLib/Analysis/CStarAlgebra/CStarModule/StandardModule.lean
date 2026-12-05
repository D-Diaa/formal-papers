/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Order-Dominated Summability and the Standard Hilbert `C*`-Module

This module establishes order-dominated unconditional summability in (possibly nonunital) complex
`C*`-algebras together with complex polarization for unconditionally summable Hilbert `C*`-module
inner-product families, and constructs the standard Hilbert `C*`-module
`PaperLib.CStarModule.StandardModule A J` (`ℓ²(J, A)`) over an arbitrary index type `J`.

We prove that `StandardModule A J` is a complete left Hilbert `A`-module (recovering right Hilbert
`B`-modules at `A = Bᵐᵒᵖ` and `ℓ²(J, ℂ)` at `A = ℂ`), construct the adjointable coordinate
evaluation and single-coordinate inclusion operators `coordMap` and `singleMap`, and develop the
unilateral right and left shift operators `rightShift` and `leftShift` in
`AdjointableEnd A (StandardModule A ℕ)`. All results are proved sorry-free under standard Lean
axioms.

## Main definitions

* `PaperLib.CStarModule.MemStandardModule` and `PaperLib.CStarModule.StandardModule`: the
  standard Hilbert `C*`-module `ℓ²(J, A)` of families `a : J → A` with `∑_{j ∈ J} a_j a_j*`
  unconditionally summable in norm, equipped with `CStarModule A`, `NormedAddCommGroup`,
  `NormedSpace ℂ`, and `CompleteSpace` instances.
* `PaperLib.CStarModule.StandardModule.coordMap` and
  `PaperLib.CStarModule.StandardModule.singleMap`: adjointable coordinate evaluation
  `π_k : StandardModule A J → A` and isometric coordinate inclusion
  `ι_k : A → StandardModule A J`.
* `PaperLib.CStarModule.StandardModule.rightShift` and
  `PaperLib.CStarModule.StandardModule.leftShift`: mutually adjoint unilateral shift
  endomorphisms on `StandardModule A ℕ`.

## Main results

* `PaperLib.CStarAlgebra.summable_of_nonneg_of_le`, `PaperLib.CStarAlgebra.tsum_nonneg_of_nonneg`,
  `PaperLib.CStarAlgebra.tsum_le_tsum_of_nonneg_of_le`,
  `PaperLib.CStarAlgebra.norm_tsum_le_norm_tsum_of_nonneg_of_le`: order-dominated unconditional
  norm summability and `tsum` monotonicity in the positive cone of a `C*`-algebra.
* `PaperLib.CStarModule.inner_add_self_le_two_smul`,
  `PaperLib.CStarModule.summable_inner_add_self`,
  `PaperLib.CStarModule.summable_inner_of_summable_inner_self`: parallelogram order domination and
  complex polarization for families of Hilbert `C*`-modules.
* `PaperLib.CStarModule.StandardModule.instCStarModule` and
  `PaperLib.CStarModule.StandardModule.instCompleteSpace`: completeness and Hilbert `C*`-module
  structure on `StandardModule A J`, with `norm_apply_le` and `norm_singleMap_apply`.
* `PaperLib.CStarModule.StandardModule.leftShift_mul_rightShift`,
  `PaperLib.CStarModule.StandardModule.range_rightShift_eq_ker_coordMap_zero`, and
  `PaperLib.CStarModule.StandardModule.rightShift_mul_leftShift_ne_one`: shift identities
  `leftShift A * rightShift A = 1`, `range (rightShift A) = ker (coordMap A ℕ 0)`, and
  `rightShift A * leftShift A ≠ 1` whenever `A` is nontrivial.

## References

* E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, London Math. Soc.
  Lecture Note Ser. 210, Cambridge Univ. Press, 1995, doi:10.1017/CBO9780511526206.
* W. L. Paschke, *Inner product modules over B*-algebras*, Trans. Amer. Math. Soc. 182 (1973),
  443–468, doi:10.1090/S0002-9947-1973-0355613-0.
* G. G. Kasparov, *Hilbert C*-modules: theorems of Stinespring and Voiculescu*, J. Operator
  Theory 4 (1980), 133–150.
* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  Encyclopaedia Math. Sci. 122, Springer, 2006, doi:10.1007/3-540-28517-2.
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open Filter Topology

/-! ### 1. Order-dominated unconditional summability in `C*`-algebras -/

namespace PaperLib.CStarAlgebra

section OrderDominatedSummable
open _root_.CStarAlgebra
variable {A J : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Order-dominated unconditional summability in a `C*`-algebra: if `0 ≤ u j ≤ v j` for all `j`
and `v` is unconditionally summable in norm, then `u` is unconditionally summable in norm. -/
theorem summable_of_nonneg_of_le {u v : J → A} (hu0 : ∀ j, 0 ≤ u j) (huv : ∀ j, u j ≤ v j)
    (hv : Summable v) : Summable u := by
  rw [summable_iff_vanishing_norm] at hv ⊢
  intro ε hε
  obtain ⟨s, hs⟩ := hv ε hε
  refine ⟨s, fun t hts ↦ ?_⟩
  have ht0 : 0 ≤ ∑ j ∈ t, u j := Finset.sum_nonneg fun j _ ↦ hu0 j
  have htle : ∑ j ∈ t, u j ≤ ∑ j ∈ t, v j := Finset.sum_le_sum fun j _ ↦ huv j
  exact (norm_le_norm_of_le_of_nonneg htle ht0).trans_lt (hs t hts)

/-- The unconditional sum `∑' j, u j` of a pointwise nonnegative family in a `C*`-algebra is
nonnegative (whether or not `u` is summable, since `∑'` evaluates to `0` when non-summable). -/
theorem tsum_nonneg_of_nonneg {u : J → A} (hu0 : ∀ j, 0 ≤ u j) : 0 ≤ ∑' j, u j :=
  tsum_nonneg hu0

/-- Monotonicity of unconditional sums in the positive cone of a `C*`-algebra: if `0 ≤ u j ≤ v j`
for all `j` and `v` is summable, then `∑' j, u j ≤ ∑' j, v j`. -/
theorem tsum_le_tsum_of_nonneg_of_le {u v : J → A} (hu0 : ∀ j, 0 ≤ u j) (huv : ∀ j, u j ≤ v j)
    (hv : Summable v) : (∑' j, u j) ≤ ∑' j, v j :=
  (summable_of_nonneg_of_le hu0 huv hv).tsum_le_tsum huv hv

/-- Norm monotonicity for order-dominated unconditional sums in a `C*`-algebra: if `0 ≤ u j ≤ v j`
for all `j` and `v` is summable, then `‖∑' j, u j‖ ≤ ‖∑' j, v j‖`. -/
theorem norm_tsum_le_norm_tsum_of_nonneg_of_le {u v : J → A} (hu0 : ∀ j, 0 ≤ u j)
    (huv : ∀ j, u j ≤ v j) (hv : Summable v) : ‖∑' j, u j‖ ≤ ‖∑' j, v j‖ :=
  norm_le_norm_of_le_of_nonneg (tsum_le_tsum_of_nonneg_of_le hu0 huv hv) (tsum_nonneg_of_nonneg hu0)

end OrderDominatedSummable

end PaperLib.CStarAlgebra

/-! ### 2. Parallelogram domination and polarization for Hilbert `C*`-module families -/

namespace PaperLib.CStarModule
open _root_.CStarModule

section Parallelogram
variable {A E₀ : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A] [AddCommGroup E₀] [Module ℂ E₀] [SMul A E₀] [Norm E₀]
  [CStarModule A E₀]

private lemma polarization_inner_eq (x y : E₀) :
    ⟪x, y⟫_A = (4⁻¹ : ℂ) • ((⟪x + y, x + y⟫_A - ⟪x - y, x - y⟫_A) -
      Complex.I • (⟪x + Complex.I • y, x + Complex.I • y⟫_A -
        ⟪x - Complex.I • y, x - Complex.I • y⟫_A)) := by
  simp only [_root_.CStarModule.inner_add_left, _root_.CStarModule.inner_add_right,
    _root_.CStarModule.inner_sub_left, _root_.CStarModule.inner_sub_right,
    _root_.CStarModule.inner_smul_left_complex, _root_.CStarModule.inner_smul_right_complex,
    Complex.star_def, Complex.conj_I, neg_smul, smul_sub, smul_add, smul_neg, smul_smul,
    Complex.I_mul_I]
  module

variable [StarOrderedRing A]

/-- Parallelogram order domination `⟪x + y, x + y⟫_A ≤ 2 • (⟪x, x⟫_A + ⟪y, y⟫_A)` in a Hilbert
`C*`-module. -/
theorem inner_add_self_le_two_smul (x y : E₀) :
    ⟪x + y, x + y⟫_A ≤ 2 • (⟪x, x⟫_A + ⟪y, y⟫_A) := by
  have hdiff : 2 • (⟪x, x⟫_A + ⟪y, y⟫_A) - ⟪x + y, x + y⟫_A = ⟪x - y, x - y⟫_A := by
    simp only [_root_.CStarModule.inner_add_left, _root_.CStarModule.inner_add_right,
      _root_.CStarModule.inner_sub_left, _root_.CStarModule.inner_sub_right, two_nsmul]
    abel
  exact sub_nonneg.mp (hdiff.symm ▸ inner_self_nonneg)

end Parallelogram

section FamilyPolarization
variable {A J : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {E : J → Type*} [∀ j, AddCommGroup (E j)] [∀ j, Module ℂ (E j)] [∀ j, SMul A (E j)]
  [∀ j, Norm (E j)] [∀ j, CStarModule A (E j)]

/-- If `∑' j, ⟪x j, x j⟫_A` and `∑' j, ⟪y j, y j⟫_A` converge unconditionally in `A`, then
`∑' j, ⟪x j + y j, x j + y j⟫_A` converges unconditionally in `A`. -/
theorem summable_inner_add_self {x y : ∀ j, E j}
    (hx : Summable fun j ↦ ⟪x j, x j⟫_A) (hy : Summable fun j ↦ ⟪y j, y j⟫_A) :
    Summable fun j ↦ ⟪x j + y j, x j + y j⟫_A := by
  have hxy : Summable fun j ↦ 2 • (⟪x j, x j⟫_A + ⟪y j, y j⟫_A) := by
    simpa only [two_nsmul] using (hx.add hy).add (hx.add hy)
  exact PaperLib.CStarAlgebra.summable_of_nonneg_of_le (fun _ ↦ inner_self_nonneg)
    (fun j ↦ inner_add_self_le_two_smul (x j) (y j)) hxy

/-- Complex polarization for Hilbert `C*`-module families: if `∑' j, ⟪x j, x j⟫_A` and
`∑' j, ⟪y j, y j⟫_A` converge unconditionally in `A`, then `∑' j, ⟪x j, y j⟫_A` converges
unconditionally in `A`. -/
theorem summable_inner_of_summable_inner_self {x y : ∀ j, E j}
    (hx : Summable fun j ↦ ⟪x j, x j⟫_A) (hy : Summable fun j ↦ ⟪y j, y j⟫_A) :
    Summable fun j ↦ ⟪x j, y j⟫_A := by
  have hsmul : ∀ c : ℂ, Summable fun j ↦ ⟪c • y j, c • y j⟫_A := fun c ↦ by
    have heq : (fun j ↦ ⟪c • y j, c • y j⟫_A) = fun j ↦ (star c * c) • ⟪y j, y j⟫_A := by
      ext j; simp [smul_smul, mul_comm]
    exact heq ▸ hy.const_smul (star c * c)
  have h₁ : Summable fun j ↦ ⟪x j + y j, x j + y j⟫_A := summable_inner_add_self hx hy
  have h₂ : Summable fun j ↦ ⟪x j - y j, x j - y j⟫_A := by
    simpa only [sub_eq_add_neg, ← neg_one_smul ℂ (y _)] using
      summable_inner_add_self hx (hsmul (-1))
  have h₃ : Summable fun j ↦ ⟪x j + Complex.I • y j, x j + Complex.I • y j⟫_A :=
    summable_inner_add_self hx (hsmul Complex.I)
  have h₄ : Summable fun j ↦ ⟪x j - Complex.I • y j, x j - Complex.I • y j⟫_A := by
    simpa only [sub_eq_add_neg, ← neg_smul] using summable_inner_add_self hx (hsmul (-Complex.I))
  have hcomb : Summable fun j ↦ (4⁻¹ : ℂ) • ((⟪x j + y j, x j + y j⟫_A -
      ⟪x j - y j, x j - y j⟫_A) - Complex.I • (⟪x j + Complex.I • y j, x j + Complex.I • y j⟫_A -
        ⟪x j - Complex.I • y j, x j - Complex.I • y j⟫_A)) :=
    ((h₁.sub h₂).sub ((h₃.sub h₄).const_smul Complex.I)).const_smul (4⁻¹ : ℂ)
  exact hcomb.congr fun j ↦ (polarization_inner_eq (x j) (y j)).symm

end FamilyPolarization

/-! ### 3. The standard Hilbert `C*`-module `StandardModule A J` -/

/-- Membership predicate for the standard Hilbert `C*`-module `ℓ²(J, A)`: a family `a : J → A`
belongs to the standard module if `∑' j, a j * star (a j)` converges unconditionally in norm. -/
@[expose]
def MemStandardModule (A : Type*) {J : Type*} [NonUnitalCStarAlgebra A] (a : J → A) : Prop :=
  Summable fun j ↦ a j * star (a j)

lemma memStandardModule_def (A : Type*) {J : Type*} [NonUnitalCStarAlgebra A] (a : J → A) :
    MemStandardModule A a = Summable fun j ↦ a j * star (a j) := rfl

@[simp, grind =]
lemma memStandardModule_iff {A J : Type*} [NonUnitalCStarAlgebra A] {a : J → A} :
    MemStandardModule A a ↔ Summable fun j ↦ a j * star (a j) := Iff.rfl

/-- The standard left Hilbert `C*`-module `ℓ²(J, A)` over a (possibly nonunital) `C*`-algebra `A`
indexed by `J`, consisting of families `a : J → A` such that `∑' j, a j * star (a j)` converges
unconditionally in norm in `A`. -/
structure StandardModule (A J : Type*) [NonUnitalCStarAlgebra A] where
  /-- The underlying coordinate family `J → A`. -/
  toFun : J → A
  /-- Unconditional norm summability of `j ↦ toFun j * star (toFun j)`. -/
  mem_standardModule' : MemStandardModule A toFun

namespace StandardModule

section Basic
variable {A J : Type*} [NonUnitalCStarAlgebra A]

/-- Pointwise coercion of `StandardModule A J` to coordinate families `J → A`. -/
instance instFunLike : FunLike (StandardModule A J) J A where
  coe a := a.toFun
  coe_injective a b h := by cases a; cases b; congr

@[simp, grind =]
lemma coe_mk (f : J → A) (hf : MemStandardModule A f) :
    ⇑(⟨f, hf⟩ : StandardModule A J) = f := rfl

@[simp, grind =]
lemma toFun_eq_coe (a : StandardModule A J) : a.toFun = ⇑a := rfl

@[ext]
lemma ext {a b : StandardModule A J} (h : ∀ j, a j = b j) : a = b := DFunLike.ext a b h

/-- Every element of `StandardModule A J` satisfies `MemStandardModule A`. -/
lemma memStandardModule (a : StandardModule A J) : MemStandardModule A a := a.mem_standardModule'

/-- For every `a : StandardModule A J`, `j ↦ a j * star (a j)` is unconditionally summable. -/
@[simp]
lemma summable_mul_star (a : StandardModule A J) : Summable fun j ↦ a j * star (a j) :=
  a.mem_standardModule'

/-- Zero element of `StandardModule A J`. -/
instance instZero : Zero (StandardModule A J) where
  zero := ⟨fun _ ↦ 0, by simp [memStandardModule_iff]⟩

/-- Pointwise negation on `StandardModule A J`. -/
instance instNeg : Neg (StandardModule A J) where
  neg a := ⟨fun j ↦ -a j, by simp [memStandardModule_iff]⟩

/-- Pointwise complex scalar multiplication on `StandardModule A J`. -/
instance instSMulComplex : SMul ℂ (StandardModule A J) where
  smul c a := ⟨fun j ↦ c • a j, by
    rw [memStandardModule_iff]
    have heq : (fun j ↦ (c • a j) * star (c • a j)) =
        fun j ↦ (c * star c) • (a j * star (a j)) := by
      ext j; simp [star_smul, smul_mul_smul_comm]
    exact heq ▸ a.summable_mul_star.const_smul (c * star c)⟩

@[simp, grind =] lemma zero_apply (j : J) : (0 : StandardModule A J) j = 0 := rfl

@[simp, grind =] lemma neg_apply (a : StandardModule A J) (j : J) : (-a) j = -a j := rfl

@[simp, grind =]
lemma smul_complex_apply (c : ℂ) (a : StandardModule A J) (j : J) : (c • a) j = c • a j := rfl

/-- Pointwise natural-number scalar action on `StandardModule A J`. -/
instance instSMulNat : SMul ℕ (StandardModule A J) where
  smul n a := ⟨fun j ↦ n • a j, by
    rw [memStandardModule_iff]
    simpa only [smul_complex_apply, Nat.cast_smul_eq_nsmul ℂ] using ((n : ℂ) • a).summable_mul_star⟩

/-- Pointwise integer scalar action on `StandardModule A J`. -/
instance instSMulInt : SMul ℤ (StandardModule A J) where
  smul n a := ⟨fun j ↦ n • a j, by
    rw [memStandardModule_iff]
    simpa only [smul_complex_apply, Int.cast_smul_eq_zsmul ℂ] using ((n : ℂ) • a).summable_mul_star⟩

/-- Pointwise left `A`-action `(c • a) j = c * a j` on `StandardModule A J`. -/
instance instSMul : SMul A (StandardModule A J) where
  smul c a := ⟨fun j ↦ c * a j, by
    rw [memStandardModule_iff]
    have heq : (fun j ↦ c * a j * star (c * a j)) =
        fun j ↦ ContinuousLinearMap.mulLeftRight ℂ A c (star c) (a j * star (a j)) := by
      ext j; simp [mul_assoc]
    exact heq ▸ (ContinuousLinearMap.mulLeftRight ℂ A c (star c)).summable a.summable_mul_star⟩

/-- The `A`-valued inner product `⟪a, b⟫_A = ∑' j, b j * star (a j)` on `StandardModule A J`. -/
noncomputable instance instInner : Inner A (StandardModule A J) where
  inner a b := ∑' j, b j * star (a j)

/-- The Hilbert `C*`-module norm `‖a‖ = √‖⟪a, a⟫_A‖` on `StandardModule A J`. -/
noncomputable instance instNorm : Norm (StandardModule A J) where
  norm a := √‖⟪a, a⟫_A‖

@[simp, grind =]
lemma nsmul_apply (n : ℕ) (a : StandardModule A J) (j : J) : (n • a) j = n • a j := rfl

@[simp, grind =]
lemma zsmul_apply (n : ℤ) (a : StandardModule A J) (j : J) : (n • a) j = n • a j := rfl

@[simp, grind =]
lemma smul_apply (c : A) (a : StandardModule A J) (j : J) : (c • a) j = c * a j := rfl

lemma inner_def (a b : StandardModule A J) : ⟪a, b⟫_A = ∑' j, b j * star (a j) := rfl

lemma norm_def (a : StandardModule A J) : ‖a‖ = √‖⟪a, a⟫_A‖ := rfl

end Basic

section OrderedModule
variable {A J : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For `a, b : StandardModule A J`, `j ↦ b j * star (a j)` is unconditionally summable in `A`. -/
theorem summable_mul_star_of_mem (a b : StandardModule A J) :
    Summable fun j ↦ b j * star (a j) :=
  summable_inner_of_summable_inner_self (E := fun _ : J ↦ A) a.summable_mul_star
    b.summable_mul_star

/-- Pointwise addition on `StandardModule A J`. -/
instance instAdd : Add (StandardModule A J) where
  add a b := ⟨fun j ↦ a j + b j,
    summable_inner_add_self (E := fun _ : J ↦ A) a.summable_mul_star b.summable_mul_star⟩

/-- Pointwise subtraction on `StandardModule A J`. -/
instance instSub : Sub (StandardModule A J) where
  sub a b := ⟨fun j ↦ a j - b j, by
    rw [memStandardModule_iff]
    have h := summable_inner_add_self (E := fun _ : J ↦ A) a.summable_mul_star
      (-b).summable_mul_star
    simpa only [WithCStarModule.inner_def, neg_apply, ← sub_eq_add_neg] using h⟩

@[simp, grind =]
lemma add_apply (a b : StandardModule A J) (j : J) : (a + b) j = a j + b j := rfl

@[simp, grind =]
lemma sub_apply (a b : StandardModule A J) (j : J) : (a - b) j = a j - b j := rfl

/-- Additive commutative group structure on `StandardModule A J`. -/
instance instAddCommGroup : AddCommGroup (StandardModule A J) :=
  DFunLike.coe_injective.addCommGroup _ (funext fun _ ↦ rfl) (fun _ _ ↦ funext fun _ ↦ rfl)
    (fun _ ↦ funext fun _ ↦ rfl) (fun _ _ ↦ funext fun _ ↦ rfl) (fun _ _ ↦ funext fun _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ rfl)

/-- Forgetful additive homomorphism `(⇑) : StandardModule A J →+ (J → A)`. -/
@[expose]
def coeAddHom : StandardModule A J →+ (J → A) where
  toFun := DFunLike.coe
  map_zero' := funext fun _ ↦ rfl
  map_add' _ _ := funext fun _ ↦ rfl

@[simp, grind =]
lemma coeAddHom_apply (a : StandardModule A J) : coeAddHom a = ⇑a := rfl

/-- Complex vector space structure on `StandardModule A J`. -/
instance instModuleComplex : Module ℂ (StandardModule A J) :=
  Function.Injective.module ℂ coeAddHom DFunLike.coe_injective fun _ _ ↦ funext fun _ ↦ rfl

/-- `StandardModule A J` is a left Hilbert `C*`-module over `A`. -/
noncomputable instance instCStarModule : CStarModule A (StandardModule A J) where
  inner_add_right {x y z} := by
    simp only [inner_def, add_apply, add_mul]
    exact (summable_mul_star_of_mem x y).tsum_add (summable_mul_star_of_mem x z)
  inner_self_nonneg {x} :=
    PaperLib.CStarAlgebra.tsum_nonneg_of_nonneg fun j ↦ mul_star_self_nonneg (x j)
  inner_self {x} := by
    refine ⟨fun h ↦ ext fun k ↦ ?_, fun h ↦ by simp [h, inner_def]⟩
    rw [zero_apply]
    have hle : x k * star (x k) ≤ ∑' j, x j * star (x j) :=
      x.summable_mul_star.le_tsum k fun j _ ↦ mul_star_self_nonneg (x j)
    exact mul_star_self_eq_zero.mp (le_antisymm (hle.trans_eq h) (mul_star_self_nonneg (x k)))
  inner_op_smul_right {c x y} := by
    simp only [inner_def, smul_apply, mul_assoc]
    exact ((ContinuousLinearMap.mul ℂ A c).map_tsum (summable_mul_star_of_mem x y)).symm
  inner_smul_right_complex {z x y} := by
    simp only [inner_def, smul_complex_apply, smul_mul_assoc, tsum_const_smul'']
  star_inner x y := by simp [inner_def, tsum_star]
  norm_eq_sqrt_norm_inner_self _ := rfl

/-- Normed additive commutative group structure on `StandardModule A J` induced by its `A`-valued
inner product. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (StandardModule A J) :=
  NormedAddCommGroup.ofCore (_root_.CStarModule.normedSpaceCore A)

/-- Normed `ℂ`-vector space structure on `StandardModule A J`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (StandardModule A J) :=
  NormedSpace.ofCore (_root_.CStarModule.normedSpaceCore A)

/-- Squared norm identity `‖a‖ ^ 2 = ‖∑' j, a j * star (a j)‖` on `StandardModule A J`. -/
lemma norm_sq_eq (a : StandardModule A J) : ‖a‖ ^ 2 = ‖∑' j, a j * star (a j)‖ :=
  _root_.CStarModule.norm_sq_eq A

private lemma norm_sum_mul_star_le (a : StandardModule A J) (F : Finset J) :
    ‖∑ j ∈ F, a j * star (a j)‖ ≤ ‖a‖ ^ 2 := by
  rw [norm_sq_eq]
  refine _root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
    (Finset.sum_nonneg fun j _ ↦ mul_star_self_nonneg (a j))
  exact a.summable_mul_star.sum_le_tsum F fun j _ ↦ mul_star_self_nonneg (a j)

/-- Coordinate norm inequality `‖a k‖ ≤ ‖a‖` on `StandardModule A J`. -/
theorem norm_apply_le (a : StandardModule A J) (k : J) : ‖a k‖ ≤ ‖a‖ := by
  have hsq : ‖a k‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [sq, ← CStarRing.norm_self_mul_star]
    simpa only [Finset.sum_singleton] using norm_sum_mul_star_le a {k}
  exact (pow_le_pow_iff_left₀ (norm_nonneg (a k)) (norm_nonneg a) two_ne_zero).mp hsq

/-- Completeness of the standard Hilbert `C*`-module `StandardModule A J` over any `C*`-algebra `A`
and any index type `J`. -/
instance instCompleteSpace : CompleteSpace (StandardModule A J) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord_cauchy : ∀ k : J, CauchySeq fun n ↦ u n k := fun k ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hdist : ‖u n - u m‖ < ε := by simpa only [dist_eq_norm] using hN n hn m hm
    exact dist_eq_norm (u n k) (u m k) ▸ (norm_apply_le (u n - u m) k).trans_lt hdist
  choose f hf using fun k ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy k)
  have hfin_bound : ∀ {δ : ℝ}, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ F : Finset J,
      ‖∑ j ∈ F, (u n j - f j) * star (u n j - f j)‖ ≤ δ ^ 2 := by
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu δ hδ
    refine ⟨N, fun n hn F ↦ ?_⟩
    have hlim : Tendsto (fun m ↦ ‖∑ j ∈ F, (u n j - u m j) * star (u n j - u m j)‖) atTop
        (𝓝 ‖∑ j ∈ F, (u n j - f j) * star (u n j - f j)‖) := by
      refine (continuous_norm.tendsto _).comp (tendsto_finsetSum F fun j _ ↦ ?_)
      have hsub : Tendsto (fun m ↦ u n j - u m j) atTop (𝓝 (u n j - f j)) :=
        tendsto_const_nhds.sub (hf j)
      exact hsub.mul hsub.star
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    have hdist : ‖u n - u m‖ ≤ δ := by simpa only [dist_eq_norm] using (hN n hn m hm).le
    exact (norm_sum_mul_star_le (u n - u m) F).trans (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
  have hf_mem : MemStandardModule A f := by
    rw [memStandardModule_iff, summable_iff_vanishing_norm]
    intro ε hε
    set δ := √ε / 3
    obtain ⟨N, hN⟩ := hfin_bound (by positivity : 0 < δ)
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (u N).summable_mul_star (δ ^ 2) (by positivity)
    refine ⟨s, fun t hts ↦ ?_⟩
    have hdom : ∀ j, f j * star (f j) ≤
        2 • ((f j - u N j) * star (f j - u N j) + u N j * star (u N j)) := fun j ↦ by
      simpa only [WithCStarModule.inner_def, sub_add_cancel] using
        inner_add_self_le_two_smul (A := A) (f j - u N j) (u N j)
    have hswap : ∀ j, (f j - u N j) * star (f j - u N j) =
        (u N j - f j) * star (u N j - f j) := fun j ↦ by
      rw [← neg_sub (u N j) (f j), star_neg, neg_mul_neg]
    have hsum_le : ∑ j ∈ t, f j * star (f j) ≤
        2 • ∑ j ∈ t, (u N j - f j) * star (u N j - f j) +
          2 • ∑ j ∈ t, u N j * star (u N j) :=
      (Finset.sum_le_sum fun j _ ↦ hdom j).trans_eq <| by
        simp only [← Finset.smul_sum, Finset.sum_add_distrib, smul_add, hswap]
    have htwo : ∀ x : A, ‖(2 : ℕ) • x‖ ≤ 2 * ‖x‖ := fun x ↦ by
      rw [two_nsmul, two_mul]; exact norm_add_le x x
    have hnorm_le : ‖∑ j ∈ t, f j * star (f j)‖ ≤
        2 * ‖∑ j ∈ t, (u N j - f j) * star (u N j - f j)‖ +
          2 * ‖∑ j ∈ t, u N j * star (u N j)‖ :=
      (_root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg hsum_le
        (Finset.sum_nonneg fun j _ ↦ mul_star_self_nonneg (f j))).trans <|
        (norm_add_le _ _).trans (add_le_add (htwo _) (htwo _))
    have hb₁ := hN N le_rfl t
    have hb₂ := hs t hts
    have hsq : δ ^ 2 = ε / 9 := by rw [div_pow, Real.sq_sqrt hε.le]; norm_num
    linarith
  let a : StandardModule A J := ⟨f, hf_mem⟩
  refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hfin_bound (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hhas : Tendsto (fun F : Finset J ↦ ‖∑ j ∈ F, (u n - a) j * star ((u n - a) j)‖)
      atTop (𝓝 ‖∑' j, (u n - a) j * star ((u n - a) j)‖) :=
    (continuous_norm.tendsto _).comp (u n - a).summable_mul_star.hasSum
  have htsum_le : ‖u n - a‖ ^ 2 ≤ (ε / 2) ^ 2 :=
    norm_sq_eq (u n - a) ▸ le_of_tendsto' hhas (hN n hn)
  have hnorm_le : ‖u n - a‖ ≤ ε / 2 :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp htsum_le
  rw [dist_eq_norm]; linarith

end OrderedModule

/-! ### 4. Coordinate evaluation and single-coordinate inclusion -/

section CoordSingle

private noncomputable def singleVec {A J : Type*} [NonUnitalCStarAlgebra A]
    (k : J) (x : A) : StandardModule A J where
  toFun j := by classical exact if j = k then x else 0
  mem_standardModule' := by
    classical
    rw [memStandardModule_iff]
    refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
    rw [Finset.mem_singleton] at hj
    simp [hj]

private lemma singleVec_apply_self {A J : Type*} [NonUnitalCStarAlgebra A]
    (k : J) (x : A) : singleVec k x k = x := by simp [singleVec]

private lemma singleVec_apply_of_ne {A J : Type*} [NonUnitalCStarAlgebra A]
    {k j : J} (x : A) (h : j ≠ k) : singleVec k x j = 0 := by simp [singleVec, h]

variable {A J : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma isAdjointPair_coord_singleVec (k : J) :
    IsAdjointPair A (fun a : StandardModule A J ↦ a k) (singleVec k) := by
  intro a x
  rw [WithCStarModule.inner_def, inner_def]
  symm
  refine (tsum_eq_single k fun j hj ↦ ?_).trans ?_
  · simp [singleVec_apply_of_ne x hj]
  · simp [singleVec_apply_self]

variable (A J) in
/-- Coordinate evaluation `π_k(a) = a k` on `StandardModule A J` as a bundled adjointable map
into `A`. -/
noncomputable def coordMap (k : J) : AdjointableMap A (StandardModule A J) A :=
  AdjointableMap.ofIsAdjointPair (fun a ↦ a k) (singleVec k) (isAdjointPair_coord_singleVec k)

variable (A J) in
/-- Single-coordinate inclusion `ι_k : A → StandardModule A J` (`(ι_k x)_k = x` and `(ι_k x)_j = 0`
for `j ≠ k`) as a bundled adjointable map. -/
noncomputable def singleMap (k : J) : AdjointableMap A A (StandardModule A J) :=
  (coordMap A J k).symm

@[simp, grind =] lemma coordMap_apply (k : J) (a : StandardModule A J) : coordMap A J k a = a k :=
  AdjointableMap.ofIsAdjointPair_apply _ _ _ a

@[simp, grind =] lemma singleMap_apply_self (k : J) (x : A) : singleMap A J k x k = x :=
  singleVec_apply_self k x

@[grind =] lemma singleMap_apply_of_ne {k j : J} (x : A) (h : j ≠ k) : singleMap A J k x j = 0 :=
  singleVec_apply_of_ne x h

/-- The adjoint of the single-coordinate inclusion `singleMap A J k` is `coordMap A J k`. -/
@[simp, grind =]
theorem symm_singleMap_eq_coordMap (k : J) : (singleMap A J k).symm = coordMap A J k :=
  AdjointableMap.symm_symm (coordMap A J k)

/-- The adjoint of the coordinate evaluation `coordMap A J k` is `singleMap A J k`. -/
@[simp, grind =]
theorem symm_coordMap_eq_singleMap (k : J) : (coordMap A J k).symm = singleMap A J k := by rfl

@[grind =]
lemma coordMap_singleMap_self (k : J) (x : A) : coordMap A J k (singleMap A J k x) = x :=
  singleMap_apply_self k x

@[grind =] lemma coordMap_singleMap_of_ne {k j : J} (x : A) (h : j ≠ k) :
    coordMap A J j (singleMap A J k x) = 0 := singleMap_apply_of_ne x h

/-- Every single-coordinate inclusion `singleMap A J k` is an isometry:
`‖singleMap A J k x‖ = ‖x‖`. -/
@[simp, grind =]
theorem norm_singleMap_apply (k : J) (x : A) : ‖singleMap A J k x‖ = ‖x‖ := by
  have hsq : ‖singleMap A J k x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [_root_.CStarModule.norm_sq_eq A, (singleMap A J k).inner_map_left,
      ← AdjointableMap.symm_apply, symm_singleMap_eq_coordMap, coordMap_apply,
      singleMap_apply_self, WithCStarModule.inner_def, CStarRing.norm_self_mul_star, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end CoordSingle

/-! ### 5. Unilateral right and left shift operators on `StandardModule A ℕ` -/

section Shifts
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def rightShiftVec (a : StandardModule A ℕ) : StandardModule A ℕ where
  toFun
    | 0 => 0
    | n + 1 => a n
  mem_standardModule' := by
    rw [memStandardModule_iff, ← summable_nat_add_iff 1]
    exact a.summable_mul_star

private def leftShiftVec (a : StandardModule A ℕ) : StandardModule A ℕ where
  toFun n := a (n + 1)
  mem_standardModule' := by
    rw [memStandardModule_iff]
    exact (summable_nat_add_iff 1).mpr a.summable_mul_star

private lemma isAdjointPair_rightShiftVec_leftShiftVec :
    IsAdjointPair A (rightShiftVec (A := A)) (leftShiftVec (A := A)) := by
  intro a b
  rw [inner_def, inner_def]
  have hsum : Summable fun n ↦ b n * star (rightShiftVec a n) :=
    summable_mul_star_of_mem (rightShiftVec a) b
  rw [hsum.tsum_eq_zero_add]
  simp [rightShiftVec, leftShiftVec]

variable (A) in
/-- The unilateral right shift `(S_R a)_0 = 0`, `(S_R a)_{n+1} = a_n` on `StandardModule A ℕ` as a
bundled adjointable endomorphism. -/
noncomputable def rightShift : AdjointableEnd A (StandardModule A ℕ) :=
  AdjointableMap.ofIsAdjointPair rightShiftVec leftShiftVec
    isAdjointPair_rightShiftVec_leftShiftVec

variable (A) in
/-- The unilateral left shift `(S_L a)_n = a_{n+1}` on `StandardModule A ℕ` as a bundled
adjointable endomorphism. -/
noncomputable def leftShift : AdjointableEnd A (StandardModule A ℕ) :=
  star (rightShift A)

@[simp, grind =] lemma rightShift_apply_zero (a : StandardModule A ℕ) : rightShift A a 0 = 0 := by
  rfl

@[simp, grind =] lemma rightShift_apply_succ (a : StandardModule A ℕ) (n : ℕ) :
    rightShift A a (n + 1) = a n := by rfl

@[simp, grind =] lemma leftShift_apply (a : StandardModule A ℕ) (n : ℕ) :
    leftShift A a n = a (n + 1) := by rfl

/-- The adjoint of `rightShift A` in `AdjointableEnd A (StandardModule A ℕ)` is `leftShift A`. -/
@[simp, grind =] theorem star_rightShift : star (rightShift A) = leftShift A := by rfl

/-- The adjoint of `leftShift A` in `AdjointableEnd A (StandardModule A ℕ)` is `rightShift A`. -/
@[simp, grind =]
theorem star_leftShift : star (leftShift A) = rightShift A := star_star (rightShift A)

/-- The unilateral left shift is a left inverse of the unilateral right shift:
`leftShift A * rightShift A = 1`. -/
@[simp, grind =]
theorem leftShift_mul_rightShift : leftShift A * rightShift A = 1 := by ext a n; simp

/-- The unilateral right shift preserves `A`-valued inner products:
`⟪rightShift A a, rightShift A b⟫_A = ⟪a, b⟫_A`. -/
@[simp, grind =]
theorem inner_rightShift_rightShift (a b : StandardModule A ℕ) :
    ⟪rightShift A a, rightShift A b⟫_A = ⟪a, b⟫_A := by
  rw [(rightShift A).inner_map_left, ← AdjointableMap.star_apply, star_rightShift,
    ← AdjointableMap.mul_apply, leftShift_mul_rightShift, AdjointableMap.one_apply]

/-- The unilateral right shift is an isometry on `StandardModule A ℕ`:
`‖rightShift A a‖ = ‖a‖`. -/
@[simp, grind =]
theorem norm_rightShift_apply (a : StandardModule A ℕ) : ‖rightShift A a‖ = ‖a‖ := by
  rw [_root_.CStarModule.norm_eq_sqrt_norm_inner_self (A := A),
    _root_.CStarModule.norm_eq_sqrt_norm_inner_self (A := A) a, inner_rightShift_rightShift]

/-- The unilateral left shift `leftShift A` is surjective on `StandardModule A ℕ`. -/
theorem leftShift_surjective : Function.Surjective (leftShift A) := fun a ↦
  ⟨rightShift A a, DFunLike.congr_fun (leftShift_mul_rightShift (A := A)) a⟩

/-- The range of `rightShift A` equals the kernel of the `0`-th coordinate map `coordMap A ℕ 0`. -/
theorem range_rightShift_eq_ker_coordMap_zero :
    LinearMap.range (rightShift A).toContinuousLinearMap.toLinearMap =
      LinearMap.ker (coordMap A ℕ 0).toContinuousLinearMap.toLinearMap := by
  ext a
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    AdjointableMap.toContinuousLinearMap_apply, coordMap_apply]
  refine ⟨?_, fun ha0 ↦ ⟨leftShift A a, ?_⟩⟩
  · rintro ⟨b, rfl⟩; exact rightShift_apply_zero b
  · ext n; cases n with
    | zero => simp [ha0]
    | succ k => simp

/-- The defect projection `1 - rightShift A * leftShift A` equals `(singleMap A ℕ 0).comp
(coordMap A ℕ 0)`. -/
theorem one_sub_rightShift_mul_leftShift :
    1 - rightShift A * leftShift A = (singleMap A ℕ 0).comp (coordMap A ℕ 0) := by
  ext a n; cases n with
  | zero => simp [AdjointableMap.sub_apply']
  | succ k => simp [AdjointableMap.sub_apply', singleMap_apply_of_ne]

/-- Over any nontrivial `C*`-algebra `A`, `rightShift A` is a non-unitary isometry:
`rightShift A * leftShift A ≠ 1`. -/
theorem rightShift_mul_leftShift_ne_one [Nontrivial A] :
    rightShift A * leftShift A ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  intro h
  have h0 : ((rightShift A * leftShift A) (singleMap A ℕ 0 x)) 0 =
      (1 : AdjointableEnd A (StandardModule A ℕ)) (singleMap A ℕ 0 x) 0 :=
    congrArg (fun T : AdjointableEnd A (StandardModule A ℕ) ↦ T (singleMap A ℕ 0 x) 0) h
  simp only [AdjointableMap.mul_apply, rightShift_apply_zero, AdjointableMap.one_apply,
    singleMap_apply_self] at h0
  exact hx h0.symm

section ComplexWitness

/-- Local partial order shortcut on `ℂ` for `StandardModule ℂ ℕ` shift synthesis. -/
local instance instPartialOrderComplex : PartialOrder ℂ := Complex.partialOrder

/-- Local star-ordered ring shortcut on `ℂ` for `StandardModule ℂ ℕ` shift synthesis. -/
local instance instStarOrderedRingComplex : StarOrderedRing ℂ := RCLike.toStarOrderedRing

/-- Local normed group shortcut on `StandardModule ℂ ℕ`. -/
noncomputable local instance instNormedAddCommGroupComplexNat :
    NormedAddCommGroup (StandardModule ℂ ℕ) := StandardModule.instNormedAddCommGroup

/-- Local normed space shortcut on `StandardModule ℂ ℕ`. -/
noncomputable local instance instNormedSpaceComplexNat :
    NormedSpace ℂ (StandardModule ℂ ℕ) := StandardModule.instNormedSpaceComplex

/-- Local multiplication shortcut on `AdjointableEnd ℂ (StandardModule ℂ ℕ)`. -/
noncomputable local instance instMulComplexNat :
    Mul (AdjointableEnd ℂ (StandardModule ℂ ℕ)) := AdjointableMap.instMul

/-- Local multiplicative identity shortcut on `AdjointableEnd ℂ (StandardModule ℂ ℕ)`. -/
noncomputable local instance instOneComplexNat :
    One (AdjointableEnd ℂ (StandardModule ℂ ℕ)) := AdjointableMap.instOne

/-- Concrete unital witness on `StandardModule ℂ ℕ`: `rightShift ℂ * leftShift ℂ ≠ 1`. -/
theorem rightShift_mul_leftShift_complex_ne_one :
    rightShift ℂ * leftShift ℂ ≠ 1 := rightShift_mul_leftShift_ne_one

end ComplexWitness

end Shifts

end StandardModule

end PaperLib.CStarModule

end
