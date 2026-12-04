/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.BellaicheChenevier.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Congruence.Basic

import Mathlib.Tactic.FinCases

/-!
# Central Trace Functionals, Base Change, and Faithful Pseudorepresentation Quotients

This module establishes the foundational algebraic calculus of central trace functionals
(`Pseudorep`), dimension-$1$ character bijections, scalar base change on monoid algebras, and
two-sided congruence quotients modulo the trace kernel $\ker(T)$, following J. Bellaiche and
G. Chenevier, *Families of Galois Representations and Selmer Groups* (Asterisque 324, 2009,
Chapter 1, Section 1.2.1 and Lemma 1.2.3).

## Main definitions and theorems

* `NumberTheory.BellaicheChenevier.Pseudorep.compAlgHom`: Pullback of a central trace functional
  along an $R$-algebra homomorphism $\varphi : A \to_R B$.
* `NumberTheory.BellaicheChenevier.Pseudorep.trilinearDet3`: The degree-$3$ Amitsur--Procesi
  symmetric trace expression $S_3(T)(x, y, z)$, invariant under swaps of its arguments.
* `NumberTheory.BellaicheChenevier.IsDimOnePseudorep`, `dimOnePseudorepEquivAlgHom`:
  Dimension-$1$ pseudorepresentations ($d = 1$ and $\Lambda_2(T) = 0$) and their canonical
  equivalence with $R$-algebra homomorphisms $A \to_R R$.
* `NumberTheory.BellaicheChenevier.Pseudorep.baseChange`: Functorial base change of
  pseudorepresentations on `MonoidAlgebra R G` along a ring homomorphism $f : R \to S$,
  preserving trace kernels, $\Lambda_2$, and direct sums.
* `NumberTheory.BellaicheChenevier.Pseudorep.kerRingCon`, `Pseudorep.KerQuotient`,
  `Pseudorep.quotientPseudorep`: Two-sided congruence modulo $\ker(T)$ and faithful descent of $T$
  to the quotient $R$-algebra $A / \ker(T)$ with $\ker(\overline{T}) = \bot$.
-/

public section

namespace PaperLib.NumberTheory.BellaicheChenevier

section PseudorepAPI

/-- Extensionality of central trace functionals with respect to their linear trace and formal
dimension. -/
@[ext]
theorem Pseudorep.ext {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T₁ T₂ : Pseudorep R A} (htr : T₁.trace = T₂.trace) (hdim : T₁.dim = T₂.dim) :
    T₁ = T₂ := by
  cases T₁
  cases T₂
  cases htr
  cases hdim
  rfl

/-- Explicit formula for the symmetric bilinear determinant pairing `T.bilinearDet2`. -/
@[scoped simp]
theorem Pseudorep.bilinearDet2_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x y : A) :
    T.bilinearDet2 x y = T.trace x * T.trace y - T.trace (x * y) :=
  rfl

/-- Trace evaluation of `Pseudorep.ofAlgHom` on an algebra element. -/
@[scoped simp]
theorem Pseudorep.ofAlgHom_trace_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (χ : A →ₐ[R] R) (x : A) :
    (Pseudorep.ofAlgHom χ).trace x = χ x :=
  rfl

/-- Formal dimension of `Pseudorep.ofAlgHom` is $1$. -/
@[scoped simp]
theorem Pseudorep.ofAlgHom_dim {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (χ : A →ₐ[R] R) :
    (Pseudorep.ofAlgHom χ).dim = 1 :=
  rfl

/-- Trace evaluation of `Pseudorep.addSum` is the sum of the component traces. -/
@[scoped simp]
theorem Pseudorep.addSum_trace_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T₁ T₂ : Pseudorep R A) (x : A) :
    (T₁.addSum T₂).trace x = T₁.trace x + T₂.trace x :=
  rfl

/-- Formal dimension of `Pseudorep.addSum` is the sum of the component dimensions. -/
@[scoped simp]
theorem Pseudorep.addSum_dim {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T₁ T₂ : Pseudorep R A) :
    (T₁.addSum T₂).dim = T₁.dim + T₂.dim :=
  rfl

/-- Pointwise evaluation of the ratio character `ratioChar χ₁ χ₂`. -/
@[scoped simp]
theorem ratioChar_apply {S G : Type*} [CommRing S] [Group G]
    (χ₁ χ₂ : G →* Sˣ) (g : G) :
    ratioChar χ₁ χ₂ g = χ₁ g * (χ₂ g)⁻¹ :=
  rfl

/-- Value of a central trace functional on scalars from the base ring $R$. -/
theorem Pseudorep.trace_algebraMap {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (r : R) :
    T.trace (algebraMap R A r) = r * (T.dim : R) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, T.trace_one, smul_eq_mul]

/-- Every element in the trace kernel has trace zero. -/
theorem Pseudorep.trace_eq_zero_of_mem_ker {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) {x : A} (hx : x ∈ T.kerSubmodule) :
    T.trace x = 0 := by
  have h := (T.mem_kerSubmodule x).mp hx 1
  rw [mul_one] at h
  exact h

/-- Left kernel annihilation of `bilinearDet2`. -/
theorem Pseudorep.bilinearDet2_eq_zero_of_mem_ker_left {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (T : Pseudorep R A) {x : A} (hx : x ∈ T.kerSubmodule) (y : A) :
    T.bilinearDet2 x y = 0 := by
  rw [Pseudorep.bilinearDet2_apply]
  rw [T.trace_eq_zero_of_mem_ker hx, zero_mul, (T.mem_kerSubmodule x).mp hx y, sub_zero]

/-- Right kernel annihilation of `bilinearDet2`. -/
theorem Pseudorep.bilinearDet2_eq_zero_of_mem_ker_right {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (T : Pseudorep R A) (x : A) {y : A} (hy : y ∈ T.kerSubmodule) :
    T.bilinearDet2 x y = 0 := by
  rw [T.bilinearDet2_symm]
  exact T.bilinearDet2_eq_zero_of_mem_ker_left hy x

/-- Additivity of `bilinearDet2` in its first argument. -/
theorem Pseudorep.bilinearDet2_add_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x₁ x₂ y : A) :
    T.bilinearDet2 (x₁ + x₂) y = T.bilinearDet2 x₁ y + T.bilinearDet2 x₂ y := by
  rw [Pseudorep.bilinearDet2_apply, Pseudorep.bilinearDet2_apply, Pseudorep.bilinearDet2_apply]
  rw [add_mul, map_add, map_add]
  ring

/-- Additivity of `bilinearDet2` in its second argument. -/
theorem Pseudorep.bilinearDet2_add_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x y₁ y₂ : A) :
    T.bilinearDet2 x (y₁ + y₂) = T.bilinearDet2 x y₁ + T.bilinearDet2 x y₂ := by
  rw [T.bilinearDet2_symm x (y₁ + y₂), T.bilinearDet2_add_left]
  rw [T.bilinearDet2_symm y₁ x, T.bilinearDet2_symm y₂ x]

/-- Scalar linearity of `bilinearDet2` in its first argument. -/
theorem Pseudorep.bilinearDet2_smul_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (r : R) (x y : A) :
    T.bilinearDet2 (r • x) y = r * T.bilinearDet2 x y := by
  rw [Pseudorep.bilinearDet2_apply, Pseudorep.bilinearDet2_apply]
  rw [Algebra.smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Pullback of a central trace functional along an $R$-algebra homomorphism $\varphi : A \to B$. -/
@[expose] def Pseudorep.compAlgHom {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (T : Pseudorep R B) (φ : A →ₐ[R] B) : Pseudorep R A where
  trace := T.trace.comp φ.toLinearMap
  dim := T.dim
  trace_one := by
    change T.trace (φ 1) = (T.dim : R)
    rw [map_one φ, T.trace_one]
  trace_mul_comm x y := by
    change T.trace (φ (x * y)) = T.trace (φ (y * x))
    rw [map_mul φ, map_mul φ, T.trace_mul_comm]

@[scoped simp]
theorem Pseudorep.compAlgHom_trace_apply {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (T : Pseudorep R B) (φ : A →ₐ[R] B) (x : A) :
    (T.compAlgHom φ).trace x = T.trace (φ x) :=
  rfl

@[scoped simp]
theorem Pseudorep.compAlgHom_dim {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (T : Pseudorep R B) (φ : A →ₐ[R] B) :
    (T.compAlgHom φ).dim = T.dim :=
  rfl

theorem Pseudorep.compAlgHom_bilinearDet2 {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (T : Pseudorep R B) (φ : A →ₐ[R] B) (x y : A) :
    (T.compAlgHom φ).bilinearDet2 x y = T.bilinearDet2 (φ x) (φ y) := by
  rw [Pseudorep.bilinearDet2_apply, Pseudorep.bilinearDet2_apply]
  rw [Pseudorep.compAlgHom_trace_apply, Pseudorep.compAlgHom_trace_apply]
  rw [Pseudorep.compAlgHom_trace_apply, map_mul φ]

theorem Pseudorep.mem_kerSubmodule_compAlgHom_of_mem {R A B : Type*} [CommRing R] [Ring A]
    [Ring B] [Algebra R A] [Algebra R B] (T : Pseudorep R B) (φ : A →ₐ[R] B) {x : A}
    (hx : φ x ∈ T.kerSubmodule) :
    x ∈ (T.compAlgHom φ).kerSubmodule := by
  rw [Pseudorep.mem_kerSubmodule]
  intro y
  rw [Pseudorep.compAlgHom_trace_apply, map_mul φ]
  exact (T.mem_kerSubmodule (φ x)).mp hx (φ y)

/-- The trilinear degree-$3$ Amitsur--Procesi symmetric trace polynomial
$S_3(T)(x, y, z) = T(x)T(y)T(z) - T(x)T(yz) - T(y)T(xz) - T(z)T(xy) + T(xyz) + T(xzy)$
(Bellaiche--Chenevier, Asterisque 324, Section 1.2.1). -/
@[expose] def Pseudorep.trilinearDet3 {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x y z : A) : R :=
  T.trace x * T.trace y * T.trace z - T.trace x * T.trace (y * z) -
    T.trace y * T.trace (x * z) - T.trace z * T.trace (x * y) +
    T.trace (x * y * z) + T.trace (x * z * y)

theorem Pseudorep.trilinearDet3_eq {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x y z : A) :
    T.trilinearDet3 x y z =
      T.trace x * T.trace y * T.trace z - T.trace x * T.trace (y * z) -
        T.trace y * T.trace (x * z) - T.trace z * T.trace (x * y) +
        T.trace (x * y * z) + T.trace (x * z * y) :=
  rfl

/-- Symmetry of $S_3(T)(x, y, z)$ under swapping the first two arguments. -/
theorem Pseudorep.trilinearDet3_swap_first_second {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (T : Pseudorep R A) (x y z : A) :
    T.trilinearDet3 y x z = T.trilinearDet3 x y z := by
  rw [Pseudorep.trilinearDet3_eq, Pseudorep.trilinearDet3_eq]
  have h1 : T.trace (y * x) = T.trace (x * y) := T.trace_mul_comm y x
  have h2 : T.trace (y * z * x) = T.trace (x * y * z) := by
    rw [T.trace_mul_comm (y * z) x, mul_assoc]
  have h3 : T.trace (y * x * z) = T.trace (x * z * y) := by
    rw [mul_assoc y x z, T.trace_mul_comm y (x * z), mul_assoc]
  rw [h1, h2, h3]
  ring

/-- Symmetry of $S_3(T)(x, y, z)$ under swapping the last two arguments. -/
theorem Pseudorep.trilinearDet3_swap_second_third {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (T : Pseudorep R A) (x y z : A) :
    T.trilinearDet3 x z y = T.trilinearDet3 x y z := by
  rw [Pseudorep.trilinearDet3_eq, Pseudorep.trilinearDet3_eq, T.trace_mul_comm z y]
  ring

/-- Diagonal specialization $S_3(T)(x, x, x) = T(x)^3 - 3 T(x) T(x^2) + 2 T(x^3)$. -/
theorem Pseudorep.trilinearDet3_diag {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x : A) :
    T.trilinearDet3 x x x =
      T.trace x ^ 3 - 3 * T.trace x * T.trace (x * x) + 2 * T.trace (x * x * x) := by
  rw [Pseudorep.trilinearDet3_eq]
  ring

end PseudorepAPI

section DimOne

/-- Dimension-$1$ specialization of a central trace functional: formal dimension $1$ and
identically vanishing quadratic pairing $\Lambda_2(T)(x, y) = 0$
(Bellaiche--Chenevier, Section 1.2.1). -/
structure IsDimOnePseudorep {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) : Prop where
  /-- Formal dimension equals $1$. -/
  dim_eq_one : T.dim = 1
  /-- Multiplicative trace identity $T(x)T(y) - T(xy) = 0$. -/
  bilinearDet2_eq_zero : ∀ x y : A, T.bilinearDet2 x y = 0

theorem IsDimOnePseudorep.trace_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} (hT : IsDimOnePseudorep T) :
    T.trace 1 = 1 := by
  rw [T.trace_one, hT.dim_eq_one, Nat.cast_one]

theorem IsDimOnePseudorep.trace_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} (hT : IsDimOnePseudorep T) (x y : A) :
    T.trace (x * y) = T.trace x * T.trace y := by
  have h := hT.bilinearDet2_eq_zero x y
  rw [Pseudorep.bilinearDet2_apply, sub_eq_zero] at h
  exact h.symm

/-- Every dimension-$1$ pseudorepresentation has vanishing trilinear determinant $S_3(T) = 0$. -/
theorem IsDimOnePseudorep.trilinearDet3_eq_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} (hT : IsDimOnePseudorep T) (x y z : A) :
    T.trilinearDet3 x y z = 0 := by
  rw [Pseudorep.trilinearDet3_eq]
  rw [hT.trace_mul (x * y) z, hT.trace_mul (x * z) y, hT.trace_mul x y]
  rw [hT.trace_mul x z, hT.trace_mul y z]
  ring

/-- Every $R$-algebra homomorphism $\chi : A \to_R R$ yields a dimension-$1$
pseudorepresentation. -/
theorem isDimOnePseudorep_ofAlgHom {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (χ : A →ₐ[R] R) :
    IsDimOnePseudorep (Pseudorep.ofAlgHom χ) where
  dim_eq_one := rfl
  bilinearDet2_eq_zero x y := by
    rw [Pseudorep.bilinearDet2_apply]
    simp only [Pseudorep.ofAlgHom_trace_apply, map_mul, sub_self]

/-- The $R$-algebra homomorphism $A \to_R R$ canonically reconstructed from a dimension-$1$
pseudorepresentation. -/
@[expose] def IsDimOnePseudorep.toAlgHom {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} (hT : IsDimOnePseudorep T) : A →ₐ[R] R where
  toFun := T.trace
  map_one' := hT.trace_one
  map_mul' := hT.trace_mul
  map_zero' := map_zero T.trace
  map_add' := map_add T.trace
  commutes' r := by
    rw [T.trace_algebraMap, hT.dim_eq_one, Nat.cast_one, mul_one, Algebra.algebraMap_self_apply]

@[scoped simp]
theorem IsDimOnePseudorep.toAlgHom_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} (hT : IsDimOnePseudorep T) (x : A) :
    hT.toAlgHom x = T.trace x :=
  rfl

theorem IsDimOnePseudorep.ofAlgHom_toAlgHom {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} (hT : IsDimOnePseudorep T) :
    Pseudorep.ofAlgHom hT.toAlgHom = T := by
  apply Pseudorep.ext
  · rfl
  · exact hT.dim_eq_one.symm

theorem toAlgHom_isDimOnePseudorep_ofAlgHom {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (χ : A →ₐ[R] R) :
    (isDimOnePseudorep_ofAlgHom χ).toAlgHom = χ := by
  ext x
  rfl

/-- Canonical bijection between dimension-$1$ pseudorepresentations on $A$ and $R$-algebra
homomorphisms $A \to_R R$. -/
@[expose] def dimOnePseudorepEquivAlgHom (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    {T : Pseudorep R A // IsDimOnePseudorep T} ≃ (A →ₐ[R] R) where
  toFun T := T.2.toAlgHom
  invFun χ := ⟨Pseudorep.ofAlgHom χ, isDimOnePseudorep_ofAlgHom χ⟩
  left_inv T := Subtype.ext T.2.ofAlgHom_toAlgHom
  right_inv χ := toAlgHom_isDimOnePseudorep_ofAlgHom χ

end DimOne

section BaseChange

/-- Canonical $R$-algebra character $R[G] \to_R R$ attached to a group character
$\chi : G \to R^\times$. -/
@[expose] noncomputable def unitCharAlgHom {R G : Type*} [CommRing R] [Monoid G]
    (χ : G →* Rˣ) : MonoidAlgebra R G →ₐ[R] R :=
  MonoidAlgebra.lift R R G ((Units.coeHom R).comp χ)

@[scoped simp]
theorem unitCharAlgHom_single_one {R G : Type*} [CommRing R] [Monoid G]
    (χ : G →* Rˣ) (g : G) :
    unitCharAlgHom χ (MonoidAlgebra.single g 1) = ((χ g : Rˣ) : R) := by
  unfold unitCharAlgHom
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

/-- Scalar extension of an $R$-linear functional on `MonoidAlgebra R G` along a ring homomorphism
$f : R \to S$ to an $S$-linear functional on `MonoidAlgebra S G`. -/
@[expose] noncomputable def monoidAlgebraBaseChangeLinear {R S G : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (L : MonoidAlgebra R G →ₗ[R] R) :
    MonoidAlgebra S G →ₗ[S] S :=
  (Finsupp.lsum S fun g : G => LinearMap.mulRight S (f (L (MonoidAlgebra.single g 1)))).comp
    (MonoidAlgebra.coeffLinearEquiv S).toLinearMap

@[scoped simp]
theorem monoidAlgebraBaseChangeLinear_single {R S G : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (L : MonoidAlgebra R G →ₗ[R] R) (g : G) (s : S) :
    monoidAlgebraBaseChangeLinear f L (MonoidAlgebra.single g s) =
      s * f (L (MonoidAlgebra.single g 1)) := by
  unfold monoidAlgebraBaseChangeLinear
  change (Finsupp.lsum S fun h : G => LinearMap.mulRight S (f (L (MonoidAlgebra.single h 1))))
    (Finsupp.single g s) = _
  rw [Finsupp.lsum_single]
  rfl

/-- Base change of a pseudorepresentation on `MonoidAlgebra R G` along a ring homomorphism
$f : R \to S$ (Bellaiche--Chenevier, Section 1.2.1). -/
@[expose]
noncomputable def Pseudorep.baseChange {R S G : Type*} [CommRing R] [CommRing S] [Monoid G]
    (f : R →+* S) (T : Pseudorep R (MonoidAlgebra R G)) :
    Pseudorep S (MonoidAlgebra S G) where
  trace := monoidAlgebraBaseChangeLinear f T.trace
  dim := T.dim
  trace_one := by
    rw [MonoidAlgebra.one_def, monoidAlgebraBaseChangeLinear_single, one_mul]
    rw [← MonoidAlgebra.one_def, T.trace_one, map_natCast]
  trace_mul_comm x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero =>
      rw [zero_mul, mul_zero, map_zero]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [add_mul, mul_add, map_add, map_add, hx₁, hx₂]
    | single g s =>
      induction y using MonoidAlgebra.induction_linear with
      | zero =>
        rw [mul_zero, zero_mul, map_zero]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [mul_add, add_mul, map_add, map_add, hy₁, hy₂]
      | single h t =>
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
        rw [monoidAlgebraBaseChangeLinear_single, monoidAlgebraBaseChangeLinear_single]
        have hcomm : T.trace (MonoidAlgebra.single (g * h) 1) =
            T.trace (MonoidAlgebra.single (h * g) 1) := by
          have hmul1 : (MonoidAlgebra.single (g * h) (1 : R)) =
              MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1 := by
            rw [MonoidAlgebra.single_mul_single, one_mul]
          have hmul2 : (MonoidAlgebra.single (h * g) (1 : R)) =
              MonoidAlgebra.single h 1 * MonoidAlgebra.single g 1 := by
            rw [MonoidAlgebra.single_mul_single, one_mul]
          rw [hmul1, hmul2, T.trace_mul_comm]
        rw [hcomm, mul_comm s t]

@[scoped simp]
theorem Pseudorep.baseChange_dim {R S G : Type*} [CommRing R] [CommRing S] [Monoid G]
    (f : R →+* S) (T : Pseudorep R (MonoidAlgebra R G)) :
    (T.baseChange f).dim = T.dim :=
  rfl

@[scoped simp]
theorem Pseudorep.baseChange_trace_single {R S G : Type*} [CommRing R] [CommRing S] [Monoid G]
    (f : R →+* S) (T : Pseudorep R (MonoidAlgebra R G)) (g : G) (s : S) :
    (T.baseChange f).trace (MonoidAlgebra.single g s) =
      s * f (T.trace (MonoidAlgebra.single g 1)) :=
  monoidAlgebraBaseChangeLinear_single f T.trace g s

/-- Compatibility of `Pseudorep.baseChange` with `MonoidAlgebra.mapRingHom G f`. -/
theorem Pseudorep.baseChange_trace_mapRingHom {R S G : Type*} [CommRing R] [CommRing S]
    [Monoid G] (f : R →+* S) (T : Pseudorep R (MonoidAlgebra R G)) (x : MonoidAlgebra R G) :
    (T.baseChange f).trace (MonoidAlgebra.mapRingHom G f x) = f (T.trace x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    simp only [map_zero]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, map_add, hx₁, hx₂, map_add, map_add]
  | single g r =>
    rw [MonoidAlgebra.mapRingHom_single, Pseudorep.baseChange_trace_single]
    have hsmul : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, smul_eq_mul, map_mul]

/-- Base change preserves `bilinearDet2` along `MonoidAlgebra.mapRingHom G f`. -/
theorem Pseudorep.baseChange_bilinearDet2_mapRingHom {R S G : Type*} [CommRing R] [CommRing S]
    [Monoid G] (f : R →+* S) (T : Pseudorep R (MonoidAlgebra R G))
    (x y : MonoidAlgebra R G) :
    (T.baseChange f).bilinearDet2
      (MonoidAlgebra.mapRingHom G f x) (MonoidAlgebra.mapRingHom G f y) =
        f (T.bilinearDet2 x y) := by
  rw [Pseudorep.bilinearDet2_apply, Pseudorep.bilinearDet2_apply]
  rw [← map_mul (MonoidAlgebra.mapRingHom G f) x y]
  rw [T.baseChange_trace_mapRingHom, T.baseChange_trace_mapRingHom, T.baseChange_trace_mapRingHom]
  rw [map_sub f, map_mul f]

/-- Base change preserves trace kernel membership along `MonoidAlgebra.mapRingHom G f`. -/
theorem Pseudorep.baseChange_mem_kerSubmodule {R S G : Type*} [CommRing R] [CommRing S]
    [Monoid G] (f : R →+* S) (T : Pseudorep R (MonoidAlgebra R G))
    {x : MonoidAlgebra R G} (hx : x ∈ T.kerSubmodule) :
    MonoidAlgebra.mapRingHom G f x ∈ (T.baseChange f).kerSubmodule := by
  rw [Pseudorep.mem_kerSubmodule]
  intro z
  induction z using MonoidAlgebra.induction_linear with
  | zero =>
    rw [mul_zero, map_zero]
  | add z₁ z₂ hz₁ hz₂ =>
    rw [mul_add, map_add, hz₁, hz₂, add_zero]
  | single g s =>
    have hsg : MonoidAlgebra.single g s =
        s • MonoidAlgebra.mapRingHom G f (MonoidAlgebra.single g 1) := by
      rw [MonoidAlgebra.mapRingHom_single, map_one, MonoidAlgebra.smul_single]
      rw [smul_eq_mul, mul_one]
    rw [hsg, mul_smul_comm, map_smul, ← map_mul (MonoidAlgebra.mapRingHom G f)]
    rw [T.baseChange_trace_mapRingHom, (T.mem_kerSubmodule x).mp hx (MonoidAlgebra.single g 1)]
    rw [map_zero, smul_zero]

/-- Base change commutes with `Pseudorep.addSum`. -/
theorem Pseudorep.baseChange_addSum {R S G : Type*} [CommRing R] [CommRing S] [Monoid G]
    (f : R →+* S) (T₁ T₂ : Pseudorep R (MonoidAlgebra R G)) :
    (T₁.addSum T₂).baseChange f = (T₁.baseChange f).addSum (T₂.baseChange f) := by
  apply Pseudorep.ext
  · apply LinearMap.ext
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, map_zero]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, hx₁, hx₂]
    | single g s =>
      simp only [Pseudorep.baseChange_trace_single, Pseudorep.addSum_trace_apply, map_add]
      ring
  · rfl

/-- Identity functoriality of `Pseudorep.baseChange`. -/
theorem Pseudorep.baseChange_id {R G : Type*} [CommRing R] [Monoid G]
    (T : Pseudorep R (MonoidAlgebra R G)) :
    T.baseChange (RingHom.id R) = T := by
  apply Pseudorep.ext
  · apply LinearMap.ext
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, map_zero]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, hx₁, hx₂]
    | single g r =>
      rw [Pseudorep.baseChange_trace_single, RingHom.id_apply]
      have hsmul : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : R) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, smul_eq_mul]
  · rfl

/-- Composition functoriality of `Pseudorep.baseChange`. -/
theorem Pseudorep.baseChange_comp {R S S' G : Type*} [CommRing R] [CommRing S] [CommRing S']
    [Monoid G] (f : R →+* S) (g : S →+* S') (T : Pseudorep R (MonoidAlgebra R G)) :
    (T.baseChange f).baseChange g = T.baseChange (g.comp f) := by
  apply Pseudorep.ext
  · apply LinearMap.ext
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, map_zero]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, hx₁, hx₂]
    | single m s' =>
      simp only [Pseudorep.baseChange_trace_single, one_mul, RingHom.comp_apply]
  · rfl

end BaseChange

section FaithfulQuotient

/-- Two-sided ring congruence on $A$ cut out by the trace kernel $\ker(T)$:
$x \equiv y \pmod{\ker(T)} \iff x - y \in \ker(T)$
(Bellaiche--Chenevier, Lemma 1.2.3). -/
@[expose] def Pseudorep.kerRingCon {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) : RingCon A where
  r x y := x - y ∈ T.kerSubmodule
  iseqv :=
    { refl := fun x => by
        rw [sub_self]
        exact T.kerSubmodule.zero_mem
      symm := fun {x y} h => by
        have hneg := T.kerSubmodule.neg_mem h
        rwa [neg_sub] at hneg
      trans := fun {x y z} h₁ h₂ => by
        have hsum := T.kerSubmodule.add_mem h₁ h₂
        rwa [sub_add_sub_cancel] at hsum }
  add' {w x y z} h₁ h₂ := by
    have hsum := T.kerSubmodule.add_mem h₁ h₂
    have heq : (w + y) - (x + z) = (w - x) + (y - z) := by abel
    rwa [heq]
  mul' {w x y z} h₁ h₂ := by
    have hm₁ := T.mul_right_mem_ker h₁ y
    have hm₂ := T.mul_left_mem_ker h₂ x
    have hsum := T.kerSubmodule.add_mem hm₁ hm₂
    have heq : w * y - x * z = (w - x) * y + x * (y - z) := by
      rw [sub_mul, mul_sub]
      abel
    rwa [heq]

@[scoped simp]
theorem Pseudorep.kerRingCon_rel {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x y : A) :
    T.kerRingCon x y ↔ x - y ∈ T.kerSubmodule :=
  Iff.rfl

/-- The faithful quotient $R$-algebra $A / \ker(T)$ of a central trace functional $T$. -/
abbrev Pseudorep.KerQuotient {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) : Type _ :=
  T.kerRingCon.Quotient

/-- Surjective canonical $R$-algebra projection $\pi_T : A \to_R A / \ker(T)$. -/
@[expose] def Pseudorep.kerQuotientMk {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) : A →ₐ[R] T.KerQuotient :=
  T.kerRingCon.mkₐ (α := R)

theorem Pseudorep.kerQuotientMk_surjective {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) :
    Function.Surjective T.kerQuotientMk :=
  RingCon.mkₐ_surjective T.kerRingCon

/-- An element $x \in A$ maps to $0$ in $A / \ker(T)$ if and only if $x \in \ker(T)$. -/
@[scoped simp]
theorem Pseudorep.kerQuotientMk_eq_zero_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x : A) :
    T.kerQuotientMk x = 0 ↔ x ∈ T.kerSubmodule := by
  change (x : T.kerRingCon.Quotient) = ((0 : A) : T.kerRingCon.Quotient) ↔ _
  rw [RingCon.eq, Pseudorep.kerRingCon_rel, sub_zero]

/-- Descent of the $R$-linear trace map $T : A \to R$ to the quotient $A / \ker(T)$. -/
@[expose] def Pseudorep.quotientTraceLinear {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) : T.KerQuotient →ₗ[R] R where
  toFun := Quotient.lift T.trace fun x y (hxy : x - y ∈ T.kerSubmodule) => by
    have hz := T.trace_eq_zero_of_mem_ker hxy
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  map_add' xbar ybar := Quotient.inductionOn₂' xbar ybar fun x y => map_add T.trace x y
  map_smul' r xbar := Quotient.inductionOn' xbar fun x => map_smul T.trace r x

/-- Descended central trace functional $\overline{T}$ on the quotient algebra $A / \ker(T)$. -/
@[expose] def Pseudorep.quotientPseudorep {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) : Pseudorep R T.KerQuotient where
  trace := T.quotientTraceLinear
  dim := T.dim
  trace_one := T.trace_one
  trace_mul_comm xbar ybar := Quotient.inductionOn₂' xbar ybar fun x y => T.trace_mul_comm x y

@[scoped simp]
theorem Pseudorep.quotientPseudorep_trace_mk {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x : A) :
    T.quotientPseudorep.trace (T.kerQuotientMk x) = T.trace x :=
  rfl

@[scoped simp]
theorem Pseudorep.quotientPseudorep_dim {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) :
    T.quotientPseudorep.dim = T.dim :=
  rfl

/-- Faithfulness of the descended trace $\overline{T}$ on $A / \ker(T)$: if
$\overline{T}(\bar{x}\bar{y}) = 0$ for all $\bar{y} \in A / \ker(T)$, then $\bar{x} = 0$. -/
theorem Pseudorep.quotientPseudorep_faithful {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (xbar : T.KerQuotient)
    (horth : ∀ ybar : T.KerQuotient, T.quotientPseudorep.trace (xbar * ybar) = 0) :
    xbar = 0 := by
  rcases T.kerQuotientMk_surjective xbar with ⟨x, rfl⟩
  rw [T.kerQuotientMk_eq_zero_iff, Pseudorep.mem_kerSubmodule]
  intro y
  have hy := horth (T.kerQuotientMk y)
  rw [← map_mul T.kerQuotientMk x y, T.quotientPseudorep_trace_mk] at hy
  exact hy

/-- The trace kernel of the descended pseudorepresentation $\overline{T}$ on $A / \ker(T)$ is
trivial ($\ker(\overline{T}) = \bot$). -/
theorem Pseudorep.quotientPseudorep_kerSubmodule_eq_bot
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (T : Pseudorep R A) :
    T.quotientPseudorep.kerSubmodule = ⊥ := by
  rw [eq_bot_iff]
  intro xbar hxbar
  rw [Submodule.mem_bot]
  exact T.quotientPseudorep_faithful xbar ((T.quotientPseudorep.mem_kerSubmodule xbar).mp hxbar)

end FaithfulQuotient

section QuotientAndDimOneWitnesses

/-- Non-vacuity witness 1 for `IsDimOnePseudorep`: augmentation character on
`MonoidAlgebra ℤ (Multiplicative (ZMod 3))`. -/
private theorem witness_isDimOnePseudorep_augmentation_int :
    ∃ T : Pseudorep ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 3))),
      IsDimOnePseudorep T ∧
        T.trace (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) 1) = 1 := by
  let χ : MonoidAlgebra ℤ (Multiplicative (ZMod 3)) →ₐ[ℤ] ℤ :=
    unitCharAlgHom (1 : Multiplicative (ZMod 3) →* ℤˣ)
  refine ⟨Pseudorep.ofAlgHom χ, isDimOnePseudorep_ofAlgHom χ, ?_⟩
  rw [Pseudorep.ofAlgHom_trace_apply, unitCharAlgHom_single_one, MonoidHom.one_apply, Units.val_one]

/-- Quadratic sign character on `Multiplicative (ZMod 2)` with values in `(ZMod 5)ˣ` sending the
non-trivial element to $-1 = 4 \in (\mathrm{ZMod}\;5)^\times$. -/
@[expose] def modTwoSignCharMod5 : Multiplicative (ZMod 2) →* (ZMod 5)ˣ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := by
    change (if (0 : ZMod 2) = 0 then (1 : (ZMod 5)ˣ) else -1) = 1
    simp
  map_mul' g h := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective h
    change (if a + b = 0 then (1 : (ZMod 5)ˣ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1)
    fin_cases a <;> fin_cases b <;> rfl

/-- Evaluation of `modTwoSignCharMod5` at the nontrivial element of `Multiplicative (ZMod 2)`. -/
@[simp]
theorem modTwoSignCharMod5_ofAdd_one :
    modTwoSignCharMod5 (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
  simp [modTwoSignCharMod5]

/-- Non-vacuity witness 2 for `IsDimOnePseudorep`: non-trivial quadratic character on
`Multiplicative (ZMod 2)` over `ZMod 5` and its faithful quotient non-triviality. -/
private theorem witness_isDimOnePseudorep_sign_zmod5 :
    let T := Pseudorep.ofAlgHom (unitCharAlgHom modTwoSignCharMod5)
    IsDimOnePseudorep T ∧
      T.trace (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1) = (-1 : ZMod 5) ∧
      (-1 : ZMod 5) ≠ 1 ∧
      T.kerQuotientMk 1 ≠ 0 := by
  dsimp only
  let T := Pseudorep.ofAlgHom (unitCharAlgHom modTwoSignCharMod5)
  refine ⟨isDimOnePseudorep_ofAlgHom _, ?_, ?_, ?_⟩
  · rw [Pseudorep.ofAlgHom_trace_apply, unitCharAlgHom_single_one]
    simp [modTwoSignCharMod5]
  · intro h
    exact absurd (congrArg ZMod.val h) (by change 4 ≠ 1; omega)
  · intro h1
    have hmem := (T.kerQuotientMk_eq_zero_iff 1).mp h1
    have htr := T.trace_eq_zero_of_mem_ker hmem
    rw [(isDimOnePseudorep_ofAlgHom (unitCharAlgHom modTwoSignCharMod5)).trace_one] at htr
    exact absurd (congrArg ZMod.val htr) (by change 1 ≠ 0; omega)

end QuotientAndDimOneWitnesses

end PaperLib.NumberTheory.BellaicheChenevier
