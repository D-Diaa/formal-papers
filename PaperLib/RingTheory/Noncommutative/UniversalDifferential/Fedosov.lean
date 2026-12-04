/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.NoncommutativeGeometry.UniversalDifferential.DGAlgebra

import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Homology.DG.Algebra.KoszulTwist
import TauCeti.Algebra.Homology.DG.Algebra.Parity
import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.RingTheory.GradedAlgebra.Coarsen

/-!
# The Cuntz–Quillen Fedosov Product and Even-Form Deformation Algebras

This module develops the Koszul parity involution and Cuntz–Quillen's **Fedosov product** on any
internally `ℤ`-graded differential graded `k`-algebra `(Ω, d)` and specializes it to universal
differential forms `⨁ n, UniversalForms k A n`, unconditionally under standard Lean axioms:

- **Koszul parity and Fedosov product (`PaperLib.RingTheory.Noncommutative.koszulParity`,
  `PaperLib.RingTheory.Noncommutative.fedosovMul`)**: `koszulParity 𝒜` scales `𝒜 p` by
  `(-1) ^ p`, acts involutively and multiplicatively on `Ω`, fixes `1` and `algebraMap k Ω`, and
  anticommutes with `d` (`PaperLib.RingTheory.Noncommutative.IsDGAlgebra.koszulParity_map`). The
  **Cuntz–Quillen Fedosov product**
  `fedosovMul 𝒜 d x y = x * y - d (koszulParity 𝒜 x) * d y = x * y + koszulParity 𝒜 (d x) * d y`
  acts on `x ∈ 𝒜 p` as `x * y - p.negOnePow • (d x * d y)`.
- **Fedosov algebra, parity grading, derivation law, and functoriality
  (`PaperLib.RingTheory.Noncommutative.Fedosov`)**: for `hΩ : IsDGAlgebra 𝒜 d`, `Fedosov hΩ`
  (`Fedosov.of hΩ : Ω ≃ₗ[k] Fedosov hΩ`) carries associative unital `Ring` and `Algebra k`
  structures agreeing with `Ω` on `d`-cycles. `koszulParity 𝒜` induces an involutive automorphism
  `Fedosov.parityAlgEquiv`, `Fedosov.paritySubmodule` makes `Fedosov hΩ` a `ZMod 2`-`GradedAlgebra`,
  and its even piece forms `Fedosov.evenSubalgebra` with product `x * y - d x * d y`. Moreover, `d`
  satisfies `d (fedosovMul 𝒜 d x y) = d (x * y) = fedosovMul 𝒜 d (d x) y + fedosovMul 𝒜 d
  (koszulParity 𝒜 x) (d y)`, cycles and boundaries share identical products in `Ω` and `Fedosov hΩ`,
  and `DGAlgHom` induces functorial `AlgHom`s on `Fedosov` and `Fedosov.evenSubalgebra`.
- **Fedosov curvature and separation**: on `⨁ n, UniversalForms k A n`, `ι k A` lands in
  `Fedosov.evenSubalgebra` and satisfies `ι(ab) - ι(a) ∘_F ι(b) = d(ι(a)) * d(ι(b)) = 1 da db`,
  while finite products of exact one-forms coincide in Fedosov and Connes algebras. Over any
  nontrivial commutative ring `k` (including characteristic `2`), `ι_k(1) ∘_F ι_k(1) ≠ ι_k(1 * 1)`
  and `Fedosov.evenSubalgebra (isDGAlgebra k (Polynomial k))` is noncommutative.

## Main definitions

- `PaperLib.RingTheory.Noncommutative.koszulParity`,
  `PaperLib.RingTheory.Noncommutative.fedosovMul`: Koszul parity involution and Fedosov product.
- `PaperLib.RingTheory.Noncommutative.Fedosov`,
  `PaperLib.RingTheory.Noncommutative.Fedosov.of`,
  `PaperLib.RingTheory.Noncommutative.Fedosov.parityAlgEquiv`: Fedosov `k`-algebra carrier,
  canonical `k`-linear identification with `Ω`, and parity `k`-algebra automorphism.
- `PaperLib.RingTheory.Noncommutative.Fedosov.paritySubmodule`,
  `PaperLib.RingTheory.Noncommutative.Fedosov.instGradedAlgebraParitySubmodule`,
  `PaperLib.RingTheory.Noncommutative.Fedosov.evenSubalgebra`: `ZMod 2` parity grading and
  associative unital even subalgebra.
- `PaperLib.RingTheory.Noncommutative.Fedosov.differential`: transported differential on
  `Fedosov hΩ`.
- `PaperLib.RingTheory.Noncommutative.IsDGAlgebra.cyclesFedosovAlgHom`,
  `PaperLib.RingTheory.Noncommutative.DGAlgHom.toFedosovAlgHom`,
  `PaperLib.RingTheory.Noncommutative.DGAlgHom.toEvenFedosovAlgHom`: cycle subalgebra inclusion
  and functorial `AlgHom`s.

## Main results

- `PaperLib.RingTheory.Noncommutative.IsDGAlgebra.fedosovMul_assoc`,
  `PaperLib.RingTheory.Noncommutative.IsDGAlgebra.map_fedosovMul`,
  `PaperLib.RingTheory.Noncommutative.IsDGAlgebra.map_fedosovMul_eq_add`,
  `PaperLib.RingTheory.Noncommutative.Fedosov.differential_mul`: associativity of the Fedosov
  product and twisted graded derivation law.
- `PaperLib.RingTheory.Noncommutative.IsDGAlgebra.fedosovMul_mem_range_of_left`,
  `PaperLib.RingTheory.Noncommutative.IsDGAlgebra.fedosovMul_mem_range_of_right`,
  `PaperLib.RingTheory.Noncommutative.IsDGAlgebra.cyclesFedosovAlgHom_injective`: agreement of
  cycle and boundary multiplication with `Ω`.
- `PaperLib.RingTheory.Noncommutative.UniversalForms.ι_mul_sub_fedosovMul`,
  `PaperLib.RingTheory.Noncommutative.UniversalForms.differential_ι_mul_differential_ι`,
  `PaperLib.RingTheory.Noncommutative.UniversalForms.list_prod_of_differential_ι`: curvature
  identity and exact one-form words.
- `PaperLib.RingTheory.Noncommutative.UniversalForms.fedosovMul_ι_one_ne_ι_mul`,
  `PaperLib.RingTheory.Noncommutative.UniversalForms.fedosovMul_ι_one_X_ne_fedosovMul_ι_X_one`,
  `PaperLib.RingTheory.Noncommutative.UniversalForms.not_mul_comm_evenSubalgebra_polynomial`:
  nontrivial separation and characteristic-free noncommutativity results.

## References

- J. Cuntz and D. Quillen, *Algebra extensions and nonsingularity*, Journal of the American
  Mathematical Society **8** (1995), no. 2, 251–289, §1.
- A. Connes, *Noncommutative Geometry* (1994), Academic Press, San Diego, CA, Ch. III, §1,
  ISBN 978-0-12-185860-5.
- J.-L. Loday, *Cyclic Homology*, 2nd ed., Grundlehren der mathematischen Wissenschaften,
  vol. 301, Springer-Verlag, Berlin, 1998.
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics, vol. 155, Springer-Verlag,
  New York, 1995, ISBN 0-387-94370-6.
- B. Keller, *Introduction to A-infinity algebras and modules*, Homology, Homotopy and
  Applications **3** (2001), no. 1, 1–35, §3.1.

## Tags

Fedosov product, differential graded algebra, Koszul parity, universal differential forms,
Cuntz–Quillen
-/

public section

open TauCeti
open scoped DirectSum

namespace PaperLib.RingTheory.Noncommutative

universe uk uΩ uΩ' uΩ'' uA

/-! ### Koszul parity involution on internally `ℤ`-graded modules and algebras -/

section KoszulParityModule

variable {k : Type uk} {Ω : Type uΩ} [Ring k] [AddCommGroup Ω] [Module k Ω]

/-- The **Koszul parity involution** `σ_Ω : Ω →ₗ[k] Ω` on an internally `ℤ`-graded `k`-module,
acting on each homogeneous piece `𝒜 p` (`p : ℤ`) by multiplication by `(-1) ^ p`. -/
noncomputable def koszulParity (𝒜 : ℤ → Submodule k Ω) [DirectSum.Decomposition 𝒜] : Ω →ₗ[k] Ω :=
  (InternalGrading.ofDecomposition 𝒜).koszulTwist 1

/-- Definitional unfolding of `koszulParity 𝒜` as the unit Koszul twist of `𝒜`. -/
theorem koszulParity_def (𝒜 : ℤ → Submodule k Ω) [DirectSum.Decomposition 𝒜] :
    koszulParity 𝒜 = (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 := (rfl)

/-- Composition of `koszulParity 𝒜` with itself is the identity linear map. -/
@[simp]
theorem koszulParity_comp_self (𝒜 : ℤ → Submodule k Ω) [DirectSum.Decomposition 𝒜] :
    koszulParity 𝒜 ∘ₗ koszulParity 𝒜 = LinearMap.id := by
  rw [koszulParity_def, InternalGrading.koszulTwist_comp_self]

/-- Pointwise involution law `σ_Ω(σ_Ω(x)) = x` for the Koszul parity involution. -/
@[simp, grind =]
theorem koszulParity_koszulParity (𝒜 : ℤ → Submodule k Ω) [DirectSum.Decomposition 𝒜] (x : Ω) :
    koszulParity 𝒜 (koszulParity 𝒜 x) = x := by
  rw [koszulParity_def, InternalGrading.koszulTwist_koszulTwist]

variable {𝒜 : ℤ → Submodule k Ω} [DirectSum.Decomposition 𝒜]

/-- On a homogeneous element of degree `p : ℤ`, `koszulParity 𝒜` acts by `p.negOnePow • x`. -/
theorem koszulParity_of_mem {p : ℤ} {x : Ω} (hx : x ∈ 𝒜 p) :
    koszulParity 𝒜 x = p.negOnePow • x := by
  rw [koszulParity_def, InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 hx 1, one_mul,
    Units.smul_def, Int.cast_smul_eq_zsmul]

/-- On a coerced homogeneous element `x : 𝒜 p`, `koszulParity 𝒜` scales by `p.negOnePow`. -/
@[simp, grind =]
theorem koszulParity_coe {p : ℤ} (x : 𝒜 p) :
    koszulParity 𝒜 (x : Ω) = p.negOnePow • (x : Ω) :=
  koszulParity_of_mem x.2

/-- Elements of degree zero are fixed by `koszulParity 𝒜`. -/
theorem koszulParity_of_mem_zero {x : Ω} (hx : x ∈ 𝒜 0) : koszulParity 𝒜 x = x := by
  rw [koszulParity_of_mem hx, Int.negOnePow_zero, one_smul]

/-- On an element of even integer degree `2 * m`, `koszulParity 𝒜` acts as the identity. -/
theorem koszulParity_of_mem_even {m : ℤ} {x : Ω} (hx : x ∈ 𝒜 (2 * m)) : koszulParity 𝒜 x = x := by
  rw [koszulParity_of_mem hx, Int.negOnePow_two_mul, one_smul]

/-- On an element of odd integer degree `2 * m + 1`, `koszulParity 𝒜` acts as negation. -/
theorem koszulParity_of_mem_odd {m : ℤ} {x : Ω} (hx : x ∈ 𝒜 (2 * m + 1)) :
    koszulParity 𝒜 x = -x := by
  rw [koszulParity_of_mem hx, Int.negOnePow_two_mul_add_one, Units.neg_smul, one_smul]

/-- `koszulParity 𝒜` preserves each integer homogeneous piece `𝒜 p`. -/
theorem koszulParity_mem {p : ℤ} {x : Ω} (hx : x ∈ 𝒜 p) : koszulParity 𝒜 x ∈ 𝒜 p :=
  koszulParity_def 𝒜 ▸ InternalGrading.koszulTwist_mem_ofDecomposition 𝒜 hx 1

variable (𝒜) in
/-- The degree-`p` component of `koszulParity 𝒜 x` is `p.negOnePow` times that of `x`. -/
@[simp]
theorem decompose_koszulParity (x : Ω) (p : ℤ) :
    (DirectSum.decompose 𝒜 (koszulParity 𝒜 x) p : Ω) =
      p.negOnePow • (DirectSum.decompose 𝒜 x p : Ω) := by
  have hhom : LinearMap.IsHomogeneous (koszulParity 𝒜) 𝒜 𝒜 0 :=
    LinearMap.isHomogeneous_def.2 fun _ _ hy ↦ by simpa only [add_zero] using koszulParity_mem hy
  have hdec := hhom.map_decompose p x
  rw [add_zero, koszulParity_of_mem (DirectSum.decompose 𝒜 x p).2] at hdec
  exact hdec.symm

/-- On a parity-`i` element (`i : ZMod 2`), `koszulParity 𝒜` acts by `((-1 : ℤˣ) ^ i) • x`. -/
theorem koszulParity_of_mem_parityGrading {i : ZMod 2} {x : Ω} (hx : x ∈ parityGrading 𝒜 i) :
    koszulParity 𝒜 x = ((-1 : ℤˣ) ^ i) • x := by
  refine coarsenGrading_induction (motive := fun y ↦ koszulParity 𝒜 y = ((-1 : ℤˣ) ^ i) • y) hx
    (fun p hp y hy ↦ ?_) (by simp) fun y z hy hz ↦ by rw [map_add, hy, hz, smul_add]
  rw [koszulParity_of_mem hy, ← hp, Int.coe_castAddHom, uzpow_intCast_eq_negOnePow]

/-- On `parityGrading 𝒜 0`, `koszulParity 𝒜` acts as the identity. -/
theorem koszulParity_of_mem_parityGrading_zero {x : Ω} (hx : x ∈ parityGrading 𝒜 0) :
    koszulParity 𝒜 x = x := by
  simpa using koszulParity_of_mem_parityGrading hx

/-- On `parityGrading 𝒜 1`, `koszulParity 𝒜` acts as negation. -/
theorem koszulParity_of_mem_parityGrading_one {x : Ω} (hx : x ∈ parityGrading 𝒜 1) :
    koszulParity 𝒜 x = -x := by
  simpa using koszulParity_of_mem_parityGrading hx

/-- `koszulParity 𝒜` preserves each parity submodule `parityGrading 𝒜 i`. -/
theorem koszulParity_mem_parityGrading {i : ZMod 2} {x : Ω} (hx : x ∈ parityGrading 𝒜 i) :
    koszulParity 𝒜 x ∈ parityGrading 𝒜 i := by
  rw [koszulParity_of_mem_parityGrading hx, Units.smul_def, ← Int.cast_smul_eq_zsmul k]
  exact Submodule.smul_mem _ _ hx

/-- When `2` is invertible in `k`, `parityGrading 𝒜 0` coincides with `{x | koszulParity 𝒜 x = x}`.
-/
theorem mem_parityGrading_zero_iff_koszulParity_eq_self [Invertible (2 : k)] {x : Ω} :
    x ∈ parityGrading 𝒜 0 ↔ koszulParity 𝒜 x = x := by
  refine ⟨koszulParity_of_mem_parityGrading_zero, fun hx ↦
    (mem_coarsenGrading_iff 𝒜 (Int.castAddHom (ZMod 2))).2 fun p hp ↦ ?_⟩
  have hp1 := ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (p : ZMod 2)).resolve_left hp
  have hneg : p.negOnePow = -1 := by rw [← uzpow_intCast_eq_negOnePow, hp1]; simp
  have hcomp := decompose_koszulParity 𝒜 x p
  rw [hx, hneg, Units.neg_smul, one_smul] at hcomp
  have htwo : (2 : k) • (DirectSum.decompose 𝒜 x p : Ω) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hcomp
  simpa using congrArg ((⅟(2 : k)) • ·) htwo

/-- When `2` is invertible in `k`, `parityGrading 𝒜 1` coincides with `{x | koszulParity 𝒜 x = -x}`.
-/
theorem mem_parityGrading_one_iff_koszulParity_eq_neg [Invertible (2 : k)] {x : Ω} :
    x ∈ parityGrading 𝒜 1 ↔ koszulParity 𝒜 x = -x := by
  refine ⟨koszulParity_of_mem_parityGrading_one, fun hx ↦
    (mem_coarsenGrading_iff 𝒜 (Int.castAddHom (ZMod 2))).2 fun p hp ↦ ?_⟩
  have hp0 := ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (p : ZMod 2)).resolve_right hp
  have hpos : p.negOnePow = 1 := by rw [← uzpow_intCast_eq_negOnePow, hp0]; simp
  have hcomp := decompose_koszulParity 𝒜 x p
  rw [hx, DirectSum.decompose_neg, DFinsupp.neg_apply, Submodule.coe_neg, hpos, one_smul] at hcomp
  have htwo : (2 : k) • (DirectSum.decompose 𝒜 x p : Ω) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hcomp.symm
  simpa using congrArg ((⅟(2 : k)) • ·) htwo

end KoszulParityModule

section KoszulParityAlgebra

/-- `koszulParity 𝒜` is multiplicative for any internally `ℤ`-graded multiplication on `Ω`. -/
@[simp] theorem koszulParity_mul {k : Type uk} {Ω : Type uΩ} [Ring k] [NonUnitalNonAssocRing Ω]
    [Module k Ω] (𝒜 : ℤ → Submodule k Ω) [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
    (x y : Ω) : koszulParity 𝒜 (x * y) = koszulParity 𝒜 x * koszulParity 𝒜 y := by
  rw [koszulParity_def, InternalGrading.koszulTwist_ofDecomposition_mul]

/-- `koszulParity 𝒜` fixes `1` when `1 ∈ 𝒜 0`. -/
@[simp] theorem koszulParity_one {k : Type uk} {Ω : Type uΩ} [Ring k] [Ring Ω] [Module k Ω]
    (𝒜 : ℤ → Submodule k Ω) [SetLike.GradedOne 𝒜] [DirectSum.Decomposition 𝒜] :
    koszulParity 𝒜 1 = 1 := by
  rw [koszulParity_def, InternalGrading.koszulTwist_ofDecomposition_one]

/-- `koszulParity 𝒜` fixes every scalar `algebraMap k Ω r` in a `ℤ`-graded `k`-algebra. -/
@[simp] theorem koszulParity_algebraMap {k : Type uk} {Ω : Type uΩ} [CommRing k] [Ring Ω]
    [Algebra k Ω] (𝒜 : ℤ → Submodule k Ω) [GradedAlgebra 𝒜] (r : k) :
    koszulParity 𝒜 (algebraMap k Ω r) = algebraMap k Ω r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, koszulParity_one]

section UnitalDGParity

variable {k : Type uk} {Ω : Type uΩ} [CommRing k] [Ring Ω] [Algebra k Ω]
  {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}

/-- In a differential graded algebra, `σ_Ω (d x) = -d (σ_Ω x)`. -/
theorem IsDGAlgebra.koszulParity_map (hΩ : IsDGAlgebra 𝒜 d) (x : Ω) :
    koszulParity 𝒜 (d x) = -d (koszulParity 𝒜 x) := by
  rw [koszulParity_def, hΩ.toIsNonUnitalDGAlgebra.koszulTwist_map]

/-- In a differential graded algebra, `d (σ_Ω x) = -σ_Ω (d x)`. -/
theorem IsDGAlgebra.map_koszulParity (hΩ : IsDGAlgebra 𝒜 d) (x : Ω) :
    d (koszulParity 𝒜 x) = -koszulParity 𝒜 (d x) := by
  rw [IsDGAlgebra.koszulParity_map hΩ, neg_neg]

/-- Global Koszul Leibniz rule `d (x * y) = d x * y + σ_Ω x * d y` in a DG algebra. -/
theorem IsDGAlgebra.leibniz_koszulParity (hΩ : IsDGAlgebra 𝒜 d) (x y : Ω) :
    d (x * y) = d x * y + koszulParity 𝒜 x * d y := by
  rw [koszulParity_def, hΩ.toIsNonUnitalDGAlgebra.leibniz_koszulTwist]

end UnitalDGParity

end KoszulParityAlgebra

/-! ### The Cuntz–Quillen Fedosov product and its algebraic laws -/

section FedosovMul

variable {k : Type uk} {Ω : Type uΩ} [CommRing k] [NonUnitalRing Ω] [Module k Ω]

section Bilinear

variable (𝒜 : ℤ → Submodule k Ω) [DirectSum.Decomposition 𝒜] (d : Ω →ₗ[k] Ω)

/-- The **Cuntz–Quillen Fedosov product** `x ∘_F y = x * y - d (σ_Ω x) * d y` on an internally
`ℤ`-graded `k`-algebra `Ω` equipped with a `k`-linear endomorphism `d`. -/
noncomputable def fedosovMul (x y : Ω) : Ω :=
  x * y - d (koszulParity 𝒜 x) * d y

/-- Definitional unfolding of `fedosovMul 𝒜 d x y` as `x * y - d (koszulParity 𝒜 x) * d y`. -/
theorem fedosovMul_def (x y : Ω) : fedosovMul 𝒜 d x y = x * y - d (koszulParity 𝒜 x) * d y := (rfl)

/-- Left annihilation of `fedosovMul 𝒜 d` by `0`. -/
@[simp] theorem zero_fedosovMul (y : Ω) : fedosovMul 𝒜 d 0 y = 0 := by simp [fedosovMul_def]

/-- Right annihilation of `fedosovMul 𝒜 d` by `0`. -/
@[simp] theorem fedosovMul_zero (x : Ω) : fedosovMul 𝒜 d x 0 = 0 := by simp [fedosovMul_def]

/-- Right distributivity of `fedosovMul 𝒜 d` over addition. -/
theorem add_fedosovMul (x y z : Ω) :
    fedosovMul 𝒜 d (x + y) z = fedosovMul 𝒜 d x z + fedosovMul 𝒜 d y z := by
  simp only [fedosovMul_def, add_mul, map_add]; abel

/-- Left distributivity of `fedosovMul 𝒜 d` over addition. -/
theorem fedosovMul_add (x y z : Ω) :
    fedosovMul 𝒜 d x (y + z) = fedosovMul 𝒜 d x y + fedosovMul 𝒜 d x z := by
  simp only [fedosovMul_def, mul_add, map_add]; abel

/-- Negation in the left factor pulls out of `fedosovMul 𝒜 d`. -/
@[simp] theorem neg_fedosovMul (x y : Ω) : fedosovMul 𝒜 d (-x) y = -fedosovMul 𝒜 d x y := by
  simp only [fedosovMul_def, neg_mul, map_neg]; abel

/-- Negation in the right factor pulls out of `fedosovMul 𝒜 d`. -/
@[simp] theorem fedosovMul_neg (x y : Ω) : fedosovMul 𝒜 d x (-y) = -fedosovMul 𝒜 d x y := by
  simp only [fedosovMul_def, mul_neg, map_neg]; abel

/-- Right distributivity of `fedosovMul 𝒜 d` over subtraction. -/
theorem sub_fedosovMul (x y z : Ω) :
    fedosovMul 𝒜 d (x - y) z = fedosovMul 𝒜 d x z - fedosovMul 𝒜 d y z := by
  rw [sub_eq_add_neg, add_fedosovMul, neg_fedosovMul, ← sub_eq_add_neg]

/-- Left distributivity of `fedosovMul 𝒜 d` over subtraction. -/
theorem fedosovMul_sub (x y z : Ω) :
    fedosovMul 𝒜 d x (y - z) = fedosovMul 𝒜 d x y - fedosovMul 𝒜 d x z := by
  rw [sub_eq_add_neg, fedosovMul_add, fedosovMul_neg, ← sub_eq_add_neg]

/-- Scalar multiplication in the left factor pulls out of `fedosovMul 𝒜 d`. -/
@[simp] theorem smul_fedosovMul [IsScalarTower k Ω Ω] (r : k) (x y : Ω) :
    fedosovMul 𝒜 d (r • x) y = r • fedosovMul 𝒜 d x y := by
  rw [fedosovMul_def, fedosovMul_def, smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, smul_sub]

/-- Scalar multiplication in the right factor pulls out of `fedosovMul 𝒜 d`. -/
@[simp] theorem fedosovMul_smul [SMulCommClass k Ω Ω] (r : k) (x y : Ω) :
    fedosovMul 𝒜 d x (r • y) = r • fedosovMul 𝒜 d x y := by
  rw [fedosovMul_def, fedosovMul_def, mul_smul_comm, map_smul, mul_smul_comm, smul_sub]

end Bilinear

variable {𝒜 : ℤ → Submodule k Ω} [DirectSum.Decomposition 𝒜]

/-- On a homogeneous left factor `x ∈ 𝒜 p`, `x ∘_F y = x * y - p.negOnePow • (d x * d y)`. -/
theorem fedosovMul_of_mem (d : Ω →ₗ[k] Ω) {p : ℤ} {x : Ω} (hx : x ∈ 𝒜 p) (y : Ω) :
    fedosovMul 𝒜 d x y = x * y - p.negOnePow • (d x * d y) := by
  rcases Int.units_eq_one_or p.negOnePow with hp | hp
  · rw [fedosovMul_def, koszulParity_of_mem hx, hp, one_smul, one_smul]
  · rw [fedosovMul_def, koszulParity_of_mem hx, hp, Units.neg_smul, one_smul, map_neg, neg_mul,
      Units.neg_smul, one_smul]

/-- On a degree-zero left factor `x ∈ 𝒜 0`, `fedosovMul 𝒜 d x y = x * y - d x * d y`. -/
theorem fedosovMul_of_mem_zero (d : Ω →ₗ[k] Ω) {x : Ω} (hx : x ∈ 𝒜 0) (y : Ω) :
    fedosovMul 𝒜 d x y = x * y - d x * d y := by
  rw [fedosovMul_of_mem d hx, Int.negOnePow_zero, one_smul]

/-- On an even-degree left factor `x ∈ 𝒜 (2 * m)`, `fedosovMul 𝒜 d x y = x * y - d x * d y`. -/
theorem fedosovMul_of_even (d : Ω →ₗ[k] Ω) {m : ℤ} {x : Ω} (hx : x ∈ 𝒜 (2 * m)) (y : Ω) :
    fedosovMul 𝒜 d x y = x * y - d x * d y := by
  rw [fedosovMul_of_mem d hx, Int.negOnePow_two_mul, one_smul]

/-- On an odd-degree left factor `x ∈ 𝒜 (2 * m + 1)`, `fedosovMul 𝒜 d x y = x * y + d x * d y`. -/
theorem fedosovMul_of_odd (d : Ω →ₗ[k] Ω) {m : ℤ} {x : Ω} (hx : x ∈ 𝒜 (2 * m + 1)) (y : Ω) :
    fedosovMul 𝒜 d x y = x * y + d x * d y := by
  rw [fedosovMul_of_mem d hx, Int.negOnePow_two_mul_add_one, Units.neg_smul, one_smul,
    sub_neg_eq_add]

/-- On `x ∈ parityGrading 𝒜 i`, `x ∘_F y = x * y - ((-1 : ℤˣ) ^ i) • (d x * d y)`. -/
theorem fedosovMul_of_mem_parityGrading (d : Ω →ₗ[k] Ω) {i : ZMod 2} {x : Ω}
    (hx : x ∈ parityGrading 𝒜 i) (y : Ω) :
    fedosovMul 𝒜 d x y = x * y - ((-1 : ℤˣ) ^ i) • (d x * d y) := by
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ i) with hi | hi
  · rw [fedosovMul_def, koszulParity_of_mem_parityGrading hx, hi, one_smul, one_smul]
  · rw [fedosovMul_def, koszulParity_of_mem_parityGrading hx, hi, Units.neg_smul, one_smul,
      map_neg, neg_mul, Units.neg_smul, one_smul]

/-- On `x ∈ parityGrading 𝒜 0`, `fedosovMul 𝒜 d x y = x * y - d x * d y`. -/
theorem fedosovMul_of_mem_parityGrading_zero (d : Ω →ₗ[k] Ω) {x : Ω}
    (hx : x ∈ parityGrading 𝒜 0) (y : Ω) : fedosovMul 𝒜 d x y = x * y - d x * d y := by
  rw [fedosovMul_def, koszulParity_of_mem_parityGrading_zero hx]

/-- On `x ∈ parityGrading 𝒜 1`, `fedosovMul 𝒜 d x y = x * y + d x * d y`. -/
theorem fedosovMul_of_mem_parityGrading_one (d : Ω →ₗ[k] Ω) {x : Ω}
    (hx : x ∈ parityGrading 𝒜 1) (y : Ω) : fedosovMul 𝒜 d x y = x * y + d x * d y := by
  rw [fedosovMul_def, koszulParity_of_mem_parityGrading_one hx, map_neg, neg_mul, sub_neg_eq_add]

/-- Whenever the right factor is a `d`-cycle (`d y = 0`), `fedosovMul 𝒜 d x y = x * y`. -/
theorem fedosovMul_of_map_right_eq_zero {d : Ω →ₗ[k] Ω} (x : Ω) {y : Ω} (hy : d y = 0) :
    fedosovMul 𝒜 d x y = x * y := by
  rw [fedosovMul_def, hy, mul_zero, sub_zero]

end FedosovMul

section UnitalDGFedosov

variable {k : Type uk} {Ω : Type uΩ} [CommRing k] [Ring Ω] [Algebra k Ω]
  {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}

/-- In a differential graded algebra, `x ∘_F y = x * y + σ_Ω (d x) * d y`. -/
theorem IsDGAlgebra.fedosovMul_eq_add_koszulParity_map (hΩ : IsDGAlgebra 𝒜 d) (x y : Ω) :
    fedosovMul 𝒜 d x y = x * y + koszulParity 𝒜 (d x) * d y := by
  rw [fedosovMul_def, IsDGAlgebra.map_koszulParity hΩ, neg_mul, sub_neg_eq_add]

/-- Whenever the left factor is a `d`-cycle (`d x = 0`), `fedosovMul 𝒜 d x y = x * y`. -/
theorem fedosovMul_of_map_left_eq_zero (hΩ : IsDGAlgebra 𝒜 d) {x : Ω} (hx : d x = 0) (y : Ω) :
    fedosovMul 𝒜 d x y = x * y := by
  rw [IsDGAlgebra.fedosovMul_eq_add_koszulParity_map hΩ, hx, map_zero, zero_mul, add_zero]

/-- Left multiplicative identity law `1 ∘_F y = y` for the Fedosov product. -/
@[simp] theorem IsDGAlgebra.one_fedosovMul (hΩ : IsDGAlgebra 𝒜 d) (y : Ω) :
    fedosovMul 𝒜 d 1 y = y := by
  rw [fedosovMul_of_map_left_eq_zero hΩ hΩ.map_one_eq_zero, one_mul]

/-- Right multiplicative identity law `x ∘_F 1 = x` for the Fedosov product. -/
@[simp] theorem IsDGAlgebra.fedosovMul_one (hΩ : IsDGAlgebra 𝒜 d) (x : Ω) :
    fedosovMul 𝒜 d x 1 = x := by
  rw [fedosovMul_of_map_right_eq_zero x hΩ.map_one_eq_zero, mul_one]

/-- Left Fedosov multiplication by `algebraMap k Ω r` acts by scalar multiplication `r • y`. -/
@[simp] theorem IsDGAlgebra.algebraMap_fedosovMul (hΩ : IsDGAlgebra 𝒜 d) (r : k) (y : Ω) :
    fedosovMul 𝒜 d (algebraMap k Ω r) y = r • y := by
  rw [fedosovMul_of_map_left_eq_zero hΩ (hΩ.map_algebraMap r), Algebra.smul_def]

/-- Right Fedosov multiplication by `algebraMap k Ω r` acts by scalar multiplication `r • x`. -/
@[simp] theorem IsDGAlgebra.fedosovMul_algebraMap (hΩ : IsDGAlgebra 𝒜 d) (r : k) (x : Ω) :
    fedosovMul 𝒜 d x (algebraMap k Ω r) = r • x := by
  rw [fedosovMul_of_map_right_eq_zero x (hΩ.map_algebraMap r), ← Algebra.commutes,
    Algebra.smul_def]

/-- `koszulParity 𝒜` is multiplicative with respect to `fedosovMul 𝒜 d`. -/
theorem IsDGAlgebra.koszulParity_fedosovMul (hΩ : IsDGAlgebra 𝒜 d) (x y : Ω) :
    koszulParity 𝒜 (fedosovMul 𝒜 d x y) =
      fedosovMul 𝒜 d (koszulParity 𝒜 x) (koszulParity 𝒜 y) := by
  rw [IsDGAlgebra.fedosovMul_eq_add_koszulParity_map hΩ, map_add, koszulParity_mul,
    koszulParity_mul, koszulParity_koszulParity, IsDGAlgebra.koszulParity_map hΩ y, mul_neg,
    ← sub_eq_add_neg, fedosovMul_def, koszulParity_koszulParity]

/-- `d (x ∘_F y) = d (x * y)` because `d (σ_Ω x) * d y` is a product of `d`-cycles. -/
theorem IsDGAlgebra.map_fedosovMul (hΩ : IsDGAlgebra 𝒜 d) (x y : Ω) :
    d (fedosovMul 𝒜 d x y) = d (x * y) := by
  rw [fedosovMul_def, map_sub,
    hΩ.toIsNonUnitalDGAlgebra.map_mul_eq_zero_of_map_eq_zero (hΩ.sq_zero _) (hΩ.sq_zero _),
    sub_zero]

/-- Twisted graded derivation law `d (x ∘_F y) = (d x) ∘_F y + σ_Ω x ∘_F d y`. -/
theorem IsDGAlgebra.map_fedosovMul_eq_add (hΩ : IsDGAlgebra 𝒜 d) (x y : Ω) :
    d (fedosovMul 𝒜 d x y) =
      fedosovMul 𝒜 d (d x) y + fedosovMul 𝒜 d (koszulParity 𝒜 x) (d y) := by
  rw [IsDGAlgebra.map_fedosovMul hΩ, fedosovMul_of_map_left_eq_zero hΩ (hΩ.sq_zero x),
    fedosovMul_of_map_right_eq_zero _ (hΩ.sq_zero y), IsDGAlgebra.leibniz_koszulParity hΩ]

private theorem IsDGAlgebra.map_koszulParity_fedosovMul (hΩ : IsDGAlgebra 𝒜 d) (x y : Ω) :
    d (koszulParity 𝒜 (fedosovMul 𝒜 d x y)) =
      d (koszulParity 𝒜 x) * koszulParity 𝒜 y + x * d (koszulParity 𝒜 y) := by
  rw [IsDGAlgebra.koszulParity_fedosovMul hΩ, IsDGAlgebra.map_fedosovMul hΩ,
    IsDGAlgebra.leibniz_koszulParity hΩ, koszulParity_koszulParity]

/-- **Associativity of the Cuntz–Quillen Fedosov product** on a differential graded algebra. -/
theorem IsDGAlgebra.fedosovMul_assoc (hΩ : IsDGAlgebra 𝒜 d) (x y z : Ω) :
    fedosovMul 𝒜 d (fedosovMul 𝒜 d x y) z = fedosovMul 𝒜 d x (fedosovMul 𝒜 d y z) := by
  rw [fedosovMul_def 𝒜 d (fedosovMul 𝒜 d x y) z, IsDGAlgebra.map_koszulParity_fedosovMul hΩ,
    fedosovMul_def 𝒜 d x (fedosovMul 𝒜 d y z), IsDGAlgebra.map_fedosovMul hΩ y z,
    IsDGAlgebra.leibniz_koszulParity hΩ y z, fedosovMul_def 𝒜 d x y, fedosovMul_def 𝒜 d y z]
  noncomm_ring

/-- The Fedosov product preserves the `ZMod 2` parity grading `parityGrading 𝒜`. -/
theorem IsDGAlgebra.fedosovMul_mem_parityGrading (hΩ : IsDGAlgebra 𝒜 d) {i j : ZMod 2} {x y : Ω}
    (hx : x ∈ parityGrading 𝒜 i) (hy : y ∈ parityGrading 𝒜 j) :
    fedosovMul 𝒜 d x y ∈ parityGrading 𝒜 (i + j) := by
  rw [fedosovMul_def]
  refine Submodule.sub_mem _ (SetLike.mul_mem_graded hx hy) ?_
  have hdx := map_mem_parityGrading_of_map_mem hΩ.map_mem (koszulParity_mem_parityGrading hx)
  have hdy := map_mem_parityGrading_of_map_mem hΩ.map_mem hy
  have hsum : (i + 1) + (j + 1) = i + j := by
    calc (i + 1) + (j + 1) = i + j + ((2 : ℕ) : ZMod 2) := by norm_cast; ring
      _ = i + j := by rw [ZMod.natCast_self, add_zero]
  exact hsum ▸ SetLike.mul_mem_graded hdx hdy

/-- When `x ∈ range d` is a boundary and `y ∈ hΩ.cycles` is a cycle, `x ∘_F y = x * y` and remains a
boundary in `range d`. -/
theorem IsDGAlgebra.fedosovMul_mem_range_of_left (hΩ : IsDGAlgebra 𝒜 d)
    {x y : Ω} (hx : x ∈ LinearMap.range d) (hy : y ∈ hΩ.cycles) :
    fedosovMul 𝒜 d x y = x * y ∧ fedosovMul 𝒜 d x y ∈ LinearMap.range d := by
  obtain ⟨u, rfl⟩ := hx
  have hmul := fedosovMul_of_map_left_eq_zero hΩ (hΩ.sq_zero u) y
  exact ⟨hmul, u * y, (hΩ.toIsNonUnitalDGAlgebra.leibniz_of_map_eq_zero u
    (hΩ.mem_cycles.mp hy)).trans hmul.symm⟩

/-- When `x ∈ hΩ.cycles` is a cycle and `y ∈ range d` is a boundary, `x ∘_F y = x * y` and remains a
boundary in `range d`. -/
theorem IsDGAlgebra.fedosovMul_mem_range_of_right (hΩ : IsDGAlgebra 𝒜 d)
    {x y : Ω} (hx : x ∈ hΩ.cycles) (hy : y ∈ LinearMap.range d) :
    fedosovMul 𝒜 d x y = x * y ∧ fedosovMul 𝒜 d x y ∈ LinearMap.range d := by
  obtain ⟨v, rfl⟩ := hy
  have hmul : fedosovMul 𝒜 d x (d v) = x * d v :=
    fedosovMul_of_map_right_eq_zero x (hΩ.sq_zero v)
  have hdx : d (koszulParity 𝒜 x) = 0 := by
    rw [IsDGAlgebra.map_koszulParity hΩ, hΩ.mem_cycles.mp hx, map_zero, neg_zero]
  refine ⟨hmul, ⟨koszulParity 𝒜 x * v, ?_⟩⟩
  rw [hmul, IsDGAlgebra.leibniz_koszulParity hΩ, hdx, zero_mul, zero_add,
    koszulParity_koszulParity]

end UnitalDGFedosov

/-! ### The Fedosov algebra carrier, parity grading, even subalgebra, and functoriality -/

/-- Type synonym equipping the underlying carrier `Ω` of `hΩ : IsDGAlgebra 𝒜 d` with the associative
unital Cuntz–Quillen Fedosov multiplication `fedosovMul 𝒜 d`, identity `1`, and `k`-module action.
-/
@[expose]
def Fedosov {k : Type uk} {Ω : Type uΩ} [CommRing k] [Ring Ω] [Algebra k Ω]
    {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}
    (hΩ : IsDGAlgebra 𝒜 d) : Type uΩ :=
  let _ := hΩ
  Ω

namespace Fedosov

section Basic

variable {k : Type uk} {Ω : Type uΩ} [CommRing k] [Ring Ω] [Algebra k Ω]
  {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}

/-- Nontriviality transfers between `Ω` and `Fedosov hΩ`. -/
instance instNontrivial (hΩ : IsDGAlgebra 𝒜 d) [Nontrivial Ω] : Nontrivial (Fedosov hΩ) :=
  inferInstanceAs (Nontrivial Ω)

/-- Associative unital ring structure on `Fedosov hΩ` with multiplication `fedosovMul 𝒜 d`. -/
noncomputable instance instRing (hΩ : IsDGAlgebra 𝒜 d) : Ring (Fedosov hΩ) :=
  let e : Ω ≃ Fedosov hΩ := Equiv.refl Ω
  { __ : AddCommGroup (Fedosov hΩ) := inferInstanceAs (AddCommGroup Ω)
    one := e 1, mul := fun x y ↦ e (fedosovMul 𝒜 d (e.symm x) (e.symm y))
    mul_assoc := fun _ _ _ ↦ IsDGAlgebra.fedosovMul_assoc hΩ _ _ _
    one_mul := fun _ ↦ IsDGAlgebra.one_fedosovMul hΩ _
    mul_one := fun _ ↦ IsDGAlgebra.fedosovMul_one hΩ _
    left_distrib := fun _ _ _ ↦ fedosovMul_add 𝒜 d _ _ _
    right_distrib := fun _ _ _ ↦ add_fedosovMul 𝒜 d _ _ _
    zero_mul := fun _ ↦ zero_fedosovMul 𝒜 d _, mul_zero := fun _ ↦ fedosovMul_zero 𝒜 d _
    natCast := fun n ↦ e (n : Ω), natCast_zero := Nat.cast_zero (R := Ω)
    natCast_succ := fun n ↦ Nat.cast_add_one (R := Ω) n
    intCast := fun z ↦ e (z : Ω), intCast_ofNat := fun n ↦ Int.cast_natCast (R := Ω) n
    intCast_negSucc := fun n ↦ Int.cast_negSucc (R := Ω) n }

/-- Associative unital `k`-algebra structure on `Fedosov hΩ` sharing the `k`-module action of `Ω`.
-/
noncomputable instance instAlgebra (hΩ : IsDGAlgebra 𝒜 d) : Algebra k (Fedosov hΩ) :=
  let e : Ω ≃ Fedosov hΩ := Equiv.refl Ω
  { smul := fun r x ↦ e (r • e.symm x)
    algebraMap :=
      { toFun := fun r ↦ e (algebraMap k Ω r)
        map_one' := map_one (algebraMap k Ω), map_zero' := map_zero (algebraMap k Ω)
        map_add' := map_add (algebraMap k Ω)
        map_mul' := fun r s ↦ by
          change e (algebraMap k Ω (r * s)) =
            e (fedosovMul 𝒜 d (algebraMap k Ω r) (algebraMap k Ω s))
          rw [IsDGAlgebra.algebraMap_fedosovMul hΩ, Algebra.smul_def, ← map_mul] }
    commutes' := fun r x ↦ by
      change e (fedosovMul 𝒜 d (algebraMap k Ω r) (e.symm x)) =
        e (fedosovMul 𝒜 d (e.symm x) (algebraMap k Ω r))
      rw [IsDGAlgebra.algebraMap_fedosovMul hΩ, IsDGAlgebra.fedosovMul_algebraMap hΩ]
    smul_def' := fun r x ↦ by
      change e (r • e.symm x) = e (fedosovMul 𝒜 d (algebraMap k Ω r) (e.symm x))
      rw [IsDGAlgebra.algebraMap_fedosovMul hΩ] }

/-- Canonical `k`-linear equivalence identifying the underlying `k`-module `Ω` with `Fedosov hΩ`. -/
noncomputable def of (hΩ : IsDGAlgebra 𝒜 d) : Ω ≃ₗ[k] Fedosov hΩ where
  toFun := (Equiv.refl Ω : Ω ≃ Fedosov hΩ)
  invFun := (Equiv.refl Ω : Ω ≃ Fedosov hΩ).symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Two elements of `Fedosov hΩ` are equal when their images in `Ω` under `(of hΩ).symm` agree. -/
@[ext]
theorem ext {hΩ : IsDGAlgebra 𝒜 d} {x y : Fedosov hΩ}
    (h : (of hΩ).symm x = (of hΩ).symm y) : x = y :=
  (of hΩ).symm.injective h

/-- `Fedosov.of hΩ` sends `1 : Ω` to `1 : Fedosov hΩ`. -/
@[simp] theorem of_one (hΩ : IsDGAlgebra 𝒜 d) : of hΩ 1 = 1 := (rfl)

/-- `(Fedosov.of hΩ).symm` sends `1 : Fedosov hΩ` to `1 : Ω`. -/
@[simp] theorem of_symm_one (hΩ : IsDGAlgebra 𝒜 d) : (of hΩ).symm 1 = 1 := (rfl)

/-- `Fedosov.of hΩ` intertwines `fedosovMul 𝒜 d` with multiplication in `Fedosov hΩ`. -/
@[simp] theorem of_fedosovMul (hΩ : IsDGAlgebra 𝒜 d) (x y : Ω) :
    of hΩ (fedosovMul 𝒜 d x y) = of hΩ x * of hΩ y := (rfl)

/-- `(Fedosov.of hΩ).symm` maps multiplication in `Fedosov hΩ` to `fedosovMul 𝒜 d`. -/
@[simp] theorem of_symm_mul (hΩ : IsDGAlgebra 𝒜 d) (x y : Fedosov hΩ) :
    (of hΩ).symm (x * y) = fedosovMul 𝒜 d ((of hΩ).symm x) ((of hΩ).symm y) := (rfl)

/-- Explicit formula for multiplication in `Fedosov hΩ` via `fedosovMul 𝒜 d`. -/
theorem mul_def (hΩ : IsDGAlgebra 𝒜 d) (x y : Fedosov hΩ) :
    x * y = of hΩ (fedosovMul 𝒜 d ((of hΩ).symm x) ((of hΩ).symm y)) := (rfl)

/-- The structure map `algebraMap k (Fedosov hΩ)` is `Fedosov.of hΩ ∘ algebraMap k Ω`. -/
@[simp] theorem algebraMap_eq (hΩ : IsDGAlgebra 𝒜 d) (r : k) :
    algebraMap k (Fedosov hΩ) r = of hΩ (algebraMap k Ω r) := (rfl)

/-- `(Fedosov.of hΩ).symm` maps `algebraMap k (Fedosov hΩ) r` to `algebraMap k Ω r`. -/
theorem of_symm_algebraMap (hΩ : IsDGAlgebra 𝒜 d) (r : k) :
    (of hΩ).symm (algebraMap k (Fedosov hΩ) r) = algebraMap k Ω r := by simp

/-- `Fedosov.of hΩ` preserves natural-number casts. -/
@[simp] theorem of_natCast (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) : of hΩ (n : Ω) = n := (rfl)

/-- `(Fedosov.of hΩ).symm` preserves natural-number casts. -/
@[simp] theorem of_symm_natCast (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) : (of hΩ).symm n = n := (rfl)

/-- `Fedosov.of hΩ` preserves integer casts. -/
@[simp] theorem of_intCast (hΩ : IsDGAlgebra 𝒜 d) (z : ℤ) : of hΩ (z : Ω) = z := (rfl)

/-- `(Fedosov.of hΩ).symm` preserves integer casts. -/
@[simp] theorem of_symm_intCast (hΩ : IsDGAlgebra 𝒜 d) (z : ℤ) : (of hΩ).symm z = z := (rfl)

/-! ### Parity automorphism, `ZMod 2`-grading, and the even Fedosov subalgebra -/

/-- `koszulParity 𝒜` transported to an involutive `k`-algebra automorphism of `Fedosov hΩ`. -/
noncomputable def parityAlgEquiv (hΩ : IsDGAlgebra 𝒜 d) : Fedosov hΩ ≃ₐ[k] Fedosov hΩ where
  toFun x := of hΩ (koszulParity 𝒜 ((of hΩ).symm x))
  invFun x := of hΩ (koszulParity 𝒜 ((of hΩ).symm x))
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    rw [of_symm_mul, IsDGAlgebra.koszulParity_fedosovMul hΩ, of_fedosovMul]
  map_add' x y := by simp [map_add]
  commutes' r := by simp

/-- Explicit evaluation formula for `Fedosov.parityAlgEquiv hΩ`. -/
theorem parityAlgEquiv_apply (hΩ : IsDGAlgebra 𝒜 d) (x : Fedosov hΩ) :
    parityAlgEquiv hΩ x = of hΩ (koszulParity 𝒜 ((of hΩ).symm x)) := (rfl)

/-- Action of `Fedosov.parityAlgEquiv hΩ` on `Fedosov.of hΩ x`. -/
@[simp] theorem parityAlgEquiv_of (hΩ : IsDGAlgebra 𝒜 d) (x : Ω) :
    parityAlgEquiv hΩ (of hΩ x) = of hΩ (koszulParity 𝒜 x) := by
  rw [parityAlgEquiv_apply, LinearEquiv.symm_apply_apply]

/-- Applying `(Fedosov.of hΩ).symm` after `Fedosov.parityAlgEquiv hΩ` recovers `koszulParity 𝒜`. -/
@[simp] theorem of_symm_parityAlgEquiv (hΩ : IsDGAlgebra 𝒜 d) (x : Fedosov hΩ) :
    (of hΩ).symm (parityAlgEquiv hΩ x) = koszulParity 𝒜 ((of hΩ).symm x) := by
  rw [parityAlgEquiv_apply, LinearEquiv.symm_apply_apply]

/-- `Fedosov.parityAlgEquiv hΩ` is its own inverse. -/
@[simp] theorem parityAlgEquiv_symm (hΩ : IsDGAlgebra 𝒜 d) :
    (parityAlgEquiv hΩ).symm = parityAlgEquiv hΩ := AlgEquiv.ext fun _ ↦ rfl

/-- Pointwise involution law for `Fedosov.parityAlgEquiv hΩ`. -/
@[simp] theorem parityAlgEquiv_parityAlgEquiv (hΩ : IsDGAlgebra 𝒜 d) (x : Fedosov hΩ) :
    parityAlgEquiv hΩ (parityAlgEquiv hΩ x) = x := (parityAlgEquiv hΩ).left_inv x

/-- The parity-`i` homogeneous `k`-submodule (`i : ZMod 2`) of `Fedosov hΩ`. -/
noncomputable def paritySubmodule (hΩ : IsDGAlgebra 𝒜 d) (i : ZMod 2) :
    Submodule k (Fedosov hΩ) :=
  (parityGrading 𝒜 i).map (of hΩ).toLinearMap

/-- Definitional formula for `Fedosov.paritySubmodule hΩ i` as the image of `parityGrading 𝒜 i`. -/
theorem paritySubmodule_def (hΩ : IsDGAlgebra 𝒜 d) (i : ZMod 2) :
    paritySubmodule hΩ i = (parityGrading 𝒜 i).map (of hΩ).toLinearMap := (rfl)

/-- Membership characterization for `Fedosov.paritySubmodule hΩ i` via `(Fedosov.of hΩ).symm`. -/
@[simp] theorem mem_paritySubmodule_iff (hΩ : IsDGAlgebra 𝒜 d) {i : ZMod 2} {x : Fedosov hΩ} :
    x ∈ paritySubmodule hΩ i ↔ (of hΩ).symm x ∈ parityGrading 𝒜 i := by
  rw [paritySubmodule_def, Submodule.mem_map_equiv]

/-- `Fedosov.of hΩ x` lies in `paritySubmodule hΩ i` iff `x ∈ parityGrading 𝒜 i`. -/
theorem of_mem_paritySubmodule_iff (hΩ : IsDGAlgebra 𝒜 d) {i : ZMod 2} {x : Ω} :
    of hΩ x ∈ paritySubmodule hΩ i ↔ x ∈ parityGrading 𝒜 i := by simp

/-- Internal direct-sum property of `(paritySubmodule hΩ i)_{i : ZMod 2}` on `Fedosov hΩ`. -/
theorem isInternal_paritySubmodule (hΩ : IsDGAlgebra 𝒜 d) :
    DirectSum.IsInternal (paritySubmodule hΩ) := by
  have hp : ((InternalGrading.ofDecomposition (parityGrading 𝒜)).map (of hΩ)).piece =
      paritySubmodule hΩ := by
    ext i x
    rw [InternalGrading.map_piece, InternalGrading.ofDecomposition_piece, paritySubmodule_def]
  exact hp ▸ ((InternalGrading.ofDecomposition (parityGrading 𝒜)).map (of hΩ)).isInternal

/-- Internal direct-sum decomposition of `Fedosov hΩ` into its even and odd parity submodules. -/
noncomputable instance instDecompositionParitySubmodule (hΩ : IsDGAlgebra 𝒜 d) :
    DirectSum.Decomposition (paritySubmodule hΩ) :=
  (isInternal_paritySubmodule hΩ).chooseDecomposition

/-- `ZMod 2`-graded multiplicative closure of `paritySubmodule hΩ` under the Fedosov product. -/
instance instGradedMonoidParitySubmodule (hΩ : IsDGAlgebra 𝒜 d) :
    SetLike.GradedMonoid (paritySubmodule hΩ) where
  one_mem := (mem_paritySubmodule_iff hΩ).2 (SetLike.one_mem_graded (parityGrading 𝒜))
  mul_mem _ _ _ _ hx hy := (mem_paritySubmodule_iff hΩ).2 <|
    IsDGAlgebra.fedosovMul_mem_parityGrading hΩ
      ((mem_paritySubmodule_iff hΩ).mp hx) ((mem_paritySubmodule_iff hΩ).mp hy)

/-- `Fedosov hΩ` is an internally `ZMod 2`-graded `k`-algebra with respect to `paritySubmodule hΩ`.
-/
noncomputable instance instGradedAlgebraParitySubmodule (hΩ : IsDGAlgebra 𝒜 d) :
    GradedAlgebra (paritySubmodule hΩ) :=
  { instGradedMonoidParitySubmodule hΩ, instDecompositionParitySubmodule hΩ with }

/-- The **even Fedosov subalgebra** `Ω^ev_F` of `Fedosov hΩ`, with carrier `paritySubmodule hΩ 0`.
-/
noncomputable def evenSubalgebra (hΩ : IsDGAlgebra 𝒜 d) : Subalgebra k (Fedosov hΩ) :=
  (paritySubmodule hΩ 0).toSubalgebra
    (SetLike.GradedOne.one_mem (A := paritySubmodule hΩ))
    fun {_ _} hx hy ↦ by
      simpa only [add_zero] using SetLike.GradedMul.mul_mem (A := paritySubmodule hΩ) hx hy

/-- The underlying `k`-submodule of `Fedosov.evenSubalgebra hΩ` is `paritySubmodule hΩ 0`. -/
theorem evenSubalgebra_toSubmodule (hΩ : IsDGAlgebra 𝒜 d) :
    (evenSubalgebra hΩ).toSubmodule = paritySubmodule hΩ 0 := (rfl)

/-- Membership characterization for `Fedosov.evenSubalgebra hΩ` via `(Fedosov.of hΩ).symm`. -/
@[simp] theorem mem_evenSubalgebra_iff (hΩ : IsDGAlgebra 𝒜 d) {x : Fedosov hΩ} :
    x ∈ evenSubalgebra hΩ ↔ (of hΩ).symm x ∈ parityGrading 𝒜 0 := mem_paritySubmodule_iff hΩ

/-- `Fedosov.of hΩ x` lies in `Fedosov.evenSubalgebra hΩ` iff `x ∈ parityGrading 𝒜 0`. -/
theorem of_mem_evenSubalgebra_iff (hΩ : IsDGAlgebra 𝒜 d) {x : Ω} :
    of hΩ x ∈ evenSubalgebra hΩ ↔ x ∈ parityGrading 𝒜 0 := of_mem_paritySubmodule_iff hΩ

/-- Every element of `evenSubalgebra hΩ` is fixed by `parityAlgEquiv hΩ`. -/
theorem parityAlgEquiv_eq_self_of_mem_evenSubalgebra {hΩ : IsDGAlgebra 𝒜 d} {x : Fedosov hΩ}
    (hx : x ∈ evenSubalgebra hΩ) : parityAlgEquiv hΩ x = x :=
  ext <| (of_symm_parityAlgEquiv hΩ x).trans <|
    koszulParity_of_mem_parityGrading_zero ((mem_evenSubalgebra_iff hΩ).mp hx)

/-- When `2` is invertible in `k`, `evenSubalgebra hΩ` equals `{x | parityAlgEquiv hΩ x = x}`. -/
theorem mem_evenSubalgebra_iff_parityAlgEquiv_eq_self [Invertible (2 : k)]
    (hΩ : IsDGAlgebra 𝒜 d) {x : Fedosov hΩ} :
    x ∈ evenSubalgebra hΩ ↔ parityAlgEquiv hΩ x = x := by
  rw [mem_evenSubalgebra_iff, mem_parityGrading_zero_iff_koszulParity_eq_self,
    ← (of hΩ).symm.injective.eq_iff, of_symm_parityAlgEquiv]

/-- On `evenSubalgebra hΩ`, multiplication acts on `Ω` by the sign-free law `x * y - d x * d y`. -/
theorem of_symm_evenSubalgebra_mul (hΩ : IsDGAlgebra 𝒜 d) (x y : evenSubalgebra hΩ) :
    (of hΩ).symm ((x * y : evenSubalgebra hΩ) : Fedosov hΩ) =
      (of hΩ).symm x * (of hΩ).symm y - d ((of hΩ).symm x) * d ((of hΩ).symm y) := by
  rw [Subalgebra.coe_mul, of_symm_mul,
    fedosovMul_of_mem_parityGrading_zero d ((mem_evenSubalgebra_iff hΩ).mp x.2)]

/-- Transported differential `d : Fedosov hΩ →ₗ[k] Fedosov hΩ` acting on underlying elements as `d`.
-/
noncomputable def differential (hΩ : IsDGAlgebra 𝒜 d) : Fedosov hΩ →ₗ[k] Fedosov hΩ :=
  (of hΩ).toLinearMap ∘ₗ d ∘ₗ (of hΩ).symm.toLinearMap

/-- Action of `Fedosov.differential hΩ` on `Fedosov.of hΩ x`. -/
@[simp] theorem differential_of (hΩ : IsDGAlgebra 𝒜 d) (x : Ω) :
    differential hΩ (of hΩ x) = of hΩ (d x) := by simp [differential]

/-- Applying `(Fedosov.of hΩ).symm` after `Fedosov.differential hΩ` recovers `d`. -/
@[simp] theorem of_symm_differential (hΩ : IsDGAlgebra 𝒜 d) (x : Fedosov hΩ) :
    (of hΩ).symm (differential hΩ x) = d ((of hΩ).symm x) := by simp [differential]

/-- The transported Fedosov differential `Fedosov.differential hΩ` squares to zero. -/
@[simp] theorem differential_differential (hΩ : IsDGAlgebra 𝒜 d) (x : Fedosov hΩ) :
    differential hΩ (differential hΩ x) = 0 := ext <| by simp [hΩ.sq_zero]

/-- On `Fedosov hΩ`, `differential hΩ` obeys `d (x * y) = d x * y + σ(x) * d y`. -/
theorem differential_mul (hΩ : IsDGAlgebra 𝒜 d) (x y : Fedosov hΩ) :
    differential hΩ (x * y) =
      differential hΩ x * y + parityAlgEquiv hΩ x * differential hΩ y :=
  ext <| by
    simp only [of_symm_differential, of_symm_mul, map_add, of_symm_parityAlgEquiv]
    exact IsDGAlgebra.map_fedosovMul_eq_add hΩ _ _

end Basic

end Fedosov

/-! ### Cycle agreement and functoriality of the Fedosov algebra -/

section Functoriality

variable {k : Type uk} {Ω : Type uΩ} {Ω' : Type uΩ'} {Ω'' : Type uΩ''}
  [CommRing k] [Ring Ω] [Algebra k Ω] [Ring Ω'] [Algebra k Ω'] [Ring Ω''] [Algebra k Ω'']
  {𝒜 : ℤ → Submodule k Ω} {𝒜' : ℤ → Submodule k Ω'} {𝒜'' : ℤ → Submodule k Ω''}
  [GradedAlgebra 𝒜] [GradedAlgebra 𝒜'] [GradedAlgebra 𝒜'']
  {d : Ω →ₗ[k] Ω} {d' : Ω' →ₗ[k] Ω'} {d'' : Ω'' →ₗ[k] Ω''}

/-- Because `fedosovMul` coincides with ordinary multiplication on `hΩ.cycles`, the canonical
inclusion `hΩ.cycles → Fedosov hΩ` is an injective unital `k`-algebra homomorphism. -/
noncomputable def IsDGAlgebra.cyclesFedosovAlgHom (hΩ : IsDGAlgebra 𝒜 d) :
    hΩ.cycles →ₐ[k] Fedosov hΩ where
  toFun z := Fedosov.of hΩ (z : Ω)
  map_one' := by simp
  map_mul' x y := by
    rw [Subalgebra.coe_mul, ← fedosovMul_of_map_left_eq_zero hΩ (hΩ.mem_cycles.mp x.2),
      Fedosov.of_fedosovMul]
  map_zero' := by simp
  map_add' x y := by simp [map_add]
  commutes' r := by simp

/-- `(Fedosov.of hΩ).symm` recovers the underlying element of `Ω` from `cyclesFedosovAlgHom`. -/
@[simp]
theorem IsDGAlgebra.of_symm_cyclesFedosovAlgHom (hΩ : IsDGAlgebra 𝒜 d) (z : hΩ.cycles) :
    (Fedosov.of hΩ).symm (IsDGAlgebra.cyclesFedosovAlgHom hΩ z) = (z : Ω) :=
  (Fedosov.of hΩ).symm_apply_apply _

/-- `IsDGAlgebra.cyclesFedosovAlgHom` is injective. -/
theorem IsDGAlgebra.cyclesFedosovAlgHom_injective (hΩ : IsDGAlgebra 𝒜 d) :
    Function.Injective (IsDGAlgebra.cyclesFedosovAlgHom hΩ) := fun _ _ hxy ↦
  Subtype.ext <| by simpa using congrArg (Fedosov.of hΩ).symm hxy

/-- Every degree-preserving `k`-algebra homomorphism `Φ : 𝒜 →ₐᵍ[k] 𝒜'` commutes with `koszulParity`.
-/
theorem GradedAlgHom.map_koszulParity (Φ : 𝒜 →ₐᵍ[k] 𝒜') (x : Ω) :
    Φ (koszulParity 𝒜 x) = koszulParity 𝒜' (Φ x) := by
  have hΦ : LinearMap.IsHomogeneous Φ.toAlgHom.toLinearMap
      (InternalGrading.ofDecomposition 𝒜).piece (InternalGrading.ofDecomposition 𝒜').piece 0 := by
    rw [InternalGrading.ofDecomposition_piece, InternalGrading.ofDecomposition_piece]
    exact LinearMap.isHomogeneous_def.2 fun _ _ hy ↦ by
      simpa only [add_zero, AlgHom.toLinearMap_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom] using Φ.map_mem hy
  simpa only [koszulParity_def, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom, mul_zero,
    Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul] using
    (hΦ.koszulTwist_apply 1 x).symm

namespace DGAlgHom

variable {hΩ : IsDGAlgebra 𝒜 d} {hΩ' : IsDGAlgebra 𝒜' d'} {hΩ'' : IsDGAlgebra 𝒜'' d''}

/-- Morphisms of differential graded `k`-algebras commute with the Koszul parity involutions. -/
@[simp]
theorem map_koszulParity (Φ : TauCeti.DGAlgHom hΩ hΩ') (x : Ω) :
    Φ (koszulParity 𝒜 x) = koszulParity 𝒜' (Φ x) :=
  GradedAlgHom.map_koszulParity Φ.toGradedAlgHom x

/-- Morphisms of differential graded `k`-algebras preserve parity submodules. -/
theorem map_mem_parityGrading (Φ : TauCeti.DGAlgHom hΩ hΩ') {i : ZMod 2} {x : Ω}
    (hx : x ∈ parityGrading 𝒜 i) : Φ x ∈ parityGrading 𝒜' i := by
  have hΦ : LinearMap.IsHomogeneous Φ.toGradedAlgHom.toAlgHom.toLinearMap 𝒜 𝒜' 0 :=
    LinearMap.isHomogeneous_def.2 fun _ _ hy ↦ by
      simpa only [add_zero, AlgHom.toLinearMap_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom] using Φ.map_mem hy
  simpa only [map_zero, add_zero, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
    TauCeti.DGAlgHom.coe_toGradedAlgHom] using
    (hΦ.coarsenGrading (Int.castAddHom (ZMod 2))).map_mem hx

/-- Morphisms of differential graded `k`-algebras preserve the Cuntz–Quillen Fedosov product. -/
theorem map_fedosovMul (Φ : TauCeti.DGAlgHom hΩ hΩ') (x y : Ω) :
    Φ (fedosovMul 𝒜 d x y) = fedosovMul 𝒜' d' (Φ x) (Φ y) := by
  rw [fedosovMul_def, map_sub, map_mul, map_mul, ← Φ.map_d, map_koszulParity, ← Φ.map_d,
    fedosovMul_def]

/-- Functorial unital `k`-algebra homomorphism `Fedosov hΩ →ₐ[k] Fedosov hΩ'` induced by `Φ`. -/
noncomputable def toFedosovAlgHom (Φ : TauCeti.DGAlgHom hΩ hΩ') : Fedosov hΩ →ₐ[k] Fedosov hΩ' where
  toFun x := Fedosov.of hΩ' (Φ ((Fedosov.of hΩ).symm x))
  map_one' := by simp
  map_mul' x y := by rw [Fedosov.of_symm_mul, map_fedosovMul, Fedosov.of_fedosovMul]
  map_zero' := by simp
  map_add' x y := by simp [map_add]
  commutes' r := by
    rw [Fedosov.algebraMap_eq, LinearEquiv.symm_apply_apply, AlgHomClass.commutes,
      Fedosov.algebraMap_eq]

/-- Explicit evaluation formula for `DGAlgHom.toFedosovAlgHom`. -/
theorem toFedosovAlgHom_apply (Φ : TauCeti.DGAlgHom hΩ hΩ') (x : Fedosov hΩ) :
    toFedosovAlgHom Φ x = Fedosov.of hΩ' (Φ ((Fedosov.of hΩ).symm x)) := (rfl)

/-- Action of `DGAlgHom.toFedosovAlgHom` on `Fedosov.of hΩ x`. -/
@[simp] theorem toFedosovAlgHom_of (Φ : TauCeti.DGAlgHom hΩ hΩ') (x : Ω) :
    toFedosovAlgHom Φ (Fedosov.of hΩ x) = Fedosov.of hΩ' (Φ x) := by
  rw [toFedosovAlgHom_apply, LinearEquiv.symm_apply_apply]

/-- `(Fedosov.of hΩ').symm` intertwines `toFedosovAlgHom Φ` with `Φ`. -/
@[simp] theorem of_symm_toFedosovAlgHom (Φ : TauCeti.DGAlgHom hΩ hΩ') (x : Fedosov hΩ) :
    (Fedosov.of hΩ').symm (toFedosovAlgHom Φ x) = Φ ((Fedosov.of hΩ).symm x) := by
  rw [toFedosovAlgHom_apply, LinearEquiv.symm_apply_apply]

/-- Functorial identity law for `DGAlgHom.toFedosovAlgHom`. -/
@[simp] theorem toFedosovAlgHom_id (hΩ : IsDGAlgebra 𝒜 d) :
    toFedosovAlgHom (TauCeti.DGAlgHom.id hΩ) = AlgHom.id k (Fedosov hΩ) :=
  AlgHom.ext fun _ ↦ Fedosov.ext <| by simp

/-- Functorial composition law for `DGAlgHom.toFedosovAlgHom`. -/
@[simp] theorem toFedosovAlgHom_comp (Ψ : TauCeti.DGAlgHom hΩ' hΩ'')
    (Φ : TauCeti.DGAlgHom hΩ hΩ') :
    toFedosovAlgHom (Ψ.comp Φ) = (toFedosovAlgHom Ψ).comp (toFedosovAlgHom Φ) :=
  AlgHom.ext fun _ ↦ Fedosov.ext <| by simp

/-- `toFedosovAlgHom Φ` intertwines the Fedosov parity automorphisms. -/
@[simp] theorem toFedosovAlgHom_parityAlgEquiv (Φ : TauCeti.DGAlgHom hΩ hΩ') (x : Fedosov hΩ) :
    toFedosovAlgHom Φ (Fedosov.parityAlgEquiv hΩ x) =
      Fedosov.parityAlgEquiv hΩ' (toFedosovAlgHom Φ x) := Fedosov.ext <| by simp

/-- `toFedosovAlgHom Φ` intertwines the transported Fedosov differentials. -/
@[simp] theorem differential_toFedosovAlgHom (Φ : TauCeti.DGAlgHom hΩ hΩ') (x : Fedosov hΩ) :
    Fedosov.differential hΩ' (toFedosovAlgHom Φ x) =
      toFedosovAlgHom Φ (Fedosov.differential hΩ x) :=
  Fedosov.ext <| by
    rw [Fedosov.of_symm_differential, of_symm_toFedosovAlgHom, Φ.map_d, of_symm_toFedosovAlgHom,
      Fedosov.of_symm_differential]

/-- `toFedosovAlgHom` maps `Fedosov.paritySubmodule hΩ i` into `Fedosov.paritySubmodule hΩ' i`. -/
theorem toFedosovAlgHom_mem_paritySubmodule (Φ : TauCeti.DGAlgHom hΩ hΩ') {i : ZMod 2}
    {x : Fedosov hΩ} (hx : x ∈ Fedosov.paritySubmodule hΩ i) :
    toFedosovAlgHom Φ x ∈ Fedosov.paritySubmodule hΩ' i := by
  rw [Fedosov.mem_paritySubmodule_iff, of_symm_toFedosovAlgHom]
  exact map_mem_parityGrading Φ ((Fedosov.mem_paritySubmodule_iff hΩ).mp hx)

/-- Functorial unital `k`-algebra homomorphism `Fedosov.evenSubalgebra hΩ →ₐ[k]
Fedosov.evenSubalgebra hΩ'` induced by restricting `toFedosovAlgHom Φ` to even forms. -/
noncomputable def toEvenFedosovAlgHom (Φ : TauCeti.DGAlgHom hΩ hΩ') :
    Fedosov.evenSubalgebra hΩ →ₐ[k] Fedosov.evenSubalgebra hΩ' where
  toFun x := ⟨toFedosovAlgHom Φ (x : Fedosov hΩ), toFedosovAlgHom_mem_paritySubmodule Φ x.2⟩
  map_one' := Subtype.ext (map_one (toFedosovAlgHom Φ))
  map_mul' x y := Subtype.ext (map_mul (toFedosovAlgHom Φ) (x : Fedosov hΩ) (y : Fedosov hΩ))
  map_zero' := Subtype.ext (map_zero (toFedosovAlgHom Φ))
  map_add' x y := Subtype.ext (map_add (toFedosovAlgHom Φ) (x : Fedosov hΩ) (y : Fedosov hΩ))
  commutes' r := Subtype.ext ((toFedosovAlgHom Φ).commutes r)

/-- Coercion of `toEvenFedosovAlgHom Φ x` into `Fedosov hΩ'` agrees with `toFedosovAlgHom Φ`. -/
@[simp] theorem coe_toEvenFedosovAlgHom (Φ : TauCeti.DGAlgHom hΩ hΩ')
    (x : Fedosov.evenSubalgebra hΩ) :
    (toEvenFedosovAlgHom Φ x : Fedosov hΩ') = toFedosovAlgHom Φ (x : Fedosov hΩ) := (rfl)

/-- Functorial identity law for `DGAlgHom.toEvenFedosovAlgHom`. -/
@[simp] theorem toEvenFedosovAlgHom_id (hΩ : IsDGAlgebra 𝒜 d) :
    toEvenFedosovAlgHom (TauCeti.DGAlgHom.id hΩ) = AlgHom.id k (Fedosov.evenSubalgebra hΩ) :=
  AlgHom.ext fun _ ↦ Subtype.ext <| Fedosov.ext <| by simp

/-- Functorial composition law for `DGAlgHom.toEvenFedosovAlgHom`. -/
@[simp] theorem toEvenFedosovAlgHom_comp (Ψ : TauCeti.DGAlgHom hΩ' hΩ'')
    (Φ : TauCeti.DGAlgHom hΩ hΩ') :
    toEvenFedosovAlgHom (Ψ.comp Φ) =
      (toEvenFedosovAlgHom Ψ).comp (toEvenFedosovAlgHom Φ) :=
  AlgHom.ext fun _ ↦ Subtype.ext <| Fedosov.ext <| by simp

end DGAlgHom

end Functoriality

/-! ### Fedosov curvature on universal differential forms and noncommutativity separation -/

namespace UniversalForms

open TauCeti.UniversalForms (grading differential differential_of isDGAlgebra ι ι_apply
  ι_mem_grading word word_def snoc snoc_word of_snoc d_word one_def)

section Curvature

variable (k : Type uk) (A : Type uA) [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

/-- `ι k A a` has even parity and lands in `Fedosov.evenSubalgebra (isDGAlgebra k A)`. -/
theorem ι_mem_evenSubalgebra (a : A) :
    Fedosov.of (isDGAlgebra k A) (ι k A a) ∈ Fedosov.evenSubalgebra (isDGAlgebra k A) :=
  (Fedosov.of_mem_evenSubalgebra_iff _).2 <| by
    simpa only [Int.cast_zero] using mem_parityGrading_of_mem (ι_mem_grading a)

/-- Explicit Fedosov product of two zero-form letters: `ι(a) ∘_F ι(b) = ι(ab) - d(ι(a)) * d(ι(b))`.
-/
theorem fedosovMul_ι_apply (a b : A) :
    fedosovMul (grading k A) (differential k A) (ι k A a) (ι k A b) =
      ι k A (a * b) - differential k A (ι k A a) * differential k A (ι k A b) := by
  rw [fedosovMul_of_mem_zero (differential k A) (ι_mem_grading a) (ι k A b), map_mul]

/-- **Cuntz–Quillen Fedosov curvature identity**: `ι(ab) - ι(a) ∘_F ι(b) = d(ι(a)) * d(ι(b))`. -/
theorem ι_mul_sub_fedosovMul (a b : A) :
    ι k A (a * b) - fedosovMul (grading k A) (differential k A) (ι k A a) (ι k A b) =
      differential k A (ι k A a) * differential k A (ι k A b) := by
  rw [fedosovMul_ι_apply]; abel

/-- Connes' product `d(ι(a)) * d(ι(b))` equals the basis degree-`2` word `1 da db`. -/
theorem differential_ι_mul_differential_ι (a b : A) :
    differential k A (ι k A a) * differential k A (ι k A b) =
      DirectSum.of (UniversalForms k A) 2 (word k A 1 ![a, b]) := by
  rw [ι_apply a, differential_of, d_word, Unitization.snd_inr, ← of_snoc, snoc_word]
  congr 2; ext i; fin_cases i <;> rfl

/-- Curvature two-form identity in tensor-word coordinates:
`ι(ab) - ι(a) ∘_F ι(b) = DirectSum.of _ 2 (word k A 1 ![a, b])`. -/
theorem ι_mul_sub_fedosovMul_eq_of_word (a b : A) :
    ι k A (a * b) - fedosovMul (grading k A) (differential k A) (ι k A a) (ι k A b) =
      DirectSum.of (UniversalForms k A) 2 (word k A 1 ![a, b]) := by
  rw [ι_mul_sub_fedosovMul, differential_ι_mul_differential_ι]

/-- The Connes product of `n` exact one-forms `d(ι(a_i))` equals `1 da₀ ⋯ da_{n-1}`. -/
theorem list_prod_differential_ι : ∀ {n : ℕ} (a : Fin n → A),
    (List.ofFn fun i : Fin n ↦ differential k A (ι k A (a i))).prod =
      DirectSum.of (UniversalForms k A) n (word k A 1 a)
  | 0, _ => by
    rw [List.ofFn_zero, List.prod_nil, one_def]
    exact congrArg (DirectSum.of _ 0) (congrArg (word k A 1) (Subsingleton.elim _ _))
  | n + 1, a => by
    have hsnoc : word k A 1 a = snoc k A n (word k A 1 (Fin.init a)) (a (Fin.last n)) := by
      rw [snoc_word, Fin.snoc_init_self]
    have hfn : (List.ofFn fun i : Fin (n + 1) ↦ differential k A (ι k A (a i))) =
        (List.ofFn fun i : Fin n ↦ differential k A (ι k A (Fin.init a i))) ++
          [differential k A (ι k A (a (Fin.last n)))] := by
      rw [List.ofFn_succ', List.concat_eq_append]; rfl
    rw [hfn, List.prod_append, List.prod_singleton, list_prod_differential_ι (Fin.init a),
      ← of_snoc, ← hsnoc]

/-- For any `n : ℕ` and letters `a : Fin n → A`, the `n`-fold Fedosov product of `d(ι(a_i))` in
`Fedosov (isDGAlgebra k A)` coincides with their Connes product `DirectSum.of _ n (word k A 1 a)`.
-/
theorem list_prod_of_differential_ι {n : ℕ} (a : Fin n → A) :
    (Fedosov.of (isDGAlgebra k A)).symm
        (List.ofFn fun i : Fin n ↦
          Fedosov.of (isDGAlgebra k A) (differential k A (ι k A (a i)))).prod =
      DirectSum.of (UniversalForms k A) n (word k A 1 a) ∧
    (List.ofFn fun i : Fin n ↦
        Fedosov.of (isDGAlgebra k A) (differential k A (ι k A (a i)))).prod =
      Fedosov.of (isDGAlgebra k A)
        (List.ofFn fun i : Fin n ↦ differential k A (ι k A (a i))).prod := by
  let c : List (isDGAlgebra k A).cycles :=
    List.ofFn fun i : Fin n ↦ ⟨differential k A (ι k A (a i)), (isDGAlgebra k A).map_mem_cycles _⟩
  have hprod : (List.ofFn fun i : Fin n ↦
      Fedosov.of (isDGAlgebra k A) (differential k A (ι k A (a i)))).prod =
      Fedosov.of (isDGAlgebra k A)
        (List.ofFn fun i : Fin n ↦ differential k A (ι k A (a i))).prod := by
    have hcoe : ∀ z : (isDGAlgebra k A).cycles,
        IsDGAlgebra.cyclesFedosovAlgHom (isDGAlgebra k A) z =
          Fedosov.of (isDGAlgebra k A) (z : ⨁ m, UniversalForms k A m) :=
      fun _ ↦ Fedosov.ext (by simp)
    simpa only [c, hcoe, List.map_ofFn, Function.comp_def, SubmonoidClass.coe_list_prod] using
      (map_list_prod (IsDGAlgebra.cyclesFedosovAlgHom (isDGAlgebra k A)) c).symm
  exact ⟨by rw [hprod, LinearEquiv.symm_apply_apply, list_prod_differential_ι], hprod⟩

end Curvature

/-! ### Nontrivial separation and characteristic-free noncommutativity witnesses -/

section SeparationWitnesses

variable (k : Type uk) [CommRing k]

private noncomputable def twoFormEval {A : Type uA} [NonUnitalRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (f g : A →ₗ[k] k) :
    UniversalForms k A 2 →ₗ[k] k :=
  TensorProduct.lift <|
    (((LinearMap.mul k k).comp (Unitization.fstHom k A).toLinearMap).compl₂ <|
      PiTensorProduct.lift
        { toFun := fun v : Fin 2 → A ↦ f (v 0) * g (v 1)
          map_update_add' := fun v i x y ↦ by fin_cases i <;> simp [add_mul, mul_add]
          map_update_smul' := fun v i r x ↦ by
            fin_cases i <;> simp [smul_eq_mul, mul_assoc, mul_left_comm] })

private theorem twoFormEval_word {A : Type uA} [NonUnitalRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A]
    (f g : A →ₗ[k] k) (x : Unitization k A) (a b : A) :
    twoFormEval k f g (word k A x ![a, b]) = x.fst * f a * g b := by
  rw [twoFormEval, word_def, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, Unitization.fstHom_apply,
    PiTensorProduct.lift.tprod, LinearMap.mul_apply']
  exact (mul_assoc _ _ _).symm

variable [Nontrivial k]

/-- Over any nontrivial commutative ring `k`, `ι_k(1) ∘_F ι_k(1) ≠ ι_k(1 * 1)` on universal forms
of `A = k`, separating the Fedosov product from Connes' product on degree-zero forms. -/
theorem fedosovMul_ι_one_ne_ι_mul :
    fedosovMul (grading k k) (differential k k) (ι k k 1) (ι k k 1) ≠ ι k k (1 * 1) := fun h ↦ by
  have hzero : DirectSum.of (UniversalForms k k) 2 (word k k 1 ![1, 1]) = 0 := by
    rw [← ι_mul_sub_fedosovMul_eq_of_word k k 1 1, h, sub_self]
  have hcomp : word k k (1 : Unitization k k) ![(1 : k), 1] = 0 := by
    have happ := DFunLike.congr_fun hzero 2
    rwa [DirectSum.of_eq_same, DirectSum.zero_apply] at happ
  have heval := congrArg (twoFormEval k LinearMap.id LinearMap.id) hcomp
  rw [twoFormEval_word, map_zero] at heval
  simp only [Unitization.fst_one, LinearMap.id_apply, mul_one] at heval
  exact one_ne_zero heval

/-- Over any nontrivial commutative ring `k` (including characteristic `2`), `ι_{k[X]}(1)` and
`ι_{k[X]}(X)` fail to commute under the Fedosov product on universal forms of `Polynomial k`. -/
theorem fedosovMul_ι_one_X_ne_fedosovMul_ι_X_one :
    fedosovMul (grading k (Polynomial k)) (differential k (Polynomial k))
        (ι k (Polynomial k) 1) (ι k (Polynomial k) Polynomial.X) ≠
      fedosovMul (grading k (Polynomial k)) (differential k (Polynomial k))
        (ι k (Polynomial k) Polynomial.X) (ι k (Polynomial k) 1) := fun h ↦ by
  have hcurv1 := ι_mul_sub_fedosovMul_eq_of_word k (Polynomial k) 1 Polynomial.X
  have hcurv2 := ι_mul_sub_fedosovMul_eq_of_word k (Polynomial k) Polynomial.X 1
  rw [one_mul] at hcurv1; rw [mul_one, ← h] at hcurv2
  have heq_word : word k (Polynomial k) 1 ![1, Polynomial.X] =
      word k (Polynomial k) 1 ![Polynomial.X, 1] := by
    have happ := DFunLike.congr_fun (hcurv1.symm.trans hcurv2) 2
    rwa [DirectSum.of_eq_same, DirectSum.of_eq_same] at happ
  let ev0 : Polynomial k →ₗ[k] k := (Polynomial.aeval (0 : k)).toLinearMap
  let ev1 : Polynomial k →ₗ[k] k := (Polynomial.aeval (1 : k)).toLinearMap
  have heval := congrArg (twoFormEval k ev0 ev1) heq_word
  rw [twoFormEval_word, twoFormEval_word] at heval
  simp only [ev0, ev1, AlgHom.toLinearMap_apply, Unitization.fst_one, map_one,
    Polynomial.aeval_X, mul_one, mul_zero] at heval
  exact one_ne_zero heval

/-- Over any nontrivial commutative ring `k` (including characteristic `2`), the even Fedosov
algebra `Fedosov.evenSubalgebra (isDGAlgebra k (Polynomial k))` is noncommutative despite
`Polynomial k` being commutative. -/
theorem not_mul_comm_evenSubalgebra_polynomial :
    ¬ ∀ x y : Fedosov.evenSubalgebra (isDGAlgebra k (Polynomial k)), x * y = y * x := fun hcomm ↦ by
  let u : Fedosov.evenSubalgebra (isDGAlgebra k (Polynomial k)) :=
    ⟨Fedosov.of (isDGAlgebra k (Polynomial k)) (ι k (Polynomial k) 1),
      ι_mem_evenSubalgebra k (Polynomial k) 1⟩
  let v : Fedosov.evenSubalgebra (isDGAlgebra k (Polynomial k)) :=
    ⟨Fedosov.of (isDGAlgebra k (Polynomial k)) (ι k (Polynomial k) Polynomial.X),
      ι_mem_evenSubalgebra k (Polynomial k) Polynomial.X⟩
  have huv := congrArg (fun z : Fedosov.evenSubalgebra (isDGAlgebra k (Polynomial k)) ↦
    (Fedosov.of (isDGAlgebra k (Polynomial k))).symm (z : Fedosov (isDGAlgebra k (Polynomial k))))
    (hcomm u v)
  simp only [Subalgebra.coe_mul, Fedosov.of_symm_mul, LinearEquiv.symm_apply_apply, u, v] at huv
  exact fedosovMul_ι_one_X_ne_fedosovMul_ι_X_one k huv

end SeparationWitnesses

end UniversalForms

-- Sanity checks on `ℤ` and `ZMod 2`: non-Connes Fedosov multiplication and noncommutativity.
example :
    fedosovMul (TauCeti.UniversalForms.grading ℤ ℤ) (TauCeti.UniversalForms.differential ℤ ℤ)
        (TauCeti.UniversalForms.ι ℤ ℤ 1) (TauCeti.UniversalForms.ι ℤ ℤ 1) ≠
      TauCeti.UniversalForms.ι ℤ ℤ (1 * 1) :=
  UniversalForms.fedosovMul_ι_one_ne_ι_mul ℤ

example :
    ¬ ∀ x y : Fedosov.evenSubalgebra (TauCeti.UniversalForms.isDGAlgebra (ZMod 2)
        (Polynomial (ZMod 2))), x * y = y * x :=
  UniversalForms.not_mul_comm_evenSubalgebra_polynomial (ZMod 2)

end PaperLib.RingTheory.Noncommutative
