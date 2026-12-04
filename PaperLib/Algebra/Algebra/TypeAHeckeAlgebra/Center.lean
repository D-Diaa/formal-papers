/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
public import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Finite

import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.GroupAlgebra
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Eigenline

/-!
# Two-Strand Artin–Wedderburn Structure and Central Jucys–Murphy Invariants

This module develops the complete module, spectral, and semisimplicity structure of the two-strand
type-`A` Iwahori–Hecke algebra `TauCeti.TypeAHeckeAlgebra R q 2` over arbitrary commutative rings
`R`, together with the total additive and multiplicative Jucys–Murphy elements
`PaperLib.TypeAHeckeAlgebra.additiveJucysMurphySum` and
`PaperLib.TypeAHeckeAlgebra.jucysMurphyProd`, their universal centrality in
`Subalgebra.center R (TauCeti.TypeAHeckeAlgebra R q n)`, their eigenvalues under the index and sign
scalar characters, their group-algebra specialization to the all-transpositions class sum, and the
resulting free rank-`2` Jucys–Murphy basis of `TauCeti.TypeAHeckeAlgebra R q 2`.

## Main declarations

* `PaperLib.TypeAHeckeAlgebra.twoStrandLinearEquiv`, `PaperLib.TypeAHeckeAlgebra.twoStrandBasis`,
  `PaperLib.TypeAHeckeAlgebra.eq_canonicalTrace_smul_one_add_smul_T`,
  `PaperLib.TypeAHeckeAlgebra.finrank_twoStrand`: explicit coordinate equivalence
  `TypeAHeckeAlgebra R q 2 ≃ₗ[R] Fin 2 → R` via `canonicalTrace (permCoxeterSystem 2)` and free
  rank-`2` `R`-module basis `(1, T q 0)`.
* `PaperLib.TypeAHeckeAlgebra.wedderburnHomTwo`, `PaperLib.TypeAHeckeAlgebra.wedderburnInvTwo`,
  `PaperLib.TypeAHeckeAlgebra.wedderburnHomTwo_bijective_tfae`,
  `PaperLib.TypeAHeckeAlgebra.wedderburnAlgEquivTwo`: canonical two-strand Artin–Wedderburn
  homomorphism `TypeAHeckeAlgebra R q 2 →ₐ[R] R × R`, explicit orthogonal-idempotent inverse, and
  four-way `List.TFAE` unit criterion `IsUnit ((q : R) + ↑q⁻¹)` / `IsUnit ((q : R) ^ 2 + 1)`.
* `PaperLib.TypeAHeckeAlgebra.isSemisimpleRing_two_iff`,
  `PaperLib.TypeAHeckeAlgebra.isSemisimpleRing_two_iff_sq_add_one_ne_zero`,
  `PaperLib.TypeAHeckeAlgebra.T_zero_sub_q_ne_zero_two`,
  `PaperLib.TypeAHeckeAlgebra.T_zero_sub_q_sq_eq_zero_of_add_inv_eq_zero`: field semisimplicity
  criterion `IsSemisimpleRing (TypeAHeckeAlgebra K q 2) ↔ (q : K) + ↑q⁻¹ ≠ 0` and nonzero
  square-zero nilpotent witness `T q 0 - q • 1` at `q + q⁻¹ = 0`.
* `PaperLib.TypeAHeckeAlgebra.additiveJucysMurphySum`,
  `PaperLib.TypeAHeckeAlgebra.jucysMurphyProd`,
  `PaperLib.TypeAHeckeAlgebra.commute_additiveJucysMurphySum`,
  `PaperLib.TypeAHeckeAlgebra.additiveJucysMurphySum_mem_center`,
  `PaperLib.TypeAHeckeAlgebra.commute_jucysMurphyProd`,
  `PaperLib.TypeAHeckeAlgebra.jucysMurphyProd_mem_center`: total additive sum
  `∑ k : Fin n, additiveJucysMurphy q k` and ordered multiplicative product of `jucysMurphy q k`,
  tower step recurrences, invertibility, and universal centrality over every commutative ring.
* `PaperLib.TypeAHeckeAlgebra.indexCharacter_toInfinite_additiveJucysMurphySum`,
  `PaperLib.TypeAHeckeAlgebra.signCharacter_toInfinite_additiveJucysMurphySum`,
  `PaperLib.TypeAHeckeAlgebra.indexCharacter_toInfinite_jucysMurphyProd`,
  `PaperLib.TypeAHeckeAlgebra.signCharacter_toInfinite_jucysMurphyProd`,
  `PaperLib.TypeAHeckeAlgebra.groupAlgebraEquiv_additiveJucysMurphySum`,
  `PaperLib.TypeAHeckeAlgebra.groupAlgebraEquiv_one_additiveJucysMurphySum`: scalar-character
  eigenvalues and group-algebra all-transpositions class-sum specialization.
* `PaperLib.TypeAHeckeAlgebra.additiveJucysMurphySum_two`,
  `PaperLib.TypeAHeckeAlgebra.jucysMurphyProd_two`,
  `PaperLib.TypeAHeckeAlgebra.twoStrandJucysMurphyLinearEquiv`,
  `PaperLib.TypeAHeckeAlgebra.twoStrandJucysMurphyBasis`,
  `PaperLib.TypeAHeckeAlgebra.center_two_eq_top`,
  `PaperLib.TypeAHeckeAlgebra.twoStrandCenterBasis`: explicit two-strand evaluations and free
  rank-`2` Jucys–Murphy basis `(1, additiveJucysMurphySum q 2)` of `TypeAHeckeAlgebra R q 2` and
  `Subalgebra.center R (TypeAHeckeAlgebra R q 2)`.
-/

public section

namespace PaperLib

namespace TypeAHeckeAlgebra

open TauCeti TauCeti.TypeAHeckeAlgebra

/-! ### 1. Two-strand basis, Artin–Wedderburn decomposition, and field semisimplicity -/

section WedderburnTwo

variable {R : Type*} [CommRing R]

private theorem canonicalTrace_T_zero_mul_T_zero (q : Rˣ) :
    canonicalTrace (permCoxeterSystem 2) (T q 0 * T q 0) = 1 := by
  rw [T_mul_self]
  simp

private theorem canonicalTrace_T_zero_mul_smul_one_add_smul_T (q : Rˣ) (c₀ c₁ : R) :
    canonicalTrace (permCoxeterSystem 2)
      (T q 0 * (c₀ • (1 : TypeAHeckeAlgebra R q 2) + c₁ • T q 0)) = c₁ := by
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, map_add, map_smul, map_smul,
    canonicalTrace_T, canonicalTrace_T_zero_mul_T_zero, smul_zero, zero_add, smul_eq_mul,
    mul_one]

private theorem exists_eq_smul_one_add_smul_T (q : Rˣ) (x : TypeAHeckeAlgebra R q 2) :
    ∃ c₀ c₁ : R, x = c₀ • (1 : TypeAHeckeAlgebra R q 2) + c₁ • T q 0 := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (n := 2) q)) := by
    rw [adjoin_range_T]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hy =>
    obtain ⟨i, rfl⟩ := hy
    fin_cases i
    exact ⟨0, 1, by simp⟩
  | algebraMap r =>
    exact ⟨r, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add y z _ _ hy hz =>
    obtain ⟨a₁, b₁, rfl⟩ := hy
    obtain ⟨a₂, b₂, rfl⟩ := hz
    exact ⟨a₁ + a₂, b₁ + b₂, by simp [add_smul, add_add_add_comm]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a₁, b₁, rfl⟩ := hy
    obtain ⟨a₂, b₂, rfl⟩ := hz
    refine ⟨a₁ * a₂ + b₁ * b₂, a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * ((q : R) - ↑q⁻¹), ?_⟩
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      T_mul_self, smul_add, smul_smul]
    module

/-- Every element `x : TypeAHeckeAlgebra R q 2` decomposes in the basis `(1, T q 0)` with
coordinates extracted by `canonicalTrace (permCoxeterSystem 2) x` and
`canonicalTrace (permCoxeterSystem 2) (T q 0 * x)`. -/
theorem eq_canonicalTrace_smul_one_add_smul_T (q : Rˣ) (x : TypeAHeckeAlgebra R q 2) :
    x = canonicalTrace (permCoxeterSystem 2) x • 1 +
      canonicalTrace (permCoxeterSystem 2) (T q 0 * x) • T q 0 := by
  obtain ⟨c₀, c₁, rfl⟩ := exists_eq_smul_one_add_smul_T q x
  rw [canonicalTrace_T_zero_mul_smul_one_add_smul_T]
  simp

/-- Two `R`-linear combinations of `1` and `T q 0` in `TypeAHeckeAlgebra R q 2` are equal if and
only if both scalar coefficients coincide. -/
@[simp, grind =]
theorem twoStrand_smul_one_add_smul_T_eq_iff (q : Rˣ) (a₁ b₁ a₂ b₂ : R) :
    a₁ • (1 : TypeAHeckeAlgebra R q 2) + b₁ • T q 0 = a₂ • 1 + b₂ • T q 0 ↔
      a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg (canonicalTrace (permCoxeterSystem 2)) h, ?_⟩, ?_⟩
  · have h₁ := congrArg (fun x ↦ canonicalTrace (permCoxeterSystem 2) (T q 0 * x)) h
    simpa only [canonicalTrace_T_zero_mul_smul_one_add_smul_T] using h₁
  · rintro ⟨rfl, rfl⟩; rfl

variable (R) in
/-- Explicit `R`-linear isomorphism `TypeAHeckeAlgebra R q 2 ≃ₗ[R] Fin 2 → R` extracting the
canonical-trace coordinates `0 ↦ canonicalTrace (permCoxeterSystem 2) x` and
`1 ↦ canonicalTrace (permCoxeterSystem 2) (T q 0 * x)`, with inverse `v ↦ v 0 • 1 + v 1 • T q 0`.
-/
noncomputable def twoStrandLinearEquiv (q : Rˣ) :
    TypeAHeckeAlgebra R q 2 ≃ₗ[R] Fin 2 → R where
  toFun x i :=
    match i with
    | ⟨0, _⟩ => canonicalTrace (permCoxeterSystem 2) x
    | ⟨1, _⟩ => canonicalTrace (permCoxeterSystem 2) (T q 0 * x)
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by ext i; fin_cases i <;> simp
  invFun v := v 0 • 1 + v 1 • T q 0
  left_inv x := (eq_canonicalTrace_smul_one_add_smul_T q x).symm
  right_inv v := by
    ext i
    fin_cases i
    · simp
    · exact canonicalTrace_T_zero_mul_smul_one_add_smul_T q (v 0) (v 1)

/-- The `0`-coordinate of `twoStrandLinearEquiv R q x` is
`canonicalTrace (permCoxeterSystem 2) x`. -/
@[simp, grind =]
theorem twoStrandLinearEquiv_apply_zero (q : Rˣ) (x : TypeAHeckeAlgebra R q 2) :
    twoStrandLinearEquiv R q x 0 = canonicalTrace (permCoxeterSystem 2) x := by rfl

/-- The `1`-coordinate of `twoStrandLinearEquiv R q x` is
`canonicalTrace (permCoxeterSystem 2) (T q 0 * x)`. -/
@[simp, grind =]
theorem twoStrandLinearEquiv_apply_one (q : Rˣ) (x : TypeAHeckeAlgebra R q 2) :
    twoStrandLinearEquiv R q x 1 = canonicalTrace (permCoxeterSystem 2) (T q 0 * x) := by rfl

/-- The inverse of `twoStrandLinearEquiv R q` sends `v` to `v 0 • 1 + v 1 • T q 0`. -/
@[simp, grind =]
theorem twoStrandLinearEquiv_symm_apply (q : Rˣ) (v : Fin 2 → R) :
    (twoStrandLinearEquiv R q).symm v = v 0 • 1 + v 1 • T q 0 := by rfl

variable (R) in
/-- Canonical free `R`-module basis `(1, T q 0)` of the two-strand Hecke algebra
`TypeAHeckeAlgebra R q 2`, constructed via `twoStrandLinearEquiv R q`. -/
noncomputable def twoStrandBasis (q : Rˣ) :
    Module.Basis (Fin 2) R (TypeAHeckeAlgebra R q 2) :=
  Module.Basis.ofEquivFun (twoStrandLinearEquiv R q)

/-- Definitional unfolding of `twoStrandBasis` in terms of `twoStrandLinearEquiv`. -/
theorem twoStrandBasis_def (q : Rˣ) :
    twoStrandBasis R q = Module.Basis.ofEquivFun (twoStrandLinearEquiv R q) := by rfl

/-- The zeroth basis vector of `twoStrandBasis R q` is `1`. -/
@[simp, grind =]
theorem twoStrandBasis_zero (q : Rˣ) : twoStrandBasis R q 0 = 1 := by
  simp [twoStrandBasis_def]

/-- The first basis vector of `twoStrandBasis R q` is the crossing generator `T q 0`. -/
@[simp, grind =]
theorem twoStrandBasis_one (q : Rˣ) : twoStrandBasis R q 1 = T q 0 := by
  simp [twoStrandBasis_def]

/-- The `0`-coordinate of `x` in `twoStrandBasis R q` is
`canonicalTrace (permCoxeterSystem 2) x`. -/
@[simp, grind =]
theorem twoStrandBasis_repr_zero (q : Rˣ) (x : TypeAHeckeAlgebra R q 2) :
    (twoStrandBasis R q).repr x 0 = canonicalTrace (permCoxeterSystem 2) x := by
  simp [twoStrandBasis_def]

/-- The `1`-coordinate of `x` in `twoStrandBasis R q` is
`canonicalTrace (permCoxeterSystem 2) (T q 0 * x)`. -/
@[simp, grind =]
theorem twoStrandBasis_repr_one (q : Rˣ) (x : TypeAHeckeAlgebra R q 2) :
    (twoStrandBasis R q).repr x 1 = canonicalTrace (permCoxeterSystem 2) (T q 0 * x) := by
  simp [twoStrandBasis_def]

/-- The two-strand Hecke algebra `TypeAHeckeAlgebra R q 2` is a finitely generated `R`-module. -/
scoped instance instModuleFiniteTwo (q : Rˣ) : Module.Finite R (TypeAHeckeAlgebra R q 2) :=
  Module.Finite.of_basis (twoStrandBasis R q)

/-- Over any nontrivial commutative ring `R`, the two-strand Hecke algebra
`TypeAHeckeAlgebra R q 2` has finite rank `2`. -/
@[simp]
theorem finrank_twoStrand [Nontrivial R] (q : Rˣ) :
    Module.finrank R (TypeAHeckeAlgebra R q 2) = 2 := by
  rw [Module.finrank_eq_card_basis (twoStrandBasis R q), Fintype.card_fin]

/-- Canonical two-strand Artin–Wedderburn `R`-algebra homomorphism
`TypeAHeckeAlgebra R q 2 →ₐ[R] R × R` pairing the index character `T q 0 ↦ q` and sign character
`T q 0 ↦ -q⁻¹`. -/
def wedderburnHomTwo (q : Rˣ) : TypeAHeckeAlgebra R q 2 →ₐ[R] R × R :=
  ((InfiniteTypeAHeckeAlgebra.indexCharacter R q).comp (toInfinite R q 2)).prod
    ((InfiniteTypeAHeckeAlgebra.signCharacter R q).comp (toInfinite R q 2))

/-- Definitional unfolding of `wedderburnHomTwo` as the product of the index and sign characters
pulled back along `toInfinite R q 2`. -/
theorem wedderburnHomTwo_def (q : Rˣ) :
    wedderburnHomTwo q =
      ((InfiniteTypeAHeckeAlgebra.indexCharacter R q).comp (toInfinite R q 2)).prod
        ((InfiniteTypeAHeckeAlgebra.signCharacter R q).comp (toInfinite R q 2)) := by rfl

/-- First projection of `wedderburnHomTwo q x`: the index character evaluated on `toInfinite`. -/
@[simp, grind =]
theorem wedderburnHomTwo_fst (q : Rˣ) (x : TypeAHeckeAlgebra R q 2) :
    (wedderburnHomTwo q x).1 =
      InfiniteTypeAHeckeAlgebra.indexCharacter R q (toInfinite R q 2 x) := by rfl

/-- Second projection of `wedderburnHomTwo q x`: the sign character evaluated on `toInfinite`. -/
@[simp, grind =]
theorem wedderburnHomTwo_snd (q : Rˣ) (x : TypeAHeckeAlgebra R q 2) :
    (wedderburnHomTwo q x).2 =
      InfiniteTypeAHeckeAlgebra.signCharacter R q (toInfinite R q 2 x) := by rfl

/-- `wedderburnHomTwo q` sends the generator `T q 0` to `(q, -q⁻¹)`. -/
@[simp, grind =]
theorem wedderburnHomTwo_T_zero (q : Rˣ) :
    wedderburnHomTwo q (T q 0) = ((q : R), -(↑q⁻¹ : R)) := by
  ext <;> simp

/-- Action of `wedderburnHomTwo q` on an explicit basis combination `c₀ • 1 + c₁ • T q 0`. -/
theorem wedderburnHomTwo_smul_one_add_smul_T (q : Rˣ) (c₀ c₁ : R) :
    wedderburnHomTwo q (c₀ • 1 + c₁ • T q 0) =
      (c₀ + c₁ * (q : R), c₀ - c₁ * (↑q⁻¹ : R)) := by
  ext <;> simp [sub_eq_add_neg]

/-- Candidate inverse map `R × R → TypeAHeckeAlgebra R q 2` for `wedderburnHomTwo q`, parameterized
by a scalar `v : R` playing the role of `(q + q⁻¹)⁻¹`. -/
def wedderburnInvTwo (q : Rˣ) (v : R) (p : R × R) : TypeAHeckeAlgebra R q 2 :=
  (v * (p.1 * (↑q⁻¹ : R) + p.2 * (q : R))) • 1 + (v * (p.1 - p.2)) • T q 0

/-- Definitional unfolding of `wedderburnInvTwo` in the basis `(1, T q 0)`. -/
theorem wedderburnInvTwo_def (q : Rˣ) (v : R) (p : R × R) :
    wedderburnInvTwo q v p =
      (v * (p.1 * (↑q⁻¹ : R) + p.2 * (q : R))) • 1 + (v * (p.1 - p.2)) • T q 0 := by rfl

/-- Orthogonal-idempotent expansion of `wedderburnInvTwo q v p` along the row and column
eigen-elements `T q 0 + q⁻¹ • 1` and `q • 1 - T q 0`. -/
theorem wedderburnInvTwo_eq_idempotent_sum (q : Rˣ) (v : R) (p : R × R) :
    wedderburnInvTwo q v p =
      (p.1 * v) • (T q 0 + (↑q⁻¹ : R) • 1) + (p.2 * v) • ((q : R) • 1 - T q 0) := by
  rw [wedderburnInvTwo_def]
  simp only [smul_add, smul_sub, smul_smul]
  module

/-- When `((q : R) + ↑q⁻¹) * v = 1`, `wedderburnInvTwo q v` is a right inverse to
`wedderburnHomTwo q`. -/
theorem wedderburnHomTwo_wedderburnInvTwo {q : Rˣ} {v : R}
    (hv : ((q : R) + ↑q⁻¹) * v = 1) (p : R × R) :
    wedderburnHomTwo q (wedderburnInvTwo q v p) = p := by
  rw [wedderburnInvTwo_def, wedderburnHomTwo_smul_one_add_smul_T]
  ext
  · dsimp
    linear_combination p.1 * hv
  · dsimp
    linear_combination p.2 * hv

/-- When `((q : R) + ↑q⁻¹) * v = 1`, `wedderburnInvTwo q v` is a left inverse to
`wedderburnHomTwo q`. -/
theorem wedderburnInvTwo_wedderburnHomTwo {q : Rˣ} {v : R}
    (hv : ((q : R) + ↑q⁻¹) * v = 1) (x : TypeAHeckeAlgebra R q 2) :
    wedderburnInvTwo q v (wedderburnHomTwo q x) = x := by
  rw [eq_canonicalTrace_smul_one_add_smul_T q x, wedderburnHomTwo_smul_one_add_smul_T,
    wedderburnInvTwo_def, twoStrand_smul_one_add_smul_T_eq_iff]
  set c₀ := canonicalTrace (permCoxeterSystem 2) x
  set c₁ := canonicalTrace (permCoxeterSystem 2) (T q 0 * x)
  constructor
  · linear_combination c₀ * hv
  · linear_combination c₁ * hv

/-- Since `q` is a unit and `q ^ 2 + 1 = q * (q + q⁻¹)`, `q ^ 2 + 1` is a unit in `R` if and only
if `q + q⁻¹` is a unit in `R`. -/
theorem isUnit_sq_add_one_iff_isUnit_add_inv (q : Rˣ) :
    IsUnit ((q : R) ^ 2 + 1) ↔ IsUnit ((q : R) + ↑q⁻¹) := by
  have hfac : (q : R) ^ 2 + 1 = (q : R) * ((q : R) + ↑q⁻¹) := by
    linear_combination -q.mul_inv
  rw [hfac, IsUnit.mul_iff]
  exact ⟨And.right, fun h ↦ ⟨q.isUnit, h⟩⟩

/-- Four-way Artin–Wedderburn equivalence for `TypeAHeckeAlgebra R q 2`: `wedderburnHomTwo q` is
bijective, `wedderburnHomTwo q` is surjective, `(q : R) + ↑q⁻¹` is a unit in `R`, and
`(q : R) ^ 2 + 1` is a unit in `R`. -/
theorem wedderburnHomTwo_bijective_tfae (q : Rˣ) :
    [Function.Bijective (wedderburnHomTwo q),
      Function.Surjective (wedderburnHomTwo q),
      IsUnit ((q : R) + ↑q⁻¹),
      IsUnit ((q : R) ^ 2 + 1)].TFAE := by
  tfae_have 1 → 2 := Function.Bijective.surjective
  tfae_have 2 → 3 := by
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj (1, 0)
    rw [eq_canonicalTrace_smul_one_add_smul_T q x, wedderburnHomTwo_smul_one_add_smul_T,
      Prod.mk.injEq] at hx
    refine isUnit_iff_exists_inv.mpr ⟨canonicalTrace (permCoxeterSystem 2) (T q 0 * x), ?_⟩
    linear_combination hx.1 - hx.2
  tfae_have 3 ↔ 4 := (isUnit_sq_add_one_iff_isUnit_add_inv q).symm
  tfae_have 3 → 1 := by
    rintro ⟨u, hu⟩
    have hv : ((q : R) + ↑q⁻¹) * (u⁻¹ : Rˣ) = 1 := by simpa only [← hu] using u.mul_inv
    exact Function.bijective_iff_has_inverse.mpr ⟨wedderburnInvTwo q (u⁻¹ : Rˣ),
      wedderburnInvTwo_wedderburnHomTwo hv, wedderburnHomTwo_wedderburnInvTwo hv⟩
  tfae_finish

/-- `wedderburnHomTwo q` is bijective if and only if `(q : R) + ↑q⁻¹` is a unit in `R`. -/
@[simp, grind =]
theorem bijective_wedderburnHomTwo_iff_isUnit_add_inv (q : Rˣ) :
    Function.Bijective (wedderburnHomTwo q) ↔ IsUnit ((q : R) + ↑q⁻¹) :=
  (wedderburnHomTwo_bijective_tfae q).out 1 3

/-- `wedderburnHomTwo q` is bijective if and only if `(q : R) ^ 2 + 1` is a unit in `R`. -/
@[grind =]
theorem bijective_wedderburnHomTwo_iff_isUnit_sq_add_one (q : Rˣ) :
    Function.Bijective (wedderburnHomTwo q) ↔ IsUnit ((q : R) ^ 2 + 1) :=
  (wedderburnHomTwo_bijective_tfae q).out 1 4

/-- `wedderburnHomTwo q` is surjective if and only if `(q : R) + ↑q⁻¹` is a unit in `R`. -/
@[simp, grind =]
theorem surjective_wedderburnHomTwo_iff_isUnit_add_inv (q : Rˣ) :
    Function.Surjective (wedderburnHomTwo q) ↔ IsUnit ((q : R) + ↑q⁻¹) :=
  (wedderburnHomTwo_bijective_tfae q).out 2 3

/-- Explicit two-strand Artin–Wedderburn `R`-algebra isomorphism
`TypeAHeckeAlgebra R q 2 ≃ₐ[R] R × R` when `(q : R) + ↑q⁻¹` is a unit in `R`. -/
noncomputable def wedderburnAlgEquivTwo {q : Rˣ} (h : IsUnit ((q : R) + ↑q⁻¹)) :
    TypeAHeckeAlgebra R q 2 ≃ₐ[R] R × R :=
  AlgEquiv.ofLinearEquiv
    { (wedderburnHomTwo q).toLinearMap with
      invFun := wedderburnInvTwo q (Ring.inverse ((q : R) + ↑q⁻¹))
      left_inv := wedderburnInvTwo_wedderburnHomTwo (Ring.mul_inverse_cancel _ h)
      right_inv := wedderburnHomTwo_wedderburnInvTwo (Ring.mul_inverse_cancel _ h) }
    (map_one (wedderburnHomTwo q)) (map_mul (wedderburnHomTwo q))

/-- Forward evaluation of `wedderburnAlgEquivTwo`. -/
@[simp, grind =]
theorem wedderburnAlgEquivTwo_apply {q : Rˣ} (h : IsUnit ((q : R) + ↑q⁻¹))
    (x : TypeAHeckeAlgebra R q 2) :
    wedderburnAlgEquivTwo h x = wedderburnHomTwo q x := by rfl

/-- Inverse evaluation of `wedderburnAlgEquivTwo` via `wedderburnInvTwo`. -/
@[simp, grind =]
theorem wedderburnAlgEquivTwo_symm_apply {q : Rˣ} (h : IsUnit ((q : R) + ↑q⁻¹))
    (p : R × R) :
    (wedderburnAlgEquivTwo h).symm p =
      wedderburnInvTwo q (Ring.inverse ((q : R) + ↑q⁻¹)) p := by rfl

/-- Over any nontrivial commutative ring `R`, the element `T q 0 - q • 1` in
`TypeAHeckeAlgebra R q 2` is nonzero. -/
theorem T_zero_sub_q_ne_zero_two [Nontrivial R] (q : Rˣ) :
    T (n := 2) q 0 - (q : R) • 1 ≠ 0 := by
  intro h
  have h1 := congrArg (fun x ↦ canonicalTrace (permCoxeterSystem 2) (T q 0 * x)) h
  simp [mul_sub] at h1

/-- At a singular parameter satisfying `(q : R) + ↑q⁻¹ = 0` (that is, `q ^ 2 = -1`), the element
`T q 0 - q • 1` in `TypeAHeckeAlgebra R q 2` is square-zero. -/
theorem T_zero_sub_q_sq_eq_zero_of_add_inv_eq_zero {q : Rˣ} (h : (q : R) + ↑q⁻¹ = 0) :
    (T (n := 2) q 0 - (q : R) • 1) ^ 2 = 0 := by
  have hinv : (↑q⁻¹ : R) = -(q : R) := eq_neg_of_add_eq_zero_right h
  have hfact := T_sub_algebraMap_mul_T_add_algebraMap_eq_zero (R := R) (q := q) (n := 2) 0
  simpa only [sq, Algebra.algebraMap_eq_smul_one, hinv, neg_smul, ← sub_eq_add_neg] using hfact

end WedderburnTwo

section SemisimpleTwo

/-- Over any field `K` and unit `q : Kˣ`, the two-strand Hecke algebra
`TypeAHeckeAlgebra K q 2` is a semisimple ring if and only if `(q : K) + ↑q⁻¹ ≠ 0`. -/
theorem isSemisimpleRing_two_iff {K : Type*} [Field K] (q : Kˣ) :
    IsSemisimpleRing (TypeAHeckeAlgebra K q 2) ↔ (q : K) + ↑q⁻¹ ≠ 0 := by
  constructor
  · intro hss h0
    have huniv :
        (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, (permCoxeterSystem 2).simple 0} := by
      have hcard : ({1, (permCoxeterSystem 2).simple 0} : Finset (Equiv.Perm (Fin 2))).card =
          Fintype.card (Equiv.Perm (Fin 2)) := by
        rw [Finset.card_pair ((permCoxeterSystem 2).simple_ne_one 0).symm, Fintype.card_perm,
          Fintype.card_fin]
        rfl
      exact (Finset.eq_univ_of_card _ hcard).symm
    have hne := sum_pow_length_ne_zero_of_isSemisimpleRing
      (K := K) (q := q) (cs := permCoxeterSystem 2)
    change (∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin 2))),
      (q : K) ^ (2 * (permCoxeterSystem 2).length w)) ≠ 0 at hne
    rw [huniv, Finset.sum_pair ((permCoxeterSystem 2).simple_ne_one 0).symm,
      (permCoxeterSystem 2).length_one, (permCoxeterSystem 2).length_simple] at hne
    apply hne
    have hq : (q : K) * ↑q⁻¹ = 1 := q.mul_inv
    linear_combination (q : K) * h0 - hq
  · intro hne
    exact (wedderburnAlgEquivTwo hne.isUnit).toRingEquiv.isSemisimpleRing_iff.mpr inferInstance

/-- Over any field `K` and unit `q : Kˣ`, the two-strand Hecke algebra
`TypeAHeckeAlgebra K q 2` is a semisimple ring if and only if `(q : K) ^ 2 + 1 ≠ 0`. -/
theorem isSemisimpleRing_two_iff_sq_add_one_ne_zero {K : Type*} [Field K] (q : Kˣ) :
    IsSemisimpleRing (TypeAHeckeAlgebra K q 2) ↔ (q : K) ^ 2 + 1 ≠ 0 := by
  rw [isSemisimpleRing_two_iff, ← isUnit_iff_ne_zero, ← isUnit_iff_ne_zero,
    isUnit_sq_add_one_iff_isUnit_add_inv]

/-- Positive non-vacuity witness over `ℚ`: at `q = 1`, `TypeAHeckeAlgebra ℚ 1 2` is semisimple. -/
theorem isSemisimpleRing_two_one_rat :
    IsSemisimpleRing (TypeAHeckeAlgebra ℚ 1 2) := by
  rw [isSemisimpleRing_two_iff]
  norm_num

/-- Negative non-vacuity witness over `ZMod 5`: at `q = 2` (where `2 + 2⁻¹ = 2 + 3 = 0` in
`ZMod 5`), `TypeAHeckeAlgebra (ZMod 5) q 2` is not semisimple. -/
theorem not_isSemisimpleRing_two_zmod_five :
    ¬ IsSemisimpleRing
      (TypeAHeckeAlgebra (ZMod 5) ⟨(2 : ZMod 5), (3 : ZMod 5), rfl, rfl⟩ 2) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [isSemisimpleRing_two_iff]
  decide

/-- Negative non-vacuity witness over `ℤ`: at `q = 1` (where `1 + 1 = 2 ∉ ℤˣ`),
`wedderburnHomTwo (1 : ℤˣ)` is not bijective. -/
theorem not_bijective_wedderburnHomTwo_one_int :
    ¬ Function.Bijective (wedderburnHomTwo (1 : ℤˣ)) := by
  rw [bijective_wedderburnHomTwo_iff_isUnit_add_inv]
  norm_num [Int.isUnit_iff]

end SemisimpleTwo

/-! ### 2. Total additive and multiplicative Jucys–Murphy central invariants -/

section TotalJucysMurphy

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

variable (q n) in
/-- The total additive Jucys–Murphy element `L_tot^(n) = ∑ k : Fin n, additiveJucysMurphy q k` in
the finite `n`-strand Hecke algebra `TypeAHeckeAlgebra R q n`. -/
noncomputable def additiveJucysMurphySum : TypeAHeckeAlgebra R q n :=
  ∑ k : Fin n, additiveJucysMurphy q k

/-- Definitional unfolding of `additiveJucysMurphySum`. -/
theorem additiveJucysMurphySum_def (q : Rˣ) (n : ℕ) :
    additiveJucysMurphySum (R := R) q n = ∑ k : Fin n, additiveJucysMurphy q k := by rfl

variable (q n) in
/-- The total multiplicative Jucys–Murphy element `J_prod^(n)` in `TypeAHeckeAlgebra R q n`,
defined as the ordered product `(List.ofFn (jucysMurphy q)).prod` of the pairwise commuting
normalized Jucys–Murphy elements `J_0, …, J_{n-1}`. -/
noncomputable def jucysMurphyProd : TypeAHeckeAlgebra R q n :=
  (List.ofFn (jucysMurphy q : Fin n → TypeAHeckeAlgebra R q n)).prod

/-- Definitional unfolding of `jucysMurphyProd`. -/
theorem jucysMurphyProd_def (q : Rˣ) (n : ℕ) :
    jucysMurphyProd (R := R) q n =
      (List.ofFn (jucysMurphy q : Fin n → TypeAHeckeAlgebra R q n)).prod := by rfl

/-- Pairwise commutativity of the normalized Jucys–Murphy family `jucysMurphy q` on any subset
`s : Set (Fin n)`, packaged for `Finset.noncommProd`. -/
theorem pairwise_commute_jucysMurphy (s : Set (Fin n)) :
    s.Pairwise (Function.onFun Commute (jucysMurphy (R := R) q)) :=
  fun i _ j _ _ ↦ commute_jucysMurphy i j

/-- Identification of `jucysMurphyProd q n` with the unordered `Finset.noncommProd` over
`Finset.univ : Finset (Fin n)` using pairwise commutativity `commute_jucysMurphy`. -/
theorem jucysMurphyProd_eq_noncommProd (q : Rˣ) (n : ℕ) :
    jucysMurphyProd (R := R) q n =
      Finset.univ.noncommProd (jucysMurphy q) (pairwise_commute_jucysMurphy _) := by
  have huniv : (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset := by
    ext i; simp
  have hcongr :
      Finset.univ.noncommProd (jucysMurphy (R := R) q) (pairwise_commute_jucysMurphy _) =
        (List.finRange n).toFinset.noncommProd (jucysMurphy q)
          (pairwise_commute_jucysMurphy _) := by
    congr 1
  rw [hcongr, Finset.noncommProd_toFinset _ _ _ (List.nodup_finRange n),
    jucysMurphyProd_def, List.ofFn_eq_map]

/-- On `0` strands, the total additive Jucys–Murphy element is `0`. -/
@[simp, grind =]
theorem additiveJucysMurphySum_zero (q : Rˣ) :
    additiveJucysMurphySum (R := R) q 0 = 0 := by
  simp [additiveJucysMurphySum_def]

/-- On `1` strand, the total additive Jucys–Murphy element is `L_0 = 0`. -/
@[simp, grind =]
theorem additiveJucysMurphySum_one (q : Rˣ) :
    additiveJucysMurphySum (R := R) q 1 = 0 := by
  simp [additiveJucysMurphySum_def]

/-- Tower step recurrence for the total additive Jucys–Murphy element:
`additiveJucysMurphySum q (n + 1) = strandIncl R q n (additiveJucysMurphySum q n) + L_n`. -/
theorem additiveJucysMurphySum_succ (q : Rˣ) (n : ℕ) :
    additiveJucysMurphySum (R := R) q (n + 1) =
      strandIncl R q n (additiveJucysMurphySum q n) +
        additiveJucysMurphy q (Fin.last n) := by
  simp only [additiveJucysMurphySum_def, Fin.sum_univ_castSucc, map_sum,
    strandIncl_additiveJucysMurphy]

/-- On `0` strands, the total multiplicative Jucys–Murphy element is `1`. -/
@[simp, grind =]
theorem jucysMurphyProd_zero (q : Rˣ) :
    jucysMurphyProd (R := R) q 0 = 1 := by
  simp [jucysMurphyProd_def]

/-- On `1` strand, the total multiplicative Jucys–Murphy element is `J_0 = 1`. -/
@[simp, grind =]
theorem jucysMurphyProd_one (q : Rˣ) :
    jucysMurphyProd (R := R) q 1 = 1 := by
  simp [jucysMurphyProd_def]

/-- Tower step recurrence for the total multiplicative Jucys–Murphy element:
`jucysMurphyProd q (n + 1) = strandIncl R q n (jucysMurphyProd q n) * J_n`. -/
theorem jucysMurphyProd_succ (q : Rˣ) (n : ℕ) :
    jucysMurphyProd (R := R) q (n + 1) =
      strandIncl R q n (jucysMurphyProd q n) * jucysMurphy q (Fin.last n) := by
  rw [jucysMurphyProd_def, List.ofFn_succ', List.prod_concat, jucysMurphyProd_def,
    map_list_prod, List.map_ofFn]
  congr 1
  exact congrArg List.prod
    (congrArg List.ofFn (funext fun i ↦ (strandIncl_jucysMurphy i).symm))

/-- The total multiplicative Jucys–Murphy element `jucysMurphyProd q n` is a unit in
`TypeAHeckeAlgebra R q n` for every `n : ℕ`. -/
theorem isUnit_jucysMurphyProd (q : Rˣ) :
    ∀ n : ℕ, IsUnit (jucysMurphyProd (R := R) q n)
  | 0 => by rw [jucysMurphyProd_zero]; exact isUnit_one
  | n + 1 => by
    rw [jucysMurphyProd_succ]
    exact ((isUnit_jucysMurphyProd q n).map (strandIncl R q n)).mul (isUnit_jucysMurphy _)

/-- A simple generator `T q i` commutes with the normalized Jucys–Murphy element `jucysMurphy q k`
whenever `i` does not cross strand `k` (`(i : ℕ) + 1 < k` or `(k : ℕ) < i`). -/
theorem commute_T_jucysMurphy {i : Fin (n - 1)} {k : Fin n}
    (h : (i : ℕ) + 1 < k ∨ (k : ℕ) < i) :
    Commute (T (R := R) q i) (jucysMurphy q k) := by
  apply toInfinite_injective R q n
  simpa only [map_mul, toInfinite_T, toInfinite_jucysMurphy] using
    (InfiniteTypeAHeckeAlgebra.commute_T_jucysMurphy (q := q) h).eq

/-- A simple generator `T q i` on `n + 1` strands commutes with the two-strand product
`jucysMurphy q i.castSucc * jucysMurphy q i.succ` of the two strands it crosses. -/
theorem commute_T_jucysMurphy_mul_succ (i : Fin n) :
    Commute (T (R := R) (n := n + 1) q i)
      (jucysMurphy q i.castSucc * jucysMurphy q i.succ) := by
  apply toInfinite_injective R q (n + 1)
  simpa only [map_mul, toInfinite_T, toInfinite_jucysMurphy, Fin.val_castSucc,
    Fin.val_succ] using
    (InfiniteTypeAHeckeAlgebra.commute_T_jucysMurphy_mul (q := q) i).eq

/-- On two strands, `additiveJucysMurphySum q 2` equals `(↑q⁻¹ : R) • T q 0`. -/
theorem additiveJucysMurphySum_two (q : Rˣ) :
    additiveJucysMurphySum (R := R) q 2 = (↑q⁻¹ : R) • T q 0 := by
  rw [additiveJucysMurphySum_succ, additiveJucysMurphySum_one, map_zero, zero_add]
  change additiveJucysMurphy q ⟨1, by omega⟩ = _
  rw [additiveJucysMurphy_succ 0 (by omega)]
  change T q 0 * additiveJucysMurphy q 0 * T q 0 + (↑q⁻¹ : R) • T q 0 = _
  rw [additiveJucysMurphy_zero, mul_zero, zero_mul, zero_add]

/-- On two strands, `jucysMurphyProd q 2` equals `((q : R) - ↑q⁻¹) • T q 0 + 1`. -/
theorem jucysMurphyProd_two (q : Rˣ) :
    jucysMurphyProd (R := R) q 2 = ((q : R) - ↑q⁻¹) • T q 0 + 1 := by
  rw [jucysMurphyProd_succ, jucysMurphyProd_one, map_one, one_mul]
  change jucysMurphy q ⟨1, by omega⟩ = _
  rw [jucysMurphy_succ 0 (by omega)]
  change T q 0 * jucysMurphy q 0 * T q 0 = _
  rw [jucysMurphy_zero, mul_one, T_mul_self]

private theorem commute_T_additiveJucysMurphySum : ∀ {n : ℕ} (i : Fin (n - 1)),
    Commute (T (R := R) q i) (additiveJucysMurphySum q n)
  | 0, i => Fin.elim0 i
  | 1, i => Fin.elim0 i
  | 2, i => by
    fin_cases i
    rw [additiveJucysMurphySum_two]
    exact (Commute.refl (T q 0)).smul_right _
  | m + 3, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [additiveJucysMurphySum_succ, additiveJucysMurphySum_succ, map_add,
        strandIncl_additiveJucysMurphy, add_assoc]
      exact Commute.add_right
        (commute_T_last_strandIncl_strandIncl m (additiveJucysMurphySum q (m + 1)))
        (commute_T_additiveJucysMurphy_add (Fin.last (m + 1)))
    | cast j =>
      rw [additiveJucysMurphySum_succ]
      refine Commute.add_right ?_ ?_
      · rw [← strandIncl_T_castSucc j]
        exact (commute_T_additiveJucysMurphySum (n := m + 2) j).map (strandIncl R q (m + 2))
      · exact commute_T_additiveJucysMurphy
          (Or.inl (by have := j.isLt; simp [Fin.val_castSucc, Fin.val_last]; omega))

/-- Universal centrality of the total additive Jucys–Murphy element: for every commutative ring `R`,
unit `q : Rˣ`, `n : ℕ`, and `x : TypeAHeckeAlgebra R q n`, `x` commutes with
`additiveJucysMurphySum q n`. -/
theorem commute_additiveJucysMurphySum (x : TypeAHeckeAlgebra R q n) :
    Commute x (additiveJucysMurphySum q n) := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]; trivial
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx ?_).symm
  rintro _ ⟨i, rfl⟩
  exact (commute_T_additiveJucysMurphySum i).symm

/-- The total additive Jucys–Murphy element `additiveJucysMurphySum q n` belongs to the center
`Subalgebra.center R (TypeAHeckeAlgebra R q n)` over every commutative ring `R`. -/
theorem additiveJucysMurphySum_mem_center (q : Rˣ) (n : ℕ) :
    additiveJucysMurphySum q n ∈ Subalgebra.center R (TypeAHeckeAlgebra R q n) :=
  Subalgebra.mem_center_iff.mpr fun x ↦ (commute_additiveJucysMurphySum x).eq

private theorem commute_T_jucysMurphyProd : ∀ {n : ℕ} (i : Fin (n - 1)),
    Commute (T (R := R) q i) (jucysMurphyProd q n)
  | 0, i => Fin.elim0 i
  | 1, i => Fin.elim0 i
  | 2, i => by
    fin_cases i
    rw [jucysMurphyProd_two]
    exact ((Commute.refl (T q 0)).smul_right _).add_right (Commute.one_right _)
  | m + 3, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [jucysMurphyProd_succ, jucysMurphyProd_succ, map_mul, strandIncl_jucysMurphy, mul_assoc]
      exact Commute.mul_right
        (commute_T_last_strandIncl_strandIncl m (jucysMurphyProd q (m + 1)))
        (commute_T_jucysMurphy_mul_succ (Fin.last (m + 1)))
    | cast j =>
      rw [jucysMurphyProd_succ]
      refine Commute.mul_right ?_ ?_
      · rw [← strandIncl_T_castSucc j]
        exact (commute_T_jucysMurphyProd (n := m + 2) j).map (strandIncl R q (m + 2))
      · exact commute_T_jucysMurphy
          (Or.inl (by have := j.isLt; simp [Fin.val_castSucc, Fin.val_last]; omega))

/-- Universal centrality of the total multiplicative Jucys–Murphy element: for every commutative
ring `R`, unit `q : Rˣ`, `n : ℕ`, and `x : TypeAHeckeAlgebra R q n`, `x` commutes with
`jucysMurphyProd q n`. -/
theorem commute_jucysMurphyProd (x : TypeAHeckeAlgebra R q n) :
    Commute x (jucysMurphyProd q n) := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]; trivial
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx ?_).symm
  rintro _ ⟨i, rfl⟩
  exact (commute_T_jucysMurphyProd i).symm

/-- The total multiplicative Jucys–Murphy element `jucysMurphyProd q n` belongs to the center
`Subalgebra.center R (TypeAHeckeAlgebra R q n)` over every commutative ring `R`. -/
theorem jucysMurphyProd_mem_center (q : Rˣ) (n : ℕ) :
    jucysMurphyProd q n ∈ Subalgebra.center R (TypeAHeckeAlgebra R q n) :=
  Subalgebra.mem_center_iff.mpr fun x ↦ (commute_jucysMurphyProd x).eq

/-- Eigenvalue of `additiveJucysMurphySum q n` under the index character `T i ↦ q`:
`∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, ((q : R) ^ 2) ^ j`. -/
@[simp, grind =]
theorem indexCharacter_toInfinite_additiveJucysMurphySum (q : Rˣ) (n : ℕ) :
    InfiniteTypeAHeckeAlgebra.indexCharacter R q
      (toInfinite R q n (additiveJucysMurphySum q n)) =
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, ((q : R) ^ 2) ^ j := by
  rw [additiveJucysMurphySum_def, map_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [toInfinite_additiveJucysMurphy,
      InfiniteTypeAHeckeAlgebra.indexCharacter_additiveJucysMurphy]

/-- Eigenvalue of `additiveJucysMurphySum q n` under the sign character `T i ↦ -q⁻¹`:
`-∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, ((↑q⁻¹ : R) ^ 2) ^ (j + 1)`. -/
@[simp, grind =]
theorem signCharacter_toInfinite_additiveJucysMurphySum (q : Rˣ) (n : ℕ) :
    InfiniteTypeAHeckeAlgebra.signCharacter R q
      (toInfinite R q n (additiveJucysMurphySum q n)) =
      -∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, ((↑q⁻¹ : R) ^ 2) ^ (j + 1) := by
  rw [additiveJucysMurphySum_def, map_sum, map_sum, ← Fin.sum_univ_eq_sum_range,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [toInfinite_additiveJucysMurphy,
      InfiniteTypeAHeckeAlgebra.signCharacter_additiveJucysMurphy]

/-- Eigenvalue of `jucysMurphyProd q n` under the index character `T i ↦ q`:
`((q : R) ^ 2) ^ (n * (n - 1) / 2)`. -/
@[simp, grind =]
theorem indexCharacter_toInfinite_jucysMurphyProd (q : Rˣ) (n : ℕ) :
    InfiniteTypeAHeckeAlgebra.indexCharacter R q (toInfinite R q n (jucysMurphyProd q n)) =
      ((q : R) ^ 2) ^ (n * (n - 1) / 2) := by
  rw [← Finset.sum_range_id]
  induction n with
  | zero => simp [jucysMurphyProd_zero]
  | succ n ih =>
    rw [jucysMurphyProd_succ, map_mul, map_mul, toInfinite_strandIncl, ih,
      toInfinite_jucysMurphy, InfiniteTypeAHeckeAlgebra.indexCharacter_jucysMurphy,
      Fin.val_last, ← pow_add, Finset.sum_range_succ]

/-- Eigenvalue of `jucysMurphyProd q n` under the sign character `T i ↦ -q⁻¹`:
`((↑q⁻¹ : R) ^ 2) ^ (n * (n - 1) / 2)`. -/
@[simp, grind =]
theorem signCharacter_toInfinite_jucysMurphyProd (q : Rˣ) (n : ℕ) :
    InfiniteTypeAHeckeAlgebra.signCharacter R q (toInfinite R q n (jucysMurphyProd q n)) =
      ((↑q⁻¹ : R) ^ 2) ^ (n * (n - 1) / 2) := by
  rw [← Finset.sum_range_id]
  induction n with
  | zero => simp [jucysMurphyProd_zero]
  | succ n ih =>
    rw [jucysMurphyProd_succ, map_mul, map_mul, toInfinite_strandIncl, ih,
      toInfinite_jucysMurphy, InfiniteTypeAHeckeAlgebra.signCharacter_jucysMurphy,
      Fin.val_last, ← pow_add, Finset.sum_range_succ]

/-- Under the group-algebra isomorphism `groupAlgebraEquiv (permCoxeterSystem n) hq` at any
group-algebra parameter `hq : q = q⁻¹`, `additiveJucysMurphySum q n` maps to `q⁻¹` times the
central sum of all transpositions `(j \; k)` (`0 ≤ j < k < n`). -/
theorem groupAlgebraEquiv_additiveJucysMurphySum (hq : q = q⁻¹) (n : ℕ) :
    groupAlgebraEquiv (permCoxeterSystem n) hq (additiveJucysMurphySum q n) =
      ∑ k : Fin n, ∑ j : Fin k.val, MonoidAlgebra.single
        (Equiv.swap (j.castLE (Nat.le_of_lt k.isLt)) k) (↑q⁻¹ : R) := by
  rw [additiveJucysMurphySum_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ groupAlgebraEquiv_additiveJucysMurphy hq k

/-- At `q = 1`, the group-algebra isomorphism sends `additiveJucysMurphySum 1 n` to the central
all-transpositions conjugacy class sum `∑_{0 ≤ j < k < n} (j \; k)` in
`MonoidAlgebra R (Equiv.Perm (Fin n))`. -/
theorem groupAlgebraEquiv_one_additiveJucysMurphySum (n : ℕ) :
    groupAlgebraEquiv (permCoxeterSystem n) inv_one.symm
      (additiveJucysMurphySum (1 : Rˣ) n) =
      ∑ k : Fin n, ∑ j : Fin k.val, MonoidAlgebra.single
        (Equiv.swap (j.castLE (Nat.le_of_lt k.isLt)) k) (1 : R) := by
  simpa using groupAlgebraEquiv_additiveJucysMurphySum (R := R) (q := 1) inv_one.symm n

end TotalJucysMurphy

section TwoStrandJucysMurphyBasis

variable {R : Type*} [CommRing R]

variable (R) in
/-- Explicit `R`-linear coordinate equivalence `TypeAHeckeAlgebra R q 2 ≃ₗ[R] Fin 2 → R` for the
two-strand Jucys–Murphy basis `(1, additiveJucysMurphySum q 2)`, extracting
`0 ↦ canonicalTrace (permCoxeterSystem 2) x` and
`1 ↦ (q : R) * canonicalTrace (permCoxeterSystem 2) (T q 0 * x)`. -/
noncomputable def twoStrandJucysMurphyLinearEquiv (q : Rˣ) :
    TypeAHeckeAlgebra R q 2 ≃ₗ[R] Fin 2 → R where
  toFun x i :=
    match i with
    | ⟨0, _⟩ => canonicalTrace (permCoxeterSystem 2) x
    | ⟨1, _⟩ => (q : R) * canonicalTrace (permCoxeterSystem 2) (T q 0 * x)
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by
    ext i
    fin_cases i
    · simp
    · dsimp
      rw [mul_smul_comm, map_smul, smul_eq_mul, mul_left_comm]
  invFun v := v 0 • 1 + v 1 • additiveJucysMurphySum q 2
  left_inv x := by
    dsimp
    rw [additiveJucysMurphySum_two, smul_smul,
      mul_right_comm (q : R) _ (↑q⁻¹ : R), q.mul_inv, one_mul]
    exact (eq_canonicalTrace_smul_one_add_smul_T q x).symm
  right_inv v := by
    ext i
    fin_cases i
    · simp [additiveJucysMurphySum_two]
    · dsimp
      rw [additiveJucysMurphySum_two, smul_smul,
        canonicalTrace_T_zero_mul_smul_one_add_smul_T, ← mul_assoc,
        mul_right_comm (q : R) (v 1) (↑q⁻¹ : R), q.mul_inv, one_mul]

/-- The `0`-coordinate of `twoStrandJucysMurphyLinearEquiv R q x` is
`canonicalTrace (permCoxeterSystem 2) x`. -/
@[simp, grind =]
theorem twoStrandJucysMurphyLinearEquiv_apply_zero (q : Rˣ) (x : TypeAHeckeAlgebra R q 2) :
    twoStrandJucysMurphyLinearEquiv R q x 0 = canonicalTrace (permCoxeterSystem 2) x := by rfl

/-- The `1`-coordinate of `twoStrandJucysMurphyLinearEquiv R q x` is
`(q : R) * canonicalTrace (permCoxeterSystem 2) (T q 0 * x)`. -/
@[simp, grind =]
theorem twoStrandJucysMurphyLinearEquiv_apply_one (q : Rˣ) (x : TypeAHeckeAlgebra R q 2) :
    twoStrandJucysMurphyLinearEquiv R q x 1 =
      (q : R) * canonicalTrace (permCoxeterSystem 2) (T q 0 * x) := by rfl

/-- The inverse of `twoStrandJucysMurphyLinearEquiv R q` sends `v` to
`v 0 • 1 + v 1 • additiveJucysMurphySum q 2`. -/
@[simp, grind =]
theorem twoStrandJucysMurphyLinearEquiv_symm_apply (q : Rˣ) (v : Fin 2 → R) :
    (twoStrandJucysMurphyLinearEquiv R q).symm v =
      v 0 • 1 + v 1 • additiveJucysMurphySum q 2 := by rfl

variable (R) in
/-- Free rank-`2` `R`-module basis `(1, additiveJucysMurphySum q 2)` of
`TypeAHeckeAlgebra R q 2`. -/
noncomputable def twoStrandJucysMurphyBasis (q : Rˣ) :
    Module.Basis (Fin 2) R (TypeAHeckeAlgebra R q 2) :=
  Module.Basis.ofEquivFun (twoStrandJucysMurphyLinearEquiv R q)

/-- Definitional unfolding of `twoStrandJucysMurphyBasis`. -/
theorem twoStrandJucysMurphyBasis_def (q : Rˣ) :
    twoStrandJucysMurphyBasis R q =
      Module.Basis.ofEquivFun (twoStrandJucysMurphyLinearEquiv R q) := by rfl

/-- The zeroth basis vector of `twoStrandJucysMurphyBasis R q` is `1`. -/
@[simp, grind =]
theorem twoStrandJucysMurphyBasis_zero (q : Rˣ) :
    twoStrandJucysMurphyBasis R q 0 = 1 := by
  simp [twoStrandJucysMurphyBasis_def]

/-- The first basis vector of `twoStrandJucysMurphyBasis R q` is `additiveJucysMurphySum q 2`. -/
@[simp, grind =]
theorem twoStrandJucysMurphyBasis_one (q : Rˣ) :
    twoStrandJucysMurphyBasis R q 1 = additiveJucysMurphySum q 2 := by
  simp [twoStrandJucysMurphyBasis_def]

/-- The `0`-coordinate of `x` in `twoStrandJucysMurphyBasis R q` is
`canonicalTrace (permCoxeterSystem 2) x`. -/
@[simp, grind =]
theorem twoStrandJucysMurphyBasis_repr_zero (q : Rˣ) (x : TypeAHeckeAlgebra R q 2) :
    (twoStrandJucysMurphyBasis R q).repr x 0 = canonicalTrace (permCoxeterSystem 2) x := by
  simp [twoStrandJucysMurphyBasis_def]

/-- The `1`-coordinate of `x` in `twoStrandJucysMurphyBasis R q` is
`(q : R) * canonicalTrace (permCoxeterSystem 2) (T q 0 * x)`. -/
@[simp, grind =]
theorem twoStrandJucysMurphyBasis_repr_one (q : Rˣ) (x : TypeAHeckeAlgebra R q 2) :
    (twoStrandJucysMurphyBasis R q).repr x 1 =
      (q : R) * canonicalTrace (permCoxeterSystem 2) (T q 0 * x) := by
  simp [twoStrandJucysMurphyBasis_def]

/-- For `n ≤ 2`, every element of `TypeAHeckeAlgebra R q n` lies in the center. -/
theorem center_eq_top_of_le_two {n : ℕ} (hn : n ≤ 2) (q : Rˣ) :
    Subalgebra.center R (TypeAHeckeAlgebra R q n) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  refine Subalgebra.mem_center_iff.mpr fun x ↦ toInfinite_injective R q n ?_
  have hx : toInfinite R q n x ∈ InfiniteTypeAHeckeAlgebra.stage R q 2 :=
    InfiniteTypeAHeckeAlgebra.stage_mono hn (range_toInfinite (R := R) (q := q) (n := n) ▸ ⟨x, rfl⟩)
  have hy : toInfinite R q n y ∈ InfiniteTypeAHeckeAlgebra.stage R q 2 :=
    InfiniteTypeAHeckeAlgebra.stage_mono hn (range_toInfinite (R := R) (q := q) (n := n) ▸ ⟨y, rfl⟩)
  simpa only [map_mul] using (InfiniteTypeAHeckeAlgebra.commute_of_mem_stage_two hx hy).eq

/-- The center `Subalgebra.center R (TypeAHeckeAlgebra R q 2)` equals `⊤`. -/
@[simp]
theorem center_two_eq_top (q : Rˣ) :
    Subalgebra.center R (TypeAHeckeAlgebra R q 2) = ⊤ :=
  center_eq_top_of_le_two le_rfl q

variable (R) in
/-- Free rank-`2` `R`-module basis `(1, additiveJucysMurphySum q 2)` of the center
`Subalgebra.center R (TypeAHeckeAlgebra R q 2)`. -/
noncomputable def twoStrandCenterBasis (q : Rˣ) :
    Module.Basis (Fin 2) R (Subalgebra.center R (TypeAHeckeAlgebra R q 2)) :=
  (twoStrandJucysMurphyBasis R q).map
    (Subalgebra.topEquiv.symm.trans
      (Subalgebra.equivOfEq ⊤ (Subalgebra.center R (TypeAHeckeAlgebra R q 2))
        (center_two_eq_top q).symm)).toLinearEquiv

/-- Definitional unfolding of `twoStrandCenterBasis`. -/
theorem twoStrandCenterBasis_def (q : Rˣ) :
    twoStrandCenterBasis R q =
      (twoStrandJucysMurphyBasis R q).map
        (Subalgebra.topEquiv.symm.trans
          (Subalgebra.equivOfEq ⊤ (Subalgebra.center R (TypeAHeckeAlgebra R q 2))
            (center_two_eq_top q).symm)).toLinearEquiv := by rfl

/-- The zeroth basis vector of `twoStrandCenterBasis R q` has underlying element `1`. -/
@[simp, grind =]
theorem coe_twoStrandCenterBasis_zero (q : Rˣ) :
    (twoStrandCenterBasis R q 0 : TypeAHeckeAlgebra R q 2) = 1 := by
  simp [twoStrandCenterBasis_def]

/-- The first basis vector of `twoStrandCenterBasis R q` has underlying element
`additiveJucysMurphySum q 2`. -/
@[simp, grind =]
theorem coe_twoStrandCenterBasis_one (q : Rˣ) :
    (twoStrandCenterBasis R q 1 : TypeAHeckeAlgebra R q 2) = additiveJucysMurphySum q 2 := by
  simp [twoStrandCenterBasis_def]

end TwoStrandJucysMurphyBasis

end TypeAHeckeAlgebra

end PaperLib
