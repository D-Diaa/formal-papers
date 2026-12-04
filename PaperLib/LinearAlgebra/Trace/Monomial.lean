/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.Trace

import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.Trace.Pi

/-!
# Monomial Permutation Endomorphisms, Fixed-Point Traces, and Orbit Counting

Given a set `X`, a left `R`-semimodule `U`, a permutation `σ : Equiv.Perm X`, and a family of local
endomorphisms `L : X → Module.End R U`, the *monomial permutation endomorphism*
`PaperLib.Module.End.monomialPermEnd σ L : Module.End R (X → U)` acts on `f : X → U` by
`(monomialPermEnd σ L f) x = L x (f (σ.symm x))`. Specializing to `U = R` and `L x = id` gives the
*scalar permutation endomorphism* `PaperLib.Module.End.permFunEnd R σ : Module.End R (X → R)`.

This module develops the semiring-level algebraic and composition laws of `monomialPermEnd` and
`permFunEnd`, extracts the `(x, x)` diagonal block `proj x ∘ₗ monomialPermEnd σ L ∘ₗ single x` as
`if σ x = x then L x else 0`, deduces fixed-point trace formulas over arbitrary commutative
semirings from `LinearMap.trace_pi`, establishes canonical `R`-linear orbit-quotient isomorphisms
onto fixed submodules and `1`-eigenspaces for arbitrary (not necessarily finite) `X`, and computes
`Module.finrank K ((permFunEnd K σ).eigenspace 1)` and
`Module.finrank K (monomialPermEnd σ (fun _ ↦ LinearMap.id)).fixedSubmodule` in terms of the orbit
count.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Module.End.monomialPermEnd`: monomial permutation endomorphism
  `(x ↦ L x (f (σ.symm x)))` on `X → U`.
* `PaperLib.Module.End.permFunEnd`, `PaperLib.Module.End.permFunEndMonoidHom`: scalar permutation
  endomorphism on `X → R` and its monoid homomorphism `Equiv.Perm X →* Module.End R (X → R)`.
* `PaperLib.Module.End.orbitQuotientFunEquivFixedSubmodule`,
  `PaperLib.Module.End.orbitQuotientFunEquivEigenspaceOne`: `⟨σ⟩`-orbit-quotient linear
  equivalences onto fixed submodules and `1`-eigenspaces.

## Main results

* `PaperLib.Module.End.proj_comp_monomialPermEnd_comp_single`: diagonal block extraction isolating
  fixed points `σ x = x`.
* `PaperLib.Module.End.trace_monomialPermEnd`, `PaperLib.Module.End.trace_permFunEnd`: fixed-point
  trace formulas over commutative semirings.
* `PaperLib.Module.End.finiteDimensional_eigenspace_one_permFunEnd`,
  `PaperLib.Module.End.finrank_eigenspace_one_permFunEnd`,
  `PaperLib.Module.End.finrank_fixedSubmodule_monomialPermEnd_id`: finite-dimensionality and
  orbit-counting dimension formulas over arbitrary fields.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. I,
  §5; Ch. II, §§1–2, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. XIII, Section 4; Ch.
  XVIII, Sections 1–2, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

monomial endomorphism, permutation representation, trace, fixed submodule, eigenspace, orbit count
-/

public section

namespace PaperLib.Module.End

/-! ### Monomial and scalar permutation endomorphisms over semirings -/

section MonomialSemiring

variable {R X U : Type*} [Semiring R] [AddCommMonoid U] [Module R U]

/-- The *monomial permutation endomorphism* on `X → U` associated with a permutation
`σ : Equiv.Perm X` and local `R`-linear endomorphisms `L : X → Module.End R U`, sending `f` to
`x ↦ L x (f (σ.symm x))`. -/
def monomialPermEnd (σ : Equiv.Perm X) (L : X → _root_.Module.End R U) :
    _root_.Module.End R (X → U) where
  toFun f x := L x (f (σ.symm x))
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

/-- Pointwise evaluation of `monomialPermEnd σ L` at `f : X → U` and `x : X`. -/
@[simp, grind =]
theorem monomialPermEnd_apply (σ : Equiv.Perm X) (L : X → _root_.Module.End R U) (f : X → U)
    (x : X) :
    monomialPermEnd σ L f x = L x (f (σ.symm x)) :=
  (rfl)

/-- With trivial permutation `1` and identity local operators, `monomialPermEnd` is the identity
endomorphism of `X → U`. -/
@[simp]
theorem monomialPermEnd_one_id :
    monomialPermEnd (1 : Equiv.Perm X) (fun _ ↦ (LinearMap.id : _root_.Module.End R U)) =
      LinearMap.id := by
  ext f x
  rfl

/-- With zero local operators, `monomialPermEnd` is the zero endomorphism of `X → U`. -/
@[simp]
theorem monomialPermEnd_zero (σ : Equiv.Perm X) :
    monomialPermEnd σ (0 : X → _root_.Module.End R U) = 0 := by
  ext f x
  simp

/-- `monomialPermEnd σ` is additive in the local operator family `L`. -/
theorem monomialPermEnd_add (σ : Equiv.Perm X) (L₁ L₂ : X → _root_.Module.End R U) :
    monomialPermEnd σ (L₁ + L₂) = monomialPermEnd σ L₁ + monomialPermEnd σ L₂ := by
  ext f x
  simp

/-- Composition law for `monomialPermEnd`: composing `(σ, L)` with `(τ, K)` multiplies the
permutations as `σ * τ` and twists the local operators as `x ↦ L x ∘ₗ K (σ.symm x)`. -/
theorem monomialPermEnd_comp (σ τ : Equiv.Perm X) (L K : X → _root_.Module.End R U) :
    monomialPermEnd σ L ∘ₗ monomialPermEnd τ K =
      monomialPermEnd (σ * τ) (fun x ↦ L x ∘ₗ K (σ.symm x)) := by
  ext f x
  rfl

/-- Endomorphism-ring multiplication law for `monomialPermEnd`. -/
theorem monomialPermEnd_mul (σ τ : Equiv.Perm X) (L K : X → _root_.Module.End R U) :
    monomialPermEnd σ L * monomialPermEnd τ K =
      monomialPermEnd (σ * τ) (fun x ↦ L x * K (σ.symm x)) :=
  monomialPermEnd_comp σ τ L K

/-- Coordinate projection at `x : X` after `monomialPermEnd σ L` factors through `L x` and
projection at `σ.symm x`. -/
theorem proj_comp_monomialPermEnd (σ : Equiv.Perm X) (L : X → _root_.Module.End R U) (x : X) :
    LinearMap.proj x ∘ₗ monomialPermEnd σ L = L x ∘ₗ LinearMap.proj (σ.symm x) := by
  ext f
  simp

/-- Diagonal `(x, x)` block extraction for `monomialPermEnd`: when equality on `X` is decidable,
`proj x ∘ₗ monomialPermEnd σ L ∘ₗ single x` equals `L x` if `σ x = x` and `0` otherwise. -/
theorem proj_comp_monomialPermEnd_comp_single [DecidableEq X] (σ : Equiv.Perm X)
    (L : X → _root_.Module.End R U) (x : X) :
    LinearMap.proj x ∘ₗ monomialPermEnd σ L ∘ₗ LinearMap.single R (fun _ : X ↦ U) x =
      if σ x = x then L x else 0 := by
  by_cases hx : σ x = x
  · have hsymm : σ.symm x = x := σ.symm_apply_eq.mpr hx.symm
    ext u
    simp [hx, hsymm]
  · have hsymm : σ.symm x ≠ x := fun h0 ↦ hx (σ.symm_apply_eq.mp h0).symm
    ext u
    simp [hx, Pi.single_eq_of_ne hsymm]

end MonomialSemiring

section PermSemiring

variable {R X : Type*} [Semiring R]

variable (R) in
/-- The *scalar permutation endomorphism* on `X → R` sending `f` to `f ∘ σ.symm`, defined as
`monomialPermEnd σ (fun _ ↦ LinearMap.id)`. -/
@[expose]
def permFunEnd (σ : Equiv.Perm X) : _root_.Module.End R (X → R) :=
  monomialPermEnd σ (fun _ ↦ LinearMap.id)

variable (R) in
/-- Identification of `permFunEnd R σ` with the unit-weight monomial permutation endomorphism
`monomialPermEnd σ (fun _ ↦ LinearMap.id)`. -/
theorem permFunEnd_eq_monomialPermEnd (σ : Equiv.Perm X) :
    permFunEnd R σ = monomialPermEnd σ (fun _ ↦ LinearMap.id) :=
  rfl

/-- Pointwise evaluation of `permFunEnd R σ` at `f : X → R` and `x : X`. -/
@[simp, grind =]
theorem permFunEnd_apply (σ : Equiv.Perm X) (f : X → R) (x : X) :
    permFunEnd R σ f x = f (σ.symm x) :=
  (rfl)

variable (R) in
/-- At the identity permutation `1`, `permFunEnd R 1` is `LinearMap.id`. -/
@[simp]
theorem permFunEnd_one : permFunEnd R (1 : Equiv.Perm X) = LinearMap.id :=
  monomialPermEnd_one_id

variable (R) in
/-- `permFunEnd R` respects composition of permutations (`LinearMap.comp`). -/
theorem permFunEnd_comp (σ τ : Equiv.Perm X) :
    permFunEnd R σ ∘ₗ permFunEnd R τ = permFunEnd R (σ * τ) := by
  rw [permFunEnd_eq_monomialPermEnd, permFunEnd_eq_monomialPermEnd, monomialPermEnd_comp]
  simp [permFunEnd_eq_monomialPermEnd]

variable (R) in
/-- `permFunEnd R` is multiplicative in `σ : Equiv.Perm X`. -/
theorem permFunEnd_mul (σ τ : Equiv.Perm X) :
    permFunEnd R σ * permFunEnd R τ = permFunEnd R (σ * τ) :=
  permFunEnd_comp R σ τ

variable (R X) in
/-- `permFunEnd R` bundled as a monoid homomorphism `Equiv.Perm X →* Module.End R (X → R)`. -/
def permFunEndMonoidHom : Equiv.Perm X →* _root_.Module.End R (X → R) where
  toFun := permFunEnd R
  map_one' := (permFunEnd_one R).trans _root_.Module.End.one_eq_id.symm
  map_mul' := fun σ τ ↦ (permFunEnd_mul R σ τ).symm

variable (R X) in
/-- Evaluating `permFunEndMonoidHom R X` at `σ : Equiv.Perm X` gives `permFunEnd R σ`. -/
@[simp, grind =]
theorem permFunEndMonoidHom_apply (σ : Equiv.Perm X) :
    permFunEndMonoidHom R X σ = permFunEnd R σ :=
  (rfl)

variable (R) in
/-- Natural powers commute with `permFunEnd R`: `permFunEnd R (σ ^ m) = permFunEnd R σ ^ m`. -/
theorem permFunEnd_pow (σ : Equiv.Perm X) (m : ℕ) :
    permFunEnd R (σ ^ m) = permFunEnd R σ ^ m := by
  simpa only [permFunEndMonoidHom_apply] using (permFunEndMonoidHom R X).map_pow σ m

variable (R) in
/-- Composing `permFunEnd R σ⁻¹` on the left with `permFunEnd R σ` yields `LinearMap.id`. -/
@[simp]
theorem permFunEnd_inv_comp (σ : Equiv.Perm X) :
    permFunEnd R σ⁻¹ ∘ₗ permFunEnd R σ = LinearMap.id := by
  rw [permFunEnd_comp, inv_mul_cancel, permFunEnd_one]

variable (R) in
/-- Composing `permFunEnd R σ` on the left with `permFunEnd R σ⁻¹` yields `LinearMap.id`. -/
@[simp]
theorem permFunEnd_comp_inv (σ : Equiv.Perm X) :
    permFunEnd R σ ∘ₗ permFunEnd R σ⁻¹ = LinearMap.id := by
  rw [permFunEnd_comp, mul_inv_cancel, permFunEnd_one]

variable (R) in
/-- Every scalar permutation endomorphism `permFunEnd R σ` is a unit in `Module.End R (X → R)`. -/
theorem isUnit_permFunEnd (σ : Equiv.Perm X) : IsUnit (permFunEnd R σ) :=
  ⟨⟨permFunEnd R σ, permFunEnd R σ⁻¹, permFunEnd_comp_inv R σ, permFunEnd_inv_comp R σ⟩, rfl⟩

variable (R) in
/-- Coordinate projection at `x : X` after `permFunEnd R σ` is projection at `σ.symm x`. -/
theorem proj_comp_permFunEnd (σ : Equiv.Perm X) (x : X) :
    LinearMap.proj x ∘ₗ permFunEnd R σ = LinearMap.proj (σ.symm x) :=
  proj_comp_monomialPermEnd σ (fun _ ↦ LinearMap.id) x

variable (R) in
/-- Diagonal `(x, x)` block extraction for `permFunEnd`. -/
theorem proj_comp_permFunEnd_comp_single [DecidableEq X] (σ : Equiv.Perm X) (x : X) :
    LinearMap.proj x ∘ₗ permFunEnd R σ ∘ₗ LinearMap.single R (fun _ : X ↦ R) x =
      if σ x = x then LinearMap.id else 0 :=
  proj_comp_monomialPermEnd_comp_single σ (fun _ ↦ LinearMap.id) x

end PermSemiring

/-! ### Fixed-point trace formulas over commutative semirings -/

section MonomialCommSemiring

variable {R X U : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U]

/-- Over a commutative semiring `R`, `monomialPermEnd σ` is `R`-linear in `L`. -/
theorem monomialPermEnd_smul (σ : Equiv.Perm X) (c : R) (L : X → _root_.Module.End R U) :
    monomialPermEnd σ (c • L) = c • monomialPermEnd σ L := by
  ext f x
  simp

/-- Fixed-point trace formula for `monomialPermEnd` over a commutative semiring `R`: for finite
`X` and finitely generated free `U`, only fixed coordinates `σ x = x` contribute to the trace on
`X → U`. -/
theorem trace_monomialPermEnd [Fintype X] [DecidableEq X] [_root_.Module.Free R U]
    [_root_.Module.Finite R U] (σ : Equiv.Perm X) (L : X → _root_.Module.End R U) :
    LinearMap.trace R (X → U) (monomialPermEnd σ L) =
      ∑ x ∈ Finset.univ.filter (fun x : X ↦ σ x = x), LinearMap.trace R U (L x) := by
  rw [LinearMap.trace_pi, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [proj_comp_monomialPermEnd_comp_single]
  split_ifs <;> simp

end MonomialCommSemiring

section PermCommSemiring

variable {R X : Type*} [CommSemiring R]

variable (R) in
/-- Over any commutative semiring `R` and finite set `X`, the trace of `permFunEnd R σ` on `X → R`
equals the cardinality of the fixed-point set `{x ∈ X | σ x = x}` cast into `R`. -/
theorem trace_permFunEnd [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    LinearMap.trace R (X → R) (permFunEnd R σ) =
      ((Finset.univ.filter (fun x : X ↦ σ x = x)).card : R) := by
  rw [permFunEnd_eq_monomialPermEnd, trace_monomialPermEnd]
  have hid : LinearMap.trace R R (LinearMap.id : R →ₗ[R] R) = 1 := by
    rw [LinearMap.trace_eq_matrix_trace R (_root_.Module.Basis.singleton Unit R),
      LinearMap.toMatrix_id, Matrix.trace_one, Fintype.card_unit, Nat.cast_one]
  simp [hid]

end PermCommSemiring

/-! ### Orbit-quotient equivalences and fixed-subspace dimension -/

section OrbitQuotientSemiring

variable {R U X : Type*} [Semiring R] [AddCommMonoid U] [Module R U]

/-- Pointwise characterization of the fixed submodule of
`monomialPermEnd σ (fun _ ↦ LinearMap.id)` on `X → U`. -/
theorem mem_fixedSubmodule_monomialPermEnd_id_iff (σ : Equiv.Perm X) (f : X → U) :
    f ∈ (monomialPermEnd (R := R) (U := U) σ (fun _ ↦ LinearMap.id)).fixedSubmodule ↔
      ∀ x : X, f (σ.symm x) = f x := by
  rw [LinearMap.mem_fixedSubmodule_iff, funext_iff]
  simp only [monomialPermEnd_apply, LinearMap.id_apply]

/-- Pointwise characterization of the fixed submodule of `permFunEnd R σ` over any semiring `R`. -/
theorem mem_fixedSubmodule_permFunEnd_iff (σ : Equiv.Perm X) (f : X → R) :
    f ∈ (permFunEnd R σ).fixedSubmodule ↔ ∀ x : X, f (σ.symm x) = f x :=
  mem_fixedSubmodule_monomialPermEnd_id_iff σ f

variable (R U) in
/-- Precomposing any function on the `⟨σ⟩`-orbit quotient of `X` with `Quotient.mk` produces a
fixed vector of `monomialPermEnd σ (fun _ ↦ LinearMap.id)`. -/
theorem comp_mk_mem_fixedSubmodule_monomialPermEnd_id (σ : Equiv.Perm X)
    (g : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X) → U) :
    (fun x ↦ g (Quotient.mk _ x)) ∈
      (monomialPermEnd (R := R) (U := U) σ (fun _ ↦ LinearMap.id)).fixedSubmodule := by
  rw [mem_fixedSubmodule_monomialPermEnd_id_iff]
  intro x
  apply congrArg g
  apply Quotient.sound
  exact ⟨⟨σ⁻¹, Subgroup.inv_mem _ (Subgroup.mem_zpowers σ)⟩, rfl⟩

/-- Every fixed vector of `monomialPermEnd σ (fun _ ↦ LinearMap.id)` is constant on each
`⟨σ⟩`-orbit in `X`. -/
theorem apply_eq_of_mem_fixedSubmodule_monomialPermEnd_id (σ : Equiv.Perm X) {f : X → U}
    (hf : f ∈ (monomialPermEnd (R := R) (U := U) σ (fun _ ↦ LinearMap.id)).fixedSubmodule)
    {a b : X} (hab : (MulAction.orbitRel (Subgroup.zpowers σ) X).r a b) :
    f a = f b := by
  have hfix : ∀ x : X, f (σ.symm x) = f x :=
    (mem_fixedSubmodule_monomialPermEnd_id_iff σ f).mp hf
  rcases hab with ⟨⟨g, hg⟩, rfl⟩
  rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
  refine zpow_induction_left (g := σ) (P := fun τ ↦ f (τ b) = f b) rfl ?_ ?_ k
  · intro τ hτ
    rw [Equiv.Perm.mul_apply, ← hfix (σ (τ b)), σ.symm_apply_apply, hτ]
  · intro τ hτ
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    exact (hfix (τ b)).trans hτ

/-- A function `f : X → U` lies in the fixed submodule of
`monomialPermEnd σ (fun _ ↦ LinearMap.id)` if and only if `f` is constant on the orbits of
`Subgroup.zpowers σ` in `X`. -/
theorem mem_fixedSubmodule_monomialPermEnd_id_iff_orbitRel (σ : Equiv.Perm X) (f : X → U) :
    f ∈ (monomialPermEnd (R := R) (U := U) σ (fun _ ↦ LinearMap.id)).fixedSubmodule ↔
      ∀ a b : X, (MulAction.orbitRel (Subgroup.zpowers σ) X).r a b → f a = f b := by
  refine ⟨fun hf a b hab ↦ apply_eq_of_mem_fixedSubmodule_monomialPermEnd_id σ hf hab, ?_⟩
  intro h
  rw [mem_fixedSubmodule_monomialPermEnd_id_iff]
  intro x
  exact h (σ.symm x) x ⟨⟨σ⁻¹, Subgroup.inv_mem _ (Subgroup.mem_zpowers σ)⟩, rfl⟩

/-- A scalar function `f : X → R` lies in the fixed submodule of `permFunEnd R σ` if and only if
it is constant on the `⟨σ⟩`-orbits in `X`. -/
theorem mem_fixedSubmodule_permFunEnd_iff_orbitRel (σ : Equiv.Perm X) (f : X → R) :
    f ∈ (permFunEnd R σ).fixedSubmodule ↔
      ∀ a b : X, (MulAction.orbitRel (Subgroup.zpowers σ) X).r a b → f a = f b :=
  mem_fixedSubmodule_monomialPermEnd_id_iff_orbitRel σ f

variable (R U) in
/-- Canonical `R`-linear isomorphism between `U`-valued functions on the `⟨σ⟩`-orbit quotient of
an arbitrary set `X` and the fixed submodule of `monomialPermEnd σ (fun _ ↦ LinearMap.id)` on
`X → U`. -/
def orbitQuotientFunEquivFixedSubmodule (σ : Equiv.Perm X) :
    (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X) → U) ≃ₗ[R]
      (monomialPermEnd (R := R) (U := U) σ (fun _ ↦ LinearMap.id)).fixedSubmodule where
  toFun g := ⟨fun x ↦ g (Quotient.mk _ x),
    comp_mk_mem_fixedSubmodule_monomialPermEnd_id R U σ g⟩
  invFun f q := Quotient.liftOn q f.1 fun _ _ hab ↦
    apply_eq_of_mem_fixedSubmodule_monomialPermEnd_id σ f.2 hab
  left_inv g := by
    ext q
    induction q using Quotient.inductionOn
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `orbitQuotientFunEquivFixedSubmodule R U σ g` at `x : X` returns
`g (Quotient.mk _ x)`. -/
@[simp, grind =]
theorem coe_orbitQuotientFunEquivFixedSubmodule_apply (σ : Equiv.Perm X)
    (g : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X) → U) (x : X) :
    (orbitQuotientFunEquivFixedSubmodule R U σ g : X → U) x = g (Quotient.mk _ x) :=
  (rfl)

/-- Evaluating the inverse of `orbitQuotientFunEquivFixedSubmodule R U σ` on a fixed function `f`
at the orbit class `Quotient.mk _ x` returns `(f : X → U) x`. -/
@[simp, grind =]
theorem orbitQuotientFunEquivFixedSubmodule_symm_apply_mk (σ : Equiv.Perm X)
    (f : (monomialPermEnd (R := R) (U := U) σ (fun _ ↦ LinearMap.id)).fixedSubmodule) (x : X) :
    (orbitQuotientFunEquivFixedSubmodule R U σ).symm f (Quotient.mk _ x) = (f : X → U) x :=
  (rfl)

end OrbitQuotientSemiring

section OrbitQuotientCommRing

variable {R X : Type*} [CommRing R]

/-- Pointwise characterization of the `1`-eigenspace of `permFunEnd R σ` over a commutative ring
`R`. -/
theorem mem_eigenspace_one_permFunEnd_iff (σ : Equiv.Perm X) (f : X → R) :
    f ∈ (permFunEnd R σ).eigenspace 1 ↔ ∀ x : X, f (σ.symm x) = f x := by
  rw [_root_.Module.End.eigenspace_one_eq_fixedSubmodule, permFunEnd_eq_monomialPermEnd,
    mem_fixedSubmodule_monomialPermEnd_id_iff]

variable (R) in
/-- Canonical `R`-linear isomorphism between scalar functions on the `⟨σ⟩`-orbit quotient of an
arbitrary set `X` and the `1`-eigenspace of `permFunEnd R σ` over a commutative ring `R`. -/
def orbitQuotientFunEquivEigenspaceOne (σ : Equiv.Perm X) :
    (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X) → R) ≃ₗ[R]
      (permFunEnd R σ).eigenspace 1 :=
  (orbitQuotientFunEquivFixedSubmodule R R σ).trans
    (LinearEquiv.ofEq _ _
      (_root_.Module.End.eigenspace_one_eq_fixedSubmodule (permFunEnd R σ)).symm)

/-- Evaluating `orbitQuotientFunEquivEigenspaceOne R σ g` at `x : X` returns
`g (Quotient.mk _ x)`. -/
@[simp, grind =]
theorem coe_orbitQuotientFunEquivEigenspaceOne_apply (σ : Equiv.Perm X)
    (g : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X) → R) (x : X) :
    (orbitQuotientFunEquivEigenspaceOne R σ g : X → R) x = g (Quotient.mk _ x) :=
  (rfl)

/-- Evaluating the inverse of `orbitQuotientFunEquivEigenspaceOne R σ` on a `1`-eigenvector `f`
at the orbit class `Quotient.mk _ x` returns `(f : X → R) x`. -/
@[simp, grind =]
theorem orbitQuotientFunEquivEigenspaceOne_symm_apply_mk (σ : Equiv.Perm X)
    (f : (permFunEnd R σ).eigenspace 1) (x : X) :
    (orbitQuotientFunEquivEigenspaceOne R σ).symm f (Quotient.mk _ x) = (f : X → R) x :=
  (rfl)

end OrbitQuotientCommRing

section OrbitQuotientField

variable (K : Type*) {X : Type*} [Field K]

/-- Over a field `K`, whenever `U` is finite-dimensional over `K` and the `⟨σ⟩`-orbit quotient of
`X` is finite, the fixed submodule of `monomialPermEnd σ (fun _ ↦ LinearMap.id)` on `X → U` is
finite-dimensional over `K`. -/
theorem finiteDimensional_fixedSubmodule_monomialPermEnd_id {U : Type*} [AddCommGroup U]
    [Module K U] [_root_.Module.Finite K U] (σ : Equiv.Perm X)
    [Finite (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X))] :
    FiniteDimensional K
      (monomialPermEnd (R := K) (U := U) σ (fun _ ↦ LinearMap.id)).fixedSubmodule :=
  _root_.Module.Finite.equiv (orbitQuotientFunEquivFixedSubmodule K U σ)

/-- Over a field `K`, whenever `U` is finite-dimensional over `K` and the `⟨σ⟩`-orbit quotient of
`X` is finite, the `K`-dimension of the fixed submodule of
`monomialPermEnd σ (fun _ ↦ LinearMap.id)` on `X → U` equals the orbit count multiplied by
`Module.finrank K U`. -/
theorem finrank_fixedSubmodule_monomialPermEnd_id {U : Type*} [AddCommGroup U] [Module K U]
    [_root_.Module.Finite K U] (σ : Equiv.Perm X)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X))] :
    _root_.Module.finrank K
        (monomialPermEnd (R := K) (U := U) σ (fun _ ↦ LinearMap.id)).fixedSubmodule =
      Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X)) *
        _root_.Module.finrank K U := by
  rw [← (orbitQuotientFunEquivFixedSubmodule K U σ).finrank_eq, _root_.Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Over a field `K`, whenever the `⟨σ⟩`-orbit quotient of `X` is finite, the `1`-eigenspace of
`permFunEnd K σ` is finite-dimensional over `K`. -/
theorem finiteDimensional_eigenspace_one_permFunEnd (σ : Equiv.Perm X)
    [Finite (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X))] :
    FiniteDimensional K ((permFunEnd K σ).eigenspace 1) :=
  _root_.Module.Finite.equiv (orbitQuotientFunEquivEigenspaceOne K σ)

/-- Over a field `K`, whenever the `⟨σ⟩`-orbit quotient of `X` is finite, the `K`-dimension of
the `1`-eigenspace of `permFunEnd K σ` equals the number of `⟨σ⟩`-orbits on `X`. -/
theorem finrank_eigenspace_one_permFunEnd (σ : Equiv.Perm X)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X))] :
    _root_.Module.finrank K ((permFunEnd K σ).eigenspace 1) =
      Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) X)) := by
  rw [← (orbitQuotientFunEquivEigenspaceOne K σ).finrank_eq, _root_.Module.finrank_pi]

end OrbitQuotientField

/-! ### Private `Fin 3` separation witnesses -/

section FinThreeWitness

private def swapZeroOneWeightsFinThree : Fin 3 → _root_.Module.End ℤ ℤ :=
  fun i ↦ (![(2 : ℤ), 3, 5] i) • LinearMap.id

private theorem trace_monomialPermEnd_swap_fin_three :
    LinearMap.trace ℤ (Fin 3 → ℤ)
      (monomialPermEnd (Equiv.swap (0 : Fin 3) 1) swapZeroOneWeightsFinThree) = 5 := by
  rw [trace_monomialPermEnd]
  have hfilter : Finset.univ.filter (fun i : Fin 3 ↦ Equiv.swap (0 : Fin 3) 1 i = i) = {2} := by
    decide
  rw [hfilter, Finset.sum_singleton]
  dsimp [swapZeroOneWeightsFinThree]
  rw [map_smul, LinearMap.trace_id]
  simp

private theorem sum_trace_swapZeroOneWeightsFinThree :
    ∑ i : Fin 3, LinearMap.trace ℤ ℤ (swapZeroOneWeightsFinThree i) = 10 := by
  have hterm : ∀ i : Fin 3,
      LinearMap.trace ℤ ℤ (swapZeroOneWeightsFinThree i) = ![(2 : ℤ), 3, 5] i := by
    intro i
    dsimp [swapZeroOneWeightsFinThree]
    rw [map_smul, LinearMap.trace_id]
    simp
  simp [Fin.sum_univ_three, hterm]

private theorem trace_permFunEnd_swap_fin_three (R : Type*) [CommSemiring R] :
    LinearMap.trace R (Fin 3 → R) (permFunEnd R (Equiv.swap (0 : Fin 3) 1)) = 1 := by
  rw [trace_permFunEnd]
  have hcard :
      (Finset.univ.filter (fun i : Fin 3 ↦ Equiv.swap (0 : Fin 3) 1 i = i)).card = 1 := by
    decide
  rw [hcard, Nat.cast_one]

private lemma swapFinThree_orbitIndex_zpow (k : ℤ) (i : Fin 3) :
    (if ((Equiv.swap (0 : Fin 3) 1) ^ k) i = 2 then (1 : Fin 2) else 0) =
      if i = 2 then 1 else 0 := by
  have hstep : ∀ j : Fin 3,
      (if Equiv.swap (0 : Fin 3) 1 j = 2 then (1 : Fin 2) else 0) = if j = 2 then 1 else 0 := by
    intro j
    fin_cases j <;> rfl
  refine zpow_induction_left (g := Equiv.swap (0 : Fin 3) 1)
    (P := fun τ ↦ (if τ i = 2 then (1 : Fin 2) else 0) = if i = 2 then 1 else 0) rfl ?_ ?_ k
  · intro τ hτ
    rw [Equiv.Perm.mul_apply, hstep, hτ]
  · intro τ hτ
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_swap, hstep, hτ]

private lemma swapFinThree_orbitIndex_respects {a b : Fin 3}
    (hab : (MulAction.orbitRel (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) (Fin 3)).r a b) :
    (if a = 2 then (1 : Fin 2) else 0) = if b = 2 then 1 else 0 := by
  rcases hab with ⟨⟨g, hg⟩, rfl⟩
  rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
  exact swapFinThree_orbitIndex_zpow k b

private def orbitQuotientSwapFinThreeEquiv :
    Quotient (MulAction.orbitRel (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) (Fin 3)) ≃
      Fin 2 where
  toFun q := Quotient.liftOn q (fun i : Fin 3 ↦ if i = 2 then (1 : Fin 2) else 0) fun _ _ hab ↦
    swapFinThree_orbitIndex_respects hab
  invFun j := Quotient.mk _ (if j = 0 then (0 : Fin 3) else 2)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h i =>
      fin_cases i
      · rfl
      · apply Quotient.sound
        exact ⟨⟨Equiv.swap (0 : Fin 3) 1, Subgroup.mem_zpowers _⟩, by decide⟩
      · rfl
  right_inv j := by
    fin_cases j <;> rfl

private theorem finrank_eigenspace_one_permFunEnd_swap_fin_three (K : Type*) [Field K] :
    _root_.Module.finrank K ((permFunEnd K (Equiv.swap (0 : Fin 3) 1)).eigenspace 1) = 2 := by
  classical
  rw [finrank_eigenspace_one_permFunEnd, Fintype.card_congr orbitQuotientSwapFinThreeEquiv,
    Fintype.card_fin]

-- Separation example on `Fin 3` over `ℤ`: monomial trace `5` differs from the local trace sum `10`.
example :
    LinearMap.trace ℤ (Fin 3 → ℤ)
        (monomialPermEnd (Equiv.swap (0 : Fin 3) 1) swapZeroOneWeightsFinThree) = 5 ∧
      ∑ i : Fin 3, LinearMap.trace ℤ ℤ (swapZeroOneWeightsFinThree i) = 10 ∧
      LinearMap.trace ℤ (Fin 3 → ℤ)
          (monomialPermEnd (Equiv.swap (0 : Fin 3) 1) swapZeroOneWeightsFinThree) ≠
        ∑ i : Fin 3, LinearMap.trace ℤ ℤ (swapZeroOneWeightsFinThree i) := by
  rw [trace_monomialPermEnd_swap_fin_three, sum_trace_swapZeroOneWeightsFinThree]
  decide

-- Separation example on `Fin 3` over `ℚ`: fixed-point trace `1` differs from orbit dimension `2`.
example :
    LinearMap.trace ℚ (Fin 3 → ℚ) (permFunEnd ℚ (Equiv.swap (0 : Fin 3) 1)) = 1 ∧
      _root_.Module.finrank ℚ ((permFunEnd ℚ (Equiv.swap (0 : Fin 3) 1)).eigenspace 1) = 2 ∧
      _root_.Module.finrank ℚ ((permFunEnd ℚ (Equiv.swap (0 : Fin 3) 1)).eigenspace 1) ≠ 1 := by
  rw [trace_permFunEnd_swap_fin_three, finrank_eigenspace_one_permFunEnd_swap_fin_three]
  exact ⟨rfl, rfl, by decide⟩

end FinThreeWitness

end PaperLib.Module.End
