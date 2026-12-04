/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.HomogeneousMap
public import Mathlib.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Lie.Quotient
public import TauCeti.Algebra.Lie.Submodule.DirectSum

/-!
# Module-Valued 2-Local Derivations on Lie Algebras

Let `R` be a commutative ring, `L` a Lie `R`-algebra, and `M` an `L`-module. A map `Δ : L → M` is
a *2-local derivation* (`LieDerivation.IsTwoLocal R Δ`) if for every pair `x, y : L` there exists
a Lie derivation `D : LieDerivation R L M` agreeing with `Δ` at both `x` and `y`.

This module develops the general, domain-agnostic theory of module-valued 2-local derivations:
1. The predicate `LieDerivation.IsTwoLocal`, its algebraic and functorial closure laws
   (homogeneity, zero and negation preservation, scaling, translation by Lie derivations, and
   pre- or post-composition with Lie homomorphisms and Lie module morphisms), the bundled type
   `TwoLocalLieDerivation R L M`, the derivation submodule `LieDerivation.funSubmodule R L M`,
   and the submodule constructor `LieDerivation.twoLocalSubmodule`.
2. Kernel submodules `LieModule.kerSubmodule` and realizer sets `LieDerivation.realizerSet`:
   affine-translate structure, the pairwise-intersection characterization when every derivation
   is inner (`H¹(L, M) = 0`), the global-intersection criterion for innerness, and the two-anchor
   vanishing lemma.
3. Internal direct-sum reduction along `DirectSum.IsInternal.lieModuleProjection` (plus a binary
   complementary-submodule specialization) and unique quotient descent along a Lie ideal acting
   trivially on `M` (specialized to the annihilator ideal `LieModule.ker R L M`).
4. Complete classification of 2-local derivations on arbitrary (possibly infinite-dimensional)
   abelian Lie algebras over any field `F`: every 2-local derivation decomposes as the sum of a
   Lie derivation and a degree-`1` homogeneous map into `LieModule.maxTrivSubmodule F A M`,
   yielding additivity, exact intersection, the canonical quotient linear equivalence
   `2LocDer(A, M) / Der(A, M) ≃ₗ[F] Homog(A, M^A) / Hom(A, M^A)`, and the sharp linearity
   dichotomy in terms of `Module.rank F A ≤ 1` (and `Module.finrank F A ≤ 1` when
   `[FiniteDimensional F A]`).
5. Concrete `[Nontrivial]` non-vacuity and sharpness witnesses over `ℚ` on `Fin 1 → ℚ`,
   `Fin 2 → ℚ`, and `ℚ`.

## Main declarations

- `LieDerivation.IsTwoLocal`, `LieDerivation.isTwoLocal_def`, `LieDerivation.isTwoLocal_iff`,
  `LieDerivation.isTwoLocal`: 2-local derivation predicate and embedding of `LieDerivation`.
- `LieDerivation.IsTwoLocal.map_smul`, `LieDerivation.IsTwoLocal.isHomogeneousMap`,
  `LieDerivation.IsTwoLocal.map_zero`, `LieDerivation.IsTwoLocal.map_neg`,
  `LieDerivation.IsTwoLocal.zero`, `LieDerivation.IsTwoLocal.smul`,
  `LieDerivation.IsTwoLocal.add_derivation`, `LieDerivation.IsTwoLocal.sub_derivation`,
  `LieDerivation.IsTwoLocal.comp_lieModuleHom`, `LieDerivation.IsTwoLocal.comp_lieHom`,
  `LieDerivation.IsTwoLocal.lie_apply_eq_of_lie_eq_zero`: algebraic and functorial closure laws.
- `TwoLocalLieDerivation`: bundled 2-local Lie derivations with `FunLike`, `toHomogeneousMap`,
  `ofLieDerivation`, `Zero`, and `SMul`.
- `LieDerivation.funSubmodule`, `LieDerivation.twoLocalSet`, `LieDerivation.twoLocalSubmodule`:
  ambient function-space carriers.
- `LieModule.kerSubmodule`, `LieDerivation.realizerSet`,
  `LieDerivation.realizerSet_eq_vadd_kerSubmodule`,
  `LieDerivation.isTwoLocal_iff_realizerSet_inter_nonempty`,
  `LieDerivation.eq_inner_iff_mem_iInter_realizerSet`,
  `LieDerivation.exists_eq_inner_iff_iInter_realizerSet_nonempty`,
  `LieDerivation.apply_mem_map_kerSubmodule_of_eq_zero`,
  `LieDerivation.apply_eq_zero_of_iSupIndep_kerSubmodule`: realizer geometry and two-anchor lemma.
- `LieDerivation.IsTwoLocal.comp_lieModuleProjection`,
  `LieDerivation.exists_lieDerivation_of_forall_lieModuleProjection`,
  `LieDerivation.exists_lieDerivation_of_isCompl`: direct-sum reduction.
- `LieModule.quotientLieRingModule`, `LieModule.quotientLieModule`,
  `LieDerivation.IsTwoLocal.map_add_of_mem_ideal`, `LieDerivation.IsTwoLocal.existsUnique_descend`,
  `LieDerivation.exists_lieDerivation_iff_descend`, `LieDerivation.isFaithful_quotient_ker`:
  quotient descent and annihilator reduction.
- `LieDerivation.homogInvariantSubmodule`, `LieDerivation.linearInvariantSubmodule`,
  `LieDerivation.abelianTwoLocalSubmodule`,
  `LieDerivation.isTwoLocal_iff_exists_add_homog_of_isLieAbelian`,
  `LieDerivation.isTwoLocal_add_of_isLieAbelian`,
  `LieDerivation.twoLocalSubmodule_eq_sup_of_isLieAbelian`,
  `LieDerivation.funSubmodule_inf_homogInvariantSubmodule_of_isLieAbelian`,
  `LieDerivation.abelianTwoLocalQuotientEquiv`,
  `LieDerivation.forall_isTwoLocal_exists_derivation_iff_of_isLieAbelian`,
  `LieDerivation.forall_isTwoLocal_exists_derivation_iff_finrank_of_isLieAbelian`:
  complete abelian classification.
- `LieDerivation.exists_nonlinear_isTwoLocal_fin_two_rat`,
  `LieDerivation.forall_isTwoLocal_exists_derivation_fin_one_rat`,
  `LieDerivation.not_isTwoLocal_const_one_rat`: concrete witnesses over `ℚ`.
-/

@[expose] public section

open scoped DirectSum Pointwise

/-! ### 1. Predicate `LieDerivation.IsTwoLocal`, Bundled Type, and Function-Space Carriers -/

namespace LieDerivation

/-- A map `Δ : L → M` is a *2-local Lie derivation* over `R` if for every pair of elements
`x, y : L`, there exists a Lie derivation `D : LieDerivation R L M` agreeing with `Δ` at both
`x` and `y`. -/
def IsTwoLocal (R : Type*) {L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] (Δ : L → M) : Prop :=
  ∀ x y : L, ∃ D : LieDerivation R L M, D x = Δ x ∧ D y = Δ y

section Basic

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Definitional unfolding of `LieDerivation.IsTwoLocal`. -/
theorem isTwoLocal_def {Δ : L → M} :
    IsTwoLocal R Δ ↔ ∀ x y : L, ∃ D : LieDerivation R L M, D x = Δ x ∧ D y = Δ y :=
  Iff.rfl

@[grind =]
theorem isTwoLocal_iff {Δ : L → M} :
    IsTwoLocal R Δ ↔ ∀ x y : L, ∃ D : LieDerivation R L M, D x = Δ x ∧ D y = Δ y :=
  Iff.rfl

/-- Every Lie derivation `D : LieDerivation R L M` is a 2-local derivation. -/
theorem isTwoLocal (D : LieDerivation R L M) : IsTwoLocal R (D : L → M) :=
  fun _ _ ↦ ⟨D, rfl, rfl⟩

/-- Post-composition of a Lie derivation with a Lie module morphism. -/
def map {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) (D : LieDerivation R L M) : LieDerivation R L N where
  toLinearMap := (f : M →ₗ[R] N).comp D.toLinearMap
  leibniz' a b := by
    change f (D ⁅a, b⁆) = ⁅a, f (D b)⁆ - ⁅b, f (D a)⁆
    rw [D.apply_lie_eq_sub, map_sub, f.map_lie, f.map_lie]

@[simp, grind =]
theorem map_apply {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) (D : LieDerivation R L M) (x : L) :
    D.map f x = f (D x) :=
  rfl

/-- Pre-composition of a Lie derivation with a Lie algebra homomorphism `φ : L' →ₗ⁅R⁆ L`
for the pulled-back module structure `LieModule.compLieHom M φ`. -/
def compLieHom {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (φ : L' →ₗ⁅R⁆ L) (D : LieDerivation R L M) :
    let _ : LieRingModule L' M := LieRingModule.compLieHom M φ
    let _ : LieModule R L' M := LieModule.compLieHom M φ
    LieDerivation R L' M :=
  let _ : LieRingModule L' M := LieRingModule.compLieHom M φ
  let _ : LieModule R L' M := LieModule.compLieHom M φ
  { toLinearMap := D.toLinearMap.comp φ.toLinearMap
    leibniz' := fun a b ↦ by
      change D (φ ⁅a, b⁆) = ⁅φ a, D (φ b)⁆ - ⁅φ b, D (φ a)⁆
      rw [φ.map_lie, D.apply_lie_eq_sub] }

theorem compLieHom_apply {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (φ : L' →ₗ⁅R⁆ L) (D : LieDerivation R L M) (x : L') :
    let _ : LieRingModule L' M := LieRingModule.compLieHom M φ
    let _ : LieModule R L' M := LieModule.compLieHom M φ
    D.compLieHom φ x = D (φ x) :=
  rfl

namespace IsTwoLocal

/-- Every 2-local Lie derivation is homogeneous of degree `1`. -/
theorem map_smul {Δ : L → M} (hΔ : IsTwoLocal R Δ) (r : R) (x : L) :
    Δ (r • x) = r • Δ x := by
  obtain ⟨D, h1, h2⟩ := hΔ (r • x) x
  rw [← h1, _root_.map_smul, h2]

/-- Every 2-local Lie derivation is a degree-`1` homogeneous map. -/
theorem isHomogeneousMap {Δ : L → M} (hΔ : IsTwoLocal R Δ) : IsHomogeneousMap R Δ :=
  fun r x ↦ hΔ.map_smul r x

/-- Every 2-local Lie derivation maps `0` to `0`. -/
theorem map_zero {Δ : L → M} (hΔ : IsTwoLocal R Δ) : Δ 0 = 0 :=
  hΔ.isHomogeneousMap.map_zero

/-- Every 2-local Lie derivation preserves negation. -/
theorem map_neg {Δ : L → M} (hΔ : IsTwoLocal R Δ) (x : L) : Δ (-x) = -Δ x := by
  simpa using hΔ.map_smul (-1 : R) x

/-- The zero map is a 2-local Lie derivation. -/
theorem zero : IsTwoLocal R (0 : L → M) :=
  (0 : LieDerivation R L M).isTwoLocal

/-- Scaling a 2-local Lie derivation by an element of `R` yields a 2-local Lie derivation. -/
theorem smul {Δ : L → M} (hΔ : IsTwoLocal R Δ) (r : R) : IsTwoLocal R (r • Δ) := by
  intro x y
  obtain ⟨D, hx, hy⟩ := hΔ x y
  exact ⟨r • D, by simp [hx], by simp [hy]⟩

/-- Adding a Lie derivation to a 2-local Lie derivation yields a 2-local Lie derivation. -/
theorem add_derivation {Δ : L → M} (hΔ : IsTwoLocal R Δ) (D₀ : LieDerivation R L M) :
    IsTwoLocal R (Δ + (D₀ : L → M)) := by
  intro x y
  obtain ⟨D, hx, hy⟩ := hΔ x y
  exact ⟨D + D₀, by simp [hx], by simp [hy]⟩

/-- Subtracting a Lie derivation from a 2-local Lie derivation yields a 2-local Lie derivation. -/
theorem sub_derivation {Δ : L → M} (hΔ : IsTwoLocal R Δ) (D₀ : LieDerivation R L M) :
    IsTwoLocal R (Δ - (D₀ : L → M)) := by
  intro x y
  obtain ⟨D, hx, hy⟩ := hΔ x y
  exact ⟨D - D₀, by simp [hx], by simp [hy]⟩

/-- Post-composition with a Lie module morphism preserves 2-local Lie derivations. -/
theorem comp_lieModuleHom {N : Type*} [AddCommGroup N] [Module R N]
    [LieRingModule L N] [LieModule R L N] (f : M →ₗ⁅R,L⁆ N)
    {Δ : L → M} (hΔ : IsTwoLocal R Δ) :
    IsTwoLocal R (f ∘ Δ) := by
  intro x y
  obtain ⟨D, hx, hy⟩ := hΔ x y
  exact ⟨D.map f, by simp [hx], by simp [hy]⟩

/-- Pre-composition with a Lie algebra homomorphism `φ : L' →ₗ⁅R⁆ L` preserves 2-local Lie
derivations for the pulled-back module structure `LieModule.compLieHom M φ`. -/
theorem comp_lieHom {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (φ : L' →ₗ⁅R⁆ L) {Δ : L → M} (hΔ : IsTwoLocal R Δ) :
    let _ : LieRingModule L' M := LieRingModule.compLieHom M φ
    let _ : LieModule R L' M := LieModule.compLieHom M φ
    IsTwoLocal R (Δ ∘ φ) :=
  let _ : LieRingModule L' M := LieRingModule.compLieHom M φ
  let _ : LieModule R L' M := LieModule.compLieHom M φ
  fun x y ↦ by
    obtain ⟨D, hx, hy⟩ := hΔ (φ x) (φ y)
    exact ⟨D.compLieHom φ, hx, hy⟩

/-- For any commuting pair `⁅x, y⁆ = 0`, a 2-local Lie derivation satisfies
`⁅x, Δ y⁆ = ⁅y, Δ x⁆`. -/
theorem lie_apply_eq_of_lie_eq_zero {Δ : L → M} (hΔ : IsTwoLocal R Δ) {x y : L}
    (hxy : ⁅x, y⁆ = 0) : ⁅x, Δ y⁆ = ⁅y, Δ x⁆ := by
  obtain ⟨D, hx, hy⟩ := hΔ x y
  have hleib := D.apply_lie_eq_sub x y
  rw [hxy, _root_.map_zero, hx, hy] at hleib
  exact sub_eq_zero.mp hleib.symm

end IsTwoLocal

end Basic

section Carriers

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The `R`-linear coercion map sending a Lie derivation to its underlying function `L → M`. -/
def coeFnLinearMap : LieDerivation R L M →ₗ[R] (L → M) where
  toFun D := D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem coeFnLinearMap_apply (D : LieDerivation R L M) :
    coeFnLinearMap R L M D = (D : L → M) :=
  rfl

/-- The coercion from `LieDerivation R L M` to `L → M` is injective. -/
theorem coeFnLinearMap_injective : Function.Injective (coeFnLinearMap R L M) :=
  LieDerivation.coe_injective

/-- The `R`-submodule of functions `L → M` realized by Lie derivations `LieDerivation R L M`. -/
def funSubmodule : Submodule R (L → M) :=
  LinearMap.range (coeFnLinearMap R L M)

/-- Definitional unfolding of `LieDerivation.funSubmodule`. -/
theorem funSubmodule_def :
    funSubmodule R L M = LinearMap.range (coeFnLinearMap R L M) :=
  rfl

@[simp, grind =]
theorem mem_funSubmodule_iff {f : L → M} :
    f ∈ funSubmodule R L M ↔ ∃ D : LieDerivation R L M, (D : L → M) = f :=
  Iff.rfl

/-- The set of all 2-local Lie derivations inside the function space `L → M`. -/
def twoLocalSet : Set (L → M) :=
  {Δ : L → M | IsTwoLocal R Δ}

/-- Definitional unfolding of `LieDerivation.twoLocalSet`. -/
theorem twoLocalSet_def : twoLocalSet R L M = {Δ : L → M | IsTwoLocal R Δ} :=
  rfl

@[simp, grind =]
theorem mem_twoLocalSet_iff {Δ : L → M} : Δ ∈ twoLocalSet R L M ↔ IsTwoLocal R Δ :=
  Iff.rfl

/-- Every Lie derivation lies in the set of 2-local Lie derivations. -/
theorem funSubmodule_subset_twoLocalSet :
    (funSubmodule R L M : Set (L → M)) ⊆ twoLocalSet R L M := by
  rintro _ ⟨D, rfl⟩
  exact D.isTwoLocal

/-- When 2-local Lie derivations `L → M` are closed under pointwise addition, they form an
`R`-submodule of `L → M`. -/
def twoLocalSubmodule
    (hadd : ∀ Δ₁ Δ₂ : L → M,
      IsTwoLocal R Δ₁ → IsTwoLocal R Δ₂ → IsTwoLocal R (Δ₁ + Δ₂)) :
    Submodule R (L → M) where
  carrier := twoLocalSet R L M
  zero_mem' := IsTwoLocal.zero
  add_mem' h₁ h₂ := hadd _ _ h₁ h₂
  smul_mem' r _ h := h.smul r

@[simp, grind =]
theorem mem_twoLocalSubmodule_iff
    {hadd : ∀ Δ₁ Δ₂ : L → M,
      IsTwoLocal R Δ₁ → IsTwoLocal R Δ₂ → IsTwoLocal R (Δ₁ + Δ₂)}
    {Δ : L → M} :
    Δ ∈ twoLocalSubmodule R L M hadd ↔ IsTwoLocal R Δ :=
  Iff.rfl

/-- `LieDerivation.funSubmodule` is contained in `LieDerivation.twoLocalSubmodule`. -/
theorem funSubmodule_le_twoLocalSubmodule
    (hadd : ∀ Δ₁ Δ₂ : L → M,
      IsTwoLocal R Δ₁ → IsTwoLocal R Δ₂ → IsTwoLocal R (Δ₁ + Δ₂)) :
    funSubmodule R L M ≤ twoLocalSubmodule R L M hadd :=
  funSubmodule_subset_twoLocalSet R L M

end Carriers

end LieDerivation

/-- A bundled 2-local Lie derivation `Δ : L → M` over a commutative ring `R`. -/
@[ext]
structure TwoLocalLieDerivation (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] where
  /-- The underlying function of a 2-local Lie derivation. -/
  toFun : L → M
  /-- The 2-locality property: every pair of inputs is matched by a Lie derivation. -/
  isTwoLocal' : LieDerivation.IsTwoLocal R toFun

namespace TwoLocalLieDerivation

section Basic

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Function-like coercion for bundled 2-local Lie derivations. -/
instance instFunLike : FunLike (TwoLocalLieDerivation R L M) L M where
  coe Δ := Δ.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem coe_mk (f : L → M) (hf : LieDerivation.IsTwoLocal R f) :
    ((⟨f, hf⟩ : TwoLocalLieDerivation R L M) : L → M) = f :=
  rfl

/-- Every bundled 2-local Lie derivation satisfies `LieDerivation.IsTwoLocal`. -/
theorem isTwoLocal (Δ : TwoLocalLieDerivation R L M) : LieDerivation.IsTwoLocal R Δ :=
  Δ.isTwoLocal'

@[simp, grind =]
theorem map_smul (Δ : TwoLocalLieDerivation R L M) (r : R) (x : L) :
    Δ (r • x) = r • Δ x :=
  Δ.isTwoLocal.map_smul r x

@[simp, grind =]
theorem map_zero (Δ : TwoLocalLieDerivation R L M) : Δ 0 = 0 :=
  Δ.isTwoLocal.map_zero

@[simp, grind =]
theorem map_neg (Δ : TwoLocalLieDerivation R L M) (x : L) : Δ (-x) = -Δ x :=
  Δ.isTwoLocal.map_neg x

/-- View a bundled 2-local Lie derivation as a degree-`1` homogeneous map. -/
def toHomogeneousMap (Δ : TwoLocalLieDerivation R L M) : HomogeneousMap R L M where
  toFun := Δ
  map_smul' := Δ.map_smul

@[simp, grind =]
theorem toHomogeneousMap_apply (Δ : TwoLocalLieDerivation R L M) (x : L) :
    Δ.toHomogeneousMap x = Δ x :=
  rfl

/-- View a Lie derivation as a bundled 2-local Lie derivation. -/
def ofLieDerivation (D : LieDerivation R L M) : TwoLocalLieDerivation R L M where
  toFun := D
  isTwoLocal' := D.isTwoLocal

@[simp, grind =]
theorem ofLieDerivation_apply (D : LieDerivation R L M) (x : L) :
    ofLieDerivation D x = D x :=
  rfl

/-- The canonical embedding `TwoLocalLieDerivation.ofLieDerivation` is injective. -/
theorem ofLieDerivation_injective :
    Function.Injective (ofLieDerivation (R := R) (L := L) (M := M)) := by
  intro D₁ D₂ h
  ext x
  exact DFunLike.congr_fun h x

/-- Zero 2-local Lie derivation. -/
instance instZero : Zero (TwoLocalLieDerivation R L M) where
  zero := ⟨0, LieDerivation.IsTwoLocal.zero⟩

/-- Default `Inhabited` instance given by the zero 2-local Lie derivation. -/
instance instInhabited : Inhabited (TwoLocalLieDerivation R L M) :=
  ⟨0⟩

@[simp, grind =]
theorem zero_apply (x : L) : (0 : TwoLocalLieDerivation R L M) x = 0 :=
  rfl

/-- Scalar multiplication on 2-local Lie derivations. -/
instance instSMul : SMul R (TwoLocalLieDerivation R L M) where
  smul r Δ := ⟨r • (Δ : L → M), Δ.isTwoLocal.smul r⟩

@[simp, grind =]
theorem smul_apply (r : R) (Δ : TwoLocalLieDerivation R L M) (x : L) :
    (r • Δ) x = r • Δ x :=
  rfl

end Basic

end TwoLocalLieDerivation

/-! ### 2. Kernel Submodules, Realizer Sets, and the Two-Anchor Lemma -/

/-- The kernel submodule `{v : M | ⁅x, v⁆ = 0}` of the action of `x : L` on `M`. -/
def LieModule.kerSubmodule (R : Type*) {L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] (x : L) :
    Submodule R M :=
  LinearMap.ker (LieModule.toEnd R L M x)

/-- The set of inner realizers `{v : M | ⁅x, v⁆ = Δ x}` of a map `Δ : L → M` at `x : L`. -/
def LieDerivation.realizerSet {L M : Type*} [LieRing L] [AddCommGroup M] [LieRingModule L M]
    (Δ : L → M) (x : L) : Set M :=
  {v : M | ⁅x, v⁆ = Δ x}

/-- Definitional unfolding of `LieDerivation.realizerSet`. -/
theorem LieDerivation.realizerSet_def {L M : Type*} [LieRing L] [AddCommGroup M]
    [LieRingModule L M] (Δ : L → M) (x : L) :
    LieDerivation.realizerSet Δ x = {v : M | ⁅x, v⁆ = Δ x} :=
  rfl

@[simp, grind =]
theorem LieDerivation.mem_realizerSet_iff {L M : Type*} [LieRing L] [AddCommGroup M]
    [LieRingModule L M] {Δ : L → M} {x : L} {v : M} :
    v ∈ LieDerivation.realizerSet Δ x ↔ ⁅x, v⁆ = Δ x :=
  Iff.rfl

section Realizer

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Definitional unfolding of `LieModule.kerSubmodule`. -/
theorem LieModule.kerSubmodule_def (x : L) :
    LieModule.kerSubmodule R (M := M) x = LinearMap.ker (LieModule.toEnd R L M x) :=
  rfl

@[simp, grind =]
theorem LieModule.mem_kerSubmodule_iff {x : L} {v : M} :
    v ∈ LieModule.kerSubmodule R (M := M) x ↔ ⁅x, v⁆ = 0 :=
  Iff.rfl

namespace LieDerivation

/-- Every nonempty realizer set `realizerSet Δ x` is an affine translate of
`LieModule.kerSubmodule R x`. -/
theorem realizerSet_eq_vadd_kerSubmodule {Δ : L → M} {x : L} {v : M}
    (hv : v ∈ realizerSet Δ x) :
    realizerSet Δ x = v +ᵥ (LieModule.kerSubmodule R (M := M) x : Set M) := by
  ext w
  simp only [mem_realizerSet_iff, Set.mem_vadd_set, SetLike.mem_coe, LieModule.mem_kerSubmodule_iff,
    vadd_eq_add]
  constructor
  · intro hw
    exact ⟨w - v, by rw [lie_sub, hw, hv, sub_self], add_sub_cancel v w⟩
  · rintro ⟨k, hk, rfl⟩
    rw [lie_add, hv, hk, add_zero]

/-- When every Lie derivation `L → M` is inner (`H¹(L, M) = 0`), a map `Δ : L → M` is 2-local
if and only if any two realizer sets `realizerSet Δ x` and `realizerSet Δ y` intersect. -/
theorem isTwoLocal_iff_realizerSet_inter_nonempty
    (h_inner : ∀ D : LieDerivation R L M, ∃ v : M, D = inner R L M v) {Δ : L → M} :
    IsTwoLocal R Δ ↔ ∀ x y : L, (realizerSet Δ x ∩ realizerSet Δ y).Nonempty := by
  constructor
  · intro hΔ x y
    obtain ⟨D, hx, hy⟩ := hΔ x y
    obtain ⟨v, rfl⟩ := h_inner D
    exact ⟨v, hx, hy⟩
  · intro h x y
    obtain ⟨v, hx, hy⟩ := h x y
    exact ⟨inner R L M v, hx, hy⟩

/-- A map `Δ : L → M` equals the inner derivation `inner R L M v` if and only if `v` lies in
every realizer set `realizerSet Δ x`. -/
theorem eq_inner_iff_mem_iInter_realizerSet {Δ : L → M} {v : M} :
    Δ = (inner R L M v : L → M) ↔ v ∈ ⋂ x : L, realizerSet Δ x := by
  simp only [funext_iff, Set.mem_iInter, mem_realizerSet_iff, inner_apply_apply, eq_comm]

/-- A map `Δ : L → M` is an inner derivation if and only if the intersection of all its realizer
sets is nonempty. -/
theorem exists_eq_inner_iff_iInter_realizerSet_nonempty {Δ : L → M} :
    (∃ v : M, Δ = (inner R L M v : L → M)) ↔ (⋂ x : L, realizerSet Δ x).Nonempty := by
  simp only [Set.nonempty_def, eq_inner_iff_mem_iInter_realizerSet]

/-- **Two-anchor image containment**: when every Lie derivation `L → M` is inner and a 2-local
derivation `Δ` vanishes at both `a` and `b`, its value `Δ x` at every `x : L` lies in both
`x · ker(a)` and `x · ker(b)`. -/
theorem apply_mem_map_kerSubmodule_of_eq_zero
    (h_inner : ∀ D : LieDerivation R L M, ∃ v : M, D = inner R L M v)
    {Δ : L → M} (hΔ : IsTwoLocal R Δ) {a b : L} (ha : Δ a = 0) (hb : Δ b = 0) (x : L) :
    Δ x ∈ (LieModule.kerSubmodule R (M := M) a).map (LieModule.toEnd R L M x) ⊓
      (LieModule.kerSubmodule R (M := M) b).map (LieModule.toEnd R L M x) := by
  have hreal := (isTwoLocal_iff_realizerSet_inter_nonempty h_inner).mp hΔ
  obtain ⟨u, hua, hux⟩ := hreal a x
  obtain ⟨v, hvb, hvx⟩ := hreal b x
  rw [mem_realizerSet_iff, ha] at hua
  rw [mem_realizerSet_iff, hb] at hvb
  rw [mem_realizerSet_iff] at hux hvx
  exact ⟨⟨u, hua, hux⟩, ⟨v, hvb, hvx⟩⟩

/-- **Two-anchor vanishing lemma**: when every Lie derivation `L → M` is inner, `Δ` is 2-local
with `Δ a = 0` and `Δ b = 0`, and the kernel submodules `ker(a)`, `ker(b)`, `ker(x)` are
independent, then `Δ x = 0`. -/
theorem apply_eq_zero_of_iSupIndep_kerSubmodule
    (h_inner : ∀ D : LieDerivation R L M, ∃ v : M, D = inner R L M v)
    {Δ : L → M} (hΔ : IsTwoLocal R Δ) {a b x : L} (ha : Δ a = 0) (hb : Δ b = 0)
    (hindep : iSupIndep
      ![LieModule.kerSubmodule R (M := M) a,
        LieModule.kerSubmodule R (M := M) b,
        LieModule.kerSubmodule R (M := M) x]) :
    Δ x = 0 := by
  obtain ⟨⟨u, hua, hux⟩, ⟨v, hvb, hvx⟩⟩ :=
    apply_mem_map_kerSubmodule_of_eq_zero h_inner hΔ ha hb x
  rw [LieModule.toEnd_apply_apply] at hux hvx
  have hsub : u - v ∈ LieModule.kerSubmodule R (M := M) x := by
    rw [LieModule.mem_kerSubmodule_iff, lie_sub, hux, hvx, sub_self]
  have hsum :
      ∑ i ∈ (Finset.univ : Finset (Fin 3)), (![u, -v, -(u - v)] : Fin 3 → M) i = 0 := by
    rw [Fin.sum_univ_three]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    abel
  have hu0 : u = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hindep Finset.univ ![u, -v, -(u - v)]
      (fun i _ ↦ by
        fin_cases i
        · exact hua
        · exact Submodule.neg_mem _ hvb
        · exact Submodule.neg_mem _ hsub)
      hsum 0 (Finset.mem_univ 0)
  rw [← hux, hu0, lie_zero]

end LieDerivation

end Realizer

/-! ### 3. Direct-Sum Reduction and Quotient / Annihilator Descent -/

section DirectSumReduction

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

namespace LieDerivation

/-- Projecting a 2-local Lie derivation onto any summand of an internal direct-sum decomposition
into Lie submodules yields a 2-local Lie derivation. -/
theorem IsTwoLocal.comp_lieModuleProjection {ι : Type*} [DecidableEq ι]
    (V : ι → LieSubmodule R L M)
    (hV : DirectSum.IsInternal (fun i ↦ (V i : Submodule R M)))
    {Δ : L → M} (hΔ : IsTwoLocal R Δ) (i : ι) :
    IsTwoLocal R (fun x ↦ hV.lieModuleProjection i (Δ x)) :=
  hΔ.comp_lieModuleHom (hV.lieModuleProjection i)

/-- **Finite direct-sum reduction**: if `M = ⨁ i, V i` is a finite internal direct sum of Lie
submodules and every projected component `x ↦ π_i (Δ x)` is realized by a Lie derivation
`L → V i`, then `Δ` itself is realized by a Lie derivation `L → M`. -/
theorem exists_lieDerivation_of_forall_lieModuleProjection {ι : Type*} [DecidableEq ι] [Finite ι]
    (V : ι → LieSubmodule R L M)
    (hV : DirectSum.IsInternal (fun i ↦ (V i : Submodule R M)))
    {Δ : L → M}
    (hcomp : ∀ i : ι, ∃ D : LieDerivation R L (V i),
      ∀ x : L, (D x : M) = hV.lieModuleProjection i (Δ x)) :
    ∃ D : LieDerivation R L M, ∀ x : L, D x = Δ x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  choose D hD using hcomp
  refine ⟨∑ i : ι, (D i).map (V i).incl, fun x ↦ ?_⟩
  have heval : (∑ i : ι, (D i).map (V i).incl) x = ∑ i : ι, ((D i) x : M) := by
    have h := map_sum (coeFnLinearMap R L M) (fun i ↦ (D i).map (V i).incl) Finset.univ
    simpa only [coeFnLinearMap_apply, Finset.sum_apply, map_apply, LieSubmodule.incl_apply] using
      congrFun h x
  rw [heval]
  calc
    ∑ i : ι, ((D i) x : M) = ∑ i : ι, hV.lieModuleProjection i (Δ x) :=
      Finset.sum_congr rfl fun i _ ↦ hD i x
    _ = Δ x := hV.sum_lieModuleProjection_apply (Δ x)

/-- Binary complementary-submodule direct-sum reduction: if `M = N₁ ⊕ N₂` as Lie submodules
and each summand projection of `Δ` is a Lie derivation, then `Δ` is a Lie derivation. -/
theorem exists_lieDerivation_of_isCompl {N₁ N₂ : LieSubmodule R L M}
    (hcompl : IsCompl N₁ N₂) {Δ : L → M}
    (h₁ : ∃ D₁ : LieDerivation R L N₁, ∀ x : L,
      (D₁ x : M) = (Submodule.projectionOnto N₁.toSubmodule N₂.toSubmodule
        (LieSubmodule.isCompl_toSubmodule.mpr hcompl) (Δ x) : M))
    (h₂ : ∃ D₂ : LieDerivation R L N₂, ∀ x : L,
      (D₂ x : M) = (Submodule.projectionOnto N₂.toSubmodule N₁.toSubmodule
        (LieSubmodule.isCompl_toSubmodule.mpr hcompl.symm) (Δ x) : M)) :
    ∃ D : LieDerivation R L M, ∀ x : L, D x = Δ x := by
  obtain ⟨D₁, hD₁⟩ := h₁
  obtain ⟨D₂, hD₂⟩ := h₂
  refine ⟨D₁.map N₁.incl + D₂.map N₂.incl, fun x ↦ ?_⟩
  rw [LieDerivation.add_apply, map_apply, map_apply, LieSubmodule.incl_apply,
    LieSubmodule.incl_apply, hD₁ x, hD₂ x]
  have hsum := LinearMap.congr_fun
    (Submodule.subtype_comp_projectionOnto_add_eq_id (LieSubmodule.isCompl_toSubmodule.mpr hcompl))
    (Δ x)
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearMap.id_apply] using hsum

end LieDerivation

end DirectSumReduction

section QuotientDescent

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- Representation homomorphism `L ⧸ I →ₗ⁅R⁆ Module.End R M` induced by an ideal `I`
acting trivially on `M`. -/
def LieModule.quotientToEnd (I : LieIdeal R L) (hI : ∀ z ∈ I, ∀ m : M, ⁅z, m⁆ = 0) :
    L ⧸ I →ₗ⁅R⁆ Module.End R M :=
  I.liftQ (LieModule.toEnd R L M) fun z hz ↦ (LieModule.mem_ker R L M z).mpr (hI z hz)

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- When a Lie ideal `I` of `L` acts trivially on `M`, the quotient Lie algebra `L ⧸ I` carries
a canonical `LieRingModule` action on `M` with `⁅I.mkQ x, m⁆ = ⁅x, m⁆`. -/
@[instance_reducible]
def LieModule.quotientLieRingModule (I : LieIdeal R L)
    (hI : ∀ z ∈ I, ∀ m : M, ⁅z, m⁆ = 0) : LieRingModule (L ⧸ I) M :=
  LieRingModule.compLieHom M (LieModule.quotientToEnd I hI)

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- When a Lie ideal `I` of `L` acts trivially on `M`, the quotient Lie algebra `L ⧸ I` carries
a canonical `LieModule` action on `M`. -/
theorem LieModule.quotientLieModule (I : LieIdeal R L)
    (hI : ∀ z ∈ I, ∀ m : M, ⁅z, m⁆ = 0) :
    @LieModule R (L ⧸ I) M _ _ _ _ _ (LieModule.quotientLieRingModule I hI) :=
  LieModule.compLieHom M (LieModule.quotientToEnd I hI)

/-- Pointwise action formula for `LieModule.quotientLieRingModule` on cosets `I.mkQ x`. -/
theorem LieModule.quotientLieRingModule_bracket_mk (I : LieIdeal R L)
    (hI : ∀ z ∈ I, ∀ m : M, ⁅z, m⁆ = 0) (x : L) (m : M) :
    let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
    ⁅I.mkQ x, m⁆ = ⁅x, m⁆ := by
  let _ : LieRing (Module.End R M) := LieRing.ofAssociativeRing
  let _ : LieAlgebra R (Module.End R M) := LieAlgebra.ofAssociativeAlgebra
  let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
  have hcomp : (LieModule.quotientToEnd I hI).comp I.mkQ = LieModule.toEnd R L M :=
    I.liftQ_mkQ (LieModule.toEnd R L M) _
  exact LinearMap.congr_fun (DFunLike.congr_fun hcomp x) m

/-- Passing to the quotient `L ⧸ LieModule.ker R L M` makes the induced `L ⧸ ker`-action on `M`
faithful. -/
theorem LieDerivation.isFaithful_quotient_ker :
    let hker : ∀ z ∈ LieModule.ker R L M, ∀ m : M, ⁅z, m⁆ = 0 :=
      fun _ hz ↦ (LieModule.mem_ker R L M _).mp hz
    let _ : LieRingModule (L ⧸ LieModule.ker R L M) M :=
      LieModule.quotientLieRingModule (LieModule.ker R L M) hker
    let _ : LieModule R (L ⧸ LieModule.ker R L M) M :=
      LieModule.quotientLieModule (LieModule.ker R L M) hker
    LieModule.ker R (L ⧸ LieModule.ker R L M) M = ⊥ := by
  let hker : ∀ z ∈ LieModule.ker R L M, ∀ m : M, ⁅z, m⁆ = 0 :=
    fun _ hz ↦ (LieModule.mem_ker R L M _).mp hz
  let _ : LieRingModule (L ⧸ LieModule.ker R L M) M :=
    LieModule.quotientLieRingModule (LieModule.ker R L M) hker
  let _ : LieModule R (L ⧸ LieModule.ker R L M) M :=
    LieModule.quotientLieModule (LieModule.ker R L M) hker
  rw [LieSubmodule.eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := (LieModule.ker R L M).surjective_mkQ q
  rw [LieIdeal.mkQ_eq_zero, LieModule.mem_ker]
  intro m
  have hm := (LieModule.mem_ker R (L ⧸ LieModule.ker R L M) M _).mp hq m
  simpa only [LieModule.quotientLieRingModule_bracket_mk] using hm

namespace LieDerivation

/-- Descend a Lie derivation `D : LieDerivation R L M` that vanishes on an ideal `I` acting
trivially on `M` to a Lie derivation on `L ⧸ I`. -/
def descendQuotient (I : LieIdeal R L) (hI : ∀ z ∈ I, ∀ m : M, ⁅z, m⁆ = 0)
    (D : LieDerivation R L M) (hD : ∀ z ∈ I, D z = 0) :
    let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
    let _ : LieModule R (L ⧸ I) M := LieModule.quotientLieModule I hI
    LieDerivation R (L ⧸ I) M :=
  let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
  let _ : LieModule R (L ⧸ I) M := LieModule.quotientLieModule I hI
  { toLinearMap := I.toSubmodule.liftQ D.toLinearMap (fun z hz ↦ LinearMap.mem_ker.mpr (hD z hz))
    leibniz' := fun q₁ q₂ ↦ by
      obtain ⟨x, rfl⟩ := I.surjective_mkQ q₁
      obtain ⟨y, rfl⟩ := I.surjective_mkQ q₂
      rw [← I.mkQ.map_lie x y]
      have hmk : ∀ z : L,
          I.toSubmodule.liftQ D.toLinearMap (fun w hw ↦ LinearMap.mem_ker.mpr (hD w hw))
            (I.mkQ z) = D z :=
        fun _ ↦ rfl
      rw [hmk ⁅x, y⁆, hmk y, hmk x, LieModule.quotientLieRingModule_bracket_mk,
        LieModule.quotientLieRingModule_bracket_mk]
      exact D.apply_lie_eq_sub x y }

theorem descendQuotient_apply_mk (I : LieIdeal R L) (hI : ∀ z ∈ I, ∀ m : M, ⁅z, m⁆ = 0)
    (D : LieDerivation R L M) (hD : ∀ z ∈ I, D z = 0) (x : L) :
    let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
    let _ : LieModule R (L ⧸ I) M := LieModule.quotientLieModule I hI
    D.descendQuotient I hI hD (I.mkQ x) = D x :=
  rfl

/-- Pull back a Lie derivation on `L ⧸ I` along `I.mkQ` to a Lie derivation on `L`. -/
def pullbackQuotient (I : LieIdeal R L) (hI : ∀ z ∈ I, ∀ m : M, ⁅z, m⁆ = 0)
    (Dbar : let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
      let _ : LieModule R (L ⧸ I) M := LieModule.quotientLieModule I hI
      LieDerivation R (L ⧸ I) M) :
    LieDerivation R L M where
  toLinearMap :=
    let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
    let _ : LieModule R (L ⧸ I) M := LieModule.quotientLieModule I hI
    Dbar.toLinearMap.comp I.mkQ.toLinearMap
  leibniz' a b := by
    let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
    let _ : LieModule R (L ⧸ I) M := LieModule.quotientLieModule I hI
    change Dbar (I.mkQ ⁅a, b⁆) = ⁅a, Dbar (I.mkQ b)⁆ - ⁅b, Dbar (I.mkQ a)⁆
    rw [I.mkQ.map_lie, ← LieModule.quotientLieRingModule_bracket_mk I hI a,
      ← LieModule.quotientLieRingModule_bracket_mk I hI b]
    exact Dbar.apply_lie_eq_sub (I.mkQ a) (I.mkQ b)

@[simp, grind =]
theorem pullbackQuotient_apply (I : LieIdeal R L) (hI : ∀ z ∈ I, ∀ m : M, ⁅z, m⁆ = 0)
    (Dbar : let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
      let _ : LieModule R (L ⧸ I) M := LieModule.quotientLieModule I hI
      LieDerivation R (L ⧸ I) M) (x : L) :
    pullbackQuotient I hI Dbar x = Dbar (I.mkQ x) :=
  rfl

/-- If every Lie derivation `L → M` vanishes on an ideal `I`, then every 2-local derivation
`Δ : L → M` is `I`-invariant: `Δ (x + z) = Δ x` for all `x : L` and `z ∈ I`. -/
theorem IsTwoLocal.map_add_of_mem_ideal (I : LieIdeal R L)
    (hvan : ∀ D : LieDerivation R L M, ∀ z ∈ I, D z = 0)
    {Δ : L → M} (hΔ : IsTwoLocal R Δ) (x : L) {z : L} (hz : z ∈ I) :
    Δ (x + z) = Δ x := by
  obtain ⟨D, hx, hxz⟩ := hΔ x (x + z)
  rw [← hxz, map_add, hvan D z hz, add_zero, hx]

/-- **Quotient descent for 2-local derivations**: if an ideal `I` acts trivially on `M` and every
Lie derivation `L → M` vanishes on `I`, then every 2-local derivation `Δ : L → M` descends
uniquely to a 2-local derivation `Δbar : (L ⧸ I) → M` satisfying `Δbar (I.mkQ x) = Δ x`. -/
theorem IsTwoLocal.existsUnique_descend (I : LieIdeal R L)
    (hI : ∀ z ∈ I, ∀ m : M, ⁅z, m⁆ = 0)
    (hvan : ∀ D : LieDerivation R L M, ∀ z ∈ I, D z = 0)
    {Δ : L → M} (hΔ : IsTwoLocal R Δ) :
    let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
    let _ : LieModule R (L ⧸ I) M := LieModule.quotientLieModule I hI
    ∃! Δbar : (L ⧸ I) → M, IsTwoLocal R Δbar ∧ ∀ x : L, Δbar (I.mkQ x) = Δ x := by
  let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
  let _ : LieModule R (L ⧸ I) M := LieModule.quotientLieModule I hI
  let Δbar : (L ⧸ I) → M := Quotient.lift Δ fun x y hxy ↦ by
    have hdiff : y - x ∈ I := by
      have hmk : I.mkQ x = I.mkQ y := Quotient.sound hxy
      have hsub : I.mkQ (y - x) = 0 := by rw [map_sub, hmk, sub_self]
      exact I.mkQ_eq_zero.mp hsub
    have heq : y = x + (y - x) := (add_sub_cancel x y).symm
    rw [heq, hΔ.map_add_of_mem_ideal I hvan x hdiff]
  have hcomp : ∀ x : L, Δbar (I.mkQ x) = Δ x := fun _ ↦ rfl
  refine ⟨Δbar, ⟨?_, hcomp⟩, fun Δ' ⟨_, hΔ'⟩ ↦ ?_⟩
  · intro q₁ q₂
    obtain ⟨x, rfl⟩ := I.surjective_mkQ q₁
    obtain ⟨y, rfl⟩ := I.surjective_mkQ q₂
    obtain ⟨D, hx, hy⟩ := hΔ x y
    exact ⟨D.descendQuotient I hI (hvan D), hx, hy⟩
  · funext q
    obtain ⟨x, rfl⟩ := I.surjective_mkQ q
    rw [hΔ' x, hcomp x]

/-- A function `Δ : L → M` factoring through `Δbar : (L ⧸ I) → M` is a Lie derivation on `L`
if and only if `Δbar` is a Lie derivation on `L ⧸ I`. -/
theorem exists_lieDerivation_iff_descend (I : LieIdeal R L)
    (hI : ∀ z ∈ I, ∀ m : M, ⁅z, m⁆ = 0)
    (hvan : ∀ D : LieDerivation R L M, ∀ z ∈ I, D z = 0)
    {Δ : L → M} {Δbar : (L ⧸ I) → M} (hcomp : ∀ x : L, Δbar (I.mkQ x) = Δ x) :
    let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
    let _ : LieModule R (L ⧸ I) M := LieModule.quotientLieModule I hI
    (∃ D : LieDerivation R L M, (D : L → M) = Δ) ↔
      ∃ Dbar : LieDerivation R (L ⧸ I) M, (Dbar : (L ⧸ I) → M) = Δbar := by
  let _ : LieRingModule (L ⧸ I) M := LieModule.quotientLieRingModule I hI
  let _ : LieModule R (L ⧸ I) M := LieModule.quotientLieModule I hI
  constructor
  · rintro ⟨D, rfl⟩
    refine ⟨D.descendQuotient I hI (hvan D), funext fun q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := I.surjective_mkQ q
    exact (hcomp x).symm
  · rintro ⟨Dbar, hDbar⟩
    refine ⟨pullbackQuotient I hI Dbar, funext fun x ↦ ?_⟩
    rw [pullbackQuotient_apply, congrFun hDbar (I.mkQ x), hcomp x]

/-- Specialization of vanishing on an ideal when every Lie derivation `L → M` is inner:
every derivation vanishes on `LieModule.ker R L M`. -/
theorem apply_eq_zero_of_mem_ker_of_inner
    (h_inner : ∀ D : LieDerivation R L M, ∃ v : M, D = inner R L M v)
    (D : LieDerivation R L M) {z : L} (hz : z ∈ LieModule.ker R L M) :
    D z = 0 := by
  obtain ⟨v, rfl⟩ := h_inner D
  exact (LieModule.mem_ker R L M z).mp hz v

end LieDerivation

end QuotientDescent

/-! ### 4. Complete Classification of 2-Local Derivations on Abelian Lie Algebras -/

section InvariantSubmodules

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

namespace LieDerivation

/-- The canonical `R`-linear embedding of `HomogeneousMap R L M^L` into `L → M`. -/
def homogToFunLinearMap :
    HomogeneousMap R L (LieModule.maxTrivSubmodule R L M) →ₗ[R] (L → M) where
  toFun H a := (H a : M)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem homogToFunLinearMap_apply
    (H : HomogeneousMap R L (LieModule.maxTrivSubmodule R L M)) (a : L) :
    homogToFunLinearMap R L M H a = (H a : M) :=
  rfl

/-- The canonical embedding `LieDerivation.homogToFunLinearMap` is injective. -/
theorem homogToFunLinearMap_injective : Function.Injective (homogToFunLinearMap R L M) := by
  intro H₁ H₂ h
  ext a
  exact congrFun h a

/-- The `R`-submodule of `L → M` consisting of degree-`1` homogeneous maps landing in `M^L`. -/
def homogInvariantSubmodule : Submodule R (L → M) :=
  LinearMap.range (homogToFunLinearMap R L M)

/-- Definitional unfolding of `LieDerivation.homogInvariantSubmodule`. -/
theorem homogInvariantSubmodule_def :
    homogInvariantSubmodule R L M = LinearMap.range (homogToFunLinearMap R L M) :=
  rfl

@[grind =]
theorem mem_homogInvariantSubmodule_iff {f : L → M} :
    f ∈ homogInvariantSubmodule R L M ↔
      IsHomogeneousMap R f ∧ ∀ a : L, f a ∈ LieModule.maxTrivSubmodule R L M := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨fun r a ↦ by simp [HomogeneousMap.map_smul], fun a ↦ (H a).2⟩
  · rintro ⟨hhom, hinv⟩
    refine ⟨⟨fun a ↦ ⟨f a, hinv a⟩, fun r a ↦ Subtype.ext (hhom r a)⟩, rfl⟩

/-- The `R`-submodule of `L → M` consisting of `R`-linear maps landing in `M^L`. -/
def linearInvariantSubmodule : Submodule R (L → M) :=
  (HomogeneousMap.linearSubmodule R L (LieModule.maxTrivSubmodule R L M)).map
    (homogToFunLinearMap R L M)

/-- Definitional unfolding of `LieDerivation.linearInvariantSubmodule`. -/
theorem linearInvariantSubmodule_def :
    linearInvariantSubmodule R L M =
      (HomogeneousMap.linearSubmodule R L (LieModule.maxTrivSubmodule R L M)).map
        (homogToFunLinearMap R L M) :=
  rfl

@[grind =]
theorem mem_linearInvariantSubmodule_iff {f : L → M} :
    f ∈ linearInvariantSubmodule R L M ↔
      IsLinearMap R f ∧ ∀ a : L, f a ∈ LieModule.maxTrivSubmodule R L M := by
  constructor
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨L₀, rfl⟩ := (HomogeneousMap.mem_linearSubmodule R L _).mp hH
    exact ⟨((LieModule.maxTrivSubmodule R L M).incl.toLinearMap.comp L₀).isLinear,
      fun a ↦ (L₀ a).2⟩
  · rintro ⟨hlin, hinv⟩
    let L₀ : L →ₗ[R] LieModule.maxTrivSubmodule R L M :=
      { toFun := fun a ↦ ⟨f a, hinv a⟩
        map_add' := fun x y ↦ Subtype.ext (hlin.map_add x y)
        map_smul' := fun r x ↦ Subtype.ext (hlin.map_smul r x) }
    exact ⟨HomogeneousMap.ofLinearMap L₀,
      (HomogeneousMap.mem_linearSubmodule R L _).mpr ⟨L₀, rfl⟩, rfl⟩

end LieDerivation

end InvariantSubmodules

section AbelianClassification

variable {F A M : Type*} [Field F] [LieRing A] [LieAlgebra F A] [IsLieAbelian A]
  [AddCommGroup M] [Module F M] [LieRingModule A M] [LieModule F A M]

namespace LieDerivation

/-- On an abelian Lie algebra `A`, a linear map `f : A →ₗ[F] M` defines a Lie derivation if and
only if `⁅a, f b⁆ = ⁅b, f a⁆` for all `a, b : A`. -/
theorem exists_toLinearMap_eq_iff_of_isLieAbelian (f : A →ₗ[F] M) :
    (∃ D : LieDerivation F A M, (D : A →ₗ[F] M) = f) ↔
      ∀ a b : A, ⁅a, f b⁆ = ⁅b, f a⁆ := by
  constructor
  · rintro ⟨D, rfl⟩ a b
    have h := D.apply_lie_eq_sub a b
    rw [trivial_lie_zero A A a b, map_zero] at h
    exact sub_eq_zero.mp h.symm
  · intro hsym
    refine ⟨{ toLinearMap := f, leibniz' := fun a b ↦ ?_ }, rfl⟩
    rw [trivial_lie_zero A A a b, map_zero, hsym a b, sub_self]

/-- Every `F`-linear map from an abelian Lie algebra `A` into the invariant submodule
`LieModule.maxTrivSubmodule F A M` defines a Lie derivation `A → M`. -/
def ofLinearMapToMaxTriv (f : A →ₗ[F] LieModule.maxTrivSubmodule F A M) :
    LieDerivation F A M where
  toLinearMap := (LieModule.maxTrivSubmodule F A M).incl.toLinearMap.comp f
  leibniz' a b := by
    rw [trivial_lie_zero A A a b, map_zero]
    change 0 = ⁅a, (f b : M)⁆ - ⁅b, (f a : M)⁆
    rw [(LieModule.mem_maxTrivSubmodule F A M _).mp (f b).2 a,
      (LieModule.mem_maxTrivSubmodule F A M _).mp (f a).2 b, sub_self]

@[simp, grind =]
theorem ofLinearMapToMaxTriv_apply (f : A →ₗ[F] LieModule.maxTrivSubmodule F A M) (a : A) :
    ofLinearMapToMaxTriv f a = (f a : M) :=
  rfl

/-- Every degree-`1` homogeneous map from an abelian Lie algebra `A` into `M^A` is a 2-local
Lie derivation `A → M`. -/
theorem isTwoLocal_of_homogeneousMap_to_maxTriv
    (H : HomogeneousMap F A (LieModule.maxTrivSubmodule F A M)) :
    IsTwoLocal F (fun a : A ↦ (H a : M)) := by
  intro x y
  obtain ⟨L₀, hLx, hLy⟩ := H.exists_linearMap_eq_pair x y
  exact ⟨ofLinearMapToMaxTriv L₀, congrArg Subtype.val hLx, congrArg Subtype.val hLy⟩

/-- **Complete classification of 2-local derivations on abelian Lie algebras**: over any field `F`,
for any (possibly infinite-dimensional) abelian Lie algebra `A` and any `A`-module `M`, a map
`Δ : A → M` is a 2-local derivation if and only if `Δ = D + H` for a Lie derivation
`D : LieDerivation F A M` and a degree-`1` homogeneous map `H : HomogeneousMap F A M^A`. -/
theorem isTwoLocal_iff_exists_add_homog_of_isLieAbelian {Δ : A → M} :
    IsTwoLocal F Δ ↔
      ∃ (D : LieDerivation F A M) (H : HomogeneousMap F A (LieModule.maxTrivSubmodule F A M)),
        ∀ a : A, Δ a = D a + (H a : M) := by
  constructor
  · intro hΔ
    let b := Module.Basis.ofVectorSpace F A
    let Dlin : A →ₗ[F] M := b.constr F (fun i ↦ Δ (b i))
    have hsym_pair : ∀ x y : A, ⁅x, Δ y⁆ = ⁅y, Δ x⁆ :=
      fun x y ↦ hΔ.lie_apply_eq_of_lie_eq_zero (trivial_lie_zero A A x y)
    have hlie_Dlin : ∀ c a : A, ⁅c, Dlin a⁆ = ⁅a, Δ c⁆ := by
      intro c a
      let f₁ : A →ₗ[F] M := (LieModule.toEnd F A M c).comp Dlin
      let f₂ : A →ₗ[F] M :=
        { toFun := fun x ↦ ⁅x, Δ c⁆
          map_add' := fun x y ↦ add_lie x y (Δ c)
          map_smul' := fun r x ↦ smul_lie r x (Δ c) }
      have heq : f₁ = f₂ := b.ext fun i ↦ by
        change ⁅c, Dlin (b i)⁆ = ⁅b i, Δ c⁆
        rw [Module.Basis.constr_basis, hsym_pair c (b i)]
      exact LinearMap.congr_fun heq a
    have hsym_Dlin : ∀ x y : A, ⁅x, Dlin y⁆ = ⁅y, Dlin x⁆ := by
      intro x y
      let g₁ : A →ₗ[F] M :=
        { toFun := fun u ↦ ⁅u, Dlin y⁆
          map_add' := fun u v ↦ add_lie u v (Dlin y)
          map_smul' := fun r u ↦ smul_lie r u (Dlin y) }
      let g₂ : A →ₗ[F] M := (LieModule.toEnd F A M y).comp Dlin
      have heq : g₁ = g₂ := b.ext fun i ↦ by
        change ⁅b i, Dlin y⁆ = ⁅y, Dlin (b i)⁆
        rw [Module.Basis.constr_basis, hlie_Dlin (b i) y]
      exact LinearMap.congr_fun heq x
    obtain ⟨D, hD⟩ := (exists_toLinearMap_eq_iff_of_isLieAbelian Dlin).mpr hsym_Dlin
    have hD_apply : ∀ a : A, D a = Dlin a := fun a ↦ LinearMap.congr_fun hD a
    have hinv : ∀ a : A, Δ a - D a ∈ LieModule.maxTrivSubmodule F A M := by
      intro a
      rw [LieModule.mem_maxTrivSubmodule]
      intro c
      rw [lie_sub, hD_apply a, hlie_Dlin c a, hsym_pair c a, sub_self]
    let H : HomogeneousMap F A (LieModule.maxTrivSubmodule F A M) :=
      { toFun := fun a ↦ ⟨Δ a - D a, hinv a⟩
        map_smul' := fun r a ↦ Subtype.ext <| by
          change Δ (r • a) - D (r • a) = r • (Δ a - D a)
          rw [hΔ.map_smul r a, map_smul, smul_sub] }
    exact ⟨D, H, fun a ↦ (add_sub_cancel (D a) (Δ a)).symm⟩
  · rintro ⟨D, H, hdecomp⟩
    have hH : IsTwoLocal F (fun a : A ↦ (H a : M)) :=
      isTwoLocal_of_homogeneousMap_to_maxTriv H
    have hEq : Δ = (fun a : A ↦ (H a : M)) + (D : A → M) := by
      funext a
      simp only [Pi.add_apply, hdecomp a, add_comm]
    rw [hEq]
    exact IsTwoLocal.add_derivation hH D

/-- On any abelian Lie algebra over a field, the sum of two 2-local derivations is 2-local. -/
theorem isTwoLocal_add_of_isLieAbelian {Δ₁ Δ₂ : A → M}
    (h₁ : IsTwoLocal F Δ₁) (h₂ : IsTwoLocal F Δ₂) :
    IsTwoLocal F (Δ₁ + Δ₂) := by
  obtain ⟨D₁, H₁, h1⟩ := isTwoLocal_iff_exists_add_homog_of_isLieAbelian.mp h₁
  obtain ⟨D₂, H₂, h2⟩ := isTwoLocal_iff_exists_add_homog_of_isLieAbelian.mp h₂
  refine isTwoLocal_iff_exists_add_homog_of_isLieAbelian.mpr
    ⟨D₁ + D₂, H₁ + H₂, fun a ↦ ?_⟩
  simp only [Pi.add_apply, h1 a, h2 a, LieDerivation.add_apply, HomogeneousMap.add_apply,
    LieSubmodule.coe_add]
  abel

variable (F A M)

/-- The `F`-submodule of all 2-local derivations on an abelian Lie algebra `A`. -/
def abelianTwoLocalSubmodule : Submodule F (A → M) :=
  twoLocalSubmodule F A M fun _ _ h₁ h₂ ↦ isTwoLocal_add_of_isLieAbelian h₁ h₂

/-- Definitional unfolding of `LieDerivation.abelianTwoLocalSubmodule`. -/
theorem abelianTwoLocalSubmodule_def :
    abelianTwoLocalSubmodule F A M =
      twoLocalSubmodule F A M fun _ _ h₁ h₂ ↦ isTwoLocal_add_of_isLieAbelian h₁ h₂ :=
  rfl

@[simp, grind =]
theorem mem_abelianTwoLocalSubmodule_iff {Δ : A → M} :
    Δ ∈ abelianTwoLocalSubmodule F A M ↔ IsTwoLocal F Δ :=
  Iff.rfl

/-- As submodules of `A → M`, the 2-local derivations on an abelian Lie algebra equal the sum
of the derivation submodule and the homogeneous invariant submodule. -/
theorem twoLocalSubmodule_eq_sup_of_isLieAbelian :
    abelianTwoLocalSubmodule F A M =
      funSubmodule F A M ⊔ homogInvariantSubmodule F A M := by
  ext Δ
  rw [mem_abelianTwoLocalSubmodule_iff, isTwoLocal_iff_exists_add_homog_of_isLieAbelian,
    Submodule.mem_sup]
  constructor
  · rintro ⟨D, H, hdecomp⟩
    exact ⟨(D : A → M), ⟨D, rfl⟩, homogToFunLinearMap F A M H, ⟨H, rfl⟩,
      funext fun a ↦ (hdecomp a).symm⟩
  · rintro ⟨_, ⟨D, rfl⟩, _, ⟨H, rfl⟩, rfl⟩
    exact ⟨D, H, fun _ ↦ rfl⟩

/-- The intersection of `funSubmodule F A M` and `homogInvariantSubmodule F A M` consists
precisely of the `F`-linear maps `A → M^A`. -/
theorem funSubmodule_inf_homogInvariantSubmodule_of_isLieAbelian :
    funSubmodule F A M ⊓ homogInvariantSubmodule F A M = linearInvariantSubmodule F A M := by
  ext f
  rw [Submodule.mem_inf, mem_funSubmodule_iff, mem_homogInvariantSubmodule_iff,
    mem_linearInvariantSubmodule_iff]
  constructor
  · rintro ⟨⟨D, rfl⟩, ⟨_, hinv⟩⟩
    exact ⟨D.toLinearMap.isLinear, hinv⟩
  · rintro ⟨hlin, hinv⟩
    let L₀ : A →ₗ[F] LieModule.maxTrivSubmodule F A M :=
      { toFun := fun a ↦ ⟨f a, hinv a⟩
        map_add' := fun x y ↦ Subtype.ext (hlin.map_add x y)
        map_smul' := fun r x ↦ Subtype.ext (hlin.map_smul r x) }
    exact ⟨⟨ofLinearMapToMaxTriv L₀, rfl⟩, ⟨hlin.isHomogeneousMap, hinv⟩⟩

/-- Canonical `F`-linear isomorphism between the quotient of 2-local derivations by derivations
on an abelian Lie algebra `A` and `Homog_F(A, M^A) / Hom_F(A, M^A)`. -/
noncomputable def abelianTwoLocalQuotientEquiv :
    (abelianTwoLocalSubmodule F A M ⧸
        (funSubmodule F A M).comap (abelianTwoLocalSubmodule F A M).subtype) ≃ₗ[F]
      (HomogeneousMap F A (LieModule.maxTrivSubmodule F A M) ⧸
        HomogeneousMap.linearSubmodule F A (LieModule.maxTrivSubmodule F A M)) := by
  let P := homogInvariantSubmodule F A M
  let Q := funSubmodule F A M
  have hsup : abelianTwoLocalSubmodule F A M = P ⊔ Q := by
    rw [twoLocalSubmodule_eq_sup_of_isLieAbelian, sup_comm]
  let eSub : abelianTwoLocalSubmodule F A M ≃ₗ[F] (P ⊔ Q : Submodule F (A → M)) :=
    LinearEquiv.ofEq _ _ hsup
  have hmap1 : (Q.comap (abelianTwoLocalSubmodule F A M).subtype).map eSub.toLinearMap =
      Q.comap (P ⊔ Q).subtype := by
    ext ⟨f, hf⟩
    rw [Submodule.mem_map, Submodule.mem_comap]
    constructor
    · rintro ⟨⟨g, hg⟩, hgQ, hEq⟩
      have hfg : g = f := congrArg Subtype.val hEq
      subst hfg
      exact hgQ
    · intro hfQ
      exact ⟨⟨f, hsup.symm ▸ hf⟩, hfQ, rfl⟩
  let e1 : (abelianTwoLocalSubmodule F A M ⧸
        Q.comap (abelianTwoLocalSubmodule F A M).subtype) ≃ₗ[F]
      ((P ⊔ Q : Submodule F (A → M)) ⧸ Q.comap (P ⊔ Q).subtype) :=
    Submodule.Quotient.equiv _ _ eSub hmap1
  let e2 := (LinearMap.quotientInfEquivSupQuotient P Q).symm
  let eP : HomogeneousMap F A (LieModule.maxTrivSubmodule F A M) ≃ₗ[F] P :=
    LinearEquiv.ofInjective (homogToFunLinearMap F A M) (homogToFunLinearMap_injective F A M)
  have hmap2 :
      (HomogeneousMap.linearSubmodule F A (LieModule.maxTrivSubmodule F A M)).map
        eP.toLinearMap = P.comap P.subtype ⊓ Q.comap P.subtype := by
    ext ⟨f, hf⟩
    rw [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap]
    constructor
    · rintro ⟨H, hH, hEq⟩
      have hfEq : homogToFunLinearMap F A M H = f := congrArg Subtype.val hEq
      have hlin : f ∈ linearInvariantSubmodule F A M := ⟨H, hH, hfEq⟩
      rw [← funSubmodule_inf_homogInvariantSubmodule_of_isLieAbelian] at hlin
      exact ⟨hf, hlin.1⟩
    · rintro ⟨_, hfQ⟩
      have hlin : f ∈ linearInvariantSubmodule F A M := by
        rw [← funSubmodule_inf_homogInvariantSubmodule_of_isLieAbelian]
        exact ⟨hfQ, hf⟩
      obtain ⟨H, hH, hEq⟩ := hlin
      exact ⟨H, hH, Subtype.ext hEq⟩
  let e3 : (HomogeneousMap F A (LieModule.maxTrivSubmodule F A M) ⧸
        HomogeneousMap.linearSubmodule F A (LieModule.maxTrivSubmodule F A M)) ≃ₗ[F]
      (P ⧸ (P.comap P.subtype ⊓ Q.comap P.subtype)) :=
    Submodule.Quotient.equiv _ _ eP hmap2
  exact e1.trans (e2.trans e3.symm)

@[simp, grind =]
theorem abelianTwoLocalQuotientEquiv_symm_mk
    (H : HomogeneousMap F A (LieModule.maxTrivSubmodule F A M)) :
    (abelianTwoLocalQuotientEquiv F A M).symm (Submodule.Quotient.mk H) =
      Submodule.Quotient.mk
        ⟨homogToFunLinearMap F A M H, isTwoLocal_of_homogeneousMap_to_maxTriv H⟩ :=
  rfl

@[simp, grind =]
theorem abelianTwoLocalQuotientEquiv_mk_homog
    (H : HomogeneousMap F A (LieModule.maxTrivSubmodule F A M)) :
    abelianTwoLocalQuotientEquiv F A M
        (Submodule.Quotient.mk
          ⟨homogToFunLinearMap F A M H, isTwoLocal_of_homogeneousMap_to_maxTriv H⟩) =
      Submodule.Quotient.mk H := by
  rw [← abelianTwoLocalQuotientEquiv_symm_mk, LinearEquiv.apply_symm_apply]

/-- Definitional characterization of `LieDerivation.abelianTwoLocalQuotientEquiv`: if a 2-local
derivation `Δ` decomposes as `D + H` with `D : LieDerivation F A M` and
`H : HomogeneousMap F A M^A`, then `abelianTwoLocalQuotientEquiv` sends the coset of `Δ` modulo
`Der(A, M)` to the coset of `H` modulo `Hom_F(A, M^A)`. -/
theorem abelianTwoLocalQuotientEquiv_def
    (Δ : abelianTwoLocalSubmodule F A M) (D : LieDerivation F A M)
    (H : HomogeneousMap F A (LieModule.maxTrivSubmodule F A M))
    (hΔ : (Δ : A → M) = (D : A → M) + homogToFunLinearMap F A M H) :
    abelianTwoLocalQuotientEquiv F A M (Submodule.Quotient.mk Δ) =
      Submodule.Quotient.mk H := by
  have hmk :
      (Submodule.Quotient.mk Δ :
          abelianTwoLocalSubmodule F A M ⧸
            (funSubmodule F A M).comap (abelianTwoLocalSubmodule F A M).subtype) =
        Submodule.Quotient.mk
          ⟨homogToFunLinearMap F A M H, isTwoLocal_of_homogeneousMap_to_maxTriv H⟩ := by
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    refine ⟨D, funext fun a ↦ ?_⟩
    change D a = Δ.1 a - homogToFunLinearMap F A M H a
    rw [hΔ, Pi.add_apply, add_sub_cancel_right]
  rw [hmk, abelianTwoLocalQuotientEquiv_mk_homog]

variable {F A M}

private lemma mem_linearSubmodule_of_rank_le_one {X Y : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] (hrank : Module.rank F X ≤ 1) (H : HomogeneousMap F X Y) :
    H ∈ HomogeneousMap.linearSubmodule F X Y := by
  rw [HomogeneousMap.mem_linearSubmodule_iff_add]
  obtain ⟨v, hv⟩ := rank_le_one_iff.mp hrank
  intro x y
  obtain ⟨cx, rfl⟩ := hv x
  obtain ⟨cy, rfl⟩ := hv y
  rw [← add_smul, H.map_smul, H.map_smul, H.map_smul, add_smul]

private lemma exists_dual_linearIndependent_of_one_lt_rank {X : Type*} [AddCommGroup X]
    [Module F X] (hrank : 1 < Module.rank F X) :
    ∃ α β : Module.Dual F X, LinearIndependent F ![α, β] := by
  let b := Module.Basis.ofVectorSpace F X
  have hnot_sub : ¬ Subsingleton (Module.Basis.ofVectorSpaceIndex F X) := by
    intro hsub
    have hle : Module.rank F X ≤ 1 := by
      rw [← b.mk_eq_rank'']
      exact Cardinal.mk_le_one_iff_set_subsingleton.mpr fun i hi j hj ↦
        congrArg Subtype.val (Subsingleton.elim (⟨i, hi⟩ : Module.Basis.ofVectorSpaceIndex F X)
          ⟨j, hj⟩)
    exact not_lt_of_ge hle hrank
  have hnt : Nontrivial (Module.Basis.ofVectorSpaceIndex F X) :=
    not_subsingleton_iff_nontrivial.mp hnot_sub
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Module.Basis.ofVectorSpaceIndex F X)
  refine ⟨b.coord i, b.coord j, ?_⟩
  rw [LinearIndependent.pair_iff]
  intro c d hcd
  have hi : c = 0 := by
    simpa [b.coord_apply, b.repr_self, hij.symm] using LinearMap.congr_fun hcd (b i)
  have hj : d = 0 := by
    simpa [b.coord_apply, b.repr_self, hij] using LinearMap.congr_fun hcd (b j)
  exact ⟨hi, hj⟩

/-- **Exact linearity dichotomy for abelian Lie algebras (dimension-free)**: over any field `F`,
every 2-local derivation `A → M` on an abelian Lie algebra `A` is a Lie derivation if and only if
`Module.rank F A ≤ 1` or `LieModule.maxTrivSubmodule F A M = ⊥`. -/
theorem forall_isTwoLocal_exists_derivation_iff_of_isLieAbelian :
    (∀ Δ : A → M, IsTwoLocal F Δ → ∃ D : LieDerivation F A M, (D : A → M) = Δ) ↔
      Module.rank F A ≤ 1 ∨ LieModule.maxTrivSubmodule F A M = ⊥ := by
  constructor
  · intro hall
    by_contra h
    push Not at h
    rcases h with ⟨hrank, hinv⟩
    obtain ⟨α, β, hli⟩ := exists_dual_linearIndependent_of_one_lt_rank (F := F) hrank
    have hne : ∃ v₀ : LieModule.maxTrivSubmodule F A M, v₀ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      apply hinv
      rw [LieSubmodule.eq_bot_iff]
      intro m hm
      exact congrArg Subtype.val (hall0 ⟨m, hm⟩)
    obtain ⟨v₀, hv₀⟩ := hne
    let H := HomogeneousMap.rational α β v₀
    obtain ⟨D, hD⟩ := hall _ (isTwoLocal_of_homogeneousMap_to_maxTriv H)
    have hlin : H ∈ HomogeneousMap.linearSubmodule F A (LieModule.maxTrivSubmodule F A M) := by
      rw [HomogeneousMap.mem_linearSubmodule_iff_add]
      intro x y
      apply Subtype.ext
      have hx : D x = (H x : M) := congrFun hD x
      have hy : D y = (H y : M) := congrFun hD y
      have hxy : D (x + y) = (H (x + y) : M) := congrFun hD (x + y)
      rw [← hxy, map_add, hx, hy]
      rfl
    exact HomogeneousMap.rational_notMem_linearSubmodule hli hv₀ hlin
  · rintro (hrank | hinv) Δ hΔ
    · obtain ⟨D, H, hdecomp⟩ := isTwoLocal_iff_exists_add_homog_of_isLieAbelian.mp hΔ
      obtain ⟨L₀, hL⟩ := (HomogeneousMap.mem_linearSubmodule F A _).mp
        (mem_linearSubmodule_of_rank_le_one hrank H)
      refine ⟨D + ofLinearMapToMaxTriv L₀, funext fun a ↦ ?_⟩
      rw [LieDerivation.add_apply, ofLinearMapToMaxTriv_apply, hdecomp a]
      congr 1
      exact congrArg Subtype.val (DFunLike.congr_fun hL a)
    · obtain ⟨D, H, hdecomp⟩ := isTwoLocal_iff_exists_add_homog_of_isLieAbelian.mp hΔ
      refine ⟨D, funext fun a ↦ ?_⟩
      have hHa : (H a : M) = 0 := by
        have hm : (H a : M) ∈ (⊥ : LieSubmodule F A M) := hinv ▸ (H a).2
        exact (LieSubmodule.mem_bot (H a : M)).mp hm
      rw [hdecomp a, hHa, add_zero]

/-- **Exact linearity dichotomy for finite-dimensional abelian Lie algebras**: when `A` is
finite-dimensional over `F`, every 2-local derivation `A → M` is a Lie derivation if and only if
`Module.finrank F A ≤ 1` or `LieModule.maxTrivSubmodule F A M = ⊥`. -/
theorem forall_isTwoLocal_exists_derivation_iff_finrank_of_isLieAbelian [FiniteDimensional F A] :
    (∀ Δ : A → M, IsTwoLocal F Δ → ∃ D : LieDerivation F A M, (D : A → M) = Δ) ↔
      Module.finrank F A ≤ 1 ∨ LieModule.maxTrivSubmodule F A M = ⊥ := by
  rw [forall_isTwoLocal_exists_derivation_iff_of_isLieAbelian,
    ← Module.finrank_eq_rank, Nat.cast_le_one]

end LieDerivation

end AbelianClassification

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace LieDerivation

/-- Non-vacuity and sharpness witness: on the 2-dimensional abelian Lie algebra `Fin 2 → ℚ`
acting trivially on `ℚ`, there exists an explicit nonlinear 2-local derivation (built from
`HomogeneousMap.rational`) that is not a Lie derivation. -/
theorem exists_nonlinear_isTwoLocal_fin_two_rat :
    let _ : LieRing (Fin 2 → ℚ) := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℚ (Fin 2 → ℚ) := LieAlgebra.ofAssociativeAlgebra
    ∃ Δ : (Fin 2 → ℚ) → TrivialLieModule ℚ (Fin 2 → ℚ) ℚ,
      IsTwoLocal ℚ Δ ∧
        ¬ ∃ D : LieDerivation ℚ (Fin 2 → ℚ) (TrivialLieModule ℚ (Fin 2 → ℚ) ℚ),
          (D : (Fin 2 → ℚ) → TrivialLieModule ℚ (Fin 2 → ℚ) ℚ) = Δ := by
  let _ : LieRing (Fin 2 → ℚ) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ (Fin 2 → ℚ) := LieAlgebra.ofAssociativeAlgebra
  have _ : IsLieAbelian (Fin 2 → ℚ) := isMulCommutative_iff_isLieAbelian.mp inferInstance
  let M := TrivialLieModule ℚ (Fin 2 → ℚ) ℚ
  let v₀ : LieModule.maxTrivSubmodule ℚ (Fin 2 → ℚ) M :=
    ⟨(1 : ℚ), (LieModule.mem_maxTrivSubmodule ℚ (Fin 2 → ℚ) M _).mpr fun _ ↦ rfl⟩
  let H := HomogeneousMap.rational
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0)
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1) v₀
  refine ⟨fun a ↦ (H a : M), isTwoLocal_of_homogeneousMap_to_maxTriv H, ?_⟩
  rintro ⟨D, hD⟩
  have hli : LinearIndependent ℚ
      ![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0,
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    exact ⟨by simpa using LinearMap.congr_fun hab ![1, 0],
      by simpa using LinearMap.congr_fun hab ![0, 1]⟩
  have hv₀ : v₀ ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
  have hlin : H ∈ HomogeneousMap.linearSubmodule ℚ (Fin 2 → ℚ)
      (LieModule.maxTrivSubmodule ℚ (Fin 2 → ℚ) M) := by
    rw [HomogeneousMap.mem_linearSubmodule_iff_add]
    intro x y
    apply Subtype.ext
    have hx : D x = (H x : M) := congrFun hD x
    have hy : D y = (H y : M) := congrFun hD y
    have hxy : D (x + y) = (H (x + y) : M) := congrFun hD (x + y)
    rw [← hxy, map_add, hx, hy]
    rfl
  exact HomogeneousMap.rational_notMem_linearSubmodule hli hv₀ hlin

/-- Non-vacuity witness: on the 1-dimensional abelian Lie algebra `Fin 1 → ℚ` acting trivially
on `ℚ`, every 2-local derivation is a Lie derivation. -/
theorem forall_isTwoLocal_exists_derivation_fin_one_rat :
    let _ : LieRing (Fin 1 → ℚ) := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℚ (Fin 1 → ℚ) := LieAlgebra.ofAssociativeAlgebra
    ∀ Δ : (Fin 1 → ℚ) → TrivialLieModule ℚ (Fin 1 → ℚ) ℚ,
      IsTwoLocal ℚ Δ →
      ∃ D : LieDerivation ℚ (Fin 1 → ℚ) (TrivialLieModule ℚ (Fin 1 → ℚ) ℚ),
        (D : (Fin 1 → ℚ) → TrivialLieModule ℚ (Fin 1 → ℚ) ℚ) = Δ := by
  let _ : LieRing (Fin 1 → ℚ) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ (Fin 1 → ℚ) := LieAlgebra.ofAssociativeAlgebra
  have _ : IsLieAbelian (Fin 1 → ℚ) := isMulCommutative_iff_isLieAbelian.mp inferInstance
  exact (forall_isTwoLocal_exists_derivation_iff_finrank_of_isLieAbelian
    (F := ℚ) (A := Fin 1 → ℚ) (M := TrivialLieModule ℚ (Fin 1 → ℚ) ℚ)).mpr
    (Or.inl (by simp))

/-- Non-tautology witness for `LieDerivation.IsTwoLocal`: the constant map `x ↦ 1` on `ℚ`
(viewed as a 1-dimensional abelian Lie algebra acting on itself) is not a 2-local derivation. -/
theorem not_isTwoLocal_const_one_rat :
    let _ : LieRing ℚ := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra
    ¬ IsTwoLocal ℚ (fun _ : ℚ ↦ (1 : ℚ)) :=
  let _ : LieRing ℚ := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra
  fun h ↦ one_ne_zero h.map_zero

end LieDerivation

end Witnesses

end
