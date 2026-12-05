/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.Supertrace
public import PaperLib.Algebra.Superalgebra.Supercommutator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quillen Superconnections, Bianchi Identities, Transgression, and Spectral Slab Scaling

This module develops the algebraic and analytic theory of Quillen superconnections on internally
`ZMod 2`-graded algebras (superalgebras), supertrace functionals vanishing on Koszul
supercommutators, differential-compatible covariant superderivations, Quillen's transgression and
Chern-character closedness formulas, and Bismut–Quillen finite-dimensional spectral slab scaling
cocycles.

1. **Abstract superconnections, curvature, supertrace functionals, and covariant superderivations**:
   the superconnection curvature `D ^ 2` (`Superalgebra.superconnectionCurvature`), `R`-linear
   supertrace maps annihilating homogeneous Koszul supercommutators (`Superalgebra.IsSupertraceMap`)
   with linear-space closure and the canonical bridge from `Superalgebra.supertrace`, power
   superconnection characters (`Superalgebra.superconnectionPowerChar`), differential-compatible
   supertrace triples (`Superalgebra.IsDiffCompatibleSupertrace`), covariant superderivations
   `d_A + [D, -]_s` (`Superalgebra.covariantSuperderivation`), and Bismut–Quillen spectral slab
   factors (`Superalgebra.quillenSpectralSlabFactor`).
2. **Curvature parity, algebraic Bianchi identities, and affine variation**:
   even parity of `F(D) = D ^ 2` and `F(D) ^ k` for odd `D ∈ 𝒜 1`, the odd self-bracket identity
   `[D, D]_s = 2 • F(D)`, algebraic Bianchi identities `[D, F(D)]_s = 0` and `[D, F(D) ^ k]_s = 0`
   (together with their `innerSuperderivation` counterparts), quadratic curvature expansion along
   affine superconnection families `D + t • α` (`Superalgebra.affineSuperconnection`), and the
   rewrite of first-order directional variations into sums of odd-odd supercommutators.
3. **Quillen transgression, closedness of superconnection characters, and spectral slab cocycles**:
   algebraic vanishing of directional supertrace variations, zero-derivative constancy of
   `t ↦ τ ((D₀ + t • α) ^ (2 * k))` on normed real superalgebras, odd superderivation structure of
   `covariantSuperderivation`, differential Bianchi propagation to `F ^ k`, `d_M`-closedness of
   `τ (F ^ k)`, Quillen's transgression identity
   `τ (∑ j < k, F ^ j * ∇_D α * F ^ (k - 1 - j)) = k • d_M (τ (α * F ^ (k - 1)))`, the concrete
   differential-graded curvature element `d_A D + D ^ 2` when `d_A ^ 2 = 0`, and positivity,
   multiplicative cocycle, square-determinant, and norm-rescaling continuous linear equivalence
   laws (`Superalgebra.quillenSlabScaleEquiv`) for spectral slab factors.
4. **Nontriviality and separation witnesses**:
   characteristic-free `[Nontrivial R]` positive and negative witnesses for `IsSupertraceMap` and
   `IsDiffCompatibleSupertrace` on `Module.End R (R × R)`.

## Main declarations

- `Superalgebra.superconnectionCurvature`: the curvature square `D ^ 2` of an element `D`.
- `Superalgebra.IsSupertraceMap`, `Superalgebra.isSupertraceMap_supertrace`: `R`-linear maps
  annihilating all homogeneous Koszul supercommutators, with canonical realization by
  `Superalgebra.supertrace`.
- `Superalgebra.superconnectionPowerChar`: the `k`-th power character `τ (F(D) ^ k)`.
- `Superalgebra.IsDiffCompatibleSupertrace`: compatibility `d_M ∘ₗ τ = τ ∘ₗ d_A` of a supertrace
  map with an odd superderivation `d_A` and codomain differential `d_M`.
- `Superalgebra.covariantSuperderivation`,
  `Superalgebra.isSuperderivation_covariantSuperderivation`: the covariant odd superderivation
  `d_A + innerSuperderivation 𝒜 1 D`.
- `Superalgebra.supercommutator_superconnectionCurvature_pow`,
  `Superalgebra.innerSuperderivation_superconnectionCurvature_pow`: algebraic Bianchi identities.
- `Superalgebra.affineSuperconnection`,
  `Superalgebra.superconnectionCurvature_affineSuperconnection`,
  `Superalgebra.sum_pow_mul_supercommutator_affine`: affine superconnection families, quadratic
  curvature expansion, and odd-odd supercommutator form of first-order variations.
- `Superalgebra.supertrace_sum_variation_affine_eq_zero`,
  `Superalgebra.hasDerivAt_supertrace_superconnectionCurvature_affine_pow`,
  `Superalgebra.supertrace_superconnectionCurvature_affine_pow_eq`: directional supertrace
  vanishing and real normed affine invariance of power characters.
- `Superalgebra.covariantSuperderivation_pow_eq_zero`,
  `Superalgebra.dM_supertrace_pow_eq_zero`,
  `Superalgebra.supertrace_sum_covariantSuperderivation_eq`: differential Bianchi power propagation,
  `d_M`-closedness of `τ (F ^ k)`, and Quillen's transgression formula.
- `Superalgebra.quillenSpectralSlabFactor`, `Superalgebra.quillenSpectralSlabFactor_mul`,
  `Superalgebra.quillenSlabScaleEquiv`: Bismut–Quillen spectral slab factors, multiplicative
  cocycle law, and norm-pullback continuous linear equivalences.
-/

@[expose] public section

namespace Superalgebra

open PaperLib.Superalgebra

/-! ### Abstract superconnections, curvature, supertrace maps, and spectral slab factors -/

section CurvatureDefs

/-- The superconnection curvature `F(D) = D ^ 2` of an element `D` in a semiring `A`. -/
def superconnectionCurvature {A : Type*} [Semiring A] (D : A) : A := D ^ 2

theorem superconnectionCurvature_def {A : Type*} [Semiring A] (D : A) :
    superconnectionCurvature D = D ^ 2 := rfl

/-- Product form `F(D) = D * D` of the superconnection curvature. -/
theorem superconnectionCurvature_eq_mul_self {A : Type*} [Semiring A] (D : A) :
    superconnectionCurvature D = D * D := sq D

@[simp, grind =] theorem superconnectionCurvature_zero {A : Type*} [Semiring A] :
    superconnectionCurvature (0 : A) = 0 := zero_pow two_ne_zero

@[simp, grind =] theorem superconnectionCurvature_one {A : Type*} [Semiring A] :
    superconnectionCurvature (1 : A) = 1 := one_pow 2

@[simp, grind =] theorem superconnectionCurvature_neg {A : Type*} [Ring A] (D : A) :
    superconnectionCurvature (-D) = superconnectionCurvature D := neg_sq D

/-- Central scalar homogeneity `F(r • D) = (r ^ 2) • F(D)` of superconnection curvature. -/
theorem superconnectionCurvature_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (r : R) (D : A) : superconnectionCurvature (r • D) = (r ^ 2) • superconnectionCurvature D :=
  smul_pow r D 2

/-- The `k`-th power of the superconnection curvature equals `D ^ (2 * k)`. -/
theorem superconnectionCurvature_pow {A : Type*} [Semiring A] (D : A) (k : ℕ) :
    superconnectionCurvature D ^ k = D ^ (2 * k) := (pow_mul D 2 k).symm

end CurvatureDefs

section SupertraceMapDefs
variable {R A M : Type*} [Semiring R] [Ring A] [Module R A] [AddCommMonoid M] [Module R M]

/-- An `R`-linear map `τ : A →ₗ[R] M` out of a ring `A` equipped with homogeneous submodules
`𝒜 : ZMod 2 → Submodule R A` is a *supertrace functional* if `τ` annihilates every Koszul
supercommutator `supercommutator i j x y` of homogeneous elements `x ∈ 𝒜 i` and `y ∈ 𝒜 j`. -/
def IsSupertraceMap (𝒜 : ZMod 2 → Submodule R A) (τ : A →ₗ[R] M) : Prop :=
  ∀ (i j : ZMod 2) {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → τ (supercommutator i j x y) = 0

/-- Explicit universally quantified characterization of `IsSupertraceMap`. -/
theorem isSupertraceMap_iff {𝒜 : ZMod 2 → Submodule R A} {τ : A →ₗ[R] M} :
    IsSupertraceMap 𝒜 τ ↔
      ∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j → τ (supercommutator i j x y) = 0 :=
  ⟨fun h i j _ _ hx hy ↦ h i j hx hy, fun h i j _ _ hx hy ↦ h i j _ _ hx hy⟩

/-- A supertrace functional vanishes on the Koszul supercommutator of any two homogeneous
elements. -/
theorem IsSupertraceMap.map_supercommutator {𝒜 : ZMod 2 → Submodule R A} {τ : A →ₗ[R] M}
    (hτ : IsSupertraceMap 𝒜 τ) {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    τ (supercommutator i j x y) = 0 := hτ i j hx hy

/-- The zero linear map is a supertrace functional. -/
theorem isSupertraceMap_zero (𝒜 : ZMod 2 → Submodule R A) :
    IsSupertraceMap 𝒜 (0 : A →ₗ[R] M) := fun _ _ _ _ _ _ ↦ rfl

/-- Supertrace functionals are closed under addition. -/
theorem IsSupertraceMap.add {𝒜 : ZMod 2 → Submodule R A} {τ₁ τ₂ : A →ₗ[R] M}
    (h₁ : IsSupertraceMap 𝒜 τ₁) (h₂ : IsSupertraceMap 𝒜 τ₂) : IsSupertraceMap 𝒜 (τ₁ + τ₂) :=
  fun i j _ _ hx hy ↦ by rw [LinearMap.add_apply, h₁ i j hx hy, h₂ i j hx hy, add_zero]

/-- Post-composing a supertrace functional with any `R`-linear map preserves the supertrace
property. -/
theorem IsSupertraceMap.comp_left {N : Type*} [AddCommMonoid N] [Module R N]
    {𝒜 : ZMod 2 → Submodule R A} {τ : A →ₗ[R] M} (hτ : IsSupertraceMap 𝒜 τ) (g : M →ₗ[R] N) :
    IsSupertraceMap 𝒜 (g.comp τ) :=
  fun i j _ _ hx hy ↦ by rw [LinearMap.comp_apply, hτ i j hx hy, map_zero]

/-- On a Koszul supercommutative graded ring, every `R`-linear map is a supertrace functional. -/
theorem isSupertraceMap_of_isSuperCommutative (𝒜 : ZMod 2 → Submodule R A) [IsSuperCommutative 𝒜]
    (τ : A →ₗ[R] M) : IsSupertraceMap 𝒜 τ :=
  fun _ _ _ _ hx hy ↦ by rw [IsSuperCommutative.supercommutator_eq_zero hx hy, map_zero]

/-- Supertrace functionals are closed under compatible scalar multiplication. -/
theorem IsSupertraceMap.smul {S : Type*} [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]
    {𝒜 : ZMod 2 → Submodule R A} {τ : A →ₗ[R] M} (hτ : IsSupertraceMap 𝒜 τ) (c : S) :
    IsSupertraceMap 𝒜 (c • τ) :=
  fun i j _ _ hx hy ↦ by rw [LinearMap.smul_apply, hτ i j hx hy, smul_zero]

end SupertraceMapDefs

section SupertraceMapGroup
variable {R A M : Type*} [Semiring R] [Ring A] [Module R A] [AddCommGroup M] [Module R M]

/-- Supertrace functionals into an additive group are closed under negation. -/
theorem IsSupertraceMap.neg {𝒜 : ZMod 2 → Submodule R A} {τ : A →ₗ[R] M}
    (hτ : IsSupertraceMap 𝒜 τ) : IsSupertraceMap 𝒜 (-τ) :=
  fun i j _ _ hx hy ↦ by rw [LinearMap.neg_apply, hτ i j hx hy, neg_zero]

/-- Supertrace functionals into an additive group are closed under subtraction. -/
theorem IsSupertraceMap.sub {𝒜 : ZMod 2 → Submodule R A} {τ₁ τ₂ : A →ₗ[R] M}
    (h₁ : IsSupertraceMap 𝒜 τ₁) (h₂ : IsSupertraceMap 𝒜 τ₂) : IsSupertraceMap 𝒜 (τ₁ - τ₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Koszul supercyclicity of a supertrace functional into an additive commutative group:
`τ (x * y) = koszulSign i j • τ (y * x)` for `x ∈ 𝒜 i` and `y ∈ 𝒜 j`. -/
theorem IsSupertraceMap.map_mul_of_mem {𝒜 : ZMod 2 → Submodule R A} {τ : A →ₗ[R] M}
    (hτ : IsSupertraceMap 𝒜 τ) {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    τ (x * y) = koszulSign i j • τ (y * x) := by
  have h := hτ i j hx hy
  rw [supercommutator_def, map_sub] at h
  have hsmul : τ (koszulSign i j • (y * x)) = koszulSign i j • τ (y * x) := by
    rcases Int.units_eq_one_or (koszulSign i j) with hs | hs <;> simp [hs]
  rw [hsmul] at h
  exact sub_eq_zero.mp h

/-- Even-factor cyclicity of a supertrace functional: if `x ∈ 𝒜 0` and `y ∈ 𝒜 j`, then
`τ (x * y) = τ (y * x)`. -/
theorem IsSupertraceMap.map_mul_of_mem_zero_left {𝒜 : ZMod 2 → Submodule R A} {τ : A →ₗ[R] M}
    (hτ : IsSupertraceMap 𝒜 τ) {j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 0) (hy : y ∈ 𝒜 j) :
    τ (x * y) = τ (y * x) := by
  simpa using hτ.map_mul_of_mem hx hy

end SupertraceMapGroup

/-- On any internally `ZMod 2`-decomposed `R`-module `(N, ℳ)` over a commutative ring `R`, the
endomorphism supertrace `Superalgebra.supertrace ℳ : Module.End R N →ₗ[R] R` is a supertrace
functional with respect to `TauCeti.LinearMap.homogeneousSubmodule ℳ ℳ`. -/
theorem isSupertraceMap_supertrace {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (ℳ : ZMod 2 → Submodule R N) [DirectSum.Decomposition ℳ] :
    IsSupertraceMap (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ ℳ)
      (supertrace ℳ) :=
  fun _ _ _ _ hf hg ↦
    supertrace_supercommutator ℳ
      (TauCeti.LinearMap.mem_homogeneousSubmodule.mp hf)
      (TauCeti.LinearMap.mem_homogeneousSubmodule.mp hg)

section PowerCharDefs
variable {R A M : Type*} [Semiring R] [Semiring A] [Module R A] [AddCommMonoid M] [Module R M]

/-- The `k`-th power superconnection character `ch_k^τ(D) = τ (F(D) ^ k)` of `D : A` under an
`R`-linear map `τ : A →ₗ[R] M`. -/
def superconnectionPowerChar (τ : A →ₗ[R] M) (D : A) (k : ℕ) : M :=
  τ (superconnectionCurvature D ^ k)

theorem superconnectionPowerChar_def (τ : A →ₗ[R] M) (D : A) (k : ℕ) :
    superconnectionPowerChar τ D k = τ (superconnectionCurvature D ^ k) := rfl

@[simp, grind =] theorem superconnectionPowerChar_zero (τ : A →ₗ[R] M) (D : A) :
    superconnectionPowerChar τ D 0 = τ 1 := by simp [superconnectionPowerChar_def]

@[simp, grind =] theorem superconnectionPowerChar_one (τ : A →ₗ[R] M) (D : A) :
    superconnectionPowerChar τ D 1 = τ (superconnectionCurvature D) := by
  simp [superconnectionPowerChar_def]

/-- Even-power representation `ch_k^τ(D) = τ (D ^ (2 * k))` of the `k`-th power superconnection
character. -/
theorem superconnectionPowerChar_eq_map_pow (τ : A →ₗ[R] M) (D : A) (k : ℕ) :
    superconnectionPowerChar τ D k = τ (D ^ (2 * k)) := by
  rw [superconnectionPowerChar_def, superconnectionCurvature_pow]

/-- At `D = 0`, all positive-degree power superconnection characters vanish. -/
theorem superconnectionPowerChar_zero_left_of_ne_zero (τ : A →ₗ[R] M) {k : ℕ} (hk : k ≠ 0) :
    superconnectionPowerChar τ 0 k = 0 := by
  rw [superconnectionPowerChar_def, superconnectionCurvature_zero, zero_pow hk, map_zero]

end PowerCharDefs

section DiffCompatibleDefs
variable {R A M : Type*} [Semiring R] [Ring A] [Module R A] [AddCommMonoid M] [Module R M]

/-- Differential compatibility of a supertrace functional `τ : A →ₗ[R] M` with an odd
superderivation `dA : A →ₗ[R] A` and an `R`-linear codomain differential `dM : M →ₗ[R] M`:
`τ` is a supertrace map, `dA` is an odd superderivation of parity `1`, and `dM ∘ₗ τ = τ ∘ₗ dA`. -/
def IsDiffCompatibleSupertrace (𝒜 : ZMod 2 → Submodule R A) (τ : A →ₗ[R] M)
    (dA : A →ₗ[R] A) (dM : M →ₗ[R] M) : Prop :=
  IsSupertraceMap 𝒜 τ ∧ IsSuperderivation 𝒜 1 dA ∧ dM.comp τ = τ.comp dA

theorem isDiffCompatibleSupertrace_def (𝒜 : ZMod 2 → Submodule R A) (τ : A →ₗ[R] M)
    (dA : A →ₗ[R] A) (dM : M →ₗ[R] M) :
    IsDiffCompatibleSupertrace 𝒜 τ dA dM =
      (IsSupertraceMap 𝒜 τ ∧ IsSuperderivation 𝒜 1 dA ∧ dM.comp τ = τ.comp dA) := rfl

/-- Pointwise characterization of `IsDiffCompatibleSupertrace`. -/
theorem isDiffCompatibleSupertrace_iff {𝒜 : ZMod 2 → Submodule R A} {τ : A →ₗ[R] M}
    {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} :
    IsDiffCompatibleSupertrace 𝒜 τ dA dM ↔
      IsSupertraceMap 𝒜 τ ∧ IsSuperderivation 𝒜 1 dA ∧ ∀ x : A, dM (τ x) = τ (dA x) :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun x ↦ LinearMap.congr_fun h₃ x⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, LinearMap.ext h₃⟩⟩

/-- Extraction of `IsSupertraceMap` from `IsDiffCompatibleSupertrace`. -/
theorem IsDiffCompatibleSupertrace.isSupertraceMap {𝒜 : ZMod 2 → Submodule R A} {τ : A →ₗ[R] M}
    {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} (h : IsDiffCompatibleSupertrace 𝒜 τ dA dM) :
    IsSupertraceMap 𝒜 τ := h.1

/-- Extraction of `IsSuperderivation 𝒜 1 dA` from `IsDiffCompatibleSupertrace`. -/
theorem IsDiffCompatibleSupertrace.isSuperderivation {𝒜 : ZMod 2 → Submodule R A} {τ : A →ₗ[R] M}
    {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} (h : IsDiffCompatibleSupertrace 𝒜 τ dA dM) :
    IsSuperderivation 𝒜 1 dA := h.2.1

/-- Linear-map intertwining identity `dM ∘ₗ τ = τ ∘ₗ dA` from `IsDiffCompatibleSupertrace`. -/
theorem IsDiffCompatibleSupertrace.comp_eq {𝒜 : ZMod 2 → Submodule R A} {τ : A →ₗ[R] M}
    {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} (h : IsDiffCompatibleSupertrace 𝒜 τ dA dM) :
    dM.comp τ = τ.comp dA := h.2.2

/-- Pointwise intertwining identity `dM (τ x) = τ (dA x)` from `IsDiffCompatibleSupertrace`. -/
theorem IsDiffCompatibleSupertrace.map_apply {𝒜 : ZMod 2 → Submodule R A} {τ : A →ₗ[R] M}
    {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} (h : IsDiffCompatibleSupertrace 𝒜 τ dA dM) (x : A) :
    dM (τ x) = τ (dA x) := LinearMap.congr_fun h.2.2 x

/-- Every supertrace functional is differential-compatible with the zero differentials on `A` and
`M`. -/
theorem IsSupertraceMap.isDiffCompatibleSupertrace_zero {𝒜 : ZMod 2 → Submodule R A}
    {τ : A →ₗ[R] M} (hτ : IsSupertraceMap 𝒜 τ) :
    IsDiffCompatibleSupertrace 𝒜 τ 0 0 :=
  ⟨hτ, isSuperderivation_zero 𝒜 1, by ext; simp⟩

end DiffCompatibleDefs

section CovariantSuperderivationDefs
variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]

/-- The covariant superderivation `∇_D = dA + innerSuperderivation 𝒜 1 D` associated to a linear
endomorphism `dA : A →ₗ[R] A` and an element `D : A`. -/
def covariantSuperderivation (dA : A →ₗ[R] A) (D : A) : A →ₗ[R] A :=
  dA + innerSuperderivation 𝒜 1 D

theorem covariantSuperderivation_def (dA : A →ₗ[R] A) (D : A) :
    covariantSuperderivation 𝒜 dA D = dA + innerSuperderivation 𝒜 1 D := rfl

@[simp, grind =] theorem covariantSuperderivation_apply (dA : A →ₗ[R] A) (D x : A) :
    covariantSuperderivation 𝒜 dA D x = dA x + innerSuperderivation 𝒜 1 D x := rfl

/-- On a homogeneous element `x ∈ 𝒜 j`, `covariantSuperderivation 𝒜 dA D x` evaluates to
`dA x + supercommutator 1 j D x`. -/
theorem covariantSuperderivation_apply_of_mem (dA : A →ₗ[R] A) (D : A) {j : ZMod 2} {x : A}
    (hx : x ∈ 𝒜 j) :
    covariantSuperderivation 𝒜 dA D x = dA x + supercommutator 1 j D x := by
  rw [covariantSuperderivation_apply, innerSuperderivation_apply_of_mem 𝒜 1 D hx]

@[simp, grind =] theorem covariantSuperderivation_zero_left (D : A) :
    covariantSuperderivation 𝒜 0 D = innerSuperderivation 𝒜 1 D := zero_add _

@[simp, grind =] theorem covariantSuperderivation_zero_right (dA : A →ₗ[R] A) :
    covariantSuperderivation 𝒜 dA 0 = dA := by
  rw [covariantSuperderivation_def, innerSuperderivation_zero, add_zero]

/-- Perturbing `D` by `α` shifts `covariantSuperderivation 𝒜 dA` by `innerSuperderivation 𝒜 1 α`. -/
theorem covariantSuperderivation_add_right (dA : A →ₗ[R] A) (D α : A) :
    covariantSuperderivation 𝒜 dA (D + α) =
      covariantSuperderivation 𝒜 dA D + innerSuperderivation 𝒜 1 α := by
  ext x
  simp only [covariantSuperderivation_apply, innerSuperderivation_add, LinearMap.add_apply,
    add_assoc]

end CovariantSuperderivationDefs

section SpectralSlabDefs

/-- The Bismut–Quillen spectral slab factor `∏ n ∈ Finset.Ico N₁ N₂, √(lam n)` between mode
cutoffs `N₁` and `N₂` for a spectral sequence `lam : ℕ → ℝ`. -/
noncomputable def quillenSpectralSlabFactor (lam : ℕ → ℝ) (N₁ N₂ : ℕ) : ℝ :=
  ∏ n ∈ Finset.Ico N₁ N₂, Real.sqrt (lam n)

theorem quillenSpectralSlabFactor_def (lam : ℕ → ℝ) (N₁ N₂ : ℕ) :
    quillenSpectralSlabFactor lam N₁ N₂ = ∏ n ∈ Finset.Ico N₁ N₂, Real.sqrt (lam n) := rfl

@[simp, grind =] theorem quillenSpectralSlabFactor_self (lam : ℕ → ℝ) (N : ℕ) :
    quillenSpectralSlabFactor lam N N = 1 := by simp [quillenSpectralSlabFactor_def]

/-- When `N₂ ≤ N₁`, the mode slab `[N₁, N₂)` is empty and `quillenSpectralSlabFactor` equals `1`. -/
theorem quillenSpectralSlabFactor_of_ge (lam : ℕ → ℝ) {N₁ N₂ : ℕ} (h : N₂ ≤ N₁) :
    quillenSpectralSlabFactor lam N₁ N₂ = 1 := by
  rw [quillenSpectralSlabFactor_def, Finset.Ico_eq_empty_of_le h, Finset.prod_empty]

/-- Extending the upper cutoff from `N₂` to `N₂ + 1` when `N₁ ≤ N₂` multiplies the slab factor by
`√(lam N₂)`. -/
theorem quillenSpectralSlabFactor_succ_right (lam : ℕ → ℝ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    quillenSpectralSlabFactor lam N₁ (N₂ + 1) =
      quillenSpectralSlabFactor lam N₁ N₂ * Real.sqrt (lam N₂) := by
  rw [quillenSpectralSlabFactor_def, quillenSpectralSlabFactor_def, Finset.prod_Ico_succ_top h]

end SpectralSlabDefs

/-! ### Curvature parity, algebraic Bianchi identities, and affine family variation -/

section BianchiAndParity

/-- For an odd superconnection `D ∈ 𝒜 1`, its curvature `F(D) = D ^ 2` is even (`∈ 𝒜 0`). -/
theorem superconnectionCurvature_mem_zero {R A : Type*} [Semiring R] [Semiring A] [Module R A]
    {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMul 𝒜] {D : A} (hD : D ∈ 𝒜 1) :
    superconnectionCurvature D ∈ 𝒜 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [superconnectionCurvature_eq_mul_self, ← h11]
  exact SetLike.mul_mem_graded hD hD

/-- For an odd superconnection `D ∈ 𝒜 1` and every `k : ℕ`, `F(D) ^ k` is even (`∈ 𝒜 0`). -/
theorem superconnectionCurvature_pow_mem_zero {R A : Type*} [Semiring R] [Semiring A] [Module R A]
    {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMonoid 𝒜] {D : A} (hD : D ∈ 𝒜 1) (k : ℕ) :
    superconnectionCurvature D ^ k ∈ 𝒜 0 := by
  simpa only [smul_zero] using SetLike.pow_mem_graded k (superconnectionCurvature_mem_zero hD)

/-- In any ring `A`, the odd self-supercommutator `[D, D]_s` equals `2 • F(D)`. -/
theorem supercommutator_self_eq_two_smul_curvature {A : Type*} [Ring A] (D : A) :
    supercommutator 1 1 D D = 2 • superconnectionCurvature D :=
  supercommutator_one_self D

/-- Any semiring element `D` commutes with every power of its curvature `F(D) ^ k`. -/
theorem commute_superconnectionCurvature_pow {A : Type*} [Semiring A] (D : A) (k : ℕ) :
    Commute D (superconnectionCurvature D ^ k) :=
  ((Commute.refl D).pow_right 2).pow_right k

/-- **Algebraic Bianchi identity**: `[D, F(D)]_s = D * F(D) - F(D) * D = 0` in any ring `A`. -/
@[grind =] theorem supercommutator_superconnectionCurvature {A : Type*} [Ring A] (D : A) :
    supercommutator 1 0 D (superconnectionCurvature D) = 0 := by
  rw [supercommutator_zero_right, sub_eq_zero]; exact (Commute.refl D).pow_right 2

/-- **Power algebraic Bianchi identity**: `[D, F(D) ^ k]_s = 0` for every `k : ℕ` in any ring
`A`. -/
@[grind =] theorem supercommutator_superconnectionCurvature_pow {A : Type*} [Ring A] (D : A)
    (k : ℕ) : supercommutator 1 0 D (superconnectionCurvature D ^ k) = 0 := by
  rw [supercommutator_zero_right, sub_eq_zero]; exact commute_superconnectionCurvature_pow D k

/-- **Adjoint algebraic Bianchi identity**: for an odd element `D ∈ 𝒜 1`, the inner odd
superderivation `innerSuperderivation 𝒜 1 D` annihilates `superconnectionCurvature D`. -/
theorem innerSuperderivation_superconnectionCurvature {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
    {D : A} (hD : D ∈ 𝒜 1) :
    innerSuperderivation 𝒜 1 D (superconnectionCurvature D) = 0 := by
  rw [innerSuperderivation_apply_of_mem 𝒜 1 D (superconnectionCurvature_mem_zero hD),
    supercommutator_superconnectionCurvature]

/-- **Power adjoint algebraic Bianchi identity**: for an odd element `D ∈ 𝒜 1` and every `k : ℕ`,
`innerSuperderivation 𝒜 1 D (superconnectionCurvature D ^ k) = 0`. -/
theorem innerSuperderivation_superconnectionCurvature_pow {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {D : A} (hD : D ∈ 𝒜 1) (k : ℕ) :
    innerSuperderivation 𝒜 1 D (superconnectionCurvature D ^ k) = 0 := by
  rw [innerSuperderivation_apply_of_mem 𝒜 1 D (superconnectionCurvature_pow_mem_zero hD k),
    supercommutator_superconnectionCurvature_pow]

/-- In any ring `A`, conjugating an odd-odd supercommutator `[D, α]_s` on the left by `F(D) ^ m`
and on the right by `F(D) ^ n` equals `[D, F(D) ^ m * α * F(D) ^ n]_s`. -/
theorem pow_curvature_mul_supercommutator_mul_pow {A : Type*} [Ring A] (D α : A) (m n : ℕ) :
    superconnectionCurvature D ^ m * supercommutator 1 1 D α * superconnectionCurvature D ^ n =
      supercommutator 1 1 D
        (superconnectionCurvature D ^ m * α * superconnectionCurvature D ^ n) := by
  have hm : superconnectionCurvature D ^ m * D = D * superconnectionCurvature D ^ m :=
    (commute_superconnectionCurvature_pow D m).symm
  have hn : D * superconnectionCurvature D ^ n = superconnectionCurvature D ^ n * D :=
    commute_superconnectionCurvature_pow D n
  rw [supercommutator_one_one, supercommutator_one_one, mul_add, add_mul]
  calc superconnectionCurvature D ^ m * (D * α) * superconnectionCurvature D ^ n +
        superconnectionCurvature D ^ m * (α * D) * superconnectionCurvature D ^ n
      = (superconnectionCurvature D ^ m * D) * α * superconnectionCurvature D ^ n +
          superconnectionCurvature D ^ m * α * (D * superconnectionCurvature D ^ n) := by
        simp only [mul_assoc]
    _ = (D * superconnectionCurvature D ^ m) * α * superconnectionCurvature D ^ n +
          superconnectionCurvature D ^ m * α * (superconnectionCurvature D ^ n * D) := by
        rw [hm, hn]
    _ = D * (superconnectionCurvature D ^ m * α * superconnectionCurvature D ^ n) +
          (superconnectionCurvature D ^ m * α * superconnectionCurvature D ^ n) * D := by
        simp only [mul_assoc]

end BianchiAndParity

section AffineSuperconnectionDefs
variable {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]

/-- The one-parameter affine family `D(t) = D + t • α` deforming `D` in direction `α`. -/
def affineSuperconnection (D α : A) (t : R) : A := D + t • α

theorem affineSuperconnection_def (D α : A) (t : R) :
    affineSuperconnection D α t = D + t • α := rfl

@[simp, grind =] theorem affineSuperconnection_zero_right (D α : A) :
    affineSuperconnection D α (0 : R) = D := by simp [affineSuperconnection_def]

@[simp, grind =] theorem affineSuperconnection_one_right (D α : A) :
    affineSuperconnection D α (1 : R) = D + α := by simp [affineSuperconnection_def]

@[simp, grind =] theorem affineSuperconnection_zero_perturbation (D : A) (t : R) :
    affineSuperconnection D 0 t = D := by simp [affineSuperconnection_def]

/-- Additive parameter re-centering along an affine superconnection line. -/
theorem affineSuperconnection_add (D α : A) (t s : R) :
    affineSuperconnection D α (t + s) =
      affineSuperconnection (affineSuperconnection D α t) α s := by
  rw [affineSuperconnection_def, affineSuperconnection_def, affineSuperconnection_def, add_smul,
    add_assoc]

/-- If `D ∈ 𝒜 1` and `α ∈ 𝒜 1` are odd, then `affineSuperconnection D α t ∈ 𝒜 1` for every
`t : R`. -/
theorem affineSuperconnection_mem_one {𝒜 : ZMod 2 → Submodule R A} {D α : A}
    (hD : D ∈ 𝒜 1) (hα : α ∈ 𝒜 1) (t : R) :
    affineSuperconnection D α t ∈ 𝒜 1 :=
  add_mem hD (Submodule.smul_mem _ t hα)

end AffineSuperconnectionDefs

section AffineSuperconnectionAlgebra

/-- **Quadratic curvature expansion**: along `D(t) = D + t • α`, the curvature expands as
`F(D(t)) = F(D) + t • [D, α]_s + (t ^ 2) • F(α)`. -/
theorem superconnectionCurvature_affineSuperconnection {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] (D α : A) (t : R) :
    superconnectionCurvature (affineSuperconnection D α t) =
      superconnectionCurvature D + t • supercommutator 1 1 D α +
        (t ^ 2) • superconnectionCurvature α := by
  calc superconnectionCurvature (affineSuperconnection D α t)
      = (D + t • α) * (D + t • α) := superconnectionCurvature_eq_mul_self _
    _ = D * D + (t • (D * α) + t • (α * D)) + (t * t) • (α * α) := by
        rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, smul_smul]
        abel
    _ = superconnectionCurvature D + t • supercommutator 1 1 D α +
          (t ^ 2) • superconnectionCurvature α := by
        rw [← smul_add, ← supercommutator_one_one, ← sq t,
          ← superconnectionCurvature_eq_mul_self D, ← superconnectionCurvature_eq_mul_self α]

/-- Along `D(t) = D + t • α`, the instantaneous odd-odd supercommutator `[D(t), α]_s` equals
`[D, α]_s + (2 * t) • F(α)`. -/
theorem supercommutator_affineSuperconnection_perturbation {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] (D α : A) (t : R) :
    supercommutator 1 1 (affineSuperconnection D α t) α =
      supercommutator 1 1 D α + (2 * t) • superconnectionCurvature α := by
  rw [affineSuperconnection_def, supercommutator_add_left, supercommutator_smul_left,
    supercommutator_self_eq_two_smul_curvature, two_nsmul, smul_add, ← add_smul, ← two_mul]

/-- Odd parity of the transgression summand `F(D(t)) ^ j * α * F(D(t)) ^ (k - 1 - j) ∈ 𝒜 1` when
`D ∈ 𝒜 1` and `α ∈ 𝒜 1`. -/
theorem pow_superconnectionCurvature_affine_mul_mem_one {R A : Type*} [Semiring R] [Semiring A]
    [Module R A] {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMonoid 𝒜] {D α : A}
    (hD : D ∈ 𝒜 1) (hα : α ∈ 𝒜 1) (t : R) (k j : ℕ) :
    superconnectionCurvature (affineSuperconnection D α t) ^ j * α *
      superconnectionCurvature (affineSuperconnection D α t) ^ (k - 1 - j) ∈ 𝒜 1 := by
  have hDt : affineSuperconnection D α t ∈ 𝒜 1 := affineSuperconnection_mem_one hD hα t
  have hF₁ := superconnectionCurvature_pow_mem_zero hDt j
  have hF₂ := superconnectionCurvature_pow_mem_zero hDt (k - 1 - j)
  have hdeg : (0 : ZMod 2) + 1 + 0 = 1 := by decide
  rw [← hdeg]
  exact SetLike.mul_mem_graded (SetLike.mul_mem_graded hF₁ hα) hF₂

/-- **First-order directional variation as a sum of odd-odd supercommutators**: for every `k : ℕ`,
`∑ j ∈ Finset.range k, F(t) ^ j * [D(t), α]_s * F(t) ^ (k - 1 - j)` equals
`∑ j ∈ Finset.range k, [D(t), F(t) ^ j * α * F(t) ^ (k - 1 - j)]_s`. -/
theorem sum_pow_mul_supercommutator_affine {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (D α : A) (t : R) (k : ℕ) :
    ∑ j ∈ Finset.range k,
      superconnectionCurvature (affineSuperconnection D α t) ^ j *
        supercommutator 1 1 (affineSuperconnection D α t) α *
        superconnectionCurvature (affineSuperconnection D α t) ^ (k - 1 - j) =
    ∑ j ∈ Finset.range k,
      supercommutator 1 1 (affineSuperconnection D α t)
        (superconnectionCurvature (affineSuperconnection D α t) ^ j * α *
          superconnectionCurvature (affineSuperconnection D α t) ^ (k - 1 - j)) :=
  Finset.sum_congr rfl fun j _ ↦
    pow_curvature_mul_supercommutator_mul_pow (affineSuperconnection D α t) α j (k - 1 - j)

end AffineSuperconnectionAlgebra

/-! ### Directional supertrace vanishing, real affine constancy, and Quillen transgression -/

section DirectionalSupertraceAndNormedConstancy

/-- **Purely algebraic directional variation vanishing**: if `τ : A →ₗ[R] M` is a supertrace
functional and `D, α ∈ 𝒜 1` are odd, then `τ` annihilates the directional variation sum
`∑ j ∈ Finset.range k, F(t) ^ j * [D(t), α]_s * F(t) ^ (k - 1 - j)` for all `t : R` and `k : ℕ`. -/
theorem supertrace_sum_variation_affine_eq_zero {R A M : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {τ : A →ₗ[R] M} (hτ : IsSupertraceMap 𝒜 τ) {D α : A} (hD : D ∈ 𝒜 1) (hα : α ∈ 𝒜 1)
    (t : R) (k : ℕ) :
    τ (∑ j ∈ Finset.range k,
      superconnectionCurvature (affineSuperconnection D α t) ^ j *
        supercommutator 1 1 (affineSuperconnection D α t) α *
        superconnectionCurvature (affineSuperconnection D α t) ^ (k - 1 - j)) = 0 := by
  rw [sum_pow_mul_supercommutator_affine, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦
    hτ 1 1 (affineSuperconnection_mem_one hD hα t)
      (pow_superconnectionCurvature_affine_mul_mem_one hD hα t k j)

private lemma hasDerivAt_pow_noncomm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f : ℝ → A} {f' : A} {t : ℝ} (hf : HasDerivAt f f' t) (k : ℕ) :
    HasDerivAt (fun s ↦ f s ^ k)
      (∑ j ∈ Finset.range k, f t ^ j * f' * f t ^ (k - 1 - j)) t := by
  refine (hf.fun_pow' k).congr_deriv ?_
  rw [← Finset.sum_range_reflect (fun j ↦ f t ^ j * f' * f t ^ (k - 1 - j)) k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.pred_eq_sub_one, Nat.sub_sub_self (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))]

/-- On a normed `ℝ`-algebra `A`, the affine line `s ↦ D₀ + s • α` has derivative `α` at every
`t : ℝ`. -/
theorem hasDerivAt_affineSuperconnection {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (D₀ α : A) (t : ℝ) :
    HasDerivAt (affineSuperconnection D₀ α) α t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • α) ((1 : ℝ) • α) t :=
    (hasDerivAt_id t).smul_const α
  rw [one_smul] at h1
  exact h1.const_add D₀

/-- On a normed `ℝ`-algebra `A`, the curvature curve `s ↦ F(D₀ + s • α)` has derivative
`[D(t), α]_s` at every `t : ℝ`. -/
theorem hasDerivAt_superconnectionCurvature_affine {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (D₀ α : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ superconnectionCurvature (affineSuperconnection D₀ α s))
      (supercommutator 1 1 (affineSuperconnection D₀ α t) α) t := by
  have h := hasDerivAt_affineSuperconnection D₀ α t
  have hmul : HasDerivAt (fun s : ℝ ↦ affineSuperconnection D₀ α s * affineSuperconnection D₀ α s)
      (α * affineSuperconnection D₀ α t + affineSuperconnection D₀ α t * α) t := h.mul h
  have heq : (fun s : ℝ ↦ superconnectionCurvature (affineSuperconnection D₀ α s)) =
      (fun s : ℝ ↦ affineSuperconnection D₀ α s * affineSuperconnection D₀ α s) := by
    ext s; exact sq (affineSuperconnection D₀ α s)
  have hcomm : α * affineSuperconnection D₀ α t + affineSuperconnection D₀ α t * α =
      supercommutator 1 1 (affineSuperconnection D₀ α t) α := by
    rw [supercommutator_one_one, add_comm]
  rwa [heq, ← hcomm]

/-- Noncommutative Leibniz power derivative of `s ↦ F(D₀ + s • α) ^ k` on a normed `ℝ`-algebra
`A`. -/
theorem hasDerivAt_superconnectionCurvature_affine_pow {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] (D₀ α : A) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ superconnectionCurvature (affineSuperconnection D₀ α s) ^ k)
      (∑ j ∈ Finset.range k,
        superconnectionCurvature (affineSuperconnection D₀ α t) ^ j *
          supercommutator 1 1 (affineSuperconnection D₀ α t) α *
          superconnectionCurvature (affineSuperconnection D₀ α t) ^ (k - 1 - j)) t :=
  hasDerivAt_pow_noncomm (hasDerivAt_superconnectionCurvature_affine D₀ α t) k

/-- **Zero derivative of affine power superconnection characters**: on a normed `ℝ`-superalgebra
`(A, 𝒜)` with a continuous linear supertrace functional `τ : A →L[ℝ] N` and odd elements
`D₀, α ∈ 𝒜 1`, the curve `s ↦ τ (F(D₀ + s • α) ^ k)` has derivative `0` at every `t : ℝ`. -/
theorem hasDerivAt_supertrace_superconnectionCurvature_affine_pow {A N : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] [NormedAddCommGroup N] [NormedSpace ℝ N]
    {𝒜 : ZMod 2 → Submodule ℝ A} [GradedAlgebra 𝒜] {τ : A →L[ℝ] N}
    (hτ : IsSupertraceMap 𝒜 τ.toLinearMap) {D₀ α : A} (hD₀ : D₀ ∈ 𝒜 1) (hα : α ∈ 𝒜 1)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ τ (superconnectionCurvature (affineSuperconnection D₀ α s) ^ k))
      0 t := by
  have hd := (hasDerivAt_const t τ).clm_apply
    (hasDerivAt_superconnectionCurvature_affine_pow D₀ α k t)
  have hzero : τ (∑ j ∈ Finset.range k,
      superconnectionCurvature (affineSuperconnection D₀ α t) ^ j *
        supercommutator 1 1 (affineSuperconnection D₀ α t) α *
        superconnectionCurvature (affineSuperconnection D₀ α t) ^ (k - 1 - j)) = 0 :=
    supertrace_sum_variation_affine_eq_zero hτ hD₀ hα t k
  simpa only [zero_apply, zero_add, hzero] using hd

/-- **Real normed affine constancy of power superconnection characters**: on a normed
`ℝ`-superalgebra `(A, 𝒜)` with a continuous linear supertrace functional `τ : A →L[ℝ] N`, deforming
an odd superconnection `D₀ ∈ 𝒜 1` along any odd perturbation `α ∈ 𝒜 1` leaves
`τ (F(D₀ + t • α) ^ k)` invariant for all `t : ℝ` and `k : ℕ`. -/
theorem supertrace_superconnectionCurvature_affine_pow_eq {A N : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] [NormedAddCommGroup N] [NormedSpace ℝ N]
    {𝒜 : ZMod 2 → Submodule ℝ A} [GradedAlgebra 𝒜] {τ : A →L[ℝ] N}
    (hτ : IsSupertraceMap 𝒜 τ.toLinearMap) {D₀ α : A} (hD₀ : D₀ ∈ 𝒜 1) (hα : α ∈ 𝒜 1)
    (t : ℝ) (k : ℕ) :
    τ (superconnectionCurvature (affineSuperconnection D₀ α t) ^ k) =
      τ (superconnectionCurvature D₀ ^ k) := by
  let f : ℝ → N := fun s ↦ τ (superconnectionCurvature (affineSuperconnection D₀ α s) ^ k)
  have hf : ∀ s : ℝ, HasDerivAt f 0 s :=
    hasDerivAt_supertrace_superconnectionCurvature_affine_pow hτ hD₀ hα k
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt)
    (fun s ↦ (hf s).deriv) t 0
  simpa only [f, affineSuperconnection_zero_right] using hconst

/-- Even-power form `τ ((D₀ + t • α) ^ (2 * k)) = τ (D₀ ^ (2 * k))` of real normed affine
constancy. -/
theorem supertrace_affineSuperconnection_even_pow_eq {A N : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] [NormedAddCommGroup N] [NormedSpace ℝ N]
    {𝒜 : ZMod 2 → Submodule ℝ A} [GradedAlgebra 𝒜] {τ : A →L[ℝ] N}
    (hτ : IsSupertraceMap 𝒜 τ.toLinearMap) {D₀ α : A} (hD₀ : D₀ ∈ 𝒜 1) (hα : α ∈ 𝒜 1)
    (t : ℝ) (k : ℕ) :
    τ (affineSuperconnection D₀ α t ^ (2 * k)) = τ (D₀ ^ (2 * k)) := by
  rw [← superconnectionCurvature_pow, ← superconnectionCurvature_pow]
  exact supertrace_superconnectionCurvature_affine_pow_eq hτ hD₀ hα t k

end DirectionalSupertraceAndNormedConstancy

section DifferentialGradedTransgression

/-- When `dA` is an odd superderivation and `D ∈ 𝒜 1` is odd, `covariantSuperderivation 𝒜 dA D` is
an odd superderivation of parity `1`. -/
theorem isSuperderivation_covariantSuperderivation {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
    {dA : A →ₗ[R] A} (hdA : IsSuperderivation 𝒜 1 dA) {D : A} (hD : D ∈ 𝒜 1) :
    IsSuperderivation 𝒜 1 (covariantSuperderivation 𝒜 dA D) :=
  hdA.add (isSuperderivation_innerSuperderivation hD)

/-- Any superderivation on a graded algebra that annihilates an even element `F ∈ 𝒜 0` annihilates
`F ^ k` for every `k : ℕ`. -/
theorem IsSuperderivation.map_pow_eq_zero_of_mem_zero {R A : Type*} [Semiring R] [Ring A]
    [Module R A] {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMonoid 𝒜] {d : ZMod 2}
    {δ : A →ₗ[R] A} (hδ : IsSuperderivation 𝒜 d δ) {F : A} (hF : F ∈ 𝒜 0) (hδF : δ F = 0) :
    ∀ k : ℕ, δ (F ^ k) = 0
  | 0 => by rw [pow_zero, hδ.map_one]
  | k + 1 => by
    rw [pow_succ', hδ.leibniz hF (F ^ k), hδF, zero_mul, zero_add,
      hδ.map_pow_eq_zero_of_mem_zero hF hδF k, mul_zero, smul_zero]

/-- **Differential Bianchi power propagation**: if `dA` is an odd superderivation, `D ∈ 𝒜 1`, and
`F ∈ 𝒜 0` satisfies `covariantSuperderivation 𝒜 dA D F = 0`, then
`covariantSuperderivation 𝒜 dA D (F ^ k) = 0` for all `k : ℕ`. -/
theorem covariantSuperderivation_pow_eq_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}
    (hdA : IsSuperderivation 𝒜 1 dA) {D F : A} (hD : D ∈ 𝒜 1) (hF : F ∈ 𝒜 0)
    (hBianchi : covariantSuperderivation 𝒜 dA D F = 0) (k : ℕ) :
    covariantSuperderivation 𝒜 dA D (F ^ k) = 0 :=
  (isSuperderivation_covariantSuperderivation hdA hD).map_pow_eq_zero_of_mem_zero hF hBianchi k

/-- Under differential compatibility `(τ, dA, dM)` and `D ∈ 𝒜 1`, the supertrace functional
intertwines `covariantSuperderivation 𝒜 dA D` with `dM` on all of `A`:
`τ (covariantSuperderivation 𝒜 dA D x) = dM (τ x)`. -/
theorem IsDiffCompatibleSupertrace.supertrace_covariantSuperderivation {R A M : Type*} [CommRing R]
    [Ring A] [Algebra R A] [AddCommMonoid M] [Module R M] {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {τ : A →ₗ[R] M} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M}
    (hcompat : IsDiffCompatibleSupertrace 𝒜 τ dA dM) {D : A} (hD : D ∈ 𝒜 1) (x : A) :
    τ (covariantSuperderivation 𝒜 dA D x) = dM (τ x) := by
  have hcomp : τ.comp (covariantSuperderivation 𝒜 dA D) = dM.comp τ :=
    linearMap_ext_of_mem 𝒜 fun j y hy ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        covariantSuperderivation_apply_of_mem 𝒜 dA D hy, map_add,
        hcompat.isSupertraceMap 1 j hD hy, add_zero, hcompat.map_apply]
  exact LinearMap.congr_fun hcomp x

/-- **Closedness of superconnection Chern character powers**: if `(τ, dA, dM)` is
differential-compatible, `D ∈ 𝒜 1`, and `F ∈ 𝒜 0` satisfies the differential Bianchi identity
`covariantSuperderivation 𝒜 dA D F = 0`, then `dM (τ (F ^ k)) = 0` for every `k : ℕ`. -/
theorem dM_supertrace_pow_eq_zero {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {τ : A →ₗ[R] M} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} {D F : A}
    (hcompat : IsDiffCompatibleSupertrace 𝒜 τ dA dM) (hD : D ∈ 𝒜 1) (hF : F ∈ 𝒜 0)
    (hBianchi : covariantSuperderivation 𝒜 dA D F = 0) (k : ℕ) :
    dM (τ (F ^ k)) = 0 := by
  rw [← hcompat.supertrace_covariantSuperderivation hD,
    covariantSuperderivation_pow_eq_zero hcompat.isSuperderivation hD hF hBianchi k, map_zero]

/-- **Quillen's transgression formula**: if `(τ, dA, dM)` is differential-compatible into an
`R`-module `M` (`[AddCommGroup M]`), `D ∈ 𝒜 1`, and `F ∈ 𝒜 0` satisfies
`covariantSuperderivation 𝒜 dA D F = 0`, then for every odd perturbation `α ∈ 𝒜 1` and `k : ℕ`,
`τ (∑ j ∈ Finset.range k, F ^ j * covariantSuperderivation 𝒜 dA D α * F ^ (k - 1 - j)) =
k • dM (τ (α * F ^ (k - 1)))`. -/
theorem supertrace_sum_covariantSuperderivation_eq {R A M : Type*} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {τ : A →ₗ[R] M} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} {D F α : A}
    (hcompat : IsDiffCompatibleSupertrace 𝒜 τ dA dM) (hD : D ∈ 𝒜 1) (hF : F ∈ 𝒜 0)
    (hBianchi : covariantSuperderivation 𝒜 dA D F = 0) (hα : α ∈ 𝒜 1) (k : ℕ) :
    τ (∑ j ∈ Finset.range k,
      F ^ j * covariantSuperderivation 𝒜 dA D α * F ^ (k - 1 - j)) =
      k • dM (τ (α * F ^ (k - 1))) := by
  let nabla := covariantSuperderivation 𝒜 dA D
  have hnabla : IsSuperderivation 𝒜 1 nabla :=
    isSuperderivation_covariantSuperderivation hcompat.isSuperderivation hD
  have hpow_mem : ∀ m : ℕ, F ^ m ∈ 𝒜 0 := fun m ↦ by
    simpa only [smul_zero] using SetLike.pow_mem_graded m hF
  have hpow_ker : ∀ m : ℕ, nabla (F ^ m) = 0 :=
    covariantSuperderivation_pow_eq_zero hcompat.isSuperderivation hD hF hBianchi
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range k,
      τ (F ^ j * nabla α * F ^ (k - 1 - j)) = dM (τ (α * F ^ (k - 1))) := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hexp : (k - 1 - j) + j = k - 1 := by omega
    have hleib : nabla (F ^ j * (α * F ^ (k - 1 - j))) = F ^ j * nabla α * F ^ (k - 1 - j) := by
      rw [hnabla.leibniz (hpow_mem j) (α * F ^ (k - 1 - j)), hpow_ker j, zero_mul, zero_add,
        koszulSign_zero_right, one_smul, hnabla.leibniz hα (F ^ (k - 1 - j)),
        hpow_ker (k - 1 - j), mul_zero, smul_zero, add_zero, mul_assoc]
    have hαF_mem : α * F ^ (k - 1 - j) ∈ 𝒜 1 := by
      simpa only [add_zero] using SetLike.mul_mem_graded hα (hpow_mem (k - 1 - j))
    have hcyc : τ (F ^ j * (α * F ^ (k - 1 - j))) = τ (α * F ^ (k - 1)) := by
      rw [hcompat.isSupertraceMap.map_mul_of_mem_zero_left (hpow_mem j) hαF_mem,
        mul_assoc, ← pow_add, hexp]
    rw [← hleib, hcompat.supertrace_covariantSuperderivation hD, hcyc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]

/-- Subtraction-free successor form of Quillen's transgression formula at degree `k + 1`. -/
theorem supertrace_sum_covariantSuperderivation_succ_eq {R A M : Type*} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {τ : A →ₗ[R] M} {dA : A →ₗ[R] A} {dM : M →ₗ[R] M} {D F α : A}
    (hcompat : IsDiffCompatibleSupertrace 𝒜 τ dA dM) (hD : D ∈ 𝒜 1) (hF : F ∈ 𝒜 0)
    (hBianchi : covariantSuperderivation 𝒜 dA D F = 0) (hα : α ∈ 𝒜 1) (k : ℕ) :
    τ (∑ j ∈ Finset.range (k + 1),
      F ^ j * covariantSuperderivation 𝒜 dA D α * F ^ (k - j)) =
      (k + 1) • dM (τ (α * F ^ k)) := by
  simpa only [Nat.add_sub_cancel] using
    supertrace_sum_covariantSuperderivation_eq hcompat hD hF hBianchi hα (k + 1)

/-- In any differential-graded superalgebra whose odd superderivation `dA` squares to zero, the
full curvature element `dA D + superconnectionCurvature D` of `D ∈ 𝒜 1` is even (`∈ 𝒜 0`) and
satisfies the differential Bianchi identity
`covariantSuperderivation 𝒜 dA D (dA D + superconnectionCurvature D) = 0`. -/
theorem covariantSuperderivation_dA_add_curvature_eq_zero {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
    {dA : A →ₗ[R] A} (hdA : IsSuperderivation 𝒜 1 dA) (hdA_sq : ∀ x : A, dA (dA x) = 0)
    {D : A} (hD : D ∈ 𝒜 1) :
    dA D + superconnectionCurvature D ∈ 𝒜 0 ∧
      covariantSuperderivation 𝒜 dA D (dA D + superconnectionCurvature D) = 0 := by
  have hdAD_mem : dA D ∈ 𝒜 0 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simpa only [h11] using hdA.map_mem hD
  have hcurv_mem : superconnectionCurvature D ∈ 𝒜 0 := superconnectionCurvature_mem_zero hD
  have hmem : dA D + superconnectionCurvature D ∈ 𝒜 0 := add_mem hdAD_mem hcurv_mem
  refine ⟨hmem, ?_⟩
  rw [covariantSuperderivation_apply_of_mem 𝒜 dA D hmem, map_add, hdA_sq D, zero_add,
    superconnectionCurvature_eq_mul_self, hdA.leibniz hD D, koszulSign_one_one, Units.neg_smul,
    one_smul, supercommutator_add_right, ← superconnectionCurvature_eq_mul_self,
    supercommutator_superconnectionCurvature, add_zero, supercommutator_zero_right]
  abel

end DifferentialGradedTransgression

/-! ### Bismut–Quillen spectral slab cocycle and norm-pullback continuous linear equivalences -/

section SpectralSlabCocycle

/-- Positivity of `quillenSpectralSlabFactor lam N₁ N₂` for any strictly positive spectral
sequence `∀ n, 0 < lam n`. -/
theorem quillenSpectralSlabFactor_pos {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (N₁ N₂ : ℕ) :
    0 < quillenSpectralSlabFactor lam N₁ N₂ :=
  Finset.prod_pos fun n _ ↦ Real.sqrt_pos.mpr (hlam n)

/-- Nonvanishing of `quillenSpectralSlabFactor lam N₁ N₂` for a strictly positive spectral
sequence. -/
theorem quillenSpectralSlabFactor_ne_zero {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (N₁ N₂ : ℕ) :
    quillenSpectralSlabFactor lam N₁ N₂ ≠ 0 := (quillenSpectralSlabFactor_pos hlam N₁ N₂).ne'

/-- **Multiplicative slab cocycle law**: for `N₁ ≤ N₂` and `N₂ ≤ N₃`,
`ρ_{N₁, N₂}(lam) * ρ_{N₂, N₃}(lam) = ρ_{N₁, N₃}(lam)`. -/
theorem quillenSpectralSlabFactor_mul (lam : ℕ → ℝ) {N₁ N₂ N₃ : ℕ}
    (h₁₂ : N₁ ≤ N₂) (h₂₃ : N₂ ≤ N₃) :
    quillenSpectralSlabFactor lam N₁ N₂ * quillenSpectralSlabFactor lam N₂ N₃ =
      quillenSpectralSlabFactor lam N₁ N₃ :=
  Finset.prod_Ico_consecutive (fun n ↦ Real.sqrt (lam n)) h₁₂ h₂₃

/-- **Square-determinant identity**: for a strictly positive spectral sequence `lam`, the square of
`quillenSpectralSlabFactor lam N₁ N₂` equals `∏ n ∈ Finset.Ico N₁ N₂, lam n`. -/
theorem quillenSpectralSlabFactor_sq {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (N₁ N₂ : ℕ) :
    quillenSpectralSlabFactor lam N₁ N₂ ^ 2 = ∏ n ∈ Finset.Ico N₁ N₂, lam n := by
  rw [quillenSpectralSlabFactor_def, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun n _ ↦ Real.sq_sqrt (hlam n).le

section ScaleEquiv
variable (𝕜 L : Type*) [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- The Bismut–Quillen spectral slab rescaling continuous `𝕜`-linear equivalence `L ≃L[𝕜] L`
multiplying vectors by `quillenSpectralSlabFactor lam N₁ N₂` on any normed `𝕜`-space `L` over
`[RCLike 𝕜]`. -/
noncomputable def quillenSlabScaleEquiv {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (N₁ N₂ : ℕ) :
    L ≃L[𝕜] L :=
  ContinuousLinearEquiv.smulLeft
    (Units.mk0 (quillenSpectralSlabFactor lam N₁ N₂ : 𝕜)
      (RCLike.ofReal_ne_zero.mpr (quillenSpectralSlabFactor_ne_zero hlam N₁ N₂)))

theorem quillenSlabScaleEquiv_def {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (N₁ N₂ : ℕ) :
    quillenSlabScaleEquiv 𝕜 L hlam N₁ N₂ =
      ContinuousLinearEquiv.smulLeft
        (Units.mk0 (quillenSpectralSlabFactor lam N₁ N₂ : 𝕜)
          (RCLike.ofReal_ne_zero.mpr (quillenSpectralSlabFactor_ne_zero hlam N₁ N₂))) := rfl

@[simp, grind =] theorem quillenSlabScaleEquiv_apply {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (N₁ N₂ : ℕ) (v : L) :
    quillenSlabScaleEquiv 𝕜 L hlam N₁ N₂ v = (quillenSpectralSlabFactor lam N₁ N₂ : 𝕜) • v := rfl

@[simp, grind =] theorem quillenSlabScaleEquiv_symm_apply {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (N₁ N₂ : ℕ) (v : L) :
    (quillenSlabScaleEquiv 𝕜 L hlam N₁ N₂).symm v =
      (quillenSpectralSlabFactor lam N₁ N₂ : 𝕜)⁻¹ • v := by
  change (Units.mk0 (quillenSpectralSlabFactor lam N₁ N₂ : 𝕜) _)⁻¹ • v = _
  rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]

@[simp, grind =] theorem quillenSlabScaleEquiv_self {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (N : ℕ) :
    quillenSlabScaleEquiv 𝕜 L hlam N N = ContinuousLinearEquiv.refl 𝕜 L := by ext v; simp

/-- **Metric compatibility of slab rescaling**: `quillenSlabScaleEquiv` pulls back the
slab-rescaled Quillen norm `(ρ_{N₁, N₂}(lam))⁻¹ * ‖·‖` on `L` to `‖·‖`. -/
theorem inv_mul_norm_quillenSlabScaleEquiv {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (N₁ N₂ : ℕ)
    (v : L) :
    (quillenSpectralSlabFactor lam N₁ N₂)⁻¹ * ‖quillenSlabScaleEquiv 𝕜 L hlam N₁ N₂ v‖ = ‖v‖ := by
  have hpos := quillenSpectralSlabFactor_pos hlam N₁ N₂
  rw [quillenSlabScaleEquiv_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos,
    inv_mul_cancel_left₀ hpos.ne']

/-- Norm-scaling formula `‖quillenSlabScaleEquiv 𝕜 L hlam N₁ N₂ v‖ = ρ_{N₁, N₂}(lam) * ‖v‖`. -/
theorem norm_quillenSlabScaleEquiv {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (N₁ N₂ : ℕ) (v : L) :
    ‖quillenSlabScaleEquiv 𝕜 L hlam N₁ N₂ v‖ =
      quillenSpectralSlabFactor lam N₁ N₂ * ‖v‖ := by
  have hpos := quillenSpectralSlabFactor_pos hlam N₁ N₂
  rw [quillenSlabScaleEquiv_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos]

/-- **Functorial slab cocycle composition**: across ordered mode cutoffs `N₁ ≤ N₂ ≤ N₃`,
`(quillenSlabScaleEquiv 𝕜 L hlam N₁ N₂).trans (quillenSlabScaleEquiv 𝕜 L hlam N₂ N₃)` equals
`quillenSlabScaleEquiv 𝕜 L hlam N₁ N₃`. -/
theorem quillenSlabScaleEquiv_trans {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) {N₁ N₂ N₃ : ℕ}
    (h₁₂ : N₁ ≤ N₂) (h₂₃ : N₂ ≤ N₃) :
    (quillenSlabScaleEquiv 𝕜 L hlam N₁ N₂).trans (quillenSlabScaleEquiv 𝕜 L hlam N₂ N₃) =
      quillenSlabScaleEquiv 𝕜 L hlam N₁ N₃ := by
  ext v
  simp only [ContinuousLinearEquiv.trans_apply, quillenSlabScaleEquiv_apply, ← mul_smul,
    ← RCLike.ofReal_mul, mul_comm (quillenSpectralSlabFactor lam N₂ N₃),
    quillenSpectralSlabFactor_mul lam h₁₂ h₂₃]

end ScaleEquiv

end SpectralSlabCocycle

/-! ### Nontrivial positive and negative witnesses on `Module.End R (R × R)` -/

section Witnesses

/-- The `(0, 0)`-matrix entry functional `f ↦ (f (1, 0)).1` on `Module.End R (R × R)`. -/
def prodTopLeftEntry (R : Type*) [CommSemiring R] : Module.End R (R × R) →ₗ[R] R :=
  (LinearMap.fst R R R).comp (LinearMap.applyₗ ((1 : R), (0 : R)))

theorem prodTopLeftEntry_def (R : Type*) [CommSemiring R] :
    prodTopLeftEntry R = (LinearMap.fst R R R).comp (LinearMap.applyₗ ((1 : R), (0 : R))) := rfl

@[simp, grind =] theorem prodTopLeftEntry_apply {R : Type*} [CommSemiring R]
    (f : Module.End R (R × R)) : prodTopLeftEntry R f = (f (1, 0)).1 := rfl

private lemma supertrace_proj_zero_prodGrading_eq_one (R : Type*) [CommRing R] [Nontrivial R] :
    supertrace (prodGrading R R R) (proj (prodGrading R R R) 0) = 1 := by
  have hproj : proj (prodGrading R R R) 0 =
      LinearMap.prodMap (LinearMap.id : R →ₗ[R] R) (0 : R →ₗ[R] R) := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_; simp
  rw [hproj, supertrace_prodGrading_prodMap, LinearMap.trace_id, Module.finrank_self, Nat.cast_one,
    map_zero, sub_zero]

/-- Over any nontrivial commutative ring `R`, `supertrace (prodGrading R R R)` is a nonzero
supertrace functional on `Module.End R (R × R)`. -/
theorem supertrace_prodGrading_ne_zero_and_isSupertraceMap (R : Type*) [CommRing R]
    [Nontrivial R] :
    supertrace (prodGrading R R R) ≠ 0 ∧
      IsSupertraceMap (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
        (prodGrading R R R) (prodGrading R R R)) (supertrace (prodGrading R R R)) := by
  refine ⟨fun hzero ↦ ?_, isSupertraceMap_supertrace (prodGrading R R R)⟩
  have h0 := LinearMap.congr_fun hzero (proj (prodGrading R R R) 0)
  rw [LinearMap.zero_apply, supertrace_proj_zero_prodGrading_eq_one] at h0
  exact one_ne_zero h0

/-- **Positive witness for `IsSupertraceMap`**: over any nontrivial commutative ring `R`, there
exists a nonzero `R`-linear supertrace functional on `Module.End R (R × R)`. -/
theorem exists_ne_zero_isSupertraceMap_end_prod (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ τ : Module.End R (R × R) →ₗ[R] R, τ ≠ 0 ∧
      IsSupertraceMap (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
        (prodGrading R R R) (prodGrading R R R)) τ :=
  ⟨supertrace (prodGrading R R R), supertrace_prodGrading_ne_zero_and_isSupertraceMap R⟩

/-- **Negative witness for `IsSupertraceMap`**: over any nontrivial commutative ring `R`
(characteristic-free, including characteristic `2`), `prodTopLeftEntry R` is not a supertrace
functional on `Module.End R (R × R)`. -/
theorem not_isSupertraceMap_prodTopLeftEntry (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsSupertraceMap (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
        (prodGrading R R R) (prodGrading R R R)) (prodTopLeftEntry R) := fun h ↦ by
  have hzero := h 1 1
    (TauCeti.LinearMap.mem_homogeneousSubmodule.mpr (isHomogeneous_one_oddNilpotentProdMap R))
    (TauCeti.LinearMap.mem_homogeneousSubmodule.mpr (isHomogeneous_one_prodComm R))
  rw [supercommutator_oddNilpotentProdMap_prodComm, prodTopLeftEntry_apply,
    LinearMap.id_apply] at hzero
  exact one_ne_zero hzero

/-- Existential negative witness for `IsSupertraceMap` on `Module.End R (R × R)` over any
nontrivial commutative ring `R`. -/
theorem exists_not_isSupertraceMap_end_prod (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ τ : Module.End R (R × R) →ₗ[R] R,
      ¬ IsSupertraceMap (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
          (prodGrading R R R) (prodGrading R R R)) τ :=
  ⟨prodTopLeftEntry R, not_isSupertraceMap_prodTopLeftEntry R⟩

/-- **Positive nontrivial witness for `IsDiffCompatibleSupertrace`**: over any nontrivial
commutative ring `R`, `supertrace (prodGrading R R R)` and the nonzero inner odd superderivation
generated by `oddNilpotentProdMap R` form a differential-compatible supertrace triple on
`Module.End R (R × R)` with `dM = 0`. -/
theorem exists_nontrivial_isDiffCompatibleSupertrace_end_prod (R : Type*) [CommRing R]
    [Nontrivial R] :
    let ℰ := TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
      (prodGrading R R R) (prodGrading R R R)
    ∃ (τ : Module.End R (R × R) →ₗ[R] R) (dA : Module.End R (R × R) →ₗ[R] Module.End R (R × R)),
      τ ≠ 0 ∧ dA ≠ 0 ∧ IsDiffCompatibleSupertrace ℰ τ dA 0 := by
  let ℰ := TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
    (prodGrading R R R) (prodGrading R R R)
  let Q : Module.End R (R × R) := oddNilpotentProdMap R
  have hQ : Q ∈ ℰ 1 :=
    TauCeti.LinearMap.mem_homogeneousSubmodule.mpr (isHomogeneous_one_oddNilpotentProdMap R)
  let dA : Module.End R (R × R) →ₗ[R] Module.End R (R × R) := innerSuperderivation ℰ 1 Q
  obtain ⟨hτ_ne, hτ⟩ := supertrace_prodGrading_ne_zero_and_isSupertraceMap R
  have hdA_ne : dA ≠ 0 := by
    intro h0
    have hswap : (LinearEquiv.prodComm R R R).toLinearMap ∈ ℰ 1 :=
      TauCeti.LinearMap.mem_homogeneousSubmodule.mpr (isHomogeneous_one_prodComm R)
    have happ := LinearMap.congr_fun h0 (LinearEquiv.prodComm R R R).toLinearMap
    dsimp only [dA] at happ
    rw [LinearMap.zero_apply, innerSuperderivation_apply_of_mem ℰ 1 Q hswap,
      supercommutator_oddNilpotentProdMap_prodComm] at happ
    exact one_ne_zero (congrArg Prod.fst (LinearMap.congr_fun happ (1, 0)))
  have hcomp : (0 : R →ₗ[R] R).comp (supertrace (prodGrading R R R)) =
      (supertrace (prodGrading R R R)).comp dA :=
    (linearMap_ext_of_mem ℰ fun j f hf ↦ by
      dsimp only [dA]
      rw [LinearMap.comp_apply, innerSuperderivation_apply_of_mem ℰ 1 Q hf, hτ 1 j hQ hf,
        LinearMap.zero_comp, LinearMap.zero_apply]).symm
  exact ⟨supertrace (prodGrading R R R), dA, hτ_ne, hdA_ne,
    hτ, isSuperderivation_innerSuperderivation hQ, hcomp⟩

/-- **Negative witness for `IsDiffCompatibleSupertrace`**: over any nontrivial commutative ring
`R`, replacing `dM = 0` by `LinearMap.id : R →ₗ[R] R` breaks differential compatibility even when
`τ` is a supertrace map and `dA` is an odd superderivation. -/
theorem exists_not_isDiffCompatibleSupertrace_end_prod (R : Type*) [CommRing R] [Nontrivial R] :
    let ℰ := TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
      (prodGrading R R R) (prodGrading R R R)
    ∃ (τ : Module.End R (R × R) →ₗ[R] R) (dA : Module.End R (R × R) →ₗ[R] Module.End R (R × R))
      (dM : R →ₗ[R] R),
      IsSupertraceMap ℰ τ ∧ IsSuperderivation ℰ 1 dA ∧
        ¬ IsDiffCompatibleSupertrace ℰ τ dA dM := by
  let ℰ := TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
    (prodGrading R R R) (prodGrading R R R)
  refine ⟨supertrace (prodGrading R R R), 0, LinearMap.id,
    isSupertraceMap_supertrace (prodGrading R R R), isSuperderivation_zero ℰ 1, ?_⟩
  intro hcompat
  have heq := hcompat.map_apply (proj (prodGrading R R R) 0)
  rw [LinearMap.id_apply, LinearMap.zero_apply, map_zero,
    supertrace_proj_zero_prodGrading_eq_one] at heq
  exact one_ne_zero heq

end Witnesses

end Superalgebra
