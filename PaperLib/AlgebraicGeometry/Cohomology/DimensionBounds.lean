/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

import TauCeti.AlgebraicGeometry.Cohomology.Biproduct

/-!
# Cohomology Dimension Bounds for Sheaves of Modules on Schemes

Dimension bounds and invariance criteria for sheaf cohomology of `𝒪_X`-modules on a scheme `X`
over a field `k`, proved under standard Lean axioms from the cohomology biproduct isomorphism
and the long exact cohomology sequence:

1. **Finite direct sums**: additivity of `dim_k Hⁱ(X, ⨁ F)` over finite families
   `F : J → X.Modules`.
2. **Degree-`0` (`h⁰`) short-exact-sequence bounds**: subadditivity
   `dim_k H⁰(X, M₂) ≤ dim_k H⁰(X, M₁) + dim_k H⁰(X, M₃)`, characterization of equality via
   surjectivity of `H⁰(g)`, and surjectivity plus additivity when `H¹(X, M₁) = 0`.
3. **Degree-`i + 1` short-exact-sequence monotonicity and invariance**: monotonicity
   `dim_k H^{i+1}(X, M₂) ≤ dim_k H^{i+1}(X, M₁)` when `H^{i+1}(X, M₃) = 0`, characterization of
   equality via surjectivity of `Hⁱ(g)`, bijectivity of `H^{i+1}(f)` and invariance
   `dim_k H^{i+1}(X, M₂) = dim_k H^{i+1}(X, M₁)` when `Hⁱ(X, M₃) = H^{i+1}(X, M₃) = 0`, and
   specializations to `h¹` and `h²`.

## Main results

* `PaperLib.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_biproduct`
* `PaperLib.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_le_add`
* `PaperLib.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_eq_add_iff_surjective`
* `PaperLib.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_eq_add_of_h1_eq_zero`
* `PaperLib.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_succ_le_of_X3_eq_zero`
* `PaperLib.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_succ_eq_iff_surjective`
* `PaperLib.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_one_le_of_h1_X3_eq_zero`
* `PaperLib.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_one_eq_iff_surjective_zero`
* `PaperLib.AlgebraicGeometry.Scheme.Modules.bijective_cohomology_succ_of_X3_eq_zero`
* `PaperLib.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_succ_eq_of_X3_eq_zero`
* `PaperLib.AlgebraicGeometry.Scheme.Modules.bijective_cohomology_two_of_h1_h2_X3_eq_zero`
* `PaperLib.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_two_eq_of_h1_h2_X3_eq_zero`

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics, vol. 52,
  Springer-Verlag, New York, 1977, Chapter III, Section 2 (DOI: `10.1007/978-1-4757-3849-0`).
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*,
  John Wiley & Sons, New York, 1994 (DOI: `10.1002/9781118032527`).
-/

namespace PaperLib.AlgebraicGeometry.Scheme.Modules

open CategoryTheory Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

section CohomologyDimensionBounds

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- **Dimension of the cohomology of a finite direct sum of sheaves**: for a finite family
`F : J → X.Modules` with finite-dimensional `i`-th cohomology, the dimension of `Hⁱ(X, ⨁ F)`
equals the sum `∑ j, dim_k Hⁱ(X, F j)`. -/
public theorem finrank_cohomology_biproduct {J : Type*} [Fintype J] (F : J → X.Modules)
    [HasBiproduct F] (i : ℕ) [∀ j, FiniteDimensional k (Cohomology (F j) i)] :
    Module.finrank k (Cohomology (⨁ F) i) = ∑ j, Module.finrank k (Cohomology (F j) i) := by
  rw [(cohomologyBiproductLinearEquiv k F i).finrank_eq, Module.finrank_pi_fintype]

variable {S : ShortComplex X.Modules}

private lemma exact_cohomologyMapBaseLinear (hS : S.ShortExact) (i : ℕ) :
    Function.Exact (cohomologyMapBaseLinear k X S.f i) (cohomologyMapBaseLinear k X S.g i) := by
  rw [coe_cohomologyMapBaseLinear, coe_cohomologyMapBaseLinear]
  exact exact_cohomologyMap_cohomologyMap hS i

private lemma exact_cohomologyδBaseLinear_cohomologyMapBaseLinear (hS : S.ShortExact) (i : ℕ) :
    Function.Exact (cohomologyδBaseLinear k X hS i (i + 1) rfl)
      (cohomologyMapBaseLinear k X S.f (i + 1)) := by
  rw [coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear]
  exact exact_cohomologyδ_cohomologyMap hS i (i + 1) rfl

private lemma finrank_cohomology_zero_eq_add_finrank_range (hS : S.ShortExact)
    [FiniteDimensional k (Cohomology S.X₁ 0)] [FiniteDimensional k (Cohomology S.X₃ 0)] :
    Module.finrank k (Cohomology S.X₂ 0) =
      Module.finrank k (Cohomology S.X₁ 0) +
        Module.finrank k (LinearMap.range (cohomologyMapBaseLinear k X S.g 0)) := by
  have : Mono S.f := hS.mono_f
  have : FiniteDimensional k (Cohomology S.X₂ 0) := finiteDimensional_cohomology_X₂ k X hS 0
  have hinj : Function.Injective (cohomologyMapBaseLinear k X S.f 0) := by
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_injective S.f
  have hmid := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact
    (cohomologyMapBaseLinear k X S.f 0) (cohomologyMapBaseLinear k X S.g 0)
    (exact_cohomologyMapBaseLinear k X hS 0)
  rwa [LinearMap.finrank_range_of_inj hinj] at hmid

/-- **Subadditivity of `h⁰` along a short exact sequence**: for a short exact sequence
`0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of `𝒪_X`-modules with finite-dimensional `H⁰(X, M₁)` and `H⁰(X, M₃)`,
`dim_k H⁰(X, M₂) ≤ dim_k H⁰(X, M₁) + dim_k H⁰(X, M₃)`. -/
public theorem finrank_cohomology_zero_le_add (hS : S.ShortExact)
    [FiniteDimensional k (Cohomology S.X₁ 0)] [FiniteDimensional k (Cohomology S.X₃ 0)] :
    Module.finrank k (Cohomology S.X₂ 0) ≤
      Module.finrank k (Cohomology S.X₁ 0) + Module.finrank k (Cohomology S.X₃ 0) := by
  rw [finrank_cohomology_zero_eq_add_finrank_range k X hS]
  exact Nat.add_le_add_left (Submodule.finrank_le _) _

/-- **Additivity of `h⁰` characterizes surjectivity on global sections**: equality
`dim_k H⁰(X, M₂) = dim_k H⁰(X, M₁) + dim_k H⁰(X, M₃)` holds if and only if the induced map
`H⁰(X, M₂) → H⁰(X, M₃)` is surjective. -/
public theorem finrank_cohomology_zero_eq_add_iff_surjective (hS : S.ShortExact)
    [FiniteDimensional k (Cohomology S.X₁ 0)] [FiniteDimensional k (Cohomology S.X₃ 0)] :
    Module.finrank k (Cohomology S.X₂ 0) =
        Module.finrank k (Cohomology S.X₁ 0) + Module.finrank k (Cohomology S.X₃ 0) ↔
      Function.Surjective (cohomologyMapBaseLinear k X S.g 0) := by
  rw [finrank_cohomology_zero_eq_add_finrank_range k X hS, add_right_inj, ← LinearMap.range_eq_top]
  exact ⟨Submodule.eq_top_of_finrank_eq, fun h ↦ by rw [h, finrank_top]⟩

/-- **Surjectivity and additivity of `h⁰` when `H¹(X, M₁) = 0`**: if `dim_k H¹(X, M₁) = 0` with
finite-dimensional `H⁰(X, M₁)`, `H⁰(X, M₃)`, and `H¹(X, M₁)`, then `H⁰(X, M₂) → H⁰(X, M₃)` is
surjective and `dim_k H⁰(X, M₂) = dim_k H⁰(X, M₁) + dim_k H⁰(X, M₃)`. -/
public theorem finrank_cohomology_zero_eq_add_of_h1_eq_zero (hS : S.ShortExact)
    [FiniteDimensional k (Cohomology S.X₁ 0)] [FiniteDimensional k (Cohomology S.X₃ 0)]
    [FiniteDimensional k (Cohomology S.X₁ 1)]
    (h1 : Module.finrank k (Cohomology S.X₁ 1) = 0) :
    Function.Surjective (cohomologyMapBaseLinear k X S.g 0) ∧
      Module.finrank k (Cohomology S.X₂ 0) =
        Module.finrank k (Cohomology S.X₁ 0) + Module.finrank k (Cohomology S.X₃ 0) := by
  have hsub : Subsingleton (Cohomology S.X₁ 1) := Module.finrank_zero_iff.mp h1
  have hsurj : Function.Surjective (cohomologyMapBaseLinear k X S.g 0) := by
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_surjective hS 0 1 rfl hsub
  exact ⟨hsurj, (finrank_cohomology_zero_eq_add_iff_surjective k X hS).mpr hsurj⟩

private lemma finrank_cohomology_succ_add_ker_eq (hS : S.ShortExact) (i : ℕ)
    [FiniteDimensional k (Cohomology S.X₁ (i + 1))]
    [FiniteDimensional k (Cohomology S.X₃ (i + 1))]
    (h3 : Module.finrank k (Cohomology S.X₃ (i + 1)) = 0) :
    Module.finrank k (Cohomology S.X₂ (i + 1)) +
        Module.finrank k (LinearMap.ker (cohomologyMapBaseLinear k X S.f (i + 1))) =
      Module.finrank k (Cohomology S.X₁ (i + 1)) := by
  have hsub : Subsingleton (Cohomology S.X₃ (i + 1)) := Module.finrank_zero_iff.mp h3
  have hsurj : Function.Surjective (cohomologyMapBaseLinear k X S.f (i + 1)) := fun y ↦
    (exact_cohomologyMapBaseLinear k X hS (i + 1) y).mp (Subsingleton.elim _ _)
  have hr := (cohomologyMapBaseLinear k X S.f (i + 1)).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr

/-- **Monotonicity of `h^{i+1}` when `H^{i+1}(X, M₃) = 0`**: if `dim_k H^{i+1}(X, M₃) = 0` with
finite-dimensional `H^{i+1}(X, M₁)` and `H^{i+1}(X, M₃)`, then
`dim_k H^{i+1}(X, M₂) ≤ dim_k H^{i+1}(X, M₁)`. -/
public theorem finrank_cohomology_succ_le_of_X3_eq_zero (hS : S.ShortExact) (i : ℕ)
    [FiniteDimensional k (Cohomology S.X₁ (i + 1))]
    [FiniteDimensional k (Cohomology S.X₃ (i + 1))]
    (h3 : Module.finrank k (Cohomology S.X₃ (i + 1)) = 0) :
    Module.finrank k (Cohomology S.X₂ (i + 1)) ≤
      Module.finrank k (Cohomology S.X₁ (i + 1)) := by
  have := finrank_cohomology_succ_add_ker_eq k X hS i h3
  omega

/-- **Equality in the `h^{i+1}` bound characterizes surjectivity on `Hⁱ`**: when
`dim_k H^{i+1}(X, M₃) = 0` with finite-dimensional `H^{i+1}(X, M₁)` and `H^{i+1}(X, M₃)`,
equality `dim_k H^{i+1}(X, M₂) = dim_k H^{i+1}(X, M₁)` holds if and only if
`Hⁱ(X, M₂) → Hⁱ(X, M₃)` is surjective. -/
public theorem finrank_cohomology_succ_eq_iff_surjective (hS : S.ShortExact) (i : ℕ)
    [FiniteDimensional k (Cohomology S.X₁ (i + 1))]
    [FiniteDimensional k (Cohomology S.X₃ (i + 1))]
    (h3 : Module.finrank k (Cohomology S.X₃ (i + 1)) = 0) :
    Module.finrank k (Cohomology S.X₂ (i + 1)) = Module.finrank k (Cohomology S.X₁ (i + 1)) ↔
      Function.Surjective (cohomologyMapBaseLinear k X S.g i) := by
  have hsum := finrank_cohomology_succ_add_ker_eq k X hS i h3
  have hker_eq : LinearMap.ker (cohomologyMapBaseLinear k X S.f (i + 1)) =
      LinearMap.range (cohomologyδBaseLinear k X hS i (i + 1) rfl) :=
    (exact_cohomologyδBaseLinear_cohomologyMapBaseLinear k X hS i).linearMap_ker_eq
  have hkerδ : LinearMap.ker (cohomologyδBaseLinear k X hS i (i + 1) rfl) =
      LinearMap.range (cohomologyMapBaseLinear k X S.g i) :=
    (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X hS i).linearMap_ker_eq
  constructor
  · intro heq
    have hbot : LinearMap.ker (cohomologyMapBaseLinear k X S.f (i + 1)) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    rw [hker_eq, LinearMap.range_eq_bot] at hbot
    rw [← LinearMap.range_eq_top, ← hkerδ, hbot, LinearMap.ker_zero]
  · intro hsurj
    have hδ0 : cohomologyδBaseLinear k X hS i (i + 1) rfl = 0 :=
      LinearMap.ker_eq_top.mp (by rw [hkerδ, LinearMap.range_eq_top.mpr hsurj])
    have hbot : LinearMap.ker (cohomologyMapBaseLinear k X S.f (i + 1)) = ⊥ := by
      rw [hker_eq, hδ0, LinearMap.range_zero]
    rwa [hbot, finrank_bot, add_zero] at hsum

/-- **Monotonicity of `h¹` when `H¹(X, M₃) = 0`**: if `dim_k H¹(X, M₃) = 0` with
finite-dimensional `H¹(X, M₁)` and `H¹(X, M₃)`, then `dim_k H¹(X, M₂) ≤ dim_k H¹(X, M₁)`. -/
public theorem finrank_cohomology_one_le_of_h1_X3_eq_zero (hS : S.ShortExact)
    [FiniteDimensional k (Cohomology S.X₁ 1)] [FiniteDimensional k (Cohomology S.X₃ 1)]
    (h3 : Module.finrank k (Cohomology S.X₃ 1) = 0) :
    Module.finrank k (Cohomology S.X₂ 1) ≤ Module.finrank k (Cohomology S.X₁ 1) :=
  finrank_cohomology_succ_le_of_X3_eq_zero k X hS 0 h3

/-- **Equality in the `h¹` bound characterizes surjectivity on `H⁰`**: when `dim_k H¹(X, M₃) = 0`
with finite-dimensional `H¹(X, M₁)` and `H¹(X, M₃)`, equality
`dim_k H¹(X, M₂) = dim_k H¹(X, M₁)` holds if and only if `H⁰(X, M₂) → H⁰(X, M₃)` is
surjective. -/
public theorem finrank_cohomology_one_eq_iff_surjective_zero (hS : S.ShortExact)
    [FiniteDimensional k (Cohomology S.X₁ 1)] [FiniteDimensional k (Cohomology S.X₃ 1)]
    (h3 : Module.finrank k (Cohomology S.X₃ 1) = 0) :
    Module.finrank k (Cohomology S.X₂ 1) = Module.finrank k (Cohomology S.X₁ 1) ↔
      Function.Surjective (cohomologyMapBaseLinear k X S.g 0) :=
  finrank_cohomology_succ_eq_iff_surjective k X hS 0 h3

/-- **Bijectivity of `H^{i+1}(f)` when `Hⁱ(X, M₃) = H^{i+1}(X, M₃) = 0`**: if
`dim_k Hⁱ(X, M₃) = 0` and `dim_k H^{i+1}(X, M₃) = 0` with both finite-dimensional, then the
induced `k`-linear map `H^{i+1}(X, M₁) → H^{i+1}(X, M₂)` is bijective (a `k`-linear
isomorphism). -/
public theorem bijective_cohomology_succ_of_X3_eq_zero (hS : S.ShortExact) (i : ℕ)
    [FiniteDimensional k (Cohomology S.X₃ i)]
    [FiniteDimensional k (Cohomology S.X₃ (i + 1))]
    (hi : Module.finrank k (Cohomology S.X₃ i) = 0)
    (hi1 : Module.finrank k (Cohomology S.X₃ (i + 1)) = 0) :
    Function.Bijective (cohomologyMapBaseLinear k X S.f (i + 1)) := by
  have hsub1 : Subsingleton (Cohomology S.X₃ i) := Module.finrank_zero_iff.mp hi
  have hsub2 : Subsingleton (Cohomology S.X₃ (i + 1)) := Module.finrank_zero_iff.mp hi1
  have hinj : Function.Injective (cohomologyMapBaseLinear k X S.f (i + 1)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨z, rfl⟩ := (exact_cohomologyδBaseLinear_cohomologyMapBaseLinear k X hS i x).mp hx
    rw [Subsingleton.elim z 0, map_zero]
  have hsurj : Function.Surjective (cohomologyMapBaseLinear k X S.f (i + 1)) := fun y ↦
    (exact_cohomologyMapBaseLinear k X hS (i + 1) y).mp (Subsingleton.elim _ _)
  exact ⟨hinj, hsurj⟩

/-- **Invariance of `h^{i+1}` when `Hⁱ(X, M₃) = H^{i+1}(X, M₃) = 0`**: if
`dim_k Hⁱ(X, M₃) = 0` and `dim_k H^{i+1}(X, M₃) = 0` with both finite-dimensional, then
`dim_k H^{i+1}(X, M₂) = dim_k H^{i+1}(X, M₁)`. -/
public theorem finrank_cohomology_succ_eq_of_X3_eq_zero (hS : S.ShortExact) (i : ℕ)
    [FiniteDimensional k (Cohomology S.X₃ i)]
    [FiniteDimensional k (Cohomology S.X₃ (i + 1))]
    (hi : Module.finrank k (Cohomology S.X₃ i) = 0)
    (hi1 : Module.finrank k (Cohomology S.X₃ (i + 1)) = 0) :
    Module.finrank k (Cohomology S.X₂ (i + 1)) =
      Module.finrank k (Cohomology S.X₁ (i + 1)) :=
  (LinearEquiv.ofBijective (cohomologyMapBaseLinear k X S.f (i + 1))
    (bijective_cohomology_succ_of_X3_eq_zero k X hS i hi hi1)).finrank_eq.symm

/-- **Bijectivity of `H²(f)` when `H¹(X, M₃) = H²(X, M₃) = 0`**: if `dim_k H¹(X, M₃) = 0` and
`dim_k H²(X, M₃) = 0` with both finite-dimensional, then the induced `k`-linear map
`H²(X, M₁) → H²(X, M₂)` is bijective (a `k`-linear isomorphism). -/
public theorem bijective_cohomology_two_of_h1_h2_X3_eq_zero (hS : S.ShortExact)
    [FiniteDimensional k (Cohomology S.X₃ 1)] [FiniteDimensional k (Cohomology S.X₃ 2)]
    (h31 : Module.finrank k (Cohomology S.X₃ 1) = 0)
    (h32 : Module.finrank k (Cohomology S.X₃ 2) = 0) :
    Function.Bijective (cohomologyMapBaseLinear k X S.f 2) :=
  bijective_cohomology_succ_of_X3_eq_zero k X hS 1 h31 h32

/-- **Invariance of `h²` when `H¹(X, M₃) = H²(X, M₃) = 0`**: if `dim_k H¹(X, M₃) = 0` and
`dim_k H²(X, M₃) = 0` with both finite-dimensional, then
`dim_k H²(X, M₂) = dim_k H²(X, M₁)`. -/
public theorem finrank_cohomology_two_eq_of_h1_h2_X3_eq_zero (hS : S.ShortExact)
    [FiniteDimensional k (Cohomology S.X₃ 1)] [FiniteDimensional k (Cohomology S.X₃ 2)]
    (h31 : Module.finrank k (Cohomology S.X₃ 1) = 0)
    (h32 : Module.finrank k (Cohomology S.X₃ 2) = 0) :
    Module.finrank k (Cohomology S.X₂ 2) = Module.finrank k (Cohomology S.X₁ 2) :=
  finrank_cohomology_succ_eq_of_X3_eq_zero k X hS 1 h31 h32

end CohomologyDimensionBounds

end PaperLib.AlgebraicGeometry.Scheme.Modules
