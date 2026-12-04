/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Slant

/-!
# Degree-Zero Singular Slant Products and Slice Pullbacks

This module identifies the degree-`0` singular slant product at a basepoint `x₀ : X` on a product
`X ⊗ Y` of topological spaces with cohomology pullback along the slice section `y ↦ (x₀, y)`,
together with its `k`-linear scalar multiple version. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.AlgebraicTopology.Cohomology.singularSlant_singularHomology₀Section_eq_pullback`:
  slanting a singular cohomology class `φ ∈ Hⁿ(X × Y; M)` against the degree-`0` point homology
  class `[x₀] ∈ H₀(X; k)` with respect to the left unitor `λ_ (𝟙_ (ModuleCat k))` equals the
  pullback of `φ` along the slice section `y ↦ (x₀, y)`.
* `PaperLib.AlgebraicTopology.Cohomology.singularSlant_singularHomology₀Section_smul_eq_pullback`:
  slanting `φ` against `r • [x₀]` equals `r` times the slice pullback of `φ`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, Cambridge, 2002, Section 3.B.
* E. H. Spanier, *Algebraic Topology*, McGraw-Hill, New York, 1966 (reprinted Springer, 1981),
  Chapter 6, Section 1.
-/

open CategoryTheory MonoidalCategory

universe w

namespace PaperLib.AlgebraicTopology.Cohomology

/-- Slanting a singular cohomology class `φ` on `X ⊗ Y` against the canonical degree-`0` homology
class at `x₀ : X` (with coefficient `1 : k` and left-unitor pairing `λ_ (𝟙_ (ModuleCat k))`)
equals the pullback of `φ` along the slice section `y ↦ (x₀, y)`. -/
public theorem singularSlant_singularHomology₀Section_eq_pullback
    {k : Type w} [CommRing k] (M : ModuleCat.{w} k) (X Y : TopCat.{w}) (x₀ : X) (n : ℕ)
    (φ : (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    TopCat.singularSlant k M X Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom 0 n n (zero_add n)
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x₀ (1 : k)) φ =
      TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.lift (TopCat.ofHom (ContinuousMap.const Y x₀)) (𝟙 Y)) n φ :=
  TopCat.singularSlant_singularHomology₀Section M X Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom n x₀ (1 : k)
    (fun s => by simp) φ

/-- Slanting a singular cohomology class `φ` on `X ⊗ Y` against the degree-`0` homology class at
`x₀ : X` with scalar coefficient `r : k` equals `r` times the pullback of `φ` along the slice
section `y ↦ (x₀, y)`. -/
public theorem singularSlant_singularHomology₀Section_smul_eq_pullback
    {k : Type w} [CommRing k] (M : ModuleCat.{w} k) (X Y : TopCat.{w}) (x₀ : X) (r : k) (n : ℕ)
    (φ : (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    TopCat.singularSlant k M X Y (λ_ (𝟙_ (ModuleCat.{w} k))).hom 0 n n (zero_add n)
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x₀ r) φ =
      r • TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.lift (TopCat.ofHom (ContinuousMap.const Y x₀)) (𝟙 Y)) n φ := by
  rw [show TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x₀ r =
      r • TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x₀ (1 : k) from by
        rw [← map_smul, smul_eq_mul, mul_one],
    map_smul, LinearMap.smul_apply, singularSlant_singularHomology₀Section_eq_pullback]

end PaperLib.AlgebraicTopology.Cohomology
