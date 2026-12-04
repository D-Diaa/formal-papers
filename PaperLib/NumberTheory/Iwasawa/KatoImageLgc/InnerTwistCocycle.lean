/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Quaternion.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Defs.Basic

import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions

/-!
# Inner-Twist Crossed Homomorphisms, Momose–Ribet `2`-Cocycles, and Quaternionic Descent

For a non-CM modular newform with Hecke field `E`, inner-twist automorphism group `Γ`, and fixed
subfield `F = E^Γ`, Ribet (1980, 1985), Momose (1981), and Loeffler (2017) establish that the
inner-twist characters form a `1`-cocycle on `Γ`, the normalized square traces lie in `F`, the
rank-`2` Galois intertwiners determine a canonical Schur `2`-cocycle `c ∈ Z²(Γ, Eˣ)` whose square
is the `1`-coboundary of intertwiner determinants (hence `[c] ∈ Br(F)[2]`), and the invariant
endomorphism algebra on the finite-index cutout subgroup `⋂_γ ker χ_γ` is a quaternion algebra
over `F`.

All constructions and theorems in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.KatoImageLgc.IsSelfTwistFree`: non-CM rigidity condition requiring that
  no nontrivial multiplicative character `χ : G →* Eˣ` fixes a trace function `a : G → E`
  pointwise under multiplication.
* `PaperLib.NumberTheory.KatoImageLgc.IsInnerTwistChar`: inner-twist character relation
  `α γ (a g) = (χ g : E) * a g` for an `F`-algebra automorphism action `α : Γ →* (E ≃ₐ[F] E)`.
* `PaperLib.NumberTheory.KatoImageLgc.ribetNormalizedSq` and
  `PaperLib.NumberTheory.KatoImageLgc.innerTwistKernel`: Ribet's normalized square `a(g)² ε(g)⁻¹`
  and the normal cutout subgroup `⋂_γ ker χ_γ ≤ G`.
* `PaperLib.NumberTheory.KatoImageLgc.scalarGL2`,
  `PaperLib.NumberTheory.KatoImageLgc.IsInnerTwistIntertwiner`,
  `PaperLib.NumberTheory.KatoImageLgc.intertwinerDefect`, and
  `PaperLib.NumberTheory.KatoImageLgc.HasScalarCentralizer`: rank-`2` intertwining systems,
  defect matrices, and Schur scalar-centralizer rigidity over commutative rings.
* `PaperLib.NumberTheory.KatoImageLgc.momoseCocycle`: Momose–Ribet `2`-cocycle `Γ → Γ → Eˣ`
  extracted from `IsInnerTwistIntertwiner` and `HasScalarCentralizer` on `innerTwistKernel`.
* `PaperLib.NumberTheory.KatoImageLgc.quatToMatrixAlgHom` and
  `PaperLib.NumberTheory.KatoImageLgc.quatIntertwinerMat`: explicit quadratic `F`-algebra
  embedding `ℍ[F, a, b] →ₐ[F] Matrix (Fin 2) (Fin 2) E` and its canonical involution intertwiner.

## Main results

* `PaperLib.NumberTheory.KatoImageLgc.innerTwistChar_eq_of_isSelfTwistFree` and
  `PaperLib.NumberTheory.KatoImageLgc.innerTwistChar_mul_eq_twistedCharMul`: uniqueness of
  inner-twist characters and deduction of Ribet's crossed-homomorphism (`1`-cocycle) law.
* `PaperLib.NumberTheory.KatoImageLgc.ribetNormalizedSq_fixed`,
  `PaperLib.NumberTheory.KatoImageLgc.finiteIndex_innerTwistKernel`, and
  `PaperLib.NumberTheory.KatoImageLgc.isOpen_innerTwistKernel`: `Γ`-invariance of normalized
  squares and finite-index / openness properties of `innerTwistKernel`.
* `PaperLib.NumberTheory.KatoImageLgc.intertwinerDefect_commutes_on_kernel` and
  `PaperLib.NumberTheory.KatoImageLgc.hasScalarCentralizer_of_unipotent_shears`: commutation of
  `intertwinerDefect` with `ρ` on `innerTwistKernel` and characteristic-free unipotent-shear
  scalar-centralizer rigidity.
* `PaperLib.NumberTheory.KatoImageLgc.momoseCocycle_two_cocycle`,
  `PaperLib.NumberTheory.KatoImageLgc.momoseCocycle_rescale_eq_mul_coboundary`, and
  `PaperLib.NumberTheory.KatoImageLgc.momoseCocycle_sq_eq_det_coboundary`: full `2`-cocycle
  associativity, gauge `1`-coboundary transformation, and the Brauer `2`-torsion identity
  `c(γ, δ)² = α_γ(det A_δ) · det A_γ · (det A_{γδ})⁻¹`.
* `PaperLib.NumberTheory.KatoImageLgc.map_sigma_quatToMatrixAlgHom` and
  `PaperLib.NumberTheory.KatoImageLgc.mem_range_quatToMatrixAlgHom_iff`: exact Galois descent
  characterization identifying `ℍ[F, a, b]` inside `M₂(E)` as the `quatIntertwinerMat b`-twisted
  `σ`-invariants, together with rational split (`ℍ[ℚ, -1, 2]`) and nonsplit Hamilton
  (`ℍ[ℚ, -1, -1]`) separation theorems.

## References

* K. A. Ribet, *Twists of modular forms and endomorphisms of abelian varieties*, Mathematische
  Annalen **253** (1980), no. 1, 43–62, doi:10.1007/BF01457819, MR0594532, Zbl 0424.10019.
* F. Momose, *On the `ℓ`-adic representations attached to modular forms*, Journal of the Faculty
  of Science, the University of Tokyo, Section IA, Mathematics **28** (1981), no. 1, 89–109,
  MR0617867, Zbl 0483.10025.
* K. A. Ribet, *On `l`-adic representations attached to modular forms. II*, Glasgow Mathematical
  Journal **27** (1985), 185–194, doi:10.1017/S0017089500006170, MR0819838, Zbl 0593.10022.
* D. Loeffler, *Images of adelic Galois representations for modular forms*, Glasgow Mathematical
  Journal **59** (2017), no. 1, 11–25, doi:10.1017/S0017089516000021, MR3576322, Zbl 1409.11038.

## Tags

Galois representations, modular forms, inner twists, quaternion algebras, Brauer group, Momose,
Ribet, Loeffler
-/

public section

open scoped Quaternion

namespace PaperLib.NumberTheory.KatoImageLgc

/-! ### 1. Self-Twist-Free Trace Systems, Ribet's `1`-Cocycle, and Cutout Kernels -/

section InnerTwistTraces

variable {G Γ F E : Type*} [Group G] [Group Γ] [CommRing F] [CommRing E] [Algebra F E]

/-- Multiplicative unit automorphism `Eˣ →* Eˣ` induced by an `F`-algebra equivalence
`E ≃ₐ[F] E`. -/
def mapUnitsAlgEquiv (e : E ≃ₐ[F] E) : Eˣ →* Eˣ :=
  Units.map e.toRingEquiv.toRingHom.toMonoidHom

/-- Coercion rule for `mapUnitsAlgEquiv`. -/
@[simp]
theorem val_mapUnitsAlgEquiv (e : E ≃ₐ[F] E) (u : Eˣ) :
    (mapUnitsAlgEquiv e u : E) = e (u : E) := by
  rfl

/-- Functoriality of `mapUnitsAlgEquiv` under `1` in `E ≃ₐ[F] E`. -/
@[simp]
theorem mapUnitsAlgEquiv_one (u : Eˣ) :
    mapUnitsAlgEquiv (1 : E ≃ₐ[F] E) u = u := by
  ext
  rfl

/-- Functoriality of `mapUnitsAlgEquiv` under multiplication in `E ≃ₐ[F] E`. -/
theorem mapUnitsAlgEquiv_mul (e₁ e₂ : E ≃ₐ[F] E) (u : Eˣ) :
    mapUnitsAlgEquiv (e₁ * e₂) u = mapUnitsAlgEquiv e₁ (mapUnitsAlgEquiv e₂ u) := by
  ext
  rfl

/-- Non-CM self-twist rigidity: no nontrivial character `χ : G →* Eˣ` satisfies
`(χ g : E) * a g = a g` for every `g : G`. -/
def IsSelfTwistFree (a : G → E) : Prop :=
  ∀ χ : G →* Eˣ, (∀ g : G, (χ g : E) * a g = a g) → χ = 1

/-- Inner-twist character relation `(α γ) (a g) = (χ g : E) * a g` for `γ : Γ` and `χ : G →* Eˣ`. -/
def IsInnerTwistChar (α : Γ →* (E ≃ₐ[F] E)) (a : G → E) (γ : Γ) (χ : G →* Eˣ) : Prop :=
  ∀ g : G, α γ (a g) = (χ g : E) * a g

/-- Twisted product `(α γ ∘ χ₂) * χ₁` governing composition of inner-twist characters. -/
def twistedCharMul (α : Γ →* (E ≃ₐ[F] E)) (γ : Γ) (χ₁ χ₂ : G →* Eˣ) : G →* Eˣ where
  toFun g := mapUnitsAlgEquiv (α γ) (χ₂ g) * χ₁ g
  map_one' := by simp
  map_mul' x y := by simp [mul_mul_mul_comm]

/-- Pointwise evaluation of `twistedCharMul` coerced to `E`. -/
@[simp]
theorem val_twistedCharMul_apply (α : Γ →* (E ≃ₐ[F] E)) (γ : Γ) (χ₁ χ₂ : G →* Eˣ) (g : G) :
    (twistedCharMul α γ χ₁ χ₂ g : E) = α γ (χ₂ g : E) * (χ₁ g : E) := by
  rfl

/-- Under `IsSelfTwistFree a`, each automorphism `γ : Γ` admits at most one inner-twist
character. -/
theorem innerTwistChar_eq_of_isSelfTwistFree {α : Γ →* (E ≃ₐ[F] E)} {a : G → E}
    (ha : IsSelfTwistFree a) {γ : Γ} {χ₁ χ₂ : G →* Eˣ}
    (h₁ : IsInnerTwistChar α a γ χ₁) (h₂ : IsInnerTwistChar α a γ χ₂) :
    χ₁ = χ₂ := by
  let ratio : G →* Eˣ :=
    { toFun := fun g ↦ χ₁ g * (χ₂ g)⁻¹
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [map_mul, map_mul, mul_inv_rev, mul_comm ((χ₂ y)⁻¹) ((χ₂ x)⁻¹), mul_mul_mul_comm] }
  have hfix : ∀ g : G, (ratio g : E) * a g = a g := fun g ↦ by
    calc
      (((χ₁ g * (χ₂ g)⁻¹ : Eˣ) : E)) * a g
          = (((χ₂ g)⁻¹ : Eˣ) : E) * ((χ₁ g : E) * a g) := by
              rw [Units.val_mul]
              ring
      _ = (((χ₂ g)⁻¹ : Eˣ) : E) * ((χ₂ g : E) * a g) := by
            rw [← h₁ g, h₂ g]
      _ = ((((χ₂ g)⁻¹ * χ₂ g : Eˣ) : E)) * a g := by
            rw [Units.val_mul, mul_assoc]
      _ = a g := by
            rw [inv_mul_cancel, Units.val_one, one_mul]
  have hratio : ratio = 1 := ha ratio hfix
  ext g
  have hg : χ₁ g * (χ₂ g)⁻¹ = 1 := DFunLike.congr_fun hratio g
  exact congrArg Units.val (mul_inv_eq_one.mp hg)

/-- The identity element `1 : Γ` is intertwined by the trivial character `1 : G →* Eˣ`. -/
theorem isInnerTwistChar_one (α : Γ →* (E ≃ₐ[F] E)) (a : G → E) :
    IsInnerTwistChar α a 1 1 := fun g ↦ by
  simp [map_one]

/-- Composition of inner-twist characters follows the crossed multiplication `twistedCharMul`. -/
theorem isInnerTwistChar_mul {α : Γ →* (E ≃ₐ[F] E)} {a : G → E} {γ δ : Γ}
    {χ₁ χ₂ : G →* Eˣ} (hγ : IsInnerTwistChar α a γ χ₁) (hδ : IsInnerTwistChar α a δ χ₂) :
    IsInnerTwistChar α a (γ * δ) (twistedCharMul α γ χ₁ χ₂) := fun g ↦ by
  calc
    α (γ * δ) (a g) = α γ (α δ (a g)) := by
      rw [map_mul, AlgEquiv.mul_apply]
    _ = α γ ((χ₂ g : E) * a g) := by
      rw [hδ g]
    _ = α γ (χ₂ g : E) * ((χ₁ g : E) * a g) := by
      rw [map_mul, hγ g]
    _ = (twistedCharMul α γ χ₁ χ₂ g : E) * a g := by
      rw [val_twistedCharMul_apply, mul_assoc]

/-- Under `IsSelfTwistFree a`, the inner-twist character attached to `1 : Γ` is trivial. -/
theorem innerTwistChar_one_eq_one {α : Γ →* (E ≃ₐ[F] E)} {a : G → E}
    (ha : IsSelfTwistFree a) {χ : G →* Eˣ} (hχ : IsInnerTwistChar α a 1 χ) :
    χ = 1 :=
  innerTwistChar_eq_of_isSelfTwistFree ha hχ (isInnerTwistChar_one α a)

/-- Ribet's `1`-cocycle theorem: for a self-twist-free trace function `a`, any family of inner-twist
characters `χ : Γ → (G →* Eˣ)` satisfies the crossed-homomorphism identity
`χ (γ * δ) = twistedCharMul α γ (χ γ) (χ δ)`. -/
theorem innerTwistChar_mul_eq_twistedCharMul {α : Γ →* (E ≃ₐ[F] E)} {a : G → E}
    (ha : IsSelfTwistFree a) {χ : Γ → (G →* Eˣ)}
    (hχ : ∀ γ : Γ, IsInnerTwistChar α a γ (χ γ)) (γ δ : Γ) :
    χ (γ * δ) = twistedCharMul α γ (χ γ) (χ δ) :=
  innerTwistChar_eq_of_isSelfTwistFree ha (hχ (γ * δ)) (isInnerTwistChar_mul (hχ γ) (hχ δ))

/-- Determinant twist compatibility `α γ (ε g) = χ_γ(g)² ε(g)` between a character `ε : G →* Eˣ`
and an inner-twist family `χ : Γ → (G →* Eˣ)`. -/
def IsDetTwistCompatible (α : Γ →* (E ≃ₐ[F] E)) (ε : G →* Eˣ) (χ : Γ → (G →* Eˣ)) : Prop :=
  ∀ γ : Γ, ∀ g : G, α γ (ε g : E) = (χ γ g : E) ^ 2 * (ε g : E)

/-- Ribet's normalized square `a(g)² ε(g)⁻¹ ∈ E`, generating the fixed subfield `E^Γ`. -/
def ribetNormalizedSq (a : G → E) (ε : G →* Eˣ) (g : G) : E :=
  a g ^ 2 * (((ε g)⁻¹ : Eˣ) : E)

/-- Ribet's invariance theorem: every normalized square `a(g)² ε(g)⁻¹` is fixed by `Γ`. -/
theorem ribetNormalizedSq_fixed {α : Γ →* (E ≃ₐ[F] E)} {a : G → E} {ε : G →* Eˣ}
    {χ : Γ → (G →* Eˣ)} (ha : ∀ γ : Γ, IsInnerTwistChar α a γ (χ γ))
    (hε : IsDetTwistCompatible α ε χ) (γ : Γ) (g : G) :
    α γ (ribetNormalizedSq a ε g) = ribetNormalizedSq a ε g := by
  have hunit : mapUnitsAlgEquiv (α γ) (ε g) = χ γ g ^ 2 * ε g := by
    ext
    simpa only [val_mapUnitsAlgEquiv, Units.val_mul, Units.val_pow_eq_pow_val] using hε γ g
  have hinv : mapUnitsAlgEquiv (α γ) ((ε g)⁻¹) = (χ γ g ^ 2)⁻¹ * (ε g)⁻¹ := by
    rw [map_inv, hunit, mul_inv_rev, mul_comm]
  calc
    α γ (ribetNormalizedSq a ε g)
        = α γ (a g) ^ 2 * (mapUnitsAlgEquiv (α γ) ((ε g)⁻¹) : E) := by
            simp only [ribetNormalizedSq, map_mul, map_pow, val_mapUnitsAlgEquiv]
    _ = ((χ γ g : E) * a g) ^ 2 * ((((χ γ g ^ 2)⁻¹ * (ε g)⁻¹ : Eˣ) : E)) := by
          rw [ha γ g, hinv]
    _ = a g ^ 2 * ((((χ γ g ^ 2 * (χ γ g ^ 2)⁻¹ : Eˣ) : E)) * (((ε g)⁻¹ : Eˣ) : E)) := by
          simp only [Units.val_mul, Units.val_pow_eq_pow_val]
          ring
    _ = ribetNormalizedSq a ε g := by
          rw [mul_inv_cancel, Units.val_one, one_mul]
          rfl

end InnerTwistTraces

section InnerTwistKernel

variable {G Γ E : Type*} [Group G] [CommRing E]

/-- Cutout subgroup `H_Γ = ⋂_γ ker χ_γ ≤ G` on which all inner-twist characters become trivial. -/
def innerTwistKernel (χ : Γ → (G →* Eˣ)) : Subgroup G :=
  ⨅ γ : Γ, (χ γ).ker

/-- Membership criterion for `innerTwistKernel`. -/
theorem mem_innerTwistKernel_iff {χ : Γ → (G →* Eˣ)} {g : G} :
    g ∈ innerTwistKernel χ ↔ ∀ γ : Γ, χ γ g = 1 := by
  simp [innerTwistKernel, Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- `innerTwistKernel χ` is a normal subgroup of `G`. -/
instance instNormalInnerTwistKernel (χ : Γ → (G →* Eˣ)) :
    (innerTwistKernel χ).Normal := by
  unfold innerTwistKernel
  exact Subgroup.normal_iInf_normal fun γ ↦ (χ γ).normal_ker

/-- When `Γ` is finite and each `(χ γ).ker` has finite index in `G`, `innerTwistKernel χ` has
finite index in `G`. -/
theorem finiteIndex_innerTwistKernel [Finite Γ] (χ : Γ → (G →* Eˣ))
    [∀ γ : Γ, ((χ γ).ker).FiniteIndex] :
    (innerTwistKernel χ).FiniteIndex :=
  Subgroup.finiteIndex_iInf fun _ ↦ inferInstance

/-- In a topological group `G`, when `Γ` is finite and each `(χ γ).ker` is open,
`innerTwistKernel χ` is an open subgroup of `G`. -/
theorem isOpen_innerTwistKernel [TopologicalSpace G] [Finite Γ] (χ : Γ → (G →* Eˣ))
    (hopen : ∀ γ : Γ, IsOpen (((χ γ).ker : Subgroup G) : Set G)) :
    IsOpen ((innerTwistKernel χ : Subgroup G) : Set G) := by
  rw [innerTwistKernel, Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite hopen

/-- On `innerTwistKernel χ`, every trace value `a h` is fixed by all `γ ∈ Γ`. -/
theorem trace_fixed_on_innerTwistKernel {F : Type*} [Group Γ] [CommRing F] [Algebra F E]
    {α : Γ →* (E ≃ₐ[F] E)} {a : G → E}
    {χ : Γ → (G →* Eˣ)} (ha : ∀ γ : Γ, IsInnerTwistChar α a γ (χ γ))
    {h : G} (hh : h ∈ innerTwistKernel χ) (γ : Γ) :
    α γ (a h) = a h := by
  rw [ha γ h, mem_innerTwistKernel_iff.mp hh γ, Units.val_one, one_mul]

/-- On `innerTwistKernel χ`, every determinant value `ε h` is fixed by all `γ ∈ Γ`. -/
theorem det_fixed_on_innerTwistKernel {F : Type*} [Group Γ] [CommRing F] [Algebra F E]
    {α : Γ →* (E ≃ₐ[F] E)} {ε : G →* Eˣ}
    {χ : Γ → (G →* Eˣ)} (hε : IsDetTwistCompatible α ε χ)
    {h : G} (hh : h ∈ innerTwistKernel χ) (γ : Γ) :
    α γ (ε h : E) = (ε h : E) := by
  rw [hε γ h, mem_innerTwistKernel_iff.mp hh γ, Units.val_one, one_pow, one_mul]

end InnerTwistKernel

/-! ### 2. Rank-`2` Galois Intertwiners, Schur Centralizers, and Momose–Ribet's `2`-Cocycle -/

section MomoseCocycle

private theorem matrix_fin2_ext {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Left multiplication by `Matrix.scalar (Fin 2) c` acts as scalar multiplication `c • M`. -/
theorem scalar_mul_fin2 {R : Type*} [CommRing R] (c : R) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix.scalar (Fin 2) c * M = c • M := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Right multiplication by `Matrix.scalar (Fin 2) c` acts as scalar multiplication `c • M`. -/
theorem mul_scalar_fin2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (c : R) :
    M * Matrix.scalar (Fin 2) c = c • M := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Central scalar embedding `Rˣ →* GL₂(R)` sending `u` to `u · I₂`. -/
def scalarGL2 {R : Type*} [CommRing R] : Rˣ →* Matrix.GeneralLinearGroup (Fin 2) R :=
  Units.map (Matrix.scalar (Fin 2) : R →+* Matrix (Fin 2) (Fin 2) R).toMonoidHom

/-- Matrix coercion of `scalarGL2 u`. -/
@[simp]
theorem coe_scalarGL2 {R : Type*} [CommRing R] (u : Rˣ) :
    (scalarGL2 u : Matrix (Fin 2) (Fin 2) R) = Matrix.scalar (Fin 2) (u : R) := by
  rfl

/-- `scalarGL2` is injective over any commutative ring `R`. -/
theorem scalarGL2_injective {R : Type*} [CommRing R] :
    Function.Injective (scalarGL2 (R := R)) := by
  intro u v huv
  have hentry : (scalarGL2 u : Matrix (Fin 2) (Fin 2) R) 0 0 =
      (scalarGL2 v : Matrix (Fin 2) (Fin 2) R) 0 0 := by
    rw [huv]
  ext
  simpa only [coe_scalarGL2, Matrix.scalar_apply, Matrix.diagonal_apply_eq] using hentry

/-- Centrality of `scalarGL2 u` inside `GL₂(R)`. -/
theorem scalarGL2_mul_comm {R : Type*} [CommRing R] (u : Rˣ)
    (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    scalarGL2 u * g = g * scalarGL2 u := by
  ext i j
  simp only [Units.val_mul, coe_scalarGL2, scalar_mul_fin2, mul_scalar_fin2]

/-- Determinant of `scalarGL2 u` in `GL₂(R)` equals `u ^ 2`. -/
@[simp]
theorem det_scalarGL2 {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (scalarGL2 u) = u ^ 2 := by
  ext
  simp [sq]

/-- Compatibility of `scalarGL2` with `Matrix.GeneralLinearGroup.map`. -/
theorem map_scalarGL2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u : Rˣ) :
    Matrix.GeneralLinearGroup.map f (scalarGL2 u) =
      scalarGL2 (Units.map f.toMonoidHom u) := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp
    · simp
  · fin_cases j
    · simp
    · simp

/-- Upper unipotent shear `[[1, t], [0, 1]]` in `GL₂(R)`. -/
def upperShearGL2 {R : Type*} [CommRing R] (t : R) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![1, t], ![0, 1]]
  inv := Matrix.of ![![1, -t], ![0, 1]]
  val_inv := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Lower unipotent shear `[[1, 0], [t, 1]]` in `GL₂(R)`. -/
def lowerShearGL2 {R : Type*} [CommRing R] (t : R) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![1, 0], ![t, 1]]
  inv := Matrix.of ![![1, 0], ![-t, 1]]
  val_inv := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Schur scalar-centralizer property for a rank-`2` matrix representation `σ : H →* GL₂(R)`. -/
def HasScalarCentralizer {H R : Type*} [Group H] [CommRing R]
    (σ : H →* Matrix.GeneralLinearGroup (Fin 2) R) : Prop :=
  ∀ M : Matrix (Fin 2) (Fin 2) R,
    (∀ h : H, M * (σ h : Matrix (Fin 2) (Fin 2) R) =
      (σ h : Matrix (Fin 2) (Fin 2) R) * M) →
      ∃ c : R, M = Matrix.scalar (Fin 2) c

/-- Characteristic-free unipotent-shear criterion: any representation whose image contains
`upperShearGL2 1` and `lowerShearGL2 1` has scalar centralizer in `M₂(R)`. -/
theorem hasScalarCentralizer_of_unipotent_shears {H R : Type*} [Group H] [CommRing R]
    {σ : H →* Matrix.GeneralLinearGroup (Fin 2) R}
    (hU : upperShearGL2 (1 : R) ∈ σ.range) (hL : lowerShearGL2 (1 : R) ∈ σ.range) :
    HasScalarCentralizer σ := by
  rcases hU with ⟨u, hu⟩
  rcases hL with ⟨l, hl⟩
  intro M hcomm
  have hMu := hcomm u
  rw [hu] at hMu
  have hMl := hcomm l
  rw [hl] at hMl
  have h10 : M 1 0 = 0 := by
    have e00 := congrFun (congrFun hMu 0) 0
    simp only [upperShearGL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e00
    linear_combination -e00
  have hdiag : M 0 0 = M 1 1 := by
    have e01 := congrFun (congrFun hMu 0) 1
    simp only [upperShearGL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e01
    linear_combination e01
  have h01 : M 0 1 = 0 := by
    have e00 := congrFun (congrFun hMl 0) 0
    simp only [lowerShearGL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e00
    linear_combination e00
  refine ⟨M 0 0, matrix_fin2_ext ?_ ?_ ?_ ?_⟩
  · simp
  · simpa using h01
  · simpa using h10
  · simpa using hdiag.symm

/-- Over any commutative ring `R`, an invertible matrix `D : GL₂(R)` commuting with a
`HasScalarCentralizer` representation is uniquely of the form `scalarGL2 u` for `u : Rˣ`. -/
theorem existsUnique_unit_of_commutes_of_hasScalarCentralizer {H R : Type*} [Group H] [CommRing R]
    {σ : H →* Matrix.GeneralLinearGroup (Fin 2) R} (hSc : HasScalarCentralizer σ)
    {D : Matrix.GeneralLinearGroup (Fin 2) R} (hcomm : ∀ h : H, D * σ h = σ h * D) :
    ∃! u : Rˣ, D = scalarGL2 u := by
  have hcomm_val : ∀ h : H, (D : Matrix (Fin 2) (Fin 2) R) * (σ h : Matrix (Fin 2) (Fin 2) R) =
      (σ h : Matrix (Fin 2) (Fin 2) R) * (D : Matrix (Fin 2) (Fin 2) R) := fun h ↦ by
    simpa only [Units.val_mul] using congrArg Units.val (hcomm h)
  have hcomm_inv : ∀ h : H,
      (↑D⁻¹ : Matrix (Fin 2) (Fin 2) R) * (σ h : Matrix (Fin 2) (Fin 2) R) =
        (σ h : Matrix (Fin 2) (Fin 2) R) * (↑D⁻¹ : Matrix (Fin 2) (Fin 2) R) := fun h ↦ by
    have hinv : D⁻¹ * σ h = σ h * D⁻¹ := by
      calc
        D⁻¹ * σ h = D⁻¹ * (σ h * D) * D⁻¹ := by
          rw [mul_assoc, mul_inv_cancel_right]
        _ = D⁻¹ * (D * σ h) * D⁻¹ := by
          rw [hcomm h]
        _ = σ h * D⁻¹ := by
          rw [inv_mul_cancel_left]
    simpa only [Units.val_mul] using congrArg Units.val hinv
  rcases hSc (D : Matrix (Fin 2) (Fin 2) R) hcomm_val with ⟨c, hc⟩
  rcases hSc (↑D⁻¹ : Matrix (Fin 2) (Fin 2) R) hcomm_inv with ⟨c', hc'⟩
  have hmat_id : (D : Matrix (Fin 2) (Fin 2) R) * (↑D⁻¹ : Matrix (Fin 2) (Fin 2) R) = 1 :=
    Units.mul_inv D
  rw [hc, hc', ← map_mul] at hmat_id
  have hcc' : c * c' = 1 := by
    simpa only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using
      congrFun (congrFun hmat_id 0) 0
  let u : Rˣ := ⟨c, c', hcc', mul_comm c' c ▸ hcc'⟩
  have hDu : D = scalarGL2 u := by
    ext i j
    rw [hc, coe_scalarGL2]
  exact ⟨u, hDu, fun v hv ↦ scalarGL2_injective (hv.symm.trans hDu)⟩

variable {G Γ F E : Type*} [Group G] [Group Γ] [CommRing F] [CommRing E] [Algebra F E]

/-- Rank-`2` inner-twist intertwining equation `(α γ)(ρ g) = χ_γ(g) · A_γ ρ(g) A_γ⁻¹` for a
representation `ρ : G →* GL₂(E)`. -/
def IsInnerTwistIntertwiner (α : Γ →* (E ≃ₐ[F] E))
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E)
    (χ : Γ → (G →* Eˣ)) (A : Γ → Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  ∀ γ : Γ, ∀ g : G,
    Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (ρ g) =
      scalarGL2 (χ γ g) * (A γ * ρ g * (A γ)⁻¹)

private theorem det_map_algEquiv_fin2 (e : E ≃ₐ[F] E) (M : Matrix (Fin 2) (Fin 2) E) :
    (M.map e).det = e M.det := by
  simp [Matrix.det_fin_two]

/-- Matrix traces of an `IsInnerTwistIntertwiner` representation satisfy `IsInnerTwistChar`. -/
theorem isInnerTwistChar_trace_of_intertwiner {α : Γ →* (E ≃ₐ[F] E)}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : Γ → (G →* Eˣ)}
    {A : Γ → Matrix.GeneralLinearGroup (Fin 2) E}
    (hInt : IsInnerTwistIntertwiner α ρ χ A) (γ : Γ) :
    IsInnerTwistChar α (fun g ↦ Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) E)) γ (χ γ) := by
  intro g
  have hmat := congrArg Units.val (hInt γ g)
  have htr_lhs :
      Matrix.trace ((Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (ρ g) :
          Matrix.GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) =
        α γ (Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) E)) := by
    simp [Matrix.trace, Fin.sum_univ_two, map_add]
  have hconj :
      Matrix.trace (((A γ * ρ g * (A γ)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) E) :
          Matrix (Fin 2) (Fin 2) E)) =
        Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) E) := by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mul]
  rw [← htr_lhs, hmat, Units.val_mul, coe_scalarGL2, scalar_mul_fin2, Matrix.trace_smul,
    hconj, smul_eq_mul]

/-- Determinants of an `IsInnerTwistIntertwiner` representation satisfy `IsDetTwistCompatible`. -/
theorem isDetTwistCompatible_det_of_intertwiner {α : Γ →* (E ≃ₐ[F] E)}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : Γ → (G →* Eˣ)}
    {A : Γ → Matrix.GeneralLinearGroup (Fin 2) E}
    (hInt : IsInnerTwistIntertwiner α ρ χ A) :
    IsDetTwistCompatible α (Matrix.GeneralLinearGroup.det.comp ρ) χ := by
  intro γ g
  have hdet := congrArg Matrix.GeneralLinearGroup.det (hInt γ g)
  have hlhs :
      (Matrix.GeneralLinearGroup.det
          (Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (ρ g)) : E) =
        α γ (Matrix.GeneralLinearGroup.det (ρ g) : E) := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using
      det_map_algEquiv_fin2 (α γ) (ρ g : Matrix (Fin 2) (Fin 2) E)
  have hrhs :
      (Matrix.GeneralLinearGroup.det (scalarGL2 (χ γ g) * (A γ * ρ g * (A γ)⁻¹)) : E) =
        (χ γ g : E) ^ 2 * (Matrix.GeneralLinearGroup.det (ρ g) : E) := by
    rw [map_mul, det_scalarGL2, map_mul, map_mul, map_inv,
      mul_comm (Matrix.GeneralLinearGroup.det (A γ)),
      mul_assoc, mul_inv_cancel, mul_one, Units.val_mul, Units.val_pow_eq_pow_val]
  simpa only [MonoidHom.comp_apply, ← hlhs, ← hrhs] using congrArg Units.val hdet

/-- Intertwiner defect matrix `A_{γδ}⁻¹ · ((α γ)(A_δ) · A_γ)` measuring failure of `γ ↦ A_γ` to be
a crossed `1`-cocycle into `GL₂(E)`. -/
def intertwinerDefect (α : Γ →* (E ≃ₐ[F] E))
    (A : Γ → Matrix.GeneralLinearGroup (Fin 2) E) (γ δ : Γ) :
    Matrix.GeneralLinearGroup (Fin 2) E :=
  (A (γ * δ))⁻¹ * (Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ) * A γ)

private theorem map_gl2_comp_algEquiv (α : Γ →* (E ≃ₐ[F] E)) (γ δ : Γ)
    (X : Matrix.GeneralLinearGroup (Fin 2) E) :
    Matrix.GeneralLinearGroup.map (α (γ * δ)).toRingEquiv.toRingHom X =
      Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom
        (Matrix.GeneralLinearGroup.map (α δ).toRingEquiv.toRingHom X) := by
  ext i j
  rw [map_mul]
  rfl

/-- On `innerTwistKernel χ`, the defect matrix `intertwinerDefect α A γ δ` commutes with `ρ h`. -/
theorem intertwinerDefect_commutes_on_kernel {α : Γ →* (E ≃ₐ[F] E)}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : Γ → (G →* Eˣ)}
    {A : Γ → Matrix.GeneralLinearGroup (Fin 2) E}
    (hInt : IsInnerTwistIntertwiner α ρ χ A) (γ δ : Γ)
    {h : G} (hh : h ∈ innerTwistKernel χ) :
    intertwinerDefect α A γ δ * ρ h = ρ h * intertwinerDefect α A γ δ := by
  have h1 : ∀ τ : Γ,
      Matrix.GeneralLinearGroup.map (α τ).toRingEquiv.toRingHom (ρ h) =
        A τ * ρ h * (A τ)⁻¹ := fun τ ↦ by
    rw [hInt τ h, mem_innerTwistKernel_iff.mp hh τ, map_one, one_mul]
  let B : Matrix.GeneralLinearGroup (Fin 2) E :=
    Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ) * A γ
  have hconj : A (γ * δ) * ρ h * (A (γ * δ))⁻¹ = B * ρ h * B⁻¹ := by
    calc
      A (γ * δ) * ρ h * (A (γ * δ))⁻¹
          = Matrix.GeneralLinearGroup.map (α (γ * δ)).toRingEquiv.toRingHom (ρ h) :=
              (h1 (γ * δ)).symm
      _ = Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom
            (Matrix.GeneralLinearGroup.map (α δ).toRingEquiv.toRingHom (ρ h)) :=
            map_gl2_comp_algEquiv α γ δ (ρ h)
      _ = Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ * ρ h * (A δ)⁻¹) := by
            rw [h1 δ]
      _ = Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ) *
            (A γ * ρ h * (A γ)⁻¹) *
            (Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ))⁻¹ := by
            rw [map_mul, map_mul, map_inv, h1 γ]
      _ = B * ρ h * B⁻¹ := by
            simp only [B, mul_inv_rev, mul_assoc]
  unfold intertwinerDefect
  change (A (γ * δ))⁻¹ * B * ρ h = ρ h * ((A (γ * δ))⁻¹ * B)
  calc
    (A (γ * δ))⁻¹ * B * ρ h
        = (A (γ * δ))⁻¹ * (B * ρ h * B⁻¹) * B := by
            simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ = (A (γ * δ))⁻¹ * (A (γ * δ) * ρ h * (A (γ * δ))⁻¹) * B := by
          rw [← hconj]
    _ = ρ h * ((A (γ * δ))⁻¹ * B) := by
          simp only [mul_assoc, inv_mul_cancel_left]

/-- Momose–Ribet `2`-cocycle `c : Γ → Γ → Eˣ` attached to an `IsInnerTwistIntertwiner` whose
restriction to `innerTwistKernel χ` has scalar centralizer. -/
noncomputable def momoseCocycle {α : Γ →* (E ≃ₐ[F] E)}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : Γ → (G →* Eˣ)}
    {A : Γ → Matrix.GeneralLinearGroup (Fin 2) E}
    (hInt : IsInnerTwistIntertwiner α ρ χ A)
    (hSc : HasScalarCentralizer (ρ.comp (innerTwistKernel χ).subtype))
    (γ δ : Γ) : Eˣ :=
  (existsUnique_unit_of_commutes_of_hasScalarCentralizer hSc (fun h ↦
    intertwinerDefect_commutes_on_kernel hInt γ δ h.2)).choose

/-- Defining intertwining relation `(α γ)(A_δ) · A_γ = scalarGL2 (momoseCocycle γ δ) · A_{γδ}`. -/
theorem momoseCocycle_spec {α : Γ →* (E ≃ₐ[F] E)}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : Γ → (G →* Eˣ)}
    {A : Γ → Matrix.GeneralLinearGroup (Fin 2) E}
    (hInt : IsInnerTwistIntertwiner α ρ χ A)
    (hSc : HasScalarCentralizer (ρ.comp (innerTwistKernel χ).subtype))
    (γ δ : Γ) :
    Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ) * A γ =
      scalarGL2 (momoseCocycle hInt hSc γ δ) * A (γ * δ) := by
  have hdef : intertwinerDefect α A γ δ = scalarGL2 (momoseCocycle hInt hSc γ δ) :=
    (existsUnique_unit_of_commutes_of_hasScalarCentralizer hSc (fun h ↦
      intertwinerDefect_commutes_on_kernel hInt γ δ h.2)).choose_spec.1
  unfold intertwinerDefect at hdef
  calc
    Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ) * A γ
        = A (γ * δ) * ((A (γ * δ))⁻¹ *
            (Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ) * A γ)) := by
              rw [mul_inv_cancel_left]
    _ = A (γ * δ) * scalarGL2 (momoseCocycle hInt hSc γ δ) := by
          rw [hdef]
    _ = scalarGL2 (momoseCocycle hInt hSc γ δ) * A (γ * δ) :=
          (scalarGL2_mul_comm _ _).symm

/-- Uniqueness characterization of `momoseCocycle`. -/
theorem momoseCocycle_eq_of_eq {α : Γ →* (E ≃ₐ[F] E)}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : Γ → (G →* Eˣ)}
    {A : Γ → Matrix.GeneralLinearGroup (Fin 2) E}
    (hInt : IsInnerTwistIntertwiner α ρ χ A)
    (hSc : HasScalarCentralizer (ρ.comp (innerTwistKernel χ).subtype))
    {γ δ : Γ} {u : Eˣ}
    (hu : Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ) * A γ =
      scalarGL2 u * A (γ * δ)) :
    momoseCocycle hInt hSc γ δ = u := by
  have hEq : scalarGL2 (momoseCocycle hInt hSc γ δ) * A (γ * δ) = scalarGL2 u * A (γ * δ) :=
    (momoseCocycle_spec hInt hSc γ δ).symm.trans hu
  exact scalarGL2_injective (mul_right_cancel hEq)

/-- Full non-abelian `2`-cocycle identity `(α γ)(c(δ, τ)) · c(γ, δτ) = c(γ, δ) · c(γδ, τ)` in
`Eˣ` for `momoseCocycle`. -/
theorem momoseCocycle_two_cocycle {α : Γ →* (E ≃ₐ[F] E)}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : Γ → (G →* Eˣ)}
    {A : Γ → Matrix.GeneralLinearGroup (Fin 2) E}
    (hInt : IsInnerTwistIntertwiner α ρ χ A)
    (hSc : HasScalarCentralizer (ρ.comp (innerTwistKernel χ).subtype))
    (γ δ τ : Γ) :
    mapUnitsAlgEquiv (α γ) (momoseCocycle hInt hSc δ τ) *
        momoseCocycle hInt hSc γ (δ * τ) =
      momoseCocycle hInt hSc γ δ * momoseCocycle hInt hSc (γ * δ) τ := by
  have hlhs :
      Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom
          (Matrix.GeneralLinearGroup.map (α δ).toRingEquiv.toRingHom (A τ) * A δ) * A γ =
        scalarGL2 (mapUnitsAlgEquiv (α γ) (momoseCocycle hInt hSc δ τ) *
          momoseCocycle hInt hSc γ (δ * τ)) * A (γ * (δ * τ)) := by
    rw [momoseCocycle_spec hInt hSc δ τ, map_mul, map_scalarGL2]
    change (scalarGL2 (mapUnitsAlgEquiv (α γ) (momoseCocycle hInt hSc δ τ)) *
        Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A (δ * τ))) * A γ = _
    rw [mul_assoc, momoseCocycle_spec hInt hSc γ (δ * τ), ← mul_assoc, ← map_mul]
  have hrhs :
      Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom
          (Matrix.GeneralLinearGroup.map (α δ).toRingEquiv.toRingHom (A τ) * A δ) * A γ =
        scalarGL2 (momoseCocycle hInt hSc γ δ * momoseCocycle hInt hSc (γ * δ) τ) *
          A (γ * (δ * τ)) := by
    calc
      Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom
          (Matrix.GeneralLinearGroup.map (α δ).toRingEquiv.toRingHom (A τ) * A δ) * A γ
          = Matrix.GeneralLinearGroup.map (α (γ * δ)).toRingEquiv.toRingHom (A τ) *
              (Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ) * A γ) := by
                rw [map_mul, ← map_gl2_comp_algEquiv α γ δ (A τ), mul_assoc]
      _ = Matrix.GeneralLinearGroup.map (α (γ * δ)).toRingEquiv.toRingHom (A τ) *
            (scalarGL2 (momoseCocycle hInt hSc γ δ) * A (γ * δ)) := by
              rw [momoseCocycle_spec hInt hSc γ δ]
      _ = scalarGL2 (momoseCocycle hInt hSc γ δ) *
            (Matrix.GeneralLinearGroup.map (α (γ * δ)).toRingEquiv.toRingHom (A τ) *
              A (γ * δ)) := by
              rw [← mul_assoc, ← scalarGL2_mul_comm (momoseCocycle hInt hSc γ δ), mul_assoc]
      _ = scalarGL2 (momoseCocycle hInt hSc γ δ * momoseCocycle hInt hSc (γ * δ) τ) *
            A (γ * (δ * τ)) := by
              rw [momoseCocycle_spec hInt hSc (γ * δ) τ, ← mul_assoc, ← map_mul, mul_assoc γ δ τ]
  exact scalarGL2_injective (mul_right_cancel (hlhs.symm.trans hrhs))

/-- Left normalization `c(1, δ) = 1` when `A 1 = 1`. -/
theorem momoseCocycle_one_left {α : Γ →* (E ≃ₐ[F] E)}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : Γ → (G →* Eˣ)}
    {A : Γ → Matrix.GeneralLinearGroup (Fin 2) E}
    (hInt : IsInnerTwistIntertwiner α ρ χ A)
    (hSc : HasScalarCentralizer (ρ.comp (innerTwistKernel χ).subtype))
    (hA1 : A 1 = 1) (δ : Γ) :
    momoseCocycle hInt hSc 1 δ = 1 := by
  refine momoseCocycle_eq_of_eq hInt hSc ?_
  have hmap : Matrix.GeneralLinearGroup.map (α 1).toRingEquiv.toRingHom (A δ) = A δ := by
    ext i j
    rw [map_one]
    rfl
  rw [hmap, hA1, mul_one, one_mul, map_one, one_mul]

/-- Right normalization `c(γ, 1) = 1` when `A 1 = 1`. -/
theorem momoseCocycle_one_right {α : Γ →* (E ≃ₐ[F] E)}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : Γ → (G →* Eˣ)}
    {A : Γ → Matrix.GeneralLinearGroup (Fin 2) E}
    (hInt : IsInnerTwistIntertwiner α ρ χ A)
    (hSc : HasScalarCentralizer (ρ.comp (innerTwistKernel χ).subtype))
    (hA1 : A 1 = 1) (γ : Γ) :
    momoseCocycle hInt hSc γ 1 = 1 := by
  refine momoseCocycle_eq_of_eq hInt hSc ?_
  rw [hA1, map_one, one_mul, mul_one, map_one, one_mul]

/-- Rescaling `A' γ = scalarGL2 (lam γ) * A γ` preserves `IsInnerTwistIntertwiner`. -/
theorem isInnerTwistIntertwiner_rescale {α : Γ →* (E ≃ₐ[F] E)}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : Γ → (G →* Eˣ)}
    {A : Γ → Matrix.GeneralLinearGroup (Fin 2) E}
    (hInt : IsInnerTwistIntertwiner α ρ χ A) (lam : Γ → Eˣ) :
    IsInnerTwistIntertwiner α ρ χ (fun γ ↦ scalarGL2 (lam γ) * A γ) := by
  intro γ g
  rw [hInt γ g]
  congr 1
  have hc1 : (A γ * ρ g) * scalarGL2 (lam γ) = scalarGL2 (lam γ) * (A γ * ρ g) :=
    (scalarGL2_mul_comm (lam γ) (A γ * ρ g)).symm
  have hc2 : scalarGL2 ((lam γ)⁻¹) * (A γ)⁻¹ = (A γ)⁻¹ * scalarGL2 ((lam γ)⁻¹) :=
    scalarGL2_mul_comm ((lam γ)⁻¹) ((A γ)⁻¹)
  calc
    A γ * ρ g * (A γ)⁻¹
        = ((A γ * ρ g) * (scalarGL2 (lam γ) * scalarGL2 ((lam γ)⁻¹))) * (A γ)⁻¹ := by
            rw [← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = (scalarGL2 (lam γ) * (A γ * ρ g)) * ((A γ)⁻¹ * scalarGL2 ((lam γ)⁻¹)) := by
          rw [← mul_assoc (A γ * ρ g), hc1, mul_assoc (scalarGL2 (lam γ) * (A γ * ρ g)), hc2]
    _ = (scalarGL2 (lam γ) * A γ) * ρ g * (scalarGL2 (lam γ) * A γ)⁻¹ := by
          rw [map_inv, mul_inv_rev]
          simp only [mul_assoc]

/-- Cohomological gauge invariance: rescaling `A' γ = scalarGL2 (lam γ) * A γ` multiplies
`momoseCocycle` by the `1`-coboundary `(α γ)(lam δ) · lam γ · (lam (γδ))⁻¹`. -/
theorem momoseCocycle_rescale_eq_mul_coboundary {α : Γ →* (E ≃ₐ[F] E)}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : Γ → (G →* Eˣ)}
    {A : Γ → Matrix.GeneralLinearGroup (Fin 2) E}
    (hInt : IsInnerTwistIntertwiner α ρ χ A)
    (hSc : HasScalarCentralizer (ρ.comp (innerTwistKernel χ).subtype))
    (lam : Γ → Eˣ) (γ δ : Γ) :
    momoseCocycle (isInnerTwistIntertwiner_rescale hInt lam) hSc γ δ =
      (mapUnitsAlgEquiv (α γ) (lam δ) * lam γ * (lam (γ * δ))⁻¹) *
        momoseCocycle hInt hSc γ δ := by
  refine momoseCocycle_eq_of_eq (isInnerTwistIntertwiner_rescale hInt lam) hSc ?_
  rw [map_mul, map_scalarGL2]
  change (scalarGL2 (mapUnitsAlgEquiv (α γ) (lam δ)) *
      Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ)) *
      (scalarGL2 (lam γ) * A γ) = _
  rw [mul_assoc (scalarGL2 (mapUnitsAlgEquiv (α γ) (lam δ))),
    ← mul_assoc (Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ)),
    ← scalarGL2_mul_comm (lam γ), mul_assoc (scalarGL2 (lam γ)),
    momoseCocycle_spec hInt hSc γ δ, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  have hscalar :
      mapUnitsAlgEquiv (α γ) (lam δ) * lam γ * momoseCocycle hInt hSc γ δ =
        ((mapUnitsAlgEquiv (α γ) (lam δ) * lam γ * (lam (γ * δ))⁻¹) *
          momoseCocycle hInt hSc γ δ) * lam (γ * δ) := by
    calc
      mapUnitsAlgEquiv (α γ) (lam δ) * lam γ * momoseCocycle hInt hSc γ δ
          = mapUnitsAlgEquiv (α γ) (lam δ) * lam γ *
              ((lam (γ * δ))⁻¹ * lam (γ * δ)) * momoseCocycle hInt hSc γ δ := by
                rw [inv_mul_cancel, mul_one]
      _ = ((mapUnitsAlgEquiv (α γ) (lam δ) * lam γ * (lam (γ * δ))⁻¹) *
            momoseCocycle hInt hSc γ δ) * lam (γ * δ) := by
              simp only [mul_assoc, mul_comm (lam (γ * δ)) (momoseCocycle hInt hSc γ δ)]
  rw [hscalar, map_mul, mul_assoc]

/-- Momose–Ribet Brauer `2`-torsion identity: the square `c(γ, δ)²` of `momoseCocycle` equals the
`1`-coboundary `(α γ)(det A_δ) · det A_γ · (det A_{γδ})⁻¹`, so `[c]` always has exponent dividing
`2` in `H²(Γ, Eˣ)`. -/
theorem momoseCocycle_sq_eq_det_coboundary {α : Γ →* (E ≃ₐ[F] E)}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : Γ → (G →* Eˣ)}
    {A : Γ → Matrix.GeneralLinearGroup (Fin 2) E}
    (hInt : IsInnerTwistIntertwiner α ρ χ A)
    (hSc : HasScalarCentralizer (ρ.comp (innerTwistKernel χ).subtype))
    (γ δ : Γ) :
    momoseCocycle hInt hSc γ δ ^ 2 =
      mapUnitsAlgEquiv (α γ) (Matrix.GeneralLinearGroup.det (A δ)) *
        Matrix.GeneralLinearGroup.det (A γ) *
        (Matrix.GeneralLinearGroup.det (A (γ * δ)))⁻¹ := by
  have hdet := congrArg Matrix.GeneralLinearGroup.det (momoseCocycle_spec hInt hSc γ δ)
  have hmap_det :
      Matrix.GeneralLinearGroup.det
          (Matrix.GeneralLinearGroup.map (α γ).toRingEquiv.toRingHom (A δ)) =
        mapUnitsAlgEquiv (α γ) (Matrix.GeneralLinearGroup.det (A δ)) := by
    ext
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using
      det_map_algEquiv_fin2 (α γ) (A δ : Matrix (Fin 2) (Fin 2) E)
  rw [map_mul, hmap_det, map_mul, det_scalarGL2] at hdet
  exact eq_mul_inv_of_mul_eq hdet.symm

end MomoseCocycle

/-! ### 3. Quadratic Inner-Twist Descent to `QuaternionAlgebra F a b` and Splitting Dichotomy -/

section QuaternionicDescent

variable {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]

/-- Explicit `F`-algebra homomorphism `ℍ[F, a, b] →ₐ[F] M₂(E)` attached to a root `u ∈ E` of
`u² = a`, sending `⟨w, x, y, z⟩` to `[[w + x u, b (y + z u)], [y - z u, w - x u]]`. -/
def quatToMatrixAlgHom {a : F} (u : E) (hu : u ^ 2 = algebraMap F E a) (b : F) :
    ℍ[F,a,b] →ₐ[F] Matrix (Fin 2) (Fin 2) E where
  toFun q :=
    Matrix.of
      ![![algebraMap F E q.re + algebraMap F E q.imI * u,
          algebraMap F E b * (algebraMap F E q.imJ + algebraMap F E q.imK * u)],
        ![algebraMap F E q.imJ - algebraMap F E q.imK * u,
          algebraMap F E q.re - algebraMap F E q.imI * u]]
  map_one' := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
  map_mul' p q := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, map_add, map_sub, map_mul, zero_mul, add_zero]
      ring_nf
      rw [hu]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul, map_add, map_sub, map_mul, zero_mul, add_zero]
      ring_nf
      rw [hu]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul, map_add, map_sub, map_mul, zero_mul, add_zero]
      ring_nf
      rw [hu]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, map_add, map_sub, map_mul, zero_mul, add_zero]
      ring_nf
      rw [hu]
      ring
  map_zero' := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
  map_add' p q := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp only [Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, map_add]
      ring
    · simp only [Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, map_add]
      ring
    · simp only [Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, map_add]
      ring
    · simp only [Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, map_add]
      ring
  commutes' r := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one]

/-- Matrix trace of `quatToMatrixAlgHom u hu b q` equals the reduced trace
`reducedTrace a 0 b q`. -/
theorem trace_quatToMatrixAlgHom {a : F} (u : E) (hu : u ^ 2 = algebraMap F E a)
    (b : F) (q : ℍ[F,a,b]) :
    Matrix.trace (quatToMatrixAlgHom u hu b q) =
      algebraMap F E (QuaternionAlgebra.reducedTrace a 0 b q) := by
  simp only [quatToMatrixAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, QuaternionAlgebra.reducedTrace_zero_middle,
    map_mul, map_ofNat]
  ring

/-- Determinant of `quatToMatrixAlgHom u hu b q` equals the reduced norm `normForm a 0 b q`. -/
theorem det_quatToMatrixAlgHom {a : F} (u : E) (hu : u ^ 2 = algebraMap F E a)
    (b : F) (q : ℍ[F,a,b]) :
    Matrix.det (quatToMatrixAlgHom u hu b q) =
      algebraMap F E (QuaternionAlgebra.normForm a 0 b q) := by
  simp only [quatToMatrixAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.det_fin_two_of, QuaternionAlgebra.normForm_apply_coordinates, map_add, map_sub,
    map_mul, map_pow, map_zero, zero_mul, add_zero]
  ring_nf
  rw [hu]
  ring

/-- Canonical quadratic intertwiner matrix `J_b = [[0, b], [1, 0]] ∈ M₂(E)` satisfying
`J_b² = b · I₂`. -/
def quatIntertwinerMat (b : F) : Matrix (Fin 2) (Fin 2) E :=
  Matrix.of ![![0, algebraMap F E b], ![1, 0]]

/-- Cocycle square relation `quatIntertwinerMat b * quatIntertwinerMat b = b · I₂`. -/
theorem quatIntertwinerMat_mul_self (b : F) :
    (quatIntertwinerMat b : Matrix (Fin 2) (Fin 2) E) * quatIntertwinerMat b =
      Matrix.scalar (Fin 2) (algebraMap F E b) := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp [quatIntertwinerMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [quatIntertwinerMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [quatIntertwinerMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [quatIntertwinerMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every matrix in the image of `quatToMatrixAlgHom` satisfies the Momose–Ribet intertwining
relation `(M.map σ) * J_b = J_b * M` for any `F`-algebra morphism `σ` with `σ u = -u`. -/
theorem map_sigma_quatToMatrixAlgHom {a : F} (u : E) (hu : u ^ 2 = algebraMap F E a)
    (b : F) (σ : E ≃ₐ[F] E) (hσu : σ u = -u) (q : ℍ[F,a,b]) :
    Matrix.map (quatToMatrixAlgHom u hu b q) σ * quatIntertwinerMat b =
      quatIntertwinerMat b * quatToMatrixAlgHom u hu b q := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp only [quatToMatrixAlgHom, quatIntertwinerMat, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, map_mul, AlgEquiv.commutes, hσu]
    ring
  · simp only [quatToMatrixAlgHom, quatIntertwinerMat, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, map_mul, AlgEquiv.commutes, hσu]
    ring
  · simp only [quatToMatrixAlgHom, quatIntertwinerMat, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_sub, map_mul, AlgEquiv.commutes, hσu]
    ring
  · simp only [quatToMatrixAlgHom, quatIntertwinerMat, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_sub, map_mul, AlgEquiv.commutes, hσu]
    ring

/-- Converse Galois descent characterization: when `E = F + F · u` and `σ : E ≃ₐ[F] E` is an
involution with `σ u = -u`, a matrix `M ∈ M₂(E)` satisfies `(M.map σ) * J_b = J_b * M` if and only
if `M` lies in the range of `quatToMatrixAlgHom u hu b`. -/
theorem mem_range_quatToMatrixAlgHom_iff {a : F} (u : E) (hu : u ^ 2 = algebraMap F E a)
    (b : F) (σ : E ≃ₐ[F] E) (hσ2 : Function.Involutive σ) (hσu : σ u = -u)
    (hspan : ∀ x : E, ∃ c₀ c₁ : F, x = algebraMap F E c₀ + algebraMap F E c₁ * u)
    (M : Matrix (Fin 2) (Fin 2) E) :
    M ∈ Set.range (quatToMatrixAlgHom u hu b) ↔
      Matrix.map M σ * quatIntertwinerMat b = quatIntertwinerMat b * M := by
  refine ⟨?_, fun hInt ↦ ?_⟩
  · rintro ⟨q, rfl⟩
    exact map_sigma_quatToMatrixAlgHom u hu b σ hσu q
  · have e10 := congrFun (congrFun hInt 1) 0
    simp only [quatIntertwinerMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero] at e10
    have hM11 : M 1 1 = σ (M 0 0) := by
      rw [← e10, hσ2 (M 1 1)]
    have e11 := congrFun (congrFun hInt 1) 1
    simp only [quatIntertwinerMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, one_mul, add_zero] at e11
    rcases hspan (M 0 0) with ⟨w, x, h00⟩
    rcases hspan (M 1 0) with ⟨y, z', h10⟩
    refine ⟨⟨w, x, y, -z'⟩, matrix_fin2_ext ?_ ?_ ?_ ?_⟩
    · simp only [quatToMatrixAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, h00]
    · simp only [quatToMatrixAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_neg]
      rw [← e11, h10, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hσu]
      ring
    · simp only [quatToMatrixAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_neg, h10]
      ring
    · simp only [quatToMatrixAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hM11, h00, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hσu]
      ring

/-- Split rational quaternion witness (`b = 2 ∈ N_{ℚ(i)/ℚ}(ℚ(i)ˣ)`): `ℍ[ℚ, -1, 2]` possesses a
nonzero isotropic quaternion `⟨1, 1, 1, 0⟩` of reduced norm `0`. -/
theorem exists_nonzero_normForm_zero_rat_split :
    ∃ q : ℍ[ℚ,(-1 : ℚ),(2 : ℚ)],
      q ≠ 0 ∧ QuaternionAlgebra.normForm (-1 : ℚ) 0 (2 : ℚ) q = 0 := by
  refine ⟨⟨1, 1, 1, 0⟩, ?_, ?_⟩
  · intro h
    have hre := congrArg QuaternionAlgebra.re h
    norm_num at hre
  · norm_num [QuaternionAlgebra.normForm_apply_coordinates]

/-- Nonsplit rational Hamilton quaternion separation (`b = -1 ∉ N_{ℚ(i)/ℚ}(ℚ(i)ˣ)`): every nonzero
quaternion `q : ℍ[ℚ, -1, -1]` has strictly positive reduced norm, so `ℍ[ℚ, -1, -1]` is a division
algebra with zero isotropic vectors. -/
theorem normForm_pos_of_ne_zero_hamilton_rat {q : ℍ[ℚ,(-1 : ℚ),(-1 : ℚ)]} (hq : q ≠ 0) :
    0 < QuaternionAlgebra.normForm (-1 : ℚ) 0 (-1 : ℚ) q := by
  have hformula :
      QuaternionAlgebra.normForm (-1 : ℚ) 0 (-1 : ℚ) q =
        q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    simp only [QuaternionAlgebra.normForm_apply_coordinates]
    ring
  rw [hformula]
  have hnonneg : 0 ≤ q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by positivity
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hq ?_
  have h0 : q.re ^ 2 = 0 := by
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have h1 : q.imI ^ 2 = 0 := by
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have h2 : q.imJ ^ 2 = 0 := by
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have h3 : q.imK ^ 2 = 0 := by
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  ext
  · exact sq_eq_zero_iff.mp h0
  · exact sq_eq_zero_iff.mp h1
  · exact sq_eq_zero_iff.mp h2
  · exact sq_eq_zero_iff.mp h3

-- Kernel non-vacuity check: `SL₂(ℤ)` has scalar centralizer via unipotent shears.
example : HasScalarCentralizer (Matrix.SpecialLinearGroup.toGL :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℤ) := by
  refine hasScalarCentralizer_of_unipotent_shears ?_ ?_
  · refine ⟨⟨Matrix.of ![![1, 1], ![0, 1]], by simp [Matrix.det_fin_two]⟩, ?_⟩
    ext i j
    rfl
  · refine ⟨⟨Matrix.of ![![1, 0], ![1, 1]], by simp [Matrix.det_fin_two]⟩, ?_⟩
    ext i j
    rfl

end QuaternionicDescent

end PaperLib.NumberTheory.KatoImageLgc
