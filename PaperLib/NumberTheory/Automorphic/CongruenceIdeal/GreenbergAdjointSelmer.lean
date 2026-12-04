/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.LocallyConstant.Basic
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.HidaCongruenceIdeal
public import PaperLib.NumberTheory.NumberField.CMField
public import PaperLib.NumberTheory.Selmer.Cocycle
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.AugmentationCotangent

/-!
# Refined Greenberg Ordinary Adjoint Selmer Modules and Hida–Bellaïche–Chenevier Congruence Bound

This module constructs choice-free refined Greenberg ordinary adjoint Selmer
$\mathbb{Z}_\ell$-modules on top of `HidaCongruenceIdeal`,
proves the classical Hida–Bellaïche–Chenevier congruence-ideal Selmer length theorem, derives its
converse Selmer lower bound, and proves base-case, sharpness, and joint non-vacuity theorems under
standard Lean axioms:

1. **Refined Greenberg Ordinary Adjoint Selmer Carrier**:
   We define choice-free local Galois decomposition homomorphisms `localGalHom`, the
   adjoint action `conjDivMat` on `AdjointDivMod`, and the refined Greenberg
   ordinary adjoint Selmer $\mathbb{Z}_\ell$-module `greenbergAdjointSelmer` pinned by
   ordered local residual character profiles `χ_ord` at places above $\ell$.
2. **Hida–Bellaïche–Chenevier Congruence-Ideal Selmer Length Bound**:
   We prove `hida_bellaiche_chenevier_congruence_ideal_selmer` (Hida 1988, 2004;
   Bellaïche–Chenevier 2009) over any number field and derive the converse Selmer lower bound
   `hida_congruence_selmer_lower_bound_of_pow_not_mem`.
3. **Base Cases, Sharpness Counterexamples, and Joint Non-Vacuity**:
   We prove split-product base cases, rank-zero and `DualNumber` reducedness-drop sharpness
   counterexamples, and a joint hypothesis non-vacuity witness on `CyclotomicField 4 ℚ`.

## Main declarations

* `localGalHom`, `conjDivMat`, `AdjointDivMod`,
  `specializeGL`, `IsGreenbergAdjointCocycle`,
  `greenbergAdjointCocycleSubmodule`, `greenbergAdjointSelmer`.
* `hida_bellaiche_chenevier_congruence_ideal_selmer`,
  `hida_congruence_selmer_lower_bound_of_pow_not_mem`.
* `hida_congruence_selmer_split_prod_base_case`,
  `greenbergAdjointSelmer_subsingleton_of_zero`,
  `length_greenbergAdjointSelmer_zero_eq_zero`,
  `not_hida_congruence_selmer_le_dualNumber_of_length_ne_top`,
  `cyclotomicField_four_greenbergAdjointSelmer_seven`.

## References

* H. Hida, *Congruence of cusp forms and special values of their zeta functions*,
  Invent. Math. **63** (1981), no. 2, 225–261.
* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. (2) **141**
  (1995), no. 3, 443–551.
* H. W. Lenstra Jr., *Complete intersections and Gorenstein rings*, in *Elliptic Curves,
  Modular Forms, & Fermat's Last Theorem*, International Press (1995), 99–109.
* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009).
-/

public section

open scoped BigOperators NumberField
open IsDiscreteValuationRing

namespace PaperLib.NumberTheory.Automorphic.CongruenceIdeal

/-! ### 1. Refined Greenberg Ordinary Adjoint Selmer Carrier -/

section GreenbergAdjointSelmer

/-- Choice-free continuous decomposition homomorphism `G_{E_v} →ₜ* G_E` induced by an explicit
`E`-algebra embedding `τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)`. -/
noncomputable def localGalHom {E : Type*} [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
    (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)) :
    Field.absoluteGaloisGroup (v.adicCompletion E) →ₜ* Field.absoluteGaloisGroup E :=
  let alg : Algebra (AlgebraicClosure E) (AlgebraicClosure (v.adicCompletion E)) :=
    τ.toRingHom.toAlgebra
  have hst : @IsScalarTower E (AlgebraicClosure E) (AlgebraicClosure (v.adicCompletion E))
      _ alg.toSMul _ :=
    { smul_assoc := fun r x y ↦ by
        change τ (r • x) * y = r • (τ x * y)
        rw [Algebra.smul_def, map_mul, τ.commutes, Algebra.smul_def, mul_assoc] }
  @Field.absoluteGaloisGroup.mapOfAlgebra E (v.adicCompletion E) _ _ _ alg hst

/-- Definitional unfolding of `localGalHom`. -/
theorem localGalHom_def {E : Type*} [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
    (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)) :
    localGalHom v τ =
      (let alg : Algebra (AlgebraicClosure E) (AlgebraicClosure (v.adicCompletion E)) :=
        τ.toRingHom.toAlgebra
       have hst : @IsScalarTower E (AlgebraicClosure E) (AlgebraicClosure (v.adicCompletion E))
          _ alg.toSMul _ :=
         { smul_assoc := fun r x y ↦ by
             change τ (r • x) * y = r • (τ x * y)
             rw [Algebra.smul_def, map_mul, τ.commutes, Algebra.smul_def, mul_assoc] }
       @Field.absoluteGaloisGroup.mapOfAlgebra E (v.adicCompletion E) _ _ _ alg hst) := by
  rfl

/-- Left/right conjugation action `conjDivMat u X = u • X • u⁻¹` of `u ∈ GL_r(O)` on
`Matrix (Fin r) (Fin r) (DvrDivMod O 1)` over a commutative ring `O`. -/
noncomputable def conjDivMat {O : Type*} [CommRing O] {r : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin r) O)
    (X : Matrix (Fin r) (Fin r) (DvrDivMod O 1)) :
    Matrix (Fin r) (Fin r) (DvrDivMod O 1) :=
  Matrix.of fun i j ↦ ∑ a : Fin r, ∑ b : Fin r, (u.1 i a * (u⁻¹).1 b j) • X a b

/-- Definitional unfolding of `conjDivMat`. -/
theorem conjDivMat_def {O : Type*} [CommRing O] {r : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin r) O)
    (X : Matrix (Fin r) (Fin r) (DvrDivMod O 1)) :
    conjDivMat u X =
      Matrix.of fun i j ↦ ∑ a : Fin r, ∑ b : Fin r, (u.1 i a * (u⁻¹).1 b j) • X a b := by
  rfl

/-- Identity preservation `conjDivMat 1 X = X`. -/
@[simp]
theorem conjDivMat_one {O : Type*} [CommRing O] {r : ℕ}
    (X : Matrix (Fin r) (Fin r) (DvrDivMod O 1)) :
    conjDivMat (1 : Matrix.GeneralLinearGroup (Fin r) O) X = X := by
  ext i j
  rw [conjDivMat_def, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have hjb : ¬ (b = j) := hb
      simp [hjb]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hia : ¬ (i = a) := Ne.symm ha
    simp [hia]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Multiplicativity `conjDivMat (u * v) X = conjDivMat u (conjDivMat v X)`. -/
theorem conjDivMat_mul {O : Type*} [CommRing O] {r : ℕ}
    (u v : Matrix.GeneralLinearGroup (Fin r) O)
    (X : Matrix (Fin r) (Fin r) (DvrDivMod O 1)) :
    conjDivMat (u * v) X = conjDivMat u (conjDivMat v X) := by
  ext i j
  simp only [conjDivMat, Matrix.of_apply, mul_inv_rev, Units.val_mul, Matrix.mul_apply]
  have hL : (∑ a : Fin r, ∑ b : Fin r,
      ((∑ c : Fin r, u.1 i c * v.1 c a) * ∑ d : Fin r, (v⁻¹).1 b d * (u⁻¹).1 d j) • X a b) =
      ∑ c : Fin r, ∑ d : Fin r, ∑ a : Fin r, ∑ b : Fin r,
        (u.1 i c * (u⁻¹).1 d j * (v.1 c a * (v⁻¹).1 b d)) • X a b := by
    calc _ = ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r,
          ((u.1 i c * v.1 c a) * ((v⁻¹).1 b d * (u⁻¹).1 d j)) • X a b := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum, Finset.sum_smul]
      _ = ∑ a : Fin r, ∑ c : Fin r, ∑ b : Fin r, ∑ d : Fin r,
          (u.1 i c * (u⁻¹).1 d j * (v.1 c a * (v⁻¹).1 b d)) • X a b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun d _ ↦ ?_
          congr 1
          ring
      _ = ∑ c : Fin r, ∑ a : Fin r, ∑ d : Fin r, ∑ b : Fin r,
          (u.1 i c * (u⁻¹).1 d j * (v.1 c a * (v⁻¹).1 b d)) • X a b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ ↦
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  rw [hL]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_smul]

/-- Wrapper equipping `Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1)` with the adjoint action of a
`ℤ_[ℓ]`-valued Galois representation `ρ₀ : G_E →* GL_r(ℤ_[ℓ])`. -/
@[expose]
def AdjointDivMod {E : Type*} [Field E] (ℓ : ℕ) [Fact ℓ.Prime] {r : ℕ}
    (_ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ]) : Type _ :=
  Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1)

noncomputable instance instAddCommGroupAdjointDivMod {E : Type*} [Field E] (ℓ : ℕ) [Fact ℓ.Prime]
    {r : ℕ} (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ]) :
    AddCommGroup (AdjointDivMod ℓ ρ₀) :=
  inferInstanceAs (AddCommGroup (Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1)))

noncomputable instance instModuleAdjointDivMod {E : Type*} [Field E] (ℓ : ℕ) [Fact ℓ.Prime]
    {r : ℕ} (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ]) :
    Module ℤ_[ℓ] (AdjointDivMod ℓ ρ₀) :=
  inferInstanceAs (Module ℤ_[ℓ] (Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1)))

noncomputable instance instDistribMulActionAdjointDivMod {E : Type*} [Field E] (ℓ : ℕ)
    [Fact ℓ.Prime] {r : ℕ}
    (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ]) :
    DistribMulAction (Field.absoluteGaloisGroup E) (AdjointDivMod ℓ ρ₀) where
  smul g X := conjDivMat (ρ₀ g) X
  one_smul X := by
    unfold AdjointDivMod at X
    change conjDivMat (ρ₀ 1) X = X
    rw [map_one, conjDivMat_one]
  mul_smul g h X := by
    unfold AdjointDivMod at X
    change conjDivMat (ρ₀ (g * h)) X = conjDivMat (ρ₀ g) (conjDivMat (ρ₀ h) X)
    rw [map_mul, conjDivMat_mul]
  smul_zero g := by
    change conjDivMat (ρ₀ g) (0 : Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1)) =
      (0 : Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1))
    ext i j
    simp [conjDivMat]
  smul_add g X Y := by
    unfold AdjointDivMod at X Y
    change conjDivMat (ρ₀ g) (X + Y) = conjDivMat (ρ₀ g) X + conjDivMat (ρ₀ g) Y
    ext i j
    simp [conjDivMat, smul_add, Finset.sum_add_distrib]

instance instSMulCommClassAdjointDivMod {E : Type*} [Field E] (ℓ : ℕ) [Fact ℓ.Prime] {r : ℕ}
    (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ]) :
    SMulCommClass (Field.absoluteGaloisGroup E) ℤ_[ℓ] (AdjointDivMod ℓ ρ₀) where
  smul_comm g c X := by
    unfold AdjointDivMod at X
    change conjDivMat (ρ₀ g) (c • X) = c • conjDivMat (ρ₀ g) X
    ext i j
    simp only [conjDivMat, Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_smul, smul_smul, mul_comm]

/-- Specialization `G →* GL_r(R)` of `ρ : G →* GL_r(T)` along a ring homomorphism `f : T →+* R`. -/
def specializeGL {G T R : Type*} [Group G] [CommRing T] [CommRing R] {r : ℕ}
    (f : T →+* R) (ρ : G →* Matrix.GeneralLinearGroup (Fin r) T) :
    G →* Matrix.GeneralLinearGroup (Fin r) R :=
  (Units.map (RingHom.mapMatrix f).toMonoidHom).comp ρ

/-- Definitional unfolding of `specializeGL`. -/
theorem specializeGL_def {G T R : Type*} [Group G] [CommRing T] [CommRing R] {r : ℕ}
    (f : T →+* R) (ρ : G →* Matrix.GeneralLinearGroup (Fin r) T) :
    specializeGL f ρ = (Units.map (RingHom.mapMatrix f).toMonoidHom).comp ρ := by
  rfl

/-- Underlying matrix of `specializeGL`. -/
@[simp]
theorem coe_specializeGL_apply {G T R : Type*} [Group G] [CommRing T] [CommRing R] {r : ℕ}
    (f : T →+* R) (ρ : G →* Matrix.GeneralLinearGroup (Fin r) T) (g : G) :
    (specializeGL f ρ g).1 = (ρ g).1.map f := by
  rfl

/-- **Refined Greenberg Ordinary Adjoint 1-Cocycle Predicate**:
A 1-cocycle `c : G_E → AdjointDivMod ℓ ρ₀` is continuous (`IsLocallyConstant c`), unramified
outside `S_ram` and places above `ℓ`, and satisfies Greenberg's lower-triangular ordinary condition
at all places `v | ℓ` with respect to the ordered residual character profile `χ_ord`. -/
def IsGreenbergAdjointCocycle {E : Type*} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    {r : ℕ} (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ])
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ)
    (c : Field.absoluteGaloisGroup E → AdjointDivMod ℓ ρ₀) : Prop :=
  NumberTheory.IsOneCocycle (Field.absoluteGaloisGroup E) (AdjointDivMod ℓ ρ₀) c ∧
    IsLocallyConstant c ∧
    (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), v ∉ S_ram → (ℓ : 𝓞 E) ∉ v.asIdeal →
      ∀ (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)),
        ∃ Y : AdjointDivMod ℓ ρ₀, ∀ g ∈ TauCeti.inertiaSubgroup (v.adicCompletion E),
          localGalHom v τ g • Y - Y = c (localGalHom v τ g)) ∧
    (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (hℓ : (ℓ : 𝓞 E) ∈ v.asIdeal)
      (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E))
      (u : Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ]),
        (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i j : Fin r, i < j →
          (u⁻¹ * ρ₀ (localGalHom v τ g) * u).1 i j = 0) →
        (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i : Fin r,
          (PadicInt.toZMod ((u⁻¹ * ρ₀ (localGalHom v τ g) * u).1 i i) : ZMod ℓ) =
            ((χ_ord v hℓ i g : (ZMod ℓ)ˣ) : ZMod ℓ)) →
        ∃ Y : AdjointDivMod ℓ ρ₀,
          (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i j : Fin r, i < j →
            conjDivMat u⁻¹ (c (localGalHom v τ g) - (localGalHom v τ g • Y - Y)) i j = 0) ∧
          (∀ g ∈ TauCeti.inertiaSubgroup (v.adicCompletion E), ∀ i : Fin r,
            conjDivMat u⁻¹ (c (localGalHom v τ g) - (localGalHom v τ g • Y - Y)) i i = 0))

/-- Definitional unfolding of `IsGreenbergAdjointCocycle`. -/
theorem isGreenbergAdjointCocycle_def {E : Type*} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    {r : ℕ} (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ])
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ)
    (c : Field.absoluteGaloisGroup E → AdjointDivMod ℓ ρ₀) :
    IsGreenbergAdjointCocycle ℓ S_ram ρ₀ χ_ord c ↔
      NumberTheory.IsOneCocycle (Field.absoluteGaloisGroup E) (AdjointDivMod ℓ ρ₀) c ∧
        IsLocallyConstant c ∧
        (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), v ∉ S_ram → (ℓ : 𝓞 E) ∉ v.asIdeal →
          ∀ (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)),
            ∃ Y : AdjointDivMod ℓ ρ₀, ∀ g ∈ TauCeti.inertiaSubgroup (v.adicCompletion E),
              localGalHom v τ g • Y - Y = c (localGalHom v τ g)) ∧
        (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (hℓ : (ℓ : 𝓞 E) ∈ v.asIdeal)
          (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E))
          (u : Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ]),
            (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i j : Fin r, i < j →
              (u⁻¹ * ρ₀ (localGalHom v τ g) * u).1 i j = 0) →
            (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i : Fin r,
              (PadicInt.toZMod ((u⁻¹ * ρ₀ (localGalHom v τ g) * u).1 i i) : ZMod ℓ) =
                ((χ_ord v hℓ i g : (ZMod ℓ)ˣ) : ZMod ℓ)) →
            ∃ Y : AdjointDivMod ℓ ρ₀,
              (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i j : Fin r, i < j →
                conjDivMat u⁻¹ (c (localGalHom v τ g) - (localGalHom v τ g • Y - Y)) i j = 0) ∧
              (∀ g ∈ TauCeti.inertiaSubgroup (v.adicCompletion E), ∀ i : Fin r,
                conjDivMat u⁻¹ (c (localGalHom v τ g) - (localGalHom v τ g • Y - Y)) i i = 0)) := by
  rfl

/-- The `ℤ_[ℓ]`-submodule of refined Greenberg ordinary adjoint 1-cocycles. -/
noncomputable def greenbergAdjointCocycleSubmodule {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {r : ℕ}
    (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ])
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ) :
    Submodule ℤ_[ℓ] (Field.absoluteGaloisGroup E → AdjointDivMod ℓ ρ₀) where
  carrier := {c | IsGreenbergAdjointCocycle ℓ S_ram ρ₀ χ_ord c}
  zero_mem' := by
    refine ⟨NumberTheory.isOneCocycle_zero, IsLocallyConstant.const 0, ?_, ?_⟩
    · intro v _ _ τ
      exact ⟨0, fun g _ ↦ by simp⟩
    · intro v _ τ u _ _
      refine ⟨0, fun g i j _ ↦ ?_, fun g _ i ↦ ?_⟩
      · have h0 : (0 : Field.absoluteGaloisGroup E → AdjointDivMod ℓ ρ₀) (localGalHom v τ g) -
            (localGalHom v τ g • (0 : AdjointDivMod ℓ ρ₀) - (0 : AdjointDivMod ℓ ρ₀)) =
            (0 : AdjointDivMod ℓ ρ₀) := by simp
        rw [h0]
        change conjDivMat u⁻¹ (0 : Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1)) i j = 0
        simp [conjDivMat]
      · have h0 : (0 : Field.absoluteGaloisGroup E → AdjointDivMod ℓ ρ₀) (localGalHom v τ g) -
            (localGalHom v τ g • (0 : AdjointDivMod ℓ ρ₀) - (0 : AdjointDivMod ℓ ρ₀)) =
            (0 : AdjointDivMod ℓ ρ₀) := by simp
        rw [h0]
        change conjDivMat u⁻¹ (0 : Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1)) i i = 0
        simp [conjDivMat]
  add_mem' := by
    rintro c₁ c₂ ⟨hc₁, hlc₁, hunr₁, hord₁⟩ ⟨hc₂, hlc₂, hunr₂, hord₂⟩
    refine ⟨hc₁.add hc₂, (hlc₁.prodMk hlc₂).comp (fun p ↦ p.1 + p.2), ?_, ?_⟩
    · intro v hv hℓ τ
      obtain ⟨Y₁, hY₁⟩ := hunr₁ v hv hℓ τ
      obtain ⟨Y₂, hY₂⟩ := hunr₂ v hv hℓ τ
      refine ⟨Y₁ + Y₂, fun g hg ↦ ?_⟩
      simp only [Pi.add_apply, smul_add, ← hY₁ g hg, ← hY₂ g hg]
      abel
    · intro v hℓ τ u hu hχ
      obtain ⟨Y₁, hup₁, hdiag₁⟩ := hord₁ v hℓ τ u hu hχ
      obtain ⟨Y₂, hup₂, hdiag₂⟩ := hord₂ v hℓ τ u hu hχ
      have hlin : ∀ A B : AdjointDivMod ℓ ρ₀, ∀ i j : Fin r,
          conjDivMat u⁻¹ (A + B) i j = conjDivMat u⁻¹ A i j + conjDivMat u⁻¹ B i j := by
        intro A B i j
        change ∑ p : Fin r, ∑ q : Fin r, _ • (A p q + B p q) =
          (∑ p : Fin r, ∑ q : Fin r, _ • A p q) + ∑ p : Fin r, ∑ q : Fin r, _ • B p q
        simp [smul_add, Finset.sum_add_distrib]
      refine ⟨Y₁ + Y₂, fun g i j hij ↦ ?_, fun g hg i ↦ ?_⟩
      · have hsplit :
            (c₁ + c₂) (localGalHom v τ g) - (localGalHom v τ g • (Y₁ + Y₂) - (Y₁ + Y₂)) =
              (c₁ (localGalHom v τ g) - (localGalHom v τ g • Y₁ - Y₁)) +
                (c₂ (localGalHom v τ g) - (localGalHom v τ g • Y₂ - Y₂)) := by
          simp only [Pi.add_apply, smul_add]
          abel
        rw [hsplit, hlin, hup₁ g i j hij, hup₂ g i j hij, add_zero]
      · have hsplit :
            (c₁ + c₂) (localGalHom v τ g) - (localGalHom v τ g • (Y₁ + Y₂) - (Y₁ + Y₂)) =
              (c₁ (localGalHom v τ g) - (localGalHom v τ g • Y₁ - Y₁)) +
                (c₂ (localGalHom v τ g) - (localGalHom v τ g • Y₂ - Y₂)) := by
          simp only [Pi.add_apply, smul_add]
          abel
        rw [hsplit, hlin, hdiag₁ g hg i, hdiag₂ g hg i, add_zero]
  smul_mem' := by
    rintro a c ⟨hc, hlc, hunr, hord⟩
    refine ⟨hc.smul a, hlc.comp (fun x ↦ a • x), ?_, ?_⟩
    · intro v hv hℓ τ
      obtain ⟨Y, hY⟩ := hunr v hv hℓ τ
      refine ⟨a • Y, fun g hg ↦ ?_⟩
      rw [Pi.smul_apply, smul_comm, ← smul_sub, hY g hg]
    · intro v hℓ τ u hu hχ
      obtain ⟨Y, hup, hdiag⟩ := hord v hℓ τ u hu hχ
      have hsm : ∀ A : AdjointDivMod ℓ ρ₀, ∀ i j : Fin r,
          conjDivMat u⁻¹ (a • A) i j = a • conjDivMat u⁻¹ A i j := by
        intro A i j
        change ∑ p : Fin r, ∑ q : Fin r, ((u⁻¹).1 i p * (u⁻¹⁻¹).1 q j) • (a • A p q) =
          a • ∑ p : Fin r, ∑ q : Fin r, ((u⁻¹).1 i p * (u⁻¹⁻¹).1 q j) • A p q
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [smul_smul, smul_smul, mul_comm]
      refine ⟨a • Y, fun g i j hij ↦ ?_, fun g hg i ↦ ?_⟩
      · have hsplit : (a • c) (localGalHom v τ g) - (localGalHom v τ g • (a • Y) - a • Y) =
            a • (c (localGalHom v τ g) - (localGalHom v τ g • Y - Y)) := by
          rw [Pi.smul_apply, smul_comm, ← smul_sub, ← smul_sub]
        rw [hsplit, hsm, hup g i j hij, smul_zero]
      · have hsplit : (a • c) (localGalHom v τ g) - (localGalHom v τ g • (a • Y) - a • Y) =
            a • (c (localGalHom v τ g) - (localGalHom v τ g • Y - Y)) := by
          rw [Pi.smul_apply, smul_comm, ← smul_sub, ← smul_sub]
        rw [hsplit, hsm, hdiag g hg i, smul_zero]

/-- **Refined Greenberg Ordinary Adjoint Selmer $\mathbb{Z}_\ell$-Module**:
Quotient of `greenbergAdjointCocycleSubmodule ℓ S_ram ρ₀ χ_ord` by principal 1-coboundaries. -/
@[expose]
noncomputable def greenbergAdjointSelmer (E : Type*) [Field E] [NumberField E] (ℓ : ℕ)
    [Fact ℓ.Prime] {r : ℕ} (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ])
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ) : Type _ :=
  greenbergAdjointCocycleSubmodule ℓ S_ram ρ₀ χ_ord ⧸
    (NumberTheory.oneCoboundarySubmodule ℤ_[ℓ] (Field.absoluteGaloisGroup E)
      (AdjointDivMod ℓ ρ₀)).comap (greenbergAdjointCocycleSubmodule ℓ S_ram ρ₀ χ_ord).subtype

noncomputable instance instAddCommGroupGreenbergAdjointSelmer (E : Type*) [Field E]
    [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] {r : ℕ}
    (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ])
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ) :
    AddCommGroup (greenbergAdjointSelmer E ℓ S_ram ρ₀ χ_ord) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance instModuleGreenbergAdjointSelmer (E : Type*) [Field E]
    [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] {r : ℕ}
    (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ])
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ) :
    Module ℤ_[ℓ] (greenbergAdjointSelmer E ℓ S_ram ρ₀ χ_ord) :=
  Submodule.Quotient.module _

end GreenbergAdjointSelmer

/-! ### 2. Classical Hida–Bellaïche–Chenevier Congruence-Ideal Selmer Theorem -/

section ClassicalCongruencePillars

private lemma conjDivMat_eq_leftMulDiv_rightMulDiv {O : Type*} [CommRing O] {r : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin r) O)
    (M : Matrix (Fin r) (Fin r) (DvrDivMod O 1)) :
    conjDivMat u M = leftMulDiv u.1 (rightMulDiv M (u⁻¹).1) := by
  ext i j
  simp only [conjDivMat_def, leftMulDiv_def, rightMulDiv_def, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ (smul_smul _ _ _).symm

private lemma conjDivMat_diagonal_const {O : Type*} [CommRing O] {r : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin r) O) (z : DvrDivMod O 1) :
    conjDivMat u (Matrix.diagonal fun _ : Fin r ↦ z) =
      Matrix.diagonal fun _ : Fin r ↦ z := by
  ext i j
  rw [conjDivMat_def, Matrix.of_apply]
  have hsum : (∑ a : Fin r, ∑ b : Fin r,
      (u.1 i a * (u⁻¹).1 b j) • (Matrix.diagonal (fun _ : Fin r ↦ z) a b)) =
      (∑ a : Fin r, u.1 i a * (u⁻¹).1 a j) • z := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Matrix.diagonal_apply_ne _ hba.symm]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [hsum]
  have hmul : ∑ a : Fin r, u.1 i a * (u⁻¹).1 a j =
      (1 : Matrix (Fin r) (Fin r) O) i j := by
    change (u.1 * (u⁻¹).1) i j = _
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hmul]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private noncomputable def cotangentCocycle {E : Type*} [Field E] (ℓ : ℕ) [Fact ℓ.Prime]
    {T : Type*} [CommRing T] [Algebra ℤ_[ℓ] T] (lam : T →ₐ[ℤ_[ℓ]] ℤ_[ℓ]) {r : ℕ}
    (ρ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) T)
    (f : augmentationCotangent ℤ_[ℓ] T lam →ₗ[ℤ_[ℓ]] DvrDivMod ℤ_[ℓ] 1)
    (g : Field.absoluteGaloisGroup E) :
    AdjointDivMod ℓ (specializeGL lam.toRingHom ρ) :=
  rightMulDiv ((ρ g).1.map (augmentationCotangentLift lam f))
    ((specializeGL lam.toRingHom ρ g)⁻¹).1

private lemma isOneCocycle_cotangentCocycle {E : Type*} [Field E] (ℓ : ℕ) [Fact ℓ.Prime]
    {T : Type*} [CommRing T] [Algebra ℤ_[ℓ] T] (lam : T →ₐ[ℤ_[ℓ]] ℤ_[ℓ]) {r : ℕ}
    (ρ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) T)
    (f : augmentationCotangent ℤ_[ℓ] T lam →ₗ[ℤ_[ℓ]] DvrDivMod ℤ_[ℓ] 1) :
    NumberTheory.IsOneCocycle (Field.absoluteGaloisGroup E)
      (AdjointDivMod ℓ (specializeGL lam.toRingHom ρ)) (cotangentCocycle ℓ lam ρ f) := by
  set ρ₀ := specializeGL lam.toRingHom ρ
  intro g h
  change (rightMulDiv ((ρ (g * h)).1.map (augmentationCotangentLift lam f))
      ((ρ₀ (g * h))⁻¹).1 : Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1)) =
    rightMulDiv ((ρ g).1.map (augmentationCotangentLift lam f)) ((ρ₀ g)⁻¹).1 +
      conjDivMat (ρ₀ g)
        (rightMulDiv ((ρ h).1.map (augmentationCotangentLift lam f)) ((ρ₀ h)⁻¹).1)
  simp only [map_mul, mul_inv_rev, Units.val_mul]
  rw [map_augmentationCotangentLift_mul, rightMulDiv_add_left,
    ← rightMulDiv_mul ((ρ g).1.map (augmentationCotangentLift lam f))]
  have h1 : (ρ h).1.map lam.toRingHom * (((ρ₀ h)⁻¹).1 * ((ρ₀ g)⁻¹).1) = ((ρ₀ g)⁻¹).1 := by
    calc (ρ₀ h).1 * (((ρ₀ h)⁻¹).1 * ((ρ₀ g)⁻¹).1)
        = ((ρ₀ h).1 * ((ρ₀ h)⁻¹).1) * ((ρ₀ g)⁻¹).1 := (mul_assoc _ _ _).symm
      _ = ((ρ₀ h * (ρ₀ h)⁻¹).1) * ((ρ₀ g)⁻¹).1 := rfl
      _ = ((ρ₀ g)⁻¹).1 := by rw [mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have h0g : (ρ g).1.map lam.toRingHom = (ρ₀ g).1 := rfl
  rw [h1, h0g, rightMulDiv_mul, rightMulDiv_leftMulDiv, rightMulDiv_leftMulDiv,
    ← conjDivMat_eq_leftMulDiv_rightMulDiv, add_comm]

private lemma isLocallyConstant_cotangentCocycle {E : Type*} [Field E] (ℓ : ℕ) [Fact ℓ.Prime]
    {T : Type*} [CommRing T] [Algebra ℤ_[ℓ] T] [Module.Free ℤ_[ℓ] T] [Module.Finite ℤ_[ℓ] T]
    (lam : T →ₐ[ℤ_[ℓ]] ℤ_[ℓ]) {r : ℕ}
    (ρ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) T)
    (hcont : ∀ (n : ℕ) (i j : Fin r), IsLocallyConstant fun g : Field.absoluteGaloisGroup E ↦
      Submodule.Quotient.mk
        (p := LinearMap.range (LinearMap.lsmul ℤ_[ℓ] T ((ℓ : ℤ_[ℓ]) ^ n))) ((ρ g).1 i j))
    (f : augmentationCotangent ℤ_[ℓ] T lam →ₗ[ℤ_[ℓ]] DvrDivMod ℤ_[ℓ] 1) :
    IsLocallyConstant (cotangentCocycle ℓ lam ρ f) := by
  classical
  set D_f := augmentationCotangentLift lam f
  let bT : Module.Basis (Fin (Module.finrank ℤ_[ℓ] T)) ℤ_[ℓ] T := Module.finBasis ℤ_[ℓ] T
  choose d hd using fun s ↦
    exists_pow_smul_eq_zero_dvrDivMod PadicInt.irreducible_p (D_f (bT s))
  set n : ℕ := Finset.univ.sup d
  have hann_bT : ∀ s, ((ℓ : ℤ_[ℓ]) ^ n) • D_f (bT s) = 0 := by
    intro s
    have hle : d s ≤ n := Finset.le_sup (f := d) (Finset.mem_univ s)
    have hpow : ((ℓ : ℤ_[ℓ]) ^ n) = ((ℓ : ℤ_[ℓ]) ^ (n - d s)) * ((ℓ : ℤ_[ℓ]) ^ d s) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul, hd s, smul_zero]
  have hann_T : ∀ x : T, ((ℓ : ℤ_[ℓ]) ^ n) • D_f x = 0 := by
    intro x
    conv_lhs => rw [← bT.sum_repr x]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [map_smul, smul_comm, hann_bT s, smul_zero]
  set L_n : Submodule ℤ_[ℓ] T :=
    LinearMap.range (LinearMap.lsmul ℤ_[ℓ] T ((ℓ : ℤ_[ℓ]) ^ n))
  have hker_Df : L_n ≤ LinearMap.ker D_f := by
    rintro _ ⟨x, rfl⟩
    change D_f (((ℓ : ℤ_[ℓ]) ^ n) • x) = 0
    rw [map_smul, hann_T x]
  let D_bar : (T ⧸ L_n) →ₗ[ℤ_[ℓ]] DvrDivMod ℤ_[ℓ] 1 := L_n.liftQ D_f hker_Df
  set I_n : Ideal ℤ_[ℓ] := Ideal.span {(ℓ : ℤ_[ℓ]) ^ n}
  have hker_lam : L_n ≤ LinearMap.ker (I_n.mkQ.comp lam.toLinearMap) := by
    rintro _ ⟨x, rfl⟩
    change I_n.mkQ (lam (((ℓ : ℤ_[ℓ]) ^ n) • x)) = 0
    rw [map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  let lamMod : (T ⧸ L_n) →ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ I_n) :=
    L_n.liftQ (I_n.mkQ.comp lam.toLinearMap) hker_lam
  have hker_smul : I_n ≤ LinearMap.ker (LinearMap.toSpanSingleton ℤ_[ℓ] _ D_bar) := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ ?_
    simp [D_bar, hann_T x]
  let smulMod : (ℤ_[ℓ] ⧸ I_n) →ₗ[ℤ_[ℓ]] ((T ⧸ L_n) →ₗ[ℤ_[ℓ]] DvrDivMod ℤ_[ℓ] 1) :=
    I_n.liftQ (LinearMap.toSpanSingleton ℤ_[ℓ] _ D_bar) hker_smul
  have hterm : ∀ i j k : Fin r, IsLocallyConstant fun g : Field.absoluteGaloisGroup E ↦
      ((specializeGL lam.toRingHom ρ g)⁻¹).1 k j • D_f ((ρ g).1 i k) := by
    intro i j k
    have hlc1 : IsLocallyConstant fun g : Field.absoluteGaloisGroup E ↦
        (Submodule.Quotient.mk ((ρ g).1 i k) : T ⧸ L_n) := hcont n i k
    have hlc2 : IsLocallyConstant fun g : Field.absoluteGaloisGroup E ↦
        (Submodule.Quotient.mk ((ρ g⁻¹).1 k j) : T ⧸ L_n) :=
      (hcont n k j).comp_continuous continuous_inv
    have hlc_pair : IsLocallyConstant fun g : Field.absoluteGaloisGroup E ↦
        smulMod (lamMod (Submodule.Quotient.mk ((ρ g⁻¹).1 k j)))
          (Submodule.Quotient.mk ((ρ g).1 i k)) :=
      (hlc2.prodMk hlc1).comp fun p ↦ smulMod (lamMod p.1) p.2
    convert hlc_pair using 1
    funext g
    have hinv_entry : ((specializeGL lam.toRingHom ρ g)⁻¹).1 k j = lam ((ρ g⁻¹).1 k j) := by
      rw [← map_inv]
      rfl
    rw [hinv_entry]
    rfl
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g₀
  have hall : ∀ i j k : Fin r, ∀ᶠ g in nhds g₀,
      ((specializeGL lam.toRingHom ρ g)⁻¹).1 k j • D_f ((ρ g).1 i k) =
        ((specializeGL lam.toRingHom ρ g₀)⁻¹).1 k j • D_f ((ρ g₀).1 i k) :=
    fun i j k ↦ (IsLocallyConstant.iff_eventually_eq _).mp (hterm i j k) g₀
  have hall3 : ∀ᶠ g in nhds g₀, ∀ i j k : Fin r,
      ((specializeGL lam.toRingHom ρ g)⁻¹).1 k j • D_f ((ρ g).1 i k) =
        ((specializeGL lam.toRingHom ρ g₀)⁻¹).1 k j • D_f ((ρ g₀).1 i k) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    rw [Filter.eventually_all]
    exact hall i j
  refine hall3.mono fun g hg ↦ ?_
  refine Matrix.ext fun i j ↦ ?_
  rw [cotangentCocycle, rightMulDiv_def, Matrix.of_apply, cotangentCocycle, rightMulDiv_def,
    Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ ↦ hg i j k

private lemma conjDivMat_inv_lowerTriangular_preserve {O : Type*} [CommRing O] [IsDomain O]
    {r : ℕ} (L : Matrix.GeneralLinearGroup (Fin r) O)
    (hL : ∀ i j : Fin r, i < j → L.1 i j = 0)
    (M : Matrix (Fin r) (Fin r) (DvrDivMod O 1))
    (hM_up : ∀ a b : Fin r, a < b → M a b = 0) :
    (∀ i j : Fin r, i < j → conjDivMat L⁻¹ M i j = 0) ∧
      ((∀ a : Fin r, M a a = 0) → ∀ i : Fin r, conjDivMat L⁻¹ M i i = 0) := by
  have hLinv : ∀ i j : Fin r, i < j → (L⁻¹).1 i j = 0 :=
    inv_lowerTriangular_of_lowerTriangular L hL
  refine ⟨fun i j hij ↦ ?_, fun hM_diag i ↦ ?_⟩
  · rw [conjDivMat_def, Matrix.of_apply, inv_inv]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hia : i < a
    · rw [hLinv i a hia, zero_mul, zero_smul]
    · by_cases hbj : b < j
      · rw [hL b j hbj, mul_zero, zero_smul]
      · have hab : a < b := by omega
        rw [hM_up a b hab, smul_zero]
  · rw [conjDivMat_def, Matrix.of_apply, inv_inv]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hia : i < a
    · rw [hLinv i a hia, zero_mul, zero_smul]
    · by_cases hbi : b < i
      · rw [hL b i hbi, mul_zero, zero_smul]
      · rcases lt_or_eq_of_le (show a ≤ b by omega) with hab | rfl
        · rw [hM_up a b hab, smul_zero]
        · rw [hM_diag a, smul_zero]

private lemma local_coboundary_conj_eq {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    {r : ℕ} (lam : T →ₐ[R] R)
    (f : augmentationCotangent R T lam →ₗ[R] DvrDivMod R 1)
    (u_T A_T : Matrix.GeneralLinearGroup (Fin r) T) :
    let u₀ : Matrix.GeneralLinearGroup (Fin r) R :=
      Units.map (RingHom.mapMatrix lam.toRingHom).toMonoidHom u_T
    let A₀ : Matrix.GeneralLinearGroup (Fin r) R :=
      Units.map (RingHom.mapMatrix lam.toRingHom).toMonoidHom A_T
    let Y_mat : Matrix (Fin r) (Fin r) (DvrDivMod R 1) :=
      -rightMulDiv (u_T.1.map (augmentationCotangentLift lam f)) (u₀⁻¹).1
    conjDivMat u₀⁻¹
        (rightMulDiv (A_T.1.map (augmentationCotangentLift lam f)) (A₀⁻¹).1 -
          (conjDivMat A₀ Y_mat - Y_mat)) =
      rightMulDiv (((u_T⁻¹ * A_T * u_T).1).map (augmentationCotangentLift lam f))
        (((u₀⁻¹ * A₀ * u₀)⁻¹).1) := by
  intro u₀ A₀ Y_mat
  set D_f := augmentationCotangentLift lam f
  set A' := u_T⁻¹ * A_T * u_T
  set A₀' := u₀⁻¹ * A₀ * u₀
  have hcomm : u_T.1 * A'.1 = A_T.1 * u_T.1 := by
    change (u_T * (u_T⁻¹ * A_T * u_T)).1 = (A_T * u_T).1
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have hmap_A' : A'.1.map lam.toRingHom = A₀'.1 := by
    change ((Units.map (RingHom.mapMatrix lam.toRingHom).toMonoidHom) A').1 = A₀'.1
    rw [map_mul, map_mul, map_inv]
  have hdiff := congrArg (fun M : Matrix (Fin r) (Fin r) T ↦ M.map D_f) hcomm
  rw [map_augmentationCotangentLift_mul, map_augmentationCotangentLift_mul, hmap_A'] at hdiff
  have hu₀_map : u_T.1.map lam.toRingHom = u₀.1 := rfl
  have hA_map : A_T.1.map lam.toRingHom = A₀.1 := rfl
  rw [hu₀_map, hA_map] at hdiff
  have hrmul := congrArg (fun M ↦ rightMulDiv M ((u₀⁻¹).1 * (A₀⁻¹).1)) hdiff
  rw [rightMulDiv_add_left, rightMulDiv_add_left] at hrmul
  have hm1 : (u₀⁻¹).1 * (A₀⁻¹).1 = (A₀'⁻¹).1 * (u₀⁻¹).1 := by
    change (u₀⁻¹ * A₀⁻¹).1 = ((u₀⁻¹ * A₀ * u₀)⁻¹ * u₀⁻¹).1
    congr 1
    simp [mul_inv_rev, mul_assoc]
  have hm2 : A₀'.1 * ((u₀⁻¹).1 * (A₀⁻¹).1) = (u₀⁻¹).1 := by
    change (A₀' * (u₀⁻¹ * A₀⁻¹)).1 = (u₀⁻¹).1
    congr 1
    simp [A₀', mul_assoc]
  have hm3 : u₀.1 * ((u₀⁻¹).1 * (A₀⁻¹).1) = (A₀⁻¹).1 := by
    change (u₀ * (u₀⁻¹ * A₀⁻¹)).1 = (A₀⁻¹).1
    congr 1
    simp
  have hL1 : rightMulDiv (leftMulDiv u₀.1 (A'.1.map D_f)) ((u₀⁻¹).1 * (A₀⁻¹).1) =
      conjDivMat u₀ (rightMulDiv (A'.1.map D_f) (A₀'⁻¹).1) := by
    rw [hm1, rightMulDiv_leftMulDiv, rightMulDiv_mul, conjDivMat_eq_leftMulDiv_rightMulDiv]
  have hL2 : rightMulDiv (rightMulDiv (u_T.1.map D_f) A₀'.1) ((u₀⁻¹).1 * (A₀⁻¹).1) = -Y_mat := by
    rw [← rightMulDiv_mul, hm2]
    dsimp only [Y_mat, D_f]
    rw [neg_neg]
  have hR1 : rightMulDiv (leftMulDiv A₀.1 (u_T.1.map D_f)) ((u₀⁻¹).1 * (A₀⁻¹).1) =
      -conjDivMat A₀ Y_mat := by
    have hsm : conjDivMat A₀ Y_mat = -conjDivMat A₀ (rightMulDiv (u_T.1.map D_f) (u₀⁻¹).1) := by
      dsimp only [Y_mat, D_f]
      ext i j
      simp [conjDivMat_def]
    rw [hsm, neg_neg, rightMulDiv_leftMulDiv, rightMulDiv_mul,
      conjDivMat_eq_leftMulDiv_rightMulDiv]
  have hR2 : rightMulDiv (rightMulDiv (A_T.1.map D_f) u₀.1) ((u₀⁻¹).1 * (A₀⁻¹).1) =
      rightMulDiv (A_T.1.map D_f) (A₀⁻¹).1 := by
    rw [← rightMulDiv_mul, hm3]
  change rightMulDiv (leftMulDiv u₀.1 (A'.1.map D_f)) ((u₀⁻¹).1 * (A₀⁻¹).1) +
      rightMulDiv (rightMulDiv (u_T.1.map D_f) A₀'.1) ((u₀⁻¹).1 * (A₀⁻¹).1) =
    rightMulDiv (leftMulDiv A₀.1 (u_T.1.map D_f)) ((u₀⁻¹).1 * (A₀⁻¹).1) +
      rightMulDiv (rightMulDiv (A_T.1.map D_f) u₀.1) ((u₀⁻¹).1 * (A₀⁻¹).1) at hrmul
  rw [hL1, hL2, hR1, hR2] at hrmul
  have heq_u₀ : conjDivMat u₀ (rightMulDiv (A'.1.map D_f) (A₀'⁻¹).1) =
      rightMulDiv (A_T.1.map D_f) (A₀⁻¹).1 - (conjDivMat A₀ Y_mat - Y_mat) := by
    calc conjDivMat u₀ (rightMulDiv (A'.1.map D_f) (A₀'⁻¹).1)
        = (conjDivMat u₀ (rightMulDiv (A'.1.map D_f) (A₀'⁻¹).1) + -Y_mat) + Y_mat := by abel
      _ = (-conjDivMat A₀ Y_mat + rightMulDiv (A_T.1.map D_f) (A₀⁻¹).1) + Y_mat := by rw [hrmul]
      _ = rightMulDiv (A_T.1.map D_f) (A₀⁻¹).1 - (conjDivMat A₀ Y_mat - Y_mat) := by abel
  rw [← heq_u₀, ← conjDivMat_mul, inv_mul_cancel, conjDivMat_one]

private lemma isGreenbergAdjointCocycle_cotangentCocycle {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {T : Type*} [CommRing T] [Algebra ℤ_[ℓ] T] [Module.Free ℤ_[ℓ] T]
    [Module.Finite ℤ_[ℓ] T] (lam : T →ₐ[ℤ_[ℓ]] ℤ_[ℓ]) {r : ℕ}
    (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) T)
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ)
    (hcont : ∀ (n : ℕ) (i j : Fin r), IsLocallyConstant fun g : Field.absoluteGaloisGroup E ↦
      Submodule.Quotient.mk
        (p := LinearMap.range (LinearMap.lsmul ℤ_[ℓ] T ((ℓ : ℤ_[ℓ]) ^ n))) ((ρ g).1 i j))
    (hunr : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)),
      v ∉ S_ram → (ℓ : 𝓞 E) ∉ v.asIdeal →
      ∀ (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)),
      ∀ g ∈ TauCeti.inertiaSubgroup (v.adicCompletion E), ρ (localGalHom v τ g) = 1)
    (hord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (hv : (ℓ : 𝓞 E) ∈ v.asIdeal),
      (∀ i j : Fin r, i ≠ j → χ_ord v hv i ≠ χ_ord v hv j) ∧
      ∀ (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)),
      ∃ (u : Matrix.GeneralLinearGroup (Fin r) T)
        (χ_inert : Fin r → TauCeti.inertiaSubgroup (v.adicCompletion E) →* ℤ_[ℓ]ˣ),
        (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i j : Fin r, i < j →
          (u⁻¹ * ρ (localGalHom v τ g) * u).1 i j = 0) ∧
        (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i : Fin r,
          (PadicInt.toZMod (lam ((u⁻¹ * ρ (localGalHom v τ g) * u).1 i i)) : ZMod ℓ) =
            ((χ_ord v hv i g : (ZMod ℓ)ˣ) : ZMod ℓ)) ∧
        (∀ g : TauCeti.inertiaSubgroup (v.adicCompletion E), ∀ i : Fin r,
          (u⁻¹ * ρ (localGalHom v τ g.1) * u).1 i i =
            algebraMap ℤ_[ℓ] T ((χ_inert i g : ℤ_[ℓ]ˣ) : ℤ_[ℓ])))
    (f : augmentationCotangent ℤ_[ℓ] T lam →ₗ[ℤ_[ℓ]] DvrDivMod ℤ_[ℓ] 1) :
    IsGreenbergAdjointCocycle ℓ S_ram (specializeGL lam.toRingHom ρ) χ_ord
      (cotangentCocycle ℓ lam ρ f) := by
  set ρ₀ := specializeGL lam.toRingHom ρ
  set D_f := augmentationCotangentLift lam f
  refine ⟨isOneCocycle_cotangentCocycle ℓ lam ρ f,
    isLocallyConstant_cotangentCocycle ℓ lam ρ hcont f, ?_, ?_⟩
  · intro v hv hℓv τ
    refine ⟨0, fun g hg ↦ ?_⟩
    have hρ1 : ρ (localGalHom v τ g) = 1 := hunr v hv hℓv τ g hg
    simp only [smul_zero, sub_self, cotangentCocycle, hρ1, Units.val_one,
      map_augmentationCotangentLift_one, rightMulDiv_zero_left]
    rfl
  · intro v hv τ u hu_low hu_diag
    obtain ⟨hχ_dist, hord_τ⟩ := hord v hv
    obtain ⟨u_T, χ_inert, huT_low, huT_diag, huT_inert⟩ := hord_τ τ
    let u₀ : Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ] :=
      Units.map (RingHom.mapMatrix lam.toRingHom).toMonoidHom u_T
    let Y_mat : Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1) :=
      -rightMulDiv (u_T.1.map D_f) (u₀⁻¹).1
    let Y : AdjointDivMod ℓ ρ₀ := Y_mat
    have hu₀_entry : ∀ g : Field.absoluteGaloisGroup (v.adicCompletion E),
        ∀ i j : Fin r, (u₀⁻¹ * ρ₀ (localGalHom v τ g) * u₀).1 i j =
          lam ((u_T⁻¹ * ρ (localGalHom v τ g) * u_T).1 i j) := by
      intro g i j
      have hhom : u₀⁻¹ * ρ₀ (localGalHom v τ g) * u₀ =
          Units.map (RingHom.mapMatrix lam.toRingHom).toMonoidHom
            (u_T⁻¹ * ρ (localGalHom v τ g) * u_T) := by
        rw [map_mul, map_mul, map_inv]
        rfl
      rw [hhom]
      rfl
    have hu₀_low : ∀ g : Field.absoluteGaloisGroup (v.adicCompletion E),
        ∀ i j : Fin r, i < j → (u₀⁻¹ * ρ₀ (localGalHom v τ g) * u₀).1 i j = 0 := by
      intro g i j hij
      rw [hu₀_entry g i j, huT_low g i j hij, map_zero]
    have hu₀_diag : ∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i : Fin r,
        (PadicInt.toZMod ((u₀⁻¹ * ρ₀ (localGalHom v τ g) * u₀).1 i i) : ZMod ℓ) =
          ((χ_ord v hv i g : (ZMod ℓ)ˣ) : ZMod ℓ) := by
      intro g i
      rw [hu₀_entry g i i, huT_diag g i]
    let L : Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ] := u₀⁻¹ * u
    have hinter : ∀ g : Field.absoluteGaloisGroup (v.adicCompletion E),
        (u₀⁻¹ * ρ₀ (localGalHom v τ g) * u₀).1 * L.1 =
          L.1 * (u⁻¹ * ρ₀ (localGalHom v τ g) * u).1 := by
      intro g
      change ((u₀⁻¹ * ρ₀ (localGalHom v τ g) * u₀) * (u₀⁻¹ * u)).1 =
        ((u₀⁻¹ * u) * (u⁻¹ * ρ₀ (localGalHom v τ g) * u)).1
      congr 1
      simp [mul_assoc]
    have hL_low : ∀ i j : Fin r, i < j → L.1 i j = 0 :=
      lowerTriangular_of_intertwine PadicInt.toZMod
        (fun g ↦ (u₀⁻¹ * ρ₀ (localGalHom v τ g) * u₀).1)
        (fun g ↦ (u⁻¹ * ρ₀ (localGalHom v τ g) * u).1)
        L.1 (χ_ord v hv) hu₀_low hu_low hu₀_diag hu_diag hχ_dist hinter
    have hu_inv_eq : u⁻¹ = L⁻¹ * u₀⁻¹ := by
      simp [L, mul_inv_rev, mul_assoc]
    let Z_mat (g : Field.absoluteGaloisGroup (v.adicCompletion E)) :
        Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1) :=
      cotangentCocycle ℓ lam ρ f (localGalHom v τ g) - (localGalHom v τ g • Y - Y)
    have hZ_conj : ∀ g : Field.absoluteGaloisGroup (v.adicCompletion E),
        conjDivMat u₀⁻¹ (Z_mat g) =
          rightMulDiv (((u_T⁻¹ * ρ (localGalHom v τ g) * u_T).1).map D_f)
            (((u₀⁻¹ * ρ₀ (localGalHom v τ g) * u₀)⁻¹).1) :=
      fun g ↦ local_coboundary_conj_eq lam f u_T (ρ (localGalHom v τ g))
    have hbase_up : ∀ g : Field.absoluteGaloisGroup (v.adicCompletion E),
        ∀ a b : Fin r, a < b → conjDivMat u₀⁻¹ (Z_mat g) a b = 0 := by
      intro g a b hab
      rw [hZ_conj g, rightMulDiv_def, Matrix.of_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.map_apply]
      by_cases hak : a < k
      · rw [huT_low g a k hak, map_zero, smul_zero]
      · have hkb : k < b := by omega
        have hinv_g : ((u₀⁻¹ * ρ₀ (localGalHom v τ g) * u₀)⁻¹).1 k b =
            (u₀⁻¹ * ρ₀ (localGalHom v τ g⁻¹) * u₀).1 k b := by
          rw [map_inv, map_inv]
          simp [mul_inv_rev, mul_assoc]
        rw [hinv_g, hu₀_low g⁻¹ k b hkb, zero_smul]
    have hbase_diag : ∀ g ∈ TauCeti.inertiaSubgroup (v.adicCompletion E),
        ∀ a : Fin r, conjDivMat u₀⁻¹ (Z_mat g) a a = 0 := by
      intro g hg a
      rw [hZ_conj g, rightMulDiv_def, Matrix.of_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.map_apply]
      rcases lt_trichotomy a k with hak | rfl | hka
      · rw [huT_low g a k hak, map_zero, smul_zero]
      · rw [huT_inert ⟨g, hg⟩ a, augmentationCotangentLift_algebraMap, smul_zero]
      · have hinv_g : ((u₀⁻¹ * ρ₀ (localGalHom v τ g) * u₀)⁻¹).1 k a =
            (u₀⁻¹ * ρ₀ (localGalHom v τ g⁻¹) * u₀).1 k a := by
          rw [map_inv, map_inv]
          simp [mul_inv_rev, mul_assoc]
        rw [hinv_g, hu₀_low g⁻¹ k a hka, zero_smul]
    refine ⟨Y, fun g i j hij ↦ ?_, fun g hg i ↦ ?_⟩
    · change conjDivMat u⁻¹ (Z_mat g) i j = 0
      rw [hu_inv_eq, conjDivMat_mul]
      exact (conjDivMat_inv_lowerTriangular_preserve L hL_low _ (hbase_up g)).1 i j hij
    · change conjDivMat u⁻¹ (Z_mat g) i i = 0
      rw [hu_inv_eq, conjDivMat_mul]
      exact (conjDivMat_inv_lowerTriangular_preserve L hL_low _ (hbase_up g)).2
        (hbase_diag g hg) i

/-- **Hida & Bellaïche–Chenevier Congruence-Ideal Selmer Length Bound**
(H. Hida, *Ann. Sci. Éc. Norm. Supér.* (4) 21 (1988), 545–613, Theorem 5.13 & *p-Adic Automorphic
Forms on Shimura Varieties*, Springer Monogr. Math. (2004), Ch. 7; J. Bellaïche and G. Chenevier,
*Astérisque* 324 (2009), Theorem 1.5.5, Theorem 1.5.6 & Ch. 7):
Let `E` be a number field, `2 < ℓ` an odd prime, `T` a reduced finite free `ℤ_[ℓ]`-algebra with
augmentation `lam : T →ₐ[ℤ_[ℓ]] ℤ_[ℓ]`, `1 ≤ r` with `¬ ℓ ∣ r`, and `ρ : G_E →* GL_r(T)` a
`ℤ_[ℓ]`-adic continuous trace-generating representation that is residually absolutely irreducible,
unramified outside `S_ram ∪ {v | ℓ}`, and `G_{E_v}`-distinguished lower-triangular ordinary at all
`v | ℓ` with ordered residual character profile `χ_ord` and `ℤ_[ℓ]`-constant inertia diagonal.
Then the `ℤ_[ℓ]`-length of `ℤ_[ℓ] ⧸ hidaCongruenceIdeal ℤ_[ℓ] T lam` is bounded above by the
`ℤ_[ℓ]`-length of `greenbergAdjointSelmer E ℓ S_ram (specializeGL lam.toRingHom ρ) χ_ord`. -/
theorem hida_bellaiche_chenevier_congruence_ideal_selmer
    (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 2 < ℓ)
    (T : Type*) [CommRing T] [IsReduced T] [Algebra ℤ_[ℓ] T] [Module.Free ℤ_[ℓ] T]
    [Module.Finite ℤ_[ℓ] T] (lam : T →ₐ[ℤ_[ℓ]] ℤ_[ℓ]) {r : ℕ} (hr : 1 ≤ r) (hrℓ : ¬ ℓ ∣ r)
    (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) T)
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ)
    (hcont : ∀ (n : ℕ) (i j : Fin r), IsLocallyConstant fun g : Field.absoluteGaloisGroup E ↦
      Submodule.Quotient.mk
        (p := LinearMap.range (LinearMap.lsmul ℤ_[ℓ] T ((ℓ : ℤ_[ℓ]) ^ n))) ((ρ g).1 i j))
    (hgen : Algebra.adjoin ℤ_[ℓ]
      (Set.range fun g : Field.absoluteGaloisGroup E ↦ Matrix.trace (ρ g).1) = ⊤)
    (hirr : Submodule.span (ZMod ℓ) (Set.range fun g : Field.absoluteGaloisGroup E ↦
      (ρ g).1.map ((PadicInt.toZMod (p := ℓ)).comp lam.toRingHom)) = ⊤)
    (hunr : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)),
      v ∉ S_ram → (ℓ : 𝓞 E) ∉ v.asIdeal →
      ∀ (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)),
      ∀ g ∈ TauCeti.inertiaSubgroup (v.adicCompletion E), ρ (localGalHom v τ g) = 1)
    (hord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (hv : (ℓ : 𝓞 E) ∈ v.asIdeal),
      (∀ i j : Fin r, i ≠ j → χ_ord v hv i ≠ χ_ord v hv j) ∧
      ∀ (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)),
      ∃ (u : Matrix.GeneralLinearGroup (Fin r) T)
        (χ_inert : Fin r → TauCeti.inertiaSubgroup (v.adicCompletion E) →* ℤ_[ℓ]ˣ),
        (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i j : Fin r, i < j →
          (u⁻¹ * ρ (localGalHom v τ g) * u).1 i j = 0) ∧
        (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i : Fin r,
          (PadicInt.toZMod (lam ((u⁻¹ * ρ (localGalHom v τ g) * u).1 i i)) : ZMod ℓ) =
            ((χ_ord v hv i g : (ZMod ℓ)ˣ) : ZMod ℓ)) ∧
        (∀ g : TauCeti.inertiaSubgroup (v.adicCompletion E), ∀ i : Fin r,
          (u⁻¹ * ρ (localGalHom v τ g.1) * u).1 i i =
            algebraMap ℤ_[ℓ] T ((χ_inert i g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))) :
    Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ hidaCongruenceIdeal ℤ_[ℓ] T lam) ≤
      Module.length ℤ_[ℓ]
        (greenbergAdjointSelmer E ℓ S_ram (specializeGL lam.toRingHom ρ) χ_ord) := by
  classical
  set ρ₀ := specializeGL lam.toRingHom ρ
  have hwiles : Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ hidaCongruenceIdeal ℤ_[ℓ] T lam) ≤
      Module.length ℤ_[ℓ] (augmentationCotangent ℤ_[ℓ] T lam) :=
    wiles_lenstra_congruence_length_le_cotangent ℤ_[ℓ] T lam
  have hNoeth : IsNoetherian ℤ_[ℓ] T :=
    isNoetherian_of_linearEquiv (Module.finBasis ℤ_[ℓ] T).repr.symm
  have _ : Module.Finite ℤ_[ℓ] ((RingHom.ker lam.toRingHom).restrictScalars ℤ_[ℓ]) :=
    Module.Finite.iff_fg.mpr (hNoeth.noetherian _)
  have _ : Module.Finite ℤ_[ℓ] (augmentationCotangent ℤ_[ℓ] T lam) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hpont : Module.length ℤ_[ℓ] (augmentationCotangent ℤ_[ℓ] T lam) ≤
      Module.length ℤ_[ℓ] (augmentationCotangent ℤ_[ℓ] T lam →ₗ[ℤ_[ℓ]] DvrDivMod ℤ_[ℓ] 1) :=
    length_le_hom_dvrDivMod (augmentationCotangent ℤ_[ℓ] T lam)
  let toCocycle : (augmentationCotangent ℤ_[ℓ] T lam →ₗ[ℤ_[ℓ]] DvrDivMod ℤ_[ℓ] 1) →ₗ[ℤ_[ℓ]]
      greenbergAdjointCocycleSubmodule ℓ S_ram ρ₀ χ_ord :=
    { toFun := fun f ↦ ⟨cotangentCocycle ℓ lam ρ f,
        isGreenbergAdjointCocycle_cotangentCocycle ℓ lam S_ram ρ χ_ord hcont hunr hord f⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext <| funext fun g ↦ by
        have hmap : (ρ g).1.map (augmentationCotangentLift lam (f₁ + f₂)) =
            (ρ g).1.map (augmentationCotangentLift lam f₁) +
              (ρ g).1.map (augmentationCotangentLift lam f₂) := by
          ext a b
          simp [augmentationCotangentLift_def]
          rfl
        change rightMulDiv ((ρ g).1.map (augmentationCotangentLift lam (f₁ + f₂)))
            ((ρ₀ g)⁻¹).1 =
          rightMulDiv ((ρ g).1.map (augmentationCotangentLift lam f₁)) ((ρ₀ g)⁻¹).1 +
            rightMulDiv ((ρ g).1.map (augmentationCotangentLift lam f₂)) ((ρ₀ g)⁻¹).1
        rw [hmap, rightMulDiv_add_left]
      map_smul' := fun c f ↦ Subtype.ext <| funext fun g ↦ by
        have hmap : (ρ g).1.map (augmentationCotangentLift lam (c • f)) =
            c • (ρ g).1.map (augmentationCotangentLift lam f) := by
          ext a b
          simp [augmentationCotangentLift_def]
          rfl
        change rightMulDiv ((ρ g).1.map (augmentationCotangentLift lam (c • f)))
            ((ρ₀ g)⁻¹).1 =
          c • rightMulDiv ((ρ g).1.map (augmentationCotangentLift lam f)) ((ρ₀ g)⁻¹).1
        rw [hmap, rightMulDiv_smul_left] }
  let Φ : (augmentationCotangent ℤ_[ℓ] T lam →ₗ[ℤ_[ℓ]] DvrDivMod ℤ_[ℓ] 1) →ₗ[ℤ_[ℓ]]
      greenbergAdjointSelmer E ℓ S_ram ρ₀ χ_ord :=
    (Submodule.mkQ _).comp toCocycle
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    change Submodule.mkQ _ (toCocycle f) = 0 at hf
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, NumberTheory.mem_oneCoboundarySubmodule_iff] at hf
    obtain ⟨B, hB⟩ := hf
    have hr_zmod : (PadicInt.toZMod (r : ℤ_[ℓ]) : ZMod ℓ) ≠ 0 := by
      rw [map_natCast]
      exact (ZMod.natCast_eq_zero_iff r ℓ).not.mpr hrℓ
    have hr_unit : IsUnit (r : ℤ_[ℓ]) := by
      apply IsLocalRing.notMem_maximalIdeal.mp
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact hr_zmod
    set D_f := augmentationCotangentLift lam f
    let B_mat : Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1) := B
    let B₀_mat : Matrix (Fin r) (Fin r) (DvrDivMod ℤ_[ℓ] 1) :=
      B_mat - Matrix.diagonal fun _ : Fin r ↦ (↑hr_unit.unit⁻¹ : ℤ_[ℓ]) • B_mat.trace
    have hB₀ : ∀ g : Field.absoluteGaloisGroup E,
        conjDivMat (ρ₀ g) B₀_mat - B₀_mat = rightMulDiv ((ρ g).1.map D_f) ((ρ₀ g)⁻¹).1 := by
      intro g
      have hsub : conjDivMat (ρ₀ g) B₀_mat = conjDivMat (ρ₀ g) B_mat -
          conjDivMat (ρ₀ g)
            (Matrix.diagonal fun _ : Fin r ↦ (↑hr_unit.unit⁻¹ : ℤ_[ℓ]) • B_mat.trace) := by
        ext i j
        simp [B₀_mat, conjDivMat_def, smul_sub, Finset.sum_sub_distrib]
      rw [hsub, conjDivMat_diagonal_const]
      have hbg : conjDivMat (ρ₀ g) B_mat - B_mat = rightMulDiv ((ρ g).1.map D_f) ((ρ₀ g)⁻¹).1 :=
        congrFun hB g
      calc (conjDivMat (ρ₀ g) B_mat -
            Matrix.diagonal fun _ : Fin r ↦ (↑hr_unit.unit⁻¹ : ℤ_[ℓ]) • B_mat.trace) - B₀_mat
          = conjDivMat (ρ₀ g) B_mat - B_mat := by dsimp [B₀_mat]; abel
        _ = rightMulDiv ((ρ g).1.map D_f) ((ρ₀ g)⁻¹).1 := hbg
    have htr_zero : ∀ g : Field.absoluteGaloisGroup E, D_f (Matrix.trace (ρ g).1) = 0 := by
      intro g
      have hrm := congrArg (fun M ↦ rightMulDiv M (ρ₀ g).1) (hB₀ g).symm
      have hL : rightMulDiv (rightMulDiv ((ρ g).1.map D_f) ((ρ₀ g)⁻¹).1) (ρ₀ g).1 =
          (ρ g).1.map D_f := by
        rw [← rightMulDiv_mul]
        have hmul_one : ((ρ₀ g)⁻¹).1 * (ρ₀ g).1 = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [hmul_one, rightMulDiv_one]
      have hR : rightMulDiv (conjDivMat (ρ₀ g) B₀_mat - B₀_mat) (ρ₀ g).1 =
          leftMulDiv (ρ₀ g).1 B₀_mat - rightMulDiv B₀_mat (ρ₀ g).1 := by
        rw [rightMulDiv_sub_left]
        congr 1
        rw [conjDivMat_eq_leftMulDiv_rightMulDiv, ← rightMulDiv_leftMulDiv, ← rightMulDiv_mul]
        have hmul_one : ((ρ₀ g)⁻¹).1 * (ρ₀ g).1 = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [hmul_one, rightMulDiv_one]
      rw [hL, hR] at hrm
      have htr := congrArg Matrix.trace hrm
      rw [trace_leftMulDiv_sub_rightMulDiv] at htr
      have hmap_tr : ((ρ g).1.map D_f).trace = D_f (Matrix.trace (ρ g).1) := by
        simp [Matrix.trace, Matrix.diag, map_sum]
      rwa [← hmap_tr]
    let S_mod : Submodule (ZMod ℓ) (Matrix (Fin r) (Fin r) (ZMod ℓ)) :=
      { carrier := {M | ∃ u : T, D_f u = 0 ∧ PadicInt.toZMod (lam u) = M.trace}
        zero_mem' := ⟨0, map_zero D_f, by simp⟩
        add_mem' := by
          rintro M₁ M₂ ⟨u₁, hu₁, htr₁⟩ ⟨u₂, hu₂, htr₂⟩
          exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂, add_zero],
            by rw [map_add, map_add, htr₁, htr₂, Matrix.trace_add]⟩
        smul_mem' := by
          rintro c M ⟨u, hu, htr⟩
          obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective PadicInt.toZMod c
          refine ⟨a • u, by rw [map_smul, hu, smul_zero], ?_⟩
          rw [map_smul, smul_eq_mul, map_mul, htr, Matrix.trace_smul, smul_eq_mul] }
    have htop_le_S : ⊤ ≤ S_mod := by
      rw [← hirr, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      refine ⟨Matrix.trace (ρ g).1, htr_zero g, ?_⟩
      simp [Matrix.trace, Matrix.diag, map_sum]
    let i₀ : Fin r := ⟨0, hr⟩
    have hE₀₀_mem : Matrix.single i₀ i₀ (1 : ZMod ℓ) ∈ S_mod := htop_le_S trivial
    obtain ⟨u_tr, hu_Df, hu_zmod⟩ := hE₀₀_mem
    have hE₀₀_tr : (Matrix.single i₀ i₀ (1 : ZMod ℓ)).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji
        have hij : ¬ (i₀ = j) := Ne.symm hji
        simp [Matrix.single, hij]
      · intro hi₀
        exact absurd (Finset.mem_univ i₀) hi₀
    rw [hE₀₀_tr] at hu_zmod
    have hone_ne_zero : (1 : ZMod ℓ) ≠ 0 := by
      intro h10
      have hdvd : ℓ ∣ 1 := (ZMod.natCast_eq_zero_iff 1 ℓ).mp (by rw [Nat.cast_one]; exact h10)
      exact not_le_of_gt (Nat.one_lt_two.trans hℓ) (Nat.le_of_dvd Nat.one_pos hdvd)
    have hu_unit : IsUnit (lam u_tr) := by
      apply IsLocalRing.notMem_maximalIdeal.mp
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hu_zmod]
      exact hone_ne_zero
    obtain ⟨v_u, hv_u⟩ := hu_unit
    have hDf_one : D_f 1 = 0 := by
      have hmul1 : D_f (u_tr * 1) = lam u_tr • D_f 1 + lam 1 • D_f u_tr :=
        augmentationCotangentLift_mul lam f u_tr 1
      rw [mul_one, hu_Df, smul_zero, add_zero] at hmul1
      have hsm0 : lam u_tr • D_f 1 = 0 := hmul1.symm
      have hinv_u : (↑v_u⁻¹ : ℤ_[ℓ]) * lam u_tr = 1 := by
        rw [← hv_u, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc D_f 1 = (1 : ℤ_[ℓ]) • D_f 1 := (one_smul _ _).symm
        _ = ((↑v_u⁻¹ : ℤ_[ℓ]) * lam u_tr) • D_f 1 := by rw [hinv_u]
        _ = (↑v_u⁻¹ : ℤ_[ℓ]) • (lam u_tr • D_f 1) := mul_smul _ _ _
        _ = 0 := by rw [hsm0, smul_zero]
    let A_ker : Subalgebra ℤ_[ℓ] T :=
      { carrier := {x : T | D_f x = 0}
        mul_mem' := fun {x y} hx hy ↦ by
          change D_f (x * y) = 0
          rw [augmentationCotangentLift_mul, hx, hy, smul_zero, smul_zero, add_zero]
        one_mem' := hDf_one
        add_mem' := fun {x y} hx hy ↦ by
          change D_f (x + y) = 0
          rw [map_add, hx, hy, add_zero]
        zero_mem' := map_zero D_f
        algebraMap_mem' := fun a ↦ by
          change D_f (algebraMap ℤ_[ℓ] T a) = 0
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hDf_one, smul_zero] }
    have htop_le_A : ⊤ ≤ A_ker := by
      rw [← hgen, Algebra.adjoin_le_iff]
      rintro _ ⟨g, rfl⟩
      exact htr_zero g
    have hDf_zero : D_f = 0 := LinearMap.ext fun x ↦ htop_le_A (Algebra.mem_top (x := x))
    exact (augmentationCotangentLift_eq_zero_iff lam f).mp hDf_zero
  exact hwiles.trans (hpont.trans (Module.length_le_of_injective Φ hΦ_inj))

end ClassicalCongruencePillars

/-! ### 3. Converse Selmer Lower Bound -/

section ConverseSelmerLowerBound

/-- **Converse Selmer Lower Bound from Non-Trivial Congruence Modulus**:
Under the hypotheses of `hida_bellaiche_chenevier_congruence_ideal_selmer`, if `(ℓ : ℤ_[ℓ]) ^ k`
does not lie in `hidaCongruenceIdeal ℤ_[ℓ] T lam`, then the refined Greenberg ordinary adjoint
Selmer module has `ℤ_[ℓ]`-length strictly greater than `k`. -/
theorem hida_congruence_selmer_lower_bound_of_pow_not_mem
    (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 2 < ℓ)
    (T : Type*) [CommRing T] [IsReduced T] [Algebra ℤ_[ℓ] T] [Module.Free ℤ_[ℓ] T]
    [Module.Finite ℤ_[ℓ] T] (lam : T →ₐ[ℤ_[ℓ]] ℤ_[ℓ]) {r : ℕ} (hr : 1 ≤ r) (hrℓ : ¬ ℓ ∣ r)
    (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) T)
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ)
    (hcont : ∀ (n : ℕ) (i j : Fin r), IsLocallyConstant fun g : Field.absoluteGaloisGroup E ↦
      Submodule.Quotient.mk
        (p := LinearMap.range (LinearMap.lsmul ℤ_[ℓ] T ((ℓ : ℤ_[ℓ]) ^ n))) ((ρ g).1 i j))
    (hgen : Algebra.adjoin ℤ_[ℓ]
      (Set.range fun g : Field.absoluteGaloisGroup E ↦ Matrix.trace (ρ g).1) = ⊤)
    (hirr : Submodule.span (ZMod ℓ) (Set.range fun g : Field.absoluteGaloisGroup E ↦
      (ρ g).1.map ((PadicInt.toZMod (p := ℓ)).comp lam.toRingHom)) = ⊤)
    (hunr : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)),
      v ∉ S_ram → (ℓ : 𝓞 E) ∉ v.asIdeal →
      ∀ (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)),
      ∀ g ∈ TauCeti.inertiaSubgroup (v.adicCompletion E), ρ (localGalHom v τ g) = 1)
    (hord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (hv : (ℓ : 𝓞 E) ∈ v.asIdeal),
      (∀ i j : Fin r, i ≠ j → χ_ord v hv i ≠ χ_ord v hv j) ∧
      ∀ (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)),
      ∃ (u : Matrix.GeneralLinearGroup (Fin r) T)
        (χ_inert : Fin r → TauCeti.inertiaSubgroup (v.adicCompletion E) →* ℤ_[ℓ]ˣ),
        (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i j : Fin r, i < j →
          (u⁻¹ * ρ (localGalHom v τ g) * u).1 i j = 0) ∧
        (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i : Fin r,
          (PadicInt.toZMod (lam ((u⁻¹ * ρ (localGalHom v τ g) * u).1 i i)) : ZMod ℓ) =
            ((χ_ord v hv i g : (ZMod ℓ)ˣ) : ZMod ℓ)) ∧
        (∀ g : TauCeti.inertiaSubgroup (v.adicCompletion E), ∀ i : Fin r,
          (u⁻¹ * ρ (localGalHom v τ g.1) * u).1 i i =
            algebraMap ℤ_[ℓ] T ((χ_inert i g : ℤ_[ℓ]ˣ) : ℤ_[ℓ])))
    {k : ℕ} (hk : ((ℓ : ℤ_[ℓ]) ^ k) ∉ hidaCongruenceIdeal ℤ_[ℓ] T lam) :
    (k : ℕ∞) <
      Module.length ℤ_[ℓ]
        (greenbergAdjointSelmer E ℓ S_ram (specializeGL lam.toRingHom ρ) χ_ord) := by
  have hmain := hida_bellaiche_chenevier_congruence_ideal_selmer E ℓ hℓ T lam hr hrℓ S_ram ρ
    χ_ord hcont hgen hirr hunr hord
  set I := hidaCongruenceIdeal ℤ_[ℓ] T lam
  rcases eq_or_ne I ⊥ with hbot | hI_ne_bot
  · have htop_len : Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ I) = ⊤ := by
      rw [hbot]
      have hinj : Function.Injective (⊥ : Ideal ℤ_[ℓ]).mkQ := by
        rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]
      exact top_le_iff.mp (dvr_length_self_eq_top ℤ_[ℓ] ▸
        Module.length_le_of_injective (⊥ : Ideal ℤ_[ℓ]).mkQ hinj)
    rw [htop_len] at hmain
    rw [top_le_iff.mp hmain]
    exact ENat.natCast_lt_top k
  · obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal I
    have ha_ne : a ≠ 0 := by
      rintro rfl
      rw [Submodule.span_zero_singleton] at ha
      exact hI_ne_bot ha
    have ha_eq : I = Ideal.span {a} := ha
    rw [ha_eq] at hk hmain
    have hnot_dvd : ¬ (a ∣ (ℓ : ℤ_[ℓ]) ^ k) := by
      rw [← Ideal.mem_span_singleton]
      exact hk
    have hlt_val : addVal ℤ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ k) < addVal ℤ_[ℓ] a := by
      by_contra hge
      push Not at hge
      exact hnot_dvd (addVal_le_iff_dvd.mp hge)
    have hval_ℓ : addVal ℤ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ k) = (k : ℕ∞) := by
      rw [addVal_pow, addVal_uniformizer PadicInt.irreducible_p]
      simp
    have hlen_a : Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {a}) = addVal ℤ_[ℓ] a :=
      Ring.ord_eq_addVal a
    have _ := ha_ne
    rw [hval_ℓ, ← hlen_a] at hlt_val
    exact lt_of_lt_of_le hlt_val hmain

end ConverseSelmerLowerBound

/-! ### 4. Unmarked Base Cases, Sharpness Counterexamples, and Joint Non-Vacuity Witness -/

section BaseSharpnessAndNonVacuity

/-- **Unmarked Base Case (Split Direct-Product Congruence-to-Selmer Inequality)**:
For `T = ℤ_[ℓ] × ℤ_[ℓ]` with first projection `AlgHom.fst ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ]`, the congruence-ideal
Selmer inequality holds unconditionally under standard Lean axioms. -/
theorem hida_congruence_selmer_split_prod_base_case
    (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] {r : ℕ}
    (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) (ℤ_[ℓ] × ℤ_[ℓ]))
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ) :
    Module.length ℤ_[ℓ]
        (ℤ_[ℓ] ⧸ hidaCongruenceIdeal ℤ_[ℓ] (ℤ_[ℓ] × ℤ_[ℓ]) (AlgHom.fst ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ])) ≤
      Module.length ℤ_[ℓ]
        (greenbergAdjointSelmer E ℓ S_ram
          (specializeGL (AlgHom.fst ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ]).toRingHom ρ) χ_ord) := by
  rw [length_quot_hidaCongruenceIdeal_fst_prod_eq_zero]
  exact zero_le

/-- At rank `r = 0`, `AdjointDivMod ℓ ρ₀` is `Subsingleton`, hence `greenbergAdjointSelmer` is
`Subsingleton`. -/
theorem greenbergAdjointSelmer_subsingleton_of_zero
    (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin 0) ℤ_[ℓ])
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin 0 → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ) :
    Subsingleton (greenbergAdjointSelmer E ℓ S_ram ρ₀ χ_ord) := by
  have _ : Subsingleton (AdjointDivMod ℓ ρ₀) :=
    inferInstanceAs (Subsingleton (Matrix (Fin 0) (Fin 0) (DvrDivMod ℤ_[ℓ] 1)))
  have _ : Subsingleton (Field.absoluteGaloisGroup E → AdjointDivMod ℓ ρ₀) := inferInstance
  have _ : Subsingleton (greenbergAdjointCocycleSubmodule ℓ S_ram ρ₀ χ_ord) := inferInstance
  exact ⟨fun x y ↦ Submodule.Quotient.induction_on _ x fun a ↦
    Submodule.Quotient.induction_on _ y fun b ↦
      congrArg Submodule.Quotient.mk (Subsingleton.elim a b)⟩

/-- At rank `r = 0`, `greenbergAdjointSelmer` has `ℤ_[ℓ]`-module length `0`. -/
theorem length_greenbergAdjointSelmer_zero_eq_zero
    (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin 0) ℤ_[ℓ])
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin 0 → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ) :
    Module.length ℤ_[ℓ] (greenbergAdjointSelmer E ℓ S_ram ρ₀ χ_ord) = 0 := by
  have := greenbergAdjointSelmer_subsingleton_of_zero E ℓ S_ram ρ₀ χ_ord
  exact Module.length_eq_zero_iff.mpr this

/-- **Unmarked Sharpness Counterexample (Dropping `[IsReduced T]` Refutes Selmer Bound)**:
Whenever `greenbergAdjointSelmer E ℓ S_ram ρ₀ χ_ord` has finite `ℤ_[ℓ]`-length (for example
unconditionally at `r = 0` via `length_greenbergAdjointSelmer_zero_eq_zero`), replacing `T` by the
non-reduced finite free `ℤ_[ℓ]`-algebra `DualNumber ℤ_[ℓ]` forces the congruence quotient length to
equal `⊤`, strictly refuting `Module.length(ℤ_[ℓ] ⧸ η) ≤ Module.length(Selmer)`. -/
theorem not_hida_congruence_selmer_le_dualNumber_of_length_ne_top
    (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] {r : ℕ}
    (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ])
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ)
    (hfin : Module.length ℤ_[ℓ] (greenbergAdjointSelmer E ℓ S_ram ρ₀ χ_ord) ≠ ⊤) :
    ¬ (Module.length ℤ_[ℓ]
        (ℤ_[ℓ] ⧸ hidaCongruenceIdeal ℤ_[ℓ] (DualNumber ℤ_[ℓ])
          (TrivSqZeroExt.fstHom ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ])) ≤
      Module.length ℤ_[ℓ] (greenbergAdjointSelmer E ℓ S_ram ρ₀ χ_ord)) := by
  rw [length_quot_hidaCongruenceIdeal_dualNumber_eq_top, top_le_iff]
  exact hfin

/-- **Gaussian-Rational Joint Hypothesis Instantiation at $\ell = 7$**:
Establishes that `E = CyclotomicField 4 ℚ` is an abelian Galois CM number field of discriminant
magnitude `4` admitting a height-one prime ideal `w` of prime norm `13 ≥ 7` unramified over `ℚ`, and
that the trivial rank-`1` representation `ρ = 1` with `χ_ord = 1` over `T = ℤ_[7]` at `S_ram = ∅`
jointly satisfies all continuity, trace-generation, residual spanning, unramified, and distinguished
ordinary hypotheses of `hida_bellaiche_chenevier_congruence_ideal_selmer`. -/
theorem cyclotomicField_four_greenbergAdjointSelmer_seven :
    let E := CyclotomicField 4 ℚ
    have : Fact (Nat.Prime 7) := ⟨Nat.prime_def_lt'.mpr ⟨by omega, fun m _ _ ↦ by
      rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with
        rfl | rfl | rfl | rfl | rfl <;> omega⟩⟩
    let ρ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin 1) ℤ_[7] := 1
    let χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (7 : 𝓞 E) ∈ v.asIdeal →
      Fin 1 → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod 7)ˣ := fun _ _ _ ↦ 1
    NumberField.IsCMField E ∧
      IsAbelianGalois ℚ E ∧
      (NumberField.discr E).natAbs = 4 ∧
      (∃ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
        Ideal.absNorm w.asIdeal = 13 ∧
        (Ideal.absNorm w.asIdeal).Prime ∧
        7 ≤ Ideal.absNorm w.asIdeal ∧
        Nat.Coprime (Ideal.absNorm w.asIdeal) 1 ∧
        ¬ ((Ideal.absNorm w.asIdeal : ℤ) ∣ NumberField.discr E)) ∧
      (∀ (n : ℕ) (i j : Fin 1), IsLocallyConstant fun g : Field.absoluteGaloisGroup E ↦
        Submodule.Quotient.mk
          (p := LinearMap.range (LinearMap.lsmul ℤ_[7] ℤ_[7] ((7 : ℤ_[7]) ^ n)))
          ((ρ g).1 i j)) ∧
      Algebra.adjoin ℤ_[7]
        (Set.range fun g : Field.absoluteGaloisGroup E ↦ Matrix.trace (ρ g).1) = ⊤ ∧
      Submodule.span (ZMod 7) (Set.range fun g : Field.absoluteGaloisGroup E ↦
        (ρ g).1.map ((PadicInt.toZMod (p := 7)).comp (AlgHom.id ℤ_[7] ℤ_[7]).toRingHom)) = ⊤ ∧
      (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)),
        v ∉ (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E))) →
        (7 : 𝓞 E) ∉ v.asIdeal →
        ∀ (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)),
        ∀ g ∈ TauCeti.inertiaSubgroup (v.adicCompletion E), ρ (localGalHom v τ g) = 1) ∧
      (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (hv : (7 : 𝓞 E) ∈ v.asIdeal),
        (∀ i j : Fin 1, i ≠ j → χ_ord v hv i ≠ χ_ord v hv j) ∧
        ∀ (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)),
        ∃ (u : Matrix.GeneralLinearGroup (Fin 1) ℤ_[7])
          (χ_inert : Fin 1 → TauCeti.inertiaSubgroup (v.adicCompletion E) →* ℤ_[7]ˣ),
          (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i j : Fin 1, i < j →
            (u⁻¹ * ρ (localGalHom v τ g) * u).1 i j = 0) ∧
          (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i : Fin 1,
            (PadicInt.toZMod
              (AlgHom.id ℤ_[7] ℤ_[7] ((u⁻¹ * ρ (localGalHom v τ g) * u).1 i i)) : ZMod 7) =
                ((χ_ord v hv i g : (ZMod 7)ˣ) : ZMod 7)) ∧
          (∀ g : TauCeti.inertiaSubgroup (v.adicCompletion E), ∀ i : Fin 1,
            (u⁻¹ * ρ (localGalHom v τ g.1) * u).1 i i =
              algebraMap ℤ_[7] ℤ_[7] ((χ_inert i g : ℤ_[7]ˣ) : ℤ_[7]))) := by
  let E := CyclotomicField 4 ℚ
  have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have _ : IsCyclotomicExtension ({4} : Set ℕ) ℚ E :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hirr4 : Irreducible (Polynomial.cyclotomic 4 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by omega)
  have hcm : NumberField.IsCMField E := NumberField.IsCMField.of_cyclotomicField 4 (by omega)
  have _ : IsGalois ℚ E := IsCyclotomicExtension.isGalois {4} ℚ E
  have _ : IsMulCommutative (E ≃ₐ[ℚ] E) :=
    ⟨⟨fun f g ↦ (IsCyclotomicExtension.autEquivPow E hirr4).injective
      (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hab : IsAbelianGalois ℚ E := { }
  have hdiscr_abs : (NumberField.discr E).natAbs = 4 := by
    have hpf : (4 : ℕ).primeFactors = {2} := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.primeFactors_pow _ (by omega),
        Nat.Prime.primeFactors Nat.prime_two]
    rw [IsCyclotomicExtension.Rat.natAbs_discr 4 E, hpf]
    simp only [Finset.prod_singleton]
    have htot4 : Nat.totient 4 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.totient_prime_pow Nat.prime_two (by omega)]
      norm_num
    rw [htot4]
    norm_num
  refine ⟨hcm, hab, hdiscr_abs, ?_, ?_⟩
  · let ζ : E := IsCyclotomicExtension.zeta 4 ℚ E
    have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ E
    have hζ_sq : ζ ^ 2 = -1 := by
      have h4 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by
        calc (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = ζ ^ 4 - 1 := by ring
          _ = 1 - 1 := by rw [hζ.pow_eq_one]
          _ = 0 := sub_self 1
      have hne1 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      rcases mul_eq_zero.mp h4 with hsub | hadd
      · exact absurd (sub_eq_zero.mp hsub) hne1
      · exact eq_neg_of_add_eq_zero_left hadd
    have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral (by omega)
    let ζO : 𝓞 E := ⟨ζ, hζ_int⟩
    let α : 𝓞 E := 2 + 3 * ζO
    have hnorm_α : Algebra.norm ℚ (α : E) = 13 := by
      apply (algebraMap ℚ E).injective
      rw [Algebra.norm_eq_prod_automorphisms ℚ (α : E)]
      rw [← (IsCyclotomicExtension.autEquivPow E hirr4).symm.toEquiv.prod_comp]
      have huniv : (Finset.univ : Finset (ZMod 4)ˣ) = {1, -1} := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases u with ⟨a, b, hab, _⟩
        have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by
          have _ := a.val_lt; omega
        rcases ha with h0 | h1 | h2 | h3
        · have ha0 : a = 0 := by rw [← ZMod.natCast_zmod_val a, h0]; rfl
          rw [ha0, zero_mul] at hab
          exact absurd (show (0 : ℕ) = 1 from congrArg ZMod.val hab) (by omega)
        · left; exact Units.ext (by change a = 1; rw [← ZMod.natCast_zmod_val a, h1]; rfl)
        · have ha2 : a = 2 := by rw [← ZMod.natCast_zmod_val a, h2]; rfl
          rw [ha2] at hab
          have hm : (2 : ZMod 4) * ((2 : ZMod 4) * b) = (2 : ZMod 4) * 1 :=
            congrArg ((2 : ZMod 4) * ·) hab
          rw [← mul_assoc, show (2 : ZMod 4) * 2 = 0 from rfl, zero_mul, mul_one] at hm
          exact absurd (show (0 : ℕ) = 2 from congrArg ZMod.val hm) (by omega)
        · right; exact Units.ext (by change a = -1; rw [← ZMod.natCast_zmod_val a, h3]; rfl)
      have hne : (1 : (ZMod 4)ˣ) ≠ -1 := fun h ↦
        absurd (show (1 : ℕ) = 3 from congrArg (fun u : (ZMod 4)ˣ ↦ (u : ZMod 4).val) h) (by omega)
      rw [huniv, Finset.prod_pair hne]
      have hαE : (α : E) = 2 + 3 * ζ := rfl
      rw [hαE]
      simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, map_add, map_ofNat, map_mul]
      have hv1 : ((1 : (ZMod 4)ˣ) : ZMod 4).val = 1 := rfl
      have hvm1 : ((-1 : (ZMod 4)ˣ) : ZMod 4).val = 3 := rfl
      have h1_zeta : (IsCyclotomicExtension.autEquivPow E hirr4).symm 1 ζ = ζ ^ 1 := by
        dsimp only [ζ]
        rw [IsCyclotomicExtension.autEquivPow_symm_apply_zeta E hirr4, hv1]
      have hm1_zeta : (IsCyclotomicExtension.autEquivPow E hirr4).symm (-1) ζ = ζ ^ 3 := by
        dsimp only [ζ]
        rw [IsCyclotomicExtension.autEquivPow_symm_apply_zeta E hirr4, hvm1]
      rw [h1_zeta, hm1_zeta, pow_one]
      have hζ3 : ζ ^ 3 = -ζ := by
        calc ζ ^ 3 = ζ ^ 2 * ζ := by ring
          _ = -1 * ζ := by rw [hζ_sq]
          _ = -ζ := by ring
      rw [hζ3]
      calc (2 + 3 * ζ) * (2 + 3 * -ζ) = 4 - 9 * ζ ^ 2 := by ring
        _ = 4 - 9 * (-1) := by rw [hζ_sq]
        _ = (algebraMap ℚ E) 13 := by norm_num
    have hnorm_int : Algebra.norm ℤ α = 13 := by
      have hq : (Algebra.norm ℤ α : ℚ) = 13 := by
        rw [Algebra.coe_norm_int, hnorm_α]
      exact_mod_cast hq
    have habs_span : Ideal.absNorm (Ideal.span ({α} : Set (𝓞 E))) = 13 := by
      rw [Ideal.absNorm_span_singleton, hnorm_int]
      rfl
    have hspan_ne_top : Ideal.span ({α} : Set (𝓞 E)) ≠ ⊤ := by
      intro htop
      rw [htop, Ideal.absNorm_top] at habs_span
      omega
    obtain ⟨w, hw_le⟩ :=
      (IsDedekindDomain.HeightOneSpectrum.ideal_ne_top_iff_exists
        (NumberField.RingOfIntegers.not_isField E) _).mp hspan_ne_top
    have hdvd13 : Ideal.absNorm w.asIdeal ∣ 13 := by
      rw [← habs_span]
      exact Ideal.absNorm_dvd_absNorm_of_le hw_le
    have hw_ne_one : Ideal.absNorm w.asIdeal ≠ 1 :=
      mt Ideal.absNorm_eq_one_iff.mp w.isPrime.ne_top
    have hw_eq13 : Ideal.absNorm w.asIdeal = 13 :=
      ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp hdvd13).resolve_left hw_ne_one
    have hnot_dvd_discr : ¬ ((13 : ℤ) ∣ NumberField.discr E) := fun h13 ↦ by
      have h13_nat : 13 ∣ (NumberField.discr E).natAbs := Int.natCast_dvd.mp h13
      rw [hdiscr_abs] at h13_nat
      omega
    refine ⟨w, hw_eq13, ?_, ?_, ?_, ?_⟩
    · rw [hw_eq13]
      norm_num
    · rw [hw_eq13]
      omega
    · exact Nat.coprime_one_right _
    · rw [hw_eq13]
      exact hnot_dvd_discr
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n i j
      simp only [MonoidHom.one_apply, Units.val_one]
      exact IsLocallyConstant.const _
    · rw [eq_top_iff]
      intro x _
      have h1 : (1 : ℤ_[7]) ∈ Set.range
          (fun g : Field.absoluteGaloisGroup E ↦
            Matrix.trace ((1 : Field.absoluteGaloisGroup E →*
              Matrix.GeneralLinearGroup (Fin 1) ℤ_[7]) g).1) :=
        ⟨1, by simp⟩
      have hx : x = algebraMap ℤ_[7] ℤ_[7] x * 1 := by simp
      rw [hx]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ x) (Algebra.subset_adjoin h1)
    · rw [eq_top_iff]
      intro M _
      have h1 : (1 : Matrix (Fin 1) (Fin 1) (ZMod 7)) ∈ Set.range
          (fun g : Field.absoluteGaloisGroup E ↦
            ((1 : Field.absoluteGaloisGroup E →*
              Matrix.GeneralLinearGroup (Fin 1) ℤ_[7]) g).1.map
              ((PadicInt.toZMod (p := 7)).comp (AlgHom.id ℤ_[7] ℤ_[7]).toRingHom)) :=
        ⟨1, by ext i j; fin_cases i; fin_cases j; simp⟩
      have hM : M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) (ZMod 7)) := by
        ext i j
        fin_cases i
        fin_cases j
        simp
      rw [hM]
      exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
    · intro _ _ _ _ _ _
      rfl
    · intro _ _
      refine ⟨fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)), fun _ ↦ ⟨1, fun _ ↦ 1, ?_⟩⟩
      refine ⟨fun _ i j hij ↦ by omega, fun _ i ↦ ?_, fun _ i ↦ ?_⟩
      · fin_cases i
        simp
      · fin_cases i
        simp

end BaseSharpnessAndNonVacuity

end PaperLib.NumberTheory.Automorphic.CongruenceIdeal
