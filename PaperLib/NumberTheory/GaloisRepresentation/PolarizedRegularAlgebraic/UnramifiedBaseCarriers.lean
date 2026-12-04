/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Langlands.SatakeParameter
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Cyclic Base Change and Minuscule `GL_n` Satake Trace Carriers

Under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), this module
provides coweight power base-change homomorphisms, Weyl-invariant spherical base change,
Kottwitz minuscule Satake evaluation, split-CM contragredient matching, and Picard `GL_3`
base-change trace evaluations.
-/

public section

open scoped HeckeCosetModule

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.UnramifiedBase

/-! ### 4. Unramified Cyclic Base Change and Minuscule `GL_n` Kottwitz Satake Traces -/

section UnramifiedBaseChangeCore

/-- The `r`-th power coweight endomorphism `ν ↦ ν ^ r` on a commutative monoid `Λ`. -/
@[expose] def powMonoidHom (Λ : Type*) [CommMonoid Λ] (r : ℕ) : Λ →* Λ where
  toFun ν := ν ^ r
  map_one' := one_pow r
  map_mul' ν₁ ν₂ := mul_pow ν₁ ν₂ r

/-- Pointwise evaluation of `powMonoidHom`. -/
@[simp, grind =] theorem powMonoidHom_apply {Λ : Type*} [CommMonoid Λ] (r : ℕ) (ν : Λ) :
    powMonoidHom Λ r ν = ν ^ r := rfl

/-- At `r = 1`, `powMonoidHom Λ 1` is the identity monoid homomorphism. -/
@[simp] theorem powMonoidHom_one (Λ : Type*) [CommMonoid Λ] :
    powMonoidHom Λ 1 = MonoidHom.id Λ := by
  ext ν
  exact pow_one ν

/-- Multiplicative tower law `powMonoidHom Λ (r * s) = (powMonoidHom Λ r).comp (powMonoidHom Λ s)`.
-/
theorem powMonoidHom_mul (Λ : Type*) [CommMonoid Λ] (r s : ℕ) :
    powMonoidHom Λ (r * s) = (powMonoidHom Λ r).comp (powMonoidHom Λ s) := by
  ext ν
  change ν ^ (r * s) = (ν ^ s) ^ r
  rw [Nat.mul_comm, pow_mul]

/-- The `R`-algebra endomorphism `B_r : MonoidAlgebra R Λ →ₐ[R] MonoidAlgebra R Λ` induced by
the `r`-th power coweight map `ν ↦ ν ^ r`. -/
@[expose] noncomputable def coweightBaseChangeAlgHom (R Λ : Type*) [CommSemiring R] [CommMonoid Λ]
    (r : ℕ) : MonoidAlgebra R Λ →ₐ[R] MonoidAlgebra R Λ :=
  MonoidAlgebra.mapDomainAlgHom R R (powMonoidHom Λ r)

/-- Definitional unfolding of `coweightBaseChangeAlgHom`. -/
theorem coweightBaseChangeAlgHom_def {R Λ : Type*} [CommSemiring R] [CommMonoid Λ] (r : ℕ) :
    coweightBaseChangeAlgHom R Λ r = MonoidAlgebra.mapDomainAlgHom R R (powMonoidHom Λ r) := rfl

/-- Action of `coweightBaseChangeAlgHom` on a single monomial `MonoidAlgebra.single ν a`. -/
@[simp, grind =] theorem coweightBaseChangeAlgHom_single {R Λ : Type*} [CommSemiring R]
    [CommMonoid Λ] (r : ℕ) (ν : Λ) (a : R) :
    coweightBaseChangeAlgHom R Λ r (MonoidAlgebra.single ν a) =
      MonoidAlgebra.single (ν ^ r) a := by
  simp [coweightBaseChangeAlgHom_def]

/-- At degree `r = 1`, `coweightBaseChangeAlgHom R Λ 1` is the identity `R`-algebra map. -/
@[simp] theorem coweightBaseChangeAlgHom_one {R Λ : Type*} [CommSemiring R] [CommMonoid Λ] :
    coweightBaseChangeAlgHom R Λ 1 = AlgHom.id R (MonoidAlgebra R Λ) := by
  refine MonoidAlgebra.algHom_ext (fun _ ↦ ?_) (AlgHom.ext fun _ ↦ by simp)
  simp

/-- Semigroup composition law for `coweightBaseChangeAlgHom`. -/
theorem coweightBaseChangeAlgHom_mul {R Λ : Type*} [CommSemiring R] [CommMonoid Λ] (r s : ℕ) :
    coweightBaseChangeAlgHom R Λ (r * s) =
      (coweightBaseChangeAlgHom R Λ r).comp (coweightBaseChangeAlgHom R Λ s) := by
  refine MonoidAlgebra.algHom_ext (fun ν ↦ ?_) (AlgHom.ext fun _ ↦ by simp)
  simp only [coweightBaseChangeAlgHom_single, AlgHom.comp_apply]
  exact congrArg (fun x ↦ MonoidAlgebra.single x 1) (by rw [Nat.mul_comm, pow_mul])

/-- Weyl-automorphism equivariance of `coweightBaseChangeAlgHom` on `MonoidAlgebra R Λ`. -/
theorem domCongr_coweightBaseChangeAlgHom {W R Λ : Type*} [Group W] [CommSemiring R] [CommMonoid Λ]
    [MulDistribMulAction W Λ] (w : W) (r : ℕ) (p : MonoidAlgebra R Λ) :
    MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv Λ w)
        (coweightBaseChangeAlgHom R Λ r p) =
      coweightBaseChangeAlgHom R Λ r
        (MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv Λ w) p) := by
  have hhom :
      (MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv Λ w)).toAlgHom.comp
        (coweightBaseChangeAlgHom R Λ r) =
      (coweightBaseChangeAlgHom R Λ r).comp
        (MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv Λ w)).toAlgHom := by
    refine MonoidAlgebra.algHom_ext (fun _ ↦ ?_) (AlgHom.ext fun _ ↦ by simp)
    simp [smul_pow']
  exact AlgHom.congr_fun hhom p

/-- `coweightBaseChangeAlgHom` maps `HeckeCosetModule.wInvariantSubalgebra W R Λ` into itself. -/
theorem coweightBaseChangeAlgHom_mem_wInvariantSubalgebra {W R Λ : Type*} [Group W] [CommSemiring R]
    [CommMonoid Λ] [MulDistribMulAction W Λ] (r : ℕ) {p : MonoidAlgebra R Λ}
    (hp : p ∈ HeckeCosetModule.wInvariantSubalgebra W R Λ) :
    coweightBaseChangeAlgHom R Λ r p ∈ HeckeCosetModule.wInvariantSubalgebra W R Λ := by
  rw [HeckeCosetModule.mem_wInvariantSubalgebra_domCongr] at hp ⊢
  intro w
  rw [domCongr_coweightBaseChangeAlgHom, hp w]

/-- **Unramified degree-`r` base-change `R`-algebra homomorphism**
`b_r : R[Λ]^W →ₐ[R] R[Λ]^W`. -/
@[expose] noncomputable def unramifiedBaseChangeHom (W R Λ : Type*) [Group W] [CommSemiring R]
    [CommMonoid Λ] [MulDistribMulAction W Λ] (r : ℕ) :
    HeckeCosetModule.wInvariantSubalgebra W R Λ →ₐ[R]
      HeckeCosetModule.wInvariantSubalgebra W R Λ :=
  ((coweightBaseChangeAlgHom R Λ r).comp
    (HeckeCosetModule.wInvariantSubalgebra W R Λ).val).codRestrict
    (HeckeCosetModule.wInvariantSubalgebra W R Λ)
    fun p ↦ coweightBaseChangeAlgHom_mem_wInvariantSubalgebra r p.2

/-- Coercion of `unramifiedBaseChangeHom W R Λ r p` to `MonoidAlgebra R Λ`. -/
@[simp, grind =] theorem coe_unramifiedBaseChangeHom_apply {W R Λ : Type*} [Group W]
    [CommSemiring R] [CommMonoid Λ] [MulDistribMulAction W Λ] (r : ℕ)
    (p : HeckeCosetModule.wInvariantSubalgebra W R Λ) :
    (unramifiedBaseChangeHom W R Λ r p : MonoidAlgebra R Λ) =
      coweightBaseChangeAlgHom R Λ r p.1 := rfl

/-- Degree-`1` identity law `b_1 = id` on `R[Λ]^W`. -/
@[simp] theorem unramifiedBaseChangeHom_one {W R Λ : Type*} [Group W] [CommSemiring R]
    [CommMonoid Λ] [MulDistribMulAction W Λ] :
    unramifiedBaseChangeHom W R Λ 1 =
      AlgHom.id R (HeckeCosetModule.wInvariantSubalgebra W R Λ) := by
  apply AlgHom.ext
  intro p
  apply Subtype.ext
  simp

/-- Multiplicative tower law `b_{r * s} = b_r ∘ b_s` on `R[Λ]^W`. -/
theorem unramifiedBaseChangeHom_mul {W R Λ : Type*} [Group W] [CommSemiring R] [CommMonoid Λ]
    [MulDistribMulAction W Λ] (r s : ℕ) :
    unramifiedBaseChangeHom W R Λ (r * s) =
      (unramifiedBaseChangeHom W R Λ r).comp (unramifiedBaseChangeHom W R Λ s) := by
  apply AlgHom.ext
  intro p
  apply Subtype.ext
  change coweightBaseChangeAlgHom R Λ (r * s) p.1 =
    coweightBaseChangeAlgHom R Λ r (coweightBaseChangeAlgHom R Λ s p.1)
  rw [coweightBaseChangeAlgHom_mul]
  rfl

/-- **Spherical unramified base-change `R`-algebra homomorphism**
`b_r^sph = S_1⁻¹ ∘ b_r ∘ S_r : 𝕋 (⊤ : Submonoid G_r) K_r R →ₐ[R] 𝕋 (⊤ : Submonoid G_1) K_1 R`. -/
@[expose] noncomputable def sphericalBaseChangeHom
    {G_r G_1 W Λ R : Type*} [Group G_r] [Group G_1] {K_r : Subgroup G_r} {K_1 : Subgroup G_1}
    [IsHeckeTriple (⊤ : Submonoid G_r) K_r K_r] [IsHeckeTriple (⊤ : Submonoid G_1) K_1 K_1]
    [Group W] [CommMonoid Λ] [MulDistribMulAction W Λ] [CommSemiring R]
    (S_r : 𝕋 (⊤ : Submonoid G_r) K_r R ≃ₐ[R] HeckeCosetModule.wInvariantSubalgebra W R Λ)
    (S_1 : 𝕋 (⊤ : Submonoid G_1) K_1 R ≃ₐ[R] HeckeCosetModule.wInvariantSubalgebra W R Λ)
    (r : ℕ) :
    𝕋 (⊤ : Submonoid G_r) K_r R →ₐ[R] 𝕋 (⊤ : Submonoid G_1) K_1 R :=
  HeckeCosetModule.sphericalHeckeTransfer S_r S_1 (unramifiedBaseChangeHom W R Λ r)

/-- Pointwise evaluation of `sphericalBaseChangeHom`. -/
@[simp, grind =] theorem sphericalBaseChangeHom_apply
    {G_r G_1 W Λ R : Type*} [Group G_r] [Group G_1] {K_r : Subgroup G_r} {K_1 : Subgroup G_1}
    [IsHeckeTriple (⊤ : Submonoid G_r) K_r K_r] [IsHeckeTriple (⊤ : Submonoid G_1) K_1 K_1]
    [Group W] [CommMonoid Λ] [MulDistribMulAction W Λ] [CommSemiring R]
    (S_r : 𝕋 (⊤ : Submonoid G_r) K_r R ≃ₐ[R] HeckeCosetModule.wInvariantSubalgebra W R Λ)
    (S_1 : 𝕋 (⊤ : Submonoid G_1) K_1 R ≃ₐ[R] HeckeCosetModule.wInvariantSubalgebra W R Λ)
    (r : ℕ) (f : 𝕋 (⊤ : Submonoid G_r) K_r R) :
    sphericalBaseChangeHom S_r S_1 r f = S_1.symm (unramifiedBaseChangeHom W R Λ r (S_r f)) := by
  rw [sphericalBaseChangeHom, HeckeCosetModule.sphericalHeckeTransfer_apply]

/-- `W`-equivariance of the `r`-th power operation on dual-torus characters `Λ →* Sˣ`. -/
@[simp] theorem wOrbitChar_pow {W Λ S : Type*} [Group W] [CommMonoid Λ] [MulDistribMulAction W Λ]
    [CommMonoid S] (w : W) (χ : Λ →* Sˣ) (r : ℕ) :
    HeckeCosetModule.wOrbitChar w (χ ^ r) = (HeckeCosetModule.wOrbitChar w χ) ^ r := by
  ext _
  simp

/-- **Frobenius `r`-th power map on Satake parameters** `Sat_W(Λ, S) → Sat_W(Λ, S)`. -/
@[expose] noncomputable def satakeParameterPow (W Λ S : Type*) [Group W] [CommMonoid Λ]
    [MulDistribMulAction W Λ] [CommMonoid S] (r : ℕ)
    (s : HeckeCosetModule.SatakeParameter W Λ S) :
    HeckeCosetModule.SatakeParameter W Λ S :=
  HeckeCosetModule.SatakeParameter.mk (W := W)
    ((HeckeCosetModule.SatakeParameter.surjective_mk (W := W) (Λ := Λ) (S := S) s).choose ^ r)

/-- Evaluation of `satakeParameterPow` on a quotient class `SatakeParameter.mk χ`. -/
@[simp, grind =] theorem satakeParameterPow_mk {W Λ S : Type*} [Group W] [CommMonoid Λ]
    [MulDistribMulAction W Λ] [CommMonoid S] (r : ℕ) (χ : Λ →* Sˣ) :
    satakeParameterPow W Λ S r (HeckeCosetModule.SatakeParameter.mk (W := W) χ) =
      HeckeCosetModule.SatakeParameter.mk (W := W) (χ ^ r) := by
  have hspec :=
    (HeckeCosetModule.SatakeParameter.surjective_mk (W := W) (Λ := Λ) (S := S)
      (HeckeCosetModule.SatakeParameter.mk (W := W) χ)).choose_spec
  obtain ⟨w, hw⟩ := HeckeCosetModule.SatakeParameter.mk_eq_mk_iff.mp hspec
  exact HeckeCosetModule.SatakeParameter.mk_eq_mk_iff.mpr
    ⟨w, by rw [wOrbitChar_pow, hw]⟩

/-- **Dual-torus power adjointness**: precomposing `wOrbitAlgHom R χ` with
`unramifiedBaseChangeHom W R Λ r` equals `wOrbitAlgHom R (χ ^ r)`. -/
@[simp] theorem wOrbitAlgHom_unramifiedBaseChangeHom {W Λ R S : Type*} [Group W] [CommMonoid Λ]
    [MulDistribMulAction W Λ] [CommSemiring R] [CommSemiring S] [Algebra R S]
    (χ : Λ →* Sˣ) (r : ℕ) :
    (HeckeCosetModule.wOrbitAlgHom R (W := W) χ).comp (unramifiedBaseChangeHom W R Λ r) =
      HeckeCosetModule.wOrbitAlgHom R (W := W) (χ ^ r) := by
  ext p
  have hlift :
      (MonoidAlgebra.lift R S Λ ((Units.coeHom S).comp χ)).comp
        (coweightBaseChangeAlgHom R Λ r) =
      MonoidAlgebra.lift R S Λ ((Units.coeHom S).comp (χ ^ r)) := by
    refine MonoidAlgebra.algHom_ext (fun _ ↦ ?_) (AlgHom.ext fun _ ↦ by simp)
    simp [map_pow]
  rw [AlgHom.comp_apply, HeckeCosetModule.wOrbitAlgHom_apply,
    coe_unramifiedBaseChangeHom_apply, ← AlgHom.comp_apply, hlift,
    HeckeCosetModule.wOrbitAlgHom_apply]

/-- Pointwise form of `wOrbitAlgHom_unramifiedBaseChangeHom`. -/
@[grind =] theorem wOrbitAlgHom_unramifiedBaseChangeHom_apply {W Λ R S : Type*} [Group W]
    [CommMonoid Λ] [MulDistribMulAction W Λ] [CommSemiring R] [CommSemiring S] [Algebra R S]
    (χ : Λ →* Sˣ) (r : ℕ) (p : HeckeCosetModule.wInvariantSubalgebra W R Λ) :
    HeckeCosetModule.wOrbitAlgHom R (W := W) χ (unramifiedBaseChangeHom W R Λ r p) =
      HeckeCosetModule.wOrbitAlgHom R (W := W) (χ ^ r) p :=
  AlgHom.congr_fun (wOrbitAlgHom_unramifiedBaseChangeHom χ r) p

/-- **Minuscule Kottwitz Satake test element** `Φ_{μ, qHalfPow} = qHalfPow • orbitSum W R μ`
in `HeckeCosetModule.wInvariantSubalgebra W R Λ`. -/
@[expose] noncomputable def kottwitzMinusculeSatake (W : Type*) [Group W] [Finite W]
    {R Λ : Type*} [CommSemiring R] [CommMonoid Λ] [MulDistribMulAction W Λ]
    (μ : Λ) (qHalfPow : R) :
    HeckeCosetModule.wInvariantSubalgebra W R Λ :=
  qHalfPow • HeckeCosetModule.orbitSum W R μ

/-- Definitional unfolding of `kottwitzMinusculeSatake`. -/
theorem kottwitzMinusculeSatake_def (W : Type*) [Group W] [Finite W]
    {R Λ : Type*} [CommSemiring R] [CommMonoid Λ] [MulDistribMulAction W Λ]
    (μ : Λ) (qHalfPow : R) :
    kottwitzMinusculeSatake W μ qHalfPow = qHalfPow • HeckeCosetModule.orbitSum W R μ := rfl

/-- **Degree-`r` unramified base change of the minuscule Kottwitz Satake element**
`Φ_{r, μ, qHalfPow} = b_r(Φ_{μ, qHalfPow}) ∈ R[Λ]^W`. -/
@[expose] noncomputable def baseChangeKottwitzMinuscule (W : Type*) [Group W] [Finite W]
    {R Λ : Type*} [CommSemiring R] [CommMonoid Λ] [MulDistribMulAction W Λ]
    (r : ℕ) (μ : Λ) (qHalfPow : R) :
    HeckeCosetModule.wInvariantSubalgebra W R Λ :=
  unramifiedBaseChangeHom W R Λ r (kottwitzMinusculeSatake W μ qHalfPow)

/-- Definitional unfolding of `baseChangeKottwitzMinuscule`. -/
theorem baseChangeKottwitzMinuscule_def (W : Type*) [Group W] [Finite W]
    {R Λ : Type*} [CommSemiring R] [CommMonoid Λ] [MulDistribMulAction W Λ]
    (r : ℕ) (μ : Λ) (qHalfPow : R) :
    baseChangeKottwitzMinuscule W r μ qHalfPow =
      unramifiedBaseChangeHom W R Λ r (kottwitzMinusculeSatake W μ qHalfPow) := rfl

/-- **Spherical Kottwitz test element** `φ_{μ, qHalfPow} = S_r⁻¹(Φ_{μ, qHalfPow})`. -/
@[expose] noncomputable def sphericalKottwitzTestElem {W R Λ G_r : Type*} [Group W] [Finite W]
    [CommSemiring R] [CommMonoid Λ] [MulDistribMulAction W Λ] [Group G_r] {K_r : Subgroup G_r}
    [IsHeckeTriple (⊤ : Submonoid G_r) K_r K_r]
    (S_r : 𝕋 (⊤ : Submonoid G_r) K_r R ≃ₐ[R] HeckeCosetModule.wInvariantSubalgebra W R Λ)
    (μ : Λ) (qHalfPow : R) :
    𝕋 (⊤ : Submonoid G_r) K_r R :=
  S_r.symm (kottwitzMinusculeSatake W μ qHalfPow)

/-- **Base-changed spherical Kottwitz element** `b_r^sph(φ_{μ, qHalfPow})`. -/
@[expose] noncomputable def sphericalBaseChangeKottwitzElem
    {W R Λ G_r G_1 : Type*} [Group W] [Finite W] [CommSemiring R] [CommMonoid Λ]
    [MulDistribMulAction W Λ] [Group G_r] [Group G_1] {K_r : Subgroup G_r} {K_1 : Subgroup G_1}
    [IsHeckeTriple (⊤ : Submonoid G_r) K_r K_r] [IsHeckeTriple (⊤ : Submonoid G_1) K_1 K_1]
    (S_r : 𝕋 (⊤ : Submonoid G_r) K_r R ≃ₐ[R] HeckeCosetModule.wInvariantSubalgebra W R Λ)
    (S_1 : 𝕋 (⊤ : Submonoid G_1) K_1 R ≃ₐ[R] HeckeCosetModule.wInvariantSubalgebra W R Λ)
    (r : ℕ) (μ : Λ) (qHalfPow : R) :
    𝕋 (⊤ : Submonoid G_1) K_1 R :=
  sphericalBaseChangeHom S_r S_1 r (sphericalKottwitzTestElem S_r μ qHalfPow)

/-- Rewriting `sphericalBaseChangeKottwitzElem` via `S_1.symm` and `baseChangeKottwitzMinuscule`.
-/
@[simp, grind =] theorem sphericalBaseChangeKottwitzElem_eq_symm
    {W R Λ G_r G_1 : Type*} [Group W] [Finite W] [CommSemiring R] [CommMonoid Λ]
    [MulDistribMulAction W Λ] [Group G_r] [Group G_1] {K_r : Subgroup G_r} {K_1 : Subgroup G_1}
    [IsHeckeTriple (⊤ : Submonoid G_r) K_r K_r] [IsHeckeTriple (⊤ : Submonoid G_1) K_1 K_1]
    (S_r : 𝕋 (⊤ : Submonoid G_r) K_r R ≃ₐ[R] HeckeCosetModule.wInvariantSubalgebra W R Λ)
    (S_1 : 𝕋 (⊤ : Submonoid G_1) K_1 R ≃ₐ[R] HeckeCosetModule.wInvariantSubalgebra W R Λ)
    (r : ℕ) (μ : Λ) (qHalfPow : R) :
    sphericalBaseChangeKottwitzElem S_r S_1 r μ qHalfPow =
      S_1.symm (baseChangeKottwitzMinuscule W r μ qHalfPow) := by
  simp [sphericalBaseChangeKottwitzElem, sphericalKottwitzTestElem,
    baseChangeKottwitzMinuscule_def]

/-- Evaluation of `HeckeCosetModule.wOrbitAlgHom R χ` on `HeckeCosetModule.orbitSum W R μ`. -/
theorem wOrbitAlgHom_orbitSum {W R Λ S : Type*} [Group W] [Finite W] [CommSemiring R] [CommMonoid Λ]
    [MulDistribMulAction W Λ] [CommSemiring S] [Algebra R S] (χ : Λ →* Sˣ) (μ : Λ) :
    HeckeCosetModule.wOrbitAlgHom R (W := W) χ (HeckeCosetModule.orbitSum W R μ) =
      ∑ ν ∈ (Set.finite_range fun w : W ↦ w • μ).toFinset, (χ ν : S) := by
  rw [HeckeCosetModule.wOrbitAlgHom_apply, HeckeCosetModule.coe_orbitSum_def, map_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp

/-- Evaluation of `wOrbitAlgHom R χ` on `kottwitzMinusculeSatake W μ qHalfPow`. -/
theorem wOrbitAlgHom_kottwitzMinusculeSatake {W R Λ S : Type*} [Group W] [Finite W] [CommSemiring R]
    [CommMonoid Λ] [MulDistribMulAction W Λ] [CommSemiring S] [Algebra R S]
    (χ : Λ →* Sˣ) (μ : Λ) (qHalfPow : R) :
    HeckeCosetModule.wOrbitAlgHom R (W := W) χ (kottwitzMinusculeSatake W μ qHalfPow) =
      algebraMap R S qHalfPow *
        ∑ ν ∈ (Set.finite_range fun w : W ↦ w • μ).toFinset, (χ ν : S) := by
  rw [kottwitzMinusculeSatake_def, AlgHom.map_smul_of_tower, Algebra.smul_def,
    wOrbitAlgHom_orbitSum]

/-- **General Weyl-orbit Frobenius-power trace formula**. -/
theorem wOrbitAlgHom_baseChangeKottwitzMinuscule {W R Λ S : Type*} [Group W] [Finite W]
    [CommSemiring R] [CommMonoid Λ] [MulDistribMulAction W Λ] [CommSemiring S] [Algebra R S]
    (χ : Λ →* Sˣ) (r : ℕ) (μ : Λ) (qHalfPow : R) :
    HeckeCosetModule.wOrbitAlgHom R (W := W) χ (baseChangeKottwitzMinuscule W r μ qHalfPow) =
      algebraMap R S qHalfPow *
        ∑ ν ∈ (Set.finite_range fun w : W ↦ w • μ).toFinset, ((χ ν : S) ^ r) := by
  rw [baseChangeKottwitzMinuscule_def, wOrbitAlgHom_unramifiedBaseChangeHom_apply,
    wOrbitAlgHom_kottwitzMinusculeSatake]
  refine congrArg (algebraMap R S qHalfPow * ·) (Finset.sum_congr rfl fun _ _ ↦ ?_)
  simp

/-- **Spherical Hecke Kottwitz Frobenius-power trace formula**. -/
theorem sphericalSatakeCharHom_baseChangeKottwitzElem {W R Λ S G_r G_1 : Type*} [Group W] [Finite W]
    [CommSemiring R] [CommMonoid Λ] [MulDistribMulAction W Λ] [CommSemiring S] [Algebra R S]
    [Group G_r] [Group G_1] {K_r : Subgroup G_r} {K_1 : Subgroup G_1}
    [IsHeckeTriple (⊤ : Submonoid G_r) K_r K_r] [IsHeckeTriple (⊤ : Submonoid G_1) K_1 K_1]
    (S_r : 𝕋 (⊤ : Submonoid G_r) K_r R ≃ₐ[R] HeckeCosetModule.wInvariantSubalgebra W R Λ)
    (S_1 : 𝕋 (⊤ : Submonoid G_1) K_1 R ≃ₐ[R] HeckeCosetModule.wInvariantSubalgebra W R Λ)
    (χ : Λ →* Sˣ) (r : ℕ) (μ : Λ) (qHalfPow : R) :
    HeckeCosetModule.sphericalSatakeCharHom S_1 (HeckeCosetModule.SatakeParameter.mk (W := W) χ)
        (sphericalBaseChangeKottwitzElem S_r S_1 r μ qHalfPow) =
      algebraMap R S qHalfPow *
        ∑ ν ∈ (Set.finite_range fun w : W ↦ w • μ).toFinset, ((χ ν : S) ^ r) := by
  rw [HeckeCosetModule.sphericalSatakeCharHom_apply, sphericalBaseChangeKottwitzElem_eq_symm,
    S_1.apply_symm_apply, HeckeCosetModule.satakeCharHom_mk,
    wOrbitAlgHom_baseChangeKottwitzMinuscule]

end UnramifiedBaseChangeCore

section GLnMinusculeSatake

/-- Coordinate-permutation `MulDistribMulAction` of `Equiv.Perm ι` on `ι → M` given by
`(σ • ν) i = ν (σ⁻¹ i)`. -/
scoped instance instMulDistribMulActionPermPi {ι M : Type*} [Monoid M] :
    MulDistribMulAction (Equiv.Perm ι) (ι → M) where
  smul σ ν i := ν (σ⁻¹ i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

/-- Pointwise evaluation of `(σ • ν) i` for `σ : Equiv.Perm ι` acting on `ν : ι → M`. -/
@[simp, grind =] theorem perm_smul_pi_apply {ι M : Type*} [Monoid M]
    (σ : Equiv.Perm ι) (ν : ι → M) (i : ι) :
    (σ • ν) i = ν (σ⁻¹ i) := rfl

/-- Coordinate coweight `e_i^(m) = Pi.mulSingle i (Multiplicative.ofAdd m)` in the rank-`n`
split coweight lattice `Fin n → Multiplicative ℤ`. -/
@[expose] def coordCoweight (n : ℕ) (i : Fin n) (m : ℤ) : Fin n → Multiplicative ℤ :=
  Pi.mulSingle i (Multiplicative.ofAdd m)

/-- Definitional unfolding of `coordCoweight`. -/
theorem coordCoweight_def (n : ℕ) (i : Fin n) (m : ℤ) :
    coordCoweight n i m = Pi.mulSingle i (Multiplicative.ofAdd m) := rfl

/-- Coordinate evaluation of `coordCoweight n i m` at `j : Fin n`. -/
theorem coordCoweight_apply (n : ℕ) (i j : Fin n) (m : ℤ) :
    coordCoweight n i m j = if j = i then Multiplicative.ofAdd m else 1 :=
  Pi.mulSingle_apply i (Multiplicative.ofAdd m) j

/-- **Standard signature-`(1, n - 1)` minuscule cocharacter** `μ_std = e_0^(1)`. -/
@[expose] def stdMinusculeCoweight (n : ℕ) [NeZero n] : Fin n → Multiplicative ℤ :=
  coordCoweight n 0 1

/-- **Dual signature-`(1, n - 1)` minuscule cocharacter** `μ_dual = e_0^(-1) = μ_std⁻¹`. -/
@[expose] def dualMinusculeCoweight (n : ℕ) [NeZero n] : Fin n → Multiplicative ℤ :=
  coordCoweight n 0 (-1)

/-- `Equiv.Perm (Fin n)` permutes coordinate coweights via `σ • e_i^(m) = e_{σ i}^(m)`. -/
@[simp] theorem perm_smul_coordCoweight {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (m : ℤ) :
    σ • coordCoweight n i m = coordCoweight n (σ i) m := by
  ext j
  rw [perm_smul_pi_apply, coordCoweight_apply, coordCoweight_apply]
  by_cases hj : j = σ i
  · subst hj
    simp
  · have hsymm : σ.symm j ≠ i := fun h ↦ hj ((Equiv.symm_apply_eq σ).mp h)
    simp [hj, hsymm]

/-- For any nonzero exponent `m ≠ 0`, `i ↦ coordCoweight n i m` is injective on `Fin n`. -/
theorem coordCoweight_injective {n : ℕ} {m : ℤ} (hm : m ≠ 0) :
    Function.Injective (fun i : Fin n ↦ coordCoweight n i m) := by
  intro i j hij
  have heval : coordCoweight n i m i = coordCoweight n j m i := congrFun hij i
  rw [coordCoweight_apply, coordCoweight_apply, ite_eq_left rfl] at heval
  by_contra hne
  rw [ite_eq_right hne] at heval
  exact hm (Multiplicative.ofAdd.injective heval)

/-- For `n ≥ 1` and any exponent `m : ℤ`, the `Equiv.Perm (Fin n)`-orbit of
`coordCoweight n 0 m` is `{coordCoweight n i m | i : Fin n}`. -/
theorem orbit_coordCoweight_zero_eq_image (n : ℕ) [NeZero n] (m : ℤ) :
    (Set.finite_range fun σ : Equiv.Perm (Fin n) ↦ σ • coordCoweight n 0 m).toFinset =
      Finset.univ.image (fun i : Fin n ↦ coordCoweight n i m) := by
  ext ν
  simp only [Set.Finite.mem_toFinset, Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and,
    perm_smul_coordCoweight]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ 0, hσ⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  refine ⟨Equiv.swap 0 i, ?_⟩
  rw [Equiv.swap_apply_left, hi]

/-- The `Equiv.Perm (Fin n)`-orbit of `stdMinusculeCoweight n`. -/
theorem orbit_stdMinusculeCoweight_eq_image (n : ℕ) [NeZero n] :
    (Set.finite_range fun σ : Equiv.Perm (Fin n) ↦ σ • stdMinusculeCoweight n).toFinset =
      Finset.univ.image (fun i : Fin n ↦ coordCoweight n i 1) :=
  orbit_coordCoweight_zero_eq_image n 1

/-- **Exact cardinality `n` of the `Perm (Fin n)`-orbit of `stdMinusculeCoweight n`**. -/
theorem card_orbit_stdMinusculeCoweight (n : ℕ) [NeZero n] :
    (Set.finite_range fun σ : Equiv.Perm (Fin n) ↦ σ • stdMinusculeCoweight n).toFinset.card =
      n := by
  rw [orbit_stdMinusculeCoweight_eq_image,
    Finset.card_image_of_injective _ (coordCoweight_injective (by norm_num)),
    Finset.card_fin]

/-- The `Equiv.Perm (Fin n)`-orbit of `dualMinusculeCoweight n`. -/
theorem orbit_dualMinusculeCoweight_eq_image (n : ℕ) [NeZero n] :
    (Set.finite_range fun σ : Equiv.Perm (Fin n) ↦ σ • dualMinusculeCoweight n).toFinset =
      Finset.univ.image (fun i : Fin n ↦ coordCoweight n i (-1)) :=
  orbit_coordCoweight_zero_eq_image n (-1)

/-- Dual-torus character `χ_α : (Fin n → Multiplicative ℤ) →* Sˣ` attached to an `n`-tuple of
invertible Satake parameters `α : Fin n → Sˣ`. -/
@[expose] def tupleSatakeChar {n : ℕ} {S : Type*} [CommMonoid S] (α : Fin n → Sˣ) :
    (Fin n → Multiplicative ℤ) →* Sˣ where
  toFun ν := ∏ i : Fin n, (α i) ^ Multiplicative.toAdd (ν i)
  map_one' := by simp
  map_mul' ν₁ ν₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Pi.mul_apply, toAdd_mul, zpow_add]

/-- Pointwise evaluation of `tupleSatakeChar`. -/
theorem tupleSatakeChar_apply {n : ℕ} {S : Type*} [CommMonoid S] (α : Fin n → Sˣ)
    (ν : Fin n → Multiplicative ℤ) :
    tupleSatakeChar α ν = ∏ i : Fin n, (α i) ^ Multiplicative.toAdd (ν i) := rfl

/-- Evaluating `tupleSatakeChar α` at `coordCoweight n i m` extracts `(α i) ^ m`. -/
@[simp, grind =] theorem tupleSatakeChar_coordCoweight {n : ℕ} {S : Type*} [CommMonoid S]
    (α : Fin n → Sˣ) (i : Fin n) (m : ℤ) :
    tupleSatakeChar α (coordCoweight n i m) = (α i) ^ m := by
  rw [tupleSatakeChar_apply]
  have hsingle : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ i →
      (α j) ^ Multiplicative.toAdd (coordCoweight n i m j) = 1 := by
    intro j _ hne
    rw [coordCoweight_apply, ite_eq_right hne, toAdd_one, zpow_zero]
  rw [Finset.prod_eq_single i hsingle (fun hi ↦ absurd (Finset.mem_univ i) hi),
    coordCoweight_apply, ite_eq_left rfl, toAdd_ofAdd]

/-- Multiplicativity `tupleSatakeChar (α * β) = tupleSatakeChar α * tupleSatakeChar β`. -/
@[simp] theorem tupleSatakeChar_mul {n : ℕ} {S : Type*} [CommMonoid S] (α β : Fin n → Sˣ) :
    tupleSatakeChar (α * β) = tupleSatakeChar α * tupleSatakeChar β := by
  apply MonoidHom.ext
  intro ν
  simp only [tupleSatakeChar_apply, MonoidHom.mul_apply, Pi.mul_apply, mul_zpow,
    Finset.prod_mul_distrib]

private theorem fin_coweight_eq_prod_coordCoweight {n : ℕ} (ν : Fin n → Multiplicative ℤ) :
    ν = ∏ i : Fin n, coordCoweight n i (Multiplicative.toAdd (ν i)) := by
  ext j
  rw [Finset.prod_apply]
  have hother : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ≠ j →
      coordCoweight n i (Multiplicative.toAdd (ν i)) j = 1 := by
    intro i _ hne
    rw [coordCoweight_apply, ite_eq_right hne.symm]
  rw [Finset.prod_eq_single j hother (fun hj ↦ absurd (Finset.mem_univ j) hj),
    coordCoweight_apply, ite_eq_left rfl, ofAdd_toAdd]

private theorem coordCoweight_eq_zpow_one {n : ℕ} (i : Fin n) (m : ℤ) :
    coordCoweight n i m = (coordCoweight n i 1) ^ m := by
  apply funext
  intro j
  change coordCoweight n i m j = (coordCoweight n i 1 j) ^ m
  rw [coordCoweight_apply, coordCoweight_apply]
  by_cases hj : j = i
  · subst hj
    apply Multiplicative.toAdd.injective
    simp
  · simp [hj]

/-- **Canonical dual-torus group isomorphism**
`(Fin n → Sˣ) ≃* ((Fin n → Multiplicative ℤ) →* Sˣ)`. -/
@[expose] def tupleSatakeEquiv (n : ℕ) (S : Type*) [CommMonoid S] :
    (Fin n → Sˣ) ≃* ((Fin n → Multiplicative ℤ) →* Sˣ) where
  toFun := tupleSatakeChar
  invFun χ i := χ (coordCoweight n i 1)
  left_inv α := funext fun i ↦ (tupleSatakeChar_coordCoweight α i 1).trans (zpow_one (α i))
  right_inv χ := MonoidHom.ext fun ν ↦ by
    conv_rhs => rw [fin_coweight_eq_prod_coordCoweight ν]
    rw [map_prod, tupleSatakeChar_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [coordCoweight_eq_zpow_one, map_zpow]
  map_mul' := tupleSatakeChar_mul

/-- **Kottwitz's `GL_n` Frobenius-power Satake trace identity (`μ_std = e_0`)**. -/
theorem eval_baseChange_kottwitzMinuscule_eq_powerSum
    {n : ℕ} [NeZero n] {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (r : ℕ) (qHalfPow : R) (α : Fin n → Sˣ) :
    HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) (tupleSatakeChar α)
        (baseChangeKottwitzMinuscule (Equiv.Perm (Fin n)) r (stdMinusculeCoweight n) qHalfPow) =
      algebraMap R S qHalfPow * ∑ i : Fin n, ((α i : S) ^ r) := by
  rw [wOrbitAlgHom_baseChangeKottwitzMinuscule, orbit_stdMinusculeCoweight_eq_image,
    Finset.sum_image (fun _ _ _ _ h ↦ coordCoweight_injective (by norm_num) h)]
  refine congrArg (algebraMap R S qHalfPow * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [tupleSatakeChar_coordCoweight, zpow_one]

/-- Same-ring specialization of `eval_baseChange_kottwitzMinuscule_eq_powerSum` (`S = R`). -/
theorem eval_baseChange_kottwitzMinuscule_sameRing
    {n : ℕ} [NeZero n] {R : Type*} [CommSemiring R]
    (r : ℕ) (qHalfPow : R) (α : Fin n → Rˣ) :
    HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) (tupleSatakeChar α)
        (baseChangeKottwitzMinuscule (Equiv.Perm (Fin n)) r (stdMinusculeCoweight n) qHalfPow) =
      qHalfPow * ∑ i : Fin n, ((α i : R) ^ r) := by
  simpa using eval_baseChange_kottwitzMinuscule_eq_powerSum (R := R) (S := R) r qHalfPow α

/-- **Kottwitz's `GL_n` contragredient Frobenius-power Satake trace identity (`μ_dual = -e_0`)**. -/
theorem eval_baseChange_dualMinuscule_eq_invPowerSum
    {n : ℕ} [NeZero n] {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (r : ℕ) (qHalfPow : R) (α : Fin n → Sˣ) :
    HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) (tupleSatakeChar α)
        (baseChangeKottwitzMinuscule (Equiv.Perm (Fin n)) r (dualMinusculeCoweight n) qHalfPow) =
      algebraMap R S qHalfPow * ∑ i : Fin n, (((α i)⁻¹ : Sˣ) : S) ^ r := by
  rw [wOrbitAlgHom_baseChangeKottwitzMinuscule, orbit_dualMinusculeCoweight_eq_image,
    Finset.sum_image (fun _ _ _ _ h ↦ coordCoweight_injective (by norm_num) h)]
  refine congrArg (algebraMap R S qHalfPow * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [tupleSatakeChar_coordCoweight, zpow_neg_one]

/-- Same-ring specialization of `eval_baseChange_dualMinuscule_eq_invPowerSum` (`S = R`). -/
theorem eval_baseChange_dualMinuscule_sameRing
    {n : ℕ} [NeZero n] {R : Type*} [CommSemiring R]
    (r : ℕ) (qHalfPow : R) (α : Fin n → Rˣ) :
    HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n)) (tupleSatakeChar α)
        (baseChangeKottwitzMinuscule (Equiv.Perm (Fin n)) r (dualMinusculeCoweight n) qHalfPow) =
      qHalfPow * ∑ i : Fin n, (((α i)⁻¹ : Rˣ) : R) ^ r := by
  simpa using eval_baseChange_dualMinuscule_eq_invPowerSum (R := R) (S := R) r qHalfPow α

/-- Contragredient Satake parameter tuple `α^∨_i = (α_i)⁻¹`. -/
@[expose] def contragredientTuple {n : ℕ} {S : Type*} [CommMonoid S] (α : Fin n → Sˣ) :
    Fin n → Sˣ :=
  fun i ↦ (α i)⁻¹

/-- Pointwise evaluation of `contragredientTuple`. -/
@[simp, grind =] theorem contragredientTuple_apply {n : ℕ} {S : Type*} [CommMonoid S]
    (α : Fin n → Sˣ) (i : Fin n) :
    contragredientTuple α i = (α i)⁻¹ := rfl

/-- **Split-place CM Satake pair** `(α_w, α_{w̄}) = (α, α^∨)`. -/
@[expose] def splitPlaceCMPair {n : ℕ} {S : Type*} [CommMonoid S] (α : Fin n → Sˣ) :
    (Fin n → Sˣ) × (Fin n → Sˣ) :=
  (α, contragredientTuple α)

/-- First (`w`-place) projection of `splitPlaceCMPair`. -/
@[simp] theorem fst_splitPlaceCMPair {n : ℕ} {S : Type*} [CommMonoid S] (α : Fin n → Sˣ) :
    (splitPlaceCMPair α).1 = α := rfl

/-- Second (`w̄`-place) projection of `splitPlaceCMPair`. -/
@[simp] theorem snd_splitPlaceCMPair {n : ℕ} {S : Type*} [CommMonoid S] (α : Fin n → Sˣ) :
    (splitPlaceCMPair α).2 = contragredientTuple α := rfl

/-- **Split-place CM conjugate-contragredient Satake trace matching**. -/
theorem splitPlaceCM_dualMinuscule_eq_contragredient_stdMinuscule
    {n : ℕ} [NeZero n] {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (r : ℕ) (qHalfPow : R) (α : Fin n → Sˣ) :
    HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n))
        (tupleSatakeChar (splitPlaceCMPair α).2)
        (baseChangeKottwitzMinuscule (Equiv.Perm (Fin n)) r (stdMinusculeCoweight n) qHalfPow) =
      HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n))
        (tupleSatakeChar (splitPlaceCMPair α).1)
        (baseChangeKottwitzMinuscule (Equiv.Perm (Fin n)) r
          (dualMinusculeCoweight n) qHalfPow) := by
  rw [snd_splitPlaceCMPair, fst_splitPlaceCMPair,
    eval_baseChange_kottwitzMinuscule_eq_powerSum,
    eval_baseChange_dualMinuscule_eq_invPowerSum]
  rfl

/-- **Unitary `⋆`-ring conjugation compatibility at a split CM place**. -/
theorem splitPlaceCM_conj_trace_eq
    {n : ℕ} {S : Type*} [CommSemiring S] [StarRing S]
    (α : Fin n → Sˣ) (hunit : ∀ i : Fin n, star (α i : S) = (((α i)⁻¹ : Sˣ) : S)) (r : ℕ) :
    ∑ i : Fin n, ((contragredientTuple α i : S) ^ r) =
      star (∑ i : Fin n, ((α i : S) ^ r)) := by
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [contragredientTuple_apply, ← hunit i, star_pow]

/-- Concrete rank-`3` Picard / `GL_3` unramified Satake parameter tuple `(2, 3, 5) ∈ (ℚˣ)^3`. -/
@[expose] def picardGL3SatakeTuple : Fin 3 → ℚˣ :=
  ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), Units.mk0 5 (by norm_num)]

/-- **Explicit Picard `GL_3` quadratic base-change (`r = 2`) trace calculation**. -/
theorem eval_picardGL3_baseChange_r2 (q : ℚ) :
    HeckeCosetModule.wOrbitAlgHom ℚ (W := Equiv.Perm (Fin 3))
        (tupleSatakeChar picardGL3SatakeTuple)
        (baseChangeKottwitzMinuscule (Equiv.Perm (Fin 3)) 2 (stdMinusculeCoweight 3) (q ^ 2)) =
      38 * q ^ 2 ∧
    HeckeCosetModule.wOrbitAlgHom ℚ (W := Equiv.Perm (Fin 3))
        (tupleSatakeChar picardGL3SatakeTuple)
        (baseChangeKottwitzMinuscule (Equiv.Perm (Fin 3)) 2 (dualMinusculeCoweight 3) (q ^ 2)) =
      (361 / 900 : ℚ) * q ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [eval_baseChange_kottwitzMinuscule_sameRing, Fin.sum_univ_three]
    have h0 : (picardGL3SatakeTuple 0 : ℚ) = 2 := rfl
    have h1 : (picardGL3SatakeTuple 1 : ℚ) = 3 := rfl
    have h2 : (picardGL3SatakeTuple 2 : ℚ) = 5 := rfl
    rw [h0, h1, h2]
    ring
  · rw [eval_baseChange_dualMinuscule_sameRing, Fin.sum_univ_three]
    have h0 : (((picardGL3SatakeTuple 0)⁻¹ : ℚˣ) : ℚ) = 2⁻¹ := rfl
    have h1 : (((picardGL3SatakeTuple 1)⁻¹ : ℚˣ) : ℚ) = 3⁻¹ := rfl
    have h2 : (((picardGL3SatakeTuple 2)⁻¹ : ℚˣ) : ℚ) = 5⁻¹ := rfl
    rw [h0, h1, h2]
    ring

/-- **Unconditional `[Nontrivial]` Picard `GL_3` witness**. -/
theorem exists_picardGL3_baseChange_eval :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
    Nontrivial (Fin 3 → Multiplicative ℤ) ∧
    (Set.finite_range fun σ : Equiv.Perm (Fin 3) ↦ σ • stdMinusculeCoweight 3).toFinset.card = 3 ∧
    HeckeCosetModule.wOrbitAlgHom ℚ (W := Equiv.Perm (Fin 3))
        (tupleSatakeChar picardGL3SatakeTuple)
        (baseChangeKottwitzMinuscule (Equiv.Perm (Fin 3)) 2
          (stdMinusculeCoweight 3) ((30 : ℚ) ^ 2)) = 34200 ∧
    HeckeCosetModule.wOrbitAlgHom ℚ (W := Equiv.Perm (Fin 3))
        (tupleSatakeChar picardGL3SatakeTuple)
        (baseChangeKottwitzMinuscule (Equiv.Perm (Fin 3)) 2
          (dualMinusculeCoweight 3) ((30 : ℚ) ^ 2)) = 361 := by
  have hntPerm : Nontrivial (Equiv.Perm (Fin 3)) :=
    ⟨1, Equiv.swap 0 1, fun h ↦ by
      have h0 := Equiv.Perm.ext_iff.mp h 0
      simp at h0⟩
  have hntLat : Nontrivial (Fin 3 → Multiplicative ℤ) :=
    ⟨1, stdMinusculeCoweight 3, fun h ↦ by
      have h0 := congrArg Multiplicative.toAdd (congrFun h 0)
      rw [Pi.one_apply, toAdd_one, stdMinusculeCoweight, coordCoweight_apply,
        ite_eq_left rfl, toAdd_ofAdd] at h0
      omega⟩
  obtain ⟨hstd, hdual⟩ := eval_picardGL3_baseChange_r2 30
  refine ⟨hntPerm, hntLat, card_orbit_stdMinusculeCoweight 3, ?_, ?_⟩
  · rw [hstd]
    norm_num
  · rw [hdual]
    norm_num

end GLnMinusculeSatake

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.UnramifiedBase

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

namespace UnramifiedBaseChange
export PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.UnramifiedBase (
  powMonoidHom powMonoidHom_apply powMonoidHom_one powMonoidHom_mul
  coweightBaseChangeAlgHom coweightBaseChangeAlgHom_def coweightBaseChangeAlgHom_single
  coweightBaseChangeAlgHom_one coweightBaseChangeAlgHom_mul
  domCongr_coweightBaseChangeAlgHom coweightBaseChangeAlgHom_mem_wInvariantSubalgebra
  unramifiedBaseChangeHom coe_unramifiedBaseChangeHom_apply
  unramifiedBaseChangeHom_one unramifiedBaseChangeHom_mul
  sphericalBaseChangeHom sphericalBaseChangeHom_apply
  wOrbitChar_pow satakeParameterPow satakeParameterPow_mk
  wOrbitAlgHom_unramifiedBaseChangeHom wOrbitAlgHom_unramifiedBaseChangeHom_apply
  kottwitzMinusculeSatake kottwitzMinusculeSatake_def
  baseChangeKottwitzMinuscule baseChangeKottwitzMinuscule_def
  sphericalKottwitzTestElem sphericalBaseChangeKottwitzElem
  sphericalBaseChangeKottwitzElem_eq_symm
  wOrbitAlgHom_orbitSum wOrbitAlgHom_kottwitzMinusculeSatake
  wOrbitAlgHom_baseChangeKottwitzMinuscule sphericalSatakeCharHom_baseChangeKottwitzElem
  perm_smul_pi_apply coordCoweight coordCoweight_def coordCoweight_apply
  stdMinusculeCoweight dualMinusculeCoweight
  perm_smul_coordCoweight coordCoweight_injective
  orbit_coordCoweight_zero_eq_image orbit_stdMinusculeCoweight_eq_image
  card_orbit_stdMinusculeCoweight orbit_dualMinusculeCoweight_eq_image
  tupleSatakeChar tupleSatakeChar_apply tupleSatakeChar_coordCoweight
  tupleSatakeChar_mul tupleSatakeEquiv
  eval_baseChange_kottwitzMinuscule_eq_powerSum eval_baseChange_kottwitzMinuscule_sameRing
  eval_baseChange_dualMinuscule_eq_invPowerSum eval_baseChange_dualMinuscule_sameRing
  contragredientTuple contragredientTuple_apply
  splitPlaceCMPair fst_splitPlaceCMPair snd_splitPlaceCMPair
  splitPlaceCM_dualMinuscule_eq_contragredient_stdMinuscule splitPlaceCM_conj_trace_eq
  picardGL3SatakeTuple eval_picardGL3_baseChange_r2 exists_picardGL3_baseChange_eval
)
end UnramifiedBaseChange

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
