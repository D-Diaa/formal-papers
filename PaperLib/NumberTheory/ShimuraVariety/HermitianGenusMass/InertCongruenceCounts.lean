/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.QuasiDualGenus

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.LinearAlgebra.SesquilinearForm.HermitianCharacter
import PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

import TauCeti.RingTheory.Norm.Quadratic

/-!
# Inert Prime Norm-One Congruence Counts

Let $E / F$ be a quadratic extension ($[E : F] = 2$, $\sigma \ne 1$) of number fields, and let
$(V, H)$ be a Hermitian space over $(E / F, \sigma)$ (`PaperLib.UnitaryShimura.CMHermitianSpace`)
of positive rank $\dim_E V = n \ge 1$. Building on `QuasiDualGenus`, following H. Braun (*Ann. of
Math.* (2)
**42** (1941), 831–868), G. Shimura (*Euler Products and Eisenstein Series*, CBMS **93**, AMS,
1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ. Math. Inst. Hautes Études Sci.* **93**
(2001), 149–196), this module proves under standard Lean axioms (`0` megatheorems):

1. **Integral pairing, radical criterion, and prime factorization**: sets up the integral pairing,
   codifferent-radical criterion outside `T`, and prime ideal factorization over `𝔭`.
2. **Inert prime unit-norm coset counts outside and inside `T`**: proves
   `natCard_unitNormCosets_prime_of_inert` (including dyadic inert primes) and
   `natCard_unitNormCosets_prime_of_mem` via `Matrix.hermitianFiberCount_of_ne_zero_int`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus
open scoped Matrix NumberField Pointwise TensorProduct nonZeroDivisors AdicLatticeGluing
  GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual
  QuasiDualGenus

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.InertCongruenceCounts
/-! ### 1. Integral Pairing, Radical Criterion, and Prime Splitting Ideals -/

section IntegralPairingAndSplitting

private theorem span_F_eq_top_of_isFull {F E V : Type*} [Field F]
    [Field E] [NumberField E] [Algebra F E] [AddCommGroup V] [Module E V] [Module F V]
    [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) {L' : Submodule (𝓞 E) V}
    (hfull : IsFullOELattice (E := E) L') :
    Submodule.span F ((Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • L' : Submodule (𝓞 E) V) : Set V) =
      ⊤ := by
  have hSF : Submodule.span F (L' : Set V) = ⊤ := span_F_eq_top_of_span_E_eq_top hfull.1
  obtain ⟨m₀, hm₀I, hm₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hm₀F : algebraMap (𝓞 F) F m₀ ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm₀_ne
  refine eq_top_iff.mpr (hSF ▸ Submodule.span_le.mpr fun v hv ↦ ?_)
  have hmv : (algebraMap (𝓞 F) (𝓞 E) m₀) • v ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • L' :=
    Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hm₀I) hv
  have hrel : v = (algebraMap (𝓞 F) F m₀)⁻¹ • ((algebraMap (𝓞 F) (𝓞 E) m₀) • v) := by
    rw [← algebraMap_smul E (algebraMap (𝓞 F) (𝓞 E) m₀) v,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 F) F E,
      algebraMap_smul E (algebraMap (𝓞 F) F m₀) v, inv_smul_smul₀ hm₀F]
  rw [hrel]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmv)

/-- Quotient `R ⧸ I`-module structure on `L' ⧸ (I • L')`. -/
@[expose, instance_reducible]
def moduleQuotientIdealSmul {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (I : Ideal R) (L' : Submodule R V) :
    Module (R ⧸ I) (↥L' ⧸ (I • L').comap L'.subtype) :=
  Module.compHom (↥L' ⧸ (I • L').comap L'.subtype) <|
    Ideal.Quotient.lift I (Module.toAddMonoidEnd R (↥L' ⧸ (I • L').comap L'.subtype)) fun r hr ↦ by
      ext q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (r • x) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
      exact Submodule.smul_mem_smul hr x.2

/-- Integral trace `t ∈ 𝓞 F` of `z ∈ 𝓞 E` satisfying `t = z + σ z` in `𝓞 E`. -/
theorem trace_ringOfIntegers_exists {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (z : 𝓞 E) :
    ∃ t : 𝓞 F,
      algebraMap (𝓞 F) F t = Algebra.trace F E (algebraMap (𝓞 E) E z) ∧
      algebraMap (𝓞 F) (𝓞 E) t = z + RingOfIntegers.mapRingEquiv σ.toRingEquiv z := by
  let s : 𝓞 E := z + RingOfIntegers.mapRingEquiv σ.toRingEquiv z
  have hmap : algebraMap F E (Algebra.trace F E (algebraMap (𝓞 E) E z)) = algebraMap (𝓞 E) E s := by
    rw [Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ]
    rfl
  obtain ⟨p, hp_m, hp_e⟩ := s.isIntegral_coe
  have hintF : IsIntegral ℤ (Algebra.trace F E (algebraMap (𝓞 E) E z)) := by
    refine ⟨p, hp_m, (algebraMap F E).injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂ p (algebraMap ℤ F) (algebraMap F E),
      show (algebraMap F E).comp (algebraMap ℤ F) = algebraMap ℤ E from RingHom.ext_int _ _, hmap]
    exact hp_e
  let t : 𝓞 F := ⟨Algebra.trace F E (algebraMap (𝓞 E) E z), hintF⟩
  have htF : algebraMap (𝓞 F) F t = Algebra.trace F E (algebraMap (𝓞 E) E z) := rfl
  refine ⟨t, htF, FaithfulSMul.algebraMap_injective (𝓞 E) E ?_⟩
  rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, IsScalarTower.algebraMap_apply (𝓞 F) F E,
    htF, hmap]

/-- Integral Hermitian pairing on a `cmHermitianDual`-integral `𝓞 E`-lattice `L'`. -/
@[expose]
def inertIntForm {F E V : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (x y : ↥L') : 𝓞 E :=
  (hint x.2 y.1 y.2).choose

/-- Embedding of `inertIntForm hint x y` into `E` equals `H.form x y`. -/
theorem algebraMap_inertIntForm {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (x y : ↥L') :
    algebraMap (𝓞 E) E (inertIntForm hint x y) = H.form x.1 y.1 :=
  (hint x.2 y.1 y.2).choose_spec

/-- Integral `𝓞 F`-valued diagonal quadratic form `Q_H(x)` on a `cmHermitianDual`-integral
`𝓞 E`-lattice `L'`. -/
@[expose]
def inertIntQuad {F E V : Type*} [Field F] [NumberField F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (x : ↥L') : 𝓞 F :=
  (quadFForm_mem_range_ringOfIntegers hσ hint x.2).choose

/-- Embedding of `inertIntQuad hσ hint x` into `F` equals `H.quadFForm x`. -/
theorem algebraMap_inertIntQuad {F E V : Type*} [Field F] [NumberField F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (x : ↥L') :
    algebraMap (𝓞 F) F (inertIntQuad hσ hint x) = H.quadFForm x.1 :=
  (quadFForm_mem_range_ringOfIntegers hσ hint x.2).choose_spec

/-- Diagonal value of `inertIntForm` equals the image of `inertIntQuad` in `𝓞 E`. -/
theorem inertIntForm_self_eq_algebraMap_inertIntQuad {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (x : ↥L') :
    inertIntForm hint x x = algebraMap (𝓞 F) (𝓞 E) (inertIntQuad hσ hint x) :=
  FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
    rw [algebraMap_inertIntForm, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 F) F E, algebraMap_inertIntQuad, H.algebraMap_quadFForm hσ]

/-- Left zero annihilation for `inertIntForm`. -/
@[scoped simp]
theorem inertIntForm_zero_left {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (y : ↥L') :
    inertIntForm hint 0 y = 0 :=
  FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
    rw [map_zero, algebraMap_inertIntForm, ZeroMemClass.coe_zero, H.form_zero_left]

/-- Right zero annihilation for `inertIntForm`. -/
@[scoped simp]
theorem inertIntForm_zero_right {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (x : ↥L') :
    inertIntForm hint x 0 = 0 :=
  FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
    rw [map_zero, algebraMap_inertIntForm, ZeroMemClass.coe_zero, H.form_zero_right]

/-- Left additivity for `inertIntForm`. -/
theorem inertIntForm_add_left {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (x₁ x₂ y : ↥L') :
    inertIntForm hint (x₁ + x₂) y = inertIntForm hint x₁ y + inertIntForm hint x₂ y :=
  FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
    rw [map_add, algebraMap_inertIntForm, algebraMap_inertIntForm, algebraMap_inertIntForm,
      Submodule.coe_add, map_add, LinearMap.add_apply]

/-- Right additivity for `inertIntForm`. -/
theorem inertIntForm_add_right {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (x y₁ y₂ : ↥L') :
    inertIntForm hint x (y₁ + y₂) = inertIntForm hint x y₁ + inertIntForm hint x y₂ :=
  FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
    rw [map_add, algebraMap_inertIntForm, algebraMap_inertIntForm, algebraMap_inertIntForm,
      Submodule.coe_add, map_add]

/-- Left `𝓞 E`-linearity for `inertIntForm`. -/
theorem inertIntForm_smul_left {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (c : 𝓞 E) (x y : ↥L') :
    inertIntForm hint (c • x) y = c * inertIntForm hint x y :=
  FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
    rw [map_mul, algebraMap_inertIntForm, algebraMap_inertIntForm, SetLike.val_smul,
      ← algebraMap_smul E c x.1, H.form_smul_left]

/-- Right `σ`-semilinearity for `inertIntForm`. -/
theorem inertIntForm_smul_right {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (c : 𝓞 E) (x y : ↥L') :
    inertIntForm hint x (c • y) =
      RingOfIntegers.mapRingEquiv σ.toRingEquiv c * inertIntForm hint x y :=
  FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
    rw [map_mul, algebraMap_inertIntForm, algebraMap_inertIntForm, SetLike.val_smul,
      ← algebraMap_smul E c y.1, H.form_smul_right]
    rfl

/-- Left finite-sum additivity for `inertIntForm`. -/
theorem inertIntForm_sum_left {F E V ι : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (s : Finset ι) (f : ι → ↥L') (y : ↥L') :
    inertIntForm hint (∑ i ∈ s, f i) y = ∑ i ∈ s, inertIntForm hint (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inertIntForm_zero_left]
  | insert i₀ s hnot ih =>
    rw [Finset.sum_insert hnot, inertIntForm_add_left, ih, Finset.sum_insert hnot]

/-- Right finite-sum additivity for `inertIntForm`. -/
theorem inertIntForm_sum_right {F E V ι : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (x : ↥L') (s : Finset ι) (f : ι → ↥L') :
    inertIntForm hint x (∑ i ∈ s, f i) = ∑ i ∈ s, inertIntForm hint x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inertIntForm_zero_right]
  | insert i₀ s hnot ih =>
    rw [Finset.sum_insert hnot, inertIntForm_add_right, ih, Finset.sum_insert hnot]

/-- Hermitian `σ`-symmetry for `inertIntForm`. -/
theorem inertIntForm_symm {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (x y : ↥L') :
    RingOfIntegers.mapRingEquiv σ.toRingEquiv (inertIntForm hint x y) = inertIntForm hint y x :=
  FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
    change σ (algebraMap (𝓞 E) E (inertIntForm hint x y)) =
      algebraMap (𝓞 E) E (inertIntForm hint y x)
    rw [algebraMap_inertIntForm, algebraMap_inertIntForm, H.symm x.1 y.1]

/-- Ideal-product containment for `inertIntForm` when the right argument lies in `I • L'`. -/
theorem inertIntForm_mem_mul_of_mem_smul_right {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') {I J K : Ideal (𝓞 E)}
    (hI : ∀ c ∈ I, RingOfIntegers.mapRingEquiv σ.toRingEquiv c ∈ J)
    {x : ↥L'} (hx : ∀ u : ↥L', inertIntForm hint x u ∈ K) {y : ↥L'} (hy : y.1 ∈ I • L') :
    inertIntForm hint x y ∈ J * K := by
  let Ssub : Submodule (𝓞 E) V :=
    { carrier := {v | ∃ hv : v ∈ L', inertIntForm hint x ⟨v, hv⟩ ∈ J * K}
      zero_mem' := ⟨L'.zero_mem, by
        change inertIntForm hint x 0 ∈ J * K
        rw [inertIntForm_zero_right]
        exact (J * K).zero_mem⟩
      add_mem' := fun {v₁ v₂} ⟨hv₁, h₁⟩ ⟨hv₂, h₂⟩ ↦ ⟨L'.add_mem hv₁ hv₂, by
        change inertIntForm hint x (⟨v₁, hv₁⟩ + ⟨v₂, hv₂⟩) ∈ J * K
        rw [inertIntForm_add_right]
        exact (J * K).add_mem h₁ h₂⟩
      smul_mem' := fun c {v} ⟨hv, hv_mem⟩ ↦ ⟨L'.smul_mem c hv, by
        change inertIntForm hint x (c • ⟨v, hv⟩) ∈ J * K
        rw [inertIntForm_smul_right]
        exact (J * K).mul_mem_left _ hv_mem⟩ }
  have hle : I • L' ≤ Ssub := Submodule.smul_le.mpr fun c hc w hw ↦
    ⟨L'.smul_mem c hw, by
      change inertIntForm hint x (c • ⟨w, hw⟩) ∈ J * K
      rw [inertIntForm_smul_right]
      exact Ideal.mul_mem_mul (hI c hc) (hx ⟨w, hw⟩)⟩
  obtain ⟨_, hmem⟩ := hle hy
  exact hmem

/-- Ideal-product containment for `inertIntForm` when the left argument lies in `I • L'`. -/
theorem inertIntForm_mem_mul_of_mem_smul_left {F E V : Type*} [Field F] [Field E]
    [Algebra F E] {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module (𝓞 E) V]
    [IsScalarTower (𝓞 E) E V] {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') {I K : Ideal (𝓞 E)}
    {x : ↥L'} (hx : x.1 ∈ I • L') {y : ↥L'} (hy : ∀ u : ↥L', inertIntForm hint u y ∈ K) :
    inertIntForm hint x y ∈ I * K := by
  let Ssub : Submodule (𝓞 E) V :=
    { carrier := {v | ∃ hv : v ∈ L', inertIntForm hint ⟨v, hv⟩ y ∈ I * K}
      zero_mem' := ⟨L'.zero_mem, by
        change inertIntForm hint 0 y ∈ I * K
        rw [inertIntForm_zero_left]
        exact (I * K).zero_mem⟩
      add_mem' := fun {v₁ v₂} ⟨hv₁, h₁⟩ ⟨hv₂, h₂⟩ ↦ ⟨L'.add_mem hv₁ hv₂, by
        change inertIntForm hint (⟨v₁, hv₁⟩ + ⟨v₂, hv₂⟩) y ∈ I * K
        rw [inertIntForm_add_left]
        exact (I * K).add_mem h₁ h₂⟩
      smul_mem' := fun c {v} ⟨hv, hv_mem⟩ ↦ ⟨L'.smul_mem c hv, by
        change inertIntForm hint (c • ⟨v, hv⟩) y ∈ I * K
        rw [inertIntForm_smul_left]
        exact (I * K).mul_mem_left _ hv_mem⟩ }
  have hle : I • L' ≤ Ssub := Submodule.smul_le.mpr fun c hc w hw ↦
    ⟨L'.smul_mem c hw, by
      change inertIntForm hint (c • ⟨w, hw⟩) y ∈ I * K
      rw [inertIntForm_smul_left]
      exact Ideal.mul_mem_mul hc (hy ⟨w, hw⟩)⟩
  exact (hle hx).2

/-- Characterization of unit-norm cosets modulo `I` via `inertIntQuad hσ hint x - 1 ∈ I`. -/
theorem unitNormCoset_iff_inertIntQuad {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (I : Ideal (𝓞 F)) (x : ↥L') :
    (∃ t : 𝓞 F, t - 1 ∈ I ∧
      H.quadFForm ((Submodule.Quotient.mk (p := (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • L').comap
        L'.subtype) x).out.1) = algebraMap (𝓞 F) F t) ↔
      inertIntQuad hσ hint x - 1 ∈ I := by
  let p := (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • L').comap L'.subtype
  let q := Submodule.Quotient.mk (p := p) x
  have hmk : Submodule.Quotient.mk (p := p) q.out = Submodule.Quotient.mk (p := p) x :=
    Quotient.out_eq q
  have hsub : q.out.1 - x.1 ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • L' :=
    (Submodule.Quotient.eq p).mp hmk
  obtain ⟨tx, ty, htx, hty, hdiff⟩ :=
    exists_sub_mem_ideal_of_sub_mem_map_smul hσ hint I q.out.2 x.2 hsub
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have hty_eq : ty = inertIntQuad hσ hint x :=
    hinj (hty.symm.trans (algebraMap_inertIntQuad hσ hint x).symm)
  subst hty_eq
  constructor
  · rintro ⟨t, ht1, hqt⟩
    have htx_eq : tx = t := hinj (htx.symm.trans hqt)
    subst htx_eq
    have hrel : inertIntQuad hσ hint x - 1 = (tx - 1) - (tx - inertIntQuad hσ hint x) := by ring
    rw [hrel]
    exact I.sub_mem ht1 hdiff
  · intro hx1
    refine ⟨tx, ?_, htx⟩
    have hrel : tx - 1 = (inertIntQuad hσ hint x - 1) + (tx - inertIntQuad hσ hint x) := by ring
    rw [hrel]
    exact I.add_mem hx1 hdiff

private theorem trace_codiff_mem_ideal_of_mem_map {F E : Type*} [Field F]
    [Field E] [Algebra F E] {I : Ideal (𝓞 F)} {s : 𝓞 E}
    (hs : s ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I) {a : E}
    (ha : a ∈ Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E)) :
    ∃ t : 𝓞 F, t ∈ I ∧ algebraMap (𝓞 F) F t = Algebra.trace F E (a * algebraMap (𝓞 E) E s) := by
  rw [Ideal.map] at hs
  induction hs using Submodule.span_induction generalizing a with
  | mem _ hr =>
    obtain ⟨r, hrI, rfl⟩ := hr
    have h1 : (1 : E) ∈ (1 : Submodule (𝓞 E) E) := Submodule.one_le.mp le_rfl
    obtain ⟨b, hb⟩ := (Submodule.mem_traceDual.mp ha) 1 h1
    refine ⟨r * b, I.mul_mem_right b hrI, ?_⟩
    rw [map_mul, hb, Algebra.traceForm_apply, mul_one,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 F) F E, mul_comm a,
      ← Algebra.smul_def (algebraMap (𝓞 F) F r) a, (Algebra.trace F E).map_smul, smul_eq_mul]
  | zero =>
    exact ⟨0, I.zero_mem, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨t₁, ht₁, h₁⟩ := ih₁ ha
    obtain ⟨t₂, ht₂, h₂⟩ := ih₂ ha
    exact ⟨t₁ + t₂, I.add_mem ht₁ ht₂, by rw [map_add, h₁, h₂, map_add, mul_add, map_add]⟩
  | smul c s₀ _ ih =>
    have hac : a * algebraMap (𝓞 E) E c ∈
        Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E) := by
      rw [Submodule.mem_traceDual]
      intro w hw
      obtain ⟨d, rfl⟩ := hw
      rw [LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one]
      have hcd : algebraMap (𝓞 E) E (c * d) ∈ (1 : Submodule (𝓞 E) E) :=
        ⟨c * d, by rw [LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one]⟩
      rw [Algebra.traceForm_apply, mul_assoc, ← map_mul, ← Algebra.traceForm_apply]
      exact (Submodule.mem_traceDual.mp ha) _ hcd
    obtain ⟨t, ht, heq⟩ := ih hac
    exact ⟨t, ht, by simpa only [smul_eq_mul, map_mul, mul_assoc] using heq⟩

private theorem mem_maxIdeal_smul_adicBaseLattice_dual_iff
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {L' : Submodule (𝓞 E) V}
    (hfull : IsFullOELattice (E := E) L') (hint : L' ≤ cmHermitianDual H L')
    (𝔭 : HeightOneSpectrum (𝓞 F)) (x : ↥L') :
    (1 : 𝔭.adicCompletion F) ⊗ₜ[F] x.1 ∈
        IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers F) •
          adicBaseLattice F 𝔭 (cmHermitianDual H L') ↔
      ∀ a ∈ Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E),
        ∀ y : ↥L', ∃ t : 𝓞 F, t ∈ 𝔭.asIdeal ∧
          algebraMap (𝓞 F) F t = Algebra.trace F E (a * H.form x.1 y.1) := by
  let O𝔭 := 𝔭.adicCompletionIntegers F
  let K𝔭 := 𝔭.adicCompletion F
  let 𝔪𝔭 := IsLocalRing.maximalIdeal O𝔭
  let Λ := adicBaseLattice F 𝔭 L'
  let Λd := adicBaseLattice F 𝔭 (cmHermitianDual H L')
  let π₀ : O𝔭 := Submodule.IsPrincipal.generator 𝔪𝔭
  have hspan₀ : Ideal.span {π₀} = 𝔪𝔭 := Submodule.IsPrincipal.span_singleton_generator 𝔪𝔭
  have h𝔪_ne : 𝔪𝔭 ≠ ⊥ := by
    dsimp only [𝔪𝔭, O𝔭]
    rw [← 𝔭.map_asIdeal_adicCompletionIntegers]
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔭.ne_bot
    intro hbot
    have hmem : algebraMap (𝓞 F) O𝔭 r ∈ (⊥ : Ideal O𝔭) := hbot ▸ Ideal.mem_map_of_mem _ hr
    rw [Ideal.mem_bot] at hmem
    have hcoe : ((algebraMap (𝓞 F) O𝔭 r : O𝔭) : K𝔭) = 0 := by rw [hmem, ZeroMemClass.coe_zero]
    have hcoe2 : ((algebraMap (𝓞 F) O𝔭 r : O𝔭) : K𝔭) =
        algebraMap F K𝔭 (algebraMap (𝓞 F) F r) :=
      IsScalarTower.algebraMap_apply (𝓞 F) F K𝔭 r
    exact hr0 (FaithfulSMul.algebraMap_injective (𝓞 F) F
      ((algebraMap F K𝔭).injective ((hcoe2.symm.trans hcoe).trans (map_zero _).symm)))
  have hπ₀_ne : (π₀ : K𝔭) ≠ 0 := by
    intro h0
    have h0' : π₀ = 0 := Subtype.ext h0
    rw [h0', Ideal.span_singleton_eq_bot.mpr rfl] at hspan₀
    exact h𝔪_ne hspan₀.symm
  have hmem_smul_π₀ : ∀ (M : Submodule O𝔭 (K𝔭 ⊗[F] V)) (v : K𝔭 ⊗[F] V),
      v ∈ 𝔪𝔭 • M ↔ ∃ z ∈ M, (π₀ : K𝔭) • z = v := fun M v ↦ by
    rw [← hspan₀]
    refine ⟨fun hv ↦ ?_, fun ⟨z, hz, hv⟩ ↦ hv ▸ Submodule.smul_mem_smul
      (Ideal.mem_span_singleton_self π₀) hz⟩
    refine Submodule.smul_induction_on hv (fun r hr z hz ↦ ?_)
      fun _ _ ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩ ↦
        ⟨z₁ + z₂, M.add_mem hz₁ hz₂, by rw [smul_add, h₁, h₂]⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    exact ⟨c • z, M.smul_mem c hz, by
      change (π₀ : K𝔭) • ((c : K𝔭) • z) = ((c : K𝔭) * (π₀ : K𝔭)) • z
      rw [mul_comm, mul_smul]⟩
  have hcodiff_int : ∀ a ∈ Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E),
      ∀ y : ↥L', ∃ t : 𝓞 F, algebraMap (𝓞 F) F t = Algebra.trace F E (a * H.form x.1 y.1) := by
    intro a ha y
    have hmem1 : H.form x.1 y.1 ∈ (1 : Submodule (𝓞 E) E) :=
      ⟨inertIntForm hint x y, by
        rw [LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one, algebraMap_inertIntForm]⟩
    obtain ⟨t, ht⟩ := (Submodule.mem_traceDual.mp ha) _ hmem1
    exact ⟨t, ht.trans (Algebra.traceForm_apply _ _ _)⟩
  constructor
  · intro hx_mem a ha y
    obtain ⟨z, hz, hπz⟩ := (hmem_smul_π₀ Λd _).mp hx_mem
    have hz_eq : z = (π₀ : K𝔭)⁻¹ • ((1 : K𝔭) ⊗ₜ[F] x.1) := by
      rw [← hπz, inv_smul_smul₀ hπ₀_ne]
    subst hz_eq
    have hyΛ : (1 : K𝔭) ⊗ₜ[F] y.1 ∈ Λ := by
      rw [show Λ = _ from adicBaseLattice_def F 𝔭 L']
      exact Submodule.subset_span ⟨y.1, y.2, rfl⟩
    have hm := (mem_adicBaseLattice_cmHermitianDual_iff H hfull hint 𝔭 _).mp hz a ha _ hyΛ
    have heval : H.symmFForm.baseChange K𝔭
        (((LinearMap.lsmul E V a).restrictScalars F).baseChange K𝔭
          ((π₀ : K𝔭)⁻¹ • ((1 : K𝔭) ⊗ₜ[F] x.1))) ((1 : K𝔭) ⊗ₜ[F] y.1) =
        (π₀ : K𝔭)⁻¹ * algebraMap F K𝔭 (Algebra.trace F E (a * H.form x.1 y.1)) := by
      rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply,
        LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one,
        CMHermitianSpace.symmFForm_apply, H.form_smul_left]
    rw [heval] at hm
    obtain ⟨t, ht⟩ := hcodiff_int a ha y
    refine ⟨t, ?_, ht⟩
    rw [← ht] at hm
    obtain ⟨u, hu⟩ : ∃ u : O𝔭, (π₀ : K𝔭) * (u : K𝔭) = algebraMap F K𝔭 (algebraMap (𝓞 F) F t) :=
      ⟨⟨_, hm⟩, by
        change (π₀ : K𝔭) * ((π₀ : K𝔭)⁻¹ * _) = _
        rw [← mul_assoc, mul_inv_cancel₀ hπ₀_ne, one_mul]⟩
    have ht_o : algebraMap (𝓞 F) O𝔭 t = π₀ * u := Subtype.ext <| by
      change algebraMap (𝓞 F) K𝔭 t = (π₀ : K𝔭) * (u : K𝔭)
      rw [IsScalarTower.algebraMap_apply (𝓞 F) F K𝔭 t, ← hu]
    have ht_𝔪 : algebraMap (𝓞 F) O𝔭 t ∈ 𝔪𝔭 := by
      rw [← hspan₀, ht_o]
      exact Ideal.mem_span_singleton.mpr ⟨u, rfl⟩
    by_contra ht_not
    exact (IsLocalRing.maximalIdeal.isMaximal O𝔭).ne_top (Ideal.eq_top_of_isUnit_mem 𝔪𝔭 ht_𝔪
      ((𝔭.isUnit_algebraMap_adicCompletionIntegers_iff t).mpr ht_not))
  · intro hall
    rw [hmem_smul_π₀ Λd]
    refine ⟨(π₀ : K𝔭)⁻¹ • ((1 : K𝔭) ⊗ₜ[F] x.1), ?_, smul_inv_smul₀ hπ₀_ne _⟩
    rw [mem_adicBaseLattice_cmHermitianDual_iff H hfull hint 𝔭]
    intro a ha w hw
    let fLin : (K𝔭 ⊗[F] V) →ₗ[K𝔭] K𝔭 :=
      H.symmFForm.baseChange K𝔭
        (((LinearMap.lsmul E V a).restrictScalars F).baseChange K𝔭
          ((π₀ : K𝔭)⁻¹ • ((1 : K𝔭) ⊗ₜ[F] x.1)))
    let Ssub : Submodule O𝔭 (K𝔭 ⊗[F] V) :=
      { carrier := {z | fLin z ∈ O𝔭}
        zero_mem' := by
          change fLin 0 ∈ O𝔭
          rw [map_zero]
          exact zero_mem O𝔭
        add_mem' := fun h₁ h₂ ↦ by
          change fLin (_ + _) ∈ O𝔭
          rw [map_add]
          exact add_mem h₁ h₂
        smul_mem' := fun c {z} hz ↦ by
          change fLin ((c : K𝔭) • z) ∈ O𝔭
          rw [map_smul, smul_eq_mul]
          exact mul_mem c.2 hz }
    have hS : Λ ≤ Ssub := by
      rw [show Λ = Submodule.span O𝔭 ((fun v : V ↦ (1 : K𝔭) ⊗ₜ[F] v) '' (L' : Set V)) from
        adicBaseLattice_def F 𝔭 L', Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨t, ht_mem, ht_eq⟩ := hall a ha ⟨v, hv⟩
      have ht_𝔪 : algebraMap (𝓞 F) O𝔭 t ∈ 𝔪𝔭 := by
        dsimp only [𝔪𝔭, O𝔭]
        rw [← 𝔭.map_asIdeal_adicCompletionIntegers]
        exact Ideal.mem_map_of_mem _ ht_mem
      rw [← hspan₀] at ht_𝔪
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ht_𝔪
      change fLin ((1 : K𝔭) ⊗ₜ[F] v) ∈ O𝔭
      have heval : fLin ((1 : K𝔭) ⊗ₜ[F] v) = (u : K𝔭) := by
        dsimp only [fLin]
        rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply,
          LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one,
          CMHermitianSpace.symmFForm_apply, H.form_smul_left, ← ht_eq,
          ← IsScalarTower.algebraMap_apply (𝓞 F) F K𝔭 t]
        have hu_coe : (algebraMap (𝓞 F) K𝔭 t) = (π₀ : K𝔭) * (u : K𝔭) :=
          congrArg Subtype.val hu
        rw [hu_coe, ← mul_assoc, inv_mul_cancel₀ hπ₀_ne, one_mul]
      rw [heval]
      exact u.2
    exact hS hw

/-- Local self-duality radical criterion: if `inertIntForm x y ∈ 𝔭 𝓞 E` for all `y ∈ L'`,
then `x ∈ 𝔭 𝓞 E • L'`. -/
theorem mem_prime_smul_of_forall_inertIntForm_mem
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {T : Finset (HeightOneSpectrum (𝓞 F))}
    {L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L')
    (hqsd : IsQuasiUnimodular H T L') {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭 ∉ T)
    (x : ↥L')
    (hx : ∀ y : ↥L', inertIntForm (isQuasiUnimodular_def H T L' |>.mp hqsd).1 x y ∈
      Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal) :
    x.1 ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L' := by
  have hq := (isQuasiUnimodular_def H T L').mp hqsd
  rw [mem_iff_forall_one_tmul_mem_adicBaseLattice (F := F) (E := E)]
  intro w
  rw [adicBaseLattice_map_smul_eq]
  by_cases hw : w = 𝔭
  · subst hw
    rw [w.map_asIdeal_adicCompletionIntegers, ← hq.2.1 w h𝔭,
      mem_maxIdeal_smul_adicBaseLattice_dual_iff H hfull hq.1 w x]
    intro a ha y
    obtain ⟨t, ht, heq⟩ := trace_codiff_mem_ideal_of_mem_map (hx y) ha
    exact ⟨t, ht, heq.trans (by rw [algebraMap_inertIntForm])⟩
  · obtain ⟨r, hr𝔭, hrw⟩ := HeightOneSpectrum.exists_mem_notMem hw
    have htop : Ideal.map (algebraMap (𝓞 F) (w.adicCompletionIntegers F)) 𝔭.asIdeal = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr𝔭)
        ((w.isUnit_algebraMap_adicCompletionIntegers_iff r).mpr hrw)
    rw [htop, ← Ideal.one_eq_top, one_smul, adicBaseLattice_def]
    exact Submodule.subset_span ⟨x.1, x.2, rfl⟩

/-- Prime ideal factorization of `𝔭 𝓞 E` over `IsDedekindDomain.primesOverFinset`. -/
theorem map_asIdeal_eq_prod_primesOverFinset
    (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal =
      ∏ P ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E),
        P ^ P.ramificationIdx (𝓞 F) := by
  classical
  let J := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal
  have hJ_ne : J ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot 𝔭.ne_bot
  have hprod : (UniqueFactorizationMonoid.normalizedFactors J).prod = J :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hJ_ne)
  have htoFinset : (UniqueFactorizationMonoid.normalizedFactors J).toFinset =
      IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) := by
    ext P
    rw [Multiset.mem_toFinset, IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)]
    constructor
    · intro hmem
      have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P hmem
      have hP_prime : P.IsPrime := Ideal.isPrime_of_prime hpr
      have hdvd : P ∣ J := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
      have hle_comap : 𝔭.asIdeal ≤ P.comap (algebraMap (𝓞 F) (𝓞 E)) :=
        Ideal.map_le_iff_le_comap.mp (Ideal.le_of_dvd hdvd)
      have hne_top : P.comap (algebraMap (𝓞 F) (𝓞 E)) ≠ ⊤ :=
        (P.comap_isPrime (algebraMap (𝓞 F) (𝓞 E))).ne_top
      have hover : P.LiesOver 𝔭.asIdeal :=
        (Ideal.liesOver_iff P 𝔭.asIdeal).mpr (𝔭.isMaximal.eq_of_le hne_top hle_comap)
      exact ⟨hP_prime, hover⟩
    · rintro ⟨hP_prime, hover⟩
      have hcnt := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
        𝔭.asIdeal P hJ_ne
      have hpos : 0 < P.ramificationIdx (𝓞 F) := P.ramificationIdx_pos (𝓞 F)
      exact Multiset.count_pos.mp (hcnt ▸ hpos)
  change J = _
  rw [← hprod, Finset.prod_multiset_count, htoFinset]
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  obtain ⟨_, _⟩ := (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mp hP
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count 𝔭.asIdeal P hJ_ne]

private theorem natCard_quotient_prime_above_eq
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver 𝔭.asIdeal] :
    Nat.card (𝓞 E ⧸ P) = (Ideal.absNorm 𝔭.asIdeal) ^ P.inertiaDeg (𝓞 F) := by
  let _ : Field (𝓞 F ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field (𝓞 E ⧸ P) := Ideal.Quotient.field P
  have hP_ne : P ≠ ⊥ := fun hbot ↦ by
    have h := (Ideal.liesOver_iff P 𝔭.asIdeal).mp inferInstance
    rw [hbot, Ideal.under_bot] at h
    exact 𝔭.ne_bot h
  have : Finite (𝓞 E ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP_ne
  have : FiniteDimensional (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ P) := Module.Finite.of_finite
  rw [Ideal.inertiaDeg_eq_of_isMaximal 𝔭.asIdeal P,
    Module.natCard_eq_pow_finrank (K := 𝓞 F ⧸ 𝔭.asIdeal) (V := 𝓞 E ⧸ P),
    Ideal.absNorm_eq_natCard]

end IntegralPairingAndSplitting

/-! ### 2. Unramified Inert Prime Norm-One Coset Counts -/

section InertCongruenceCounts

private theorem exists_unique_inert_overprime
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (σ : E ≃ₐ[F] E)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭) :
    ∃ Q : HeightOneSpectrum (𝓞 E),
      Q.asIdeal.LiesOver 𝔭.asIdeal ∧
      Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal = Q.asIdeal ∧
      Q.asIdeal.comap (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom = Q.asIdeal ∧
      Nat.card (𝓞 E ⧸ Q.asIdeal) = (Ideal.absNorm 𝔭.asIdeal) ^ 2 := by
  obtain ⟨Q, hQ_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭
  have hover : Q.asIdeal.LiesOver 𝔭.asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp hQ_under
  have hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
  have hQ_mem : Q.asIdeal ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) :=
    (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mpr ⟨Q.isPrime, hover⟩
  have hfin_eq : IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) = {Q.asIdeal} :=
    Finset.card_eq_one.mp hcard1 |>.elim fun P hP ↦
      by rw [hP] at hQ_mem
         rw [Finset.mem_singleton.mp hQ_mem]
         exact hP
  obtain ⟨he1, hf2⟩ := inert_ramification_and_inertiaDeg hinert Q.asIdeal
  have hmap : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal = Q.asIdeal := by
    rw [map_asIdeal_eq_prod_primesOverFinset F E 𝔭, hfin_eq, Finset.prod_singleton, he1, pow_one]
  let σO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hcomap_mem : Q.asIdeal.comap σO.toRingHom ∈
      IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) := by
    rw [IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)]
    refine ⟨Q.isPrime.comap _, (Ideal.liesOver_iff _ _).mpr ?_⟩
    ext r
    change r ∈ 𝔭.asIdeal ↔ σO (algebraMap (𝓞 F) (𝓞 E) r) ∈ Q.asIdeal
    have hcomm : σO (algebraMap (𝓞 F) (𝓞 E) r) = algebraMap (𝓞 F) (𝓞 E) r :=
      FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
        change σ (algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) r)) = _
        rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
          IsScalarTower.algebraMap_apply (𝓞 F) F E, σ.commutes]
    rw [hcomm]
    exact @Ideal.mem_of_liesOver _ _ _ _ _ Q.asIdeal 𝔭.asIdeal hover r
  rw [hfin_eq, Finset.mem_singleton] at hcomap_mem
  have _ : Q.asIdeal.IsMaximal := Q.isMaximal
  exact ⟨Q, hover, hmap, hcomap_mem,
    (natCard_quotient_prime_above_eq 𝔭 Q.asIdeal).trans (by rw [hf2])⟩

private theorem inert_quotient_quadraticInvolution
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (hcomap : Q.asIdeal.comap (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom = Q.asIdeal)
    (hcardQ : Nat.card (𝓞 E ⧸ Q.asIdeal) = (Ideal.absNorm 𝔭.asIdeal) ^ 2) :
    let _ : Field (𝓞 E ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
    let σQ : (𝓞 E ⧸ Q.asIdeal) →+* (𝓞 E ⧸ Q.asIdeal) :=
      Ideal.Quotient.lift Q.asIdeal
        ((Ideal.Quotient.mk Q.asIdeal).comp (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom)
        (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
          (by change x ∈ Q.asIdeal.comap _
              rwa [hcomap]))
    FiniteField.IsQuadraticInvolution σQ ∧ Matrix.fixedFieldCard σQ = Ideal.absNorm 𝔭.asIdeal := by
  let _ : Field (𝓞 F ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field (𝓞 E ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
  have : Finite (𝓞 F ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  have : Finite (𝓞 E ⧸ Q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
  let σO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let σQ : (𝓞 E ⧸ Q.asIdeal) →+* (𝓞 E ⧸ Q.asIdeal) :=
    Ideal.Quotient.lift Q.asIdeal ((Ideal.Quotient.mk Q.asIdeal).comp σO.toRingHom)
      (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        (by change x ∈ Q.asIdeal.comap _
            rwa [hcomap]))
  have hinv_O : ∀ x : 𝓞 E, σO (σO x) = x := fun x ↦
    FaithfulSMul.algebraMap_injective (𝓞 E) E (cmInvolutive_of_ne_one hσ _)
  have hinv_Q : Function.Involutive σQ := fun q ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact congrArg (Ideal.Quotient.mk Q.asIdeal) (hinv_O x)
  have hne_id : σQ ≠ RingHom.id (𝓞 E ⧸ Q.asIdeal) := by
    intro hid
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    have : IsGalois F E := Algebra.IsQuadraticExtension.isGalois F E
    let _ : MulSemiringAction Gal(E/F) (𝓞 E) := IsIntegralClosure.MulSemiringAction (𝓞 F) F E (𝓞 E)
    have : Algebra.IsInvariant (𝓞 F) (𝓞 E) Gal(E/F) :=
      Algebra.isInvariant_of_isGalois (𝓞 F) F E (𝓞 E)
    have : IsGaloisGroup Gal(E/F) (𝓞 F) (𝓞 E) :=
      IsGaloisGroup.of_isFractionRing Gal(E/F) (𝓞 F) (𝓞 E) F E
    have _ : Q.asIdeal.IsMaximal := Q.isMaximal
    have _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
    let _ : Fintype (𝓞 F ⧸ 𝔭.asIdeal) := Fintype.ofFinite (𝓞 F ⧸ 𝔭.asIdeal)
    have : Algebra.IsSeparable (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ Q.asIdeal) := inferInstance
    have : Normal (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ Q.asIdeal) :=
      Ideal.Quotient.normal Gal(E/F) 𝔭.asIdeal Q.asIdeal
    have : IsGalois (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ Q.asIdeal) := {}
    have : FiniteDimensional (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ Q.asIdeal) := Module.Finite.of_finite
    have hcard_gal_res : Nat.card Gal((𝓞 E ⧸ Q.asIdeal)/(𝓞 F ⧸ 𝔭.asIdeal)) = 2 := by
      rw [IsGalois.card_aut_eq_finrank, ← Ideal.inertiaDeg_eq_of_isMaximal 𝔭.asIdeal Q.asIdeal,
        (inert_ramification_and_inertiaDeg hinert Q.asIdeal).2]
    have hcard_gal : Nat.card Gal(E/F) = 2 := by
      rw [IsGalois.card_aut_eq_finrank F E, Algebra.IsQuadraticExtension.finrank_eq_two F E]
    have hex_ne : ∃ τ : Gal((𝓞 E ⧸ Q.asIdeal)/(𝓞 F ⧸ 𝔭.asIdeal)), τ ≠ 1 := by
      by_contra! hall
      have hsub : Subsingleton Gal((𝓞 E ⧸ Q.asIdeal)/(𝓞 F ⧸ 𝔭.asIdeal)) :=
        ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
      let _ : Fintype Gal((𝓞 E ⧸ Q.asIdeal)/(𝓞 F ⧸ 𝔭.asIdeal)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hcard_gal_res
      have hc1 : Fintype.card Gal((𝓞 E ⧸ Q.asIdeal)/(𝓞 F ⧸ 𝔭.asIdeal)) ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨τ, hτ_ne⟩ := hex_ne
    obtain ⟨g, rfl⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(E/F) 𝔭.asIdeal Q.asIdeal τ
    have hg_cases : g.1 = 1 ∨ g.1 = σ := by
      classical
      let _ : Fintype Gal(E/F) := Fintype.ofFinite Gal(E/F)
      have hpair : ({1, σ} : Finset Gal(E/F)).card = 2 := Finset.card_pair hσ.symm
      have huniv : ({1, σ} : Finset Gal(E/F)) = Finset.univ :=
        Finset.eq_univ_of_card _ (hpair.trans (Nat.card_eq_fintype_card.symm.trans hcard_gal).symm)
      have hm : g.1 ∈ ({1, σ} : Finset Gal(E/F)) := huniv ▸ Finset.mem_univ g.1
      simpa using hm
    rcases hg_cases with hg1 | hgσ
    · exact hτ_ne (by rw [show g = 1 from Subtype.ext hg1, map_one])
    · refine hτ_ne (AlgEquiv.ext fun q ↦ ?_)
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hsmul : g.1 • x = σO x :=
        FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
          rw [hgσ]
          exact algebraMap_galRestrict_apply (𝓞 F) σ x
      have happ : Ideal.Quotient.stabilizerHom Q.asIdeal 𝔭.asIdeal Gal(E/F) g
          (Ideal.Quotient.mk Q.asIdeal x) = Ideal.Quotient.mk Q.asIdeal (g.1 • x) := rfl
      rw [happ, hsmul]
      exact RingHom.congr_fun hid (Ideal.Quotient.mk Q.asIdeal x)
  have hquad : FiniteField.IsQuadraticInvolution σQ := ⟨hinv_Q, hne_id⟩
  have hfix_sq := hquad.natCard_eq_natCard_eqLocusField_sq
  rw [hcardQ] at hfix_sq
  exact ⟨hquad, Nat.pow_left_injective (by norm_num : 2 ≠ 0) hfix_sq.symm⟩

private theorem mulVec_inertGram_eq_zero_iff
    {F E V : Type*} [Field F] [Field E] [NumberField E] [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') {Q : HeightOneSpectrum (𝓞 E)}
    (hcomap : Q.asIdeal.comap (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom = Q.asIdeal)
    {n : ℕ} (e : Fin n → ↥L')
    (hspan : let _instM : Module (𝓞 E ⧸ Q.asIdeal) (↥L' ⧸ (Q.asIdeal • L').comap L'.subtype) :=
        moduleQuotientIdealSmul Q.asIdeal L'
      Submodule.span (𝓞 E ⧸ Q.asIdeal)
        (Set.range fun i ↦ Submodule.Quotient.mk (p := (Q.asIdeal • L').comap L'.subtype) (e i)) =
        ⊤)
    (c : Fin n → 𝓞 E) :
    (Matrix.of fun i j : Fin n ↦ Ideal.Quotient.mk Q.asIdeal (inertIntForm hint (e j) (e i))) *ᵥ
      (fun j ↦ Ideal.Quotient.mk Q.asIdeal (c j)) = 0 ↔
      ∀ y : ↥L', inertIntForm hint (∑ j : Fin n, c j • e j) y ∈ Q.asIdeal := by
  let kQ := 𝓞 E ⧸ Q.asIdeal
  let _ : Field kQ := Ideal.Quotient.field Q.asIdeal
  let pQ := (Q.asIdeal • L').comap L'.subtype
  let _ : Module kQ (↥L' ⧸ pQ) := moduleQuotientIdealSmul Q.asIdeal L'
  let x₀ : ↥L' := ∑ j : Fin n, c j • e j
  let G := Matrix.of fun i j : Fin n ↦ Ideal.Quotient.mk Q.asIdeal (inertIntForm hint (e j) (e i))
  change G *ᵥ (fun j ↦ Ideal.Quotient.mk Q.asIdeal (c j)) = 0 ↔ _
  have hmul_entry : ∀ i : Fin n,
      (G *ᵥ (fun j ↦ Ideal.Quotient.mk Q.asIdeal (c j))) i =
        Ideal.Quotient.mk Q.asIdeal (inertIntForm hint x₀ (e i)) := fun i ↦ by
    simp only [G, Matrix.mulVec, dotProduct, Matrix.of_apply, x₀, inertIntForm_sum_left, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inertIntForm_smul_left, map_mul, mul_comm]
  constructor
  · intro h0 y
    have hbasis : ∀ i : Fin n, inertIntForm hint x₀ (e i) ∈ Q.asIdeal := fun i ↦
      Ideal.Quotient.eq_zero_iff_mem.mp ((hmul_entry i).symm.trans (congrFun h0 i))
    have hy_mem : Submodule.Quotient.mk (p := pQ) y ∈
        Submodule.span kQ (Set.range fun i ↦ Submodule.Quotient.mk (p := pQ) (e i)) :=
      hspan ▸ Submodule.mem_top
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_mem
    choose d hd using fun i : Fin n ↦ Ideal.Quotient.mk_surjective (f i)
    let y₀ : ↥L' := ∑ i ∈ f.support, d i • e i
    have hy₀_mk : Submodule.Quotient.mk (p := pQ) y₀ = Submodule.Quotient.mk (p := pQ) y := by
      change (Submodule.mkQ pQ) y₀ = (Submodule.mkQ pQ) y
      dsimp only [y₀]
      rw [map_sum]
      change ∑ x ∈ f.support, Submodule.Quotient.mk (p := pQ) (d x • e x) =
        Submodule.Quotient.mk (p := pQ) y
      rw [← hf, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hd i]
      rfl
    have hdiff : (y - y₀).1 ∈ Q.asIdeal • L' := (Submodule.Quotient.eq pQ).mp hy₀_mk.symm
    have hdiff_form : inertIntForm hint x₀ (y - y₀) ∈ Q.asIdeal := by
      have hm := inertIntForm_mem_mul_of_mem_smul_right hint (J := Q.asIdeal) (K := ⊤) (x := x₀)
        (fun r hr ↦ by
          change r ∈ Q.asIdeal.comap (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom
          rwa [hcomap])
        (fun _ ↦ Submodule.mem_top) hdiff
      rwa [← Ideal.one_eq_top, mul_one] at hm
    have hy₀_form : inertIntForm hint x₀ y₀ ∈ Q.asIdeal := by
      dsimp only [y₀]
      rw [inertIntForm_sum_right]
      refine Q.asIdeal.sum_mem fun i _ ↦ ?_
      rw [inertIntForm_smul_right]
      exact Q.asIdeal.mul_mem_left _ (hbasis i)
    have hsum : inertIntForm hint x₀ y =
      inertIntForm hint x₀ (y - y₀) + inertIntForm hint x₀ y₀ := by
      rw [← inertIntForm_add_right, sub_add_cancel]
    rw [hsum]
    exact Q.asIdeal.add_mem hdiff_form hy₀_form
  · intro hall
    funext i
    rw [Pi.zero_apply, hmul_entry i, Ideal.Quotient.eq_zero_iff_mem]
    exact hall (e i)

private theorem natCard_unitNormCosets_inert_aux
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    {L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L')
    (hint : L' ≤ cmHermitianDual H L') {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hinert : IsInertPrime F E 𝔭) {k : ℕ}
    (hrank : ∀ (Q : HeightOneSpectrum (𝓞 E)) (_ : Q.asIdeal.LiesOver 𝔭.asIdeal)
      (_ : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal = Q.asIdeal)
      (_ : Q.asIdeal.comap (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom = Q.asIdeal),
      let _instF : Field (𝓞 E ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
      let _instM : Module (𝓞 E ⧸ Q.asIdeal) (↥L' ⧸ (Q.asIdeal • L').comap L'.subtype) :=
        moduleQuotientIdealSmul Q.asIdeal L'
      ∀ e : Fin n → ↥L',
        LinearIndependent (𝓞 E ⧸ Q.asIdeal)
          (fun i ↦ Submodule.Quotient.mk (p := (Q.asIdeal • L').comap L'.subtype) (e i)) →
        Submodule.span (𝓞 E ⧸ Q.asIdeal)
          (Set.range fun i ↦
            Submodule.Quotient.mk (p := (Q.asIdeal • L').comap L'.subtype) (e i)) = ⊤ →
        (Matrix.of fun i j : Fin n ↦
          Ideal.Quotient.mk Q.asIdeal (inertIntForm hint (e j) (e i))).rank = k) :
    (Nat.card {c : ↥L' ⧸ (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype //
        ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} : ℤ) =
      (Ideal.absNorm 𝔭.asIdeal : ℤ) ^ (2 * n - k - 1) *
        ((Ideal.absNorm 𝔭.asIdeal : ℤ) ^ k - (-1 : ℤ) ^ k) := by
  obtain ⟨Q, hover, hmap, hcomap, hcardQ⟩ := exists_unique_inert_overprime σ hinert
  have _ : Q.asIdeal.LiesOver 𝔭.asIdeal := hover
  let kQ := 𝓞 E ⧸ Q.asIdeal
  let _ : Field kQ := Ideal.Quotient.field Q.asIdeal
  have : Finite kQ := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
  obtain ⟨hσQ, hfix⟩ := inert_quotient_quadraticInvolution hσ hinert Q hcomap hcardQ
  let σO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let σQ : kQ →+* kQ :=
    Ideal.Quotient.lift Q.asIdeal ((Ideal.Quotient.mk Q.asIdeal).comp σO.toRingHom)
      (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        (by change x ∈ Q.asIdeal.comap _
            rwa [hcomap]))
  let pI := (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype
  let pQ := (Q.asIdeal • L').comap L'.subtype
  have hp_eq : pI = pQ := by
    dsimp only [pI, pQ]
    rw [hmap]
  let W := ↥L' ⧸ pQ
  let _ : Module kQ W := moduleQuotientIdealSmul Q.asIdeal L'
  have hcardW : Nat.card W = (Ideal.absNorm 𝔭.asIdeal) ^ (2 * n) := by
    dsimp only [W, pQ]
    rw [← hmap]
    exact natCard_quotient_prime_smul_eq 𝔭 hn hfull
  have hq1 : 1 < Ideal.absNorm 𝔭.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have : Finite W := Nat.finite_of_card_ne_zero (by rw [hcardW]
                                                    positivity)
  have : FiniteDimensional kQ W := Module.Finite.of_finite
  have hdimW : Module.finrank kQ W = n := by
    have hm := Module.natCard_eq_pow_finrank (K := kQ) (V := W)
    rw [hcardW, hcardQ, ← pow_mul] at hm
    have h2 : 2 * n = 2 * Module.finrank kQ W := Nat.pow_right_injective hq1 hm
    omega
  let bW : Module.Basis (Fin n) kQ W := Module.finBasisOfFinrankEq kQ W hdimW
  choose e he using fun i : Fin n ↦ Submodule.Quotient.mk_surjective _ (bW i)
  let G : Matrix (Fin n) (Fin n) kQ :=
    Matrix.of fun i j ↦ Ideal.Quotient.mk Q.asIdeal (inertIntForm hint (e j) (e i))
  have hG_herm : G.IsSigmaHermitian σQ := by
    ext i j
    simp only [Matrix.sigmaConjTranspose_apply, G, Matrix.of_apply]
    change Ideal.Quotient.mk Q.asIdeal (σO (inertIntForm hint (e i) (e j))) = _
    rw [inertIntForm_symm]
  have hG_rank : G.rank = k :=
    hrank Q hover hmap hcomap e
      (by simpa only [he] using bW.linearIndependent)
      (by simpa only [he] using bW.span_eq)
  have hpred_Q : ∀ x : ↥L',
      (∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧
        H.quadFForm ((Submodule.Quotient.mk (p := pI) x).out.1) = algebraMap (𝓞 F) F t) ↔
        Ideal.Quotient.mk Q.asIdeal (inertIntForm hint x x) = 1 := by
    intro x
    rw [unitNormCoset_iff_inertIntQuad hσ hint 𝔭.asIdeal x,
      inertIntForm_self_eq_algebraMap_inertIntQuad hσ hint x,
      ← sub_eq_zero, ← map_one (Ideal.Quotient.mk Q.asIdeal), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, ← map_one (algebraMap (𝓞 F) (𝓞 E)), ← map_sub]
    exact @Ideal.mem_of_liesOver _ _ _ _ _ Q.asIdeal 𝔭.asIdeal hover _
  let eSub : (↥L' ⧸ pI) ≃ W := Submodule.Quotient.equiv pI pQ (LinearEquiv.refl (𝓞 E) ↥L')
    (by simp [hp_eq]) |>.toEquiv
  have heval_vec : ∀ w : Fin n → kQ,
      (∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧
        H.quadFForm ((eSub.symm (bW.equivFun.symm w)).out.1) = algebraMap (𝓞 F) F t) ↔
        Matrix.hermitianFormEval σQ G w = 1 := by
    intro w
    choose c hc using fun i : Fin n ↦ Ideal.Quotient.mk_surjective (w i)
    let x₀ : ↥L' := ∑ i : Fin n, c i • e i
    have hx₀_mk : bW.equivFun.symm w = Submodule.Quotient.mk (p := pQ) x₀ := by
      rw [Module.Basis.equivFun_symm_apply]
      change _ = (Submodule.mkQ pQ) x₀
      dsimp only [x₀]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hc i, ← he i]
      rfl
    have heSub_mk : eSub.symm (Submodule.Quotient.mk (p := pQ) x₀) =
        Submodule.Quotient.mk (p := pI) x₀ := rfl
    rw [hx₀_mk, heSub_mk, hpred_Q x₀]
    suffices hform : Ideal.Quotient.mk Q.asIdeal (inertIntForm hint x₀ x₀) =
        Matrix.hermitianFormEval σQ G w by rw [hform]
    dsimp only [x₀]
    rw [inertIntForm_sum_left, map_sum, Matrix.hermitianFormEval_def]
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply, G, Matrix.of_apply]
    conv_lhs =>
      arg 2
      ext j
      rw [inertIntForm_sum_right, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inertIntForm_smul_left, inertIntForm_smul_right, map_mul, map_mul]
    have hσc : Ideal.Quotient.mk Q.asIdeal (σO (c i)) = σQ (w i) := by
      rw [← hc i]
      rfl
    rw [hc j, hσc]
    ring
  let eTotal : (↥L' ⧸ pI) ≃ (Fin n → kQ) := eSub.trans bW.equivFun.toEquiv
  have hbij : {q : ↥L' ⧸ pI //
      ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm q.out.1 = algebraMap (𝓞 F) F t} ≃
      {w : Fin n → kQ // Matrix.hermitianFormEval σQ G w = 1} :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨eTotal q, (heval_vec (eTotal q)).mp
        (by
          have hsymm : eSub.symm (bW.equivFun.symm (eTotal q)) = q := eTotal.symm_apply_apply q
          rwa [hsymm])⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨eTotal.symm w, (heval_vec w).mpr hw⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (eTotal.symm_apply_apply q)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (eTotal.apply_symm_apply w) }
  have hcnt := Matrix.hermitianFiberCount_of_ne_zero_int hn1 hσQ hG_herm
    (one_ne_zero : (1 : σQ.eqLocusField (RingHom.id kQ)) ≠ 0)
  rw [OneMemClass.coe_one] at hcnt
  rw [Nat.card_congr hbij, ← Matrix.hermitianFiberCount_def, hcnt, hfix, hG_rank]

/-- **Inert Prime Norm-One Coset Count Outside `T`** (including dyadic inert primes): at any
inert unramified prime `𝔭 ∉ T` of `𝓞 F` in `E / F`, the number of unit-norm congruence cosets in
`L' / (𝔭 𝓞_E · L')` equals `N(𝔭)^(2n - 1) * localCongruenceFactor hσ H T n 𝔭`. -/
theorem natCard_unitNormCosets_prime_of_inert
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    {L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L')
    (hqsd : IsQuasiUnimodular H T L') {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hT : 𝔭 ∉ T) (hinert : IsInertPrime F E 𝔭) :
    ((Nat.card {c : ↥L' ⧸ (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype //
        ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} : ℕ) : ℚ) =
      (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (2 * n - 1) * localCongruenceFactor hσ H T n 𝔭 := by
  have hint := ((isQuasiUnimodular_def H T L').mp hqsd).1
  have hZ : (Nat.card {c : ↥L' ⧸
      (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype //
      ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} : ℤ) =
      (Ideal.absNorm 𝔭.asIdeal : ℤ) ^ (2 * n - n - 1) *
        ((Ideal.absNorm 𝔭.asIdeal : ℤ) ^ n - (-1 : ℤ) ^ n) := by
    refine natCard_unitNormCosets_inert_aux hσ H hn1 hn hfull hint hinert ?_
    intro Q _ hmap hcomap _ _ e hli hspan
    let kQ := 𝓞 E ⧸ Q.asIdeal
    let _ : Field kQ := Ideal.Quotient.field Q.asIdeal
    let pQ := (Q.asIdeal • L').comap L'.subtype
    let _ : Module kQ (↥L' ⧸ pQ) := moduleQuotientIdealSmul Q.asIdeal L'
    let G := Matrix.of fun i j : Fin n ↦ Ideal.Quotient.mk Q.asIdeal (inertIntForm hint (e j) (e i))
    have hker : LinearMap.ker G.mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
      choose c hc using fun j : Fin n ↦ Ideal.Quotient.mk_surjective (w j)
      have hw_eq : w = fun j ↦ Ideal.Quotient.mk Q.asIdeal (c j) := funext fun j ↦ (hc j).symm
      rw [hw_eq, mulVec_inertGram_eq_zero_iff hint hcomap e hspan c, ← hmap] at hw
      have hmem :=
        mem_prime_smul_of_forall_inertIntForm_mem hfull hqsd hT (∑ j : Fin n, c j • e j) hw
      rw [hmap] at hmem
      have hmk0 : (Submodule.mkQ pQ) (∑ j : Fin n, c j • e j) = 0 :=
        (Submodule.Quotient.mk_eq_zero pQ).mpr hmem
      rw [map_sum] at hmk0
      have hsum0 : ∑ j : Fin n, w j • Submodule.Quotient.mk (p := pQ) (e j) = 0 := by
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hmk0
        rw [← hc j]
        rfl
      exact (Submodule.mem_bot _).mpr (funext (Fintype.linearIndependent_iff.mp hli w hsum0))
    have hrn := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    exact hrn
  have hQ_cast : ((Nat.card {c : ↥L' ⧸
      (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype //
      ∃ t : 𝓞 F, t - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} : ℕ) : ℚ) =
      ((Ideal.absNorm 𝔭.asIdeal : ℤ) ^ (2 * n - n - 1) *
        ((Ideal.absNorm 𝔭.asIdeal : ℤ) ^ n - (-1 : ℤ) ^ n) : ℤ) := by exact_mod_cast hZ
  rw [hQ_cast, localCongruenceFactor_of_unramified hσ H n hT
    ((isInertPrime_def F E 𝔭).mp hinert).1, cmPrimeChar_of_inert hinert]
  have hq_pos : (Ideal.absNorm 𝔭.asIdeal : ℚ) ≠ 0 := by
    have hq1 := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
    exact_mod_cast (by omega : Ideal.absNorm 𝔭.asIdeal ≠ 0)
  have hqn : ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ n) ≠ 0 := pow_ne_zero n hq_pos
  have hexp : 2 * n - 1 = (2 * n - n - 1) + n := by omega
  push_cast
  rw [hexp, pow_add]
  field_simp [hqn]

private theorem natCard_localRadSubquotient_eq
    {F E V : Type*} [Field F] [NumberField F] [Field E]
    [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') {𝔮 : HeightOneSpectrum (𝓞 F)}
    (hle_smul : Ideal.map (algebraMap (𝓞 F) (𝔮.adicCompletionIntegers F)) 𝔮.asIdeal •
        adicBaseLattice F 𝔮 (cmHermitianDual H L') ≤ adicBaseLattice F 𝔮 L') :
    let O𝔮 := 𝔮.adicCompletionIntegers F
    let 𝔪𝔮 := IsLocalRing.maximalIdeal O𝔮
    let Λ := adicBaseLattice F 𝔮 L'
    let Λd := adicBaseLattice F 𝔮 (cmHermitianDual H L')
    (∀ z : ↥Λ, (Submodule.Quotient.mk (p := (𝔪𝔮 • Λ).comap Λ.subtype) z).out.1 ∈ 𝔪𝔮 • Λd ↔
      z.1 ∈ 𝔪𝔮 • Λd) ∧
    Nat.card {r : ↥Λ ⧸ (𝔪𝔮 • Λ).comap Λ.subtype // r.out.1 ∈ 𝔪𝔮 • Λd} =
      Nat.card (↥Λd ⧸ Λ.comap Λd.subtype) := by
  intro O𝔮 𝔪𝔮 Λ Λd
  let K𝔮 := 𝔮.adicCompletion F
  have h𝔪_map : Ideal.map (algebraMap (𝓞 F) O𝔮) 𝔮.asIdeal = 𝔪𝔮 :=
    𝔮.map_asIdeal_adicCompletionIntegers
  rw [h𝔪_map] at hle_smul
  have hΛ_le_Λd : Λ ≤ Λd :=
    (le_iff_forall_adicBaseLattice_le (F := F) (E := E) _ _).mp hint 𝔮
  have h𝔪Λ_le : 𝔪𝔮 • Λ ≤ 𝔪𝔮 • Λd := Submodule.smul_mono le_rfl hΛ_le_Λd
  let π₀ : O𝔮 := Submodule.IsPrincipal.generator 𝔪𝔮
  have hspan₀ : Ideal.span {π₀} = 𝔪𝔮 := Submodule.IsPrincipal.span_singleton_generator 𝔪𝔮
  have hπ₀_ne : (π₀ : K𝔮) ≠ 0 := by
    intro h0
    have h0' : π₀ = 0 := Subtype.ext h0
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔮.ne_bot
    have hmem : algebraMap (𝓞 F) O𝔮 r ∈ 𝔪𝔮 := h𝔪_map ▸ Ideal.mem_map_of_mem _ hr
    rw [← hspan₀, h0', Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hmem
    have hc1 : ((algebraMap (𝓞 F) O𝔮 r : O𝔮) : K𝔮) = 0 := by rw [hmem, ZeroMemClass.coe_zero]
    have hc2 : ((algebraMap (𝓞 F) O𝔮 r : O𝔮) : K𝔮) =
        algebraMap F K𝔮 (algebraMap (𝓞 F) F r) := IsScalarTower.algebraMap_apply (𝓞 F) F K𝔮 r
    exact hr0 (FaithfulSMul.algebraMap_injective (𝓞 F) F
      ((algebraMap F K𝔮).injective ((hc2.symm.trans hc1).trans (map_zero _).symm)))
  have hmem_smul_π₀ : ∀ (M : Submodule O𝔮 (K𝔮 ⊗[F] V)) (v : K𝔮 ⊗[F] V),
      v ∈ 𝔪𝔮 • M ↔ ∃ z ∈ M, (π₀ : K𝔮) • z = v := fun M v ↦ by
    rw [← hspan₀]
    refine ⟨fun hv ↦ ?_, fun ⟨z, hz, hv⟩ ↦ hv ▸ Submodule.smul_mem_smul
      (Ideal.mem_span_singleton_self π₀) hz⟩
    refine Submodule.smul_induction_on hv (fun r hr z hz ↦ ?_)
      fun _ _ ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩ ↦
        ⟨z₁ + z₂, M.add_mem hz₁ hz₂, by rw [smul_add, h₁, h₂]⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    exact ⟨c • z, M.smul_mem c hz, by
      change (π₀ : K𝔮) • ((c : K𝔮) • z) = ((c : K𝔮) * (π₀ : K𝔮)) • z
      rw [mul_comm, mul_smul]⟩
  let eScale : (↥Λd ⧸ Λ.comap Λd.subtype) ≃ (↥(𝔪𝔮 • Λd) ⧸ (𝔪𝔮 • Λ).comap (𝔪𝔮 • Λd).subtype) :=
    { toFun := Quotient.lift (fun z : ↥Λd ↦
          Submodule.Quotient.mk (p := (𝔪𝔮 • Λ).comap (𝔪𝔮 • Λd).subtype)
            ⟨(π₀ : K𝔮) • z.1, (hmem_smul_π₀ Λd _).mpr ⟨z.1, z.2, rfl⟩⟩)
        fun z₁ z₂ h ↦ (adicSubmodule_quotient_eq _).1.mpr <|
          (hmem_smul_π₀ Λ _).mpr
            ⟨z₁.1 - z₂.1, (adicSubmodule_quotient_eq (Λ.comap Λd.subtype)).2.mp h,
              smul_sub (π₀ : K𝔮) z₁.1 z₂.1⟩
      invFun := Quotient.lift (fun w : ↥(𝔪𝔮 • Λd) ↦
          Submodule.Quotient.mk (p := Λ.comap Λd.subtype) ⟨(π₀ : K𝔮)⁻¹ • w.1, by
            obtain ⟨z, hz, hπz⟩ := (hmem_smul_π₀ Λd w.1).mp w.2
            rwa [← hπz, inv_smul_smul₀ hπ₀_ne]⟩)
        fun w₁ w₂ h ↦ (adicSubmodule_quotient_eq _).1.mpr <| by
          obtain ⟨z, hz, hπz⟩ := (hmem_smul_π₀ Λ _).mp
            ((adicSubmodule_quotient_eq ((𝔪𝔮 • Λ).comap (𝔪𝔮 • Λd).subtype)).2.mp h)
          change (π₀ : K𝔮) • z = w₁.1 - w₂.1 at hπz
          change (π₀ : K𝔮)⁻¹ • w₁.1 - (π₀ : K𝔮)⁻¹ • w₂.1 ∈ Λ
          rw [← smul_sub (π₀ : K𝔮)⁻¹ w₁.1 w₂.1, ← hπz, inv_smul_smul₀ hπ₀_ne]
          exact hz
      left_inv := Quotient.ind fun z ↦ by
        dsimp only [Quotient.lift_mk]
        exact congrArg (Submodule.Quotient.mk (p := Λ.comap Λd.subtype))
          (Subtype.ext (inv_smul_smul₀ hπ₀_ne z.1))
      right_inv := Quotient.ind fun w ↦ by
        dsimp only [Quotient.lift_mk]
        exact congrArg (Submodule.Quotient.mk (p := (𝔪𝔮 • Λ).comap (𝔪𝔮 • Λd).subtype))
          (Subtype.ext (smul_inv_smul₀ hπ₀_ne w.1)) }
  have hout_iff : ∀ z : ↥Λ,
      (Submodule.Quotient.mk (p := (𝔪𝔮 • Λ).comap Λ.subtype) z).out.1 ∈ 𝔪𝔮 • Λd ↔
        z.1 ∈ 𝔪𝔮 • Λd := fun z ↦ by
    let r := Submodule.Quotient.mk (p := (𝔪𝔮 • Λ).comap Λ.subtype) z
    have hmk_r : Submodule.Quotient.mk (p := (𝔪𝔮 • Λ).comap Λ.subtype) r.out =
        Submodule.Quotient.mk z := Quotient.out_eq r
    have hdiff : r.out.1 - z.1 ∈ 𝔪𝔮 • Λ :=
      (adicSubmodule_quotient_eq ((𝔪𝔮 • Λ).comap Λ.subtype)).1.mp hmk_r
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hs : z.1 = r.out.1 - (r.out.1 - z.1) := by abel
      rw [hs]
      exact sub_mem h (h𝔪Λ_le hdiff)
    · have hs : r.out.1 = z.1 + (r.out.1 - z.1) := by abel
      rw [hs]
      exact add_mem h (h𝔪Λ_le hdiff)
  let eSubLoc : (↥(𝔪𝔮 • Λd) ⧸ (𝔪𝔮 • Λ).comap (𝔪𝔮 • Λd).subtype) ≃
      {r : ↥Λ ⧸ (𝔪𝔮 • Λ).comap Λ.subtype // r.out.1 ∈ 𝔪𝔮 • Λd} :=
    { toFun := Quotient.lift (fun w : ↥(𝔪𝔮 • Λd) ↦
          ⟨Submodule.Quotient.mk ⟨w.1, hle_smul w.2⟩, (hout_iff _).mpr w.2⟩)
        fun w₁ w₂ h ↦ Subtype.ext ((adicSubmodule_quotient_eq _).1.mpr
          ((adicSubmodule_quotient_eq ((𝔪𝔮 • Λ).comap (𝔪𝔮 • Λd).subtype)).2.mp h))
      invFun := fun ⟨r, hr⟩ ↦ Submodule.Quotient.mk ⟨r.out.1, hr⟩
      left_inv := Quotient.ind fun w ↦ by
        dsimp only [Quotient.lift_mk]
        let r₀ : ↥Λ ⧸ (𝔪𝔮 • Λ).comap Λ.subtype := Submodule.Quotient.mk ⟨w.1, hle_smul w.2⟩
        have hr₀ : Submodule.Quotient.mk (p := (𝔪𝔮 • Λ).comap Λ.subtype) r₀.out = r₀ :=
          Quotient.out_eq r₀
        exact (adicSubmodule_quotient_eq _).1.mpr
          ((adicSubmodule_quotient_eq ((𝔪𝔮 • Λ).comap Λ.subtype)).1.mp hr₀)
      right_inv := fun ⟨r, _⟩ ↦ Subtype.ext (Quotient.out_eq r) }
  exact ⟨hout_iff, (Nat.card_congr eSubLoc).symm.trans (Nat.card_congr eScale).symm⟩

private theorem natCard_adicRadSubquotient_eq
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {L' : Submodule (𝓞 E) V}
    (hfull : IsFullOELattice (E := E) L') (hint : L' ≤ cmHermitianDual H L')
    {𝔮 : HeightOneSpectrum (𝓞 F)} {Q : HeightOneSpectrum (𝓞 E)}
    (hmap : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔮.asIdeal = Q.asIdeal)
    (hle_smul : Ideal.map (algebraMap (𝓞 F) (𝔮.adicCompletionIntegers F)) 𝔮.asIdeal •
        adicBaseLattice F 𝔮 (cmHermitianDual H L') ≤ adicBaseLattice F 𝔮 L')
    (hcard_dual : Nat.card (↥(adicBaseLattice F 𝔮 (cmHermitianDual H L')) ⧸
        (adicBaseLattice F 𝔮 L').comap (adicBaseLattice F 𝔮 (cmHermitianDual H L')).subtype) =
        (Ideal.absNorm 𝔮.asIdeal) ^ 2) :
    Nat.card {q : ↥L' ⧸ (Q.asIdeal • L').comap L'.subtype //
        (1 : 𝔮.adicCompletion F) ⊗ₜ[F] q.out.1 ∈
          IsLocalRing.maximalIdeal (𝔮.adicCompletionIntegers F) •
            adicBaseLattice F 𝔮 (cmHermitianDual H L')} =
      (Ideal.absNorm 𝔮.asIdeal) ^ 2 := by
  let O𝔮 := 𝔮.adicCompletionIntegers F
  let K𝔮 := 𝔮.adicCompletion F
  let 𝔪𝔮 := IsLocalRing.maximalIdeal O𝔮
  let Λ := adicBaseLattice F 𝔮 L'
  let Λd := adicBaseLattice F 𝔮 (cmHermitianDual H L')
  have h𝔪_map : Ideal.map (algebraMap (𝓞 F) O𝔮) 𝔮.asIdeal = 𝔪𝔮 :=
    𝔮.map_asIdeal_adicCompletionIntegers
  obtain ⟨hout_iff, hcard_loc⟩ := natCard_localRadSubquotient_eq H hint hle_smul
  let A := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔮.asIdeal • L'
  have hle_A : A ≤ L' := Submodule.smul_le.mpr fun _ _ _ hv ↦ L'.smul_mem _ hv
  have hspanA : Submodule.span F (A : Set V) = ⊤ := span_F_eq_top_of_isFull 𝔮.ne_bot hfull
  have houtA : ∀ w : HeightOneSpectrum (𝓞 F), w ∉ ({𝔮} : Finset (HeightOneSpectrum (𝓞 F))) →
      adicBaseLattice F w L' ≤ adicBaseLattice F w A := fun w hw ↦ by
    obtain ⟨r, hr𝔮, hrw⟩ := HeightOneSpectrum.exists_mem_notMem (Finset.notMem_singleton.mp hw)
    rw [adicBaseLattice_map_smul_eq,
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr𝔮)
        ((w.isUnit_algebraMap_adicCompletionIntegers_iff r).mpr hrw),
      ← Ideal.one_eq_top, one_smul]
  have hadicA : adicBaseLattice F 𝔮 A = 𝔪𝔮 • Λ := by
    rw [adicBaseLattice_map_smul_eq, h𝔪_map]
  let pQ := (Q.asIdeal • L').comap L'.subtype
  let pI := A.comap L'.subtype
  have hp_eq : pQ = pI := by
    dsimp only [pQ, pI, A]
    rw [hmap]
  let qPt : ({𝔮} : Finset (HeightOneSpectrum (𝓞 F))) := ⟨𝔮, Finset.mem_singleton_self 𝔮⟩
  let e₁ : (↥L' ⧸ pQ) ≃ (↥L' ⧸ pI) :=
    Quotient.congrRight fun _ _ ↦ by simp only [Submodule.quotientRel_def, hp_eq]
  let e₂ := (adicQuotientEquiv hle_A hspanA {𝔮} houtA).toEquiv
  let e₃ : (∀ w : ({𝔮} : Finset (HeightOneSpectrum (𝓞 F))),
      ↥(adicBaseLattice F w.1 L') ⧸
        (adicBaseLattice F w.1 A).comap (adicBaseLattice F w.1 L').subtype) ≃
      (↥Λ ⧸ (adicBaseLattice F 𝔮 A).comap Λ.subtype) :=
    { toFun := fun f ↦ f qPt
      invFun := fun y w ↦ (Subtype.ext (Finset.mem_singleton.mp w.2) : w = qPt) ▸ y
      left_inv := fun f ↦ funext fun w ↦ by
        have hw : w = qPt := Subtype.ext (Finset.mem_singleton.mp w.2)
        subst hw
        rfl
      right_inv := fun _ ↦ rfl }
  let e₄ : (↥Λ ⧸ (adicBaseLattice F 𝔮 A).comap Λ.subtype) ≃ (↥Λ ⧸ (𝔪𝔮 • Λ).comap Λ.subtype) :=
    Quotient.congrRight fun _ _ ↦ by simp only [Submodule.quotientRel_def, hadicA]
  let eGlobLoc : (↥L' ⧸ pQ) ≃ (↥Λ ⧸ (𝔪𝔮 • Λ).comap Λ.subtype) :=
    e₁.trans (e₂.trans (e₃.trans e₄))
  have heGlobLoc_mk : ∀ x : ↥L',
      eGlobLoc (Submodule.Quotient.mk (p := pQ) x) =
        Submodule.Quotient.mk ⟨(1 : K𝔮) ⊗ₜ[F] x.1, by
          rw [show Λ = _ from adicBaseLattice_def F 𝔮 L']
          exact Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩ := fun x ↦ by
    have h1 : e₁ (Submodule.Quotient.mk (p := pQ) x) = Submodule.Quotient.mk (p := pI) x := rfl
    have h2 : e₃ (e₂ (Submodule.Quotient.mk (p := pI) x)) =
        Submodule.Quotient.mk ⟨(1 : K𝔮) ⊗ₜ[F] x.1, by
          rw [show Λ = _ from adicBaseLattice_def F 𝔮 L']
          exact Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩ :=
      adicQuotientEquiv_mk hle_A hspanA {𝔮} houtA x qPt
    change e₄ (e₃ (e₂ (e₁ (Submodule.Quotient.mk (p := pQ) x)))) = _
    rw [h1, h2]
    rfl
  have hpred_glob : ∀ q : ↥L' ⧸ pQ,
      (1 : K𝔮) ⊗ₜ[F] q.out.1 ∈ 𝔪𝔮 • Λd ↔ (eGlobLoc q).out.1 ∈ 𝔪𝔮 • Λd := fun q ↦ by
    have hmk : Submodule.Quotient.mk (p := pQ) q.out = q := Quotient.out_eq q
    conv_rhs => rw [← hmk, heGlobLoc_mk q.out]
    exact (hout_iff ⟨(1 : K𝔮) ⊗ₜ[F] q.out.1, by
      rw [adicBaseLattice_def F 𝔮 L']
      exact Submodule.subset_span ⟨q.out.1, q.out.2, rfl⟩⟩).symm
  let ePred : {q : ↥L' ⧸ pQ // (1 : K𝔮) ⊗ₜ[F] q.out.1 ∈ 𝔪𝔮 • Λd} ≃
      {r : ↥Λ ⧸ (𝔪𝔮 • Λ).comap Λ.subtype // r.out.1 ∈ 𝔪𝔮 • Λd} :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨eGlobLoc q, (hpred_glob q).mp hq⟩
      invFun := fun ⟨r, hr⟩ ↦ ⟨eGlobLoc.symm r, (hpred_glob (eGlobLoc.symm r)).mpr
        (by rw [eGlobLoc.apply_symm_apply]
            exact hr)⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (eGlobLoc.symm_apply_apply q)
      right_inv := fun ⟨r, _⟩ ↦ Subtype.ext (eGlobLoc.apply_symm_apply r) }
  rw [Nat.card_congr ePred, hcard_loc, hcard_dual]

/-- **Inert Prime Norm-One Coset Count Inside `T`**: at any `𝔮 ∈ T` for an odd inert prime set
`IsOddInert F E T`, the number of unit-norm congruence cosets in `L' / (𝔮 𝓞_E · L')`
equals `N(𝔮)^(2n - 1) * localCongruenceFactor hσ H T n 𝔮`. -/
theorem natCard_unitNormCosets_prime_of_mem
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    (hT : IsOddInert F E T) {L' : Submodule (𝓞 E) V}
    (hfull : IsFullOELattice (E := E) L') (hqsd : IsQuasiUnimodular H T L')
    {𝔮 : HeightOneSpectrum (𝓞 F)} (h𝔮 : 𝔮 ∈ T) :
    ((Nat.card {c : ↥L' ⧸ (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔮.asIdeal • L').comap L'.subtype //
        ∃ t : 𝓞 F, t - 1 ∈ 𝔮.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} : ℕ) : ℚ) =
      (Ideal.absNorm 𝔮.asIdeal : ℚ) ^ (2 * n - 1) * localCongruenceFactor hσ H T n 𝔮 := by
  have hinert : IsInertPrime F E 𝔮 := ((isOddInert_def F E T).mp hT 𝔮 h𝔮).2
  obtain ⟨hint, _, hqsdT⟩ := (isQuasiUnimodular_def H T L').mp hqsd
  obtain ⟨hle_smul, hcard_dual⟩ := hqsdT 𝔮 h𝔮
  have hZ : (Nat.card {c : ↥L' ⧸
      (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔮.asIdeal • L').comap L'.subtype //
      ∃ t : 𝓞 F, t - 1 ∈ 𝔮.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} : ℤ) =
      (Ideal.absNorm 𝔮.asIdeal : ℤ) ^ (2 * n - (n - 1) - 1) *
        ((Ideal.absNorm 𝔮.asIdeal : ℤ) ^ (n - 1) - (-1 : ℤ) ^ (n - 1)) := by
    refine natCard_unitNormCosets_inert_aux hσ H hn1 hn hfull hint hinert ?_
    intro Q hover hmap hcomap _ _ e hli hspan
    have _ : Q.asIdeal.LiesOver 𝔮.asIdeal := hover
    have _ : Q.asIdeal.IsMaximal := Q.isMaximal
    have hcardQ : Nat.card (𝓞 E ⧸ Q.asIdeal) = (Ideal.absNorm 𝔮.asIdeal) ^ 2 :=
      (natCard_quotient_prime_above_eq 𝔮 Q.asIdeal).trans
        (by rw [(inert_ramification_and_inertiaDeg hinert Q.asIdeal).2])
    let kQ := 𝓞 E ⧸ Q.asIdeal
    let _ : Field kQ := Ideal.Quotient.field Q.asIdeal
    have : Finite kQ := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
    obtain ⟨hσQ, _⟩ := inert_quotient_quadraticInvolution hσ hinert Q hcomap hcardQ
    let σO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    let σQ : kQ →+* kQ :=
      Ideal.Quotient.lift Q.asIdeal ((Ideal.Quotient.mk Q.asIdeal).comp σO.toRingHom)
        (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
          (by change x ∈ Q.asIdeal.comap _
              rwa [hcomap]))
    let pQ := (Q.asIdeal • L').comap L'.subtype
    let W := ↥L' ⧸ pQ
    let _ : Module kQ W := moduleQuotientIdealSmul Q.asIdeal L'
    let bW : Module.Basis (Fin n) kQ W := Module.Basis.mk hli hspan.ge
    let G := Matrix.of fun i j : Fin n ↦ Ideal.Quotient.mk Q.asIdeal (inertIntForm hint (e j) (e i))
    let O𝔮 := 𝔮.adicCompletionIntegers F
    let K𝔮 := 𝔮.adicCompletion F
    let 𝔪𝔮 := IsLocalRing.maximalIdeal O𝔮
    let Λd := adicBaseLattice F 𝔮 (cmHermitianDual H L')
    have hiff_rad : ∀ x : ↥L',
        (∀ y : ↥L', inertIntForm hint x y ∈ Q.asIdeal) ↔ (1 : K𝔮) ⊗ₜ[F] x.1 ∈ 𝔪𝔮 • Λd := by
      intro x
      rw [mem_maxIdeal_smul_adicBaseLattice_dual_iff H hfull hint 𝔮 x]
      constructor
      · intro hx a ha y
        rw [← hmap] at hx
        obtain ⟨t, ht, heq⟩ := trace_codiff_mem_ideal_of_mem_map (hx y) ha
        exact ⟨t, ht, heq.trans (by rw [algebraMap_inertIntForm])⟩
      · intro hall y
        by_contra hnot
        have hs_ne : Ideal.Quotient.mk Q.asIdeal (inertIntForm hint x y) ≠ 0 :=
          Ideal.Quotient.eq_zero_iff_mem.not.mpr hnot
        obtain ⟨zbar, hzbar⟩ := hσQ.relTrace_surjective (1 : σQ.eqLocusField (RingHom.id kQ))
        have hzbar1 : zbar + σQ zbar = 1 := congrArg Subtype.val hzbar
        let cbar : kQ := zbar * (Ideal.Quotient.mk Q.asIdeal (inertIntForm hint x y))⁻¹
        obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective cbar
        have hc_codiff : algebraMap (𝓞 E) E c ∈
            Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E) := by
          rw [Submodule.mem_traceDual]
          intro w hw
          obtain ⟨b, rfl⟩ := hw
          rw [LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one]
          obtain ⟨t₀, ht₀, _⟩ := trace_ringOfIntegers_exists hσ (c * b)
          rw [map_mul] at ht₀
          exact ⟨t₀, ht₀.trans (Algebra.traceForm_apply _ _ _).symm⟩
        obtain ⟨t, ht_mem, ht_eq⟩ := hall (algebraMap (𝓞 E) E c) hc_codiff y
        obtain ⟨t', ht'F, ht'O⟩ := trace_ringOfIntegers_exists hσ (c * inertIntForm hint x y)
        have htt' : t' = t := FaithfulSMul.algebraMap_injective (𝓞 F) F
          (ht'F.trans (by rw [map_mul, algebraMap_inertIntForm]
                          exact ht_eq.symm))
        subst htt'
        have hmemQ : c * inertIntForm hint x y + σO (c * inertIntForm hint x y) ∈ Q.asIdeal := by
          rw [← ht'O, ← hmap]
          exact Ideal.mem_map_of_mem _ ht_mem
        have hmk0 : Ideal.Quotient.mk Q.asIdeal
            (c * inertIntForm hint x y + σO (c * inertIntForm hint x y)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmemQ
        have hmk1 : Ideal.Quotient.mk Q.asIdeal
            (c * inertIntForm hint x y + σO (c * inertIntForm hint x y)) = 1 := by
          rw [map_add, show Ideal.Quotient.mk Q.asIdeal (σO (c * inertIntForm hint x y)) =
            σQ (Ideal.Quotient.mk Q.asIdeal (c * inertIntForm hint x y)) from rfl,
            map_mul, hc]
          dsimp only [cbar]
          rw [mul_assoc, inv_mul_cancel₀ hs_ne, mul_one, hzbar1]
        exact one_ne_zero (hmk1.symm.trans hmk0)
    have hrad_wd : ∀ x₁ x₂ : ↥L', (x₁ - x₂).1 ∈ Q.asIdeal • L' →
        ((1 : K𝔮) ⊗ₜ[F] x₁.1 ∈ 𝔪𝔮 • Λd ↔ (1 : K𝔮) ⊗ₜ[F] x₂.1 ∈ 𝔪𝔮 • Λd) := by
      intro x₁ x₂ hdiff
      rw [← hiff_rad x₁, ← hiff_rad x₂]
      have hdiff_form : ∀ y : ↥L', inertIntForm hint (x₁ - x₂) y ∈ Q.asIdeal := fun y ↦ by
        rw [← inertIntForm_symm]
        change σO (inertIntForm hint y (x₁ - x₂)) ∈ Q.asIdeal
        change inertIntForm hint y (x₁ - x₂) ∈ Q.asIdeal.comap σO.toRingHom
        rw [hcomap]
        have hm := inertIntForm_mem_mul_of_mem_smul_right hint (J := Q.asIdeal) (K := ⊤) (x := y)
          (fun r hr ↦ by
            change r ∈ Q.asIdeal.comap σO.toRingHom
            rwa [hcomap])
          (fun _ ↦ Submodule.mem_top) hdiff
        rwa [← Ideal.one_eq_top, mul_one] at hm
      refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
      · have hs : x₂ = x₁ - (x₁ - x₂) := by abel
        rw [hs, show x₁ - (x₁ - x₂) = x₁ + -(x₁ - x₂) from sub_eq_add_neg _ _,
          inertIntForm_add_left, show -(x₁ - x₂) = (-1 : 𝓞 E) • (x₁ - x₂) by simp,
          inertIntForm_smul_left]
        exact Q.asIdeal.add_mem (h y) (Q.asIdeal.mul_mem_left _ (hdiff_form y))
      · have hs : x₁ = x₂ + (x₁ - x₂) := by abel
        rw [hs, inertIntForm_add_left]
        exact Q.asIdeal.add_mem (h y) (hdiff_form y)
    have hker_iff_out : ∀ w : Fin n → kQ,
        w ∈ LinearMap.ker G.mulVecLin ↔
          (1 : K𝔮) ⊗ₜ[F] (bW.equivFun.symm w).out.1 ∈ 𝔪𝔮 • Λd := by
      intro w
      choose c hc using fun j : Fin n ↦ Ideal.Quotient.mk_surjective (w j)
      let x₀ : ↥L' := ∑ j : Fin n, c j • e j
      have hx₀_mk : bW.equivFun.symm w = Submodule.Quotient.mk (p := pQ) x₀ := by
        rw [Module.Basis.equivFun_symm_apply]
        change _ = (Submodule.mkQ pQ) x₀
        dsimp only [x₀]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hc j, Module.Basis.mk_apply]
        rfl
      have hw_eq : w = fun j ↦ Ideal.Quotient.mk Q.asIdeal (c j) := funext fun j ↦ (hc j).symm
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hx₀_mk]
      conv_lhs => rw [hw_eq]
      rw [mulVec_inertGram_eq_zero_iff hint hcomap e hspan c, hiff_rad x₀]
      have hmk_x₀ : Submodule.Quotient.mk (p := pQ)
          (Submodule.Quotient.mk (p := pQ) x₀).out = Submodule.Quotient.mk x₀ :=
        Quotient.out_eq (Submodule.Quotient.mk (p := pQ) x₀)
      exact hrad_wd x₀ (Submodule.Quotient.mk (p := pQ) x₀).out
        ((Submodule.Quotient.eq pQ).mp hmk_x₀.symm)
    let eKerSub : ↥(LinearMap.ker G.mulVecLin) ≃
        {q : W // (1 : K𝔮) ⊗ₜ[F] q.out.1 ∈ 𝔪𝔮 • Λd} :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨bW.equivFun.symm w, (hker_iff_out w).mp hw⟩
        invFun := fun ⟨q, hq⟩ ↦ ⟨bW.equivFun q,
          (hker_iff_out (bW.equivFun q)).mpr (by rw [bW.equivFun.symm_apply_apply]
                                                 exact hq)⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (bW.equivFun.apply_symm_apply w)
        right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (bW.equivFun.symm_apply_apply q) }
    have hcard_ker : Nat.card ↥(LinearMap.ker G.mulVecLin) = (Ideal.absNorm 𝔮.asIdeal) ^ 2 := by
      rw [Nat.card_congr eKerSub]
      exact natCard_adicRadSubquotient_eq H hfull hint hmap hle_smul hcard_dual
    have hq1 : 1 < Ideal.absNorm 𝔮.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔮
    have hq2_gt : 1 < (Ideal.absNorm 𝔮.asIdeal) ^ 2 := one_lt_pow₀ hq1 (by norm_num)
    have hdim_ker : Module.finrank kQ ↥(LinearMap.ker G.mulVecLin) = 1 := by
      have hm := Module.natCard_eq_pow_finrank (K := kQ) (V := ↥(LinearMap.ker G.mulVecLin))
      rw [hcard_ker, hcardQ] at hm
      have hm' : (Ideal.absNorm 𝔮.asIdeal ^ 2) ^ 1 =
          (Ideal.absNorm 𝔮.asIdeal ^ 2) ^ Module.finrank kQ ↥(LinearMap.ker G.mulVecLin) :=
        (pow_one _).trans hm
      exact (Nat.pow_right_injective hq2_gt hm').symm
    have hrn := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
    dsimp only [Matrix.rank, G, kQ] at hdim_ker hrn ⊢
    rw [hdim_ker, Module.finrank_fin_fun] at hrn
    omega
  have hQ_cast : ((Nat.card {c : ↥L' ⧸
      (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔮.asIdeal • L').comap L'.subtype //
      ∃ t : 𝓞 F, t - 1 ∈ 𝔮.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F t} : ℕ) : ℚ) =
      ((Ideal.absNorm 𝔮.asIdeal : ℤ) ^ (2 * n - (n - 1) - 1) *
        ((Ideal.absNorm 𝔮.asIdeal : ℤ) ^ (n - 1) - (-1 : ℤ) ^ (n - 1)) : ℤ) := by exact_mod_cast hZ
  rw [hQ_cast, localCongruenceFactor_of_mem hσ H n h𝔮]
  have hq_pos : (Ideal.absNorm 𝔮.asIdeal : ℚ) ≠ 0 := by
    have hq1 := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔮
    exact_mod_cast (by omega : Ideal.absNorm 𝔮.asIdeal ≠ 0)
  have hqn : ((Ideal.absNorm 𝔮.asIdeal : ℚ) ^ (n - 1)) ≠ 0 := pow_ne_zero (n - 1) hq_pos
  have hexp1 : 2 * n - (n - 1) - 1 = n := by omega
  have hexp2 : 2 * n - 1 = n + (n - 1) := by omega
  push_cast
  rw [hexp1, hexp2, pow_add]
  field_simp [hqn]

end InertCongruenceCounts

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.InertCongruenceCounts
