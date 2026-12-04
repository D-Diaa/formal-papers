/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.UnitLatticeSplitting
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.IntegralUnits
public import TauCeti.NumberTheory.RamificationInertia.Galois

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.NumberField.Discriminant.Ramification
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Tame
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.GaloisAction
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units
import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
import TauCeti.RingTheory.DedekindDomain.Factorization

import TauCeti.RingTheory.Norm.Quadratic

/-!
# Non-Split Semilocal Hermitian Lattices and Unramified Inert Duality

Let $E / F$ be a quadratic extension ($[E : F] = 2$, $\sigma \ne 1$) of number fields and let
$(V, H)$ be a Hermitian space over $(E / F, \sigma)$ (`PaperLib.UnitaryShimura.CMHermitianSpace`).
Building on `UnitLatticeSplitting` and following H. Braun (*Ann. of Math.* (2) **42** (1941),
831–868), R. Jacobowitz (*Amer. J. Math.* **84** (1962), 441–465), G. Shimura (*Euler Products and
Eisenstein Series*, CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ.
Math. Inst. Hautes Études Sci.* **93** (2001), 149–196), this module proves under standard Lean
axioms (`0` megatheorems):

1. **Non-split local extension and base-changed Hermitian space**:
   `nonSplit_card_eq_one`, `nonSplit_unique_liesOver`, `nonSplit_mem_stabilizer`,
   `nonsplitLocalAut`, `nonsplitInvolution`, `nonsplitVecEquiv`, `nonSplitSpace`, and
   `nonSplit_unitary_iff`.
2. **Semilocal lattice transport and unramified inert duality**:
   `toNonsplitSubmodule`, `ofNonsplitSubmodule`, `adicBaseLattice_oe_stable`,
   `localHermitianDual_oe_stable`, `isFullLocal_toNonsplit_adicBaseLattice`,
   `inert_local_ring_props`, and `inert_unramified_dual_eq`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus
  LocalFiberCounts InertLatticeProjection InertFiberCounts InertCongruenceCounts
  SplitCongruenceCounts LocalCongruenceCounts UnitLatticeSplitting
open scoped AdicCompletionExtension Matrix NumberField Pointwise TensorProduct ValuativeRel
  WithZero nonZeroDivisors AdicLatticeGluing GenusInvariance AdicHermitianGenus HermitianWittHasse
  LevelGenusMass QuasiSelfDual QuasiDualGenus LocalFiberCounts InertLatticeProjection
  InertFiberCounts InertCongruenceCounts SplitCongruenceCounts LocalCongruenceCounts
  UnitLatticeSplitting

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.SemilocalFiberLattices
section NonSplitSemilocalLattice

/-- At any ramified or inert prime `𝔭`, there is a unique prime of `𝓞 E` above `𝔭`. -/
theorem nonSplit_card_eq_one {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hns : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E ∨ IsInertPrime F E 𝔭) :
    (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1 := by
  rcases hns with hram | hinert
  · obtain ⟨Q, hQ_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭
    have : Q.asIdeal.LiesOver 𝔭.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hQ_under
    exact (ramified_card_and_inertiaDeg hram Q.asIdeal).1
  · exact ((isInertPrime_def F E 𝔭).mp hinert).2

/-- Uniqueness of the prime `Q : HeightOneSpectrum (𝓞 E)` above `𝔭` when `card = 1`. -/
theorem nonSplit_unique_liesOver {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q₁ Q₂ : HeightOneSpectrum (𝓞 E)) [Q₁.asIdeal.LiesOver 𝔭.asIdeal]
    (hQ₂ : Q₂.asIdeal.LiesOver 𝔭.asIdeal) :
    Q₁ = Q₂ := by
  have : Q₂.asIdeal.LiesOver 𝔭.asIdeal := hQ₂
  obtain ⟨P, hP⟩ := Finset.card_eq_one.mp hcard1
  have h1 : Q₁.asIdeal ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) :=
    (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mpr ⟨Q₁.isPrime, inferInstance⟩
  have h2 : Q₂.asIdeal ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) :=
    (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mpr ⟨Q₂.isPrime, inferInstance⟩
  rw [hP, Finset.mem_singleton] at h1 h2
  exact HeightOneSpectrum.ext (h1.trans h2.symm)

/-- When `card = 1`, every `F`-automorphism `σ` of `E` stabilizes `Q.asIdeal`. -/
theorem nonSplit_mem_stabilizer {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (σ : E ≃ₐ[F] E) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    σ ∈ MulAction.stabilizer (E ≃ₐ[F] E) Q.asIdeal := by
  let P : 𝔭.asIdeal.primesOver (𝓞 E) := ⟨Q.asIdeal, ⟨Q.isPrime, inferInstance⟩⟩
  rw [← TauCeti.stabilizer_primesOver_ringOfIntegers F E P, MulAction.mem_stabilizer_iff]
  have hne : (σ • P).1 ≠ ⊥ := fun h0 ↦ 𝔭.ne_bot <| by
    have hov := (Ideal.liesOver_iff (σ • P).1 𝔭.asIdeal).mp (σ • P).2.2
    rwa [h0, Ideal.under_bot] at hov
  let Q' : HeightOneSpectrum (𝓞 E) := ⟨(σ • P).1, (σ • P).2.1, hne⟩
  have : Q'.asIdeal.LiesOver 𝔭.asIdeal := (σ • P).2.2
  exact Subtype.ext
    (congrArg HeightOneSpectrum.asIdeal (nonSplit_unique_liesOver hcard1 Q' Q inferInstance))

/-- Local `F_𝔭`-algebra automorphism `σ_Q` of `E_Q` induced by `σ` at a non-split prime. -/
@[expose]
def nonsplitLocalAut {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (σ : E ≃ₐ[F] E) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    Q.adicCompletion E ≃ₐ[𝔭.adicCompletion F] Q.adicCompletion E :=
  HeightOneSpectrum.decompositionHom 𝔭 Q ⟨σ, nonSplit_mem_stabilizer σ hcard1 Q⟩

/-- Basic Galois and degree-two properties of `nonsplitLocalAut`. -/
theorem nonsplitLocalAut_props {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    let σQ := nonsplitLocalAut σ hcard1 Q
    σQ ≠ 1 ∧ Function.Involutive σQ ∧
      (∀ x : E, σQ (algebraMap E (Q.adicCompletion E) x) =
        algebraMap E (Q.adicCompletion E) (σ x)) ∧
      Algebra.IsQuadraticExtension (𝔭.adicCompletion F) (Q.adicCompletion E) := by
  intro σQ
  have hne1 : σQ ≠ 1 := fun h1 ↦ hσ <| by
    have hinj := HeightOneSpectrum.decompositionHom_injective 𝔭 Q
      (h1.trans (map_one (HeightOneSpectrum.decompositionHom 𝔭 Q)).symm)
    exact congrArg Subtype.val hinj
  have hinv : Function.Involutive σQ := fun z ↦ by
    have hsq : (⟨σ, nonSplit_mem_stabilizer σ hcard1 Q⟩ :
        MulAction.stabilizer (E ≃ₐ[F] E) Q.asIdeal) *
        ⟨σ, nonSplit_mem_stabilizer σ hcard1 Q⟩ = 1 :=
      Subtype.ext (AlgEquiv.ext fun x ↦ cmInvolutive_of_ne_one hσ x)
    have hm := congrArg (HeightOneSpectrum.decompositionHom 𝔭 Q) hsq
    rw [map_mul, map_one] at hm
    exact DFunLike.congr_fun hm z
  have halg : ∀ x : E, σQ (algebraMap E (Q.adicCompletion E) x) =
      algebraMap E (Q.adicCompletion E) (σ x) :=
    fun x ↦ HeightOneSpectrum.decompositionHom_algebraMap
      (v := 𝔭) (w := Q) ⟨σ, nonSplit_mem_stabilizer σ hcard1 Q⟩ x
  have hquad : Algebra.IsQuadraticExtension (𝔭.adicCompletion F) (Q.adicCompletion E) := by
    let _ : Fintype {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal} :=
      Fintype.ofFinite _
    have hsum := 𝔭.sum_finrank_adicCompletion_of_finite (K := F) (B := 𝓞 E) (L := E)
    rw [Algebra.IsQuadraticExtension.finrank_eq_two F E,
      Finset.sum_eq_single (⟨Q, inferInstance⟩ :
        {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal})] at hsum
    · exact ⟨hsum⟩
    · intro w _ hne
      exact False.elim
        (hne (Subtype.ext (nonSplit_unique_liesOver hcard1 w.1 Q inferInstance)))
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  exact ⟨hne1, hinv, halg, hquad⟩

/-- Ring involution on `Q.adicCompletionIntegers E` induced by `nonsplitLocalAut`. -/
@[expose]
def nonsplitInvolution {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (σ : E ≃ₐ[F] E) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    Q.adicCompletionIntegers E →+* Q.adicCompletionIntegers E where
  toFun r := ⟨nonsplitLocalAut σ hcard1 Q r.1, by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    change Valued.v (HeightOneSpectrum.decompositionHom 𝔭 Q
      ⟨σ, nonSplit_mem_stabilizer σ hcard1 Q⟩ r.1) ≤ 1
    rw [HeightOneSpectrum.valued_decompositionHom]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp r.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

/-- Involutivity, compatibility, and maximal-ideal invariance of `nonsplitInvolution`. -/
theorem nonsplitInvolution_props {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    let σR₁ := nonsplitInvolution σ hcard1 Q
    let σQ := nonsplitLocalAut σ hcard1 Q
    Function.Involutive σR₁ ∧
      (∀ r : Q.adicCompletionIntegers E,
        σQ (algebraMap (Q.adicCompletionIntegers E) (Q.adicCompletion E) r) =
          algebraMap (Q.adicCompletionIntegers E) (Q.adicCompletion E) (σR₁ r)) ∧
      (∀ r₀ : 𝔭.adicCompletionIntegers F,
        σR₁ (algebraMap (𝔭.adicCompletionIntegers F) (Q.adicCompletionIntegers E) r₀) =
          algebraMap (𝔭.adicCompletionIntegers F) (Q.adicCompletionIntegers E) r₀) ∧
      (∀ x ∈ IsLocalRing.maximalIdeal (Q.adicCompletionIntegers E),
        σR₁ x ∈ IsLocalRing.maximalIdeal (Q.adicCompletionIntegers E)) := by
  intro σR₁ σQ
  obtain ⟨_, hinv, _, _⟩ := nonsplitLocalAut_props hσ hcard1 Q
  refine ⟨fun r ↦ Subtype.ext (hinv r.1), fun _ ↦ rfl, fun r₀ ↦ Subtype.ext ?_, fun x hx ↦ ?_⟩
  · change σQ (algebraMap (𝔭.adicCompletionIntegers F) (Q.adicCompletionIntegers E) r₀ :
        Q.adicCompletion E) = _
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
      HeightOneSpectrum.coe_adicCompletionIntegersExtension,
      ← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
    exact σQ.commutes (r₀ : 𝔭.adicCompletion F)
  · have hx' : Valued.v (x.1 : Q.adicCompletion E) < 1 :=
      (Valuation.mem_maximalIdeal_iff
        (v := (Valued.v : Valuation (Q.adicCompletion E) ℤᵐ⁰))).mp hx
    refine (Valuation.mem_maximalIdeal_iff
      (v := (Valued.v : Valuation (Q.adicCompletion E) ℤᵐ⁰))).mpr ?_
    change Valued.v (HeightOneSpectrum.decompositionHom 𝔭 Q
      ⟨σ, nonSplit_mem_stabilizer σ hcard1 Q⟩ x.1) < 1
    rwa [HeightOneSpectrum.valued_decompositionHom]

/-- `F_𝔭`-linear equivalence between `F_𝔭 ⊗[F] E` and `E_Q` at a non-split prime. -/
@[expose]
def nonsplitFieldEquiv {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    (𝔭.adicCompletion F ⊗[F] E) ≃ₐ[𝔭.adicCompletion F] Q.adicCompletion E :=
  let wQ : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal} := ⟨Q, inferInstance⟩
  have huniq : ∀ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal}, w = wQ :=
    fun w ↦ Subtype.ext (nonSplit_unique_liesOver hcard1 w.1 Q inferInstance)
  (𝔭.adicCompletionSemilocalEquiv F (𝓞 E) E).trans
    { toFun := fun f ↦ f wQ
      invFun := fun z w ↦ (huniq w).symm ▸ z
      left_inv := fun f ↦ funext fun w ↦ by
        cases huniq w
        rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }

private theorem nonsplitFieldEquiv_tmul {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (c : 𝔭.adicCompletion F) (a : E) :
    nonsplitFieldEquiv hcard1 Q (c ⊗ₜ[F] a) =
      algebraMap (𝔭.adicCompletion F) (Q.adicCompletion E) c *
        algebraMap E (Q.adicCompletion E) a :=
  𝔭.adicCompletionSemilocalEquiv_tmul c a ⟨Q, inferInstance⟩

/-- Canonical `F_𝔭`-linear isomorphism `(F_𝔭 ⊗[F] V) ≃ₗ[F_𝔭] (E_Q ⊗[E] V)` at a non-split prime. -/
@[expose]
def nonsplitVecEquiv {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    (𝔭.adicCompletion F ⊗[F] V) ≃ₗ[𝔭.adicCompletion F] (Q.adicCompletion E ⊗[E] V) :=
  let K₀ := 𝔭.adicCompletion F
  let K₁ := Q.adicCompletion E
  let fwd : (K₀ ⊗[F] V) →ₗ[K₀] (K₁ ⊗[E] V) :=
    LinearMap.liftBaseChange K₀ ((TensorProduct.mk E K₁ V 1).restrictScalars F)
  LinearEquiv.ofBijective fwd (by
    have ⟨_, _, _, hquadK⟩ := nonsplitLocalAut_props hσ hcard1 Q
    let eKE := nonsplitFieldEquiv hcard1 Q
    let mulAct : (K₀ ⊗[F] E) →ₗ[K₀] (V →ₗ[F] (K₀ ⊗[F] V)) :=
      LinearMap.liftBaseChange K₀
        { toFun := fun a ↦ (TensorProduct.mk F K₀ V 1).comp
            ((LinearMap.lsmul E V a).restrictScalars F)
          map_add' := fun a₁ a₂ ↦ LinearMap.ext fun v ↦ by
            change (1 : K₀) ⊗ₜ[F] ((a₁ + a₂) • v) =
              (1 : K₀) ⊗ₜ[F] (a₁ • v) + (1 : K₀) ⊗ₜ[F] (a₂ • v)
            rw [add_smul, TensorProduct.tmul_add]
          map_smul' := fun r a ↦ by
            dsimp only [RingHom.id_apply]
            ext v
            change (1 : K₀) ⊗ₜ[F] ((r • a) • v) = r • ((1 : K₀) ⊗ₜ[F] (a • v))
            rw [smul_assoc, TensorProduct.tmul_smul] }
    have hmulAct_tmul : ∀ (c : K₀) (a : E) (v : V), mulAct (c ⊗ₜ[F] a) v = c ⊗ₜ[F] (a • v) :=
      fun c a v ↦ by
        rw [show c ⊗ₜ[F] a = c • ((1 : K₀) ⊗ₜ[F] a) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          mulAct.map_smul, LinearMap.smul_apply, LinearMap.liftBaseChange_tmul, one_smul]
        change c • ((1 : K₀) ⊗ₜ[F] (a • v)) = c ⊗ₜ[F] (a • v)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hfwd_mulAct : ∀ (ξ : K₀ ⊗[F] E) (v : V), fwd (mulAct ξ v) = (eKE ξ) ⊗ₜ[E] v := by
      intro ξ v
      induction ξ using TensorProduct.inductionOn with
      | add ξ₁ ξ₂ ih₁ ih₂ =>
        rw [map_add, LinearMap.add_apply, map_add, ih₁, ih₂, map_add, TensorProduct.add_tmul]
      | tmul c a =>
        rw [hmulAct_tmul, LinearMap.liftBaseChange_tmul]
        change c • ((1 : K₁) ⊗ₜ[E] (a • v)) = (nonsplitFieldEquiv hcard1 Q (c ⊗ₜ[F] a)) ⊗ₜ[E] v
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
          Algebra.smul_def, nonsplitFieldEquiv_tmul]
    have hsurj : Function.Surjective fwd := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ ih₁ ih₂ =>
        obtain ⟨z₁, rfl⟩ := ih₁
        obtain ⟨z₂, rfl⟩ := ih₂
        exact ⟨z₁ + z₂, map_add fwd z₁ z₂⟩
      | tmul k₁ v =>
        exact ⟨mulAct (eKE.symm k₁) v, by rw [hfwd_mulAct, eKE.apply_symm_apply]⟩
    have : FiniteDimensional F E := Module.finite_of_finrank_pos
      (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]
          omega)
    have : FiniteDimensional F V := Module.Finite.trans E V
    have : FiniteDimensional K₀ K₁ := Module.finite_of_finrank_pos
      (by rw [Algebra.IsQuadraticExtension.finrank_eq_two K₀ K₁]
          omega)
    have : FiniteDimensional K₁ (K₁ ⊗[E] V) := inferInstance
    have : FiniteDimensional K₀ (K₁ ⊗[E] V) := Module.Finite.trans K₁ (K₁ ⊗[E] V)
    have hdim : Module.finrank K₀ (K₀ ⊗[F] V) = Module.finrank K₀ (K₁ ⊗[E] V) := by
      rw [Module.finrank_baseChange, ← Module.finrank_mul_finrank F E V,
        Algebra.IsQuadraticExtension.finrank_eq_two F E,
        ← Module.finrank_mul_finrank K₀ K₁ (K₁ ⊗[E] V),
        Algebra.IsQuadraticExtension.finrank_eq_two K₀ K₁, Module.finrank_baseChange]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩)

/-- Action of `nonsplitVecEquiv` on pure tensors. -/
@[scoped simp]
theorem nonsplitVecEquiv_tmul {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (c : 𝔭.adicCompletion F) (v : V) :
    nonsplitVecEquiv hσ hcard1 Q (c ⊗ₜ[F] v) =
      (algebraMap (𝔭.adicCompletion F) (Q.adicCompletion E) c) ⊗ₜ[E] v := by
  change (LinearMap.liftBaseChange (𝔭.adicCompletion F)
    ((TensorProduct.mk E (Q.adicCompletion E) V 1).restrictScalars F)) (c ⊗ₜ[F] v) = _
  rw [LinearMap.liftBaseChange_tmul]
  change c • ((1 : Q.adicCompletion E) ⊗ₜ[E] v) = _
  rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

/-- `E`-equivariance of `nonsplitVecEquiv`. -/
theorem nonsplitVecEquiv_actE {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (a : E) (z : 𝔭.adicCompletion F ⊗[F] V) :
    nonsplitVecEquiv hσ hcard1 Q
      ((((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F)) z) =
      algebraMap E (Q.adicCompletion E) a • nonsplitVecEquiv hσ hcard1 Q z := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, smul_add, ih₁, ih₂]
  | tmul c v =>
    change nonsplitVecEquiv hσ hcard1 Q (c ⊗ₜ[F] (a • v)) = _
    rw [nonsplitVecEquiv_tmul, nonsplitVecEquiv_tmul, ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul, mul_comm]

/-- Completed sesquilinear form on `E_Q ⊗[E] V` at a non-split prime. -/
@[expose]
def nonsplitFormMap {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V]
    (H : CMHermitianSpace F E σ V) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    let K₁ := Q.adicCompletion E
    let σQ := nonsplitLocalAut σ hcard1 Q
    (K₁ ⊗[E] V) →ₗ[K₁] (K₁ ⊗[E] V) →ₛₗ[(σQ : K₁ →+* K₁)] K₁ :=
  let K₁ := Q.adicCompletion E
  let σQ := nonsplitLocalAut σ hcard1 Q
  let pairRight : V → (K₁ ⊗[E] V) →ₗ[K₁] K₁ := fun v ↦
    LinearMap.liftBaseChange K₁
      { toFun := fun u ↦ algebraMap E K₁ (H.form u v)
        map_add' := fun u₁ u₂ ↦ by rw [map_add, LinearMap.add_apply, map_add]
        map_smul' := fun a u ↦ by
          rw [H.form_smul_left, map_mul, RingHom.id_apply, Algebra.smul_def] }
  let conjForm : (K₁ ⊗[E] V) → (K₁ ⊗[E] V) →ₗ[K₁] K₁ := fun x ↦
    LinearMap.liftBaseChange K₁
      { toFun := fun v ↦ σQ (pairRight v x)
        map_add' := fun v₁ v₂ ↦ by
          have hv : ∀ y : K₁ ⊗[E] V, pairRight (v₁ + v₂) y = pairRight v₁ y + pairRight v₂ y :=
            fun y ↦ by
              induction y using TensorProduct.inductionOn with
              | add y₁ y₂ ih₁ ih₂ =>
                rw [map_add, map_add, map_add, ih₁, ih₂]
                abel
              | tmul k₁ u =>
                change k₁ • algebraMap E K₁ (H.form u (v₁ + v₂)) =
                  k₁ • algebraMap E K₁ (H.form u v₁) + k₁ • algebraMap E K₁ (H.form u v₂)
                rw [map_add, map_add, smul_add]
          rw [hv x, map_add]
        map_smul' := fun a v ↦ by
          obtain ⟨_, hσQ_inv, hσQ_alg, _⟩ := nonsplitLocalAut_props hσ hcard1 Q
          have hpv : ∀ y : K₁ ⊗[E] V,
              pairRight (a • v) y = σQ (algebraMap E K₁ a) * pairRight v y := fun y ↦ by
            induction y using TensorProduct.inductionOn with
            | add y₁ y₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, mul_add]
            | tmul k₁ u =>
              change k₁ • algebraMap E K₁ (H.form u (a • v)) =
                σQ (algebraMap E K₁ a) * (k₁ • algebraMap E K₁ (H.form u v))
              rw [smul_eq_mul, smul_eq_mul, H.form_smul_right, map_mul, ← hσQ_alg a]
              ring
          dsimp only [RingHom.id_apply]
          rw [hpv x, map_mul, hσQ_inv, Algebra.smul_def] }
  { toFun := fun x ↦
      { toFun := fun y ↦ σQ (conjForm x y)
        map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add]
        map_smul' := fun c y ↦ by
          rw [LinearMap.map_smul, smul_eq_mul, map_mul]
          rfl }
    map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
      have hcf_add : conjForm (x₁ + x₂) y = conjForm x₁ y + conjForm x₂ y := by
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ ih₁ ih₂ =>
          rw [map_add, map_add, map_add, ih₁, ih₂]
          abel
        | tmul k₂ v =>
          change k₂ • σQ (pairRight v (x₁ + x₂)) =
            k₂ • σQ (pairRight v x₁) + k₂ • σQ (pairRight v x₂)
          rw [map_add, map_add, smul_add]
      change σQ (conjForm (x₁ + x₂) y) = σQ (conjForm x₁ y) + σQ (conjForm x₂ y)
      rw [hcf_add, map_add]
    map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
      obtain ⟨_, hσQ_inv, _, _⟩ := nonsplitLocalAut_props hσ hcard1 Q
      have hcf_smul : conjForm (c • x) y = σQ c * conjForm x y := by
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, mul_add]
        | tmul k₂ v =>
          change k₂ • σQ (pairRight v (c • x)) = σQ c * (k₂ • σQ (pairRight v x))
          rw [LinearMap.map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul]
          ring
      change σQ (conjForm (c • x) y) = c * σQ (conjForm x y)
      rw [hcf_smul, map_mul, hσQ_inv] }

private theorem nonsplitFormMap_tmul {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V]
    (H : CMHermitianSpace F E σ V) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (k₁ k₂ : Q.adicCompletion E) (u v : V) :
    nonsplitFormMap hσ H hcard1 Q (k₁ ⊗ₜ[E] u) (k₂ ⊗ₜ[E] v) =
      k₁ * nonsplitLocalAut σ hcard1 Q k₂ * algebraMap E (Q.adicCompletion E) (H.form u v) := by
  let σQ := nonsplitLocalAut σ hcard1 Q
  obtain ⟨_, hσQ_inv, _, _⟩ := nonsplitLocalAut_props hσ hcard1 Q
  change σQ (k₂ • σQ (k₁ • algebraMap E (Q.adicCompletion E) (H.form u v))) = _
  rw [smul_eq_mul, smul_eq_mul, map_mul, hσQ_inv]
  ring

/-- Base-changed local `(E_Q / F_𝔭)`-Hermitian space on `E_Q ⊗[E] V` at a non-split prime. -/
@[expose]
def nonSplitSpace {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    CMHermitianSpace (𝔭.adicCompletion F) (Q.adicCompletion E)
      (nonsplitLocalAut σ hcard1 Q) (Q.adicCompletion E ⊗[E] V) where
  form := nonsplitFormMap hσ H hcard1 Q
  symm x y := by
    let σQ := nonsplitLocalAut σ hcard1 Q
    obtain ⟨_, hσQ_inv, hσQ_alg, _⟩ := nonsplitLocalAut_props hσ hcard1 Q
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ ih₁ ih₂ =>
      rw [map_add (nonsplitFormMap hσ H hcard1 Q y), ih₁, ih₂,
        map_add (nonsplitFormMap hσ H hcard1 Q), LinearMap.add_apply, map_add σQ]
    | tmul k₁ u =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ ih₁ ih₂ =>
        rw [map_add (nonsplitFormMap hσ H hcard1 Q), LinearMap.add_apply, ih₁, ih₂,
          map_add (nonsplitFormMap hσ H hcard1 Q _), map_add σQ]
      | tmul k₂ v =>
        rw [nonsplitFormMap_tmul, nonsplitFormMap_tmul, map_mul, map_mul, hσQ_inv, hσQ_alg,
          H.symm u v]
        ring
  nondegenerate x hx := by
    let K₁ := Q.adicCompletion E
    let bE := Module.finBasis E V
    let bK : Module.Basis (Fin (Module.finrank E V)) K₁ (K₁ ⊗[E] V) := bE.baseChange K₁
    let c : Fin (Module.finrank E V) → K₁ := bK.equivFun x
    have hx_sum : x = ∑ i, c i • ((1 : K₁) ⊗ₜ[E] bE i) := by
      conv_lhs => rw [← bK.sum_equivFun x]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Module.Basis.baseChange_apply]
    let M : Matrix (Fin (Module.finrank E V)) (Fin (Module.finrank E V)) K₁ :=
      (algebraMap E K₁).mapMatrix (cmGramMatrix H bE).transpose
    have hmul0 : M.mulVec c = 0 := funext fun j ↦ by
      have hj := hx ((1 : K₁) ⊗ₜ[E] bE j)
      rw [hx_sum, map_sum (nonsplitFormMap hσ H hcard1 Q), LinearMap.sum_apply] at hj
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct, ← hj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.map_smul, LinearMap.smul_apply, nonsplitFormMap_tmul, map_one, mul_one,
        one_mul, smul_eq_mul, mul_comm]
      rfl
    have hdet_ne : M.det ≠ 0 := by
      rw [← RingHom.map_det, Matrix.det_transpose, ← algebraMap_cmGramDet H hσ bE]
      exact (map_ne_zero (algebraMap E K₁)).mpr
        ((map_ne_zero (algebraMap F E)).mpr (cmGramDet H hσ bE).ne_zero)
    have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmul0
    rw [hx_sum, hc0]
    simp

/-- Evaluation of `(nonSplitSpace hσ H hcard1 Q).form` on pure tensors. -/
@[scoped simp]
theorem nonSplitSpace_form_tmul {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (k₁ k₂ : Q.adicCompletion E) (u v : V) :
    (nonSplitSpace hσ H hcard1 Q).form (k₁ ⊗ₜ[E] u) (k₂ ⊗ₜ[E] v) =
      k₁ * nonsplitLocalAut σ hcard1 Q k₂ * algebraMap E (Q.adicCompletion E) (H.form u v) :=
  nonsplitFormMap_tmul hσ H hcard1 Q k₁ k₂ u v

/-- Compatibility of `nonSplitSpace` trace and quadratic forms with `baseChange` via
`nonsplitVecEquiv`. -/
theorem nonSplitSpace_symm_and_quad {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    let eV := nonsplitVecEquiv (V := V) hσ hcard1 Q
    let H₁ := nonSplitSpace hσ H hcard1 Q
    (∀ z₁ z₂ : 𝔭.adicCompletion F ⊗[F] V,
      H₁.symmFForm (eV z₁) (eV z₂) = H.symmFForm.baseChange (𝔭.adicCompletion F) z₁ z₂) ∧
    (∀ z : 𝔭.adicCompletion F ⊗[F] V,
      H₁.quadFForm (eV z) = H.quadFForm.baseChange (𝔭.adicCompletion F) z) := by
  intro eV H₁
  let K₀ := 𝔭.adicCompletion F
  let K₁ := Q.adicCompletion E
  obtain ⟨hσQ_ne, _, hσQ_alg, hquadK⟩ := nonsplitLocalAut_props hσ hcard1 Q
  have htr_compat : ∀ w : E,
      Algebra.trace K₀ K₁ (algebraMap E K₁ w) = algebraMap F K₀ (Algebra.trace F E w) := fun w ↦
    (algebraMap K₀ K₁).injective <| by
      rw [Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K₀ K₁ hσQ_ne, hσQ_alg, ← map_add,
        ← IsScalarTower.algebraMap_apply F K₀ K₁, IsScalarTower.algebraMap_apply F E K₁,
        Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ]
  have hsymm : ∀ z₁ z₂ : K₀ ⊗[F] V,
      H₁.symmFForm (eV z₁) (eV z₂) = H.symmFForm.baseChange K₀ z₁ z₂ := by
    intro z₁
    induction z₁ using TensorProduct.inductionOn with
    | add x₁ x₂ ih₁ ih₂ =>
      intro z₂
      rw [map_add, map_add, LinearMap.add_apply, map_add (H.symmFForm.baseChange K₀),
        LinearMap.add_apply, ih₁, ih₂]
    | tmul c₁ u =>
      intro z₂
      induction z₂ using TensorProduct.inductionOn with
      | add y₁ y₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
      | tmul c₂ v =>
        rw [nonsplitVecEquiv_tmul, nonsplitVecEquiv_tmul, CMHermitianSpace.symmFForm_apply,
          nonSplitSpace_form_tmul, AlgEquiv.commutes, ← map_mul, ← Algebra.smul_def (c₁ * c₂),
          (Algebra.trace K₀ K₁).map_smul, htr_compat, LinearMap.BilinForm.baseChange_tmul,
          CMHermitianSpace.symmFForm_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
  refine ⟨hsymm, fun z ↦ ?_⟩
  apply mul_left_cancel₀ (two_ne_zero : (2 : K₀) ≠ 0)
  have h1 : 2 * H₁.quadFForm (eV z) = H₁.symmFForm (eV z) (eV z) := by
    apply (algebraMap K₀ K₁).injective
    have hself : nonsplitLocalAut σ hcard1 Q (H₁.form (eV z) (eV z)) = H₁.form (eV z) (eV z) :=
      (H₁.symm (eV z) (eV z)).symm
    rw [map_mul, map_ofNat, H₁.algebraMap_quadFForm hσQ_ne, CMHermitianSpace.symmFForm_apply,
      Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K₀ K₁ hσQ_ne, hself]
    ring
  have h2 : 2 * H.quadFForm.baseChange K₀ z = H.symmFForm.baseChange K₀ z z := by
    rw [← polar_quadFForm_baseChange hσ H z z, QuadraticMap.polar_self, two_nsmul]
    ring
  rw [h1, h2, hsymm]

/-- Correspondence between `localAdicUnitary H 𝔭` and `E_Q`-linear `nonSplitSpace`-isometries. -/
theorem nonSplit_unitary_iff {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    let eV := nonsplitVecEquiv (V := V) hσ hcard1 Q
    let H₁ := nonSplitSpace hσ H hcard1 Q
    (∀ g : localAdicUnitary H 𝔭,
      ∃ g₁ : (Q.adicCompletion E ⊗[E] V) ≃ₗ[Q.adicCompletion E] (Q.adicCompletion E ⊗[E] V),
        (∀ x : Q.adicCompletion E ⊗[E] V, g₁ x = eV (g.1 (eV.symm x))) ∧
        (∀ x y : Q.adicCompletion E ⊗[E] V, H₁.form (g₁ x) (g₁ y) = H₁.form x y)) ∧
    (∀ (g₁ : (Q.adicCompletion E ⊗[E] V) ≃ₗ[Q.adicCompletion E] (Q.adicCompletion E ⊗[E] V)),
      (∀ x y : Q.adicCompletion E ⊗[E] V, H₁.form (g₁ x) (g₁ y) = H₁.form x y) →
      ∃ g : localAdicUnitary H 𝔭, ∀ z : 𝔭.adicCompletion F ⊗[F] V, eV (g.1 z) = g₁ (eV z)) := by
  intro eV H₁
  let K₀ := 𝔭.adicCompletion F
  let K₁ := Q.adicCompletion E
  obtain ⟨hσQ_ne, _, _, hquadK⟩ := nonsplitLocalAut_props hσ hcard1 Q
  obtain ⟨_, hquad⟩ := nonSplitSpace_symm_and_quad hσ H hcard1 Q
  refine ⟨fun g ↦ ?_, fun g₁ hg₁ ↦ ?_⟩
  · obtain ⟨hg_comm, hg_quad⟩ := mem_localAdicUnitary_iff.mp g.2
    let fK₀ : (K₁ ⊗[E] V) ≃ₗ[K₀] (K₁ ⊗[E] V) := eV.symm.trans (g.1.trans eV)
    have hf_smul : ∀ (c : K₁) (x : K₁ ⊗[E] V), fK₀ (c • x) = c • fK₀ x := by
      intro c x
      obtain ⟨ξ, rfl⟩ : ∃ ξ : K₀ ⊗[F] E, nonsplitFieldEquiv hcard1 Q ξ = c :=
        (nonsplitFieldEquiv hcard1 Q).surjective c
      induction ξ using TensorProduct.inductionOn with
      | add ξ₁ ξ₂ ih₁ ih₂ => rw [map_add, add_smul, map_add, ih₁, ih₂, add_smul]
      | tmul c₀ a =>
        rw [nonsplitFieldEquiv_tmul, mul_smul, mul_smul, IsScalarTower.algebraMap_smul K₁ c₀,
          fK₀.map_smul, ← IsScalarTower.algebraMap_smul K₁ c₀]
        refine congrArg (fun w : K₁ ⊗[E] V ↦ (algebraMap K₀ K₁ c₀) • w) ?_
        change eV (g.1 (eV.symm (algebraMap E K₁ a • x))) =
          algebraMap E K₁ a • eV (g.1 (eV.symm x))
        have hx' : eV ((((LinearMap.lsmul E V a).restrictScalars F).baseChange K₀) (eV.symm x)) =
            algebraMap E K₁ a • x := by
          rw [nonsplitVecEquiv_actE, eV.apply_symm_apply]
        rw [← hx', eV.symm_apply_apply]
        have hc := LinearMap.congr_fun (hg_comm a) (eV.symm x)
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
        rw [hc, nonsplitVecEquiv_actE]
    let g₁ : (K₁ ⊗[E] V) ≃ₗ[K₁] (K₁ ⊗[E] V) := { fK₀ with map_smul' := hf_smul }
    refine ⟨g₁, fun _ ↦ rfl, fun x y ↦ ?_⟩
    have htr_eq : ∀ u w : K₁ ⊗[E] V, H₁.symmFForm (g₁ u) (g₁ w) = H₁.symmFForm u w := fun u w ↦ by
      have hpol : ∀ p q : K₁ ⊗[E] V, H₁.symmFForm p q =
          H₁.quadFForm (p + q) - H₁.quadFForm p - H₁.quadFForm q := fun p q ↦
        (algebraMap K₀ K₁).injective <| by
          rw [CMHermitianSpace.symmFForm_apply,
            Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K₀ K₁ hσQ_ne,
            map_sub, map_sub, H₁.algebraMap_quadFForm hσQ_ne, H₁.algebraMap_quadFForm hσQ_ne,
            H₁.algebraMap_quadFForm hσQ_ne, map_add H₁.form, LinearMap.add_apply,
            map_add (H₁.form p), map_add (H₁.form q)]
          rw [show H₁.form q p = nonsplitLocalAut σ hcard1 Q (H₁.form p q) from H₁.symm p q]
          ring
      have hq₁ : ∀ p : K₁ ⊗[E] V, H₁.quadFForm (g₁ p) = H₁.quadFForm p := fun p ↦ by
        change H₁.quadFForm (eV (g.1 (eV.symm p))) = H₁.quadFForm p
        rw [hquad, hg_quad, ← hquad, eV.apply_symm_apply]
      rw [hpol, hpol, ← map_add g₁, hq₁, hq₁, hq₁]
    obtain ⟨θ, hθ⟩ : ∃ θ : K₁, nonsplitLocalAut σ hcard1 Q θ ≠ θ := by
      by_contra! hall
      exact hσQ_ne (AlgEquiv.ext fun z ↦ (hall z).trans (AlgEquiv.one_apply z).symm)
    have hdiff_ne : θ - nonsplitLocalAut σ hcard1 Q θ ≠ 0 := sub_ne_zero.mpr hθ.symm
    set δ : K₁ := H₁.form (g₁ x) (g₁ y) - H₁.form x y
    have htr1 : H₁.form (g₁ x) (g₁ y) + nonsplitLocalAut σ hcard1 Q (H₁.form (g₁ x) (g₁ y)) =
        H₁.form x y + nonsplitLocalAut σ hcard1 Q (H₁.form x y) := by
      rw [← Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K₀ K₁ hσQ_ne,
        ← Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K₀ K₁ hσQ_ne]
      exact congrArg (algebraMap K₀ K₁) (htr_eq x y)
    have htr2 : θ * H₁.form (g₁ x) (g₁ y) +
          nonsplitLocalAut σ hcard1 Q (θ * H₁.form (g₁ x) (g₁ y)) =
        θ * H₁.form x y + nonsplitLocalAut σ hcard1 Q (θ * H₁.form x y) := by
      have hθx := congrArg (algebraMap K₀ K₁) (htr_eq (θ • x) y)
      rwa [CMHermitianSpace.symmFForm_apply, CMHermitianSpace.symmFForm_apply, g₁.map_smul,
        H₁.form_smul_left, H₁.form_smul_left,
        Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K₀ K₁ hσQ_ne,
        Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K₀ K₁ hσQ_ne] at hθx
    have hδ1 : (H₁.form (g₁ x) (g₁ y) - H₁.form x y) +
        (nonsplitLocalAut σ hcard1 Q (H₁.form (g₁ x) (g₁ y)) -
          nonsplitLocalAut σ hcard1 Q (H₁.form x y)) = 0 := by
      linear_combination htr1
    have hδ2 : (θ - nonsplitLocalAut σ hcard1 Q θ) * δ = 0 := by
      dsimp only [δ]
      rw [map_mul, map_mul] at htr2
      linear_combination htr2 - (nonsplitLocalAut σ hcard1 Q θ) * hδ1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hδ2).resolve_left hdiff_ne)
  · let g₀ : (K₀ ⊗[F] V) ≃ₗ[K₀] (K₀ ⊗[F] V) :=
      eV.trans ((g₁.restrictScalars K₀).trans eV.symm)
    refine ⟨⟨g₀, mem_localAdicUnitary_iff.mpr ⟨fun a ↦ LinearMap.ext fun z ↦ ?_, fun z ↦ ?_⟩⟩,
      fun z ↦ by
        change eV (eV.symm (g₁ (eV z))) = _
        rw [eV.apply_symm_apply]⟩
    · apply eV.injective
      change eV (eV.symm (g₁ (eV
          ((((LinearMap.lsmul E V a).restrictScalars F).baseChange K₀) z)))) =
        eV ((((LinearMap.lsmul E V a).restrictScalars F).baseChange K₀) (eV.symm (g₁ (eV z))))
      rw [eV.apply_symm_apply, nonsplitVecEquiv_actE, g₁.map_smul, nonsplitVecEquiv_actE,
        eV.apply_symm_apply]
    · rw [← hquad (g₀ z), ← hquad z]
      change H₁.quadFForm (eV (eV.symm (g₁ (eV z)))) = H₁.quadFForm (eV z)
      rw [eV.apply_symm_apply]
      apply (algebraMap K₀ K₁).injective
      rw [H₁.algebraMap_quadFForm hσQ_ne, H₁.algebraMap_quadFForm hσQ_ne, hg₁]

/-- Transport of an `𝓞 E`-stable `R_𝔭`-submodule of `F_𝔭 ⊗[F] V` to an `R_Q`-submodule of
`E_Q ⊗[E] V`. -/
@[expose]
def toNonsplitSubmodule {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V))
    (hOE : ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ →
      (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) z ∈ Λ) :
    Submodule (Q.adicCompletionIntegers E) (Q.adicCompletion E ⊗[E] V) where
  carrier := (nonsplitVecEquiv hσ hcard1 Q) '' (Λ : Set (𝔭.adicCompletion F ⊗[F] V))
  zero_mem' := ⟨0, Λ.zero_mem, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    exact ⟨z₁ + z₂, Λ.add_mem hz₁ hz₂, map_add (nonsplitVecEquiv hσ hcard1 Q) z₁ z₂⟩
  smul_mem' := by
    classical
    rintro r₁ _ ⟨z, hz, rfl⟩
    let wQ : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal} := ⟨Q, inferInstance⟩
    obtain ⟨t, ht⟩ := (𝔭.adicCompletionIntegersSemilocalEquiv F (𝓞 E) E).surjective (Pi.single wQ
      r₁)
    have hr₁_eq : (r₁ : Q.adicCompletion E) =
        nonsplitFieldEquiv hcard1 Q (𝔭.adicCompletionIntegersSemilocalToField F (𝓞 E) E t) := by
      have hc := congrFun ((𝔭.adicCompletionIntegersSemilocalEquiv_fieldCompatibility (K := F) (B :=
        𝓞 E) (L := E)) t) wQ
      rw [ht, Pi.single_eq_same] at hc
      exact hc.symm
    have hsmul_mem : ∀ u : 𝔭.adicCompletionIntegers F ⊗[𝓞 F] 𝓞 E,
        (nonsplitFieldEquiv hcard1 Q (𝔭.adicCompletionIntegersSemilocalToField F (𝓞 E) E u)) •
          nonsplitVecEquiv hσ hcard1 Q z ∈
          (nonsplitVecEquiv hσ hcard1 Q) '' (Λ : Set (𝔭.adicCompletion F ⊗[F] V)) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ ih₁ ih₂ =>
        obtain ⟨w₁, hw₁, heq₁⟩ := ih₁
        obtain ⟨w₂, hw₂, heq₂⟩ := ih₂
        rw [map_add, map_add, add_smul, ← heq₁, ← heq₂]
        exact ⟨w₁ + w₂, Λ.add_mem hw₁ hw₂, map_add (nonsplitVecEquiv hσ hcard1 Q) w₁ w₂⟩
      | tmul c₀ r =>
        rw [HeightOneSpectrum.adicCompletionIntegersSemilocalToField_tmul, nonsplitFieldEquiv_tmul,
          mul_smul,
          ← nonsplitVecEquiv_actE, IsScalarTower.algebraMap_smul (Q.adicCompletion E)
            (c₀ : 𝔭.adicCompletion F),
          ← (nonsplitVecEquiv hσ hcard1 Q).map_smul]
        exact ⟨c₀ • (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
          (𝔭.adicCompletion F)) z, Λ.smul_mem c₀ (hOE r z hz), rfl⟩
    change (r₁ : Q.adicCompletion E) • nonsplitVecEquiv hσ hcard1 Q z ∈ _
    rw [hr₁_eq]
    exact hsmul_mem t

/-- Membership in `toNonsplitSubmodule`. -/
@[scoped simp]
theorem mem_toNonsplitSubmodule_iff {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)}
    (hOE : ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ →
      (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) z ∈ Λ)
    {x : Q.adicCompletion E ⊗[E] V} :
    x ∈ toNonsplitSubmodule hσ hcard1 Q Λ hOE ↔
      x ∈ (nonsplitVecEquiv hσ hcard1 Q) '' (Λ : Set (𝔭.adicCompletion F ⊗[F] V)) := Iff.rfl

/-- Pullback of an `R_Q`-submodule of `E_Q ⊗[E] V` to an `R_𝔭`-submodule of `F_𝔭 ⊗[F] V`. -/
@[expose]
def ofNonsplitSubmodule {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (Λ₁ : Submodule (Q.adicCompletionIntegers E) (Q.adicCompletion E ⊗[E] V)) :
    Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V) where
  carrier := {z | nonsplitVecEquiv hσ hcard1 Q z ∈ Λ₁}
  zero_mem' := by
    change nonsplitVecEquiv hσ hcard1 Q 0 ∈ Λ₁
    rw [map_zero]
    exact Λ₁.zero_mem
  add_mem' h₁ h₂ := by
    change nonsplitVecEquiv hσ hcard1 Q (_ + _) ∈ Λ₁
    rw [map_add]
    exact Λ₁.add_mem h₁ h₂
  smul_mem' c₀ {z} hz := by
    change nonsplitVecEquiv hσ hcard1 Q ((c₀ : 𝔭.adicCompletion F) • z) ∈ Λ₁
    have hcoe : algebraMap (𝔭.adicCompletion F) (Q.adicCompletion E) (c₀ : 𝔭.adicCompletion F) =
        ((algebraMap (𝔭.adicCompletionIntegers F) (Q.adicCompletionIntegers E) c₀ :
          Q.adicCompletionIntegers E) : Q.adicCompletion E) := by
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
        HeightOneSpectrum.coe_adicCompletionIntegersExtension,
        HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
    rw [(nonsplitVecEquiv hσ hcard1 Q).map_smul,
      ← IsScalarTower.algebraMap_smul (Q.adicCompletion E) (c₀ : 𝔭.adicCompletion F), hcoe]
    exact Λ₁.smul_mem (algebraMap _ _ c₀) hz

/-- Membership in `ofNonsplitSubmodule`. -/
@[scoped simp]
theorem mem_ofNonsplitSubmodule_iff {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    {Λ₁ : Submodule (Q.adicCompletionIntegers E) (Q.adicCompletion E ⊗[E] V)}
    {z : 𝔭.adicCompletion F ⊗[F] V} :
    z ∈ ofNonsplitSubmodule hσ hcard1 Q Λ₁ ↔
      nonsplitVecEquiv (V := V) hσ hcard1 Q z ∈ Λ₁ := by rfl

/-- `adicBaseLattice F 𝔭 M` is stable under the `𝓞 E`-action on `F_𝔭 ⊗[F] V`. -/
theorem adicBaseLattice_oe_stable {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (M : Submodule (𝓞 E) V) (r : 𝓞 E)
    {z : 𝔭.adicCompletion F ⊗[F] V} (hz : z ∈ adicBaseLattice F 𝔭 M) :
    (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
      (𝔭.adicCompletion F)) z ∈ adicBaseLattice F 𝔭 M := by
  let φ := ((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
    (𝔭.adicCompletion F)
  change φ z ∈ adicBaseLattice F 𝔭 M
  change z ∈ Submodule.span (𝔭.adicCompletionIntegers F)
    ((fun v ↦ (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) '' (M : Set V)) at hz
  induction hz using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨u, huM, rfl⟩ := hu
    change (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (algebraMap (𝓞 E) E r • u) ∈ adicBaseLattice F 𝔭 M
    rw [algebraMap_smul E r u]
    exact Submodule.subset_span ⟨r • u, M.smul_mem r huM, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul c₀ _ _ ih =>
    change φ ((c₀ : 𝔭.adicCompletion F) • _) ∈ _
    rw [φ.map_smul]
    exact Submodule.smul_mem _ c₀ ih

/-- `localHermitianDual H 𝔭 Λ` is `𝓞 E`-stable whenever `Λ` is `𝓞 E`-stable. -/
theorem localHermitianDual_oe_stable {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (𝔭 : HeightOneSpectrum (𝓞 F))
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)}
    (hOE : ∀ (r : 𝓞 E) (w : 𝔭.adicCompletion F ⊗[F] V), w ∈ Λ →
      (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) w ∈ Λ)
    (r : 𝓞 E) {z : 𝔭.adicCompletion F ⊗[F] V} (hz : z ∈ localHermitianDual H 𝔭 Λ) :
    (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
      (𝔭.adicCompletion F)) z ∈ localHermitianDual H 𝔭 Λ := by
  let K₀ := 𝔭.adicCompletion F
  let actE : E → (K₀ ⊗[F] V) →ₗ[K₀] (K₀ ⊗[F] V) :=
    fun b ↦ ((LinearMap.lsmul E V b).restrictScalars F).baseChange K₀
  have hcomp : ∀ (a : E) (u₀ : K₀ ⊗[F] V), actE a (actE (algebraMap (𝓞 E) E r) u₀) =
      actE (algebraMap (𝓞 E) E r) (actE a u₀) := fun a u₀ ↦ by
    induction u₀ using TensorProduct.inductionOn with
    | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | tmul c u =>
      change c ⊗ₜ[F] (a • (algebraMap (𝓞 E) E r • u)) =
        c ⊗ₜ[F] (algebraMap (𝓞 E) E r • (a • u))
      rw [smul_smul, mul_comm, smul_smul]
  rw [mem_localHermitianDual_iff] at hz ⊢
  intro a ha w hw
  have hadj : ∀ u₁ u₂ : K₀ ⊗[F] V,
      H.symmFForm.baseChange K₀ (actE (algebraMap (𝓞 E) E r) u₁) u₂ =
        H.symmFForm.baseChange K₀ u₁
          (actE (algebraMap (𝓞 E) E (RingOfIntegers.mapRingEquiv σ.toRingEquiv r)) u₂) := by
    intro u₁
    induction u₁ using TensorProduct.inductionOn with
    | add x₁ x₂ ih₁ ih₂ =>
      intro u₂
      rw [map_add, map_add, LinearMap.add_apply, map_add (H.symmFForm.baseChange K₀),
        LinearMap.add_apply, ih₁, ih₂]
    | tmul c₁ v₁ =>
      intro u₂
      induction u₂ using TensorProduct.inductionOn with
      | add y₁ y₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
      | tmul c₂ v₂ =>
        change H.symmFForm.baseChange K₀ (c₁ ⊗ₜ[F] (algebraMap (𝓞 E) E r • v₁)) (c₂ ⊗ₜ[F] v₂) =
          H.symmFForm.baseChange K₀ (c₁ ⊗ₜ[F] v₁) (c₂ ⊗ₜ[F] (σ (algebraMap (𝓞 E) E r) • v₂))
        rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
          CMHermitianSpace.symmFForm_apply, CMHermitianSpace.symmFForm_apply,
          H.form_smul_left, H.form_smul_right, cmInvolutive_of_ne_one hσ]
  change H.symmFForm.baseChange K₀ (actE a (actE (algebraMap (𝓞 E) E r) z)) w ∈ _
  rw [hcomp a z, hadj]
  exact hz a ha _ (hOE _ w hw)

/-- For any full `𝓞 E`-lattice `M ⊆ V`, `toNonsplitSubmodule` of `adicBaseLattice F 𝔭 M` is a full
`R_Q`-lattice in `E_Q ⊗[E] V`. -/
theorem isFullLocal_toNonsplit_adicBaseLattice {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    {M : Submodule (𝓞 E) V} (hM_full : IsFullOELattice (E := E) M) :
    IsFullLocal (Q.adicCompletion E)
      (toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 M)
        (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 M r hz)) := by
  let K₁ := Q.adicCompletion E
  let R₁ := Q.adicCompletionIntegers E
  let Λ₁ := toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 M)
    (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 M r hz)
  have hmem_one : ∀ u ∈ M, (1 : K₁) ⊗ₜ[E] u ∈ Λ₁ := fun u hu ↦
    (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mpr
      ⟨(1 : 𝔭.adicCompletion F) ⊗ₜ[F] u, Submodule.subset_span ⟨u, hu, rfl⟩,
        by rw [nonsplitVecEquiv_tmul, map_one]⟩
  have hspan : Submodule.span K₁ (Λ₁ : Set (K₁ ⊗[E] V)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
    | tmul k₁ v =>
      have hv_span : v ∈ Submodule.span E (M : Set V) := hM_full.1 ▸ Submodule.mem_top
      have h1v : (1 : K₁) ⊗ₜ[E] v ∈ Submodule.span K₁ (Λ₁ : Set (K₁ ⊗[E] V)) := by
        induction hv_span using Submodule.span_induction with
        | mem u hu => exact Submodule.subset_span (hmem_one u hu)
        | zero =>
          rw [TensorProduct.tmul_zero]
          exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ =>
          rw [TensorProduct.tmul_add]
          exact Submodule.add_mem _ h₁ h₂
        | smul a u _ ih =>
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
            show (algebraMap E K₁ a) ⊗ₜ[E] u = algebraMap E K₁ a • ((1 : K₁) ⊗ₜ[E] u) by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
          exact Submodule.smul_mem _ (algebraMap E K₁ a) ih
      rw [show k₁ ⊗ₜ[E] v = k₁ • ((1 : K₁) ⊗ₜ[E] v) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ k₁ h1v
  have : Module.Finite (𝓞 E) M := hM_full.2
  obtain ⟨m, w, hw_span⟩ := Module.Finite.exists_fin (R := 𝓞 E) (M := M)
  have hfg : Λ₁ ≤ Submodule.span R₁ (Set.range fun i : Fin m ↦ (1 : K₁) ⊗ₜ[E] (w i).1) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mp hx
    clear hx
    change z ∈ Submodule.span (𝔭.adicCompletionIntegers F)
      ((fun v ↦ (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) '' (M : Set V)) at hz
    induction hz using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨u, huM, rfl⟩ := hu
      rw [nonsplitVecEquiv_tmul, map_one]
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (hw_span ▸ Submodule.mem_top : (⟨u, huM⟩ : M) ∈ _)
      have hu_eq : ∑ i ∈ c.support, (c i • w i).1 = u := by
        simpa [Finsupp.sum] using congrArg Subtype.val hc
      rw [← hu_eq, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [Submodule.coe_smul, ← algebraMap_smul E (c i), ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one,
        HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers,
        show (algebraMap R₁ K₁ (algebraMap (𝓞 E) R₁ (c i))) ⊗ₜ[E] (w i).1 =
          algebraMap (𝓞 E) R₁ (c i) • ((1 : K₁) ⊗ₜ[E] (w i).1) by
          rw [← algebraMap_smul K₁ (algebraMap (𝓞 E) R₁ (c i)), TensorProduct.smul_tmul',
            smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ (algebraMap (𝓞 E) R₁ (c i)) (Submodule.subset_span ⟨i, rfl⟩)
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ =>
      rw [map_add]
      exact Submodule.add_mem _ h₁ h₂
    | smul c₀ z₀ _ ih =>
      change nonsplitVecEquiv hσ hcard1 Q ((c₀ : 𝔭.adicCompletion F) • z₀) ∈ _
      have hcoe : algebraMap (𝔭.adicCompletion F) K₁ (c₀ : 𝔭.adicCompletion F) =
          (algebraMap (𝔭.adicCompletionIntegers F) R₁ c₀ : K₁) := by
        rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
          HeightOneSpectrum.coe_adicCompletionIntegersExtension,
          HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
      rw [(nonsplitVecEquiv hσ hcard1 Q).map_smul,
        ← IsScalarTower.algebraMap_smul K₁ (c₀ : 𝔭.adicCompletion F), hcoe]
      exact Submodule.smul_mem _ (algebraMap _ R₁ c₀) ih
  have hle_eq : Λ₁ = Submodule.span R₁ (Set.range fun i : Fin m ↦ (1 : K₁) ⊗ₜ[E] (w i).1) :=
    le_antisymm hfg (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩
                                               exact hmem_one (w i).1 (w i).2))
  refine ⟨hspan, ?_⟩
  change Module.Finite R₁ Λ₁
  rw [hle_eq]
  exact Module.Finite.span_of_finite R₁ (Set.finite_range _)

/-- Local ring, uniformizer, quadratic residue involution, and unit-norm surjectivity at an
unramified inert prime `𝔭`. -/
theorem inert_local_ring_props {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hinert : IsInertPrime F E 𝔭)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    [Finite (IsLocalRing.ResidueField (Q.adicCompletionIntegers E))]
    {π₀ : 𝔭.adicCompletionIntegers F} (hπ₀ : Irreducible π₀) :
    let hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
    let σR₁ := nonsplitInvolution σ hcard1 Q
    let hσm := (nonsplitInvolution_props hσ hcard1 Q).2.2.2
    (∀ z : Q.adicCompletion E, nonsplitLocalAut σ hcard1 Q z = z →
      z ∈ Set.range (algebraMap (𝔭.adicCompletion F) (Q.adicCompletion E))) ∧
    Irreducible (algebraMap (𝔭.adicCompletionIntegers F) (Q.adicCompletionIntegers E) π₀) ∧
    FiniteField.IsQuadraticInvolution (inertResidueInvolution σR₁ hσm) ∧
    Matrix.fixedFieldCard (inertResidueInvolution σR₁ hσm) = Ideal.absNorm 𝔭.asIdeal ∧
    (∀ u₀ : 𝔭.adicCompletionIntegers F, IsUnit u₀ →
      ∃ c : Q.adicCompletionIntegers E, IsUnit c ∧
        c * σR₁ c = algebraMap (𝔭.adicCompletionIntegers F) (Q.adicCompletionIntegers E) u₀) := by
  intro hcard1 σR₁ hσm
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let K₁ := Q.adicCompletion E
  let R₁ := Q.adicCompletionIntegers E
  let σQ := nonsplitLocalAut σ hcard1 Q
  obtain ⟨hσQ_ne, _, _, hquadK⟩ := nonsplitLocalAut_props hσ hcard1 Q
  obtain ⟨hσR_inv, _, _, _⟩ := nonsplitInvolution_props hσ hcard1 Q
  have hfix : ∀ z : K₁, σQ z = z → z ∈ Set.range (algebraMap K₀ K₁) := fun z hz ↦
    ⟨toBaseOfFixed hσQ_ne hz, algebraMap_toBaseOfFixed hσQ_ne hz⟩
  obtain ⟨he1, hf2⟩ := inert_ramification_and_inertiaDeg hinert Q.asIdeal
  let π₁ : R₁ := algebraMap R₀ R₁ π₀
  have hval_π₁ : Valued.v (algebraMap R₁ K₁ π₁) = WithZero.exp (-(1 : ℤ)) := by
    change Valued.v ((algebraMap R₀ R₁ π₀ : R₁) : K₁) = _
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
      HeightOneSpectrum.coe_adicCompletionIntegersExtension,
      HeightOneSpectrum.valued_adicCompletionExtension,
      Ideal.ramificationIdx'_eq_ramificationIdx 𝔭.asIdeal Q.asIdeal 𝔭.ne_bot, he1, pow_one]
    exact 𝔭.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ₀
  have hspan_π₁ : Ideal.span {π₁} = IsLocalRing.maximalIdeal R₁ :=
    (Q.span_singleton_eq_maximalIdeal_pow (K := E) (e := 1) hval_π₁).trans (pow_one _)
  have hπ₁_ne : π₁ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, map_zero] at hval_π₁
    exact WithZero.exp_ne_zero hval_π₁.symm
  have hπ₁_nunit : ¬ IsUnit π₁ := fun hu ↦
    (IsLocalRing.maximalIdeal.isMaximal R₁).ne_top
      (hspan_π₁ ▸ Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self π₁) hu)
  have hπ₁_irr : Irreducible π₁ := ⟨hπ₁_nunit, fun a b hab ↦ by
    by_contra! hnot
    have ha_mem : a ∈ Ideal.span {π₁} := hspan_π₁.symm ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnot.1
    have hb_mem : b ∈ Ideal.span {π₁} := hspan_π₁.symm ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnot.2
    obtain ⟨ca, rfl⟩ := Ideal.mem_span_singleton.mp ha_mem
    obtain ⟨cb, rfl⟩ := Ideal.mem_span_singleton.mp hb_mem
    have hmul : π₁ * (π₁ * ca * cb) = π₁ * 1 := by
      calc π₁ * (π₁ * ca * cb) = (π₁ * ca) * (π₁ * cb) := by ring
        _ = π₁ * 1 := by rw [← hab, mul_one]
    have hc1 : π₁ * (ca * cb) = 1 := by linear_combination mul_left_cancel₀ hπ₁_ne hmul
    exact hπ₁_nunit (isUnit_iff_exists_inv.mpr ⟨ca * cb, hc1⟩)⟩
  let _ : Field (𝓞 F ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  let _ : Field (𝓞 E ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
  have : Finite (𝓞 F ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  have : Finite (𝓞 E ⧸ Q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
  let eRes : (𝓞 E ⧸ Q.asIdeal) ≃+* IsLocalRing.ResidueField R₁ :=
    Q.residueFieldEquivAdicCompletionIntegers (K := E)
  let σRes := inertResidueInvolution σR₁ hσm
  have hσRes_inv : Function.Involutive σRes := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    change σRes (σRes (IsLocalRing.residue R₁ r)) = IsLocalRing.residue R₁ r
    dsimp only [σRes]
    rw [inertResidueInvolution_residue, inertResidueInvolution_residue, hσR_inv]
  have hσRes_ne : σRes ≠ RingHom.id _ := fun hid ↦ by
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    have : IsGalois F E := Algebra.IsQuadraticExtension.isGalois F E
    have _ : Q.asIdeal.IsMaximal := Q.isMaximal
    have _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
    let _ : Fintype (𝓞 F ⧸ 𝔭.asIdeal) := Fintype.ofFinite (𝓞 F ⧸ 𝔭.asIdeal)
    have : Algebra.IsSeparable (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ Q.asIdeal) := inferInstance
    have : Normal (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ Q.asIdeal) :=
      Ideal.Quotient.normal Gal(E/F) 𝔭.asIdeal Q.asIdeal
    have : IsGalois (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ Q.asIdeal) := {}
    have : FiniteDimensional (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ Q.asIdeal) := Module.Finite.of_finite
    have hcard_gal_res : Nat.card Gal((𝓞 E ⧸ Q.asIdeal)/(𝓞 F ⧸ 𝔭.asIdeal)) = 2 := by
      rw [IsGalois.card_aut_eq_finrank, ← Ideal.inertiaDeg_eq_of_isMaximal 𝔭.asIdeal Q.asIdeal, hf2]
    have hex_ne : ∃ τ : Gal((𝓞 E ⧸ Q.asIdeal)/(𝓞 F ⧸ 𝔭.asIdeal)), τ ≠ 1 := by
      by_contra! hall
      have hsub : Subsingleton Gal((𝓞 E ⧸ Q.asIdeal)/(𝓞 F ⧸ 𝔭.asIdeal)) :=
        ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
      let _ : Fintype Gal((𝓞 E ⧸ Q.asIdeal)/(𝓞 F ⧸ 𝔭.asIdeal)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hcard_gal_res
      have hc1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨τ, hτ_ne⟩ := hex_ne
    obtain ⟨g, rfl⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(E/F) 𝔭.asIdeal Q.asIdeal τ
    classical
    let _ : Fintype Gal(E/F) := Fintype.ofFinite Gal(E/F)
    have hcard_gal : Nat.card Gal(E/F) = 2 := by
      rw [IsGalois.card_aut_eq_finrank F E, Algebra.IsQuadraticExtension.finrank_eq_two F E]
    have huniv : ({1, σ} : Finset Gal(E/F)) = Finset.univ :=
      Finset.eq_univ_of_card _ ((Finset.card_pair hσ.symm).trans
        (Nat.card_eq_fintype_card.symm.trans hcard_gal).symm)
    rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ g.1) with hg1 | hgσ_mem
    · exact hτ_ne (by rw [show g = 1 from Subtype.ext hg1, map_one])
    · have hgσ : g.1 = σ := Finset.mem_singleton.mp hgσ_mem
      refine hτ_ne (AlgEquiv.ext fun q ↦ ?_)
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk Q.asIdeal (g.1 • x) = Ideal.Quotient.mk Q.asIdeal x
      rw [hgσ, Ideal.Quotient.eq]
      have hσ_alg : σR₁ (algebraMap (𝓞 E) R₁ x) = algebraMap (𝓞 E) R₁ (σ • x) := Subtype.ext <| by
        change σQ (algebraMap (𝓞 E) K₁ x) = algebraMap (𝓞 E) K₁ (σ • x)
        exact HeightOneSpectrum.decompositionHom_algebraMap_ringOfIntegers
          (v := 𝔭) (w := Q) ⟨σ, nonSplit_mem_stabilizer σ hcard1 Q⟩ x
      have hid_x := RingHom.congr_fun hid (IsLocalRing.residue R₁ (algebraMap (𝓞 E) R₁ x))
      change σRes (IsLocalRing.residue R₁ (algebraMap (𝓞 E) R₁ x)) =
        IsLocalRing.residue R₁ (algebraMap (𝓞 E) R₁ x) at hid_x
      dsimp only [σRes] at hid_x
      rw [inertResidueInvolution_residue, hσ_alg] at hid_x
      have hid_sub : IsLocalRing.residue R₁ (algebraMap (𝓞 E) R₁ (σ • x - x)) = 0 := by
        rw [map_sub, map_sub, hid_x, sub_self]
      have hm_max : algebraMap (𝓞 E) R₁ (σ • x - x) ∈ IsLocalRing.maximalIdeal R₁ :=
        Ideal.Quotient.eq_zero_iff_mem.mp hid_sub
      have hnunit : ¬ IsUnit (algebraMap (𝓞 E) R₁ (σ • x - x)) :=
        (IsLocalRing.mem_maximalIdeal _).mp hm_max
      by_contra hnot_mem
      exact hnunit ((Q.isUnit_algebraMap_adicCompletionIntegers_iff (K := E) _).mpr hnot_mem)
  have hquad_res : FiniteField.IsQuadraticInvolution σRes := ⟨hσRes_inv, hσRes_ne⟩
  have hcard_res : Nat.card (IsLocalRing.ResidueField R₁) = (Ideal.absNorm 𝔭.asIdeal) ^ 2 := by
    have _ : Q.asIdeal.IsMaximal := Q.isMaximal
    have : FiniteDimensional (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ Q.asIdeal) := Module.Finite.of_finite
    rw [← Nat.card_congr eRes.toEquiv,
      Module.natCard_eq_pow_finrank (K := 𝓞 F ⧸ 𝔭.asIdeal) (V := 𝓞 E ⧸ Q.asIdeal),
      ← Ideal.inertiaDeg_eq_of_isMaximal 𝔭.asIdeal Q.asIdeal, hf2, Ideal.absNorm_eq_natCard]
  have hfix_card : Matrix.fixedFieldCard σRes = Ideal.absNorm 𝔭.asIdeal := by
    have hsq := hquad_res.natCard_eq_natCard_eqLocusField_sq
    rw [hcard_res] at hsq
    exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq.symm
  have hnorm_surj : ∀ u₀ : R₀, IsUnit u₀ → ∃ c : R₁, IsUnit c ∧ c * σR₁ c = algebraMap R₀ R₁ u₀ :=
    fun u₀ hu₀ ↦ by
      obtain ⟨uu₀, rfl⟩ := hu₀
      have hv_u₀ : Valued.v ((uu₀ : R₀) : K₀) = 1 :=
        (HeightOneSpectrum.adicCompletionIntegers.integers F 𝔭).valuation_unit uu₀
      let uK₀ : K₀ˣ := Units.map (algebraMap R₀ K₀).toMonoidHom uu₀
      have hur : Algebra.IsUnramifiedAt (𝓞 F) Q.asIdeal :=
        TauCeti.NumberField.isUnramifiedAway_ramifiedSupport 𝔭
          ((isInertPrime_def F E 𝔭).mp hinert).1 Q.asIdeal
      obtain ⟨uFam, hprod, hv_fam⟩ := TauCeti.exists_unit_preimages_of_isUnramifiedAt F E 𝔭 uK₀
        hv_u₀ ⟨⟨Q, inferInstance⟩, hur⟩
      let bK₁ : K₁ˣ := uFam ⟨Q, inferInstance⟩
      have hb_val : Valued.v (bK₁ : K₁) = 1 := hv_fam ⟨Q, inferInstance⟩
      have hb_mem : (bK₁ : K₁) ∈ R₁ := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr
        hb_val.le
      have hbinv_mem : ((bK₁⁻¹ : K₁ˣ) : K₁) ∈ R₁ :=
        (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr
          (by rw [Units.val_inv_eq_inv_val, map_inv₀, hb_val, inv_one])
      let c : R₁ := ⟨(bK₁ : K₁), hb_mem⟩
      have hc_unit : IsUnit c := isUnit_iff_exists_inv.mpr ⟨⟨(bK₁⁻¹ : K₁ˣ), hbinv_mem⟩,
        Subtype.ext bK₁.mul_inv⟩
      have hnorm_eq : Algebra.norm K₀ (bK₁ : K₁) = (uu₀ : K₀) := by
        rw [finprod_eq_single _ (⟨Q, inferInstance⟩ :
          {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal})
          (fun w hw ↦ False.elim
            (hw (Subtype.ext (nonSplit_unique_liesOver hcard1 w.1 Q inferInstance))))] at hprod
        have hval := congrArg Units.val hprod
        rwa [TauCeti.Algebra.coe_normUnits] at hval
      refine ⟨c, hc_unit, Subtype.ext ?_⟩
      change (bK₁ : K₁) * σQ (bK₁ : K₁) = (algebraMap R₀ R₁ uu₀ : K₁)
      rw [← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul K₀ K₁ hσQ_ne (bK₁ : K₁), hnorm_eq,
        HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
        HeightOneSpectrum.coe_adicCompletionIntegersExtension,
        HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
  exact ⟨hfix, hπ₁_irr, hquad_res, hfix_card, hnorm_surj⟩

/-- At any unramified inert prime `𝔭`, `toNonsplitSubmodule` identifies `localHermitianDual H 𝔭 Λ`
with `inertDual (nonSplitSpace ...) (toNonsplitSubmodule ... Λ)`. -/
theorem inert_unramified_dual_eq {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hinert : IsInertPrime F E 𝔭)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)}
    (hOE : ∀ (r : 𝓞 E) (w : 𝔭.adicCompletion F ⊗[F] V), w ∈ Λ →
      (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) w ∈ Λ) :
    let hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
    toNonsplitSubmodule hσ hcard1 Q (localHermitianDual H 𝔭 Λ)
      (fun r _ hz ↦ localHermitianDual_oe_stable hσ H 𝔭 hOE r hz) =
      inertDual (nonSplitSpace hσ H hcard1 Q) (toNonsplitSubmodule hσ hcard1 Q Λ hOE) := by
  intro hcard1
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let K₁ := Q.adicCompletion E
  let R₁ := Q.adicCompletionIntegers E
  let eV := nonsplitVecEquiv (V := V) hσ hcard1 Q
  let H₁ := nonSplitSpace hσ H hcard1 Q
  let σR₁ := nonsplitInvolution σ hcard1 Q
  obtain ⟨hσQ_ne, _, _, hquadK⟩ := nonsplitLocalAut_props hσ hcard1 Q
  obtain ⟨hσR_inv, hσ_compat, _, hσm⟩ := nonsplitInvolution_props hσ hcard1 Q
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible R₀
  have : Finite (𝓞 E ⧸ Q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
  have : Finite (IsLocalRing.ResidueField R₁) :=
    Finite.of_equiv _ (Q.residueFieldEquivAdicCompletionIntegers (K := E)).toEquiv
  obtain ⟨_, hπ₁_irr, hquad_res, _, _⟩ := inert_local_ring_props hσ hinert Q hπ₀
  obtain ⟨hsymm, _⟩ := nonSplitSpace_symm_and_quad hσ H hcard1 Q
  have htr_R₁ : ∀ α : K₁, (∀ b : R₁, Algebra.trace K₀ K₁ (b.1 * α) ∈ R₀) ↔
      α ∈ Set.range (algebraMap R₁ K₁) := fun α ↦ by
    refine ⟨fun hall ↦ ?_, fun ⟨r, hr⟩ b ↦ ?_⟩
    · by_contra hnot
      have hα_ne : α ≠ 0 := fun h0 ↦ hnot ⟨0, h0.symm⟩
      have hnot_mem : α ∉ R₁ := fun hm ↦ hnot ⟨⟨α, hm⟩, rfl⟩
      have hinv_mem : α⁻¹ ∈ R₁ := by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hnot_mem ⊢
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_not_ge hnot_mem)
      obtain ⟨m, u, hu_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (show (⟨α⁻¹, hinv_mem⟩ : R₁) ≠ 0 from fun h0 ↦ inv_ne_zero hα_ne (congrArg Subtype.val h0))
        hπ₁_irr
      have hu_ne : (u : R₁).1 ≠ 0 := fun h0 ↦ u.ne_zero (Subtype.ext h0)
      have hm_pos : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hne
        · rw [pow_zero, mul_one] at hu_eq
          have hα_val : α * (u : R₁).1 = 1 := by
            have hc := congrArg Subtype.val hu_eq
            change α⁻¹ = (u : R₁).1 at hc
            rw [← hc, mul_inv_cancel₀ hα_ne]
          have hα_eq : α = ((u⁻¹ : R₁ˣ) : R₁).1 :=
            mul_right_cancel₀ hu_ne (hα_val.trans (congrArg Subtype.val u.inv_mul).symm)
          exact False.elim (hnot ⟨↑u⁻¹, hα_eq.symm⟩)
        · omega
      obtain ⟨qbar, hqbar⟩ := hquad_res.relTrace_surjective 1
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective qbar
      have hc_tr : c + σR₁ c ∉ IsLocalRing.maximalIdeal R₁ := fun hm_tr ↦ by
        have h1 := congrArg (fun z : (inertResidueInvolution σR₁ hσm).eqLocusField _ ↦
          (z : IsLocalRing.ResidueField R₁)) hqbar
        change ((inertResidueInvolution σR₁ hσm).relTrace hquad_res.1
          (IsLocalRing.residue R₁ c) : IsLocalRing.ResidueField R₁) = 1 at h1
        rw [RingHom.coe_relTrace_apply, inertResidueInvolution_residue, ← map_add,
          show IsLocalRing.residue R₁ (c + σR₁ c) = 0 from
            Ideal.Quotient.eq_zero_iff_mem.mpr hm_tr] at h1
        exact zero_ne_one h1
      have hc_tr_unit : IsUnit (c + σR₁ c) := by
        by_contra hnu
        exact hc_tr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      let π₁ : R₁ := algebraMap R₀ R₁ π₀
      let b : R₁ := c * u.1 * π₁ ^ (m - 1)
      have hbα : b.1 * α = ((π₀ : K₀)⁻¹) • c.1 := by
        have hα_inv : α * ((u : R₁).1 * (π₁ : K₁) ^ m) = 1 := by
          have hc := congrArg Subtype.val hu_eq
          change α⁻¹ = (u : R₁).1 * (π₁ : K₁) ^ m at hc
          rw [← hc, mul_inv_cancel₀ hα_ne]
        have hπ_coe : (π₁ : K₁) = algebraMap K₀ K₁ (π₀ : K₀) := by
          change ((algebraMap R₀ R₁ π₀ : R₁) : K₁) = algebraMap K₀ K₁ (π₀ : K₀)
          rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
            HeightOneSpectrum.coe_adicCompletionIntegersExtension,
            HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
        have hπ₁K_ne : (π₁ : K₁) ≠ 0 := fun h0 ↦ hπ₁_irr.ne_zero (Subtype.ext h0)
        apply mul_right_cancel₀ (mul_ne_zero hu_ne (pow_ne_zero m hπ₁K_ne))
        calc b.1 * α * ((u : R₁).1 * (π₁ : K₁) ^ m)
            = b.1 * (α * ((u : R₁).1 * (π₁ : K₁) ^ m)) := by ring
          _ = c.1 * (u : R₁).1 * (π₁ : K₁) ^ (m - 1) := by
              rw [hα_inv, mul_one]
              rfl
          _ = c.1 * (algebraMap K₀ K₁ (π₀ : K₀))⁻¹ *
                ((u : R₁).1 * ((π₁ : K₁) ^ (m - 1) * (π₁ : K₁))) := by
              rw [← hπ_coe]
              field_simp [hπ₁K_ne]
          _ = ((π₀ : K₀)⁻¹) • c.1 * ((u : R₁).1 * (π₁ : K₁) ^ m) := by
              rw [← pow_succ, Nat.sub_add_cancel hm_pos, Algebra.smul_def, map_inv₀]
              ring
      have htr_bα : Algebra.trace K₀ K₁ (b.1 * α) ∈ R₀ := hall b
      have htr_c : algebraMap K₀ K₁ (Algebra.trace K₀ K₁ c.1) = (c + σR₁ c : R₁).1 := by
        rw [Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K₀ K₁ hσQ_ne]
        change c.1 + nonsplitLocalAut σ hcard1 Q (algebraMap R₁ K₁ c) = _
        rw [hσ_compat]
        rfl
      have htr_val : algebraMap K₀ K₁ (Algebra.trace K₀ K₁ (b.1 * α)) *
          algebraMap K₀ K₁ (π₀ : K₀) = (c + σR₁ c : R₁).1 := by
        rw [hbα, (Algebra.trace K₀ K₁).map_smul, smul_eq_mul, map_mul, map_inv₀, htr_c]
        have hπ₀_ne : (π₀ : K₀) ≠ 0 := fun h0 ↦ hπ₀.ne_zero (Subtype.ext h0)
        have hπK₁_ne : algebraMap K₀ K₁ (π₀ : K₀) ≠ 0 := (map_ne_zero _).mpr hπ₀_ne
        field_simp [hπK₁_ne]
      let trR₀ : R₀ := ⟨Algebra.trace K₀ K₁ (b.1 * α), htr_bα⟩
      have hprod_R₁ : algebraMap R₀ R₁ trR₀ * π₁ = c + σR₁ c := Subtype.ext <| by
        change ((algebraMap R₀ R₁ trR₀ : R₁) : K₁) * ((algebraMap R₀ R₁ π₀ : R₁) : K₁) =
          (c + σR₁ c : R₁).1
        rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
          HeightOneSpectrum.coe_adicCompletionIntegersExtension,
          HeightOneSpectrum.coe_adicCompletionIntegersExtension,
          ← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
        exact htr_val
      exact hπ₁_irr.not_isUnit (isUnit_of_mul_isUnit_right (hprod_R₁.symm ▸ hc_tr_unit))
    · subst hr
      have h1 : algebraMap K₀ K₁ (Algebra.trace K₀ K₁ (b.1 * r.1)) =
          ((b * r + σR₁ (b * r) : R₁) : K₁) := by
        rw [Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K₀ K₁ hσQ_ne]
        change (b * r : R₁).1 + nonsplitLocalAut σ hcard1 Q (algebraMap R₁ K₁ (b * r)) = _
        rw [hσ_compat]
        rfl
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      have hval_eq : Valued.v (Algebra.trace K₀ K₁ (b.1 * r.1)) =
          Valued.v (((b * r + σR₁ (b * r) : R₁) : K₁)) := by
        have hv := HeightOneSpectrum.valued_adicCompletionExtension F E 𝔭 Q
          (Algebra.trace K₀ K₁ (b.1 * r.1))
        rw [Ideal.ramificationIdx'_eq_ramificationIdx 𝔭.asIdeal Q.asIdeal 𝔭.ne_bot,
          (inert_ramification_and_inertiaDeg hinert Q.asIdeal).1, pow_one,
          ← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra, h1] at hv
        exact hv.symm
      change Valued.v (Algebra.trace K₀ K₁ (b.1 * r.1)) ≤ 1
      rw [hval_eq]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (b * r + σR₁ (b * r)).2
  ext x
  rw [mem_toNonsplitSubmodule_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩ y hy
    obtain ⟨w, hw, rfl⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).mp hy
    change z ∈ localHermitianDual H 𝔭 Λ at hz
    rw [mem_localHermitianDual_of_unramified hσ H
      ((isInertPrime_def F E 𝔭).mp hinert).1 hOE] at hz
    refine (htr_R₁ (H₁.form (eV z) (eV w))).mp fun b ↦ ?_
    have hb_mem : (nonsplitInvolution σ hcard1 Q b) • eV w ∈
        toNonsplitSubmodule hσ hcard1 Q Λ hOE :=
      (toNonsplitSubmodule hσ hcard1 Q Λ hOE).smul_mem _
        ((mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).mpr ⟨w, hw, rfl⟩)
    obtain ⟨wb, hwb, heq_wb⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).mp hb_mem
    have hpair := hz wb hwb
    rw [← hsymm, heq_wb, CMHermitianSpace.symmFForm_apply,
      ← algebraMap_smul K₁ (nonsplitInvolution σ hcard1 Q b), H₁.form_smul_right,
      hσ_compat, hσR_inv] at hpair
    exact hpair
  · intro hx
    refine ⟨eV.symm x, ?_, eV.apply_symm_apply x⟩
    change eV.symm x ∈ localHermitianDual H 𝔭 Λ
    rw [mem_localHermitianDual_of_unramified hσ H
      ((isInertPrime_def F E 𝔭).mp hinert).1 hOE]
    intro w hw
    rw [← hsymm, eV.apply_symm_apply, CMHermitianSpace.symmFForm_apply]
    simpa only [OneMemClass.coe_one, one_mul] using
      (htr_R₁ (H₁.form x (eV w))).mpr
        (hx (eV w) ((mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).mpr ⟨w, hw, rfl⟩)) 1

end NonSplitSemilocalLattice

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.SemilocalFiberLattices
