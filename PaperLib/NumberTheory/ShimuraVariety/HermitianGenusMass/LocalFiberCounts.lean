/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.LinearAlgebra.SesquilinearForm.HermitianCharacter
public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.QuasiDualGenus

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Gluing
import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree

/-!
# Local Hermitian Duality, Congruence Lifting, and DVR Lattice Biduality

Let $E / F$ be a CM quadratic extension ($[E : F] = 2$, $\sigma \ne 1$, $F$ totally real, $E$
totally complex) and let $(V, H)$ be a finite-dimensional Hermitian space over $(E / F, \sigma)$
(`PaperLib.UnitaryShimura.CMHermitianSpace`). Building on `QuasiDualGenus` and finite-field
Hermitian fiber counts (`Matrix.hermitianFiberCount_of_ne_zero_int`), following H. Braun (*Ann. of
Math.* (2)
**42** (1941), 831–868), R. Jacobowitz (*Amer. J. Math.* **84** (1962), 441–465), G. Shimura
(*Euler Products and Eisenstein Series*, CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke,
and J.-K. Yu (*Publ. Math. Inst. Hautes Études Sci.* **93** (2001), 149–196), this module proves
under standard Lean axioms (`0` megatheorems):

1. **Local adic Hermitian duality**:
   `localHermitianDual`, `mem_localHermitianDual_iff`, `adicBaseLattice_cmHermitianDual_eq`, and
   `map_localHermitianDual_of_localAdicUnitary`.
2. **Discrete valuation ring quotient and split lattice fiber cardinalities**:
   `natCard_quotient_span_pow_eq`, `natCard_quotient_smul_free`,
   `natCard_quotient_maximalIdeal_adicCompletionIntegers_eq_absNorm`,
   `ideal_eq_span_pow_of_pow_mul_unit_mem`, `span_pow_eq_imp_eq`, `splitDVRFiber`,
   `mem_splitDVRFiber_iff`, and `natCard_splitDVRFiber_eq`.
3. **Inert quadratic congruence fiber lifting and DVR Hermitian lattice diagonalization**:
   `inertResidueInvolution`, `inertModInvolution`, `HermitianModFiber`,
   `natCard_hermitianModFiber`, `IsFullLocal`, `inertDual`, `IsInertUnimodular`,
   `IsAlmostUnimodular`, `inertDual_full_and_bidual`, and
   `exists_pow_mul_unit_of_fixed`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus
open scoped Matrix NumberField Pointwise TensorProduct WithZero nonZeroDivisors AdicLatticeGluing
  GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual
  QuasiDualGenus

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LocalFiberCounts
/-! ### 1. Local Adic Hermitian Duality and Quasi-Self-Dual Genus Invariance -/
section LocalHermitianDuality
/-- `F_𝔭`-linear action of `e : E` on `F_𝔭 ⊗[F] V`. -/
@[expose]
def localActE {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (a : E) :
    (𝔭.adicCompletion F ⊗[F] V) →ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] V) :=
  ((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F)

/-- Fullness of an `R_𝔭`-lattice `Λ` inside `F_𝔭 ⊗[F] V`: `F_𝔭`-span equal to `⊤` and finite
`R_𝔭`-generation. -/
@[expose]
def IsFullAdic {F V : Type*} [Field F] [NumberField F] [AddCommGroup V] [Module F V]
    (𝔭 : HeightOneSpectrum (𝓞 F))
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) : Prop :=
  Submodule.span (𝔭.adicCompletion F) (Λ : Set (𝔭.adicCompletion F ⊗[F] V)) = ⊤ ∧
    Module.Finite (𝔭.adicCompletionIntegers F) Λ

/-- Unfolding characterization of `IsFullAdic`. -/
@[scoped simp]
theorem isFullAdic_iff {F V : Type*} [Field F] [NumberField F] [AddCommGroup V] [Module F V]
    (𝔭 : HeightOneSpectrum (𝓞 F))
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :
    IsFullAdic 𝔭 Λ ↔
      Submodule.span (𝔭.adicCompletion F) (Λ : Set (𝔭.adicCompletion F ⊗[F] V)) = ⊤ ∧
        Module.Finite (𝔭.adicCompletionIntegers F) Λ :=
  Iff.rfl

/-- Local `𝔭`-adic Hermitian dual submodule inside `𝔭.adicCompletion F ⊗[F] V`, cut out by
integrality of trace pairings against the global relative codifferent of `E / F`. -/
@[expose]
def localHermitianDual {F E V : Type*} [Field F] [NumberField F] [Field E]
    [Algebra F E] {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (𝔭 : HeightOneSpectrum (𝓞 F))
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :
    Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V) where
  carrier := {z : 𝔭.adicCompletion F ⊗[F] V |
    ∀ a ∈ Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E), ∀ w ∈ Λ,
      H.symmFForm.baseChange (𝔭.adicCompletion F)
        (((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F) z) w ∈
        𝔭.adicCompletionIntegers F}
  zero_mem' a _ w _ := by
    change H.symmFForm.baseChange (𝔭.adicCompletion F) (localActE 𝔭 a 0) w ∈ _
    rw [map_zero, map_zero, LinearMap.zero_apply]
    exact zero_mem _
  add_mem' {z₁ z₂} hz₁ hz₂ a ha w hw := by
    change H.symmFForm.baseChange (𝔭.adicCompletion F) (localActE 𝔭 a (z₁ + z₂)) w ∈ _
    rw [map_add, map_add, LinearMap.add_apply]
    exact add_mem (hz₁ a ha w hw) (hz₂ a ha w hw)
  smul_mem' c {z} hz a ha w hw := by
    change H.symmFForm.baseChange (𝔭.adicCompletion F)
      (localActE 𝔭 a ((c : 𝔭.adicCompletion F) • z)) w ∈ _
    rw [(localActE 𝔭 a).map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_mem c.2 (hz a ha w hw)

/-- Defining membership criterion for `localHermitianDual H 𝔭 Λ`. -/
theorem mem_localHermitianDual_iff {F E V : Type*} [Field F] [NumberField F] [Field E]
    [Algebra F E] {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V]
    [IsScalarTower F E V] {H : CMHermitianSpace F E σ V} {𝔭 : HeightOneSpectrum (𝓞 F)}
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)}
    {z : 𝔭.adicCompletion F ⊗[F] V} :
    z ∈ localHermitianDual H 𝔭 Λ ↔
      ∀ a ∈ Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E), ∀ w ∈ Λ,
        H.symmFForm.baseChange (𝔭.adicCompletion F)
          (((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F) z) w ∈
          𝔭.adicCompletionIntegers F := Iff.rfl
private theorem exists_nonzero_int_mul_mem_ringOfIntegers_lfc {K : Type*} [Field K] [NumberField K]
    (x : K) : ∃ d : ℤ, d ≠ 0 ∧ (d : K) * x ∈ Set.range (algebraMap (𝓞 K) K) := by
  obtain ⟨⟨y, s, d, hd, hsd⟩, hy_eq⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) x
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, y, ?_⟩
  have h1 : algebraMap (𝓞 K) K y = x * algebraMap (𝓞 K) K s := hy_eq.symm
  rw [h1, ← hsd, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K, eq_intCast, mul_comm]
private theorem span_F_cmHermitianDual_eq_top {F E V : Type*} [Field F] [CharZero F] [Field E]
    [NumberField E] [Algebra F E] {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V]
    [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {M : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) M) :
    Submodule.span F (cmHermitianDual H M : Set V) = ⊤ := by
  have : Module.Finite (𝓞 E) M := hfull.2
  obtain ⟨m, w, hw_span⟩ := Module.Finite.exists_fin (R := 𝓞 E) (M := M)
  choose dPair hdPair_ne hdPair_mem using fun p : Fin m × Fin m ↦
    exists_nonzero_int_mul_mem_ringOfIntegers_lfc (H.form (w p.1).1 (w p.2).1)
  let D : ℤ := ∏ p : Fin m × Fin m, dPair p
  have hDF_ne : (D : F) ≠ 0 :=
    Int.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p _ ↦ hdPair_ne p)
  have hDM_dual : ∀ u ∈ M, (D : F) • u ∈ cmHermitianDual H M := fun u hu y hy ↦ by
    obtain ⟨cu, hcu⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hw_span ▸ Submodule.mem_top : (⟨u, hu⟩ : M) ∈ _)
    obtain ⟨cy, hcy⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hw_span ▸ Submodule.mem_top : (⟨y, hy⟩ : M) ∈ _)
    have hu_val : ∑ i ∈ cu.support, (cu i • w i).1 = u := by
      simpa [Finsupp.sum] using congrArg Subtype.val hcu
    have hy_val : ∑ j ∈ cy.support, (cy j • w j).1 = y := by
      simpa [Finsupp.sum] using congrArg Subtype.val hcy
    rw [← IsScalarTower.algebraMap_smul E (D : F) u, H.form_smul_left, map_intCast,
      ← hu_val, ← hy_val, map_sum (H.form _), Finset.mul_sum]
    refine Subsemiring.sum_mem (algebraMap (𝓞 E) E).rangeS fun j _ ↦ ?_
    rw [map_sum H.form, LinearMap.sum_apply, Finset.mul_sum]
    refine Subsemiring.sum_mem (algebraMap (𝓞 E) E).rangeS fun i _ ↦ ?_
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem dPair (Finset.mem_univ (i, j))
    obtain ⟨r, hr⟩ := hdPair_mem (i, j)
    let σO : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    rw [Submodule.coe_smul, Submodule.coe_smul, ← algebraMap_smul E (cu i),
      ← algebraMap_smul E (cy j), H.form_smul_left, H.form_smul_right,
      show σ (algebraMap (𝓞 E) E (cy j)) = algebraMap (𝓞 E) E (σO (cy j)) from rfl]
    refine ⟨cu i * σO (cy j) * (q : 𝓞 E) * r, ?_⟩
    have hDE_eq : (D : E) = (dPair (i, j) : E) * (q : E) := by exact_mod_cast hq
    rw [map_mul, map_mul, map_mul, map_intCast, hr, hDE_eq]
    ring
  let SF : Submodule F V := Submodule.span F (M : Set V)
  let SE : Submodule E V :=
    { carrier := SF, zero_mem' := SF.zero_mem, add_mem' := SF.add_mem,
      smul_mem' := fun a {u} hu ↦ by
        change a • u ∈ SF
        induction hu using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨d, hd, r, hr⟩ := exists_nonzero_int_mul_mem_ringOfIntegers_lfc a
          have hrel : a • x = ((d : F)⁻¹ : F) • (r • x) := by
            rw [← algebraMap_smul E r x, hr, ← IsScalarTower.algebraMap_smul E ((d : F)⁻¹),
              ← mul_smul, map_inv₀, map_intCast, ← mul_assoc,
              inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd), one_mul]
          rw [hrel]
          exact SF.smul_mem _ (Submodule.subset_span (M.smul_mem r hx))
        | zero =>
          rw [smul_zero]
          exact SF.zero_mem
        | add _ _ _ _ h₁ h₂ =>
          rw [smul_add]
          exact SF.add_mem h₁ h₂
        | smul c x _ hx =>
          rw [← IsScalarTower.algebraMap_smul E c x, smul_comm, IsScalarTower.algebraMap_smul E c]
          exact SF.smul_mem c hx }
  have hSE_top : SE = ⊤ := eq_top_iff.mpr (hfull.1 ▸ Submodule.span_le.mpr Submodule.subset_span)
  rw [Submodule.eq_top_iff']
  intro v
  have hvM : ((D : F)⁻¹ • v) ∈ SF := (hSE_top ▸ Submodule.mem_top : ((D : F)⁻¹ • v) ∈ SE)
  have hmul : ∀ u ∈ SF, (D : F) • u ∈ Submodule.span F (cmHermitianDual H M : Set V) :=
    fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (hDM_dual x hx)
      | zero =>
        rw [smul_zero]
        exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [smul_add]
        exact Submodule.add_mem _ h₁ h₂
      | smul c x _ hx =>
        rw [smul_comm]
        exact Submodule.smul_mem _ c hx
  simpa only [smul_inv_smul₀ hDF_ne] using hmul _ hvM

/-- **Local-to-Global Identification of `cmHermitianDual`**: for any full `𝓞 E`-lattice `M ⊆ V`
and any finite place `𝔭` of `F`, `adicBaseLattice F 𝔭 (cmHermitianDual H M)` coincides with
`localHermitianDual H 𝔭 (adicBaseLattice F 𝔭 M)`. -/
theorem adicBaseLattice_cmHermitianDual_eq
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {M : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) M)
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    adicBaseLattice F 𝔭 (cmHermitianDual H M) =
      localHermitianDual H 𝔭 (adicBaseLattice F 𝔭 M) := by
  let _ : Module (𝓞 F) V := Module.compHom V (algebraMap (𝓞 F) F)
  have : IsScalarTower (𝓞 F) F V := ⟨fun r a v ↦ mul_smul (algebraMap (𝓞 F) F r) a v⟩
  have : IsScalarTower (𝓞 F) (𝓞 E) V := ⟨fun r s v ↦ by
    change (r • s) • v = algebraMap (𝓞 F) F r • (s • v)
    rw [Algebra.smul_def, ← algebraMap_smul E, map_mul, mul_smul, algebraMap_smul E s v,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, IsScalarTower.algebraMap_apply (𝓞 F) F E]
    exact algebraMap_smul E (algebraMap (𝓞 F) F r) (s • v)⟩
  have hle : ∀ w : HeightOneSpectrum (𝓞 F), adicBaseLattice F w (cmHermitianDual H M) ≤
      localHermitianDual H w (adicBaseLattice F w M) := fun w z hz a ha t ht ↦ by
    change z ∈ Submodule.span _ _ at hz
    induction hz using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨u, huD, rfl⟩ := hu
      change t ∈ Submodule.span _ _ at ht
      induction ht using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨y, hyM, rfl⟩ := hy
        obtain ⟨r, hr⟩ := (mem_ringOfIntegers_iff_forall_traceDual (F := F) (H.form u y)).mp
          (huD y hyM) a ha
        change H.symmFForm.baseChange (w.adicCompletion F)
          ((1 : w.adicCompletion F) ⊗ₜ[F] (a • u)) ((1 : w.adicCompletion F) ⊗ₜ[F] y) ∈ _
        rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one,
          CMHermitianSpace.symmFForm_apply, H.form_smul_left, ← hr,
          HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
        exact (algebraMap (𝓞 F) (w.adicCompletionIntegers F) r).2
      | zero =>
        rw [map_zero]
        exact zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [map_add]
        exact add_mem h₁ h₂
      | smul o t₀ _ ht₀ =>
        change H.symmFForm.baseChange (w.adicCompletion F) _ ((o : w.adicCompletion F) • t₀) ∈ _
        rw [LinearMap.map_smul, smul_eq_mul]
        exact mul_mem o.2 ht₀
    | zero =>
      rw [map_zero, map_zero, LinearMap.zero_apply]
      exact zero_mem _
    | add _ _ _ _ h₁ h₂ =>
      rw [map_add, map_add, LinearMap.add_apply]
      exact add_mem h₁ h₂
    | smul o z₀ _ hz₀ =>
      change H.symmFForm.baseChange (w.adicCompletion F)
        (localActE w a ((o : w.adicCompletion F) • z₀)) t ∈ _
      rw [(localActE w a).map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_mem o.2 hz₀
  refine le_antisymm (hle 𝔭) fun z𝔭 hz𝔭 ↦ ?_
  let D : Submodule (𝓞 E) V := cmHermitianDual H M
  have hspan_D : Submodule.span F (D.restrictScalars (𝓞 F) : Set V) = ⊤ :=
    span_F_cmHermitianDual_eq_top H hfull
  obtain ⟨y, hy_𝔭₀, hy_ne₀⟩ := TauCeti.exists_sub_tmul_mem_baseChange_and_forall_ne (K := F)
    hspan_D 𝔭 ((adicTensorEquiv F V 𝔭).symm z𝔭)
  have hmap_le : ∀ w : HeightOneSpectrum (𝓞 F),
      Submodule.map (adicTensorEquiv F V w).toLinearMap
        ((D.restrictScalars (𝓞 F)).baseChange (w.adicCompletionIntegers F)) ≤
        adicBaseLattice F w D := fun w ↦ by
    have hm := map_baseChange_adicCompletionTensorEquiv_of_tower w (D.restrictScalars (𝓞 F))
    rw [Submodule.coe_restrictScalars] at hm
    exact hm.le
  have hy_𝔭 : z𝔭 - (1 : 𝔭.adicCompletion F) ⊗ₜ[F] y ∈ adicBaseLattice F 𝔭 D := by
    have hmap := Submodule.mem_map_of_mem
      (f := (adicTensorEquiv F V 𝔭).toLinearMap) hy_𝔭₀
    rw [map_sub, LinearEquiv.coe_coe, (adicTensorEquiv F V 𝔭).apply_symm_apply,
      adicTensorEquiv_tmul, OneMemClass.coe_one] at hmap
    exact hmap_le 𝔭 hmap
  have hy_ne : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ 𝔭 →
      (1 : w.adicCompletion F) ⊗ₜ[F] y ∈ adicBaseLattice F w D := fun w hw_ne ↦ by
    have hmap := Submodule.mem_map_of_mem
      (f := (adicTensorEquiv F V w).toLinearMap) (hy_ne₀ w hw_ne)
    rw [LinearEquiv.coe_coe, adicTensorEquiv_tmul, OneMemClass.coe_one] at hmap
    exact hmap_le w hmap
  have hy_D : y ∈ D := fun u hu ↦ by
    rw [mem_ringOfIntegers_iff_forall_traceDual (F := F)]
    intro a ha
    rw [mem_ringOfIntegers_iff_forall_adicCompletionIntegers]
    intro w
    have hw_eval : algebraMap F (w.adicCompletion F) (Algebra.trace F E (a * H.form y u)) =
        H.symmFForm.baseChange (w.adicCompletion F)
          (localActE w a ((1 : w.adicCompletion F) ⊗ₜ[F] y))
          ((1 : w.adicCompletion F) ⊗ₜ[F] u) := by
      simp only [localActE, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
        LinearMap.lsmul_apply, LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def,
        CMHermitianSpace.symmFForm_apply, H.form_smul_left]
    rw [hw_eval]
    by_cases hw : w = 𝔭
    · subst hw
      rw [show (1 : w.adicCompletion F) ⊗ₜ[F] y =
          z𝔭 - (z𝔭 - (1 : w.adicCompletion F) ⊗ₜ[F] y) by abel,
        map_sub, map_sub, LinearMap.sub_apply]
      exact sub_mem (hz𝔭 a ha _ (Submodule.subset_span ⟨u, hu, rfl⟩))
        (hle w hy_𝔭 a ha _ (Submodule.subset_span ⟨u, hu, rfl⟩))
    · exact hle w (hy_ne w hw) a ha _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  rw [show z𝔭 = (z𝔭 - (1 : 𝔭.adicCompletion F) ⊗ₜ[F] y) + (1 : 𝔭.adicCompletion F) ⊗ₜ[F] y by abel]
  exact add_mem hy_𝔭 (Submodule.subset_span ⟨y, hy_D, rfl⟩)

/-- Local `𝔭`-adic unitary isometries carry `localHermitianDual` onto `localHermitianDual`. -/
theorem map_localHermitianDual_of_localAdicUnitary
    {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (𝔭 : HeightOneSpectrum (𝓞 F))
    (Λ₁ Λ₂ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V))
    (g : localAdicUnitary H 𝔭) (hg_lat : ∀ z : 𝔭.adicCompletion F ⊗[F] V, g.1 z ∈ Λ₂ ↔ z ∈ Λ₁)
    (z : 𝔭.adicCompletion F ⊗[F] V) :
    g.1 z ∈ localHermitianDual H 𝔭 Λ₂ ↔ z ∈ localHermitianDual H 𝔭 Λ₁ := by
  have hg_mem := mem_localAdicUnitary_iff.mp g.2
  have hpol : ∀ u v : 𝔭.adicCompletion F ⊗[F] V,
      H.symmFForm.baseChange (𝔭.adicCompletion F) (g.1 u) (g.1 v) =
        H.symmFForm.baseChange (𝔭.adicCompletion F) u v := fun u v ↦ by
    rw [← polar_quadFForm_baseChange hσ H, ← polar_quadFForm_baseChange hσ H]
    dsimp only [QuadraticMap.polar]
    rw [← map_add g.1, hg_mem.2, hg_mem.2, hg_mem.2]
  have hcomm_a : ∀ (a : E) (u : 𝔭.adicCompletion F ⊗[F] V),
      localActE 𝔭 a (g.1 u) = g.1 (localActE 𝔭 a u) :=
    fun a u ↦ (LinearMap.congr_fun (hg_mem.1 a) u).symm
  refine ⟨fun hgz a ha w hw ↦ ?_, fun hz a ha w hw ↦ ?_⟩
  · have hm : H.symmFForm.baseChange (𝔭.adicCompletion F) (localActE 𝔭 a (g.1 z)) (g.1 w) ∈
        𝔭.adicCompletionIntegers F := hgz a ha (g.1 w) ((hg_lat w).mpr hw)
    rwa [hcomm_a a z, hpol] at hm
  · have hsinv : g.1.symm w ∈ Λ₁ := by
      have hw' := hg_lat (g.1.symm w)
      rw [g.1.apply_symm_apply] at hw'
      exact hw'.mp hw
    have hm : H.symmFForm.baseChange (𝔭.adicCompletion F) (localActE 𝔭 a z) (g.1.symm w) ∈
        𝔭.adicCompletionIntegers F := hz a ha (g.1.symm w) hsinv
    change H.symmFForm.baseChange (𝔭.adicCompletion F) (localActE 𝔭 a (g.1 z)) w ∈ _
    rwa [← hpol (localActE 𝔭 a z) (g.1.symm w), g.1.apply_symm_apply, ← hcomm_a a z] at hm

end LocalHermitianDuality


/-! ### 4. Inert Quadratic Congruence Fiber Lifting Modulo Uniformizer Powers -/

section InertDVRCongruence

/-- Ring endomorphism of `IsLocalRing.ResidueField R₁` induced by a maximal-ideal-preserving ring
endomorphism `σR₁ : R₁ →+* R₁`. -/
@[expose]
def inertResidueInvolution {R₁ : Type*} [CommRing R₁] [IsLocalRing R₁] (σR₁ : R₁ →+* R₁)
    (hσm : ∀ x ∈ IsLocalRing.maximalIdeal R₁, σR₁ x ∈ IsLocalRing.maximalIdeal R₁) :
    IsLocalRing.ResidueField R₁ →+* IsLocalRing.ResidueField R₁ :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal R₁) ((IsLocalRing.residue R₁).comp σR₁)
    fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hσm x hx)

/-- Evaluation of `inertResidueInvolution` on `IsLocalRing.residue R₁ x`. -/
@[scoped simp]
theorem inertResidueInvolution_residue {R₁ : Type*} [CommRing R₁] [IsLocalRing R₁]
    (σR₁ : R₁ →+* R₁)
    (hσm : ∀ x ∈ IsLocalRing.maximalIdeal R₁, σR₁ x ∈ IsLocalRing.maximalIdeal R₁) (x : R₁) :
    inertResidueInvolution σR₁ hσm (IsLocalRing.residue R₁ x) =
      IsLocalRing.residue R₁ (σR₁ x) := by rfl

/-- Ring endomorphism of `R₁ ⧸ Ideal.span {π₁ ^ N}` induced by `σR₁` when `σR₁ π₁ = π₁`. -/
@[expose]
def inertModInvolution {R₁ : Type*} [CommRing R₁] (σR₁ : R₁ →+* R₁) {π₁ : R₁}
    (hσπ : σR₁ π₁ = π₁) (N : ℕ) :
    (R₁ ⧸ Ideal.span {π₁ ^ N}) →+* (R₁ ⧸ Ideal.span {π₁ ^ N}) :=
  Ideal.Quotient.lift (Ideal.span {π₁ ^ N})
    ((Ideal.Quotient.mk (Ideal.span {π₁ ^ N})).comp σR₁) fun x hx ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [RingHom.comp_apply, map_mul, map_pow, hσπ, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨σR₁ c, rfl⟩

/-- Evaluation of `inertModInvolution` on `Ideal.Quotient.mk (Ideal.span {π₁ ^ N}) x`. -/
@[scoped simp]
theorem inertModInvolution_mk {R₁ : Type*} [CommRing R₁] (σR₁ : R₁ →+* R₁) {π₁ : R₁}
    (hσπ : σR₁ π₁ = π₁) (N : ℕ) (x : R₁) :
    inertModInvolution σR₁ hσπ N (Ideal.Quotient.mk (Ideal.span {π₁ ^ N}) x) =
      Ideal.Quotient.mk (Ideal.span {π₁ ^ N}) (σR₁ x) := by rfl

/-- Congruence solution set `{qVec : Fin d → R₁ ⧸ (π₁^N) | ā₀ + qVec^* h̄ qVec = 0}` of a
`σR₁`-Hermitian matrix `h` modulo `π₁^N`. -/
@[expose]
def HermitianModFiber {R₁ : Type*} [CommRing R₁] (σR₁ : R₁ →+* R₁) {π₁ : R₁}
    (hσπ : σR₁ π₁ = π₁) (N : ℕ) {d : ℕ} (h : Matrix (Fin d) (Fin d) R₁) (a₀ : R₁) :
    Set (Fin d → R₁ ⧸ Ideal.span {π₁ ^ N}) :=
  {qVec : Fin d → R₁ ⧸ Ideal.span {π₁ ^ N} |
    Ideal.Quotient.mk (Ideal.span {π₁ ^ N}) a₀ + ∑ i : Fin d, ∑ j : Fin d,
        inertModInvolution σR₁ hσπ N (qVec i) *
          Ideal.Quotient.mk (Ideal.span {π₁ ^ N}) (h i j) * qVec j = 0}

/-- Defining membership criterion for `HermitianModFiber`. -/
@[scoped simp]
theorem mem_hermitianModFiber_iff {R₁ : Type*} [CommRing R₁] {σR₁ : R₁ →+* R₁} {π₁ : R₁}
    {hσπ : σR₁ π₁ = π₁} {N d : ℕ} {h : Matrix (Fin d) (Fin d) R₁} {a₀ : R₁}
    {qVec : Fin d → R₁ ⧸ Ideal.span {π₁ ^ N}} :
    qVec ∈ HermitianModFiber σR₁ hσπ N h a₀ ↔ Ideal.Quotient.mk (Ideal.span {π₁ ^ N}) a₀ +
        ∑ i : Fin d, ∑ j : Fin d, inertModInvolution σR₁ hσπ N (qVec i) *
            Ideal.Quotient.mk (Ideal.span {π₁ ^ N}) (h i j) * qVec j = 0 := Iff.rfl

/-- **Exact Inert Hermitian Congruence Lifting Modulo `π₁^N`**: for any `σR₁`-Hermitian matrix `h`
of size `d ≥ 1` and fixed unit `a₀` (`σR₁ a₀ = a₀`, `residue a₀ ≠ 0`), each lifting step from
`π₁^m` to `π₁^(m + 1)` (`m ≥ 1`) multiplies the fiber cardinality by `q^(2d - 1)`. -/
theorem natCard_hermitianModFiber
    {R₁ : Type*} [CommRing R₁] [IsDomain R₁] [IsLocalRing R₁]
    [Finite (IsLocalRing.ResidueField R₁)] (σR₁ : R₁ →+* R₁) (hσR_inv : Function.Involutive σR₁)
    {π₁ : R₁} (hπ₁_ne : π₁ ≠ 0) (hmax : IsLocalRing.maximalIdeal R₁ = Ideal.span {π₁})
    (hσπ : σR₁ π₁ = π₁)
    (hσm : ∀ x ∈ IsLocalRing.maximalIdeal R₁, σR₁ x ∈ IsLocalRing.maximalIdeal R₁)
    (hσ_res : FiniteField.IsQuadraticInvolution (inertResidueInvolution σR₁ hσm))
    {d : ℕ} (_hd : 1 ≤ d) (h : Matrix (Fin d) (Fin d) R₁) (hh : ∀ i j : Fin d, h j i = σR₁ (h i j))
    {a₀ : R₁} (ha₀_fix : σR₁ a₀ = a₀) (ha₀_unit : IsLocalRing.residue R₁ a₀ ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) :
    Nat.card (HermitianModFiber σR₁ hσπ N h a₀) =
      Matrix.fixedFieldCard (inertResidueInvolution σR₁ hσm) ^ ((2 * d - 1) * (N - 1)) *
        Matrix.hermitianFiberCount (inertResidueInvolution σR₁ hσm)
          (h.map (IsLocalRing.residue R₁)) (-IsLocalRing.residue R₁ a₀) := by
  let k₁ := IsLocalRing.ResidueField R₁
  let σbar : k₁ →+* k₁ := inertResidueInvolution σR₁ hσm
  let hbar : Matrix (Fin d) (Fin d) k₁ := h.map (IsLocalRing.residue R₁)
  let Kfix := σbar.eqLocusField (RingHom.id k₁)
  have : Finite (R₁ ⧸ IsLocalRing.maximalIdeal R₁) := ‹Finite (IsLocalRing.ResidueField R₁)›
  have (m : ℕ) : Finite (R₁ ⧸ Ideal.span {π₁ ^ m}) := Nat.finite_of_card_ne_zero <| by
      rw [natCard_quotient_span_pow_eq hπ₁_ne m, ← hmax]
      exact pow_ne_zero m Nat.card_pos.ne'
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, mul_zero, pow_zero, one_mul, Matrix.hermitianFiberCount_def]
    let eQ : (R₁ ⧸ Ideal.span {π₁ ^ 1}) ≃+* k₁ := Ideal.quotEquivOfEq (by rw [pow_one, hmax])
    have heQ_mk : ∀ x : R₁, eQ (Ideal.Quotient.mk _ x) = IsLocalRing.residue R₁ x := fun _ ↦ rfl
    have heQ_σ : ∀ q : R₁ ⧸ Ideal.span {π₁ ^ 1},
        eQ (inertModInvolution σR₁ hσπ 1 q) = σbar (eQ q) := fun q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rfl
    have heval : ∀ qVec : Fin d → R₁ ⧸ Ideal.span {π₁ ^ 1},
        qVec ∈ HermitianModFiber σR₁ hσπ 1 h a₀ ↔
          Matrix.hermitianFormEval σbar hbar (fun i ↦ eQ (qVec i)) =
            -IsLocalRing.residue R₁ a₀ := fun qVec ↦ by
      rw [mem_hermitianModFiber_iff, ← map_eq_zero_iff eQ eQ.injective, map_add, heQ_mk, map_sum]
      have hsum_eq : (∑ i : Fin d, eQ (∑ j : Fin d, inertModInvolution σR₁ hσπ 1 (qVec i) *
              Ideal.Quotient.mk (Ideal.span {π₁ ^ 1}) (h i j) * qVec j)) =
          Matrix.hermitianFormEval σbar hbar (fun i ↦ eQ (qVec i)) := by
        rw [Matrix.hermitianFormEval_def]
        simp only [dotProduct, Matrix.mulVec, Function.comp_apply, map_sum, map_mul, heQ_σ, heQ_mk,
          Finset.mul_sum, mul_assoc]
        rfl
      rw [hsum_eq, add_comm, add_eq_zero_iff_eq_neg]
    exact Nat.card_congr
      { toFun := fun ⟨qVec, hq⟩ ↦ ⟨fun i ↦ eQ (qVec i), (heval qVec).mp hq⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨fun i ↦ eQ.symm (v i), (heval _).mpr (by simpa using hv)⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ eQ.symm_apply_apply _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ eQ.apply_symm_apply _) }
  | succ m hm ih =>
    let I_m : Ideal R₁ := Ideal.span {π₁ ^ m}
    let I_succ : Ideal R₁ := Ideal.span {π₁ ^ (m + 1)}
    have hle : I_succ ≤ I_m := Ideal.span_singleton_le_span_singleton.mpr ⟨π₁, by rw [pow_succ]⟩
    let fac : (R₁ ⧸ I_succ) →+* (R₁ ⧸ I_m) := Ideal.Quotient.factor hle
    have hfac_σ : ∀ q : R₁ ⧸ I_succ, fac (inertModInvolution σR₁ hσπ (m + 1) q) =
          inertModInvolution σR₁ hσπ m (fac q) := fun q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rfl
    let proj : HermitianModFiber σR₁ hσπ (m + 1) h a₀ →
        HermitianModFiber σR₁ hσπ m h a₀ := fun ⟨qVec, hq⟩ ↦
      ⟨fun i ↦ fac (qVec i), by
        rw [mem_hermitianModFiber_iff] at hq ⊢
        have hm_eq := congrArg fac hq
        rw [map_zero, map_add, map_sum] at hm_eq
        simp_rw [map_sum, map_mul, hfac_σ] at hm_eq
        dsimp only [fac, I_m, I_succ] at hm_eq ⊢
        simpa only [Ideal.Quotient.factor_mk] using hm_eq⟩
    have hfib_card : ∀ y : HermitianModFiber σR₁ hσπ m h a₀,
        Nat.card {x : HermitianModFiber σR₁ hσπ (m + 1) h a₀ // proj x = y} =
          Matrix.fixedFieldCard σbar ^ (2 * d - 1) := fun y ↦ by
      choose w₀ hw₀ using fun i : Fin d ↦ Ideal.Quotient.mk_surjective (y.1 i)
      let mulPowRes : k₁ → R₁ ⧸ I_succ :=
        Quotient.lift (fun r : R₁ ↦ Ideal.Quotient.mk I_succ (π₁ ^ m * r)) fun r₁ r₂ hrel ↦ by
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
            (hmax ▸ Ideal.Quotient.eq.mp (Quotient.sound hrel))
          refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, ?_⟩)
          calc π₁ ^ m * r₁ - π₁ ^ m * r₂ = π₁ ^ m * (r₁ - r₂) := by ring
            _ = π₁ ^ (m + 1) * c := by
                rw [hc, pow_succ]
                ring
      have hmulPowRes_inj : Function.Injective mulPowRes := fun z₁ z₂ hz ↦ by
        obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
        obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hz)
        have hsub : π₁ ^ m * (r₁ - r₂ - π₁ * c) = 0 := by
          calc π₁ ^ m * (r₁ - r₂ - π₁ * c) = (π₁ ^ m * r₁ - π₁ ^ m * r₂) - π₁ ^ (m + 1) * c := by
                rw [pow_succ]
                ring
            _ = 0 := sub_eq_zero.mpr hc
        have hr_eq : r₁ - r₂ = π₁ * c := by
          linear_combination (mul_eq_zero.mp hsub).resolve_left (pow_ne_zero m hπ₁_ne)
        exact Ideal.Quotient.eq.mpr (hmax.symm ▸ Ideal.mem_span_singleton.mpr ⟨c, hr_eq⟩)
      set E₀ : R₁ := a₀ + ∑ i : Fin d, ∑ j : Fin d, σR₁ (w₀ i) * h i j * w₀ j
      have hE₀_mem : E₀ ∈ I_m := by
        have hy := y.2
        rw [mem_hermitianModFiber_iff] at hy
        simp_rw [← hw₀, inertModInvolution_mk, ← map_mul, ← map_sum, ← map_add,
          Ideal.Quotient.eq_zero_iff_mem] at hy
        exact hy
      obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_singleton.mp hE₀_mem
      have hE₀_fix : σR₁ E₀ = E₀ := by
        rw [show E₀ = a₀ + ∑ i : Fin d, ∑ j : Fin d, σR₁ (w₀ i) * h i j * w₀ j from rfl,
          map_add, ha₀_fix, map_sum]
        congr 1
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, map_mul, hσR_inv, ← hh i j]
        ring
      have hc₀_fix : σR₁ c₀ = c₀ := mul_left_cancel₀ (pow_ne_zero m hπ₁_ne) <| by
        calc π₁ ^ m * σR₁ c₀ = σR₁ (π₁ ^ m * c₀) := by rw [map_mul, map_pow, hσπ]
          _ = π₁ ^ m * c₀ := by rw [← hc₀, hE₀_fix, hc₀]
      let c₀_bar : Kfix := ⟨IsLocalRing.residue R₁ c₀, by
        rw [RingHom.mem_eqLocusField, RingHom.id_apply]
        exact inertResidueInvolution_residue σR₁ hσm c₀ ▸ congrArg (IsLocalRing.residue R₁) hc₀_fix⟩
      let S : Fin d → R₁ := fun i ↦ ∑ j : Fin d, h i j * w₀ j
      let Sbar : Fin d → k₁ := fun i ↦ IsLocalRing.residue R₁ (S i)
      let φ : (Fin d → k₁) →ₗ[Kfix] Kfix :=
        { toFun := fun z ↦ ∑ i : Fin d, σbar.relTrace hσ_res.involutive (z i * σbar (Sbar i))
          map_add' := fun z₁ z₂ ↦ by
            simp only [Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib]
          map_smul' := fun c z ↦ by
            dsimp only [RingHom.id_apply, Pi.smul_apply]
            rw [smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [smul_mul_assoc, σbar.relTrace_smul hσ_res.involutive] }
      have hex_Sbar : ∃ i₀ : Fin d, Sbar i₀ ≠ 0 := by
        by_contra! hall
        have hresE₀ : IsLocalRing.residue R₁ E₀ = 0 := by
          rw [hc₀, map_mul, map_pow]
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          rw [pow_succ', show IsLocalRing.residue R₁ π₁ = 0 from
            Ideal.Quotient.eq_zero_iff_mem.mpr (hmax ▸ Ideal.mem_span_singleton_self π₁),
            zero_mul, zero_mul]
        have hresE₀' : IsLocalRing.residue R₁ E₀ = IsLocalRing.residue R₁ a₀ := by
          rw [show E₀ = a₀ + ∑ i : Fin d, ∑ j : Fin d, σR₁ (w₀ i) * h i j * w₀ j from rfl,
            map_add, show IsLocalRing.residue R₁
            (∑ i : Fin d, ∑ j : Fin d, σR₁ (w₀ i) * h i j * w₀ j) = 0 from ?_, add_zero]
          rw [map_sum]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hsi : ∑ j : Fin d, σR₁ (w₀ i) * h i j * w₀ j = σR₁ (w₀ i) * S i := by
            rw [show S i = ∑ j : Fin d, h i j * w₀ j from rfl, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsi, map_mul, show IsLocalRing.residue R₁ (S i) = Sbar i from rfl, hall i, mul_zero]
        exact ha₀_unit (hresE₀'.symm.trans hresE₀)
      have hφ_surj : Function.Surjective φ := fun t₀ ↦ by
        classical
        obtain ⟨i₀, hi₀⟩ := hex_Sbar
        have hσSi₀ : σbar (Sbar i₀) ≠ 0 :=
          (map_ne_zero_iff σbar hσ_res.involutive.injective).mpr hi₀
        obtain ⟨ξ, hξ⟩ := hσ_res.relTrace_surjective t₀
        let zSingle : Fin d → k₁ := Pi.single i₀ (ξ * (σbar (Sbar i₀))⁻¹)
        refine ⟨zSingle, ?_⟩
        change ∑ i : Fin d, σbar.relTrace hσ_res.involutive (zSingle i * σbar (Sbar i)) = t₀
        rw [Finset.sum_eq_single i₀]
        · dsimp only [zSingle]
          rw [Pi.single_eq_same, inv_mul_cancel_right₀ hσSi₀, hξ]
        · intro i _ hi_ne
          dsimp only [zSingle]
          rw [Pi.single_eq_of_ne hi_ne, zero_mul, map_zero]
        · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ i₀))
      have hlift_iff : ∀ r : Fin d → R₁, (fun i ↦ Ideal.Quotient.mk I_succ (w₀ i + π₁ ^ m * r i)) ∈
            HermitianModFiber σR₁ hσπ (m + 1) h a₀ ↔
            φ (fun i ↦ IsLocalRing.residue R₁ (r i)) = -c₀_bar := fun r ↦ by
        rw [mem_hermitianModFiber_iff]
        have hmk_lhs : Ideal.Quotient.mk I_succ a₀ + ∑ i : Fin d, ∑ j : Fin d,
                inertModInvolution σR₁ hσπ (m + 1)
                  (Ideal.Quotient.mk I_succ (w₀ i + π₁ ^ m * r i)) *
                  Ideal.Quotient.mk I_succ (h i j) *
                  Ideal.Quotient.mk I_succ (w₀ j + π₁ ^ m * r j) =
            Ideal.Quotient.mk I_succ (a₀ + ∑ i : Fin d, ∑ j : Fin d,
              σR₁ (w₀ i + π₁ ^ m * r i) * h i j * (w₀ j + π₁ ^ m * r j)) := by
          dsimp only [I_succ]
          simp only [inertModInvolution_mk, map_add, map_sum, map_mul]
        change Ideal.Quotient.mk I_succ a₀ + _ = 0 ↔ _
        rw [hmk_lhs, Ideal.Quotient.eq_zero_iff_mem]
        have hexp : a₀ + ∑ i : Fin d, ∑ j : Fin d,
              σR₁ (w₀ i + π₁ ^ m * r i) * h i j * (w₀ j + π₁ ^ m * r j) =
            π₁ ^ m * (c₀ + ∑ i : Fin d, (σR₁ (r i) * S i + r i * σR₁ (S i))) +
              π₁ ^ (m + 1) * (π₁ ^ (m - 1) *
                ∑ i : Fin d, ∑ j : Fin d, σR₁ (r i) * h i j * r j) := by
          have h2m : π₁ ^ m * π₁ ^ m = π₁ ^ (m + 1) * π₁ ^ (m - 1) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          have hlin1 : ∑ i : Fin d, ∑ j : Fin d, σR₁ (r i) * h i j * w₀ j =
              ∑ i : Fin d, σR₁ (r i) * S i := Finset.sum_congr rfl fun i _ ↦ by
            rw [show S i = ∑ j : Fin d, h i j * w₀ j from rfl, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have hlin2 : ∑ i : Fin d, ∑ j : Fin d, σR₁ (w₀ i) * h i j * r j =
              ∑ i : Fin d, r i * σR₁ (S i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show S j = ∑ i : Fin d, h j i * w₀ i from rfl, map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [hh i j, map_mul, hσR_inv]
              ring
          have hsplit : (∑ i : Fin d, ∑ j : Fin d,
              σR₁ (w₀ i + π₁ ^ m * r i) * h i j * (w₀ j + π₁ ^ m * r j)) =
              (∑ i : Fin d, ∑ j : Fin d, σR₁ (w₀ i) * h i j * w₀ j) +
                π₁ ^ m * ((∑ i : Fin d, ∑ j : Fin d, σR₁ (r i) * h i j * w₀ j) +
                  (∑ i : Fin d, ∑ j : Fin d, σR₁ (w₀ i) * h i j * r j)) +
                (π₁ ^ m * π₁ ^ m) * (∑ i : Fin d, ∑ j : Fin d, σR₁ (r i) * h i j * r j) := by
            have hpt : ∀ i j : Fin d, σR₁ (w₀ i + π₁ ^ m * r i) * h i j * (w₀ j + π₁ ^ m * r j) =
                  σR₁ (w₀ i) * h i j * w₀ j +
                    (π₁ ^ m * (σR₁ (r i) * h i j * w₀ j + σR₁ (w₀ i) * h i j * r j) +
                      (π₁ ^ m * π₁ ^ m) * (σR₁ (r i) * h i j * r j)) := fun _ _ ↦ by
              rw [map_add, map_mul, map_pow, hσπ]
              ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
            ring
          rw [hsplit, hlin1, hlin2, ← Finset.sum_add_distrib, h2m]
          linear_combination hc₀
        rw [hexp, I_succ.add_mem_iff_left (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩),
          Ideal.mem_span_singleton, dvd_def]
        have hdvd_iff : (∃ k : R₁,
              π₁ ^ m * (c₀ + ∑ i : Fin d, (σR₁ (r i) * S i + r i * σR₁ (S i))) =
                π₁ ^ (m + 1) * k) ↔
            c₀ + ∑ i : Fin d, (σR₁ (r i) * S i + r i * σR₁ (S i)) ∈
              IsLocalRing.maximalIdeal R₁ := by
          rw [hmax, Ideal.mem_span_singleton, dvd_def]
          refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, mul_left_cancel₀ (pow_ne_zero m hπ₁_ne)
            (by rw [hk, pow_succ]
                ring)⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, pow_succ]
                                             ring⟩⟩
        rw [hdvd_iff, (IsLocalRing.residue_eq_zero_iff _).symm, map_add, add_comm,
          add_eq_zero_iff_eq_neg]
        have hφ_coe : ∀ z : Fin d → k₁, ((φ z : Kfix) : k₁) =
            ∑ i : Fin d, (σbar.relTrace hσ_res.involutive (z i * σbar (Sbar i)) : k₁) :=
          fun z ↦ map_sum Kfix.subtype _ _
        refine ⟨fun hres ↦ Subtype.ext ?_, fun hsub ↦ ?_⟩
        · rw [hφ_coe, NegMemClass.coe_neg, ← hres, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RingHom.coe_relTrace_apply, map_add, map_mul, map_mul, map_mul,
            hσ_res.involutive (Sbar i), inertResidueInvolution_residue,
            inertResidueInvolution_residue]
          change IsLocalRing.residue R₁ (r i) * IsLocalRing.residue R₁ (σR₁ (S i)) +
              IsLocalRing.residue R₁ (σR₁ (r i)) * Sbar i =
            IsLocalRing.residue R₁ (σR₁ (r i)) * Sbar i +
              IsLocalRing.residue R₁ (r i) * IsLocalRing.residue R₁ (σR₁ (S i))
          ring
        · have hcoe := congrArg Kfix.subtype hsub
          rw [map_neg, show Kfix.subtype c₀_bar = IsLocalRing.residue R₁ c₀ from rfl] at hcoe
          rw [← (hφ_coe _).symm.trans hcoe, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RingHom.coe_relTrace_apply, map_add, map_mul, map_mul, map_mul,
            hσ_res.involutive (Sbar i), inertResidueInvolution_residue,
            inertResidueInvolution_residue]
          change _ = IsLocalRing.residue R₁ (r i) * IsLocalRing.residue R₁ (σR₁ (S i)) +
            IsLocalRing.residue R₁ (σR₁ (r i)) * Sbar i
          ring
      let toFib : {z : Fin d → k₁ // φ z = -c₀_bar} →
          {x : HermitianModFiber σR₁ hσπ (m + 1) h a₀ // proj x = y} := fun ⟨z, hz⟩ ↦
        ⟨⟨fun i ↦ Ideal.Quotient.mk I_succ (w₀ i) + mulPowRes (z i), by
            choose r hr using fun i : Fin d ↦ Ideal.Quotient.mk_surjective (z i)
            have heq_vec : (fun i : Fin d ↦ Ideal.Quotient.mk I_succ (w₀ i) + mulPowRes (z i)) =
                fun i ↦ Ideal.Quotient.mk I_succ (w₀ i + π₁ ^ m * r i) := funext fun i ↦ by
              rw [← hr i]
              exact (map_add (Ideal.Quotient.mk I_succ) (w₀ i) (π₁ ^ m * r i)).symm
            rw [heq_vec]
            exact (hlift_iff r).mpr ((funext hr).symm ▸ hz)⟩,
          Subtype.ext <| funext fun i ↦ by
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (z i)
            change fac (Ideal.Quotient.mk I_succ (w₀ i) + mulPowRes (z i)) = y.1 i
            rw [← hr]
            change fac (Ideal.Quotient.mk I_succ (w₀ i) +
              Ideal.Quotient.mk I_succ (π₁ ^ m * r)) = y.1 i
            rw [← map_add, Ideal.Quotient.factor_mk, map_add, hw₀ i,
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩),
              add_zero]⟩
      have htoFib_bij : Function.Bijective toFib :=
        ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (funext fun i ↦
          hmulPowRes_inj (add_left_cancel (congrFun (congrArg (fun u ↦ u.1.1) h) i))),
          fun ⟨x, hx⟩ ↦ by
            choose q₁ hq₁ using fun i : Fin d ↦ Ideal.Quotient.mk_surjective (x.1 i)
            have hmem_i : ∀ i : Fin d, q₁ i - w₀ i ∈ I_m := fun i ↦ by
              have hi : fac (x.1 i) = y.1 i := congrFun (congrArg Subtype.val hx) i
              rw [← hq₁ i, Ideal.Quotient.factor_mk, ← hw₀ i] at hi
              exact Ideal.Quotient.eq.mp hi
            choose r hr using fun i : Fin d ↦ Ideal.mem_span_singleton.mp (hmem_i i)
            have hx_eq : x.1 = fun i ↦ Ideal.Quotient.mk I_succ (w₀ i + π₁ ^ m * r i) :=
              funext fun i ↦ by
                rw [← hq₁ i]
                congr 1
                linear_combination hr i
            refine ⟨⟨fun i ↦ IsLocalRing.residue R₁ (r i), (hlift_iff r).mp (hx_eq ▸ x.2)⟩,
              Subtype.ext (Subtype.ext (funext fun i ↦ ?_))⟩
            change Ideal.Quotient.mk I_succ (w₀ i) + Ideal.Quotient.mk I_succ (π₁ ^ m * r i) = x.1 i
            rw [← map_add, hx_eq]⟩
      obtain ⟨z₀, hz₀⟩ := hφ_surj (-c₀_bar)
      let kerEquiv : LinearMap.ker φ ≃ {z : Fin d → k₁ // φ z = -c₀_bar} :=
        { toFun := fun ⟨u, hu⟩ ↦ ⟨u + z₀, by rw [map_add, LinearMap.mem_ker.mp hu, zero_add, hz₀]⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨z - z₀, by rw [LinearMap.mem_ker, map_sub, hz, hz₀, sub_self]⟩
          left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (add_sub_cancel_right u z₀)
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (sub_add_cancel z z₀) }
      have hcard_ker : Matrix.fixedFieldCard σbar * Nat.card (LinearMap.ker φ) =
          Matrix.fixedFieldCard σbar * Matrix.fixedFieldCard σbar ^ (2 * d - 1) := by
        have hlag := (LinearMap.ker φ).toAddSubgroup.index_mul_card
        have hind : (LinearMap.ker φ).toAddSubgroup.index = Matrix.fixedFieldCard σbar :=
          Nat.card_congr (φ.quotKerEquivOfSurjective hφ_surj).toEquiv
        change (LinearMap.ker φ).toAddSubgroup.index * Nat.card (LinearMap.ker φ) =
          Nat.card (Fin d → k₁) at hlag
        rw [hind, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin,
          hσ_res.natCard_eq_natCard_eqLocusField_sq] at hlag
        change Matrix.fixedFieldCard σbar * Nat.card (LinearMap.ker φ) =
          (Matrix.fixedFieldCard σbar ^ 2) ^ d at hlag
        exact hlag.trans (by
          conv_lhs => rw [← pow_mul, show 2 * d = 1 + (2 * d - 1) by omega, pow_add, pow_one])
      rw [← Nat.card_congr (Equiv.ofBijective toFib htoFib_bij), ← Nat.card_congr kerEquiv]
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hcard_ker
    have : Finite (R₁ ⧸ Ideal.span {π₁ ^ m}) := this m
    have : Finite (R₁ ⧸ Ideal.span {π₁ ^ (m + 1)}) :=
      ‹∀ k, Finite (R₁ ⧸ Ideal.span {π₁ ^ k})› (m + 1)
    have : Finite (HermitianModFiber σR₁ hσπ m h a₀) := Subtype.finite
    let _ : Fintype (HermitianModFiber σR₁ hσπ m h a₀) := Fintype.ofFinite _
    have : ∀ y, Finite {x : HermitianModFiber σR₁ hσπ (m + 1) h a₀ // proj x = y} :=
      fun _ ↦ Subtype.finite
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv proj), Nat.card_sigma]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      smul_eq_mul, ih, Nat.add_sub_cancel]
    calc Matrix.fixedFieldCard σbar ^ ((2 * d - 1) * (m - 1)) *
          Matrix.hermitianFiberCount σbar hbar (-IsLocalRing.residue R₁ a₀) *
            Matrix.fixedFieldCard σbar ^ (2 * d - 1)
        = (Matrix.fixedFieldCard σbar ^ ((2 * d - 1) * (m - 1)) *
            Matrix.fixedFieldCard σbar ^ (2 * d - 1)) *
          Matrix.hermitianFiberCount σbar hbar (-IsLocalRing.residue R₁ a₀) := by ring
      _ = Matrix.fixedFieldCard σbar ^ ((2 * d - 1) * m) *
          Matrix.hermitianFiberCount σbar hbar (-IsLocalRing.residue R₁ a₀) := by
          rw [← pow_add]
          congr 2
          calc (2 * d - 1) * (m - 1) + (2 * d - 1) = (2 * d - 1) * ((m - 1) + 1) := by ring
            _ = (2 * d - 1) * m := by rw [Nat.sub_add_cancel hm]

end InertDVRCongruence

/-! ### 5. DVR Hermitian Lattice Duality and Canonical Diagonal Bases -/

section DVRHermitianDuality

/-- Full `R₁`-lattice predicate inside a `K₁`-vector space `V₁`. -/
@[expose]
def IsFullLocal (K₁ : Type*) [Field K₁] {R₁ V₁ : Type*} [Semiring R₁]
    [AddCommGroup V₁] [Module K₁ V₁] [Module R₁ V₁] (Λ : Submodule R₁ V₁) : Prop :=
  Submodule.span K₁ (Λ : Set V₁) = ⊤ ∧ Module.Finite R₁ Λ

/-- Unfolding characterization of `IsFullLocal`. -/
theorem isFullLocal_def (K₁ : Type*) [Field K₁] {R₁ V₁ : Type*} [Semiring R₁]
    [AddCommGroup V₁] [Module K₁ V₁] [Module R₁ V₁] (Λ : Submodule R₁ V₁) :
    IsFullLocal K₁ Λ ↔ Submodule.span K₁ (Λ : Set V₁) = ⊤ ∧ Module.Finite R₁ Λ := Iff.rfl

section BasicDuality
variable {K₀ K₁ R₁ V₁ : Type*} [Field K₀] [Field K₁] [Algebra K₀ K₁]
  [CommRing R₁] [Algebra R₁ K₁] {σ : K₁ ≃ₐ[K₀] K₁}
  [AddCommGroup V₁] [Module K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]

/-- `R₁`-valued Hermitian dual submodule `{x : V₁ | ∀ y ∈ Λ, H₁.form x y ∈ R₁}`. -/
@[expose]
def inertDual (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (Λ : Submodule R₁ V₁) : Submodule R₁ V₁ where
  carrier := {x : V₁ | ∀ y ∈ Λ, H₁.form x y ∈ Set.range (algebraMap R₁ K₁)}
  zero_mem' _ _ := ⟨0, by rw [map_zero, H₁.form_zero_left]⟩
  add_mem' {x₁ x₂} hx₁ hx₂ y hy := by
    obtain ⟨r₁, hr₁⟩ := hx₁ y hy
    obtain ⟨r₂, hr₂⟩ := hx₂ y hy
    exact ⟨r₁ + r₂, by rw [map_add, map_add, LinearMap.add_apply, hr₁, hr₂]⟩
  smul_mem' c {x} hx y hy := by
    obtain ⟨r, hr⟩ := hx y hy
    exact ⟨c * r, by rw [map_mul, ← algebraMap_smul K₁ c x, H₁.form_smul_left, hr]⟩

/-- Defining membership criterion for `inertDual H₁ Λ`. -/
theorem mem_inertDual_iff {H₁ : CMHermitianSpace K₀ K₁ σ V₁} {Λ : Submodule R₁ V₁} {x : V₁} :
    x ∈ inertDual H₁ Λ ↔ ∀ y ∈ Λ, H₁.form x y ∈ Set.range (algebraMap R₁ K₁) := Iff.rfl

/-- `inertDual` carries suprema to infima. -/
theorem inertDual_sup (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (Λ₁ Λ₂ : Submodule R₁ V₁) :
    inertDual H₁ (Λ₁ ⊔ Λ₂) = inertDual H₁ Λ₁ ⊓ inertDual H₁ Λ₂ := by
  ext x
  simp only [Submodule.mem_inf, mem_inertDual_iff]
  refine ⟨fun h ↦ ⟨fun y hy ↦ h y (Submodule.mem_sup_left hy),
      fun y hy ↦ h y (Submodule.mem_sup_right hy)⟩, fun ⟨h₁, h₂⟩ y hy ↦ ?_⟩
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨r₁, hr₁⟩ := h₁ y₁ hy₁
  obtain ⟨r₂, hr₂⟩ := h₂ y₂ hy₂
  exact ⟨r₁ + r₂, by rw [map_add, map_add (H₁.form x), hr₁, hr₂]⟩

/-- Full `R₁`-self-dual lattice predicate `IsFullLocal K₁ Λ ∧ inertDual H₁ Λ = Λ`. -/
@[expose]
def IsInertUnimodular (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (Λ : Submodule R₁ V₁) : Prop :=
  IsFullLocal K₁ Λ ∧ inertDual H₁ Λ = Λ

/-- Unfolding characterization of `IsInertUnimodular`. -/
theorem isInertUnimodular_def (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (Λ : Submodule R₁ V₁) :
    IsInertUnimodular H₁ Λ ↔ IsFullLocal K₁ Λ ∧ inertDual H₁ Λ = Λ := Iff.rfl

/-- Full `π₁`-almost-self-dual `R₁`-lattice predicate of colength `1` over `ResidueField R₁`. -/
@[expose]
def IsAlmostUnimodular [IsLocalRing R₁] (H₁ : CMHermitianSpace K₀ K₁ σ V₁)
    (π₁ : R₁) (Λ : Submodule R₁ V₁) : Prop :=
  IsFullLocal K₁ Λ ∧ Λ ≤ inertDual H₁ Λ ∧ π₁ • inertDual H₁ Λ ≤ Λ ∧
    Nat.card (↥(inertDual H₁ Λ) ⧸ Λ.comap (inertDual H₁ Λ).subtype) =
      Nat.card (IsLocalRing.ResidueField R₁)

/-- Unfolding characterization of `IsAlmostUnimodular`. -/
theorem isAlmostUnimodular_def [IsLocalRing R₁] (H₁ : CMHermitianSpace K₀ K₁ σ V₁)
    (π₁ : R₁) (Λ : Submodule R₁ V₁) :
    IsAlmostUnimodular H₁ π₁ Λ ↔
      IsFullLocal K₁ Λ ∧ Λ ≤ inertDual H₁ Λ ∧ π₁ • inertDual H₁ Λ ≤ Λ ∧
        Nat.card (↥(inertDual H₁ Λ) ⧸ Λ.comap (inertDual H₁ Λ).subtype) =
          Nat.card (IsLocalRing.ResidueField R₁) := Iff.rfl

end BasicDuality

section PIDDuality
variable {K₀ K₁ R₁ V₁ : Type*} [Field K₀] [Field K₁] [Algebra K₀ K₁] {σ : K₁ ≃ₐ[K₀] K₁}
  [CommRing R₁] [IsDomain R₁] [IsPrincipalIdealRing R₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
  [AddCommGroup V₁] [Module K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]

/-- Every full `R₁`-lattice over a PID `(R₁, K₁)` admits a `Fin (finrank K₁ V₁)`-indexed `R₁`-basis
extending to a `K₁`-basis of `V₁`. -/
theorem exists_finBasis_of_isFullLocal
    {Λ : Submodule R₁ V₁} (hΛ : IsFullLocal K₁ Λ) :
    ∃ (b : Module.Basis (Fin (Module.finrank K₁ V₁)) R₁ Λ)
      (bK : Module.Basis (Fin (Module.finrank K₁ V₁)) K₁ V₁),
      ∀ i : Fin (Module.finrank K₁ V₁), bK i = (b i).1 := by
  have hinj : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  have : Module.Finite R₁ Λ := hΛ.2
  have : Module.IsTorsionFree R₁ Λ := ⟨fun r hr x y hxy ↦ Subtype.ext <| by
    have hval : r • x.1 = r • y.1 := congrArg Subtype.val hxy
    rw [← algebraMap_smul K₁ r, ← algebraMap_smul K₁ r] at hval
    have hr0 : r ≠ 0 := fun h0 ↦ zero_ne_one (hr.left (by simp [h0]))
    exact (smul_right_inj ((map_ne_zero_iff _ hinj).mpr hr0)).mp hval⟩
  have : Module.Free R₁ Λ := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex R₁ Λ
  let b₀ : Module.Basis ι R₁ Λ := Module.Free.chooseBasis R₁ Λ
  have hli : LinearIndependent K₁ (fun i : ι ↦ (b₀ i).1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose p hp using fun j : ι ↦ IsLocalization.surj R₁⁰ (c j)
    let D : R₁⁰ := ∏ j : ι, (p j).2
    have hDK_ne : algebraMap R₁ K₁ D.1 ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp D.2)
    have hm : ∀ j : ι, ∃ m : R₁, algebraMap R₁ K₁ m = algebraMap R₁ K₁ D.1 * c j := fun j ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun t ↦ ((p t).2 : R₁)) (Finset.mem_univ j)
      have hD_val : D.1 = (p j).2.1 * q := by simpa [D] using hq
      exact ⟨(p j).1 * q, by rw [hD_val, map_mul, map_mul, ← hp j]
                             ring⟩
    choose m hm using hm
    have hsum : ∑ j : ι, m j • b₀ j = 0 := Subtype.ext <| by
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      have hsc : algebraMap R₁ K₁ D.1 • ∑ j : ι, c j • (b₀ j).1 = 0 := by rw [hc, smul_zero]
      rw [Finset.smul_sum] at hsc
      exact (Finset.sum_congr rfl fun j _ ↦ by
        rw [Submodule.coe_smul, ← algebraMap_smul K₁ (m j), hm j, mul_smul]).trans hsc
    have hmi : m i = 0 := Fintype.linearIndependent_iff.mp b₀.linearIndependent m hsum i
    exact (mul_eq_zero.mp (show algebraMap R₁ K₁ D.1 * c i = 0 by rw [← hm i, hmi, map_zero]))
      |>.resolve_left hDK_ne
  have hspan : Submodule.span K₁ (Set.range fun i : ι ↦ (b₀ i).1) = ⊤ := by
    let S := Submodule.span K₁ (Set.range fun i : ι ↦ (b₀ i).1)
    refine eq_top_iff.mpr (hΛ.1 ▸ Submodule.span_le.mpr fun v hv ↦ ?_)
    have hv_eq : ∑ j : ι, (b₀.repr ⟨v, hv⟩ j • b₀ j).1 = v := by
      simpa only [Submodule.coe_sum] using congrArg Subtype.val (b₀.sum_repr ⟨v, hv⟩)
    rw [← hv_eq]
    refine S.sum_mem fun j _ ↦ ?_
    rw [Submodule.coe_smul, ← algebraMap_smul K₁]
    exact S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  let bK₀ : Module.Basis ι K₁ V₁ := Module.Basis.mk hli hspan.ge
  let e : ι ≃ Fin (Module.finrank K₁ V₁) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bK₀).symm
  exact ⟨b₀.reindex e, bK₀.reindex e, fun i ↦ by
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Module.Basis.mk_apply]⟩

/-- Fullness and biduality `inertDual H₁ (inertDual H₁ Λ) = Λ` over a PID `(R₁, K₁)`. -/
theorem inertDual_full_and_bidual [FiniteDimensional K₁ V₁] {σR₁ : R₁ →+* R₁}
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) {Λ : Submodule R₁ V₁} (hΛ : IsFullLocal K₁ Λ) :
    IsFullLocal K₁ (inertDual H₁ Λ) ∧ inertDual H₁ (inertDual H₁ Λ) = Λ := by
  have hinj : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  set m := Module.finrank K₁ V₁
  obtain ⟨b, bK, hbK⟩ := exists_finBasis_of_isFullLocal hΛ
  let evalB : V₁ →ₗ[K₁] (Fin m → K₁) :=
    { toFun := fun x j ↦ H₁.form x (bK j),
      map_add' := fun x₁ x₂ ↦ funext fun j ↦ by rw [map_add, LinearMap.add_apply, Pi.add_apply],
      map_smul' := fun c x ↦ funext fun j ↦ by
        rw [H₁.form_smul_left, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }
  have heval_inj : Function.Injective evalB := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    refine H₁.nondegenerate x fun y ↦ ?_
    rw [← bK.sum_repr y, map_sum (H₁.form x)]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [H₁.form_smul_right, show H₁.form x (bK j) = 0 from congrFun (LinearMap.mem_ker.mp hx) j,
        mul_zero]
  have heval_surj : Function.Surjective evalB := fun f ↦ by
    let endo : V₁ →ₗ[K₁] V₁ := bK.equivFun.symm.toLinearMap.comp evalB
    have hendo_inj : Function.Injective endo := bK.equivFun.symm.injective.comp heval_inj
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hendo_inj (bK.equivFun.symm f)
    exact ⟨x, bK.equivFun.symm.injective hx⟩
  let eDual : V₁ ≃ₗ[K₁] (Fin m → K₁) := LinearEquiv.ofBijective evalB ⟨heval_inj, heval_surj⟩
  have hmem_D : ∀ x : V₁, x ∈ inertDual H₁ Λ ↔
      ∀ j : Fin m, eDual x j ∈ Set.range (algebraMap R₁ K₁) := fun x ↦ by
    rw [mem_inertDual_iff]
    refine ⟨fun h j ↦ ?_, fun h y hy ↦ ?_⟩
    · change H₁.form x (bK j) ∈ _
      rw [hbK j]
      exact h (b j).1 (b j).2
    · have hy_eq : ∑ j : Fin m, (b.repr ⟨y, hy⟩ j • b j).1 = y := by
        simpa only [Submodule.coe_sum] using congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
      rw [← hy_eq, map_sum (H₁.form x)]
      refine Subring.sum_mem (algebraMap R₁ K₁).range fun j _ ↦ ?_
      obtain ⟨rj, hrj⟩ := h j
      rw [Submodule.coe_smul, ← algebraMap_smul K₁ (b.repr ⟨y, hy⟩ j), H₁.form_smul_right,
        ← hbK j, show H₁.form x (bK j) = eDual x j from rfl, ← hrj, hσ_compat]
      exact ⟨σR₁ (b.repr ⟨y, hy⟩ j) * rj, map_mul _ _ _⟩
  let bDK : Module.Basis (Fin m) K₁ V₁ := (Pi.basisFun K₁ (Fin m)).map eDual.symm
  have hbDK_form : ∀ i j : Fin m, H₁.form (bDK i) (bK j) = if i = j then 1 else 0 := fun i j ↦ by
    change eDual (eDual.symm (Pi.basisFun K₁ (Fin m) i)) j = _
    rw [eDual.apply_symm_apply, Pi.basisFun_apply, Pi.single_apply]
    split_ifs with h₁ h₂
    all_goals simp_all
  have hbDK_mem : ∀ i : Fin m, bDK i ∈ inertDual H₁ Λ := fun i ↦ (hmem_D _).mpr fun j ↦ by
    change H₁.form (bDK i) (bK j) ∈ _
    rw [hbDK_form]
    split_ifs
    exacts [⟨1, map_one _⟩, ⟨0, map_zero _⟩]
  let invF : (Fin m → R₁) → inertDual H₁ Λ := fun f ↦
    ⟨eDual.symm (fun j ↦ algebraMap R₁ K₁ (f j)), (hmem_D _).mpr fun j ↦ by
      rw [eDual.apply_symm_apply]
      exact ⟨f j, rfl⟩⟩
  let toCoord : inertDual H₁ Λ ≃ₗ[R₁] (Fin m → R₁) :=
    { toFun := fun x j ↦ ((hmem_D x.1).mp x.2 j).choose
      invFun := invF
      map_add' := fun x₁ x₂ ↦ funext fun j ↦ hinj <| by
        rw [Pi.add_apply, map_add, ((hmem_D _).mp (x₁ + x₂).2 j).choose_spec,
          ((hmem_D _).mp x₁.2 j).choose_spec, ((hmem_D _).mp x₂.2 j).choose_spec,
          Submodule.coe_add, map_add]
        rfl
      map_smul' := fun c x ↦ funext fun j ↦ hinj <| by
        dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [map_mul, ((hmem_D _).mp (c • x).2 j).choose_spec, ((hmem_D _).mp x.2 j).choose_spec,
          Submodule.coe_smul, ← algebraMap_smul K₁ c, eDual.map_smul, Pi.smul_apply, smul_eq_mul]
      left_inv := fun x ↦ Subtype.ext <| eDual.injective <| funext fun j ↦ by
        change eDual (eDual.symm _) j = eDual x.1 j
        rw [eDual.apply_symm_apply, ((hmem_D x.1).mp x.2 j).choose_spec]
      right_inv := fun f ↦ funext fun j ↦ hinj <| by
        exact ((hmem_D (invF f).1).mp (invF f).2 j).choose_spec.trans
          (by change eDual (eDual.symm _) j = _
              rw [eDual.apply_symm_apply]) }
  let bDR₁ : Module.Basis (Fin m) R₁ (inertDual H₁ Λ) := (Pi.basisFun R₁ (Fin m)).map toCoord.symm
  have hD_span : Submodule.span K₁ (inertDual H₁ Λ : Set V₁) = ⊤ :=
    eq_top_iff.mpr (bDK.span_eq ▸ Submodule.span_le.mpr
      (by rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span (hbDK_mem i)))
  refine ⟨⟨hD_span, Module.Finite.of_basis bDR₁⟩, le_antisymm (fun y hy ↦ ?_) (fun y hy z hz ↦ by
      obtain ⟨r, hr⟩ := hz y hy
      exact ⟨σR₁ r, by rw [H₁.symm z y, ← hr, hσ_compat]⟩)⟩
  have hy_repr : ∀ i : Fin m, bK.repr y i ∈ Set.range (algebraMap R₁ K₁) := fun i ↦ by
    obtain ⟨r, hr⟩ := hy (bDK i) (hbDK_mem i)
    have hval : H₁.form y (bDK i) = bK.repr y i := by
      conv_lhs => rw [← bK.sum_repr y, map_sum H₁.form, LinearMap.sum_apply]
      have hterm : ∀ j : Fin m, H₁.form (bK.repr y j • bK j) (bDK i) =
          if j = i then bK.repr y i else 0 := fun j ↦ by
        rw [H₁.form_smul_left, H₁.symm (bDK i) (bK j), hbDK_form]
        by_cases hji : j = i
        · subst hji
          rw [ite_eq_left rfl, ite_eq_left rfl, map_one, mul_one]
        · rw [ite_eq_right (Ne.symm hji), ite_eq_right hji, map_zero, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
    exact ⟨r, hr.trans hval⟩
  choose f hf using hy_repr
  have hy_eq : y = ∑ i : Fin m, (f i • b i).1 := by
    conv_lhs => rw [← bK.sum_repr y]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Submodule.coe_smul, ← algebraMap_smul K₁ (f i), hf i, hbK i]
  rw [hy_eq]
  exact Λ.sum_mem fun i _ ↦ (f i • b i).2

/-- Fullness is preserved under mutual nonzero `R₁`-scalar containment. -/
theorem isFullLocal_of_commensurable {Λ M : Submodule R₁ V₁} (hΛ : IsFullLocal K₁ Λ)
    {c₁ c₂ : R₁} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hle₁ : c₁ • Λ ≤ M) (hle₂ : c₂ • M ≤ Λ) :
    IsFullLocal K₁ M := by
  have hinj : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  have hc₁K : algebraMap R₁ K₁ c₁ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hc₁
  have hc₂K : algebraMap R₁ K₁ c₂ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hc₂
  have hspan : Submodule.span K₁ (M : Set V₁) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have hmul : ∀ u ∈ Submodule.span K₁ (Λ : Set V₁),
        algebraMap R₁ K₁ c₁ • u ∈ Submodule.span K₁ (M : Set V₁) := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem x hx =>
        rw [algebraMap_smul K₁ c₁ x]
        exact Submodule.subset_span (hle₁ (Submodule.smul_mem_pointwise_smul x c₁ Λ hx))
      | zero =>
        rw [smul_zero]
        exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [smul_add]
        exact Submodule.add_mem _ h₁ h₂
      | smul a _ _ h =>
        rw [smul_comm]
        exact Submodule.smul_mem _ a h
    simpa only [smul_inv_smul₀ hc₁K] using
      hmul _ (hΛ.1 ▸ Submodule.mem_top : (algebraMap R₁ K₁ c₁)⁻¹ • v ∈ _)
  let f : M →ₗ[R₁] Λ :=
    { toFun := fun x ↦ ⟨c₂ • x.1, hle₂ (Submodule.smul_mem_pointwise_smul x.1 c₂ M x.2)⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add c₂ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (smul_comm c₂ r x.1) }
  have hf_inj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
    have hv : c₂ • x.1 = c₂ • y.1 := congrArg Subtype.val hxy
    rw [← algebraMap_smul K₁ c₂, ← algebraMap_smul K₁ c₂] at hv
    exact (smul_right_inj hc₂K).mp hv
  have : Module.Finite R₁ Λ := hΛ.2
  exact ⟨hspan, Module.Finite.of_injective f hf_inj⟩

end PIDDuality

section OddInertDiagonalization
variable {K₀ K₁ R₀ R₁ : Type*} [Field K₀] [Field K₁] [Algebra K₀ K₁]
  [CommRing R₀] [IsDomain R₀] [IsDiscreteValuationRing R₀] [Algebra R₀ K₀] [IsFractionRing R₀ K₀]
  [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
  [Algebra R₀ R₁] [Algebra R₀ K₁] [IsScalarTower R₀ R₁ K₁] [IsScalarTower R₀ K₀ K₁]
  {σ : K₁ ≃ₐ[K₀] K₁} {σR₁ : R₁ →+* R₁}

/-- Any nonzero `σR₁`-fixed element of an unramified DVR `R₁` over `R₀` has the form `π₀^a u₀`. -/
theorem exists_pow_mul_unit_of_fixed
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    (hfix_K₀ : ∀ z : K₁, σ z = z → z ∈ Set.range (algebraMap K₀ K₁))
    {π₀ : R₀} (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀))
    {α : R₁} (hα_ne : α ≠ 0) (hα_fix : σR₁ α = α) :
    ∃ (a : ℕ) (u₀ : R₀), IsUnit u₀ ∧ α = (algebraMap R₀ R₁ π₀) ^ a * algebraMap R₀ R₁ u₀ := by
  have hinj₁ : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  have hαK_ne : algebraMap R₁ K₁ α ≠ 0 := (map_ne_zero_iff _ hinj₁).mpr hα_ne
  obtain ⟨x₀, hx₀⟩ := hfix_K₀ (algebraMap R₁ K₁ α) (by rw [hσ_compat, hα_fix])
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hαK_ne (by rw [← hx₀, h0, map_zero])
  obtain ⟨z, u₀, rfl⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ₀ hx₀_ne
  obtain ⟨a, u₁, hα_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hα_ne hπ₁
  let π₁ : R₁ := algebraMap R₀ R₁ π₀
  have hπ₁K : algebraMap K₀ K₁ (algebraMap R₀ K₀ π₀) = algebraMap R₁ K₁ π₁ := by
    rw [← IsScalarTower.algebraMap_apply R₀ K₀ K₁, IsScalarTower.algebraMap_apply R₀ R₁ K₁]
  have hu₀K : algebraMap K₀ K₁ (algebraMap R₀ K₀ u₀.1) =
      algebraMap R₁ K₁ (algebraMap R₀ R₁ u₀.1) := by
    rw [← IsScalarTower.algebraMap_apply R₀ K₀ K₁, IsScalarTower.algebraMap_apply R₀ R₁ K₁]
  have hπ₁K_ne : algebraMap R₁ K₁ π₁ ≠ 0 := (map_ne_zero_iff _ hinj₁).mpr hπ₁.ne_zero
  have hz_eq : algebraMap R₁ K₁ (algebraMap R₀ R₁ u₀.1) * (algebraMap R₁ K₁ π₁) ^ z =
      algebraMap R₁ K₁ (u₁.1 * π₁ ^ a) := by
    rw [← hα_eq, ← hx₀, Units.smul_def, Algebra.smul_def, map_mul, map_zpow₀, hπ₁K, hu₀K]
  have hz_nonneg : 0 ≤ z := by
    by_contra hlt
    obtain ⟨b, hb⟩ : ∃ b : ℕ, z = -((b + 1 : ℕ) : ℤ) := ⟨(-z - 1).toNat, by omega⟩
    rw [hb, zpow_neg, zpow_natCast] at hz_eq
    have hmul := congrArg (· * (algebraMap R₁ K₁ π₁) ^ (b + 1)) hz_eq
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hπ₁K_ne), mul_one,
      ← map_pow (algebraMap R₁ K₁) π₁ (b + 1), ← map_mul, mul_assoc, ← pow_add] at hmul
    have hcongr := IsDiscreteValuationRing.unit_mul_pow_congr_pow hπ₁ hπ₁
      (Units.map (algebraMap R₀ R₁).toMonoidHom u₀) u₁ 0 (a + (b + 1))
      (by simpa [pow_zero, mul_one, mul_assoc] using hinj₁ hmul)
    omega
  lift z to ℕ using hz_nonneg
  rw [zpow_natCast, ← map_pow, ← map_mul] at hz_eq
  have hza : z = a := IsDiscreteValuationRing.unit_mul_pow_congr_pow hπ₁ hπ₁
    (Units.map (algebraMap R₀ R₁).toMonoidHom u₀) u₁ z a (hinj₁ hz_eq)
  subst hza
  exact ⟨z, u₀.1, u₀.isUnit, by rw [mul_comm (π₁ ^ z), hinj₁ hz_eq, ← hα_eq]⟩

end OddInertDiagonalization

end DVRHermitianDuality


section NormOneSplitting
variable {K₀ K₁ R₁ V₁ : Type*} [Field K₀] [Field K₁] [Algebra K₀ K₁] {σ : K₁ ≃ₐ[K₀] K₁}
  [CommRing R₁] [IsDomain R₁] [IsPrincipalIdealRing R₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
  [AddCommGroup V₁] [Module K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]

omit [IsFractionRing R₁ K₁] in
/-- Orthogonal splitting of an integral DVR Hermitian lattice along a norm-one element. -/
theorem inert_split_norm_one
    (HW₁ : CMHermitianSpace K₀ K₁ σ V₁) {N : Submodule R₁ V₁}
    (hN_full : IsFullLocal K₁ N) (hN_int : N ≤ inertDual HW₁ N)
    {e : V₁} (heN : e ∈ N) (he1 : HW₁.form e e = 1) :
    have he_ne : HW₁.form e e ≠ 0 := he1 ▸ one_ne_zero
    let U := orthComplement HW₁ e
    let HU := orthComplementSpace HW₁ e he_ne
    let ιU : U →ₗ[R₁] V₁ := U.subtype.restrictScalars R₁
    let N' : Submodule R₁ U := N.comap ιU
    N = Submodule.span R₁ {e} ⊔ N'.map ιU ∧
      inertDual HW₁ N = Submodule.span R₁ {e} ⊔ (inertDual HU N').map ιU ∧
      IsFullLocal K₁ N' ∧ N' ≤ inertDual HU N' ∧
      Nonempty ((↥(inertDual HW₁ N) ⧸ N.comap (inertDual HW₁ N).subtype) ≃ₗ[R₁]
        (↥(inertDual HU N') ⧸ N'.comap (inertDual HU N').subtype)) := by
  intro he_ne U HU ιU N'
  have hN_eq : N = Submodule.span R₁ {e} ⊔ N'.map ιU := by
    refine le_antisymm (fun x hx ↦ ?_) (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr heN)
      (by rintro _ ⟨u, hu, rfl⟩
          exact hu))
    obtain ⟨c, hc⟩ := hN_int hx e heN
    have hu_mem : x - c • e ∈ U := by
      rw [mem_orthComplement_iff, map_sub, LinearMap.sub_apply, ← algebraMap_smul K₁ c e,
        HW₁.form_smul_left, he1, mul_one, ← hc, sub_self]
    rw [show x = c • e + ιU ⟨x - c • e, hu_mem⟩ by change x = c • e + (x - c • e)
                                                   abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ c
      (Submodule.subset_span (Set.mem_singleton e))))
      (Submodule.mem_sup_right ⟨⟨x - c • e, hu_mem⟩, N.sub_mem hx (N.smul_mem c heN), rfl⟩)
  have hD_eq : inertDual HW₁ N = Submodule.span R₁ {e} ⊔ (inertDual HU N').map ιU := by
    rw [hN_eq, inertDual_sup]
    refine le_antisymm (fun z hz ↦ ?_) (sup_le ?_ ?_)
    · obtain ⟨hz_e, hz_N'⟩ := Submodule.mem_inf.mp hz
      obtain ⟨c, hc⟩ := hz_e e (Submodule.subset_span (Set.mem_singleton e))
      have hu_mem : z - c • e ∈ U := by
        rw [mem_orthComplement_iff, map_sub, LinearMap.sub_apply, ← algebraMap_smul K₁ c e,
          HW₁.form_smul_left, he1, mul_one, ← hc, sub_self]
      have hu_D' : (⟨z - c • e, hu_mem⟩ : U) ∈ inertDual HU N' := fun w hw ↦ by
        rw [orthComplementSpace_form_apply, map_sub, LinearMap.sub_apply,
          ← algebraMap_smul K₁ c e, HW₁.form_smul_left, HW₁.symm w.1 e,
          mem_orthComplement_iff.mp w.2, map_zero, mul_zero, sub_zero]
        exact hz_N' w.1 ⟨w, hw, rfl⟩
      rw [show z = c • e + ιU ⟨z - c • e, hu_mem⟩ by change z = c • e + (z - c • e)
                                                     abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ c
        (Submodule.subset_span (Set.mem_singleton e)))) (Submodule.mem_sup_right ⟨_, hu_D', rfl⟩)
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_inf]
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact hN_int heN (c • e) (N.smul_mem c heN)
      · obtain ⟨w, _, rfl⟩ := hy
        change HW₁.form e w.1 ∈ _
        rw [HW₁.symm w.1 e, mem_orthComplement_iff.mp w.2, map_zero]
        exact ⟨0, map_zero _⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [Submodule.mem_inf]
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        change HW₁.form u.1 (c • e) ∈ _
        rw [← algebraMap_smul K₁ c e, HW₁.form_smul_right, mem_orthComplement_iff.mp u.2, mul_zero]
        exact ⟨0, map_zero _⟩
      · obtain ⟨w, hw, rfl⟩ := hy
        change HW₁.form u.1 w.1 ∈ _
        rw [← orthComplementSpace_form_apply HW₁ e he_ne u w]
        exact hu w hw
  let pr : V₁ →ₗ[K₁] U :=
    { toFun := fun v ↦ ⟨v - HW₁.form v e • e, by
        rw [mem_orthComplement_iff, map_sub, LinearMap.sub_apply, HW₁.form_smul_left, he1,
          mul_one, sub_self]⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext <| by
        change (v₁ + v₂) - HW₁.form (v₁ + v₂) e • e =
          (v₁ - HW₁.form v₁ e • e) + (v₂ - HW₁.form v₂ e • e)
        rw [map_add, LinearMap.add_apply, add_smul]
        abel
      map_smul' := fun c v ↦ Subtype.ext <| by
        change c • v - HW₁.form (c • v) e • e = c • (v - HW₁.form v e • e)
        rw [HW₁.form_smul_left, mul_smul, smul_sub] }
  have hN'_full : IsFullLocal K₁ N' := by
    have hspan : Submodule.span K₁ (N' : Set U) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro w
      have hpr_span : ∀ v ∈ Submodule.span K₁ (N : Set V₁),
          pr v ∈ Submodule.span K₁ (N' : Set U) := fun v hv ↦ by
        induction hv using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨c, hc⟩ := hN_int hx e heN
          refine Submodule.subset_span (show x - HW₁.form x e • e ∈ N by
            rw [← hc, algebraMap_smul K₁ c e]
            exact N.sub_mem hx (N.smul_mem c heN))
        | zero =>
          rw [map_zero]
          exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ =>
          rw [map_add]
          exact Submodule.add_mem _ h₁ h₂
        | smul c _ _ h =>
          rw [pr.map_smul]
          exact Submodule.smul_mem _ c h
      have hpr_w : pr w.1 = w := Subtype.ext <| by
        change w.1 - HW₁.form w.1 e • e = w.1
        rw [mem_orthComplement_iff.mp w.2, zero_smul, sub_zero]
      exact hpr_w ▸ hpr_span w.1 (hN_full.1 ▸ Submodule.mem_top)
    let incN : N' →ₗ[R₁] N :=
      { toFun := fun u ↦ ⟨u.1.1, u.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have : Module.Finite R₁ N := hN_full.2
    exact ⟨hspan, Module.Finite.of_injective incN fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : N ↦ z.1) h))⟩
  have hN'_int : N' ≤ inertDual HU N' := fun u hu w hw ↦ by
    rw [orthComplementSpace_form_apply]
    exact hN_int hu w.1 hw
  let qFwd : ↥(inertDual HU N') →ₗ[R₁]
      ↥(inertDual HW₁ N) ⧸ N.comap (inertDual HW₁ N).subtype :=
    (Submodule.mkQ (N.comap (inertDual HW₁ N).subtype)).comp
      ({ toFun := fun u ↦ ⟨u.1.1, hD_eq ▸ Submodule.mem_sup_right ⟨u.1, u.2, rfl⟩⟩,
         map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ Subtype.ext (by
           simp only [RingHom.id_apply, SetLike.val_smul_of_tower]) } :
        ↥(inertDual HU N') →ₗ[R₁] ↥(inertDual HW₁ N))
  have hqFwd_surj : Function.Surjective qFwd := fun q ↦ by
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp (hD_eq ▸ hz)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy₂
    refine ⟨⟨u, hu⟩, (Submodule.Quotient.eq _).mpr ?_⟩
    change ιU u - (c • e + ιU u) ∈ N
    rw [show ιU u - (c • e + ιU u) = -(c • e) by abel]
    exact N.neg_mem (N.smul_mem c heN)
  have hqFwd_ker : LinearMap.ker qFwd = N'.comap (inertDual HU N').subtype := by
    ext ⟨u, hu⟩
    exact (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl
  exact ⟨hN_eq, hD_eq, hN'_full, hN'_int,
    ⟨(qFwd.quotKerEquivOfSurjective hqFwd_surj).symm.trans
      (Submodule.quotEquivOfEq _ _ hqFwd_ker)⟩⟩

omit [IsPrincipalIdealRing R₁] in
/-- Extends an `R₁`-basis of the orthogonal complement by appending a norm-one vector at `Fin.last
  d`. -/
@[expose]
def extendBasisSnoc
    (HW₁ : CMHermitianSpace K₀ K₁ σ V₁) {N : Submodule R₁ V₁}
    {e : V₁} (heN : e ∈ N) (he1 : HW₁.form e e = 1)
    (hN_eq : N = Submodule.span R₁ {e} ⊔
      (N.comap ((orthComplement HW₁ e).subtype.restrictScalars R₁)).map
        ((orthComplement HW₁ e).subtype.restrictScalars R₁))
    {d : ℕ} (b' : Module.Basis (Fin d) R₁
      (N.comap ((orthComplement HW₁ e).subtype.restrictScalars R₁))) :
    Module.Basis (Fin (d + 1)) R₁ N := by
  have hinj₁ : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  let vec : Fin (d + 1) → N := Fin.snoc (fun i : Fin d ↦ ⟨(b' i).1.1, (b' i).2⟩) ⟨e, heN⟩
  have hli : LinearIndependent R₁ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    have hcoe := congrArg Subtype.val hc
    rw [Submodule.coe_add, Submodule.coe_sum, ZeroMemClass.coe_zero] at hcoe
    simp only [vec, Fin.snoc_castSucc, Fin.snoc_last, Submodule.coe_smul] at hcoe
    have hlast : c (Fin.last d) = 0 := by
      have hfe := congrArg (fun v ↦ HW₁.form v e) hcoe
      rw [HW₁.form_zero_left, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
        ← algebraMap_smul K₁ (c (Fin.last d)) e, HW₁.form_smul_left, he1, mul_one] at hfe
      have hsum0 : ∑ i : Fin d, HW₁.form (c i.castSucc • (b' i).1.1) e = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [← algebraMap_smul K₁, HW₁.form_smul_left, mem_orthComplement_iff.mp (b' i).1.2,
            mul_zero]
      rw [hsum0, zero_add] at hfe
      exact (map_eq_zero_iff _ hinj₁).mp hfe
    rw [hlast, zero_smul, add_zero] at hcoe
    have hc' : ∑ i : Fin d, c i.castSucc • b' i = 0 :=
      Subtype.ext (Subtype.ext (by simpa [Submodule.coe_sum] using hcoe))
    exact fun j ↦ Fin.lastCases hlast
      (fun i ↦ Fintype.linearIndependent_iff.mp b'.linearIndependent (fun s ↦ c s.castSucc) hc' i) j
  have hspan : Submodule.span R₁ (Set.range vec) = ⊤ := by
    rw [eq_top_iff]
    intro ⟨x, hx⟩ _
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp (hN_eq ▸ hx)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy₂
    have hu_val : ∑ i : Fin d, b'.repr ⟨u, hu⟩ i • (b' i).1.1 = u.1 := by
      have hv := congrArg (fun z : N.comap ((orthComplement HW₁ e).subtype.restrictScalars R₁) ↦
        z.1.1) (b'.sum_repr ⟨u, hu⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, SetLike.val_smul_of_tower] using hv
    have hx_eq : (⟨c • e + u.1, hx⟩ : N) =
        c • vec (Fin.last d) + ∑ i : Fin d, b'.repr ⟨u, hu⟩ i • vec i.castSucc := by
      apply Subtype.ext
      simp only [vec, Fin.snoc_last, Fin.snoc_castSucc, Submodule.coe_add, Submodule.coe_smul,
        Submodule.coe_sum, hu_val]
    change (⟨c • e + u.1, hx⟩ : N) ∈ _
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  exact Module.Basis.mk hli hspan.ge

omit [IsDomain R₁] [IsPrincipalIdealRing R₁] in
/-- Evaluation of `extendBasisSnoc` on `Fin.castSucc i`. -/
@[scoped simp]
theorem extendBasisSnoc_apply_castSucc
    (HW₁ : CMHermitianSpace K₀ K₁ σ V₁) {N : Submodule R₁ V₁}
    {e : V₁} (heN : e ∈ N) (he1 : HW₁.form e e = 1)
    (hN_eq : N = Submodule.span R₁ {e} ⊔
      (N.comap ((orthComplement HW₁ e).subtype.restrictScalars R₁)).map
        ((orthComplement HW₁ e).subtype.restrictScalars R₁))
    {d : ℕ} (b' : Module.Basis (Fin d) R₁
      (N.comap ((orthComplement HW₁ e).subtype.restrictScalars R₁))) (i : Fin d) :
    (extendBasisSnoc HW₁ heN he1 hN_eq b' i.castSucc).1 = (b' i).1.1 := by
  simp [extendBasisSnoc]

omit [IsDomain R₁] [IsPrincipalIdealRing R₁] in
/-- Evaluation of `extendBasisSnoc` at `Fin.last d`. -/
@[scoped simp]
theorem extendBasisSnoc_apply_last
    (HW₁ : CMHermitianSpace K₀ K₁ σ V₁) {N : Submodule R₁ V₁}
    {e : V₁} (heN : e ∈ N) (he1 : HW₁.form e e = 1)
    (hN_eq : N = Submodule.span R₁ {e} ⊔
      (N.comap ((orthComplement HW₁ e).subtype.restrictScalars R₁)).map
        ((orthComplement HW₁ e).subtype.restrictScalars R₁))
    {d : ℕ} (b' : Module.Basis (Fin d) R₁
      (N.comap ((orthComplement HW₁ e).subtype.restrictScalars R₁))) :
    (extendBasisSnoc HW₁ heN he1 hN_eq b' (Fin.last d)).1 = e := by
  simp [extendBasisSnoc]

end NormOneSplitting

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LocalFiberCounts
