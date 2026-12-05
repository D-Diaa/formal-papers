/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.LinearAlgebra.SesquilinearForm.HermitianCharacter
public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.QuasiSelfDual
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Gluing

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Quasi-Self-Dual Genus Invariance, Bad-Modulus Quotients, and Split DVR Fibers

Let $E / F$ be a quadratic extension ($[E : F] = 2$, $\sigma \ne 1$) of number fields, and let
$(V, H)$ be a Hermitian space over $(E / F, \sigma)$ (`PaperLib.UnitaryShimura.CMHermitianSpace`).
Building on `QuasiSelfDual`, following H. Braun (*Ann. of Math.* (2) **42** (1941), 831–868), G.
Shimura (*Euler Products and Eisenstein Series*, CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P.
Hanke, and J.-K. Yu (*Publ. Math. Inst. Hautes Études Sci.* **93** (2001), 149–196), this module
proves:

1. **Local codifferent-dual bridge, genus invariance, and global dual index of
   `IsQuasiUnimodular`**: proves `mem_adicBaseLattice_cmHermitianDual_iff`,
   `isQuasiUnimodular_of_inSameCMHermitianGenus`, `adicQuotientEquiv`, and
   `natCard_cmHermitianDual_quotient_of_isQuasiUnimodular`.
2. **Bad-modulus sublattice index and coset invariance**: proves
   `natCard_quotient_prod_primes_smul_eq`, `natCard_quotient_prime_smul_eq`,
   `natCard_quotient_badModulusIdeal_smul_eq`, `quadFForm_mem_range_ringOfIntegers`,
   `exists_sub_mem_ideal_of_sub_mem_map_smul`, and
   `exists_one_sub_mem_badModulusIdeal_iff_of_sub_mem`.
3. **Quotient cardinalities over discrete valuation rings**: proves `natCard_quotient_span_pow_eq`,
   `natCard_quotient_smul_free`, and
   `natCard_quotient_maximalIdeal_adicCompletionIntegers_eq_absNorm`.
4. **Split DVR lattice fiber bijection and cardinality**: defines `splitDVRFiber` and proves
   `ideal_eq_span_pow_of_pow_mul_unit_mem`, `span_pow_eq_imp_eq`, and `natCard_splitDVRFiber_eq`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura ValuativeRel
  AdicLatticeGluing
  GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual
open scoped Matrix NumberField Pointwise TensorProduct WithZero nonZeroDivisors AdicLatticeGluing
  GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.QuasiDualGenus


/-! ### 1. Quasi-Self-Dual Genus Invariance and Global Dual Lattice Index -/

section QuasiDualGenusInvariance

/-- **Local Codifferent-Dual Characterization of `adicBaseLattice F 𝔭 (cmHermitianDual H M)`**:
for any full integral `𝓞 E`-lattice `M ⊆ V` (`M ≤ cmHermitianDual H M`), a local vector
`z ∈ F_𝔭 ⊗[F] V` lies in `adicBaseLattice F 𝔭 (cmHermitianDual H M)` if and only if
`H.symmFForm.baseChange` pairs `a • z` integrally with `adicBaseLattice F 𝔭 M` for every element
`a` in the relative codifferent `traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E)`. -/
theorem mem_adicBaseLattice_cmHermitianDual_iff
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {M : Submodule (𝓞 E) V}
    (hfull : IsFullOELattice (E := E) M) (hint : M ≤ cmHermitianDual H M)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (z : 𝔭.adicCompletion F ⊗[F] V) :
    z ∈ adicBaseLattice F 𝔭 (cmHermitianDual H M) ↔
      ∀ a ∈ Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E),
        ∀ w ∈ adicBaseLattice F 𝔭 M,
          H.symmFForm.baseChange (𝔭.adicCompletion F)
            (((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F) z) w ∈
            𝔭.adicCompletionIntegers F := by
  let _ : Module (𝓞 F) V := Module.compHom V (algebraMap (𝓞 F) F)
  have : IsScalarTower (𝓞 F) F V := ⟨fun r a v ↦ mul_smul (algebraMap (𝓞 F) F r) a v⟩
  have : IsScalarTower (𝓞 F) (𝓞 E) V := ⟨fun r s v ↦ by
    change (r • s) • v = algebraMap (𝓞 F) F r • (s • v)
    rw [Algebra.smul_def, ← algebraMap_smul E, map_mul, mul_smul, algebraMap_smul E s v,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, IsScalarTower.algebraMap_apply (𝓞 F) F E]
    exact algebraMap_smul E (algebraMap (𝓞 F) F r) (s • v)⟩
  let codiff := Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E)
  let actE : ∀ (w : HeightOneSpectrum (𝓞 F)), E →
      (w.adicCompletion F ⊗[F] V) →ₗ[w.adicCompletion F] (w.adicCompletion F ⊗[F] V) :=
    fun w a ↦ ((LinearMap.lsmul E V a).restrictScalars F).baseChange (w.adicCompletion F)
  have hfwd : ∀ (w : HeightOneSpectrum (𝓞 F)) (z₀ : w.adicCompletion F ⊗[F] V),
      z₀ ∈ adicBaseLattice F w (cmHermitianDual H M) →
      ∀ a ∈ codiff, ∀ w₀ ∈ adicBaseLattice F w M,
        H.symmFForm.baseChange (w.adicCompletion F) (actE w a z₀) w₀ ∈
          w.adicCompletionIntegers F := by
    intro w z₀ hz₀ a ha
    rw [adicBaseLattice_def] at hz₀
    induction hz₀ using Submodule.span_induction with
    | mem _ hu₁ =>
      obtain ⟨u₁, hu₁D, rfl⟩ := hu₁
      intro w₀ hw₀
      rw [adicBaseLattice_def] at hw₀
      induction hw₀ using Submodule.span_induction with
      | mem _ hu₂ =>
        obtain ⟨u₂, hu₂M, rfl⟩ := hu₂
        obtain ⟨r, hr⟩ :=
          (mem_ringOfIntegers_iff_forall_traceDual (F := F) (H.form u₁ u₂)).mp
            (hu₁D u₂ hu₂M) a ha
        change H.symmFForm.baseChange (w.adicCompletion F)
            ((1 : w.adicCompletion F) ⊗ₜ[F] (a • u₁)) ((1 : w.adicCompletion F) ⊗ₜ[F] u₂) ∈ _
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
      | smul o w₁ _ hw₁ =>
        change H.symmFForm.baseChange (w.adicCompletion F) _
            ((o : w.adicCompletion F) • w₁) ∈ _
        rw [LinearMap.map_smul, smul_eq_mul]
        exact mul_mem o.2 hw₁
    | zero =>
      intro _ _
      rw [map_zero, map_zero, LinearMap.zero_apply]
      exact zero_mem _
    | add _ _ _ _ h₁ h₂ =>
      intro w₀ hw₀
      rw [map_add, map_add, LinearMap.add_apply]
      exact add_mem (h₁ w₀ hw₀) (h₂ w₀ hw₀)
    | smul o z₁ _ hz₁ =>
      intro w₀ hw₀
      change H.symmFForm.baseChange (w.adicCompletion F)
          (actE w a ((o : w.adicCompletion F) • z₁)) w₀ ∈ _
      rw [(actE w a).map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_mem o.2 (hz₁ w₀ hw₀)
  refine ⟨hfwd 𝔭 z, fun hz ↦ ?_⟩
  have hM_span : Submodule.span F ((M.restrictScalars (𝓞 F) : Submodule (𝓞 F) V) : Set V) = ⊤ := by
    rw [Submodule.coe_restrictScalars]
    exact span_F_eq_top_of_span_E_eq_top (F := F) hfull.1
  let u𝔭 : 𝔭.adicCompletionIntegers F ⊗[𝓞 F] V := (adicTensorEquiv F V 𝔭).symm z
  obtain ⟨y, hy_𝔭, hy_ne⟩ :=
    TauCeti.exists_sub_tmul_mem_baseChange_and_forall_ne (K := F) hM_span 𝔭 u𝔭
  have hM_le_dual : ∀ w : HeightOneSpectrum (𝓞 F),
      adicBaseLattice F w M ≤ adicBaseLattice F w (cmHermitianDual H M) :=
    (le_iff_forall_adicBaseLattice_le (F := F) (E := E) M (cmHermitianDual H M)).mp hint
  have hy_mem_at : ∀ (w : HeightOneSpectrum (𝓞 F))
      (t : w.adicCompletionIntegers F ⊗[𝓞 F] V),
      t ∈ (M.restrictScalars (𝓞 F)).baseChange (w.adicCompletionIntegers F) →
      adicTensorEquiv F V w t ∈ adicBaseLattice F w M := fun w t ht ↦ by
    have hm := map_baseChange_adicCompletionTensorEquiv_of_tower w (M.restrictScalars (𝓞 F))
    rw [Submodule.coe_restrictScalars] at hm
    rw [adicBaseLattice_def, ← hm]
    exact ⟨t, ht, rfl⟩
  have hz_sub : z - (1 : 𝔭.adicCompletion F) ⊗ₜ[F] y ∈ adicBaseLattice F 𝔭 M := by
    have h1 := hy_mem_at 𝔭 _ hy_𝔭
    rwa [map_sub, (adicTensorEquiv F V 𝔭).apply_symm_apply,
      adicTensorEquiv_tmul, OneMemClass.coe_one] at h1
  have hy_other : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ 𝔭 →
      (1 : w.adicCompletion F) ⊗ₜ[F] y ∈ adicBaseLattice F w M := fun w hw_ne ↦ by
    have h1 := hy_mem_at w _ (hy_ne w hw_ne)
    rwa [adicTensorEquiv_tmul, OneMemClass.coe_one] at h1
  have hy_dual : y ∈ cmHermitianDual H M := fun u hu ↦ by
    rw [mem_ringOfIntegers_iff_forall_traceDual (F := F)]
    intro a ha
    rw [mem_ringOfIntegers_iff_forall_adicCompletionIntegers]
    intro w
    have hw_eval : algebraMap F (w.adicCompletion F) (Algebra.trace F E (a * H.form y u)) =
        H.symmFForm.baseChange (w.adicCompletion F)
          (actE w a ((1 : w.adicCompletion F) ⊗ₜ[F] y))
          ((1 : w.adicCompletion F) ⊗ₜ[F] u) := by
      simp only [actE, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
        LinearMap.lsmul_apply, LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def,
        CMHermitianSpace.symmFForm_apply, H.form_smul_left]
    rw [hw_eval]
    have hu_mem : (1 : w.adicCompletion F) ⊗ₜ[F] u ∈ adicBaseLattice F w M :=
      Submodule.subset_span ⟨u, hu, rfl⟩
    by_cases hw : w = 𝔭
    · subst hw
      have hdecomp : (1 : w.adicCompletion F) ⊗ₜ[F] y =
          z - (z - (1 : w.adicCompletion F) ⊗ₜ[F] y) := by abel
      rw [hdecomp, map_sub, map_sub, LinearMap.sub_apply]
      exact sub_mem (hz a ha _ hu_mem) (hfwd w _ (hM_le_dual w hz_sub) a ha _ hu_mem)
    · exact hfwd w _ (hM_le_dual w (hy_other w hw)) a ha _ hu_mem
  have hz_sum : z = (z - (1 : 𝔭.adicCompletion F) ⊗ₜ[F] y) +
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] y := by abel
  rw [hz_sum]
  exact add_mem (hM_le_dual 𝔭 hz_sub) (Submodule.subset_span ⟨y, hy_dual, rfl⟩)

/-- **Genus Invariance of `IsQuasiUnimodular`**: if `L ⊆ V` is a full `T`-quasi-self-dual
`𝓞 E`-lattice, then every `L' ⊆ V` in `InSameCMHermitianGenus H L L'` is `T`-quasi-self-dual. -/
theorem isQuasiUnimodular_of_inSameCMHermitianGenus
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    {L L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L) (hgen : InSameCMHermitianGenus H L L') :
    IsQuasiUnimodular H T L' := by
  rw [isQuasiUnimodular_def] at hqsd ⊢
  have : FiniteDimensional E V := finiteDimensional_of_isFullOELattice hfull
  have hfull' : IsFullOELattice (E := E) L' :=
    isFullOELattice_of_inSameCMHermitianGenus hσ H hfull hgen
  let actE : ∀ (𝔭 : HeightOneSpectrum (𝓞 F)), E →
      (𝔭.adicCompletion F ⊗[F] V) →ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] V) :=
    fun 𝔭 a ↦ ((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F)
  have hpol_preserve : ∀ (𝔭 : HeightOneSpectrum (𝓞 F))
      (f𝔭 : (𝔭.adicCompletion F ⊗[F] V) ≃ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] V)),
      (∀ z, H.quadFForm.baseChange (𝔭.adicCompletion F) (f𝔭 z) =
        H.quadFForm.baseChange (𝔭.adicCompletion F) z) →
      ∀ z₁ z₂, H.symmFForm.baseChange (𝔭.adicCompletion F) (f𝔭 z₁) (f𝔭 z₂) =
        H.symmFForm.baseChange (𝔭.adicCompletion F) z₁ z₂ := fun 𝔭 f𝔭 hq z₁ z₂ ↦ by
    rw [← polar_quadFForm_baseChange hσ H, ← polar_quadFForm_baseChange hσ H]
    dsimp only [QuadraticMap.polar]
    rw [← map_add f𝔭, hq, hq, hq]
  have hint' : L' ≤ cmHermitianDual H L' := fun x hx y hy ↦ by
    rw [mem_ringOfIntegers_iff_forall_traceDual (F := F)]
    intro a ha
    rw [mem_ringOfIntegers_iff_forall_adicCompletionIntegers]
    intro 𝔭
    obtain ⟨f𝔭, hcomm𝔭, hquad𝔭, hlat𝔭⟩ := hgen 𝔭
    have hzx : f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x) ∈
        adicBaseLattice F 𝔭 (cmHermitianDual H L) := by
      refine (le_iff_forall_adicBaseLattice_le (F := F) (E := E) L (cmHermitianDual H L)).mp
        hqsd.1 𝔭 ?_
      rw [← hlat𝔭, f𝔭.apply_symm_apply]
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    have hzy : f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] y) ∈ adicBaseLattice F 𝔭 L := by
      rw [← hlat𝔭, f𝔭.apply_symm_apply]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    have hm := (mem_adicBaseLattice_cmHermitianDual_iff H hfull hqsd.1 𝔭 _).mp hzx a ha _ hzy
    have hact_symm : f𝔭 (actE 𝔭 a (f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x))) =
        actE 𝔭 a ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x) := by
      have hc := LinearMap.congr_fun (hcomm𝔭 a) (f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x))
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, f𝔭.apply_symm_apply] using hc
    rw [← hpol_preserve 𝔭 f𝔭 hquad𝔭, hact_symm, f𝔭.apply_symm_apply] at hm
    simpa only [actE, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
      LinearMap.lsmul_apply, LinearMap.BilinForm.baseChange_tmul, mul_one,
      Algebra.smul_def, CMHermitianSpace.symmFForm_apply, H.form_smul_left] using hm
  have hdual_lat : ∀ (𝔭 : HeightOneSpectrum (𝓞 F))
      (f𝔭 : (𝔭.adicCompletion F ⊗[F] V) ≃ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] V)),
      (∀ a : E, f𝔭.toLinearMap ∘ₗ actE 𝔭 a = actE 𝔭 a ∘ₗ f𝔭.toLinearMap) →
      (∀ z, H.quadFForm.baseChange (𝔭.adicCompletion F) (f𝔭 z) =
        H.quadFForm.baseChange (𝔭.adicCompletion F) z) →
      (∀ z, f𝔭 z ∈ adicBaseLattice F 𝔭 L' ↔ z ∈ adicBaseLattice F 𝔭 L) →
      ∀ z, f𝔭 z ∈ adicBaseLattice F 𝔭 (cmHermitianDual H L') ↔
        z ∈ adicBaseLattice F 𝔭 (cmHermitianDual H L) := by
    intro 𝔭 f𝔭 hcomm𝔭 hquad𝔭 hlat𝔭 z
    rw [mem_adicBaseLattice_cmHermitianDual_iff H hfull' hint' 𝔭 (f𝔭 z),
      mem_adicBaseLattice_cmHermitianDual_iff H hfull hqsd.1 𝔭 z]
    refine forall₂_congr fun a _ ↦ ?_
    have hact : actE 𝔭 a (f𝔭 z) = f𝔭 (actE 𝔭 a z) :=
      (LinearMap.congr_fun (hcomm𝔭 a) z).symm
    constructor
    · intro h w hw
      have hfw : f𝔭 w ∈ adicBaseLattice F 𝔭 L' := (hlat𝔭 w).mpr hw
      have hm := h (f𝔭 w) hfw
      rwa [hact, hpol_preserve 𝔭 f𝔭 hquad𝔭] at hm
    · intro h w' hw'
      have hw : f𝔭.symm w' ∈ adicBaseLattice F 𝔭 L := by
        rw [← hlat𝔭, f𝔭.apply_symm_apply]
        exact hw'
      have hm := h (f𝔭.symm w') hw
      change H.symmFForm.baseChange (𝔭.adicCompletion F) (actE 𝔭 a z) (f𝔭.symm w') ∈
        𝔭.adicCompletionIntegers F at hm
      rw [← hpol_preserve 𝔭 f𝔭 hquad𝔭, f𝔭.apply_symm_apply, ← hact] at hm
      exact hm
  refine ⟨hint', fun 𝔭 h𝔭 ↦ ?_, fun 𝔮 h𝔮 ↦ ?_⟩
  · obtain ⟨f𝔭, hcomm𝔭, hquad𝔭, hlat𝔭⟩ := hgen 𝔭
    have hd := hdual_lat 𝔭 f𝔭 hcomm𝔭 hquad𝔭 hlat𝔭
    ext z
    rw [← f𝔭.apply_symm_apply z, hd, hqsd.2.1 𝔭 h𝔭, ← hlat𝔭]
  · obtain ⟨f𝔮, hcomm𝔮, hquad𝔮, hlat𝔮⟩ := hgen 𝔮
    have hd := hdual_lat 𝔮 f𝔮 hcomm𝔮 hquad𝔮 hlat𝔮
    obtain ⟨hle_smul, hcard⟩ := hqsd.2.2 𝔮 h𝔮
    have hf_smul : ∀ (o : 𝔮.adicCompletionIntegers F) (w : 𝔮.adicCompletion F ⊗[F] V),
        f𝔮 (o • w) = o • f𝔮 w := fun o w ↦ f𝔮.map_smul (o : 𝔮.adicCompletion F) w
    refine ⟨Submodule.smul_le.mpr fun r hr z hz ↦ ?_, ?_⟩
    · have hz_symm : f𝔮.symm z ∈ adicBaseLattice F 𝔮 (cmHermitianDual H L) := by
        rw [← hd, f𝔮.apply_symm_apply]
        exact hz
      have hsm : r • f𝔮.symm z ∈ adicBaseLattice F 𝔮 L :=
        hle_smul (Submodule.smul_mem_smul hr hz_symm)
      have hf_eq : f𝔮 (r • f𝔮.symm z) = r • z := by
        rw [hf_smul, f𝔮.apply_symm_apply]
      rw [← hf_eq, hlat𝔮]
      exact hsm
    · let eDual : ↥(adicBaseLattice F 𝔮 (cmHermitianDual H L)) ≃
          ↥(adicBaseLattice F 𝔮 (cmHermitianDual H L')) :=
        { toFun := fun z ↦ ⟨f𝔮 z.1, (hd z.1).mpr z.2⟩
          invFun := fun z' ↦ ⟨f𝔮.symm z'.1, (hd (f𝔮.symm z'.1)).mp (by
            rw [f𝔮.apply_symm_apply]
            exact z'.2)⟩
          left_inv := fun z ↦ Subtype.ext (f𝔮.symm_apply_apply z.1)
          right_inv := fun z' ↦ Subtype.ext (f𝔮.apply_symm_apply z'.1) }
      let M₁ := (adicBaseLattice F 𝔮 L).comap (adicBaseLattice F 𝔮 (cmHermitianDual H L)).subtype
      let M₂ := (adicBaseLattice F 𝔮 L').comap (adicBaseLattice F 𝔮 (cmHermitianDual H L')).subtype
      let qEqv : (↥(adicBaseLattice F 𝔮 (cmHermitianDual H L)) ⧸ M₁) ≃
          (↥(adicBaseLattice F 𝔮 (cmHermitianDual H L')) ⧸ M₂) :=
        Quotient.congr eDual fun z₁ z₂ ↦ by
          rw [Submodule.quotientRel_def, Submodule.quotientRel_def]
          change z₁.1 - z₂.1 ∈ adicBaseLattice F 𝔮 L ↔ f𝔮 z₁.1 - f𝔮 z₂.1 ∈ adicBaseLattice F 𝔮 L'
          rw [← map_sub f𝔮, hlat𝔮]
      rw [← hcard]
      exact (Nat.card_congr qEqv).symm

/-- **Global-to-Local Adic Submodule Quotient Equivalence**: if `A ≤ B` are `𝓞 E`-submodules of `V`
with `Submodule.span F (A : Set V) = ⊤` and `adicBaseLattice F w B ≤ adicBaseLattice F w A` outside
a finite set `S` of primes of `𝓞 F`, the diagonal reduction map is an additive isomorphism from
`↥B ⧸ A.comap B.subtype` onto the finite product over `𝔭 : S` of the local adic quotients. -/
@[expose]
def adicQuotientEquiv
    {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {A B : Submodule (𝓞 E) V} (_hle : A ≤ B) (hspan : Submodule.span F (A : Set V) = ⊤)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hout : ∀ w : HeightOneSpectrum (𝓞 F), w ∉ S →
      adicBaseLattice F w B ≤ adicBaseLattice F w A) :
    (↥B ⧸ A.comap B.subtype) ≃+
      ∀ 𝔭 : S, (↥(adicBaseLattice F 𝔭.1 B) ⧸
        (adicBaseLattice F 𝔭.1 A).comap (adicBaseLattice F 𝔭.1 B).subtype) := by
  let locQuot (𝔭 : HeightOneSpectrum (𝓞 F)) :=
    ↥(adicBaseLattice F 𝔭 B) ⧸ (adicBaseLattice F 𝔭 A).comap (adicBaseLattice F 𝔭 B).subtype
  let rawFun : ↥B → ∀ 𝔭 : S, locQuot 𝔭.1 := fun b 𝔭 ↦
    Submodule.Quotient.mk ⟨(1 : 𝔭.1.adicCompletion F) ⊗ₜ[F] b.1,
      Submodule.subset_span ⟨b.1, b.2, rfl⟩⟩
  have hraw_add : ∀ b₁ b₂ : ↥B, rawFun (b₁ + b₂) = rawFun b₁ + rawFun b₂ := fun b₁ b₂ ↦
    funext fun 𝔭 ↦ by
      dsimp only [rawFun, Pi.add_apply]
      rw [← Submodule.Quotient.mk_add]
      congr 1
      ext
      exact TensorProduct.tmul_add 1 b₁.1 b₂.1
  have hraw_rel : ∀ b₁ b₂ : ↥B,
      (Submodule.quotientRel (A.comap B.subtype)).r b₁ b₂ → rawFun b₁ = rawFun b₂ := by
    intro b₁ b₂ hrel
    have hsub : b₁.1 - b₂.1 ∈ A := (Submodule.quotientRel_def (A.comap B.subtype)).mp hrel
    funext 𝔭
    dsimp only [rawFun]
    rw [Submodule.Quotient.eq]
    change (1 : 𝔭.1.adicCompletion F) ⊗ₜ[F] b₁.1 -
      (1 : 𝔭.1.adicCompletion F) ⊗ₜ[F] b₂.1 ∈ adicBaseLattice F 𝔭.1 A
    rw [← TensorProduct.tmul_sub]
    exact Submodule.subset_span ⟨b₁.1 - b₂.1, hsub, rfl⟩
  let hom : (↥B ⧸ A.comap B.subtype) →+ ∀ 𝔭 : S, locQuot 𝔭.1 :=
    { toFun := Quotient.lift rawFun hraw_rel
      map_zero' := by
        change rawFun 0 = 0
        funext 𝔭
        dsimp only [rawFun, Pi.zero_apply]
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
        change (1 : 𝔭.1.adicCompletion F) ⊗ₜ[F] (0 : V) ∈ adicBaseLattice F 𝔭.1 A
        rw [TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      map_add' := by
        rintro ⟨b₁⟩ ⟨b₂⟩
        exact hraw_add b₁ b₂ }
  refine AddEquiv.ofBijective hom ⟨?_, ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro qb hqb
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ qb
    have hb : rawFun b = 0 := hqb
    rw [AddSubgroup.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, mem_iff_forall_one_tmul_mem_adicBaseLattice (F := F) (E := E)]
    intro w
    by_cases hw : w ∈ S
    · have hw0 := congrFun hb ⟨w, hw⟩
      dsimp only [rawFun, Pi.zero_apply] at hw0
      rw [Submodule.Quotient.mk_eq_zero] at hw0
      exact hw0
    · exact hout w hw (Submodule.subset_span ⟨b.1, b.2, rfl⟩)
  · classical
    let _ : Module (𝓞 F) V := Module.compHom V (algebraMap (𝓞 F) F)
    have : IsScalarTower (𝓞 F) F V := ⟨fun r a v ↦ mul_smul (algebraMap (𝓞 F) F r) a v⟩
    have : IsScalarTower (𝓞 F) (𝓞 E) V := ⟨fun r s v ↦ by
      change (r • s) • v = algebraMap (𝓞 F) F r • (s • v)
      rw [Algebra.smul_def, ← algebraMap_smul E, map_mul, mul_smul, algebraMap_smul E s v,
        ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, IsScalarTower.algebraMap_apply (𝓞 F) F E]
      exact algebraMap_smul E (algebraMap (𝓞 F) F r) (s • v)⟩
    have hA_le_B : ∀ w : HeightOneSpectrum (𝓞 F),
        adicBaseLattice F w A ≤ adicBaseLattice F w B :=
      (le_iff_forall_adicBaseLattice_le (F := F) (E := E) A B).mp _hle
    have hmem_at : ∀ (w : HeightOneSpectrum (𝓞 F))
        (t : w.adicCompletionIntegers F ⊗[𝓞 F] V),
        t ∈ (A.restrictScalars (𝓞 F)).baseChange (w.adicCompletionIntegers F) →
        adicTensorEquiv F V w t ∈ adicBaseLattice F w A := fun w t ht ↦ by
      have hm := map_baseChange_adicCompletionTensorEquiv_of_tower w (A.restrictScalars (𝓞 F))
      rw [Submodule.coe_restrictScalars] at hm
      rw [adicBaseLattice_def, ← hm]
      exact ⟨t, ht, rfl⟩
    have hsingle : ∀ (𝔭 : S) (q : locQuot 𝔭.1),
        ∃ c : ↥B ⧸ A.comap B.subtype, hom c = Pi.single 𝔭 q := by
      intro 𝔭 q
      obtain ⟨⟨z, hzB⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      let u𝔭 : 𝔭.1.adicCompletionIntegers F ⊗[𝓞 F] V :=
        (adicTensorEquiv F V 𝔭.1).symm z
      obtain ⟨x, hx_𝔭, hx_ne⟩ := TauCeti.exists_sub_tmul_mem_baseChange_and_forall_ne (K := F)
        (N := A.restrictScalars (𝓞 F)) hspan 𝔭.1 u𝔭
      have hz_sub : z - (1 : 𝔭.1.adicCompletion F) ⊗ₜ[F] x ∈ adicBaseLattice F 𝔭.1 A := by
        have h1 := hmem_at 𝔭.1 _ hx_𝔭
        rwa [map_sub, (adicTensorEquiv F V 𝔭.1).apply_symm_apply,
          adicTensorEquiv_tmul, OneMemClass.coe_one] at h1
      have hx_other : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ 𝔭.1 →
          (1 : w.adicCompletion F) ⊗ₜ[F] x ∈ adicBaseLattice F w A := fun w hw_ne ↦ by
        have h1 := hmem_at w _ (hx_ne w hw_ne)
        rwa [adicTensorEquiv_tmul, OneMemClass.coe_one] at h1
      have hxB : x ∈ B := by
        rw [mem_iff_forall_one_tmul_mem_adicBaseLattice (F := F) (E := E)]
        intro w
        by_cases hw : w = 𝔭.1
        · subst w
          have heq : (1 : 𝔭.1.adicCompletion F) ⊗ₜ[F] x =
              z - (z - (1 : 𝔭.1.adicCompletion F) ⊗ₜ[F] x) := by abel
          rw [heq]
          exact sub_mem hzB (hA_le_B 𝔭.1 hz_sub)
        · exact hA_le_B w (hx_other w hw)
      have hhom_mk : ∀ (b : ↥B) (w : S), hom (Submodule.Quotient.mk b) w = rawFun b w :=
        fun _ _ ↦ rfl
      refine ⟨Submodule.Quotient.mk ⟨x, hxB⟩, funext fun 𝔮 ↦ ?_⟩
      rw [hhom_mk]
      by_cases h𝔮 : 𝔮 = 𝔭
      · subst 𝔮
        rw [Pi.single_eq_same]
        dsimp only [rawFun]
        rw [Submodule.Quotient.eq]
        change (1 : 𝔭.1.adicCompletion F) ⊗ₜ[F] x - z ∈ adicBaseLattice F 𝔭.1 A
        have hneg := neg_mem hz_sub
        rwa [neg_sub] at hneg
      · rw [Pi.single_eq_of_ne h𝔮]
        dsimp only [rawFun]
        rw [Submodule.Quotient.mk_eq_zero]
        exact hx_other 𝔮.1 (fun heq ↦ h𝔮 (Subtype.ext heq))
    intro t
    choose c hc using fun 𝔭 : S ↦ hsingle 𝔭 (t 𝔭)
    refine ⟨∑ 𝔭 : S, c 𝔭, ?_⟩
    rw [map_sum]
    ext 𝔮
    rw [Fintype.sum_apply, Finset.sum_eq_single 𝔮]
    · rw [hc, Pi.single_eq_same]
    · intro 𝔭 _ hne
      rw [hc, Pi.single_eq_of_ne (Ne.symm hne)]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ 𝔮))

/-- Evaluation of `adicQuotientEquiv` on a quotient class `mk b`. -/
@[scoped simp]
theorem adicQuotientEquiv_mk
    {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {A B : Submodule (𝓞 E) V} (hle : A ≤ B) (hspan : Submodule.span F (A : Set V) = ⊤)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hout : ∀ w : HeightOneSpectrum (𝓞 F), w ∉ S →
      adicBaseLattice F w B ≤ adicBaseLattice F w A) (b : ↥B) (𝔭 : S) :
    adicQuotientEquiv hle hspan S hout (Submodule.Quotient.mk b) 𝔭 =
      Submodule.Quotient.mk ⟨(1 : 𝔭.1.adicCompletion F) ⊗ₜ[F] b.1,
        Submodule.subset_span ⟨b.1, b.2, rfl⟩⟩ := by
  rfl

/-- **Global Dual Quotient Cardinality for `T`-Quasi-Self-Dual Lattices**: if `L ⊆ V` is a full
`T`-quasi-self-dual `𝓞 E`-lattice, then `|L^∨ / L| = ∏ 𝔮 ∈ T, N(𝔮)²`. -/
theorem natCard_cmHermitianDual_quotient_of_isQuasiUnimodular
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    {L : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L) :
    Nat.card (↥(cmHermitianDual H L) ⧸ L.comap (cmHermitianDual H L).subtype) =
      ∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal) ^ 2 := by
  rw [isQuasiUnimodular_def] at hqsd
  have hspan : Submodule.span F (L : Set V) = ⊤ := span_F_eq_top_of_span_E_eq_top hfull.1
  have hout : ∀ w : HeightOneSpectrum (𝓞 F), w ∉ T →
      adicBaseLattice F w (cmHermitianDual H L) ≤ adicBaseLattice F w L :=
    fun w hw ↦ (hqsd.2.1 w hw).le
  rw [Nat.card_congr (adicQuotientEquiv hqsd.1 hspan T hout).toEquiv, Nat.card_pi]
  refine (Finset.prod_congr rfl fun 𝔮 _ ↦ (hqsd.2.2 𝔮.1 𝔮.2).2).trans ?_
  exact Finset.prod_coe_sort T fun 𝔮 ↦ (Ideal.absNorm 𝔮.asIdeal) ^ 2

end QuasiDualGenusInvariance

section BadModulusCosetNorms

/-- Quotient cardinality of a full `𝓞 E`-lattice modulo a product of distinct base primes. -/
theorem natCard_quotient_prod_primes_smul_eq
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (S : Finset (HeightOneSpectrum (𝓞 F))) {n : ℕ} (hn : Module.finrank E V = n)
    {L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L') :
    let I := ∏ 𝔭 ∈ S, 𝔭.asIdeal
    Nat.card (↥L' ⧸ (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • L').comap L'.subtype) =
      (Ideal.absNorm I) ^ (2 * n) := by
  intro I
  let A : Submodule (𝓞 E) V := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • L'
  have hle : A ≤ L' := Submodule.smul_le.mpr fun _ _ v hv ↦ L'.smul_mem _ hv
  have hI_ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun 𝔭 _ ↦ 𝔭.ne_bot
  obtain ⟨m₀, hm₀I, hm₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
  have hm₀F_ne : algebraMap (𝓞 F) F m₀ ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm₀_ne
  have hspanA : Submodule.span F (A : Set V) = ⊤ := by
    have hspanL' : Submodule.span F (L' : Set V) = ⊤ := span_F_eq_top_of_span_E_eq_top hfull.1
    have hL'_le : (L' : Set V) ⊆ Submodule.span F (A : Set V) := fun v hv ↦ by
      have hmv : (algebraMap (𝓞 F) (𝓞 E) m₀) • v ∈ A :=
        Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hm₀I) hv
      have hrel : v = (algebraMap (𝓞 F) F m₀)⁻¹ • ((algebraMap (𝓞 F) (𝓞 E) m₀) • v) := by
        rw [← algebraMap_smul E (algebraMap (𝓞 F) (𝓞 E) m₀) v,
          ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
          IsScalarTower.algebraMap_apply (𝓞 F) F E,
          algebraMap_smul E (algebraMap (𝓞 F) F m₀) v, inv_smul_smul₀ hm₀F_ne]
      rw [hrel]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hmv)
    exact eq_top_iff.mpr (hspanL' ▸ Submodule.span_le.mpr hL'_le)
  have hout : ∀ w : HeightOneSpectrum (𝓞 F), w ∉ S →
      adicBaseLattice F w L' ≤ adicBaseLattice F w A := fun w hw ↦ by
    classical
    rw [adicBaseLattice_map_smul_eq, map_prod_asIdeal_adicCompletionIntegers, ite_eq_right hw,
      ← Ideal.one_eq_top, one_smul]
  rw [Nat.card_congr (adicQuotientEquiv hle hspanA S hout).toEquiv, Nat.card_pi]
  have hterm : ∀ 𝔭 : S,
      Nat.card (↥(adicBaseLattice F 𝔭.1 L') ⧸
        (adicBaseLattice F 𝔭.1 A).comap (adicBaseLattice F 𝔭.1 L').subtype) =
        (Ideal.absNorm 𝔭.1.asIdeal) ^ (2 * n) := fun 𝔭 ↦ by
    have hadic : adicBaseLattice F 𝔭.1 A =
        IsLocalRing.maximalIdeal (𝔭.1.adicCompletionIntegers F) • adicBaseLattice F 𝔭.1 L' := by
      classical
      rw [adicBaseLattice_map_smul_eq, map_prod_asIdeal_adicCompletionIntegers, ite_eq_left 𝔭.2]
    rw [hadic]
    exact natCard_adicBaseLattice_quotient_maximalIdeal_smul hn hfull 𝔭.1
  refine ((Finset.prod_congr rfl fun 𝔭 _ ↦ hterm 𝔭).trans
    (Finset.prod_coe_sort S fun 𝔭 ↦ (Ideal.absNorm 𝔭.asIdeal) ^ (2 * n))).trans ?_
  symm
  rw [map_prod Ideal.absNorm, Finset.prod_pow]


/-- **Prime-Modulus Sublattice Quotient Cardinality**: for any full `𝓞 E`-lattice `L' ⊆ V` in
rank `Module.finrank E V = n` and any height-one prime `𝔭` of `𝓞 F`,
`|L' / (𝔭 𝓞_E · L')| = N(𝔭)^(2n)`. -/
theorem natCard_quotient_prime_smul_eq
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (𝔭 : HeightOneSpectrum (𝓞 F)) {n : ℕ} (hn : Module.finrank E V = n)
    {L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L') :
    Nat.card (↥L' ⧸ (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L').comap L'.subtype) =
      (Ideal.absNorm 𝔭.asIdeal) ^ (2 * n) := by
  simpa only [Finset.prod_singleton] using natCard_quotient_prod_primes_smul_eq {𝔭} hn hfull

/-- **Bad-Modulus Sublattice Index Formula**: for `[Algebra.IsQuadraticExtension F E]`,
`Module.finrank E V = n`, and `IsFullOELattice L'`,
`|L' / (M₀ 𝓞_E · L')| = N(M₀)^(2n)` where `M₀ = badModulusIdeal F E T`. -/
theorem natCard_quotient_badModulusIdeal_smul_eq
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (T : Finset (HeightOneSpectrum (𝓞 F))) {n : ℕ} (hn : Module.finrank E V = n)
    {L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L') :
    Nat.card (↥L' ⧸
      (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (badModulusIdeal F E T) • L').comap L'.subtype) =
      (Ideal.absNorm (badModulusIdeal F E T)) ^ (2 * n) := by
  rw [badModulusIdeal_def]
  exact natCard_quotient_prod_primes_smul_eq (badModulusFinset F E T) hn hfull

/-- **Integrality of `H.quadFForm` on Integral `𝓞 E`-Lattices** (valid at all primes, including
dyadic primes): if `L' ≤ cmHermitianDual H L'`, then `H.quadFForm x ∈ 𝓞 F` for all `x ∈ L'`. -/
theorem quadFForm_mem_range_ringOfIntegers
    {F E V : Type*} [Field F] [NumberField F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') {x : V} (hx : x ∈ L') :
    H.quadFForm x ∈ Set.range (algebraMap (𝓞 F) F) := by
  obtain ⟨s, hs⟩ := hint hx x hx
  have hmap : algebraMap F E (H.quadFForm x) = algebraMap (𝓞 E) E s :=
    (H.algebraMap_quadFForm hσ x).trans hs.symm
  obtain ⟨p, hp_monic, hp_eval⟩ := (s : 𝓞 E).isIntegral_coe
  have hintF : IsIntegral ℤ (H.quadFForm x) := by
    refine ⟨p, hp_monic, (algebraMap F E).injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂ p (algebraMap ℤ F) (algebraMap F E) (H.quadFForm x),
      show (algebraMap F E).comp (algebraMap ℤ F) = algebraMap ℤ E from RingHom.ext_int _ _,
      hmap]
    exact hp_eval
  exact ⟨⟨H.quadFForm x, hintF⟩, rfl⟩

/-- **Unconditional Modulo-`I` Norm Congruence Across `Ideal.map ... I • L'`** (including dyadic
divisors of `I`): if `L' ≤ cmHermitianDual H L'`, `x, y ∈ L'`, and
`x - y ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • L'`, then `H.quadFForm x` and `H.quadFForm y`
come from elements `tx, ty : 𝓞 F` satisfying `tx - ty ∈ I`. -/
theorem exists_sub_mem_ideal_of_sub_mem_map_smul
    {F E V : Type*} [Field F] [NumberField F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {H : CMHermitianSpace F E σ V} {L' : Submodule (𝓞 E) V}
    (hint : L' ≤ cmHermitianDual H L') (I : Ideal (𝓞 F)) {x y : V}
    (hx : x ∈ L') (hy : y ∈ L')
    (hxy : x - y ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • L') :
    ∃ tx ty : 𝓞 F, H.quadFForm x = algebraMap (𝓞 F) F tx ∧
      H.quadFForm y = algebraMap (𝓞 F) F ty ∧ tx - ty ∈ I := by
  have hpol : ∀ u v : V,
      H.quadFForm (u + v) = H.quadFForm u + H.quadFForm v + H.symmFForm u v := fun u v ↦
    (algebraMap F E).injective <| by
      rw [H.algebraMap_quadFForm hσ (u + v), RingHom.map_add (algebraMap F E),
        RingHom.map_add (algebraMap F E), H.algebraMap_quadFForm hσ u,
        H.algebraMap_quadFForm hσ v, CMHermitianSpace.symmFForm_apply,
        Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ (H.form u v),
        map_add (H.form (u + v)), map_add H.form, LinearMap.add_apply, LinearMap.add_apply,
        H.symm u v]
      ring
  have hsymm_int : ∀ u ∈ L', ∀ v ∈ L', ∃ b : 𝓞 F, algebraMap (𝓞 F) F b = H.symmFForm u v := by
    intro u hu v hv
    obtain ⟨tuv, htuv⟩ := quadFForm_mem_range_ringOfIntegers hσ hint (L'.add_mem hu hv)
    obtain ⟨tu, htu⟩ := quadFForm_mem_range_ringOfIntegers hσ hint hu
    obtain ⟨tv, htv⟩ := quadFForm_mem_range_ringOfIntegers hσ hint hv
    refine ⟨tuv - tu - tv, ?_⟩
    rw [map_sub, map_sub, htuv, htu, htv, hpol u v]
    ring
  have hsmul_tower : ∀ (r : 𝓞 F) (v : V),
      (algebraMap (𝓞 F) (𝓞 E) r) • v = algebraMap (𝓞 F) F r • v := fun r v ↦ by
    rw [← algebraMap_smul E, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 F) F E, algebraMap_smul E]
  let Ssub : Submodule (𝓞 E) V :=
    { carrier := {z | z ∈ L' ∧
        (∀ u ∈ L', ∃ b : 𝓞 F, b ∈ I ∧ algebraMap (𝓞 F) F b = H.symmFForm u z) ∧
        ∃ a : 𝓞 F, a ∈ I ∧ algebraMap (𝓞 F) F a = H.quadFForm z}
      zero_mem' := ⟨L'.zero_mem, ⟨fun u _ ↦ ⟨0, I.zero_mem, by simp⟩,
        ⟨0, I.zero_mem, by simp⟩⟩⟩
      add_mem' := fun {z₁ z₂} ⟨hz₁, hsym₁, ⟨a₁, ha₁, hqa₁⟩⟩ ⟨hz₂, hsym₂, ⟨a₂, ha₂, hqa₂⟩⟩ ↦ by
        refine ⟨L'.add_mem hz₁ hz₂, ⟨fun u hu ↦ ?_, ?_⟩⟩
        · obtain ⟨b₁, hb₁, hqb₁⟩ := hsym₁ u hu
          obtain ⟨b₂, hb₂, hqb₂⟩ := hsym₂ u hu
          exact ⟨b₁ + b₂, I.add_mem hb₁ hb₂, by rw [map_add, map_add, hqb₁, hqb₂]⟩
        · obtain ⟨b₁₂, hb₁₂, hqb₁₂⟩ := hsym₂ z₁ hz₁
          exact ⟨a₁ + a₂ + b₁₂, I.add_mem (I.add_mem ha₁ ha₂) hb₁₂, by
            rw [map_add, map_add, hqa₁, hqa₂, hqb₁₂, hpol z₁ z₂]⟩
      smul_mem' := fun c {z} ⟨hz, hsym, ⟨a, ha, hqa⟩⟩ ↦ by
        refine ⟨L'.smul_mem c hz, ⟨fun u hu ↦ ?_, ?_⟩⟩
        · have hcomm : H.symmFForm u (c • z) =
              H.symmFForm ((RingOfIntegers.mapRingEquiv σ.toRingEquiv c) • u) z := by
            rw [CMHermitianSpace.symmFForm_apply, CMHermitianSpace.symmFForm_apply,
              ← algebraMap_smul E c z, H.form_smul_right,
              ← algebraMap_smul E (RingOfIntegers.mapRingEquiv σ.toRingEquiv c) u,
              H.form_smul_left]
            rfl
          obtain ⟨b, hb, hqb⟩ := hsym _ (L'.smul_mem _ hu)
          exact ⟨b, hb, hqb.trans hcomm.symm⟩
        · have hcz : H.quadFForm (c • z) =
              Algebra.norm F (algebraMap (𝓞 E) E c) * H.quadFForm z :=
            (algebraMap F E).injective <| by
              rw [H.algebraMap_quadFForm hσ (c • z), map_mul, H.algebraMap_quadFForm hσ z,
                Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ,
                ← algebraMap_smul E c z, H.form_smul_left, H.form_smul_right]
              ring
          have hnorm_int : IsIntegral ℤ (Algebra.norm F (algebraMap (𝓞 E) E c)) := by
            have hE : IsIntegral ℤ (algebraMap F E (Algebra.norm F (algebraMap (𝓞 E) E c))) := by
              rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ]
              exact IsIntegral.mul c.isIntegral_coe
                ((RingOfIntegers.mapRingEquiv σ.toRingEquiv c : 𝓞 E).isIntegral_coe)
            obtain ⟨p, hp_m, hp_e⟩ := hE
            refine ⟨p, hp_m, (algebraMap F E).injective ?_⟩
            rw [map_zero, Polynomial.hom_eval₂ p (algebraMap ℤ F) (algebraMap F E),
              show (algebraMap F E).comp (algebraMap ℤ F) = algebraMap ℤ E from
                RingHom.ext_int _ _]
            exact hp_e
          let nc : 𝓞 F := ⟨Algebra.norm F (algebraMap (𝓞 E) E c), hnorm_int⟩
          have hnc : algebraMap (𝓞 F) F nc = Algebra.norm F (algebraMap (𝓞 E) E c) := rfl
          exact ⟨nc * a, I.mul_mem_left nc ha, by rw [map_mul, hnc, hqa, hcz]⟩ }
  have hle_S : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • L' ≤ Ssub := by
    refine Submodule.smul_le.mpr fun s hs w hw ↦ ?_
    rw [Ideal.map] at hs
    induction hs using Submodule.span_induction with
    | mem _ hr =>
      obtain ⟨r, hrI, rfl⟩ := hr
      refine ⟨L'.smul_mem _ hw, ⟨fun u hu ↦ ?_, ?_⟩⟩
      · obtain ⟨b, hb⟩ := hsymm_int u hu w hw
        refine ⟨r * b, I.mul_mem_right b hrI, ?_⟩
        rw [map_mul, hb, hsmul_tower, LinearMap.map_smul, smul_eq_mul]
      · obtain ⟨tw, htw⟩ := quadFForm_mem_range_ringOfIntegers hσ hint hw
        refine ⟨r ^ 2 * tw, I.mul_mem_right tw (by rw [sq]
                                                   exact I.mul_mem_left r hrI), ?_⟩
        rw [map_mul, map_pow, htw, hsmul_tower, H.quadFForm.map_smul, smul_eq_mul, sq]
    | zero =>
      rw [zero_smul]
      exact Ssub.zero_mem
    | add _ _ _ _ ih₁ ih₂ =>
      rw [add_smul]
      exact Ssub.add_mem ih₁ ih₂
    | smul c s₀ _ ih =>
      have hcs : (c • s₀) • w = c • (s₀ • w) := mul_smul c s₀ w
      rw [hcs]
      exact Ssub.smul_mem c ih
  obtain ⟨_, hsym_z, ⟨az, haz, hqaz⟩⟩ := hle_S hxy
  obtain ⟨byz, hbyz, hqbyz⟩ := hsym_z y hy
  obtain ⟨tx, htx⟩ := quadFForm_mem_range_ringOfIntegers hσ hint hx
  obtain ⟨ty, hty⟩ := quadFForm_mem_range_ringOfIntegers hσ hint hy
  have htx_eq : tx = ty + az + byz :=
    FaithfulSMul.algebraMap_injective (𝓞 F) F <| by
      rw [htx, map_add, map_add, hty, hqaz, hqbyz]
      have hx_eq : x = y + (x - y) := by abel
      conv_lhs => rw [hx_eq]
      exact hpol y (x - y)
  refine ⟨tx, ty, htx.symm, hty.symm, ?_⟩
  rw [htx_eq]
  simpa only [add_assoc, add_sub_cancel_left] using I.add_mem haz hbyz

/-- **Coset Invariance of Norm-One Congruence Modulo `badModulusIdeal F E T`**: for any integral
`𝓞 E`-lattice `L' ≤ cmHermitianDual H L'`, the condition `∃ t : 𝓞 F, t - 1 ∈ M₀ ∧ Q_H(x) = t` is
invariant across cosets of `Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (badModulusIdeal F E T) • L'`. -/
theorem exists_one_sub_mem_badModulusIdeal_iff_of_sub_mem
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {L' : Submodule (𝓞 E) V} (hint : L' ≤ cmHermitianDual H L') {x y : V}
    (hx : x ∈ L') (hy : y ∈ L')
    (hxy : x - y ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (badModulusIdeal F E T) • L') :
    (∃ t : 𝓞 F, t - 1 ∈ badModulusIdeal F E T ∧ H.quadFForm x = algebraMap (𝓞 F) F t) ↔
      (∃ t : 𝓞 F, t - 1 ∈ badModulusIdeal F E T ∧ H.quadFForm y = algebraMap (𝓞 F) F t) := by
  obtain ⟨tx, ty, htx, hty, hsub⟩ :=
    exists_sub_mem_ideal_of_sub_mem_map_smul hσ hint (badModulusIdeal F E T) hx hy hxy
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) F
  constructor
  · rintro ⟨t, ht1, ht_eq⟩
    have htx_eq : tx = t := hinj (htx.symm.trans ht_eq)
    subst htx_eq
    refine ⟨ty, ?_, hty⟩
    have hrel : ty - 1 = (tx - 1) - (tx - ty) := by ring
    rw [hrel]
    exact (badModulusIdeal F E T).sub_mem ht1 hsub
  · rintro ⟨t, ht1, ht_eq⟩
    have hty_eq : ty = t := hinj (hty.symm.trans ht_eq)
    subst hty_eq
    refine ⟨tx, ?_, htx⟩
    have hrel : tx - 1 = (ty - 1) + (tx - ty) := by ring
    rw [hrel]
    exact (badModulusIdeal F E T).add_mem ht1 hsub

end BadModulusCosetNorms



/-! ### 2. Quotient Cardinalities Over Discrete Valuation Rings -/
section DVRQuotientCard

/-- Quotient cardinality `|R ⧸ (π^r)| = |R ⧸ (π)|^r` for any nonzero `π` in a domain `R`. -/
theorem natCard_quotient_span_pow_eq {R : Type*} [CommRing R] [IsDomain R]
    {π : R} (hπ : π ≠ 0) (r : ℕ) :
    Nat.card (R ⧸ Ideal.span {π ^ r}) = Nat.card (R ⧸ Ideal.span {π}) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.span_singleton_one, Nat.card_eq_one_iff_unique]
    exact ⟨Ideal.Quotient.subsingleton_iff.mpr rfl, inferInstance⟩
  | succ m ih =>
    let I_succ : Ideal R := Ideal.span {π ^ (m + 1)}
    let I_m : Ideal R := Ideal.span {π ^ m}
    let K_sub : Submodule R (R ⧸ I_succ) :=
      Submodule.map (Ideal.Quotient.mkₐ R I_succ).toLinearMap I_m
    have hle : I_succ ≤ I_m := Ideal.span_singleton_le_span_singleton.mpr ⟨π, by rw [pow_succ]⟩
    let qMap : (R ⧸ I_succ) ⧸ K_sub →ₗ[R] R ⧸ I_m :=
      Submodule.liftQ K_sub (Ideal.Quotient.factorₐ R hle).toLinearMap <| by
        rintro _ ⟨x, hx, rfl⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hqMap_bij : Function.Bijective qMap := ⟨fun u₁ u₂ h ↦ by
      obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁
      obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ u₂
      obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
      obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
      exact (Submodule.Quotient.eq K_sub).mpr
        ⟨x₁ - x₂, Ideal.Quotient.eq.mp h, map_sub (Ideal.Quotient.mk I_succ) x₁ x₂⟩, fun z ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Submodule.Quotient.mk (Ideal.Quotient.mk I_succ x), rfl⟩⟩
    let mulPow : R ⧸ Ideal.span {π} → K_sub :=
      Quotient.lift (fun a : R ↦ ⟨Ideal.Quotient.mk I_succ (a * π ^ m), Submodule.mem_map.mpr
          ⟨a * π ^ m, Ideal.mem_span_singleton.mpr ⟨a, mul_comm _ _⟩, rfl⟩⟩)
        (fun a₁ a₂ hrel ↦ Subtype.ext <| Ideal.Quotient.eq.mpr <| by
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound hrel))
          refine Ideal.mem_span_singleton.mpr ⟨c, ?_⟩
          calc a₁ * π ^ m - a₂ * π ^ m = (a₁ - a₂) * π ^ m := by ring
            _ = π ^ (m + 1) * c := by
                rw [hc, pow_succ]
                ring)
    have hmulPow_bij : Function.Bijective mulPow := ⟨fun q₁ q₂ h ↦ by
      obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrArg Subtype.val h))
      have hsub : (a₁ - a₂ - c * π) * π ^ m = 0 := by
        calc (a₁ - a₂ - c * π) * π ^ m = a₁ * π ^ m - a₂ * π ^ m - π ^ (m + 1) * c := by
              rw [pow_succ]
              ring
          _ = 0 := sub_eq_zero.mpr hc
      have ha : a₁ - a₂ = π * c := by
        linear_combination (mul_eq_zero.mp hsub).resolve_right (pow_ne_zero m hπ)
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, ha⟩), fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
      refine ⟨Ideal.Quotient.mk _ a, Subtype.ext ?_⟩
      change Ideal.Quotient.mk I_succ (a * π ^ m) = Ideal.Quotient.mk I_succ (π ^ m * a)
      rw [mul_comm]⟩
    have hlag : Nat.card (R ⧸ I_succ) = Nat.card ((R ⧸ I_succ) ⧸ K_sub) * Nat.card K_sub :=
      K_sub.toAddSubgroup.index_mul_card.symm
    rw [hlag, Nat.card_congr (Equiv.ofBijective qMap hqMap_bij),
      Nat.card_congr (Equiv.ofBijective mulPow hmulPow_bij).symm, ih, pow_succ]

/-- Quotient cardinality `|M ⧸ (π^r • ⊤)| = |R ⧸ (π)|^(r * |ι|)` for a free `R`-module `M`. -/
theorem natCard_quotient_smul_free {R M ι : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Fintype ι]
    (b : Module.Basis ι R M) {π : R} (hπ : π ≠ 0) (r : ℕ) :
    Nat.card (M ⧸ (π ^ r • (⊤ : Submodule R M))) =
      Nat.card (R ⧸ Ideal.span {π}) ^ (r * Fintype.card ι) := by
  classical
  let toPi : M →ₗ[R] (ι → R ⧸ Ideal.span {π ^ r}) := (LinearMap.pi fun i : ι ↦
      (Ideal.Quotient.mkₐ R (Ideal.span {π ^ r})).toLinearMap.comp (LinearMap.proj i)).comp
      b.equivFun.toLinearMap
  have hker : LinearMap.ker toPi = π ^ r • (⊤ : Submodule R M) := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun hx ↦ ?_, fun ⟨y, _, hy⟩ ↦ ?_⟩
    · choose a ha using fun i : ι ↦
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx i))
      refine ⟨∑ i : ι, a i • b i, Submodule.mem_top, ?_⟩
      conv_rhs => rw [← b.sum_repr x]
      have ha' : ∀ i : ι, b.repr x i = π ^ r * a i := ha
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ha' i, mul_smul]
    · subst hy
      funext i
      change Ideal.Quotient.mk (Ideal.span {π ^ r}) ((b.repr (π ^ r • y)) i) = 0
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨b.repr y i, rfl⟩
  have hsurj : Function.Surjective toPi := fun f ↦ by
    choose c hc using fun i : ι ↦ Ideal.Quotient.mk_surjective (f i)
    refine ⟨b.equivFun.symm c, funext fun i ↦ ?_⟩
    change Ideal.Quotient.mk (Ideal.span {π ^ r}) (b.equivFun (b.equivFun.symm c) i) = f i
    rw [b.equivFun.apply_symm_apply, hc i]
  let eqv := (Submodule.quotEquivOfEq (π ^ r • (⊤ : Submodule R M)) (LinearMap.ker toPi)
    hker.symm).trans (toPi.quotKerEquivOfSurjective hsurj)
  rw [Nat.card_congr eqv.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_univ,
    natCard_quotient_span_pow_eq hπ r, ← pow_mul]

/-- Residue cardinality `|𝓞_{F_𝔭} ⧸ (π)| = Ideal.absNorm 𝔭.asIdeal` for an irreducible `π`. -/
theorem natCard_quotient_maximalIdeal_adicCompletionIntegers_eq_absNorm
    {F : Type*} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))
    {π : 𝔭.adicCompletionIntegers F} (hπ : Irreducible π) :
    Nat.card (𝔭.adicCompletionIntegers F ⧸ Ideal.span {π}) = Ideal.absNorm 𝔭.asIdeal := by
  rw [← hπ.maximalIdeal_eq, Ideal.absNorm_eq_natCard]
  exact (Nat.card_congr (𝔭.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv).symm
end DVRQuotientCard

/-! ### 3. Split DVR Lattice Fiber Bijection and Cardinality -/
section SplitDVRFiberCount

/-- Every ideal `J` containing `π^k u_t` (`(π)` maximal, `IsUnit u_t`) equals `(π^m)` (`m ≤ k`). -/
theorem ideal_eq_span_pow_of_pow_mul_unit_mem {R₀ : Type*} [CommRing R₀]
    {π u_t : R₀} (hπ_max : (Ideal.span {π}).IsMaximal) (hu_t : IsUnit u_t)
    (k : ℕ) (J : Ideal R₀) (hmem : π ^ k * u_t ∈ J) :
    ∃ m ≤ k, J = Ideal.span {π ^ m} := by
  induction k generalizing J with
  | zero =>
    rw [pow_zero, one_mul] at hmem
    exact ⟨0, le_rfl, (Ideal.eq_top_of_isUnit_mem J hmem hu_t).trans
      (by rw [pow_zero, Ideal.span_singleton_one])⟩
  | succ k ih =>
    by_cases hle : J ≤ Ideal.span {π}
    · let J' : Ideal R₀ := Submodule.comap (LinearMap.mulLeft R₀ π) J
      have hmem' : π ^ k * u_t ∈ J' := by
        change π * (π ^ k * u_t) ∈ J
        rwa [← mul_assoc, ← pow_succ']
      obtain ⟨m, hm, hm_eq⟩ := ih J' hmem'
      refine ⟨m + 1, Nat.succ_le_succ hm, le_antisymm (fun x hx ↦ ?_) ?_⟩
      · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (hle hx)
        have hy : y ∈ J' := hx
        rw [hm_eq] at hy
        obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
        exact Ideal.mem_span_singleton.mpr ⟨z, by rw [pow_succ']
                                                  ring⟩
      · rw [Ideal.span_singleton_le_iff_mem, pow_succ']
        exact (hm_eq ▸ Ideal.mem_span_singleton_self (π ^ m) : π ^ m ∈ J')
    · have hsup : Ideal.span {π} ⊔ J = ⊤ := by
        by_contra hne_top
        exact hle (le_sup_right.trans (hπ_max.eq_of_le hne_top le_sup_left).symm.le)
      obtain ⟨x, hx, j, hj, hxj⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : R₀) ∈ _)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
      have hmk : Ideal.Quotient.mk J (π * c) = 1 := by
        rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq,
          show π * c - 1 = -j by linear_combination hxj]
        exact J.neg_mem hj
      have hsub_mem : 1 - (π * c) ^ (k + 1) ∈ J :=
        Ideal.Quotient.eq.mp ((map_one (Ideal.Quotient.mk J)).trans
          (by rw [map_pow, hmk, one_pow]))
      obtain ⟨u, rfl⟩ := hu_t
      have hpc_mem : (π * c) ^ (k + 1) ∈ J := by
        have hrel : (π * c) ^ (k + 1) = (c ^ (k + 1) * ↑u⁻¹) * (π ^ (k + 1) * ↑u) := by
          calc (π * c) ^ (k + 1) = π ^ (k + 1) * c ^ (k + 1) * ((u : R₀) * ↑u⁻¹) := by
                rw [Units.mul_inv, mul_pow, mul_one]
            _ = (c ^ (k + 1) * ↑u⁻¹) * (π ^ (k + 1) * ↑u) := by ring
        rw [hrel]
        exact J.mul_mem_left _ hmem
      have hone : (1 : R₀) ∈ J := by
        have hsum := J.add_mem hsub_mem hpc_mem
        rwa [sub_add_cancel] at hsum
      exact ⟨0, Nat.zero_le _, ((Ideal.eq_top_iff_one J).mpr hone).trans
        (by rw [pow_zero, Ideal.span_singleton_one])⟩

/-- Equality `(π^a) = (π^b)` for a nonzero nonunit `π` in a domain forces `a = b`. -/
theorem span_pow_eq_imp_eq {R₀ : Type*} [CommRing R₀] [IsDomain R₀]
    {π : R₀} (hπ_ne : π ≠ 0) (hπ_nunit : ¬ IsUnit π) {a b : ℕ}
    (heq : Ideal.span ({π ^ a} : Set R₀) = Ideal.span {π ^ b}) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this heq.symm (Nat.le_of_not_le hab)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rcases eq_or_ne d 0 with rfl | hd
  · omega
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (heq ▸ Ideal.mem_span_singleton_self (π ^ a) : π ^ a ∈ Ideal.span {π ^ (a + (d' + 1))})
    have hmul1 : π * (π ^ d' * c) = 1 := (mul_left_cancel₀ (pow_ne_zero a hπ_ne) <| by
      calc π ^ a * 1 = π ^ (a + (d' + 1)) * c := by rw [mul_one, hc]
        _ = π ^ a * (π * (π ^ d' * c)) := by rw [pow_add, pow_succ']
                                             ring).symm
    exact False.elim (hπ_nunit ⟨⟨π, π ^ d' * c, hmul1, mul_comm π _ ▸ hmul1⟩, rfl⟩)

/-- Fiber of `R₀`-submodules `A₁ ⊆ V₁` containing `v₁`, sent into `R₀` by `ℓ`, and intersecting
`LinearMap.ker ℓ` in `N₁`. -/
@[expose]
def splitDVRFiber (R₀ : Type*) {K₀ V₁ : Type*} [CommSemiring R₀] [Field K₀] [Algebra R₀ K₀]
    [AddCommGroup V₁] [Module K₀ V₁] [Module R₀ V₁] [IsScalarTower R₀ K₀ V₁]
    (ℓ : V₁ →ₗ[K₀] K₀) (v₁ : V₁) (N₁ : Submodule R₀ (LinearMap.ker ℓ)) :
    Set (Submodule R₀ V₁) :=
  {A₁ : Submodule R₀ V₁ |
    v₁ ∈ A₁ ∧ (∀ x ∈ A₁, ℓ x ∈ Set.range (algebraMap R₀ K₀)) ∧
      A₁.comap ((LinearMap.ker ℓ).subtype.restrictScalars R₀) = N₁}

/-- Defining membership criterion for `splitDVRFiber`. -/
theorem mem_splitDVRFiber_iff {R₀ K₀ V₁ : Type*} [CommSemiring R₀] [Field K₀] [Algebra R₀ K₀]
    [AddCommGroup V₁] [Module K₀ V₁] [Module R₀ V₁] [IsScalarTower R₀ K₀ V₁]
    {ℓ : V₁ →ₗ[K₀] K₀} {v₁ : V₁} {N₁ : Submodule R₀ (LinearMap.ker ℓ)} {A₁ : Submodule R₀ V₁} :
    A₁ ∈ splitDVRFiber R₀ ℓ v₁ N₁ ↔ v₁ ∈ A₁ ∧ (∀ x ∈ A₁, ℓ x ∈ Set.range (algebraMap R₀ K₀)) ∧
        A₁.comap ((LinearMap.ker ℓ).subtype.restrictScalars R₀) = N₁ := Iff.rfl

private def mkSplitDVRLattice {R₀ K₀ V₁ : Type*} [CommSemiring R₀] [Field K₀] [Algebra R₀ K₀]
    [AddCommGroup V₁] [Module K₀ V₁] [Module R₀ V₁] [IsScalarTower R₀ K₀ V₁]
    (ℓ : V₁ →ₗ[K₀] K₀) (v₁ : V₁) (N₁ : Submodule R₀ (LinearMap.ker ℓ)) (π : R₀)
    (r : ℕ) (u : N₁) : Submodule R₀ V₁ :=
  N₁.map ((LinearMap.ker ℓ).subtype.restrictScalars R₀) ⊔
    Submodule.span R₀ {((algebraMap R₀ K₀ π) ^ r)⁻¹ • (v₁ + (u : V₁))}

/-- **Exact Split DVR Lattice Fiber Cardinality**: over any discrete valuation ring `(R₀, K₀)` with
uniformizer `π`, if `ℓ v₁ = π^k u_t` (`IsUnit u_t`) and `N₁ ⊆ ker ℓ` is free of rank `d`, then
`splitDVRFiber R₀ ℓ v₁ N₁` has cardinality `∑ r ∈ Finset.range (k + 1), |R₀ / (π)|^(r d)`. -/
theorem natCard_splitDVRFiber_eq
    {R₀ K₀ V₁ : Type*} [CommRing R₀] [IsDomain R₀] [IsDiscreteValuationRing R₀]
    [Field K₀] [Algebra R₀ K₀] [IsFractionRing R₀ K₀]
    [AddCommGroup V₁] [Module K₀ V₁] [Module R₀ V₁] [IsScalarTower R₀ K₀ V₁]
    (ℓ : V₁ →ₗ[K₀] K₀) (v₁ : V₁) {π u_t : R₀} [Finite (R₀ ⧸ Ideal.span {π})]
    (hπ : Irreducible π) (hu_t : IsUnit u_t) (k : ℕ) (hℓv₁ : ℓ v₁ = algebraMap R₀ K₀ (π ^ k * u_t))
    {d : ℕ} (N₁ : Submodule R₀ (LinearMap.ker ℓ)) (bN : Module.Basis (Fin d) R₀ N₁) :
    Nat.card (splitDVRFiber R₀ ℓ v₁ N₁) =
      ∑ r ∈ Finset.range (k + 1), Nat.card (R₀ ⧸ Ideal.span {π}) ^ (r * d) := by
  have hπ_ne : π ≠ 0 := hπ.ne_zero
  have hπ_max : (Ideal.span {π}).IsMaximal :=
    hπ.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal R₀
  have hinj : Function.Injective (algebraMap R₀ K₀) := FaithfulSMul.algebraMap_injective R₀ K₀
  let πK : K₀ := algebraMap R₀ K₀ π
  have hπK_ne : πK ≠ 0 := (map_ne_zero_iff _ hinj).mpr hπ_ne
  let ιW : LinearMap.ker ℓ →ₗ[R₀] V₁ := (LinearMap.ker ℓ).subtype.restrictScalars R₀
  have hℓ_gen : ∀ (r : Fin (k + 1)) (u : N₁), ℓ (((πK ^ (r : ℕ))⁻¹) • (v₁ + (u : V₁))) =
        algebraMap R₀ K₀ (π ^ (k - (r : ℕ)) * u_t) := fun r u ↦ by
    have hr_le : (r : ℕ) ≤ k := Nat.lt_succ_iff.mp r.2
    rw [ℓ.map_smul, map_add, show ℓ (u : V₁) = 0 from u.1.2, add_zero, hℓv₁, smul_eq_mul,
      map_mul, map_pow, map_mul, map_pow]
    change ((πK ^ (r : ℕ))⁻¹) * (πK ^ k * algebraMap R₀ K₀ u_t) =
      πK ^ (k - (r : ℕ)) * algebraMap R₀ K₀ u_t
    rw [show πK ^ k = πK ^ (r : ℕ) * πK ^ (k - (r : ℕ)) by rw [← pow_add, Nat.add_sub_of_le hr_le]]
    field_simp [pow_ne_zero (r : ℕ) hπK_ne]
  have hmem_fib : ∀ (r : Fin (k + 1)) (u : N₁),
      mkSplitDVRLattice ℓ v₁ N₁ π (r : ℕ) u ∈ splitDVRFiber R₀ ℓ v₁ N₁ := fun r u ↦ by
    let z : V₁ := ((πK ^ (r : ℕ))⁻¹) • (v₁ + (u : V₁))
    refine ⟨?_, fun x hx ↦ ?_, ?_⟩
    · have hv₁_eq : v₁ = ιW (-u) + (π ^ (r : ℕ)) • z := by
        change v₁ = -(u : V₁) + (π ^ (r : ℕ)) • (((πK ^ (r : ℕ))⁻¹) • (v₁ + (u : V₁)))
        rw [← algebraMap_smul K₀ (π ^ (r : ℕ)), map_pow, smul_inv_smul₀ (pow_ne_zero _ hπK_ne)]
        abel
      have hmem_rhs : ιW (-u) + (π ^ (r : ℕ)) • z ∈ mkSplitDVRLattice ℓ v₁ N₁ π (r : ℕ) u :=
        Submodule.add_mem _ (Submodule.mem_sup_left ⟨-u, N₁.neg_mem u.2, rfl⟩)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      rwa [← hv₁_eq] at hmem_rhs
    · obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨w₀, _, rfl⟩ := Submodule.mem_map.mp hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_add, show ℓ (ιW w₀) = 0 from w₀.2, zero_add, ← algebraMap_smul K₀ c, ℓ.map_smul,
        hℓ_gen r u, smul_eq_mul, ← map_mul]
      exact ⟨_, rfl⟩
    · ext w₀
      rw [Submodule.mem_comap]
      refine ⟨fun hw₀ ↦ ?_, fun hw₀ ↦ Submodule.mem_sup_left ⟨w₀, hw₀, rfl⟩⟩
      obtain ⟨y₁, hy₁, y₂, hy₂, hy_eq⟩ := Submodule.mem_sup.mp hw₀
      obtain ⟨w₁, hw₁, rfl⟩ := Submodule.mem_map.mp hy₁
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
      have h0 : ℓ (ιW w₁ + c • z) = 0 := by
        rw [hy_eq]
        exact w₀.2
      rw [map_add, show ℓ (ιW w₁) = 0 from w₁.2, zero_add, ← algebraMap_smul K₀ c,
        ℓ.map_smul, hℓ_gen r u, smul_eq_mul, ← map_mul] at h0
      have hc : c = 0 := (mul_eq_zero.mp ((map_eq_zero_iff _ hinj).mp h0)).resolve_right
        (mul_ne_zero (pow_ne_zero _ hπ_ne) hu_t.ne_zero)
      rw [hc, zero_smul, add_zero] at hy_eq
      rwa [← (Subtype.ext hy_eq : w₁ = w₀)]
  have himg_ideal : ∀ (r : Fin (k + 1)) (u : N₁),
      ({r₀ : R₀ | ∃ x ∈ mkSplitDVRLattice ℓ v₁ N₁ π (r : ℕ) u, ℓ x = algebraMap R₀ K₀ r₀} :
        Set R₀) = Ideal.span {π ^ (k - (r : ℕ))} := fun r u ↦ by
    ext r₀
    change (∃ x ∈ mkSplitDVRLattice ℓ v₁ N₁ π (r : ℕ) u, ℓ x = algebraMap R₀ K₀ r₀) ↔
      r₀ ∈ Ideal.span {π ^ (k - (r : ℕ))}
    rw [Ideal.mem_span_singleton]
    refine ⟨fun ⟨x, hx, hrx⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨w₁, _, rfl⟩ := Submodule.mem_map.mp hy₁
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
      rw [map_add, show ℓ (ιW w₁) = 0 from w₁.2, zero_add, ← algebraMap_smul K₀ c,
        ℓ.map_smul, hℓ_gen r u, smul_eq_mul, ← map_mul] at hrx
      exact ⟨c * u_t, by linear_combination (hinj hrx).symm⟩
    · subst hc
      obtain ⟨ut, rfl⟩ := hu_t
      refine ⟨(c * ↑ut⁻¹) • (((πK ^ (r : ℕ))⁻¹) • (v₁ + (u : V₁))),
        Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)), ?_⟩
      rw [← algebraMap_smul K₀ (c * ↑ut⁻¹), ℓ.map_smul, hℓ_gen r u, smul_eq_mul, ← map_mul]
      congr 1
      calc (c * ↑ut⁻¹) * (π ^ (k - (r : ℕ)) * ↑ut)
          = π ^ (k - (r : ℕ)) * c * ((ut : R₀) * ↑ut⁻¹) := by ring
        _ = π ^ (k - (r : ℕ)) * c := by rw [Units.mul_inv, mul_one]
  let liftQ : (r : Fin (k + 1)) → N₁ ⧸ (π ^ (r : ℕ) • (⊤ : Submodule R₀ N₁)) →
      splitDVRFiber R₀ ℓ v₁ N₁ := fun r ↦
    Quotient.lift (fun u ↦ ⟨mkSplitDVRLattice ℓ v₁ N₁ π (r : ℕ) u, hmem_fib r u⟩) <| by
      intro u₁ u₂ hrel
      obtain ⟨w, _, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
        ((Submodule.Quotient.eq _).mp (Quotient.sound hrel))
      apply Subtype.ext
      have hsymm : ∀ (a b : N₁), b - a ∈ π ^ (r : ℕ) • (⊤ : Submodule R₀ N₁) →
          mkSplitDVRLattice ℓ v₁ N₁ π (r : ℕ) b ≤ mkSplitDVRLattice ℓ v₁ N₁ π (r : ℕ) a := by
        intro a b hab
        obtain ⟨d₀, _, hd₀⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hab
        refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
        have hba : (b : V₁) = (a : V₁) + (π ^ (r : ℕ)) • (d₀ : V₁) :=
          eq_add_of_sub_eq' (congrArg (fun x : N₁ ↦ (x : V₁)) hd₀).symm
        have hz_eq : ((πK ^ (r : ℕ))⁻¹) • (v₁ + (b : V₁)) =
            ιW d₀ + ((πK ^ (r : ℕ))⁻¹) • (v₁ + (a : V₁)) := by
          rw [hba, ← add_assoc v₁ (a : V₁), smul_add,
            ← algebraMap_smul K₀ (π ^ (r : ℕ)) (d₀ : V₁), map_pow,
            inv_smul_smul₀ (pow_ne_zero _ hπK_ne), add_comm]
          rfl
        rw [hz_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨d₀.1, d₀.2, rfl⟩)
          (Submodule.mem_sup_right (Submodule.subset_span rfl))
      have hsub12 : u₁ - u₂ ∈ π ^ (r : ℕ) • (⊤ : Submodule R₀ N₁) :=
        (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨w, Submodule.mem_top, hw⟩
      exact le_antisymm (hsymm u₂ u₁ hsub12)
        (hsymm u₁ u₂ (by rw [← neg_sub]
                         exact Submodule.neg_mem _ hsub12))
  let Φ : (Σ r : Fin (k + 1), N₁ ⧸ (π ^ (r : ℕ) • (⊤ : Submodule R₀ N₁))) →
      splitDVRFiber R₀ ℓ v₁ N₁ := fun p ↦ liftQ p.1 p.2
  have hΦ_bij : Function.Bijective Φ := ⟨fun ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ h ↦ by
    obtain ⟨u₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨u₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    have hL : mkSplitDVRLattice ℓ v₁ N₁ π (r₁ : ℕ) u₁ =
        mkSplitDVRLattice ℓ v₁ N₁ π (r₂ : ℕ) u₂ := congrArg Subtype.val h
    have hideal : Ideal.span ({π ^ (k - (r₁ : ℕ))} : Set R₀) =
        Ideal.span {π ^ (k - (r₂ : ℕ))} := by
      ext r₀
      simp only [← SetLike.mem_coe, ← himg_ideal r₁ u₁, ← himg_ideal r₂ u₂, hL]
    have hkr := span_pow_eq_imp_eq hπ_ne hπ.not_isUnit hideal
    have hr_eq : r₁ = r₂ := Fin.ext (by
      have := Nat.lt_succ_iff.mp r₁.2
      have := Nat.lt_succ_iff.mp r₂.2
      omega)
    subst hr_eq
    refine Sigma.ext rfl (heq_of_eq ((Submodule.Quotient.eq _).mpr ?_))
    obtain ⟨y₁, hy₁, y₂, hy₂, hy_eq⟩ := Submodule.mem_sup.mp
      (hL ▸ Submodule.mem_sup_right (Submodule.subset_span rfl) :
        ((πK ^ (r₁ : ℕ))⁻¹) • (v₁ + (u₁ : V₁)) ∈ mkSplitDVRLattice ℓ v₁ N₁ π (r₁ : ℕ) u₂)
    obtain ⟨w₁, hw₁, rfl⟩ := Submodule.mem_map.mp hy₁
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    have hℓ_eq := congrArg ℓ hy_eq
    rw [map_add, show ℓ (ιW w₁) = 0 from w₁.2, zero_add, ← algebraMap_smul K₀ c,
      ℓ.map_smul, hℓ_gen r₁ u₂, hℓ_gen r₁ u₁, smul_eq_mul, ← map_mul] at hℓ_eq
    have hc1 : c = 1 := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hπ_ne) hu_t.ne_zero)
      (hinj hℓ_eq |>.trans (one_mul _).symm)
    rw [hc1, one_smul] at hy_eq
    have hdiff : ((πK ^ (r₁ : ℕ))⁻¹) • ((u₁ : V₁) - (u₂ : V₁)) = ιW w₁ := by
      rw [eq_sub_of_add_eq hy_eq, ← smul_sub]
      congr 1
      abel
    have hmul := congrArg (fun x : V₁ ↦ (π ^ (r₁ : ℕ)) • x) hdiff
    rw [← algebraMap_smul K₀ (π ^ (r₁ : ℕ)), map_pow,
      smul_inv_smul₀ (pow_ne_zero _ hπK_ne)] at hmul
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨⟨w₁, hw₁⟩, Submodule.mem_top, by ext
                                        exact hmul.symm⟩, fun ⟨A₁, hv₁, hℓA, hcomap⟩ ↦ by
    let J : Ideal R₀ :=
      { carrier := {r₀ : R₀ | ∃ x ∈ A₁, ℓ x = algebraMap R₀ K₀ r₀},
        zero_mem' := ⟨0, A₁.zero_mem, by rw [map_zero, map_zero]⟩,
        add_mem' := fun ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ ↦
          ⟨x₁ + x₂, A₁.add_mem hx₁ hx₂, by rw [map_add, h₁, h₂, map_add]⟩,
        smul_mem' := fun c _ ⟨x, hx, h⟩ ↦ ⟨c • x, A₁.smul_mem c hx, by
            rw [← algebraMap_smul K₀ c, ℓ.map_smul, h, smul_eq_mul, smul_eq_mul, map_mul]⟩ }
    obtain ⟨m, hm, hJ_eq⟩ := ideal_eq_span_pow_of_pow_mul_unit_mem hπ_max hu_t k J ⟨v₁, hv₁, hℓv₁⟩
    let r : Fin (k + 1) := ⟨k - m, by omega⟩
    have hkr : k - (r : ℕ) = m := by
      dsimp only [r]
      omega
    obtain ⟨z₀, hz₀A, hz₀ℓ⟩ : π ^ (k - (r : ℕ)) * u_t ∈ J := by
      rw [hkr, hJ_eq]
      exact Ideal.mem_span_singleton.mpr ⟨u_t, rfl⟩
    have hu_ker : (π ^ (r : ℕ)) • z₀ - v₁ ∈ LinearMap.ker ℓ := by
      rw [LinearMap.mem_ker, map_sub, ← algebraMap_smul K₀ (π ^ (r : ℕ)), ℓ.map_smul, hz₀ℓ, hℓv₁,
        smul_eq_mul, ← map_mul, ← mul_assoc, ← pow_add,
        show (r : ℕ) + (k - (r : ℕ)) = k by dsimp only [r]
                                            omega, sub_self]
    have hu_N₁ : (⟨(π ^ (r : ℕ)) • z₀ - v₁, hu_ker⟩ : LinearMap.ker ℓ) ∈ N₁ := by
      rw [← hcomap, Submodule.mem_comap]
      exact A₁.sub_mem (A₁.smul_mem _ hz₀A) hv₁
    let u : N₁ := ⟨⟨(π ^ (r : ℕ)) • z₀ - v₁, hu_ker⟩, hu_N₁⟩
    have hz₀_eq : z₀ = ((πK ^ (r : ℕ))⁻¹) • (v₁ + (u : V₁)) := by
      rw [show v₁ + (u : V₁) = (π ^ (r : ℕ)) • z₀ by
          change v₁ + ((π ^ (r : ℕ)) • z₀ - v₁) = _
          abel,
        ← algebraMap_smul K₀ (π ^ (r : ℕ)), map_pow, inv_smul_smul₀ (pow_ne_zero _ hπK_ne)]
    refine ⟨⟨r, Submodule.Quotient.mk u⟩, Subtype.ext (le_antisymm ?_ fun x hx ↦ ?_)⟩
    · refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr (hz₀_eq ▸ hz₀A))
      rintro _ ⟨w₀, hw₀, rfl⟩
      exact (hcomap ▸ hw₀ : w₀ ∈ A₁.comap ιW)
    · obtain ⟨r₀, hr₀⟩ := hℓA x hx
      have hr₀J : r₀ ∈ Ideal.span {π ^ (k - (r : ℕ))} := hkr.symm ▸ hJ_eq ▸ ⟨x, hx, hr₀.symm⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr₀J
      obtain ⟨ut, rfl⟩ := hu_t
      set a : R₀ := c * ↑ut⁻¹
      have hx_ker : x - a • z₀ ∈ LinearMap.ker ℓ := by
        rw [LinearMap.mem_ker, map_sub, ← hr₀, ← algebraMap_smul K₀ a, ℓ.map_smul, hz₀ℓ,
          smul_eq_mul, ← map_mul, show π ^ (k - (r : ℕ)) * c = a * (π ^ (k - (r : ℕ)) * ↑ut) by
            dsimp only [a]
            calc π ^ (k - (r : ℕ)) * c
                = π ^ (k - (r : ℕ)) * c * ((ut : R₀) * ↑ut⁻¹) := by rw [Units.mul_inv, mul_one]
              _ = (c * ↑ut⁻¹) * (π ^ (k - (r : ℕ)) * ↑ut) := by ring, sub_self]
      have hx_N₁ : (⟨x - a • z₀, hx_ker⟩ : LinearMap.ker ℓ) ∈ N₁ := by
        rw [← hcomap, Submodule.mem_comap]
        exact A₁.sub_mem hx (A₁.smul_mem a hz₀A)
      rw [show x = ιW ⟨x - a • z₀, hx_ker⟩ + a • z₀ by change x = (x - a • z₀) + a • z₀
                                                       abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, hx_N₁, rfl⟩)
        (Submodule.mem_sup_right (Submodule.smul_mem _ a (hz₀_eq ▸ Submodule.subset_span rfl)))⟩
  have : ∀ a : Fin (k + 1), Finite (N₁ ⧸ (π ^ (a : ℕ) • (⊤ : Submodule R₀ N₁))) := fun a ↦
    Nat.finite_of_card_ne_zero <| by
      rw [natCard_quotient_smul_free bN hπ_ne (a : ℕ)]
      exact pow_ne_zero _ Nat.card_pos.ne'
  rw [Nat.card_congr (Equiv.ofBijective Φ hΦ_bij).symm, Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simpa [Fintype.card_fin] using natCard_quotient_smul_free bN hπ_ne (r : ℕ)
end SplitDVRFiberCount

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.QuasiDualGenus
