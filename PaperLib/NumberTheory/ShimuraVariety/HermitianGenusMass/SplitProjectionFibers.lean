/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.GenusFiberGlue

import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Split Orthogonal-Projection Lattice Fibers and Norm-`t` Genus Realization

Let $E / F$ be a quadratic extension ($[E : F] = 2$, $\sigma \ne 1$) of number fields unramified at
all dyadic primes of $F$, and let $(V, H)$ be a Hermitian space of dimension $n \ge 2$ over
$(E / F, \sigma)$ (`PaperLib.UnitaryShimura.CMHermitianSpace`). Building on `GenusFiberGlue`,
following R. Jacobowitz (*Amer. J. Math.* **84** (1962), 441–465), G. Shimura (*Euler Products and
Eisenstein Series*, CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ.
Math. Inst. Hautes Études Sci.* **93** (2001), 149–196), this module proves under standard Lean
axioms (`0` megatheorems):

1. **Split local orthogonal-projection lattice operator and exact fiber count**:
   `localSplitProj`, `localSplitProj_equivariant`, `localSplitProj_properties`,
   `SplitLocalFiber`, `mem_splitLocalFiber_iff`, and `natCard_splitLocalFiber_eq`.
2. **Odd-inert support shift and global norm-`t` genus lattice realization**:
   `tPrime_unramified_odd_notMem_T`, `oddInertPrimes`, `mem_oddInertPrimes_iff`,
   `orthInertSet`, `mem_orthInertSet_iff`, `orthInertSet_props`, and
   `exists_inSameCMHermitianGenus_mem_of_quadFForm_eq`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus
  LocalFiberCounts InertLatticeProjection InertFiberCounts InertCongruenceCounts
  SplitCongruenceCounts LocalCongruenceCounts UnitLatticeSplitting SemilocalFiberLattices
  LocalWittTransporters SplitFiberLattices GenusFiberGlue
open scoped AdicCompletionExtension Matrix NumberField Pointwise TensorProduct ValuativeRel
  WithZero nonZeroDivisors AdicLatticeGluing GenusInvariance AdicHermitianGenus HermitianWittHasse
  LevelGenusMass QuasiSelfDual QuasiDualGenus LocalFiberCounts InertLatticeProjection
  InertFiberCounts InertCongruenceCounts SplitCongruenceCounts LocalCongruenceCounts
  UnitLatticeSplitting SemilocalFiberLattices LocalWittTransporters SplitFiberLattices
  GenusFiberGlue

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.SplitProjectionFibers
section SplitFullAndTransitivity

/-- Fullness of an `𝓞 E`-stable `R_𝔭`-submodule `Λ` in `F_𝔭 ⊗[F] U` is equivalent to fullness of
its two isotropic factors `(Λ ∩ U₁, Λ ∩ U₂)`. -/
theorem splitFull_of_full_local {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭)
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] U)}
    (hOE : ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] U), z ∈ Λ →
      (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) z ∈ Λ) :
    let K₀ := 𝔭.adicCompletion F
    let R₀ := 𝔭.adicCompletionIntegers F
    let U₁ := LinearMap.range (splitProjFst hσ U hsplit)
    let U₂ := LinearMap.range (splitProjSnd hσ U hsplit)
    (Submodule.span K₀ (Λ : Set (K₀ ⊗[F] U)) = ⊤ ∧ Module.Finite R₀ Λ) ↔
      (IsFullLocal K₀ (Λ.comap (U₁.subtype.restrictScalars R₀)) ∧
        IsFullLocal K₀ (Λ.comap (U₂.subtype.restrictScalars R₀))) := by
  intro K₀ R₀ U₁ U₂
  let P₁ := splitProjFst hσ U hsplit
  let P₂ := splitProjSnd hσ U hsplit
  obtain ⟨hp_sum, _, _, _⟩ := splitProj_algebra_props (U := U) hσ hsplit
  obtain ⟨hΛ_dec, _⟩ := splitProj_lattice_props (U := U) hσ hsplit
  obtain ⟨hPΛ, hΛ_sup⟩ := hΛ_dec Λ hOE
  let A₁ := Λ.comap (U₁.subtype.restrictScalars R₀)
  let A₂ := Λ.comap (U₂.subtype.restrictScalars R₀)
  constructor
  · rintro ⟨hsp, hfin⟩
    have : Module.Finite R₀ Λ := hfin
    have hsp_i : ∀ (P : (K₀ ⊗[F] U) →ₗ[K₀] (K₀ ⊗[F] U)), (∀ z ∈ Λ, P z ∈ Λ) →
        Submodule.span K₀ ((Λ.comap ((LinearMap.range P).subtype.restrictScalars R₀)) :
          Set (LinearMap.range P)) = ⊤ := fun P hp_in ↦ by
      rw [Submodule.eq_top_iff']
      rintro ⟨_, z, rfl⟩
      have hz : z ∈ Submodule.span K₀ (Λ : Set (K₀ ⊗[F] U)) := hsp ▸ Submodule.mem_top
      have hmap : ∀ w ∈ Submodule.span K₀ (Λ : Set (K₀ ⊗[F] U)),
          (⟨P w, ⟨w, rfl⟩⟩ : LinearMap.range P) ∈
            Submodule.span K₀ ((Λ.comap ((LinearMap.range P).subtype.restrictScalars R₀)) :
              Set (LinearMap.range P)) := fun w hw ↦ by
        induction hw using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span (hp_in x hx)
        | zero =>
          have h0 : (⟨P 0, ⟨0, rfl⟩⟩ : LinearMap.range P) = 0 := Subtype.ext (map_zero P)
          rw [h0]
          exact Submodule.zero_mem _
        | add a b _ _ iha ihb =>
          have hadd : (⟨P (a + b), ⟨a + b, rfl⟩⟩ : LinearMap.range P) =
              ⟨P a, ⟨a, rfl⟩⟩ + ⟨P b, ⟨b, rfl⟩⟩ := Subtype.ext (map_add P a b)
          rw [hadd]
          exact Submodule.add_mem _ iha ihb
        | smul c a _ iha =>
          have hsm : (⟨P (c • a), ⟨c • a, rfl⟩⟩ : LinearMap.range P) = c • ⟨P a, ⟨a, rfl⟩⟩ :=
            Subtype.ext (P.map_smul c a)
          rw [hsm]
          exact Submodule.smul_mem _ c iha
      exact hmap z hz
    have hfin_i : ∀ (U₀ : Submodule K₀ (K₀ ⊗[F] U)),
        Module.Finite R₀ (Λ.comap (U₀.subtype.restrictScalars R₀)) := fun U₀ ↦ by
      have : IsPrincipalIdealRing R₀ := inferInstance
      have : IsNoetherianRing R₀ := inferInstance
      have : IsNoetherian R₀ ↥Λ := inferInstance
      let inc : ↥(Λ.comap (U₀.subtype.restrictScalars R₀)) →ₗ[R₀] ↥Λ :=
        { toFun := fun u ↦ ⟨u.1.1, u.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact Module.Finite.of_injective inc fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg (fun x : ↥Λ ↦ x.1) h))
    exact ⟨⟨hsp_i P₁ fun z hz ↦ (hPΛ z hz).1, hfin_i U₁⟩,
      ⟨hsp_i P₂ fun z hz ↦ (hPΛ z hz).2, hfin_i U₂⟩⟩
  · rintro ⟨⟨hsp₁, hfin₁⟩, ⟨hsp₂, hfin₂⟩⟩
    have hsp : Submodule.span K₀ (Λ : Set (K₀ ⊗[F] U)) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro z
      rw [← hp_sum z]
      have hm₁ : (⟨P₁ z, ⟨z, rfl⟩⟩ : U₁) ∈ Submodule.span K₀ (A₁ : Set U₁) :=
        hsp₁ ▸ Submodule.mem_top
      have hm₂ : (⟨P₂ z, ⟨z, rfl⟩⟩ : U₂) ∈ Submodule.span K₀ (A₂ : Set U₂) :=
        hsp₂ ▸ Submodule.mem_top
      have hin₁ : ∀ u₁ ∈ Submodule.span K₀ (A₁ : Set U₁),
          u₁.1 ∈ Submodule.span K₀ (Λ : Set (K₀ ⊗[F] U)) := fun u₁ hu₁ ↦ by
        induction hu₁ using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span hx
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
        | smul c _ _ ih => exact Submodule.smul_mem _ c ih
      have hin₂ : ∀ u₂ ∈ Submodule.span K₀ (A₂ : Set U₂),
          u₂.1 ∈ Submodule.span K₀ (Λ : Set (K₀ ⊗[F] U)) := fun u₂ hu₂ ↦ by
        induction hu₂ using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span hx
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
        | smul c _ _ ih => exact Submodule.smul_mem _ c ih
      exact Submodule.add_mem _ (hin₁ _ hm₁) (hin₂ _ hm₂)
    have hfin : Module.Finite R₀ Λ := by
      obtain ⟨m₁, g₁, hg₁⟩ := @Module.Finite.exists_fin R₀ ↥A₁ _ _ _ hfin₁
      obtain ⟨m₂, g₂, hg₂⟩ := @Module.Finite.exists_fin R₀ ↥A₂ _ _ _ hfin₂
      let gen : Fin m₁ ⊕ Fin m₂ → K₀ ⊗[F] U :=
        Sum.elim (fun i ↦ (g₁ i).1.1) (fun j ↦ (g₂ j).1.1)
      have hΛ_eq_sp : Λ = Submodule.span R₀ (Set.range gen) := by
        refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.mpr ?_)
        · rw [hΛ_sup] at hw
          obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hw
          obtain ⟨u₁, hu₁, rfl⟩ := Submodule.mem_map.mp hx₁
          obtain ⟨u₂, hu₂, rfl⟩ := Submodule.mem_map.mp hx₂
          obtain ⟨c₁, hc₁⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
            (hg₁ ▸ Submodule.mem_top : (⟨u₁, hu₁⟩ : A₁) ∈ _)
          obtain ⟨c₂, hc₂⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
            (hg₂ ▸ Submodule.mem_top : (⟨u₂, hu₂⟩ : A₂) ∈ _)
          have hu₁_eq : ∑ i ∈ c₁.support, c₁ i • (g₁ i).1.1 = u₁.1 := by
            simpa only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
              congrArg (fun a : A₁ ↦ a.1.1) hc₁
          have hu₂_eq : ∑ j ∈ c₂.support, c₂ j • (g₂ j).1.1 = u₂.1 := by
            simpa only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
              congrArg (fun a : A₂ ↦ a.1.1) hc₂
          change u₁.1 + u₂.1 ∈ Submodule.span R₀ (Set.range gen)
          rw [← hu₁_eq, ← hu₂_eq]
          exact Submodule.add_mem _
            (Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ (c₁ i) (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
            (Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ (c₂ j) (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
        · rintro _ ⟨i | j, rfl⟩
          · exact (g₁ i).2
          · exact (g₂ j).2
      rw [hΛ_eq_sp]
      exact Module.Finite.span_of_finite R₀ (Set.finite_range gen)
    exact ⟨hsp, hfin⟩

/-- Paired linear equivalences `(α₁, α₂)` transporting one `K₀`-basis `bK₁` to `bK₂` while
preserving a right-nondegenerate bilinear pairing `B`. -/
theorem exists_split_pair_equiv {K₀ U₁ U₂ : Type*} [Field K₀]
    [AddCommGroup U₁] [Module K₀ U₁]
    [AddCommGroup U₂] [Module K₀ U₂] [FiniteDimensional K₀ U₂]
    (B : U₁ →ₗ[K₀] U₂ →ₗ[K₀] K₀)
    (hB_right : ∀ x₂ : U₂, (∀ x₁ : U₁, B x₁ x₂ = 0) → x₂ = 0)
    {m : ℕ} (hdim₂ : Module.finrank K₀ U₂ = m)
    (bK₁ bK₂ : Module.Basis (Fin m) K₀ U₁) :
    ∃ (α₁ : U₁ ≃ₗ[K₀] U₁) (α₂ : U₂ ≃ₗ[K₀] U₂),
      (∀ i : Fin m, α₁ (bK₁ i) = bK₂ i) ∧
      (∀ (i : Fin m) (x₂ : U₂), B (bK₂ i) (α₂ x₂) = B (bK₁ i) x₂) ∧
      (∀ (x₁ : U₁) (x₂ : U₂), B (α₁ x₁) (α₂ x₂) = B x₁ x₂) := by
  let α₁ : U₁ ≃ₗ[K₀] U₁ := bK₁.equiv bK₂ (Equiv.refl (Fin m))
  let ev₁ := evalBEquiv B hB_right hdim₂ bK₁
  let ev₂ := evalBEquiv B hB_right hdim₂ bK₂
  let α₂ : U₂ ≃ₗ[K₀] U₂ := ev₁.trans ev₂.symm
  have hα₁_b : ∀ i : Fin m, α₁ (bK₁ i) = bK₂ i := fun i ↦ by
    rw [bK₁.equiv_apply i bK₂ (Equiv.refl _), Equiv.refl_apply]
  have hα₂_b : ∀ (i : Fin m) (x₂ : U₂), B (bK₂ i) (α₂ x₂) = B (bK₁ i) x₂ := fun i x₂ ↦ by
    rw [← evalBEquiv_apply B hB_right hdim₂ bK₂ (α₂ x₂) i,
      show α₂ x₂ = ev₂.symm (ev₁ x₂) from rfl, ev₂.apply_symm_apply, evalBEquiv_apply]
  have hB_inv : ∀ (x₁ : U₁) (x₂ : U₂), B (α₁ x₁) (α₂ x₂) = B x₁ x₂ := fun x₁ x₂ ↦ by
    conv_lhs => rw [← bK₁.sum_repr x₁]
    conv_rhs => rw [← bK₁.sum_repr x₁]
    rw [map_sum α₁, map_sum B, map_sum B, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [α₁.map_smul, B.map_smul, B.map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      hα₁_b i, hα₂_b i x₂]
  exact ⟨α₁, α₂, hα₁_b, hα₂_b, hB_inv⟩

/-- Split-place isotropic decomposition of a locally self-dual full `𝓞 E`-lattice `N` as
`A ⊕ splitDualR A`. -/
theorem split_selfDual_eq_sup {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [FiniteDimensional E U] [Module F U] [IsScalarTower F E U]
    [Module (𝓞 E) U] [IsScalarTower (𝓞 E) E U]
    (HU : CMHermitianSpace F E σ U) {N : Submodule (𝓞 E) U} (hN : IsFullOELattice (E := E) N)
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hsd : adicBaseLattice F 𝔭 (cmHermitianDual HU N) = adicBaseLattice F 𝔭 N)
    (hsplit : IsSplitPrime F E 𝔭) :
    let R₀ := 𝔭.adicCompletionIntegers F
    let U₁ := LinearMap.range (splitProjFst hσ U hsplit)
    let U₂ := LinearMap.range (splitProjSnd hσ U hsplit)
    let A := (adicBaseLattice F 𝔭 N).comap (U₁.subtype.restrictScalars R₀)
    adicBaseLattice F 𝔭 N = A.map (U₁.subtype.restrictScalars R₀) ⊔
      (splitDualR (splitB hσ HU hsplit) A).map (U₂.subtype.restrictScalars R₀) := by
  intro R₀ U₁ U₂ A
  obtain ⟨hΛ_dec, hA_sup⟩ := splitProj_lattice_props (U := U) hσ hsplit
  obtain ⟨_, _, hdual_sup⟩ := split_pairing_rank_dual_props hσ HU hsplit
  obtain ⟨_, hsup⟩ := hΛ_dec (adicBaseLattice F 𝔭 N)
    (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 N r hz)
  have hd : localHermitianDual HU 𝔭 (adicBaseLattice F 𝔭 N) = adicBaseLattice F 𝔭 N := by
    rw [← adicBaseLattice_cmHermitianDual_eq HU hN 𝔭, hsd]
  conv_lhs at hd => rw [hsup]
  rw [hdual_sup] at hd
  have hc₂ := congrArg (fun M : Submodule R₀ (𝔭.adicCompletion F ⊗[F] U) ↦
    M.comap (U₂.subtype.restrictScalars R₀)) hd
  rw [(hA_sup _ _).2.2] at hc₂
  rw [← hc₂] at hsup
  exact hsup

/-- **Split Local Unitary Transitivity on Self-Dual Lattices**: at any split unramified prime `𝔭`,
any two full locally self-dual `𝓞 E`-lattices `N₁, N₂` in a Hermitian space `(U, HU)` are locally
isometric (`Nonempty (AdicTransporter HU N₁ N₂ 𝔭)`). -/
theorem exists_split_localAdicUnitary_of_selfDual
    {F E U : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [FiniteDimensional E U] [Module F U] [IsScalarTower F E U]
    [Module (𝓞 E) U] [IsScalarTower (𝓞 E) E U]
    (HU : CMHermitianSpace F E σ U) {m : ℕ} (hm : Module.finrank E U = m)
    {N₁ N₂ : Submodule (𝓞 E) U} (hN₁_full : IsFullOELattice (E := E) N₁)
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hN₁_sd : adicBaseLattice F 𝔭 (cmHermitianDual HU N₁) = adicBaseLattice F 𝔭 N₁)
    (hN₂_full : IsFullOELattice (E := E) N₂)
    (hN₂_sd : adicBaseLattice F 𝔭 (cmHermitianDual HU N₂) = adicBaseLattice F 𝔭 N₂)
    (hsplit : IsSplitPrime F E 𝔭) :
    Nonempty (AdicTransporter HU N₁ N₂ 𝔭) := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let P₁ := splitProjFst hσ U hsplit
  let P₂ := splitProjSnd hσ U hsplit
  let U₁ := LinearMap.range P₁
  let U₂ := LinearMap.range P₂
  let B := splitB hσ HU hsplit
  have : FiniteDimensional F E := Module.finite_of_finrank_pos
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]
        omega)
  have : FiniteDimensional F U := FiniteDimensional.trans F E U
  have : FiniteDimensional K₀ U₂ := Submodule.finiteDimensional_of_le (le_top : U₂ ≤ ⊤)
  obtain ⟨hp_sum, hp_idem, _, _⟩ := splitProj_algebra_props (U := U) hσ hsplit
  obtain ⟨hΛ_dec, hA_sup⟩ := splitProj_lattice_props (U := U) hσ hsplit
  obtain ⟨_, _, _, _, hB_right⟩ := split_pairing_form_props hσ HU hsplit
  obtain ⟨hdim₁_U, hdim₂_U, _⟩ := split_pairing_rank_dual_props hσ HU hsplit
  have hdim₁ : Module.finrank K₀ U₁ = m := hdim₁_U.trans hm
  have hdim₂ : Module.finrank K₀ U₂ = m := hdim₂_U.trans hm
  let A₁ := (adicBaseLattice F 𝔭 N₁).comap (U₁.subtype.restrictScalars R₀)
  let A₂ := (adicBaseLattice F 𝔭 N₂).comap (U₁.subtype.restrictScalars R₀)
  have hA₁_full : IsFullLocal K₀ A₁ :=
    ((splitFull_of_full_local hσ hsplit (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 N₁ r hz)).mp
      (adicBaseLattice_span_and_finite 𝔭 hN₁_full)).1
  have hA₂_full : IsFullLocal K₀ A₂ :=
    ((splitFull_of_full_local hσ hsplit (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 N₂ r hz)).mp
      (adicBaseLattice_span_and_finite 𝔭 hN₂_full)).1
  obtain ⟨b₁, bK₁, _, hbK₁, _, _, _⟩ :=
    splitDual_basis_and_bidual B hB_right hdim₁ hdim₂ hA₁_full
  obtain ⟨b₂, bK₂, _, hbK₂, _, _, _⟩ :=
    splitDual_basis_and_bidual B hB_right hdim₁ hdim₂ hA₂_full
  obtain ⟨α₁, α₂, hα₁_bK, _, hB_inv⟩ := exists_split_pair_equiv B hB_right hdim₂ bK₁ bK₂
  have hα₁_map : ∀ {C D : Submodule R₀ U₁} (bC : Module.Basis (Fin m) R₀ C)
      (bD : Module.Basis (Fin m) R₀ D) (f : U₁ ≃ₗ[K₀] U₁),
      (∀ i, f (bC i).1 = (bD i).1) → ∀ x ∈ C, f x ∈ D := fun bC bD f hf x hx ↦ by
    have hrepr : ∑ i : Fin m, (bC.repr ⟨x, hx⟩ i • bC i).1 = x := by
      simpa only [Submodule.coe_sum] using congrArg Subtype.val (bC.sum_repr ⟨x, hx⟩)
    rw [← hrepr, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K₀, f.map_smul, hf i, algebraMap_smul K₀]
    exact Submodule.smul_mem _ _ (bD i).2
  have hα₁_b : ∀ i : Fin m, α₁ (b₁ i).1 = (b₂ i).1 := fun i ↦ by
    rw [← hbK₁ i, ← hbK₂ i]
    exact hα₁_bK i
  have hα₁_iff : ∀ x₁ : U₁, α₁ x₁ ∈ A₂ ↔ x₁ ∈ A₁ := fun x₁ ↦
    ⟨fun hx ↦ by
      have := hα₁_map b₂ b₁ α₁.symm (fun i ↦ α₁.symm_apply_eq.mpr (hα₁_b i).symm) (α₁ x₁) hx
      rwa [α₁.symm_apply_apply] at this, hα₁_map b₁ b₂ α₁ hα₁_b x₁⟩
  have hα₂_iff : ∀ x₂ : U₂, α₂ x₂ ∈ splitDualR B A₂ ↔ x₂ ∈ splitDualR B A₁ := fun x₂ ↦
    ⟨fun hx x₁ hx₁ ↦ by
      rw [← hB_inv x₁ x₂]
      exact hx (α₁ x₁) ((hα₁_iff x₁).mpr hx₁),
      fun hx y₁ hy₁ ↦ by
        have hy : α₁.symm y₁ ∈ A₁ := (hα₁_iff (α₁.symm y₁)).mp (by rwa [α₁.apply_symm_apply])
        simpa only [← hB_inv (α₁.symm y₁) x₂, α₁.apply_symm_apply] using hx (α₁.symm y₁) hy⟩
  have hP_sub : ∀ (u₁ : U₁) (u₂ : U₂),
      P₁ (u₁.1 + u₂.1) = u₁.1 ∧ P₂ (u₁.1 + u₂.1) = u₂.1 := fun ⟨_, z₁, rfl⟩ ⟨_, z₂, rfl⟩ ↦
    ⟨by rw [map_add, (hp_idem z₁).1, (hp_idem z₂).2.2.1, add_zero],
      by rw [map_add, (hp_idem z₁).2.2.2, (hp_idem z₂).2.1, zero_add]⟩
  let g : localAdicUnitary HU 𝔭 := ⟨idemSumEquiv P₁ P₂ hp_sum hp_idem α₁ α₂,
    idemSumEquiv_mem_localAdicUnitary hσ HU hsplit hp_sum hp_idem α₁ α₂ hB_inv⟩
  refine ⟨⟨g, fun z ↦ ?_⟩⟩
  have hmem_sup : ∀ (C₁ : Submodule R₀ U₁) (C₂ : Submodule R₀ U₂) (w : K₀ ⊗[F] U),
      w ∈ C₁.map (U₁.subtype.restrictScalars R₀) ⊔ C₂.map (U₂.subtype.restrictScalars R₀) ↔
        (⟨P₁ w, ⟨w, rfl⟩⟩ : U₁) ∈ C₁ ∧ (⟨P₂ w, ⟨w, rfl⟩⟩ : U₂) ∈ C₂ := fun C₁ C₂ w ↦ by
    refine ⟨fun hw ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
    · have hm1 : (⟨P₁ w, ⟨w, rfl⟩⟩ : U₁) ∈
          (C₁.map (U₁.subtype.restrictScalars R₀) ⊔
            C₂.map (U₂.subtype.restrictScalars R₀)).comap (U₁.subtype.restrictScalars R₀) :=
        (hΛ_dec _ (hA_sup C₁ C₂).1).1 w hw |>.1
      have hm2 : (⟨P₂ w, ⟨w, rfl⟩⟩ : U₂) ∈
          (C₁.map (U₁.subtype.restrictScalars R₀) ⊔
            C₂.map (U₂.subtype.restrictScalars R₀)).comap (U₂.subtype.restrictScalars R₀) :=
        (hΛ_dec _ (hA_sup C₁ C₂).1).1 w hw |>.2
      rw [(hA_sup C₁ C₂).2.1] at hm1
      rw [(hA_sup C₁ C₂).2.2] at hm2
      exact ⟨hm1, hm2⟩
    · rw [← hp_sum w]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, h₁, rfl⟩)
        (Submodule.mem_sup_right ⟨_, h₂, rfl⟩)
  rw [split_selfDual_eq_sup hσ HU hN₂_full hN₂_sd hsplit,
    split_selfDual_eq_sup hσ HU hN₁_full hN₁_sd hsplit, hmem_sup, hmem_sup]
  dsimp only [g]
  rw [idemSumEquiv_apply]
  obtain ⟨h1, h2⟩ := hP_sub (α₁ ⟨P₁ z, ⟨z, rfl⟩⟩) (α₂ ⟨P₂ z, ⟨z, rfl⟩⟩)
  have s1 : (⟨P₁ ((α₁ ⟨P₁ z, ⟨z, rfl⟩⟩).1 + (α₂ ⟨P₂ z, ⟨z, rfl⟩⟩).1), ⟨_, rfl⟩⟩ : U₁) =
      α₁ ⟨P₁ z, ⟨z, rfl⟩⟩ := Subtype.ext h1
  have s2 : (⟨P₂ ((α₁ ⟨P₁ z, ⟨z, rfl⟩⟩).1 + (α₂ ⟨P₂ z, ⟨z, rfl⟩⟩).1), ⟨_, rfl⟩⟩ : U₂) =
      α₂ ⟨P₂ z, ⟨z, rfl⟩⟩ := Subtype.ext h2
  rw [s1, s2]
  exact and_congr (hα₁_iff _) (hα₂_iff _)

end SplitFullAndTransitivity

/-! ### 2. Split Local Norm-`t` Vector Realization -/

section SplitNormRealization

/-- Dual basis extension for a nondegenerate pairing `B` starting from `B u₁ u₂ = t₀ ≠ 0`. -/
theorem exists_split_vec_basis {K₀ U₁ U₂ : Type*} [Field K₀]
    [AddCommGroup U₁] [Module K₀ U₁] [FiniteDimensional K₀ U₁]
    [AddCommGroup U₂] [Module K₀ U₂]
    (B : U₁ →ₗ[K₀] U₂ →ₗ[K₀] K₀) {n : ℕ} (hn1 : 1 ≤ n) (hdim₁ : Module.finrank K₀ U₁ = n)
    (v₁ : U₁) (v₂ : U₂) {tK : K₀} (htK_ne : tK ≠ 0) (hBv : B v₁ v₂ = tK) :
    ∃ bK₁' : Module.Basis (Fin n) K₀ U₁,
      bK₁' ⟨0, hn1⟩ = v₁ ∧ ∀ i : Fin n, (i : ℕ) ≠ 0 → B (bK₁' i) v₂ = 0 := by
  let ℓ₀ : U₁ →ₗ[K₀] K₀ :=
    { toFun := fun x₁ ↦ B x₁ v₂
      map_add' := fun a b ↦ by
        change B (a + b) v₂ = B a v₂ + B b v₂
        rw [map_add B, LinearMap.add_apply]
      map_smul' := fun c a ↦ by
        change B (c • a) v₂ = c • B a v₂
        rw [B.map_smul, LinearMap.smul_apply] }
  have hℓ₀_surj : Function.Surjective ℓ₀ := fun c ↦
    ⟨(c * tK⁻¹) • v₁, by
      change B ((c * tK⁻¹) • v₁) v₂ = c
      rw [B.map_smul, LinearMap.smul_apply,
      hBv, smul_eq_mul, mul_assoc, inv_mul_cancel₀ htK_ne, mul_one]⟩
  have hdim_ker : Module.finrank K₀ (LinearMap.ker ℓ₀) = n - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ℓ₀
    have hr1 : Module.finrank K₀ (LinearMap.range ℓ₀) = 1 := by
      rw [LinearMap.range_eq_top.mpr hℓ₀_surj, finrank_top, Module.finrank_self]
    rw [hdim₁, hr1] at h1
    omega
  let bKer : Module.Basis (Fin (n - 1)) K₀ (LinearMap.ker ℓ₀) :=
    (Module.finBasis K₀ (LinearMap.ker ℓ₀)).reindex (finCongr hdim_ker)
  let vec₁ : Fin n → U₁ := fun i ↦
    if h0 : (i : ℕ) = 0 then v₁ else (bKer ⟨(i : ℕ) - 1, by omega⟩).1
  have hli' : LinearIndependent K₀ vec₁ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hℓ0 : ℓ₀ (∑ i : Fin n, c i • vec₁ i) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hℓ0
    let i₀ : Fin n := ⟨0, hn1⟩
    have hsum_ℓ : ∑ i : Fin n, ℓ₀ (c i • vec₁ i) = c i₀ * tK := by
      rw [Finset.sum_eq_single i₀]
      · rw [ℓ₀.map_smul, smul_eq_mul]
        dsimp only [vec₁, i₀]
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        exact congrArg _ hBv
      · intro i _ hi
        have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        rw [ℓ₀.map_smul]
        dsimp only [vec₁]
        rw [dite_eq_right_of_eq_false (eq_false hi0)]
        rw [LinearMap.mem_ker.mp (bKer ⟨(i : ℕ) - 1, by omega⟩).2, smul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_univ i₀))
    have hc0 : c i₀ = 0 := (mul_eq_zero.mp (hsum_ℓ.symm.trans hℓ0)).resolve_right htK_ne
    have hker_sum : ∑ j : Fin (n - 1), c ⟨j.1 + 1, by omega⟩ • bKer j = 0 := Subtype.ext <| by
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      have hsplit_s : ∑ i : Fin n, c i • vec₁ i =
          c i₀ • vec₁ i₀ + ∑ j : Fin (n - 1), c ⟨j.1 + 1, by omega⟩ • (bKer j).1 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        exact Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ c i • vec₁ i)
      rw [hc0, zero_smul, zero_add] at hsplit_s
      simpa only [Submodule.coe_smul_of_tower] using hsplit_s.symm.trans hc
    intro i
    by_cases hi0 : (i : ℕ) = 0
    · exact (show i = i₀ from Fin.ext hi0) ▸ hc0
    · let j : Fin (n - 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hj := Fintype.linearIndependent_iff.mp bKer.linearIndependent _ hker_sum j
      have hij : (⟨j.1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j]
                                                                  omega)
      rwa [hij] at hj
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hcard_eq : Fintype.card (Fin n) = Module.finrank K₀ U₁ := by rw [Fintype.card_fin, hdim₁]
  let bK₁' := basisOfLinearIndependentOfCardEqFinrank hli' hcard_eq
  have hbK₁' : ∀ i : Fin n, bK₁' i = vec₁ i :=
    fun i ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli' hcard_eq) i
  refine ⟨bK₁', ?_, fun i hi0 ↦ ?_⟩
  · rw [hbK₁']
    dsimp only [vec₁]
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
  · rw [hbK₁']
    dsimp only [vec₁]
    rw [dite_eq_right_of_eq_false (eq_false hi0)]
    exact LinearMap.mem_ker.mp (bKer ⟨(i : ℕ) - 1, by omega⟩).2

end SplitNormRealization


/-! ### 1. Split Local Orthogonal-Projection Fibers -/

section SplitLocalFibers

private theorem isFullLocal_of_mem_splitDVRFiber {F V₁ : Type*} [Field F] [NumberField F]
    (𝔭 : HeightOneSpectrum (𝓞 F)) [AddCommGroup V₁] [Module (𝔭.adicCompletion F) V₁]
    [Module (𝔭.adicCompletionIntegers F) V₁]
    [IsScalarTower (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F) V₁]
    (ℓ₀ : V₁ →ₗ[𝔭.adicCompletion F] 𝔭.adicCompletion F) (v₁ : V₁)
    {tK : 𝔭.adicCompletion F} (htK_ne : tK ≠ 0) (hBv : ℓ₀ v₁ = tK)
    {N₁ : Submodule (𝔭.adicCompletionIntegers F) (LinearMap.ker ℓ₀)}
    (hN₁_span : Submodule.span (𝔭.adicCompletion F) (N₁ : Set (LinearMap.ker ℓ₀)) = ⊤)
    {d : ℕ} (bN₁ : Module.Basis (Fin d) (𝔭.adicCompletionIntegers F) N₁)
    {A₁ : Submodule (𝔭.adicCompletionIntegers F) V₁}
    (hfib : A₁ ∈ splitDVRFiber (𝔭.adicCompletionIntegers F) ℓ₀ v₁ N₁) :
    IsFullLocal (𝔭.adicCompletion F) A₁ := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  obtain ⟨hv₁_mem, hℓ_int, hker_eq⟩ := mem_splitDVRFiber_iff.mp hfib
  have hsp : Submodule.span K₀ (A₁ : Set V₁) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x₁
    let c : K₀ := ℓ₀ x₁ * tK⁻¹
    have hu_ker : x₁ - c • v₁ ∈ LinearMap.ker ℓ₀ := by
      rw [LinearMap.mem_ker, map_sub, ℓ₀.map_smul, hBv, smul_eq_mul, mul_assoc,
        inv_mul_cancel₀ htK_ne, mul_one, sub_self]
    have hu_sp : (⟨x₁ - c • v₁, hu_ker⟩ : LinearMap.ker ℓ₀) ∈
        Submodule.span K₀ (N₁ : Set (LinearMap.ker ℓ₀)) := by
      rw [hN₁_span]
      exact Submodule.mem_top
    have hin_A₁ : ∀ u ∈ Submodule.span K₀ (N₁ : Set (LinearMap.ker ℓ₀)),
        u.1 ∈ Submodule.span K₀ (A₁ : Set V₁) := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem y hy =>
        exact Submodule.subset_span (Submodule.mem_comap.mp (hker_eq.symm ▸ hy))
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
      | smul a _ _ ih => exact Submodule.smul_mem _ a ih
    rw [show x₁ = (x₁ - c • v₁) + c • v₁ by abel]
    exact Submodule.add_mem _ (hin_A₁ _ hu_sp)
      (Submodule.smul_mem _ c (Submodule.subset_span hv₁_mem))
  have hinjR : Function.Injective (algebraMap R₀ K₀) := FaithfulSMul.algebraMap_injective R₀ K₀
  let ℓR : ↥A₁ →ₗ[R₀] R₀ :=
    { toFun := fun x ↦ (hℓ_int x.1 x.2).choose
      map_add' := fun a b ↦ hinjR <| by
        rw [map_add, (hℓ_int (a + b).1 (a + b).2).choose_spec,
          (hℓ_int a.1 a.2).choose_spec, (hℓ_int b.1 b.2).choose_spec, Submodule.coe_add, map_add]
      map_smul' := fun r a ↦ hinjR <| by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, (hℓ_int (r • a).1 (r • a).2).choose_spec,
          (hℓ_int a.1 a.2).choose_spec, Submodule.coe_smul_of_tower, ← algebraMap_smul K₀ r,
          ℓ₀.map_smul, smul_eq_mul] }
  obtain ⟨g₀, hg₀⟩ := IsPrincipalIdealRing.principal (LinearMap.range ℓR)
  obtain ⟨a₀, ha₀⟩ : g₀ ∈ LinearMap.range ℓR := by
    rw [hg₀]
    exact Submodule.mem_span_singleton_self g₀
  change (hℓ_int a₀.1 a₀.2).choose = g₀ at ha₀
  have hA₁_le : A₁ ≤ N₁.map ((LinearMap.ker ℓ₀).subtype.restrictScalars R₀) ⊔
      Submodule.span R₀ {a₀.1} := fun x hx ↦ by
    have hmem_sp : ℓR ⟨x, hx⟩ ∈ Submodule.span R₀ {g₀} := by
      rw [← hg₀]
      exact ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem_sp
    have hq' : (hℓ_int x hx).choose = q * g₀ := by
      change q • g₀ = (hℓ_int x hx).choose at hq
      rw [← hq, smul_eq_mul]
    have hker : x - q • a₀.1 ∈ LinearMap.ker ℓ₀ := by
      rw [LinearMap.mem_ker, map_sub, ← algebraMap_smul (𝔭.adicCompletion F) q, ℓ₀.map_smul,
        smul_eq_mul, ← (hℓ_int a₀.1 a₀.2).choose_spec, ha₀, ← (hℓ_int x hx).choose_spec, hq',
        map_mul, sub_self]
    have hmemN₁ : (⟨x - q • a₀.1, hker⟩ : LinearMap.ker ℓ₀) ∈ N₁ := by
      rw [← hker_eq, Submodule.mem_comap]
      exact A₁.sub_mem hx (A₁.smul_mem q a₀.2)
    rw [show x = (x - q • a₀.1) + q • a₀.1 by abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨_, hmemN₁, rfl⟩))
      (Submodule.mem_sup_right (Submodule.smul_mem _ q (Submodule.subset_span rfl)))
  let genA : Option (Fin d) → V₁ := fun o ↦ o.elim a₀.1 (fun i ↦ (bN₁ i).1.1)
  have hA₁_sp_gen : A₁ = Submodule.span R₀ (Set.range genA) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
    · obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp (hA₁_le hx)
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy₁
      obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
      have hu_sum : ∑ i : Fin d, bN₁.repr ⟨u, hu⟩ i • (bN₁ i).1.1 = u.1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg (fun z : N₁ ↦ z.1.1) (bN₁.sum_repr ⟨u, hu⟩)
      change u.1 + q • a₀.1 ∈ Submodule.span R₀ (Set.range genA)
      rw [← hu_sum]
      exact Submodule.add_mem _
        (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨some i, rfl⟩))
        (Submodule.smul_mem _ q (Submodule.subset_span ⟨none, rfl⟩))
    · rintro _ ⟨_ | i, rfl⟩
      · exact a₀.2
      · exact Submodule.mem_comap.mp (by rw [hker_eq]
                                         exact (bN₁ i).2)
  exact ⟨hsp, hA₁_sp_gen ▸ Module.Finite.span_of_finite R₀ (Set.finite_range genA)⟩

private theorem isFullLocal_comap_kerEquiv {F V₁ W₁ : Type*} [Field F] [NumberField F]
    (𝔭 : HeightOneSpectrum (𝓞 F))
    [AddCommGroup V₁] [Module (𝔭.adicCompletion F) V₁]
    [Module (𝔭.adicCompletionIntegers F) V₁]
    [IsScalarTower (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F) V₁]
    [AddCommGroup W₁] [Module (𝔭.adicCompletion F) W₁]
    [Module (𝔭.adicCompletionIntegers F) W₁]
    [IsScalarTower (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F) W₁]
    {ℓ₀ : V₁ →ₗ[𝔭.adicCompletion F] 𝔭.adicCompletion F}
    (j₁ : W₁ ≃ₗ[𝔭.adicCompletion F] LinearMap.ker ℓ₀)
    {A₁ : Submodule (𝔭.adicCompletionIntegers F) V₁}
    (hA₁_full : IsFullLocal (𝔭.adicCompletion F) A₁) :
    let R₀ := 𝔭.adicCompletionIntegers F
    let jV : W₁ →ₗ[R₀] V₁ :=
      ((LinearMap.ker ℓ₀).subtype.comp j₁.toLinearMap).restrictScalars R₀
    IsFullLocal (𝔭.adicCompletion F) (A₁.comap jV) := by
  intro R₀ jV
  have : Module.Finite R₀ A₁ := hA₁_full.2
  obtain ⟨b₁, bK₁, hbK₁⟩ := exists_finBasis_of_isFullLocal hA₁_full
  have hsp : Submodule.span (𝔭.adicCompletion F) ((A₁.comap jV) : Set W₁) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w₁
    let u := j₁ w₁
    choose num den hden hfrac using fun i : Fin (Module.finrank (𝔭.adicCompletion F) V₁) ↦
      IsFractionRing.div_surjective (A := R₀) (bK₁.repr u.1 i)
    let D : R₀ := ∏ i, den i
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mem_nonZeroDivisors_iff_ne_zero.mp (hden i)
    have hDK_ne : algebraMap R₀ (𝔭.adicCompletion F) D ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R₀ (𝔭.adicCompletion F))).mpr hD_ne
    have hDc : ∀ i, ∃ r : R₀,
        algebraMap R₀ (𝔭.adicCompletion F) r =
          algebraMap R₀ (𝔭.adicCompletion F) D * bK₁.repr u.1 i := fun i ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j ↦ den j) (Finset.mem_univ i)
      have hden_ne : algebraMap R₀ (𝔭.adicCompletion F) (den i) ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R₀ (𝔭.adicCompletion F))).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp (hden i))
      have hDeq : D = q * den i := by
        change ∏ j, den j = q * den i
        rw [hq, mul_comm]
      refine ⟨q * num i, ?_⟩
      rw [map_mul, ← hfrac i, hDeq, map_mul, mul_assoc, mul_div_cancel₀ _ hden_ne]
    choose r hr using hDc
    have hDu_mem : D • w₁ ∈ A₁.comap jV := by
      rw [Submodule.mem_comap]
      have hval : jV (D • w₁) = ((∑ i, r i • b₁ i : A₁) : V₁) := by
        change (j₁ (D • w₁)).1 = _
        rw [← algebraMap_smul (𝔭.adicCompletion F) D w₁, j₁.map_smul, SetLike.val_smul]
        conv_lhs => rw [← bK₁.sum_repr u.1, Finset.smul_sum]
        rw [Submodule.coe_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Submodule.coe_smul_of_tower, ← algebraMap_smul (𝔭.adicCompletion F) (r i), hr i,
            mul_smul, hbK₁ i]
      rw [hval]
      exact (∑ i, r i • b₁ i : A₁).2
    rw [show w₁ = (algebraMap R₀ (𝔭.adicCompletion F) D)⁻¹ •
      (algebraMap R₀ (𝔭.adicCompletion F) D • w₁) by
        rw [inv_smul_smul₀ hDK_ne], algebraMap_smul (𝔭.adicCompletion F) D w₁]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hDu_mem)
  let f_inc : ↥(A₁.comap jV) →ₗ[R₀] ↥A₁ :=
    { toFun := fun x ↦ ⟨jV x.1, x.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add jV a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (jV.map_smul c a.1) }
  have hf_inj : Function.Injective f_inc := fun a b hab ↦ Subtype.ext <| j₁.injective <| by
    have hj : (j₁ a.1).1 = (j₁ b.1).1 := congrArg (fun z : ↥A₁ ↦ z.1) hab
    exact Subtype.ext hj
  exact ⟨hsp, Module.Finite.of_injective f_inc hf_inj⟩

/-- Split-prime local orthogonal-projection lattice operator on `F_𝔭 ⊗[F] V`. -/
@[expose]
def localSplitProj {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭)
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :
    Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀) :=
  let R₀ := 𝔭.adicCompletionIntegers F
  let W := orthComplement H v₀
  let HW := orthComplementSpace H v₀ hv₀
  let W₁ := LinearMap.range (splitProjFst hσ W hsplit)
  let W₂ := LinearMap.range (splitProjSnd hσ W hsplit)
  let BW := splitB hσ HW hsplit
  let ιR : W₁ →ₗ[R₀] (𝔭.adicCompletion F ⊗[F] V) :=
    ((orthInclAdic H v₀ 𝔭).comp W₁.subtype).restrictScalars R₀
  let NW₁ : Submodule R₀ W₁ := Λ.comap ιR
  NW₁.map (W₁.subtype.restrictScalars R₀) ⊔
    (splitDualR BW NW₁).map (W₂.subtype.restrictScalars R₀)

/-- `U(orthComplement H v₀)(F_𝔭)`-equivariance of `localSplitProj`. -/
theorem localSplitProj_equivariant {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭)
    (ψ : localAdicUnitary (orthComplementSpace H v₀ hv₀) 𝔭)
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :
    localSplitProj hσ H v₀ hv₀ hsplit
      (Λ.map ((extendAdicUnitary hσ H v₀ hv₀ 𝔭 ψ).1.toLinearMap.restrictScalars
        (𝔭.adicCompletionIntegers F))) =
      (localSplitProj hσ H v₀ hv₀ hsplit Λ).map
        (ψ.1.toLinearMap.restrictScalars (𝔭.adicCompletionIntegers F)) := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let W := orthComplement H v₀
  let HW := orthComplementSpace H v₀ hv₀
  let PW₁ := splitProjFst hσ W hsplit
  let PW₂ := splitProjSnd hσ W hsplit
  let W₁ := LinearMap.range PW₁
  let W₂ := LinearMap.range PW₂
  let BW := splitB hσ HW hsplit
  have hψ_comm := (splitProj_intertwine.{_, _, 0, 0, _} hσ hsplit).2 ψ
  have hψinv_comm : ∀ y : K₀ ⊗[F] W,
      ψ.1.symm (PW₁ y) = PW₁ (ψ.1.symm y) ∧ ψ.1.symm (PW₂ y) = PW₂ (ψ.1.symm y) := fun y ↦
    ⟨ψ.1.injective (by rw [ψ.1.apply_symm_apply, (hψ_comm _).1, ψ.1.apply_symm_apply]),
      ψ.1.injective (by rw [ψ.1.apply_symm_apply, (hψ_comm _).2, ψ.1.apply_symm_apply])⟩
  let ψ₁ : W₁ ≃ₗ[K₀] W₁ :=
    { toFun := fun y ↦ ⟨ψ.1 y.1, by
        obtain ⟨z, hz⟩ := y.2
        exact ⟨ψ.1 z, by rw [← (hψ_comm z).1, hz]⟩⟩
      invFun := fun y ↦ ⟨ψ.1.symm y.1, by
        obtain ⟨z, hz⟩ := y.2
        exact ⟨ψ.1.symm z, by rw [← (hψinv_comm z).1, hz]⟩⟩
      left_inv := fun y ↦ Subtype.ext (ψ.1.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (ψ.1.apply_symm_apply y.1)
      map_add' := fun a b ↦ Subtype.ext (map_add ψ.1 a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (ψ.1.map_smul c a.1) }
  let ψ₂ : W₂ ≃ₗ[K₀] W₂ :=
    { toFun := fun y ↦ ⟨ψ.1 y.1, by
        obtain ⟨z, hz⟩ := y.2
        exact ⟨ψ.1 z, by rw [← (hψ_comm z).2, hz]⟩⟩
      invFun := fun y ↦ ⟨ψ.1.symm y.1, by
        obtain ⟨z, hz⟩ := y.2
        exact ⟨ψ.1.symm z, by rw [← (hψinv_comm z).2, hz]⟩⟩
      left_inv := fun y ↦ Subtype.ext (ψ.1.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (ψ.1.apply_symm_apply y.1)
      map_add' := fun a b ↦ Subtype.ext (map_add ψ.1 a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (ψ.1.map_smul c a.1) }
  have hψ₁_coe : ∀ u₁ : W₁, (ψ₁ u₁).1 = ψ.1 u₁.1 := fun _ ↦ rfl
  have hψ₁_symm_coe : ∀ w₁ : W₁, (ψ₁.symm w₁).1 = ψ.1.symm w₁.1 := fun _ ↦ rfl
  have hψ₂_coe : ∀ u₂ : W₂, (ψ₂ u₂).1 = ψ.1 u₂.1 := fun _ ↦ rfl
  obtain ⟨_, hψ_quad⟩ := mem_localAdicUnitary_iff.mp ψ.2
  have hBW_inv : ∀ (x₁ : W₁) (x₂ : W₂), BW (ψ₁ x₁) (ψ₂ x₂) = BW x₁ x₂ := fun x₁ x₂ ↦ by
    dsimp only [BW]
    rw [splitB_apply, splitB_apply]
    change HW.symmFForm.baseChange K₀ (ψ.1 x₁.1) (ψ.1 x₂.1) = HW.symmFForm.baseChange K₀ x₁.1 x₂.1
    rw [← polar_quadFForm_baseChange hσ HW, ← polar_quadFForm_baseChange hσ HW]
    dsimp only [QuadraticMap.polar]
    rw [← map_add ψ.1, hψ_quad, hψ_quad, hψ_quad]
  let g := extendAdicUnitary hσ H v₀ hv₀ 𝔭 ψ
  let ιR : W₁ →ₗ[R₀] (K₀ ⊗[F] V) := ((orthInclAdic H v₀ 𝔭).comp W₁.subtype).restrictScalars R₀
  let NW₁ : Submodule R₀ W₁ := Λ.comap ιR
  have hcomap_eq : (Λ.map (g.1.toLinearMap.restrictScalars R₀)).comap ιR =
      NW₁.map (ψ₁.toLinearMap.restrictScalars R₀) := by
    ext w₁
    rw [Submodule.mem_comap, Submodule.mem_map, Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, hgz⟩
      refine ⟨ψ₁.symm w₁, ?_, ψ₁.apply_symm_apply w₁⟩
      rw [Submodule.mem_comap]
      have heq : g.1 (ιR (ψ₁.symm w₁)) = g.1 z := by
        change (extendAdicUnitary hσ H v₀ hv₀ 𝔭 ψ).1
          (orthInclAdic H v₀ 𝔭 (ψ₁.symm w₁).1) = _
        rw [hψ₁_symm_coe, extendAdicUnitary_orthIncl, ψ.1.apply_symm_apply]
        exact hgz.symm
      exact g.1.injective heq ▸ hz
    · rintro ⟨u₁, hu₁, rfl⟩
      refine ⟨ιR u₁, hu₁, ?_⟩
      change (extendAdicUnitary hσ H v₀ hv₀ 𝔭 ψ).1 (orthInclAdic H v₀ 𝔭 u₁.1) =
        orthInclAdic H v₀ 𝔭 (ψ₁ u₁).1
      rw [hψ₁_coe, extendAdicUnitary_orthIncl]
  have hdual_eq : splitDualR BW (NW₁.map (ψ₁.toLinearMap.restrictScalars R₀)) =
      (splitDualR BW NW₁).map (ψ₂.toLinearMap.restrictScalars R₀) := by
    ext w₂
    simp only [mem_splitDualR_iff, Submodule.mem_map, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe]
    constructor
    · intro hw₂
      refine ⟨ψ₂.symm w₂, fun x₁ hx₁ ↦ ?_, ψ₂.apply_symm_apply w₂⟩
      rw [← hBW_inv x₁ (ψ₂.symm w₂), ψ₂.apply_symm_apply]
      exact hw₂ (ψ₁ x₁) ⟨x₁, hx₁, rfl⟩
    · rintro ⟨u₂, hu₂, rfl⟩ _ ⟨x₁, hx₁, rfl⟩
      rw [hBW_inv]
      exact hu₂ x₁ hx₁
  have hmap₁ : (NW₁.map (ψ₁.toLinearMap.restrictScalars R₀)).map (W₁.subtype.restrictScalars R₀) =
      (NW₁.map (W₁.subtype.restrictScalars R₀)).map (ψ.1.toLinearMap.restrictScalars R₀) := by
    ext z
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      Submodule.coe_subtype, exists_exists_and_eq_and, hψ₁_coe]
  have hmap₂ : ((splitDualR BW NW₁).map (ψ₂.toLinearMap.restrictScalars R₀)).map
        (W₂.subtype.restrictScalars R₀) =
      ((splitDualR BW NW₁).map (W₂.subtype.restrictScalars R₀)).map
        (ψ.1.toLinearMap.restrictScalars R₀) := by
    ext z
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      Submodule.coe_subtype, exists_exists_and_eq_and, hψ₂_coe]
  change ((Λ.map (g.1.toLinearMap.restrictScalars R₀)).comap ιR).map (W₁.subtype.restrictScalars R₀)
      ⊔ (splitDualR BW ((Λ.map (g.1.toLinearMap.restrictScalars R₀)).comap ιR)).map
        (W₂.subtype.restrictScalars R₀) =
      (NW₁.map (W₁.subtype.restrictScalars R₀) ⊔
        (splitDualR BW NW₁).map (W₂.subtype.restrictScalars R₀)).map
        (ψ.1.toLinearMap.restrictScalars R₀)
  rw [hcomap_eq, hdual_eq, Submodule.map_sup, hmap₁, hmap₂]

private def splitNormFunctional {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭) :
    LinearMap.range (splitProjFst hσ V hsplit) →ₗ[𝔭.adicCompletion F] 𝔭.adicCompletion F where
  toFun x₁ := splitB hσ H hsplit x₁
    ⟨splitProjSnd hσ V hsplit ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀), ⟨_, rfl⟩⟩
  map_add' a b := by
    rw [map_add (splitB hσ H hsplit), LinearMap.add_apply]
  map_smul' c a := by
    rw [(splitB hσ H hsplit).map_smul, LinearMap.smul_apply, RingHom.id_apply]

private theorem exists_splitOrthKerEquiv {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {t : 𝓞 F} (ht_ne : t ≠ 0) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭) :
    ∃ j₁ : LinearMap.range (splitProjFst hσ (orthComplement H v₀) hsplit) ≃ₗ[𝔭.adicCompletion F]
        LinearMap.ker (splitNormFunctional hσ H v₀ hsplit),
      ∀ w₁ : LinearMap.range (splitProjFst hσ (orthComplement H v₀) hsplit),
        (j₁ w₁).1.1 = orthInclAdic H v₀ 𝔭 w₁.1 := by
  let K₀ := 𝔭.adicCompletion F
  let W := orthComplement H v₀
  let PV₁ := splitProjFst hσ V hsplit
  let PV₂ := splitProjSnd hσ V hsplit
  let V₁ := LinearMap.range PV₁
  let BV := splitB hσ H hsplit
  let v₂ : LinearMap.range PV₂ := ⟨PV₂ ((1 : K₀) ⊗ₜ[F] v₀), ⟨_, rfl⟩⟩
  let ℓ₀ := splitNormFunctional hσ H v₀ hsplit
  let PW₁ := splitProjFst hσ W hsplit
  let W₁ := LinearMap.range PW₁
  have : FiniteDimensional F E := Module.finite_of_finrank_pos
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]
        omega)
  have : FiniteDimensional F V := FiniteDimensional.trans F E V
  have : FiniteDimensional F W := FiniteDimensional.trans F E W
  have : FiniteDimensional K₀ V₁ := Submodule.finiteDimensional_of_le (le_top : V₁ ≤ ⊤)
  have : FiniteDimensional K₀ W₁ := Submodule.finiteDimensional_of_le (le_top : W₁ ≤ ⊤)
  obtain ⟨hp_sum, _, _, _⟩ := splitProj_algebra_props (U := V) hσ hsplit
  obtain ⟨hiso₁, _, hQ_eq, _, _⟩ := split_pairing_form_props hσ H hsplit
  obtain ⟨hdimV₁, _, _⟩ := split_pairing_rank_dual_props hσ H hsplit
  obtain ⟨hdimW₁, _, _⟩ :=
    split_pairing_rank_dual_props hσ (orthComplementSpace H v₀ hv₀) hsplit
  have hι_eq : orthInclAdic H v₀ 𝔭 = (W.subtype.restrictScalars F).baseChange K₀ :=
    LinearMap.restrictScalars_injective F <| TensorProduct.ext' fun c u ↦ by
      dsimp only [LinearMap.coe_restrictScalars]
      rw [orthInclAdic_tmul, LinearMap.baseChange_tmul]
      rfl
  have hι_P₁ : ∀ y : K₀ ⊗[F] W,
      orthInclAdic H v₀ 𝔭 (PW₁ y) = PV₁ (orthInclAdic H v₀ 𝔭 y) := fun y ↦ by
    rw [hι_eq]
    exact ((splitProj_intertwine.{_, _, _, _, 0} hσ hsplit).1 W.subtype y).1
  have hSV_orth : ∀ y : K₀ ⊗[F] W,
      H.symmFForm.baseChange K₀ (orthInclAdic H v₀ 𝔭 y) ((1 : K₀) ⊗ₜ[F] v₀) = 0 := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | add a b iha ihb => rw [map_add, map_add, LinearMap.add_apply, iha, ihb, add_zero]
    | tmul c u =>
      rw [orthInclAdic_tmul, LinearMap.BilinForm.baseChange_tmul,
        CMHermitianSpace.symmFForm_apply, mem_orthComplement_iff.mp u.2, map_zero, zero_smul]
  let fwd : W₁ →ₗ[K₀] LinearMap.ker ℓ₀ :=
    { toFun := fun y ↦
        ⟨⟨orthInclAdic H v₀ 𝔭 y.1, by
          obtain ⟨z, hz⟩ := y.2
          exact ⟨orthInclAdic H v₀ 𝔭 z, by rw [← hι_P₁ z, hz]⟩⟩, by
          rw [LinearMap.mem_ker]
          let x₁ : V₁ := ⟨orthInclAdic H v₀ 𝔭 y.1, by
            obtain ⟨z, hz⟩ := y.2
            exact ⟨orthInclAdic H v₀ 𝔭 z, by rw [← hι_P₁ z, hz]⟩⟩
          let v₁ : V₁ := ⟨PV₁ ((1 : K₀) ⊗ₜ[F] v₀), ⟨_, rfl⟩⟩
          have h0 := hSV_orth y.1
          rw [← hp_sum ((1 : K₀) ⊗ₜ[F] v₀), map_add (H.symmFForm.baseChange K₀ _),
            hiso₁ x₁ v₁, zero_add] at h0
          change BV x₁ v₂ = 0
          dsimp only [BV]
          rw [splitB_apply]
          exact h0⟩
      map_add' := fun a b ↦ Subtype.ext (Subtype.ext (map_add (orthInclAdic H v₀ 𝔭) a.1 b.1))
      map_smul' := fun c a ↦
        Subtype.ext (Subtype.ext ((orthInclAdic H v₀ 𝔭).map_smul c a.1)) }
  have hinj : Function.Injective fwd := fun a b hab ↦ Subtype.ext <| by
    have heq : orthInclAdic H v₀ 𝔭 a.1 = orthInclAdic H v₀ 𝔭 b.1 :=
      congrArg (fun u : LinearMap.ker ℓ₀ ↦ u.1.1) hab
    rw [← orthProjAdic_comp_orthInclAdic H v₀ hv₀ 𝔭 a.1,
      ← orthProjAdic_comp_orthInclAdic H v₀ hv₀ 𝔭 b.1, heq]
  let v₁ : V₁ := ⟨PV₁ ((1 : K₀) ⊗ₜ[F] v₀), ⟨_, rfl⟩⟩
  let tK : K₀ := algebraMap F K₀ (algebraMap (𝓞 F) F t)
  have htK_ne : tK ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr ht_ne)
  have hBv : ℓ₀ v₁ = tK := by
    have hq := hQ_eq ((1 : K₀) ⊗ₜ[F] v₀)
    rw [QuadraticForm.baseChange_tmul, hv₀_quad, one_mul, Algebra.smul_def, mul_one] at hq
    exact hq.symm
  have hℓ₀_surj : Function.Surjective ℓ₀ := fun c ↦
    ⟨(c * tK⁻¹) • v₁, by
      rw [ℓ₀.map_smul, hBv, smul_eq_mul, mul_assoc, inv_mul_cancel₀ htK_ne, mul_one]⟩
  let _ : AddCommGroup ↥W₁ := W₁.addCommGroup
  let _ : AddCommGroup ↥(LinearMap.ker ℓ₀) := (LinearMap.ker ℓ₀).addCommGroup
  have : FiniteDimensional K₀ (LinearMap.ker ℓ₀) :=
    Submodule.finiteDimensional_of_le (le_top : LinearMap.ker ℓ₀ ≤ ⊤)
  have hdim_eq : Module.finrank K₀ W₁ = Module.finrank K₀ (LinearMap.ker ℓ₀) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (K := K₀) ℓ₀
    have hr1 : Module.finrank (𝔭.adicCompletion F) (LinearMap.range ℓ₀) = 1 := by
      rw [LinearMap.range_eq_top.mpr hℓ₀_surj, finrank_top, Module.finrank_self]
    have h2 := finrank_orthComplement_add_one H hv₀
    dsimp only [K₀, W₁, PW₁, W, V₁, PV₁] at h1 ⊢
    rw [hr1, hdimV₁] at h1
    rw [hdimW₁]
    omega
  exact ⟨LinearEquiv.ofBijective fwd
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := fwd) hdim_eq).mp hinj⟩,
    fun _ ↦ rfl⟩

/-- Self-duality and fullness of `localSplitProj` at any split unramified prime `𝔭`. -/
theorem localSplitProj_properties {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {t : 𝓞 F} (ht_ne : t ≠ 0) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭)
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)}
    (hOE : ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ →
      (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) z ∈ Λ)
    (hspan : Submodule.span (𝔭.adicCompletion F) (Λ : Set (𝔭.adicCompletion F ⊗[F] V)) = ⊤)
    (hfin : Module.Finite (𝔭.adicCompletionIntegers F) Λ) :
    let NW := localSplitProj hσ H v₀ hv₀ hsplit Λ
    let HW := orthComplementSpace H v₀ hv₀
    (∀ (r : 𝓞 E) (y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀), y ∈ NW →
      (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
        F).baseChange (𝔭.adicCompletion F)) y ∈ NW) ∧
    Submodule.span (𝔭.adicCompletion F) (NW : Set (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)) =
      ⊤ ∧
    Module.Finite (𝔭.adicCompletionIntegers F) NW ∧
    localHermitianDual HW 𝔭 NW = NW := by
  intro NW HW
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let W := orthComplement H v₀
  let V₁ := LinearMap.range (splitProjFst hσ V hsplit)
  let W₁ := LinearMap.range (splitProjFst hσ W hsplit)
  let W₂ := LinearMap.range (splitProjSnd hσ W hsplit)
  let BW := splitB hσ HW hsplit
  have : FiniteDimensional F E := Module.finite_of_finrank_pos
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]
        omega)
  have : FiniteDimensional F W := FiniteDimensional.trans F E W
  have : FiniteDimensional K₀ W₂ := Submodule.finiteDimensional_of_le (le_top : W₂ ≤ ⊤)
  obtain ⟨_, hA_supW⟩ := splitProj_lattice_props (U := W) hσ hsplit
  obtain ⟨_, _, _, _, hBW_right⟩ := split_pairing_form_props hσ HW hsplit
  obtain ⟨hdimW₁, hdimW₂, hdual_supW⟩ := split_pairing_rank_dual_props hσ HW hsplit
  let ιR : W₁ →ₗ[R₀] (K₀ ⊗[F] V) := ((orthInclAdic H v₀ 𝔭).comp W₁.subtype).restrictScalars R₀
  let NW₁ : Submodule R₀ W₁ := Λ.comap ιR
  obtain ⟨j₁, hj₁_val⟩ := exists_splitOrthKerEquiv hσ H hv₀ ht_ne hv₀_quad hsplit
  let A₁ : Submodule R₀ V₁ := Λ.comap (V₁.subtype.restrictScalars R₀)
  have hA₁_full : IsFullLocal K₀ A₁ :=
    ((splitFull_of_full_local hσ hsplit hOE).mp ⟨hspan, hfin⟩).1
  have hNW₁_eq : NW₁ = A₁.comap
      (((LinearMap.ker (splitNormFunctional hσ H v₀ hsplit)).subtype.comp
        j₁.toLinearMap).restrictScalars R₀) := by
    ext w₁
    simp only [NW₁, A₁, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe, ιR]
    rw [hj₁_val w₁]
  have hNW₁_full : IsFullLocal K₀ NW₁ :=
    hNW₁_eq ▸ isFullLocal_comap_kerEquiv 𝔭 j₁ hA₁_full
  obtain ⟨_, _, _, _, _, hNW₂_full, hNW_bid⟩ :=
    splitDual_basis_and_bidual BW hBW_right rfl (hdimW₂.trans hdimW₁.symm) hNW₁_full
  obtain ⟨hNW_OE, hNW_c₁, hNW_c₂⟩ := hA_supW NW₁ (splitDualR BW NW₁)
  obtain ⟨hNW_sp, hNW_fin⟩ := (splitFull_of_full_local hσ hsplit hNW_OE).mpr
    ⟨hNW_c₁.symm ▸ hNW₁_full, hNW_c₂.symm ▸ hNW₂_full⟩
  refine ⟨hNW_OE, hNW_sp, hNW_fin, ?_⟩
  change localHermitianDual HW 𝔭
    (NW₁.map (W₁.subtype.restrictScalars R₀) ⊔
      (splitDualR BW NW₁).map (W₂.subtype.restrictScalars R₀)) = _
  rw [hdual_supW, hNW_bid]
  rfl

/-- Local fiber of `𝓞 E`-stable self-dual full `R_𝔭`-lattices containing `1 ⊗ₜ v₀` with
`localSplitProj ... Λ = NW`. -/
@[expose]
def SplitLocalFiber {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭)
    (NW : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)) :
    Set (Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :=
  {Λ | (∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ →
        (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
          (𝔭.adicCompletion F)) z ∈ Λ) ∧
      IsFullAdic 𝔭 Λ ∧
      localHermitianDual H 𝔭 Λ = Λ ∧
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀ ∈ Λ ∧
      localSplitProj hσ H v₀ hv₀ hsplit Λ = NW}

/-- Membership in `SplitLocalFiber`. -/
theorem mem_splitLocalFiber_iff {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭)
    (NW : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀))
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :
    Λ ∈ SplitLocalFiber hσ H v₀ hv₀ hsplit NW ↔
      (∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ →
        (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
          (𝔭.adicCompletion F)) z ∈ Λ) ∧
      IsFullAdic 𝔭 Λ ∧
      localHermitianDual H 𝔭 Λ = Λ ∧
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀ ∈ Λ ∧
      localSplitProj hσ H v₀ hv₀ hsplit Λ = NW := Iff.rfl

private theorem splitLocalFiber_toFun_mem {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭)
    {NW : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)}
    (v₁ : LinearMap.range (splitProjFst hσ V hsplit))
    (v₂ : LinearMap.range (splitProjSnd hσ V hsplit))
    (hv₁_proj : v₁ = ⟨splitProjFst hσ V hsplit ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀), ⟨_, rfl⟩⟩)
    (hv₂_proj : v₂ = ⟨splitProjSnd hσ V hsplit ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀), ⟨_, rfl⟩⟩)
    (hℓ₀_apply : ∀ x₁, splitNormFunctional hσ H v₀ hsplit x₁ = splitB hσ H hsplit x₁ v₂)
    (j₁ : LinearMap.range (splitProjFst hσ (orthComplement H v₀) hsplit) ≃ₗ[𝔭.adicCompletion F]
      LinearMap.ker (splitNormFunctional hσ H v₀ hsplit))
    (hj₁_val : ∀ w₁, (j₁ w₁).1.1 = orthInclAdic H v₀ 𝔭 w₁.1)
    {N₁ : Submodule (𝔭.adicCompletionIntegers F)
      (LinearMap.ker (splitNormFunctional hσ H v₀ hsplit))}
    (hN₁_eq : N₁ = (NW.comap ((LinearMap.range (splitProjFst hσ (orthComplement H v₀)
      hsplit)).subtype.restrictScalars (𝔭.adicCompletionIntegers F))).map
        (j₁.toLinearMap.restrictScalars (𝔭.adicCompletionIntegers F)))
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)}
    (hfib : Λ ∈ SplitLocalFiber hσ H v₀ hv₀ hsplit NW) :
    Λ.comap ((LinearMap.range (splitProjFst hσ V hsplit)).subtype.restrictScalars
      (𝔭.adicCompletionIntegers F)) ∈
      splitDVRFiber (𝔭.adicCompletionIntegers F) (splitNormFunctional hσ H v₀ hsplit) v₁ N₁ := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let ℓ₀ := splitNormFunctional hσ H v₀ hsplit
  let W := orthComplement H v₀
  let HW := orthComplementSpace H v₀ hv₀
  let V₁ := LinearMap.range (splitProjFst hσ V hsplit)
  let V₂ := LinearMap.range (splitProjSnd hσ V hsplit)
  let BV := splitB hσ H hsplit
  let W₁ := LinearMap.range (splitProjFst hσ W hsplit)
  let W₂ := LinearMap.range (splitProjSnd hσ W hsplit)
  let BW := splitB hσ HW hsplit
  let ιR : W₁ →ₗ[R₀] (K₀ ⊗[F] V) := ((orthInclAdic H v₀ 𝔭).comp W₁.subtype).restrictScalars R₀
  obtain ⟨hOE, _, hsd, hv₀_mem, hpr⟩ := (mem_splitLocalFiber_iff hσ H v₀ hv₀ hsplit NW Λ).mp hfib
  obtain ⟨hΛ_decV, hA_supV⟩ := splitProj_lattice_props (U := V) hσ hsplit
  obtain ⟨_, _, hdual_supV⟩ := split_pairing_rank_dual_props hσ H hsplit
  obtain ⟨_, hA_supW⟩ := splitProj_lattice_props (U := W) hσ hsplit
  let A₁ := Λ.comap (V₁.subtype.restrictScalars R₀)
  have hsup : Λ = A₁.map (V₁.subtype.restrictScalars R₀) ⊔
      (splitDualR BV A₁).map (V₂.subtype.restrictScalars R₀) := by
    obtain ⟨_, hs⟩ := hΛ_decV Λ hOE
    have hd := hsd
    conv_lhs at hd => rw [hs]
    rw [hdual_supV] at hd
    have hc₂ := congrArg (fun M : Submodule R₀ (K₀ ⊗[F] V) ↦
      M.comap (V₂.subtype.restrictScalars R₀)) hd
    rw [(hA_supV _ _).2.2] at hc₂
    rw [← hc₂] at hs
    exact hs
  have hv₁_in : v₁ ∈ A₁ := hv₁_proj ▸ ((hΛ_decV Λ hOE).1 _ hv₀_mem).1
  have hv₂_in : v₂ ∈ splitDualR BV A₁ := by
    have hm : v₂.1 ∈ Λ := hv₂_proj ▸ ((hΛ_decV Λ hOE).1 _ hv₀_mem).2
    have hc := (hA_supV A₁ (splitDualR BV A₁)).2.2
    rw [← hsup] at hc
    rw [← hc]
    exact hm
  refine mem_splitDVRFiber_iff.mpr ⟨hv₁_in, fun x₁ hx₁ ↦ by
    rw [hℓ₀_apply]
    exact mem_splitDualR_iff.mp hv₂_in x₁ hx₁, ?_⟩
  have hc₁ := congrArg (fun M : Submodule R₀ (K₀ ⊗[F] W) ↦
    M.comap (W₁.subtype.restrictScalars R₀)) hpr
  change ((Λ.comap ιR).map (W₁.subtype.restrictScalars R₀) ⊔
    (splitDualR BW (Λ.comap ιR)).map (W₂.subtype.restrictScalars R₀)).comap
      (W₁.subtype.restrictScalars R₀) = NW.comap (W₁.subtype.restrictScalars R₀) at hc₁
  rw [(hA_supW _ _).2.1] at hc₁
  rw [hN₁_eq, ← hc₁]
  have huj : ∀ u : LinearMap.ker ℓ₀, (j₁.toLinearMap.restrictScalars R₀) (j₁.symm u) = u :=
    fun u ↦ j₁.apply_symm_apply u
  ext u
  rw [Submodule.mem_comap, Submodule.mem_map]
  constructor
  · intro hu
    have huΛ : u.1.1 ∈ Λ := Submodule.mem_comap.mp hu
    have h1 : ιR (j₁.symm u) = u.1.1 := by
      change orthInclAdic H v₀ 𝔭 (j₁.symm u).1 = u.1.1
      rw [← hj₁_val (j₁.symm u), j₁.apply_symm_apply]
    exact ⟨j₁.symm u, Submodule.mem_comap.mpr (h1.symm ▸ huΛ), huj u⟩
  · rintro ⟨w₁, hw₁, heq⟩
    have hw₁Λ : ιR w₁ ∈ Λ := Submodule.mem_comap.mp hw₁
    have h1 : (V₁.subtype.restrictScalars R₀) u.1 = ιR w₁ :=
      (congrArg (fun z : LinearMap.ker ℓ₀ ↦ z.1.1) heq.symm).trans (hj₁_val w₁)
    exact Submodule.mem_comap.mpr (h1.symm ▸ hw₁Λ)

private theorem splitLocalFiber_invFun_full_sd {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {d : ℕ} {v₀ : V}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭)
    (v₁ : LinearMap.range (splitProjFst hσ V hsplit))
    {tK : 𝔭.adicCompletion F} (htK_ne : tK ≠ 0)
    (hBv : splitNormFunctional hσ H v₀ hsplit v₁ = tK)
    {N₁ : Submodule (𝔭.adicCompletionIntegers F)
      (LinearMap.ker (splitNormFunctional hσ H v₀ hsplit))}
    (hN₁_span : Submodule.span (𝔭.adicCompletion F)
      (N₁ : Set (LinearMap.ker (splitNormFunctional hσ H v₀ hsplit))) = ⊤)
    (bN₁ : Module.Basis (Fin d) (𝔭.adicCompletionIntegers F) N₁)
    {A₁ : Submodule (𝔭.adicCompletionIntegers F) (LinearMap.range (splitProjFst hσ V hsplit))}
    (hA₁_fib : A₁ ∈ splitDVRFiber (𝔭.adicCompletionIntegers F)
      (splitNormFunctional hσ H v₀ hsplit) v₁ N₁) :
    let R₀ := 𝔭.adicCompletionIntegers F
    let V₁ := LinearMap.range (splitProjFst hσ V hsplit)
    let V₂ := LinearMap.range (splitProjSnd hσ V hsplit)
    let BV := splitB hσ H hsplit
    let Λ := A₁.map (V₁.subtype.restrictScalars R₀) ⊔
      (splitDualR BV A₁).map (V₂.subtype.restrictScalars R₀)
    (∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ →
      (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) z ∈ Λ) ∧
      Submodule.span (𝔭.adicCompletion F) (Λ : Set (𝔭.adicCompletion F ⊗[F] V)) = ⊤ ∧
      Module.Finite R₀ Λ ∧
      localHermitianDual H 𝔭 Λ = Λ ∧
      Λ.comap (V₁.subtype.restrictScalars R₀) = A₁ := by
  intro R₀ V₁ V₂ BV Λ
  let K₀ := 𝔭.adicCompletion F
  have : FiniteDimensional F E := Module.finite_of_finrank_pos
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]
        omega)
  have : FiniteDimensional F V := FiniteDimensional.trans F E V
  have : FiniteDimensional K₀ V₁ := Submodule.finiteDimensional_of_le (le_top : V₁ ≤ ⊤)
  have : FiniteDimensional K₀ V₂ := Submodule.finiteDimensional_of_le (le_top : V₂ ≤ ⊤)
  obtain ⟨_, hA_supV⟩ := splitProj_lattice_props (U := V) hσ hsplit
  obtain ⟨_, _, _, _, hBV_right⟩ := split_pairing_form_props hσ H hsplit
  obtain ⟨hdimV₁, hdimV₂, hdual_supV⟩ := split_pairing_rank_dual_props hσ H hsplit
  have hA₁_f := isFullLocal_of_mem_splitDVRFiber 𝔭 (splitNormFunctional hσ H v₀ hsplit) v₁
    htK_ne hBv hN₁_span bN₁ hA₁_fib
  obtain ⟨_, _, _, _, _, hA₂_f, hbid⟩ :=
    splitDual_basis_and_bidual BV hBV_right rfl (hdimV₂.trans hdimV₁.symm) hA₁_f
  obtain ⟨hOE_Λ, hc₁, hc₂⟩ := hA_supV A₁ (splitDualR BV A₁)
  obtain ⟨hsp_Λ, hfin_Λ⟩ := (splitFull_of_full_local hσ hsplit hOE_Λ).mpr
    ⟨hc₁.symm ▸ hA₁_f, hc₂.symm ▸ hA₂_f⟩
  refine ⟨hOE_Λ, hsp_Λ, hfin_Λ, ?_, hc₁⟩
  dsimp only [Λ]
  rw [hdual_supV, hbid]

private theorem splitLocalFiber_invFun_mem {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {d : ℕ} {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭)
    {NW : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)}
    (hNW_OE : ∀ (r : 𝓞 E) (y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀), y ∈ NW →
      (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
        F).baseChange (𝔭.adicCompletion F)) y ∈ NW)
    (hNW_sd : localHermitianDual (orthComplementSpace H v₀ hv₀) 𝔭 NW = NW)
    (v₁ : LinearMap.range (splitProjFst hσ V hsplit))
    (v₂ : LinearMap.range (splitProjSnd hσ V hsplit))
    (hv_sum : (v₁ : 𝔭.adicCompletion F ⊗[F] V) + (v₂ : 𝔭.adicCompletion F ⊗[F] V) =
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)
    (hℓ₀_apply : ∀ x₁, splitNormFunctional hσ H v₀ hsplit x₁ = splitB hσ H hsplit x₁ v₂)
    {tK : 𝔭.adicCompletion F} (htK_ne : tK ≠ 0)
    (hBv : splitNormFunctional hσ H v₀ hsplit v₁ = tK)
    (j₁ : LinearMap.range (splitProjFst hσ (orthComplement H v₀) hsplit) ≃ₗ[𝔭.adicCompletion F]
      LinearMap.ker (splitNormFunctional hσ H v₀ hsplit))
    (hj₁_val : ∀ w₁, (j₁ w₁).1.1 = orthInclAdic H v₀ 𝔭 w₁.1)
    {N₁ : Submodule (𝔭.adicCompletionIntegers F)
      (LinearMap.ker (splitNormFunctional hσ H v₀ hsplit))}
    (hN₁_eq : N₁ = (NW.comap ((LinearMap.range (splitProjFst hσ (orthComplement H v₀)
      hsplit)).subtype.restrictScalars (𝔭.adicCompletionIntegers F))).map
        (j₁.toLinearMap.restrictScalars (𝔭.adicCompletionIntegers F)))
    (hN₁_span : Submodule.span (𝔭.adicCompletion F)
      (N₁ : Set (LinearMap.ker (splitNormFunctional hσ H v₀ hsplit))) = ⊤)
    (bN₁ : Module.Basis (Fin d) (𝔭.adicCompletionIntegers F) N₁)
    {A₁ : Submodule (𝔭.adicCompletionIntegers F) (LinearMap.range (splitProjFst hσ V hsplit))}
    (hA₁_fib : A₁ ∈ splitDVRFiber (𝔭.adicCompletionIntegers F)
      (splitNormFunctional hσ H v₀ hsplit) v₁ N₁) :
    A₁.map ((LinearMap.range (splitProjFst hσ V hsplit)).subtype.restrictScalars
      (𝔭.adicCompletionIntegers F)) ⊔
      (splitDualR (splitB hσ H hsplit) A₁).map
        ((LinearMap.range (splitProjSnd hσ V hsplit)).subtype.restrictScalars
          (𝔭.adicCompletionIntegers F)) ∈
      SplitLocalFiber hσ H v₀ hv₀ hsplit NW := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let ℓ₀ := splitNormFunctional hσ H v₀ hsplit
  let W := orthComplement H v₀
  let HW := orthComplementSpace H v₀ hv₀
  let V₁ := LinearMap.range (splitProjFst hσ V hsplit)
  let V₂ := LinearMap.range (splitProjSnd hσ V hsplit)
  let BV := splitB hσ H hsplit
  let W₁ := LinearMap.range (splitProjFst hσ W hsplit)
  let W₂ := LinearMap.range (splitProjSnd hσ W hsplit)
  let BW := splitB hσ HW hsplit
  let ιR : W₁ →ₗ[R₀] (K₀ ⊗[F] V) := ((orthInclAdic H v₀ 𝔭).comp W₁.subtype).restrictScalars R₀
  obtain ⟨hOE_Λ, hsp_Λ, hfin_Λ, hsd_Λ, hc₁⟩ :=
    splitLocalFiber_invFun_full_sd hσ H hsplit v₁ htK_ne hBv hN₁_span bN₁ hA₁_fib
  obtain ⟨hΛ_decW, hA_supW⟩ := splitProj_lattice_props (U := W) hσ hsplit
  obtain ⟨_, _, hdual_supW⟩ := split_pairing_rank_dual_props hσ HW hsplit
  let NW₁ : Submodule R₀ W₁ := NW.comap (W₁.subtype.restrictScalars R₀)
  have hNW_eq : NW = NW₁.map (W₁.subtype.restrictScalars R₀) ⊔
      (splitDualR BW NW₁).map (W₂.subtype.restrictScalars R₀) := by
    obtain ⟨_, hsup⟩ := hΛ_decW NW hNW_OE
    have hd := hNW_sd
    conv_lhs at hd => rw [hsup]
    rw [hdual_supW] at hd
    have hc₂ := congrArg (fun M : Submodule R₀ (K₀ ⊗[F] W) ↦
      M.comap (W₂.subtype.restrictScalars R₀)) hd
    rw [(hA_supW _ _).2.2] at hc₂
    rw [← hc₂] at hsup
    exact hsup
  obtain ⟨hv₁_in, hℓ_int, hker_eq⟩ := mem_splitDVRFiber_iff.mp hA₁_fib
  have hv₀_in : (1 : K₀) ⊗ₜ[F] v₀ ∈ A₁.map (V₁.subtype.restrictScalars R₀) ⊔
      (splitDualR BV A₁).map (V₂.subtype.restrictScalars R₀) := by
    rw [← hv_sum]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨v₁, hv₁_in, rfl⟩))
      (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨v₂,
        mem_splitDualR_iff.mpr fun x₁ hx₁ ↦ by
          rw [← hℓ₀_apply]
          exact hℓ_int x₁ hx₁, rfl⟩))
  have hNW₁_eq : (A₁.map (V₁.subtype.restrictScalars R₀) ⊔
      (splitDualR BV A₁).map (V₂.subtype.restrictScalars R₀)).comap ιR = NW₁ := by
    ext w₁
    have hι_eq_sub : ιR w₁ = (V₁.subtype.restrictScalars R₀) (j₁ w₁).1 :=
      (hj₁_val w₁).symm
    rw [Submodule.mem_comap, hι_eq_sub, ← Submodule.mem_comap, hc₁,
      show ((j₁ w₁).1 ∈ A₁) =
        (j₁ w₁ ∈ A₁.comap ((LinearMap.ker ℓ₀).subtype.restrictScalars R₀)) from rfl,
      hker_eq, hN₁_eq, Submodule.mem_map]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ j₁.injective heq ▸ hu, fun hw₁ ↦ ⟨w₁, hw₁, rfl⟩⟩
  refine (mem_splitLocalFiber_iff hσ H v₀ hv₀ hsplit NW _).mpr
    ⟨hOE_Λ, ⟨hsp_Λ, hfin_Λ⟩, hsd_Λ, hv₀_in, ?_⟩
  change ((A₁.map (V₁.subtype.restrictScalars R₀) ⊔
    (splitDualR BV A₁).map (V₂.subtype.restrictScalars R₀)).comap ιR).map
      (W₁.subtype.restrictScalars R₀) ⊔ _ = NW
  rw [hNW₁_eq, ← hNW_eq]

private def splitLocalFiberEquiv {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {d : ℕ}
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭)
    {NW : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)}
    (hNW_OE : ∀ (r : 𝓞 E) (y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀), y ∈ NW →
      (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
        F).baseChange (𝔭.adicCompletion F)) y ∈ NW)
    (hNW_sd : localHermitianDual (orthComplementSpace H v₀ hv₀) 𝔭 NW = NW)
    (v₁ : LinearMap.range (splitProjFst hσ V hsplit))
    (v₂ : LinearMap.range (splitProjSnd hσ V hsplit))
    (hv_sum : (v₁ : 𝔭.adicCompletion F ⊗[F] V) + (v₂ : 𝔭.adicCompletion F ⊗[F] V) =
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)
    (hv₁_proj : v₁ = ⟨splitProjFst hσ V hsplit ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀), ⟨_, rfl⟩⟩)
    (hv₂_proj : v₂ = ⟨splitProjSnd hσ V hsplit ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀), ⟨_, rfl⟩⟩)
    (hℓ₀_apply : ∀ x₁, splitNormFunctional hσ H v₀ hsplit x₁ = splitB hσ H hsplit x₁ v₂)
    {tK : 𝔭.adicCompletion F} (htK_ne : tK ≠ 0)
    (hBv : splitNormFunctional hσ H v₀ hsplit v₁ = tK)
    (j₁ : LinearMap.range (splitProjFst hσ (orthComplement H v₀) hsplit) ≃ₗ[𝔭.adicCompletion F]
      LinearMap.ker (splitNormFunctional hσ H v₀ hsplit))
    (hj₁_val : ∀ w₁, (j₁ w₁).1.1 = orthInclAdic H v₀ 𝔭 w₁.1)
    {N₁ : Submodule (𝔭.adicCompletionIntegers F)
      (LinearMap.ker (splitNormFunctional hσ H v₀ hsplit))}
    (hN₁_eq : N₁ = (NW.comap ((LinearMap.range (splitProjFst hσ (orthComplement H v₀)
      hsplit)).subtype.restrictScalars (𝔭.adicCompletionIntegers F))).map
        (j₁.toLinearMap.restrictScalars (𝔭.adicCompletionIntegers F)))
    (hN₁_span : Submodule.span (𝔭.adicCompletion F)
      (N₁ : Set (LinearMap.ker (splitNormFunctional hσ H v₀ hsplit))) = ⊤)
    (bN₁ : Module.Basis (Fin d) (𝔭.adicCompletionIntegers F) N₁) :
    SplitLocalFiber hσ H v₀ hv₀ hsplit NW ≃
      splitDVRFiber (𝔭.adicCompletionIntegers F) (splitNormFunctional hσ H v₀ hsplit) v₁ N₁ := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let V₁ := LinearMap.range (splitProjFst hσ V hsplit)
  let V₂ := LinearMap.range (splitProjSnd hσ V hsplit)
  let BV := splitB hσ H hsplit
  obtain ⟨hΛ_decV, hA_supV⟩ := splitProj_lattice_props (U := V) hσ hsplit
  obtain ⟨_, _, hdual_supV⟩ := split_pairing_rank_dual_props hσ H hsplit
  refine
    { toFun := fun x ↦
        ⟨x.1.comap (V₁.subtype.restrictScalars R₀),
         splitLocalFiber_toFun_mem hσ H hv₀ hsplit v₁ v₂ hv₁_proj hv₂_proj hℓ₀_apply j₁ hj₁_val
           hN₁_eq x.2⟩
      invFun := fun y ↦
        ⟨y.1.map (V₁.subtype.restrictScalars R₀) ⊔
          (splitDualR BV y.1).map (V₂.subtype.restrictScalars R₀),
         splitLocalFiber_invFun_mem hσ H hv₀ hsplit hNW_OE hNW_sd v₁ v₂ hv_sum hℓ₀_apply htK_ne
           hBv j₁ hj₁_val hN₁_eq hN₁_span bN₁ y.2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨hOE, _, hsd, _, _⟩ :=
          (mem_splitLocalFiber_iff hσ H v₀ hv₀ hsplit NW x.1).mp x.2
        obtain ⟨_, hsup⟩ := hΛ_decV x.1 hOE
        have hd := hsd
        conv_lhs at hd => rw [hsup]
        rw [hdual_supV] at hd
        have hc₂ := congrArg (fun M : Submodule R₀ (K₀ ⊗[F] V) ↦
          M.comap (V₂.subtype.restrictScalars R₀)) hd
        rw [(hA_supV _ _).2.2] at hc₂
        rw [← hc₂] at hsup
        exact hsup.symm
      right_inv := fun y ↦ Subtype.ext (hA_supV y.1 (splitDualR BV y.1)).2.1 }

/-- **Exact Split Local Fiber Cardinality**: at any split unramified prime `𝔭`, `SplitLocalFiber`
over any full self-dual `NW` is finite of cardinality
`∑ r ∈ Finset.range (tPrimeExp F t 𝔭 + 1), N(𝔭)^(r * (n - 1))`. -/
theorem natCard_splitLocalFiber_eq {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (_hn2 : 2 ≤ n) (hn : Module.finrank E V = n)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hsplit : IsSplitPrime F E 𝔭)
    {NW : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)}
    (hNW_OE : ∀ (r : 𝓞 E) (y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀), y ∈ NW →
      (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
        F).baseChange (𝔭.adicCompletion F)) y ∈ NW)
    (hNW_span : Submodule.span (𝔭.adicCompletion F)
      (NW : Set (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)) = ⊤)
    (hNW_fin : Module.Finite (𝔭.adicCompletionIntegers F) NW)
    (hNW_sd : localHermitianDual (orthComplementSpace H v₀ hv₀) 𝔭 NW = NW) :
    Finite (SplitLocalFiber hσ H v₀ hv₀ hsplit NW) ∧
      Nat.card (SplitLocalFiber hσ H v₀ hv₀ hsplit NW) =
        ∑ r ∈ Finset.range (tPrimeExp F t 𝔭 + 1),
          (Ideal.absNorm 𝔭.asIdeal) ^ (r * (n - 1)) := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let ℓ₀ := splitNormFunctional hσ H v₀ hsplit
  let PV₁ := splitProjFst hσ V hsplit
  let PV₂ := splitProjSnd hσ V hsplit
  let V₁ := LinearMap.range PV₁
  let V₂ := LinearMap.range PV₂
  let W₁ := LinearMap.range (splitProjFst hσ (orthComplement H v₀) hsplit)
  obtain ⟨hpV_sum, _, _, _⟩ := splitProj_algebra_props (U := V) hσ hsplit
  obtain ⟨_, _, hQV_eq, _, _⟩ := split_pairing_form_props hσ H hsplit
  obtain ⟨hdimW₁, _, _⟩ :=
    split_pairing_rank_dual_props hσ (orthComplementSpace H v₀ hv₀) hsplit
  let v₁ : V₁ := ⟨PV₁ ((1 : K₀) ⊗ₜ[F] v₀), ⟨_, rfl⟩⟩
  let v₂ : V₂ := ⟨PV₂ ((1 : K₀) ⊗ₜ[F] v₀), ⟨_, rfl⟩⟩
  obtain ⟨j₁, hj₁_val⟩ := exists_splitOrthKerEquiv hσ H hv₀ ht_ne hv₀_quad hsplit
  let NW₁ : Submodule R₀ W₁ := NW.comap (W₁.subtype.restrictScalars R₀)
  have hNW₁_full : IsFullLocal K₀ NW₁ :=
    ((splitFull_of_full_local hσ hsplit hNW_OE).mp ⟨hNW_span, hNW_fin⟩).1
  let N₁ : Submodule R₀ (LinearMap.ker ℓ₀) := NW₁.map (j₁.toLinearMap.restrictScalars R₀)
  have hN₁_span : Submodule.span K₀ (N₁ : Set (LinearMap.ker ℓ₀)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro u
    have hw₁ : j₁.symm u ∈ Submodule.span K₀ (NW₁ : Set W₁) := by
      rw [hNW₁_full.1]
      exact Submodule.mem_top
    have hmap : ∀ w ∈ Submodule.span K₀ (NW₁ : Set W₁),
        j₁ w ∈ Submodule.span K₀ (N₁ : Set (LinearMap.ker ℓ₀)) := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [map_add]
        exact Submodule.add_mem _ h₁ h₂
      | smul a _ _ ih =>
        rw [j₁.map_smul]
        exact Submodule.smul_mem _ a ih
    simpa only [j₁.apply_symm_apply] using hmap (j₁.symm u) hw₁
  obtain ⟨bNW₁, _, _⟩ := exists_finBasis_of_isFullLocal hNW₁_full
  have hdimW₁_eq : Module.finrank K₀ W₁ = n - 1 := by
    have h2 := finrank_orthComplement_add_one H hv₀
    dsimp only [K₀, W₁] at *
    rw [hdimW₁]
    omega
  let j₁R : ↥NW₁ ≃ₗ[R₀] ↥N₁ :=
    { toFun := fun x ↦ ⟨j₁ x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨j₁.symm y.1, by
        obtain ⟨u, hu, heq⟩ := y.2
        exact j₁.injective (heq.trans (j₁.apply_symm_apply y.1).symm) ▸ hu⟩
      left_inv := fun x ↦ Subtype.ext (j₁.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (j₁.apply_symm_apply y.1)
      map_add' := fun a b ↦ Subtype.ext (map_add j₁ a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (by
        change j₁ ((r : K₀) • a.1) = (r : K₀) • j₁ a.1
        exact j₁.map_smul (r : K₀) a.1) }
  let bN₁ : Module.Basis (Fin (n - 1)) R₀ N₁ :=
    (bNW₁.reindex (finCongr hdimW₁_eq)).map j₁R
  let tK : K₀ := algebraMap F K₀ (algebraMap (𝓞 F) F t)
  have htK_ne : tK ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr ht_ne)
  have hBv : ℓ₀ v₁ = tK := by
    have hq := hQV_eq ((1 : K₀) ⊗ₜ[F] v₀)
    rw [QuadraticForm.baseChange_tmul, hv₀_quad, one_mul, Algebra.smul_def, mul_one] at hq
    exact hq.symm
  let eqv := splitLocalFiberEquiv hσ H hv₀ hsplit hNW_OE hNW_sd v₁ v₂
    (hpV_sum ((1 : K₀) ⊗ₜ[F] v₀)) rfl rfl (fun _ ↦ rfl) htK_ne hBv j₁ hj₁_val rfl hN₁_span bN₁
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible R₀
  obtain ⟨u_t, hu_t, ht_eq⟩ := algebraMap_eq_uniformizer_pow_mul_unit ht_ne 𝔭 hπ₀
  have : Finite (R₀ ⧸ Ideal.span {π₀}) := by
    have : Finite (𝓞 F ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
    rw [← hπ₀.maximalIdeal_eq]
    exact Finite.of_equiv _ (𝔭.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv
  have hℓv₁ : ℓ₀ v₁ = algebraMap R₀ K₀ (π₀ ^ tPrimeExp F t 𝔭 * u_t) := by
    rw [hBv]
    dsimp only [tK]
    rw [HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
      (R := 𝓞 F) (K := F) (v := 𝔭) t]
    change algebraMap R₀ K₀ (algebraMap (𝓞 F) R₀ t) = _
    rw [ht_eq]
  have hcard_dvr := natCard_splitDVRFiber_eq ℓ₀ v₁ hπ₀ hu_t (tPrimeExp F t 𝔭) hℓv₁ N₁ bN₁
  rw [natCard_quotient_maximalIdeal_adicCompletionIntegers_eq_absNorm 𝔭 hπ₀] at hcard_dvr
  have hcard_pos : 0 < Nat.card (splitDVRFiber R₀ ℓ₀ v₁ N₁) := by
    rw [hcard_dvr]
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    rw [zero_mul, pow_zero]
    exact Nat.one_pos
  have : Finite (splitDVRFiber R₀ ℓ₀ v₁ N₁) := Nat.finite_of_card_ne_zero hcard_pos.ne'
  exact ⟨Finite.of_equiv _ eqv.symm, (Nat.card_congr eqv).trans hcard_dvr⟩

end SplitLocalFibers


end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.SplitProjectionFibers
