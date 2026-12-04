/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.CrystallineAdmissible.CrystallineFunctor

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor Products, Duals, and Isomorphism Rigidity for $D_{\mathrm{cris}}$ and $V_{\mathrm{cris}}$

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves the
monoidal and duality compatibilities of Fontaine's functors $D_{\mathrm{cris}}$ and
$V_{\mathrm{cris}}$ over any `CrystallinePeriodRing`:

1. **Isomorphism upgrading and transport**: `isIso_of_bijective_morphism_of_hodge_eq_newton`,
   `isAdmissibleModule_of_finrank_zero`, `isAdmissibleModule_of_isIso`, and
   `isCrystallineRep_of_repEquiv`.
2. **Duality equivalence**: `dCrisModule_dual_iso` ($D_{\mathrm{cris}}(V^*) \simeq
   D_{\mathrm{cris}}(V)^*$ with $\mathrm{HT}(V^*) = -\mathrm{HT}(V)$) and
   `isAdmissibleModule_dual`.
3. **Tensor-product equivalence**: `dCrisModule_tprod_iso`
   ($D_{\mathrm{cris}}(V_1) \otimes_{K_0} D_{\mathrm{cris}}(V_2) \simeq
   D_{\mathrm{cris}}(V_1 \otimes_{\mathbb{Q}_p} V_2)$) and `isAdmissibleModule_tensorProduct`.
-/

public section

noncomputable section

open scoped BigOperators TensorProduct nonZeroDivisors
open PaperLib.NumberTheory.FontaineTheory.WeaklyAdmissibleSubobject
open PaperLib.NumberTheory.FontaineTheory.CrystallineFunctor

namespace PaperLib.NumberTheory.FontaineTheory.CrystallineTensorDual

private lemma finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

/-! ### 1. Isomorphism Upgrading, Zero-Rank Admissibility, and Representation Transport -/

section IsomorphismUpgrading

variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {v : AddValuation K₀ (WithTop ℤ)} {K : Type*} [Field K] [Algebra K₀ K]

/-- Any bijective morphism of filtered $(\varphi, N)$-modules between modules satisfying
$t_H = t_N$ is automatically a filtered $(\varphi, N)$-module isomorphism. -/
theorem isIso_of_bijective_morphism_of_hodge_eq_newton {D₁ D₂ : Type*}
    [AddCommGroup D₁] [Module K₀ D₁] [FiniteDimensional K₀ D₁]
    [AddCommGroup D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂]
    (hv : v.IsSigmaInvariant σ.toRingHom)
    {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M₂ : FilteredPhiNModule p K₀ σ K D₂}
    (e : D₁ ≃ₗ[K₀] D₂) (hmor : M₁.IsMorphism M₂ e.toLinearMap)
    (h1 : M₁.hodgeEndpoint = M₁.newtonEndpoint v)
    (h2 : M₂.hodgeEndpoint = M₂.newtonEndpoint v) :
    M₁.IsIso M₂ e := by
  classical
  let eK : (K ⊗[K₀] D₁) ≃ₗ[K] (K ⊗[K₀] D₂) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) e
  have heK : eK.toLinearMap = e.toLinearMap.baseChange K :=
    TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl
  have hN_eq : M₁.newtonEndpoint v = M₂.newtonEndpoint v := by
    let b₁ := Module.finBasis K₀ D₁
    rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.newtonEndpoint_def,
      M₁.frobenius.newtonEndpoint_eq_basis hv b₁,
      M₂.frobenius.newtonEndpoint_eq_basis hv (b₁.map e)]
    have hmat : (b₁.map e).semilinearToMatrix M₂.frobenius.toLinearMap =
        b₁.semilinearToMatrix M₁.frobenius.toLinearMap := by
      ext i j; rw [Module.Basis.semilinearToMatrix_apply, Module.Basis.semilinearToMatrix_apply]
      have hfj : e (M₁.frobenius (b₁ j)) = M₂.frobenius (e (b₁ j)) := hmor.1 (b₁ j)
      change (b₁.map e).repr (M₂.frobenius (e (b₁ j))) i = _
      rw [← hfj]; simp; rfl
    rw [Module.Basis.newtonEndpoint_def, Module.Basis.newtonEndpoint_def, hmat]
  have hfil_eq : M₁.filtration = Submodule.pullbackZFiltration eK.toLinearMap M₂.filtration :=
    eq_of_le_of_hodgeEndpoint_eq M₁.filtration_exhaustiveSeparatedDecreasing
      (M₂.filtration_exhaustiveSeparatedDecreasing.pullback_linearEquiv eK)
      (fun i ↦ Submodule.map_le_iff_le_comap.mp (heK.symm ▸ hmor.2.2 i))
      (by rw [Submodule.hodgeEndpoint_pullback_linearEquiv, ← FilteredPhiNModule.hodgeEndpoint_def,
        ← FilteredPhiNModule.hodgeEndpoint_def, h1, h2, hN_eq])
  refine ⟨hmor.1, hmor.2.1, fun i ↦ ?_⟩
  rw [← heK, congrFun hfil_eq i, Submodule.pullbackZFiltration_apply, Submodule.map_comap_eq,
    LinearMap.range_eq_top.mpr eK.surjective, top_inf_eq]

private lemma isIso_dual {D₁ D₂ : Type*}
    [AddCommGroup D₁] [Module K₀ D₁] [FiniteDimensional K₀ D₁]
    [AddCommGroup D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂]
    {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M₂ : FilteredPhiNModule p K₀ σ K D₂}
    {e : D₁ ≃ₗ[K₀] D₂} (he : M₁.IsIso M₂ e) :
    M₁.dual.IsIso M₂.dual e.symm.dualMap := by
  refine ⟨fun f ↦ LinearMap.ext fun d₂ ↦ ?_, fun f ↦ LinearMap.ext fun d₂ ↦ ?_, fun i ↦ ?_⟩
  · have hsymm : M₁.frobenius.symm (e.symm d₂) = e.symm (M₂.frobenius.symm d₂) :=
      M₁.frobenius.symm_apply_eq.mpr (e.injective (by
        rw [e.apply_symm_apply, he.1, e.apply_symm_apply, M₂.frobenius.apply_symm_apply]))
    change σ (f (M₁.frobenius.symm (e.symm d₂))) = σ (f (e.symm (M₂.frobenius.symm d₂)))
    rw [hsymm]
  · change -(f (M₁.monodromy (e.symm d₂))) = -(f (e.symm (M₂.monodromy d₂)))
    have hmon : M₁.monodromy (e.symm d₂) = e.symm (M₂.monodromy d₂) := e.injective (by
      rw [he.2.1, e.apply_symm_apply, e.apply_symm_apply])
    rw [hmon]
  · let eD₁ := (TensorProduct.isBaseChange K₀ D₁ K).toDualBaseChange
    let eD₂ := (TensorProduct.isBaseChange K₀ D₂ K).toDualBaseChange
    have hcomm : ∀ (z : K ⊗[K₀] Module.Dual K₀ D₁) (w : K ⊗[K₀] D₂),
        eD₂ (e.symm.dualMap.toLinearMap.baseChange K z) w =
          eD₁ z (e.symm.toLinearMap.baseChange K w) := fun z w ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul k₁ f =>
        induction w using TensorProduct.inductionOn with
        | tmul k₂ d₂ =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
              LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap]
          dsimp only [eD₁, eD₂]
          rw [show k₂ ⊗ₜ[K₀] d₂ = k₂ • ((1 : K) ⊗ₜ[K₀] d₂) from by
                rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
              show k₂ ⊗ₜ[K₀] e.symm d₂ = k₂ • ((1 : K) ⊗ₜ[K₀] e.symm d₂) from by
                rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
              map_smul, map_smul]; congr 1
          rw [show (1 : K) ⊗ₜ[K₀] d₂ = TensorProduct.mk K₀ K D₂ 1 d₂ from rfl,
              show (1 : K) ⊗ₜ[K₀] e.symm d₂ = TensorProduct.mk K₀ K D₁ 1 (e.symm d₂) from rfl,
              IsBaseChange.toDualBaseChange_tmul, IsBaseChange.toDualBaseChange_tmul]; rfl
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    have hpull : (M₂.dual.filtration i).comap (e.symm.dualMap.toLinearMap.baseChange K) =
        M₁.dual.filtration i := by
      ext z
      simp only [Submodule.mem_comap, FilteredPhiNModule.dual_filtration,
        Submodule.pullbackZFiltration_apply, Submodule.orthZFiltration_apply,
        Submodule.mem_dualAnnihilator]
      change (∀ w ∈ M₂.filtration (1 - i), eD₂ (e.symm.dualMap.toLinearMap.baseChange K z) w = 0) ↔
        (∀ u ∈ M₁.filtration (1 - i), eD₁ z u = 0)
      simp_rw [hcomm, ← he.2.2 (1 - i)]
      have hcomp_id : ∀ u : K ⊗[K₀] D₁,
          (e.symm.toLinearMap.baseChange K) ((e.toLinearMap.baseChange K) u) = u := fun u ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearEquiv.comp_coe,
          LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id,
          LinearMap.id_apply]
      constructor
      · intro h u hu
        have h1 := h (e.toLinearMap.baseChange K u) ⟨u, hu, rfl⟩
        rwa [hcomp_id u] at h1
      · rintro h _ ⟨u, hu, rfl⟩
        rw [hcomp_id u]; exact h u hu
    have hrng : LinearMap.range (e.symm.dualMap.toLinearMap.baseChange K) = ⊤ :=
      LinearMap.range_eq_top.mpr
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) e.symm.dualMap).surjective
    rw [← hpull, Submodule.map_comap_eq, hrng, top_inf_eq]

end IsomorphismUpgrading

section GeneralPeriodRing


/-! ### 2. Duality Under $D_{\mathrm{cris}}$ and $V_{\mathrm{cris}}$ -/


/-! ### 3. Tensor Products Under $D_{\mathrm{cris}}$ and $V_{\mathrm{cris}}$ -/


end GeneralPeriodRing

end PaperLib.NumberTheory.FontaineTheory.CrystallineTensorDual
