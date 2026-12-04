/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.CauchyHingeMajorant
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Chow Modularity and Non-Holomorphic BHKRY Eisenstein–Cuspidal Decomposition

Develops holomorphic Borcherds modularity for special-cycle generating series (`c₁ = 0`) and
fixed-archimedean-fiber non-holomorphic BHKRY decompositions `Φ = Φ_hol + Φ_arch` (`c₁ ≠ 0`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Holomorphic arithmetic Chow modularity (`c₁ = 0`)**: `IsModularCycleGeneratingSeries`,
   `cycleModularFormLinearMap`, Borcherds' dual cycle-relation criterion, `modularCycleSubmodule`,
   Chow functoriality, finite-dimensionality, `1`-cusp cuspidality, and uniform Petersson/Bessel/
   Hecke bounds for holomorphic divisor power sums `c_E * twistedDivisorPowerSum χ r m`.
2. **Non-holomorphic BHKRY `C⁰` decomposition and fixed-archimedean-fiber modularity (`c₁ ≠ 0`)**:
   `NonHolomorphicBhkryForm Γ k h` is an abstract `C⁰` weight-`k` `Γ`-slash-invariant decomposition
   interface (`Φ = Φ_hol + Φ_arch`, imposing no `C^∞`/real-analyticity or hyperbolic Laplacian
   equation, distinct from harmonic weak Maass forms / Kudla incoherent Eisenstein derivatives).
   Fixing a linear archimedean family `A` in `IsNonHolomorphicBhkryGeneratingSeries Γ k h A Z`
   (`Φ.archPart = A ℓ`) restores genuine modularity selectivity: uniqueness of `Φ_ℓ`, exact `A = 0`
   equivalence on `1`-cusp subgroups, affine torsor over `modularCycleSubmodule`, `SL(2, ℤ)`
   finite-dimensionality and weight-`< 12` / weight-`4` rigidity, and direct consumption in
   `nonHolomorphic_bhkryGeneratingSeries_eisensteinLogDeriv_cusp_hecke_bound`.
3. **`C⁰` cutoff incomplete `SL(2, ℤ)` Poincaré reference lift and closed witnesses**:
   `exists_poincareNonHolomorphicBhkryForm` (certifying `archPart = 0` on `Im(τ) ≥ 2`),
   `exists_eisensteinLogDerivBhkryForm`, strict non-holomorphicity (`¬ MDiff`) at `c₁ = 1` in
   weights `4, 12`, `δ_{m,2}` refutation in both `A = 0` and weight-`4` `c₁ = 1` fibers, and
   closed `0`-binder `SL(2, ℤ)` witnesses in both regimes.

## References

* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, Astérisque **421** (2020).
* R. E. Borcherds, Duke Math. J. **97** (1999), 219–233; S. S. Kudla, Ann. of Math. **146** (1997).
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., AMS GSM **53** (2002), Ch. 3.
-/

public noncomputable section

open Filter Finset Function ModularForm UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
/-! ### 1. Arithmetic Chow Linear Functional Modularity and Canonical Modular Map -/
section CycleModularity
/-- A formal cycle or arithmetic Chow generating series `Z(q) = Z(0) + ∑_{m ≥ 1} Z(m) q^m` valued
in a `ℂ`-vector space `CH` is modular of weight `k` and period `h` for `Γ` if for every linear
functional `ℓ : CH →ₗ[ℂ] ℂ` there exists a weight-`k` modular form `ϕ_ℓ : ModularForm Γ k` whose
`h`-periodic `q`-expansion coefficients match `ℓ (Z m)` for all `m ≥ 0`. -/
@[expose] def IsModularCycleGeneratingSeries
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) (k : ℤ) (h : ℝ)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] (Z : ℕ → CH) : Prop :=
  ∀ ℓ : CH →ₗ[ℂ] ℂ, ∃ ϕ : ModularForm Γ k,
    ∀ m : ℕ, (UpperHalfPlane.qExpansion h ϕ).coeff m = ℓ (Z m)
variable {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ}
variable {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
/-- Definitional characterization of `IsModularCycleGeneratingSeries` separating the constant term
`ℓ (Z 0)` at `m = 0` and the positive-index cycle pairings `ℓ (Z m)` for `m ≥ 1`. -/
theorem isModularCycleGeneratingSeries_iff_const_and_pos
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) (k : ℤ) (h : ℝ) (Z : ℕ → CH) :
    IsModularCycleGeneratingSeries Γ k h Z ↔
      ∀ ℓ : CH →ₗ[ℂ] ℂ, ∃ ϕ : ModularForm Γ k,
        (UpperHalfPlane.qExpansion h ϕ).coeff 0 = ℓ (Z 0) ∧
          ∀ m ≥ 1, (UpperHalfPlane.qExpansion h ϕ).coeff m = ℓ (Z m) := by
  refine forall_congr' fun ℓ ↦ exists_congr fun ϕ ↦ ⟨fun hϕ ↦ ⟨hϕ 0, fun m _ ↦ hϕ m⟩, ?_⟩
  rintro ⟨h0, hpos⟩ (_ | m); exacts [h0, hpos (m + 1) (Nat.succ_pos m)]
/-- **Uniqueness of the Modular Realization**: for any positive strict period `h ∈ Γ.strictPeriods`,
the modular form `ϕ_ℓ : ModularForm Γ k` realizing `ℓ ∘ Z` is uniquely determined. -/
theorem existsUnique_modularForm_of_isModularCycleGeneratingSeries
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z) (ℓ : CH →ₗ[ℂ] ℂ) :
    ∃! ϕ : ModularForm Γ k, ∀ m : ℕ, (UpperHalfPlane.qExpansion h ϕ).coeff m = ℓ (Z m) := by
  obtain ⟨ϕ, hϕ⟩ := hZ ℓ
  exact ⟨ϕ, hϕ, fun ψ hψ ↦ ModularForm.qExpansion_injective hh hΓ (by ext m; rw [hψ m, hϕ m])⟩
/-- **Canonical Modular Realization Linear Map**: upgrades pointwise existence of `ϕ_ℓ` in
`IsModularCycleGeneratingSeries` to a `ℂ`-linear map `(CH →ₗ[ℂ] ℂ) →ₗ[ℂ] ModularForm Γ k`. -/
@[expose] def cycleModularFormLinearMap [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z) :
    (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] ModularForm Γ k where
  toFun ℓ := Classical.choose (hZ ℓ)
  map_add' ℓ₁ ℓ₂ := by
    set ϕ₁ : ModularForm Γ k := Classical.choose (hZ ℓ₁)
    set ϕ₂ : ModularForm Γ k := Classical.choose (hZ ℓ₂)
    set ϕ₁₂ : ModularForm Γ k := Classical.choose (hZ (ℓ₁ + ℓ₂))
    apply ModularForm.qExpansion_injective hh hΓ; ext m
    change (qExpansion h ϕ₁₂).coeff m = (qExpansion h (ϕ₁ + ϕ₂)).coeff m
    rw [Classical.choose_spec (hZ (ℓ₁ + ℓ₂)) m, ModularForm.qExpansion_add hh hΓ, map_add,
      Classical.choose_spec (hZ ℓ₁) m, Classical.choose_spec (hZ ℓ₂) m]; rfl
  map_smul' c ℓ := by
    set ϕ : ModularForm Γ k := Classical.choose (hZ ℓ)
    set ϕc : ModularForm Γ k := Classical.choose (hZ (c • ℓ))
    apply ModularForm.qExpansion_injective hh hΓ; ext m
    change (qExpansion h ϕc).coeff m = (qExpansion h (c • ϕ)).coeff m
    rw [Classical.choose_spec (hZ (c • ℓ)) m, ModularForm.qExpansion_smul hh hΓ,
      PowerSeries.coeff_smul, Classical.choose_spec (hZ ℓ) m]; rfl
@[simp] theorem qExpansion_coeff_cycleModularFormLinearMap [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (ℓ : CH →ₗ[ℂ] ℂ) (m : ℕ) :
    (UpperHalfPlane.qExpansion h (cycleModularFormLinearMap hh hΓ hZ ℓ)).coeff m = ℓ (Z m) :=
  Classical.choose_spec (hZ ℓ) m
/-- Characterization of `cycleModularFormLinearMap` by `q`-expansion coefficient matching. -/
theorem eq_cycleModularFormLinearMap_iff [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z) (ℓ : CH →ₗ[ℂ] ℂ)
    (ϕ : ModularForm Γ k) :
    ϕ = cycleModularFormLinearMap hh hΓ hZ ℓ ↔
      ∀ m : ℕ, (UpperHalfPlane.qExpansion h ϕ).coeff m = ℓ (Z m) :=
  ⟨fun h m ↦ h ▸ qExpansion_coeff_cycleModularFormLinearMap hh hΓ hZ ℓ m, fun h ↦
    ModularForm.qExpansion_injective hh hΓ (by
      ext m; rw [h m, qExpansion_coeff_cycleModularFormLinearMap])⟩
/-- At `i∞`, `cycleModularFormLinearMap hh hΓ hZ ℓ` tends to `ℓ (Z 0)` (`valueAtInfty`). -/
theorem tendsto_and_valueAtInfty_cycleModularFormLinearMap [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (ℓ : CH →ₗ[ℂ] ℂ) :
    Tendsto (cycleModularFormLinearMap hh hΓ hZ ℓ : ℍ → ℂ) atImInfty (𝓝 (ℓ (Z 0))) ∧
      UpperHalfPlane.valueAtInfty (cycleModularFormLinearMap hh hΓ hZ ℓ : ℍ → ℂ) = ℓ (Z 0) := by
  have ht := ModularFormClass.tendsto_atImInfty (cycleModularFormLinearMap hh hΓ hZ ℓ) hh hΓ
  rw [qExpansion_coeff_cycleModularFormLinearMap] at ht; exact ⟨ht, ht.limUnder_eq⟩
/-- **Borcherds Dual Cycle-Relation Criterion**: `∑_{m ∈ s} c(m) • Z(m) = 0` iff the corresponding
Fourier-coefficient functional vanishes on `cycleModularFormLinearMap hh hΓ hZ ℓ` for all `ℓ`. -/
theorem linear_combination_cycle_eq_zero_iff [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z) (s : Finset ℕ) (c : ℕ → ℂ) :
    ∑ m ∈ s, c m • Z m = 0 ↔
      ∀ ℓ : CH →ₗ[ℂ] ℂ,
        ∑ m ∈ s, c m *
          (UpperHalfPlane.qExpansion h (cycleModularFormLinearMap hh hΓ hZ ℓ)).coeff m = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ (∑ m ∈ s, c m • Z m)]
  refine forall_congr' fun ℓ ↦ ?_
  simp_rw [qExpansion_coeff_cycleModularFormLinearMap, map_sum, map_smul, smul_eq_mul]
/-- The cycle sequence `Z` vanishes iff `cycleModularFormLinearMap` is zero. -/
theorem cycle_eq_zero_iff_cycleModularFormLinearMap_eq_zero [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z) :
    Z = 0 ↔ cycleModularFormLinearMap hh hΓ hZ = 0 := by
  refine ⟨?_, fun hmap ↦ funext fun m ↦ ?_⟩
  · rintro rfl; ext ℓ τ
    have h0 : cycleModularFormLinearMap hh hΓ hZ ℓ = 0 :=
      ModularForm.qExpansion_injective hh hΓ (by ext m; simp [UpperHalfPlane.qExpansion_zero])
    simp [h0]
  · rw [Pi.zero_apply, ← Module.forall_dual_apply_eq_zero_iff ℂ (Z m)]; intro ℓ
    rw [← qExpansion_coeff_cycleModularFormLinearMap hh hΓ hZ ℓ m, hmap, LinearMap.zero_apply,
      FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]
end CycleModularity
/-! ### 2. Linear Closure, Chow Pushforwards/Pullbacks, and Finite-Dimensionality -/
section FunctorialityAndDimension
variable {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ}
variable {CH CH₁ CH₂ : Type*} [AddCommGroup CH] [Module ℂ CH]
variable [AddCommGroup CH₁] [Module ℂ CH₁] [AddCommGroup CH₂] [Module ℂ CH₂]
/-- The identically zero cycle sequence is modular for any `Γ`, `k`, and `h`. -/
theorem IsModularCycleGeneratingSeries.zero
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) (k : ℤ) (h : ℝ) :
    IsModularCycleGeneratingSeries Γ k h (0 : ℕ → CH) := fun _ ↦
  ⟨0, fun m ↦ by simp [UpperHalfPlane.qExpansion_zero]⟩
/-- Closure of `IsModularCycleGeneratingSeries` under addition of cycle families. -/
theorem IsModularCycleGeneratingSeries.add (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z₁ Z₂ : ℕ → CH} (h₁ : IsModularCycleGeneratingSeries Γ k h Z₁)
    (h₂ : IsModularCycleGeneratingSeries Γ k h Z₂) :
    IsModularCycleGeneratingSeries Γ k h (Z₁ + Z₂) := fun ℓ ↦ by
  obtain ⟨ϕ₁, hϕ₁⟩ := h₁ ℓ; obtain ⟨ϕ₂, hϕ₂⟩ := h₂ ℓ
  exact ⟨ϕ₁ + ϕ₂, fun m ↦ by
    rw [FunLike.coe_add, ModularForm.qExpansion_add hh hΓ, map_add, hϕ₁ m, hϕ₂ m, ← map_add]; rfl⟩
/-- Closure of `IsModularCycleGeneratingSeries` under negation of cycle families. -/
theorem IsModularCycleGeneratingSeries.neg (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z) :
    IsModularCycleGeneratingSeries Γ k h (-Z) := fun ℓ ↦ by
  obtain ⟨ϕ, hϕ⟩ := hZ ℓ
  exact ⟨-ϕ, fun m ↦ by
    rw [FunLike.coe_neg, ModularForm.qExpansion_neg hh hΓ, map_neg, hϕ m, ← map_neg]; rfl⟩
/-- Closure of `IsModularCycleGeneratingSeries` under subtraction of cycle families. -/
theorem IsModularCycleGeneratingSeries.sub (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z₁ Z₂ : ℕ → CH} (h₁ : IsModularCycleGeneratingSeries Γ k h Z₁)
    (h₂ : IsModularCycleGeneratingSeries Γ k h Z₂) :
    IsModularCycleGeneratingSeries Γ k h (Z₁ - Z₂) :=
  sub_eq_add_neg Z₁ Z₂ ▸ h₁.add hh hΓ (h₂.neg hh hΓ)
/-- Closure of `IsModularCycleGeneratingSeries` under `ℂ`-scalar multiplication. -/
theorem IsModularCycleGeneratingSeries.smul [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (c : ℂ) {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z) :
    IsModularCycleGeneratingSeries Γ k h (c • Z) := fun ℓ ↦ by
  obtain ⟨ϕ, hϕ⟩ := hZ ℓ
  exact ⟨c • ϕ, fun m ↦ by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul hh hΓ, PowerSeries.coeff_smul, hϕ m,
      ← map_smul]; rfl⟩
end FunctorialityAndDimension
/-- The `ℂ`-submodule of `ℕ → CH` consisting of modular cycle generating series. -/
@[expose] def modularCycleSubmodule
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ) {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (CH : Type*) [AddCommGroup CH] [Module ℂ CH] :
    Submodule ℂ (ℕ → CH) where
  carrier := {Z | IsModularCycleGeneratingSeries Γ k h Z}
  zero_mem' := IsModularCycleGeneratingSeries.zero Γ k h
  add_mem' h₁ h₂ := h₁.add hh hΓ h₂
  smul_mem' c _ hZ := hZ.smul hh hΓ c
section FunctorialityAndDimensionCont
variable {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ}
variable {CH CH₁ CH₂ : Type*} [AddCommGroup CH] [Module ℂ CH]
variable [AddCommGroup CH₁] [Module ℂ CH₁] [AddCommGroup CH₂] [Module ℂ CH₂]
@[simp] theorem mem_modularCycleSubmodule_iff [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} :
    Z ∈ modularCycleSubmodule Γ k hh hΓ CH ↔ IsModularCycleGeneratingSeries Γ k h Z := Iff.rfl
/-- Closure of `IsModularCycleGeneratingSeries` under arbitrary finite `ℂ`-linear combinations. -/
theorem IsModularCycleGeneratingSeries.sum_smul [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Z : ι → ℕ → CH)
    (hZ : ∀ i ∈ s, IsModularCycleGeneratingSeries Γ k h (Z i)) :
    IsModularCycleGeneratingSeries Γ k h (∑ i ∈ s, c i • Z i) :=
  (modularCycleSubmodule Γ k hh hΓ CH).sum_mem fun i hi ↦ (hZ i hi).smul hh hΓ (c i)
/-- **Functoriality Along Linear Chow Maps**: pushforward along `f : CH₁ →ₗ[ℂ] CH₂` preserves
`IsModularCycleGeneratingSeries`. -/
theorem IsModularCycleGeneratingSeries.comp_linearMap {Z : ℕ → CH₁}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z) (f : CH₁ →ₗ[ℂ] CH₂) :
    IsModularCycleGeneratingSeries Γ k h (fun m ↦ f (Z m)) := fun ℓ ↦ hZ (ℓ.comp f)
/-- Compatibility of `cycleModularFormLinearMap` with dual pullback along `f : CH₁ →ₗ[ℂ] CH₂`. -/
theorem cycleModularFormLinearMap_comp_linearMap [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH₁} (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (f : CH₁ →ₗ[ℂ] CH₂) (ℓ : CH₂ →ₗ[ℂ] ℂ) :
    cycleModularFormLinearMap hh hΓ (hZ.comp_linearMap f) ℓ =
      cycleModularFormLinearMap hh hΓ hZ (ℓ.comp f) :=
  (eq_cycleModularFormLinearMap_iff hh hΓ hZ (ℓ.comp f) _).mpr fun m ↦
    qExpansion_coeff_cycleModularFormLinearMap hh hΓ (hZ.comp_linearMap f) ℓ m
/-- **Injective Chow Pullback Reflection**: along injective `f : CH₁ →ₗ[ℂ] CH₂`, `f ∘ Z` is
modular in `CH₂` iff `Z` is modular in `CH₁`. -/
theorem isModularCycleGeneratingSeries_comp_iff_of_injective
    {f : CH₁ →ₗ[ℂ] CH₂} (hf : Function.Injective f) (Z : ℕ → CH₁) :
    IsModularCycleGeneratingSeries Γ k h (fun m ↦ f (Z m)) ↔
      IsModularCycleGeneratingSeries Γ k h Z := by
  refine ⟨fun hfZ ℓ₁ ↦ ?_, fun hZ ↦ hZ.comp_linearMap f⟩
  have hrange : LinearMap.range f.dualMap = ⊤ := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.ker_eq_bot.mpr hf,
      Submodule.dualAnnihilator_bot]
  obtain ⟨ℓ₂, rfl⟩ := LinearMap.range_eq_top.mp hrange ℓ₁; exact hfZ ℓ₂
/-- **Finite-Dimensionality for Finite-Dimensional Functional Families**: for finite-dimensional
`W ≤ CH →ₗ[ℂ] ℂ`, `W.map (cycleModularFormLinearMap ...)` has `finrank ≤ finrank ℂ W`. -/
theorem finiteDimensional_map_cycleModularFormLinearMap [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (W : Submodule ℂ (CH →ₗ[ℂ] ℂ)) [FiniteDimensional ℂ W] :
    FiniteDimensional ℂ (W.map (cycleModularFormLinearMap hh hΓ hZ)) ∧
      Module.finrank ℂ (W.map (cycleModularFormLinearMap hh hΓ hZ)) ≤ Module.finrank ℂ W := by
  let g := (cycleModularFormLinearMap hh hΓ hZ).comp W.subtype
  rw [show W.map (cycleModularFormLinearMap hh hΓ hZ) = LinearMap.range g by
    rw [LinearMap.range_comp, Submodule.range_subtype]]
  exact ⟨inferInstance, Nat.le.intro (LinearMap.finrank_range_add_finrank_ker g)⟩
/-- **Finite-Dimensionality for Finitely Indexed Functional Families**: any finite family
`L : ι → (CH →ₗ[ℂ] ℂ)` (`[Fintype ι]`) spans a modular-form subspace of `finrank ≤ card ι`. -/
theorem finiteDimensional_span_cycleModularFormLinearMap_of_fintype [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {ι : Type*} [Fintype ι] {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z) (L : ι → (CH →ₗ[ℂ] ℂ)) :
    FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun i ↦ cycleModularFormLinearMap hh hΓ hZ (L i))) ∧
      Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun i ↦ cycleModularFormLinearMap hh hΓ hZ (L i))) ≤
        Fintype.card ι := by
  classical
  let f := fun i ↦ cycleModularFormLinearMap hh hΓ hZ (L i)
  exact ⟨FiniteDimensional.span_of_finite ℂ (Set.finite_range f),
    (finrank_span_le_card (Set.range f)).trans (Set.toFinset_range f ▸ Finset.card_image_le)⟩
/-- **Finite-Dimensionality of Spanned Modular Forms for Finite-Dimensional `CH`**: when
`[FiniteDimensional ℂ CH]`, `LinearMap.range (cycleModularFormLinearMap ...)` has
`finrank ≤ Module.finrank ℂ CH`. -/
theorem finiteDimensional_range_cycleModularFormLinearMap [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) [FiniteDimensional ℂ CH] {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z) :
    FiniteDimensional ℂ (LinearMap.range (cycleModularFormLinearMap hh hΓ hZ)) ∧
      Module.finrank ℂ (LinearMap.range (cycleModularFormLinearMap hh hΓ hZ)) ≤
        Module.finrank ℂ CH :=
  ⟨inferInstance, (Nat.le.intro (LinearMap.finrank_range_add_finrank_ker _)).trans_eq
    (Module.Free.chooseBasis ℂ CH).toDualEquiv.symm.finrank_eq⟩
end FunctorialityAndDimensionCont
/-! ### 3. Holomorphic Eisenstein + Cuspidal Decomposition and Hecke Bounds (`c₁ = 0`) -/
section EisensteinCuspidalDecomposition
variable {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ}
variable {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
/-- Constant-term-subtracted remainder modular form `ϕ_ℓ - ℓ(Z₀) • E_k`. -/
@[expose] def eisensteinSubtractedCycleForm [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z) (E_k : ModularForm Γ k)
    (ℓ : CH →ₗ[ℂ] ℂ) : ModularForm Γ k :=
  cycleModularFormLinearMap hh hΓ hZ ℓ - ℓ (Z 0) • E_k
/-- When `(qExpansion h E_k).coeff 0 = 1`, `eisensteinSubtractedCycleForm` has vanishing constant
term, vanishes at `i∞`, and decays exponentially `O(exp(-2π im(τ) / h))`. -/
theorem isZeroAtImInfty_eisensteinSubtractedCycleForm [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    {E_k : ModularForm Γ k} (hE0 : (UpperHalfPlane.qExpansion h E_k).coeff 0 = 1) (ℓ : CH →ₗ[ℂ] ℂ) :
    (UpperHalfPlane.qExpansion h (eisensteinSubtractedCycleForm hh hΓ hZ E_k ℓ)).coeff 0 = 0 ∧
      IsZeroAtImInfty (eisensteinSubtractedCycleForm hh hΓ hZ E_k ℓ : ℍ → ℂ) ∧
      ((eisensteinSubtractedCycleForm hh hΓ hZ E_k ℓ : ℍ → ℂ) =O[atImInfty]
        fun τ ↦ Real.exp (-2 * Real.pi * τ.im / h)) := by
  set Δ := eisensteinSubtractedCycleForm hh hΓ hZ E_k ℓ
  have hc0 : (UpperHalfPlane.qExpansion h Δ).coeff 0 = 0 := by
    dsimp only [Δ, eisensteinSubtractedCycleForm]
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub hh hΓ, FunLike.coe_smul,
      ModularForm.qExpansion_smul hh hΓ, map_sub, PowerSeries.coeff_smul,
      qExpansion_coeff_cycleModularFormLinearMap, hE0, smul_eq_mul, mul_one, sub_self]
  have hzero : IsZeroAtImInfty (Δ : ℍ → ℂ) := by
    have ht := ModularFormClass.tendsto_atImInfty Δ hh hΓ; rwa [hc0] at ht
  have _ : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  exact ⟨hc0, hzero, hzero.exp_decay_atImInfty hh
    (SlashInvariantFormClass.periodic_comp_ofComplex Δ hΓ)
    (ModularFormClass.holo Δ) (ModularFormClass.bdd_at_infty Δ)⟩
/-- **`1`-Cusp Cuspidality Principle**: on `[Subsingleton (CuspOrbits Γ)]` containing `∞`,
vanishing at `i∞` implies `ModularForm.IsCuspForm`. -/
theorem isCuspForm_of_isZeroAtImInfty_of_subsingleton_cuspOrbits [Γ.HasDetOne]
    [hinf_fact : Fact (IsCusp OnePoint.infty Γ)] [Subsingleton (CuspOrbits Γ)]
    (f : ModularForm Γ k) (hf : IsZeroAtImInfty (f : ℍ → ℂ)) : ModularForm.IsCuspForm f := by
  rw [ModularForm.isCuspForm_iff]; intro c hc
  obtain ⟨γ, hγ⟩ := Quotient.exact (Subsingleton.elim (⟦⟨c, hc⟩⟧ : CuspOrbits Γ)
    ⟦⟨OnePoint.infty, mem_cuspsSubMulAction.mpr hinf_fact.out⟩⟧)
  rw [OnePoint.isZeroAt_iff (congrArg Subtype.val hγ),
    SlashInvariantFormClass.slash_action_eq f γ.1 γ.2]; exact hf
/-- The full modular group `𝒮ℒ = SL(2, ℤ)` has a single cusp orbit. -/
theorem subsingleton_cuspOrbits_SL2Z : Subsingleton (CuspOrbits 𝒮ℒ) := by
  refine ⟨Quotient.ind₂ fun a b ↦ ?_⟩
  obtain ⟨γa, hγa⟩ := isCusp_SL2Z_iff'.mp a.2; obtain ⟨γb, hγb⟩ := isCusp_SL2Z_iff'.mp b.2
  refine Quotient.sound ⟨⟨Matrix.SpecialLinearGroup.mapGL ℝ (γa * γb⁻¹), ⟨γa * γb⁻¹, rfl⟩⟩,
    Subtype.ext ?_⟩
  change Matrix.SpecialLinearGroup.mapGL ℝ (γa * γb⁻¹) • b.1 = a.1
  rw [hγb, ← mul_smul, ← map_mul, mul_assoc, inv_mul_cancel, mul_one, hγa.symm]
/-- **Canonical `1`-Cusp Eisenstein + Cusp-Form Decomposition**: on `[Subsingleton (CuspOrbits Γ)]`
with normalized `E_k`, every `ϕ_ℓ` splits uniquely as `ℓ(Z₀) • E_k + S_ℓ.toModularFormₗ`. -/
theorem existsUnique_cuspForm_decomp_of_one_cusp [Γ.HasDetOne] [Subsingleton (CuspOrbits Γ)]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z) {E_k : ModularForm Γ k}
    (hE0 : (UpperHalfPlane.qExpansion h E_k).coeff 0 = 1) (ℓ : CH →ₗ[ℂ] ℂ) :
    ∃! S_ℓ : CuspForm Γ k,
      cycleModularFormLinearMap hh hΓ hZ ℓ = ℓ (Z 0) • E_k + CuspForm.toModularFormₗ S_ℓ := by
  have _ : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  obtain ⟨S_ℓ, hS_ℓ⟩ := isCuspForm_of_isZeroAtImInfty_of_subsingleton_cuspOrbits
    (eisensteinSubtractedCycleForm hh hΓ hZ E_k ℓ)
    (isZeroAtImInfty_eisensteinSubtractedCycleForm hh hΓ hZ hE0 ℓ).2.1
  have hmain : cycleModularFormLinearMap hh hΓ hZ ℓ =
      ℓ (Z 0) • E_k + CuspForm.toModularFormₗ S_ℓ := by
    rw [hS_ℓ]; dsimp only [eisensteinSubtractedCycleForm]; abel
  exact ⟨S_ℓ, hmain, fun S' hS' ↦
    CuspForm.toModularFormₗ_injective (add_left_cancel (hS'.symm.trans hmain))⟩
/-- **Exact Holomorphic Fourier Degree Splitting**: whenever `ϕ_ℓ = E_ℓ + S_ℓ` with `S_ℓ` a cusp
form, `ℓ (Z 0) = a_{E_ℓ}(0)` and `ℓ (Z m) = a_{E_ℓ}(m) + a_{S_ℓ}(m)` for all `m : ℕ`. -/
theorem cycle_pairing_eq_eisenstein_add_cusp [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z) (ℓ : CH →ₗ[ℂ] ℂ)
    (E_ℓ : ModularForm Γ k) {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (S_ℓ : F)
    (hdecomp : (cycleModularFormLinearMap hh hΓ hZ ℓ : ℍ → ℂ) = (E_ℓ : ℍ → ℂ) + (S_ℓ : ℍ → ℂ)) :
    ℓ (Z 0) = (UpperHalfPlane.qExpansion h E_ℓ).coeff 0 ∧
      ∀ m : ℕ, ℓ (Z m) =
        (UpperHalfPlane.qExpansion h E_ℓ).coeff m + (UpperHalfPlane.qExpansion h S_ℓ).coeff m := by
  have hall : ∀ m : ℕ, ℓ (Z m) =
      (qExpansion h E_ℓ).coeff m + (qExpansion h S_ℓ).coeff m := fun m ↦ by
    rw [← qExpansion_coeff_cycleModularFormLinearMap hh hΓ hZ ℓ m, hdecomp,
      ModularForm.qExpansion_add hh hΓ E_ℓ S_ℓ, map_add]
  exact ⟨by rw [hall 0, CuspFormClass.qExpansion_coeff_zero S_ℓ hh hΓ, add_zero], hall⟩
private theorem exists_uniform_cuspForm_petersson_bessel_hecke_bounds {k : ℕ}
    [Γ.IsArithmetic] {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ (k : ℤ)] (S : F)
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    ∃ B_pet C_cusp : ℝ, 0 ≤ B_pet ∧ 0 ≤ C_cusp ∧
      (∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ) S S τ‖ ≤ B_pet) ∧
      (∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, ‖(UpperHalfPlane.qExpansion h S).coeff m‖ ^ 2 ≤
        C_cusp * (M : ℝ) ^ k) ∧
      (∀ m ≥ 1, ‖(UpperHalfPlane.qExpansion h S).coeff m‖ ≤
        Real.sqrt C_cusp * (m : ℝ) ^ ((k : ℝ) / 2)) := by
  obtain ⟨B₀, hB₀⟩ := CuspFormClass.petersson_bounded_left (k : ℤ) Γ S S
  obtain ⟨C₀, hC₀⟩ :=
    CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods S hh hΓ
  set C_cusp : ℝ := max C₀ 0 * (2 : ℝ) ^ k
  have hC_nn : 0 ≤ C_cusp := by positivity
  have hbessel : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, ‖(qExpansion h S).coeff m‖ ^ 2 ≤
      C_cusp * (M : ℝ) ^ k := fun M ↦ by
    rcases eq_or_ne M 0 with rfl | hM0
    · simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty]; positivity
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hM0)
      exact (((Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)) fun _ _ _ ↦ sq_nonneg _).trans
        ((hC₀ (M + 1)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (show ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) by push_cast; linarith) k)
          (le_max_right _ _))).trans_eq (by dsimp [C_cusp]; ring)
  refine ⟨max B₀ 0, C_cusp, le_max_right _ _, hC_nn, fun τ ↦ (hB₀ τ).trans (le_max_left _ _),
    hbessel, fun m hm ↦ (abs_le_of_sq_le_sq' ?_ (by positivity)).2⟩
  rw [mul_pow, Real.sq_sqrt hC_nn, ← Real.rpow_mul_natCast (Nat.cast_pos.mpr hm).le,
    show (k : ℝ) / 2 * (2 : ℕ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact (Finset.single_le_sum (f := fun n ↦ ‖(qExpansion h S).coeff n‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)).trans (hbessel m)
/-- **Holomorphic Eisenstein + Cuspidal Degree Splitting (`c₁ = 0`)**: when `ϕ_ℓ = E_ℓ + S_ℓ` has
Eisenstein coefficients `c_E * twistedDivisorPowerSum χ r m` (`m ≥ 1`) and `S_ℓ` is a weight-`k`
cusp form on `[Γ.IsArithmetic]`, `ℓ (Z m)` splits with uniform Petersson, Bessel, Hecke bounds. -/
theorem cycle_pairing_twistedDivisorPowerSum_hecke_bound {k : ℕ}
    [Γ.IsArithmetic] [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ (k : ℤ) h Z) (ℓ : CH →ₗ[ℂ] ℂ)
    (E_ℓ : ModularForm Γ (k : ℤ)) {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ (k : ℤ)]
    (S_ℓ : F)
    (hdecomp : (cycleModularFormLinearMap hh hΓ hZ ℓ : ℍ → ℂ) = (E_ℓ : ℍ → ℂ) + (S_ℓ : ℍ → ℂ))
    (χ : ℕ →* ℂ) (c_E : ℂ) (r : ℕ)
    (hE_coeff : ∀ m ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ).coeff m = c_E * twistedDivisorPowerSum χ r m) :
    (∀ m ≥ 1, ℓ (Z m) =
        c_E * twistedDivisorPowerSum χ r m + (UpperHalfPlane.qExpansion h S_ℓ).coeff m) ∧
      ∃ B_pet C_cusp : ℝ, 0 ≤ B_pet ∧ 0 ≤ C_cusp ∧
        (∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ)
          ((cycleModularFormLinearMap hh hΓ hZ ℓ : ℍ → ℂ) - E_ℓ)
          ((cycleModularFormLinearMap hh hΓ hZ ℓ : ℍ → ℂ) - E_ℓ) τ‖ ≤ B_pet) ∧
        (∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M,
          ‖ℓ (Z m) - c_E * twistedDivisorPowerSum χ r m‖ ^ 2 ≤ C_cusp * (M : ℝ) ^ k) ∧
        (∀ m ≥ 1, ‖ℓ (Z m) - c_E * twistedDivisorPowerSum χ r m‖ ≤
          Real.sqrt C_cusp * (m : ℝ) ^ ((k : ℝ) / 2)) := by
  have hm_eq : ∀ m ≥ 1, ℓ (Z m) = c_E * twistedDivisorPowerSum χ r m + (qExpansion h S_ℓ).coeff m :=
    fun m hm ↦ by rw [(cycle_pairing_eq_eisenstein_add_cusp hh hΓ hZ ℓ E_ℓ S_ℓ hdecomp).2 m,
      hE_coeff m hm]
  obtain ⟨B_pet, C_cusp, hB0, hC0, hpet, hbessel, hhecke⟩ :=
    exists_uniform_cuspForm_petersson_bessel_hecke_bounds S_ℓ hh hΓ
  refine ⟨hm_eq, B_pet, C_cusp, hB0, hC0,
    by simpa only [(show ((cycleModularFormLinearMap hh hΓ hZ ℓ : ℍ → ℂ) - E_ℓ) = S_ℓ by
      rw [hdecomp, add_sub_cancel_left])] using hpet,
    fun M ↦ (Finset.sum_congr rfl fun m hm ↦ by
      rw [hm_eq m (Finset.mem_Icc.mp hm).1, add_sub_cancel_left]).trans_le (hbessel M),
    fun m hm ↦ by rw [hm_eq m hm, add_sub_cancel_left]; exact hhecke m hm⟩
end EisensteinCuspidalDecomposition
/-! ### 4. Non-Holomorphic BHKRY Generating Series (`Φ = Φ_hol + Φ_arch`) -/
section NonHolomorphicBhkrySeries
/-- Normalized horizontal-line `m`-th Fourier integral at height `y > 0` and period `h`. -/
@[expose] def horizFourierCoeff (h : ℝ) (f : ℍ → ℂ) (m : ℕ) (y : ℝ) : ℂ :=
  if hy : 0 < y then
    1 / (h : ℂ) * ∫ u in (0 : ℝ)..h,
      1 / Function.Periodic.qParam h ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m *
        f ⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩
  else 0
private lemma horizFourierCoeff_pos {h : ℝ} (f : ℍ → ℂ) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    horizFourierCoeff h f m y = 1 / (h : ℂ) * ∫ u in (0 : ℝ)..h,
      1 / Function.Periodic.qParam h ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m *
        f ⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩ := by
  simp only [horizFourierCoeff, hy, ↓reduceDIte]
private lemma horizFourierCoeff_add {h : ℝ} {f g : ℍ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (m : ℕ) (y : ℝ) :
    horizFourierCoeff h (f + g) m y = horizFourierCoeff h f m y + horizFourierCoeff h g m y := by
  by_cases hy : 0 < y
  · rw [horizFourierCoeff_pos _ _ hy, horizFourierCoeff_pos _ _ hy, horizFourierCoeff_pos _ _ hy,
      ← mul_add]; congr 1; simp only [Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add
      ((by fun_prop (disch := simp [Function.Periodic.qParam_ne_zero]) :
        Continuous _).intervalIntegrable 0 h)
      ((by fun_prop (disch := simp [Function.Periodic.qParam_ne_zero]) :
        Continuous _).intervalIntegrable 0 h)
  · simp [horizFourierCoeff, hy]
private lemma horizFourierCoeff_smul {h : ℝ} (c : ℂ) (f : ℍ → ℂ) (m : ℕ) (y : ℝ) :
    horizFourierCoeff h (c • f) m y = c * horizFourierCoeff h f m y := by
  by_cases hy : 0 < y
  · rw [horizFourierCoeff_pos _ _ hy, horizFourierCoeff_pos _ _ hy]
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, intervalIntegral.integral_const_mul]
    ring
  · simp [horizFourierCoeff, hy]
private lemma horizFourierCoeff_zero (h : ℝ) (m : ℕ) (y : ℝ) :
    horizFourierCoeff h (0 : ℍ → ℂ) m y = 0 := by
  by_cases hy : 0 < y <;> simp [horizFourierCoeff, hy]
private lemma tendsto_atImInfty_of_hol {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) h) (hhol : MDiff f)
    (hbdd : IsBoundedAtImInfty f) : Tendsto f atImInfty (𝓝 ((qExpansion h f).coeff 0)) := by
  simpa using tendsto_atImInfty_of_hasSum_qExpansion hh (hasSum_qExpansion hh hper hhol hbdd)

/-- **Abstract `C⁰` Non-Holomorphic BHKRY Asymptotic Decomposition** (`Φ = Φ_hol + Φ_arch`) of
weight `k` and period `h` for `Γ`: a continuous weight-`k` `Γ`-slash-invariant function splitting
into an `h`-periodic holomorphic `q`-series `holPart` plus an archimedean tail `archPart` vanishing
at `i∞` and in every positive horizontal Fourier mode (imposing no `C^∞`/real-analyticity or
hyperbolic Laplacian equation `Δ_k Φ = 0`, distinct from harmonic weak Maass forms / Kudla
incoherent Eisenstein derivatives; modularity selectivity is enforced by fixing the archimedean
fiber `A` in `IsNonHolomorphicBhkryGeneratingSeries`). -/
structure NonHolomorphicBhkryForm
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) (k : ℤ) (h : ℝ) where
  /-- Underlying weight-`k` `Γ`-slash-invariant modular function `Φ`. -/
  toSlashInvariantForm : SlashInvariantForm Γ k
  /-- Continuity of `Φ` on `ℍ`. -/
  continuous_toFun : Continuous toSlashInvariantForm
  /-- Holomorphic finite-height `q`-series part `Φ_hol : ℍ → ℂ`. -/
  holPart : ℍ → ℂ
  /-- Archimedean non-holomorphic tail `Φ_arch : ℍ → ℂ`. -/
  archPart : ℍ → ℂ
  /-- Exact additive splitting `Φ(τ) = Φ_hol(τ) + Φ_arch(τ)` on `ℍ`. -/
  decomp : ∀ τ : ℍ, toSlashInvariantForm τ = holPart τ + archPart τ
  /-- `h`-periodicity of `Φ_hol`. -/
  holPart_periodic : Function.Periodic (holPart ∘ UpperHalfPlane.ofComplex) h
  /-- Holomorphicity of `Φ_hol` on `ℍ`. -/
  holPart_mdiff : MDiff holPart
  /-- Boundedness of `Φ_hol` at `i∞`. -/
  holPart_bdd : IsBoundedAtImInfty holPart
  /-- Vanishing of `Φ_arch` at `i∞`. -/
  archPart_isZeroAtImInfty : IsZeroAtImInfty archPart
  /-- Vanishing of positive horizontal Fourier modes of `Φ_arch` as `Im(τ) → ∞`. -/
  archPart_horizFourier_tendsto_zero : ∀ m ≥ 1,
    Tendsto (fun y : ℝ ↦ horizFourierCoeff h archPart m y) atTop (𝓝 0)

namespace NonHolomorphicBhkryForm
variable {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ}
/-- Continuity of `holPart` on `ℍ`. -/
theorem continuous_holPart (Φ : NonHolomorphicBhkryForm Γ k h) : Continuous Φ.holPart :=
  Φ.holPart_mdiff.continuous
/-- Continuity of `archPart` on `ℍ`. -/
theorem continuous_archPart (Φ : NonHolomorphicBhkryForm Γ k h) : Continuous Φ.archPart :=
  (show Φ.archPart = fun τ ↦ Φ.toSlashInvariantForm τ - Φ.holPart τ from
    funext fun τ ↦ eq_sub_of_add_eq' (Φ.decomp τ).symm) ▸
    Φ.continuous_toFun.sub Φ.continuous_holPart
/-- Canonical embedding of any holomorphic `ModularForm Γ k` with `archPart = 0`. -/
@[expose] def ofModularForm (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (f : ModularForm Γ k) :
    NonHolomorphicBhkryForm Γ k h where
  toSlashInvariantForm := f.toSlashInvariantForm
  continuous_toFun := (ModularFormClass.holo f).continuous
  holPart := f; archPart := 0; decomp _ := by simp
  holPart_periodic := SlashInvariantFormClass.periodic_comp_ofComplex f hΓ
  holPart_mdiff := ModularFormClass.holo f
  holPart_bdd := have _ : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
    ModularFormClass.bdd_at_infty f
  archPart_isZeroAtImInfty := tendsto_const_nhds
  archPart_horizFourier_tendsto_zero _ _ := by simp [horizFourierCoeff_zero]
/-- The zero `NonHolomorphicBhkryForm Γ k h`. -/
@[expose] def zero (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) (k : ℤ) (h : ℝ) :
    NonHolomorphicBhkryForm Γ k h where
  toSlashInvariantForm := 0; continuous_toFun := continuous_const
  holPart := 0; archPart := 0; decomp _ := by simp
  holPart_periodic _ := rfl; holPart_mdiff := mdifferentiable_const
  holPart_bdd := Asymptotics.isBigO_zero _ _; archPart_isZeroAtImInfty := tendsto_const_nhds
  archPart_horizFourier_tendsto_zero _ _ := by simp [horizFourierCoeff_zero]
/-- Addition of `NonHolomorphicBhkryForm`s. -/
@[expose] def add (Φ₁ Φ₂ : NonHolomorphicBhkryForm Γ k h) : NonHolomorphicBhkryForm Γ k h where
  toSlashInvariantForm := Φ₁.toSlashInvariantForm + Φ₂.toSlashInvariantForm
  continuous_toFun := Φ₁.continuous_toFun.add Φ₂.continuous_toFun
  holPart := Φ₁.holPart + Φ₂.holPart; archPart := Φ₁.archPart + Φ₂.archPart
  decomp τ := by
    change Φ₁.toSlashInvariantForm τ + Φ₂.toSlashInvariantForm τ = _
    rw [Φ₁.decomp τ, Φ₂.decomp τ]; dsimp; ring
  holPart_periodic z := congrArg₂ (· + ·) (Φ₁.holPart_periodic z) (Φ₂.holPart_periodic z)
  holPart_mdiff := Φ₁.holPart_mdiff.add Φ₂.holPart_mdiff
  holPart_bdd := Φ₁.holPart_bdd.add Φ₂.holPart_bdd
  archPart_isZeroAtImInfty := Φ₁.archPart_isZeroAtImInfty.add Φ₂.archPart_isZeroAtImInfty
  archPart_horizFourier_tendsto_zero m hm := by
    simp_rw [horizFourierCoeff_add Φ₁.continuous_archPart Φ₂.continuous_archPart]
    simpa using (Φ₁.archPart_horizFourier_tendsto_zero m hm).add
      (Φ₂.archPart_horizFourier_tendsto_zero m hm)
/-- Scalar multiplication of a `NonHolomorphicBhkryForm` by `c : ℂ`. -/
@[expose] def smul [Γ.HasDetOne] (c : ℂ) (Φ : NonHolomorphicBhkryForm Γ k h) :
    NonHolomorphicBhkryForm Γ k h where
  toSlashInvariantForm := c • Φ.toSlashInvariantForm
  continuous_toFun := continuous_const.mul Φ.continuous_toFun
  holPart := c • Φ.holPart; archPart := c • Φ.archPart
  decomp τ := by change c * Φ.toSlashInvariantForm τ = _; rw [Φ.decomp τ]; dsimp; ring
  holPart_periodic z := congrArg (c * ·) (Φ.holPart_periodic z)
  holPart_mdiff := mdifferentiable_const.mul Φ.holPart_mdiff
  holPart_bdd := Φ.holPart_bdd.const_smul_left c
  archPart_isZeroAtImInfty := by
    change Tendsto (fun τ ↦ c * Φ.archPart τ) atImInfty (𝓝 0)
    simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul Φ.archPart_isZeroAtImInfty
  archPart_horizFourier_tendsto_zero m hm := by
    simp_rw [horizFourierCoeff_smul]
    simpa using (tendsto_const_nhds (x := c)).mul (Φ.archPart_horizFourier_tendsto_zero m hm)
@[simp] theorem holPart_smul [Γ.HasDetOne] (c : ℂ) (Φ : NonHolomorphicBhkryForm Γ k h) :
    (Φ.smul c).holPart = c • Φ.holPart := rfl
@[simp] theorem archPart_smul [Γ.HasDetOne] (c : ℂ) (Φ : NonHolomorphicBhkryForm Γ k h) :
    (Φ.smul c).archPart = c • Φ.archPart := rfl
/-- Adding a holomorphic `ModularForm Γ k` shifts `holPart` by `+ S` while preserving `archPart`. -/
@[expose] def addModularForm (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (Φ : NonHolomorphicBhkryForm Γ k h) (S : ModularForm Γ k) :
    NonHolomorphicBhkryForm Γ k h where
  toSlashInvariantForm := Φ.toSlashInvariantForm + S.toSlashInvariantForm
  continuous_toFun := Φ.continuous_toFun.add (ModularFormClass.holo S).continuous
  holPart := Φ.holPart + S; archPart := Φ.archPart
  decomp τ := by change Φ.toSlashInvariantForm τ + S τ = _; rw [Φ.decomp τ]; dsimp; ring
  holPart_periodic z := congrArg₂ (· + ·) (Φ.holPart_periodic z)
    (SlashInvariantFormClass.periodic_comp_ofComplex S hΓ z)
  holPart_mdiff := Φ.holPart_mdiff.add (ModularFormClass.holo S)
  holPart_bdd := have _ : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
    Φ.holPart_bdd.add (ModularFormClass.bdd_at_infty S)
  archPart_isZeroAtImInfty := Φ.archPart_isZeroAtImInfty
  archPart_horizFourier_tendsto_zero := Φ.archPart_horizFourier_tendsto_zero
/-- At `i∞`, `Φ` tends to `(UpperHalfPlane.qExpansion h Φ.holPart).coeff 0`. -/
theorem tendsto_atImInfty (hh : 0 < h) (Φ : NonHolomorphicBhkryForm Γ k h) :
    Tendsto (Φ.toSlashInvariantForm : ℍ → ℂ) atImInfty
      (𝓝 ((UpperHalfPlane.qExpansion h Φ.holPart).coeff 0)) := by
  rw [show (Φ.toSlashInvariantForm : ℍ → ℂ) = fun τ ↦ Φ.holPart τ + Φ.archPart τ from
    funext Φ.decomp]
  simpa only [add_zero] using
    (tendsto_atImInfty_of_hol hh Φ.holPart_periodic Φ.holPart_mdiff Φ.holPart_bdd).add
      Φ.archPart_isZeroAtImInfty
/-- **Asymptotic Horizontal Fourier Extraction**: for every `m ≥ 1`, `horizFourierCoeff h Φ m y`
converges as `y → ∞` to `(UpperHalfPlane.qExpansion h Φ.holPart).coeff m`. -/
theorem tendsto_horizFourierCoeff (hh : 0 < h) (Φ : NonHolomorphicBhkryForm Γ k h)
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun y : ℝ ↦ horizFourierCoeff h Φ.toSlashInvariantForm m y) atTop
      (𝓝 ((UpperHalfPlane.qExpansion h Φ.holPart).coeff m)) := by
  have hev : (fun y : ℝ ↦ horizFourierCoeff h Φ.toSlashInvariantForm m y) =ᶠ[atTop]
      fun y : ℝ ↦ (UpperHalfPlane.qExpansion h Φ.holPart).coeff m +
        horizFourierCoeff h Φ.archPart m y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [show (Φ.toSlashInvariantForm : ℍ → ℂ) = Φ.holPart + Φ.archPart from funext Φ.decomp,
      horizFourierCoeff_add Φ.continuous_holPart Φ.continuous_archPart m y,
      horizFourierCoeff_pos Φ.holPart m hy, ← UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral
        hh Φ.holPart_periodic Φ.holPart_mdiff Φ.holPart_bdd m hy]
  exact Tendsto.congr' hev.symm <| by
    simpa only [add_zero] using tendsto_const_nhds.add (Φ.archPart_horizFourier_tendsto_zero m hm)
private lemma holPart_eq_of_qExpansion_coeff_eq (hh : 0 < h)
    {Φ₁ Φ₂ : NonHolomorphicBhkryForm Γ k h}
    (hcoeff : ∀ m : ℕ, (qExpansion h Φ₁.holPart).coeff m = (qExpansion h Φ₂.holPart).coeff m) :
    Φ₁.holPart = Φ₂.holPart := by
  have hq : qExpansion h (Φ₁.holPart - Φ₂.holPart) = 0 := by
    rw [qExpansion_sub (analyticAt_cuspFunction_zero hh Φ₁.holPart_periodic
      Φ₁.holPart_mdiff Φ₁.holPart_bdd) (analyticAt_cuspFunction_zero hh Φ₂.holPart_periodic
      Φ₂.holPart_mdiff Φ₂.holPart_bdd)]; ext m; simp [hcoeff m]
  exact sub_eq_zero.mp <| (qExpansion_eq_zero_iff hh
    (fun z ↦ congrArg₂ (· - ·) (Φ₁.holPart_periodic z) (Φ₂.holPart_periodic z))
    (Φ₁.holPart_mdiff.sub Φ₂.holPart_mdiff) (Φ₁.holPart_bdd.sub Φ₂.holPart_bdd)).mp hq
/-- **Canonical Uniqueness of `holPart` and `archPart`**: equal total modular functions force
identical `holPart` and `archPart`. -/
theorem holPart_and_archPart_eq_of_toFun_eq (hh : 0 < h)
    {Φ₁ Φ₂ : NonHolomorphicBhkryForm Γ k h}
    (hfun : (Φ₁.toSlashInvariantForm : ℍ → ℂ) = Φ₂.toSlashInvariantForm) :
    Φ₁.holPart = Φ₂.holPart ∧ Φ₁.archPart = Φ₂.archPart := by
  have hhol := holPart_eq_of_qExpansion_coeff_eq hh fun m ↦ match m with
    | 0 => tendsto_nhds_unique (hfun ▸ Φ₁.tendsto_atImInfty hh) (Φ₂.tendsto_atImInfty hh)
    | m + 1 => tendsto_nhds_unique (hfun ▸ Φ₁.tendsto_horizFourierCoeff hh (Nat.succ_pos m))
        (Φ₂.tendsto_horizFourierCoeff hh (Nat.succ_pos m))
  refine ⟨hhol, funext fun τ ↦ ?_⟩
  have h1 := Φ₁.decomp τ; rw [congrFun hfun τ, congrFun hhol τ] at h1
  exact add_left_cancel (h1.symm.trans (Φ₂.decomp τ))
private lemma sub_toFun_eq_sub_holPart {Φ₁ Φ₂ : NonHolomorphicBhkryForm Γ k h}
    (harch : Φ₁.archPart = Φ₂.archPart) :
    ((Φ₁.toSlashInvariantForm - Φ₂.toSlashInvariantForm : SlashInvariantForm Γ k) : ℍ → ℂ) =
      Φ₁.holPart - Φ₂.holPart := funext fun τ ↦ by
  change Φ₁.toSlashInvariantForm τ - Φ₂.toSlashInvariantForm τ = Φ₁.holPart τ - Φ₂.holPart τ
  rw [Φ₁.decomp τ, Φ₂.decomp τ, congrFun harch τ]; ring
/-- **Archimedean Green-Function Matching (`1`-Cusp Modular Promotion)**: on `[Subsingleton
(CuspOrbits Γ)]`, matching `archPart` promotes `Φ₁ - Φ₂ = Φ₁.holPart - Φ₂.holPart` to a genuine
holomorphic `ModularForm Γ k`. -/
@[expose] def subToModularForm [Subsingleton (CuspOrbits Γ)] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (Φ₁ Φ₂ : NonHolomorphicBhkryForm Γ k h) (harch : Φ₁.archPart = Φ₂.archPart) :
    ModularForm Γ k where
  toSlashInvariantForm := Φ₁.toSlashInvariantForm - Φ₂.toSlashInvariantForm
  holo' := by exact (sub_toFun_eq_sub_holPart harch).symm ▸ Φ₁.holPart_mdiff.sub Φ₂.holPart_mdiff
  bdd_at_cusps' {c} hc := by
    obtain ⟨γ, hγ⟩ := Quotient.exact (Subsingleton.elim (⟦⟨c, hc⟩⟧ : CuspOrbits Γ)
      ⟦⟨OnePoint.infty, mem_cuspsSubMulAction.mpr (Γ.isCusp_of_mem_strictPeriods hh hΓ)⟩⟧)
    rw [OnePoint.isBoundedAt_iff (congrArg Subtype.val hγ)]
    change IsBoundedAtImInfty (((Φ₁.toSlashInvariantForm - Φ₂.toSlashInvariantForm :
        SlashInvariantForm Γ k) : ℍ → ℂ) ∣[k] γ.1)
    rw [SlashInvariantFormClass.slash_action_eq (Φ₁.toSlashInvariantForm - Φ₂.toSlashInvariantForm)
      γ.1 γ.2, sub_toFun_eq_sub_holPart harch]
    exact Φ₁.holPart_bdd.sub Φ₂.holPart_bdd
private lemma subToModularForm_qExpansion_coeff [Subsingleton (CuspOrbits Γ)] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (Φ₁ Φ₂ : NonHolomorphicBhkryForm Γ k h)
    (harch : Φ₁.archPart = Φ₂.archPart) (m : ℕ) :
    (qExpansion h (subToModularForm hh hΓ Φ₁ Φ₂ harch)).coeff m =
      (qExpansion h Φ₁.holPart).coeff m - (qExpansion h Φ₂.holPart).coeff m := by
  rw [show (subToModularForm hh hΓ Φ₁ Φ₂ harch : ℍ → ℂ) = Φ₁.holPart - Φ₂.holPart from
    sub_toFun_eq_sub_holPart harch, qExpansion_sub
    (analyticAt_cuspFunction_zero hh Φ₁.holPart_periodic Φ₁.holPart_mdiff Φ₁.holPart_bdd)
    (analyticAt_cuspFunction_zero hh Φ₂.holPart_periodic Φ₂.holPart_mdiff Φ₂.holPart_bdd), map_sub]
/-- **Archimedean Green-Function Matching (`1`-Cusp Cuspidal Promotion)**: when constant terms also
agree, `Φ₁ - Φ₂` is automatically a genuine holomorphic `CuspForm Γ k`. -/
theorem toCuspForm_sub_of_archPart_eq_one_cusp [Γ.HasDetOne] [Subsingleton (CuspOrbits Γ)]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (Φ₁ Φ₂ : NonHolomorphicBhkryForm Γ k h)
    (harch : Φ₁.archPart = Φ₂.archPart)
    (hc0 : (qExpansion h Φ₁.holPart).coeff 0 = (qExpansion h Φ₂.holPart).coeff 0) :
    ∃ S : CuspForm Γ k, (S : ℍ → ℂ) = Φ₁.holPart - Φ₂.holPart ∧
      (S : ℍ → ℂ) = (Φ₁.toSlashInvariantForm : ℍ → ℂ) - Φ₂.toSlashInvariantForm := by
  have _ : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  have hM_hol : (subToModularForm hh hΓ Φ₁ Φ₂ harch : ℍ → ℂ) = Φ₁.holPart - Φ₂.holPart :=
    sub_toFun_eq_sub_holPart harch
  obtain ⟨S, hS⟩ := isCuspForm_of_isZeroAtImInfty_of_subsingleton_cuspOrbits
    (subToModularForm hh hΓ Φ₁ Φ₂ harch) (by
      rw [hM_hol]; change Tendsto (fun τ ↦ Φ₁.holPart τ - Φ₂.holPart τ) atImInfty (𝓝 0)
      simpa only [hc0, sub_self] using
        (tendsto_atImInfty_of_hol hh Φ₁.holPart_periodic Φ₁.holPart_mdiff Φ₁.holPart_bdd).sub
          (tendsto_atImInfty_of_hol hh Φ₂.holPart_periodic Φ₂.holPart_mdiff Φ₂.holPart_bdd))
  exact ⟨S, (congrArg DFunLike.coe hS).trans hM_hol, congrArg DFunLike.coe hS⟩
end NonHolomorphicBhkryForm
/-- Linear archimedean family `ℓ ↦ ℓ(1) • arch` on `CH = ℂ` generated by `arch : ℍ → ℂ`. -/
@[expose] def scalarArchFamily (arch : ℍ → ℂ) : (ℂ →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ) where
  toFun ℓ := ℓ 1 • arch
  map_add' _ _ := by ext τ; simp [add_mul]
  map_smul' _ _ := by ext τ; simp [mul_assoc]
@[simp] theorem scalarArchFamily_apply (arch : ℍ → ℂ) (ℓ : ℂ →ₗ[ℂ] ℂ) :
    scalarArchFamily arch ℓ = ℓ 1 • arch := rfl
/-- **Fixed-Archimedean-Fiber BHKRY Non-Holomorphic Cycle Modularity**: for a prescribed linear
archimedean Green-function family `A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)`, every `ℓ : CH →ₗ[ℂ] ℂ` admits
`Φ : NonHolomorphicBhkryForm Γ k h` with `Φ.archPart = A ℓ` and `a_m(Φ.holPart) = ℓ (Z m)`. Fixing
`A` restores modularity selectivity: nonempty fibers form affine torsors over
`IsModularCycleGeneratingSeries Γ k h`. -/
@[expose] def IsNonHolomorphicBhkryGeneratingSeries
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) (k : ℤ) (h : ℝ)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
    (A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)) (Z : ℕ → CH) : Prop :=
  ∀ ℓ : CH →ₗ[ℂ] ℂ, ∃ Φ : NonHolomorphicBhkryForm Γ k h,
    Φ.archPart = A ℓ ∧ ∀ m : ℕ, (qExpansion h Φ.holPart).coeff m = ℓ (Z m)
section FixedFiberModularity
variable {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ}
variable {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
/-- **Uniqueness of Realization in a Fixed Archimedean Fiber**: for `h > 0`, `Φ_ℓ` realizing
`ℓ ∘ Z` with archimedean tail `A ℓ` is unique. -/
theorem existsUnique_nonHolomorphicBhkryForm_of_fixed_arch (hh : 0 < h)
    {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z : ℕ → CH}
    (hZ : IsNonHolomorphicBhkryGeneratingSeries Γ k h A Z) (ℓ : CH →ₗ[ℂ] ℂ) :
    ∃! Φ : NonHolomorphicBhkryForm Γ k h,
      Φ.archPart = A ℓ ∧ ∀ m : ℕ, (qExpansion h Φ.holPart).coeff m = ℓ (Z m) := by
  obtain ⟨Φ, harch, hcoeff⟩ := hZ ℓ
  refine ⟨Φ, ⟨harch, hcoeff⟩, fun Ψ ⟨harchΨ, hcoeffΨ⟩ ↦ ?_⟩
  have hhol := NonHolomorphicBhkryForm.holPart_eq_of_qExpansion_coeff_eq hh
    fun m ↦ (hcoeffΨ m).trans (hcoeff m).symm
  have ha : Ψ.archPart = Φ.archPart := harchΨ.trans harch.symm
  have hsif : Ψ.toSlashInvariantForm = Φ.toSlashInvariantForm :=
    DFunLike.ext _ _ fun τ ↦ by rw [Ψ.decomp τ, Φ.decomp τ, hhol, ha]
  cases Ψ; cases Φ; simp only [NonHolomorphicBhkryForm.mk.injEq]; exact ⟨hsif, hhol, ha⟩
/-- Every holomorphic `IsModularCycleGeneratingSeries` embeds into the `A = 0` fiber. -/
theorem IsModularCycleGeneratingSeries.toNonHolomorphicBhkry (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z) :
    IsNonHolomorphicBhkryGeneratingSeries Γ k h 0 Z := fun ℓ ↦ by
  obtain ⟨ϕ, hϕ⟩ := hZ ℓ; exact ⟨NonHolomorphicBhkryForm.ofModularForm hh hΓ ϕ, rfl, hϕ⟩
/-- **Exact Equivalence at `A = 0` (`1`-Cusp)**: on `[Subsingleton (CuspOrbits Γ)]`, the `A = 0`
fiber coincides exactly with holomorphic `IsModularCycleGeneratingSeries Γ k h`. -/
theorem isNonHolomorphicBhkryGeneratingSeries_zero_iff [Subsingleton (CuspOrbits Γ)] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH} :
    IsNonHolomorphicBhkryGeneratingSeries Γ k h 0 Z ↔ IsModularCycleGeneratingSeries Γ k h Z := by
  refine ⟨fun hZ ℓ ↦ ?_, fun hZ ↦ hZ.toNonHolomorphicBhkry hh hΓ⟩
  obtain ⟨Φ, harch, hcoeff⟩ := hZ ℓ
  have harch' : Φ.archPart = (NonHolomorphicBhkryForm.zero Γ k h).archPart := harch
  refine ⟨NonHolomorphicBhkryForm.subToModularForm hh hΓ Φ (NonHolomorphicBhkryForm.zero Γ k h)
    harch', fun m ↦ ?_⟩
  rw [NonHolomorphicBhkryForm.subToModularForm_qExpansion_coeff, hcoeff m]
  simp [NonHolomorphicBhkryForm.zero, qExpansion_zero]
/-- **Affine Torsor Difference (`1`-Cusp)**: two series in the same fixed archimedean fiber `A`
differ by a genuine holomorphic `IsModularCycleGeneratingSeries`. -/
theorem isModularCycleGeneratingSeries_sub_of_same_arch [Subsingleton (CuspOrbits Γ)] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z₁ Z₂ : ℕ → CH}
    (hZ₁ : IsNonHolomorphicBhkryGeneratingSeries Γ k h A Z₁)
    (hZ₂ : IsNonHolomorphicBhkryGeneratingSeries Γ k h A Z₂) :
    IsModularCycleGeneratingSeries Γ k h (Z₁ - Z₂) := fun ℓ ↦ by
  obtain ⟨Φ₁, harch₁, hcoeff₁⟩ := hZ₁ ℓ; obtain ⟨Φ₂, harch₂, hcoeff₂⟩ := hZ₂ ℓ
  refine ⟨NonHolomorphicBhkryForm.subToModularForm hh hΓ Φ₁ Φ₂ (harch₁.trans harch₂.symm),
    fun m ↦ ?_⟩
  rw [NonHolomorphicBhkryForm.subToModularForm_qExpansion_coeff, hcoeff₁ m, hcoeff₂ m, ← map_sub]
  rfl
/-- **Affine Torsor Translation**: adding a holomorphic `IsModularCycleGeneratingSeries` preserves
the fixed archimedean fiber `A`. -/
theorem IsNonHolomorphicBhkryGeneratingSeries.add_modular (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z Z_hol : ℕ → CH}
    (hZ : IsNonHolomorphicBhkryGeneratingSeries Γ k h A Z)
    (hZ_hol : IsModularCycleGeneratingSeries Γ k h Z_hol) :
    IsNonHolomorphicBhkryGeneratingSeries Γ k h A (Z + Z_hol) := fun ℓ ↦ by
  obtain ⟨Φ, harch, hΦ⟩ := hZ ℓ; obtain ⟨S, hS⟩ := hZ_hol ℓ
  refine ⟨Φ.addModularForm hh hΓ S, harch, fun m ↦ ?_⟩
  change (qExpansion h (Φ.holPart + (S : ℍ → ℂ))).coeff m = _
  rw [qExpansion_add (analyticAt_cuspFunction_zero hh Φ.holPart_periodic Φ.holPart_mdiff
    Φ.holPart_bdd) (ModularFormClass.analyticAt_cuspFunction_zero S hh hΓ), map_add, hΦ m, hS m,
    ← map_add]; rfl
/-- **Canonical Holomorphic Difference Linear Map**: on `[Subsingleton (CuspOrbits Γ)]`, matching
archimedean tails identify `subToModularForm` canonically with `cycleModularFormLinearMap` on
`Z₁ - Z₂`. -/
theorem subToModularForm_eq_cycleModularFormLinearMap_sub [Γ.HasDetOne]
    [Subsingleton (CuspOrbits Γ)] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z₁ Z₂ : ℕ → CH}
    (hZ₁ : IsNonHolomorphicBhkryGeneratingSeries Γ k h A Z₁)
    (hZ₂ : IsNonHolomorphicBhkryGeneratingSeries Γ k h A Z₂) (ℓ : CH →ₗ[ℂ] ℂ)
    (Φ₁ Φ₂ : NonHolomorphicBhkryForm Γ k h) (harch₁ : Φ₁.archPart = A ℓ)
    (harch₂ : Φ₂.archPart = A ℓ)
    (hΦ₁ : ∀ m : ℕ, (qExpansion h Φ₁.holPart).coeff m = ℓ (Z₁ m))
    (hΦ₂ : ∀ m : ℕ, (qExpansion h Φ₂.holPart).coeff m = ℓ (Z₂ m)) :
    NonHolomorphicBhkryForm.subToModularForm hh hΓ Φ₁ Φ₂ (harch₁.trans harch₂.symm) =
      cycleModularFormLinearMap hh hΓ
        (isModularCycleGeneratingSeries_sub_of_same_arch hh hΓ hZ₁ hZ₂) ℓ :=
  (eq_cycleModularFormLinearMap_iff hh hΓ _ ℓ _).mpr fun m ↦ by
    rw [NonHolomorphicBhkryForm.subToModularForm_qExpansion_coeff, hΦ₁ m, hΦ₂ m, ← map_sub]; rfl
/-- **Exact Linear Equivalence on `CH = ℂ`**: `modularCycleSubmodule ≃ₗ[ℂ] ModularForm Γ k`. -/
@[expose] def modularCycleSubmoduleEquivModularForm [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) : modularCycleSubmodule Γ k hh hΓ ℂ ≃ₗ[ℂ] ModularForm Γ k where
  toFun Z := cycleModularFormLinearMap hh hΓ ((mem_modularCycleSubmodule_iff hh hΓ).mp Z.2)
    LinearMap.id
  map_add' Z₁ Z₂ := ((eq_cycleModularFormLinearMap_iff hh hΓ
    ((mem_modularCycleSubmodule_iff hh hΓ).mp (Z₁ + Z₂).2) LinearMap.id _).mpr fun m ↦ by
      rw [FunLike.coe_add, ModularForm.qExpansion_add hh hΓ, map_add,
        qExpansion_coeff_cycleModularFormLinearMap, qExpansion_coeff_cycleModularFormLinearMap]; rfl
    ).symm
  map_smul' c Z := ((eq_cycleModularFormLinearMap_iff hh hΓ
    ((mem_modularCycleSubmodule_iff hh hΓ).mp (c • Z).2) LinearMap.id _).mpr fun m ↦ by
      rw [FunLike.coe_smul, ModularForm.qExpansion_smul hh hΓ, PowerSeries.coeff_smul,
        qExpansion_coeff_cycleModularFormLinearMap]; rfl).symm
  invFun f := ⟨fun m ↦ (qExpansion h f).coeff m, fun ℓ ↦ ⟨ℓ 1 • f, fun m ↦ by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul hh hΓ, PowerSeries.coeff_smul, smul_eq_mul,
      show ℓ ((qExpansion h f).coeff m) = (qExpansion h f).coeff m * ℓ 1 by
        simpa [smul_eq_mul] using ℓ.map_smul _ (1 : ℂ), mul_comm]⟩⟩
  left_inv Z := Subtype.ext (funext fun m ↦ qExpansion_coeff_cycleModularFormLinearMap hh hΓ
    ((mem_modularCycleSubmodule_iff hh hΓ).mp Z.2) LinearMap.id m)
  right_inv f := ModularForm.qExpansion_injective hh hΓ (by
    ext m; exact qExpansion_coeff_cycleModularFormLinearMap hh hΓ _ LinearMap.id m)
/-- **Finite-Dimensionality of Fixed-Fiber Difference Spaces on `SL(2, ℤ)`**: for every `k : ℤ`,
`modularCycleSubmodule 𝒮ℒ k ... ℂ` has `finrank = finrank ℂ (ModularForm 𝒮ℒ k)`, and for any `CH`,
`A`, and `Z₁, Z₂` in fiber `A`, the holomorphic difference linear map has finite-dimensional range
of `finrank ≤ finrank ℂ (ModularForm 𝒮ℒ k)`. -/
theorem finiteDimensional_bhkry_difference_space_sl2z (k : ℤ)
    {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z₁ Z₂ : ℕ → CH}
    (hZ₁ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ k 1 A Z₁)
    (hZ₂ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ k 1 A Z₂) :
    have _ : Subsingleton (CuspOrbits 𝒮ℒ) := subsingleton_cuspOrbits_SL2Z
    let hsub := isModularCycleGeneratingSeries_sub_of_same_arch one_pos one_mem_strictPeriods_SL
      hZ₁ hZ₂
    FiniteDimensional ℂ (modularCycleSubmodule 𝒮ℒ k one_pos one_mem_strictPeriods_SL ℂ) ∧
      Module.finrank ℂ (modularCycleSubmodule 𝒮ℒ k one_pos one_mem_strictPeriods_SL ℂ) =
        Module.finrank ℂ (ModularForm 𝒮ℒ k) ∧
      FiniteDimensional ℂ
        (LinearMap.range (cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hsub)) ∧
      Module.finrank ℂ
          (LinearMap.range (cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hsub)) ≤
        Module.finrank ℂ (ModularForm 𝒮ℒ k) := by
  have _ : Subsingleton (CuspOrbits 𝒮ℒ) := subsingleton_cuspOrbits_SL2Z
  let e := modularCycleSubmoduleEquivModularForm (Γ := 𝒮ℒ) (k := k) one_pos one_mem_strictPeriods_SL
  exact ⟨e.symm.finiteDimensional, e.finrank_eq, inferInstance, Submodule.finrank_le _⟩
/-- **Weight-`< 12` Fixed-Fiber Rigid Uniqueness on `SL(2, ℤ)`**: for `k < 12`, arbitrary `CH`, and
fixed `A`, two series in fiber `A` with equal constant term `Z₁ 0 = Z₂ 0` are equal (`Z₁ = Z₂`). -/
theorem bhkry_same_arch_rigid_eq_of_weight_lt_twelve_sl2z (hk : k < 12)
    {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z₁ Z₂ : ℕ → CH}
    (hZ₁ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ k 1 A Z₁)
    (hZ₂ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ k 1 A Z₂) (h0 : Z₁ 0 = Z₂ 0) :
    Z₁ = Z₂ := by
  have _ : Subsingleton (CuspOrbits 𝒮ℒ) := subsingleton_cuspOrbits_SL2Z
  have hsub := isModularCycleGeneratingSeries_sub_of_same_arch one_pos one_mem_strictPeriods_SL
    hZ₁ hZ₂
  funext m; rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]; intro ℓ
  set ϕ := cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hsub ℓ
  obtain ⟨S, hS⟩ := (ModularForm.isCuspForm_iff_coeffZero_eq_zero ϕ).mpr (by
    rw [qExpansion_coeff_cycleModularFormLinearMap, Pi.sub_apply, h0, sub_self, map_zero])
  have hS0 : S = 0 :=
    (rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk)) S
  have hm := qExpansion_coeff_cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hsub ℓ m
  rw [show cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hsub ℓ = 0 by
    change ϕ = 0; rw [← hS, hS0, map_zero], FunLike.coe_zero, qExpansion_zero, map_zero] at hm
  exact hm.symm
/-- **Weight-`4` `E₄`-Line Rigidity on `SL(2, ℤ)`**: any two weight-`4` series in the same fixed
archimedean fiber `A` differ by `(qExpansion 1 E₄).coeff m • (Z₁ 0 - Z₂ 0)`. -/
theorem bhkry_same_arch_sub_eq_E4_smul_sl2z {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z₁ Z₂ : ℕ → CH}
    (hZ₁ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 A Z₁)
    (hZ₂ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 A Z₂) (m : ℕ) :
    Z₁ m - Z₂ m = (qExpansion 1 ModularForm.E₄).coeff m • (Z₁ 0 - Z₂ 0) := by
  have _ : Subsingleton (CuspOrbits 𝒮ℒ) := subsingleton_cuspOrbits_SL2Z
  have hsub := isModularCycleGeneratingSeries_sub_of_same_arch one_pos one_mem_strictPeriods_SL
    hZ₁ hZ₂
  have hE4_0 : (qExpansion 1 ModularForm.E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
  have hE4_ne : ModularForm.E₄ ≠ 0 := fun h ↦ by
    rw [h, FunLike.coe_zero, qExpansion_zero, map_zero] at hE4_0; exact zero_ne_one hE4_0
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]; intro ℓ
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ModularForm.E₄ hE4_ne).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_four_rank_one)
    (cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hsub ℓ)
  have hcm : ∀ n, c * (qExpansion 1 ModularForm.E₄).coeff n = ℓ (Z₁ n - Z₂ n) := fun n ↦ by
    have hn := congrArg (fun g : ModularForm 𝒮ℒ 4 ↦ (qExpansion 1 g).coeff n) hc
    rwa [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul, qExpansion_coeff_cycleModularFormLinearMap] at hn
  have hc0 : c = ℓ (Z₁ 0 - Z₂ 0) := by simpa [hE4_0] using hcm 0
  rw [map_sub, map_smul, smul_eq_mul, ← hcm m, hc0]; ring
end FixedFiberModularity
section FixedFiberHecke
variable {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {h : ℝ}
variable {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
/-- **Reformed BHKRY Incoherent Eisenstein-Derivative + Cuspidal Height Splitting**: when
`Φ_ℓ = E_ℓ + S_ℓ` (`S_ℓ` cusp form on `[Γ.IsArithmetic]`, `a_m(E_ℓ.holPart) = A_E(m)`), archimedean
matching and holomorphic splitting hold automatically with Petersson, Bessel `L²`, Hecke bounds. -/
theorem nonHolomorphic_cycle_pairing_eisensteinLogDeriv_hecke_bound {k : ℕ} [Γ.IsArithmetic]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH} (ℓ : CH →ₗ[ℂ] ℂ)
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h)
    (hΦ : ∀ m : ℕ, (qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m))
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ (k : ℤ)] (S_ℓ : F)
    (hdecomp : (Φ_ℓ.toSlashInvariantForm : ℍ → ℂ) = (E_ℓ.toSlashInvariantForm : ℍ → ℂ) + S_ℓ)
    (χ : ℕ →* ℂ) (c₀ c₁ : ℂ) (r : ℕ)
    (hE_coeff : ∀ m ≥ 1,
      (qExpansion h E_ℓ.holPart).coeff m = eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m) :
    Φ_ℓ.archPart = E_ℓ.archPart ∧ Φ_ℓ.holPart = E_ℓ.holPart + S_ℓ ∧
      (∀ m ≥ 1, ℓ (Z m) = eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m + (qExpansion h S_ℓ).coeff m) ∧
      ∃ B_pet C_cusp : ℝ, 0 ≤ B_pet ∧ 0 ≤ C_cusp ∧
        (∀ τ : ℍ, ‖petersson (k : ℤ) (Φ_ℓ.holPart - E_ℓ.holPart)
          (Φ_ℓ.holPart - E_ℓ.holPart) τ‖ ≤ B_pet) ∧
        (∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M,
          ‖ℓ (Z m) - eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m‖ ^ 2 ≤ C_cusp * (M : ℝ) ^ k) ∧
        (∀ m ≥ 1, ‖ℓ (Z m) - eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m‖ ≤
          Real.sqrt C_cusp * (m : ℝ) ^ ((k : ℝ) / 2)) := by
  let S_mf : ModularForm Γ (k : ℤ) :=
    { toFun := S_ℓ, slash_action_eq' := SlashInvariantFormClass.slash_action_eq S_ℓ
      holo' := ModularFormClass.holo S_ℓ
      bdd_at_cusps' := fun hc ↦ ModularFormClass.bdd_at_cusps S_ℓ hc }
  obtain ⟨hhol, harch⟩ := NonHolomorphicBhkryForm.holPart_and_archPart_eq_of_toFun_eq hh
    (show (Φ_ℓ.toSlashInvariantForm : ℍ → ℂ) = (E_ℓ.addModularForm hh hΓ S_mf).toSlashInvariantForm
      from hdecomp)
  have hhol' : Φ_ℓ.holPart = E_ℓ.holPart + S_ℓ := hhol
  have hm_eq : ∀ m ≥ 1, ℓ (Z m) = eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m +
      (qExpansion h S_ℓ).coeff m := fun m hm ↦ by
    rw [← hΦ m, hhol', qExpansion_add (analyticAt_cuspFunction_zero hh E_ℓ.holPart_periodic
      E_ℓ.holPart_mdiff E_ℓ.holPart_bdd) (ModularFormClass.analyticAt_cuspFunction_zero S_ℓ hh hΓ),
      map_add, hE_coeff m hm]
  obtain ⟨B_pet, C_cusp, hB0, hC0, hpet, hbessel, hhecke⟩ :=
    exists_uniform_cuspForm_petersson_bessel_hecke_bounds S_ℓ hh hΓ
  refine ⟨harch, hhol', hm_eq, B_pet, C_cusp, hB0, hC0,
    by simpa only [(show Φ_ℓ.holPart - E_ℓ.holPart = S_ℓ by
      rw [hhol', add_sub_cancel_left])] using hpet,
    fun M ↦ (Finset.sum_congr rfl fun m hm ↦ by
      rw [hm_eq m (Finset.mem_Icc.mp hm).1, add_sub_cancel_left]).trans_le (hbessel M),
    fun m hm ↦ by rw [hm_eq m hm, add_sub_cancel_left]; exact hhecke m hm⟩
/-- **Fixed-Fiber `1`-Cusp BHKRY Eisenstein-Derivative + Automatic Cusp Promotion**: consumes
`hZ : IsNonHolomorphicBhkryGeneratingSeries Γ k h A Z` directly on a `1`-cusp arithmetic subgroup
with `E_ℓ.archPart = A ℓ` and `ℓ (Z 0) = a₀(E_ℓ.holPart)`, deriving `Φ_ℓ`, `S_ℓ : CuspForm Γ k`,
and uniform Petersson/Bessel/Hecke bounds. -/
theorem nonHolomorphic_bhkryGeneratingSeries_eisensteinLogDeriv_cusp_hecke_bound {k : ℕ}
    [Γ.IsArithmetic] [Γ.HasDetOne] [Subsingleton (CuspOrbits Γ)] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z : ℕ → CH}
    (hZ : IsNonHolomorphicBhkryGeneratingSeries Γ (k : ℤ) h A Z) (ℓ : CH →ₗ[ℂ] ℂ)
    (E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h) (harch : E_ℓ.archPart = A ℓ)
    (hc0 : ℓ (Z 0) = (qExpansion h E_ℓ.holPart).coeff 0) (χ : ℕ →* ℂ) (c₀ c₁ : ℂ) (r : ℕ)
    (hE_coeff : ∀ m ≥ 1,
      (qExpansion h E_ℓ.holPart).coeff m = eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m) :
    ∃ (Φ_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h) (S_ℓ : CuspForm Γ (k : ℤ)),
      Φ_ℓ.archPart = A ℓ ∧ (∀ m : ℕ, (qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m)) ∧
      Φ_ℓ.holPart = E_ℓ.holPart + S_ℓ ∧
      (∀ m ≥ 1, ℓ (Z m) = eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m + (qExpansion h S_ℓ).coeff m) ∧
      ∃ B_pet C_cusp : ℝ, 0 ≤ B_pet ∧ 0 ≤ C_cusp ∧
        (∀ τ : ℍ, ‖petersson (k : ℤ) (Φ_ℓ.holPart - E_ℓ.holPart)
          (Φ_ℓ.holPart - E_ℓ.holPart) τ‖ ≤ B_pet) ∧
        (∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M,
          ‖ℓ (Z m) - eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m‖ ^ 2 ≤ C_cusp * (M : ℝ) ^ k) ∧
        (∀ m ≥ 1, ‖ℓ (Z m) - eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m‖ ≤
          Real.sqrt C_cusp * (m : ℝ) ^ ((k : ℝ) / 2)) := by
  obtain ⟨Φ_ℓ, hΦ_arch, hΦ_coeff⟩ := hZ ℓ
  obtain ⟨S_ℓ, _, hS_tot⟩ := NonHolomorphicBhkryForm.toCuspForm_sub_of_archPart_eq_one_cusp hh hΓ
    Φ_ℓ E_ℓ (hΦ_arch.trans harch.symm) ((hΦ_coeff 0).trans hc0)
  obtain ⟨_, hhol, hm_eq, hrest⟩ := nonHolomorphic_cycle_pairing_eisensteinLogDeriv_hecke_bound
    hh hΓ ℓ Φ_ℓ E_ℓ hΦ_coeff S_ℓ (funext fun τ ↦ by
      rw [Pi.add_apply, congrFun hS_tot τ, Pi.sub_apply, add_sub_cancel]) χ c₀ c₁ r hE_coeff
  exact ⟨Φ_ℓ, S_ℓ, hΦ_arch, hΦ_coeff, hhol, hm_eq, hrest⟩
end FixedFiberHecke
end NonHolomorphicBhkrySeries
/-! ### 5. Incomplete `SL(2, ℤ)` Poincaré Construction and Closed Witnesses -/
section PoincareConstructionAndWitnesses
private abbrev GammaOne := EisensteinSeries.gammaSet 1 1 0
/-- Holomorphic `1`-periodic `q`-series `∑' m, a(m) q^m` on `ℍ`. -/
@[expose] def qSeriesHol (a : ℕ → ℂ) (τ : ℍ) : ℂ := ∑' m : ℕ, a m * Function.Periodic.qParam 1 τ ^ m
private lemma qSeriesHol_isBigO {a : ℕ → ℂ} {C : ℝ} {N : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ N) : a =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ N)) :=
  Asymptotics.isBigO_iff.mpr ⟨max C 0, eventually_atTop.mpr ⟨1, fun m hm ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (ha m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩⟩
private lemma qSeriesHol_hasSum {a : ℕ → ℂ} {C : ℝ} {N : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ N) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ a m • Function.Periodic.qParam 1 τ ^ m) (qSeriesHol a τ) :=
  (((summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 N one_pos
    (qSeriesHol_isBigO ha)).summable τ.2).congr fun m ↦ by
      simp [iteratedDerivWithin_zero, Function.Periodic.qParam, smul_eq_mul]).hasSum
private lemma qSeriesHol_periodic (a : ℕ → ℂ) : Function.Periodic (qSeriesHol a ∘ ofComplex) 1 :=
  fun z ↦ by
    change qSeriesHol a (ofComplex (z + 1)) = qSeriesHol a (ofComplex z)
    by_cases hz : 0 < z.im
    · simp only [qSeriesHol, ofComplex_apply_of_im_pos hz,
        ofComplex_apply_of_im_pos (show 0 < (z + 1).im by simpa using hz)]
      exact tsum_congr fun m ↦ by
        rw [show Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z by
          simp [Function.Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]]
    · rw [ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (show (z + 1).im ≤ 0 by simpa using not_lt.mp hz)]
private lemma qSeriesHol_mdiff {a : ℕ → ℂ} {C : ℝ} {N : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ N) : MDiff (qSeriesHol a) :=
  mdifferentiable_iff.mpr <| ((summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 N one_pos
    (qSeriesHol_isBigO ha)).differentiableOn isOpen_upperHalfPlaneSet fun m _ _ ↦ by
      rw [show (a m • iteratedDerivWithin 0 (fun s ↦
        Complex.exp (2 * Real.pi * Complex.I * s / (1 : ℝ)) ^ m) upperHalfPlaneSet) =
        fun w : ℂ ↦ a m * Complex.exp (2 * Real.pi * Complex.I * w) ^ m from
        funext fun w ↦ by simp [iteratedDerivWithin_zero, smul_eq_mul]]; fun_prop).congr
    fun z hz ↦ by
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, qSeriesHol]
      exact tsum_congr fun m ↦ by simp [iteratedDerivWithin_zero, Function.Periodic.qParam]
private lemma qSeriesHol_qExpansion_coeff {a : ℕ → ℂ} {C : ℝ} {N : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ N) (m : ℕ) :
    (qExpansion 1 (qSeriesHol a)).coeff m = a m := by
  have hbdd := isBoundedAtImInfty_of_hasSum_qExpansion one_pos (qSeriesHol_hasSum ha)
  have han := analyticAt_cuspFunction_zero one_pos (qSeriesHol_periodic a) (qSeriesHol_mdiff ha)
    hbdd
  simpa [FormalMultilinearSeries.coeff_ofScalars] using congrArg
    (fun p ↦ FormalMultilinearSeries.coeff p m) ((hasFPowerSeriesOnBall_cuspFunction one_pos han
      (hasSum_qExpansion one_pos (qSeriesHol_periodic a) (qSeriesHol_mdiff ha)
        hbdd)).hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hasFPowerSeriesOnBall_cuspFunction one_pos han (qSeriesHol_hasSum ha)).hasFPowerSeriesAt)
private def verticalCutoff (y : ℝ) : ℝ := max 0 (min 1 (y - 1))
private lemma verticalCutoff_eq_zero {y : ℝ} (hy : y ≤ 1) : verticalCutoff y = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))
private lemma verticalCutoff_eq_one {y : ℝ} (hy : 2 ≤ y) : verticalCutoff y = 1 := by
  unfold verticalCutoff; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
private def gammaLift (v : GammaOne) : SL(2, ℤ) := by
  have hcop : IsCoprime (v.1 0) (v.1 1) := (EisensteinSeries.mem_gammaSet_one v.1).mp v.2
  exact ⟨!![Classical.choose (Classical.choose_spec hcop), -(Classical.choose hcop); v.1 0, v.1 1],
    by rw [Matrix.det_fin_two_of]; linarith [Classical.choose_spec (Classical.choose_spec hcop)]⟩
private def gammaSetOneEquiv (γ : SL(2, ℤ)) : GammaOne ≃ GammaOne :=
  (EisensteinSeries.gammaSetEquiv (N := 1) (r := 1) 0 γ).trans
    (EisensteinSeries.gammaSet_one_equiv 1 _ 0)
private lemma sl2z_same_bottom_row_exists_vadd {g₁ g₂ : SL(2, ℤ)}
    (h0 : g₁.1 1 0 = g₂.1 1 0) (h1 : g₁.1 1 1 = g₂.1 1 1) (τ : ℍ) :
    ∃ n : ℤ, g₁ • τ = (n : ℝ) +ᵥ (g₂ • τ) := by
  set h : SL(2, ℤ) := g₁ * g₂⁻¹
  have hg2 : (g₂⁻¹).1 = !![g₂.1 1 1, -(g₂.1 0 1); -(g₂.1 1 0), g₂.1 0 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hh10 : h.1 1 0 = 0 := by simp [h, hg2, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]; ring
  have hh11 : h.1 1 1 = 1 := by
    have := g₂.prop; rw [Matrix.det_fin_two] at this
    simp [h, hg2, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]; linarith
  have hh00 : h.1 0 0 = 1 := by
    have := h.prop; rw [Matrix.det_fin_two, hh10, hh11] at this; linarith
  refine ⟨h.1 0 1, ?_⟩
  rw [show g₁ • τ = h • (g₂ • τ) by rw [← mul_smul]; simp [h]]
  exact UpperHalfPlane.ext <| by
    rw [specialLinearGroup_apply, coe_vadd]; simp [hh00, hh10, hh11, add_comm]
private lemma gammaLift_smul_im (v : GammaOne) (τ : ℍ) :
    (gammaLift v • τ).im = τ.im / Complex.normSq ((v.1 0 : ℂ) * τ + (v.1 1 : ℂ)) := by
  have h := im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ (gammaLift v)) τ
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ (gammaLift v)).det.val = 1 := by
    simp [Matrix.SpecialLinearGroup.mapGL]
  have hden : denom (Matrix.SpecialLinearGroup.mapGL ℝ (gammaLift v)) τ =
      (v.1 0 : ℂ) * τ + (v.1 1 : ℂ) := by simp [denom, Matrix.SpecialLinearGroup.mapGL]; rfl
  change ((Matrix.SpecialLinearGroup.mapGL ℝ (gammaLift v)) • τ).im = _
  simpa [hdet, hden] using h
private def cutoffSeed (a : ℕ → ℂ) (τ : ℍ) : ℂ := (verticalCutoff τ.im : ℂ) * qSeriesHol a τ
private lemma cutoffSeed_vadd_int (a : ℕ → ℂ) (n : ℤ) (τ : ℍ) :
    cutoffSeed a ((n : ℝ) +ᵥ τ) = cutoffSeed a τ := by
  unfold cutoffSeed; have hper := (qSeriesHol_periodic a).int_mul n (τ : ℂ)
  have h1 : ofComplex ((τ : ℂ) + (n : ℂ)) = (n : ℝ) +ᵥ τ := UpperHalfPlane.ext <| by
    rw [ofComplex_apply_of_im_pos (by simpa using τ.im_pos), coe_vadd]; push_cast; ring
  simp only [Function.comp_apply, mul_one, ofComplex_apply_of_im_pos τ.im_pos, h1] at hper
  simp [hper]
private lemma cutoffSeed_gammaLift_mul (a : ℕ → ℂ) (v : GammaOne) (γ : SL(2, ℤ)) (τ : ℍ) :
    cutoffSeed a (gammaLift v • (γ • τ)) = cutoffSeed a (gammaLift (gammaSetOneEquiv γ v) • τ) := by
  rw [← mul_smul]
  have hrow : ∀ j : Fin 2, (gammaLift v * γ).1 1 j = (gammaLift (gammaSetOneEquiv γ v)).1 1 j :=
    fun j ↦ by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases j <;>
        exact (show v.1 0 * γ.1 0 _ + v.1 1 * γ.1 1 _ = (Matrix.vecMul v.1 γ.1) _ by
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
  obtain ⟨n, hn⟩ := sl2z_same_bottom_row_exists_vadd (hrow 0) (hrow 1) τ
  rw [hn, cutoffSeed_vadd_int]
private lemma cutoffSeed_gammaLift_zero_pm (a : ℕ → ℂ) (v : GammaOne) (hv0 : v.1 0 = 0)
    (hv1 : v.1 1 = 1 ∨ v.1 1 = -1) (τ : ℍ) : cutoffSeed a (gammaLift v • τ) = cutoffSeed a τ := by
  rcases hv1 with hv1 | hv1
  · obtain ⟨n, hn⟩ := sl2z_same_bottom_row_exists_vadd (g₁ := gammaLift v) (g₂ := 1)
      (by simp [gammaLift, hv0]) (by simp [gammaLift, hv1]) τ
    rw [hn, one_smul, cutoffSeed_vadd_int]
  · obtain ⟨n, hn⟩ := sl2z_same_bottom_row_exists_vadd (g₁ := gammaLift v) (g₂ := -1)
      (by simp [gammaLift, hv0]) (by simp [gammaLift, hv1]) τ
    rw [hn, show (-1 : SL(2, ℤ)) • τ = τ from UpperHalfPlane.ext
      (by rw [specialLinearGroup_apply]; simp), cutoffSeed_vadd_int]
/-- **Explicit `C⁰` Cutoff Incomplete `SL(2, ℤ)` Poincaré Reference Lift**: for even `k ≥ 4` and
polynomial-growth `a : ℕ → ℂ` with `a 0 = 0`, the piecewise-linear cutoff incomplete `SL(2, ℤ)`
Poincaré series (`verticalCutoff y = max 0 (min 1 (y - 1))`) constructs a `C⁰`
`NonHolomorphicBhkryForm 𝒮ℒ (k : ℤ) 1` with `holPart = qSeriesHol a` (coefficients `a m`) and
`archPart = 0` on `Im(τ) ≥ 2` (a `C⁰` reference lift distinct from harmonic weak Maass forms). -/
theorem exists_poincareNonHolomorphicBhkryForm (k : ℕ) (hk : 4 ≤ k) (hk2 : Even k)
    (a : ℕ → ℂ) (ha0 : a 0 = 0) {C : ℝ} {N : ℕ} (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ N) :
    ∃ Φ : NonHolomorphicBhkryForm 𝒮ℒ (k : ℤ) 1,
      Φ.holPart = qSeriesHol a ∧ (∀ m : ℕ, (qExpansion 1 Φ.holPart).coeff m = a m) ∧
        (∀ τ : ℍ, 2 ≤ τ.im → Φ.archPart τ = 0) := by
  have hk2r : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (show 2 < k by omega)
  have hsum_I : Summable (fun m : ℕ ↦ ‖a m * Function.Periodic.qParam 1 I ^ m‖) :=
    ((summable_norm_pow_mul_geometric_of_norm_lt_one N (norm_exp_two_pi_I_lt_one I)).mul_left
      (max C 0)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
      rcases m with _ | m
      · rw [ha0, zero_mul, norm_zero]; positivity
      · rw [show Function.Periodic.qParam 1 I = Complex.exp (2 * Real.pi * Complex.I * I) by
            simp [Function.Periodic.qParam],
          norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((ha (m + 1) (Nat.succ_pos m)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (by positivity)
  let M : ℝ := ∑' m : ℕ, ‖a m * Function.Periodic.qParam 1 I ^ m‖
  have hseed_bd : ∀ τ : ℍ, ‖cutoffSeed a τ‖ ≤ M := fun τ ↦ by
    unfold cutoffSeed; rcases le_or_gt τ.im 1 with hle | hgt
    · simp [verticalCutoff_eq_zero hle, show 0 ≤ M from tsum_nonneg fun _ ↦ norm_nonneg _]
    · have hterm_le : ∀ m : ℕ, ‖a m * Function.Periodic.qParam 1 τ ^ m‖ ≤
          ‖a m * Function.Periodic.qParam 1 I ^ m‖ := fun m ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp,
          Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, coe_I]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
          (Real.exp_le_exp.mpr (by ring_nf; nlinarith [Real.pi_pos, show 1 < (τ : ℂ).im from hgt]))
          m) (norm_nonneg _)
      have hsum_τ := hsum_I.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      rw [norm_mul, Complex.norm_real]; unfold verticalCutoff
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact (mul_le_mul (max_le zero_le_one (min_le_left _ _))
        ((norm_tsum_le_tsum_norm hsum_τ).trans (Summable.tsum_le_tsum hterm_le hsum_τ hsum_I))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
  let term : GammaOne → ℍ → ℂ := fun v τ ↦
    EisensteinSeries.eisSummand (k : ℤ) v.1 τ * cutoffSeed a (gammaLift v • τ)
  let Φfun : ℍ → ℂ := fun τ ↦ (1 / 2 : ℂ) * ∑' v : GammaOne, term v τ
  have hslash : ∀ γ : SL(2, ℤ), Φfun ∣[(k : ℤ)] γ = Φfun := fun γ ↦ by
    ext τ; rw [ModularForm.SL_slash_apply]; simp only [Φfun, zpow_neg]
    have hden_ne := zpow_ne_zero (k : ℤ) (denom_ne_zero γ τ)
    rw [mul_assoc, ← tsum_mul_right, show (∑' v, term v (γ • τ) *
      ((denom γ τ : ℂ) ^ (k : ℤ))⁻¹) = ∑' v, term (gammaSetOneEquiv γ v) τ from
        tsum_congr fun v ↦ by
          dsimp only [term]; rw [EisensteinSeries.eisSummand_SL2_apply, cutoffSeed_gammaLift_mul]
          change _ = EisensteinSeries.eisSummand (k : ℤ) (Matrix.vecMul v.1 γ.1) τ * _;
          field_simp [hden_ne], (gammaSetOneEquiv γ).tsum_eq (fun v ↦ term v τ)]
  let Φ_sif : SlashInvariantForm 𝒮ℒ (k : ℤ) :=
    { toFun := Φfun, slash_action_eq' := fun A ⟨γ, hγ⟩ ↦ hγ ▸ hslash γ }
  have hcont_term : ∀ v : GammaOne, Continuous (term v) := fun v ↦ by
    have hlin_ne : ∀ τ : ℍ, (v.1 0 : ℂ) * (τ : ℂ) + (v.1 1 : ℂ) ≠ 0 := fun τ h0 ↦ by
      have him0 : (v.1 0 : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h0
      have hv0 : v.1 0 = 0 := by exact_mod_cast (mul_eq_zero.mp him0).resolve_right τ.im_pos.ne'
      have hv1 : v.1 1 = 0 := by
        rw [hv0, Int.cast_zero, zero_mul, zero_add] at h0; exact_mod_cast h0
      have hgcd := v.2.2; simp [hv0, hv1] at hgcd
    exact (show Continuous (fun τ : ℍ ↦ EisensteinSeries.eisSummand (k : ℤ) v.1 τ) by
      simp only [EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
      exact (((continuous_const.mul continuous_coe).add continuous_const).pow k).inv₀
        (fun τ ↦ pow_ne_zero k (hlin_ne τ))).mul
      ((show Continuous (cutoffSeed a) by
        unfold cutoffSeed verticalCutoff
        exact (Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
          ((Complex.continuous_im.comp continuous_coe).sub continuous_const)))).mul
          (qSeriesHol_mdiff ha).continuous).comp
        (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ (gammaLift v))))
  have hcont_Φ : Continuous Φ_sif := by
    have hp_sum := (EisensteinSeries.summable_one_div_norm_rpow hk2r).subtype
      (· ∈ EisensteinSeries.gammaSet 1 1 0)
    have hloc : TendstoLocallyUniformly (fun (s : Finset GammaOne) ↦ fun τ ↦ ∑ v ∈ s, term v τ)
        (fun τ ↦ ∑' v : GammaOne, term v τ) atTop := by
      rw [tendstoLocallyUniformly_iff_forall_isCompact]; intro K hK
      obtain ⟨A, B, hB, HABK⟩ := subset_verticalStrip_of_isCompact hK
      let C_K : ℝ := EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ)) * M
      refine (tendstoUniformlyOn_tsum (hu := hp_sum.mul_left C_K) (fun v τ hτ ↦ ?_)).mono HABK
      have heis_bd := EisensteinSeries.summand_bound_of_mem_verticalStrip
        (k := (k : ℝ)) (by positivity) v.1 hB hτ
      dsimp only [term, C_K]; rw [norm_mul, show ‖EisensteinSeries.eisSummand (k : ℤ) v.1 τ‖ =
        ‖(v.1 0 : ℂ) * (τ : ℂ) + (v.1 1 : ℂ)‖ ^ (-(k : ℝ)) by
          simp [EisensteinSeries.eisSummand, zpow_neg, Real.rpow_neg (norm_nonneg _)]]
      have hle : ‖(v.1 0 : ℂ) * (τ : ℂ) + (v.1 1 : ℂ)‖ ^ (-(k : ℝ)) ≤
          EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ)) * ‖v.1‖ ^ (-(k : ℝ)) := by
        simpa only [one_div, ← Real.rpow_neg (norm_nonneg _),
          ← Real.rpow_neg (EisensteinSeries.r_pos _).le, mul_inv_rev,
          Real.mul_rpow (EisensteinSeries.r_pos _).le (norm_nonneg _)] using heis_bd
      exact (mul_le_mul hle (hseed_bd _) (norm_nonneg _) (mul_nonneg
        (Real.rpow_nonneg (EisensteinSeries.r_pos _).le _)
        (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by dsimp only [Function.comp_apply]; ring)
    exact continuous_const.mul <| hloc.continuous <| (Eventually.of_forall fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert v t hv ih => simp_rw [Finset.sum_insert hv]; exact (hcont_term v).add ih).frequently
  have hΦ_eq_hol : ∀ τ : ℍ, 2 ≤ τ.im → Φfun τ = qSeriesHol a τ := fun τ hτ2 ↦ by
    let vPos : GammaOne := ⟨![0, 1], by rw [EisensteinSeries.mem_gammaSet_one]; decide⟩
    let vNeg : GammaOne := ⟨![0, -1], by rw [EisensteinSeries.mem_gammaSet_one]; decide⟩
    have hv_ne : vPos ≠ vNeg := fun h ↦ by
      have h1 := congrArg (fun x : GammaOne ↦ x.1 1) h; norm_num [vPos, vNeg] at h1
    have hzero_other : ∀ v : GammaOne, v ∉ ({vPos, vNeg} : Finset _) → term v τ = 0 := fun v hv ↦ by
      have hv0 : v.1 0 ≠ 0 := fun h0 ↦ by
        have hcop : IsCoprime (0 : ℤ) (v.1 1) := h0 ▸ (EisensteinSeries.mem_gammaSet_one v.1).mp v.2
        rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with hv1 | hv1
        · exact hv (Finset.mem_insert.mpr (Or.inl (Subtype.ext (by
            ext i; fin_cases i <;> simp [vPos, h0, hv1]))))
        · exact hv (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext (by
            ext i; fin_cases i <;> simp [vNeg, h0, hv1]))))
      have hv0_ge : (1 : ℝ) ≤ |(v.1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hv0
      have hnsq_ge : τ.im ^ 2 ≤ Complex.normSq ((v.1 0 : ℂ) * τ + (v.1 1 : ℂ)) := by
        have hge := Complex.im_sq_le_normSq ((v.1 0 : ℂ) * τ + (v.1 1 : ℂ))
        rw [show ((v.1 0 : ℂ) * τ + (v.1 1 : ℂ)).im = (v.1 0 : ℝ) * τ.im by simp] at hge
        nlinarith [sq_nonneg τ.im, show (1 : ℝ) ≤ (v.1 0 : ℝ) ^ 2 by rw [← sq_abs]; nlinarith]
      have him_le : (gammaLift v • τ).im ≤ 1 := by
        rw [gammaLift_smul_im, div_le_one (lt_of_lt_of_le (sq_pos_of_pos τ.im_pos) hnsq_ge)]
        nlinarith
      dsimp only [term, cutoffSeed]; rw [verticalCutoff_eq_zero him_le]; simp
    have ht_pos : term vPos τ = qSeriesHol a τ := by
      dsimp only [term]; rw [cutoffSeed_gammaLift_zero_pm a vPos rfl (Or.inl rfl) τ]
      simp [EisensteinSeries.eisSummand, vPos, cutoffSeed, verticalCutoff_eq_one hτ2]
    have ht_neg : term vNeg τ = qSeriesHol a τ := by
      dsimp only [term]; rw [cutoffSeed_gammaLift_zero_pm a vNeg rfl (Or.inr rfl) τ]
      simp [EisensteinSeries.eisSummand, vNeg, zpow_neg, zpow_natCast, hk2.neg_one_pow,
        cutoffSeed, verticalCutoff_eq_one hτ2]
    dsimp only [Φfun]; rw [tsum_eq_sum hzero_other, Finset.sum_pair hv_ne, ht_pos, ht_neg]; ring
  let archFun : ℍ → ℂ := fun τ ↦ Φfun τ - qSeriesHol a τ
  have harch_zero_ge2 : ∀ τ : ℍ, 2 ≤ τ.im → archFun τ = 0 := fun τ hτ2 ↦ by
    dsimp only [archFun]; rw [hΦ_eq_hol τ hτ2, sub_self]
  refine ⟨{ toSlashInvariantForm := Φ_sif, continuous_toFun := hcont_Φ, holPart := qSeriesHol a
            archPart := archFun, decomp := fun τ ↦ by change Φfun τ = _; dsimp [archFun]; ring
            holPart_periodic := qSeriesHol_periodic a, holPart_mdiff := qSeriesHol_mdiff ha
            holPart_bdd := isBoundedAtImInfty_of_hasSum_qExpansion one_pos (qSeriesHol_hasSum ha)
            archPart_isZeroAtImInfty := tendsto_const_nhds.congr' <|
              ((Filter.tendsto_comap (f := im)).eventually
                (Filter.eventually_ge_atTop (2 : ℝ))).mono fun τ hτ ↦ (harch_zero_ge2 τ hτ).symm
            archPart_horizFourier_tendsto_zero := fun m _ ↦ tendsto_const_nhds.congr' <|
              (eventually_ge_atTop (2 : ℝ)).mono fun y hy2 ↦ by
                have hy : 0 < y := by linarith
                dsimp only; rw [horizFourierCoeff_pos archFun m hy]
                simp [fun u : ℝ ↦ harch_zero_ge2 ⟨(u : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩
                  (by simpa using hy2)] },
    rfl, fun m ↦ qSeriesHol_qExpansion_coeff ha m, harch_zero_ge2⟩
private lemma eisensteinLogDerivSeriesCoeff_eq (χ : ℕ →* ℂ) (c₀ c₁ : ℂ) (r m : ℕ) :
    eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m = ∑ d ∈ m.divisors,
      χ d • (((m / d : ℕ) : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt (m / d) : ℂ))) :=
  rfl
private lemma twistedDivisorPowerSum_eq (χ : ℕ →* ℂ) (r m : ℕ) :
    twistedDivisorPowerSum χ r m = ∑ d ∈ m.divisors, χ d • ((m / d : ℕ) : ℂ) ^ r := rfl
private lemma norm_eisensteinLogDerivSeriesCoeff_le {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    (c₀ c₁ : ℂ) (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ‖eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m‖ ≤ (‖c₀‖ + ‖c₁‖) * (m : ℝ) ^ (r + 2) := by
  rw [eisensteinLogDerivSeriesCoeff_eq]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hcard : (m.divisors.card : ℝ) ≤ (m : ℝ) := mod_cast (by
    simpa [Nat.card_Icc] using Finset.card_le_card fun d hd ↦ Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)⟩ :
      m.divisors.card ≤ m)
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦
    (‖c₀‖ + ‖c₁‖) * (m : ℝ) ^ (r + 1)) fun d hd ↦ ?_).trans <| by
    rw [Finset.sum_const, nsmul_eq_mul, pow_succ, pow_succ]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by rw [pow_succ]; ring)
  have hmd : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) := mod_cast Nat.div_le_self m d
  have hvm : ArithmeticFunction.vonMangoldt (m / d) ≤ (m : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log.trans <| le_trans (by
      rcases eq_or_ne (m / d) 0 with h0 | hp
      · simp [h0]
      · linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))]) hmd
  rw [smul_eq_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have h1 := (norm_add_le c₀ (c₁ * (ArithmeticFunction.vonMangoldt (m / d) : ℂ))).trans
    (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])
  exact (mul_le_mul (hχ d (Nat.pos_of_mem_divisors hd)) (mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hmd r) (show _ ≤ (‖c₀‖ + ‖c₁‖) * (m : ℝ) by
      nlinarith [norm_nonneg c₀, norm_nonneg c₁]) (norm_nonneg _) (by positivity))
    (by positivity) zero_le_one).trans_eq (by rw [pow_succ]; ring)
/-- **Existence of `C⁰` Cutoff `SL(2, ℤ)` Reference Forms for `eisensteinLogDerivSeriesCoeff`**:
specializing `exists_poincareNonHolomorphicBhkryForm` yields a `C⁰` weight-`k` `SL(2, ℤ)` form
with holomorphic coefficients `eisensteinLogDerivSeriesCoeff χ c₀ c₁ r` (`archPart = 0` on
`Im(τ) ≥ 2`). -/
theorem exists_eisensteinLogDerivBhkryForm (k : ℕ) (hk : 4 ≤ k) (hk2 : Even k)
    {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1) (c₀ c₁ : ℂ) (r : ℕ) :
    ∃ E' : NonHolomorphicBhkryForm 𝒮ℒ (k : ℤ) 1,
      (∀ m : ℕ, (qExpansion 1 E'.holPart).coeff m = eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m) ∧
      (∀ τ : ℍ, 2 ≤ τ.im → E'.archPart τ = 0) :=
  let ⟨E', _, hc, ha⟩ := exists_poincareNonHolomorphicBhkryForm k hk hk2
    (eisensteinLogDerivSeriesCoeff χ c₀ c₁ r) (by rw [eisensteinLogDerivSeriesCoeff_eq]; simp)
    (fun _ hm ↦ norm_eisensteinLogDerivSeriesCoeff_le hχ c₀ c₁ r hm)
  ⟨E', hc, ha⟩
private def cuspForm_of_hol_bhkry_SL2Z {k : ℤ} (E' : NonHolomorphicBhkryForm 𝒮ℒ k 1)
    (hhol : MDiff (E'.toSlashInvariantForm : ℍ → ℂ))
    (hc0 : (qExpansion 1 E'.holPart).coeff 0 = 0) : CuspForm 𝒮ℒ k where
  toSlashInvariantForm := E'.toSlashInvariantForm; holo' := hhol
  zero_at_cusps' {c} hc := by
    have _ : Subsingleton (CuspOrbits 𝒮ℒ) := subsingleton_cuspOrbits_SL2Z
    obtain ⟨γ, hγ⟩ := Quotient.exact (Subsingleton.elim (⟦⟨c, hc⟩⟧ : CuspOrbits 𝒮ℒ)
      ⟦⟨OnePoint.infty, mem_cuspsSubMulAction.mpr
        (Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL)⟩⟧)
    rw [OnePoint.isZeroAt_iff (congrArg Subtype.val hγ)]
    change IsZeroAtImInfty ((E'.toSlashInvariantForm : ℍ → ℂ) ∣[k] γ.1)
    rw [SlashInvariantFormClass.slash_action_eq E'.toSlashInvariantForm γ.1 γ.2]
    change Tendsto (E'.toSlashInvariantForm : ℍ → ℂ) atImInfty (𝓝 0)
    simpa only [hc0] using E'.tendsto_atImInfty one_pos
private lemma eisensteinLogDerivSeriesCoeff_one_zero_one_zero_two :
    eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 2 = (Real.log 2 : ℂ) := by
  rw [eisensteinLogDerivSeriesCoeff_eq]; simp [show (2 : ℕ).divisors = {1, 2} by decide,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
private lemma archPart_ne_zero_of_not_mdiff {k : ℤ} (E' : NonHolomorphicBhkryForm 𝒮ℒ k 1)
    (hnot : ¬ MDiff (E'.toSlashInvariantForm : ℍ → ℂ)) : E'.archPart ≠ 0 := fun harch ↦ hnot <| by
  simpa only [(show (E'.toSlashInvariantForm : ℍ → ℂ) = E'.holPart from
    funext fun τ ↦ by rw [E'.decomp τ, harch, Pi.zero_apply, add_zero])] using E'.holPart_mdiff
/-- **Strict Non-Holomorphicity (`k = 4`, `c₁ = 1`)**: every weight-`4` `SL(2, ℤ)`
`NonHolomorphicBhkryForm` realizing `(1, 0, 1, 0)` has `¬ MDiff` and `archPart ≠ 0`. -/
theorem not_mdiff_of_eisensteinLogDeriv_weight_four (E' : NonHolomorphicBhkryForm 𝒮ℒ 4 1)
    (hE' : ∀ m : ℕ, (qExpansion 1 E'.holPart).coeff m =
      eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 m) :
    ¬ MDiff (E'.toSlashInvariantForm : ℍ → ℂ) ∧ E'.archPart ≠ 0 := by
  have hnot : ¬ MDiff (E'.toSlashInvariantForm : ℍ → ℂ) := fun hhol ↦ by
    have hf0 : cuspForm_of_hol_bhkry_SL2Z E' hhol
        (by rw [hE' 0, eisensteinLogDerivSeriesCoeff_eq]; simp) = 0 :=
      (rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))) _
    have hc2 := congrArg (fun g : ℍ → ℂ ↦ (qExpansion 1 g).coeff 2)
      (NonHolomorphicBhkryForm.holPart_and_archPart_eq_of_toFun_eq one_pos
        (funext fun τ ↦ congrArg (fun g : CuspForm 𝒮ℒ 4 ↦ g τ) hf0 :
          (E'.toSlashInvariantForm : ℍ → ℂ) =
            (NonHolomorphicBhkryForm.zero 𝒮ℒ 4 1).toSlashInvariantForm)).1
    rw [hE' 2, eisensteinLogDerivSeriesCoeff_one_zero_one_zero_two] at hc2
    simp only [NonHolomorphicBhkryForm.zero, qExpansion_zero, map_zero] at hc2
    exact (ne_of_gt (Real.log_pos one_lt_two)) (Complex.ofReal_eq_zero.mp hc2)
  exact ⟨hnot, archPart_ne_zero_of_not_mdiff E' hnot⟩
/-- **Strict Non-Holomorphicity (`k = 12`, `c₁ = 1`)**: every weight-`12` `SL(2, ℤ)`
`NonHolomorphicBhkryForm` `E'` for `(1, 0, 1, 0)` and `E' + Δ` have `¬ MDiff`, `archPart ≠ 0`. -/
theorem not_mdiff_of_eisensteinLogDeriv_weight_twelve (E' : NonHolomorphicBhkryForm 𝒮ℒ 12 1)
    (hE' : ∀ m : ℕ, (qExpansion 1 E'.holPart).coeff m =
      eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 m) :
    let Φ := E'.addModularForm one_pos one_mem_strictPeriods_SL
      (CuspForm.toModularFormₗ CuspForm.discriminant)
    ¬ MDiff (E'.toSlashInvariantForm : ℍ → ℂ) ∧
      ¬ MDiff (Φ.toSlashInvariantForm : ℍ → ℂ) ∧ E'.archPart ≠ 0 := by
  intro Φ
  have hnotE : ¬ MDiff (E'.toSlashInvariantForm : ℍ → ℂ) := fun hhol ↦ by
    obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
      (cuspForm_of_hol_bhkry_SL2Z E' hhol (by rw [hE' 0, eisensteinLogDerivSeriesCoeff_eq]; simp))
    have hhol_eq := (NonHolomorphicBhkryForm.holPart_and_archPart_eq_of_toFun_eq one_pos
      (funext fun τ ↦ (congrArg (fun g : CuspForm 𝒮ℒ 12 ↦ g τ) hc).symm :
        (E'.toSlashInvariantForm : ℍ → ℂ) =
          (NonHolomorphicBhkryForm.ofModularForm one_pos one_mem_strictPeriods_SL
            (c • CuspForm.toModularFormₗ CuspForm.discriminant)).toSlashInvariantForm)).1
    have hc1 := congrArg (fun g : ℍ → ℂ ↦ (qExpansion 1 g).coeff 1) hhol_eq
    rw [hE' 1, eisensteinLogDerivSeriesCoeff_eq] at hc1
    simp only [Nat.divisors_one, Finset.sum_singleton, Nat.div_one,
      ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero, mul_zero, add_zero,
      smul_eq_mul, NonHolomorphicBhkryForm.ofModularForm, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul] at hc1
    rw [show (qExpansion 1 ((CuspForm.toModularFormₗ CuspForm.discriminant :
      ModularForm 𝒮ℒ 12) : ℍ → ℂ)).coeff 1 = 1 from ModularForm.discriminant_qExpansion_coeff_one,
      mul_one] at hc1
    have hc2 := congrArg (fun g : ℍ → ℂ ↦ (qExpansion 1 g).coeff 2) hhol_eq
    rw [hE' 2, eisensteinLogDerivSeriesCoeff_one_zero_one_zero_two] at hc2
    simp only [NonHolomorphicBhkryForm.ofModularForm, hc1.symm, zero_smul, FunLike.coe_zero,
      qExpansion_zero, map_zero] at hc2
    exact (ne_of_gt (Real.log_pos one_lt_two)) (Complex.ofReal_eq_zero.mp hc2)
  have hnotΦ : ¬ MDiff (Φ.toSlashInvariantForm : ℍ → ℂ) := fun hholΦ ↦
    hnotE ((funext fun τ ↦ by simp [Φ, NonHolomorphicBhkryForm.addModularForm] :
      (Φ.toSlashInvariantForm : ℍ → ℂ) - CuspForm.discriminant = E'.toSlashInvariantForm) ▸
      hholΦ.sub (ModularFormClass.holo CuspForm.discriminant))
  exact ⟨hnotE, hnotΦ, archPart_ne_zero_of_not_mdiff E' hnotE⟩
private lemma isModularCycleGeneratingSeries_of_form {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    IsModularCycleGeneratingSeries 𝒮ℒ k 1 (fun m ↦ (qExpansion 1 f).coeff m) :=
  (mem_modularCycleSubmodule_iff one_pos one_mem_strictPeriods_SL).mp
    ((modularCycleSubmoduleEquivModularForm (Γ := 𝒮ℒ) (k := k) one_pos
      one_mem_strictPeriods_SL).symm f).2
/-- Concrete `0`-binder existence and constant-term sharpness in weight `0` on `𝒮ℒ = SL(2, ℤ)`. -/
theorem exists_nontrivial_weight_zero_modular_cycle_sl2z :
    ∃ (Z : ℕ → ℂ) (hZ : IsModularCycleGeneratingSeries 𝒮ℒ 0 1 Z),
      Z 0 = 1 ∧ (∀ m ≥ 1, Z m = 0) ∧
      FiniteDimensional ℂ
        (LinearMap.range (cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hZ)) ∧
      ¬ ModularForm.IsCuspForm
        (cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hZ LinearMap.id) := by
  have hZ := isModularCycleGeneratingSeries_of_form (1 : ModularForm 𝒮ℒ 0)
  have hZ0 : (qExpansion 1 ((1 : ModularForm 𝒮ℒ 0) : ℍ → ℂ)).coeff 0 = 1 := by
    rw [ModularForm.qExpansion_one]; simp
  exact ⟨_, hZ, hZ0, fun m hm ↦ by rw [ModularForm.qExpansion_one]; simp [Nat.ne_of_gt hm],
    (finiteDimensional_range_cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hZ).1, by
      rw [ModularForm.isCuspForm_iff_coeffZero_eq_zero,
        qExpansion_coeff_cycleModularFormLinearMap, LinearMap.id_apply, hZ0]; exact one_ne_zero⟩
private lemma E_qExpansion_coeff_twistedDivisorPowerSum {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    {m : ℕ} (hm : 1 ≤ m) :
    (qExpansion 1 (ModularForm.E hk)).coeff m =
      (-(2 * (k : ℂ) / bernoulli k)) * twistedDivisorPowerSum (1 : ℕ →* ℂ) (k - 1) m := by
  rw [EisensteinSeries.E_qExpansion_coeff hk hk2 m, ite_eq_right (Nat.ne_of_gt hm),
    twistedDivisorPowerSum_eq, ArithmeticFunction.sigma_apply, Nat.cast_sum]
  simp only [MonoidHom.one_apply, one_smul, Nat.cast_pow]
  congr 1; exact (Nat.sum_div_divisors (n := m) (f := fun d : ℕ ↦ (d : ℂ) ^ (k - 1))).symm
private lemma isNonHolomorphicBhkryGeneratingSeries_of_form
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} {h : ℝ}
    (hh : 0 < h) (Φ : NonHolomorphicBhkryForm Γ k h) :
    IsNonHolomorphicBhkryGeneratingSeries Γ k h (scalarArchFamily Φ.archPart)
      (fun m ↦ (qExpansion h Φ.holPart).coeff m) :=
  fun ℓ ↦ ⟨Φ.smul (ℓ 1), rfl, fun m ↦ by
    rw [NonHolomorphicBhkryForm.holPart_smul, qExpansion_smul
      (analyticAt_cuspFunction_zero hh Φ.holPart_periodic Φ.holPart_mdiff Φ.holPart_bdd),
      PowerSeries.coeff_smul, smul_eq_mul,
      show ℓ ((qExpansion h Φ.holPart).coeff m) = (qExpansion h Φ.holPart).coeff m * ℓ 1 by
        simpa [smul_eq_mul] using ℓ.map_smul _ (1 : ℂ), mul_comm]⟩
/-- **Closed `0`-Binder Non-Triviality Counterexample (`δ_{m,2}` Refutation in Weight `4`)**:
proves strict modularity selectivity of the fixed-archimedean-fiber predicate on `𝒮ℒ = SL(2, ℤ)`:
`δ₂(m) = if m = 2 then 1 else 0` fails `IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 0 δ₂`, and for
the weight-`4` `c₁ = 1` reference form `E'₄` with `A₄ = scalarArchFamily E'₄.archPart`,
`eisensteinLogDerivSeriesCoeff 1 0 1 0` satisfies `IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 A₄`
whereas `δ₂` does not. -/
theorem not_isNonHolomorphicBhkryGeneratingSeries_kronecker_delta_two_sl2z :
    let δ₂ : ℕ → ℂ := fun m ↦ if m = 2 then 1 else 0
    ¬ IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 0 δ₂ ∧
      ∃ (E'₄ : NonHolomorphicBhkryForm 𝒮ℒ 4 1),
        ¬ MDiff (E'₄.toSlashInvariantForm : ℍ → ℂ) ∧ E'₄.archPart ≠ 0 ∧
        IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 (scalarArchFamily E'₄.archPart)
          (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) ∧
        ¬ IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 (scalarArchFamily E'₄.archPart) δ₂ := by
  intro δ₂; refine ⟨fun hδ ↦ ?_, ?_⟩
  · have h2 := congrFun (bhkry_same_arch_rigid_eq_of_weight_lt_twelve_sl2z
      (by norm_num : (4 : ℤ) < 12) hδ ((IsModularCycleGeneratingSeries.zero 𝒮ℒ 4 1
        (CH := ℂ)).toNonHolomorphicBhkry one_pos one_mem_strictPeriods_SL) (by simp [δ₂])) 2
    dsimp only [δ₂] at h2; simp at h2
  · obtain ⟨E'₄, hE'₄, _⟩ := exists_eisensteinLogDerivBhkryForm 4 le_rfl ⟨2, rfl⟩
      (χ := (1 : ℕ →* ℂ)) (fun _ _ ↦ by simp) 0 1 0
    have hnot4 := not_mdiff_of_eisensteinLogDeriv_weight_four E'₄ hE'₄
    have hZ₄ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 (scalarArchFamily E'₄.archPart)
        (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) :=
      (funext hE'₄) ▸ isNonHolomorphicBhkryGeneratingSeries_of_form one_pos E'₄
    refine ⟨E'₄, hnot4.1, hnot4.2, hZ₄, fun hδ ↦ ?_⟩
    have h3 := congrFun (bhkry_same_arch_rigid_eq_of_weight_lt_twelve_sl2z
      (by norm_num : (4 : ℤ) < 12) hZ₄ hδ
      (by rw [eisensteinLogDerivSeriesCoeff_eq]; simp [δ₂])) 3
    have h3' : (Real.log 3 : ℂ) = 0 := by
      rw [eisensteinLogDerivSeriesCoeff_eq] at h3
      simpa [show (3 : ℕ).divisors = {1, 3} by decide,
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three, δ₂] using h3
    exact (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 3))) (Complex.ofReal_eq_zero.mp h3')
/-- **Closed `0`-Binder Holomorphic `SL(2, ℤ)` Realizations (`E₄`, `E₆`, and `E₁₂ + Δ`)**:
instantiates `cycle_pairing_twistedDivisorPowerSum_hecke_bound` on `𝒮ℒ = SL(2, ℤ)` in weights
`4` (`E₄`, `c_E = 240, r = 3`), `6` (`E₆`, `c_E = -504, r = 5`), and `12` (`E₁₂ + Δ`, `r = 11`). -/
theorem exists_holomorphic_eisenstein_E4_E6_Delta_sl2z :
    (∃ (Z₄ : ℕ → ℂ) (_ : IsModularCycleGeneratingSeries 𝒮ℒ 4 1 Z₄),
      Z₄ 0 = 1 ∧ (∀ m ≥ 1, Z₄ m = 240 * twistedDivisorPowerSum (1 : ℕ →* ℂ) 3 m) ∧
      (∀ m ≥ 1, Z₄ m = 240 * twistedDivisorPowerSum (1 : ℕ →* ℂ) 3 m +
        (UpperHalfPlane.qExpansion 1 (0 : CuspForm 𝒮ℒ 4)).coeff m)) ∧
    (∃ (Z₆ : ℕ → ℂ) (_ : IsModularCycleGeneratingSeries 𝒮ℒ 6 1 Z₆),
      Z₆ 0 = 1 ∧ (∀ m ≥ 1, Z₆ m = (-504 : ℂ) * twistedDivisorPowerSum (1 : ℕ →* ℂ) 5 m)) ∧
    (∃ (Z₁₂ : ℕ → ℂ) (_ : IsModularCycleGeneratingSeries 𝒮ℒ 12 1 Z₁₂) (c₁₂ : ℂ),
      Z₁₂ 0 = 1 ∧
      (∀ m ≥ 1, Z₁₂ m = c₁₂ * twistedDivisorPowerSum (1 : ℕ →* ℂ) 11 m +
        (UpperHalfPlane.qExpansion 1 CuspForm.discriminant).coeff m) ∧
      (UpperHalfPlane.qExpansion 1 CuspForm.discriminant).coeff 1 = 1 ∧
      ∃ B_pet C_cusp : ℝ, 0 ≤ B_pet ∧ 0 ≤ C_cusp ∧
        (∀ m ≥ 1, ‖Z₁₂ m - c₁₂ * twistedDivisorPowerSum (1 : ℕ →* ℂ) 11 m‖ ≤
          Real.sqrt C_cusp * (m : ℝ) ^ ((12 : ℝ) / 2))) := by
  have hc4 : -(2 * (4 : ℂ) / bernoulli 4) = 240 := by
    simpa [EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 4) ⟨2, rfl⟩ 1,
      ArithmeticFunction.sigma_one] using ModularForm.E₄_qExpansion_coeff_one
  have hc6 : -(2 * (6 : ℂ) / bernoulli 6) = -504 := by
    simpa [EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 6) ⟨3, rfl⟩ 1,
      ArithmeticFunction.sigma_one] using ModularForm.E₆_qExpansion_coeff_one
  have hZ₄ := isModularCycleGeneratingSeries_of_form ModularForm.E₄
  have hZ₆ := isModularCycleGeneratingSeries_of_form ModularForm.E₆
  refine ⟨?_, ⟨_, hZ₆, EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 6) ⟨3, rfl⟩,
    fun m hm ↦ by simpa [ModularForm.E₆, hc6] using
      E_qExpansion_coeff_twistedDivisorPowerSum (k := 6) (by decide) ⟨3, rfl⟩ hm⟩, ?_⟩
  · have hE4 : ∀ m ≥ 1, (qExpansion 1 ModularForm.E₄).coeff m =
        240 * twistedDivisorPowerSum (1 : ℕ →* ℂ) 3 m := fun m hm ↦ by
      simpa [ModularForm.E₄, hc4] using
        E_qExpansion_coeff_twistedDivisorPowerSum (k := 4) (by decide) ⟨2, rfl⟩ hm
    have hdec4 : (cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hZ₄ LinearMap.id :
        ℍ → ℂ) = (ModularForm.E₄ : ℍ → ℂ) + ((0 : CuspForm 𝒮ℒ 4) : ℍ → ℂ) := by
      rw [← (eq_cycleModularFormLinearMap_iff one_pos one_mem_strictPeriods_SL hZ₄ LinearMap.id
        ModularForm.E₄).mpr fun _ ↦ rfl]; ext τ; simp
    exact ⟨_, hZ₄, EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩, hE4,
      (cycle_pairing_twistedDivisorPowerSum_hecke_bound (k := 4) one_pos one_mem_strictPeriods_SL
        hZ₄ LinearMap.id ModularForm.E₄ (0 : CuspForm 𝒮ℒ 4) hdec4 (1 : ℕ →* ℂ) 240 3 hE4).1⟩
  · let E₁₂ : ModularForm 𝒮ℒ 12 := ModularForm.E (by decide : 3 ≤ 12)
    let ϕ₁₂ : ModularForm 𝒮ℒ 12 := E₁₂ + CuspForm.toModularFormₗ CuspForm.discriminant
    let c₁₂ : ℂ := -(2 * (12 : ℂ) / bernoulli 12)
    have hZ₁₂ := isModularCycleGeneratingSeries_of_form ϕ₁₂
    have hdec12 : (cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hZ₁₂ LinearMap.id :
        ℍ → ℂ) = (E₁₂ : ℍ → ℂ) + (CuspForm.discriminant : ℍ → ℂ) := by
      rw [← (eq_cycleModularFormLinearMap_iff one_pos one_mem_strictPeriods_SL hZ₁₂ LinearMap.id
        ϕ₁₂).mpr fun _ ↦ rfl]; rfl
    obtain ⟨hm12, B_pet, C_cusp, hB0, hC0, _, _, hhecke12⟩ :=
      cycle_pairing_twistedDivisorPowerSum_hecke_bound (k := 12) one_pos one_mem_strictPeriods_SL
        hZ₁₂ LinearMap.id E₁₂ CuspForm.discriminant hdec12 (1 : ℕ →* ℂ) c₁₂ 11 fun m hm ↦ by
          simpa [E₁₂, c₁₂] using E_qExpansion_coeff_twistedDivisorPowerSum (k := 12)
            (by decide) ⟨6, rfl⟩ hm
    refine ⟨_, hZ₁₂, c₁₂, ?_, hm12, ModularForm.discriminant_qExpansion_coeff_one,
      B_pet, C_cusp, hB0, hC0, hhecke12⟩
    change (qExpansion 1 ((E₁₂ : ℍ → ℂ) + (CuspForm.discriminant : ℍ → ℂ))).coeff 0 = 1
    rw [ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, map_add,
      EisensteinSeries.E_qExpansion_coeff_zero (by decide) ⟨6, rfl⟩,
      CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL,
      add_zero]
/-- **Closed `0`-Binder Non-Holomorphic `SL(2, ℤ)` Realizations (`c₁ = 1`, Weights `4`, `12`)**:
instantiates `nonHolomorphic_cycle_pairing_eisensteinLogDeriv_hecke_bound` and fixed-fiber
`IsNonHolomorphicBhkryGeneratingSeries` on `𝒮ℒ` at `(1, 0, 1, 0)` (`S = 0` and `S = Δ`). -/
theorem exists_nonHolomorphic_bhkry_c1_one_sl2z :
    (∃ (Z₄ : ℕ → ℂ) (E'₄ : NonHolomorphicBhkryForm 𝒮ℒ 4 1)
        (_ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 (scalarArchFamily E'₄.archPart) Z₄),
      ¬ MDiff (E'₄.toSlashInvariantForm : ℍ → ℂ) ∧ E'₄.archPart ≠ 0 ∧
      (∀ m : ℕ, (qExpansion 1 E'₄.holPart).coeff m = Z₄ m) ∧
      (∀ m ≥ 1, Z₄ m = eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 m)) ∧
    (∃ (Z₁₂ : ℕ → ℂ) (Φ₁₂ E'₁₂ : NonHolomorphicBhkryForm 𝒮ℒ 12 1)
        (_ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 12 1 (scalarArchFamily E'₁₂.archPart) Z₁₂),
      ¬ MDiff (Φ₁₂.toSlashInvariantForm : ℍ → ℂ) ∧ ¬ MDiff (E'₁₂.toSlashInvariantForm : ℍ → ℂ) ∧
      Φ₁₂.archPart = E'₁₂.archPart ∧ E'₁₂.archPart ≠ 0 ∧
      Φ₁₂.holPart = E'₁₂.holPart + (CuspForm.discriminant : ℍ → ℂ) ∧
      (∀ m : ℕ, (qExpansion 1 Φ₁₂.holPart).coeff m = Z₁₂ m) ∧
      (∀ m : ℕ, (qExpansion 1 E'₁₂.holPart).coeff m =
        eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 m) ∧
      (∀ m ≥ 1, Z₁₂ m = eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 m +
        (qExpansion 1 CuspForm.discriminant).coeff m) ∧
      (qExpansion 1 CuspForm.discriminant).coeff 1 = 1 ∧
      ∃ B_pet C_cusp : ℝ, 0 ≤ B_pet ∧ 0 ≤ C_cusp ∧
        (∀ τ : ℍ, ‖petersson (12 : ℤ) (Φ₁₂.holPart - E'₁₂.holPart)
          (Φ₁₂.holPart - E'₁₂.holPart) τ‖ ≤ B_pet) ∧
        (∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, ‖Z₁₂ m -
          eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 m‖ ^ 2 ≤ C_cusp * (M : ℝ) ^ (12 : ℕ)) ∧
        (∀ m ≥ 1, ‖Z₁₂ m - eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 m‖ ≤
          Real.sqrt C_cusp * (m : ℝ) ^ ((12 : ℝ) / 2))) := by
  have hχ : ∀ d ≥ 1, ‖(1 : ℕ →* ℂ) d‖ ≤ 1 := fun _ _ ↦ by simp
  refine ⟨?_, ?_⟩
  · obtain ⟨E'₄, hE'₄, _⟩ := exists_eisensteinLogDerivBhkryForm 4 le_rfl ⟨2, rfl⟩ hχ 0 1 0
    have hnot4 := not_mdiff_of_eisensteinLogDeriv_weight_four E'₄ hE'₄
    exact ⟨_, E'₄, isNonHolomorphicBhkryGeneratingSeries_of_form one_pos E'₄, hnot4.1, hnot4.2,
      fun _ ↦ rfl, fun m _ ↦ hE'₄ m⟩
  · obtain ⟨E'₁₂, hE'₁₂, _⟩ := exists_eisensteinLogDerivBhkryForm 12 (by decide) ⟨6, rfl⟩ hχ 0 1 0
    let Φ₁₂ := E'₁₂.addModularForm one_pos one_mem_strictPeriods_SL
      (CuspForm.toModularFormₗ CuspForm.discriminant)
    have hnot12 := not_mdiff_of_eisensteinLogDeriv_weight_twelve E'₁₂ hE'₁₂
    obtain ⟨harch, hhol, hsplit, B_pet, C_cusp, hB0, hC0, hpet, hbessel, hhecke⟩ :=
      nonHolomorphic_cycle_pairing_eisensteinLogDeriv_hecke_bound (k := 12) one_pos
        one_mem_strictPeriods_SL LinearMap.id Φ₁₂ E'₁₂ (fun _ ↦ rfl) CuspForm.discriminant rfl
        (1 : ℕ →* ℂ) 0 1 0 (fun m _ ↦ hE'₁₂ m)
    exact ⟨_, Φ₁₂, E'₁₂, isNonHolomorphicBhkryGeneratingSeries_of_form one_pos Φ₁₂, hnot12.2.1,
      hnot12.1, harch, hnot12.2.2, hhol, fun _ ↦ rfl, hE'₁₂, hsplit,
      ModularForm.discriminant_qExpansion_coeff_one, B_pet, C_cusp, hB0, hC0, hpet, hbessel, hhecke⟩
end PoincareConstructionAndWitnesses
end PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
