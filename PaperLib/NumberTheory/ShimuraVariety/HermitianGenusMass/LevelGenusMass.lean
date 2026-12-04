/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.HermitianWittHasse

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-!
# Local Adic Unitary Groups, Level Genera, and Orbit-Stabilizer Mass Formula

Let $E / F$ be a CM quadratic extension ($[E : F] = 2$, $\sigma \ne 1$, $F$ totally real, $E$
totally complex), let $(W, H)$ be a finite-dimensional Hermitian space over $(E / F, \sigma)$
(`PaperLib.UnitaryShimura.CMHermitianSpace`), and let $N \subseteq W$ be a full
$\mathcal{O}_E$-lattice. Building on `HermitianWittHasse` and following H. Braun (*Ann. of Math.*
(2) **42** (1941), 831–868), G. Shimura (*Euler Products and Eisenstein Series*, CBMS **93**, AMS,
1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ. Math. Inst. Hautes Études Sci.* **93**
(2001), 149–196), this module defines local $\mathfrak{p}$-adic unitary groups, open compact
lattice stabilizers, and $K$-level genera, and proves under standard Lean axioms (`0`
megatheorems):

1. **Local adic unitary groups and stabilizers**: `localAdicUnitary`, `localAdicStabilizer`,
   `toAdicUnitary`, `AdicTransporter`, and `AdicLevelCoset`.
2. **Global $K$-level genus classes and automorphism groups**: `LevelGenus`,
   `LevelGenusClass`, `LevelAut`, and `levelGenusMass`.
3. **Finiteness and finite-index Orbit-Stabilizer mass scaling**:
   `finite_cmLevelAut_of_isTotallyPosDef`, `finite_cmLevelGenusClass_of_isTotallyPosDef`, and
   `cmLevelGenusMass_eq_prod_relIndex_mul`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus HermitianWittHasse
open scoped NumberField TensorProduct AdicLatticeGluing GenusInvariance AdicHermitianGenus
  HermitianWittHasse

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LevelGenusMass
section AdicLevelGenusAndMass

variable {F E W : Type*} [Field F] [NumberField F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
  [AddCommGroup W] [Module E W] [Module F W] [IsScalarTower F E W]

/-- Local `𝔭`-adic unitary group of `(W, H)`: `F_𝔭`-linear automorphisms of `F_𝔭 ⊗[F] W`
commuting with the `E`-action and preserving `H.quadFForm.baseChange (𝔭.adicCompletion F)`. -/
@[expose]
def localAdicUnitary (H : CMHermitianSpace F E σ W) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    Subgroup ((𝔭.adicCompletion F ⊗[F] W) ≃ₗ[𝔭.adicCompletion F]
      (𝔭.adicCompletion F ⊗[F] W)) where
  carrier := {f |
    (∀ a : E, f.toLinearMap ∘ₗ
        ((LinearMap.lsmul E W a).restrictScalars F).baseChange (𝔭.adicCompletion F) =
      ((LinearMap.lsmul E W a).restrictScalars F).baseChange (𝔭.adicCompletion F) ∘ₗ
        f.toLinearMap) ∧
    ∀ z : 𝔭.adicCompletion F ⊗[F] W,
      H.quadFForm.baseChange (𝔭.adicCompletion F) (f z) =
        H.quadFForm.baseChange (𝔭.adicCompletion F) z}
  one_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  mul_mem' {f g} hf hg := ⟨fun a ↦ LinearMap.ext fun z ↦ by
      have hf_z := LinearMap.congr_fun (hf.1 a) (g z)
      have hg_z := LinearMap.congr_fun (hg.1 a) z
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hf_z hg_z ⊢
      exact (congrArg f hg_z).trans hf_z,
    fun z ↦ (hf.2 (g z)).trans (hg.2 z)⟩
  inv_mem' {f} hf := ⟨fun a ↦ LinearMap.ext fun z ↦ f.injective <| by
      have hz := LinearMap.congr_fun (hf.1 a) (f.symm z)
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hz ⊢
      rw [f.apply_symm_apply] at hz
      change f (f.symm (((LinearMap.lsmul E W a).restrictScalars F).baseChange
          (𝔭.adicCompletion F) z)) =
        f (((LinearMap.lsmul E W a).restrictScalars F).baseChange (𝔭.adicCompletion F) (f.symm z))
      exact (f.apply_symm_apply _).trans hz.symm,
    fun z ↦ by
      change H.quadFForm.baseChange (𝔭.adicCompletion F) (f.symm z) = _
      rw [← hf.2 (f.symm z), f.apply_symm_apply]⟩

/-- Defining membership criterion for `localAdicUnitary H 𝔭`. -/
theorem mem_localAdicUnitary_iff {H : CMHermitianSpace F E σ W} {𝔭 : HeightOneSpectrum (𝓞 F)}
    {f : (𝔭.adicCompletion F ⊗[F] W) ≃ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] W)} :
    f ∈ localAdicUnitary H 𝔭 ↔
      (∀ a : E, f.toLinearMap ∘ₗ
          ((LinearMap.lsmul E W a).restrictScalars F).baseChange (𝔭.adicCompletion F) =
        ((LinearMap.lsmul E W a).restrictScalars F).baseChange (𝔭.adicCompletion F) ∘ₗ
          f.toLinearMap) ∧
      ∀ z : 𝔭.adicCompletion F ⊗[F] W,
        H.quadFForm.baseChange (𝔭.adicCompletion F) (f z) =
          H.quadFForm.baseChange (𝔭.adicCompletion F) z := by rfl

/-- Open compact stabilizer subgroup `{g ∈ localAdicUnitary H 𝔭 | g(Λ) = Λ}` of an
`𝓞_{F_𝔭}`-lattice `Λ ⊆ F_𝔭 ⊗[F] W`. -/
@[expose]
def localAdicStabilizer (H : CMHermitianSpace F E σ W) (𝔭 : HeightOneSpectrum (𝓞 F))
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] W)) :
    Subgroup (localAdicUnitary H 𝔭) where
  carrier := {g : localAdicUnitary H 𝔭 | ∀ z : 𝔭.adicCompletion F ⊗[F] W, g.1 z ∈ Λ ↔ z ∈ Λ}
  one_mem' _ := Iff.rfl
  mul_mem' {g₁ g₂} hg₁ hg₂ z := (hg₁ (g₂.1 z)).trans (hg₂ z)
  inv_mem' {g} hg z := by
    change g.1.symm z ∈ Λ ↔ z ∈ Λ
    have hz := hg (g.1.symm z)
    rw [g.1.apply_symm_apply] at hz
    exact hz.symm

/-- Pointwise membership criterion for `localAdicStabilizer H 𝔭 Λ`. -/
theorem mem_localAdicStabilizer_iff {H : CMHermitianSpace F E σ W} {𝔭 : HeightOneSpectrum (𝓞 F)}
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] W)}
    {g : localAdicUnitary H 𝔭} :
    g ∈ localAdicStabilizer H 𝔭 Λ ↔ ∀ z : 𝔭.adicCompletion F ⊗[F] W, g.1 z ∈ Λ ↔ z ∈ Λ := by rfl

/-- Equivalence of `g ∈ localAdicStabilizer H 𝔭 Λ` with `Submodule.map` invariance of `Λ`. -/
theorem mem_localAdicStabilizer_iff_map_eq {H : CMHermitianSpace F E σ W}
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] W)}
    {g : localAdicUnitary H 𝔭} :
    g ∈ localAdicStabilizer H 𝔭 Λ ↔
      Λ.map (g.1.toLinearMap.restrictScalars (𝔭.adicCompletionIntegers F)) = Λ := by
  rw [mem_localAdicStabilizer_iff]
  refine ⟨fun hg ↦ le_antisymm ?_ fun z hz ↦ ?_, fun hmap z ↦ ⟨fun hgz ↦ ?_, fun hz ↦ ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hg x).mpr hx
  · refine ⟨g.1.symm z, ?_, g.1.apply_symm_apply z⟩
    have hsym := hg (g.1.symm z)
    rw [g.1.apply_symm_apply] at hsym
    exact hsym.mp hz
  · rw [← hmap] at hgz
    obtain ⟨x, hx, hgx⟩ := hgz
    rwa [← g.1.injective hgx]
  · rw [← hmap]
    exact ⟨z, hz, rfl⟩

/-- Base change of a global `H`-isometry `Φ : W ≃ₗ[E] W` to `localAdicUnitary H 𝔭`. -/
@[expose]
def toAdicUnitary (H : CMHermitianSpace F E σ W) (𝔭 : HeightOneSpectrum (𝓞 F))
    (Φ : W ≃ₗ[E] W) (hΦ : ∀ u w : W, H.form (Φ u) (Φ w) = H.form u w) :
    localAdicUnitary H 𝔭 :=
  let f𝔭 := (Φ.restrictScalars F).baseChange F (𝔭.adicCompletion F) W W
  have hcomp_quad : (H.quadFForm.baseChange (𝔭.adicCompletion F)).comp f𝔭.toLinearMap =
      H.quadFForm.baseChange (𝔭.adicCompletion F) := _root_.baseChange_ext fun w ↦ by
    change H.quadFForm.baseChange (𝔭.adicCompletion F) (f𝔭 ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] w)) =
      H.quadFForm.baseChange (𝔭.adicCompletion F) ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] w)
    simp [f𝔭, LinearEquiv.baseChange, CMHermitianSpace.quadFForm_apply, hΦ w w]
  ⟨f𝔭, fun a ↦ LinearMap.restrictScalars_injective F (TensorProduct.ext' fun r w ↦ by
      change f𝔭 (((LinearMap.lsmul E W a).restrictScalars F).baseChange (𝔭.adicCompletion F)
          (r ⊗ₜ[F] w)) =
        ((LinearMap.lsmul E W a).restrictScalars F).baseChange (𝔭.adicCompletion F)
          (f𝔭 (r ⊗ₜ[F] w))
      simp [f𝔭, LinearEquiv.baseChange]),
    fun z ↦ QuadraticMap.congr_fun hcomp_quad z⟩

/-- Underlying linear equivalence of `toAdicUnitary`. -/
@[scoped simp]
theorem coe_toLocalAdicUnitary (H : CMHermitianSpace F E σ W) (𝔭 : HeightOneSpectrum (𝓞 F))
    (Φ : W ≃ₗ[E] W) (hΦ : ∀ u w : W, H.form (Φ u) (Φ w) = H.form u w) :
    (toAdicUnitary H 𝔭 Φ hΦ).1 =
      (Φ.restrictScalars F).baseChange F (𝔭.adicCompletion F) W W := by rfl

private theorem toAdicUnitary_refl (H : CMHermitianSpace F E σ W) (𝔭 : HeightOneSpectrum (𝓞 F))
    (hrefl : ∀ u w : W, H.form (LinearEquiv.refl E W u) (LinearEquiv.refl E W w) = H.form u w) :
    toAdicUnitary H 𝔭 (LinearEquiv.refl E W) hrefl = 1 := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.restrictScalars_injective F
  exact TensorProduct.ext' fun r w ↦ by
    change ((LinearEquiv.refl E W).restrictScalars F).baseChange F (𝔭.adicCompletion F) W W
      (r ⊗ₜ[F] w) = r ⊗ₜ[F] w
    simp [LinearEquiv.baseChange]

private theorem toAdicUnitary_mul (H : CMHermitianSpace F E σ W) (𝔭 : HeightOneSpectrum (𝓞 F))
    (Ψ Φ : W ≃ₗ[E] W) (hΨ : ∀ u w : W, H.form (Ψ u) (Ψ w) = H.form u w)
    (hΦ : ∀ u w : W, H.form (Φ u) (Φ w) = H.form u w)
    (hΨΦ : ∀ u w : W, H.form ((Ψ * Φ) u) ((Ψ * Φ) w) = H.form u w) :
    toAdicUnitary H 𝔭 (Ψ * Φ) hΨΦ =
      toAdicUnitary H 𝔭 Ψ hΨ * toAdicUnitary H 𝔭 Φ hΦ := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.restrictScalars_injective F
  exact TensorProduct.ext' fun r w ↦ by
    change ((Ψ * Φ).restrictScalars F).baseChange F (𝔭.adicCompletion F) W W (r ⊗ₜ[F] w) =
      ((Ψ.restrictScalars F).baseChange F (𝔭.adicCompletion F) W W)
        (((Φ.restrictScalars F).baseChange F (𝔭.adicCompletion F) W W) (r ⊗ₜ[F] w))
    simp [LinearEquiv.baseChange]

section WithOELattice

variable [Module (𝓞 E) W]

/-- A global `H`-isometry `Φ` mapping `M₁` onto `M₂` carries `(M₁)_𝔭` onto `(M₂)_𝔭`. -/
theorem toAdicUnitary_mem_adicBaseLattice_iff (H : CMHermitianSpace F E σ W)
    (𝔭 : HeightOneSpectrum (𝓞 F)) {M₁ M₂ : Submodule (𝓞 E) W} (Φ : W ≃ₗ[E] W)
    (hΦ_form : ∀ u w : W, H.form (Φ u) (Φ w) = H.form u w)
    (hΦ_lat : ∀ w : W, Φ w ∈ M₂ ↔ w ∈ M₁) (z : 𝔭.adicCompletion F ⊗[F] W) :
    (toAdicUnitary H 𝔭 Φ hΦ_form).1 z ∈ adicBaseLattice F 𝔭 M₂ ↔
      z ∈ adicBaseLattice F 𝔭 M₁ := by
  have hmap_le : ∀ (e : W ≃ₗ[E] W) (L₁ L₂ : Submodule (𝓞 E) W), (∀ w : W, w ∈ L₁ → e w ∈ L₂) →
      ∀ y ∈ adicBaseLattice F 𝔭 L₁,
        ((e.restrictScalars F).baseChange F (𝔭.adicCompletion F) W W) y ∈
          adicBaseLattice F 𝔭 L₂ := fun e L₁ L₂ he y hy ↦
    (Submodule.span_le.mpr
      (fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ Submodule.subset_span ⟨e w, he w hw, rfl⟩) :
      adicBaseLattice F 𝔭 L₁ ≤ (adicBaseLattice F 𝔭 L₂).comap
        ((((e.restrictScalars F).baseChange F (𝔭.adicCompletion F) W W).restrictScalars
          (𝔭.adicCompletionIntegers F)).toLinearMap)) hy
  rw [coe_toLocalAdicUnitary]
  refine ⟨fun hfz ↦ ?_, hmap_le Φ M₁ M₂ (fun w hw ↦ (hΦ_lat w).mpr hw) z⟩
  have hsym := hmap_le Φ.symm M₂ M₁ (fun w hw ↦ by
    have hfw := hΦ_lat (Φ.symm w)
    rw [Φ.apply_symm_apply] at hfw
    exact hfw.mp hw) _ hfz
  rwa [show ((Φ.symm.restrictScalars F).baseChange F (𝔭.adicCompletion F) W W)
      (((Φ.restrictScalars F).baseChange F (𝔭.adicCompletion F) W W) z) = z from
    (((Φ.restrictScalars F).baseChange F (𝔭.adicCompletion F) W W).symm_apply_apply z)] at hsym

/-- Subtype of local `𝔭`-adic unitary elements mapping `N_𝔭` onto `M_𝔭`. -/
@[expose]
def AdicTransporter (H : CMHermitianSpace F E σ W) (N M : Submodule (𝓞 E) W)
    (𝔭 : HeightOneSpectrum (𝓞 F)) : Type _ :=
  {g : localAdicUnitary H 𝔭 //
    ∀ z : 𝔭.adicCompletion F ⊗[F] W,
      g.1 z ∈ adicBaseLattice F 𝔭 M ↔ z ∈ adicBaseLattice F 𝔭 N}

/-- Coercion from `AdicTransporter H N M 𝔭` to `localAdicUnitary H 𝔭`. -/
scoped instance instCoeOutAdicTransporter (H : CMHermitianSpace F E σ W)
    (N M : Submodule (𝓞 E) W) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    CoeOut (AdicTransporter H N M 𝔭) (localAdicUnitary H 𝔭) :=
  ⟨Subtype.val⟩

/-- `InSameCMHermitianGenus H N M` is equivalent to nonemptiness of `AdicTransporter H N M 𝔭`
at every finite place `𝔭`. -/
theorem inSameCMHermitianGenus_iff_nonempty_adicTransporter
    (H : CMHermitianSpace F E σ W) (N M : Submodule (𝓞 E) W) :
    InSameCMHermitianGenus H N M ↔
      ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Nonempty (AdicTransporter H N M 𝔭) :=
  ⟨fun h 𝔭 ↦
      let ⟨f, hc, hq, hl⟩ := h 𝔭
      ⟨⟨⟨f, hc, hq⟩, hl⟩⟩,
    fun h 𝔭 ↦
        let ⟨⟨⟨f, hc, hq⟩, hl⟩⟩ := h 𝔭
        ⟨f, hc, hq, hl⟩⟩

/-- Right `K𝔭`-coset setoid `g₁ ~ g₂ ↔ g₁⁻¹ * g₂ ∈ K𝔭` on `AdicTransporter H N M 𝔭`. -/
@[expose]
def adicLevelSetoid (H : CMHermitianSpace F E σ W) (N M : Submodule (𝓞 E) W)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (K𝔭 : Subgroup (localAdicUnitary H 𝔭)) :
    Setoid (AdicTransporter H N M 𝔭) where
  r g₁ g₂ := g₁.1⁻¹ * g₂.1 ∈ K𝔭
  iseqv :=
    ⟨fun _ ↦ by
      rw [inv_mul_cancel]
      exact K𝔭.one_mem,
     fun h ↦ by simpa [mul_inv_rev] using K𝔭.inv_mem h,
     fun h₁₂ h₂₃ ↦ by simpa [mul_assoc] using K𝔭.mul_mem h₁₂ h₂₃⟩

/-- Relation of `adicLevelSetoid`. -/
@[scoped simp]
theorem adicLevelSetoid_rel (H : CMHermitianSpace F E σ W) (N M : Submodule (𝓞 E) W)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (K𝔭 : Subgroup (localAdicUnitary H 𝔭))
    (g₁ g₂ : AdicTransporter H N M 𝔭) :
    (adicLevelSetoid H N M 𝔭 K𝔭).r g₁ g₂ ↔ g₁.1⁻¹ * g₂.1 ∈ K𝔭 := by rfl

/-- Right `K𝔭`-cosets of local `𝔭`-adic unitary transporters from `N_𝔭` to `M_𝔭`. -/
@[expose]
def AdicLevelCoset (H : CMHermitianSpace F E σ W) (N M : Submodule (𝓞 E) W)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (K𝔭 : Subgroup (localAdicUnitary H 𝔭)) : Type _ :=
  Quotient (adicLevelSetoid H N M 𝔭 K𝔭)

/-- `Finite` instance on `AdicLevelCoset` when `AdicTransporter` is finite. -/
scoped instance instFiniteAdicLevelCoset (H : CMHermitianSpace F E σ W)
    (N M : Submodule (𝓞 E) W) (𝔭 : HeightOneSpectrum (𝓞 F))
    (K𝔭 : Subgroup (localAdicUnitary H 𝔭)) [Finite (AdicTransporter H N M 𝔭)] :
    Finite (AdicLevelCoset H N M 𝔭 K𝔭) :=
  Quotient.finite _

/-- Left multiplication on `AdicLevelCoset` by a global `H`-isometry `Φ` mapping `M₁`
onto `M₂`. -/
@[expose]
def mapLevelCoset (H : CMHermitianSpace F E σ W) (N M₁ M₂ : Submodule (𝓞 E) W)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (K𝔭 : Subgroup (localAdicUnitary H 𝔭))
    (Φ : W ≃ₗ[E] W) (hΦ_form : ∀ u w : W, H.form (Φ u) (Φ w) = H.form u w)
    (hΦ_lat : ∀ w : W, Φ w ∈ M₂ ↔ w ∈ M₁) :
    AdicLevelCoset H N M₁ 𝔭 K𝔭 → AdicLevelCoset H N M₂ 𝔭 K𝔭 :=
  Quotient.lift
    (fun g ↦ Quotient.mk (adicLevelSetoid H N M₂ 𝔭 K𝔭)
      ⟨toAdicUnitary H 𝔭 Φ hΦ_form * g.1, fun z ↦
        (toAdicUnitary_mem_adicBaseLattice_iff H 𝔭 Φ hΦ_form hΦ_lat (g.1.1 z)).trans (g.2 z)⟩)
    (fun g₁ g₂ hrel ↦ Quotient.sound <| by
      have hg : g₁.1⁻¹ * g₂.1 ∈ K𝔭 := hrel
      change (toAdicUnitary H 𝔭 Φ hΦ_form * g₁.1)⁻¹ *
        (toAdicUnitary H 𝔭 Φ hΦ_form * g₂.1) ∈ K𝔭
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact hg)

/-- Evaluation of `mapLevelCoset` on a coset representative `g`. -/
@[scoped simp]
theorem mapLevelCoset_mk (H : CMHermitianSpace F E σ W) (N M₁ M₂ : Submodule (𝓞 E) W)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (K𝔭 : Subgroup (localAdicUnitary H 𝔭))
    (Φ : W ≃ₗ[E] W) (hΦ_form : ∀ u w : W, H.form (Φ u) (Φ w) = H.form u w)
    (hΦ_lat : ∀ w : W, Φ w ∈ M₂ ↔ w ∈ M₁) (g : AdicTransporter H N M₁ 𝔭) :
    mapLevelCoset H N M₁ M₂ 𝔭 K𝔭 Φ hΦ_form hΦ_lat
      (Quotient.mk (adicLevelSetoid H N M₁ 𝔭 K𝔭) g) =
    Quotient.mk (adicLevelSetoid H N M₂ 𝔭 K𝔭)
      ⟨toAdicUnitary H 𝔭 Φ hΦ_form * g.1, fun z ↦
        (toAdicUnitary_mem_adicBaseLattice_iff H 𝔭 Φ hΦ_form hΦ_lat (g.1.1 z)).trans
          (g.2 z)⟩ := by rfl

/-- Identity functoriality of `mapLevelCoset`. -/
@[scoped simp]
theorem mapLevelCoset_refl (H : CMHermitianSpace F E σ W) (N M : Submodule (𝓞 E) W)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (K𝔭 : Subgroup (localAdicUnitary H 𝔭))
    (hf : ∀ u w : W, H.form (LinearEquiv.refl E W u) (LinearEquiv.refl E W w) = H.form u w)
    (hl : ∀ w : W, LinearEquiv.refl E W w ∈ M ↔ w ∈ M)
    (c : AdicLevelCoset H N M 𝔭 K𝔭) :
    mapLevelCoset H N M M 𝔭 K𝔭 (LinearEquiv.refl E W) hf hl c = c := by
  induction c using Quotient.inductionOn with
  | h g =>
    dsimp only [mapLevelCoset, Quotient.lift_mk]
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    dsimp only
    rw [toAdicUnitary_refl, one_mul]

private theorem mapLevelCoset_eq_self_of_eq_refl (H : CMHermitianSpace F E σ W)
    (N M : Submodule (𝓞 E) W) (𝔭 : HeightOneSpectrum (𝓞 F))
    (K𝔭 : Subgroup (localAdicUnitary H 𝔭)) {Φ : W ≃ₗ[E] W} (hΦ_eq : Φ = LinearEquiv.refl E W)
    (hf : ∀ u w : W, H.form (Φ u) (Φ w) = H.form u w)
    (hl : ∀ w : W, Φ w ∈ M ↔ w ∈ M)
    (c : AdicLevelCoset H N M 𝔭 K𝔭) :
    mapLevelCoset H N M M 𝔭 K𝔭 Φ hf hl c = c := by
  subst hΦ_eq
  exact mapLevelCoset_refl H N M 𝔭 K𝔭 hf hl c

/-- Composition functoriality of `mapLevelCoset`. -/
theorem mapLevelCoset_mul (H : CMHermitianSpace F E σ W)
    (N M₁ M₂ M₃ : Submodule (𝓞 E) W) (𝔭 : HeightOneSpectrum (𝓞 F))
    (K𝔭 : Subgroup (localAdicUnitary H 𝔭)) (Ψ Φ : W ≃ₗ[E] W)
    (hΨ_form : ∀ u w : W, H.form (Ψ u) (Ψ w) = H.form u w)
    (hΦ_form : ∀ u w : W, H.form (Φ u) (Φ w) = H.form u w)
    (hΨ_lat : ∀ w : W, Ψ w ∈ M₃ ↔ w ∈ M₂)
    (hΦ_lat : ∀ w : W, Φ w ∈ M₂ ↔ w ∈ M₁)
    (hΨΦ_form : ∀ u w : W, H.form ((Ψ * Φ) u) ((Ψ * Φ) w) = H.form u w)
    (hΨΦ_lat : ∀ w : W, (Ψ * Φ) w ∈ M₃ ↔ w ∈ M₁)
    (c : AdicLevelCoset H N M₁ 𝔭 K𝔭) :
    mapLevelCoset H N M₁ M₃ 𝔭 K𝔭 (Ψ * Φ) hΨΦ_form hΨΦ_lat c =
      mapLevelCoset H N M₂ M₃ 𝔭 K𝔭 Ψ hΨ_form hΨ_lat
        (mapLevelCoset H N M₁ M₂ 𝔭 K𝔭 Φ hΦ_form hΦ_lat c) := by
  induction c using Quotient.inductionOn with
  | h g =>
    dsimp only [mapLevelCoset, Quotient.lift_mk]
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    dsimp only
    rw [toAdicUnitary_mul H 𝔭 Ψ Φ hΨ_form hΦ_form hΨΦ_form, mul_assoc]

/-- The `K`-level genus space `LevelGenus H N S K` of pairs `⟨M, c⟩` consisting of a genus
representative `M : CMHermitianGenus H N` and a tuple `c` of right `K 𝔭`-cosets on `S`. -/
@[expose]
def LevelGenus (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭)) : Type _ :=
  (M : CMHermitianGenus H N) × ∀ 𝔭 : S, AdicLevelCoset H N M.1 𝔭.1 (K 𝔭.1)

/-- `Finite` instance on `LevelGenus` from finiteness of the genus and local coset fibers. -/
scoped instance instFiniteLevelGenus (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭))
    [Finite (CMHermitianGenus H N)]
    [∀ (M : CMHermitianGenus H N) (𝔭 : S), Finite (AdicLevelCoset H N M.1 𝔭.1 (K 𝔭.1))] :
    Finite (LevelGenus H N S K) :=
  inferInstanceAs
    (Finite ((M : CMHermitianGenus H N) × ∀ 𝔭 : S, AdicLevelCoset H N M.1 𝔭.1 (K 𝔭.1)))

/-- Global `H`-isometry equivalence between two `K`-level genus pairs `x₁, x₂`. -/
@[expose]
def IsLevelIsometric (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭))
    (x₁ x₂ : LevelGenus H N S K) : Prop :=
  ∃ (Φ : W ≃ₗ[E] W) (hΦ_form : ∀ u w : W, H.form (Φ u) (Φ w) = H.form u w)
    (hΦ_lat : ∀ w : W, Φ w ∈ x₂.1.1 ↔ w ∈ x₁.1.1),
    ∀ 𝔭 : S,
      mapLevelCoset H N x₁.1.1 x₂.1.1 𝔭.1 (K 𝔭.1) Φ hΦ_form hΦ_lat (x₁.2 𝔭) = x₂.2 𝔭

/-- Reflexivity of `IsLevelIsometric`. -/
theorem IsLevelIsometric.refl (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭))
    (x : LevelGenus H N S K) : IsLevelIsometric H N S K x x :=
  ⟨LinearEquiv.refl E W, fun _ _ ↦ rfl, fun _ ↦ Iff.rfl,
    fun 𝔭 ↦ mapLevelCoset_refl H N x.1.1 𝔭.1 (K 𝔭.1) _ _ (x.2 𝔭)⟩

/-- Symmetry of `IsLevelIsometric`. -/
theorem IsLevelIsometric.symm {H : CMHermitianSpace F E σ W} {N : Submodule (𝓞 E) W}
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    {K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭)}
    {x₁ x₂ : LevelGenus H N S K} (h : IsLevelIsometric H N S K x₁ x₂) :
    IsLevelIsometric H N S K x₂ x₁ := by
  obtain ⟨Φ, hΦ_form, hΦ_lat, hΦ_coset⟩ := h
  have hsym_form : ∀ u w : W, H.form (Φ.symm u) (Φ.symm w) = H.form u w := fun u w ↦ by
    rw [← hΦ_form (Φ.symm u) (Φ.symm w), Φ.apply_symm_apply, Φ.apply_symm_apply]
  have hsym_lat : ∀ w : W, Φ.symm w ∈ x₁.1.1 ↔ w ∈ x₂.1.1 := fun w ↦ by
    have hw := hΦ_lat (Φ.symm w)
    rw [Φ.apply_symm_apply] at hw
    exact hw.symm
  refine ⟨Φ.symm, hsym_form, hsym_lat, fun 𝔭 ↦ ?_⟩
  have hcomp := mapLevelCoset_mul H N x₁.1.1 x₂.1.1 x₁.1.1 𝔭.1 (K 𝔭.1) Φ.symm Φ
    hsym_form hΦ_form hsym_lat hΦ_lat
    (fun u w ↦ (hsym_form (Φ u) (Φ w)).trans (hΦ_form u w))
    (fun w ↦ (hsym_lat (Φ w)).trans (hΦ_lat w)) (x₁.2 𝔭)
  have hid := mapLevelCoset_eq_self_of_eq_refl H N x₁.1.1 𝔭.1 (K 𝔭.1)
    (Φ := Φ.symm * Φ) (LinearEquiv.ext fun w ↦ Φ.symm_apply_apply w)
    (fun u w ↦ (hsym_form (Φ u) (Φ w)).trans (hΦ_form u w))
    (fun w ↦ (hsym_lat (Φ w)).trans (hΦ_lat w)) (x₁.2 𝔭)
  exact (congrArg _ (hΦ_coset 𝔭).symm).trans (hcomp.symm.trans hid)

/-- Transitivity of `IsLevelIsometric`. -/
theorem IsLevelIsometric.trans {H : CMHermitianSpace F E σ W} {N : Submodule (𝓞 E) W}
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    {K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭)}
    {x₁ x₂ x₃ : LevelGenus H N S K} (h₁₂ : IsLevelIsometric H N S K x₁ x₂)
    (h₂₃ : IsLevelIsometric H N S K x₂ x₃) : IsLevelIsometric H N S K x₁ x₃ := by
  obtain ⟨Φ, hΦ_form, hΦ_lat, hΦ_coset⟩ := h₁₂
  obtain ⟨Ψ, hΨ_form, hΨ_lat, hΨ_coset⟩ := h₂₃
  refine ⟨Ψ * Φ, fun u w ↦ (hΨ_form (Φ u) (Φ w)).trans (hΦ_form u w),
    fun w ↦ (hΨ_lat (Φ w)).trans (hΦ_lat w), fun 𝔭 ↦ ?_⟩
  exact (mapLevelCoset_mul H N x₁.1.1 x₂.1.1 x₃.1.1 𝔭.1 (K 𝔭.1) Ψ Φ
    hΨ_form hΦ_form hΨ_lat hΦ_lat
    (fun u w ↦ (hΨ_form (Φ u) (Φ w)).trans (hΦ_form u w))
    (fun w ↦ (hΨ_lat (Φ w)).trans (hΦ_lat w)) (x₁.2 𝔭)).trans
    ((congrArg _ (hΦ_coset 𝔭)).trans (hΨ_coset 𝔭))

/-- Global-isometry setoid on `LevelGenus H N S K`. -/
@[expose]
def levelGenusSetoid (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭)) :
    Setoid (LevelGenus H N S K) where
  r := IsLevelIsometric H N S K
  iseqv := ⟨IsLevelIsometric.refl H N S K, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Global isometry classes `[M, c]` in the `K`-level genus `LevelGenus H N S K`. -/
@[expose]
def LevelGenusClass (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭)) : Type _ :=
  Quotient (levelGenusSetoid H N S K)

/-- `Finite` instance on `LevelGenusClass` when `LevelGenus` is finite. -/
scoped instance instFiniteLevelGenusClass (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭))
    [Finite (LevelGenus H N S K)] :
    Finite (LevelGenusClass H N S K) :=
  Quotient.finite _

/-- `K`-level unitary automorphism group `LevelAut H N S K x`: the subgroup of
`CMLatticeAut H x.1.1` fixing every `K 𝔭`-coset `x.2 𝔭` (`𝔭 ∈ S`). -/
@[expose]
def LevelAut (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭))
    (x : LevelGenus H N S K) : Subgroup (CMLatticeAut H x.1.1) where
  carrier := {γ : CMLatticeAut H x.1.1 |
    ∀ 𝔭 : S,
      mapLevelCoset H N x.1.1 x.1.1 𝔭.1 (K 𝔭.1) γ.1 γ.2.1 γ.2.2 (x.2 𝔭) = x.2 𝔭}
  one_mem' 𝔭 := mapLevelCoset_refl H N x.1.1 𝔭.1 (K 𝔭.1) _ _ (x.2 𝔭)
  mul_mem' {γ₁ γ₂} hγ₁ hγ₂ 𝔭 :=
    (mapLevelCoset_mul H N x.1.1 x.1.1 x.1.1 𝔭.1 (K 𝔭.1) γ₁.1 γ₂.1
      γ₁.2.1 γ₂.2.1 γ₁.2.2 γ₂.2.2 (γ₁ * γ₂).2.1 (γ₁ * γ₂).2.2 (x.2 𝔭)).trans
      ((congrArg _ (hγ₂ 𝔭)).trans (hγ₁ 𝔭))
  inv_mem' {γ} hγ 𝔭 := by
    have hcomp := mapLevelCoset_mul H N x.1.1 x.1.1 x.1.1 𝔭.1 (K 𝔭.1)
      (γ⁻¹ : CMLatticeAut H x.1.1).1 γ.1 (γ⁻¹).2.1 γ.2.1 (γ⁻¹).2.2 γ.2.2
      (γ⁻¹ * γ).2.1 (γ⁻¹ * γ).2.2 (x.2 𝔭)
    have hid := mapLevelCoset_eq_self_of_eq_refl H N x.1.1 𝔭.1 (K 𝔭.1)
      (congrArg Subtype.val (inv_mul_cancel γ)) (γ⁻¹ * γ).2.1 (γ⁻¹ * γ).2.2 (x.2 𝔭)
    exact (congrArg _ (hγ 𝔭).symm).trans (hcomp.symm.trans hid)

/-- Defining membership criterion for `LevelAut H N S K x`. -/
theorem mem_levelAut_iff {H : CMHermitianSpace F E σ W} {N : Submodule (𝓞 E) W}
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    {K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭)}
    {x : LevelGenus H N S K} {γ : CMLatticeAut H x.1.1} :
    γ ∈ LevelAut H N S K x ↔
      ∀ 𝔭 : S,
        mapLevelCoset H N x.1.1 x.1.1 𝔭.1 (K 𝔭.1) γ.1 γ.2.1 γ.2.2 (x.2 𝔭) = x.2 𝔭 := by
  rfl

private theorem natCard_cmLevelAut_eq_of_isometric {H : CMHermitianSpace F E σ W}
    {N : Submodule (𝓞 E) W} {S : Finset (HeightOneSpectrum (𝓞 F))}
    {K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭)}
    {x₁ x₂ : LevelGenus H N S K} (h : IsLevelIsometric H N S K x₁ x₂) :
    Nat.card (LevelAut H N S K x₁) = Nat.card (LevelAut H N S K x₂) := by
  obtain ⟨Φ, hΦ_form, hΦ_lat, hΦ_coset⟩ := h
  have hsym_form : ∀ u w : W, H.form (Φ.symm u) (Φ.symm w) = H.form u w := fun u w ↦ by
    rw [← hΦ_form (Φ.symm u) (Φ.symm w), Φ.apply_symm_apply, Φ.apply_symm_apply]
  have hsym_lat : ∀ w : W, Φ.symm w ∈ x₁.1.1 ↔ w ∈ x₂.1.1 := fun w ↦ by
    have hw := hΦ_lat (Φ.symm w)
    rw [Φ.apply_symm_apply] at hw
    exact hw.symm
  have hsym_coset : ∀ 𝔭 : S,
      mapLevelCoset H N x₂.1.1 x₁.1.1 𝔭.1 (K 𝔭.1) Φ.symm hsym_form hsym_lat (x₂.2 𝔭) =
        x₁.2 𝔭 := fun 𝔭 ↦ by
    have hcomp := mapLevelCoset_mul H N x₁.1.1 x₂.1.1 x₁.1.1 𝔭.1 (K 𝔭.1) Φ.symm Φ
      hsym_form hΦ_form hsym_lat hΦ_lat
      (fun u w ↦ (hsym_form (Φ u) (Φ w)).trans (hΦ_form u w))
      (fun w ↦ (hsym_lat (Φ w)).trans (hΦ_lat w)) (x₁.2 𝔭)
    have hid := mapLevelCoset_eq_self_of_eq_refl H N x₁.1.1 𝔭.1 (K 𝔭.1)
      (Φ := Φ.symm * Φ) (LinearEquiv.ext fun w ↦ Φ.symm_apply_apply w)
      (fun u w ↦ (hsym_form (Φ u) (Φ w)).trans (hΦ_form u w))
      (fun w ↦ (hsym_lat (Φ w)).trans (hΦ_lat w)) (x₁.2 𝔭)
    exact (congrArg _ (hΦ_coset 𝔭).symm).trans (hcomp.symm.trans hid)
  let toAut₂ : LevelAut H N S K x₁ → LevelAut H N S K x₂ := fun γ ↦
    ⟨⟨Φ * γ.1.1 * Φ.symm,
      fun u w ↦ by
        change H.form (Φ (γ.1.1 (Φ.symm u))) (Φ (γ.1.1 (Φ.symm w))) = H.form u w
        rw [hΦ_form, γ.1.2.1, hsym_form],
      fun w ↦ by
        change Φ (γ.1.1 (Φ.symm w)) ∈ x₂.1.1 ↔ w ∈ x₂.1.1
        exact (hΦ_lat _).trans ((γ.1.2.2 _).trans (hsym_lat w))⟩,
     fun 𝔭 ↦ by
       have hc1 := mapLevelCoset_mul H N x₂.1.1 x₁.1.1 x₂.1.1 𝔭.1 (K 𝔭.1)
         (Φ * γ.1.1) Φ.symm
         (fun u w ↦ (hΦ_form (γ.1.1 u) (γ.1.1 w)).trans (γ.1.2.1 u w)) hsym_form
         (fun w ↦ (hΦ_lat (γ.1.1 w)).trans (γ.1.2.2 w)) hsym_lat
         (fun u w ↦ (hΦ_form (γ.1.1 (Φ.symm u)) (γ.1.1 (Φ.symm w))).trans
           ((γ.1.2.1 _ _).trans (hsym_form u w)))
         (fun w ↦ (hΦ_lat _).trans ((γ.1.2.2 _).trans (hsym_lat w))) (x₂.2 𝔭)
       have hc2 := mapLevelCoset_mul H N x₁.1.1 x₁.1.1 x₂.1.1 𝔭.1 (K 𝔭.1)
         Φ γ.1.1 hΦ_form γ.1.2.1 hΦ_lat γ.1.2.2
         (fun u w ↦ (hΦ_form (γ.1.1 u) (γ.1.1 w)).trans (γ.1.2.1 u w))
         (fun w ↦ (hΦ_lat (γ.1.1 w)).trans (γ.1.2.2 w)) (x₁.2 𝔭)
       exact hc1.trans ((congrArg _ (hsym_coset 𝔭)).trans
         (hc2.trans ((congrArg _ (γ.2 𝔭)).trans (hΦ_coset 𝔭))))⟩
  let toAut₁ : LevelAut H N S K x₂ → LevelAut H N S K x₁ := fun δ ↦
    ⟨⟨Φ.symm * δ.1.1 * Φ,
      fun u w ↦ by
        change H.form (Φ.symm (δ.1.1 (Φ u))) (Φ.symm (δ.1.1 (Φ w))) = H.form u w
        rw [hsym_form, δ.1.2.1, hΦ_form],
      fun w ↦ by
        change Φ.symm (δ.1.1 (Φ w)) ∈ x₁.1.1 ↔ w ∈ x₁.1.1
        exact (hsym_lat _).trans ((δ.1.2.2 _).trans (hΦ_lat w))⟩,
     fun 𝔭 ↦ by
       have hc1 := mapLevelCoset_mul H N x₁.1.1 x₂.1.1 x₁.1.1 𝔭.1 (K 𝔭.1)
         (Φ.symm * δ.1.1) Φ
         (fun u w ↦ (hsym_form (δ.1.1 u) (δ.1.1 w)).trans (δ.1.2.1 u w)) hΦ_form
         (fun w ↦ (hsym_lat (δ.1.1 w)).trans (δ.1.2.2 w)) hΦ_lat
         (fun u w ↦ (hsym_form (δ.1.1 (Φ u)) (δ.1.1 (Φ w))).trans
           ((δ.1.2.1 _ _).trans (hΦ_form u w)))
         (fun w ↦ (hsym_lat _).trans ((δ.1.2.2 _).trans (hΦ_lat w))) (x₁.2 𝔭)
       have hc2 := mapLevelCoset_mul H N x₂.1.1 x₂.1.1 x₁.1.1 𝔭.1 (K 𝔭.1)
         Φ.symm δ.1.1 hsym_form δ.1.2.1 hsym_lat δ.1.2.2
         (fun u w ↦ (hsym_form (δ.1.1 u) (δ.1.1 w)).trans (δ.1.2.1 u w))
         (fun w ↦ (hsym_lat (δ.1.1 w)).trans (δ.1.2.2 w)) (x₂.2 𝔭)
       exact hc1.trans ((congrArg _ (hΦ_coset 𝔭)).trans
         (hc2.trans ((congrArg _ (δ.2 𝔭)).trans (hsym_coset 𝔭))))⟩
  refine Nat.card_congr
    { toFun := toAut₂
      invFun := toAut₁
      left_inv := fun γ ↦ Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun w ↦ by
        change Φ.symm (Φ (γ.1.1 (Φ.symm (Φ w)))) = γ.1.1 w
        simp
      right_inv := fun δ ↦ Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun w ↦ by
        change Φ (Φ.symm (δ.1.1 (Φ (Φ.symm w)))) = δ.1.1 w
        simp }

/-- Automorphism group cardinality `|LevelAut H N S K x|` descended to `LevelGenusClass`. -/
@[expose]
def levelAutCard (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭)) :
    LevelGenusClass H N S K → ℕ :=
  Quotient.lift (fun x : LevelGenus H N S K ↦ Nat.card (LevelAut H N S K x))
    (fun _ _ h ↦ by exact natCard_cmLevelAut_eq_of_isometric h)

/-- Evaluation of `levelAutCard` on `Quotient.mk`. -/
@[scoped simp]
theorem cmLevelGenusClassAutCard_mk (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭))
    (x : LevelGenus H N S K) :
    levelAutCard H N S K (Quotient.mk (levelGenusSetoid H N S K) x) =
      Nat.card (LevelAut H N S K x) := by rfl

/-- The **`K`-level CM Hermitian genus mass**
$\mathrm{Mass}_K(N) = \sum_{[M, c]} |\mathrm{Aut}_K(M, c)|^{-1} \in \mathbb{Q}$. -/
@[expose]
def levelGenusMass (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭)) : ℚ :=
  ∑ᶠ cls : LevelGenusClass H N S K, (levelAutCard H N S K cls : ℚ)⁻¹

/-- Finite-sum formula for `levelGenusMass` when `LevelGenusClass H N S K` is a `Fintype`. -/
theorem cmLevelGenusMass_eq_sum_of_fintype (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭))
    [Fintype (LevelGenusClass H N S K)] :
    levelGenusMass H N S K =
      ∑ cls : LevelGenusClass H N S K, (levelAutCard H N S K cls : ℚ)⁻¹ :=
  finsum_eq_sum_of_fintype _

/-- Action of `CMLatticeAut H M` on the local level cosets `AdicLevelCoset H N M 𝔭 K𝔭`. -/
scoped instance instMulActionAdicLevelCoset (H : CMHermitianSpace F E σ W)
    (N M : Submodule (𝓞 E) W) (𝔭 : HeightOneSpectrum (𝓞 F))
    (K𝔭 : Subgroup (localAdicUnitary H 𝔭)) :
    MulAction (CMLatticeAut H M) (AdicLevelCoset H N M 𝔭 K𝔭) where
  smul γ c := mapLevelCoset H N M M 𝔭 K𝔭 γ.1 γ.2.1 γ.2.2 c
  one_smul c := mapLevelCoset_refl H N M 𝔭 K𝔭 _ _ c
  mul_smul γ₁ γ₂ c :=
    mapLevelCoset_mul H N M M M 𝔭 K𝔭 γ₁.1 γ₂.1 γ₁.2.1 γ₂.2.1 γ₁.2.2 γ₂.2.2
      (γ₁ * γ₂).2.1 (γ₁ * γ₂).2.2 c

private theorem stabilizer_levelTuple_eq (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭))
    (M : CMHermitianGenus H N)
    (c : ∀ 𝔭 : S, AdicLevelCoset H N M.1 𝔭.1 (K 𝔭.1)) :
    MulAction.stabilizer (CMLatticeAut H M.1) c = LevelAut H N S K ⟨M, c⟩ :=
  Subgroup.ext fun _ ↦ funext_iff

private def localAdicLevelCosetEquivQuotient (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (M : CMHermitianGenus H N) (𝔭 : HeightOneSpectrum (𝓞 F))
    (K𝔭 : Subgroup (localAdicUnitary H 𝔭)) :
    AdicLevelCoset H N M.1 𝔭 K𝔭 ≃
      (localAdicStabilizer H 𝔭 (adicBaseLattice F 𝔭 N) ⧸
        K𝔭.subgroupOf (localAdicStabilizer H 𝔭 (adicBaseLattice F 𝔭 N))) := by
  let g₀ : AdicTransporter H N M.1 𝔭 :=
    ((inSameCMHermitianGenus_iff_nonempty_adicTransporter H N M.1).mp M.2 𝔭).some
  let Stab := localAdicStabilizer H 𝔭 (adicBaseLattice F 𝔭 N)
  have hmem_stab : ∀ g : AdicTransporter H N M.1 𝔭, g₀.1⁻¹ * g.1 ∈ Stab := fun g z ↦ by
    have hg₀ := g₀.2 ((g₀.1⁻¹ * g.1).1 z)
    have hmul_val : g₀.1.1 ((g₀.1⁻¹ * g.1).1 z) = g.1.1 z := g₀.1.1.apply_symm_apply (g.1.1 z)
    rw [hmul_val] at hg₀
    exact hg₀.symm.trans (g.2 z)
  have hmem_trans : ∀ u : Stab, ∀ z : 𝔭.adicCompletion F ⊗[F] W,
      (g₀.1 * u.1).1 z ∈ adicBaseLattice F 𝔭 M.1 ↔ z ∈ adicBaseLattice F 𝔭 N :=
    fun u z ↦ (g₀.2 (u.1.1 z)).trans (u.2 z)
  exact
    { toFun := Quotient.lift
        (fun g ↦ QuotientGroup.mk (s := K𝔭.subgroupOf Stab) ⟨g₀.1⁻¹ * g.1, hmem_stab g⟩)
        (fun g₁ g₂ hrel ↦ QuotientGroup.eq.mpr <| by
          have hg : g₁.1⁻¹ * g₂.1 ∈ K𝔭 := hrel
          change (g₀.1⁻¹ * g₁.1)⁻¹ * (g₀.1⁻¹ * g₂.1) ∈ K𝔭
          rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
          exact hg)
      invFun := fun q ↦ Quotient.liftOn' q
        (fun u ↦ Quotient.mk (adicLevelSetoid H N M.1 𝔭 K𝔭) ⟨g₀.1 * u.1, hmem_trans u⟩)
        (fun u₁ u₂ hrel ↦ Quotient.sound <| by
          have hu_sub : u₁⁻¹ * u₂ ∈ K𝔭.subgroupOf Stab := QuotientGroup.leftRel_apply.mp hrel
          have hu : u₁.1⁻¹ * u₂.1 ∈ K𝔭 := hu_sub
          change (g₀.1 * u₁.1)⁻¹ * (g₀.1 * u₂.1) ∈ K𝔭
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
          exact hu)
      left_inv := fun c ↦ by
        induction c using Quotient.inductionOn with
        | h g =>
          apply congrArg (Quotient.mk _)
          apply Subtype.ext
          exact mul_inv_cancel_left g₀.1 g.1
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with
        | h u =>
          apply congrArg (QuotientGroup.mk (s := K𝔭.subgroupOf Stab))
          apply Subtype.ext
          exact inv_mul_cancel_left g₀.1 u.1 }

private theorem natCard_localAdicLevelCoset (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (M : CMHermitianGenus H N) (𝔭 : HeightOneSpectrum (𝓞 F))
    (K𝔭 : Subgroup (localAdicUnitary H 𝔭)) :
    Nat.card (AdicLevelCoset H N M.1 𝔭 K𝔭) =
      K𝔭.relIndex (localAdicStabilizer H 𝔭 (adicBaseLattice F 𝔭 N)) :=
  Nat.card_congr (localAdicLevelCosetEquivQuotient H N M 𝔭 K𝔭)

private def sigmaOrbitsToCMLevelGenusClass (H : CMHermitianSpace F E σ W) (N : Submodule (𝓞 E) W)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭)) :
    ((cls : CMHermitianGenusClass H N) ×
      MulAction.orbitRel.Quotient (CMLatticeAut H cls.out.1)
        (∀ 𝔭 : S, AdicLevelCoset H N cls.out.1 𝔭.1 (K 𝔭.1))) →
    LevelGenusClass H N S K :=
  fun ⟨cls, orb⟩ ↦
    Quotient.liftOn' orb
      (fun c ↦ Quotient.mk (levelGenusSetoid H N S K) ⟨cls.out, c⟩)
      (fun c₁ c₂ hrel ↦ by
        obtain ⟨γ, rfl⟩ := MulAction.orbitRel_apply.mp hrel
        exact (Quotient.sound (show IsLevelIsometric H N S K ⟨cls.out, c₂⟩ ⟨cls.out, γ • c₂⟩ from
          ⟨γ.1, γ.2.1, γ.2.2, fun _ ↦ rfl⟩)).symm)

private theorem bijective_sigmaOrbitsToCMLevelGenusClass (H : CMHermitianSpace F E σ W)
    (N : Submodule (𝓞 E) W) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭)) :
    Function.Bijective (sigmaOrbitsToCMLevelGenusClass H N S K) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨cls₁, orb₁⟩ ⟨cls₂, orb₂⟩ heq
    induction orb₁ using Quotient.inductionOn' with
    | h c₁ =>
      induction orb₂ using Quotient.inductionOn' with
      | h c₂ =>
        obtain ⟨Φ, hΦ_form, hΦ_lat, hΦ_coset⟩ := Quotient.exact heq
        have hcls : cls₁ = cls₂ := by
          rw [← Quotient.out_eq cls₁, ← Quotient.out_eq cls₂]
          exact Quotient.sound ⟨Φ, hΦ_form, hΦ_lat⟩
        subst hcls
        refine Sigma.ext rfl (heq_of_eq <| Quotient.sound' ?_)
        rw [MulAction.orbitRel_apply]
        let γ : CMLatticeAut H cls₁.out.1 := ⟨Φ, hΦ_form, hΦ_lat⟩
        have hc : γ • c₁ = c₂ := funext hΦ_coset
        refine ⟨γ⁻¹, ?_⟩
        change γ⁻¹ • c₂ = c₁
        rw [← hc, inv_smul_smul]
  · intro q
    induction q using Quotient.inductionOn with
    | h x =>
      let cls : CMHermitianGenusClass H N := Quotient.mk (cmHermitianGenusSetoid H N) x.1
      have hiso : IsCMLatticeIsometric H x.1.1 cls.out.1 :=
        Quotient.exact (Quotient.out_eq cls).symm
      obtain ⟨Φ, hΦ_form, hΦ_lat⟩ := hiso
      let c₀ : ∀ 𝔭 : S, AdicLevelCoset H N cls.out.1 𝔭.1 (K 𝔭.1) := fun 𝔭 ↦
        mapLevelCoset H N x.1.1 cls.out.1 𝔭.1 (K 𝔭.1) Φ hΦ_form hΦ_lat (x.2 𝔭)
      refine ⟨⟨cls, Quotient.mk'' c₀⟩, ?_⟩
      exact (Quotient.sound (show IsLevelIsometric H N S K x ⟨cls.out, c₀⟩ from
        ⟨Φ, hΦ_form, hΦ_lat, fun _ ↦ rfl⟩)).symm

/-- **Finiteness of `LevelAut`**: over any CM quadratic extension `E / F` (`σ ≠ 1`) of a totally
real number field `F`, for any totally positive-definite `CMHermitianSpace F E σ W` and full
`𝓞 E`-lattice `N ⊆ W`, every `K`-level automorphism group `LevelAut H N S K x` is finite. -/
theorem finite_cmLevelAut_of_isTotallyPosDef [IsTotallyReal F] [NumberField E] [IsTotallyComplex E]
    [Algebra.IsQuadraticExtension F E] (hσ : σ ≠ 1) [FiniteDimensional E W]
    [IsScalarTower (𝓞 E) E W]
    (H : CMHermitianSpace F E σ W) (hpos : H.IsTotallyPosDef)
    (N : Submodule (𝓞 E) W) (hfull : IsFullOELattice (E := E) N)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭))
    (x : LevelGenus H N S K) :
    Finite (LevelAut H N S K x) := by
  have : Finite (CMLatticeAut H x.1.1) :=
    finite_cmLatticeAut_of_inSameCMHermitianGenus hσ H hpos hfull x.1.2
  infer_instance

/-- **Finiteness of `LevelGenusClass`**: when `H` is totally positive definite, `N` is a full
`𝓞 E`-lattice, and each `K 𝔭` (`𝔭 ∈ S`) has finite relative index in `localAdicStabilizer`, the
global level-genus class set `LevelGenusClass H N S K` is finite. -/
theorem finite_cmLevelGenusClass_of_isTotallyPosDef [IsTotallyReal F] [NumberField E]
    [IsTotallyComplex E] [Algebra.IsQuadraticExtension F E] (hσ : σ ≠ 1) [FiniteDimensional E W]
    [IsScalarTower (𝓞 E) E W]
    (H : CMHermitianSpace F E σ W) (hpos : H.IsTotallyPosDef)
    (N : Submodule (𝓞 E) W) (hfull : IsFullOELattice (E := E) N)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭))
    (hK_fin : ∀ 𝔭 ∈ S, (K 𝔭).relIndex (localAdicStabilizer H 𝔭 (adicBaseLattice F 𝔭 N)) ≠ 0) :
    Finite (LevelGenusClass H N S K) := by
  have : Finite (CMHermitianGenusClass H N) :=
    finite_cmHermitianGenusClass_of_isTotallyPosDef hσ H hpos N hfull
  have hcoset_fin : ∀ (M : CMHermitianGenus H N) (𝔭 : S),
      Finite (AdicLevelCoset H N M.1 𝔭.1 (K 𝔭.1)) := fun M 𝔭 ↦
    Nat.finite_of_card_ne_zero <| by
      rw [natCard_localAdicLevelCoset]
      exact hK_fin 𝔭.1 𝔭.2
  have horb_fin : ∀ cls : CMHermitianGenusClass H N,
      Finite (MulAction.orbitRel.Quotient (CMLatticeAut H cls.out.1)
        (∀ 𝔭 : S, AdicLevelCoset H N cls.out.1 𝔭.1 (K 𝔭.1))) := fun cls ↦ by
    have := hcoset_fin cls.out
    have : Finite (∀ 𝔭 : S, AdicLevelCoset H N cls.out.1 𝔭.1 (K 𝔭.1)) := Pi.finite
    exact Quotient.finite _
  exact Finite.of_surjective (sigmaOrbitsToCMLevelGenusClass H N S K)
    (bijective_sigmaOrbitsToCMLevelGenusClass H N S K).2

/-- **Finite-Index Level-Genus Orbit-Stabilizer Mass Formula**: for any totally positive-definite
`CMHermitianSpace F E σ W`, full `𝓞 E`-lattice `N ⊆ W`, finite set `S` of finite places of `F`,
and subgroups `K 𝔭` (`𝔭 ∈ S`) of finite relative index in `localAdicStabilizer H 𝔭 N_𝔭`,
`levelGenusMass H N S K` equals `(∏ 𝔭 ∈ S, relIndex) * cmHermitianGenusMass H N`. -/
theorem cmLevelGenusMass_eq_prod_relIndex_mul [IsTotallyReal F] [NumberField E]
    [IsTotallyComplex E] [Algebra.IsQuadraticExtension F E] (hσ : σ ≠ 1) [FiniteDimensional E W]
    [IsScalarTower (𝓞 E) E W]
    (H : CMHermitianSpace F E σ W) (hpos : H.IsTotallyPosDef)
    (N : Submodule (𝓞 E) W) (hfull : IsFullOELattice (E := E) N)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Subgroup (localAdicUnitary H 𝔭))
    (hK_fin : ∀ 𝔭 ∈ S, (K 𝔭).relIndex (localAdicStabilizer H 𝔭 (adicBaseLattice F 𝔭 N)) ≠ 0) :
    levelGenusMass H N S K =
      (∏ 𝔭 ∈ S, ((K 𝔭).relIndex (localAdicStabilizer H 𝔭 (adicBaseLattice F 𝔭 N)) : ℚ)) *
        cmHermitianGenusMass H N := by
  have hgen_fin : Finite (CMHermitianGenusClass H N) :=
    finite_cmHermitianGenusClass_of_isTotallyPosDef hσ H hpos N hfull
  have hlev_fin : Finite (LevelGenusClass H N S K) :=
    finite_cmLevelGenusClass_of_isTotallyPosDef hσ H hpos N hfull S K hK_fin
  have hcoset_fin : ∀ (M : CMHermitianGenus H N) (𝔭 : S),
      Finite (AdicLevelCoset H N M.1 𝔭.1 (K 𝔭.1)) := fun M 𝔭 ↦
    Nat.finite_of_card_ne_zero <| by
      rw [natCard_localAdicLevelCoset]
      exact hK_fin 𝔭.1 𝔭.2
  let _ : Fintype (CMHermitianGenusClass H N) := Fintype.ofFinite _
  let _ : Fintype (LevelGenusClass H N S K) := Fintype.ofFinite _
  have hfib_fin : ∀ cls : CMHermitianGenusClass H N,
      Finite (∀ 𝔭 : S, AdicLevelCoset H N cls.out.1 𝔭.1 (K 𝔭.1)) := fun cls ↦ by
    have := hcoset_fin cls.out
    exact Pi.finite
  let _ : ∀ cls : CMHermitianGenusClass H N,
      Fintype (MulAction.orbitRel.Quotient (CMLatticeAut H cls.out.1)
        (∀ 𝔭 : S, AdicLevelCoset H N cls.out.1 𝔭.1 (K 𝔭.1))) := fun cls ↦ by
    have := hfib_fin cls
    have : Finite (MulAction.orbitRel.Quotient (CMLatticeAut H cls.out.1)
        (∀ 𝔭 : S, AdicLevelCoset H N cls.out.1 𝔭.1 (K 𝔭.1))) := Quotient.finite _
    exact Fintype.ofFinite _
  let eSigma := Equiv.ofBijective (sigmaOrbitsToCMLevelGenusClass H N S K)
    (bijective_sigmaOrbitsToCMLevelGenusClass H N S K)
  rw [cmLevelGenusMass_eq_sum_of_fintype, cmHermitianGenusMass_eq_sum_of_fintype,
    ← Equiv.sum_comp eSigma, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun cls _ ↦ ?_
  let G := CMLatticeAut H cls.out.1
  let X := ∀ 𝔭 : S, AdicLevelCoset H N cls.out.1 𝔭.1 (K 𝔭.1)
  have : Finite G := finite_cmLatticeAut_of_inSameCMHermitianGenus hσ H hpos hfull cls.out.2
  have : Finite X := hfib_fin cls
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype X := Fintype.ofFinite X
  let _ : ∀ ω : MulAction.orbitRel.Quotient G X, Fintype (G ⧸ MulAction.stabilizer G ω.out) :=
    fun _ ↦ Fintype.ofFinite _
  have hcard_X : (Nat.card X : ℚ) =
      ∏ 𝔭 ∈ S, ((K 𝔭).relIndex (localAdicStabilizer H 𝔭 (adicBaseLattice F 𝔭 N)) : ℚ) := by
    have hnat : Nat.card X =
        ∏ 𝔭 ∈ S, (K 𝔭).relIndex (localAdicStabilizer H 𝔭 (adicBaseLattice F 𝔭 N)) := by
      dsimp only [X]
      refine Nat.card_pi.trans ((Finset.prod_congr rfl fun 𝔭 _ ↦
        natCard_localAdicLevelCoset H N cls.out 𝔭.1 (K 𝔭.1)).trans ?_)
      exact Finset.prod_coe_sort S fun 𝔭 ↦
        (K 𝔭).relIndex (localAdicStabilizer H 𝔭 (adicBaseLattice F 𝔭 N))
    rw [hnat, Nat.cast_prod]
  have hcard_G_eq : Nat.card G = cmGenusClassAutCard H N cls := by
    conv_rhs => rw [← Quotient.out_eq cls]
    rfl
  have hG_ne : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hclass_formula : (Nat.card X : ℚ) =
      ∑ ω : MulAction.orbitRel.Quotient G X,
        (Nat.card G : ℚ) * (Nat.card (MulAction.stabilizer G ω.out) : ℚ)⁻¹ := by
    have hsum_nat : Nat.card X =
        ∑ ω : MulAction.orbitRel.Quotient G X, Nat.card (G ⧸ MulAction.stabilizer G ω.out) := by
      rw [Nat.card_eq_fintype_card,
        Fintype.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X),
        Fintype.card_sigma]
      exact Finset.sum_congr rfl fun ω _ ↦ (Nat.card_eq_fintype_card).symm
    rw [hsum_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hlag := Subgroup.card_mul_index (MulAction.stabilizer G ω.out)
    rw [Subgroup.index] at hlag
    have hstab_ne : (Nat.card (MulAction.stabilizer G ω.out) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hlagQ : (Nat.card (MulAction.stabilizer G ω.out) : ℚ) *
        (Nat.card (G ⧸ MulAction.stabilizer G ω.out) : ℚ) = (Nat.card G : ℚ) := by
      exact_mod_cast hlag
    exact mul_left_cancel₀ hstab_ne
      (by rw [hlagQ, mul_left_comm, mul_inv_cancel₀ hstab_ne, mul_one])
  have hterm_eq : ∀ ω : MulAction.orbitRel.Quotient G X,
      levelAutCard H N S K (eSigma ⟨cls, ω⟩) =
        Nat.card (MulAction.stabilizer G ω.out) := fun ω ↦ by
    have hω : ω = Quotient.mk'' ω.out := (Quotient.out_eq' ω).symm
    change levelAutCard H N S K (sigmaOrbitsToCMLevelGenusClass H N S K ⟨cls, ω⟩) = _
    conv_lhs => rw [hω]
    change levelAutCard H N S K
      (Quotient.mk (levelGenusSetoid H N S K)
        (⟨cls.out, ω.out⟩ : LevelGenus H N S K)) = _
    erw [cmLevelGenusClassAutCard_mk, stabilizer_levelTuple_eq]
  simp_rw [hterm_eq]
  rw [← Finset.mul_sum] at hclass_formula
  rw [← hcard_X, ← hcard_G_eq, hclass_formula, mul_right_comm, mul_inv_cancel₀ hG_ne, one_mul]

end WithOELattice

end AdicLevelGenusAndMass

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LevelGenusMass
