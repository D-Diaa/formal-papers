/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.BaseChange
public import TauCeti.RingTheory.FormalGroup.FunctionalEquation

import TauCeti.RingTheory.MvPowerSeries.Equiv

/-!
# Coefficient Descent and Hazewinkel's Second Functional Equation Lemma

This module proves coefficient descent for formal group homomorphisms and isomorphisms along
injective ring homomorphisms (`PaperLib.FormalGroupHom.ofMap`, `PaperLib.FormalGroupIso.ofMap`),
and establishes Hazewinkel's second functional equation lemma descending formal group laws,
homomorphisms, and isomorphisms to subrings.

## Main definitions

- `PaperLib.FormalGroupHom.ofMap`, `PaperLib.FormalGroupIso.ofMap`: coefficient descent of formal
  group homomorphisms and isomorphisms along injective ring homomorphisms.
- `PaperLib.SatisfiesFunctionalEquation.integralFormalGroup`,
  `PaperLib.SatisfiesFunctionalEquation.integralHom`,
  `PaperLib.SatisfiesFunctionalEquation.integralIso`: descended integral formal group laws,
  homomorphisms, and isomorphisms arising from solutions of Hazewinkel's functional equation.

## Main results

- `PaperLib.FormalGroupHom.map_ofMap`, `PaperLib.FormalGroupIso.map_ofMap`: base change of
  descended formal group homomorphisms and isomorphisms recovers the original morphism.
- `PaperLib.SatisfiesFunctionalEquation.coeff_inv_subst_mem`,
  `PaperLib.SatisfiesFunctionalEquation.coeff_inv_smul_𝔾ₐ_mem`: series integrality for
  compositions `f⁻¹(h)` and formal group laws `f⁻¹ • 𝔾ₐ` satisfying Hazewinkel's functional
  equation.
- `PaperLib.SatisfiesFunctionalEquation.instIsCommIntegralFormalGroup`,
  `PaperLib.SatisfiesFunctionalEquation.isStrict_integralIso_iff`,
  `PaperLib.SatisfiesFunctionalEquation.isStrict_integralIso`: commutativity of the descended
  integral formal group law and characterization of strictness for the descended isomorphism.

## References

- M. Hazewinkel, *Formal Groups and Applications*, AMS Chelsea Publishing, 2012,
  doi:10.1090/chel/375.
- A. Fröhlich, *Formal Groups*, Lecture Notes in Mathematics 74, Springer, 1968,
  doi:10.1007/bfb0074373.
-/

public section

noncomputable section

namespace PaperLib

/-! ### Coefficient descent and Hazewinkel's second functional equation lemma -/

section Descent

variable {R S : Type*} [CommRing R] [CommRing S] {F G : FormalGroup R}
  (φ : R →+* S) (hφ : Function.Injective φ)

namespace FormalGroupHom

open TauCeti (FormalGroupHom)

/-- Descend a formal group homomorphism along an injective ring homomorphism `φ : R →+* S`, given a
power series over `R` whose coefficient extension is a homomorphism between `F.map φ` and
`G.map φ`. -/
def ofMap (g : PowerSeries R) (f : FormalGroupHom (F.map φ) (G.map φ))
    (hg : g.map φ = f.toPowerSeries) : FormalGroupHom F G :=
  have hg₀ : g.constantCoeff = 0 := hφ <| by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map, hg,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, f.zero_constantCoeff, map_zero]
  { toPowerSeries := g
    zero_constantCoeff := hg₀
    hom := MvPowerSeries.ext fun d ↦ hφ <| by
      have hmap : MvPowerSeries.map φ (PowerSeries.subst F.toPowerSeries g) =
          MvPowerSeries.map φ
            (MvPowerSeries.subst (fun i ↦ g.toMvPowerSeries i) G.toPowerSeries) := by
        rw [PowerSeries.map_subst (.of_constantCoeff_zero F.zero_constantCoeff),
          MvPowerSeries.map_subst (.toMvPowerSeries hg₀), hg]
        simpa only [FormalGroup.map_toPowerSeries, PowerSeries.map_toMvPowerSeries, hg] using f.hom
      simpa only [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff d) hmap }

/-- The underlying power series of `PaperLib.FormalGroupHom.ofMap` is the given series `g`. -/
@[simp, grind =] theorem ofMap_toPowerSeries (g : PowerSeries R)
    (f : FormalGroupHom (F.map φ) (G.map φ)) (hg : g.map φ = f.toPowerSeries) :
    (ofMap φ hφ g f hg).toPowerSeries = g := by rfl

/-- Base change of `PaperLib.FormalGroupHom.ofMap` along `φ` recovers `f`. -/
@[simp, grind =] theorem map_ofMap (g : PowerSeries R) (f : FormalGroupHom (F.map φ) (G.map φ))
    (hg : g.map φ = f.toPowerSeries) : (ofMap φ hφ g f hg).map φ = f :=
  TauCeti.FormalGroupHom.ext (by simp [hg])

end FormalGroupHom

namespace FormalGroupIso

open TauCeti (FormalGroupIso)

/-- Descend a formal group isomorphism along an injective ring homomorphism `φ : R →+* S`, given
forward and inverse series over `R` extending to those of `e : F.map φ ≅ G.map φ`. -/
def ofMap (g₁ g₂ : PowerSeries R) (e : FormalGroupIso (F.map φ) (G.map φ))
    (hg₁ : g₁.map φ = e.toHom.toPowerSeries) (hg₂ : g₂.map φ = e.invHom.toPowerSeries) :
    FormalGroupIso F G :=
  let f₁ := PaperLib.FormalGroupHom.ofMap φ hφ g₁ e.toHom hg₁
  let f₂ := PaperLib.FormalGroupHom.ofMap φ hφ g₂ e.invHom hg₂
  have hmap {a b : PowerSeries R} (hb : PowerSeries.HasSubst b) {ea eb : PowerSeries S}
      (ha : a.map φ = ea) (hb' : b.map φ = eb) (hab : PowerSeries.subst eb ea = PowerSeries.X) :
      PowerSeries.subst b a = PowerSeries.X := PowerSeries.ext fun n ↦ hφ <| by
    have h : PowerSeries.map φ (PowerSeries.subst b a) = PowerSeries.map φ PowerSeries.X :=
      (PowerSeries.map_subst hb a).trans <| by
        change PowerSeries.subst (b.map φ) (a.map φ) = _
        rw [ha, hb', hab, PowerSeries.map_X]
    simpa only [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) h
  TauCeti.FormalGroupIso.ofSubstEqX f₁ f₂
    (hmap (.of_constantCoeff_zero' f₂.zero_constantCoeff) hg₁ hg₂ e.subst_invHom_toHom)
    (hmap (.of_constantCoeff_zero' f₁.zero_constantCoeff) hg₂ hg₁ e.subst_toHom_invHom)

/-- The forward homomorphism of `PaperLib.FormalGroupIso.ofMap` is
`PaperLib.FormalGroupHom.ofMap` on `g₁`. -/
@[simp, grind =] theorem ofMap_toHom (g₁ g₂ : PowerSeries R)
    (e : FormalGroupIso (F.map φ) (G.map φ)) (hg₁ : g₁.map φ = e.toHom.toPowerSeries)
    (hg₂ : g₂.map φ = e.invHom.toPowerSeries) :
    (ofMap φ hφ g₁ g₂ e hg₁ hg₂).toHom =
      PaperLib.FormalGroupHom.ofMap φ hφ g₁ e.toHom hg₁ := by
  simp [ofMap]

/-- The inverse homomorphism of `PaperLib.FormalGroupIso.ofMap` is
`PaperLib.FormalGroupHom.ofMap` on `g₂`. -/
@[simp, grind =] theorem ofMap_invHom (g₁ g₂ : PowerSeries R)
    (e : FormalGroupIso (F.map φ) (G.map φ)) (hg₁ : g₁.map φ = e.toHom.toPowerSeries)
    (hg₂ : g₂.map φ = e.invHom.toPowerSeries) :
    (ofMap φ hφ g₁ g₂ e hg₁ hg₂).invHom =
      PaperLib.FormalGroupHom.ofMap φ hφ g₂ e.invHom hg₂ := by
  simp [ofMap]

/-- Base change of `PaperLib.FormalGroupIso.ofMap` along `φ` recovers `e`. -/
@[simp, grind =] theorem map_ofMap (g₁ g₂ : PowerSeries R)
    (e : FormalGroupIso (F.map φ) (G.map φ)) (hg₁ : g₁.map φ = e.toHom.toPowerSeries)
    (hg₂ : g₂.map φ = e.invHom.toPowerSeries) :
    (ofMap φ hφ g₁ g₂ e hg₁ hg₂).map φ = e := by ext1; simp

end FormalGroupIso

end Descent

namespace SatisfiesFunctionalEquation

open TauCeti (FormalCoordinate FormalGroupHom FormalGroupIso SatisfiesFunctionalEquation
  functionalEquationSum coeff_functionalEquationSum satisfiesFunctionalEquation_iff
  coeff_mem_of_satisfiesFunctionalEquation_subst coeff_inv_smul_𝔾ₐ_toPowerSeries_mem)

section SecondFunctionalEquation

/-- Zero-normalized sequence setting index `0` (unread by `functionalEquationSum`) to `0`. -/
private def s₀ {K : Type*} [Zero K] (s : ℕ → K) (i : ℕ) : K :=
  if i = 0 then 0 else s i

private lemma functionalEquationSum_s₀ {K τ : Type*} [CommRing K] (p : ℕ) [NeZero p]
    (σ : K →+* K) (s : ℕ → K) :
    (functionalEquationSum p σ (s₀ s) : MvPowerSeries τ K →+ MvPowerSeries τ K) =
      functionalEquationSum p σ s := by
  ext h d
  simp only [coeff_functionalEquationSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
  rw [s₀, ite_eq_right hi0]

private lemma satisfiesFunctionalEquation_s₀_iff {K τ : Type*} [CommRing K] {p : ℕ} [NeZero p]
    {σ : K →+* K} {s : ℕ → K} {A : Subring K} {h : MvPowerSeries τ K} :
    SatisfiesFunctionalEquation p σ (s₀ s) A h ↔ SatisfiesFunctionalEquation p σ s A h := by
  simp only [satisfiesFunctionalEquation_iff, functionalEquationSum_s₀]

private lemma hs_s₀ {K : Type*} [CommRing K] {p : ℕ} {s : ℕ → K} {A : Subring K}
    (hs : ∀ i ≠ 0, (p : K) * s i ∈ A) (i : ℕ) :
    (p : K) * s₀ s i ∈ A := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [s₀, ite_eq_left rfl, mul_zero]; exact zero_mem A
  · rw [s₀, ite_eq_right hi]; exact hs i hi

variable {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime] {σ : K →+* K} {s : ℕ → K} {A : Subring K}
  {f : FormalCoordinate K} (hf : SatisfiesFunctionalEquation p σ s A f.toPowerSeries)
  (hσ : Set.MapsTo σ A A) (hσp : ∀ a ∈ A, ∃ b ∈ A, σ a - a ^ p = p * b)
  (hs : ∀ i ≠ 0, (p : K) * s i ∈ A) (hf₁ : ∃ u ∈ A, u * PowerSeries.coeff 1 f.toPowerSeries = 1)

include hf hσ hσp hs hf₁

/-- **Hazewinkel's second functional equation lemma (series integrality)**: for a Frobenius lift `σ`
on `A` modulo `p A` and `s : ℕ → K` with `(p : K) * s i ∈ A` for `i ≠ 0`, if `f` is a formal
coordinate over `K` satisfying `(p, σ, s)` over `A` with linear coefficient invertible in `A`, and
`h : PowerSeries K` (`h.constantCoeff = 0`) also satisfies `(p, σ, s)` over `A`, then `f⁻¹(h)` has
all its coefficients in `A`. -/
theorem coeff_inv_subst_mem {h : PowerSeries K} (hh₀ : h.constantCoeff = 0)
    (hh : SatisfiesFunctionalEquation p σ s A h) (n : ℕ) :
    PowerSeries.coeff n (f⁻¹.toPowerSeries.subst h) ∈ A := by
  have hψ₀ : MvPowerSeries.constantCoeff (f⁻¹.toPowerSeries.subst h) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hh₀ _ f⁻¹.constantCoeff_toPowerSeries
  have hsubst : f.toPowerSeries.subst (f⁻¹.toPowerSeries.subst h) = h :=
    f.subst_subst_inv (.of_constantCoeff_zero' hh₀)
  rw [PowerSeries.coeff_def Finsupp.single_eq_same]
  exact coeff_mem_of_satisfiesFunctionalEquation_subst hσ hσp (hs_s₀ hs)
    f.constantCoeff_toPowerSeries hf₁ (satisfiesFunctionalEquation_s₀_iff.mpr hf) hψ₀
    (satisfiesFunctionalEquation_s₀_iff.mpr (by rwa [hsubst])) _

/-- **Hazewinkel's functional equation lemma**: under Frobenius-lift hypotheses `(p, σ, s)` over `A`
with `(p : K) * s i ∈ A` for `i ≠ 0`, the formal group law `f⁻¹ • 𝔾ₐ` over `K` has all its
coefficients in `A`. -/
theorem coeff_inv_smul_𝔾ₐ_mem (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (f⁻¹ • FormalGroup.𝔾ₐ (R := K)).toPowerSeries ∈ A :=
  coeff_inv_smul_𝔾ₐ_toPowerSeries_mem hσ hσp (hs_s₀ hs) f hf₁
    (satisfiesFunctionalEquation_s₀_iff.mpr hf) d

/-- **Integral formal group law of a functional equation solution**: a formal coordinate `f`
satisfying `(p, σ, s)` over `A` with linear coefficient invertible in `A` defines a commutative
formal group law over `A` whose base change to `K` is `f⁻¹ • 𝔾ₐ`. -/
def integralFormalGroup : FormalGroup A :=
  FormalGroup.ofMap A.subtype A.subtype_injective
    (show MvPowerSeries (Fin 2) A from fun d ↦
      ⟨MvPowerSeries.coeff d (f⁻¹ • FormalGroup.𝔾ₐ (R := K)).toPowerSeries,
        coeff_inv_smul_𝔾ₐ_mem hf hσ hσp hs hf₁ d⟩)
    (f⁻¹ • FormalGroup.𝔾ₐ (R := K)) (by ext d; rfl)

/-- Base change of `integralFormalGroup hf` along `A.subtype` recovers `f⁻¹ • 𝔾ₐ`. -/
@[simp, grind =] theorem map_subtype_integralFormalGroup :
    (integralFormalGroup hf hσ hσp hs hf₁).map A.subtype = f⁻¹ • FormalGroup.𝔾ₐ (R := K) :=
  FormalGroup.map_ofMap _ _ _ _ _

/-- Coefficient coercion of `integralFormalGroup hf` to `K` agrees with `f⁻¹ • 𝔾ₐ`. -/
@[simp, grind =] theorem subtype_coeff_integralFormalGroup (d : Fin 2 →₀ ℕ) :
    ((MvPowerSeries.coeff d (integralFormalGroup hf hσ hσp hs hf₁).toPowerSeries : A) : K) =
      MvPowerSeries.coeff d (f⁻¹ • FormalGroup.𝔾ₐ (R := K)).toPowerSeries := by
  rw [integralFormalGroup, FormalGroup.ofMap_toPowerSeries, MvPowerSeries.coeff_apply]

/-- The descended formal group law `integralFormalGroup hf` over `A` is commutative. -/
instance instIsCommIntegralFormalGroup : (integralFormalGroup hf hσ hσp hs hf₁).IsComm := by
  have : ((integralFormalGroup hf hσ hσp hs hf₁).map A.subtype).IsComm := by
    rw [map_subtype_integralFormalGroup hf]; infer_instance
  exact FormalGroup.isComm_of_map A.subtype_injective

/-- **Hazewinkel's second functional equation lemma (homomorphism descent)**: for any formal group
law `G_A` over `A` and any additive homomorphism `g : G_A.map A.subtype → 𝔾ₐ` over `K` whose series
satisfies `(p, σ, s)` over `A`, the composite `f⁻¹ ∘ g` descends to a formal group homomorphism
`G_A → integralFormalGroup hf ...` over `A`. -/
def integralHom {G_A : FormalGroup A}
    (g : FormalGroupHom (G_A.map A.subtype) (FormalGroup.𝔾ₐ (R := K)))
    (hg : SatisfiesFunctionalEquation p σ s A g.toPowerSeries) :
    FormalGroupHom G_A (integralFormalGroup hf hσ hσp hs hf₁) :=
  let φ_A : PowerSeries A := PowerSeries.mk fun n ↦
    ⟨PowerSeries.coeff n (f⁻¹.toPowerSeries.subst g.toPowerSeries),
      coeff_inv_subst_mem hf hσ hσp hs hf₁ g.zero_constantCoeff hg n⟩
  let h_K := (FormalGroup.smulIso f⁻¹ (FormalGroup.𝔾ₐ (R := K))).toHom.comp g
  PaperLib.FormalGroupHom.ofMap A.subtype A.subtype_injective φ_A
    ⟨h_K.toPowerSeries, h_K.zero_constantCoeff,
      by simpa only [map_subtype_integralFormalGroup hf] using h_K.hom⟩
    (PowerSeries.ext fun n ↦ by simp [φ_A, h_K])

/-- Coefficient coercion of `integralHom hf` to `K` agrees with `f⁻¹ ∘ g`. -/
@[simp, grind =] theorem subtype_coeff_integralHom {G_A : FormalGroup A}
    (g : FormalGroupHom (G_A.map A.subtype) (FormalGroup.𝔾ₐ (R := K)))
    (hg : SatisfiesFunctionalEquation p σ s A g.toPowerSeries) (n : ℕ) :
    ((PowerSeries.coeff n (integralHom hf hσ hσp hs hf₁ g hg).toPowerSeries : A) : K) =
      PowerSeries.coeff n (f⁻¹.toPowerSeries.subst g.toPowerSeries) := by
  simp [integralHom, -FormalCoordinate.toPowerSeries_inv]

/-- Base change of the series of `integralHom hf` along `A.subtype` equals `f⁻¹ ∘ g`. -/
@[simp, grind =] theorem map_subtype_integralHom {G_A : FormalGroup A}
    (g : FormalGroupHom (G_A.map A.subtype) (FormalGroup.𝔾ₐ (R := K)))
    (hg : SatisfiesFunctionalEquation p σ s A g.toPowerSeries) :
    (integralHom hf hσ hσp hs hf₁ g hg).toPowerSeries.map A.subtype =
      f⁻¹.toPowerSeries.subst g.toPowerSeries := by
  ext n; rw [PowerSeries.coeff_map, Subring.coe_subtype, subtype_coeff_integralHom hf]

/-- **Hazewinkel's second functional equation lemma (isomorphism descent)**: two formal coordinates
`f, g` satisfying `(p, σ, s)` over `A` with linear coefficients invertible in `A` have canonically
isomorphic descended integral formal group laws over `A` via `f⁻¹ ∘ g : G_A ≅ F_A`. -/
def integralIso {g : FormalCoordinate K}
    (hg : SatisfiesFunctionalEquation p σ s A g.toPowerSeries)
    (hg₁ : ∃ v ∈ A, v * PowerSeries.coeff 1 g.toPowerSeries = 1) :
    FormalGroupIso (integralFormalGroup hg hσ hσp hs hg₁)
      (integralFormalGroup hf hσ hσp hs hf₁) :=
  let φ_A : PowerSeries A := PowerSeries.mk fun n ↦
    ⟨PowerSeries.coeff n (f⁻¹.toPowerSeries.subst g.toPowerSeries),
      coeff_inv_subst_mem hf hσ hσp hs hf₁ g.constantCoeff_toPowerSeries hg n⟩
  let ψ_A : PowerSeries A := PowerSeries.mk fun n ↦
    ⟨PowerSeries.coeff n (g⁻¹.toPowerSeries.subst f.toPowerSeries),
      coeff_inv_subst_mem hg hσ hσp hs hg₁ f.constantCoeff_toPowerSeries hf n⟩
  let e_K := (FormalGroup.smulIso g⁻¹ (FormalGroup.𝔾ₐ (R := K))).symm.trans
    (FormalGroup.smulIso f⁻¹ (FormalGroup.𝔾ₐ (R := K)))
  PaperLib.FormalGroupIso.ofMap A.subtype A.subtype_injective φ_A ψ_A
    (.ofSubstEqX
      ⟨e_K.toHom.toPowerSeries, e_K.toHom.zero_constantCoeff,
        by simpa only [map_subtype_integralFormalGroup hg,
          map_subtype_integralFormalGroup hf] using e_K.toHom.hom⟩
      ⟨e_K.invHom.toPowerSeries, e_K.invHom.zero_constantCoeff,
        by simpa only [map_subtype_integralFormalGroup hg,
          map_subtype_integralFormalGroup hf] using e_K.invHom.hom⟩
      e_K.subst_invHom_toHom e_K.subst_toHom_invHom)
    (PowerSeries.ext fun n ↦ by simp [φ_A, e_K])
    (PowerSeries.ext fun n ↦ by simp [ψ_A, e_K])

/-- Forward-series coefficient coercion of `integralIso hf` to `K` agrees with `f⁻¹ ∘ g`. -/
@[simp, grind =] theorem subtype_coeff_integralIso_toHom {g : FormalCoordinate K}
    (hg : SatisfiesFunctionalEquation p σ s A g.toPowerSeries)
    (hg₁ : ∃ v ∈ A, v * PowerSeries.coeff 1 g.toPowerSeries = 1) (n : ℕ) :
    ((PowerSeries.coeff n
        (integralIso hf hσ hσp hs hf₁ hg hg₁).toHom.toPowerSeries : A) : K) =
      PowerSeries.coeff n (f⁻¹.toPowerSeries.subst g.toPowerSeries) := by
  simp [integralIso, -FormalCoordinate.toPowerSeries_inv]

/-- Inverse-series coefficient coercion of `integralIso hf` to `K` agrees with `g⁻¹ ∘ f`. -/
@[simp, grind =] theorem subtype_coeff_integralIso_invHom {g : FormalCoordinate K}
    (hg : SatisfiesFunctionalEquation p σ s A g.toPowerSeries)
    (hg₁ : ∃ v ∈ A, v * PowerSeries.coeff 1 g.toPowerSeries = 1) (n : ℕ) :
    ((PowerSeries.coeff n
        (integralIso hf hσ hσp hs hf₁ hg hg₁).invHom.toPowerSeries : A) : K) =
      PowerSeries.coeff n (g⁻¹.toPowerSeries.subst f.toPowerSeries) := by
  simp [integralIso, -FormalCoordinate.toPowerSeries_inv]

/-- Base change of the forward series of `integralIso hf` along `A.subtype` equals `f⁻¹ ∘ g`. -/
@[simp, grind =] theorem map_subtype_integralIso_toPowerSeries {g : FormalCoordinate K}
    (hg : SatisfiesFunctionalEquation p σ s A g.toPowerSeries)
    (hg₁ : ∃ v ∈ A, v * PowerSeries.coeff 1 g.toPowerSeries = 1) :
    (integralIso hf hσ hσp hs hf₁ hg hg₁).toHom.toPowerSeries.map A.subtype =
      f⁻¹.toPowerSeries.subst g.toPowerSeries := by
  ext n; rw [PowerSeries.coeff_map, Subring.coe_subtype, subtype_coeff_integralIso_toHom hf]

/-- Under Frobenius-lift functional equation hypotheses `(p, σ, s)` over `A`, the descended
isomorphism `integralIso hf hσ hσp hs hf₁ hg hg₁` is strict if and only if `f` and `g` have equal
linear coefficients. -/
@[grind =] theorem isStrict_integralIso_iff {g : FormalCoordinate K}
    (hg : SatisfiesFunctionalEquation p σ s A g.toPowerSeries)
    (hg₁ : ∃ v ∈ A, v * PowerSeries.coeff 1 g.toPowerSeries = 1) :
    (integralIso hf hσ hσp hs hf₁ hg hg₁).IsStrict ↔
      PowerSeries.coeff 1 f.toPowerSeries = PowerSeries.coeff 1 g.toPowerSeries := by
  have hlin : ((PowerSeries.coeff 1
      (integralIso hf hσ hσp hs hf₁ hg hg₁).toHom.toPowerSeries : A) : K) =
      ((FormalCoordinate.linearCoeff f)⁻¹ : Kˣ) * PowerSeries.coeff 1 g.toPowerSeries := by
    rw [subtype_coeff_integralIso_toHom hf,
      PowerSeries.coeff_one_subst g.constantCoeff_toPowerSeries, Algebra.algebraMap_self_apply,
      ← FormalCoordinate.val_linearCoeff, map_inv]
  constructor
  · intro hS
    have h1 : ((PowerSeries.coeff 1
        (integralIso hf hσ hσp hs hf₁ hg hg₁).toHom.toPowerSeries : A) : K) = 1 := by
      rw [hS.coeff_one, OneMemClass.coe_one]
    rw [hlin] at h1
    calc
      PowerSeries.coeff 1 f.toPowerSeries =
          (FormalCoordinate.linearCoeff f : K) *
            (((FormalCoordinate.linearCoeff f)⁻¹ : Kˣ) *
              PowerSeries.coeff 1 g.toPowerSeries) := by
        rw [h1, mul_one, FormalCoordinate.val_linearCoeff]
      _ = PowerSeries.coeff 1 g.toPowerSeries := by rw [← mul_assoc, Units.mul_inv, one_mul]
  · exact fun heq ↦ ⟨A.subtype_injective <| by
      rw [Subring.coe_subtype, hlin, ← heq, ← FormalCoordinate.val_linearCoeff, Units.inv_mul,
        OneMemClass.coe_one]⟩

/-- When `f` and `g` have equal linear coefficients, the descended isomorphism
`integralIso hf ... hg ... : G_A ≅ F_A` is strict. -/
theorem isStrict_integralIso {g : FormalCoordinate K}
    (hg : SatisfiesFunctionalEquation p σ s A g.toPowerSeries)
    (hg₁ : ∃ v ∈ A, v * PowerSeries.coeff 1 g.toPowerSeries = 1)
    (hlin : PowerSeries.coeff 1 f.toPowerSeries = PowerSeries.coeff 1 g.toPowerSeries) :
    (integralIso hf hσ hσp hs hf₁ hg hg₁).IsStrict :=
  (isStrict_integralIso_iff hf hσ hσp hs hf₁ hg hg₁).mpr hlin

end SecondFunctionalEquation

end SatisfiesFunctionalEquation

end PaperLib

end
