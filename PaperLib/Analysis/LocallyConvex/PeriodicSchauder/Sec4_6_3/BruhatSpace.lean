/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_3.BruhatStep
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_3.BornologicalQuotient
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_3.PontryaginDensity
public import TauCeti.Analysis.LocallyConvex.FinalTopology

/-!
# Global Bruhat–Schwartz Spaces `S(G)`, `S_I(G)`, and `S_E(G)` on Modulated LCA Groups

This module constructs the global locally convex function spaces on an `ℝ>0`-modulated locally
compact abelian group `G`:

- `ModulatedExpSchwartz G I` ($S_I(G)$), the union of the Fréchet step spaces
  `ModulatedExpStep G I F` over finite subsets `F` of `PontryaginDual (normOneSubgroup G)`,
  endowed with the defining projective-limit locally convex topology `τ_proj` induced by the
  exponential weight maps into `ModulatedSchwartz G`;
- `ModulatedEntireSchwartz G` ($S_E(G) = S_{\mathbb{R}}(G)$);
- `ModulatedSchwartz G` ($S(G)$), the strict inductive limit of `ModulatedSchwartzStep G F`
  endowed with `TauCeti.finalLocallyConvexTopology`.

Each element is represented canonically by its Fourier–Harmonic coefficient family
`coeff : PontryaginDual (normOneSubgroup G) → ExpSchwartz I` (resp. `𝓢(ℝ, ℂ)`) supported on some
finitely generated subgroup `Λ_F = Subgroup.closure F` with word-length rapid decay, together with
its faithful harmonic evaluation as a continuous function `G → ℂ` (injective by character
orthogonality on the compact norm-one subgroup `normOneSubgroup G`).

## Main declarations

- `ModulatedBruhat.ModulatedExpSchwartz`, `ModulatedBruhat.ModulatedEntireSchwartz`,
  `ModulatedBruhat.ModulatedSchwartz`
- `ModulatedBruhat.expStepIncl`, `ModulatedBruhat.schwartzStepIncl`
- `ModulatedBruhat.modulatedExpEval`, `ModulatedBruhat.modulatedSchwartzEval`,
  `ModulatedBruhat.modulatedSchwartzEval_injective`, `ModulatedBruhat.modulatedExpEval_injective`
- `ModulatedBruhat.modulatedSchwartz_t2Space`,
  `ModulatedBruhat.modulatedSchwartz_bornologicalSpace`,
  `ModulatedBruhat.modulatedSchwartz_webbedSpace`, `ModulatedBruhat.modulatedExp_t2Space`
- `ModulatedBruhat.modulatedExpIncl`, `ModulatedBruhat.modulatedEntireToExp`,
  `ModulatedBruhat.modulatedExpToSchwartz`, `ModulatedBruhat.modulatedEntireToSchwartz`
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ComplexOrder NNReal SchwartzMap

namespace ModulatedBruhat

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [ModulatedGroup G]

/-! ### Global carriers `ModulatedExpSchwartz G I` and `ModulatedSchwartz G` -/

section Carriers

/-- Global exponentially weighted Bruhat–Schwartz space `S_I(G)` on a modulated LCA group `G`:
functions `φ : G → ℂ` represented by their Fourier coefficients `χ ↦ φ_χ ∈ ExpSchwartz I` on
`PontryaginDual (normOneSubgroup G)` supported on some finitely generated subgroup `Λ_F` with
word-length rapid decay. -/
@[ext]
structure ModulatedExpSchwartz (I : Set ℝ) where
  /-- Fourier–Harmonic coefficient family indexed by `PontryaginDual (normOneSubgroup G)`. -/
  coeff : PontryaginDual (normOneSubgroup G) → ExpSchwartz I
  /-- Witness that `coeff` is supported on some finitely generated subgroup `Λ_F` with rapid
  word-length decay. -/
  exists_step : ∃ F : Finset (PontryaginDual (normOneSubgroup G)),
    (∀ χ, χ ∉ DualFinSubgroup G F → coeff χ = 0) ∧
    HasRapidWordDecay (wordLength F) (expSchwartzSeminorm I)
      (fun χ : DualFinSubgroup G F ↦ coeff χ.1)

/-- The global entire-decay Bruhat–Schwartz space `S_E(G) = S_ℝ(G)`. -/
abbrev ModulatedEntireSchwartz := ModulatedExpSchwartz G Set.univ

/-- Global Bruhat–Schwartz space `S(G)` on a modulated LCA group `G`:
functions `φ : G → ℂ` represented by their Fourier coefficients `χ ↦ φ_χ ∈ 𝓢(ℝ, ℂ)` supported on
some finitely generated subgroup `Λ_F` with word-length rapid decay. -/
@[ext]
structure ModulatedSchwartz where
  /-- Fourier–Harmonic coefficient family indexed by `PontryaginDual (normOneSubgroup G)`. -/
  coeff : PontryaginDual (normOneSubgroup G) → 𝓢(ℝ, ℂ)
  /-- Witness that `coeff` is supported on some finitely generated subgroup `Λ_F` with rapid
  word-length decay. -/
  exists_step : ∃ F : Finset (PontryaginDual (normOneSubgroup G)),
    (∀ χ, χ ∉ DualFinSubgroup G F → coeff χ = 0) ∧
    HasRapidWordDecay (wordLength F)
      (fun p : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ p.1 p.2 : SeminormFamily ℂ 𝓢(ℝ, ℂ) (ℕ × ℕ))
      (fun χ : DualFinSubgroup G F ↦ coeff χ.1)

variable {G}

/-- Monotonicity of rapid word-length decay under enlarging the finite generating set `F₁ ⊆ F₂`. -/
theorem hasRapidWordDecay_union_left {κ E : Type*} [AddCommGroup E] [Module ℂ E]
    {q : SeminormFamily ℂ E κ} {F₁ F₂ : Finset (PontryaginDual (normOneSubgroup G))}
    (hF : F₁ ⊆ F₂) {c : PontryaginDual (normOneSubgroup G) → E}
    (hsupp : ∀ χ, χ ∉ DualFinSubgroup G F₁ → c χ = 0)
    (hdec : HasRapidWordDecay (wordLength F₁) q (fun χ : DualFinSubgroup G F₁ ↦ c χ.1)) :
    HasRapidWordDecay (wordLength F₂) q (fun χ : DualFinSubgroup G F₂ ↦ c χ.1) := by
  intro N p
  obtain ⟨M, hM⟩ := hdec N p
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨χ, rfl⟩
  by_cases hχ : χ.1 ∈ DualFinSubgroup G F₁
  · have hw : wordLength F₂ χ ≤ wordLength F₁ ⟨χ.1, hχ⟩ := by
      simpa using wordLength_mono hF ⟨χ.1, hχ⟩
    have hpow : (1 + (wordLength F₂ χ : ℝ)) ^ N ≤
        (1 + (wordLength F₁ ⟨χ.1, hχ⟩ : ℝ)) ^ N := by gcongr
    have hleM : (1 + (wordLength F₁ ⟨χ.1, hχ⟩ : ℝ)) ^ N * q p (c χ.1) ≤ M :=
      hM ⟨⟨χ.1, hχ⟩, rfl⟩
    exact ((mul_le_mul_of_nonneg_right hpow (apply_nonneg _ _)).trans hleM).trans (le_max_left _ _)
  · simp [hsupp χ.1 hχ]

/-- Step-support witness for the zero coefficient family. -/
theorem exists_step_zero_aux {κ E : Type*} [AddCommGroup E] [Module ℂ E]
    (q : SeminormFamily ℂ E κ) :
    ∃ F : Finset (PontryaginDual (normOneSubgroup G)),
      (∀ χ, χ ∉ DualFinSubgroup G F → (0 : E) = 0) ∧
      HasRapidWordDecay (wordLength F) q (fun _ : DualFinSubgroup G F ↦ (0 : E)) :=
  ⟨∅, fun _ _ ↦ rfl, hasRapidWordDecay_zero⟩

/-- Step-support witness for the sum of two rapidly decaying coefficient families. -/
theorem exists_step_add_aux {κ E : Type*} [AddCommGroup E] [Module ℂ E]
    {q : SeminormFamily ℂ E κ} {c₁ c₂ : PontryaginDual (normOneSubgroup G) → E}
    (h₁ : ∃ F₁ : Finset (PontryaginDual (normOneSubgroup G)),
      (∀ χ, χ ∉ DualFinSubgroup G F₁ → c₁ χ = 0) ∧
      HasRapidWordDecay (wordLength F₁) q (fun χ : DualFinSubgroup G F₁ ↦ c₁ χ.1))
    (h₂ : ∃ F₂ : Finset (PontryaginDual (normOneSubgroup G)),
      (∀ χ, χ ∉ DualFinSubgroup G F₂ → c₂ χ = 0) ∧
      HasRapidWordDecay (wordLength F₂) q (fun χ : DualFinSubgroup G F₂ ↦ c₂ χ.1)) :
    ∃ F : Finset (PontryaginDual (normOneSubgroup G)),
      (∀ χ, χ ∉ DualFinSubgroup G F → (c₁ + c₂) χ = 0) ∧
      HasRapidWordDecay (wordLength F) q (fun χ : DualFinSubgroup G F ↦ (c₁ + c₂) χ.1) := by
  classical
  obtain ⟨F₁, hsupp₁, hdec₁⟩ := h₁
  obtain ⟨F₂, hsupp₂, hdec₂⟩ := h₂
  refine ⟨F₁ ∪ F₂, fun χ hχ ↦ ?_, ?_⟩
  · have h1 : χ ∉ DualFinSubgroup G F₁ := fun hm ↦
      hχ (Subgroup.closure_mono (Finset.subset_union_left (s₁ := F₁) (s₂ := F₂)) hm)
    have h2 : χ ∉ DualFinSubgroup G F₂ := fun hm ↦
      hχ (Subgroup.closure_mono (Finset.subset_union_right (s₁ := F₁) (s₂ := F₂)) hm)
    simp [hsupp₁ χ h1, hsupp₂ χ h2]
  · let x₁ : RapidSeqSpace (wordLength (F₁ ∪ F₂)) q :=
      ⟨fun χ ↦ c₁ χ.1, hasRapidWordDecay_union_left Finset.subset_union_left hsupp₁ hdec₁⟩
    let x₂ : RapidSeqSpace (wordLength (F₁ ∪ F₂)) q :=
      ⟨fun χ ↦ c₂ χ.1, hasRapidWordDecay_union_left Finset.subset_union_right hsupp₂ hdec₂⟩
    exact hasRapidWordDecay_add (x := x₁) (y := x₂)

/-- Step-support witness for the negation of a rapidly decaying coefficient family. -/
theorem exists_step_neg_aux {κ E : Type*} [AddCommGroup E] [Module ℂ E]
    {q : SeminormFamily ℂ E κ} {c : PontryaginDual (normOneSubgroup G) → E}
    (h : ∃ F : Finset (PontryaginDual (normOneSubgroup G)),
      (∀ χ, χ ∉ DualFinSubgroup G F → c χ = 0) ∧
      HasRapidWordDecay (wordLength F) q (fun χ : DualFinSubgroup G F ↦ c χ.1)) :
    ∃ F : Finset (PontryaginDual (normOneSubgroup G)),
      (∀ χ, χ ∉ DualFinSubgroup G F → (-c) χ = 0) ∧
      HasRapidWordDecay (wordLength F) q (fun χ : DualFinSubgroup G F ↦ (-c) χ.1) := by
  obtain ⟨F, hsupp, hdec⟩ := h
  refine ⟨F, fun χ hχ ↦ by simp [hsupp χ hχ], ?_⟩
  let x : RapidSeqSpace (wordLength F) q := ⟨fun χ ↦ c χ.1, hdec⟩
  exact hasRapidWordDecay_neg (x := x)

/-- Step-support witness for the difference of two rapidly decaying coefficient families. -/
theorem exists_step_sub_aux {κ E : Type*} [AddCommGroup E] [Module ℂ E]
    {q : SeminormFamily ℂ E κ} {c₁ c₂ : PontryaginDual (normOneSubgroup G) → E}
    (h₁ : ∃ F₁ : Finset (PontryaginDual (normOneSubgroup G)),
      (∀ χ, χ ∉ DualFinSubgroup G F₁ → c₁ χ = 0) ∧
      HasRapidWordDecay (wordLength F₁) q (fun χ : DualFinSubgroup G F₁ ↦ c₁ χ.1))
    (h₂ : ∃ F₂ : Finset (PontryaginDual (normOneSubgroup G)),
      (∀ χ, χ ∉ DualFinSubgroup G F₂ → c₂ χ = 0) ∧
      HasRapidWordDecay (wordLength F₂) q (fun χ : DualFinSubgroup G F₂ ↦ c₂ χ.1)) :
    ∃ F : Finset (PontryaginDual (normOneSubgroup G)),
      (∀ χ, χ ∉ DualFinSubgroup G F → (c₁ - c₂) χ = 0) ∧
      HasRapidWordDecay (wordLength F) q (fun χ : DualFinSubgroup G F ↦ (c₁ - c₂) χ.1) := by
  rw [sub_eq_add_neg]
  exact exists_step_add_aux h₁ (exists_step_neg_aux h₂)

/-- Step-support witness for scalar multiples of a rapidly decaying coefficient family. -/
theorem exists_step_smul_aux {κ E : Type*} [AddCommGroup E] [Module ℂ E]
    {q : SeminormFamily ℂ E κ} (a : ℂ) {c : PontryaginDual (normOneSubgroup G) → E}
    (h : ∃ F : Finset (PontryaginDual (normOneSubgroup G)),
      (∀ χ, χ ∉ DualFinSubgroup G F → c χ = 0) ∧
      HasRapidWordDecay (wordLength F) q (fun χ : DualFinSubgroup G F ↦ c χ.1)) :
    ∃ F : Finset (PontryaginDual (normOneSubgroup G)),
      (∀ χ, χ ∉ DualFinSubgroup G F → (a • c) χ = 0) ∧
      HasRapidWordDecay (wordLength F) q (fun χ : DualFinSubgroup G F ↦ (a • c) χ.1) := by
  obtain ⟨F, hsupp, hdec⟩ := h
  refine ⟨F, fun χ hχ ↦ by simp [hsupp χ hχ], ?_⟩
  let x : RapidSeqSpace (wordLength F) q := ⟨fun χ ↦ c χ.1, hdec⟩
  exact hasRapidWordDecay_smul a (x := x)

/-! ### Algebraic structure on `ModulatedExpSchwartz G I` -/

instance instZeroModulatedExpSchwartz (I : Set ℝ) : Zero (ModulatedExpSchwartz G I) where
  zero := ⟨0, exists_step_zero_aux (expSchwartzSeminorm I)⟩

instance instAddModulatedExpSchwartz (I : Set ℝ) : Add (ModulatedExpSchwartz G I) where
  add φ ψ := ⟨φ.coeff + ψ.coeff, exists_step_add_aux φ.exists_step ψ.exists_step⟩

instance instNegModulatedExpSchwartz (I : Set ℝ) : Neg (ModulatedExpSchwartz G I) where
  neg φ := ⟨-φ.coeff, exists_step_neg_aux φ.exists_step⟩

instance instSubModulatedExpSchwartz (I : Set ℝ) : Sub (ModulatedExpSchwartz G I) where
  sub φ ψ := ⟨φ.coeff - ψ.coeff, exists_step_sub_aux φ.exists_step ψ.exists_step⟩

instance instSMulComplexModulatedExpSchwartz (I : Set ℝ) : SMul ℂ (ModulatedExpSchwartz G I) where
  smul c φ := ⟨c • φ.coeff, exists_step_smul_aux c φ.exists_step⟩

instance instSMulRealModulatedExpSchwartz (I : Set ℝ) : SMul ℝ (ModulatedExpSchwartz G I) where
  smul r φ := ⟨r • φ.coeff, by
    have hEq : r • φ.coeff = (r : ℂ) • φ.coeff := funext fun χ ↦
      RCLike.real_smul_eq_coe_smul (K := ℂ) r (φ.coeff χ)
    rw [hEq]
    exact exists_step_smul_aux (r : ℂ) φ.exists_step⟩

instance instSMulNatModulatedExpSchwartz (I : Set ℝ) : SMul ℕ (ModulatedExpSchwartz G I) where
  smul n φ := ⟨n • φ.coeff, by
    have hEq : n • φ.coeff = (n : ℂ) • φ.coeff := funext fun χ ↦ by
      simp [Nat.cast_smul_eq_nsmul]
    rw [hEq]
    exact exists_step_smul_aux (n : ℂ) φ.exists_step⟩

instance instSMulIntModulatedExpSchwartz (I : Set ℝ) : SMul ℤ (ModulatedExpSchwartz G I) where
  smul n φ := ⟨n • φ.coeff, by
    have hEq : n • φ.coeff = (n : ℂ) • φ.coeff := funext fun χ ↦ by
      simp [Int.cast_smul_eq_zsmul]
    rw [hEq]
    exact exists_step_smul_aux (n : ℂ) φ.exists_step⟩

@[simp] theorem ModulatedExpSchwartz.coeff_zero (I : Set ℝ)
    (χ : PontryaginDual (normOneSubgroup G)) : (0 : ModulatedExpSchwartz G I).coeff χ = 0 := rfl

@[simp] theorem ModulatedExpSchwartz.coeff_add {I : Set ℝ} (φ ψ : ModulatedExpSchwartz G I)
    (χ : PontryaginDual (normOneSubgroup G)) : (φ + ψ).coeff χ = φ.coeff χ + ψ.coeff χ := rfl

@[simp] theorem ModulatedExpSchwartz.coeff_neg {I : Set ℝ} (φ : ModulatedExpSchwartz G I)
    (χ : PontryaginDual (normOneSubgroup G)) : (-φ).coeff χ = -φ.coeff χ := rfl

@[simp] theorem ModulatedExpSchwartz.coeff_sub {I : Set ℝ} (φ ψ : ModulatedExpSchwartz G I)
    (χ : PontryaginDual (normOneSubgroup G)) : (φ - ψ).coeff χ = φ.coeff χ - ψ.coeff χ := rfl

@[simp] theorem ModulatedExpSchwartz.coeff_smul {I : Set ℝ} (c : ℂ) (φ : ModulatedExpSchwartz G I)
    (χ : PontryaginDual (normOneSubgroup G)) : (c • φ).coeff χ = c • φ.coeff χ := rfl

@[simp] theorem ModulatedExpSchwartz.coeff_real_smul {I : Set ℝ} (r : ℝ)
    (φ : ModulatedExpSchwartz G I) (χ : PontryaginDual (normOneSubgroup G)) :
    (r • φ).coeff χ = r • φ.coeff χ := rfl

instance instAddCommGroupModulatedExpSchwartz (I : Set ℝ) :
    AddCommGroup (ModulatedExpSchwartz G I) :=
  Function.Injective.addCommGroup ModulatedExpSchwartz.coeff
    (fun _ _ h ↦ ModulatedExpSchwartz.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplexModulatedExpSchwartz (I : Set ℝ) :
    Module ℂ (ModulatedExpSchwartz G I) :=
  Function.Injective.module ℂ
    { toFun := ModulatedExpSchwartz.coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ModulatedExpSchwartz.ext h) (fun _ _ ↦ rfl)

instance instModuleRealModulatedExpSchwartz (I : Set ℝ) :
    Module ℝ (ModulatedExpSchwartz G I) :=
  Function.Injective.module ℝ
    { toFun := ModulatedExpSchwartz.coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ModulatedExpSchwartz.ext h) (fun _ _ ↦ rfl)

instance instIsScalarTowerRealComplexModulatedExpSchwartz (I : Set ℝ) :
    IsScalarTower ℝ ℂ (ModulatedExpSchwartz G I) where
  smul_assoc r c φ := ModulatedExpSchwartz.ext (smul_assoc r c φ.coeff)

/-! ### Algebraic structure on `ModulatedSchwartz G` -/

instance instZeroModulatedSchwartz : Zero (ModulatedSchwartz G) where
  zero := ⟨0, exists_step_zero_aux
    (fun p : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ p.1 p.2 : SeminormFamily ℂ 𝓢(ℝ, ℂ) (ℕ × ℕ))⟩

instance instAddModulatedSchwartz : Add (ModulatedSchwartz G) where
  add φ ψ := ⟨φ.coeff + ψ.coeff, exists_step_add_aux φ.exists_step ψ.exists_step⟩

instance instNegModulatedSchwartz : Neg (ModulatedSchwartz G) where
  neg φ := ⟨-φ.coeff, exists_step_neg_aux φ.exists_step⟩

instance instSubModulatedSchwartz : Sub (ModulatedSchwartz G) where
  sub φ ψ := ⟨φ.coeff - ψ.coeff, exists_step_sub_aux φ.exists_step ψ.exists_step⟩

instance instSMulComplexModulatedSchwartz : SMul ℂ (ModulatedSchwartz G) where
  smul c φ := ⟨c • φ.coeff, exists_step_smul_aux c φ.exists_step⟩

instance instSMulRealModulatedSchwartz : SMul ℝ (ModulatedSchwartz G) where
  smul r φ := ⟨r • φ.coeff, by
    have hEq : r • φ.coeff = (r : ℂ) • φ.coeff := funext fun χ ↦
      RCLike.real_smul_eq_coe_smul (K := ℂ) r (φ.coeff χ)
    rw [hEq]
    exact exists_step_smul_aux (r : ℂ) φ.exists_step⟩

instance instSMulNatModulatedSchwartz : SMul ℕ (ModulatedSchwartz G) where
  smul n φ := ⟨n • φ.coeff, by
    have hEq : n • φ.coeff = (n : ℂ) • φ.coeff := funext fun χ ↦ by
      simp [Nat.cast_smul_eq_nsmul]
    rw [hEq]
    exact exists_step_smul_aux (n : ℂ) φ.exists_step⟩

instance instSMulIntModulatedSchwartz : SMul ℤ (ModulatedSchwartz G) where
  smul n φ := ⟨n • φ.coeff, by
    have hEq : n • φ.coeff = (n : ℂ) • φ.coeff := funext fun χ ↦ by
      simp [Int.cast_smul_eq_zsmul]
    rw [hEq]
    exact exists_step_smul_aux (n : ℂ) φ.exists_step⟩

@[simp] theorem ModulatedSchwartz.coeff_zero
    (χ : PontryaginDual (normOneSubgroup G)) : (0 : ModulatedSchwartz G).coeff χ = 0 := rfl

@[simp] theorem ModulatedSchwartz.coeff_add (φ ψ : ModulatedSchwartz G)
    (χ : PontryaginDual (normOneSubgroup G)) : (φ + ψ).coeff χ = φ.coeff χ + ψ.coeff χ := rfl

@[simp] theorem ModulatedSchwartz.coeff_neg (φ : ModulatedSchwartz G)
    (χ : PontryaginDual (normOneSubgroup G)) : (-φ).coeff χ = -φ.coeff χ := rfl

@[simp] theorem ModulatedSchwartz.coeff_sub (φ ψ : ModulatedSchwartz G)
    (χ : PontryaginDual (normOneSubgroup G)) : (φ - ψ).coeff χ = φ.coeff χ - ψ.coeff χ := rfl

@[simp] theorem ModulatedSchwartz.coeff_smul (c : ℂ) (φ : ModulatedSchwartz G)
    (χ : PontryaginDual (normOneSubgroup G)) : (c • φ).coeff χ = c • φ.coeff χ := rfl

@[simp] theorem ModulatedSchwartz.coeff_real_smul (r : ℝ) (φ : ModulatedSchwartz G)
    (χ : PontryaginDual (normOneSubgroup G)) : (r • φ).coeff χ = r • φ.coeff χ := rfl

instance instAddCommGroupModulatedSchwartz : AddCommGroup (ModulatedSchwartz G) :=
  Function.Injective.addCommGroup ModulatedSchwartz.coeff
    (fun _ _ h ↦ ModulatedSchwartz.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplexModulatedSchwartz : Module ℂ (ModulatedSchwartz G) :=
  Function.Injective.module ℂ
    { toFun := ModulatedSchwartz.coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ModulatedSchwartz.ext h) (fun _ _ ↦ rfl)

instance instModuleRealModulatedSchwartz : Module ℝ (ModulatedSchwartz G) :=
  Function.Injective.module ℝ
    { toFun := ModulatedSchwartz.coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ModulatedSchwartz.ext h) (fun _ _ ↦ rfl)

instance instIsScalarTowerRealComplexModulatedSchwartz :
    IsScalarTower ℝ ℂ (ModulatedSchwartz G) where
  smul_assoc r c φ := ModulatedSchwartz.ext (smul_assoc r c φ.coeff)

end Carriers

/-! ### Step inclusions and final locally convex (LF) topologies -/

section FinalTopology

variable {G}

/-- Canonical `ℂ`-linear inclusion of the step space `ModulatedExpStep G I F` into
`ModulatedExpSchwartz G I` via extension by zero outside `Λ_F`. -/
def expStepInclLM (I : Set ℝ) (F : Finset (PontryaginDual (normOneSubgroup G))) :
    ModulatedExpStep G I F →ₗ[ℂ] ModulatedExpSchwartz G I := by
  classical
  exact
    { toFun := fun φ ↦
        ⟨fun χ ↦ if hχ : χ ∈ DualFinSubgroup G F then φ.coeff ⟨χ, hχ⟩ else 0,
         ⟨F, fun χ hχ ↦ by simp [hχ], by
           have hEq : (fun χ : DualFinSubgroup G F ↦
               if hχ : χ.1 ∈ DualFinSubgroup G F then φ.coeff ⟨χ.1, hχ⟩ else 0) = φ.coeff :=
             funext fun χ ↦ by simp [χ.2]
           rw [hEq]
           exact φ.rapid⟩⟩
      map_add' := fun φ ψ ↦ ModulatedExpSchwartz.ext <| funext fun χ ↦ by
        rw [ModulatedExpSchwartz.coeff_add]
        by_cases hχ : χ ∈ DualFinSubgroup G F <;> simp [hχ]
      map_smul' := fun c φ ↦ ModulatedExpSchwartz.ext <| funext fun χ ↦ by
        rw [RingHom.id_apply, ModulatedExpSchwartz.coeff_smul]
        by_cases hχ : χ ∈ DualFinSubgroup G F <;> simp [hχ] }

@[simp]
theorem expStepInclLM_coeff (I : Set ℝ) (F : Finset (PontryaginDual (normOneSubgroup G)))
    (φ : ModulatedExpStep G I F) (χ : PontryaginDual (normOneSubgroup G))
    [Decidable (χ ∈ DualFinSubgroup G F)] :
    (expStepInclLM I F φ).coeff χ =
      if hχ : χ ∈ DualFinSubgroup G F then φ.coeff ⟨χ, hχ⟩ else 0 := by
  dsimp only [expStepInclLM, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hχ : χ ∈ DualFinSubgroup G F <;> simp [hχ]

/-- Canonical `ℂ`-linear inclusion of the step space `ModulatedSchwartzStep G F` into
`ModulatedSchwartz G` via extension by zero outside `Λ_F`. -/
def schwartzStepInclLM (F : Finset (PontryaginDual (normOneSubgroup G))) :
    ModulatedSchwartzStep G F →ₗ[ℂ] ModulatedSchwartz G := by
  classical
  exact
    { toFun := fun φ ↦
        ⟨fun χ ↦ if hχ : χ ∈ DualFinSubgroup G F then φ.coeff ⟨χ, hχ⟩ else 0,
         ⟨F, fun χ hχ ↦ by simp [hχ], by
           have hEq : (fun χ : DualFinSubgroup G F ↦
               if hχ : χ.1 ∈ DualFinSubgroup G F then φ.coeff ⟨χ.1, hχ⟩ else 0) = φ.coeff :=
             funext fun χ ↦ by simp [χ.2]
           rw [hEq]
           exact φ.rapid⟩⟩
      map_add' := fun φ ψ ↦ ModulatedSchwartz.ext <| funext fun χ ↦ by
        rw [ModulatedSchwartz.coeff_add]
        by_cases hχ : χ ∈ DualFinSubgroup G F <;> simp [hχ]
      map_smul' := fun c φ ↦ ModulatedSchwartz.ext <| funext fun χ ↦ by
        rw [RingHom.id_apply, ModulatedSchwartz.coeff_smul]
        by_cases hχ : χ ∈ DualFinSubgroup G F <;> simp [hχ] }

@[simp]
theorem schwartzStepInclLM_coeff (F : Finset (PontryaginDual (normOneSubgroup G)))
    (φ : ModulatedSchwartzStep G F) (χ : PontryaginDual (normOneSubgroup G))
    [Decidable (χ ∈ DualFinSubgroup G F)] :
    (schwartzStepInclLM F φ).coeff χ =
      if hχ : χ ∈ DualFinSubgroup G F then φ.coeff ⟨χ, hχ⟩ else 0 := by
  dsimp only [schwartzStepInclLM, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hχ : χ ∈ DualFinSubgroup G F <;> simp [hχ]

/-- Every element of `ModulatedExpSchwartz G I` lies in the image of some `expStepInclLM I F`. -/
theorem exists_expStepInclLM_eq {I : Set ℝ} (φ : ModulatedExpSchwartz G I) :
    ∃ (F : Finset (PontryaginDual (normOneSubgroup G))) (ψ : ModulatedExpStep G I F),
      expStepInclLM I F ψ = φ := by
  classical
  obtain ⟨F, hsupp, hdec⟩ := φ.exists_step
  refine ⟨F, ⟨fun χ ↦ φ.coeff χ.1, hdec⟩, ModulatedExpSchwartz.ext <| funext fun χ ↦ ?_⟩
  rw [expStepInclLM_coeff]
  by_cases hχ : χ ∈ DualFinSubgroup G F
  · simp [hχ]
  · simp [hχ, hsupp χ hχ]

/-- Every element of `ModulatedSchwartz G` lies in the image of some `schwartzStepInclLM F`. -/
theorem exists_schwartzStepInclLM_eq (φ : ModulatedSchwartz G) :
    ∃ (F : Finset (PontryaginDual (normOneSubgroup G))) (ψ : ModulatedSchwartzStep G F),
      schwartzStepInclLM F ψ = φ := by
  classical
  obtain ⟨F, hsupp, hdec⟩ := φ.exists_step
  refine ⟨F, ⟨fun χ ↦ φ.coeff χ.1, hdec⟩, ModulatedSchwartz.ext <| funext fun χ ↦ ?_⟩
  rw [schwartzStepInclLM_coeff]
  by_cases hχ : χ ∈ DualFinSubgroup G F
  · simp [hχ]
  · simp [hχ, hsupp χ hχ]

/-- `expStepInclLM` is injective. -/
theorem expStepInclLM_injective (I : Set ℝ) (F : Finset (PontryaginDual (normOneSubgroup G))) :
    Function.Injective (expStepInclLM (G := G) I F) := by
  classical
  intro φ ψ hEq
  refine RapidSeqSpace.ext_apply fun χ ↦ ?_
  have h1 := congrArg (fun f : ModulatedExpSchwartz G I ↦ f.coeff χ.1) hEq
  simpa [χ.2] using h1

/-- `schwartzStepInclLM` is injective. -/
theorem schwartzStepInclLM_injective (F : Finset (PontryaginDual (normOneSubgroup G))) :
    Function.Injective (schwartzStepInclLM (G := G) F) := by
  classical
  intro φ ψ hEq
  refine RapidSeqSpace.ext_apply fun χ ↦ ?_
  have h1 := congrArg (fun f : ModulatedSchwartz G ↦ f.coeff χ.1) hEq
  simpa [χ.2] using h1

/-- Inductive-limit locally convex topology on `ModulatedSchwartz G` generated by the step
inclusions `schwartzStepInclLM F`. -/
@[instance_reducible]
instance instTopologicalSpaceModulatedSchwartz :
    TopologicalSpace (ModulatedSchwartz G) :=
  TauCeti.finalLocallyConvexTopology fun F : Finset (PontryaginDual (normOneSubgroup G)) ↦
    (schwartzStepInclLM (G := G) F).restrictScalars ℝ

instance instIsTopologicalAddGroupModulatedSchwartz :
    IsTopologicalAddGroup (ModulatedSchwartz G) := by
  change @IsTopologicalAddGroup (ModulatedSchwartz G)
    (TauCeti.finalLocallyConvexTopology fun F : Finset (PontryaginDual (normOneSubgroup G)) ↦
      (schwartzStepInclLM (G := G) F).restrictScalars ℝ) _
  infer_instance

instance instContinuousSMulRealModulatedSchwartz :
    ContinuousSMul ℝ (ModulatedSchwartz G) := by
  change @ContinuousSMul ℝ (ModulatedSchwartz G) _ _
    (TauCeti.finalLocallyConvexTopology fun F : Finset (PontryaginDual (normOneSubgroup G)) ↦
      (schwartzStepInclLM (G := G) F).restrictScalars ℝ)
  infer_instance

instance instLocallyConvexSpaceRealModulatedSchwartz :
    LocallyConvexSpace ℝ (ModulatedSchwartz G) := by
  change @LocallyConvexSpace ℝ (ModulatedSchwartz G) _ _ _ _
    (TauCeti.finalLocallyConvexTopology fun F : Finset (PontryaginDual (normOneSubgroup G)) ↦
      (schwartzStepInclLM (G := G) F).restrictScalars ℝ)
  infer_instance

/-- Continuous step inclusion `ModulatedSchwartzStep G F →L[ℂ] ModulatedSchwartz G`. -/
def schwartzStepIncl (F : Finset (PontryaginDual (normOneSubgroup G))) :
    ModulatedSchwartzStep G F →L[ℂ] ModulatedSchwartz G where
  toLinearMap := schwartzStepInclLM F
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun F' : Finset (PontryaginDual (normOneSubgroup G)) ↦
      (schwartzStepInclLM (G := G) F').restrictScalars ℝ) F

@[simp]
theorem schwartzStepIncl_apply (F : Finset (PontryaginDual (normOneSubgroup G)))
    (φ : ModulatedSchwartzStep G F) :
    schwartzStepIncl F φ = schwartzStepInclLM F φ := by rfl

/-- Complex scalar multiplication is continuous on `ModulatedSchwartz G`. -/
instance instContinuousSMulComplexModulatedSchwartz :
    ContinuousSMul ℂ (ModulatedSchwartz G) := by
  let mulILM : ModulatedSchwartz G →ₗ[ℝ] ModulatedSchwartz G :=
    { toFun := fun φ ↦ Complex.I • φ
      map_add' := fun φ ψ ↦ smul_add Complex.I φ ψ
      map_smul' := fun r φ ↦ by
        simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm] }
  let mulI : ModulatedSchwartz G →L[ℝ] ModulatedSchwartz G :=
    TauCeti.FinalLocallyConvexTopology.lift
      (fun F : Finset (PontryaginDual (normOneSubgroup G)) ↦
        (schwartzStepInclLM (G := G) F).restrictScalars ℝ) mulILM
      fun F ↦ by
        have hcomp : (fun φ : ModulatedSchwartzStep G F ↦ Complex.I • schwartzStepInclLM F φ) =
            fun φ ↦ schwartzStepIncl F (Complex.I • φ) := funext fun φ ↦ by
          rw [schwartzStepIncl_apply, map_smul]
        change Continuous (fun φ : ModulatedSchwartzStep G F ↦ Complex.I • schwartzStepInclLM F φ)
        rw [hcomp]
        exact (schwartzStepIncl F).continuous.comp (continuous_const_smul Complex.I)
  refine ⟨?_⟩
  have hdecomp : (fun p : ℂ × ModulatedSchwartz G ↦ p.1 • p.2) =
      fun p ↦ p.1.re • p.2 + p.1.im • mulI p.2 := funext fun ⟨z, φ⟩ ↦ by
    have hmul : mulI φ = Complex.I • φ :=
      TauCeti.FinalLocallyConvexTopology.lift_apply _ mulILM _ φ
    change z • φ = z.re • φ + z.im • mulI φ
    rw [hmul, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul, ← add_smul]
    exact congrArg (· • φ) (Complex.re_add_im z).symm
  rw [hdecomp]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul (mulI.continuous.comp continuous_snd))

instance instLocallyConvexSpaceComplexModulatedSchwartz :
    LocallyConvexSpace ℂ (ModulatedSchwartz G) :=
  LocallyConvexSpace.of_real

/-- Universal property lift for `ℂ`-linear maps out of `ModulatedSchwartz G`. -/
def liftModulatedSchwartz {H : Type*} [AddCommGroup H] [Module ℂ H] [Module ℝ H]
    [IsScalarTower ℝ ℂ H] [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]
    [LocallyConvexSpace ℝ H] (f : ModulatedSchwartz G →ₗ[ℂ] H)
    (hf : ∀ F : Finset (PontryaginDual (normOneSubgroup G)),
      Continuous (f ∘ schwartzStepInclLM F)) :
    ModulatedSchwartz G →L[ℂ] H :=
  TauCeti.FinalLocallyConvexTopology.lift
    (fun F : Finset (PontryaginDual (normOneSubgroup G)) ↦
      (schwartzStepInclLM (G := G) F).restrictScalars ℝ) f hf

@[simp]
theorem liftModulatedSchwartz_apply {H : Type*} [AddCommGroup H] [Module ℂ H] [Module ℝ H]
    [IsScalarTower ℝ ℂ H] [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]
    [LocallyConvexSpace ℝ H] (f : ModulatedSchwartz G →ₗ[ℂ] H)
    (hf : ∀ F : Finset (PontryaginDual (normOneSubgroup G)),
      Continuous (f ∘ schwartzStepInclLM F))
    (φ : ModulatedSchwartz G) :
    liftModulatedSchwartz f hf φ = f φ :=
  TauCeti.FinalLocallyConvexTopology.lift_apply _ f hf φ

/-- Continuous coordinate extraction `φ ↦ φ.coeff χ` on `ModulatedSchwartz G`. -/
def modulatedSchwartzCoeffCLM (χ : PontryaginDual (normOneSubgroup G)) :
    ModulatedSchwartz G →L[ℂ] 𝓢(ℝ, ℂ) :=
  liftModulatedSchwartz
    { toFun := fun φ ↦ φ.coeff χ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun F ↦ by
      classical
      let hq : WithSeminorms (fun p : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ p.1 p.2 :
          SeminormFamily ℂ 𝓢(ℝ, ℂ) (ℕ × ℕ)) := schwartz_withSeminorms ℂ ℝ ℂ
      by_cases hχ : χ ∈ DualFinSubgroup G F
      · have hEq : (fun φ : ModulatedSchwartzStep G F ↦ (schwartzStepInclLM F φ).coeff χ) =
            rapidSeqCoordCLM (w := wordLength F) hq (⟨χ, hχ⟩ : DualFinSubgroup G F) :=
          funext fun φ ↦ by simp [hχ]
        change Continuous (fun φ : ModulatedSchwartzStep G F ↦ (schwartzStepInclLM F φ).coeff χ)
        rw [hEq]
        exact (rapidSeqCoordCLM (w := wordLength F) hq (⟨χ, hχ⟩ : DualFinSubgroup G F)).continuous
      · have hEq : (fun φ : ModulatedSchwartzStep G F ↦ (schwartzStepInclLM F φ).coeff χ) = 0 :=
          funext fun φ ↦ by simp [hχ]
        change Continuous (fun φ : ModulatedSchwartzStep G F ↦ (schwartzStepInclLM F φ).coeff χ)
        rw [hEq]
        exact continuous_const

@[simp]
theorem modulatedSchwartzCoeffCLM_apply (χ : PontryaginDual (normOneSubgroup G))
    (φ : ModulatedSchwartz G) :
    modulatedSchwartzCoeffCLM χ φ = φ.coeff χ :=
  liftModulatedSchwartz_apply _ _ φ

/-- `ModulatedSchwartz G` is Hausdorff. -/
instance instT2SpaceModulatedSchwartz : T2Space (ModulatedSchwartz G) :=
  ⟨fun φ ψ hne ↦ by
    have hex : ∃ χ, φ.coeff χ ≠ ψ.coeff χ := by
      by_contra! hall
      exact hne (ModulatedSchwartz.ext (funext hall))
    obtain ⟨χ, hχ⟩ := hex
    obtain ⟨U, V, hUo, hVo, hφU, hψV, hdisj⟩ := t2_separation hχ
    exact ⟨modulatedSchwartzCoeffCLM χ ⁻¹' U, modulatedSchwartzCoeffCLM χ ⁻¹' V,
      hUo.preimage (modulatedSchwartzCoeffCLM χ).continuous,
      hVo.preimage (modulatedSchwartzCoeffCLM χ).continuous,
      by simpa using hφU, by simpa using hψV, hdisj.preimage _⟩⟩

/-- `ModulatedSchwartz G` is bornological over `ℂ`. -/
instance instBornologicalSpaceModulatedSchwartz : BornologicalSpace ℂ (ModulatedSchwartz G) := by
  have _ : ∀ F : Finset (PontryaginDual (normOneSubgroup G)),
      BornologicalSpace ℝ (ModulatedSchwartzStep G F) := fun _ ↦
    FirstCountableTopology.instBornologicalSpace
  have _ : BornologicalSpace ℝ (ModulatedSchwartz G) :=
    TauCeti.FinalLocallyConvexTopology.bornologicalSpace
      (fun F : Finset (PontryaginDual (normOneSubgroup G)) ↦
        (schwartzStepInclLM (G := G) F).restrictScalars ℝ)
  exact bornologicalSpace_of_real

/-- When `G` is Hausdorff and second countable, `PontryaginDual (normOneSubgroup G)` is countable
and so `Finset (PontryaginDual (normOneSubgroup G))` admits a surjection from `ℕ`. -/
theorem exists_nat_surjective_dualFinset [T2Space G] [SecondCountableTopology G] :
    ∃ e : ℕ → Finset (PontryaginDual (normOneSubgroup G)), Function.Surjective e := by
  have _ : SecondCountableTopology (normOneSubgroup G) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have _ : Countable (PontryaginDual (normOneSubgroup G)) := countable_pontryaginDual
  exact exists_surjective_nat (Finset (PontryaginDual (normOneSubgroup G)))

/-- When `G` is Hausdorff and second countable, `ModulatedSchwartz G` is webbed over `ℂ`. -/
theorem modulatedSchwartz_webbedSpace [T2Space G] [SecondCountableTopology G] :
    WebbedSpace ℂ (ModulatedSchwartz G) := by
  obtain ⟨e, he⟩ := exists_nat_surjective_dualFinset (G := G)
  refine WebbedSpace.of_iUnion_range_eq_univ (fun n : ℕ ↦ schwartzStepIncl (e n)) ?_
  ext φ
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨F, ψ, hψ⟩ := exists_schwartzStepInclLM_eq φ
  obtain ⟨n, rfl⟩ := he F
  exact ⟨n, ψ, hψ⟩

/-- The LF topology on `ModulatedSchwartz G` equals the countable final locally convex topology
generated by any enumeration `e : ℕ → Finset (PontryaginDual (normOneSubgroup G))`. -/
theorem modulatedSchwartz_topology_eq_nat (e : ℕ → Finset (PontryaginDual (normOneSubgroup G)))
    (he : Function.Surjective e) :
    (instTopologicalSpaceModulatedSchwartz (G := G)) =
      TauCeti.finalLocallyConvexTopology
        (fun n : ℕ ↦ (schwartzStepInclLM (G := G) (e n)).restrictScalars ℝ) := by
  classical
  refine TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor _ _ ?_ ?_
  · intro F
    obtain ⟨n, rfl⟩ := he F
    refine ⟨{n}, fun m ↦ if h : m = n then (h ▸ LinearMap.id) else 0, ?_, ?_⟩
    · intro m hm
      rw [Finset.mem_singleton.mp hm]
      simpa using continuous_id
    · simp
  · intro n
    refine ⟨{e n}, fun F ↦ if h : F = e n then (h ▸ LinearMap.id) else 0, ?_, ?_⟩
    · intro F hF
      rw [Finset.mem_singleton.mp hF]
      simpa using continuous_id
    · simp

/-- `ℂ`-linear exponential-weight extraction `ModulatedExpSchwartz G I →ₗ[ℂ] ModulatedSchwartz G`
at `β : I`, acting on each harmonic coefficient by `expSchwartzWeight _ β`. -/
def modulatedExpWeightLM (I : Set ℝ) (β : I) :
    ModulatedExpSchwartz G I →ₗ[ℂ] ModulatedSchwartz G where
  toFun φ :=
    ⟨fun χ ↦ expSchwartzWeight (φ.coeff χ) β, by
      obtain ⟨F, hsupp, hdec⟩ := φ.exists_step
      refine ⟨F, fun χ hχ ↦ ?_, ?_⟩
      · rw [hsupp χ hχ, ← expSchwartzWeightLM_apply, map_zero]
      · let ψ : ModulatedExpStep G I F := ⟨fun χ ↦ φ.coeff χ.1, hdec⟩
        have hcoeff : (fun χ : DualFinSubgroup G F ↦ expSchwartzWeight (φ.coeff χ.1) β) =
            (expStepWeightStep I β F ψ).coeff :=
          funext fun χ ↦ (expStepWeightStep_apply I β F ψ χ).symm
        rw [hcoeff]
        exact (expStepWeightStep I β F ψ).rapid⟩
  map_add' φ ψ := ModulatedSchwartz.ext <| funext fun χ ↦ by
    simp only [ModulatedExpSchwartz.coeff_add, ModulatedSchwartz.coeff_add,
      ← expSchwartzWeightLM_apply]
    exact map_add (expSchwartzWeightLM I β) (φ.coeff χ) (ψ.coeff χ)
  map_smul' c φ := ModulatedSchwartz.ext <| funext fun χ ↦ by
    simp only [RingHom.id_apply, ModulatedExpSchwartz.coeff_smul, ModulatedSchwartz.coeff_smul,
      ← expSchwartzWeightLM_apply]
    exact map_smul (expSchwartzWeightLM I β) c (φ.coeff χ)

@[simp]
theorem modulatedExpWeightLM_coeff (I : Set ℝ) (β : I) (φ : ModulatedExpSchwartz G I)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpWeightLM I β φ).coeff χ = expSchwartzWeight (φ.coeff χ) β := by rfl

/-- Projective-limit product embedding `φ ↦ (β ↦ modulatedExpWeightLM I β φ)` from
`ModulatedExpSchwartz G I` into `I → ModulatedSchwartz G`. -/
def modulatedExpWeightEmbedLM (I : Set ℝ) :
    ModulatedExpSchwartz G I →ₗ[ℂ] (I → ModulatedSchwartz G) where
  toFun φ β := modulatedExpWeightLM I β φ
  map_add' φ ψ := funext fun β ↦ map_add (modulatedExpWeightLM I β) φ ψ
  map_smul' c φ := funext fun β ↦ map_smul (modulatedExpWeightLM I β) c φ

@[simp]
theorem modulatedExpWeightEmbedLM_apply (I : Set ℝ) (φ : ModulatedExpSchwartz G I) (β : I) :
    modulatedExpWeightEmbedLM I φ β = modulatedExpWeightLM I β φ := by rfl

/-- `modulatedExpWeightEmbedLM` is injective whenever `I` is nonempty. -/
theorem modulatedExpWeightEmbedLM_injective {I : Set ℝ} (hI_ne : I.Nonempty) :
    Function.Injective (modulatedExpWeightEmbedLM (G := G) I) := by
  obtain ⟨β₀, hβ₀⟩ := hI_ne
  intro φ ψ hEq
  refine ModulatedExpSchwartz.ext <| funext fun χ ↦ ExpSchwartz.ext_apply fun u ↦ ?_
  have h1 := congrArg (fun x : ModulatedSchwartz G ↦ x.coeff χ u)
    (congrFun hEq ⟨β₀, hβ₀⟩)
  simp only [modulatedExpWeightEmbedLM_apply, modulatedExpWeightLM_coeff,
    expSchwartzWeight_apply] at h1
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') h1

/-- Defining projective-limit locally convex topology `τ_proj` on `ModulatedExpSchwartz G I`,
induced by the weight maps `modulatedExpWeightLM I β : S_I(G) → S(G)` for `β ∈ I`. -/
@[instance_reducible]
instance instTopologicalSpaceModulatedExpSchwartz (I : Set ℝ) :
    TopologicalSpace (ModulatedExpSchwartz G I) :=
  TopologicalSpace.induced (modulatedExpWeightEmbedLM (G := G) I) inferInstance

/-- `modulatedExpWeightEmbedLM` is topologically inducing for `ModulatedExpSchwartz G I`. -/
theorem isInducing_modulatedExpWeightEmbedLM (I : Set ℝ) :
    Topology.IsInducing (modulatedExpWeightEmbedLM (G := G) I) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroupModulatedExpSchwartz (I : Set ℝ) :
    IsTopologicalAddGroup (ModulatedExpSchwartz G I) :=
  isTopologicalAddGroup_induced (modulatedExpWeightEmbedLM (G := G) I)

instance instContinuousSMulComplexModulatedExpSchwartz (I : Set ℝ) :
    ContinuousSMul ℂ (ModulatedExpSchwartz G I) :=
  continuousSMul_induced (modulatedExpWeightEmbedLM (G := G) I)

instance instContinuousSMulRealModulatedExpSchwartz (I : Set ℝ) :
    ContinuousSMul ℝ (ModulatedExpSchwartz G I) :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpaceRealModulatedExpSchwartz (I : Set ℝ) :
    LocallyConvexSpace ℝ (ModulatedExpSchwartz G I) :=
  LocallyConvexSpace.induced ((modulatedExpWeightEmbedLM (G := G) I).restrictScalars ℝ)

instance instLocallyConvexSpaceComplexModulatedExpSchwartz (I : Set ℝ) :
    LocallyConvexSpace ℂ (ModulatedExpSchwartz G I) :=
  LocallyConvexSpace.of_real

/-- Continuous exponential-weight map `ModulatedExpSchwartz G I →L[ℂ] ModulatedSchwartz G` at
`β : I`. -/
def modulatedExpWeightCLM (I : Set ℝ) (β : I) :
    ModulatedExpSchwartz G I →L[ℂ] ModulatedSchwartz G where
  toLinearMap := modulatedExpWeightLM I β
  cont := (continuous_apply β).comp (isInducing_modulatedExpWeightEmbedLM I).continuous

theorem modulatedExpWeightCLM_apply (I : Set ℝ) (β : I) (φ : ModulatedExpSchwartz G I) :
    modulatedExpWeightCLM I β φ = modulatedExpWeightLM I β φ := by rfl

@[simp]
theorem modulatedExpWeightCLM_coeff (I : Set ℝ) (β : I) (φ : ModulatedExpSchwartz G I)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpWeightCLM I β φ).coeff χ = expSchwartzWeight (φ.coeff χ) β := by rfl

/-- Continuous step inclusion `ModulatedExpStep G I F →L[ℂ] ModulatedExpSchwartz G I`. -/
def expStepIncl (I : Set ℝ) (F : Finset (PontryaginDual (normOneSubgroup G))) :
    ModulatedExpStep G I F →L[ℂ] ModulatedExpSchwartz G I where
  toLinearMap := expStepInclLM I F
  cont := by
    classical
    rw [(isInducing_modulatedExpWeightEmbedLM I).continuous_iff]
    refine continuous_pi fun β ↦ ?_
    have hEq : (fun a : ModulatedExpStep G I F ↦
        (modulatedExpWeightEmbedLM I ∘ (expStepInclLM I F).toFun) a β) =
        (schwartzStepIncl F).comp (expStepWeightStep I β F) := funext fun φ ↦ by
      refine ModulatedSchwartz.ext <| funext fun χ ↦ ?_
      change expSchwartzWeight ((expStepInclLM I F φ).coeff χ) β =
        (schwartzStepInclLM F (expStepWeightStep I β F φ)).coeff χ
      rw [expStepInclLM_coeff, schwartzStepInclLM_coeff]
      by_cases hχ : χ ∈ DualFinSubgroup G F
      · simp [hχ]
      · simp only [hχ, ↓reduceDIte, ← expSchwartzWeightLM_apply, map_zero]
    exact hEq ▸ ((schwartzStepIncl F).comp (expStepWeightStep I β F)).continuous

@[simp]
theorem expStepIncl_apply (I : Set ℝ) (F : Finset (PontryaginDual (normOneSubgroup G)))
    (φ : ModulatedExpStep G I F) :
    expStepIncl I F φ = expStepInclLM I F φ := by rfl

/-- `ModulatedExpSchwartz G I` is Hausdorff whenever `I` is nonempty. -/
theorem modulatedExp_t2Space {I : Set ℝ} (hI_ne : I.Nonempty) :
    T2Space (ModulatedExpSchwartz G I) :=
  Topology.IsEmbedding.t2Space
    ⟨isInducing_modulatedExpWeightEmbedLM I, modulatedExpWeightEmbedLM_injective hI_ne⟩

/-- `ModulatedEntireSchwartz G` (`I = Set.univ`) is Hausdorff. -/
instance instT2SpaceModulatedEntireSchwartz : T2Space (ModulatedEntireSchwartz G) :=
  modulatedExp_t2Space ⟨0, trivial⟩

/-- Continuous coordinate extraction `φ ↦ φ.coeff χ` on `ModulatedExpSchwartz G I`. -/
def modulatedExpCoeffCLM (I : Set ℝ) (χ : PontryaginDual (normOneSubgroup G)) :
    ModulatedExpSchwartz G I →L[ℂ] ExpSchwartz I where
  toFun φ := φ.coeff χ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    rw [(isUniformInducing_expSchwartzEmbedLM I).isInducing.continuous_iff]
    refine continuous_pi fun β ↦ ?_
    have hEq : (fun a : ModulatedExpSchwartz G I ↦
        (expSchwartzEmbedLM I ∘ fun φ ↦ φ.coeff χ) a β) =
        (modulatedSchwartzCoeffCLM χ).comp (modulatedExpWeightCLM I β) := funext fun φ ↦ by
      simp [modulatedSchwartzCoeffCLM_apply]
    exact hEq ▸ ((modulatedSchwartzCoeffCLM χ).comp (modulatedExpWeightCLM I β)).continuous

@[simp]
theorem modulatedExpCoeffCLM_apply (I : Set ℝ) (χ : PontryaginDual (normOneSubgroup G))
    (φ : ModulatedExpSchwartz G I) :
    modulatedExpCoeffCLM I χ φ = φ.coeff χ := by rfl

end FinalTopology

/-! ### Canonical global inclusions and faithful harmonic evaluation on `G` -/

section InclusionsAndEvaluation

variable {G}

private def modulatedExpInclLM {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) :
    ModulatedExpSchwartz G I₂ →ₗ[ℂ] ModulatedExpSchwartz G I₁ where
  toFun φ :=
    ⟨fun χ ↦ expSchwartzIncl h (φ.coeff χ), by
      obtain ⟨F, hsupp, hdec⟩ := φ.exists_step
      refine ⟨F, fun χ hχ ↦ by simp [hsupp χ hχ], fun N p ↦ ?_⟩
      rcases p with ⟨β, k, m⟩
      obtain ⟨M, hM⟩ := hdec N (⟨β.1, h β.2⟩, k, m)
      refine ⟨M, ?_⟩
      rintro _ ⟨χ, rfl⟩
      simpa [expSchwartzSeminorm_apply] using hM ⟨χ, rfl⟩⟩
  map_add' _ _ := ModulatedExpSchwartz.ext <| funext fun _ ↦ map_add _ _ _
  map_smul' c φ := ModulatedExpSchwartz.ext <| funext fun χ ↦ by
    change expSchwartzIncl h (c • φ.coeff χ) = c • expSchwartzIncl h (φ.coeff χ)
    exact map_smul (expSchwartzIncl h) c (φ.coeff χ)

/-- Canonical continuous linear inclusion
`ModulatedExpSchwartz G I₂ →L[ℂ] ModulatedExpSchwartz G I₁` for `I₁ ⊆ I₂`. -/
def modulatedExpIncl {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) :
    ModulatedExpSchwartz G I₂ →L[ℂ] ModulatedExpSchwartz G I₁ where
  toLinearMap := modulatedExpInclLM h
  cont := by
    rw [(isInducing_modulatedExpWeightEmbedLM I₁).continuous_iff]
    refine continuous_pi fun β ↦ ?_
    have hEq : (fun a : ModulatedExpSchwartz G I₂ ↦
        (modulatedExpWeightEmbedLM I₁ ∘ (modulatedExpInclLM h).toFun) a β) =
        modulatedExpWeightCLM I₂ ⟨β.1, h β.2⟩ := funext fun φ ↦ by
      refine ModulatedSchwartz.ext <| funext fun χ ↦ ?_
      change expSchwartzWeight (expSchwartzIncl h (φ.coeff χ)) β =
        expSchwartzWeight (φ.coeff χ) ⟨β.1, h β.2⟩
      exact expSchwartzWeight_expSchwartzIncl h (φ.coeff χ) β
    exact hEq ▸ (modulatedExpWeightCLM I₂ ⟨β.1, h β.2⟩).continuous

@[simp]
theorem modulatedExpIncl_coeff {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) (φ : ModulatedExpSchwartz G I₂)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpIncl h φ).coeff χ = expSchwartzIncl h (φ.coeff χ) := by rfl

/-- `modulatedExpIncl` is injective. -/
theorem modulatedExpIncl_injective {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) :
    Function.Injective (modulatedExpIncl (G := G) h) := fun _ _ hEq ↦
  ModulatedExpSchwartz.ext <| funext fun χ ↦
    expSchwartzIncl_injective h <| by
      simpa only [modulatedExpIncl_coeff] using
        congrArg (fun f : ModulatedExpSchwartz G I₁ ↦ f.coeff χ) hEq

/-- Canonical inclusion `S_E(G) →L[ℂ] S_I(G)`. -/
def modulatedEntireToExp (I : Set ℝ) :
    ModulatedEntireSchwartz G →L[ℂ] ModulatedExpSchwartz G I :=
  modulatedExpIncl (Set.subset_univ I)

@[simp]
theorem modulatedEntireToExp_coeff (I : Set ℝ) (φ : ModulatedEntireSchwartz G)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedEntireToExp I φ).coeff χ = expSchwartzIncl (Set.subset_univ I) (φ.coeff χ) :=
  modulatedExpIncl_coeff (Set.subset_univ I) φ χ

/-- Canonical continuous linear forgetful inclusion `S_I(G) →L[ℂ] S(G)` when `0 ∈ I`. -/
def modulatedExpToSchwartz (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) :
    ModulatedExpSchwartz G I →L[ℂ] ModulatedSchwartz G :=
  modulatedExpWeightCLM I ⟨0, h0⟩

@[simp]
theorem modulatedExpToSchwartz_coeff (I : Set ℝ) (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz G I) (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpToSchwartz I h0 φ).coeff χ = expSchwartzToSchwartz I h0 (φ.coeff χ) := by
  refine SchwartzMap.ext fun u ↦ ?_
  rw [modulatedExpToSchwartz, modulatedExpWeightCLM_coeff, expSchwartzWeight_zero_apply,
    expSchwartzToSchwartz_apply]

/-- `modulatedExpToSchwartz` is injective. -/
theorem modulatedExpToSchwartz_injective (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) :
    Function.Injective (modulatedExpToSchwartz (G := G) I h0) := fun _ _ hEq ↦
  ModulatedExpSchwartz.ext <| funext fun χ ↦
    expSchwartzToSchwartz_injective I h0 <| by
      simpa only [modulatedExpToSchwartz_coeff] using
        congrArg (fun f : ModulatedSchwartz G ↦ f.coeff χ) hEq

/-- Canonical continuous linear inclusion `S_E(G) →L[ℂ] S(G)`. -/
def modulatedEntireToSchwartz : ModulatedEntireSchwartz G →L[ℂ] ModulatedSchwartz G :=
  modulatedExpToSchwartz Set.univ (Set.mem_univ 0)

@[simp]
theorem modulatedEntireToSchwartz_coeff (φ : ModulatedEntireSchwartz G)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedEntireToSchwartz φ).coeff χ =
      expSchwartzToSchwartz Set.univ (Set.mem_univ 0) (φ.coeff χ) :=
  modulatedExpToSchwartz_coeff Set.univ (Set.mem_univ 0) φ χ

/-- Factorization `S_E(G) → S_I(G) → S(G)` equals `S_E(G) → S(G)` when `0 ∈ I`. -/
theorem modulatedExpToSchwartz_comp_entireToExp (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) :
    (modulatedExpToSchwartz (G := G) I h0).comp (modulatedEntireToExp I) =
      modulatedEntireToSchwartz := by
  ext φ χ u
  simp [modulatedEntireToExp, modulatedEntireToSchwartz]

/-- Harmonic evaluation `φ ↦ (g ↦ ∑' χ, φ.coeff χ (logMod g) * χ(unitPart g))` of an element of
`ModulatedSchwartz G` as a genuine continuous function `G → ℂ`. -/
def modulatedSchwartzEval (φ : ModulatedSchwartz G) (g : G) : ℂ :=
  ∑' χ : PontryaginDual (normOneSubgroup G), φ.coeff χ (logMod g) * (χ (unitPart g) : ℂ)

/-- Harmonic evaluation of `φ : ModulatedExpSchwartz G I` as a genuine function `G → ℂ`. -/
def modulatedExpEval {I : Set ℝ} (φ : ModulatedExpSchwartz G I) (g : G) : ℂ :=
  ∑' χ : PontryaginDual (normOneSubgroup G), φ.coeff χ (logMod g) * (χ (unitPart g) : ℂ)

/-- Definitional expansion of `modulatedExpEval`. -/
theorem modulatedExpEval_def {I : Set ℝ} (φ : ModulatedExpSchwartz G I) (g : G) :
    modulatedExpEval φ g =
      ∑' χ : PontryaginDual (normOneSubgroup G), φ.coeff χ (logMod g) * (χ (unitPart g) : ℂ) := by
  rfl

/-- Definitional expansion of `modulatedSchwartzEval`. -/
theorem modulatedSchwartzEval_def (φ : ModulatedSchwartz G) (g : G) :
    modulatedSchwartzEval φ g =
      ∑' χ : PontryaginDual (normOneSubgroup G), φ.coeff χ (logMod g) * (χ (unitPart g) : ℂ) := by
  rfl

/-- When `0 ∈ I`, `modulatedExpEval φ` agrees with
`modulatedSchwartzEval (modulatedExpToSchwartz I h0 φ)`. -/
theorem modulatedExpEval_eq_modulatedSchwartzEval {I : Set ℝ} (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz G I) (g : G) :
    modulatedExpEval φ g = modulatedSchwartzEval (modulatedExpToSchwartz I h0 φ) g := by
  simp only [modulatedExpEval_def, modulatedSchwartzEval_def, modulatedExpToSchwartz_coeff,
    expSchwartzToSchwartz_apply]

/-- Harmonic evaluation on `schwartzStepInclLM F ψ` agrees with `schwartzStepEval ψ`. -/
theorem modulatedSchwartzEval_stepIncl (F : Finset (PontryaginDual (normOneSubgroup G)))
    (ψ : ModulatedSchwartzStep G F) (g : G) :
    modulatedSchwartzEval (schwartzStepInclLM F ψ) g = schwartzStepEval ψ g := by
  classical
  rw [modulatedSchwartzEval_def, schwartzStepEval_def]
  let f : PontryaginDual (normOneSubgroup G) → ℂ :=
    fun χ ↦ (schwartzStepInclLM F ψ).coeff χ (logMod g) * (χ (unitPart g) : ℂ)
  have htsum : (∑' χ : DualFinSubgroup G F, f χ.1) = ∑' χ, f χ := by
    refine Subtype.val_injective.tsum_eq fun χ hχ ↦ ?_
    by_contra hnot_mem
    have hnot : χ ∉ DualFinSubgroup G F := fun hm ↦ hnot_mem ⟨⟨χ, hm⟩, rfl⟩
    have hf0 : f χ = 0 := by simp [f, hnot]
    exact hχ hf0
  change ∑' χ, f χ = _
  rw [← htsum]
  refine tsum_congr fun χ ↦ ?_
  simp [f, χ.2]

/-- Harmonic evaluation on `expStepInclLM I F ψ` agrees with `expStepEval ψ`. -/
theorem modulatedExpEval_stepIncl (I : Set ℝ) (F : Finset (PontryaginDual (normOneSubgroup G)))
    (ψ : ModulatedExpStep G I F) (g : G) :
    modulatedExpEval (expStepInclLM I F ψ) g = expStepEval ψ g := by
  classical
  rw [modulatedExpEval_def, expStepEval_def]
  let f : PontryaginDual (normOneSubgroup G) → ℂ :=
    fun χ ↦ (expStepInclLM I F ψ).coeff χ (logMod g) * (χ (unitPart g) : ℂ)
  have htsum : (∑' χ : DualFinSubgroup G F, f χ.1) = ∑' χ, f χ := by
    refine Subtype.val_injective.tsum_eq fun χ hχ ↦ ?_
    by_contra hnot_mem
    have hnot : χ ∉ DualFinSubgroup G F := fun hm ↦ hnot_mem ⟨⟨χ, hm⟩, rfl⟩
    have hf0 : f χ = 0 := by simp [f, hnot]
    exact hχ hf0
  change ∑' χ, f χ = _
  rw [← htsum]
  refine tsum_congr fun χ ↦ ?_
  simp [f, χ.2]

/-- Every element of `ModulatedSchwartz G` evaluates to a continuous function `G → ℂ`. -/
theorem continuous_modulatedSchwartzEval (φ : ModulatedSchwartz G) :
    Continuous (modulatedSchwartzEval φ) := by
  obtain ⟨F, ψ, rfl⟩ := exists_schwartzStepInclLM_eq φ
  have hEq : modulatedSchwartzEval (schwartzStepInclLM F ψ) = schwartzStepEval ψ :=
    funext (modulatedSchwartzEval_stepIncl F ψ)
  rw [hEq]
  exact continuous_schwartzStepEval ψ

/-- Every element of `ModulatedExpSchwartz G I` evaluates to a continuous function `G → ℂ`
whenever `I.Nonempty`. -/
theorem continuous_modulatedExpEval {I : Set ℝ} (hI_ne : I.Nonempty)
    (φ : ModulatedExpSchwartz G I) :
    Continuous (modulatedExpEval φ) := by
  obtain ⟨F, ψ, rfl⟩ := exists_expStepInclLM_eq φ
  have hEq : modulatedExpEval (expStepInclLM I F ψ) = expStepEval ψ :=
    funext (modulatedExpEval_stepIncl I F ψ)
  rw [hEq]
  exact continuous_expStepEval hI_ne ψ

/-- Harmonic evaluation `modulatedSchwartzEval : ModulatedSchwartz G → (G → ℂ)` is injective. -/
theorem modulatedSchwartzEval_injective :
    Function.Injective (modulatedSchwartzEval (G := G)) := by
  classical
  intro φ₁ φ₂ hEq
  obtain ⟨F₁, ψ₁, rfl⟩ := exists_schwartzStepInclLM_eq φ₁
  obtain ⟨F₂, ψ₂, rfl⟩ := exists_schwartzStepInclLM_eq φ₂
  let F : Finset (PontryaginDual (normOneSubgroup G)) := F₁ ∪ F₂
  have hF1 : F₁ ⊆ F := Finset.subset_union_left
  have hF2 : F₂ ⊆ F := Finset.subset_union_right
  have h1 : schwartzStepInclLM F₁ ψ₁ =
      schwartzStepInclLM F (schwartzStepMonoF hF1 ψ₁) := by
    refine ModulatedSchwartz.ext <| funext fun χ ↦ ?_
    rw [schwartzStepInclLM_coeff, schwartzStepInclLM_coeff]
    by_cases hχ : χ ∈ DualFinSubgroup G F
    · simp only [hχ, ↓reduceDIte, schwartzStepMonoF_apply]
    · have hnot1 : χ ∉ DualFinSubgroup G F₁ := fun hm ↦ hχ (Subgroup.closure_mono hF1 hm)
      simp [hχ, hnot1]
  have h2 : schwartzStepInclLM F₂ ψ₂ =
      schwartzStepInclLM F (schwartzStepMonoF hF2 ψ₂) := by
    refine ModulatedSchwartz.ext <| funext fun χ ↦ ?_
    rw [schwartzStepInclLM_coeff, schwartzStepInclLM_coeff]
    by_cases hχ : χ ∈ DualFinSubgroup G F
    · simp only [hχ, ↓reduceDIte, schwartzStepMonoF_apply]
    · have hnot2 : χ ∉ DualFinSubgroup G F₂ := fun hm ↦ hχ (Subgroup.closure_mono hF2 hm)
      simp [hχ, hnot2]
  rw [h1, h2]
  have heval : schwartzStepEval (schwartzStepMonoF hF1 ψ₁) =
      schwartzStepEval (schwartzStepMonoF hF2 ψ₂) := by
    funext g
    rw [← modulatedSchwartzEval_stepIncl, ← modulatedSchwartzEval_stepIncl, ← h1, ← h2]
    exact congrFun hEq g
  exact congrArg (schwartzStepInclLM F) (schwartzStepEval_injective F heval)

/-- Harmonic evaluation `modulatedExpEval : ModulatedExpSchwartz G I → (G → ℂ)` is injective
whenever `I.Nonempty`. -/
theorem modulatedExpEval_injective {I : Set ℝ} (hI_ne : I.Nonempty) :
    Function.Injective (modulatedExpEval (G := G) (I := I)) := by
  classical
  intro φ₁ φ₂ hEq
  obtain ⟨F₁, ψ₁, rfl⟩ := exists_expStepInclLM_eq φ₁
  obtain ⟨F₂, ψ₂, rfl⟩ := exists_expStepInclLM_eq φ₂
  let F : Finset (PontryaginDual (normOneSubgroup G)) := F₁ ∪ F₂
  have hF1 : F₁ ⊆ F := Finset.subset_union_left
  have hF2 : F₂ ⊆ F := Finset.subset_union_right
  have h1 : expStepInclLM I F₁ ψ₁ =
      expStepInclLM I F (expStepMonoF I hF1 ψ₁) := by
    refine ModulatedExpSchwartz.ext <| funext fun χ ↦ ?_
    rw [expStepInclLM_coeff, expStepInclLM_coeff]
    by_cases hχ : χ ∈ DualFinSubgroup G F
    · simp only [hχ, ↓reduceDIte, expStepMonoF_apply]
    · have hnot1 : χ ∉ DualFinSubgroup G F₁ := fun hm ↦ hχ (Subgroup.closure_mono hF1 hm)
      simp [hχ, hnot1]
  have h2 : expStepInclLM I F₂ ψ₂ =
      expStepInclLM I F (expStepMonoF I hF2 ψ₂) := by
    refine ModulatedExpSchwartz.ext <| funext fun χ ↦ ?_
    rw [expStepInclLM_coeff, expStepInclLM_coeff]
    by_cases hχ : χ ∈ DualFinSubgroup G F
    · simp only [hχ, ↓reduceDIte, expStepMonoF_apply]
    · have hnot2 : χ ∉ DualFinSubgroup G F₂ := fun hm ↦ hχ (Subgroup.closure_mono hF2 hm)
      simp [hχ, hnot2]
  rw [h1, h2]
  have heval : expStepEval (expStepMonoF I hF1 ψ₁) =
      expStepEval (expStepMonoF I hF2 ψ₂) := by
    funext g
    rw [← modulatedExpEval_stepIncl, ← modulatedExpEval_stepIncl, ← h1, ← h2]
    exact congrFun hEq g
  exact congrArg (expStepInclLM I F) (expStepEval_injective hI_ne F heval)

/-- Fourier coefficient extraction via `compactHaarIntegral (normOneSubgroup G)` recovers
`φ.coeff χ u` from `modulatedSchwartzEval φ`. -/
theorem compactHaarIntegral_modulatedSchwartzEval (φ : ModulatedSchwartz G)
    (χ : PontryaginDual (normOneSubgroup G)) (u : ℝ) :
    compactHaarIntegral (normOneSubgroup G)
      ⟨fun h ↦ star (χ h : ℂ) * modulatedSchwartzEval φ ((h : G) * sectionExp G u),
        (continuous_star.comp (continuous_subtype_val.comp χ.continuous)).mul
          ((continuous_modulatedSchwartzEval φ).comp
            (continuous_subtype_val.mul continuous_const))⟩ =
      φ.coeff χ u := by
  classical
  obtain ⟨F, ψ, rfl⟩ := exists_schwartzStepInclLM_eq φ
  have hfn : (⟨fun h ↦ star (χ h : ℂ) *
        modulatedSchwartzEval (schwartzStepInclLM F ψ) ((h : G) * sectionExp G u),
      (continuous_star.comp (continuous_subtype_val.comp χ.continuous)).mul
        ((continuous_modulatedSchwartzEval (schwartzStepInclLM F ψ)).comp
          (continuous_subtype_val.mul continuous_const))⟩ : C(normOneSubgroup G, ℂ)) =
      ⟨fun h ↦ star (χ h : ℂ) * schwartzStepEval ψ ((h : G) * sectionExp G u),
        (continuous_star.comp (continuous_subtype_val.comp χ.continuous)).mul
          ((continuous_schwartzStepEval ψ).comp
            (continuous_subtype_val.mul continuous_const))⟩ :=
    ContinuousMap.ext fun h ↦
      congrArg (fun z : ℂ ↦ star (χ h : ℂ) * z)
        (modulatedSchwartzEval_stepIncl F ψ ((h : G) * sectionExp G u))
  rw [hfn, compactHaarIntegral_schwartzStepEval, schwartzStepInclLM_coeff]
  by_cases hχ : χ ∈ DualFinSubgroup G F <;> simp [hχ]

end InclusionsAndEvaluation

end ModulatedBruhat
