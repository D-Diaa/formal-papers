module

public import TauCeti.NumberTheory.LocalField.Different.Hilbert
public import TauCeti.NumberTheory.LocalField.Discriminant.Basic
public import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient
public import TauCeti.NumberTheory.LocalField.LowerIndex
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Induction.Brauer.Induction

import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Maschke

/-!
# Non-Abelian Artin and Swan Character Functions and Rational Conductors

This module formalizes the non-abelian Artin and Swan character functions `a_{L/K}` and `sw_{L/K}`
of a finite Galois extension `L/K` of nonarchimedean local fields, the cutoff-free rational Artin
and Swan conductor sums `artinConductorRat` and `swanConductorRat` on finite-dimensional Galois
representations, their class-function and character inner-product identities, base-change
invariance, additivity on biproducts and short exact sequences, unramified and tamely ramified
criteria, and inflation invariance along normal intermediate fields.

These rational invariants serve as the foundation for
`PaperLib.NumberTheory.LocalField.ArtinConductor`, which establishes Artin–Brauer integrality,
extracts the canonical `ℕ`-valued `artinConductor` and `swanConductor`, and proves the non-abelian
conductor–discriminant formula.

## Main declarations

- `TauCeti.LocalFieldsRamification.artinCharFun`, `TauCeti.LocalFieldsRamification.swanCharFun`:
  integer-valued Artin and Swan class functions on `Gal(L/K)`.
- `TauCeti.LocalFieldsRamification.inertiaAugCharFun`,
  `TauCeti.LocalFieldsRamification.fullArtinCharFun`: augmentation character of `G_0(L/K)` extended
  by zero and full-group Artin class function `f(L/K) · a_{L/K}`.
- `TauCeti.LocalFieldsRamification.artinConductorRat`,
  `TauCeti.LocalFieldsRamification.swanConductorRat`: cutoff-free rational ramification-defect sums.
- `TauCeti.LocalFieldsRamification.cast_artinConductorRat_eq_inv_card_mul_sum`,
  `TauCeti.LocalFieldsRamification.cast_swanConductorRat_eq_inv_card_mul_sum`: character
  inner-product identities over `G_0(L/K)`.
- `TauCeti.LocalFieldsRamification.artinConductorRat_add_of_shortExact`,
  `TauCeti.LocalFieldsRamification.swanConductorRat_add_of_shortExact`: additivity on short exact
  sequences in `FDRep k Gal(L/K)`.
- `TauCeti.LocalFieldsRamification.artinConductorRat_eq_zero_iff`,
  `TauCeti.LocalFieldsRamification.swanConductorRat_eq_zero_iff`: unramified and tame criteria.
- `TauCeti.LocalFieldsRamification.artinConductorRat_actionRes_restrictNormalHom`,
  `TauCeti.LocalFieldsRamification.swanConductorRat_actionRes_restrictNormalHom`: inflation
  invariance along normal intermediate fields.
-/

public section
noncomputable section

open ValuativeRel CategoryTheory

namespace TauCeti.LocalFieldsRamification

/-! ### Artin and Swan character functions -/

section CharacterFunctions
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- The **Artin character function** `a_{L/K} : Gal(L/K) → ℤ`: `d(L/K)` at `1` and `-i_{L/K}(σ)`
away from `1`, where `i_{L/K}(σ)` is Serre's lower ramification index
(`TauCeti.IsLocalRing.lowerIndex`). -/
def artinCharFun (σ : L ≃ₐ[K] L) : ℤ := by
  classical exact if σ = 1 then (differentExponent K L : ℤ)
    else -((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : ℤ)

/-- Defining formula for `TauCeti.LocalFieldsRamification.artinCharFun`. -/
theorem artinCharFun_def (σ : L ≃ₐ[K] L) : artinCharFun K L σ =
    by classical exact if σ = 1 then (differentExponent K L : ℤ)
      else -((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : ℤ) := (rfl)

/-- At `1`, the Artin character function equals `d(L/K)`. -/
@[simp, grind =] theorem artinCharFun_one : artinCharFun K L 1 = (differentExponent K L : ℤ) := by
  rw [artinCharFun_def]; simp

variable {K L} in
/-- For `σ ≠ 1`, the Artin character function equals `-i_{L/K}(σ)`. -/
@[simp, grind =] theorem artinCharFun_of_ne_one {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    artinCharFun K L σ = -((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : ℤ) := by
  rw [artinCharFun_def]; simp [hσ]

variable {K L} in
/-- Outside `G_0(L/K)`, the Artin character function vanishes. -/
@[simp, grind =] theorem artinCharFun_of_notMem
    {σ : L ≃ₐ[K] L} (hσ : σ ∉ lowerRamificationGroup K L 0) : artinCharFun K L σ = 0 := by
  have hne : σ ≠ 1 := fun h1 ↦ hσ (h1 ▸ one_mem _)
  have htop : TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ ≠ ⊤ :=
    TauCeti.IsLocalRing.lowerIndex_eq_top_iff.not.2 hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  rw [artinCharFun_of_ne_one hne, ← hn, ENat.toNat_natCast]
  rw [mem_lowerRamificationGroup_iff_le_lowerIndex, ← hn] at hσ
  have hn0 : n = 0 := by norm_cast at hσ; omega
  simp [hn0]

/-- The **Swan character function** `sw_{L/K} : Gal(L/K) → ℤ`: `d(L/K) - (e(L/K) - 1)` at `1`,
`1 - i_{L/K}(σ)` on `G_0(L/K) \ {1}`, and `0` outside `G_0(L/K)`. -/
def swanCharFun (σ : L ≃ₐ[K] L) : ℤ := by
  classical exact if σ = 1 then (differentExponent K L : ℤ) - ((ramificationIndex K L : ℤ) - 1)
    else if σ ∈ lowerRamificationGroup K L 0 then
      1 - ((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : ℤ) else 0

/-- Defining formula for `TauCeti.LocalFieldsRamification.swanCharFun`. -/
theorem swanCharFun_def (σ : L ≃ₐ[K] L) : swanCharFun K L σ =
    by classical exact if σ = 1 then (differentExponent K L : ℤ) - ((ramificationIndex K L : ℤ) - 1)
      else if σ ∈ lowerRamificationGroup K L 0 then
        1 - ((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : ℤ) else 0 := (rfl)

/-- At `1`, the Swan character function equals `d(L/K) - (e(L/K) - 1)`. -/
@[simp, grind =] theorem swanCharFun_one :
    swanCharFun K L 1 = (differentExponent K L : ℤ) - ((ramificationIndex K L : ℤ) - 1) := by
  rw [swanCharFun_def]; simp

variable {K L} in
/-- On `G_0(L/K) \ {1}`, the Swan character function equals `1 - i_{L/K}(σ)`. -/
@[simp, grind =] theorem swanCharFun_of_mem_of_ne_one {σ : L ≃ₐ[K] L}
    (hmem : σ ∈ lowerRamificationGroup K L 0) (hσ : σ ≠ 1) :
    swanCharFun K L σ = 1 - ((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : ℤ) := by
  rw [swanCharFun_def]; simp [hσ, hmem]

variable {K L} in
/-- Outside `G_0(L/K)`, the Swan character function vanishes. -/
@[simp, grind =] theorem swanCharFun_of_notMem
    {σ : L ≃ₐ[K] L} (hσ : σ ∉ lowerRamificationGroup K L 0) : swanCharFun K L σ = 0 := by
  rw [swanCharFun_def]; simp [show σ ≠ 1 from fun h1 ↦ hσ (h1 ▸ one_mem _), hσ]

/-- The **augmentation character** `u_{G_0} : Gal(L/K) → ℤ` of the regular representation of
`G_0(L/K)` extended by zero outside `G_0(L/K)`. -/
def inertiaAugCharFun (σ : L ≃ₐ[K] L) : ℤ := by
  classical exact if σ = 1 then (Nat.card (lowerRamificationGroup K L 0) : ℤ) - 1
    else if σ ∈ lowerRamificationGroup K L 0 then -1 else 0

/-- Defining formula for `TauCeti.LocalFieldsRamification.inertiaAugCharFun`. -/
theorem inertiaAugCharFun_def (σ : L ≃ₐ[K] L) : inertiaAugCharFun K L σ =
    by classical exact if σ = 1 then (Nat.card (lowerRamificationGroup K L 0) : ℤ) - 1
      else if σ ∈ lowerRamificationGroup K L 0 then -1 else 0 := (rfl)

/-- At `1`, `inertiaAugCharFun` equals `#G_0(L/K) - 1`. -/
@[simp, grind =] theorem inertiaAugCharFun_one :
    inertiaAugCharFun K L 1 = (Nat.card (lowerRamificationGroup K L 0) : ℤ) - 1 := by
  rw [inertiaAugCharFun_def]; simp

variable {K L} in
/-- On `G_0(L/K) \ {1}`, `inertiaAugCharFun` takes the value `-1`. -/
@[simp, grind =] theorem inertiaAugCharFun_of_mem_of_ne_one {σ : L ≃ₐ[K] L}
    (hmem : σ ∈ lowerRamificationGroup K L 0) (hσ : σ ≠ 1) : inertiaAugCharFun K L σ = -1 := by
  rw [inertiaAugCharFun_def]; simp [hσ, hmem]

variable {K L} in
/-- Outside `G_0(L/K)`, `inertiaAugCharFun` vanishes. -/
@[simp, grind =] theorem inertiaAugCharFun_of_notMem
    {σ : L ≃ₐ[K] L} (hσ : σ ∉ lowerRamificationGroup K L 0) : inertiaAugCharFun K L σ = 0 := by
  rw [inertiaAugCharFun_def]; simp [show σ ≠ 1 from fun h1 ↦ hσ (h1 ▸ one_mem _), hσ]

/-- Inversion invariance of `artinCharFun`. -/
@[simp, grind =] theorem artinCharFun_inv (σ : L ≃ₐ[K] L) :
    artinCharFun K L σ⁻¹ = artinCharFun K L σ := by
  by_cases hσ : σ = 1
  · subst hσ; simp
  · rw [artinCharFun_of_ne_one (inv_ne_one.mpr hσ), artinCharFun_of_ne_one hσ,
      TauCeti.IsLocalRing.lowerIndex_inv]

/-- Inversion invariance of `swanCharFun`. -/
@[simp, grind =] theorem swanCharFun_inv (σ : L ≃ₐ[K] L) :
    swanCharFun K L σ⁻¹ = swanCharFun K L σ := by
  by_cases hσ : σ = 1
  · subst hσ; simp
  · by_cases hmem : σ ∈ lowerRamificationGroup K L 0
    · rw [swanCharFun_of_mem_of_ne_one (inv_mem hmem) (inv_ne_one.mpr hσ),
        swanCharFun_of_mem_of_ne_one hmem hσ, TauCeti.IsLocalRing.lowerIndex_inv]
    · rw [swanCharFun_of_notMem (fun h ↦ hmem (inv_inv σ ▸ inv_mem h)), swanCharFun_of_notMem hmem]

/-- Conjugation invariance of `artinCharFun`. -/
@[simp, grind =] theorem artinCharFun_conj (τ σ : L ≃ₐ[K] L) :
    artinCharFun K L (τ * σ * τ⁻¹) = artinCharFun K L σ := by
  by_cases hσ : σ = 1
  · subst hσ; simp
  · have hconj : τ * σ * τ⁻¹ ≠ 1 := fun h ↦ hσ (by calc σ = τ⁻¹ * (τ * σ * τ⁻¹) * τ := by group
      _ = 1 := by rw [h]; group)
    rw [artinCharFun_of_ne_one hconj, artinCharFun_of_ne_one hσ,
      TauCeti.IsLocalRing.lowerIndex_conj]

/-- Conjugation invariance of `swanCharFun`. -/
@[simp, grind =] theorem swanCharFun_conj (τ σ : L ≃ₐ[K] L) :
    swanCharFun K L (τ * σ * τ⁻¹) = swanCharFun K L σ := by
  by_cases hσ : σ = 1
  · subst hσ; simp
  · have hconj : τ * σ * τ⁻¹ ≠ 1 := fun h ↦ hσ (by calc σ = τ⁻¹ * (τ * σ * τ⁻¹) * τ := by group
      _ = 1 := by rw [h]; group)
    by_cases hmem : σ ∈ lowerRamificationGroup K L 0
    · rw [swanCharFun_of_mem_of_ne_one
          ((inferInstance : (lowerRamificationGroup K L 0).Normal).conj_mem σ hmem τ) hconj,
        swanCharFun_of_mem_of_ne_one hmem hσ, TauCeti.IsLocalRing.lowerIndex_conj]
    · have hmem' : τ * σ * τ⁻¹ ∉ lowerRamificationGroup K L 0 := fun h ↦ hmem <| by
        have hc := (inferInstance : (lowerRamificationGroup K L 0).Normal).conj_mem _ h τ⁻¹
        exact (show τ⁻¹ * (τ * σ * τ⁻¹) * τ⁻¹⁻¹ = σ by group) ▸ hc
      rw [swanCharFun_of_notMem hmem', swanCharFun_of_notMem hmem]

private lemma sum_gal_eq_sum_inertia {M : Type*} [AddCommMonoid M] [Fintype (L ≃ₐ[K] L)]
    [Fintype (lowerRamificationGroup K L 0)] (f : (L ≃ₐ[K] L) → M)
    (hf : ∀ σ ∉ lowerRamificationGroup K L 0, f σ = 0) :
    ∑ σ : L ≃ₐ[K] L, f σ = ∑ σ : lowerRamificationGroup K L 0, f σ := by
  classical
  convert Finset.sum_congr_set (lowerRamificationGroup K L 0 : Set (L ≃ₐ[K] L))
    f (fun σ : lowerRamificationGroup K L 0 ↦ f σ) (fun _ _ ↦ rfl) hf

/-- Zero-sum property of `inertiaAugCharFun` over `Gal(L/K)`. -/
@[simp] theorem finsum_inertiaAugCharFun : ∑ᶠ σ : L ≃ₐ[K] L, inertiaAugCharFun K L σ = 0 := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  let _ : Fintype (lowerRamificationGroup K L 0) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, sum_gal_eq_sum_inertia K L _ (fun _ ↦ inertiaAugCharFun_of_notMem),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : lowerRamificationGroup K L 0)),
    Subgroup.coe_one, inertiaAugCharFun_one,
    Finset.sum_congr rfl (fun σ hσ ↦ inertiaAugCharFun_of_mem_of_ne_one σ.2
      (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hσ))),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  have hpos : 1 ≤ Nat.card (lowerRamificationGroup K L 0) := Nat.card_pos
  simp only [smul_neg, nsmul_one]; omega

/-- The **full-group Artin character function** `A_{L/K} : Gal(L/K) → ℤ`, defined as
`f(L/K) · a_{L/K}`, so that normalized pairing over all of `Gal(L/K)` equals the Artin conductor. -/
def fullArtinCharFun (σ : L ≃ₐ[K] L) : ℤ := (inertiaDegree K L : ℤ) * artinCharFun K L σ

/-- Defining formula for `TauCeti.LocalFieldsRamification.fullArtinCharFun`. -/
theorem fullArtinCharFun_def (σ : L ≃ₐ[K] L) :
    fullArtinCharFun K L σ = (inertiaDegree K L : ℤ) * artinCharFun K L σ := (rfl)

variable {K L} in
/-- For `σ ≠ 1`, `fullArtinCharFun K L σ = -f(L/K) · i_{L/K}(σ)`. -/
@[simp, grind =] theorem fullArtinCharFun_of_ne_one {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    fullArtinCharFun K L σ = -(inertiaDegree K L : ℤ) *
      ((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : ℤ) := by
  rw [fullArtinCharFun_def, artinCharFun_of_ne_one hσ]; ring

/-- `fullArtinCharFun` cast to any ring `R` belongs to `ClassFunction R Gal(L/K)`. -/
theorem fullArtinCharFun_mem_classFunction (R : Type*) [Ring R] :
    (fun σ : L ≃ₐ[K] L ↦ (fullArtinCharFun K L σ : R)) ∈ ClassFunction R (L ≃ₐ[K] L) :=
  ClassFunction.mem_iff.mpr fun σ τ ↦ congrArg Int.cast (by
    rw [fullArtinCharFun_def, fullArtinCharFun_def, artinCharFun_conj])

section GaloisCharacterFunctions
variable [IsGalois K L]

/-- At `1`, `fullArtinCharFun` equals the local discriminant exponent `δ(L/K)`. -/
@[simp, grind =] theorem fullArtinCharFun_one :
    fullArtinCharFun K L 1 = (discriminantExponent K L : ℤ) := by
  rw [fullArtinCharFun_def, artinCharFun_one,
    discriminantExponent_eq_inertiaDegree_mul_differentExponent]; push_cast; rfl

/-- Decomposition `a_{L/K} = sw_{L/K} + u_{G_0}` on `Gal(L/K)`. -/
theorem artinCharFun_eq_swanCharFun_add_inertiaAugCharFun (σ : L ≃ₐ[K] L) :
    artinCharFun K L σ = swanCharFun K L σ + inertiaAugCharFun K L σ := by
  by_cases hσ : σ = 1
  · subst hσ; rw [artinCharFun_one, swanCharFun_one, inertiaAugCharFun_one,
      natCard_lowerRamificationGroup_zero]; ring
  · by_cases hmem : σ ∈ lowerRamificationGroup K L 0
    · rw [artinCharFun_of_ne_one hσ, swanCharFun_of_mem_of_ne_one hmem hσ,
        inertiaAugCharFun_of_mem_of_ne_one hmem hσ]; ring
    · rw [artinCharFun_of_notMem hmem, swanCharFun_of_notMem hmem,
        inertiaAugCharFun_of_notMem hmem, add_zero]

/-- Hilbert sum formula `a_{L/K}(1) = ∑_{i < N} (#G_i - 1)` when `G_N = ⊥`. -/
theorem artinCharFun_one_eq_sum_range {N : ℕ} (hN : lowerRamificationGroup K L N = ⊥) :
    artinCharFun K L 1 =
      ∑ i ∈ Finset.range N, ((Nat.card (lowerRamificationGroup K L i) : ℤ) - 1) := by
  rw [artinCharFun_one, differentExponent_eq_sum_range_lowerRamificationGroup K L hN, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 1 ≤ Nat.card (lowerRamificationGroup K L i) := Nat.card_pos; omega

/-- Wild Hilbert sum formula `sw_{L/K}(1) = ∑_{i < N} (#G_{i+1} - 1)` when `G_{N+1} = ⊥`. -/
theorem swanCharFun_one_eq_sum_range {N : ℕ}
    (hN : lowerRamificationGroup K L (N + 1 : ℕ) = ⊥) : swanCharFun K L 1 =
      ∑ i ∈ Finset.range N, ((Nat.card (lowerRamificationGroup K L (i + 1 : ℕ)) : ℤ) - 1) := by
  rw [swanCharFun_one, differentExponent_eq_sum_range_lowerRamificationGroup K L hN,
    Finset.sum_range_succ', Nat.cast_zero, natCard_lowerRamificationGroup_zero, Nat.cast_add,
    Nat.cast_sum, Nat.cast_sub ramificationIndex_pos]
  have hcast : ∀ i ∈ Finset.range N,
      ((Nat.card (lowerRamificationGroup K L (i + 1 : ℕ)) - 1 : ℕ) : ℤ) =
        (Nat.card (lowerRamificationGroup K L (i + 1 : ℕ)) : ℤ) - 1 := fun i _ ↦ by
    have hpos : 1 ≤ Nat.card (lowerRamificationGroup K L (i + 1 : ℕ)) := Nat.card_pos; omega
  rw [Finset.sum_congr rfl hcast]; ring

/-- Sum of lower ramification indices over nontrivial automorphisms equals `d(L/K)`. -/
theorem sum_erase_one_lowerIndex_toNat [Fintype (L ≃ₐ[K] L)] [DecidableEq (L ≃ₐ[K] L)] :
    ∑ σ ∈ (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1,
      (TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat = differentExponent K L := by
  obtain ⟨x, hx⟩ := exists_integerRing_adjoin_eq_top K L
  have hdiff : (differentExponent K L : ℕ∞) = ∑ σ ∈ (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1,
      IsDiscreteValuationRing.addVal 𝒪[L] (σ • x - x) := by
    classical convert natCast_differentExponent_eq_sum_addVal_smul_sub K L hx
  apply Nat.cast_injective (R := ℕ∞); rw [hdiff, Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [TauCeti.IsLocalRing.lowerIndex_eq_addVal_of_adjoin_singleton_eq_top hx]
  refine ENat.natCast_toNat ?_
  rw [← TauCeti.IsLocalRing.lowerIndex_eq_addVal_of_adjoin_singleton_eq_top hx,
    ne_eq, TauCeti.IsLocalRing.lowerIndex_eq_top_iff]
  exact Finset.ne_of_mem_erase hσ

/-- Zero-sum property of `artinCharFun` over `Gal(L/K)` (`finsum` form). -/
@[simp] theorem finsum_artinCharFun : ∑ᶠ σ : L ≃ₐ[K] L, artinCharFun K L σ = 0 := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[K] L)),
    artinCharFun_one,
    Finset.sum_congr rfl (fun σ hσ ↦ artinCharFun_of_ne_one (Finset.ne_of_mem_erase hσ)),
    Finset.sum_neg_distrib, ← Nat.cast_sum, sum_erase_one_lowerIndex_toNat, add_neg_cancel]

/-- Zero-sum property of `artinCharFun` over `Gal(L/K)` (`Finset.univ` form). -/
@[simp] theorem sum_artinCharFun [Fintype (L ≃ₐ[K] L)] :
    ∑ σ : L ≃ₐ[K] L, artinCharFun K L σ = 0 := by
  rw [← finsum_eq_sum_of_fintype, finsum_artinCharFun]

/-- Zero-sum property of `swanCharFun` over `Gal(L/K)` (`finsum` form). -/
@[simp] theorem finsum_swanCharFun : ∑ᶠ σ : L ≃ₐ[K] L, swanCharFun K L σ = 0 := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  simp_rw [finsum_eq_sum_of_fintype, show ∀ σ : L ≃ₐ[K] L,
      swanCharFun K L σ = artinCharFun K L σ - inertiaAugCharFun K L σ from fun σ ↦
      eq_sub_of_add_eq (artinCharFun_eq_swanCharFun_add_inertiaAugCharFun K L σ).symm,
    Finset.sum_sub_distrib, ← finsum_eq_sum_of_fintype, finsum_artinCharFun,
    finsum_inertiaAugCharFun, sub_self]

/-- Zero-sum property of `swanCharFun` over `Gal(L/K)` (`Finset.univ` form). -/
@[simp] theorem sum_swanCharFun [Fintype (L ≃ₐ[K] L)] :
    ∑ σ : L ≃ₐ[K] L, swanCharFun K L σ = 0 := by
  rw [← finsum_eq_sum_of_fintype, finsum_swanCharFun]

/-- Zero-sum property of `artinCharFun` restricted to `G_0(L/K)`. -/
@[simp] theorem sum_subtype_artinCharFun [Fintype (lowerRamificationGroup K L 0)] :
    ∑ σ : lowerRamificationGroup K L 0, artinCharFun K L σ = 0 := by
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  rw [← sum_gal_eq_sum_inertia K L _ (fun _ ↦ artinCharFun_of_notMem), sum_artinCharFun]

/-- Zero-sum property of `swanCharFun` restricted to `G_0(L/K)`. -/
@[simp] theorem sum_subtype_swanCharFun [Fintype (lowerRamificationGroup K L 0)] :
    ∑ σ : lowerRamificationGroup K L 0, swanCharFun K L σ = 0 := by
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  rw [← sum_gal_eq_sum_inertia K L _ (fun _ ↦ swanCharFun_of_notMem), sum_swanCharFun]

end GaloisCharacterFunctions
end CharacterFunctions

/-! ### Rational Artin and Swan conductors, inner-product formulas, and exactness -/

section RationalConductors

/-- Criterion for `H`-invariants of `V : FDRep k G` to span all of `V`. -/
theorem invariants_res_eq_top_iff {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) (H : Subgroup G) :
    Representation.invariants (Subgroup.resFDRep H V).ρ = ⊤ ↔ ∀ σ ∈ H, V.ρ σ = 1 :=
  ⟨fun htop σ hσ ↦ DFunLike.coe_injective (funext fun v ↦
    (SetLike.ext_iff.mp htop v).mpr trivial ⟨σ, hσ⟩),
   fun h ↦ by
    ext v; simp only [Representation.mem_invariants, Submodule.mem_top, iff_true]
    exact fun ⟨σ, hσ⟩ ↦ LinearMap.congr_fun (h σ hσ) v⟩

private lemma invariants_res_eq_top_of_eq_bot {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) {H : Subgroup G} (hH : H = ⊥) :
    Representation.invariants (Subgroup.resFDRep H V).ρ = ⊤ :=
  (invariants_res_eq_top_iff V H).mpr fun σ hσ ↦ by
    rw [hH, Subgroup.mem_bot] at hσ; subst hσ; exact map_one V.ρ

/-- Base change preserves the dimension of `H`-invariants of `V : FDRep k G`. -/
theorem finrank_invariants_res_baseChange {k k' G : Type*} [Field k] [Field k']
    [Algebra k k'] [Group G] [Finite G] (V : FDRep k G) (H : Subgroup G) :
    Module.finrank k' (Representation.invariants
        (Subgroup.resFDRep H (FDRep.ofShrink (Representation.baseChange k' V.ρ))).ρ) =
      Module.finrank k (Representation.invariants (Subgroup.resFDRep H V).ρ) := by
  set e0 := FDRep.ofShrinkEquiv (Representation.baseChange k' V.ρ)
  let e1 : Representation.Equiv
      (Subgroup.resFDRep H (FDRep.ofShrink (Representation.baseChange k' V.ρ))).ρ
      (Representation.baseChange k' (Subgroup.resFDRep H V).ρ) :=
    Representation.Equiv.mk e0.toLinearEquiv fun h ↦ LinearMap.ext fun x ↦ by
      have hi := LinearMap.congr_fun (e0.isIntertwining' h.1) x
      simp only [Representation.baseChange_apply] at hi ⊢; exact hi
  have h2 := (Representation.invariantsBaseChangeEquiv (A := k')
    (Subgroup.resFDRep H V).ρ).finrank_eq
  rw [Module.finrank_baseChange] at h2; exact e1.invariantsLinearEquiv.finrank_eq.trans h2.symm

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- The rational **Artin conductor** `f_{\mathrm{Art}}(V) ∈ ℚ` of `V : FDRep k Gal(L/K)`, defined
cutoff-free via `finsum` as `∑_{i ≥ 0} (#G_i / #G_0) * (dim V - dim V^{G_i})`. -/
def artinConductorRat {k : Type*} [Field k] (V : FDRep k (L ≃ₐ[K] L)) : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (lowerRamificationGroup K L i) : ℚ) /
    (Nat.card (lowerRamificationGroup K L 0) : ℚ) *
    ((Module.finrank k V : ℚ) - (Module.finrank k (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup K L i) V).ρ) : ℚ))

/-- Defining formula for `TauCeti.LocalFieldsRamification.artinConductorRat`. -/
theorem artinConductorRat_def {k : Type*} [Field k] (V : FDRep k (L ≃ₐ[K] L)) :
    artinConductorRat K L V = ∑ᶠ i : ℕ, (Nat.card (lowerRamificationGroup K L i) : ℚ) /
      (Nat.card (lowerRamificationGroup K L 0) : ℚ) *
      ((Module.finrank k V : ℚ) - (Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup K L i) V).ρ) : ℚ)) := (rfl)

/-- The rational **Swan conductor** `\mathrm{sw}(V) ∈ ℚ` of `V : FDRep k Gal(L/K)`, defined
cutoff-free via `finsum` as `∑_{i ≥ 1} (#G_i / #G_0) * (dim V - dim V^{G_i})`. -/
def swanConductorRat {k : Type*} [Field k] (V : FDRep k (L ≃ₐ[K] L)) : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (lowerRamificationGroup K L (i + 1 : ℕ)) : ℚ) /
    (Nat.card (lowerRamificationGroup K L 0) : ℚ) *
    ((Module.finrank k V : ℚ) - (Module.finrank k (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup K L (i + 1 : ℕ)) V).ρ) : ℚ))

/-- Defining formula for `TauCeti.LocalFieldsRamification.swanConductorRat`. -/
theorem swanConductorRat_def {k : Type*} [Field k] (V : FDRep k (L ≃ₐ[K] L)) :
    swanConductorRat K L V = ∑ᶠ i : ℕ, (Nat.card (lowerRamificationGroup K L (i + 1 : ℕ)) : ℚ) /
      (Nat.card (lowerRamificationGroup K L 0) : ℚ) *
      ((Module.finrank k V : ℚ) - (Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup K L (i + 1 : ℕ)) V).ρ) : ℚ)) := (rfl)

/-- Finite-range evaluation of `artinConductorRat` up to any cutoff `N` where `G_N(L/K) = ⊥`. -/
theorem artinConductorRat_eq_sum_range {k : Type*} [Field k] (V : FDRep k (L ≃ₐ[K] L))
    {N : ℕ} (hN : lowerRamificationGroup K L N = ⊥) :
    artinConductorRat K L V = ∑ i ∈ Finset.range N, (Nat.card (lowerRamificationGroup K L i) : ℚ) /
      (Nat.card (lowerRamificationGroup K L 0) : ℚ) *
      ((Module.finrank k V : ℚ) - (Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup K L i) V).ρ) : ℚ)) := by
  rw [artinConductorRat_def]; refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  simp only [Function.mem_support, ne_eq, Finset.coe_range, Set.mem_Iio] at hi ⊢
  by_contra h
  have hbot : lowerRamificationGroup K L i = ⊥ := eq_bot_iff.mpr
    ((lowerRamificationGroup_antitone K L (by exact_mod_cast not_lt.mp h)).trans hN.le)
  have hfin : Module.finrank k ((Subgroup.resFDRep (lowerRamificationGroup K L i) V).V) =
      Module.finrank k V := rfl
  rw [invariants_res_eq_top_of_eq_bot V hbot, finrank_top, hfin, sub_self, mul_zero] at hi
  exact hi rfl

/-- Finite-range evaluation of `swanConductorRat` up to any cutoff `N` where `G_{N+1}(L/K) = ⊥`. -/
theorem swanConductorRat_eq_sum_range {k : Type*} [Field k] (V : FDRep k (L ≃ₐ[K] L))
    {N : ℕ} (hN : lowerRamificationGroup K L (N + 1 : ℕ) = ⊥) : swanConductorRat K L V =
      ∑ i ∈ Finset.range N, (Nat.card (lowerRamificationGroup K L (i + 1 : ℕ)) : ℚ) /
        (Nat.card (lowerRamificationGroup K L 0) : ℚ) *
        ((Module.finrank k V : ℚ) - (Module.finrank k (Representation.invariants
          (Subgroup.resFDRep (lowerRamificationGroup K L (i + 1 : ℕ)) V).ρ) : ℚ)) := by
  rw [swanConductorRat_def]; refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  simp only [Function.mem_support, ne_eq, Finset.coe_range, Set.mem_Iio] at hi ⊢
  by_contra h
  have hbot : lowerRamificationGroup K L (i + 1 : ℕ) = ⊥ := eq_bot_iff.mpr
    ((lowerRamificationGroup_antitone K L
      (by exact_mod_cast Nat.add_le_add_right (not_lt.mp h) 1)).trans hN.le)
  have hfin : Module.finrank k ((Subgroup.resFDRep (lowerRamificationGroup K L (i + 1 : ℕ)) V).V) =
      Module.finrank k V := rfl
  rw [invariants_res_eq_top_of_eq_bot V hbot, finrank_top, hfin, sub_self, mul_zero] at hi
  exact hi rfl

/-- Relation between `artinConductorRat` and `swanConductorRat` via `dim V - dim V^{G_0}`. -/
theorem artinConductorRat_eq_swanConductorRat_add {k : Type*} [Field k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    artinConductorRat K L V = swanConductorRat K L V + ((Module.finrank k V : ℚ) -
      (Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).ρ) : ℚ)) := by
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  have hN1 := hN (N + 1) (Nat.le_succ N)
  rw [artinConductorRat_eq_sum_range K L V hN1, swanConductorRat_eq_sum_range K L V hN1,
    Finset.sum_range_succ', Nat.cast_zero,
    div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

/-- Nonnegativity of `artinConductorRat`. -/
theorem artinConductorRat_nonneg {k : Type*} [Field k] (V : FDRep k (L ≃ₐ[K] L)) :
    0 ≤ artinConductorRat K L V := by
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  rw [artinConductorRat_eq_sum_range K L V (hN N le_rfl)]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_le _)))

/-- Nonnegativity of `swanConductorRat`. -/
theorem swanConductorRat_nonneg {k : Type*} [Field k] (V : FDRep k (L ≃ₐ[K] L)) :
    0 ≤ swanConductorRat K L V := by
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  rw [swanConductorRat_eq_sum_range K L V (hN (N + 1) (Nat.le_succ N))]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_le _)))

/-- Base change preserves `artinConductorRat`. -/
@[simp, grind =] theorem artinConductorRat_baseChange {k k' : Type*} [Field k] [Field k']
    [Algebra k k'] (V : FDRep k (L ≃ₐ[K] L)) :
    artinConductorRat K L (FDRep.ofShrink (Representation.baseChange k' V.ρ)) =
      artinConductorRat K L V := by
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  rw [artinConductorRat_eq_sum_range K L _ (hN N le_rfl),
    artinConductorRat_eq_sum_range K L V (hN N le_rfl)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FDRep.finrank_ofShrink, Module.finrank_baseChange, finrank_invariants_res_baseChange]

/-- Base change preserves `swanConductorRat`. -/
@[simp, grind =] theorem swanConductorRat_baseChange {k k' : Type*} [Field k] [Field k']
    [Algebra k k'] (V : FDRep k (L ≃ₐ[K] L)) :
    swanConductorRat K L (FDRep.ofShrink (Representation.baseChange k' V.ρ)) =
      swanConductorRat K L V := by
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  rw [swanConductorRat_eq_sum_range K L _ (hN (N + 1) (Nat.le_succ N)),
    swanConductorRat_eq_sum_range K L V (hN (N + 1) (Nat.le_succ N))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FDRep.finrank_ofShrink, Module.finrank_baseChange, finrank_invariants_res_baseChange]

/-- **Unramified criterion (rational form)**: `artinConductorRat K L V = 0` iff `G_0(L/K)` acts
trivially on `V`. -/
theorem artinConductorRat_eq_zero_iff {k : Type*} [Field k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    artinConductorRat K L V = 0 ↔ ∀ σ ∈ lowerRamificationGroup K L 0, V.ρ σ = 1 := by
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  have hle : ∀ i : ℕ, Module.finrank k (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup K L i) V).ρ) ≤ Module.finrank k V :=
    fun _ ↦ Submodule.finrank_le _
  rw [artinConductorRat_eq_sum_range K L V (hN (N + 1) (Nat.le_succ N)),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (sub_nonneg.mpr (Nat.cast_le.mpr (hle i)))]
  refine ⟨fun h ↦ (invariants_res_eq_top_iff V _).mp ?_, fun h i _ ↦ ?_⟩
  · have h0 := h 0 (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    have hpos : (Nat.card (lowerRamificationGroup K L (0 : ℕ)) : ℚ) /
        (Nat.card (lowerRamificationGroup K L 0) : ℚ) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    exact Submodule.eq_top_of_finrank_eq
      (Nat.cast_injective (R := ℚ) (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hpos)).symm)
  · have htop := (invariants_res_eq_top_iff V (lowerRamificationGroup K L i)).mpr fun σ hσ ↦
      h σ (lowerRamificationGroup_antitone K L (Int.natCast_nonneg i) hσ)
    have hfin : Module.finrank k ((Subgroup.resFDRep (lowerRamificationGroup K L i) V).V) =
        Module.finrank k V := rfl
    rw [htop, finrank_top, hfin, sub_self, mul_zero]

/-- **Tamely ramified criterion (rational form)**: `swanConductorRat K L V = 0` iff `G_1(L/K)` acts
trivially on `V`. -/
theorem swanConductorRat_eq_zero_iff {k : Type*} [Field k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    swanConductorRat K L V = 0 ↔ ∀ σ ∈ lowerRamificationGroup K L 1, V.ρ σ = 1 := by
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  have hle : ∀ i : ℕ, Module.finrank k (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup K L (i + 1 : ℕ)) V).ρ) ≤ Module.finrank k V :=
    fun _ ↦ Submodule.finrank_le _
  rw [swanConductorRat_eq_sum_range K L V (hN (N + 1 + 1 : ℕ) (by omega)),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (sub_nonneg.mpr (Nat.cast_le.mpr (hle i)))]
  refine ⟨fun h ↦ (invariants_res_eq_top_iff V _).mp ?_, fun h i _ ↦ ?_⟩
  · have h0 := h 0 (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    have hpos : (Nat.card (lowerRamificationGroup K L (0 + 1 : ℕ)) : ℚ) /
        (Nat.card (lowerRamificationGroup K L 0) : ℚ) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    exact Submodule.eq_top_of_finrank_eq
      (Nat.cast_injective (R := ℚ) (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hpos)).symm)
  · have htop := (invariants_res_eq_top_iff V (lowerRamificationGroup K L (i + 1 : ℕ))).mpr
      fun σ hσ ↦ h σ
        (lowerRamificationGroup_antitone K L (by exact_mod_cast Nat.le_add_left 1 i) hσ)
    have hfin : Module.finrank k
        ((Subgroup.resFDRep (lowerRamificationGroup K L (i + 1 : ℕ)) V).V) =
        Module.finrank k V := rfl
    rw [htop, finrank_top, hfin, sub_self, mul_zero]

private lemma card_filter_mem_lowerRamificationGroup {N : ℕ}
    (hN : ∀ i : ℕ, N ≤ i → lowerRamificationGroup K L i = ⊥) {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1)
    [DecidablePred fun i : ℕ ↦ σ ∈ lowerRamificationGroup K L i] :
    ((Finset.range N).filter (fun i : ℕ ↦ σ ∈ lowerRamificationGroup K L i)).card =
      (TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat := by
  have htop : TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ ≠ ⊤ :=
    TauCeti.IsLocalRing.lowerIndex_eq_top_iff.not.2 hσ
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  have hnN : n ≤ N := by
    by_contra hlt
    have hmem : σ ∈ lowerRamificationGroup K L N := by
      rw [mem_lowerRamificationGroup_iff_le_lowerIndex, ← hn]
      exact_mod_cast (by omega : N + 1 ≤ n)
    rw [hN N le_rfl, Subgroup.mem_bot] at hmem; exact hσ hmem
  have hfilter : ((Finset.range N).filter (fun i : ℕ ↦ σ ∈ lowerRamificationGroup K L i)) =
      Finset.range n := by
    ext i; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, lowerRamificationGroup_def,
      TauCeti.IsLocalRing.mem_ramificationGroup_iff_of_lowerIndex_eq hn.symm]; omega
  rw [hfilter, Finset.card_range, ← hn, ENat.toNat_natCast]

section GaloisRationalConductors
variable [IsGalois K L]

/-- **Character inner-product formula for `artinConductorRat`** over `G_0(L/K)`. -/
theorem cast_artinConductorRat_eq_inv_card_mul_sum {k : Type*} [Field k] [CharZero k]
    [Fintype (lowerRamificationGroup K L 0)] (V : FDRep k (L ≃ₐ[K] L)) :
    (artinConductorRat K L V : k) = (Nat.card (lowerRamificationGroup K L 0) : k)⁻¹ *
      ∑ σ : lowerRamificationGroup K L 0,
        (artinCharFun K L σ : k) * V.character (σ : L ≃ₐ[K] L)⁻¹ := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  rw [artinConductorRat_eq_sum_range K L V (hN N le_rfl)]; push_cast
  have hterm : ∀ i ∈ Finset.range N, (Nat.card (lowerRamificationGroup K L i) : k) *
      ((Module.finrank k V : k) - (Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup K L i) V).ρ) : k)) =
      ∑ σ : L ≃ₐ[K] L,
        if σ ∈ lowerRamificationGroup K L i then V.character 1 - V.character σ⁻¹ else 0 := by
    intro i _; set H := lowerRamificationGroup K L i
    let _ : Invertible (Nat.card H : k) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have hinv_eq : (Nat.card H : k) *
        (Module.finrank k (Representation.invariants (Subgroup.resFDRep H V).ρ) : k) =
        ∑ h : H, V.character (h : L ≃ₐ[K] L)⁻¹ := by
      rw [← FDRep.average_char_eq_finrank_invariants, ← mul_assoc,
        mul_inv_cancel₀ (Invertible.ne_zero _), one_mul]
      exact (Fintype.sum_equiv (Equiv.inv H) _ _ fun _ ↦ rfl).symm
    rw [mul_sub, show (Nat.card H : k) * (Module.finrank k V : k) = ∑ _h : H, V.character 1 by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, FDRep.char_one,
        nsmul_eq_mul], hinv_eq, ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr_set (H : Set (L ≃ₐ[K] L))
      (fun σ ↦ if σ ∈ H then V.character 1 - V.character σ⁻¹ else 0)
      (fun h : H ↦ V.character 1 - V.character (h : L ≃ₐ[K] L)⁻¹)
      (fun _ hσ ↦ ite_eq_left hσ) (fun _ hσ ↦ ite_eq_right hσ)).symm
  have hsum : (∑ i ∈ Finset.range N, (Nat.card (lowerRamificationGroup K L i) : k) *
      ((Module.finrank k V : k) - (Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup K L i) V).ρ) : k))) =
      ∑ σ : lowerRamificationGroup K L 0,
        (artinCharFun K L σ : k) * V.character (σ : L ≃ₐ[K] L)⁻¹ := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    simp_rw [show ∀ σ : L ≃ₐ[K] L, (∑ i ∈ Finset.range N,
        if σ ∈ lowerRamificationGroup K L i then V.character 1 - V.character σ⁻¹ else 0) =
        (((Finset.range N).filter (fun i : ℕ ↦ σ ∈ lowerRamificationGroup K L i)).card : k) *
          (V.character 1 - V.character σ⁻¹) from fun _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[K] L)), inv_one, sub_self, mul_zero,
      zero_add, Finset.sum_congr rfl (fun σ hσ ↦ show
        (((Finset.range N).filter (fun i : ℕ ↦ σ ∈ lowerRamificationGroup K L i)).card : k) *
          (V.character 1 - V.character σ⁻¹) =
        -((artinCharFun K L σ : k) * V.character 1) +
          (artinCharFun K L σ : k) * V.character σ⁻¹ by
        have hne := Finset.ne_of_mem_erase hσ
        rw [card_filter_mem_lowerRamificationGroup K L hN hne, artinCharFun_of_ne_one hne]
        push_cast; ring),
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      show ∑ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (artinCharFun K L σ : k) =
        -(artinCharFun K L 1 : k) by
        have htot := sum_artinCharFun K L
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[K] L))] at htot
        exact_mod_cast eq_neg_of_add_eq_zero_right htot,
      neg_mul, neg_neg,
      show (artinCharFun K L 1 : k) * V.character 1 =
        (artinCharFun K L 1 : k) * V.character (1 : L ≃ₐ[K] L)⁻¹ by rw [inv_one],
      Finset.add_sum_erase Finset.univ
        (fun σ : L ≃ₐ[K] L ↦ (artinCharFun K L σ : k) * V.character σ⁻¹)
        (Finset.mem_univ (1 : L ≃ₐ[K] L))]
    exact sum_gal_eq_sum_inertia K L _ fun σ hσ ↦ by
      rw [artinCharFun_of_notMem hσ, Int.cast_zero, zero_mul]
  rw [← hsum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Character inner-product formula for `swanConductorRat`** over `G_0(L/K)`. -/
theorem cast_swanConductorRat_eq_inv_card_mul_sum {k : Type*} [Field k] [CharZero k]
    [Fintype (lowerRamificationGroup K L 0)] (V : FDRep k (L ≃ₐ[K] L)) :
    (swanConductorRat K L V : k) = (Nat.card (lowerRamificationGroup K L 0) : k)⁻¹ *
      ∑ σ : lowerRamificationGroup K L 0,
        (swanCharFun K L σ : k) * V.character (σ : L ≃ₐ[K] L)⁻¹ := by
  classical
  have h0 : (Nat.card (lowerRamificationGroup K L 0) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card (lowerRamificationGroup K L 0) : k) := invertibleOfNonzero h0
  have haug : (Nat.card (lowerRamificationGroup K L 0) : k)⁻¹ *
      ∑ σ : lowerRamificationGroup K L 0,
        (inertiaAugCharFun K L σ : k) * V.character (σ : L ≃ₐ[K] L)⁻¹ =
      (Module.finrank k V : k) - (Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).ρ) : k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : lowerRamificationGroup K L 0))]
    simp only [Subgroup.coe_one, inv_one, inertiaAugCharFun_one, Int.cast_sub, Int.cast_natCast,
      Int.cast_one]
    have hsplit : ((Nat.card (lowerRamificationGroup K L 0) : k) - 1) * V.character 1 +
        ∑ σ ∈ (Finset.univ : Finset (lowerRamificationGroup K L 0)).erase 1,
          -V.character (σ : L ≃ₐ[K] L)⁻¹ =
        (Nat.card (lowerRamificationGroup K L 0) : k) * V.character 1 -
          ∑ σ : lowerRamificationGroup K L 0, V.character (σ : L ≃ₐ[K] L)⁻¹ := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset (lowerRamificationGroup K L 0))
        (fun σ : lowerRamificationGroup K L 0 ↦ V.character (σ : L ≃ₐ[K] L)⁻¹)
        (Finset.mem_univ (1 : lowerRamificationGroup K L 0)), Subgroup.coe_one, inv_one,
        Finset.sum_neg_distrib]; ring
    have hinv_sum : ∑ σ : lowerRamificationGroup K L 0, V.character (σ : L ≃ₐ[K] L)⁻¹ =
        ∑ σ : lowerRamificationGroup K L 0,
          (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).character σ :=
      Fintype.sum_equiv (Equiv.inv (lowerRamificationGroup K L 0)) _ _ fun _ ↦ rfl
    have herase : ∀ σ ∈ (Finset.univ : Finset (lowerRamificationGroup K L 0)).erase 1,
        (inertiaAugCharFun K L σ : k) * V.character (σ : L ≃ₐ[K] L)⁻¹ =
          -V.character (σ : L ≃ₐ[K] L)⁻¹ := fun σ hσ ↦ by
      rw [inertiaAugCharFun_of_mem_of_ne_one σ.2
        (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hσ)), Int.cast_neg, Int.cast_one,
        neg_one_mul]
    rw [Finset.sum_congr rfl herase, hsplit, mul_sub, inv_mul_cancel_left₀ h0, FDRep.char_one,
      hinv_sum, FDRep.average_char_eq_finrank_invariants]
  have hrel : ∀ σ : lowerRamificationGroup K L 0, (swanCharFun K L σ : k) =
      (artinCharFun K L σ : k) - (inertiaAugCharFun K L σ : k) := fun σ ↦
    eq_sub_of_add_eq (by exact_mod_cast
      (artinCharFun_eq_swanCharFun_add_inertiaAugCharFun K L σ).symm)
  simp_rw [hrel, sub_mul]
  rw [Finset.sum_sub_distrib, mul_sub, ← cast_artinConductorRat_eq_inv_card_mul_sum K L V, haug]
  have hrat : (artinConductorRat K L V : k) = (swanConductorRat K L V : k) +
      ((Module.finrank k V : k) - (Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).ρ) : k)) := by
    exact_mod_cast artinConductorRat_eq_swanConductorRat_add K L V
  linear_combination -hrat

/-- Normalized inner-product formula over the entire Galois group `Gal(L/K)` for
`artinConductorRat`. -/
theorem cast_artinConductorRat_eq_inv_card_gal_mul_sum {k : Type*} [Field k] [CharZero k]
    [Fintype (L ≃ₐ[K] L)] (V : FDRep k (L ≃ₐ[K] L)) :
    (artinConductorRat K L V : k) = (Nat.card (L ≃ₐ[K] L) : k)⁻¹ *
      ∑ σ : L ≃ₐ[K] L, (fullArtinCharFun K L σ : k) * V.character σ⁻¹ := by
  let _ : Fintype (lowerRamificationGroup K L 0) := Fintype.ofFinite _
  have hf : (inertiaDegree K L : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (inertiaDegree_pos (K := K) (L := L)).ne'
  rw [cast_artinConductorRat_eq_inv_card_mul_sum K L V,
    sum_gal_eq_sum_inertia K L _ (fun σ hσ ↦ by
      rw [fullArtinCharFun_def, artinCharFun_of_notMem hσ, mul_zero, Int.cast_zero, zero_mul]),
    show (∑ σ : lowerRamificationGroup K L 0,
      (fullArtinCharFun K L σ : k) * V.character (σ : L ≃ₐ[K] L)⁻¹) =
      (inertiaDegree K L : k) * ∑ σ : lowerRamificationGroup K L 0,
        (artinCharFun K L σ : k) * V.character (σ : L ≃ₐ[K] L)⁻¹ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [fullArtinCharFun_def]; push_cast; ring,
    show (Nat.card (L ≃ₐ[K] L) : k) =
      (inertiaDegree K L : k) * (Nat.card (lowerRamificationGroup K L 0) : k) by
      rw [IsGalois.card_aut_eq_finrank, natCard_lowerRamificationGroup_zero,
        ← ramificationIndex_mul_inertiaDegree]; push_cast; ring,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hf]

/-- Isomorphic representations have equal `artinConductorRat`. -/
theorem artinConductorRat_congr {k : Type*} [Field k] [CharZero k]
    {V W : FDRep k (L ≃ₐ[K] L)} (e : V ≅ W) :
    artinConductorRat K L V = artinConductorRat K L W := by
  let _ : Fintype (lowerRamificationGroup K L 0) := Fintype.ofFinite _
  apply Rat.cast_injective (α := k)
  rw [cast_artinConductorRat_eq_inv_card_mul_sum, cast_artinConductorRat_eq_inv_card_mul_sum,
    FDRep.char_iso e]

/-- Isomorphic representations have equal `swanConductorRat`. -/
theorem swanConductorRat_congr {k : Type*} [Field k] [CharZero k]
    {V W : FDRep k (L ≃ₐ[K] L)} (e : V ≅ W) :
    swanConductorRat K L V = swanConductorRat K L W := by
  let _ : Fintype (lowerRamificationGroup K L 0) := Fintype.ofFinite _
  apply Rat.cast_injective (α := k)
  rw [cast_swanConductorRat_eq_inv_card_mul_sum, cast_swanConductorRat_eq_inv_card_mul_sum,
    FDRep.char_iso e]

/-- Additivity of `artinConductorRat` on biproducts (`V ⊞ W`). -/
@[simp, grind =] theorem artinConductorRat_biprod {k : Type*} [Field k] [CharZero k]
    (V W : FDRep k (L ≃ₐ[K] L)) :
    artinConductorRat K L (Limits.biprod V W) =
      artinConductorRat K L V + artinConductorRat K L W := by
  let _ : Fintype (lowerRamificationGroup K L 0) := Fintype.ofFinite _
  apply Rat.cast_injective (α := k)
  rw [Rat.cast_add, cast_artinConductorRat_eq_inv_card_mul_sum,
    cast_artinConductorRat_eq_inv_card_mul_sum, cast_artinConductorRat_eq_inv_card_mul_sum,
    FDRep.char_biprod]; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Additivity of `swanConductorRat` on biproducts (`V ⊞ W`). -/
@[simp, grind =] theorem swanConductorRat_biprod {k : Type*} [Field k] [CharZero k]
    (V W : FDRep k (L ≃ₐ[K] L)) :
    swanConductorRat K L (Limits.biprod V W) =
      swanConductorRat K L V + swanConductorRat K L W := by
  let _ : Fintype (lowerRamificationGroup K L 0) := Fintype.ofFinite _
  apply Rat.cast_injective (α := k)
  rw [Rat.cast_add, cast_swanConductorRat_eq_inv_card_mul_sum,
    cast_swanConductorRat_eq_inv_card_mul_sum, cast_swanConductorRat_eq_inv_card_mul_sum,
    FDRep.char_biprod]; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Additivity of `artinConductorRat` on short exact sequences in `FDRep k Gal(L/K)`. -/
theorem artinConductorRat_add_of_shortExact {k : Type*} [Field k] [CharZero k]
    {S : ShortComplex (FDRep k (L ≃ₐ[K] L))} (hS : S.ShortExact) :
    artinConductorRat K L S.X₂ = artinConductorRat K L S.X₁ + artinConductorRat K L S.X₃ := by
  have : NeZero (Nat.card (L ≃ₐ[K] L) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨s⟩ := TauCeti.FDRep.nonempty_splitting_of_shortExact hS
  rw [artinConductorRat_congr K L s.isoBinaryBiproduct, artinConductorRat_biprod]

/-- Additivity of `swanConductorRat` on short exact sequences in `FDRep k Gal(L/K)`. -/
theorem swanConductorRat_add_of_shortExact {k : Type*} [Field k] [CharZero k]
    {S : ShortComplex (FDRep k (L ≃ₐ[K] L))} (hS : S.ShortExact) :
    swanConductorRat K L S.X₂ = swanConductorRat K L S.X₁ + swanConductorRat K L S.X₃ := by
  have : NeZero (Nat.card (L ≃ₐ[K] L) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨s⟩ := TauCeti.FDRep.nonempty_splitting_of_shortExact hS
  rw [swanConductorRat_congr K L s.isoBinaryBiproduct, swanConductorRat_biprod]

end GaloisRationalConductors
end RationalConductors

/-! ### Inflation invariance along Galois intermediate fields -/

section Inflation
variable (K E L : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K E] [ValuativeExtension K E] [Module.Finite K E] [IsGalois K E]
  [Algebra E L] [ValuativeExtension E L] [Module.Finite E L]
  [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] [IsGalois K L] [IsScalarTower K E L]

/-- Restriction from `Gal(L/K)` to a Galois intermediate field `E/K` maps `G_0(L/K)` onto
`G_0(E/K)`. -/
theorem map_restrictNormalHom_lowerRamificationGroup_zero :
    (lowerRamificationGroup K L 0).map (AlgEquiv.restrictNormalHom E) =
      lowerRamificationGroup K E 0 := by
  rw [show lowerRamificationGroup K L 0 = upperRamificationGroup K L
        ⟨(0 : ℕ), Nat.cast_mem_ramificationIndexDomain 0⟩ by
      simpa [psiNat_zero] using (upperRamificationGroup_natCast K L 0).symm,
    show lowerRamificationGroup K E 0 = upperRamificationGroup K E
        ⟨(0 : ℕ), Nat.cast_mem_ramificationIndexDomain 0⟩ by
      simpa [psiNat_zero] using (upperRamificationGroup_natCast K E 0).symm,
    map_restrictNormalHom_upperRamificationGroup K E L]

private lemma sum_inertia_artinCharFun_eq_sum_erase_one {F M k : Type*}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra F M] [ValuativeExtension F M] [Module.Finite F M] [IsGalois F M]
    [Field k] [Fintype (M ≃ₐ[F] M)] [DecidableEq (M ≃ₐ[F] M)]
    [Fintype (lowerRamificationGroup F M 0)] (c : (M ≃ₐ[F] M) → k) :
    ∑ σ : lowerRamificationGroup F M 0, (artinCharFun F M σ : k) * c (σ : M ≃ₐ[F] M)⁻¹ =
      ∑ σ ∈ (Finset.univ : Finset (M ≃ₐ[F] M)).erase 1,
        ((TauCeti.IsLocalRing.lowerIndex 𝒪[M] σ).toNat : k) * (c 1 - c σ⁻¹) := by
  rw [← sum_gal_eq_sum_inertia F M (fun σ ↦ (artinCharFun F M σ : k) * c σ⁻¹)
      (fun σ hσ ↦ by rw [artinCharFun_of_notMem hσ, Int.cast_zero, zero_mul]),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : M ≃ₐ[F] M)), inv_one, artinCharFun_one,
    ← sum_erase_one_lowerIndex_toNat F M]
  push_cast; rw [Finset.sum_mul, Finset.sum_congr rfl (fun σ hσ ↦ show
      (artinCharFun F M σ : k) * c σ⁻¹ =
        -((TauCeti.IsLocalRing.lowerIndex 𝒪[M] σ).toNat : k) * c σ⁻¹ by
      rw [artinCharFun_of_ne_one (Finset.ne_of_mem_erase hσ)]; push_cast; rfl),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Inflation invariance of `artinConductorRat`** along a Galois intermediate field `E` of
`L/K`. -/
@[simp, grind =] theorem artinConductorRat_actionRes_restrictNormalHom
    {k : Type*} [Field k] [CharZero k] (W : FDRep k (E ≃ₐ[K] E)) :
    artinConductorRat K L
        ((Action.res (FGModuleCat k) (AlgEquiv.restrictNormalHom E)).obj W) =
      artinConductorRat K E W := by
  classical
  let _ : Fintype (lowerRamificationGroup K L 0) := Fintype.ofFinite _
  let _ : Fintype (lowerRamificationGroup K E 0) := Fintype.ofFinite _
  set π : (L ≃ₐ[K] L) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  set W' : FDRep k (L ≃ₐ[K] L) := (Action.res (FGModuleCat k) π).obj W
  apply Rat.cast_injective (α := k)
  rw [cast_artinConductorRat_eq_inv_card_mul_sum K L W',
    cast_artinConductorRat_eq_inv_card_mul_sum K E W,
    sum_inertia_artinCharFun_eq_sum_erase_one W'.character,
    sum_inertia_artinCharFun_eq_sum_erase_one W.character]
  simp_rw [show ∀ σ : L ≃ₐ[K] L, W'.character σ⁻¹ = W.character (π σ)⁻¹ from fun σ ↦ by
      rw [FDRep.character_actionRes, map_inv],
    show W'.character 1 = W.character 1 by rw [FDRep.character_actionRes, map_one]]
  have hgroup : ∑ σ ∈ (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1,
        ((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : k) *
          (W.character 1 - W.character (π σ)⁻¹) =
      (ramificationIndex E L : k) * ∑ τ ∈ (Finset.univ : Finset (E ≃ₐ[K] E)).erase 1,
        ((TauCeti.IsLocalRing.lowerIndex 𝒪[E] τ).toNat : k) *
          (W.character 1 - W.character τ⁻¹) := by
    rw [show ∑ σ ∈ (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1,
          ((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : k) *
            (W.character 1 - W.character (π σ)⁻¹) =
        ∑ σ : L ≃ₐ[K] L, ((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : k) *
          (W.character 1 - W.character (π σ)⁻¹) by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[K] L)), map_one, inv_one,
        sub_self, mul_zero, zero_add],
      ← Finset.sum_fiberwise_of_maps_to (g := fun σ : L ≃ₐ[K] L ↦ π σ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : E ≃ₐ[K] E)),
      Finset.sum_eq_zero (s := Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ π σ = 1))
        (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2, inv_one, sub_self, mul_zero]),
      zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτ1 := Finset.ne_of_mem_erase hτ
    have hserre : (ramificationIndex E L : ℕ∞) * TauCeti.IsLocalRing.lowerIndex 𝒪[E] τ =
        ∑ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ π σ = τ),
          TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ := by
      rw [ramificationIndex_mul_lowerIndex_eq_sum (K := K) (L := E) (M := L) τ]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext σ; rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩
        (by rw [show π σ = (AlgEquiv.restrictNormalHom E) σ from rfl,
          AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K E L])
    have hnat : ramificationIndex E L * (TauCeti.IsLocalRing.lowerIndex 𝒪[E] τ).toNat =
        ∑ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ π σ = τ),
          (TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat := by
      apply Nat.cast_injective (R := ℕ∞)
      rw [Nat.cast_mul, ENat.natCast_toNat (TauCeti.IsLocalRing.lowerIndex_eq_top_iff.not.2 hτ1),
        hserre, Nat.cast_sum]
      refine Finset.sum_congr rfl fun σ hσ ↦ (ENat.natCast_toNat ?_).symm
      refine TauCeti.IsLocalRing.lowerIndex_eq_top_iff.not.2 fun h1 ↦ hτ1 ?_
      rw [← (Finset.mem_filter.mp hσ).2, h1, map_one]
    rw [show ∑ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ π σ = τ),
          ((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : k) *
            (W.character 1 - W.character (π σ)⁻¹) =
        (∑ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ π σ = τ),
          ((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : k)) *
          (W.character 1 - W.character τ⁻¹) by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
      show (∑ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ π σ = τ),
        ((TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ).toNat : k)) =
        (ramificationIndex E L : k) * ((TauCeti.IsLocalRing.lowerIndex 𝒪[E] τ).toNat : k) from
        by exact_mod_cast hnat.symm, mul_assoc]
  have he : (ramificationIndex E L : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ramificationIndex_pos (K := E) (L := L)).ne'
  rw [hgroup, show (Nat.card (lowerRamificationGroup K L 0) : k) =
      (ramificationIndex E L : k) * (Nat.card (lowerRamificationGroup K E 0) : k) by
      rw [natCard_lowerRamificationGroup_zero, natCard_lowerRamificationGroup_zero,
        ramificationIndex_tower (K := K) (L := E) (M := L)]; push_cast; ring,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ he]

/-- **Inflation invariance of `swanConductorRat`** along a Galois intermediate field `E` of
`L/K`. -/
@[simp, grind =] theorem swanConductorRat_actionRes_restrictNormalHom
    {k : Type*} [Field k] [CharZero k] (W : FDRep k (E ≃ₐ[K] E)) :
    swanConductorRat K L
        ((Action.res (FGModuleCat k) (AlgEquiv.restrictNormalHom E)).obj W) =
      swanConductorRat K E W := by
  set π : (L ≃ₐ[K] L) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  set W' : FDRep k (L ≃ₐ[K] L) := (Action.res (FGModuleCat k) π).obj W
  let φ : lowerRamificationGroup K L 0 →* lowerRamificationGroup K E 0 :=
    (π.comp (lowerRamificationGroup K L 0).subtype).codRestrict
      (lowerRamificationGroup K E 0) fun σ ↦ by
        rw [← map_restrictNormalHom_lowerRamificationGroup_zero K E L]
        exact Subgroup.mem_map_of_mem _ σ.2
  have hsurj : Function.Surjective φ := fun ⟨τ, hτ⟩ ↦ by
    rw [← map_restrictNormalHom_lowerRamificationGroup_zero K E L] at hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hτ; exact ⟨⟨σ, hσ⟩, rfl⟩
  have heq := Representation.invariants_comp_of_surjective
    (Subgroup.resFDRep (lowerRamificationGroup K E 0) W).ρ φ hsurj
  let eInv : Representation.invariants (Subgroup.resFDRep (lowerRamificationGroup K L 0) W').ρ ≃ₗ[k]
      Representation.invariants (Subgroup.resFDRep (lowerRamificationGroup K E 0) W).ρ :=
    { toFun := fun v ↦ ⟨v.1, (SetLike.ext_iff.mp heq v.1).mp v.2⟩
      invFun := fun v ↦ ⟨v.1, (SetLike.ext_iff.mp heq v.1).mpr v.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h1 := artinConductorRat_eq_swanConductorRat_add K L W'
  have h2 := artinConductorRat_eq_swanConductorRat_add K E W
  have hdim : Module.finrank k W' = Module.finrank k W := rfl
  rw [artinConductorRat_actionRes_restrictNormalHom K E L W, hdim, eInv.finrank_eq] at h1
  linarith

end Inflation

end TauCeti.LocalFieldsRamification

end
