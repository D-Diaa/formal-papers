/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_2.IdeleSections

import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Continuous homomorphic sections to the idelic norm

This module constructs and compares continuous homomorphic sections to the idelic norm
`‖·‖_F : 𝕀_F →ₜ* ℝ>0` (`GlobalNumberFields.ideleNormContinuous`) and proves the induced
topological-group splittings of the idele group `𝕀_F` and the idele class group `C_F` for any
number field `F`.

## Main declarations

### Rational ideles and idele classes (`SecA_2_2.RatIdeles`)
* `GlobalNumberFields.ratIdeleGroupEquiv`: the topological group isomorphism
  `θ : ℝˣ × ℚ>0 × (Additive zHat)ˣ ≃ₜ* 𝕀_ℚ` given by `(t, q, h) ↦ t · q · h`, satisfying
  `‖θ(t, q, h)‖_ℚ = |t|_ℝ` (`ideleNorm_ratIdeleGroupEquiv`).
* `GlobalNumberFields.ratIdeleClassGroupEquiv`: the induced topological group isomorphism
  `ℝ>0 × (Additive zHat)ˣ ≃ₜ* C_ℚ`.
* `GlobalNumberFields.ratCanonicalIdeleNormSection` and
  `GlobalNumberFields.ratCanonicalIdeleClassNormSection`: the canonical continuous
  homomorphic sections `s_ℚ` to `‖·‖_ℚ` on `𝕀_ℚ` and `C_ℚ`.

### Relative norms, closed extension, and three sections (`SecA_2_2.IdeleSections`)
* `GlobalNumberFields.ideleNormContinuous_comp_ideleNormMap`:
  `(‖·‖_K) ∘ N_{L/K} = ‖·‖_L` as continuous homomorphisms `𝕀_L →ₜ* ℝ>0`.
* `GlobalNumberFields.ideleExtensionContinuous`,
  `GlobalNumberFields.isClosedEmbedding_ideleExtension`,
  `GlobalNumberFields.ideleNormMap_comp_ideleExtension`, and
  `GlobalNumberFields.ideleClassNormMap_comp_ideleClassExtension`: `i_{L/K} : 𝕀_K →ₜ* 𝕀_L` is a
  closed topological embedding satisfying `N_{L/K} ∘ i_{L/K} = (·)^[L : K]`.
* `GlobalNumberFields.canonicalIdeleNormSection`: the canonical section
  `s_F := i_F ∘ s_ℚ ∘ (·)^(1/[F : ℚ])`, with explicit archimedean and non-archimedean coordinates.
* `NumberField.InfinitePlace.completionNormSectionSubgroup`,
  `NumberField.InfinitePlace.completionNormSectionEquiv`,
  `GlobalNumberFields.isClosedEmbedding_ofCompletion`, and
  `GlobalNumberFields.isClosedEmbedding_ideleNormSection`: closed-embedding and local isomorphism
  APIs for `TauCeti.GlobalNumberFields.ideleNormSection` (`s_{F, v₀}`).
* `GlobalNumberFields.diagonalIdeleNormSection` and
  `GlobalNumberFields.diagonalIdeleNormSectionToSIdeles`: the diagonal section `s_{F, δ}`
  into `GL_1(𝔸_{F, S_∞})` (`sIdeles F ∅`).

### General splittings and section comparisons (this file)
* `GlobalNumberFields.ideleNormOne`: the closed locally compact norm-one idele subgroup `𝕀_F¹`.
* `GlobalNumberFields.ideleClassNormSectionOfIdeleNormSection`: any continuous homomorphic
  section to `‖·‖_F` on `𝕀_F` induces one on `C_F` via `𝕀_F → C_F`.
* `GlobalNumberFields.ideleGroupSplitOfSection` and
  `GlobalNumberFields.ideleGroupHomeomorphOfSection`: for any continuous homomorphic (resp.
  continuous) section `s` to `‖·‖_F`, the map `θ_{F, s}(t, g₀) = s(t) * g₀` is a topological group
  isomorphism (resp. homeomorphism) `ℝ>0 × 𝕀_F¹ ≃ₜ* 𝕀_F` (resp. `≃ₜ`).
* `GlobalNumberFields.ideleClassGroupSplitOfSection` and
  `GlobalNumberFields.ideleClassGroupSplitOfIdeleNormSection`: the corresponding isomorphism
  `ℝ>0 × C_F¹ ≃ₜ* C_F` for any continuous homomorphic section to `ideleClassNorm` or `ideleNorm`.
* `GlobalNumberFields.one_lt_card_infinitePlace_iff`,
  `GlobalNumberFields.canonicalIdeleNormSection_eq_diagonalIdeleNormSection_iff`,
  `GlobalNumberFields.ideleNormSection_ne_of_ne`,
  `GlobalNumberFields.exists_distinct_ideleNormSections_cyclotomicField_five`, and
  `GlobalNumberFields.exists_four_distinct_ideleNormSections_cubic`: exact comparisons among `s_F`,
  `s_{F, v₀}`, and `s_{F, δ}`, instantiated on `ℚ`, `CyclotomicField 5 ℚ`, and `ℚ(∛2)`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1–§2.
* A. Weil, *Basic Number Theory*, Chapter IV, §3–§4.

All declarations in this module are proved unconditionally under standard Lean axioms.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
open TauCeti TauCeti.GlobalNumberFields
open scoped NNReal

/-! ### The norm-one idele group `𝕀_F¹` -/

namespace GlobalNumberFields

open scoped GlobalNumberFields

section IdeleNormOne

variable (F : Type*) [Field F] [NumberField F]

/-- **The norm-one idele group `𝕀_F¹`** of a number field `F`: the kernel of `ideleNorm`. -/
def ideleNormOne : Subgroup (IdeleGroup (𝓞 F) F) :=
  (ideleNorm (K := F)).ker

/-- Explicit kernel formula for `GlobalNumberFields.ideleNormOne`. -/
theorem ideleNormOne_def : ideleNormOne F = (ideleNorm (K := F)).ker :=
  (rfl)

/-- Membership in `GlobalNumberFields.ideleNormOne F` is having idele norm `1`. -/
@[simp, grind =]
theorem mem_ideleNormOne_iff {x : IdeleGroup (𝓞 F) F} :
    x ∈ ideleNormOne F ↔ ideleNorm x = 1 :=
  MonoidHom.mem_ker

/-- Any element of `GlobalNumberFields.ideleNormOne F` has idele norm `1`. -/
@[simp]
theorem ideleNorm_coe_ideleNormOne (g₀ : ideleNormOne F) :
    ideleNorm (g₀ : IdeleGroup (𝓞 F) F) = 1 :=
  (mem_ideleNormOne_iff F).mp g₀.2

/-- The norm-one idele group `𝕀_F¹` is a closed subgroup of `𝕀_F`. -/
theorem isClosed_ideleNormOne : IsClosed (ideleNormOne F : Set (IdeleGroup (𝓞 F) F)) :=
  isClosed_singleton.preimage (continuous_ideleNorm (K := F))

/-- `𝕀_F¹` is locally compact, being a closed subgroup of the locally compact group `𝕀_F`. -/
instance instLocallyCompactSpaceIdeleNormOne : LocallyCompactSpace (ideleNormOne F) :=
  (isClosed_ideleNormOne F).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The preimage of `C_F¹` under the quotient homomorphism `𝕀_F → C_F` is `𝕀_F¹`. -/
theorem comap_ideleClassGroup_normOne :
    (IdeleClassGroup.normOne F).comap
        (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)) =
      ideleNormOne F :=
  IdeleClassGroup.comap_normOne F

end IdeleNormOne

/-! ### General topological-group splitting along any continuous section -/

section Splitting

variable (F : Type*) [Field F] [NumberField F]

/-- Any element of `IdeleClassGroup.normOne F` has idele class norm `1`. -/
theorem ideleClassNorm_coe_normOne (c₀ : IdeleClassGroup.normOne F) :
    ideleClassNorm (c₀ : IdeleClassGroup (𝓞 F) F) = 1 :=
  IdeleClassGroup.mem_normOne_iff.mp c₀.2

/-- Every continuous section `s : ℝ>0 → 𝕀_F` to `ideleNorm` is a closed topological embedding. -/
theorem isClosedEmbedding_of_ideleNorm_section {s : ℝ≥0ˣ → IdeleGroup (𝓞 F) F}
    (hcont : Continuous s) (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t) :
    Topology.IsClosedEmbedding s := by
  have hleft : Function.LeftInverse (ideleNorm (K := F)) s := hs
  exact hleft.isClosedEmbedding continuous_ideleNorm hcont

/-- Every continuous section `s : ℝ>0 → C_F` to `ideleClassNorm` is a closed topological
embedding. -/
theorem isClosedEmbedding_of_ideleClassNorm_section {s : ℝ≥0ˣ → IdeleClassGroup (𝓞 F) F}
    (hcont : Continuous s) (hs : ∀ t : ℝ≥0ˣ, ideleClassNorm (s t) = t) :
    Topology.IsClosedEmbedding s := by
  have hleft : Function.LeftInverse (ideleClassNorm (K := F)) s := hs
  exact hleft.isClosedEmbedding continuous_ideleClassNorm hcont

/-- **Homeomorphism splitting of `𝕀_F` along any continuous (not necessarily homomorphic)
section**: for any continuous map `s : ℝ>0 → 𝕀_F` with `‖s(t)‖_F = t`, the map
`(t, g₀) ↦ s(t) * g₀` is a homeomorphism `ℝ>0 × 𝕀_F¹ ≃ₜ 𝕀_F`. -/
def ideleGroupHomeomorphOfSection (s : ℝ≥0ˣ → IdeleGroup (𝓞 F) F)
    (hcont : Continuous s) (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t) :
    ℝ≥0ˣ × ideleNormOne F ≃ₜ IdeleGroup (𝓞 F) F where
  toFun p := s p.1 * p.2.1
  invFun g :=
    (ideleNorm g,
      ⟨g * (s (ideleNorm g))⁻¹, by
        rw [mem_ideleNormOne_iff, map_mul, map_inv, hs, mul_inv_cancel]⟩)
  left_inv p := by
    rcases p with ⟨t, g₀⟩
    have ht : ideleNorm (s t * g₀.1) = t := by
      rw [map_mul, hs, ideleNorm_coe_ideleNormOne, mul_one]
    ext : 1
    · exact ht
    · apply Subtype.ext
      dsimp only
      rw [ht, mul_right_comm, mul_inv_cancel, one_mul]
  right_inv g := by
    dsimp only
    rw [mul_comm (s (ideleNorm g)), inv_mul_cancel_right]
  continuous_toFun :=
    (hcont.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun :=
    have hsub : Continuous fun g : IdeleGroup (𝓞 F) F ↦ g * (s (ideleNorm g))⁻¹ :=
      continuous_id.mul (continuous_inv.comp (hcont.comp continuous_ideleNorm))
    continuous_ideleNorm.prodMk <|
      hsub.subtype_mk fun g ↦ by
        rw [mem_ideleNormOne_iff, map_mul, map_inv, hs, mul_inv_cancel]

/-- Forward evaluation of `ideleGroupHomeomorphOfSection`: `(t, g₀) ↦ s(t) * g₀`. -/
@[simp]
theorem ideleGroupHomeomorphOfSection_apply (s : ℝ≥0ˣ → IdeleGroup (𝓞 F) F)
    (hcont : Continuous s) (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t)
    (t : ℝ≥0ˣ) (g₀ : ideleNormOne F) :
    ideleGroupHomeomorphOfSection F s hcont hs (t, g₀) = s t * g₀.1 :=
  (rfl)

/-- First coordinate of `(ideleGroupHomeomorphOfSection F s hcont hs).symm g`. -/
@[simp]
theorem ideleGroupHomeomorphOfSection_symm_fst (s : ℝ≥0ˣ → IdeleGroup (𝓞 F) F)
    (hcont : Continuous s) (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t)
    (g : IdeleGroup (𝓞 F) F) :
    ((ideleGroupHomeomorphOfSection F s hcont hs).symm g).1 = ideleNorm g :=
  (rfl)

/-- Second coordinate of `(ideleGroupHomeomorphOfSection F s hcont hs).symm g`. -/
@[simp]
theorem coe_ideleGroupHomeomorphOfSection_symm_snd (s : ℝ≥0ˣ → IdeleGroup (𝓞 F) F)
    (hcont : Continuous s) (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t)
    (g : IdeleGroup (𝓞 F) F) :
    (((ideleGroupHomeomorphOfSection F s hcont hs).symm g).2 : IdeleGroup (𝓞 F) F) =
      g * (s (ideleNorm g))⁻¹ :=
  (rfl)

/-- **General splitting of `𝕀_F` along any continuous homomorphic section**: for any continuous
homomorphic section `s : ℝ>0 →ₜ* 𝕀_F` to the idelic norm, the continuous homomorphism
`θ_{F, s} : ℝ>0 × 𝕀_F¹ ≃ₜ* 𝕀_F` defined by `θ_{F, s}(t, g₀) = s(t) * g₀` is an isomorphism of
Hausdorff locally compact abelian groups. -/
def ideleGroupSplitOfSection (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t) :
    ℝ≥0ˣ × ideleNormOne F ≃ₜ* IdeleGroup (𝓞 F) F where
  toEquiv := (ideleGroupHomeomorphOfSection F s s.continuous hs).toEquiv
  map_mul' a b := by
    change s (a * b).1 * ((a * b).2 : IdeleGroup (𝓞 F) F) =
      (s a.1 * a.2.1) * (s b.1 * b.2.1)
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
    ac_rfl
  continuous_toFun := (ideleGroupHomeomorphOfSection F s s.continuous hs).continuous
  continuous_invFun := (ideleGroupHomeomorphOfSection F s s.continuous hs).symm.continuous

/-- Explicit forward formula for `ideleGroupSplitOfSection`: `θ_{F, s}(t, g₀) = s(t) * g₀`. -/
@[simp]
theorem ideleGroupSplitOfSection_apply (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t)
    (t : ℝ≥0ˣ) (g₀ : ideleNormOne F) :
    ideleGroupSplitOfSection F s hs (t, g₀) = s t * g₀.1 :=
  (rfl)

/-- The first coordinate of the inverse of `ideleGroupSplitOfSection` is `ideleNorm`. -/
@[simp]
theorem ideleGroupSplitOfSection_symm_fst (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t) (g : IdeleGroup (𝓞 F) F) :
    ((ideleGroupSplitOfSection F s hs).symm g).1 = ideleNorm g :=
  (rfl)

/-- The second coordinate of the inverse of `ideleGroupSplitOfSection` is `g * (s ‖g‖)⁻¹`. -/
@[simp]
theorem coe_ideleGroupSplitOfSection_symm_snd (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t) (g : IdeleGroup (𝓞 F) F) :
    (((ideleGroupSplitOfSection F s hs).symm g).2 : IdeleGroup (𝓞 F) F) =
      g * (s (ideleNorm g))⁻¹ :=
  (rfl)

/-- Under `ideleGroupSplitOfSection`, the idelic norm is projection onto `ℝ>0`. -/
theorem ideleNorm_ideleGroupSplitOfSection (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t)
    (t : ℝ≥0ˣ) (g₀ : ideleNormOne F) :
    ideleNorm (ideleGroupSplitOfSection F s hs (t, g₀)) = t := by
  simp [hs]

/-- **Idele-class splitting along any continuous homomorphic section**: for any continuous
homomorphic section `s : ℝ>0 →ₜ* C_F` to `ideleClassNorm`, the map `(t, c₀) ↦ s(t) * c₀` is an
isomorphism of Hausdorff locally compact abelian groups `ℝ>0 × C_F¹ ≃ₜ* C_F`. -/
def ideleClassGroupSplitOfSection (s : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleClassNorm (s t) = t) :
    ℝ≥0ˣ × IdeleClassGroup.normOne F ≃ₜ* IdeleClassGroup (𝓞 F) F where
  toFun p := s p.1 * p.2.1
  invFun c :=
    (ideleClassNorm c,
      ⟨c * (s (ideleClassNorm c))⁻¹, by
        rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv, hs, mul_inv_cancel]⟩)
  left_inv p := by
    rcases p with ⟨t, c₀⟩
    have ht : ideleClassNorm (s t * c₀.1) = t := by
      rw [map_mul, hs, ideleClassNorm_coe_normOne, mul_one]
    ext : 1
    · exact ht
    · apply Subtype.ext
      dsimp only
      rw [ht, mul_right_comm, mul_inv_cancel, one_mul]
  right_inv c := by
    dsimp only
    rw [mul_comm (s (ideleClassNorm c)), inv_mul_cancel_right]
  map_mul' a b := by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
    ac_rfl
  continuous_toFun :=
    (s.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun :=
    have hsub : Continuous fun c : IdeleClassGroup (𝓞 F) F ↦ c * (s (ideleClassNorm c))⁻¹ :=
      continuous_id.mul (continuous_inv.comp (s.continuous.comp continuous_ideleClassNorm))
    continuous_ideleClassNorm.prodMk <|
      hsub.subtype_mk fun c ↦ by
        rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv, hs, mul_inv_cancel]

/-- Explicit forward formula for `ideleClassGroupSplitOfSection`: `(t, c₀) ↦ s(t) * c₀`. -/
@[simp]
theorem ideleClassGroupSplitOfSection_apply (s : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleClassNorm (s t) = t) (t : ℝ≥0ˣ) (c₀ : IdeleClassGroup.normOne F) :
    ideleClassGroupSplitOfSection F s hs (t, c₀) = s t * c₀.1 :=
  (rfl)

/-- The first coordinate of the inverse of `ideleClassGroupSplitOfSection` is `ideleClassNorm`. -/
@[simp]
theorem ideleClassGroupSplitOfSection_symm_fst (s : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleClassNorm (s t) = t) (c : IdeleClassGroup (𝓞 F) F) :
    ((ideleClassGroupSplitOfSection F s hs).symm c).1 = ideleClassNorm c :=
  (rfl)

/-- The second coordinate of the inverse of `ideleClassGroupSplitOfSection` is
`c * (s ‖c‖)⁻¹`. -/
@[simp]
theorem coe_ideleClassGroupSplitOfSection_symm_snd (s : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleClassNorm (s t) = t) (c : IdeleClassGroup (𝓞 F) F) :
    (((ideleClassGroupSplitOfSection F s hs).symm c).2 : IdeleClassGroup (𝓞 F) F) =
      c * (s (ideleClassNorm c))⁻¹ :=
  (rfl)

/-- Under `ideleClassGroupSplitOfSection`, `ideleClassNorm` is projection onto `ℝ>0`. -/
theorem ideleClassNorm_ideleClassGroupSplitOfSection (s : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleClassNorm (s t) = t) (t : ℝ≥0ˣ) (c₀ : IdeleClassGroup.normOne F) :
    ideleClassNorm (ideleClassGroupSplitOfSection F s hs (t, c₀)) = t := by
  simp [hs, ideleClassNorm_coe_normOne]

/-- Any continuous homomorphic section `s : ℝ>0 →ₜ* 𝕀_F` to `ideleNorm` induces a continuous
homomorphic section `ℝ>0 →ₜ* C_F` to `ideleClassNorm` by composing with the quotient
homomorphism `𝕀_F → C_F`. -/
def ideleClassNormSectionOfIdeleNormSection (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F :=
  (Subgroup.quotientMkContinuousMonoidHom (IdeleGroup.principalSubgroup (𝓞 F) F)).comp s

/-- Evaluation of `ideleClassNormSectionOfIdeleNormSection`. -/
theorem ideleClassNormSectionOfIdeleNormSection_apply (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (t : ℝ≥0ˣ) :
    ideleClassNormSectionOfIdeleNormSection F s t = (s t : IdeleClassGroup (𝓞 F) F) := by
  simp [ideleClassNormSectionOfIdeleNormSection]

/-- The induced idele-class section is a right inverse to `ideleClassNorm`. -/
@[simp]
theorem ideleClassNorm_ideleClassNormSectionOfIdeleNormSection
    (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t) (t : ℝ≥0ˣ) :
    ideleClassNorm (ideleClassNormSectionOfIdeleNormSection F s t) = t := by
  rw [ideleClassNormSectionOfIdeleNormSection_apply, ideleClassNorm_mk, hs]

/-- For the single-place section `ideleNormSection F v₀`, the induced idele-class section coincides
with `TauCeti.GlobalNumberFields.ideleClassNormSection F v₀`. -/
@[simp]
theorem ideleClassNormSectionOfIdeleNormSection_ideleNormSection (v₀ : InfinitePlace F) :
    ideleClassNormSectionOfIdeleNormSection F (ideleNormSection F v₀) =
      ideleClassNormSection F v₀ := by
  ext t : 1
  rw [ideleClassNormSectionOfIdeleNormSection_apply, ideleClassNormSection_apply]

/-- Any continuous homomorphic section `s : ℝ>0 →ₜ* 𝕀_F` to `ideleNorm` induces a topological
group isomorphism `ℝ>0 × C_F¹ ≃ₜ* C_F` sending `(t, c₀)` to `[s(t)] * c₀`. -/
def ideleClassGroupSplitOfIdeleNormSection (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t) :
    ℝ≥0ˣ × IdeleClassGroup.normOne F ≃ₜ* IdeleClassGroup (𝓞 F) F :=
  ideleClassGroupSplitOfSection F (ideleClassNormSectionOfIdeleNormSection F s)
    (ideleClassNorm_ideleClassNormSectionOfIdeleNormSection F s hs)

/-- Forward evaluation of `ideleClassGroupSplitOfIdeleNormSection`. -/
@[simp]
theorem ideleClassGroupSplitOfIdeleNormSection_apply (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t) (t : ℝ≥0ˣ) (c₀ : IdeleClassGroup.normOne F) :
    ideleClassGroupSplitOfIdeleNormSection F s hs (t, c₀) =
      (s t : IdeleClassGroup (𝓞 F) F) * c₀.1 := by
  simp [ideleClassGroupSplitOfIdeleNormSection, ideleClassNormSectionOfIdeleNormSection_apply]

/-- The first coordinate of the inverse of `ideleClassGroupSplitOfIdeleNormSection` is
`ideleClassNorm`. -/
@[simp]
theorem ideleClassGroupSplitOfIdeleNormSection_symm_fst (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t) (c : IdeleClassGroup (𝓞 F) F) :
    ((ideleClassGroupSplitOfIdeleNormSection F s hs).symm c).1 = ideleClassNorm c :=
  (rfl)

/-- The second coordinate of the inverse of `ideleClassGroupSplitOfIdeleNormSection` is
`c * ([s ‖c‖])⁻¹`. -/
@[simp]
theorem coe_ideleClassGroupSplitOfIdeleNormSection_symm_snd (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t) (c : IdeleClassGroup (𝓞 F) F) :
    (((ideleClassGroupSplitOfIdeleNormSection F s hs).symm c).2 :
        IdeleClassGroup (𝓞 F) F) =
      c * ((s (ideleClassNorm c) : IdeleClassGroup (𝓞 F) F))⁻¹ := by
  simp [ideleClassGroupSplitOfIdeleNormSection, ideleClassNormSectionOfIdeleNormSection_apply]

/-- Under `ideleClassGroupSplitOfIdeleNormSection`, `ideleClassNorm` is projection onto `ℝ>0`. -/
theorem ideleClassNorm_ideleClassGroupSplitOfIdeleNormSection
    (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (hs : ∀ t : ℝ≥0ˣ, ideleNorm (s t) = t)
    (t : ℝ≥0ˣ) (c₀ : IdeleClassGroup.normOne F) :
    ideleClassNorm (ideleClassGroupSplitOfIdeleNormSection F s hs (t, c₀)) = t := by
  simp [ideleClassGroupSplitOfIdeleNormSection, hs, ideleClassNorm_coe_normOne]

end Splitting

/-! ### Comparisons, distinctness, and concrete number-field witnesses -/

section Comparisons

/-- On `ℚ`, the canonical section `s_ℚ`, the single-place section at `Rat.infinitePlace`, and the
diagonal section `s_{ℚ, δ}` all coincide with `ratCanonicalIdeleNormSection`. -/
theorem canonical_eq_place_eq_diagonal_rat :
    canonicalIdeleNormSection ℚ = ratCanonicalIdeleNormSection ∧
      ideleNormSection ℚ Rat.infinitePlace = ratCanonicalIdeleNormSection ∧
      diagonalIdeleNormSection ℚ = ratCanonicalIdeleNormSection := by
  refine ⟨?_, ?_, ?_⟩
  · ext t : 1
    refine IdeleGroup.ext (fun w ↦ Units.ext ?_) (fun v ↦ ?_)
    · rw [coe_ideleInfiniteCoord_canonicalIdeleNormSection,
        coe_ideleInfiniteCoord_ratCanonicalIdeleNormSection, Module.finrank_self]
      simp
    · simp
  · ext t : 1
    refine IdeleGroup.ext (fun w ↦ Units.ext ?_) (fun v ↦ ?_)
    · obtain rfl := Subsingleton.elim w Rat.infinitePlace
      rw [coe_ideleInfiniteCoord_ideleNormSection_self,
        coe_ideleInfiniteCoord_ratCanonicalIdeleNormSection, Rat.isReal_infinitePlace.mult_eq_one]
      simp
    · simp
  · ext t : 1
    refine IdeleGroup.ext (fun w ↦ Units.ext ?_) (fun v ↦ ?_)
    · obtain rfl := Subsingleton.elim w Rat.infinitePlace
      rw [coe_ideleInfiniteCoord_diagonalIdeleNormSection,
        coe_ideleInfiniteCoord_ratCanonicalIdeleNormSection, Rat.isReal_infinitePlace.mult_eq_one,
        InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ),
        InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)]
      simp
    · simp

/-- A number field `F` has more than one archimedean place if and only if `F` is neither of degree
`1` over `ℚ` nor an imaginary quadratic field (`[F : ℚ] = 2` and totally complex). -/
theorem one_lt_card_infinitePlace_iff (F : Type*) [Field F] [NumberField F] :
    1 < Fintype.card (InfinitePlace F) ↔
      ¬(Module.finrank ℚ F = 1 ∨ (Module.finrank ℚ F = 2 ∧ IsTotallyComplex F)) := by
  have hcard := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
  have hrank := InfinitePlace.card_add_two_mul_card_eq_rank F
  have hpos : 0 < Fintype.card (InfinitePlace F) := Fintype.card_pos
  rw [← NumberField.nrRealPlaces_eq_zero_iff (K := F)]
  omega

/-- **Exact characterization of `s_F = s_{F, δ}`**: for a number field `F`, the canonical section
`canonicalIdeleNormSection F` equals the diagonal section `diagonalIdeleNormSection F` if and only
if `F` is either totally real or totally complex. -/
theorem canonicalIdeleNormSection_eq_diagonalIdeleNormSection_iff
    (F : Type*) [Field F] [NumberField F] :
    canonicalIdeleNormSection F = diagonalIdeleNormSection F ↔
      IsTotallyReal F ∨ IsTotallyComplex F := by
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnReal, hnComp⟩
    have hc_ne : InfinitePlace.nrComplexPlaces F ≠ 0 :=
      mt (NumberField.nrComplexPlaces_eq_zero_iff (K := F)).mp hnReal
    rw [NumberField.isTotallyComplex_iff] at hnComp
    push Not at hnComp
    obtain ⟨v, hv_not_comp⟩ := hnComp
    have hv : v.IsReal := InfinitePlace.not_isComplex_iff_isReal.mp hv_not_comp
    let t₂ : ℝ≥0ˣ := Units.mk0 2 two_ne_zero
    have hv_eq := congrArg
      (fun x : IdeleGroup (𝓞 F) F ↦
        Completion.extensionEmbedding v (v.ideleInfiniteCoord x : v.Completion))
      (DFunLike.congr_fun heq t₂)
    simp only [coe_ideleInfiniteCoord_canonicalIdeleNormSection,
      coe_ideleInfiniteCoord_diagonalIdeleNormSection, Completion.extensionEmbedding_ofReal,
      hv.mult_eq_one, Nat.cast_one, one_mul] at hv_eq
    have hreal_eq :
        (2 : ℝ) ^ ((Module.finrank ℚ F : ℝ)⁻¹) =
          (2 : ℝ) ^
            (((InfinitePlace.nrRealPlaces F : ℝ) + InfinitePlace.nrComplexPlaces F)⁻¹) := by
      simpa [t₂] using Complex.ofReal_injective hv_eq
    have hexp := (Real.rpow_right_inj zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)).mp hreal_eq
    have hfin_eq :
        (Module.finrank ℚ F : ℝ) =
          (InfinitePlace.nrRealPlaces F : ℝ) + InfinitePlace.nrComplexPlaces F :=
      inv_inj.mp hexp
    have hnat :
        Module.finrank ℚ F = InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F := by
      exact_mod_cast hfin_eq
    have hrank := InfinitePlace.card_add_two_mul_card_eq_rank F
    omega
  · rintro (hR | hC)
    · ext t : 1
      refine IdeleGroup.ext (fun v ↦ Units.ext ?_) (fun v ↦ by simp)
      have hv : v.IsReal := hR.isReal v
      have hc0 : InfinitePlace.nrComplexPlaces F = 0 :=
        (NumberField.nrComplexPlaces_eq_zero_iff (K := F)).mpr hR
      have hfin : Module.finrank ℚ F = InfinitePlace.nrRealPlaces F := by
        have hrank := InfinitePlace.card_add_two_mul_card_eq_rank F
        omega
      rw [coe_ideleInfiniteCoord_canonicalIdeleNormSection,
        coe_ideleInfiniteCoord_diagonalIdeleNormSection, hv.mult_eq_one, hc0, hfin]
      simp
    · ext t : 1
      refine IdeleGroup.ext (fun v ↦ Units.ext ?_) (fun v ↦ by simp)
      have hv : v.IsComplex := hC.isComplex v
      have hr0 : InfinitePlace.nrRealPlaces F = 0 :=
        (NumberField.nrRealPlaces_eq_zero_iff (K := F)).mpr hC
      have hfin : Module.finrank ℚ F = 2 * InfinitePlace.nrComplexPlaces F := by
        have hrank := InfinitePlace.card_add_two_mul_card_eq_rank F
        omega
      rw [coe_ideleInfiniteCoord_canonicalIdeleNormSection,
        coe_ideleInfiniteCoord_diagonalIdeleNormSection, hv.mult_eq_two, hr0, hfin]
      push_cast
      simp

/-- Distinct archimedean places `v₀ ≠ v₁` of `F` induce distinct continuous sections
`ideleNormSection F v₀ ≠ ideleNormSection F v₁`. -/
theorem ideleNormSection_ne_of_ne {F : Type*} [Field F] [NumberField F]
    {v₀ v₁ : InfinitePlace F} (hne : v₀ ≠ v₁) :
    ideleNormSection F v₀ ≠ ideleNormSection F v₁ := by
  intro heq
  let t₂ : ℝ≥0ˣ := Units.mk0 2 two_ne_zero
  have hv := congrArg
    (fun x : IdeleGroup (𝓞 F) F ↦
      Completion.extensionEmbedding v₀ (v₀.ideleInfiniteCoord x : v₀.Completion))
    (DFunLike.congr_fun heq t₂)
  rw [coe_ideleInfiniteCoord_ideleNormSection_self,
    ideleInfiniteCoord_ideleNormSection_of_ne F hne, Units.val_one, map_one,
    Completion.extensionEmbedding_ofReal] at hv
  have hreal : (2 : ℝ) ^ ((v₀.mult : ℝ)⁻¹) = 1 := by
    simpa [t₂] using Complex.ofReal_injective hv
  have hgt : (1 : ℝ) < (2 : ℝ) ^ ((v₀.mult : ℝ)⁻¹) :=
    Real.one_lt_rpow (by norm_num) (inv_pos.mpr (Nat.cast_pos.mpr v₀.mult_pos))
  linarith

/-- Whenever `F` has another archimedean place `v₁ ≠ v₀`, the single-place section
`ideleNormSection F v₀` differs from both `canonicalIdeleNormSection F` and
`diagonalIdeleNormSection F`. -/
theorem ideleNormSection_ne_canonical_and_diagonal_of_ne {F : Type*} [Field F] [NumberField F]
    {v₀ v₁ : InfinitePlace F} (hne : v₀ ≠ v₁) :
    ideleNormSection F v₀ ≠ canonicalIdeleNormSection F ∧
      ideleNormSection F v₀ ≠ diagonalIdeleNormSection F := by
  let t₂ : ℝ≥0ˣ := Units.mk0 2 two_ne_zero
  constructor
  · intro heq
    have hv := congrArg
      (fun x : IdeleGroup (𝓞 F) F ↦
        Completion.extensionEmbedding v₁ (v₁.ideleInfiniteCoord x : v₁.Completion))
      (DFunLike.congr_fun heq t₂)
    rw [ideleInfiniteCoord_ideleNormSection_of_ne F hne.symm, Units.val_one, map_one,
      coe_ideleInfiniteCoord_canonicalIdeleNormSection,
      Completion.extensionEmbedding_ofReal] at hv
    have hreal : (1 : ℝ) = (2 : ℝ) ^ ((Module.finrank ℚ F : ℝ)⁻¹) := by
      simpa [t₂] using Complex.ofReal_injective hv
    have hgt : (1 : ℝ) < (2 : ℝ) ^ ((Module.finrank ℚ F : ℝ)⁻¹) :=
      Real.one_lt_rpow (by norm_num) (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
    linarith
  · intro heq
    have hv := congrArg
      (fun x : IdeleGroup (𝓞 F) F ↦
        Completion.extensionEmbedding v₁ (v₁.ideleInfiniteCoord x : v₁.Completion))
      (DFunLike.congr_fun heq t₂)
    rw [ideleInfiniteCoord_ideleNormSection_of_ne F hne.symm, Units.val_one, map_one,
      coe_ideleInfiniteCoord_diagonalIdeleNormSection,
      Completion.extensionEmbedding_ofReal] at hv
    let d : ℝ :=
      v₁.mult * (InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F)
    have hreal : (1 : ℝ) = (2 : ℝ) ^ (d⁻¹) := by
      simpa [t₂, d] using Complex.ofReal_injective hv
    have hcard_pos : 0 < InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F := by
      rw [← InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F]
      exact Fintype.card_pos
    have hpos : 0 < d :=
      mul_pos (Nat.cast_pos.mpr v₁.mult_pos) (by exact_mod_cast hcard_pos)
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (d⁻¹) :=
      Real.one_lt_rpow (by norm_num) (inv_pos.mpr hpos)
    linarith

/-- Any number field `F` of mixed signature (neither totally real nor totally complex) admits
both a real place `v₀` and a complex place `v₁`, yielding four pairwise distinct continuous
homomorphic sections `s_{F, v₀}`, `s_{F, v₁}`, `s_F`, and `s_{F, δ}`. -/
theorem exists_four_distinct_ideleNormSections_of_mixed (F : Type*) [Field F] [NumberField F]
    (hR : ¬ IsTotallyReal F) (hC : ¬ IsTotallyComplex F) :
    ∃ v₀ v₁ : InfinitePlace F,
      v₀.IsReal ∧ v₁.IsComplex ∧ v₀ ≠ v₁ ∧
        ideleNormSection F v₀ ≠ ideleNormSection F v₁ ∧
        ideleNormSection F v₀ ≠ canonicalIdeleNormSection F ∧
        ideleNormSection F v₀ ≠ diagonalIdeleNormSection F ∧
        ideleNormSection F v₁ ≠ canonicalIdeleNormSection F ∧
        ideleNormSection F v₁ ≠ diagonalIdeleNormSection F ∧
        canonicalIdeleNormSection F ≠ diagonalIdeleNormSection F := by
  have hR' := hR
  have hC' := hC
  rw [NumberField.isTotallyReal_iff] at hR'
  push Not at hR'
  obtain ⟨v₁, hv₁⟩ := hR'
  rw [NumberField.isTotallyComplex_iff] at hC'
  push Not at hC'
  obtain ⟨v₀, hv₀⟩ := hC'
  have hv₀_real : v₀.IsReal := InfinitePlace.not_isComplex_iff_isReal.mp hv₀
  have hv₁_comp : v₁.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv₁
  have hne : v₀ ≠ v₁ := fun h ↦ hv₁ (h ▸ hv₀_real)
  have hcan_diag : canonicalIdeleNormSection F ≠ diagonalIdeleNormSection F :=
    mt (canonicalIdeleNormSection_eq_diagonalIdeleNormSection_iff F).mp (not_or.mpr ⟨hR, hC⟩)
  exact ⟨v₀, v₁, hv₀_real, hv₁_comp, hne, ideleNormSection_ne_of_ne hne,
    (ideleNormSection_ne_canonical_and_diagonal_of_ne hne).1,
    (ideleNormSection_ne_canonical_and_diagonal_of_ne hne).2,
    (ideleNormSection_ne_canonical_and_diagonal_of_ne hne.symm).1,
    (ideleNormSection_ne_canonical_and_diagonal_of_ne hne.symm).2,
    hcan_diag⟩

/-- Concrete non-vacuity check on the degree-`4` cyclotomic number field `CyclotomicField 5 ℚ`:
it has distinct archimedean places `v₀ ≠ v₁`, giving pairwise distinct continuous homomorphic
sections `ideleNormSection _ v₀`, `ideleNormSection _ v₁`, and `canonicalIdeleNormSection _`,
together with `ideleNormSection _ v₀ ≠ diagonalIdeleNormSection _` (each inducing a splitting via
`ideleGroupSplitOfSection`). -/
theorem exists_distinct_ideleNormSections_cyclotomicField_five :
    ∃ v₀ v₁ : InfinitePlace (CyclotomicField 5 ℚ),
      v₀ ≠ v₁ ∧
        ideleNormSection (CyclotomicField 5 ℚ) v₀ ≠ ideleNormSection (CyclotomicField 5 ℚ) v₁ ∧
        ideleNormSection (CyclotomicField 5 ℚ) v₀ ≠
          canonicalIdeleNormSection (CyclotomicField 5 ℚ) ∧
        ideleNormSection (CyclotomicField 5 ℚ) v₁ ≠
          canonicalIdeleNormSection (CyclotomicField 5 ℚ) ∧
        ideleNormSection (CyclotomicField 5 ℚ) v₀ ≠
          diagonalIdeleNormSection (CyclotomicField 5 ℚ) := by
  have instCyc : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  have hfin : Module.finrank ℚ (CyclotomicField 5 ℚ) = 4 := by
    rw [IsCyclotomicExtension.finrank (n := 5) (CyclotomicField 5 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5))]
    decide
  have hcard : 1 < Fintype.card (InfinitePlace (CyclotomicField 5 ℚ)) := by
    rw [one_lt_card_infinitePlace_iff, hfin]
    omega
  obtain ⟨v₀, v₁, hne⟩ := Fintype.exists_pair_of_one_lt_card hcard
  exact ⟨v₀, v₁, hne, ideleNormSection_ne_of_ne hne,
    (ideleNormSection_ne_canonical_and_diagonal_of_ne hne).1,
    (ideleNormSection_ne_canonical_and_diagonal_of_ne hne.symm).1,
    (ideleNormSection_ne_canonical_and_diagonal_of_ne hne).2⟩

/-- Concrete non-vacuity check on the mixed-signature cubic number field
`ℚ(∛2) ≃ₐ[ℚ] AdjoinRoot (X^3 - 2)` (`r₁ = 1`, `r₂ = 1`): it is neither totally real nor totally
complex, and exhibits a real place `v₀` and a complex place `v₁` such that all four sections
`ideleNormSection _ v₀`, `ideleNormSection _ v₁`, `canonicalIdeleNormSection _`, and
`diagonalIdeleNormSection _` are pairwise distinct. -/
theorem exists_four_distinct_ideleNormSections_cubic :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      Nonempty (F ≃ₐ[ℚ] AdjoinRoot (Polynomial.X ^ 3 - Polynomial.C 2 : Polynomial ℚ)) ∧
        Module.finrank ℚ F = 3 ∧
        InfinitePlace.nrRealPlaces F = 1 ∧ InfinitePlace.nrComplexPlaces F = 1 ∧
        ¬ IsTotallyReal F ∧ ¬ IsTotallyComplex F ∧
        ∃ v₀ v₁ : InfinitePlace F,
          v₀.IsReal ∧ v₁.IsComplex ∧ v₀ ≠ v₁ ∧
          ideleNormSection F v₀ ≠ ideleNormSection F v₁ ∧
          ideleNormSection F v₀ ≠ canonicalIdeleNormSection F ∧
          ideleNormSection F v₀ ≠ diagonalIdeleNormSection F ∧
          ideleNormSection F v₁ ≠ canonicalIdeleNormSection F ∧
          ideleNormSection F v₁ ≠ diagonalIdeleNormSection F ∧
          canonicalIdeleNormSection F ≠ diagonalIdeleNormSection F := by
  let pℤ : Polynomial ℤ := Polynomial.X ^ 3 - Polynomial.C 2
  have hpℤ_monic : pℤ.Monic := Polynomial.monic_X_pow_sub_C 2 (by decide)
  have hpℤ_prim : pℤ.IsPrimitive := hpℤ_monic.isPrimitive
  have hpℤ_deg : pℤ.natDegree = 3 := by
    dsimp only [pℤ]
    rw [Polynomial.natDegree_X_pow_sub_C]
  have hpℤ_eis : pℤ.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hpℤ_monic.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro n hn
      rw [hpℤ_deg] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp [pℤ]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [pℤ]
  have hprime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  have hpℤ_irr : Irreducible pℤ :=
    hpℤ_eis.irreducible hprime hpℤ_prim (by rw [hpℤ_deg]; decide)
  let pℚ : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.C 2
  have hpℚ_map : pℤ.map (Int.castRingHom ℚ) = pℚ := by
    dsimp only [pℤ, pℚ]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    norm_num
  have hpℚ_irr : Irreducible pℚ := by
    have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hpℤ_prim).mp hpℤ_irr
    rwa [hpℚ_map] at h
  have instIrr : Fact (Irreducible pℚ) := ⟨hpℚ_irr⟩
  let F := AdjoinRoot pℚ
  have instChar : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have hpℚ_ne : pℚ ≠ 0 := hpℚ_irr.ne_zero
  have instFinDim : FiniteDimensional ℚ F := (AdjoinRoot.powerBasis hpℚ_ne).finite
  have instNF : NumberField F := ⟨⟩
  have hfin : Module.finrank ℚ F = 3 := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hpℚ_ne), AdjoinRoot.powerBasis_dim hpℚ_ne]
    dsimp only [pℚ]
    rw [Polynomial.natDegree_X_pow_sub_C]
  let r : ℝ := (2 : ℝ) ^ ((3 : ℝ)⁻¹)
  have hr3 : r ^ 3 = 2 := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hr_eval : pℚ.eval₂ (algebraMap ℚ ℝ) r = 0 := by
    simp [pℚ, hr3]
  let φℝ : F →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) r hr_eval
  let φℂ : F →+* ℂ := Complex.ofRealHom.comp φℝ
  let vReal : InfinitePlace F := InfinitePlace.mk φℂ
  have hvReal : vReal.IsReal := by
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
    exact AdjoinRoot.ringHom_ext (by ext; simp [φℂ]) (by simp [φℂ])
  have hnComp : ¬ IsTotallyComplex F := fun hC ↦
    InfinitePlace.not_isReal_iff_isComplex.mpr (hC.isComplex vReal) hvReal
  let ω : ℂ := Complex.exp (↑(2 * Real.pi / 3) * Complex.I)
  let z : ℂ := (r : ℂ) * ω
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have hmul : (3 : ℕ) * (↑(2 * Real.pi / 3) * Complex.I) = 2 * ↑Real.pi * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hz3 : z ^ 3 = 2 := by
    dsimp only [z]
    rw [mul_pow, hω3, mul_one, ← Complex.ofReal_pow, hr3]
    norm_num
  have hz_eval : pℚ.eval₂ (algebraMap ℚ ℂ) z = 0 := by
    simp [pℚ, hz3]
  let ψ : F →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) z hz_eval
  let vComp : InfinitePlace F := InfinitePlace.mk ψ
  have hvComp_not_real : ¬ vComp.IsReal := by
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
    intro hstar
    have hz_star := congrArg (fun f : F →+* ℂ ↦ (f (AdjoinRoot.root pℚ)).im) hstar
    dsimp only [ψ] at hz_star
    rw [RingHom.star_apply, AdjoinRoot.lift_root] at hz_star
    have him : z.im = r * Real.sin (2 * Real.pi / 3) := by
      dsimp only [z, ω]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
    have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hz_im_pos : 0 < z.im := him ▸ mul_pos hr_pos hsin_pos
    simp only [Complex.star_def, Complex.conj_im] at hz_star
    linarith
  have hnReal : ¬ IsTotallyReal F := fun hR ↦ hvComp_not_real (hR.isReal vComp)
  have hr1_ne : InfinitePlace.nrRealPlaces F ≠ 0 :=
    mt (NumberField.nrRealPlaces_eq_zero_iff (K := F)).mp hnComp
  have hr2_ne : InfinitePlace.nrComplexPlaces F ≠ 0 :=
    mt (NumberField.nrComplexPlaces_eq_zero_iff (K := F)).mp hnReal
  have hrank : InfinitePlace.nrRealPlaces F + 2 * InfinitePlace.nrComplexPlaces F =
      Module.finrank ℚ F :=
    InfinitePlace.card_add_two_mul_card_eq_rank F
  have hr1 : InfinitePlace.nrRealPlaces F = 1 := by omega
  have hr2 : InfinitePlace.nrComplexPlaces F = 1 := by omega
  refine ⟨F, inferInstance, inferInstance, ⟨AlgEquiv.refl⟩, hfin, hr1, hr2, hnReal, hnComp,
    exists_four_distinct_ideleNormSections_of_mixed F hnReal hnComp⟩

end Comparisons

end GlobalNumberFields
