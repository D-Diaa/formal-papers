/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenShapiroCocycle
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.RadicalNormBound
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.FittingIdeal.Extension

import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport

/-!
# Unramified Locally-Trivial Selmer Structures and DVR Fitting-Length Helpers

Develops canonical Galois-stable $S$-unramified locally-trivial `SelmerStructure`s on
`galDivisibleTateH1`, the involution-odd `Gal(E/ℚ)`-action `galConjPlusSelmerHom` on
`plusSelmerSubmodule`, the tempered genus-$2$ spinor trace predicate `IsTemperedSpinorTrace`, and
elementary DVR Fitting-ideal / finite-length cardinality identities
(`dvr_fittingIdeal_zero_eq_maximalIdeal_pow`, `local_natCard_eq_residue_pow_length`,
`padicInt_natCard_quot_maximalIdeal`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open IsDedekindDomain IsDiscreteValuationRing NumberField ValuativeRel
open TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.RadicalNormBound
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenShapiroCocycle
open scoped BigOperators IsMulCommutative NumberField Pointwise TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

namespace UnramifiedSelmerBase

section UnramifiedLocallyTrivialSelmerSection

/-- The canonical inertia subgroup $I_v \le G_{E_v}$ of the adic completion `v.adicCompletion E`
of a number field `E` at a height-one prime `v`. -/
@[expose]
def placeInertiaSubgroup (E : Type*) [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) :
    Subgroup (Field.absoluteGaloisGroup (v.adicCompletion E)) :=
  let _ : Finite (𝓞 E ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  TauCeti.inertiaSubgroup (v.adicCompletion E)

/-- **Canonical $S$-Unramified Locally-Trivial `SelmerStructure` on `galDivisibleTateH1`**:
for any number field `E`, prime `ℓ`, set of finite places `S : Set (HeightOneSpectrum (𝓞 E))`,
and integer twist `j : ℤ`, localizes `galDivisibleTateH1 ℓ E j` to every completion
`v.adicCompletion E`, imposing local triviality `⊥` at all `v ∈ S` and the unramified inertia
kernel `ker(explicitRes1 (placeInertiaSubgroup E v))` at all `v ∉ S`. -/
@[expose]
def unramifiedLocallyTrivialSelmer.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E]
    [NumberField E] (S : Set (HeightOneSpectrum (𝓞 E))) (j : ℤ) :
    SelmerStructure (Field.absoluteGaloisGroup E)
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) j)
      (fun v : HeightOneSpectrum (𝓞 E) ↦ Field.absoluteGaloisGroup (v.adicCompletion E))
      (fun v : HeightOneSpectrum (𝓞 E) ↦
        DivisibleTateTwist ℓ
          (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E)) j) where
  groupHom v := Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E))
  coeffHom _ := { toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  continuous_coeffHom _ := continuous_of_discreteTopology
  coeffHom_smul v h x := DivisibleTateTwist.ext <| by
    change (((continuousLocalCyclotomicCharacter ℓ E
        (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) h) ^ j :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ])) • x.val =
      (((continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E) h ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) • x.val
    rw [continuousLocalCyclotomicCharacter_apply, continuousLocalCyclotomicCharacter_apply,
      localCyclotomicCharacter_map]
  localCondition v := by
    classical
    exact if v ∈ S then ⊥ else (explicitRes1 (Field.absoluteGaloisGroup (v.adicCompletion E))
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E)) j)
      (placeInertiaSubgroup E v)).ker

/-- Evaluation of the localization group homomorphism of `unramifiedLocallyTrivialSelmer`. -/
@[simp]
theorem unramifiedLocallyTrivialSelmer_groupHom.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E]
    [NumberField E] (S : Set (HeightOneSpectrum (𝓞 E))) (j : ℤ) (v : HeightOneSpectrum (𝓞 E)) :
    (unramifiedLocallyTrivialSelmer ℓ E S j).groupHom v =
      Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) := rfl

/-- At every place `v ∈ S`, the local condition of `unramifiedLocallyTrivialSelmer` is `⊥`. -/
@[simp]
theorem unramifiedLocallyTrivialSelmer_localCondition_of_mem.{u} (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type u) [Field E] [NumberField E] {S : Set (HeightOneSpectrum (𝓞 E))} (j : ℤ)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∈ S) :
    (unramifiedLocallyTrivialSelmer ℓ E S j).localCondition v = ⊥ := by
  classical
  change (if v ∈ S then ⊥ else _) = ⊥
  simp only [hv, ↓reduceIte]

/-- At every place `v ∉ S`, the local condition of `unramifiedLocallyTrivialSelmer` is the
unramified inertia kernel `ker(explicitRes1 (placeInertiaSubgroup E v))`. -/
@[simp]
theorem unramifiedLocallyTrivialSelmer_localCondition_of_notMem.{u} (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type u) [Field E] [NumberField E] {S : Set (HeightOneSpectrum (𝓞 E))} (j : ℤ)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ S) :
    (unramifiedLocallyTrivialSelmer ℓ E S j).localCondition v =
      (explicitRes1 (Field.absoluteGaloisGroup (v.adicCompletion E))
        (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E)) j)
        (placeInertiaSubgroup E v)).ker := by
  classical
  change (if v ∈ S then ⊥ else _) = _
  simp only [hv, ↓reduceIte]

/-- **Automatic `ℤ_[ℓ]`-Scalar Closure of `unramifiedLocallyTrivialSelmer`**: for any set of
places `S` and any twist `j : ℤ`, `(unramifiedLocallyTrivialSelmer ℓ E S j).selmerGroup` is closed
under scalar multiplication by `ℤ_[ℓ]`. -/
theorem unramifiedLocallyTrivialSelmer_smul_mem.{u} (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type u) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (j : ℤ)
    (z : ℤ_[ℓ]) (x : galDivisibleTateH1 ℓ E j)
    (hx : x ∈ (unramifiedLocallyTrivialSelmer ℓ E S j).selmerGroup) :
    z • x ∈ (unramifiedLocallyTrivialSelmer ℓ E S j).selmerGroup := by
  rw [SelmerStructure.mem_selmerGroup_iff] at hx ⊢
  intro v
  let 𝓕 := unramifiedLocallyTrivialSelmer ℓ E S j
  let locLin := explicitLinearMap1 (R := ℤ_[ℓ]) (𝓕.groupHom v)
    ({ toFun := fun m ↦ ⟨m.val⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) j →ₗ[ℤ_[ℓ]]
        DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E)) j)
    (𝓕.coeffHom_smul v)
  have hloc_eq : ∀ y : galDivisibleTateH1 ℓ E j, 𝓕.localization v y = locLin y := fun y ↦ by
    rw [SelmerStructure.localization_eq_explicitMap1]; rfl
  by_cases hv : v ∈ S
  · have hx0 : 𝓕.localization v x = 0 := by
      have hmem := hx v
      rwa [unramifiedLocallyTrivialSelmer_localCondition_of_mem ℓ E j hv,
        AddSubgroup.mem_bot] at hmem
    rw [unramifiedLocallyTrivialSelmer_localCondition_of_mem ℓ E j hv, AddSubgroup.mem_bot,
      hloc_eq, map_smul, ← hloc_eq, hx0, smul_zero]
  · have hx0 : explicitRes1 (Field.absoluteGaloisGroup (v.adicCompletion E))
        (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E)) j)
        (placeInertiaSubgroup E v) (𝓕.localization v x) = 0 := by
      have hmem := hx v
      rwa [unramifiedLocallyTrivialSelmer_localCondition_of_notMem ℓ E j hv,
        AddMonoidHom.mem_ker] at hmem
    rw [unramifiedLocallyTrivialSelmer_localCondition_of_notMem ℓ E j hv, AddMonoidHom.mem_ker]
    let _ := moduleH1Discrete ℤ_[ℓ] (Field.absoluteGaloisGroup (v.adicCompletion E))
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E)) j)
    let _ := moduleH1Discrete ℤ_[ℓ] (placeInertiaSubgroup E v)
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E)) j)
    let resLin := explicitLinearMap1 (R := ℤ_[ℓ])
      (ContinuousMonoidHom.subgroupSubtype (placeInertiaSubgroup E v))
      (LinearMap.id :
        DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E)) j →ₗ[ℤ_[ℓ]]
          _) (fun _ _ ↦ rfl)
    have hres_eq : ∀ y, explicitRes1 (Field.absoluteGaloisGroup (v.adicCompletion E))
        (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E)) j)
        (placeInertiaSubgroup E v) y = resLin y := fun y ↦ by
      rw [explicitRes1_eq_explicitMap1]; rfl
    rw [hloc_eq, map_smul, hres_eq, map_smul, ← hres_eq, ← hloc_eq, hx0, smul_zero]

private theorem exists_ringHom_intertwine_map {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ∃ φ : AlgebraicClosure K →+* AlgebraicClosure L,
      (∀ a : K, φ (algebraMap K (AlgebraicClosure K) a) =
        algebraMap L (AlgebraicClosure L) (f a)) ∧
      (∀ (g : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        φ (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
          (Field.absoluteGaloisGroup.map f g) x) =
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g (φ x)) := by
  let _ : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  exact ⟨g.toRingHom, fun a ↦ g.commutes a, fun h x ↦
    absoluteGaloisGroup_mapOfAlgebra_commutes K L h x⟩

private theorem exists_ringEquiv_intertwine_map {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    ∃ Φ : AlgebraicClosure K ≃+* AlgebraicClosure L,
      (∀ a : K, Φ (algebraMap K (AlgebraicClosure K) a) =
        algebraMap L (AlgebraicClosure L) (e a)) ∧
      (∀ (g : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        Φ (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
          (Field.absoluteGaloisGroup.map e.toRingHom g) x) =
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g (Φ x)) := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  have _ : Algebra.IsIntegral K L := Algebra.isIntegral_of_surjective e.surjective
  have _ : Algebra.IsIntegral K (AlgebraicClosure L) := Algebra.IsIntegral.trans L
  have _ : Algebra.IsIntegral (AlgebraicClosure K) (AlgebraicClosure L) :=
    Algebra.IsIntegral.tower_top K
  exact ⟨RingEquiv.ofBijective g.toRingHom IsAlgClosed.algebraMap_bijective_of_isIntegral,
    fun a ↦ g.commutes a, fun h x ↦ absoluteGaloisGroup_mapOfAlgebra_commutes K L h x⟩

private theorem map_placeInertiaSubgroup_le_of_ringEquiv.{u}
    (E : Type u) [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E)
    (v w : HeightOneSpectrum (𝓞 E)) (hvw : v.asIdeal = σ • w.asIdeal)
    (hval : ∀ x : E, v.valuation E (σ x) = w.valuation E x) :
    (placeInertiaSubgroup E v).map
      (Field.absoluteGaloisGroup.map
        (HeightOneSpectrum.adicCompletionCongr w v σ.toRingEquiv hval).toRingHom).toMonoidHom ≤
      placeInertiaSubgroup E w := by
  let e_wv := HeightOneSpectrum.adicCompletionCongr w v σ.toRingEquiv hval
  let _ : Finite (𝓞 E ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Finite (𝓞 E ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let e_σ : 𝓞 E ≃+* 𝓞 E := MulSemiringAction.toRingEquiv (E ≃ₐ[ℚ] E) (𝓞 E) σ
  have hmap : v.asIdeal = Ideal.map (e_σ : 𝓞 E →+* 𝓞 E) w.asIdeal := by
    rw [hvw, Ideal.pointwise_smul_def]; rfl
  let e_res : 𝓀[w.adicCompletion E] ≃+* 𝓀[v.adicCompletion E] :=
    (w.residueFieldEquivAdicCompletion (K := E)).symm.trans
      ((Ideal.quotientEquiv w.asIdeal v.asIdeal e_σ hmap).trans
        (v.residueFieldEquivAdicCompletion (K := E)))
  have hcard : Nat.card 𝓀[w.adicCompletion E] = Nat.card 𝓀[v.adicCompletion E] :=
    Nat.card_congr e_res.toEquiv
  obtain ⟨Φ, _, hΦ_int⟩ := exists_ringEquiv_intertwine_map e_wv
  rintro _ ⟨h, hh, rfl⟩
  change Field.absoluteGaloisGroup.map e_wv.toRingHom h ∈
    TauCeti.inertiaSubgroup (w.adicCompletion E)
  rw [TauCeti.mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self]
  intro z f hf hz
  have hΦz : (Φ z) ^ Nat.card 𝓀[v.adicCompletion E] ^ f = Φ z := by rw [← hcard, ← map_pow, hz]
  exact Φ.injective ((hΦ_int h z).trans
    (TauCeti.mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mp hh (Φ z) f hf hΦz))

/-- **Full `Gal(E/ℚ)`-Conjugation Invariance of `unramifiedLocallyTrivialSelmer`**: for any
`Gal(E/ℚ)`-stable set of finite places `S` of a number field `E` and any `e : ℕ`,
`(unramifiedLocallyTrivialSelmer ℓ E S (-(e : ℤ))).selmerGroup` is invariant under
`KlingenShapiroCocycle.galConjActionH1 ℓ E e σ` for every `σ : E ≃ₐ[ℚ] E`. -/
theorem unramifiedLocallyTrivialSelmer_gal_mem.{u} (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type u) [Field E] [NumberField E] (e : ℕ)
    (S : Set (HeightOneSpectrum (𝓞 E)))
    (hS : ∀ (σ : E ≃ₐ[ℚ] E) (v w : HeightOneSpectrum (𝓞 E)),
      v.asIdeal = σ • w.asIdeal → (v ∈ S ↔ w ∈ S))
    (σ : E ≃ₐ[ℚ] E) (x : galDivisibleTateH1 ℓ E (-(e : ℤ)))
    (hx : x ∈ (unramifiedLocallyTrivialSelmer ℓ E S (-(e : ℤ))).selmerGroup) :
    galConjActionH1 ℓ E e σ x ∈ (unramifiedLocallyTrivialSelmer ℓ E S (-(e : ℤ))).selmerGroup := by
  obtain ⟨τ, hτ⟩ := exists_algEquiv_lift_algebraicClosure E σ
  rw [galConjActionH1_eq_lift ℓ E e τ hτ]
  rw [SelmerStructure.mem_selmerGroup_iff] at hx ⊢
  intro v
  let 𝓕 := unramifiedLocallyTrivialSelmer ℓ E S (-(e : ℤ))
  let e_σinv : 𝓞 E ≃+* 𝓞 E := MulSemiringAction.toRingEquiv (E ≃ₐ[ℚ] E) (𝓞 E) σ⁻¹
  let w : HeightOneSpectrum (𝓞 E) :=
    { asIdeal := σ⁻¹ • v.asIdeal
      isPrime := by rw [Ideal.pointwise_smul_def]; exact Ideal.map_isPrime_of_equiv e_σinv
      ne_bot := fun hbot ↦ v.ne_bot <| by
        have h1 : σ • (σ⁻¹ • v.asIdeal) = σ • (⊥ : Ideal (𝓞 E)) := congrArg (σ • ·) hbot
        rw [smul_inv_smul] at h1; rw [h1, Ideal.pointwise_smul_def, Ideal.map_bot] }
  have hvw : v.asIdeal = σ • w.asIdeal := (smul_inv_smul σ v.asIdeal).symm
  have hval : ∀ a : E, v.valuation E (σ a) = w.valuation E a :=
    HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul σ hvw
  let e_wv := HeightOneSpectrum.adicCompletionCongr w v σ.toRingEquiv hval
  let ψ_wv : Field.absoluteGaloisGroup (v.adicCompletion E) →ₜ*
      Field.absoluteGaloisGroup (w.adicCompletion E) :=
    Field.absoluteGaloisGroup.map e_wv.toRingHom
  obtain ⟨Φ, hΦ_base, hΦ_int⟩ := exists_ringEquiv_intertwine_map e_wv
  obtain ⟨j_v, hjv_base, hjv_int⟩ :=
    exists_ringHom_intertwine_map (algebraMap E (v.adicCompletion E))
  obtain ⟨j_w, hjw_base, hjw_int⟩ :=
    exists_ringHom_intertwine_map (algebraMap E (w.adicCompletion E))
  let _ : Algebra E (AlgebraicClosure (w.adicCompletion E)) :=
    ((algebraMap (w.adicCompletion E) (AlgebraicClosure (w.adicCompletion E))).comp
      (algebraMap E (w.adicCompletion E))).toAlgebra
  let α₁ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (w.adicCompletion E) :=
    { j_w with commutes' := fun a ↦ hjw_base a }
  let α₂ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (w.adicCompletion E) :=
    { Φ.symm.toRingHom.comp (j_v.comp τ.toRingHom) with
      commutes' := fun a ↦ by
        change Φ.symm (j_v (τ (algebraMap E (AlgebraicClosure E) a))) =
          algebraMap (w.adicCompletion E) (AlgebraicClosure (w.adicCompletion E))
            (algebraMap E (w.adicCompletion E) a)
        rw [hτ a, hjv_base (σ a), ← AlgEquiv.coe_toRingEquiv,
          ← HeightOneSpectrum.adicCompletionCongr_algebraMap hval a, ← hΦ_base,
          Φ.symm_apply_apply] }
  have _ : Algebra.IsAlgebraic E (AlgebraicClosure E) := AlgebraicClosure.isAlgebraic E
  have _ : Normal E (AlgebraicClosure E) := ⟨fun _ ↦ IsAlgClosed.splits _⟩
  obtain ⟨g₀, hg₀⟩ := AlgHom.exists_comp_eq_of_normal α₁ α₂
  let g₀G : Field.absoluteGaloisGroup E := g₀
  have hg₀_eq : ∀ y : AlgebraicClosure E, Φ (j_w (g₀ y)) = j_v (τ y) := fun y ↦ by
    have h1 := AlgHom.congr_fun hg₀ y
    change j_w (g₀ y) = Φ.symm (j_v (τ y)) at h1; rw [h1, Φ.apply_symm_apply]
  have hconj : ∀ h : Field.absoluteGaloisGroup (v.adicCompletion E),
      conjGalContHom E σ τ hτ (𝓕.groupHom v h) = g₀G⁻¹ * (𝓕.groupHom w (ψ_wv h)) * g₀G := by
    intro h
    have hmul_eq : g₀G * conjGalContHom E σ τ hτ (𝓕.groupHom v h) =
        𝓕.groupHom w (ψ_wv h) * g₀G := by
      refine AlgEquiv.ext fun y ↦ j_w.injective (Φ.injective ?_)
      change Φ (j_w (g₀ (τ.symm (DFunLike.coe (F := Gal(AlgebraicClosure E/E))
          (𝓕.groupHom v h) (τ y))))) =
        Φ (j_w (DFunLike.coe (F := Gal(AlgebraicClosure E/E)) (𝓕.groupHom w (ψ_wv h)) (g₀ y)))
      dsimp only [𝓕]
      rw [unramifiedLocallyTrivialSelmer_groupHom, unramifiedLocallyTrivialSelmer_groupHom,
        hg₀_eq, τ.apply_symm_apply, hjv_int h (τ y), ← hg₀_eq y, ← hΦ_int h (j_w (g₀ y)),
        hjw_int (ψ_wv h) (g₀ y)]
    calc conjGalContHom E σ τ hτ (𝓕.groupHom v h)
        = g₀G⁻¹ * (g₀G * conjGalContHom E σ τ hτ (𝓕.groupHom v h)) := (inv_mul_cancel_left _ _).symm
      _ = g₀G⁻¹ * (𝓕.groupHom w (ψ_wv h) * g₀G) := by rw [hmul_eq]
      _ = g₀G⁻¹ * 𝓕.groupHom w (ψ_wv h) * g₀G := (mul_assoc _ _ _).symm
  let u : ℤ_[ℓ]ˣ := cyclotomicCharacter (AlgebraicClosure E) ℓ τ.toRingEquiv ^ (-(e : ℤ))
  let u₀ : ℤ_[ℓ]ˣ := continuousLocalCyclotomicCharacter ℓ E g₀G ^ (-(e : ℤ))
  let scaleWV : DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ (w.adicCompletion E))
        (-(e : ℤ)) →+
      DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E))
        (-(e : ℤ)) :=
    { toFun := fun m ↦ ⟨((u * u₀⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val⟩
      map_zero' := DivisibleTateTwist.ext (smul_zero _)
      map_add' := fun a b ↦ DivisibleTateTwist.ext (smul_add _ a.val b.val) }
  have hscale_smul : ∀ (h : Field.absoluteGaloisGroup (v.adicCompletion E))
      (m : DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ (w.adicCompletion E))
        (-(e : ℤ))),
      scaleWV (ψ_wv h • m) = h • scaleWV m := fun h m ↦ DivisibleTateTwist.ext <| by
    change ((u * u₀⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
        ((((continuousLocalCyclotomicCharacter ℓ (w.adicCompletion E) (ψ_wv h)) ^ (-(e : ℤ)) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val) =
      ((((continuousLocalCyclotomicCharacter ℓ (v.adicCompletion E) h) ^ (-(e : ℤ)) :
        ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (((u * u₀⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val))
    rw [continuousLocalCyclotomicCharacter_apply, continuousLocalCyclotomicCharacter_apply,
      localCyclotomicCharacter_map ℓ e_wv.toRingHom h, smul_smul, smul_smul, mul_comm]
  have hloc_factor :
      𝓕.localization v (galLiftActH1 ℓ E e σ τ hτ x) =
        explicitMap1 (Field.absoluteGaloisGroup (w.adicCompletion E)) _
          (Field.absoluteGaloisGroup (v.adicCompletion E)) _
          ψ_wv scaleWV continuous_of_discreteTopology hscale_smul (𝓕.localization w x) := by
    let f_w := scaleWV.comp (𝓕.coeffHom w)
    have hfw_smul : ∀ (h : Field.absoluteGaloisGroup (v.adicCompletion E))
        (m : DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ))),
        f_w ((𝓕.groupHom w).comp ψ_wv h • m) = h • f_w m := fun h m ↦ by
      change scaleWV (𝓕.coeffHom w (𝓕.groupHom w (ψ_wv h) • m)) = h • scaleWV (𝓕.coeffHom w m)
      rw [𝓕.coeffHom_smul w (ψ_wv h) m, hscale_smul h (𝓕.coeffHom w m)]
    have hqf : ∀ m : DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)),
        ((𝓕.coeffHom v).comp (liftCoeffAddHom ℓ E e τ)) m = f_w (g₀G • m) := fun m ↦
      DivisibleTateTwist.ext <| by
        change (u : ℤ_[ℓ]) • m.val = ((u * u₀⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • ((u₀ : ℤ_[ℓ]) • m.val)
        rw [smul_smul, ← Units.val_mul, inv_mul_cancel_right]
    have hstep1 :
        𝓕.localization v (galLiftActH1 ℓ E e σ τ hτ x) =
          explicitMap1 (Field.absoluteGaloisGroup E) _
            (Field.absoluteGaloisGroup (v.adicCompletion E)) _
            ((conjGalContHom E σ τ hτ).comp (𝓕.groupHom v))
            ((𝓕.coeffHom v).comp (liftCoeffAddHom ℓ E e τ)) continuous_of_discreteTopology
            (fun h m ↦ by
              change 𝓕.coeffHom v (liftCoeffAddHom ℓ E e τ (conjGalContHom E σ τ hτ
                  (𝓕.groupHom v h) • m)) = h • 𝓕.coeffHom v (liftCoeffAddHom ℓ E e τ m)
              rw [liftCoeffAddHom_equiv, 𝓕.coeffHom_smul]) x := by
      rw [SelmerStructure.localization_eq_explicitMap1]
      exact (explicitMap1_comp (Field.absoluteGaloisGroup E) _ (Field.absoluteGaloisGroup E) _
        (conjGalContHom E σ τ hτ) (liftCoeffAddHom ℓ E e τ) continuous_of_discreteTopology
        (liftCoeffAddHom_equiv ℓ E e σ τ hτ) (Field.absoluteGaloisGroup (v.adicCompletion E)) _
        (𝓕.groupHom v) (𝓕.coeffHom v) (𝓕.continuous_coeffHom v) (𝓕.coeffHom_smul v) _).symm ▸ rfl
    have hstep2 := DFunLike.congr_fun
      (explicitMap1_eq_of_conj (Field.absoluteGaloisGroup E) _
        (Field.absoluteGaloisGroup (v.adicCompletion E)) _
        ((𝓕.groupHom w).comp ψ_wv) ((conjGalContHom E σ τ hτ).comp (𝓕.groupHom v))
        f_w ((𝓕.coeffHom v).comp (liftCoeffAddHom ℓ E e τ))
        continuous_of_discreteTopology hfw_smul g₀G hconj hqf) x
    have hstep3 :
        explicitMap1 (Field.absoluteGaloisGroup E) _
          (Field.absoluteGaloisGroup (v.adicCompletion E)) _
          ((𝓕.groupHom w).comp ψ_wv) f_w continuous_of_discreteTopology hfw_smul x =
        explicitMap1 (Field.absoluteGaloisGroup (w.adicCompletion E)) _
          (Field.absoluteGaloisGroup (v.adicCompletion E)) _
          ψ_wv scaleWV continuous_of_discreteTopology hscale_smul (𝓕.localization w x) := by
      rw [SelmerStructure.localization_eq_explicitMap1]
      exact DFunLike.congr_fun
        (explicitMap1_comp (Field.absoluteGaloisGroup E) _
          (Field.absoluteGaloisGroup (w.adicCompletion E)) _
          (𝓕.groupHom w) (𝓕.coeffHom w) (𝓕.continuous_coeffHom w) (𝓕.coeffHom_smul w)
          (Field.absoluteGaloisGroup (v.adicCompletion E)) _
          ψ_wv scaleWV continuous_of_discreteTopology hscale_smul hfw_smul) x
    exact hstep1.trans (hstep2.trans hstep3)
  rw [hloc_factor]
  by_cases hv : v ∈ S
  · have hw : w ∈ S := (hS σ v w hvw).mp hv
    have hxw0 : 𝓕.localization w x = 0 := by
      have hmem := hx w
      rwa [unramifiedLocallyTrivialSelmer_localCondition_of_mem ℓ E (-(e : ℤ)) hw,
        AddSubgroup.mem_bot] at hmem
    rw [unramifiedLocallyTrivialSelmer_localCondition_of_mem ℓ E (-(e : ℤ)) hv,
      AddSubgroup.mem_bot, hxw0, map_zero]
  · have hw : w ∉ S := fun hw_mem ↦ hv ((hS σ v w hvw).mpr hw_mem)
    have hxw0 : explicitRes1 (Field.absoluteGaloisGroup (w.adicCompletion E)) _
        (placeInertiaSubgroup E w) (𝓕.localization w x) = 0 := by
      have hmem := hx w
      rwa [unramifiedLocallyTrivialSelmer_localCondition_of_notMem ℓ E (-(e : ℤ)) hw,
        AddMonoidHom.mem_ker] at hmem
    rw [unramifiedLocallyTrivialSelmer_localCondition_of_notMem ℓ E (-(e : ℤ)) hv,
      AddMonoidHom.mem_ker]
    exact ψ_wv.explicitRes1_explicitMap1_eq_zero_of_map_le scaleWV continuous_of_discreteTopology
      hscale_smul (map_placeInertiaSubgroup_le_of_ringEquiv E σ v w hvw hval) hxw0

/-- **`ℤ_[ℓ]`-Scalar and `Gal(E/ℚ)`-Conjugation Stability at `S = {v | (2 * N * ℓ : 𝓞 E) ∈ v}`**:
whenever `S = {v : HeightOneSpectrum (𝓞 E) | (2 * N * ℓ : 𝓞 E) ∈ v.asIdeal}`,
`(unramifiedLocallyTrivialSelmer ℓ E S (-((2 * m + 1 : ℕ) : ℤ))).selmerGroup` is closed under
both `ℤ_[ℓ]`-scalar multiplication (`hsmul`) and `KlingenShapiroCocycle.galConjActionH1 ℓ E
(2 * m + 1) σ` (`hgal`), so `GlobalArthurWeissauer.global_arthur_weissauer_plusSelmer_dichotomy`
applies directly with zero extra assumptions. -/
theorem unramifiedLocallyTrivialSelmer_smul_and_gal_invariant.{u}
    (ℓ N m : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E] :
    let S : Set (HeightOneSpectrum (𝓞 E)) := {v | (2 * N * ℓ : 𝓞 E) ∈ v.asIdeal}
    let 𝓕_E := unramifiedLocallyTrivialSelmer ℓ E S (-((2 * m + 1 : ℕ) : ℤ))
    (∀ (z : ℤ_[ℓ]) (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))),
      x ∈ 𝓕_E.selmerGroup → z • x ∈ 𝓕_E.selmerGroup) ∧
    (∀ (σ : E ≃ₐ[ℚ] E) (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))),
      x ∈ 𝓕_E.selmerGroup → galConjActionH1 ℓ E (2 * m + 1) σ x ∈ 𝓕_E.selmerGroup) := by
  dsimp only
  let S : Set (HeightOneSpectrum (𝓞 E)) := {v | (2 * N * ℓ : 𝓞 E) ∈ v.asIdeal}
  have hS_stable : ∀ (σ : E ≃ₐ[ℚ] E) (v w : HeightOneSpectrum (𝓞 E)),
      v.asIdeal = σ • w.asIdeal → (v ∈ S ↔ w ∈ S) := by
    intro σ v w hvw
    have hfix : ∀ (τ : E ≃ₐ[ℚ] E), τ • ((2 * N * ℓ : ℕ) : 𝓞 E) = ((2 * N * ℓ : ℕ) : 𝓞 E) :=
      fun τ ↦ RingOfIntegers.ext <| by
        change algebraMap (𝓞 E) E (τ • ((2 * N * ℓ : ℕ) : 𝓞 E)) =
          algebraMap (𝓞 E) E ((2 * N * ℓ : ℕ) : 𝓞 E)
        rw [NumberField.algebraMap_smul_eq_apply, map_natCast, map_natCast]
    have hcast : (2 * N * ℓ : 𝓞 E) = ((2 * N * ℓ : ℕ) : 𝓞 E) := by push_cast; rfl
    change (2 * N * ℓ : 𝓞 E) ∈ v.asIdeal ↔ (2 * N * ℓ : 𝓞 E) ∈ w.asIdeal
    rw [hcast, hvw]
    exact ⟨fun hv ↦ by
        have h1 : σ⁻¹ • ((2 * N * ℓ : ℕ) : 𝓞 E) ∈ σ⁻¹ • (σ • w.asIdeal) :=
          Ideal.smul_mem_pointwise_smul _ _ _ hv
        rwa [inv_smul_smul, hfix σ⁻¹] at h1,
      fun hw ↦ by
        have h1 : σ • ((2 * N * ℓ : ℕ) : 𝓞 E) ∈ σ • w.asIdeal :=
          Ideal.smul_mem_pointwise_smul _ _ _ hw
        rwa [hfix σ] at h1⟩
  exact ⟨unramifiedLocallyTrivialSelmer_smul_mem ℓ E S (-((2 * m + 1 : ℕ) : ℤ)),
    unramifiedLocallyTrivialSelmer_gal_mem ℓ E (2 * m + 1) S hS_stable⟩

end UnramifiedLocallyTrivialSelmerSection

/-- Ramanujan-tempered unramified genus-$2$ symplectic spinor Hecke eigenvalue predicate at Siegel
weight `(2 * m + 2, 3)` (motivic weight `2 * m + 2`): at every prime `q ∤ 2 * N` and complex
embedding `φ : K →+* ℂ`, `φ(A q) = q ^ (m + 1) * ∑ idx : Fin 4, β idx` for unit-circle Satake
parameters satisfying `β 0 * β 3 = β 1 * β 2`. -/
@[expose]
def IsTemperedSpinorTrace {K : Type*} [Field K] (N m : ℕ) (A : ℕ → 𝓞 K) : Prop :=
  ∀ (φ : K →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
    ∃ β : Fin 4 → ℂ, β 0 * β 3 = β 1 * β 2 ∧ (∀ idx : Fin 4, ‖β idx‖ = 1) ∧
      φ (algebraMap (𝓞 K) K (A q)) = (q : ℂ) ^ (m + 1) * ∑ idx : Fin 4, β idx

/-- Canonical Arthur--Weissauer polynomial parameter base
`[E : ℚ] * M * natSquarefreeRadical (2 * N) * (2 * m + 1)`. -/
@[expose]
def arthurWeissauerParamBase (E : Type*) [Field E] [NumberField E] (M N m : ℕ) : ℕ :=
  Module.finrank ℚ E * M * natSquarefreeRadical (2 * N) * (2 * m + 1)

/-- **Canonical Involution-Odd `Gal(E/ℚ)`-Action on `plusSelmerSubmodule`**: for any abelian CM
number field `E` and any `Gal(E/ℚ)`-stable `SelmerStructure` `𝓕_E` on
`galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))`, `galConjActionH1 ℓ E (2 * m + 1)` restricts to a
`ℤ_[ℓ]`-linear `Gal(E/ℚ)`-action on `plusSelmerSubmodule ℓ E m 𝓕_E hsmul` on which complex
conjugation acts as `-LinearMap.id`. -/
@[expose]
def galConjPlusSelmerHom.{u}
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E]
    [IsCMField E] [IsAbelianGalois ℚ E] (m : ℕ)
    {ι : Type*} {Hloc : ι → Type*} [∀ s, Monoid (Hloc s)] [∀ s, TopologicalSpace (Hloc s)]
    {Nloc : ι → Type*} [∀ s, AddCommGroup (Nloc s)] [∀ s, TopologicalSpace (Nloc s)]
    [∀ s, IsTopologicalAddGroup (Nloc s)] [∀ s, DistribMulAction (Hloc s) (Nloc s)]
    [∀ s, ContinuousSMul (Hloc s) (Nloc s)]
    (𝓕_E : SelmerStructure (Field.absoluteGaloisGroup E)
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-((2 * m + 1 : ℕ) : ℤ)))
      Hloc Nloc)
    (hsmul : ∀ (z : ℤ_[ℓ]) (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))),
      x ∈ 𝓕_E.selmerGroup → z • x ∈ 𝓕_E.selmerGroup)
    (hgal : ∀ (σ : E ≃ₐ[ℚ] E) (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))),
      x ∈ 𝓕_E.selmerGroup → galConjActionH1 ℓ E (2 * m + 1) σ x ∈ 𝓕_E.selmerGroup) :
    (E ≃ₐ[ℚ] E) →*
      (plusSelmerSubmodule ℓ E m 𝓕_E hsmul →ₗ[ℤ_[ℓ]] plusSelmerSubmodule ℓ E m 𝓕_E hsmul) where
  toFun σ :=
    { toFun := fun x ↦ ⟨galConjActionH1 ℓ E (2 * m + 1) σ x.1, by
        rw [mem_plusSelmerSubmodule_iff]
        refine ⟨hgal σ x.1 x.2.1, ?_⟩
        let cE : E ≃ₐ[ℚ] E := (IsCMField.complexConj E).restrictScalars ℚ
        have hcomm : cE * σ = σ * cE := mul_comm cE σ
        calc galConjActionH1 ℓ E (2 * m + 1) cE (galConjActionH1 ℓ E (2 * m + 1) σ x.1)
            = (galConjActionH1 ℓ E (2 * m + 1) (cE * σ)) x.1 := by
                rw [map_mul]; rfl
          _ = (galConjActionH1 ℓ E (2 * m + 1) (σ * cE)) x.1 := by rw [hcomm]
          _ = galConjActionH1 ℓ E (2 * m + 1) σ (galConjActionH1 ℓ E (2 * m + 1) cE x.1) := by
                rw [map_mul]; rfl
          _ = galConjActionH1 ℓ E (2 * m + 1) σ (-x.1) := by rw [x.2.2]
          _ = -galConjActionH1 ℓ E (2 * m + 1) σ x.1 := map_neg _ _⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun z x ↦ Subtype.ext (map_smul _ z x.1) }
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (by
    change galConjActionH1 ℓ E (2 * m + 1) 1 x.1 = x.1
    rw [map_one]; rfl)
  map_mul' σ τ := LinearMap.ext fun x ↦ Subtype.ext (by
    change galConjActionH1 ℓ E (2 * m + 1) (σ * τ) x.1 =
      galConjActionH1 ℓ E (2 * m + 1) σ (galConjActionH1 ℓ E (2 * m + 1) τ x.1)
    rw [map_mul]; rfl)

/-- Evaluation of `galConjPlusSelmerHom` on complex conjugation equals `-LinearMap.id`. -/
theorem galConjPlusSelmerHom_complexConj.{u}
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E]
    [IsCMField E] [IsAbelianGalois ℚ E] (m : ℕ)
    {ι : Type*} {Hloc : ι → Type*} [∀ s, Monoid (Hloc s)] [∀ s, TopologicalSpace (Hloc s)]
    {Nloc : ι → Type*} [∀ s, AddCommGroup (Nloc s)] [∀ s, TopologicalSpace (Nloc s)]
    [∀ s, IsTopologicalAddGroup (Nloc s)] [∀ s, DistribMulAction (Hloc s) (Nloc s)]
    [∀ s, ContinuousSMul (Hloc s) (Nloc s)]
    (𝓕_E : SelmerStructure (Field.absoluteGaloisGroup E)
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-((2 * m + 1 : ℕ) : ℤ)))
      Hloc Nloc)
    (hsmul : ∀ (z : ℤ_[ℓ]) (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))),
      x ∈ 𝓕_E.selmerGroup → z • x ∈ 𝓕_E.selmerGroup)
    (hgal : ∀ (σ : E ≃ₐ[ℚ] E) (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))),
      x ∈ 𝓕_E.selmerGroup → galConjActionH1 ℓ E (2 * m + 1) σ x ∈ 𝓕_E.selmerGroup) :
    galConjPlusSelmerHom ℓ E m 𝓕_E hsmul hgal
      ((IsCMField.complexConj E).restrictScalars ℚ) = -LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext x.2.2

section DvrFittingAndCardinality

private theorem finite_of_isFiniteLength {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (hfl : IsFiniteLength R M) : Module.Finite R M := by
  induction hfl with
  | of_subsingleton =>
    exact ⟨⟨∅, eq_top_iff.mpr fun x _ ↦ (Subsingleton.elim x 0).symm ▸ Submodule.zero_mem _⟩⟩
  | @of_simple_quotient M₀ _ _ N hsimp _ ih =>
    let _ : Module.Finite R N := ih
    obtain ⟨I, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
    have _ : Module.Finite R (M₀ ⧸ N) := Module.Finite.equiv e.symm
    exact Module.Finite.of_submodule_quotient N

/-- Every module of finite length over a commutative ring `R` is finitely generated over `R`. -/
theorem finite_of_length_lt_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (hlen : Module.length R M < ⊤) : Module.Finite R M :=
  finite_of_isFiniteLength (Module.length_ne_top_iff.mp hlen.ne)

private theorem exact_subtype_mkQ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Function.Exact N.subtype N.mkQ := fun x ↦
  ⟨fun hx ↦ ⟨⟨x, (Submodule.Quotient.mk_eq_zero N).mp hx⟩, rfl⟩,
   fun ⟨y, hy⟩ ↦ hy ▸ (Submodule.Quotient.mk_eq_zero N).mpr y.2⟩

private theorem dvr_fittingIdeal_zero_of_isFiniteLength {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M] (hfl : IsFiniteLength R M) :
    ∀ [Module.Finite R M],
      TauCeti.fittingIdeal R M 0 =
        IsLocalRing.maximalIdeal R ^ ENat.toNat (Module.length R M) := by
  induction hfl with
  | @of_subsingleton M₀ _ _ _ =>
    intro _
    have hlen0 : Module.length R M₀ = 0 := Module.length_eq_zero_iff.mpr inferInstance
    have hdet : (TauCeti.QuadraticPresentation.ofSubsingleton (R := R) (N := M₀)).rel.det = 1 :=
      Matrix.det_one
    rw [hlen0, ENat.toNat_zero, pow_zero, Ideal.one_eq_top,
      (TauCeti.QuadraticPresentation.ofSubsingleton (R := R) (N := M₀)).fittingIdeal_eq,
      hdet, Ideal.span_singleton_one]
  | @of_simple_quotient M₀ _ _ N hsimp hflN ih =>
    intro _
    let _ : Module.Finite R N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
    let _ : Module.Finite R (M₀ ⧸ N) := inferInstance
    obtain ⟨I, hI_max, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
    have hI_eq : I = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hI_max
    subst hI_eq
    have hquadQ : TauCeti.IsQuadraticallyPresented R (M₀ ⧸ N) :=
      ((TauCeti.isQuadraticallyPresented_quotient_iff (IsLocalRing.maximalIdeal R)).mpr
        (IsPrincipalIdealRing.principal _)).of_equiv e.symm
    have hfittQ : TauCeti.fittingIdeal R (M₀ ⧸ N) 0 = IsLocalRing.maximalIdeal R :=
      (TauCeti.fittingIdeal_congr e 0).trans
        (TauCeti.fittingIdeal_quotient_zero (IsLocalRing.maximalIdeal R))
    have hlen_add : Module.length R M₀ = Module.length R N + 1 := by
      rw [Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.subtype_injective N)
        N.mkQ_surjective (exact_subtype_mkQ N), Module.length_eq_one_iff.mpr hsimp]
    have hN_ne : Module.length R N ≠ ⊤ := Module.length_ne_top_iff.mpr hflN
    have htoNat : ENat.toNat (Module.length R M₀) = ENat.toNat (Module.length R N) + 1 := by
      conv_lhs =>
        rw [hlen_add, ← ENat.natCast_toNat hN_ne, ← Nat.cast_one, ← Nat.cast_add,
          ENat.toNat_natCast]
    rw [TauCeti.fittingIdeal_eq_mul_of_exact (Submodule.subtype_injective N) N.mkQ_surjective
      (exact_subtype_mkQ N) hquadQ, ih, hfittQ, htoNat, pow_succ]

/-- **Exact Zeroth Fitting Ideal Formula over a DVR**: for any finite-length module `M` over a
discrete valuation ring `R`, its zeroth Fitting ideal equals
`IsLocalRing.maximalIdeal R ^ ENat.toNat (Module.length R M)`. -/
theorem dvr_fittingIdeal_zero_eq_maximalIdeal_pow {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hlen : Module.length R M < ⊤) :
    TauCeti.fittingIdeal R M 0 =
      IsLocalRing.maximalIdeal R ^ ENat.toNat (Module.length R M) :=
  dvr_fittingIdeal_zero_of_isFiniteLength (Module.length_ne_top_iff.mp hlen.ne)

private theorem local_natCard_of_isFiniteLength {R M : Type*} [CommRing R] [IsLocalRing R]
    [Finite (R ⧸ IsLocalRing.maximalIdeal R)] [AddCommGroup M] [Module R M]
    (hfl : IsFiniteLength R M) :
    Finite M ∧
      Nat.card M =
        (Nat.card (R ⧸ IsLocalRing.maximalIdeal R)) ^ ENat.toNat (Module.length R M) := by
  induction hfl with
  | @of_subsingleton M₀ _ _ _ =>
    have hlen0 : Module.length R M₀ = 0 := Module.length_eq_zero_iff.mpr inferInstance
    let _ : Unique M₀ := uniqueOfSubsingleton (0 : M₀)
    exact ⟨inferInstance, by rw [Nat.card_unique, hlen0, ENat.toNat_zero, pow_zero]⟩
  | @of_simple_quotient M₀ _ _ N hsimp hflN ih =>
    obtain ⟨hfinN, hcardN⟩ := ih
    let _ : Finite N := hfinN
    obtain ⟨I, hI_max, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
    have hI_eq : I = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hI_max
    subst hI_eq
    let _ : Finite (M₀ ⧸ N) := Finite.of_equiv (R ⧸ IsLocalRing.maximalIdeal R) e.symm.toEquiv
    let s : (M₀ ⧸ N) → M₀ := Function.surjInv (Submodule.mkQ_surjective N)
    have hs : ∀ q : M₀ ⧸ N, N.mkQ (s q) = q := Function.surjInv_eq (Submodule.mkQ_surjective N)
    let eProd : M₀ ≃ (M₀ ⧸ N) × N :=
      { toFun := fun x ↦ (N.mkQ x, ⟨x - s (N.mkQ x), (Submodule.Quotient.mk_eq_zero N).mp (by
          change N.mkQ (x - s (N.mkQ x)) = 0
          rw [map_sub, hs, sub_self])⟩)
        invFun := fun p ↦ s p.1 + p.2.1
        left_inv := fun x ↦ by simp
        right_inv := fun ⟨q, y⟩ ↦ by
          have hq : N.mkQ (s q + y.1) = q := by
            rw [map_add, hs, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr y.2,
              add_zero]
          refine Prod.ext hq (Subtype.ext ?_)
          change s q + y.1 - s (N.mkQ (s q + y.1)) = y.1
          rw [hq, add_sub_cancel_left] }
    have hlen_add : Module.length R M₀ = Module.length R N + 1 := by
      rw [Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.subtype_injective N)
        N.mkQ_surjective (exact_subtype_mkQ N), Module.length_eq_one_iff.mpr hsimp]
    have hN_ne : Module.length R N ≠ ⊤ := Module.length_ne_top_iff.mpr hflN
    have htoNat : ENat.toNat (Module.length R M₀) = ENat.toNat (Module.length R N) + 1 := by
      conv_lhs =>
        rw [hlen_add, ← ENat.natCast_toNat hN_ne, ← Nat.cast_one, ← Nat.cast_add,
          ENat.toNat_natCast]
    refine ⟨Finite.of_equiv _ eProd.symm, ?_⟩
    rw [Nat.card_congr eProd, Nat.card_prod, Nat.card_congr e.toEquiv, hcardN, htoNat, pow_succ']

/-- **Exact Cardinality-Length Identity over a Local Ring with Finite Residue Field**: every
finite-length module `M` over a commutative local ring `R` with finite residue field is finite of
exact cardinality `(Nat.card (R ⧸ maximalIdeal R)) ^ ENat.toNat (Module.length R M)`. -/
theorem local_natCard_eq_residue_pow_length {R M : Type*} [CommRing R] [IsLocalRing R]
    [Finite (R ⧸ IsLocalRing.maximalIdeal R)] [AddCommGroup M] [Module R M]
    (hlen : Module.length R M < ⊤) :
    Finite M ∧
      Nat.card M =
        (Nat.card (R ⧸ IsLocalRing.maximalIdeal R)) ^ ENat.toNat (Module.length R M) :=
  local_natCard_of_isFiniteLength (Module.length_ne_top_iff.mp hlen.ne)

/-- The residue field `ℤ_[ℓ] ⧸ IsLocalRing.maximalIdeal ℤ_[ℓ]` has cardinality `ℓ`. -/
theorem padicInt_natCard_quot_maximalIdeal (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    Nat.card (ℤ_[ℓ] ⧸ IsLocalRing.maximalIdeal ℤ_[ℓ]) = ℓ := by
  have hker : RingHom.ker (PadicInt.toZModPow (p := ℓ) 1) = IsLocalRing.maximalIdeal ℤ_[ℓ] := by
    rw [PadicInt.ker_toZModPow, pow_one, PadicInt.maximalIdeal_eq_span_p]
  have hsurj : Function.Surjective (PadicInt.toZModPow (p := ℓ) 1) := by
    intro y
    let _ : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hℓ.out.ne_zero⟩
    refine ⟨(y.val : ℤ_[ℓ]), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  let e : (ℤ_[ℓ] ⧸ IsLocalRing.maximalIdeal ℤ_[ℓ]) ≃+* ZMod (ℓ ^ 1) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod, pow_one]

end DvrFittingAndCardinality

end UnramifiedSelmerBase

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
