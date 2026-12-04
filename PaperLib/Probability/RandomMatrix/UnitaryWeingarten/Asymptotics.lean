module

public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.Geodesic
public import PaperLib.Probability.RandomMatrix.UnitaryWeingarten.GroupAlgebra
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Asymptotics of the Unitary Weingarten Function and Reflection-Order Intervals

This module establishes the Cayley reflection length, geodesic interval decompositions on
`PaperLib.Equiv.Perm.ReflectionOrder`, and the large-dimension asymptotic decay and leading
Möbius limit of the algebraic unitary Weingarten function `Weingarten.weingartenFun (n : ℂ) σ` as
`n → ∞`.

## Main definitions

* `PaperLib.Perm.cayleyLength`: reflection length `Fintype.card α - TauCeti.orbitCount σ`.
* `PaperLib.Perm.reflectionIntervalIccEquivIic`: order isomorphism between `[σ, τ]` and
  `[1, σ⁻¹ * τ]` in `PaperLib.Equiv.Perm.ReflectionOrder` when
  `PaperLib.Equiv.Perm.ReflectionLE σ τ`.
* `PaperLib.Perm.reflectionIntervalIicSumCongrEquiv`: order isomorphism decomposing the lower
  interval below `Equiv.sumCongr σ τ` into the product of the lower intervals below `σ` and `τ`.

## Main results

* `PaperLib.Perm.reflectionOrder_mu_bot_inv_mul_eq_mu`: translation invariance of the Möbius
  function on `PaperLib.Equiv.Perm.ReflectionOrder` intervals.
* `PaperLib.Perm.sameCycle_of_cayleyLength_triple_eq`: geodesic triple factorization preserves
  cycle containment.
* `PaperLib.Perm.reflectionOrder_mu_bot_sumCongr`: multiplicativity of `IncidenceAlgebra.mu` on
  `Equiv.sumCongr` permutations.
* `PaperLib.Weingarten.norm_weingartenFun_le_two_mul_pow`,
  `PaperLib.Weingarten.exists_norm_weingartenFun_le_mul_pow`, and
  `PaperLib.Weingarten.tendsto_pow_mul_weingartenFun`: uniform bound, Cayley-length decay
  `O(n^{-(k + ℓ(σ))})`, and convergence of `n^{k + ℓ(σ)} Wg_{k, n}(σ)` to `μ(⊥, σ)`.

## References

* B. Collins, *Moments and cumulants of polynomial random variables on unitary groups, the
  Itzykson–Zuber integral, and free probability*, Int. Math. Res. Not. 2003 (2003), no. 17,
  953–982.
* B. Collins and P. Śniady, *Integration with respect to the Haar measure on unitary, orthogonal
  and symplectic group*, Comm. Math. Phys. 264 (2006), no. 3, 773–795.
-/

public section

noncomputable section

open Equiv Equiv.Perm Finset IncidenceAlgebra MeasureTheory TauCeti
open PaperLib.Equiv.Perm (ReflectionLE ReflectionOrder ofReflectionOrder
  ofReflectionOrder_le_ofReflectionOrder ofReflectionOrder_toReflectionOrder reflectionLE_iff
  toReflectionOrder toReflectionOrder_le_toReflectionOrder)

namespace PaperLib

namespace Perm

/-- The Cayley reflection length of a permutation `σ` of a finite type `α`, equal to
`Fintype.card α - TauCeti.orbitCount σ` (the minimal number of transpositions multiplying to
`σ`). -/
def cayleyLength {α : Type*} [Fintype α] (σ : Equiv.Perm α) : ℕ :=
  Fintype.card α - TauCeti.orbitCount σ

/-- Definitional unfolding of `PaperLib.Perm.cayleyLength`. -/
theorem cayleyLength_def {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    cayleyLength σ = Fintype.card α - TauCeti.orbitCount σ :=
  (rfl)

/-- The Cayley reflection length of a permutation is at most the cardinality of the type. -/
theorem cayleyLength_le_card {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    cayleyLength σ ≤ Fintype.card α :=
  Nat.sub_le _ _

/-- The identity permutation has Cayley reflection length `0`. -/
@[simp, grind =]
theorem cayleyLength_one {α : Type*} [Fintype α] : cayleyLength (1 : Equiv.Perm α) = 0 := by
  rw [cayleyLength_def, TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Nat.sub_self]

/-- A permutation has Cayley reflection length `0` if and only if it is the identity. -/
@[simp]
theorem cayleyLength_eq_zero_iff {α : Type*} [Fintype α] {σ : Equiv.Perm α} :
    cayleyLength σ = 0 ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact cayleyLength_one⟩
  by_contra hne
  have hlt : TauCeti.orbitCount σ < Fintype.card α := by
    simpa only [Nat.card_eq_fintype_card] using TauCeti.orbitCount_lt_card_of_ne_one hne
  rw [cayleyLength_def] at h
  omega

/-- Inverting a permutation preserves its Cayley reflection length. -/
@[simp, grind =]
theorem cayleyLength_inv {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    cayleyLength σ⁻¹ = cayleyLength σ := by
  rw [cayleyLength_def, cayleyLength_def, Equiv.Perm.orbitCount_inv]

/-- Conjugating a permutation preserves its Cayley reflection length. -/
@[simp, grind =]
theorem cayleyLength_conj {α : Type*} [Fintype α] (g σ : Equiv.Perm α) :
    cayleyLength (g * σ * g⁻¹) = cayleyLength σ := by
  rw [cayleyLength_def, cayleyLength_def, TauCeti.orbitCount_conj]

/-- Cayley reflection length is invariant under swapping factors in a product. -/
theorem cayleyLength_mul_comm {α : Type*} [Fintype α] (σ τ : Equiv.Perm α) :
    cayleyLength (σ * τ) = cayleyLength (τ * σ) := by
  rw [cayleyLength_def, cayleyLength_def, TauCeti.orbitCount_mul_comm]

/-- Triangle inequality for the Cayley reflection length:
`cayleyLength (σ * τ) ≤ cayleyLength σ + cayleyLength τ`. -/
theorem cayleyLength_mul_le {α : Type*} [Fintype α] (σ τ : Equiv.Perm α) :
    cayleyLength (σ * τ) ≤ cayleyLength σ + cayleyLength τ := by
  have horb : TauCeti.orbitCount σ + TauCeti.orbitCount τ ≤
      TauCeti.orbitCount (σ * τ) + Fintype.card α := by
    have h := Equiv.Perm.orbitCount_mul_add_orbitCount_le_orbitCount_add_card (σ * τ) τ⁻¹
    rwa [mul_inv_cancel_right, Equiv.Perm.orbitCount_inv, Nat.card_eq_fintype_card] at h
  have hσ : TauCeti.orbitCount σ ≤ Fintype.card α :=
    σ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  have hτ : TauCeti.orbitCount τ ≤ Fintype.card α :=
    τ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  have hστ : TauCeti.orbitCount (σ * τ) ≤ Fintype.card α :=
    (σ * τ).orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  rw [cayleyLength_def, cayleyLength_def, cayleyLength_def]
  omega

/-- Geodesic characterization of `PaperLib.Equiv.Perm.ReflectionLE` in terms of `cayleyLength`:
`PaperLib.Equiv.Perm.ReflectionLE σ τ ↔`
`cayleyLength σ + cayleyLength (σ⁻¹ * τ) = cayleyLength τ`. -/
theorem reflectionLE_iff_cayleyLength {α : Type*} [Fintype α] {σ τ : Equiv.Perm α} :
    ReflectionLE σ τ ↔ cayleyLength σ + cayleyLength (σ⁻¹ * τ) = cayleyLength τ := by
  have hσ : TauCeti.orbitCount σ ≤ Fintype.card α :=
    σ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  have hστ : TauCeti.orbitCount (σ⁻¹ * τ) ≤ Fintype.card α :=
    (σ⁻¹ * τ).orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  have hτ : TauCeti.orbitCount τ ≤ Fintype.card α :=
    τ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  rw [reflectionLE_iff, cayleyLength_def, cayleyLength_def, cayleyLength_def]
  omega

/-- The Cayley reflection length of the full cyclic shift `finRotate n` is `n - 1`. -/
@[simp, grind =]
theorem cayleyLength_finRotate (n : ℕ) : cayleyLength (finRotate n) = n - 1 := by
  rw [cayleyLength_def, Fintype.card_fin, TauCeti.orbitCount_finRotate]
  split_ifs <;> omega

/-- Translation isomorphism identifying the reflection-order interval `[σ, τ]` with `[1, σ⁻¹ * τ]`
when `σ ≤ τ`. -/
def reflectionIntervalIccEquivIic {α : Type*} [Fintype α]
    {σ τ : ReflectionOrder α} (h : σ ≤ τ) :
    Set.Icc σ τ ≃o Set.Iic
      (toReflectionOrder
        ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder τ)) where
  toFun ρ := by
    refine ⟨toReflectionOrder
      ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder ρ.1), ?_⟩
    rw [Set.mem_Iic, toReflectionOrder_le_toReflectionOrder,
      reflectionLE_iff_cayleyLength]
    have h1 := reflectionLE_iff_cayleyLength.mp
      (ofReflectionOrder_le_ofReflectionOrder.mpr ρ.2.1)
    have h2 := reflectionLE_iff_cayleyLength.mp
      (ofReflectionOrder_le_ofReflectionOrder.mpr ρ.2.2)
    have h3 := reflectionLE_iff_cayleyLength.mp
      (ofReflectionOrder_le_ofReflectionOrder.mpr h)
    have hprod : ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder ρ.1)⁻¹ *
        ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder τ) =
        (ofReflectionOrder ρ.1)⁻¹ * ofReflectionOrder τ := by
      group
    rw [hprod]
    omega
  invFun η := by
    refine ⟨toReflectionOrder
      (ofReflectionOrder σ * ofReflectionOrder η.1), ?_⟩
    have hη := reflectionLE_iff_cayleyLength.mp
      (ofReflectionOrder_le_ofReflectionOrder.mpr η.2)
    rw [ofReflectionOrder_toReflectionOrder] at hη
    have hστ := reflectionLE_iff_cayleyLength.mp
      (ofReflectionOrder_le_ofReflectionOrder.mpr h)
    have htri₁ := cayleyLength_mul_le (ofReflectionOrder σ)
      (ofReflectionOrder η.1)
    have htri₂ : cayleyLength (ofReflectionOrder τ) ≤
        cayleyLength (ofReflectionOrder σ * ofReflectionOrder η.1) +
          cayleyLength ((ofReflectionOrder σ * ofReflectionOrder η.1)⁻¹ *
            ofReflectionOrder τ) := by
      simpa only [mul_inv_cancel_left] using cayleyLength_mul_le
        (ofReflectionOrder σ * ofReflectionOrder η.1)
        ((ofReflectionOrder σ * ofReflectionOrder η.1)⁻¹ *
          ofReflectionOrder τ)
    have hrem : (ofReflectionOrder σ * ofReflectionOrder η.1)⁻¹ *
        ofReflectionOrder τ =
        (ofReflectionOrder η.1)⁻¹ *
          ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder τ) := by
      group
    rw [hrem] at htri₂
    refine ⟨?_, ?_⟩
    · change ReflectionLE (ofReflectionOrder σ) _
      rw [ofReflectionOrder_toReflectionOrder, reflectionLE_iff_cayleyLength,
        inv_mul_cancel_left]
      omega
    · change ReflectionLE _ _
      rw [ofReflectionOrder_toReflectionOrder, reflectionLE_iff_cayleyLength, hrem]
      omega
  left_inv ρ := Subtype.ext <| ofReflectionOrder.injective <| by
    simp only [ofReflectionOrder_toReflectionOrder, mul_inv_cancel_left]
  right_inv η := Subtype.ext <| ofReflectionOrder.injective <| by
    simp only [ofReflectionOrder_toReflectionOrder, inv_mul_cancel_left]
  map_rel_iff' {ρ₁ ρ₂} := by
    simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk,
      toReflectionOrder_le_toReflectionOrder]
    rw [← Subtype.coe_le_coe (x := ρ₁) (y := ρ₂),
      ← ofReflectionOrder_le_ofReflectionOrder (σ := ρ₁.1) (τ := ρ₂.1),
      reflectionLE_iff_cayleyLength, reflectionLE_iff_cayleyLength]
    have h1 := reflectionLE_iff_cayleyLength.mp
      (ofReflectionOrder_le_ofReflectionOrder.mpr ρ₁.2.1)
    have h2 := reflectionLE_iff_cayleyLength.mp
      (ofReflectionOrder_le_ofReflectionOrder.mpr ρ₂.2.1)
    have hprod : ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder ρ₁.1)⁻¹ *
        ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder ρ₂.1) =
        (ofReflectionOrder ρ₁.1)⁻¹ * ofReflectionOrder ρ₂.1 := by
      group
    rw [hprod]
    omega

/-- Underlying `ReflectionOrder α` element of `reflectionIntervalIccEquivIic h ρ`. -/
@[simp, grind =]
theorem coe_reflectionIntervalIccEquivIic_apply {α : Type*} [Fintype α]
    {σ τ : ReflectionOrder α} (h : σ ≤ τ) (ρ : Set.Icc σ τ) :
    ((reflectionIntervalIccEquivIic h ρ).1 : ReflectionOrder α) =
      toReflectionOrder
        ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder ρ.1) :=
  (rfl)

/-- Underlying permutation of `reflectionIntervalIccEquivIic h ρ` is `σ⁻¹ * ρ`. -/
@[grind =]
theorem ofReflectionOrder_reflectionIntervalIccEquivIic_apply {α : Type*} [Fintype α]
    {σ τ : ReflectionOrder α} (h : σ ≤ τ) (ρ : Set.Icc σ τ) :
    ofReflectionOrder (reflectionIntervalIccEquivIic h ρ).1 =
      (ofReflectionOrder σ)⁻¹ * ofReflectionOrder ρ.1 :=
  (rfl)

/-- Underlying `ReflectionOrder α` element of `(reflectionIntervalIccEquivIic h).symm η`. -/
@[simp, grind =]
theorem coe_reflectionIntervalIccEquivIic_symm_apply {α : Type*} [Fintype α]
    {σ τ : ReflectionOrder α} (h : σ ≤ τ)
    (η : Set.Iic (toReflectionOrder
      ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder τ))) :
    (((reflectionIntervalIccEquivIic h).symm η).1 : ReflectionOrder α) =
      toReflectionOrder
        (ofReflectionOrder σ * ofReflectionOrder η.1) :=
  (rfl)

/-- Underlying permutation of `(reflectionIntervalIccEquivIic h).symm η` is `σ * η`. -/
@[grind =]
theorem ofReflectionOrder_reflectionIntervalIccEquivIic_symm_apply {α : Type*} [Fintype α]
    {σ τ : ReflectionOrder α} (h : σ ≤ τ)
    (η : Set.Iic (toReflectionOrder
      ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder τ))) :
    ofReflectionOrder ((reflectionIntervalIccEquivIic h).symm η).1 =
      ofReflectionOrder σ * ofReflectionOrder η.1 :=
  (rfl)

private theorem mu_subtype_eq {𝕜 P : Type*} [AddCommGroup 𝕜] [One 𝕜]
    [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    {p : P → Prop} [DecidablePred p]
    (hp : ∀ ⦃a b x : P⦄, a ≤ x → x ≤ b → p a → p b → p x)
    (x y : Subtype p) :
    IncidenceAlgebra.mu 𝕜 x y = IncidenceAlgebra.mu 𝕜 (x : P) (y : P) := by
  induction hn : (Finset.Icc (x : P) (y : P)).card using Nat.strong_induction_on
      generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · subst hxy
      simp
    have hxy' : (x : P) ≠ (y : P) := fun h ↦ hxy (Subtype.ext h)
    rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy,
      IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy']
    congr 1
    rw [← Finset.map_subtype_embedding_Ico p x y hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz_mem := Finset.mem_Ico.mp hz
    have hlt : (Finset.Icc (x : P) (z : P)).card < (Finset.Icc (x : P) (y : P)).card :=
      Finset.card_lt_card
        (Finset.Icc_ssubset_Icc_right
          ((Subtype.coe_le_coe.mpr hz_mem.1).trans (Subtype.coe_lt_coe.mpr hz_mem.2).le)
          le_rfl (Subtype.coe_lt_coe.mpr hz_mem.2))
    exact ih _ (hn ▸ hlt) z rfl

/-- Translation invariance of the Möbius function on `PaperLib.Equiv.Perm.ReflectionOrder`
intervals: when `σ ≤ τ`, `μ(⊥, σ⁻¹ * τ) = μ(σ, τ)`. -/
theorem reflectionOrder_mu_bot_inv_mul_eq_mu {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜]
    [Fintype α] [DecidableEq α] {σ τ : ReflectionOrder α} (h : σ ≤ τ)
    [LocallyFiniteOrder (ReflectionOrder α)] :
    IncidenceAlgebra.mu 𝕜 (⊥ : ReflectionOrder α)
        (toReflectionOrder
          ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder τ)) =
      IncidenceAlgebra.mu 𝕜 σ τ := by
  let e := reflectionIntervalIccEquivIic h
  let a : Set.Icc σ τ := ⟨σ, le_rfl, h⟩
  let b : Set.Icc σ τ := ⟨τ, h, le_rfl⟩
  have hea : e a = ⟨(⊥ : ReflectionOrder α), Set.mem_Iic.mpr bot_le⟩ :=
    Subtype.ext <| ofReflectionOrder.injective <| by
      simp [e, a]
  have heb : e b = ⟨toReflectionOrder
      ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder τ),
      Set.mem_Iic.mpr le_rfl⟩ :=
    Subtype.ext <| ofReflectionOrder.injective <| by
      simp [e, b]
  have hmap := OrderIso.mu_map (𝕜 := 𝕜) e a b
  rw [hea, heb] at hmap
  have hp_iic : ∀ ⦃u v x : ReflectionOrder α⦄, u ≤ x → x ≤ v →
      u ∈ Set.Iic (toReflectionOrder
        ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder τ)) →
      v ∈ Set.Iic (toReflectionOrder
        ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder τ)) →
      x ∈ Set.Iic (toReflectionOrder
        ((ofReflectionOrder σ)⁻¹ * ofReflectionOrder τ)) :=
    fun _ _ _ _ hxv _ hv ↦ Set.mem_Iic.mpr (hxv.trans (Set.mem_Iic.mp hv))
  have hp_icc : ∀ ⦃u v x : ReflectionOrder α⦄, u ≤ x → x ≤ v →
      u ∈ Set.Icc σ τ → v ∈ Set.Icc σ τ → x ∈ Set.Icc σ τ :=
    fun _ _ _ hux hxv hu hv ↦ ⟨hu.1.trans hux, hxv.trans hv.2⟩
  rw [mu_subtype_eq hp_iic, mu_subtype_eq hp_icc] at hmap
  exact hmap

/-- In a geodesic triple factorization `π₁ * π₂ * π₃ = γ` with
`cayleyLength π₁ + cayleyLength π₂ + cayleyLength π₃ = cayleyLength γ`, each factor precedes `γ`
in the reflection order and has every cycle contained in a cycle of `γ`. -/
theorem sameCycle_of_cayleyLength_triple_eq {α : Type*} [Fintype α]
    {π₁ π₂ π₃ γ : Equiv.Perm α} (hmul : π₁ * π₂ * π₃ = γ)
    (hlen : cayleyLength π₁ + cayleyLength π₂ + cayleyLength π₃ = cayleyLength γ) :
    ReflectionLE π₁ γ ∧ ReflectionLE π₂ γ ∧ ReflectionLE π₃ γ ∧
      (∀ x y, π₁.SameCycle x y → γ.SameCycle x y) ∧
      (∀ x y, π₂.SameCycle x y → γ.SameCycle x y) ∧
      (∀ x y, π₃.SameCycle x y → γ.SameCycle x y) := by
  have h12 : cayleyLength (π₁ * π₂) ≤ cayleyLength π₁ + cayleyLength π₂ :=
    cayleyLength_mul_le π₁ π₂
  have h123 : cayleyLength γ ≤ cayleyLength (π₁ * π₂) + cayleyLength π₃ := by
    rw [← hmul]
    exact cayleyLength_mul_le (π₁ * π₂) π₃
  have h23 : cayleyLength (π₂ * π₃) ≤ cayleyLength π₂ + cayleyLength π₃ :=
    cayleyLength_mul_le π₂ π₃
  have h1_23 : cayleyLength γ ≤ cayleyLength π₁ + cayleyLength (π₂ * π₃) := by
    rw [← hmul, mul_assoc]
    exact cayleyLength_mul_le π₁ (π₂ * π₃)
  have h_le12 : ReflectionLE (π₁ * π₂) γ := by
    rw [reflectionLE_iff_cayleyLength]
    have hrem : (π₁ * π₂)⁻¹ * γ = π₃ := by
      rw [← hmul, inv_mul_cancel_left]
    rw [hrem]
    omega
  have h_le3 : ReflectionLE π₃ γ := by
    have hrem : (π₁ * π₂)⁻¹ * γ = π₃ := by
      rw [← hmul, inv_mul_cancel_left]
    simpa only [hrem] using h_le12.inv_mul
  have h_le1_12 : ReflectionLE π₁ (π₁ * π₂) := by
    rw [reflectionLE_iff_cayleyLength, inv_mul_cancel_left]
    omega
  have h_le1 : ReflectionLE π₁ γ := h_le1_12.trans h_le12
  have h_le23 : ReflectionLE (π₂ * π₃) γ := by
    have hrem : π₁⁻¹ * γ = π₂ * π₃ := by
      rw [← hmul, mul_assoc, inv_mul_cancel_left]
    simpa only [hrem] using h_le1.inv_mul
  have h_le2_23 : ReflectionLE π₂ (π₂ * π₃) := by
    rw [reflectionLE_iff_cayleyLength, inv_mul_cancel_left]
    omega
  have h_le2 : ReflectionLE π₂ γ := h_le2_23.trans h_le23
  exact ⟨h_le1, h_le2, h_le3,
    fun _ _ h ↦ h_le1.sameCycle h,
    fun _ _ h ↦ h_le2.sameCycle h,
    fun _ _ h ↦ h_le3.sameCycle h⟩

/-- Cayley reflection length of a block-sum permutation `Equiv.sumCongr σ τ` is additive. -/
@[simp, grind =]
theorem cayleyLength_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    cayleyLength (Equiv.sumCongr σ τ) = cayleyLength σ + cayleyLength τ := by
  have hσ : TauCeti.orbitCount σ ≤ Fintype.card α :=
    σ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  have hτ : TauCeti.orbitCount τ ≤ Fintype.card β :=
    τ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  rw [cayleyLength_def, cayleyLength_def, cayleyLength_def, Fintype.card_sum,
    Equiv.Perm.orbitCount_sumCongr]
  omega

/-- Every permutation `θ` of `α ⊕ β` whose orbits refine those of `Equiv.sumCongr σ τ` splits
as a block sum `Equiv.sumCongr θ₁ θ₂`. -/
theorem exists_eq_sumCongr_of_sameCycle_sumCongr {α β : Type*} {θ : Equiv.Perm (α ⊕ β)}
    {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (h : ∀ x y, θ.SameCycle x y → Equiv.Perm.SameCycle (Equiv.sumCongr σ τ) x y) :
    ∃ (θ₁ : Equiv.Perm α) (θ₂ : Equiv.Perm β), θ = Equiv.sumCongr θ₁ θ₂ := by
  have h_inl : ∀ a : α, ∃ a' : α, θ (.inl a) = .inl a' := fun a ↦ by
    cases hθ : θ (.inl a) with
    | inl a' => exact ⟨a', rfl⟩
    | inr b =>
      exfalso
      have hsc : Equiv.Perm.SameCycle (Equiv.sumCongr σ τ) (.inl a) (.inr b) := by
        rw [← hθ]
        exact h (.inl a) (θ (.inl a)) ⟨1, by simp⟩
      exact Equiv.Perm.not_sameCycle_sumCongr_inl_inr σ τ a b hsc
  have h_inr : ∀ b : β, ∃ b' : β, θ (.inr b) = .inr b' := fun b ↦ by
    cases hθ : θ (.inr b) with
    | inl a =>
      exfalso
      have hsc : Equiv.Perm.SameCycle (Equiv.sumCongr σ τ) (.inr b) (.inl a) := by
        rw [← hθ]
        exact h (.inr b) (θ (.inr b)) ⟨1, by simp⟩
      exact Equiv.Perm.not_sameCycle_sumCongr_inl_inr σ τ a b hsc.symm
    | inr b' => exact ⟨b', rfl⟩
  have h_inv_inl : ∀ a : α, ∃ a' : α, θ⁻¹ (.inl a) = .inl a' := fun a ↦ by
    cases hθ : θ⁻¹ (.inl a) with
    | inl a' => exact ⟨a', rfl⟩
    | inr b =>
      exfalso
      have hsc : Equiv.Perm.SameCycle (Equiv.sumCongr σ τ) (.inl a) (.inr b) := by
        rw [← hθ]
        exact h (.inl a) (θ⁻¹ (.inl a)) ⟨-1, by simp⟩
      exact Equiv.Perm.not_sameCycle_sumCongr_inl_inr σ τ a b hsc
  have h_inv_inr : ∀ b : β, ∃ b' : β, θ⁻¹ (.inr b) = .inr b' := fun b ↦ by
    cases hθ : θ⁻¹ (.inr b) with
    | inl a =>
      exfalso
      have hsc : Equiv.Perm.SameCycle (Equiv.sumCongr σ τ) (.inr b) (.inl a) := by
        rw [← hθ]
        exact h (.inr b) (θ⁻¹ (.inr b)) ⟨-1, by simp⟩
      exact Equiv.Perm.not_sameCycle_sumCongr_inl_inr σ τ a b hsc.symm
    | inr b' => exact ⟨b', rfl⟩
  let θ₁ : Equiv.Perm α :=
    { toFun := fun a ↦ match θ (.inl a) with | .inl a' => a' | .inr _ => a
      invFun := fun a ↦ match θ⁻¹ (.inl a) with | .inl a' => a' | .inr _ => a
      left_inv := fun a ↦ by
        obtain ⟨a', ha'⟩ := h_inl a
        have hinv : θ⁻¹ (.inl a') = .inl a := by rw [← ha']; simp
        simp [ha', hinv]
      right_inv := fun a ↦ by
        obtain ⟨a', ha'⟩ := h_inv_inl a
        have hfwd : θ (.inl a') = .inl a := by rw [← ha']; simp
        simp [ha', hfwd] }
  let θ₂ : Equiv.Perm β :=
    { toFun := fun b ↦ match θ (.inr b) with | .inr b' => b' | .inl _ => b
      invFun := fun b ↦ match θ⁻¹ (.inr b) with | .inr b' => b' | .inl _ => b
      left_inv := fun b ↦ by
        obtain ⟨b', hb'⟩ := h_inr b
        have hinv : θ⁻¹ (.inr b') = .inr b := by rw [← hb']; simp
        simp [hb', hinv]
      right_inv := fun b ↦ by
        obtain ⟨b', hb'⟩ := h_inv_inr b
        have hfwd : θ (.inr b') = .inr b := by rw [← hb']; simp
        simp [hb', hfwd] }
  refine ⟨θ₁, θ₂, Equiv.ext fun x ↦ ?_⟩
  rcases x with a | b
  · obtain ⟨a', ha'⟩ := h_inl a
    simp [θ₁, ha']
  · obtain ⟨b', hb'⟩ := h_inr b
    simp [θ₂, hb']

private lemma reflectionLE_sumCongr_iff {α β : Type*} [Fintype α] [Fintype β]
    (θ₁ σ : Equiv.Perm α) (θ₂ τ : Equiv.Perm β) :
    ReflectionLE (Equiv.sumCongr θ₁ θ₂) (Equiv.sumCongr σ τ) ↔
      ReflectionLE θ₁ σ ∧ ReflectionLE θ₂ τ := by
  have hinv : (Equiv.sumCongr θ₁ θ₂ : Equiv.Perm (α ⊕ β))⁻¹ * Equiv.sumCongr σ τ =
      Equiv.sumCongr (θ₁⁻¹ * σ) (θ₂⁻¹ * τ) := by
    ext (a | b) <;> rfl
  have h1 : cayleyLength σ ≤ cayleyLength θ₁ + cayleyLength (θ₁⁻¹ * σ) := by
    simpa only [mul_inv_cancel_left] using cayleyLength_mul_le θ₁ (θ₁⁻¹ * σ)
  have h2 : cayleyLength τ ≤ cayleyLength θ₂ + cayleyLength (θ₂⁻¹ * τ) := by
    simpa only [mul_inv_cancel_left] using cayleyLength_mul_le θ₂ (θ₂⁻¹ * τ)
  rw [reflectionLE_iff_cayleyLength, reflectionLE_iff_cayleyLength,
    reflectionLE_iff_cayleyLength, hinv, cayleyLength_sumCongr, cayleyLength_sumCongr,
    cayleyLength_sumCongr]
  omega

private lemma sumCongr_injective {α β : Type*} {a₁ a₂ : Equiv.Perm α} {b₁ b₂ : Equiv.Perm β}
    (h : Equiv.sumCongr a₁ b₁ = Equiv.sumCongr a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨Equiv.ext fun a ↦ ?_, Equiv.ext fun b ↦ ?_⟩
  · exact Sum.inl.inj (congrFun (congrArg DFunLike.coe h) (.inl a))
  · exact Sum.inr.inj (congrFun (congrArg DFunLike.coe h) (.inr b))

private lemma exists_sumCongr_of_mem_Iic {α β : Type*} [Fintype α] [Fintype β]
    {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (θ : Set.Iic (toReflectionOrder (Equiv.sumCongr σ τ))) :
    ∃ (θ₁ : Equiv.Perm α) (θ₂ : Equiv.Perm β),
      ofReflectionOrder θ.1 = Equiv.sumCongr θ₁ θ₂ ∧
        ReflectionLE θ₁ σ ∧ ReflectionLE θ₂ τ := by
  have hle : ReflectionLE (ofReflectionOrder θ.1)
      (Equiv.sumCongr σ τ) :=
    ofReflectionOrder_le_ofReflectionOrder.mpr θ.2
  obtain ⟨θ₁, θ₂, heq⟩ :=
    exists_eq_sumCongr_of_sameCycle_sumCongr fun _ _ hsc ↦ hle.sameCycle hsc
  have hsplit := (reflectionLE_sumCongr_iff θ₁ σ θ₂ τ).mp (heq ▸ hle)
  exact ⟨θ₁, θ₂, heq, hsplit.1, hsplit.2⟩

private def splitSumCongr {α β : Type*} [Fintype α] [Fintype β]
    {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (θ : Set.Iic (toReflectionOrder (Equiv.sumCongr σ τ))) :
    Set.Iic (toReflectionOrder σ) × Set.Iic (toReflectionOrder τ) :=
  let h := exists_sumCongr_of_mem_Iic θ
  (⟨toReflectionOrder h.choose, Set.mem_Iic.mpr h.choose_spec.choose_spec.2.1⟩,
    ⟨toReflectionOrder h.choose_spec.choose,
      Set.mem_Iic.mpr h.choose_spec.choose_spec.2.2⟩)

private def combineSumCongr {α β : Type*} [Fintype α] [Fintype β]
    (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (p : Set.Iic (toReflectionOrder σ) × Set.Iic (toReflectionOrder τ)) :
    Set.Iic (toReflectionOrder (Equiv.sumCongr σ τ)) :=
  ⟨toReflectionOrder
    (Equiv.sumCongr (ofReflectionOrder p.1.1) (ofReflectionOrder p.2.1)),
    Set.mem_Iic.mpr <| (reflectionLE_sumCongr_iff _ σ _ τ).mpr
      ⟨ofReflectionOrder_le_ofReflectionOrder.mpr p.1.2,
       ofReflectionOrder_le_ofReflectionOrder.mpr p.2.2⟩⟩

private lemma sumCongr_splitSumCongr {α β : Type*} [Fintype α] [Fintype β]
    {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (θ : Set.Iic (toReflectionOrder (Equiv.sumCongr σ τ))) :
    Equiv.sumCongr
        (ofReflectionOrder (splitSumCongr θ).1.1)
        (ofReflectionOrder (splitSumCongr θ).2.1) =
      ofReflectionOrder θ.1 := by
  dsimp only [splitSumCongr]
  rw [ofReflectionOrder_toReflectionOrder,
    ofReflectionOrder_toReflectionOrder]
  exact (exists_sumCongr_of_mem_Iic θ).choose_spec.choose_spec.1.symm

/-- Product decomposition of the lower reflection interval below a block-sum permutation
`Equiv.sumCongr σ τ`. -/
def reflectionIntervalIicSumCongrEquiv {α β : Type*} [Fintype α] [Fintype β]
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    Set.Iic (toReflectionOrder (Equiv.sumCongr σ τ)) ≃o
      Set.Iic (toReflectionOrder σ) × Set.Iic (toReflectionOrder τ) where
  toFun := splitSumCongr
  invFun := combineSumCongr σ τ
  left_inv θ := Subtype.ext <| ofReflectionOrder.injective <| by
    dsimp only [combineSumCongr]
    rw [ofReflectionOrder_toReflectionOrder]
    exact sumCongr_splitSumCongr θ
  right_inv p := by
    have heq := sumCongr_splitSumCongr (combineSumCongr σ τ p)
    dsimp only [combineSumCongr] at heq
    rw [ofReflectionOrder_toReflectionOrder] at heq
    obtain ⟨h1, h2⟩ := sumCongr_injective heq
    exact Prod.ext
      (Subtype.ext (ofReflectionOrder.injective h1))
      (Subtype.ext (ofReflectionOrder.injective h2))
  map_rel_iff' {θ η} := by
    simp only [Equiv.coe_fn_mk]
    rw [Prod.le_def,
      ← Subtype.coe_le_coe (x := (splitSumCongr θ).1) (y := (splitSumCongr η).1),
      ← Subtype.coe_le_coe (x := (splitSumCongr θ).2) (y := (splitSumCongr η).2),
      ← Subtype.coe_le_coe (x := θ) (y := η),
      ← ofReflectionOrder_le_ofReflectionOrder,
      ← ofReflectionOrder_le_ofReflectionOrder,
      ← reflectionLE_sumCongr_iff, sumCongr_splitSumCongr, sumCongr_splitSumCongr,
      ofReflectionOrder_le_ofReflectionOrder]

/-- Underlying `ReflectionOrder (α ⊕ β)` element of
`(reflectionIntervalIicSumCongrEquiv σ τ).symm p`. -/
@[simp, grind =]
theorem coe_reflectionIntervalIicSumCongrEquiv_symm_apply {α β : Type*} [Fintype α] [Fintype β]
    (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (p : Set.Iic (toReflectionOrder σ) × Set.Iic (toReflectionOrder τ)) :
    (((reflectionIntervalIicSumCongrEquiv σ τ).symm p).1 : ReflectionOrder (α ⊕ β)) =
      toReflectionOrder
        (Equiv.sumCongr (ofReflectionOrder p.1.1)
          (ofReflectionOrder p.2.1)) :=
  (rfl)

/-- Reassembling the two components of `reflectionIntervalIicSumCongrEquiv σ τ θ` via
`Equiv.sumCongr` recovers `PaperLib.Equiv.Perm.ofReflectionOrder θ.1`. -/
@[simp, grind =]
theorem sumCongr_reflectionIntervalIicSumCongrEquiv_apply {α β : Type*} [Fintype α] [Fintype β]
    (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (θ : Set.Iic (toReflectionOrder (Equiv.sumCongr σ τ))) :
    Equiv.sumCongr
        (ofReflectionOrder (reflectionIntervalIicSumCongrEquiv σ τ θ).1.1)
        (ofReflectionOrder (reflectionIntervalIicSumCongrEquiv σ τ θ).2.1) =
      ofReflectionOrder θ.1 := by
  have h := congrArg (fun x ↦ ofReflectionOrder x.1)
    ((reflectionIntervalIicSumCongrEquiv σ τ).symm_apply_apply θ)
  simpa only [coe_reflectionIntervalIicSumCongrEquiv_symm_apply,
    ofReflectionOrder_toReflectionOrder] using h

/-- Multiplicativity of the Möbius function on `PaperLib.Equiv.Perm.ReflectionOrder` under
`Equiv.sumCongr`. -/
theorem reflectionOrder_mu_bot_sumCongr {𝕜 α β : Type*} [Ring 𝕜] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    [LocallyFiniteOrder (ReflectionOrder (α ⊕ β))]
    [LocallyFiniteOrder (ReflectionOrder α)]
    [LocallyFiniteOrder (ReflectionOrder β)] :
    IncidenceAlgebra.mu 𝕜 (⊥ : ReflectionOrder (α ⊕ β))
        (toReflectionOrder (Equiv.sumCongr σ τ)) =
      IncidenceAlgebra.mu 𝕜 (⊥ : ReflectionOrder α) (toReflectionOrder σ) *
        IncidenceAlgebra.mu 𝕜 (⊥ : ReflectionOrder β)
          (toReflectionOrder τ) := by
  let e := reflectionIntervalIicSumCongrEquiv σ τ
  let botSum : Set.Iic (toReflectionOrder (Equiv.sumCongr σ τ)) :=
    ⟨(⊥ : ReflectionOrder (α ⊕ β)), Set.mem_Iic.mpr bot_le⟩
  let topSum : Set.Iic (toReflectionOrder (Equiv.sumCongr σ τ)) :=
    ⟨toReflectionOrder (Equiv.sumCongr σ τ), Set.mem_Iic.mpr le_rfl⟩
  let botPair : Set.Iic (toReflectionOrder σ) ×
      Set.Iic (toReflectionOrder τ) :=
    (⟨(⊥ : ReflectionOrder α), Set.mem_Iic.mpr bot_le⟩,
      ⟨(⊥ : ReflectionOrder β), Set.mem_Iic.mpr bot_le⟩)
  let topPair : Set.Iic (toReflectionOrder σ) ×
      Set.Iic (toReflectionOrder τ) :=
    (⟨toReflectionOrder σ, Set.mem_Iic.mpr le_rfl⟩,
      ⟨toReflectionOrder τ, Set.mem_Iic.mpr le_rfl⟩)
  have he_bot : e botSum = botPair := by
    rw [← OrderIso.eq_symm_apply]
    refine Subtype.ext <| ofReflectionOrder.injective ?_
    ext (a | b) <;> rfl
  have he_top : e topSum = topPair := by
    rw [← OrderIso.eq_symm_apply]
    refine Subtype.ext <| ofReflectionOrder.injective ?_
    ext (a | b) <;> rfl
  have hmap := OrderIso.mu_map (𝕜 := 𝕜) e botSum topSum
  rw [he_bot, he_top, ← IncidenceAlgebra.mu_prod_mu, IncidenceAlgebra.prod_apply] at hmap
  have hpSum : ∀ ⦃u v x : ReflectionOrder (α ⊕ β)⦄, u ≤ x → x ≤ v →
      u ∈ Set.Iic (toReflectionOrder (Equiv.sumCongr σ τ)) →
      v ∈ Set.Iic (toReflectionOrder (Equiv.sumCongr σ τ)) →
      x ∈ Set.Iic (toReflectionOrder (Equiv.sumCongr σ τ)) :=
    fun _ _ _ _ hxv _ hv ↦ Set.mem_Iic.mpr (hxv.trans (Set.mem_Iic.mp hv))
  have hpα : ∀ ⦃u v x : ReflectionOrder α⦄, u ≤ x → x ≤ v →
      u ∈ Set.Iic (toReflectionOrder σ) →
      v ∈ Set.Iic (toReflectionOrder σ) →
      x ∈ Set.Iic (toReflectionOrder σ) :=
    fun _ _ _ _ hxv _ hv ↦ Set.mem_Iic.mpr (hxv.trans (Set.mem_Iic.mp hv))
  have hpβ : ∀ ⦃u v x : ReflectionOrder β⦄, u ≤ x → x ≤ v →
      u ∈ Set.Iic (toReflectionOrder τ) →
      v ∈ Set.Iic (toReflectionOrder τ) →
      x ∈ Set.Iic (toReflectionOrder τ) :=
    fun _ _ _ _ hxv _ hv ↦ Set.mem_Iic.mpr (hxv.trans (Set.mem_Iic.mp hv))
  rw [mu_subtype_eq hpSum, mu_subtype_eq hpα, mu_subtype_eq hpβ] at hmap
  exact hmap.symm

end Perm

namespace Weingarten

private lemma tendsto_finset_sum_c {ι M α : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → α → M} {l : Filter α} {a : ι → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Uniform asymptotic bound `‖Wg_{k, n}(σ)‖ ≤ 2 * n^{-k}` for all `n ≥ 2 * k!`. -/
theorem norm_weingartenFun_le_two_mul_pow {k n : ℕ} (hn : 2 * k.factorial ≤ n)
    (σ : Equiv.Perm (Fin k)) :
    ‖_root_.Weingarten.weingartenFun (n : ℂ) σ‖ ≤ 2 * (n : ℝ) ^ (-(k : ℤ)) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [_root_.Weingarten.weingartenFun_zero]
    norm_num
  have hk_le_n : k ≤ n :=
    (Nat.self_le_factorial k).trans (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hn)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun τ : Equiv.Perm (Fin k) ↦ ‖_root_.Weingarten.weingartenFun (n : ℂ) τ‖
  obtain ⟨σ₀, -, hM_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun τ : Equiv.Perm (Fin k) ↦ ‖_root_.Weingarten.weingartenFun (n : ℂ) τ‖
  have hM_ge : ∀ τ : Equiv.Perm (Fin k), ‖_root_.Weingarten.weingartenFun (n : ℂ) τ‖ ≤ M :=
    fun τ ↦ Finset.le_sup'
      (fun τ : Equiv.Perm (Fin k) ↦ ‖_root_.Weingarten.weingartenFun (n : ℂ) τ‖)
      (Finset.mem_univ τ)
  have hconv := congrFun
    (_root_.Weingarten.permConv_weingartenFun_gramFun_natCast_eq_permDelta hk_le_n) σ₀
  rw [_root_.Weingarten.permConv_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ₀),
    inv_mul_cancel, _root_.Weingarten.gramFun_one] at hconv
  have hmain : _root_.Weingarten.weingartenFun (n : ℂ) σ₀ * (n : ℂ) ^ k =
      _root_.Weingarten.permDelta σ₀ -
        ∑ τ ∈ Finset.univ.erase σ₀,
          _root_.Weingarten.weingartenFun (n : ℂ) τ *
            _root_.Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ₀) :=
    eq_sub_of_add_eq hconv
  have hnorm_lhs : ‖_root_.Weingarten.weingartenFun (n : ℂ) σ₀ * (n : ℂ) ^ k‖ =
      M * (n : ℝ) ^ k := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, ← hM_eq]
  have hdelta_le : ‖_root_.Weingarten.permDelta σ₀‖ ≤ 1 := by
    rw [_root_.Weingarten.permDelta_def]
    split_ifs <;> norm_num
  have hterm_le : ∀ τ ∈ Finset.univ.erase σ₀,
      ‖_root_.Weingarten.weingartenFun (n : ℂ) τ *
          _root_.Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ₀)‖ ≤
        M * (n : ℝ) ^ (k - 1) := fun τ hτ ↦ by
    have hτ_ne : τ⁻¹ * σ₀ ≠ 1 := by
      intro heq
      exact (Finset.mem_erase.mp hτ).1 (inv_mul_eq_one.mp heq)
    have horb : TauCeti.orbitCount (τ⁻¹ * σ₀) ≤ k - 1 := by
      have hlt := TauCeti.orbitCount_lt_card_of_ne_one hτ_ne
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hlt
      omega
    have hgram_le : ‖_root_.Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ₀)‖ ≤ (n : ℝ) ^ (k - 1) := by
      rw [_root_.Weingarten.gramFun_def, norm_pow, Complex.norm_natCast]
      exact pow_le_pow_right₀ (by exact_mod_cast hn_pos) horb
    rw [norm_mul]
    exact mul_le_mul (hM_ge τ) hgram_le (norm_nonneg _)
      (le_trans (norm_nonneg _) (hM_ge σ))
  have hsum_le :
      ‖∑ τ ∈ Finset.univ.erase σ₀,
          _root_.Weingarten.weingartenFun (n : ℂ) τ *
            _root_.Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ₀)‖ ≤
        (k.factorial : ℝ) * (M * (n : ℝ) ^ (k - 1)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ σ₀),
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hcard_le : ((k.factorial - 1 : ℕ) : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.sub_le k.factorial 1
    exact mul_le_mul_of_nonneg_right hcard_le
      (mul_nonneg (le_trans (norm_nonneg _) (hM_ge σ)) (by positivity))
  have hineq : M * (n : ℝ) ^ k ≤ 1 + (k.factorial : ℝ) * (M * (n : ℝ) ^ (k - 1)) := by
    calc M * (n : ℝ) ^ k
        = ‖_root_.Weingarten.weingartenFun (n : ℂ) σ₀ * (n : ℂ) ^ k‖ := hnorm_lhs.symm
      _ = ‖_root_.Weingarten.permDelta σ₀ -
            ∑ τ ∈ Finset.univ.erase σ₀,
              _root_.Weingarten.weingartenFun (n : ℂ) τ *
                _root_.Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ₀)‖ := by rw [hmain]
      _ ≤ ‖_root_.Weingarten.permDelta σ₀‖ +
            ‖∑ τ ∈ Finset.univ.erase σ₀,
              _root_.Weingarten.weingartenFun (n : ℂ) τ *
                _root_.Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ₀)‖ := norm_sub_le _ _
      _ ≤ 1 + (k.factorial : ℝ) * (M * (n : ℝ) ^ (k - 1)) := add_le_add hdelta_le hsum_le
  have hpow_k : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
  have hfac_le : (k.factorial : ℝ) * (M * (n : ℝ) ^ (k - 1)) ≤ (1 / 2 : ℝ) * (M * (n : ℝ) ^ k) := by
    have h2 : 2 * (k.factorial : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM_ge σ)
    have hnonneg : 0 ≤ M * (n : ℝ) ^ (k - 1) := mul_nonneg hM_nn (by positivity)
    calc (k.factorial : ℝ) * (M * (n : ℝ) ^ (k - 1))
        ≤ ((n : ℝ) / 2) * (M * (n : ℝ) ^ (k - 1)) := by
          exact mul_le_mul_of_nonneg_right (by linarith) hnonneg
      _ = (1 / 2 : ℝ) * (M * ((n : ℝ) ^ (k - 1) * (n : ℝ))) := by ring
      _ = (1 / 2 : ℝ) * (M * (n : ℝ) ^ k) := by rw [← hpow_k]
  have hM_bound : M * (n : ℝ) ^ k ≤ 2 := by linarith
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hnR_pos k
  calc ‖_root_.Weingarten.weingartenFun (n : ℂ) σ‖
      ≤ M := hM_ge σ
    _ ≤ 2 * ((n : ℝ) ^ k)⁻¹ := by
        rw [← le_div_iff₀ hpow_pos, div_eq_mul_inv] at hM_bound
        exact hM_bound
    _ = 2 * (n : ℝ) ^ (-(k : ℤ)) := by rw [zpow_neg, zpow_natCast]

private lemma exists_norm_weingartenFun_le_mul_pow_aux (k m : ℕ) :
    ∀ σ : Equiv.Perm (Fin k), ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 2 * k.factorial ≤ n →
        ‖_root_.Weingarten.weingartenFun (n : ℂ) σ‖ ≤
          C * (n : ℝ) ^ (-((k + min m (Perm.cayleyLength σ) : ℕ) : ℤ)) := by
  induction m with
  | zero =>
    intro σ
    refine ⟨2, by norm_num, fun n hn ↦ ?_⟩
    simpa only [Nat.zero_min, add_zero] using norm_weingartenFun_le_two_mul_pow hn σ
  | succ m ih =>
    choose C_ih hC_nn hC_le using ih
    intro σ
    by_cases hle : Perm.cayleyLength σ ≤ m
    · refine ⟨C_ih σ, hC_nn σ, fun n hn ↦ ?_⟩
      have hmin : min (m + 1) (Perm.cayleyLength σ) = min m (Perm.cayleyLength σ) := by omega
      rw [hmin]
      exact hC_le σ n hn
    · have hm1 : m + 1 ≤ Perm.cayleyLength σ := Nat.lt_of_not_ge hle
      have hmin_σ : min (m + 1) (Perm.cayleyLength σ) = m + 1 := min_eq_left hm1
      have hσ_ne : σ ≠ 1 := by
        intro h1
        rw [h1, Perm.cayleyLength_one] at hm1
        omega
      refine ⟨∑ τ ∈ Finset.univ.erase σ, C_ih τ,
        Finset.sum_nonneg fun τ _ ↦ hC_nn τ, fun n hn ↦ ?_⟩
      have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
      have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hnR_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hk_le_n : k ≤ n := (Nat.self_le_factorial k).trans
        (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hn)
      have hconv := congrFun
        (_root_.Weingarten.permConv_weingartenFun_gramFun_natCast_eq_permDelta hk_le_n) σ
      rw [_root_.Weingarten.permConv_def,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ),
        inv_mul_cancel, _root_.Weingarten.gramFun_one,
        _root_.Weingarten.permDelta_of_ne_one hσ_ne] at hconv
      have hmain : _root_.Weingarten.weingartenFun (n : ℂ) σ * (n : ℂ) ^ k =
          -∑ τ ∈ Finset.univ.erase σ,
            _root_.Weingarten.weingartenFun (n : ℂ) τ *
              _root_.Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ) :=
        eq_neg_of_add_eq_zero_left hconv
      have hterm : ∀ τ ∈ Finset.univ.erase σ,
          ‖_root_.Weingarten.weingartenFun (n : ℂ) τ *
              _root_.Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ)‖ ≤
            C_ih τ * (n : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := fun τ hτ ↦ by
        have hτ_ne : τ⁻¹ * σ ≠ 1 := fun heq ↦
          (Finset.mem_erase.mp hτ).1 (inv_mul_eq_one.mp heq)
        have hlen_pos : 1 ≤ Perm.cayleyLength (τ⁻¹ * σ) := by
          have hnz : Perm.cayleyLength (τ⁻¹ * σ) ≠ 0 := mt Perm.cayleyLength_eq_zero_iff.mp hτ_ne
          omega
        have hexp_ge : m + 1 ≤ min m (Perm.cayleyLength τ) + Perm.cayleyLength (τ⁻¹ * σ) := by
          by_cases hmτ : m ≤ Perm.cayleyLength τ
          · rw [min_eq_left hmτ]
            omega
          · have hlt : Perm.cayleyLength τ < m := Nat.lt_of_not_ge hmτ
            rw [min_eq_right hlt.le]
            have htri : Perm.cayleyLength σ ≤
                Perm.cayleyLength τ + Perm.cayleyLength (τ⁻¹ * σ) := by
              simpa only [mul_inv_cancel_left] using Perm.cayleyLength_mul_le τ (τ⁻¹ * σ)
            omega
        have horb_le : TauCeti.orbitCount (τ⁻¹ * σ) ≤ k := by
          simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using (τ⁻¹ * σ).orbitCount_le_card
        have hexp_eq :
            -((k + min m (Perm.cayleyLength τ) : ℕ) : ℤ) +
                (TauCeti.orbitCount (τ⁻¹ * σ) : ℤ) =
              -((min m (Perm.cayleyLength τ) + Perm.cayleyLength (τ⁻¹ * σ) : ℕ) : ℤ) := by
          rw [Perm.cayleyLength_def (τ⁻¹ * σ), Fintype.card_fin]
          omega
        have hzpow_le :
            (n : ℝ) ^ (-((min m (Perm.cayleyLength τ) + Perm.cayleyLength (τ⁻¹ * σ) : ℕ) : ℤ)) ≤
              (n : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) :=
          zpow_le_zpow_right₀ hnR_ge (by omega)
        calc ‖_root_.Weingarten.weingartenFun (n : ℂ) τ *
                _root_.Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ)‖
            = ‖_root_.Weingarten.weingartenFun (n : ℂ) τ‖ *
                (n : ℝ) ^ (TauCeti.orbitCount (τ⁻¹ * σ)) := by
              rw [norm_mul, _root_.Weingarten.gramFun_def, norm_pow, Complex.norm_natCast]
          _ ≤ (C_ih τ * (n : ℝ) ^ (-((k + min m (Perm.cayleyLength τ) : ℕ) : ℤ))) *
                (n : ℝ) ^ (TauCeti.orbitCount (τ⁻¹ * σ) : ℤ) := by
              rw [zpow_natCast]
              exact mul_le_mul_of_nonneg_right (hC_le τ n hn) (by positivity)
          _ = C_ih τ *
                ((n : ℝ) ^ (-((k + min m (Perm.cayleyLength τ) : ℕ) : ℤ)) *
                  (n : ℝ) ^ (TauCeti.orbitCount (τ⁻¹ * σ) : ℤ)) := by ring
          _ = C_ih τ *
                (n : ℝ) ^ (-((min m (Perm.cayleyLength τ) +
                  Perm.cayleyLength (τ⁻¹ * σ) : ℕ) : ℤ)) := by
              rw [← zpow_add₀ hnR_pos.ne', hexp_eq]
          _ ≤ C_ih τ * (n : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left hzpow_le (hC_nn τ)
      have hbound : ‖_root_.Weingarten.weingartenFun (n : ℂ) σ‖ * (n : ℝ) ^ k ≤
          (∑ τ ∈ Finset.univ.erase σ, C_ih τ) * (n : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
        calc ‖_root_.Weingarten.weingartenFun (n : ℂ) σ‖ * (n : ℝ) ^ k
            = ‖_root_.Weingarten.weingartenFun (n : ℂ) σ * (n : ℂ) ^ k‖ := by
              rw [norm_mul, norm_pow, Complex.norm_natCast]
          _ = ‖∑ τ ∈ Finset.univ.erase σ,
                _root_.Weingarten.weingartenFun (n : ℂ) τ *
                  _root_.Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ)‖ := by
              rw [hmain, norm_neg]
          _ ≤ ∑ τ ∈ Finset.univ.erase σ,
                ‖_root_.Weingarten.weingartenFun (n : ℂ) τ *
                  _root_.Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ)‖ := norm_sum_le _ _
          _ ≤ ∑ τ ∈ Finset.univ.erase σ, C_ih τ * (n : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) :=
              Finset.sum_le_sum hterm
          _ = (∑ τ ∈ Finset.univ.erase σ, C_ih τ) * (n : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
              rw [← Finset.sum_mul]
      have hpow_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hnR_pos k
      rw [hmin_σ]
      calc ‖_root_.Weingarten.weingartenFun (n : ℂ) σ‖
          = (‖_root_.Weingarten.weingartenFun (n : ℂ) σ‖ * (n : ℝ) ^ k) *
              (n : ℝ) ^ (-(k : ℤ)) := by
            rw [zpow_neg, zpow_natCast, mul_inv_cancel_right₀ hpow_pos.ne']
        _ ≤ ((∑ τ ∈ Finset.univ.erase σ, C_ih τ) * (n : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) *
              (n : ℝ) ^ (-(k : ℤ)) :=
            mul_le_mul_of_nonneg_right hbound (by positivity)
        _ = (∑ τ ∈ Finset.univ.erase σ, C_ih τ) *
              (n : ℝ) ^ (-((k + (m + 1) : ℕ) : ℤ)) := by
            rw [mul_assoc, ← zpow_add₀ hnR_pos.ne']
            congr 2
            push_cast
            ring

/-- Asymptotic Cayley-length decay bound: for every `σ : Equiv.Perm (Fin k)`, there exists
`C ≥ 0` such that `‖Wg_{k, n}(σ)‖ ≤ C * n^{-(k + ℓ(σ))}` for all `n ≥ 2 * k!`. -/
theorem exists_norm_weingartenFun_le_mul_pow (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 * k.factorial ≤ n →
      ‖_root_.Weingarten.weingartenFun (n : ℂ) σ‖ ≤
        C * (n : ℝ) ^ (-((k + Perm.cayleyLength σ : ℕ) : ℤ)) := by
  obtain ⟨C, hC_nn, hC_le⟩ := exists_norm_weingartenFun_le_mul_pow_aux k k σ
  have hle : Perm.cayleyLength σ ≤ k := by
    simpa only [Fintype.card_fin] using Perm.cayleyLength_le_card σ
  refine ⟨C, hC_nn, fun n hn ↦ ?_⟩
  simpa only [min_eq_right hle] using hC_le n hn

private lemma tendsto_zero_of_norm_le_const_mul_inv {f : ℕ → ℂ} {C : ℝ} {N : ℕ}
    (hbound : ∀ n, N ≤ n → ‖f n‖ ≤ C * (n : ℝ)⁻¹) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ norm_nonneg (f n))
    (Filter.eventually_atTop.mpr ⟨N, hbound⟩) ?_
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [mul_zero] using hinv.const_mul C

/-- Large-dimension leading asymptotic of the unitary Weingarten function:
`n^{k + ℓ(σ)} * Wg_{k, n}(σ) → μ(⊥, σ)` as `n → ∞`, where `μ` is the Möbius function of
`PaperLib.Equiv.Perm.ReflectionOrder (Fin k)`. -/
theorem tendsto_pow_mul_weingartenFun (k : ℕ)
    [LocallyFiniteOrder (ReflectionOrder (Fin k))] (σ : Equiv.Perm (Fin k)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℂ) ^ (k + Perm.cayleyLength σ) * _root_.Weingarten.weingartenFun (n : ℂ) σ)
      Filter.atTop
      (nhds (IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin k))
        (toReflectionOrder σ))) := by
  induction hl : Perm.cayleyLength σ using Nat.strong_induction_on generalizing σ with
  | _ l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · have hσ1 : σ = 1 := Perm.cayleyLength_eq_zero_iff.mp hl
      subst hσ1
      have hbot : toReflectionOrder (1 : Equiv.Perm (Fin k)) =
          (⊥ : ReflectionOrder (Fin k)) := rfl
      rw [hbot, IncidenceAlgebra.mu_self, add_zero]
      have hev :
          (fun n : ℕ ↦ (n : ℂ) ^ k * _root_.Weingarten.weingartenFun (n : ℂ)
              (1 : Equiv.Perm (Fin k))) =ᶠ[Filter.atTop]
            fun n : ℕ ↦ 1 - ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)),
              _root_.Weingarten.weingartenFun (n : ℂ) τ *
                (n : ℂ) ^ (TauCeti.orbitCount τ) := by
        refine Filter.eventually_atTop.mpr ⟨2 * k.factorial, fun n hn ↦ ?_⟩
        have hk_le_n : k ≤ n := (Nat.self_le_factorial k).trans
          (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hn)
        have hconv := congrFun
          (_root_.Weingarten.permConv_weingartenFun_gramFun_natCast_eq_permDelta hk_le_n) 1
        rw [_root_.Weingarten.permConv_def,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin k))),
          inv_one, mul_one, _root_.Weingarten.gramFun_one,
          _root_.Weingarten.permDelta_one] at hconv
        have hmain := eq_sub_of_add_eq hconv
        rw [mul_comm] at hmain
        dsimp only
        rw [hmain]
        congr 1
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [_root_.Weingarten.gramFun_def, mul_one, Equiv.Perm.orbitCount_inv]
      refine Filter.Tendsto.congr' hev.symm ?_
      have hsum_zero : Filter.Tendsto
          (fun n : ℕ ↦ ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)),
            _root_.Weingarten.weingartenFun (n : ℂ) τ * (n : ℂ) ^ (TauCeti.orbitCount τ))
          Filter.atTop (nhds 0) := by
        have h0 : (0 : ℂ) = ∑ _τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), (0 : ℂ) := by simp
        rw [h0]
        refine tendsto_finset_sum_c _ fun τ hτ ↦ ?_
        have hτ_ne : τ ≠ 1 := (Finset.mem_erase.mp hτ).1
        have hlen_pos : 1 ≤ Perm.cayleyLength τ := by
          have hnz : Perm.cayleyLength τ ≠ 0 := mt Perm.cayleyLength_eq_zero_iff.mp hτ_ne
          omega
        obtain ⟨C, hC_nn, hC_le⟩ := exists_norm_weingartenFun_le_mul_pow k τ
        refine tendsto_zero_of_norm_le_const_mul_inv (C := C) (N := 2 * k.factorial) fun n hn ↦ ?_
        have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
        have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hnR_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have horb_le : TauCeti.orbitCount τ ≤ k := by
          simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using τ.orbitCount_le_card
        have hexp_eq : -((k + Perm.cayleyLength τ : ℕ) : ℤ) + (TauCeti.orbitCount τ : ℤ) =
            -((2 * Perm.cayleyLength τ : ℕ) : ℤ) := by
          rw [Perm.cayleyLength_def τ, Fintype.card_fin]
          omega
        calc ‖_root_.Weingarten.weingartenFun (n : ℂ) τ * (n : ℂ) ^ (TauCeti.orbitCount τ)‖
            = ‖_root_.Weingarten.weingartenFun (n : ℂ) τ‖ * (n : ℝ) ^ (TauCeti.orbitCount τ) := by
              rw [norm_mul, norm_pow, Complex.norm_natCast]
          _ ≤ (C * (n : ℝ) ^ (-((k + Perm.cayleyLength τ : ℕ) : ℤ))) *
                (n : ℝ) ^ (TauCeti.orbitCount τ : ℤ) := by
              rw [zpow_natCast]
              exact mul_le_mul_of_nonneg_right (hC_le n hn) (by positivity)
          _ = C * ((n : ℝ) ^ (-((k + Perm.cayleyLength τ : ℕ) : ℤ)) *
                (n : ℝ) ^ (TauCeti.orbitCount τ : ℤ)) := by ring
          _ = C * (n : ℝ) ^ (-((2 * Perm.cayleyLength τ : ℕ) : ℤ)) := by
              rw [← zpow_add₀ hnR_pos.ne', hexp_eq]
          _ ≤ C * (n : ℝ) ^ (-1 : ℤ) :=
              mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hnR_ge (by omega)) hC_nn
          _ = C * (n : ℝ)⁻¹ := by rw [zpow_neg_one]
      simpa only [sub_zero] using tendsto_const_nhds.sub hsum_zero
    · have hσ_ne : σ ≠ 1 := by
        intro h1
        rw [h1, Perm.cayleyLength_one] at hl
        omega
      have hbot_ne : (⊥ : ReflectionOrder (Fin k)) ≠ toReflectionOrder σ :=
        fun heq ↦ hσ_ne (toReflectionOrder.injective heq.symm)
      rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hbot_ne]
      have hmu_sum :
          ∑ x ∈ Finset.Ico (⊥ : ReflectionOrder (Fin k))
              (toReflectionOrder σ),
            IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin k)) x =
          ∑ τ ∈ Finset.univ.erase σ,
            if ReflectionLE τ σ then
              IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin k))
                (toReflectionOrder τ)
            else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun x _ ↦ ofReflectionOrder x)
          (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ ofReflectionOrder.injective h)
          (fun τ hτ ↦ ?_) (fun x _ ↦ by simp)
        · have hx' := Finset.mem_Ico.mp hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
          · intro heq
            exact hx'.2.ne (ofReflectionOrder.injective heq)
          · exact ofReflectionOrder_le_ofReflectionOrder.mpr hx'.2.le
        · have hτ' := Finset.mem_filter.mp hτ
          refine ⟨toReflectionOrder τ, Finset.mem_Ico.mpr ⟨bot_le, ?_⟩, rfl⟩
          exact lt_of_le_of_ne (toReflectionOrder_le_toReflectionOrder.mpr hτ'.2)
            fun heq ↦ (Finset.mem_erase.mp hτ'.1).1 (toReflectionOrder.injective heq)
      rw [hmu_sum]
      have hev :
          (fun n : ℕ ↦ (n : ℂ) ^ (k + Perm.cayleyLength σ) *
              _root_.Weingarten.weingartenFun (n : ℂ) σ) =ᶠ[Filter.atTop]
            fun n : ℕ ↦ -∑ τ ∈ Finset.univ.erase σ,
              _root_.Weingarten.weingartenFun (n : ℂ) τ *
                (n : ℂ) ^ (TauCeti.orbitCount (τ⁻¹ * σ) + Perm.cayleyLength σ) := by
        refine Filter.eventually_atTop.mpr ⟨2 * k.factorial, fun n hn ↦ ?_⟩
        have hk_le_n : k ≤ n := (Nat.self_le_factorial k).trans
          (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hn)
        have hconv := congrFun
          (_root_.Weingarten.permConv_weingartenFun_gramFun_natCast_eq_permDelta hk_le_n) σ
        rw [_root_.Weingarten.permConv_def,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ),
          inv_mul_cancel, _root_.Weingarten.gramFun_one,
          _root_.Weingarten.permDelta_of_ne_one hσ_ne] at hconv
        have hmain := eq_neg_of_add_eq_zero_left hconv
        calc (n : ℂ) ^ (k + Perm.cayleyLength σ) * _root_.Weingarten.weingartenFun (n : ℂ) σ
            = (_root_.Weingarten.weingartenFun (n : ℂ) σ * (n : ℂ) ^ k) *
                (n : ℂ) ^ (Perm.cayleyLength σ) := by
              rw [pow_add]
              ring
          _ = (-∑ τ ∈ Finset.univ.erase σ,
                _root_.Weingarten.weingartenFun (n : ℂ) τ *
                  _root_.Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ)) *
                (n : ℂ) ^ (Perm.cayleyLength σ) := by rw [hmain]
          _ = -∑ τ ∈ Finset.univ.erase σ,
                _root_.Weingarten.weingartenFun (n : ℂ) τ *
                  (n : ℂ) ^ (TauCeti.orbitCount (τ⁻¹ * σ) + Perm.cayleyLength σ) := by
              rw [neg_mul, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun τ _ ↦ ?_
              rw [_root_.Weingarten.gramFun_def, mul_assoc, pow_add]
      rw [← hl]
      refine Filter.Tendsto.congr' hev.symm ?_
      refine Filter.Tendsto.neg ?_
      refine tendsto_finset_sum_c _ fun τ hτ ↦ ?_
      have hτ_ne : τ ≠ σ := (Finset.mem_erase.mp hτ).1
      have hτ_inv_ne : τ⁻¹ * σ ≠ 1 := fun heq ↦ hτ_ne (inv_mul_eq_one.mp heq)
      have horb_le : TauCeti.orbitCount (τ⁻¹ * σ) ≤ k := by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using (τ⁻¹ * σ).orbitCount_le_card
      by_cases hle : ReflectionLE τ σ
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        have hlen_rem_pos : 1 ≤ Perm.cayleyLength (τ⁻¹ * σ) := by
          have hnz : Perm.cayleyLength (τ⁻¹ * σ) ≠ 0 :=
            mt Perm.cayleyLength_eq_zero_iff.mp hτ_inv_ne
          omega
        have hlen_eq : Perm.cayleyLength τ + Perm.cayleyLength (τ⁻¹ * σ) = Perm.cayleyLength σ :=
          Perm.reflectionLE_iff_cayleyLength.mp hle
        have hlt : Perm.cayleyLength τ < l := by omega
        have hexp : TauCeti.orbitCount (τ⁻¹ * σ) + Perm.cayleyLength σ =
            k + Perm.cayleyLength τ := by
          rw [← hlen_eq, Perm.cayleyLength_def (τ⁻¹ * σ), Fintype.card_fin]
          omega
        have hfun : (fun n : ℕ ↦
            _root_.Weingarten.weingartenFun (n : ℂ) τ *
              (n : ℂ) ^ (TauCeti.orbitCount (τ⁻¹ * σ) + Perm.cayleyLength σ)) =
            fun n : ℕ ↦ (n : ℂ) ^ (k + Perm.cayleyLength τ) *
              _root_.Weingarten.weingartenFun (n : ℂ) τ := by
          funext n
          rw [hexp, mul_comm]
        rw [hfun]
        exact ih _ hlt τ rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
        have htri : Perm.cayleyLength σ ≤
            Perm.cayleyLength τ + Perm.cayleyLength (τ⁻¹ * σ) := by
          simpa only [mul_inv_cancel_left] using Perm.cayleyLength_mul_le τ (τ⁻¹ * σ)
        have hstrict : Perm.cayleyLength σ + 1 ≤
            Perm.cayleyLength τ + Perm.cayleyLength (τ⁻¹ * σ) := by
          have hne : Perm.cayleyLength τ + Perm.cayleyLength (τ⁻¹ * σ) ≠ Perm.cayleyLength σ :=
            mt Perm.reflectionLE_iff_cayleyLength.mpr hle
          omega
        rw [Perm.cayleyLength_def (τ⁻¹ * σ), Fintype.card_fin] at hstrict
        obtain ⟨C, hC_nn, hC_le⟩ := exists_norm_weingartenFun_le_mul_pow k τ
        refine tendsto_zero_of_norm_le_const_mul_inv (C := C) (N := 2 * k.factorial) fun n hn ↦ ?_
        have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
        have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hnR_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hexp_le :
            -((k + Perm.cayleyLength τ : ℕ) : ℤ) +
                ((TauCeti.orbitCount (τ⁻¹ * σ) + Perm.cayleyLength σ : ℕ) : ℤ) ≤
              -1 := by
          omega
        calc ‖_root_.Weingarten.weingartenFun (n : ℂ) τ *
                (n : ℂ) ^ (TauCeti.orbitCount (τ⁻¹ * σ) + Perm.cayleyLength σ)‖
            = ‖_root_.Weingarten.weingartenFun (n : ℂ) τ‖ *
                (n : ℝ) ^ (TauCeti.orbitCount (τ⁻¹ * σ) + Perm.cayleyLength σ) := by
              rw [norm_mul, norm_pow, Complex.norm_natCast]
          _ ≤ (C * (n : ℝ) ^ (-((k + Perm.cayleyLength τ : ℕ) : ℤ))) *
                (n : ℝ) ^ ((TauCeti.orbitCount (τ⁻¹ * σ) + Perm.cayleyLength σ : ℕ) : ℤ) := by
              rw [zpow_natCast]
              exact mul_le_mul_of_nonneg_right (hC_le n hn) (by positivity)
          _ = C * ((n : ℝ) ^ (-((k + Perm.cayleyLength τ : ℕ) : ℤ)) *
                (n : ℝ) ^ ((TauCeti.orbitCount (τ⁻¹ * σ) + Perm.cayleyLength σ : ℕ) : ℤ)) := by
              ring
          _ = C * (n : ℝ) ^ (-((k + Perm.cayleyLength τ : ℕ) : ℤ) +
                ((TauCeti.orbitCount (τ⁻¹ * σ) + Perm.cayleyLength σ : ℕ) : ℤ)) := by
              rw [← zpow_add₀ hnR_pos.ne']
          _ ≤ C * (n : ℝ) ^ (-1 : ℤ) :=
              mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hnR_ge hexp_le) hC_nn
          _ = C * (n : ℝ)⁻¹ := by rw [zpow_neg_one]

end Weingarten

end PaperLib
