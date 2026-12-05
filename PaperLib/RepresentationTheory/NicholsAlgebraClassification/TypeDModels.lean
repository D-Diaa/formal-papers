/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.TypeDCollapse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Explicit Invertible Type-D Models for Alternating Groups

This module provides a general disjoint-support `τ`-cancellation lifting lemma and the five
purely algebraic Invertible Type-D permutation models covering every element of `alternatingGroup`
of order divisible by `4`:

1. `not_finite_inducedYD_of_cycle_4k`: a single `4k`-cycle (`k ≥ 3`),
2. `not_finite_inducedYD_of_cycles_4k_2l`: disjoint `(4k, 2l)`-cycles (`k ≥ 1, l ≥ 3`),
3. `not_finite_inducedYD_of_cycles_4_2`: disjoint `(4, 2)`-cycles via `S_3 ≀ C_2`,
4. `not_finite_inducedYD_of_cycles_4_4`: disjoint `(4, 4)`-cycles via two `4`-blocks,
5. `not_finite_inducedYD_of_cycles_8_2l`: disjoint `(8, 2l)`-cycles (`l ≥ 1`) via `GL_2(F_3)`.

All proofs use only standard Lean axioms with zero `sorry` and zero extra axioms.
-/

@[expose] public section

namespace NicholsAlgebra

open Equiv

section Lifting

universe u w

variable {K : Type u} {W : Type w} [Field K] [AddCommGroup W] [Module K W]

private lemma perm_apply_inv {α : Type*} (f : Perm α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (f : Perm α) (x : α) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

private lemma conj_swap {α : Type*} [DecidableEq α] (r : Perm α) (a b : α) :
    r * Equiv.swap a b * r⁻¹ = Equiv.swap (r a) (r b) := by
  ext x
  simp only [Perm.mul_apply, Equiv.swap_apply_def]
  by_cases h1 : r⁻¹ x = a
  · subst h1
    simp only [perm_apply_inv, ↓reduceIte]
  · by_cases h2 : r⁻¹ x = b
    · subst h2
      have h1' : x ≠ r a := fun h ↦ h1 (by rw [h, perm_inv_apply])
      simp only [h1, h1', perm_apply_inv, ↓reduceIte]
    · have h1' : x ≠ r a := fun h ↦ h1 (by rw [h, perm_inv_apply])
      have h2' : x ≠ r b := fun h ↦ h2 (by rw [h, perm_inv_apply])
      simp only [h1, h2, h1', h2', ↓reduceIte, perm_apply_inv]

private lemma sign_viaEmbeddingHom {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ι : α ↪ β) (e : Perm α) :
    Perm.sign (Perm.viaEmbeddingHom ι e) = Perm.sign e := by
  rw [Perm.viaEmbeddingHom_apply, Perm.viaEmbedding, Perm.sign_extendDomain]

private lemma cycleType_viaEmbeddingHom {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ι : α ↪ β) (e : Perm α) :
    (Perm.viaEmbeddingHom ι e).cycleType = e.cycleType := by
  rw [Perm.viaEmbeddingHom_apply, Perm.viaEmbedding]
  convert Perm.cycleType_extendDomain (Equiv.ofInjective ι ι.injective)

private lemma disjoint_viaEmbeddingHom_of_fix {α β : Type*}
    (ι : α ↪ β) (e : Perm α) {τ : Perm β} (hτ : ∀ a : α, τ (ι a) = ι a) :
    Perm.Disjoint (Perm.viaEmbeddingHom ι e) τ := by
  intro x
  by_cases hx : x ∈ Set.range ι
  · rcases hx with ⟨a, rfl⟩
    exact Or.inr (hτ a)
  · exact Or.inl (Perm.viaEmbedding_apply_of_notMem e ι x hx)

private lemma viaEmbeddingHom_trans_equiv {α β γ : Type*}
    (e : α ≃ β) (ι : β ↪ γ) {p : Perm α} {q : Perm β}
    (h : ∀ a : α, e (p a) = q (e a)) :
    Perm.viaEmbeddingHom (e.toEmbedding.trans ι) p = Perm.viaEmbeddingHom ι q := by
  ext x
  simp only [Perm.viaEmbeddingHom_apply]
  by_cases hx : x ∈ Set.range ι
  · rcases hx with ⟨b, rfl⟩
    have h1 : ι b = (e.toEmbedding.trans ι) (e.symm b) := by simp
    rw [h1, Perm.viaEmbedding_apply, ← h1, Perm.viaEmbedding_apply]
    simp [h (e.symm b)]
  · have hx' : x ∉ Set.range (e.toEmbedding.trans ι) := by
      rintro ⟨a, rfl⟩; exact hx ⟨e a, rfl⟩
    rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hx', Perm.viaEmbedding_apply_of_notMem _ _ _ hx]

/-- Disjoint-support `τ`-cancellation lifting lemma: lifts any Invertible Type-D model
`(R₀, S₀, r₀, s₀, t₀, c₀)` on `Perm α` along `ι : α ↪ Fin n` with disjoint tail `τ`
into `alternatingGroup (Fin n)`, yielding infinite-dimensionality of the Nichols algebra. -/
theorem not_finite_inducedYD_of_embed_invertible_typeD [CharZero K] [IsAlgClosed K]
    [Module.Finite K W] [Nontrivial W]
    {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (ι : α ↪ Fin n)
    {σ : alternatingGroup (Fin n)}
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W))
    {R₀ S₀ : Set (Perm α)} {r₀ s₀ t₀ c₀ : Perm α} {τ : Perm (Fin n)}
    (hσ_eq : (σ : Perm (Fin n)) = Perm.viaEmbeddingHom ι r₀ * τ)
    (hτ_fix : ∀ a : α, τ (ι a) = ι a)
    (hdisj₀ : Disjoint R₀ S₀)
    (hr₀ : r₀ ∈ R₀) (hs₀ : s₀ ∈ S₀)
    (hR₀_conj : ∀ x ∈ R₀, IsConj x r₀)
    (hS₀_conj : ∀ y ∈ S₀, IsConj y r₀)
    (hR₀_act : ∀ a ∈ R₀ ∪ S₀, ∀ x ∈ R₀, conjAct a x ∈ R₀)
    (hS₀_act : ∀ a ∈ R₀ ∪ S₀, ∀ y ∈ S₀, conjAct a y ∈ S₀)
    (hR₀_t : ∀ x ∈ R₀, conjAct t₀ x ∈ R₀)
    (hS₀_t : ∀ y ∈ S₀, conjAct t₀ y ∈ S₀)
    (ht₀_sign : Perm.sign t₀ = 1)
    (hsq₀ : (r₀ * s₀) ^ 2 ≠ (s₀ * r₀) ^ 2)
    (ht₀_inv : conjAct t₀ (r₀ * s₀) = (r₀ * s₀)⁻¹)
    (hc₀_sign : Perm.sign c₀ = -1)
    (hc₀_comm : Commute c₀ r₀) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) := by
  let E : Perm α →* Perm (Fin n) := Perm.viaEmbeddingHom ι
  have hτinv_fix : ∀ a : α, τ⁻¹ (ι a) = ι a := fun a ↦ by
    apply τ.injective; rw [perm_apply_inv, hτ_fix a]
  have hdisj_τ : ∀ p : Perm α, Perm.Disjoint (E p) τ := fun p ↦
    disjoint_viaEmbeddingHom_of_fix ι p hτ_fix
  have hdisj_τinv : ∀ p : Perm α, Perm.Disjoint (E p) τ⁻¹ := fun p ↦
    disjoint_viaEmbeddingHom_of_fix ι p hτinv_fix
  have hcomm_τ : ∀ p : Perm α, Commute (E p) τ := fun p ↦ (hdisj_τ p).commute
  have hcomm_τinv : ∀ p : Perm α, Commute (E p) τ⁻¹ := fun p ↦ (hdisj_τinv p).commute
  have hE_sign : ∀ p : Perm α, Perm.sign (E p) = Perm.sign p := fun p ↦
    sign_viaEmbeddingHom ι p
  have hsign_r₀τ : Perm.sign (E r₀) * Perm.sign τ = 1 := by
    have h := Perm.mem_alternatingGroup.mp σ.2
    rwa [hσ_eq, map_mul] at h
  have hodd_cent : Perm.sign (E c₀) = -1 ∧ Commute (E c₀) (σ : Perm (Fin n)) := by
    refine ⟨by rw [hE_sign, hc₀_sign], ?_⟩
    rw [hσ_eq]
    exact (hc₀_comm.map E).mul_right (hcomm_τ c₀)
  have hmem_conjA : ∀ g : alternatingGroup (Fin n),
      IsConj (g : Perm (Fin n)) (σ : Perm (Fin n)) →
        g ∈ conjClass (alternatingGroup (Fin n)) σ := by
    intro g hconj
    rcases isConj_iff.mp hconj.symm with ⟨u, hu⟩
    by_cases hsu : Perm.sign u = 1
    · refine ⟨⟨u, Perm.mem_alternatingGroup.mpr hsu⟩, Subtype.ext ?_⟩
      change u * (σ : Perm (Fin n)) * u⁻¹ = (g : Perm (Fin n))
      exact hu
    · have hsu_neg : Perm.sign u = -1 := by
        rcases Int.units_eq_one_or (Perm.sign u) with h1 | h2
        · exact absurd h1 hsu
        · exact h2
      have hsign_uc : Perm.sign (u * E c₀) = 1 := by
        rw [map_mul, hsu_neg, hodd_cent.1]; decide
      refine ⟨⟨u * E c₀, Perm.mem_alternatingGroup.mpr hsign_uc⟩, Subtype.ext ?_⟩
      change (u * E c₀) * (σ : Perm (Fin n)) * (u * E c₀)⁻¹ = (g : Perm (Fin n))
      calc (u * E c₀) * (σ : Perm (Fin n)) * (u * E c₀)⁻¹
          = u * (E c₀ * (σ : Perm (Fin n)) * (E c₀)⁻¹) * u⁻¹ := by group
        _ = u * (σ : Perm (Fin n)) * u⁻¹ := by
          rw [hodd_cent.2.eq, mul_inv_cancel_right]
        _ = (g : Perm (Fin n)) := hu
  have hconj_sign : ∀ {x y : Perm α}, IsConj x y → Perm.sign x = Perm.sign y := by
    intro x y hxy; rcases isConj_iff.mp hxy with ⟨u, rfl⟩
    rw [map_mul, map_mul, map_inv, mul_comm (Perm.sign u), mul_assoc, mul_inv_cancel, mul_one]
  have hct_E : ∀ p : Perm α, (E p).cycleType = p.cycleType := fun p ↦
    cycleType_viaEmbeddingHom ι p
  let R : Set (alternatingGroup (Fin n)) := {g | ∃ x ∈ R₀, (g : Perm (Fin n)) = E x * τ}
  let S : Set (alternatingGroup (Fin n)) := {g | ∃ y ∈ S₀, (g : Perm (Fin n)) = E y * τ⁻¹}
  have hRsub : R ⊆ conjClass (alternatingGroup (Fin n)) σ := by
    rintro g ⟨x, hxR, hgx⟩
    apply hmem_conjA
    rw [Perm.isConj_iff_cycleType_eq, hgx, hσ_eq, (hdisj_τ x).cycleType_mul,
      (hdisj_τ r₀).cycleType_mul, hct_E, hct_E,
      Perm.isConj_iff_cycleType_eq.mp (hR₀_conj x hxR)]
  have hSsub : S ⊆ conjClass (alternatingGroup (Fin n)) σ := by
    rintro g ⟨y, hyS, hgy⟩
    apply hmem_conjA
    rw [Perm.isConj_iff_cycleType_eq, hgy, hσ_eq, (hdisj_τinv y).cycleType_mul,
      (hdisj_τ r₀).cycleType_mul, hct_E, hct_E, Perm.cycleType_inv,
      Perm.isConj_iff_cycleType_eq.mp (hS₀_conj y hyS)]
  have hdisj : Disjoint R S := by
    rw [Set.disjoint_left]
    rintro g ⟨x, hxR, hgx⟩ ⟨y, hyS, hgy⟩
    have hxy : x = y := by
      ext a
      have heq : (E x * τ) (ι a) = (E y * τ⁻¹) (ι a) := by rw [← hgx, hgy]
      simp only [Perm.mul_apply, hτ_fix a, hτinv_fix a, E, Perm.viaEmbeddingHom_apply,
        Perm.viaEmbedding_apply] at heq
      exact ι.injective heq
    exact Set.disjoint_left.mp hdisj₀ hxR (hxy ▸ hyS)
  let r : alternatingGroup (Fin n) := σ
  have hrR : r ∈ R := ⟨r₀, hr₀, hσ_eq⟩
  have hs_memA : E s₀ * τ⁻¹ ∈ alternatingGroup (Fin n) := by
    rw [Perm.mem_alternatingGroup, map_mul, hE_sign, hconj_sign (hS₀_conj s₀ hs₀),
      ← hE_sign r₀, map_inv]
    have hinv : (Perm.sign τ)⁻¹ = Perm.sign τ := by
      rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
    rw [hinv, hsign_r₀τ]
  let s : alternatingGroup (Fin n) := ⟨E s₀ * τ⁻¹, hs_memA⟩
  have hsS : s ∈ S := ⟨s₀, hs₀, rfl⟩
  have ht_memA : E t₀ ∈ alternatingGroup (Fin n) := by
    rw [Perm.mem_alternatingGroup, hE_sign, ht₀_sign]
  let t : alternatingGroup (Fin n) := ⟨E t₀, ht_memA⟩
  have hconj_form : ∀ (a₀ x₀ : Perm α) (z w : Perm (Fin n)),
      Commute (E a₀) z → Commute (E a₀) w → Commute (E x₀) z → Commute z w →
      (E a₀ * z) * (E x₀ * w) * (E a₀ * z)⁻¹ = E (conjAct a₀ x₀) * w := by
    intro a₀ x₀ z w haz haw hxz hzw
    calc (E a₀ * z) * (E x₀ * w) * (E a₀ * z)⁻¹
        = E a₀ * (z * E x₀) * w * z⁻¹ * (E a₀)⁻¹ := by group
      _ = E a₀ * (E x₀ * z) * w * z⁻¹ * (E a₀)⁻¹ := by rw [hxz.symm.eq]
      _ = E a₀ * E x₀ * (z * w * z⁻¹) * (E a₀)⁻¹ := by group
      _ = E a₀ * E x₀ * w * (E a₀)⁻¹ := by rw [hzw.eq, mul_inv_cancel_right]
      _ = E a₀ * E x₀ * (w * (E a₀)⁻¹) := by group
      _ = E a₀ * E x₀ * ((E a₀)⁻¹ * w) := by rw [haw.inv_left.symm.eq]
      _ = (E a₀ * E x₀ * (E a₀)⁻¹) * w := by group
      _ = E (conjAct a₀ x₀) * w := by simp [conjAct_apply, map_mul, map_inv]
  have hR_act : ∀ a ∈ R ∪ S, ∀ x ∈ R, conjAct a x ∈ R := by
    rintro a (⟨a₀, ha₀, hga⟩ | ⟨a₀, ha₀, hga⟩) x ⟨x₀, hx₀, hgx⟩
    · refine ⟨conjAct a₀ x₀, hR₀_act a₀ (Or.inl ha₀) x₀ hx₀, ?_⟩
      change (a : Perm (Fin n)) * (x : Perm (Fin n)) * (a : Perm (Fin n))⁻¹ = _
      rw [hga, hgx]
      exact hconj_form a₀ x₀ τ τ
        (hcomm_τ a₀) (hcomm_τ a₀) (hcomm_τ x₀) (Commute.refl τ)
    · refine ⟨conjAct a₀ x₀, hR₀_act a₀ (Or.inr ha₀) x₀ hx₀, ?_⟩
      change (a : Perm (Fin n)) * (x : Perm (Fin n)) * (a : Perm (Fin n))⁻¹ = _
      rw [hga, hgx]
      exact hconj_form a₀ x₀ τ⁻¹ τ (hcomm_τinv a₀) (hcomm_τ a₀) (hcomm_τinv x₀)
        (Commute.inv_left (Commute.refl τ))
  have hS_act : ∀ a ∈ R ∪ S, ∀ y ∈ S, conjAct a y ∈ S := by
    rintro a (⟨a₀, ha₀, hga⟩ | ⟨a₀, ha₀, hga⟩) y ⟨y₀, hy₀, hgy⟩
    · refine ⟨conjAct a₀ y₀, hS₀_act a₀ (Or.inl ha₀) y₀ hy₀, ?_⟩
      change (a : Perm (Fin n)) * (y : Perm (Fin n)) * (a : Perm (Fin n))⁻¹ = _
      rw [hga, hgy]
      exact hconj_form a₀ y₀ τ τ⁻¹ (hcomm_τ a₀) (hcomm_τinv a₀) (hcomm_τ y₀)
        (Commute.inv_right (Commute.refl τ))
    · refine ⟨conjAct a₀ y₀, hS₀_act a₀ (Or.inr ha₀) y₀ hy₀, ?_⟩
      change (a : Perm (Fin n)) * (y : Perm (Fin n)) * (a : Perm (Fin n))⁻¹ = _
      rw [hga, hgy]
      exact hconj_form a₀ y₀ τ⁻¹ τ⁻¹
        (hcomm_τinv a₀) (hcomm_τinv a₀) (hcomm_τinv y₀) (Commute.refl τ⁻¹)
  have hR_t : ∀ x ∈ R, conjAct t x ∈ R := by
    rintro x ⟨x₀, hx₀, hgx⟩
    refine ⟨conjAct t₀ x₀, hR₀_t x₀ hx₀, ?_⟩
    change (t : Perm (Fin n)) * (x : Perm (Fin n)) * (t : Perm (Fin n))⁻¹ = _
    rw [hgx]; dsimp only [t]
    have := hconj_form t₀ x₀ 1 τ (Commute.one_right _) (hcomm_τ t₀) (Commute.one_right _)
      (Commute.one_left _)
    simpa using this
  have hS_t : ∀ y ∈ S, conjAct t y ∈ S := by
    rintro y ⟨y₀, hy₀, hgy⟩
    refine ⟨conjAct t₀ y₀, hS₀_t y₀ hy₀, ?_⟩
    change (t : Perm (Fin n)) * (y : Perm (Fin n)) * (t : Perm (Fin n))⁻¹ = _
    rw [hgy]; dsimp only [t]
    simpa using hconj_form t₀ y₀ 1 τ⁻¹ (Commute.one_right _) (hcomm_τinv t₀)
      (Commute.one_right _) (Commute.one_left _)
  have hrs_val : ((r * s : alternatingGroup (Fin n)) : Perm (Fin n)) = E (r₀ * s₀) := by
    change (σ : Perm (Fin n)) * (E s₀ * τ⁻¹) = E (r₀ * s₀)
    rw [hσ_eq, map_mul]
    calc E r₀ * τ * (E s₀ * τ⁻¹) = E r₀ * (τ * E s₀) * τ⁻¹ := by group
      _ = E r₀ * (E s₀ * τ) * τ⁻¹ := by rw [(hcomm_τ s₀).symm.eq]
      _ = E r₀ * E s₀ := by group
  have hsr_val : ((s * r : alternatingGroup (Fin n)) : Perm (Fin n)) = E (s₀ * r₀) := by
    change (E s₀ * τ⁻¹) * (σ : Perm (Fin n)) = E (s₀ * r₀)
    rw [hσ_eq, map_mul]
    calc E s₀ * τ⁻¹ * (E r₀ * τ) = E s₀ * (τ⁻¹ * E r₀) * τ := by group
      _ = E s₀ * (E r₀ * τ⁻¹) * τ := by rw [(hcomm_τinv r₀).symm.eq]
      _ = E s₀ * E r₀ := by group
  have hsq_ne : (r * s) ^ 2 ≠ (s * r) ^ 2 := fun h ↦ by
    have hval := congrArg Subtype.val h
    simp only [Subgroup.coe_pow, hrs_val, hsr_val, ← map_pow] at hval
    exact hsq₀ (Perm.viaEmbeddingHom_injective ι hval)
  have ht_inv : conjAct t (r * s) = (r * s)⁻¹ := by
    apply Subtype.ext
    change (E t₀) * ((r * s : alternatingGroup (Fin n)) : Perm (Fin n)) * (E t₀)⁻¹ =
      ((r * s : alternatingGroup (Fin n)) : Perm (Fin n))⁻¹
    rw [hrs_val, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg E ht₀_inv
  exact not_finite_inducedYD_of_invertible_typeD ρ hRsub hSsub hdisj hrR hsS
    hR_act hS_act hR_t hS_t hsq_ne ht_inv

end Lifting

section Models

universe u w

variable {K : Type u} {W : Type w} [Field K] [CharZero K] [IsAlgClosed K]
  [AddCommGroup W] [Module K W] [Module.Finite K W] [Nontrivial W]

private lemma finRotate_val_of_lt {N : ℕ} (j : Fin N) (hj : j.1 + 1 < N) :
    (finRotate N j).1 = j.1 + 1 := by
  have h1 : ∀ (m : ℕ) (hm : m + 1 = N) (x : Fin N), x.1 < m →
      (finRotate N x).1 = x.1 + 1 := by
    intro m hm x hx; subst hm
    have hnl : x ≠ Fin.last m := fun heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    exact coe_finRotate_of_ne_last hnl
  exact h1 (N - 1) (by omega) j (by omega)

private lemma finRotate_val_last {N : ℕ} (hN : 1 ≤ N) (j : Fin N) (hj : j.1 + 1 = N) :
    (finRotate N j).1 = 0 := by
  have h1 : ∀ (m : ℕ) (hm : m + 1 = N) (x : Fin N), x.1 = m → (finRotate N x).1 = 0 := by
    intro m hm x hx; subst hm
    have : x = Fin.last m := Fin.ext hx
    rw [this, finRotate_last]; rfl
  exact h1 (N - 1) (by omega) j (by omega)

private lemma mod4_finRotate {k : ℕ} (hk : 1 ≤ k) (i : Fin (4 * k)) :
    ((finRotate (4 * k) i).1 : ZMod 4) = (i.1 : ZMod 4) + 1 := by
  have hval : (finRotate (4 * k) i).1 = (i.1 + 1) % (4 * k) := by
    by_cases hlt : i.1 + 1 < 4 * k
    · rw [finRotate_val_of_lt i hlt, Nat.mod_eq_of_lt hlt]
    · have heq : i.1 + 1 = 4 * k := by omega
      rw [finRotate_val_last (by omega) i heq, heq, Nat.mod_self]
  rw [hval]
  have h4 : (i.1 + 1) % (4 * k) ≡ i.1 + 1 [MOD 4] :=
    (Nat.mod_modEq (i.1 + 1) (4 * k)).of_dvd (dvd_mul_right 4 k)
  simpa [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ 4).mpr h4

private lemma mod4_finRotate_inv {k : ℕ} (hk : 1 ≤ k) (i : Fin (4 * k)) :
    (((finRotate (4 * k))⁻¹ i).1 : ZMod 4) = (i.1 : ZMod 4) + 3 := by
  have h := mod4_finRotate hk ((finRotate (4 * k))⁻¹ i)
  rw [perm_apply_inv] at h
  have h3 : (3 : ZMod 4) + 1 = 0 := by decide
  calc (((finRotate (4 * k))⁻¹ i).1 : ZMod 4)
      = (((finRotate (4 * k))⁻¹ i).1 : ZMod 4) + 1 + 3 := by
        rw [add_assoc, add_comm (1 : ZMod 4) 3, h3, add_zero]
    _ = (i.1 : ZMod 4) + 3 := by rw [← h]

private lemma mod4_conjAct_shift {N : ℕ} {a x : Perm (Fin N)} {δ γ : ZMod 4}
    (ha : ∀ i, ((a i).1 : ZMod 4) = (i.1 : ZMod 4) + δ)
    (hx : ∀ i, ((x i).1 : ZMod 4) = (i.1 : ZMod 4) + γ) :
    ∀ i, (((conjAct a x) i).1 : ZMod 4) = (i.1 : ZMod 4) + γ := by
  have hainv : ∀ j, ((a⁻¹ j).1 : ZMod 4) = (j.1 : ZMod 4) - δ := fun j ↦ by
    have h := ha (a⁻¹ j)
    rw [perm_apply_inv] at h
    linear_combination -h
  intro i
  change ((a (x (a⁻¹ i))).1 : ZMod 4) = (i.1 : ZMod 4) + γ
  rw [ha, hx, hainv]
  ring

private lemma sign_finRotate_of_even {N : ℕ} (hN : 1 ≤ N) (he : Even N) :
    Perm.sign (finRotate N) = -1 := by
  rw [sign_finRotate]
  rcases he with ⟨m, rfl⟩
  have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
  exact hodd.neg_one_pow

private lemma conjAct_swap_pair_three_cycle {α : Type*} [DecidableEq α]
    (a₀ a₁ a₂ b₀ b₁ b₂ : α)
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂)
    (hb01 : b₀ ≠ b₁) (hb02 : b₀ ≠ b₂) (hb12 : b₁ ≠ b₂)
    (hab00 : a₀ ≠ b₀) (hab01 : a₀ ≠ b₁) (hab02 : a₀ ≠ b₂)
    (hab10 : a₁ ≠ b₀) (hab11 : a₁ ≠ b₁) (hab12 : a₁ ≠ b₂)
    (hab20 : a₂ ≠ b₀) (hab21 : a₂ ≠ b₁) (hab22 : a₂ ≠ b₂) :
    let u : Perm α := Equiv.swap a₀ a₁ * Equiv.swap a₁ a₂
    let v : Perm α := Equiv.swap b₀ b₁ * Equiv.swap b₁ b₂
    let t : Perm α := Equiv.swap a₁ a₂ * Equiv.swap b₁ b₂
    conjAct t (v * u⁻¹) = (v * u⁻¹)⁻¹ := by
  intro u v t
  have ht_inv : t⁻¹ = t := by
    have hc : Commute (Equiv.swap a₁ a₂) (Equiv.swap b₁ b₂) := by
      change Equiv.swap a₁ a₂ * Equiv.swap b₁ b₂ = Equiv.swap b₁ b₂ * Equiv.swap a₁ a₂
      ext x
      simp only [Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [show t = Equiv.swap a₁ a₂ * Equiv.swap b₁ b₂ from rfl, mul_inv_rev,
      Equiv.swap_inv, Equiv.swap_inv, hc.eq]
  have hvu_inv : (v * u⁻¹)⁻¹ = u * v⁻¹ := by rw [mul_inv_rev, inv_inv]
  rw [conjAct_apply, ht_inv, hvu_inv]
  have hu_eval : u a₀ = a₁ ∧ u a₁ = a₂ ∧ u a₂ = a₀ := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [u, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
    · simp only [u, Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    · simp only [u, Perm.mul_apply, Equiv.swap_apply_right]
  have hv_eval : v b₀ = b₁ ∧ v b₁ = b₂ ∧ v b₂ = b₀ := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [v, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hb01 hb02, Equiv.swap_apply_left]
    · simp only [v, Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hb02.symm hb12.symm]
    · simp only [v, Perm.mul_apply, Equiv.swap_apply_right]
  have hu_fix : ∀ x, x ≠ a₀ → x ≠ a₁ → x ≠ a₂ → u x = x := fun x h0 h1 h2 ↦ by
    simp only [u, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hv_fix : ∀ x, x ≠ b₀ → x ≠ b₁ → x ≠ b₂ → v x = x := fun x h0 h1 h2 ↦ by
    simp only [v, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_of_ne_of_ne h0 h1]
  have huinv_eval : u⁻¹ a₁ = a₀ ∧ u⁻¹ a₂ = a₁ ∧ u⁻¹ a₀ = a₂ :=
    ⟨by apply u.injective; rw [perm_apply_inv, hu_eval.1],
     by apply u.injective; rw [perm_apply_inv, hu_eval.2.1],
     by apply u.injective; rw [perm_apply_inv, hu_eval.2.2]⟩
  have hvinv_eval : v⁻¹ b₁ = b₀ ∧ v⁻¹ b₂ = b₁ ∧ v⁻¹ b₀ = b₂ :=
    ⟨by apply v.injective; rw [perm_apply_inv, hv_eval.1],
     by apply v.injective; rw [perm_apply_inv, hv_eval.2.1],
     by apply v.injective; rw [perm_apply_inv, hv_eval.2.2]⟩
  have huinv_fix : ∀ x, x ≠ a₀ → x ≠ a₁ → x ≠ a₂ → u⁻¹ x = x := fun x h0 h1 h2 ↦ by
    apply u.injective; rw [perm_apply_inv, hu_fix x h0 h1 h2]
  have hvinv_fix : ∀ x, x ≠ b₀ → x ≠ b₁ → x ≠ b₂ → v⁻¹ x = x := fun x h0 h1 h2 ↦ by
    apply v.injective; rw [perm_apply_inv, hv_fix x h0 h1 h2]
  have ht_eval : t a₀ = a₀ ∧ t a₁ = a₂ ∧ t a₂ = a₁ ∧ t b₀ = b₀ ∧ t b₁ = b₂ ∧ t b₂ = b₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [t, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab01 hab02,
        Equiv.swap_apply_of_ne_of_ne h01 h02]
    · simp only [t, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab11 hab12,
        Equiv.swap_apply_left]
    · simp only [t, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab21 hab22,
        Equiv.swap_apply_right]
    · simp only [t, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hb01 hb02,
        Equiv.swap_apply_of_ne_of_ne hab10.symm hab20.symm]
    · simp only [t, Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hab12.symm hab22.symm]
    · simp only [t, Perm.mul_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab11.symm hab21.symm]
  ext x
  simp only [Perm.mul_apply]
  by_cases hx0 : x = a₀
  · rw [hx0, ht_eval.1, huinv_eval.2.2, hv_fix a₂ hab20 hab21 hab22, ht_eval.2.2.1,
      hvinv_fix a₀ hab00 hab01 hab02, hu_eval.1]
  · by_cases hx1 : x = a₁
    · rw [hx1, ht_eval.2.1, huinv_eval.2.1, hv_fix a₁ hab10 hab11 hab12, ht_eval.2.1,
        hvinv_fix a₁ hab10 hab11 hab12, hu_eval.2.1]
    · by_cases hx2 : x = a₂
      · rw [hx2, ht_eval.2.2.1, huinv_eval.1, hv_fix a₀ hab00 hab01 hab02, ht_eval.1,
          hvinv_fix a₂ hab20 hab21 hab22, hu_eval.2.2]
      · by_cases hy0 : x = b₀
        · rw [hy0, ht_eval.2.2.2.1, huinv_fix b₀ hab00.symm hab10.symm hab20.symm, hv_eval.1,
            ht_eval.2.2.2.2.1, hvinv_eval.2.2, hu_fix b₂ hab02.symm hab12.symm hab22.symm]
        · by_cases hy1 : x = b₁
          · rw [hy1, ht_eval.2.2.2.2.1, huinv_fix b₂ hab02.symm hab12.symm hab22.symm, hv_eval.2.2,
              ht_eval.2.2.2.1, hvinv_eval.1, hu_fix b₀ hab00.symm hab10.symm hab20.symm]
          · by_cases hy2 : x = b₂
            · rw [hy2, ht_eval.2.2.2.2.2, huinv_fix b₁ hab01.symm hab11.symm hab21.symm,
                hv_eval.2.1, ht_eval.2.2.2.2.2, hvinv_eval.2.1,
                hu_fix b₁ hab01.symm hab11.symm hab21.symm]
            · have ht_x : t x = x := by
                simp only [t, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hy1 hy2,
                  Equiv.swap_apply_of_ne_of_ne hx1 hx2]
              rw [ht_x, huinv_fix x hx0 hx1 hx2, hv_fix x hy0 hy1 hy2, ht_x,
                hvinv_fix x hy0 hy1 hy2, hu_fix x hx0 hx1 hx2]

/-- Model 1: Single `4k`-cycle (`k ≥ 3`) with disjoint tail `τ`. -/
theorem not_finite_inducedYD_of_cycle_4k {n k : ℕ} (hk : 3 ≤ k)
    (ι : Fin (4 * k) ↪ Fin n) {σ : alternatingGroup (Fin n)} {τ : Perm (Fin n)}
    (hσ_eq : (σ : Perm (Fin n)) = Perm.viaEmbeddingHom ι (finRotate (4 * k)) * τ)
    (hτ_fix : ∀ a : Fin (4 * k), τ (ι a) = ι a)
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) := by
  let N := 4 * k
  let r₀ : Perm (Fin N) := finRotate N
  let p0 : Fin N := ⟨0, by omega⟩
  let p1 : Fin N := ⟨1, by omega⟩
  let p4 : Fin N := ⟨4, by omega⟩
  let p5 : Fin N := ⟨5, by omega⟩
  let p8 : Fin N := ⟨8, by omega⟩
  let p9 : Fin N := ⟨9, by omega⟩
  let u : Perm (Fin N) := Equiv.swap p0 p4 * Equiv.swap p4 p8
  let s₀ : Perm (Fin N) := conjAct u r₀⁻¹
  let t₀ : Perm (Fin N) := Equiv.swap p4 p8 * Equiv.swap p5 p9
  have hne : ∀ {a b : Fin N}, a.1 ≠ b.1 → a ≠ b := fun h heq ↦ h (congrArg Fin.val heq)
  have h80 : p8 ≠ p0 := hne (by simp [p8, p0])
  have h84 : p8 ≠ p4 := hne (by simp [p8, p4])
  have h94 : p9 ≠ p4 := hne (by simp [p9, p4])
  have h98 : p9 ≠ p8 := hne (by simp [p9, p8])
  have h54 : p5 ≠ p4 := hne (by simp [p5, p4])
  have h58 : p5 ≠ p8 := hne (by simp [p5, p8])
  have hu_mod4 : ∀ i : Fin N, ((u i).1 : ZMod 4) = (i.1 : ZMod 4) + 0 := by
    intro i; simp only [u, Perm.mul_apply, add_zero]
    by_cases h4 : i = p4
    · subst h4
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h80 h84]
      change ((8 : ℕ) : ZMod 4) = ((4 : ℕ) : ZMod 4); decide
    · by_cases h8 : i = p8
      · subst h8
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        change ((0 : ℕ) : ZMod 4) = ((8 : ℕ) : ZMod 4); decide
      · rw [Equiv.swap_apply_of_ne_of_ne h4 h8]
        by_cases h0 : i = p0
        · subst h0; rw [Equiv.swap_apply_left]
          change ((4 : ℕ) : ZMod 4) = ((0 : ℕ) : ZMod 4); decide
        · rw [Equiv.swap_apply_of_ne_of_ne h0 h4]
  have ht₀_mod4 : ∀ i : Fin N, ((t₀ i).1 : ZMod 4) = (i.1 : ZMod 4) + 0 := by
    intro i; simp only [t₀, Perm.mul_apply, add_zero]
    by_cases h5 : i = p5
    · subst h5
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h94 h98]
      change ((9 : ℕ) : ZMod 4) = ((5 : ℕ) : ZMod 4); decide
    · by_cases h9 : i = p9
      · subst h9
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h54 h58]
        change ((5 : ℕ) : ZMod 4) = ((9 : ℕ) : ZMod 4); decide
      · rw [Equiv.swap_apply_of_ne_of_ne h5 h9]
        by_cases h4 : i = p4
        · subst h4; rw [Equiv.swap_apply_left]
          change ((8 : ℕ) : ZMod 4) = ((4 : ℕ) : ZMod 4); decide
        · by_cases h8 : i = p8
          · subst h8; rw [Equiv.swap_apply_right]
            change ((4 : ℕ) : ZMod 4) = ((8 : ℕ) : ZMod 4); decide
          · rw [Equiv.swap_apply_of_ne_of_ne h4 h8]
  have hr₀_mod4 : ∀ i : Fin N, ((r₀ i).1 : ZMod 4) = (i.1 : ZMod 4) + 1 :=
    mod4_finRotate (by omega)
  have hs₀_mod4 : ∀ i : Fin N, ((s₀ i).1 : ZMod 4) = (i.1 : ZMod 4) + 3 :=
    mod4_conjAct_shift hu_mod4 (mod4_finRotate_inv (by omega))
  let R₀ : Set (Perm (Fin N)) :=
    {x | IsConj x r₀ ∧ ∀ i : Fin N, ((x i).1 : ZMod 4) = (i.1 : ZMod 4) + 1}
  let S₀ : Set (Perm (Fin N)) :=
    {y | IsConj y r₀ ∧ ∀ i : Fin N, ((y i).1 : ZMod 4) = (i.1 : ZMod 4) + 3}
  have hs₀_conj : IsConj s₀ r₀ :=
    (isConj_iff.mpr ⟨u, rfl⟩).symm.trans
      (Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv r₀))
  have hr₀_p : r₀ p0 = p1 ∧ r₀ p4 = p5 ∧ r₀ p8 = p9 :=
    ⟨Fin.ext (finRotate_val_of_lt p0 (by dsimp [p0, N]; omega)),
      Fin.ext (finRotate_val_of_lt p4 (by dsimp [p4, N]; omega)),
      Fin.ext (finRotate_val_of_lt p8 (by dsimp [p8, N]; omega))⟩
  have hru_eq : conjAct r₀ u = Equiv.swap p1 p5 * Equiv.swap p5 p9 := by
    change r₀ * (Equiv.swap p0 p4 * Equiv.swap p4 p8) * r₀⁻¹ = _
    have hconj : r₀ * (Equiv.swap p0 p4 * Equiv.swap p4 p8) * r₀⁻¹ =
        (r₀ * Equiv.swap p0 p4 * r₀⁻¹) * (r₀ * Equiv.swap p4 p8 * r₀⁻¹) := by group
    rw [hconj, conj_swap, conj_swap, hr₀_p.1, hr₀_p.2.1, hr₀_p.2.2]
  have hrs_eq : r₀ * s₀ = (Equiv.swap p1 p5 * Equiv.swap p5 p9) * u⁻¹ := by
    calc r₀ * s₀ = (r₀ * u * r₀⁻¹) * u⁻¹ := by simp [s₀, conjAct_apply, mul_assoc]
      _ = (Equiv.swap p1 p5 * Equiv.swap p5 p9) * u⁻¹ := by rw [← hru_eq]; rfl
  have hsq₀ : (r₀ * s₀) ^ 2 ≠ (s₀ * r₀) ^ 2 := by
    intro heq
    have h1 := congrArg (fun f : Perm (Fin N) ↦ f p1) heq
    have hu_fix : ∀ x : Fin N, x ≠ p0 → x ≠ p4 → x ≠ p8 → u x = x :=
      fun x h0 h4 h8 ↦ by
        simp [u, Equiv.swap_apply_of_ne_of_ne h4 h8, Equiv.swap_apply_of_ne_of_ne h0 h4]
    have huinv_fix : ∀ x : Fin N, x ≠ p0 → x ≠ p4 → x ≠ p8 → u⁻¹ x = x :=
      fun x h0 h4 h8 ↦ by
        apply u.injective; rw [perm_apply_inv, hu_fix x h0 h4 h8]
    have hlhs : ((r₀ * s₀) ^ 2) p1 = p9 := by
      simp only [sq, hrs_eq, Perm.mul_apply]
      rw [huinv_fix p1 (hne (by simp [p1, p0])) (hne (by simp [p1, p4])) (hne (by simp [p1, p8])),
        Equiv.swap_apply_of_ne_of_ne (hne (by simp [p1, p5]) : p1 ≠ p5)
          (hne (by simp [p1, p9]) : p1 ≠ p9),
        Equiv.swap_apply_left,
        huinv_fix p5 (hne (by simp [p5, p0])) (hne (by simp [p5, p4])) (hne (by simp [p5, p8])),
        Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (hne (by simp [p9, p1]) : p9 ≠ p1)
          (hne (by simp [p9, p5]) : p9 ≠ p5)]
    have hrhs : ((s₀ * r₀) ^ 2) p1 = p1 := by
      have hsr_p1 : (s₀ * r₀) p1 = p1 := by
        let p2 : Fin N := ⟨2, by omega⟩
        have hr0_1 : r₀ p1 = p2 := Fin.ext (finRotate_val_of_lt p1 (by dsimp [p1, N]; omega))
        have huinv_2 : u⁻¹ p2 = p2 :=
          huinv_fix p2 (hne (by simp [p2, p0])) (hne (by simp [p2, p4])) (hne (by simp [p2, p8]))
        have hrinv_2 : r₀⁻¹ p2 = p1 := by
          apply r₀.injective; rw [perm_apply_inv, hr0_1]
        have hu_1 : u p1 = p1 :=
          hu_fix p1 (hne (by simp [p1, p0])) (hne (by simp [p1, p4])) (hne (by simp [p1, p8]))
        simp only [s₀, conjAct_apply, Perm.mul_apply, hr0_1, huinv_2, hrinv_2, hu_1]
      rw [sq, Perm.mul_apply, hsr_p1, hsr_p1]
    rw [hlhs, hrhs] at h1
    exact absurd (congrArg Fin.val h1) (by simp [p9, p1])
  have ht₀_inv : conjAct t₀ (r₀ * s₀) = (r₀ * s₀)⁻¹ := by
    rw [hrs_eq]
    exact conjAct_swap_pair_three_cycle p0 p4 p8 p1 p5 p9
      (hne (by simp [p0, p4])) (hne (by simp [p0, p8])) (hne (by simp [p4, p8]))
      (hne (by simp [p1, p5])) (hne (by simp [p1, p9])) (hne (by simp [p5, p9]))
      (hne (by simp [p0, p1])) (hne (by simp [p0, p5])) (hne (by simp [p0, p9]))
      (hne (by simp [p4, p1])) (hne (by simp [p4, p5])) (hne (by simp [p4, p9]))
      (hne (by simp [p8, p1])) (hne (by simp [p8, p5])) (hne (by simp [p8, p9]))
  refine not_finite_inducedYD_of_embed_invertible_typeD ι ρ hσ_eq hτ_fix
    (R₀ := R₀) (S₀ := S₀) (r₀ := r₀) (s₀ := s₀) (t₀ := t₀) (c₀ := r₀)
    ?_ ⟨IsConj.refl r₀, hr₀_mod4⟩ ⟨hs₀_conj, hs₀_mod4⟩
    (fun _ h ↦ h.1) (fun _ h ↦ h.1) ?_ ?_ ?_ ?_ ?_ hsq₀ ht₀_inv ?_ (Commute.refl r₀)
  · rw [Set.disjoint_left]
    rintro x ⟨_, hx1⟩ ⟨_, hx3⟩
    have h1 := hx1 p0; have h3 := hx3 p0
    rw [h1] at h3
    exact absurd (by linear_combination h3 : (1 : ZMod 4) = 3) (by decide)
  · rintro a (⟨_, ha⟩ | ⟨_, ha⟩) x ⟨hx_conj, hx_mod⟩
    · exact ⟨(isConj_iff.mpr ⟨a, rfl⟩).symm.trans hx_conj, mod4_conjAct_shift ha hx_mod⟩
    · exact ⟨(isConj_iff.mpr ⟨a, rfl⟩).symm.trans hx_conj, mod4_conjAct_shift ha hx_mod⟩
  · rintro a (⟨_, ha⟩ | ⟨_, ha⟩) y ⟨hy_conj, hy_mod⟩
    · exact ⟨(isConj_iff.mpr ⟨a, rfl⟩).symm.trans hy_conj, mod4_conjAct_shift ha hy_mod⟩
    · exact ⟨(isConj_iff.mpr ⟨a, rfl⟩).symm.trans hy_conj, mod4_conjAct_shift ha hy_mod⟩
  · rintro x ⟨hx_conj, hx_mod⟩
    exact ⟨(isConj_iff.mpr ⟨t₀, rfl⟩).symm.trans hx_conj,
      mod4_conjAct_shift ht₀_mod4 hx_mod⟩
  · rintro y ⟨hy_conj, hy_mod⟩
    exact ⟨(isConj_iff.mpr ⟨t₀, rfl⟩).symm.trans hy_conj,
      mod4_conjAct_shift ht₀_mod4 hy_mod⟩
  · rw [show t₀ = Equiv.swap p4 p8 * Equiv.swap p5 p9 from rfl, map_mul,
      Perm.sign_swap (hne (by simp [p4, p8])), Perm.sign_swap (hne (by simp [p5, p9]))]
    decide
  · exact sign_finRotate_of_even (by omega) ⟨2 * k, by omega⟩

/-- Model 2: Disjoint `(4k, 2l)`-cycles (`k ≥ 1, l ≥ 3`) with disjoint tail `τ`. -/
theorem not_finite_inducedYD_of_cycles_4k_2l {n k l : ℕ} (hk : 1 ≤ k) (hl : 3 ≤ l)
    (ι : Fin (4 * k) ⊕ Fin (2 * l) ↪ Fin n)
    {σ : alternatingGroup (Fin n)} {τ : Perm (Fin n)}
    (hσ_eq : (σ : Perm (Fin n)) =
      Perm.viaEmbeddingHom ι (Equiv.sumCongr (finRotate (4 * k)) (finRotate (2 * l))) * τ)
    (hτ_fix : ∀ a : Fin (4 * k) ⊕ Fin (2 * l), τ (ι a) = ι a)
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) := by
  let A := Fin (4 * k)
  let B := Fin (2 * l)
  let rA : Perm A := finRotate (4 * k)
  let rB : Perm B := finRotate (2 * l)
  let r₀ : Perm (A ⊕ B) := Equiv.sumCongr rA rB
  let q0 : B := ⟨0, by omega⟩
  let q1 : B := ⟨1, by omega⟩
  let q2 : B := ⟨2, by omega⟩
  let q3 : B := ⟨3, by omega⟩
  let q4 : B := ⟨4, by omega⟩
  let q5 : B := ⟨5, by omega⟩
  let uB : Perm B := Equiv.swap q0 q2 * Equiv.swap q2 q4
  let u : Perm (A ⊕ B) := Equiv.sumCongr 1 uB
  let s₀ : Perm (A ⊕ B) := conjAct u r₀⁻¹
  let tB : Perm B := Equiv.swap q2 q4 * Equiv.swap q3 q5
  let t₀ : Perm (A ⊕ B) := Equiv.sumCongr 1 tB
  let c₀ : Perm (A ⊕ B) := Equiv.sumCongr rA 1
  have hsum_mul : ∀ (f₁ f₂ : Perm A) (g₁ g₂ : Perm B),
      Equiv.sumCongr f₁ g₁ * Equiv.sumCongr f₂ g₂ =
        Equiv.sumCongr (f₁ * f₂) (g₁ * g₂) := fun _ _ _ _ ↦ by ext (a | b) <;> rfl
  have hsum_inv : ∀ (f : Perm A) (g : Perm B),
      (Equiv.sumCongr f g)⁻¹ = Equiv.sumCongr f⁻¹ g⁻¹ := fun _ _ ↦ by ext (a | b) <;> rfl
  have hs₀_eq : s₀ = Equiv.sumCongr rA⁻¹ (conjAct uB rB⁻¹) := by
    simp only [s₀, conjAct_apply, u, r₀, hsum_inv, hsum_mul, inv_one, one_mul, mul_one]
  let R₀ : Set (Perm (A ⊕ B)) :=
    {x | IsConj x r₀ ∧
      (∀ i : A, ∃ i' : A, x (Sum.inl i) = Sum.inl i' ∧
        (i'.1 : ZMod 4) = (i.1 : ZMod 4) + 1) ∧
      (∀ j : B, ∃ j' : B, x (Sum.inr j) = Sum.inr j')}
  let S₀ : Set (Perm (A ⊕ B)) :=
    {y | IsConj y r₀ ∧
      (∀ i : A, ∃ i' : A, y (Sum.inl i) = Sum.inl i' ∧
        (i'.1 : ZMod 4) = (i.1 : ZMod 4) + 3) ∧
      (∀ j : B, ∃ j' : B, y (Sum.inr j) = Sum.inr j')}
  have hsplit_conj : ∀ {a x : Perm (A ⊕ B)} {δ γ : ZMod 4},
      (∀ i : A, ∃ i' : A, a (Sum.inl i) = Sum.inl i' ∧
        (i'.1 : ZMod 4) = (i.1 : ZMod 4) + δ) →
      (∀ j : B, ∃ j' : B, a (Sum.inr j) = Sum.inr j') →
      (∀ i : A, ∃ i' : A, x (Sum.inl i) = Sum.inl i' ∧
        (i'.1 : ZMod 4) = (i.1 : ZMod 4) + γ) →
      (∀ j : B, ∃ j' : B, x (Sum.inr j) = Sum.inr j') →
      (∀ i : A, ∃ i' : A, conjAct a x (Sum.inl i) = Sum.inl i' ∧
        (i'.1 : ZMod 4) = (i.1 : ZMod 4) + γ) ∧
      (∀ j : B, ∃ j' : B, conjAct a x (Sum.inr j) = Sum.inr j') := by
    intro a x δ γ haA haB hxA hxB
    have hainvA : ∀ i : A, ∃ i' : A, a⁻¹ (Sum.inl i) = Sum.inl i' ∧
        (i'.1 : ZMod 4) = (i.1 : ZMod 4) - δ := by
      intro i
      cases h : a⁻¹ (Sum.inl i) with
      | inl i' =>
        obtain ⟨i'', hi'', hmod⟩ := haA i'
        have heq : (Sum.inl i : A ⊕ B) = Sum.inl i'' := by
          calc (Sum.inl i : A ⊕ B) = a (a⁻¹ (Sum.inl i)) := (perm_apply_inv a _).symm
            _ = a (Sum.inl i') := by rw [h]
            _ = Sum.inl i'' := hi''
        cases heq
        exact ⟨i', rfl, by linear_combination -hmod⟩
      | inr j' =>
        obtain ⟨j'', hj''⟩ := haB j'
        have heq : Sum.inl i = Sum.inr j'' := by
          calc Sum.inl i = a (a⁻¹ (Sum.inl i)) := (perm_apply_inv a _).symm
            _ = a (Sum.inr j') := by rw [h]
            _ = Sum.inr j'' := hj''
        cases heq
    have hainvB : ∀ j : B, ∃ j' : B, a⁻¹ (Sum.inr j) = Sum.inr j' := by
      intro j
      cases h : a⁻¹ (Sum.inr j) with
      | inl i' =>
        obtain ⟨i'', hi'', _⟩ := haA i'
        have heq : Sum.inr j = Sum.inl i'' := by
          calc Sum.inr j = a (a⁻¹ (Sum.inr j)) := (perm_apply_inv a _).symm
            _ = a (Sum.inl i') := by rw [h]
            _ = Sum.inl i'' := hi''
        cases heq
      | inr j' => exact ⟨j', rfl⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨i₁, hi₁, hm₁⟩ := hainvA i
      obtain ⟨i₂, hi₂, hm₂⟩ := hxA i₁
      obtain ⟨i₃, hi₃, hm₃⟩ := haA i₂
      refine ⟨i₃, ?_, by rw [hm₃, hm₂, hm₁]; ring⟩
      change a (x (a⁻¹ (Sum.inl i))) = Sum.inl i₃
      rw [hi₁, hi₂, hi₃]
    · obtain ⟨j₁, hj₁⟩ := hainvB j
      obtain ⟨j₂, hj₂⟩ := hxB j₁
      obtain ⟨j₃, hj₃⟩ := haB j₂
      refine ⟨j₃, ?_⟩
      change a (x (a⁻¹ (Sum.inr j))) = Sum.inr j₃
      rw [hj₁, hj₂, hj₃]
  have hrB_p : rB q0 = q1 ∧ rB q2 = q3 ∧ rB q4 = q5 :=
    ⟨Fin.ext (finRotate_val_of_lt q0 (by dsimp [q0]; omega)),
      Fin.ext (finRotate_val_of_lt q2 (by dsimp [q2]; omega)),
      Fin.ext (finRotate_val_of_lt q4 (by dsimp [q4]; omega))⟩
  have hruB : conjAct rB uB = Equiv.swap q1 q3 * Equiv.swap q3 q5 := by
    change rB * (Equiv.swap q0 q2 * Equiv.swap q2 q4) * rB⁻¹ = _
    have hconj : rB * (Equiv.swap q0 q2 * Equiv.swap q2 q4) * rB⁻¹ =
        (rB * Equiv.swap q0 q2 * rB⁻¹) * (rB * Equiv.swap q2 q4 * rB⁻¹) := by group
    rw [hconj, conj_swap, conj_swap, hrB_p.1, hrB_p.2.1, hrB_p.2.2]
  have hrsB : rB * conjAct uB rB⁻¹ = (Equiv.swap q1 q3 * Equiv.swap q3 q5) * uB⁻¹ := by
    calc rB * conjAct uB rB⁻¹
        = (rB * uB * rB⁻¹) * uB⁻¹ := by simp [conjAct_apply, mul_assoc]
      _ = (Equiv.swap q1 q3 * Equiv.swap q3 q5) * uB⁻¹ := by rw [← hruB]; rfl
  have hrs_eq : r₀ * s₀ =
      Equiv.sumCongr 1 ((Equiv.swap q1 q3 * Equiv.swap q3 q5) * uB⁻¹) := by
    rw [hs₀_eq, show r₀ = Equiv.sumCongr rA rB from rfl, hsum_mul, mul_inv_cancel, hrsB]
  have hsr_eq : s₀ * r₀ = Equiv.sumCongr 1 (conjAct uB rB⁻¹ * rB) := by
    rw [hs₀_eq, show r₀ = Equiv.sumCongr rA rB from rfl, hsum_mul, inv_mul_cancel]
  have hne : ∀ {a b : B}, a.1 ≠ b.1 → a ≠ b := fun h heq ↦ h (congrArg Fin.val heq)
  have hsq₀ : (r₀ * s₀) ^ 2 ≠ (s₀ * r₀) ^ 2 := by
    intro heq
    have h1 := congrArg (fun f : Perm (A ⊕ B) ↦ f (Sum.inr q1)) heq
    have huB_fix : ∀ x : B, x ≠ q0 → x ≠ q2 → x ≠ q4 → uB x = x :=
      fun x h0 h2 h4 ↦ by
        simp [uB, Equiv.swap_apply_of_ne_of_ne h2 h4, Equiv.swap_apply_of_ne_of_ne h0 h2]
    have huBinv_fix : ∀ x : B, x ≠ q0 → x ≠ q2 → x ≠ q4 → uB⁻¹ x = x :=
      fun x h0 h2 h4 ↦ by
        apply uB.injective; rw [perm_apply_inv, huB_fix x h0 h2 h4]
    have hlhs : ((r₀ * s₀) ^ 2) (Sum.inr q1) = Sum.inr q5 := by
      simp only [sq, hrs_eq, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inr]
      rw [huBinv_fix q1 (hne (by simp [q1, q0])) (hne (by simp [q1, q2])) (hne (by simp [q1, q4])),
        Equiv.swap_apply_of_ne_of_ne (hne (by simp [q1, q3]) : q1 ≠ q3)
          (hne (by simp [q1, q5]) : q1 ≠ q5),
        Equiv.swap_apply_left,
        huBinv_fix q3 (hne (by simp [q3, q0])) (hne (by simp [q3, q2])) (hne (by simp [q3, q4])),
        Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (hne (by simp [q5, q1]) : q5 ≠ q1)
          (hne (by simp [q5, q3]) : q5 ≠ q3)]
    have hrhs : ((s₀ * r₀) ^ 2) (Sum.inr q1) = Sum.inr q3 := by
      let qlast : B := ⟨2 * l - 1, by omega⟩
      have hrB_q1 : rB q1 = q2 := Fin.ext (finRotate_val_of_lt q1 (by dsimp [q1]; omega))
      have hrB_last : rB qlast = q0 :=
        Fin.ext (finRotate_val_last (by omega) qlast (by dsimp [qlast]; omega))
      have hrB_q3 : rB q3 = q4 := Fin.ext (finRotate_val_of_lt q3 (by dsimp [q3]; omega))
      have hrBinv_0 : rB⁻¹ q0 = qlast := by
        apply rB.injective; rw [perm_apply_inv, hrB_last]
      have hrBinv_4 : rB⁻¹ q4 = q3 := by
        apply rB.injective; rw [perm_apply_inv, hrB_q3]
      have huB_0 : uB q0 = q2 := by
        simp only [uB, Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (hne (by simp [q0, q2]) : q0 ≠ q2)
            (hne (by simp [q0, q4]) : q0 ≠ q4),
          Equiv.swap_apply_left]
      have huB_4 : uB q4 = q0 := by
        simp only [uB, Perm.mul_apply, Equiv.swap_apply_right]
      have huBinv_2 : uB⁻¹ q2 = q0 := by apply uB.injective; rw [perm_apply_inv, huB_0]
      have huBinv_0 : uB⁻¹ q0 = q4 := by apply uB.injective; rw [perm_apply_inv, huB_4]
      have huB_last : uB qlast = qlast :=
        huB_fix qlast (hne (by dsimp [qlast, q0]; omega))
          (hne (by dsimp [qlast, q2]; omega)) (hne (by dsimp [qlast, q4]; omega))
      have huB_3 : uB q3 = q3 :=
        huB_fix q3 (hne (by simp [q3, q0])) (hne (by simp [q3, q2])) (hne (by simp [q3, q4]))
      simp only [sq, hsr_eq, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inr, conjAct_apply,
        hrB_q1, huBinv_2, hrBinv_0, huB_last, hrB_last, huBinv_0, hrBinv_4, huB_3]
    rw [hlhs, hrhs] at h1
    exact absurd (congrArg Fin.val (Sum.inr.inj h1)) (by simp [q5, q3])
  have ht₀_inv : conjAct t₀ (r₀ * s₀) = (r₀ * s₀)⁻¹ := by
    rw [hrs_eq, show t₀ = Equiv.sumCongr 1 tB from rfl, conjAct_apply, hsum_inv, hsum_mul,
      hsum_mul, inv_one, one_mul, mul_one]
    congr 1
    exact conjAct_swap_pair_three_cycle q0 q2 q4 q1 q3 q5
      (hne (by simp [q0, q2])) (hne (by simp [q0, q4])) (hne (by simp [q2, q4]))
      (hne (by simp [q1, q3])) (hne (by simp [q1, q5])) (hne (by simp [q3, q5]))
      (hne (by simp [q0, q1])) (hne (by simp [q0, q3])) (hne (by simp [q0, q5]))
      (hne (by simp [q2, q1])) (hne (by simp [q2, q3])) (hne (by simp [q2, q5]))
      (hne (by simp [q4, q1])) (hne (by simp [q4, q3])) (hne (by simp [q4, q5]))
  have hs₀_conj : IsConj s₀ r₀ :=
    (isConj_iff.mpr ⟨u, rfl⟩).symm.trans
      (Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv r₀))
  refine not_finite_inducedYD_of_embed_invertible_typeD ι ρ hσ_eq hτ_fix
    (R₀ := R₀) (S₀ := S₀) (r₀ := r₀) (s₀ := s₀) (t₀ := t₀) (c₀ := c₀)
    ?_ ?_ ?_ (fun _ h ↦ h.1) (fun _ h ↦ h.1) ?_ ?_ ?_ ?_ ?_ hsq₀ ht₀_inv ?_ ?_
  · rw [Set.disjoint_left]
    rintro x ⟨_, hxA, _⟩ ⟨_, hxA', _⟩
    let i0 : A := ⟨0, by omega⟩
    obtain ⟨i₁, hi₁, hm₁⟩ := hxA i0
    obtain ⟨i₂, hi₂, hm₂⟩ := hxA' i0
    rw [hi₁] at hi₂; cases hi₂
    rw [hm₁] at hm₂
    exact absurd (by linear_combination hm₂ : (1 : ZMod 4) = 3) (by decide)
  · exact ⟨IsConj.refl r₀, fun i ↦ ⟨rA i, rfl, mod4_finRotate hk i⟩,
      fun j ↦ ⟨rB j, rfl⟩⟩
  · exact ⟨hs₀_conj,
      fun i ↦ ⟨rA⁻¹ i, by simp [hs₀_eq], mod4_finRotate_inv hk i⟩,
      fun j ↦ ⟨conjAct uB rB⁻¹ j, by simp [hs₀_eq]⟩⟩
  · rintro a (⟨_, haA, haB⟩ | ⟨_, haA, haB⟩) x ⟨hxC, hxA, hxB⟩
    · exact ⟨(isConj_iff.mpr ⟨a, rfl⟩).symm.trans hxC, hsplit_conj haA haB hxA hxB⟩
    · exact ⟨(isConj_iff.mpr ⟨a, rfl⟩).symm.trans hxC, hsplit_conj haA haB hxA hxB⟩
  · rintro a (⟨_, haA, haB⟩ | ⟨_, haA, haB⟩) y ⟨hyC, hyA, hyB⟩
    · exact ⟨(isConj_iff.mpr ⟨a, rfl⟩).symm.trans hyC, hsplit_conj haA haB hyA hyB⟩
    · exact ⟨(isConj_iff.mpr ⟨a, rfl⟩).symm.trans hyC, hsplit_conj haA haB hyA hyB⟩
  · rintro x ⟨hxC, hxA, hxB⟩
    exact ⟨(isConj_iff.mpr ⟨t₀, rfl⟩).symm.trans hxC,
      hsplit_conj (δ := 0) (fun i ↦ ⟨i, rfl, by simp⟩) (fun j ↦ ⟨tB j, rfl⟩) hxA hxB⟩
  · rintro y ⟨hyC, hyA, hyB⟩
    exact ⟨(isConj_iff.mpr ⟨t₀, rfl⟩).symm.trans hyC,
      hsplit_conj (δ := 0) (fun i ↦ ⟨i, rfl, by simp⟩) (fun j ↦ ⟨tB j, rfl⟩) hyA hyB⟩
  · rw [show t₀ = Equiv.sumCongr 1 tB from rfl, Perm.sign_sumCongr, map_one, one_mul,
      show tB = Equiv.swap q2 q4 * Equiv.swap q3 q5 from rfl, map_mul,
      Perm.sign_swap (hne (by simp [q2, q4])), Perm.sign_swap (hne (by simp [q3, q5]))]
    decide
  · rw [show c₀ = Equiv.sumCongr rA 1 from rfl, Perm.sign_sumCongr, map_one, mul_one]
    exact sign_finRotate_of_even (by omega) ⟨2 * k, by omega⟩
  · change Equiv.sumCongr rA 1 * Equiv.sumCongr rA rB = Equiv.sumCongr rA rB * Equiv.sumCongr rA 1
    rw [hsum_mul, hsum_mul, one_mul, mul_one]

/-- Helper for wreath swap permutation
`(i, false) ↦ (f₀ i, true), (i, true) ↦ (f₁ i, false)`. -/
private def swapBlockPerm {α : Type*} (f₀ f₁ : Perm α) : Perm (α × Bool) where
  toFun p := if p.2 then (f₁ p.1, false) else (f₀ p.1, true)
  invFun p := if p.2 then (f₀⁻¹ p.1, false) else (f₁⁻¹ p.1, true)
  left_inv p := by cases p with | mk i b => cases b <;> simp
  right_inv p := by cases p with | mk i b => cases b <;> simp

/-- Model 3: Disjoint `(4, 2)`-cycles with disjoint tail `τ`
(via `S_3 ≀ C_2` on `Fin 3 × Bool`). -/
theorem not_finite_inducedYD_of_cycles_4_2 {n : ℕ}
    (ι : Fin 4 ⊕ Fin 2 ↪ Fin n)
    {σ : alternatingGroup (Fin n)} {τ : Perm (Fin n)}
    (hσ_eq : (σ : Perm (Fin n)) =
      Perm.viaEmbeddingHom ι (Equiv.sumCongr (finRotate 4) (finRotate 2)) * τ)
    (hτ_fix : ∀ a : Fin 4 ⊕ Fin 2, τ (ι a) = ι a)
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) := by
  let r₀ : Perm (Fin 3 × Bool) := swapBlockPerm 1 (Equiv.swap 0 1)
  let s₀ : Perm (Fin 3 × Bool) := swapBlockPerm (Equiv.swap 0 2) 1
  let t₀ : Perm (Fin 3 × Bool) := r₀ ^ 2
  let c₀ : Perm (Fin 3 × Bool) :=
    Equiv.swap (0, false) (0, true) * Equiv.swap (0, true) (1, false) *
      Equiv.swap (1, false) (1, true)
  let e₃ : Fin 3 × Bool ≃ Fin 4 ⊕ Fin 2 :=
    { toFun := fun p ↦ match p with
        | (0, false) => Sum.inl 0
        | (0, true)  => Sum.inl 1
        | (1, false) => Sum.inl 2
        | (1, true)  => Sum.inl 3
        | (2, false) => Sum.inr 0
        | (2, true)  => Sum.inr 1
      invFun := fun x ↦ match x with
        | Sum.inl 0 => (0, false)
        | Sum.inl 1 => (0, true)
        | Sum.inl 2 => (1, false)
        | Sum.inl 3 => (1, true)
        | Sum.inr 0 => (2, false)
        | Sum.inr 1 => (2, true)
      left_inv := by intro ⟨i, b⟩; fin_cases i <;> cases b <;> rfl
      right_inv := by intro x; rcases x with i | i <;> fin_cases i <;> rfl }
  have he₃ : ∀ a : Fin 3 × Bool,
      e₃ (r₀ a) = Equiv.sumCongr (finRotate 4) (finRotate 2) (e₃ a) := by
    intro ⟨i, b⟩; fin_cases i <;> cases b <;> decide
  let ι' : Fin 3 × Bool ↪ Fin n := e₃.toEmbedding.trans ι
  have hσ_eq' : (σ : Perm (Fin n)) = Perm.viaEmbeddingHom ι' r₀ * τ := by
    rw [viaEmbeddingHom_trans_equiv e₃ ι he₃]; exact hσ_eq
  have hτ_fix' : ∀ a : Fin 3 × Bool, τ (ι' a) = ι' a := fun a ↦ hτ_fix (e₃ a)
  let R₀ : Set (Perm (Fin 3 × Bool)) :=
    {x | IsConj x r₀ ∧ ∃ f₀ f₁ : Perm (Fin 3), x = swapBlockPerm f₀ f₁ ∧
      Perm.sign f₀ = 1 ∧ Perm.sign f₁ = -1}
  let S₀ : Set (Perm (Fin 3 × Bool)) :=
    {y | IsConj y r₀ ∧ ∃ f₀ f₁ : Perm (Fin 3), y = swapBlockPerm f₀ f₁ ∧
      Perm.sign f₀ = -1 ∧ Perm.sign f₁ = 1}
  have hconj_swap : ∀ (a₀ a₁ x₀ x₁ : Perm (Fin 3)),
      conjAct (swapBlockPerm a₀ a₁) (swapBlockPerm x₀ x₁) =
        swapBlockPerm (a₀ * x₁ * a₁⁻¹) (a₁ * x₀ * a₀⁻¹) := by
    intro a₀ a₁ x₀ x₁; ext ⟨i, b⟩ <;> cases b <;> simp [conjAct_apply, swapBlockPerm]
  have hconj_t : ∀ (x₀ x₁ : Perm (Fin 3)),
      conjAct t₀ (swapBlockPerm x₀ x₁) =
        swapBlockPerm (Equiv.swap 0 1 * x₀ * Equiv.swap 0 1)
          (Equiv.swap 0 1 * x₁ * Equiv.swap 0 1) := by
    intro x₀ x₁
    have ht_apply : ∀ (i : Fin 3) (b : Bool), t₀ (i, b) = (Equiv.swap 0 1 i, b) := by
      intro i b; fin_cases i <;> cases b <;> decide
    have htinv_apply : ∀ (i : Fin 3) (b : Bool), t₀⁻¹ (i, b) = (Equiv.swap 0 1 i, b) := by
      intro i b; apply t₀.injective; rw [perm_apply_inv, ht_apply]; simp
    ext ⟨i, b⟩ : 1
    cases b <;> simp [conjAct_apply, Perm.mul_apply, swapBlockPerm, ht_apply, htinv_apply]
  have hs₀_conj : IsConj s₀ r₀ := by
    refine isConj_iff.mpr ⟨swapBlockPerm (Equiv.swap 1 2) (Equiv.swap 1 2), ?_⟩
    ext ⟨i, b⟩ : 1; fin_cases i <;> cases b <;> decide
  have hsq₀ : (r₀ * s₀) ^ 2 ≠ (s₀ * r₀) ^ 2 := by
    intro h
    have h1 := congrArg (fun f : Perm (Fin 3 × Bool) ↦ f (0, false)) h
    exact absurd h1 (by decide)
  have ht₀_inv : conjAct t₀ (r₀ * s₀) = (r₀ * s₀)⁻¹ := by
    ext ⟨i, b⟩ : 1; fin_cases i <;> cases b <;> decide
  have ht₀_sign : Perm.sign t₀ = 1 := by
    rw [show t₀ = r₀ ^ 2 from rfl, map_pow, sq, Int.units_mul_self]
  have hc₀_sign : Perm.sign c₀ = -1 := by
    simp only [c₀, map_mul, Perm.sign_swap (by decide : ((0 : Fin 3), false) ≠ (0, true)),
      Perm.sign_swap (by decide : ((0 : Fin 3), true) ≠ (1, false)),
      Perm.sign_swap (by decide : ((1 : Fin 3), false) ≠ (1, true))]
    decide
  have hc₀_comm : Commute c₀ r₀ := by
    change c₀ * r₀ = r₀ * c₀
    ext ⟨i, b⟩ : 1; fin_cases i <;> cases b <;> decide
  refine not_finite_inducedYD_of_embed_invertible_typeD ι' ρ hσ_eq' hτ_fix'
    (R₀ := R₀) (S₀ := S₀) (r₀ := r₀) (s₀ := s₀) (t₀ := t₀) (c₀ := c₀)
    ?_ ?_ ?_ (fun _ h ↦ h.1) (fun _ h ↦ h.1) ?_ ?_ ?_ ?_
    ht₀_sign hsq₀ ht₀_inv hc₀_sign hc₀_comm
  · rw [Set.disjoint_left]
    rintro x ⟨_, f₀, f₁, hxf, hf₀, _⟩ ⟨_, g₀, g₁, hxg, hg₀, _⟩
    have hf : f₀ = g₀ := by
      ext i : 1
      have h1 := congrArg (fun p : Perm (Fin 3 × Bool) ↦ (p (i, false)).1) (hxf.symm.trans hxg)
      simpa [swapBlockPerm] using h1
    rw [hf, hg₀] at hf₀; exact absurd hf₀ (by decide)
  · exact ⟨IsConj.refl r₀, 1, Equiv.swap 0 1, rfl, map_one _, Perm.sign_swap (by decide)⟩
  · exact ⟨hs₀_conj, Equiv.swap 0 2, 1, rfl, Perm.sign_swap (by decide), map_one _⟩
  · rintro a (⟨_, a₀, a₁, rfl, ha₀, ha₁⟩ | ⟨_, a₀, a₁, rfl, ha₀, ha₁⟩)
      x ⟨hxC, x₀, x₁, rfl, hx₀, hx₁⟩
    · refine ⟨(isConj_iff.mpr ⟨_, rfl⟩).symm.trans hxC,
        _, _, hconj_swap a₀ a₁ x₀ x₁, ?_, ?_⟩
      · simp [map_mul, ha₀, ha₁, hx₁]
      · simp [map_mul, ha₀, ha₁, hx₀]
    · refine ⟨(isConj_iff.mpr ⟨_, rfl⟩).symm.trans hxC,
        _, _, hconj_swap a₀ a₁ x₀ x₁, ?_, ?_⟩
      · simp [map_mul, ha₀, ha₁, hx₁]
      · simp [map_mul, ha₀, ha₁, hx₀]
  · rintro a (⟨_, a₀, a₁, rfl, ha₀, ha₁⟩ | ⟨_, a₀, a₁, rfl, ha₀, ha₁⟩)
      y ⟨hyC, y₀, y₁, rfl, hy₀, hy₁⟩
    · refine ⟨(isConj_iff.mpr ⟨_, rfl⟩).symm.trans hyC,
        _, _, hconj_swap a₀ a₁ y₀ y₁, ?_, ?_⟩
      · simp [map_mul, ha₀, ha₁, hy₁]
      · simp [map_mul, ha₀, ha₁, hy₀]
    · refine ⟨(isConj_iff.mpr ⟨_, rfl⟩).symm.trans hyC,
        _, _, hconj_swap a₀ a₁ y₀ y₁, ?_, ?_⟩
      · simp [map_mul, ha₀, ha₁, hy₁]
      · simp [map_mul, ha₀, ha₁, hy₀]
  · rintro x ⟨hxC, x₀, x₁, rfl, hx₀, hx₁⟩
    refine ⟨(isConj_iff.mpr ⟨t₀, rfl⟩).symm.trans hxC, _, _, hconj_t x₀ x₁, ?_, ?_⟩
    · simp [map_mul, Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), hx₀]
    · simp [map_mul, Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), hx₁]
  · rintro y ⟨hyC, y₀, y₁, rfl, hy₀, hy₁⟩
    refine ⟨(isConj_iff.mpr ⟨t₀, rfl⟩).symm.trans hyC, _, _, hconj_t y₀ y₁, ?_, ?_⟩
    · simp [map_mul, Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), hy₀]
    · simp [map_mul, Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), hy₁]

/-- Model 4: Disjoint `(4, 4)`-cycles with disjoint tail `τ`
(via two `4`-blocks on `Fin 4 × Bool`). -/
theorem not_finite_inducedYD_of_cycles_4_4 {n : ℕ}
    (ι : Fin 4 ⊕ Fin 4 ↪ Fin n)
    {σ : alternatingGroup (Fin n)} {τ : Perm (Fin n)}
    (hσ_eq : (σ : Perm (Fin n)) =
      Perm.viaEmbeddingHom ι (Equiv.sumCongr (finRotate 4) (finRotate 4)) * τ)
    (hτ_fix : ∀ a : Fin 4 ⊕ Fin 4, τ (ι a) = ι a)
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) := by
  let r₀ : Perm (Fin 4 × Bool) := swapBlockPerm (Equiv.swap 2 3) (Equiv.swap 0 1)
  let s₀ : Perm (Fin 4 × Bool) :=
    { toFun := fun p ↦ if p.2 then ((finRotate 4)⁻¹ p.1, true) else (finRotate 4 p.1, false)
      invFun := fun p ↦ if p.2 then (finRotate 4 p.1, true) else ((finRotate 4)⁻¹ p.1, false)
      left_inv := fun ⟨i, b⟩ ↦ by cases b <;> simp
      right_inv := fun ⟨i, b⟩ ↦ by cases b <;> simp }
  let t₀ : Perm (Fin 4 × Bool) := swapBlockPerm (finRotate 4) (finRotate 4)⁻¹
  let c₀ : Perm (Fin 4 × Bool) :=
    Equiv.swap (0, false) (0, true) * Equiv.swap (0, true) (1, false) *
      Equiv.swap (1, false) (1, true)
  let e₄ : Fin 4 × Bool ≃ Fin 4 ⊕ Fin 4 :=
    { toFun := fun p ↦ match p with
        | (0, false) => Sum.inl 0
        | (0, true)  => Sum.inl 1
        | (1, false) => Sum.inl 2
        | (1, true)  => Sum.inl 3
        | (2, false) => Sum.inr 0
        | (3, true)  => Sum.inr 1
        | (3, false) => Sum.inr 2
        | (2, true)  => Sum.inr 3
      invFun := fun x ↦ match x with
        | Sum.inl 0 => (0, false)
        | Sum.inl 1 => (0, true)
        | Sum.inl 2 => (1, false)
        | Sum.inl 3 => (1, true)
        | Sum.inr 0 => (2, false)
        | Sum.inr 1 => (3, true)
        | Sum.inr 2 => (3, false)
        | Sum.inr 3 => (2, true)
      left_inv := by intro ⟨i, b⟩; fin_cases i <;> cases b <;> rfl
      right_inv := by intro x; rcases x with i | i <;> fin_cases i <;> rfl }
  have he₄ : ∀ a : Fin 4 × Bool,
      e₄ (r₀ a) = Equiv.sumCongr (finRotate 4) (finRotate 4) (e₄ a) := by
    intro ⟨i, b⟩; fin_cases i <;> cases b <;> decide
  let ι' : Fin 4 × Bool ↪ Fin n := e₄.toEmbedding.trans ι
  have hσ_eq' : (σ : Perm (Fin n)) = Perm.viaEmbeddingHom ι' r₀ * τ := by
    rw [viaEmbeddingHom_trans_equiv e₄ ι he₄]; exact hσ_eq
  have hτ_fix' : ∀ a : Fin 4 × Bool, τ (ι' a) = ι' a := fun a ↦ hτ_fix (e₄ a)
  let R₀ : Set (Perm (Fin 4 × Bool)) := {x | IsConj x r₀ ∧ ∀ i b, (x (i, b)).2 = !b}
  let S₀ : Set (Perm (Fin 4 × Bool)) := {y | IsConj y r₀ ∧ ∀ i b, (y (i, b)).2 = b}
  have hconj_blk : ∀ {a x : Perm (Fin 4 × Bool)} {fa fx : Bool},
      (∀ i b, (a (i, b)).2 = xor b fa) → (∀ i b, (x (i, b)).2 = xor b fx) →
      ∀ i b, (conjAct a x (i, b)).2 = xor b fx := by
    intro a x fa fx ha hx i b
    have hainv : ∀ p : Fin 4 × Bool, (a⁻¹ p).2 = xor p.2 fa := fun p ↦ by
      have h := ha (a⁻¹ p).1 (a⁻¹ p).2
      rw [Prod.mk.eta, perm_apply_inv] at h
      exact (by decide : ∀ x y z : Bool, y = xor x z → x = xor y z) _ _ _ h
    change (a (x (a⁻¹ (i, b)))).2 = xor b fx
    have h1 := ha (x (a⁻¹ (i, b))).1 (x (a⁻¹ (i, b))).2
    have h2 := hx (a⁻¹ (i, b)).1 (a⁻¹ (i, b)).2
    rw [Prod.mk.eta] at h1 h2
    rw [h1, h2, hainv (i, b)]
    cases b <;> cases fa <;> cases fx <;> rfl
  have hs₀_conj : IsConj s₀ r₀ := by
    let u₄ : Perm (Fin 4 × Bool) :=
      { toFun := fun p ↦ match p with
          | (0, false) => (0, false)
          | (0, true)  => (1, false)
          | (1, false) => (2, false)
          | (1, true)  => (3, false)
          | (2, false) => (0, true)
          | (3, true)  => (3, true)
          | (3, false) => (2, true)
          | (2, true)  => (1, true)
        invFun := fun p ↦ match p with
          | (0, false) => (0, false)
          | (1, false) => (0, true)
          | (2, false) => (1, false)
          | (3, false) => (1, true)
          | (0, true)  => (2, false)
          | (3, true)  => (3, true)
          | (2, true)  => (3, false)
          | (1, true)  => (2, true)
        left_inv := by intro ⟨i, b⟩; fin_cases i <;> cases b <;> rfl
        right_inv := by intro x; rcases x with ⟨i, b⟩; fin_cases i <;> cases b <;> rfl }
    refine (isConj_iff.mpr ⟨u₄, ?_⟩).symm
    ext ⟨i, b⟩ : 1; fin_cases i <;> cases b <;> decide
  have ht₀_eq : t₀ =
      Equiv.swap (0, false) (1, true) * Equiv.swap (1, false) (2, true) *
      Equiv.swap (2, false) (3, true) * Equiv.swap (3, false) (0, true) := by
    ext ⟨i, b⟩ : 1; fin_cases i <;> cases b <;> decide
  have ht₀_sign : Perm.sign t₀ = 1 := by
    rw [ht₀_eq]
    simp only [map_mul,
      Perm.sign_swap (by decide : ((0 : Fin 4), false) ≠ (1, true)),
      Perm.sign_swap (by decide : ((1 : Fin 4), false) ≠ (2, true)),
      Perm.sign_swap (by decide : ((2 : Fin 4), false) ≠ (3, true)),
      Perm.sign_swap (by decide : ((3 : Fin 4), false) ≠ (0, true))]
    decide
  have hsq₀ : (r₀ * s₀) ^ 2 ≠ (s₀ * r₀) ^ 2 := by
    intro h
    have h1 := congrArg (fun f : Perm (Fin 4 × Bool) ↦ f (0, false)) h
    exact absurd h1 (by decide)
  have ht₀_inv : conjAct t₀ (r₀ * s₀) = (r₀ * s₀)⁻¹ := by
    ext ⟨i, b⟩ : 1; fin_cases i <;> cases b <;> decide
  have hc₀_sign : Perm.sign c₀ = -1 := by
    simp only [c₀, map_mul,
      Perm.sign_swap (by decide : ((0 : Fin 4), false) ≠ (0, true)),
      Perm.sign_swap (by decide : ((0 : Fin 4), true) ≠ (1, false)),
      Perm.sign_swap (by decide : ((1 : Fin 4), false) ≠ (1, true))]
    decide
  have hc₀_comm : Commute c₀ r₀ := by
    change c₀ * r₀ = r₀ * c₀
    ext ⟨i, b⟩ : 1; fin_cases i <;> cases b <;> decide
  refine not_finite_inducedYD_of_embed_invertible_typeD ι' ρ hσ_eq' hτ_fix'
    (R₀ := R₀) (S₀ := S₀) (r₀ := r₀) (s₀ := s₀) (t₀ := t₀) (c₀ := c₀)
    ?_ ?_ ?_ (fun _ h ↦ h.1) (fun _ h ↦ h.1) ?_ ?_ ?_ ?_
    ht₀_sign hsq₀ ht₀_inv hc₀_sign hc₀_comm
  · rw [Set.disjoint_left]
    rintro x ⟨_, hx1⟩ ⟨_, hx2⟩
    have h1 := hx1 0 false; have h2 := hx2 0 false
    rw [h1] at h2; exact absurd h2 (by decide)
  · exact ⟨IsConj.refl r₀, fun i b ↦ by cases b <;> rfl⟩
  · exact ⟨hs₀_conj, fun i b ↦ by cases b <;> rfl⟩
  · rintro a (⟨_, ha⟩ | ⟨_, ha⟩) x ⟨hxC, hx⟩
    · exact ⟨(isConj_iff.mpr ⟨a, rfl⟩).symm.trans hxC, fun i b ↦ by
        simpa using hconj_blk (a := a) (x := x) (fa := true) (fx := true)
          (fun j c ↦ by simpa using ha j c) (fun j c ↦ by simpa using hx j c) i b⟩
    · exact ⟨(isConj_iff.mpr ⟨a, rfl⟩).symm.trans hxC, fun i b ↦ by
        simpa using hconj_blk (a := a) (x := x) (fa := false) (fx := true)
          (fun j c ↦ by simpa using ha j c) (fun j c ↦ by simpa using hx j c) i b⟩
  · rintro a (⟨_, ha⟩ | ⟨_, ha⟩) y ⟨hyC, hy⟩
    · exact ⟨(isConj_iff.mpr ⟨a, rfl⟩).symm.trans hyC, fun i b ↦ by
        simpa using hconj_blk (a := a) (x := y) (fa := true) (fx := false)
          (fun j c ↦ by simpa using ha j c) (fun j c ↦ by simpa using hy j c) i b⟩
    · exact ⟨(isConj_iff.mpr ⟨a, rfl⟩).symm.trans hyC, fun i b ↦ by
        simpa using hconj_blk (a := a) (x := y) (fa := false) (fx := false)
          (fun j c ↦ by simpa using ha j c) (fun j c ↦ by simpa using hy j c) i b⟩
  · rintro x ⟨hxC, hx⟩
    exact ⟨(isConj_iff.mpr ⟨t₀, rfl⟩).symm.trans hxC, fun i b ↦ by
      simpa using hconj_blk (a := t₀) (x := x) (fa := true) (fx := true)
        (fun j c ↦ by cases c <;> rfl) (fun j c ↦ by simpa using hx j c) i b⟩
  · rintro y ⟨hyC, hy⟩
    exact ⟨(isConj_iff.mpr ⟨t₀, rfl⟩).symm.trans hyC, fun i b ↦ by
      simpa using hconj_blk (a := t₀) (x := y) (fa := true) (fx := false)
        (fun j c ↦ by cases c <;> rfl) (fun j c ↦ by simpa using hy j c) i b⟩

/-- Nonzero vectors in `(ZMod 3)^2` (8 elements), used for the `GL_2(F_3)` Model 5. -/
private abbrev NZVec3 := {v : Fin 2 → ZMod 3 // v ≠ 0}

private lemma zmod3_det_mul_adj (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hdet : M.det = 2) :
    M * ((2 : ZMod 3) • M.adjugate) = 1 ∧ ((2 : ZMod 3) • M.adjugate) * M = 1 := by
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  constructor
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, hdet, smul_smul, h22, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, hdet, smul_smul, h22, one_smul]

private def gl2Act (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hdet : M.det = 2) : Perm NZVec3 where
  toFun v := ⟨M.mulVec v.1, fun h0 ↦ v.2 (by
    have h1 := congrArg (((2 : ZMod 3) • M.adjugate).mulVec) h0
    rw [Matrix.mulVec_mulVec, (zmod3_det_mul_adj M hdet).2, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact h1)⟩
  invFun v := ⟨((2 : ZMod 3) • M.adjugate).mulVec v.1, fun h0 ↦ v.2 (by
    have h1 := congrArg M.mulVec h0
    rw [Matrix.mulVec_mulVec, (zmod3_det_mul_adj M hdet).1, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact h1)⟩
  left_inv v := Subtype.ext (by
    dsimp only
    rw [Matrix.mulVec_mulVec, (zmod3_det_mul_adj M hdet).2, Matrix.one_mulVec])
  right_inv v := Subtype.ext (by
    dsimp only
    rw [Matrix.mulVec_mulVec, (zmod3_det_mul_adj M hdet).1, Matrix.one_mulVec])

private lemma gl2Act_conj (A M : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (hA : A.det = 2) (hM : M.det = 2) :
    let B := A * M * ((2 : ZMod 3) • A.adjugate)
    ∃ hB : B.det = 2, conjAct (gl2Act A hA) (gl2Act M hM) = gl2Act B hB := by
  intro B
  have hB : B.det = 2 := by
    have h2 : ((2 : ZMod 3) • A.adjugate).det = 2 := by
      have h := congrArg Matrix.det (zmod3_det_mul_adj A hA).1
      rw [Matrix.det_mul, Matrix.det_one, hA] at h
      have : ∀ x : ZMod 3, 2 * x = 1 → x = 2 := by decide
      exact this _ h
    simp only [B, Matrix.det_mul, hA, hM, h2]; decide
  refine ⟨hB, ?_⟩
  ext v : 1
  apply Subtype.ext
  change A.mulVec (M.mulVec (((2 : ZMod 3) • A.adjugate).mulVec v.1)) =
    (A * M * ((2 : ZMod 3) • A.adjugate)).mulVec v.1
  simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma gl2Act_trace_conj (A M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hA : A.det = 2) :
    (A * M * ((2 : ZMod 3) • A.adjugate)).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, (zmod3_det_mul_adj A hA).2, Matrix.one_mul]

private lemma gl2Act_isCycle_of_det_two_trace_ne_zero (M : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (hdet : M.det = 2) (htr : M.trace = 1 ∨ M.trace = 2) :
    (gl2Act M hdet).cycleType = {8} := by
  have hch_aux : ∀ a b c d : ZMod 3, a * d - b * c = 2 →
      a * a + b * c = (a + d) * a + 1 ∧ a * b + b * d = (a + d) * b ∧
      c * a + d * c = (a + d) * c ∧ c * b + d * d = (a + d) * d + 1 := by decide
  have hch : M * M = M.trace • M + 1 := by
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 2 := by
      simpa [Matrix.det_fin_two] using hdet
    have ht : M.trace = M 0 0 + M 1 1 := by simp [Matrix.trace_fin_two]
    have h4 := hch_aux (M 0 0) (M 0 1) (M 1 0) (M 1 1) hd
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, ht] using h4.1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, ht] using h4.2.1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, ht] using h4.2.2.1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, ht] using h4.2.2.2
  have hM4 : M * M * (M * M) = (2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
    have h1a : ∀ x : ZMod 3, x + (1 + (x + (x + 1))) = 2 := by decide
    have h1b : ∀ x : ZMod 3, x + (x + x) = 0 := by decide
    have h2a : ∀ x : ZMod 3, 2 * (2 * (2 * x)) + 2 * 2 + 2 * x + (2 * x + 1) = 2 := by decide
    have h2b : ∀ x : ZMod 3, 2 * (2 * (2 * x)) + 2 * x + 2 * x = 0 := by decide
    rcases htr with ht | ht <;> rw [hch, ht]
    · simp only [one_smul, add_mul, mul_add, one_mul, mul_one, hch, ht]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h1a, h1b, add_assoc]
    · simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hch, ht,
        smul_add]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h2a, h2b]
  have hpow_apply : ∀ (k : ℕ) (v : NZVec3), ((gl2Act M hdet ^ k) v).1 = (M ^ k).mulVec v.1 := by
    intro k; induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', Perm.mul_apply]
      change M.mulVec ((gl2Act M hdet ^ k) v).1 = (M ^ (k + 1)).mulVec v.1
      rw [ih v, Matrix.mulVec_mulVec, ← pow_succ']
  have hM4_pow : M ^ 4 = (2 : ZMod 3) • 1 := by
    simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hM4
  have hM8_pow : M ^ 8 = 1 := by
    calc M ^ 8 = M ^ 4 * M ^ 4 := by rw [← pow_add]
      _ = ((2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) *
            ((2 : ZMod 3) • 1) := by rw [hM4_pow]
      _ = 1 := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_one,
          show (2 : ZMod 3) * 2 = 1 by decide, one_smul]
  have hcard : Fintype.card NZVec3 = 8 := by decide
  have hno_fix4 : ∀ v : NZVec3, (gl2Act M hdet ^ 4) v ≠ v := by
    intro v hv
    have h1 := congrArg Subtype.val hv
    rw [hpow_apply 4 v, hM4_pow, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    apply v.2; ext i
    have hi := congrFun h1 i
    have : ∀ x : ZMod 3, 2 * x = x → x = 0 := by decide
    exact this (v.1 i) hi
  have hord8 : ∀ v : NZVec3, orderOf (gl2Act M hdet) = 8 ∧
      Function.Injective (fun k : Fin 8 ↦ (gl2Act M hdet ^ k.1) v) := by
    intro v
    have h8 : gl2Act M hdet ^ 8 = 1 := by
      ext x : 1; apply Subtype.ext; rw [hpow_apply 8 x, hM8_pow, Matrix.one_mulVec]; rfl
    have hdvd : orderOf (gl2Act M hdet) ∣ 8 := orderOf_dvd_of_pow_eq_one h8
    have hne4 : ¬ orderOf (gl2Act M hdet) ∣ 4 := fun h4 ↦ by
      have hpow4 : gl2Act M hdet ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp h4
      exact hno_fix4 v (by rw [hpow4]; rfl)
    have hord : orderOf (gl2Act M hdet) = 8 := by
      have hle : orderOf (gl2Act M hdet) ≤ 8 := Nat.le_of_dvd (by omega) hdvd
      have hpos : 0 < orderOf (gl2Act M hdet) := orderOf_pos _
      interval_cases ho : orderOf (gl2Act M hdet)
      all_goals omega
    refine ⟨hord, fun a b hab ↦ ?_⟩
    by_contra hne
    have hdiff : ∀ i j : Fin 8, i.1 < j.1 →
        (gl2Act M hdet ^ i.1) v = (gl2Act M hdet ^ j.1) v → False := by
      intro i j hij heq
      have hfix : (gl2Act M hdet ^ (j.1 - i.1)) v = v := by
        apply (gl2Act M hdet ^ i.1).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hij)]
        exact heq.symm
      set r := j.1 - i.1
      have hr0 : 0 < r := by omega
      have hr8 : r < 8 := by omega
      have hpow_r : ∀ m : ℕ, (gl2Act M hdet ^ (r * m)) v = v := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hfix, ih]
      have hfix4 : (gl2Act M hdet ^ 4) v = v := by
        have hex : ∃ m : ℕ, r * m % 8 = 4 := by
          interval_cases r
          · exact ⟨4, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨4, rfl⟩
        rcases hex with ⟨m, hm⟩
        have hmod : (gl2Act M hdet ^ (r * m)) v = (gl2Act M hdet ^ 4) v := by
          conv_lhs => rw [← Nat.div_add_mod (r * m) 8, pow_add, pow_mul, h8, one_pow, one_mul, hm]
        rw [← hmod]; exact hpow_r m
      exact hno_fix4 v hfix4
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hdiff a b hlt hab
    · exact hdiff b a hgt hab.symm
  let v₀ : NZVec3 := ⟨![1, 0], by decide⟩
  have hbij : Function.Bijective (fun k : Fin 8 ↦ (gl2Act M hdet ^ k.1) v₀) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(hord8 v₀).2, by rw [Fintype.card_fin, hcard]⟩
  have hcyc : (gl2Act M hdet).IsCycle := by
    refine ⟨v₀, fun hfix ↦ hno_fix4 v₀ (by
      have h4 : (gl2Act M hdet ^ 4) v₀ = v₀ := by simp [pow_succ, hfix]
      exact h4), fun y _ ↦ ?_⟩
    obtain ⟨b, rfl⟩ := hbij.2 y
    exact ⟨(b.1 : ℤ), by simp⟩
  have hsupp : (gl2Act M hdet).support = Finset.univ := by
    ext v
    simp only [Perm.mem_support, Finset.mem_univ, iff_true]
    intro hfix
    exact hno_fix4 v (by simp [pow_succ, hfix])
  rw [hcyc.cycleType, hsupp, Finset.card_univ, hcard]

private def gl2Mr : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 1, 1]

private def gl2Ms : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 1, 2]

private def gl2Mt : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 1, 0]

private lemma gl2Mr_det : gl2Mr.det = 2 := by decide

private lemma gl2Ms_det : gl2Ms.det = 2 := by decide

private lemma gl2Mt_det : gl2Mt.det = 2 := by decide

private lemma gl2Mr_tr : gl2Mr.trace = 1 := by decide

private lemma gl2Ms_tr : gl2Ms.trace = 2 := by decide

private def gl2Gr : Perm NZVec3 := gl2Act gl2Mr gl2Mr_det

private def gl2Gs : Perm NZVec3 := gl2Act gl2Ms gl2Ms_det

private def gl2Gt : Perm NZVec3 := gl2Act gl2Mt gl2Mt_det

private def nzV0 : NZVec3 := ⟨![1, 0], by decide⟩

private def gl2F8 : Fin 8 → NZVec3 := fun k ↦ (gl2Gr ^ k.1) nzV0

private lemma gl2F8_inj : Function.Injective gl2F8 := by
  intro a b; fin_cases a <;> fin_cases b <;> decide

private lemma gl2F8_step (k : Fin 8) : gl2Gr (gl2F8 k) = gl2F8 (finRotate 8 k) := by
  fin_cases k <;> decide

private lemma gl2Gt_sign : Perm.sign gl2Gt = -1 := by
  have hgt_eq : gl2Gt =
      Equiv.swap (⟨![1, 0], by decide⟩ : NZVec3) ⟨![0, 1], by decide⟩ *
      Equiv.swap (⟨![2, 0], by decide⟩ : NZVec3) ⟨![0, 2], by decide⟩ *
      Equiv.swap (⟨![1, 2], by decide⟩ : NZVec3) ⟨![2, 1], by decide⟩ := by
    ext v : 1; revert v; decide
  rw [hgt_eq, map_mul, map_mul,
    Perm.sign_swap (by decide), Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
  decide

private lemma gl2GrGs_sq_ne :
    ((gl2Gr * gl2Gs) * (gl2Gr * gl2Gs)) nzV0 ≠ ((gl2Gs * gl2Gr) * (gl2Gs * gl2Gr)) nzV0 := by
  decide

private lemma gl2Gt_conj_inv : conjAct gl2Gt (gl2Gr * gl2Gs) = (gl2Gr * gl2Gs)⁻¹ := by
  ext v : 1; revert v; decide

/-- Model 5: Disjoint `(8, 2l)`-cycles (`l ≥ 1`) with disjoint tail `τ` (via `GL_2(F_3)`). -/
theorem not_finite_inducedYD_of_cycles_8_2l {n l : ℕ} (hl : 1 ≤ l)
    (ι : Fin 8 ⊕ Fin (2 * l) ↪ Fin n)
    {σ : alternatingGroup (Fin n)} {τ : Perm (Fin n)}
    (hσ_eq : (σ : Perm (Fin n)) =
      Perm.viaEmbeddingHom ι (Equiv.sumCongr (finRotate 8) (finRotate (2 * l))) * τ)
    (hτ_fix : ∀ a : Fin 8 ⊕ Fin (2 * l), τ (ι a) = ι a)
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) := by
  let B := Fin (2 * l)
  let rB : Perm B := finRotate (2 * l)
  have hf8_bij : Function.Bijective gl2F8 :=
    (Fintype.bijective_iff_injective_and_card gl2F8).mpr
      ⟨gl2F8_inj, by rw [Fintype.card_fin]; decide⟩
  let e8 : NZVec3 ≃ Fin 8 := (Equiv.ofBijective gl2F8 hf8_bij).symm
  have he8 : ∀ v : NZVec3, e8 (gl2Gr v) = finRotate 8 (e8 v) := by
    intro v
    obtain ⟨k, rfl⟩ := hf8_bij.2 v
    rw [gl2F8_step k]
    simp [e8]
  let e5 : NZVec3 ⊕ B ≃ Fin 8 ⊕ B := Equiv.sumCongr e8 (Equiv.refl B)
  let r₀ : Perm (NZVec3 ⊕ B) := Equiv.sumCongr gl2Gr rB
  let s₀ : Perm (NZVec3 ⊕ B) := Equiv.sumCongr gl2Gs rB⁻¹
  let t₀ : Perm (NZVec3 ⊕ B) := Equiv.sumCongr gl2Gt rB
  let c₀ : Perm (NZVec3 ⊕ B) := Equiv.sumCongr gl2Gr 1
  have he5 : ∀ a : NZVec3 ⊕ B,
      e5 (r₀ a) = Equiv.sumCongr (finRotate 8) rB (e5 a) := by
    rintro (v | b)
    · simp [e5, r₀, he8]
    · simp [e5, r₀]
  let ι' : NZVec3 ⊕ B ↪ Fin n := e5.toEmbedding.trans ι
  have hσ_eq' : (σ : Perm (Fin n)) = Perm.viaEmbeddingHom ι' r₀ * τ := by
    rw [viaEmbeddingHom_trans_equiv e5 ι he5]; exact hσ_eq
  have hτ_fix' : ∀ a : NZVec3 ⊕ B, τ (ι' a) = ι' a := fun a ↦ hτ_fix (e5 a)
  have hsum_mul : ∀ (f₁ f₂ : Perm NZVec3) (g₁ g₂ : Perm B),
      Equiv.sumCongr f₁ g₁ * Equiv.sumCongr f₂ g₂ =
        Equiv.sumCongr (f₁ * f₂) (g₁ * g₂) :=
    fun f₁ f₂ g₁ g₂ ↦ by ext (a | b) <;> rfl
  have hsum_inv : ∀ (f : Perm NZVec3) (g : Perm B),
      (Equiv.sumCongr f g)⁻¹ = Equiv.sumCongr f⁻¹ g⁻¹ :=
    fun f g ↦ by ext (a | b) <;> rfl
  let R₀ : Set (Perm (NZVec3 ⊕ B)) :=
    {x | ∃ (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hM : M.det = 2),
      M.trace = 1 ∧ x = Equiv.sumCongr (gl2Act M hM) rB}
  let S₀ : Set (Perm (NZVec3 ⊕ B)) :=
    {y | ∃ (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hM : M.det = 2),
      M.trace = 2 ∧ y = Equiv.sumCongr (gl2Act M hM) rB⁻¹}
  have hgl2_conj_r : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hM : M.det = 2),
      M.trace = 1 ∨ M.trace = 2 → IsConj (gl2Act M hM) gl2Gr := by
    intro M hM htr
    rw [Perm.isConj_iff_cycleType_eq]
    change (gl2Act M hM).cycleType = (gl2Act gl2Mr gl2Mr_det).cycleType
    rw [gl2Act_isCycle_of_det_two_trace_ne_zero M hM htr,
      gl2Act_isCycle_of_det_two_trace_ne_zero gl2Mr gl2Mr_det (Or.inl gl2Mr_tr)]
  have hsum_conj : ∀ {p₁ p₂ : Perm NZVec3} {q₁ q₂ : Perm B},
      IsConj p₁ p₂ → IsConj q₁ q₂ →
        IsConj (Equiv.sumCongr p₁ q₁) (Equiv.sumCongr p₂ q₂) := by
    rintro p₁ p₂ q₁ q₂ hp hq
    rcases isConj_iff.mp hp with ⟨u, rfl⟩
    rcases isConj_iff.mp hq with ⟨v, rfl⟩
    refine isConj_iff.mpr ⟨Equiv.sumCongr u v, ?_⟩
    rw [hsum_inv, hsum_mul, hsum_mul]
  have hR₀_conj : ∀ x ∈ R₀, IsConj x r₀ := by
    rintro x ⟨M, hM, htr, rfl⟩
    exact hsum_conj (hgl2_conj_r M hM (Or.inl htr)) (IsConj.refl rB)
  have hS₀_conj : ∀ y ∈ S₀, IsConj y r₀ := by
    rintro y ⟨M, hM, htr, rfl⟩
    exact hsum_conj (hgl2_conj_r M hM (Or.inr htr))
      (Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv rB))
  have hdisj₀ : Disjoint R₀ S₀ := by
    rw [Set.disjoint_left]
    rintro x ⟨M, hM, htrM, rfl⟩ ⟨N, hN, htrN, hEq⟩
    have hact : gl2Act M hM = gl2Act N hN := by
      ext v : 1
      have := congrArg (fun f : Perm (NZVec3 ⊕ B) ↦ f (Sum.inl v)) hEq
      simpa using this
    have hMN : M = N := by
      ext i j
      have hvec : ∀ w : NZVec3, M.mulVec w.1 = N.mulVec w.1 := fun w ↦
        congrArg Subtype.val (congrFun (congrArg DFunLike.coe hact) w)
      fin_cases j
      · have h := congrFun (hvec ⟨![1, 0], by decide⟩) i
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
      · have h := congrFun (hvec ⟨![0, 1], by decide⟩) i
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    rw [hMN, htrN] at htrM; exact absurd htrM (by decide)
  have hconj_step : ∀ (A M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hA : A.det = 2) (hM : M.det = 2)
      (f g : Perm B), Commute f g →
      ∃ (B' : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hB' : B'.det = 2),
        B'.trace = M.trace ∧
        conjAct (Equiv.sumCongr (gl2Act A hA) f) (Equiv.sumCongr (gl2Act M hM) g) =
          Equiv.sumCongr (gl2Act B' hB') g := by
    intro A M hA hM f g hfg
    obtain ⟨hB', hB'_eq⟩ := gl2Act_conj A M hA hM
    refine ⟨A * M * ((2 : ZMod 3) • A.adjugate), hB', gl2Act_trace_conj A M hA, ?_⟩
    rw [conjAct_apply, hsum_inv, hsum_mul, hsum_mul]
    exact congrArg₂ Equiv.sumCongr hB'_eq (by rw [hfg.eq, mul_inv_cancel_right])
  have hgr_sign : Perm.sign gl2Gr = -1 := by
    have hct : gl2Gr.cycleType = {8} :=
      gl2Act_isCycle_of_det_two_trace_ne_zero gl2Mr gl2Mr_det (Or.inl gl2Mr_tr)
    rw [Perm.sign_of_cycleType, hct]
    decide
  have ht₀_sign : Perm.sign t₀ = 1 := by
    rw [show t₀ = Equiv.sumCongr gl2Gt rB from rfl, Perm.sign_sumCongr, gl2Gt_sign,
      sign_finRotate_of_even (by omega) ⟨l, by omega⟩]
    decide
  have hsq₀ : (r₀ * s₀) ^ 2 ≠ (s₀ * r₀) ^ 2 := by
    intro heq
    have hrs : r₀ * s₀ = Equiv.sumCongr (gl2Gr * gl2Gs) 1 := by
      rw [show r₀ = Equiv.sumCongr gl2Gr rB from rfl,
        show s₀ = Equiv.sumCongr gl2Gs rB⁻¹ from rfl, hsum_mul, mul_inv_cancel]
    have hsr : s₀ * r₀ = Equiv.sumCongr (gl2Gs * gl2Gr) 1 := by
      rw [show r₀ = Equiv.sumCongr gl2Gr rB from rfl,
        show s₀ = Equiv.sumCongr gl2Gs rB⁻¹ from rfl, hsum_mul, inv_mul_cancel]
    rw [hrs, hsr, sq, sq, hsum_mul, hsum_mul] at heq
    have h1 := congrArg (fun f : Perm (NZVec3 ⊕ B) ↦ f (Sum.inl nzV0)) heq
    simp only [Equiv.sumCongr_apply, Sum.map_inl] at h1
    exact gl2GrGs_sq_ne (Sum.inl.inj h1)
  have ht₀_inv : conjAct t₀ (r₀ * s₀) = (r₀ * s₀)⁻¹ := by
    have hrs : r₀ * s₀ = Equiv.sumCongr (gl2Gr * gl2Gs) 1 := by
      rw [show r₀ = Equiv.sumCongr gl2Gr rB from rfl,
        show s₀ = Equiv.sumCongr gl2Gs rB⁻¹ from rfl, hsum_mul, mul_inv_cancel]
    rw [hrs, show t₀ = Equiv.sumCongr gl2Gt rB from rfl, conjAct_apply, hsum_inv, hsum_inv,
      hsum_mul, hsum_mul, mul_one, mul_inv_cancel, inv_one]
    congr 1
    exact gl2Gt_conj_inv
  have hc₀_sign : Perm.sign c₀ = -1 := by
    rw [show c₀ = Equiv.sumCongr gl2Gr 1 from rfl, Perm.sign_sumCongr, hgr_sign, map_one, mul_one]
  have hc₀_comm : Commute c₀ r₀ := by
    change Equiv.sumCongr gl2Gr 1 * Equiv.sumCongr gl2Gr rB =
      Equiv.sumCongr gl2Gr rB * Equiv.sumCongr gl2Gr 1
    rw [hsum_mul, hsum_mul, one_mul, mul_one]
  refine not_finite_inducedYD_of_embed_invertible_typeD ι' ρ hσ_eq' hτ_fix'
    (R₀ := R₀) (S₀ := S₀) (r₀ := r₀) (s₀ := s₀) (t₀ := t₀) (c₀ := c₀)
    hdisj₀ ⟨gl2Mr, gl2Mr_det, gl2Mr_tr, rfl⟩ ⟨gl2Ms, gl2Ms_det, gl2Ms_tr, rfl⟩ hR₀_conj hS₀_conj
    ?_ ?_ ?_ ?_ ht₀_sign hsq₀ ht₀_inv hc₀_sign hc₀_comm
  · rintro a (⟨A, hA, _, rfl⟩ | ⟨A, hA, _, rfl⟩) x ⟨M, hM, htr, rfl⟩
    · obtain ⟨B', hB', htrB, hEq⟩ := hconj_step A M hA hM rB rB (Commute.refl rB)
      exact ⟨B', hB', htrB.trans htr, hEq⟩
    · obtain ⟨B', hB', htrB, hEq⟩ :=
        hconj_step A M hA hM rB⁻¹ rB (Commute.inv_left (Commute.refl rB))
      exact ⟨B', hB', htrB.trans htr, hEq⟩
  · rintro a (⟨A, hA, _, rfl⟩ | ⟨A, hA, _, rfl⟩) y ⟨M, hM, htr, rfl⟩
    · obtain ⟨B', hB', htrB, hEq⟩ :=
        hconj_step A M hA hM rB rB⁻¹ (Commute.inv_right (Commute.refl rB))
      exact ⟨B', hB', htrB.trans htr, hEq⟩
    · obtain ⟨B', hB', htrB, hEq⟩ :=
        hconj_step A M hA hM rB⁻¹ rB⁻¹ (Commute.refl rB⁻¹)
      exact ⟨B', hB', htrB.trans htr, hEq⟩
  · rintro x ⟨M, hM, htr, rfl⟩
    obtain ⟨B', hB', htrB, hEq⟩ := hconj_step gl2Mt M gl2Mt_det hM rB rB (Commute.refl rB)
    exact ⟨B', hB', htrB.trans htr, hEq⟩
  · rintro y ⟨M, hM, htr, rfl⟩
    obtain ⟨B', hB', htrB, hEq⟩ :=
      hconj_step gl2Mt M gl2Mt_det hM rB rB⁻¹ (Commute.inv_right (Commute.refl rB))
    exact ⟨B', hB', htrB.trans htr, hEq⟩

end Models

end NicholsAlgebra
