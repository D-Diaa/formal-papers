module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Tactic.Positivity

/-!
# Stability of Near-Homomorphisms on Finite Abelian Groups

This module proves the elementary majority-vote stability theorem for near-homomorphisms on finite
abelian groups (Blum--Luby--Rubinfeld / Gowers--Milićević): a partially defined function on a dense
subset of a finite abelian group that respects at least a `1 - ε` fraction of additive pairs (or
additive quadruples) with `ε < 1 / 6` agrees with a global group homomorphism (or affine map) on at
least `(1 - 3 * ε) * |G₁|` elements. For `ZMod p`-modules (in particular finite vector spaces over
prime fields), the resulting affine map is automatically `ZMod p`-affine via
`AddMonoidHom.toZModLinearMap`, yielding both the linear-loss bound `(1 - 3 * ε) * |G₁|` and the
fourth-root bound `(1 - 5 * ε ^ (1 / 4)) * |G₁|`.

## Main declarations

- `AddMonoidHom.exists_card_eq_of_near_add`: majority-vote stability for near-additive functions on
  a subset `B` of a finite abelian group `G₁` with `ε < 1 / 6`, producing `g : G₁ →+ G₂` agreeing
  with `f` on at least `(1 - 3 * ε) * |G₁|` elements of `B`.
- `AddMonoidHom.exists_natCard_eq_of_near_add`: decidability-free `Set` and `Nat.card` form of
  `AddMonoidHom.exists_card_eq_of_near_add` assuming only `[Finite G₁]`.
- `AddMonoidHom.exists_affine_card_eq_of_near_additive_quadruple`: averaging reduction from
  near-preservation of additive quadruples `ϕ x + ϕ y = ϕ z + ϕ (x + y - z)` to a global shifted
  homomorphism `x ↦ g x + c`.
- `AddMonoidHom.exists_affine_card_eq_of_near_additive_quadruple_subtype`: subtype-domain variant
  for maps `ϕ : A → G₂`.
- `AffineMap.exists_card_eq_of_near_additive_quadruple`: `ZMod p`-affine specialization producing
  `Φ : G₁ →ᵃ[ZMod p] G₂` agreeing on at least `(1 - 3 * ε) * |G₁|` elements of `A`.
- `AffineMap.exists_card_eq_of_near_additive_quadruple_subtype`: subtype-domain `ZMod p`-affine
  specialization.
- `AffineMap.exists_card_eq_of_near_additive_quadruple_rpow`: fourth-root-loss corollary
  `(1 - 5 * ε ^ (1 / 4)) * |G₁|` for `ϕ : G₁ → G₂`.
- `AffineMap.exists_card_eq_of_near_additive_quadruple_rpow_subtype`: subtype-domain fourth-root
  corollary for `ϕ : A → G₂`.
- `AffineMap.exists_natCard_eq_of_near_additive_quadruple`: decidability-free `Set` and `Nat.card`
  `ZMod p`-affine stability theorem for `ϕ : A → G₂` assuming only `[Finite G₁]`.
- `AffineMap.exists_natCard_eq_of_near_additive_quadruple_rpow`: decidability-free `Set` and
  `Nat.card` fourth-root-loss form for `ϕ : A → G₂`.
- `AddMonoidHom.exists_near_add_zmod_three_witness`,
  `AddMonoidHom.exists_near_add_tight_zmod_three_zmod_two`,
  `AffineMap.exists_near_additive_quadruple_zmod_three_witness`,
  `AffineMap.exists_not_near_affine_zmod_three`: non-vacuity and sharpness witnesses on `ZMod 3`.
-/

@[expose] public section

open Finset

private lemma card_pair_inter_translate_ge {G₁ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [DecidableEq G₁] (Q : Finset (G₁ × G₁)) (x : G₁) :
    (2 * (Q.card : ℝ) - (Fintype.card G₁ : ℝ) ^ 2) ≤
      ((Finset.univ.filter fun p : G₁ × G₁ ↦
        (x + p.1, p.2) ∈ Q ∧ (x + p.2, p.1) ∈ Q).card : ℝ) := by
  let A₁ : Finset (G₁ × G₁) := Finset.univ.filter fun p ↦ (x + p.1, p.2) ∈ Q
  let A₂ : Finset (G₁ × G₁) := Finset.univ.filter fun p ↦ (x + p.2, p.1) ∈ Q
  have hA₁ : A₁.card = Q.card :=
    Finset.card_bij (fun p _ ↦ (x + p.1, p.2)) (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
      (fun _ _ _ _ h ↦ let ⟨h1, h2⟩ := Prod.mk.inj h; Prod.ext (add_left_cancel h1) h2)
      (fun q hq ↦ ⟨(q.1 - x, q.2), by simp [A₁, hq], by ext <;> simp⟩)
  have hA₂ : A₂.card = Q.card :=
    Finset.card_bij (fun p _ ↦ (x + p.2, p.1)) (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
      (fun _ _ _ _ h ↦ let ⟨h1, h2⟩ := Prod.mk.inj h; Prod.ext h2 (add_left_cancel h1))
      (fun q hq ↦ ⟨(q.2, q.1 - x), by simp [A₂, hq], by ext <;> simp⟩)
  have hinter : (Finset.univ.filter fun p : G₁ × G₁ ↦
      (x + p.1, p.2) ∈ Q ∧ (x + p.2, p.1) ∈ Q) = A₁ ∩ A₂ := by ext p; simp [A₁, A₂]
  have hunion : (A₁ ∪ A₂).card ≤ Fintype.card G₁ * Fintype.card G₁ :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_prod G₁ G₁)
  have hie := Finset.card_inter_add_card_union A₁ A₂
  have hie_r : ((A₁ ∩ A₂).card : ℝ) + ((A₁ ∪ A₂).card : ℝ) = (Q.card : ℝ) + (Q.card : ℝ) := by
    exact_mod_cast (by omega : (A₁ ∩ A₂).card + (A₁ ∪ A₂).card = Q.card + Q.card)
  have hunion_r : ((A₁ ∪ A₂).card : ℝ) ≤ (Fintype.card G₁ : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast hunion
  rw [hinter]; linarith

private lemma exists_majority_shift {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [DecidableEq G₁] [AddCommGroup G₂] [DecidableEq G₂]
    (B : Finset G₁) (f : G₁ → G₂) {ε : ℝ} (hε : ε < 1 / 6)
    (hf : (1 - ε) * (Fintype.card G₁ : ℝ) ^ 2 ≤
      (((B ×ˢ B).filter fun p ↦ p.1 + p.2 ∈ B ∧ f p.1 + f p.2 = f (p.1 + p.2)).card : ℝ))
    (x : G₁) :
    ∃ w : G₂, (1 - 2 * ε) * (Fintype.card G₁ : ℝ) ≤
      ((B.filter fun y ↦ x + y ∈ B ∧ f (x + y) - f y = w).card : ℝ) := by
  set N : ℝ := (Fintype.card G₁ : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let Q : Finset (G₁ × G₁) :=
    (B ×ˢ B).filter fun p ↦ p.1 + p.2 ∈ B ∧ f p.1 + f p.2 = f (p.1 + p.2)
  let S : Finset (G₁ × G₁) :=
    Finset.univ.filter fun p ↦ (x + p.1, p.2) ∈ Q ∧ (x + p.2, p.1) ∈ Q
  have hS_ge : (1 - 2 * ε) * N ^ 2 ≤ (S.card : ℝ) := by
    have h1 := card_pair_inter_translate_ge Q x
    change 2 * (Q.card : ℝ) - N ^ 2 ≤ (S.card : ℝ) at h1
    linarith
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have h12 : 0 < 1 - 2 * ε := by linarith
    have hpos : 0 < (1 - 2 * ε) * N ^ 2 := mul_pos h12 (sq_pos_of_pos hN_pos)
    linarith
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hS_pos)
  let Y : Finset G₁ := B.filter fun y ↦ x + y ∈ B
  let δ : G₁ → G₂ := fun y ↦ f (x + y) - f y
  let W : Finset G₂ := Y.image δ
  let C : G₂ → Finset G₁ := fun w ↦ Y.filter fun y ↦ δ y = w
  have hS_sub : S ⊆ W.biUnion fun w ↦ C w ×ˢ C w := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hq1 := Finset.mem_filter.mp hp'.1
    have hq2 := Finset.mem_filter.mp hp'.2
    have hy1_Y : p.1 ∈ Y := Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp hq2.1).2, (Finset.mem_product.mp hq1.1).1⟩
    have hy2_Y : p.2 ∈ Y := Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp hq1.1).2, (Finset.mem_product.mp hq2.1).1⟩
    have hcomm : (x + p.1) + p.2 = (x + p.2) + p.1 := add_right_comm x p.1 p.2
    have hfeq : f (x + p.1) + f p.2 = f (x + p.2) + f p.1 := by
      rw [hq1.2.2, hcomm, ← hq2.2.2]
    have hδ : δ p.2 = δ p.1 := by
      dsimp only [δ]
      rw [sub_eq_sub_iff_add_eq_add]
      exact hfeq.symm
    refine Finset.mem_biUnion.mpr ⟨δ p.1, Finset.mem_image_of_mem δ hy1_Y, ?_⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hy1_Y, rfl⟩, Finset.mem_filter.mpr ⟨hy2_Y, hδ⟩⟩
  have hW_ne : W.Nonempty := by
    obtain ⟨p, hp⟩ := hS_ne
    obtain ⟨w, hw, _⟩ := Finset.mem_biUnion.mp (hS_sub hp)
    exact ⟨w, hw⟩
  obtain ⟨w, hwW, hw_max⟩ := Finset.exists_max_image W (fun w ↦ (C w).card) hW_ne
  have hcard_le : S.card ≤ (C w).card * Y.card := by
    calc S.card
        ≤ (W.biUnion fun u ↦ C u ×ˢ C u).card := Finset.card_le_card hS_sub
      _ ≤ ∑ u ∈ W, (C u ×ˢ C u).card := Finset.card_biUnion_le
      _ = ∑ u ∈ W, (C u).card * (C u).card := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.card_product (C u) (C u)
      _ ≤ ∑ u ∈ W, (C w).card * (C u).card := by
          refine Finset.sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ (hw_max u hu)
      _ = (C w).card * ∑ u ∈ W, (C u).card := (Finset.mul_sum W _ _).symm
      _ = (C w).card * Y.card := by
          congr 1
          exact (Finset.card_eq_sum_card_image δ Y).symm
  have hY_le : (Y.card : ℝ) ≤ N := Nat.cast_le.mpr (Finset.card_le_univ Y)
  have hCw_mul : (1 - 2 * ε) * N ^ 2 ≤ ((C w).card : ℝ) * N := by
    calc (1 - 2 * ε) * N ^ 2
        ≤ (S.card : ℝ) := hS_ge
      _ ≤ ((C w).card : ℝ) * (Y.card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ ((C w).card : ℝ) * N := by gcongr
  have hCw_ge : (1 - 2 * ε) * N ≤ ((C w).card : ℝ) := by
    nlinarith
  have hC_eq : C w = B.filter fun y ↦ x + y ∈ B ∧ f (x + y) - f y = w := by
    ext y
    simp [C, Y, δ, and_assoc]
  exact ⟨w, hC_eq ▸ hCw_ge⟩

private lemma exists_triple_inter_mem {G₁ : Type*} [AddCommGroup G₁] [Fintype G₁]
    {T₁ T₂ T₃ : Finset G₁} {ε : ℝ} (hε : ε < 1 / 6)
    (h1 : (1 - 2 * ε) * (Fintype.card G₁ : ℝ) ≤ (T₁.card : ℝ))
    (h2 : (1 - 2 * ε) * (Fintype.card G₁ : ℝ) ≤ (T₂.card : ℝ))
    (h3 : (1 - 2 * ε) * (Fintype.card G₁ : ℝ) ≤ (T₃.card : ℝ)) :
    ∃ y : G₁, y ∈ T₁ ∧ y ∈ T₂ ∧ y ∈ T₃ := by
  classical
  set N : ℝ := (Fintype.card G₁ : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hcompl : ∀ T : Finset G₁, (1 - 2 * ε) * N ≤ (T.card : ℝ) →
      ((Tᶜ).card : ℝ) ≤ 2 * ε * N := by
    intro T hT
    have hadd : (T.card : ℝ) + ((Tᶜ).card : ℝ) = N := by
      dsimp only [N]
      exact_mod_cast Finset.card_add_card_compl T
    linarith
  have hc1 := hcompl T₁ h1
  have hc2 := hcompl T₂ h2
  have hc3 := hcompl T₃ h3
  have hunion_le : (((T₁ᶜ ∪ T₂ᶜ) ∪ T₃ᶜ).card : ℝ) ≤
      ((T₁ᶜ).card : ℝ) + ((T₂ᶜ).card : ℝ) + ((T₃ᶜ).card : ℝ) := by
    have hnat : ((T₁ᶜ ∪ T₂ᶜ) ∪ T₃ᶜ).card ≤ (T₁ᶜ).card + (T₂ᶜ).card + (T₃ᶜ).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    exact_mod_cast hnat
  have hstrict : (((T₁ᶜ ∪ T₂ᶜ) ∪ T₃ᶜ).card : ℝ) < N := by
    have h6 : 6 * ε * N < N := by nlinarith
    linarith
  have hlt : ((T₁ᶜ ∪ T₂ᶜ) ∪ T₃ᶜ).card < Fintype.card G₁ := Nat.cast_lt.mp hstrict
  have hne : (((T₁ᶜ ∪ T₂ᶜ) ∪ T₃ᶜ)ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    omega
  obtain ⟨y, hy⟩ := hne
  simp only [Finset.mem_compl, Finset.mem_union, not_or, not_not] at hy
  exact ⟨y, hy.1.1, hy.1.2, hy.2⟩

private lemma nonneg_of_card_quadruple_ge {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [DecidableEq G₁] [AddCommGroup G₂] [DecidableEq G₂]
    {A : Finset G₁} {ϕ : G₁ → G₂} {ε : ℝ}
    (hϕ : (1 - ε) * (Fintype.card G₁ : ℝ) ^ 3 ≤
      (((A ×ˢ (A ×ˢ A)).filter fun t ↦
        t.1 + t.2.1 - t.2.2 ∈ A ∧ ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ (t.1 + t.2.1 - t.2.2)).card :
          ℝ)) :
    0 ≤ ε := by
  set N : ℝ := (Fintype.card G₁ : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (((A ×ˢ (A ×ˢ A)).filter fun t ↦
      t.1 + t.2.1 - t.2.2 ∈ A ∧ ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ (t.1 + t.2.1 - t.2.2)).card :
        ℝ) ≤ N ^ 3 := by
    have hnat : ((A ×ˢ (A ×ˢ A)).filter fun t ↦
        t.1 + t.2.1 - t.2.2 ∈ A ∧ ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ (t.1 + t.2.1 - t.2.2)).card ≤
        Fintype.card G₁ ^ 3 := by
      calc _ ≤ Fintype.card (G₁ × G₁ × G₁) := Finset.card_le_univ _
        _ = Fintype.card G₁ * (Fintype.card G₁ * Fintype.card G₁) := by
            rw [Fintype.card_prod, Fintype.card_prod]
        _ = Fintype.card G₁ ^ 3 := by ring
    dsimp only [N]
    exact_mod_cast hnat
  have hN3_pos : 0 < N ^ 3 := pow_pos hN_pos 3
  nlinarith

private lemma three_mul_le_five_mul_rpow_quarter {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    3 * ε ≤ 5 * ε ^ ((1 : ℝ) / 4) := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · simp
  · have hrpow : ε ≤ ε ^ ((1 : ℝ) / 4) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hpos h1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
    have hrpow_nn : 0 ≤ ε ^ ((1 : ℝ) / 4) := by positivity
    linarith

namespace AddMonoidHom

section FiniteAbelian

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [DecidableEq G₂]

/-- Majority-vote stability theorem for near-homomorphisms on finite abelian groups: if
`f : G₁ → G₂` preserves addition on a subset `B ⊆ G₁` for at least `(1 - ε) * |G₁| ^ 2` pairs
`(x, y) ∈ B × B` with `x + y ∈ B` and `ε < 1 / 6`, then there exists a global homomorphism
`g : G₁ →+ G₂` agreeing with `f` on at least `(1 - 3 * ε) * |G₁|` elements of `B`. -/
theorem exists_card_eq_of_near_add
    {B : Finset G₁} {f : G₁ → G₂} {ε : ℝ} (hε : ε < 1 / 6)
    (hf : (1 - ε) * (Fintype.card G₁ : ℝ) ^ 2 ≤
      (((B ×ˢ B).filter fun p ↦ p.1 + p.2 ∈ B ∧ f p.1 + f p.2 = f (p.1 + p.2)).card : ℝ)) :
    ∃ g : G₁ →+ G₂,
      (1 - 3 * ε) * (Fintype.card G₁ : ℝ) ≤
        ((B.filter fun u ↦ g u = f u).card : ℝ) := by
  set N : ℝ := (Fintype.card G₁ : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let Q : Finset (G₁ × G₁) :=
    (B ×ˢ B).filter fun p ↦ p.1 + p.2 ∈ B ∧ f p.1 + f p.2 = f (p.1 + p.2)
  have hQ_ge : (1 - ε) * N ^ 2 ≤ (Q.card : ℝ) := hf
  have hB_ge : (1 - ε) * N ≤ (B.card : ℝ) := by
    have hQB : (Q.card : ℝ) ≤ (B.card : ℝ) * N := by
      have h1 : Q.card ≤ B.card * B.card := by
        calc Q.card ≤ (B ×ˢ B).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = B.card * B.card := Finset.card_product B B
      have h2 : B.card ≤ Fintype.card G₁ := Finset.card_le_univ B
      have h3 : Q.card ≤ B.card * Fintype.card G₁ := h1.trans (Nat.mul_le_mul_left _ h2)
      dsimp only [N]
      exact_mod_cast h3
    nlinarith
  have hmaj : ∀ x : G₁, ∃ w : G₂, (1 - 2 * ε) * N ≤
      ((B.filter fun y ↦ x + y ∈ B ∧ f (x + y) - f y = w).card : ℝ) :=
    fun x ↦ exists_majority_shift B f hε hf x
  choose gFun hgFun using hmaj
  let D : G₁ → Finset G₁ := fun x ↦ B.filter fun y ↦ x + y ∈ B ∧ f (x + y) - f y = gFun x
  have hadd : ∀ x₁ x₂ : G₁, gFun (x₁ + x₂) = gFun x₁ + gFun x₂ := by
    intro x₁ x₂
    let T₂ : Finset G₁ := Finset.univ.filter fun y ↦ x₁ + y ∈ D x₂
    have hT₂_card : T₂.card = (D x₂).card := by
      refine Finset.card_bij (fun y _ ↦ x₁ + y) ?_ ?_ ?_
      · intro y hy
        exact (Finset.mem_filter.mp hy).2
      · intro y₁ _ y₂ _ h
        exact add_left_cancel h
      · intro z hz
        exact ⟨z - x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hz⟩, by simp⟩
    have hT₂_ge : (1 - 2 * ε) * N ≤ (T₂.card : ℝ) := by
      rw [hT₂_card]
      exact hgFun x₂
    obtain ⟨y, hy1, hy2, hy3⟩ := exists_triple_inter_mem hε (hgFun x₁) hT₂_ge (hgFun (x₁ + x₂))
    have h1 := (Finset.mem_filter.mp hy1).2.2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy2).2).2.2
    have h3 := (Finset.mem_filter.mp hy3).2.2
    have hcomm : x₂ + (x₁ + y) = (x₁ + x₂) + y := by abel
    rw [hcomm] at h2
    calc gFun (x₁ + x₂)
        = f ((x₁ + x₂) + y) - f y := h3.symm
      _ = (f (x₁ + y) - f y) + (f ((x₁ + x₂) + y) - f (x₁ + y)) := by abel
      _ = gFun x₁ + gFun x₂ := by rw [h1, h2]
  let g : G₁ →+ G₂ := AddMonoidHom.mk' gFun hadd
  refine ⟨g, ?_⟩
  let E : Finset G₁ := B.filter fun u ↦ g u ≠ f u
  let Bad : Finset (G₁ × G₁) := Finset.univ.filter fun p ↦ p.1 ∈ E ∧ p.2 ∈ D p.1
  have hBad_sub : Bad ⊆ Qᶜ := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have huE := Finset.mem_filter.mp hp'.1
    have hyD := Finset.mem_filter.mp hp'.2
    rw [Finset.mem_compl]
    intro hpQ
    have hq := (Finset.mem_filter.mp hpQ).2.2
    have hge : g p.1 = f p.1 := by
      change gFun p.1 = f p.1
      rw [← hyD.2.2, ← hq]
      abel
    exact huE.2 hge
  have hBad_le : (Bad.card : ℝ) ≤ ε * N ^ 2 := by
    have h1 : (Bad.card : ℝ) ≤ ((Qᶜ).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hBad_sub)
    have h2 : (Q.card : ℝ) + ((Qᶜ).card : ℝ) = N ^ 2 := by
      have hnat : Q.card + (Qᶜ).card = Fintype.card G₁ * Fintype.card G₁ := by
        rw [Finset.card_add_card_compl, Fintype.card_prod]
      dsimp only [N]
      rw [sq]
      exact_mod_cast hnat
    linarith
  have hBad_card : Bad.card = ∑ u ∈ E, (D u).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_sigma.mpr ⟨hp'.1, hp'.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2)
    · intro s hs
      have hs' := Finset.mem_sigma.mp hs
      exact ⟨(s.1, s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'.1, hs'.2⟩, rfl⟩
  have hBad_ge : (E.card : ℝ) * ((1 - 2 * ε) * N) ≤ (Bad.card : ℝ) := by
    rw [hBad_card, Nat.cast_sum]
    calc (E.card : ℝ) * ((1 - 2 * ε) * N)
        = ∑ _u ∈ E, (1 - 2 * ε) * N := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ E, ((D u).card : ℝ) := Finset.sum_le_sum fun u _ ↦ hgFun u
  have hE_le : (E.card : ℝ) ≤ 2 * ε * N := by
    have hhalf : (1 / 2 : ℝ) * N ≤ (1 - 2 * ε) * N := by nlinarith
    have hE_nn : (0 : ℝ) ≤ (E.card : ℝ) := Nat.cast_nonneg _
    have hmul : (E.card : ℝ) * ((1 / 2 : ℝ) * N) ≤ ε * N ^ 2 :=
      (mul_le_mul_of_nonneg_left hhalf hE_nn).trans (hBad_ge.trans hBad_le)
    nlinarith
  have hsplit : ((B.filter fun u ↦ g u = f u).card : ℝ) + (E.card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := B) (p := fun u ↦ g u = f u)
  linarith

/-- Stability theorem for maps nearly preserving additive quadruples on a finite abelian group: if
`ϕ : G₁ → G₂` satisfies `x + y - z ∈ A` and `ϕ x + ϕ y = ϕ z + ϕ (x + y - z)` for at least
`(1 - ε) * |G₁| ^ 3` triples `(x, y, z) ∈ A ^ 3` with `ε < 1 / 6`, then there exist a homomorphism
`g : G₁ →+ G₂` and a constant `c : G₂` such that `g x + c = ϕ x` for at least `(1 - 3 * ε) * |G₁|`
elements `x ∈ A`. -/
theorem exists_affine_card_eq_of_near_additive_quadruple
    {A : Finset G₁} {ϕ : G₁ → G₂} {ε : ℝ} (hε : ε < 1 / 6)
    (hϕ : (1 - ε) * (Fintype.card G₁ : ℝ) ^ 3 ≤
      (((A ×ˢ (A ×ˢ A)).filter fun t ↦
        t.1 + t.2.1 - t.2.2 ∈ A ∧ ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ (t.1 + t.2.1 - t.2.2)).card :
          ℝ)) :
    ∃ (g : G₁ →+ G₂) (c : G₂),
      (1 - 3 * ε) * (Fintype.card G₁ : ℝ) ≤
        ((A.filter fun x ↦ g x + c = ϕ x).card : ℝ) := by
  set N : ℝ := (Fintype.card G₁ : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let T : Finset (G₁ × G₁ × G₁) :=
    (A ×ˢ (A ×ˢ A)).filter fun t ↦
      t.1 + t.2.1 - t.2.2 ∈ A ∧ ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ (t.1 + t.2.1 - t.2.2)
  let Tz : G₁ → Finset (G₁ × G₁) := fun z ↦
    (A ×ˢ A).filter fun p ↦ p.1 + p.2 - z ∈ A ∧ ϕ p.1 + ϕ p.2 = ϕ z + ϕ (p.1 + p.2 - z)
  have hT_card : T.card = ∑ z ∈ A, (Tz z).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun t _ ↦ ⟨t.2.2, (t.1, t.2.1)⟩) ?_ ?_ ?_
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      have hmem := Finset.mem_product.mp ht'.1
      have hmem2 := Finset.mem_product.mp hmem.2
      exact Finset.mem_sigma.mpr ⟨hmem2.2,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem.1, hmem2.1⟩, ht'.2⟩⟩
    · intro t₁ _ t₂ _ h
      have hz : t₁.2.2 = t₂.2.2 := congrArg Sigma.fst h
      have hp : (t₁.1, t₁.2.1) = (t₂.1, t₂.2.1) := eq_of_heq (Sigma.mk.inj h).2
      rcases Prod.mk.inj hp with ⟨h1, h2⟩
      exact Prod.ext h1 (Prod.ext h2 hz)
    · intro s hs
      have hs' := Finset.mem_sigma.mp hs
      have hp := Finset.mem_filter.mp hs'.2
      have hmem := Finset.mem_product.mp hp.1
      refine ⟨(s.2.1, s.2.2, s.1), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hmem.1, Finset.mem_product.mpr ⟨hmem.2, hs'.1⟩⟩, hp.2⟩
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := by
    have h1 : 0 < 1 - ε := by linarith
    have hpos : 0 < (1 - ε) * N ^ 3 := mul_pos h1 (pow_pos hN_pos 3)
    linarith
  have hA_ne : A.Nonempty := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hT_pos)
    exact ⟨t.1, (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1⟩
  have hz₀_ex : ∃ z₀ ∈ A, (1 - ε) * N ^ 2 ≤ ((Tz z₀).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ z ∈ A, ((Tz z).card : ℝ) < ∑ _z ∈ A, (1 - ε) * N ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hA_ne hnone
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hA_le : (A.card : ℝ) ≤ N := Nat.cast_le.mpr (Finset.card_le_univ A)
    have h1e_nn : 0 ≤ (1 - ε) * N ^ 2 := by nlinarith [sq_nonneg N]
    have hmul_le : (A.card : ℝ) * ((1 - ε) * N ^ 2) ≤ N * ((1 - ε) * N ^ 2) :=
      mul_le_mul_of_nonneg_right hA_le h1e_nn
    have hsum_eq : (T.card : ℝ) = ∑ z ∈ A, ((Tz z).card : ℝ) := by exact_mod_cast hT_card
    nlinarith
  obtain ⟨z₀, _hz₀, hTz₀⟩ := hz₀_ex
  let B : Finset G₁ := A.image fun x ↦ x - z₀
  let f : G₁ → G₂ := fun u ↦ ϕ (u + z₀) - ϕ z₀
  have hmemB : ∀ u : G₁, u ∈ B ↔ u + z₀ ∈ A := by
    intro u
    simp only [B, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hu
      exact ⟨u + z₀, hu, by abel⟩
  have hQ_card : ((B ×ˢ B).filter fun p ↦ p.1 + p.2 ∈ B ∧ f p.1 + f p.2 = f (p.1 + p.2)).card =
      (Tz z₀).card := by
    refine Finset.card_bij (fun p _ ↦ (p.1 + z₀, p.2 + z₀)) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hmem := Finset.mem_product.mp hp'.1
      have h1 : p.1 + z₀ ∈ A := (hmemB p.1).mp hmem.1
      have h2 : p.2 + z₀ ∈ A := (hmemB p.2).mp hmem.2
      have hsum_eq : (p.1 + z₀) + (p.2 + z₀) - z₀ = (p.1 + p.2) + z₀ := by abel
      have h3 : (p.1 + z₀) + (p.2 + z₀) - z₀ ∈ A := by
        rw [hsum_eq]
        exact (hmemB (p.1 + p.2)).mp hp'.2.1
      have h4 : ϕ (p.1 + z₀) + ϕ (p.2 + z₀) = ϕ z₀ + ϕ ((p.1 + z₀) + (p.2 + z₀) - z₀) := by
        rw [hsum_eq]
        have hf_eq := hp'.2.2
        dsimp only [f] at hf_eq
        calc ϕ (p.1 + z₀) + ϕ (p.2 + z₀)
            = (ϕ (p.1 + z₀) - ϕ z₀) + (ϕ (p.2 + z₀) - ϕ z₀) + (ϕ z₀ + ϕ z₀) := by abel
          _ = (ϕ (p.1 + p.2 + z₀) - ϕ z₀) + (ϕ z₀ + ϕ z₀) := by rw [hf_eq]
          _ = ϕ z₀ + ϕ (p.1 + p.2 + z₀) := by abel
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3, h4⟩
    · intro p₁ _ p₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (add_right_cancel h1) (add_right_cancel h2)
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hmem := Finset.mem_product.mp hq'.1
      refine ⟨(q.1 - z₀, q.2 - z₀), ?_, ?_⟩
      · have h1 : q.1 - z₀ ∈ B := (hmemB _).mpr (by simpa using hmem.1)
        have h2 : q.2 - z₀ ∈ B := (hmemB _).mpr (by simpa using hmem.2)
        have hsum_eq : (q.1 - z₀) + (q.2 - z₀) + z₀ = q.1 + q.2 - z₀ := by abel
        have h3 : (q.1 - z₀) + (q.2 - z₀) ∈ B := (hmemB _).mpr (by rw [hsum_eq]; exact hq'.2.1)
        have h4 : f (q.1 - z₀) + f (q.2 - z₀) = f ((q.1 - z₀) + (q.2 - z₀)) := by
          dsimp only [f]
          rw [sub_add_cancel, sub_add_cancel, hsum_eq]
          calc (ϕ q.1 - ϕ z₀) + (ϕ q.2 - ϕ z₀)
              = (ϕ q.1 + ϕ q.2) - (ϕ z₀ + ϕ z₀) := by abel
            _ = (ϕ z₀ + ϕ (q.1 + q.2 - z₀)) - (ϕ z₀ + ϕ z₀) := by rw [hq'.2.2]
            _ = ϕ (q.1 + q.2 - z₀) - ϕ z₀ := by abel
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3, h4⟩
      · ext <;> simp
  have hf_ge : (1 - ε) * N ^ 2 ≤
      (((B ×ˢ B).filter fun p ↦ p.1 + p.2 ∈ B ∧ f p.1 + f p.2 = f (p.1 + p.2)).card : ℝ) := by
    rw [hQ_card]
    exact hTz₀
  obtain ⟨g, hg⟩ := exists_card_eq_of_near_add hε hf_ge
  refine ⟨g, ϕ z₀ - g z₀, ?_⟩
  have hcard_eq : (A.filter fun x ↦ g x + (ϕ z₀ - g z₀) = ϕ x).card =
      (B.filter fun u ↦ g u = f u).card := by
    refine Finset.card_bij (fun x _ ↦ x - z₀) ?_ ?_ ?_
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨(hmemB _).mpr (by simpa using hx'.1), ?_⟩
      dsimp only [f]
      rw [sub_add_cancel, map_sub]
      calc g x - g z₀
          = (g x + (ϕ z₀ - g z₀)) - ϕ z₀ := by abel
        _ = ϕ x - ϕ z₀ := by rw [hx'.2]
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.mp h
    · intro u hu
      have hu' := Finset.mem_filter.mp hu
      refine ⟨u + z₀, Finset.mem_filter.mpr ⟨(hmemB u).mp hu'.1, ?_⟩, by abel⟩
      rw [map_add]
      have hgu := hu'.2
      dsimp only [f] at hgu
      calc g u + g z₀ + (ϕ z₀ - g z₀)
          = g u + ϕ z₀ := by abel
        _ = (ϕ (u + z₀) - ϕ z₀) + ϕ z₀ := by rw [hgu]
        _ = ϕ (u + z₀) := by abel
  rw [hcard_eq]
  exact hg

/-- Subtype-domain version of `AddMonoidHom.exists_affine_card_eq_of_near_additive_quadruple` for a
map `ϕ : A → G₂` defined directly on the subset `A : Finset G₁`. -/
theorem exists_affine_card_eq_of_near_additive_quadruple_subtype
    {A : Finset G₁} {ϕ : A → G₂} {ε : ℝ} (hε : ε < 1 / 6)
    (hϕ : (1 - ε) * (Fintype.card G₁ : ℝ) ^ 3 ≤
      (((A.attach ×ˢ (A.attach ×ˢ A.attach)).filter fun t ↦
        if h : (t.1 : G₁) + t.2.1 - t.2.2 ∈ A then
          ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ ⟨(t.1 : G₁) + t.2.1 - t.2.2, h⟩
        else False).card : ℝ)) :
    ∃ (g : G₁ →+ G₂) (c : G₂),
      (1 - 3 * ε) * (Fintype.card G₁ : ℝ) ≤
        ((A.attach.filter fun x ↦ g x.1 + c = ϕ x).card : ℝ) := by
  let ϕ' : G₁ → G₂ := fun x ↦ if hx : x ∈ A then ϕ ⟨x, hx⟩ else 0
  have hcard_triples :
      ((A ×ˢ (A ×ˢ A)).filter fun t ↦
        t.1 + t.2.1 - t.2.2 ∈ A ∧ ϕ' t.1 + ϕ' t.2.1 = ϕ' t.2.2 + ϕ' (t.1 + t.2.1 - t.2.2)).card =
      ((A.attach ×ˢ (A.attach ×ˢ A.attach)).filter fun t ↦
        if h : (t.1 : G₁) + t.2.1 - t.2.2 ∈ A then
          ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ ⟨(t.1 : G₁) + t.2.1 - t.2.2, h⟩
        else False).card := by
    refine Finset.card_bij (fun t ht ↦
      (⟨t.1, (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1⟩,
       ⟨t.2.1, (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).1⟩,
       ⟨t.2.2, (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).2⟩))
      ?_ ?_ ?_
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      have h1 := (Finset.mem_product.mp ht'.1).1
      have h2 := (Finset.mem_product.mp (Finset.mem_product.mp ht'.1).2).1
      have h3 := (Finset.mem_product.mp (Finset.mem_product.mp ht'.1).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩⟩, ?_⟩
      simp only [ht'.2.1, ↓reduceDIte]
      have heq := ht'.2.2
      simp only [ϕ', h1, h2, h3, ht'.2.1, ↓reduceDIte] at heq
      exact heq
    · intro t₁ _ t₂ _ h
      exact Prod.ext (congrArg (fun x ↦ (x.1 : G₁)) h)
        (Prod.ext (congrArg (fun x ↦ (x.2.1 : G₁)) h) (congrArg (fun x ↦ (x.2.2 : G₁)) h))
    · intro s hs
      have hs' := Finset.mem_filter.mp hs
      have hcond := hs'.2
      split_ifs at hcond with hmem
      refine ⟨((s.1 : G₁), (s.2.1 : G₁), (s.2.2 : G₁)), ?_, rfl⟩
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨s.1.2, Finset.mem_product.mpr ⟨s.2.1.2, s.2.2.2⟩⟩, hmem, ?_⟩
      simp only [ϕ', s.1.2, s.2.1.2, s.2.2.2, hmem, ↓reduceDIte]
      exact hcond
  have hϕ' : (1 - ε) * (Fintype.card G₁ : ℝ) ^ 3 ≤
      (((A ×ˢ (A ×ˢ A)).filter fun t ↦
        t.1 + t.2.1 - t.2.2 ∈ A ∧
          ϕ' t.1 + ϕ' t.2.1 = ϕ' t.2.2 + ϕ' (t.1 + t.2.1 - t.2.2)).card : ℝ) := by
    rw [hcard_triples]
    exact hϕ
  obtain ⟨g, c, hgc⟩ := exists_affine_card_eq_of_near_additive_quadruple hε hϕ'
  refine ⟨g, c, ?_⟩
  have hcard_eq : (A.attach.filter fun x ↦ g x.1 + c = ϕ x).card =
      (A.filter fun x ↦ g x + c = ϕ' x).card := by
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨x.2, ?_⟩
      simpa [ϕ', x.2] using hx'
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      refine ⟨⟨x, hx'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
      simpa [ϕ', hx'.1] using hx'.2
  rw [hcard_eq]
  exact hgc

end FiniteAbelian

section SetNatCard

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [Finite G₁] [AddCommGroup G₂]

/-- Set and `Nat.card` form of `AddMonoidHom.exists_card_eq_of_near_add`, requiring only
`[Finite G₁]` and no decidable equality instances. -/
theorem exists_natCard_eq_of_near_add
    {B : Set G₁} {f : G₁ → G₂} {ε : ℝ} (hε : ε < 1 / 6)
    (hf : (1 - ε) * (Nat.card G₁ : ℝ) ^ 2 ≤
      (Nat.card {p : G₁ × G₁ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 + p.2 ∈ B ∧
        f p.1 + f p.2 = f (p.1 + p.2)} : ℝ)) :
    ∃ g : G₁ →+ G₂,
      (1 - 3 * ε) * (Nat.card G₁ : ℝ) ≤ (Nat.card {u : G₁ // u ∈ B ∧ g u = f u} : ℝ) := by
  classical
  have := Fintype.ofFinite G₁
  let Bf : Finset G₁ := B.toFinset
  have hQ : Nat.card {p : G₁ × G₁ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 + p.2 ∈ B ∧
      f p.1 + f p.2 = f (p.1 + p.2)} =
      ((Bf ×ˢ Bf).filter fun p ↦ p.1 + p.2 ∈ Bf ∧ f p.1 + f p.2 = f (p.1 + p.2)).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun p ↦ ⟨p.1, ?_⟩, fun p ↦ ⟨p.1, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · simp [Bf, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
    · have hp := Finset.mem_filter.mp p.2
      have hm := Finset.mem_product.mp hp.1
      exact ⟨Set.mem_toFinset.mp hm.1, Set.mem_toFinset.mp hm.2,
        Set.mem_toFinset.mp hp.2.1, hp.2.2⟩
  rw [Nat.card_eq_fintype_card, hQ] at hf
  obtain ⟨g, hg⟩ := exists_card_eq_of_near_add hε hf
  refine ⟨g, ?_⟩
  have hE : Nat.card {u : G₁ // u ∈ B ∧ g u = f u} = (Bf.filter fun u ↦ g u = f u).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun u ↦ ⟨u.1, ?_⟩, fun u ↦ ⟨u.1, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · simp [Bf, u.2.1, u.2.2]
    · have hu := Finset.mem_filter.mp u.2
      exact ⟨Set.mem_toFinset.mp hu.1, hu.2⟩
  rw [Nat.card_eq_fintype_card, hE]
  exact hg

end SetNatCard

end AddMonoidHom

namespace AffineMap

section ZModModule

variable (p : ℕ) {G₁ G₂ : Type*} [AddCommGroup G₁] [Module (ZMod p) G₁] [Fintype G₁]
  [DecidableEq G₁] [AddCommGroup G₂] [Module (ZMod p) G₂] [DecidableEq G₂]

/-- Stability theorem for near-affine maps between `ZMod p`-modules (in particular finite vector
spaces over prime fields): if `ϕ : G₁ → G₂` satisfies `x + y - z ∈ A` and
`ϕ x + ϕ y = ϕ z + ϕ (x + y - z)` for at least `(1 - ε) * |G₁| ^ 3` triples `(x, y, z) ∈ A ^ 3`
with `ε < 1 / 6`, then there exists an affine map `Φ : G₁ →ᵃ[ZMod p] G₂` agreeing with `ϕ` on at
least `(1 - 3 * ε) * |G₁|` elements of `A`. -/
theorem exists_card_eq_of_near_additive_quadruple
    {A : Finset G₁} {ϕ : G₁ → G₂} {ε : ℝ} (hε : ε < 1 / 6)
    (hϕ : (1 - ε) * (Fintype.card G₁ : ℝ) ^ 3 ≤
      (((A ×ˢ (A ×ˢ A)).filter fun t ↦
        t.1 + t.2.1 - t.2.2 ∈ A ∧ ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ (t.1 + t.2.1 - t.2.2)).card :
          ℝ)) :
    ∃ Φ : G₁ →ᵃ[ZMod p] G₂,
      (1 - 3 * ε) * (Fintype.card G₁ : ℝ) ≤
        ((A.filter fun x ↦ Φ x = ϕ x).card : ℝ) := by
  obtain ⟨g, c, hgc⟩ := AddMonoidHom.exists_affine_card_eq_of_near_additive_quadruple hε hϕ
  exact ⟨⟨fun x ↦ g x + c, g.toZModLinearMap p, fun x v ↦ by
    simp only [vadd_eq_add, AddMonoidHom.coe_toZModLinearMap, map_add, add_assoc]⟩, hgc⟩

/-- Subtype-domain version of `AffineMap.exists_card_eq_of_near_additive_quadruple` for a map
`ϕ : A → G₂` between `ZMod p`-modules. -/
theorem exists_card_eq_of_near_additive_quadruple_subtype
    {A : Finset G₁} {ϕ : A → G₂} {ε : ℝ} (hε : ε < 1 / 6)
    (hϕ : (1 - ε) * (Fintype.card G₁ : ℝ) ^ 3 ≤
      (((A.attach ×ˢ (A.attach ×ˢ A.attach)).filter fun t ↦
        if h : (t.1 : G₁) + t.2.1 - t.2.2 ∈ A then
          ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ ⟨(t.1 : G₁) + t.2.1 - t.2.2, h⟩
        else False).card : ℝ)) :
    ∃ Φ : G₁ →ᵃ[ZMod p] G₂,
      (1 - 3 * ε) * (Fintype.card G₁ : ℝ) ≤
        ((A.attach.filter fun x ↦ Φ x.1 = ϕ x).card : ℝ) := by
  obtain ⟨g, c, hgc⟩ := AddMonoidHom.exists_affine_card_eq_of_near_additive_quadruple_subtype hε hϕ
  exact ⟨⟨fun x ↦ g x + c, g.toZModLinearMap p, fun x v ↦ by
    simp only [vadd_eq_add, AddMonoidHom.coe_toZModLinearMap, map_add, add_assoc]⟩, hgc⟩

/-- Fourth-root-loss form of near-homomorphism stability for `ZMod p`-modules (generalizing the
`ε < 10 ^ (-5)` threshold of Gowers--Milićević to all `ε < 1 / 6`): if `ϕ : G₁ → G₂` satisfies
`x + y - z ∈ A` and `ϕ x + ϕ y = ϕ z + ϕ (x + y - z)` for at least `(1 - ε) * |G₁| ^ 3` triples
`(x, y, z) ∈ A ^ 3`, then there exists `Φ : G₁ →ᵃ[ZMod p] G₂` agreeing with `ϕ` on at least
`(1 - 5 * ε ^ (1 / 4)) * |G₁|` elements of `A`. -/
theorem exists_card_eq_of_near_additive_quadruple_rpow
    {A : Finset G₁} {ϕ : G₁ → G₂} {ε : ℝ} (hε : ε < 1 / 6)
    (hϕ : (1 - ε) * (Fintype.card G₁ : ℝ) ^ 3 ≤
      (((A ×ˢ (A ×ˢ A)).filter fun t ↦
        t.1 + t.2.1 - t.2.2 ∈ A ∧ ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ (t.1 + t.2.1 - t.2.2)).card :
          ℝ)) :
    ∃ Φ : G₁ →ᵃ[ZMod p] G₂,
      (1 - 5 * ε ^ ((1 : ℝ) / 4)) * (Fintype.card G₁ : ℝ) ≤
        ((A.filter fun x ↦ Φ x = ϕ x).card : ℝ) := by
  have h0 : 0 ≤ ε := nonneg_of_card_quadruple_ge hϕ
  obtain ⟨Φ, hΦ⟩ := exists_card_eq_of_near_additive_quadruple p hε hϕ
  refine ⟨Φ, le_trans ?_ hΦ⟩
  have hbound := three_mul_le_five_mul_rpow_quarter h0 (by linarith)
  have hN_nn : (0 : ℝ) ≤ (Fintype.card G₁ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Subtype-domain fourth-root-loss stability theorem for a map `ϕ : A → G₂` between
`ZMod p`-modules. -/
theorem exists_card_eq_of_near_additive_quadruple_rpow_subtype
    {A : Finset G₁} {ϕ : A → G₂} {ε : ℝ} (hε : ε < 1 / 6)
    (hϕ : (1 - ε) * (Fintype.card G₁ : ℝ) ^ 3 ≤
      (((A.attach ×ˢ (A.attach ×ˢ A.attach)).filter fun t ↦
        if h : (t.1 : G₁) + t.2.1 - t.2.2 ∈ A then
          ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ ⟨(t.1 : G₁) + t.2.1 - t.2.2, h⟩
        else False).card : ℝ)) :
    ∃ Φ : G₁ →ᵃ[ZMod p] G₂,
      (1 - 5 * ε ^ ((1 : ℝ) / 4)) * (Fintype.card G₁ : ℝ) ≤
        ((A.attach.filter fun x ↦ Φ x.1 = ϕ x).card : ℝ) := by
  have h0 : 0 ≤ ε := by
    have hN_pos : (0 : ℝ) < (Fintype.card G₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hnat : ((A.attach ×ˢ (A.attach ×ˢ A.attach)).filter fun t ↦
        if h : (t.1 : G₁) + t.2.1 - t.2.2 ∈ A then
          ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ ⟨(t.1 : G₁) + t.2.1 - t.2.2, h⟩
        else False).card ≤ Fintype.card G₁ ^ 3 := by
      have hA := Finset.card_le_univ A
      calc _ ≤ (A.attach ×ˢ (A.attach ×ˢ A.attach)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = A.card * (A.card * A.card) := by
            rw [Finset.card_product, Finset.card_product, Finset.card_attach]
        _ ≤ Fintype.card G₁ * (Fintype.card G₁ * Fintype.card G₁) :=
            Nat.mul_le_mul hA (Nat.mul_le_mul hA hA)
        _ = Fintype.card G₁ ^ 3 := by ring
    have hle : (((A.attach ×ˢ (A.attach ×ˢ A.attach)).filter fun t ↦
        if h : (t.1 : G₁) + t.2.1 - t.2.2 ∈ A then
          ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ ⟨(t.1 : G₁) + t.2.1 - t.2.2, h⟩
        else False).card : ℝ) ≤ (Fintype.card G₁ : ℝ) ^ 3 := by exact_mod_cast hnat
    nlinarith [pow_pos hN_pos 3]
  obtain ⟨Φ, hΦ⟩ := exists_card_eq_of_near_additive_quadruple_subtype p hε hϕ
  refine ⟨Φ, le_trans ?_ hΦ⟩
  have hbound := three_mul_le_five_mul_rpow_quarter h0 (by linarith)
  have hN_nn : (0 : ℝ) ≤ (Fintype.card G₁ : ℝ) := Nat.cast_nonneg _
  nlinarith

end ZModModule

private lemma natCard_quadruple_eq_filter_card {G₁ G₂ : Type*} [AddCommGroup G₁] [Finite G₁]
    [DecidableEq G₁] [AddCommGroup G₂] [DecidableEq G₂]
    (A : Set G₁) (Af : Finset G₁) (hAf : ∀ x, x ∈ Af ↔ x ∈ A)
    (ϕ : A → G₂) (ϕ' : G₁ → G₂) (hϕ' : ∀ x : A, ϕ' x.1 = ϕ x) :
    Nat.card {t : A × A × A //
      ∃ h : (t.1 : G₁) + t.2.1 - t.2.2 ∈ A,
        ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ ⟨(t.1 : G₁) + t.2.1 - t.2.2, h⟩} =
    ((Af ×ˢ (Af ×ˢ Af)).filter fun t ↦
      t.1 + t.2.1 - t.2.2 ∈ Af ∧ ϕ' t.1 + ϕ' t.2.1 = ϕ' t.2.2 + ϕ' (t.1 + t.2.1 - t.2.2)).card := by
  classical
  have := Fintype.ofFinite G₁
  have : Fintype A := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    ⟨fun t ↦ ⟨((t.1.1 : G₁), (t.1.2.1 : G₁), (t.1.2.2 : G₁)), ?_⟩,
     fun t ↦ ⟨(⟨t.1.1, (hAf _).mp (Finset.mem_product.mp (Finset.mem_filter.mp t.2).1).1⟩,
       ⟨t.1.2.1, (hAf _).mp
         (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp t.2).1).2).1⟩,
       ⟨t.1.2.2, (hAf _).mp
         (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp t.2).1).2).2⟩), ?_⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rcases t.2 with ⟨hmem, heq⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(hAf _).mpr t.1.1.2,
        Finset.mem_product.mpr ⟨(hAf _).mpr t.1.2.1.2, (hAf _).mpr t.1.2.2.2⟩⟩,
        (hAf _).mpr hmem, ?_⟩
    rw [hϕ' t.1.1, hϕ' t.1.2.1, hϕ' t.1.2.2, hϕ' ⟨_, hmem⟩]
    exact heq
  · have ht := Finset.mem_filter.mp t.2
    have h1 := (hAf _).mp (Finset.mem_product.mp ht.1).1
    have h2 := (hAf _).mp (Finset.mem_product.mp (Finset.mem_product.mp ht.1).2).1
    have h3 := (hAf _).mp (Finset.mem_product.mp (Finset.mem_product.mp ht.1).2).2
    have hmem := (hAf _).mp ht.2.1
    refine ⟨hmem, ?_⟩
    rw [← hϕ' ⟨t.1.1, h1⟩, ← hϕ' ⟨t.1.2.1, h2⟩, ← hϕ' ⟨t.1.2.2, h3⟩, ← hϕ' ⟨_, hmem⟩]
    exact ht.2.2

private lemma natCard_agree_eq_filter_card {G₁ G₂ : Type*} [Finite G₁] [DecidableEq G₂]
    (A : Set G₁) (Af : Finset G₁) (hAf : ∀ x, x ∈ Af ↔ x ∈ A)
    (ϕ : A → G₂) (ϕ' : G₁ → G₂) (hϕ' : ∀ x : A, ϕ' x.1 = ϕ x) (g : G₁ → G₂) :
    Nat.card {x : A // g x.1 = ϕ x} = (Af.filter fun x ↦ g x = ϕ' x).card := by
  classical
  have := Fintype.ofFinite G₁
  have : Fintype A := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    ⟨fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨(hAf _).mpr x.1.2, by rw [hϕ' x.1]; exact x.2⟩⟩,
     fun x ↦ ⟨⟨x.1, (hAf _).mp (Finset.mem_filter.mp x.2).1⟩, by
        have hx := Finset.mem_filter.mp x.2
        rw [← hϕ' ⟨x.1, (hAf _).mp hx.1⟩]; exact hx.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

section SetNatCard

variable (p : ℕ) {G₁ G₂ : Type*} [AddCommGroup G₁] [Module (ZMod p) G₁] [Finite G₁]
  [AddCommGroup G₂] [Module (ZMod p) G₂]

/-- Set and `Nat.card` form of `AffineMap.exists_card_eq_of_near_additive_quadruple` for a map
`ϕ : A → G₂` on a subset `A : Set G₁` of a finite `ZMod p`-module, requiring no decidable equality
instances. -/
theorem exists_natCard_eq_of_near_additive_quadruple
    {A : Set G₁} {ϕ : A → G₂} {ε : ℝ} (hε : ε < 1 / 6)
    (hϕ : (1 - ε) * (Nat.card G₁ : ℝ) ^ 3 ≤
      (Nat.card {t : A × A × A //
        ∃ h : (t.1 : G₁) + t.2.1 - t.2.2 ∈ A,
          ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ ⟨(t.1 : G₁) + t.2.1 - t.2.2, h⟩} : ℝ)) :
    ∃ Φ : G₁ →ᵃ[ZMod p] G₂,
      (1 - 3 * ε) * (Nat.card G₁ : ℝ) ≤ (Nat.card {x : A // Φ x.1 = ϕ x} : ℝ) := by
  classical
  have := Fintype.ofFinite G₁
  let Af : Finset G₁ := Finset.univ.filter (· ∈ A)
  have hAf : ∀ x, x ∈ Af ↔ x ∈ A := fun x ↦ by simp [Af]
  let ϕ' : G₁ → G₂ := fun x ↦ if hx : x ∈ A then ϕ ⟨x, hx⟩ else 0
  have hϕ' : ∀ x : A, ϕ' x.1 = ϕ x := fun x ↦ by simp [ϕ', x.2]
  have hq := natCard_quadruple_eq_filter_card A Af hAf ϕ ϕ' hϕ'
  have hfin : (1 - ε) * (Fintype.card G₁ : ℝ) ^ 3 ≤
      (((Af ×ˢ (Af ×ˢ Af)).filter fun t ↦
        t.1 + t.2.1 - t.2.2 ∈ Af ∧ ϕ' t.1 + ϕ' t.2.1 = ϕ' t.2.2 + ϕ' (t.1 + t.2.1 - t.2.2)).card :
          ℝ) := by
    rw [← Nat.card_eq_fintype_card, ← hq]
    exact hϕ
  obtain ⟨Φ, hΦ⟩ := exists_card_eq_of_near_additive_quadruple p hε hfin
  refine ⟨Φ, ?_⟩
  rw [Nat.card_eq_fintype_card, natCard_agree_eq_filter_card A Af hAf ϕ ϕ' hϕ' Φ]
  exact hΦ

/-- Set and `Nat.card` fourth-root-loss stability theorem for a map `ϕ : A → G₂` on a subset
`A : Set G₁` of a finite `ZMod p`-module, requiring no decidable equality instances. -/
theorem exists_natCard_eq_of_near_additive_quadruple_rpow
    {A : Set G₁} {ϕ : A → G₂} {ε : ℝ} (hε : ε < 1 / 6)
    (hϕ : (1 - ε) * (Nat.card G₁ : ℝ) ^ 3 ≤
      (Nat.card {t : A × A × A //
        ∃ h : (t.1 : G₁) + t.2.1 - t.2.2 ∈ A,
          ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ ⟨(t.1 : G₁) + t.2.1 - t.2.2, h⟩} : ℝ)) :
    ∃ Φ : G₁ →ᵃ[ZMod p] G₂,
      (1 - 5 * ε ^ ((1 : ℝ) / 4)) * (Nat.card G₁ : ℝ) ≤ (Nat.card {x : A // Φ x.1 = ϕ x} : ℝ) := by
  classical
  have := Fintype.ofFinite G₁
  let Af : Finset G₁ := Finset.univ.filter (· ∈ A)
  have hAf : ∀ x, x ∈ Af ↔ x ∈ A := fun x ↦ by simp [Af]
  let ϕ' : G₁ → G₂ := fun x ↦ if hx : x ∈ A then ϕ ⟨x, hx⟩ else 0
  have hϕ' : ∀ x : A, ϕ' x.1 = ϕ x := fun x ↦ by simp [ϕ', x.2]
  have hq := natCard_quadruple_eq_filter_card A Af hAf ϕ ϕ' hϕ'
  have hfin : (1 - ε) * (Fintype.card G₁ : ℝ) ^ 3 ≤
      (((Af ×ˢ (Af ×ˢ Af)).filter fun t ↦
        t.1 + t.2.1 - t.2.2 ∈ Af ∧ ϕ' t.1 + ϕ' t.2.1 = ϕ' t.2.2 + ϕ' (t.1 + t.2.1 - t.2.2)).card :
          ℝ) := by
    rw [← Nat.card_eq_fintype_card, ← hq]
    exact hϕ
  obtain ⟨Φ, hΦ⟩ := exists_card_eq_of_near_additive_quadruple_rpow p hε hfin
  refine ⟨Φ, ?_⟩
  rw [Nat.card_eq_fintype_card, natCard_agree_eq_filter_card A Af hAf ϕ ϕ' hϕ' Φ]
  exact hΦ

end SetNatCard

end AffineMap

/-! ### Non-vacuity and sharpness witnesses on `ZMod 3` -/

namespace AddMonoidHom

/-- Positive non-vacuity witness on the nontrivial group `ZMod 3`: the doubling map `x ↦ 2 * x`
satisfies the near-additivity hypothesis with `ε = 0 < 1 / 6` and agrees with a nontrivial
homomorphism on all `3` elements. -/
theorem exists_near_add_zmod_three_witness :
    ∃ (B : Finset (ZMod 3)) (f : ZMod 3 → ZMod 3) (ε : ℝ),
      ε < 1 / 6 ∧
      (1 - ε) * (Fintype.card (ZMod 3) : ℝ) ^ 2 ≤
        (((B ×ˢ B).filter fun p ↦ p.1 + p.2 ∈ B ∧ f p.1 + f p.2 = f (p.1 + p.2)).card : ℝ) ∧
      ∃ g : ZMod 3 →+ ZMod 3, g ≠ 0 ∧
        (1 - 3 * ε) * (Fintype.card (ZMod 3) : ℝ) ≤
          ((B.filter fun u ↦ g u = f u).card : ℝ) := by
  let f : ZMod 3 → ZMod 3 := fun x ↦ 2 * x
  have hcard : (((Finset.univ : Finset (ZMod 3)) ×ˢ Finset.univ).filter fun p ↦
      p.1 + p.2 ∈ (Finset.univ : Finset (ZMod 3)) ∧ f p.1 + f p.2 = f (p.1 + p.2)).card = 9 := by
    decide
  have hf : (1 - (0 : ℝ)) * (Fintype.card (ZMod 3) : ℝ) ^ 2 ≤
      ((((Finset.univ : Finset (ZMod 3)) ×ˢ Finset.univ).filter fun p ↦
        p.1 + p.2 ∈ (Finset.univ : Finset (ZMod 3)) ∧ f p.1 + f p.2 = f (p.1 + p.2)).card : ℝ) := by
    rw [hcard, ZMod.card]; norm_num
  obtain ⟨g, hg⟩ := exists_card_eq_of_near_add (ε := 0) (by norm_num) hf
  refine ⟨Finset.univ, f, 0, by norm_num, hf, g, ?_, hg⟩
  intro hg0
  have hzero : ((Finset.univ : Finset (ZMod 3)).filter fun u ↦ g u = f u).card = 1 := by
    rw [hg0]; decide
  rw [hzero, ZMod.card] at hg; norm_num at hg

/-- Exact sharpness witness on `ZMod 3 → ZMod 2`: the indicator `f x = if x = 0 then 0 else 1`
respects `7 = (1 - 2 / 9) * 3 ^ 2` additive pairs (with `ε = 2 / 9` just above `1 / 6`), yet every
homomorphism `g : ZMod 3 →+ ZMod 2` vanishes identically and agrees with `f` on exactly
`1 = (1 - 3 * (2 / 9)) * 3` element, showing that the factor `3` in `1 - 3 * ε` cannot be improved
to any smaller constant once `ε > 1 / 6`. -/
theorem exists_near_add_tight_zmod_three_zmod_two :
    ∃ (B : Finset (ZMod 3)) (f : ZMod 3 → ZMod 2),
      (((B ×ˢ B).filter fun p ↦ p.1 + p.2 ∈ B ∧ f p.1 + f p.2 = f (p.1 + p.2)).card : ℝ) =
        (1 - (2 / 9 : ℝ)) * (Fintype.card (ZMod 3) : ℝ) ^ 2 ∧
      ∀ g : ZMod 3 →+ ZMod 2,
        ((B.filter fun u ↦ g u = f u).card : ℝ) =
          (1 - 3 * (2 / 9 : ℝ)) * (Fintype.card (ZMod 3) : ℝ) := by
  let f : ZMod 3 → ZMod 2 := fun x ↦ if x = 0 then 0 else 1
  refine ⟨Finset.univ, f, ?_, ?_⟩
  · have hcard : (((Finset.univ : Finset (ZMod 3)) ×ˢ Finset.univ).filter fun p ↦
        p.1 + p.2 ∈ (Finset.univ : Finset (ZMod 3)) ∧ f p.1 + f p.2 = f (p.1 + p.2)).card = 7 := by
      decide
    rw [hcard, ZMod.card]; norm_num
  · intro g
    have hg0 : g = 0 := by
      ext x
      have h3 : g x + g x + g x = 0 := by
        rw [← map_add, ← map_add, show x + x + x = 0 by fin_cases x <;> decide, map_zero]
      have h2 : g x + g x = 0 := by generalize g x = v; fin_cases v <;> decide
      rwa [h2, zero_add] at h3
    have hcard : ((Finset.univ : Finset (ZMod 3)).filter fun u ↦ g u = f u).card = 1 := by
      rw [hg0]; decide
    rw [hcard, ZMod.card]; norm_num

end AddMonoidHom

namespace AffineMap

/-- Positive non-vacuity witness on `ZMod 3`: `ϕ x = 2 * x + 1` satisfies the additive-quadruple
hypothesis with `ε = 0 < 1 / 6` and agrees everywhere with a nontrivial affine map having nonzero
linear part and nonzero constant term. -/
theorem exists_near_additive_quadruple_zmod_three_witness :
    ∃ (A : Finset (ZMod 3)) (ϕ : ZMod 3 → ZMod 3) (ε : ℝ),
      ε < 1 / 6 ∧
      (1 - ε) * (Fintype.card (ZMod 3) : ℝ) ^ 3 ≤
        (((A ×ˢ (A ×ˢ A)).filter fun t ↦
          t.1 + t.2.1 - t.2.2 ∈ A ∧ ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ (t.1 + t.2.1 - t.2.2)).card :
            ℝ) ∧
      ∃ Φ : ZMod 3 →ᵃ[ZMod 3] ZMod 3, Φ.linear ≠ 0 ∧ Φ 0 ≠ 0 ∧
        (1 - 3 * ε) * (Fintype.card (ZMod 3) : ℝ) ≤
          ((A.filter fun x ↦ Φ x = ϕ x).card : ℝ) := by
  let ϕ : ZMod 3 → ZMod 3 := fun x ↦ 2 * x + 1
  have hcard : (((Finset.univ : Finset (ZMod 3)) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t ↦
      t.1 + t.2.1 - t.2.2 ∈ (Finset.univ : Finset (ZMod 3)) ∧
        ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ (t.1 + t.2.1 - t.2.2)).card = 27 := by decide
  have hϕ : (1 - (0 : ℝ)) * (Fintype.card (ZMod 3) : ℝ) ^ 3 ≤
      ((((Finset.univ : Finset (ZMod 3)) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t ↦
        t.1 + t.2.1 - t.2.2 ∈ (Finset.univ : Finset (ZMod 3)) ∧
          ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ (t.1 + t.2.1 - t.2.2)).card : ℝ) := by
    rw [hcard, ZMod.card]; norm_num
  obtain ⟨Φ, hΦ⟩ := exists_card_eq_of_near_additive_quadruple 3 (ε := 0) (by norm_num) hϕ
  have hall : ∀ x : ZMod 3, Φ x = ϕ x := by
    have hle := Finset.card_le_univ (Finset.univ.filter fun x : ZMod 3 ↦ Φ x = ϕ x)
    have hge : 3 ≤ ((Finset.univ : Finset (ZMod 3)).filter fun x ↦ Φ x = ϕ x).card := by
      rw [ZMod.card] at hΦ; norm_num at hΦ; exact hΦ
    rw [ZMod.card] at hle
    have heq : (Finset.univ.filter fun x : ZMod 3 ↦ Φ x = ϕ x) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
    intro x
    have hx : x ∈ Finset.univ.filter (fun x : ZMod 3 ↦ Φ x = ϕ x) := by
      rw [heq]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  refine ⟨Finset.univ, ϕ, 0, by norm_num, hϕ, Φ, ?_, ?_, hΦ⟩
  · intro hlin
    have h01 : Φ 1 - Φ 0 = 0 := by
      have h := Φ.linear_apply_vsub (1 : ZMod 3) 0
      rw [hlin] at h; simpa [vsub_eq_sub] using h.symm
    rw [hall 1, hall 0] at h01; revert h01; decide
  · rw [hall 0]; decide

/-- Negative non-tautology witness on `ZMod 3`: the quadratic map `ϕ x = x ^ 2` preserves only `15`
of the `27` additive quadruples (failing the `ε < 1 / 6` density hypothesis) and disagrees with
every affine map `Φ : ZMod 3 →ᵃ[ZMod 3] ZMod 3` on at least one point, violating the
`(1 - 3 * ε) * 3` conclusion for `ε = 1 / 12`. -/
theorem exists_not_near_affine_zmod_three :
    ∃ (A : Finset (ZMod 3)) (ϕ : ZMod 3 → ZMod 3),
      (((A ×ˢ (A ×ˢ A)).filter fun t ↦
        t.1 + t.2.1 - t.2.2 ∈ A ∧ ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ (t.1 + t.2.1 - t.2.2)).card :
          ℝ) < (1 - (1 / 6 : ℝ)) * (Fintype.card (ZMod 3) : ℝ) ^ 3 ∧
      ∀ Φ : ZMod 3 →ᵃ[ZMod 3] ZMod 3,
        ((A.filter fun x ↦ Φ x = ϕ x).card : ℝ) <
          (1 - 3 * (1 / 12 : ℝ)) * (Fintype.card (ZMod 3) : ℝ) := by
  let ϕ : ZMod 3 → ZMod 3 := fun x ↦ x ^ 2
  refine ⟨Finset.univ, ϕ, ?_, ?_⟩
  · have hcard : (((Finset.univ : Finset (ZMod 3)) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t ↦
        t.1 + t.2.1 - t.2.2 ∈ (Finset.univ : Finset (ZMod 3)) ∧
          ϕ t.1 + ϕ t.2.1 = ϕ t.2.2 + ϕ (t.1 + t.2.1 - t.2.2)).card = 15 := by decide
    rw [hcard, ZMod.card]; norm_num
  · intro Φ
    have hnotall : ¬ (∀ x : ZMod 3, Φ x = ϕ x) := by
      intro hall
      have h1 : Φ (1 + 0) = Φ.linear 1 + Φ 0 := by
        simpa [vadd_eq_add] using Φ.map_vadd (0 : ZMod 3) 1
      have h2 : Φ (1 + 1) = Φ.linear 1 + Φ 1 := by
        simpa [vadd_eq_add] using Φ.map_vadd (1 : ZMod 3) 1
      have h1' : Φ.linear 1 = Φ 1 - Φ 0 := by rw [add_zero] at h1; exact eq_sub_of_add_eq h1.symm
      have h2' : Φ 2 = Φ.linear 1 + Φ 1 := by simpa [show (1 : ZMod 3) + 1 = 2 by decide] using h2
      have hsub : Φ 2 - Φ 1 = Φ 1 - Φ 0 := by rw [h2', h1']; abel
      rw [hall 2, hall 1, hall 0] at hsub; revert hsub; decide
    have hlt : ((Finset.univ : Finset (ZMod 3)).filter fun x ↦ Φ x = ϕ x).card < 3 := by
      by_contra hge; push Not at hge
      have hle := Finset.card_le_univ (Finset.univ.filter fun x : ZMod 3 ↦ Φ x = ϕ x)
      rw [ZMod.card] at hle
      have heq : (Finset.univ.filter fun x : ZMod 3 ↦ Φ x = ϕ x) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
      refine hnotall fun x ↦ ?_
      have hx : x ∈ Finset.univ.filter (fun x : ZMod 3 ↦ Φ x = ϕ x) := by
        rw [heq]; exact Finset.mem_univ x
      exact (Finset.mem_filter.mp hx).2
    have hle2 : (((Finset.univ : Finset (ZMod 3)).filter fun x ↦ Φ x = ϕ x).card : ℝ) ≤ 2 := by
      have hnat : ((Finset.univ : Finset (ZMod 3)).filter fun x ↦ Φ x = ϕ x).card ≤ 2 := by omega
      exact_mod_cast hnat
    rw [ZMod.card]; linarith

end AffineMap
