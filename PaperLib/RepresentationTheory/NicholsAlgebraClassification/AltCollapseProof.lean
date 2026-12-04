/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RackModule
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.RepresentationTheory.NicholsAlgebraClassification.AltDiagonalCollapse
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.AltOddCollapse
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.TypeDModels
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Master Proof of `NicholsAlgebra.alternating_simple_yd_nichols_collapse`

Assembles the pure-proof under standard Lean axioms of the Andruskiewitsch–Fantino–Graña–Vendramin
collapse theorem
for every non-identity element `σ ∈ alternatingGroup (Fin n)` (`n ≥ 5`):

* Even order with `4 ∣ orderOf σ`: embeds one or two even cycles and dispatches to the five
  Invertible Type-D models in `TypeDModels`.
* Even order with `¬ 4 ∣ orderOf σ` and an even cycle of length `2m ≠ 2` (`m ≥ 3` odd):
  dispatches to the Invertible Type-D `(2m, 2l)` model (`not_finite_inducedYD_of_cycles_2m_odd_2l`).
* Even order with all even cycles of length `2`: constructs an `A_n`-supported Klein-4 triple
  and dispatches to `not_finite_inducedYD_of_klein4_triple`.
* Odd order: splits into real (`not_finite_inducedYDModule_of_odd_orderOf_real`) and non-real
  (`not_finite_inducedYD_of_odd_nonreal_alternating`).
-/

namespace NicholsAlgebra

open Equiv

section Helpers

universe u w

private lemma finRotate_val_of_lt' {N : ℕ} (j : Fin N) (hj : j.1 + 1 < N) :
    (finRotate N j).1 = j.1 + 1 := by
  have h1 : ∀ (m : ℕ) (hm : m + 1 = N) (x : Fin N), x.1 < m →
      (finRotate N x).1 = x.1 + 1 := by
    intro m hm x hx; subst hm
    have hnl : x ≠ Fin.last m := fun heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    exact coe_finRotate_of_ne_last hnl
  exact h1 (N - 1) (by omega) j (by omega)

private lemma finRotate_val_last' {N : ℕ} (hN : 1 ≤ N) (j : Fin N) (hj : j.1 + 1 = N) :
    (finRotate N j).1 = 0 := by
  have h1 : ∀ (m : ℕ) (hm : m + 1 = N) (x : Fin N), x.1 = m → (finRotate N x).1 = 0 := by
    intro m hm x hx; subst hm
    have : x = Fin.last m := Fin.ext hx
    rw [this, finRotate_last]; rfl
  exact h1 (N - 1) (by omega) j (by omega)

private lemma sign_finRotate_of_even' {N : ℕ} (hN : 1 ≤ N) (he : Even N) :
    Perm.sign (finRotate N) = -1 := by
  rw [sign_finRotate]
  rcases he with ⟨m, rfl⟩
  have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
  exact hodd.neg_one_pow

private lemma viaEmbeddingHom_trans_equiv' {α β γ : Type*}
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

private lemma toFinset_noncommProd_eq_prod {α : Type*} [Monoid α] [DecidableEq α] :
    ∀ (l : List α), l.Nodup →
      (h : (l.toFinset : Set α).Pairwise Commute) →
      l.toFinset.noncommProd id h = l.prod := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp [Finset.noncommProd_empty]
  | cons a t ih =>
    intro hnd h
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simpa using hnd.1
    have hset : (a :: t).toFinset = Finset.cons a t.toFinset ha := by
      ext x; simp
    have ht : (t.toFinset : Set α).Pairwise Commute :=
      h.mono (by intro x hx; simp only [Finset.mem_coe, List.mem_toFinset] at hx ⊢; simp [hx])
    have heq : (a :: t).toFinset.noncommProd id h =
        (Finset.cons a t.toFinset ha).noncommProd id (hset ▸ h) := by
      congr 1
    rw [heq, Finset.noncommProd_cons, id_eq, ih hnd.2 ht, List.prod_cons]

private lemma list_prod_pow_eq_one_of_comm {α : Type*} [Monoid α] {k : ℕ} :
    ∀ (l : List α), l.Pairwise Commute → (∀ a ∈ l, a ^ k = 1) → l.prod ^ k = 1 := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a t ih =>
    intro hpair hpow
    rw [List.pairwise_cons] at hpair
    have hcm : Commute a t.prod := Commute.list_prod_right t a hpair.1
    rw [List.prod_cons, hcm.mul_pow, hpow a (by simp), one_mul,
      ih hpair.2 (fun x hx ↦ hpow x (List.mem_cons_of_mem _ hx))]

private lemma exists_cycle_embedding {n : ℕ} {σ c : Perm (Fin n)}
    (hc : c ∈ σ.cycleFactorsFinset) :
    ∃ (ι : Fin c.support.card ↪ Fin n) (τ : Perm (Fin n)),
      Set.range ι = (c.support : Set (Fin n)) ∧
      c = Perm.viaEmbeddingHom ι (finRotate c.support.card) ∧
      σ = Perm.viaEmbeddingHom ι (finRotate c.support.card) * τ ∧
      ∀ a : Fin c.support.card, τ (ι a) = ι a := by
  let m := c.support.card
  obtain ⟨hc_cyc, hc_eq⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
  have hm_ge2 : 2 ≤ m := hc_cyc.two_le_card_support
  have hord : orderOf c = m := hc_cyc.orderOf
  have hcm : c ^ m = 1 := by rw [← hord]; exact pow_orderOf_eq_one c
  obtain ⟨x₀, hx₀_ne, hx₀_same⟩ := id hc_cyc
  let f : Fin m → Fin n := fun i ↦ (c ^ i.1) x₀
  have hf_mem : ∀ i : Fin m, f i ∈ c.support := by
    intro i
    rw [Perm.mem_support]
    intro heq
    have hcomm : c ((c ^ i.1) x₀) = (c ^ i.1) (c x₀) := by
      change (c * c ^ i.1) x₀ = (c ^ i.1 * c) x₀
      rw [← pow_succ', ← pow_succ]
    rw [hcomm] at heq
    exact hx₀_ne ((c ^ i.1).injective heq)
  have hpow_fix : ∀ d : ℕ, (c ^ d) x₀ = x₀ → c ^ d = 1 := by
    intro d hd
    ext y : 1
    change (c ^ d) y = y
    by_cases hy : c y = y
    · clear hd; induction d with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hy]
    · obtain ⟨k, rfl⟩ := hx₀_same hy
      change (c ^ (d : ℤ) * c ^ k) x₀ = (c ^ k) x₀
      rw [zpow_mul_comm]
      change (c ^ k) ((c ^ d) x₀) = (c ^ k) x₀
      rw [hd]
  have hle : ∀ a b : Fin m, a.1 ≤ b.1 → f a = f b → a = b := by
    intro a b hab hfab
    have hsub : (c ^ (b.1 - a.1)) x₀ = x₀ := by
      apply (c ^ a.1).injective
      change (c ^ a.1 * c ^ (b.1 - a.1)) x₀ = (c ^ a.1) x₀
      rw [← pow_add, Nat.add_sub_of_le hab]
      exact hfab.symm
    have hdvd : m ∣ b.1 - a.1 := by
      have h := orderOf_dvd_of_pow_eq_one (hpow_fix _ hsub)
      rwa [hord] at h
    have hzero : b.1 - a.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)
  have hf_inj : Function.Injective f := fun a b h ↦ by
    rcases le_total a.1 b.1 with hab | hba
    · exact hle a b hab h
    · exact (hle b a hba h.symm).symm
  let ι : Fin m ↪ Fin n := ⟨f, hf_inj⟩
  have himg : Finset.univ.image ι = c.support :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i _ ↦ hf_mem i)
      (by rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin])
  have hrange : Set.range ι = (c.support : Set (Fin n)) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, ← himg, Finset.mem_image, Finset.mem_univ, true_and]
  have hstep : ∀ i : Fin m, c (ι i) = ι (finRotate m i) := by
    intro i
    change c ((c ^ i.1) x₀) = (c ^ (finRotate m i).1) x₀
    by_cases hlt : i.1 + 1 < m
    · rw [finRotate_val_of_lt' i hlt, pow_succ', Perm.mul_apply]
    · have heq : i.1 + 1 = m := by omega
      rw [finRotate_val_last' (by omega) i heq, pow_zero, Perm.one_apply]
      change (c * c ^ i.1) x₀ = x₀
      rw [← pow_succ', heq, hcm, Perm.one_apply]
  have hc_via : c = Perm.viaEmbeddingHom ι (finRotate m) := by
    ext x : 1
    simp only [Perm.viaEmbeddingHom_apply]
    by_cases hx : x ∈ Set.range ι
    · rcases hx with ⟨i, rfl⟩
      rw [Perm.viaEmbedding_apply, hstep i]
    · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hx]
      rw [hrange, Finset.mem_coe, Perm.mem_support, not_not] at hx
      exact hx
  let τ : Perm (Fin n) := c⁻¹ * σ
  refine ⟨ι, τ, hrange, hc_via, ?_, ?_⟩
  · rw [← hc_via]; simp [τ]
  · intro a
    have ha_supp : ι a ∈ c.support := hf_mem a
    change c⁻¹ (σ (ι a)) = ι a
    rw [← hc_eq (ι a) ha_supp]
    exact c.symm_apply_apply (ι a)

private lemma exists_cycle_embedding_of_eq {n m : ℕ} {σ c : Perm (Fin n)}
    (hc : c ∈ σ.cycleFactorsFinset) (hm : c.support.card = m) :
    ∃ (ι : Fin m ↪ Fin n) (τ : Perm (Fin n)),
      σ = Perm.viaEmbeddingHom ι (finRotate m) * τ ∧
      ∀ a : Fin m, τ (ι a) = ι a := by
  subst hm
  obtain ⟨ι, τ, _, _, hσ, hτ⟩ := exists_cycle_embedding hc
  exact ⟨ι, τ, hσ, hτ⟩

private lemma exists_two_cycle_embedding_of_eq {n m₁ m₂ : ℕ} {σ c₁ c₂ : Perm (Fin n)}
    (hc₁ : c₁ ∈ σ.cycleFactorsFinset) (hc₂ : c₂ ∈ σ.cycleFactorsFinset) (hne : c₁ ≠ c₂)
    (hm₁ : c₁.support.card = m₁) (hm₂ : c₂.support.card = m₂) :
    ∃ (ι : Fin m₁ ⊕ Fin m₂ ↪ Fin n) (τ : Perm (Fin n)),
      σ = Perm.viaEmbeddingHom ι (Equiv.sumCongr (finRotate m₁) (finRotate m₂)) * τ ∧
      ∀ a : Fin m₁ ⊕ Fin m₂, τ (ι a) = ι a := by
  subst hm₁; subst hm₂
  obtain ⟨ι₁, _, hrange₁, hc₁_via, _, _⟩ := exists_cycle_embedding hc₁
  obtain ⟨ι₂, _, hrange₂, hc₂_via, _, _⟩ := exists_cycle_embedding hc₂
  have hdisj : c₁.Disjoint c₂ := Perm.cycleFactorsFinset_pairwise_disjoint σ hc₁ hc₂ hne
  have hdisj_range : ∀ a b, ι₁ a ≠ ι₂ b := by
    intro a b hab
    have h1 : ι₁ a ∈ c₁.support := by
      have : ι₁ a ∈ Set.range ι₁ := ⟨a, rfl⟩; rwa [hrange₁, Finset.mem_coe] at this
    have h2 : ι₁ a ∈ c₂.support := by
      have : ι₂ b ∈ Set.range ι₂ := ⟨b, rfl⟩; rw [← hab] at this
      rwa [hrange₂, Finset.mem_coe] at this
    rcases hdisj (ι₁ a) with hfix1 | hfix2
    · exact Perm.mem_support.mp h1 hfix1
    · exact Perm.mem_support.mp h2 hfix2
  have hinj : Function.Injective (Sum.elim ι₁ ι₂) := by
    rintro (a | b) (a' | b') h
    · exact congrArg Sum.inl (ι₁.injective h)
    · exact absurd h (hdisj_range a b')
    · exact absurd h.symm (hdisj_range a' b)
    · exact congrArg Sum.inr (ι₂.injective h)
  let ι : Fin c₁.support.card ⊕ Fin c₂.support.card ↪ Fin n := ⟨Sum.elim ι₁ ι₂, hinj⟩
  have hprod_via : c₁ * c₂ =
      Perm.viaEmbeddingHom ι (Equiv.sumCongr (finRotate c₁.support.card)
        (finRotate c₂.support.card)) := by
    ext x : 1
    simp only [Perm.viaEmbeddingHom_apply, Perm.mul_apply]
    by_cases hx₁ : x ∈ Set.range ι₁
    · rcases hx₁ with ⟨a, rfl⟩
      have hx_not2 : ι₁ a ∉ c₂.support := fun h2 ↦ by
        rw [← Finset.mem_coe, ← hrange₂] at h2
        rcases h2 with ⟨b, hb⟩; exact hdisj_range a b hb.symm
      have hc₂_fix : c₂ (ι₁ a) = ι₁ a := not_not.mp (mt Perm.mem_support.mpr hx_not2)
      rw [hc₂_fix]
      conv_rhs => rw [show ι₁ a = ι (Sum.inl a) from rfl]
      rw [Perm.viaEmbedding_apply, Equiv.sumCongr_apply, Sum.map_inl]
      have := congrArg (fun p : Perm (Fin n) ↦ p (ι₁ a)) hc₁_via
      change c₁ (ι₁ a) = ι₁ (finRotate c₁.support.card a)
      simpa [Perm.viaEmbeddingHom_apply, Perm.viaEmbedding_apply] using this
    · by_cases hx₂ : x ∈ Set.range ι₂
      · rcases hx₂ with ⟨b, rfl⟩
        conv_rhs => rw [show ι₂ b = ι (Sum.inr b) from rfl]
        rw [Perm.viaEmbedding_apply, Equiv.sumCongr_apply, Sum.map_inr]
        have hc₂_val : c₂ (ι₂ b) = ι₂ (finRotate c₂.support.card b) := by
          have := congrArg (fun p : Perm (Fin n) ↦ p (ι₂ b)) hc₂_via
          simpa [Perm.viaEmbeddingHom_apply, Perm.viaEmbedding_apply] using this
        have hc₂_not1 : c₂ (ι₂ b) ∉ c₁.support := fun h1 ↦ by
          rw [hc₂_val, ← Finset.mem_coe, ← hrange₁] at h1
          rcases h1 with ⟨a, ha⟩; exact hdisj_range a _ ha
        rw [not_not.mp (mt Perm.mem_support.mpr hc₂_not1), hc₂_val]; rfl
      · have hx_not : x ∉ Set.range ι := by
          rintro ⟨a | b, rfl⟩
          · exact hx₁ ⟨a, rfl⟩
          · exact hx₂ ⟨b, rfl⟩
        rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hx_not]
        rw [hrange₁, Finset.mem_coe, Perm.mem_support, not_not] at hx₁
        rw [hrange₂, Finset.mem_coe, Perm.mem_support, not_not] at hx₂
        rw [hx₂, hx₁]
  let τ : Perm (Fin n) := (c₁ * c₂)⁻¹ * σ
  refine ⟨ι, τ, ?_, ?_⟩
  · rw [← hprod_via]; exact (mul_inv_cancel_left (c₁ * c₂) σ).symm
  · intro a
    have hσ_eq : σ (ι a) = (c₁ * c₂) (ι a) := by
      rcases a with i | j
      · have hi : ι₁ i ∈ c₁.support := by
          have : ι₁ i ∈ Set.range ι₁ := ⟨i, rfl⟩; rwa [hrange₁, Finset.mem_coe] at this
        have hi2 : ι₁ i ∉ c₂.support := fun h2 ↦ by
          rw [← Finset.mem_coe, ← hrange₂] at h2
          rcases h2 with ⟨b, hb⟩; exact hdisj_range i b hb.symm
        change σ (ι₁ i) = c₁ (c₂ (ι₁ i))
        rw [not_not.mp (mt Perm.mem_support.mpr hi2),
          (Perm.mem_cycleFactorsFinset_iff.mp hc₁).2 _ hi]
      · have hj : ι₂ j ∈ c₂.support := by
          have : ι₂ j ∈ Set.range ι₂ := ⟨j, rfl⟩; rwa [hrange₂, Finset.mem_coe] at this
        have hc₂_mem : c₂ (ι₂ j) ∈ c₂.support := Perm.apply_mem_support.mpr hj
        have hc₂_not1 : c₂ (ι₂ j) ∉ c₁.support := fun h1 ↦ by
          rcases hdisj (c₂ (ι₂ j)) with hf1 | hf2
          · exact Perm.mem_support.mp h1 hf1
          · exact Perm.mem_support.mp hc₂_mem hf2
        change σ (ι₂ j) = c₁ (c₂ (ι₂ j))
        rw [not_not.mp (mt Perm.mem_support.mpr hc₂_not1),
          (Perm.mem_cycleFactorsFinset_iff.mp hc₂).2 _ hj]
    change (c₁ * c₂)⁻¹ (σ (ι a)) = ι a
    rw [hσ_eq]
    exact (c₁ * c₂).symm_apply_apply (ι a)

/-! ### Invertible Type-D Model 6: `(2m, 2l)`-cycles with `m ≥ 3` odd, `l ≥ 1` -/

private def flipShift {m : ℕ} (a b : ZMod m) : Perm (ZMod m × Bool) where
  toFun p := if p.2 then (p.1 + b, false) else (p.1 + a, true)
  invFun p := if p.2 then (p.1 - a, false) else (p.1 - b, true)
  left_inv p := by rcases p with ⟨i, f⟩; cases f <;> simp
  right_inv p := by rcases p with ⟨i, f⟩; cases f <;> simp

private lemma conjAct_flipShift {m : ℕ} (c d a b : ZMod m) :
    conjAct (flipShift c d) (flipShift a b) = flipShift (b + c - d) (a + d - c) := by
  ext ⟨i, f⟩ : 1
  change flipShift c d (flipShift a b ((flipShift c d).symm (i, f))) = _
  cases f <;> simp [flipShift] <;> ring

private lemma sign_flipShift_zero {m : ℕ} [NeZero m] (hm : Odd m) :
    Perm.sign (flipShift (0 : ZMod m) 0) = -1 := by
  let f : ZMod m → Perm (ZMod m × Bool) := fun i ↦ Equiv.swap (i, false) (i, true)
  have hdisj : ∀ i j : ZMod m, i ≠ j → Perm.Disjoint (f i) (f j) := by
    intro i j hij ⟨k, b⟩
    by_cases hki : k = i
    · right
      have hkj : k ≠ j := fun h ↦ hij (hki ▸ h)
      have hne1 : (k, b) ≠ (j, false) := fun h ↦ hkj (congrArg Prod.fst h)
      have hne2 : (k, b) ≠ (j, true) := fun h ↦ hkj (congrArg Prod.fst h)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    · left
      have hne1 : (k, b) ≠ (i, false) := fun h ↦ hki (congrArg Prod.fst h)
      have hne2 : (k, b) ≠ (i, true) := fun h ↦ hki (congrArg Prod.fst h)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hcomm :
      ((Finset.univ : Finset (ZMod m)) : Set (ZMod m)).Pairwise (Function.onFun Commute f) :=
    fun i _ j _ hij ↦ (hdisj i j hij).commute
  have hprod_eq : ∀ (S : Finset (ZMod m))
      (hS : (S : Set (ZMod m)).Pairwise (Function.onFun Commute f))
      (k : ZMod m) (b : Bool),
      (S.noncommProd f hS) (k, b) = if k ∈ S then (k, !b) else (k, b) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => intro hS k b; rw [Finset.noncommProd_empty]; simp
    | cons i s hi ih =>
      intro hS k b
      rw [Finset.noncommProd_cons, Perm.mul_apply, ih _ k b]
      by_cases hki : k = i
      · subst hki
        simp only [hi, ↓reduceIte, Finset.mem_cons, true_or]
        cases b <;> simp [f]
      · simp only [Finset.mem_cons, hki, false_or]
        split_ifs with hks
        · have hne1 : (k, !b) ≠ (i, false) := fun h ↦ hki (congrArg Prod.fst h)
          have hne2 : (k, !b) ≠ (i, true) := fun h ↦ hki (congrArg Prod.fst h)
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · have hne1 : (k, b) ≠ (i, false) := fun h ↦ hki (congrArg Prod.fst h)
          have hne2 : (k, b) ≠ (i, true) := fun h ↦ hki (congrArg Prod.fst h)
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hfeq : flipShift (0 : ZMod m) 0 = Finset.univ.noncommProd f hcomm := by
    ext ⟨k, b⟩ : 1
    rw [hprod_eq]
    cases b <;> simp [flipShift]
  rw [hfeq, Finset.map_noncommProd Finset.univ f hcomm Perm.sign]
  rw [Finset.noncommProd_eq_prod]
  have hsign_f : ∀ i : ZMod m, Perm.sign (f i) = -1 := fun i ↦
    Perm.sign_swap (by simp)
  simp only [hsign_f, Finset.prod_const, Finset.card_univ, ZMod.card]
  exact hm.neg_one_pow

private theorem not_finite_inducedYD_of_cycles_2m_odd_2l
    {K : Type u} {W : Type w} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup W] [Module K W] [Module.Finite K W] [Nontrivial W]
    {n m l : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (hl1 : 1 ≤ l)
    (ι : Fin (2 * m) ⊕ Fin (2 * l) ↪ Fin n)
    {σ : alternatingGroup (Fin n)} {τ : Perm (Fin n)}
    (hσ_eq : (σ : Perm (Fin n)) =
      Perm.viaEmbeddingHom ι (Equiv.sumCongr (finRotate (2 * m)) (finRotate (2 * l))) * τ)
    (hτ_fix : ∀ a : Fin (2 * m) ⊕ Fin (2 * l), τ (ι a) = ι a)
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) := by
  have _ : NeZero m := ⟨by omega⟩
  let A := ZMod m × Bool
  let B := Fin (2 * l)
  let rA : Perm A := flipShift 0 1
  let sA : Perm A := flipShift 0 (-1)
  let tA : Perm A := flipShift 0 0
  let rB : Perm B := finRotate (2 * l)
  let eA : A ≃ Fin (2 * m) :=
    { toFun := fun ⟨i, f⟩ ↦ ⟨2 * i.val + if f then 1 else 0, by
        have := ZMod.val_lt i; cases f <;> simp <;> omega⟩
      invFun := fun k ↦ ((k.1 / 2 : ℕ), decide (k.1 % 2 = 1))
      left_inv := fun ⟨i, f⟩ ↦ by
        ext
        · have hdiv : (2 * i.val + if f then 1 else 0) / 2 = i.val := by
            cases f <;> simp; omega
          simp [hdiv]
        · cases f <;> simp
      right_inv := fun k ↦ by
        apply Fin.ext
        have hlt : k.1 / 2 < m := by omega
        have hv : ((k.1 / 2 : ℕ) : ZMod m).val = k.1 / 2 := ZMod.val_natCast_of_lt hlt
        change 2 * ((k.1 / 2 : ℕ) : ZMod m).val + (if decide (k.1 % 2 = 1) then 1 else 0) = k.1
        rw [hv]
        by_cases hmod : k.1 % 2 = 1 <;> simp [hmod] <;> omega }
  have heA : ∀ p : A, eA (rA p) = finRotate (2 * m) (eA p) := by
    rintro ⟨i, f⟩
    apply Fin.ext
    have hi : i.val < m := ZMod.val_lt i
    cases f
    · change 2 * (i + 0).val + 1 = (finRotate (2 * m) ⟨2 * i.val + 0, _⟩).1
      rw [add_zero, finRotate_val_of_lt' _ (by dsimp; omega)]; rfl
    · change 2 * (i + 1).val + 0 = (finRotate (2 * m) ⟨2 * i.val + 1, _⟩).1
      by_cases hlt : i.val + 1 < m
      · have hv : (i + 1).val = i.val + 1 := by
          have : i + 1 = ((i.val + 1 : ℕ) : ZMod m) := by simp
          rw [this, ZMod.val_natCast_of_lt hlt]
        rw [hv, finRotate_val_of_lt' _ (by dsimp; omega)]; dsimp; omega
      · have heq : i.val + 1 = m := by omega
        have hi1 : i + 1 = 0 := by
          have : i + 1 = ((i.val + 1 : ℕ) : ZMod m) := by simp
          rw [this, heq, ZMod.natCast_self]
        rw [hi1, ZMod.val_zero, finRotate_val_last' (by omega) _ (by dsimp; omega)]
  let e₆ : A ⊕ B ≃ Fin (2 * m) ⊕ B := Equiv.sumCongr eA (Equiv.refl B)
  let r₀ : Perm (A ⊕ B) := Equiv.sumCongr rA rB
  let s₀ : Perm (A ⊕ B) := Equiv.sumCongr sA rB⁻¹
  let t₀ : Perm (A ⊕ B) := Equiv.sumCongr tA rB
  let c₀ : Perm (A ⊕ B) := Equiv.sumCongr 1 rB
  have he₆ : ∀ a : A ⊕ B, e₆ (r₀ a) = Equiv.sumCongr (finRotate (2 * m)) rB (e₆ a) := by
    rintro (p | j)
    · simp [e₆, r₀, heA p]
    · simp [e₆, r₀]
  have hσ_eq' : (σ : Perm (Fin n)) = Perm.viaEmbeddingHom (e₆.toEmbedding.trans ι) r₀ * τ := by
    rw [hσ_eq, viaEmbeddingHom_trans_equiv' e₆ ι he₆]
  have hτ_fix' : ∀ a : A ⊕ B, τ ((e₆.toEmbedding.trans ι) a) = (e₆.toEmbedding.trans ι) a :=
    fun a ↦ hτ_fix (e₆ a)
  let R₀ : Set (Perm (A ⊕ B)) :=
    {x | ∃ a b : ZMod m, a + b = 1 ∧ x = Equiv.sumCongr (flipShift a b) rB}
  let S₀ : Set (Perm (A ⊕ B)) :=
    {y | ∃ a b : ZMod m, a + b = -1 ∧ y = Equiv.sumCongr (flipShift a b) rB⁻¹}
  have hsum_conj : ∀ (f₁ f₂ : Perm A) (g₁ g₂ : Perm B),
      conjAct (Equiv.sumCongr f₁ g₁) (Equiv.sumCongr f₂ g₂) =
        Equiv.sumCongr (conjAct f₁ f₂) (conjAct g₁ g₂) := by
    intro f₁ f₂ g₁ g₂
    ext (p | j) <;> simp [conjAct_apply]
  have hconj_rB_self : conjAct rB rB = rB := by simp
  have hconj_rB_inv : conjAct rB rB⁻¹ = rB⁻¹ := by simp [conjAct_apply]
  have hconj_rBinv_self : conjAct rB⁻¹ rB = rB := by simp [conjAct_apply]
  have hconj_rBinv_inv : conjAct rB⁻¹ rB⁻¹ = rB⁻¹ := by simp
  have hrB_conj_inv : IsConj rB⁻¹ rB :=
    Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv rB)
  have hdisj₀ : Disjoint R₀ S₀ := by
    rw [Set.disjoint_left]
    rintro x ⟨a, b, hab, hxa⟩ ⟨c, d, hcd, hxc⟩
    have heq : Equiv.sumCongr (flipShift a b) rB = Equiv.sumCongr (flipShift c d) rB⁻¹ :=
      hxa.symm.trans hxc
    have h0 : a = c := by
      simpa [flipShift] using congrArg (fun p : Perm (A ⊕ B) ↦ p (Sum.inl (0, false))) heq
    have h1 : b = d := by
      simpa [flipShift] using congrArg (fun p : Perm (A ⊕ B) ↦ p (Sum.inl (0, true))) heq
    have h1neg : (1 : ZMod m) = -1 := hab.symm.trans (by rw [h0, h1, hcd])
    have h2zero : ((2 : ℕ) : ZMod m) = 0 := by
      calc ((2 : ℕ) : ZMod m) = (1 : ZMod m) + 1 := by norm_num
        _ = (-1 : ZMod m) + 1 := congrArg (· + 1) h1neg
        _ = 0 := neg_add_cancel 1
    have hdvd2 : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2zero
    have := Nat.le_of_dvd (by omega) hdvd2
    omega
  have hR₀_conj : ∀ x ∈ R₀, IsConj x r₀ := by
    rintro x ⟨a, b, hab, rfl⟩
    let uA : Perm A :=
      { toFun := fun ⟨i, f⟩ ↦ if f then (i + a, true) else (i, false)
        invFun := fun ⟨i, f⟩ ↦ if f then (i - a, true) else (i, false)
        left_inv := fun ⟨i, f⟩ ↦ by cases f <;> simp
        right_inv := fun ⟨i, f⟩ ↦ by cases f <;> simp }
    have huA : conjAct uA rA = flipShift a b := by
      ext ⟨i, f⟩ : 1
      change uA (rA (uA.symm (i, f))) = _
      cases f
      · simp [uA, rA, flipShift]
      · apply Prod.ext
        · simp [uA, rA, flipShift]; linear_combination -hab
        · simp [uA, rA, flipShift]
    refine (isConj_iff.mpr ⟨Equiv.sumCongr uA 1, ?_⟩).symm
    change conjAct (Equiv.sumCongr uA 1) r₀ = _
    rw [show r₀ = Equiv.sumCongr rA rB from rfl, hsum_conj, huA]
    simp [conjAct_apply]
  have hS₀_conj : ∀ y ∈ S₀, IsConj y r₀ := by
    rintro y ⟨a, b, hab, rfl⟩
    let vA : Perm A :=
      { toFun := fun ⟨i, f⟩ ↦ if f then (-i + a, true) else (-i, false)
        invFun := fun ⟨i, f⟩ ↦ if f then (a - i, true) else (-i, false)
        left_inv := fun ⟨i, f⟩ ↦ by cases f <;> simp
        right_inv := fun ⟨i, f⟩ ↦ by cases f <;> simp }
    have hvA : conjAct vA rA = flipShift a b := by
      ext ⟨i, f⟩ : 1
      change vA (rA (vA.symm (i, f))) = _
      cases f
      · simp [vA, rA, flipShift]
      · apply Prod.ext
        · simp [vA, rA, flipShift]; linear_combination -hab
        · simp [vA, rA, flipShift]
    rcases isConj_iff.mp hrB_conj_inv.symm with ⟨uB, huB⟩
    refine (isConj_iff.mpr ⟨Equiv.sumCongr vA uB, ?_⟩).symm
    change conjAct (Equiv.sumCongr vA uB) r₀ = _
    rw [show r₀ = Equiv.sumCongr rA rB from rfl, hsum_conj, hvA]
    exact congrArg (Equiv.sumCongr (flipShift a b)) huB
  have hR₀_act : ∀ a ∈ R₀ ∪ S₀, ∀ x ∈ R₀, conjAct a x ∈ R₀ := by
    rintro a (⟨c, d, _, rfl⟩ | ⟨c, d, _, rfl⟩) x ⟨a', b', hab, rfl⟩
    · refine ⟨b' + c - d, a' + d - c, by linear_combination hab, ?_⟩
      rw [hsum_conj, conjAct_flipShift, hconj_rB_self]
    · refine ⟨b' + c - d, a' + d - c, by linear_combination hab, ?_⟩
      rw [hsum_conj, conjAct_flipShift, hconj_rBinv_self]
  have hS₀_act : ∀ a ∈ R₀ ∪ S₀, ∀ y ∈ S₀, conjAct a y ∈ S₀ := by
    rintro a (⟨c, d, _, rfl⟩ | ⟨c, d, _, rfl⟩) y ⟨a', b', hab, rfl⟩
    · refine ⟨b' + c - d, a' + d - c, by linear_combination hab, ?_⟩
      rw [hsum_conj, conjAct_flipShift, hconj_rB_inv]
    · refine ⟨b' + c - d, a' + d - c, by linear_combination hab, ?_⟩
      rw [hsum_conj, conjAct_flipShift, hconj_rBinv_inv]
  have hR₀_t : ∀ x ∈ R₀, conjAct t₀ x ∈ R₀ := by
    rintro x ⟨a', b', hab, rfl⟩
    refine ⟨b', a', by linear_combination hab, ?_⟩
    rw [show t₀ = Equiv.sumCongr tA rB from rfl, hsum_conj,
      show tA = flipShift 0 0 from rfl, conjAct_flipShift, hconj_rB_self]
    simp
  have hS₀_t : ∀ y ∈ S₀, conjAct t₀ y ∈ S₀ := by
    rintro y ⟨a', b', hab, rfl⟩
    refine ⟨b', a', by linear_combination hab, ?_⟩
    rw [show t₀ = Equiv.sumCongr tA rB from rfl, hsum_conj,
      show tA = flipShift 0 0 from rfl, conjAct_flipShift, hconj_rB_inv]
    simp
  have ht₀_sign : Perm.sign t₀ = 1 := by
    rw [show t₀ = Equiv.sumCongr tA rB from rfl, Perm.sign_sumCongr,
      sign_flipShift_zero hm_odd, sign_finRotate_of_even' (by omega) ⟨l, by omega⟩]
    decide
  have hsq₀ : (r₀ * s₀) ^ 2 ≠ (s₀ * r₀) ^ 2 := by
    intro heq
    have h0 := congrArg (fun p : Perm (A ⊕ B) ↦ p (Sum.inl (0, false))) heq
    simp only [sq, Perm.mul_apply, r₀, s₀, rA, sA, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.inl.injEq, flipShift, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte] at h0
    have h0' : (0 : ZMod m) + 0 + 1 + 0 + 1 = 0 + 0 + -1 + 0 + -1 := congrArg Prod.fst h0
    have h4zero : ((4 : ℕ) : ZMod m) = 0 := by
      have h4 : (4 : ZMod m) = 0 := by linear_combination h0'
      simpa [Nat.cast_ofNat] using h4
    have hdvd4 : m ∣ 4 := (ZMod.natCast_eq_zero_iff 4 m).mp h4zero
    rcases hm_odd with ⟨r, hr⟩
    have hle4 : m ≤ 4 := Nat.le_of_dvd (by omega) hdvd4
    have hm3' : m = 3 := by omega
    rw [hm3'] at hdvd4
    exact absurd hdvd4 (by decide)
  have ht₀_inv : conjAct t₀ (r₀ * s₀) = (r₀ * s₀)⁻¹ := by
    apply mul_left_cancel (a := r₀ * s₀)
    rw [mul_inv_cancel]
    have hrs : r₀ * s₀ = Equiv.sumCongr (rA * sA) (rB * rB⁻¹) := by ext (p | j) <;> rfl
    rw [hrs, show t₀ = Equiv.sumCongr tA rB from rfl, hsum_conj, mul_inv_cancel,
      show conjAct rB 1 = 1 from by simp]
    have hA : (rA * sA) * conjAct tA (rA * sA) = 1 := by
      ext ⟨i, f⟩ : 1
      change (rA * sA) (tA ((rA * sA) (tA.symm (i, f)))) = (i, f)
      cases f <;> apply Prod.ext <;> simp [Perm.mul_apply, rA, sA, tA, flipShift]
    ext (p | j) : 1
    · simp only [Perm.mul_apply, Perm.one_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq]
      exact congrArg (fun q : Perm A ↦ q p) hA
    · simp
  have hc₀_sign : Perm.sign c₀ = -1 := by
    rw [show c₀ = Equiv.sumCongr 1 rB from rfl, Perm.sign_sumCongr, map_one, one_mul]
    exact sign_finRotate_of_even' (by omega) ⟨l, by omega⟩
  have hc₀_comm : Commute c₀ r₀ := by
    ext (p | j) : 1 <;> simp [c₀, r₀]
  exact not_finite_inducedYD_of_embed_invertible_typeD (e₆.toEmbedding.trans ι) ρ
    hσ_eq' hτ_fix' hdisj₀
    ⟨0, 1, by ring, rfl⟩ ⟨0, -1, by ring, rfl⟩
    hR₀_conj hS₀_conj hR₀_act hS₀_act hR₀_t hS₀_t ht₀_sign hsq₀ ht₀_inv hc₀_sign hc₀_comm

/-! ### Klein-4 Triple Construction for Even-Order All-`2`-Cycle Elements -/

private lemma two_cycle_eq_swap {n : ℕ} {c : Perm (Fin n)}
    (hcyc : c.IsCycle) (hcard : c.support.card = 2) :
    ∃ a b : Fin n, a ≠ b ∧ c = Equiv.swap a b := by
  obtain ⟨a, ha_ne, _⟩ := id hcyc
  let b := c a
  have hab : a ≠ b := fun h ↦ ha_ne h.symm
  have hc2 : c ^ 2 = 1 := by rw [← hcard, ← hcyc.orderOf]; exact pow_orderOf_eq_one c
  have hcb : c b = a := by
    change (c * c) a = a
    rw [← sq, hc2, Perm.one_apply]
  have ha_supp : a ∈ c.support := Perm.mem_support.mpr ha_ne
  have hb_supp : b ∈ c.support := Perm.mem_support.mpr (by rw [hcb]; exact hab)
  have hsupp_eq : ({a, b} : Finset (Fin n)) = c.support :=
    Finset.eq_of_subset_of_card_le
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hab, hcard])
  refine ⟨a, b, hab, ?_⟩
  ext x : 1
  by_cases hxa : x = a
  · subst hxa; simp [b]
  · by_cases hxb : x = b
    · subst hxb; simp [hcb]
    · have hnot : x ∉ c.support := by
        rw [← hsupp_eq]; simp [hxa, hxb]
      rw [not_not.mp (mt Perm.mem_support.mpr hnot), Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma exists_klein4_for_two_cycles {n : ℕ} :
    ∀ (l : List (Perm (Fin n))),
      Even l.length →
      (∀ c ∈ l, c.IsCycle ∧ c.support.card = 2) →
      l.Pairwise Perm.Disjoint →
      ∃ (p' p'' g : Perm (Fin n)),
        Perm.sign p' = 1 ∧ Perm.sign p'' = 1 ∧ Perm.sign g = 1 ∧
        l.prod * p' = p'' ∧
        Commute l.prod p' ∧
        conjAct g l.prod = p' ∧ conjAct g p' = p'' ∧ conjAct g p'' = l.prod ∧
        (∀ x, (∀ c ∈ l, c x = x) → p' x = x ∧ p'' x = x ∧ g x = x) ∧
        (l ≠ [] → l.prod ≠ p' ∧ l.prod ≠ p'' ∧ p' ≠ p'') := by
  intro l
  induction l using List.twoStepInduction with
  | nil =>
    intro _ _ _
    refine ⟨1, 1, 1, map_one _, map_one _, map_one _, by simp, Commute.refl 1,
      by simp, by simp, by simp,
      fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun h ↦ absurd rfl h⟩
  | singleton c =>
    intro heven _ _
    simp only [List.length_singleton] at heven
    rcases heven with ⟨k, hk⟩; omega
  | cons_cons c₁ c₂ rest ih =>
    intro heven hall hpair
    have heven_r : Even rest.length := by
      simp only [List.length_cons] at heven
      rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    have hall_r : ∀ c ∈ rest, c.IsCycle ∧ c.support.card = 2 := fun c hc ↦
      hall c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
    rw [List.pairwise_cons] at hpair
    obtain ⟨hc₁_disj, hpair2⟩ := hpair
    rw [List.pairwise_cons] at hpair2
    obtain ⟨hc₂_disj, hpair_r⟩ := hpair2
    obtain ⟨r', r'', g_r, hsr', hsr'', hsgr, hr_prod, hr_comm,
      hgr0, hgr1, hgr2, hr_fix, _⟩ := ih heven_r hall_r hpair_r
    obtain ⟨a, b, hab, hc₁_eq⟩ :=
      two_cycle_eq_swap (hall c₁ (by simp)).1 (hall c₁ (by simp)).2
    obtain ⟨c, d, hcd, hc₂_eq⟩ :=
      two_cycle_eq_swap (hall c₂ (by simp)).1 (hall c₂ (by simp)).2
    have hdisj12 : c₁.Disjoint c₂ := hc₁_disj c₂ (by simp)
    have hac : a ≠ c := fun h ↦ by
      subst h; rcases hdisj12 a with h1 | h2
      · rw [hc₁_eq, Equiv.swap_apply_left] at h1; exact hab h1.symm
      · rw [hc₂_eq, Equiv.swap_apply_left] at h2; exact hcd h2.symm
    have had : a ≠ d := fun h ↦ by
      subst h; rcases hdisj12 a with h1 | h2
      · rw [hc₁_eq, Equiv.swap_apply_left] at h1; exact hab h1.symm
      · rw [hc₂_eq, Equiv.swap_apply_right] at h2; exact hcd h2
    have hbc : b ≠ c := fun h ↦ by
      subst h; rcases hdisj12 b with h1 | h2
      · rw [hc₁_eq, Equiv.swap_apply_right] at h1; exact hab h1
      · rw [hc₂_eq, Equiv.swap_apply_left] at h2; exact hcd h2.symm
    have hbd : b ≠ d := fun h ↦ by
      subst h; rcases hdisj12 b with h1 | h2
      · rw [hc₁_eq, Equiv.swap_apply_right] at h1; exact hab h1
      · rw [hc₂_eq, Equiv.swap_apply_right] at h2; exact hcd h2
    let q₀ : Perm (Fin n) := Equiv.swap a b * Equiv.swap c d
    let q' : Perm (Fin n) := Equiv.swap a c * Equiv.swap b d
    let q'' : Perm (Fin n) := Equiv.swap a d * Equiv.swap b c
    let g₀ : Perm (Fin n) := Equiv.swap b c * Equiv.swap c d
    have hq₀_eq : c₁ * c₂ = q₀ := by rw [hc₁_eq, hc₂_eq]
    have hg₀_a : g₀ a = a := by
      simp [g₀, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hab hac]
    have hg₀_b : g₀ b = c := by
      simp [g₀, Equiv.swap_apply_of_ne_of_ne hbc hbd]
    have hg₀_c : g₀ c = d := by
      simp [g₀, Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm]
    have hg₀_d : g₀ d = b := by simp [g₀]
    have hconj_mul : ∀ (p x y : Perm (Fin n)),
        conjAct p (x * y) = conjAct p x * conjAct p y := fun p x y ↦ by
      simp [conjAct_apply]
    have hconj_sw : ∀ (p : Perm (Fin n)) (x y : Fin n),
        conjAct p (Equiv.swap x y) = Equiv.swap (p x) (p y) := fun p x y ↦ by
      ext z : 1
      change p (Equiv.swap x y (p.symm z)) = Equiv.swap (p x) (p y) z
      by_cases hzx : z = p x
      · subst hzx; simp
      · by_cases hzy : z = p y
        · subst hzy; simp
        · have h1 : p.symm z ≠ x := fun h ↦ hzx (by rw [← h, p.apply_symm_apply])
          have h2 : p.symm z ≠ y := fun h ↦ hzy (by rw [← h, p.apply_symm_apply])
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, p.apply_symm_apply,
            Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have hg₀_0 : conjAct g₀ q₀ = q' := by
      rw [show q₀ = Equiv.swap a b * Equiv.swap c d from rfl, hconj_mul, hconj_sw, hconj_sw,
        hg₀_a, hg₀_b, hg₀_c, hg₀_d, Equiv.swap_comm d b]
    have hg₀_1 : conjAct g₀ q' = q'' := by
      rw [show q' = Equiv.swap a c * Equiv.swap b d from rfl, hconj_mul, hconj_sw, hconj_sw,
        hg₀_a, hg₀_b, hg₀_c, hg₀_d, Equiv.swap_comm c b]
    have hg₀_2 : conjAct g₀ q'' = q₀ := by
      rw [show q'' = Equiv.swap a d * Equiv.swap b c from rfl, hconj_mul, hconj_sw, hconj_sw,
        hg₀_a, hg₀_b, hg₀_c, hg₀_d]
    have hq₀_mul : q₀ * q' = q'' := by
      ext x : 1
      change Equiv.swap a b (Equiv.swap c d (Equiv.swap a c (Equiv.swap b d x))) =
        Equiv.swap a d (Equiv.swap b c x)
      by_cases hxa : x = a
      · subst hxa
        rw [Equiv.swap_apply_of_ne_of_ne hab had, Equiv.swap_apply_left,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
          Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
      · by_cases hxb : x = b
        · subst hxb
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hcd.symm,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hcd]
        · by_cases hxc : x = c
          · subst hxc
            rw [Equiv.swap_apply_of_ne_of_ne hbc.symm hcd, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left,
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab.symm hbd]
          · by_cases hxd : x = d
            · subst hxd
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab.symm hbc,
                Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hxb hxd, Equiv.swap_apply_of_ne_of_ne hxa hxc,
                Equiv.swap_apply_of_ne_of_ne hxc hxd, Equiv.swap_apply_of_ne_of_ne hxa hxb,
                Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxd]
    have hq₀_comm : Commute q₀ q' := by
      have hq₀2 : q₀ ^ 2 = 1 := by
        rw [← hq₀_eq]
        have hcm : Commute c₁ c₂ := hdisj12.commute
        rw [hcm.mul_pow, hc₁_eq, hc₂_eq, sq, Equiv.swap_mul_self, sq, Equiv.swap_mul_self,
          mul_one]
      have hq'2 : q' ^ 2 = 1 := by
        rw [← hg₀_0, sq, ← hconj_mul, ← sq, hq₀2]; simp
      have hq''2 : q'' ^ 2 = 1 := by
        rw [← hg₀_1, sq, ← hconj_mul, ← sq, hq'2]; simp
      change q₀ * q' = q' * q₀
      rw [hq₀_mul]
      calc q'' = q''⁻¹ := (inv_eq_of_mul_eq_one_right (sq q'' ▸ hq''2)).symm
        _ = (q₀ * q')⁻¹ := by rw [hq₀_mul]
        _ = q'⁻¹ * q₀⁻¹ := mul_inv_rev q₀ q'
        _ = q' * q₀ := by
          rw [inv_eq_of_mul_eq_one_right (sq q' ▸ hq'2),
            inv_eq_of_mul_eq_one_right (sq q₀ ▸ hq₀2)]
    have hfix_q : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d →
        q₀ x = x ∧ q' x = x ∧ q'' x = x ∧ g₀ x = x := fun x hxa hxb hxc hxd ↦
      ⟨by simp [q₀, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxc hxd],
       by simp [q', Equiv.swap_apply_of_ne_of_ne hxa hxc, Equiv.swap_apply_of_ne_of_ne hxb hxd],
       by simp [q'', Equiv.swap_apply_of_ne_of_ne hxa hxd, Equiv.swap_apply_of_ne_of_ne hxb hxc],
       by simp [g₀, Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxc hxd]⟩
    have hrest_fix_abcd : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) →
        ∀ u ∈ rest, u x = x := by
      intro x hx u hu
      have hd1 : c₁.Disjoint u := hc₁_disj u (List.mem_cons_of_mem _ hu)
      have hd2 : c₂.Disjoint u := hc₂_disj u hu
      rcases hx with hx | hx | hx | hx <;> rw [hx]
      · exact (hd1 a).resolve_left (by rw [hc₁_eq, Equiv.swap_apply_left]; exact hab.symm)
      · exact (hd1 b).resolve_left (by rw [hc₁_eq, Equiv.swap_apply_right]; exact hab)
      · exact (hd2 c).resolve_left (by rw [hc₂_eq, Equiv.swap_apply_left]; exact hcd.symm)
      · exact (hd2 d).resolve_left (by rw [hc₂_eq, Equiv.swap_apply_right]; exact hcd)
    have hprod_fix : ∀ (ls : List (Perm (Fin n))) (x : Fin n),
        (∀ u ∈ ls, u x = x) → ls.prod x = x := by
      intro ls x hx
      induction ls with
      | nil => rfl
      | cons u us ihu =>
        rw [List.prod_cons, Perm.mul_apply, ihu (fun v hv ↦ hx v (List.mem_cons_of_mem _ hv)),
          hx u (by simp)]
    have hdisj_qr : ∀ (p q : Perm (Fin n)),
        (∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → p x = x) →
        (∀ x, (∀ u ∈ rest, u x = x) → q x = x) →
        Perm.Disjoint p q := fun p q hp hq x ↦ by
      by_cases hx : x = a ∨ x = b ∨ x = c ∨ x = d
      · exact Or.inr (hq x (hrest_fix_abcd x hx))
      · push Not at hx
        exact Or.inl (hp x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2)
    have hp_q₀ : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → q₀ x = x := fun x h1 h2 h3 h4 ↦
      (hfix_q x h1 h2 h3 h4).1
    have hp_q' : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → q' x = x := fun x h1 h2 h3 h4 ↦
      (hfix_q x h1 h2 h3 h4).2.1
    have hp_q'' : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → q'' x = x := fun x h1 h2 h3 h4 ↦
      (hfix_q x h1 h2 h3 h4).2.2.1
    have hp_g₀ : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → g₀ x = x := fun x h1 h2 h3 h4 ↦
      (hfix_q x h1 h2 h3 h4).2.2.2
    have hq_r_fix : ∀ (u : Perm (Fin n)), (∀ x, (∀ v ∈ rest, v x = x) → u x = x) →
        Commute q₀ u ∧ Commute q' u ∧ Commute q'' u ∧ Commute g₀ u := fun u hu ↦
      ⟨(hdisj_qr q₀ u hp_q₀ hu).commute, (hdisj_qr q' u hp_q' hu).commute,
       (hdisj_qr q'' u hp_q'' hu).commute, (hdisj_qr g₀ u hp_g₀ hu).commute⟩
    have hc_rp := hq_r_fix rest.prod (hprod_fix rest)
    have hc_r' := hq_r_fix r' (fun x hx ↦ (hr_fix x hx).1)
    have hc_r'' := hq_r_fix r'' (fun x hx ↦ (hr_fix x hx).2.1)
    have hc_gr := hq_r_fix g_r (fun x hx ↦ (hr_fix x hx).2.2)
    have hconj_prod : ∀ (a₁ b₁ a₂ b₂ : Perm (Fin n)),
        Commute a₁ b₁ → Commute a₁ b₂ → Commute b₁ a₂ →
        conjAct (a₁ * b₁) (a₂ * b₂) = conjAct a₁ a₂ * conjAct b₁ b₂ := by
      intro a₁ b₁ a₂ b₂ hab ha₁b₂ hb₁a₂
      simp only [conjAct_apply]
      have h1 : Commute a₁ (b₁ * b₂ * b₁⁻¹) :=
        (hab.mul_right ha₁b₂).mul_right hab.inv_right
      calc (a₁ * b₁) * (a₂ * b₂) * (a₁ * b₁)⁻¹
          = a₁ * (b₁ * a₂) * b₂ * b₁⁻¹ * a₁⁻¹ := by group
        _ = a₁ * (a₂ * b₁) * b₂ * b₁⁻¹ * a₁⁻¹ := by rw [hb₁a₂.eq]
        _ = a₁ * a₂ * ((b₁ * b₂ * b₁⁻¹) * a₁⁻¹) := by group
        _ = a₁ * a₂ * (a₁⁻¹ * (b₁ * b₂ * b₁⁻¹)) := by rw [h1.inv_left.symm.eq]
        _ = (a₁ * a₂ * a₁⁻¹) * (b₁ * b₂ * b₁⁻¹) := by group
    have hprod_eq : (c₁ :: c₂ :: rest).prod = q₀ * rest.prod := by
      simp [List.prod_cons, ← mul_assoc, hq₀_eq]
    refine ⟨q' * r', q'' * r'', g₀ * g_r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_mul, hsr', mul_one, map_mul, Perm.sign_swap hac, Perm.sign_swap hbd]; decide
    · rw [map_mul, hsr'', mul_one, map_mul, Perm.sign_swap had, Perm.sign_swap hbc]; decide
    · rw [map_mul, hsgr, mul_one, map_mul, Perm.sign_swap hbc, Perm.sign_swap hcd]; decide
    · rw [hprod_eq]
      calc (q₀ * rest.prod) * (q' * r')
          = q₀ * (rest.prod * q') * r' := by group
        _ = q₀ * (q' * rest.prod) * r' := by rw [hc_rp.2.1.symm.eq]
        _ = (q₀ * q') * (rest.prod * r') := by group
        _ = q'' * r'' := by rw [hq₀_mul, hr_prod]
    · rw [hprod_eq]
      exact (hq₀_comm.mul_right hc_r'.1).mul_left (hc_rp.2.1.symm.mul_right hr_comm)
    · rw [hprod_eq, hconj_prod g₀ g_r q₀ rest.prod hc_gr.2.2.2 hc_rp.2.2.2 hc_gr.1.symm,
        hg₀_0, hgr0]
    · rw [hconj_prod g₀ g_r q' r' hc_gr.2.2.2 hc_r'.2.2.2 hc_gr.2.1.symm, hg₀_1, hgr1]
    · rw [hprod_eq, hconj_prod g₀ g_r q'' r'' hc_gr.2.2.2 hc_r''.2.2.2 hc_gr.2.2.1.symm,
        hg₀_2, hgr2]
    · intro x hx
      have hx1 : c₁ x = x := hx c₁ (by simp)
      have hx2 : c₂ x = x := hx c₂ (by simp)
      have hxr : ∀ u ∈ rest, u x = x := fun u hu ↦
        hx u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
      have hxa : x ≠ a := fun h ↦ by
        subst h; rw [hc₁_eq, Equiv.swap_apply_left] at hx1; exact hab hx1.symm
      have hxb : x ≠ b := fun h ↦ by
        subst h; rw [hc₁_eq, Equiv.swap_apply_right] at hx1; exact hab hx1
      have hxc : x ≠ c := fun h ↦ by
        subst h; rw [hc₂_eq, Equiv.swap_apply_left] at hx2; exact hcd hx2.symm
      have hxd : x ≠ d := fun h ↦ by
        subst h; rw [hc₂_eq, Equiv.swap_apply_right] at hx2; exact hcd hx2
      have hfq := hfix_q x hxa hxb hxc hxd
      have hfr := hr_fix x hxr
      exact ⟨by simp [Perm.mul_apply, hfr.1, hfq.2.1],
             by simp [Perm.mul_apply, hfr.2.1, hfq.2.2.1],
             by simp [Perm.mul_apply, hfr.2.2, hfq.2.2.2]⟩
    · intro _
      have ha_r : ∀ u ∈ rest, u a = a := hrest_fix_abcd a (Or.inl rfl)
      have ha_rp : rest.prod a = a := hprod_fix rest a ha_r
      have ha_r' : r' a = a := (hr_fix a ha_r).1
      have ha_r'' : r'' a = a := (hr_fix a ha_r).2.1
      have h0a : (c₁ :: c₂ :: rest).prod a = b := by
        rw [hprod_eq, Perm.mul_apply, ha_rp]
        simp [q₀, Equiv.swap_apply_of_ne_of_ne hac had]
      have h1a : (q' * r') a = c := by
        rw [Perm.mul_apply, ha_r']
        simp [q', Equiv.swap_apply_of_ne_of_ne hab had]
      have h2a : (q'' * r'') a = d := by
        rw [Perm.mul_apply, ha_r'']
        simp [q'', Equiv.swap_apply_of_ne_of_ne hab hac]
      exact ⟨fun h ↦ hbc (by rw [← h0a, ← h1a, h]),
             fun h ↦ hbd (by rw [← h0a, ← h2a, h]),
             fun h ↦ hcd (by rw [← h1a, ← h2a, h])⟩

private theorem even_order_all_two_cycles_collapse
    {K : Type u} {W : Type w} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup W] [Module K W] [Module.Finite K W] [Nontrivial W]
    {n : ℕ} {σ : alternatingGroup (Fin n)} (hσ : σ ≠ 1)
    (heven : Even (orderOf σ))
    (hall2 : ∀ c ∈ σ.1.cycleFactorsFinset, Even c.support.card → c.support.card = 2)
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) := by
  let F := σ.1.cycleFactorsFinset
  let F₂ := F.filter (fun c ↦ c.support.card = 2)
  let Fodd := F.filter (fun c ↦ c.support.card ≠ 2)
  let l₂ : List (Perm (Fin n)) := F₂.toList
  let lodd : List (Perm (Fin n)) := Fodd.toList
  have hl₂_mem : ∀ c ∈ l₂, c ∈ F ∧ c.support.card = 2 := fun c hc ↦ by
    simpa [l₂, F₂] using hc
  have hlodd_mem : ∀ c ∈ lodd, c ∈ F ∧ Odd c.support.card := fun c hc ↦ by
    have h := Finset.mem_filter.mp (Finset.mem_toList.mp hc)
    refine ⟨h.1, ?_⟩
    rcases Nat.even_or_odd c.support.card with he | ho
    · exact absurd (hall2 c h.1 he) h.2
    · exact ho
  have hl₂_nd : l₂.Nodup := Finset.nodup_toList F₂
  have hlodd_nd : lodd.Nodup := Finset.nodup_toList Fodd
  have hdisj_l : ∀ c ∈ l₂, c ∉ lodd := fun c hc hc' ↦ by
    have h1 := (hl₂_mem c hc).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hc')).2
    exact h2 h1
  have happ_nd : (l₂ ++ lodd).Nodup :=
    List.nodup_append.mpr ⟨hl₂_nd, hlodd_nd, fun a ha b hb hab ↦ hdisj_l a ha (hab ▸ hb)⟩
  have happ_finset : (l₂ ++ lodd).toFinset = F := by
    ext c
    simp only [List.mem_toFinset, List.mem_append, l₂, lodd, Finset.mem_toList, F₂, Fodd,
      Finset.mem_filter]
    by_cases h2 : c.support.card = 2 <;> simp [h2]
  have hσ_fac : σ.1 = l₂.prod * lodd.prod := by
    have hpw : (F : Set (Perm (Fin n))).Pairwise Commute :=
      fun c₁ hc₁ c₂ hc₂ _ ↦ Perm.cycleFactorsFinset_mem_commute' σ.1 hc₁ hc₂
    have hpw' : ((l₂ ++ lodd).toFinset : Set (Perm (Fin n))).Pairwise Commute := by
      rwa [happ_finset]
    have h1 := toFinset_noncommProd_eq_prod (l₂ ++ lodd) happ_nd hpw'
    have h2 : F.noncommProd id hpw = σ.1 := Perm.cycleFactorsFinset_noncommProd σ.1
    have h3 : (l₂ ++ lodd).toFinset.noncommProd id hpw' = F.noncommProd id hpw := by
      congr 1
    rw [← h2, ← h3, h1, List.prod_append]
  have hl₂_disj : l₂.Pairwise Perm.Disjoint := by
    have hnd := hl₂_nd
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hne : l₂[i] ≠ l₂[j] := fun h ↦ by
      have heq : (⟨i, hi⟩ : Fin l₂.length) = ⟨j, hj⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) h
      have : i = j := congrArg Fin.val heq
      omega
    exact Perm.cycleFactorsFinset_pairwise_disjoint σ.1
      (hl₂_mem _ (List.getElem_mem hi)).1 (hl₂_mem _ (List.getElem_mem hj)).1 hne
  have hlodd_comm : lodd.Pairwise Commute := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    exact Perm.cycleFactorsFinset_mem_commute' σ.1
      (hlodd_mem _ (List.getElem_mem hi)).1 (hlodd_mem _ (List.getElem_mem hj)).1
  have hl₂_comm : l₂.Pairwise Commute := hl₂_disj.imp fun h ↦ h.commute
  have hsign_lodd : Perm.sign lodd.prod = 1 := by
    rw [map_list_prod]
    refine List.prod_eq_one fun x hx ↦ ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have hcyc : c.IsCycle := (Perm.mem_cycleFactorsFinset_iff.mp (hlodd_mem c hc).1).1
    rw [hcyc.sign, (hlodd_mem c hc).2.neg_one_pow]; decide
  have hsign_l₂ : Perm.sign l₂.prod = (-1 : ℤˣ) ^ l₂.length := by
    rw [map_list_prod]
    have hmap : l₂.map Perm.sign = List.replicate l₂.length (-1 : ℤˣ) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_replicate]
        have hi : i < l₂.length := by simpa using h1
        have hc := List.getElem_mem hi
        have hcyc : l₂[i].IsCycle := (Perm.mem_cycleFactorsFinset_iff.mp (hl₂_mem _ hc).1).1
        rw [hcyc.sign, (hl₂_mem _ hc).2]; decide
    rw [hmap, List.prod_replicate]
  have hsign_l₂_one : Perm.sign l₂.prod = 1 := by
    have hσ1 : Perm.sign σ.1 = 1 := Perm.mem_alternatingGroup.mp σ.2
    rw [hσ_fac, map_mul, hsign_lodd, mul_one] at hσ1
    exact hσ1
  have heven_len : Even l₂.length := by
    rcases Nat.even_or_odd l₂.length with he | ho
    · exact he
    · rw [hsign_l₂, ho.neg_one_pow] at hsign_l₂_one
      exact absurd hsign_l₂_one (by decide)
  have hodd_τ : Odd (orderOf lodd.prod) := by
    let M : ℕ := (lodd.map fun c ↦ c.support.card).prod
    have hM_odd : Odd M := by
      change Odd (lodd.map fun c ↦ c.support.card).prod
      have hgen : ∀ l : List ℕ, (∀ k ∈ l, Odd k) → Odd l.prod := by
        intro l; induction l with
        | nil => intro _; exact odd_one
        | cons a t ih =>
          intro h; rw [List.prod_cons]
          exact (h a (by simp)).mul (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
      exact hgen _ fun k hk ↦ by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk; exact (hlodd_mem c hc).2
    have hτM : lodd.prod ^ M = 1 := by
      refine list_prod_pow_eq_one_of_comm lodd hlodd_comm fun c hc ↦ ?_
      have hcyc : c.IsCycle := (Perm.mem_cycleFactorsFinset_iff.mp (hlodd_mem c hc).1).1
      have hdvd : orderOf c ∣ M := by
        rw [hcyc.orderOf]
        exact List.dvd_prod (List.mem_map.mpr ⟨c, hc, rfl⟩)
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd
    exact hM_odd.of_dvd_nat (orderOf_dvd_of_pow_eq_one hτM)
  have hl₂_ne : l₂ ≠ [] := by
    intro hnil
    have hσ_eq_τ : σ.1 = lodd.prod := by rw [hσ_fac, hnil, List.prod_nil, one_mul]
    have hord_eq : orderOf σ = orderOf lodd.prod := by
      rw [← hσ_eq_τ]; exact (Subgroup.orderOf_coe σ).symm
    rw [hord_eq] at heven
    exact Nat.not_even_iff_odd.mpr hodd_τ heven
  have hσ₂_sq : l₂.prod ^ 2 = 1 := by
    refine list_prod_pow_eq_one_of_comm l₂ hl₂_comm fun c hc ↦ ?_
    have hcyc : c.IsCycle := (Perm.mem_cycleFactorsFinset_iff.mp (hl₂_mem c hc).1).1
    rw [← (hl₂_mem c hc).2, ← hcyc.orderOf]
    exact pow_orderOf_eq_one c
  have hl₂_all : ∀ c ∈ l₂, c.IsCycle ∧ c.support.card = 2 := fun c hc ↦
    ⟨(Perm.mem_cycleFactorsFinset_iff.mp (hl₂_mem c hc).1).1, (hl₂_mem c hc).2⟩
  obtain ⟨p', p'', g₀, hsp', hsp'', hsg₀, hp_prod, hp_comm,
    hg0, hg1, hg2, hp_fix, hp_ne⟩ := exists_klein4_for_two_cycles l₂ heven_len hl₂_all hl₂_disj
  obtain ⟨hne01, hne02, hne12⟩ := hp_ne hl₂_ne
  have hcomm_lodd_of_fix : ∀ p : Perm (Fin n),
      (∀ x, (∀ c ∈ l₂, c x = x) → p x = x) → Commute p lodd.prod := by
    intro p hp
    refine Commute.list_prod_right lodd p fun d hd ↦ ?_
    have hdisj_pd : p.Disjoint d := fun x ↦ by
      by_cases hdx : d x = x
      · exact Or.inr hdx
      · left
        refine hp x fun c hc ↦ ?_
        have hne : c ≠ d := fun h ↦ hdisj_l c hc (h ▸ hd)
        exact (Perm.cycleFactorsFinset_pairwise_disjoint σ.1
          (hl₂_mem c hc).1 (hlodd_mem d hd).1 hne x).resolve_right hdx
    exact hdisj_pd.commute
  have hc0τ : Commute l₂.prod lodd.prod :=
    Commute.list_prod_left l₂ lodd.prod fun c hc ↦ Commute.list_prod_right lodd c fun d hd ↦
      Perm.cycleFactorsFinset_mem_commute' σ.1 (hl₂_mem c hc).1 (hlodd_mem d hd).1
  have hc1τ : Commute p' lodd.prod :=
    hcomm_lodd_of_fix p' fun x hx ↦ (hp_fix x hx).1
  have hcgτ : Commute g₀ lodd.prod :=
    hcomm_lodd_of_fix g₀ fun x hx ↦ (hp_fix x hx).2.2
  -- Reality of σ in alternatingGroup (Fin n) using any c₀ ∈ l₂ (odd sign, commutes with σ.1)
  have hreal : ∃ t : alternatingGroup (Fin n), conjAct t σ = σ⁻¹ := by
    obtain ⟨c₀, hc₀_mem⟩ : ∃ c₀, c₀ ∈ l₂ := List.exists_mem_of_ne_nil l₂ hl₂_ne
    have hc₀_sign : Perm.sign c₀ = -1 := by
      have hcyc : c₀.IsCycle := (Perm.mem_cycleFactorsFinset_iff.mp (hl₂_mem c₀ hc₀_mem).1).1
      rw [hcyc.sign, (hl₂_mem c₀ hc₀_mem).2]; decide
    have hc₀_comm : Commute c₀ σ.1 := by
      rw [hσ_fac]
      refine Commute.mul_right ?_ ?_
      · exact Commute.list_prod_right l₂ c₀ fun d hd ↦
          Perm.cycleFactorsFinset_mem_commute' σ.1 (hl₂_mem c₀ hc₀_mem).1 (hl₂_mem d hd).1
      · exact Commute.list_prod_right lodd c₀ fun d hd ↦
          Perm.cycleFactorsFinset_mem_commute' σ.1 (hl₂_mem c₀ hc₀_mem).1 (hlodd_mem d hd).1
    rcases isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv σ.1)).symm with
      ⟨u, hu⟩
    by_cases hsu : Perm.sign u = 1
    · refine ⟨⟨u, Perm.mem_alternatingGroup.mpr hsu⟩, Subtype.ext ?_⟩
      exact hu
    · have hsu_neg : Perm.sign u = -1 := by
        rcases Int.units_eq_one_or (Perm.sign u) with h1 | h2
        · exact absurd h1 hsu
        · exact h2
      have hsign_uc : Perm.sign (u * c₀) = 1 := by
        rw [map_mul, hsu_neg, hc₀_sign]; decide
      refine ⟨⟨u * c₀, Perm.mem_alternatingGroup.mpr hsign_uc⟩, Subtype.ext ?_⟩
      change (u * c₀) * σ.1 * (u * c₀)⁻¹ = σ.1⁻¹
      calc (u * c₀) * σ.1 * (u * c₀)⁻¹
          = u * (c₀ * σ.1 * c₀⁻¹) * u⁻¹ := by group
        _ = u * σ.1 * u⁻¹ := by rw [hc₀_comm.eq, mul_inv_cancel_right]
        _ = σ.1⁻¹ := hu
  let σ₂A : alternatingGroup (Fin n) := ⟨l₂.prod, Perm.mem_alternatingGroup.mpr hsign_l₂_one⟩
  let σ₂'A : alternatingGroup (Fin n) := ⟨p', Perm.mem_alternatingGroup.mpr hsp'⟩
  let σ₂''A : alternatingGroup (Fin n) := ⟨p'', Perm.mem_alternatingGroup.mpr hsp''⟩
  let τA : alternatingGroup (Fin n) := ⟨lodd.prod, Perm.mem_alternatingGroup.mpr hsign_lodd⟩
  let gA : alternatingGroup (Fin n) := ⟨g₀, Perm.mem_alternatingGroup.mpr hsg₀⟩
  exact not_finite_inducedYD_of_klein4_triple
    (σ₂ := σ₂A) (σ₂' := σ₂'A) (σ₂'' := σ₂''A) (τ := τA) (g := gA)
    hσ (isOfFinOrder_of_finite σ) hreal
    (Subtype.ext hσ_fac) (Subtype.ext hσ₂_sq)
    (by rw [← Subgroup.orderOf_coe τA]; exact hodd_τ)
    (Subtype.ext hp_prod)
    (fun h ↦ hne01 (congrArg Subtype.val h))
    (fun h ↦ hne02 (congrArg Subtype.val h))
    (fun h ↦ hne12 (congrArg Subtype.val h))
    (Subtype.ext hp_comm.eq)
    (Subtype.ext hc0τ.eq)
    (Subtype.ext hc1τ.eq)
    (Subtype.ext hg0) (Subtype.ext hg1) (Subtype.ext hg2)
    (Subtype.ext hcgτ.eq) ρ

/-! ### Cycle-Length Divisibility and Parity Helpers -/

private lemma card_support_dvd_orderOf {n : ℕ} {σ : alternatingGroup (Fin n)}
    {c : Perm (Fin n)} (hc : c ∈ σ.1.cycleFactorsFinset) :
    c.support.card ∣ orderOf σ := by
  obtain ⟨hc_cyc, hc_eq⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
  rw [← hc_cyc.orderOf, orderOf_dvd_iff_pow_eq_one]
  have hσ_ord : σ.1 ^ orderOf σ = 1 := by exact_mod_cast pow_orderOf_eq_one σ
  have hpow_eq : ∀ (r : ℕ) (a : Fin n), a ∈ c.support →
      (c ^ r) a = (σ.1 ^ r) a ∧ (c ^ r) a ∈ c.support := by
    intro r; induction r with
    | zero => intro a ha; exact ⟨rfl, ha⟩
    | succ r ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := ih a ha
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, hc_eq _ h2, h1]
      exact ⟨rfl, by rw [← h1, ← hc_eq _ h2]; exact Perm.apply_mem_support.mpr h2⟩
  ext x : 1
  by_cases hx : x ∈ c.support
  · rw [(hpow_eq (orderOf σ) x hx).1, hσ_ord]
  · have hc_fix : c x = x := not_not.mp (mt Perm.mem_support.mpr hx)
    have hfix : ∀ r : ℕ, (c ^ r) x = x := fun r ↦ by
      induction r with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hc_fix]
    exact hfix (orderOf σ)

private lemma exists_cycle_four_dvd_of_four_dvd_orderOf {n : ℕ}
    {σ : alternatingGroup (Fin n)} (h4 : 4 ∣ orderOf σ) :
    ∃ c ∈ σ.1.cycleFactorsFinset, 4 ∣ c.support.card := by
  by_contra hno4
  push Not at hno4
  let l := σ.1.cycleFactorsFinset.toList
  have hl_nd : l.Nodup := Finset.nodup_toList _
  have hl_mem : ∀ c ∈ l, c ∈ σ.1.cycleFactorsFinset := fun c hc ↦ Finset.mem_toList.mp hc
  have hpw : (σ.1.cycleFactorsFinset : Set (Perm (Fin n))).Pairwise Commute :=
    fun c₁ hc₁ c₂ hc₂ _ ↦ Perm.cycleFactorsFinset_mem_commute' σ.1 hc₁ hc₂
  have hσ_prod : σ.1 = l.prod := by
    have hset : l.toFinset = σ.1.cycleFactorsFinset := by ext; simp [l]
    have h1 := toFinset_noncommProd_eq_prod l hl_nd (hset ▸ hpw)
    have h2 : σ.1.cycleFactorsFinset.noncommProd id hpw = σ.1 :=
      Perm.cycleFactorsFinset_noncommProd σ.1
    rw [← h2, ← h1]
    congr 1
    exact hset.symm
  let f : Perm (Fin n) → ℕ := fun c ↦
    if Even c.support.card then c.support.card / 2 else c.support.card
  let P : ℕ := (l.map f).prod
  have hP_odd : Odd P := by
    have hgen : ∀ ks : List ℕ, (∀ k ∈ ks, Odd k) → Odd ks.prod := by
      intro ks; induction ks with
      | nil => intro _; exact odd_one
      | cons a t ih =>
        intro h; rw [List.prod_cons]
        exact (h a (by simp)).mul (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
    refine hgen _ fun k hk ↦ ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    have hnc4 := hno4 c (hl_mem c hc)
    dsimp only [f]
    split_ifs with he
    · rcases he with ⟨m, hm⟩
      have hdiv : c.support.card / 2 = m := by omega
      rw [hdiv]
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ho
      · exact absurd ⟨r, by omega⟩ hnc4
      · exact ho
    · exact Nat.not_even_iff_odd.mp he
  have hl_comm : l.Pairwise Commute := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    exact Perm.cycleFactorsFinset_mem_commute' σ.1
      (hl_mem _ (List.getElem_mem hi)) (hl_mem _ (List.getElem_mem hj))
  have hσ_pow : σ ^ (2 * P) = 1 := by
    apply Subtype.ext
    change σ.1 ^ (2 * P) = 1
    rw [hσ_prod]
    refine list_prod_pow_eq_one_of_comm l hl_comm fun c hc ↦ ?_
    have hcyc : c.IsCycle := (Perm.mem_cycleFactorsFinset_iff.mp (hl_mem c hc)).1
    have hdvd_f : f c ∣ P := List.dvd_prod (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have hdvd : orderOf c ∣ 2 * P := by
      rw [hcyc.orderOf]
      dsimp only [f] at hdvd_f
      split_ifs at hdvd_f with he
      · rcases he with ⟨m, hm⟩
        have hdiv : c.support.card / 2 = m := by omega
        rw [hdiv] at hdvd_f
        rcases hdvd_f with ⟨t, ht⟩
        exact ⟨t, by rw [ht, hm]; ring⟩
      · exact dvd_mul_of_dvd_right hdvd_f 2
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  have h4_2P : 4 ∣ 2 * P := dvd_trans h4 (orderOf_dvd_of_pow_eq_one hσ_pow)
  rcases hP_odd with ⟨r, hr⟩
  rcases h4_2P with ⟨q, hq⟩
  omega

private lemma exists_other_even_cycle {n : ℕ} {σ : alternatingGroup (Fin n)}
    {c₁ : Perm (Fin n)} (hc₁ : c₁ ∈ σ.1.cycleFactorsFinset)
    (he₁ : Even c₁.support.card) :
    ∃ c₂ ∈ σ.1.cycleFactorsFinset, c₂ ≠ c₁ ∧ Even c₂.support.card := by
  by_contra hnone
  push Not at hnone
  let F := σ.1.cycleFactorsFinset
  have hpw : (F : Set (Perm (Fin n))).Pairwise Commute :=
    fun a ha b hb _ ↦ Perm.cycleFactorsFinset_mem_commute' σ.1 ha hb
  have hsign1 : Perm.sign σ.1 = 1 := Perm.mem_alternatingGroup.mp σ.2
  rw [← Perm.cycleFactorsFinset_noncommProd σ.1] at hsign1
  rw [Finset.map_noncommProd F id hpw Perm.sign, Finset.noncommProd_eq_prod] at hsign1
  rw [← Finset.mul_prod_erase F _ hc₁] at hsign1
  have hs₁ : Perm.sign c₁ = -1 := by
    have hcyc := (Perm.mem_cycleFactorsFinset_iff.mp hc₁).1
    rw [hcyc.sign, he₁.neg_one_pow]
  have hs_rest : ∀ c ∈ F.erase c₁, Perm.sign c = 1 := by
    intro c hc
    have hcF : c ∈ F := Finset.mem_of_mem_erase hc
    have hne : c ≠ c₁ := Finset.ne_of_mem_erase hc
    have hodd : Odd c.support.card := hnone c hcF hne
    have hcyc := (Perm.mem_cycleFactorsFinset_iff.mp hcF).1
    rw [hcyc.sign, hodd.neg_one_pow]; decide
  dsimp only [id_eq] at hsign1
  rw [hs₁, Finset.prod_eq_one hs_rest, mul_one] at hsign1
  exact absurd hsign1 (by decide)

end Helpers

/-! ### Main Theorem -/

/-- Pure-proof under standard Lean axioms of
`NicholsAlgebra.alternating_simple_yd_nichols_collapse`. -/
public theorem alternating_simple_yd_nichols_collapse_proof.{u}
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (n : ℕ) (hn : 5 ≤ n) {σ : alternatingGroup (Fin n)} (hσ : σ ≠ 1)
    (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W))
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) := by
  have _ : Nontrivial W := hirr.1
  rcases Nat.even_or_odd (orderOf σ) with heven | hodd
  · by_cases h4 : 4 ∣ orderOf σ
    · obtain ⟨c₁, hc₁, h4c₁⟩ := exists_cycle_four_dvd_of_four_dvd_orderOf h4
      have hc₁_ge2 : 2 ≤ c₁.support.card :=
        (Perm.mem_cycleFactorsFinset_iff.mp hc₁).1.two_le_card_support
      rcases h4c₁ with ⟨k, hk_eq⟩
      have hk1 : 1 ≤ k := by omega
      by_cases hk3 : 3 ≤ k
      · obtain ⟨ι, τ, hσ_eq, hτ_fix⟩ := exists_cycle_embedding_of_eq hc₁ hk_eq
        exact not_finite_inducedYD_of_cycle_4k hk3 ι hσ_eq hτ_fix ρ
      · have he₁ : Even c₁.support.card := ⟨2 * k, by omega⟩
        obtain ⟨c₂, hc₂, hne, he₂⟩ := exists_other_even_cycle hc₁ he₁
        have hc₂_ge2 : 2 ≤ c₂.support.card :=
          (Perm.mem_cycleFactorsFinset_iff.mp hc₂).1.two_le_card_support
        rcases he₂ with ⟨l, hl_eq⟩
        have hl_eq' : c₂.support.card = 2 * l := by omega
        have hl1 : 1 ≤ l := by omega
        by_cases hl3 : 3 ≤ l
        · obtain ⟨ι, τ, hσ_eq, hτ_fix⟩ :=
            exists_two_cycle_embedding_of_eq hc₁ hc₂ hne.symm hk_eq hl_eq'
          exact not_finite_inducedYD_of_cycles_4k_2l hk1 hl3 ι hσ_eq hτ_fix ρ
        · have hk12 : k = 1 ∨ k = 2 := by omega
          rcases hk12 with rfl | rfl
          · have hl12 : l = 1 ∨ l = 2 := by omega
            rcases hl12 with rfl | rfl
            · obtain ⟨ι, τ, hσ_eq, hτ_fix⟩ :=
                exists_two_cycle_embedding_of_eq hc₁ hc₂ hne.symm hk_eq hl_eq'
              exact not_finite_inducedYD_of_cycles_4_2 ι hσ_eq hτ_fix ρ
            · obtain ⟨ι, τ, hσ_eq, hτ_fix⟩ :=
                exists_two_cycle_embedding_of_eq hc₁ hc₂ hne.symm hk_eq hl_eq'
              exact not_finite_inducedYD_of_cycles_4_4 ι hσ_eq hτ_fix ρ
          · obtain ⟨ι, τ, hσ_eq, hτ_fix⟩ :=
              exists_two_cycle_embedding_of_eq hc₁ hc₂ hne.symm hk_eq hl_eq'
            exact not_finite_inducedYD_of_cycles_8_2l hl1 ι hσ_eq hτ_fix ρ
    · by_cases hex : ∃ c₁ ∈ σ.1.cycleFactorsFinset, Even c₁.support.card ∧ c₁.support.card ≠ 2
      · obtain ⟨c₁, hc₁, he₁, hne2⟩ := hex
        have hc₁_ge2 : 2 ≤ c₁.support.card :=
          (Perm.mem_cycleFactorsFinset_iff.mp hc₁).1.two_le_card_support
        rcases he₁ with ⟨m, hm_eq⟩
        have hm_eq' : c₁.support.card = 2 * m := by omega
        have hm_odd : Odd m := by
          rcases Nat.even_or_odd m with ⟨r, hr⟩ | ho
          · exfalso
            apply h4
            exact dvd_trans ⟨r, by omega⟩ (card_support_dvd_orderOf hc₁)
          · exact ho
        have hm3 : 3 ≤ m := by rcases hm_odd with ⟨r, hr⟩; omega
        obtain ⟨c₂, hc₂, hne, he₂⟩ := exists_other_even_cycle hc₁ ⟨m, by omega⟩
        have hc₂_ge2 : 2 ≤ c₂.support.card :=
          (Perm.mem_cycleFactorsFinset_iff.mp hc₂).1.two_le_card_support
        rcases he₂ with ⟨l, hl_eq⟩
        have hl_eq' : c₂.support.card = 2 * l := by omega
        have hl1 : 1 ≤ l := by omega
        obtain ⟨ι, τ, hσ_eq, hτ_fix⟩ :=
          exists_two_cycle_embedding_of_eq hc₁ hc₂ hne.symm hm_eq' hl_eq'
        exact not_finite_inducedYD_of_cycles_2m_odd_2l hm_odd hm3 hl1 ι hσ_eq hτ_fix ρ
      · push Not at hex
        exact even_order_all_two_cycles_collapse hσ heven hex ρ
  · by_cases hreal : ∃ t : alternatingGroup (Fin n), conjAct t σ = σ⁻¹
    · exact not_finite_inducedYDModule_of_odd_orderOf_real hσ hodd hreal ρ
    · exact not_finite_inducedYD_of_odd_nonreal_alternating hn hσ hodd hreal ρ

end NicholsAlgebra
