/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomDiag
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Homology.Monoidal.Cup
import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Brown Periodic Diagonal and Cup-Product Table for Finite Cyclic Groups

This module constructs Brown's explicit 4-case periodic diagonal chain map
`cyclicDiagonal : P ⟶ P ⊗ P` on the 2-periodic projective resolution
`Rep.FiniteCyclicGroup.resolution k g hg` of any finite cyclic group `G = ⟨g⟩` over an arbitrary
commutative ring `k`, and applies `groupCohomologyIso_trivialCup_eq_cup` to compute the complete
cup-product multiplication table on `H^*(G; k)`:

* `u_{2a} ⌣ u_{2b} = u_{2(a + b)}` (`trivialCup_cyclicEvenClass_cyclicEvenClass`);
* `u_{2a} ⌣ u_{2b+1} = u_{2(a + b) + 1}` (`trivialCup_cyclicEvenClass_cyclicOddClass`);
* `u_{2a+1} ⌣ u_{2b+1} = (|G|(|G| - 1) / 2) • u_{2(a + b + 1)}`
  (`trivialCup_cyclicOddClass_cyclicOddClass`).

## References

* K. S. Brown, *Cohomology of Groups*, GTM **87**, Springer, 1982, Ch. V §1 & Ch. I §6.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped BigOperators TensorProduct DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Brown's 4-Case Periodic Diagonal and Cyclic Cup Products -/

section CyclicDiagonal

universe u

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

private def strictPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter fun p ↦ p.1 < p.2

private lemma card_strictPairs (n : ℕ) : (strictPairs n).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp [strictPairs]
  | succ n ih =>
    have hsplit : strictPairs (n + 1) =
        strictPairs n ∪ (Finset.range n).image (fun i ↦ (i, n)) := by
      ext ⟨i, j⟩
      simp only [strictPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨hi, hj⟩, hlt⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt' | rfl
        · exact Or.inl ⟨⟨by omega, hlt'⟩, hlt⟩
        · exact Or.inr ⟨i, hlt, rfl⟩
      · rintro (⟨⟨hi, hj⟩, hlt⟩ | ⟨i', hi', heq⟩)
        · exact ⟨⟨by omega, by omega⟩, hlt⟩
        · cases heq; exact ⟨⟨by omega, by omega⟩, hi'⟩
    have hdisj : Disjoint (strictPairs n) ((Finset.range n).image (fun i ↦ (i, n))) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Finset.mem_range] at h2
      rcases h2 with ⟨i', _, heq⟩
      cases heq
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_range]
    have h2 : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
    rcases h2 with ⟨q, hq⟩
    have hq2 : (n + 1) * n = 2 * (q + n) := by
      rcases n with _ | m
      · simp at hq; omega
      · simp only [Nat.add_sub_cancel] at hq; linarith
    rw [hq, Nat.add_sub_cancel, hq2, Nat.mul_div_cancel_left _ (by omega),
      Nat.mul_div_cancel_left _ (by omega)]

omit [Fintype G] in
private lemma ρ_leftRegular_single (h x : G) :
    (Rep.leftRegular k G).ρ h (MonoidAlgebra.single x (1 : k)) =
      MonoidAlgebra.single (h * x) (1 : k) := by
  exact (Representation.ofMulAction_single (k := k) h x (1 : k)).trans (by rw [smul_eq_mul])

private lemma norm_leftRegular_single (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (x : G) :
    ((Rep.leftRegular k G).norm.asHom).hom (MonoidAlgebra.single x (1 : k)) =
      ∑ i ∈ Finset.range (orderOf g), MonoidAlgebra.single (g ^ i) (1 : k) := by
  have hnorm : ((Rep.leftRegular k G).norm.asHom).hom (MonoidAlgebra.single x (1 : k)) =
      ∑ y : G, (Rep.leftRegular k G).ρ y (MonoidAlgebra.single x (1 : k)) := by
    change (Rep.leftRegular k G).ρ.norm (MonoidAlgebra.single x (1 : k)) = _
    rw [Representation.norm, LinearMap.sum_apply]
  rw [hnorm]
  have hρ : ∑ y : G, (Rep.leftRegular k G).ρ y (MonoidAlgebra.single x (1 : k)) =
      ∑ y : G, MonoidAlgebra.single (y * x) (1 : k) :=
    Finset.sum_congr rfl fun y _ ↦ ρ_leftRegular_single y x
  rw [hρ]
  have hmul : ∑ y : G, MonoidAlgebra.single (y * x) (1 : k) =
      ∑ y : G, MonoidAlgebra.single y (1 : k) :=
    Fintype.sum_equiv (Equiv.mulRight x) _ _ fun _ ↦ rfl
  rw [hmul]
  symm
  refine Finset.sum_nbij' (fun i ↦ g ^ i) (TauCeti.cyclicLog g hg)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun y _ ↦ Finset.mem_range.2 (TauCeti.cyclicLog_lt g hg y))
    (fun i hi ↦ (TauCeti.cyclicLog_pow g hg i).trans (Nat.mod_eq_of_lt (Finset.mem_range.1 hi)))
    (fun y _ ↦ TauCeti.pow_cyclicLog g hg y) (fun _ _ ↦ rfl)

variable (k) in
private def cyclicS (g : G) : (Rep.leftRegular k G ⊗ Rep.leftRegular k G).V :=
  ∑ p ∈ strictPairs (orderOf g),
    MonoidAlgebra.single (g ^ p.1) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ p.2) (1 : k)

variable (k) in
private def cyclicNorm (g : G) : (Rep.leftRegular k G).V :=
  ∑ i ∈ Finset.range (orderOf g), MonoidAlgebra.single (g ^ i) (1 : k)

variable (k) in
private def cyclicDiagNorm (g : G) : (Rep.leftRegular k G ⊗ Rep.leftRegular k G).V :=
  ∑ i ∈ Finset.range (orderOf g),
    MonoidAlgebra.single (g ^ i) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ i) (1 : k)

variable (k) in
private def cyclicDiagElem (g : G) (p q : ℕ) : (Rep.leftRegular k G ⊗ Rep.leftRegular k G).V :=
  if Even p then
    MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)
  else if Even q then
    MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single g (1 : k)
  else
    cyclicS k g

private lemma sum_range_filter_ne_add {M : Type*} [AddCommMonoid M] {n a : ℕ} (ha : a < n)
    (F : ℕ → M) :
    (∑ i ∈ (Finset.range n).filter (· ≠ a), F i) + F a = ∑ i ∈ Finset.range n, F i := by
  have h1 : ∑ i ∈ Finset.range n, F i =
      (∑ i ∈ (Finset.range n).filter (· = a), F i) + ∑ i ∈ (Finset.range n).filter (· ≠ a), F i :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h2 : (Finset.range n).filter (· = a) = {a} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ ha, h⟩⟩
  rw [h1, h2, Finset.sum_singleton, add_comm]

omit [Fintype G] in
private lemma sum_strictPairs_bot [Finite G] (g : G) :
    let n := orderOf g
    let f : ℕ × ℕ → (Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).V := fun p ↦
      MonoidAlgebra.single (g ^ p.1) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ p.2) (1 : k)
    (∑ p ∈ (strictPairs n).filter (fun p ↦ p.1 = 0), f p) + f (0, 0) =
      MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] cyclicNorm k g := by
  intro n f
  have hn : 0 < n := orderOf_pos g
  rw [cyclicNorm, TensorProduct.tmul_sum]
  have hsum : ∑ p ∈ (strictPairs n).filter (fun p ↦ p.1 = 0), f p =
      ∑ k' ∈ (Finset.range n).filter (· ≠ 0), f (0, k') := by
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨hp.1.1.2, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
    · intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_range] at hk'
      refine ⟨(0, k'), ?_, rfl⟩
      simp only [strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hn, hk'.1⟩, by omega⟩, trivial⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact congrArg f (Prod.ext hp.2 rfl)
  rw [hsum, sum_range_filter_ne_add hn (fun k' ↦ f (0, k'))]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [f]

omit [Fintype G] in
private lemma cyclicS_diag_shift [Finite G] (g : G) :
    ((Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).ρ g) (cyclicS k g) - cyclicS k g =
      cyclicNorm k g ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k) -
        MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] cyclicNorm k g := by
  let n := orderOf g
  have hn : 0 < n := orderOf_pos g
  let f : ℕ × ℕ → (Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).V := fun p ↦
    MonoidAlgebra.single (g ^ p.1) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ p.2) (1 : k)
  have hρ : ((Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).ρ g) (cyclicS k g) =
      ∑ p ∈ strictPairs n, f (p.1 + 1, p.2 + 1) := by
    unfold cyclicS
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change ((Rep.leftRegular k G).ρ g (MonoidAlgebra.single (g ^ p.1) (1 : k))) ⊗ₜ[k]
        ((Rep.leftRegular k G).ρ g (MonoidAlgebra.single (g ^ p.2) (1 : k))) = _
    rw [ρ_leftRegular_single, ρ_leftRegular_single, ← pow_succ', ← pow_succ']
  let sTop := (strictPairs n).filter fun p ↦ p.2 = n - 1
  let sMid := (strictPairs n).filter fun p ↦ p.2 ≠ n - 1
  let sBot := (strictPairs n).filter fun p ↦ p.1 = 0
  let sPos := (strictPairs n).filter fun p ↦ p.1 ≠ 0
  have hL : ∑ p ∈ strictPairs n, f (p.1 + 1, p.2 + 1) =
      (∑ p ∈ sTop, f (p.1 + 1, p.2 + 1)) + ∑ p ∈ sMid, f (p.1 + 1, p.2 + 1) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hR : ∑ p ∈ strictPairs n, f p = (∑ p ∈ sBot, f p) + ∑ p ∈ sPos, f p :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hmid : ∑ p ∈ sMid, f (p.1 + 1, p.2 + 1) = ∑ p ∈ sPos, f p := by
    refine Finset.sum_bij (fun p _ ↦ (p.1 + 1, p.2 + 1)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp
      simp only [sMid, sPos, strictPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hp ⊢
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Nat.succ.inj (congrArg Prod.fst h)) (Nat.succ.inj (congrArg Prod.snd h))
    · intro q hq
      simp only [sMid, sPos, strictPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hq ⊢
      refine ⟨(q.1 - 1, q.2 - 1), ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩
      exact Prod.ext (by omega) (by omega)
  have htop : (∑ p ∈ sTop, f (p.1 + 1, p.2 + 1)) + f (0, 0) =
      cyclicNorm k g ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k) := by
    rw [cyclicNorm, TensorProduct.sum_tmul]
    have hgn : g ^ n = 1 := pow_orderOf_eq_one g
    have hsum : ∑ p ∈ sTop, f (p.1 + 1, p.2 + 1) =
        ∑ k' ∈ (Finset.range n).filter (· ≠ 0), f (k', 0) := by
      refine Finset.sum_bij (fun p _ ↦ p.1 + 1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [sTop, strictPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp ⊢
        exact ⟨by omega, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [sTop, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (Nat.succ.inj h) (hp₁.2.trans hp₂.2.symm)
      · intro k' hk'
        simp only [Finset.mem_filter, Finset.mem_range] at hk'
        refine ⟨(k' - 1, n - 1), ?_, by omega⟩
        simp only [sTop, strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, trivial⟩
      · intro p hp
        simp only [sTop, Finset.mem_filter] at hp
        have h2 : p.2 + 1 = n := by omega
        simp only [f, h2, hgn, pow_zero]
    rw [hsum, sum_range_filter_ne_add hn (fun k' ↦ f (k', 0))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [f]
  have hbot : (∑ p ∈ sBot, f p) + f (0, 0) =
      MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] cyclicNorm k g := sum_strictPairs_bot g
  rw [hρ, show cyclicS k g = ∑ p ∈ strictPairs n, f p from rfl, hL, hR, hmid, ← htop, ← hbot]
  abel

omit [Fintype G] in
private lemma cyclicS_left_shift [Finite G] (g : G) :
    ((Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G)) ▷
        Rep.leftRegular k G).hom (cyclicS k g) =
      cyclicDiagNorm k g - MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] cyclicNorm k g := by
  let n := orderOf g
  have hn : 0 < n := orderOf_pos g
  let f : ℕ × ℕ → (Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).V := fun p ↦
    MonoidAlgebra.single (g ^ p.1) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ p.2) (1 : k)
  have hlhs : ((Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G)) ▷
      Rep.leftRegular k G).hom (cyclicS k g) =
      (∑ p ∈ strictPairs n, f (p.1 + 1, p.2)) - ∑ p ∈ strictPairs n, f p := by
    unfold cyclicS
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change TensorProduct.map ((Rep.applyAsHom (Rep.leftRegular k G) g -
      𝟙 (Rep.leftRegular k G)).hom.toLinearMap) LinearMap.id _ = _
    rw [TensorProduct.map_tmul]
    simp only [Rep.sub_hom, Representation.IntertwiningMap.coe_toLinearMap,
      Representation.IntertwiningMap.coe_sub, Pi.sub_apply, Rep.hom_id,
      Representation.IntertwiningMap.id_apply, LinearMap.id_apply, TensorProduct.sub_tmul]
    congr 1
    change ((Rep.leftRegular k G).ρ g (MonoidAlgebra.single (g ^ p.1) (1 : k))) ⊗ₜ[k] _ = _
    rw [ρ_leftRegular_single, ← pow_succ']
  let sAdj := (strictPairs n).filter fun p ↦ p.2 = p.1 + 1
  let sGap := (strictPairs n).filter fun p ↦ p.2 ≠ p.1 + 1
  let sBot := (strictPairs n).filter fun p ↦ p.1 = 0
  let sPos := (strictPairs n).filter fun p ↦ p.1 ≠ 0
  have hL : ∑ p ∈ strictPairs n, f (p.1 + 1, p.2) =
      (∑ p ∈ sAdj, f (p.1 + 1, p.2)) + ∑ p ∈ sGap, f (p.1 + 1, p.2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hR : ∑ p ∈ strictPairs n, f p = (∑ p ∈ sBot, f p) + ∑ p ∈ sPos, f p :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hgap : ∑ p ∈ sGap, f (p.1 + 1, p.2) = ∑ p ∈ sPos, f p := by
    refine Finset.sum_bij (fun p _ ↦ (p.1 + 1, p.2)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp
      simp only [sGap, sPos, strictPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hp ⊢
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Nat.succ.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
    · intro q hq
      simp only [sGap, sPos, strictPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hq ⊢
      refine ⟨(q.1 - 1, q.2), ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩
      exact Prod.ext (by omega) rfl
  have hadj : (∑ p ∈ sAdj, f (p.1 + 1, p.2)) + f (0, 0) = cyclicDiagNorm k g := by
    have hsum : ∑ p ∈ sAdj, f (p.1 + 1, p.2) =
        ∑ k' ∈ (Finset.range n).filter (· ≠ 0), f (k', k') := by
      refine Finset.sum_bij (fun p _ ↦ p.1 + 1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [sAdj, strictPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp ⊢
        exact ⟨by omega, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [sAdj, Finset.mem_filter] at hp₁ hp₂
        have h1 : p₁.1 = p₂.1 := Nat.succ.inj h
        exact Prod.ext h1 (hp₁.2.trans (h1 ▸ hp₂.2.symm))
      · intro k' hk'
        simp only [Finset.mem_filter, Finset.mem_range] at hk'
        refine ⟨(k' - 1, k'), ?_, by omega⟩
        simp only [sAdj, strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, hk'.1⟩, by omega⟩, by omega⟩
      · intro p hp
        simp only [sAdj, Finset.mem_filter] at hp
        rw [hp.2]
    rw [hsum, sum_range_filter_ne_add hn (fun k' ↦ f (k', k'))]
    rfl
  have hbot : (∑ p ∈ sBot, f p) + f (0, 0) =
      MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] cyclicNorm k g := sum_strictPairs_bot g
  rw [hlhs, hL, hR, hgap, ← hadj, ← hbot]
  abel

omit [Fintype G] in
private lemma cyclicS_right_shift [Finite G] (g : G) :
    -((Rep.leftRegular k G ◁
        (Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G))).hom (cyclicS k g)) =
      (∑ i ∈ Finset.range (orderOf g),
          MonoidAlgebra.single (g ^ i) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ (i + 1)) (1 : k)) -
        cyclicNorm k g ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k) := by
  let n := orderOf g
  have hn : 0 < n := orderOf_pos g
  let f : ℕ × ℕ → (Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).V := fun p ↦
    MonoidAlgebra.single (g ^ p.1) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (g ^ p.2) (1 : k)
  have hlhs : ((Rep.leftRegular k G ◁
      (Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G))).hom (cyclicS k g)) =
      (∑ p ∈ strictPairs n, f (p.1, p.2 + 1)) - ∑ p ∈ strictPairs n, f p := by
    unfold cyclicS
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change TensorProduct.map LinearMap.id ((Rep.applyAsHom (Rep.leftRegular k G) g -
      𝟙 (Rep.leftRegular k G)).hom.toLinearMap) _ = _
    rw [TensorProduct.map_tmul]
    simp only [Rep.sub_hom, Representation.IntertwiningMap.coe_toLinearMap,
      Representation.IntertwiningMap.coe_sub, Pi.sub_apply, Rep.hom_id,
      Representation.IntertwiningMap.id_apply, LinearMap.id_apply, TensorProduct.tmul_sub]
    congr 1
    change _ ⊗ₜ[k] ((Rep.leftRegular k G).ρ g (MonoidAlgebra.single (g ^ p.2) (1 : k))) = _
    rw [ρ_leftRegular_single, ← pow_succ']
  let sTop := (strictPairs n).filter fun p ↦ p.2 = n - 1
  let sMid := (strictPairs n).filter fun p ↦ p.2 ≠ n - 1
  let sAdj := (strictPairs n).filter fun p ↦ p.2 = p.1 + 1
  let sGap := (strictPairs n).filter fun p ↦ p.2 ≠ p.1 + 1
  have hL : ∑ p ∈ strictPairs n, f (p.1, p.2 + 1) =
      (∑ p ∈ sTop, f (p.1, p.2 + 1)) + ∑ p ∈ sMid, f (p.1, p.2 + 1) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hR : ∑ p ∈ strictPairs n, f p = (∑ p ∈ sAdj, f p) + ∑ p ∈ sGap, f p :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hmid : ∑ p ∈ sMid, f (p.1, p.2 + 1) = ∑ p ∈ sGap, f p := by
    refine Finset.sum_bij (fun p _ ↦ (p.1, p.2 + 1)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp
      simp only [sMid, sGap, strictPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hp ⊢
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)
    · intro q hq
      simp only [sMid, sGap, strictPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hq ⊢
      refine ⟨(q.1, q.2 - 1), ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩
      exact Prod.ext rfl (by omega)
  have hgn : g ^ n = 1 := pow_orderOf_eq_one g
  have htop : (∑ p ∈ sTop, f (p.1, p.2 + 1)) + f (n - 1, 0) =
      cyclicNorm k g ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k) := by
    rw [cyclicNorm, TensorProduct.sum_tmul]
    have hsum : ∑ p ∈ sTop, f (p.1, p.2 + 1) =
        ∑ k' ∈ (Finset.range n).filter (· ≠ n - 1), f (k', 0) := by
      refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [sTop, strictPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp ⊢
        exact ⟨hp.1.1.1, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [sTop, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
      · intro k' hk'
        simp only [Finset.mem_filter, Finset.mem_range] at hk'
        refine ⟨(k', n - 1), ?_, rfl⟩
        simp only [sTop, strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨hk'.1, by omega⟩, by omega⟩, trivial⟩
      · intro p hp
        simp only [sTop, Finset.mem_filter] at hp
        have h2 : p.2 + 1 = n := by omega
        simp only [f, h2, hgn, pow_zero]
    rw [hsum, sum_range_filter_ne_add (by omega : n - 1 < n) (fun k' ↦ f (k', 0))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [f]
  have hadj : (∑ p ∈ sAdj, f p) + f (n - 1, 0) =
      ∑ i ∈ Finset.range n, f (i, i + 1) := by
    have hsum : ∑ p ∈ sAdj, f p =
        ∑ k' ∈ (Finset.range n).filter (· ≠ n - 1), f (k', k' + 1) := by
      refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [sAdj, strictPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp ⊢
        exact ⟨hp.1.1.1, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [sAdj, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans (h ▸ hp₂.2.symm))
      · intro k' hk'
        simp only [Finset.mem_filter, Finset.mem_range] at hk'
        refine ⟨(k', k' + 1), ?_, rfl⟩
        simp only [sAdj, strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨hk'.1, by omega⟩, by omega⟩, trivial⟩
      · intro p hp
        simp only [sAdj, Finset.mem_filter] at hp
        exact congrArg f (Prod.ext rfl hp.2)
    have hlast : f (n - 1, n - 1 + 1) = f (n - 1, 0) := by
      have h2 : n - 1 + 1 = n := by omega
      simp only [f, h2, hgn, pow_zero]
    rw [hsum, ← hlast, sum_range_filter_ne_add (by omega : n - 1 < n) (fun k' ↦ f (k', k' + 1))]
  rw [hlhs, hL, hR, hmid, ← htop, ← hadj]
  abel

variable (k) in
private def cyclicDiagonalF (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (m : ℕ) :
    (Rep.FiniteCyclicGroup.resolution k g hg).complex.X m ⟶
      (HomologicalComplex.tensorObj (Rep.FiniteCyclicGroup.resolution k g hg).complex
        (Rep.FiniteCyclicGroup.resolution k g hg).complex).X m :=
  let P := (Rep.FiniteCyclicGroup.resolution k g hg).complex
  Rep.leftRegularHom _ <|
    ∑ p : Fin (m + 1),
      (ιTensorObj P P p.val (m - p.val) m (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
        (cyclicDiagElem k g p.val (m - p.val))

private lemma cyclicRes_d_even (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (m : ℕ)
    (hm : Even (m + 1)) :
    (Rep.FiniteCyclicGroup.resolution k g hg).complex.d (m + 1) m =
      (Rep.leftRegular k G).norm.asHom := by
  simp [Rep.FiniteCyclicGroup.resolution, Rep.FiniteCyclicGroup.chainComplexFunctor,
    HomologicalComplex.alternatingConst, hm]

private lemma cyclicRes_d_odd (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (m : ℕ)
    (hm : ¬ Even (m + 1)) :
    (Rep.FiniteCyclicGroup.resolution k g hg).complex.d (m + 1) m =
      Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G) := by
  simp [Rep.FiniteCyclicGroup.resolution, Rep.FiniteCyclicGroup.chainComplexFunctor,
    HomologicalComplex.alternatingConst, hm]

private lemma cyclicDiagonalF_hom_single (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (m : ℕ)
    (a : G) :
    let P := (Rep.FiniteCyclicGroup.resolution k g hg).complex
    (cyclicDiagonalF k g hg m).hom (MonoidAlgebra.single a (1 : k)) =
      ∑ p : Fin (m + 1),
        (ιTensorObj P P p.val (m - p.val) m
          (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          (((Rep.leftRegular k G ⊗ Rep.leftRegular k G).ρ a)
            (cyclicDiagElem k g p.val (m - p.val))) := by
  intro P
  change ((Rep.leftRegularHom ((HomologicalComplex.tensorObj P P).X m) _).hom
    (MonoidAlgebra.single a (1 : k))) = _
  rw [Rep.leftRegularHom_hom_single, one_smul, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ (Rep.hom_comm_apply _ a _).symm

private lemma cyclicRes_d_whiskerRight (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (i j : ℕ)
    (z : (Rep.leftRegular k G ⊗ Rep.leftRegular k G).V) :
    let P := (Rep.FiniteCyclicGroup.resolution k g hg).complex
    (P.d (i + 1) i ▷ P.X j).hom z =
      (if Even (i + 1) then
        ((Rep.leftRegular k G).norm.asHom ▷ Rep.leftRegular k G).hom z
      else
        (((Rep.leftRegular k G).applyAsHom g - 𝟙 (Rep.leftRegular k G)) ▷
          Rep.leftRegular k G).hom z) := by
  intro P
  by_cases hi : Even (i + 1)
  · simp only [hi, ↓reduceIte]
    exact congrArg (fun φ : Rep.leftRegular k G ⟶ Rep.leftRegular k G ↦
      (φ ▷ Rep.leftRegular k G).hom z) (cyclicRes_d_even g hg i hi)
  · simp only [hi, ↓reduceIte]
    exact congrArg (fun φ : Rep.leftRegular k G ⟶ Rep.leftRegular k G ↦
      (φ ▷ Rep.leftRegular k G).hom z) (cyclicRes_d_odd g hg i hi)

private lemma cyclicRes_d_whiskerLeft (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (i j : ℕ)
    (z : (Rep.leftRegular k G ⊗ Rep.leftRegular k G).V) :
    let P := (Rep.FiniteCyclicGroup.resolution k g hg).complex
    (P.X i ◁ P.d (j + 1) j).hom z =
      (if Even (j + 1) then
        (Rep.leftRegular k G ◁ (Rep.leftRegular k G).norm.asHom).hom z
      else
        (Rep.leftRegular k G ◁
          ((Rep.leftRegular k G).applyAsHom g - 𝟙 (Rep.leftRegular k G))).hom z) := by
  intro P
  by_cases hj : Even (j + 1)
  · simp only [hj, ↓reduceIte]
    exact congrArg (fun φ : Rep.leftRegular k G ⟶ Rep.leftRegular k G ↦
      (Rep.leftRegular k G ◁ φ).hom z) (cyclicRes_d_even g hg j hj)
  · simp only [hj, ↓reduceIte]
    exact congrArg (fun φ : Rep.leftRegular k G ⟶ Rep.leftRegular k G ↦
      (Rep.leftRegular k G ◁ φ).hom z) (cyclicRes_d_odd g hg j hj)

private lemma cyclicDiagonalF_comm (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (m : ℕ) :
    (Rep.FiniteCyclicGroup.resolution k g hg).complex.d (m + 1) m ≫
        cyclicDiagonalF k g hg m =
      cyclicDiagonalF k g hg (m + 1) ≫
        (HomologicalComplex.tensorObj (Rep.FiniteCyclicGroup.resolution k g hg).complex
          (Rep.FiniteCyclicGroup.resolution k g hg).complex).d (m + 1) m := by
  let P := (Rep.FiniteCyclicGroup.resolution k g hg).complex
  let T := HomologicalComplex.tensorObj P P
  apply (Rep.leftRegularHomEquiv _).injective
  change (cyclicDiagonalF k g hg m).hom
      ((P.d (m + 1) m).hom (MonoidAlgebra.single (1 : G) (1 : k))) =
    (T.d (m + 1) m).hom
      ((cyclicDiagonalF k g hg (m + 1)).hom (MonoidAlgebra.single (1 : G) (1 : k)))
  have heval_rhs : (cyclicDiagonalF k g hg (m + 1)).hom (MonoidAlgebra.single (1 : G) (1 : k)) =
      ∑ p : Fin (m + 2),
        (ιTensorObj P P p.val (m + 1 - p.val) (m + 1)
          (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          (cyclicDiagElem k g p.val (m + 1 - p.val)) :=
    (Rep.leftRegularHomEquiv (T.X (m + 1))).apply_symm_apply _
  rw [heval_rhs, map_sum]
  have hd_eq : T.d (m + 1) m =
      HomologicalComplex.mapBifunctor.D₁ P P (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (m + 1) m +
      HomologicalComplex.mapBifunctor.D₂ P P (curriedTensor (Rep k G))
        (ComplexShape.down ℕ) (m + 1) m :=
    HomologicalComplex.mapBifunctor.d_eq _ _ _ _ (m + 1) m
  have hD_term : ∀ (p q : ℕ) (hpq : p + q = m + 1) (z : (P.X p ⊗ P.X q : Rep k G).V),
      (T.d (m + 1) m).hom ((ιTensorObj P P p q (m + 1) hpq).hom z) =
        (if hp : 0 < p then
          (ιTensorObj P P (p - 1) q m (by omega)).hom ((P.d p (p - 1) ▷ P.X q).hom z)
        else 0) +
        (if hq : 0 < q then
          ((-1 : ℤ) ^ p) •
            (ιTensorObj P P p (q - 1) m (by omega)).hom ((P.X p ◁ P.d q (q - 1)).hom z)
        else 0) := fun p q hpq z ↦ by
    have hcomp : ιTensorObj P P p q (m + 1) hpq ≫ T.d (m + 1) m =
        (if hp : 0 < p then
          (P.d p (p - 1) ▷ P.X q) ≫ ιTensorObj P P (p - 1) q m (by omega)
        else 0) +
        (if hq : 0 < q then
          ((-1 : ℤ) ^ p) • ((P.X p ◁ P.d q (q - 1)) ≫ ιTensorObj P P p (q - 1) m (by omega))
        else 0) := by
      rw [hd_eq, Preadditive.comp_add]
      congr 1
      · rcases p with _ | p'
        · simp only [lt_self_iff_false, ↓reduceDIte]
          have hq : q = m + 1 := by omega
          subst hq
          exact ChainComplex.ιTensorObj_D₁_zero P P m
        · simp only [Nat.succ_pos, ↓reduceDIte]
          exact ChainComplex.ιTensorObj_D₁_succ P P p' q m hpq
      · rcases q with _ | q'
        · simp only [lt_self_iff_false, ↓reduceDIte]
          have hp : p = m + 1 := by omega
          subst hp
          exact ChainComplex.ιTensorObj_D₂_zero P P m
        · simp only [Nat.succ_pos, ↓reduceDIte]
          exact ChainComplex.ιTensorObj_D₂_succ P P p q' m hpq
    have hev := congrArg (fun φ ↦ φ.hom z) hcomp
    refine hev.trans ?_
    rw [Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply]
    congr 1
    · split_ifs <;> rfl
    · split_ifs with hq
      · simp [Rep.zsmul_hom]
      · rfl
  have hRHS_reidx :
      (∑ p : Fin (m + 2), (T.d (m + 1) m).hom
        ((ιTensorObj P P p.val (m + 1 - p.val) (m + 1)
          (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          (cyclicDiagElem k g p.val (m + 1 - p.val)))) =
      ∑ p : Fin (m + 1),
        (ιTensorObj P P p.val (m - p.val) m (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          ((P.d (p.val + 1) p.val ▷ P.X (m - p.val)).hom
            (cyclicDiagElem k g (p.val + 1) (m - p.val)) +
          ((-1 : ℤ) ^ p.val) •
            (P.X p.val ◁ P.d (m - p.val + 1) (m - p.val)).hom
              (cyclicDiagElem k g p.val (m - p.val + 1))) := by
    have hsplit_sum :
        (∑ p : Fin (m + 2), (T.d (m + 1) m).hom
          ((ιTensorObj P P p.val (m + 1 - p.val) (m + 1)
            (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
            (cyclicDiagElem k g p.val (m + 1 - p.val)))) =
        (∑ p : Fin (m + 2),
          if hp : 0 < p.val then
            (ιTensorObj P P (p.val - 1) (m + 1 - p.val) m (by omega)).hom
              ((P.d p.val (p.val - 1) ▷ P.X (m + 1 - p.val)).hom
                (cyclicDiagElem k g p.val (m + 1 - p.val)))
          else 0) +
        (∑ p : Fin (m + 2),
          if hq : 0 < m + 1 - p.val then
            ((-1 : ℤ) ^ p.val) •
              (ιTensorObj P P p.val (m + 1 - p.val - 1) m (by omega)).hom
                ((P.X p.val ◁ P.d (m + 1 - p.val) (m + 1 - p.val - 1)).hom
                  (cyclicDiagElem k g p.val (m + 1 - p.val)))
          else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ hD_term p.val (m + 1 - p.val) _ _
    rw [hsplit_sum]
    have h1 : (∑ p : Fin (m + 2),
          if hp : 0 < p.val then
            (ιTensorObj P P (p.val - 1) (m + 1 - p.val) m (by omega)).hom
              ((P.d p.val (p.val - 1) ▷ P.X (m + 1 - p.val)).hom
                (cyclicDiagElem k g p.val (m + 1 - p.val)))
          else 0) =
        ∑ p : Fin (m + 1),
          (ιTensorObj P P p.val (m - p.val) m (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
            ((P.d (p.val + 1) p.val ▷ P.X (m - p.val)).hom
              (cyclicDiagElem k g (p.val + 1) (m - p.val))) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hpos : 0 < p.succ.val := Nat.succ_pos _
      simp only [hpos, ↓reduceDIte]
      have hcast : ∀ (a b : ℕ) (_ha : a = p.val) (_hb : b = m - p.val) (hab : a + b = m),
          (ιTensorObj P P a b m hab).hom
            ((P.d (a + 1) a ▷ P.X b).hom (cyclicDiagElem k g (a + 1) b)) =
          (ιTensorObj P P p.val (m - p.val) m
            (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
            ((P.d (p.val + 1) p.val ▷ P.X (m - p.val)).hom
              (cyclicDiagElem k g (p.val + 1) (m - p.val))) := by
        rintro _ _ rfl rfl hab; rfl
      exact hcast (p.succ.val - 1) (m + 1 - p.succ.val) rfl (Nat.succ_sub_succ m p.val) _
    have h2 : (∑ p : Fin (m + 2),
          if hq : 0 < m + 1 - p.val then
            ((-1 : ℤ) ^ p.val) •
              (ιTensorObj P P p.val (m + 1 - p.val - 1) m (by omega)).hom
                ((P.X p.val ◁ P.d (m + 1 - p.val) (m + 1 - p.val - 1)).hom
                  (cyclicDiagElem k g p.val (m + 1 - p.val)))
          else 0) =
        ∑ p : Fin (m + 1),
          ((-1 : ℤ) ^ p.val) •
            (ιTensorObj P P p.val (m - p.val) m (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
              ((P.X p.val ◁ P.d (m - p.val + 1) (m - p.val)).hom
                (cyclicDiagElem k g p.val (m - p.val + 1))) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.sub_self, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hpos : 0 < m + 1 - p.castSucc.val := by have := p.isLt; simp; omega
      simp only [hpos, ↓reduceDIte]
      have _hcast : ∀ (q : ℕ) (_hq : q = m - p.val) (hpq : p.val + q = m),
          ((-1 : ℤ) ^ p.val) • (ιTensorObj P P p.val q m hpq).hom
            ((P.X p.val ◁ P.d (q + 1) q).hom (cyclicDiagElem k g p.val (q + 1))) =
          ((-1 : ℤ) ^ p.val) •
            (ιTensorObj P P p.val (m - p.val) m
              (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
              ((P.X p.val ◁ P.d (m - p.val + 1) (m - p.val)).hom
                (cyclicDiagElem k g p.val (m - p.val + 1))) := by
        rintro _ rfl hpq; rfl
      have hsub1 : m + 1 - p.castSucc.val - 1 = m - p.val := by
        have := p.isLt; simp; omega
      have hsub2 : m + 1 - p.castSucc.val = (m + 1 - p.castSucc.val - 1) + 1 := by
        have := p.isLt; simp; omega
      have hcast' : ∀ (q₁ q₀ : ℕ) (_h10 : q₁ = q₀ + 1) (_hq : q₀ = m - p.val)
          (hpq : p.val + q₀ = m),
          ((-1 : ℤ) ^ p.val) • (ιTensorObj P P p.val q₀ m hpq).hom
            ((P.X p.val ◁ P.d q₁ q₀).hom (cyclicDiagElem k g p.val q₁)) =
          ((-1 : ℤ) ^ p.val) •
            (ιTensorObj P P p.val (m - p.val) m
              (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
              ((P.X p.val ◁ P.d (m - p.val + 1) (m - p.val)).hom
                (cyclicDiagElem k g p.val (m - p.val + 1))) := by
        rintro _ _ rfl rfl hpq; rfl
      exact hcast' (m + 1 - p.castSucc.val) (m + 1 - p.castSucc.val - 1) hsub2 hsub1 _
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_add, map_zsmul]
  rw [hRHS_reidx]
  by_cases hm : Even (m + 1)
  · have hd_val : (P.d (m + 1) m).hom (MonoidAlgebra.single (1 : G) (1 : k)) =
        ∑ i ∈ Finset.range (orderOf g), MonoidAlgebra.single (g ^ i) (1 : k) := by
      have h1 : P.d (m + 1) m = (Rep.leftRegular k G).norm.asHom := cyclicRes_d_even g hg m hm
      exact (congrArg (fun φ : Rep.leftRegular k G ⟶ Rep.leftRegular k G ↦
          φ.hom (MonoidAlgebra.single (1 : G) (1 : k))) h1).trans
        (norm_leftRegular_single g hg 1)
    have hLsum : (cyclicDiagonalF k g hg m).hom
        ((P.d (m + 1) m).hom (MonoidAlgebra.single (1 : G) (1 : k))) =
        ∑ p : Fin (m + 1),
          (ιTensorObj P P p.val (m - p.val) m (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
            (∑ i ∈ Finset.range (orderOf g),
              ((Rep.leftRegular k G ⊗ Rep.leftRegular k G).ρ (g ^ i))
                (cyclicDiagElem k g p.val (m - p.val))) := by
      have hmap : (cyclicDiagonalF k g hg m).hom
          ((P.d (m + 1) m).hom (MonoidAlgebra.single (1 : G) (1 : k))) =
          ∑ i ∈ Finset.range (orderOf g),
            (cyclicDiagonalF k g hg m).hom (MonoidAlgebra.single (g ^ i) (1 : k)) := by
        rw [hd_val]
        exact map_sum (cyclicDiagonalF k g hg m).hom
          (fun i ↦ (MonoidAlgebra.single (g ^ i) (1 : k) : (Rep.leftRegular k G).V)) _
      rw [hmap, Finset.sum_congr rfl fun i _ ↦ cyclicDiagonalF_hom_single g hg m (g ^ i),
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ (map_sum _ _ _).symm
    rw [hLsum]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
    have hsum_odd : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hm)
    rw [cyclicRes_d_whiskerRight g hg p.val (m - p.val),
      cyclicRes_d_whiskerLeft g hg p.val (m - p.val)]
    change (∑ i ∈ Finset.range (orderOf g),
        ((Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).ρ (g ^ i))
          (cyclicDiagElem k g p.val (m - p.val)) :
          (Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).V) =
      (_ : (Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).V) +
        (-1 : ℤ) ^ p.val • (_ : (Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).V)
    by_cases hp : Even p.val
    · have hq : ¬ Even (m - p.val) := by
        have hadd : p.val + (m - p.val) = m := Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)
        rcases hp with ⟨a, ha⟩; rcases hsum_odd with ⟨c, hc⟩
        intro ⟨b, hb⟩; omega
      have hp1 : ¬ Even (p.val + 1) := Nat.even_add_one.not_left.mpr hp
      have hq1 : Even (m - p.val + 1) := Nat.even_add_one.mpr hq
      simp only [cyclicDiagElem, hp, hq, hp1, hq1, ↓reduceIte]
      rw [hp.neg_one_pow, one_zsmul]
      rw [cyclicS_left_shift g]
      have h2 : (Rep.leftRegular k G ◁ (Rep.leftRegular k G).norm.asHom).hom
          (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)) =
          MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] cyclicNorm k g := by
        change TensorProduct.map LinearMap.id (Rep.leftRegular k G).norm.asHom.hom.toLinearMap _ = _
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        exact congrArg (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] ·)
          (norm_leftRegular_single g hg 1)
      have hL : ∑ i ∈ Finset.range (orderOf g),
          ((Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).ρ (g ^ i))
            (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)) =
          cyclicDiagNorm k g := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ((Rep.leftRegular k G).ρ (g ^ i) (MonoidAlgebra.single 1 1)) ⊗ₜ[k]
          ((Rep.leftRegular k G).ρ (g ^ i) (MonoidAlgebra.single 1 1)) = _
        rw [ρ_leftRegular_single, mul_one]
      rw [h2, hL, sub_add_cancel]
    · have hq : Even (m - p.val) := by
        have hadd : p.val + (m - p.val) = m := Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)
        rcases Nat.not_even_iff_odd.mp hp with ⟨a, ha⟩; rcases hsum_odd with ⟨c, hc⟩
        exact ⟨c - a, by omega⟩
      have hp1 : Even (p.val + 1) := Nat.even_add_one.mpr hp
      have hq1 : ¬ Even (m - p.val + 1) := Nat.even_add_one.not_left.mpr hq
      simp only [cyclicDiagElem, hp, hq, hp1, hq1, ↓reduceIte]
      rw [(Nat.not_even_iff_odd.mp hp).neg_one_pow, neg_one_zsmul]
      rw [cyclicS_right_shift g]
      have h1 : ((Rep.leftRegular k G).norm.asHom ▷ Rep.leftRegular k G).hom
          (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)) =
          cyclicNorm k g ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k) := by
        change TensorProduct.map (Rep.leftRegular k G).norm.asHom.hom.toLinearMap LinearMap.id _ = _
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        exact congrArg (· ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k))
          (norm_leftRegular_single g hg 1)
      have hL : ∑ i ∈ Finset.range (orderOf g),
          ((Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).ρ (g ^ i))
            (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single g (1 : k)) =
          ∑ i ∈ Finset.range (orderOf g),
            MonoidAlgebra.single (g ^ i) (1 : k) ⊗ₜ[k]
              MonoidAlgebra.single (g ^ (i + 1)) (1 : k) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ((Rep.leftRegular k G).ρ (g ^ i) (MonoidAlgebra.single 1 1)) ⊗ₜ[k]
          ((Rep.leftRegular k G).ρ (g ^ i) (MonoidAlgebra.single g 1)) = _
        rw [ρ_leftRegular_single, ρ_leftRegular_single, mul_one, ← pow_succ]
      rw [h1, hL]
      abel
  · have hd_val : (P.d (m + 1) m).hom (MonoidAlgebra.single (1 : G) (1 : k)) =
        MonoidAlgebra.single g (1 : k) - MonoidAlgebra.single (1 : G) (1 : k) := by
      have h1 : (P.d (m + 1) m).hom (MonoidAlgebra.single (1 : G) (1 : k)) =
          (Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G)).hom
            (MonoidAlgebra.single (1 : G) (1 : k)) :=
        congrArg (fun φ : Rep.leftRegular k G ⟶ Rep.leftRegular k G ↦
          φ.hom (MonoidAlgebra.single (1 : G) (1 : k))) (cyclicRes_d_odd g hg m hm)
      rw [h1]
      change (Rep.leftRegular k G).ρ g (MonoidAlgebra.single (1 : G) (1 : k)) -
        MonoidAlgebra.single (1 : G) (1 : k) = _
      rw [ρ_leftRegular_single, mul_one]
    have hLsub : (cyclicDiagonalF k g hg m).hom
        ((P.d (m + 1) m).hom (MonoidAlgebra.single (1 : G) (1 : k))) =
        ∑ p : Fin (m + 1),
          (ιTensorObj P P p.val (m - p.val) m (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
            (((Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).ρ g)
              (cyclicDiagElem k g p.val (m - p.val)) -
              cyclicDiagElem k g p.val (m - p.val)) := by
      have hsub : (cyclicDiagonalF k g hg m).hom
          ((P.d (m + 1) m).hom (MonoidAlgebra.single (1 : G) (1 : k))) =
          (cyclicDiagonalF k g hg m).hom (MonoidAlgebra.single g (1 : k)) -
            (cyclicDiagonalF k g hg m).hom (MonoidAlgebra.single (1 : G) (1 : k)) := by
        rw [hd_val]
        exact map_sub (cyclicDiagonalF k g hg m).hom
          (MonoidAlgebra.single g (1 : k) : (Rep.leftRegular k G).V)
          (MonoidAlgebra.single (1 : G) (1 : k) : (Rep.leftRegular k G).V)
      rw [hsub, cyclicDiagonalF_hom_single g hg m g, cyclicDiagonalF_hom_single g hg m 1,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_one, one_apply_eq_self]
      exact (map_sub (ιTensorObj P P p.val (m - p.val) m
        (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom _ _).symm
    rw [hLsub]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
    have hsum_even : Even m := Nat.even_add_one.not_left.mp hm
    rw [cyclicRes_d_whiskerRight g hg p.val (m - p.val),
      cyclicRes_d_whiskerLeft g hg p.val (m - p.val)]
    change (((Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).ρ g)
          (cyclicDiagElem k g p.val (m - p.val)) -
        cyclicDiagElem k g p.val (m - p.val) :
          (Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).V) =
      (_ : (Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).V) +
        (-1 : ℤ) ^ p.val • (_ : (Rep.leftRegular k G ⊗ Rep.leftRegular k G : Rep k G).V)
    by_cases hp : Even p.val
    · have hq : Even (m - p.val) := by
        have hadd : p.val + (m - p.val) = m := Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)
        rcases hp with ⟨a, ha⟩; rcases hsum_even with ⟨c, hc⟩
        exact ⟨c - a, by omega⟩
      have hp1 : ¬ Even (p.val + 1) := Nat.even_add_one.not_left.mpr hp
      have hq1 : ¬ Even (m - p.val + 1) := Nat.even_add_one.not_left.mpr hq
      simp only [cyclicDiagElem, hp, hq, hp1, hq1, ↓reduceIte]
      rw [hp.neg_one_pow, one_zsmul]
      have h1 : (((Rep.leftRegular k G).applyAsHom g - 𝟙 (Rep.leftRegular k G)) ▷
            Rep.leftRegular k G).hom
          (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single g (1 : k)) =
          (MonoidAlgebra.single g (1 : k) - MonoidAlgebra.single (1 : G) (1 : k)) ⊗ₜ[k]
            MonoidAlgebra.single g (1 : k) := by
        change TensorProduct.map
          ((Rep.leftRegular k G).applyAsHom g - 𝟙 (Rep.leftRegular k G)).hom.toLinearMap
          LinearMap.id _ = _
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        change ((Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 1) -
          MonoidAlgebra.single 1 1) ⊗ₜ[k] _ = _
        rw [ρ_leftRegular_single, mul_one]
      have h2 : (Rep.leftRegular k G ◁
            ((Rep.leftRegular k G).applyAsHom g - 𝟙 (Rep.leftRegular k G))).hom
          (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)) =
          MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k]
            (MonoidAlgebra.single g (1 : k) - MonoidAlgebra.single (1 : G) (1 : k)) := by
        change TensorProduct.map LinearMap.id
          ((Rep.leftRegular k G).applyAsHom g - 𝟙 (Rep.leftRegular k G)).hom.toLinearMap _ = _
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        change _ ⊗ₜ[k] ((Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 1) -
          MonoidAlgebra.single 1 1) = _
        rw [ρ_leftRegular_single, mul_one]
      rw [h1, h2]
      change ((Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 1)) ⊗ₜ[k]
            ((Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 1)) -
          MonoidAlgebra.single 1 1 ⊗ₜ[k] MonoidAlgebra.single 1 1 = _
      rw [ρ_leftRegular_single, mul_one, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    · have hq : ¬ Even (m - p.val) := by
        have hadd : p.val + (m - p.val) = m := Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)
        rcases Nat.not_even_iff_odd.mp hp with ⟨a, ha⟩; rcases hsum_even with ⟨c, hc⟩
        intro ⟨b, hb⟩; omega
      have hp1 : Even (p.val + 1) := Nat.even_add_one.mpr hp
      have hq1 : Even (m - p.val + 1) := Nat.even_add_one.mpr hq
      simp only [cyclicDiagElem, hp, hq, hp1, hq1, ↓reduceIte]
      rw [(Nat.not_even_iff_odd.mp hp).neg_one_pow, neg_one_zsmul]
      rw [cyclicS_diag_shift g]
      have h1 : ((Rep.leftRegular k G).norm.asHom ▷ Rep.leftRegular k G).hom
          (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)) =
          cyclicNorm k g ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k) := by
        change TensorProduct.map (Rep.leftRegular k G).norm.asHom.hom.toLinearMap LinearMap.id _ = _
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        exact congrArg (· ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k))
          (norm_leftRegular_single g hg 1)
      have h2 : (Rep.leftRegular k G ◁ (Rep.leftRegular k G).norm.asHom).hom
          (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single g (1 : k)) =
          MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] cyclicNorm k g := by
        change TensorProduct.map LinearMap.id (Rep.leftRegular k G).norm.asHom.hom.toLinearMap _ = _
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        exact congrArg (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] ·)
          (norm_leftRegular_single g hg g)
      rw [h1, h2, sub_eq_add_neg]

variable (k) in
/-- **Brown's 4-Case Periodic Diagonal** on `Rep.FiniteCyclicGroup.resolution k g hg`. -/
def cyclicDiagonal (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (Rep.FiniteCyclicGroup.resolution k g hg).complex ⟶
      HomologicalComplex.tensorObj (Rep.FiniteCyclicGroup.resolution k g hg).complex
        (Rep.FiniteCyclicGroup.resolution k g hg).complex where
  f := cyclicDiagonalF k g hg
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    exact (cyclicDiagonalF_comm g hg j).symm

private lemma cyclicDiagonal_f_zero_comp_aug (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (cyclicDiagonal k g hg).f 0 ≫
      HomologicalComplex.mapBifunctorDesc (fun p q h ↦
        have hp : p = 0 := by have hpq : p + q = 0 := h; omega
        have hq : q = 0 := by have hpq : p + q = 0 := h; omega
        (((Rep.FiniteCyclicGroup.resolution k g hg).complex.XIsoOfEq hp).hom ⊗ₘ
          ((Rep.FiniteCyclicGroup.resolution k g hg).complex.XIsoOfEq hq).hom) ≫
          (((Rep.FiniteCyclicGroup.resolution k g hg).π.f 0 :
              (Rep.FiniteCyclicGroup.resolution k g hg).complex.X 0 ⟶ Rep.trivial k G k) ⊗ₘ
            ((Rep.FiniteCyclicGroup.resolution k g hg).π.f 0 :
              (Rep.FiniteCyclicGroup.resolution k g hg).complex.X 0 ⟶ Rep.trivial k G k)) ≫
          trivialPairing k G) =
      ((Rep.FiniteCyclicGroup.resolution k g hg).π.f 0 :
        (Rep.FiniteCyclicGroup.resolution k g hg).complex.X 0 ⟶ Rep.trivial k G k) := by
  let P := Rep.FiniteCyclicGroup.resolution k g hg
  let T := Rep.trivial k G k
  let π0 : P.complex.X 0 ⟶ T := P.π.f 0
  let augDesc : (HomologicalComplex.tensorObj P.complex P.complex).X 0 ⟶ T :=
    HomologicalComplex.mapBifunctorDesc fun p q h ↦
      have hp : p = 0 := by have hpq : p + q = 0 := h; omega
      have hq : q = 0 := by have hpq : p + q = 0 := h; omega
      ((P.complex.XIsoOfEq hp).hom ⊗ₘ (P.complex.XIsoOfEq hq).hom) ≫
        (π0 ⊗ₘ π0) ≫ trivialPairing k G
  apply (Rep.leftRegularHomEquiv T).injective
  have hcomp : ιTensorObj P.complex P.complex 0 0 0 rfl ≫ augDesc =
      (π0 ⊗ₘ π0) ≫ trivialPairing k G := by
    dsimp only [augDesc]
    rw [HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      tensorHom_id, id_whiskerRight]
    exact Category.id_comp _
  have hπ1 : π0.hom (MonoidAlgebra.single (1 : G) (1 : k)) = 1 :=
    (Rep.leftRegularHomEquiv T).apply_symm_apply (1 : k)
  have hd0 : ((cyclicDiagonal k g hg).f 0).hom (MonoidAlgebra.single (1 : G) (1 : k)) =
      (ιTensorObj P.complex P.complex 0 0 0 rfl).hom
        (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)) := by
    have h1 : ((cyclicDiagonal k g hg).f 0).hom (MonoidAlgebra.single (1 : G) (1 : k)) =
        ∑ p : Fin 1, (ιTensorObj P.complex P.complex p.val (0 - p.val) 0
          (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          (cyclicDiagElem k g p.val (0 - p.val)) :=
      (Rep.leftRegularHomEquiv
        ((HomologicalComplex.tensorObj P.complex P.complex).X 0)).apply_symm_apply _
    rw [h1, Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.sub_zero, cyclicDiagElem, Even.zero, ↓reduceIte]
    rfl
  change augDesc.hom (((cyclicDiagonal k g hg).f 0).hom (MonoidAlgebra.single (1 : G) (1 : k))) =
    π0.hom (MonoidAlgebra.single (1 : G) (1 : k))
  rw [hd0, hπ1]
  have hev := congrArg (fun φ ↦ φ.hom (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k]
    MonoidAlgebra.single (1 : G) (1 : k))) hcomp
  change (ιTensorObj P.complex P.complex 0 0 0 rfl ≫ augDesc).hom
    (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (1 : G) (1 : k)) = 1
  rw [hev]
  change (trivialPairing k G).hom
    (π0.hom (MonoidAlgebra.single (1 : G) (1 : k)) ⊗ₜ[k]
      π0.hom (MonoidAlgebra.single (1 : G) (1 : k))) = 1
  rw [hπ1, trivialPairing_apply, mul_one]

omit [Fintype G] in
private lemma leftRegularHom_one_single (a : G) :
    ((Rep.trivial k G k).leftRegularHom (1 : k)).hom (MonoidAlgebra.single a (1 : k)) = 1 := by
  rw [Rep.leftRegularHom_hom_single, one_smul, Rep.trivial_ρ_apply]

private lemma leftRegularHom_one_cocycle (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (m : ℕ) (hm : Even m ∨ (Nat.card G : k) = 0) :
    ((Rep.FiniteCyclicGroup.resolution k g hg).complex.linearYonedaObj k (Rep.trivial k G k)).d
      m (m + 1) (Rep.leftRegularHom (Rep.trivial k G k) (1 : k)) = 0 := by
  let T := Rep.trivial k G k
  change (Rep.FiniteCyclicGroup.resolution k g hg).complex.d (m + 1) m ≫
    Rep.leftRegularHom T (1 : k) = 0
  apply (Rep.leftRegularHomEquiv T).injective
  by_cases he : Even (m + 1)
  · rw [cyclicRes_d_even g hg m he]
    have hcard : (Nat.card G : k) = 0 := by
      rcases hm with hme | hc
      · exact absurd he (Nat.even_add_one.not_left.mpr hme)
      · exact hc
    change (Rep.leftRegularHom T (1 : k)).hom
        ((Rep.leftRegular k G).norm.asHom.hom (MonoidAlgebra.single (1 : G) (1 : k))) = 0
    rw [norm_leftRegular_single g hg 1, map_sum]
    have hsum1 : ∑ x ∈ Finset.range (orderOf g),
        (Rep.leftRegularHom T (1 : k)).hom (MonoidAlgebra.single (g ^ x) (1 : k)) =
        ∑ _x ∈ Finset.range (orderOf g), (1 : k) :=
      Finset.sum_congr rfl fun x _ ↦ leftRegularHom_one_single (g ^ x)
    rw [hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  · rw [cyclicRes_d_odd g hg m he]
    change (Rep.leftRegularHom T (1 : k)).hom
        ((Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G)).hom
          (MonoidAlgebra.single (1 : G) (1 : k))) = 0
    simp only [Rep.sub_hom, Representation.IntertwiningMap.coe_sub, Pi.sub_apply, Rep.hom_id,
      Representation.IntertwiningMap.id_apply, map_sub]
    change (Rep.leftRegularHom T (1 : k)).hom
        ((Rep.leftRegular k G).ρ g (MonoidAlgebra.single (1 : G) (1 : k))) -
      (Rep.leftRegularHom T (1 : k)).hom (MonoidAlgebra.single (1 : G) (1 : k)) = 0
    rw [ρ_leftRegular_single, mul_one, leftRegularHom_one_single, leftRegularHom_one_single,
      sub_self]

variable (k) in
/-- Canonical cocycle in the periodic resolution cochain complex representing the generator `1 : k`
in degree `m` (valid for all even `m`, and for all `m` when `(Nat.card G : k) = 0`). -/
private def cyclicResCycle (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (m : ℕ) (hm : Even m ∨ (Nat.card G : k) = 0) :
    ((Rep.FiniteCyclicGroup.resolution k g hg).complex.linearYonedaObj k
      (Rep.trivial k G k)).cycles m :=
  ((Rep.FiniteCyclicGroup.resolution k g hg).complex.linearYonedaObj k
    (Rep.trivial k G k)).cyclesMk
    (Rep.leftRegularHom (Rep.trivial k G k) (1 : k)) (m + 1) (by simp)
    (leftRegularHom_one_cocycle g hg m hm)

private lemma cyclicResCycle_cup (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (p q : ℕ) (hp : Even p ∨ (Nat.card G : k) = 0) (hq : Even q ∨ (Nat.card G : k) = 0)
    (hpq : Even (p + q) ∨ (Nat.card G : k) = 0) :
    TauCeti.ChainComplex.cup k (cyclicDiagonal k g hg) (trivialPairing k G) p q (p + q) rfl
      (((Rep.FiniteCyclicGroup.resolution k g hg).complex.linearYonedaObj k
        (Rep.trivial k G k)).homologyπ p (cyclicResCycle k g hg p hp))
      (((Rep.FiniteCyclicGroup.resolution k g hg).complex.linearYonedaObj k
        (Rep.trivial k G k)).homologyπ q (cyclicResCycle k g hg q hq)) =
    (if ¬ Even p ∧ ¬ Even q then ((Nat.card G * (Nat.card G - 1) / 2 : ℕ) : k) else (1 : k)) •
      (((Rep.FiniteCyclicGroup.resolution k g hg).complex.linearYonedaObj k
        (Rep.trivial k G k)).homologyπ (p + q) (cyclicResCycle k g hg (p + q) hpq)) := by
  let P := Rep.FiniteCyclicGroup.resolution k g hg
  let T := Rep.trivial k G k
  let C := P.complex.linearYonedaObj k T
  rw [TauCeti.ChainComplex.cup_homologyπ, ← map_smul]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [TauCeti.ChainComplex.iCycles_cupCycles, map_smul]
  have hip : C.iCycles p (cyclicResCycle k g hg p hp) = Rep.leftRegularHom T (1 : k) :=
    C.i_cyclesMk _ (p + 1) (by simp) _
  have hiq : C.iCycles q (cyclicResCycle k g hg q hq) = Rep.leftRegularHom T (1 : k) :=
    C.i_cyclesMk _ (q + 1) (by simp) _
  have hipq : C.iCycles (p + q) (cyclicResCycle k g hg (p + q) hpq) =
      Rep.leftRegularHom T (1 : k) :=
    C.i_cyclesMk _ (p + q + 1) (by simp) _
  let φp : P.complex.X p ⟶ T := Rep.leftRegularHom T (1 : k)
  let φq : P.complex.X q ⟶ T := Rep.leftRegularHom T (1 : k)
  change TauCeti.ChainComplex.cupCochain k (cyclicDiagonal k g hg) (trivialPairing k G)
      p q (p + q) rfl (C.iCycles p (cyclicResCycle k g hg p hp))
      (C.iCycles q (cyclicResCycle k g hg q hq)) =
    (if ¬ Even p ∧ ¬ Even q then ((Nat.card G * (Nat.card G - 1) / 2 : ℕ) : k) else 1) •
      C.iCycles (p + q) (cyclicResCycle k g hg (p + q) hpq)
  rw [hip, hiq, hipq]
  change TauCeti.ChainComplex.cupCochain k (cyclicDiagonal k g hg) (trivialPairing k G)
      p q (p + q) rfl φp φq =
    (if ¬ Even p ∧ ¬ Even q then ((Nat.card G * (Nat.card G - 1) / 2 : ℕ) : k) else 1) •
      (Rep.leftRegularHom T (1 : k) : P.complex.X (p + q) ⟶ T)
  rw [TauCeti.ChainComplex.cupCochain_apply]
  apply (Rep.leftRegularHomEquiv T).injective
  change (TauCeti.ChainComplex.tensorCochain (trivialPairing k G) φp φq (p + q)).hom
      (((cyclicDiagonal k g hg).f (p + q)).hom (MonoidAlgebra.single (1 : G) (1 : k))) =
    (if ¬ Even p ∧ ¬ Even q then ((Nat.card G * (Nat.card G - 1) / 2 : ℕ) : k) else 1) •
      (Rep.leftRegularHom T (1 : k)).hom (MonoidAlgebra.single (1 : G) (1 : k))
  rw [leftRegularHom_one_single, smul_eq_mul, mul_one]
  have hdiag : ((cyclicDiagonal k g hg).f (p + q)).hom (MonoidAlgebra.single (1 : G) (1 : k)) =
      ∑ i : Fin (p + q + 1),
        (ιTensorObj P.complex P.complex i.val (p + q - i.val) (p + q)
          (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          (cyclicDiagElem k g i.val (p + q - i.val)) :=
    (Rep.leftRegularHomEquiv
      ((HomologicalComplex.tensorObj P.complex P.complex).X (p + q))).apply_symm_apply _
  rw [hdiag, map_sum, Finset.sum_eq_single ⟨p, by omega⟩]
  · have hqeq : q = p + q - p := by omega
    have hkey : ∀ (q' : ℕ) (_hq' : q = q') (hpq' : p + q' = p + q),
        (TauCeti.ChainComplex.tensorCochain (trivialPairing k G) φp φq (p + q)).hom
          ((ιTensorObj P.complex P.complex p q' (p + q) hpq').hom
            (cyclicDiagElem k g p q')) =
        if ¬ Even p ∧ ¬ Even q then ((Nat.card G * (Nat.card G - 1) / 2 : ℕ) : k) else 1 := by
      rintro _ rfl hpq'
      have hc : (TauCeti.ChainComplex.tensorCochain (trivialPairing k G) φp φq (p + q)).hom
          ((ιTensorObj P.complex P.complex p q (p + q) hpq').hom (cyclicDiagElem k g p q)) =
          ((φp ⊗ₘ φq) ≫ trivialPairing k G).hom (cyclicDiagElem k g p q) :=
        congrArg (fun ψ ↦ ψ.hom (cyclicDiagElem k g p q))
          (TauCeti.ChainComplex.ιTensorObj_tensorCochain (trivialPairing k G) φp φq (p + q) hpq')
      rw [hc]
      have heval_tmul : ∀ a b : G,
          ((φp ⊗ₘ φq) ≫ trivialPairing k G).hom
            (MonoidAlgebra.single a (1 : k) ⊗ₜ[k] MonoidAlgebra.single b (1 : k)) = (1 : k) := by
        intro a b
        change (trivialPairing k G).hom
          (((Rep.trivial k G k).leftRegularHom (1 : k)).hom (MonoidAlgebra.single a (1 : k)) ⊗ₜ[k]
            ((Rep.trivial k G k).leftRegularHom (1 : k)).hom (MonoidAlgebra.single b (1 : k))) = 1
        rw [leftRegularHom_one_single, leftRegularHom_one_single, trivialPairing_apply, mul_one]
      by_cases hpe : Even p
      · simp only [cyclicDiagElem, hpe, ↓reduceIte, not_true_eq_false, false_and]
        exact heval_tmul 1 1
      · by_cases hqe : Even q
        · simp only [cyclicDiagElem, hpe, hqe, ↓reduceIte, not_true_eq_false, and_false]
          exact heval_tmul 1 g
        · simp only [cyclicDiagElem, hpe, hqe, ↓reduceIte, not_false_eq_true, and_self, cyclicS]
          trans (∑ x ∈ strictPairs (orderOf g),
              ((φp ⊗ₘ φq) ≫ trivialPairing k G).hom
                (MonoidAlgebra.single (g ^ x.1) (1 : k) ⊗ₜ[k]
                  MonoidAlgebra.single (g ^ x.2) (1 : k)))
          · exact map_sum ((φp ⊗ₘ φq) ≫ trivialPairing k G).hom
              (fun x : ℕ × ℕ ↦
                (MonoidAlgebra.single (g ^ x.1) (1 : k) ⊗ₜ[k]
                  MonoidAlgebra.single (g ^ x.2) (1 : k) :
                  (Rep.leftRegular k G ⊗ Rep.leftRegular k G).V)) _
          · simp_rw [heval_tmul]
            rw [Finset.sum_const, card_strictPairs, nsmul_eq_mul, mul_one,
              orderOf_eq_card_of_forall_mem_zpowers hg]
    exact hkey (p + q - p) hqeq _
  · rintro i - hi
    have hne : (i : ℕ) ≠ p := fun heq ↦ hi (Fin.ext heq)
    have hc := congrArg (fun ψ ↦ ψ.hom (cyclicDiagElem k g i.val (p + q - i.val)))
      (TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left (trivialPairing k G) φp φq
        (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)) hne)
    exact hc
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

variable (k) in
/-- Canonical degree-`2a` cohomology class in `H^{2a}(G, k)` for a finite cyclic group `G = ⟨g⟩`
(the degree-`0` unit for `a = 0`, and `groupCohomologyπEven ... 1` for `a > 0`). -/
@[expose] def cyclicEvenClass (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (a : ℕ) → groupCohomology (Rep.trivial k G k) (2 * a)
  | 0 => (groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k)
  | a + 1 =>
    Rep.FiniteCyclicGroup.groupCohomologyπEven (Rep.trivial k G k) g hg (2 * (a + 1))
      (even_two_mul (a + 1)) ⟨1, by simp [Rep.sub_hom, Rep.applyAsHom]⟩
variable (k) in
theorem cyclicEvenClass_zero (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    cyclicEvenClass k g hg 0 =
      (groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k) := by rfl
variable (k) in
theorem cyclicEvenClass_succ (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (a : ℕ) :
    cyclicEvenClass k g hg (a + 1) = Rep.FiniteCyclicGroup.groupCohomologyπEven
      (Rep.trivial k G k) g hg (2 * (a + 1)) (even_two_mul (a + 1))
      ⟨1, by simp [Rep.sub_hom, Rep.applyAsHom]⟩ := by rfl
variable (k) in
/-- Canonical degree-`2a + 1` cohomology class in `H^{2a+1}(G, k)` for `G = ⟨g⟩` when `|G| = 0`. -/
@[expose] def cyclicOddClass (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard : (Nat.card G : k) = 0) (a : ℕ) :
    groupCohomology (Rep.trivial k G k) (2 * a + 1) :=
  Rep.FiniteCyclicGroup.groupCohomologyπOdd (Rep.trivial k G k) g hg (2 * a + 1) ⟨a, rfl⟩
    ⟨1, by change (Rep.trivial k G k).ρ.norm (1 : k) = 0
           simp [Representation.norm, ← Nat.card_eq_fintype_card, hcard]⟩
variable (k) in
theorem cyclicOddClass_eq (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard : (Nat.card G : k) = 0) (a : ℕ) :
    cyclicOddClass k g hg hcard a = Rep.FiniteCyclicGroup.groupCohomologyπOdd (Rep.trivial k G k)
      g hg (2 * a + 1) ⟨a, rfl⟩ ⟨1, by
        change (Rep.trivial k G k).ρ.norm (1 : k) = 0
        simp [Representation.norm, ← Nat.card_eq_fintype_card, hcard]⟩ := by rfl

private lemma cyclic_scIso_homology_eq (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ)
    (hc : Even n ∨ (Nat.card G : k) = 0)
    (S : ShortComplex (ModuleCat.{u} k))
    (scIso : (Rep.FiniteCyclicGroup.moduleCatCochainComplex (Rep.trivial k G k) g).sc n ≅ S)
    (h_inv : S.homology ⟶ groupCohomology (Rep.trivial k G k) n)
    (hcomp_iso : h_inv ≫ (groupCohomologyIso (Rep.trivial k G k) n
        (Rep.FiniteCyclicGroup.resolution k g hg)).hom =
      (ShortComplex.homologyMapIso scIso).inv ≫
        (HomologicalComplex.homologyMapIso
          (Rep.FiniteCyclicGroup.homResolutionIso (Rep.trivial k G k) g hg) n).inv)
    (z : S.cycles) (hz : (scIso.inv.τ₂ (S.iCycles z) : k) = (1 : k)) :
    (groupCohomologyIso (Rep.trivial k G k) n (Rep.FiniteCyclicGroup.resolution k g hg)).hom
        (h_inv (S.homologyπ z)) =
      ((Rep.FiniteCyclicGroup.resolution k g hg).complex.linearYonedaObj k
        (Rep.trivial k G k)).homologyπ n (cyclicResCycle k g hg n hc) := by
  let P := Rep.FiniteCyclicGroup.resolution k g hg
  let T := Rep.trivial k G k
  let iso := Rep.FiniteCyclicGroup.homResolutionIso T g hg
  rw [← ConcreteCategory.comp_apply, hcomp_iso, ConcreteCategory.comp_apply,
    ShortComplex.homologyMapIso_inv, HomologicalComplex.homologyMapIso_inv]
  have h1 : ShortComplex.homologyMap scIso.inv (S.homologyπ z) =
      ((Rep.FiniteCyclicGroup.moduleCatCochainComplex T g).sc n).homologyπ
        (ShortComplex.cyclesMap scIso.inv z) := by
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply]
  rw [h1]
  change (HomologicalComplex.homologyMap iso.inv n)
    ((Rep.FiniteCyclicGroup.moduleCatCochainComplex T g).homologyπ n
      (ShortComplex.cyclesMap scIso.inv z)) = _
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply]
  have hsc_i : (((Rep.FiniteCyclicGroup.moduleCatCochainComplex T g).iCycles n)
      (ShortComplex.cyclesMap scIso.inv z) : k) = (1 : k) := by
    change (((Rep.FiniteCyclicGroup.moduleCatCochainComplex T g).sc n).iCycles
      (ShortComplex.cyclesMap scIso.inv z) : k) = (1 : k)
    rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i]
    exact hz
  rw [hsc_i]
  have hic : (P.complex.linearYonedaObj k T).iCycles n (cyclicResCycle k g hg n hc) =
      Rep.leftRegularHom T (1 : k) :=
    (P.complex.linearYonedaObj k T).i_cyclesMk _ (n + 1) (by simp) _
  rw [hic]
  apply (Rep.leftRegularHomEquiv T).injective
  change T.leftRegularHomEquiv (T.leftRegularHomEquiv.symm (1 : k)) =
    T.leftRegularHomEquiv (Rep.leftRegularHom T (1 : k))
  rw [LinearEquiv.apply_symm_apply]
  change (1 : k) = (Rep.leftRegularHom T (1 : k)).hom (MonoidAlgebra.single (1 : G) (1 : k))
  rw [Rep.leftRegularHom_hom_single]
  change (1 : k) = (1 : k) • ((Rep.trivial k G k).ρ 1) (1 : k)
  rw [one_smul]
  rfl

private lemma groupCohomologyIso_cyclicEvenClass (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (a : ℕ) :
    (groupCohomologyIso (Rep.trivial k G k) (2 * a)
        (Rep.FiniteCyclicGroup.resolution k g hg)).hom (cyclicEvenClass k g hg a) =
      ((Rep.FiniteCyclicGroup.resolution k g hg).complex.linearYonedaObj k
        (Rep.trivial k G k)).homologyπ (2 * a)
        (cyclicResCycle k g hg (2 * a) (Or.inl (even_two_mul a))) := by
  let P := Rep.FiniteCyclicGroup.resolution k g hg
  let T := Rep.trivial k G k
  cases a with
  | zero => exact groupCohomologyIso_zero_unit P
  | succ a =>
    let n := 2 * (a + 1)
    have : NeZero n := ⟨by omega⟩
    have hn : Even n := even_two_mul (a + 1)
    let scIso := HomologicalComplex.alternatingConstScIsoEven (c := ComplexShape.up ℕ)
      (ModuleCat.of k T.V)
      (φ := ModuleCat.ofHom (Rep.applyAsHom T g - 𝟙 T).hom.toLinearMap)
      (ψ := ModuleCat.ofHom T.norm.asHom.hom.toLinearMap)
      (by ext; simp [Rep.sub_hom, Rep.applyAsHom, Rep.norm])
      (by ext; simp [Rep.sub_hom, Rep.applyAsHom, Rep.norm])
      (fun _ _ ↦ ComplexShape.up_nat_odd_add)
      (i := (ComplexShape.up ℕ).prev n) (j := n) (k := (ComplexShape.up ℕ).next n)
      (by have hn' : n = (2 * a + 1) + 1 := (by omega); rw [hn']; simp) (by simp) hn
    have hcomp_iso : (Rep.FiniteCyclicGroup.groupCohomologyIsoEven T g hg n hn).inv ≫
          (groupCohomologyIso T n P).hom =
        (ShortComplex.homologyMapIso scIso).inv ≫
          (HomologicalComplex.homologyMapIso (Rep.FiniteCyclicGroup.homResolutionIso T g hg)
            n).inv := by
      change ((groupCohomologyIso T n P ≪≫
          HomologicalComplex.homologyMapIso (Rep.FiniteCyclicGroup.homResolutionIso T g hg) n ≪≫
          ShortComplex.homologyMapIso scIso).inv) ≫ (groupCohomologyIso T n P).hom = _
      simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine cyclic_scIso_homology_eq g hg n (Or.inl hn) _ scIso
      (Rep.FiniteCyclicGroup.groupCohomologyIsoEven T g hg n hn).inv hcomp_iso
      ((Rep.FiniteCyclicGroup.normHomCompSub T g).moduleCatCyclesIso.inv ⟨1, by
        simp [Rep.FiniteCyclicGroup.normHomCompSub, Rep.sub_hom, Rep.applyAsHom, T]⟩) ?_
    change (scIso.inv.τ₂ ((Rep.FiniteCyclicGroup.normHomCompSub T g).iCycles
      ((Rep.FiniteCyclicGroup.normHomCompSub T g).moduleCatCyclesIso.inv ⟨1, _⟩)) : k) = (1 : k)
    rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]; rfl

private lemma groupCohomologyIso_cyclicOddClass (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard : (Nat.card G : k) = 0) (a : ℕ) :
    (groupCohomologyIso (Rep.trivial k G k) (2 * a + 1)
        (Rep.FiniteCyclicGroup.resolution k g hg)).hom (cyclicOddClass k g hg hcard a) =
      ((Rep.FiniteCyclicGroup.resolution k g hg).complex.linearYonedaObj k
        (Rep.trivial k G k)).homologyπ (2 * a + 1)
        (cyclicResCycle k g hg (2 * a + 1) (Or.inr hcard)) := by
  let P := Rep.FiniteCyclicGroup.resolution k g hg
  let T := Rep.trivial k G k
  let n := 2 * a + 1
  have hn : Odd n := ⟨a, rfl⟩
  let scIso := HomologicalComplex.alternatingConstScIsoOdd (c := ComplexShape.up ℕ)
    (ModuleCat.of k T.V)
    (φ := ModuleCat.ofHom (Rep.applyAsHom T g - 𝟙 T).hom.toLinearMap)
    (ψ := ModuleCat.ofHom T.norm.asHom.hom.toLinearMap)
    (by ext; simp [Rep.sub_hom, Rep.applyAsHom, Rep.norm])
    (by ext; simp [Rep.sub_hom, Rep.applyAsHom, Rep.norm])
    (fun _ _ ↦ ComplexShape.up_nat_odd_add)
    (i := (ComplexShape.up ℕ).prev n) (j := n) (k := (ComplexShape.up ℕ).next n)
    (by simp [n]) (by simp) hn
  have hcomp_iso : (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd T g hg n hn).inv ≫
        (groupCohomologyIso T n P).hom =
      (ShortComplex.homologyMapIso scIso).inv ≫
        (HomologicalComplex.homologyMapIso (Rep.FiniteCyclicGroup.homResolutionIso T g hg)
          n).inv := by
    change ((groupCohomologyIso T n P ≪≫
        HomologicalComplex.homologyMapIso (Rep.FiniteCyclicGroup.homResolutionIso T g hg) n ≪≫
        ShortComplex.homologyMapIso scIso).inv) ≫ (groupCohomologyIso T n P).hom = _
    simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine cyclic_scIso_homology_eq g hg n (Or.inr hcard) _ scIso
    (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd T g hg n hn).inv hcomp_iso
    ((Rep.FiniteCyclicGroup.subCompNormHom T g).moduleCatCyclesIso.inv ⟨1, by
      change (Rep.trivial k G k).ρ.norm (1 : k) = 0
      simp [Representation.norm, ← Nat.card_eq_fintype_card, hcard]⟩) ?_
  change (scIso.inv.τ₂ ((Rep.FiniteCyclicGroup.subCompNormHom T g).iCycles
    ((Rep.FiniteCyclicGroup.subCompNormHom T g).moduleCatCyclesIso.inv ⟨1, _⟩)) : k) = (1 : k)
  rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]; rfl

/-- **Even–even cup product on a finite cyclic group**: `u_{2a} ⌣ u_{2b} = u_{2(a + b)}`. -/
theorem trivialCup_cyclicEvenClass_cyclicEvenClass (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (a b : ℕ) :
    groupCohomology.trivialCup k G (2 * a) (2 * b) (2 * (a + b)) (by omega)
      (cyclicEvenClass k g hg a) (cyclicEvenClass k g hg b) =
      cyclicEvenClass k g hg (a + b) := by
  let P := Rep.FiniteCyclicGroup.resolution k g hg
  apply (ModuleCat.mono_iff_injective
    (groupCohomologyIso (Rep.trivial k G k) (2 * (a + b)) P).hom).mp inferInstance
  rw [← groupCohomologyIso_trivialCup_eq_cup P (cyclicDiagonal k g hg)
      (cyclicDiagonal_f_zero_comp_aug g hg) (2 * a) (2 * b) (2 * (a + b)) (by omega),
    groupCohomologyIso_cyclicEvenClass, groupCohomologyIso_cyclicEvenClass,
    groupCohomologyIso_cyclicEvenClass]
  have h1 := cyclicResCycle_cup (k := k) g hg (2 * a) (2 * b)
    (Or.inl (even_two_mul a)) (Or.inl (even_two_mul b))
    (Or.inl (by rw [← mul_add]; exact even_two_mul _))
  simp only [even_two_mul, not_true_eq_false, and_self, ↓reduceIte, one_smul] at h1
  have hcast : ∀ (n : ℕ) (hn : 2 * a + 2 * b = n) (he : Even n),
      TauCeti.ChainComplex.cup k (cyclicDiagonal k g hg) (trivialPairing k G) (2 * a) (2 * b) n hn
        ((P.complex.linearYonedaObj k (Rep.trivial k G k)).homologyπ (2 * a)
          (cyclicResCycle k g hg (2 * a) (Or.inl (even_two_mul a))))
        ((P.complex.linearYonedaObj k (Rep.trivial k G k)).homologyπ (2 * b)
          (cyclicResCycle k g hg (2 * b) (Or.inl (even_two_mul b)))) =
      (P.complex.linearYonedaObj k (Rep.trivial k G k)).homologyπ n
        (cyclicResCycle k g hg n (Or.inl he)) := by
    rintro _ rfl _he; exact h1
  exact hcast (2 * (a + b)) (by omega) (even_two_mul (a + b))

/-- **Even–odd cup product on a finite cyclic group**: `u_{2a} ⌣ u_{2b+1} = u_{2(a + b) + 1}`. -/
theorem trivialCup_cyclicEvenClass_cyclicOddClass (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard : (Nat.card G : k) = 0) (a b : ℕ) :
    groupCohomology.trivialCup k G (2 * a) (2 * b + 1) (2 * (a + b) + 1) (by omega)
      (cyclicEvenClass k g hg a) (cyclicOddClass k g hg hcard b) =
      cyclicOddClass k g hg hcard (a + b) := by
  let P := Rep.FiniteCyclicGroup.resolution k g hg
  apply (ModuleCat.mono_iff_injective
    (groupCohomologyIso (Rep.trivial k G k) (2 * (a + b) + 1) P).hom).mp inferInstance
  rw [← groupCohomologyIso_trivialCup_eq_cup P (cyclicDiagonal k g hg)
      (cyclicDiagonal_f_zero_comp_aug g hg) (2 * a) (2 * b + 1) (2 * (a + b) + 1) (by omega),
    groupCohomologyIso_cyclicEvenClass, groupCohomologyIso_cyclicOddClass,
    groupCohomologyIso_cyclicOddClass]
  have h1 := cyclicResCycle_cup (k := k) g hg (2 * a) (2 * b + 1)
    (Or.inl (even_two_mul a)) (Or.inr hcard) (Or.inr hcard)
  simp only [even_two_mul, not_true_eq_false, false_and, ↓reduceIte, one_smul] at h1
  have hcast : ∀ (n : ℕ) (hn : 2 * a + (2 * b + 1) = n),
      TauCeti.ChainComplex.cup k (cyclicDiagonal k g hg) (trivialPairing k G)
          (2 * a) (2 * b + 1) n hn
        ((P.complex.linearYonedaObj k (Rep.trivial k G k)).homologyπ (2 * a)
          (cyclicResCycle k g hg (2 * a) (Or.inl (even_two_mul a))))
        ((P.complex.linearYonedaObj k (Rep.trivial k G k)).homologyπ (2 * b + 1)
          (cyclicResCycle k g hg (2 * b + 1) (Or.inr hcard))) =
      (P.complex.linearYonedaObj k (Rep.trivial k G k)).homologyπ n
        (cyclicResCycle k g hg n (Or.inr hcard)) := by
    rintro _ rfl; exact h1
  exact hcast (2 * (a + b) + 1) (by omega)

/-- **Odd–odd cup product on a finite cyclic group**:
`u_{2a+1} ⌣ u_{2b+1} = (|G|(|G| - 1) / 2) • u_{2(a + b + 1)}`. -/
theorem trivialCup_cyclicOddClass_cyclicOddClass (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard : (Nat.card G : k) = 0) (a b : ℕ) :
    groupCohomology.trivialCup k G (2 * a + 1) (2 * b + 1) (2 * (a + b + 1)) (by omega)
      (cyclicOddClass k g hg hcard a) (cyclicOddClass k g hg hcard b) =
      ((Nat.card G * (Nat.card G - 1) / 2 : ℕ) : k) • cyclicEvenClass k g hg (a + b + 1) := by
  let P := Rep.FiniteCyclicGroup.resolution k g hg
  apply (ModuleCat.mono_iff_injective
    (groupCohomologyIso (Rep.trivial k G k) (2 * (a + b + 1)) P).hom).mp inferInstance
  rw [← groupCohomologyIso_trivialCup_eq_cup P (cyclicDiagonal k g hg)
      (cyclicDiagonal_f_zero_comp_aug g hg) (2 * a + 1) (2 * b + 1) (2 * (a + b + 1)) (by omega),
    map_smul, groupCohomologyIso_cyclicOddClass, groupCohomologyIso_cyclicOddClass,
    groupCohomologyIso_cyclicEvenClass]
  have h1 := cyclicResCycle_cup (k := k) g hg (2 * a + 1) (2 * b + 1)
    (Or.inr hcard) (Or.inr hcard) (Or.inl (by
      have heq : 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) := by omega
      rw [heq]; exact even_two_mul _))
  have ha_odd : ¬ Even (2 * a + 1) := Nat.not_even_iff_odd.mpr ⟨a, rfl⟩
  have hb_odd : ¬ Even (2 * b + 1) := Nat.not_even_iff_odd.mpr ⟨b, rfl⟩
  simp only [ha_odd, hb_odd, not_false_eq_true, and_self, ↓reduceIte] at h1
  have hcast : ∀ (n : ℕ) (hn : (2 * a + 1) + (2 * b + 1) = n) (he : Even n),
      TauCeti.ChainComplex.cup k (cyclicDiagonal k g hg) (trivialPairing k G)
          (2 * a + 1) (2 * b + 1) n hn
        ((P.complex.linearYonedaObj k (Rep.trivial k G k)).homologyπ (2 * a + 1)
          (cyclicResCycle k g hg (2 * a + 1) (Or.inr hcard)))
        ((P.complex.linearYonedaObj k (Rep.trivial k G k)).homologyπ (2 * b + 1)
          (cyclicResCycle k g hg (2 * b + 1) (Or.inr hcard))) =
      ((Nat.card G * (Nat.card G - 1) / 2 : ℕ) : k) •
        (P.complex.linearYonedaObj k (Rep.trivial k G k)).homologyπ n
          (cyclicResCycle k g hg n (Or.inl he)) := by
    rintro _ rfl _he; exact h1
  exact hcast (2 * (a + b + 1)) (by omega) (even_two_mul (a + b + 1))

end CyclicDiagonal

section CyclicRings

/-- Standard cyclic group `C_n = Multiplicative (ZMod n)` of order `n`. -/
abbrev CyclicGrp (n : ℕ) : Type := Multiplicative (ZMod n)

/-- Canonical generator `1 ∈ ZMod n` of `CyclicGrp n`. -/
@[expose] def cyclicGrpGen (n : ℕ) : CyclicGrp n := Multiplicative.ofAdd (1 : ZMod n)

@[simp] theorem toAdd_cyclicGrpGen (n : ℕ) : Multiplicative.toAdd (cyclicGrpGen n) = 1 := rfl
theorem cyclicGrpGen_eq (n : ℕ) : cyclicGrpGen n = Multiplicative.ofAdd (1 : ZMod n) := rfl

theorem forall_mem_zpowers_cyclicGrpGen (n : ℕ) (x : CyclicGrp n) :
    x ∈ Subgroup.zpowers (cyclicGrpGen n) := by
  cases n with
  | zero =>
    refine ⟨(Multiplicative.toAdd x : ℤ), ?_⟩
    apply Multiplicative.toAdd.injective
    simp only [cyclicGrpGen, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one]
    exact Int.cast_id
  | succ m =>
    refine ⟨(Multiplicative.toAdd x).val, ?_⟩
    apply Multiplicative.toAdd.injective
    simp only [cyclicGrpGen, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, Int.cast_natCast]
    exact ZMod.natCast_zmod_val _

theorem natCard_cyclicGrp (n : ℕ) [NeZero n] : Nat.card (CyclicGrp n) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

theorem natCard_cyclicGrp_zmod_eq_zero {ℓ n : ℕ} [NeZero n] (hdvd : ℓ ∣ n) :
    (Nat.card (CyclicGrp n) : ZMod ℓ) = 0 := by
  rw [natCard_cyclicGrp, ZMod.natCast_eq_zero_iff]
  exact hdvd

theorem half_card_mul_pred_zmod_eq_zero {ℓ n : ℕ} [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) :
    ((Nat.card (CyclicGrp n) * (Nat.card (CyclicGrp n) - 1) / 2 : ℕ) : ZMod ℓ) = 0 := by
  rw [natCard_cyclicGrp, ZMod.natCast_eq_zero_iff]
  rcases h4 with hodd | h4dvd
  · have hcop : Nat.Coprime ℓ 2 :=
      ((Fact.out : ℓ.Prime).coprime_iff_not_dvd).2 fun h2 ↦
        hodd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)
    have h2 : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
    rcases h2 with ⟨q, hq⟩
    have hdiv : n * (n - 1) / 2 = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv]
    have hℓ : ℓ ∣ 2 * q := hq ▸ dvd_mul_of_dvd_left hdvd _
    exact (hcop.dvd_of_dvd_mul_left hℓ)
  · rcases h4dvd with ⟨m, rfl⟩
    have hℓ2 : ℓ = 2 ∨ ℓ ≠ 2 := eq_or_ne ℓ 2
    rcases hℓ2 with rfl | hodd
    · have hdiv : (4 * m) * (4 * m - 1) / 2 = 2 * (m * (4 * m - 1)) := by
        rw [show (4 * m) * (4 * m - 1) = 2 * (2 * (m * (4 * m - 1))) by ring,
          Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv]; exact dvd_mul_right 2 _
    · have hcop : Nat.Coprime ℓ 2 := ((Fact.out : ℓ.Prime).coprime_iff_not_dvd).2 fun h2 ↦
        hodd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)
      have hdiv : (4 * m) * (4 * m - 1) / 2 = 2 * m * (4 * m - 1) := by
        rw [show (4 * m) * (4 * m - 1) = 2 * (2 * m * (4 * m - 1)) by ring,
          Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv]
      exact hcop.dvd_of_dvd_mul_left (by
        have h1 : ℓ ∣ 4 * m * (4 * m - 1) := dvd_mul_of_dvd_left hdvd _
        rwa [show 4 * m * (4 * m - 1) = 2 * (2 * m * (4 * m - 1)) by ring] at h1)

/-- Degree-`2` canonical generator `x ∈ H^2(C_n; ZMod ℓ)` inside `CohomologyRing`. -/
@[expose] def cyclicRingX (ℓ n : ℕ) [NeZero n] :
    groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp n) :=
  DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) m : Type))
    2 (cyclicEvenClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n) 1)

theorem cyclicRingX_eq (ℓ n : ℕ) [NeZero n] : cyclicRingX ℓ n = DirectSum.of (fun m ↦
    (groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) m : Type)) 2
    (cyclicEvenClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n) 1) := rfl

/-- Degree-`1` canonical generator `y ∈ H^1(C_n; ZMod ℓ)` inside `CohomologyRing` when `ℓ ∣ n`. -/
@[expose] def cyclicRingY (ℓ n : ℕ) [NeZero n] (hdvd : ℓ ∣ n) :
    groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp n) :=
  DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) m : Type))
    1 (cyclicOddClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n)
      (natCard_cyclicGrp_zmod_eq_zero hdvd) 0)

theorem cyclicRingY_eq (ℓ n : ℕ) [NeZero n] (hdvd : ℓ ∣ n) : cyclicRingY ℓ n hdvd = DirectSum.of
    (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) m : Type)) 1
    (cyclicOddClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n)
      (natCard_cyclicGrp_zmod_eq_zero hdvd) 0) := rfl

theorem cyclicRingX_pow (ℓ n : ℕ) [NeZero n] (a : ℕ) : (cyclicRingX ℓ n) ^ a = DirectSum.of
    (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) m : Type)) (2 * a)
    (cyclicEvenClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n) a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ, ih, cyclicRingX, DirectSum.of_mul_of]
    refine DFinsupp.single_eq_of_sigma_eq (Sigma.ext (show 2 * a + 2 = 2 * (a + 1) by omega) ?_)
    let cA := cyclicEvenClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n) a
    let c1 := cyclicEvenClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n) 1
    have h := trivialCup_cyclicEvenClass_cyclicEvenClass (k := ZMod ℓ)
      (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n) a 1
    have hcast : ∀ (r : ℕ) (hr : 2 * a + 2 = r),
        HEq (groupCohomology.trivialCup (ZMod ℓ) (CyclicGrp n) (2 * a) 2 (2 * a + 2) rfl cA c1)
          (groupCohomology.trivialCup (ZMod ℓ) (CyclicGrp n) (2 * a) 2 r hr cA c1) := by
      rintro _ rfl; rfl
    exact (hcast (2 * (a + 1)) (by omega)).trans (heq_of_eq h)

theorem cyclicRingX_pow_mul_Y (ℓ n : ℕ) [NeZero n] (hdvd : ℓ ∣ n) (a : ℕ) :
    (cyclicRingX ℓ n) ^ a * cyclicRingY ℓ n hdvd = DirectSum.of
      (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) m : Type))
      (2 * a + 1) (cyclicOddClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n)
        (natCard_cyclicGrp_zmod_eq_zero hdvd) a) := by
  rw [cyclicRingX_pow, cyclicRingY, DirectSum.of_mul_of]
  exact congrArg (DirectSum.of _ (2 * a + 1))
    (trivialCup_cyclicEvenClass_cyclicOddClass (k := ZMod ℓ) (cyclicGrpGen n)
      (forall_mem_zpowers_cyclicGrpGen n) (natCard_cyclicGrp_zmod_eq_zero hdvd) a 0)

theorem cyclicRingY_sq_eq_zero (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) : cyclicRingY ℓ n hdvd * cyclicRingY ℓ n hdvd = 0 := by
  rw [cyclicRingY, DirectSum.of_mul_of]
  have h := trivialCup_cyclicOddClass_cyclicOddClass (k := ZMod ℓ) (cyclicGrpGen n)
    (forall_mem_zpowers_cyclicGrpGen n) (natCard_cyclicGrp_zmod_eq_zero hdvd) 0 0
  rw [half_card_mul_pred_zmod_eq_zero hdvd h4, zero_smul] at h
  change DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) m :
    Type)) 2 (groupCohomology.trivialCup (ZMod ℓ) (CyclicGrp n) 1 1 2 rfl _ _) = 0
  rw [h, map_zero]

theorem cyclicRingY_sq_modTwo_cyclicTwo :
    cyclicRingY 2 2 (dvd_refl 2) * cyclicRingY 2 2 (dvd_refl 2) = cyclicRingX 2 2 := by
  rw [cyclicRingY, cyclicRingX, DirectSum.of_mul_of]
  have h := trivialCup_cyclicOddClass_cyclicOddClass (k := ZMod 2) (cyclicGrpGen 2)
    (forall_mem_zpowers_cyclicGrpGen 2) (natCard_cyclicGrp_zmod_eq_zero (dvd_refl 2)) 0 0
  rw [natCard_cyclicGrp] at h
  simp only [show 2 * (2 - 1) / 2 = 1 by decide, Nat.cast_one, one_smul] at h
  exact congrArg (DirectSum.of _ 2) h

end CyclicRings

end PaperLib.Algebra.KTheory.QuillenFiniteField
