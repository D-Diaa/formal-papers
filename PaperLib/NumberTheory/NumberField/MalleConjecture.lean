/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.IsAlgClosed.Basic.Characterization
public import PaperLib.NumberTheory.Sieve.MalleAsymptotics
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

import Mathlib.Tactic.Positivity

/-!
# Malle's Conjecture and Permutation Galois Group Invariants over Number Fields

This module formalizes the permutation-group invariants $a(G)$ and $b(F, G)$ introduced by Gunter
Malle for counting finite extensions $K/F$ of a number field $F$ with prescribed transitive
permutation Galois group $G \le S_n$ and bounded relative discriminant norm, together with Malle's
2002 weak conjecture `PaperLib.NumberField.MalleConjecture`, the parameterized 2004 strong
asymptotic predicate `PaperLib.NumberField.HasMalleAsymptotic`, and unconditional structural
theorems on the invariants.

## Main declarations

* `PaperLib.NumberField.permOrbitCount`, `PaperLib.NumberField.permIndex`: orbit count
  $\mathrm{orb}(\sigma)$ and Malle index $\mathrm{ind}(\sigma) = n - \mathrm{orb}(\sigma)$ of
  $\sigma \in S_n$.
* `PaperLib.NumberField.permIndex_eq_zero_iff`, `PaperLib.NumberField.permIndex_pos_iff`,
  `PaperLib.NumberField.permIndex_le_pred`, `PaperLib.NumberField.permIndex_conj`,
  `PaperLib.NumberField.permIndex_pow_of_coprime`.
* `PaperLib.NumberField.malleMinIndex`, `PaperLib.NumberField.malleExponent`: minimal non-identity
  index and Malle exponent $a(G) = (\min_{1 \neq g \in G} \mathrm{ind}(g))^{-1}$, with positivity,
  upper/lower bounds, and explicit evaluations `PaperLib.NumberField.malleExponent_top_two` and
  `PaperLib.NumberField.malleExponent_cyclicShiftSubgroup_prime`.
* `PaperLib.NumberField.conjPermIndex`, `PaperLib.NumberField.malleLogPower`: cyclotomic Galois
  action of $\mathrm{Gal}(\overline{F}/F)$ on minimal-index conjugacy classes of $G$ and Malle's
  logarithmic exponent $b(F, G)$, with `PaperLib.NumberField.malleLogPower_bot`,
  `PaperLib.NumberField.one_le_malleLogPower`, and `PaperLib.NumberField.malleLogPower_top_two`.
* `PaperLib.NumberField.HasPermGaloisGroup`, `PaperLib.NumberField.relDiscrNorm`,
  `PaperLib.NumberField.malleExtensionCount`, `PaperLib.NumberField.HasMalleWeakBounds`,
  `PaperLib.NumberField.HasMalleAsymptotic`, `PaperLib.NumberField.MalleConjecture`, and
  `PaperLib.NumberField.tendsto_malleExtensionCount_atTop_of_malleConjecture`.

## References

* G. Malle, *On the distribution of Galois groups*, J. Number Theory 92 (2002), 315–329.
* G. Malle, *On the distribution of Galois groups, II*, Experiment. Math. 13 (2004), 129–135.
* J. Klüners, *A counter example to Malle's conjecture on the asymptotics of discriminants*,
  C. R. Math. Acad. Sci. Paris 340 (2005), 411–414.
-/

public section

open Asymptotics Filter Topology
open scoped NumberField

namespace PaperLib.NumberField

/-! ### 1. Permutation Orbit Count and Malle Index -/

section PermIndex

/-- Number of orbits $\mathrm{orb}(\sigma)$ of the cyclic subgroup $\langle \sigma \rangle$ acting
on $\mathrm{Fin}\,n$. -/
noncomputable def permOrbitCount (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n))

lemma permOrbitCount_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permOrbitCount n σ =
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) := by
  rfl

/-- Malle's permutation index $\mathrm{ind}(\sigma) = n - \mathrm{orb}(\sigma)$ for
$\sigma \in S_n$. -/
noncomputable def permIndex (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  n - permOrbitCount n σ

lemma permIndex_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permIndex n σ = n - permOrbitCount n σ := by
  rfl

/-- Every permutation on $n$ letters has at most $n$ orbits. -/
theorem permOrbitCount_le (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permOrbitCount n σ ≤ n := by
  let s := MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)
  have hsurj : Function.Surjective (Quotient.mk s) := Quotient.mk_surjective
  calc permOrbitCount n σ
      ≤ Nat.card (Fin n) := Nat.card_le_card_of_surjective (Quotient.mk s) hsurj
    _ = n := Nat.card_fin n

/-- The identity permutation on $n$ letters has $n$ orbits. -/
@[simp, grind =]
theorem permOrbitCount_one (n : ℕ) : permOrbitCount n 1 = n := by
  let s := MulAction.orbitRel (Subgroup.zpowers (1 : Equiv.Perm (Fin n))) (Fin n)
  have hbij : Function.Bijective (Quotient.mk s) := by
    refine ⟨fun i j hij ↦ ?_, Quotient.mk_surjective⟩
    obtain ⟨⟨g, hg⟩, hgj⟩ := Quotient.exact hij
    have hg1 : g = 1 := by simpa [Subgroup.zpowers_one_eq_bot] using hg
    simpa [hg1] using hgj.symm
  rw [permOrbitCount_def, ← Nat.card_eq_of_bijective (Quotient.mk s) hbij, Nat.card_fin]

/-- The Malle index of the identity permutation is $0$. -/
@[simp, grind =]
theorem permIndex_one (n : ℕ) : permIndex n 1 = 0 := by
  simp [permIndex]

/-- A non-identity permutation on $n$ letters has strictly fewer than $n$ orbits. -/
theorem permOrbitCount_lt_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    permOrbitCount n σ < n := by
  classical
  have hex : ∃ i : Fin n, σ i ≠ i := by
    by_contra! hall
    exact hσ (Equiv.ext hall)
  obtain ⟨i, hi⟩ := hex
  let s := MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)
  let q : Fin n → MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n) := Quotient.mk s
  have hsurj : Function.Surjective q := Quotient.mk_surjective
  have hnotinj : ¬ Function.Injective q := by
    intro hinj
    apply hi
    apply hinj
    refine Quotient.sound (s := s) ?_
    exact ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩
  have hle : permOrbitCount n σ ≤ n := permOrbitCount_le n σ
  refine lt_of_le_of_ne hle fun heq ↦ hnotinj ?_
  have hcard : Fintype.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) =
      Fintype.card (Fin n) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin]
    exact heq
  exact ((Fintype.bijective_iff_surjective_and_card q).mpr ⟨hsurj, hcard.symm⟩).1

/-- Malle's index vanishes if and only if the permutation is the identity. -/
@[simp, grind =]
theorem permIndex_eq_zero_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    permIndex n σ = 0 ↔ σ = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ by simp [h1]⟩
  by_contra hne
  have hlt := permOrbitCount_lt_of_ne_one hne
  rw [permIndex] at h0
  omega

/-- Malle's index is strictly positive if and only if $\sigma \neq 1$. -/
theorem permIndex_pos_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    0 < permIndex n σ ↔ σ ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, permIndex_eq_zero_iff]

/-- When $n \ge 1$, every permutation has at least one orbit. -/
theorem one_le_permOrbitCount {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    1 ≤ permOrbitCount n σ := by
  let s := MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)
  have _ : Nonempty (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :=
    ⟨Quotient.mk s ⟨0, hn⟩⟩
  exact Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')

/-- For $n \ge 1$, every permutation $\sigma \in S_n$ satisfies $\mathrm{ind}(\sigma) \le n - 1$. -/
theorem permIndex_le_pred {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    permIndex n σ ≤ n - 1 := by
  have h1 := one_le_permOrbitCount hn σ
  rw [permIndex]
  omega

/-- Conjugating a permutation preserves its orbit count. -/
theorem permOrbitCount_conj (n : ℕ) (τ σ : Equiv.Perm (Fin n)) :
    permOrbitCount n (τ * σ * τ⁻¹) = permOrbitCount n σ := by
  let s₁ := MulAction.orbitRel (Subgroup.zpowers (τ * σ * τ⁻¹)) (Fin n)
  let s₂ := MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)
  have heq : MulAction.orbitRel.Quotient (Subgroup.zpowers (τ * σ * τ⁻¹)) (Fin n) ≃
      MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n) :=
    { toFun := Quotient.lift (s := s₁) (fun x ↦ Quotient.mk s₂ (τ⁻¹ x))
        fun a b ⟨⟨g, hg⟩, hgb⟩ ↦ by
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
          refine Quotient.sound (s := s₂) ⟨⟨σ ^ k, Subgroup.zpow_mem_zpowers σ k⟩, ?_⟩
          have hconj : (τ * σ * τ⁻¹) ^ k = τ * σ ^ k * τ⁻¹ := conj_zpow
          change (σ ^ k) (τ⁻¹ b) = τ⁻¹ a
          rw [← hgb]
          change (σ ^ k) (τ⁻¹ b) = τ⁻¹ (((τ * σ * τ⁻¹) ^ k) b)
          rw [hconj]
          simp [Equiv.Perm.mul_apply]
      invFun := Quotient.lift (s := s₂) (fun x ↦ Quotient.mk s₁ (τ x))
        fun a b ⟨⟨g, hg⟩, hgb⟩ ↦ by
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
          refine Quotient.sound (s := s₁)
            ⟨⟨(τ * σ * τ⁻¹) ^ k, Subgroup.zpow_mem_zpowers _ k⟩, ?_⟩
          have hconj : (τ * σ * τ⁻¹) ^ k = τ * σ ^ k * τ⁻¹ := conj_zpow
          change ((τ * σ * τ⁻¹) ^ k) (τ b) = τ a
          rw [← hgb, hconj]
          simp [Equiv.Perm.mul_apply]
      left_inv := Quotient.ind fun x ↦ by
        change Quotient.mk s₁ (τ (τ⁻¹ x)) = Quotient.mk s₁ x
        simp
      right_inv := Quotient.ind fun x ↦ by
        change Quotient.mk s₂ (τ⁻¹ (τ x)) = Quotient.mk s₂ x
        simp }
  exact Nat.card_congr heq

/-- Malle's permutation index is invariant under conjugation in $S_n$. -/
@[simp, grind =]
theorem permIndex_conj (n : ℕ) (τ σ : Equiv.Perm (Fin n)) :
    permIndex n (τ * σ * τ⁻¹) = permIndex n σ := by
  simp [permIndex, permOrbitCount_conj]

/-- Raising $\sigma$ to an exponent coprime to $\mathrm{orderOf}(\sigma)$ preserves
$\mathrm{ind}(\sigma)$. -/
theorem permIndex_pow_of_coprime (n : ℕ) (σ : Equiv.Perm (Fin n)) {k : ℕ}
    (hk : Nat.Coprime k (orderOf σ)) :
    permIndex n (σ ^ k) = permIndex n σ := by
  have hzpow : Subgroup.zpowers (σ ^ k) = Subgroup.zpowers σ := by
    refine le_antisymm (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers σ) k)) ?_
    rw [Subgroup.zpowers_le]
    have hbez : (Nat.gcd k (orderOf σ) : ℤ) =
        (k : ℤ) * Nat.gcdA k (orderOf σ) + (orderOf σ : ℤ) * Nat.gcdB k (orderOf σ) :=
      Nat.gcd_eq_gcd_ab k (orderOf σ)
    rw [hk.gcd_eq_one, Nat.cast_one] at hbez
    let τ := σ ^ k
    have hσ1 : σ = τ ^ Nat.gcdA k (orderOf σ) := by
      calc σ = σ ^ (1 : ℤ) := (zpow_one σ).symm
        _ = σ ^ ((k : ℤ) * Nat.gcdA k (orderOf σ) +
              (orderOf σ : ℤ) * Nat.gcdB k (orderOf σ)) := by rw [← hbez]
        _ = σ ^ ((k : ℤ) * Nat.gcdA k (orderOf σ)) *
              σ ^ ((orderOf σ : ℤ) * Nat.gcdB k (orderOf σ)) := zpow_add σ _ _
        _ = τ ^ Nat.gcdA k (orderOf σ) *
              (σ ^ orderOf σ) ^ Nat.gcdB k (orderOf σ) := by
              dsimp [τ]
              rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        _ = τ ^ Nat.gcdA k (orderOf σ) := by simp [pow_orderOf_eq_one]
    change σ ∈ Subgroup.zpowers τ
    rw [hσ1]
    exact Subgroup.zpow_mem_zpowers τ _
  rw [permIndex, permOrbitCount, hzpow, ← permOrbitCount_def, ← permIndex_def]

end PermIndex

/-! ### 2. Malle's Exponent $a(G)$ and Explicit Group Calculations -/

section MalleExponent

/-- Finite set of Malle indices of non-identity elements of $G \le S_n$. -/
noncomputable def nonIdentityIndices (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) : Finset ℕ := by
  classical
  exact Finset.image (fun g : G ↦ permIndex n g.1)
    (Finset.filter (fun g : G ↦ g.1 ≠ 1) Finset.univ)

lemma mem_nonIdentityIndices_iff {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} {m : ℕ} :
    m ∈ nonIdentityIndices n G ↔ ∃ g ∈ G, g ≠ 1 ∧ permIndex n g = m := by
  classical
  unfold nonIdentityIndices
  constructor
  · intro hm
    rcases Finset.mem_image.mp hm with ⟨⟨g, hgG⟩, hgflt, rfl⟩
    have hg1 : g ≠ 1 := (Finset.mem_filter.mp hgflt).2
    exact ⟨g, hgG, hg1, rfl⟩
  · rintro ⟨g, hgG, hg1, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨g, hgG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩, rfl⟩

/-- For any nontrivial permutation subgroup $G \neq \bot$, `nonIdentityIndices n G` is nonempty. -/
theorem nonIdentityIndices_nonempty {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥) :
    (nonIdentityIndices n G).Nonempty := by
  obtain ⟨g, hgG, hg1⟩ : ∃ g ∈ G, g ≠ 1 := by
    by_contra! hall
    exact hG ((Subgroup.eq_bot_iff_forall G).mpr hall)
  exact ⟨permIndex n g, mem_nonIdentityIndices_iff.mpr ⟨g, hgG, hg1, rfl⟩⟩

/-- Minimal non-identity Malle index $\min_{1 \neq g \in G} \mathrm{ind}(g)$ (or $0$ if
$G = \bot$). -/
noncomputable def malleMinIndex (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) : ℕ :=
  if h : (nonIdentityIndices n G).Nonempty then (nonIdentityIndices n G).min' h else 0

lemma malleMinIndex_def (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    malleMinIndex n G =
      if h : (nonIdentityIndices n G).Nonempty then (nonIdentityIndices n G).min' h else 0 := by
  rfl

/-- Malle's exponent $a(G) = (\min_{1 \neq g \in G} \mathrm{ind}(g))^{-1}$. -/
noncomputable def malleExponent (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) : ℝ :=
  (malleMinIndex n G : ℝ)⁻¹

lemma malleExponent_def (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    malleExponent n G = (malleMinIndex n G : ℝ)⁻¹ := by
  rfl

/-- For every nontrivial permutation subgroup $G \neq \bot$,
$\mathrm{malleMinIndex}\,n\,G \ge 1$. -/
theorem malleMinIndex_pos {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥) :
    0 < malleMinIndex n G := by
  have hne := nonIdentityIndices_nonempty hG
  have hval : malleMinIndex n G = (nonIdentityIndices n G).min' hne := by
    simp [malleMinIndex, hne]
  rw [hval]
  have hmem := Finset.min'_mem (nonIdentityIndices n G) hne
  obtain ⟨g, _, hg1, heq⟩ := mem_nonIdentityIndices_iff.mp hmem
  rw [← heq]
  exact permIndex_pos_iff.mpr hg1

/-- Every non-identity element of $G$ has index at least `malleMinIndex n G`. -/
theorem malleMinIndex_le_permIndex {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {g : Equiv.Perm (Fin n)} (hgG : g ∈ G) (hg1 : g ≠ 1) :
    malleMinIndex n G ≤ permIndex n g := by
  have hmem : permIndex n g ∈ nonIdentityIndices n G :=
    mem_nonIdentityIndices_iff.mpr ⟨g, hgG, hg1, rfl⟩
  have hne : (nonIdentityIndices n G).Nonempty := ⟨permIndex n g, hmem⟩
  have hval : malleMinIndex n G = (nonIdentityIndices n G).min' hne := by
    simp [malleMinIndex, hne]
  rw [hval]
  exact Finset.min'_le _ _ hmem

/-- For $G \neq \bot$ and $n \ge 1$, `malleMinIndex n G ≤ n - 1`. -/
theorem malleMinIndex_le_pred {n : ℕ} (hn : 1 ≤ n) {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : G ≠ ⊥) :
    malleMinIndex n G ≤ n - 1 := by
  have hne := nonIdentityIndices_nonempty hG
  have hval : malleMinIndex n G = (nonIdentityIndices n G).min' hne := by
    simp [malleMinIndex, hne]
  rw [hval]
  obtain ⟨g, _, _, heq⟩ := mem_nonIdentityIndices_iff.mp (Finset.min'_mem _ hne)
  rw [← heq]
  exact permIndex_le_pred hn g

/-- For every nontrivial permutation subgroup $G \neq \bot$, $a(G) > 0$. -/
theorem malleExponent_pos {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥) :
    0 < malleExponent n G := by
  rw [malleExponent]
  exact inv_pos.mpr (Nat.cast_pos.mpr (malleMinIndex_pos hG))

/-- For every nontrivial permutation subgroup $G \neq \bot$, $a(G) \le 1$. -/
theorem malleExponent_le_one {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥) :
    malleExponent n G ≤ 1 := by
  rw [malleExponent]
  have h1 : (1 : ℝ) ≤ (malleMinIndex n G : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (malleMinIndex_pos hG)
  exact inv_le_one_of_one_le₀ h1

/-- For $n \ge 2$ and $G \neq \bot$, $(n - 1)^{-1} \le a(G)$. -/
theorem inv_pred_le_malleExponent {n : ℕ} (hn : 2 ≤ n) {G : Subgroup (Equiv.Perm (Fin n))}
    (hG : G ≠ ⊥) :
    ((n - 1 : ℕ) : ℝ)⁻¹ ≤ malleExponent n G := by
  rw [malleExponent]
  have hpos : (0 : ℝ) < (malleMinIndex n G : ℝ) := Nat.cast_pos.mpr (malleMinIndex_pos hG)
  have hpred_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (malleMinIndex n G : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast malleMinIndex_le_pred (by omega) hG
  exact (inv_le_inv₀ hpred_pos hpos).mpr hle

/-- Explicit evaluation $a(S_2) = 1$ on the symmetric group $S_2$. -/
@[simp]
theorem malleExponent_top_two : malleExponent 2 ⊤ = 1 := by
  have hG : (⊤ : Subgroup (Equiv.Perm (Fin 2))) ≠ ⊥ := by
    intro h
    have hswap : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ∈ (⊤ : Subgroup (Equiv.Perm (Fin 2))) :=
      Subgroup.mem_top _
    rw [h, Subgroup.mem_bot] at hswap
    have h01 : (Equiv.swap (0 : Fin 2) 1) 0 = (1 : Equiv.Perm (Fin 2)) 0 :=
      congrArg (fun σ ↦ σ 0) hswap
    simp at h01
  have hle1 : malleMinIndex 2 ⊤ ≤ 1 := malleMinIndex_le_pred (by omega) hG
  have hge1 : 1 ≤ malleMinIndex 2 ⊤ := malleMinIndex_pos hG
  have hm : malleMinIndex 2 ⊤ = 1 := le_antisymm hle1 hge1
  simp [malleExponent, hm]

/-- Cyclic shift permutation $i \mapsto i + 1 \pmod{p}$ on $\mathrm{Fin}\,p$. -/
def cyclicShiftPerm (p : ℕ) [NeZero p] : Equiv.Perm (Fin p) where
  toFun i := ⟨(i.1 + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩
  invFun i := ⟨(i.1 + (p - 1)) % p, Nat.mod_lt _ (NeZero.pos p)⟩
  left_inv i := by
    ext
    have hp : 1 ≤ p := NeZero.pos p
    have hi : i.1 < p := i.2
    calc ((i.1 + 1) % p + (p - 1)) % p
        = (i.1 + 1 + (p - 1)) % p := Nat.mod_add_mod _ _ _
      _ = (i.1 + p) % p := by congr 1; omega
      _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv i := by
    ext
    have hp : 1 ≤ p := NeZero.pos p
    have hi : i.1 < p := i.2
    calc ((i.1 + (p - 1)) % p + 1) % p
        = (i.1 + (p - 1) + 1) % p := Nat.mod_add_mod _ _ _
      _ = (i.1 + p) % p := by congr 1; omega
      _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Regular cyclic subgroup $C_p \le S_p$ generated by `cyclicShiftPerm p`. -/
def cyclicShiftSubgroup (p : ℕ) [NeZero p] : Subgroup (Equiv.Perm (Fin p)) :=
  Subgroup.zpowers (cyclicShiftPerm p)

private lemma cyclicShiftPerm_pow_apply (p : ℕ) [NeZero p] (k : ℕ) (i : Fin p) :
    ((cyclicShiftPerm p ^ k) i).1 = (i.1 + k) % p := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change (((cyclicShiftPerm p ^ k) i).1 + 1) % p = (i.1 + (k + 1)) % p
      rw [ih i, Nat.mod_add_mod, Nat.add_assoc]

/-- For every prime $p$, the regular cyclic permutation group $C_p \le S_p$ has Malle exponent
$a(C_p) = (p - 1)^{-1}$. -/
theorem malleExponent_cyclicShiftSubgroup_prime {p : ℕ} [NeZero p] (hp : p.Prime) :
    malleExponent p (cyclicShiftSubgroup p) = ((p - 1 : ℕ) : ℝ)⁻¹ := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hshift_ne : cyclicShiftPerm p ≠ 1 := by
    intro h1
    have h0 := congrArg (fun σ : Equiv.Perm (Fin p) ↦ (σ ⟨0, hp.pos⟩).1) h1
    simp [cyclicShiftPerm, Nat.mod_eq_of_lt hp.one_lt] at h0
  have hG : cyclicShiftSubgroup p ≠ ⊥ := by
    intro hbot
    have hmem : cyclicShiftPerm p ∈ cyclicShiftSubgroup p := Subgroup.mem_zpowers _
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hshift_ne hmem
  have hpow_p : cyclicShiftPerm p ^ p = 1 := by
    ext i
    rw [cyclicShiftPerm_pow_apply, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    rfl
  have hord : orderOf (cyclicShiftPerm p) = p := orderOf_eq_prime hpow_p hshift_ne
  have horb1 : permOrbitCount p (cyclicShiftPerm p) = 1 := by
    let s := MulAction.orbitRel (Subgroup.zpowers (cyclicShiftPerm p)) (Fin p)
    have hsub : Subsingleton
        (MulAction.orbitRel.Quotient (Subgroup.zpowers (cyclicShiftPerm p)) (Fin p)) := by
      refine ⟨Quotient.ind₂ fun a b ↦ Quotient.sound (s := s) ?_⟩
      refine ⟨⟨cyclicShiftPerm p ^ ((p + a.1 - b.1) % p),
        pow_mem (Subgroup.mem_zpowers _) _⟩, ?_⟩
      ext
      change ((cyclicShiftPerm p ^ ((p + a.1 - b.1) % p)) b).1 = a.1
      rw [cyclicShiftPerm_pow_apply, Nat.add_mod_mod]
      have hb : b.1 < p := b.2
      have ha : a.1 < p := a.2
      have hsum : b.1 + (p + a.1 - b.1) = a.1 + p := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    have _ : Nonempty
        (MulAction.orbitRel.Quotient (Subgroup.zpowers (cyclicShiftPerm p)) (Fin p)) :=
      ⟨Quotient.mk s ⟨0, hp.pos⟩⟩
    exact Nat.card_unique
  have hind_shift : permIndex p (cyclicShiftPerm p) = p - 1 := by
    simp [permIndex, horb1]
  have hall : ∀ g ∈ cyclicShiftSubgroup p, g ≠ 1 → permIndex p g = p - 1 := by
    intro g hg hg1
    have hgpow : ∃ k < p, cyclicShiftPerm p ^ k = g := by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      have hm0 : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hmp : m % (p : ℤ) < p := Int.emod_lt_of_pos m (Nat.cast_pos.mpr hp.pos)
      refine ⟨(m % (p : ℤ)).toNat, by omega, ?_⟩
      calc cyclicShiftPerm p ^ (m % (p : ℤ)).toNat
          = cyclicShiftPerm p ^ (m % (p : ℤ)) := by
            rw [← zpow_natCast, Int.toNat_of_nonneg hm0]
        _ = cyclicShiftPerm p ^ (m % (p : ℤ) + (p : ℤ) * (m / (p : ℤ))) := by
            rw [zpow_add, zpow_mul, zpow_natCast, hpow_p, one_zpow, mul_one]
        _ = cyclicShiftPerm p ^ m := by
            rw [Int.emod_add_mul_ediv]
    obtain ⟨k, hkp, rfl⟩ := hgpow
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hg1 (pow_zero _)
    have hcop : Nat.Coprime k (orderOf (cyclicShiftPerm p)) := by
      rw [hord]
      exact (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
        Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd) hkp).symm
    rw [permIndex_pow_of_coprime p (cyclicShiftPerm p) hcop, hind_shift]
  have hmin : malleMinIndex p (cyclicShiftSubgroup p) = p - 1 := by
    have hne := nonIdentityIndices_nonempty hG
    have hval : malleMinIndex p (cyclicShiftSubgroup p) =
        (nonIdentityIndices p (cyclicShiftSubgroup p)).min' hne := by
      simp [malleMinIndex, hne]
    rw [hval]
    obtain ⟨g, hgG, hg1, heq⟩ := mem_nonIdentityIndices_iff.mp (Finset.min'_mem _ hne)
    rw [← heq]
    exact hall g hgG hg1
  simp [malleExponent, hmin]

end MalleExponent

/-! ### 3. Cyclotomic Galois Action and Malle's $b(F, G)$-Invariant -/

section MalleLogPower

/-- Malle's permutation index descended to conjugacy classes of $G \le S_n$. -/
noncomputable def conjPermIndex (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    ConjClasses G → ℕ :=
  Quotient.lift (fun g : G ↦ permIndex n g.1) fun a b hab ↦ by
    obtain ⟨h, rfl⟩ := isConj_iff.mp hab
    simp

@[simp, grind =]
theorem conjPermIndex_mk (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (g : G) :
    conjPermIndex n G (ConjClasses.mk g) = permIndex n g.1 := by
  rfl

private lemma pow_zmod_val_eq {H : Type*} [Group H] [Finite H] (g : H)
    (u v : (ZMod (Nat.card H))ˣ) :
    (g ^ ((u : ZMod (Nat.card H)).val)) ^ ((v : ZMod (Nat.card H)).val) =
      g ^ (((u * v : (ZMod (Nat.card H))ˣ) : ZMod (Nat.card H)).val) := by
  have _ : Fintype H := Fintype.ofFinite H
  have hcard : Nat.card H = Fintype.card H := Nat.card_eq_fintype_card
  have hge : g ^ Nat.card H = 1 := by rw [hcard]; exact pow_card_eq_one
  rw [← pow_mul]
  have hmod : (u : ZMod (Nat.card H)).val * (v : ZMod (Nat.card H)).val % Nat.card H =
      (((u * v : (ZMod (Nat.card H))ˣ) : ZMod (Nat.card H)).val) := by
    have _ : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
    simp [Units.val_mul, ZMod.val_mul]
  calc g ^ ((u : ZMod (Nat.card H)).val * (v : ZMod (Nat.card H)).val)
      = g ^ ((u : ZMod (Nat.card H)).val * (v : ZMod (Nat.card H)).val % Nat.card H +
          Nat.card H *
            ((u : ZMod (Nat.card H)).val * (v : ZMod (Nat.card H)).val / Nat.card H)) := by
        rw [Nat.mod_add_div]
    _ = g ^ ((u : ZMod (Nat.card H)).val * (v : ZMod (Nat.card H)).val % Nat.card H) *
          (g ^ Nat.card H) ^
            ((u : ZMod (Nat.card H)).val * (v : ZMod (Nat.card H)).val / Nat.card H) := by
        rw [pow_add, pow_mul]
    _ = g ^ (((u * v : (ZMod (Nat.card H))ˣ) : ZMod (Nat.card H)).val) := by
        rw [hge, one_pow, mul_one, hmod]

/-- Power action of $(\mathbb{Z}/|G|\mathbb{Z})^\times$ on `ConjClasses G` via
$u \cdot [g] = [g^u]$. -/
@[instance_reducible]
noncomputable def zmodUnitsConjMulAction {H : Type*} [Group H] [Finite H] :
    MulAction (ZMod (Nat.card H))ˣ (ConjClasses H) where
  smul u := Quotient.lift (fun g : H ↦ ConjClasses.mk (g ^ (u : ZMod (Nat.card H)).val))
    fun a b hab ↦ by
      obtain ⟨h, rfl⟩ := isConj_iff.mp hab
      apply ConjClasses.mk_eq_mk_iff_isConj.mpr
      rw [conj_pow]
      exact isConj_iff.mpr ⟨h, rfl⟩
  one_smul := Quotient.ind fun g ↦ by
    change ConjClasses.mk (g ^ ((1 : ZMod (Nat.card H)).val)) = ConjClasses.mk g
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := H)).ne') with h1 | hgt
    · have hsub : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1.symm).1
      exact congrArg ConjClasses.mk (Subsingleton.elim _ _)
    · have _ : Fact (1 < Nat.card H) := ⟨hgt⟩
      rw [ZMod.val_one, pow_one]
  mul_smul u v := Quotient.ind fun g ↦ by
    change ConjClasses.mk (g ^ (((u * v : (ZMod (Nat.card H))ˣ) : ZMod (Nat.card H)).val)) =
      ConjClasses.mk ((g ^ (v : ZMod (Nat.card H)).val) ^ (u : ZMod (Nat.card H)).val)
    rw [pow_zmod_val_eq, mul_comm u v]

/-- Raising a conjugacy class of $G \le S_n$ to a unit modulo $|G|$ preserves Malle's index. -/
theorem conjPermIndex_zmodSmul (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (u : (ZMod (Nat.card G))ˣ) (c : ConjClasses G) :
    conjPermIndex n G ((zmodUnitsConjMulAction).smul u c) = conjPermIndex n G c := by
  refine Quotient.inductionOn c fun g ↦ ?_
  change permIndex n ((g ^ (u : ZMod (Nat.card G)).val : G) : Equiv.Perm (Fin n)) = permIndex n g.1
  rw [Subgroup.coe_pow]
  have _ : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hcop_card : Nat.Coprime (u : ZMod (Nat.card G)).val (Nat.card G) :=
    ZMod.val_coe_unit_coprime u
  have _ : Fintype G := Fintype.ofFinite G
  have hdvd : orderOf g.1 ∣ Nat.card G := by
    have hcoe : orderOf g.1 = orderOf g := Subgroup.orderOf_coe g
    rw [hcoe, Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  exact permIndex_pow_of_coprime n g.1 (hcop_card.coprime_dvd_right hdvd)

/-- Subtype of conjugacy classes of $G \le S_n$ attaining the minimal non-identity Malle index.
Requiring `0 < conjPermIndex n G c` ensures `MinIndexConjClass n ⊥` is empty (so
`malleLogPower F n ⊥ = 0`), whereas for $G \neq \bot$ every minimal-index class automatically has
positive index. -/
abbrev MinIndexConjClass (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) : Type :=
  {c : ConjClasses G // 0 < conjPermIndex n G c ∧ conjPermIndex n G c = malleMinIndex n G}

/-- For the trivial subgroup $\bot \le S_n$, there are no minimal non-identity index conjugacy
classes. -/
theorem isEmpty_minIndexConjClass_bot (n : ℕ) : IsEmpty (MinIndexConjClass n ⊥) := by
  refine ⟨fun ⟨c, hpos, heq⟩ ↦ ?_⟩
  have hmin : malleMinIndex n ⊥ = 0 := by
    have hempty : ¬ (nonIdentityIndices n ⊥).Nonempty := by
      rintro ⟨m, hm⟩
      obtain ⟨g, hg, hg1, _⟩ := mem_nonIdentityIndices_iff.mp hm
      exact hg1 ((Subgroup.mem_bot.mp hg))
    simp [malleMinIndex, hempty]
  omega

/-- Cyclotomic homomorphism $\mathrm{Gal}(\overline{F}/F) \to (\mathbb{Z}/e\mathbb{Z})^\times$
in characteristic zero. -/
@[expose] noncomputable def galoisCyclotomicHom (F : Type*) [Field F] [CharZero F] (e : ℕ)
    [NeZero e] :
    Gal(AlgebraicClosure F / F) →* (ZMod e)ˣ :=
  have _ : NeZero (e : AlgebraicClosure F) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne e)⟩
  have hc : Nat.card {x // x ∈ rootsOfUnity e (AlgebraicClosure F)} = e :=
    IsAlgClosed.natCard_rootsOfUnity (K := AlgebraicClosure F) (NeZero.pos e)
  (modularCyclotomicCharacter (AlgebraicClosure F) hc).comp
    { toFun := AlgEquiv.toRingEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Cyclotomic action of $\mathrm{Gal}(\overline{F}/F)$ on minimal-index conjugacy classes of
$G \le S_n$. -/
@[expose, instance_reducible]
noncomputable def galMinIndexConjMulAction
    (F : Type*) [Field F] [CharZero F] (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    MulAction Gal(AlgebraicClosure F / F) (MinIndexConjClass n G) :=
  let hne : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  { smul := fun σ c ↦
      ⟨(zmodUnitsConjMulAction).smul (@galoisCyclotomicHom F _ _ (Nat.card G) hne σ) c.1, by
        rw [conjPermIndex_zmodSmul]
        exact c.2⟩
    one_smul := fun c ↦ Subtype.ext <| by
      change (zmodUnitsConjMulAction).smul
        (@galoisCyclotomicHom F _ _ (Nat.card G) hne 1) c.1 = c.1
      rw [map_one]
      exact (zmodUnitsConjMulAction).one_smul c.1
    mul_smul := fun σ τ c ↦ Subtype.ext <| by
      change (zmodUnitsConjMulAction).smul
        (@galoisCyclotomicHom F _ _ (Nat.card G) hne (σ * τ)) c.1 = _
      rw [map_mul]
      exact (zmodUnitsConjMulAction).mul_smul _ _ c.1 }

/-- Scoped `MulAction` instance for $\mathrm{Gal}(\overline{F}/F)$ on `MinIndexConjClass n G`. -/
noncomputable scoped instance instMulActionGalMinIndexConjClass
    (F : Type*) [Field F] [CharZero F] (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    MulAction Gal(AlgebraicClosure F / F) (MinIndexConjClass n G) :=
  galMinIndexConjMulAction F n G

/-- Malle's logarithmic exponent $b(F, G)$, equal to the number of $\mathrm{Gal}(\overline{F}/F)$
cyclotomic orbits on conjugacy classes of $G$ of minimal non-identity index. -/
@[expose] noncomputable def malleLogPower (F : Type*) [Field F] [CharZero F] (n : ℕ)
    (G : Subgroup (Equiv.Perm (Fin n))) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient Gal(AlgebraicClosure F / F) (MinIndexConjClass n G))

lemma malleLogPower_def (F : Type*) [Field F] [CharZero F] (n : ℕ)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    malleLogPower F n G =
      Nat.card (MulAction.orbitRel.Quotient Gal(AlgebraicClosure F / F)
        (MinIndexConjClass n G)) := by
  rfl

/-- For the trivial permutation subgroup $G = \bot$, $b(F, \bot) = 0$. -/
@[simp]
theorem malleLogPower_bot (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    malleLogPower F n ⊥ = 0 := by
  have _ : IsEmpty (MinIndexConjClass n ⊥) := isEmpty_minIndexConjClass_bot n
  have _ : IsEmpty
      (MulAction.orbitRel.Quotient Gal(AlgebraicClosure F / F) (MinIndexConjClass n ⊥)) :=
    ⟨Quotient.ind fun c ↦ isEmptyElim c⟩
  exact Nat.card_of_isEmpty

/-- For every nontrivial permutation subgroup $G \neq \bot$, $b(F, G) \ge 1$. -/
theorem one_le_malleLogPower (F : Type*) [Field F] [CharZero F] {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥) :
    1 ≤ malleLogPower F n G := by
  have hne := nonIdentityIndices_nonempty hG
  have hmem : malleMinIndex n G ∈ nonIdentityIndices n G := by
    have hval : malleMinIndex n G = (nonIdentityIndices n G).min' hne := by
      simp [malleMinIndex, hne]
    rw [hval]
    exact Finset.min'_mem _ hne
  obtain ⟨g, hgG, hg1, heq⟩ := mem_nonIdentityIndices_iff.mp hmem
  have hpos : 0 < conjPermIndex n G (ConjClasses.mk ⟨g, hgG⟩) := by
    simpa [conjPermIndex_mk] using permIndex_pos_iff.mpr hg1
  let c₀ : MinIndexConjClass n G := ⟨ConjClasses.mk ⟨g, hgG⟩, hpos, heq⟩
  let s := MulAction.orbitRel Gal(AlgebraicClosure F / F) (MinIndexConjClass n G)
  have _ : Nonempty
      (MulAction.orbitRel.Quotient Gal(AlgebraicClosure F / F) (MinIndexConjClass n G)) :=
    ⟨Quotient.mk s c₀⟩
  have _ : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  have _ : Finite (MinIndexConjClass n G) := Subtype.finite
  have _ : Finite
      (MulAction.orbitRel.Quotient Gal(AlgebraicClosure F / F) (MinIndexConjClass n G)) :=
    Quot.finite _
  exact Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')

/-- Malle's logarithmic exponent $b(F, G)$ is strictly positive if and only if $G \neq \bot$. -/
theorem malleLogPower_pos_iff (F : Type*) [Field F] [CharZero F] {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} :
    0 < malleLogPower F n G ↔ G ≠ ⊥ := by
  refine ⟨fun hpos hbot ↦ ?_, one_le_malleLogPower F⟩
  subst hbot
  simp at hpos

/-- Explicit evaluation $b(F, S_2) = 1$ over any characteristic-zero field $F$. -/
theorem malleLogPower_top_two (F : Type*) [Field F] [CharZero F] :
    malleLogPower F 2 ⊤ = 1 := by
  have hG : (⊤ : Subgroup (Equiv.Perm (Fin 2))) ≠ ⊥ := by
    intro h
    have hswap : (Equiv.swap (0 : Fin 2) 1) ∈ (⊤ : Subgroup (Equiv.Perm (Fin 2))) :=
      Subgroup.mem_top _
    rw [h, Subgroup.mem_bot] at hswap
    have h01 : (Equiv.swap (0 : Fin 2) 1) 0 = (1 : Equiv.Perm (Fin 2)) 0 :=
      congrArg (fun σ ↦ σ 0) hswap
    simp at h01
  have hswap_ne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
    intro h
    have h01 := congrArg (fun σ ↦ σ 0) h
    simp at h01
  have hswap_pos : 0 < conjPermIndex 2 ⊤ (ConjClasses.mk ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩) :=
    by simpa [conjPermIndex_mk] using permIndex_pos_iff.mpr hswap_ne
  have hswap_min :
      conjPermIndex 2 ⊤ (ConjClasses.mk ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩) =
        malleMinIndex 2 ⊤ := by
    rw [conjPermIndex_mk]
    dsimp only
    have hm_le : malleMinIndex 2 ⊤ ≤ permIndex 2 (Equiv.swap 0 1) :=
      malleMinIndex_le_permIndex (Subgroup.mem_top _) hswap_ne
    have hp_le : permIndex 2 (Equiv.swap 0 1) ≤ 1 := permIndex_le_pred (by omega) _
    have hm_ge : 1 ≤ malleMinIndex 2 ⊤ := malleMinIndex_pos hG
    omega
  let c₀ : MinIndexConjClass 2 ⊤ :=
    ⟨ConjClasses.mk ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩, hswap_pos, hswap_min⟩
  have hsub_cls : Subsingleton (MinIndexConjClass 2 ⊤) := by
    refine ⟨fun c₁ c₂ ↦ Subtype.ext ?_⟩
    obtain ⟨g₁, hg₁⟩ := Quotient.exists_rep c₁.1
    obtain ⟨g₂, hg₂⟩ := Quotient.exists_rep c₂.1
    have hne_swap : ∀ g : (⊤ : Subgroup (Equiv.Perm (Fin 2))),
        0 < conjPermIndex 2 ⊤ (ConjClasses.mk g) → g.1 = Equiv.swap 0 1 := by
      intro ⟨σ, _⟩ hpos
      have hne1 : σ ≠ 1 := permIndex_pos_iff.mp (by simpa [conjPermIndex_mk] using hpos)
      refine Equiv.ext fun i ↦ ?_
      have h0 : σ 0 = 1 := by
        rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h00 | h01
        · exfalso
          apply hne1
          refine Equiv.ext fun j ↦ ?_
          rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
          · exact h00
          · have hj1 : σ 1 ≠ 0 := by
              intro h10
              have := σ.injective (h10.trans h00.symm)
              exact absurd this (by decide)
            rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h10 | h11
            · exact absurd h10 hj1
            · exact h11
        · exact h01
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa using h0
      · have h1 : σ 1 = 0 := by
          rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h10 | h11
          · exact h10
          · exfalso
            have := σ.injective (h11.trans h0.symm)
            exact absurd this (by decide)
        simpa using h1
    have h1_pos : 0 < conjPermIndex 2 ⊤ (ConjClasses.mk g₁) := by
      change 0 < conjPermIndex 2 ⊤ ⟦g₁⟧
      rw [hg₁]
      exact c₁.2.1
    have h2_pos : 0 < conjPermIndex 2 ⊤ (ConjClasses.mk g₂) := by
      change 0 < conjPermIndex 2 ⊤ ⟦g₂⟧
      rw [hg₂]
      exact c₂.2.1
    have h1eq : g₁.1 = Equiv.swap 0 1 := hne_swap g₁ h1_pos
    have h2eq : g₂.1 = Equiv.swap 0 1 := hne_swap g₂ h2_pos
    have hg : g₁ = g₂ := Subtype.ext (h1eq.trans h2eq.symm)
    rw [← hg₁, ← hg₂, hg]
  let s := MulAction.orbitRel Gal(AlgebraicClosure F / F) (MinIndexConjClass 2 ⊤)
  have _ : Nonempty
      (MulAction.orbitRel.Quotient Gal(AlgebraicClosure F / F) (MinIndexConjClass 2 ⊤)) :=
    ⟨Quotient.mk s c₀⟩
  have _ : Subsingleton
      (MulAction.orbitRel.Quotient Gal(AlgebraicClosure F / F) (MinIndexConjClass 2 ⊤)) :=
    ⟨Quotient.ind₂ fun a b ↦ congrArg (Quotient.mk _) (Subsingleton.elim a b)⟩
  exact Nat.card_unique

/-- Upper bound $b(F, G) \le |G|$. -/
theorem malleLogPower_le_card (F : Type*) [Field F] [CharZero F] (n : ℕ)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    malleLogPower F n G ≤ Nat.card G := by
  let s := MulAction.orbitRel Gal(AlgebraicClosure F / F) (MinIndexConjClass n G)
  have _ : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  have _ : Finite (MinIndexConjClass n G) := Subtype.finite
  calc malleLogPower F n G
      ≤ Nat.card (MinIndexConjClass n G) :=
        Nat.card_le_card_of_surjective (Quotient.mk s) Quotient.mk_surjective
    _ ≤ Nat.card (ConjClasses G) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ Nat.card G := Nat.card_le_card_of_surjective ConjClasses.mk ConjClasses.mk_surjective

end MalleLogPower

/-! ### 4. Permutation Galois Extensions, Relative Discriminant Norm, and Malle's Conjecture -/

section MalleConjectureStatement

/-- Permutation representation of $\mathrm{Gal}(E/F)$ acting by postcomposition on $F$-embeddings
$K \hookrightarrow_F E$. -/
@[expose] def galoisEmbeddingPermHom (F K E : Type*) [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] :
    Gal(E / F) →* Equiv.Perm (K →ₐ[F] E) where
  toFun σ :=
    { toFun := fun φ ↦ σ.toAlgHom.comp φ
      invFun := fun φ ↦ σ.symm.toAlgHom.comp φ
      left_inv := fun φ ↦ AlgHom.ext fun x ↦ σ.symm_apply_apply (φ x)
      right_inv := fun φ ↦ AlgHom.ext fun x ↦ σ.apply_symm_apply (φ x) }
  map_one' := Equiv.ext fun _φ ↦ AlgHom.ext fun _ ↦ rfl
  map_mul' _ _ := Equiv.ext fun _φ ↦ AlgHom.ext fun _ ↦ rfl

/-- Multiplicative equivalence $\mathrm{Perm}(\alpha) \simeq^* \mathrm{Perm}(\beta)$ induced by a
bijection $e : \alpha \simeq \beta$. -/
@[expose] def permCongrMulEquiv {α β : Type*} (e : α ≃ β) :
    Equiv.Perm α ≃* Equiv.Perm β :=
  { Equiv.permCongr e with
    map_mul' := fun f g ↦ by
      ext x
      simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply] }

/-- An intermediate extension $K/F$ inside $\overline{F}$ has permutation Galois group
$G \le S_n$ if $[K : F] = n$ and the action of $\mathrm{Gal}(K^{\mathrm{nc}}/F)$ on the
$F$-embeddings $K \hookrightarrow_F K^{\mathrm{nc}}$ into the normal closure $K^{\mathrm{nc}}$ is
permutation-isomorphic to $G$. -/
@[expose] def HasPermGaloisGroup (F : Type*) [Field F] (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (K : IntermediateField F (AlgebraicClosure F)) : Prop :=
  Module.finrank F K = n ∧
    ∃ e : Fin n ≃ (K →ₐ[F] IntermediateField.normalClosure F K (AlgebraicClosure F)),
      Subgroup.map (permCongrMulEquiv e).symm.toMonoidHom
        (galoisEmbeddingPermHom F K
          (IntermediateField.normalClosure F K (AlgebraicClosure F))).range = G

@[grind =]
theorem hasPermGaloisGroup_iff {F : Type*} [Field F] {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} {K : IntermediateField F (AlgebraicClosure F)} :
    HasPermGaloisGroup F n G K ↔
      Module.finrank F K = n ∧
        ∃ e : Fin n ≃ (K →ₐ[F] IntermediateField.normalClosure F K (AlgebraicClosure F)),
          Subgroup.map (permCongrMulEquiv e).symm.toMonoidHom
            (galoisEmbeddingPermHom F K
              (IntermediateField.normalClosure F K (AlgebraicClosure F))).range = G := by
  rfl

/-- Any finite intermediate extension $K/F$ inside $\overline{F}$ over a number field $F$ is
itself a number field. -/
theorem numberField_intermediateField (F : Type*) [Field F] [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K] :
    NumberField K :=
  have _ : FiniteDimensional ℚ K := Module.Finite.trans F K
  {}

/-- Absolute norm $N_{F/\mathbb{Q}}(\mathfrak{d}_{K/F})$ of the relative discriminant ideal
$\mathfrak{d}_{K/F} = \mathrm{N}_{K/F}(\mathfrak{D}_{K/F})$ of a finite extension $K/F$ inside
$\overline{F}$. -/
@[expose] noncomputable def relDiscrNorm (F : Type*) [Field F] [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K] : ℕ :=
  have _ : NumberField K := numberField_intermediateField F K
  Ideal.absNorm (Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 K)))

lemma relDiscrNorm_def (F : Type*) [Field F] [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K] :
    relDiscrNorm F K =
      have _ : NumberField K := numberField_intermediateField F K
      Ideal.absNorm (Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 K))) := by
  rfl

/-- Equivalence between `relDiscrNorm F K` and the absolute norm of Dedekind's different ideal
$\mathfrak{D}_{K/F}$. -/
theorem relDiscrNorm_eq_absNorm_differentIdeal (F : Type*) [Field F] [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K] :
    relDiscrNorm F K =
      have _ : NumberField K := numberField_intermediateField F K
      Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K)) := by
  have _ : NumberField K := numberField_intermediateField F K
  exact Ideal.absNorm_relNorm (𝓞 F) (𝓞 K) (differentIdeal (𝓞 F) (𝓞 K))

/-- Number of degree-$n$ extensions $K/F$ inside $\overline{F}$ with permutation Galois group
$G \le S_n$ and relative discriminant norm at most $B$. -/
@[expose] noncomputable def malleExtensionCount (F : Type*) [Field F] [NumberField F]
    (n : ℕ) (hn : 1 ≤ n) (G : Subgroup (Equiv.Perm (Fin n))) (B : ℝ) : ℕ :=
  Set.ncard {K : IntermediateField F (AlgebraicClosure F) |
    ∃ hK : HasPermGaloisGroup F n G K,
      (@relDiscrNorm F _ _ K
        (FiniteDimensional.of_finrank_pos (by rw [hK.1]; exact hn)) : ℝ) ≤ B}

lemma malleExtensionCount_def (F : Type*) [Field F] [NumberField F]
    (n : ℕ) (hn : 1 ≤ n) (G : Subgroup (Equiv.Perm (Fin n))) (B : ℝ) :
    malleExtensionCount F n hn G B =
      Set.ncard {K : IntermediateField F (AlgebraicClosure F) |
        ∃ hK : HasPermGaloisGroup F n G K,
          (@relDiscrNorm F _ _ K
            (FiniteDimensional.of_finrank_pos (by rw [hK.1]; exact hn)) : ℝ) ≤ B} := by
  rfl

/-- Malle's weak asymptotic bounds (2002) for a fixed number field $F$, degree $n \ge 1$, and
permutation subgroup $G \le S_n$:
$B^{a(G)} \ll_{F, G} N(F, G; B) \ll_{F, G, \varepsilon} B^{a(G) + \varepsilon}$ for every
$\varepsilon > 0$. -/
@[expose] def HasMalleWeakBounds (F : Type*) [Field F] [NumberField F] (n : ℕ) (hn : 1 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  (fun B : ℝ ↦ B ^ malleExponent n G) =O[atTop]
      (fun B : ℝ ↦ (malleExtensionCount F n hn G B : ℝ)) ∧
    ∀ ε : ℝ, 0 < ε →
      (fun B : ℝ ↦ (malleExtensionCount F n hn G B : ℝ)) =O[atTop]
        (fun B : ℝ ↦ B ^ (malleExponent n G + ε))

theorem hasMalleWeakBounds_iff (F : Type*) [Field F] [NumberField F] (n : ℕ) (hn : 1 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    HasMalleWeakBounds F n hn G ↔
      (fun B : ℝ ↦ B ^ malleExponent n G) =O[atTop]
          (fun B : ℝ ↦ (malleExtensionCount F n hn G B : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε →
          (fun B : ℝ ↦ (malleExtensionCount F n hn G B : ℝ)) =O[atTop]
            (fun B : ℝ ↦ B ^ (malleExponent n G + ε)) := by
  rfl

/-- Malle's strong asymptotic predicate (2004) for a fixed number field $F$, degree $n \ge 1$, and
permutation subgroup $G \le S_n$: there exists $c > 0$ such that
$N(F, G; B) \sim c \cdot B^{a(G)} (\log B)^{b(F, G) - 1}$ as $B \to \infty$.

Note: While this asymptotic holds for many families of groups (such as abelian groups and $S_n$
for $n \le 5$), universal quantification over all $(F, n, G)$ fails for Klüners' (2005)
counterexample $G = C_3 \wr C_2 \le S_6$ over $F = \mathbb{Q}$. -/
@[expose] def HasMalleAsymptotic (F : Type*) [Field F] [NumberField F] (n : ℕ) (hn : 1 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (fun B : ℝ ↦ (malleExtensionCount F n hn G B : ℝ)) ~[atTop]
      (fun B : ℝ ↦ c * Real.mallePowModel (malleExponent n G)
        ((malleLogPower F n G : ℝ) - 1) B)

theorem hasMalleAsymptotic_iff (F : Type*) [Field F] [NumberField F] (n : ℕ) (hn : 1 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    HasMalleAsymptotic F n hn G ↔
      ∃ c : ℝ, 0 < c ∧
        (fun B : ℝ ↦ (malleExtensionCount F n hn G B : ℝ)) ~[atTop]
          (fun B : ℝ ↦ c * Real.mallePowModel (malleExponent n G)
            ((malleLogPower F n G : ℝ) - 1) B) := by
  rfl

/-- **Malle's Conjecture (weak form, 2002)**: for every number field $F$, integer $n \ge 2$, and
nontrivial transitive permutation subgroup $G \le S_n$, the counting function of degree-$n$
extensions $K/F$ with permutation Galois group $G$ and relative discriminant norm $\le B$ satisfies
$B^{a(G)} \ll_{F, G} N(F, G; B) \ll_{F, G, \varepsilon} B^{a(G) + \varepsilon}$ for every
$\varepsilon > 0$.

Ref: G. Malle, *On the distribution of Galois groups*, J. Number Theory 92 (2002), 315–329.
(The 2004 strong asymptotic `HasMalleAsymptotic` is kept parameterized by $(F, n, G)$ since
universal quantification fails for $G = C_3 \wr C_2 \le S_6$ over $\mathbb{Q}$; see
J. Klüners, C. R. Math. Acad. Sci. Paris 340 (2005), 411–414.) -/
@[expose] def MalleConjecture.{u} : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (n : ℕ) (hn : 2 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → MulAction.IsPretransitive G (Fin n) →
    HasMalleWeakBounds F n (by omega) G

lemma malleConjecture_def.{u} :
    MalleConjecture.{u} =
      (∀ (F : Type u) [Field F] [NumberField F] (n : ℕ) (hn : 2 ≤ n)
        (G : Subgroup (Equiv.Perm (Fin n))),
        G ≠ ⊥ → MulAction.IsPretransitive G (Fin n) →
        HasMalleWeakBounds F n (by omega) G) := by
  rfl

theorem malleConjecture_iff.{u} :
    MalleConjecture.{u} ↔
      ∀ (F : Type u) [Field F] [NumberField F] (n : ℕ) (hn : 2 ≤ n)
        (G : Subgroup (Equiv.Perm (Fin n))),
        G ≠ ⊥ → MulAction.IsPretransitive G (Fin n) →
        ((fun B : ℝ ↦ B ^ malleExponent n G) =O[atTop]
            (fun B : ℝ ↦ (malleExtensionCount F n (by omega) G B : ℝ)) ∧
          ∀ ε : ℝ, 0 < ε →
            (fun B : ℝ ↦ (malleExtensionCount F n (by omega) G B : ℝ)) =O[atTop]
              (fun B : ℝ ↦ B ^ (malleExponent n G + ε))) := by
  rfl

/-- For any nontrivial group $G \neq \bot$, Malle's 2004 strong asymptotic `HasMalleAsymptotic`
implies Malle's 2002 weak bounds `HasMalleWeakBounds`. -/
theorem HasMalleAsymptotic.hasMalleWeakBounds
    {F : Type*} [Field F] [NumberField F] {n : ℕ} {hn : 1 ≤ n}
    {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥)
    (hAsymp : HasMalleAsymptotic F n hn G) :
    HasMalleWeakBounds F n hn G := by
  obtain ⟨c, hc, hasymp⟩ := hAsymp
  have hb : 0 ≤ (malleLogPower F n G : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (malleLogPower F n G : ℝ) := by
      exact_mod_cast one_le_malleLogPower F hG
    linarith
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · have hmodel :
        (fun B : ℝ ↦ B ^ malleExponent n G) =O[atTop]
          (fun B : ℝ ↦ c * Real.mallePowModel (malleExponent n G)
            ((malleLogPower F n G : ℝ) - 1) B) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨c⁻¹, ?_⟩
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with B hB
      have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos 1) hB
      have hlog1 : 1 ≤ Real.log B := by
        have := Real.log_le_log (Real.exp_pos 1) hB
        simpa using this
      have hpow1 : 1 ≤ (Real.log B) ^ ((malleLogPower F n G : ℝ) - 1) :=
        Real.one_le_rpow hlog1 hb
      have hle_model : B ^ malleExponent n G ≤
          Real.mallePowModel (malleExponent n G) ((malleLogPower F n G : ℝ) - 1) B := by
        rw [Real.mallePowModel_apply]
        calc B ^ malleExponent n G
            = B ^ malleExponent n G * 1 := (mul_one _).symm
          _ ≤ B ^ malleExponent n G * (Real.log B) ^ ((malleLogPower F n G : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hpow1 (Real.rpow_nonneg hBpos.le _)
      have hnorm_lhs : ‖B ^ malleExponent n G‖ = B ^ malleExponent n G :=
        Real.norm_of_nonneg (Real.rpow_nonneg hBpos.le _)
      have hnorm_rhs : ‖c * Real.mallePowModel (malleExponent n G)
          ((malleLogPower F n G : ℝ) - 1) B‖ =
          c * Real.mallePowModel (malleExponent n G) ((malleLogPower F n G : ℝ) - 1) B :=
        Real.norm_of_nonneg (mul_nonneg hc.le
          (Real.mallePowModel_pos
            (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hB)).le)
      rw [hnorm_lhs, hnorm_rhs]
      calc B ^ malleExponent n G
          = c⁻¹ * (c * B ^ malleExponent n G) := by
            field_simp [hc.ne']
        _ ≤ c⁻¹ * (c * Real.mallePowModel (malleExponent n G)
            ((malleLogPower F n G : ℝ) - 1) B) := by
            gcongr
    exact hmodel.trans hasymp.symm.isBigO
  · have hlt : malleExponent n G < malleExponent n G + ε := lt_add_of_pos_right _ hε
    have ho : Real.mallePowModel (malleExponent n G) ((malleLogPower F n G : ℝ) - 1) =o[atTop]
        Real.mallePowModel (malleExponent n G + ε) 0 :=
      Real.isLittleO_mallePowModel_of_lt_exp hlt ((malleLogPower F n G : ℝ) - 1) 0
    have ho_eq : Real.mallePowModel (malleExponent n G + ε) 0 =
        fun B : ℝ ↦ B ^ (malleExponent n G + ε) := funext fun B ↦ by
      simp [Real.mallePowModel_apply]
    rw [ho_eq] at ho
    exact hasymp.isBigO.trans (ho.const_mul_left c).isBigO

/-- Conditional consequence: under `HasMalleWeakBounds`, the counting function of degree-$n$
$G$-extensions of $F$ of bounded discriminant diverges to $+\infty$ as $B \to \infty$. -/
theorem tendsto_malleExtensionCount_atTop_of_hasMalleWeakBounds
    {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥)
    (hWeak : HasMalleWeakBounds F n hn G) :
    Tendsto (fun B : ℝ ↦ (malleExtensionCount F n hn G B : ℝ)) atTop atTop := by
  have ha : 0 < malleExponent n G := malleExponent_pos hG
  have hpow : Tendsto (fun B : ℝ ↦ B ^ malleExponent n G) atTop atTop := tendsto_rpow_atTop ha
  obtain ⟨C, hCev⟩ := Asymptotics.isBigO_iff.mp hWeak.1
  rw [Filter.tendsto_atTop]
  intro M
  have hM : ∀ᶠ B : ℝ in atTop, max 1 (|C| * M + 1) ≤ B ^ malleExponent n G :=
    (Filter.tendsto_atTop.mp hpow) (max 1 (|C| * M + 1))
  filter_upwards [hCev, hM, eventually_gt_atTop (0 : ℝ)] with B hCB hBM hBpos
  have hle_b : ‖B ^ malleExponent n G‖ ≤ C * ‖(malleExtensionCount F n hn G B : ℝ)‖ := hCB
  have hnorm_f : ‖B ^ malleExponent n G‖ = B ^ malleExponent n G :=
    Real.norm_of_nonneg (Real.rpow_nonneg hBpos.le _)
  have hnorm_g : ‖(malleExtensionCount F n hn G B : ℝ)‖ = (malleExtensionCount F n hn G B : ℝ) :=
    Real.norm_of_nonneg (Nat.cast_nonneg _)
  rw [hnorm_f, hnorm_g] at hle_b
  have hCpos : 0 < C := by
    by_contra! hCle
    have h1 : 1 ≤ B ^ malleExponent n G := le_trans (le_max_left _ _) hBM
    have hnonpos : C * (malleExtensionCount F n hn G B : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hCle (Nat.cast_nonneg _)
    linarith
  have hCM : C * M < B ^ malleExponent n G := by
    have h2 : |C| * M + 1 ≤ B ^ malleExponent n G := le_trans (le_max_right _ _) hBM
    have hCabs : |C| = C := abs_of_pos hCpos
    rw [hCabs] at h2
    linarith
  have hmul : C * M < C * (malleExtensionCount F n hn G B : ℝ) := lt_of_lt_of_le hCM hle_b
  exact (mul_lt_mul_iff_right₀ hCpos).mp hmul |>.le

/-- Conditional consequence: under `MalleConjecture`, the counting function of degree-$n$
$G$-extensions of $F$ of bounded discriminant diverges to $+\infty$ as $B \to \infty$ (solving the
inverse Galois problem for transitive permutation groups over $F$). -/
theorem tendsto_malleExtensionCount_atTop_of_malleConjecture.{u}
    (hMalle : MalleConjecture.{u}) (F : Type u) [Field F] [NumberField F]
    {n : ℕ} (hn : 2 ≤ n) (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (htrans : MulAction.IsPretransitive G (Fin n)) :
    Tendsto (fun B : ℝ ↦ (malleExtensionCount F n (by omega) G B : ℝ)) atTop atTop :=
  tendsto_malleExtensionCount_atTop_of_hasMalleWeakBounds (by omega) hG
    (hMalle F n hn G hG htrans)

/-- Conditional consequence: for any nontrivial group $G \neq \bot$ satisfying `HasMalleAsymptotic`,
the counting function diverges to $+\infty$ as $B \to \infty$. -/
theorem tendsto_malleExtensionCount_atTop_of_hasMalleAsymptotic
    {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥)
    (hAsymp : HasMalleAsymptotic F n hn G) :
    Tendsto (fun B : ℝ ↦ (malleExtensionCount F n hn G B : ℝ)) atTop atTop :=
  tendsto_malleExtensionCount_atTop_of_hasMalleWeakBounds hn hG
    (hAsymp.hasMalleWeakBounds hG)

/-- Joint satisfiability witness for the hypotheses of `MalleConjecture`: over $\mathbb{Q}$,
$n = 2$, and $G = \top \le S_2$ are nontrivial and transitive, with $a(S_2) = 1$ and
$b(\mathbb{Q}, S_2) = 1$. -/
example :
    (2 : ℕ) ≤ 2 ∧
      (⊤ : Subgroup (Equiv.Perm (Fin 2))) ≠ ⊥ ∧
      MulAction.IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2) ∧
      malleExponent 2 ⊤ = 1 ∧
      malleLogPower ℚ 2 ⊤ = 1 := by
  refine ⟨le_rfl, ?_, ?_, malleExponent_top_two, malleLogPower_top_two ℚ⟩
  · intro h
    have hswap : (Equiv.swap (0 : Fin 2) 1) ∈ (⊤ : Subgroup (Equiv.Perm (Fin 2))) :=
      Subgroup.mem_top _
    rw [h, Subgroup.mem_bot] at hswap
    have h01 : (Equiv.swap (0 : Fin 2) 1) 0 = (1 : Equiv.Perm (Fin 2)) 0 :=
      congrArg (fun σ ↦ σ 0) hswap
    simp at h01
  · refine ⟨fun i j ↦ ?_⟩
    exact ⟨⟨Equiv.swap i j, Subgroup.mem_top _⟩, by simp⟩

end MalleConjectureStatement

end PaperLib.NumberField
