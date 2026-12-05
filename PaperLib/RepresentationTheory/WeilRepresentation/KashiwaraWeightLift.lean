module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kashiwara–Vergne Highest-Weight Lift for Compact–Hermitian Unitary Dual Pairs

Formalizes the highest-weight correspondence of Kashiwara–Vergne (1978, Theorem 7.2) and Howe
(1989, Theorem 8) for `(U(m), U(r, s))`: bounded-depth `U(m)` signatures (`kashiwaraSigEquiv`),
the `[Field K] [CharZero K]` highest-weight shift `kvShiftedWeight` on `U(r) × U(s)` with
`Fin.rev` dominance preservation, injectivity, parity/support image characterization, and
`(r, s) ↔ (s, r)` duality, Harish-Chandra holomorphic discrete series stability (`r + s ≤ m`) and
Capelli–Casimir matching (`casimirHermitian_eq_unitary`), tube-domain Gaussian test weights,
pluriharmonic bideterminants, guarded metaplectic factors, sharpness counterexamples, and closed
`0`-binder ground realizations at `(4, 2, 2)` and `(5, 3, 2)`.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace RepresentationTheory.WeilRepresentation.KashiwaraWeightLift

/-! ### Section 1: Guarded arithmetic and dominant bipartite signatures -/

/-- Guarded natural-number subtraction requiring an explicit proof that `b ≤ a`. -/
def subGuard (a b : ℕ) (h : b ≤ a) : ℕ :=
  (⟨a - b, rfl, h⟩ : { n : ℕ // n = a - b ∧ b ≤ a }).1
/-- Guarded subtraction of a natural number from itself vanishes. -/
@[scoped simp] theorem subGuard_self (a : ℕ) : subGuard a a (le_refl a) = 0 := Nat.sub_self a
/-- Adding the subtrahend back to a guarded difference recovers the minuend. -/
theorem add_subGuard_eq (a b : ℕ) (h : b ≤ a) : b + subGuard a b h = a := Nat.add_sub_of_le h
/-- Guarded subtraction of `b` from `a + b` recovers `a`. -/
@[scoped simp]
theorem subGuard_add_right (a b : ℕ) : subGuard (a + b) b (Nat.le_add_left b a) = a :=
  Nat.add_sub_cancel a b
/-- A guarded difference never exceeds its minuend. -/
theorem subGuard_le_left (a b : ℕ) (h : b ≤ a) : subGuard a b h ≤ a := Nat.sub_le a b
/-- Dominance condition on an `n`-tuple of natural numbers (weakly decreasing along `Fin n`). -/
def IsDominantNat {n : ℕ} (a : Fin n → ℕ) : Prop := ∀ i j : Fin n, i ≤ j → a j ≤ a i
/-- Dominance condition on an `m`-tuple of integers representing a `U(m)` highest weight. -/
def IsDominantInt {m : ℕ} (μ : Fin m → ℤ) : Prop := ∀ i j : Fin m, i ≤ j → μ j ≤ μ i
/-- Dominance condition on an `n`-tuple over an ordered field `K`. -/
def IsDominantField {K : Type*} [LinearOrder K] {n : ℕ} (w : Fin n → K) : Prop :=
  ∀ i j : Fin n, i ≤ j → w j ≤ w i
/-- Every constant natural-number tuple is dominant. -/
theorem isDominantNat_const (n c : ℕ) : IsDominantNat (Function.const (Fin n) c) :=
  fun _ _ _ ↦ le_refl c
/-- The zero natural-number tuple is dominant. -/
theorem isDominantNat_zero (n : ℕ) : IsDominantNat (0 : Fin n → ℕ) := fun _ _ _ ↦ le_refl 0
/-- The zero integer weight of `U(m)` is dominant. -/
theorem isDominantInt_zero (m : ℕ) : IsDominantInt (0 : Fin m → ℤ) := fun _ _ _ ↦ le_refl 0
/-- Number of strictly positive entries of a positive-part partition `a : Fin r → ℕ`. -/
def posSupportLen {r : ℕ} (a : Fin r → ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin r ↦ 0 < a i)).card
/-- Number of strictly positive entries of a negative-part partition `b : Fin s → ℕ`. -/
def negSupportLen {s : ℕ} (b : Fin s → ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin s ↦ 0 < b j)).card
/-- The positive support length of `a : Fin r → ℕ` never exceeds `r`. -/
theorem posSupportLen_le {r : ℕ} (a : Fin r → ℕ) : posSupportLen a ≤ r := by
  simpa only [posSupportLen, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin r)) (fun i : Fin r ↦ 0 < a i)
/-- The negative support length of `b : Fin s → ℕ` never exceeds `s`. -/
theorem negSupportLen_le {s : ℕ} (b : Fin s → ℕ) : negSupportLen b ≤ s := by
  simpa only [negSupportLen, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin s)) (fun j : Fin s ↦ 0 < b j)
/-- The zero tuple on `Fin r` has zero positive support length. -/
@[scoped simp]
theorem posSupportLen_zero (r : ℕ) : posSupportLen (0 : Fin r → ℕ) = 0 := by simp [posSupportLen]
/-- The zero tuple on `Fin s` has zero negative support length. -/
@[scoped simp]
theorem negSupportLen_zero (s : ℕ) : negSupportLen (0 : Fin s → ℕ) = 0 := by simp [negSupportLen]
/-- For a dominant tuple `a : Fin r → ℕ`, `i.val < posSupportLen a` holds iff `0 < a i`. -/
theorem lt_posSupportLen_iff {r : ℕ} {a : Fin r → ℕ} (ha : IsDominantNat a) (i : Fin r) :
    i.val < posSupportLen a ↔ 0 < a i := by
  refine ⟨fun hlt ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra hnot
    have hai : a i = 0 := Nat.eq_zero_of_not_pos hnot
    let U : Finset (Fin r) := Finset.univ.filter (fun k : Fin r ↦ k < i)
    have hsub : Finset.univ.filter (fun k : Fin r ↦ 0 < a k) ≤ U := fun k hk ↦ by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hge
      have hle : a k ≤ a i := ha i k (le_of_not_gt hge)
      omega
    let g : {k : Fin r // k ∈ U} → Fin i.val :=
      fun k ↦ ⟨k.1.val, Fin.lt_def.mp (Finset.mem_filter.mp k.2).2⟩
    have hcard₁ : posSupportLen a ≤ U.card := Finset.card_le_card hsub
    have hcard₂ : U.card ≤ i.val := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using
        Fintype.card_le_of_injective g (fun x y h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h)))
    omega
  · let T : Finset (Fin r) := Finset.univ.filter (fun k : Fin r ↦ k ≤ i)
    have hsub : T ≤ Finset.univ.filter (fun k : Fin r ↦ 0 < a k) := fun k hk ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hpos (ha k i hk)
    let emb : Fin (i.val + 1) ↪ {k : Fin r // k ∈ T} :=
      ⟨fun m ↦ ⟨⟨m.val, Nat.lt_of_lt_of_le m.isLt i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.le_of_lt_succ m.isLt)⟩⟩,
        fun m₁ m₂ hm ↦ Fin.ext (Fin.mk.inj (Subtype.mk.inj hm))⟩
    have hcard₁ : T.card ≤ posSupportLen a := Finset.card_le_card hsub
    have hcard₂ : i.val + 1 ≤ T.card := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_embedding emb
    omega
/-- For a dominant tuple `b : Fin s → ℕ`, `j.val < negSupportLen b` holds iff `0 < b j`. -/
theorem lt_negSupportLen_iff {s : ℕ} {b : Fin s → ℕ} (hb : IsDominantNat b) (j : Fin s) :
    j.val < negSupportLen b ↔ 0 < b j := lt_posSupportLen_iff hb j
/-- For a dominant tuple `a : Fin r → ℕ`, `a i = 0` holds iff `posSupportLen a ≤ i.val`. -/
theorem eq_zero_iff_posSupportLen_le {r : ℕ} {a : Fin r → ℕ} (ha : IsDominantNat a) (i : Fin r) :
    a i = 0 ↔ posSupportLen a ≤ i.val := by
  have hiff := lt_posSupportLen_iff ha i
  omega
/-- Bipartite pair of natural-number signature tuples of lengths `r` and `s`. -/
structure BipartiteSig (r s : ℕ) where
  /-- Positive partition tuple of length `r`. -/
  posPart : Fin r → ℕ
  /-- Negative partition tuple of length `s`. -/
  negPart : Fin s → ℕ
/-- Extensionality for `BipartiteSig`. -/
@[scoped ext] theorem bipartiteSig_ext {r s : ℕ} {σ₁ σ₂ : BipartiteSig r s}
    (h₁ : σ₁.posPart = σ₂.posPart) (h₂ : σ₁.negPart = σ₂.negPart) : σ₁ = σ₂ := by
  cases σ₁
  cases σ₂
  congr
/-- Zero bipartite signature with identically zero positive and negative parts. -/
scoped instance instZeroSig (r s : ℕ) : Zero (BipartiteSig r s) where
  zero := { posPart := 0, negPart := 0 }
/-- Positive part of the zero bipartite signature vanishes. -/
@[scoped simp] theorem zero_posPart (r s : ℕ) : (0 : BipartiteSig r s).posPart = 0 := rfl
/-- Negative part of the zero bipartite signature vanishes. -/
@[scoped simp] theorem zero_negPart (r s : ℕ) : (0 : BipartiteSig r s).negPart = 0 := rfl
/-- Kashiwara–Vergne admissibility predicate at compact rank `m`. -/
def IsKashiwaraSig (m : ℕ) {r s : ℕ} (σ : BipartiteSig r s) : Prop :=
  IsDominantNat σ.posPart ∧ IsDominantNat σ.negPart ∧
    posSupportLen σ.posPart + negSupportLen σ.negPart ≤ m
/-- The zero bipartite signature satisfies `IsKashiwaraSig m` for every `m, r, s`. -/
theorem isKashiwaraSig_zero (m r s : ℕ) : IsKashiwaraSig m (0 : BipartiteSig r s) := by
  refine ⟨isDominantNat_zero r, isDominantNat_zero s, ?_⟩
  simp only [zero_posPart, zero_negPart, posSupportLen_zero, negSupportLen_zero, add_zero]
  exact Nat.zero_le m
/-- In the stable range `r + s ≤ m`, every dominant pair satisfies `IsKashiwaraSig m`. -/
theorem isKashiwaraSig_of_stable {m r s : ℕ} (hm : r + s ≤ m) {σ : BipartiteSig r s}
    (hpos : IsDominantNat σ.posPart) (hneg : IsDominantNat σ.negPart) : IsKashiwaraSig m σ := by
  have h₁ := posSupportLen_le σ.posPart
  have h₂ := negSupportLen_le σ.negPart
  exact ⟨hpos, hneg, by omega⟩
/-- Zero-padded top extension of `a : Fin r → ℕ` to `Fin m → ℕ`. -/
def extendPos (m : ℕ) {r : ℕ} (a : Fin r → ℕ) (i : Fin m) : ℕ :=
  if h : i.val < r then a ⟨i.val, h⟩ else 0
/-- Zero-padded reversed bottom extension of `b : Fin s → ℕ` to `Fin m → ℕ`. -/
def extendNeg (m : ℕ) {s : ℕ} (b : Fin s → ℕ) (i : Fin m) : ℕ :=
  if h : (Fin.rev i).val < s then b ⟨(Fin.rev i).val, h⟩ else 0
/-- Extending the zero positive tuple yields zero on `Fin m`. -/
@[scoped simp]
theorem extendPos_zero (m r : ℕ) (i : Fin m) : extendPos m (0 : Fin r → ℕ) i = 0 := by
  simp [extendPos]
/-- Extending the zero negative tuple yields zero on `Fin m`. -/
@[scoped simp]
theorem extendNeg_zero (m s : ℕ) (i : Fin m) : extendNeg m (0 : Fin s → ℕ) i = 0 := by
  simp [extendNeg]
/-- If `a : Fin r → ℕ` is dominant, then `extendPos m a` is dominant on `Fin m`. -/
theorem extendPos_antitone (m : ℕ) {r : ℕ} {a : Fin r → ℕ} (ha : IsDominantNat a) :
    IsDominantNat (extendPos m a) := fun i j hij ↦ by
  simp only [extendPos]
  split_ifs with hj hi
  · exact ha ⟨i.val, hi⟩ ⟨j.val, hj⟩ (Fin.le_def.mpr (Fin.le_def.mp hij))
  · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
  · exact Nat.zero_le _
  · exact le_refl 0
/-- If `b : Fin s → ℕ` is dominant, then `extendNeg m b` is monotone increasing on `Fin m`. -/
theorem extendNeg_monotone (m : ℕ) {s : ℕ} {b : Fin s → ℕ} (hb : IsDominantNat b)
    {i j : Fin m} (hij : i ≤ j) : extendNeg m b i ≤ extendNeg m b j := by
  have hrev : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr hij
  simp only [extendNeg]
  split_ifs with hi hj₂
  · exact hb ⟨(Fin.rev j).val, hj₂⟩ ⟨(Fin.rev i).val, hi⟩ (Fin.le_def.mpr (Fin.le_def.mp hrev))
  · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hrev) hi) hj₂
  · exact Nat.zero_le _
  · exact le_refl 0
/-- Composite integer signature of `U(m)` attached to a bipartite signature `σ`. -/
def toUnitarySig (m : ℕ) {r s : ℕ} (σ : BipartiteSig r s) (i : Fin m) : ℤ :=
  (extendPos m σ.posPart i : ℤ) - (extendNeg m σ.negPart i : ℤ)
/-- The zero bipartite signature maps to the zero `U(m)` signature. -/
@[scoped simp] theorem toUnitarySig_zero (m r s : ℕ) : toUnitarySig m (0 : BipartiteSig r s) = 0 :=
  funext fun _ ↦ by simp [toUnitarySig]
/-- Disjointness of positive and negative extended supports under `IsKashiwaraSig m σ`. -/
theorem extendPos_or_extendNeg_eq_zero {m r s : ℕ} {σ : BipartiteSig r s}
    (hσ : IsKashiwaraSig m σ) (i : Fin m) :
    extendPos m σ.posPart i = 0 ∨ extendNeg m σ.negPart i = 0 := by
  by_contra hboth
  rcases not_or.mp hboth with ⟨h₁, h₂⟩
  have hpos₁ : 0 < extendPos m σ.posPart i := Nat.pos_of_ne_zero h₁
  have hpos₂ : 0 < extendNeg m σ.negPart i := Nat.pos_of_ne_zero h₂
  simp only [extendPos] at hpos₁
  split_ifs at hpos₁ with hir
  · simp only [extendNeg] at hpos₂
    split_ifs at hpos₂ with his
    · have hlt₁ : i.val < posSupportLen σ.posPart :=
        (lt_posSupportLen_iff hσ.1 ⟨i.val, hir⟩).mpr hpos₁
      have hlt₂ : (Fin.rev i).val < negSupportLen σ.negPart :=
        (lt_negSupportLen_iff hσ.2.1 ⟨(Fin.rev i).val, his⟩).mpr hpos₂
      have hrev_sum : (Fin.rev i).val + (i.val + 1) = m := by
        rw [Fin.val_rev, Nat.sub_add_cancel i.isLt]
      have hdepth := hσ.2.2
      omega
    · omega
  · omega
/-- Every bipartite signature with dominant components maps to a dominant `U(m)` signature. -/
theorem isDominantInt_toUnitary {m r s : ℕ} {σ : BipartiteSig r s}
    (hpos : IsDominantNat σ.posPart) (hneg : IsDominantNat σ.negPart) :
    IsDominantInt (toUnitarySig m σ) := fun i j hij ↦ by
  have h₁ := extendPos_antitone m hpos i j hij
  have h₂ := extendNeg_monotone m hneg hij
  simp only [toUnitarySig]
  omega
/-- Number of strictly positive coordinates of `μ : Fin m → ℤ`. -/
def posDepthInt {m : ℕ} (μ : Fin m → ℤ) : ℕ := (Finset.univ.filter (fun i : Fin m ↦ 0 < μ i)).card
/-- Number of strictly negative coordinates of `μ : Fin m → ℤ`. -/
def negDepthInt {m : ℕ} (μ : Fin m → ℤ) : ℕ := (Finset.univ.filter (fun i : Fin m ↦ μ i < 0)).card
/-- Positive and negative coordinate counts of `μ : Fin m → ℤ` sum to at most `m`. -/
theorem posDepthInt_add_negDepthInt_le {m : ℕ} (μ : Fin m → ℤ) :
    posDepthInt μ + negDepthInt μ ≤ m := by
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m ↦ 0 < μ i))
      (Finset.univ.filter (fun i : Fin m ↦ μ i < 0)) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega
  have hunion : (Finset.univ.filter (fun i : Fin m ↦ 0 < μ i) ∪
      Finset.univ.filter (fun i : Fin m ↦ μ i < 0)).card ≤ m := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ
      (Finset.univ.filter (fun i : Fin m ↦ 0 < μ i) ∪
        Finset.univ.filter (fun i : Fin m ↦ μ i < 0))
  exact Finset.card_union_of_disjoint hdisj ▸ hunion
/-- Dominant `U(m)` signature predicate with at most `r` positive and `s` negative entries. -/
def IsBoundedSig (r s : ℕ) {m : ℕ} (μ : Fin m → ℤ) : Prop :=
  IsDominantInt μ ∧ posDepthInt μ ≤ r ∧ negDepthInt μ ≤ s
/-- The zero `U(m)` signature satisfies `IsBoundedSig r s` for all `m, r, s`. -/
theorem isBoundedSig_zero (m r s : ℕ) : IsBoundedSig r s (0 : Fin m → ℤ) :=
  ⟨isDominantInt_zero m, by simp [posDepthInt], by simp [negDepthInt]⟩
/-- Dual signature swap `(a, b) ↦ (b, a)` exchanging `(r, s)` and `(s, r)`. -/
def swapSig {r s : ℕ} (σ : BipartiteSig r s) : BipartiteSig s r :=
  { posPart := σ.negPart, negPart := σ.posPart }
/-- `swapSig` is involutive. -/
@[scoped simp] theorem swapSig_swapSig {r s : ℕ} (σ : BipartiteSig r s) : swapSig (swapSig σ) = σ :=
  bipartiteSig_ext rfl rfl
/-- `swapSig` preserves Kashiwara–Vergne admissibility `IsKashiwaraSig m`. -/
theorem isKashiwaraSig_swapSig {m r s : ℕ} {σ : BipartiteSig r s} (hσ : IsKashiwaraSig m σ) :
    IsKashiwaraSig m (swapSig σ) :=
  ⟨hσ.2.1, hσ.1, Nat.add_comm (posSupportLen σ.posPart) (negSupportLen σ.negPart) ▸ hσ.2.2⟩
/-- On `U(m)`, `swapSig` acts as the contragredient highest-weight involution `-μ_{rev i}`. -/
theorem toUnitarySig_swapSig (m : ℕ) {r s : ℕ} (σ : BipartiteSig r s) (i : Fin m) :
    toUnitarySig m (swapSig σ) i = -toUnitarySig m σ (Fin.rev i) := by
  simp only [toUnitarySig, swapSig, extendPos, extendNeg, Fin.rev_rev]
  omega
/-- Inverse extraction of a bipartite `(r, s)` signature from an integer `U(m)` signature `μ`. -/
def extractSig (m r s : ℕ) (μ : Fin m → ℤ) : BipartiteSig r s where
  posPart p := if hp : p.val < m then Int.natAbs (max (μ ⟨p.val, hp⟩) 0) else 0
  negPart q := if hq : q.val < m then Int.natAbs (max (-μ (Fin.rev ⟨q.val, hq⟩)) 0) else 0
private theorem extractSig_posPart_toUnitary {m r s : ℕ} {σ : BipartiteSig r s}
    (hσ : IsKashiwaraSig m σ) : (extractSig m r s (toUnitarySig m σ)).posPart = σ.posPart := by
  ext p
  simp only [extractSig]
  split_ifs with hpm
  · have hext : extendPos m σ.posPart ⟨p.val, hpm⟩ = σ.posPart p := by simp [extendPos, p.isLt]
    rcases extendPos_or_extendNeg_eq_zero hσ ⟨p.val, hpm⟩ with hz | hz
    · have hap : σ.posPart p = 0 := by omega
      have hmu : toUnitarySig m σ ⟨p.val, hpm⟩ ≤ 0 := by
        simp only [toUnitarySig, hz, Nat.cast_zero, zero_sub]
        omega
      rw [max_eq_right hmu, hap]
      rfl
    · have hmu : toUnitarySig m σ ⟨p.val, hpm⟩ = (σ.posPart p : ℤ) := by
        simp [toUnitarySig, hext, hz]
      rw [hmu, max_eq_left (Nat.cast_nonneg (σ.posPart p)), Int.natAbs_natCast]
  · symm
    have hdepth := hσ.2.2
    exact (eq_zero_iff_posSupportLen_le hσ.1 p).mpr (by omega)
/-- Extracting from `toUnitarySig m σ` recovers `σ` whenever `IsKashiwaraSig m σ` holds. -/
theorem extractSig_toUnitary {m r s : ℕ} {σ : BipartiteSig r s} (hσ : IsKashiwaraSig m σ) :
    extractSig m r s (toUnitarySig m σ) = σ := by
  refine bipartiteSig_ext (extractSig_posPart_toUnitary hσ) ?_
  have hswap := extractSig_posPart_toUnitary (isKashiwaraSig_swapSig hσ)
  ext q
  have hq := congr_fun hswap q
  simp only [extractSig, toUnitarySig_swapSig] at hq ⊢
  exact hq
/-- Positive depth of `toUnitarySig m σ` equals `posSupportLen σ.posPart` under `IsKashiwaraSig`. -/
theorem posDepthInt_toUnitary {m r s : ℕ} {σ : BipartiteSig r s} (hσ : IsKashiwaraSig m σ) :
    posDepthInt (toUnitarySig m σ) = posSupportLen σ.posPart := by
  simp only [posDepthInt, posSupportLen]
  refine Finset.card_bij
    (s := Finset.univ.filter (fun i : Fin m ↦ 0 < toUnitarySig m σ i))
    (t := Finset.univ.filter (fun p : Fin r ↦ 0 < σ.posPart p))
    (fun (i : Fin m) hi ↦ ⟨i.val, by
      have hi' : 0 < toUnitarySig m σ i := (Finset.mem_filter.mp hi).2
      simp only [toUnitarySig] at hi'
      by_contra hge
      have hz : extendPos m σ.posPart i = 0 := by simp [extendPos, hge]
      omega⟩) ?_ (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
  · intro i hi
    have hi' : 0 < toUnitarySig m σ i := (Finset.mem_filter.mp hi).2
    simp only [toUnitarySig] at hi'
    have hlt : i.val < r := by
      by_contra hge
      have hz : extendPos m σ.posPart i = 0 := by simp [extendPos, hge]
      omega
    have hext : extendPos m σ.posPart i = σ.posPart ⟨i.val, hlt⟩ := by simp [extendPos, hlt]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · intro p hp
    have hp' : 0 < σ.posPart p := (Finset.mem_filter.mp hp).2
    have hpm : p.val < m := lt_of_lt_of_le ((lt_posSupportLen_iff hσ.1 p).mpr hp')
      (le_trans (Nat.le_add_right _ _) hσ.2.2)
    refine ⟨⟨p.val, hpm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    have hdisj := extendPos_or_extendNeg_eq_zero hσ ⟨p.val, hpm⟩
    have hext : extendPos m σ.posPart ⟨p.val, hpm⟩ = σ.posPart p := by simp [extendPos, p.isLt]
    simp only [toUnitarySig]
    omega
/-- Negative depth of `toUnitarySig m σ` equals `negSupportLen σ.negPart` under `IsKashiwaraSig`. -/
theorem negDepthInt_toUnitary {m r s : ℕ} {σ : BipartiteSig r s} (hσ : IsKashiwaraSig m σ) :
    negDepthInt (toUnitarySig m σ) = negSupportLen σ.negPart := by
  change negDepthInt (toUnitarySig m σ) = posSupportLen (swapSig σ).posPart
  rw [← posDepthInt_toUnitary (isKashiwaraSig_swapSig hσ)]
  simp only [negDepthInt, posDepthInt, toUnitarySig_swapSig, Left.neg_pos_iff]
  exact Finset.card_bij
    (s := Finset.univ.filter (fun i : Fin m ↦ toUnitarySig m σ i < 0))
    (t := Finset.univ.filter (fun i : Fin m ↦ toUnitarySig m σ (Fin.rev i) < 0))
    (fun (i : Fin m) _ ↦ Fin.rev i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [Fin.rev_rev] using (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun i hi ↦ ⟨Fin.rev i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hi).2⟩, Fin.rev_rev i⟩)
/-- Every admissible Kashiwara–Vergne signature maps into `IsBoundedSig r s`. -/
theorem isBoundedSig_toUnitary {m r s : ℕ} {σ : BipartiteSig r s} (hσ : IsKashiwaraSig m σ) :
    IsBoundedSig r s (toUnitarySig m σ) :=
  ⟨isDominantInt_toUnitary hσ.1 hσ.2.1,
    posDepthInt_toUnitary hσ ▸ posSupportLen_le σ.posPart,
    negDepthInt_toUnitary hσ ▸ negSupportLen_le σ.negPart⟩
private theorem val_lt_posDepth_of_pos {m : ℕ} {μ : Fin m → ℤ} (hdom : IsDominantInt μ)
    {i : Fin m} (hpos : 0 < μ i) : i.val < posDepthInt μ := by
  let T : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ k ≤ i)
  have hsub : T ≤ Finset.univ.filter (fun k : Fin m ↦ 0 < μ k) := fun k hk ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact lt_of_lt_of_le hpos (hdom k i hk)
  let emb : Fin (i.val + 1) ↪ {k : Fin m // k ∈ T} :=
    ⟨fun x ↦ ⟨⟨x.val, Nat.lt_of_lt_of_le x.isLt i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.le_of_lt_succ x.isLt)⟩⟩,
      fun x₁ x₂ hx ↦ Fin.ext (Fin.mk.inj (Subtype.mk.inj hx))⟩
  have hcard₁ : T.card ≤ posDepthInt μ := Finset.card_le_card hsub
  have hcard₂ : i.val + 1 ≤ T.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_embedding emb
  omega
private theorem posDepth_neg_rev {m : ℕ} (μ : Fin m → ℤ) :
    posDepthInt (fun k : Fin m ↦ -μ (Fin.rev k)) = negDepthInt μ :=
  Finset.card_bij
    (s := Finset.univ.filter (fun k : Fin m ↦ 0 < -μ (Fin.rev k)))
    (t := Finset.univ.filter (fun k : Fin m ↦ μ k < 0))
    (fun (k : Fin m) _ ↦ Fin.rev k)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_pos.mp (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun k hk ↦ ⟨Fin.rev k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [Fin.rev_rev, Left.neg_pos_iff] using (Finset.mem_filter.mp hk).2⟩, Fin.rev_rev k⟩)
private theorem rev_lt_negDepth_of_neg {m : ℕ} {μ : Fin m → ℤ} (hdom : IsDominantInt μ)
    {i : Fin m} (hneg : μ i < 0) : (Fin.rev i).val < negDepthInt μ := by
  have hdom' : IsDominantInt (fun k : Fin m ↦ -μ (Fin.rev k)) :=
    fun a b hab ↦ neg_le_neg (hdom _ _ (Fin.rev_le_rev.mpr hab))
  exact posDepth_neg_rev μ ▸
    val_lt_posDepth_of_pos hdom' (i := Fin.rev i) (by simpa [Fin.rev_rev] using hneg)
private theorem posSupport_extract_le {m r s : ℕ} (μ : Fin m → ℤ) :
    posSupportLen (extractSig m r s μ).posPart ≤ posDepthInt μ := by
  let f : {p : Fin r // p ∈ Finset.univ.filter
      (fun p : Fin r ↦ 0 < (extractSig m r s μ).posPart p)} →
      {i : Fin m // i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < μ i)} := fun p ↦
    have hp : 0 < (extractSig m r s μ).posPart p.1 := (Finset.mem_filter.mp p.2).2
    have hpm : p.1.val < m := by
      by_contra hge
      simp [extractSig, hge] at hp
    ⟨⟨p.1.val, hpm⟩, by
      simp only [extractSig, hpm, ↓reduceDIte] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega⟩
  simpa only [posSupportLen, posDepthInt, Fintype.card_coe] using
    Fintype.card_le_of_injective f
      (fun x y h ↦ Subtype.ext (Fin.ext (Fin.mk.inj (Subtype.mk.inj h))))
/-- Extracting from a bounded-depth dominant `U(m)` signature yields an admissible signature. -/
theorem isKashiwaraSig_extractSig {m r s : ℕ} {μ : Fin m → ℤ} (hμ : IsBoundedSig r s μ) :
    IsKashiwaraSig m (extractSig m r s μ) := by
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun q₁ q₂ hq ↦ ?_, ?_⟩
  · simp only [extractSig]
    split_ifs with h₂ h₁
    · have hmax := max_le_max_right 0 (hμ.1 ⟨p₁.val, h₁⟩ ⟨p₂.val, h₂⟩ (Fin.le_def.mpr hp))
      omega
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hp) h₂) h₁
    · exact Nat.zero_le _
    · exact le_refl 0
  · simp only [extractSig]
    split_ifs with h₂ h₁
    · have hrev : Fin.rev (⟨q₂.val, h₂⟩ : Fin m) ≤ Fin.rev ⟨q₁.val, h₁⟩ :=
        Fin.rev_le_rev.mpr (Fin.le_def.mpr (Fin.le_def.mp hq))
      have hmax := max_le_max_right 0 (neg_le_neg (hμ.1 _ _ hrev))
      omega
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hq) h₂) h₁
    · exact Nat.zero_le _
    · exact le_refl 0
  · have h₁ := posSupport_extract_le (r := r) (s := s) μ
    have h₂ : negSupportLen (extractSig m r s μ).negPart ≤ negDepthInt μ :=
      posDepth_neg_rev μ ▸ posSupport_extract_le (r := s) (s := r) (fun k : Fin m ↦ -μ (Fin.rev k))
    have hsum := posDepthInt_add_negDepthInt_le μ
    omega
/-- Rebuilding a `U(m)` signature from `extractSig m r s μ` recovers bounded-depth `μ`. -/
theorem toUnitary_extractSig {m r s : ℕ} {μ : Fin m → ℤ} (hμ : IsBoundedSig r s μ) :
    toUnitarySig m (extractSig m r s μ) = μ := by
  ext i
  have hpos_part : (extendPos m (extractSig m r s μ).posPart i : ℤ) = max (μ i) 0 := by
    simp only [extendPos, extractSig]
    split_ifs with hir hpm
    · simp only [Fin.eta]
      exact Int.natAbs_of_nonneg (le_max_right (μ i) 0)
    · exact absurd i.isLt hpm
    · have hle : μ i ≤ 0 := by
        by_contra hnot
        have hlt := lt_of_lt_of_le (val_lt_posDepth_of_pos hμ.1 (i := i) (by omega)) hμ.2.1
        exact hir hlt
      simp [max_eq_right hle]
  have hneg_part : (extendNeg m (extractSig m r s μ).negPart i : ℤ) = max (-μ i) 0 := by
    simp only [extendNeg, extractSig]
    split_ifs with his hqm
    · have hrev_eq : (⟨(Fin.rev i).val, hqm⟩ : Fin m) = Fin.rev i := Fin.ext rfl
      rw [hrev_eq, Fin.rev_rev]
      exact Int.natAbs_of_nonneg (le_max_right (-μ i) 0)
    · exact absurd (Fin.rev i).isLt hqm
    · have hle : -μ i ≤ 0 := by
        by_contra hnot
        have hlt := lt_of_lt_of_le (rev_lt_negDepth_of_neg hμ.1 (i := i) (by omega)) hμ.2.2
        exact his hlt
      simp [max_eq_right hle]
  simp only [toUnitarySig, hpos_part, hneg_part]
  omega
/-- Canonical bijection between Kashiwara–Vergne bipartite `(r, s)` signatures of depth at most `m`
and dominant `U(m)` integer signatures with at most `r` positive and `s` negative entries. -/
def kashiwaraSigEquiv (m r s : ℕ) : {σ : BipartiteSig r s // IsKashiwaraSig m σ} ≃
      {μ : Fin m → ℤ // IsBoundedSig r s μ} where
  toFun σ := ⟨toUnitarySig m σ.1, isBoundedSig_toUnitary σ.2⟩
  invFun μ := ⟨extractSig m r s μ.1, isKashiwaraSig_extractSig μ.2⟩
  left_inv σ := Subtype.ext (extractSig_toUnitary σ.2)
  right_inv μ := Subtype.ext (toUnitary_extractSig μ.2)
/-- Forward evaluation of `kashiwaraSigEquiv` equals `toUnitarySig`. -/
@[scoped simp] theorem kashiwaraSigEquiv_apply (m r s : ℕ)
    (σ : {σ : BipartiteSig r s // IsKashiwaraSig m σ}) :
    (kashiwaraSigEquiv m r s σ).1 = toUnitarySig m σ.1 := rfl
/-- Inverse evaluation of `kashiwaraSigEquiv` equals `extractSig`. -/
@[scoped simp] theorem kashiwaraSigEquiv_symm_apply (m r s : ℕ)
    (μ : {μ : Fin m → ℤ // IsBoundedSig r s μ}) :
    ((kashiwaraSigEquiv m r s).symm μ).1 = extractSig m r s μ.1 := rfl

/-! ### Section 2: Explicit Kashiwara–Vergne highest-weight lift on `U(r) × U(s)` -/

/-- Bipartite weight vector on the maximal compact Cartan dual `K^r × K^s` of `U(r) × U(s)`. -/
structure BipartiteWeight (K : Type*) (r s : ℕ) where
  /-- Weight component on the `U(r)` compact factor. -/
  posWeight : Fin r → K
  /-- Weight component on the `U(s)` compact factor. -/
  negWeight : Fin s → K
/-- Extensionality for `BipartiteWeight`. -/
@[scoped ext] theorem bipartiteWeight_ext {K : Type*} {r s : ℕ} {Λ₁ Λ₂ : BipartiteWeight K r s}
    (h₁ : Λ₁.posWeight = Λ₂.posWeight) (h₂ : Λ₁.negWeight = Λ₂.negWeight) : Λ₁ = Λ₂ := by
  cases Λ₁
  cases Λ₂
  congr
/-- Additive commutative group structure on `BipartiteWeight K r s`. -/
scoped instance instGroupWeight (K : Type*) [AddCommGroup K] (r s : ℕ) :
    AddCommGroup (BipartiteWeight K r s) where
  zero := { posWeight := 0, negWeight := 0 }
  add x y := { posWeight := x.posWeight + y.posWeight, negWeight := x.negWeight + y.negWeight }
  neg x := { posWeight := -x.posWeight, negWeight := -x.negWeight }
  sub x y := { posWeight := x.posWeight - y.posWeight, negWeight := x.negWeight - y.negWeight }
  nsmul n x := { posWeight := n • x.posWeight, negWeight := n • x.negWeight }
  zsmul z x := { posWeight := z • x.posWeight, negWeight := z • x.negWeight }
  add_assoc _ _ _ := bipartiteWeight_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := bipartiteWeight_ext (zero_add _) (zero_add _)
  add_zero _ := bipartiteWeight_ext (add_zero _) (add_zero _)
  nsmul_zero _ := bipartiteWeight_ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ _ _ := bipartiteWeight_ext (succ_nsmul _ _) (succ_nsmul _ _)
  sub_eq_add_neg _ _ := bipartiteWeight_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := bipartiteWeight_ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' _ _ :=
    bipartiteWeight_ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ :=
    bipartiteWeight_ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := bipartiteWeight_ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := bipartiteWeight_ext (add_comm _ _) (add_comm _ _)
/-- Scalar `K`-module structure on `BipartiteWeight K r s`. -/
scoped instance instModuleWeight (K : Type*) [Ring K] (r s : ℕ) :
    Module K (BipartiteWeight K r s) where
  smul c x := { posWeight := c • x.posWeight, negWeight := c • x.negWeight }
  one_smul _ := bipartiteWeight_ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := bipartiteWeight_ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := bipartiteWeight_ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := bipartiteWeight_ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := bipartiteWeight_ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := bipartiteWeight_ext (zero_smul _ _) (zero_smul _ _)
/-- Canonical `K`-linear isomorphism `BipartiteWeight K r s ≃ₗ[K] (Fin r → K) × (Fin s → K)`. -/
def weightLinearEquiv (K : Type*) [Ring K] (r s : ℕ) :
    BipartiteWeight K r s ≃ₗ[K] (Fin r → K) × (Fin s → K) where
  toFun Λ := (Λ.posWeight, Λ.negWeight)
  map_add' x y := Prod.ext (rfl : (x + y).posWeight = _) (rfl : (x + y).negWeight = _)
  map_smul' c x := Prod.ext (rfl : (c • x).posWeight = _) (rfl : (c • x).negWeight = _)
  invFun p := { posWeight := p.1, negWeight := p.2 }
  left_inv _ := bipartiteWeight_ext rfl rfl
  right_inv _ := Prod.ext rfl rfl
/-- Forward evaluation of `weightLinearEquiv` extracts `(posWeight, negWeight)`. -/
@[scoped simp]
theorem weightLinearEquiv_apply (K : Type*) [Ring K] (r s : ℕ) (Λ : BipartiteWeight K r s) :
    weightLinearEquiv K r s Λ = (Λ.posWeight, Λ.negWeight) := rfl
/-- Inverse evaluation of `weightLinearEquiv` constructs a `BipartiteWeight` from a pair. -/
@[scoped simp] theorem weightLinearEquiv_symm_apply (K : Type*) [Ring K] (r s : ℕ)
    (p : (Fin r → K) × (Fin s → K)) : ((weightLinearEquiv K r s).symm p).posWeight = p.1 := rfl
/-- Metaplectic half-dimension shift `(m : K) / 2` over `[Field K] [CharZero K]`. -/
def halfDimShift (K : Type*) [Field K] [CharZero K] (m : ℕ) : K :=
  (⟨(m : K) / 2, rfl, (two_ne_zero : (2 : K) ≠ 0)⟩ : { x : K // x = (m : K) / 2 ∧ (2 : K) ≠ 0 }).1
/-- Doubling `halfDimShift K m` recovers `(m : K)`. -/
@[scoped simp] theorem two_mul_halfDimShift (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    2 * halfDimShift K m = (m : K) := by
  simp only [halfDimShift]
  ring
/-- `halfDimShift K m` equals `(2 : K)⁻¹ * (m : K)`. -/
theorem halfDimShift_eq_inv_mul (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    halfDimShift K m = (2 : K)⁻¹ * (m : K) := by
  simp only [halfDimShift]
  ring
/-- Positive-factor Kashiwara–Vergne shifted highest weight `a_i + m / 2` on `U(r)`. -/
def kvPosWeight (K : Type*) [Field K] [CharZero K] (m : ℕ) {r : ℕ}
    (a : Fin r → ℕ) (i : Fin r) : K :=
  (⟨(a i : K) + (m : K) / 2, rfl, (two_ne_zero : (2 : K) ≠ 0)⟩ :
    { x : K // x = (a i : K) + (m : K) / 2 ∧ (2 : K) ≠ 0 }).1
/-- Negative-factor Kashiwara–Vergne shifted highest weight `-b_{rev j} - m / 2` on `U(s)`. -/
def kvNegWeight (K : Type*) [Field K] [CharZero K] (m : ℕ) {s : ℕ}
    (b : Fin s → ℕ) (j : Fin s) : K :=
  (⟨-((b (Fin.rev j) : K)) - (m : K) / 2, rfl, (two_ne_zero : (2 : K) ≠ 0)⟩ :
    { x : K // x = -((b (Fin.rev j) : K)) - (m : K) / 2 ∧ (2 : K) ≠ 0 }).1
/-- Explicit Kashiwara–Vergne highest-weight lift on `U(r) × U(s)`. -/
def kvShiftedWeight (K : Type*) [Field K] [CharZero K] (m : ℕ) {r s : ℕ}
    (σ : BipartiteSig r s) : BipartiteWeight K r s :=
  { posWeight := kvPosWeight K m σ.posPart, negWeight := kvNegWeight K m σ.negPart }
/-- Joint dominance of a bipartite weight on `U(r) × U(s)` over an ordered field `K`. -/
def IsDominantPair {K : Type*} [LinearOrder K] {r s : ℕ}
    (Λ : BipartiteWeight K r s) : Prop :=
  IsDominantField Λ.posWeight ∧ IsDominantField Λ.negWeight
/-- `kvPosWeight` preserves dominance over any characteristic-zero linear ordered field. -/
theorem isDominantField_kvPos (K : Type*) [Field K] [CharZero K] [LinearOrder K]
    [IsStrictOrderedRing K] (m : ℕ) {r : ℕ} {a : Fin r → ℕ} (ha : IsDominantNat a) :
    IsDominantField (kvPosWeight K m a) := fun i j hij ↦ by
  have hcast : (a j : K) ≤ (a i : K) := Nat.cast_le.mpr (ha i j hij)
  simp only [kvPosWeight]
  linarith
/-- `kvNegWeight` preserves dominance thanks to the order-reversing involution `Fin.rev`. -/
theorem isDominantField_kvNeg (K : Type*) [Field K] [CharZero K] [LinearOrder K]
    [IsStrictOrderedRing K] (m : ℕ) {s : ℕ} {b : Fin s → ℕ} (hb : IsDominantNat b) :
    IsDominantField (kvNegWeight K m b) := fun i j hij ↦ by
  have hcast : (b (Fin.rev i) : K) ≤ (b (Fin.rev j) : K) :=
    Nat.cast_le.mpr (hb _ _ (Fin.rev_le_rev.mpr hij))
  simp only [kvNegWeight]
  linarith
/-- Kashiwara–Vergne dominance preservation on `U(r) × U(s)`. -/
theorem isDominantPair_kvShifted (K : Type*) [Field K] [CharZero K] [LinearOrder K]
    [IsStrictOrderedRing K] (m : ℕ) {r s : ℕ} {σ : BipartiteSig r s}
    (hpos : IsDominantNat σ.posPart) (hneg : IsDominantNat σ.negPart) :
    IsDominantPair (kvShiftedWeight K m σ) :=
  ⟨isDominantField_kvPos K m hpos, isDominantField_kvNeg K m hneg⟩
/-- `kvPosWeight K m` is injective over every characteristic-zero field `K` (including `ℂ`). -/
theorem kvPosWeight_injective (K : Type*) [Field K] [CharZero K] (m r : ℕ) :
    Function.Injective (kvPosWeight K m (r := r)) := fun a₁ a₂ heq ↦ funext fun i ↦ by
  have hi := congr_fun heq i
  simp only [kvPosWeight] at hi
  exact Nat.cast_injective (by linear_combination hi : (a₁ i : K) = (a₂ i : K))
/-- `kvNegWeight K m` is injective over every characteristic-zero field `K` (including `ℂ`). -/
theorem kvNegWeight_injective (K : Type*) [Field K] [CharZero K] (m s : ℕ) :
    Function.Injective (kvNegWeight K m (s := s)) := fun b₁ b₂ heq ↦ funext fun j ↦ by
  have hj := congr_fun heq (Fin.rev j)
  simp only [kvNegWeight, Fin.rev_rev, sub_left_inj, neg_inj] at hj
  exact Nat.cast_injective hj
/-- Injectivity of the shifted weight-tuple map `kvShiftedWeight K m` on `BipartiteSig r s`. -/
theorem kvShiftedWeight_injective (K : Type*) [Field K] [CharZero K] (m r s : ℕ) :
    Function.Injective (kvShiftedWeight K m (r := r) (s := s)) := fun _ _ heq ↦
  bipartiteSig_ext
    (kvPosWeight_injective K m r (congr_arg BipartiteWeight.posWeight heq))
    (kvNegWeight_injective K m s (congr_arg BipartiteWeight.negWeight heq))
/-- Composite Howe–Kashiwara–Vergne lift from bounded-depth `U(m)` signatures is injective. -/
theorem howeKashiwaraLift_injective (K : Type*) [Field K] [CharZero K] (m r s : ℕ) :
    Function.Injective (fun μ : {μ : Fin m → ℤ // IsBoundedSig r s μ} ↦
      kvShiftedWeight K m ((kashiwaraSigEquiv m r s).symm μ).1) := fun _ _ heq ↦
  (kashiwaraSigEquiv m r s).symm.injective (Subtype.ext (kvShiftedWeight_injective K m r s heq))
/-- Nonnegative half-integrality congruence predicate congruent to `m / 2` mod `ℤ`. -/
def IsShiftIntegral (K : Type*) [Field K] [CharZero K] (m : ℕ) {r s : ℕ}
    (Λ : BipartiteWeight K r s) : Prop :=
  (∀ i : Fin r, ∃ a : ℕ, Λ.posWeight i - halfDimShift K m = (a : K)) ∧
    (∀ j : Fin s, ∃ b : ℕ, -Λ.negWeight j - halfDimShift K m = (b : K))
/-- Every lifted weight `kvShiftedWeight K m σ` satisfies `IsShiftIntegral K m`. -/
theorem isShiftIntegral_kvShifted (K : Type*) [Field K] [CharZero K] (m : ℕ) {r s : ℕ}
    (σ : BipartiteSig r s) : IsShiftIntegral K m (kvShiftedWeight K m σ) := by
  refine ⟨fun i ↦ ⟨σ.posPart i, by simp [kvShiftedWeight, kvPosWeight, halfDimShift]⟩,
    fun j ↦ ⟨σ.negPart (Fin.rev j), ?_⟩⟩
  simp only [kvShiftedWeight, kvNegWeight, halfDimShift]
  ring
/-- Parity congruence mod `2` of doubled lifted coordinates over `[Field K] [CharZero K]`. -/
theorem two_mul_kvShifted_parity (K : Type*) [Field K] [CharZero K] (m : ℕ) {r s : ℕ}
    (σ : BipartiteSig r s) (i : Fin r) (j : Fin s) :
    2 * (kvShiftedWeight K m σ).posWeight i = 2 * (σ.posPart i : K) + (m : K) ∧
      2 * (kvShiftedWeight K m σ).negWeight j = -2 * (σ.negPart (Fin.rev j) : K) - (m : K) := by
  refine ⟨?_, ?_⟩
  · simp only [kvShiftedWeight, kvPosWeight]
    ring
  · simp only [kvShiftedWeight, kvNegWeight]
    ring
/-- Count of coordinates of `Λ` shifted away from the vacuum weight `(m / 2, ..., -m / 2)`. -/
def shiftedSupportLen (K : Type*) [Field K] [CharZero K] [DecidableEq K] (m : ℕ) {r s : ℕ}
    (Λ : BipartiteWeight K r s) : ℕ :=
  (Finset.univ.filter (fun i : Fin r ↦ Λ.posWeight i ≠ halfDimShift K m)).card +
    (Finset.univ.filter (fun j : Fin s ↦ Λ.negWeight j ≠ -halfDimShift K m)).card
/-- `shiftedSupportLen` of `kvShiftedWeight K m σ` equals `posSupportLen + negSupportLen`. -/
theorem shiftedSupportLen_kvShifted (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (m : ℕ) {r s : ℕ} (σ : BipartiteSig r s) : shiftedSupportLen K m (kvShiftedWeight K m σ) =
      posSupportLen σ.posPart + negSupportLen σ.negPart := by
  simp only [shiftedSupportLen, halfDimShift, posSupportLen, negSupportLen, kvShiftedWeight]
  congr 1
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, kvPosWeight, ne_eq,
      add_eq_right, Nat.cast_eq_zero]
    omega
  · refine Finset.card_bij
      (s := Finset.univ.filter (fun j : Fin s ↦ kvNegWeight K m σ.negPart j ≠ -((m : K) / 2)))
      (t := Finset.univ.filter (fun q : Fin s ↦ 0 < σ.negPart q))
      (fun (j : Fin s) _ ↦ Fin.rev j) ?_ (fun _ _ _ _ heq ↦ Fin.rev_injective heq) ?_
    · intro j hj
      have hj' : kvNegWeight K m σ.negPart j ≠ -((m : K) / 2) := (Finset.mem_filter.mp hj).2
      simp only [kvNegWeight] at hj'
      have hne : (σ.negPart (Fin.rev j) : K) ≠ 0 := fun hzero ↦
        hj' (by linear_combination -hzero)
      have hnat : σ.negPart (Fin.rev j) ≠ 0 := fun h ↦ hne (by simp [h])
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hnat⟩
    · intro q hq
      have hq' : 0 < σ.negPart q := (Finset.mem_filter.mp hq).2
      have hne : (σ.negPart q : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq')
      refine ⟨Fin.rev q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev q⟩
      simp only [kvNegWeight, Fin.rev_rev]
      exact fun heq ↦ hne (by linear_combination -heq)
/-- Characterization of the Kashiwara–Vergne image on `U(r) × U(s)` over an ordered field `K`. -/
theorem mem_kvShifted_image_iff (K : Type*) [Field K] [CharZero K] [LinearOrder K]
    [IsStrictOrderedRing K] (m : ℕ) {r s : ℕ} (Λ : BipartiteWeight K r s) :
    (∃ σ : BipartiteSig r s, IsKashiwaraSig m σ ∧ kvShiftedWeight K m σ = Λ) ↔
      IsDominantPair Λ ∧ IsShiftIntegral K m Λ ∧ shiftedSupportLen K m Λ ≤ m := by
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨isDominantPair_kvShifted K m hσ.1 hσ.2.1, isShiftIntegral_kvShifted K m σ,
      shiftedSupportLen_kvShifted K m σ ▸ hσ.2.2⟩
  · rintro ⟨hdom, hint, hsupp⟩
    let σ : BipartiteSig r s :=
      { posPart := fun i ↦ Classical.choose (hint.1 i)
        negPart := fun q ↦ Classical.choose (hint.2 (Fin.rev q)) }
    have hlift : kvShiftedWeight K m σ = Λ := by
      ext i
      · have hi : Λ.posWeight i - (m : K) / 2 = (σ.posPart i : K) :=
          Classical.choose_spec (hint.1 i)
        simp only [kvShiftedWeight, kvPosWeight]
        linarith
      · let q : Fin s := Fin.rev i
        have hspec : -Λ.negWeight (Fin.rev q) - (m : K) / 2 = (σ.negPart q : K) :=
          Classical.choose_spec (hint.2 (Fin.rev q))
        have hneg_eq : Λ.negWeight (Fin.rev q) = Λ.negWeight i :=
          congr_arg Λ.negWeight (Fin.rev_rev i)
        change -((σ.negPart q : K)) - (m : K) / 2 = Λ.negWeight i
        linarith
    refine ⟨σ, ⟨fun i₁ i₂ hij ↦ ?_, fun q₁ q₂ hq ↦ ?_, ?_⟩, hlift⟩
    · have hle := hlift ▸ hdom.1 i₁ i₂ hij
      simp only [kvShiftedWeight, kvPosWeight] at hle
      exact Nat.cast_le.mp (by linarith : (σ.posPart i₂ : K) ≤ (σ.posPart i₁ : K))
    · have hle := hlift ▸ hdom.2 (Fin.rev q₂) (Fin.rev q₁) (Fin.rev_le_rev.mpr hq)
      simp only [kvShiftedWeight, kvNegWeight, Fin.rev_rev] at hle
      exact Nat.cast_le.mp (by linarith : (σ.negPart q₂ : K) ≤ (σ.negPart q₁ : K))
    · exact shiftedSupportLen_kvShifted K m σ ▸ hlift.symm ▸ hsupp
/-- Order-reversing contragredient dual on `BipartiteWeight K r s` sending `(r, s)` to `(s, r)`. -/
def dualWeight {K : Type*} [Neg K] {r s : ℕ} (Λ : BipartiteWeight K r s) : BipartiteWeight K s r :=
  { posWeight := fun j ↦ -Λ.negWeight (Fin.rev j), negWeight := fun i ↦ -Λ.posWeight (Fin.rev i) }
/-- `dualWeight` is involutive over any additive group `K`. -/
@[scoped simp]
theorem dualWeight_dualWeight {K : Type*} [AddGroup K] {r s : ℕ} (Λ : BipartiteWeight K r s) :
    dualWeight (dualWeight Λ) = Λ :=
  bipartiteWeight_ext (funext fun _ ↦ by simp [dualWeight, Fin.rev_rev])
    (funext fun _ ↦ by simp [dualWeight, Fin.rev_rev])
/-- Contragredient equivariance of the Kashiwara–Vergne lift under `(r, s) ↔ (s, r)`. -/
theorem dualWeight_kvShifted (K : Type*) [Field K] [CharZero K] (m : ℕ) {r s : ℕ}
    (σ : BipartiteSig r s) :
    dualWeight (kvShiftedWeight K m σ) = kvShiftedWeight K m (swapSig σ) := by
  ext j
  · simp only [dualWeight, kvShiftedWeight, kvNegWeight, kvPosWeight, swapSig, Fin.rev_rev]
    ring
  · simp only [dualWeight, kvShiftedWeight, kvPosWeight, kvNegWeight, swapSig]
    ring

/-! ### Section 3: Holomorphic discrete series range and Capelli–Casimir matching -/

/-- Minimal noncompact root gap `λ_{r-1}^{(+)} - λ_0^{(-)}` on `U(r, s)` for `r ≥ 1, s ≥ 1`. -/
def noncompactGap {K : Type*} [Ring K] {r s : ℕ} [NeZero r] [NeZero s]
    (Λ : BipartiteWeight K r s) : K := Λ.posWeight (Fin.rev 0) - Λ.negWeight 0
/-- Exact evaluation of `noncompactGap` on `kvShiftedWeight K m σ`. -/
theorem noncompactGap_kvShifted (K : Type*) [Field K] [CharZero K] (m : ℕ) {r s : ℕ}
    [NeZero r] [NeZero s] (σ : BipartiteSig r s) : noncompactGap (kvShiftedWeight K m σ) =
      (σ.posPart (Fin.rev 0) : K) + (σ.negPart (Fin.rev 0) : K) + (m : K) := by
  simp only [noncompactGap, kvShiftedWeight, kvPosWeight, kvNegWeight]
  ring
/-- `noncompactGap Λ` bounds every noncompact root pairing `Λ_i^{(+)} - Λ_j^{(-)}` from below. -/
theorem noncompactGap_le_root_diff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r s : ℕ} [NeZero r] [NeZero s] {Λ : BipartiteWeight K r s} (hdom : IsDominantPair Λ)
    (i : Fin r) (j : Fin s) : noncompactGap Λ ≤ Λ.posWeight i - Λ.negWeight j := by
  have h₁ := hdom.1 i (Fin.rev 0) (Fin.le_rev_iff.mpr (Fin.zero_le (Fin.rev i)))
  have h₂ := hdom.2 0 j (Fin.zero_le j)
  simp only [noncompactGap]
  linarith
/-- Harish-Chandra regular holomorphic discrete series chamber condition on `U(r, s)`. -/
def IsHolomorphicSeries {K : Type*} [Field K] [LinearOrder K] {r s : ℕ} [NeZero r] [NeZero s]
    (Λ : BipartiteWeight K r s) : Prop := IsDominantPair Λ ∧ ((r + s : ℕ) : K) ≤ noncompactGap Λ
/-- Characterization of `kvShiftedWeight K m σ` in the holomorphic discrete series chamber. -/
theorem isHolomorphicSeries_kv_iff (K : Type*) [Field K] [CharZero K] [LinearOrder K]
    [IsStrictOrderedRing K] (m : ℕ) {r s : ℕ} [NeZero r] [NeZero s] (σ : BipartiteSig r s) :
    IsHolomorphicSeries (kvShiftedWeight K m σ) ↔
      IsDominantNat σ.posPart ∧ IsDominantNat σ.negPart ∧
        r + s ≤ σ.posPart (Fin.rev 0) + σ.negPart (Fin.rev 0) + m := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hdom, hgap⟩
    rw [noncompactGap_kvShifted] at hgap
    refine ⟨fun i₁ i₂ hij ↦ ?_, fun j₁ j₂ hij ↦ ?_, ?_⟩
    · have hle := hdom.1 i₁ i₂ hij
      simp only [kvShiftedWeight, kvPosWeight] at hle
      exact Nat.cast_le.mp (by linarith : (σ.posPart i₂ : K) ≤ (σ.posPart i₁ : K))
    · have hle := hdom.2 (Fin.rev j₂) (Fin.rev j₁) (Fin.rev_le_rev.mpr hij)
      simp only [kvShiftedWeight, kvNegWeight, Fin.rev_rev] at hle
      exact Nat.cast_le.mp (by linarith : (σ.negPart j₂ : K) ≤ (σ.negPart j₁ : K))
    · have hcast : ((r + s : ℕ) : K) ≤
          ((σ.posPart (Fin.rev 0) + σ.negPart (Fin.rev 0) + m : ℕ) : K) := by
        simpa only [Nat.cast_add] using hgap
      exact Nat.cast_le.mp hcast
  · rintro ⟨hpos, hneg, hineq⟩
    refine ⟨isDominantPair_kvShifted K m hpos hneg, ?_⟩
    rw [noncompactGap_kvShifted]
    have hcast : ((r + s : ℕ) : K) ≤
        ((σ.posPart (Fin.rev 0) + σ.negPart (Fin.rev 0) + m : ℕ) : K) := Nat.cast_le.mpr hineq
    simpa only [Nat.cast_add] using hcast
/-- In the stable range `r + s ≤ m`, every dominant pair `σ` satisfies `IsKashiwaraSig m σ` and
the weight-gap inequality `IsHolomorphicSeries (kvShiftedWeight K m σ)`. -/
theorem isHolomorphicSeries_of_stable (K : Type*) [Field K] [CharZero K] [LinearOrder K]
    [IsStrictOrderedRing K] {m r s : ℕ} [NeZero r] [NeZero s] (hm : r + s ≤ m)
    {σ : BipartiteSig r s} (hpos : IsDominantNat σ.posPart) (hneg : IsDominantNat σ.negPart) :
    IsKashiwaraSig m σ ∧ IsHolomorphicSeries (kvShiftedWeight K m σ) := by
  refine ⟨isKashiwaraSig_of_stable hm hpos hneg, ?_⟩
  rw [isHolomorphicSeries_kv_iff]
  refine ⟨hpos, hneg, ?_⟩
  omega
/-- Half-sum of positive compact roots `ρ_n` of `U(n)` in standard decreasing coordinates. -/
def weylRho (K : Type*) [Field K] [CharZero K] (n : ℕ) (i : Fin n) : K :=
  (⟨(((Fin.rev i).val : K) - (i.val : K)) / 2, rfl, (two_ne_zero : (2 : K) ≠ 0)⟩ :
    { x : K // x = (((Fin.rev i).val : K) - (i.val : K)) / 2 ∧ (2 : K) ≠ 0 }).1
/-- Doubling `weylRho K n i` expresses `2 ρ_{n, i}` in terms of `n - 1 - 2 i`. -/
theorem two_mul_weylRho (K : Type*) [Field K] [CharZero K] (n : ℕ) (i : Fin n) :
    2 * weylRho K n i = (n : K) - 1 - 2 * (i.val : K) := by
  have hrev : (Fin.rev i).val + (i.val + 1) = n := by
    have hlt : i.val + 1 ≤ n := i.isLt
    rw [Fin.val_rev, Nat.sub_add_cancel hlt]
  have hcast : ((Fin.rev i).val : K) + ((i.val : K) + 1) = (n : K) := by
    exact_mod_cast hrev
  simp only [weylRho]
  linear_combination hcast
/-- Reversing `i` negates `weylRho K n i`. -/
@[scoped simp] theorem weylRho_rev (K : Type*) [Field K] [CharZero K] (n : ℕ) (i : Fin n) :
    weylRho K n (Fin.rev i) = -weylRho K n i := by
  simp only [weylRho, Fin.rev_rev]
  ring
/-- Metaplectic `ρ`-shifted Harish-Chandra parameter on `U(m)`. -/
def unitaryRhoShift (K : Type*) [Field K] [CharZero K] (m r s : ℕ) (μ : Fin m → ℤ) (i : Fin m) :
    K := (μ i : K) + ((r : K) - (s : K)) / 2 + weylRho K m i
/-- Positive-block Weyl shift `ρ_{r, s}^+` for the holomorphic Borel subalgebra of `U(r, s)`. -/
def hermitianRhoPos (K : Type*) [Field K] [CharZero K] (r s : ℕ) (p : Fin r) : K :=
  weylRho K r p - (s : K) / 2
/-- Negative-block Weyl shift `ρ_{r, s}^-` for the holomorphic Borel subalgebra of `U(r, s)`. -/
def hermitianRhoNeg (K : Type*) [Field K] [CharZero K] (r s : ℕ) (j : Fin s) : K :=
  weylRho K s j + (r : K) / 2
/-- Quadratic Casimir eigenvalue of `σ` on `U(m)` normalized at the Fock vacuum `σ = 0`. -/
def casimirUnitary (K : Type*) [Field K] [CharZero K] (m r s : ℕ) (σ : BipartiteSig r s) : K :=
  ∑ i : Fin m,
    (unitaryRhoShift K m r s (toUnitarySig m σ) i ^ 2 - unitaryRhoShift K m r s 0 i ^ 2)
/-- Quadratic Casimir invariant of `kvShiftedWeight K m σ` on `U(r, s)` normalized at `σ = 0`. -/
def casimirHermitian (K : Type*) [Field K] [CharZero K] (m : ℕ) {r s : ℕ}
    (σ : BipartiteSig r s) : K :=
  (∑ p : Fin r,
      (((kvShiftedWeight K m σ).posWeight p + hermitianRhoPos K r s p) ^ 2 -
        ((kvShiftedWeight K m (0 : BipartiteSig r s)).posWeight p +
          hermitianRhoPos K r s p) ^ 2)) +
    (∑ j : Fin s,
      (((kvShiftedWeight K m σ).negWeight j + hermitianRhoNeg K r s j) ^ 2 -
        ((kvShiftedWeight K m (0 : BipartiteSig r s)).negWeight j +
          hermitianRhoNeg K r s j) ^ 2))
private theorem sum_extendPos_eq {K : Type*} [AddCommMonoid K] {m n : ℕ} {a : Fin n → ℕ}
    (ha : IsDominantNat a) (hlen : posSupportLen a ≤ m) (f : ℕ → ℕ → K) (hf0 : ∀ k, f 0 k = 0) :
    (∑ i : Fin m, f (extendPos m a i) i.val) = ∑ p : Fin n, f (a p) p.val := by
  classical
  have hlt_of : ∀ {i : Fin m},
      i ∈ Finset.univ.filter (fun i : Fin m ↦ f (extendPos m a i) i.val ≠ 0) → i.val < n :=
    fun hi ↦ by
      by_contra hge
      exact (Finset.mem_filter.mp hi).2 (by simp [extendPos, hge, hf0])
  have hL := Finset.sum_filter_ne_zero (s := (Finset.univ : Finset (Fin m)))
    (f := fun i ↦ f (extendPos m a i) i.val)
  have hR := Finset.sum_filter_ne_zero (s := (Finset.univ : Finset (Fin n)))
    (f := fun p ↦ f (a p) p.val)
  rw [← hL, ← hR]
  refine Finset.sum_bij
    (s := Finset.univ.filter (fun i : Fin m ↦ f (extendPos m a i) i.val ≠ 0))
    (t := Finset.univ.filter (fun p : Fin n ↦ f (a p) p.val ≠ 0))
    (fun (i : Fin m) hi ↦ ⟨i.val, hlt_of hi⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [extendPos, hlt_of hi, ↓reduceDIte] using (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq)) ?_
    (fun i hi ↦ by simp only [extendPos, hlt_of hi, ↓reduceDIte])
  intro p hp
  have hp' : f (a p) p.val ≠ 0 := (Finset.mem_filter.mp hp).2
  have hap : 0 < a p := Nat.pos_of_ne_zero fun hz ↦ hp' (hz ▸ hf0 p.val)
  have hpm : p.val < m := lt_of_lt_of_le ((lt_posSupportLen_iff ha p).mpr hap) hlen
  refine ⟨⟨p.val, hpm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
  simpa only [extendPos, p.isLt, ↓reduceDIte, Fin.eta] using hp'
/-- Critical-boundary vacuum parameter matching at `m = r + s` between `U(r, s)` and `U(r + s)`. -/
theorem critical_vacuum_rho_match (K : Type*) [Field K] [CharZero K] (r s : ℕ)
    (p : Fin r) (j : Fin s) : ((r + s : ℕ) : K) / 2 + hermitianRhoPos K r s p =
      unitaryRhoShift K (r + s) r s 0 ⟨p.val, Nat.lt_add_right s p.isLt⟩ ∧
      -(((r + s : ℕ) : K) / 2) + hermitianRhoNeg K r s j = unitaryRhoShift K (r + s) r s 0
          (Fin.rev ⟨(Fin.rev j).val, Nat.lt_add_left r (Fin.rev j).isLt⟩) := by
  constructor
  · have h₁ := two_mul_weylRho K r p
    have h₂ := two_mul_weylRho K (r + s) ⟨p.val, Nat.lt_add_right s p.isLt⟩
    simp only [hermitianRhoPos, unitaryRhoShift, Pi.zero_apply, Int.cast_zero, zero_add,
      Nat.cast_add] at h₂ ⊢
    linear_combination (h₁ - h₂) / 2
  · have hj := two_mul_weylRho K s j
    let idx : Fin (r + s) := ⟨(Fin.rev j).val, Nat.lt_add_left r (Fin.rev j).isLt⟩
    have hidx := two_mul_weylRho K (r + s) idx
    have hrev_j : (Fin.rev j).val + (j.val + 1) = s := by
      rw [Fin.val_rev, Nat.sub_add_cancel j.isLt]
    have hrev_cast : ((Fin.rev j).val : K) + ((j.val : K) + 1) = (s : K) := by
      exact_mod_cast hrev_j
    simp only [hermitianRhoNeg, unitaryRhoShift, Pi.zero_apply, Int.cast_zero, zero_add,
      weylRho_rev, Nat.cast_add, idx] at hidx ⊢
    linear_combination (hj + hidx - 2 * hrev_cast) / 2
/-- Algebraic Casimir formula matching: for every admissible signature `σ`, the quadratic Casimir
expressions `casimirHermitian K m σ` and `casimirUnitary K m r s σ` are equal. -/
theorem casimirHermitian_eq_unitary (K : Type*) [Field K] [CharZero K] (m : ℕ) {r s : ℕ}
    {σ : BipartiteSig r s} (hσ : IsKashiwaraSig m σ) :
    casimirHermitian K m σ = casimirUnitary K m r s σ := by
  let gPos : ℕ → ℕ → K := fun x k ↦
    (x : K) ^ 2 + (x : K) * ((m : K) + (r : K) - (s : K) - 1 - 2 * (k : K))
  let gNeg : ℕ → ℕ → K := fun y k ↦
    (y : K) ^ 2 + (y : K) * ((m : K) - (r : K) + (s : K) - 1 - 2 * (k : K))
  have hsplit : casimirUnitary K m r s σ =
      (∑ i : Fin m, gPos (extendPos m σ.posPart i) i.val) +
        (∑ i : Fin m, gNeg (extendNeg m σ.negPart i) (Fin.rev i).val) := by
    simp only [casimirUnitary, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdisj := extendPos_or_extendNeg_eq_zero hσ i
    have htwo_rho := two_mul_weylRho K m i
    have hrev_val : (Fin.rev i).val + (i.val + 1) = m := by
      rw [Fin.val_rev, Nat.sub_add_cancel i.isLt]
    have hrev_cast : ((Fin.rev i).val : K) + ((i.val : K) + 1) = (m : K) := by
      exact_mod_cast hrev_val
    simp only [unitaryRhoShift, toUnitarySig, Pi.zero_apply, Int.cast_zero, zero_add,
      Int.cast_sub, Int.cast_natCast, gPos, gNeg]
    rcases hdisj with hu | hv
    · rw [hu]
      simp only [Nat.cast_zero, zero_sub, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
        zero_add]
      linear_combination ((extendNeg m σ.negPart i : K) * (-htwo_rho + 2 * hrev_cast))
    · rw [hv]
      simp only [Nat.cast_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
      linear_combination ((extendPos m σ.posPart i : K) * htwo_rho)
  have hpos_sum : (∑ i : Fin m, gPos (extendPos m σ.posPart i) i.val) =
      ∑ p : Fin r, gPos (σ.posPart p) p.val :=
    sum_extendPos_eq hσ.1 (le_trans (Nat.le_add_right _ _) hσ.2.2) gPos
      (fun k ↦ by simp [gPos])
  have hneg_rev : (∑ i : Fin m, gNeg (extendNeg m σ.negPart i) (Fin.rev i).val) =
      ∑ i : Fin m, gNeg (extendPos m σ.negPart i) i.val := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.revPerm_apply, extendNeg, extendPos, Fin.rev_rev]
  have hneg_sum : (∑ i : Fin m, gPos (extendPos m σ.posPart i) i.val) +
      (∑ i : Fin m, gNeg (extendNeg m σ.negPart i) (Fin.rev i).val) =
      (∑ p : Fin r, gPos (σ.posPart p) p.val) + (∑ q : Fin s, gNeg (σ.negPart q) q.val) := by
    rw [hpos_sum, hneg_rev,
      sum_extendPos_eq hσ.2.1 (le_trans (Nat.le_add_left _ _) hσ.2.2) gNeg
        (fun k ↦ by simp [gNeg])]
  rw [hsplit, hneg_sum]
  simp only [casimirHermitian]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp_rho := two_mul_weylRho K r p
    simp only [kvShiftedWeight, kvPosWeight, zero_posPart, Pi.zero_apply, Nat.cast_zero, zero_add,
      hermitianRhoPos, gPos]
    linear_combination ((σ.posPart p : K) * hp_rho)
  · rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq_rho := two_mul_weylRho K s q
    simp only [Fin.revPerm_apply, kvShiftedWeight, kvNegWeight, Fin.rev_rev, zero_negPart,
      Pi.zero_apply, Nat.cast_zero, neg_zero, zero_sub, hermitianRhoNeg, weylRho_rev, gNeg]
    linear_combination ((σ.negPart q : K) * hq_rho)
/-- Total linear central character trace on `U(r) × U(s)`. -/
def centralCharLift {K : Type*} [AddCommMonoid K] {r s : ℕ} (Λ : BipartiteWeight K r s) : K :=
  (∑ i : Fin r, Λ.posWeight i) + (∑ j : Fin s, Λ.negWeight j)
/-- Central character identity relating `centralCharLift` on `U(r, s)` to trace plus `(r-s)m/2`. -/
theorem centralCharLift_kvShifted (K : Type*) [Field K] [CharZero K] (m : ℕ) {r s : ℕ}
    {σ : BipartiteSig r s} (hσ : IsKashiwaraSig m σ) : centralCharLift (kvShiftedWeight K m σ) =
      (∑ i : Fin m, (toUnitarySig m σ i : K)) + ((r : K) - (s : K)) * ((m : K) / 2) := by
  have hpos : (∑ i : Fin m, (extendPos m σ.posPart i : K)) = ∑ p : Fin r, (σ.posPart p : K) :=
    sum_extendPos_eq hσ.1 (le_trans (Nat.le_add_right _ _) hσ.2.2) (fun x _ ↦ (x : K))
      (fun _ ↦ Nat.cast_zero)
  have hneg : (∑ i : Fin m, (extendNeg m σ.negPart i : K)) = ∑ q : Fin s, (σ.negPart q : K) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    have hrew : (∑ i : Fin m, (extendNeg m σ.negPart (Fin.revPerm i) : K)) =
        ∑ i : Fin m, (extendPos m σ.negPart i : K) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.revPerm_apply, extendNeg, extendPos, Fin.rev_rev]
    rw [hrew]
    exact sum_extendPos_eq hσ.2.1 (le_trans (Nat.le_add_left _ _) hσ.2.2) (fun y _ ↦ (y : K))
      (fun _ ↦ Nat.cast_zero)
  have hrev_b : (∑ j : Fin s, (σ.negPart (Fin.rev j) : K)) = ∑ q : Fin s, (σ.negPart q : K) := by
    simpa [Fin.revPerm_apply] using
      (Equiv.sum_comp Fin.revPerm (fun q : Fin s ↦ (σ.negPart q : K)))
  simp only [centralCharLift, kvShiftedWeight, kvPosWeight, kvNegWeight, toUnitarySig,
    Int.cast_sub, Int.cast_natCast, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hpos, hneg, hrev_b]
  ring

/-! ### Section 4: Hermitian tube domain, Gaussian decay, and bideterminant terms -/

/-- Hermitian imaginary part `(τ - τᴴ) / (2 i)` on the matrix upper half-space. -/
noncomputable def tubeImagPart {r : ℕ} (τ : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (2 * Complex.I)⁻¹ • (τ - τ.conjTranspose)
/-- Entrywise formula `(τ_{i j} - conj(τ_{j i})) / (2 i)` for `tubeImagPart`. -/
@[scoped simp] theorem tubeImagPart_apply {r : ℕ} (τ : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    tubeImagPart τ i j = (τ i j - star (τ j i)) / (2 * Complex.I) := by
  simp [tubeImagPart, div_eq_inv_mul]
/-- Hermitian real part `(1 / 2) • (τ + τᴴ)` using `halfDimShift ℂ 1`. -/
noncomputable def tubeRealPart {r : ℕ} (τ : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  halfDimShift ℂ 1 • (τ + τ.conjTranspose)
/-- `tubeImagPart τ` is Hermitian for every square complex matrix `τ`. -/
theorem isHermitian_tubeImagPart {r : ℕ} (τ : Matrix (Fin r) (Fin r) ℂ) :
    (tubeImagPart τ).IsHermitian := by
  ext i j
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hstarI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  simp only [Matrix.conjTranspose_apply, tubeImagPart_apply, star_div₀, star_sub, star_star,
    star_mul', star_ofNat, hstarI]
  field_simp
  ring
/-- `tubeRealPart τ` is Hermitian for every square complex matrix `τ`. -/
theorem isHermitian_tubeRealPart {r : ℕ} (τ : Matrix (Fin r) (Fin r) ℂ) :
    (tubeRealPart τ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tubeRealPart, halfDimShift, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, Nat.cast_one, star_mul', star_div₀, star_one, star_ofNat,
    star_add, star_star]
  ring
/-- Canonical Cartesian decomposition `τ = Re(τ) + i Im(τ)`. -/
theorem tube_real_add_imag {r : ℕ} (τ : Matrix (Fin r) (Fin r) ℂ) :
    tubeRealPart τ + Complex.I • tubeImagPart τ = τ := by
  ext i j
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  simp only [Matrix.add_apply, Matrix.smul_apply, tubeRealPart, halfDimShift, tubeImagPart_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, Nat.cast_one]
  field_simp
  ring
/-- Hermitian tube upper half-space condition `(τ - τᴴ) / (2 i) > 0` (positive definite). -/
def IsHermitianTube {r : ℕ} (τ : Matrix (Fin r) (Fin r) ℂ) : Prop := (tubeImagPart τ).PosDef
/-- For any positive-definite `Y`, `i • Y` has imaginary part `Y` and lies in `IsHermitianTube`. -/
theorem isHermitianTube_pureImag {r : ℕ} {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) :
    IsHermitianTube (Complex.I • Y) := by
  have heq : tubeImagPart (Complex.I • Y) = Y := by
    ext i j
    have hher : star (Y j i) = Y i j := congr_fun (congr_fun hY.1 i) j
    have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hstarI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
    simp only [tubeImagPart_apply, Matrix.smul_apply, smul_eq_mul, star_mul', hstarI, hher]
    field_simp
    ring
  simpa only [IsHermitianTube, heq] using hY
/-- Bounded Hermitian domain condition `1 - Z Zᴴ > 0` on `Z : Matrix (Fin r) (Fin s) ℂ`. -/
def IsSiegelDisk {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) : Prop :=
  (1 - Z * Z.conjTranspose).PosDef
/-- The origin `Z = 0` lies in the bounded Hermitian Siegel disk for every `(r, s)`. -/
theorem isSiegelDisk_zero (r s : ℕ) : IsSiegelDisk (0 : Matrix (Fin r) (Fin s) ℂ) := by
  simpa [IsSiegelDisk] using (Matrix.PosDef.one : (1 : Matrix (Fin r) (Fin r) ℂ).PosDef)
/-- Guarded Cayley transform `i (1 + Z)(1 - Z)⁻¹` with explicit `IsUnit (1 - Z).det` guard. -/
noncomputable def cayleyTube {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (hdet : IsUnit (1 - Z).det) :
    Matrix (Fin r) (Fin r) ℂ := Complex.I • ((1 + Z) * (Matrix.nonsingInvUnit (1 - Z) hdet).inv)
/-- The Cayley transform `cayleyTube` maps the origin `Z = 0` into `IsHermitianTube`. -/
theorem isHermitianTube_cayley_zero (r : ℕ) :
    IsHermitianTube (cayleyTube (0 : Matrix (Fin r) (Fin r) ℂ) (by simp)) := by
  have hcay : cayleyTube (0 : Matrix (Fin r) (Fin r) ℂ) (by simp) =
      Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    change Complex.I • ((1 + 0) * (1 - (0 : Matrix (Fin r) (Fin r) ℂ))⁻¹) = Complex.I • 1
    simp
  exact hcay ▸ isHermitianTube_pureImag Matrix.PosDef.one
/-- Quadratic matrix trace `Tr(Xᴴ τ X)` pairing `τ` with `X : Matrix (Fin r) (Fin m) ℂ`. -/
noncomputable def gaussianTrace {r m : ℕ} (τ : Matrix (Fin r) (Fin r) ℂ)
    (X : Matrix (Fin r) (Fin m) ℂ) : ℂ := Matrix.trace (X.conjTranspose * τ * X)
/-- Archimedean Gaussian test weight `exp(π i Tr(Xᴴ τ X))` on the Hermitian tube domain. -/
noncomputable def gaussianWeight {r m : ℕ} (τ : Matrix (Fin r) (Fin r) ℂ)
    (X : Matrix (Fin r) (Fin m) ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * gaussianTrace τ X)
private theorem gaussianTrace_hermitian_im_zero {r m : ℕ} {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (X : Matrix (Fin r) (Fin m) ℂ) : (gaussianTrace H X).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  unfold gaussianTrace
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose,
    (Matrix.isHermitian_conjTranspose_mul_mul X hH).eq]
private theorem gaussianTrace_eq_sum_cols {r m : ℕ} (H : Matrix (Fin r) (Fin r) ℂ)
    (X : Matrix (Fin r) (Fin m) ℂ) : gaussianTrace H X =
      ∑ k : Fin m, star (fun a : Fin r ↦ X a k) ⬝ᵥ (H *ᵥ (fun a : Fin r ↦ X a k)) := by
  simp only [gaussianTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
private theorem exists_col_ne_zero {r m : ℕ} {X : Matrix (Fin r) (Fin m) ℂ} (hX : X ≠ 0) :
    ∃ k : Fin m, (fun a : Fin r ↦ X a k) ≠ 0 := by
  by_contra hall
  have hall' : ∀ k : Fin m, (fun a : Fin r ↦ X a k) = 0 :=
    fun k ↦ Classical.not_not.mp (not_exists.mp hall k)
  exact hX (Matrix.ext fun a k ↦ congr_fun (hall' k) a)
/-- Exact norm formula `‖exp(π i Tr(Xᴴ τ X))‖ = exp(-π Re Tr(Xᴴ Im(τ) X))`. -/
theorem norm_gaussianWeight_eq {r m : ℕ} (τ : Matrix (Fin r) (Fin r) ℂ)
    (X : Matrix (Fin r) (Fin m) ℂ) :
    ‖gaussianWeight τ X‖ = Real.exp (-Real.pi * (gaussianTrace (tubeImagPart τ) X).re) := by
  rw [gaussianWeight, Complex.norm_exp]
  congr 1
  have hdec : gaussianTrace τ X =
      gaussianTrace (tubeRealPart τ) X + Complex.I * gaussianTrace (tubeImagPart τ) X := by
    nth_rw 1 [← tube_real_add_imag τ]
    simp only [gaussianTrace, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have himR := gaussianTrace_hermitian_im_zero (isHermitian_tubeRealPart τ) X
  have himI := gaussianTrace_hermitian_im_zero (isHermitian_tubeImagPart τ) X
  rw [hdec]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.add_im, himR, himI]
  ring
/-- Every Gaussian test value on the tube domain has strictly positive norm. -/
theorem norm_gaussianWeight_pos {r m : ℕ} (τ : Matrix (Fin r) (Fin r) ℂ)
    (X : Matrix (Fin r) (Fin m) ℂ) : 0 < ‖gaussianWeight τ X‖ := by
  rw [gaussianWeight, Complex.norm_exp]
  exact Real.exp_pos _
/-- On `IsHermitianTube τ`, the Gaussian norm never exceeds `1`. -/
theorem norm_gaussianWeight_le_one {r m : ℕ} {τ : Matrix (Fin r) (Fin r) ℂ}
    (hτ : IsHermitianTube τ) (X : Matrix (Fin r) (Fin m) ℂ) : ‖gaussianWeight τ X‖ ≤ 1 := by
  rw [norm_gaussianWeight_eq, Real.exp_le_one_iff]
  have hre : 0 ≤ (gaussianTrace (tubeImagPart τ) X).re := by
    rw [gaussianTrace_eq_sum_cols, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ ↦ hτ.posSemidef.re_dotProduct_nonneg (fun a ↦ X a k)
  nlinarith [Real.pi_pos]
/-- Strict Gaussian decay: on `IsHermitianTube τ`, every `X ≠ 0` has `‖gaussianWeight τ X‖ < 1`. -/
theorem norm_gaussianWeight_lt_one {r m : ℕ} {τ : Matrix (Fin r) (Fin r) ℂ}
    (hτ : IsHermitianTube τ) {X : Matrix (Fin r) (Fin m) ℂ} (hX : X ≠ 0) :
    ‖gaussianWeight τ X‖ < 1 := by
  rw [norm_gaussianWeight_eq, Real.exp_lt_one_iff]
  rcases exists_col_ne_zero hX with ⟨k₀, hk₀⟩
  have hpos : 0 < (gaussianTrace (tubeImagPart τ) X).re := by
    rw [gaussianTrace_eq_sum_cols, Complex.re_sum]
    exact Finset.sum_pos' (fun k _ ↦ hτ.posSemidef.re_dotProduct_nonneg (fun a ↦ X a k))
      ⟨k₀, Finset.mem_univ k₀, hτ.re_dotProduct_pos hk₀⟩
  nlinarith [Real.pi_pos]
/-- Rapid Gaussian decay to `0` along the positive imaginary ray `τ_t = (t i) • 1` for `X ≠ 0`. -/
theorem tendsto_gaussianWeight_ray {r m : ℕ} {X : Matrix (Fin r) (Fin m) ℂ} (hX : X ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ ‖gaussianWeight (((t : ℂ) * Complex.I) • 1) X‖)
      Filter.atTop (nhds 0) := by
  let hOne : (1 : Matrix (Fin r) (Fin r) ℂ).PosDef := Matrix.PosDef.one
  let c : ℝ := (gaussianTrace (1 : Matrix (Fin r) (Fin r) ℂ) X).re
  have hc_pos : 0 < c := by
    rcases exists_col_ne_zero hX with ⟨k₀, hk₀⟩
    simp only [c, gaussianTrace_eq_sum_cols, Complex.re_sum]
    exact Finset.sum_pos' (fun k _ ↦ hOne.posSemidef.re_dotProduct_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, hOne.re_dotProduct_pos hk₀⟩
  have hfun : (fun t : ℝ ↦ ‖gaussianWeight (((t : ℂ) * Complex.I) • 1) X‖) =
      fun t : ℝ ↦ Real.exp (-(Real.pi * c) * t) := by
    ext t
    rw [norm_gaussianWeight_eq]
    congr 1
    have him : tubeImagPart (((t : ℂ) * Complex.I) • (1 : Matrix (Fin r) (Fin r) ℂ)) =
        (t : ℂ) • 1 := by
      ext i j
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hstarI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
      have hstarT : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
      by_cases hij : i = j
      · subst hij
        simp only [tubeImagPart_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          star_mul', hstarI, hstarT]
        field_simp
        ring
      · simp [tubeImagPart_apply, hij, Ne.symm hij]
    rw [him]
    simp only [gaussianTrace, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, c]
    ring
  rw [hfun]
  exact Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]) Filter.tendsto_id)
/-- Upper-left `k × k` principal minor of `X : Matrix (Fin r) (Fin m) ℂ`. -/
noncomputable def principalMinor {r m : ℕ} (k : ℕ) (hr : k ≤ r) (hm : k ≤ m)
    (X : Matrix (Fin r) (Fin m) ℂ) : ℂ :=
  (X.submatrix (fun u : Fin k ↦ ⟨u.val, lt_of_lt_of_le u.isLt hr⟩)
    (fun v : Fin k ↦ ⟨v.val, lt_of_lt_of_le v.isLt hm⟩)).det
/-- Reversed-column `k × k` minor of `Y : Matrix (Fin s) (Fin m) ℂ` on the last `k` columns. -/
noncomputable def tailMinor {s m : ℕ} (k : ℕ) (hs : k ≤ s) (hm : k ≤ m)
    (Y : Matrix (Fin s) (Fin m) ℂ) : ℂ :=
  (Y.submatrix (fun u : Fin k ↦ ⟨u.val, lt_of_lt_of_le u.isLt hs⟩)
    (fun v : Fin k ↦ Fin.rev ⟨v.val, lt_of_lt_of_le v.isLt hm⟩)).det
/-- Guarded adjacent-difference exponent `a_p - a_{p+1}` (and `a_{n-1}` at the final index). -/
def stepExp {n : ℕ} (a : Fin n → ℕ) (ha : IsDominantNat a) (p : Fin n) : ℕ :=
  if h : p.val + 1 < n then
    subGuard (a p) (a ⟨p.val + 1, h⟩) (ha p ⟨p.val + 1, h⟩ (Fin.le_def.mpr (Nat.le_succ p.val)))
  else a p
/-- At the final coordinate `p = Fin.rev 0`, `stepExp` equals `a (Fin.rev 0)`. -/
@[scoped simp] theorem stepExp_rev_zero {n : ℕ} [NeZero n] (a : Fin n → ℕ) (ha : IsDominantNat a) :
    stepExp a ha (Fin.rev 0) = a (Fin.rev 0) := by
  have hn : ¬((Fin.rev (0 : Fin n)).val + 1 < n) := by
    have hpos : 0 < n := NeZero.pos n
    simp only [Fin.val_rev, Fin.val_zero, zero_add]
    omega
  rw [stepExp]
  split_ifs
  rfl
/-- Bideterminant product of powers of `principalMinor` and `tailMinor` on
`M_{r, m}(ℂ) × M_{s, m}(ℂ)` indexed by `σ : BipartiteSig r s`. -/
noncomputable def bidetHighestPoly (m : ℕ) {r s : ℕ} (σ : BipartiteSig r s)
    (hσ : IsKashiwaraSig m σ) (X : Matrix (Fin r) (Fin m) ℂ) (Y : Matrix (Fin s) (Fin m) ℂ) : ℂ :=
  (∏ p : Fin r,
      if hm : p.val + 1 ≤ m then
        principalMinor (p.val + 1) p.isLt hm X ^ stepExp σ.posPart hσ.1 p
      else 1) *
    (∏ q : Fin s,
      if hm : q.val + 1 ≤ m then
        tailMinor (q.val + 1) q.isLt hm Y ^ stepExp σ.negPart hσ.2.1 q
      else 1)
/-- Diagonal torus scaling of `principalMinor` under left multiplication by `Matrix.diagonal t`. -/
theorem principalMinor_diag_mul {r m : ℕ} (k : ℕ) (hr : k ≤ r) (hm : k ≤ m)
    (t : Fin r → ℂ) (X : Matrix (Fin r) (Fin m) ℂ) :
    principalMinor k hr hm (Matrix.diagonal t * X) =
      (∏ u : Fin k, t ⟨u.val, lt_of_lt_of_le u.isLt hr⟩) * principalMinor k hr hm X := by
  simp only [principalMinor]
  have hsub : (Matrix.diagonal t * X).submatrix
      (fun u : Fin k ↦ ⟨u.val, lt_of_lt_of_le u.isLt hr⟩)
      (fun v : Fin k ↦ ⟨v.val, lt_of_lt_of_le v.isLt hm⟩) =
      Matrix.of (fun u v : Fin k ↦ t ⟨u.val, lt_of_lt_of_le u.isLt hr⟩ *
        (X.submatrix (fun u' : Fin k ↦ ⟨u'.val, lt_of_lt_of_le u'.isLt hr⟩)
          (fun v' : Fin k ↦ ⟨v'.val, lt_of_lt_of_le v'.isLt hm⟩)) u v) := by
    ext u v
    simp [Matrix.submatrix_apply, Matrix.diagonal_mul]
  rw [hsub, Matrix.det_mul_column]
/-- Diagonal torus scaling of `tailMinor` under left multiplication by `Matrix.diagonal t`. -/
theorem tailMinor_diag_mul {s m : ℕ} (k : ℕ) (hs : k ≤ s) (hm : k ≤ m)
    (t : Fin s → ℂ) (Y : Matrix (Fin s) (Fin m) ℂ) : tailMinor k hs hm (Matrix.diagonal t * Y) =
      (∏ u : Fin k, t ⟨u.val, lt_of_lt_of_le u.isLt hs⟩) * tailMinor k hs hm Y := by
  simp only [tailMinor]
  have hsub : (Matrix.diagonal t * Y).submatrix
      (fun u : Fin k ↦ ⟨u.val, lt_of_lt_of_le u.isLt hs⟩)
      (fun v : Fin k ↦ Fin.rev ⟨v.val, lt_of_lt_of_le v.isLt hm⟩) =
      Matrix.of (fun u v : Fin k ↦ t ⟨u.val, lt_of_lt_of_le u.isLt hs⟩ *
        (Y.submatrix (fun u' : Fin k ↦ ⟨u'.val, lt_of_lt_of_le u'.isLt hs⟩)
          (fun v' : Fin k ↦ Fin.rev ⟨v'.val, lt_of_lt_of_le v'.isLt hm⟩)) u v) := by
    ext u v
    simp [Matrix.submatrix_apply, Matrix.diagonal_mul]
  rw [hsub, Matrix.det_mul_column]
/-- `bidetHighestPoly` evaluates to `1` on canonical partial isometries `X₀` and `Y₀`. -/
theorem bidetHighestPoly_canon_eq_one (m r s : ℕ) {σ : BipartiteSig r s}
    (hσ : IsKashiwaraSig m σ) : bidetHighestPoly m σ hσ
      (Matrix.of (fun (i : Fin r) (k : Fin m) ↦ if i.val = k.val then 1 else 0))
      (Matrix.of (fun (j : Fin s) (k : Fin m) ↦ if j.val = (Fin.rev k).val then 1 else 0)) = 1 := by
  let X₀ : Matrix (Fin r) (Fin m) ℂ := Matrix.of fun i k ↦ if i.val = k.val then 1 else 0
  let Y₀ : Matrix (Fin s) (Fin m) ℂ :=
    Matrix.of fun j k ↦ if j.val = (Fin.rev k).val then 1 else 0
  have h₁ : ∀ p : Fin r, (if hm : p.val + 1 ≤ m then
      principalMinor (p.val + 1) p.isLt hm X₀ ^ stepExp σ.posPart hσ.1 p else 1) = 1 := fun p ↦ by
    split_ifs with hm
    · have hsub : X₀.submatrix (fun u : Fin (p.val + 1) ↦ ⟨u.val, lt_of_lt_of_le u.isLt p.isLt⟩)
          (fun v : Fin (p.val + 1) ↦ ⟨v.val, lt_of_lt_of_le v.isLt hm⟩) = 1 := by
        ext u v
        simp [X₀, Matrix.submatrix_apply, Matrix.one_apply, Fin.ext_iff]
      simp [principalMinor, hsub]
    · rfl
  have h₂ : ∀ q : Fin s, (if hm : q.val + 1 ≤ m then
      tailMinor (q.val + 1) q.isLt hm Y₀ ^ stepExp σ.negPart hσ.2.1 q else 1) = 1 := fun q ↦ by
    split_ifs with hm
    · have hsub : Y₀.submatrix (fun u : Fin (q.val + 1) ↦ ⟨u.val, lt_of_lt_of_le u.isLt q.isLt⟩)
          (fun v : Fin (q.val + 1) ↦ Fin.rev ⟨v.val, lt_of_lt_of_le v.isLt hm⟩) = 1 := by
        ext u v
        simp only [Y₀, Matrix.submatrix_apply, Matrix.of_apply, Fin.rev_rev, Matrix.one_apply,
          Fin.ext_iff]
      simp [tailMinor, hsub]
    · rfl
  change bidetHighestPoly m σ hσ X₀ Y₀ = 1
  unfold bidetHighestPoly
  simp only [h₁, h₂, Finset.prod_const_one, mul_one]
/-- Guarded determinant inverse `det(M)⁻¹` requiring an explicit `IsUnit M.det` proof. -/
noncomputable def guardedDetInv {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (hdet : IsUnit M.det) : ℂ :=
  ↑((IsUnit.mk0 M.det hdet.ne_zero).unit⁻¹)
/-- Multiplying `M.det` by `guardedDetInv M hdet` yields `1` without division-by-zero junk. -/
@[scoped simp]
theorem mul_guardedDetInv {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (hdet : IsUnit M.det) :
    M.det * guardedDetInv M hdet = 1 := IsUnit.mul_val_inv (IsUnit.mk0 M.det hdet.ne_zero)
/-- Algebraic expression `(det(c τ + d)⁻¹ * ζ)^m` for a parameter `ζ : ℂ`; when
`ζ ^ 2 = (c * τ + d).det`, its square equals `det(c τ + d)^{-m}`. -/
noncomputable def metaplecticFactor (m : ℕ) {r : ℕ} (c d τ : Matrix (Fin r) (Fin r) ℂ) (ζ : ℂ)
    (hdet : IsUnit (c * τ + d).det) : ℂ := (guardedDetInv (c * τ + d) hdet * ζ) ^ m
/-- Squaring `metaplecticFactor` when `ζ ^ 2 = det(c τ + d)` yields `det(c τ + d)^{-m}`. -/
theorem metaplecticFactor_sq (m : ℕ) {r : ℕ} (c d τ : Matrix (Fin r) (Fin r) ℂ) {ζ : ℂ}
    (hdet : IsUnit (c * τ + d).det) (hζ : ζ ^ 2 = (c * τ + d).det) :
    metaplecticFactor m c d τ ζ hdet ^ 2 = guardedDetInv (c * τ + d) hdet ^ m := by
  have hmul : (guardedDetInv (c * τ + d) hdet * ζ) ^ 2 = guardedDetInv (c * τ + d) hdet := by
    calc (guardedDetInv (c * τ + d) hdet * ζ) ^ 2
        = guardedDetInv (c * τ + d) hdet * ((c * τ + d).det * guardedDetInv (c * τ + d) hdet) := by
          rw [mul_pow, hζ]
          ring
      _ = guardedDetInv (c * τ + d) hdet := by rw [mul_guardedDetInv, mul_one]
  rw [metaplecticFactor, ← pow_mul, mul_comm m 2, pow_mul, hmul]
/-- Product `bidetHighestPoly m σ hσ X Y * gaussianWeight τ X`, with Gaussian factor in `X`
only (no Gaussian factor in `Y`). -/
noncomputable def hermitianThetaTerm (m : ℕ) {r s : ℕ} (σ : BipartiteSig r s)
    (hσ : IsKashiwaraSig m σ) (τ : Matrix (Fin r) (Fin r) ℂ) (X : Matrix (Fin r) (Fin m) ℂ)
    (Y : Matrix (Fin s) (Fin m) ℂ) : ℂ := bidetHighestPoly m σ hσ X Y * gaussianWeight τ X
/-- On `IsHermitianTube τ`, `‖hermitianThetaTerm‖ ≤ ‖bidetHighestPoly‖`. -/
theorem norm_hermitianThetaTerm_le (m : ℕ) {r s : ℕ} (σ : BipartiteSig r s)
    (hσ : IsKashiwaraSig m σ) {τ : Matrix (Fin r) (Fin r) ℂ} (hτ : IsHermitianTube τ)
    (X : Matrix (Fin r) (Fin m) ℂ) (Y : Matrix (Fin s) (Fin m) ℂ) :
    ‖hermitianThetaTerm m σ hσ τ X Y‖ ≤ ‖bidetHighestPoly m σ hσ X Y‖ := by
  rw [hermitianThetaTerm, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_gaussianWeight_le_one hτ X)
/-- On `τ = i • Y` with `Y.PosDef`, every Gaussian Fourier factor is strictly positive real. -/
theorem gaussianWeight_pureImag_pos {r m : ℕ} {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef)
    (X : Matrix (Fin r) (Fin m) ℂ) :
    (gaussianWeight (Complex.I • Y) X).im = 0 ∧ 0 < (gaussianWeight (Complex.I • Y) X).re := by
  have him : (gaussianTrace Y X).im = 0 := gaussianTrace_hermitian_im_zero hY.1 X
  have hsmul : gaussianTrace (Complex.I • Y) X = Complex.I * gaussianTrace Y X := by
    simp only [gaussianTrace, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hexp : Real.pi * Complex.I * gaussianTrace (Complex.I • Y) X =
      ((-Real.pi * (gaussianTrace Y X).re : ℝ) : ℂ) := by
    rw [hsmul]
    exact Complex.ext (by simp [him]) (by simp [him])
  rw [gaussianWeight, hexp, ← Complex.ofReal_exp]
  exact ⟨Complex.ofReal_im _, by simpa only [Complex.ofReal_re] using Real.exp_pos _⟩
/-- Finite diagonal Fourier–theta partial sum on `τ = i • Y` weighted by `|coeff X|²`. -/
noncomputable def fourierPosSum {r m : ℕ} (Y : Matrix (Fin r) (Fin r) ℂ)
    (S : Finset (Matrix (Fin r) (Fin m) ℂ)) (coeff : Matrix (Fin r) (Fin m) ℂ → ℂ) : ℝ :=
  ∑ X ∈ S, Complex.normSq (coeff X) * (gaussianWeight (Complex.I • Y) X).re
/-- Strict Fourier positivity: for `Y.PosDef`, `fourierPosSum Y S coeff > 0` if `∃ X ∈ S, ≠ 0`. -/
theorem fourierPosSum_pos {r m : ℕ} {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef)
    {S : Finset (Matrix (Fin r) (Fin m) ℂ)} {coeff : Matrix (Fin r) (Fin m) ℂ → ℂ}
    (hne : ∃ X ∈ S, coeff X ≠ 0) : 0 < fourierPosSum Y S coeff := by
  rcases hne with ⟨X₀, hX₀S, hX₀⟩
  refine Finset.sum_pos' (fun X _ ↦ mul_nonneg (Complex.normSq_nonneg _)
    (le_of_lt (gaussianWeight_pureImag_pos hY X).2))
    ⟨X₀, hX₀S, mul_pos (Complex.normSq_pos.mpr hX₀) (gaussianWeight_pureImag_pos hY X₀).2⟩
/-- Concrete pair of a Hermitian tube matrix `τ` and rectangular test matrix `X`. -/
structure TubeTestPair (r m : ℕ) where
  /-- Point in the square complex matrix space representing the tube variable `τ`. -/
  tubeMat : Matrix (Fin r) (Fin r) ℂ
  /-- Rectangular sample matrix `X : Matrix (Fin r) (Fin m) ℂ`. -/
  sampleMat : Matrix (Fin r) (Fin m) ℂ

/-! ### Section 5: Sharpness counterexamples and closed `0`-binder ground realizations -/

/-- Unreversed negative shift `-b_j - m / 2` omitting the order-reversing involution `Fin.rev`. -/
def unreversedNeg (K : Type*) [Field K] [CharZero K] (m : ℕ) {s : ℕ} (b : Fin s → ℕ)
    (j : Fin s) : K :=
  (⟨-((b j : K)) - (m : K) / 2, rfl, (two_ne_zero : (2 : K) ≠ 0)⟩ :
    { x : K // x = -((b j : K)) - (m : K) / 2 ∧ (2 : K) ≠ 0 }).1
/-- Full-support constant-`1` bipartite signature of support lengths `(r, s)`. -/
def fullSupportSig (r s : ℕ) : BipartiteSig r s :=
  { posPart := Function.const (Fin r) 1, negPart := Function.const (Fin s) 1 }
/-- Sharpness (a): below `m < r + s`, the trivial signature `0` fails `IsHolomorphicSeries`. -/
theorem sharpness_below_threshold {m r s : ℕ} [NeZero r] [NeZero s] (hlt : m < r + s) :
    IsKashiwaraSig m (0 : BipartiteSig r s) ∧
      IsDominantPair (kvShiftedWeight ℚ m (0 : BipartiteSig r s)) ∧
      ¬IsHolomorphicSeries (kvShiftedWeight ℚ m (0 : BipartiteSig r s)) := by
  refine ⟨isKashiwaraSig_zero m r s,
    isDominantPair_kvShifted ℚ m (isDominantNat_zero r) (isDominantNat_zero s), ?_⟩
  rw [isHolomorphicSeries_kv_iff]
  rintro ⟨_, _, hineq⟩
  simp only [zero_posPart, zero_negPart, Pi.zero_apply, zero_add] at hineq
  omega
/-- Concrete `(m, r, s) = (2, 2, 2)` sharpness: `noncompactGap = 2 < 4`, failing discrete series. -/
theorem sharpness_two_two_two : noncompactGap (kvShiftedWeight ℚ 2 (0 : BipartiteSig 2 2)) = 2 ∧
      ¬IsHolomorphicSeries (kvShiftedWeight ℚ 2 (0 : BipartiteSig 2 2)) :=
  ⟨by norm_num [noncompactGap_kvShifted], (sharpness_below_threshold (by decide : 2 < 2 + 2)).2.2⟩
/-- Sharpness (b): without `Fin.rev`, `unreversedNeg` reverses dominance whenever `b_1 < b_0`. -/
theorem sharpness_unreversed_neg (m : ℕ) {s : ℕ} (hs : 2 ≤ s) {b : Fin s → ℕ}
    (hb : IsDominantNat b) (hstrict : b ⟨1, hs⟩ < b ⟨0, by omega⟩) :
    IsDominantField (kvNegWeight ℚ m b) ∧ ¬IsDominantField (unreversedNeg ℚ m b) := by
  refine ⟨isDominantField_kvNeg ℚ m hb, fun hdom ↦ ?_⟩
  have hle := hdom ⟨0, by omega⟩ ⟨1, hs⟩ (Fin.le_def.mpr (Nat.zero_le 1))
  have hcast : (b ⟨1, hs⟩ : ℚ) < (b ⟨0, by omega⟩ : ℚ) := Nat.cast_lt.mpr hstrict
  simp only [unreversedNeg] at hle
  linarith
/-- Sharpness (c): for `m < r + s`, `fullSupportSig r s` violates `IsKashiwaraSig m`. -/
theorem sharpness_full_support_depth {m r s : ℕ} (hlt : m < r + s) :
    IsDominantNat (fullSupportSig r s).posPart ∧ IsDominantNat (fullSupportSig r s).negPart ∧
      ¬IsKashiwaraSig m (fullSupportSig r s) := by
  refine ⟨isDominantNat_const r 1, isDominantNat_const s 1, fun hkv ↦ ?_⟩
  have hp : posSupportLen (fullSupportSig r s).posPart = r := by
    simp [posSupportLen, fullSupportSig]
  have hn : negSupportLen (fullSupportSig r s).negPart = s := by
    simp [negSupportLen, fullSupportSig]
  have hdepth := hkv.2.2
  omega
/-- Sharpness (d): on real Hermitian `τ = τᴴ`, `‖gaussianWeight τ X‖ = 1` with zero decay. -/
theorem sharpness_real_boundary {r m : ℕ} {τ : Matrix (Fin r) (Fin r) ℂ} (hτ : τ.IsHermitian)
    (X : Matrix (Fin r) (Fin m) ℂ) : ‖gaussianWeight τ X‖ = 1 := by
  have him : tubeImagPart τ = 0 := by simp [tubeImagPart, hτ.eq]
  simp [norm_gaussianWeight_eq, him, gaussianTrace]
/-- Ground realization 1 of `BipartiteSig` at `(4, 2, 2)` with `(3, 1)` and `(2, 1)`. -/
def sigGroundFour : BipartiteSig 2 2 where
  posPart i := if i.val = 0 then 3 else 1
  negPart j := if j.val = 0 then 2 else 1
/-- Ground realization 2 of `BipartiteSig` at `(5, 3, 2)` with `(4, 2, 0)` and `(3, 1)`. -/
def sigGroundFive : BipartiteSig 3 2 where
  posPart i := if i.val = 0 then 4 else if i.val = 1 then 2 else 0
  negPart j := if j.val = 0 then 3 else 1
/-- Ground realization 1 of `BipartiteWeight` at `(4, 2, 2)` giving `(5, 3)` and `(-3, -4)`. -/
def weightGroundFour : BipartiteWeight ℚ 2 2 := kvShiftedWeight ℚ 4 sigGroundFour
/-- Ground realization 2 of `BipartiteWeight` at `(5, 3, 2)` giving half-integral weights. -/
def weightGroundFive : BipartiteWeight ℚ 3 2 := kvShiftedWeight ℚ 5 sigGroundFive
/-- Ground realization 1 of `TubeTestPair` at `(r, m) = (2, 4)` with imaginary part `diag(2, 3)`. -/
noncomputable def tubeGroundTwo : TubeTestPair 2 4 where
  tubeMat := Matrix.of (fun i j : Fin 2 ↦
    if i = j then (if i.val = 0 then 1 + 2 * Complex.I else 2 + 3 * Complex.I) else 1)
  sampleMat := Matrix.of (fun (i : Fin 2) (k : Fin 4) ↦ if i.val = k.val then 1 else 0)
/-- Ground realization 2 of `TubeTestPair` at `(3, 5)` with imaginary part `diag(1, 2, 4)`. -/
noncomputable def tubeGroundThree : TubeTestPair 3 5 where
  tubeMat := Complex.I • Matrix.diagonal (fun i : Fin 3 ↦
    if i.val = 0 then (1 : ℂ) else if i.val = 1 then 2 else 4)
  sampleMat := Matrix.of (fun (i : Fin 3) (k : Fin 5) ↦ if i.val = k.val then 2 else 0)
/-- Closed `0`-binder verification of `sigGroundFour` and `weightGroundFour` at `(4, 2, 2)`. -/
theorem groundFour_holomorphic_lift :
    (sigGroundFour).posPart 0 = 3 ∧ (sigGroundFour).negPart 1 = 1 ∧
      (weightGroundFour).posWeight 0 + (weightGroundFour).negWeight 1 = 1 ∧
      IsHolomorphicSeries weightGroundFour :=
  ⟨rfl, rfl,
    by norm_num [weightGroundFour, kvShiftedWeight, kvPosWeight, kvNegWeight, sigGroundFour,
      Fin.val_rev],
    (isHolomorphicSeries_of_stable ℚ (by decide : 2 + 2 ≤ 4)
      (by
        unfold IsDominantNat sigGroundFour
        decide)
      (by
        unfold IsDominantNat sigGroundFour
        decide)).2⟩
/-- Closed `0`-binder verification of `sigGroundFive` and `weightGroundFive` at `(5, 3, 2)`. -/
theorem groundFive_half_integral_lift :
    (sigGroundFive).posPart 1 = 2 ∧ (sigGroundFive).negPart 0 = 3 ∧
      (weightGroundFive).posWeight 0 + (weightGroundFive).negWeight 0 = 3 ∧
      IsHolomorphicSeries weightGroundFive :=
  ⟨rfl, rfl,
    by norm_num [weightGroundFive, kvShiftedWeight, kvPosWeight, kvNegWeight, sigGroundFive,
      Fin.val_rev],
    (isHolomorphicSeries_of_stable ℚ (by decide : 3 + 2 ≤ 5)
      (by
        unfold IsDominantNat sigGroundFive
        decide)
      (by
        unfold IsDominantNat sigGroundFive
        decide)).2⟩
/-- Closed `0`-binder verification of `tubeGroundTwo` and `tubeGroundThree` Gaussian decay. -/
theorem groundTube_strict_decay : IsHermitianTube (tubeGroundTwo).tubeMat ∧
      ‖gaussianWeight (tubeGroundTwo).tubeMat (tubeGroundTwo).sampleMat‖ < 1 ∧
      IsHermitianTube (tubeGroundThree).tubeMat ∧
      ‖gaussianWeight (tubeGroundThree).tubeMat (tubeGroundThree).sampleMat‖ < 1 := by
  have htube₂ : IsHermitianTube (tubeGroundTwo).tubeMat := by
    have him : tubeImagPart (tubeGroundTwo).tubeMat =
        Matrix.diagonal (fun i : Fin 2 ↦ if i.val = 0 then (2 : ℂ) else 3) := by
      ext i j
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hstarI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
      by_cases hij : i = j
      · subst hij
        by_cases hi0 : i.val = 0
        · simp only [tubeImagPart_apply, tubeGroundTwo, Matrix.of_apply, ↓reduceIte, hi0,
            Matrix.diagonal_apply_eq, star_add, star_one, star_mul', star_ofNat, hstarI]
          field_simp
          ring
        · simp only [tubeImagPart_apply, tubeGroundTwo, Matrix.of_apply, ↓reduceIte, hi0,
            Matrix.diagonal_apply_eq, star_add, star_ofNat, star_mul', hstarI]
          field_simp
          ring
      · simp [tubeImagPart_apply, tubeGroundTwo, hij, Ne.symm hij, Matrix.diagonal_apply_ne]
    rw [IsHermitianTube, him]
    exact Matrix.PosDef.diagonal fun i ↦ by
      by_cases hi0 : i.val = 0
      · norm_num [hi0, Complex.lt_def]
      · norm_num [hi0, Complex.lt_def]
  have hne₂ : (tubeGroundTwo).sampleMat ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [tubeGroundTwo] at h00
  have htube₃ : IsHermitianTube (tubeGroundThree).tubeMat :=
    isHermitianTube_pureImag (Matrix.PosDef.diagonal fun i ↦ by
      by_cases hi0 : i.val = 0
      · norm_num [hi0, Complex.lt_def]
      · by_cases hi1 : i.val = 1
        · norm_num [hi0, hi1, Complex.lt_def]
        · norm_num [hi0, hi1, Complex.lt_def])
  have hne₃ : (tubeGroundThree).sampleMat ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [tubeGroundThree] at h00
  exact ⟨htube₂, norm_gaussianWeight_lt_one htube₂ hne₂,
    htube₃, norm_gaussianWeight_lt_one htube₃ hne₃⟩

end RepresentationTheory.WeilRepresentation.KashiwaraWeightLift
