/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.FiniteLength
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Subrepresentation

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Order.JordanHolder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zelevinsky Standard-Module Unique Cosocle and Tadić Generic Unitary Dual of GL_n(F)

Zelevinsky segments, multisegments, `zelevinskyGrothendieckRingEquiv`, smooth finite-length
quotients, `jhMult`, exact `jacquetCoinvRep`, `zelevinsky_standardModule_uniqueCosocle`, Tadić's
generic unitary dual (`tadic_genericUnitaryDual_classification`,
`tadic_genericUnitaryDual_exponent_lt_half`, `exists_generic_tadicUnitaryParam_iff`), spherical
Hecke bounds, and concrete ground evaluations / drop-one sharpness counterexamples.

References: Zelevinsky, *Ann. Sci. ÉNS* 13 (1980), 165–210;
Tadić, *Ann. Sci. ÉNS* 19 (1986), 335–382.
-/
public section
open scoped BigOperators InnerProductSpace MonoidAlgebra
namespace PaperLib.RepresentationTheory.Reductive.SmoothAdmissible
universe u v
/-! ### Section 1: Zelevinsky Segments, Multisegments, and Polynomial Ring Structure -/
section ZelevinskySegments
/-- Rank grading assigning a `GL_d`-rank `deg` to supercuspidal classes `C`. -/
structure CuspidalGrading (C : Type u) where
  /-- Rank of a supercuspidal class. -/ deg : C → ℕ

/-- A Zelevinsky segment `[ν^a ρ, ν^{a + k} ρ]` with base `cusp`, start `a`, and length `k + 1`. -/
@[ext] structure Segment (C : Type u) where
  /-- Base supercuspidal class. -/ cusp : C
  /-- Starting twist exponent. -/ start : ℝ
  /-- Segment length minus one. -/ lenPred : ℕ
namespace Segment
variable {C : Type u}
/-- Segment length `k + 1`. -/ @[expose] def len (Δ : Segment C) : ℕ := Δ.lenPred + 1

/-- Right endpoint `a + k`. -/ @[expose] def stop (Δ : Segment C) : ℝ := Δ.start + Δ.lenPred

/-- Central exponent `a + k/2`. -/
@[expose] noncomputable def exponent (Δ : Segment C) : ℝ := Δ.start + (Δ.lenPred : ℝ) / 2

/-- Total `GL_n`-rank of `Δ`. -/
@[expose] def degree (D : CuspidalGrading C) (Δ : Segment C) : ℕ := Δ.len * D.deg Δ.cusp

/-- Twist shift of `Δ` by `α`. -/
@[expose] def shift (α : ℝ) (Δ : Segment C) : Segment C := ⟨Δ.cusp, Δ.start + α, Δ.lenPred⟩

/-- Hermitian dual segment of `Δ`. -/
@[expose] def hermitianDual (Δ : Segment C) : Segment C := ⟨Δ.cusp, -Δ.stop, Δ.lenPred⟩

/-- Zero central exponent condition. -/
@[expose] def IsUnitaryDiscrete (Δ : Segment C) : Prop := Δ.exponent = 0

/-- Unitarily centered shift of `Δ`. -/
@[expose] noncomputable def center (Δ : Segment C) : Segment C := Δ.shift (-Δ.exponent)

@[simp] theorem shift_exponent (α : ℝ) (Δ : Segment C) :
    (Δ.shift α).exponent = Δ.exponent + α := by simp only [exponent, shift]; ring

@[simp] theorem shift_shift (α β : ℝ) (Δ : Segment C) :
    (Δ.shift α).shift β = Δ.shift (α + β) := by ext <;> simp [shift, add_assoc]

@[simp] theorem hermitianDual_exponent (Δ : Segment C) :
    Δ.hermitianDual.exponent = -Δ.exponent := by simp only [hermitianDual, exponent, stop]; ring

@[simp] theorem hermitianDual_shift (α : ℝ) (Δ : Segment C) :
    (Δ.shift α).hermitianDual = Δ.hermitianDual.shift (-α) := by
  ext <;> try rfl
  simp only [hermitianDual, shift, stop]; ring

@[simp] theorem shift_exponent_center (Δ : Segment C) : Δ.center.shift Δ.exponent = Δ := by
  ext <;> simp [center, shift]

theorem hermitianDual_eq_self_iff (Δ : Segment C) :
    Δ.hermitianDual = Δ ↔ Δ.IsUnitaryDiscrete := by
  refine ⟨fun h ↦ by
      have hx := congrArg exponent h; rw [hermitianDual_exponent] at hx
      unfold IsUnitaryDiscrete; linarith,
    fun h ↦ by
      unfold IsUnitaryDiscrete exponent at h; ext <;> try rfl
      simp only [hermitianDual, stop]; linarith⟩

/-- Precedence relation `Δ₁ ≺ Δ₂` on segments. -/
@[expose] def Precedes (Δ₁ Δ₂ : Segment C) : Prop :=
  Δ₁.cusp = Δ₂.cusp ∧ (∃ m : ℤ, Δ₂.start = Δ₁.start + m) ∧
    Δ₁.start < Δ₂.start ∧ Δ₂.start ≤ Δ₁.stop + 1 ∧ Δ₁.stop < Δ₂.stop

/-- Two segments are linked if one precedes the other. -/
@[expose] def Linked (Δ₁ Δ₂ : Segment C) : Prop := Δ₁.Precedes Δ₂ ∨ Δ₂.Precedes Δ₁

theorem linked_shift_iff (α : ℝ) (Δ₁ Δ₂ : Segment C) :
    (Δ₁.shift α).Linked (Δ₂.shift α) ↔ Δ₁.Linked Δ₂ := by
  have hp : ∀ A B : Segment C, (A.shift α).Precedes (B.shift α) ↔ A.Precedes B := fun A B ↦ by
    simp only [Precedes, shift, stop]
    exact ⟨fun ⟨c, ⟨m, hm⟩, h1, h2, h3⟩ ↦ ⟨c, ⟨m, by linarith⟩, by linarith, by linarith,
      by linarith⟩, fun ⟨c, ⟨m, hm⟩, h1, h2, h3⟩ ↦ ⟨c, ⟨m, by linarith⟩, by linarith, by linarith,
      by linarith⟩⟩
  simp only [Linked, hp]

private theorem precedes_shift_self_iff (Δ : Segment C) (α β : ℝ) :
    (Δ.shift α).Precedes (Δ.shift β) ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ Δ.len ∧ β - α = n := by
  refine ⟨fun ⟨_, ⟨m, hm⟩, h1, h2, _⟩ ↦ by
      simp only [shift, stop] at hm h1 h2
      have hmpos : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
      have hmle : m ≤ (Δ.len : ℤ) := by
        exact_mod_cast (show (m : ℝ) ≤ (Δ.len : ℝ) by unfold len; push_cast; linarith)
      have hnat : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg (by omega) : (m.toNat : ℤ) = m)
      exact ⟨m.toNat, by omega, by omega, by linarith⟩,
    fun ⟨n, hn1, hnle, hba⟩ ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
      have hn_le : (n : ℝ) ≤ (Δ.lenPred : ℝ) + 1 := by
        simpa [len] using (show (n : ℝ) ≤ (Δ.len : ℝ) by exact_mod_cast hnle)
      refine ⟨rfl, ⟨(n : ℤ), ?_⟩, ?_, ?_, ?_⟩ <;> simp only [shift, stop] <;> (push_cast; linarith)⟩

/-- Two shifts of `Δ` are linked iff `|β - α|` is a positive integer at most `Δ.len`. -/
theorem linked_shift_self_iff (Δ : Segment C) (α β : ℝ) :
    (Δ.shift α).Linked (Δ.shift β) ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ Δ.len ∧ |β - α| = n := by
  rw [Linked, precedes_shift_self_iff, precedes_shift_self_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨n, h1, h2, he⟩ ↦ ⟨n, h1, h2, by
      rw [he, abs_of_nonneg (Nat.cast_nonneg n)]⟩) (fun ⟨n, h1, h2, he⟩ ↦ ⟨n, h1, h2, by
      rw [abs_sub_comm, he, abs_of_nonneg (Nat.cast_nonneg n)]⟩),
    fun ⟨n, h1, h2, habs⟩ ↦ (le_or_gt α β).elim
      (fun h ↦ Or.inl ⟨n, h1, h2, by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at habs⟩)
      (fun h ↦ Or.inr ⟨n, h1, h2, by
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_lt h))] at habs⟩)⟩

/-- `{ν^α Δ, ν^{-α} Δ}` is linked iff `|2α| ∈ {1, ..., Δ.len}`; `|α| = 1/2` is the first point. -/
theorem linked_complementary_pair_iff (Δ : Segment C) (α : ℝ) :
    (Δ.shift α).Linked (Δ.shift (-α)) ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ Δ.len ∧ |2 * α| = n := by
  rw [linked_shift_self_iff,
    show |-α - α| = |2 * α| by rw [show -α - α = -(2 * α) by ring, abs_neg]]
end Segment
/-- A multisegment is a finite multiset of Zelevinsky segments. -/
abbrev Multisegment (C : Type u) := Multiset (Segment C)
namespace Multisegment
variable {C : Type u}
/-- Sum of lengths. -/ @[expose] def totalLen (m : Multisegment C) : ℕ := (m.map Segment.len).sum

/-- Sum of squared segment lengths. -/
@[expose] def sumLenSq (m : Multisegment C) : ℕ := (m.map fun Δ ↦ Δ.len ^ 2).sum

/-- Total rank. -/ @[expose] def degree (D : CuspidalGrading C) (m : Multisegment C) : ℕ :=
  (m.map (Segment.degree D)).sum

/-- Segmentwise Hermitian dual. -/
@[expose] def hermitianDual (m : Multisegment C) : Multisegment C := m.map Segment.hermitianDual

/-- Self-Hermitian condition. -/
@[expose] def IsHermitian (m : Multisegment C) : Prop := hermitianDual m = m

/-- Pairwise unlinkedness condition on a multisegment. -/
@[expose] def PairwiseUnlinked (m : Multisegment C) : Prop :=
  ∀ Δ₁ Δ₂ rest, m = Δ₁ ::ₘ Δ₂ ::ₘ rest → ¬ Δ₁.Linked Δ₂

private theorem isHermitian_add {m₁ m₂ : Multisegment C}
    (h₁ : IsHermitian m₁) (h₂ : IsHermitian m₂) : IsHermitian (m₁ + m₂) := by
  unfold IsHermitian hermitianDual at h₁ h₂ ⊢; rw [Multiset.map_add, h₁, h₂]

private theorem pairwiseUnlinked_of_le {m₁ m₂ : Multisegment C} (hle : m₁ ≤ m₂)
    (h₂ : PairwiseUnlinked m₂) : PairwiseUnlinked m₁ := fun Δ₁ Δ₂ rest heq ↦ by
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp hle; rw [heq] at h₂
  exact h₂ Δ₁ Δ₂ (rest + t) (by rw [Multiset.cons_add, Multiset.cons_add])

private theorem sumLenSq_le_totalLen_sq (m : Multisegment C) : sumLenSq m ≤ (totalLen m) ^ 2 := by
  induction m using Multiset.induction_on with
  | empty => simp [sumLenSq, totalLen] | cons Δ s ih =>
    simp only [sumLenSq, totalLen, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    have : (Δ.len + (s.map Segment.len).sum) ^ 2 =
        Δ.len ^ 2 + 2 * Δ.len * (s.map Segment.len).sum + (s.map Segment.len).sum ^ 2 := by ring
    omega

private theorem shiftNat_spec {Δ₁ Δ₂ : Segment C} (h : Δ₁.Precedes Δ₂) :
    Δ₂.start = Δ₁.start + ((h.2.1.choose).toNat : ℝ) ∧
      1 ≤ (h.2.1.choose).toNat ∧ (h.2.1.choose).toNat ≤ Δ₁.len := by
  have hm := h.2.1.choose_spec
  have hmpos : (0 : ℤ) < h.2.1.choose := by
    exact_mod_cast (show (0 : ℝ) < (h.2.1.choose : ℝ) by linarith [h.2.2.1])
  have hcast : (((h.2.1.choose).toNat : ℕ) : ℝ) = (h.2.1.choose : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega) : (h.2.1.choose.toNat : ℤ) = _)
  have hlen : (h.2.1.choose).toNat ≤ Δ₁.len := by
    have hle1 := h.2.2.2.1; unfold Segment.stop at hle1
    exact_mod_cast (show (((h.2.1.choose).toNat : ℕ) : ℝ) ≤ (Δ₁.len : ℝ) by
      unfold Segment.len; push_cast; linarith)
  exact ⟨by linarith, by omega, hlen⟩

/-- Elementary replacement of `Δ₁ ≺ Δ₂` by `{Δ₁ ∪ Δ₂}` or `{Δ₁ ∪ Δ₂, Δ₁ ∩ Δ₂}`. -/
@[expose] noncomputable def elemReplace (Δ₁ Δ₂ : Segment C) (h : Δ₁.Precedes Δ₂) : Multisegment C :=
  let s := (h.2.1.choose).toNat; let u : Segment C := ⟨Δ₁.cusp, Δ₁.start, s + Δ₂.lenPred⟩
  if s ≤ Δ₁.lenPred then u ::ₘ {⟨Δ₁.cusp, Δ₂.start, Δ₁.lenPred - s⟩} else {u}

/-- One elementary segment-replacement operation `m' <₁ m`. -/
@[expose] def ElemOp (m' m : Multisegment C) : Prop :=
  ∃ (Δ₁ Δ₂ : Segment C) (rest : Multisegment C) (h : Δ₁.Precedes Δ₂),
    m = Δ₁ ::ₘ Δ₂ ::ₘ rest ∧ m' = elemReplace Δ₁ Δ₂ h + rest

theorem elemOp_of_precedes {Δ₁ Δ₂ : Segment C} (h : Δ₁.Precedes Δ₂) (rest : Multisegment C) :
    ElemOp (elemReplace Δ₁ Δ₂ h + rest) (Δ₁ ::ₘ Δ₂ ::ₘ rest) := ⟨Δ₁, Δ₂, rest, h, rfl, rfl⟩

theorem totalLen_eq_of_elemOp {m' m : Multisegment C} (h : ElemOp m' m) :
    totalLen m' = totalLen m := by
  rcases h with ⟨Δ₁, Δ₂, rest, hp, rfl, rfl⟩; obtain ⟨_, _, hsle⟩ := shiftNat_spec hp
  simp only [totalLen, Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons,
    elemReplace]; split_ifs <;> simp [Segment.len] <;> unfold Segment.len at hsle <;> omega

theorem degree_eq_of_elemOp (D : CuspidalGrading C) {m' m : Multisegment C} (h : ElemOp m' m) :
    degree D m' = degree D m := by
  rcases h with ⟨Δ₁, Δ₂, rest, hp, rfl, rfl⟩; obtain ⟨_, _, hsle⟩ := shiftNat_spec hp
  simp only [degree, Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons,
    elemReplace]; have hc : Δ₂.cusp = Δ₁.cusp := hp.1.symm; unfold Segment.len at hsle
  split_ifs with hle <;> simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton, Segment.degree, Segment.len, hc]
  · rw [← add_assoc, ← add_mul, ← add_mul,
      show (hp.2.1.choose).toNat + Δ₂.lenPred + 1 + (Δ₁.lenPred - (hp.2.1.choose).toNat + 1) =
        Δ₁.lenPred + 1 + (Δ₂.lenPred + 1) by omega]
  · rw [← add_assoc, ← add_mul,
      show (hp.2.1.choose).toNat + Δ₂.lenPred + 1 = Δ₁.lenPred + 1 + (Δ₂.lenPred + 1) by omega]

/-- Every elementary Zelevinsky operation strictly increases `sumLenSq`. -/
theorem sumLenSq_lt_of_elemOp {m' m : Multisegment C} (h : ElemOp m' m) :
    sumLenSq m < sumLenSq m' := by
  rcases h with ⟨Δ₁, Δ₂, rest, hp, rfl, rfl⟩; obtain ⟨hstart, hs1, hsle⟩ := shiftNat_spec hp
  have hstop := hp.2.2.2.2; unfold Segment.stop at hstop
  have hstopNat : Δ₁.lenPred < (hp.2.1.choose).toNat + Δ₂.lenPred := by
    exact_mod_cast (show (Δ₁.lenPred : ℝ) < ((hp.2.1.choose).toNat : ℝ) + (Δ₂.lenPred : ℝ) by
      linarith)
  simp only [sumLenSq, Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons,
    elemReplace]; split_ifs with hle
  · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton,
      Segment.len]; set s := (hp.2.1.choose).toNat; set a := Δ₁.lenPred; set b := Δ₂.lenPred
    have hdiff : (s + b + 1) ^ 2 + (a - s + 1) ^ 2 =
        (a + 1) ^ 2 + (b + 1) ^ 2 + 2 * s * (s + b - a) := by
      zify [hle, show a ≤ s + b by omega]; ring
    have : 0 < 2 * s * (s + b - a) := Nat.mul_pos (Nat.mul_pos (by omega) hs1) (by omega); omega
  · simp only [Multiset.map_singleton, Multiset.sum_singleton, Segment.len]
    unfold Segment.len at hsle; set s := (hp.2.1.choose).toNat
    set a := Δ₁.lenPred; set b := Δ₂.lenPred; rw [show s = a + 1 by omega]; nlinarith

/-- Reflexive-transitive segment-operation order. -/
@[expose] def ZelLe (m' m : Multisegment C) : Prop := Relation.ReflTransGen ElemOp m' m

/-- Strict transitive segment-operation order. -/
@[expose] def ZelLt (m' m : Multisegment C) : Prop := Relation.TransGen ElemOp m' m

theorem zelLe_refl (m : Multisegment C) : ZelLe m m := Relation.ReflTransGen.refl

theorem zelLe_of_zelLt {m' m : Multisegment C} (h : ZelLt m' m) : ZelLe m' m :=
  Relation.TransGen.to_reflTransGen h

theorem sumLenSq_lt_of_zelLt {m' m : Multisegment C} (h : ZelLt m' m) : sumLenSq m < sumLenSq m' :=
  h.trans_induction_on sumLenSq_lt_of_elemOp fun _ _ h1 h2 ↦ lt_trans h2 h1

theorem zelLe_antisymm {m₁ m₂ : Multisegment C} (h₁ : ZelLe m₁ m₂) (h₂ : ZelLe m₂ m₁) : m₁ = m₂ :=
  by_contra fun hne ↦ lt_irrefl (sumLenSq m₁) (sumLenSq_lt_of_zelLt (Relation.TransGen.trans
    ((Relation.reflTransGen_iff_eq_or_transGen.mp h₁).resolve_left (Ne.symm hne))
    ((Relation.reflTransGen_iff_eq_or_transGen.mp h₂).resolve_left hne)))

/-- The strict Zelevinsky order is well-founded via `totalLen ^ 2 - sumLenSq`. -/
theorem zelLt_wf : WellFounded (ZelLt (C := C)) :=
  Subrelation.wf (r := InvImage (· < ·) (fun m : Multisegment C ↦ (totalLen m) ^ 2 - sumLenSq m))
    (fun {m' m} h ↦ by
      change (totalLen m') ^ 2 - sumLenSq m' < (totalLen m) ^ 2 - sumLenSq m
      have hlen : totalLen m' = totalLen m :=
        h.trans_induction_on totalLen_eq_of_elemOp fun _ _ h1 h2 ↦ h1.trans h2
      have hsq := sumLenSq_lt_of_zelLt h; have hbd := sumLenSq_le_totalLen_sq m'
      rw [hlen] at hbd ⊢; omega)
    (measure (fun m : Multisegment C ↦ (totalLen m) ^ 2 - sumLenSq m)).wf

/-- Minimal elements of the Zelevinsky order are precisely pairwise-unlinked multisegments. -/
theorem no_zelLt_iff_pairwiseUnlinked (m : Multisegment C) :
    (∀ m', ¬ ZelLt m' m) ↔ PairwiseUnlinked m := by
  refine ⟨fun hmin Δ₁ Δ₂ rest heq hlink ↦ hlink.elim
    (fun h12 ↦ hmin _ (Relation.TransGen.single ⟨Δ₁, Δ₂, rest, h12, heq, rfl⟩))
    (fun h21 ↦ hmin _ (Relation.TransGen.single
      ⟨Δ₂, Δ₁, rest, h21, by rwa [Multiset.cons_swap] at heq, rfl⟩)), fun hunl m' hlt ↦ ?_⟩
  cases hlt with | single hop | tail _ hop =>
    rcases hop with ⟨Δ₁, Δ₂, rest, hp, heq, _⟩; exact hunl Δ₁ Δ₂ rest heq (Or.inl hp)
end Multisegment
/-- The Zelevinsky polynomial ring `ℤ[X_Δ]_{Δ ∈ Segment C}` of `GL_n(F)`. -/
abbrev ZelevinskyRing (C : Type u) := MvPolynomial (Segment C) ℤ

/-- Standard-module monomial `∏_{Δ ∈ m} X_Δ` in `ZelevinskyRing C`. -/
@[expose] noncomputable def stdMonomial {C : Type u} (m : Multisegment C) : ZelevinskyRing C := by
  classical exact MvPolynomial.monomial m.toFinsupp 1

@[simp] theorem stdMonomial_zero {C : Type u} : stdMonomial (0 : Multisegment C) = 1 := by
  classical simp [stdMonomial, MvPolynomial.monomial_zero']

theorem stdMonomial_add {C : Type u} (m₁ m₂ : Multisegment C) :
    stdMonomial (m₁ + m₂) = stdMonomial m₁ * stdMonomial m₂ := by
  classical simp [stdMonomial, MvPolynomial.monomial_mul_monomial]

@[simp] theorem stdMonomial_singleton {C : Type u} (Δ : Segment C) :
    stdMonomial ({Δ} : Multisegment C) = MvPolynomial.X Δ := by
  classical simp [stdMonomial, MvPolynomial.X, Multiset.toFinsupp_singleton]
section ZelRing
variable {C : Type u} {R : Type v} [CommRing R] (irr std : Multisegment C → R)
  (hirr_ind : LinearIndependent ℤ irr) (hirr_span : Submodule.span ℤ (Set.range irr) = ⊤)
  (hstd_zero : std 0 = 1) (hstd_add : ∀ m₁ m₂, std (m₁ + m₂) = std m₁ * std m₂)
  (htri : ∀ m, ∃ (S : Finset (Multisegment C)) (c : Multisegment C → ℤ),
    (∀ m' ∈ S, Multisegment.ZelLt m' m) ∧ std m = irr m + ∑ m' ∈ S, c m' • irr m')
/-- **Zelevinsky Polynomial Ring Theorem** (Zelevinsky 1980, Theorem 7.5). -/
@[expose] noncomputable def zelevinskyGrothendieckRingEquiv : ZelevinskyRing C ≃+* R :=
  RingEquiv.ofBijective (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun Δ ↦ std {Δ})) (by
    classical
    let φ : ZelevinskyRing C →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun Δ ↦ std {Δ})
    have hφ_mon : ∀ m : Multisegment C, φ (stdMonomial m) = std m := fun m ↦ by
      induction m using Multiset.induction_on with
      | empty => simp [hstd_zero]
      | cons Δ s ih =>
        rw [show Δ ::ₘ s = {Δ} + s by simp, stdMonomial_add, map_mul, hstd_add,
          stdMonomial_singleton, ih]; simp [φ]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]; intro p hp; by_contra hp0
      let M : Finset (Multisegment C) := p.support.image Multiset.toFinsupp.symm
      obtain ⟨m₀, hm₀M, hm₀Min⟩ := Finset.exists_min_image M Multisegment.sumLenSq
        ((MvPolynomial.support_nonempty.mpr hp0).image _)
      have hm₀Max : ∀ m ∈ M, ¬ Multisegment.ZelLt m₀ m := fun m hm hlt ↦
        not_lt_of_ge (hm₀Min m hm) (Multisegment.sumLenSq_lt_of_zelLt hlt)
      have hcoeff_ne : p.coeff m₀.toFinsupp ≠ 0 := by
        rcases Finset.mem_image.mp hm₀M with ⟨d, hd, hdm⟩
        rw [show m₀.toFinsupp = d by rw [← hdm]; exact Multiset.toFinsupp.apply_symm_apply d]
        exact MvPolynomial.mem_support_iff.mp hd
      have hφp : φ p = ∑ m ∈ M, (p.coeff m.toFinsupp) • std m := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum, Finset.sum_image (fun _ _ _ _ h ↦ Multiset.toFinsupp.symm.injective h)]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hdm : (Multiset.toFinsupp.symm d).toFinsupp = d :=
          Multiset.toFinsupp.apply_symm_apply d
        rw [show MvPolynomial.monomial d (p.coeff d) = MvPolynomial.C (p.coeff d) *
          stdMonomial (Multiset.toFinsupp.symm d) by
            rw [stdMonomial, hdm, MvPolynomial.C_mul_monomial, mul_one], map_mul, hφ_mon, hdm]
        simp [φ, zsmul_eq_mul]
      let B : Module.Basis (Multisegment C) ℤ R := Module.Basis.mk hirr_ind (by rw [hirr_span])
      have hB : ∀ m, B m = irr m := fun m ↦ Module.Basis.mk_apply hirr_ind _ m
      let ev : (Multisegment C →₀ ℤ) →+ ℤ := Finsupp.applyAddHom m₀
      have hrepr : ∀ m ∈ M, (B.repr (std m)) m₀ = if m = m₀ then 1 else 0 := fun m hmM ↦ by
        obtain ⟨S, c, hSlt, hstdEq⟩ := htri m
        rw [← Finsupp.applyAddHom_apply, hstdEq, map_add, map_add, map_sum, map_sum,
          Finset.sum_eq_zero fun m' hm' ↦ by
            have hne : m' ≠ m₀ := fun h ↦ hm₀Max m hmM (h ▸ hSlt m' hm')
            rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, ← hB,
              Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero],
          add_zero, Finsupp.applyAddHom_apply, ← hB, Module.Basis.repr_self, Finsupp.single_apply]
      have hzero : ev (B.repr (φ p)) = 0 := by rw [hp, map_zero, map_zero]
      rw [hφp, map_sum, map_sum] at hzero; refine hcoeff_ne (Eq.trans ?_ hzero)
      calc p.coeff m₀.toFinsupp = ∑ m ∈ M, if m = m₀ then p.coeff m.toFinsupp else 0 := by
            simp [hm₀M]
        _ = ∑ m ∈ M, ev (B.repr (p.coeff m.toFinsupp • std m)) := Finset.sum_congr rfl fun m hm ↦ by
            rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul, hrepr m hm]
            split_ifs <;> simp
    · have hirr_mem : ∀ m : Multisegment C, irr m ∈ φ.range := fun m ↦ by
        induction m using Multisegment.zelLt_wf.induction with
        | h m ih =>
          obtain ⟨S, c, hSlt, hstdEq⟩ := htri m
          simpa [eq_sub_of_add_eq hstdEq.symm] using Subring.sub_mem φ.range
            ⟨stdMonomial m, hφ_mon m⟩ (Subring.sum_mem φ.range fun m' hm' ↦ by
              obtain ⟨p, hp⟩ := ih m' (hSlt m' hm')
              exact ⟨(c m' : ZelevinskyRing C) * p, by rw [map_mul, map_intCast, hp]⟩)
      intro r
      have hr : r ∈ Submodule.span ℤ (Set.range irr) := by rw [hirr_span]; exact Submodule.mem_top
      induction hr using Submodule.span_induction with
      | mem _ h => exact h.elim fun m hm ↦ hm ▸ hirr_mem m
      | zero => exact φ.range.zero_mem
      | add _ _ _ _ hx hy => exact φ.range.add_mem hx hy
      | smul k _ _ hx => exact hx.elim fun p hp ↦ ⟨(k : ZelevinskyRing C) * p, by
          rw [map_mul, map_intCast, hp, zsmul_eq_mul]⟩)

@[simp] theorem zelevinskyGrothendieckRingEquiv_X (Δ : Segment C) :
    zelevinskyGrothendieckRingEquiv irr std hirr_ind hirr_span hstd_zero hstd_add htri
      (MvPolynomial.X Δ) = std {Δ} := by simp [zelevinskyGrothendieckRingEquiv]

@[simp] theorem zelevinskyGrothendieckRingEquiv_stdMonomial (m : Multisegment C) :
    zelevinskyGrothendieckRingEquiv irr std hirr_ind hirr_span hstd_zero hstd_add htri
      (stdMonomial m) = std m := by
  induction m using Multiset.induction_on with
  | empty => simp [hstd_zero]
  | cons Δ s ih =>
    rw [show Δ ::ₘ s = {Δ} + s by simp, stdMonomial_add, map_mul, hstd_add,
      stdMonomial_singleton, zelevinskyGrothendieckRingEquiv_X, ih]
end ZelRing
/-- On a pairwise-unlinked multisegment, Zelevinsky unitriangularity forces `std m = irr m`. -/
theorem std_eq_irr_of_pairwiseUnlinked {C : Type u} {R : Type v} [AddCommGroup R]
    {irr std : Multisegment C → R} {m : Multisegment C} (hunl : Multisegment.PairwiseUnlinked m)
    (htri : ∃ (S : Finset (Multisegment C)) (c : Multisegment C → ℤ),
      (∀ m' ∈ S, Multisegment.ZelLt m' m) ∧ std m = irr m + ∑ m' ∈ S, c m' • irr m') :
    std m = irr m := by
  rcases htri with ⟨S, c, hSlt, hEq⟩
  have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun m' hm' ↦
    (Multisegment.no_zelLt_iff_pairwiseUnlinked m).mpr hunl m' (hSlt m' hm')
  simp [hEq, hS]
end ZelevinskySegments

/-! ### Section 2: Smooth Finite-Length Modules, Exact Jacquet Functors, and Unique Cosocle -/
section SmoothCosocle
open Representation
section QuotientAndDual
variable {k G V W : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
/-- Quotient projection as an intertwining map. -/
@[expose] def quotientMkIntertwining (ρ : Representation k G V) (M : Subrepresentation ρ) :
    IntertwiningMap ρ M.quotient := ⟨M.toSubmodule.mkQ, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩

private noncomputable def equivQuotientKerOfSurjective {ρ : Representation k G V}
    {σ : Representation k G W} (f : IntertwiningMap ρ σ) (hf : Function.Surjective f) :
    f.ker.quotient.Equiv σ :=
  (⟨Submodule.liftQ f.ker.toSubmodule f.toLinearMap (by rw [IntertwiningMap.ker_toSubmodule]),
    fun x ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q
      (IntertwiningMap.isIntertwining ρ σ f x)⟩ : IntertwiningMap f.ker.quotient σ).ofBijective
    ⟨fun q₁ q₂ ↦ Submodule.Quotient.induction_on _ q₁ fun _ ↦
        Submodule.Quotient.induction_on _ q₂ fun _ h ↦ by
      rw [Submodule.Quotient.eq, IntertwiningMap.ker_toSubmodule, LinearMap.mem_ker, map_sub,
        sub_eq_zero]; exact h,
     fun w ↦ let ⟨v, hv⟩ := hf w; ⟨Submodule.Quotient.mk v, hv⟩⟩

theorem isIrreducible_quotient_iff_isCoatom {k' : Type*} [Field k'] [Module k' V]
    (ρ : Representation k' G V) (M : Subrepresentation ρ) :
    M.quotient.IsIrreducible ↔ IsCoatom M := by
  let qM := IntertwiningMap.equivLinearMapAsModule ρ M.quotient (quotientMkIntertwining ρ M)
  have e : (ρ.asModule ⧸ M.asSubmodule) ≃ₗ[k'[G]] M.quotient.asModule :=
    (Submodule.quotEquivOfEq _ _ (by ext x; exact (Submodule.Quotient.mk_eq_zero _).symm)).trans
      (LinearMap.quotKerEquivOfSurjective qM (Submodule.mkQ_surjective M.toSubmodule))
  rw [Representation.irreducible_iff_isSimpleModule_asModule, ← e.isSimpleModule_iff,
    isSimpleModule_iff_isCoatom]
  exact (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).isCoatom_iff M

theorem isSmooth_quotient [TopologicalSpace G] {ρ : Representation k G V}
    (hρ : ρ.IsSmooth) (M : Subrepresentation ρ) : M.quotient.IsSmooth :=
  hρ.of_surjective (quotientMkIntertwining ρ M) (Submodule.mkQ_surjective M.toSubmodule)

theorem isAdmissible_quotient {k' : Type*} [Field k'] [CharZero k'] [Module k' V]
    [TopologicalSpace G] [IsTopologicalGroup G] {ρ : Representation k' G V}
    (hρ : ρ.IsAdmissible) (M : Subrepresentation ρ) : M.quotient.IsAdmissible :=
  ((Representation.isAdmissible_iff_of_shortExact hρ.isSmooth M.subtype
    (quotientMkIntertwining ρ M) M.subtype_injective (Submodule.mkQ_surjective M.toSubmodule)
    fun v ↦ by
      rw [Set.mem_range]; simp only [Subrepresentation.coe_subtype]
      exact (Submodule.Quotient.mk_eq_zero M.toSubmodule).trans
        ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩).mp hρ).2

theorem prod_quotientMk_surjective_of_isCoatom_ne (ρ : Representation k G V)
    {M₁ M₂ : Subrepresentation ρ} (hM₁ : IsCoatom M₁) (hM₂ : IsCoatom M₂) (hne : M₁ ≠ M₂) :
    Function.Surjective
      (IntertwiningMap.prod (quotientMkIntertwining ρ M₁) (quotientMkIntertwining ρ M₂)) := by
  have hsup : M₁ ⊔ M₂ = ⊤ := hM₁.2 (M₁ ⊔ M₂) (lt_of_le_of_ne le_sup_left fun h ↦
    hM₁.1 (hM₂.2 M₁ (lt_of_le_of_ne (h ▸ le_sup_right) hne.symm)))
  intro ⟨q₁, q₂⟩
  obtain ⟨v₁, rfl⟩ := Submodule.mkQ_surjective M₁.toSubmodule q₁
  obtain ⟨v₂, rfl⟩ := Submodule.mkQ_surjective M₂.toSubmodule q₂
  rcases Submodule.mem_sup.mp (show v₁ - v₂ ∈ M₁.toSubmodule ⊔ M₂.toSubmodule by
    rw [← Subrepresentation.toSubmodule_sup, hsup]; exact Submodule.mem_top) with
    ⟨m₁, hm₁, m₂, hm₂, hdiff⟩
  exact ⟨v₁ - m₁, Prod.ext
    ((Submodule.Quotient.eq _).mpr <| by rw [show v₁ - m₁ - v₁ = -m₁ by abel]; exact neg_mem hm₁)
    ((Submodule.Quotient.eq _).mpr <| by
      rw [show v₁ - m₁ - v₂ = (v₁ - v₂) - m₁ by abel, ← hdiff, add_sub_cancel_left]; exact hm₂)⟩
end QuotientAndDual
section JordanHolderMultiplicity
section ModuleJH
variable {R M M₁ M₂ M₃ T : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommGroup T] [Module R T]
private abbrev modFactor (A B : Submodule R M) := B ⧸ Submodule.comap B.subtype A

private theorem nonempty_linearEquiv_of_jhIso {p q : Submodule R M × Submodule R M}
    (h : JordanHolderLattice.Iso p q) : Nonempty (modFactor p.1 p.2 ≃ₗ[R] modFactor q.1 q.2) := by
  induction h with
  | rel x y hrel =>
    rcases x with ⟨a, _⟩; rcases y with ⟨_, d⟩; rcases hrel with ⟨_, rfl, rfl⟩
    exact ⟨((Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq (a ⊔ d) (d ⊔ a) (sup_comm a d))
      (by ext ⟨_, _⟩; simp [Submodule.mem_comap])).trans
      (LinearMap.quotientInfEquivSupQuotient d a).symm).trans
      (Submodule.quotEquivOfEq _ _ (by rw [Submodule.comap_inf, inf_comm]))⟩
  | refl _ => exact ⟨LinearEquiv.refl R _⟩
  | symm _ _ _ ih => exact ih.map LinearEquiv.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ⟨ih1.some.trans ih2.some⟩

private noncomputable def seriesCount (s : CompositionSeries (Submodule R M)) : ℕ := by
  classical exact ∑ i : Fin s.length,
    if Nonempty (modFactor (s i.castSucc) (s i.succ) ≃ₗ[R] T) then 1 else 0

private theorem seriesCount_eq_of_head_last (s₁ s₂ : CompositionSeries (Submodule R M))
    (hb : s₁.head = s₂.head) (ht : s₁.last = s₂.last) :
    seriesCount (T := T) s₁ = seriesCount (T := T) s₂ := by
  classical
  obtain ⟨e, he⟩ := CompositionSeries.jordan_holder s₁ s₂ hb ht
  exact Fintype.sum_equiv e _ _ fun i ↦ if_congr
    ⟨fun ⟨iso⟩ ↦ ⟨(nonempty_linearEquiv_of_jhIso (he i)).some.symm.trans iso⟩,
     fun ⟨iso⟩ ↦ ⟨(nonempty_linearEquiv_of_jhIso (he i)).some.trans iso⟩⟩ rfl rfl

private noncomputable def modJhMult : ℕ := by
  classical exact if h : IsFiniteLength R M then
    seriesCount (T := T) (isFiniteLength_iff_exists_compositionSeries.mp h).choose else 0

private theorem modJhMult_eq_seriesCount (s : CompositionSeries (Submodule R M))
    (hb : s.head = ⊥) (ht : s.last = ⊤) :
    modJhMult (R := R) (M := M) (T := T) = seriesCount (T := T) s := by
  classical have hfl : IsFiniteLength R M := isFiniteLength_of_exists_compositionSeries ⟨s, hb, ht⟩
  have hspec := (isFiniteLength_iff_exists_compositionSeries.mp hfl).choose_spec
  unfold modJhMult; split_ifs
  exact seriesCount_eq_of_head_last _ s (hspec.1.trans hb.symm) (hspec.2.trans ht.symm)

private theorem covBy_map_of_injective {f : M₁ →ₗ[R] M₂} (hf : Function.Injective f)
    {A B : Submodule R M₁} (h : A ⋖ B) : A.map f ⋖ B.map f := by
  refine ⟨Submodule.map_strictMono_of_injective hf h.lt, fun C hAC hCB ↦ ?_⟩
  have hle : C ≤ LinearMap.range f := hCB.le.trans LinearMap.map_le_range
  exact h.2 (lt_of_le_of_ne (fun x hx ↦ hAC.le ⟨x, hx, rfl⟩)
      fun hEq ↦ hAC.ne (by rw [hEq, Submodule.map_comap_eq_of_le hle]))
    (lt_of_le_of_ne (fun x hx ↦ by obtain ⟨y, hy, hyx⟩ := hCB.le hx; exact hf hyx ▸ hy)
      fun hEq ↦ hCB.ne (by rw [← hEq, Submodule.map_comap_eq_of_le hle]))

private theorem covBy_comap_of_surjective {g : M₂ →ₗ[R] M₃} (hg : Function.Surjective g)
    {A B : Submodule R M₃} (h : A ⋖ B) : A.comap g ⋖ B.comap g := by
  have htop : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hg
  refine ⟨lt_of_le_of_ne (Submodule.comap_mono h.le) fun hEq ↦ h.ne ?_, fun C hAC hCB ↦ ?_⟩
  · have := congrArg (Submodule.map g) hEq
    rwa [Submodule.map_comap_eq_self (htop ▸ le_top),
      Submodule.map_comap_eq_self (htop ▸ le_top)] at this
  · have hker : LinearMap.ker g ≤ C := (LinearMap.ker_le_comap g).trans hAC.le
    exact h.2 (lt_of_le_of_ne (fun y hy ↦ by obtain ⟨x, rfl⟩ := hg y; exact ⟨x, hAC.le hy, rfl⟩)
        fun hEq ↦ hAC.ne (by rw [hEq, Submodule.comap_map_eq_self hker]))
      (lt_of_le_of_ne (Submodule.map_le_iff_le_comap.mpr hCB.le)
        fun hEq ↦ hCB.ne (by rw [← hEq, Submodule.comap_map_eq_self hker]))

private noncomputable def modFactorEquivMap {f : M₁ →ₗ[R] M₂} (hf : Function.Injective f)
    (A B : Submodule R M₁) : modFactor A B ≃ₗ[R] modFactor (A.map f) (B.map f) := by
  let eB : B ≃ₗ[R] B.map f :=
    LinearEquiv.ofBijective (f.restrict (q := B.map f) fun x hx ↦ ⟨x, hx, rfl⟩)
      ⟨fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)),
       fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  refine Submodule.Quotient.equiv _ _ eB ?_; ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  exact ⟨fun ⟨⟨x, _⟩, hxA, hxy⟩ ↦ ⟨x, hxA, congrArg Subtype.val hxy⟩, fun ⟨x, hxA, hxy⟩ ↦ by
    obtain ⟨_, hx'B, hx'eq⟩ := hy
    exact ⟨⟨x, hf (hx'eq.trans hxy.symm) ▸ hx'B⟩, hxA, Subtype.ext hxy⟩⟩

private noncomputable def modFactorEquivComap {g : M₂ →ₗ[R] M₃} (hg : Function.Surjective g)
    (A B : Submodule R M₃) : modFactor (A.comap g) (B.comap g) ≃ₗ[R] modFactor A B :=
  LinearEquiv.ofBijective (Submodule.liftQ _ ((Submodule.comap B.subtype A).mkQ.comp
    (g.restrict (q := B) fun _ hx ↦ hx)) fun _ hA ↦ (Submodule.Quotient.mk_eq_zero _).mpr hA)
    ⟨fun u₁ u₂ ↦ Submodule.Quotient.induction_on _ u₁ fun _ ↦
      Submodule.Quotient.induction_on _ u₂ fun _ h ↦ (Submodule.Quotient.eq _).mpr
        (by simpa [Submodule.mem_comap] using (Submodule.Quotient.eq _).mp h),
     fun v ↦ Submodule.Quotient.induction_on _ v fun y ↦ let ⟨x, hx⟩ := hg y.1
      ⟨Submodule.Quotient.mk ⟨x, show g x ∈ B by rw [hx]; exact y.2⟩,
        congrArg Submodule.Quotient.mk (Subtype.ext hx)⟩⟩

private theorem modJhMult_shortExact {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h₁ : IsFiniteLength R M₁) (h₃ : IsFiniteLength R M₃) :
    IsFiniteLength R M₂ ∧ modJhMult (R := R) (M := M₂) (T := T) =
      modJhMult (R := R) (M := M₁) (T := T) + modJhMult (R := R) (M := M₃) (T := T) := by
  classical
  obtain ⟨s₁, hs₁b, hs₁t⟩ := isFiniteLength_iff_exists_compositionSeries.mp h₁
  obtain ⟨s₃, hs₃b, hs₃t⟩ := isFiniteLength_iff_exists_compositionSeries.mp h₃
  let s₁' : CompositionSeries (Submodule R M₂) :=
    ⟨s₁.length, fun i ↦ (s₁ i).map f, fun i ↦ covBy_map_of_injective hf (s₁.step i)⟩
  let s₃' : CompositionSeries (Submodule R M₂) :=
    ⟨s₃.length, fun i ↦ (s₃ i).comap g, fun i ↦ covBy_comap_of_surjective hg (s₃.step i)⟩
  have hconn : s₁'.last = s₃'.head := by
    change (s₁.last).map f = (s₃.head).comap g
    rw [hs₁t, hs₃b, Submodule.map_top, Submodule.comap_bot]; exact (LinearMap.exact_iff.mp hfg).symm
  have hs₂b : (s₁'.smash s₃' hconn).head = ⊥ := by
    rw [RelSeries.head_smash]; change (s₁.head).map f = ⊥; rw [hs₁b, Submodule.map_bot]
  have hs₂t : (s₁'.smash s₃' hconn).last = ⊤ := by
    rw [RelSeries.last_smash]; change (s₃.last).comap g = ⊤; rw [hs₃t, Submodule.comap_top]
  refine ⟨isFiniteLength_of_exists_compositionSeries ⟨s₁'.smash s₃' hconn, hs₂b, hs₂t⟩, ?_⟩
  rw [modJhMult_eq_seriesCount (s₁'.smash s₃' hconn) hs₂b hs₂t,
    modJhMult_eq_seriesCount s₁ hs₁b hs₁t, modJhMult_eq_seriesCount s₃ hs₃b hs₃t]
  unfold seriesCount
  change (∑ i : Fin (s₁'.length + s₃'.length), if Nonempty
    (modFactor ((s₁'.smash s₃' hconn) i.castSucc) ((s₁'.smash s₃' hconn) i.succ) ≃ₗ[R] T)
    then 1 else 0) = _
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [RelSeries.smash_castAdd hconn i, RelSeries.smash_succ_castAdd hconn i]
    exact if_congr ⟨fun ⟨iso⟩ ↦ ⟨(modFactorEquivMap hf _ _).trans iso⟩,
      fun ⟨iso⟩ ↦ ⟨(modFactorEquivMap hf _ _).symm.trans iso⟩⟩ rfl rfl
  · rw [RelSeries.smash_natAdd hconn j, RelSeries.smash_succ_natAdd hconn j]
    exact if_congr ⟨fun ⟨iso⟩ ↦ ⟨(modFactorEquivComap hg _ _).symm.trans iso⟩,
      fun ⟨iso⟩ ↦ ⟨(modFactorEquivComap hg _ _).trans iso⟩⟩ rfl rfl

private theorem modJhMult_congr (eM : M₁ ≃ₗ[R] M₂) (eT : M₃ ≃ₗ[R] T) :
    modJhMult (R := R) (M := M₁) (T := M₃) = modJhMult (R := R) (M := M₂) (T := T) := by
  classical
  by_cases h₁ : IsFiniteLength R M₁
  · obtain ⟨s₁, hs₁b, hs₁t⟩ := isFiniteLength_iff_exists_compositionSeries.mp h₁
    let s₂ : CompositionSeries (Submodule R M₂) := ⟨s₁.length, fun i ↦ (s₁ i).map eM.toLinearMap,
      fun i ↦ covBy_map_of_injective eM.injective (s₁.step i)⟩
    have hs₂b : s₂.head = ⊥ := by change (s₁.head).map _ = ⊥; rw [hs₁b, Submodule.map_bot]
    have hs₂t : s₂.last = ⊤ := by
      change (s₁.last).map _ = ⊤
      rw [hs₁t, Submodule.map_top, LinearMap.range_eq_top.mpr eM.surjective]
    rw [modJhMult_eq_seriesCount s₁ hs₁b hs₁t, modJhMult_eq_seriesCount s₂ hs₂b hs₂t]
    exact Finset.sum_congr rfl fun i _ ↦ if_congr
      ⟨fun ⟨iso⟩ ↦ ⟨(modFactorEquivMap eM.injective _ _).symm.trans (iso.trans eT)⟩,
       fun ⟨iso⟩ ↦ ⟨(modFactorEquivMap eM.injective _ _).trans (iso.trans eT.symm)⟩⟩ rfl rfl
  · have h₂ : ¬ IsFiniteLength R M₂ :=
      fun h ↦ h₁ (h.of_surjective (f := eM.symm.toLinearMap) eM.symm.surjective)
    simp [modJhMult, h₁, h₂]

private theorem modJhMult_of_isSimple [IsSimpleModule R M] :
    (Nonempty (M ≃ₗ[R] T) → modJhMult (R := R) (M := M) (T := T) = 1) ∧
      (IsEmpty (M ≃ₗ[R] T) → modJhMult (R := R) (M := M) (T := T) = 0) := by
  classical
  let s : CompositionSeries (Submodule R M) := ⟨1, fun i ↦ if i.1 = 0 then ⊥ else ⊤,
    fun i ↦ by have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact bot_covBy_top⟩
  have heq : modJhMult (R := R) (M := M) (T := T) =
      if Nonempty (modFactor (s (0 : Fin 1).castSucc) (s (0 : Fin 1).succ) ≃ₗ[R] T)
      then 1 else 0 := by
    rw [modJhMult_eq_seriesCount s rfl rfl]; unfold seriesCount; exact Fin.sum_univ_one _
  have e : modFactor (s (0 : Fin 1).castSucc) (s (0 : Fin 1).succ) ≃ₗ[R] M :=
    (Submodule.quotEquivOfEqBot _ (by
      change Submodule.comap (⊤ : Submodule R M).subtype ⊥ = ⊥
      rw [Submodule.comap_bot, Submodule.ker_subtype])).trans Submodule.topEquiv
  exact ⟨fun ⟨iso⟩ ↦ by rw [heq]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨e.trans iso⟩ h,
    fun hne ↦ by
      rw [heq]; exact ite_eq_right_iff.mpr fun ⟨iso⟩ ↦ (hne.false (e.symm.trans iso)).elim⟩
end ModuleJH
section RepJH
variable {k G V₁ V₂ V₃ V W : Type*} [CommRing k] [Monoid G]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  [AddCommGroup V₃] [Module k V₃] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
/-- Jordan–Hölder multiplicity of `τ` inside a finite-length representation `ρ`. -/
noncomputable def jhMult (ρ : Representation k G V) (τ : Representation k G W) : ℕ :=
  modJhMult (R := k[G]) (M := ρ.asModule) (T := τ.asModule)

theorem jhMult_congr {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {τ₁ : Representation k G V} {τ₂ : Representation k G W}
    (eρ : ρ₁.Equiv ρ₂) (eτ : τ₁.Equiv τ₂) : jhMult ρ₁ τ₁ = jhMult ρ₂ τ₂ :=
  modJhMult_congr (TauCeti.Representation.asModuleLinearEquivOfEquiv eρ)
    (TauCeti.Representation.asModuleLinearEquivOfEquiv eτ)

theorem jhMult_of_subsingleton [Subsingleton V] (ρ : Representation k G V)
    (τ : Representation k G W) : jhMult ρ τ = 0 := by
  have hsub : Subsingleton ρ.asModule := ρ.asModuleEquiv.injective.subsingleton
  let s : CompositionSeries (Submodule k[G] ρ.asModule) := ⟨0, fun _ ↦ ⊥, fun i ↦ i.elim0⟩
  have hbt : (⊥ : Submodule k[G] ρ.asModule) = ⊤ :=
    Submodule.eq_top_iff'.mpr fun x ↦ Subsingleton.elim x 0 ▸ Submodule.zero_mem _
  rw [jhMult, modJhMult_eq_seriesCount s rfl hbt]; unfold seriesCount; simp

theorem jhMult_shortExact {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {ρ₃ : Representation k G V₃} (f : IntertwiningMap ρ₁ ρ₂) (g : IntertwiningMap ρ₂ ρ₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h₁ : IsFiniteLength k[G] ρ₁.asModule) (h₃ : IsFiniteLength k[G] ρ₃.asModule)
    (τ : Representation k G W) :
    IsFiniteLength k[G] ρ₂.asModule ∧ jhMult ρ₂ τ = jhMult ρ₁ τ + jhMult ρ₃ τ :=
  modJhMult_shortExact (R := k[G]) (T := τ.asModule)
    (f := IntertwiningMap.equivLinearMapAsModule ρ₁ ρ₂ f)
    (g := IntertwiningMap.equivLinearMapAsModule ρ₂ ρ₃ g) hf hg hfg h₁ h₃

theorem jhMult_le_of_surjective {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (g : IntertwiningMap ρ₁ ρ₂) (hg : Function.Surjective g)
    (h₁ : IsFiniteLength k[G] ρ₁.asModule) (τ : Representation k G W) :
    IsFiniteLength k[G] ρ₂.asModule ∧ jhMult ρ₂ τ ≤ jhMult ρ₁ τ := by
  let gM := IntertwiningMap.equivLinearMapAsModule ρ₁ ρ₂ g
  have h₂ : IsFiniteLength k[G] ρ₂.asModule := h₁.of_surjective (f := gM) hg
  have hshort := modJhMult_shortExact (R := k[G]) (T := τ.asModule)
    (f := (LinearMap.ker gM).subtype) (g := gM) Subtype.coe_injective hg
    (fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩)
    (h₁.of_injective (f := (LinearMap.ker gM).subtype) Subtype.coe_injective) h₂
  refine ⟨h₂, ?_⟩; unfold jhMult; omega

theorem jhMult_prod (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (h₁ : IsFiniteLength k[G] ρ₁.asModule) (h₂ : IsFiniteLength k[G] ρ₂.asModule)
    (τ : Representation k G W) :
    IsFiniteLength k[G] (ρ₁.prod ρ₂).asModule ∧
      jhMult (ρ₁.prod ρ₂) τ = jhMult ρ₁ τ + jhMult ρ₂ τ :=
  jhMult_shortExact (ρ₁ := ρ₁) (ρ₂ := ρ₁.prod ρ₂) (ρ₃ := ρ₂)
    ⟨LinearMap.inl k V₁ V₂, fun g ↦ LinearMap.ext fun _ ↦ Prod.ext rfl (map_zero (ρ₂ g)).symm⟩
    ⟨LinearMap.snd k V₁ V₂, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
    (fun _ _ h ↦ congrArg Prod.fst h) (fun y ↦ ⟨(0, y), rfl⟩)
    (fun ⟨x, _⟩ ↦ ⟨fun hy ↦ ⟨x, Prod.ext rfl hy.symm⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.snd h).symm⟩)
    h₁ h₂ τ

theorem jhMult_self_of_isIrreducible {k' : Type*} [Field k'] [Module k' W]
    (τ : Representation k' G W) [τ.IsIrreducible] : jhMult τ τ = 1 :=
  have : IsSimpleModule k'[G] τ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule τ).mp inferInstance
  (modJhMult_of_isSimple (R := k'[G]) (M := τ.asModule) (T := τ.asModule)).1 ⟨LinearEquiv.refl _ _⟩

theorem jhMult_eq_zero_of_not_equiv {k' : Type*} [Field k'] [Module k' V] [Module k' W]
    {ρ : Representation k' G V} {τ : Representation k' G W} [ρ.IsIrreducible]
    (hne : IsEmpty (ρ.Equiv τ)) : jhMult ρ τ = 0 :=
  have : IsSimpleModule k'[G] ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
  (modJhMult_of_isSimple (R := k'[G]) (M := ρ.asModule) (T := τ.asModule)).2
    ⟨fun e ↦ hne.false (TauCeti.Representation.equivOfAsModuleLinearEquiv e)⟩

theorem one_le_jhMult_of_nonzero_to_isIrreducible {k' : Type*} [Field k'] [Module k' V]
    [Module k' W] {ρ : Representation k' G V} {τ : Representation k' G W} [τ.IsIrreducible]
    (hfl : IsFiniteLength k'[G] ρ.asModule) (f : IntertwiningMap ρ τ) (hf : f ≠ 0) :
    1 ≤ jhMult ρ τ := by
  have hle := (jhMult_le_of_surjective f
    ((Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hf) hfl τ).2
  rwa [jhMult_self_of_isIrreducible τ] at hle
end RepJH
end JordanHolderMultiplicity
section JacquetAndCosocle
/-- Ind-compact-open condition: every element lies in a compact open subgroup and these form a
directed family. -/
@[expose] def IsIndCompactOpen {G : Type*} [Group G] [TopologicalSpace G] (N : Subgroup G) : Prop :=
  (∀ n : N, ∃ K : OpenSubgroup N, IsCompact (K : Set N) ∧ n ∈ K) ∧
    (∀ K₁ K₂ : OpenSubgroup N, IsCompact (K₁ : Set N) → IsCompact (K₂ : Set N) →
      ∃ K₃ : OpenSubgroup N, IsCompact (K₃ : Set N) ∧ K₁ ≤ K₃ ∧ K₂ ≤ K₃)

theorem isIndCompactOpen_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    (N : Subgroup G) (hN : IsCompact (N : Set G)) : IsIndCompactOpen N := by
  have htop : IsCompact ((⊤ : OpenSubgroup N) : Set N) := by
    have : CompactSpace N := isCompact_iff_compactSpace.mp hN; exact isCompact_univ
  exact ⟨fun _ ↦ ⟨⊤, htop, trivial⟩, fun _ _ _ _ ↦ ⟨⊤, htop, le_top, le_top⟩⟩
section JacquetBasic
variable {k G V W : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (M N : Subgroup G) (hMN : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N) (δ : M →* kˣ)
/-- Normalized Jacquet coinvariant representation `r_{M, N, δ}(ρ)` on `V_N`. -/
@[expose] noncomputable def jacquetCoinvRep (ρ : Representation k G V) :
    Representation k M (Coinvariants (ρ.comp N.subtype)) where
  toFun m :=
    (((δ m)⁻¹ : kˣ) : k) • Coinvariants.lift (ρ.comp N.subtype)
      (Coinvariants.mk (ρ.comp N.subtype) ∘ₗ ρ m.1) fun n ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
        have hconj : m.1 * n.1 * m.1⁻¹ ∈ N := hMN m.1 m.2 n.1 n.2
        have heq : ρ m.1 (ρ n.1 v) = (ρ.comp N.subtype) ⟨m.1 * n.1 * m.1⁻¹, hconj⟩ (ρ m.1 v) := by
          simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
          rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]; congr 1; group
        rw [heq, Coinvariants.mk_self_apply]
  map_one' := Coinvariants.hom_ext <| LinearMap.ext fun v ↦ by simp
  map_mul' m₁ m₂ := Coinvariants.hom_ext <| LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Coinvariants.lift_mk,
      Subgroup.coe_mul, map_mul, mul_inv, Units.val_mul, mul_apply_eq_comp, map_smul, mul_smul]
    rw [smul_comm]

@[simp] theorem jacquetCoinvRep_apply_mk (ρ : Representation k G V) (m : M) (v : V) :
    jacquetCoinvRep M N hMN δ ρ m (Coinvariants.mk (ρ.comp N.subtype) v) =
      (((δ m)⁻¹ : kˣ) : k) • Coinvariants.mk (ρ.comp N.subtype) (ρ m.1 v) := by
  simp [jacquetCoinvRep]

/-- Functorial action of `jacquetCoinvRep` on intertwining maps. -/
@[expose] noncomputable def jacquetCoinvMap {ρ₁ : Representation k G V} {ρ₂ : Representation k G W}
    (f : IntertwiningMap ρ₁ ρ₂) :
    IntertwiningMap (jacquetCoinvRep M N hMN δ ρ₁) (jacquetCoinvRep M N hMN δ ρ₂) where
  toLinearMap := Coinvariants.map (ρ₁.comp N.subtype) (ρ₂.comp N.subtype) (f.res N.subtype)
  isIntertwining' m := Coinvariants.hom_ext <| LinearMap.ext fun v ↦ by
    simp only [jacquetCoinvRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
      LinearMap.smul_apply, Coinvariants.lift_mk, Coinvariants.map_mk, map_smul,
      IntertwiningMap.coe_res, IntertwiningMap.isIntertwining]

@[simp] theorem jacquetCoinvMap_apply_mk {ρ₁ : Representation k G V} {ρ₂ : Representation k G W}
    (f : IntertwiningMap ρ₁ ρ₂) (v : V) :
    jacquetCoinvMap M N hMN δ f (Coinvariants.mk (ρ₁.comp N.subtype) v) =
      Coinvariants.mk (ρ₂.comp N.subtype) (f v) := by simp [jacquetCoinvMap]

theorem jacquetCoinvMap_surjective {ρ₁ : Representation k G V} {ρ₂ : Representation k G W}
    (f : IntertwiningMap ρ₁ ρ₂) (hf : Function.Surjective f) :
    Function.Surjective (jacquetCoinvMap M N hMN δ f) := fun q ↦
  q.induction_on fun w ↦ let ⟨v, hv⟩ := hf w; ⟨Coinvariants.mk _ v, by simp [hv]⟩

/-- Normalized Jacquet coinvariants commute canonically with binary products. -/
@[expose] noncomputable def jacquetCoinvProdEquiv (ρ₁ : Representation k G V)
    (ρ₂ : Representation k G W) :
    (jacquetCoinvRep M N hMN δ (ρ₁.prod ρ₂)).Equiv
      ((jacquetCoinvRep M N hMN δ ρ₁).prod (jacquetCoinvRep M N hMN δ ρ₂)) :=
  let p₁ : IntertwiningMap _ ρ₁ := ⟨LinearMap.fst k V W, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  let p₂ : IntertwiningMap _ ρ₂ := ⟨LinearMap.snd k V W, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  let i₁ : IntertwiningMap ρ₁ (ρ₁.prod ρ₂) :=
    ⟨LinearMap.inl k V W, fun g ↦ LinearMap.ext fun _ ↦ Prod.ext rfl (map_zero (ρ₂ g)).symm⟩
  let i₂ : IntertwiningMap ρ₂ (ρ₁.prod ρ₂) :=
    ⟨LinearMap.inr k V W, fun g ↦ LinearMap.ext fun _ ↦ Prod.ext (map_zero (ρ₁ g)).symm rfl⟩
  let fwd := IntertwiningMap.prod (jacquetCoinvMap M N hMN δ p₁) (jacquetCoinvMap M N hMN δ p₂)
  let bwd := LinearMap.coprod (jacquetCoinvMap M N hMN δ i₁).toLinearMap
    (jacquetCoinvMap M N hMN δ i₂).toLinearMap
  Representation.Equiv.mk (LinearEquiv.ofLinearMap fwd.toLinearMap bwd
    (LinearMap.ext fun ⟨q₁, q₂⟩ ↦ q₁.induction_on fun v ↦ q₂.induction_on fun w ↦ by
      have hb : bwd (Coinvariants.mk _ v, Coinvariants.mk _ w) = Coinvariants.mk _ (v, w) := by
        simp only [bwd, LinearMap.coprod_apply, IntertwiningMap.coe_toLinearMap,
          jacquetCoinvMap_apply_mk, ← map_add]
        exact congrArg _ (Prod.ext (add_zero v) (zero_add w))
      change fwd (bwd (Coinvariants.mk _ v, Coinvariants.mk _ w)) = _; rw [hb]
      exact Prod.ext (jacquetCoinvMap_apply_mk M N hMN δ p₁ (v, w))
        (jacquetCoinvMap_apply_mk M N hMN δ p₂ (v, w)))
    (Coinvariants.hom_ext <| LinearMap.ext fun x ↦ by
      change jacquetCoinvMap M N hMN δ i₁ (jacquetCoinvMap M N hMN δ p₁ (Coinvariants.mk _ x)) +
          jacquetCoinvMap M N hMN δ i₂ (jacquetCoinvMap M N hMN δ p₂ (Coinvariants.mk _ x)) = _
      simp only [jacquetCoinvMap_apply_mk, ← map_add]
      exact congrArg _ (Prod.ext (add_zero x.1) (zero_add x.2)))) fwd.isIntertwining'

@[simp] theorem jacquetCoinvProdEquiv_apply_mk (ρ₁ : Representation k G V)
    (ρ₂ : Representation k G W) (x : V × W) :
    jacquetCoinvProdEquiv M N hMN δ ρ₁ ρ₂ (Coinvariants.mk ((ρ₁.prod ρ₂).comp N.subtype) x) =
      (Coinvariants.mk (ρ₁.comp N.subtype) x.1, Coinvariants.mk (ρ₂.comp N.subtype) x.2) :=
  Prod.ext (jacquetCoinvMap_apply_mk M N hMN δ _ x) (jacquetCoinvMap_apply_mk M N hMN δ _ x)
end JacquetBasic
private theorem exists_compact_open_smoothAverage_eq_zero {k G V : Type*} [Field k] [CharZero k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module k V]
    {N : Subgroup G} (hN : IsIndCompactOpen N) {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    {v : V} (hv : v ∈ Coinvariants.ker (ρ.comp N.subtype)) :
    ∃ (K : OpenSubgroup N) (hK : IsCompact (K : Set N)),
      Representation.smoothAverage (ρ.comp N.subtype) (hρ.comp_subtype N) K hK v = 0 := by
  obtain ⟨K, hK, hKmem⟩ : ∃ K : OpenSubgroup N, IsCompact (K : Set N) ∧
      v ∈ Coinvariants.ker ((ρ.comp N.subtype).comp K.toSubgroup.subtype) :=
    Submodule.span_induction (fun _ ⟨⟨n, w⟩, h⟩ ↦ let ⟨K, hK, hnK⟩ := hN.1 n
      ⟨K, hK, h ▸ Coinvariants.sub_mem_ker (ρ := (ρ.comp N.subtype).comp K.toSubgroup.subtype)
        ⟨n, hnK⟩ w⟩)
      (let ⟨K, hK, _⟩ := hN.1 1; ⟨K, hK, Submodule.zero_mem _⟩)
      (fun _ _ _ _ ⟨K₁, hK₁, hx⟩ ⟨K₂, hK₂, hy⟩ ↦ let ⟨K₃, hK₃, h13, h23⟩ := hN.2 K₁ K₂ hK₁ hK₂
        have hm (K : OpenSubgroup N) (hle : K ≤ K₃) :
            Coinvariants.ker ((ρ.comp N.subtype).comp K.toSubgroup.subtype) ≤
            Coinvariants.ker ((ρ.comp N.subtype).comp K₃.toSubgroup.subtype) :=
          Submodule.span_le.mpr fun _ ⟨⟨x, w⟩, hx⟩ ↦ hx ▸ Coinvariants.sub_mem_ker
            (ρ := (ρ.comp N.subtype).comp K₃.toSubgroup.subtype) ⟨x.1, hle x.2⟩ w
        ⟨K₃, hK₃, Submodule.add_mem _ (hm K₁ h13 hx) (hm K₂ h23 hy)⟩)
      (fun c _ _ ⟨K, hK, hx⟩ ↦ ⟨K, hK, Submodule.smul_mem _ c hx⟩) hv
  exact ⟨K, hK, by rw [← LinearMap.mem_ker, Representation.ker_smoothAverage]; exact hKmem⟩
section JacquetExact
variable {k G U V W : Type*} [Field k] [CharZero k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (M N : Subgroup G) (hMN : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N) (δ : M →* kˣ)
/-- **Exactness of normalized Jacquet coinvariants** for an ind-compact-open subgroup `N`. -/
theorem jacquetCoinv_exact (hN : IsIndCompactOpen N)
    {ρ₁ : Representation k G U} {ρ₂ : Representation k G V} {ρ₃ : Representation k G W}
    (hρ₂ : ρ₂.IsSmooth) (hρ₃ : ρ₃.IsSmooth)
    (f : IntertwiningMap ρ₁ ρ₂) (g : IntertwiningMap ρ₂ ρ₃) (hfg : Function.Exact f g) :
    Function.Exact (jacquetCoinvMap M N hMN δ f) (jacquetCoinvMap M N hMN δ g) := fun q ↦
  q.induction_on fun v ↦ ⟨fun hgv ↦ by
    rw [jacquetCoinvMap_apply_mk] at hgv
    obtain ⟨K, hK, havg3⟩ := exists_compact_open_smoothAverage_eq_zero hN hρ₃
      ((Coinvariants.mk_eq_zero _).mp hgv)
    have hc := (g.res N.subtype).map_smoothAverage (hρ₂.comp_subtype N) (hρ₃.comp_subtype N) K hK v
    simp only [IntertwiningMap.coe_res] at hc
    obtain ⟨u, hu⟩ := (hfg _).mp (hc.trans havg3)
    refine ⟨Coinvariants.mk _ u, ?_⟩
    rw [jacquetCoinvMap_apply_mk, Coinvariants.mk_eq_iff, hu]
    exact Submodule.span_mono (by rintro _ ⟨⟨x, w⟩, rfl⟩; exact ⟨⟨x.1, w⟩, rfl⟩)
      (Representation.smoothAverage_sub_self_mem_coinvariantsKer
        (ρ₂.comp N.subtype) (hρ₂.comp_subtype N) K hK v),
  fun ⟨q₁, hq₁⟩ ↦ q₁.induction_on (fun u hu ↦ by
    rw [← hu, jacquetCoinvMap_apply_mk, jacquetCoinvMap_apply_mk, (hfg (f u)).mpr ⟨u, rfl⟩,
      map_zero]) hq₁⟩

/-- **Left-exactness of normalized Jacquet coinvariants** via `jacquetCoinv_exact`. -/
theorem jacquetCoinvMap_injective (hN : IsIndCompactOpen N)
    {ρ₁ : Representation k G V} {ρ₂ : Representation k G W}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth)
    (f : IntertwiningMap ρ₁ ρ₂) (hf : Function.Injective f) :
    Function.Injective (jacquetCoinvMap M N hMN δ f) := by
  let z : IntertwiningMap (Representation.trivial k G PUnit.{1}) ρ₁ :=
    ⟨0, fun _ ↦ LinearMap.ext fun _ ↦ (map_zero _).symm⟩
  have hex := jacquetCoinv_exact M N hMN δ hN hρ₁ hρ₂ z f fun v ↦
    ⟨fun hfv ↦ ⟨PUnit.unit, (hf (hfv.trans (map_zero f).symm)).symm⟩,
     fun ⟨_, h⟩ ↦ h ▸ map_zero f⟩
  refine (injective_iff_map_eq_zero (jacquetCoinvMap M N hMN δ f).toLinearMap).mpr fun q hq ↦ ?_
  obtain ⟨q₀, rfl⟩ := (hex q).mp hq
  exact q₀.induction_on fun _ ↦ by simp [jacquetCoinvMap, z]
end JacquetExact
/-- **Zelevinsky Standard-Module Unique Cosocle Theorem** (Zelevinsky 1980, Theorem 6.1). -/
theorem zelevinsky_standardModule_uniqueCosocle
    {k G : Type*} {V : Type u} {W : Type v} [Field k] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module k V] [Nontrivial V] [AddCommGroup W] [Module k W]
    (M N : Subgroup G) (hMN : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N) (δ : M →* kˣ)
    (ρ : Representation k G V) (hρsm : ρ.IsSmooth) (hρfl : IsFiniteLength k[G] ρ.asModule)
    (τ : Representation k M W) [τ.IsIrreducible]
    (hJfl : IsFiniteLength k[M] (jacquetCoinvRep M N hMN δ ρ).asModule)
    (hmult : jhMult (jacquetCoinvRep M N hMN δ ρ) τ ≤ 1)
    (hfrob : ∀ K : Subrepresentation ρ, IsCoatom K →
      ∃ f : IntertwiningMap (jacquetCoinvRep M N hMN δ K.quotient) τ, f ≠ 0) :
    (∃! K : Subrepresentation ρ, IsCoatom K) ∧
      (∀ K : Subrepresentation ρ, IsCoatom K → K.quotient.IsSmooth) ∧
      (∀ {U₁ U₂ : Type u} [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
        (Q₁ : Representation k G U₁) (Q₂ : Representation k G U₂)
        [Q₁.IsIrreducible] [Q₂.IsIrreducible]
        (q₁ : IntertwiningMap ρ Q₁) (q₂ : IntertwiningMap ρ Q₂),
        Function.Surjective q₁ → Function.Surjective q₂ → Nonempty (Q₁.Equiv Q₂)) := by
  have huniq : ∀ K₁ K₂ : Subrepresentation ρ, IsCoatom K₁ → IsCoatom K₂ → K₁ = K₂ := by
    intro K₁ K₂ hK₁ hK₂; by_contra hne
    let dMap := IntertwiningMap.prod (quotientMkIntertwining ρ K₁) (quotientMkIntertwining ρ K₂)
    let jProd := jacquetCoinvProdEquiv M N hMN δ K₁.quotient K₂.quotient
    obtain ⟨hPfl, hPle⟩ := jhMult_le_of_surjective
      (jProd.toIntertwiningMap.comp (jacquetCoinvMap M N hMN δ dMap))
      (jProd.surjective.comp (jacquetCoinvMap_surjective M N hMN δ dMap
        (prod_quotientMk_surjective_of_isCoatom_ne ρ hK₁ hK₂ hne))) hJfl τ
    have hJ1fl := (jhMult_le_of_surjective (ρ₂ := jacquetCoinvRep M N hMN δ K₁.quotient)
      ⟨LinearMap.fst k _ _, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩ (fun x ↦ ⟨(x, 0), rfl⟩) hPfl τ).1
    have hJ2fl := (jhMult_le_of_surjective (ρ₂ := jacquetCoinvRep M N hMN δ K₂.quotient)
      ⟨LinearMap.snd k _ _, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩ (fun y ↦ ⟨(0, y), rfl⟩) hPfl τ).1
    have hadd := (jhMult_prod (jacquetCoinvRep M N hMN δ K₁.quotient)
      (jacquetCoinvRep M N hMN δ K₂.quotient) hJ1fl hJ2fl τ).2
    obtain ⟨f₁, hf₁⟩ := hfrob K₁ hK₁; obtain ⟨f₂, hf₂⟩ := hfrob K₂ hK₂
    have := one_le_jhMult_of_nonzero_to_isIrreducible hJ1fl f₁ hf₁
    have := one_le_jhMult_of_nonzero_to_isIrreducible hJ2fl f₂ hf₂; omega
  have hex : ∃ K : Subrepresentation ρ, IsCoatom K := by
    obtain ⟨s, hb, ht⟩ := isFiniteLength_iff_exists_compositionSeries.mp hρfl
    have hpos : 0 < s.length := by_contra fun h0 ↦ by
      have hlen0 : s.length = 0 := Nat.eq_zero_of_not_pos h0; obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hbt : (⊥ : Submodule k[G] ρ.asModule) = ⊤ := hb.symm.trans ((show s.head = s.last by
        change s ⟨0, _⟩ = s ⟨s.length, _⟩; congr 1; exact Fin.ext (by dsimp; omega)).trans ht)
      exact hv (ρ.asModuleEquiv.symm.injective (((Submodule.mem_bot _).mp
        (hbt.symm ▸ Submodule.mem_top)).trans (map_zero _).symm))
    have hcov : s ⟨s.length - 1, by omega⟩ ⋖ ⊤ := by
      have hstep := s.step ⟨s.length - 1, by omega⟩
      rwa [show s (⟨s.length - 1, by omega⟩ : Fin s.length).succ = ⊤ by
        rw [← ht]; change s ⟨s.length - 1 + 1, _⟩ = s ⟨s.length, _⟩
        congr 1; exact Fin.ext (by dsimp; omega)] at hstep
    exact ⟨Subrepresentation.ofSubmodule' _,
      ((Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).isCoatom_iff _).mp
        (covBy_top_iff.mp hcov)⟩
  refine ⟨⟨hex.choose, hex.choose_spec, fun K hK ↦ huniq K hex.choose hK hex.choose_spec⟩,
    fun K _ ↦ isSmooth_quotient hρsm K, fun {U₁ U₂} _ _ _ _ Q₁ Q₂ _ _ q₁ q₂ hq₁ hq₂ ↦ ?_⟩
  have hcoKer : ∀ {U : Type u} [AddCommGroup U] [Module k U] (Q : Representation k G U)
      [Q.IsIrreducible] (q : IntertwiningMap ρ Q), Function.Surjective q → IsCoatom q.ker :=
    fun Q hQ q hq ↦ (isIrreducible_quotient_iff_isCoatom ρ q.ker).mp <|
      (Representation.irreducible_iff_isSimpleModule_asModule _).mpr <|
      (TauCeti.Representation.asModuleLinearEquivOfEquiv
        (equivQuotientKerOfSurjective q hq)).isSimpleModule_iff.mpr
        ((Representation.irreducible_iff_isSimpleModule_asModule Q).mp hQ)
  have hqEq : q₁.ker.quotient.Equiv q₂.ker.quotient := by
    rw [huniq _ _ (hcoKer Q₁ q₁ hq₁) (hcoKer Q₂ q₂ hq₂)]; exact Representation.Equiv.refl _
  exact ⟨(equivQuotientKerOfSurjective q₁ hq₁).symm.trans
    (hqEq.trans (equivQuotientKerOfSurjective q₂ hq₂))⟩
end JacquetAndCosocle
end SmoothCosocle

/-! ### Section 3: Tadić Generic Unitary Dual and Strict Exponent Bound `|α| < 1/2` -/
section TadicGenericUnitaryDual
variable {C : Type u}
/-- The Speh multisegment `{ν^{(m-1)/2 - j} Δ₀ | 0 ≤ j < m}` representing `u(D(Δ₀), m)`. -/
@[expose] noncomputable def spehMultisegment (Δ₀ : Segment C) (m : ℕ) : Multisegment C :=
  Multiset.ofList ((List.finRange m).map fun j : Fin m ↦ Δ₀.shift (((m : ℝ) - 1) / 2 - (j : ℝ)))

theorem mem_spehMultisegment_iff (Δ₀ : Segment C) (m : ℕ) (Δ : Segment C) :
    Δ ∈ spehMultisegment Δ₀ m ↔ ∃ j : Fin m, Δ₀.shift (((m : ℝ) - 1) / 2 - (j : ℝ)) = Δ := by
  simp [spehMultisegment]

theorem spehMultisegment_one (Δ₀ : Segment C) : spehMultisegment Δ₀ 1 = {Δ₀} := by
  simpa [spehMultisegment] using congrArg Multiset.ofList (show ((List.finRange 1).map fun j : Fin 1
    ↦ Δ₀.shift (((1 : ℝ) - 1) / 2 - (j : ℝ))) = [Δ₀] by simp [List.finRange_succ, Segment.shift])

/-- Every Speh multisegment attached to a unitary discrete-series segment is Hermitian. -/
theorem isHermitian_spehMultisegment {Δ₀ : Segment C} (hΔ₀ : Δ₀.IsUnitaryDiscrete) (m : ℕ) :
    Multisegment.IsHermitian (spehMultisegment Δ₀ m) := by
  have hself : Δ₀.hermitianDual = Δ₀ := (Segment.hermitianDual_eq_self_iff Δ₀).mpr hΔ₀
  unfold Multisegment.IsHermitian Multisegment.hermitianDual spehMultisegment
  rw [Multiset.map_coe, List.map_map]
  have hrev : (List.finRange m).map (Segment.hermitianDual ∘ fun j : Fin m ↦
        Δ₀.shift (((m : ℝ) - 1) / 2 - (j : ℝ))) =
      ((List.finRange m).map fun j : Fin m ↦ Δ₀.shift (((m : ℝ) - 1) / 2 - (j : ℝ))).reverse := by
    rw [← List.map_reverse]; refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    simp only [List.getElem_map, Function.comp_apply, List.getElem_reverse, List.length_finRange,
      List.getElem_finRange, Fin.val_cast, Segment.hermitianDual_shift, hself]
    congr 1; have hle : i + 1 ≤ m := by simpa using hi₁
    have h' : ((m - 1 - i + i + 1 : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast (show m - 1 - i + i + 1 = m by omega)
    push_cast at h'; linarith
  exact Multiset.coe_eq_coe.mpr (hrev ▸ List.reverse_perm _)

/-- A Speh multisegment `u(D(Δ₀), m)` (`m ≥ 1`) is pairwise unlinked (generic) iff `m = 1`. -/
theorem pairwiseUnlinked_spehMultisegment_iff (Δ₀ : Segment C) {m : ℕ} (hm : 0 < m) :
    Multisegment.PairwiseUnlinked (spehMultisegment Δ₀ m) ↔ m = 1 := by
  refine ⟨fun hunl ↦ by_contra fun hm1 ↦ ?_, fun h ↦ by
    subst h; rw [spehMultisegment_one]; intro _ _ _ heq; simpa using congrArg Multiset.card heq⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  let f : Fin (k + 2) → Segment C := fun j ↦ Δ₀.shift ((((k + 2 : ℕ) : ℝ) - 1) / 2 - (j : ℝ))
  have hrange : List.finRange (k + 2) = ⟨0, by omega⟩ :: ⟨1, by omega⟩ ::
      (List.finRange k).map (fun i ↦ ⟨i.1 + 2, by omega⟩) := List.ext_getElem (by simp) fun i _ _ ↦
    match i with | 0 | 1 => by simp | i + 2 => by simp [List.getElem_finRange]
  refine hunl (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)
    (Multiset.ofList ((List.finRange k).map fun i ↦ f ⟨i.1 + 2, by omega⟩))
    (by unfold spehMultisegment; rw [hrange]; simp [f, List.map_map, Function.comp_def])
    ((Segment.linked_shift_self_iff Δ₀ _ _).mpr ⟨1, le_rfl, Nat.succ_pos _, by norm_num⟩)

/-- Continuous irreducibility along `t ↦ ν^t u(Δ₀, m) × ν^{-t} u(Δ₀, m)` (no numeric bound). -/
@[expose] def IsComplementaryDeformable (Δ₀ : Segment C) (m : ℕ) (α : ℝ) : Prop :=
  ∀ t : ℝ, 0 < |t| → |t| ≤ |α| →
    ∀ Δ₁ ∈ spehMultisegment Δ₀ m, ∀ Δ₂ ∈ spehMultisegment Δ₀ m,
      ¬ (Δ₁.shift t).Linked (Δ₂.shift (-t))

/-- **First Reducibility Point Theorem** (Tadić 1986, §§2–3): `IsComplementaryDeformable Δ₀ m α`
holds iff `|α| < 1/2`. -/
theorem isComplementaryDeformable_iff_abs_lt_half (Δ₀ : Segment C) {m : ℕ} (hm : 0 < m) (α : ℝ) :
    IsComplementaryDeformable Δ₀ m α ↔ |α| < 1 / 2 := by
  refine ⟨fun hdef ↦ by_contra fun hge ↦ ?_, fun hα t ht0 htle Δ₁ hΔ₁ Δ₂ hΔ₂ hlink ↦ ?_⟩
  · push Not at hge; let Δ := Δ₀.shift (((m : ℝ) - 1) / 2 - ((⟨0, hm⟩ : Fin m) : ℝ))
    have hΔ : Δ ∈ spehMultisegment Δ₀ m := (mem_spehMultisegment_iff Δ₀ m Δ).mpr ⟨⟨0, hm⟩, rfl⟩
    exact hdef (1 / 2) (by norm_num) (by rw [abs_of_pos (by norm_num)]; exact hge) Δ hΔ Δ hΔ
      ((Segment.linked_complementary_pair_iff Δ (1 / 2)).mpr ⟨1, le_rfl, Nat.succ_pos _, by
        norm_num⟩)
  · obtain ⟨i, rfl⟩ := (mem_spehMultisegment_iff Δ₀ m Δ₁).mp hΔ₁
    obtain ⟨j, rfl⟩ := (mem_spehMultisegment_iff Δ₀ m Δ₂).mp hΔ₂
    rw [Segment.shift_shift, Segment.shift_shift, Segment.linked_shift_self_iff] at hlink
    rcases hlink with ⟨n, _, _, habs⟩
    rw [show (((m : ℝ) - 1) / 2 - (j : ℝ) + -t) - (((m : ℝ) - 1) / 2 - (i : ℝ) + t) =
        ((i.1 : ℤ) - (j.1 : ℤ) : ℝ) - 2 * t by push_cast; ring] at habs
    have h2t : 0 < |2 * t| ∧ |2 * t| < 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact ⟨by linarith, by linarith⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * t = (k : ℝ) := ((abs_eq (Nat.cast_nonneg n)).mp habs).elim
      (fun h ↦ ⟨(i.1 : ℤ) - (j.1 : ℤ) - (n : ℤ), by push_cast at h ⊢; linarith⟩)
      (fun h ↦ ⟨(i.1 : ℤ) - (j.1 : ℤ) + (n : ℤ), by push_cast at h ⊢; linarith⟩)
    have hk0 : k = 0 := Int.abs_lt_one_iff.mp <| by
      exact_mod_cast (show ((|k| : ℤ) : ℝ) < 1 by rw [Int.cast_abs, ← hk]; exact h2t.2)
    rw [hk0, Int.cast_zero] at hk; rw [hk, abs_zero] at h2t; exact lt_irrefl 0 h2t.1

/-- Pure-data Tadić unitary building blocks. -/
inductive TadicBlock (C : Type u) where
  | speh (base : Segment C) (m : ℕ) : TadicBlock C
  | complementary (base : Segment C) (m : ℕ) (α : ℝ) : TadicBlock C
namespace TadicBlock
/-- Speh length `m`. -/ @[expose] def spehLen : TadicBlock C → ℕ
  | speh _ m => m | complementary _ m _ => m

/-- Underlying multisegment of a Tadić block. -/
@[expose] noncomputable def toMultisegment : TadicBlock C → Multisegment C
  | speh Δ₀ m => spehMultisegment Δ₀ m
  | complementary Δ₀ m α =>
      (spehMultisegment Δ₀ m).map (Segment.shift α) +
        (spehMultisegment Δ₀ m).map (Segment.shift (-α))

/-- Unitary block condition. -/
@[expose] def IsTadicUnitary : TadicBlock C → Prop
  | speh Δ₀ m => Δ₀.IsUnitaryDiscrete ∧ 0 < m
  | complementary Δ₀ m α =>
      Δ₀.IsUnitaryDiscrete ∧ 0 < m ∧ 0 < α ∧ IsComplementaryDeformable Δ₀ m α

theorem isHermitian_toMultisegment {b : TadicBlock C} (hb : b.IsTadicUnitary) :
    Multisegment.IsHermitian b.toMultisegment := by
  cases b with
  | speh Δ₀ m => exact isHermitian_spehMultisegment hb.1 m
  | complementary Δ₀ m α =>
    have hsh : ∀ β : ℝ, (spehMultisegment Δ₀ m).map (Segment.hermitianDual ∘ Segment.shift β) =
        (spehMultisegment Δ₀ m).map (Segment.shift (-β)) := fun β ↦ by
      rw [show Segment.hermitianDual ∘ Segment.shift β = Segment.shift (-β) ∘ Segment.hermitianDual
        by funext Δ; exact Segment.hermitianDual_shift β Δ, ← Multiset.map_map]
      exact congrArg (Multiset.map (Segment.shift (-β))) (isHermitian_spehMultisegment hb.1 m)
    unfold toMultisegment Multisegment.IsHermitian Multisegment.hermitianDual
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map, hsh α, hsh (-α), neg_neg, add_comm]

theorem spehLen_eq_one_of_pairwiseUnlinked {b : TadicBlock C} (hb : b.IsTadicUnitary)
    (hgen : Multisegment.PairwiseUnlinked b.toMultisegment) : b.spehLen = 1 := by
  cases b with
  | speh Δ₀ m => exact (pairwiseUnlinked_spehMultisegment_iff Δ₀ hb.2).mp hgen
  | complementary Δ₀ m α =>
    have hleft := Multisegment.pairwiseUnlinked_of_le (Multiset.le_add_right _ _) hgen
    exact (pairwiseUnlinked_spehMultisegment_iff Δ₀ hb.2.1).mp fun Δ₁ Δ₂ rest heq hlink ↦
      hleft _ _ _ (by rw [heq, Multiset.map_cons, Multiset.map_cons])
        ((Segment.linked_shift_iff α Δ₁ Δ₂).mpr hlink)
end TadicBlock
/-- A Tadić unitary parameter is a finite multiset of Tadić building blocks. -/
abbrev TadicUnitaryParam (C : Type u) := Multiset (TadicBlock C)

/-- All-blocks unitary condition on a block multiset. -/
@[expose] def TadicUnitaryParam.IsTadicUnitary (u : TadicUnitaryParam C) : Prop :=
  ∀ b ∈ u, b.IsTadicUnitary

/-- Summed multisegment of a Tadić unitary parameter. -/
@[expose] noncomputable def TadicUnitaryParam.toMultisegment (u : TadicUnitaryParam C) :
    Multisegment C := (u.map TadicBlock.toMultisegment).sum

theorem isHermitian_tadicUnitaryParam {u : TadicUnitaryParam C}
    (hu : TadicUnitaryParam.IsTadicUnitary u) :
    Multisegment.IsHermitian (TadicUnitaryParam.toMultisegment u) := by
  induction u using Multiset.induction_on with
  | empty => rfl | cons b s ih =>
    simpa [TadicUnitaryParam.toMultisegment] using Multisegment.isHermitian_add
      (TadicBlock.isHermitian_toMultisegment (hu b (Multiset.mem_cons_self b s)))
      (ih fun x hx ↦ hu x (Multiset.mem_cons_of_mem hx))

private theorem mem_toMultisegment_iff {u : TadicUnitaryParam C} {Δ : Segment C} :
    Δ ∈ TadicUnitaryParam.toMultisegment u ↔ ∃ b ∈ u, Δ ∈ b.toMultisegment := by
  induction u using Multiset.induction_on with
  | empty => simp [TadicUnitaryParam.toMultisegment] | cons b s ih =>
    simp only [TadicUnitaryParam.toMultisegment, Multiset.map_cons, Multiset.sum_cons,
      Multiset.mem_add, Multiset.mem_cons, exists_eq_or_imp] at ih ⊢; exact or_congr_right ih

/-- **Tadić Generic Unitary Dual Classification** (Tadić 1986, Theorem D & §7). -/
theorem tadic_genericUnitaryDual_classification {u : TadicUnitaryParam C}
    (hu : TadicUnitaryParam.IsTadicUnitary u)
    (hgen : Multisegment.PairwiseUnlinked (TadicUnitaryParam.toMultisegment u)) :
    (∀ b ∈ u, b.spehLen = 1) ∧
      (∀ Δ ∈ TadicUnitaryParam.toMultisegment u, |Δ.exponent| < 1 / 2) := by
  have hspeh : ∀ b ∈ u, b.spehLen = 1 := fun b hb ↦ by
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hb
    exact TadicBlock.spehLen_eq_one_of_pairwiseUnlinked (hu b (Multiset.mem_cons_self b s))
      (Multisegment.pairwiseUnlinked_of_le (by simp [TadicUnitaryParam.toMultisegment]) hgen)
  refine ⟨hspeh, fun Δ hΔ ↦ ?_⟩; rcases mem_toMultisegment_iff.mp hΔ with ⟨b, hb, hΔms⟩
  have hm1 := hspeh b hb; have hbv := hu b hb
  cases b with
  | speh Δ₀ m =>
    subst hm1; rw [TadicBlock.toMultisegment, spehMultisegment_one, Multiset.mem_singleton] at hΔms
    rw [hΔms, hbv.1]; norm_num
  | complementary Δ₀ m α =>
    subst hm1; have hαlt := (isComplementaryDeformable_iff_abs_lt_half Δ₀ hbv.2.1 α).mp hbv.2.2.2
    rw [TadicBlock.toMultisegment, spehMultisegment_one, Multiset.map_singleton,
      Multiset.map_singleton, Multiset.mem_add, Multiset.mem_singleton,
      Multiset.mem_singleton] at hΔms
    have h0 : Δ₀.exponent = 0 := hbv.1
    rcases hΔms with rfl | rfl <;> simpa [Segment.shift_exponent, h0, abs_neg] using hαlt

/-- **Tadić Generic Unitary Dual Strict Exponent Bound** (Tadić 1986, Theorem D & §7):
Every segment `Δ` in a valid generic unitary representation `u` satisfies `|Δ.exponent| < 1/2`. -/
theorem tadic_genericUnitaryDual_exponent_lt_half {u : TadicUnitaryParam C}
    (hu : TadicUnitaryParam.IsTadicUnitary u)
    (hgen : Multisegment.PairwiseUnlinked (TadicUnitaryParam.toMultisegment u))
    {Δ : Segment C} (hΔ : Δ ∈ TadicUnitaryParam.toMultisegment u) :
    |Δ.exponent| < 1 / 2 := (tadic_genericUnitaryDual_classification hu hgen).2 Δ hΔ

/-- **Exact Characterization of the Generic Unitary Dual of `GL_n(F)`**. -/
theorem exists_generic_tadicUnitaryParam_iff (m : Multisegment C) :
    (∃ u : TadicUnitaryParam C, TadicUnitaryParam.IsTadicUnitary u ∧
        TadicUnitaryParam.toMultisegment u = m ∧
        Multisegment.PairwiseUnlinked (TadicUnitaryParam.toMultisegment u)) ↔
      Multisegment.IsHermitian m ∧ Multisegment.PairwiseUnlinked m ∧
        ∀ Δ ∈ m, |Δ.exponent| < 1 / 2 := by
  refine ⟨fun ⟨u, hu, hEq, hgen⟩ ↦ ⟨hEq ▸ isHermitian_tadicUnitaryParam hu, hEq ▸ hgen,
    fun Δ hΔ ↦ tadic_genericUnitaryDual_exponent_lt_half hu hgen (hEq.symm ▸ hΔ)⟩,
    fun ⟨hherm, hunl, hbd⟩ ↦ ?_⟩
  classical
  let m₀ := m.filter fun Δ ↦ Δ.exponent = 0; let mPos := m.filter fun Δ ↦ 0 < Δ.exponent
  have hsplit : m = m₀ + mPos + mPos.map Segment.hermitianDual := by
    have hneg : m.filter (fun Δ ↦ Δ.exponent < 0) = mPos.map Segment.hermitianDual := by
      rw [← hherm, Multisegment.hermitianDual, Multiset.filter_map]
      exact congrArg (Multiset.map _) <| Multiset.filter_congr fun Δ _ ↦ by
        simp [Segment.hermitianDual_exponent]
    rw [← hneg]; exact Multiset.ext.mpr fun Δ ↦ by
      simp only [m₀, mPos, Multiset.count_add, Multiset.count_filter]
      rcases lt_trichotomy Δ.exponent 0 with h | h | h <;>
        simp [h, ne_of_lt, ne_of_gt, not_lt.mpr, le_of_lt]
  let u₀ : TadicUnitaryParam C := m₀.map fun Δ ↦ TadicBlock.speh Δ 1
  let uPos : TadicUnitaryParam C := mPos.map fun Δ ↦ TadicBlock.complementary Δ.center 1 Δ.exponent
  have htot : TadicUnitaryParam.toMultisegment (u₀ + uPos) = m := by
    have hu₀ : TadicUnitaryParam.toMultisegment u₀ = m₀ := by
      unfold TadicUnitaryParam.toMultisegment u₀; rw [Multiset.map_map]
      induction m₀ using Multiset.induction_on with
      | empty => simp | cons a s ih => simp [TadicBlock.toMultisegment, spehMultisegment_one, ih]
    have hneg_ctr : ∀ Δ : Segment C, Δ.center.shift (-Δ.exponent) = Δ.hermitianDual := fun Δ ↦ by
      have h1 := (Segment.hermitianDual_eq_self_iff Δ.center).mpr (by
        simp [Segment.IsUnitaryDiscrete, Segment.center])
      rw [← Segment.shift_exponent_center Δ, Segment.hermitianDual_shift, h1,
        Segment.shift_exponent_center]
    have huPos : TadicUnitaryParam.toMultisegment uPos = mPos + mPos.map Segment.hermitianDual := by
      unfold TadicUnitaryParam.toMultisegment uPos; rw [Multiset.map_map]
      induction mPos using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Function.comp_apply,
          TadicBlock.toMultisegment, spehMultisegment_one, Multiset.map_singleton,
          Segment.shift_exponent_center, hneg_ctr, ih]
        rw [Multiset.singleton_add, Multiset.cons_add, Multiset.singleton_add, Multiset.add_cons,
          Multiset.cons_add, Multiset.cons_swap]
    unfold TadicUnitaryParam.toMultisegment; rw [Multiset.map_add, Multiset.sum_add]
    change TadicUnitaryParam.toMultisegment u₀ + TadicUnitaryParam.toMultisegment uPos = m
    rw [hu₀, huPos, ← add_assoc, ← hsplit]
  refine ⟨u₀ + uPos, fun b hb ↦ (Multiset.mem_add.mp hb).elim
    (fun h ↦ let ⟨Δ, hΔ, he⟩ := Multiset.mem_map.mp h; he ▸ ⟨(Multiset.mem_filter.mp hΔ).2,
      Nat.zero_lt_one⟩)
    (fun h ↦ let ⟨Δ, hΔ, he⟩ := Multiset.mem_map.mp h; he ▸ ⟨by
      simp [Segment.IsUnitaryDiscrete, Segment.center], Nat.zero_lt_one,
      (Multiset.mem_filter.mp hΔ).2,
      (isComplementaryDeformable_iff_abs_lt_half Δ.center Nat.zero_lt_one Δ.exponent).mpr
        (hbd Δ (Multiset.mem_filter.mp hΔ).1)⟩), htot, htot.symm ▸ hunl⟩

/-! #### Analytic Unitary-Representation Spherical Hecke Matrix-Coefficient Bound -/

/-- Normalized spherical Hecke eigenvalue `(q^{1/2 + α} + q^{1/2 - α}) / (q + 1)` on `GL_2(F)`. -/
@[expose] noncomputable def sphericalHeckeEigenvalue (q α : ℝ) : ℝ :=
  (q ^ ((1 : ℝ) / 2 + α) + q ^ ((1 : ℝ) / 2 - α)) / (q + 1)

private theorem sphericalHecke_sub_one_eq {q : ℝ} (hq : 0 < q) (α : ℝ) :
    q ^ ((1 : ℝ) / 2 + α) + q ^ ((1 : ℝ) / 2 - α) - (q + 1) =
      q ^ ((1 : ℝ) / 2 - α) * ((q ^ α - q ^ ((1 : ℝ) / 2)) * (q ^ α - q ^ (-(1 : ℝ) / 2))) := by
  have h1 : q ^ ((1 : ℝ) / 2 - α) * q ^ α = q ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hq]; ring_nf
  have h2 : q ^ ((1 : ℝ) / 2) * q ^ ((1 : ℝ) / 2) = q := by rw [← Real.rpow_add hq]; norm_num
  have h3 : q ^ ((1 : ℝ) / 2) * q ^ (-(1 : ℝ) / 2) = 1 := by rw [← Real.rpow_add hq]; norm_num
  have h4 : q ^ ((1 : ℝ) / 2) * q ^ α = q ^ ((1 : ℝ) / 2 + α) := by rw [← Real.rpow_add hq]
  linear_combination -h4 + h2 + h3 - (q ^ α - q ^ ((1 : ℝ) / 2) - q ^ (-(1 : ℝ) / 2)) * h1
    - q ^ ((1 : ℝ) / 2 - α) * h3

theorem sphericalHeckeEigenvalue_le_one_iff {q : ℝ} (hq : 1 < q) (α : ℝ) :
    sphericalHeckeEigenvalue q α ≤ 1 ↔ |α| ≤ 1 / 2 := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq; have hm := Real.strictMono_rpow_of_base_gt_one hq
  have hpre := Real.rpow_pos_of_pos hqpos ((1 : ℝ) / 2 - α)
  have hlt : q ^ (-(1 : ℝ) / 2) < q ^ ((1 : ℝ) / 2) := hm (by norm_num)
  rw [sphericalHeckeEigenvalue, div_le_one (by linarith), ← sub_nonpos,
    sphericalHecke_sub_one_eq hqpos α, abs_le]
  exact ⟨fun h ↦ have := nonpos_of_mul_nonpos_right h hpre
      ⟨hm.le_iff_le.mp (by nlinarith), hm.le_iff_le.mp (by nlinarith)⟩,
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpre) (by
      have := hm.monotone (show -(1 : ℝ) / 2 ≤ α by linarith [h.1]); have := hm.monotone h.2
      nlinarith)⟩

theorem sphericalHeckeEigenvalue_lt_one_iff {q : ℝ} (hq : 1 < q) (α : ℝ) :
    sphericalHeckeEigenvalue q α < 1 ↔ |α| < 1 / 2 := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq; have hm := Real.strictMono_rpow_of_base_gt_one hq
  have hpre := Real.rpow_pos_of_pos hqpos ((1 : ℝ) / 2 - α)
  have hlt : q ^ (-(1 : ℝ) / 2) < q ^ ((1 : ℝ) / 2) := hm (by norm_num)
  rw [sphericalHeckeEigenvalue, div_lt_one (by linarith), ← sub_neg,
    sphericalHecke_sub_one_eq hqpos α, abs_lt]
  exact ⟨fun h ↦ have := neg_of_mul_neg_right h (le_of_lt hpre)
      ⟨hm.lt_iff_lt.mp (by nlinarith), hm.lt_iff_lt.mp (by nlinarith)⟩,
    fun h ↦ mul_neg_of_pos_of_neg hpre (by
      have := hm (show -(1 : ℝ) / 2 < α by linarith [h.1]); have := hm h.2; nlinarith)⟩
section UnitaryHecke
variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
/-- **Unitary Representation Spherical Matrix-Coefficient Bound** via Cauchy–Schwarz. -/
theorem unitary_sphericalHecke_exponent_le_half (ρ : Representation ℂ G V)
    (hunit : ∀ g v w, ⟪ρ g v, ρ g w⟫_ℂ = ⟪v, w⟫_ℂ) {v₀ : V} (hv₀ : ‖v₀‖ = 1) {q : ℕ}
    (hq : 1 < q) (g : Fin (q + 1) → G) {α : ℝ}
    (heig : ((q + 1 : ℂ)⁻¹) • (∑ i : Fin (q + 1), ρ (g i) v₀) =
      (sphericalHeckeEigenvalue (q : ℝ) α : ℂ) • v₀) : |α| ≤ 1 / 2 := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hpos_val : 0 < sphericalHeckeEigenvalue (q : ℝ) α := by
    unfold sphericalHeckeEigenvalue; positivity
  have hnorm_inner : ‖⟪((q + 1 : ℂ)⁻¹) • (∑ i : Fin (q + 1), ρ (g i) v₀), v₀⟫_ℂ‖ =
      sphericalHeckeEigenvalue (q : ℝ) α := by
    rw [heig, inner_smul_left, inner_self_eq_norm_sq_to_K, hv₀]
    simp [Complex.norm_real, abs_of_pos hpos_val]
  refine (sphericalHeckeEigenvalue_le_one_iff hqR α).mp ?_
  rw [← hnorm_inner, inner_smul_left, sum_inner, norm_mul, RCLike.norm_conj, norm_inv,
    show ((q : ℂ) + 1) = (((q : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq1_pos]
  have hsum_le : ‖∑ i : Fin (q + 1), ⟪ρ (g i) v₀, v₀⟫_ℂ‖ ≤ (q : ℝ) + 1 :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
      have hsq : ‖ρ (g i) v₀‖ ^ 2 = 1 := by
        exact_mod_cast (show ((‖ρ (g i) v₀‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) by
          simpa [inner_self_eq_norm_sq_to_K, hv₀] using hunit (g i) v₀ v₀)
      have hgi : ‖ρ (g i) v₀‖ = 1 := by nlinarith [norm_nonneg (ρ (g i) v₀)]
      exact (norm_inner_le_norm _ _).trans (by rw [hgi, hv₀, mul_one])).trans (by simp)
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hq1_pos))).trans_eq
    (inv_mul_cancel₀ (ne_of_gt hq1_pos))

/-- **Generic Sharpening of the Analytic Unitary Bound**: `|α| < 1/2`. -/
theorem unitary_generic_sphericalHecke_exponent_lt_half (ρ : Representation ℂ G V)
    (hunit : ∀ g v w, ⟪ρ g v, ρ g w⟫_ℂ = ⟪v, w⟫_ℂ) {v₀ : V} (hv₀ : ‖v₀‖ = 1) {q : ℕ}
    (hq : 1 < q) (g : Fin (q + 1) → G) {α : ℝ}
    (heig : ((q + 1 : ℂ)⁻¹) • (∑ i : Fin (q + 1), ρ (g i) v₀) =
      (sphericalHeckeEigenvalue (q : ℝ) α : ℂ) • v₀)
    (Δ₀ : Segment C) (hunl : ¬ (Δ₀.shift α).Linked (Δ₀.shift (-α))) : |α| < 1 / 2 :=
  lt_of_le_of_ne (unitary_sphericalHecke_exponent_le_half ρ hunit hv₀ hq g heig) fun heq ↦
    hunl ((Segment.linked_complementary_pair_iff Δ₀ α).mpr ⟨1, le_rfl, Nat.succ_pos _, by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), heq]; norm_num⟩)
end UnitaryHecke
end TadicGenericUnitaryDual
/-! ### Section 4: Concrete Ground Evaluations and Drop-One Sharpness Counterexamples -/

section ConcreteEvaluationsAndSharpness
/-- Trivial unit-rank supercuspidal grading on `Unit`. -/
@[expose] def unitCuspidalGrading : CuspidalGrading Unit := ⟨fun _ ↦ 1⟩

private theorem pairwiseUnlinked_pair_of_not_linked {C : Type u} {A B : Segment C}
    (h : ¬ A.Linked B) : Multisegment.PairwiseUnlinked (A ::ₘ ({B} : Multisegment C)) := by
  intro Δ₁ Δ₂ rest heq hlink
  have h1 : Δ₁ ∈ A ::ₘ ({B} : Multisegment C) := heq ▸ Multiset.mem_cons_self Δ₁ _
  have h2 : Δ₂ ∈ A ::ₘ ({B} : Multisegment C) :=
    heq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self Δ₂ _)
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact hlink.elim (fun p ↦ lt_irrefl _ p.2.2.1) (fun p ↦ lt_irrefl _ p.2.2.1)
  · exact h hlink
  · exact h hlink.symm
  · exact hlink.elim (fun p ↦ lt_irrefl _ p.2.2.1) (fun p ↦ lt_irrefl _ p.2.2.1)

/-- Ground evaluation on `GL_2(F)` Steinberg. -/
theorem gl2_steinberg_elemOp_and_order :
    let Δ₁ : Segment Unit := ⟨(), -(1 / 2), 0⟩; let Δ₂ : Segment Unit := ⟨(), 1 / 2, 0⟩
    let st₂ : Segment Unit := ⟨(), -(1 / 2), 1⟩
    Δ₁.Precedes Δ₂ ∧ Multisegment.ZelLt ({st₂} : Multisegment Unit) (Δ₁ ::ₘ {Δ₂}) ∧
      Multisegment.degree unitCuspidalGrading ({st₂} : Multisegment Unit) = 2 ∧
      Multisegment.sumLenSq (Δ₁ ::ₘ ({Δ₂} : Multisegment Unit)) = 2 ∧
      Multisegment.sumLenSq ({st₂} : Multisegment Unit) = 4 := by
  let Δ₁ : Segment Unit := ⟨(), -(1 / 2), 0⟩; let Δ₂ : Segment Unit := ⟨(), 1 / 2, 0⟩
  let st₂ : Segment Unit := ⟨(), -(1 / 2), 1⟩
  have hp : Δ₁.Precedes Δ₂ := ⟨rfl, ⟨1, by norm_num [Δ₁, Δ₂]⟩, by norm_num [Δ₁, Δ₂],
    by norm_num [Δ₁, Δ₂, Segment.stop], by norm_num [Δ₁, Δ₂, Segment.stop]⟩
  have hshift : (hp.2.1.choose).toNat = 1 := by
    obtain ⟨hs, _, _⟩ := Multisegment.shiftNat_spec hp
    exact_mod_cast (show ((hp.2.1.choose).toNat : ℝ) = 1 by simp [Δ₁, Δ₂] at hs; linarith)
  exact ⟨hp, Relation.TransGen.single ⟨Δ₁, Δ₂, 0, hp, rfl, by
      unfold Multisegment.elemReplace; rw [hshift]; simp [Δ₁, Δ₂]⟩,
    by simp [Multisegment.degree, Segment.degree, Segment.len, unitCuspidalGrading],
    by simp [Multisegment.sumLenSq, Segment.len], by simp [Multisegment.sumLenSq, Segment.len]⟩

/-- Ground evaluation on `GL_2(F)` complementary series at `α = 1/4`. -/
theorem gl2_complementarySeries_quarter_genericUnitary :
    let Δ₀ : Segment Unit := ⟨(), 0, 0⟩
    let u : TadicUnitaryParam Unit := {TadicBlock.complementary Δ₀ 1 (1 / 4)}
    IsComplementaryDeformable Δ₀ 1 (1 / 4) ∧ TadicUnitaryParam.IsTadicUnitary u ∧
      Multisegment.degree unitCuspidalGrading (TadicUnitaryParam.toMultisegment u) = 2 ∧
      Multisegment.IsHermitian (TadicUnitaryParam.toMultisegment u) ∧
      Multisegment.PairwiseUnlinked (TadicUnitaryParam.toMultisegment u) ∧
      (∀ Δ ∈ TadicUnitaryParam.toMultisegment u, |Δ.exponent| = 1 / 4) ∧
      sphericalHeckeEigenvalue 2 (1 / 4) < 1 := by
  intro Δ₀ u
  have hdef : IsComplementaryDeformable Δ₀ 1 (1 / 4) :=
    (isComplementaryDeformable_iff_abs_lt_half Δ₀ Nat.zero_lt_one (1 / 4)).mpr (by norm_num)
  have hu_val : TadicUnitaryParam.IsTadicUnitary u := fun b hb ↦ (Multiset.mem_singleton.mp hb) ▸
    ⟨by simp [Segment.IsUnitaryDiscrete, Segment.exponent, Δ₀], Nat.zero_lt_one, by norm_num, hdef⟩
  have hu_ms : TadicUnitaryParam.toMultisegment u =
      (Δ₀.shift (1 / 4)) ::ₘ ({Δ₀.shift (-(1 / 4))} : Multisegment Unit) := by
    simp [u, TadicUnitaryParam.toMultisegment, TadicBlock.toMultisegment, spehMultisegment_one]
  refine ⟨hdef, hu_val,
    by rw [hu_ms]; simp [Δ₀, Multisegment.degree, Segment.degree, Segment.len, unitCuspidalGrading,
      Segment.shift],
    isHermitian_tadicUnitaryParam hu_val, hu_ms.symm ▸ pairwiseUnlinked_pair_of_not_linked (by
      rw [Segment.linked_complementary_pair_iff]; rintro ⟨n, hn1, _, habs⟩
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      rw [show |(2 : ℝ) * (1 / 4)| = 1 / 2 by norm_num] at habs; linarith),
    fun Δ hΔ ↦ by
      rw [hu_ms] at hΔ; rcases Multiset.mem_cons.mp hΔ with rfl | hΔ'
      · simp [Segment.shift, Segment.exponent, Δ₀]
      · simp [Multiset.mem_singleton.mp hΔ', Segment.shift, Segment.exponent, Δ₀],
    (sphericalHeckeEigenvalue_lt_one_iff (by norm_num) (1 / 4)).mpr (by norm_num)⟩

/-- Non-semisimple 2-dimensional unipotent shear representation `(x, y) ↦ (x + n y, y)`. -/
@[expose] def unipotentShearRep : Representation ℚ (Multiplicative ℤ) (ℚ × ℚ) where
  toFun g := ⟨⟨fun p ↦ (p.1 + ((Multiplicative.toAdd g : ℤ) : ℚ) * p.2, p.2),
      fun _ _ ↦ Prod.ext (by simp; ring) rfl⟩, fun _ _ ↦ Prod.ext (by simp; ring) rfl⟩
  map_one' := LinearMap.ext fun _ ↦ Prod.ext (by simp) rfl
  map_mul' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp; ring) rfl

private theorem isCoatom_of_ker_surj {G : Type*} [Group G] {ρ : Representation ℚ G (ℚ × ℚ)}
    (K : Subrepresentation ρ) (f : ℚ × ℚ →ₗ[ℚ] ℚ)
    (hker : K.toSubmodule = LinearMap.ker f) (hsurj : Function.Surjective f) : IsCoatom K := by
  refine ⟨fun htop ↦ let ⟨v, hv⟩ := hsurj 1; one_ne_zero (hv ▸ LinearMap.mem_ker.mp
    (hker ▸ htop.symm ▸ Submodule.mem_top : v ∈ LinearMap.ker f)), fun M hKM ↦ ?_⟩
  ext v; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨w, hwM, hwK⟩ : ∃ w ∈ M, w ∉ K :=
    by_contra fun h ↦ by push Not at h; exact hKM.ne (le_antisymm hKM.le h)
  have hfw : f w ≠ 0 := fun h0 ↦ hwK (by rw [← Subrepresentation.mem_toSubmodule, hker]; exact h0)
  have hsub : v - (f v * (f w)⁻¹) • w ∈ K := by
    change _ ∈ K.toSubmodule; rw [hker, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    simp [mul_assoc, inv_mul_cancel₀ hfw]
  rw [show v = (v - (f v * (f w)⁻¹) • w) + (f v * (f w)⁻¹) • w by abel]
  exact M.toSubmodule.add_mem (hKM.le hsub) (M.toSubmodule.smul_mem _ hwM)

/-- Ground evaluation on `unipotentShearRep`: unique coatom `ker(snd) = ℚ × {0}`. -/
theorem gl2_unipotentShear_uniqueCosocle :
    let K₀ : Subrepresentation unipotentShearRep :=
      ⟨LinearMap.ker (LinearMap.snd ℚ ℚ ℚ), fun _ _ h ↦ h⟩
    unipotentShearRep.IsSmooth ∧ unipotentShearRep.IsAdmissible ∧
      IsFiniteLength ℚ[Multiplicative ℤ] unipotentShearRep.asModule ∧
      IsCoatom K₀ ∧ ∀ K : Subrepresentation unipotentShearRep, IsCoatom K → K = K₀ := by
  intro K₀; have hK₀_co : IsCoatom K₀ :=
    isCoatom_of_ker_surj K₀ (LinearMap.snd ℚ ℚ ℚ) rfl (fun y ↦ ⟨(0, y), rfl⟩)
  refine ⟨Representation.isSmooth_of_discreteTopology _, Representation.isAdmissible_iff.mpr
      ⟨Representation.isSmooth_of_discreteTopology _, fun _ _ ↦ inferInstance⟩,
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨isNoetherian_of_tower ℚ
      (isNoetherian_of_injective unipotentShearRep.asModuleEquiv.toLinearMap
        unipotentShearRep.asModuleEquiv.injective), isArtinian_of_tower ℚ
      (isArtinian_of_injective unipotentShearRep.asModuleEquiv.toLinearMap
        unipotentShearRep.asModuleEquiv.injective)⟩, hK₀_co,
    fun K hK ↦ (eq_or_lt_of_le (show K ≤ K₀ from fun ⟨x, y⟩ hxy ↦ by
      change y = 0; by_contra hy0
      have h10 : ((1 : ℚ), (0 : ℚ)) ∈ K := by
        have hd := K.toSubmodule.sub_mem
          (K.apply_mem_toSubmodule (Multiplicative.ofAdd (1 : ℤ)) hxy) hxy
        rw [show unipotentShearRep (Multiplicative.ofAdd (1 : ℤ)) (x, y) - (x, y) = (y, 0) by
          ext <;> simp [unipotentShearRep]] at hd
        simpa [inv_mul_cancel₀ hy0] using K.toSubmodule.smul_mem y⁻¹ hd
      have h01 : ((0 : ℚ), (1 : ℚ)) ∈ K := by
        simpa [inv_mul_cancel₀ hy0] using K.toSubmodule.sub_mem
          (K.toSubmodule.smul_mem y⁻¹ hxy) (K.toSubmodule.smul_mem (y⁻¹ * x) h10)
      exact hK.1 (by ext ⟨a, b⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ by
        rw [show (a, b) = a • ((1 : ℚ), (0 : ℚ)) + b • ((0 : ℚ), (1 : ℚ)) by ext <;> simp]
        exact K.toSubmodule.add_mem (K.toSubmodule.smul_mem a h10)
          (K.toSubmodule.smul_mem b h01)⟩))).resolve_right fun hlt ↦ hK₀_co.1 (hK.2 K₀ hlt)⟩

/-- **Drop-One Sharpness #1**: Dropping `jhMult ≤ 1` breaks unique cosocle (`ℚ × {0} ≠ {0} × ℚ`). -/
theorem not_uniqueCosocle_trivial_plane :
    let ρ := Representation.trivial ℚ (Multiplicative ℤ) (ℚ × ℚ)
    let K₁ : Subrepresentation ρ := ⟨LinearMap.ker (LinearMap.snd ℚ ℚ ℚ), fun _ _ h ↦ h⟩
    let K₂ : Subrepresentation ρ := ⟨LinearMap.ker (LinearMap.fst ℚ ℚ ℚ), fun _ _ h ↦ h⟩
    ρ.IsSmooth ∧ ρ.IsAdmissible ∧ IsCoatom K₁ ∧ IsCoatom K₂ ∧ K₁ ≠ K₂ := by
  intro ρ K₁ K₂
  exact ⟨Representation.isSmooth_trivial, Representation.isAdmissible_iff.mpr
    ⟨Representation.isSmooth_trivial, fun _ _ ↦ inferInstance⟩,
    isCoatom_of_ker_surj K₁ (LinearMap.snd ℚ ℚ ℚ) rfl (fun y ↦ ⟨(0, y), rfl⟩),
    isCoatom_of_ker_surj K₂ (LinearMap.fst ℚ ℚ ℚ) rfl (fun x ↦ ⟨(x, 0), rfl⟩),
    fun h ↦ one_ne_zero (show ((1 : ℚ), (0 : ℚ)) ∈ K₂ by rw [← h]; rfl)⟩

/-- **Drop-One Sharpness #2**: Dropping `PairwiseUnlinked` breaks `|α| < 1/2` (rank-2 Speh). -/
theorem speh_rank2_unitary_attains_half :
    let Δ₀ : Segment Unit := ⟨(), 0, 0⟩; let u : TadicUnitaryParam Unit := {TadicBlock.speh Δ₀ 2}
    TadicUnitaryParam.IsTadicUnitary u ∧
      Multisegment.IsHermitian (TadicUnitaryParam.toMultisegment u) ∧
      ¬ Multisegment.PairwiseUnlinked (TadicUnitaryParam.toMultisegment u) ∧
      Δ₀.shift (1 / 2) ∈ TadicUnitaryParam.toMultisegment u ∧
      |(Δ₀.shift (1 / 2)).exponent| = 1 / 2 := by
  intro Δ₀ u
  have hu_val : TadicUnitaryParam.IsTadicUnitary u := fun b hb ↦ (Multiset.mem_singleton.mp hb) ▸
    ⟨by simp [Segment.IsUnitaryDiscrete, Segment.exponent, Δ₀], by norm_num⟩
  have hu : TadicUnitaryParam.toMultisegment u = spehMultisegment Δ₀ 2 := by
    simp [u, TadicUnitaryParam.toMultisegment, TadicBlock.toMultisegment]
  refine ⟨hu_val, isHermitian_tadicUnitaryParam hu_val,
    by rw [hu, pairwiseUnlinked_spehMultisegment_iff Δ₀ (by norm_num)]; omega,
    by rw [hu, mem_spehMultisegment_iff]; exact ⟨⟨0, by norm_num⟩, by congr 1; norm_num⟩,
    by simp [Segment.shift, Segment.exponent, Δ₀]⟩

/-- **Drop-One Sharpness #3**: Dropping unitarity breaks `|α| < 1/2` (`α = 3/4`, `q = 16`). -/
theorem hermitian_generic_threeQuarters_not_unitary :
    let Δ₀ : Segment Unit := ⟨(), 0, 0⟩
    let m : Multisegment Unit := (Δ₀.shift (3 / 4)) ::ₘ {Δ₀.shift (-(3 / 4))}
    Multisegment.IsHermitian m ∧ Multisegment.PairwiseUnlinked m ∧
      ¬ IsComplementaryDeformable Δ₀ 1 (3 / 4) ∧
      sphericalHeckeEigenvalue 16 (3 / 4) = 65 / 34 ∧
      1 < sphericalHeckeEigenvalue 16 (3 / 4) := by
  intro Δ₀ m
  have hself : Δ₀.hermitianDual = Δ₀ := (Segment.hermitianDual_eq_self_iff Δ₀).mpr <| by
    simp [Segment.IsUnitaryDiscrete, Segment.exponent, Δ₀]
  have hval : sphericalHeckeEigenvalue 16 (3 / 4) = 65 / 34 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [sphericalHeckeEigenvalue, h16, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨by unfold m Multisegment.IsHermitian Multisegment.hermitianDual
             simp only [Multiset.map_cons, Multiset.map_singleton, Segment.hermitianDual_shift,
               hself, neg_neg]; exact Multiset.cons_swap _ _ 0,
    pairwiseUnlinked_pair_of_not_linked (by
      rw [Segment.linked_complementary_pair_iff]; rintro ⟨n, _, hnle, habs⟩
      have : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 from hnle)
      rw [show |(2 : ℝ) * (3 / 4)| = 3 / 2 by norm_num] at habs; linarith),
    by rw [isComplementaryDeformable_iff_abs_lt_half Δ₀ Nat.zero_lt_one (3 / 4)]; norm_num,
    hval, by rw [hval]; norm_num⟩

/-- **Drop-One Sharpness #4**: Dropping only Zelevinsky unitriangularity breaks ring injectivity
even when `irr` is a `ℤ`-basis of `R = ZelevinskyRing Unit` and `std` is multiplicative. -/
theorem not_injective_without_unitriangularity :
    let irr : Multisegment Unit → ZelevinskyRing Unit := stdMonomial
    let std : Multisegment Unit → ZelevinskyRing Unit := fun m ↦ if m.card = 0 then 1 else 0
    let φ : ZelevinskyRing Unit →+* ZelevinskyRing Unit :=
      MvPolynomial.eval₂Hom (Int.castRingHom (ZelevinskyRing Unit)) (fun Δ ↦ std {Δ})
    LinearIndependent ℤ irr ∧ Submodule.span ℤ (Set.range irr) = ⊤ ∧
      std 0 = 1 ∧ (∀ m₁ m₂, std (m₁ + m₂) = std m₁ * std m₂) ∧ ¬ Function.Injective φ := by
  classical
  intro irr std φ
  refine ⟨linearIndependent_iff'.mpr fun s g hg m hm ↦ ?_, Submodule.eq_top_iff'.mpr fun p ↦ ?_,
    rfl, fun m₁ m₂ ↦ by by_cases h1 : m₁ = 0 <;> by_cases h2 : m₂ = 0 <;> simp [std, h1, h2],
    fun hinj ↦ MvPolynomial.X_ne_zero (⟨(), 0, 0⟩ : Segment Unit) (hinj (by simp [φ, std]))⟩
  · have hc := congrArg (MvPolynomial.coeffAddMonoidHom m.toFinsupp) hg
    simp only [map_sum, map_zsmul, map_zero, MvPolynomial.coeffAddMonoidHom_apply,
      irr, stdMonomial, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero] at hc
    simpa [Multiset.toFinsupp.injective.eq_iff, hm] using hc
  · rw [p.as_sum]; exact Submodule.sum_mem _ fun d _ ↦ by
      have h : MvPolynomial.monomial d (p.coeff d) = p.coeff d • irr (Multiset.toFinsupp.symm d) :=
        by simp [irr, stdMonomial, MvPolynomial.smul_monomial]
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
end ConcreteEvaluationsAndSharpness
end PaperLib.RepresentationTheory.Reductive.SmoothAdmissible
