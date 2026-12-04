/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.Geometry.RealAlgebraic.CompleteIntersectionComponents
import PaperLib.Geometry.RealAlgebraic.SignPatterns
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Geometry.Manifold.RegularValue.Polynomial
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Topology.ConnectedComponents

/-!
# Semialgebraic Presentations and Bourgain's Ball-Covering Lemma

This module defines degree-bounded closed semialgebraic sets in `Fin b → ℝ` via disjunctive normal
form of weak polynomial sign conditions (`WeakSignCond`, `IsSemialgebraicOfDegree`) and proves
Bourgain's quantitative ball-covering lemma (`[Bou05, Cor. 9.6]`) under standard Lean axioms:
every degree-`B`
closed semialgebraic subset `S ⊆ [0, 1]^b` (`1 ≤ b`) of Lebesgue volume at most `ε ^ b`
(`0 < ε ≤ 1`) can be covered by at most `C₀ * (B + 1) ^ C₁ * ε ^ (1 - b)` balls of radius `ε`
centered in `[0, 1]^b` (and strictly fewer than `B ^ C * ε ^ (1 - b)` balls when `2 ≤ B`).

The proof partitions `[0, 1]^b` into a fine grid of open subcubes of scale `1 / M` with
`M ≈ 2 * b / ε` and splits active cubes into:
- **Type A** (avoiding every nonzero polynomial in the presentation): by intermediate value
  constancy, the whole cube lies in `S`, so volume packing bounds their count by `(2 * b + 4) ^ b`.
- **Type B** (meeting the zero locus of some nonzero polynomial `P ℓ`): squaring `P ℓ`, perturbing
  to general position together with a `1 / (16 * M)` coordinate hyperplane grid via Sard's theorem
  (`PaperLib.MvPolynomial.exists_shift_isInGeneralPosition`), pushing each root slightly inside
  the smooth hypersurface away from the grid hyperplanes, and bounding connected components of the
  hyperplane-cut locus via `PaperLib.MvPolynomial.card_components_sdiff_finset_le` and
  `card_connectedComponents_affineZeroLocus_le`.

## Main declarations

- `MvPolynomial.WeakSignCond`: weak polynomial sign conditions (`≥ 0`, `= 0`, `≤ 0`), with
  `WeakSignCond.eval`, `WeakSignCond.isClosed_setOf_eval`, and
  `WeakSignCond.eval_iff_of_same_strict_sign`.
- `MvPolynomial.IsSemialgebraicOfDegree`: closed semialgebraic sets of total presentation degree at
  most `B`, with closure under unions, intersections, affine pullbacks, unit cubes,
  `TauCeti.IsSemialgebraic`, and `[Nontrivial]` positive/negative witnesses.
- `MvPolynomial.exists_finset_ball_cover_of_isSemialgebraicOfDegree` and
  `MvPolynomial.exists_finset_ball_cover_pow_of_two_le_degree`: Bourgain's ball-covering lemma in
  `Fin b → ℝ` (`1 ≤ b`).
- `MvPolynomial.exists_finset_euclideanBall_cover_of_isSemialgebraicOfDegree` and
  `MvPolynomial.exists_finset_euclideanBall_cover_pow_of_two_le_degree`: Euclidean `L²` ball
  corollaries in `EuclideanSpace ℝ (Fin b)` (`1 ≤ b`).
- `MvPolynomial.not_ball_cover_pow_of_dim_zero`,
  `MvPolynomial.not_ball_cover_pow_of_one_lt_eps`,
  `MvPolynomial.not_ball_cover_pow_of_degree_zero`, and
  `MvPolynomial.not_ball_cover_pow_of_degree_one`: proved under standard Lean axioms, boundary
  sharpness counterexamples.
-/

@[expose] public section

open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff Manifold

namespace MvPolynomial

/-! ### 1. Weak Sign Conditions and Degree-Bounded Semialgebraic Sets -/

section WeakSignAndDegree

/-- Weak polynomial sign condition (`0 ≤ r`, `r = 0`, or `r ≤ 0`) for closed semialgebraic
presentations. -/
inductive WeakSignCond : Type
  | geZero | eqZero | leZero
  deriving DecidableEq, Repr

/-- Evaluation of a `WeakSignCond` on a real number `r`. -/
def WeakSignCond.eval (c : WeakSignCond) (r : ℝ) : Prop :=
  match c with
  | .geZero => 0 ≤ r
  | .eqZero => r = 0
  | .leZero => r ≤ 0

@[simp, grind =]
theorem WeakSignCond.eval_geZero (r : ℝ) : WeakSignCond.geZero.eval r ↔ 0 ≤ r := Iff.rfl

@[simp, grind =]
theorem WeakSignCond.eval_eqZero (r : ℝ) : WeakSignCond.eqZero.eval r ↔ r = 0 := Iff.rfl

@[simp, grind =]
theorem WeakSignCond.eval_leZero (r : ℝ) : WeakSignCond.leZero.eval r ↔ r ≤ 0 := Iff.rfl

/-- Every `WeakSignCond` defines a closed subset of `ℝ`. -/
theorem WeakSignCond.isClosed_setOf_eval (c : WeakSignCond) : IsClosed {r : ℝ | c.eval r} := by
  cases c <;> [exact isClosed_Ici; exact isClosed_singleton; exact isClosed_Iic]

/-- Two real numbers of the same strict sign satisfy the same weak sign conditions. -/
theorem WeakSignCond.eval_iff_of_same_strict_sign (c : WeakSignCond) {a b : ℝ}
    (h : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) : c.eval a ↔ c.eval b := by
  cases c <;> simp only [WeakSignCond.eval] <;>
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

private lemma WeakSignCond.isSemialgebraic_setOf_eval {b : ℕ} (c : WeakSignCond)
    (P : MvPolynomial (Fin b) ℝ) :
    TauCeti.IsSemialgebraic {x : Fin b → ℝ | c.eval (MvPolynomial.eval x P)} := by
  cases c
  · exact TauCeti.isSemialgebraic_eval_nonneg P
  · exact TauCeti.isSemialgebraic_eval_eq_zero P
  · exact TauCeti.isSemialgebraic_eval_nonpos P

/-- A subset `S ⊆ (Fin b → ℝ)` is *closed semialgebraic of presentation degree at most `B`* if it
is a finite union of finite intersections of weak polynomial sign loci `{x | c.eval (eval x P_ℓ)}`
built from `s` polynomials of total degree at most `d` with `s * d ≤ B`. -/
def IsSemialgebraicOfDegree (b B : ℕ) (S : Set (Fin b → ℝ)) : Prop :=
  ∃ (s d k : ℕ) (P : Fin s → MvPolynomial (Fin b) ℝ)
    (clauses : Fin k → Finset (Fin s)) (conds : Fin k → Fin s → WeakSignCond),
    s * d ≤ B ∧ (∀ ℓ : Fin s, (P ℓ).totalDegree ≤ d) ∧
    S = ⋃ j : Fin k, ⋂ ℓ ∈ clauses j, {x : Fin b → ℝ | (conds j ℓ).eval (eval x (P ℓ))}

theorem isSemialgebraicOfDegree_def (b B : ℕ) (S : Set (Fin b → ℝ)) :
    IsSemialgebraicOfDegree b B S ↔
      ∃ (s d k : ℕ) (P : Fin s → MvPolynomial (Fin b) ℝ)
        (clauses : Fin k → Finset (Fin s)) (conds : Fin k → Fin s → WeakSignCond),
        s * d ≤ B ∧ (∀ ℓ : Fin s, (P ℓ).totalDegree ≤ d) ∧
        S = ⋃ j : Fin k, ⋂ ℓ ∈ clauses j, {x : Fin b → ℝ | (conds j ℓ).eval (eval x (P ℓ))} :=
  Iff.rfl

@[simp, grind =]
theorem isSemialgebraicOfDegree_iff (b B : ℕ) (S : Set (Fin b → ℝ)) :
    IsSemialgebraicOfDegree b B S ↔
      ∃ (s d k : ℕ) (P : Fin s → MvPolynomial (Fin b) ℝ)
        (clauses : Fin k → Finset (Fin s)) (conds : Fin k → Fin s → WeakSignCond),
        s * d ≤ B ∧ (∀ ℓ : Fin s, (P ℓ).totalDegree ≤ d) ∧
        S = ⋃ j : Fin k, ⋂ ℓ ∈ clauses j, {x : Fin b → ℝ | (conds j ℓ).eval (eval x (P ℓ))} :=
  Iff.rfl

/-- Monotonicity of `IsSemialgebraicOfDegree` in the degree bound `B`. -/
theorem IsSemialgebraicOfDegree.mono_degree {b B₁ B₂ : ℕ} {S : Set (Fin b → ℝ)}
    (hB : B₁ ≤ B₂) (hS : IsSemialgebraicOfDegree b B₁ S) :
    IsSemialgebraicOfDegree b B₂ S := by
  obtain ⟨s, d, k, P, clauses, conds, hsd, hdeg, hEq⟩ := hS
  exact ⟨s, d, k, P, clauses, conds, hsd.trans hB, hdeg, hEq⟩

/-- Every degree-bounded closed semialgebraic set is closed in `Fin b → ℝ`. -/
theorem IsSemialgebraicOfDegree.isClosed {b B : ℕ} {S : Set (Fin b → ℝ)}
    (hS : IsSemialgebraicOfDegree b B S) : IsClosed S := by
  obtain ⟨s, d, k, P, clauses, conds, -, -, rfl⟩ := hS
  exact isClosed_iUnion_of_finite fun j ↦ isClosed_biInter fun ℓ _ ↦
    (conds j ℓ).isClosed_setOf_eval.preimage (continuous_eval (P ℓ))

/-- Every degree-bounded closed semialgebraic set is Borel measurable in `Fin b → ℝ`. -/
theorem IsSemialgebraicOfDegree.measurableSet {b B : ℕ} {S : Set (Fin b → ℝ)}
    (hS : IsSemialgebraicOfDegree b B S) : MeasurableSet S :=
  hS.isClosed.measurableSet

/-- Every degree-bounded closed semialgebraic set is semialgebraic in the sense of
`TauCeti.IsSemialgebraic`. -/
theorem IsSemialgebraicOfDegree.isSemialgebraic {b B : ℕ} {S : Set (Fin b → ℝ)}
    (hS : IsSemialgebraicOfDegree b B S) : TauCeti.IsSemialgebraic S := by
  obtain ⟨s, d, k, P, clauses, conds, -, -, rfl⟩ := hS
  exact TauCeti.IsSemialgebraic.iUnion fun j ↦
    TauCeti.IsSemialgebraic.biInter (clauses j).finite_toSet fun ℓ _ ↦
      (conds j ℓ).isSemialgebraic_setOf_eval (P ℓ)

/-- The empty set has degree-`0` semialgebraic presentation. -/
theorem isSemialgebraicOfDegree_empty (b : ℕ) :
    IsSemialgebraicOfDegree b 0 (∅ : Set (Fin b → ℝ)) :=
  ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, by simp, fun ℓ ↦ ℓ.elim0, by simp⟩

/-- The full space has degree-`0` semialgebraic presentation. -/
theorem isSemialgebraicOfDegree_univ (b : ℕ) :
    IsSemialgebraicOfDegree b 0 (Set.univ : Set (Fin b → ℝ)) :=
  ⟨0, 0, 1, Fin.elim0, fun _ ↦ ∅, fun _ ℓ ↦ ℓ.elim0, by simp, fun ℓ ↦ ℓ.elim0,
    by ext x; simp⟩

/-- A single polynomial nonnegativity locus `{x | 0 ≤ eval x P}` has presentation degree at most
`P.totalDegree`. -/
theorem isSemialgebraicOfDegree_setOf_ge {b : ℕ} (P : MvPolynomial (Fin b) ℝ) :
    IsSemialgebraicOfDegree b P.totalDegree {x : Fin b → ℝ | 0 ≤ eval x P} :=
  ⟨1, P.totalDegree, 1, fun _ ↦ P, fun _ ↦ Finset.univ, fun _ _ ↦ .geZero,
    by simp, fun _ ↦ le_rfl, by ext x; simp⟩

/-- A single polynomial nonpositivity locus `{x | eval x P ≤ 0}` has presentation degree at most
`P.totalDegree`. -/
theorem isSemialgebraicOfDegree_setOf_le {b : ℕ} (P : MvPolynomial (Fin b) ℝ) :
    IsSemialgebraicOfDegree b P.totalDegree {x : Fin b → ℝ | eval x P ≤ 0} :=
  ⟨1, P.totalDegree, 1, fun _ ↦ P, fun _ ↦ Finset.univ, fun _ _ ↦ .leZero,
    by simp, fun _ ↦ le_rfl, by ext x; simp⟩

/-- A single polynomial zero locus `{x | eval x P = 0}` has presentation degree at most
`P.totalDegree`. -/
theorem isSemialgebraicOfDegree_setOf_eq {b : ℕ} (P : MvPolynomial (Fin b) ℝ) :
    IsSemialgebraicOfDegree b P.totalDegree {x : Fin b → ℝ | eval x P = 0} :=
  ⟨1, P.totalDegree, 1, fun _ ↦ P, fun _ ↦ Finset.univ, fun _ _ ↦ .eqZero,
    by simp, fun _ ↦ le_rfl, by ext x; simp⟩

private lemma IsSemialgebraicOfDegree.exists_normalized {b B : ℕ} {S : Set (Fin b → ℝ)}
    (hS : IsSemialgebraicOfDegree b B S) :
    ∃ (s d k : ℕ) (P : Fin s → MvPolynomial (Fin b) ℝ)
      (clauses : Fin k → Finset (Fin s)) (conds : Fin k → Fin s → WeakSignCond),
      s * d ≤ B ∧ (s = 0 ↔ d = 0) ∧ (∀ ℓ : Fin s, (P ℓ).totalDegree ≤ d) ∧
      S = ⋃ j : Fin k, ⋂ ℓ ∈ clauses j, {x : Fin b → ℝ | (conds j ℓ).eval (eval x (P ℓ))} := by
  classical
  obtain ⟨s, d, k, P, clauses, conds, hsd, hdeg, rfl⟩ := hS
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact ⟨0, 0, k, Fin.elim0, fun _ ↦ ∅, fun _ ℓ ↦ ℓ.elim0, by simp, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun ℓ ↦ ℓ.elim0, by ext x; simp [Finset.eq_empty_of_isEmpty]⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hconst : ∀ ℓ x, eval x (P ℓ) = eval 0 (P ℓ) := fun ℓ x ↦ by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hdeg ℓ))]; simp
    by_cases hne : ∃ j : Fin k, ∀ ℓ ∈ clauses j, (conds j ℓ).eval (eval 0 (P ℓ))
    · refine ⟨0, 0, 1, Fin.elim0, fun _ ↦ ∅, fun _ ℓ ↦ ℓ.elim0, by simp,
        ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun ℓ ↦ ℓ.elim0, ?_⟩
      ext x; simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, Finset.notMem_empty,
        IsEmpty.forall_iff, exists_const, iff_true]
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, fun ℓ hℓ ↦ by simpa [hconst ℓ x] using hj ℓ hℓ⟩
    · refine ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, by simp,
        ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun ℓ ↦ ℓ.elim0, ?_⟩
      ext x; simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, IsEmpty.exists_iff,
        iff_false, not_exists]
      exact fun j h ↦ hne ⟨j, fun ℓ hℓ ↦ by simpa [hconst ℓ x] using h ℓ hℓ⟩
  · exact ⟨s, d, k, P, clauses, conds, hsd, ⟨fun h ↦ by omega, fun h ↦ by omega⟩, hdeg, rfl⟩

private lemma add_mul_max_le {s₁ d₁ s₂ d₂ B₁ B₂ : ℕ}
    (hsd₁ : s₁ * d₁ ≤ B₁) (hsd₂ : s₂ * d₂ ≤ B₂)
    (hnz₁ : s₁ = 0 ↔ d₁ = 0) (hnz₂ : s₂ = 0 ↔ d₂ = 0) :
    (s₁ + s₂) * max d₁ d₂ ≤ B₁ + B₂ + B₁ * B₂ := by
  rcases Nat.eq_zero_or_pos s₁ with rfl | hs₁
  · have hd₁ : d₁ = 0 := hnz₁.mp rfl; subst hd₁; simpa using le_trans hsd₂ (by omega)
  rcases Nat.eq_zero_or_pos s₂ with rfl | hs₂
  · have hd₂ : d₂ = 0 := hnz₂.mp rfl; subst hd₂; simpa using le_trans hsd₁ (by omega)
  have hd₁ : 1 ≤ d₁ := Nat.pos_of_ne_zero (mt hnz₁.mpr (by omega))
  have hd₂ : 1 ≤ d₂ := Nat.pos_of_ne_zero (mt hnz₂.mpr (by omega))
  have hs₁B : s₁ ≤ B₁ := le_trans (Nat.le_mul_of_pos_right s₁ hd₁) hsd₁
  have hs₂B : s₂ ≤ B₂ := le_trans (Nat.le_mul_of_pos_right s₂ hd₂) hsd₂
  have hd₁B : d₁ ≤ B₁ := le_trans (Nat.le_mul_of_pos_left d₁ hs₁) hsd₁
  have hd₂B : d₂ ≤ B₂ := le_trans (Nat.le_mul_of_pos_left d₂ hs₂) hsd₂
  rcases le_total d₁ d₂ with hle | hle
  · rw [max_eq_right hle, add_mul]; have := Nat.mul_le_mul hs₁B hd₂B; omega
  · rw [max_eq_left hle, add_mul]; have := Nat.mul_le_mul hd₁B hs₂B; rw [mul_comm] at this; omega

/-- Finite unions preserve degree-bounded closed semialgebraic sets. -/
theorem IsSemialgebraicOfDegree.union {b B₁ B₂ : ℕ} {S₁ S₂ : Set (Fin b → ℝ)}
    (h₁ : IsSemialgebraicOfDegree b B₁ S₁) (h₂ : IsSemialgebraicOfDegree b B₂ S₂) :
    IsSemialgebraicOfDegree b (B₁ + B₂ + B₁ * B₂) (S₁ ∪ S₂) := by
  obtain ⟨s₁, d₁, k₁, P₁, cl₁, cd₁, hsd₁, hnz₁, hdeg₁, rfl⟩ := h₁.exists_normalized
  obtain ⟨s₂, d₂, k₂, P₂, cl₂, cd₂, hsd₂, hnz₂, hdeg₂, rfl⟩ := h₂.exists_normalized
  let P : Fin (s₁ + s₂) → MvPolynomial (Fin b) ℝ := Fin.addCases P₁ P₂
  let cl : Fin (k₁ + k₂) → Finset (Fin (s₁ + s₂)) :=
    Fin.addCases (fun j₁ ↦ (cl₁ j₁).map (Fin.castAddEmb s₂))
      (fun j₂ ↦ (cl₂ j₂).map (Fin.natAddEmb s₁))
  let cd : Fin (k₁ + k₂) → Fin (s₁ + s₂) → WeakSignCond :=
    Fin.addCases (fun j₁ ↦ Fin.addCases (cd₁ j₁) (fun _ ↦ .eqZero))
      (fun j₂ ↦ Fin.addCases (fun _ ↦ .eqZero) (cd₂ j₂))
  refine ⟨s₁ + s₂, max d₁ d₂, k₁ + k₂, P, cl, cd, add_mul_max_le hsd₁ hsd₂ hnz₁ hnz₂,
    Fin.addCases (fun ℓ₁ ↦ by simpa [P] using (hdeg₁ ℓ₁).trans (le_max_left _ _))
      (fun ℓ₂ ↦ by simpa [P] using (hdeg₂ ℓ₂).trans (le_max_right _ _)), ?_⟩
  ext x; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨j₁, hj₁⟩ | ⟨j₂, hj₂⟩)
    · refine ⟨Fin.castAdd k₂ j₁, fun ℓ hℓ ↦ ?_⟩
      obtain ⟨ℓ₁, hℓ₁, rfl⟩ := by simpa [cl] using hℓ
      simpa [P, cd] using hj₁ ℓ₁ hℓ₁
    · refine ⟨Fin.natAdd k₁ j₂, fun ℓ hℓ ↦ ?_⟩
      obtain ⟨ℓ₂, hℓ₂, rfl⟩ := by simpa [cl] using hℓ
      simpa [P, cd] using hj₂ ℓ₂ hℓ₂
  · rintro ⟨j, hj⟩
    refine Fin.addCases (fun j₁ h ↦ Or.inl ⟨j₁, fun ℓ₁ hℓ₁ ↦ ?_⟩)
      (fun j₂ h ↦ Or.inr ⟨j₂, fun ℓ₂ hℓ₂ ↦ ?_⟩) j hj
    · simpa [P, cd] using h (Fin.castAdd s₂ ℓ₁) (by simp [cl, hℓ₁])
    · simpa [P, cd] using h (Fin.natAdd s₁ ℓ₂) (by simp [cl, hℓ₂])

/-- Finite intersections preserve degree-bounded closed semialgebraic sets. -/
theorem IsSemialgebraicOfDegree.inter {b B₁ B₂ : ℕ} {S₁ S₂ : Set (Fin b → ℝ)}
    (h₁ : IsSemialgebraicOfDegree b B₁ S₁) (h₂ : IsSemialgebraicOfDegree b B₂ S₂) :
    IsSemialgebraicOfDegree b (B₁ + B₂ + B₁ * B₂) (S₁ ∩ S₂) := by
  obtain ⟨s₁, d₁, k₁, P₁, cl₁, cd₁, hsd₁, hnz₁, hdeg₁, rfl⟩ := h₁.exists_normalized
  obtain ⟨s₂, d₂, k₂, P₂, cl₂, cd₂, hsd₂, hnz₂, hdeg₂, rfl⟩ := h₂.exists_normalized
  let P : Fin (s₁ + s₂) → MvPolynomial (Fin b) ℝ := Fin.addCases P₁ P₂
  let cl : Fin (k₁ * k₂) → Finset (Fin (s₁ + s₂)) := fun j ↦
    (cl₁ (finProdFinEquiv.symm j).1).map (Fin.castAddEmb s₂) ∪
      (cl₂ (finProdFinEquiv.symm j).2).map (Fin.natAddEmb s₁)
  let cd : Fin (k₁ * k₂) → Fin (s₁ + s₂) → WeakSignCond := fun j ↦
    Fin.addCases (cd₁ (finProdFinEquiv.symm j).1) (cd₂ (finProdFinEquiv.symm j).2)
  refine ⟨s₁ + s₂, max d₁ d₂, k₁ * k₂, P, cl, cd, add_mul_max_le hsd₁ hsd₂ hnz₁ hnz₂,
    Fin.addCases (fun ℓ₁ ↦ by simpa [P] using (hdeg₁ ℓ₁).trans (le_max_left _ _))
      (fun ℓ₂ ↦ by simpa [P] using (hdeg₂ ℓ₂).trans (le_max_right _ _)), ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
    refine ⟨finProdFinEquiv (j₁, j₂), fun ℓ hℓ ↦ ?_⟩
    simp only [cl, Equiv.symm_apply_apply, Finset.mem_union, Finset.mem_map,
      Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hℓ
    rcases hℓ with ⟨ℓ₁, hℓ₁, rfl⟩ | ⟨ℓ₂, hℓ₂, rfl⟩
    · simpa only [P, cd, Equiv.symm_apply_apply, Fin.addCases_left] using hj₁ ℓ₁ hℓ₁
    · simpa only [P, cd, Equiv.symm_apply_apply, Fin.addCases_right] using hj₂ ℓ₂ hℓ₂
  · rintro ⟨j, hj⟩
    exact ⟨⟨(finProdFinEquiv.symm j).1, fun ℓ₁ hℓ₁ ↦ by
        simpa [P, cd] using hj (Fin.castAdd s₂ ℓ₁)
          (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨ℓ₁, hℓ₁, rfl⟩))⟩,
      ⟨(finProdFinEquiv.symm j).2, fun ℓ₂ hℓ₂ ↦ by
        simpa [P, cd] using hj (Fin.natAdd s₁ ℓ₂)
          (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ℓ₂, hℓ₂, rfl⟩))⟩⟩

private lemma totalDegree_bind₁_le_of_le_one {b b' : ℕ} (g : Fin b' → MvPolynomial (Fin b) ℝ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial (Fin b') ℝ) :
    (bind₁ g p).totalDegree ≤ p.totalDegree := by
  have hsum : bind₁ g p = ∑ m ∈ p.support, bind₁ g (monomial m (p.coeff m)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [MvPolynomial.bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  change (∏ i ∈ m.support, g i ^ m i).totalDegree ≤ p.totalDegree
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, ((g i) ^ m i).totalDegree
      ≤ ∑ i ∈ m.support, m i * (g i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ totalDegree_pow (g i) (m i)
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ ↦ by have := hg i; nlinarith
    _ ≤ p.totalDegree := le_totalDegree hm

/-- Pulling back under an affine map `x ↦ A *ᵥ x + v` preserves `IsSemialgebraicOfDegree`. -/
theorem IsSemialgebraicOfDegree.preimage_affine {b b' B : ℕ}
    (A : Matrix (Fin b') (Fin b) ℝ) (v : Fin b' → ℝ) {S : Set (Fin b' → ℝ)}
    (hS : IsSemialgebraicOfDegree b' B S) :
    IsSemialgebraicOfDegree b B ((fun x : Fin b → ℝ ↦ A.mulVec x + v) ⁻¹' S) := by
  obtain ⟨s, d, k, P, clauses, conds, hsd, hdeg, rfl⟩ := hS
  let g : Fin b' → MvPolynomial (Fin b) ℝ := fun i ↦ (∑ j : Fin b, C (A i j) * X j) + C (v i)
  have hg_deg : ∀ i, (g i).totalDegree ≤ 1 := fun i ↦ (totalDegree_add _ _).trans <|
    max_le ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ ↦
      (totalDegree_mul _ _).trans (by simp))) (by simp)
  have heval : ∀ (p : MvPolynomial (Fin b') ℝ) (x : Fin b → ℝ),
      eval x (bind₁ g p) = eval (A.mulVec x + v) p := fun p x ↦ by
    have h' : eval x (bind₁ g p) = eval (fun i ↦ eval x (g i)) p := by
      simpa [coe_aeval_eq_eval] using MvPolynomial.aeval_bind₁ x g p
    rw [h']; congr 2; funext i; simp [g, Matrix.mulVec, dotProduct]
  refine ⟨s, d, k, fun ℓ ↦ bind₁ g (P ℓ), clauses, conds, hsd,
    fun ℓ ↦ (totalDegree_bind₁_le_of_le_one g hg_deg (P ℓ)).trans (hdeg ℓ), ?_⟩
  ext x; simp [heval]

/-- The unit cube `[0, 1]^b` has a degree-`(2 * b)` closed semialgebraic presentation. -/
theorem isSemialgebraicOfDegree_unitCube (b : ℕ) :
    IsSemialgebraicOfDegree b (2 * b) (Set.univ.pi fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) := by
  let P : Fin (2 * b) → MvPolynomial (Fin b) ℝ := fun ℓ ↦
    if h : ℓ.1 < b then X ⟨ℓ.1, h⟩ else X ⟨ℓ.1 - b, by omega⟩ - 1
  let conds : Fin 1 → Fin (2 * b) → WeakSignCond := fun _ ℓ ↦
    if ℓ.1 < b then .geZero else .leZero
  refine ⟨2 * b, 1, 1, P, fun _ ↦ Finset.univ, conds, by simp, fun ℓ ↦ ?_, ?_⟩
  · dsimp only [P]; split_ifs
    · simp
    · exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  · ext x
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, Set.mem_iUnion,
      Set.mem_iInter, Finset.mem_univ, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨0, fun ℓ ↦ ?_⟩, fun ⟨_, hx⟩ i ↦ ?_⟩
    · dsimp only [P, conds]; split_ifs with h
      · simpa using (hx ⟨ℓ.1, h⟩).1
      · simpa [sub_nonpos] using (hx ⟨ℓ.1 - b, by omega⟩).2
    · have h1 := hx ⟨i.1, by omega⟩
      have h2 := hx ⟨i.1 + b, by omega⟩
      have hlt : i.1 < b := i.2
      have hge : ¬ (i.1 + b < b) := by omega
      simp only [P, conds, hlt, hge, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel,
        WeakSignCond.eval_geZero, WeakSignCond.eval_leZero, map_sub, eval_X, map_one,
        sub_nonpos] at h1 h2
      exact ⟨h1, h2⟩

/-- Positive `[Nontrivial]` witness: the unit interval `[0, 1]` in `Fin 1 → ℝ` satisfies
`IsSemialgebraicOfDegree 1 2`. -/
theorem isSemialgebraicOfDegree_unitCube_one :
    IsSemialgebraicOfDegree 1 2 (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) :=
  isSemialgebraicOfDegree_unitCube 1

/-- Negative `[Nontrivial]` witness: the discrete integer lattice in `Fin 1 → ℝ` has infinitely
many connected components and therefore fails `IsSemialgebraicOfDegree 1 B` for every `B : ℕ`. -/
theorem not_isSemialgebraicOfDegree_range_int (B : ℕ) :
    ¬ IsSemialgebraicOfDegree 1 B (Set.range fun n : ℤ ↦ fun _ : Fin 1 ↦ (n : ℝ)) := by
  intro hS
  let S : Set (Fin 1 → ℝ) := Set.range fun n : ℤ ↦ fun _ : Fin 1 ↦ (n : ℝ)
  let f : ℤ → Set (Fin 1 → ℝ) := fun n ↦ connectedComponentIn S (fun _ ↦ (n : ℝ))
  have hf_inj : Function.Injective f := by
    intro m n hEq
    let xn : Fin 1 → ℝ := fun _ ↦ (n : ℝ)
    have hxm_n : (fun _ : Fin 1 ↦ (m : ℝ)) ∈ connectedComponentIn S xn := by
      have h1 : (fun _ : Fin 1 ↦ (m : ℝ)) ∈ f m := mem_connectedComponentIn ⟨m, rfl⟩
      rwa [hEq] at h1
    let U : Set (Fin 1 → ℝ) := {x | x 0 < (n : ℝ) + 1 / 2} ∩ {x | (n : ℝ) - 1 / 2 < x 0}
    have hpre : (Subtype.val : S → Fin 1 → ℝ) ⁻¹' U = {⟨xn, ⟨n, rfl⟩⟩} := by
      ext ⟨x, ⟨k, rfl⟩⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, U, xn]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by
        rw [h]; exact ⟨by simp only [Set.mem_ofPred_eq]; linarith,
          by simp only [Set.mem_ofPred_eq]; linarith⟩⟩
      have hk1 : (k : ℝ) < (n : ℝ) + 1 / 2 := h1
      have hk2 : (n : ℝ) - 1 / 2 < (k : ℝ) := h2
      have hlt1 : k < n + 1 := by
        exact_mod_cast (by push_cast; linarith : (k : ℝ) < ((n + 1 : ℤ) : ℝ))
      have hlt2 : n - 1 < k := by
        exact_mod_cast (by push_cast; linarith : ((n - 1 : ℤ) : ℝ) < (k : ℝ))
      have hkn : k = n := by omega
      subst hkn; rfl
    have hclopen : IsClopen ({⟨xn, ⟨n, rfl⟩⟩} : Set S) :=
      ⟨isClosed_singleton, hpre ▸ ((isOpen_lt (continuous_apply 0) continuous_const).inter
        (isOpen_lt continuous_const (continuous_apply 0))).preimage continuous_subtype_val⟩
    rw [connectedComponentIn_eq_image (⟨n, rfl⟩ : xn ∈ S)] at hxm_n
    obtain ⟨y, hy, hyEq⟩ := hxm_n
    have h0 : (n : ℝ) = (m : ℝ) := by
      have := Set.mem_singleton_iff.mp (hclopen.connectedComponent_subset (Set.mem_singleton _) hy)
      simpa [xn, this] using congrFun hyEq 0
    exact_mod_cast h0.symm
  have _ : Finite ℤ := (Set.finite_range_iff hf_inj).mp <|
    hS.isSemialgebraic.finite_image_connectedComponentIn.subset (by
      rintro _ ⟨n, rfl⟩; exact ⟨fun _ ↦ (n : ℝ), ⟨n, rfl⟩, rfl⟩)
  exact not_finite ℤ

end WeakSignAndDegree

/-! ### 2. Perturbation and Manifold Avoidance Helpers -/

section PerturbationHelpers

private def connectedComponentsEquivOfHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := Quotient.lift (fun x ↦ (e x : ConnectedComponents Y)) fun a b h ↦ by
    rw [ConnectedComponents.coe_eq_coe]
    exact (connectedComponent_eq
      (e.continuous.image_connectedComponent_subset b ⟨a, h ▸ mem_connectedComponent, rfl⟩)).symm
  invFun := Quotient.lift (fun y ↦ (e.symm y : ConnectedComponents X)) fun a b h ↦ by
    rw [ConnectedComponents.coe_eq_coe]
    exact (connectedComponent_eq
      (e.symm.continuous.image_connectedComponent_subset b
        ⟨a, h ▸ mem_connectedComponent, rfl⟩)).symm
  left_inv c := Quotient.inductionOn' c fun x ↦
    congrArg ConnectedComponents.mk (e.symm_apply_apply x)
  right_inv c := Quotient.inductionOn' c fun y ↦
    congrArg ConnectedComponents.mk (e.apply_symm_apply y)

private lemma exists_eval_ne_zero_in_ball {b : ℕ} {p : MvPolynomial (Fin b) ℝ} (hp : p ≠ 0)
    (x : Fin b → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Metric.ball x r, eval y p ≠ 0 := by
  by_contra h; push Not at h
  have hsub : (Set.univ.pi fun i : Fin b ↦ Set.Ioo (x i - r) (x i + r)) ⊆ Metric.ball x r :=
    fun y hy ↦ by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      exact fun i ↦ by
        have hi := hy i (Set.mem_univ i); rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hpos : 0 < volume (Set.univ.pi fun i : Fin b ↦ Set.Ioo (x i - r) (x i + r)) := by
    rw [volume_pi_pi]
    exact CanonicallyOrderedAdd.prod_pos.mpr fun _ _ ↦ by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hle : volume (Set.univ.pi fun i : Fin b ↦ Set.Ioo (x i - r) (x i + r)) ≤
      volume {y : Fin b → ℝ | eval y p = 0} := measure_mono (hsub.trans fun y hy ↦ h y hy)
  rw [p.volume_setOfPred_eval_eq_zero hp] at hle
  exact hpos.ne' (le_antisymm hle bot_le)

private lemma exists_forall_linearForm_ne_zero {d : ℕ} (S : Finset ((Fin d → ℝ) →L[ℝ] ℝ))
    (hS : ∀ ℓ ∈ S, ℓ ≠ 0) : ∃ v : Fin d → ℝ, ∀ ℓ ∈ S, ℓ v ≠ 0 := by
  have hnull : volume (⋃ ℓ ∈ (S : Set ((Fin d → ℝ) →L[ℝ] ℝ)),
      (LinearMap.ker (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) : Set (Fin d → ℝ))) = 0 := by
    rw [measure_biUnion_null_iff S.countable_toSet]
    exact fun ℓ hℓ ↦ Measure.addHaar_submodule volume _ fun htop ↦
      hS ℓ hℓ (ContinuousLinearMap.ext fun v ↦
        (htop.symm ▸ Submodule.mem_top : v ∈ LinearMap.ker (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ)))
  have hdiff : (Set.univ \ ⋃ ℓ ∈ (S : Set ((Fin d → ℝ) →L[ℝ] ℝ)),
      (LinearMap.ker (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) : Set (Fin d → ℝ))).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact (NeZero.ne (volume : Measure (Fin d → ℝ)))
      (Measure.measure_univ_eq_zero.mp (measure_mono_null h hnull))
  obtain ⟨v, -, hv⟩ := hdiff
  exact ⟨v, fun ℓ hℓ h0 ↦ hv (Set.mem_biUnion hℓ h0)⟩

private lemma exists_nonzero_on_curve_right {h : ℝ → ℝ} {d : ℝ} (h0 : h 0 = 0)
    (hd : HasDerivAt h d 0) (hne : d ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, h t ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    (hd.tendsto_slope_zero (Metric.ball_mem_nhds d (half_pos (abs_pos.mpr hne))))
  refine ⟨δ, hδ_pos, fun t ht ht0 ↦ ?_⟩
  have hslope := hδ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2,
    ht.1.ne'⟩
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, zero_add, h0, ht0, sub_self, smul_zero,
    zero_sub, abs_neg] at hslope
  linarith [abs_pos.mpr hne]

private lemma exists_mem_affineZeroLocus_avoiding_hyperplanes {b m : ℕ} (hb : 1 ≤ b)
    {Q' : MvPolynomial (Fin b) ℝ} {L' : Fin m → MvPolynomial (Fin b) ℝ}
    (hgp : PaperLib.MvPolynomial.IsInGeneralPosition (Fin.cons Q' L')) {x₀ : Fin b → ℝ} {r : ℝ}
    {z₀ : Fin b → ℝ} (hz₀_ball : z₀ ∈ Metric.ball x₀ r) (hz₀_eq : eval z₀ Q' = 0) :
    ∃ z' ∈ Metric.ball x₀ r, eval z' Q' = 0 ∧ ∀ i : Fin m, eval z' (L' i) ≠ 0 := by
  classical
  let F' : Fin (m + 1) → MvPolynomial (Fin b) ℝ := Fin.cons Q' L'
  rcases Nat.eq_or_lt_of_le hb with rfl | hb_ge2
  · refine ⟨z₀, hz₀_ball, hz₀_eq, fun i hi ↦ ?_⟩
    let S : Finset (Fin (m + 1)) := {0, i.succ}
    have hz₀_S : z₀ ∈ TauCeti.affineZeroLocus (fun j : S ↦ F' j.1) :=
      TauCeti.mem_affineZeroLocus.mpr fun ⟨j, hj⟩ ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hj1
        · exact hz₀_eq
        · have hj_eq : j = i.succ := Finset.mem_singleton.mp hj1; subst hj_eq; exact hi
    have hsurj : Function.Surjective
        (TauCeti.jacobiMatrixAt (fun j : S ↦ F' j.1) z₀).mulVecLin := hgp.surjective S hz₀_S
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    have hcard : S.card = 2 := Finset.card_pair (Fin.succ_ne_zero i).symm
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at hle
    omega
  · let q0 : Fin 1 → MvPolynomial (Fin b) ℝ := fun _ ↦ Q'
    let M_Q : Set (Fin b → ℝ) := TauCeti.affineZeroLocus q0
    have hp0 : ∀ x ∈ M_Q, Function.Surjective (TauCeti.jacobiMatrixAt q0 x).mulVec :=
      fun x hx y ↦ by
      have hx' : x ∈ TauCeti.affineZeroLocus (fun j : ({0} : Finset (Fin (m + 1))) ↦ F' j.1) :=
        TauCeti.mem_affineZeroLocus.mpr fun ⟨j, hj⟩ ↦ by
          have hj0 : j = 0 := Finset.mem_singleton.mp hj; subst hj0
          exact (TauCeti.mem_affineZeroLocus.mp hx) 0
      obtain ⟨w, hw⟩ := hgp.surjective ({0} : Finset (Fin (m + 1))) hx' (fun _ ↦ y 0)
      exact ⟨w, funext fun j ↦ by
        simpa [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, q0, F', Fin.eq_zero j] using
          congrFun hw ⟨0, Finset.mem_singleton_self 0⟩⟩
    let d_M : ℕ := Fintype.card (Fin b) - Fintype.card (Fin 1)
    let _ := TauCeti.affineZeroLocusChartedSpace hp0
    have _ : IsManifold 𝓘(ℝ, Fin d_M → ℝ) 2 M_Q := TauCeti.isManifold_affineZeroLocus hp0 2
    let p₀ : M_Q := ⟨z₀, TauCeti.mem_affineZeroLocus.mpr fun _ ↦ hz₀_eq⟩
    let φ := chartAt (Fin d_M → ℝ) p₀
    have hp₀_src : p₀ ∈ φ.source := mem_chart_source _ p₀
    have hval_c2 : ContMDiff 𝓘(ℝ, Fin d_M → ℝ) 𝓘(ℝ, Fin b → ℝ) 2
        (Subtype.val : M_Q → Fin b → ℝ) := TauCeti.contMDiff_coe_affineZeroLocus hp0 2
    let g : Fin m → (Fin d_M → ℝ) → ℝ := fun i u ↦ eval (φ.symm u).1 (L' i)
    have hg_diff : ∀ i : Fin m, DifferentiableAt ℝ (g i) (φ p₀) := fun i ↦ by
      have hLi_c2 : ContDiff ℝ 2 (fun z : Fin b → ℝ ↦ eval z (L' i)) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).contDiff.comp
          ((TauCeti.analyticOnNhd_eval_family (fun _ : Unit ↦ L' i)).contDiff (n := (2 : ℕ)))
      have h2 := (contMDiffAt_iff.mp ((hLi_c2.contMDiff.comp hval_c2) p₀)).2
      rw [modelWithCornersSelf_coe, Set.range_id] at h2
      exact (h2.contDiffAt Filter.univ_mem).differentiableAt two_ne_zero
    let bad : Finset (Fin m) := Finset.univ.filter fun i ↦ eval z₀ (L' i) = 0
    have hbad_ne : ∀ i ∈ bad, fderiv ℝ (g i) (φ p₀) ≠ 0 := fun i hi hzero ↦ by
      have hi0 : eval z₀ (L' i) = 0 := (Finset.mem_filter.mp hi).2
      let S' : Finset (Fin (m + 1)) := {0, i.succ}
      have hz₀_S' : z₀ ∈ TauCeti.affineZeroLocus (fun j : S' ↦ F' j.1) :=
        TauCeti.mem_affineZeroLocus.mpr fun ⟨j, hj⟩ ↦ by
          rcases Finset.mem_insert.mp hj with rfl | hj1
          · exact hz₀_eq
          · have hj_eq : j = i.succ := Finset.mem_singleton.mp hj1; subst hj_eq; exact hi0
      obtain ⟨w, hw⟩ := hgp.surjective S' hz₀_S' (fun j : S' ↦ if j.1 = 0 then 0 else 1)
      have hw_ker : w ∈ LinearMap.ker (TauCeti.jacobiMatrixAt q0 z₀).mulVecLin := by
        rw [LinearMap.mem_ker]; ext k
        simpa [Matrix.mulVec, dotProduct, q0, F', TauCeti.jacobiMatrixAt_apply] using
          congrFun hw ⟨0, Finset.mem_insert_self 0 _⟩
      have hw_Li : ∑ j : Fin b, eval z₀ (pderiv j (L' i)) * w j = 1 := by
        simpa [Fin.succ_ne_zero i, Matrix.mulVec, dotProduct, F',
          TauCeti.jacobiMatrixAt_apply] using
            congrFun hw ⟨i.succ, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      obtain ⟨v, hv⟩ : w ∈ (mfderiv 𝓘(ℝ, Fin d_M → ℝ) 𝓘(ℝ, Fin b → ℝ)
          (Subtype.val : M_Q → Fin b → ℝ) p₀).range :=
        (TauCeti.range_mfderiv_coe_affineZeroLocus hp0 p₀).symm ▸ hw_ker
      have hmf_eq : mfderiv 𝓘(ℝ, Fin d_M → ℝ) 𝓘(ℝ, ℝ) (fun y : M_Q ↦ eval y.1 (L' i)) p₀ = 0 := by
        rw [← TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero,
          TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero]
        exact hzero
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin d_M → ℝ)) (I' := 𝓘(ℝ, Fin b → ℝ))
        (I'' := 𝓘(ℝ, ℝ)) p₀ (((L' i).hasFDerivAt_eval z₀).differentiableAt.mdifferentiableAt)
        ((hval_c2 p₀).mdifferentiableAt two_ne_zero)
      have h1 := congrArg (fun L ↦ NormedSpace.fromTangentSpace (eval z₀ (L' i)) (L v)) hcomp
      change NormedSpace.fromTangentSpace (eval z₀ (L' i))
          ((mfderiv 𝓘(ℝ, Fin d_M → ℝ) 𝓘(ℝ, ℝ) (fun y : M_Q ↦ eval y.1 (L' i)) p₀) v) = _ at h1
      rw [hmf_eq, zero_apply, map_zero, ContinuousLinearMap.comp_apply,
        mfderiv_eq_fderiv, ((L' i).hasFDerivAt_eval z₀).fderiv] at h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1
      rw [show NormedSpace.fromTangentSpace z₀ ((mfderiv 𝓘(ℝ, Fin d_M → ℝ) 𝓘(ℝ, Fin b → ℝ)
        (Subtype.val : M_Q → Fin b → ℝ) p₀) v) = w from hv] at h1
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul] at h1
      exact zero_ne_one (h1.trans hw_Li)
    obtain ⟨v₀, hv₀⟩ := exists_forall_linearForm_ne_zero (bad.image fun i ↦ fderiv ℝ (g i) (φ p₀))
      (fun ℓ hℓ ↦ let ⟨i, hi, hEq⟩ := Finset.mem_image.mp hℓ; hEq ▸ hbad_ne i hi)
    let γ : ℝ → Fin d_M → ℝ := fun t ↦ φ p₀ + t • v₀
    have hγ0 : γ 0 = φ p₀ := by simp [γ]
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ_deriv : HasDerivAt γ v₀ 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add (φ p₀)
    have hball_cont : ContinuousAt (fun t : ℝ ↦ (φ.symm (γ t)).1) 0 :=
      (show ContinuousAt (fun u : Fin d_M → ℝ ↦ (φ.symm u).1) (γ 0) by
        rw [hγ0]; exact continuous_subtype_val.continuousAt.comp
          (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (φ.map_source hp₀_src)))).comp
        hγ_cont.continuousAt
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp (hball_cont.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by simpa [γ, φ.left_inv hp₀_src] using hz₀_ball)))
    have hi_exists : ∀ i : Fin m, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, g i (γ t) ≠ 0 := fun i ↦ by
      by_cases hi : i ∈ bad
      · have hgi0 : g i (γ 0) = 0 := by
          simpa [g, hγ0, φ.left_inv hp₀_src] using (Finset.mem_filter.mp hi).2
        have hfd : HasFDerivAt (g i) (fderiv ℝ (g i) (φ p₀)) (γ 0) := by
          rw [hγ0]; exact (hg_diff i).hasFDerivAt
        have hderiv : HasDerivAt (fun t ↦ g i (γ t)) ((fderiv ℝ (g i) (φ p₀)) v₀) 0 :=
          hfd.comp_hasDerivAt 0 hγ_deriv
        exact exists_nonzero_on_curve_right hgi0 hderiv (hv₀ _ (Finset.mem_image_of_mem _ hi))
      · have hgi_cont : ContinuousAt (fun t ↦ g i (γ t)) 0 :=
          (show ContinuousAt (g i) (γ 0) by rw [hγ0]; exact (hg_diff i).continuousAt).comp
            hγ_cont.continuousAt
        obtain ⟨δi, hδi_pos, hδi⟩ := Metric.mem_nhds_iff.mp (hgi_cont.preimage_mem_nhds
          (isOpen_compl_singleton.mem_nhds (by simpa [g, hγ0, φ.left_inv hp₀_src, bad] using hi)))
        exact ⟨δi, hδi_pos, fun t ht ↦
          hδi (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2)⟩
    choose δ_fn hδ_pos hδ_ne using hi_exists
    let δ_all : ℝ := if hm : (Finset.univ : Finset (Fin m)).Nonempty then
      min δ₂ ((Finset.univ : Finset (Fin m)).inf' hm δ_fn) else δ₂
    have hδ_all_pos : 0 < δ_all := by
      dsimp only [δ_all]; split_ifs with hm
      · exact lt_min hδ₂_pos ((Finset.lt_inf'_iff hm).mpr fun i _ ↦ hδ_pos i)
      · exact hδ₂_pos
    let t₀ : ℝ := δ_all / 2
    have ht₀_pos : 0 < t₀ := half_pos hδ_all_pos
    have ht₀_lt : t₀ < δ_all := half_lt_self hδ_all_pos
    have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      dsimp only [δ_all] at ht₀_lt; split_ifs at ht₀_lt
      · exact lt_of_lt_of_le ht₀_lt (min_le_left _ _)
      · exact ht₀_lt
    refine ⟨(φ.symm (γ t₀)).1, hδ₂ ht₀_ball, (TauCeti.mem_affineZeroLocus.mp (φ.symm (γ t₀)).2) 0,
      fun i ↦ hδ_ne i t₀ ⟨ht₀_pos, ?_⟩⟩
    have hm : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [δ_all] at ht₀_lt
    have hEq : (if h : (Finset.univ : Finset (Fin m)).Nonempty then
        min δ₂ ((Finset.univ : Finset (Fin m)).inf' h δ_fn) else δ₂) =
        min δ₂ ((Finset.univ : Finset (Fin m)).inf' hm δ_fn) := by simp [hm]
    rw [hEq] at ht₀_lt
    exact lt_of_lt_of_le ht₀_lt ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))

end PerturbationHelpers

/-! ### 3. Bourgain's Ball-Covering Lemma -/

section BallCovering

private lemma card_components_cut_hyperplanes_le {b m D : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hD : 1 ≤ D)
    {Q' : MvPolynomial (Fin b) ℝ} {L' : Fin m → MvPolynomial (Fin b) ℝ}
    (hQ'_deg : Q'.totalDegree ≤ D) (hL'_deg : ∀ idx : Fin m, (L' idx).totalDegree ≤ D)
    (hgp : PaperLib.MvPolynomial.IsInGeneralPosition (Fin.cons Q' L')) :
    Nat.card (ConnectedComponents
      (({x : Fin b → ℝ | eval x Q' = 0} ∩ ⋂ idx : Fin m, {x | eval x (L' idx) ≠ 0}) :
        Set (Fin b → ℝ))) ≤
      b * m ^ (b - 1) * D ^ (2 * b) := by
  classical
  let F' : Fin (m + 1) → MvPolynomial (Fin b) ℝ := Fin.cons Q' L'
  let S0 : Finset (Fin (m + 1)) := {0}
  let T0 : Finset (Fin (m + 1)) := Finset.univ.erase 0
  have hcut := PaperLib.MvPolynomial.card_components_sdiff_finset_le hgp T0 S0
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 _))
  have hZ_eq : TauCeti.affineZeroLocus (fun i : S0 ↦ F' i.1) ∩
      ⋂ i ∈ T0, {x : Fin b → ℝ | eval x (F' i) ≠ 0} =
      {x : Fin b → ℝ | eval x Q' = 0} ∩ ⋂ idx : Fin m, {x | eval x (L' idx) ≠ 0} := by
    ext x
    simp only [Set.mem_inter_iff, TauCeti.mem_affineZeroLocus, Subtype.forall, Finset.mem_singleton,
      Set.mem_iInter, Finset.mem_erase, Set.mem_ofPred_eq, S0, T0]
    refine ⟨fun ⟨hS, hT⟩ ↦ ⟨hS 0 rfl, fun idx ↦
        hT idx.succ ⟨Fin.succ_ne_zero idx, Finset.mem_univ _⟩⟩,
      fun ⟨hQ0, hL0⟩ ↦ ⟨fun i hi ↦ hi ▸ hQ0, fun i ⟨hne, _⟩ ↦ ?_⟩⟩
    obtain ⟨idx, rfl⟩ := Fin.exists_succ_eq.mpr hne; exact hL0 idx
  rw [hZ_eq] at hcut
  have hterm_le : ∀ R ∈ T0.powerset,
      Nat.card (ConnectedComponents
        (TauCeti.affineZeroLocus (fun i : (S0 ∪ R : Finset (Fin (m + 1))) ↦ F' i.1))) ≤
        if R.card ≤ b - 1 then D ^ (2 * b) else 0 := by
    intro R hR
    have h0_notMem : (0 : Fin (m + 1)) ∉ R := fun h ↦
      Finset.ne_of_mem_erase (Finset.mem_powerset.mp hR h) rfl
    split_ifs with hRcard
    · let A := S0 ∪ R
      let e : A ≃ Fin A.card := (Fintype.equivFin A).trans (finCongr (Fintype.card_coe A))
      let qA : Fin A.card → MvPolynomial (Fin b) ℝ := fun k ↦ F' (e.symm k).1
      have hset : TauCeti.affineZeroLocus (fun i : A ↦ F' i.1) = TauCeti.affineZeroLocus qA := by
        ext x; simp only [TauCeti.mem_affineZeroLocus, qA]
        exact ⟨fun h k ↦ h (e.symm k), fun h i ↦ by simpa using h (e i)⟩
      have hqA_deg : ∀ k : Fin A.card, (qA k).totalDegree ≤ D := fun k ↦ by
        rcases Fin.eq_zero_or_eq_succ (e.symm k).1 with h0 | ⟨idx, hidx⟩
        · simpa [qA, F', h0] using hQ'_deg
        · simpa [qA, F', hidx] using hL'_deg idx
      have hjac : ∀ x ∈ TauCeti.affineZeroLocus qA,
          Function.Surjective (TauCeti.jacobiMatrixAt qA x).mulVec := fun x hx y ↦ by
        obtain ⟨v, hv⟩ := hgp A x (hset.symm ▸ hx) (fun i ↦ y (e i))
        refine ⟨v, funext fun k ↦ ?_⟩
        simpa only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, qA,
          Equiv.apply_symm_apply] using congrFun hv (e.symm k)
      have hAcard : A.card ≤ b := by
        have h1 : (S0 ∪ R).card = 1 + R.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr h0_notMem),
            Finset.card_singleton]
        change (S0 ∪ R).card ≤ b; omega
      rw [Nat.card_congr (connectedComponentsEquivOfHomeomorph (Homeomorph.setCongr hset))]
      exact (card_connectedComponents_affineZeroLocus_le hD hqA_deg hjac).trans
        (Nat.pow_le_pow_right hD (by omega))
    · have hempty : IsEmpty (TauCeti.affineZeroLocus
          (fun i : (S0 ∪ R : Finset (Fin (m + 1))) ↦ F' i.1)) :=
        ⟨fun ⟨x, hx⟩ ↦ by
          have hsurj : Function.Surjective
              (TauCeti.jacobiMatrixAt (fun i : (S0 ∪ R : Finset (Fin (m + 1))) ↦ F' i.1)
                x).mulVecLin := hgp.surjective (S0 ∪ R) hx
          have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
          simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at hle
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr h0_notMem),
            Finset.card_singleton] at hle
          omega⟩
      have _ : IsEmpty (ConnectedComponents (TauCeti.affineZeroLocus
          (fun i : (S0 ∪ R : Finset (Fin (m + 1))) ↦ F' i.1))) :=
        ⟨fun C ↦ let ⟨x, _⟩ := ConnectedComponents.surjective_coe C; hempty.false x⟩
      exact (Nat.card_eq_zero.mpr (Or.inl ‹_›)).le
  have hsub : T0.powerset.filter (fun R ↦ R.card ≤ b - 1) =
      (Finset.range b).biUnion (fun j ↦ T0.powersetCard j) := by
    ext R; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun ⟨hRT, hRc⟩ ↦ ⟨R.card, by omega, hRT, rfl⟩,
      fun ⟨j, hj, hRT, hjEq⟩ ↦ ⟨hRT, by omega⟩⟩
  have hcount : (T0.powerset.filter (fun R ↦ R.card ≤ b - 1)).card ≤ b * m ^ (b - 1) := by
    rw [hsub]
    calc ((Finset.range b).biUnion (fun j ↦ T0.powersetCard j)).card
        ≤ ∑ j ∈ Finset.range b, (T0.powersetCard j).card := Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range b, T0.card.choose j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.card_powersetCard j T0
      _ ≤ ∑ _j ∈ Finset.range b, m ^ (b - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hT0 : T0.card = m := by simp [T0, Finset.card_erase_of_mem (Finset.mem_univ _)]
          have hjb : j ≤ b - 1 := by have := Finset.mem_range.mp hj; omega
          rw [hT0]
          exact (Nat.choose_le_pow m j).trans (Nat.pow_le_pow_right hm hjb)
      _ = b * m ^ (b - 1) := by simp [Finset.sum_const, smul_eq_mul]
  calc Nat.card (ConnectedComponents
          (({x : Fin b → ℝ | eval x Q' = 0} ∩ ⋂ idx : Fin m, {x | eval x (L' idx) ≠ 0}) :
            Set (Fin b → ℝ)))
      ≤ ∑ R ∈ T0.powerset, Nat.card (ConnectedComponents
          (TauCeti.affineZeroLocus (fun i : (S0 ∪ R : Finset (Fin (m + 1))) ↦ F' i.1))) := hcut
    _ ≤ ∑ R ∈ T0.powerset, if R.card ≤ b - 1 then D ^ (2 * b) else 0 := Finset.sum_le_sum hterm_le
    _ = (T0.powerset.filter (fun R ↦ R.card ≤ b - 1)).card * D ^ (2 * b) := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ b * m ^ (b - 1) * D ^ (2 * b) := Nat.mul_le_mul_right _ hcount

private lemma card_typeB_cube_le {b d M : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) (hM : 4 ≤ M)
    (P : MvPolynomial (Fin b) ℝ) (hP_ne : P ≠ 0) (hP_deg : P.totalDegree ≤ d)
    (U_cube : (Fin b → Fin M) → Set (Fin b → ℝ))
    (hU_sub : ∀ u, U_cube u ⊆
      Set.univ.pi fun i ↦ Set.Ioo (((u i : ℝ) - 1 / 4) / M) (((u i : ℝ) + 5 / 4) / M))
    (TypeB : Finset (Fin b → Fin M))
    (hTypeB : ∀ u ∈ TypeB, ∃ x ∈ U_cube u, eval x P = 0) :
    TypeB.card ≤ 5 ^ b * b * (b * (16 * M + 33)) ^ (b - 1) * (2 * d) ^ (2 * b) := by
  classical
  by_cases hne : TypeB.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let Q : MvPolynomial (Fin b) ℝ := P ^ 2
  have hQ_deg : Q.totalDegree ≤ 2 * d := (totalDegree_pow P 2).trans (by nlinarith)
  have hpick_x : ∀ u : TypeB, ∃ x ∈ U_cube u.1, eval x Q = 0 := fun u ↦ by
    obtain ⟨x, hxU, hx0⟩ := hTypeB u.1 u.2; exact ⟨x, hxU, by simp [Q, hx0]⟩
  choose x_u hx_u_mem hx_u_eq using hpick_x
  have hpick_y : ∀ u : TypeB,
      ∃ y ∈ Metric.ball (x_u u) (1 / (8 * (M : ℝ))), 0 < eval y Q := fun u ↦ by
    obtain ⟨y, hy_ball, hy_ne⟩ :=
      exists_eval_ne_zero_in_ball hP_ne (x_u u) (by positivity : (0 : ℝ) < 1 / (8 * (M : ℝ)))
    exact ⟨y, hy_ball, by simpa [Q] using sq_pos_of_ne_zero hy_ne⟩
  choose y_u hy_u_ball hy_u_pos using hpick_y
  obtain ⟨u₀, -, hu₀_min⟩ := Finset.exists_min_image Finset.univ (fun u : TypeB ↦ eval (y_u u) Q)
    ⟨⟨hne.choose, hne.choose_spec⟩, Finset.mem_univ _⟩
  let η₀ : ℝ := eval (y_u u₀) Q / 2
  have hη₀_pos : 0 < η₀ := half_pos (hy_u_pos u₀)
  have hη₀_le : ∀ u : TypeB, 2 * η₀ ≤ eval (y_u u) Q := fun u ↦ by
    linarith [hu₀_min u (Finset.mem_univ u), show 2 * η₀ = eval (y_u u₀) Q from by ring]
  let K : ℕ := 16 * M + 33
  let gridVal : Fin K → ℝ := fun k ↦ ((k : ℝ) - 16) / (16 * (M : ℝ))
  let L_grid : Fin (b * K) → MvPolynomial (Fin b) ℝ := fun idx ↦
    X (finProdFinEquiv.symm idx).1 - C (gridVal (finProdFinEquiv.symm idx).2)
  let F : Fin (b * K + 1) → MvPolynomial (Fin b) ℝ := Fin.cons (Q - C (η₀ / 2)) L_grid
  let η : ℝ := min (η₀ / 4) (1 / (64 * (M : ℝ)))
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  obtain ⟨δ, hδ_lt, hgp⟩ := PaperLib.MvPolynomial.exists_shift_isInGeneralPosition F hη_pos
  let F' : Fin (b * K + 1) → MvPolynomial (Fin b) ℝ := fun i ↦ F i - C (δ i)
  let Q' : MvPolynomial (Fin b) ℝ := F' 0
  let L' : Fin (b * K) → MvPolynomial (Fin b) ℝ := fun idx ↦ F' idx.succ
  have hF'_eq : F' = Fin.cons Q' L' := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  have hQ'_deg : Q'.totalDegree ≤ 2 * d :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le hQ_deg (by simp)))
      (by simp))
  have hL'_deg : ∀ idx : Fin (b * K), (L' idx).totalDegree ≤ 2 * d := fun idx ↦
    (totalDegree_sub _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le (by simp; omega) (by simp))) (by simp))
  have hδ0_lt : |δ 0| < η₀ / 4 := (hδ_lt 0).trans_le (min_le_left _ _)
  have hδL_lt : ∀ idx : Fin (b * K), |δ idx.succ| < 1 / (64 * (M : ℝ)) := fun idx ↦
    (hδ_lt idx.succ).trans_le (min_le_right _ _)
  have hz_pick : ∀ u : TypeB, ∃ z ∈ Metric.ball (x_u u) (1 / (4 * (M : ℝ))),
      eval z Q' = 0 ∧ ∀ idx : Fin (b * K), eval z (L' idx) ≠ 0 := fun u ↦ by
    let seg : ℝ → Fin b → ℝ := fun t ↦ (1 - t) • x_u u + t • y_u u
    have hseg_cont : Continuous (fun t : ℝ ↦ eval (seg t) Q') := (continuous_eval Q').comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hseg0 : eval (seg 0) Q' < 0 := by
      have h0 : eval (seg 0) Q' = eval (x_u u) Q - η₀ / 2 - δ 0 := by
        simp [seg, Q', F', F, map_sub, eval_C]
      rw [h0, hx_u_eq u]; linarith [(abs_lt.mp hδ0_lt).1]
    have hseg1 : 0 < eval (seg 1) Q' := by
      have h1 : eval (seg 1) Q' = eval (y_u u) Q - η₀ / 2 - δ 0 := by
        simp [seg, Q', F', F, map_sub, eval_C]
      rw [h1]; linarith [hη₀_le u, (abs_lt.mp hδ0_lt).2]
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hseg_cont.continuousOn ⟨hseg0.le, hseg1.le⟩
    have hseg_ball : seg t ∈ Metric.ball (x_u u) (1 / (8 * (M : ℝ))) := by
      simpa [seg] using convex_ball (x_u u) (1 / (8 * (M : ℝ)))
        (Metric.mem_ball_self (by positivity)) (hy_u_ball u) (sub_nonneg.mpr ht.2) ht.1
        (sub_add_cancel 1 t)
    exact exists_mem_affineZeroLocus_avoiding_hyperplanes hb (hF'_eq ▸ hgp)
      (Metric.ball_subset_ball (one_div_le_one_div_of_le (by linarith) (by linarith)) hseg_ball) htz
  choose z_u hz_u_ball hz_u_Q hz_u_L using hz_pick
  let Z_open : Set (Fin b → ℝ) :=
    {x | eval x Q' = 0} ∩ ⋂ idx : Fin (b * K), {x | eval x (L' idx) ≠ 0}
  have hz_mem_Z : ∀ u : TypeB, z_u u ∈ Z_open := fun u ↦
    ⟨hz_u_Q u, Set.mem_iInter.mpr fun idx ↦ hz_u_L u idx⟩
  let gShift : Fin b → Fin K → ℝ := fun i k ↦ gridVal k + δ (finProdFinEquiv (i, k)).succ
  have hgShift_eval : ∀ (i : Fin b) (k : Fin K) (x : Fin b → ℝ),
      eval x (L' (finProdFinEquiv (i, k))) = x i - gShift i k := fun i k x ↦ by
    simp only [L', F', F, Fin.cons_succ, L_grid, Equiv.symm_apply_apply, map_sub, eval_X, eval_C,
      gShift]; ring
  have hz_coord_bounds : ∀ (u : TypeB) (i : Fin b),
      ((u.1 i : ℝ) - 1 / 2) / (M : ℝ) < z_u u i ∧
        z_u u i < ((u.1 i : ℝ) + 3 / 2) / (M : ℝ) := fun u i ↦ by
    have hxu := hU_sub u.1 (hx_u_mem u) i (Set.mem_univ i)
    have hdist : |z_u u i - x_u u i| < 1 / (4 * (M : ℝ)) := by
      simpa [Real.dist_eq] using
        (dist_pi_lt_iff (by positivity : (0 : ℝ) < 1 / (4 * (M : ℝ)))).mp (hz_u_ball u) i
    have hL : ((u.1 i : ℝ) - 1 / 2) / (M : ℝ) =
        ((u.1 i : ℝ) - 1 / 4) / (M : ℝ) - 1 / (4 * (M : ℝ)) := by ring
    have hR : ((u.1 i : ℝ) + 3 / 2) / (M : ℝ) =
        ((u.1 i : ℝ) + 5 / 4) / (M : ℝ) + 1 / (4 * (M : ℝ)) := by ring
    exact ⟨by linarith [hxu.1, (abs_lt.mp hdist).1], by linarith [hxu.2, (abs_lt.mp hdist).2]⟩
  have hz_dist_in_cc : ∀ {u₁ u₂ : TypeB},
      connectedComponentIn Z_open (z_u u₁) = connectedComponentIn Z_open (z_u u₂) →
      ∀ i : Fin b, |z_u u₁ i - z_u u₂ i| < 1 / (8 * (M : ℝ)) := fun {u₁ u₂} hcc i ↦ by
    let C := connectedComponentIn Z_open (z_u u₁)
    have h1_mem : z_u u₁ ∈ C := mem_connectedComponentIn (hz_mem_Z u₁)
    have h2_mem : z_u u₂ ∈ C := by
      change z_u u₂ ∈ connectedComponentIn Z_open (z_u u₁)
      rw [hcc]; exact mem_connectedComponentIn (hz_mem_Z u₂)
    have hC_ne : ∀ k : Fin K, ∀ z ∈ C, z i ≠ gShift i k := fun k z hz hEq ↦ by
      have h0 : eval z (L' (finProdFinEquiv (i, k))) ≠ 0 :=
        (Set.mem_iInter.mp (connectedComponentIn_subset Z_open (z_u u₁) hz).2)
          (finProdFinEquiv (i, k))
      rw [hgShift_eval, hEq, sub_self] at h0; exact h0 rfl
    have hsign_same : ∀ k : Fin K, z_u u₁ i < gShift i k ↔ z_u u₂ i < gShift i k := fun k ↦ by
      have hcont : ContinuousOn (fun z : Fin b → ℝ ↦ z i - gShift i k) C :=
        ((continuous_apply i).sub continuous_const).continuousOn
      constructor <;> intro hlt <;> by_contra hge
      · obtain ⟨z, hzC, hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value h1_mem h2_mem
          hcont (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith [not_lt.mp hge]⟩)
        exact hC_ne k z hzC (sub_eq_zero.mp hz0)
      · obtain ⟨z, hzC, hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value h2_mem h1_mem
          hcont (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith [not_lt.mp hge]⟩)
        exact hC_ne k z hzC (sub_eq_zero.mp hz0)
    have hlow : gShift i ⟨0, by omega⟩ < z_u u₁ i := by
      have h0 := (hz_coord_bounds u₁ i).1
      have hδ0 := (abs_lt.mp (hδL_lt (finProdFinEquiv (i, ⟨0, by omega⟩)))).2
      have hgrid0 : gridVal ⟨0, by omega⟩ = -1 / (M : ℝ) := by simp [gridVal]; ring
      have hle : (-1 + 1 / 64) / (M : ℝ) ≤ ((u₁.1 i : ℝ) - 1 / 2) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (u₁.1 i)]) hM_pos.le
      have heq : -1 / (M : ℝ) + 1 / (64 * (M : ℝ)) = (-1 + 1 / 64) / (M : ℝ) := by ring
      dsimp only [gShift]; rw [hgrid0]; linarith
    have hhigh : z_u u₁ i < gShift i ⟨16 * M + 32, by omega⟩ := by
      have h1 := (hz_coord_bounds u₁ i).2
      have hδ1 := (abs_lt.mp (hδL_lt (finProdFinEquiv (i, ⟨16 * M + 32, by omega⟩)))).1
      have hgrid1 : gridVal ⟨16 * M + 32, by omega⟩ = ((M : ℝ) + 1) / (M : ℝ) := by
        simp [gridVal]; field_simp [hM_pos.ne']; ring
      have hu1 : (u₁.1 i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (u₁.1 i).2
      have hle : ((u₁.1 i : ℝ) + 3 / 2) / (M : ℝ) ≤ ((M : ℝ) + 1 - 1 / 64) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hM_pos.le
      have heq : ((M : ℝ) + 1 - 1 / 64) / (M : ℝ) = ((M : ℝ) + 1) / (M : ℝ) - 1 / (64 * (M : ℝ)) :=
        by ring
      dsimp only [gShift]; rw [hgrid1]; linarith
    let S_above : Finset (Fin K) := Finset.univ.filter fun k ↦ z_u u₁ i < gShift i k
    have hS_ne : S_above.Nonempty :=
      ⟨⟨16 * M + 32, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhigh⟩⟩
    let k₂ : Fin K := S_above.min' hS_ne
    have hk₂_gt : z_u u₁ i < gShift i k₂ := (Finset.mem_filter.mp (S_above.min'_mem hS_ne)).2
    have hk₂_pos : 0 < k₂.1 := by
      by_contra h0; have hk₂0 : k₂ = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hk₂0] at hk₂_gt; linarith
    let k₁ : Fin K := ⟨k₂.1 - 1, by omega⟩
    have hk₁_lt : gShift i k₁ < z_u u₁ i := by
      have hnot : k₁ ∉ S_above := fun h ↦ by
        have hle : k₂ ≤ k₁ := S_above.min'_le k₁ h; change k₂.1 ≤ k₂.1 - 1 at hle; omega
      exact lt_of_le_of_ne (by simpa [S_above] using hnot) (hC_ne k₁ (z_u u₁) h1_mem).symm
    have hk₁_lt₂ : gShift i k₁ < z_u u₂ i := by
      by_contra hle
      exact absurd ((hsign_same k₁).mpr (lt_of_le_of_ne (not_lt.mp hle) (hC_ne k₁ (z_u u₂) h2_mem)))
        (not_lt.mpr hk₁_lt.le)
    have hk₂_gt₂ : z_u u₂ i < gShift i k₂ := (hsign_same k₂).mp hk₂_gt
    have hgap : gShift i k₂ - gShift i k₁ < 1 / (8 * (M : ℝ)) := by
      have hgrid : gridVal k₂ - gridVal k₁ = 1 / (16 * (M : ℝ)) := by
        dsimp only [gridVal]
        have hk' : (k₂ : ℝ) = (k₁ : ℝ) + 1 := by
          exact_mod_cast (by dsimp [k₁]; omega : k₂.1 = k₁.1 + 1)
        rw [← sub_div, hk']; ring
      have h1 := (abs_lt.mp (hδL_lt (finProdFinEquiv (i, k₁)))).1
      have h2 := (abs_lt.mp (hδL_lt (finProdFinEquiv (i, k₂)))).2
      have : 1 / (8 * (M : ℝ)) - (1 / (16 * (M : ℝ)) + 1 / (64 * (M : ℝ)) + 1 / (64 * (M : ℝ))) =
          1 / (32 * (M : ℝ)) := by ring
      dsimp only [gShift]; linarith [show (0 : ℝ) < 1 / (32 * (M : ℝ)) from by positivity]
    rw [abs_lt]; constructor <;> linarith
  let ψ : TypeB → ConnectedComponents Z_open := fun u ↦ ConnectedComponents.mk ⟨z_u u, hz_mem_Z u⟩
  have hfiber : ∀ C : ConnectedComponents Z_open,
      (Finset.univ.filter fun u : TypeB ↦ ψ u = C).card ≤ 5 ^ b := fun C ↦ by
    let fib := Finset.univ.filter fun u : TypeB ↦ ψ u = C
    change fib.card ≤ 5 ^ b
    by_cases hfib : fib.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hfib, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨u₀, hu₀⟩ := hfib
    have hψ_u₀ : ψ u₀ = C := (Finset.mem_filter.mp hu₀).2
    have hdiff_int : ∀ (u : fib) (i : Fin b),
        -2 ≤ (u.1.1 i : ℤ) - (u₀.1 i : ℤ) ∧ (u.1.1 i : ℤ) - (u₀.1 i : ℤ) ≤ 2 := fun u i ↦ by
      have hcc := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (hz_mem_Z u.1) (hz_mem_Z u₀)).mp ((Finset.mem_filter.mp u.2).2.trans hψ_u₀.symm)
      have hdist := abs_lt.mp (hz_dist_in_cc hcc i)
      have hb1 := hz_coord_bounds u.1 i; have hb0 := hz_coord_bounds u₀ i
      have hlo := mul_lt_mul_of_pos_right (show ((u₀.1 i : ℝ) - 1 / 2) / (M : ℝ) -
          ((u.1.1 i : ℝ) + 3 / 2) / (M : ℝ) < 1 / (8 * (M : ℝ)) by linarith) hM_pos
      have hhi := mul_lt_mul_of_pos_right (show ((u.1.1 i : ℝ) - 1 / 2) / (M : ℝ) -
          ((u₀.1 i : ℝ) + 3 / 2) / (M : ℝ) < 1 / (8 * (M : ℝ)) by linarith) hM_pos
      field_simp [hM_pos.ne'] at hlo hhi
      have hgt3 : -3 < (u.1.1 i : ℤ) - (u₀.1 i : ℤ) := by
        exact_mod_cast
          (by push_cast; linarith : ((-3 : ℤ) : ℝ) < ((u.1.1 i : ℤ) - (u₀.1 i : ℤ) : ℝ))
      have hlt3 : (u.1.1 i : ℤ) - (u₀.1 i : ℤ) < 3 := by
        exact_mod_cast
          (by push_cast; linarith : ((u.1.1 i : ℤ) - (u₀.1 i : ℤ) : ℝ) < ((3 : ℤ) : ℝ))
      omega
    let enc : fib → (Fin b → Fin 5) := fun u i ↦
      ⟨((u.1.1 i : ℤ) - (u₀.1 i : ℤ) + 2).toNat, by have := hdiff_int u i; omega⟩
    have henc_inj : Function.Injective enc := fun u₁ u₂ hEq ↦ by
      apply Subtype.ext; apply Subtype.ext; funext i
      have h1 : (((u₁.1.1 i : ℤ) - (u₀.1 i : ℤ) + 2).toNat : ℤ) =
          (((u₂.1.1 i : ℤ) - (u₀.1 i : ℤ) + 2).toNat : ℤ) :=
        congrArg Nat.cast (congrArg Fin.val (congrFun hEq i))
      rw [Int.toNat_of_nonneg (by have := hdiff_int u₁ i; omega),
        Int.toNat_of_nonneg (by have := hdiff_int u₂ i; omega)] at h1
      exact Fin.ext (by omega)
    calc fib.card = Fintype.card fib := (Fintype.card_coe fib).symm
      _ ≤ Fintype.card (Fin b → Fin 5) := Fintype.card_le_of_injective enc henc_inj
      _ = 5 ^ b := by simp
  have hZ_fin : Finite (ConnectedComponents Z_open) := by
    have hZ_sa : TauCeti.IsSemialgebraic Z_open :=
      (TauCeti.isSemialgebraic_eval_eq_zero Q').inter
        (TauCeti.IsSemialgebraic.iInter fun idx ↦ TauCeti.isSemialgebraic_eval_ne_zero (L' idx))
    let j : ConnectedComponents Z_open → Set (Fin b → ℝ) :=
      fun C ↦ connectedComponentIn Z_open (Quotient.out C).val
    have hj : Function.Injective j := fun C D hCD ↦
      (Quotient.out_eq' C).symm.trans
        (((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
          (Quotient.out C).property (Quotient.out D).property).2 hCD).trans (Quotient.out_eq' D))
    exact (Set.finite_range_iff hj).mp <| hZ_sa.finite_image_connectedComponentIn.subset <| by
      rintro _ ⟨C, rfl⟩; exact ⟨(Quotient.out C).val, (Quotient.out C).property, rfl⟩
  let _ : Fintype (ConnectedComponents Z_open) := Fintype.ofFinite _
  have hTypeB_card : TypeB.card ≤ 5 ^ b * Nat.card (ConnectedComponents Z_open) := by
    have hsum : (Finset.univ : Finset TypeB).card =
        ∑ C : ConnectedComponents Z_open, (Finset.univ.filter fun u : TypeB ↦ ψ u = C).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u; simp
      · intro C₁ _ C₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc TypeB.card = ∑ C : ConnectedComponents Z_open,
            (Finset.univ.filter fun u : TypeB ↦ ψ u = C).card :=
          (Fintype.card_coe TypeB).symm.trans hsum
      _ ≤ ∑ _C : ConnectedComponents Z_open, 5 ^ b := Finset.sum_le_sum fun C _ ↦ hfiber C
      _ = 5 ^ b * Nat.card (ConnectedComponents Z_open) := by
          rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
  have hcomp := card_components_cut_hyperplanes_le hb (Nat.mul_pos hb (by omega))
    (by omega : 1 ≤ 2 * d) hQ'_deg hL'_deg (hF'_eq ▸ hgp)
  calc TypeB.card ≤ 5 ^ b * Nat.card (ConnectedComponents Z_open) := hTypeB_card
    _ ≤ 5 ^ b * (b * (b * K) ^ (b - 1) * (2 * d) ^ (2 * b)) := Nat.mul_le_mul_left _ hcomp
    _ = 5 ^ b * b * (b * (16 * M + 33)) ^ (b - 1) * (2 * d) ^ (2 * b) := by dsimp only [K]; ring

private lemma coeff_mul_add_one_pow_lt_pow {C₀ C₁ B : ℕ} (hB : 2 ≤ B) :
    (C₀ : ℝ) * ((B : ℝ) + 1) ^ C₁ < (B : ℝ) ^ (C₀ + 2 * C₁) := by
  have hC₀_lt : (C₀ : ℝ) < (B : ℝ) ^ C₀ := by
    exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 2)).trans_le (Nat.pow_le_pow_left hB C₀)
  have hB1_le : (B : ℝ) + 1 ≤ (B : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    nlinarith
  calc (C₀ : ℝ) * ((B : ℝ) + 1) ^ C₁
      < (B : ℝ) ^ C₀ * ((B : ℝ) + 1) ^ C₁ := mul_lt_mul_of_pos_right hC₀_lt (by positivity)
    _ ≤ (B : ℝ) ^ C₀ * ((B : ℝ) ^ 2) ^ C₁ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB1_le C₁) (by positivity)
    _ = (B : ℝ) ^ (C₀ + 2 * C₁) := by rw [← pow_mul, ← pow_add]

private lemma card_grid_cube_subset_le {b M : ℕ} (hM_pos : (0 : ℝ) < (M : ℝ))
    {S : Set (Fin b → ℝ)} {ε : ℝ} (hε_pos : 0 < ε) (hS_vol : volume S ≤ ENNReal.ofReal (ε ^ b))
    {A : Finset (Fin b → Fin M)}
    (hA : ∀ u ∈ A, (Set.univ.pi fun i ↦
      Set.Ioo ((u i : ℝ) / (M : ℝ)) (((u i : ℝ) + 1) / (M : ℝ))) ⊆ S) :
    (A.card : ℝ) ≤ (ε * (M : ℝ)) ^ b := by
  let C_cube : (Fin b → Fin M) → Set (Fin b → ℝ) := fun u ↦
    Set.univ.pi fun i ↦ Set.Ioo ((u i : ℝ) / (M : ℝ)) (((u i : ℝ) + 1) / (M : ℝ))
  have hC_disj : Pairwise (Function.onFun Disjoint C_cube) := fun u₁ u₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    have ⟨i, hi⟩ : ∃ i : Fin b, u₁ i ≠ u₂ i := by by_contra h; push Not at h; exact hne (funext h)
    have h1 := hx₁ i (Set.mem_univ i); have h2 := hx₂ i (Set.mem_univ i)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have : ((u₁ i : ℝ) + 1) / (M : ℝ) ≤ (u₂ i : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hM_pos.le
      linarith [h1.2, h2.1]
    · have : ((u₂ i : ℝ) + 1) / (M : ℝ) ≤ (u₁ i : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hM_pos.le
      linarith [h2.2, h1.1]
  have hC_vol : ∀ u, volume (C_cube u) = ENNReal.ofReal ((1 / (M : ℝ)) ^ b) := fun u ↦ by
    rw [volume_pi_pi]
    have hfac : ∀ i : Fin b,
        volume (Set.Ioo ((u i : ℝ) / (M : ℝ)) (((u i : ℝ) + 1) / (M : ℝ))) =
          ENNReal.ofReal (1 / (M : ℝ)) := fun i ↦ by rw [Real.volume_Ioo]; congr 1; ring
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity)]
  have hvol_le : (A.card : ENNReal) * ENNReal.ofReal ((1 / (M : ℝ)) ^ b) ≤ ENNReal.ofReal (ε ^ b) :=
    calc (A.card : ENNReal) * ENNReal.ofReal ((1 / (M : ℝ)) ^ b)
        = ∑ u ∈ A, volume (C_cube u) := by
          rw [Finset.sum_congr rfl fun u _ ↦ hC_vol u, Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ u ∈ A, C_cube u) :=
          (measure_biUnion_finset (fun u₁ _ u₂ _ h ↦ hC_disj h)
            (fun _ _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).symm
      _ ≤ volume S := measure_mono (Set.iUnion₂_subset hA)
      _ ≤ ENNReal.ofReal (ε ^ b) := hS_vol
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hε_pos.le b)).mp hvol_le
  have hcancel : (1 / (M : ℝ)) ^ b * (M : ℝ) ^ b = 1 := by
    rw [← mul_pow, one_div_mul_cancel hM_pos.ne', one_pow]
  calc (A.card : ℝ) = ((A.card : ℝ) * (1 / (M : ℝ)) ^ b) * (M : ℝ) ^ b := by
        rw [mul_assoc, hcancel, mul_one]
    _ ≤ ε ^ b * (M : ℝ) ^ b := mul_le_mul_of_nonneg_right hreal (pow_nonneg hM_pos.le b)
    _ = (ε * (M : ℝ)) ^ b := by rw [mul_pow]

private lemma exists_finset_l2Ball_cover_of_isSemialgebraicOfDegree (b : ℕ) (hb : 1 ≤ b) :
    ∃ C₀ C₁ : ℕ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {B : ℕ} {S : Set (Fin b → ℝ)} {ε : ℝ},
        S ⊆ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) →
        IsSemialgebraicOfDegree b B S →
        0 < ε → ε ≤ 1 →
        MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ b) →
        ∃ T : Finset (Fin b → ℝ),
          (∀ c ∈ T, c ∈ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)) ∧
          S ⊆ (⋃ c ∈ T, {x : Fin b → ℝ |
            dist (WithLp.toLp 2 x) (WithLp.toLp 2 c) < ε}) ∧
          (T.card : ℝ) ≤ (C₀ : ℝ) * ((B : ℝ) + 1) ^ C₁ * ε ^ (1 - (b : ℝ)) := by
  classical
  let C₀ : ℕ := (2 * b + 4) ^ b + 5 ^ b * b * (32 * b ^ 2 + 97 * b) ^ (b - 1) * 4 ^ b
  let C₁ : ℕ := 2 * b + 1
  refine ⟨C₀, C₁, Nat.add_pos_left (pow_pos (by omega) b) _, by omega, ?_⟩
  intro B S ε hS_cube hS_deg hε_pos hε_le hS_vol
  obtain ⟨s, d, k, P, clauses, conds, hsd, hdeg, hS_eq⟩ := hS_deg
  let M : ℕ := Nat.ceil (2 * (b : ℝ) / ε) + 3
  have hM_ge4 : 4 ≤ M := by
    have := Nat.ceil_pos.mpr (by positivity : (0 : ℝ) < 2 * (b : ℝ) / ε); omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_gt : 2 * (b : ℝ) / ε < (M : ℝ) := by
    have h1 := Nat.le_ceil (2 * (b : ℝ) / ε)
    have h2 : (M : ℝ) = (Nat.ceil (2 * (b : ℝ) / ε) : ℝ) + 3 := by dsimp [M]; push_cast; rfl
    linarith
  have hεM_lt : ε * (M : ℝ) < 2 * (b : ℝ) + 4 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * (b : ℝ) / ε)
    have h2 : (M : ℝ) = (Nat.ceil (2 * (b : ℝ) / ε) : ℝ) + 3 := by dsimp [M]; push_cast; rfl
    calc ε * (M : ℝ) < ε * (2 * (b : ℝ) / ε + 4) := mul_lt_mul_of_pos_left (by linarith) hε_pos
      _ = 2 * (b : ℝ) + 4 * ε := by field_simp [hε_pos.ne']
      _ ≤ 2 * (b : ℝ) + 4 := by linarith
  let c : (Fin b → Fin M) → (Fin b → ℝ) := fun u i ↦ ((u i : ℝ) + 1 / 2) / (M : ℝ)
  let C_cube : (Fin b → Fin M) → Set (Fin b → ℝ) := fun u ↦
    Set.univ.pi fun i ↦ Set.Ioo ((u i : ℝ) / (M : ℝ)) (((u i : ℝ) + 1) / (M : ℝ))
  let U_cube : (Fin b → Fin M) → Set (Fin b → ℝ) := fun u ↦
    Set.univ.pi fun i ↦ Set.Ioo (((u i : ℝ) - 1 / 4) / (M : ℝ)) (((u i : ℝ) + 5 / 4) / (M : ℝ))
  have hc_mem : ∀ u, c u ∈ Set.univ.pi (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) := fun u i _ ↦ by
    have hiM : (u i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (u i).2
    exact ⟨by positivity, (div_le_one hM_pos).mpr (by linarith)⟩
  have hC_sub_U : ∀ u, C_cube u ⊆ U_cube u := fun u x hx i _ ↦ by
    have hxi := hx i (Set.mem_univ i)
    exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hM_pos.le) hxi.1,
      lt_of_lt_of_le hxi.2 (div_le_div_of_nonneg_right (by linarith) hM_pos.le)⟩
  have hU_ball : ∀ u, U_cube u ⊆ {x : Fin b → ℝ |
      dist (WithLp.toLp 2 x) (WithLp.toLp 2 (c u)) < ε} := fun u x hx ↦ by
    rw [Set.mem_ofPred_eq, dist_eq_norm, PiLp.norm_eq_of_L2]
    have hcoord : ∀ i : Fin b, ‖x i - c u i‖ ^ 2 < (2 / (M : ℝ)) ^ 2 := fun i ↦ by
      have hxi := hx i (Set.mem_univ i)
      have habs : |x i - c u i| < 2 / (M : ℝ) := by
        rw [abs_lt]; dsimp only [c]
        have hL : ((u i : ℝ) - 1 / 4) / (M : ℝ) - ((u i : ℝ) + 1 / 2) / (M : ℝ) =
            -(3 / 4) / (M : ℝ) := by ring
        have hR : ((u i : ℝ) + 5 / 4) / (M : ℝ) - ((u i : ℝ) + 1 / 2) / (M : ℝ) =
            (3 / 4) / (M : ℝ) := by ring
        have hlt : (3 / 4) / (M : ℝ) < 2 / (M : ℝ) := div_lt_div_of_pos_right (by norm_num) hM_pos
        have hneg : -(3 / 4) / (M : ℝ) = -((3 / 4) / (M : ℝ)) := neg_div (M : ℝ) (3 / 4)
        exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      simpa [Real.norm_eq_abs] using sq_lt_sq' (by linarith [abs_nonneg (x i - c u i)]) habs
    have hsum_lt : ∑ i : Fin b, ‖(WithLp.toLp 2 x - WithLp.toLp 2 (c u)).ofLp i‖ ^ 2 <
        (b : ℝ) * (2 / (M : ℝ)) ^ 2 := by
      have _ : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
      exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
        hcoord i).trans_eq (by simp)
    have hsqrt_le : Real.sqrt ((b : ℝ) * (2 / (M : ℝ)) ^ 2) ≤ ε := by
      rw [Real.sqrt_mul (Nat.cast_nonneg b), Real.sqrt_sq (by positivity)]
      have hsqrt_b : Real.sqrt (b : ℝ) ≤ (b : ℝ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg b)]
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) b
      have h2b : (b : ℝ) * (2 / (M : ℝ)) < ε := by
        have h1 : 2 * (b : ℝ) < ε * (M : ℝ) :=
          ((div_lt_iff₀ hε_pos).mp hM_gt).trans_eq (mul_comm _ _)
        have h2 : 2 * (b : ℝ) / (M : ℝ) < ε := (div_lt_iff₀ hM_pos).mpr h1
        linarith [show (b : ℝ) * (2 / (M : ℝ)) = 2 * (b : ℝ) / (M : ℝ) from by ring]
      exact (mul_le_mul_of_nonneg_right hsqrt_b (by positivity)).trans h2b.le
    exact (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt).trans_le hsqrt_le
  have hcover_cube : Set.univ.pi (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) ⊆
      ⋃ u : Fin b → Fin M, U_cube u := fun x hx ↦ by
    have hx_coord : ∀ i : Fin b, ∃ k : Fin M,
        ((k : ℝ) - 1 / 4) / (M : ℝ) < x i ∧ x i < ((k : ℝ) + 5 / 4) / (M : ℝ) := fun i ↦ by
      have hxi : 0 ≤ x i ∧ x i ≤ 1 := hx i (Set.mem_univ i)
      by_cases hlt : Nat.floor (x i * (M : ℝ)) < M
      · refine ⟨⟨Nat.floor (x i * (M : ℝ)), hlt⟩,
          lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith) hM_pos)
            ((div_le_iff₀ hM_pos).mpr (Nat.floor_le (mul_nonneg hxi.1 hM_pos.le))),
          lt_of_lt_of_le ((lt_div_iff₀ hM_pos).mpr (Nat.lt_floor_add_one (x i * (M : ℝ))))
            (div_le_div_of_nonneg_right (by linarith) hM_pos.le)⟩
      · have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
        have hM_le : (M : ℝ) ≤ x i * (M : ℝ) :=
          (Nat.cast_le.mpr (Nat.le_of_not_lt hlt)).trans
            (Nat.floor_le (mul_nonneg hxi.1 hM_pos.le))
        have hxi1 : 1 ≤ x i :=
          (mul_le_mul_iff_left₀ hM_pos).mp (by linarith : 1 * (M : ℝ) ≤ x i * (M : ℝ))
        refine ⟨⟨M - 1, by omega⟩, ?_, ?_⟩
        · rw [show (((M - 1 : ℕ) : ℝ) - 1 / 4) / (M : ℝ) = ((M : ℝ) - 5 / 4) / (M : ℝ) by
            rw [hcast]; ring]
          exact ((div_lt_one hM_pos).mpr (by linarith)).trans_le hxi1
        · rw [show (((M - 1 : ℕ) : ℝ) + 5 / 4) / (M : ℝ) = ((M : ℝ) + 1 / 4) / (M : ℝ) by
            rw [hcast]; ring]
          exact hxi.2.trans_lt ((one_lt_div hM_pos).mpr (by linarith))
    choose u hu using hx_coord; exact Set.mem_iUnion.mpr ⟨u, fun i _ ↦ hu i⟩
  let Active : Finset (Fin b → Fin M) := Finset.univ.filter fun u ↦ (U_cube u ∩ S).Nonempty
  let T : Finset (Fin b → ℝ) := Active.image c
  refine ⟨T, fun a ha ↦ ?_, fun x hxS ↦ ?_, ?_⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ha; exact hc_mem u
  · obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (hcover_cube (hS_cube hxS))
    exact Set.mem_iUnion₂.mpr ⟨c u,
      Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨x, hu, hxS⟩⟩),
      hU_ball u hu⟩
  · let nz : Finset (Fin s) := Finset.univ.filter fun ℓ ↦ P ℓ ≠ 0
    let TypeA : Finset (Fin b → Fin M) :=
      Active.filter fun u ↦ ∀ ℓ ∈ nz, ∀ x ∈ U_cube u, eval x (P ℓ) ≠ 0
    let TypeB : Fin s → Finset (Fin b → Fin M) :=
      fun ℓ ↦ Active.filter fun u ↦ ∃ x ∈ U_cube u, eval x (P ℓ) = 0
    have hsplit : Active ⊆ TypeA ∪ nz.biUnion TypeB := fun u hu ↦ by
      by_cases hA : ∀ ℓ ∈ nz, ∀ x ∈ U_cube u, eval x (P ℓ) ≠ 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hA⟩)
      · push Not at hA; obtain ⟨ℓ, hℓ, x, hxU, hx0⟩ := hA
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_filter.mpr ⟨hu, ⟨x, hxU, hx0⟩⟩⟩)
    have hTypeA_sub : ∀ u ∈ TypeA, C_cube u ⊆ S := fun u hu x hxC ↦ by
      have hu_nz := (Finset.mem_filter.mp hu).2
      obtain ⟨x₀, hx₀U, hx₀S⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hU_pre : IsPreconnected (U_cube u) := (convex_pi fun _ _ ↦ convex_Ioo _ _).isPreconnected
      have hxU := hC_sub_U u hxC
      rw [hS_eq] at hx₀S ⊢
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx₀S
      refine Set.mem_iUnion.mpr ⟨j, Set.mem_iInter₂.mpr fun ℓ hℓ ↦ ?_⟩
      have hjℓ := Set.mem_iInter₂.mp hj ℓ hℓ
      by_cases hP0 : P ℓ = 0
      · simpa [hP0] using hjℓ
      · have hℓ_nz : ℓ ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hP0⟩
        have hcont : ContinuousOn (fun y : Fin b → ℝ ↦ eval y (P ℓ)) (U_cube u) :=
          (continuous_eval (P ℓ)).continuousOn
        have hsame : (0 < eval x (P ℓ) ∧ 0 < eval x₀ (P ℓ)) ∨
            (eval x (P ℓ) < 0 ∧ eval x₀ (P ℓ) < 0) := by
          rcases lt_or_gt_of_ne (hu_nz ℓ hℓ_nz x hxU) with hx_lt | hx_gt <;>
          rcases lt_or_gt_of_ne (hu_nz ℓ hℓ_nz x₀ hx₀U) with hx₀_lt | hx₀_gt
          · exact Or.inr ⟨hx_lt, hx₀_lt⟩
          · obtain ⟨z, hzU, hz0⟩ := hU_pre.intermediate_value hxU hx₀U hcont ⟨hx_lt.le, hx₀_gt.le⟩
            exact (hu_nz ℓ hℓ_nz z hzU hz0).elim
          · obtain ⟨z, hzU, hz0⟩ := hU_pre.intermediate_value hx₀U hxU hcont ⟨hx₀_lt.le, hx_gt.le⟩
            exact (hu_nz ℓ hℓ_nz z hzU hz0).elim
          · exact Or.inl ⟨hx_gt, hx₀_gt⟩
        exact ((conds j ℓ).eval_iff_of_same_strict_sign hsame).mpr hjℓ
    have hTypeA_card : (TypeA.card : ℝ) ≤ (2 * (b : ℝ) + 4) ^ b :=
      (card_grid_cube_subset_le hM_pos hε_pos hS_vol hTypeA_sub).trans
        (pow_le_pow_left₀ (by positivity) hεM_lt.le b)
    have hTypeB_sum : (∑ ℓ ∈ nz, ((TypeB ℓ).card : ℝ)) ≤
        ((5 ^ b * b * (32 * b ^ 2 + 97 * b) ^ (b - 1) * 4 ^ b : ℕ) : ℝ) *
          ((B : ℝ) + 1) ^ C₁ * ε ^ (1 - (b : ℝ)) := by
      by_cases hd0 : d = 0
      · have hzero : ∀ ℓ ∈ nz, ((TypeB ℓ).card : ℝ) = 0 := fun ℓ hℓ ↦ by
          have hcard : (TypeB ℓ).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            rintro u hu; obtain ⟨x, -, hx0⟩ := (Finset.mem_filter.mp hu).2
            have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
              (Nat.eq_zero_of_le_zero (hd0 ▸ hdeg ℓ))
            have hx0' : (P ℓ).coeff 0 = 0 := by rw [hC, eval_C] at hx0; exact hx0
            exact (Finset.mem_filter.mp hℓ).2 (by rw [hC, hx0', map_zero])
          simp [hcard]
        rw [Finset.sum_eq_zero hzero]; positivity
      · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
        have hM_pow : ((b * (16 * M + 33) : ℕ) : ℝ) ^ (b - 1) ≤
            ((32 * b ^ 2 + 97 * b : ℕ) : ℝ) ^ (b - 1) * ε ^ (1 - (b : ℝ)) := by
          have h1 : (M : ℝ) ≤ (2 * (b : ℝ) + 4) / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
          have h33 : (33 : ℝ) ≤ 33 / ε := (le_div_iff₀ hε_pos).mpr (by nlinarith)
          have h16 : ((b * (16 * M + 33) : ℕ) : ℝ) ≤ ((32 * b ^ 2 + 97 * b : ℕ) : ℝ) / ε := by
            push_cast
            exact (mul_le_mul_of_nonneg_left (by calc 16 * (M : ℝ) + 33
                ≤ 16 * ((2 * (b : ℝ) + 4) / ε) + 33 / ε := by linarith
              _ = (32 * (b : ℝ) + 97) / ε := by ring) (Nat.cast_nonneg b)).trans_eq (by ring)
          refine (pow_le_pow_left₀ (by positivity) h16 (b - 1)).trans_eq ?_
          rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast ε (b - 1), ← Real.rpow_neg hε_pos.le]
          congr 2; rw [Nat.cast_sub hb, Nat.cast_one]; ring
        have hterm : ∀ ℓ ∈ nz, ((TypeB ℓ).card : ℝ) ≤
            ((5 ^ b * b * (32 * b ^ 2 + 97 * b) ^ (b - 1) * 4 ^ b : ℕ) : ℝ) *
              (d : ℝ) ^ (2 * b) * ε ^ (1 - (b : ℝ)) := fun ℓ hℓ ↦ by
          have hle_nat := card_typeB_cube_le hb hd_pos hM_ge4 (P ℓ) (Finset.mem_filter.mp hℓ).2
            (hdeg ℓ) U_cube (fun _ ↦ subset_rfl) (TypeB ℓ) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          have hle_r : ((TypeB ℓ).card : ℝ) ≤ (5 ^ b * b : ℕ) *
              ((b * (16 * M + 33) : ℕ) : ℝ) ^ (b - 1) * (4 ^ b : ℕ) * (d : ℝ) ^ (2 * b) := by
            refine (Nat.cast_le (α := ℝ).mpr hle_nat).trans_eq ?_
            have h24 : (2 : ℝ) ^ (2 * b) = (4 : ℝ) ^ b := by rw [pow_mul]; norm_num
            simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, h24]; ring
          calc ((TypeB ℓ).card : ℝ)
              ≤ (5 ^ b * b : ℕ) * ((b * (16 * M + 33) : ℕ) : ℝ) ^ (b - 1) *
                  (4 ^ b : ℕ) * (d : ℝ) ^ (2 * b) := hle_r
            _ ≤ (5 ^ b * b : ℕ) * (((32 * b ^ 2 + 97 * b : ℕ) : ℝ) ^ (b - 1) *
                  ε ^ (1 - (b : ℝ))) * (4 ^ b : ℕ) * (d : ℝ) ^ (2 * b) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hM_pow (by positivity)) (by positivity))
                    (by positivity)
            _ = ((5 ^ b * b * (32 * b ^ 2 + 97 * b) ^ (b - 1) * 4 ^ b : ℕ) : ℝ) *
                  (d : ℝ) ^ (2 * b) * ε ^ (1 - (b : ℝ)) := by push_cast; ring
        have hsd_r : (nz.card : ℝ) * (d : ℝ) ^ (2 * b) ≤ ((B : ℝ) + 1) ^ C₁ := by
          have hnz_le_s : nz.card ≤ s := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin s)
          rcases Nat.eq_zero_or_pos nz.card with h0 | hnz_pos
          · rw [h0, Nat.cast_zero, zero_mul]; positivity
          · have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero (by omega)
            have hnat : nz.card * d ^ (2 * b) ≤ (B + 1) ^ C₁ :=
              calc nz.card * d ^ (2 * b) ≤ s * d ^ (2 * b) := Nat.mul_le_mul_right _ hnz_le_s
                _ ≤ B * B ^ (2 * b) := Nat.mul_le_mul
                      (le_trans (Nat.le_mul_of_pos_right s hd_pos) hsd)
                      (Nat.pow_le_pow_left (le_trans (Nat.le_mul_of_pos_left d hs_pos) hsd) _)
                _ = B ^ (2 * b + 1) := by ring
                _ ≤ (B + 1) ^ C₁ := Nat.pow_le_pow_left (Nat.le_succ B) C₁
            exact_mod_cast hnat
        calc ∑ ℓ ∈ nz, ((TypeB ℓ).card : ℝ)
            ≤ ∑ _ℓ ∈ nz, ((5 ^ b * b * (32 * b ^ 2 + 97 * b) ^ (b - 1) * 4 ^ b : ℕ) : ℝ) *
                (d : ℝ) ^ (2 * b) * ε ^ (1 - (b : ℝ)) := Finset.sum_le_sum hterm
          _ = ((5 ^ b * b * (32 * b ^ 2 + 97 * b) ^ (b - 1) * 4 ^ b : ℕ) : ℝ) *
                ((nz.card : ℝ) * (d : ℝ) ^ (2 * b)) * ε ^ (1 - (b : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ((5 ^ b * b * (32 * b ^ 2 + 97 * b) ^ (b - 1) * 4 ^ b : ℕ) : ℝ) *
                ((B : ℝ) + 1) ^ C₁ * ε ^ (1 - (b : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsd_r (by positivity))
                  (Real.rpow_nonneg hε_pos.le _)
    have hε_rpow_ge1 : 1 ≤ ε ^ (1 - (b : ℝ)) := by
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε_pos hε_le (by linarith)
    have hact_le : (Active.card : ℝ) ≤ (TypeA.card : ℝ) + ∑ ℓ ∈ nz, ((TypeB ℓ).card : ℝ) := by
      have h1 := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      exact_mod_cast h1.trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    calc (T.card : ℝ) ≤ (Active.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ (TypeA.card : ℝ) + ∑ ℓ ∈ nz, ((TypeB ℓ).card : ℝ) := hact_le
      _ ≤ (2 * (b : ℝ) + 4) ^ b * ((B : ℝ) + 1) ^ C₁ * ε ^ (1 - (b : ℝ)) +
            ((5 ^ b * b * (32 * b ^ 2 + 97 * b) ^ (b - 1) * 4 ^ b : ℕ) : ℝ) *
              ((B : ℝ) + 1) ^ C₁ * ε ^ (1 - (b : ℝ)) :=
            add_le_add
              (calc (TypeA.card : ℝ) ≤ (2 * (b : ℝ) + 4) ^ b * 1 * 1 := by linarith
                _ ≤ (2 * (b : ℝ) + 4) ^ b * ((B : ℝ) + 1) ^ C₁ * ε ^ (1 - (b : ℝ)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left
                      (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (B : ℝ) + 1)) (by positivity))
                      hε_rpow_ge1 zero_le_one (by positivity))
              hTypeB_sum
      _ = (C₀ : ℝ) * ((B : ℝ) + 1) ^ C₁ * ε ^ (1 - (b : ℝ)) := by dsimp only [C₀]; push_cast; ring

/-- **Bourgain's semialgebraic ball-covering lemma** (`[Bou05, Cor. 9.6]`, general degree):
every closed semialgebraic subset `S ⊆ [0, 1]^b` (`1 ≤ b`) of presentation degree at most `B`
with Lebesgue volume at most `ε ^ b` (`0 < ε ≤ 1`) can be covered by at most
`C₀ * (B + 1) ^ C₁ * ε ^ (1 - b)` open `ε`-balls centered in `[0, 1]^b`. -/
theorem exists_finset_ball_cover_of_isSemialgebraicOfDegree (b : ℕ) (hb : 1 ≤ b) :
    ∃ C₀ C₁ : ℕ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {B : ℕ} {S : Set (Fin b → ℝ)} {ε : ℝ},
        S ⊆ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) →
        IsSemialgebraicOfDegree b B S →
        0 < ε → ε ≤ 1 →
        MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ b) →
        ∃ T : Finset (Fin b → ℝ),
          (∀ c ∈ T, c ∈ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)) ∧
          S ⊆ (⋃ c ∈ T, Metric.ball c ε) ∧
          (T.card : ℝ) ≤ (C₀ : ℝ) * ((B : ℝ) + 1) ^ C₁ * ε ^ (1 - (b : ℝ)) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hcov⟩ := exists_finset_l2Ball_cover_of_isSemialgebraicOfDegree b hb
  refine ⟨C₀, C₁, hC₀, hC₁, fun {B S ε} hS hdeg hε0 hε1 hvol ↦ ?_⟩
  obtain ⟨T, hT_cube, hT_cov, hT_card⟩ := hcov hS hdeg hε0 hε1 hvol
  refine ⟨T, hT_cube, hT_cov.trans (Set.iUnion₂_mono fun c _ x hx ↦ ?_), hT_card⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε0]
  intro i
  have h1 : dist (x i) (c i) ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 c‖ := by
    simpa [Real.dist_eq] using PiLp.norm_apply_le (WithLp.toLp 2 x - WithLp.toLp 2 c) i
  have h2 : ‖WithLp.toLp 2 x - WithLp.toLp 2 c‖ < ε := by simpa [dist_eq_norm] using hx
  exact h1.trans_lt h2

/-- **Bourgain's semialgebraic ball-covering lemma** (`[Bou05, Cor. 9.6]`):
when `2 ≤ B`, the covering number is strictly less than `B ^ C * ε ^ (1 - b)` for a constant
`C > 0` depending only on `b ≥ 1`. -/
theorem exists_finset_ball_cover_pow_of_two_le_degree (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℕ, 0 < C ∧
      ∀ {B : ℕ} {S : Set (Fin b → ℝ)} {ε : ℝ},
        2 ≤ B →
        S ⊆ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) →
        IsSemialgebraicOfDegree b B S →
        0 < ε → ε ≤ 1 →
        MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ b) →
        ∃ T : Finset (Fin b → ℝ),
          (∀ c ∈ T, c ∈ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)) ∧
          S ⊆ (⋃ c ∈ T, Metric.ball c ε) ∧
          (T.card : ℝ) < (B : ℝ) ^ C * ε ^ (1 - (b : ℝ)) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hcov⟩ := exists_finset_ball_cover_of_isSemialgebraicOfDegree b hb
  refine ⟨C₀ + 2 * C₁, by omega, fun {B S ε} hB hS hdeg hε0 hε1 hvol ↦ ?_⟩
  obtain ⟨T, hT_cube, hT_cov, hT_card⟩ := hcov hS hdeg hε0 hε1 hvol
  exact ⟨T, hT_cube, hT_cov, hT_card.trans_lt
    (mul_lt_mul_of_pos_right (coeff_mul_add_one_pow_lt_pow hB) (Real.rpow_pos_of_pos hε0 _))⟩

/-- Euclidean `L²` ball-covering corollary in `EuclideanSpace ℝ (Fin b)` for general degree `B`. -/
theorem exists_finset_euclideanBall_cover_of_isSemialgebraicOfDegree (b : ℕ) (hb : 1 ≤ b) :
    ∃ C₀ C₁ : ℕ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {B : ℕ} {S : Set (EuclideanSpace ℝ (Fin b))} {ε : ℝ},
        S ⊆ {x | ∀ i : Fin b, x i ∈ Set.Icc (0 : ℝ) 1} →
        IsSemialgebraicOfDegree b B (WithLp.toLp 2 ⁻¹' S) →
        0 < ε → ε ≤ 1 →
        MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ b) →
        ∃ T : Finset (EuclideanSpace ℝ (Fin b)),
          (∀ c ∈ T, ∀ i : Fin b, c i ∈ Set.Icc (0 : ℝ) 1) ∧
          S ⊆ (⋃ c ∈ T, Metric.ball c ε) ∧
          (T.card : ℝ) ≤ (C₀ : ℝ) * ((B : ℝ) + 1) ^ C₁ * ε ^ (1 - (b : ℝ)) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hcov⟩ := exists_finset_l2Ball_cover_of_isSemialgebraicOfDegree b hb
  refine ⟨C₀, C₁, hC₀, hC₁, fun {B S ε} hS hdeg hε0 hε1 hvol ↦ ?_⟩
  have hS_meas : MeasurableSet S :=
    (MeasurableEquiv.toLp 2 (Fin b → ℝ)).measurableSet_preimage.mp hdeg.measurableSet
  have hS'_vol : volume (WithLp.toLp 2 ⁻¹' S) ≤ ENNReal.ofReal (ε ^ b) :=
    ((PiLp.volume_preserving_toLp (Fin b)).measure_preimage hS_meas.nullMeasurableSet).symm ▸ hvol
  obtain ⟨T', hT'_cube, hT'_cov, hT'_card⟩ :=
    hcov (fun x hx i _ ↦ hS hx i) hdeg hε0 hε1 hS'_vol
  refine ⟨T'.image (WithLp.toLp 2), fun c hc i ↦ ?_, fun x hx ↦ ?_,
    (Nat.cast_le.mpr Finset.card_image_le).trans hT'_card⟩
  · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc; exact hT'_cube c' hc' i (Set.mem_univ i)
  · obtain ⟨c', hc', hxc'⟩ := Set.mem_iUnion₂.mp (hT'_cov hx)
    exact Set.mem_iUnion₂.mpr ⟨WithLp.toLp 2 c', Finset.mem_image_of_mem _ hc',
      by simpa [Metric.mem_ball] using hxc'⟩

/-- Euclidean `L²` ball-covering corollary in `EuclideanSpace ℝ (Fin b)` when `2 ≤ B`. -/
theorem exists_finset_euclideanBall_cover_pow_of_two_le_degree (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℕ, 0 < C ∧
      ∀ {B : ℕ} {S : Set (EuclideanSpace ℝ (Fin b))} {ε : ℝ},
        2 ≤ B →
        S ⊆ {x | ∀ i : Fin b, x i ∈ Set.Icc (0 : ℝ) 1} →
        IsSemialgebraicOfDegree b B (WithLp.toLp 2 ⁻¹' S) →
        0 < ε → ε ≤ 1 →
        MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ b) →
        ∃ T : Finset (EuclideanSpace ℝ (Fin b)),
          (∀ c ∈ T, ∀ i : Fin b, c i ∈ Set.Icc (0 : ℝ) 1) ∧
          S ⊆ (⋃ c ∈ T, Metric.ball c ε) ∧
          (T.card : ℝ) < (B : ℝ) ^ C * ε ^ (1 - (b : ℝ)) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hcov⟩ :=
    exists_finset_euclideanBall_cover_of_isSemialgebraicOfDegree b hb
  refine ⟨C₀ + 2 * C₁, by omega, fun {B S ε} hB hS hdeg hε0 hε1 hvol ↦ ?_⟩
  obtain ⟨T, hT_cube, hT_cov, hT_card⟩ := hcov hS hdeg hε0 hε1 hvol
  exact ⟨T, hT_cube, hT_cov, hT_card.trans_lt
    (mul_lt_mul_of_pos_right (coeff_mul_add_one_pow_lt_pow hB) (Real.rpow_pos_of_pos hε0 _))⟩

end BallCovering

/-! ### 4. Boundary Sharpness Counterexamples -/

section Sharpness

/-- Sharpness of `1 ≤ b`: in dimension `b = 0`, `[0, 1]^0` is a singleton of volume `1`, so taking
`S = Set.univ`, `B = 2`, and `ε = 2 ^ (-(C + 1 : ℤ))` satisfies every hypothesis except `1 ≤ b`
while violating `T.card < 2 ^ C * ε ^ (1 - 0)`. -/
theorem not_ball_cover_pow_of_dim_zero (C : ℕ) :
    ∃ (B : ℕ) (S : Set (Fin 0 → ℝ)) (ε : ℝ),
      2 ≤ B ∧ S ⊆ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) ∧ IsSemialgebraicOfDegree 0 B S ∧
      0 < ε ∧ ε ≤ 1 ∧ MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ 0) ∧
      ¬ ∃ T : Finset (Fin 0 → ℝ),
        S ⊆ (⋃ c ∈ T, Metric.ball c ε) ∧ (T.card : ℝ) < (B : ℝ) ^ C * ε ^ (1 - (0 : ℝ)) := by
  let ε : ℝ := (2 : ℝ) ^ (-(C + 1 : ℤ))
  refine ⟨2, Set.univ, ε, le_rfl, fun _ _ i ↦ i.elim0,
    (isSemialgebraicOfDegree_univ 0).mono_degree (by omega), by positivity,
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega), ?_, ?_⟩
  · have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ ↦ Set.univ by simp, volume_pi_pi]
      simp
    simp [hvol]
  · rintro ⟨T, hT_cov, hT_lt⟩
    obtain ⟨c, hcT, -⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_univ (0 : Fin 0 → ℝ)))
    have h1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨c, hcT⟩
    have hrhs : (2 : ℝ) ^ C * ε ^ (1 - (0 : ℝ)) = 1 / 2 := by
      rw [sub_zero, Real.rpow_one]
      dsimp only [ε]
      rw [← zpow_natCast (2 : ℝ) C, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : (C : ℤ) + -(C + 1 : ℤ) = -1 := by omega
      rw [hexp]; norm_num
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) from by norm_num, hrhs] at hT_lt; linarith

/-- Sharpness of `ε ≤ 1` for `b ≥ 2`: taking `S = {0}`, `B = max 2 b`, and `ε = B ^ C + 1 > 1`
satisfies all hypotheses except `ε ≤ 1` while `B ^ C * ε ^ (1 - b) < 1 ≤ T.card`. -/
theorem not_ball_cover_pow_of_one_lt_eps {b : ℕ} (hb : 2 ≤ b) (C : ℕ) :
    ∃ (B : ℕ) (S : Set (Fin b → ℝ)) (ε : ℝ),
      2 ≤ B ∧ S ⊆ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) ∧ IsSemialgebraicOfDegree b B S ∧
      1 < ε ∧ MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ b) ∧
      ¬ ∃ T : Finset (Fin b → ℝ),
        S ⊆ (⋃ c ∈ T, Metric.ball c ε) ∧ (T.card : ℝ) < (B : ℝ) ^ C * ε ^ (1 - (b : ℝ)) := by
  let B : ℕ := max 2 b; let S : Set (Fin b → ℝ) := {0}; let ε : ℝ := (B : ℝ) ^ C + 1
  have hS_deg : IsSemialgebraicOfDegree b B S :=
    ⟨b, 1, 1, fun i ↦ X i, fun _ ↦ Finset.univ, fun _ _ ↦ .eqZero,
      by rw [mul_one]; exact le_max_right 2 b, fun _ ↦ by simp, by ext x; simp [S, funext_iff]⟩
  have hε_gt1 : 1 < ε := by
    have : (0 : ℝ) < (B : ℝ) ^ C := pow_pos (by positivity) C
    dsimp only [ε]; linarith
  have hS_vol : volume S = 0 := by
    rw [show S = Set.univ.pi fun _ : Fin b ↦ ({0} : Set ℝ) by ext x; simp [S, funext_iff],
      volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin b)) (by simp)
  refine ⟨B, S, ε, le_max_left 2 b, by rintro x rfl i _; simp, hS_deg, hε_gt1, by simp [hS_vol],
    fun ⟨T, hT_cov, hT_lt⟩ ↦ ?_⟩
  obtain ⟨c, hcT, -⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_singleton (0 : Fin b → ℝ)))
  have h1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨c, hcT⟩
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hpow_le : ε ^ (1 - (b : ℝ)) ≤ ε ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hε_gt1.le (by linarith)
  have hrhs_lt1 : (B : ℝ) ^ C * ε ^ (1 - (b : ℝ)) < 1 :=
    calc (B : ℝ) ^ C * ε ^ (1 - (b : ℝ))
        ≤ (B : ℝ) ^ C * ε ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (B : ℝ) ^ C / ε := by rw [Real.rpow_neg (by linarith), Real.rpow_one, div_eq_mul_inv]
      _ < 1 := by rw [div_lt_one (by linarith)]; dsimp only [ε]; linarith
  linarith

/-- Sharpness of `2 ≤ B` at `B = 0`: for any `b`, `S = ∅` has degree `0`, yet `0 ^ C * ε ^ (1 - b)`
equals `0` for `C > 0`, so strict `<` fails for every cover `T`. -/
theorem not_ball_cover_pow_of_degree_zero (b : ℕ) {C : ℕ} (hC : 0 < C) :
    ∃ (S : Set (Fin b → ℝ)) (ε : ℝ),
      S ⊆ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) ∧ IsSemialgebraicOfDegree b 0 S ∧
      0 < ε ∧ ε ≤ 1 ∧ MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ b) ∧
      ¬ ∃ T : Finset (Fin b → ℝ),
        S ⊆ (⋃ c ∈ T, Metric.ball c ε) ∧
        (T.card : ℝ) < ((0 : ℕ) : ℝ) ^ C * ε ^ (1 - (b : ℝ)) := by
  refine ⟨∅, 1, Set.empty_subset _, isSemialgebraicOfDegree_empty b, zero_lt_one, le_rfl,
    by simp, ?_⟩
  rintro ⟨T, -, hT_lt⟩
  rw [Nat.cast_zero, zero_pow hC.ne', zero_mul] at hT_lt
  exact absurd hT_lt (not_lt_of_ge (Nat.cast_nonneg T.card))

/-- Sharpness of `2 ≤ B` at `B = 1`: in `ℝ¹`, `S = {0}` has degree `1` (`X 0 = 0`), volume `0`,
and requires at least `1` covering ball, violating `T.card < 1 ^ C * ε ^ (1 - 1) = 1`. -/
theorem not_ball_cover_pow_of_degree_one (C : ℕ) :
    ∃ (S : Set (Fin 1 → ℝ)) (ε : ℝ),
      S ⊆ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) ∧ IsSemialgebraicOfDegree 1 1 S ∧
      0 < ε ∧ ε ≤ 1 ∧ MeasureTheory.volume S ≤ ENNReal.ofReal (ε ^ 1) ∧
      ¬ ∃ T : Finset (Fin 1 → ℝ),
        S ⊆ (⋃ c ∈ T, Metric.ball c ε) ∧
        (T.card : ℝ) < ((1 : ℕ) : ℝ) ^ C * ε ^ (1 - (1 : ℝ)) := by
  let S : Set (Fin 1 → ℝ) := {0}
  refine ⟨S, 1, by rintro x rfl i _; simp, ?_, zero_lt_one, le_rfl, by simp [S], ?_⟩
  · rw [show S = {x : Fin 1 → ℝ | eval x (X 0) = 0} by
      ext x; simp [S, funext_iff, Fin.forall_fin_one]]
    exact (isSemialgebraicOfDegree_setOf_eq (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)).mono_degree
      (by simp)
  · rintro ⟨T, hT_cov, hT_lt⟩
    obtain ⟨c, hcT, -⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_singleton (0 : Fin 1 → ℝ)))
    have h1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨c, hcT⟩
    simp only [Nat.cast_one, one_pow, sub_self, Real.rpow_zero, mul_one] at hT_lt; linarith

end Sharpness

end MvPolynomial
