/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Semialgebraic Zarankiewicz Property

This module formalizes semialgebraic graphs of bounded description complexity `(s, Δ)` in `ℝ^D`
(`PaperLib.SimpleGraph.IsSemialgebraicGraph`), together with unconditional proofs of structural
closure properties, extremal base cases (`s = 0`, `Δ = 0`, `D = 0`), and sharpness
counterexamples under standard Lean axioms.

## Main declarations

- `PaperLib.SimpleGraph.IsSemialgebraicGraph`, `PaperLib.SimpleGraph.isSemialgebraicGraph_def`:
  predicate asserting that `G : SimpleGraph V` is defined on distinct vertices by a Boolean
  combination of `s` polynomial sign conditions `0 ≤ eval (Sum.elim (f u) (f v)) (P i)` of total
  degree at most `Δ` in `Fin D → ℝ`.
- `PaperLib.SimpleGraph.isSemialgebraicGraph_bot`,
  `PaperLib.SimpleGraph.isSemialgebraicGraph_top`,
  `PaperLib.SimpleGraph.IsSemialgebraicGraph.induce`,
  `PaperLib.SimpleGraph.IsSemialgebraicGraph.of_iso`,
  `PaperLib.SimpleGraph.Iso.isSemialgebraicGraph_iff`,
  `PaperLib.SimpleGraph.IsSemialgebraicGraph.mono_degree`: hereditary, isomorphism, and
  degree-monotonicity closure properties.
- `PaperLib.SimpleGraph.semialgebraic_zarankiewicz_zero_polys`,
  `PaperLib.SimpleGraph.semialgebraic_zarankiewicz_deg_zero`,
  `PaperLib.SimpleGraph.semialgebraic_zarankiewicz_dim_zero`: unconditional base cases `s = 0`,
  `Δ = 0`, and `D = 0` with explicit constant `C₂ = 2`, proved under standard Lean axioms.
- `PaperLib.SimpleGraph.not_semialgebraic_zarankiewicz_without_ktt_free`,
  `PaperLib.SimpleGraph.not_semialgebraic_zarankiewicz_at_t_zero`: sharpness counterexamples
  proved under standard Lean axioms refuting the bound when
  `(completeBipartiteGraph (Fin t) (Fin t)).Free G` or `1 ≤ t` is dropped.

## References

- J. Fox, J. Pach, A. Sheffer, A. Suk, and J. Zahl (2017), *A semi-algebraic version of
  Zarankiewicz's problem*, Journal of the European Mathematical Society, `doi:10.4171/jems/705`.
- L. Guth (2016), *Polynomial Methods in Combinatorics*, American Mathematical Society.
- J. Matoušek (2002), *Lectures on Discrete Geometry*, Springer.
-/

public section

open Finset MvPolynomial SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Semialgebraic Graphs of Bounded Description Complexity -/

section Defs

/-- A simple graph `G : SimpleGraph V` is a semialgebraic graph in `ℝ^D` of description complexity
`(s, Δ)` if there exist a vertex assignment `f : V → (Fin D → ℝ)`, `s` polynomials
`P : Fin s → MvPolynomial (Fin D ⊕ Fin D) ℝ` of total degree at most `Δ`, and a Boolean combining
function `Φ : (Fin s → Bool) → Bool` such that for all distinct `u, v : V`, adjacency `G.Adj u v`
holds if and only if `Φ (fun i ↦ decide (0 ≤ eval (Sum.elim (f u) (f v)) (P i))) = true`. -/
def IsSemialgebraicGraph (D s Δ : ℕ) {V : Type*} (G : _root_.SimpleGraph V) : Prop :=
  ∃ (f : V → (Fin D → ℝ))
    (P : Fin s → MvPolynomial (Fin D ⊕ Fin D) ℝ)
    (Φ : (Fin s → Bool) → Bool),
    (∀ i : Fin s, (P i).totalDegree ≤ Δ) ∧
    ∀ ⦃u v : V⦄, u ≠ v →
      (G.Adj u v ↔
        Φ (fun i ↦ decide (0 ≤ eval (Sum.elim (f u) (f v)) (P i))) = true)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsSemialgebraicGraph`. -/
theorem isSemialgebraicGraph_def (D s Δ : ℕ) {V : Type*} (G : _root_.SimpleGraph V) :
    IsSemialgebraicGraph D s Δ G ↔
      ∃ (f : V → (Fin D → ℝ))
        (P : Fin s → MvPolynomial (Fin D ⊕ Fin D) ℝ)
        (Φ : (Fin s → Bool) → Bool),
        (∀ i : Fin s, (P i).totalDegree ≤ Δ) ∧
        ∀ ⦃u v : V⦄, u ≠ v →
          (G.Adj u v ↔
            Φ (fun i ↦ decide (0 ≤ eval (Sum.elim (f u) (f v)) (P i))) = true) :=
  Iff.rfl

/-- The edgeless graph `⊥` is a semialgebraic graph of any complexity `(s, Δ)` in `ℝ^D`. -/
@[simp]
theorem isSemialgebraicGraph_bot (D s Δ : ℕ) (V : Type*) :
    IsSemialgebraicGraph D s Δ (⊥ : _root_.SimpleGraph V) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ false, fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- The complete graph `⊤` is a semialgebraic graph of any complexity `(s, Δ)` in `ℝ^D`. -/
@[simp]
theorem isSemialgebraicGraph_top (D s Δ : ℕ) (V : Type*) :
    IsSemialgebraicGraph D s Δ (⊤ : _root_.SimpleGraph V) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ true, fun _ ↦ by simp, fun _ _ hne ↦ by simp [hne]⟩

/-- Being a semialgebraic graph of complexity `(s, Δ)` in `ℝ^D` is hereditary under induced
subgraphs (`G.induce S`). -/
theorem IsSemialgebraicGraph.induce {D s Δ : ℕ} {V : Type*} {G : _root_.SimpleGraph V}
    (hG : IsSemialgebraicGraph D s Δ G) (S : Set V) :
    IsSemialgebraicGraph D s Δ (G.induce S) := by
  obtain ⟨f, P, Φ, hdeg, hadj⟩ := hG
  refine ⟨fun u ↦ f u.1, P, Φ, hdeg, fun u v hne ↦ ?_⟩
  exact hadj (Subtype.ext_iff.not.mp hne)

/-- Being a semialgebraic graph of complexity `(s, Δ)` in `ℝ^D` transfers across graph
isomorphisms. -/
theorem IsSemialgebraicGraph.of_iso {D s Δ : ℕ} {V W : Type*}
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (hG : IsSemialgebraicGraph D s Δ G)
    (e : G ≃g H) : IsSemialgebraicGraph D s Δ H := by
  obtain ⟨f, P, Φ, hdeg, hadj⟩ := hG
  refine ⟨fun w ↦ f (e.symm w), P, Φ, hdeg, fun u v hne ↦ ?_⟩
  have hne' : e.symm u ≠ e.symm v := e.symm.injective.ne hne
  rw [← e.symm.map_rel_iff]
  exact hadj hne'

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.IsSemialgebraicGraph`. -/
theorem Iso.isSemialgebraicGraph_iff {D s Δ : ℕ} {V W : Type*}
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) :
    IsSemialgebraicGraph D s Δ G ↔ IsSemialgebraicGraph D s Δ H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Monotonicity of `PaperLib.SimpleGraph.IsSemialgebraicGraph` in the degree bound `Δ`. -/
theorem IsSemialgebraicGraph.mono_degree {D s Δ₁ Δ₂ : ℕ} {V : Type*} {G : _root_.SimpleGraph V}
    (hG : IsSemialgebraicGraph D s Δ₁ G) (hΔ : Δ₁ ≤ Δ₂) :
    IsSemialgebraicGraph D s Δ₂ G := by
  obtain ⟨f, P, Φ, hdeg, hadj⟩ := hG
  exact ⟨f, P, Φ, fun i ↦ (hdeg i).trans hΔ, hadj⟩

end Defs

/-! ### 2. Unconditional Base Cases and Sharpness Counterexamples (Standard Lean Axioms) -/

private lemma card_lt_two_mul_of_free_completeBipartiteGraph_top
    {V : Type*} [Fintype V] {t : ℕ}
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free (⊤ : _root_.SimpleGraph V)) :
    Fintype.card V < 2 * t := by
  by_contra hge
  push Not at hge
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let f : Fin t ⊕ Fin t → V := fun x ↦
    match x with
    | .inl i => eV ⟨i.1, by omega⟩
    | .inr j => eV ⟨t + j.1, by omega⟩
  have hinj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · have h := eV.injective heq
      exact congrArg Sum.inl (Fin.ext (Fin.mk.inj_iff.mp h))
    · have h := Fin.mk.inj_iff.mp (eV.injective heq)
      omega
    · have h := Fin.mk.inj_iff.mp (eV.injective heq)
      omega
    · have h := Fin.mk.inj_iff.mp (eV.injective heq)
      exact congrArg Sum.inr (Fin.ext (by omega))
  let hhom : (completeBipartiteGraph (Fin t) (Fin t)) →g (⊤ : _root_.SimpleGraph V) :=
    { toFun := f
      map_rel' := fun {a b} hadj ↦ by
        rw [top_adj]
        exact hinj.ne ((completeBipartiteGraph (Fin t) (Fin t)).ne_of_adj hadj) }
  exact hfree ⟨hhom.toCopy hinj⟩

private lemma edgeFinset_card_le_of_eq_bot_or_eq_top
    {V : Type*} [Fintype V] (D : ℕ) (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t)
    (hG : G = ⊥ ∨ G = ⊤)
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      2 * (t : ℝ) ^ ((2 : ℝ) / ((D : ℝ) + 1)) *
        (Fintype.card V : ℝ) ^ ((2 * (D : ℝ)) / ((D : ℝ) + 1)) := by
  rcases hG with hG | hG
  · have hbot : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.ext_iff]
      intro e
      simp [hG]
    rw [hbot, Nat.cast_zero]
    positivity
  · by_cases hV0 : Fintype.card V = 0
    · have hE0 : G.edgeFinset.card = 0 := by
        have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
        exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
      rw [hE0, Nat.cast_zero]
      positivity
    · have hlt : Fintype.card V < 2 * t :=
        card_lt_two_mul_of_free_completeBipartiteGraph_top (hG ▸ hfree)
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ht)
      have hD_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
      have hexp_sum : (2 : ℝ) / ((D : ℝ) + 1) + (2 * (D : ℝ)) / ((D : ℝ) + 1) = 2 := by
        rw [← add_div]
        have hnum : (2 : ℝ) + 2 * (D : ℝ) = 2 * ((D : ℝ) + 1) := by ring
        rw [hnum, mul_div_cancel_right₀ 2 hD_pos.ne']
      have hcard_edges : (G.edgeFinset.card : ℝ) ≤
          (Fintype.card V : ℝ) ^ (2 : ℝ) / 2 := by
        have htop_card : G.edgeFinset.card =
            Fintype.card V * (Fintype.card V - 1) / 2 := by
          subst hG
          convert (@card_edgeFinset_top_eq_card_choose_two V _ (Classical.decEq V)).trans
            (Nat.choose_two_right _)
        rw [htop_card]
        have hle : Fintype.card V * (Fintype.card V - 1) / 2 * 2 ≤
            Fintype.card V * Fintype.card V :=
          (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        have hle_real : ((Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) : ℝ) * 2 ≤
            (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hle
        rw [Real.rpow_two, sq]
        linarith
      have hn_pow : (Fintype.card V : ℝ) ^ (2 : ℝ) =
          (Fintype.card V : ℝ) ^ ((2 : ℝ) / ((D : ℝ) + 1)) *
            (Fintype.card V : ℝ) ^ ((2 * (D : ℝ)) / ((D : ℝ) + 1)) := by
        rw [← Real.rpow_add hn_pos, hexp_sum]
      have hn_le_2t : (Fintype.card V : ℝ) ≤ 2 * (t : ℝ) := by
        have : Fintype.card V ≤ 2 * t := hlt.le
        exact_mod_cast this
      have hrpow_le : (Fintype.card V : ℝ) ^ ((2 : ℝ) / ((D : ℝ) + 1)) ≤
          (2 * (t : ℝ)) ^ ((2 : ℝ) / ((D : ℝ) + 1)) :=
        Real.rpow_le_rpow hn_pos.le hn_le_2t (by positivity)
      have h2_rpow : (2 : ℝ) ^ ((2 : ℝ) / ((D : ℝ) + 1)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) D]))
      have h2_sq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      have hmul_rpow : (2 * (t : ℝ)) ^ ((2 : ℝ) / ((D : ℝ) + 1)) ≤
          4 * (t : ℝ) ^ ((2 : ℝ) / ((D : ℝ) + 1)) := by
        rw [Real.mul_rpow zero_le_two ht_pos.le]
        exact mul_le_mul_of_nonneg_right (h2_rpow.trans_eq h2_sq) (by positivity)
      have hcomb : (Fintype.card V : ℝ) ^ (2 : ℝ) / 2 ≤
          2 * (t : ℝ) ^ ((2 : ℝ) / ((D : ℝ) + 1)) *
            (Fintype.card V : ℝ) ^ ((2 * (D : ℝ)) / ((D : ℝ) + 1)) := by
        rw [hn_pow]
        have h1 : (Fintype.card V : ℝ) ^ ((2 : ℝ) / ((D : ℝ) + 1)) ≤
            4 * (t : ℝ) ^ ((2 : ℝ) / ((D : ℝ) + 1)) := hrpow_le.trans hmul_rpow
        have hnn : 0 ≤ (Fintype.card V : ℝ) ^ ((2 * (D : ℝ)) / ((D : ℝ) + 1)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h1 hnn]
      exact hcard_edges.trans hcomb

private lemma eq_bot_or_eq_top_of_const_sign {D s : ℕ} {V : Type*} {G : _root_.SimpleGraph V}
    {f : V → (Fin D → ℝ)} {P : Fin s → MvPolynomial (Fin D ⊕ Fin D) ℝ}
    {Φ : (Fin s → Bool) → Bool}
    (hadj : ∀ ⦃u v : V⦄, u ≠ v →
      (G.Adj u v ↔ Φ (fun i ↦ decide (0 ≤ eval (Sum.elim (f u) (f v)) (P i))) = true))
    (hconst : ∀ u₁ v₁ u₂ v₂ : V,
      (fun i : Fin s ↦ decide (0 ≤ eval (Sum.elim (f u₁) (f v₁)) (P i))) =
        (fun i : Fin s ↦ decide (0 ≤ eval (Sum.elim (f u₂) (f v₂)) (P i)))) :
    G = ⊥ ∨ G = ⊤ := by
  by_cases hV : IsEmpty V
  · left
    ext u v
    exact hV.elim u
  · rw [not_isEmpty_iff] at hV
    obtain ⟨u₀⟩ := hV
    let b₀ : Bool := Φ (fun i ↦ decide (0 ≤ eval (Sum.elim (f u₀) (f u₀)) (P i)))
    cases hb₀ : b₀
    · left
      ext u v
      simp only [bot_adj, iff_false]
      by_cases hne : u = v
      · subst hne; exact G.loopless.irrefl u
      · rw [hadj hne, hconst u v u₀ u₀]
        change b₀ = true → False
        simp [hb₀]
    · right
      ext u v
      by_cases hne : u = v
      · subst hne
        exact ⟨fun h ↦ False.elim (G.loopless.irrefl u h),
          fun h ↦ False.elim ((⊤ : _root_.SimpleGraph V).loopless.irrefl u h)⟩
      · rw [top_adj, iff_true_right hne, hadj hne, hconst u v u₀ u₀]
        exact hb₀

/-- Base case `s = 0` (under standard Lean axioms): with zero defining polynomials, the
semialgebraic Zarankiewicz bound holds unconditionally with explicit constant `C₂ = 2`. -/
theorem semialgebraic_zarankiewicz_zero_polys
    {V : Type*} [Fintype V] (D Δ : ℕ) (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t)
    (hsemi : IsSemialgebraicGraph D 0 Δ G)
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      2 * (t : ℝ) ^ ((2 : ℝ) / ((D : ℝ) + 1)) *
        (Fintype.card V : ℝ) ^ ((2 * (D : ℝ)) / ((D : ℝ) + 1)) := by
  obtain ⟨f, P, Φ, -, hadj⟩ := hsemi
  have hG : G = ⊥ ∨ G = ⊤ :=
    eq_bot_or_eq_top_of_const_sign hadj (fun _ _ _ _ ↦ Subsingleton.elim _ _)
  exact edgeFinset_card_le_of_eq_bot_or_eq_top D G ht hG hfree

/-- Base case `Δ = 0` (under standard Lean axioms): when all defining polynomials have degree
`0`, the semialgebraic Zarankiewicz bound holds unconditionally with explicit constant `C₂ = 2`. -/
theorem semialgebraic_zarankiewicz_deg_zero
    {V : Type*} [Fintype V] (D s : ℕ) (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t)
    (hsemi : IsSemialgebraicGraph D s 0 G)
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      2 * (t : ℝ) ^ ((2 : ℝ) / ((D : ℝ) + 1)) *
        (Fintype.card V : ℝ) ^ ((2 * (D : ℝ)) / ((D : ℝ) + 1)) := by
  obtain ⟨f, P, Φ, hdeg, hadj⟩ := hsemi
  have hG : G = ⊥ ∨ G = ⊤ := by
    refine eq_bot_or_eq_top_of_const_sign hadj (fun u₁ v₁ u₂ v₂ ↦ ?_)
    funext i
    have hPi : P i = C ((P i).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hdeg i))
    conv_lhs => rw [hPi, eval_C]
    conv_rhs => rw [hPi, eval_C]
  exact edgeFinset_card_le_of_eq_bot_or_eq_top D G ht hG hfree

/-- Base case `D = 0` (under standard Lean axioms): in zero-dimensional ambient space `ℝ^0`,
the semialgebraic Zarankiewicz bound holds unconditionally with explicit constant `C₂ = 2`. -/
theorem semialgebraic_zarankiewicz_dim_zero
    {V : Type*} [Fintype V] (s Δ : ℕ) (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t)
    (hsemi : IsSemialgebraicGraph 0 s Δ G)
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      2 * (t : ℝ) ^ ((2 : ℝ) / ((0 : ℝ) + 1)) *
        (Fintype.card V : ℝ) ^ ((2 * (0 : ℝ)) / ((0 : ℝ) + 1)) := by
  obtain ⟨f, P, Φ, -, hadj⟩ := hsemi
  have hG : G = ⊥ ∨ G = ⊤ := by
    refine eq_bot_or_eq_top_of_const_sign hadj (fun u₁ v₁ u₂ v₂ ↦ ?_)
    have hsum : Sum.elim (f u₁) (f v₁) = Sum.elim (f u₂) (f v₂) :=
      Subsingleton.elim _ _
    simp [hsum]
  simpa using edgeFinset_card_le_of_eq_bot_or_eq_top 0 G ht hG hfree

/-- Sharpness of the `K_{t,t}`-free hypothesis (under standard Lean axioms): for `D = 1, s = 0,
Δ = 0, t = 1`, dropping `(completeBipartiteGraph (Fin 1) (Fin 1)).Free G` invalidates the bound,
since the complete graph `⊤` on `Fin (2 * Nat.ceil C₂ + 4)` has complexity `(0, 0)` in `ℝ^1` and
strictly more than `C₂ * n` edges. -/
theorem not_semialgebraic_zarankiewicz_without_ktt_free :
    ¬ (∃ C₂ : ℝ, 1 ≤ C₂ ∧
      ∀ (n : ℕ) (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsSemialgebraicGraph 1 0 0 G →
        (G.edgeFinset.card : ℝ) ≤
          C₂ * (1 : ℝ) ^ ((2 : ℝ) / ((1 : ℝ) + 1)) *
            (n : ℝ) ^ ((2 * (1 : ℝ)) / ((1 : ℝ) + 1))) := by
  rintro ⟨C₂, hC₂, h⟩
  let k : ℕ := Nat.ceil C₂ + 2
  let n : ℕ := 2 * k
  have hsemi : IsSemialgebraicGraph 1 0 0 (⊤ : _root_.SimpleGraph (Fin n)) :=
    isSemialgebraicGraph_top 1 0 0 (Fin n)
  have hbound := h n ⊤ hsemi
  have hexp1 : (1 : ℝ) ^ ((2 : ℝ) / ((1 : ℝ) + 1)) = 1 := Real.one_rpow _
  have hexp2 : (2 * (1 : ℝ)) / ((1 : ℝ) + 1) = 1 := by norm_num
  rw [hexp1, hexp2, mul_one, Real.rpow_one] at hbound
  have hcard : (⊤ : _root_.SimpleGraph (Fin n)).edgeFinset.card = k * (2 * k - 1) := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
    change 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1)
    rw [Nat.mul_assoc, Nat.mul_div_right _ zero_lt_two]
  rw [hcard] at hbound
  have hk_ge : C₂ + 2 ≤ (k : ℝ) := by
    have : (Nat.ceil C₂ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast le_rfl
    linarith [Nat.le_ceil C₂]
  have hk_sub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * k := by omega
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hcast : ((k * (2 * k - 1) : ℕ) : ℝ) = (k : ℝ) * (2 * (k : ℝ) - 1) := by
    rw [Nat.cast_mul, hk_sub]
  have hn_cast : (n : ℝ) = 2 * (k : ℝ) := by
    dsimp [n]; push_cast; ring
  rw [hcast, hn_cast] at hbound
  nlinarith

/-- Sharpness of `1 ≤ t` (under standard Lean axioms): at `t = 0`, `0 ^ (2 / (D + 1)) = 0`, so
the bound evaluates to `0` whereas `⊤ : SimpleGraph (Fin 2)` has complexity `(0, 0)` and `1`
edge. -/
theorem not_semialgebraic_zarankiewicz_at_t_zero (D : ℕ) :
    ¬ (∃ C₂ : ℝ, 1 ≤ C₂ ∧
      ∀ (n : ℕ) (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsSemialgebraicGraph D 0 0 G →
        (G.edgeFinset.card : ℝ) ≤
          C₂ * (0 : ℝ) ^ ((2 : ℝ) / ((D : ℝ) + 1)) *
            (n : ℝ) ^ ((2 * (D : ℝ)) / ((D : ℝ) + 1))) := by
  rintro ⟨C₂, -, h⟩
  have hbound := h 2 ⊤ (isSemialgebraicGraph_top D 0 0 (Fin 2))
  have h0 : (0 : ℝ) ^ ((2 : ℝ) / ((D : ℝ) + 1)) = 0 :=
    Real.zero_rpow (by positivity)
  have hcard : (⊤ : _root_.SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  rw [h0, hcard] at hbound
  norm_num at hbound

end PaperLib.SimpleGraph
