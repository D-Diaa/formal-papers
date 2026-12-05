/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Computability.Complexity.BalancedCut.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chuzhoy--Gao--Li--Nanongkai--Peng--Saranurak Deterministic Bicriteria Balanced Cut

This module introduces the `(2/3)`-balanced edge-cut relaxation `IsTwoThirdsBalancedEdgeCut`
(components of size at most `2 * |V| / 3`, proved strictly weaker than exact `(1/2)`-balance
`IsBalancedEdgeCut` under standard Lean axioms on `K_3 ⊔ K_2`) and isolates the deterministic
almost-linear-time polylogarithmic-approximation bicriteria balanced edge-cut theorem of Chuzhoy,
Gao, Li, Nanongkai, Peng, and Saranurak (FOCS 2020) as an atomic `megatheorem`, together with
`@[megatheorem_corollary]` consequences for canonical `Θ(log n)`-bit specializations, exact
zero-cut preservation, integer-exponent approximation ratios, and arbitrary finite vertex types.
Note that Chuzhoy--Gao--Li--Nanongkai--Peng--Saranurak (FOCS 2020) establishes the bicriteria
`(2/3)`-balanced output guarantee (`IsTwoThirdsBalancedEdgeCut`) relative to the `(1/2)`-balanced
optimum `minBalancedEdgeCut H`, rather than exact `(1/2)`-balance (`IsBalancedEdgeCut`) in
`(n + m)^{1 + α}` deterministic time.

## Main definitions

* `PaperLib.Computability.IsTwoThirdsBalancedEdgeCut`: edge subset `E' ⊆ H.edgeSet` whose
  deletion leaves every connected component of size at most `2 * |V| / 3`
  (`3 * Nat.card C ≤ 2 * Nat.card V`).

## Main results

* `PaperLib.Computability.IsBalancedEdgeCut.isTwoThirdsBalancedEdgeCut`,
  `PaperLib.Computability.IsTwoThirdsBalancedEdgeCut.mono`,
  `PaperLib.Computability.isTwoThirdsBalancedEdgeCut_edgeSet`,
  `PaperLib.Computability.isTwoThirdsBalancedEdgeCut_fin2_iff`,
  `PaperLib.Computability.not_isTwoThirdsBalancedEdgeCut_of_natCard_eq_one`,
  `PaperLib.Computability.SimpleGraph.Iso.isTwoThirdsBalancedEdgeCut_image_iff`,
  `PaperLib.Computability.exists_isTwoThirdsBalancedEdgeCut_not_isBalancedEdgeCut`:
  standard-Lean-axioms properties and strict separation of `(2/3)`-balanced edge cuts.
* `PaperLib.Computability.cglnps_bicriteria_balancedEdgeCut`: Chuzhoy--Gao--Li--Nanongkai--Peng--
  Saranurak (FOCS 2020) deterministic `(n + m)^{1 + α}`-time, `(max 2 (log₂ n))^c`-approximate
  bicriteria `(2/3)`-balanced edge-cut `megatheorem` in the `Θ(log n)`-bit bounded-word RAM
  model, measured against `minBalancedEdgeCut H`.
* `PaperLib.Computability.cglnps_bicriteria_balancedEdgeCut_canonEdges`: canonical `Θ(log n)`-bit
  specialization on `canonEdges H` with exact `balWordBound K n` bounds
  (`@[megatheorem_corollary]`).
* `PaperLib.Computability.cglnps_bicriteria_balancedEdgeCut_zero_or_intExp`: exact zero-cut
  preservation and capped integer-exponent bound (`@[megatheorem_corollary]`).
* `PaperLib.Computability.cglnps_bicriteria_balancedEdgeCut_finite`: universe-polymorphic pullback
  for arbitrary finite vertex types `V : Type u` with `2 ≤ |V|` (`@[megatheorem_corollary]`).

## References

* J. Chuzhoy, Y. Gao, J. Li, D. Nanongkai, R. Peng, and T. Saranurak, "A deterministic
  algorithm for balanced cut with applications to dynamic connectivity, flows, and beyond",
  *Proc. 61st IEEE Annual Symposium on Foundations of Computer Science (FOCS 2020)*, IEEE, 2020,
  pp. 1158--1167.
-/

public section

namespace PaperLib.Computability

universe u v

/-- An edge subset `E' ⊆ H.edgeSet` is a *`(2/3)`-balanced edge cut* of `H` if every connected
component `C` of `H.deleteEdges E'` has cardinality at most `2 * |V| / 3`, expressed integrally
as `3 * Nat.card C ≤ 2 * Nat.card V`. -/
@[expose] def IsTwoThirdsBalancedEdgeCut {V : Type u} (H : SimpleGraph V)
    (E' : Set (Sym2 V)) : Prop :=
  E' ⊆ H.edgeSet ∧
    ∀ C : (H.deleteEdges E').ConnectedComponent, 3 * Nat.card C ≤ 2 * Nat.card V

/-- Every exact `(1/2)`-balanced edge cut is a `(2/3)`-balanced edge cut. -/
theorem IsBalancedEdgeCut.isTwoThirdsBalancedEdgeCut {V : Type u} {H : SimpleGraph V}
    {E' : Set (Sym2 V)} (h : IsBalancedEdgeCut H E') :
    IsTwoThirdsBalancedEdgeCut H E' :=
  ⟨h.subset_edgeSet, fun C ↦ by have hC := h.two_mul_natCard_le C; omega⟩

/-- Monotonicity of `IsTwoThirdsBalancedEdgeCut` under enlarging the deleted edge subset within
`H.edgeSet`. -/
theorem IsTwoThirdsBalancedEdgeCut.mono {V : Type u} [Finite V] {H : SimpleGraph V}
    {E₁ E₂ : Set (Sym2 V)} (h₁ : IsTwoThirdsBalancedEdgeCut H E₁) (h₁₂ : E₁ ⊆ E₂)
    (h₂ : E₂ ⊆ H.edgeSet) : IsTwoThirdsBalancedEdgeCut H E₂ := by
  refine ⟨h₂, fun C₂ ↦ ?_⟩
  induction C₂ using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    have hle : H.deleteEdges E₂ ≤ H.deleteEdges E₁ := SimpleGraph.deleteEdges_anti h₁₂
    have hsub :
        ((H.deleteEdges E₂).connectedComponentMk v).supp ⊆
          ((H.deleteEdges E₁).connectedComponentMk v).supp :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_supp_subset_supp hle _ rfl
    have hcard :
        Nat.card ((H.deleteEdges E₂).connectedComponentMk v) ≤
          Nat.card ((H.deleteEdges E₁).connectedComponentMk v) := by
      rw [← SimpleGraph.ConnectedComponent.ncard_supp,
        ← SimpleGraph.ConnectedComponent.ncard_supp]
      exact Set.ncard_le_ncard hsub
    exact le_trans (Nat.mul_le_mul_left 3 hcard)
      (h₁.right ((H.deleteEdges E₁).connectedComponentMk v))

/-- Whenever `|V| = 0` or `2 ≤ |V|`, deleting all edges of `H` gives a `(2/3)`-balanced edge
cut. -/
theorem isTwoThirdsBalancedEdgeCut_edgeSet {V : Type u} [Finite V] (H : SimpleGraph V)
    (hV : Nat.card V = 0 ∨ 2 ≤ Nat.card V) :
    IsTwoThirdsBalancedEdgeCut H H.edgeSet :=
  (isBalancedEdgeCut_edgeSet H hV).isTwoThirdsBalancedEdgeCut

/-- On `Fin 2`, `(2/3)`-balance coincides with exact `(1/2)`-balance. -/
theorem isTwoThirdsBalancedEdgeCut_fin2_iff (H : SimpleGraph (Fin 2))
    (E' : Set (Sym2 (Fin 2))) :
    IsTwoThirdsBalancedEdgeCut H E' ↔ IsBalancedEdgeCut H E' := by
  refine ⟨fun h ↦ ⟨h.left, fun C ↦ ?_⟩, fun h ↦ h.isTwoThirdsBalancedEdgeCut⟩
  have hC := h.right C
  rw [Nat.card_fin] at hC ⊢
  omega

/-- One-vertex sharpness: when `|V| = 1`, no subset `E' ⊆ P_2(V)` is a `(2/3)`-balanced edge
cut. -/
theorem not_isTwoThirdsBalancedEdgeCut_of_natCard_eq_one {V : Type u} (hV : Nat.card V = 1)
    (H : SimpleGraph V) (E' : Set (Sym2 V)) :
    ¬ IsTwoThirdsBalancedEdgeCut H E' := by
  intro hcut
  obtain ⟨_, ⟨v₀⟩⟩ := Nat.card_eq_one_iff_unique.mp hV
  let C := (H.deleteEdges E').connectedComponentMk v₀
  have hsupp : C.supp = Set.univ := by
    ext w
    rw [Subsingleton.elim w v₀]
    simp [C]
  have hcard : Nat.card C = 1 := by
    rw [← SimpleGraph.ConnectedComponent.ncard_supp, hsupp, Set.ncard_univ, hV]
  have hle := hcut.right C
  omega

private theorem sym2_map_mem_image_iff_pillar {V : Type u} {W : Type v} (f : V → W)
    (hf : Function.Injective f) {E' : Set (Sym2 V)} {u v : V} :
    s(f u, f v) ∈ Sym2.map f '' E' ↔ s(u, v) ∈ E' := by
  constructor
  · rintro ⟨e, he, hfe⟩
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff] at hfe
      rcases hfe with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [← hf hx, ← hf hy]; exact he
      · rw [← hf hx, ← hf hy, Sym2.eq_swap]; exact he
  · intro huv
    exact ⟨s(u, v), huv, rfl⟩

private def isoDeleteEdgesPillar {V : Type u} {W : Type v} {H₁ : SimpleGraph V}
    {H₂ : SimpleGraph W} (φ : H₁ ≃g H₂) (E' : Set (Sym2 V)) :
    H₁.deleteEdges E' ≃g H₂.deleteEdges (Sym2.map φ '' E') where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.deleteEdges_adj, RelIso.coe_fn_toEquiv]
    rw [φ.map_rel_iff]
    constructor <;> rintro ⟨hadj, hnot⟩
    · refine ⟨hadj, fun hmem ↦ hnot ((sym2_map_mem_image_iff_pillar φ φ.injective).mpr hmem)⟩
    · refine ⟨hadj, fun hmem ↦ hnot ((sym2_map_mem_image_iff_pillar φ φ.injective).mp hmem)⟩

/-- Isomorphism invariance of `IsTwoThirdsBalancedEdgeCut`. -/
theorem SimpleGraph.Iso.isTwoThirdsBalancedEdgeCut_image_iff {V : Type u} {W : Type v}
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (φ : H₁ ≃g H₂) (E' : Set (Sym2 V)) :
    IsTwoThirdsBalancedEdgeCut H₁ E' ↔
      IsTwoThirdsBalancedEdgeCut H₂ (Sym2.map φ '' E') := by
  have hcardVW : Nat.card V = Nat.card W := Nat.card_congr φ.toEquiv
  have hiso := isoDeleteEdgesPillar φ E'
  constructor
  · intro h₁
    refine ⟨?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H₁.Adj u v := (H₁.mem_edgeSet).mp (h₁.left he)
        simpa [Sym2.map_mk, SimpleGraph.mem_edgeSet] using (φ.map_rel_iff).mpr huv
    · intro C₂
      obtain ⟨C₁, rfl⟩ := hiso.connectedComponentEquiv.surjective C₂
      have hcardC : Nat.card C₁ = Nat.card (hiso.connectedComponentEquiv C₁) :=
        Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp hiso C₁)
      rw [← hcardC, ← hcardVW]
      exact h₁.right C₁
  · intro h₂
    refine ⟨?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hmem : s(φ u, φ v) ∈ Sym2.map φ '' E' := ⟨s(u, v), he, rfl⟩
        have hadj : H₂.Adj (φ u) (φ v) := (H₂.mem_edgeSet).mp (h₂.left hmem)
        exact (H₁.mem_edgeSet).mpr ((φ.map_rel_iff).mp hadj)
    · intro C₁
      have hcardC : Nat.card C₁ = Nat.card (hiso.connectedComponentEquiv C₁) :=
        Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp hiso C₁)
      rw [hcardC, hcardVW]
      exact h₂.right (hiso.connectedComponentEquiv C₁)

/-- **Chuzhoy--Gao--Li--Nanongkai--Peng--Saranurak Deterministic Bicriteria Balanced Cut
Theorem**: for every fixed `α > 0`, there exist constants `C ≥ 1`, `c > 0`, a word-length
multiplier `K ≥ 4`, and a deterministic bounded-word RAM program `P` such that for every `n ≥ 2`,
every simple graph `H : SimpleGraph (Fin n)`, every simple edge list `L` representing `H`, and
every word bound `W ≥ balWordBound K n = 2 ^ (K * Nat.clog 2 n)`, `P` halts on `graphEncode n L`
within `⌊C * (n + |E(H)|)^{1 + α}⌋` steps with memory `μ` whose decoded edge cut
`decodedEdgeCut n L μ` is a `(2/3)`-balanced edge cut of `H` (every connected component of
`H.deleteEdges E'` has size at most `2 * n / 3`, strictly weaker than exact `(1/2)`-balance
`IsBalancedEdgeCut`) of cardinality at most `C * (max 2 (log₂ n))^c * minBalancedEdgeCut H`
(compared against the exact `(1/2)`-balanced optimum).

Reference: J. Chuzhoy, Y. Gao, J. Li, D. Nanongkai, R. Peng, and T. Saranurak, "A deterministic
algorithm for balanced cut with applications to dynamic connectivity, flows, and beyond",
*Proceedings of the 61st IEEE Annual Symposium on Foundations of Computer Science (FOCS 2020)*,
IEEE, 2020, pp. 1158--1167. -/
megatheorem cglnps_bicriteria_balancedEdgeCut {α : ℝ} (hα : 0 < α) :
    ∃ (C c : ℝ) (K : ℕ) (P : WordRAM.Program),
      1 ≤ C ∧ 0 < c ∧ 4 ≤ K ∧
        ∀ (n : ℕ), 2 ≤ n →
          ∀ (H : SimpleGraph (Fin n)) (L : List (Fin n × Fin n)),
            IsSimpleEdgeList n L H →
              ∀ (W : ℕ), balWordBound K n ≤ W →
                ∃ μ : ℕ → ℕ,
                  P.OutputsWithin W (graphEncode n L)
                    (Nat.floor (C * ((n + L.length : ℕ) : ℝ) ^ (1 + α))) μ ∧
                  IsTwoThirdsBalancedEdgeCut H (decodedEdgeCut n L μ : Set (Sym2 (Fin n))) ∧
                  ((decodedEdgeCut n L μ).card : ℝ) ≤
                    C * (max 2 (Real.logb 2 (n : ℝ))) ^ c * (minBalancedEdgeCut H : ℝ)

/-- Canonical `Θ(log n)`-bit specialization of `cglnps_bicriteria_balancedEdgeCut` at word bound
`W_n = balWordBound K n` and canonical edge list `canonEdges H`, recording the tight logarithmic
bit-width bounds `log₂ n ≤ Nat.clog 2 W_n = K * Nat.clog 2 n ≤ 2 * K * log₂ n`. -/
@[megatheorem_corollary]
theorem cglnps_bicriteria_balancedEdgeCut_canonEdges {α : ℝ} (hα : 0 < α) :
    ∃ (C c : ℝ) (K : ℕ) (P : WordRAM.Program),
      1 ≤ C ∧ 0 < c ∧ 4 ≤ K ∧
        (∀ n : ℕ, 2 ≤ n →
          Real.logb 2 (n : ℝ) ≤ (Nat.clog 2 (balWordBound K n) : ℝ) ∧
            (Nat.clog 2 (balWordBound K n) : ℝ) ≤ 2 * (K : ℝ) * Real.logb 2 (n : ℝ) ∧
            Nat.clog 2 (balWordBound K n) = K * Nat.clog 2 n) ∧
        ∀ (n : ℕ), 2 ≤ n →
          ∀ (H : SimpleGraph (Fin n)),
            ∃ μ : ℕ → ℕ,
              P.OutputsWithin (balWordBound K n) (graphEncode n (canonEdges H))
                (Nat.floor (C * ((n + H.edgeSet.ncard : ℕ) : ℝ) ^ (1 + α))) μ ∧
              IsTwoThirdsBalancedEdgeCut H
                (decodedEdgeCut n (canonEdges H) μ : Set (Sym2 (Fin n))) ∧
              ((decodedEdgeCut n (canonEdges H) μ).card : ℝ) ≤
                C * (max 2 (Real.logb 2 (n : ℝ))) ^ c * (minBalancedEdgeCut H : ℝ) := by
  obtain ⟨C, c, K, P, hC, hc, hK, hmain⟩ := cglnps_bicriteria_balancedEdgeCut hα
  refine ⟨C, c, K, P, hC, hc, hK, ?_, ?_⟩
  · intro n hn
    have hclog : Nat.clog 2 (balWordBound K n) = K * Nat.clog 2 n := clog_balWordBound K n
    have hbounds := real_logb_le_mul_clog (K := K) (n := n) (by omega) hn
    rw [hclog]
    exact ⟨by exact_mod_cast hbounds.left, by exact_mod_cast hbounds.right, rfl⟩
  · intro n hn H
    have hL : IsSimpleEdgeList n (canonEdges H) H := isSimpleEdgeList_canonEdges n H
    simpa only [hL.length_eq] using hmain n hn H (canonEdges H) hL (balWordBound K n) le_rfl

/-- Exact zero-cut preservation and capped integer-exponent corollary of
`cglnps_bicriteria_balancedEdgeCut`: replacing `c` by `Nat.ceil c ≥ 1` gives an integer-power
polylogarithmic approximation capped by `|E(H)|`, and when `IsBalancedEdgeCut H ∅` holds the
output edge cut is empty. -/
@[megatheorem_corollary]
theorem cglnps_bicriteria_balancedEdgeCut_zero_or_intExp {α : ℝ} (hα : 0 < α) :
    ∃ (C c : ℝ) (K : ℕ) (P : WordRAM.Program),
      1 ≤ C ∧ 0 < c ∧ 4 ≤ K ∧ 1 ≤ Nat.ceil c ∧
        ∀ (n : ℕ), 2 ≤ n →
          ∀ (H : SimpleGraph (Fin n)) (L : List (Fin n × Fin n)),
            IsSimpleEdgeList n L H →
              ∀ (W : ℕ), balWordBound K n ≤ W →
                ∃ μ : ℕ → ℕ,
                  P.OutputsWithin W (graphEncode n L)
                    (Nat.floor (C * ((n + H.edgeSet.ncard : ℕ) : ℝ) ^ (1 + α))) μ ∧
                  IsTwoThirdsBalancedEdgeCut H
                    (decodedEdgeCut n L μ : Set (Sym2 (Fin n))) ∧
                  ((decodedEdgeCut n L μ).card : ℝ) ≤
                    min (H.edgeSet.ncard : ℝ)
                      (C * (max 2 (Real.logb 2 (n : ℝ))) ^ (Nat.ceil c) *
                        (minBalancedEdgeCut H : ℝ)) ∧
                  (IsBalancedEdgeCut H ∅ → decodedEdgeCut n L μ = ∅) := by
  obtain ⟨C, c, K, P, hC, hc, hK, hmain⟩ := cglnps_bicriteria_balancedEdgeCut hα
  have hceil : 1 ≤ Nat.ceil c := Nat.one_le_ceil_iff.mpr hc
  refine ⟨C, c, K, P, hC, hc, hK, hceil, ?_⟩
  intro n hn H L hL W hW
  obtain ⟨μ, hOut, hBal, hCard⟩ := hmain n hn H L hL W hW
  refine ⟨μ, ?_, hBal, ?_, ?_⟩
  · simpa only [hL.length_eq] using hOut
  · refine le_min ?_ ?_
    · have hle : (decodedEdgeCut n L μ).card ≤ H.edgeSet.ncard := by
        rw [← hL.length_eq]
        exact (hL.card_decodedEdgeCut μ).right
      exact_mod_cast hle
    · have hmax : 1 ≤ max 2 (Real.logb 2 (n : ℝ)) := by norm_num
      have hpow :
          (max 2 (Real.logb 2 (n : ℝ))) ^ c ≤
            (max 2 (Real.logb 2 (n : ℝ))) ^ ((Nat.ceil c : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hmax (Nat.le_ceil c)
      rw [Real.rpow_natCast] at hpow
      have hC0 : 0 ≤ C := by linarith
      have hOpt0 : 0 ≤ (minBalancedEdgeCut H : ℝ) := Nat.cast_nonneg _
      have hR :
          C * (max 2 (Real.logb 2 (n : ℝ))) ^ c * (minBalancedEdgeCut H : ℝ) ≤
            C * (max 2 (Real.logb 2 (n : ℝ))) ^ (Nat.ceil c) * (minBalancedEdgeCut H : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC0) hOpt0
      exact le_trans hCard hR
  · intro hEmpty
    have hcardV : Nat.card (Fin n) ≠ 1 := by simp only [Nat.card_fin]; omega
    have hopt0 : minBalancedEdgeCut H = 0 := (minBalancedEdgeCut_eq_zero_iff H hcardV).mpr hEmpty
    rw [hopt0, Nat.cast_zero, mul_zero] at hCard
    have hle0 : ((decodedEdgeCut n L μ).card : ℝ) ≤ 0 := hCard
    have hcard0 : (decodedEdgeCut n L μ).card = 0 := by
      have : ((decodedEdgeCut n L μ).card : ℤ) ≤ 0 := by exact_mod_cast hle0
      omega
    exact Finset.card_eq_zero.mp hcard0

/-- Arbitrary-finite-vertex-type corollary of `cglnps_bicriteria_balancedEdgeCut`: for every
finite type `V : Type u` with `2 ≤ Nat.card V`, every simple graph `H : SimpleGraph V`, and every
bijection `φ : V ≃ Fin (Nat.card V)`, running `P` on the transported canonical encoding
`graphEncode (Nat.card V) (canonEdges (H.comap φ.symm))` under `balWordBound K (Nat.card V)`
produces a `(2/3)`-balanced edge cut of `H` via pullback along `φ.symm` within the same step and
approximation bounds. -/
@[megatheorem_corollary]
theorem cglnps_bicriteria_balancedEdgeCut_finite {α : ℝ} (hα : 0 < α) :
    ∃ (C c : ℝ) (K : ℕ) (P : WordRAM.Program),
      1 ≤ C ∧ 0 < c ∧ 4 ≤ K ∧
        ∀ {V : Type u} [Finite V], 2 ≤ Nat.card V →
          ∀ (H : SimpleGraph V) (φ : V ≃ Fin (Nat.card V)),
            ∃ μ : ℕ → ℕ,
              P.OutputsWithin (balWordBound K (Nat.card V))
                (graphEncode (Nat.card V) (canonEdges (H.comap φ.symm)))
                (Nat.floor (C * ((Nat.card V + H.edgeSet.ncard : ℕ) : ℝ) ^ (1 + α))) μ ∧
              IsTwoThirdsBalancedEdgeCut H
                (Sym2.map φ.symm ''
                  (decodedEdgeCut (Nat.card V) (canonEdges (H.comap φ.symm)) μ :
                    Set (Sym2 (Fin (Nat.card V))))) ∧
              ((Sym2.map φ.symm ''
                  (decodedEdgeCut (Nat.card V) (canonEdges (H.comap φ.symm)) μ :
                    Set (Sym2 (Fin (Nat.card V))))).ncard : ℝ) ≤
                C * (max 2 (Real.logb 2 (Nat.card V : ℝ))) ^ c *
                  (minBalancedEdgeCut H : ℝ) := by
  obtain ⟨C, c, K, P, hC, hc, hK, hmain⟩ := cglnps_bicriteria_balancedEdgeCut hα
  refine ⟨C, c, K, P, hC, hc, hK, ?_⟩
  intro V _ hV H φ
  let n := Nat.card V
  let Hφ : SimpleGraph (Fin n) := H.comap φ.symm
  let e : Hφ ≃g H :=
    { toEquiv := φ.symm
      map_rel_iff' := Iff.rfl }
  have hL : IsSimpleEdgeList n (canonEdges Hφ) Hφ := isSimpleEdgeList_canonEdges n Hφ
  obtain ⟨μ, hOut, hBal, hCard⟩ := hmain n hV Hφ (canonEdges Hφ) hL (balWordBound K n) le_rfl
  have hMapInj : Function.Injective (Sym2.map φ.symm) := Sym2.map.injective φ.symm.injective
  have hEdgeImg : Sym2.map φ.symm '' Hφ.edgeSet = H.edgeSet := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      induction y using Sym2.ind with
      | _ a b => exact hy
    · intro hx
      refine ⟨Sym2.map φ x, ?_, ?_⟩
      · induction x using Sym2.ind with
        | _ u v =>
          change H.Adj (φ.symm (φ u)) (φ.symm (φ v))
          simpa using hx
      · induction x using Sym2.ind with
        | _ u v => simp [Sym2.map_mk]
  have hEdgeCard : (canonEdges Hφ).length = H.edgeSet.ncard := by
    rw [hL.length_eq, ← hEdgeImg, Set.ncard_image_of_injective _ hMapInj]
  have hCutImg :
      (Sym2.map φ.symm ''
          (decodedEdgeCut n (canonEdges Hφ) μ : Set (Sym2 (Fin n)))).ncard =
        (decodedEdgeCut n (canonEdges Hφ) μ).card := by
    rw [Set.ncard_image_of_injective _ hMapInj, Set.ncard_coe_finset]
  refine ⟨μ, ?_, ?_, ?_⟩
  · simpa only [hEdgeCard] using hOut
  · exact (SimpleGraph.Iso.isTwoThirdsBalancedEdgeCut_image_iff e _).mp hBal
  · rw [hCutImg, ← SimpleGraph.Iso.minBalancedEdgeCut_eq e]
    exact hCard

/-! ### Standard-Lean-axioms base-case, separation, and lower-bound consistency checks -/

private def cliqueThreeTwoGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩)
    (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private theorem cliqueThreeTwoGraph_walk_lt_iff {u v : Fin 5}
    (p : cliqueThreeTwoGraph.Walk u v) :
    u.val < 3 ↔ v.val < 3 := by
  induction p with
  | nil => exact Iff.rfl
  | @cons a b _ hab _ ih =>
    have hside : a.val < 3 ↔ b.val < 3 := by
      rcases hab.right with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨fun _ ↦ hb, fun _ ↦ ha⟩
      · constructor <;> intro h <;> omega
    exact hside.trans ih

/-- Strict separation between `(2/3)`-balanced and exact `(1/2)`-balanced edge cuts:
on the `5`-vertex disjoint union `K_3 ⊔ K_2`, the empty edge cut `∅` is `(2/3)`-balanced yet
not `(1/2)`-balanced. -/
theorem exists_isTwoThirdsBalancedEdgeCut_not_isBalancedEdgeCut :
    ∃ H : SimpleGraph (Fin 5),
      IsTwoThirdsBalancedEdgeCut H ∅ ∧ ¬ IsBalancedEdgeCut H ∅ := by
  refine ⟨cliqueThreeTwoGraph, ⟨Set.empty_subset _, fun C ↦ ?_⟩, ?_⟩
  · induction C using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      rw [← SimpleGraph.ConnectedComponent.ncard_supp, Nat.card_fin]
      by_cases hv : v.val < 3
      · let S : Set (Fin 5) := { w | w.val < 3 }
        have hsub : ((cliqueThreeTwoGraph.deleteEdges ∅).connectedComponentMk v).supp ⊆ S := by
          intro w hw
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
            SimpleGraph.deleteEdges_empty] at hw
          obtain ⟨p⟩ := hw
          exact (cliqueThreeTwoGraph_walk_lt_iff p).mpr hv
        have himg : S ⊆ (fun i : Fin 3 ↦ (⟨i.val, by omega⟩ : Fin 5)) '' Set.univ :=
          fun w hw ↦ ⟨⟨w.val, hw⟩, Set.mem_univ _, Fin.ext rfl⟩
        have hS_card : S.ncard ≤ 3 :=
          le_trans (Set.ncard_le_ncard himg) (le_trans Set.ncard_image_le (by simp))
        have hC_le := (Set.ncard_le_ncard hsub).trans hS_card
        omega
      · let S : Set (Fin 5) := { w | 3 ≤ w.val }
        have hsub : ((cliqueThreeTwoGraph.deleteEdges ∅).connectedComponentMk v).supp ⊆ S := by
          intro w hw
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
            SimpleGraph.deleteEdges_empty] at hw
          obtain ⟨p⟩ := hw
          exact Nat.not_lt.mp fun hwlt ↦ hv ((cliqueThreeTwoGraph_walk_lt_iff p).mp hwlt)
        have himg : S ⊆ (fun i : Fin 2 ↦ (⟨3 + i.val, by omega⟩ : Fin 5)) '' Set.univ := by
          intro w hw
          have hkw : 3 ≤ w.val := hw
          exact ⟨⟨w.val - 3, by omega⟩, Set.mem_univ _, Fin.ext (by dsimp; omega)⟩
        have hS_card : S.ncard ≤ 2 :=
          le_trans (Set.ncard_le_ncard himg) (le_trans Set.ncard_image_le (by simp))
        have hC_le := (Set.ncard_le_ncard hsub).trans hS_card
        omega
  · intro hbal
    let C := (cliqueThreeTwoGraph.deleteEdges ∅).connectedComponentMk (0 : Fin 5)
    have h0 : (0 : Fin 5) ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    have h1 : (1 : Fin 5) ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
        SimpleGraph.deleteEdges_empty]
      exact (show cliqueThreeTwoGraph.Adj 1 0 from
        ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩).reachable
    have h2 : (2 : Fin 5) ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
        SimpleGraph.deleteEdges_empty]
      exact (show cliqueThreeTwoGraph.Adj 2 0 from
        ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩).reachable
    have hsub : ({(0 : Fin 5), 1, 2} : Set (Fin 5)) ⊆ C.supp := by
      rintro x (rfl | rfl | rfl) <;> assumption
    have h3 : 3 ≤ ({(0 : Fin 5), 1, 2} : Set (Fin 5)).ncard := by
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    have hcardC : 3 ≤ Nat.card C := by
      rw [← SimpleGraph.ConnectedComponent.ncard_supp]
      exact h3.trans (Set.ncard_le_ncard hsub)
    have hle := hbal.two_mul_natCard_le C
    rw [Nat.card_fin] at hle
    omega

example :
    ∃ μ : ℕ → ℕ,
      twoVertexGraphProg.OutputsWithin (balWordBound 4 2)
        (graphEncode 2 (canonEdges (⊤ : SimpleGraph (Fin 2)))) 5 μ ∧
      IsTwoThirdsBalancedEdgeCut (⊤ : SimpleGraph (Fin 2))
        (decodedEdgeCut 2 (canonEdges (⊤ : SimpleGraph (Fin 2))) μ) ∧
      IsBalancedEdgeCut (⊤ : SimpleGraph (Fin 2))
        (decodedEdgeCut 2 (canonEdges (⊤ : SimpleGraph (Fin 2))) μ) ∧
      (decodedEdgeCut 2 (canonEdges (⊤ : SimpleGraph (Fin 2))) μ).card = 1 ∧
      minBalancedEdgeCut (⊤ : SimpleGraph (Fin 2)) = 1 := by
  obtain ⟨μ, hOut, hBal, hCard⟩ :=
    twoVertexGraphProg_outputsWithin_balancedEdgeCut
      (isSimpleEdgeList_canonEdges 2 (⊤ : SimpleGraph (Fin 2))) le_rfl
  rw [minBalancedEdgeCut_completeGraph_two] at hCard
  exact ⟨μ, hOut, hBal.isTwoThirdsBalancedEdgeCut, hBal, hCard,
    minBalancedEdgeCut_completeGraph_two⟩

example (k : ℕ) :
    IsTwoThirdsBalancedEdgeCut (disjointCliquesGraph k) ∅ ∧
      IsBalancedEdgeCut (disjointCliquesGraph k) ∅ ∧
      minBalancedEdgeCut (disjointCliquesGraph k) = 0 :=
  ⟨(isBalancedEdgeCut_disjointCliquesGraph_empty k).isTwoThirdsBalancedEdgeCut,
    isBalancedEdgeCut_disjointCliquesGraph_empty k,
    minBalancedEdgeCut_disjointCliquesGraph k⟩

example (P : WordRAM.Program) (W : ℕ) (C c : ℝ) :
    ∃ (H : SimpleGraph (Fin 6)) (L : List (Fin 6 × Fin 6)),
      H.edgeSet.ncard = 3 ∧ L.length = 3 ∧ IsSimpleEdgeList 6 L H ∧
        ∀ μ : ℕ → ℕ,
          P.OutputsWithin W (graphEncode 6 L) 2 μ →
          IsBalancedEdgeCut H (decodedEdgeCut 6 L μ) →
          ¬ (((decodedEdgeCut 6 L μ).card : ℝ) ≤
            C * (max 2 (Real.logb 2 (6 : ℕ))) ^ c * (minBalancedEdgeCut H : ℝ)) :=
  wordRAM_balancedEdgeCut_cellProbe_lower_bound P W C c (m := 3) le_rfl

end PaperLib.Computability
