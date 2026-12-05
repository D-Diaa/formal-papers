/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChordDiagram.PartialMatching
public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Combinatorics.NoncrossingPartition.PerfectMatching

import PaperLib.RingTheory.HabiroRing.QAnalogue
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.ChordDiagram

/-!
# Touchard–Riordan Polynomials, Matching Crossings, and the Motzkin Triangle

This module develops the chord-crossing generating polynomials for perfect and partial matchings
on `Fin n`, together with the Motzkin triangle $M_{n, k} = \binom{n}{2k} C_k$ counting
non-crossing partial matchings on `Fin n` with $k$ chords, and proves the Dyck-path crossing
recurrence used for the Touchard–Riordan formula
(`PaperLib.Combinatorics.ChordDiagram.TouchardRiordan`).

## Main declarations

- **Arc-crossing statistic**: `TauCeti.PerfectMatching.crossings`,
  `TauCeti.PartialMatching.arcCrossings`,
  `TauCeti.PartialMatching.arcCrossings_equivPerfectMatching`,
  `TauCeti.PartialMatching.arcCrossings_eq_zero_iff_isNoncrossingMatching`,
  `TauCeti.PerfectMatching.crossings_eq_zero_iff_isNoncrossingMatching`,
  `TauCeti.PartialMatching.supportPerfectEquiv`.
- **Touchard–Riordan polynomials**: `TauCeti.touchardRiordanPoly`,
  `TauCeti.partialTouchardRiordanPoly`, `TauCeti.partialTouchardRiordanPoly_eq_choose_mul`,
  `TauCeti.touchardRiordanPoly_eval_one`, `TauCeti.touchardRiordanPoly_eval_zero`,
  `TauCeti.partialTouchardRiordanPoly_eval_one`,
  `TauCeti.partialTouchardRiordanPoly_eval_zero`.
- **Motzkin triangle and non-crossing matchings**: `Nat.motzkinTriangle`,
  `Nat.sum_motzkinTriangle_eq_motzkin`, `TauCeti.card_noncrossing_partialMatching`,
  `TauCeti.card_noncrossing_partialMatching_total`.
- **Dyck-path crossing weight**: `TauCeti.dyckQWeight`,
  `TauCeti.touchardRiordanPoly_eq_dyckQWeight`.
-/

@[expose] public section

open Finset Polynomial
open scoped Nat

namespace TauCeti

/-! ### Pure arc-crossing statistic on partial and perfect matchings -/

section ArcCrossings

/-- The number of pairs of crossing chords `(a₁, b₁), (a₂, b₂)` (`a₁ < a₂ < b₁ < b₂`) in a
partial matching `M : PartialMatching a b`. Unlike `PartialMatching.crossings`, isolated vertices
do not contribute. -/
def PartialMatching.arcCrossings {a b : ℕ} (M : PartialMatching a b) : ℕ :=
  ((M.arcs ×ˢ M.arcs).filter fun p ↦ p.1.1 < p.2.1 ∧ p.2.1 < p.1.2 ∧ p.1.2 < p.2.2).card

/-- Definitional expansion of `PartialMatching.arcCrossings`. -/
theorem PartialMatching.arcCrossings_def {a b : ℕ} (M : PartialMatching a b) :
    M.arcCrossings =
      ((M.arcs ×ˢ M.arcs).filter
        fun p ↦ p.1.1 < p.2.1 ∧ p.2.1 < p.1.2 ∧ p.1.2 < p.2.2).card :=
  rfl

/-- The number of crossing pairs of chords in a perfect matching
`M : PerfectMatching (Fin (2 * m))`. -/
def PerfectMatching.crossings {m : ℕ} (M : PerfectMatching (Fin (2 * m))) : ℕ :=
  ((PartialMatching.equivPerfectMatching m).symm M).arcCrossings

/-- Definitional expansion of `PerfectMatching.crossings`. -/
theorem PerfectMatching.crossings_def {m : ℕ} (M : PerfectMatching (Fin (2 * m))) :
    M.crossings = ((PartialMatching.equivPerfectMatching m).symm M).arcCrossings :=
  rfl

/-- Compatibility of `arcCrossings` with `PartialMatching.equivPerfectMatching`. -/
@[simp, grind =]
theorem PartialMatching.arcCrossings_equivPerfectMatching {m : ℕ}
    (M : PartialMatching (2 * m) m) :
    (PartialMatching.equivPerfectMatching m M).crossings = M.arcCrossings := by
  rw [PerfectMatching.crossings_def, Equiv.symm_apply_apply]

/-- For a partial matching on `Fin (2 * m)` with `m` arcs, `arcCrossings` coincides with
`PartialMatching.crossings` because there are no isolated vertices. -/
theorem PartialMatching.arcCrossings_eq_crossings_of_perfect {m : ℕ}
    (M : PartialMatching (2 * m) m) :
    M.arcCrossings = M.crossings := by
  have hiso : M.isolated = ∅ := by
    have hcard := M.two_mul_add_card_isolated
    exact Finset.card_eq_zero.mp (by omega)
  rw [PartialMatching.crossings_def, PartialMatching.arcCrossings_def, hiso]
  simp

/-- Embedding a partial matching along an order embedding `e : Fin a ↪o Fin n` preserves
`arcCrossings` (isolated vertices do not affect chord crossings). -/
theorem PartialMatching.arcCrossings_embed {a b n : ℕ} (M : PartialMatching a b)
    (e : Fin a ↪o Fin n) :
    (M.embed e).arcCrossings = M.arcCrossings := by
  classical
  let emb : (Fin a × Fin a) ↪ (Fin n × Fin n) :=
    ⟨fun p ↦ (e p.1, e p.2), fun p q h ↦
      Prod.ext (e.injective (Prod.ext_iff.mp h).1) (e.injective (Prod.ext_iff.mp h).2)⟩
  have harcs : (M.embed e).arcs = M.arcs.map emb := by
    ext ⟨u, v⟩
    simp only [PartialMatching.mem_arcs_iff, Finset.mem_map]
    constructor
    · rintro ⟨huv, heq⟩
      by_cases hu : u ∈ Set.range e
      · obtain ⟨x, rfl⟩ := hu
        rw [PartialMatching.embed_apply_mem] at heq
        exact ⟨(x, M.val x), ⟨e.lt_iff_lt.mp (heq ▸ huv), rfl⟩, Prod.ext rfl heq⟩
      · rw [PartialMatching.embed_apply_notMem _ _ hu] at heq
        exact absurd (heq ▸ huv) (lt_irrefl u)
    · rintro ⟨⟨x, y⟩, ⟨hxy, heq⟩, hpair⟩
      have hu : e x = u := (Prod.ext_iff.mp hpair).1
      have hv : e y = v := (Prod.ext_iff.mp hpair).2
      subst hu; subst hv
      exact ⟨e.lt_iff_lt.mpr hxy, by rw [PartialMatching.embed_apply_mem, heq]⟩
  rw [PartialMatching.arcCrossings_def, PartialMatching.arcCrossings_def, harcs]
  simp only [Finset.card_filter, Finset.sum_product, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  change (if e p.1 < e q.1 ∧ e q.1 < e p.2 ∧ e p.2 < e q.2 then 1 else 0) = _
  simp only [e.lt_iff_lt]

/-- A partial matching `M : PartialMatching a b` has `arcCrossings = 0` if and only if its
underlying involution satisfies `Equiv.Perm.IsNoncrossingMatching`. -/
theorem PartialMatching.arcCrossings_eq_zero_iff_isNoncrossingMatching {a b : ℕ}
    (M : PartialMatching a b) :
    M.arcCrossings = 0 ↔ M.val.IsNoncrossingMatching := by
  rw [PartialMatching.arcCrossings_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Equiv.Perm.isNoncrossingMatching_iff]
  constructor
  · intro h x y hxy hyx hxx
    have hx : (x, M.val x) ∈ M.arcs :=
      (PartialMatching.mem_arcs_iff M _).mpr ⟨lt_trans hxy hyx, rfl⟩
    have hy : (y, M.val y) ∈ M.arcs :=
      (PartialMatching.mem_arcs_iff M _).mpr ⟨lt_trans hyx hxx, rfl⟩
    have hmem : ((x, M.val x), (y, M.val y)) ∈ M.arcs ×ˢ M.arcs := Finset.mem_product.mpr ⟨hx, hy⟩
    exact h hmem ⟨hxy, hyx, hxx⟩
  · intro h ⟨p, q⟩ hpq hcross
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    rcases (PartialMatching.mem_arcs_iff M p).mp hp with ⟨_, hp_eq⟩
    rcases (PartialMatching.mem_arcs_iff M q).mp hq with ⟨_, hq_eq⟩
    exact h hcross.1 (hp_eq ▸ hcross.2.1) (hp_eq ▸ hq_eq ▸ hcross.2.2)

/-- A perfect matching `M : PerfectMatching (Fin (2 * m))` has `crossings = 0` if and only if its
underlying involution is a non-crossing matching. -/
theorem PerfectMatching.crossings_eq_zero_iff_isNoncrossingMatching {m : ℕ}
    (M : PerfectMatching (Fin (2 * m))) :
    M.crossings = 0 ↔ M.val.IsNoncrossingMatching := by
  rw [PerfectMatching.crossings_def,
    PartialMatching.arcCrossings_eq_zero_iff_isNoncrossingMatching,
    PartialMatching.equivPerfectMatching_symm_apply_val]

/-- For a partial matching `M` with `b` arcs, its non-isolated vertices (endpoints of chords) form
a subset of `Fin a` of cardinality `2 * b`. -/
def PartialMatching.matchedSupport {a b : ℕ} (M : PartialMatching a b) : Finset (Fin a) :=
  Finset.univ.filter fun x ↦ M.val x ≠ x

/-- Definitional expansion of `PartialMatching.matchedSupport`. -/
theorem PartialMatching.matchedSupport_def {a b : ℕ} (M : PartialMatching a b) :
    M.matchedSupport = Finset.univ.filter fun x ↦ M.val x ≠ x :=
  rfl

@[simp, grind =]
theorem PartialMatching.mem_matchedSupport_iff {a b : ℕ} (M : PartialMatching a b) (x : Fin a) :
    x ∈ M.matchedSupport ↔ M.val x ≠ x := by
  simp [PartialMatching.matchedSupport_def]

/-- The matched support of `M : PartialMatching a b` has cardinality `2 * b`. -/
@[simp, grind =]
theorem PartialMatching.card_matchedSupport {a b : ℕ} (M : PartialMatching a b) :
    M.matchedSupport.card = 2 * b := by
  have hcomp : M.matchedSupport = M.isolatedᶜ := by
    ext x
    simp [PartialMatching.mem_matchedSupport_iff, PartialMatching.mem_isolated_iff]
  rw [hcomp, Finset.card_compl, Fintype.card_fin]
  have h := M.two_mul_add_card_isolated
  omega

/-- Canonical decomposition of a partial matching `M : PartialMatching a b` into its `2 * b`-element
matched support `S` and a perfect matching on `Fin (2 * b)` obtained by order-preserving
restriction. -/
noncomputable def PartialMatching.supportPerfectEquiv (a b : ℕ) :
    PartialMatching a b ≃
      {S : Finset (Fin a) // S.card = 2 * b} × PerfectMatching (Fin (2 * b)) where
  toFun M :=
    let e : Fin (2 * b) ↪o Fin a := M.matchedSupport.orderEmbOfFin M.card_matchedSupport
    have hfix : ∀ y : Fin a, y ∉ Set.range e → M.val y = y := by
      intro y hy
      by_contra hne
      have hmem : y ∈ (M.matchedSupport : Set (Fin a)) :=
        (PartialMatching.mem_matchedSupport_iff M y).mpr hne
      rw [← Finset.range_orderEmbOfFin M.matchedSupport M.card_matchedSupport] at hmem
      exact hy hmem
    (⟨M.matchedSupport, M.card_matchedSupport⟩,
      PartialMatching.equivPerfectMatching b (M.restrict e hfix))
  invFun p :=
    ((PartialMatching.equivPerfectMatching b).symm p.2).embed (p.1.1.orderEmbOfFin p.1.2)
  left_inv M := by
    dsimp only
    rw [Equiv.symm_apply_apply]
    ext x
    by_cases hx : x ∈ M.matchedSupport
    · have hmem : x ∈ Set.range (M.matchedSupport.orderEmbOfFin M.card_matchedSupport) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := hmem
      rw [PartialMatching.embed_apply_mem, PartialMatching.restrict_apply]
    · have hnot : x ∉ Set.range (M.matchedSupport.orderEmbOfFin M.card_matchedSupport) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      rw [PartialMatching.embed_apply_notMem _ _ hnot]
      have hfix : M.val x = x := by
        by_contra hne
        exact hx ((PartialMatching.mem_matchedSupport_iff M x).mpr hne)
      exact congrArg Fin.val hfix.symm
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, D⟩
    set e := S.orderEmbOfFin hS
    set M := ((PartialMatching.equivPerfectMatching b).symm D).embed e
    have hsupp : M.matchedSupport = S := by
      ext y
      rw [PartialMatching.mem_matchedSupport_iff]
      constructor
      · intro hne
        by_contra hy
        have hnot : y ∉ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy
        exact hne (PartialMatching.embed_apply_notMem _ e hnot)
      · intro hy
        have hmem : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy
        obtain ⟨i, rfl⟩ := hmem
        rw [PartialMatching.embed_apply_mem]
        intro heq
        have hi := e.injective heq
        rw [PartialMatching.equivPerfectMatching_symm_apply_val] at hi
        exact D.apply_ne i hi
    refine Prod.ext (Subtype.ext hsupp) ?_
    apply Subtype.ext
    ext i
    set eM := M.matchedSupport.orderEmbOfFin M.card_matchedSupport
    have hcast : ∀ j, eM j = e j := fun j ↦ by simp [eM, e, hsupp]
    have hfixM : ∀ y : Fin a, y ∉ Set.range eM → M.val y = y := fun y hy ↦ by
      by_contra hne
      have hmem : y ∈ (M.matchedSupport : Set (Fin a)) :=
        (PartialMatching.mem_matchedSupport_iff M y).mpr hne
      rw [← Finset.range_orderEmbOfFin M.matchedSupport M.card_matchedSupport] at hmem
      exact hy hmem
    have hval := PartialMatching.restrict_apply M eM hfixM i
    have heq : e (((PartialMatching.equivPerfectMatching b)
        (M.restrict eM hfixM)).val i) = e (D.val i) := by
      rw [PartialMatching.equivPerfectMatching_apply_val, ← hcast, hval, hcast,
        PartialMatching.embed_apply_mem, PartialMatching.equivPerfectMatching_symm_apply_val]
    exact congrArg Fin.val (e.injective heq)

/-- The decomposition `supportPerfectEquiv` preserves `arcCrossings`. -/
@[simp, grind =]
theorem PartialMatching.arcCrossings_supportPerfectEquiv_symm {a b : ℕ}
    (S : {S : Finset (Fin a) // S.card = 2 * b}) (D : PerfectMatching (Fin (2 * b))) :
    ((PartialMatching.supportPerfectEquiv a b).symm (S, D)).arcCrossings = D.crossings := by
  dsimp only [PartialMatching.supportPerfectEquiv, Equiv.coe_fn_symm_mk]
  rw [PartialMatching.arcCrossings_embed, PerfectMatching.crossings_def]

/-- The forward map `supportPerfectEquiv` preserves `arcCrossings`. -/
@[simp, grind =]
theorem PartialMatching.arcCrossings_supportPerfectEquiv {a b : ℕ} (M : PartialMatching a b) :
    (PartialMatching.supportPerfectEquiv a b M).2.crossings = M.arcCrossings := by
  have h := PartialMatching.arcCrossings_supportPerfectEquiv_symm
    (PartialMatching.supportPerfectEquiv a b M).1 (PartialMatching.supportPerfectEquiv a b M).2
  simpa using h.symm

end ArcCrossings

/-! ### Touchard–Riordan polynomials and the Motzkin triangle -/

section TouchardRiordanDefs

/-- The **Touchard–Riordan polynomial** $T_{2m}(X) \in \mathbb{Z}[X]$, defined as the crossing
generating polynomial $\sum_{M} X^{\mathrm{cr}(M)}$ over all perfect matchings `M` of
`Fin (2 * m)`. -/
noncomputable def touchardRiordanPoly (m : ℕ) : ℤ[X] :=
  ∑ M : PerfectMatching (Fin (2 * m)), (X : ℤ[X]) ^ M.crossings

/-- Definitional expansion of `touchardRiordanPoly`. -/
theorem touchardRiordanPoly_def (m : ℕ) :
    touchardRiordanPoly m = ∑ M : PerfectMatching (Fin (2 * m)), (X : ℤ[X]) ^ M.crossings :=
  rfl

/-- The **partial-matching Touchard–Riordan polynomial** $T_{n, j}(X) \in \mathbb{Z}[X]$, defined
as $\sum_{M \in \mathrm{Mat}_{n, j}} X^{\mathrm{cr}(M)}$ over all partial matchings on `Fin n`
with `j` chords. -/
noncomputable def partialTouchardRiordanPoly (n j : ℕ) : ℤ[X] :=
  ∑ M : PartialMatching n j, (X : ℤ[X]) ^ M.arcCrossings

/-- Definitional expansion of `partialTouchardRiordanPoly`. -/
theorem partialTouchardRiordanPoly_def (n j : ℕ) :
    partialTouchardRiordanPoly n j = ∑ M : PartialMatching n j, (X : ℤ[X]) ^ M.arcCrossings :=
  rfl

/-- Factorization $T_{n, j}(X) = \binom{n}{2j} T_{2j}(X)$ of the partial-matching crossing
generating polynomial. -/
theorem partialTouchardRiordanPoly_eq_choose_mul (n j : ℕ) :
    partialTouchardRiordanPoly n j = (Nat.choose n (2 * j) : ℤ[X]) * touchardRiordanPoly j := by
  rw [partialTouchardRiordanPoly_def, touchardRiordanPoly_def]
  rw [← Equiv.sum_comp (PartialMatching.supportPerfectEquiv n j).symm]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ S : {S : Finset (Fin n) // S.card = 2 * j},
      (∑ D : PerfectMatching (Fin (2 * j)),
        (X : ℤ[X]) ^ ((PartialMatching.supportPerfectEquiv n j).symm (S, D)).arcCrossings) =
      ∑ D : PerfectMatching (Fin (2 * j)), (X : ℤ[X]) ^ D.crossings := fun S ↦
    Finset.sum_congr rfl fun D _ ↦ by rw [PartialMatching.arcCrossings_supportPerfectEquiv_symm]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = 2 * j} = Nat.choose n (2 * j) := by
    rw [Fintype.card_subtype]
    have hpow : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = 2 * j) =
        Finset.powersetCard (2 * j) (Finset.univ : Finset (Fin n)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]

/-- Evaluation of $T_{2m}(X)$ at $X = 1$: counts all perfect matchings on `2 * m` points,
giving `(2 * m - 1)‼`. -/
@[simp]
theorem touchardRiordanPoly_eval_one (m : ℕ) :
    (touchardRiordanPoly m).eval 1 = ((2 * m - 1)‼ : ℤ) := by
  rw [touchardRiordanPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast card_perfectMatching (Fin (2 * m)) (Fintype.card_fin (2 * m))

/-- Evaluation of $T_{2m}(X)$ at $X = 0$: counts non-crossing perfect matchings on `2 * m` points,
giving the `m`-th Catalan number `catalan m`. -/
@[simp]
theorem touchardRiordanPoly_eval_zero (m : ℕ) :
    (touchardRiordanPoly m).eval 0 = (catalan m : ℤ) := by
  classical
  rw [touchardRiordanPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  have hsum :
      ∑ M : PerfectMatching (Fin (2 * m)),
          (Polynomial.evalRingHom (0 : ℤ)) ((X : ℤ[X]) ^ M.crossings) =
        ((Finset.univ.filter fun M : PerfectMatching (Fin (2 * m)) ↦
          M.val.IsNoncrossingMatching).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, zero_pow_eq]
    by_cases h0 : M.crossings = 0
    · have hnc := (PerfectMatching.crossings_eq_zero_iff_isNoncrossingMatching M).mp h0
      simp [h0, hnc]
    · have hnc : ¬ M.val.IsNoncrossingMatching :=
        mt (PerfectMatching.crossings_eq_zero_iff_isNoncrossingMatching M).mpr h0
      simp [h0, hnc]
  rw [hsum]
  have hcat := PerfectMatching.card_isNoncrossingMatching_eq_catalan (α := Fin (2 * m))
    (n := m) (Fintype.card_fin (2 * m))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcat
  exact_mod_cast hcat

/-- Evaluation of $T_{n, j}(X)$ at $X = 1$: counts all partial matchings on `Fin n` with `j`
chords, giving $\binom{n}{2j}(2j - 1)!!$. -/
@[simp]
theorem partialTouchardRiordanPoly_eval_one (n j : ℕ) :
    (partialTouchardRiordanPoly n j).eval 1 = ((Nat.choose n (2 * j) * (2 * j - 1)‼ : ℕ) : ℤ) := by
  rw [partialTouchardRiordanPoly_eq_choose_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
    touchardRiordanPoly_eval_one, Nat.cast_mul]

/-- The **Motzkin triangle** entry $M_{n, k} = \binom{n}{2k} C_k$ (OEIS A055151), counting the
number of ways to draw `k` non-crossing chords on `n` points. -/
def _root_.Nat.motzkinTriangle (n k : ℕ) : ℕ :=
  Nat.choose n (2 * k) * catalan k

/-- Definitional expansion of `Nat.motzkinTriangle`. -/
theorem _root_.Nat.motzkinTriangle_def (n k : ℕ) :
    Nat.motzkinTriangle n k = Nat.choose n (2 * k) * catalan k :=
  rfl

/-- Row sums of the Motzkin triangle equal the Motzkin numbers:
$\sum_{k = 0}^n M_{n, k} = M_n$. -/
theorem _root_.Nat.sum_motzkinTriangle_eq_motzkin (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.motzkinTriangle n k = Nat.motzkin n := by
  simp_rw [Nat.motzkinTriangle_def]
  exact (Nat.motzkin_eq_sum_range_choose_mul_catalan n).symm

/-- Row sums of the Motzkin triangle over `k ∈ Finset.range (n / 2 + 1)` equal `Nat.motzkin n`. -/
theorem _root_.Nat.sum_motzkinTriangle_half_eq_motzkin (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1), Nat.motzkinTriangle n k = Nat.motzkin n := by
  simp_rw [Nat.motzkinTriangle_def]
  exact (Nat.motzkin_eq_sum_choose_mul_catalan n).symm

/-- Evaluation of $T_{n, j}(X)$ at $X = 0$ equals the Motzkin triangle entry $M_{n, j}$. -/
@[simp]
theorem partialTouchardRiordanPoly_eval_zero (n j : ℕ) :
    (partialTouchardRiordanPoly n j).eval 0 = (Nat.motzkinTriangle n j : ℤ) := by
  rw [partialTouchardRiordanPoly_eq_choose_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
    touchardRiordanPoly_eval_zero, Nat.motzkinTriangle_def, Nat.cast_mul]

/-- The number of non-crossing partial matchings on `Fin n` with `j` chords equals the Motzkin
triangle entry `Nat.motzkinTriangle n j`. -/
theorem card_noncrossing_partialMatching (n j : ℕ) :
    Fintype.card {M : PartialMatching n j // M.arcCrossings = 0} = Nat.motzkinTriangle n j := by
  classical
  have h1 : (partialTouchardRiordanPoly n j).eval 0 =
      (Fintype.card {M : PartialMatching n j // M.arcCrossings = 0} : ℤ) := by
    rw [partialTouchardRiordanPoly_def, ← Polynomial.coe_evalRingHom, map_sum,
      Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, zero_pow_eq]
    split_ifs <;> simp
  rw [partialTouchardRiordanPoly_eval_zero] at h1
  exact_mod_cast h1.symm

/-- The total number of non-crossing partial matchings on `Fin n` (over all chord counts `j`)
equals the Motzkin number `Nat.motzkin n`. -/
theorem card_noncrossing_partialMatching_total (n : ℕ) :
    Fintype.card (Σ j : Fin (n + 1), {M : PartialMatching n j.1 // M.arcCrossings = 0}) =
      Nat.motzkin n := by
  rw [Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range
      (fun j ↦ Fintype.card {M : PartialMatching n j // M.arcCrossings = 0})]
  simp_rw [card_noncrossing_partialMatching]
  exact Nat.sum_motzkinTriangle_eq_motzkin n

end TouchardRiordanDefs

/-! ### Prefix-state Dyck-path crossing recurrence -/

section DyckRecurrence

/-- Dyck-path crossing weight `D(k, h) ∈ ℤ[X]`: up-step weight `1` and down-step weight `[h]_X`. -/
noncomputable def dyckQWeight : ℕ → ℕ → ℤ[X]
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => dyckQWeight k 1
  | k + 1, h + 1 => dyckQWeight k h + QAnalogue.qInt (X : ℤ[X]) (h + 2) * dyckQWeight k (h + 2)

/-- Defining equations for `dyckQWeight`. -/
theorem dyckQWeight_zero_zero : dyckQWeight 0 0 = 1 := rfl

@[simp] theorem dyckQWeight_zero_succ (h : ℕ) : dyckQWeight 0 (h + 1) = 0 := rfl

theorem dyckQWeight_succ_zero (k : ℕ) : dyckQWeight (k + 1) 0 = dyckQWeight k 1 := rfl

theorem dyckQWeight_succ_succ (k h : ℕ) :
    dyckQWeight (k + 1) (h + 1) =
      dyckQWeight k h + QAnalogue.qInt (X : ℤ[X]) (h + 2) * dyckQWeight k (h + 2) := rfl

/-- `dyckQWeight a b = 0` whenever `a < b`. -/
theorem dyckQWeight_eq_zero_of_lt {a b : ℕ} (h : a < b) : dyckQWeight a b = 0 := by
  induction a generalizing b with
  | zero => cases b with | zero => omega | succ b => simp [dyckQWeight]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => simp only [dyckQWeight]; rw [ih (by omega), ih (by omega), mul_zero, add_zero]

private def IsPrefixState (k h : ℕ) (f : Equiv.Perm (Fin k)) : Prop :=
  Function.Involutive f ∧ (Finset.univ.filter fun x ↦ f x = x).card = h

private instance instDecidableIsPrefixState (k h : ℕ) (f : Equiv.Perm (Fin k)) :
    Decidable (IsPrefixState k h f) :=
  inferInstanceAs
    (Decidable ((∀ x, f (f x) = x) ∧ (Finset.univ.filter fun x ↦ f x = x).card = h))

private def prefixOpeners {k : ℕ} (f : Equiv.Perm (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun x ↦ x < f x

private def prefixFixed {k : ℕ} (f : Equiv.Perm (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun x ↦ f x = x

private def prefixCrossings {k : ℕ} (f : Equiv.Perm (Fin k)) : ℕ :=
  ((prefixOpeners f ×ˢ prefixOpeners f).filter fun p ↦
    p.1 < p.2 ∧ p.2 < f p.1 ∧ f p.1 < f p.2).card +
  ((prefixOpeners f ×ˢ prefixFixed f).filter fun p ↦
    p.1 < p.2 ∧ p.2 < f p.1).card

private lemma prefixCrossings_eq_perfectCrossings {m : ℕ} (M : PerfectMatching (Fin (2 * m))) :
    prefixCrossings M.val = M.crossings := by
  have hfix : prefixFixed M.val = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx; exact M.apply_ne x (Finset.mem_filter.mp hx).2
  rw [prefixCrossings, hfix, Finset.product_empty, Finset.filter_empty, Finset.card_empty,
    add_zero, PerfectMatching.crossings_def, PartialMatching.arcCrossings_def]
  set P := (PartialMatching.equivPerfectMatching m).symm M
  have hval : P.val = M.val := PartialMatching.equivPerfectMatching_symm_apply_val m M
  have hop : P.openers = prefixOpeners M.val := by
    ext x; simp [PartialMatching.mem_openers_iff, prefixOpeners, hval]
  rw [PartialMatching.arcs_def, hop]
  simp only [Finset.card_filter, Finset.sum_product, Finset.sum_map, hval]
  rfl

private noncomputable def extendFixed {k : ℕ} (f : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
  f.extendDomain (Equiv.ofInjective Fin.castSucc (Fin.castSucc_injective k))

private lemma extendFixed_castSucc {k : ℕ} (f : Equiv.Perm (Fin k)) (x : Fin k) :
    extendFixed f x.castSucc = (f x).castSucc :=
  Equiv.Perm.extendDomain_apply_image f _ x

private lemma extendFixed_last {k : ℕ} (f : Equiv.Perm (Fin k)) :
    extendFixed f (Fin.last k) = Fin.last k := by
  refine Equiv.Perm.extendDomain_apply_not_subtype f _ ?_
  rintro ⟨x, hx⟩; exact Fin.castSucc_ne_last x hx

private lemma extendFixed_involutive {k : ℕ} {f : Equiv.Perm (Fin k)} (hf : Function.Involutive f) :
    Function.Involutive (extendFixed f) := fun y ↦
  Fin.lastCases (by rw [extendFixed_last, extendFixed_last])
    (fun x ↦ by rw [extendFixed_castSucc, extendFixed_castSucc, hf x]) y

private lemma prefixOpeners_extendFixed {k : ℕ} (f : Equiv.Perm (Fin k)) :
    prefixOpeners (extendFixed f) = (prefixOpeners f).map Fin.castSuccEmb := by
  ext y
  refine Fin.lastCases ?_ (fun x ↦ ?_) y
  · simp [prefixOpeners, extendFixed_last, Fin.castSucc_ne_last]
  · simp [prefixOpeners, extendFixed_castSucc]

private lemma prefixFixed_extendFixed {k : ℕ} (f : Equiv.Perm (Fin k)) :
    prefixFixed (extendFixed f) = insert (Fin.last k) ((prefixFixed f).map Fin.castSuccEmb) := by
  ext y
  refine Fin.lastCases ?_ (fun x ↦ ?_) y
  · simp [prefixFixed, extendFixed_last]
  · simp [prefixFixed, extendFixed_castSucc, Fin.castSucc_ne_last]

private lemma prefixCrossings_extendFixed {k : ℕ} (f : Equiv.Perm (Fin k)) :
    prefixCrossings (extendFixed f) = prefixCrossings f := by
  rw [prefixCrossings, prefixCrossings, prefixOpeners_extendFixed, prefixFixed_extendFixed]
  congr 1
  · simp only [Finset.card_filter, Finset.sum_product, Finset.sum_map, Fin.castSuccEmb_apply,
      extendFixed_castSucc, Fin.castSucc_lt_castSucc_iff]
  · rw [Finset.insert_eq, Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
    · have h0 :
          (((prefixOpeners f).map Fin.castSuccEmb ×ˢ {Fin.last k}).filter
            fun p ↦ p.1 < p.2 ∧ p.2 < extendFixed f p.1).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨u, v⟩ huv hcond
        rcases Finset.mem_product.mp huv with ⟨_, hv⟩
        rw [Finset.mem_singleton] at hv; subst hv
        exact not_lt_of_ge (Fin.le_last _) hcond.2
      rw [h0, zero_add]
      simp only [Finset.card_filter, Finset.sum_product, Finset.sum_map, Fin.castSuccEmb_apply,
        extendFixed_castSucc, Fin.castSucc_lt_castSucc_iff]
    · refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_map,
        Fin.castSuccEmb_apply] at h1 h2
      rcases h2.1.2 with ⟨x, _, hx⟩
      exact Fin.castSucc_ne_last x (hx.trans h1.1.2)

private noncomputable def extendClose {k : ℕ} (f : Equiv.Perm (Fin k)) (u : Fin k) :
    Equiv.Perm (Fin (k + 1)) :=
  Equiv.swap u.castSucc (Fin.last k) * extendFixed f

private lemma extendClose_apply_u {k : ℕ} {f : Equiv.Perm (Fin k)} {u : Fin k} (hu : f u = u) :
    extendClose f u u.castSucc = Fin.last k := by
  rw [extendClose, Equiv.Perm.mul_apply, extendFixed_castSucc, hu, Equiv.swap_apply_left]

private lemma extendClose_apply_last {k : ℕ} (f : Equiv.Perm (Fin k)) (u : Fin k) :
    extendClose f u (Fin.last k) = u.castSucc := by
  rw [extendClose, Equiv.Perm.mul_apply, extendFixed_last, Equiv.swap_apply_right]

private lemma extendClose_apply_ne {k : ℕ} {f : Equiv.Perm (Fin k)} (hf : Function.Involutive f)
    {u x : Fin k} (hu : f u = u) (hx : x ≠ u) :
    extendClose f u x.castSucc = (f x).castSucc := by
  rw [extendClose, Equiv.Perm.mul_apply, extendFixed_castSucc]
  have hfx : f x ≠ u := fun h ↦ hx (by rw [← hf x, h, hu])
  exact Equiv.swap_apply_of_ne_of_ne (by simpa using hfx) (Fin.castSucc_ne_last _)

private lemma extendClose_involutive {k : ℕ} {f : Equiv.Perm (Fin k)} (hf : Function.Involutive f)
    {u : Fin k} (hu : f u = u) :
    Function.Involutive (extendClose f u) := fun y ↦
  Fin.lastCases (by rw [extendClose_apply_last, extendClose_apply_u hu]) (fun x ↦ by
    by_cases hxu : x = u
    · subst hxu; rw [extendClose_apply_u hu, extendClose_apply_last]
    · have hfx : f x ≠ u := fun h ↦ hxu (by rw [← hf x, h, hu])
      rw [extendClose_apply_ne hf hu hxu, extendClose_apply_ne hf hu hfx, hf x]) y

private lemma prefixOpeners_extendClose {k : ℕ} {f : Equiv.Perm (Fin k)}
    (hf : Function.Involutive f) {u : Fin k} (hu : f u = u) :
    prefixOpeners (extendClose f u) =
      insert u.castSucc ((prefixOpeners f).map Fin.castSuccEmb) := by
  ext y
  refine Fin.lastCases ?_ (fun x ↦ ?_) y
  · simp only [prefixOpeners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, Fin.castSuccEmb_apply, extendClose_apply_last]
    exact ⟨fun h ↦ absurd h (not_lt_of_ge (Fin.le_last _)),
      fun h ↦ h.elim (fun h1 ↦ absurd h1.symm (Fin.castSucc_ne_last _))
        (fun ⟨_, _, h2⟩ ↦ absurd h2 (Fin.castSucc_ne_last _))⟩
  · by_cases hxu : x = u
    · subst hxu; simp [prefixOpeners, extendClose_apply_u hu, Fin.castSucc_lt_last]
    · simp [prefixOpeners, extendClose_apply_ne hf hu hxu, hxu]

private lemma prefixFixed_extendClose {k : ℕ} {f : Equiv.Perm (Fin k)}
    (hf : Function.Involutive f) {u : Fin k} (hu : f u = u) :
    prefixFixed (extendClose f u) = ((prefixFixed f).erase u).map Fin.castSuccEmb := by
  ext y
  refine Fin.lastCases ?_ (fun x ↦ ?_) y
  · simp [prefixFixed, extendClose_apply_last, Fin.castSucc_ne_last, eq_comm]
  · by_cases hxu : x = u
    · subst hxu
      simp only [prefixFixed, Finset.mem_filter, Finset.mem_univ, true_and, extendClose_apply_u hu,
        Finset.mem_map, Finset.mem_erase, Fin.castSuccEmb_apply]
      exact ⟨fun h ↦ absurd h.symm (Fin.castSucc_ne_last x),
        fun ⟨z, ⟨hzx, _⟩, hzeq⟩ ↦ absurd (Fin.castSucc_injective k hzeq) hzx⟩
    · simp [prefixFixed, extendClose_apply_ne hf hu hxu, hxu]

private lemma prefixCrossings_extendClose {k : ℕ} {f : Equiv.Perm (Fin k)}
    (hf : Function.Involutive f) {u : Fin k} (hu : f u = u) :
    prefixCrossings (extendClose f u) =
      prefixCrossings f + ((prefixFixed f).filter fun v ↦ u < v).card := by
  classical
  have hunot : u.castSucc ∉ (prefixOpeners f).map Fin.castSuccEmb := by
    simp [prefixOpeners, hu]
  have hu_mem : u ∈ prefixFixed f := by simp [prefixFixed, hu]
  have haa :
      ((prefixOpeners (extendClose f u) ×ˢ prefixOpeners (extendClose f u)).filter
        fun p ↦ p.1 < p.2 ∧ p.2 < extendClose f u p.1 ∧
          extendClose f u p.1 < extendClose f u p.2).card =
      ((prefixOpeners f ×ˢ prefixOpeners f).filter
        fun p ↦ p.1 < p.2 ∧ p.2 < f p.1 ∧ f p.1 < f p.2).card +
      ((prefixOpeners f).filter fun a ↦ a < u ∧ u < f a).card := by
    rw [prefixOpeners_extendClose hf hu]
    set S := (prefixOpeners f).map Fin.castSuccEmb
    have hcard :
        ((insert u.castSucc S ×ˢ insert u.castSucc S).filter
          fun p ↦ p.1 < p.2 ∧ p.2 < extendClose f u p.1 ∧
            extendClose f u p.1 < extendClose f u p.2).card =
        ((S ×ˢ S).filter
          fun p ↦ p.1 < p.2 ∧ p.2 < extendClose f u p.1 ∧
            extendClose f u p.1 < extendClose f u p.2).card +
        (S.filter fun a ↦ a < u.castSucc ∧ u.castSucc < extendClose f u a ∧
          extendClose f u a < extendClose f u u.castSucc).card := by
      have hpart :
          (insert u.castSucc S ×ˢ insert u.castSucc S).filter
            (fun p ↦ p.1 < p.2 ∧ p.2 < extendClose f u p.1 ∧
              extendClose f u p.1 < extendClose f u p.2) =
          ((S ×ˢ S).filter fun p ↦ p.1 < p.2 ∧ p.2 < extendClose f u p.1 ∧
            extendClose f u p.1 < extendClose f u p.2) ∪
          ((S.filter fun a ↦ a < u.castSucc ∧ u.castSucc < extendClose f u a ∧
            extendClose f u a < extendClose f u u.castSucc).map
            ⟨fun a ↦ (a, u.castSucc), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
          Finset.mem_map]
        constructor
        · rintro ⟨⟨rfl | hx, rfl | hy⟩, h1, h2, h3⟩
          · exact absurd h1 (lt_irrefl _)
          · rw [extendClose_apply_u hu] at h3
            exact absurd h3 (not_lt_of_ge (Fin.le_last _))
          · exact Or.inr ⟨x, ⟨hx, h1, h2, h3⟩, rfl⟩
          · exact Or.inl ⟨⟨hx, hy⟩, h1, h2, h3⟩
        · rintro (⟨⟨hx, hy⟩, hc⟩ | ⟨a, ⟨ha, hc⟩, hpair⟩)
          · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hc⟩
          · rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
            exact ⟨⟨Or.inr ha, Or.inl rfl⟩, hc⟩
      rw [hpart, Finset.card_union_of_disjoint, Finset.card_map]
      refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at h1 h2
      rcases h2 with ⟨a, _, ha⟩
      have hp2 : u.castSucc = p.2 := (Prod.ext_iff.mp ha).2
      exact hunot (hp2 ▸ h1.1.2)
    rw [hcard]
    congr 1
    · simp only [S, Finset.card_filter, Finset.sum_product, Finset.sum_map, Fin.castSuccEmb_apply]
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      have hau : a ≠ u := by intro h; subst h; simp [prefixOpeners, hu] at ha
      have hbu : b ≠ u := by intro h; subst h; simp [prefixOpeners, hu] at hb
      simp [extendClose_apply_ne hf hu hau, extendClose_apply_ne hf hu hbu]
    · simp only [S, Finset.card_filter, Finset.sum_map, Fin.castSuccEmb_apply]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hau : a ≠ u := by intro h; subst h; simp [prefixOpeners, hu] at ha
      simp [extendClose_apply_ne hf hu hau, extendClose_apply_u hu, Fin.castSucc_lt_last]
  have haf :
      ((prefixOpeners (extendClose f u) ×ˢ prefixFixed (extendClose f u)).filter
        fun p ↦ p.1 < p.2 ∧ p.2 < extendClose f u p.1).card =
      ((prefixOpeners f ×ˢ (prefixFixed f).erase u).filter
        fun p ↦ p.1 < p.2 ∧ p.2 < f p.1).card +
      ((prefixFixed f).filter fun v ↦ u < v).card := by
    rw [prefixOpeners_extendClose hf hu, prefixFixed_extendClose hf hu]
    set S := (prefixOpeners f).map Fin.castSuccEmb
    set T := ((prefixFixed f).erase u).map Fin.castSuccEmb
    rw [Finset.insert_eq, Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint,
      add_comm]
    · congr 1
      · simp only [S, T, Finset.card_filter, Finset.sum_product, Finset.sum_map,
          Fin.castSuccEmb_apply]
        refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hau : a ≠ u := by intro h; subst h; simp [prefixOpeners, hu] at ha
        simp [extendClose_apply_ne hf hu hau]
      · have hfilt : ((prefixFixed f).erase u).filter (fun v ↦ u < v) =
            (prefixFixed f).filter fun v ↦ u < v := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hv⟩, hlt⟩ ↦ ⟨hv, hlt⟩, fun ⟨hv, hlt⟩ ↦ ⟨⟨ne_of_gt hlt, hv⟩, hlt⟩⟩
        rw [← hfilt, Finset.card_filter]
        simp only [T, Finset.card_filter, Finset.sum_product, Finset.sum_singleton,
          Finset.sum_map, Fin.castSuccEmb_apply, extendClose_apply_u hu, Fin.castSucc_lt_last,
          and_true, Fin.castSucc_lt_castSucc_iff]
    · refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact hunot (h1.1.1 ▸ h2.1.1)
  have hold :
      ((prefixOpeners f ×ˢ prefixFixed f).filter fun p ↦ p.1 < p.2 ∧ p.2 < f p.1).card =
      ((prefixOpeners f ×ˢ (prefixFixed f).erase u).filter fun p ↦ p.1 < p.2 ∧ p.2 < f p.1).card +
      ((prefixOpeners f).filter fun a ↦ a < u ∧ u < f a).card := by
    have hins : prefixFixed f = insert u ((prefixFixed f).erase u) :=
      (Finset.insert_erase hu_mem).symm
    conv_lhs => rw [hins, Finset.insert_eq, Finset.product_union, Finset.filter_union]
    rw [Finset.card_union_of_disjoint, add_comm]
    · congr 1
      simp only [Finset.card_filter, Finset.sum_product, Finset.sum_singleton]
    · refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_erase] at h1 h2
      exact h2.1.2.1 h1.1.2
  rw [prefixCrossings, prefixCrossings, haa, haf, hold]
  omega

private lemma sum_X_pow_card_filter_gt {k h : ℕ} (S : Finset (Fin k)) (hS : S.card = h) :
    ∑ u ∈ S, (X : ℤ[X]) ^ (S.filter fun v ↦ u < v).card = QAnalogue.qInt (X : ℤ[X]) h := by
  let e := S.orderEmbOfFin hS
  have hS_eq : S = (Finset.univ : Finset (Fin h)).map e.toEmbedding := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    rw [← Set.mem_range, Finset.range_orderEmbOfFin S hS]
    rfl
  have hterm : ∀ i : Fin h, (S.filter fun v ↦ e i < v).card = h - 1 - i.1 := by
    intro i
    have himg : (Finset.univ.filter fun j : Fin h ↦ i < j).map e.toEmbedding =
        S.filter fun v ↦ e i < v := by
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem S hS j, e.lt_iff_lt.mpr hj⟩
      · rintro ⟨hv, hlt⟩
        have hmem : v ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hv
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j, e.lt_iff_lt.mp hlt, rfl⟩
    rw [← himg, Finset.card_map]
    have hmap : (Finset.univ.filter fun j : Fin h ↦ i < j).map Fin.valEmbedding =
        Finset.Ioo i.1 h := by
      ext n
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ioo]
      exact ⟨fun ⟨j, hj, hjn⟩ ↦ hjn ▸ ⟨hj, j.isLt⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨n, h2⟩, h1, rfl⟩⟩
    rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ioo]
    omega
  calc
    ∑ u ∈ S, (X : ℤ[X]) ^ (S.filter fun v ↦ u < v).card
      = ∑ i : Fin h, (X : ℤ[X]) ^ (S.filter fun v ↦ e i < v).card := by
        let f : Fin k → ℤ[X] := fun u ↦ (X : ℤ[X]) ^ (S.filter fun v ↦ u < v).card
        change ∑ u ∈ S, f u = ∑ i : Fin h, f (e i)
        rw [hS_eq, Finset.sum_map]
        rfl
    _ = ∑ j ∈ Finset.range h, (X : ℤ[X]) ^ j := by
        refine Finset.sum_bij (fun (i : Fin h) _ ↦ h - 1 - i.1) ?_ ?_ ?_ ?_
        · intro i _; rw [Finset.mem_range]; omega
        · intro i₁ _ i₂ _ heq; exact Fin.ext (by omega)
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨⟨h - 1 - j, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only; omega
        · intro i _; rw [hterm i]
    _ = QAnalogue.qInt (X : ℤ[X]) h := (QAnalogue.qInt_def X h).symm

private lemma eq_last_of_notMem_range_castSucc {k : ℕ} {y : Fin (k + 1)}
    (hy : y ∉ Set.range (Fin.castSucc : Fin k → Fin (k + 1))) : y = Fin.last k := by
  by_contra hne
  exact hy ⟨y.castPred hne, Fin.castSucc_castPred y hne⟩

private noncomputable def restrictFixed {k : ℕ} (g : Equiv.Perm (Fin (k + 1)))
    (hlast : g (Fin.last k) = Fin.last k) : Equiv.Perm (Fin k) := by
  have hclosed : ∀ y : Fin (k + 1), y ∈ Set.range Fin.castSucc ↔ g y ∈ Set.range Fin.castSucc := by
    intro y
    constructor
    · rintro ⟨x, rfl⟩
      by_contra hnot
      exact Fin.castSucc_ne_last x
        (g.injective ((eq_last_of_notMem_range_castSucc hnot).trans hlast.symm))
    · rintro ⟨x, hx⟩
      by_contra hnot
      rw [eq_last_of_notMem_range_castSucc hnot, hlast] at hx
      exact Fin.castSucc_ne_last x hx
  exact (Equiv.ofInjective Fin.castSucc (Fin.castSucc_injective k)).symm.permCongr
    (g.subtypePerm fun y ↦ (hclosed y).symm)

private lemma restrictFixed_apply {k : ℕ} (g : Equiv.Perm (Fin (k + 1)))
    (hlast : g (Fin.last k) = Fin.last k) (x : Fin k) :
    (restrictFixed g hlast x).castSucc = g x.castSucc := by
  dsimp only [restrictFixed, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.trans_apply,
    Equiv.Perm.subtypePerm_apply]
  exact congrArg Subtype.val
    ((Equiv.ofInjective Fin.castSucc (Fin.castSucc_injective k)).apply_symm_apply _)

private noncomputable def fixedLastEquiv (k h : ℕ) :
    {g : Equiv.Perm (Fin (k + 1)) //
      IsPrefixState (k + 1) (h + 1) g ∧ g (Fin.last k) = Fin.last k} ≃
      {f : Equiv.Perm (Fin k) // IsPrefixState k h f} where
  toFun g := by
    let f := restrictFixed g.1 g.2.2
    have hinv : Function.Involutive f := fun x ↦ Fin.castSucc_injective k (by
      rw [restrictFixed_apply, restrictFixed_apply, g.2.1.1 x.castSucc])
    have hext : extendFixed f = g.1 := by
      ext y
      refine Fin.lastCases ?_ (fun x ↦ ?_) y
      · rw [extendFixed_last, g.2.2]
      · rw [extendFixed_castSucc, restrictFixed_apply]
    have hcard : (prefixFixed f).card = h := by
      have h1 : (prefixFixed g.1).card = h + 1 := g.2.1.2
      rw [← hext, prefixFixed_extendFixed, Finset.card_insert_of_notMem, Finset.card_map] at h1
      · omega
      · simp [Fin.castSucc_ne_last]
    exact ⟨f, hinv, hcard⟩
  invFun f := by
    have hcard : (prefixFixed (extendFixed f.1)).card = h + 1 := by
      rw [prefixFixed_extendFixed, Finset.card_insert_of_notMem, Finset.card_map]
      · exact congrArg (· + 1) f.2.2
      · simp [Fin.castSucc_ne_last]
    exact ⟨extendFixed f.1, ⟨extendFixed_involutive f.2.1, hcard⟩, extendFixed_last f.1⟩
  left_inv g := by
    apply Subtype.ext
    ext y
    refine Fin.lastCases ?_ (fun x ↦ ?_) y
    · exact congrArg Fin.val ((extendFixed_last _).trans g.2.2.symm)
    · exact congrArg Fin.val ((extendFixed_castSucc _ x).trans (restrictFixed_apply g.1 g.2.2 x))
  right_inv f := by
    apply Subtype.ext
    ext x
    exact congrArg Fin.val (Fin.castSucc_injective k
      ((restrictFixed_apply (extendFixed f.1) (extendFixed_last f.1) x).trans
        (extendFixed_castSucc f.1 x)))

private lemma matchedLast_helper {k : ℕ} {g : Equiv.Perm (Fin (k + 1))}
    (hinv : Function.Involutive g) (hne : g (Fin.last k) ≠ Fin.last k) :
    let u := (g (Fin.last k)).castPred hne
    let g' := Equiv.swap u.castSucc (Fin.last k) * g
    g' (Fin.last k) = Fin.last k ∧ g' u.castSucc = u.castSucc ∧
      (∀ x : Fin k, x ≠ u → g' x.castSucc = g x.castSucc) ∧
      Function.Involutive g' := by
  intro u g'
  have hu_eq : u.castSucc = g (Fin.last k) := Fin.castSucc_castPred (g (Fin.last k)) hne
  have hg'last : g' (Fin.last k) = Fin.last k := by
    rw [Equiv.Perm.mul_apply, ← hu_eq, Equiv.swap_apply_left]
  have hg'u : g' u.castSucc = u.castSucc := by
    rw [Equiv.Perm.mul_apply, hu_eq, hinv (Fin.last k), Equiv.swap_apply_right]
  have hg'ne : ∀ x : Fin k, x ≠ u → g' x.castSucc = g x.castSucc := by
    intro x hxu
    have hgx : g x.castSucc ≠ Fin.last k := fun h ↦ hxu (Fin.castSucc_injective k
      (hu_eq.trans (by rw [← h, hinv x.castSucc])).symm)
    have hgu : g x.castSucc ≠ u.castSucc := fun h ↦ Fin.castSucc_ne_last x
      (g.injective (h.trans hu_eq))
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hgu hgx]
  have hg'inv : Function.Involutive g' := by
    intro y
    refine Fin.lastCases ?_ (fun x ↦ ?_) y
    · rw [hg'last, hg'last]
    · by_cases hxu : x = u
      · subst hxu; rw [hg'u, hg'u]
      · rw [hg'ne x hxu, Equiv.Perm.mul_apply, hinv x.castSucc,
          Equiv.swap_apply_of_ne_of_ne (by simpa using hxu) (Fin.castSucc_ne_last x)]
  exact ⟨hg'last, hg'u, hg'ne, hg'inv⟩

private noncomputable def matchedLastEquiv (k h : ℕ) :
    {g : Equiv.Perm (Fin (k + 1)) // IsPrefixState (k + 1) h g ∧ g (Fin.last k) ≠ Fin.last k} ≃
      Σ f : {f : Equiv.Perm (Fin k) // IsPrefixState k (h + 1) f},
        {u : Fin k // u ∈ prefixFixed f.1} where
  toFun g := by
    let u : Fin k := (g.1 (Fin.last k)).castPred g.2.2
    have hu_eq : u.castSucc = g.1 (Fin.last k) := Fin.castSucc_castPred (g.1 (Fin.last k)) g.2.2
    have ⟨hg'last, hg'u, hg'ne, hg'inv⟩ := matchedLast_helper g.2.1.1 g.2.2
    let g' : Equiv.Perm (Fin (k + 1)) := Equiv.swap u.castSucc (Fin.last k) * g.1
    let f := restrictFixed g' hg'last
    have hfu : f u = u := Fin.castSucc_injective k ((restrictFixed_apply g' hg'last u).trans hg'u)
    have hinv : Function.Involutive f := fun x ↦ Fin.castSucc_injective k (by
      rw [restrictFixed_apply, restrictFixed_apply, hg'inv x.castSucc])
    have hext : extendClose f u = g.1 := by
      ext y
      refine Fin.lastCases ?_ (fun x ↦ ?_) y
      · rw [extendClose_apply_last, hu_eq]
      · by_cases hxu : x = u
        · subst hxu; rw [extendClose_apply_u hfu, hu_eq, g.2.1.1 (Fin.last k)]
        · rw [extendClose_apply_ne hinv hfu hxu, restrictFixed_apply, hg'ne x hxu]
    have hcard : (prefixFixed f).card = h + 1 := by
      have h1 : (prefixFixed g.1).card = h := g.2.1.2
      rw [← hext, prefixFixed_extendClose hinv hfu, Finset.card_map,
        Finset.card_erase_of_mem (by simp [prefixFixed, hfu])] at h1
      have hpos : 0 < (prefixFixed f).card :=
        Finset.card_pos.mpr ⟨u, by simp [prefixFixed, hfu]⟩
      omega
    exact ⟨⟨f, hinv, hcard⟩, ⟨u, by simp [prefixFixed, hfu]⟩⟩
  invFun p := by
    rcases p with ⟨⟨f, hf⟩, ⟨u, hu⟩⟩
    have hfu : f u = u := (Finset.mem_filter.mp hu).2
    have hcard' : (prefixFixed (extendClose f u)).card = h := by
      have hcard : (prefixFixed f).card = h + 1 := hf.2
      rw [prefixFixed_extendClose hf.1 hfu, Finset.card_map, Finset.card_erase_of_mem hu, hcard]
      omega
    refine ⟨extendClose f u, ⟨extendClose_involutive hf.1 hfu, hcard'⟩, ?_⟩
    rw [extendClose_apply_last]; exact Fin.castSucc_ne_last u
  left_inv g := by
    apply Subtype.ext
    dsimp only
    let u : Fin k := (g.1 (Fin.last k)).castPred g.2.2
    have hu_eq : u.castSucc = g.1 (Fin.last k) := Fin.castSucc_castPred (g.1 (Fin.last k)) g.2.2
    have ⟨hg'last, hg'u, hg'ne, hg'inv⟩ := matchedLast_helper g.2.1.1 g.2.2
    let g' : Equiv.Perm (Fin (k + 1)) := Equiv.swap u.castSucc (Fin.last k) * g.1
    let f := restrictFixed g' hg'last
    have hfu : f u = u := Fin.castSucc_injective k ((restrictFixed_apply g' hg'last u).trans hg'u)
    have hinv : Function.Involutive f := fun x ↦ Fin.castSucc_injective k (by
      rw [restrictFixed_apply, restrictFixed_apply, hg'inv x.castSucc])
    ext y
    refine Fin.lastCases ?_ (fun x ↦ ?_) y
    · exact congrArg Fin.val ((extendClose_apply_last f u).trans hu_eq)
    · by_cases hxu : x = u
      · subst hxu
        exact congrArg Fin.val
          ((extendClose_apply_u hfu).trans (by rw [hu_eq, g.2.1.1 (Fin.last k)]))
      · exact congrArg Fin.val
          ((extendClose_apply_ne hinv hfu hxu).trans
            ((restrictFixed_apply g' hg'last x).trans (hg'ne x hxu)))
  right_inv p := by
    rcases p with ⟨⟨f, hf⟩, ⟨u, hu⟩⟩
    dsimp only
    have hne : extendClose f u (Fin.last k) ≠ Fin.last k := by
      rw [extendClose_apply_last]; exact Fin.castSucc_ne_last u
    have hup : (extendClose f u (Fin.last k)).castPred hne = u :=
      Fin.castSucc_injective k (by rw [Fin.castSucc_castPred, extendClose_apply_last])
    have hswap : Equiv.swap u.castSucc (Fin.last k) * extendClose f u = extendFixed f := by
      rw [extendClose, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    have hfeq : ∀ (hlast : (Equiv.swap ((extendClose f u (Fin.last k)).castPred hne).castSucc
          (Fin.last k) * extendClose f u) (Fin.last k) = Fin.last k)
        (hp : IsPrefixState k (h + 1) (restrictFixed
          (Equiv.swap ((extendClose f u (Fin.last k)).castPred hne).castSucc
            (Fin.last k) * extendClose f u) hlast)),
        (⟨restrictFixed (Equiv.swap ((extendClose f u (Fin.last k)).castPred hne).castSucc
            (Fin.last k) * extendClose f u) hlast, hp⟩ :
          {f : Equiv.Perm (Fin k) // IsPrefixState k (h + 1) f}) = ⟨f, hf⟩ := by
      intro hlast hp
      apply Subtype.ext
      ext x
      have h1' := restrictFixed_apply
        (Equiv.swap ((extendClose f u (Fin.last k)).castPred hne).castSucc
          (Fin.last k) * extendClose f u) hlast x
      have h2' : (Equiv.swap ((extendClose f u (Fin.last k)).castPred hne).castSucc
          (Fin.last k) * extendClose f u) x.castSucc = (f x).castSucc := by
        rw [hup, hswap, extendFixed_castSucc]
      exact congrArg Fin.val (Fin.castSucc_injective k (h1'.trans h2'))
    refine Sigma.ext ?_ ?_
    · exact hfeq _ _
    · have hpair : ∀ {f₁ f₂ : Equiv.Perm (Fin k)} (hf' : f₁ = f₂)
          {u₁ u₂ : Fin k} (hu' : u₁ = u₂)
          (h1 : IsPrefixState k (h + 1) f₁) (h2 : IsPrefixState k (h + 1) f₂)
          (hu1 : u₁ ∈ prefixFixed f₁) (hu2 : u₂ ∈ prefixFixed f₂),
          HEq (⟨u₁, hu1⟩ : {u : Fin k // u ∈ prefixFixed (⟨f₁, h1⟩ : Subtype _).1})
            (⟨u₂, hu2⟩ : {u : Fin k // u ∈ prefixFixed (⟨f₂, h2⟩ : Subtype _).1}) := by
        intro f₁ f₂ hf' u₁ u₂ hu' h1 h2 hu1 hu2
        subst hf'; subst hu'; rfl
      exact hpair (congrArg Subtype.val (hfeq _ _)) hup _ _ _ _

private lemma sum_prefixState_eq_dyckQWeight (k h : ℕ) :
    ∑ f : {f : Equiv.Perm (Fin k) // IsPrefixState k h f}, (X : ℤ[X]) ^ prefixCrossings f.1 =
      dyckQWeight k h := by
  classical
  induction k generalizing h with
  | zero =>
    cases h with
    | zero =>
      have huniq : Unique {f : Equiv.Perm (Fin 0) // IsPrefixState 0 0 f} :=
        ⟨⟨⟨1, fun x ↦ Fin.elim0 x, by simp⟩⟩, fun f ↦ Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x)⟩
      rw [Fintype.sum_unique]
      simp [dyckQWeight, prefixCrossings, prefixOpeners, prefixFixed]
    | succ h =>
      have hemp : IsEmpty {f : Equiv.Perm (Fin 0) // IsPrefixState 0 (h + 1) f} :=
        ⟨fun f ↦ by have := f.2.2; simp at this⟩
      simp [dyckQWeight]
  | succ k ih =>
    have hsplit :
        ∑ g : {g : Equiv.Perm (Fin (k + 1)) // IsPrefixState (k + 1) h g},
            (X : ℤ[X]) ^ prefixCrossings g.1 =
          (∑ g : {g : Equiv.Perm (Fin (k + 1)) //
              IsPrefixState (k + 1) h g ∧ g (Fin.last k) = Fin.last k},
            (X : ℤ[X]) ^ prefixCrossings g.1) +
          (∑ g : {g : Equiv.Perm (Fin (k + 1)) //
              IsPrefixState (k + 1) h g ∧ g (Fin.last k) ≠ Fin.last k},
            (X : ℤ[X]) ^ prefixCrossings g.1) := by
      let s : Finset {g : Equiv.Perm (Fin (k + 1)) // IsPrefixState (k + 1) h g} := Finset.univ
      rw [← Finset.sum_filter_add_sum_filter_not s (fun g ↦ g.1 (Fin.last k) = Fin.last k)]
      congr 1
      · refine Finset.sum_bij (fun g hg ↦ ⟨g.1, g.2, (Finset.mem_filter.mp hg).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun g₁ _ g₂ _ h' ↦ by
            apply Subtype.ext
            exact congrArg (fun x : {g : Equiv.Perm (Fin (k + 1)) //
              IsPrefixState (k + 1) h g ∧ g (Fin.last k) = Fin.last k} ↦ x.1) h')
          (fun g _ ↦ ⟨⟨g.1, g.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      · refine Finset.sum_bij (fun g hg ↦ ⟨g.1, g.2, (Finset.mem_filter.mp hg).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun g₁ _ g₂ _ h' ↦ by
            apply Subtype.ext
            exact congrArg (fun x : {g : Equiv.Perm (Fin (k + 1)) //
              IsPrefixState (k + 1) h g ∧ g (Fin.last k) ≠ Fin.last k} ↦ x.1) h')
          (fun g _ ↦ ⟨⟨g.1, g.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
    rw [hsplit]
    have hmatched :
        (∑ g : {g : Equiv.Perm (Fin (k + 1)) //
            IsPrefixState (k + 1) h g ∧ g (Fin.last k) ≠ Fin.last k},
          (X : ℤ[X]) ^ prefixCrossings g.1) =
        QAnalogue.qInt (X : ℤ[X]) (h + 1) * dyckQWeight k (h + 1) := by
      rw [← Equiv.sum_comp (matchedLastEquiv k h).symm, Fintype.sum_sigma]
      have hinner : ∀ f : {f : Equiv.Perm (Fin k) // IsPrefixState k (h + 1) f},
          (∑ u : {u : Fin k // u ∈ prefixFixed f.1},
            (X : ℤ[X]) ^ prefixCrossings ((matchedLastEquiv k h).symm ⟨f, u⟩).1) =
          (X : ℤ[X]) ^ prefixCrossings f.1 * QAnalogue.qInt (X : ℤ[X]) (h + 1) := by
        intro f
        have hcardf : (prefixFixed f.1).card = h + 1 := f.2.2
        rw [← sum_X_pow_card_filter_gt (prefixFixed f.1) hcardf, Finset.mul_sum,
          ← Finset.sum_coe_sort (prefixFixed f.1)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hfu : f.1 u.1 = u.1 := (Finset.mem_filter.mp u.2).2
        change (X : ℤ[X]) ^ prefixCrossings (extendClose f.1 u.1) = _
        rw [prefixCrossings_extendClose f.2.1 hfu, pow_add]
      simp_rw [hinner, ← Finset.sum_mul, ih (h + 1), mul_comm]
    cases h with
    | zero =>
      have hemp : IsEmpty {g : Equiv.Perm (Fin (k + 1)) //
          IsPrefixState (k + 1) 0 g ∧ g (Fin.last k) = Fin.last k} := by
        refine ⟨fun g ↦ ?_⟩
        have hmem : Fin.last k ∈ prefixFixed g.1 := by simp [prefixFixed, g.2.2]
        have hpos : 0 < (prefixFixed g.1).card := Finset.card_pos.mpr ⟨Fin.last k, hmem⟩
        have h0 : (prefixFixed g.1).card = 0 := g.2.1.2
        omega
      rw [Fintype.sum_empty, zero_add, hmatched]
      simp [dyckQWeight, QAnalogue.qInt_one_right]
    | succ h =>
      have hfixed :
          (∑ g : {g : Equiv.Perm (Fin (k + 1)) //
              IsPrefixState (k + 1) (h + 1) g ∧ g (Fin.last k) = Fin.last k},
            (X : ℤ[X]) ^ prefixCrossings g.1) = dyckQWeight k h := by
        rw [← Equiv.sum_comp (fixedLastEquiv k h).symm]
        simp_rw [show ∀ f : {f : Equiv.Perm (Fin k) // IsPrefixState k h f},
          prefixCrossings ((fixedLastEquiv k h).symm f).1 = prefixCrossings f.1 from
          fun f ↦ prefixCrossings_extendFixed f.1]
        exact ih h
      rw [hfixed, hmatched, dyckQWeight]

/-- The Touchard–Riordan polynomial equals `dyckQWeight (2 * m) 0`. -/
theorem touchardRiordanPoly_eq_dyckQWeight (m : ℕ) :
    touchardRiordanPoly m = dyckQWeight (2 * m) 0 := by
  rw [touchardRiordanPoly_def, ← sum_prefixState_eq_dyckQWeight (2 * m) 0]
  let e : PerfectMatching (Fin (2 * m)) ≃
      {f : Equiv.Perm (Fin (2 * m)) // IsPrefixState (2 * m) 0 f} :=
    { toFun M := ⟨M.val, M.apply_apply, by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun x _ ↦ M.apply_ne x⟩
      invFun f := PerfectMatching.mk f.1 f.2.1 fun x hx ↦ by
        have hmem : x ∈ prefixFixed f.1 := by simp [prefixFixed, hx]
        have hpos : 0 < (prefixFixed f.1).card := Finset.card_pos.mpr ⟨x, hmem⟩
        have h0 : (prefixFixed f.1).card = 0 := f.2.2
        omega
      left_inv M := Subtype.ext (PerfectMatching.val_mk _ _ _)
      right_inv f := Subtype.ext (PerfectMatching.val_mk _ _ _) }
  refine Fintype.sum_equiv e _ _ fun M ↦ ?_
  exact congrArg ((X : ℤ[X]) ^ ·) (prefixCrossings_eq_perfectCrossings M).symm

end DyckRecurrence

end TauCeti
