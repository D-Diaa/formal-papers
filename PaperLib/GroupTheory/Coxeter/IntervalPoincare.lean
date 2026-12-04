/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.GroupTheory.Coxeter.BruhatCover
public import PaperLib.GroupTheory.Coxeter.CosetInterval
public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Coxeter.Poincare

import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Interval Poincaré Polynomials, Rank Symmetry, Self-Duality, and Cover Bipartite Graphs

This module develops general Coxeter-theoretic infrastructure for closed Bruhat intervals
`cs.bruhatInterval u v` in any Coxeter system `cs : CoxeterSystem M W` (without assuming `W`
is finite, using finiteness of principal Bruhat lower ideals
`CoxeterSystem.finite_bruhatInterval_lower`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Interval Poincaré polynomials**: `CoxeterSystem.intervalPoincarePoly cs u v` defines the
  rank-generating polynomial $\sum_{w \in [u, v]} t^{\ell(w) - \ell(u)} \in \mathbb{Z}[t]$, with
  coefficient, evaluation, degree, leading coefficient, transport, and longest-element lemmas
  connecting `[1, w₀]` to `TauCeti.poincarePolynomial cs`.
* **Rank levels and rank symmetry**: `CoxeterSystem.lowerRankLevel` ($P_k^{[u, v]}$) and
  `CoxeterSystem.upperRankLevel` ($P_{\ell(v) - k}^{[u, v]}$, encoded subtraction-free via
  $\ell(w) + k = \ell(v)$), together with `CoxeterSystem.IsRankSymmetric` and the equivalence
  `(cs.intervalPoincarePoly u v).IsSelfReciprocal ↔ cs.IsRankSymmetric u v` for `u ≤ v`.
* **Interval self-duality and local cover bipartite graphs**: `CoxeterSystem.IsIntervalSelfDual`,
  its graded length-duality proof `CoxeterSystem.length_add_length_of_antiAut` implying
  `CoxeterSystem.IsIntervalSelfDual.isRankSymmetric`, and the lower/upper cover bipartite graphs
  `CoxeterSystem.lowerCoverBipartiteGraph` ($\Gamma_{[u,v]}$) and
  `CoxeterSystem.upperCoverBipartiteGraph` ($\Gamma^{[u,v]}$), with
  `CoxeterSystem.IsIntervalSelfDual.nonempty_lowerCoverBipartiteGraphIso` proving
  $\Gamma_{[u,v]} \simeq \Gamma^{[u,v]}$ whenever `[u, v]` is self-dual.

## Main definitions

* `CoxeterSystem.intervalPoincarePoly`: rank-generating polynomial of a closed Bruhat interval
  `[u, v]` in `ℤ[X]` (returning `0` when `¬ cs.BruhatLE u v`).
* `CoxeterSystem.lowerRankLevel`, `CoxeterSystem.upperRankLevel`: lower and upper rank levels of
  `[u, v]` at rank `k` above `u` and corank `k` below `v`.
* `CoxeterSystem.IsRankSymmetric`: predicate asserting `Nat.card (cs.lowerRankLevel u v k) =
  Nat.card (cs.upperRankLevel u v k)` for all `k : ℕ`.
* `CoxeterSystem.IsIntervalSelfDual`: existence of a Bruhat-order anti-automorphism on `[u, v]`.
* `CoxeterSystem.lowerCoverBipartiteGraph`, `CoxeterSystem.upperCoverBipartiteGraph`: simple
  bipartite graphs on the bottom two and top two rank levels of `[u, v]`.

## Main results

* `CoxeterSystem.finite_bruhatInterval`, `CoxeterSystem.coeff_intervalPoincarePoly`,
  `CoxeterSystem.eval_one_intervalPoincarePoly`, `CoxeterSystem.natDegree_intervalPoincarePoly`,
  `CoxeterSystem.leadingCoeff_intervalPoincarePoly`,
  `CoxeterSystem.intervalPoincarePoly_one_eq_poincarePolynomial`: interval finiteness,
  coefficients, evaluation at `1`, degree, monicity, and full-group longest-element match.
* `PaperLib.CoxeterSystem.lowerRankLevel_sub_eq_upperRankLevel`,
  `PaperLib.CoxeterSystem.lowerRankLevel_eq_empty_of_lt`,
  `PaperLib.CoxeterSystem.upperRankLevel_eq_empty_of_lt`,
  `CoxeterSystem.isSelfReciprocal_intervalPoincarePoly_iff`,
  `CoxeterSystem.isRankSymmetric_one_of_isLongest`: rank-level complement and emptiness lemmas,
  palindromicity equivalence for `u ≤ v`, and rank symmetry of `[1, w₀]`.
* `PaperLib.CoxeterSystem.antiAut_apply_left`, `PaperLib.CoxeterSystem.antiAut_apply_right`,
  `PaperLib.CoxeterSystem.bruhatCovBy_antiAut_iff`, `CoxeterSystem.length_add_length_of_antiAut`,
  `CoxeterSystem.IsIntervalSelfDual.isRankSymmetric`,
  `PaperLib.CoxeterSystem.isSelfReciprocal_intervalPoincarePoly_of_isIntervalSelfDual`,
  `CoxeterSystem.IsIntervalSelfDual.isSelfReciprocal_intervalPoincarePoly`,
  `CoxeterSystem.IsIntervalSelfDual.nonempty_lowerCoverBipartiteGraphIso`,
  `CoxeterSystem.not_isIntervalSelfDual_of_isEmpty_bipartiteIso`: endpoint interchange, cover
  reversal, graded length duality, rank symmetry, palindromicity, and cover-bipartite obstruction
  for self-dual Bruhat intervals.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics 231,
  Springer, 2005, Chapters 2 & 6, ISBN 978-3-540-44238-7.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29, Cambridge University Press, 1990, `doi:10.1017/cbo9780511623646`,
  ISBN 978-0-521-37510-8.
* M. J. Dyer, *The nil Hecke ring and Deodhar's conjecture on Bruhat intervals*, Invent. Math.
  **111** (1993), 571–574, `doi:10.1007/bf01231299`.

## Tags

Coxeter group, Bruhat interval, Poincaré polynomial, self-reciprocal, rank symmetry, self-dual
-/

public section

open Polynomial

namespace CoxeterSystem

section IntervalPoincare

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every closed Bruhat interval `cs.bruhatInterval u v` is finite, even when `W` is infinite. -/
theorem finite_bruhatInterval (u v : W) : (cs.bruhatInterval u v).Finite :=
  (cs.finite_bruhatInterval_lower v).subset fun _ hx ↦ (cs.mem_bruhatInterval.mp hx).2

/-- The **Poincaré polynomial** of a closed Bruhat interval `[u, v]`,
$\sum_{w \in [u, v]} X^{\ell(w) - \ell(u)} \in \mathbb{Z}[X]$.
Returns `0` when `¬ cs.BruhatLE u v`. -/
@[expose] noncomputable def intervalPoincarePoly (u v : W) : ℤ[X] :=
  ∑ w ∈ (cs.finite_bruhatInterval u v).toFinset, X ^ (cs.length w - cs.length u)

/-- Definitional expansion of `CoxeterSystem.intervalPoincarePoly`. -/
theorem intervalPoincarePoly_def (u v : W) :
    cs.intervalPoincarePoly u v =
      ∑ w ∈ (cs.finite_bruhatInterval u v).toFinset, X ^ (cs.length w - cs.length u) := rfl

/-- Over a finite Coxeter group, `intervalPoincarePoly` agrees with filtering `Finset.univ`. -/
theorem intervalPoincarePoly_eq_sum_finset [Fintype W] [DecidableRel cs.BruhatLE] (u v : W) :
    cs.intervalPoincarePoly u v =
      ∑ w ∈ Finset.univ.filter (fun w ↦ cs.BruhatLE u w ∧ cs.BruhatLE w v),
        X ^ (cs.length w - cs.length u) := by
  rw [intervalPoincarePoly_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w
  simp [cs.mem_bruhatInterval]

/-- When `¬ cs.BruhatLE u v`, the interval Poincaré polynomial vanishes. -/
theorem intervalPoincarePoly_eq_zero_of_not_bruhatLE {u v : W} (h : ¬ cs.BruhatLE u v) :
    cs.intervalPoincarePoly u v = 0 := by
  have hto : (cs.finite_bruhatInterval u v).toFinset = ∅ := by
    ext w
    simp only [Set.Finite.mem_toFinset, mem_bruhatInterval, Finset.notMem_empty, iff_false]
    exact fun ⟨huw, hwv⟩ ↦ h (huw.trans hwv)
  rw [intervalPoincarePoly_def, hto, Finset.sum_empty]

/-- The interval Poincaré polynomial of a singleton interval `[u, u]` is `1`. -/
@[simp]
theorem intervalPoincarePoly_self (u : W) : cs.intervalPoincarePoly u u = 1 := by
  classical
  have hto : (cs.finite_bruhatInterval u u).toFinset = {u} := by
    ext w
    simp only [Set.Finite.mem_toFinset, mem_bruhatInterval, Finset.mem_singleton]
    exact ⟨fun ⟨huw, hwu⟩ ↦ hwu.antisymm huw,
      by rintro rfl; exact ⟨cs.bruhatLE_refl _, cs.bruhatLE_refl _⟩⟩
  rw [intervalPoincarePoly_def, hto, Finset.sum_singleton, Nat.sub_self, pow_zero]

/-- **Lower rank level** of `[u, v]` at relative rank `k`: elements `w ∈ [u, v]` with
`cs.length w = cs.length u + k`. -/
@[expose] def lowerRankLevel (u v : W) (k : ℕ) : Set W :=
  {w : W | w ∈ cs.bruhatInterval u v ∧ cs.length w = cs.length u + k}

/-- **Upper rank level** of `[u, v]` at corank `k`: elements `w ∈ [u, v]` with
`cs.length w + k = cs.length v`. -/
@[expose] def upperRankLevel (u v : W) (k : ℕ) : Set W :=
  {w : W | w ∈ cs.bruhatInterval u v ∧ cs.length w + k = cs.length v}

/-- Definitional characterization of `CoxeterSystem.lowerRankLevel`. -/
@[simp, grind =]
theorem mem_lowerRankLevel {u v w : W} {k : ℕ} :
    w ∈ cs.lowerRankLevel u v k ↔ w ∈ cs.bruhatInterval u v ∧ cs.length w = cs.length u + k :=
  Iff.rfl

/-- Definitional characterization of `CoxeterSystem.upperRankLevel`. -/
@[simp, grind =]
theorem mem_upperRankLevel {u v w : W} {k : ℕ} :
    w ∈ cs.upperRankLevel u v k ↔ w ∈ cs.bruhatInterval u v ∧ cs.length w + k = cs.length v :=
  Iff.rfl

private theorem eq_left_of_length_eq_left {u v x : W} (hx : x ∈ cs.bruhatInterval u v)
    (hlen : cs.length x = cs.length u) : x = u := by
  by_contra hne
  have hlt := (cs.mem_bruhatInterval.mp hx).1.length_lt_of_ne fun h ↦ hne h.symm
  omega

private theorem eq_right_of_length_eq_right {u v x : W} (hx : x ∈ cs.bruhatInterval u v)
    (hlen : cs.length x = cs.length v) : x = v := by
  by_contra hne
  have hlt := (cs.mem_bruhatInterval.mp hx).2.length_lt_of_ne hne
  omega

end IntervalPoincare

end CoxeterSystem

namespace PaperLib.CoxeterSystem

section IntervalPoincare

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- For `u ≤ v` and `k ≤ ℓ(v) - ℓ(u)`, the `(ℓ(v) - ℓ(u) - k)`-th lower rank level coincides
with the `k`-th upper rank level. -/
theorem lowerRankLevel_sub_eq_upperRankLevel {u v : W} (huv : cs.BruhatLE u v)
    {k : ℕ} (hk : k ≤ cs.length v - cs.length u) :
    cs.lowerRankLevel u v (cs.length v - cs.length u - k) = cs.upperRankLevel u v k := by
  have hlen : cs.length u ≤ cs.length v := huv.length_le
  ext w
  simp only [cs.mem_lowerRankLevel, cs.mem_upperRankLevel]
  exact ⟨fun ⟨hw, _⟩ ↦ ⟨hw, by omega⟩, fun ⟨hw, _⟩ ↦ ⟨hw, by omega⟩⟩

/-- When `cs.length v - cs.length u < k`, the `k`-th lower rank level of `[u, v]` is empty. -/
theorem lowerRankLevel_eq_empty_of_lt {u v : W} {k : ℕ} (hk : cs.length v - cs.length u < k) :
    cs.lowerRankLevel u v k = ∅ := by
  ext w
  simp only [cs.mem_lowerRankLevel, Set.mem_empty_iff_false, iff_false, not_and]
  intro hw _
  have := (cs.mem_bruhatInterval.mp hw).2.length_le
  omega

/-- When `cs.length v - cs.length u < k`, the `k`-th upper rank level of `[u, v]` is empty. -/
theorem upperRankLevel_eq_empty_of_lt {u v : W} {k : ℕ} (hk : cs.length v - cs.length u < k) :
    cs.upperRankLevel u v k = ∅ := by
  ext w
  simp only [cs.mem_upperRankLevel, Set.mem_empty_iff_false, iff_false, not_and]
  intro hw _
  have := (cs.mem_bruhatInterval.mp hw).1.length_le
  omega

end IntervalPoincare

end PaperLib.CoxeterSystem

namespace CoxeterSystem

section IntervalPoincare

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every lower rank level of `[u, v]` is finite. -/
theorem finite_lowerRankLevel (u v : W) (k : ℕ) : (cs.lowerRankLevel u v k).Finite :=
  (cs.finite_bruhatInterval u v).subset fun _ hw ↦ (cs.mem_lowerRankLevel.mp hw).1

/-- Every upper rank level of `[u, v]` is finite. -/
theorem finite_upperRankLevel (u v : W) (k : ℕ) : (cs.upperRankLevel u v k).Finite :=
  (cs.finite_bruhatInterval u v).subset fun _ hw ↦ (cs.mem_upperRankLevel.mp hw).1

/-- The `k`-th coefficient of `cs.intervalPoincarePoly u v` counts elements of relative rank `k`
in `[u, v]`. -/
@[simp low]
theorem coeff_intervalPoincarePoly (u v : W) (k : ℕ) :
    (cs.intervalPoincarePoly u v).coeff k = (Nat.card (cs.lowerRankLevel u v k) : ℤ) := by
  classical
  let s := (cs.finite_bruhatInterval u v).toFinset
  rw [intervalPoincarePoly_def, finsetSum_coeff]
  have hfilt : (cs.finite_lowerRankLevel u v k).toFinset =
      s.filter (fun w ↦ cs.length w - cs.length u = k) := by
    ext w
    simp only [s, Set.Finite.mem_toFinset, mem_lowerRankLevel, Finset.mem_filter]
    constructor
    · rintro ⟨hw, _⟩
      exact ⟨hw, by omega⟩
    · rintro ⟨hw, _⟩
      have hle : cs.length u ≤ cs.length w := (cs.mem_bruhatInterval.mp hw).1.length_le
      exact ⟨hw, by omega⟩
  have hcard : Nat.card (cs.lowerRankLevel u v k) =
      (s.filter (fun w ↦ cs.length w - cs.length u = k)).card := by
    rw [← Set.ncard_coe_finset (s.filter (fun w ↦ cs.length w - cs.length u = k)), ← hfilt,
      (cs.finite_lowerRankLevel u v k).coe_toFinset, Nat.card_coe_set_eq]
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [coeff_X_pow]
  by_cases h : cs.length w - cs.length u = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- All coefficients of `cs.intervalPoincarePoly u v` are nonnegative. -/
theorem coeff_intervalPoincarePoly_nonneg (u v : W) (k : ℕ) :
    0 ≤ (cs.intervalPoincarePoly u v).coeff k := by
  rw [coeff_intervalPoincarePoly]
  exact Int.natCast_nonneg _

/-- When `cs.BruhatLE u v`, the constant term of `cs.intervalPoincarePoly u v` is `1`. -/
@[simp]
theorem coeff_intervalPoincarePoly_zero {u v : W} (huv : cs.BruhatLE u v) :
    (cs.intervalPoincarePoly u v).coeff 0 = 1 := by
  rw [coeff_intervalPoincarePoly]
  norm_cast
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨u, cs.mem_lowerRankLevel.mpr ⟨cs.mem_bruhatInterval_left huv, rfl⟩⟩⟩⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨hxint, hxlen⟩ := cs.mem_lowerRankLevel.mp hx
  obtain ⟨hyint, hylen⟩ := cs.mem_lowerRankLevel.mp hy
  exact Subtype.ext
    ((cs.eq_left_of_length_eq_left hxint hxlen).trans
      (cs.eq_left_of_length_eq_left hyint hylen).symm)

/-- When `cs.BruhatLE u v`, `cs.intervalPoincarePoly u v ≠ 0`. -/
theorem intervalPoincarePoly_ne_zero_of_bruhatLE {u v : W} (huv : cs.BruhatLE u v) :
    cs.intervalPoincarePoly u v ≠ 0 := by
  intro h
  have h0 := cs.coeff_intervalPoincarePoly_zero huv
  rw [h, coeff_zero] at h0
  exact zero_ne_one h0

/-- Evaluating `cs.intervalPoincarePoly u v` at `q : ℤ` yields
`∑_{w ∈ [u, v]} q^{ℓ(w) - ℓ(u)}`. -/
theorem eval_intervalPoincarePoly (u v : W) (q : ℤ) :
    (cs.intervalPoincarePoly u v).eval q =
      ∑ w ∈ (cs.finite_bruhatInterval u v).toFinset, q ^ (cs.length w - cs.length u) := by
  rw [intervalPoincarePoly_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun w _ ↦ by rw [eval_pow, eval_X]

/-- Evaluating `cs.intervalPoincarePoly u v` at `1` gives the cardinality of `[u, v]`. -/
@[simp]
theorem eval_one_intervalPoincarePoly (u v : W) :
    (cs.intervalPoincarePoly u v).eval 1 = (Nat.card (cs.bruhatInterval u v) : ℤ) := by
  rw [eval_intervalPoincarePoly]
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Set.ncard_coe_finset (cs.finite_bruhatInterval u v).toFinset,
    (cs.finite_bruhatInterval u v).coe_toFinset, Nat.card_coe_set_eq]

/-- When `cs.BruhatLE u v`, the degree of `cs.intervalPoincarePoly u v` is
`cs.length v - cs.length u`. -/
theorem natDegree_intervalPoincarePoly {u v : W} (huv : cs.BruhatLE u v) :
    (cs.intervalPoincarePoly u v).natDegree = cs.length v - cs.length u := by
  refine le_antisymm ?_ ?_
  · rw [intervalPoincarePoly_def]
    refine natDegree_sum_le_of_forall_le _ _ fun w hw ↦ ?_
    have hwv : cs.BruhatLE w v :=
      (cs.mem_bruhatInterval.mp ((cs.finite_bruhatInterval u v).mem_toFinset.mp hw)).2
    have hle : cs.length w ≤ cs.length v := hwv.length_le
    refine (natDegree_X_pow_le _).trans (Nat.sub_le_sub_right hle _)
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_intervalPoincarePoly]
    have hmem : v ∈ cs.lowerRankLevel u v (cs.length v - cs.length u) :=
      cs.mem_lowerRankLevel.mpr
        ⟨cs.mem_bruhatInterval_right huv, (Nat.add_sub_of_le huv.length_le).symm⟩
    have hne : Nonempty (cs.lowerRankLevel u v (cs.length v - cs.length u)) := ⟨⟨v, hmem⟩⟩
    have := (cs.finite_lowerRankLevel u v (cs.length v - cs.length u)).to_subtype
    exact_mod_cast Nat.card_pos.ne'

/-- When `cs.BruhatLE u v`, `cs.intervalPoincarePoly u v` is monic (`leadingCoeff = 1`). -/
theorem leadingCoeff_intervalPoincarePoly {u v : W} (huv : cs.BruhatLE u v) :
    (cs.intervalPoincarePoly u v).leadingCoeff = 1 := by
  rw [leadingCoeff, cs.natDegree_intervalPoincarePoly huv, coeff_intervalPoincarePoly]
  norm_cast
  rw [Nat.card_eq_one_iff_unique]
  have hlen : cs.length u ≤ cs.length v := huv.length_le
  refine ⟨⟨?_⟩, ⟨⟨v, cs.mem_lowerRankLevel.mpr
    ⟨cs.mem_bruhatInterval_right huv, (Nat.add_sub_of_le hlen).symm⟩⟩⟩⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨hxint, hxlen⟩ := cs.mem_lowerRankLevel.mp hx
  obtain ⟨hyint, hylen⟩ := cs.mem_lowerRankLevel.mp hy
  exact Subtype.ext
    ((cs.eq_right_of_length_eq_right hxint (by omega)).trans
      (cs.eq_right_of_length_eq_right hyint (by omega)).symm)

/-- For the longest element `w₀` of a finite Coxeter group, `intervalPoincarePoly cs 1 w₀`
coincides with `TauCeti.poincarePolynomial cs`. -/
theorem intervalPoincarePoly_one_eq_poincarePolynomial [Finite W] {w₀ : W} (hw₀ : cs.IsLongest w₀) :
    cs.intervalPoincarePoly 1 w₀ = TauCeti.poincarePolynomial cs := by
  have : Fintype W := Fintype.ofFinite W
  classical
  rw [intervalPoincarePoly_eq_sum_finset, TauCeti.poincarePolynomial_eq_sum]
  have hfilt : Finset.univ.filter (fun w ↦ cs.BruhatLE 1 w ∧ cs.BruhatLE w w₀) = Finset.univ := by
    ext w
    simp [hw₀.bruhatLE w]
  rw [hfilt]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [cs.length_one, Nat.sub_zero]

section Transport

variable {B' H : Type*} [Group H]

private theorem isReflection_reindex (e : B ≃ B') (t : W) :
    (cs.reindex e).IsReflection t ↔ cs.IsReflection t := by
  constructor <;> rintro ⟨w, i, rfl⟩
  · exact ⟨w, e.symm i, by simp⟩
  · exact ⟨w, e i, by simp⟩

private theorem bruhatLE_reindex (e : B ≃ B') (u v : W) :
    (cs.reindex e).BruhatLE u v ↔ cs.BruhatLE u v := by
  have hstep : ∀ a b : W, (cs.reindex e).BruhatStep a b ↔ cs.BruhatStep a b := fun a b ↦ by
    simp only [CoxeterSystem.bruhatStep_iff, isReflection_reindex, cs.length_reindex]
  rw [CoxeterSystem.bruhatLE_iff_reflTransGen, CoxeterSystem.bruhatLE_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((hstep _ _).mp hs)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((hstep _ _).mpr hs)

private theorem isReflection_map (e : W ≃* H) (t : W) :
    (cs.map e).IsReflection (e t) ↔ cs.IsReflection t := by
  constructor
  · rintro ⟨h, i, hEq⟩
    refine ⟨e.symm h, i, e.injective ?_⟩
    simpa [CoxeterSystem.map_simple] using hEq
  · rintro ⟨w, i, rfl⟩
    exact ⟨e w, i, by simp⟩

private theorem bruhatLE_map (e : W ≃* H) (u v : W) :
    (cs.map e).BruhatLE (e u) (e v) ↔ cs.BruhatLE u v := by
  have hstep : ∀ a b : W, (cs.map e).BruhatStep (e a) (e b) ↔ cs.BruhatStep a b := fun a b ↦ by
    simp only [CoxeterSystem.bruhatStep_iff]
    constructor
    · rintro ⟨t', ht', heq, hlen⟩
      obtain ⟨t, rfl⟩ := e.surjective t'
      refine ⟨t, (cs.isReflection_map e t).mp ht', e.injective (by simpa using heq), ?_⟩
      simpa [← map_mul, cs.length_map] using hlen
    · rintro ⟨t, ht, rfl, hlen⟩
      exact ⟨e t, (cs.isReflection_map e t).mpr ht, by simp,
        by simpa [← map_mul, cs.length_map] using hlen⟩
  rw [CoxeterSystem.bruhatLE_iff_reflTransGen, CoxeterSystem.bruhatLE_iff_reflTransGen]
  constructor
  · intro h
    suffices ∀ x y : H, Relation.ReflTransGen (cs.map e).BruhatStep x y →
        Relation.ReflTransGen cs.BruhatStep (e.symm x) (e.symm y) by
      simpa using this (e u) (e v) h
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
      refine ih.tail ((hstep _ _).mp ?_)
      simpa using hs
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((hstep _ _).mpr hs)

/-- `intervalPoincarePoly` is invariant under relabelling simple reflections. -/
@[simp]
theorem intervalPoincarePoly_reindex (e : B ≃ B') (u v : W) :
    (cs.reindex e).intervalPoincarePoly u v = cs.intervalPoincarePoly u v := by
  classical
  have hset : (cs.reindex e).bruhatInterval u v = cs.bruhatInterval u v := by
    ext w
    simp [mem_bruhatInterval, cs.bruhatLE_reindex]
  have hfin : ((cs.reindex e).finite_bruhatInterval u v).toFinset =
      (cs.finite_bruhatInterval u v).toFinset := by
    ext w
    simp [hset]
  rw [intervalPoincarePoly_def, intervalPoincarePoly_def, hfin]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [cs.length_reindex]

/-- `intervalPoincarePoly` is invariant under transporting a Coxeter system along a group
isomorphism. -/
@[simp]
theorem intervalPoincarePoly_map (e : W ≃* H) (u v : W) :
    (cs.map e).intervalPoincarePoly (e u) (e v) = cs.intervalPoincarePoly u v := by
  classical
  rw [intervalPoincarePoly_def, intervalPoincarePoly_def]
  refine (Finset.sum_bij (fun w _ ↦ e w)
    (fun w hw ↦ by
      simp only [Set.Finite.mem_toFinset, mem_bruhatInterval, cs.bruhatLE_map] at hw ⊢
      exact hw)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ by
      obtain ⟨w, rfl⟩ := e.surjective y
      simp only [Set.Finite.mem_toFinset, mem_bruhatInterval, cs.bruhatLE_map] at hy ⊢
      exact ⟨w, hy, rfl⟩)
    (fun w _ ↦ by simp [cs.length_map])).symm

end Transport

/-! ### Rank symmetry and self-reciprocity of interval Poincaré polynomials -/

/-- A closed Bruhat interval `[u, v]` is **rank-symmetric** if for every `k`, the number of
elements at rank `k` above `u` equals the number of elements at corank `k` below `v`. -/
@[expose] def IsRankSymmetric (u v : W) : Prop :=
  ∀ k : ℕ, Nat.card (cs.lowerRankLevel u v k) = Nat.card (cs.upperRankLevel u v k)

/-- Characterization of `CoxeterSystem.IsRankSymmetric`. -/
theorem isRankSymmetric_iff {u v : W} :
    cs.IsRankSymmetric u v ↔
      ∀ k : ℕ, Nat.card (cs.lowerRankLevel u v k) = Nat.card (cs.upperRankLevel u v k) :=
  Iff.rfl

/-- Every singleton interval `[u, u]` is rank-symmetric. -/
theorem isRankSymmetric_self (u : W) : cs.IsRankSymmetric u u := by
  intro k
  have heq : cs.lowerRankLevel u u k = cs.upperRankLevel u u k := by
    ext w
    simp only [mem_lowerRankLevel, mem_upperRankLevel, mem_bruhatInterval]
    exact ⟨fun ⟨⟨huw, hwu⟩, _⟩ ↦ ⟨⟨huw, hwu⟩, by rw [hwu.antisymm huw] at *; omega⟩,
      fun ⟨⟨huw, hwu⟩, _⟩ ↦ ⟨⟨huw, hwu⟩, by rw [hwu.antisymm huw] at *; omega⟩⟩
  rw [heq]

/-- For `u ≤ v`, the interval Poincaré polynomial `cs.intervalPoincarePoly u v` is
self-reciprocal (palindromic) if and only if `[u, v]` is rank-symmetric. -/
theorem isSelfReciprocal_intervalPoincarePoly_iff {u v : W} (huv : cs.BruhatLE u v) :
    (cs.intervalPoincarePoly u v).IsSelfReciprocal ↔ cs.IsRankSymmetric u v := by
  rw [Polynomial.isSelfReciprocal_iff_coeff, cs.natDegree_intervalPoincarePoly huv,
    isRankSymmetric_iff]
  constructor
  · intro h k
    by_cases hk : k ≤ cs.length v - cs.length u
    · have hc := h k hk
      rw [cs.coeff_intervalPoincarePoly, cs.coeff_intervalPoincarePoly,
        PaperLib.CoxeterSystem.lowerRankLevel_sub_eq_upperRankLevel cs huv hk] at hc
      exact_mod_cast hc
    · rw [PaperLib.CoxeterSystem.lowerRankLevel_eq_empty_of_lt cs (lt_of_not_ge hk),
        PaperLib.CoxeterSystem.upperRankLevel_eq_empty_of_lt cs (lt_of_not_ge hk)]
  · intro h k hk
    rw [cs.coeff_intervalPoincarePoly, cs.coeff_intervalPoincarePoly,
      PaperLib.CoxeterSystem.lowerRankLevel_sub_eq_upperRankLevel cs huv hk]
    exact_mod_cast h k

/-- Every lower interval `[1, w₀]` to the longest element of a finite Coxeter group is
rank-symmetric. -/
theorem isRankSymmetric_one_of_isLongest {w₀ : W} (hw₀ : cs.IsLongest w₀) :
    cs.IsRankSymmetric 1 w₀ := by
  intro k
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w * w₀, cs.mem_upperRankLevel.mpr ?_⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w * w₀, cs.mem_lowerRankLevel.mpr ?_⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (hw₀.mul_mul_cancel_right w)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (hw₀.mul_mul_cancel_right w) }
  · obtain ⟨_, hwlen⟩ := cs.mem_lowerRankLevel.mp hw
    have := hw₀.length_mul_add_length w
    rw [cs.length_one, zero_add] at hwlen
    exact ⟨cs.mem_bruhatInterval.mpr ⟨cs.one_bruhatLE _, hw₀.bruhatLE _⟩, by omega⟩
  · obtain ⟨_, hwlen⟩ := cs.mem_upperRankLevel.mp hw
    have := hw₀.length_mul_add_length w
    rw [cs.length_one, zero_add]
    exact ⟨cs.mem_bruhatInterval.mpr ⟨cs.one_bruhatLE _, hw₀.bruhatLE _⟩, by omega⟩

/-! ### Interval self-duality and cover bipartite graphs -/

/-- A closed Bruhat interval `[u, v]` is **self-dual** if it admits an order-reversing bijection
onto itself with respect to strong Bruhat order. -/
@[expose] def IsIntervalSelfDual (u v : W) : Prop :=
  ∃ e : cs.bruhatInterval u v ≃ cs.bruhatInterval u v,
    ∀ x y : cs.bruhatInterval u v, cs.BruhatLE x.1 y.1 ↔ cs.BruhatLE (e y).1 (e x).1

/-- Characterization of `CoxeterSystem.IsIntervalSelfDual`. -/
theorem isIntervalSelfDual_iff {u v : W} :
    cs.IsIntervalSelfDual u v ↔
      ∃ e : cs.bruhatInterval u v ≃ cs.bruhatInterval u v,
        ∀ x y : cs.bruhatInterval u v, cs.BruhatLE x.1 y.1 ↔ cs.BruhatLE (e y).1 (e x).1 :=
  Iff.rfl

/-- Characterization of `CoxeterSystem.IsIntervalSelfDual` as an order isomorphism with the dual
poset `(cs.bruhatInterval u v)ᵒᵈ` under the induced Bruhat partial order. -/
theorem isIntervalSelfDual_iff_nonempty_orderIso_dual {u v : W} :
    cs.IsIntervalSelfDual u v ↔
      let _ : PartialOrder W := cs.bruhatPartialOrder
      Nonempty (OrderIso (cs.bruhatInterval u v) (OrderDual (cs.bruhatInterval u v))) := by
  let _ : PartialOrder W := cs.bruhatPartialOrder
  constructor
  · rintro ⟨e, he⟩
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} ↦ ?_ }⟩
    have h1 : (@LE.le (OrderDual (cs.bruhatInterval u v)) _ (e x) (e y)) ↔
        cs.BruhatLE (e y).1 (e x).1 := by
      change cs.bruhatPartialOrder.le (e y).1 (e x).1 ↔ _
      rw [cs.bruhatPartialOrder_le]
    have h2 : (x ≤ y) ↔ cs.BruhatLE x.1 y.1 := by
      change cs.bruhatPartialOrder.le x.1 y.1 ↔ _
      rw [cs.bruhatPartialOrder_le]
    exact h1.trans ((he x y).symm.trans h2.symm)
  · rintro ⟨e⟩
    refine ⟨e.toEquiv, fun x y ↦ ?_⟩
    have h1 : (e x ≤ e y) ↔ cs.BruhatLE (e.toEquiv y).1 (e.toEquiv x).1 := by
      change cs.bruhatPartialOrder.le (e y).1 (e x).1 ↔ _
      rw [cs.bruhatPartialOrder_le]; rfl
    have h2 : (x ≤ y) ↔ cs.BruhatLE x.1 y.1 := by
      change cs.bruhatPartialOrder.le x.1 y.1 ↔ _
      rw [cs.bruhatPartialOrder_le]
    exact h2.symm.trans ((e.map_rel_iff (a := x) (b := y)).symm.trans h1)

/-- Every singleton interval `[u, u]` is self-dual. -/
theorem isIntervalSelfDual_self (u : W) : cs.IsIntervalSelfDual u u :=
  ⟨Equiv.refl _, fun x y ↦ by
    have hxint := cs.mem_bruhatInterval.mp x.2
    have hyint := cs.mem_bruhatInterval.mp y.2
    have hx : x.1 = u := hxint.2.antisymm hxint.1
    have hy : y.1 = u := hyint.2.antisymm hyint.1
    simp [hx, hy, cs.bruhatLE_refl]⟩

end IntervalPoincare

end CoxeterSystem

namespace PaperLib.CoxeterSystem

section IntervalPoincare

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem bruhatCovBy_antiAut {u v : W}
    (e : cs.bruhatInterval u v ≃ cs.bruhatInterval u v)
    (he : ∀ x y : cs.bruhatInterval u v, cs.BruhatLE x.1 y.1 ↔ cs.BruhatLE (e y).1 (e x).1)
    {a b : cs.bruhatInterval u v} (hab : cs.BruhatCovBy a.1 b.1) :
    cs.BruhatCovBy (e b).1 (e a).1 := by
  rw [cs.bruhatCovBy_iff_covBy] at hab ⊢
  let _ : PartialOrder W := cs.bruhatPartialOrder
  refine ⟨cs.bruhatPartialOrder_lt.mpr ⟨(he a b).mp (cs.bruhatPartialOrder_lt.mp hab.1).1,
      fun hba ↦ (cs.bruhatPartialOrder_lt.mp hab.1).2 ?_⟩, fun z hbz hza ↦ ?_⟩
  · exact congrArg Subtype.val (e.injective (Subtype.ext hba)).symm
  · have hbz' := cs.bruhatPartialOrder_lt.mp hbz
    have hza' := cs.bruhatPartialOrder_lt.mp hza
    have hzmem : z ∈ cs.bruhatInterval u v :=
      cs.mem_bruhatInterval.mpr ⟨(cs.mem_bruhatInterval.mp (e b).2).1.trans hbz'.1,
        hza'.1.trans (cs.mem_bruhatInterval.mp (e a).2).2⟩
    let z' : cs.bruhatInterval u v := ⟨z, hzmem⟩
    have hpre : ∀ {p q : cs.bruhatInterval u v},
        cs.bruhatPartialOrder.lt (e q).1 (e p).1 → cs.bruhatPartialOrder.lt p.1 q.1 := by
      intro p q hpq
      have hpq' := cs.bruhatPartialOrder_lt.mp hpq
      refine cs.bruhatPartialOrder_lt.mpr ⟨(he p q).mpr hpq'.1, fun h ↦ ?_⟩
      exact hpq'.2 (congrArg (fun t : cs.bruhatInterval u v ↦ (e t).1) (Subtype.ext h)).symm
    have h1 : cs.bruhatPartialOrder.lt a.1 (e.symm z').1 := hpre (by simpa using hza)
    have h2 : cs.bruhatPartialOrder.lt (e.symm z').1 b.1 := hpre (by simpa using hbz)
    exact hab.2 h1 h2

/-- Any order-reversing bijection `e` on `[u, v]` reverses Bruhat covering relations:
`a ⋖_B b ↔ e b ⋖_B e a`. -/
theorem bruhatCovBy_antiAut_iff {u v : W}
    (e : cs.bruhatInterval u v ≃ cs.bruhatInterval u v)
    (he : ∀ x y : cs.bruhatInterval u v, cs.BruhatLE x.1 y.1 ↔ cs.BruhatLE (e y).1 (e x).1)
    (a b : cs.bruhatInterval u v) :
    cs.BruhatCovBy a.1 b.1 ↔ cs.BruhatCovBy (e b).1 (e a).1 := by
  constructor
  · exact bruhatCovBy_antiAut cs e he
  · intro hcov
    have hesymm : ∀ x y : cs.bruhatInterval u v,
        cs.BruhatLE x.1 y.1 ↔ cs.BruhatLE (e.symm y).1 (e.symm x).1 := fun x y ↦ by
      have h := (he (e.symm y) (e.symm x)).symm
      simpa using h
    simpa using bruhatCovBy_antiAut cs e.symm hesymm hcov

/-- For `u ≤ v`, any order-reversing bijection `e` on `[u, v]` maps the bottom element `u`
to `v`. -/
theorem antiAut_apply_left {u v : W} (huv : cs.BruhatLE u v)
    (e : cs.bruhatInterval u v ≃ cs.bruhatInterval u v)
    (he : ∀ x y : cs.bruhatInterval u v, cs.BruhatLE x.1 y.1 ↔ cs.BruhatLE (e y).1 (e x).1) :
    (e ⟨u, cs.mem_bruhatInterval_left huv⟩).1 = v := by
  let u' : cs.bruhatInterval u v := ⟨u, cs.mem_bruhatInterval_left huv⟩
  let v' : cs.bruhatInterval u v := ⟨v, cs.mem_bruhatInterval_right huv⟩
  have h1 : cs.BruhatLE v (e u').1 := by
    have hle : cs.BruhatLE u (e.symm v').1 := (cs.mem_bruhatInterval.mp (e.symm v').2).1
    simpa using (he u' (e.symm v')).mp hle
  exact (cs.mem_bruhatInterval.mp (e u').2).2.antisymm h1

/-- For `u ≤ v`, any order-reversing bijection `e` on `[u, v]` maps the top element `v` to `u`. -/
theorem antiAut_apply_right {u v : W} (huv : cs.BruhatLE u v)
    (e : cs.bruhatInterval u v ≃ cs.bruhatInterval u v)
    (he : ∀ x y : cs.bruhatInterval u v, cs.BruhatLE x.1 y.1 ↔ cs.BruhatLE (e y).1 (e x).1) :
    (e ⟨v, cs.mem_bruhatInterval_right huv⟩).1 = u := by
  let u' : cs.bruhatInterval u v := ⟨u, cs.mem_bruhatInterval_left huv⟩
  let v' : cs.bruhatInterval u v := ⟨v, cs.mem_bruhatInterval_right huv⟩
  have h1 : cs.BruhatLE (e v').1 u := by
    have hle : cs.BruhatLE (e.symm u').1 v := (cs.mem_bruhatInterval.mp (e.symm u').2).2
    simpa using (he (e.symm u') v').mp hle
  exact h1.antisymm (cs.mem_bruhatInterval.mp (e v').2).1

end IntervalPoincare

end PaperLib.CoxeterSystem

namespace CoxeterSystem

section IntervalPoincare

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Any order-reversing bijection `e` on `[u, v]` sends `u` to `v` and `v` to `u`, and satisfies
`cs.length x.1 + cs.length (e x).1 = cs.length u + cs.length v` for every `x ∈ [u, v]`. -/
theorem length_add_length_of_antiAut {u v : W}
    (e : cs.bruhatInterval u v ≃ cs.bruhatInterval u v)
    (he : ∀ x y : cs.bruhatInterval u v, cs.BruhatLE x.1 y.1 ↔ cs.BruhatLE (e y).1 (e x).1)
    (x : cs.bruhatInterval u v) :
    cs.length x.1 + cs.length (e x).1 = cs.length u + cs.length v := by
  have hxint := cs.mem_bruhatInterval.mp x.2
  have huv : cs.BruhatLE u v := hxint.1.trans hxint.2
  let u' : cs.bruhatInterval u v := ⟨u, cs.mem_bruhatInterval_left huv⟩
  have heu : (e u').1 = v := PaperLib.CoxeterSystem.antiAut_apply_left cs huv e he
  suffices H : ∀ d : ℕ, ∀ y : cs.bruhatInterval u v,
      cs.length y.1 - cs.length u = d →
      cs.length y.1 + cs.length (e y).1 = cs.length u + cs.length v from
    H (cs.length x.1 - cs.length u) x rfl
  intro d
  induction d with
  | zero =>
    intro y hy
    have hle : cs.length u ≤ cs.length y.1 := (cs.mem_bruhatInterval.mp y.2).1.length_le
    have hyu : y = u' := Subtype.ext (cs.eq_left_of_length_eq_left y.2
      (le_antisymm (Nat.sub_eq_zero_iff_le.mp hy) hle))
    rw [hyu, heu]
  | succ d ih =>
    intro y hy
    have hyint := cs.mem_bruhatInterval.mp y.2
    have hne : u ≠ y.1 := by
      intro heq
      rw [← heq, Nat.sub_self] at hy
      omega
    obtain ⟨z, huz, hzx, hzlen⟩ := hyint.1.exists_bruhatStep_of_ne hne
    let z' : cs.bruhatInterval u v :=
      ⟨z, cs.mem_bruhatInterval.mpr ⟨huz, hzx.bruhatLE.trans hyint.2⟩⟩
    have hzcov : cs.BruhatCovBy z'.1 y.1 := cs.bruhatCovBy_iff.mpr ⟨hzx.bruhatLE, hzlen⟩
    have hecov : cs.BruhatCovBy (e y).1 (e z').1 :=
      (PaperLib.CoxeterSystem.bruhatCovBy_antiAut_iff cs e he z' y).mp hzcov
    have helen := hecov.length_add_one_eq
    have huzlen : cs.length u ≤ cs.length z := huz.length_le
    have ihz := ih z' (by change cs.length z - cs.length u = d; omega)
    change cs.length z + cs.length (e z').1 = cs.length u + cs.length v at ihz
    omega

/-- Every self-dual Bruhat interval is rank-symmetric. -/
theorem IsIntervalSelfDual.isRankSymmetric {u v : W} (h : cs.IsIntervalSelfDual u v) :
    cs.IsRankSymmetric u v := by
  obtain ⟨e, he⟩ := h
  intro k
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨w, hw⟩ ↦ ⟨(e ⟨w, (cs.mem_lowerRankLevel.mp hw).1⟩).1,
        cs.mem_upperRankLevel.mpr ⟨(e ⟨w, (cs.mem_lowerRankLevel.mp hw).1⟩).2, ?_⟩⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨(e.symm ⟨w, (cs.mem_upperRankLevel.mp hw).1⟩).1,
        cs.mem_lowerRankLevel.mpr ⟨(e.symm ⟨w, (cs.mem_upperRankLevel.mp hw).1⟩).2, ?_⟩⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by simp) }
  · obtain ⟨hwint, _⟩ := cs.mem_lowerRankLevel.mp hw
    have hlen := cs.length_add_length_of_antiAut e he ⟨w, hwint⟩
    change cs.length w + cs.length (e ⟨w, hwint⟩).1 = cs.length u + cs.length v at hlen
    omega
  · obtain ⟨hwint, _⟩ := cs.mem_upperRankLevel.mp hw
    have hlen := cs.length_add_length_of_antiAut e he (e.symm ⟨w, hwint⟩)
    simp only [Equiv.apply_symm_apply] at hlen
    omega

end IntervalPoincare

end CoxeterSystem

namespace PaperLib.CoxeterSystem

section IntervalPoincare

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every self-dual Bruhat interval has a self-reciprocal interval Poincaré polynomial, without
assuming `cs.BruhatLE u v` (since `intervalPoincarePoly u v = 0` when `¬ cs.BruhatLE u v`). -/
theorem isSelfReciprocal_intervalPoincarePoly_of_isIntervalSelfDual {u v : W}
    (h : cs.IsIntervalSelfDual u v) : (cs.intervalPoincarePoly u v).IsSelfReciprocal := by
  by_cases huv : cs.BruhatLE u v
  · exact (cs.isSelfReciprocal_intervalPoincarePoly_iff huv).mpr h.isRankSymmetric
  · rw [cs.intervalPoincarePoly_eq_zero_of_not_bruhatLE huv]
    exact Polynomial.isSelfReciprocal_zero

end IntervalPoincare

end PaperLib.CoxeterSystem

namespace CoxeterSystem

section IntervalPoincare

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every self-dual Bruhat interval has a self-reciprocal interval Poincaré polynomial. -/
theorem IsIntervalSelfDual.isSelfReciprocal_intervalPoincarePoly {u v : W} (huv : cs.BruhatLE u v)
    (h : cs.IsIntervalSelfDual u v) : (cs.intervalPoincarePoly u v).IsSelfReciprocal :=
  (cs.isSelfReciprocal_intervalPoincarePoly_iff huv).mpr h.isRankSymmetric

/-- The **lower cover bipartite graph** $\Gamma_{[u, v]}$ on $P_1^{[u,v]} \sqcup P_2^{[u,v]}$,
joining relative-rank-$1$ elements to relative-rank-$2$ elements via Bruhat covering relations. -/
@[expose] def lowerCoverBipartiteGraph (u v : W) :
    SimpleGraph (Sum (cs.lowerRankLevel u v 1) (cs.lowerRankLevel u v 2)) where
  Adj a b := match a, b with
    | .inl x, .inr y => cs.BruhatCovBy x.1 y.1
    | .inr y, .inl x => cs.BruhatCovBy x.1 y.1
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h ↦ by cases a <;> exact h⟩

/-- The **upper cover bipartite graph** $\Gamma^{[u, v]}$ on
$P_{\ell(v)-1}^{[u,v]} \sqcup P_{\ell(v)-2}^{[u,v]}$, joining corank-$1$ elements to corank-$2$
elements via Bruhat covering relations. -/
@[expose] def upperCoverBipartiteGraph (u v : W) :
    SimpleGraph (Sum (cs.upperRankLevel u v 1) (cs.upperRankLevel u v 2)) where
  Adj a b := match a, b with
    | .inl x, .inr y => cs.BruhatCovBy y.1 x.1
    | .inr y, .inl x => cs.BruhatCovBy y.1 x.1
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h ↦ by cases a <;> exact h⟩

/-- Adjacency characterization for `CoxeterSystem.lowerCoverBipartiteGraph`. -/
@[simp]
theorem lowerCoverBipartiteGraph_adj_inl_inr (u v : W)
    (x : cs.lowerRankLevel u v 1) (y : cs.lowerRankLevel u v 2) :
    (cs.lowerCoverBipartiteGraph u v).Adj (.inl x) (.inr y) ↔ cs.BruhatCovBy x.1 y.1 :=
  Iff.rfl

/-- Adjacency characterization for `CoxeterSystem.upperCoverBipartiteGraph`. -/
@[simp]
theorem upperCoverBipartiteGraph_adj_inl_inr (u v : W)
    (x : cs.upperRankLevel u v 1) (y : cs.upperRankLevel u v 2) :
    (cs.upperCoverBipartiteGraph u v).Adj (.inl x) (.inr y) ↔ cs.BruhatCovBy y.1 x.1 :=
  Iff.rfl

private noncomputable def rankLevelEquivOfAntiAut {u v : W}
    (e : cs.bruhatInterval u v ≃ cs.bruhatInterval u v)
    (he : ∀ x y : cs.bruhatInterval u v, cs.BruhatLE x.1 y.1 ↔ cs.BruhatLE (e y).1 (e x).1)
    (k : ℕ) : cs.lowerRankLevel u v k ≃ cs.upperRankLevel u v k where
  toFun x := ⟨(e ⟨x.1, (cs.mem_lowerRankLevel.mp x.2).1⟩).1, by
    obtain ⟨hxint, _⟩ := cs.mem_lowerRankLevel.mp x.2
    have hlen := cs.length_add_length_of_antiAut e he ⟨x.1, hxint⟩
    change cs.length x.1 + cs.length (e ⟨x.1, hxint⟩).1 = cs.length u + cs.length v at hlen
    exact cs.mem_upperRankLevel.mpr ⟨(e ⟨x.1, hxint⟩).2, by omega⟩⟩
  invFun x := ⟨(e.symm ⟨x.1, (cs.mem_upperRankLevel.mp x.2).1⟩).1, by
    obtain ⟨hxint, _⟩ := cs.mem_upperRankLevel.mp x.2
    have hlen := cs.length_add_length_of_antiAut e he (e.symm ⟨x.1, hxint⟩)
    simp only [Equiv.apply_symm_apply] at hlen
    exact cs.mem_lowerRankLevel.mpr ⟨(e.symm ⟨x.1, hxint⟩).2, by omega⟩⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

/-- If `[u, v]` is self-dual, then its lower and upper cover bipartite graphs are isomorphic. -/
theorem IsIntervalSelfDual.nonempty_lowerCoverBipartiteGraphIso {u v : W}
    (h : cs.IsIntervalSelfDual u v) :
    Nonempty (cs.lowerCoverBipartiteGraph u v ≃g cs.upperCoverBipartiteGraph u v) := by
  obtain ⟨e, he⟩ := h
  let e1 := cs.rankLevelEquivOfAntiAut e he 1
  let e2 := cs.rankLevelEquivOfAntiAut e he 2
  have hadj : ∀ (x : cs.lowerRankLevel u v 1) (y : cs.lowerRankLevel u v 2),
      cs.BruhatCovBy (e2 y).1 (e1 x).1 ↔ cs.BruhatCovBy x.1 y.1 := fun x y ↦ by
    obtain ⟨hxint, _⟩ := cs.mem_lowerRankLevel.mp x.2
    obtain ⟨hyint, _⟩ := cs.mem_lowerRankLevel.mp y.2
    have hlen1 := cs.length_add_length_of_antiAut e he ⟨x.1, hxint⟩
    have hlen2 := cs.length_add_length_of_antiAut e he ⟨y.1, hyint⟩
    change cs.length x.1 + cs.length (e ⟨x.1, hxint⟩).1 = cs.length u + cs.length v at hlen1
    change cs.length y.1 + cs.length (e ⟨y.1, hyint⟩).1 = cs.length u + cs.length v at hlen2
    rw [cs.bruhatCovBy_iff, cs.bruhatCovBy_iff]
    change cs.BruhatLE (e ⟨y.1, hyint⟩).1 (e ⟨x.1, hxint⟩).1 ∧
        cs.length (e ⟨y.1, hyint⟩).1 + 1 = cs.length (e ⟨x.1, hxint⟩).1 ↔
      cs.BruhatLE x.1 y.1 ∧ cs.length x.1 + 1 = cs.length y.1
    rw [(he ⟨x.1, hxint⟩ ⟨y.1, hyint⟩).symm, and_congr_right_iff]
    exact fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  refine ⟨⟨Equiv.sumCongr e1 e2, ?_⟩⟩
  intro a b
  cases a with
  | inl x =>
    cases b with
    | inl y => simp [lowerCoverBipartiteGraph, upperCoverBipartiteGraph]
    | inr y =>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        lowerCoverBipartiteGraph_adj_inl_inr, upperCoverBipartiteGraph_adj_inl_inr]
      exact hadj x y
  | inr x =>
    cases b with
    | inl y =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
        lowerCoverBipartiteGraph, upperCoverBipartiteGraph]
      exact hadj y x
    | inr y => simp [lowerCoverBipartiteGraph, upperCoverBipartiteGraph]

/-- Contrapositive criterion: if the lower and upper cover bipartite graphs of `[u, v]` are not
isomorphic, then `[u, v]` is not self-dual. -/
theorem not_isIntervalSelfDual_of_isEmpty_bipartiteIso {u v : W}
    (h : IsEmpty (cs.lowerCoverBipartiteGraph u v ≃g cs.upperCoverBipartiteGraph u v)) :
    ¬ cs.IsIntervalSelfDual u v := fun hsd ↦
  let ⟨e⟩ := hsd.nonempty_lowerCoverBipartiteGraphIso
  h.false e

end IntervalPoincare

section NonVacuity

example :
    let cs := TauCeti.permCoxeterSystem 3
    let w₀ := cs.longestElement
    (1 : Equiv.Perm (Fin 3)) ≠ w₀ ∧
    cs.BruhatLE 1 w₀ ∧
    cs.IsRankSymmetric 1 w₀ ∧
    (cs.intervalPoincarePoly 1 w₀).IsSelfReciprocal ∧
    cs.IsIntervalSelfDual 1 w₀ ∧
    Nonempty (cs.lowerCoverBipartiteGraph 1 w₀ ≃g cs.upperCoverBipartiteGraph 1 w₀) := by
  let cs := TauCeti.permCoxeterSystem 3
  let w₀ := cs.longestElement
  have hw₀ : cs.IsLongest w₀ := cs.isLongest_longestElement
  have h1w₀ : cs.BruhatLE 1 w₀ := hw₀.bruhatLE 1
  have hne : (1 : Equiv.Perm (Fin 3)) ≠ w₀ := by
    intro h
    have hs0 := hw₀.bruhatLE (cs.simple ⟨0, by decide⟩)
    rw [← h] at hs0
    exact cs.simple_ne_one ⟨0, by decide⟩ (cs.bruhatLE_one_iff.mp hs0)
  have hsymm : cs.IsRankSymmetric 1 w₀ := cs.isRankSymmetric_one_of_isLongest hw₀
  have hsr : (cs.intervalPoincarePoly 1 w₀).IsSelfReciprocal :=
    (cs.isSelfReciprocal_intervalPoincarePoly_iff h1w₀).mpr hsymm
  have hsd : cs.IsIntervalSelfDual 1 w₀ := by
    refine ⟨{
      toFun := fun x ↦ ⟨x.1 * w₀, cs.mem_bruhatInterval.mpr ⟨cs.one_bruhatLE _, hw₀.bruhatLE _⟩⟩
      invFun := fun x ↦ ⟨x.1 * w₀, cs.mem_bruhatInterval.mpr ⟨cs.one_bruhatLE _, hw₀.bruhatLE _⟩⟩
      left_inv := fun x ↦ Subtype.ext (hw₀.mul_mul_cancel_right x.1)
      right_inv := fun x ↦ Subtype.ext (hw₀.mul_mul_cancel_right x.1) }, fun x y ↦ ?_⟩
    exact (hw₀.bruhatLE_mul_iff).symm
  exact ⟨hne, h1w₀, hsymm, hsr, hsd, hsd.nonempty_lowerCoverBipartiteGraphIso⟩

end NonVacuity

end CoxeterSystem
