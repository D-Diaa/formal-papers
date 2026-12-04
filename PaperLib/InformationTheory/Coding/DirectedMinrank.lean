/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.InformationTheory.Coding.ZeroPattern

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Graph Minrank, Principal Submatrix Extraction, and Random Digraph Lower Bounds

This module develops the directed graph minrank parameter from index coding theory
(Bar-Yossef–Birk–Jayram–Kol 2006), the greedy light-basis principal submatrix extraction lemma, and
the Alon–Balla–Gishboliner–Mond–Mousset lower bound on the minrank of Erdős–Rényi random directed
graphs and all of their induced subgraphs (2020), formalized under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.Coding.FitsDigraph`: a matrix `M : Matrix V V F` fits a directed
  graph `G : Digraph V` if all diagonal entries of `M` are nonzero and `M i j = 0` for all
  distinct `i ≠ j` with `¬ G.Adj i j`.
* `PaperLib.InformationTheory.Coding.digraphMinRank`: the minimum rank over a field `F` among all
  matrices fitting `G`.
* `PaperLib.InformationTheory.Coding.erdosRenyiDigraphPMF`: the Erdős–Rényi random directed graph
  distribution `G(n, q)` on `Digraph (Fin n)`.

## Main results

* `PaperLib.InformationTheory.Coding.exists_nks_principal_submatrix`: every `n × n` matrix of rank
  `k` (`n ≥ 1`) contains an `(n', k', s')`-principal submatrix with `k' * n ≤ k * n'`.
* `PaperLib.InformationTheory.Coding.erdosRenyiDigraph_induced_minRank_prob_le`: with probability
  at least `1 - 1 / n ^ 12` over `H ~ G(n, q)` (`1 / n ≤ q ≤ 1`, `n ≥ 4`), every `t`-vertex induced
  subgraph `G̃` of `H` (`1 ≤ t ≤ n`) satisfies
  `digraphMinRank G̃ F > t * log (1 / q) / (160 * log n)`.

## References

* [Z. Bar-Yossef, Y. Birk, T. S. Jayram, and T. Kol, *Index Coding with Side Information*][bbjk2011]
  (2011), IEEE Trans. Inform. Theory **57**(3), 1479–1494 (preliminary version in FOCS 2006),
  doi:10.1109/TIT.2010.2103753.
* [N. Alon, I. Balla, L. Gishboliner, A. Mond, and F. Mousset, *The minrank of random
  graphs over arbitrary fields*][abgmm2020] (2020), Israel J. Math. **235**, 63–77,
  doi:10.1007/s11856-019-1948-5.

## Tags

index coding, minrank, directed graph, random digraph, principal submatrix
-/

public section

namespace PaperLib.InformationTheory.Coding

open Finset
open scoped ENNReal Matrix

/-! ### 1. Directed Graph Fitting and Minrank -/

/-- A square matrix `M : Matrix V V F` fits a directed graph `G : Digraph V` if every diagonal
entry `M i i` is nonzero and `M i j = 0` for all distinct vertices `i ≠ j` with `¬ G.Adj i j`. -/
def FitsDigraph {V F : Type*} [Zero F] (G : Digraph V) (M : Matrix V V F) : Prop :=
  (∀ i, M i i ≠ 0) ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → M i j = 0

/-- Characterization of `PaperLib.InformationTheory.Coding.FitsDigraph`. -/
theorem fitsDigraph_iff {V F : Type*} [Zero F] {G : Digraph V} {M : Matrix V V F} :
    FitsDigraph G M ↔ (∀ i, M i i ≠ 0) ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → M i j = 0 :=
  Iff.rfl

/-- On a directed graph where every vertex has a self-loop (`∀ i, G.Adj i i`), `FitsDigraph G M`
is equivalent to `∀ i, M i i ≠ 0` together with `∀ i j, ¬ G.Adj i j → M i j = 0`. -/
theorem fitsDigraph_iff_of_refl {V F : Type*} [Zero F] {G : Digraph V}
    (hrefl : ∀ i, G.Adj i i) {M : Matrix V V F} :
    FitsDigraph G M ↔ (∀ i, M i i ≠ 0) ∧ ∀ i j, ¬ G.Adj i j → M i j = 0 := by
  classical
  exact ⟨fun ⟨hd, hoff⟩ ↦ ⟨hd, fun i j hna ↦
    if hij : i = j then (hna (hij ▸ hrefl i)).elim else hoff i j hij hna⟩,
    fun ⟨hd, hall⟩ ↦ ⟨hd, fun i j _ hna ↦ hall i j hna⟩⟩

/-- The identity matrix fits every directed graph over a nontrivial zero-one type. -/
@[simp]
theorem fitsDigraph_one {V F : Type*} [DecidableEq V] [Zero F] [One F] [NeZero (1 : F)]
    (G : Digraph V) : FitsDigraph G (1 : Matrix V V F) :=
  ⟨fun i ↦ by simp [NeZero.ne (1 : F)], fun i j hij _ ↦ Matrix.one_apply_ne hij⟩

/-- Restricting a matrix fitting `G` along an injective vertex embedding `f : W ↪ V` yields a
matrix fitting the induced directed subgraph on `W`. -/
theorem FitsDigraph.submatrix {V W F : Type*} [Zero F] {G : Digraph V} {M : Matrix V V F}
    (hM : FitsDigraph G M) (f : W ↪ V) :
    FitsDigraph (Digraph.mk fun a b ↦ G.Adj (f a) (f b)) (M.submatrix f f) :=
  ⟨fun a ↦ hM.1 (f a), fun a b hab hna ↦ hM.2 (f a) (f b) (f.injective.ne hab) hna⟩

/-- The directed minrank of `G : Digraph V` over a field `F`: the smallest rank of a matrix
`M : Matrix V V F` fitting `G`. -/
noncomputable def digraphMinRank {V : Type*} (G : Digraph V) (F : Type*)
    [Fintype V] [Field F] : ℕ :=
  sInf {k : ℕ | ∃ M : Matrix V V F, FitsDigraph G M ∧ M.rank = k}

/-- Every matrix `M` fitting `G` satisfies `digraphMinRank G F ≤ M.rank`. -/
theorem digraphMinRank_le {V : Type*} {G : Digraph V} {F : Type*} [Fintype V] [Field F]
    {M : Matrix V V F} (hM : FitsDigraph G M) :
    digraphMinRank G F ≤ M.rank :=
  Nat.sInf_le ⟨M, hM, rfl⟩

/-- There exists a matrix `M : Matrix V V F` fitting `G` of rank equal to `digraphMinRank G F`. -/
theorem exists_fitsDigraph_rank_eq {V : Type*} (G : Digraph V) (F : Type*)
    [Fintype V] [Field F] :
    ∃ M : Matrix V V F, FitsDigraph G M ∧ M.rank = digraphMinRank G F := by
  classical
  have hne : {k : ℕ | ∃ M : Matrix V V F, FitsDigraph G M ∧ M.rank = k}.Nonempty :=
    ⟨(1 : Matrix V V F).rank, 1, fitsDigraph_one G, rfl⟩
  exact Nat.sInf_mem hne

/-- `k ≤ digraphMinRank G F` if and only if every matrix fitting `G` has rank at least `k`. -/
theorem le_digraphMinRank_iff {V : Type*} {G : Digraph V} {F : Type*} [Fintype V] [Field F]
    {k : ℕ} :
    k ≤ digraphMinRank G F ↔ ∀ M : Matrix V V F, FitsDigraph G M → k ≤ M.rank := by
  refine ⟨fun hk M hM ↦ hk.trans (digraphMinRank_le hM), fun h ↦ ?_⟩
  obtain ⟨M, hM, hrank⟩ := exists_fitsDigraph_rank_eq G F
  rw [← hrank]
  exact h M hM

/-- The directed minrank of `G` is at most `|V|`. -/
theorem digraphMinRank_le_card {V : Type*} (G : Digraph V) (F : Type*) [Fintype V] [Field F] :
    digraphMinRank G F ≤ Fintype.card V := by
  classical
  calc digraphMinRank G F
      ≤ (1 : Matrix V V F).rank := digraphMinRank_le (fitsDigraph_one G)
    _ ≤ Fintype.card V := Matrix.rank_le_card_width _

/-- On any nonempty vertex set, `1 ≤ digraphMinRank G F`. -/
theorem one_le_digraphMinRank {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    (F : Type*) [Field F] :
    1 ≤ digraphMinRank G F := by
  rw [le_digraphMinRank_iff]
  intro M hM
  by_contra hlt
  have hr0 : M.rank = 0 := by omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hM0 : M = 0 := by
    classical
    ext i j
    have hrange : LinearMap.range M.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    have hmem : M.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule F (V → F)) :=
      hrange ▸ ⟨Pi.single j 1, rfl⟩
    have hcol : M.mulVecLin (Pi.single j 1) = 0 := (Submodule.mem_bot F).mp hmem
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using congrFun hcol i
  exact hM.1 v₀ (by simp [hM0])

/-- Induced subgraphs do not increase `digraphMinRank`. -/
theorem digraphMinRank_induce_le {V W : Type*} [Fintype V] [Fintype W] (G : Digraph V)
    (F : Type*) [Field F] (f : W ↪ V) :
    digraphMinRank (Digraph.mk fun a b ↦ G.Adj (f a) (f b)) F ≤ digraphMinRank G F := by
  obtain ⟨M, hM, hrank⟩ := exists_fitsDigraph_rank_eq G F
  rw [← hrank]
  exact (digraphMinRank_le (hM.submatrix f)).trans (Matrix.rank_submatrix_le M f f)

/-! ### 2. Principal Submatrix Extraction -/

private lemma monotone_telescope_nat {m : ℕ} (hm : 1 ≤ m) (g : Fin m → ℕ) (hg : Monotone g)
    (t : Fin m) :
    g t = g ⟨0, hm⟩ + ∑ r ∈ Finset.Ico 1 m,
      if hr : r < m then (if r ≤ t.1 then g ⟨r, hr⟩ - g ⟨r - 1, by omega⟩ else 0) else 0 := by
  rcases t with ⟨tval, ht_lt⟩
  induction tval with
  | zero =>
    suffices h0 : (∑ r ∈ Finset.Ico 1 m,
        if hr : r < m then
          (if r ≤ (⟨0, ht_lt⟩ : Fin m).1 then g ⟨r, hr⟩ - g ⟨r - 1, by omega⟩ else 0)
        else 0) = 0 by
      rw [h0, add_zero]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hnot : ¬ r ≤ (⟨0, ht_lt⟩ : Fin m).1 := by dsimp; omega
    split_ifs <;> omega
  | succ tval ih =>
    have ht_lt' : tval < m := Nat.lt_of_succ_lt ht_lt
    have hprev := ih ht_lt'
    have hdiff : ∀ r ∈ Finset.Ico 1 m,
        (if hr : r < m then
          (if r ≤ tval + 1 then g ⟨r, hr⟩ - g ⟨r - 1, by omega⟩ else 0) else 0) =
        (if hr : r < m then (if r ≤ tval then g ⟨r, hr⟩ - g ⟨r - 1, by omega⟩ else 0) else 0) +
        (if r = tval + 1 then g ⟨tval + 1, ht_lt⟩ - g ⟨tval, ht_lt'⟩ else 0) := by
      intro r hr
      have hr_lt : r < m := (Finset.mem_Ico.mp hr).2
      simp only [hr_lt, ↓reduceDIte]
      by_cases h1 : r ≤ tval
      · have h2 : r ≤ tval + 1 := by omega
        have h3 : r ≠ tval + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : r = tval + 1
        · subst h2
          simp [h1]
        · have h3 : ¬ r ≤ tval + 1 := by omega
          simp [h1, h2, h3]
    dsimp only
    rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, ← add_assoc, ← hprev]
    have hsingle : (∑ r ∈ Finset.Ico 1 m,
        if r = tval + 1 then g ⟨tval + 1, ht_lt⟩ - g ⟨tval, ht_lt'⟩ else 0) =
        g ⟨tval + 1, ht_lt⟩ - g ⟨tval, ht_lt'⟩ := by
      rw [Finset.sum_eq_single (tval + 1)]
      · simp
      · intro r _ hr; simp [hr]
      · intro hnot
        exact (hnot (Finset.mem_Ico.mpr ⟨by omega, ht_lt⟩)).elim
    rw [hsingle]
    have hle : g ⟨tval, ht_lt'⟩ ≤ g ⟨tval + 1, ht_lt⟩ :=
      hg (Fin.le_def.mpr (Nat.le_succ tval))
    omega

private lemma exists_light_row_basis {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin m) F)
    (hmin : ∀ J : Finset (Fin m), J.Nonempty →
      A.rank * J.card ≤ (A.submatrix (fun i : J ↦ i.1) (fun j : J ↦ j.1)).rank * m) :
    ∃ I : Finset (Fin m),
      I.card = A.rank ∧
      LinearIndependent F (fun i : I ↦ A i.1) ∧
      (∑ i ∈ I, {j : Fin m | A i j ≠ 0}.ncard) * m ≤ A.rank * (matrixSupport A).ncard := by
  classical
  set k := A.rank
  let w : Fin m → ℕ := fun i ↦ {j : Fin m | A i j ≠ 0}.ncard
  have hw_sum : (∑ i : Fin m, w i) = (matrixSupport A).ncard := by
    have h1 : ∀ i : Fin m, w i = (Finset.univ.filter fun j : Fin m ↦ A i j ≠ 0).card := fun i ↦ by
      rw [← Set.ncard_coe_finset]
      exact congrArg Set.ncard (by ext j; simp)
    simp_rw [h1]
    have hs : (matrixSupport A).ncard =
        (Finset.univ.filter fun p : Fin m × Fin m ↦ A p.1 p.2 ≠ 0).card := by
      rw [← Set.ncard_coe_finset]
      exact congrArg Set.ncard (by ext p; simp)
    rw [hs, ← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.card_filter _ _
  let σ : Equiv.Perm (Fin m) := Tuple.sort w
  have hσ_mono : Monotone (w ∘ σ) := Tuple.monotone_sort w
  let V : ℕ → Submodule F (Fin m → F) := fun r ↦
    Submodule.span F ((fun t : Fin m ↦ A (σ t)) '' {t : Fin m | t.1 < r})
  let I_idx : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦ A (σ t) ∉ V t.1
  have hV_inv : ∀ r ≤ m,
      Submodule.span F ((fun t : Fin m ↦ A (σ t)) '' {t : Fin m | t ∈ I_idx ∧ t.1 < r}) = V r ∧
      (I_idx.filter fun t : Fin m ↦ t.1 < r).card = Module.finrank F (V r) := by
    intro r hr
    induction r with
    | zero =>
      have hV0 : V 0 = ⊥ := by
        dsimp only [V]
        have hempty : {t : Fin m | t.1 < 0} = ∅ := by ext t; simp
        rw [hempty, Set.image_empty, Submodule.span_empty]
      have hI0 : {t : Fin m | t ∈ I_idx ∧ t.1 < 0} = ∅ := by ext t; simp
      have hF0 : (I_idx.filter fun t : Fin m ↦ t.1 < 0) = ∅ := by ext t; simp
      rw [hV0, hI0, hF0, Set.image_empty, Submodule.span_empty, Finset.card_empty, finrank_bot]
      exact ⟨rfl, rfl⟩
    | succ r ih =>
      have hr_lt : r < m := Nat.lt_of_succ_le hr
      obtain ⟨hspan_r, hcard_r⟩ := ih hr_lt.le
      let t_r : Fin m := ⟨r, hr_lt⟩
      have hset_V : {t : Fin m | t.1 < r + 1} = insert t_r {t : Fin m | t.1 < r} := by
        ext ⟨t, ht⟩
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff, t_r]
        omega
      have hVr1 : V (r + 1) = (F ∙ A (σ t_r)) ⊔ V r := by
        dsimp only [V]
        rw [hset_V, Set.image_insert_eq, Submodule.span_insert]
      by_cases hmem : A (σ t_r) ∈ V r
      · have ht_not : t_r ∉ I_idx := by simp [I_idx, t_r, hmem]
        have hVr_eq : V (r + 1) = V r := by
          rw [hVr1, sup_eq_right, Submodule.span_singleton_le_iff_mem]
          exact hmem
        have hset_I : {t : Fin m | t ∈ I_idx ∧ t.1 < r + 1} =
            {t : Fin m | t ∈ I_idx ∧ t.1 < r} := by
          ext t
          simp only [Set.mem_ofPred_eq]
          refine ⟨fun ⟨hI, hlt⟩ ↦ ⟨hI, ?_⟩, fun ⟨hI, hlt⟩ ↦ ⟨hI, by omega⟩⟩
          have hne : t ≠ t_r := fun hEq ↦ ht_not (hEq ▸ hI)
          have hne_val : t.1 ≠ r := fun hEq ↦ hne (Fin.ext hEq)
          omega
        have hfin_I : (I_idx.filter fun t : Fin m ↦ t.1 < r + 1) =
            (I_idx.filter fun t : Fin m ↦ t.1 < r) := by
          ext t
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨hI, hlt⟩ ↦ ⟨hI, ?_⟩, fun ⟨hI, hlt⟩ ↦ ⟨hI, by omega⟩⟩
          have hne : t ≠ t_r := fun hEq ↦ ht_not (hEq ▸ hI)
          have hne_val : t.1 ≠ r := fun hEq ↦ hne (Fin.ext hEq)
          omega
        rw [hset_I, hfin_I, hVr_eq]
        exact ⟨hspan_r, hcard_r⟩
      · have ht_in : t_r ∈ I_idx := by simp [I_idx, t_r, hmem]
        have hset_I : {t : Fin m | t ∈ I_idx ∧ t.1 < r + 1} =
            insert t_r {t : Fin m | t ∈ I_idx ∧ t.1 < r} := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
          refine ⟨fun ⟨hI, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
          · by_cases heq : t.1 = r
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr ⟨hI, by omega⟩
          · rcases h with rfl | ⟨hI, hlt⟩
            · exact ⟨ht_in, Nat.lt_succ_self r⟩
            · exact ⟨hI, by omega⟩
        have hfin_I : (I_idx.filter fun t : Fin m ↦ t.1 < r + 1) =
            insert t_r (I_idx.filter fun t : Fin m ↦ t.1 < r) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_insert]
          refine ⟨fun ⟨hI, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
          · by_cases heq : t.1 = r
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr ⟨hI, by omega⟩
          · rcases h with rfl | ⟨hI, hlt⟩
            · exact ⟨ht_in, Nat.lt_succ_self r⟩
            · exact ⟨hI, by omega⟩
        have hnot_fin : t_r ∉ (I_idx.filter fun t : Fin m ↦ t.1 < r) := by
          simp [t_r]
        have hspan_next : Submodule.span F
            ((fun t : Fin m ↦ A (σ t)) '' {t : Fin m | t ∈ I_idx ∧ t.1 < r + 1}) = V (r + 1) := by
          rw [hset_I, Set.image_insert_eq, Submodule.span_insert, hspan_r, ← hVr1]
        have hdim_next : Module.finrank F (V (r + 1)) = Module.finrank F (V r) + 1 := by
          rw [hVr1]
          have hdisj : Disjoint (F ∙ A (σ t_r)) (V r) := by
            rw [Submodule.disjoint_def]
            intro x hx1 hx2
            rw [Submodule.mem_span_singleton] at hx1
            obtain ⟨c, rfl⟩ := hx1
            by_cases hc : c = 0
            · simp [hc]
            · have h1 : c⁻¹ • (c • A (σ t_r)) ∈ V r := (V r).smul_mem c⁻¹ hx2
              rw [inv_smul_smul₀ hc] at h1
              exact (hmem h1).elim
          have hadd := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ A (σ t_r)) (V r)
          have hinf : (F ∙ A (σ t_r)) ⊓ V r = ⊥ := hdisj.eq_bot
          have hne0 : A (σ t_r) ≠ 0 := fun h0 ↦ hmem (h0 ▸ (V r).zero_mem)
          rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne0] at hadd
          omega
        rw [hfin_I, Finset.card_insert_of_notMem hnot_fin, hcard_r, hdim_next]
        exact ⟨hspan_next, rfl⟩
  have hVm_eq : V m = Submodule.span F (Set.range A) := by
    dsimp only [V]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨t, _, hx⟩ ↦ ⟨σ t, hx⟩, fun ⟨i, hx⟩ ↦ ⟨σ.symm i, (σ.symm i).2, by simpa using hx⟩⟩
  have hVm_dim : Module.finrank F (V m) = k := by
    have hcol : Set.range (Aᵀ).col = Set.range A := rfl
    rw [hVm_eq, ← hcol, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose]
  obtain ⟨hspan_m, hcard_m⟩ := hV_inv m le_rfl
  have hI_idx_filter_m : (I_idx.filter fun t : Fin m ↦ t.1 < m) = I_idx :=
    Finset.filter_true_of_mem fun t _ ↦ t.2
  rw [hI_idx_filter_m, hVm_dim] at hcard_m
  let I : Finset (Fin m) := I_idx.image σ
  have hI_card : I.card = k := by
    rw [Finset.card_image_of_injective _ σ.injective, hcard_m]
  have hI_span : Submodule.span F (Set.range fun i : I ↦ A i.1) = V m := by
    rw [← hspan_m]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨t, ⟨ht, t.2⟩, rfl⟩
    · rintro ⟨t, ⟨ht, _⟩, rfl⟩
      exact ⟨⟨σ t, Finset.mem_image_of_mem σ ht⟩, rfl⟩
  have hI_li : LinearIndependent F (fun i : I ↦ A i.1) := by
    let f_sub : I → V m := fun i ↦
      ⟨A i.1, hI_span ▸ Submodule.subset_span ⟨i, rfl⟩⟩
    have hf_span : Submodule.span F (Set.range f_sub) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro ⟨v, hv⟩
      rw [← hI_span, Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨c, Subtype.ext ?_⟩
      simp [f_sub]
    have hcard_eq : Fintype.card I = Module.finrank F (V m) := by
      rw [Fintype.card_coe, hI_card, hVm_dim]
    have hli_sub : LinearIndependent F f_sub :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hf_span.ge hcard_eq
    exact hli_sub.map' (V m).subtype (Submodule.ker_subtype (V m))
  have hlt_card : ∀ r' : ℕ, r' ≤ m →
      (Finset.univ.filter fun t : Fin m ↦ t.1 < r').card = r' := by
    intro r' hr'
    let emb : Fin r' ↪ Fin m :=
      ⟨fun x ↦ ⟨x.1, x.2.trans_le hr'⟩,
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have heq : (Finset.univ.filter fun t : Fin m ↦ t.1 < r') = Finset.univ.map emb := by
      ext ⟨t, ht⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb, Fin.ext_iff]
      exact ⟨fun h ↦ ⟨⟨t, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hprefix_ge : ∀ r, 1 ≤ r → r ≤ m →
      k * r ≤ (I_idx.filter fun t : Fin m ↦ t.1 < r).card * m := by
    intro r hr1 hr_le
    rw [(hV_inv r hr_le).2]
    let Jr_idx : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦ t.1 < r
    let Jr : Finset (Fin m) := Jr_idx.image σ
    have hJr_card : Jr.card = r := by
      rw [Finset.card_image_of_injective _ σ.injective]
      exact hlt_card r hr_le
    have hJr_ne : Jr.Nonempty := Finset.card_pos.mp (by omega)
    have hmin_Jr := hmin Jr hJr_ne
    rw [hJr_card] at hmin_Jr
    suffices hrank_le : (A.submatrix (fun i : Jr ↦ i.1) (fun j : Jr ↦ j.1)).rank ≤
        Module.finrank F (V r) by
      exact hmin_Jr.trans (Nat.mul_le_mul_right m hrank_le)
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    let proj : (Fin m → F) →ₗ[F] (Jr → F) :=
      { toFun := fun x j ↦ x j.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hsub_map : Submodule.span F (Set.range ((A.submatrix (fun i : Jr ↦ i.1)
        (fun j : Jr ↦ j.1))ᵀ).col) ≤ LinearMap.range (proj.comp (V r).subtype) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨t, ht, ht_eq⟩ := Finset.mem_image.mp i.2
      have ht_lt : t.1 < r := (Finset.mem_filter.mp ht).2
      refine ⟨⟨A (σ t), Submodule.subset_span ⟨t, ht_lt, rfl⟩⟩, ?_⟩
      ext j
      change A (σ t) j.1 = A i.1 j.1
      rw [ht_eq]
    exact (Submodule.finrank_mono hsub_map).trans
      (LinearMap.finrank_range_le (proj.comp (V r).subtype))
  refine ⟨I, hI_card, hI_li, ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h), ← hw_sum]
  let g : Fin m → ℕ := w ∘ σ
  have hsum_all : (∑ i : Fin m, w i) =
      m * g ⟨0, hm⟩ + ∑ r ∈ Finset.Ico 1 m,
        if hr : r < m then (m - r) * (g ⟨r, hr⟩ - g ⟨r - 1, by omega⟩) else 0 := by
    rw [← Equiv.sum_comp σ]
    change (∑ t : Fin m, g t) = _
    conv_lhs =>
      arg 2; ext t
      rw [monotone_telescope_nat hm g hσ_mono t]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < m := (Finset.mem_Ico.mp hr).2
    have hcard_ge : (Finset.univ.filter fun t : Fin m ↦ r ≤ t.1).card = m - r := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (fun t : Fin m ↦ t.1 < r)
      have hcompl : (Finset.univ.filter fun t : Fin m ↦ ¬ t.1 < r) =
          (Finset.univ.filter fun t : Fin m ↦ r ≤ t.1) := by
        ext t; simp
      rw [hlt_card r hr_lt.le, hcompl, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    simp only [hr_lt, ↓reduceDIte, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero,
      add_zero, hcard_ge]
  have hsum_I : (∑ t ∈ I_idx, w (σ t)) =
      k * g ⟨0, hm⟩ + ∑ r ∈ Finset.Ico 1 m,
        if hr : r < m then
          (I_idx.filter fun t : Fin m ↦ r ≤ t.1).card * (g ⟨r, hr⟩ - g ⟨r - 1, by omega⟩)
        else 0 := by
    change (∑ t ∈ I_idx, g t) = _
    conv_lhs =>
      arg 2; ext t
      rw [monotone_telescope_nat hm g hσ_mono t]
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard_m, smul_eq_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < m := (Finset.mem_Ico.mp hr).2
    simp only [hr_lt, ↓reduceDIte, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero,
      add_zero]
  rw [hsum_I, hsum_all, add_mul, mul_add]
  refine Nat.add_le_add (by ring_nf; exact le_rfl) ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  obtain ⟨hr1, hr_lt⟩ := Finset.mem_Ico.mp hr
  simp only [hr_lt, ↓reduceDIte]
  have hpart_I := Finset.card_filter_add_card_filter_not (s := I_idx)
    (fun t : Fin m ↦ t.1 < r)
  have hcompl_I : (I_idx.filter fun t : Fin m ↦ ¬ t.1 < r) =
      (I_idx.filter fun t : Fin m ↦ r ≤ t.1) := by ext t; simp
  rw [hcompl_I, hcard_m] at hpart_I
  have hpre := hprefix_ge r hr1 hr_lt.le
  have htail_le : (I_idx.filter fun t : Fin m ↦ r ≤ t.1).card * m ≤ k * (m - r) := by
    have h1 : k * r ≤ k * m := Nat.mul_le_mul_left k hr_lt.le
    zify [hr_lt.le] at hpart_I hpre ⊢
    nlinarith
  calc (I_idx.filter fun t : Fin m ↦ r ≤ t.1).card * (g ⟨r, hr_lt⟩ - g ⟨r - 1, by omega⟩) * m
      = ((I_idx.filter fun t : Fin m ↦ r ≤ t.1).card * m) *
          (g ⟨r, hr_lt⟩ - g ⟨r - 1, by omega⟩) := by ring
    _ ≤ (k * (m - r)) * (g ⟨r, hr_lt⟩ - g ⟨r - 1, by omega⟩) :=
        Nat.mul_le_mul_right _ htail_le
    _ = k * ((m - r) * (g ⟨r, hr_lt⟩ - g ⟨r - 1, by omega⟩)) := by ring

/-- **Principal Submatrix Lemma** (Alon–Balla–Gishboliner–Mond–Mousset 2020, Lemma 2.2):
every `n × n` matrix `M` over a field `F` (`n ≥ 1`) of rank `k` contains an `(n', k', s')`-principal
submatrix `M.submatrix e e` (`1 ≤ n' ≤ n`) satisfying `k' * n ≤ k * n'`. -/
theorem exists_nks_principal_submatrix {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) F) :
    ∃ (n' k' s' : ℕ) (e : Fin n' ↪ Fin n),
      1 ≤ n' ∧ n' ≤ n ∧ k' * n ≤ M.rank * n' ∧
      IsNKSMatrix n' k' s' (M.submatrix e e) := by
  classical
  let subs : Finset (Finset (Fin n)) := Finset.univ.powerset.filter Finset.Nonempty
  have hsubs_ne : subs.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩⟩⟩
  let ratio : Finset (Fin n) → ℝ := fun U ↦
    ((M.submatrix (fun i : U ↦ i.1) (fun j : U ↦ j.1)).rank : ℝ) / (U.card : ℝ)
  obtain ⟨U₀, hU₀_mem, hU₀_min⟩ := subs.exists_min_image ratio hsubs_ne
  have hU₀_ne : U₀.Nonempty := (Finset.mem_filter.mp hU₀_mem).2
  set n' := U₀.card
  have hn'1 : 1 ≤ n' := Finset.card_pos.mpr hU₀_ne
  have hn'_le : n' ≤ n := U₀.card_le_univ.trans_eq (Fintype.card_fin n)
  let e₀ : Fin n' ≃ U₀ := (U₀.orderIsoOfFin rfl).toEquiv
  let e : Fin n' ↪ Fin n :=
    ⟨fun i ↦ (e₀ i).1, fun i j h ↦ e₀.injective (Subtype.ext h)⟩
  let M' : Matrix (Fin n') (Fin n') F := M.submatrix e e
  set k' := M'.rank
  set s' := (matrixSupport M').ncard
  have hM'_rank_eq : M'.rank = (M.submatrix (fun i : U₀ ↦ i.1) (fun j : U₀ ↦ j.1)).rank := by
    have heq : M' = (M.submatrix (fun i : U₀ ↦ i.1) (fun j : U₀ ↦ j.1)).submatrix e₀ e₀ := by
      ext i j; rfl
    rw [heq, Matrix.rank_submatrix]
  have hk'n : k' * n ≤ M.rank * n' := by
    have huniv_mem : (Finset.univ : Finset (Fin n)) ∈ subs :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩⟩
    have hle_univ := hU₀_min Finset.univ huniv_mem
    dsimp only [ratio] at hle_univ
    rw [← hM'_rank_eq] at hle_univ
    let eU : (Finset.univ : Finset (Fin n)) ≃ Fin n :=
      ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun x ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
    have huniv_rank : (M.submatrix (fun i : (Finset.univ : Finset (Fin n)) ↦ i.1)
        (fun j : (Finset.univ : Finset (Fin n)) ↦ j.1)).rank = M.rank :=
      Matrix.rank_submatrix M eU eU
    rw [huniv_rank, Finset.card_univ, Fintype.card_fin] at hle_univ
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn'_posR : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'1
    rw [div_le_div_iff₀ hn'_posR hn_posR] at hle_univ
    exact_mod_cast hle_univ
  have hM'_min : ∀ J : Finset (Fin n'), J.Nonempty →
      k' * J.card ≤ (M'.submatrix (fun i : J ↦ i.1) (fun j : J ↦ j.1)).rank * n' := by
    intro J hJ
    let UJ : Finset (Fin n) := J.map e
    have hUJ_mem : UJ ∈ subs :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hJ.map⟩
    have hle_J := hU₀_min UJ hUJ_mem
    dsimp only [ratio] at hle_J
    rw [← hM'_rank_eq, Finset.card_map] at hle_J
    let eJ : J ≃ UJ :=
      ⟨fun i ↦ ⟨e i.1, Finset.mem_map_of_mem e i.2⟩,
        fun u ↦ ⟨(Finset.mem_map.mp u.2).choose, (Finset.mem_map.mp u.2).choose_spec.1⟩,
        fun i ↦ Subtype.ext (e.injective (Finset.mem_map.mp
          (Finset.mem_map_of_mem e i.2)).choose_spec.2),
        fun u ↦ Subtype.ext (Finset.mem_map.mp u.2).choose_spec.2⟩
    have hJ_rank : (M.submatrix (fun i : UJ ↦ i.1) (fun j : UJ ↦ j.1)).rank =
        (M'.submatrix (fun i : J ↦ i.1) (fun j : J ↦ j.1)).rank := by
      have heq : M.submatrix (fun i : UJ ↦ i.1) (fun j : UJ ↦ j.1) =
          (M'.submatrix (fun i : J ↦ i.1) (fun j : J ↦ j.1)).submatrix eJ.symm eJ.symm := by
        ext u v
        have hu : e (eJ.symm u).1 = u.1 := congrArg Subtype.val (eJ.apply_symm_apply u)
        have hv : e (eJ.symm v).1 = v.1 := congrArg Subtype.val (eJ.apply_symm_apply v)
        simp [M', hu, hv]
      rw [heq, Matrix.rank_submatrix]
    rw [hJ_rank] at hle_J
    have hJ_posR : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
    have hn'_posR : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'1
    rw [div_le_div_iff₀ hn'_posR hJ_posR] at hle_J
    exact_mod_cast hle_J
  have hM'T_min : ∀ J : Finset (Fin n'), J.Nonempty →
      M'ᵀ.rank * J.card ≤ (M'ᵀ.submatrix (fun i : J ↦ i.1) (fun j : J ↦ j.1)).rank * n' := by
    intro J hJ
    rw [Matrix.rank_transpose]
    have htr : M'ᵀ.submatrix (fun i : J ↦ i.1) (fun j : J ↦ j.1) =
        (M'.submatrix (fun i : J ↦ i.1) (fun j : J ↦ j.1))ᵀ := by ext i j; rfl
    rw [htr, Matrix.rank_transpose]
    exact hM'_min J hJ
  obtain ⟨I_row, hI_card, hI_li, hI_wt⟩ := exists_light_row_basis hn'1 M' hM'_min
  obtain ⟨J_col, hJ_card, hJ_li, hJ_wt⟩ := exists_light_row_basis hn'1 M'ᵀ hM'T_min
  rw [Matrix.rank_transpose] at hJ_card hJ_wt
  rw [ncard_matrixSupport_transpose] at hJ_wt
  refine ⟨n', k', s', e, hn'1, hn'_le, hk'n, rfl, rfl, I_row, J_col, hI_card, hJ_card,
    hI_li, hJ_li, ?_⟩
  rw [Nat.le_div_iff_mul_le hn'1]
  have hcol_eq : (∑ j ∈ J_col, {i : Fin n' | M' i j ≠ 0}.ncard) =
      (∑ j ∈ J_col, {i : Fin n' | M'ᵀ j i ≠ 0}.ncard) := rfl
  dsimp only [k', s', M'] at hI_wt hJ_wt hcol_eq ⊢
  rw [add_mul, hcol_eq]
  nlinarith [hI_wt, hJ_wt]

/-! ### 3. Erdős–Rényi Random Digraph Induced-Subgraph Minrank Lower Bound -/

/-- The Erdős–Rényi random directed graph distribution `G(n, q)` on `Digraph (Fin n)`, in which
each ordered pair `(i, j) ∈ Fin n × Fin n` is included as a directed edge independently with
probability `q ∈ [0, 1]`. -/
@[expose]
noncomputable def erdosRenyiDigraphPMF (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    PMF (Digraph (Fin n)) :=
  (PMF.ofFintype
    (fun f : Fin n × Fin n → Bool ↦
      ∏ p : Fin n × Fin n,
        if f p then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
      rw [← Fintype.prod_sum (fun (_ : Fin n × Fin n) (b : Bool) ↦
        if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q))]
      refine Finset.prod_eq_one fun _ _ ↦ ?_
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
      rw [← ENNReal.ofReal_add hq0 (by linarith)]
      simp)).map (fun f ↦ Digraph.mk fun i j ↦ f (i, j) = true)

/-- Pointwise probability mass of `erdosRenyiDigraphPMF n q hq0 hq1` on any directed graph
`H : Digraph (Fin n)`. -/
theorem erdosRenyiDigraphPMF_apply {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (H : Digraph (Fin n)) [DecidableRel H.Adj] :
    erdosRenyiDigraphPMF n q hq0 hq1 H =
      ∏ p : Fin n × Fin n,
        if H.Adj p.1 p.2 then ENNReal.ofReal q else ENNReal.ofReal (1 - q) := by
  dsimp only [erdosRenyiDigraphPMF]
  rw [PMF.map_apply, tsum_fintype]
  let f_H : Fin n × Fin n → Bool := fun p ↦ decide (H.Adj p.1 p.2)
  rw [Finset.sum_eq_single f_H]
  · have hH : H = Digraph.mk (fun i j ↦ f_H (i, j) = true) := by
      cases H with | mk adj =>
      congr 1; funext i j; simp [f_H]
    rw [(@ite_eq_left_iff ℝ≥0∞ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (hn hH).elim,
      PMF.ofFintype_apply]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases hp : H.Adj p.1 p.2 <;> simp [f_H, hp]
  · intro f _ hf
    have hne : H ≠ Digraph.mk (fun i j ↦ f (i, j) = true) := by
      intro hEq
      apply hf
      funext ⟨i, j⟩
      have hadj : H.Adj i j ↔ f (i, j) = true := by
        conv_lhs => rw [hEq]
      by_cases h : H.Adj i j
      · simp [f_H, h, hadj.mp h]
      · have hf_false : f (i, j) = false := Bool.eq_false_iff.mpr (mt hadj.mpr h)
        simp [f_H, h, hf_false]
    exact (@ite_eq_right_iff ℝ≥0∞ _ (Classical.propDecidable _) _ _).mpr fun hp ↦ (hne hp).elim
  · intro hmem; exact (hmem (Finset.mem_univ f_H)).elim

private lemma pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ := by
  simpa only [PMF.toOuterMeasure_apply] using p.tsum_coe_indicator_ne_top s

private lemma pmf_toOuterMeasure_biUnion_toReal_le {α ι : Type*} (μ : PMF α) (s : Finset ι)
    (A : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, A i)).toReal ≤
      ∑ i ∈ s, (μ.toOuterMeasure (A i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hunion : μ.toOuterMeasure (A a ∪ ⋃ i ∈ s, A i) ≤
        μ.toOuterMeasure (A a) + μ.toOuterMeasure (⋃ i ∈ s, A i) :=
      MeasureTheory.measure_union_le (A a) (⋃ i ∈ s, A i)
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨pmf_toOuterMeasure_ne_top _ _, pmf_toOuterMeasure_ne_top _ _⟩)
      hunion
    rw [ENNReal.toReal_add (pmf_toOuterMeasure_ne_top _ _) (pmf_toOuterMeasure_ne_top _ _)] at htr
    exact htr.trans (add_le_add_right ih _)

private lemma finset_card_le_ncard_of_injective {α β : Type*} (S : Finset α) (T : Set β)
    (hT : T.Finite) (f : α → β) (hf : Function.Injective f) (hsub : f '' (↑S : Set α) ⊆ T) :
    S.card ≤ T.ncard := by
  rw [← Set.ncard_coe_finset S, ← Set.ncard_image_of_injective (↑S : Set α) hf]
  exact Set.ncard_le_ncard hsub hT

private lemma erdosRenyiDigraph_consistent_prob_eq {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (E_req : Finset (Fin n × Fin n)) :
    ((erdosRenyiDigraphPMF n q hq0 hq1).toOuterMeasure
      {H : Digraph (Fin n) | ∀ p ∈ E_req, H.Adj p.1 p.2}).toReal = q ^ E_req.card := by
  classical
  let μB : PMF (Fin n × Fin n → Bool) :=
    PMF.ofFintype
      (fun f : Fin n × Fin n → Bool ↦
        ∏ p : Fin n × Fin n,
          if f p then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
        rw [← Fintype.prod_sum (fun (_ : Fin n × Fin n) (b : Bool) ↦
          if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q))]
        refine Finset.prod_eq_one fun _ _ ↦ ?_
        simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
        rw [← ENNReal.ofReal_add hq0 (by linarith)]
        simp)
  let EvB : Set (Fin n × Fin n → Bool) := {f | ∀ p ∈ E_req, f p = true}
  have herd : erdosRenyiDigraphPMF n q hq0 hq1 =
      μB.map (fun f ↦ Digraph.mk fun i j ↦ f (i, j) = true) := rfl
  rw [herd, PMF.toOuterMeasure_map_apply]
  have hpre : ((fun f : Fin n × Fin n → Bool ↦ Digraph.mk fun i j ↦ f (i, j) = true) ⁻¹'
      {H : Digraph (Fin n) | ∀ p ∈ E_req, H.Adj p.1 p.2}) = EvB := rfl
  rw [hpre, PMF.toOuterMeasure_apply_fintype]
  have hsum_real : (∑ f : Fin n × Fin n → Bool, (EvB.indicator μB f)).toReal =
      ∑ f : Fin n × Fin n → Bool,
        (if ∀ p ∈ E_req, f p = true then (1 : ℝ) else 0) *
          ∏ p : Fin n × Fin n, if f p then q else (1 - q) := by
    rw [ENNReal.toReal_sum (fun f _ ↦ by
      by_cases hf : f ∈ EvB
      · rw [Set.indicator_of_mem hf]; exact PMF.apply_ne_top _ _
      · rw [Set.indicator_of_notMem hf]; exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have happly : (μB f).toReal = ∏ p : Fin n × Fin n, if f p then q else (1 - q) := by
      simp only [μB, PMF.ofFintype_apply]
      rw [ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      by_cases h : f p
      · simp [h, ENNReal.toReal_ofReal hq0]
      · simp [h, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - q)]
    by_cases hcond : ∀ p ∈ E_req, f p = true
    · have hmem : f ∈ EvB := hcond
      rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim, one_mul, happly]
    · have hnot : f ∉ EvB := hcond
      rw [Set.indicator_of_notMem hnot, ite_eq_right_iff.mpr fun hp ↦ (hcond hp).elim,
        ENNReal.toReal_zero, zero_mul]
  rw [hsum_real]
  let E_compl : Finset (Fin n × Fin n) := E_reqᶜ
  let eSplit : (Fin n × Fin n) ≃ (↑E_req ⊕ ↑E_compl) :=
    { toFun := fun p ↦
        if hp : p ∈ E_req then Sum.inl ⟨p, hp⟩
        else Sum.inr ⟨p, Finset.mem_compl.mpr hp⟩
      invFun := fun
        | Sum.inl p => p.1
        | Sum.inr p => p.1
      left_inv := fun p ↦ by by_cases hp : p ∈ E_req <;> simp [hp]
      right_inv := fun
        | Sum.inl ⟨p, hp⟩ => by simp [hp]
        | Sum.inr ⟨p, hp⟩ => by simp [Finset.mem_compl.mp hp] }
  let eFn : (Fin n × Fin n → Bool) ≃ ((E_req → Bool) × (E_compl → Bool)) :=
    (Equiv.arrowCongr eSplit (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [← Equiv.sum_comp eFn.symm, Fintype.sum_prod_type]
  have hterm : ∀ (f1 : E_req → Bool) (f2 : E_compl → Bool),
      (if ∀ p ∈ E_req, eFn.symm (f1, f2) p = true then (1 : ℝ) else 0) *
        (∏ p : Fin n × Fin n, if eFn.symm (f1, f2) p then q else (1 - q)) =
      ((if ∀ p : E_req, f1 p = true then (1 : ℝ) else 0) *
        ∏ p : E_req, if f1 p then q else (1 - q)) *
      (∏ p : E_compl, if f2 p then q else (1 - q)) := by
    intro f1 f2
    have hev1 : ∀ p : E_req, eFn.symm (f1, f2) p.1 = f1 p := fun p ↦ by
      change ((Equiv.sumArrowEquivProdArrow _ _ _).symm (f1, f2)) (eSplit p.1) = f1 p
      have hs : eSplit p.1 = Sum.inl p := by simp [eSplit, p.2]
      rw [hs]; rfl
    have hev2 : ∀ p : E_compl, eFn.symm (f1, f2) p.1 = f2 p := fun p ↦ by
      change ((Equiv.sumArrowEquivProdArrow _ _ _).symm (f1, f2)) (eSplit p.1) = f2 p
      have hp_not : p.1 ∉ E_req := Finset.mem_compl.mp p.2
      have hs : eSplit p.1 = Sum.inr p := by simp [eSplit, hp_not]
      rw [hs]; rfl
    have hprod_eq : (∏ p : Fin n × Fin n, if eFn.symm (f1, f2) p then q else (1 - q)) =
        (∏ p : E_req, if f1 p then q else (1 - q)) *
        (∏ p : E_compl, if f2 p then q else (1 - q)) := by
      rw [← Equiv.prod_comp eSplit.symm, Fintype.prod_sum_type]
      congr 1
      · exact Finset.prod_congr rfl fun p _ ↦ by
          rw [show eSplit.symm (Sum.inl p) = p.1 from rfl, hev1 p]
      · exact Finset.prod_congr rfl fun p _ ↦ by
          rw [show eSplit.symm (Sum.inr p) = p.1 from rfl, hev2 p]
    have hcond_eq : (∀ p ∈ E_req, eFn.symm (f1, f2) p = true) ↔ ∀ p : E_req, f1 p = true :=
      ⟨fun h p ↦ (hev1 p) ▸ h p.1 p.2, fun h p hp ↦ (hev1 ⟨p, hp⟩).trans (h ⟨p, hp⟩)⟩
    rw [hprod_eq]
    by_cases hc : ∀ p : E_req, f1 p = true
    · have hl : (if ∀ p ∈ E_req, eFn.symm (f1, f2) p = true then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun hn ↦ (hn (hcond_eq.mpr hc)).elim
      have hr : (if ∀ p : E_req, f1 p = true then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun hn ↦ (hn hc).elim
      rw [hl, hr]; ring
    · have hnc : ¬ ∀ p ∈ E_req, eFn.symm (f1, f2) p = true := fun h ↦ hc (hcond_eq.mp h)
      have hl : (if ∀ p ∈ E_req, eFn.symm (f1, f2) p = true then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hp ↦ (hnc hp).elim
      have hr : (if ∀ p : E_req, f1 p = true then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hp ↦ (hc hp).elim
      rw [hl, hr]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum2 : (∑ f2 : E_compl → Bool, ∏ p : E_compl, if f2 p then q else (1 - q)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : E_compl) (b : Bool) ↦ if b then q else (1 - q))]
    exact Finset.prod_eq_one fun _ _ ↦ by simp
  simp_rw [hsum2, mul_one]
  let f1_all : E_req → Bool := fun _ ↦ true
  rw [Finset.sum_eq_single f1_all]
  · simp [f1_all]
  · intro f1 _ hf1
    have hnot : ¬ ∀ p : E_req, f1 p = true := fun hall ↦ hf1 (funext hall)
    rw [ite_eq_right_iff.mpr fun hp ↦ (hnot hp).elim, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ f1_all)).elim

/-- **Induced-Subgraph Minrank Lower Bound for Random Digraphs**
(Alon–Balla–Gishboliner–Mond–Mousset 2020, modification of Theorem 1.2): for every field `F`,
integer `n ≥ 4`, edge probability `q ∈ [1 / n, 1]`, and vertex count `1 ≤ t ≤ n`, the probability
over `H ~ G(n, q)` that `H` contains a `t`-vertex induced subgraph `G̃` with
`digraphMinRank G̃ F ≤ t * log (1 / q) / (160 * log n)` is at most `1 / n ^ 12`. -/
theorem erdosRenyiDigraph_induced_minRank_prob_le (F : Type*) [Field F] {n t : ℕ}
    (hn : 4 ≤ n) (ht1 : 1 ≤ t) (ht_le : t ≤ n) {q : ℝ}
    (hq_lo : 1 / (n : ℝ) ≤ q) (hq1 : q ≤ 1) :
    ((erdosRenyiDigraphPMF n q (le_trans (by positivity) hq_lo) hq1).toOuterMeasure
      {H : Digraph (Fin n) | ∃ f : Fin t ↪ Fin n,
        (digraphMinRank (Digraph.mk fun a b ↦ H.Adj (f a) (f b)) F : ℝ) ≤
          (t : ℝ) * Real.log (1 / q) / (160 * Real.log (n : ℝ))}).toReal ≤
      1 / (n : ℝ) ^ 12 := by
  classical
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_pos : 0 < q := (by positivity : 0 < 1 / (n : ℝ)).trans_le hq_lo
  have hq0 : 0 ≤ q := hq_pos.le
  have hlog_n_gt1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_posR]
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [exp_one_lt_three]
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by linarith
  set B_thresh : ℝ := (t : ℝ) * Real.log (1 / q) / (160 * Real.log (n : ℝ))
  by_cases hB_lt1 : B_thresh < 1
  · have hempty : {H : Digraph (Fin n) | ∃ f : Fin t ↪ Fin n,
        (digraphMinRank (Digraph.mk fun a b ↦ H.Adj (f a) (f b)) F : ℝ) ≤ B_thresh} = ∅ := by
      ext H
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro f hle
      have _inst1 : Nonempty (Fin t) := ⟨⟨0, ht1⟩⟩
      have h1 : (1 : ℝ) ≤ (digraphMinRank (Digraph.mk fun a b ↦ H.Adj (f a) (f b)) F : ℝ) :=
        Nat.one_le_cast.mpr (one_le_digraphMinRank _ F)
      linarith
    have h0 : (erdosRenyiDigraphPMF n q hq0 hq1).toOuterMeasure ∅ = 0 := by
      simp
    rw [hempty, h0, ENNReal.toReal_zero]
    positivity
  push Not at hB_lt1
  have hq_hi : q ≤ 1 - 1 / (n : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnm1 : 0 < (n : ℝ) - 1 := by linarith
    have h1q : 1 / q < 1 + 1 / ((n : ℝ) - 1) := by
      have hsum : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
      rw [hsum] at hgt
      have h1 : 1 + 1 / ((n : ℝ) - 1) = (n : ℝ) / ((n : ℝ) - 1) := by field_simp; ring
      rw [h1, div_lt_div_iff₀ hq_pos hnm1]
      have h2 := (div_lt_iff₀ hn_posR).mp hgt
      nlinarith
    have hlog_1q : Real.log (1 / q) < 1 / ((n : ℝ) - 1) := by
      have h1 := Real.log_lt_log (by positivity) h1q
      have h2 : Real.log (1 + 1 / ((n : ℝ) - 1)) ≤ 1 / ((n : ℝ) - 1) := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
      linarith
    have htR_le : (t : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ht_le
    have hB_small : B_thresh < 1 := by
      dsimp only [B_thresh]
      rw [div_lt_one (by positivity)]
      have hmul : (t : ℝ) * Real.log (1 / q) < (n : ℝ) / ((n : ℝ) - 1) := by
        calc (t : ℝ) * Real.log (1 / q)
            ≤ (n : ℝ) * Real.log (1 / q) :=
              mul_le_mul_of_nonneg_right htR_le (Real.log_nonneg ((one_le_div hq_pos).mpr hq1))
          _ < (n : ℝ) * (1 / ((n : ℝ) - 1)) := mul_lt_mul_of_pos_left hlog_1q hn_posR
          _ = (n : ℝ) / ((n : ℝ) - 1) := mul_one_div _ _
      have h43 : (n : ℝ) / ((n : ℝ) - 1) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ hnm1 (by norm_num)]
        linarith
      linarith
    linarith
  set k : ℕ := ⌊B_thresh⌋₊
  have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hB_lt1 : ((1 : ℕ) : ℝ) ≤ B_thresh)
  have hk_le_B : (k : ℝ) ≤ B_thresh := Nat.floor_le (by linarith)
  have hk_le_t : k ≤ t := by
    by_contra hgt
    have hkt : (t : ℝ) < (k : ℝ) := by exact_mod_cast (not_le.mp hgt)
    have hB_le_t : B_thresh ≤ (t : ℝ) := by
      dsimp only [B_thresh]
      rw [div_le_iff₀ (by positivity)]
      have h1q_le_n : 1 / q ≤ (n : ℝ) := by
        rw [div_le_iff₀ hq_pos]; rw [div_le_iff₀ hn_posR] at hq_lo; linarith
      have hlog_le : Real.log (1 / q) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) h1q_le_n
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      nlinarith
    linarith
  let μ := erdosRenyiDigraphPMF n q hq0 hq1
  let ValidParams : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.Icc 1 t) ×ˢ ((Finset.Icc 1 k) ×ˢ (Finset.Icc 1 (n * n)))).filter fun ⟨n', k', s'⟩ ↦
      k' ≤ n' ∧ k' * t ≤ k * n' ∧ n' ^ 2 ≤ 4 * k' * s' ∧ n' ≤ s' ∧ s' ≤ n' * n'
  let NKSFinPats : ∀ n' k' s' : ℕ, Finset (Finset (Fin n' × Fin n')) := fun n' k' s' ↦
    Finset.univ.filter fun Zf ↦
      (∀ i : Fin n', (i, i) ∈ Zf) ∧
      Zf.card = s' ∧
      ∃ M' : Matrix (Fin n') (Fin n') F,
        IsNKSMatrix n' k' s' M' ∧ (↑Zf : Set _) = matrixSupport M'
  let reqEdges : ∀ {n' : ℕ} (U' : Finset (Fin n)) (hU' : U'.card = n')
      (Zf : Finset (Fin n' × Fin n')), Finset (Fin n × Fin n) :=
    fun {n'} U' hU' Zf ↦
      let eU : Fin n' ≃ U' := (U'.orderIsoOfFin hU').toEquiv
      (Zf.filter fun p ↦ p.1 ≠ p.2).map
        ⟨fun p ↦ ((eU p.1).1, (eU p.2).1), fun a b h ↦ Prod.ext
          (eU.injective (Subtype.ext (congrArg Prod.fst h)))
          (eU.injective (Subtype.ext (congrArg Prod.snd h)))⟩
  have hbad_cover : {H : Digraph (Fin n) | ∃ f : Fin t ↪ Fin n,
      (digraphMinRank (Digraph.mk fun a b ↦ H.Adj (f a) (f b)) F : ℝ) ≤ B_thresh} ⊆
      ⋃ param ∈ ValidParams,
        ⋃ U' ∈ (Finset.univ : Finset (Fin n)).powersetCard param.1,
          ⋃ (hU' : U'.card = param.1),
            ⋃ Zf ∈ NKSFinPats param.1 param.2.1 param.2.2,
              {H : Digraph (Fin n) | ∀ p ∈ reqEdges U' hU' Zf, H.Adj p.1 p.2} := by
    intro H ⟨f, hmr_le⟩
    have hmr_k : digraphMinRank (Digraph.mk fun a b ↦ H.Adj (f a) (f b)) F ≤ k :=
      Nat.le_floor hmr_le
    obtain ⟨M, hM_fit, hM_rk⟩ :=
      exists_fitsDigraph_rank_eq (Digraph.mk fun a b ↦ H.Adj (f a) (f b)) F
    have hMrk_le_k : M.rank ≤ k := hM_rk.trans_le hmr_k
    obtain ⟨n', k', s', e, hn'1, hn'_le_t, hk't_le, hM'_nks⟩ :=
      exists_nks_principal_submatrix ht1 M
    let M' := M.submatrix e e
    have hM'_diag : ∀ i : Fin n', M' i i ≠ 0 := fun i ↦ hM_fit.1 (e i)
    have hk'1 : 1 ≤ k' := by
      have _inst2 : Nonempty (Fin n') := ⟨⟨0, hn'1⟩⟩
      have h1 := one_le_digraphMinRank (Digraph.mk fun _ _ : Fin n' ↦ True) F
      rw [le_digraphMinRank_iff] at h1
      rw [← hM'_nks.1]
      exact h1 M' ⟨hM'_diag, fun _ _ _ hna ↦ (hna trivial).elim⟩
    have hk'_le_n' : k' ≤ n' := hM'_nks.1 ▸ Matrix.rank_le_width M'
    have hk't : k' * t ≤ k * n' := hk't_le.trans (Nat.mul_le_mul_right n' hMrk_le_k)
    have hk'_le_k : k' ≤ k := by
      by_contra hgt
      have h1 : (k + 1) * t ≤ k * n' := (Nat.mul_le_mul_right t (by omega)).trans hk't
      have h2 : k * n' ≤ k * t := Nat.mul_le_mul_left k hn'_le_t
      nlinarith
    have hs'_low : n' ^ 2 ≤ 4 * k' * s' := by
      rw [← hM'_nks.1, ← hM'_nks.2.1]
      exact low_rank_diag_nonzero_entries_ge M' hM'_diag
    let Zf : Finset (Fin n' × Fin n') := Finset.univ.filter fun p ↦ M' p.1 p.2 ≠ 0
    have hZf_eq : (↑Zf : Set (Fin n' × Fin n')) = matrixSupport M' := by
      ext p; simp [Zf]
    have hZf_card : Zf.card = s' := by
      rw [← Set.ncard_coe_finset, hZf_eq, hM'_nks.2.1]
    have hs'_ge_n' : n' ≤ s' := by
      rw [← hZf_card]
      have hdiag_sub : (Finset.univ : Finset (Fin n')).map
          ⟨fun i ↦ (i, i), fun a b h ↦ congrArg Prod.fst h⟩ ⊆ Zf := by
        intro p hp
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'_diag i⟩
      simpa using Finset.card_le_card hdiag_sub
    have hs'_le_sq : s' ≤ n' * n' := by
      rw [← hZf_card]
      exact Zf.card_le_univ.trans_eq (by simp)
    have hs'_le_nn : s' ≤ n * n :=
      hs'_le_sq.trans (Nat.mul_le_mul (hn'_le_t.trans ht_le) (hn'_le_t.trans ht_le))
    let U' : Finset (Fin n) := Finset.univ.map (e.trans f)
    have hU'_card : U'.card = n' := by simp [U']
    let eU : Fin n' ≃ U' := (U'.orderIsoOfFin hU'_card).toEquiv
    let τ : Fin n' ≃ Fin n' :=
      eU.trans (Equiv.ofBijective (fun i : Fin n' ↦ (⟨f (e i), Finset.mem_map_of_mem (e.trans f)
        (Finset.mem_univ i)⟩ : U'))
        ⟨fun a b h ↦ (e.trans f).injective (congrArg Subtype.val h), fun u ↦ by
          obtain ⟨i, -, hi⟩ := Finset.mem_map.mp u.2
          exact ⟨i, Subtype.ext hi⟩⟩).symm
    have hτ_eq : ∀ i : Fin n', (eU i).1 = f (e (τ i)) := fun i ↦ by
      let bij := Equiv.ofBijective (fun j : Fin n' ↦ (⟨f (e j), Finset.mem_map_of_mem (e.trans f)
        (Finset.mem_univ j)⟩ : U'))
        ⟨fun a b h ↦ (e.trans f).injective (congrArg Subtype.val h), fun u ↦ by
          obtain ⟨j, -, hj⟩ := Finset.mem_map.mp u.2
          exact ⟨j, Subtype.ext hj⟩⟩
      exact (congrArg Subtype.val (bij.apply_symm_apply (eU i))).symm
    let M'' : Matrix (Fin n') (Fin n') F := M'.submatrix τ τ
    let Zf'' : Finset (Fin n' × Fin n') := Finset.univ.filter fun p ↦ M'' p.1 p.2 ≠ 0
    have hM''_nks : IsNKSMatrix n' k' s' M'' := by
      obtain ⟨hrk', hsupp', I_r, J_c, hIr, hJc, hIr_li, hJc_li, hwt'⟩ := hM'_nks
      have hrk'' : M''.rank = k' := by
        rw [← hrk']
        exact Matrix.rank_submatrix M' τ τ
      have hsupp'' : (matrixSupport M'').ncard = s' := by
        rw [← hsupp']
        have heq : matrixSupport M'' = (Prod.map τ.symm τ.symm) '' matrixSupport M' := by
          ext ⟨a, b⟩
          simp only [mem_matrixSupport, M'', Matrix.submatrix_apply, Set.mem_image,
            Prod.exists, Prod.map_apply]
          exact ⟨fun h ↦ ⟨τ a, τ b, h, by simp⟩, fun ⟨x, y, h, hxy⟩ ↦ by
            have hx : τ a = x := τ.symm.injective (by simpa using congrArg Prod.fst hxy.symm)
            have hy : τ b = y := τ.symm.injective (by simpa using congrArg Prod.snd hxy.symm)
            rwa [hx, hy]⟩
        rw [heq]
        exact Set.ncard_image_of_injective _ fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
          Prod.ext (τ.symm.injective (congrArg Prod.fst h))
            (τ.symm.injective (congrArg Prod.snd h))
      let Ir'' : Finset (Fin n') := I_r.map τ.symm.toEmbedding
      let Jc'' : Finset (Fin n') := J_c.map τ.symm.toEmbedding
      refine ⟨hrk'', hsupp'', Ir'', Jc'', by simpa [Ir''] using hIr, by simpa [Jc''] using hJc,
        ?_, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro c hc i
        let eIr : Ir'' ≃ I_r :=
          ⟨fun x ↦ ⟨τ x.1, by obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp x.2; simpa [← hyx] using hy⟩,
            fun y ↦ ⟨τ.symm y.1, Finset.mem_map_of_mem _ y.2⟩,
            fun x ↦ Subtype.ext (τ.symm_apply_apply x.1),
            fun y ↦ Subtype.ext (τ.apply_symm_apply y.1)⟩
        have hc' : ∑ y : I_r, c (eIr.symm y) • M' y.1 = 0 := by
          ext j
          have hj := congrFun hc (τ.symm j)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, M'',
            Matrix.submatrix_apply, Equiv.apply_symm_apply] at hj ⊢
          rw [← Equiv.sum_comp eIr.symm] at hj
          simpa [eIr] using hj
        have h0 := Fintype.linearIndependent_iff.mp hIr_li (fun y ↦ c (eIr.symm y)) hc' (eIr i)
        simpa using h0
      · rw [Fintype.linearIndependent_iff]
        intro c hc j
        let eJc : Jc'' ≃ J_c :=
          ⟨fun x ↦ ⟨τ x.1, by obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp x.2; simpa [← hyx] using hy⟩,
            fun y ↦ ⟨τ.symm y.1, Finset.mem_map_of_mem _ y.2⟩,
            fun x ↦ Subtype.ext (τ.symm_apply_apply x.1),
            fun y ↦ Subtype.ext (τ.apply_symm_apply y.1)⟩
        have hc' : ∑ y : J_c, c (eJc.symm y) • M'ᵀ y.1 = 0 := by
          ext i
          have hi := congrFun hc (τ.symm i)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, M'',
            Matrix.transpose_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply] at hi ⊢
          rw [← Equiv.sum_comp eJc.symm] at hi
          simpa [eJc] using hi
        have h0 := Fintype.linearIndependent_iff.mp hJc_li (fun y ↦ c (eJc.symm y)) hc' (eJc j)
        simpa using h0
      · have hr_eq : (∑ i ∈ Ir'', {j : Fin n' | M'' i j ≠ 0}.ncard) =
            ∑ i ∈ I_r, {j : Fin n' | M' i j ≠ 0}.ncard := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Equiv.toEmbedding_apply]
          have heq : {j : Fin n' | M'' (τ.symm i) j ≠ 0} =
              τ.symm '' {j : Fin n' | M' i j ≠ 0} := by
            ext j
            simp only [M'', Matrix.submatrix_apply, Equiv.apply_symm_apply, Set.mem_ofPred_eq,
              Set.mem_image]
            exact ⟨fun h ↦ ⟨τ j, h, τ.symm_apply_apply j⟩, fun ⟨y, hy, hyj⟩ ↦ by
              rw [← hyj, τ.apply_symm_apply]; exact hy⟩
          rw [heq, Set.ncard_image_of_injective _ τ.symm.injective]
        have hc_eq : (∑ j ∈ Jc'', {i : Fin n' | M'' i j ≠ 0}.ncard) =
            ∑ j ∈ J_c, {i : Fin n' | M' i j ≠ 0}.ncard := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Equiv.toEmbedding_apply]
          have heq : {i : Fin n' | M'' i (τ.symm j) ≠ 0} =
              τ.symm '' {i : Fin n' | M' i j ≠ 0} := by
            ext i
            simp only [M'', Matrix.submatrix_apply, Equiv.apply_symm_apply, Set.mem_ofPred_eq,
              Set.mem_image]
            exact ⟨fun h ↦ ⟨τ i, h, τ.symm_apply_apply i⟩, fun ⟨x, hx, hxi⟩ ↦ by
              rw [← hxi, τ.apply_symm_apply]; exact hx⟩
          rw [heq, Set.ncard_image_of_injective _ τ.symm.injective]
        rw [hr_eq, hc_eq]; exact hwt'
    have hZf''_eq : (↑Zf'' : Set _) = matrixSupport M'' := by ext p; simp [Zf'']
    have hZf''_card : Zf''.card = s' := by
      rw [← Set.ncard_coe_finset, hZf''_eq, hM''_nks.2.1]
    have hparam_mem : (n', k', s') ∈ ValidParams := by
      simp only [ValidParams, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hn'1, hn'_le_t⟩, ⟨hk'1, hk'_le_k⟩, ⟨by omega, hs'_le_nn⟩⟩,
        hk'_le_n', hk't, hs'_low, hs'_ge_n', hs'_le_sq⟩
    refine Set.mem_iUnion₂.mpr ⟨(n', k', s'), hparam_mem,
      Set.mem_iUnion₂.mpr ⟨U', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU'_card⟩,
        Set.mem_iUnion.mpr ⟨hU'_card, Set.mem_iUnion₂.mpr ⟨Zf'', ?_, ?_⟩⟩⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_, hZf''_card, M'',
        hM''_nks, hZf''_eq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'_diag (τ i)⟩
    · intro p hp
      simp only [reqEdges, Finset.mem_map, Finset.mem_filter] at hp
      obtain ⟨⟨a, b⟩, ⟨hab_Z, hab_ne⟩, rfl⟩ := hp
      have hne_M'' : M'' a b ≠ 0 := (Finset.mem_filter.mp hab_Z).2
      change H.Adj (eU a).1 (eU b).1
      rw [hτ_eq a, hτ_eq b]
      by_contra hnot_adj
      exact hne_M'' (hM_fit.2 (e (τ a)) (e (τ b))
        (e.injective.ne (τ.injective.ne hab_ne)) hnot_adj)
  have hreq_card : ∀ (n' k' s' : ℕ) (U' : Finset (Fin n)) (hU' : U'.card = n')
      (Zf : Finset (Fin n' × Fin n')), Zf ∈ NKSFinPats n' k' s' →
      (reqEdges U' hU' Zf).card = s' - n' := by
    intro n' k' s' U' hU' Zf hZf
    obtain ⟨hdiag_Z, hcard_Z, -⟩ := (Finset.mem_filter.mp hZf).2
    simp only [reqEdges, Finset.card_map]
    have hpart := Finset.card_filter_add_card_filter_not (s := Zf)
      (fun p : Fin n' × Fin n' ↦ p.1 ≠ p.2)
    have hdiag_eq : (Zf.filter fun p : Fin n' × Fin n' ↦ ¬ p.1 ≠ p.2) =
        (Finset.univ : Finset (Fin n')).map ⟨fun i ↦ (i, i), fun a b h ↦ congrArg Prod.fst h⟩ := by
      ext ⟨a, b⟩
      simp only [not_not, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hab⟩ ↦ ⟨a, Prod.ext rfl hab⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      change (j, j) = (a, b) at hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
      exact ⟨hdiag_Z j, rfl⟩
    rw [hdiag_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin, hcard_Z] at hpart
    omega
  have hpats_card_le : ∀ n' k' s' : ℕ,
      (NKSFinPats n' k' s').card ≤ (n'.choose k') ^ 2 * n' ^ (20 * k' * s' / n') := by
    intro n' k' s'
    let PatsSet : Set (Set (Fin n' × Fin n')) :=
      {Z | ∃ M' : Matrix (Fin n') (Fin n') F, IsNKSMatrix n' k' s' M' ∧ matrixSupport M' = Z}
    let toSetFn : Finset (Fin n' × Fin n') → Set (Fin n' × Fin n') := fun Zf ↦ (↑Zf : Set _)
    have himg_sub : toSetFn '' (↑(NKSFinPats n' k' s')) ⊆ PatsSet := by
      rintro _ ⟨Zf, hZf, rfl⟩
      obtain ⟨_, _, M', hM', hMZ⟩ := (Finset.mem_filter.mp hZf).2
      exact ⟨M', hM', hMZ.symm⟩
    exact (finset_card_le_ncard_of_injective (NKSFinPats n' k' s') PatsSet (Set.toFinite PatsSet)
      toSetFn (fun _ _ h ↦ Finset.coe_inj.mp h) himg_sub).trans
      (ncard_nks_zeroPatterns_le n' k' s')
  let BadSet : Set (Digraph (Fin n)) := {H | ∃ f : Fin t ↪ Fin n,
    (digraphMinRank (Digraph.mk fun a b ↦ H.Adj (f a) (f b)) F : ℝ) ≤ B_thresh}
  let ReqSet : ∀ {n' : ℕ} (U' : Finset (Fin n)) (hU' : U'.card = n')
      (Zf : Finset (Fin n' × Fin n')), Set (Digraph (Fin n)) :=
    fun U' hU' Zf ↦ {H' | ∀ p ∈ reqEdges U' hU' Zf, H'.Adj p.1 p.2}
  have houter_le : (μ.toOuterMeasure BadSet).toReal ≤
      ∑ param ∈ ValidParams,
        ((n.choose param.1 : ℝ) *
          ((param.1.choose param.2.1) ^ 2 * param.1 ^ (20 * param.2.1 * param.2.2 / param.1) : ℕ)) *
          q ^ (param.2.2 - param.1) := by
    have hcov_attach : BadSet ⊆
        ⋃ param ∈ ValidParams,
          ⋃ U' ∈ ((Finset.univ : Finset (Fin n)).powersetCard param.1).attach,
            ⋃ Zf ∈ NKSFinPats param.1 param.2.1 param.2.2,
              ReqSet U'.1 (Finset.mem_powersetCard.mp U'.2).2 Zf := by
      intro H hH
      have hc := hbad_cover hH
      simp only [Set.mem_iUnion] at hc ⊢
      obtain ⟨param, hparam, U', hU', _, Zf, hZf, hreq⟩ := hc
      exact ⟨param, hparam, ⟨U', hU'⟩, Finset.mem_attach _ ⟨U', hU'⟩, Zf, hZf, hreq⟩
    have hmono : (μ.toOuterMeasure BadSet).toReal ≤
        (μ.toOuterMeasure (⋃ param ∈ ValidParams,
          ⋃ U' ∈ ((Finset.univ : Finset (Fin n)).powersetCard param.1).attach,
            ⋃ Zf ∈ NKSFinPats param.1 param.2.1 param.2.2,
              ReqSet U'.1 (Finset.mem_powersetCard.mp U'.2).2 Zf)).toReal :=
      ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hcov_attach)
    refine hmono.trans ((pmf_toOuterMeasure_biUnion_toReal_le μ ValidParams _).trans ?_)
    refine Finset.sum_le_sum fun param _ ↦ ?_
    refine (pmf_toOuterMeasure_biUnion_toReal_le μ
      ((Finset.univ : Finset (Fin n)).powersetCard param.1).attach _).trans ?_
    have hinner : ∀ U' ∈ ((Finset.univ : Finset (Fin n)).powersetCard param.1).attach,
        (μ.toOuterMeasure (⋃ Zf ∈ NKSFinPats param.1 param.2.1 param.2.2,
          ReqSet U'.1 (Finset.mem_powersetCard.mp U'.2).2 Zf)).toReal ≤
        (((param.1.choose param.2.1) ^ 2 *
          param.1 ^ (20 * param.2.1 * param.2.2 / param.1) : ℕ) : ℝ) *
          q ^ (param.2.2 - param.1) := by
      intro U' _
      refine (pmf_toOuterMeasure_biUnion_toReal_le μ
        (NKSFinPats param.1 param.2.1 param.2.2) _).trans ?_
      calc (∑ Zf ∈ NKSFinPats param.1 param.2.1 param.2.2,
              (μ.toOuterMeasure (ReqSet U'.1 (Finset.mem_powersetCard.mp U'.2).2 Zf)).toReal)
          = ∑ _Zf ∈ NKSFinPats param.1 param.2.1 param.2.2, q ^ (param.2.2 - param.1) := by
            refine Finset.sum_congr rfl fun Zf hZf ↦ ?_
            rw [erdosRenyiDigraph_consistent_prob_eq hq0 hq1,
              hreq_card _ _ _ U'.1 _ Zf hZf]
        _ = ((NKSFinPats param.1 param.2.1 param.2.2).card : ℝ) *
              q ^ (param.2.2 - param.1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((param.1.choose param.2.1) ^ 2 *
              param.1 ^ (20 * param.2.1 * param.2.2 / param.1) : ℕ) : ℝ) *
              q ^ (param.2.2 - param.1) :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (hpats_card_le param.1 param.2.1 param.2.2)) (by positivity)
    calc (∑ U' ∈ ((Finset.univ : Finset (Fin n)).powersetCard param.1).attach,
            (μ.toOuterMeasure (⋃ Zf ∈ NKSFinPats param.1 param.2.1 param.2.2,
              ReqSet U'.1 (Finset.mem_powersetCard.mp U'.2).2 Zf)).toReal)
        ≤ ∑ _U' ∈ ((Finset.univ : Finset (Fin n)).powersetCard param.1).attach,
            ((((param.1.choose param.2.1) ^ 2 *
              param.1 ^ (20 * param.2.1 * param.2.2 / param.1) : ℕ) : ℝ) *
              q ^ (param.2.2 - param.1)) := Finset.sum_le_sum hinner
      _ = ((n.choose param.1 : ℝ) *
            ((param.1.choose param.2.1) ^ 2 *
              param.1 ^ (20 * param.2.1 * param.2.2 / param.1) : ℕ)) *
            q ^ (param.2.2 - param.1) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_attach, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin]
          ring
  refine houter_le.trans ?_
  have hqn_le_sqrt : q * (n : ℝ) ^ ((20 * (k : ℝ)) / (t : ℝ)) ≤ Real.sqrt q := by
    have ht_posR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have hlog_bound : ((20 * (k : ℝ)) / (t : ℝ)) * Real.log (n : ℝ) ≤
        (1 / 8 : ℝ) * Real.log (1 / q) := by
      have h1 : (k : ℝ) * (160 * Real.log (n : ℝ)) ≤ (t : ℝ) * Real.log (1 / q) := by
        dsimp only [B_thresh] at hk_le_B
        rwa [le_div_iff₀ (by positivity)] at hk_le_B
      rw [div_mul_eq_mul_div, div_le_iff₀ ht_posR]
      linarith
    have hrpow_le : (n : ℝ) ^ ((20 * (k : ℝ)) / (t : ℝ)) ≤ (1 / q) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hn_posR, Real.rpow_def_of_pos (by positivity : 0 < 1 / q)]
      refine Real.exp_le_exp.mpr ?_
      have hlog_nonneg : 0 ≤ Real.log (1 / q) :=
        Real.log_nonneg ((one_le_div hq_pos).mpr hq1)
      linarith
    have h1q_sqrt : (1 / q) ^ (1 / 2 : ℝ) = 1 / Real.sqrt q := by
      rw [Real.div_rpow zero_le_one hq_pos.le, Real.one_rpow, Real.sqrt_eq_rpow]
    rw [h1q_sqrt] at hrpow_le
    calc q * (n : ℝ) ^ ((20 * (k : ℝ)) / (t : ℝ))
        ≤ q * (1 / Real.sqrt q) := mul_le_mul_of_nonneg_left hrpow_le hq_pos.le
      _ = Real.sqrt q := by
          have hpos_sq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
          field_simp
          exact (Real.sq_sqrt hq_pos.le).symm
  have hterm_param : ∀ param ∈ ValidParams,
      ((n.choose param.1 : ℝ) *
        ((param.1.choose param.2.1) ^ 2 *
          param.1 ^ (20 * param.2.1 * param.2.2 / param.1) : ℕ)) *
        q ^ (param.2.2 - param.1) ≤
      (n : ℝ) ^ (4 * param.1) * (Real.sqrt q) ^ param.2.2 := by
    rintro ⟨n', k', s'⟩ hparam
    simp only [ValidParams, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hparam
    obtain ⟨⟨⟨hn'1, hn'_le_t⟩, ⟨_, _⟩, ⟨_, _⟩⟩,
      hk'_le_n', hk't, _, hs'_ge_n', _⟩ := hparam
    have hch_n : (n.choose n' : ℝ) ≤ (n : ℝ) ^ n' := by
      have h1 : n.choose n' ≤ n ^ n' := by
        calc n.choose n' ≤ n.choose n' * n'.factorial :=
              Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
          _ ≤ n ^ n' := by
              rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.descFactorial_le_pow n n'
      exact_mod_cast h1
    have hch_k : ((n'.choose k') ^ 2 : ℝ) ≤ (n : ℝ) ^ (2 * n') := by
      have h1 : n'.choose k' ≤ n' ^ k' := by
        calc n'.choose k' ≤ n'.choose k' * k'.factorial :=
              Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
          _ ≤ n' ^ k' := by
              rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.descFactorial_le_pow n' k'
      have h2 : n' ^ k' ≤ n ^ n' :=
        (Nat.pow_le_pow_left (hn'_le_t.trans ht_le) k').trans
          (Nat.pow_le_pow_right (by omega) hk'_le_n')
      have h3 : (n'.choose k') ^ 2 ≤ (n ^ n') ^ 2 := Nat.pow_le_pow_left (h1.trans h2) 2
      rw [← pow_mul, mul_comm n' 2] at h3
      exact_mod_cast h3
    have hpow_20 : (n' : ℝ) ^ (20 * k' * s' / n') ≤
        ((n : ℝ) ^ ((20 * (k : ℝ)) / (t : ℝ))) ^ s' := by
      have hdiv_le : ((20 * k' * s' / n' : ℕ) : ℝ) ≤ ((20 * (k : ℝ)) / (t : ℝ)) * (s' : ℝ) := by
        have h1 : (20 * k' * s' / n') * n' ≤ 20 * k' * s' := Nat.div_mul_le_self _ _
        have h2 : (20 * k' * s') * t ≤ (20 * k * s') * n' := by nlinarith [hk't]
        have h3 : ((20 * k' * s' / n') * t) * n' ≤ (20 * k * s') * n' := by nlinarith
        have h4 : (20 * k' * s' / n') * t ≤ 20 * k * s' :=
          Nat.le_of_mul_le_mul_right h3 hn'1
        have h4R : ((20 * k' * s' / n' : ℕ) : ℝ) * (t : ℝ) ≤ 20 * (k : ℝ) * (s' : ℝ) := by
          exact_mod_cast h4
        rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr ht1)]
        linarith
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      calc (n' : ℝ) ^ (20 * k' * s' / n')
          ≤ (n : ℝ) ^ (20 * k' * s' / n') :=
            pow_le_pow_left₀ (Nat.cast_nonneg n') (Nat.cast_le.mpr (hn'_le_t.trans ht_le)) _
        _ = (n : ℝ) ^ (((20 * k' * s' / n' : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
        _ ≤ (n : ℝ) ^ (((20 * (k : ℝ)) / (t : ℝ)) * (s' : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hn1R hdiv_le
        _ = ((n : ℝ) ^ ((20 * (k : ℝ)) / (t : ℝ))) ^ s' := by
            rw [Real.rpow_mul hn_posR.le, Real.rpow_natCast]
    have hq_split : q ^ (s' - n') = (1 / q) ^ n' * q ^ s' := by
      have hsub_add : n' + (s' - n') = s' := by omega
      conv_rhs =>
        rw [← hsub_add, pow_add, ← mul_assoc, ← mul_pow, one_div_mul_cancel hq_pos.ne',
          one_pow, one_mul]
    have h1q_pow : (1 / q) ^ n' ≤ (n : ℝ) ^ n' := by
      refine pow_le_pow_left₀ (by positivity) ?_ n'
      rw [div_le_iff₀ hq_pos]
      have h1 := (div_le_iff₀ hn_posR).mp hq_lo
      linarith
    push_cast
    rw [hq_split]
    calc ((n.choose n' : ℝ) * (((n'.choose k' : ℝ) ^ 2) * ((n' : ℝ) ^ (20 * k' * s' / n')))) *
          ((1 / q) ^ n' * q ^ s')
        ≤ ((n : ℝ) ^ n' * ((n : ℝ) ^ (2 * n') * ((n : ℝ) ^ ((20 * (k : ℝ)) / (t : ℝ))) ^ s')) *
            ((n : ℝ) ^ n' * q ^ s') := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right h1q_pow (by positivity))
            (by positivity) (by positivity)
          exact mul_le_mul hch_n (mul_le_mul hch_k hpow_20 (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (n : ℝ) ^ (4 * n') * (q * (n : ℝ) ^ ((20 * (k : ℝ)) / (t : ℝ))) ^ s' := by
          have hpow4 : (n : ℝ) ^ n' * (n : ℝ) ^ (2 * n') * (n : ℝ) ^ n' = (n : ℝ) ^ (4 * n') := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [mul_pow, ← hpow4]
          ring
      _ ≤ (n : ℝ) ^ (4 * n') * (Real.sqrt q) ^ s' :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hqn_le_sqrt s') (by positivity)
  have hsqrt_q_pow : ∀ param ∈ ValidParams,
      (Real.sqrt q) ^ param.2.2 ≤ (1 / (n : ℝ)) ^ (20 * param.1) := by
    rintro ⟨n', k', s'⟩ hparam
    simp only [ValidParams, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hparam
    obtain ⟨⟨⟨hn'1, _⟩, ⟨_, _⟩, _⟩, _, hk't, hs'_low, _, _⟩ := hparam
    have hs'_ge : (n' : ℝ) * (t : ℝ) / (4 * (k : ℝ)) ≤ (s' : ℝ) := by
      have h1 : n' * (n' * t) ≤ 4 * s' * (k' * t) := by
        have hlow' : n' * n' ≤ 4 * k' * s' := by simpa [sq] using hs'_low
        calc n' * (n' * t) = (n' * n') * t := by ring
          _ ≤ (4 * k' * s') * t := Nat.mul_le_mul_right t hlow'
          _ = 4 * s' * (k' * t) := by ring
      have h2 : n' * (n' * t) ≤ 4 * s' * (k * n') :=
        h1.trans (Nat.mul_le_mul_left (4 * s') hk't)
      have h3 : (n' * t) * n' ≤ (4 * k * s') * n' := by linarith
      have h4 : n' * t ≤ 4 * k * s' := Nat.le_of_mul_le_mul_right h3 hn'1
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))]
      have h4R : (n' : ℝ) * (t : ℝ) ≤ 4 * (k : ℝ) * (s' : ℝ) := by exact_mod_cast h4
      linarith
    have hlog_q_neg : Real.log q = -Real.log (1 / q) := by
      rw [one_div, Real.log_inv, neg_neg]
    calc (Real.sqrt q) ^ s'
        = Real.exp (((s' : ℝ) / 2) * Real.log q) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
            Real.rpow_def_of_pos hq_pos]
          ring_nf
      _ ≤ Real.exp (-20 * (n' : ℝ) * Real.log (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hlog_q_neg]
          have h1 : (k : ℝ) * (160 * Real.log (n : ℝ)) ≤ (t : ℝ) * Real.log (1 / q) := by
            dsimp only [B_thresh] at hk_le_B
            rwa [le_div_iff₀ (by positivity)] at hk_le_B
          have hlog1q_nonneg : 0 ≤ Real.log (1 / q) :=
            Real.log_nonneg ((one_le_div hq_pos).mpr hq1)
          have h2 : 20 * (n' : ℝ) * Real.log (n : ℝ) ≤
              ((n' : ℝ) * (t : ℝ) / (8 * (k : ℝ))) * Real.log (1 / q) := by
            have hk_posR : (0 : ℝ) < 8 * (k : ℝ) := by positivity
            rw [div_mul_eq_mul_div, le_div_iff₀ hk_posR]
            nlinarith [show (0 : ℝ) ≤ (n' : ℝ) from Nat.cast_nonneg n']
          have h3 : ((n' : ℝ) * (t : ℝ) / (8 * (k : ℝ))) * Real.log (1 / q) ≤
              ((s' : ℝ) / 2) * Real.log (1 / q) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog1q_nonneg
            have hdiv2 : (n' : ℝ) * (t : ℝ) / (8 * (k : ℝ)) =
                ((n' : ℝ) * (t : ℝ) / (4 * (k : ℝ))) / 2 := by ring
            linarith [hs'_ge, hdiv2]
          linarith
      _ = (1 / (n : ℝ)) ^ (20 * n') := by
          rw [one_div, inv_pow, ← Real.exp_log (pow_pos hn_posR (20 * n')), ← Real.exp_neg,
            Real.log_pow]
          push_cast; ring_nf
  have hValid_card : (ValidParams.card : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hsub : ValidParams ⊆
        (Finset.Icc 1 n) ×ˢ ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 (n * n))) := by
      rintro ⟨n', k', s'⟩ hp
      simp only [ValidParams, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1.1, hp.1.1.2.trans ht_le⟩,
        ⟨hp.1.2.1.1, hp.1.2.1.2.trans (hk_le_t.trans ht_le)⟩, hp.1.2.2⟩
    have hcard : ValidParams.card ≤ n * (n * (n * n)) := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      have hnn : (n * n + 1 - 1 : ℕ) = n * n := by omega
      have hn1 : (n + 1 - 1 : ℕ) = n := by omega
      rw [hn1, hnn]
    have hpow4 : n * (n * (n * n)) = n ^ 4 := by ring
    rw [hpow4] at hcard
    exact_mod_cast hcard
  have hsingle_16 : ∀ param ∈ ValidParams,
      (n : ℝ) ^ (4 * param.1) * (1 / (n : ℝ)) ^ (20 * param.1) ≤ 1 / (n : ℝ) ^ 16 := by
    rintro ⟨n', k', s'⟩ hparam
    simp only [ValidParams, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hparam
    have hn'1 : 1 ≤ n' := hparam.1.1.1
    have heq : (n : ℝ) ^ (4 * n') * (1 / (n : ℝ)) ^ (20 * n') = 1 / (n : ℝ) ^ (16 * n') := by
      have h20 : 20 * n' = 4 * n' + 16 * n' := by omega
      rw [h20, pow_add, one_div, inv_pow, inv_pow]
      field_simp
    rw [heq]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega : 16 ≤ 16 * n')
  calc ∑ param ∈ ValidParams,
        ((n.choose param.1 : ℝ) *
          ((param.1.choose param.2.1) ^ 2 *
            param.1 ^ (20 * param.2.1 * param.2.2 / param.1) : ℕ)) *
          q ^ (param.2.2 - param.1)
      ≤ ∑ _param ∈ ValidParams, (1 / (n : ℝ) ^ 16) := by
        refine Finset.sum_le_sum fun param hparam ↦ ?_
        exact (hterm_param param hparam).trans
          ((mul_le_mul_of_nonneg_left (hsqrt_q_pow param hparam) (by positivity)).trans
            (hsingle_16 param hparam))
    _ = (ValidParams.card : ℝ) * (1 / (n : ℝ) ^ 16) := by simp
    _ ≤ (n : ℝ) ^ 4 * (1 / (n : ℝ) ^ 16) :=
        mul_le_mul_of_nonneg_right hValid_card (by positivity)
    _ = 1 / (n : ℝ) ^ 12 := by field_simp

/-! ### 4. Internal Non-Vacuity Check -/

private example :
    digraphMinRank (Digraph.emptyDigraph (Fin 3)) ℝ = 3 := by
  refine le_antisymm ((digraphMinRank_le_card _ ℝ).trans_eq (Fintype.card_fin 3)) ?_
  rw [le_digraphMinRank_iff]
  intro M hM
  have hdiag : M = Matrix.diagonal fun i ↦ M i i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, hM.2 i j hij (by simp [Digraph.emptyDigraph])]
  have hdet : M.det ≠ 0 := by
    rw [hdiag, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro i _; exact hM.1 i
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]

end PaperLib.InformationTheory.Coding
