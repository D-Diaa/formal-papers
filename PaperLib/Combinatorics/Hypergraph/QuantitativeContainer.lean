module

public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity

/-!
# Quantitative Hypergraph Container Theorem

This module formalizes the quantitative hypergraph container theorem of Saxton–Thomason and
Balogh–Solymosi over `TauCeti.UniformHypergraph` under standard Lean axioms, with explicit
factorial parameter bounds:
1. **Weighted maximum co-degree function** (`codegreeFunction`, `codegreeFunction_def`,
   `codegreeFunction_mapEquiv`, `codegreeFunction_nonneg`,
   `codegreeFunction_eq_zero_of_edges_eq_empty`, `codegreeFunction_empty`,
   `codegreeFunction_three`, `codegreeFunction_induce_le`).
2. **Multi-round weighted scythe chain**: deterministic degree-free peeling across uniformities
   `k, …, 1` with subset-size-weighted saturation caps and telescoping vertex-deletion estimates.
3. **Quantitative container family** (`exists_quantitative_containers`): explicit constant
   `0 < c ≤ 1000 * k! ^ 3 * k` with container log-size `c * |V| * τ * log₂(1 / ε) * log₂(1 / τ)`.
4. **Base cases and intended-domain non-vacuity** (`exists_quantitative_containers_one`,
   `exists_quantitative_containers_of_edges_eq_empty`,
   `quantitative_containers_complete_three_nonvacuous`).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

section CodegreeFunction

/-- The **Saxton–Thomason weighted maximum co-degree function** of a `k`-uniform hypergraph `H` on
a finite vertex type `V` at parameter `τ : ℝ`. -/
noncomputable def codegreeFunction {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (H :
  UniformHypergraph k V) (τ : ℝ) : ℝ := (2 : ℝ) ^ (k.choose 2 - 1) * ∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^
  (-((j - 1).choose 2 : ℤ)) * ((H.maxCodegree j : ℝ) / (H.avgDegree * τ ^ (j - 1)))

/-- Definitional unfolding of `H.codegreeFunction τ`. -/
lemma codegreeFunction_def {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (τ : ℝ) :
    H.codegreeFunction τ = (2 : ℝ) ^ (k.choose 2 - 1) * ∑ j ∈ Finset.Icc 2 k,
      (2 : ℝ) ^ (-((j - 1).choose 2 : ℤ)) *
        ((H.maxCodegree j : ℝ) / (H.avgDegree * τ ^ (j - 1))) := by rfl

/-- Pushing forward along a vertex bijection preserves `codegreeFunction`. -/
@[simp] theorem codegreeFunction_mapEquiv {k : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq
    U] [DecidableEq V] (φ : U ≃ V) (H : UniformHypergraph k U) (τ : ℝ) : (H.mapEquiv
    φ).codegreeFunction τ = H.codegreeFunction τ := by simp [codegreeFunction_def]

/-- For `0 ≤ τ`, `H.codegreeFunction τ` is nonnegative. -/
theorem codegreeFunction_nonneg {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (H :
    UniformHypergraph k V) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ H.codegreeFunction τ := by
  rw [codegreeFunction_def]; exact mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ mul_nonneg
    (by positivity) (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg H.avgDegree_nonneg (pow_nonneg hτ _))))

/-- If `H.edges = ∅`, then `H.codegreeFunction τ = 0`. -/
theorem codegreeFunction_eq_zero_of_edges_eq_empty {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} (h : H.edges = ∅) (τ : ℝ) : H.codegreeFunction τ = 0 := by
  simp [codegreeFunction_def, avgDegree_def, h]

/-- The empty `k`-uniform hypergraph has `codegreeFunction` identically `0`. -/
@[simp] theorem codegreeFunction_empty {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (τ : ℝ) :
  (empty k V).codegreeFunction τ = 0 := codegreeFunction_eq_zero_of_edges_eq_empty edges_empty τ

/-- Explicit formula for `codegreeFunction` on `3`-uniform hypergraphs. -/
theorem codegreeFunction_three {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V)
    (τ : ℝ) : H.codegreeFunction τ = 4 * (H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) + 2 *
    (H.maxCodegree 3 : ℝ) / (H.avgDegree * τ ^ 2) := by
  rw [codegreeFunction_def, show (3 : ℕ).choose 2 - 1 = 2 by decide,
    show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide, sum_pair (by decide : (2 : ℕ) ≠ 3),
    show ((2 - 1 : ℕ).choose 2 : ℤ) = 0 by decide, show ((3 - 1 : ℕ).choose 2 : ℤ) = 1 by decide]
  norm_num; ring

private lemma maxCodegree_induce_le {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (U : Finset V) (j : ℕ) :
    (H.induce U).maxCodegree j ≤ H.maxCodegree j := by
  rw [maxCodegree_def, maxCodegree_def]; refine Finset.sup_mono_fun fun T _ ↦ ?_
  rw [codegree_def, codegree_def]; exact card_le_card fun e he ↦ mem_filter.mpr
    ⟨(mem_induce_edges_iff.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩

/-- **Induced-subhypergraph co-degree scaling**: if `0 < ε`, `0 ≤ τ`, and `U ⊆ V` induces at least
`ε * #H.edges` hyperedges of `H`, then
`(H.induce U).codegreeFunction τ ≤ H.codegreeFunction τ / ε`. -/
theorem codegreeFunction_induce_le {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) {U : Finset V} {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hge : ε * (#H.edges : ℝ) ≤ (#(H.induce U).edges : ℝ)) :
    (H.induce U).codegreeFunction τ ≤ H.codegreeFunction τ / ε := by
  by_cases hk : k < 2
  · simp [codegreeFunction_def, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ k)]
  · push Not at hk; by_cases hH0 : H.edges = ∅
    · have hU0 : (H.induce U).edges = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦
        eq_empty_iff_forall_notMem.mp hH0 e (mem_induce_edges_iff.mp he).1
      simp [codegreeFunction_eq_zero_of_edges_eq_empty hH0,
        codegreeFunction_eq_zero_of_edges_eq_empty hU0]
    · rcases nonempty_iff_ne_empty.mpr hH0 with ⟨e₀, he₀⟩
      rcases card_pos.mp (by rw [H.edge_card e₀ he₀]; omega : 0 < #e₀) with ⟨v₀, _⟩
      have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₀⟩)
      have hEpos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨e₀, he₀⟩)
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have havg_pos : 0 < H.avgDegree := by rw [avgDegree_def]; positivity
      have havg_ge : ε * H.avgDegree ≤ (H.induce U).avgDegree := by
        rw [avgDegree_def, avgDegree_def, show ε * ((k : ℝ) * (#H.edges : ℝ) / (Fintype.card V : ℝ))
          = (k : ℝ) * (ε * (#H.edges : ℝ)) / (Fintype.card V : ℝ) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hge hkpos.le) hVpos.le
      rw [codegreeFunction_def, codegreeFunction_def, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [div_eq_mul_inv (b := ε), sum_mul]; refine sum_le_sum fun j hj ↦ ?_
      rw [← div_eq_mul_inv, mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hτ0 : τ = 0
      · subst hτ0; simp [zero_pow (by rcases mem_Icc.mp hj with ⟨_, _⟩; omega : j - 1 ≠ 0)]
      · have hpow_pos : 0 < τ ^ (j - 1) := pow_pos (lt_of_le_of_ne hτ (Ne.symm hτ0)) _
        exact ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (H.maxCodegree_induce_le U j))
          (mul_nonneg (H.induce U).avgDegree_nonneg hpow_pos.le)).trans (div_le_div_of_nonneg_left
          (Nat.cast_nonneg _) (mul_pos (mul_pos hε havg_pos) hpow_pos) (mul_le_mul_of_nonneg_right
          havg_ge hpow_pos.le))).trans_eq (by field_simp [hε.ne', havg_pos.ne', hpow_pos.ne'])
end CodegreeFunction

/-! ### Weighted hypergraphs and subset-weighted peeling scythe -/
section WeightedScytheChain
@[ext] private structure QGraph (r : ℕ) (V : Type*) where
  (weight : Finset V → ℝ) (weight_nonneg : ∀ e, 0 ≤ weight e)
  weight_eq_zero_of_card_ne : ∀ e, #e ≠ r → weight e = 0
namespace QGraph
variable {r : ℕ} {V : Type*}
private def IsStrongIndep (w : QGraph r V) (I : Finset V) : Prop := ∀ e, 0 < w.weight e → ¬ e ⊆ I

private noncomputable def phiWeight (m j : ℕ) : ℝ :=
  (2 : ℝ) ^ (m.choose 2 - 1) * (2 : ℝ) ^ (-((j - 1).choose 2 : ℤ))

private lemma phiWeight_nonneg (m j : ℕ) : 0 ≤ phiWeight m j := by rw [phiWeight]; positivity

private lemma card_eq_of_weight_pos {w : QGraph r V} {e : Finset V} (he : 0 < w.weight e) :
    #e = r := by by_contra hne; linarith [w.weight_eq_zero_of_card_ne e hne]

private def induce [DecidableEq V] (w : QGraph r V) (U : Finset V) : QGraph r V :=
  ⟨fun e ↦ if e ⊆ U then w.weight e else 0,
    fun e ↦ by split_ifs; exacts [w.weight_nonneg e, le_rfl],
    fun e he ↦ by split_ifs; exacts [w.weight_eq_zero_of_card_ne e he, rfl]⟩

private lemma weight_sub_induce [DecidableEq V] (w : QGraph r V) (C e : Finset V) : w.weight e -
    (w.induce C).weight e = if ¬ e ⊆ C then w.weight e else 0 := by
  dsimp only [induce]; split_ifs <;> ring

private def ofUniform [DecidableEq V] (H : UniformHypergraph r V) : QGraph r V where
  weight e := if e ∈ H.edges then 1 else 0
  weight_nonneg _ := by split_ifs <;> norm_num
  weight_eq_zero_of_card_ne e he := ite_eq_right_iff.mpr fun hm ↦ absurd (H.edge_card e hm) he

private lemma isStrongIndep_ofUniform_iff [DecidableEq V] (H : UniformHypergraph r V) (I : Finset V)
    : (ofUniform H).IsStrongIndep I ↔ H.IsStrongIndep I := by
  simp only [IsStrongIndep, ofUniform, isStrongIndep_iff]; exact ⟨fun h e he ↦ h e (by simp [he]),
    fun h e hp ↦ by by_cases he : e ∈ H.edges; exacts [h e he, by simp [he] at hp]⟩

private def totalWeight [Fintype V] (w : QGraph r V) : ℝ := ∑ e : Finset V, w.weight e

private lemma totalWeight_nonneg [Fintype V] (w : QGraph r V) : 0 ≤ w.totalWeight := sum_nonneg fun
  e _ ↦ w.weight_nonneg e

section Finite
variable [Fintype V] [DecidableEq V]
private def codegree (w : QGraph r V) (T : Finset V) : ℝ := ∑ e : Finset V, if T ⊆ e then w.weight e
  else 0

private noncomputable def vertexMaxCodegree (w : QGraph r V) (j : ℕ) (v : V) : ℝ := if h : (((univ :
  Finset V).powersetCard j).filter (v ∈ ·)).Nonempty then (((univ : Finset V).powersetCard j).filter
  (v ∈ ·)).sup' h w.codegree else 0

private noncomputable def phiSum (w : QGraph r V) (τ : ℝ) : ℝ := ∑ j ∈ Finset.Icc 2 r, phiWeight r j
  * (1 / τ ^ (j - 1)) * ∑ v : V, w.vertexMaxCodegree j v

private lemma codegree_nonneg (w : QGraph r V) (T : Finset V) : 0 ≤ w.codegree T :=
  sum_nonneg fun e _ ↦ by split_ifs; exacts [w.weight_nonneg e, le_rfl]

private lemma weight_le_codegree (w : QGraph r V) {T e : Finset V} (hTe : T ⊆ e) :
    w.weight e ≤ w.codegree T :=
  (by simp [hTe] : w.weight e = if T ⊆ e then w.weight e else 0).trans_le <|
    single_le_sum (f := fun e' ↦ if T ⊆ e' then w.weight e' else 0)
      (fun e' _ ↦ by split_ifs; exacts [w.weight_nonneg e', le_rfl]) (mem_univ e)

private lemma vertexMaxCodegree_nonneg (w : QGraph r V) (j : ℕ) (v : V) : 0 ≤ w.vertexMaxCodegree j
    v := by
  dsimp only [vertexMaxCodegree]; split_ifs with h
  exacts [let ⟨T, hT⟩ := h; (w.codegree_nonneg T).trans (le_sup' w.codegree hT), le_rfl]

private lemma phiSum_nonneg (w : QGraph r V) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ w.phiSum τ := sum_nonneg fun
  j _ ↦ mul_nonneg (mul_nonneg (phiWeight_nonneg r j) (by positivity)) (sum_nonneg fun v _ ↦
  w.vertexMaxCodegree_nonneg j v)

private lemma phiSum_one (w : QGraph 1 V) (τ : ℝ) : w.phiSum τ = 0 := by simp [phiSum]

private lemma codegree_le_vertexMaxCodegree (w : QGraph r V) {j : ℕ} {v : V} {T : Finset V} (hT : #T
    = j) (hvT : v ∈ T) : w.codegree T ≤ w.vertexMaxCodegree j v := by
  have hmem : T ∈ ((univ : Finset V).powersetCard j).filter (v ∈ ·) := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ T, hT⟩, hvT⟩
  have hne : (((univ : Finset V).powersetCard j).filter (v ∈ ·)).Nonempty := ⟨T, hmem⟩
  dsimp only [vertexMaxCodegree]; split_ifs; exact le_sup' w.codegree hmem

private lemma vertexMaxCodegree_le_of_forall (w : QGraph r V) {j : ℕ} {v : V} {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ T : Finset V, #T = j → v ∈ T → w.codegree T ≤ B) : w.vertexMaxCodegree j v ≤ B := by
  dsimp only [vertexMaxCodegree]; split_ifs with h
  exacts [sup'_le h w.codegree fun T hT ↦ hle T (mem_powersetCard.mp (mem_filter.mp hT).1).2
    (mem_filter.mp hT).2, hB]

private lemma sum_vertexMaxCodegree_two_le (w : QGraph (r + 1) V) (hr : 1 ≤ r)
    {τ : ℝ} (hτ : 0 < τ) : ∑ v : V, w.vertexMaxCodegree 2 v ≤
      (1 / (2 : ℝ) ^ ((r + 1).choose 2 - 1)) * τ * w.phiSum τ := by
  have hsingle : phiWeight (r + 1) 2 * (1 / τ ^ (2 - 1)) * ∑ v : V, w.vertexMaxCodegree 2 v ≤
    w.phiSum τ := single_le_sum (f := fun j ↦ phiWeight (r + 1) j * (1 / τ ^ (j - 1)) * ∑ v : V,
    w.vertexMaxCodegree j v) (fun j _ ↦ mul_nonneg (mul_nonneg (phiWeight_nonneg _ _)
    (by positivity)) (sum_nonneg fun v _ ↦ w.vertexMaxCodegree_nonneg j v)) (mem_Icc.mpr ⟨le_rfl, by
    omega⟩)
  rw [show phiWeight (r + 1) 2 = (2 : ℝ) ^ ((r + 1).choose 2 - 1) by simp [phiWeight],
    show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hsingle
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((r + 1).choose 2 - 1) := by positivity
  exact (le_of_eq (by field_simp [h2pos.ne', hτ.ne'])).trans (mul_le_mul_of_nonneg_left hsingle
    (by positivity))

private lemma sum_codegree_powersetCard (w : QGraph r V) (ℓ : ℕ) : ∑ T ∈ (univ : Finset
    V).powersetCard ℓ, w.codegree T = (r.choose ℓ : ℝ) * w.totalWeight := by
  simp only [codegree, totalWeight]; rw [sum_comm, mul_sum]; refine sum_congr rfl fun e _ ↦ ?_
  by_cases her : #e = r
  · rw [← sum_filter, show ((univ : Finset V).powersetCard ℓ).filter (· ⊆ e) = e.powersetCard ℓ by
      ext T; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_comm],
      sum_const, card_powersetCard, her, nsmul_eq_mul]
  · simp [w.weight_eq_zero_of_card_ne e her]

private lemma sum_codegree_singleton (w : QGraph r V) : ∑ v : V, w.codegree {v} = (r : ℝ) *
    w.totalWeight := by
  rw [sum_bij (fun v (_ : v ∈ univ) ↦ ({v} : Finset V)) (fun v _ ↦ mem_powersetCard.mpr ⟨subset_univ
    _, card_singleton v⟩) (fun _ _ _ _ hEq ↦ singleton_injective hEq)
    (fun T hT ↦ let ⟨v, hv⟩ := card_eq_one.mp (mem_powersetCard.mp hT).2; ⟨v, mem_univ v, hv.symm⟩)
    (fun _ _ ↦ rfl), sum_codegree_powersetCard, Nat.choose_one_right]

private lemma totalWeight_sub_induce_le_sum_codegree (w : QGraph r V) (C : Finset V) : w.totalWeight
    - (w.induce C).totalWeight ≤ ∑ v ∈ univ \ C, w.codegree {v} := by
  rw [totalWeight, totalWeight, ← sum_sub_distrib, show ∑ v ∈ univ \ C, w.codegree {v} = ∑ e :
    Finset V, ∑ v ∈ univ \ C, if v ∈ e then w.weight e else 0 by
    simp only [codegree, singleton_subset_iff]; exact sum_comm]
  refine sum_le_sum fun e _ ↦ ?_; rw [w.weight_sub_induce C e]; by_cases hC : e ⊆ C
  · simp only [hC, not_true_eq_false, ↓reduceIte]
    exact sum_nonneg fun _ _ ↦ by split_ifs; exacts [w.weight_nonneg e, le_rfl]
  · rcases not_subset.mp hC with ⟨v, hve, hvC⟩; simp only [hC, not_false_eq_true, ↓reduceIte]
    exact (by simp [hve] : w.weight e = if v ∈ e then w.weight e else 0).trans_le <|
      single_le_sum (f := fun u ↦ if u ∈ e then w.weight e else 0)
        (fun _ _ ↦ by split_ifs; exacts [w.weight_nonneg e, le_rfl])
        (mem_sdiff.mpr ⟨mem_univ v, hvC⟩)

private lemma sum_codegree_le_mul_totalWeight_sub_induce (w : QGraph r V) (C : Finset V) : ∑ v ∈
    univ \ C, w.codegree {v} ≤ (r : ℝ) * (w.totalWeight - (w.induce C).totalWeight) := by
  rw [totalWeight, totalWeight, ← sum_sub_distrib, mul_sum, show ∑ v ∈ univ \ C, w.codegree {v} = ∑
    e : Finset V, ∑ v ∈ univ \ C, if v ∈ e then w.weight e else 0 by
    simp only [codegree, singleton_subset_iff]; exact sum_comm]
  refine sum_le_sum fun e _ ↦ ?_; rw [w.weight_sub_induce C e, mul_ite, mul_zero]
  by_cases hpos : 0 < w.weight e
  · by_cases hC : e ⊆ C
    · simp only [hC, not_true_eq_false, ↓reduceIte]; exact (sum_eq_zero fun v hv ↦
        ite_eq_right_iff.mpr fun hve ↦ absurd (hC hve) (mem_sdiff.mp hv).2).le
    · simp only [hC, not_false_eq_true, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (w.card_eq_of_weight_pos hpos ▸ card_le_card fun _ hv ↦
          (mem_filter.mp hv).2)) hpos.le
  · simp [le_antisymm (not_lt.mp hpos) (w.weight_nonneg e)]

private lemma totalWeight_ofUniform (H : UniformHypergraph r V) : (ofUniform H).totalWeight =
    (#H.edges : ℝ) := by
  simp only [totalWeight, ofUniform, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, mul_one]

private lemma totalWeight_induce_ofUniform (H : UniformHypergraph r V) (U : Finset V) : ((ofUniform
    H).induce U).totalWeight = (#(H.induce U).edges : ℝ) := by
  rw [show (ofUniform H).induce U = ofUniform (H.induce U) by
    ext e; simp only [induce, ofUniform, mem_induce_edges_iff]
    by_cases hU : e ⊆ U <;> by_cases hH : e ∈ H.edges <;> simp [hU, hH], totalWeight_ofUniform]

private lemma codegree_ofUniform (H : UniformHypergraph r V) (T : Finset V) : (ofUniform H).codegree
    T = (H.codegree T : ℝ) := by
  simp only [codegree, ofUniform, UniformHypergraph.codegree_def]
  rw [show (∑ e : Finset V, if T ⊆ e then if e ∈ H.edges then (1 : ℝ) else 0 else 0) = ∑ e ∈
    H.edges.filter (T ⊆ ·), (1 : ℝ) by
    rw [sum_filter, ← sum_subset (subset_univ H.edges)]
    · exact sum_congr rfl fun e he ↦ by by_cases hT : T ⊆ e <;> simp [he, hT]
    · exact fun e _ he ↦ by by_cases hT : T ⊆ e <;> simp [he, hT]]; simp

private lemma phiSum_ofUniform_le {H : UniformHypergraph r V} (hr : 2 ≤ r) (hne : H.edges.Nonempty)
    {B τ : ℝ} (hB : 1 ≤ B) (hτ : 0 < τ) :
    (ofUniform H).phiSum (B * τ) ≤ ((r : ℝ) / B) * (#H.edges : ℝ) * H.codegreeFunction τ := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB; rcases hne with ⟨e₀, he₀⟩
  rcases card_pos.mp (by rw [H.edge_card e₀ he₀]; omega : 0 < #e₀) with ⟨v₀, _⟩
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₀⟩)
  have hEpos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨e₀, he₀⟩)
  have havg_pos : 0 < H.avgDegree := by rw [avgDegree_def]; positivity
  have hcard_eq : (Fintype.card V : ℝ) = (r : ℝ) * (#H.edges : ℝ) / H.avgDegree := (eq_div_iff
    havg_pos.ne').mpr (H.mul_avgDegree_eq (by omega) ⟨e₀, he₀⟩)
  have hsum : (ofUniform H).phiSum (B * τ) ≤ ∑ j ∈ Finset.Icc 2 r, phiWeight r j * (((r : ℝ) / B) *
    (#H.edges : ℝ) * ((H.maxCodegree j : ℝ) / (H.avgDegree * τ ^ (j - 1)))) := by
    rw [phiSum]; refine sum_le_sum fun j hj ↦ ?_
    have hv_le : ∑ v : V, (ofUniform H).vertexMaxCodegree j v ≤
        (Fintype.card V : ℝ) * (H.maxCodegree j : ℝ) :=
      (sum_le_sum fun v _ ↦ (ofUniform H).vertexMaxCodegree_le_of_forall (Nat.cast_nonneg _)
        fun T hT _ ↦ by rw [codegree_ofUniform]; exact_mod_cast H.codegree_le_maxCodegree hT
        ).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
    have hdiv_le : 1 / (B * τ) ^ (j - 1) ≤ (1 / B) * (1 / τ ^ (j - 1)) := by
      rw [mul_pow, one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (le_self_pow₀ hB
        (by rcases mem_Icc.mp hj with ⟨_, _⟩; omega)) (by positivity))
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ((mul_le_mul hdiv_le hv_le
      (sum_nonneg fun v _ ↦ (ofUniform H).vertexMaxCodegree_nonneg j v)
      (by positivity)).trans_eq ?_) (phiWeight_nonneg r j)
    rw [hcard_eq]; field_simp [hBpos.ne', havg_pos.ne', hτ.ne']
  refine hsum.trans_eq ?_
  rw [codegreeFunction_def, mul_left_comm ((r : ℝ) / B * (#H.edges : ℝ)), mul_sum, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by dsimp only [phiWeight]; ring
end Finite
end QGraph

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

private lemma phiWeight_mul_two_pow {r ℓ : ℕ} (hr : 2 ≤ r) : QGraph.phiWeight r ℓ * (2 : ℝ) ^ r =
    QGraph.phiWeight (r + 1) ℓ := by
  have hch : (r + 1).choose 2 - 1 = (r.choose 2 - 1) + r := by
    have := Nat.choose_pos hr; have := choose_two_succ r; omega
  dsimp only [QGraph.phiWeight]; rw [hch, pow_add]; ring

private lemma phiWeight_le_half_succ {r ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓr : ℓ ≤ r) : QGraph.phiWeight r ℓ ≤
    (1 / 2) * QGraph.phiWeight (r + 1) (ℓ + 1) := by
  have hc1 := Nat.choose_pos (h2.trans hℓr); have hc2 := choose_two_succ r
  have hc3 : ℓ.choose 2 = (ℓ - 1).choose 2 + (ℓ - 1) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] using choose_two_succ (ℓ - 1)
  dsimp only [QGraph.phiWeight]; rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
    ← zpow_natCast (2 : ℝ) (r.choose 2 - 1), ← zpow_natCast (2 : ℝ) ((r + 1).choose 2 - 1),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show ((ℓ + 1) - 1 : ℕ) = ℓ by omega]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

private lemma factorial_mul_two_le_pow_choose {r : ℕ} (hr : 2 ≤ r) : ((r - 1).factorial : ℝ) * 2 ≤
    (2 : ℝ) ^ ((r + 1).choose 2 - 1) := by
  suffices hnat : (r - 1).factorial * 2 ≤ 2 ^ ((r + 1).choose 2 - 1) by exact_mod_cast hnat
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hch : (m + 2).choose 2 - 1 = (m + 1) + ((m + 1).choose 2 - 1) := by
      have := Nat.choose_pos (by omega : 2 ≤ m + 1)
      have hcs : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := choose_two_succ (m + 1); omega
    rw [show (m + 1 - 1).factorial * 2 = m * ((m - 1).factorial * 2) by
      rw [Nat.add_sub_cancel, ← Nat.mul_factorial_pred (by omega), mul_assoc], hch, Nat.pow_add]
    exact Nat.mul_le_mul ((Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_right (by omega)
      (by omega))) ih

private structure QScytheState (V : Type*) where
  (act : Finset (Finset V)) (aWeight : Finset V → ℝ) (S W : Finset V) (E2 : Finset (Finset V))

section ScytheStep
variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
private def qActWeight (w : QGraph (r + 1) V) (act : Finset (Finset V)) : ℝ := ∑ e ∈ act, w.weight e

private def qActDeg (w : QGraph (r + 1) V) (act : Finset (Finset V)) (v : V) : ℝ := ∑ e ∈ act, if v
  ∈ e then w.weight e else 0

private def qCodegreeFn (a : Finset V → ℝ) (T : Finset V) : ℝ := ∑ e : Finset V, if T ⊆ e then a e
  else 0

private noncomputable def qPickMaxDeg (hVne : (univ : Finset V).Nonempty) (w : QGraph (r + 1) V)
  (act : Finset (Finset V)) : V := (Finset.exists_max_image univ (qActDeg w act) hVne).choose

private noncomputable def qAddLink (w : QGraph (r + 1) V) (act : Finset (Finset V)) (v : V) (a :
  Finset V → ℝ) (e' : Finset V) : ℝ := a e' + if v ∉ e' ∧ insert v e' ∈ act then w.weight (insert v
  e') else 0

private noncomputable def qCap (r : ℕ) (w : QGraph (r + 1) V) (τ : ℝ) (T : Finset V) : ℝ := (if #T =
  1 then (r : ℝ) else (2 : ℝ) ^ r) * τ * w.codegree T

private noncomputable def qScytheStep (hVne : (univ : Finset V).Nonempty) (w : QGraph (r + 1) V) (D
    : Finset V → ℝ) (X : Finset V) (st : QScytheState V) : QScytheState V := by
  classical
  let v := qPickMaxDeg hVne w st.act
  exact if v ∈ X then
    let a' := qAddLink w st.act v st.aWeight
    ⟨st.act.filter fun e ↦ v ∉ e ∧ ∀ T ∈ e.powerset, 1 ≤ #T → #T ≤ r → qCodegreeFn a' T < D T, a',
      insert v st.S, st.W, st.E2 ∪ st.act.filter (v ∈ ·)⟩
  else ⟨st.act.filter (v ∉ ·), st.aWeight, st.S, insert v st.W, st.E2⟩

private noncomputable def qScytheLoop (hVne : (univ : Finset V).Nonempty) (w : QGraph (r + 1) V) (D
  : Finset V → ℝ) (X : Finset V) : ℕ → QScytheState V → QScytheState V
  | 0, st => st
  | k + 1, st => by
    classical
    exact if 4 * qActWeight w st.act ≤ w.totalWeight then st else qScytheLoop hVne w D X
      k (qScytheStep hVne w D X st)

private lemma qScytheLoop_S_subset (hVne : (univ : Finset V).Nonempty) (w : QGraph (r + 1) V) (D :
  Finset V → ℝ) (X : Finset V) : ∀ (k : ℕ) (st : QScytheState V), st.S ⊆ (qScytheLoop hVne w D X k
  st).S
  | 0, _ => Subset.rfl
  | k + 1, st => by
    classical
    dsimp only [qScytheLoop]; split_ifs
    exacts [Subset.rfl, (by dsimp only [qScytheStep]; split_ifs; exacts [subset_insert _ _,
      Subset.rfl] : st.S ⊆ _).trans (qScytheLoop_S_subset hVne w D X k _)]

private lemma qScytheLoop_congr (hVne : (univ : Finset V).Nonempty) (w : QGraph (r + 1) V) (D :
  Finset V → ℝ) {I T : Finset V} : ∀ (k : ℕ) (st : QScytheState V), (qScytheLoop hVne w D I k st).S
  ⊆ T → T ⊆ I → qScytheLoop hVne w D T k st = qScytheLoop hVne w D I k st
  | 0, _, _, _ => rfl
  | k + 1, st, hST, hTI => by
    classical
    dsimp only [qScytheLoop] at hST ⊢; split_ifs at hST ⊢; · rfl
    · set v := qPickMaxDeg hVne w st.act
      have hiff : v ∈ T ↔ v ∈ I := ⟨fun hv ↦ hTI hv, fun hvI ↦ hST (qScytheLoop_S_subset hVne w D I
        k _ (by dsimp only [qScytheStep]; simp [v, hvI]))⟩
      rw [show qScytheStep hVne w D T st = qScytheStep hVne w D I st by
        dsimp only [qScytheStep]; by_cases hvI : v ∈ I <;> simp [v, hvI, hiff]]
      exact qScytheLoop_congr hVne w D k _ hST hTI

private lemma qActDeg_pickMaxDeg_gt (hVne : (univ : Finset V).Nonempty)
    {w : QGraph (r + 1) V} {act : Finset (Finset V)} (hcard : ∀ e ∈ act, #e = r + 1)
    (hnot : ¬ 4 * qActWeight w act ≤ w.totalWeight) :
    ((r + 1 : ℕ) : ℝ) * w.totalWeight / (4 * (Fintype.card V : ℝ)) < qActDeg w act (qPickMaxDeg hVne
      w act) := by
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
    ⟨hVne.choose⟩)
  have hsum : ((r + 1 : ℕ) : ℝ) * qActWeight w act ≤ (Fintype.card V : ℝ) * qActDeg w act
    (qPickMaxDeg hVne w act) := by
    rw [show ((r + 1 : ℕ) : ℝ) * qActWeight w act = ∑ v : V, qActDeg w act v by
      simp only [qActDeg, qActWeight]; rw [sum_comm, mul_sum]; exact (sum_congr rfl fun e he ↦ by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, hcard e he,
          nsmul_eq_mul]).symm]
    exact (sum_le_sum fun u _ ↦ (Finset.exists_max_image univ (qActDeg w act) hVne).choose_spec.2 u
      (mem_univ u)).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul]; rfl)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [not_le.mp hnot, show (0 : ℝ) < ((r + 1 : ℕ) : ℝ) by positivity]

private lemma qScytheLoop_halted (hVne : (univ : Finset V).Nonempty)
    {w : QGraph (r + 1) V} (hwpos : 0 < w.totalWeight) (D : Finset V → ℝ) (X : Finset V) :
    ∀ (k : ℕ) (st : QScytheState V), (∀ e ∈ st.act, #e = r + 1) → 4 * qActWeight w (qScytheLoop hVne
      w D X k st).act ≤ w.totalWeight ∨ #(qScytheLoop hVne w D X k st).act + k ≤ #st.act
  | 0, _, _ => Or.inr (by simp [qScytheLoop])
  | k + 1, st, hcard => by
    classical
    dsimp only [qScytheLoop]; split_ifs with hhalt; · exact Or.inl hhalt
    · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
        ⟨hVne.choose⟩)
      have hdeg_pos : 0 < qActDeg w st.act (qPickMaxDeg hVne w st.act) := lt_trans (by positivity)
        (qActDeg_pickMaxDeg_gt hVne hcard hhalt)
      obtain ⟨e₀, he₀act, hv₀⟩ : ∃ e ∈ st.act, qPickMaxDeg hVne w st.act ∈ e := by
        by_contra hnone; push Not at hnone
        have hz : qActDeg w st.act (qPickMaxDeg hVne w st.act) = 0 := sum_eq_zero fun e he ↦
          ite_eq_right_iff.mpr fun hve ↦ absurd hve (hnone e he)
        linarith
      have hsub : (qScytheStep hVne w D X st).act ⊆ st.act := by
        dsimp only [qScytheStep]; split_ifs <;> exact filter_subset _ _
      have hnotmem : e₀ ∉ (qScytheStep hVne w D X st).act := by
        dsimp only [qScytheStep]; split_ifs <;> simp [hv₀]
      have hlt : #(qScytheStep hVne w D X st).act < #st.act := card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hnotmem (hEq ▸ he₀act)⟩)
      exact (qScytheLoop_halted hVne hwpos D X k _ fun e he ↦ hcard e (hsub he)).elim Or.inl fun h2
        ↦ Or.inr (by omega)

private lemma qCodegreeFn_addLink_eq (w : QGraph (r + 1) V) (act : Finset (Finset V)) (v : V) (a :
    Finset V → ℝ) (T : Finset V) : qCodegreeFn (qAddLink w act v a) T = qCodegreeFn a T + if v ∈ T
    then 0 else ∑ e ∈ act, if insert v T ⊆ e then w.weight e else 0 := by
  rw [show qCodegreeFn (qAddLink w act v a) T = qCodegreeFn a T + ∑ e' : Finset V, if T ⊆ e' then if
    v ∉ e' ∧ insert v e' ∈ act then w.weight (insert v e') else 0 else 0 by
    simp only [qCodegreeFn, qAddLink, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]; congr 1; split_ifs with hvT
  · exact sum_eq_zero fun _ _ ↦ by split_ifs with hTe hc; exacts [absurd (hTe hvT) hc.1, rfl, rfl]
  · rw [show (∑ e' : Finset V, if T ⊆ e' then if v ∉ e' ∧ insert v e' ∈ act then w.weight (insert v
      e') else 0 else 0) = ∑ e' ∈ univ.filter (fun e' : Finset V ↦ T ⊆ e' ∧ v ∉ e' ∧ insert v e' ∈
      act), w.weight (insert v e') by
      rw [sum_filter]; exact sum_congr rfl fun e' _ ↦ by
        by_cases h1 : T ⊆ e' <;> by_cases h2 : v ∉ e' ∧ insert v e' ∈ act <;> simp [h1, h2],
      ← sum_filter]
    exact sum_bij (fun e' _ ↦ insert v e') (fun _ he' ↦ mem_filter.mpr ⟨(mem_filter.mp he').2.2.2,
      insert_subset_insert v (mem_filter.mp he').2.1⟩) (fun _ h₁ _ h₂ hEq ↦ by
        have := congrArg (·.erase v) hEq
        rwa [erase_insert (mem_filter.mp h₁).2.2.1, erase_insert (mem_filter.mp h₂).2.2.1] at this)
      (fun e he ↦ let ⟨_, hsub⟩ := mem_filter.mp he; have hve := hsub (mem_insert_self v T)
        ⟨e.erase v, mem_filter.mpr ⟨mem_univ _, fun x hx ↦ mem_erase.mpr ⟨fun hxv ↦ hvT (hxv ▸ hx),
          hsub (mem_insert_of_mem hx)⟩, notMem_erase v e, by rwa [insert_erase hve]⟩,
          insert_erase hve⟩) fun _ _ ↦ rfl

private lemma sum_qAddLink_eq (w : QGraph (r + 1) V) (act : Finset (Finset V)) (v : V) (a : Finset V
    → ℝ) : ∑ e' : Finset V, qAddLink w act v a e' = (∑ e' : Finset V, a e') + qActDeg w act v := by
  simpa [qCodegreeFn, qActDeg] using qCodegreeFn_addLink_eq w act v a ∅

private structure QScytheInv (w : QGraph (r + 1) V) (supp : Finset (Finset V))
    (τ : ℝ) (st : QScytheState V) : Prop where
  (act_sub : st.act ⊆ supp) (a_nonneg : ∀ e', 0 ≤ st.aWeight e')
  (a_card : ∀ e', #e' ≠ r → st.aWeight e' = 0)
  act_unsat : ∀ e ∈ st.act, ∀ T ⊆ e, 1 ≤ #T → #T ≤ r → qCodegreeFn st.aWeight T < qCap r w τ T
  a_codeg : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ → ∀ u ∈ T,
    qCodegreeFn st.aWeight T ≤ qCap r w τ T + w.vertexMaxCodegree (ℓ + 1) u
  (S_disj : ∀ v ∈ st.S, ∀ e ∈ st.act, v ∉ e)
  S_card_le : (#st.S : ℝ) * (((r + 1 : ℕ) : ℝ) * w.totalWeight / (4 * (Fintype.card V : ℝ))) ≤
    ∑ e' : Finset V, st.aWeight e'
  (E2_disj : Disjoint st.E2 st.act) (E2_sub : st.E2 ⊆ supp)
  E2_sum : ∑ e ∈ st.E2, w.weight e = ∑ e' : Finset V, st.aWeight e'
  removed : ∀ e ∈ supp, e ∉ st.act → (∃ u ∈ e, u ∈ st.W) ∨ e ∈ st.E2 ∨
    (∃ T ⊆ e, 1 ≤ #T ∧ #T ≤ r ∧ qCap r w τ T ≤ qCodegreeFn st.aWeight T)

private lemma qScytheInv_init (hr : 1 ≤ r) {w : QGraph (r + 1) V} {supp : Finset (Finset V)} {τ : ℝ}
    (hτ0 : 0 < τ) (hsupp : ∀ e, e ∈ supp ↔ 0 < w.weight e) :
    QScytheInv w supp τ ⟨supp, fun _ ↦ 0, ∅, ∅, ∅⟩ :=
  { act_sub := Subset.rfl, a_nonneg := fun _ ↦ le_rfl, a_card := fun _ _ ↦ rfl,
    act_unsat := fun e he T hTe _ _ ↦ by
      have hc : 0 < w.codegree T := lt_of_lt_of_le ((hsupp e).mp he) (w.weight_le_codegree hTe)
      simp only [qCodegreeFn, ite_self, sum_const_zero]; dsimp only [qCap]
      have : 0 < (if #T = 1 then (r : ℝ) else (2 : ℝ) ^ r) := by
        split_ifs; exacts [Nat.cast_pos.mpr hr, by positivity]
      positivity,
    a_codeg := fun _ _ _ T _ u _ ↦ by
      simp only [qCodegreeFn, ite_self, sum_const_zero]; dsimp only [qCap]
      exact add_nonneg (mul_nonneg (mul_nonneg (by split_ifs <;> positivity) hτ0.le)
        (w.codegree_nonneg T)) (w.vertexMaxCodegree_nonneg _ u),
    S_disj := fun _ hv ↦ absurd hv (notMem_empty _), S_card_le := by simp,
    E2_disj := disjoint_empty_left _, E2_sub := empty_subset _, E2_sum := by simp,
    removed := fun _ he hne ↦ absurd he hne }

private lemma qScytheInv_step (hVne : (univ : Finset V).Nonempty) {w : QGraph (r + 1) V}
    {supp : Finset (Finset V)} {τ : ℝ} (hwpos : 0 < w.totalWeight)
    (hsupp : ∀ e, e ∈ supp ↔ 0 < w.weight e) (X : Finset V) {st : QScytheState V}
    (hinv : QScytheInv w supp τ st) (hnot : ¬ 4 * qActWeight w st.act ≤ w.totalWeight) :
    QScytheInv w supp τ (qScytheStep hVne w (qCap r w τ) X st) := by
  classical
  set D : Finset V → ℝ := qCap r w τ; set v := qPickMaxDeg hVne w st.act
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hVne.choose⟩)
  have hcard_act : ∀ e ∈ st.act, #e = r + 1 := fun e he ↦
    w.card_eq_of_weight_pos ((hsupp e).mp (hinv.act_sub he))
  have hdeg_gt := qActDeg_pickMaxDeg_gt hVne hcard_act hnot
  dsimp only [qScytheStep]; split_ifs with hvX
  · set a' := qAddLink w st.act v st.aWeight
    have ha_le : ∀ e', st.aWeight e' ≤ a' e' := fun e' ↦ by
      dsimp only [a', qAddLink]; linarith [show 0 ≤ if v ∉ e' ∧ insert v e' ∈ st.act
        then w.weight (insert v e') else 0 by split_ifs; exacts [w.weight_nonneg _, le_rfl]]
    have hcodeg_mono : ∀ T, qCodegreeFn st.aWeight T ≤ qCodegreeFn a' T := fun T ↦
      sum_le_sum fun e' _ ↦ by split_ifs; exacts [ha_le e', le_rfl]
    have hvnotS : v ∉ st.S := fun hvS ↦ by
      have hz : qActDeg w st.act v = 0 := sum_eq_zero fun e he ↦ ite_eq_right_iff.mpr fun hve ↦
        absurd hve (hinv.S_disj v hvS e he)
      linarith [lt_trans (by positivity) hdeg_gt]
    refine {
      act_sub := (filter_subset _ _).trans hinv.act_sub,
      a_nonneg := fun e' ↦ (hinv.a_nonneg e').trans (ha_le e'),
      a_card := fun e' hne ↦ by
        dsimp only [a', qAddLink]; rw [hinv.a_card e' hne, zero_add]
        refine ite_eq_right_iff.mpr fun ⟨hvnot, hins⟩ ↦ absurd ?_ hne
        have := hcard_act (insert v e') hins; rw [card_insert_of_notMem hvnot] at this; omega,
      act_unsat := fun _ he T hTe h1 h2 ↦ (mem_filter.mp he).2.2 T (mem_powerset.mpr hTe) h1 h2,
      a_codeg := fun ℓ h1 h2 T hT u huT ↦ by
        rw [qCodegreeFn_addLink_eq]; by_cases hsat : D T ≤ qCodegreeFn st.aWeight T
        · rw [show (if v ∈ T then (0 : ℝ) else ∑ e ∈ st.act, if insert v T ⊆ e then w.weight e
            else 0) = 0 by
            split_ifs with hvT; exacts [rfl, sum_eq_zero fun e heact ↦ ite_eq_right_iff.mpr
              fun hins ↦ by
                linarith [hinv.act_unsat e heact T ((subset_insert v T).trans hins)
                  (hT ▸ h1) (hT ▸ h2)]], add_zero]
          exact hinv.a_codeg ℓ h1 h2 T hT u huT
        · push Not at hsat; split_ifs with hvT
          · rw [add_zero]; linarith [w.vertexMaxCodegree_nonneg (ℓ + 1) u]
          · linarith [show (∑ e ∈ st.act, if insert v T ⊆ e then w.weight e else 0) ≤
              w.codegree (insert v T) from sum_le_univ_sum_of_nonneg fun e ↦ by
                split_ifs; exacts [w.weight_nonneg e, le_rfl], w.codegree_le_vertexMaxCodegree
              (by rw [card_insert_of_notMem hvT, hT] : #(insert v T) = ℓ + 1)
              (mem_insert_of_mem huT)],
      S_disj := fun u hu e he ↦ (mem_insert.mp hu).elim (fun h ↦ h ▸ (mem_filter.mp he).2.1)
        fun huS ↦ hinv.S_disj u huS e (mem_filter.mp he).1,
      S_card_le := by
        rw [sum_qAddLink_eq, card_insert_of_notMem hvnotS, Nat.cast_add_one, add_one_mul]
        linarith [hinv.S_card_le],
      E2_disj := Finset.disjoint_left.mpr fun e heE heact ↦ (mem_union.mp heE).elim
        (fun h1 ↦ Finset.disjoint_left.mp hinv.E2_disj h1 (mem_filter.mp heact).1)
        fun h2 ↦ (mem_filter.mp heact).2.1 (mem_filter.mp h2).2,
      E2_sub := union_subset hinv.E2_sub ((filter_subset _ _).trans hinv.act_sub),
      E2_sum := by
        rw [sum_union (hinv.E2_disj.mono_right (filter_subset _ _)), hinv.E2_sum,
          sum_qAddLink_eq, qActDeg, sum_filter],
      removed := fun e hesupp henot ↦ by
        by_cases heact : e ∈ st.act
        · by_cases hve : v ∈ e
          · exact Or.inr (Or.inl (mem_union_right _ (mem_filter.mpr ⟨heact, hve⟩)))
          · have hfail : ¬ ∀ T ∈ e.powerset, 1 ≤ #T → #T ≤ r → qCodegreeFn a' T < D T := fun hall ↦
              henot (mem_filter.mpr ⟨heact, hve, hall⟩)
            push Not at hfail; rcases hfail with ⟨T, hTe, h1, h2, hge⟩
            exact Or.inr (Or.inr ⟨T, mem_powerset.mp hTe, h1, h2, hge⟩)
        · exact (hinv.removed e hesupp heact).elim Or.inl fun h ↦ h.elim
            (fun hE2 ↦ Or.inr (Or.inl (mem_union_left _ hE2))) fun ⟨T, hTe, h1, h2, hge⟩ ↦
              Or.inr (Or.inr ⟨T, hTe, h1, h2, hge.trans (hcodeg_mono T)⟩) }
  · refine {
      act_sub := (filter_subset _ _).trans hinv.act_sub,
      a_nonneg := hinv.a_nonneg,
      a_card := hinv.a_card,
      act_unsat := fun e he ↦ hinv.act_unsat e (mem_filter.mp he).1,
      a_codeg := hinv.a_codeg,
      S_disj := fun u hu e he ↦ hinv.S_disj u hu e (mem_filter.mp he).1,
      S_card_le := hinv.S_card_le,
      E2_disj := hinv.E2_disj.mono_right (filter_subset _ _),
      E2_sub := hinv.E2_sub,
      E2_sum := hinv.E2_sum,
      removed := fun e hesupp henot ↦ by
        by_cases heact : e ∈ st.act
        · exact Or.inl ⟨v, by by_contra hvnot; exact henot (mem_filter.mpr ⟨heact, hvnot⟩),
            mem_insert_self v st.W⟩
        · exact (hinv.removed e hesupp heact).elim (fun ⟨u, hue, huW⟩ ↦ Or.inl ⟨u, hue,
            mem_insert_of_mem huW⟩) Or.inr }

private lemma qScytheInv_loop (hVne : (univ : Finset V).Nonempty) {w : QGraph (r + 1) V}
    {supp : Finset (Finset V)} {τ : ℝ} (hwpos : 0 < w.totalWeight)
    (hsupp : ∀ e, e ∈ supp ↔ 0 < w.weight e) (X : Finset V) : ∀ (k : ℕ) (st : QScytheState V),
    QScytheInv w supp τ st → QScytheInv w supp τ (qScytheLoop hVne w (qCap r w τ) X k st)
  | 0, _, hinv => hinv
  | k + 1, st, hinv => by
    classical
    dsimp only [qScytheLoop]; split_ifs with hhalt
    exacts [hinv, qScytheInv_loop hVne hwpos hsupp X k _
      (qScytheInv_step hVne hwpos hsupp X hinv hhalt)]

private structure QScytheIndepInv (w : QGraph (r + 1) V) (I : Finset V)
    (st : QScytheState V) : Prop where
  (S_sub : st.S ⊆ I) (W_disj : Disjoint st.W I) (a_indep : ∀ e', 0 < st.aWeight e' → ¬ e' ⊆ I)

private lemma qScytheIndepInv_loop (hVne : (univ : Finset V).Nonempty) {w : QGraph (r + 1) V}
    (D : Finset V → ℝ) {I : Finset V} (hI : w.IsStrongIndep I) : ∀ (k : ℕ) (st : QScytheState V),
    (∀ e', 0 ≤ st.aWeight e') → QScytheIndepInv w I st →
      QScytheIndepInv w I (qScytheLoop hVne w D I k st)
  | 0, _, _, hind => hind
  | k + 1, st, ha_nn, hind => by
    classical
    dsimp only [qScytheLoop]; split_ifs; · exact hind
    · set v := qPickMaxDeg hVne w st.act
      refine qScytheIndepInv_loop hVne D hI k _ (fun e' ↦ by
        dsimp only [qScytheStep]; split_ifs; exacts [add_nonneg (ha_nn e')
          (by split_ifs; exacts [w.weight_nonneg _, le_rfl]), ha_nn e']) ?_
      dsimp only [qScytheStep]; split_ifs with hvI
      · refine ⟨insert_subset hvI hind.S_sub, hind.W_disj, fun e' hpos he'I ↦ ?_⟩
        dsimp only [qAddLink] at hpos; by_cases hold : 0 < st.aWeight e'
        · exact hind.a_indep e' hold he'I
        · rw [le_antisymm (not_lt.mp hold) (ha_nn e'), zero_add] at hpos; split_ifs at hpos
          exacts [hI (insert v e') hpos (insert_subset hvI he'I), absurd hpos (lt_irrefl 0)]
      · exact ⟨hind.S_sub, Finset.disjoint_insert_left.mpr ⟨hvI, hind.W_disj⟩, hind.a_indep⟩

private lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (s : Finset ι) (g : ι → Finset α) : ∑ x ∈ s.biUnion g, f x ≤ ∑ i ∈ s, ∑ x ∈ g i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    linarith [sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f),
      sum_nonneg fun x (_ : x ∈ g a ∩ s.biUnion g) ↦ hf x]

private lemma qScythe_card_S_le (hr : 1 ≤ r) {w : QGraph (r + 1) V} {supp : Finset (Finset V)}
    {τ : ℝ} (hτ0 : 0 < τ) (hwpos : 0 < w.totalWeight) (hVpos : (0 : ℝ) < (Fintype.card V : ℝ))
    (hphi : w.phiSum τ ≤ w.totalWeight) {st : QScytheState V} (hinv : QScytheInv w supp τ st) :
    (#st.S : ℝ) ≤ 6 * τ * (Fintype.card V : ℝ) := by
  let aHyp : QGraph r V := ⟨st.aWeight, hinv.a_nonneg, hinv.a_card⟩
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hvm2 : ∑ u : V, w.vertexMaxCodegree 2 u ≤ τ * w.totalWeight :=
    (w.sum_vertexMaxCodegree_two_le hr hτ0).trans <| (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hτ0.le (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by norm_num)))
    (w.phiSum_nonneg hτ0.le)).trans (mul_le_mul_of_nonneg_left hphi hτ0.le)
  have h1 : ∑ u : V, aHyp.codegree {u} ≤ ∑ u : V, ((r : ℝ) * τ * w.codegree {u} +
    w.vertexMaxCodegree 2 u) := sum_le_sum fun u _ ↦ by
    simpa [aHyp, QGraph.codegree, qCodegreeFn, qCap, card_singleton] using hinv.a_codeg 1 le_rfl hr
      {u} (card_singleton u) u (mem_singleton_self u)
  rw [aHyp.sum_codegree_singleton, sum_add_distrib, ← mul_sum, w.sum_codegree_singleton] at h1
  push_cast at h1; have ha_le : aHyp.totalWeight ≤ ((r : ℝ) + 2) * τ * w.totalWeight :=
    le_of_mul_le_mul_left (a := (r : ℝ))
    (by nlinarith [show (0 : ℝ) ≤ τ * w.totalWeight by positivity]) (by positivity)
  have hS := mul_le_mul_of_nonneg_right (hinv.S_card_le.trans ha_le)
    (by positivity : 0 ≤ 4 * (Fintype.card V : ℝ))
  rw [show (#st.S : ℝ) * (((r + 1 : ℕ) : ℝ) * w.totalWeight / (4 * (Fintype.card V : ℝ))) * (4 *
    (Fintype.card V : ℝ)) = (#st.S : ℝ) * (((r + 1 : ℕ) : ℝ) * w.totalWeight) by
    field_simp [hVpos.ne']] at hS
  have hcoef : 4 * ((r : ℝ) + 2) ≤ 6 * ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact le_of_mul_le_mul_right (a := ((r + 1 : ℕ) : ℝ) * w.totalWeight)
    (by nlinarith [show (0 : ℝ) ≤ τ * (Fintype.card V : ℝ) * w.totalWeight by positivity])
    (by positivity)

private lemma qScythe_loss_bound (hr : 1 ≤ r) {w : QGraph (r + 1) V} {supp : Finset (Finset V)}
    {τ : ℝ} (hτ0 : 0 < τ) (hτhalf : τ ≤ 1 / 2) (hsupp : ∀ e, e ∈ supp ↔ 0 < w.weight e)
    {st : QScytheState V} (hinv : QScytheInv w supp τ st)
    (hhalt : 4 * qActWeight w st.act ≤ w.totalWeight) : (3 / 4) * w.totalWeight ≤
    (∑ e ∈ supp.filter (fun e ↦ ∃ u ∈ e, u ∈ st.W), w.weight e) +
      (5 / (2 * τ)) * (∑ e' : Finset V, st.aWeight e') := by
  classical
  let aHyp : QGraph r V := ⟨st.aWeight, hinv.a_nonneg, hinv.a_card⟩
  have hsupp_sum : ∑ e ∈ supp, w.weight e = w.totalWeight := by
    rw [QGraph.totalWeight, ← sum_subset (subset_univ supp)]
    exact fun e _ henot ↦ le_antisymm (not_lt.mp (mt (hsupp e).mpr henot)) (w.weight_nonneg e)
  have hrem : (3 / 4) * w.totalWeight ≤ ∑ e ∈ supp \ st.act, w.weight e := by
    linarith [show (∑ e ∈ supp \ st.act, w.weight e) + qActWeight w st.act = w.totalWeight by
      rw [qActWeight, sum_sdiff hinv.act_sub, hsupp_sum]]
  let A₁ := supp.filter fun e ↦ ∃ u ∈ e, u ∈ st.W
  let Sat : ℕ → Finset (Finset V) := fun ℓ ↦ ((univ : Finset V).powersetCard ℓ).filter fun T ↦ qCap
    r w τ T ≤ aHyp.codegree T
  let A₃ := (Icc 1 r).biUnion fun ℓ ↦ (Sat ℓ).biUnion fun T ↦ supp.filter (T ⊆ ·)
  have hcov : supp \ st.act ⊆ A₁ ∪ (st.E2 ∪ A₃) := fun e he ↦ by
    rcases mem_sdiff.mp he with ⟨hesupp, henot⟩
    exact (hinv.removed e hesupp henot).elim (fun hW ↦ mem_union_left _ (mem_filter.mpr ⟨hesupp,
      hW⟩)) fun h ↦ h.elim (fun hE2 ↦ mem_union_right _ (mem_union_left _ hE2)) fun ⟨T, hTe, h1, h2,
      hge⟩ ↦ mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨#T, mem_Icc.mpr ⟨h1, h2⟩,
      mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ T, rfl⟩, hge⟩,
      mem_filter.mpr ⟨hesupp, hTe⟩⟩⟩))
  have hstep1 : ∑ e ∈ supp \ st.act, w.weight e ≤ (∑ e ∈ A₁, w.weight e) + (∑ e ∈ st.E2, w.weight e)
    + ∑ ℓ ∈ Icc 1 r, ∑ T ∈ Sat ℓ, ∑ e ∈ supp.filter (T ⊆ ·), w.weight e := by
    linarith [sum_le_sum_of_subset_of_nonneg hcov fun e _ _ ↦ w.weight_nonneg e, sum_union_inter (s₁
      := A₁) (s₂ := st.E2 ∪ A₃) (f := w.weight), sum_union_inter (s₁ := st.E2) (s₂ := A₃) (f :=
      w.weight), sum_nonneg fun e (_ : e ∈ A₁ ∩ (st.E2 ∪ A₃)) ↦ w.weight_nonneg e, sum_nonneg fun e
      (_ : e ∈ st.E2 ∩ A₃) ↦ w.weight_nonneg e, (sum_biUnion_le_nonneg w.weight_nonneg _ _).trans <|
      sum_le_sum fun (ℓ : ℕ) (_ : ℓ ∈ Icc 1 r) ↦ sum_biUnion_le_nonneg w.weight_nonneg (Sat ℓ) fun T
      ↦ supp.filter (T ⊆ ·)]
  have hterm3 : ∑ ℓ ∈ Icc 1 r, ∑ T ∈ Sat ℓ, ∑ e ∈ supp.filter (T ⊆ ·), w.weight e ≤ (2 / τ) *
    aHyp.totalWeight := by
    refine (sum_le_sum (g := fun ℓ ↦ ((r.choose ℓ : ℝ) / ((if ℓ = 1 then (r : ℝ) else (2 : ℝ) ^ r) *
      τ)) * aHyp.totalWeight) fun ℓ _ ↦ ?_).trans ?_
    · set β : ℝ := if ℓ = 1 then (r : ℝ) else (2 : ℝ) ^ r
      have hβ_pos : 0 < β := by
        dsimp only [β]; split_ifs; exacts [Nat.cast_pos.mpr hr, by positivity]
      refine (sum_le_sum (g := fun T ↦ aHyp.codegree T / (β * τ)) fun T hT ↦ ?_).trans ?_
      · have hsat : β * τ * w.codegree T ≤ aHyp.codegree T := by
          simpa [qCap, (mem_powersetCard.mp (mem_filter.mp hT).1).2, β] using (mem_filter.mp hT).2
        have hleT : ∑ e ∈ supp.filter (T ⊆ ·), w.weight e ≤ w.codegree T := by
          rw [sum_filter]; exact sum_le_univ_sum_of_nonneg (s := supp) fun e ↦ by
            split_ifs; exacts [w.weight_nonneg e, le_rfl]
        exact hleT.trans ((le_div_iff₀ (mul_pos hβ_pos hτ0)).mpr (by linarith))
      · simp only [div_eq_mul_inv, ← sum_mul]; exact (mul_le_mul_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ ↦ aHyp.codegree_nonneg T)
          (by positivity)).trans_eq (by rw [aHyp.sum_codegree_powersetCard ℓ]; ring)
    · rw [← sum_mul, ← add_sum_erase _ _ (mem_Icc.mpr ⟨le_rfl, hr⟩)]
      refine (mul_le_mul_of_nonneg_right (add_le_add (b := 1 / τ) (d := 1 / τ) ?_ ?_)
        aHyp.totalWeight_nonneg).trans_eq (by ring)
      · simp only [↓reduceIte, Nat.choose_one_right]
        exact le_of_eq (by field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0), hτ0.ne'])
      · rw [sum_congr rfl fun ℓ hℓ ↦ by
            rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (ne_of_mem_erase hℓ)],
          show ∑ ℓ ∈ (Icc 1 r).erase 1, (r.choose ℓ : ℝ) / ((2 : ℝ) ^ r * τ) =
              (∑ ℓ ∈ (Icc 1 r).erase 1, (r.choose ℓ : ℝ)) / ((2 : ℝ) ^ r * τ) by
            simp only [div_eq_mul_inv, sum_mul]]
        have hcast : ∑ ℓ ∈ (Icc 1 r).erase 1, (r.choose ℓ : ℝ) ≤ (2 : ℝ) ^ r := by
          exact_mod_cast (sum_le_sum_of_subset fun ℓ hℓ ↦ mem_range.mpr (Nat.lt_succ_of_le
            (mem_Icc.mp (mem_of_mem_erase hℓ)).2)).trans_eq (Nat.sum_range_choose r)
        exact (div_le_div_of_nonneg_right hcast (by positivity)).trans_eq
          (by field_simp [show (2 : ℝ) ^ r ≠ 0 by positivity])
  have hE2_le : ∑ e ∈ st.E2, w.weight e ≤ (1 / (2 * τ)) * aHyp.totalWeight := hinv.E2_sum ▸
    le_mul_of_one_le_left aHyp.totalWeight_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  change (3 / 4) * w.totalWeight ≤ (∑ e ∈ A₁, w.weight e) + (5 / (2 * τ)) * aHyp.totalWeight
  linarith [show (1 / (2 * τ)) * aHyp.totalWeight + (2 / τ) * aHyp.totalWeight = (5 / (2 * τ)) *
    aHyp.totalWeight by field_simp [hτ0.ne']; ring]

private lemma qScythe_a_phiSum_le {w : QGraph (r + 1) V} {supp : Finset (Finset V)}
    {τ : ℝ} (hτ0 : 0 < τ) {st : QScytheState V} (hinv : QScytheInv w supp τ st) :
    (⟨st.aWeight, hinv.a_nonneg, hinv.a_card⟩ : QGraph r V).phiSum τ ≤ (3 / 2) * τ * w.phiSum τ :=
      by
  let aHyp : QGraph r V := ⟨st.aWeight, hinv.a_nonneg, hinv.a_card⟩; by_cases hr2 : r < 2
  · rw [show aHyp.phiSum τ = 0 by simp [QGraph.phiSum, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ r)]]
    exact mul_nonneg (by positivity) (w.phiSum_nonneg hτ0.le)
  · push Not at hr2
    have hnn : ∀ j ∈ Icc 2 (r + 1), 0 ≤ QGraph.phiWeight (r + 1) j * (1 / τ ^ (j - 1)) * ∑ u : V,
      w.vertexMaxCodegree j u := fun j _ ↦ mul_nonneg (mul_nonneg (QGraph.phiWeight_nonneg _ _)
      (by positivity)) (sum_nonneg fun u _ ↦ w.vertexMaxCodegree_nonneg j u)
    have hsplit : aHyp.phiSum τ ≤ (∑ ℓ ∈ Icc 2 r, QGraph.phiWeight r ℓ * (1 / τ ^ (ℓ - 1)) * ((2 :
      ℝ) ^ r * τ * ∑ u : V, w.vertexMaxCodegree ℓ u)) + ∑ ℓ ∈ Icc 2 r, QGraph.phiWeight r ℓ * (1 / τ
      ^ (ℓ - 1)) * ∑ u : V, w.vertexMaxCodegree (ℓ + 1) u := by
      rw [QGraph.phiSum, ← sum_add_distrib]; refine sum_le_sum fun ℓ hℓ ↦ ?_
      rcases mem_Icc.mp hℓ with ⟨h2, hlr⟩
      have hu : ∑ u : V, aHyp.vertexMaxCodegree ℓ u ≤ (2 : ℝ) ^ r * τ * (∑ u : V,
        w.vertexMaxCodegree ℓ u) + ∑ u : V, w.vertexMaxCodegree (ℓ + 1) u := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun u _ ↦ aHyp.vertexMaxCodegree_le_of_forall (add_nonneg (mul_nonneg
          (by positivity) (w.vertexMaxCodegree_nonneg ℓ u)) (w.vertexMaxCodegree_nonneg (ℓ + 1) u))
          fun T hT huT ↦ ?_
        have hc := hinv.a_codeg ℓ (by omega) hlr T hT u huT
        change aHyp.codegree T ≤ qCap r w τ T + w.vertexMaxCodegree (ℓ + 1) u at hc
        rw [show qCap r w τ T = (2 : ℝ) ^ r * τ * w.codegree T by
          dsimp only [qCap]; rw [hT, ite_eq_right_iff.mpr (by omega)]] at hc
        nlinarith [w.codegree_le_vertexMaxCodegree hT huT, show (0 : ℝ) ≤ (2 : ℝ) ^ r * τ by
          positivity]
      exact (mul_le_mul_of_nonneg_left hu (mul_nonneg (QGraph.phiWeight_nonneg r ℓ)
        (by positivity))).trans_eq (by ring)
    have hterm1 : ∑ ℓ ∈ Icc 2 r, QGraph.phiWeight r ℓ * (1 / τ ^ (ℓ - 1)) * ((2 : ℝ) ^ r * τ * ∑ u :
      V, w.vertexMaxCodegree ℓ u) ≤ τ * w.phiSum τ := by
      rw [QGraph.phiSum, mul_sum]
      exact (sum_le_sum fun ℓ _ ↦ le_of_eq (by rw [← phiWeight_mul_two_pow hr2]; ring)).trans
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.le_succ r)) fun j hj _ ↦
        mul_nonneg hτ0.le (hnn j hj))
    have hterm2 : ∑ ℓ ∈ Icc 2 r, QGraph.phiWeight r ℓ * (1 / τ ^ (ℓ - 1)) * ∑ u : V,
      w.vertexMaxCodegree (ℓ + 1) u ≤ (1 / 2) * τ * w.phiSum τ := by
      refine (sum_le_sum (g := fun ℓ ↦ ((1 / 2) * τ) * (QGraph.phiWeight (r + 1) (ℓ + 1) * (1 / τ ^
        ((ℓ + 1) - 1)) * ∑ u : V, w.vertexMaxCodegree (ℓ + 1) u)) fun ℓ hℓ ↦ ?_).trans ?_
      · rcases mem_Icc.mp hℓ with ⟨h2, hlr⟩
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (phiWeight_le_half_succ h2
          hlr) (by positivity)) (sum_nonneg fun u _ ↦ w.vertexMaxCodegree_nonneg _ u)).trans_eq ?_
        rw [show (ℓ + 1) - 1 = ℓ by omega,
          show τ ^ ℓ = τ * τ ^ (ℓ - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
        field_simp [hτ0.ne']
      · rw [sum_bij (t := Icc 3 (r + 1))
          (g := fun j ↦ ((1 / 2) * τ) * (QGraph.phiWeight (r + 1) j * (1 / τ ^ (j - 1)) *
            ∑ u : V, w.vertexMaxCodegree j u)) (fun ℓ _ ↦ ℓ + 1)
          (fun ℓ hℓ ↦ by rcases mem_Icc.mp hℓ with ⟨_, _⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ by rcases mem_Icc.mp hj with ⟨_, _⟩; exact ⟨j - 1,
            mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ ↦ rfl), QGraph.phiSum, mul_sum]
        exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by omega)) fun j hj _ ↦
          mul_nonneg (by positivity) (hnn j hj)
    linarith

private lemma qScythe_case1_weight {w : QGraph (r + 1) V} {supp : Finset (Finset V)} (W : Finset V)
    (hcase1 : w.totalWeight / 4 ≤ ∑ e ∈ supp.filter (fun e ↦ ∃ u ∈ e, u ∈ W), w.weight e) :
    (w.induce (univ \ W)).totalWeight ≤ (3 / 4) * w.totalWeight := by
  have hle : ∑ e ∈ supp.filter (fun e ↦ ∃ u ∈ e, u ∈ W), w.weight e ≤ w.totalWeight - (w.induce
    (univ \ W)).totalWeight := by
    rw [QGraph.totalWeight, QGraph.totalWeight, ← sum_sub_distrib, sum_congr rfl fun e _ ↦
      w.weight_sub_induce (univ \ W) e]
    refine (sum_le_sum fun e he ↦ ?_).trans (sum_le_univ_sum_of_nonneg fun e ↦ by
      by_cases hC : e ⊆ univ \ W <;> simp [hC, w.weight_nonneg e])
    rcases (mem_filter.mp he).2 with ⟨u, hue, huW⟩
    by_cases hsub : e ⊆ univ \ W; exacts [absurd huW (mem_sdiff.mp (hsub hue)).2, by simp [hsub]]
  linarith
end ScytheStep
private def HasTelescopingStep {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (w : QGraph m V) (τ :
  ℝ) : Prop := ∃ f g : Finset V → Finset V, ∀ I : Finset V, w.IsStrongIndep I → f I ⊆ I ∧ (#(f I) :
  ℝ) ≤ 6 * ((m - 1 : ℕ) : ℝ) * τ * (Fintype.card V : ℝ) ∧ I ⊆ g I ∧ w.totalWeight ≤ (5 : ℝ) ^ (m -
  1) * ((m - 1).factorial : ℝ) * (∑ v ∈ univ \ g I, w.codegree {v}) + (10 : ℝ) ^ (m - 1) * w.phiSum
  τ ∧ (∀ T : Finset V, f I ⊆ T → T ⊆ I → f T = f I ∧ g T = g I)

private lemma exists_telescoping_step_one.{u} : ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (w : QGraph 1 V) {τ : ℝ}, 0 < τ → τ ≤ 1 / 2 → (10 : ℝ) ^ (1 - 1) * w.phiSum τ ≤ w.totalWeight →
    HasTelescopingStep w τ := by
  intro V _ _ w τ _ _ _
  classical
  let g₀ : Finset V := univ.filter fun v : V ↦ w.weight {v} = 0
  refine ⟨fun _ ↦ ∅, fun _ ↦ g₀, fun I hI ↦ ⟨empty_subset I, by simp,
    fun v hv ↦ mem_filter.mpr ⟨mem_univ v, by
      by_contra hne
      exact hI {v} (lt_of_le_of_ne (w.weight_nonneg {v}) (Ne.symm hne))
        (singleton_subset_iff.mpr hv)⟩, ?_, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩⟩
  have hzero : (w.induce g₀).totalWeight = 0 := sum_eq_zero fun e _ ↦ by
    dsimp only [QGraph.induce]; split_ifs with hsub; swap; · rfl
    by_cases he1 : #e = 1
    · rcases card_eq_one.mp he1 with ⟨v, rfl⟩
      exact (mem_filter.mp (hsub (mem_singleton_self v))).2
    · exact w.weight_eq_zero_of_card_ne e he1
  have hsub := w.totalWeight_sub_induce_le_sum_codegree g₀
  rw [hzero, sub_zero] at hsub; simpa [w.phiSum_one τ] using hsub

private lemma telescoping_combine {r : ℕ} (hr : 1 ≤ r) {τ W A Sa Sw Pa Pw : ℝ} (hτ0 : 0 < τ)
    (hPw : 0 ≤ Pw) (hr1_z : r = 1 → Pa = 0) (hw_le : W ≤ (5 / τ) * A)
    (ha_tele : A ≤ (5 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ) * Sa + (10 : ℝ) ^ (r - 1) * Pa)
    (hdeg : Sa ≤ (r : ℝ) * τ * Sw + (1 / (2 : ℝ) ^ ((r + 1).choose 2 - 1)) * τ * Pw)
    (ha_phi : Pa ≤ (3 / 2) * τ * Pw) :
    W ≤ (5 : ℝ) ^ r * (r.factorial : ℝ) * Sw + (10 : ℝ) ^ r * Pw := by
  by_cases hr1 : r = 1
  · subst hr1; rw [hr1_z rfl] at ha_tele; norm_num at ha_tele hdeg ⊢
    have hmul := mul_le_mul_of_nonneg_left (ha_tele.trans hdeg) (by positivity : 0 ≤ 5 / τ)
    rw [show (5 / τ) * (τ * Sw + τ * Pw) = 5 * Sw + 5 * Pw by field_simp [hτ0.ne']] at hmul
    linarith
  · have hr2 : 2 ≤ r := by omega
    have hpow5 : (5 : ℝ) ^ r = 5 * (5 : ℝ) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    have hpow10 : (10 : ℝ) ^ r = 10 * (10 : ℝ) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    have hfacr : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
    have hratio : ((r - 1).factorial : ℝ) * (1 / (2 : ℝ) ^ ((r + 1).choose 2 - 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith [factorial_mul_two_le_pow_choose hr2]
    have h5_le_10 : (5 : ℝ) ^ r ≤ (1 / 4) * (10 : ℝ) ^ r := by
      have h2r : (4 : ℝ) ≤ (2 : ℝ) ^ r := (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2) ▸ pow_le_pow_right₀
        (by norm_num) hr2
      rw [show (10 : ℝ) ^ r = (2 : ℝ) ^ r * (5 : ℝ) ^ r by rw [← mul_pow]; norm_num]
      nlinarith [show (0 : ℝ) ≤ (5 : ℝ) ^ r by positivity]
    have h1 := mul_le_mul_of_nonneg_left hdeg
      (by positivity : 0 ≤ (5 / τ) * ((5 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ)))
    rw [show (5 / τ) * ((5 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ)) * ((r : ℝ) * τ * Sw + (1 / (2 :
      ℝ) ^ ((r + 1).choose 2 - 1)) * τ * Pw) = (5 : ℝ) ^ r * (r.factorial : ℝ) * Sw + (5 : ℝ) ^ r *
      (((r - 1).factorial : ℝ) * (1 / (2 : ℝ) ^ ((r + 1).choose 2 - 1))) * Pw by
      rw [hpow5, hfacr]; field_simp [hτ0.ne']] at h1
    have h2 : (5 / τ) * ((10 : ℝ) ^ (r - 1) * Pa) ≤ (3 / 4) * (10 : ℝ) ^ r * Pw :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_phi (by positivity))
      (by positivity)).trans_eq (by rw [hpow10]; field_simp [hτ0.ne']; ring)
    have h3 : (5 : ℝ) ^ r * (((r - 1).factorial : ℝ) * (1 / (2 : ℝ) ^ ((r + 1).choose 2 - 1))) * Pw
      ≤ (1 / 8) * (10 : ℝ) ^ r * Pw := mul_le_mul_of_nonneg_right
      (by nlinarith [show (0 : ℝ) ≤ (5 : ℝ) ^ r by positivity]) hPw
    have hmul_tele := mul_le_mul_of_nonneg_left ha_tele (by positivity : 0 ≤ 5 / τ)
    rw [mul_add] at hmul_tele; nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ r by positivity]

private lemma exists_telescoping_step_succ.{u} {r : ℕ} (hr : 1 ≤ r) (ih : ∀ {V : Type u} [Fintype V]
    [DecidableEq V] (w : QGraph r V) {τ : ℝ}, 0 < τ → τ ≤ 1 / 2 → (10 : ℝ) ^ (r - 1) * w.phiSum τ ≤
    w.totalWeight → HasTelescopingStep w τ) : ∀ {V : Type u} [Fintype V] [DecidableEq V] (w : QGraph
    (r + 1) V) {τ : ℝ}, 0 < τ → τ ≤ 1 / 2 → (10 : ℝ) ^ r * w.phiSum τ ≤ w.totalWeight →
    HasTelescopingStep w τ := by
  intro V _ _ w τ hτ0 hτhalf hphi10
  classical
  by_cases hw0 : w.totalWeight = 0
  · refine ⟨fun _ ↦ ∅, fun _ ↦ univ, fun I _ ↦ ⟨empty_subset I,
      by simp only [card_empty, Nat.cast_zero]; positivity, subset_univ I, ?_,
      fun _ _ _ ↦ ⟨rfl, rfl⟩⟩⟩
    rw [hw0, Nat.add_sub_cancel]; exact add_nonneg (mul_nonneg (by positivity)
      (sum_nonneg fun v _ ↦ w.codegree_nonneg {v}))
      (mul_nonneg (by positivity) (w.phiSum_nonneg hτ0.le))
  · have hwpos : 0 < w.totalWeight := lt_of_le_of_ne w.totalWeight_nonneg (Ne.symm hw0)
    have hVne : (univ : Finset V).Nonempty := by
      have ⟨e, hepos⟩ : ∃ e : Finset V, 0 < w.weight e := by
        by_contra hnone; push Not at hnone
        exact hw0 (sum_eq_zero fun e _ ↦ le_antisymm (hnone e) (w.weight_nonneg e))
      rcases card_pos.mp (by rw [w.card_eq_of_weight_pos hepos]; omega : 0 < #e) with ⟨v, _⟩
      exact ⟨v, mem_univ v⟩
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hVne.choose⟩)
    have hphi_le : w.phiSum τ ≤ w.totalWeight := (le_mul_of_one_le_left (w.phiSum_nonneg hτ0.le)
      (one_le_pow₀ (by norm_num))).trans hphi10
    let supp : Finset (Finset V) := univ.filter fun e ↦ 0 < w.weight e
    have hsupp : ∀ e, e ∈ supp ↔ 0 < w.weight e := fun e ↦ by simp [supp]
    let D : Finset V → ℝ := qCap r w τ; let init : QScytheState V := ⟨supp, fun _ ↦ 0, ∅, ∅, ∅⟩
    let endSt : Finset V → QScytheState V := fun X ↦ qScytheLoop hVne w D X #supp init
    have hinv_end : ∀ X, QScytheInv w supp τ (endSt X) := fun X ↦
      qScytheInv_loop hVne hwpos hsupp X #supp init (qScytheInv_init hr hτ0 hsupp)
    have hhalt_end : ∀ X, 4 * qActWeight w (endSt X).act ≤ w.totalWeight := fun X ↦
      (qScytheLoop_halted hVne hwpos D X #supp init fun e he ↦ w.card_eq_of_weight_pos ((hsupp e).mp
      he)).elim id fun h2 ↦ by
        rw [card_eq_zero.mp (by dsimp only [endSt, init] at h2 ⊢; omega : #(endSt X).act = 0),
          qActWeight, sum_empty, mul_zero]; exact w.totalWeight_nonneg
    let aHypOf : Finset V → QGraph r V := fun X ↦ ⟨(endSt X).aWeight, (hinv_end X).a_nonneg,
      (hinv_end X).a_card⟩
    let subFG : QGraph r V → (Finset V → Finset V) × (Finset V → Finset V) := fun a ↦ if hb : (10 :
      ℝ) ^ (r - 1) * a.phiSum τ ≤ a.totalWeight then
        let hfg := ih a hτ0 hτhalf hb; (hfg.choose, hfg.choose_spec.choose)
      else (fun _ ↦ ∅, fun _ ↦ univ)
    let term1 : Finset V → ℝ := fun W ↦ ∑ e ∈ supp.filter (fun e ↦ ∃ u ∈ e, u ∈ W), w.weight e
    let run : Finset V → Finset V × Finset V := fun X ↦ if w.totalWeight / 4 ≤ term1 (endSt X).W
      then ((endSt X).S, univ \ (endSt X).W) else ((endSt X).S ∪ (subFG (aHypOf X)).1 X, (subFG
      (aHypOf X)).2 X)
    refine ⟨fun X ↦ (run X).1, fun X ↦ (run X).2, fun I hI ↦ ?_⟩
    have hind : QScytheIndepInv w I (endSt I) := qScytheIndepInv_loop hVne D hI #supp init (fun _ ↦
      le_rfl) ⟨empty_subset I, disjoint_empty_left I, fun _ h ↦ absurd h (lt_irrefl 0)⟩
    have hScard := qScythe_card_S_le hr hτ0 hwpos hVpos hphi_le (hinv_end I)
    rw [Nat.add_sub_cancel]; dsimp only [run]; split_ifs with hcase1
    · have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      refine ⟨hind.S_sub, hScard.trans (by nlinarith), fun v hv ↦ mem_sdiff.mpr ⟨mem_univ v, fun hvW
        ↦ Finset.disjoint_left.mp hind.W_disj hvW hv⟩, ?_, fun T hT1 hT2 ↦ ?_⟩
      · have hfac4 : (4 : ℝ) ≤ (5 : ℝ) ^ r * (r.factorial : ℝ) := by
          nlinarith [show (5 : ℝ) ≤ (5 : ℝ) ^ r from le_self_pow₀ (by norm_num) (by omega),
            show (1 : ℝ) ≤ (r.factorial : ℝ) by exact_mod_cast Nat.factorial_pos r]
        exact (by linarith [qScythe_case1_weight (endSt I).W hcase1,
            w.totalWeight_sub_induce_le_sum_codegree (univ \ (endSt I).W)] :
            w.totalWeight ≤ 4 * ∑ v ∈ univ \ (univ \ (endSt I).W), w.codegree {v}).trans <|
          (mul_le_mul_of_nonneg_right hfac4 (sum_nonneg fun v _ ↦ w.codegree_nonneg {v})).trans <|
          le_add_of_nonneg_right (mul_nonneg (by positivity) (w.phiSum_nonneg hτ0.le))
      · have hendEq : endSt T = endSt I := qScytheLoop_congr hVne w D #supp init hT1 hT2
        simp [hendEq, hcase1]
    · push Not at hcase1
      have hloss := qScythe_loss_bound hr hτ0 hτhalf hsupp (hinv_end I) (hhalt_end I)
      change (3 / 4) * w.totalWeight ≤ term1 (endSt I).W +
        (5 / (2 * τ)) * (aHypOf I).totalWeight at hloss
      have ha_lb : τ * w.totalWeight ≤ 5 * (aHypOf I).totalWeight := by
        have h1 := mul_le_mul_of_nonneg_right
          (by linarith : w.totalWeight / 2 ≤ (5 / (2 * τ)) * (aHypOf I).totalWeight)
          (by positivity : (0 : ℝ) ≤ 2 * τ)
        rw [show (5 / (2 * τ)) * (aHypOf I).totalWeight * (2 * τ) = 5 * (aHypOf I).totalWeight by
          field_simp [hτ0.ne']] at h1; linarith
      have ha_phi : (aHypOf I).phiSum τ ≤ (3 / 2) * τ * w.phiSum τ :=
        qScythe_a_phiSum_le hτ0 (hinv_end I)
      have ha_phi10 : (10 : ℝ) ^ (r - 1) * (aHypOf I).phiSum τ ≤ (aHypOf I).totalWeight := by
        have h1 : (10 : ℝ) ^ (r - 1) * (aHypOf I).phiSum τ ≤
            (3 / 20) * (τ * ((10 : ℝ) ^ r * w.phiSum τ)) :=
          (mul_le_mul_of_nonneg_left ha_phi (by positivity)).trans_eq (by
            rw [show (10 : ℝ) ^ r = 10 * (10 : ℝ) ^ (r - 1) by
              rw [← pow_succ', Nat.sub_add_cancel hr]]; ring)
        linarith [(mul_le_mul_of_nonneg_left hphi10 hτ0.le).trans ha_lb,
          (aHypOf I).totalWeight_nonneg]
      let hIH_I := ih (aHypOf I) hτ0 hτhalf ha_phi10
      let f_ih := hIH_I.choose; let g_ih := hIH_I.choose_spec.choose
      have hsub_eq : subFG (aHypOf I) = (f_ih, g_ih) := by
        dsimp only [subFG, f_ih, g_ih, hIH_I]; split_ifs; rfl
      obtain ⟨hfa_sub, hfa_card, hIa, ha_tele, ha_rep⟩ :=
        hIH_I.choose_spec.choose_spec I hind.a_indep
      change f_ih I ⊆ I at hfa_sub
      change (#(f_ih I) : ℝ) ≤ 6 * ((r - 1 : ℕ) : ℝ) * τ * (Fintype.card V : ℝ) at hfa_card
      change I ⊆ g_ih I at hIa; rw [hsub_eq]; dsimp only
      refine ⟨union_subset hind.S_sub hfa_sub, ?_, hIa, ?_, fun T hT1 hT2 ↦ ?_⟩
      · have hcu : (#((endSt I).S ∪ f_ih I) : ℝ) ≤ (#(endSt I).S : ℝ) + (#(f_ih I) : ℝ) := by
          exact_mod_cast card_union_le _ _
        rw [Nat.cast_sub hr, Nat.cast_one] at hfa_card; linarith
      · set gI := g_ih I
        have hdeg_step : ∑ v ∈ univ \ gI, (aHypOf I).codegree {v} ≤ (r : ℝ) * τ * (∑ v ∈ univ \ gI,
          w.codegree {v}) + (1 / (2 : ℝ) ^ ((r + 1).choose 2 - 1)) * τ * w.phiSum τ := by
          have h1 : ∑ v ∈ univ \ gI, (aHypOf I).codegree {v} ≤ ∑ v ∈ univ \ gI, ((r : ℝ) * τ *
            w.codegree {v} + w.vertexMaxCodegree 2 v) := sum_le_sum fun v _ ↦ by
              simpa [aHypOf, QGraph.codegree, qCodegreeFn, qCap, card_singleton] using (hinv_end
                I).a_codeg 1 le_rfl hr {v} (card_singleton v) v (mem_singleton_self v)
          rw [sum_add_distrib, ← mul_sum] at h1
          linarith [sum_le_univ_sum_of_nonneg (s := univ \ gI) fun v ↦ w.vertexMaxCodegree_nonneg 2
            v, w.sum_vertexMaxCodegree_two_le hr hτ0]
        exact telescoping_combine hr hτ0 (w.phiSum_nonneg hτ0.le)
          (fun hr1 ↦ by simp [QGraph.phiSum, hr1])
          (by rw [div_mul_eq_mul_div, le_div_iff₀ hτ0]; linarith) ha_tele hdeg_step ha_phi
      · have hendEq : endSt T = endSt I := qScytheLoop_congr hVne w D #supp init
          (subset_union_left.trans hT1) hT2
        have haEq : aHypOf T = aHypOf I := by ext e'; dsimp only [aHypOf]; rw [hendEq]
        obtain ⟨hfaT, hgaT⟩ := ha_rep T (subset_union_right.trans hT1) hT2
        change f_ih T = f_ih I at hfaT; change g_ih T = g_ih I at hgaT
        simp [hendEq, not_le.mpr hcase1, haEq, hsub_eq, hfaT, hgaT]

private theorem exists_telescoping_step.{u} : ∀ m : ℕ, 1 ≤ m → ∀ {V : Type u} [Fintype V]
  [DecidableEq V] (w : QGraph m V) {τ : ℝ}, 0 < τ → τ ≤ 1 / 2 → (10 : ℝ) ^ (m - 1) * w.phiSum τ ≤
  w.totalWeight → HasTelescopingStep w τ
  | 0, hm => absurd hm (by omega)
  | 1, _ => exists_telescoping_step_one.{u}
  | r + 2, _ => exists_telescoping_step_succ.{u} (r := r + 1) (by omega)
      (exists_telescoping_step (r + 1) (by omega))
end WeightedScytheChain

section MainTheorem
private noncomputable def bScale (k : ℕ) : ℝ :=
  1 + (10 : ℝ) ^ (k - 1) / (6 * ((k - 1).factorial : ℝ))

private noncomputable def stepDropInv (k : ℕ) : ℝ := 2 * (5 : ℝ) ^ (k - 1) * (k.factorial : ℝ)

private noncomputable def qConst (k : ℕ) : ℝ :=
  if k = 1 then 1 else stepDropInv k * 6 * ((k - 1 : ℕ) : ℝ) * bScale k

private lemma one_le_bScale (k : ℕ) : 1 ≤ bScale k := by
  dsimp only [bScale]
  linarith [show (0 : ℝ) ≤ (10 : ℝ) ^ (k - 1) / (6 * ((k - 1).factorial : ℝ)) by positivity]

private lemma ten_pow_le_mul_factorial (m : ℕ) : 10 ^ m ≤ 2760 * m.factorial := by
  by_cases hm : m < 10
  · exact (by decide : ∀ n ∈ range 10, 10 ^ n ≤ 2760 * n.factorial) m (mem_range.mpr hm)
  · push Not at hm; induction m, hm using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.pow_succ, Nat.factorial_succ]
      exact (Nat.mul_le_mul_right 10 ih).trans
        ((Nat.mul_le_mul_left _ (by omega : 10 ≤ n + 1)).trans_eq (by ring))

private lemma bScale_le (k : ℕ) : bScale k ≤ 461 := by
  dsimp only [bScale]
  have hfpos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
  have h10 : (10 : ℝ) ^ (k - 1) ≤ 2760 * ((k - 1).factorial : ℝ) := by
    exact_mod_cast ten_pow_le_mul_factorial (k - 1)
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]; linarith

private lemma twenty_le_stepDropInv {k : ℕ} (hk : 2 ≤ k) : 20 ≤ stepDropInv k := by
  dsimp only [stepDropInv]
  nlinarith [show (5 : ℝ) ≤ (5 : ℝ) ^ (k - 1) from le_self_pow₀ (by norm_num) (by omega),
    show (2 : ℝ) ≤ (k.factorial : ℝ) by exact_mod_cast Nat.factorial_le hk]

private lemma log_two_le_three_fourths : Real.log 2 ≤ 3 / 4 := by
  have h16 : (2 : ℝ) ^ 4 < Real.exp 3 := (by norm_num : (2 : ℝ) ^ 4 < (2.7182818283 : ℝ) ^ 3).trans
    ((pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by omega)).trans_eq ((Real.exp_nat_mul 1
    3).symm.trans (by ring_nf)))
  have hlog := Real.log_lt_log (by positivity) h16
  rw [Real.log_pow, Real.log_exp] at hlog; norm_num at hlog; linarith

private lemma five_pow_le_factorial_sq {k : ℕ} (hk : 2 ≤ k) :
    12 * 5 ^ (k - 1) ≤ 500 * k.factorial ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show m + 1 - 1 = m by omega, show m = (m - 1) + 1 by omega, Nat.pow_succ,
      show (m - 1) + 1 = m by omega, Nat.factorial_succ]
    calc 12 * (5 ^ (m - 1) * 5) = 5 * (12 * 5 ^ (m - 1)) := by ring
      _ ≤ (m + 1) ^ 2 * (500 * m.factorial ^ 2) :=
          (Nat.mul_le_mul_left 5 ih).trans (Nat.mul_le_mul_right _ (by nlinarith))
      _ = 500 * ((m + 1) * m.factorial) ^ 2 := by ring

private lemma fifty_pow_le_factorial_cube {k : ℕ} (hk : 2 ≤ k) :
    (k - 1) * 50 ^ (k - 1) ≤ 250 * k.factorial ^ 3 := by
  by_cases hk3 : k ≤ 3
  · exact (by decide : ∀ n ∈ Icc 2 3, (n - 1) * 50 ^ (n - 1) ≤ 250 * n.factorial ^ 3) k
      (mem_Icc.mpr ⟨hk, hk3⟩)
  · push Not at hk3; clear hk; induction k, hk3 using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [show m + 1 - 1 = m by omega, show m = (m - 1) + 1 by omega, Nat.pow_succ,
        show (m - 1) + 1 = m by omega, Nat.factorial_succ]
      have h125 : 125 ≤ (m + 1) ^ 3 := (by decide : 125 = 5 ^ 3) ▸ Nat.pow_le_pow_left (by omega) 3
      have hstep : m * 50 ≤ (m - 1) * (m + 1) ^ 3 :=
        (Nat.mul_le_mul_right 50 (by omega : m ≤ 2 * (m - 1))).trans <|
          (by ring : (2 * (m - 1)) * 50 = (m - 1) * 100).le.trans
            (Nat.mul_le_mul_left (m - 1) (by omega))
      calc m * (50 ^ (m - 1) * 50) = (m * 50) * 50 ^ (m - 1) := by ring
        _ ≤ (m + 1) ^ 3 * ((m - 1) * 50 ^ (m - 1)) :=
            (Nat.mul_le_mul_right _ hstep).trans_eq (by ring)
        _ ≤ 250 * ((m + 1) * m.factorial) ^ 3 := (Nat.mul_le_mul_left _ ih).trans_eq (by ring)

private lemma qConst_pos_and_le {k : ℕ} (hk : 1 ≤ k) :
    0 < qConst k ∧ qConst k ≤ 1000 * (k.factorial : ℝ) ^ 3 * (k : ℝ) := by
  by_cases hk1 : k = 1
  · subst hk1; simp [qConst]
  · have hk2 : 2 ≤ k := by omega
    simp only [qConst, hk1, ↓reduceIte]
    have hpos : 0 < stepDropInv k * 6 * ((k - 1 : ℕ) : ℝ) * bScale k := by
      have := twenty_le_stepDropInv hk2; have := one_le_bScale k
      have : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
      positivity
    refine ⟨hpos, ?_⟩; have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
    have hf_ne : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
    rw [show stepDropInv k * 6 * ((k - 1 : ℕ) : ℝ) * bScale k =
        12 * ((k - 1 : ℕ) : ℝ) * (k.factorial : ℝ) * (5 : ℝ) ^ (k - 1) +
          2 * ((k - 1 : ℕ) : ℝ) * (k : ℝ) * (50 : ℝ) ^ (k - 1) by
      dsimp only [stepDropInv, bScale]
      rw [show (50 : ℝ) ^ (k - 1) = (5 : ℝ) ^ (k - 1) * (10 : ℝ) ^ (k - 1) by
        rw [← mul_pow]; norm_num]
      (conv_lhs => rw [hfac]); (conv_rhs => rw [hfac]); field_simp [hf_ne]; ring]
    have hsub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have h1R : (12 : ℝ) * (5 : ℝ) ^ (k - 1) ≤ 500 * (k.factorial : ℝ) ^ 2 := by
      exact_mod_cast five_pow_le_factorial_sq hk2
    have ht1R : 12 * ((k - 1 : ℕ) : ℝ) * (k.factorial : ℝ) * (5 : ℝ) ^ (k - 1) ≤
        500 * (k.factorial : ℝ) ^ 3 * (k : ℝ) :=
      (by ring : _ = ((k - 1 : ℕ) : ℝ) * (k.factorial : ℝ) * (12 * (5 : ℝ) ^ (k - 1))).le.trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_right hsub (by positivity)) h1R (by positivity)
      (by positivity)).trans_eq (by ring)
    have h2R : ((k - 1 : ℕ) : ℝ) * (50 : ℝ) ^ (k - 1) ≤ 250 * (k.factorial : ℝ) ^ 3 := by
      exact_mod_cast fifty_pow_le_factorial_cube hk2
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]

private lemma exists_uniform_step.{u} {k : ℕ} (hk : 2 ≤ k) {V : Type u} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph k V) (hne : G.edges.Nonempty) {τ : ℝ} (hτ0 : 0 < τ)
    (hτub : τ < 1 / (200 * (k.factorial : ℝ) ^ 2 * (k : ℝ)))
    (hcodeg : G.codegreeFunction τ ≤ 1 / (12 * (k.factorial : ℝ))) :
    ∃ f g : Finset V → Finset V, ∀ I : Finset V, G.IsStrongIndep I → f I ⊆ I ∧ (#(f I) : ℝ) ≤ 6 *
      ((k - 1 : ℕ) : ℝ) * bScale k * τ * (Fintype.card V : ℝ) ∧ I ⊆ g I ∧ (#(G.induce (g I)).edges :
      ℝ) ≤ (1 - 1 / stepDropInv k) * (#G.edges : ℝ) ∧ (∀ T : Finset V, f I ⊆ T → T ⊆ I → f T = f I ∧
      g T = g I) := by
  set τ' := bScale k * τ; have hb1 := one_le_bScale k
  have hτ'0 : 0 < τ' := mul_pos (lt_of_lt_of_le zero_lt_one hb1) hτ0
  have hτ'half : τ' ≤ 1 / 2 := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hfR : (2 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hk
    have hτ1600 : τ ≤ 1 / 1600 :=
      hτub.le.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
    exact (mul_le_mul (bScale_le k) hτ1600 hτ0.le (by norm_num)).trans (by norm_num)
  have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
  have hphi_half :
      (10 : ℝ) ^ (k - 1) * (QGraph.ofUniform G).phiSum τ' ≤ (1 / 2) * (#G.edges : ℝ) := by
    have hp' := (QGraph.phiSum_ofUniform_le hk hne hb1 hτ0).trans
      (mul_le_mul_of_nonneg_left hcodeg (by positivity))
    have h10_le : (10 : ℝ) ^ (k - 1) ≤ 6 * ((k - 1).factorial : ℝ) * bScale k := by
      dsimp only [bScale]; field_simp [show ((k - 1).factorial : ℝ) ≠ 0 by positivity]
      linarith [show (0 : ℝ) ≤ 6 * ((k - 1).factorial : ℝ) by positivity]
    refine (mul_le_mul h10_le hp' ((QGraph.ofUniform G).phiSum_nonneg hτ'0.le)
      (by positivity)).trans_eq ?_
    rw [hfac]; field_simp [show (bScale k : ℝ) ≠ 0 by linarith, show (k : ℝ) ≠ 0 by positivity,
      show ((k - 1).factorial : ℝ) ≠ 0 by positivity]; ring
  rcases exists_telescoping_step.{u} k (by omega) (QGraph.ofUniform G) hτ'0 hτ'half
    (by rw [QGraph.totalWeight_ofUniform]; linarith [show (0 : ℝ) ≤ (#G.edges : ℝ) by positivity])
    with ⟨f, g, hfg⟩
  refine ⟨f, g, fun I hI ↦ ?_⟩
  obtain ⟨hf_sub, hf_card, hIg, hwt, hrep⟩ :=
    hfg I ((QGraph.isStrongIndep_ofUniform_iff G I).mpr hI)
  refine ⟨hf_sub, by simpa [τ', mul_assoc] using hf_card, hIg, ?_, hrep⟩
  rw [QGraph.totalWeight_ofUniform] at hwt
  have hdeg_le := (QGraph.ofUniform G).sum_codegree_le_mul_totalWeight_sub_induce (g I)
  rw [QGraph.totalWeight_ofUniform, QGraph.totalWeight_induce_ofUniform] at hdeg_le
  have hmul := mul_le_mul_of_nonneg_left hdeg_le
    (by positivity : 0 ≤ (5 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ))
  rw [show (5 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * ((k : ℝ) * ((#G.edges : ℝ) - (#(G.induce (g
    I)).edges : ℝ))) = ((5 : ℝ) ^ (k - 1) * (k.factorial : ℝ)) * ((#G.edges : ℝ) - (#(G.induce (g
    I)).edges : ℝ)) by rw [hfac]; ring] at hmul
  have hdpos : 0 < stepDropInv k := lt_of_lt_of_le (by norm_num) (twenty_le_stepDropInv hk)
  have hdiv : (#G.edges : ℝ) / stepDropInv k ≤ (#G.edges : ℝ) - (#(G.induce (g I)).edges : ℝ) := by
    rw [div_le_iff₀ hdpos]; dsimp only [stepDropInv]; linarith
  linarith [show (1 - 1 / stepDropInv k) * (#G.edges : ℝ) = (#G.edges : ℝ) - (#G.edges : ℝ) /
    stepDropInv k by ring]

private noncomputable def outerU {V : Type*} [Fintype V] [DecidableEq V] (stepPair : Finset V →
  (Finset V → Finset V) × (Finset V → Finset V)) : ℕ → Finset V → Finset V
  | 0, _ => univ
  | t + 1, X => let U := outerU stepPair t X; U ∩ (stepPair U).2 X

private noncomputable def outerS {V : Type*} [Fintype V] [DecidableEq V] (stepPair : Finset V →
  (Finset V → Finset V) × (Finset V → Finset V)) : ℕ → Finset V → Finset V
  | 0, _ => ∅
  | t + 1, I => outerS stepPair t I ∪ (stepPair (outerU stepPair t I)).1 I

private lemma exists_iterated_containers.{u} {k : ℕ} (hk2 : 2 ≤ k) {V : Type u} [Fintype V]
    [DecidableEq V] (H : UniformHypergraph k V) (hne : H.edges.Nonempty) {ε τ : ℝ} (hε0 : 0 < ε)
    (hτ0 : 0 < τ) (hτub : τ < 1 / (200 * (k.factorial : ℝ) ^ 2 * (k : ℝ)))
    (hcodeg : H.codegreeFunction τ ≤ ε / (12 * (k.factorial : ℝ))) (t : ℕ) :
    ∃ (uMap sMap : Finset V → Finset V), ∀ I : Finset V, H.IsStrongIndep I → sMap I ⊆ I ∧ (#(sMap I)
      : ℝ) ≤ (t : ℝ) * (6 * ((k - 1 : ℕ) : ℝ) * bScale k * τ * (Fintype.card V : ℝ)) ∧ I ⊆ uMap I ∧
      ((#(H.induce (uMap I)).edges : ℝ) ≤ ε * (#H.edges : ℝ) ∨ (#(H.induce (uMap I)).edges : ℝ) ≤ (1
      - 1 / stepDropInv k) ^ t * (#H.edges : ℝ)) ∧ (∀ T : Finset V, sMap I ⊆ T → T ⊆ I → uMap T =
      uMap I) := by
  classical
  have hEpos : 0 < (#H.edges : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hsOf (U : Finset V) (hU : ε * (#H.edges : ℝ) < (#(H.induce U).edges : ℝ)) :=
    exists_uniform_step hk2 (H.induce U) (card_pos.mp (Nat.cast_pos.mp (lt_trans (mul_pos hε0 hEpos)
    hU))) hτ0 hτub ((H.codegreeFunction_induce_le hε0 hτ0.le hU.le).trans
    ((div_le_div_iff_of_pos_right hε0).mpr hcodeg |>.trans_eq (by field_simp [hε0.ne'])))
  let stepPair : Finset V → (Finset V → Finset V) × (Finset V → Finset V) := fun U ↦ if hU : ε *
    (#H.edges : ℝ) < (#(H.induce U).edges : ℝ) then ((hsOf U hU).choose, (hsOf U
    hU).choose_spec.choose) else (fun _ ↦ ∅, fun _ ↦ U)
  refine ⟨outerU stepPair t, outerS stepPair t, ?_⟩
  let stepCap : ℝ := 6 * ((k - 1 : ℕ) : ℝ) * bScale k * τ * (Fintype.card V : ℝ); induction t with
  | zero => exact fun I _ ↦ ⟨empty_subset I, by simp [outerS], subset_univ I,
      Or.inr (by simp [outerU, induce_univ]), fun _ _ _ ↦ rfl⟩
  | succ t ih =>
    intro I hI; obtain ⟨hS_sub, hS_card, hIU, hU_dec, hrep⟩ := ih I hI; set U := outerU stepPair t I
    by_cases hle : (#(H.induce U).edges : ℝ) ≤ ε * (#H.edges : ℝ)
    · have hsp : stepPair U = (fun _ ↦ ∅, fun _ ↦ U) := by
        dsimp only [stepPair]; simp [not_lt.mpr hle]
      dsimp only [outerU, outerS]
      simp only [show outerU stepPair t I = U from rfl, hsp, inter_self, union_empty]
      refine ⟨hS_sub, ?_, hIU, Or.inl hle, fun T hT1 hT2 ↦ by simp [hrep T hT1 hT2, hsp]⟩
      rw [Nat.cast_add_one, add_one_mul]
      linarith [show 0 ≤ stepCap by dsimp only [stepCap]; have := one_le_bScale k; positivity]
    · have hgt : ε * (#H.edges : ℝ) < (#(H.induce U).edges : ℝ) := not_le.mp hle
      let hs := hsOf U hgt; let fU := hs.choose; let gU := hs.choose_spec.choose
      have hsp : stepPair U = (fU, gU) := by dsimp only [stepPair, fU, gU, hs]; split_ifs; rfl
      have hIU_indep : (H.induce U).IsStrongIndep I := isStrongIndep_iff.mpr fun e he ↦
        isStrongIndep_iff.mp hI e (mem_induce_edges_iff.mp he).1
      obtain ⟨hf_sub, hf_card, hIg, hg_edges, hfg_rep⟩ := hs.choose_spec.choose_spec I hIU_indep
      change fU I ⊆ I at hf_sub; change I ⊆ gU I at hIg; dsimp only [outerU, outerS]
      simp only [show outerU stepPair t I = U from rfl, hsp]
      refine ⟨union_subset hS_sub hf_sub, ?_, subset_inter hIU hIg, Or.inr ?_, fun T hT1 hT2 ↦ ?_⟩
      · rw [Nat.cast_add_one, add_one_mul]
        have hcu : (#(outerS stepPair t I ∪ fU I) : ℝ) ≤
            (#(outerS stepPair t I) : ℝ) + (#(fU I) : ℝ) := by exact_mod_cast card_union_le _ _
        linarith
      · exact hU_dec.elim (fun h1 ↦ absurd h1 hle) fun h2 ↦ by
          rw [← induce_induce, pow_succ']; have hd20 := twenty_le_stepDropInv hk2
          exact hg_edges.trans ((mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (div_le_one_of_le₀
            (by linarith) (by linarith)))).trans_eq (by ring))
      · have hgEq : gU T = gU I := (hfg_rep T (subset_union_right.trans hT1) hT2).2
        simp [hrep T (subset_union_left.trans hT1) hT2, hsp, hgEq]

/-- **Singleton container base case (`k = 1`)**: every `1`-uniform hypergraph on a finite vertex
type `V` admits a singleton container family `𝒞` (`#𝒞 = 1`) covering all strong independent sets
with zero induced edges. -/
theorem exists_quantitative_containers_one {V : Type*} [Finite V] [DecidableEq V]
    (H : UniformHypergraph 1 V) :
    ∃ 𝒞 : Finset (Finset V), #𝒞 = 1 ∧ (∀ I : Finset V, H.IsStrongIndep I → ∃ A ∈ 𝒞, I ⊆ A) ∧
      (∀ A ∈ 𝒞, (H.induce A).edges = ∅) := by
  cases nonempty_fintype V
  let A₀ : Finset V := univ.filter fun v ↦ ({v} : Finset V) ∉ H.edges
  refine ⟨{A₀}, card_singleton A₀, fun I hI ↦ ⟨A₀, mem_singleton_self A₀, fun v hv ↦ mem_filter.mpr
    ⟨mem_univ v, fun he ↦ isStrongIndep_iff.mp hI {v} he (singleton_subset_iff.mpr hv)⟩⟩,
    fun A hA ↦ ?_⟩
  rw [mem_singleton.mp hA]; refine eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  rcases mem_induce_edges_iff.mp he with ⟨heH, heA⟩
  rcases card_eq_one.mp (H.edge_card e heH) with ⟨v, rfl⟩
  exact (mem_filter.mp (heA (mem_singleton_self v))).2 heH

/-- **Empty-hypergraph base case**: if `H.edges = ∅`, a `k`-uniform hypergraph on a finite vertex
type `V` admits a singleton container family covering all strong independent sets with zero induced
edges. -/
theorem exists_quantitative_containers_of_edges_eq_empty {k : ℕ} {V : Type*} [Finite V]
    [DecidableEq V] {H : UniformHypergraph k V} (h : H.edges = ∅) :
    ∃ 𝒞 : Finset (Finset V), #𝒞 = 1 ∧
      (∀ I : Finset V, H.IsStrongIndep I → ∃ A ∈ 𝒞, I ⊆ A) ∧
      (∀ A ∈ 𝒞, (H.induce A).edges = ∅) := by
  cases nonempty_fintype V
  exact ⟨{univ}, card_singleton univ,
    fun I _ ↦ ⟨univ, mem_singleton_self univ, subset_univ I⟩,
    fun A hA ↦ by rw [mem_singleton.mp hA, induce_univ, h]⟩

/-- **Quantitative Hypergraph Container Theorem** (Saxton–Thomason; Balogh–Solymosi):
for every uniformity `k ≥ 1`, there exists an explicit constant
`0 < c ≤ 1000 * k! ^ 3 * k` such that for any finite `k`-uniform hypergraph `H` on `V` and any
`0 < ε < 1 / 2`, `0 < τ < 1 / 2` with `τ < 1 / (200 * k! ^ 2 * k)` and
`H.codegreeFunction τ ≤ ε / (12 * k!)`, there exists a container family `𝒞` covering all strong
independent sets of `H`, inducing at most `ε * #H.edges` hyperedges on each `A ∈ 𝒞`, and obeying
`Real.logb 2 (#𝒞 : ℝ) ≤ c * |V| * τ * Real.logb 2 (1 / ε) * Real.logb 2 (1 / τ)`. -/
theorem exists_quantitative_containers.{u} (k : ℕ) (hk : 1 ≤ k) : ∃ c : ℝ, 0 < c ∧ c ≤ 1000 *
    (k.factorial : ℝ) ^ 3 * (k : ℝ) ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (H :
    UniformHypergraph k V) {ε τ : ℝ}, 0 < ε → ε < 1 / 2 → 0 < τ → τ < 1 / 2 → τ < 1 / (200 *
    (k.factorial : ℝ) ^ 2 * (k : ℝ)) → H.codegreeFunction τ ≤ ε / (12 * (k.factorial : ℝ)) → ∃ 𝒞 :
    Finset (Finset V), (∀ I : Finset V, H.IsStrongIndep I → ∃ A ∈ 𝒞, I ⊆ A) ∧ (∀ A ∈ 𝒞, (#(H.induce
    A).edges : ℝ) ≤ ε * (#H.edges : ℝ)) ∧ Real.logb 2 (#𝒞 : ℝ) ≤ c * (Fintype.card V : ℝ) * τ *
    Real.logb 2 (1 / ε) * Real.logb 2 (1 / τ) := by
  obtain ⟨hc_pos, hc_le⟩ := qConst_pos_and_le hk
  refine ⟨qConst k, hc_pos, hc_le, fun {V} _ _ H {ε τ} hε0 hεhalf hτ0 hτhalf hτub hcodeg ↦ ?_⟩
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eps1 : 1 < Real.logb 2 (1 / ε) := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_lt_log (by norm_num) ((lt_div_iff₀ hε0).mpr (by linarith))
  have hlog_tau1 : 1 < Real.logb 2 (1 / τ) := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_lt_log (by norm_num) ((lt_div_iff₀ hτ0).mpr (by linarith))
  have hrhs_nn : 0 ≤ qConst k * (Fintype.card V : ℝ) * τ * Real.logb 2 (1 / ε) * Real.logb 2 (1 / τ)
    := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc_pos.le (Nat.cast_nonneg _)) hτ0.le)
    (by linarith)) (by linarith)
  by_cases hk1 : k = 1
  · subst hk1; rcases exists_quantitative_containers_one H with ⟨𝒞, h1, hcov, h0⟩
    exact ⟨𝒞, hcov, fun A hA ↦ by rw [h0 A hA, card_empty, Nat.cast_zero]; positivity,
      by simpa [h1] using hrhs_nn⟩
  · have hk2 : 2 ≤ k := by omega
    by_cases hH0 : H.edges = ∅
    · rcases exists_quantitative_containers_of_edges_eq_empty hH0 with ⟨𝒞, h1, hcov, h0⟩
      exact ⟨𝒞, hcov, fun A hA ↦ by rw [h0 A hA, card_empty, Nat.cast_zero]; positivity,
        by simpa [h1] using hrhs_nn⟩
    · have hne : H.edges.Nonempty := nonempty_iff_ne_empty.mpr hH0
      let m : ℕ := ⌈stepDropInv k * Real.log (1 / ε)⌉₊; have hd20 := twenty_le_stepDropInv hk2
      have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((lt_div_iff₀ hε0).mpr (by linarith))
      have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
      rcases exists_iterated_containers hk2 H hne hε0 hτ0 hτub hcodeg m with ⟨uMap, sMap, hloop⟩
      have hshrink_m : (1 - 1 / stepDropInv k) ^ m ≤ ε := by
        have hpow : (1 - 1 / stepDropInv k) ^ m ≤ Real.exp (-(m : ℝ) / stepDropInv k) :=
          (pow_le_pow_left₀ (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith)))
          (by linarith [Real.add_one_le_exp (-(1 / stepDropInv k))]) m).trans_eq ((Real.exp_nat_mul
          (-(1 / stepDropInv k)) m).symm.trans (by ring_nf))
        have hm_ge : Real.log (1 / ε) ≤ (m : ℝ) / stepDropInv k := (le_div_iff₀ (by linarith)).mpr
          ((mul_comm _ _).le.trans (Nat.le_ceil _))
        rw [one_div, Real.log_inv] at hm_ge
        exact hpow.trans ((Real.exp_le_exp.mpr (by linarith [neg_div (stepDropInv k) (m : ℝ)])
          ).trans_eq (Real.exp_log hε0))
      have hm_le : (m : ℝ) ≤ stepDropInv k * Real.logb 2 (1 / ε) := by
        have hceil : (m : ℝ) ≤ stepDropInv k * (Real.log 2 * Real.logb 2 (1 / ε)) + 1 := by
          rw [show Real.log 2 * Real.logb 2 (1 / ε) = Real.log (1 / ε) by
            rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']]
          exact (Nat.ceil_lt_add_one (by positivity)).le
        nlinarith [mul_le_mul_of_nonneg_right log_two_le_three_fourths
          (show 0 ≤ stepDropInv k * Real.logb 2 (1 / ε) by positivity)]
      let p : ℝ := (m : ℝ) * (6 * ((k - 1 : ℕ) : ℝ) * bScale k * τ); have hp_ge : 6 * τ ≤ p := by
        dsimp only [p]
        have hprod : (1 : ℝ) ≤ (m : ℝ) * (((k - 1 : ℕ) : ℝ) * bScale k) :=
          one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm1) (one_le_mul_of_one_le_of_one_le
          (by exact_mod_cast (by omega : 1 ≤ k - 1)) (one_le_bScale k))
        nlinarith
      have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_ge
      have hp_le : p ≤ qConst k * τ * Real.logb 2 (1 / ε) := by
        simp only [p, qConst, hk1, ↓reduceIte]
        exact (mul_le_mul_of_nonneg_right hm_le
          (by have := one_le_bScale k; positivity)).trans_eq (by ring)
      let rStar : ℕ := ⌊p * (Fintype.card V : ℝ)⌋₊
      let 𝒞 : Finset (Finset V) := ((powersetLe (univ : Finset V) rStar).image uMap).filter fun A ↦
        (#(H.induce A).edges : ℝ) ≤ ε * (#H.edges : ℝ)
      have hcov : ∀ I : Finset V, H.IsStrongIndep I → ∃ A ∈ 𝒞, I ⊆ A := fun I hI ↦ by
        obtain ⟨hS_sub, hS_card, hIU, hU_dec, hrep⟩ := hloop I hI
        have hmem_pow : sMap I ∈ powersetLe (univ : Finset V) rStar := mem_powersetLe.mpr
          ⟨subset_univ _, Nat.le_floor (hS_card.trans_eq (by dsimp [p]; ring))⟩
        have hsp : (#(H.induce (uMap I)).edges : ℝ) ≤ ε * (#H.edges : ℝ) := hU_dec.elim id fun h2 ↦
          h2.trans (mul_le_mul_of_nonneg_right hshrink_m (Nat.cast_nonneg _))
        exact ⟨uMap I, mem_filter.mpr ⟨mem_image.mpr ⟨sMap I, hmem_pow, hrep (sMap I) Subset.rfl
          hS_sub⟩, hsp⟩, hIU⟩
      refine ⟨𝒞, hcov, fun A hA ↦ (mem_filter.mp hA).2, ?_⟩
      obtain ⟨A₀, hA₀, -⟩ := hcov ∅ (H.isStrongIndep_empty (by omega))
      have hCpos : (0 : ℝ) < (#𝒞 : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨A₀, hA₀⟩)
      by_cases hp1 : p ≤ 1
      · have hcard_le : (#𝒞 : ℝ) ≤ (#(powersetLe (univ : Finset V) rStar) : ℝ) := by
          exact_mod_cast (card_filter_le _ _).trans card_image_le
        have hexp := sum_powersetLe_pow_le_exp (univ : Finset V) (rStar := rStar) (u := 1) (θ := p)
          hp_pos hp1 (by rw [card_univ]; exact Nat.floor_le (by positivity))
        simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ] at hexp
        have hlogC : Real.log (#𝒞 : ℝ) ≤ p * Real.log (Real.exp 1 / p) * (Fintype.card V : ℝ) := by
          rw [Real.log_le_iff_le_exp hCpos]; simpa using hcard_le.trans hexp
        have hlog_ep : Real.log (Real.exp 1 / p) ≤ Real.log (1 / τ) := Real.log_le_log
          (by positivity) ((div_le_div_iff₀ hp_pos hτ0).mpr (by nlinarith [Real.exp_one_lt_d9]))
        have hnum : Real.log (#𝒞 : ℝ) ≤ (qConst k * τ * Real.logb 2 (1 / ε)) * Real.log (1 / τ) *
          (Fintype.card V : ℝ) := by
          refine hlogC.trans ?_
          calc p * Real.log (Real.exp 1 / p) * (Fintype.card V : ℝ)
              ≤ p * Real.log (1 / τ) * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_ep hp_pos.le) (Nat.cast_nonneg _)
            _ ≤ (qConst k * τ * Real.logb 2 (1 / ε)) * Real.log (1 / τ) * (Fintype.card V : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_le (Real.log_nonneg
                  ((one_le_div hτ0).mpr (by linarith)))) (Nat.cast_nonneg _)
        rw [show Real.logb 2 (#𝒞 : ℝ) = Real.log (#𝒞 : ℝ) / Real.log 2 by rw [Real.logb],
          show Real.logb 2 (1 / τ) = Real.log (1 / τ) / Real.log 2 by rw [Real.logb]]
        exact (div_le_div_of_nonneg_right hnum hlog2_pos.le).trans_eq (by ring)
      · push Not at hp1; have hcard_2V : (#𝒞 : ℝ) ≤ (2 : ℝ) ^ Fintype.card V := by
          exact_mod_cast (card_le_univ 𝒞).trans_eq (by simp [Fintype.card_finset])
        have hlog_2V : Real.logb 2 (#𝒞 : ℝ) ≤ (Fintype.card V : ℝ) := (Real.logb_le_logb_of_le
          (by norm_num) hCpos hcard_2V).trans_eq
          (by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one])
        exact (hlog_2V.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (by nlinarith : 1 ≤ p * Real.logb 2 (1 / τ)))).trans <| (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hp_le (by linarith)) (Nat.cast_nonneg _)).trans_eq (by ring)
end MainTheorem

section Witnesses

/-- **Intended-domain non-vacuity on complete `3`-uniform hypergraphs**: for every `N ≥ 10 ^ 9`,
`complete 3 (Fin N)` has nonempty hyperedge set and jointly satisfies all hypotheses of
`exists_quantitative_containers` at `ε = 1 / 4` and `τ = 1 / 25000`. -/
theorem quantitative_containers_complete_three_nonvacuous {N : ℕ} (hN : 10 ^ 9 ≤ N) :
    let H := complete 3 (Fin N); let ε : ℝ := 1 / 4; let τ : ℝ := 1 / 25000
    H.edges.Nonempty ∧ 0 < ε ∧ ε < 1 / 2 ∧ 0 < τ ∧ τ < 1 / 2 ∧ τ < 1 / (200 * ((3 : ℕ).factorial :
      ℝ) ^ 2 * (3 : ℝ)) ∧ H.codegreeFunction τ ≤ ε / (12 * ((3 : ℕ).factorial : ℝ)) := by
  intro H ε τ
  have hne : H.edges.Nonempty := card_pos.mp
    (by rw [card_edges_complete, Fintype.card_fin]; exact Nat.choose_pos (by omega))
  have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by exact_mod_cast (by decide : (3 : ℕ).factorial = 6)
  refine ⟨hne, by norm_num, by norm_num, by norm_num, by norm_num, by rw [hfac3]; norm_num, ?_⟩
  have hdesc : 6 * N.choose 3 = N * (N - 1) * (N - 2) := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose N 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero, show (3 :
      ℕ).factorial = 6 by decide] at hd
    linarith [show (N - 2) * ((N - 1) * N) = N * (N - 1) * (N - 2) by ring]
  have havg : H.avgDegree = ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) / 2 := by
    rw [avgDegree_def, card_edges_complete, Fintype.card_fin]; push_cast
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdR : (6 : ℝ) * (N.choose 3 : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) := by
      exact_mod_cast hdesc
    field_simp [hN0]; linarith
  have hmc2 : (H.maxCodegree 2 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by
    suffices H.maxCodegree 2 ≤ N - 2 by exact_mod_cast this
    rw [maxCodegree_def]; refine Finset.sup_le fun T hT ↦ ?_
    rw [codegree_complete (by omega) (mem_powersetCard.mp hT).2, Fintype.card_fin]; simp
  have hmc3 : (H.maxCodegree 3 : ℝ) ≤ 1 := by
    suffices H.maxCodegree 3 ≤ 1 by exact_mod_cast this
    rw [maxCodegree_def]
    exact Finset.sup_le fun T hT ↦ codegree_le_one_of_card_eq H (mem_powersetCard.mp hT).2
  have hN1 : (999999999 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 999999999 ≤ N - 1)
  have hN2 : (999999998 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 999999998 ≤ N - 2)
  rw [H.codegreeFunction_three τ, hfac3]
  have ht1 : 4 * (H.maxCodegree 2 : ℝ) / (H.avgDegree * τ) ≤ 1 / 1000 := by
    refine (div_le_div_of_nonneg_right
      (by linarith : 4 * (H.maxCodegree 2 : ℝ) ≤ 4 * ((N - 2 : ℕ) : ℝ))
      (by rw [havg]; dsimp only [τ]; positivity)).trans ?_
    rw [havg, show 4 * ((N - 2 : ℕ) : ℝ) / (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) / 2 * τ) = 200000
      / ((N - 1 : ℕ) : ℝ) by
      dsimp only [τ]
      field_simp [show ((N - 1 : ℕ) : ℝ) ≠ 0 by linarith, show ((N - 2 : ℕ) : ℝ) ≠ 0 by linarith]
      ring, div_le_iff₀ (by linarith)]; linarith
  have ht2 : 2 * (H.maxCodegree 3 : ℝ) / (H.avgDegree * τ ^ 2) ≤ 1 / 1000 := by
    refine (div_le_div_of_nonneg_right (by linarith : 2 * (H.maxCodegree 3 : ℝ) ≤ 2 * 1)
      (by rw [havg]; dsimp only [τ]; positivity)).trans ?_
    rw [havg, show (2 : ℝ) * 1 / (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) / 2 * τ ^ 2) = 2500000000 /
      (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) by
      dsimp only [τ]
      field_simp [show ((N - 1 : ℕ) : ℝ) ≠ 0 by linarith, show ((N - 2 : ℕ) : ℝ) ≠ 0 by linarith]
      ring, div_le_iff₀ (by positivity)]; nlinarith
  dsimp only [ε]; linarith
end Witnesses

end TauCeti.UniformHypergraph
