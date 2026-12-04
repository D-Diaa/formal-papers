/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ReverseSidorenko.Basic
public import PaperLib.InformationTheory.Entropy.Polymatroid

import PaperLib.Combinatorics.MatchingEnumeration.DoubleCover
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Weighted Galvin–Tetali Bipartite Reverse Sidorenko Theorem

This module proves under standard Lean axioms the entropic polymatroid reverse Sidorenko inequality
for finite
`d`-regular bipartite graphs and nonnegative symmetric target matrices, together with its
independent-set and coloring consequences:

1. **Polymatroid Subset-Shearer Covering, Neighborhood Telescoping, and Weighted Galvin–Tetali
   (`\label{lem:rs_discrete_polymatroid}`, `\label{thm:rs_weighted_galvin_tetali}`)**:
   - `InformationTheory.IsPolymatroidRank.natCast_mul_le_sum_of_subset` and
     `InformationTheory.IsPolymatroidRank.union_sub_le_sum_insert_sub`: subset-restricted Shearer
     covering and neighborhood marginal telescoping for polymatroid rank functions, applied via
     Fujishige's entropic polymatroid theorem
     (`InformationTheory.isPolymatroidRank_subsetEntropyReal`).
   - `SimpleGraph.IsBipartite.matrixHomCount_pow_le_completeBipartiteGraph` and its normalized
     real-power form `SimpleGraph.IsBipartite.matrixHomCount_rpow_le_completeBipartiteGraph`:
     for every finite `d`-regular bipartite graph `H` and nonnegative symmetric matrix `W`,
     `hom(H, W) ^ (2 * d) ≤ hom(K_{d, d}, W) ^ |U|`.
   - `SimpleGraph.IsBipartite.card_coloring_pow_le_completeBipartiteGraph`: proper `q`-coloring
     specialization (Galvin–Tetali 2004).
2. **`K_{d, d}` Independent-Set Comparison and Conditional Coloring Implication
   (`\label{cor:rs_kahn_zhao}`, `\label{prop:rs_zhao_implies_coloring}`)**:
   - `SimpleGraph.IsRegularOfDegree.card_indepSets_pow_le_completeBipartiteGraph` and
     `SimpleGraph.IsRegularOfDegree.card_indepSets_rpow_le_completeBipartiteGraph`:
     `K_{d, d}` reverse-Sidorenko comparison forms of the Kahn–Zhao independent-set bound for
     arbitrary finite `d`-regular simple graphs.
   - `SimpleGraph.ZhaoColoringSwapConjecture.card_coloring_pow_le_completeBipartiteGraph`:
     standard Lean axioms deduction that `ZhaoColoringSwapConjecture` implies the `q`-coloring
     reverse Sidorenko
     inequality for all finite `d`-regular graphs and all `q ≥ 2`.

## Main declarations

* `InformationTheory.IsPolymatroidRank.natCast_mul_le_sum_of_subset`,
  `InformationTheory.IsPolymatroidRank.union_sub_le_sum_insert_sub`
* `SimpleGraph.IsBipartite.matrixHomCount_pow_le_completeBipartiteGraph`,
  `SimpleGraph.IsBipartite.matrixHomCount_rpow_le_completeBipartiteGraph`,
  `SimpleGraph.IsBipartite.card_coloring_pow_le_completeBipartiteGraph`
* `SimpleGraph.IsRegularOfDegree.card_indepSets_pow_le_completeBipartiteGraph`,
  `SimpleGraph.IsRegularOfDegree.card_indepSets_rpow_le_completeBipartiteGraph`
* `SimpleGraph.ZhaoColoringSwapConjecture.card_coloring_pow_le_completeBipartiteGraph`
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Polymatroid Subset-Shearer Covering and Neighborhood Telescoping -/

public section PolymatroidBipartite

namespace InformationTheory

/-- **Subset Shearer Covering Inequality**: if `f` is a polymatroid rank function on `I`,
`L : Finset I` is a finite subset, `(S a)_{a ∈ s}` is a finite family of subsets `S a ⊆ L`, and
every element `u ∈ L` belongs to at least `k` indices `a ∈ s`, then
`(k : ℝ) * f L ≤ ∑ a ∈ s, f (S a)`. -/
theorem IsPolymatroidRank.natCast_mul_le_sum_of_subset {I α : Type*} [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) (L : Finset I) (s : Finset α)
    (S : α → Finset I) (hSL : ∀ a ∈ s, S a ⊆ L) {k : ℕ}
    (hcov : ∀ u ∈ L, k ≤ (s.filter fun a ↦ u ∈ S a).card) :
    (k : ℝ) * f L ≤ ∑ a ∈ s, f (S a) := by
  let SL : α → Finset ↥L := fun a ↦ Finset.univ.filter fun u : ↥L ↦ u.1 ∈ S a
  have hcov' : ∀ u : ↥L, k ≤ (s.filter fun a ↦ u ∈ SL a).card := fun u ↦ by
    have hfilt : (s.filter fun a ↦ u ∈ SL a) = s.filter fun a ↦ u.1 ∈ S a := by ext a; simp [SL]
    rw [hfilt]; exact hcov u.1 u.2
  have hsh := (hf.subtype L).natCast_mul_univ_le_sum s SL hcov'
  have huniv : (Finset.univ : Finset ↥L).image Subtype.val = L := by ext x; simp
  have himg : ∀ a ∈ s, (SL a).image Subtype.val = S a := fun a ha ↦ by
    ext x
    simp only [SL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hSL a ha hx, hx⟩⟩
  rw [huniv] at hsh
  exact hsh.trans_eq (Finset.sum_congr rfl fun a ha ↦ congrArg f (himg a ha))

/-- **Neighborhood Marginal Telescoping Inequality**: for any polymatroid rank function `f` on `I`,
finite subsets `L, R : Finset I`, and subsets `N v ⊆ L` (`v ∈ R`),
`f (L ∪ R) - f L ≤ ∑ v ∈ R, (f (insert v (N v)) - f (N v))`. -/
theorem IsPolymatroidRank.union_sub_le_sum_insert_sub {I : Type*} [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) (L R : Finset I) (N : I → Finset I)
    (hNL : ∀ v ∈ R, N v ⊆ L) :
    f (L ∪ R) - f L ≤ ∑ v ∈ R, (f (insert v (N v)) - f (N v)) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert v R hv ih =>
    have hNv : N v ⊆ L ∪ R :=
      (hNL v (Finset.mem_insert_self v R)).trans Finset.subset_union_left
    have hstep := hf.insert_sub_le_insert_sub hNv v
    have ih' := ih fun w hw ↦ hNL w (Finset.mem_insert_of_mem hw)
    rw [Finset.union_insert, Finset.sum_insert hv]
    linarith

end InformationTheory

end PolymatroidBipartite

namespace SimpleGraph

section DiscreteBoltzmannEntropy

private noncomputable def discMarg {U V : Type*} [Fintype U] [Fintype V]
    (p : (U → V) → ℝ) (S : Finset U) (f : S → V) : ℝ := by
  classical exact ∑ φ : U → V, if S.restrict φ = f then p φ else 0

private lemma discMarg_eq_sum {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (p : (U → V) → ℝ) (S : Finset U) (f : S → V) :
    discMarg p S f = ∑ φ : U → V, if S.restrict φ = f then p φ else 0 := by
  rw [discMarg]
  refine Finset.sum_congr ?_ fun φ _ ↦ by by_cases h : S.restrict φ = f <;> simp [h]
  ext φ
  simp [@Finset.mem_univ (U → V) _]

private lemma discMarg_nonneg {U V : Type*} [Fintype U] [Fintype V] {p : (U → V) → ℝ}
    (hp : ∀ φ, 0 ≤ p φ) (S : Finset U) (f : S → V) : 0 ≤ discMarg p S f := by
  classical
  rw [discMarg_eq_sum]
  exact Finset.sum_nonneg fun φ _ ↦ by split_ifs <;> [exact hp φ; exact le_rfl]

private lemma le_discMarg_restrict {U V : Type*} [Fintype U] [Fintype V] {p : (U → V) → ℝ}
    (hp : ∀ φ, 0 ≤ p φ) (S : Finset U) (φ : U → V) :
    p φ ≤ discMarg p S (S.restrict φ) := by
  classical
  rw [discMarg_eq_sum]
  have hmem : φ ∈ (Finset.univ : Finset (U → V)) := Finset.mem_univ φ
  have hle := Finset.single_le_sum
    (f := fun ψ : U → V ↦ if S.restrict ψ = S.restrict φ then p ψ else 0)
    (fun ψ _ ↦ by split_ifs <;> [exact hp ψ; exact le_rfl]) hmem
  simpa using hle

private lemma discMarg_pos_of_pos {U V : Type*} [Fintype U] [Fintype V] {p : (U → V) → ℝ}
    (hp : ∀ φ, 0 ≤ p φ) (S : Finset U) {φ : U → V} (hφ : 0 < p φ) :
    0 < discMarg p S (S.restrict φ) :=
  hφ.trans_le (le_discMarg_restrict hp S φ)

private lemma sum_discMarg_eq {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    (p : (U → V) → ℝ) (S : Finset U) :
    ∑ f : ↥S → V, discMarg p S f = ∑ φ : U → V, p φ := by
  classical
  simp_rw [discMarg_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [Finset.sum_eq_single (S.restrict φ)]
  · simp
  · intro f _ hf
    simp [Ne.symm hf]
  · simp

private lemma discMarg_univ {U V : Type*} [Fintype U] [Fintype V]
    (p : (U → V) → ℝ) (φ : U → V) :
    discMarg p Finset.univ (Finset.univ.restrict φ) = p φ := by
  classical
  rw [discMarg_eq_sum, Finset.sum_eq_single φ]
  · simp
  · intro ψ _ hne
    have hnr : Finset.univ.restrict ψ ≠ Finset.univ.restrict φ := fun hEq ↦
      hne (funext fun u ↦ congrFun hEq ⟨u, Finset.mem_univ u⟩)
    simp [hnr]
  · simp

private lemma subsetEntropyReal_ofFintype_eq_sum {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {p : (U → V) → ℝ} (hp : ∀ φ, 0 ≤ p φ) (hp_sum : ∑ φ : U → V, p φ = 1) (S : Finset U) :
    let q : PMF (U → V) := PMF.ofFintype (fun φ ↦ ENNReal.ofReal (p φ)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun φ _ ↦ hp φ, hp_sum, ENNReal.ofReal_one])
    InformationTheory.subsetEntropyReal q.toMeasure S =
      ∑ φ : U → V, if 0 < p φ then -p φ * Real.log (discMarg p S (S.restrict φ)) else 0 := by
  classical
  intro q
  have hq_toReal : ∀ φ : U → V, (q φ).toReal = p φ := fun φ ↦ by
    change (ENNReal.ofReal (p φ)).toReal = p φ
    exact ENNReal.toReal_ofReal (hp φ)
  have hmeas : Measurable (S.restrict : (U → V) → (↥S → V)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmarg : ∀ f : ↥S → V, (q.map S.restrict f).toReal = discMarg p S f := fun f ↦ by
    have hmap : q.map S.restrict f = ∑ φ : U → V, if S.restrict φ = f then q φ else 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun φ _ ↦ by
        by_cases h : S.restrict φ = f <;> [simp [h]; simp [h, Ne.symm h]]
    rw [hmap, ENNReal.toReal_sum fun φ _ ↦ by split_ifs <;> [exact q.apply_ne_top φ; simp],
      discMarg_eq_sum]
    exact Finset.sum_congr rfl fun φ _ ↦ by
      split_ifs <;> [exact hq_toReal φ; simp]
  rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map _ q hmeas,
    InformationTheory.shannonEntropyReal_toMeasure, InformationTheory.pmfShannonEntropyReal_def]
  have hterm : ∀ f : ↥S → V, Real.negMulLog (q.map S.restrict f).toReal =
      ∑ φ : U → V, if S.restrict φ = f then
        (if 0 < p φ then -p φ * Real.log (discMarg p S (S.restrict φ)) else 0) else 0 :=
    fun f ↦ by
      rw [hmarg f, Real.negMulLog]
      let L := Real.log (discMarg p S f)
      change -(discMarg p S f) * L = _
      rw [discMarg_eq_sum p S f, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      by_cases h : S.restrict φ = f
      · subst h
        by_cases hφ : 0 < p φ
        · simp [hφ, L]
        · have hp0 : p φ = 0 := le_antisymm (not_lt.mp hφ) (hp φ)
          simp [hp0]
      · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [Finset.sum_eq_single (S.restrict φ)]
  · simp
  · intro f _ hf; simp [Ne.symm hf]
  · simp

private def insertRestrictEquiv {U V : Type*} [DecidableEq U] {v : U} {N : Finset U} (hvN : v ∉ N) :
    (↥(insert v N) → V) ≃ (↥N → V) × V where
  toFun g := (fun u ↦ g ⟨u.1, Finset.mem_insert_of_mem u.2⟩, g ⟨v, Finset.mem_insert_self v N⟩)
  invFun fy x :=
    if hx : x.1 = v then fy.2 else fy.1 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
  left_inv g := by
    ext ⟨x, _⟩
    by_cases hxv : x = v
    · subst hxv; simp
    · simp [hxv]
  right_inv := fun ⟨_, _⟩ ↦ by
    ext1
    · ext ⟨u, hu⟩
      by_cases huv : u = v
      · exact False.elim (hvN (huv ▸ hu))
      · simp [huv]
    · simp

private lemma galvinTetali_half_bound {U V : Type*} [Fintype U] [Nonempty U]
    [Fintype V] {H : SimpleGraph U} [DecidableRel H.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hreg : H.IsRegularOfDegree d) (c : H.Coloring Bool)
    {W : Matrix V V ℝ} (hW_symm : W.IsSymm) (hW_nn : ∀ x y, 0 ≤ W x y)
    (hZ_pos : 0 < H.matrixHomCount W) :
    (d : ℝ) * Real.log (H.matrixHomCount W) ≤
      ((Finset.univ.filter fun u : U ↦ c u = true).card : ℝ) *
        Real.log ((_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W) := by
  classical
  let _ : MeasurableSpace V := ⊤
  let Z : ℝ := H.matrixHomCount W
  let K : ℝ := (_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W
  let p : (U → V) → ℝ := fun φ ↦ H.matrixHomWeight W φ / Z
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_one : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp_nn : ∀ φ, 0 ≤ p φ := fun φ ↦ div_nonneg (H.matrixHomWeight_nonneg hW_nn φ) hZ_pos.le
  have hp_sum : ∑ φ : U → V, p φ = 1 := by
    dsimp only [p, Z]
    rw [← Finset.sum_div, ← H.matrixHomCount_eq_sum W, div_self hZ_pos.ne']
  let q : PMF (U → V) := PMF.ofFintype (fun φ ↦ ENNReal.ofReal (p φ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun φ _ ↦ hp_nn φ, hp_sum, ENNReal.ofReal_one])
  let ent : Finset U → ℝ := InformationTheory.subsetEntropyReal q.toMeasure
  have hent : InformationTheory.IsPolymatroidRank ent :=
    InformationTheory.isPolymatroidRank_subsetEntropyReal q.toMeasure
  have hent_sum : ∀ S : Finset U, ent S =
      ∑ φ : U → V, if 0 < p φ then -p φ * Real.log (discMarg p S (S.restrict φ)) else 0 :=
    subsetEntropyReal_ofFintype_eq_sum hp_nn hp_sum
  have hp_pos_sum : (∑ φ : U → V, if 0 < p φ then p φ else 0) = 1 := by
    rw [← hp_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    split_ifs with hφ
    · rfl
    · linarith [hp_nn φ]
  have hedge_pos : ∀ {φ : U → V} {u v : U}, 0 < p φ → H.Adj u v → 0 < W (φ u) (φ v) := by
    intro φ u v hφ hadj
    have hwt_pos : 0 < H.matrixHomWeight W φ := (div_pos_iff_of_pos_right hZ_pos).mp hφ
    by_contra hnot
    have hw0 : W (φ u) (φ v) = 0 := le_antisymm (not_lt.mp hnot) (hW_nn _ _)
    have he : s(u, v) ∈ H.edgeFinset := H.mem_edgeFinset.mpr (show s(u, v) ∈ H.edgeSet from hadj)
    have hwt0 : H.matrixHomWeight W φ = 0 := by
      rw [H.matrixHomWeight_eq_prod_edgeFinset]
      refine Finset.prod_eq_zero he ?_
      change symmMatrixEdgeWeight W s(φ u, φ v) = 0
      rw [symmMatrixEdgeWeight_of_isSymm hW_symm, hw0]
    exact hwt_pos.ne' hwt0
  obtain ⟨φ₀, _, hφ₀_wt⟩ : ∃ φ₀ ∈ (Finset.univ : Finset (U → V)), 0 < H.matrixHomWeight W φ₀ := by
    by_contra! hall
    have hZ0 : Z = 0 := by
      dsimp only [Z]
      rw [H.matrixHomCount_eq_sum]
      exact Finset.sum_eq_zero fun φ hφ ↦ le_antisymm (hall φ hφ) (H.matrixHomWeight_nonneg hW_nn φ)
    exact hZ_pos.ne' hZ0
  have hK_eq_N : ∀ v : U,
      K = ∑ f : ↥(H.neighborFinset v) → V,
        (∑ y : V, ∏ u : ↥(H.neighborFinset v), W (f u) y) ^ d := by
    intro v
    dsimp only [K]
    rw [matrixHomCount_completeBipartiteGraph_eq_sum hW_symm, Fintype.card_fin]
    have hcardN : Fintype.card ↥(H.neighborFinset v) = Fintype.card (Fin d) := by
      rw [Fintype.card_coe, H.card_neighborFinset_eq_degree v, hreg v, Fintype.card_fin]
    let eN : Fin d ≃ ↥(H.neighborFinset v) := Fintype.equivOfCardEq hcardN.symm
    let eArr : (Fin d → V) ≃ (↥(H.neighborFinset v) → V) := Equiv.arrowCongr eN (Equiv.refl V)
    rw [← eArr.sum_comp]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← eN.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [eArr]
  have hK_pos : 0 < K := by
    let u₀ : U := Classical.arbitrary U
    have hdeg₀ : (H.neighborFinset u₀).Nonempty := Finset.card_pos.mp (by
      rw [H.card_neighborFinset_eq_degree u₀, hreg u₀]; omega)
    rcases hdeg₀ with ⟨v₀, hv₀⟩
    have hadj₀ : H.Adj u₀ v₀ := (H.mem_neighborFinset u₀ v₀).mp hv₀
    have hw₀ : 0 < W (φ₀ u₀) (φ₀ v₀) := hedge_pos (div_pos hφ₀_wt hZ_pos) hadj₀
    dsimp only [K]
    rw [matrixHomCount_completeBipartiteGraph_eq_sum hW_symm, Fintype.card_fin]
    let g₀ : Fin d → V := fun _ ↦ φ₀ u₀
    have hy₀ : 0 < ∑ y : V, ∏ i : Fin d, W (g₀ i) y := by
      have hp₀ : 0 < ∏ i : Fin d, W (g₀ i) (φ₀ v₀) := Finset.prod_pos fun _ _ ↦ hw₀
      exact hp₀.trans_le (Finset.single_le_sum (f := fun y : V ↦ ∏ i : Fin d, W (g₀ i) y)
        (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hW_nn _ _) (Finset.mem_univ (φ₀ v₀)))
    exact (pow_pos hy₀ d).trans_le (Finset.single_le_sum
      (f := fun g : Fin d → V ↦ (∑ y : V, ∏ i : Fin d, W (g i) y) ^ d)
      (fun _ _ ↦ pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hW_nn _ _) d)
      (Finset.mem_univ g₀))
  have hlocal : ∀ v : U,
      (1 / (d : ℝ)) * ent (H.neighborFinset v) +
        (ent (insert v (H.neighborFinset v)) - ent (H.neighborFinset v)) +
        (∑ φ : U → V, if 0 < p φ then
          p φ * ∑ u ∈ H.neighborFinset v, Real.log (W (φ u) (φ v)) else 0) ≤
        (1 / (d : ℝ)) * Real.log K := by
    intro v
    let N : Finset U := H.neighborFinset v
    have hvN : v ∉ N := H.notMem_neighborFinset_self v
    let w₁ : ℝ := 1 - 1 / (d : ℝ)
    let w₂ : ℝ := 1 / (d : ℝ)
    have hw₂ : 0 ≤ w₂ := by positivity
    have hw₁ : 0 ≤ w₁ := by
      dsimp only [w₁, w₂]
      have hle1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd_one hd_pos.le
      linarith
    have hKd_pos : 0 < K ^ w₂ := Real.rpow_pos_of_pos hK_pos w₂
    let ρ : (U → V) → ℝ := fun φ ↦
      discMarg p N (N.restrict φ) ^ w₁ * (∏ u : N, W (φ u.1) (φ v)) /
        (K ^ w₂ * discMarg p (insert v N) ((insert v N).restrict φ))
    have hpt : ∀ φ : U → V,
        (if 0 < p φ then
          w₁ * (p φ * Real.log (discMarg p N (N.restrict φ))) -
            p φ * Real.log (discMarg p (insert v N) ((insert v N).restrict φ)) +
            p φ * (∑ u ∈ N, Real.log (W (φ u) (φ v))) - w₂ * (p φ * Real.log K) else 0) ≤
        if 0 < p φ then p φ * ρ φ - p φ else 0 := fun φ ↦ by
      split_ifs with hφ
      · have hpN := discMarg_pos_of_pos hp_nn N hφ
        have hpvN := discMarg_pos_of_pos hp_nn (insert v N) hφ
        have hWu : ∀ u : N, 0 < W (φ u.1) (φ v) := fun u ↦
          hedge_pos hφ ((H.mem_neighborFinset v u.1).mp u.2).symm
        have hprod_pos : 0 < ∏ u : N, W (φ u.1) (φ v) := Finset.prod_pos fun u _ ↦ hWu u
        have hpN_rpow : 0 < discMarg p N (N.restrict φ) ^ w₁ := Real.rpow_pos_of_pos hpN w₁
        have hρ_pos : 0 < ρ φ := div_pos (mul_pos hpN_rpow hprod_pos) (mul_pos hKd_pos hpvN)
        have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hρ_pos) hφ.le
        have hlog_eq : Real.log (ρ φ) =
            w₁ * Real.log (discMarg p N (N.restrict φ)) +
              (∑ u ∈ N, Real.log (W (φ u) (φ v))) - w₂ * Real.log K -
              Real.log (discMarg p (insert v N) ((insert v N).restrict φ)) := by
          dsimp only [ρ]
          rw [Real.log_div (mul_pos hpN_rpow hprod_pos).ne' (mul_pos hKd_pos hpvN).ne',
            Real.log_mul hpN_rpow.ne' hprod_pos.ne', Real.log_mul hKd_pos.ne' hpvN.ne',
            Real.log_rpow hpN, Real.log_rpow hK_pos,
            Real.log_prod fun u _ ↦ (hWu u).ne',
            Finset.sum_coe_sort N (fun u ↦ Real.log (W (φ u) (φ v)))]
          ring
        rw [hlog_eq] at hlog
        linarith
      · norm_num
    have hsum_pt := Finset.sum_le_sum (s := Finset.univ) fun φ _ ↦ hpt φ
    have hLHS :
        (∑ φ : U → V, if 0 < p φ then
          w₁ * (p φ * Real.log (discMarg p N (N.restrict φ))) -
            p φ * Real.log (discMarg p (insert v N) ((insert v N).restrict φ)) +
            p φ * (∑ u ∈ N, Real.log (W (φ u) (φ v))) - w₂ * (p φ * Real.log K) else 0) =
        w₂ * ent N + (ent (insert v N) - ent N) +
          (∑ φ : U → V, if 0 < p φ then p φ * ∑ u ∈ N, Real.log (W (φ u) (φ v)) else 0) -
          w₂ * Real.log K := by
      have h1 :
          (∑ φ : U → V, if 0 < p φ then
            w₁ * (p φ * Real.log (discMarg p N (N.restrict φ))) -
              p φ * Real.log (discMarg p (insert v N) ((insert v N).restrict φ)) +
              p φ * (∑ u ∈ N, Real.log (W (φ u) (φ v))) - w₂ * (p φ * Real.log K) else 0) =
          -w₁ * ent N + ent (insert v N) +
            (∑ φ : U → V, if 0 < p φ then p φ * ∑ u ∈ N, Real.log (W (φ u) (φ v)) else 0) -
            (w₂ * Real.log K) * ∑ φ : U → V, if 0 < p φ then p φ else 0 := by
        rw [hent_sum N, hent_sum (insert v N), Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        split_ifs <;> ring
      rw [h1, hp_pos_sum]
      dsimp only [w₁, w₂]
      ring
    have hRHS :
        (∑ φ : U → V, if 0 < p φ then p φ * ρ φ - p φ else 0) =
          (∑ φ : U → V, if 0 < p φ then p φ * ρ φ else 0) - 1 := by
      have h1 : (∑ φ : U → V, if 0 < p φ then p φ * ρ φ - p φ else 0) =
          (∑ φ : U → V, if 0 < p φ then p φ * ρ φ else 0) -
            ∑ φ : U → V, if 0 < p φ then p φ else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        split_ifs <;> ring
      rw [h1, hp_pos_sum]
    rw [hLHS, hRHS] at hsum_pt
    suffices hρ_sum : (∑ φ : U → V, if 0 < p φ then p φ * ρ φ else 0) ≤ 1 by
      dsimp only [N, w₂] at hsum_pt ⊢
      linarith
    let eIns := insertRestrictEquiv (V := V) hvN
    have heIns_apply : ∀ φ : U → V, eIns ((insert v N).restrict φ) = (N.restrict φ, φ v) :=
      fun _ ↦ rfl
    rw [← Finset.sum_fiberwise Finset.univ (fun φ : U → V ↦ eIns ((insert v N).restrict φ)),
      Fintype.sum_prod_type]
    have hfib : ∀ (f : N → V) (y : V),
        (∑ φ ∈ Finset.univ.filter (fun φ : U → V ↦ eIns ((insert v N).restrict φ) = (f, y)),
          if 0 < p φ then p φ * ρ φ else 0) ≤
        discMarg p N f ^ w₁ * (∏ u : N, W (f u) y) / K ^ w₂ := by
      intro f y
      let g := eIns.symm (f, y)
      by_cases hg0 : discMarg p (insert v N) g = 0
      · have hz :
            (∑ φ ∈ Finset.univ.filter (fun φ : U → V ↦ eIns ((insert v N).restrict φ) = (f, y)),
              if 0 < p φ then p φ * ρ φ else 0) = 0 := by
          refine Finset.sum_eq_zero fun φ hmem ↦ ?_
          have hEq : (insert v N).restrict φ = g := by
            apply eIns.injective
            rw [eIns.apply_symm_apply]
            exact (Finset.mem_filter.mp hmem).2
          split_ifs with hφ
          · exfalso
            have hpos := discMarg_pos_of_pos hp_nn (insert v N) hφ
            rw [hEq] at hpos
            exact hpos.ne' hg0
          · rfl
        rw [hz]
        exact div_nonneg
          (mul_nonneg (Real.rpow_nonneg (discMarg_nonneg hp_nn N f) w₁)
            (Finset.prod_nonneg fun _ _ ↦ hW_nn _ _))
          hKd_pos.le
      · have hg_pos : 0 < discMarg p (insert v N) g :=
          lt_of_le_of_ne (discMarg_nonneg hp_nn _ _) (Ne.symm hg0)
        have hconst :
            ∀ φ ∈ Finset.univ.filter (fun φ : U → V ↦ eIns ((insert v N).restrict φ) = (f, y)),
              (if 0 < p φ then p φ * ρ φ else 0) =
                p φ * (discMarg p N f ^ w₁ * (∏ u : N, W (f u) y) /
                  (K ^ w₂ * discMarg p (insert v N) g)) := by
          intro φ hmem
          have hz : eIns ((insert v N).restrict φ) = (f, y) := (Finset.mem_filter.mp hmem).2
          have hEq : (insert v N).restrict φ = g := by
            apply eIns.injective; rwa [eIns.apply_symm_apply]
          rw [heIns_apply φ] at hz
          obtain ⟨hf_eq, hy_eq⟩ := Prod.mk.inj hz
          have hprod_eq : (∏ u : N, W (φ u.1) (φ v)) = ∏ u : N, W (f u) y := by
            refine Finset.prod_congr rfl fun u _ ↦ ?_
            have hu : φ u.1 = f u := congrFun hf_eq u
            rw [hu, hy_eq]
          split_ifs with hφ
          · dsimp only [ρ]
            rw [hf_eq, hprod_eq, hEq]
          · have hp0 : p φ = 0 := le_antisymm (not_lt.mp hφ) (hp_nn φ)
            simp [hp0]
        rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
        have hmass :
            (∑ φ ∈ Finset.univ.filter (fun φ : U → V ↦ eIns ((insert v N).restrict φ) = (f, y)),
              p φ) = discMarg p (insert v N) g := by
          rw [discMarg_eq_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          have hiff : eIns ((insert v N).restrict φ) = (f, y) ↔ (insert v N).restrict φ = g :=
            ⟨fun h ↦ eIns.injective (by rwa [eIns.apply_symm_apply]),
             fun h ↦ by rw [h, eIns.apply_symm_apply]⟩
          simp only [hiff]
        rw [hmass]
        have hcancel :
            discMarg p (insert v N) g *
              (discMarg p N f ^ w₁ * (∏ u : N, W (f u) y) /
                (K ^ w₂ * discMarg p (insert v N) g)) =
              discMarg p N f ^ w₁ * (∏ u : N, W (f u) y) / K ^ w₂ := by
          field_simp [hKd_pos.ne', hg_pos.ne']
        exact hcancel.le
    refine (Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun y _ ↦ hfib f y).trans ?_
    let degW : (N → V) → ℝ := fun f ↦ ∑ y : V, ∏ u : N, W (f u) y
    have hy_sum : ∀ f : N → V,
        (∑ y : V, discMarg p N f ^ w₁ * (∏ u : N, W (f u) y) / K ^ w₂) =
          discMarg p N f ^ w₁ * degW f / K ^ w₂ := fun f ↦ by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    simp_rw [hy_sum]
    have hf_amgm : ∀ f : N → V,
        discMarg p N f ^ w₁ * degW f / K ^ w₂ ≤
          w₁ * discMarg p N f + w₂ * (degW f ^ d / K) := fun f ↦ by
      have hdeg_nn : 0 ≤ degW f :=
        Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hW_nn _ _
      by_cases hdeg0 : degW f = 0
      · rw [hdeg0, mul_zero, zero_div]
        have h1_nn : 0 ≤ discMarg p N f := discMarg_nonneg hp_nn N f
        positivity
      · have hrew : degW f / K ^ w₂ = (degW f ^ d / K) ^ w₂ := by
          rw [Real.div_rpow (pow_nonneg hdeg_nn d) hK_pos.le w₂, ← Real.rpow_natCast,
            ← Real.rpow_mul hdeg_nn]
          have hexp : (d : ℝ) * w₂ = 1 := mul_one_div_cancel hd_pos.ne'
          rw [hexp, Real.rpow_one]
        rw [mul_div_assoc, hrew]
        exact Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ (discMarg_nonneg hp_nn N f)
          (div_nonneg (pow_nonneg hdeg_nn d) hK_pos.le) (by dsimp only [w₁, w₂]; ring)
    refine (Finset.sum_le_sum fun f _ ↦ hf_amgm f).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
      sum_discMarg_eq p N, hp_sum, ← hK_eq_N v, div_self hK_pos.ne']
    dsimp only [w₁, w₂]
    linarith
  let L : Finset U := Finset.univ.filter fun u ↦ c u = false
  let R : Finset U := Finset.univ.filter fun u ↦ c u = true
  have hLR_union : L ∪ R = Finset.univ := by
    ext u
    cases hcu : c u <;> simp [L, R, hcu]
  have hNR_sub : ∀ v ∈ R, H.neighborFinset v ⊆ L := by
    intro v hv u hu
    have hcv : c v = true := (Finset.mem_filter.mp hv).2
    have hadj : H.Adj v u := (H.mem_neighborFinset v u).mp hu
    have hne : c v ≠ c u := c.valid hadj
    cases hcu : c u
    · simp [L, hcu]
    · exfalso; exact hne (hcv.trans hcu.symm)
  have hL_cov : ∀ u ∈ L, d ≤ (R.filter fun v ↦ u ∈ H.neighborFinset v).card := by
    intro u hu
    have hcu : c u = false := (Finset.mem_filter.mp hu).2
    have hfilt_eq : (R.filter fun v ↦ u ∈ H.neighborFinset v) = H.neighborFinset u := by
      ext v
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
      constructor
      · exact fun ⟨_, huv⟩ ↦ huv.symm
      · intro huv
        refine ⟨?_, huv.symm⟩
        have hne : c u ≠ c v := c.valid huv
        cases hcv : c v
        · exfalso; exact hne (hcu.trans hcv.symm)
        · rfl
    rw [hfilt_eq, H.card_neighborFinset_eq_degree u, hreg u]
  have hshearer : (d : ℝ) * ent L ≤ ∑ v ∈ R, ent (H.neighborFinset v) :=
    hent.natCast_mul_le_sum_of_subset L R (fun v ↦ H.neighborFinset v) hNR_sub hL_cov
  have hteleR :
      ent Finset.univ - ent L ≤
        ∑ v ∈ R, (ent (insert v (H.neighborFinset v)) - ent (H.neighborFinset v)) := by
    rw [← hLR_union]
    exact hent.union_sub_le_sum_insert_sub L R (fun v ↦ H.neighborFinset v) hNR_sub
  have hedge_log_sum :
      (∑ v ∈ R, ∑ φ : U → V,
        if 0 < p φ then p φ * ∑ u ∈ H.neighborFinset v, Real.log (W (φ u) (φ v)) else 0) =
      Real.log Z - ent Finset.univ := by
    rw [Finset.sum_comm]
    have hφ_id : ∀ φ : U → V,
        (∑ v ∈ R, if 0 < p φ then
          p φ * ∑ u ∈ H.neighborFinset v, Real.log (W (φ u) (φ v)) else 0) =
        if 0 < p φ then
          p φ * Real.log Z + p φ * Real.log (discMarg p Finset.univ (Finset.univ.restrict φ))
        else 0 := fun φ ↦ by
      by_cases hφ : 0 < p φ
      · simp only [hφ, ↓reduceIte, ← Finset.mul_sum]
        have hbij :
            (∑ v ∈ R, ∑ u ∈ H.neighborFinset v, Real.log (W (φ u) (φ v))) =
              Real.log (H.matrixHomWeight W φ) := by
          have hRL :
              (∑ v ∈ R, ∑ u ∈ H.neighborFinset v, Real.log (W (φ u) (φ v))) =
                ∑ q' ∈ (R ×ˢ L).filter (fun q' : U × U ↦ H.Adj q'.1 q'.2),
                  Real.log (W (φ q'.2) (φ q'.1)) := by
            conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext u
            simp only [Finset.mem_filter, mem_neighborFinset]
            exact ⟨fun h ↦ ⟨hNR_sub v hv ((H.mem_neighborFinset v u).mpr h), h⟩, fun h ↦ h.2⟩
          rw [hRL, H.matrixHomWeight_eq_prod_edgeFinset,
            Real.log_prod fun e he ↦ by
              induction e using Sym2.ind with
              | _ x y =>
                change symmMatrixEdgeWeight W s(φ x, φ y) ≠ 0
                rw [symmMatrixEdgeWeight_of_isSymm hW_symm]
                exact (hedge_pos hφ (H.mem_edgeFinset.mp he)).ne']
          refine Finset.sum_bij (fun q' _ ↦ s(q'.2, q'.1)) ?_ ?_ ?_ ?_
          · intro q' hq'
            exact H.mem_edgeFinset.mpr
              (show s(q'.2, q'.1) ∈ H.edgeSet from (Finset.mem_filter.mp hq').2.symm)
          · intro q₁ hq₁ q₂ hq₂ hEq
            have hc₁R : c q₁.1 = true :=
              (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).1).2
            have hc₂L : c q₂.2 = false :=
              (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).2).2
            rcases Sym2.eq_iff.mp hEq with ⟨h2, h1⟩ | ⟨_, h12⟩
            · exact Prod.ext h1 h2
            · exfalso
              have hbad := hc₁R.symm.trans (congrArg c h12 |>.trans hc₂L)
              exact Bool.false_ne_true hbad.symm
          · intro e he
            induction e using Sym2.ind with
            | _ x y =>
              have hadj : H.Adj x y := H.mem_edgeFinset.mp he
              have hne : c x ≠ c y := c.valid hadj
              cases hcx : c x <;> cases hcy : c y
              · exact False.elim (hne (hcx.trans hcy.symm))
              · refine ⟨(y, x), ?_, rfl⟩
                simp [R, L, hcx, hcy, hadj.symm]
              · refine ⟨(x, y), ?_, Sym2.eq_swap⟩
                simp [R, L, hcx, hcy, hadj]
              · exact False.elim (hne (hcx.trans hcy.symm))
          · intro q' _
            change Real.log (W (φ q'.2) (φ q'.1)) =
              Real.log (symmMatrixEdgeWeight W s(φ q'.2, φ q'.1))
            rw [symmMatrixEdgeWeight_of_isSymm hW_symm]
        have hwt_eq : H.matrixHomWeight W φ = Z * p φ := by
          dsimp only [p]
          exact (mul_div_cancel₀ _ hZ_pos.ne').symm
        rw [hbij, hwt_eq, Real.log_mul hZ_pos.ne' hφ.ne', discMarg_univ]
        ring
      · simp [hφ]
    simp_rw [hφ_id]
    rw [hent_sum Finset.univ]
    have hZ_sum : Real.log Z = ∑ φ : U → V, if 0 < p φ then p φ * Real.log Z else 0 := by
      have h1 : (∑ φ : U → V, if 0 < p φ then p φ * Real.log Z else 0) =
          (∑ φ : U → V, if 0 < p φ then p φ else 0) * Real.log Z := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        split_ifs <;> ring
      rw [h1, hp_pos_sum, one_mul]
    conv_rhs => rw [hZ_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    split_ifs <;> ring
  have hsum_R := Finset.sum_le_sum (s := R) fun v _ ↦ hlocal v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_R
  rw [hedge_log_sum] at hsum_R
  have hmul_R := mul_le_mul_of_nonneg_left hsum_R hd_pos.le
  have hmul_eq :
      (d : ℝ) *
        ((1 / (d : ℝ)) * (∑ v ∈ R, ent (H.neighborFinset v)) +
          (∑ v ∈ R, (ent (insert v (H.neighborFinset v)) - ent (H.neighborFinset v))) +
          (Real.log Z - ent Finset.univ)) =
      (∑ v ∈ R, ent (H.neighborFinset v)) +
        (d : ℝ) *
          (∑ v ∈ R, (ent (insert v (H.neighborFinset v)) - ent (H.neighborFinset v))) +
        (d : ℝ) * Real.log Z - (d : ℝ) * ent Finset.univ := by
    have hd_inv : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
    calc
      (d : ℝ) *
          ((1 / (d : ℝ)) * (∑ v ∈ R, ent (H.neighborFinset v)) +
            (∑ v ∈ R, (ent (insert v (H.neighborFinset v)) - ent (H.neighborFinset v))) +
            (Real.log Z - ent Finset.univ))
        = ((d : ℝ) * (1 / (d : ℝ))) * (∑ v ∈ R, ent (H.neighborFinset v)) +
            (d : ℝ) *
              (∑ v ∈ R, (ent (insert v (H.neighborFinset v)) - ent (H.neighborFinset v))) +
            (d : ℝ) * Real.log Z - (d : ℝ) * ent Finset.univ := by ring
      _ = _ := by rw [hd_inv, one_mul]
  have hmul_rhs :
      (d : ℝ) * ((1 / (d : ℝ)) * ((R.card : ℝ) * Real.log K)) = (R.card : ℝ) * Real.log K := by
    rw [← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul]
  rw [hmul_eq, hmul_rhs] at hmul_R
  have hmul_tele := mul_le_mul_of_nonneg_left hteleR hd_pos.le
  change (d : ℝ) * Real.log Z ≤ (R.card : ℝ) * Real.log K
  linarith only [hshearer, hmul_tele, hmul_R]

end DiscreteBoltzmannEntropy

/-! ### 2. Public Weighted Galvin–Tetali and Consequences -/

public section GalvinTetaliAndConsequences

/-- **Weighted Galvin–Tetali Bipartite Reverse Sidorenko Theorem**: for every finite `d`-regular
bipartite graph `H` and every nonnegative symmetric matrix `W : Matrix V V ℝ`,
`H.matrixHomCount W ^ (2 * d) ≤ (completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W ^ |U|`. -/
theorem IsBipartite.matrixHomCount_pow_le_completeBipartiteGraph
    {U V : Type*} [Fintype U] [Fintype V] {H : SimpleGraph U} [DecidableRel H.Adj]
    {d : ℕ} (hbip : H.IsBipartite) (hreg : H.IsRegularOfDegree d)
    {W : Matrix V V ℝ} (hW_symm : W.IsSymm) (hW_nn : ∀ x y, 0 ≤ W x y) :
    H.matrixHomCount W ^ (2 * d) ≤
      (_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W ^ Fintype.card U := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [matrixHomCount_of_isEmpty_left]
  · rcases isEmpty_or_nonempty U with hU | hU
    · simp
    · rcases eq_or_lt_of_le (H.matrixHomCount_nonneg hW_nn) with hZ0 | hZ_pos
      · rw [← hZ0, zero_pow (by omega)]
        exact pow_nonneg (matrixHomCount_nonneg _ hW_nn) _
      · obtain ⟨c⟩ := hbip
        let cB : H.Coloring Bool :=
          Coloring.mk (fun u ↦ decide (c u = 1)) fun {u v} hadj hEq ↦ by
            have hne : (c u).1 ≠ (c v).1 := fun h ↦ c.valid hadj (Fin.ext h)
            have h1 := (c u).2
            have h2 := (c v).2
            simp only [decide_eq_decide, Fin.ext_iff, Fin.val_one] at hEq
            omega
        let cFlip : H.Coloring Bool :=
          Coloring.mk (fun u ↦ !cB u) fun hadj hEq ↦ cB.valid hadj (Bool.not_inj hEq)
        have hR := galvinTetali_half_bound hd hreg cB hW_symm hW_nn hZ_pos
        have hL := galvinTetali_half_bound hd hreg cFlip hW_symm hW_nn hZ_pos
        have hcFlip_card :
            (Finset.univ.filter fun u : U ↦ cFlip u = true) =
              Finset.univ.filter fun u : U ↦ cB u = false := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change (!cB u = true) ↔ cB u = false
          cases cB u <;> simp
        rw [hcFlip_card] at hL
        have hcard_sum :
            (Finset.univ.filter fun u : U ↦ cB u = false).card +
              (Finset.univ.filter fun u : U ↦ cB u = true).card = Fintype.card U := by
          have hdisj : Disjoint (Finset.univ.filter fun u : U ↦ cB u = false)
              (Finset.univ.filter fun u : U ↦ cB u = true) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Bool.false_ne_true (h1.symm.trans h2)
          have hunion :
              (Finset.univ.filter fun u : U ↦ cB u = false) ∪
                (Finset.univ.filter fun u : U ↦ cB u = true) = Finset.univ := by
            ext u; cases cB u <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
        have hK_pos : 0 < (_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W := by
          let u₀ : U := Classical.arbitrary U
          have hdeg₀ : (H.neighborFinset u₀).Nonempty := Finset.card_pos.mp (by
            rw [H.card_neighborFinset_eq_degree u₀, hreg u₀]; omega)
          rcases hdeg₀ with ⟨v₀, hv₀⟩
          have hadj₀ : H.Adj u₀ v₀ := (H.mem_neighborFinset u₀ v₀).mp hv₀
          obtain ⟨φ₀, _, hφ₀_wt⟩ :
              ∃ φ₀ ∈ (Finset.univ : Finset (U → V)), 0 < H.matrixHomWeight W φ₀ := by
            by_contra! hall
            have hZ0 : H.matrixHomCount W = 0 := by
              rw [H.matrixHomCount_eq_sum]
              exact Finset.sum_eq_zero fun φ hφ ↦
                le_antisymm (hall φ hφ) (H.matrixHomWeight_nonneg hW_nn φ)
            exact hZ_pos.ne' hZ0
          have hw₀ : 0 < W (φ₀ u₀) (φ₀ v₀) := by
            by_contra hnot
            have hw0 : W (φ₀ u₀) (φ₀ v₀) = 0 := le_antisymm (not_lt.mp hnot) (hW_nn _ _)
            have hwt0 : H.matrixHomWeight W φ₀ = 0 := by
              rw [H.matrixHomWeight_eq_prod_edgeFinset]
              refine Finset.prod_eq_zero
                (H.mem_edgeFinset.mpr (show s(u₀, v₀) ∈ H.edgeSet from hadj₀)) ?_
              change symmMatrixEdgeWeight W s(φ₀ u₀, φ₀ v₀) = 0
              rw [symmMatrixEdgeWeight_of_isSymm hW_symm, hw0]
            exact hφ₀_wt.ne' hwt0
          rw [matrixHomCount_completeBipartiteGraph_eq_sum hW_symm, Fintype.card_fin]
          let g₀ : Fin d → V := fun _ ↦ φ₀ u₀
          have hy₀ : 0 < ∑ y : V, ∏ i : Fin d, W (g₀ i) y :=
            (Finset.prod_pos fun _ _ ↦ hw₀).trans_le
              (Finset.single_le_sum (f := fun y : V ↦ ∏ i : Fin d, W (g₀ i) y)
                (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hW_nn _ _) (Finset.mem_univ (φ₀ v₀)))
          exact (pow_pos hy₀ d).trans_le (Finset.single_le_sum
            (f := fun g : Fin d → V ↦ (∑ y : V, ∏ i : Fin d, W (g i) y) ^ d)
            (fun _ _ ↦ pow_nonneg (Finset.sum_nonneg fun _ _ ↦
              Finset.prod_nonneg fun _ _ ↦ hW_nn _ _) d) (Finset.mem_univ g₀))
        have hlog_le :
            Real.log (H.matrixHomCount W ^ (2 * d)) ≤
              Real.log ((_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W ^
                Fintype.card U) := by
          rw [Real.log_pow, Real.log_pow, ← hcard_sum]
          push_cast
          linarith
        exact (Real.log_le_log_iff (pow_pos hZ_pos _) (pow_pos hK_pos _)).mp hlog_le

/-- Normalized-exponent Weighted Galvin–Tetali Bipartite Reverse Sidorenko Theorem: for every
nonempty finite `d`-regular bipartite graph `H` (`1 ≤ d`) and nonnegative symmetric matrix `W`,
`(H.matrixHomCount W) ^ (1 / |U|) ≤ (hom(K_{d, d}, W)) ^ (1 / (2d))`. -/
theorem IsBipartite.matrixHomCount_rpow_le_completeBipartiteGraph
    {U V : Type*} [Fintype U] [Nonempty U] [Fintype V]
    {H : SimpleGraph U} [DecidableRel H.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hbip : H.IsBipartite) (hreg : H.IsRegularOfDegree d)
    {W : Matrix V V ℝ} (hW_symm : W.IsSymm) (hW_nn : ∀ x y, 0 ≤ W x y) :
    (H.matrixHomCount W) ^ (1 / (Fintype.card U : ℝ)) ≤
      ((_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W) ^ (1 / (2 * d : ℝ)) := by
  have hpow := hbip.matrixHomCount_pow_le_completeBipartiteGraph hreg hW_symm hW_nn
  have hn_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have h2d_pos : (0 : ℝ) < 2 * d := by positivity
  have hexp_nn : (0 : ℝ) ≤ 1 / ((2 * d : ℝ) * (Fintype.card U : ℝ)) := by positivity
  have hZ_nn : 0 ≤ H.matrixHomCount W := H.matrixHomCount_nonneg hW_nn
  have hK_nn : 0 ≤ (_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W :=
    matrixHomCount_nonneg _ hW_nn
  have hrpow := Real.rpow_le_rpow (pow_nonneg hZ_nn _) hpow hexp_nn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hZ_nn, ← Real.rpow_natCast, ← Real.rpow_mul hK_nn]
    at hrpow
  have h1 : ((2 * d : ℕ) : ℝ) * (1 / ((2 * d : ℝ) * (Fintype.card U : ℝ))) =
      1 / (Fintype.card U : ℝ) := by
    push_cast
    field_simp [h2d_pos.ne', hn_pos.ne']
  have h2 : (Fintype.card U : ℝ) * (1 / ((2 * d : ℝ) * (Fintype.card U : ℝ))) =
      1 / (2 * d : ℝ) := by
    field_simp [h2d_pos.ne', hn_pos.ne']
  rwa [h1, h2] at hrpow

/-- **Galvin–Tetali Proper Coloring Theorem** (Galvin–Tetali 2004): for every finite `d`-regular
bipartite graph `H` and every `q : ℕ`,
`Nat.card (H.Coloring (Fin q)) ^ (2 * d) ≤ Nat.card (K_{d, d}.Coloring (Fin q)) ^ |U|`. -/
theorem IsBipartite.card_coloring_pow_le_completeBipartiteGraph
    {U : Type*} [Fintype U] {H : SimpleGraph U} [DecidableRel H.Adj]
    {d : ℕ} (hbip : H.IsBipartite) (hreg : H.IsRegularOfDegree d) (q : ℕ) :
    Nat.card (H.Coloring (Fin q)) ^ (2 * d) ≤
      Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin q)) ^
        Fintype.card U := by
  have hW_nn : ∀ i j : Fin q, (0 : ℝ) ≤ (⊤ : SimpleGraph (Fin q)).adjMatrix ℝ i j := fun i j ↦ by
    rw [adjMatrix_apply]
    split_ifs <;> norm_num
  have hreal := hbip.matrixHomCount_pow_le_completeBipartiteGraph hreg
    (⊤ : SimpleGraph (Fin q)).isSymm_adjMatrix hW_nn
  rw [matrixHomCount_top_adjMatrix_eq_natCard_coloring,
    matrixHomCount_top_adjMatrix_eq_natCard_coloring, ← Nat.cast_pow, ← Nat.cast_pow] at hreal
  exact Nat.cast_le.mp hreal

/-- **Kahn–Zhao Independent-Set Reverse Sidorenko Theorem (`K_{d, d}` form)** (Kahn 2001; Zhao
2010): for every finite `d`-regular simple graph `H` (not necessarily bipartite!),
`H.indepSets.card ^ (2 * d) ≤ (K_{d, d}).indepSets.card ^ |U|`. -/
theorem IsRegularOfDegree.card_indepSets_pow_le_completeBipartiteGraph
    {U : Type*} [Fintype U] {H : SimpleGraph U} [DecidableRel H.Adj]
    {d : ℕ} (hreg : H.IsRegularOfDegree d) :
    H.indepSets.card ^ (2 * d) ≤
      (_root_.completeBipartiteGraph (Fin d) (Fin d)).indepSets.card ^ Fintype.card U := by
  rw [card_indepSets_completeBipartiteGraph]
  exact hreg.card_indepSets_pow_two_mul_le

/-- Normalized-exponent **Kahn–Zhao Independent-Set Reverse Sidorenko Bound (`K_{d, d}` form)**:
for every nonempty finite `d`-regular simple graph `H` (`1 ≤ d`),
`(H.indepSets.card : ℝ) ^ (1 / |U|) ≤ (K_{d, d}.indepSets.card : ℝ) ^ (1 / (2d))`. -/
theorem IsRegularOfDegree.card_indepSets_rpow_le_completeBipartiteGraph
    {U : Type*} [Fintype U] [Nonempty U] {H : SimpleGraph U} [DecidableRel H.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hreg : H.IsRegularOfDegree d) :
    (H.indepSets.card : ℝ) ^ (1 / (Fintype.card U : ℝ)) ≤
      ((_root_.completeBipartiteGraph (Fin d) (Fin d)).indepSets.card : ℝ) ^ (1 / (2 * d : ℝ)) := by
  have hpow : (H.indepSets.card : ℝ) ^ (2 * d) ≤
      ((_root_.completeBipartiteGraph (Fin d) (Fin d)).indepSets.card : ℝ) ^ Fintype.card U := by
    exact_mod_cast hreg.card_indepSets_pow_le_completeBipartiteGraph
  have hn_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have h2d_pos : (0 : ℝ) < 2 * d := by positivity
  have hexp_nn : (0 : ℝ) ≤ 1 / ((2 * d : ℝ) * (Fintype.card U : ℝ)) := by positivity
  have h1_nn : (0 : ℝ) ≤ H.indepSets.card := Nat.cast_nonneg _
  have h2_nn : (0 : ℝ) ≤ (_root_.completeBipartiteGraph (Fin d) (Fin d)).indepSets.card :=
    Nat.cast_nonneg _
  have hrpow := Real.rpow_le_rpow (pow_nonneg h1_nn _) hpow hexp_nn
  rw [← Real.rpow_natCast, ← Real.rpow_mul h1_nn, ← Real.rpow_natCast, ← Real.rpow_mul h2_nn]
    at hrpow
  have he1 : ((2 * d : ℕ) : ℝ) * (1 / ((2 * d : ℝ) * (Fintype.card U : ℝ))) =
      1 / (Fintype.card U : ℝ) := by
    push_cast
    field_simp [h2d_pos.ne', hn_pos.ne']
  have he2 : (Fintype.card U : ℝ) * (1 / ((2 * d : ℝ) * (Fintype.card U : ℝ))) =
      1 / (2 * d : ℝ) := by
    field_simp [h2d_pos.ne', hn_pos.ne']
  rwa [he1, he2] at hrpow

/-- **Conditional Deduction of Coloring Reverse Sidorenko from Zhao's Swapping Conjecture**
(Zhao 2011): assuming `SimpleGraph.ZhaoColoringSwapConjecture`, every finite `d`-regular simple
graph `H` and integer `q ≥ 2` satisfies
`Nat.card (H.Coloring (Fin q)) ^ (2 * d) ≤ Nat.card (K_{d, d}.Coloring (Fin q)) ^ |U|`. -/
theorem ZhaoColoringSwapConjecture.card_coloring_pow_le_completeBipartiteGraph
    (hZ : ZhaoColoringSwapConjecture)
    {U : Type*} [Fintype U] {H : SimpleGraph U} [DecidableRel H.Adj]
    {d : ℕ} (hreg : H.IsRegularOfDegree d) {q : ℕ} (hq : 2 ≤ q) :
    Nat.card (H.Coloring (Fin q)) ^ (2 * d) ≤
      Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin q)) ^
        Fintype.card U := by
  classical
  have hswap :
      Nat.card (H.Coloring (Fin q)) ^ 2 ≤ Nat.card (H.bipartiteDoubleCover.Coloring (Fin q)) :=
    zhaoColoringSwapConjecture_iff_forall_finite.mp hZ H q hq
  have hreg2 : H.bipartiteDoubleCover.IsRegularOfDegree d :=
    H.isRegularOfDegree_bipartiteDoubleCover_iff.mpr hreg
  have hbip_bound :=
    H.isBipartite_bipartiteDoubleCover.card_coloring_pow_le_completeBipartiteGraph hreg2 q
  rw [Fintype.card_sum, ← two_mul] at hbip_bound
  have hsq :
      (Nat.card (H.Coloring (Fin q)) ^ (2 * d)) ^ 2 ≤
        (Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin q)) ^
          Fintype.card U) ^ 2 := by
    calc
      (Nat.card (H.Coloring (Fin q)) ^ (2 * d)) ^ 2
        = (Nat.card (H.Coloring (Fin q)) ^ 2) ^ (2 * d) := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ Nat.card (H.bipartiteDoubleCover.Coloring (Fin q)) ^ (2 * d) :=
          Nat.pow_le_pow_left hswap _
      _ ≤ Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin q)) ^
            (2 * Fintype.card U) := hbip_bound
      _ = (Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin q)) ^
            Fintype.card U) ^ 2 := by rw [mul_comm, pow_mul]
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq

end GalvinTetaliAndConsequences

end SimpleGraph
