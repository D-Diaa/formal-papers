/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import PaperLib.Probability.Concentration.ChernoffKL
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Edge Independence, Binomial Laws, and Concentration in `G(V, p)`

This module connects Mathlib's binomial random graph measure `G(V, p)`
(`SimpleGraph.binomialRandom V p`) with `ProbabilityTheory.erdosRenyiMeasure V p` and establishes
exact binomial laws, multiplicative and binary-KL Chernoff tail bounds, isolated-vertex union
bounds, and disjoint-edge-block pair factorization bounds for finite vertex types `V`:

- **Binomial lower-tail sum bounds**: `ProbabilityTheory.map_cast_binomial_real_Iic`,
  `ProbabilityTheory.binomial_real_Iic_le_of_le_succ_mul`,
  `ProbabilityTheory.binomial_real_Iic_le_of_le_mul`, and
  `ProbabilityTheory.map_cast_binomial_real_Iic_le_of_le_mul`.
- **Measure identification and edge independence**:
  `SimpleGraph.binomialRandom_eq_erdosRenyiMeasure`, `SimpleGraph.iIndepFun_edge_binomialRandom`,
  and `SimpleGraph.hasLaw_edge_binomialRandom`.
- **Exact binomial laws for edge subsets and degrees**:
  `SimpleGraph.hasLaw_card_edgeFilter_binomialRandom`,
  `SimpleGraph.hasLaw_card_neighbor_inter_binomialRandom`, and
  `SimpleGraph.hasLaw_cast_degree_binomialRandom`.
- **Multiplicative and binary-KL Chernoff tail bounds**:
  `SimpleGraph.binomialRandom_card_edgeFilter_ge_le`,
  `SimpleGraph.binomialRandom_card_edgeFilter_le_le`,
  `SimpleGraph.binomialRandom_card_neighbor_inter_ge_le`,
  `SimpleGraph.binomialRandom_card_neighbor_inter_le_le`,
  `SimpleGraph.binomialRandom_card_edgeFilter_ge_le_exp_binaryKLDiv`,
  `SimpleGraph.binomialRandom_card_edgeFilter_le_le_exp_binaryKLDiv`,
  `SimpleGraph.binomialRandom_card_neighbor_inter_ge_le_exp_binaryKLDiv`, and
  `SimpleGraph.binomialRandom_card_neighbor_inter_le_le_exp_binaryKLDiv`.
- **Isolated vertices, disjoint-edge-block pair bounds, and `Fin 3` witness**:
  `SimpleGraph.binomialRandom_exists_degree_eq_zero_le`,
  `SimpleGraph.binomialRandom_adj_and_degree_le_le`,
  `SimpleGraph.binomialRandom_common_neighbor_and_degree_le_le`, and
  `SimpleGraph.exists_nontrivial_binomialRandom_concentration_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

/-! ### 1. Binomial Lower-Tail Sum Bounds -/

namespace ProbabilityTheory

private lemma monotone_on_Iic_of_step {b : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ j, j < k → b j ≤ b (j + 1)) : ∀ j ≤ k, b j ≤ b k := by
  induction k with
  | zero => intro j hj; rcases Nat.le_zero.mp hj with rfl; exact le_rfl
  | succ k ih =>
    intro j hj
    rcases Nat.le_succ_iff.mp hj with hjk | rfl
    · exact (ih (fun i hi ↦ hstep i (hi.trans (Nat.lt_succ_self k))) j hjk).trans
        (hstep k (Nat.lt_succ_self k))
    · exact le_rfl

/-- Pushing `Bin(n, p)` forward along `Nat.cast : ℕ → ℝ` preserves the real measure of
`Set.Iic b`. -/
theorem map_cast_binomial_real_Iic (n b : ℕ) (p : unitInterval) :
    Bin(ℝ, n, p).real (Set.Iic (b : ℝ)) = Bin(n, p).real (Set.Iic b) := by
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1; ext k; simp

/-- Binomial lower-tail polynomial bound up to `k ≤ n` when `k ≤ (n + 1) * p`:
`Bin(n, p).real (Set.Iic k) ≤ (k + 1) * (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)`. -/
theorem binomial_real_Iic_le_of_le_succ_mul {n k : ℕ} {p : unitInterval}
    (hkn : k ≤ n) (hk : (k : ℝ) ≤ ((n : ℝ) + 1) * (p : ℝ)) :
    Bin(n, p).real (Set.Iic k) ≤
      ((k : ℝ) + 1) * (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  rw [binomial_real_Iic_eq_sum]
  let b : ℕ → ℝ := fun j ↦ (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j)
  have hrhs : ((k : ℝ) + 1) * (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) =
      ((k : ℝ) + 1) * b k := by dsimp only [b]; ring
  rw [hrhs]
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  rcases (unitInterval.le_one p).eq_or_lt with hp_eq | hp_lt
  · rcases hkn.eq_or_lt with rfl | hkn_lt
    · have hsum : ∑ j ∈ Finset.range (k + 1), b j = 1 := by
        rw [← binomial_real_Iic_eq_sum]
        have huniv : (Set.Iic k : Set ℕ) =ᵐ[Bin(k, p)] Set.univ := by
          filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(k, p)))] with j hj
          exact ⟨fun _ ↦ trivial, fun _ ↦ hj⟩
        rw [measureReal_congr huniv, probReal_univ]
      rw [hsum, show b k = 1 by simp [b, hp_eq], mul_one]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · have hzero : ∀ j ∈ Finset.range (k + 1), b j = 0 := fun j hj ↦ by
        have hj_lt : j < n := (Finset.mem_range.mp hj).trans_le hkn_lt
        simp [b, hp_eq, zero_pow (show n - j ≠ 0 by omega)]
      rw [Finset.sum_eq_zero hzero, hzero k (Finset.mem_range.mpr (Nat.lt_succ_self k)), mul_zero]
  · have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
    have hstep : ∀ j, j < k → b j ≤ b (j + 1) := fun j hj ↦ by
      have hj_lt_n : j < n := hj.trans_le hkn
      have hden_pos : (0 : ℝ) < ((j : ℝ) + 1) * (1 - (p : ℝ)) := by positivity
      have hchoose : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
          (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n j
      have hsub_eq : n - j = (n - (j + 1)) + 1 := by omega
      have hpow_q : (1 - (p : ℝ)) ^ (n - j) =
          (1 - (p : ℝ)) ^ (n - (j + 1)) * (1 - (p : ℝ)) := by conv_lhs => rw [hsub_eq, pow_succ]
      have hid : ((j : ℝ) + 1) * (1 - (p : ℝ)) * b (j + 1) =
          ((n - j : ℕ) : ℝ) * (p : ℝ) * b j := by
        dsimp only [b]; rw [pow_succ (p : ℝ) j, hpow_q]
        calc ((j : ℝ) + 1) * (1 - (p : ℝ)) *
              ((n.choose (j + 1) : ℝ) * ((p : ℝ) ^ j * (p : ℝ)) *
                (1 - (p : ℝ)) ^ (n - (j + 1)))
            = ((n.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * (p : ℝ) * (p : ℝ) ^ j *
                (1 - (p : ℝ)) ^ (n - (j + 1)) * (1 - (p : ℝ)) := by ring
          _ = ((n - j : ℕ) : ℝ) * (p : ℝ) * ((n.choose j : ℝ) * (p : ℝ) ^ j *
                ((1 - (p : ℝ)) ^ (n - (j + 1)) * (1 - (p : ℝ)))) := by rw [hchoose]; ring
      have hjkR : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
      have hrate : ((j : ℝ) + 1) * (1 - (p : ℝ)) ≤ ((n - j : ℕ) : ℝ) * (p : ℝ) := by
        rw [Nat.cast_sub hj_lt_n.le]; linarith
      exact le_of_mul_le_mul_left
        (hid ▸ mul_le_mul_of_nonneg_right hrate (by dsimp only [b]; positivity)) hden_pos
    have hle_k := monotone_on_Iic_of_step hstep
    calc ∑ j ∈ Finset.range (k + 1), b j ≤ ∑ _j ∈ Finset.range (k + 1), b k :=
          Finset.sum_le_sum fun j hj ↦ hle_k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((k : ℝ) + 1) * b k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **Binomial lower-tail polynomial upper bound**: whenever `(k : ℝ) ≤ (n : ℝ) * (p : ℝ)`,
`Bin(n, p).real (Set.Iic k) ≤ (k + 1) * (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)`. -/
theorem binomial_real_Iic_le_of_le_mul {n k : ℕ} {p : unitInterval}
    (hk : (k : ℝ) ≤ (n : ℝ) * (p : ℝ)) :
    Bin(n, p).real (Set.Iic k) ≤
      ((k : ℝ) + 1) * (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  have hkn : k ≤ n := by
    exact_mod_cast hk.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) (unitInterval.le_one p))
  exact binomial_real_Iic_le_of_le_succ_mul hkn
    (hk.trans (mul_le_mul_of_nonneg_right (by linarith) (unitInterval.nonneg p)))

/-- Real-cast version of `ProbabilityTheory.binomial_real_Iic_le_of_le_mul` for
`Bin(ℝ, n, p)`. -/
theorem map_cast_binomial_real_Iic_le_of_le_mul {n k : ℕ} {p : unitInterval}
    (hk : (k : ℝ) ≤ (n : ℝ) * (p : ℝ)) :
    Bin(ℝ, n, p).real (Set.Iic (k : ℝ)) ≤
      ((k : ℝ) + 1) * (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  rw [map_cast_binomial_real_Iic]
  exact binomial_real_Iic_le_of_le_mul hk

end ProbabilityTheory

/-! ### 2. Measure Identification and Edge Independence in `G(V, p)` -/

namespace SimpleGraph

section MeasureIdentification

/-- Mathlib's binomial random graph measure `G(V, p)` coincides with
`ProbabilityTheory.erdosRenyiMeasure V p` for every finite vertex type `V`. -/
theorem binomialRandom_eq_erdosRenyiMeasure (V : Type*) [Fintype V] (p : unitInterval) :
    G(V, p) = ProbabilityTheory.erdosRenyiMeasure V p := by
  classical
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [binomialRandom_singleton]
  let ι := {e : Sym2 V // ¬ e.IsDiag}
  let ω : ι → Bool := (edgeBoolEquiv V).symm G
  have hmap : ProbabilityTheory.erdosRenyiMeasure V p {G} = bernoulliHomMeasure ι p {ω} := by
    have hcoe : (⇑(edgeBoolEquiv V) : (ι → Bool) → SimpleGraph V) =
        ⇑(edgeBoolMeasurableEquiv V) := rfl
    rw [erdosRenyiMeasure_def, hcoe,
      Measure.map_apply (edgeBoolMeasurableEquiv V).measurable (measurableSet_singleton G)]
    congr 1; ext ω'
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ω]
    exact (edgeBoolEquiv V).eq_symm_apply.symm
  rw [hmap, bernoulliHomMeasure_def, bernoulliProdMeasure_singleton]
  let E : Finset ι := Finset.univ.filter fun e : ι ↦ e.1 ∈ G.edgeSet
  have hE_eq : ∀ e : ι, (ω e = true) ↔ e ∈ E := fun e ↦ by
    simp [E, ω, edgeBoolEquiv_symm_apply_eq_true]
  have hprod : (∏ e : ι, if ω e then (unitInterval.toNNReal p : ℝ≥0∞)
        else (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞)) =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ E.card *
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (Fintype.card ι - E.card) := by
    have hite : (∏ e : ι, if ω e then (unitInterval.toNNReal p : ℝ≥0∞)
          else (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞)) =
        ∏ e : ι, if e ∈ E then (unitInterval.toNNReal p : ℝ≥0∞)
          else (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ E
      · simp [he, (hE_eq e).mpr he]
      · simp [he, Bool.eq_false_iff.mpr (mt (hE_eq e).mp he)]
    rw [hite, Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.sdiff_eq_filter,
      Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ]
  have hE_card : E.card = G.edgeSet.ncard := by
    have himg : (Subtype.val '' (E : Set ι)) = G.edgeSet := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨edgeSet_subset_compl_diagSet G he, he⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hcard_ι : Fintype.card ι = (Nat.card V).choose 2 := by
    rw [Nat.card_eq_fintype_card]; exact Sym2.card_subtype_not_diag
  rw [hprod, hE_card, hcard_ι]

end MeasureIdentification

section EdgeIndependenceAndLaws

private lemma measurable_bool_edge_binomialRandom (V : Type*)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    Measurable (fun G : SimpleGraph V ↦ by classical exact decide (e.1 ∈ G.edgeSet)) := by
  obtain ⟨u, v, huv⟩ : ∃ u v : V, s(u, v) = e.1 :=
    ⟨(Quot.out e.1).1, (Quot.out e.1).2, Quot.out_eq e.1⟩
  have hcomp : (fun G : SimpleGraph V ↦ by classical exact decide (e.1 ∈ G.edgeSet)) =
      (fun q : Prop ↦ by classical exact decide q) ∘ (fun G : SimpleGraph V ↦ G.Adj u v) := by
    ext G; classical
    rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← huv,
      mem_edgeSet]
  rw [hcomp]
  exact (measurable_of_countable _).comp (measurable_iff_adj.1 measurable_id u v)

private lemma iIndepFun_bool_edge_binomialRandom (V : Type*) [Finite V] (p : unitInterval) :
    ProbabilityTheory.iIndepFun
      (fun (e : {e : Sym2 V // ¬ e.IsDiag}) (G : SimpleGraph V) ↦
        (by classical exact decide (e.1 ∈ G.edgeSet) : Bool))
      G(V, p) := by
  classical
  have := Fintype.ofFinite V
  let ι := {e : Sym2 V // ¬ e.IsDiag}
  let Φ := edgeBoolMeasurableEquiv V
  let X : ι → SimpleGraph V → Bool := fun e G ↦ decide (e.1 ∈ G.edgeSet)
  have hX_meas : ∀ e : ι, Measurable (X e) := measurable_bool_edge_binomialRandom V
  have hX_eq : ∀ e : ι, X e = (fun ω : ι → Bool ↦ ω e) ∘ Φ.symm := fun e ↦ by
    ext G; simp only [X, Φ, Function.comp_apply, edgeBoolMeasurableEquiv_symm_apply]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, edgeBoolEquiv_symm_apply_eq_true]
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun e ↦ (hX_meas e).aemeasurable),
    binomialRandom_eq_erdosRenyiMeasure, erdosRenyiMeasure_def]
  have hcoe : (⇑(edgeBoolEquiv V) : (ι → Bool) → SimpleGraph V) = ⇑Φ := rfl
  rw [hcoe]
  have hcomp_all : (fun (G : SimpleGraph V) (e : ι) ↦ X e G) = Φ.symm := by
    ext G e; exact congrArg (fun f ↦ f G) (hX_eq e)
  have hmap_all :
      ((bernoulliHomMeasure ι p).map Φ).map (fun (G : SimpleGraph V) (e : ι) ↦ X e G) =
        bernoulliHomMeasure ι p := by
    rw [hcomp_all, Measure.map_map Φ.symm.measurable Φ.measurable]
    have hid : ⇑Φ.symm ∘ ⇑Φ = id := by ext ω e; exact congrFun (Φ.left_inv ω) e
    rw [hid, Measure.map_id]
  rw [hmap_all]
  have hpi : bernoulliHomMeasure ι p =
      Measure.pi (fun e : ι ↦ ((bernoulliHomMeasure ι p).map Φ).map (X e)) := by
    have hmap_e : ∀ e : ι,
        ((bernoulliHomMeasure ι p).map Φ).map (X e) = Ber(true, false, p) := fun e ↦ by
      rw [hX_eq e, Measure.map_map ((measurable_pi_apply e).comp Φ.symm.measurable) Φ.measurable]
      have hid_e : ((fun ω : ι → Bool ↦ ω e) ∘ Φ.symm) ∘ Φ = fun ω : ι → Bool ↦ ω e := by
        ext ω; exact congrFun (Φ.left_inv ω) e
      rw [hid_e, bernoulliHomMeasure_def, map_eval_bernoulliProdMeasure]
    simp_rw [hmap_e]; rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]
  convert hpi

private lemma hasLaw_bool_edge_binomialRandom (V : Type*) [Finite V] (p : unitInterval)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    ProbabilityTheory.HasLaw
      (fun G : SimpleGraph V ↦ (by classical exact decide (e.1 ∈ G.edgeSet) : Bool))
      Ber(true, false, p)
      G(V, p) := by
  classical
  have := Fintype.ofFinite V
  let Φ := edgeBoolMeasurableEquiv V
  refine ⟨(measurable_bool_edge_binomialRandom V e).aemeasurable, ?_⟩
  rw [binomialRandom_eq_erdosRenyiMeasure, erdosRenyiMeasure_def]
  have hcoe : (⇑(edgeBoolEquiv V) : ({e : Sym2 V // ¬ e.IsDiag} → Bool) → SimpleGraph V) =
      ⇑Φ := rfl
  rw [hcoe, Measure.map_map (measurable_bool_edge_binomialRandom V e) Φ.measurable]
  have hcomp : ((fun G : SimpleGraph V ↦ decide (e.1 ∈ G.edgeSet)) ∘ Φ) =
      fun ω : {e : Sym2 V // ¬ e.IsDiag} → Bool ↦ ω e := by
    ext ω; simp [Φ, edgeBoolMeasurableEquiv_apply, edgeBoolEquiv_mem_edgeSet]
  rw [hcomp, bernoulliHomMeasure_def, map_eval_bernoulliProdMeasure]

private lemma bool_edge_comp_eq {V α : Type*} (f : Bool → α) (t f' : α)
    (ht : f true = t) (hf : f false = f') :
    (fun (e : {e : Sym2 V // ¬ e.IsDiag}) ↦
      f ∘ fun G : SimpleGraph V ↦ (by classical exact decide (e.1 ∈ G.edgeSet) : Bool)) =
    fun (e : {e : Sym2 V // ¬ e.IsDiag}) (G : SimpleGraph V) ↦
      (by classical exact if e.1 ∈ G.edgeSet then t else f' : α) := by
  ext e G; classical
  by_cases h : e.1 ∈ G.edgeSet <;> simp [h, ht, hf]

/-- **Mutual independence of edge indicators in `G(V, p)`**: across all non-diagonal unordered
pairs `e : {e : Sym2 V // ¬ e.IsDiag}`, the real-valued edge indicators
`fun G : SimpleGraph V ↦ if e.1 ∈ G.edgeSet then (1 : ℝ) else 0` are mutually independent under
`G(V, p)`. -/
theorem iIndepFun_edge_binomialRandom (V : Type*) [Finite V] (p : unitInterval) :
    ProbabilityTheory.iIndepFun
      (fun (e : {e : Sym2 V // ¬ e.IsDiag}) (G : SimpleGraph V) ↦
        (by classical exact if e.1 ∈ G.edgeSet then (1 : ℝ) else 0 : ℝ))
      G(V, p) := by
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  rw [← bool_edge_comp_eq φ 1 0 rfl rfl]
  exact (iIndepFun_bool_edge_binomialRandom V p).comp (γ := fun _ ↦ ℝ)
    (mγ := fun _ ↦ inferInstance) (fun _ ↦ φ) (fun _ ↦ measurable_of_countable φ)

/-- **Bernoulli marginal law of each edge indicator in `G(V, p)`**: for each non-diagonal pair
`e : {e : Sym2 V // ¬ e.IsDiag}`, `fun G : SimpleGraph V ↦ if e.1 ∈ G.edgeSet then (1 : ℝ) else 0`
has law `Ber((1 : ℝ), 0, p)` under `G(V, p)`. -/
theorem hasLaw_edge_binomialRandom (V : Type*) [Finite V] (p : unitInterval)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    ProbabilityTheory.HasLaw
      (fun G : SimpleGraph V ↦ (by classical exact if e.1 ∈ G.edgeSet then (1 : ℝ) else 0 : ℝ))
      Ber((1 : ℝ), 0, p)
      G(V, p) := by
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hφ : ProbabilityTheory.HasLaw φ Ber((1 : ℝ), 0, p) Ber(true, false, p) :=
    ⟨(measurable_of_countable φ).aemeasurable, by simp [φ]⟩
  rw [← congrFun (bool_edge_comp_eq φ 1 0 rfl rfl) e]
  exact hφ.comp (hasLaw_bool_edge_binomialRandom V p e)

private lemma hasLaw_nat_card_edgeFilter_binomialRandom (V : Type*) [Finite V] (p : unitInterval)
    (E : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    ProbabilityTheory.HasLaw
      (fun G : SimpleGraph V ↦ (by classical exact (E.filter fun e ↦ e.1 ∈ G.edgeSet).card : ℕ))
      Bin(E.card, p)
      G(V, p) := by
  let ψ : Bool → ℕ := fun b ↦ if b then 1 else 0
  have hind_nat : ProbabilityTheory.iIndepFun
      (fun (e : {e : Sym2 V // ¬ e.IsDiag}) (G : SimpleGraph V) ↦
        (by classical exact if e.1 ∈ G.edgeSet then (1 : ℕ) else 0 : ℕ))
      G(V, p) := by
    rw [← bool_edge_comp_eq ψ 1 0 rfl rfl]
    exact (iIndepFun_bool_edge_binomialRandom V p).comp (γ := fun _ ↦ ℕ)
      (mγ := fun _ ↦ inferInstance) (fun _ ↦ ψ) (fun _ ↦ measurable_of_countable ψ)
  have hlaw_nat : ∀ e : {e : Sym2 V // ¬ e.IsDiag}, ProbabilityTheory.HasLaw
      (fun G : SimpleGraph V ↦ (by classical exact if e.1 ∈ G.edgeSet then (1 : ℕ) else 0 : ℕ))
      Ber((1 : ℕ), 0, p) G(V, p) := fun e ↦ by
    have hψ : ProbabilityTheory.HasLaw ψ Ber((1 : ℕ), 0, p) Ber(true, false, p) :=
      ⟨(measurable_of_countable ψ).aemeasurable, by simp [ψ]⟩
    rw [← congrFun (bool_edge_comp_eq ψ 1 0 rfl rfl) e]
    exact hψ.comp (hasLaw_bool_edge_binomialRandom V p e)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (hind_nat.precomp (g := ((↑) : E → {e : Sym2 V // ¬ e.IsDiag})) Subtype.val_injective)
    (fun e : E ↦ hlaw_nat e.1)
  rw [Fintype.card_coe] at hsum
  have hcard_eq : (fun G : SimpleGraph V ↦
        ∑ e : E, (by classical exact if e.1.1 ∈ G.edgeSet then (1 : ℕ) else 0 : ℕ)) =
      fun G : SimpleGraph V ↦
        (by classical exact (E.filter fun e ↦ e.1 ∈ G.edgeSet).card : ℕ) := by
    ext G; classical
    rw [Finset.sum_coe_sort E (fun e ↦ if e.1 ∈ G.edgeSet then (1 : ℕ) else 0),
      Finset.card_filter]
  rwa [hcard_eq] at hsum

/-- **Exact binomial law for edge-subset counts in `G(V, p)`**: for any finset
`E : Finset {e : Sym2 V // ¬ e.IsDiag}`, the number of present edges in `E` has law
`Bin(ℝ, E.card, p)` under `G(V, p)`. -/
theorem hasLaw_card_edgeFilter_binomialRandom (V : Type*) [Finite V] (p : unitInterval)
    (E : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    ProbabilityTheory.HasLaw
      (fun G : SimpleGraph V ↦ by
        classical exact ((E.filter fun e ↦ e.1 ∈ G.edgeSet).card : ℝ))
      Bin(ℝ, E.card, p)
      G(V, p) := by
  have hnatCast : ProbabilityTheory.HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, E.card, p) Bin(E.card, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  exact hnatCast.comp (hasLaw_nat_card_edgeFilter_binomialRandom V p E)

private def starEdgeFinset {V : Type*} [DecidableEq V] (v : V) (S : Finset V) :
    Finset {e : Sym2 V // ¬ e.IsDiag} :=
  (S.erase v).attach.map
    ⟨fun u ↦ ⟨s(v, u.1), Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase u.2).symm⟩, by
      intro u₁ u₂ h
      rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp h) with ⟨_, hu⟩ | ⟨hvu, _⟩
      · exact Subtype.ext hu
      · exact absurd hvu.symm (Finset.ne_of_mem_erase u₂.2)⟩

private lemma card_starEdgeFinset {V : Type*} [DecidableEq V] (v : V) (S : Finset V) :
    (starEdgeFinset v S).card = (S.erase v).card := by simp [starEdgeFinset]

private lemma card_neighbor_inter_eq_card_starEdgeFinset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) (S : Finset V) :
    (by classical exact (S.filter fun u ↦ G.Adj v u).card) =
      (by classical exact ((starEdgeFinset v S).filter fun e ↦ e.1 ∈ G.edgeSet).card) := by
  classical
  refine Finset.card_bij
    (fun u hu ↦ ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr (G.ne_of_adj (Finset.mem_filter.mp hu).2)⟩)
    (fun u hu ↦ ?_) (fun u₁ _ u₂ hu₂ h ↦ ?_) (fun e he ↦ ?_)
  · rcases Finset.mem_filter.mp hu with ⟨huS, huv⟩
    simp only [Finset.mem_filter, starEdgeFinset, Finset.mem_map, Finset.mem_attach, true_and,
      mem_edgeSet]
    exact ⟨⟨⟨u, Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, huS⟩⟩, rfl⟩, huv⟩
  · have huv₂ : v ≠ u₂ := G.ne_of_adj (Finset.mem_filter.mp hu₂).2
    rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp h) with ⟨_, hu⟩ | ⟨hvu, _⟩
    · exact hu
    · exact absurd hvu huv₂
  · rcases Finset.mem_filter.mp he with ⟨he_star, he_edge⟩
    simp only [starEdgeFinset, Finset.mem_map, Finset.mem_attach, true_and] at he_star
    rcases he_star with ⟨⟨u, hu_erase⟩, rfl⟩
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hu_erase, ?_⟩, rfl⟩
    change s(v, u) ∈ G.edgeSet at he_edge
    exact G.mem_edgeSet.mp he_edge

/-- **Exact binomial law for restricted neighbor counts in `G(V, p)`**: for any vertex `v : V`
and vertex subset `S : Finset V`, `fun G : SimpleGraph V ↦ ((S.filter fun u ↦ G.Adj v u).card : ℝ)`
has law `Bin(ℝ, (S.erase v).card, p)` under `G(V, p)`. -/
theorem hasLaw_card_neighbor_inter_binomialRandom (V : Type*) [Finite V] [DecidableEq V]
    (p : unitInterval) (v : V) (S : Finset V) :
    ProbabilityTheory.HasLaw
      (fun G : SimpleGraph V ↦ by classical exact ((S.filter fun u ↦ G.Adj v u).card : ℝ))
      Bin(ℝ, (S.erase v).card, p)
      G(V, p) := by
  have hlaw := hasLaw_card_edgeFilter_binomialRandom V p (starEdgeFinset v S)
  rw [card_starEdgeFinset] at hlaw
  have hfun : (fun G : SimpleGraph V ↦ by
        classical exact (((starEdgeFinset v S).filter fun e ↦ e.1 ∈ G.edgeSet).card : ℝ)) =
      fun G : SimpleGraph V ↦ by classical exact ((S.filter fun u ↦ G.Adj v u).card : ℝ) := by
    ext G; rw [card_neighbor_inter_eq_card_starEdgeFinset]
  rwa [hfun] at hlaw

/-- **Exact binomial law for vertex degrees in `G(V, p)`**: for any vertex `v : V`,
`fun G : SimpleGraph V ↦ (G.degree v : ℝ)` has law `Bin(ℝ, Fintype.card V - 1, p)` under
`G(V, p)`. -/
theorem hasLaw_cast_degree_binomialRandom (V : Type*) [Fintype V] (p : unitInterval) (v : V) :
    ProbabilityTheory.HasLaw
      (fun G : SimpleGraph V ↦ by classical exact (G.degree v : ℝ))
      Bin(ℝ, Fintype.card V - 1, p)
      G(V, p) := by
  classical
  have hlaw := hasLaw_card_neighbor_inter_binomialRandom V p v Finset.univ
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hlaw
  have hdeg : (fun G : SimpleGraph V ↦ by
        classical exact ((Finset.univ.filter fun u ↦ G.Adj v u).card : ℝ)) =
      fun G : SimpleGraph V ↦ by classical exact (G.degree v : ℝ) := by
    ext G; congr 1; rw [← G.card_neighborFinset_eq_degree]; congr 1; ext u; simp
  rwa [hdeg] at hlaw

end EdgeIndependenceAndLaws

/-! ### 3. Multiplicative and Binary-KL Chernoff Concentration Bounds -/

section ChernoffConcentration

private lemma set_starEdgeFinset_eq {V : Type*} [DecidableEq V] (v : V) (S : Finset V)
    (P : ℝ → Prop) :
    {G : SimpleGraph V | by
      classical exact P (((starEdgeFinset v S).filter fun e ↦ e.1 ∈ G.edgeSet).card : ℝ)} =
    {G : SimpleGraph V | by classical exact P ((S.filter fun u ↦ G.Adj v u).card : ℝ)} := by
  ext G; simp only [Set.mem_ofPred_eq, card_neighbor_inter_eq_card_starEdgeFinset]

/-- **Multiplicative Chernoff upper-tail bound for edge subsets in `G(V, p)`**: for `δ ≥ 0`,
`G(V, p).real {G | (1 + δ) * (E.card * p) ≤ #{e ∈ E | e.1 ∈ G.edgeSet}} ≤
exp (-E.card * p * δ ^ 2 / (2 + 2 * δ / 3))`. -/
theorem binomialRandom_card_edgeFilter_ge_le (V : Type*) [Finite V] (p : unitInterval)
    (E : Finset {e : Sym2 V // ¬ e.IsDiag}) {δ : ℝ} (hδ : 0 ≤ δ) :
    G(V, p).real {G : SimpleGraph V | by
        classical exact (1 + δ) * ((E.card : ℝ) * (p : ℝ)) ≤
          ((E.filter fun e ↦ e.1 ∈ G.edgeSet).card : ℝ)} ≤
      Real.exp (-((E.card : ℝ) * (p : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  simpa only [mul_comm (E.card : ℝ) (p : ℝ)] using
    measureReal_ge_one_add_mul_le_exp_of_hasLaw_map_cast_binomial
      (hasLaw_card_edgeFilter_binomialRandom V p E) hδ

/-- **Multiplicative Chernoff lower-tail bound for edge subsets in `G(V, p)`**: for `δ ≥ 0`,
`G(V, p).real {G | #{e ∈ E | e.1 ∈ G.edgeSet} ≤ (1 - δ) * (E.card * p)} ≤
exp (-E.card * p * δ ^ 2 / 2)`. -/
theorem binomialRandom_card_edgeFilter_le_le (V : Type*) [Finite V] (p : unitInterval)
    (E : Finset {e : Sym2 V // ¬ e.IsDiag}) {δ : ℝ} (hδ : 0 ≤ δ) :
    G(V, p).real {G : SimpleGraph V | by
        classical exact ((E.filter fun e ↦ e.1 ∈ G.edgeSet).card : ℝ) ≤
          (1 - δ) * ((E.card : ℝ) * (p : ℝ))} ≤
      Real.exp (-((E.card : ℝ) * (p : ℝ)) * δ ^ 2 / 2) := by
  simpa only [mul_comm (E.card : ℝ) (p : ℝ)] using
    measureReal_le_one_sub_mul_le_exp_of_hasLaw_map_cast_binomial
      (hasLaw_card_edgeFilter_binomialRandom V p E) hδ

/-- **Multiplicative Chernoff upper-tail bound for neighborhood intersections in `G(V, p)`**:
for `δ ≥ 0` and `m = (S.erase v).card * p`,
`G(V, p).real {G | (1 + δ) * m ≤ #{u ∈ S | G.Adj v u}} ≤ exp (-m * δ ^ 2 / (2 + 2 * δ / 3))`. -/
theorem binomialRandom_card_neighbor_inter_ge_le (V : Type*) [Finite V] [DecidableEq V]
    (p : unitInterval) (v : V) (S : Finset V) {δ : ℝ} (hδ : 0 ≤ δ) :
    G(V, p).real {G : SimpleGraph V | by
        classical exact (1 + δ) * (((S.erase v).card : ℝ) * (p : ℝ)) ≤
          ((S.filter fun u ↦ G.Adj v u).card : ℝ)} ≤
      Real.exp (-(((S.erase v).card : ℝ) * (p : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  have h := binomialRandom_card_edgeFilter_ge_le V p (starEdgeFinset v S) hδ
  rw [card_starEdgeFinset, set_starEdgeFinset_eq v S
    (fun c ↦ (1 + δ) * (((S.erase v).card : ℝ) * (p : ℝ)) ≤ c)] at h
  exact h

/-- **Multiplicative Chernoff lower-tail bound for neighborhood intersections in `G(V, p)`**:
for `δ ≥ 0` and `m = (S.erase v).card * p`,
`G(V, p).real {G | #{u ∈ S | G.Adj v u} ≤ (1 - δ) * m} ≤ exp (-m * δ ^ 2 / 2)`. -/
theorem binomialRandom_card_neighbor_inter_le_le (V : Type*) [Finite V] [DecidableEq V]
    (p : unitInterval) (v : V) (S : Finset V) {δ : ℝ} (hδ : 0 ≤ δ) :
    G(V, p).real {G : SimpleGraph V | by
        classical exact ((S.filter fun u ↦ G.Adj v u).card : ℝ) ≤
          (1 - δ) * (((S.erase v).card : ℝ) * (p : ℝ))} ≤
      Real.exp (-(((S.erase v).card : ℝ) * (p : ℝ)) * δ ^ 2 / 2) := by
  have h := binomialRandom_card_edgeFilter_le_le V p (starEdgeFinset v S) hδ
  rw [card_starEdgeFinset, set_starEdgeFinset_eq v S
    (fun c ↦ c ≤ (1 - δ) * (((S.erase v).card : ℝ) * (p : ℝ)))] at h
  exact h

private lemma edge_indicator_ae_mem_Icc (V : Type*) (p : unitInterval)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    ∀ᵐ G ∂G(V, p),
      (by classical exact if e.1 ∈ G.edgeSet then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 :=
  Filter.Eventually.of_forall fun G ↦ by classical split_ifs <;> simp

private lemma integral_edge_indicator_eq (V : Type*) [Finite V] (p : unitInterval)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    ∫ G, (by classical exact if e.1 ∈ G.edgeSet then (1 : ℝ) else 0) ∂G(V, p) = (p : ℝ) :=
  TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hasLaw_edge_binomialRandom V p e)

private lemma measurable_real_edge_indicator (V : Type*) (e : {e : Sym2 V // ¬ e.IsDiag}) :
    Measurable (fun G : SimpleGraph V ↦
      (by classical exact if e.1 ∈ G.edgeSet then (1 : ℝ) else 0 : ℝ)) := by
  have hcomp : (fun G : SimpleGraph V ↦
        (by classical exact if e.1 ∈ G.edgeSet then (1 : ℝ) else 0 : ℝ)) =
      (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘
        (fun G : SimpleGraph V ↦ (by classical exact decide (e.1 ∈ G.edgeSet) : Bool)) := by
    ext G; classical
    by_cases h : e.1 ∈ G.edgeSet <;> simp [h]
  rw [hcomp]; exact (measurable_of_countable _).comp (measurable_bool_edge_binomialRandom V e)

private lemma sum_edge_indicator_eq_card_filter {V : Type*}
    (E : Finset {e : Sym2 V // ¬ e.IsDiag}) (G : SimpleGraph V) :
    (∑ e ∈ E, (by classical exact if e.1 ∈ G.edgeSet then (1 : ℝ) else 0 : ℝ)) =
      (by classical exact ((E.filter fun e ↦ e.1 ∈ G.edgeSet).card : ℝ)) := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- **Binary-KL Chernoff upper-tail bound for edge subsets in `G(V, p)`**: for `0 < p < 1` and
`p ≤ q ≤ 1`,
`G(V, p).real {G | q * E.card ≤ #{e ∈ E | e.1 ∈ G.edgeSet}} ≤
exp (-E.card * InformationTheory.binaryKLDiv q p)`. -/
theorem binomialRandom_card_edgeFilter_ge_le_exp_binaryKLDiv (V : Type*) [Finite V]
    (p : unitInterval) (E : Finset {e : Sym2 V // ¬ e.IsDiag}) {q : ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hpq : (p : ℝ) ≤ q) (hq1 : q ≤ 1) :
    G(V, p).real {G : SimpleGraph V | by
        classical exact q * (E.card : ℝ) ≤ ((E.filter fun e ↦ e.1 ∈ G.edgeSet).card : ℝ)} ≤
      Real.exp (-(E.card : ℝ) * InformationTheory.binaryKLDiv q (p : ℝ)) := by
  let X : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V → ℝ :=
    fun e G ↦ by classical exact if e.1 ∈ G.edgeSet then 1 else 0
  have hmean : ∑ e ∈ E, ∫ G, X e G ∂G(V, p) ≤ (E.card : ℝ) * (p : ℝ) := by
    simp_rw [X, integral_edge_indicator_eq, Finset.sum_const, nsmul_eq_mul, le_rfl]
  have hkl :=
    PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv
      (iIndepFun_edge_binomialRandom V p) (s := E) (p := (p : ℝ)) (q := q)
      (fun e _ ↦ (measurable_real_edge_indicator V e).aemeasurable)
      (fun e _ ↦ edge_indicator_ae_mem_Icc V p e) hp0 hp1 hmean hpq hq1
  convert hkl using 2; ext G; simp only [Set.mem_ofPred_eq]
  rw [sum_edge_indicator_eq_card_filter E G]

/-- **Binary-KL Chernoff lower-tail bound for edge subsets in `G(V, p)`**: for `0 < p < 1` and
`0 ≤ q ≤ p`,
`G(V, p).real {G | #{e ∈ E | e.1 ∈ G.edgeSet} ≤ q * E.card} ≤
exp (-E.card * InformationTheory.binaryKLDiv q p)`. -/
theorem binomialRandom_card_edgeFilter_le_le_exp_binaryKLDiv (V : Type*) [Finite V]
    (p : unitInterval) (E : Finset {e : Sym2 V // ¬ e.IsDiag}) {q : ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 ≤ q) (hqp : q ≤ (p : ℝ)) :
    G(V, p).real {G : SimpleGraph V | by
        classical exact ((E.filter fun e ↦ e.1 ∈ G.edgeSet).card : ℝ) ≤ q * (E.card : ℝ)} ≤
      Real.exp (-(E.card : ℝ) * InformationTheory.binaryKLDiv q (p : ℝ)) := by
  let X : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V → ℝ :=
    fun e G ↦ by classical exact if e.1 ∈ G.edgeSet then 1 else 0
  have hmean : (E.card : ℝ) * (p : ℝ) ≤ ∑ e ∈ E, ∫ G, X e G ∂G(V, p) := by
    simp_rw [X, integral_edge_indicator_eq, Finset.sum_const, nsmul_eq_mul, le_rfl]
  have hkl :=
    PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv
      (iIndepFun_edge_binomialRandom V p) (s := E) (p := (p : ℝ)) (q := q)
      (fun e _ ↦ (measurable_real_edge_indicator V e).aemeasurable)
      (fun e _ ↦ edge_indicator_ae_mem_Icc V p e) hp0 hp1 hmean hq0 hqp
  convert hkl using 2; ext G; simp only [Set.mem_ofPred_eq]
  rw [sum_edge_indicator_eq_card_filter E G]

/-- **Binary-KL Chernoff upper-tail bound for neighborhood intersections in `G(V, p)`**: for
`0 < p < 1` and `p ≤ q ≤ 1`,
`G(V, p).real {G | q * (S.erase v).card ≤ #{u ∈ S | G.Adj v u}} ≤
exp (-(S.erase v).card * InformationTheory.binaryKLDiv q p)`. -/
theorem binomialRandom_card_neighbor_inter_ge_le_exp_binaryKLDiv (V : Type*) [Finite V]
    [DecidableEq V] (p : unitInterval) (v : V) (S : Finset V) {q : ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hpq : (p : ℝ) ≤ q) (hq1 : q ≤ 1) :
    G(V, p).real {G : SimpleGraph V | by
        classical exact q * ((S.erase v).card : ℝ) ≤ ((S.filter fun u ↦ G.Adj v u).card : ℝ)} ≤
      Real.exp (-((S.erase v).card : ℝ) * InformationTheory.binaryKLDiv q (p : ℝ)) := by
  have h := binomialRandom_card_edgeFilter_ge_le_exp_binaryKLDiv V p (starEdgeFinset v S)
    hp0 hp1 hpq hq1
  rw [card_starEdgeFinset, set_starEdgeFinset_eq v S (fun c ↦ q * ((S.erase v).card : ℝ) ≤ c)] at h
  exact h

/-- **Binary-KL Chernoff lower-tail bound for neighborhood intersections in `G(V, p)`**: for
`0 < p < 1` and `0 ≤ q ≤ p`,
`G(V, p).real {G | #{u ∈ S | G.Adj v u} ≤ q * (S.erase v).card} ≤
exp (-(S.erase v).card * InformationTheory.binaryKLDiv q p)`. -/
theorem binomialRandom_card_neighbor_inter_le_le_exp_binaryKLDiv (V : Type*) [Finite V]
    [DecidableEq V] (p : unitInterval) (v : V) (S : Finset V) {q : ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 ≤ q) (hqp : q ≤ (p : ℝ)) :
    G(V, p).real {G : SimpleGraph V | by
        classical exact ((S.filter fun u ↦ G.Adj v u).card : ℝ) ≤ q * ((S.erase v).card : ℝ)} ≤
      Real.exp (-((S.erase v).card : ℝ) * InformationTheory.binaryKLDiv q (p : ℝ)) := by
  have h := binomialRandom_card_edgeFilter_le_le_exp_binaryKLDiv V p (starEdgeFinset v S)
    hp0 hp1 hq0 hqp
  rw [card_starEdgeFinset, set_starEdgeFinset_eq v S (fun c ↦ c ≤ q * ((S.erase v).card : ℝ))] at h
  exact h

end ChernoffConcentration

/-! ### 4. Isolated-Vertex Union Bound and Disjoint-Edge-Block Pair Factorization -/

section IsolatedAndPairBounds

/-- **Isolated-vertex probability union bound in `G(V, p)`**:
`G(V, p).real {G : SimpleGraph V | ∃ v : V, G.degree v = 0} ≤
(Fintype.card V : ℝ) * (1 - p) ^ (Fintype.card V - 1)`. -/
theorem binomialRandom_exists_degree_eq_zero_le (V : Type*) [Fintype V] (p : unitInterval) :
    G(V, p).real {G : SimpleGraph V | by classical exact ∃ v : V, G.degree v = 0} ≤
      (Fintype.card V : ℝ) * (1 - (p : ℝ)) ^ (Fintype.card V - 1) := by
  classical
  have hunion : {G : SimpleGraph V | ∃ v : V, G.degree v = 0} =
      ⋃ v ∈ (Finset.univ : Finset V), {G : SimpleGraph V | (G.degree v : ℝ) = 0} := by
    ext G; simp
  rw [hunion]
  calc G(V, p).real (⋃ v ∈ (Finset.univ : Finset V), {G : SimpleGraph V | (G.degree v : ℝ) = 0})
      ≤ ∑ v ∈ (Finset.univ : Finset V),
          G(V, p).real {G : SimpleGraph V | (G.degree v : ℝ) = 0} :=
        measureReal_biUnion_finset_le Finset.univ _
    _ = ∑ _v ∈ (Finset.univ : Finset V), (1 - (p : ℝ)) ^ (Fintype.card V - 1) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hlaw := hasLaw_cast_degree_binomialRandom V p v
        rw [hlaw.measureReal_eq (p := fun x : ℝ ↦ x = 0) (measurableSet_singleton 0)]
        exact map_cast_binomial_real_zero (Fintype.card V - 1) p
    _ = (Fintype.card V : ℝ) * (1 - (p : ℝ)) ^ (Fintype.card V - 1) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma measureReal_edge_mem_eq (V : Type*) [Finite V] (p : unitInterval)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    G(V, p).real {G : SimpleGraph V | e.1 ∈ G.edgeSet} = (p : ℝ) := by
  classical
  have hlaw := hasLaw_edge_binomialRandom V p e
  have hset : {G : SimpleGraph V | e.1 ∈ G.edgeSet} =
      {G : SimpleGraph V | (if e.1 ∈ G.edgeSet then (1 : ℝ) else 0) = 1} := by
    ext G; by_cases he : e.1 ∈ G.edgeSet <;> simp [he]
  rw [hset, hlaw.measureReal_eq (p := fun x : ℝ ↦ x = 1) (measurableSet_singleton 1)]
  change Ber((1 : ℝ), 0, p).real {1} = (p : ℝ)
  rw [measureReal_def, bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl
    (by simp)]
  simp

private lemma disjoint_singleton_starEdgeFinset {V : Type*} [DecidableEq V]
    (a b c : V) (hab : a ≠ b) (R : Finset V) (hca : c = a → b ∉ R) (hcb : c = b → a ∉ R) :
    Disjoint ({⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩} : Set {e : Sym2 V // ¬ e.IsDiag})
      (starEdgeFinset c R : Set {e : Sym2 V // ¬ e.IsDiag}) := by
  rw [Set.disjoint_singleton_left, Finset.mem_coe]
  intro hmem
  simp only [starEdgeFinset, Finset.mem_map, Finset.mem_attach, true_and] at hmem
  rcases hmem with ⟨⟨x, hxR⟩, hx_eq⟩
  rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp hx_eq) with ⟨hca', hxb⟩ | ⟨hcb', hxa⟩
  · exact hca hca' (hxb ▸ Finset.mem_of_mem_erase hxR)
  · exact hcb hcb' (hxa ▸ Finset.mem_of_mem_erase hxR)

private lemma disjoint_starEdgeFinset {V : Type*} [DecidableEq V]
    {u v : V} (huv : u ≠ v) (R : Finset V) (huR : u ∉ R) :
    Disjoint (starEdgeFinset u R : Set {e : Sym2 V // ¬ e.IsDiag})
      (starEdgeFinset v R : Set {e : Sym2 V // ¬ e.IsDiag}) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  intro e hu hv
  simp only [starEdgeFinset, Finset.mem_map, Finset.mem_attach, true_and] at hu hv
  rcases hu with ⟨⟨x, _⟩, rfl⟩; rcases hv with ⟨⟨y, hyR⟩, hy_eq⟩
  rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp hy_eq) with ⟨hvu, _⟩ | ⟨_, hux⟩
  · exact huv hvu.symm
  · exact huR (hux ▸ Finset.mem_of_mem_erase hyR)

private lemma card_neighbor_inter_le_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (R : Finset V) :
    (by classical exact (R.filter fun x ↦ G.Adj v x).card) ≤
      (by classical exact G.degree v) := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun x hx ↦ (G.mem_neighborFinset v x).mpr (Finset.mem_filter.mp hx).2

private lemma measureReal_inter_three_of_disjoint {V : Type*} (p : unitInterval)
    {Z : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V → Bool}
    (hZ : ProbabilityTheory.iIndepFun Z G(V, p)) (hZ_meas : ∀ e, Measurable (Z e))
    {S₁ S₂ S₃ : Set {e : Sym2 V // ¬ e.IsDiag}}
    (h12 : Disjoint S₁ S₂) (h13 : Disjoint S₁ S₃) (h23 : Disjoint S₂ S₃)
    {A₁ A₂ A₃ : Set (SimpleGraph V)}
    (hA₁ : MeasurableSet[TauCeti.Probability.blockSigma Z S₁] A₁)
    (hA₂ : MeasurableSet[TauCeti.Probability.blockSigma Z S₂] A₂)
    (hA₃ : MeasurableSet[TauCeti.Probability.blockSigma Z S₃] A₃) :
    G(V, p).real (A₁ ∩ A₂ ∩ A₃) =
      G(V, p).real A₁ * G(V, p).real A₂ * G(V, p).real A₃ := by
  have hind₁ := TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas
    (disjoint_union_right.mpr ⟨h12, h13⟩)
  have hind₂ := TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas h23
  have hA₂₃ : MeasurableSet[TauCeti.Probability.blockSigma Z (S₂ ∪ S₃)] (A₂ ∩ A₃) :=
    (TauCeti.Probability.blockSigma_mono subset_union_left _ hA₂).inter
      (TauCeti.Probability.blockSigma_mono subset_union_right _ hA₃)
  have h1 : G(V, p) (A₁ ∩ (A₂ ∩ A₃)) = G(V, p) A₁ * G(V, p) (A₂ ∩ A₃) := by
    simpa using hind₁ A₁ (A₂ ∩ A₃) hA₁ hA₂₃
  have h2 : G(V, p) (A₂ ∩ A₃) = G(V, p) A₂ * G(V, p) A₃ := by
    simpa using hind₂ A₂ A₃ hA₂ hA₃
  rw [Set.inter_assoc, measureReal_def, h1, h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, ← measureReal_def, mul_assoc]

private lemma measurableSet_blockSigma_edge_mem {V : Type*}
    (Z : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V → Bool)
    (hZ : ∀ e G, Z e G = (by classical exact decide (e.1 ∈ G.edgeSet) : Bool))
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    MeasurableSet[TauCeti.Probability.blockSigma Z {e}] {G : SimpleGraph V | e.1 ∈ G.edgeSet} := by
  have hpre : {G : SimpleGraph V | e.1 ∈ G.edgeSet} = Z e ⁻¹' {true} := by
    ext G
    classical
    simp [hZ]
  rw [hpre]
  exact TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton e)
    (measurableSet_singleton true)

private lemma measurableSet_blockSigma_neighbor_inter_le {V : Type*} [DecidableEq V]
    (Z : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V → Bool)
    (hZ : ∀ e G, Z e G = (by classical exact decide (e.1 ∈ G.edgeSet) : Bool))
    (v : V) (R : Finset V) (k : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma Z (starEdgeFinset v R : Set _)]
      {G : SimpleGraph V | by classical exact ((R.filter fun x ↦ G.Adj v x).card : ℝ) ≤ k} := by
  let f : SimpleGraph V → ℝ :=
    fun G ↦ ∑ e ∈ starEdgeFinset v R, if Z e G then (1 : ℝ) else 0
  have hf_meas : Measurable[TauCeti.Probability.blockSigma Z (starEdgeFinset v R : Set _)] f :=
    Finset.measurable_sum (starEdgeFinset v R) fun e he ↦
      (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Finset.mem_coe.mpr he))
  have hpre : {G : SimpleGraph V | by
        classical exact ((R.filter fun x ↦ G.Adj v x).card : ℝ) ≤ k} =
      f ⁻¹' Set.Iic (k : ℝ) := by
    ext G; classical
    have hcard : (R.filter fun x ↦ G.Adj v x).card =
        ∑ e ∈ starEdgeFinset v R, if Z e G then 1 else 0 := by
      rw [card_neighbor_inter_eq_card_starEdgeFinset, Finset.card_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e.1 ∈ G.edgeSet <;> simp [hZ, he]
    simp [f, hcard]
  rw [hpre]; exact hf_meas measurableSet_Iic

private lemma measureReal_neighbor_inter_le_eq {V : Type*} [Finite V] (p : unitInterval)
    (v : V) (R : Finset V) (hvR : v ∉ R) {m : ℕ} (hm : R.card = m) (k : ℕ) :
    G(V, p).real {G : SimpleGraph V | by
        classical exact ((R.filter fun x ↦ G.Adj v x).card : ℝ) ≤ k} =
      (Bin(ℝ, m, p)).real (Set.Iic (k : ℝ)) := by
  classical
  have hlaw := hasLaw_card_neighbor_inter_binomialRandom V p v R
  rw [Finset.erase_eq_self.mpr hvR, hm] at hlaw
  exact hlaw.measureReal_eq measurableSet_Iic

/-- **Disjoint-edge-block bound for small-degree adjacent pairs in `G(V, p)`**: for distinct
`u ≠ v` and `k : ℕ`,
`G(V, p).real {G | G.Adj u v ∧ G.degree u ≤ k ∧ G.degree v ≤ k} ≤
p * ((Bin(ℝ, Fintype.card V - 2, p)).real (Set.Iic (k : ℝ))) ^ 2`. -/
theorem binomialRandom_adj_and_degree_le_le (V : Type*) [Fintype V]
    (p : unitInterval) {u v : V} (huv : u ≠ v) (k : ℕ) :
    G(V, p).real {G : SimpleGraph V | by
        classical exact G.Adj u v ∧ G.degree u ≤ k ∧ G.degree v ≤ k} ≤
      (p : ℝ) * ((Bin(ℝ, Fintype.card V - 2, p)).real (Set.Iic (k : ℝ))) ^ 2 := by
  classical
  let R : Finset V := (Finset.univ.erase u).erase v
  have huR : u ∉ R := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hvR : v ∉ R := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have hR_card : R.card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Nat.sub_sub]
  let e₀ : {e : Sym2 V // ¬ e.IsDiag} := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
  let A₀ : Set (SimpleGraph V) := {G : SimpleGraph V | e₀.1 ∈ G.edgeSet}
  let A₁ : Set (SimpleGraph V) := {G : SimpleGraph V | ((R.filter fun x ↦ G.Adj u x).card : ℝ) ≤ k}
  let A₂ : Set (SimpleGraph V) := {G : SimpleGraph V | ((R.filter fun x ↦ G.Adj v x).card : ℝ) ≤ k}
  have hsub : {G : SimpleGraph V | G.Adj u v ∧ G.degree u ≤ k ∧ G.degree v ≤ k} ⊆ A₀ ∩ A₁ ∩ A₂ := by
    rintro G ⟨hadj, hdu, hdv⟩
    refine ⟨⟨hadj, ?_⟩, ?_⟩
    · dsimp only [A₁]; exact_mod_cast (card_neighbor_inter_le_degree G u R).trans hdu
    · dsimp only [A₂]; exact_mod_cast (card_neighbor_inter_le_degree G v R).trans hdv
  let Z : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V → Bool := fun e G ↦ decide (e.1 ∈ G.edgeSet)
  have hfact := measureReal_inter_three_of_disjoint p (iIndepFun_bool_edge_binomialRandom V p)
    (measurable_bool_edge_binomialRandom V)
    (disjoint_singleton_starEdgeFinset u v u huv R (fun _ ↦ hvR) (fun h ↦ absurd h huv))
    (disjoint_singleton_starEdgeFinset u v v huv R (fun h ↦ absurd h.symm huv) (fun _ ↦ huR))
    (disjoint_starEdgeFinset huv R huR) (measurableSet_blockSigma_edge_mem Z (fun _ _ ↦ rfl) e₀)
    (measurableSet_blockSigma_neighbor_inter_le Z (fun _ _ ↦ rfl) u R k)
    (measurableSet_blockSigma_neighbor_inter_le Z (fun _ _ ↦ rfl) v R k)
  calc G(V, p).real {G : SimpleGraph V | G.Adj u v ∧ G.degree u ≤ k ∧ G.degree v ≤ k}
      ≤ G(V, p).real (A₀ ∩ A₁ ∩ A₂) := measureReal_mono hsub (measure_ne_top _ _)
    _ = (p : ℝ) * ((Bin(ℝ, Fintype.card V - 2, p)).real (Set.Iic (k : ℝ))) ^ 2 := by
        rw [hfact, measureReal_edge_mem_eq V p e₀,
          measureReal_neighbor_inter_le_eq p u R huR hR_card k,
          measureReal_neighbor_inter_le_eq p v R hvR hR_card k]; ring

/-- **Disjoint-edge-block bound for small-degree common-neighbor pairs in `G(V, p)`**: for
pairwise distinct vertices `u, v, w` and `k : ℕ`,
`G(V, p).real {G | G.Adj u w ∧ G.Adj w v ∧ G.degree u ≤ k ∧ G.degree v ≤ k} ≤
p ^ 2 * ((Bin(ℝ, Fintype.card V - 3, p)).real (Set.Iic (k : ℝ))) ^ 2`. -/
theorem binomialRandom_common_neighbor_and_degree_le_le (V : Type*) [Fintype V]
    (p : unitInterval) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (k : ℕ) :
    G(V, p).real {G : SimpleGraph V | by
        classical exact G.Adj u w ∧ G.Adj w v ∧ G.degree u ≤ k ∧ G.degree v ≤ k} ≤
      (p : ℝ) ^ 2 * ((Bin(ℝ, Fintype.card V - 3, p)).real (Set.Iic (k : ℝ))) ^ 2 := by
  classical
  let R : Finset V := ((Finset.univ.erase u).erase v).erase w
  have hwR : w ∉ R := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have hvR : v ∉ R := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have huR : u ∉ R := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl
  have hR_card : R.card = Fintype.card V - 3 := by
    have hw_mem : w ∈ (Finset.univ.erase u).erase v :=
      Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩⟩
    rw [Finset.card_erase_of_mem hw_mem,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Nat.sub_sub, Nat.sub_sub]
  let e₁ : {e : Sym2 V // ¬ e.IsDiag} := ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr huw⟩
  let e₂ : {e : Sym2 V // ¬ e.IsDiag} := ⟨s(w, v), Sym2.mk_isDiag_iff.not.mpr hvw.symm⟩
  let A₁ : Set (SimpleGraph V) := {G : SimpleGraph V | e₁.1 ∈ G.edgeSet}
  let A₂ : Set (SimpleGraph V) := {G : SimpleGraph V | e₂.1 ∈ G.edgeSet}
  let A₃ : Set (SimpleGraph V) := {G : SimpleGraph V | ((R.filter fun x ↦ G.Adj u x).card : ℝ) ≤ k}
  let A₄ : Set (SimpleGraph V) := {G : SimpleGraph V | ((R.filter fun x ↦ G.Adj v x).card : ℝ) ≤ k}
  have hsub : {G : SimpleGraph V | G.Adj u w ∧ G.Adj w v ∧ G.degree u ≤ k ∧ G.degree v ≤ k} ⊆
      A₁ ∩ (A₂ ∩ A₃ ∩ A₄) := by
    rintro G ⟨huw_adj, hwv_adj, hdu, hdv⟩
    refine ⟨huw_adj, ⟨hwv_adj, ?_⟩, ?_⟩
    · dsimp only [A₃]; exact_mod_cast (card_neighbor_inter_le_degree G u R).trans hdu
    · dsimp only [A₄]; exact_mod_cast (card_neighbor_inter_le_degree G v R).trans hdv
  let Z : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V → Bool := fun e G ↦ decide (e.1 ∈ G.edgeSet)
  let S₁ : Set {e : Sym2 V // ¬ e.IsDiag} := {e₁}
  let S₂ : Set {e : Sym2 V // ¬ e.IsDiag} := {e₂}
  let S₃ : Set {e : Sym2 V // ¬ e.IsDiag} := (starEdgeFinset u R : Set _)
  let S₄ : Set {e : Sym2 V // ¬ e.IsDiag} := (starEdgeFinset v R : Set _)
  have h12 : Disjoint S₁ S₂ := by
    rw [Set.disjoint_singleton]; intro heq
    rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp heq) with ⟨huw', _⟩ | ⟨huv', _⟩
    · exact huw huw'
    · exact huv huv'
  have h13 : Disjoint S₁ S₃ :=
    disjoint_singleton_starEdgeFinset u w u huw R (fun _ ↦ hwR) (fun h ↦ absurd h huw)
  have h14 : Disjoint S₁ S₄ :=
    disjoint_singleton_starEdgeFinset u w v huw R (fun _ ↦ hwR) (fun _ ↦ huR)
  have h23 : Disjoint S₂ S₃ :=
    disjoint_singleton_starEdgeFinset w v u hvw.symm R (fun _ ↦ hvR) (fun _ ↦ hwR)
  have h24 : Disjoint S₂ S₄ := disjoint_singleton_starEdgeFinset w v v hvw.symm R
    (fun h ↦ absurd h.symm hvw.symm) (fun _ ↦ hwR)
  have h34 : Disjoint S₃ S₄ := disjoint_starEdgeFinset huv R huR
  have hind₁ := TauCeti.Probability.indep_blockSigma_of_disjoint
    (iIndepFun_bool_edge_binomialRandom V p) (measurable_bool_edge_binomialRandom V)
    (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨h12, h13⟩, h14⟩)
  have hA₁_meas := measurableSet_blockSigma_edge_mem Z (fun _ _ ↦ rfl) e₁
  have hA₂_meas := measurableSet_blockSigma_edge_mem Z (fun _ _ ↦ rfl) e₂
  have hA₃_meas := measurableSet_blockSigma_neighbor_inter_le Z (fun _ _ ↦ rfl) u R k
  have hA₄_meas := measurableSet_blockSigma_neighbor_inter_le Z (fun _ _ ↦ rfl) v R k
  have hA₂₃₄_meas :
      MeasurableSet[TauCeti.Probability.blockSigma Z (S₂ ∪ S₃ ∪ S₄)] (A₂ ∩ A₃ ∩ A₄) :=
    ((TauCeti.Probability.blockSigma_mono (subset_union_left.trans subset_union_left) _
      hA₂_meas).inter (TauCeti.Probability.blockSigma_mono
        (subset_union_right.trans subset_union_left) _ hA₃_meas)).inter
      (TauCeti.Probability.blockSigma_mono subset_union_right _ hA₄_meas)
  have hfact₂₃₄ := measureReal_inter_three_of_disjoint p (iIndepFun_bool_edge_binomialRandom V p)
    (measurable_bool_edge_binomialRandom V) h23 h24 h34 hA₂_meas hA₃_meas hA₄_meas
  have h1 : G(V, p) (A₁ ∩ (A₂ ∩ A₃ ∩ A₄)) = G(V, p) A₁ * G(V, p) (A₂ ∩ A₃ ∩ A₄) := by
    simpa using hind₁ A₁ (A₂ ∩ A₃ ∩ A₄) hA₁_meas hA₂₃₄_meas
  calc G(V, p).real {G : SimpleGraph V | G.Adj u w ∧ G.Adj w v ∧ G.degree u ≤ k ∧ G.degree v ≤ k}
      ≤ G(V, p).real (A₁ ∩ (A₂ ∩ A₃ ∩ A₄)) := measureReal_mono hsub (measure_ne_top _ _)
    _ = G(V, p).real A₁ * G(V, p).real (A₂ ∩ A₃ ∩ A₄) := by
        rw [measureReal_def, h1, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    _ = (p : ℝ) ^ 2 * ((Bin(ℝ, Fintype.card V - 3, p)).real (Set.Iic (k : ℝ))) ^ 2 := by
        rw [hfact₂₃₄, measureReal_edge_mem_eq V p e₁, measureReal_edge_mem_eq V p e₂,
          measureReal_neighbor_inter_le_eq p u R huR hR_card k,
          measureReal_neighbor_inter_le_eq p v R hvR hR_card k]; ring

end IsolatedAndPairBounds

/-! ### 5. Non-Vacuity and Strict Inequality Witness on `Fin 3` -/

section FinThreeWitness

private lemma binomialRandom_fin_three_half_singleton (G : SimpleGraph (Fin 3)) :
    G(Fin 3, ⟨1 / 2, by norm_num, by norm_num⟩).real {G} = 1 / 8 := by
  classical
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  change G(Fin 3, p).real {G} = 1 / 8
  rw [measureReal_def, binomialRandom_singleton, Nat.card_fin]
  have hle : G.edgeSet.ncard ≤ 3 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; simpa using G.card_edgeFinset_le_card_choose_two
  have hp_eq : (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have hσ_eq : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal]; congr 1; simp [p]; norm_num
  rw [hp_eq, hσ_eq, ← pow_add, show (3 : ℕ).choose 2 = 3 by decide, Nat.add_sub_of_le hle,
    ← ENNReal.ofReal_pow (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma fin_three_graph_ext {G H : SimpleGraph (Fin 3)}
    (h01 : G.Adj 0 1 ↔ H.Adj 0 1) (h02 : G.Adj 0 2 ↔ H.Adj 0 2)
    (h12 : G.Adj 1 2 ↔ H.Adj 1 2) : G = H := by
  ext x y; fin_cases x <;> fin_cases y
  · simp
  · exact h01
  · exact h02
  · exact (G.adj_comm (u := 1) (v := 0)).trans (h01.trans (H.adj_comm (u := 0) (v := 1)))
  · simp
  · exact h12
  · exact (G.adj_comm (u := 2) (v := 0)).trans (h02.trans (H.adj_comm (u := 0) (v := 2)))
  · exact (G.adj_comm (u := 2) (v := 1)).trans (h12.trans (H.adj_comm (u := 1) (v := 2)))
  · simp

private lemma degree_eq_ncard_neighborSet {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : G.degree v = (G.neighborSet v).ncard :=
  (G.ncard_neighborSet v).symm

private lemma fin_three_adj_disj (G : SimpleGraph (Fin 3)) (u v w : Fin 3)
    (huniv : ∀ x : Fin 3, x = u ∨ x = v ∨ x = w)
    (h : ∃ x : Fin 3, G.Adj u x) : G.Adj u v ∨ G.Adj u w := by
  obtain ⟨x, hx⟩ := h
  rcases huniv x with hxu | hxv | hxw
  · subst hxu; exact absurd hx (G.loopless.irrefl _)
  · subst hxv; exact Or.inl hx
  · subst hxw; exact Or.inr hx

/-- **Non-vacuity and strict inequality witness on `Fin 3`**: for `V = Fin 3` and `p = 1 / 2`,
the edge indicators of `G(Fin 3, p)` are mutually independent, `G.degree 0` follows
`Bin(ℝ, 2, p)`, and the isolated-vertex event (`1 / 2 < 3 / 4`), common-neighbor small-degree
event (`1 / 8 < 1 / 4`), lower-tail binomial sum (`1 / 2 < 3 / 4`), and upper neighborhood
Chernoff tail (`1 / 4 < exp (-3 / 8) < 1`) are all strictly positive and strictly dominated by
their theoretical upper bounds. -/
theorem exists_nontrivial_binomialRandom_concentration_witness :
    ∃ p : unitInterval,
      Nontrivial (Fin 3) ∧
        G(Fin 3, p) = ProbabilityTheory.erdosRenyiMeasure (Fin 3) p ∧
        ProbabilityTheory.iIndepFun
          (fun (e : {e : Sym2 (Fin 3) // ¬ e.IsDiag}) (G : SimpleGraph (Fin 3)) ↦
            (by classical exact if e.1 ∈ G.edgeSet then (1 : ℝ) else 0 : ℝ))
          G(Fin 3, p) ∧
        ProbabilityTheory.HasLaw
          (fun G : SimpleGraph (Fin 3) ↦ by classical exact (G.degree (0 : Fin 3) : ℝ))
          Bin(ℝ, 2, p)
          G(Fin 3, p) ∧
        G(Fin 3, p).real
            {G : SimpleGraph (Fin 3) | by classical exact ∃ v : Fin 3, G.degree v = 0} = 1 / 2 ∧
        0 < G(Fin 3, p).real
            {G : SimpleGraph (Fin 3) | by classical exact ∃ v : Fin 3, G.degree v = 0} ∧
        G(Fin 3, p).real
            {G : SimpleGraph (Fin 3) | by classical exact ∃ v : Fin 3, G.degree v = 0} <
          (Fintype.card (Fin 3) : ℝ) * (1 - (p : ℝ)) ^ (Fintype.card (Fin 3) - 1) ∧
        G(Fin 3, p).real
            {G : SimpleGraph (Fin 3) | by
              classical exact G.Adj 0 2 ∧ G.Adj 2 1 ∧ G.degree 0 ≤ 1 ∧ G.degree 1 ≤ 1} = 1 / 8 ∧
        0 < G(Fin 3, p).real
            {G : SimpleGraph (Fin 3) | by
              classical exact G.Adj 0 2 ∧ G.Adj 2 1 ∧ G.degree 0 ≤ 1 ∧ G.degree 1 ≤ 1} ∧
        G(Fin 3, p).real
            {G : SimpleGraph (Fin 3) | by
              classical exact G.Adj 0 2 ∧ G.Adj 2 1 ∧ G.degree 0 ≤ 1 ∧ G.degree 1 ≤ 1} <
          (p : ℝ) ^ 2 * ((Bin(ℝ, Fintype.card (Fin 3) - 3, p)).real (Set.Iic (1 : ℝ))) ^ 2 ∧
        Bin(3, p).real (Set.Iic 1) = 1 / 2 ∧
        Bin(3, p).real (Set.Iic 1) <
          ((1 : ℝ) + 1) * (Nat.choose 3 1 : ℝ) * (p : ℝ) ^ 1 * (1 - (p : ℝ)) ^ (3 - 1) ∧
        G(Fin 3, p).real
            {G : SimpleGraph (Fin 3) | by
              classical
              exact (1 + 1) * ((({1, 2} : Finset (Fin 3)).erase 0).card : ℝ) * (p : ℝ) ≤
                ((({1, 2} : Finset (Fin 3)).filter fun u ↦ G.Adj 0 u).card : ℝ)} = 1 / 4 ∧
        G(Fin 3, p).real
            {G : SimpleGraph (Fin 3) | by
              classical
              exact (1 + 1) * ((({1, 2} : Finset (Fin 3)).erase 0).card : ℝ) * (p : ℝ) ≤
                ((({1, 2} : Finset (Fin 3)).filter fun u ↦ G.Adj 0 u).card : ℝ)} <
          Real.exp (-((({1, 2} : Finset (Fin 3)).erase 0).card : ℝ) * (p : ℝ) * 1 ^ 2 /
            (2 + 2 * 1 / 3)) := by
  classical
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  let G₀ : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s((0 : Fin 3), 2)}
  let G₁ : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((1 : Fin 3), 0), s((1 : Fin 3), 2)}
  let G₂ : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((2 : Fin 3), 0), s((2 : Fin 3), 1)}
  let G₃ : SimpleGraph (Fin 3) := ⊤
  have hG₀_adj : G₀.Adj 0 1 ∧ G₀.Adj 0 2 ∧ ¬ G₀.Adj 1 2 := by simp [G₀]
  have hG₁_adj : G₁.Adj 0 1 ∧ ¬ G₁.Adj 0 2 ∧ G₁.Adj 1 2 := by simp [G₁]
  have hG₂_adj : ¬ G₂.Adj 0 1 ∧ G₂.Adj 0 2 ∧ G₂.Adj 1 2 := by simp [G₂]
  have hG₃_adj : G₃.Adj 0 1 ∧ G₃.Adj 0 2 ∧ G₃.Adj 1 2 := by simp [G₃]
  have hiso_compl : ({G : SimpleGraph (Fin 3) | ∃ v : Fin 3, G.degree v = 0} :
        Set (SimpleGraph (Fin 3)))ᶜ = ({G₀, G₁, G₂, G₃} : Set (SimpleGraph (Fin 3))) := by
    ext G
    have hdeg_iff : (¬ ∃ v : Fin 3, G.degree v = 0) ↔ ∀ v : Fin 3, ∃ w : Fin 3, G.Adj v w := by
      simp_rw [not_exists, ← Nat.pos_iff_ne_zero, G.degree_pos_iff_exists_adj]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hdeg_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 := fin_three_adj_disj G 0 1 2 (fun x ↦ by fin_cases x <;> tauto) (h 0)
      have h1 := fin_three_adj_disj G 1 0 2 (fun x ↦ by fin_cases x <;> tauto) (h 1)
      have h2 := fin_three_adj_disj G 2 0 1 (fun x ↦ by fin_cases x <;> tauto) (h 2)
      rw [G.adj_comm 1 0] at h1; rw [G.adj_comm 2 0, G.adj_comm 2 1] at h2
      by_cases a01 : G.Adj 0 1 <;> by_cases a02 : G.Adj 0 2 <;> by_cases a12 : G.Adj 1 2
      · exact Or.inr (Or.inr (Or.inr (fin_three_graph_ext (iff_of_true a01 hG₃_adj.1)
          (iff_of_true a02 hG₃_adj.2.1) (iff_of_true a12 hG₃_adj.2.2))))
      · exact Or.inl (fin_three_graph_ext (iff_of_true a01 hG₀_adj.1)
          (iff_of_true a02 hG₀_adj.2.1) (iff_of_false a12 hG₀_adj.2.2))
      · exact Or.inr (Or.inl (fin_three_graph_ext (iff_of_true a01 hG₁_adj.1)
          (iff_of_false a02 hG₁_adj.2.1) (iff_of_true a12 hG₁_adj.2.2)))
      · exact absurd h2 (by tauto)
      · exact Or.inr (Or.inr (Or.inl (fin_three_graph_ext (iff_of_false a01 hG₂_adj.1)
          (iff_of_true a02 hG₂_adj.2.1) (iff_of_true a12 hG₂_adj.2.2))))
      · exact absurd h1 (by tauto)
      · exact absurd h0 (by tauto)
      · exact absurd h0 (by tauto)
    · rintro (rfl | rfl | rfl | rfl) v <;> fin_cases v
      · exact ⟨1, hG₀_adj.1⟩
      · exact ⟨0, hG₀_adj.1.symm⟩
      · exact ⟨0, hG₀_adj.2.1.symm⟩
      · exact ⟨1, hG₁_adj.1⟩
      · exact ⟨0, hG₁_adj.1.symm⟩
      · exact ⟨1, hG₁_adj.2.2.symm⟩
      · exact ⟨2, hG₂_adj.2.1⟩
      · exact ⟨2, hG₂_adj.2.2⟩
      · exact ⟨0, hG₂_adj.2.1.symm⟩
      · exact ⟨1, hG₃_adj.1⟩
      · exact ⟨0, hG₃_adj.1.symm⟩
      · exact ⟨0, hG₃_adj.2.1.symm⟩
  have hiso_val : G(Fin 3, p).real {G : SimpleGraph (Fin 3) | ∃ v : Fin 3, G.degree v = 0} =
      1 / 2 := by
    have hne01 : G₀ ≠ G₁ := fun h ↦ hG₁_adj.2.1 (h ▸ hG₀_adj.2.1)
    have hne02 : G₀ ≠ G₂ := fun h ↦ hG₂_adj.1 (h ▸ hG₀_adj.1)
    have hne03 : G₀ ≠ G₃ := fun h ↦ hG₀_adj.2.2 (h ▸ hG₃_adj.2.2)
    have hne12 : G₁ ≠ G₂ := fun h ↦ hG₂_adj.1 (h ▸ hG₁_adj.1)
    have hne13 : G₁ ≠ G₃ := fun h ↦ hG₁_adj.2.1 (h ▸ hG₃_adj.2.1)
    have hne23 : G₂ ≠ G₃ := fun h ↦ hG₂_adj.1 (h ▸ hG₃_adj.1)
    have hcompl_val : G(Fin 3, p).real
        ({G : SimpleGraph (Fin 3) | ∃ v : Fin 3, G.degree v = 0} :
          Set (SimpleGraph (Fin 3)))ᶜ = 1 / 2 := by
      have hdisj0 : Disjoint ({G₀} : Set (SimpleGraph (Fin 3))) ({G₁} ∪ ({G₂} ∪ {G₃})) := by
        simp [hne01, hne02, hne03]
      have hdisj1 : Disjoint ({G₁} : Set (SimpleGraph (Fin 3))) ({G₂} ∪ {G₃}) := by
        simp [hne12, hne13]
      calc G(Fin 3, p).real ({G : SimpleGraph (Fin 3) | ∃ v : Fin 3, G.degree v = 0} :
            Set (SimpleGraph (Fin 3)))ᶜ
          = G(Fin 3, p).real ({G₀} ∪ ({G₁} ∪ ({G₂} ∪ ({G₃} : Set (SimpleGraph (Fin 3)))))) := by
              rw [hiso_compl]; rfl
        _ = G(Fin 3, p).real {G₀} +
              G(Fin 3, p).real ({G₁} ∪ ({G₂} ∪ ({G₃} : Set (SimpleGraph (Fin 3))))) :=
            measureReal_union hdisj0 (Set.toFinite _).measurableSet
        _ = G(Fin 3, p).real {G₀} + (G(Fin 3, p).real {G₁} +
              G(Fin 3, p).real ({G₂} ∪ ({G₃} : Set (SimpleGraph (Fin 3))))) := by
            rw [measureReal_union hdisj1 (Set.toFinite _).measurableSet]
        _ = G(Fin 3, p).real {G₀} + (G(Fin 3, p).real {G₁} +
              (G(Fin 3, p).real {G₂} + G(Fin 3, p).real {G₃})) := by
            rw [measureReal_union (Set.disjoint_singleton.mpr hne23) (measurableSet_singleton G₃)]
        _ = 1 / 2 := by simp only [p, binomialRandom_fin_three_half_singleton]; norm_num
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet] at hcompl_val; linarith
  have hpath_eq : {G : SimpleGraph (Fin 3) |
        G.Adj 0 2 ∧ G.Adj 2 1 ∧ G.degree 0 ≤ 1 ∧ G.degree 1 ≤ 1} = {G₂} := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
    · rintro ⟨h02, h21, hd0, _⟩
      have hnot01 : ¬ G.Adj 0 1 := by
        intro h01
        have hsub : ({1, 2} : Set (Fin 3)) ⊆ G.neighborSet 0 := fun x hx ↦ by
          rcases hx with rfl | rfl <;> simp [G.mem_neighborSet, h01, h02]
        have hcard : 2 ≤ G.degree 0 := by
          rw [degree_eq_ncard_neighborSet]
          calc 2 = ({1, 2} : Set (Fin 3)).ncard := by
                rw [Set.ncard_insert_of_notMem (by decide) (Set.finite_singleton _),
                  Set.ncard_singleton]
            _ ≤ (G.neighborSet 0).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      exact fin_three_graph_ext (iff_of_false hnot01 hG₂_adj.1)
        (iff_of_true h02 hG₂_adj.2.1) (iff_of_true h21.symm hG₂_adj.2.2)
    · rintro rfl
      refine ⟨hG₂_adj.2.1, hG₂_adj.2.2.symm, ?_, ?_⟩
      · rw [degree_eq_ncard_neighborSet]
        have hsub : G₂.neighborSet 0 ⊆ {2} := fun x hx ↦ by
          rw [G₂.mem_neighborSet] at hx; fin_cases x <;> simp_all
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
      · rw [degree_eq_ncard_neighborSet]
        have hsub : G₂.neighborSet 1 ⊆ {2} := fun x hx ↦ by
          rw [G₂.mem_neighborSet] at hx; fin_cases x
          · exact absurd hx.symm hG₂_adj.1
          · exact absurd hx (G₂.loopless.irrefl 1)
          · simp
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  have hpath_val : G(Fin 3, p).real
      {G : SimpleGraph (Fin 3) |
        G.Adj 0 2 ∧ G.Adj 2 1 ∧ G.degree 0 ≤ 1 ∧ G.degree 1 ≤ 1} = 1 / 8 := by
    rw [hpath_eq]; exact binomialRandom_fin_three_half_singleton G₂
  have hbin_val : Bin(3, p).real (Set.Iic 1) = 1 / 2 := by
    rw [binomial_real_Iic_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, hp_val]; norm_num
  have hdeg_set : {G : SimpleGraph (Fin 3) |
        (1 + 1) * ((({1, 2} : Finset (Fin 3)).erase 0).card : ℝ) * (p : ℝ) ≤
          ((({1, 2} : Finset (Fin 3)).filter fun u ↦ G.Adj 0 u).card : ℝ)} = {G₀, G₃} := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [show (({1, 2} : Finset (Fin 3)).erase 0).card = 2 by decide, hp_val]
    constructor
    · intro hle
      have hcard_ge : 2 ≤ (({1, 2} : Finset (Fin 3)).filter fun u ↦ G.Adj 0 u).card := by
        exact_mod_cast (by linarith : (2 : ℝ) ≤
          ((({1, 2} : Finset (Fin 3)).filter fun u ↦ G.Adj 0 u).card : ℝ))
      have hfull : ({1, 2} : Finset (Fin 3)).filter (fun u ↦ G.Adj 0 u) = {1, 2} :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hcard_ge)
      have ha01 : G.Adj 0 1 :=
        (Finset.mem_filter.mp (hfull ▸ (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))))).2
      have ha02 : G.Adj 0 2 :=
        (Finset.mem_filter.mp (hfull ▸ (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))))).2
      by_cases ha12 : G.Adj 1 2
      · exact Or.inr (fin_three_graph_ext (iff_of_true ha01 hG₃_adj.1)
          (iff_of_true ha02 hG₃_adj.2.1) (iff_of_true ha12 hG₃_adj.2.2))
      · exact Or.inl (fin_three_graph_ext (iff_of_true ha01 hG₀_adj.1)
          (iff_of_true ha02 hG₀_adj.2.1) (iff_of_false ha12 hG₀_adj.2.2))
    · rintro (rfl | rfl)
      · simp [Finset.card_filter, hG₀_adj.1, hG₀_adj.2.1]; norm_num
      · simp [Finset.card_filter, hG₃_adj.1, hG₃_adj.2.1]; norm_num
  have hdeg_val : G(Fin 3, p).real
      {G : SimpleGraph (Fin 3) |
        (1 + 1) * ((({1, 2} : Finset (Fin 3)).erase 0).card : ℝ) * (p : ℝ) ≤
          ((({1, 2} : Finset (Fin 3)).filter fun u ↦ G.Adj 0 u).card : ℝ)} = 1 / 4 := by
    have hne03 : G₀ ≠ G₃ := fun h ↦ hG₀_adj.2.2 (h ▸ hG₃_adj.2.2)
    rw [hdeg_set, Set.insert_eq,
      measureReal_union (Set.disjoint_singleton.mpr hne03) (measurableSet_singleton G₃)]
    simp only [p, binomialRandom_fin_three_half_singleton]; norm_num
  refine ⟨p, inferInstance, binomialRandom_eq_erdosRenyiMeasure (Fin 3) p,
    iIndepFun_edge_binomialRandom (Fin 3) p,
    by simpa using hasLaw_cast_degree_binomialRandom (Fin 3) p 0,
    hiso_val, by rw [hiso_val]; norm_num, ?_,
    hpath_val, by rw [hpath_val]; norm_num, ?_,
    hbin_val, ?_, hdeg_val, ?_⟩
  · rw [hiso_val, hp_val]; norm_num
  · rw [hpath_val, hp_val]; simp; norm_num
  · rw [hbin_val, hp_val]; norm_num
  · rw [hdeg_val, hp_val, show (({1, 2} : Finset (Fin 3)).erase 0).card = 2 by decide]
    rw [show -(↑(2 : ℕ) : ℝ) * (1 / 2 : ℝ) * 1 ^ 2 / (2 + 2 * 1 / 3) = -(3 / 8 : ℝ) by norm_num]
    linarith [Real.add_one_le_exp (-(3 / 8 : ℝ))]

end FinThreeWitness

end SimpleGraph
