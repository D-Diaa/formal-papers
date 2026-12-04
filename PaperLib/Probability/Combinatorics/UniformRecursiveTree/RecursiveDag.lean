/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.UniformRecursiveTree.Basic

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Uniform Random Recursive `ℓ`-Dags and Negative Correlation

This module builds on `PaperLib.Probability.Combinatorics.UniformRecursiveTree.Basic` to
construct the uniform random recursive `ℓ`-dag probability measure
`SimpleGraph.uniformRecursiveDagMeasure` on `Fin n` and establish its edge-domination inequalities
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Uniform random recursive `ℓ`-dag measure (`SimpleGraph.uniformRecursiveDagMeasure`)**: edge
   union `⨆ j : Fin ℓ, Gs j` of `ℓ` i.i.d. uniform random recursive trees, including the exact
   degenerate and small-order laws at `ℓ = 0`, `ℓ = 1`, and `n = 2` (`ℓ ≥ 1`).
2. **Cooper–Frieze negative-correlation inhomogeneous edge domination
   (`SimpleGraph.maxEndpointNat`,
   `SimpleGraph.uniformRecursiveDagMeasure_real_edgeSet_superset_le`)**: for any finite set `F` of
   off-diagonal pairs in `Sym2 (Fin n)`, the joint edge-containment probability is bounded above
   by `∏ e ∈ F, min 1 (ℓ / maxEndpointNat e)`.
3. **Independent `2`-dag block domination
   (`SimpleGraph.uniformRecursiveDagMeasure_real_mono_of_isLowerSet`,
   `SimpleGraph.uniformRecursiveDagMeasure_real_le_pow_div_two`)**: decreasing graph properties
   satisfy `ℙ_{n, ℓ}[B] ≤ (ℙ_{n, 2}[B]) ^ (ℓ / 2)` for `2 ≤ ℓ`, together with a concrete strict
   negative-correlation witness on `Fin 4` at `ℓ = 2`
   (`SimpleGraph.uniformRecursiveDagMeasure_fin4_two_witness`).

## Main definitions

* `SimpleGraph.uniformRecursiveDagMeasure`: the uniform random recursive `ℓ`-dag probability
  measure on `SimpleGraph (Fin n)`.
* `SimpleGraph.maxEndpointNat`: the larger endpoint label `max (u : ℕ) (v : ℕ)` of an unordered
  pair `e : Sym2 (Fin n)`.

## Main results

* `SimpleGraph.uniformRecursiveDagMeasure_def`, `SimpleGraph.uniformRecursiveDagMeasure_zero`,
  `SimpleGraph.uniformRecursiveDagMeasure_one`, `SimpleGraph.uniformRecursiveTreeMeasure_two`,
  `SimpleGraph.uniformRecursiveDagMeasure_two_of_one_le`: definitional unfolding and exact
  degenerate/small-order laws.
* `SimpleGraph.maxEndpointNat_def`, `SimpleGraph.maxEndpointNat_mk`,
  `SimpleGraph.one_le_maxEndpointNat_of_not_isDiag`: basic identities and off-diagonal lower bound
  for `SimpleGraph.maxEndpointNat`.
* `SimpleGraph.uniformRecursiveDagMeasure_real_edgeSet_superset_le`: inhomogeneous product upper
  bound on joint edge containment in `uniformRecursiveDagMeasure n ℓ`.
* `SimpleGraph.uniformRecursiveDagMeasure_real_mono_of_isLowerSet`,
  `SimpleGraph.uniformRecursiveDagMeasure_real_le_pow_div_two`: decreasing-event monotonicity in
  `ℓ` and independent `2`-dag block domination.
* `SimpleGraph.uniformRecursiveDagMeasure_fin4_two_witness`: concrete strict negative-correlation
  witness on `Fin 4` at `ℓ = 2`.

## References

* M. Drmota, *Random Trees*, Springer, 2009, `doi:10.1007/978-3-211-75357-6`.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2000, `doi:10.1002/0471722154`.
* B. Pittel, "Note on the heights of random recursive trees and random m-ary search trees",
  *Random Structures & Algorithms* **5** (1994), no. 2, 337–347, `doi:10.1002/rsa.3240050207`.
* S. Janson, "Asymptotic degree distribution in random recursive trees",
  *Random Structures & Algorithms* **26** (2004), no. 1–2, 69–83, `doi:10.1002/rsa.20046`.
* J. W. Moon, "The distance between nodes in recursive trees", in *Combinatorics*, Cambridge
  University Press, 1974, pp. 125–132, `doi:10.1017/cbo9780511662072.019`.

## Tags

uniform recursive tree, recursive dag, negative correlation, edge domination, random graphs
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset

private noncomputable abbrev attMeasure (n : ℕ) : Measure (AttachmentSeq n) :=
  Measure.pi fun i : {i : Fin n // 0 < (i : ℕ)} ↦
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))

private lemma isProbabilityMeasure_attFactor (n : ℕ) (i : {i : Fin n // 0 < (i : ℕ)}) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))) :=
  let _ : Nonempty (Fin (i : ℕ)) := ⟨⟨0, i.2⟩⟩; inferInstance

private instance instIsProbabilityMeasureAttMeasure (n : ℕ) : IsProbabilityMeasure (attMeasure n) :=
  by have := isProbabilityMeasure_attFactor n; exact Measure.pi.instIsProbabilityMeasure _

private lemma attMeasure_eq_uniformRecursiveTreeMeasure (n : ℕ) :
    (attMeasure n).map (recursiveTreeOfParent (n := n)) = uniformRecursiveTreeMeasure n := by
  rw [uniformRecursiveTreeMeasure_def]

/-! ### 1. Uniform random recursive `ℓ`-dags and negative correlation -/

section UniformRecursiveDag

@[fun_prop]
private lemma measurable_iSup_simpleGraph {ι V : Type*} [Countable ι] :
    Measurable (fun Gs : ι → SimpleGraph V ↦ ⨆ j : ι, Gs j) :=
  measurable_iff_adj.mpr fun u v ↦ by
    simp only [iSup_adj]
    exact Measurable.exists fun j ↦
      (measurable_iff_adj.mp measurable_id u v).comp (measurable_pi_apply j)

/-- The uniform random recursive `ℓ`-dag probability measure on `SimpleGraph (Fin n)`, defined as
the law of the edge union `⨆ j : Fin ℓ, Gs j` of `ℓ` i.i.d. uniform random recursive trees. -/
@[expose]
noncomputable def uniformRecursiveDagMeasure (n ℓ : ℕ) : Measure (SimpleGraph (Fin n)) :=
  (Measure.pi fun _ : Fin ℓ ↦ uniformRecursiveTreeMeasure n).map (fun Gs ↦ ⨆ j : Fin ℓ, Gs j)

/-- Definitional unfolding of `SimpleGraph.uniformRecursiveDagMeasure`. -/
theorem uniformRecursiveDagMeasure_def (n ℓ : ℕ) :
    uniformRecursiveDagMeasure n ℓ =
      (Measure.pi fun _ : Fin ℓ ↦ uniformRecursiveTreeMeasure n).map
        (fun Gs ↦ ⨆ j : Fin ℓ, Gs j) := rfl

instance instIsProbabilityMeasureUniformRecursiveDagMeasure (n ℓ : ℕ) :
    IsProbabilityMeasure (uniformRecursiveDagMeasure n ℓ) :=
  ⟨by rw [uniformRecursiveDagMeasure_def,
    Measure.map_apply measurable_iSup_simpleGraph MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

@[simp]
theorem uniformRecursiveDagMeasure_zero (n : ℕ) :
    uniformRecursiveDagMeasure n 0 = Measure.dirac ⊥ := by
  rw [uniformRecursiveDagMeasure_def]
  have hfun : (fun Gs : Fin 0 → SimpleGraph (Fin n) ↦ ⨆ j : Fin 0, Gs j) = fun _ ↦ ⊥ :=
    funext fun _ ↦ iSup_of_empty _
  rw [hfun, Measure.map_const, measure_univ, one_smul]

@[simp]
theorem uniformRecursiveDagMeasure_one (n : ℕ) :
    uniformRecursiveDagMeasure n 1 = uniformRecursiveTreeMeasure n := by
  rw [uniformRecursiveDagMeasure_def]
  have hfun : (fun Gs : Fin 1 → SimpleGraph (Fin n) ↦ ⨆ j : Fin 1, Gs j) =
      fun Gs ↦ Gs 0 := funext fun Gs ↦ ciSup_unique
  rw [hfun]
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin 1 ↦ uniformRecursiveTreeMeasure n) 0).map_eq

@[simp]
theorem uniformRecursiveTreeMeasure_two : uniformRecursiveTreeMeasure 2 = Measure.dirac ⊤ := by
  rw [← attMeasure_eq_uniformRecursiveTreeMeasure 2]
  have htop : (recursiveTreeOfParent (n := 2)) = fun _ ↦ (⊤ : SimpleGraph (Fin 2)) := by
    funext π; ext u v; fin_cases u <;> fin_cases v
    · simp
    · exact ⟨fun _ ↦ by decide, fun _ ↦ (recursiveTreeOfParent_adj_of_lt π
        (by decide : (0 : Fin 2) < 1)).mpr (Fin.ext (by omega))⟩
    · rw [adj_comm]
      exact ⟨fun _ ↦ by decide, fun _ ↦ (recursiveTreeOfParent_adj_of_lt π
        (by decide : (0 : Fin 2) < 1)).mpr (Fin.ext (by omega))⟩
    · simp
  rw [htop, Measure.map_const, measure_univ, one_smul]

@[simp]
theorem uniformRecursiveDagMeasure_two_of_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    uniformRecursiveDagMeasure 2 ℓ = Measure.dirac ⊤ := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  have hpi : (Measure.pi fun _ : Fin ℓ ↦ (Measure.dirac ⊤ : Measure (SimpleGraph (Fin 2)))) =
      Measure.dirac (fun _ : Fin ℓ ↦ (⊤ : SimpleGraph (Fin 2))) := by
    refine Measure.ext_iff_singleton.mpr fun Gs ↦ ?_
    rw [Measure.pi_singleton, Measure.dirac_apply' _ (measurableSet_singleton Gs)]
    by_cases hGs : Gs = fun _ ↦ ⊤
    · subst hGs; simp
    · have hex : ∃ j : Fin ℓ, Gs j ≠ ⊤ := by
        by_contra hall; push Not at hall; exact hGs (funext hall)
      obtain ⟨j, hj⟩ := hex
      rw [Set.indicator_of_notMem (by simpa [eq_comm] using hGs)]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.symm])
  have hsup : (⨆ _ : Fin ℓ, (⊤ : SimpleGraph (Fin 2))) = ⊤ := iSup_const
  ext A
  rw [uniformRecursiveDagMeasure_def, Measure.map_apply measurable_iSup_simpleGraph
    (Set.toFinite A).measurableSet, uniformRecursiveTreeMeasure_two, hpi,
    Measure.dirac_apply' _ (Set.toFinite _).measurableSet,
    Measure.dirac_apply' _ (Set.toFinite A).measurableSet]
  by_cases htop : (⊤ : SimpleGraph (Fin 2)) ∈ A <;> simp [hsup, htop]

/-- The larger endpoint label `max (u : ℕ) (v : ℕ)` of an unordered vertex pair
`e : Sym2 (Fin n)`. -/
@[expose]
def maxEndpointNat {n : ℕ} (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun (u v : Fin n) ↦ max (u : ℕ) (v : ℕ), fun _ _ ↦ Nat.max_comm _ _⟩ e

/-- Definitional unfolding of `SimpleGraph.maxEndpointNat`. -/
theorem maxEndpointNat_def {n : ℕ} (e : Sym2 (Fin n)) :
    maxEndpointNat e =
      Sym2.lift ⟨fun (u v : Fin n) ↦ max (u : ℕ) (v : ℕ), fun _ _ ↦ Nat.max_comm _ _⟩ e := rfl

@[simp, grind =]
theorem maxEndpointNat_mk {n : ℕ} (u v : Fin n) :
    maxEndpointNat s(u, v) = max (u : ℕ) (v : ℕ) := by simp [maxEndpointNat]

/-- Every off-diagonal pair `e : Sym2 (Fin n)` (`¬ e.IsDiag`) satisfies `1 ≤ maxEndpointNat e`. -/
theorem one_le_maxEndpointNat_of_not_isDiag {n : ℕ} {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    1 ≤ maxEndpointNat e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : (u : ℕ) ≠ (v : ℕ) := fun h ↦ he (Sym2.mk_isDiag_iff.mpr (Fin.ext h))
    simp only [maxEndpointNat_mk]; omega

private def minEndpoint {n : ℕ} (e : Sym2 (Fin n)) : Fin n :=
  Sym2.lift ⟨min, fun _ _ ↦ min_comm _ _⟩ e

private def maxEndpoint {n : ℕ} (e : Sym2 (Fin n)) : Fin n :=
  Sym2.lift ⟨max, fun _ _ ↦ max_comm _ _⟩ e

private lemma sym2_minEndpoint_maxEndpoint {n : ℕ} (e : Sym2 (Fin n)) :
    s(minEndpoint e, maxEndpoint e) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases le_total u v with h | h
    · simp [minEndpoint, maxEndpoint, min_eq_left h, max_eq_right h]
    · simp [minEndpoint, maxEndpoint, min_eq_right h, max_eq_left h, Sym2.eq_swap]

private lemma minEndpoint_lt_maxEndpoint {n : ℕ} {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    minEndpoint e < maxEndpoint e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := fun h ↦ he (Sym2.mk_isDiag_iff.mpr h)
    rcases lt_or_gt_of_ne huv with h | h
    · simp [minEndpoint, maxEndpoint, min_eq_left h.le, max_eq_right h.le, h]
    · simp [minEndpoint, maxEndpoint, min_eq_right h.le, max_eq_left h.le, h]

private lemma val_maxEndpoint_eq_maxEndpointNat {n : ℕ} (e : Sym2 (Fin n)) :
    (maxEndpoint e : ℕ) = maxEndpointNat e := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases le_total u v with h | h
    · have h' : (u : ℕ) ≤ (v : ℕ) := h
      simp [maxEndpoint, max_eq_right h, Nat.max_eq_right h']
    · have h' : (v : ℕ) ≤ (u : ℕ) := h
      simp [maxEndpoint, max_eq_left h, Nat.max_eq_left h']

private lemma uniformRecursiveDagMeasure_eq_map_attMeasure (n ℓ : ℕ) :
    uniformRecursiveDagMeasure n ℓ =
      (Measure.pi fun _ : Fin ℓ ↦ attMeasure n).map
        (fun πs ↦ ⨆ j : Fin ℓ, recursiveTreeOfParent (πs j)) := by
  rw [uniformRecursiveDagMeasure_def]
  simp_rw [← attMeasure_eq_uniformRecursiveTreeMeasure]
  rw [← Measure.pi_map_pi fun _ ↦ measurable_recursiveTreeOfParent.aemeasurable,
    Measure.map_map measurable_iSup_simpleGraph (measurable_of_countable _)]
  rfl

private lemma uniform_range_superset_le {m ℓ : ℕ} (hm : 0 < m) (U : Finset (Fin m)) :
    (Measure.pi fun _ : Fin ℓ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))).real
        {ψ : Fin ℓ → Fin m | (U : Set (Fin m)) ⊆ Set.range ψ} ≤
      min 1 ((ℓ : ℝ) / (m : ℝ)) ^ U.card := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let μ := Measure.pi fun _ : Fin ℓ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))
  by_cases hℓm : m ≤ ℓ
  · have hmin : min 1 ((ℓ : ℝ) / (m : ℝ)) = 1 :=
      min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast hℓm))
    rw [hmin, one_pow]; exact measureReal_le_one
  · have hmin : min 1 ((ℓ : ℝ) / (m : ℝ)) = (ℓ : ℝ) / (m : ℝ) :=
      min_eq_right ((div_le_one (by positivity)).mpr (by exact_mod_cast le_of_not_ge hℓm))
    rw [hmin]
    -- Step 1: Cover `{U ⊆ range ψ}` by fibers over injective right-inverses `g : U → Fin ℓ`.
    let injMaps : Finset (U → Fin ℓ) := Finset.univ.filter Function.Injective
    have hsub : {ψ : Fin ℓ → Fin m | (U : Set (Fin m)) ⊆ Set.range ψ} ⊆
        ⋃ g ∈ injMaps, {ψ : Fin ℓ → Fin m | ∀ u : U, ψ (g u) = u.1} := by
      intro ψ hψ
      let g : U → Fin ℓ := fun u ↦ Classical.choose (hψ u.2)
      have hg_spec : ∀ u : U, ψ (g u) = u.1 := fun u ↦ Classical.choose_spec (hψ u.2)
      have hg_inj : Function.Injective g := fun u₁ u₂ heq ↦
        Subtype.ext ((hg_spec u₁).symm.trans (congrArg ψ heq |>.trans (hg_spec u₂)))
      exact Set.mem_iUnion₂.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg_inj⟩, hg_spec⟩
    -- Step 2: Evaluate each injective cylinder probability `(1 / m) ^ |U|` by independence.
    have hterm : ∀ g ∈ injMaps,
        μ.real {ψ : Fin ℓ → Fin m | ∀ u : U, ψ (g u) = u.1} = ((1 : ℝ) / m) ^ U.card := by
      intro g hg
      have hg_inj : Function.Injective g := (Finset.mem_filter.mp hg).2
      have hindep := (ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin ℓ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)))
        fun _ ↦ aemeasurable_id).precomp hg_inj
      have hset : {ψ : Fin ℓ → Fin m | ∀ u : U, ψ (g u) = u.1} =
          ⋂ u ∈ (Finset.univ : Finset U),
            (fun ψ : Fin ℓ → Fin m ↦ id (ψ (g u))) ⁻¹' {u.1} := by ext ψ; simp
      rw [hset, measureReal_def]
      change (μ (⋂ u ∈ (Finset.univ : Finset U),
          (fun ψ : Fin ℓ → Fin m ↦ id (ψ (g u))) ⁻¹' {u.1})).toReal = ((1 : ℝ) / m) ^ U.card
      have hmeas : ∀ u ∈ (Finset.univ : Finset U),
          MeasurableSet[(MeasurableSpace.comap
            (fun ψ : Fin ℓ → Fin m ↦ id (ψ (g u))) inferInstance)]
            ((fun ψ : Fin ℓ → Fin m ↦ id (ψ (g u))) ⁻¹' {u.1}) :=
        fun u _ ↦ ⟨{u.1}, measurableSet_singleton u.1, rfl⟩
      rw [hindep.meas_biInter hmeas, ENNReal.toReal_prod]
      have hcoord : ∀ u : U, (μ ((fun ψ : Fin ℓ → Fin m ↦ id (ψ (g u))) ⁻¹' {u.1})).toReal =
          (1 : ℝ) / m := fun u ↦ by
        change (μ ((fun ψ : Fin ℓ → Fin m ↦ ψ (g u)) ⁻¹' {u.1})).toReal = _
        rw [(MeasureTheory.measurePreserving_eval
            (fun _ : Fin ℓ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)))
            (g u)).measure_preimage
            (MeasurableSet.singleton u.1).nullMeasurableSet,
          ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
        simp [ENNReal.toReal_inv, one_div]
      rw [Finset.prod_congr rfl fun u _ ↦ hcoord u, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, one_div, inv_pow]
    -- Step 3: Apply the union bound with `|injMaps| ≤ ℓ ^ |U|`.
    have hcard : (injMaps.card : ℝ) ≤ (ℓ : ℝ) ^ U.card := by
      have h1 : injMaps.card ≤ Fintype.card (U → Fin ℓ) := Finset.card_le_univ injMaps
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h1; exact_mod_cast h1
    calc μ.real {ψ : Fin ℓ → Fin m | (U : Set (Fin m)) ⊆ Set.range ψ}
        ≤ ∑ g ∈ injMaps, μ.real {ψ : Fin ℓ → Fin m | ∀ u : U, ψ (g u) = u.1} :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ = (injMaps.card : ℝ) * ((1 : ℝ) / m) ^ U.card := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ℓ : ℝ) ^ U.card * ((1 : ℝ) / m) ^ U.card := by gcongr
      _ = ((ℓ : ℝ) / m) ^ U.card := by rw [← mul_pow, mul_one_div]

/-- **Cooper–Frieze negative-correlation inhomogeneous edge domination**: for any finite set `F` of
off-diagonal pairs in `Sym2 (Fin n)`, the probability under `uniformRecursiveDagMeasure n ℓ` that
all edges of `F` appear in `G` is at most `∏ e ∈ F, min 1 (ℓ / maxEndpointNat e)`. -/
theorem uniformRecursiveDagMeasure_real_edgeSet_superset_le {n ℓ : ℕ}
    {F : Finset (Sym2 (Fin n))} (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    (uniformRecursiveDagMeasure n ℓ).real {G | (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet} ≤
      ∏ e ∈ F, min 1 ((ℓ : ℝ) / (maxEndpointNat e : ℝ)) := by
  classical
  have := isProbabilityMeasure_attFactor n
  -- Step 1: Transpose `(j, i) ↦ (i, j)` to factor the `ℓ`-dag law by vertex `i`.
  let flipEquiv : (Fin ℓ → AttachmentSeq n) ≃
      (∀ i : {i : Fin n // 0 < (i : ℕ)}, Fin ℓ → Fin (i.1 : ℕ)) :=
    { toFun := fun πs i j ↦ πs j i
      invFun := fun ψ j i ↦ ψ i j
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let νFactor (i : {i : Fin n // 0 < (i : ℕ)}) : Measure (Fin ℓ → Fin (i.1 : ℕ)) :=
    Measure.pi fun _ : Fin ℓ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i.1 : ℕ)))
  let ν : Measure (∀ i : {i : Fin n // 0 < (i : ℕ)}, Fin ℓ → Fin (i.1 : ℕ)) := Measure.pi νFactor
  have hflip : (Measure.pi fun _ : Fin ℓ ↦ attMeasure n) = ν.map flipEquiv.symm := by
    refine Measure.ext_iff_singleton.mpr fun πs ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton πs)]
    have hpre : flipEquiv.symm ⁻¹' {πs} = {flipEquiv πs} := by
      ext ψ; simp [Equiv.symm_apply_eq]
    rw [hpre, Measure.pi_singleton, Measure.pi_singleton]
    have hpi : ∀ π : AttachmentSeq n,
        (attMeasure n) {π} = ∏ i : {i : Fin n // 0 < (i : ℕ)},
          (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))) {π i} :=
      fun π ↦ Measure.pi_singleton _ (fun i ↦ π i)
    simp_rw [hpi, νFactor, Measure.pi_singleton]
    exact Finset.prod_comm
  have hrawDag : uniformRecursiveDagMeasure n ℓ =
      (ν.map flipEquiv.symm).map (fun πs ↦ ⨆ j : Fin ℓ, recursiveTreeOfParent (πs j)) := by
    rw [uniformRecursiveDagMeasure_eq_map_attMeasure, hflip]
  -- Step 2: Decompose `{F ⊆ G.edgeSet}` as a product rectangle `Set.univ.pi E` across `i`.
  let U (i : {i : Fin n // 0 < (i : ℕ)}) : Finset (Fin (i.1 : ℕ)) :=
    Finset.univ.filter fun u : Fin (i.1 : ℕ) ↦
      s(⟨(u : ℕ), Nat.lt_trans u.isLt i.1.isLt⟩, i.1) ∈ F
  let E (i : {i : Fin n // 0 < (i : ℕ)}) : Set (Fin ℓ → Fin (i.1 : ℕ)) :=
    {ψ | (U i : Set (Fin (i.1 : ℕ))) ⊆ Set.range ψ}
  have hevent : (fun ψ ↦ ⨆ j : Fin ℓ, recursiveTreeOfParent (flipEquiv.symm ψ j)) ⁻¹'
      {G : SimpleGraph (Fin n) | (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet} = Set.univ.pi E := by
    ext ψ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, E, U]
    constructor
    · intro hsub i u hu
      have heF : s(⟨(u : ℕ), Nat.lt_trans u.isLt i.1.isLt⟩, i.1) ∈ F := by simpa using hu
      have heG := hsub heF; rw [mem_edgeSet, iSup_adj] at heG; obtain ⟨j, hj⟩ := heG
      exact ⟨j, (recursiveTreeOfParent_adj_of_lt (flipEquiv.symm ψ j) u.isLt).mp hj⟩
    · intro hall e heF
      have hlt := minEndpoint_lt_maxEndpoint (hF e heF)
      let i : {k : Fin n // 0 < (k : ℕ)} :=
        ⟨maxEndpoint e, Nat.lt_of_le_of_lt (Nat.zero_le _) hlt⟩
      let u : Fin (i.1 : ℕ) := ⟨(minEndpoint e : ℕ), hlt⟩
      have huU : u ∈ U i := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (⟨(u : ℕ), Nat.lt_trans u.isLt i.1.isLt⟩ : Fin n) = minEndpoint e := Fin.ext rfl
        rw [heq]; exact (sym2_minEndpoint_maxEndpoint e).symm ▸ heF
      obtain ⟨j, hj⟩ := hall i huU
      rw [← sym2_minEndpoint_maxEndpoint e, mem_edgeSet, iSup_adj]
      exact ⟨j, (recursiveTreeOfParent_adj_of_lt (flipEquiv.symm ψ j) hlt).mpr hj⟩
  -- Step 3: Factor the product probability via `Measure.pi_pi` and apply
  -- `uniform_range_superset_le`.
  rw [hrawDag, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    measureReal_def, Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet,
    Function.comp_def]
  change (ν ((fun ψ ↦ ⨆ j : Fin ℓ, recursiveTreeOfParent (flipEquiv.symm ψ j)) ⁻¹'
      {G : SimpleGraph (Fin n) | (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet})).toReal ≤ _
  rw [hevent, Measure.pi_pi, ENNReal.toReal_prod]
  have hprod_le : ∏ i : {i : Fin n // 0 < (i : ℕ)}, (νFactor i (E i)).toReal ≤
      ∏ i : {i : Fin n // 0 < (i : ℕ)}, min 1 ((ℓ : ℝ) / (i.1 : ℕ)) ^ (U i).card :=
    Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun i _ ↦
      uniform_range_superset_le i.2 (U i)
  -- Step 4: Reindex the product over fibers `{e ∈ F | maxEndpoint e = i}` back to `F`.
  refine hprod_le.trans_eq ?_
  have hfiber : ∀ i : {i : Fin n // 0 < (i : ℕ)},
      min 1 ((ℓ : ℝ) / (i.1 : ℕ)) ^ (U i).card =
        ∏ e ∈ F.filter (fun e ↦ maxEndpoint e = i.1),
          min 1 ((ℓ : ℝ) / (maxEndpointNat e : ℝ)) := fun i ↦ by
    have hcard_eq : (U i).card = (F.filter (fun e ↦ maxEndpoint e = i.1)).card := by
      refine Finset.card_bij (fun u _ ↦ s(⟨(u : ℕ), Nat.lt_trans u.isLt i.1.isLt⟩, i.1))
        (fun u hu ↦ ?_) (fun u₁ _ u₂ _ heq ↦ ?_) (fun e he ↦ ?_)
      · have heF := (Finset.mem_filter.mp hu).2
        have hlt : (⟨(u : ℕ), Nat.lt_trans u.isLt i.1.isLt⟩ : Fin n) < i.1 := u.isLt
        exact Finset.mem_filter.mpr ⟨heF, by simp [maxEndpoint, max_eq_right hlt.le]⟩
      · have hmin1 : minEndpoint s(⟨(u₁ : ℕ), Nat.lt_trans u₁.isLt i.1.isLt⟩, i.1) =
            ⟨(u₁ : ℕ), Nat.lt_trans u₁.isLt i.1.isLt⟩ := by
          have hlt : (⟨(u₁ : ℕ), Nat.lt_trans u₁.isLt i.1.isLt⟩ : Fin n) < i.1 := u₁.isLt
          simp [minEndpoint, min_eq_left hlt.le]
        have hmin2 : minEndpoint s(⟨(u₂ : ℕ), Nat.lt_trans u₂.isLt i.1.isLt⟩, i.1) =
            ⟨(u₂ : ℕ), Nat.lt_trans u₂.isLt i.1.isLt⟩ := by
          have hlt : (⟨(u₂ : ℕ), Nat.lt_trans u₂.isLt i.1.isLt⟩ : Fin n) < i.1 := u₂.isLt
          simp [minEndpoint, min_eq_left hlt.le]
        have hval := congrArg (fun x ↦ (minEndpoint x : ℕ)) heq
        rw [hmin1, hmin2] at hval; exact Fin.ext hval
      · obtain ⟨heF, hmax⟩ := Finset.mem_filter.mp he
        have hlt : minEndpoint e < i.1 := hmax ▸ minEndpoint_lt_maxEndpoint (hF e heF)
        refine ⟨⟨(minEndpoint e : ℕ), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [← hmax] using (sym2_minEndpoint_maxEndpoint e).symm ▸ heF
        · simpa [← hmax] using sym2_minEndpoint_maxEndpoint e
    rw [hcard_eq, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    rw [← val_maxEndpoint_eq_maxEndpointNat e, (Finset.mem_filter.mp he).2]
  simp_rw [hfiber]
  let toSub : ∀ e ∈ F, {i : Fin n // 0 < (i : ℕ)} := fun e he ↦
    ⟨maxEndpoint e, Nat.lt_of_le_of_lt (Nat.zero_le _) (minEndpoint_lt_maxEndpoint (hF e he))⟩
  have hpart : F = Finset.univ.biUnion
      (fun i : {i : Fin n // 0 < (i : ℕ)} ↦ F.filter (fun e ↦ maxEndpoint e = i.1)) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun he ↦ ⟨toSub e he, he, rfl⟩, fun ⟨_, he, _⟩ ↦ he⟩
  conv_rhs => rw [hpart]
  rw [Finset.prod_biUnion]
  intro i₁ _ i₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he₁ he₂
  have h1 := (Finset.mem_filter.mp he₁).2
  have h2 := (Finset.mem_filter.mp he₂).2
  exact hne (Subtype.ext (h1.symm.trans h2))

private lemma map_sup_prod_uniformRecursiveDagMeasure (n a b : ℕ) :
    ((uniformRecursiveDagMeasure n a).prod (uniformRecursiveDagMeasure n b)).map
        (fun p : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ p.1 ⊔ p.2) =
      uniformRecursiveDagMeasure n (a + b) := by
  let μa := Measure.pi fun _ : Fin a ↦ uniformRecursiveTreeMeasure n
  let μb := Measure.pi fun _ : Fin b ↦ uniformRecursiveTreeMeasure n
  let μab := Measure.pi fun _ : Fin (a + b) ↦ uniformRecursiveTreeMeasure n
  let splitFun : (Fin (a + b) → SimpleGraph (Fin n)) →
      (Fin a → SimpleGraph (Fin n)) × (Fin b → SimpleGraph (Fin n)) :=
    fun Gs ↦ (fun i ↦ Gs (Fin.castAdd b i), fun j ↦ Gs (Fin.natAdd a j))
  have hsplit_meas : μab.map splitFun = μa.prod μb := by
    refine Measure.ext_iff_singleton.mpr fun ⟨Gs₁, Gs₂⟩ ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    let Gs₀ : Fin (a + b) → SimpleGraph (Fin n) := Fin.addCases Gs₁ Gs₂
    have hpre : splitFun ⁻¹' {(Gs₁, Gs₂)} = {Gs₀} := by
      ext Gs; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, splitFun, Gs₀]
      constructor
      · rintro ⟨rfl, rfl⟩; funext k
        refine Fin.addCases (m := a) (n := b)
          (motive := fun k ↦ Gs k = Fin.addCases (fun i ↦ Gs (Fin.castAdd b i))
            (fun j ↦ Gs (Fin.natAdd a j)) k) (fun i ↦ by simp) (fun j ↦ by simp) k
      · rintro rfl; exact ⟨funext fun i ↦ by simp, funext fun j ↦ by simp⟩
    rw [hpre, ← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton, Fin.prod_univ_add]
    simp [Gs₀]
  let supFn : (Fin a → SimpleGraph (Fin n)) → SimpleGraph (Fin n) := fun Gs ↦ ⨆ j, Gs j
  let supFn' : (Fin b → SimpleGraph (Fin n)) → SimpleGraph (Fin n) := fun Gs ↦ ⨆ j, Gs j
  rw [uniformRecursiveDagMeasure_def n a, uniformRecursiveDagMeasure_def n b,
    uniformRecursiveDagMeasure_def n (a + b)]
  change Measure.map (fun p : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ p.1 ⊔ p.2)
      ((μa.map supFn).prod (μb.map supFn')) = μab.map (fun Gs ↦ ⨆ j, Gs j)
  have hmp : (μa.map supFn).prod (μb.map supFn') =
      (μa.prod μb).map (Prod.map supFn supFn') :=
    Measure.map_prod_map (f := supFn) (g := supFn') μa μb
      measurable_iSup_simpleGraph measurable_iSup_simpleGraph
  rw [hmp, ← hsplit_meas,
    Measure.map_map (measurable_of_countable _)
      (measurable_iSup_simpleGraph.prodMap measurable_iSup_simpleGraph),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1; funext Gs; ext u v
  simp only [Function.comp_apply, Prod.map_apply, splitFun, sup_adj, iSup_adj]
  exact ⟨by rintro (⟨i, hi⟩ | ⟨j, hj⟩); exacts [⟨Fin.castAdd b i, hi⟩, ⟨Fin.natAdd a j, hj⟩],
    fun ⟨k, hk⟩ ↦ Fin.addCases (fun i hi ↦ Or.inl ⟨i, hi⟩) (fun j hj ↦ Or.inr ⟨j, hj⟩) k hk⟩

/-- Decreasing-event monotonicity in `ℓ` for `uniformRecursiveDagMeasure n ℓ`. -/
theorem uniformRecursiveDagMeasure_real_mono_of_isLowerSet {n m ℓ : ℕ}
    {B : Set (SimpleGraph (Fin n))} (hB : IsLowerSet B) (hmℓ : m ≤ ℓ) :
    (uniformRecursiveDagMeasure n ℓ).real B ≤ (uniformRecursiveDagMeasure n m).real B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmℓ
  rw [← map_sup_prod_uniformRecursiveDagMeasure n m d, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (Set.toFinite B).measurableSet]
  have hsub : (fun p : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ p.1 ⊔ p.2) ⁻¹' B ⊆
      B ×ˢ Set.univ := fun p hp ↦ ⟨hB le_sup_left hp, Set.mem_univ p.2⟩
  have hm := measure_mono (μ := (uniformRecursiveDagMeasure n m).prod
    (uniformRecursiveDagMeasure n d)) hsub
  rw [Measure.prod_prod, measure_univ, mul_one] at hm
  exact ENNReal.toReal_mono (measure_ne_top _ _) hm

/-- **Independent `2`-dag block domination**: for any lower set `B` of simple graphs on `Fin n` and
`2 ≤ ℓ`,
`(uniformRecursiveDagMeasure n ℓ).real B ≤ ((uniformRecursiveDagMeasure n 2).real B) ^ (ℓ / 2)`. -/
theorem uniformRecursiveDagMeasure_real_le_pow_div_two {n ℓ : ℕ}
    {B : Set (SimpleGraph (Fin n))} (hB : IsLowerSet B) (hℓ : 2 ≤ ℓ) :
    (uniformRecursiveDagMeasure n ℓ).real B ≤
      ((uniformRecursiveDagMeasure n 2).real B) ^ (ℓ / 2) := by
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    by_cases hℓ4 : ℓ < 4
    · rw [show ℓ / 2 = 1 by omega, pow_one]
      exact uniformRecursiveDagMeasure_real_mono_of_isLowerSet hB hℓ
    · have hm2 : 2 ≤ ℓ - 2 := by omega
      have hsplit_eq : ℓ = 2 + (ℓ - 2) := by omega
      rw [show ℓ / 2 = 1 + (ℓ - 2) / 2 by omega, pow_add, pow_one]
      conv_lhs => rw [hsplit_eq, ← map_sup_prod_uniformRecursiveDagMeasure n 2 (ℓ - 2)]
      have hsub : (fun p : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ p.1 ⊔ p.2) ⁻¹' B ⊆
          B ×ˢ B := fun p hp ↦ ⟨hB le_sup_left hp, hB le_sup_right hp⟩
      rw [measureReal_def,
        Measure.map_apply (measurable_of_countable _) (Set.toFinite B).measurableSet]
      have hle : ((uniformRecursiveDagMeasure n 2).prod (uniformRecursiveDagMeasure n (ℓ - 2)))
          ((fun p : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ p.1 ⊔ p.2) ⁻¹' B) ≤
          ((uniformRecursiveDagMeasure n 2).prod (uniformRecursiveDagMeasure n (ℓ - 2)))
            (B ×ˢ B) := measure_mono hsub
      have hle' := ENNReal.toReal_mono (measure_ne_top _ _) hle
      rw [Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def] at hle'
      exact hle'.trans (mul_le_mul_of_nonneg_left (ih (ℓ - 2) (by omega) hm2) measureReal_nonneg)

/-- **Concrete strict negative-correlation witness on `Fin 4` at `ℓ = 2`**: for the two edges
`e₁ = s(0, 3)` and `e₂ = s(1, 3)` sharing larger endpoint `3`, each individual edge appears with
probability `5 / 9`, both appear jointly with probability `2 / 9 < (5 / 9) ^ 2`, and the
Cooper–Frieze inhomogeneous upper bound evaluates to `4 / 9`. -/
theorem uniformRecursiveDagMeasure_fin4_two_witness :
    let e₁ : Sym2 (Fin 4) := s(0, 3)
    let e₂ : Sym2 (Fin 4) := s(1, 3)
    let F : Finset (Sym2 (Fin 4)) := {e₁, e₂}
    (∀ e ∈ F, ¬ e.IsDiag) ∧
      (uniformRecursiveDagMeasure 4 2).real {G | e₁ ∈ G.edgeSet} = 5 / 9 ∧
      (uniformRecursiveDagMeasure 4 2).real {G | e₂ ∈ G.edgeSet} = 5 / 9 ∧
      (uniformRecursiveDagMeasure 4 2).real {G | (F : Set (Sym2 (Fin 4))) ⊆ G.edgeSet} =
        2 / 9 ∧
      (∏ e ∈ F, min 1 ((2 : ℝ) / (maxEndpointNat e : ℝ))) = 4 / 9 := by
  intro e₁ e₂ F
  have hnd : ∀ e ∈ F, ¬ e.IsDiag := by decide
  have := isProbabilityMeasure_attFactor 4
  -- Step 1: Project `Fin 2 → AttachmentSeq 4` to the uniform `(Fin 3 × Fin 3)` law at vertex `3`.
  let idx₃ : {i : Fin 4 // 0 < (i : ℕ)} := ⟨3, by decide⟩
  let proj : (Fin 2 → AttachmentSeq 4) → Fin 3 × Fin 3 := fun πs ↦ (πs 0 idx₃, πs 1 idx₃)
  have hproj_law : ((Measure.pi fun _ : Fin 2 ↦ attMeasure 4).map proj) =
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))).prod
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))) := by
    refine Measure.ext_iff_singleton.mpr fun ⟨a, b⟩ ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : proj ⁻¹' {(a, b)} =
        Set.univ.pi (fun j : Fin 2 ↦ (fun π : AttachmentSeq 4 ↦ π idx₃) ⁻¹'
          (if j = 0 then {a} else {b})) := by
      ext πs
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, Fin.forall_fin_two,
        Prod.ext_iff, ↓reduceIte, show ¬ ((1 : Fin 2) = 0) by decide, proj]
    rw [hpre, Measure.pi_pi, Fin.prod_univ_two, ← Set.singleton_prod_singleton, Measure.prod_prod]
    simp only [↓reduceIte, show ¬ ((1 : Fin 2) = 0) by decide]
    have heval : ∀ c : Fin 3, (attMeasure 4) ((fun π : AttachmentSeq 4 ↦ π idx₃) ⁻¹' {c}) =
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))) {c} := fun c ↦
      (MeasureTheory.measurePreserving_eval
          (fun i : {i : Fin 4 // 0 < (i : ℕ)} ↦
            ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))) idx₃).measure_preimage
        (MeasurableSet.singleton c).nullMeasurableSet
    rw [heval a, heval b]
  have hcalc : ∀ S : Finset (Fin 3 × Fin 3),
      ((Measure.pi fun _ : Fin 2 ↦ attMeasure 4).map proj).real
        (S : Set (Fin 3 × Fin 3)) = (S.card : ℝ) / 9 := fun S ↦ by
    rw [hproj_law, measureReal_def, ← sum_measure_singleton]
    have hpt : ∀ p : Fin 3 × Fin 3,
        ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))).prod
          (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)))) {p} = (9 : ℝ≥0∞)⁻¹ := by
      rintro ⟨a, b⟩
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, ← Finset.coe_univ,
        Finset.uniformOn_coe_finset_apply_singleton,
        Finset.uniformOn_coe_finset_apply_singleton]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    simp_rw [hpt]
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv]
    norm_num [div_eq_mul_inv]
  -- Step 2: Pull edge-containment events on `uniformRecursiveDagMeasure 4 2` back along `proj`.
  have hdag_eq : ∀ A : Set (SimpleGraph (Fin 4)),
      (uniformRecursiveDagMeasure 4 2).real A =
        (Measure.pi fun _ : Fin 2 ↦ attMeasure 4).real
          ((fun πs : Fin 2 → AttachmentSeq 4 ↦
            ⨆ j : Fin 2, recursiveTreeOfParent (πs j)) ⁻¹' A) := fun A ↦ by
    rw [uniformRecursiveDagMeasure_eq_map_attMeasure, measureReal_def,
      Measure.map_apply (measurable_of_countable _) (Set.toFinite A).measurableSet,
      ← measureReal_def]
  have hedge : ∀ (u : Fin 4) (hu : u < 3),
      (fun πs : Fin 2 → AttachmentSeq 4 ↦ ⨆ j : Fin 2, recursiveTreeOfParent (πs j)) ⁻¹'
        {G | s(u, (3 : Fin 4)) ∈ G.edgeSet} =
      proj ⁻¹' {q : Fin 3 × Fin 3 | q.1 = ⟨(u : ℕ), hu⟩ ∨ q.2 = ⟨(u : ℕ), hu⟩} := by
    intro u hu; ext πs
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_edgeSet, iSup_adj, Fin.exists_fin_two,
      proj, idx₃]
    exact or_congr (recursiveTreeOfParent_adj_of_lt (πs 0) hu)
      (recursiveTreeOfParent_adj_of_lt (πs 1) hu)
  -- Step 3: Evaluate the marginals `5 / 9`, joint probability `2 / 9`, and product bound `4 / 9`.
  refine ⟨hnd, ?_, ?_, ?_, ?_⟩
  · let S₁ : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun q ↦ q.1 = 0 ∨ q.2 = 0
    have hcard₁ : S₁.card = 5 := by decide
    rw [hdag_eq, hedge 0 (by decide),
      show {q : Fin 3 × Fin 3 | q.1 = ⟨(0 : Fin 4), by decide⟩ ∨
          q.2 = ⟨(0 : Fin 4), by decide⟩} = (S₁ : Set (Fin 3 × Fin 3)) by ext q; simp [S₁],
      ← map_measureReal_apply (measurable_of_countable _) S₁.measurableSet, hcalc S₁, hcard₁]
    norm_num
  · let S₂ : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun q ↦ q.1 = 1 ∨ q.2 = 1
    have hcard₂ : S₂.card = 5 := by decide
    rw [hdag_eq, hedge 1 (by decide),
      show {q : Fin 3 × Fin 3 | q.1 = ⟨(1 : Fin 4), by decide⟩ ∨
          q.2 = ⟨(1 : Fin 4), by decide⟩} = (S₂ : Set (Fin 3 × Fin 3)) by ext q; simp [S₂],
      ← map_measureReal_apply (measurable_of_countable _) S₂.measurableSet, hcalc S₂, hcard₂]
    norm_num
  · let S₁₂ : Finset (Fin 3 × Fin 3) :=
      Finset.univ.filter fun q ↦ (q.1 = 0 ∨ q.2 = 0) ∧ (q.1 = 1 ∨ q.2 = 1)
    have hcard₁₂ : S₁₂.card = 2 := by decide
    have hsetF : {G : SimpleGraph (Fin 4) | (F : Set (Sym2 (Fin 4))) ⊆ G.edgeSet} =
        {G | e₁ ∈ G.edgeSet} ∩ {G | e₂ ∈ G.edgeSet} := by ext G; simp [F, Set.insert_subset_iff]
    rw [hsetF, hdag_eq, Set.preimage_inter, hedge 0 (by decide), hedge 1 (by decide),
      ← Set.preimage_inter,
      show ({q : Fin 3 × Fin 3 | q.1 = ⟨(0 : Fin 4), by decide⟩ ∨
            q.2 = ⟨(0 : Fin 4), by decide⟩} ∩
          {q | q.1 = ⟨(1 : Fin 4), by decide⟩ ∨ q.2 = ⟨(1 : Fin 4), by decide⟩}) =
        (S₁₂ : Set (Fin 3 × Fin 3)) by ext q; simp [S₁₂],
      ← map_measureReal_apply (measurable_of_countable _) S₁₂.measurableSet, hcalc S₁₂, hcard₁₂]
    norm_num
  · rw [Finset.prod_pair (by decide : e₁ ≠ e₂)]
    simp only [e₁, e₂, maxEndpointNat_mk]; norm_num

end UniformRecursiveDag

end SimpleGraph
