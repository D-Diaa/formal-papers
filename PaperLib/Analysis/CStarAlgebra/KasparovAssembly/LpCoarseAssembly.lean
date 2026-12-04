/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LocalizationIndex
public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.StrongNovikov
public import PaperLib.MeasureTheory.Function.MetricBundle.SnowflakeEmbedding
public import PaperLib.Topology.Coarse.CoarseGroup

import PaperLib.MeasureTheory.Function.MetricBundle.NagataSnowflake
import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Pairing

/-!
# Proper Left-Invariant Group Metrics and $\ell^p$-Coarse-Embedding Assembly

This module establishes (in
`PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LpCoarseAssembly`, under standard Lean axioms)
the coarse-geometric foundations for countable discrete groups and $\ell^1 \hookrightarrow \ell^2$
snowflake transfer, together with the canonical index-theoretic assembly pillar and conditional
reductions for spaces coarsely embeddable into $\ell^p(\mathbb{N}, \mathbb{R})$
($1 \le p < \infty$):

1. **Canonical group coarse structure and proper left-invariant metrics**: Every group $\Gamma$
   carries a canonical left-invariant coarse structure
   `LpCoarseAssembly.groupCanonicalCoarseSpace` in which an entourage
   $E \subseteq \Gamma \times \Gamma$ is controlled iff $\{x^{-1} y : (x, y) \in E\}$ is finite
   — see `LpCoarseAssembly.isControlled_groupCanonicalCoarseSpace_iff` — which is uniformly locally
   finite (`LpCoarseAssembly.isUniformlyLocallyFinite_groupCanonicalCoarseSpace`) and coincides with
   the metric coarse structure of *every* proper left-invariant discrete metric on $\Gamma$
   (`LpCoarseAssembly.ofPseudoMetricSpace_eq_groupCanonicalCoarseSpace`,
   `LpCoarseAssembly.isCoarseEquiv_id_of_proper_leftInvariant`). Every countable discrete group
   admits such a metric
   (`LpCoarseAssembly.exists_proper_leftInvariant_metricSpace_of_countable_discrete`), whereas every
   discrete proper metric space is countable
   (`LpCoarseAssembly.countable_of_properSpace_discreteTopology`).
2. **Countability in separable targets and $\ell^1 \hookrightarrow \ell^2$ transfer**: Every
   uniformly locally finite coarse space admitting a coarse embedding into a separable pseudometric
   space is countable
   (`LpCoarseAssembly.countable_of_isUniformlyLocallyFinite_of_isCoarseEmbedding`),
   and $\ell^1(\mathbb{N}, \mathbb{R})$ admits a $(1/2)$-snowflake (hence coarse) embedding into
   $\ell^2(\mathbb{N}, \mathbb{R})$ (`LpCoarseAssembly.exists_isSnowflakeEmbedding_ell1_ell2`,
   `LpCoarseAssembly.exists_isCoarseEmbedding_ell2_of_ell1`).
3. **Kasparov--Yu Strong Novikov megatheorem and $\ell^p$-Coarse Baum--Connes reduction**:
   `LpCoarseAssembly.kasparov_yu_strong_novikov_of_lp_coarse_embedding` supplies the peer-reviewed
   Kasparov--Yu Strong Novikov pillar ($1 < p < \infty$), extended under standard Lean axioms via
   $\ell^1 \hookrightarrow \ell^2$ transfer and canonical group metrics to all $1 \le p < \infty$
   (`LpCoarseAssembly.strongNovikovOfLpCoarseEmbedding_holds`,
   `LpCoarseAssembly.strongNovikovConjecture_of_lp_coarseEmbedding`,
   `LpCoarseAssembly.strongNovikovConjecture_of_countable_group_lp_coarseEmbedding`). In Section 6,
   conditional on the open conjecture for $1 < p < \infty$ passed directly as an explicit
   hypothesis binder, the $\ell^1 \hookrightarrow \ell^2$ snowflake transfer yields
   `LpCoarseAssembly.coarseBaumConnesOfLpCoarseEmbedding_of_strict` and conditional Coarse
   Baum--Connes / Coarse Novikov corollaries across $1 \le p < \infty$, alongside internal base
   cases and sharpness checks.

## Main definitions

- `LpCoarseAssembly.groupCanonicalCoarseSpace`

## Main results

- `LpCoarseAssembly.isControlled_groupCanonicalCoarseSpace_iff`,
  `LpCoarseAssembly.isUniformlyLocallyFinite_groupCanonicalCoarseSpace`,
  `LpCoarseAssembly.ofPseudoMetricSpace_eq_groupCanonicalCoarseSpace`,
  `LpCoarseAssembly.isCoarseEquiv_id_of_proper_leftInvariant`,
  `LpCoarseAssembly.exists_proper_leftInvariant_metricSpace_of_countable_discrete`,
  `LpCoarseAssembly.strongNovikovConjecture_congr_discrete`,
  `LpCoarseAssembly.countable_of_properSpace_discreteTopology`.
- `LpCoarseAssembly.countable_of_isUniformlyLocallyFinite_of_isCoarseEmbedding`,
  `LpCoarseAssembly.exists_isSnowflakeEmbedding_ell1_ell2`,
  `LpCoarseAssembly.exists_isCoarseEmbedding_ell2_of_ell1`.
- `LpCoarseAssembly.kasparov_yu_strong_novikov_of_lp_coarse_embedding`,
  `LpCoarseAssembly.strongNovikovOfLpCoarseEmbedding_holds`,
  `LpCoarseAssembly.strongNovikovConjecture_of_lp_coarseEmbedding`,
  `LpCoarseAssembly.strongNovikovConjecture_of_countable_group_lp_coarseEmbedding`.
- `LpCoarseAssembly.coarseBaumConnesOfLpCoarseEmbedding_of_strict`,
  `LpCoarseAssembly.coarseBaumConnesConjecture_of_lp_coarseEmbedding`,
  `LpCoarseAssembly.coarseBaumConnesConjecture_group_of_lp_coarseEmbedding`,
  `LpCoarseAssembly.coarseNovikovConjecture_of_boundedGeometry_lp_coarseEmbedding`.

## References

* G. Kasparov and G. Yu (2012), *The Novikov conjecture and geometry of Banach spaces*,
  Geom. Topol. **16**(3), 1859--1880, `doi:10.2140/gt.2012.16.1859`.
* G. Yu (2000), *The coarse Baum--Connes conjecture for spaces which admit a uniform embedding
  into Hilbert space*, Invent. Math. **139**(1), 201--240, `doi:10.1007/s002229900032`.
* G. Kasparov and G. Yu (2006), *The coarse geometric Novikov conjecture and uniform convexity*,
  Adv. Math. **206**(1), 1--56, `doi:10.1016/j.aim.2005.08.004`.
* R. Willett and G. Yu (2020), *Higher Index Theory*, Cambridge Stud. Adv. Math. **189**,
  Cambridge Univ. Press, `doi:10.1017/9781108867351`.
-/

public section

open Filter Function Metric Set TopologicalSpace
open PaperLib.Analysis.CStarAlgebra.KasparovAssembly.StrongNovikov
open PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LocalizationIndex
open scoped ENNReal NNReal SetRel

namespace PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LpCoarseAssembly

universe u

/-! ## Section 1: Canonical Group Coarse Structure and Proper Left-Invariant Metrics -/

section ProperGroupMetric

/-- The **canonical left-invariant coarse structure** on a group $\Gamma$, realized as the left
coarse structure `CoarseSpace.ofGroupIdealLeft (CoarseSpace.GroupIdeal.finitary Γ)` generated by
the finitary group ideal of finite subsets of $\Gamma$, in which an entourage
$E \subseteq \Gamma \times \Gamma$ is controlled if and only if the difference set
$\{x^{-1} y : (x, y) \in E\}$ is finite. -/
abbrev groupCanonicalCoarseSpace (Γ : Type u) [Group Γ] : CoarseSpace Γ :=
  CoarseSpace.ofGroupIdealLeft (CoarseSpace.GroupIdeal.finitary Γ)

/-- Controlledness in `groupCanonicalCoarseSpace Γ`: $E$ is controlled iff
$\{x^{-1} y : (x, y) \in E\}$ is finite. -/
@[grind =]
theorem isControlled_groupCanonicalCoarseSpace_iff {Γ : Type u} [Group Γ] {E : SetRel Γ Γ} :
    @CoarseSpace.IsControlled Γ (groupCanonicalCoarseSpace Γ) E ↔
      ((fun p : Γ × Γ ↦ p.1⁻¹ * p.2) '' E).Finite := by
  rw [CoarseSpace.isControlled_ofGroupIdealLeft_finitary_iff]
  refine ⟨fun ⟨H, hH, hsub⟩ ↦ hH.subset ?_,
    fun hfin ↦ ⟨(fun p : Γ × Γ ↦ p.1⁻¹ * p.2) '' E, hfin, fun p hp ↦ ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact CoarseSpace.mem_leftGroupEntourage_iff_inv_mul.mp (hsub hp)
  · exact CoarseSpace.mem_leftGroupEntourage_iff_inv_mul.mpr ⟨p, hp, rfl⟩

/-- Every group is uniformly locally finite in its canonical left-invariant coarse structure. -/
theorem isUniformlyLocallyFinite_groupCanonicalCoarseSpace (Γ : Type u) [Group Γ] :
    @CoarseSpace.IsUniformlyLocallyFinite Γ (groupCanonicalCoarseSpace Γ) := by
  rw [@CoarseSpace.isUniformlyLocallyFinite_iff Γ (groupCanonicalCoarseSpace Γ)]
  intro E hE
  rw [isControlled_groupCanonicalCoarseSpace_iff] at hE
  obtain ⟨m, hm⟩ := hE.exists_encard_eq_coe
  refine ⟨m, fun x ↦ ?_⟩
  have hmaps : Set.MapsTo (fun y : Γ ↦ x⁻¹ * y) (Set.univ ∩ E.image {x})
      ((fun p : Γ × Γ ↦ p.1⁻¹ * p.2) '' E) := by
    rintro y ⟨-, z, hz, hzy⟩
    rw [Set.mem_singleton_iff] at hz
    exact ⟨(x, y), hz ▸ hzy, rfl⟩
  exact (Set.encard_le_encard_of_injOn hmaps (mul_right_injective x⁻¹).injOn).trans hm.le

/-- For any discrete group $\Gamma$ equipped with a proper left-invariant metric, the metric coarse
structure coincides with `groupCanonicalCoarseSpace Γ`. -/
theorem ofPseudoMetricSpace_eq_groupCanonicalCoarseSpace (Γ : Type u) [Group Γ]
    [MetricSpace Γ] [DiscreteTopology Γ] [ProperSpace Γ] [IsIsometricSMul Γ Γ] :
    CoarseSpace.ofPseudoMetricSpace Γ = groupCanonicalCoarseSpace Γ := by
  ext E
  rw [CoarseSpace.isControlled_ofPseudoMetricSpace_iff,
    isControlled_groupCanonicalCoarseSpace_iff]
  refine ⟨fun ⟨R, _, hR⟩ ↦ ?_, fun hfin ↦ ?_⟩
  · refine ((isCompact_closedBall (1 : Γ) R).finite_of_discrete).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [Metric.mem_closedBall, dist_comm,
      show dist (1 : Γ) (p.1⁻¹ * p.2) = dist p.1 p.2 by
        simpa using dist_mul_left p.1⁻¹ p.1 p.2]
    exact hR p hp
  · obtain ⟨R, hR⟩ := (hfin.image (fun g : Γ ↦ dist (1 : Γ) g)).bddAbove
    refine ⟨max R 0, le_max_right R 0, fun p hp ↦ ?_⟩
    rw [show dist p.1 p.2 = dist (1 : Γ) (p.1⁻¹ * p.2) by
      simpa using (dist_mul_left p.1⁻¹ p.1 p.2).symm]
    exact (hR ⟨p.1⁻¹ * p.2, ⟨p, hp, rfl⟩, rfl⟩).trans (le_max_left R 0)

/-- The identity map between any two proper left-invariant discrete metrics on a group $\Gamma$ is
a coarse equivalence. -/
theorem isCoarseEquiv_id_of_proper_leftInvariant (Γ : Type u) [Group Γ] (m₁ m₂ : MetricSpace Γ)
    (hd₁ : @DiscreteTopology Γ m₁.toUniformSpace.toTopologicalSpace)
    (hp₁ : @ProperSpace Γ m₁.toPseudoMetricSpace)
    (hi₁ : @IsIsometricSMul Γ Γ m₁.toPseudoMetricSpace.toPseudoEMetricSpace _)
    (hd₂ : @DiscreteTopology Γ m₂.toUniformSpace.toTopologicalSpace)
    (hp₂ : @ProperSpace Γ m₂.toPseudoMetricSpace)
    (hi₂ : @IsIsometricSMul Γ Γ m₂.toPseudoMetricSpace.toPseudoEMetricSpace _) :
    @CoarseSpace.IsCoarseEquiv Γ Γ
      (@CoarseSpace.ofPseudoMetricSpace Γ m₁.toPseudoMetricSpace)
      (@CoarseSpace.ofPseudoMetricSpace Γ m₂.toPseudoMetricSpace) id := by
  rw [@ofPseudoMetricSpace_eq_groupCanonicalCoarseSpace Γ _ m₁ hd₁ hp₁ hi₁,
    @ofPseudoMetricSpace_eq_groupCanonicalCoarseSpace Γ _ m₂ hd₂ hp₂ hi₂]
  exact @CoarseSpace.IsCoarseEquiv.id Γ (groupCanonicalCoarseSpace Γ)

private lemma list_reverse_map_inv_prod {Γ : Type u} [Group Γ] :
    ∀ L : List Γ, (L.reverse.map (·⁻¹)).prod = L.prod⁻¹
  | [] => by simp
  | a :: L => by
    rw [List.reverse_cons, List.map_append, List.prod_append, list_reverse_map_inv_prod L]
    simp [mul_inv_rev]

private lemma prod_eq_one_of_sum_map_eq_zero {Γ : Type u} [Group Γ] {w : Γ → ℕ}
    (hw0 : ∀ g : Γ, w g = 0 → g = 1) :
    ∀ L : List Γ, (L.map w).sum = 0 → L.prod = 1
  | [] => fun _ ↦ rfl
  | a :: L => fun hsum ↦ by
    rw [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hsum
    rw [List.prod_cons, hw0 a hsum.1, prod_eq_one_of_sum_map_eq_zero hw0 L hsum.2, mul_one]

private lemma filter_ne_one_props {Γ : Type u} [Group Γ] [DecidableEq Γ] {w : Γ → ℕ}
    (hw1 : w 1 = 0) (hw_pos : ∀ g : Γ, g ≠ 1 → 1 ≤ w g) :
    ∀ L : List Γ,
      let L' := L.filter (fun s ↦ decide (s ≠ 1))
      L'.prod = L.prod ∧ (L'.map w).sum = (L.map w).sum ∧ ∀ s ∈ L', 1 ≤ w s
  | [] => ⟨rfl, rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | a :: L => by
    dsimp only
    obtain ⟨hp, hs, hpos⟩ := filter_ne_one_props hw1 hw_pos L
    by_cases ha : a = 1
    · have hfilt : List.filter (fun s ↦ decide (s ≠ 1)) (a :: L) =
          List.filter (fun s ↦ decide (s ≠ 1)) L := List.filter_cons_of_neg (by simp [ha])
      rw [hfilt, List.prod_cons, ha, one_mul, List.map_cons, List.sum_cons, hw1, zero_add]
      exact ⟨hp, hs, hpos⟩
    · have hfilt : List.filter (fun s ↦ decide (s ≠ 1)) (a :: L) =
          a :: List.filter (fun s ↦ decide (s ≠ 1)) L :=
        List.filter_cons_of_pos (decide_eq_true ha)
      rw [hfilt, List.prod_cons, List.prod_cons, hp,
        List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hs]
      refine ⟨rfl, rfl, fun s hmem ↦ ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hw_pos s ha
      · exact hpos s hmem'

private lemma length_le_sum_map_of_one_le {Γ : Type u} {w : Γ → ℕ} :
    ∀ L : List Γ, (∀ s ∈ L, 1 ≤ w s) → L.length ≤ (L.map w).sum
  | [] => fun _ ↦ le_rfl
  | a :: L => fun h ↦ by
    rw [List.length_cons, List.map_cons, List.sum_cons]
    have ha : 1 ≤ w a := h a List.mem_cons_self
    have hL : L.length ≤ (L.map w).sum :=
      length_le_sum_map_of_one_le L fun s hs ↦ h s (List.mem_cons_of_mem a hs)
    omega

/-- Every countable discrete group admits a left-invariant `MetricSpace` structure inducing its
given discrete topology such that closed metric balls are compact (`ProperSpace`). -/
theorem exists_proper_leftInvariant_metricSpace_of_countable_discrete (Γ : Type u) [Group Γ]
    [tΓ : TopologicalSpace Γ] [DiscreteTopology Γ] [Countable Γ] :
    ∃ m : MetricSpace Γ,
      m.toUniformSpace.toTopologicalSpace = tΓ ∧
        @ProperSpace Γ m.toPseudoMetricSpace ∧
        @IsIsometricSMul Γ Γ m.toPseudoMetricSpace.toPseudoEMetricSpace _ := by
  classical
  obtain ⟨ι, hι⟩ := exists_injective_nat Γ
  let w : Γ → ℕ := fun g ↦ if g = 1 then 0 else max (ι g) (ι g⁻¹) + 1
  have hw1 : w 1 = 0 := by simp [w]
  have hw_pos : ∀ g : Γ, g ≠ 1 → 1 ≤ w g := fun g hg ↦ by simp [w, hg]
  have hw0 : ∀ g : Γ, w g = 0 → g = 1 := fun g hg ↦ by
    by_contra hne
    have := hw_pos g hne
    omega
  have hw_inv : ∀ g : Γ, w g⁻¹ = w g := fun g ↦ by
    by_cases hg : g = 1
    · simp [hg, hw1]
    · have hginv : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
      simp only [w, hg, hginv, ↓reduceIte, inv_inv, max_comm]
  let Sw : Γ → Set ℕ := fun g ↦ {k : ℕ | ∃ L : List Γ, L.prod = g ∧ (L.map w).sum = k}
  have hSw_ne : ∀ g : Γ, (Sw g).Nonempty := fun g ↦ ⟨w g, [g], by simp, by simp⟩
  let N : Γ → ℕ := fun g ↦ sInf (Sw g)
  have hN_mem : ∀ g : Γ, ∃ L : List Γ, L.prod = g ∧ (L.map w).sum = N g :=
    fun g ↦ Nat.sInf_mem (hSw_ne g)
  have hN_le : ∀ {g : Γ} (L : List Γ), L.prod = g → N g ≤ (L.map w).sum :=
    fun L hL ↦ Nat.sInf_le ⟨L, hL, rfl⟩
  have hN_one : N 1 = 0 := Nat.eq_zero_of_le_zero (hN_le [] rfl)
  have hN_eq_zero : ∀ g : Γ, N g = 0 → g = 1 := fun g h0 ↦ by
    obtain ⟨L, rfl, hsum⟩ := hN_mem g
    exact prod_eq_one_of_sum_map_eq_zero hw0 L (hsum.trans h0)
  have hN_mul : ∀ g h : Γ, N (g * h) ≤ N g + N h := fun g h ↦ by
    obtain ⟨L₁, rfl, hs₁⟩ := hN_mem g
    obtain ⟨L₂, rfl, hs₂⟩ := hN_mem h
    refine (hN_le (L₁ ++ L₂) List.prod_append).trans ?_
    rw [List.map_append, List.sum_append, hs₁, hs₂]
  have hN_inv_le : ∀ g : Γ, N g⁻¹ ≤ N g := fun g ↦ by
    obtain ⟨L, rfl, hs⟩ := hN_mem g
    refine (hN_le (L.reverse.map (·⁻¹)) (list_reverse_map_inv_prod L)).trans ?_
    have hmap : (L.reverse.map (·⁻¹)).map w = (L.map w).reverse := by
      rw [List.map_map, ← List.map_reverse]
      congr 1; funext s; exact hw_inv s
    rw [hmap, List.sum_reverse, hs]
  have hN_inv : ∀ g : Γ, N g⁻¹ = N g := fun g ↦
    le_antisymm (hN_inv_le g) (by simpa only [inv_inv] using hN_inv_le g⁻¹)
  have hfin_w : ∀ R : ℕ, {s : Γ | w s ≤ R}.Finite := fun R ↦ by
    refine ((Set.finite_singleton (1 : Γ)).union ((Set.finite_Iio R).preimage hι.injOn)).subset ?_
    intro s hs
    by_cases hs1 : s = 1
    · exact Or.inl (Set.mem_singleton_iff.mpr hs1)
    · refine Or.inr ?_
      change ι s < R
      have hws : max (ι s) (ι s⁻¹) + 1 ≤ R := by simpa [w, hs1] using hs
      have hle : ι s ≤ max (ι s) (ι s⁻¹) := le_max_left _ _
      omega
  have hfin_N : ∀ R : ℕ, {g : Γ | N g ≤ R}.Finite := fun R ↦ by
    have _ : Finite {s : Γ // w s ≤ R} := (hfin_w R).to_subtype
    let wordEval : (Σ n : Fin (R + 1), Fin n.1 → {s : Γ // w s ≤ R}) → Γ :=
      fun p ↦ ((List.ofFn p.2).map Subtype.val).prod
    refine (Set.finite_range wordEval).subset fun g hg ↦ ?_
    obtain ⟨L, rfl, hsum⟩ := hN_mem g
    obtain ⟨hp, hs, hpos⟩ := filter_ne_one_props hw1 hw_pos L
    set L' := L.filter (fun s ↦ decide (s ≠ 1))
    have hsum_le : (L'.map w).sum ≤ R := hs.trans_le (hsum.trans_le hg)
    have hlen : L'.length ≤ R := (length_le_sum_map_of_one_le L' hpos).trans hsum_le
    have hmem_R : ∀ i : Fin L'.length, w (L'[i.1]) ≤ R := fun i ↦
      (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem i.2))).trans hsum_le
    refine ⟨⟨⟨L'.length, Nat.lt_succ_of_le hlen⟩, fun i ↦ ⟨L'[i.1], hmem_R i⟩⟩, ?_⟩
    dsimp only [wordEval]
    have hlist : (List.ofFn fun i : Fin L'.length ↦
        (⟨L'[i.1], hmem_R i⟩ : {s : Γ // w s ≤ R})).map Subtype.val = L' :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    rw [hlist, hp]
  let gn : GroupNorm Γ :=
    { toFun := fun g ↦ (N g : ℝ)
      map_one' := by simp [hN_one]
      mul_le' := fun g h ↦ by exact_mod_cast hN_mul g h
      inv' := fun g ↦ by simp [hN_inv]
      eq_one_of_map_eq_zero' := fun g hg ↦ hN_eq_zero g (Nat.cast_eq_zero.mp hg) }
  let ng : NormedGroup Γ := gn.toNormedGroup
  let m : MetricSpace Γ := ng.toMetricSpace
  have hdisc : @DiscreteTopology Γ m.toUniformSpace.toTopologicalSpace := by
    let _ := ng
    refine DiscreteTopology.of_forall_le_norm' (r := 1) zero_lt_one fun g hg ↦ ?_
    change (1 : ℝ) ≤ (N g : ℝ)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hg (hN_eq_zero g h0)
  have htop : m.toUniformSpace.toTopologicalSpace = tΓ :=
    (@DiscreteTopology.eq_bot Γ m.toUniformSpace.toTopologicalSpace hdisc).trans
      (@DiscreteTopology.eq_bot Γ tΓ _).symm
  have hprop : @ProperSpace Γ m.toPseudoMetricSpace := by
    let _ := ng
    refine ProperSpace.of_isCompact_closedBall_of_le 0 fun x r hr ↦ ?_
    have hsub : Metric.closedBall x r ⊆ (x * ·) '' {g : Γ | N g ≤ ⌊r⌋₊} := by
      intro y hy
      refine ⟨x⁻¹ * y, ?_, mul_inv_cancel_left x y⟩
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm_inv_mul] at hy
      exact (Nat.le_floor_iff hr).mpr hy
    exact @Set.Finite.isCompact Γ m.toUniformSpace.toTopologicalSpace _
      (((hfin_N ⌊r⌋₊).image (x * ·)).subset hsub)
  have hiso : @IsIsometricSMul Γ Γ m.toPseudoMetricSpace.toPseudoEMetricSpace _ := by
    let _ := ng
    infer_instance
  exact ⟨m, htop, hprop, hiso⟩

/-- For any group $G$, `StrongNovikovConjecture G` depends only on the group structure
among all discrete topologies on $G$ (since every discrete topology equals $\bot$). -/
theorem strongNovikovConjecture_congr_discrete {G : Type u} [Group G] (t₁ t₂ : TopologicalSpace G)
    (hd₁ : @DiscreteTopology G t₁) (hd₂ : @DiscreteTopology G t₂)
    {g₁ : @IsTopologicalGroup G t₁ _} {lc₁ : @LocallyCompactSpace G t₁}
    {g₂ : @IsTopologicalGroup G t₂ _} {lc₂ : @LocallyCompactSpace G t₂} :
    @StrongNovikovConjecture G _ t₁ g₁ lc₁ ↔
      @StrongNovikovConjecture G _ t₂ g₂ lc₂ := by
  have ht : t₁ = t₂ :=
    (@DiscreteTopology.eq_bot G t₁ hd₁).trans (@DiscreteTopology.eq_bot G t₂ hd₂).symm
  subst ht
  have hg : g₁ = g₂ := Subsingleton.elim _ _
  have hlc : lc₁ = lc₂ := Subsingleton.elim _ _
  subst hg; subst hlc; rfl

/-- Every discrete proper metric space is countable (and therefore an uncountable discrete group
admits no proper metric). -/
theorem countable_of_properSpace_discreteTopology (X : Type u) [MetricSpace X]
    [DiscreteTopology X] [ProperSpace X] : Countable X := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have huniv : (Set.univ : Set X) = ⋃ n : ℕ, Metric.closedBall x₀ (n : ℝ) := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, true_iff]
      exact exists_nat_ge (dist x x₀)
    have hcnt : (Set.univ : Set X).Countable := by
      rw [huniv]
      exact Set.countable_iUnion fun n ↦
        ((isCompact_closedBall x₀ (n : ℝ)).finite_of_discrete).countable
    exact countable_univ_iff.mp hcnt
  · have : IsEmpty X := not_nonempty_iff.mp hX
    infer_instance

end ProperGroupMetric

/-! ## Section 2: Countability in Separable Targets and $\ell^1 \hookrightarrow \ell^2$ Transfer -/

section EllOneToEllTwoAndCountability

/-- Every uniformly locally finite coarse space admitting a coarse embedding into a separable
pseudometric space is countable. -/
theorem countable_of_isUniformlyLocallyFinite_of_isCoarseEmbedding {X : Type u} {Y : Type*}
    [cX : CoarseSpace X] [CoarseSpace.IsUniformlyLocallyFinite X]
    [PseudoMetricSpace Y] [SeparableSpace Y] {f : X → Y}
    (hf : @CoarseSpace.IsCoarseEmbedding X Y cX (CoarseSpace.ofPseudoMetricSpace Y) f) :
    Countable X := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense Y
  have hprop : @CoarseSpace.IsCoarselyProper X Y cX (CoarseSpace.ofPseudoMetricSpace Y) f :=
    @CoarseSpace.IsCoarseEmbedding.isCoarselyProper X Y cX (CoarseSpace.ofPseudoMetricSpace Y) f hf
  have huniv : (Set.univ : Set X) = ⋃ y ∈ D, f ⁻¹' Metric.closedBall y 1 := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, Metric.mem_closedBall, true_iff]
    obtain ⟨y, hyD, hy_dist⟩ := Metric.mem_closure_iff.mp (hD_dense (f x)) 1 zero_lt_one
    exact ⟨y, hyD, hy_dist.le⟩
  have hcnt : (Set.univ : Set X).Countable := by
    rw [huniv]
    refine hD_cnt.biUnion fun y _ ↦ ?_
    have hbdd_Y : @CoarseSpace.IsBounded Y (CoarseSpace.ofPseudoMetricSpace Y)
        (Metric.closedBall y 1) :=
      CoarseSpace.isBounded_ofPseudoMetricSpace_iff.mpr Metric.isBounded_closedBall
    exact ((hprop hbdd_Y).finite).countable
  exact countable_univ_iff.mp hcnt

/-- The real sequence space $\ell^1(\mathbb{N}, \mathbb{R})$ admits a $(1/2)$-snowflake embedding
directly into $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem exists_isSnowflakeEmbedding_ell1_ell2 :
    ∃ Φ : lp (fun _ : ℕ ↦ ℝ) 1 → lp (fun _ : ℕ ↦ ℝ) 2,
      PaperLib.Metric.IsSnowflakeEmbedding (1 / 2 : ℝ) Φ := by
  have hdim : Metric.assouadNagataDim ℝ < ⊤ := by simp [Metric.assouadNagataDim_real]
  obtain ⟨h₀, -, -, c, C, hc, hcC, hbd₀⟩ :=
    PaperLib.Metric.exists_isSnowflakeEmbedding_lp_two_of_assouadNagataDim_lt_top hdim
      (α := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  let h : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ h₀ t - h₀ 0
  have hh0 : h 0 = 0 := sub_self (h₀ 0)
  have hh_dist : ∀ s t : ℝ,
      c * dist s t ^ (1 / 2 : ℝ) ≤ ‖h s - h t‖ ∧ ‖h s - h t‖ ≤ C * dist s t ^ (1 / 2 : ℝ) := by
    intro s t
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact hbd₀ s t
  have h1pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hCpos : 0 < C := hc.trans_le hcC
  have hsq_bd : ∀ s t : ℝ,
      c ^ 2 * ‖s - t‖ ≤ ‖h s - h t‖ ^ 2 ∧ ‖h s - h t‖ ^ 2 ≤ C ^ 2 * ‖s - t‖ := by
    intro s t
    obtain ⟨hl, hu⟩ := hh_dist s t
    have hrpow_sq : (dist s t ^ (1 / 2 : ℝ)) ^ 2 = ‖s - t‖ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul dist_nonneg]
      norm_num [dist_eq_norm]
    refine ⟨?_, ?_⟩
    · calc c ^ 2 * ‖s - t‖ = (c * dist s t ^ (1 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hrpow_sq]
        _ ≤ ‖h s - h t‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hc.le (Real.rpow_nonneg dist_nonneg _)) hl 2
    · calc ‖h s - h t‖ ^ 2 ≤ (C * dist s t ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hu 2
        _ = C ^ 2 * ‖s - t‖ := by rw [mul_pow, hrpow_sq]
  have hinner : ∀ u v : lp (fun _ : ℕ ↦ ℝ) 1, ∀ n : ℕ,
      Summable (fun m : ℕ ↦ ‖(h (u n) - h (v n)) m‖ ^ 2) := fun u v n ↦ by
    simpa [ENNReal.toReal_ofNat] using (memℓp_gen_iff h2pos).mp (h (u n) - h (v n)).2
  have hinner_tsum : ∀ u v : lp (fun _ : ℕ ↦ ℝ) 1, ∀ n : ℕ,
      (∑' m : ℕ, ‖(h (u n) - h (v n)) m‖ ^ 2) = ‖h (u n) - h (v n)‖ ^ 2 := fun u v n ↦ by
    have hn := lp.norm_eq_tsum_rpow h2pos (h (u n) - h (v n))
    rw [ENNReal.toReal_ofNat] at hn
    have hnonneg : 0 ≤ ∑' m : ℕ, ‖(h (u n) - h (v n)) m‖ ^ (2 : ℝ) :=
      tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hsq : ‖h (u n) - h (v n)‖ ^ 2 = ∑' m : ℕ, ‖(h (u n) - h (v n)) m‖ ^ (2 : ℝ) := by
      rw [hn, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]; norm_num
    simpa [Real.rpow_two] using hsq.symm
  have hdiff_summable : ∀ u v : lp (fun _ : ℕ ↦ ℝ) 1,
      Summable (fun k : ℕ ↦ ‖h (u (Nat.unpair k).1) (Nat.unpair k).2 -
        h (v (Nat.unpair k).1) (Nat.unpair k).2‖ ^ 2) := by
    intro u v
    have hu_sum : Summable (fun n : ℕ ↦ ‖u n - v n‖) := by
      simpa [ENNReal.toReal_one] using (memℓp_gen_iff h1pos).mp (u - v).2
    have houter : Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖(h (u n) - h (v n)) m‖ ^ 2) :=
      (hu_sum.mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
        (fun n ↦ (hinner_tsum u v n).le.trans (hsq_bd (u n) (v n)).2)
    have hprod : Summable (fun p : ℕ × ℕ ↦ ‖(h (u p.1) - h (v p.1)) p.2‖ ^ 2) :=
      (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨hinner u v, houter⟩
    exact (Nat.pairEquiv.symm.summable_iff.mpr hprod).congr fun _ ↦ rfl
  let raw : lp (fun _ : ℕ ↦ ℝ) 1 → ℕ → ℝ :=
    fun u k ↦ h (u (Nat.unpair k).1) (Nat.unpair k).2
  have hmem : ∀ u : lp (fun _ : ℕ ↦ ℝ) 1, Memℓp (raw u) 2 := fun u ↦ by
    rw [memℓp_gen_iff h2pos]
    simpa [ENNReal.toReal_ofNat, raw, hh0] using hdiff_summable u 0
  let Φ : lp (fun _ : ℕ ↦ ℝ) 1 → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ ⟨raw u, hmem u⟩
  refine ⟨Φ, by norm_num, by norm_num, c, C, hc, hcC, fun u v ↦ ?_⟩
  have hnorm_u_v : ‖u - v‖ = ∑' n : ℕ, ‖u n - v n‖ := by
    simpa [ENNReal.toReal_one] using lp.norm_eq_tsum_rpow h1pos (u - v)
  have hsum_u_v : Summable (fun n : ℕ ↦ ‖u n - v n‖) := by
    simpa [ENNReal.toReal_one] using (memℓp_gen_iff h1pos).mp (u - v).2
  have hΦ_sq : ‖Φ u - Φ v‖ ^ 2 = ∑' n : ℕ, ‖h (u n) - h (v n)‖ ^ 2 := by
    have hn := lp.norm_eq_tsum_rpow h2pos (Φ u - Φ v)
    rw [ENNReal.toReal_ofNat] at hn
    have hnonneg : 0 ≤ ∑' k : ℕ, ‖(Φ u - Φ v) k‖ ^ (2 : ℝ) :=
      tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hsq : ‖Φ u - Φ v‖ ^ 2 = ∑' k : ℕ, ‖(Φ u - Φ v) k‖ ^ 2 := by
      rw [hn, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]; norm_num [Real.rpow_two]
    rw [hsq]
    have heq : (∑' k : ℕ, ‖(Φ u - Φ v) k‖ ^ 2) =
        ∑' p : ℕ × ℕ, ‖(h (u p.1) - h (v p.1)) p.2‖ ^ 2 :=
      Equiv.tsum_eq Nat.pairEquiv.symm (fun p : ℕ × ℕ ↦ ‖(h (u p.1) - h (v p.1)) p.2‖ ^ 2)
    have hprod_sum : Summable (fun p : ℕ × ℕ ↦ ‖(h (u p.1) - h (v p.1)) p.2‖ ^ 2) :=
      Nat.pairEquiv.symm.summable_iff.mp (hdiff_summable u v)
    rw [heq, hprod_sum.tsum_prod' (hinner u v)]
    exact tsum_congr (hinner_tsum u v)
  have hsum_mid : Summable (fun n : ℕ ↦ ‖h (u n) - h (v n)‖ ^ 2) :=
    (hsum_u_v.mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ (hsq_bd (u n) (v n)).2)
  have hlow_sq : c ^ 2 * dist u v ≤ dist (Φ u) (Φ v) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, hΦ_sq, hnorm_u_v, ← tsum_mul_left]
    exact (hsum_u_v.mul_left (c ^ 2)).tsum_le_tsum (fun n ↦ (hsq_bd (u n) (v n)).1) hsum_mid
  have hhigh_sq : dist (Φ u) (Φ v) ^ 2 ≤ C ^ 2 * dist u v := by
    rw [dist_eq_norm, dist_eq_norm, hΦ_sq, hnorm_u_v, ← tsum_mul_left]
    exact hsum_mid.tsum_le_tsum (fun n ↦ (hsq_bd (u n) (v n)).2) (hsum_u_v.mul_left (C ^ 2))
  rw [← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_⟩
  · calc c * √(dist u v) = √(c ^ 2 * dist u v) := by
          rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      _ ≤ √(dist (Φ u) (Φ v) ^ 2) := Real.sqrt_le_sqrt hlow_sq
      _ = dist (Φ u) (Φ v) := Real.sqrt_sq dist_nonneg
  · calc dist (Φ u) (Φ v) = √(dist (Φ u) (Φ v) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ √(C ^ 2 * dist u v) := Real.sqrt_le_sqrt hhigh_sq
      _ = C * √(dist u v) := by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hCpos.le]

private noncomputable def isometryEquiv_lp_congr {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p = q) : lp (fun _ : ℕ ↦ ℝ) p ≃ᵢ lp (fun _ : ℕ ↦ ℝ) q := by
  subst hpq
  exact IsometryEquiv.refl _

/-- Every coarse space admitting a coarse embedding into $\ell^1(\mathbb{N}, \mathbb{R})$ also
admits a coarse embedding into $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem exists_isCoarseEmbedding_ell2_of_ell1 {X : Type u} [cX : CoarseSpace X]
    (hf : ∃ f : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 1),
      @CoarseSpace.IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 1))
        cX (lpRealCoarseSpace 1 le_rfl) f) :
    ∃ g : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2),
      @CoarseSpace.IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2))
        cX (lpRealCoarseSpace 2 one_le_two) g := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨Φ, hΦ⟩ := exists_isSnowflakeEmbedding_ell1_ell2
  have : Fact (1 ≤ ENNReal.ofReal 1) := ⟨ENNReal.one_le_ofReal.mpr le_rfl⟩
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨ENNReal.one_le_ofReal.mpr one_le_two⟩
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let e₁ : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 1) ≃ᵢ lp (fun _ : ℕ ↦ ℝ) 1 :=
    isometryEquiv_lp_congr ENNReal.ofReal_one
  let e₂ : lp (fun _ : ℕ ↦ ℝ) 2 ≃ᵢ lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2) :=
    isometryEquiv_lp_congr (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2)
  have hΨ_snow : PaperLib.Metric.IsSnowflakeEmbedding (1 / 2 : ℝ) (e₂ ∘ Φ ∘ e₁) :=
    (hΦ.comp_isometry_right e₁.isometry).comp_isometry_left e₂.isometry
  exact ⟨(e₂ ∘ Φ ∘ e₁) ∘ f,
    @CoarseSpace.IsCoarseEmbedding.comp X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 1))
      (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2)) cX (lpRealCoarseSpace 1 le_rfl)
      (lpRealCoarseSpace 2 one_le_two) (e₂ ∘ Φ ∘ e₁) f hΨ_snow.isCoarseEmbedding hf⟩

end EllOneToEllTwoAndCountability

/-! ## Section 3: Base Cases and Hypothesis-Sharpness Witnesses (Standard Lean Axioms) -/

section StandardAxiomWitnesses

private lemma separableSpace_lp_nat_real (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ⊤) :
    SeparableSpace (lp (fun _ : ℕ ↦ ℝ) q) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le Fact.out
  let approx : (Σ N : ℕ, Fin N → ℚ) → lp (fun _ : ℕ ↦ ℝ) q :=
    fun p ↦ ∑ i : Fin p.1, lp.single (E := fun _ : ℕ ↦ ℝ) q i.1 (p.2 i : ℝ)
  refine ⟨⟨Set.range approx, Set.countable_range approx, fun f ↦ ?_⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) q i (f i))
      atTop (nhds f) := (lp.hasSum_single hq f).tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  have htail : dist (∑ i ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) q i (f i)) f < ε / 2 :=
    hN N le_rfl
  have hδ : 0 < ε / (2 * ((N : ℝ) + 1)) := by positivity
  have hrat : ∀ i : Fin N, ∃ r : ℚ, ‖(r : ℝ) - f i.1‖ ≤ ε / (2 * ((N : ℝ) + 1)) := fun i ↦ by
    obtain ⟨r, hrx, hrxδ⟩ := exists_rat_btwn (lt_add_of_pos_right (f i.1) hδ)
    refine ⟨r, ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  choose r hr using hrat
  refine ⟨approx ⟨N, r⟩, ⟨⟨N, r⟩, rfl⟩, ?_⟩
  have hsum_eq : (∑ i ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) q i (f i)) =
      ∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) q i.1 (f i.1) :=
    (Fin.sum_univ_eq_sum_range (fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) q i (f i)) N).symm
  have htail' :
      dist f (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) q i.1 (f i.1)) < ε / 2 := by
    rw [← hsum_eq, dist_comm]; exact htail
  have hstep :
      dist (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) q i.1 (f i.1)) (approx ⟨N, r⟩) < ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    dsimp only [approx]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin N, (lp.single (E := fun _ : ℕ ↦ ℝ) q i.1 (r i : ℝ) -
            lp.single (E := fun _ : ℕ ↦ ℝ) q i.1 (f i.1))‖
        ≤ ∑ i : Fin N, ‖lp.single (E := fun _ : ℕ ↦ ℝ) q i.1 (r i : ℝ) -
            lp.single (E := fun _ : ℕ ↦ ℝ) q i.1 (f i.1)‖ := norm_sum_le _ _
      _ = ∑ i : Fin N, ‖(r i : ℝ) - f i.1‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [← lp.single_sub, lp.norm_single hq_pos]
      _ ≤ ∑ _ : Fin N, (ε / (2 * ((N : ℝ) + 1))) := Finset.sum_le_sum fun i _ ↦ hr i
      _ = (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
      _ < ((N : ℝ) + 1) * (ε / (2 * ((N : ℝ) + 1))) := by nlinarith
      _ = ε / 2 := by
          have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hN1]
  calc dist f (approx ⟨N, r⟩)
      ≤ dist f (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) q i.1 (f i.1)) +
        dist (∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) q i.1 (f i.1)) (approx ⟨N, r⟩) :=
          dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add htail' hstep
    _ = ε := add_halves ε

/-- Nontrivial base witness (under standard Lean axioms) on `Multiplicative ℤ`: equipped with the
discrete topology, `Multiplicative ℤ` admits a proper left-invariant metric whose coarse structure
equals `groupCanonicalCoarseSpace (Multiplicative ℤ)` and admits a coarse embedding into
$\ell^p(\mathbb{N}, \mathbb{R})$ for every $p \ge 1$. -/
private theorem multiplicative_int_proper_metric_and_lp_coarseEmbedding (p : ℝ) (hp : 1 ≤ p) :
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
    let _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
    let _ : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
    (∃ m : MetricSpace (Multiplicative ℤ),
      m.toUniformSpace.toTopologicalSpace = ⊥ ∧
        @ProperSpace (Multiplicative ℤ) m.toPseudoMetricSpace ∧
        @IsIsometricSMul (Multiplicative ℤ) (Multiplicative ℤ)
          m.toPseudoMetricSpace.toPseudoEMetricSpace _) ∧
    (∃ f : Multiplicative ℤ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @CoarseSpace.IsCoarseEmbedding (Multiplicative ℤ)
        (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (groupCanonicalCoarseSpace (Multiplicative ℤ)) (lpRealCoarseSpace p hp) f) := by
  intro _ _ _
  refine ⟨exists_proper_leftInvariant_metricSpace_of_countable_discrete (Multiplicative ℤ), ?_⟩
  have hp_fact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp_pos : 0 < ENNReal.ofReal p := zero_lt_one.trans_le hp_fact.out
  let gZ (g : Multiplicative ℤ) : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ)
  let f : Multiplicative ℤ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
    fun g ↦ lp.single (ENNReal.ofReal p) 0 (gZ g)
  have hf_dist : ∀ g h : Multiplicative ℤ,
      @dist (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (@lp.normedAddCommGroup ℕ (fun _ ↦ ℝ) (ENNReal.ofReal p) (fun _ ↦ inferInstance)
          hp_fact).toPseudoMetricSpace.toDist (f g) (f h) = |gZ g - gZ h| := fun g h ↦ by
    let _ := @lp.normedAddCommGroup ℕ (fun _ ↦ ℝ) (ENNReal.ofReal p) (fun _ ↦ inferInstance)
      hp_fact
    rw [dist_eq_norm, ← lp.single_sub, lp.norm_single hp_pos, Real.norm_eq_abs]
  refine ⟨f, ⟨fun E hE ↦ ?_, fun F hF ↦ ?_⟩⟩
  · rw [isControlled_groupCanonicalCoarseSpace_iff] at hE
    rw [CoarseSpace.isControlled_ofPseudoMetricSpace_iff]
    obtain ⟨R, hR⟩ := (hE.image fun g : Multiplicative ℤ ↦ |gZ g|).bddAbove
    refine ⟨max R 0, le_max_right R 0, ?_⟩
    rintro _ ⟨⟨g, h⟩, hgh, rfl⟩
    change @dist _ _ (f g) (f h) ≤ max R 0
    rw [hf_dist, show gZ g - gZ h = -gZ (g⁻¹ * h) by
      dsimp only [gZ]; rw [toAdd_mul, toAdd_inv]; push_cast; ring, abs_neg]
    exact (hR ⟨g⁻¹ * h, ⟨(g, h), hgh, rfl⟩, rfl⟩).trans (le_max_left R 0)
  · rw [CoarseSpace.isControlled_ofPseudoMetricSpace_iff] at hF
    obtain ⟨R, _, hR⟩ := hF
    rw [isControlled_groupCanonicalCoarseSpace_iff]
    refine ((Set.finite_Icc (-⌈R⌉) ⌈R⌉).image Multiplicative.ofAdd).subset ?_
    rintro _ ⟨⟨g, h⟩, hgh, rfl⟩
    have hd : |gZ g - gZ h| ≤ R := by rw [← hf_dist]; exact hR (f g, f h) hgh
    have hk : |gZ (g⁻¹ * h)| ≤ (⌈R⌉ : ℝ) := by
      have heq : |gZ (g⁻¹ * h)| = |gZ g - gZ h| := by
        dsimp only [gZ]; rw [toAdd_mul, toAdd_inv]; push_cast; rw [← abs_neg]; ring_nf
      exact (heq.trans_le hd).trans (Int.le_ceil R)
    dsimp only [gZ] at hk
    rw [abs_le] at hk
    exact ⟨Multiplicative.toAdd (g⁻¹ * h), ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩, rfl⟩

/-- Hypothesis-sharpness witness (under standard Lean axioms) on `Multiplicative ℝ`: its canonical
group coarse structure is uniformly locally finite, yet because `Multiplicative ℝ` is uncountable
it admits (i) no proper discrete metric (showing `[Countable Γ]` is sharp in
`exists_proper_leftInvariant_metricSpace_of_countable_discrete` and
`kasparov_yu_strong_novikov_of_lp_coarse_embedding`) and (ii) no coarse embedding into
$\ell^p(\mathbb{N}, \mathbb{R})$ for any $p \ge 1$. -/
private theorem uncountable_group_no_proper_metric_and_no_lp_coarseEmbedding (p : ℝ) (hp : 1 ≤ p) :
    @CoarseSpace.IsUniformlyLocallyFinite (Multiplicative ℝ)
      (groupCanonicalCoarseSpace (Multiplicative ℝ)) ∧
    (¬ ∃ m : MetricSpace (Multiplicative ℝ),
      @DiscreteTopology (Multiplicative ℝ) m.toUniformSpace.toTopologicalSpace ∧
        @ProperSpace (Multiplicative ℝ) m.toPseudoMetricSpace) ∧
    (¬ ∃ f : Multiplicative ℝ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @CoarseSpace.IsCoarseEmbedding (Multiplicative ℝ)
        (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (groupCanonicalCoarseSpace (Multiplicative ℝ)) (lpRealCoarseSpace p hp) f) := by
  have hnot_real : ¬ Countable ℝ := not_countable_iff.mpr inferInstance
  have hnot_cnt : ¬ Countable (Multiplicative ℝ) := fun hcnt ↦
    hnot_real (Countable.of_equiv (Multiplicative ℝ) Multiplicative.toAdd)
  refine ⟨isUniformlyLocallyFinite_groupCanonicalCoarseSpace (Multiplicative ℝ), ?_, ?_⟩
  · rintro ⟨m, hdisc, hprop⟩
    exact hnot_cnt (@countable_of_properSpace_discreteTopology (Multiplicative ℝ) m hdisc hprop)
  · rintro ⟨f, hf⟩
    have hp_fact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    let mLp : NormedAddCommGroup (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
      @lp.normedAddCommGroup ℕ (fun _ ↦ ℝ) (ENNReal.ofReal p) (fun _ ↦ inferInstance) hp_fact
    have hsep : @SeparableSpace (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        mLp.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
      @separableSpace_lp_nat_real (ENNReal.ofReal p) hp_fact ENNReal.ofReal_ne_top
    exact hnot_cnt (@countable_of_isUniformlyLocallyFinite_of_isCoarseEmbedding
      (Multiplicative ℝ) (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      (groupCanonicalCoarseSpace (Multiplicative ℝ))
      (isUniformlyLocallyFinite_groupCanonicalCoarseSpace (Multiplicative ℝ))
      mLp.toPseudoMetricSpace hsep f hf)

/-- Hypothesis-sharpness witness (under standard Lean axioms) for bounded geometry (`hBG`) in
`CoarseBaumConnesOfLpCoarseEmbedding`: equipping $\mathbb{R}$ with the bounded discrete $0$--$1$
metric yields a discrete `MetricSpace` that coarsely embeds into $\ell^p(\mathbb{N}, \mathbb{R})$
via the constant zero map, yet fails `CoarseSpace.IsUniformlyLocallyFinite`. -/
private theorem bounded_discrete_real_not_isUniformlyLocallyFinite (p : ℝ) (hp : 1 ≤ p) :
    ∃ m : MetricSpace ℝ,
      @DiscreteTopology ℝ m.toUniformSpace.toTopologicalSpace ∧
      (∃ f : ℝ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
        @CoarseSpace.IsCoarseEmbedding ℝ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
          (@CoarseSpace.ofPseudoMetricSpace ℝ m.toPseudoMetricSpace)
          (lpRealCoarseSpace p hp) f) ∧
      ¬ @CoarseSpace.IsUniformlyLocallyFinite ℝ
          (@CoarseSpace.ofPseudoMetricSpace ℝ m.toPseudoMetricSpace) := by
  classical
  let m : MetricSpace ℝ :=
    { dist := fun x y ↦ if x = y then 0 else 1
      dist_self := fun x ↦ by simp
      dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]
      dist_triangle := fun x y z ↦ by
        by_cases hxz : x = z
        · subst hxz; simp only [↓reduceIte]
          exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
        · simp only [hxz, ↓reduceIte]
          by_cases hxy : x = y
          · subst hxy; simp [hxz]
          · simp only [hxy, ↓reduceIte]
            have h01 : (0 : ℝ) ≤ if y = z then 0 else 1 := by split_ifs <;> norm_num
            linarith
      eq_of_dist_eq_zero := fun {x y} h ↦ by by_contra hne; simp [hne] at h }
  have hdisc : @DiscreteTopology ℝ m.toUniformSpace.toTopologicalSpace := by
    rw [@discreteTopology_iff_isOpen_singleton ℝ m.toUniformSpace.toTopologicalSpace]
    intro x
    rw [@Metric.isOpen_iff ℝ m.toPseudoMetricSpace]
    intro y hy
    rw [Set.mem_singleton_iff] at hy; subst hy
    refine ⟨1 / 2, by norm_num, fun z hz ↦ ?_⟩
    rw [@Metric.mem_ball ℝ m.toPseudoMetricSpace] at hz
    change (if z = y then (0 : ℝ) else 1) < 1 / 2 at hz
    by_cases hzy : z = y
    · exact Set.mem_singleton_iff.mpr hzy
    · simp [hzy] at hz; norm_num at hz
  have hp_fact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hce : @CoarseSpace.IsCoarseEmbedding ℝ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      (@CoarseSpace.ofPseudoMetricSpace ℝ m.toPseudoMetricSpace)
      (lpRealCoarseSpace p hp) (fun _ ↦ 0) := by
    refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · rw [@CoarseSpace.isControlled_ofPseudoMetricSpace_iff]
      refine ⟨0, le_rfl, ?_⟩
      rintro _ ⟨_, -, rfl⟩
      let _ := hp_fact
      simp
    · rw [@CoarseSpace.isControlled_ofPseudoMetricSpace_iff ℝ m.toPseudoMetricSpace]
      refine ⟨1, zero_le_one, fun q _ ↦ ?_⟩
      change (if q.1 = q.2 then (0 : ℝ) else 1) ≤ 1
      split_ifs <;> norm_num
  refine ⟨m, hdisc, ⟨fun _ ↦ 0, hce⟩, fun hulf ↦ ?_⟩
  let mLp : NormedAddCommGroup (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
    @lp.normedAddCommGroup ℕ (fun _ ↦ ℝ) (ENNReal.ofReal p) (fun _ ↦ inferInstance) hp_fact
  have hsep : @SeparableSpace (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      mLp.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    @separableSpace_lp_nat_real (ENNReal.ofReal p) hp_fact ENNReal.ofReal_ne_top
  exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ))
    (@countable_of_isUniformlyLocallyFinite_of_isCoarseEmbedding
      ℝ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      (@CoarseSpace.ofPseudoMetricSpace ℝ m.toPseudoMetricSpace) hulf mLp.toPseudoMetricSpace hsep
      (fun _ ↦ 0) hce)

end StandardAxiomWitnesses

/-! ## Section 4: Kasparov--Yu $\ell^p$-Coarse-Embedding Strong Novikov Pillar -/

section Megatheorems

/-- **Kasparov--Yu $\ell^p$-Coarse-Embedding Strong Novikov Theorem** (Kasparov & Yu 2012,
*Geom. Topol.* **16**(3), Theorem 1.1, pp. 1859--1880, `doi:10.2140/gt.2012.16.1859`; Yu 2000,
*Invent. Math.* **139**(1), Corollary 1.2 for $p = 2$, `doi:10.1007/s002229900032`): every
countable discrete group $\Gamma$ equipped with a proper left-invariant metric admitting a coarse
embedding into $\ell^p(\mathbb{N}, \mathbb{R})$ ($1 < p < \infty$) satisfies
`StrongNovikovConjecture Γ`. -/
megatheorem kasparov_yu_strong_novikov_of_lp_coarse_embedding (Γ : Type u) [Group Γ]
    [MetricSpace Γ] [DiscreteTopology Γ] [Countable Γ] [ProperSpace Γ] [IsIsometricSMul Γ Γ]
    (p : ℝ) (hp : 1 < p)
    (hf : ∃ f : Γ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @CoarseSpace.IsCoarseEmbedding Γ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (CoarseSpace.ofPseudoMetricSpace Γ) (lpRealCoarseSpace p hp.le) f) :
    StrongNovikovConjecture Γ

end Megatheorems

/-! ## Section 5: Strong Novikov Corollaries Across $1 \le p < \infty$ -/

section MegatheoremCorollaries

/-- Discharge of `StrongNovikovOfLpCoarseEmbedding` across $1 \le p < \infty$, combining
`kasparov_yu_strong_novikov_of_lp_coarse_embedding` for $1 < p$ with the $(1/2)$-snowflake transfer
$\ell^1 \hookrightarrow \ell^2$ at $p = 1$ (under standard Lean axioms). -/
@[megatheorem_corollary]
theorem strongNovikovOfLpCoarseEmbedding_holds : StrongNovikovOfLpCoarseEmbedding.{u} := by
  intro Γ _ _ _ _ _ _ p hp hf
  rcases lt_or_eq_of_le hp with hlt | rfl
  · exact kasparov_yu_strong_novikov_of_lp_coarse_embedding Γ p hlt hf
  · exact kasparov_yu_strong_novikov_of_lp_coarse_embedding Γ 2 one_lt_two
      (@exists_isCoarseEmbedding_ell2_of_ell1 Γ (CoarseSpace.ofPseudoMetricSpace Γ) hf)

/-- Strong Novikov Conjecture for any countable discrete group equipped with a proper
left-invariant metric admitting a coarse embedding into $\ell^p(\mathbb{N}, \mathbb{R})$ for some
$1 \le p < \infty$, via `kasparov_yu_strong_novikov_of_lp_coarse_embedding` and
$\ell^1 \hookrightarrow \ell^2$ transfer. -/
@[megatheorem_corollary]
theorem strongNovikovConjecture_of_lp_coarseEmbedding {Γ : Type u} [Group Γ]
    [MetricSpace Γ] [DiscreteTopology Γ] [Countable Γ] [ProperSpace Γ] [IsIsometricSMul Γ Γ]
    {p : ℝ} (hp : 1 ≤ p)
    (hf : ∃ f : Γ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @CoarseSpace.IsCoarseEmbedding Γ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (CoarseSpace.ofPseudoMetricSpace Γ) (lpRealCoarseSpace p hp) f) :
    StrongNovikovConjecture Γ :=
  strongNovikovOfLpCoarseEmbedding_holds Γ p hp hf

/-- Metric-free Strong Novikov Conjecture for any countable discrete group $\Gamma$ admitting a
coarse embedding into $\ell^p(\mathbb{N}, \mathbb{R})$ ($1 \le p < \infty$) with respect to its
canonical group coarse structure `groupCanonicalCoarseSpace Γ`, via
`kasparov_yu_strong_novikov_of_lp_coarse_embedding`. -/
@[megatheorem_corollary]
theorem strongNovikovConjecture_of_countable_group_lp_coarseEmbedding {Γ : Type u} [Group Γ]
    [tΓ : TopologicalSpace Γ] [DiscreteTopology Γ] [Countable Γ]
    {p : ℝ} (hp : 1 ≤ p)
    (hf : ∃ f : Γ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @CoarseSpace.IsCoarseEmbedding Γ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (groupCanonicalCoarseSpace Γ) (lpRealCoarseSpace p hp) f) :
    StrongNovikovConjecture Γ := by
  obtain ⟨m, htop, hprop, hiso⟩ :=
    exists_proper_leftInvariant_metricSpace_of_countable_discrete Γ
  have hdisc_m : @DiscreteTopology Γ m.toUniformSpace.toTopologicalSpace := by
    rw [htop]; infer_instance
  have hce_m : ∃ f : Γ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @CoarseSpace.IsCoarseEmbedding Γ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (@CoarseSpace.ofPseudoMetricSpace Γ m.toPseudoMetricSpace)
        (lpRealCoarseSpace p hp) f := by
    rwa [@ofPseudoMetricSpace_eq_groupCanonicalCoarseSpace Γ _ m hdisc_m hprop hiso]
  have hSN_m :=
    @strongNovikovConjecture_of_lp_coarseEmbedding Γ _ m hdisc_m _ hprop hiso p hp hce_m
  exact (@strongNovikovConjecture_congr_discrete Γ _ m.toUniformSpace.toTopologicalSpace tΓ
    hdisc_m inferInstance).mp hSN_m

end MegatheoremCorollaries

/-! ## Section 6: Conditional $\ell^p$-Coarse Baum--Connes Reductions (Standard Axioms) -/

section LpCoarseBaumConnes

/-- Conditional reduction (under standard Lean axioms) of `CoarseBaumConnesOfLpCoarseEmbedding`
across $1 \le p < \infty$ to the strict-exponent ($1 < p < \infty$) case via the
$(1/2)$-snowflake transfer $\ell^1 \hookrightarrow \ell^2$ at $p = 1$. -/
theorem coarseBaumConnesOfLpCoarseEmbedding_of_strict
    (hCBC : ∀ (X : Type u) [MetricSpace X] [DiscreteTopology X],
      @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X) →
      ∀ (p : ℝ) (hp : 1 < p),
        (∃ f : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
          @CoarseSpace.IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
            (CoarseSpace.ofPseudoMetricSpace X) (lpRealCoarseSpace p hp.le) f) →
        CoarseBaumConnesConjecture X) :
    CoarseBaumConnesOfLpCoarseEmbedding.{u} := by
  intro X _ _ hBG p hp hf
  rcases lt_or_eq_of_le hp with hlt | rfl
  · exact hCBC X hBG p hlt hf
  · exact hCBC X hBG 2 one_lt_two
      (@exists_isCoarseEmbedding_ell2_of_ell1 X (CoarseSpace.ofPseudoMetricSpace X) hf)

/-- Coarse Baum--Connes Conjecture for any discrete bounded-geometry metric space admitting a
coarse embedding into $\ell^p(\mathbb{N}, \mathbb{R})$ for some $1 \le p < \infty$, conditional on
the strict-exponent ($1 < p < \infty$) hypothesis binder (with $p = 1$ reduced to $p = 2$). -/
theorem coarseBaumConnesConjecture_of_lp_coarseEmbedding
    (hCBC : ∀ (X : Type u) [MetricSpace X] [DiscreteTopology X],
      @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X) →
      ∀ (p : ℝ) (hp : 1 < p),
        (∃ f : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
          @CoarseSpace.IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
            (CoarseSpace.ofPseudoMetricSpace X) (lpRealCoarseSpace p hp.le) f) →
        CoarseBaumConnesConjecture X)
    {X : Type u} [MetricSpace X] [DiscreteTopology X]
    (hBG : @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X))
    {p : ℝ} (hp : 1 ≤ p)
    (hf : ∃ f : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @CoarseSpace.IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (CoarseSpace.ofPseudoMetricSpace X) (lpRealCoarseSpace p hp) f) :
    CoarseBaumConnesConjecture X :=
  (coarseBaumConnesOfLpCoarseEmbedding_of_strict hCBC) X hBG p hp hf

/-- Coarse Baum--Connes Conjecture for any discrete group equipped with a proper left-invariant
metric admitting a coarse embedding into $\ell^p(\mathbb{N}, \mathbb{R})$ for some
$1 \le p < \infty$, conditional on the strict-exponent ($1 < p < \infty$) hypothesis binder. -/
theorem coarseBaumConnesConjecture_group_of_lp_coarseEmbedding
    (hCBC : ∀ (X : Type u) [MetricSpace X] [DiscreteTopology X],
      @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X) →
      ∀ (p : ℝ) (hp : 1 < p),
        (∃ f : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
          @CoarseSpace.IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
            (CoarseSpace.ofPseudoMetricSpace X) (lpRealCoarseSpace p hp.le) f) →
        CoarseBaumConnesConjecture X)
    {Γ : Type u} [Group Γ]
    [MetricSpace Γ] [DiscreteTopology Γ] [ProperSpace Γ] [IsIsometricSMul Γ Γ]
    {p : ℝ} (hp : 1 ≤ p)
    (hf : ∃ f : Γ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @CoarseSpace.IsCoarseEmbedding Γ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (CoarseSpace.ofPseudoMetricSpace Γ) (lpRealCoarseSpace p hp) f) :
    CoarseBaumConnesConjecture Γ :=
  coarseBaumConnesConjecture_of_lp_coarseEmbedding hCBC
    (isUniformlyLocallyFinite_of_properSpace_isIsometricSMul Γ) hp hf

/-- Coarse Novikov Conjecture for any discrete bounded-geometry metric space admitting a coarse
embedding into $\ell^p(\mathbb{N}, \mathbb{R})$ for some $1 \le p < \infty$, conditional on
the strict-exponent ($1 < p < \infty$) hypothesis binder. -/
theorem coarseNovikovConjecture_of_boundedGeometry_lp_coarseEmbedding
    (hCBC : ∀ (X : Type u) [MetricSpace X] [DiscreteTopology X],
      @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X) →
      ∀ (p : ℝ) (hp : 1 < p),
        (∃ f : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
          @CoarseSpace.IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
            (CoarseSpace.ofPseudoMetricSpace X) (lpRealCoarseSpace p hp.le) f) →
        CoarseBaumConnesConjecture X)
    {X : Type u} [MetricSpace X] [DiscreteTopology X]
    (hBG : @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X))
    {p : ℝ} (hp : 1 ≤ p)
    (hf : ∃ f : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @CoarseSpace.IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (CoarseSpace.ofPseudoMetricSpace X) (lpRealCoarseSpace p hp) f) :
    CoarseNovikovConjecture X :=
  coarseNovikovConjecture_of_coarseBaumConnesConjecture
    (coarseBaumConnesConjecture_of_lp_coarseEmbedding hCBC hBG hp hf)

end LpCoarseBaumConnes

end PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LpCoarseAssembly
