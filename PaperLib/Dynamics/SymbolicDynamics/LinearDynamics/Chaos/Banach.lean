/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.LinearDynamics.Chaos.Distributional
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import PaperLib.Dynamics.LinearDynamics.UpperDensity.Extraction
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Bernardes--Bonilla--Müller--Peris Distributional Chaos Equivalence on Banach Spaces

This module establishes the cyclic-span upper natural density preservation lemma, the
Bernardes--Bonilla--Müller--Peris four-way equivalence between uniform distributional chaos,
existence of a single distributionally chaotic pair, existence of a distributionally irregular
vector, and existence of an uncountable subspace of distributionally irregular vectors on Banach
spaces over `[RCLike 𝕜]`, together with concrete positive and negative Banach-space realizations on
$\ell^\infty(\mathbb{N}, \mathbb{R})$ (`ℕ →ᵇ ℝ`) and $\mathbb{R}$.

## Main results

- `PaperLib.Dynamics.upperNaturalDensity_clm_span_lt_eq_one`: preservation of unit upper natural
  density for arbitrarily small orbit norms across the cyclic algebraic span.
- `PaperLib.Dynamics.IsDistributionallyChaoticPairWith.exists_isDistributionallyIrregularVector`,
  `PaperLib.Dynamics.IsDistributionallyChaotic.exists_isDistributionallyIrregularVector`,
  `PaperLib.Dynamics.isDistributionallyChaotic_iff_exists_isDistributionallyIrregularVector`,
  `PaperLib.Dynamics.isDistributionallyChaotic_tfae`: Bernardes--Bonilla--Müller--Peris
  Banach-space equivalence via Baire category and affine pigeonhole perturbation.
- `PaperLib.Dynamics.bcfWeightedLeftShift`, `PaperLib.Dynamics.bcfIrregularVec`,
  `PaperLib.Dynamics.isDistributionallyIrregularVector_bcfIrregularVec`,
  `PaperLib.Dynamics.isDistributionallyChaotic_bcfWeightedLeftShift`: explicit weighted left shift
  on $\ell^\infty(\mathbb{N}, \mathbb{R})$ (`ℕ →ᵇ ℝ`) with an explicit distributionally irregular
  vector, certifying uniform distributional chaos.
- `PaperLib.Dynamics.exists_banach_isDistributionallyIrregularVector_and_chaotic`,
  `PaperLib.Dynamics.exists_isDistributionallyIrregularVector`,
  `PaperLib.Dynamics.exists_not_isDistributionallyIrregularVector`,
  `PaperLib.Dynamics.exists_isDistributionallyChaoticPairWith`,
  `PaperLib.Dynamics.exists_not_isDistributionallyChaoticPairWith`,
  `PaperLib.Dynamics.exists_isDistributionallyChaotic`,
  `PaperLib.Dynamics.exists_not_isDistributionallyChaotic`: positive and negative `[Nontrivial]`
  Banach-space realizations on $\ell^\infty(\mathbb{N}, \mathbb{R})$ and $\mathbb{R}$.

## References

- N. C. Bernardes Jr., A. Bonilla, V. Müller, and A. Peris, *Distributional chaos for linear
  operators*, J. Funct. Anal. (2013).
- K.-G. Grosse-Erdmann and A. Peris Manguillot, *Linear Chaos*, Universitext, Springer, 2011.
- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, New York, 1991, Ch. 5,
  ISBN 0-07-054236-8, Zbl 0867.46001.
- J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Graduate Texts in Mathematics **96**,
  Springer-Verlag, New York, 1990, Ch. III, ISBN 0-387-97245-5.

## Tags

linear dynamics, distributional chaos, distributionally irregular vector, Baire category,
Banach space
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics

section PrefixCardBaireHelpers
private lemma tendsto_prefixCard_univ_div {seq : ℕ → ℕ} (hpos : ∀ k : ℕ, 0 < seq k) :
    Filter.Tendsto
      (fun k ↦ Nat.cast (R := ℝ) (prefixCard Set.univ (seq k)) / Nat.cast (R := ℝ) (seq k))
      Filter.atTop (nhds 1) :=
  tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ by
    have hk : (0 : ℝ) < Nat.cast (R := ℝ) (seq k) := Nat.cast_pos.mpr (hpos k)
    simp [prefixCard_univ, div_self hk.ne'])

private lemma isOpen_setOf_exists_prefixCard_gt {Y : Type*} [TopologicalSpace Y]
    {P : Y → ℕ → Prop} (hP : ∀ n : ℕ, IsOpen {y : Y | P y n}) (k : ℕ) :
    IsOpen {y : Y | ∃ N : ℕ, k < N ∧
      1 - 1 / ((k : ℝ) + 1) < (prefixCard {n : ℕ | P y n} N : ℝ) / (N : ℝ)} := by
  classical
  have heq : {y : Y | ∃ N : ℕ, k < N ∧
      1 - 1 / ((k : ℝ) + 1) < (prefixCard {n : ℕ | P y n} N : ℝ) / (N : ℝ)} =
      ⋃ (N : ℕ) (_ : k < N),
        {y : Y | 1 - 1 / ((k : ℝ) + 1) < (prefixCard {n : ℕ | P y n} N : ℝ) / (N : ℝ)} := by
    ext y; simp
  rw [heq]
  refine isOpen_iUnion fun N ↦ isOpen_iUnion fun _ ↦ isOpen_iff_mem_nhds.mpr fun y₀ hy₀ ↦ ?_
  let F : Finset ℕ := (Finset.range N).filter fun n ↦ P y₀ n
  let U : Set Y := ⋂ n ∈ F, {y : Y | P y n}
  have hU : U ∈ nhds y₀ := (isOpen_biInter_finset fun n _ ↦ hP n).mem_nhds
    (Set.mem_iInter₂.mpr fun n hn ↦ (Finset.mem_filter.mp hn).2)
  refine Filter.mem_of_superset hU fun y hy ↦ ?_
  have hcard : prefixCard {n : ℕ | P y₀ n} N ≤ prefixCard {n : ℕ | P y n} N := by
    rw [prefixCard_eq_card_filter, prefixCard_eq_card_filter]
    exact Finset.card_le_card fun n hn ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, Set.mem_iInter₂.mp hy n hn⟩
  exact lt_of_lt_of_le hy₀
    (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hcard) (Nat.cast_nonneg (α := ℝ) N))

private lemma exists_prefixCard_gt_of_upperNaturalDensity_eq_one {S : Set ℕ}
    (hS : upperNaturalDensity S = 1) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, k < N ∧ 1 - δ < (prefixCard S N : ℝ) / (N : ℝ) := by
  obtain ⟨seq, hmono, _, hlim⟩ := exists_strictMono_pos_tendsto_upperNaturalDensity S
  rw [hS] at hlim
  obtain ⟨j, hj1, hj2⟩ := ((hlim.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))).and
    (hmono.tendsto_atTop.eventually (Filter.eventually_gt_atTop k))).exists
  exact ⟨seq j, hj2, hj1⟩

private lemma upperNaturalDensity_eq_one_of_forall_exists_prefixCard_gt
    {E : ℕ → Set ℕ} {S : Set ℕ} {k₀ : ℕ} (hsub : ∀ k ≥ k₀, E k ⊆ S)
    (hex : ∀ k ≥ k₀, ∃ N : ℕ, k < N ∧
      1 - 1 / ((k : ℝ) + 1) < (prefixCard (E k) N : ℝ) / (N : ℝ)) :
    upperNaturalDensity S = 1 := by
  refine le_antisymm (upperNaturalDensity_le_one S) ?_
  -- Step 1: Select witnesses `N > prev` with prefix ratio at least `1 - 1 / (j + 1)` on `S`.
  have hstep : ∀ j prev : ℕ, ∃ N : ℕ, prev < N ∧ 0 < N ∧
      1 - 1 / ((j : ℝ) + 1) ≤ (prefixCard S N : ℝ) / (N : ℝ) := fun j prev ↦ by
    let m : ℕ := max (j + k₀) prev
    obtain ⟨N, hNm, hgt⟩ := hex m (le_trans (Nat.le_add_left k₀ j) (le_max_left _ _))
    have hprev : prev < N := lt_of_le_of_lt (le_max_right _ _) hNm
    have hjm : (j : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (le_trans (Nat.le_add_right j k₀) (le_max_left _ _)) 1
    have hdiv_le := one_div_le_one_div_of_le (by positivity) hjm
    have hS_ge : (prefixCard (E m) N : ℝ) / (N : ℝ) ≤ (prefixCard S N : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (prefixCard_mono
          (hsub m (le_trans (Nat.le_add_left k₀ j) (le_max_left _ _))) N))
        (Nat.cast_nonneg N)
    exact ⟨N, hprev, Nat.zero_lt_of_lt hprev, by linarith⟩
  -- Step 2: Chain into a strictly increasing sequence and pass to the upper-density limit.
  let seq : ℕ → ℕ := fun j ↦
    Nat.rec (Classical.choose (hstep 0 0)) (fun i prev ↦ Classical.choose (hstep (i + 1) prev)) j
  have hseq_zero := Classical.choose_spec (hstep 0 0)
  have hseq_succ : ∀ i : ℕ, seq i < seq (i + 1) ∧ 0 < seq (i + 1) ∧
      1 - 1 / (((i + 1 : ℕ) : ℝ) + 1) ≤
        Nat.cast (R := ℝ) (prefixCard S (seq (i + 1))) / Nat.cast (R := ℝ) (seq (i + 1)) :=
    fun i ↦ Classical.choose_spec (hstep (i + 1) (seq i))
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun i ↦ (hseq_succ i).1
  have hpos : ∀ j : ℕ, 0 < seq j
    | 0 => hseq_zero.2.1
    | i + 1 => (hseq_succ i).2.1
  have hle : ∀ᶠ j in Filter.atTop,
      1 * (Nat.cast (R := ℝ) (prefixCard Set.univ (seq j)) / Nat.cast (R := ℝ) (seq j)) -
        1 / ((j : ℝ) + 1) ≤
        Nat.cast (R := ℝ) (prefixCard S (seq j)) / Nat.cast (R := ℝ) (seq j) :=
    Filter.Eventually.of_forall fun j ↦ by
      have hj : (0 : ℝ) < Nat.cast (R := ℝ) (seq j) := Nat.cast_pos.mpr (hpos j)
      rw [prefixCard_univ, div_self hj.ne', one_mul]
      cases j with
      | zero => exact hseq_zero.2.2
      | succ i => exact (hseq_succ i).2.2
  have hres := le_upperNaturalDensity_of_tendsto_subseq_eventually hmono.tendsto_atTop
    (tendsto_prefixCard_univ_div hpos) tendsto_one_div_add_atTop_nhds_zero_nat hle
  linarith

end PrefixCardBaireHelpers

section CyclicSpanDensity
variable {𝕜 X : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If the forward orbit of $z \in X$ satisfies
$\overline{d}(\{n \in \mathbb{N} \mid \|T^n z\| < \tau\}) = 1$ for every $\tau > 0$, then every
vector $w$ in the cyclic algebraic span $\mathrm{span}_{\mathbb{K}}\{T^p z \mid p \in \mathbb{N}\}$
also satisfies $\overline{d}(\{n \in \mathbb{N} \mid \|T^n w\| < \tau\}) = 1$ for every
$\tau > 0$. -/
theorem upperNaturalDensity_clm_span_lt_eq_one {T : X →L[𝕜] X} {z : X}
    (hz : ∀ τ > 0, upperNaturalDensity {n : ℕ | ‖(T ^ n) z‖ < τ} = 1)
    {w : X} (hw : w ∈ Submodule.span 𝕜 (Set.range fun p : ℕ ↦ (T ^ p) z))
    {τ : ℝ} (hτ : 0 < τ) :
    upperNaturalDensity {n : ℕ | ‖(T ^ n) w‖ < τ} = 1 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  let C : ℝ := (∑ p ∈ c.support, ‖c p‖) + 1
  have hsum_nonneg : 0 ≤ ∑ p ∈ c.support, ‖c p‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC_pos : 0 < C := by linarith
  have hδ : 0 < τ / C := div_pos hτ hC_pos
  have hB_dens := upperNaturalDensity_biInter_preimage_add_eq_one (hz (τ / C) hδ) c.support
  refine le_antisymm (upperNaturalDensity_le_one _) ?_
  rw [← hB_dens]
  refine upperNaturalDensity_mono fun n hn ↦ ?_
  have hmap : (T ^ n) (c.sum fun p a ↦ a • (T ^ p) z) =
      ∑ p ∈ c.support, c p • (T ^ (n + p)) z := by
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, ← mul_apply_eq_comp, ← pow_add]
  rw [Set.mem_ofPred_eq, hmap]
  calc ‖∑ p ∈ c.support, c p • (T ^ (n + p)) z‖
      ≤ ∑ p ∈ c.support, ‖c p • (T ^ (n + p)) z‖ := norm_sum_le _ _
    _ = ∑ p ∈ c.support, ‖c p‖ * ‖(T ^ (n + p)) z‖ :=
        Finset.sum_congr rfl fun _ _ ↦ norm_smul _ _
    _ ≤ ∑ p ∈ c.support, ‖c p‖ * (τ / C) :=
        Finset.sum_le_sum fun p hp ↦
          mul_le_mul_of_nonneg_left (Set.mem_iInter₂.mp hn p hp).le (norm_nonneg _)
    _ = (∑ p ∈ c.support, ‖c p‖) * (τ / C) := (Finset.sum_mul _ _ _).symm
    _ < C * (τ / C) := mul_lt_mul_of_pos_right (by dsimp [C]; linarith) hδ
    _ = τ := mul_div_cancel₀ τ hC_pos.ne'

end CyclicSpanDensity

section PerturbationPigeonhole
variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_affine_step_prefixCard_gt (T : X →L[𝕜] X) (y₀ u : X) {k N : ℕ}
    (hkN : k < N) {R : ℝ} (hR : 2 * ((2 * (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) < R)
    (hN_gt : 1 - 1 / (2 * ((k : ℝ) + 1)) <
      (prefixCard {n : ℕ | R < ‖(T ^ n) u‖} N : ℝ) / (N : ℝ)) :
    ∃ j₀ ≤ 2 * (k + 1),
      1 - 1 / ((k : ℝ) + 1) <
        (prefixCard {n : ℕ |
          (k : ℝ) + 1 < ‖(T ^ n) (y₀ + (((j₀ : ℝ) / ((2 * (k + 1) : ℕ) : ℝ) : ℝ) : 𝕜) • u)‖}
            N : ℝ) / (N : ℝ) := by
  classical
  let L : ℕ := 2 * (k + 1)
  have hL_pos : (0 : ℝ) < L := by positivity
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkN)
  let y : ℕ → X := fun j ↦ y₀ + (((j : ℝ) / (L : ℝ) : ℝ) : 𝕜) • u
  let AF : Finset ℕ := (Finset.range N).filter fun n ↦ R < ‖(T ^ n) u‖
  let Bad : ℕ → Finset ℕ := fun j ↦ AF.filter fun n ↦ ‖(T ^ n) (y j)‖ ≤ (k : ℝ) + 1
  -- Step 1: Show the bad prefix subsets `Bad j` (`0 ≤ j ≤ L`) are pairwise disjoint.
  have hdisj : (Finset.range (L + 1) : Set ℕ).PairwiseDisjoint Bad := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun n hni hnj ↦ by
      have hnAF : R < ‖(T ^ n) u‖ := (Finset.mem_filter.mp (Finset.mem_filter.mp hni).1).2
      have hbi : ‖(T ^ n) (y i)‖ ≤ (k : ℝ) + 1 := (Finset.mem_filter.mp hni).2
      have hbj : ‖(T ^ n) (y j)‖ ≤ (k : ℝ) + 1 := (Finset.mem_filter.mp hnj).2
      have hdiff : (T ^ n) (y i) - (T ^ n) (y j) =
          ((((i : ℝ) - (j : ℝ)) / (L : ℝ) : ℝ) : 𝕜) • (T ^ n) u := by
        rw [← map_sub]
        have hsub_y : y i - y j = ((((i : ℝ) - (j : ℝ)) / (L : ℝ) : ℝ) : 𝕜) • u := by
          dsimp [y]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
        rw [hsub_y, map_smul]
      have hnorm_diff : (|(i : ℝ) - (j : ℝ)| / (L : ℝ)) * ‖(T ^ n) u‖ ≤ 2 * ((k : ℝ) + 1) := by
        have htri := le_trans (norm_sub_le ((T ^ n) (y i)) ((T ^ n) (y j)))
          (by linarith : ‖(T ^ n) (y i)‖ + ‖(T ^ n) (y j)‖ ≤ 2 * ((k : ℝ) + 1))
        rwa [hdiff, norm_smul, RCLike.norm_ofReal, abs_div, abs_of_pos hL_pos] at htri
      have habs_ge_one : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hij_real : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have hji_real : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have h1 := mul_le_mul_of_nonneg_right habs_ge_one (norm_nonneg ((T ^ n) u))
      have h2 : |(i : ℝ) - (j : ℝ)| * ‖(T ^ n) u‖ ≤ 2 * ((k : ℝ) + 1) * (L : ℝ) := by
        rwa [div_mul_eq_mul_div, div_le_iff₀ hL_pos] at hnorm_diff
      linarith
  -- Step 2: Use pigeonhole over `L + 1` disjoint sets in `[0, N)` to pick `j₀` with small `Bad j₀`.
  have hsum_lt : ∑ j ∈ Finset.range (L + 1), ((Bad j).card : ℝ) <
      ∑ _j ∈ Finset.range (L + 1), (N : ℝ) / (L : ℝ) := by
    have hnat_sum : ∑ j ∈ Finset.range (L + 1), (Bad j).card ≤ N := by
      calc ∑ j ∈ Finset.range (L + 1), (Bad j).card
          = ((Finset.range (L + 1)).biUnion Bad).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.range N).card := Finset.card_le_card fun n hn ↦ by
            obtain ⟨j, _, hnj⟩ := Finset.mem_biUnion.mp hn
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hnj).1).1
        _ = N := Finset.card_range N
    have hsum_bad_le : ∑ j ∈ Finset.range (L + 1), ((Bad j).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hnat_sum
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have heq : ((L : ℝ) + 1) * ((N : ℝ) / (L : ℝ)) = (N : ℝ) + (N : ℝ) / (L : ℝ) := by
      field_simp [hL_pos.ne']
    linarith [div_pos hN_pos hL_pos]
  obtain ⟨j₀, hj₀_mem, hj₀_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  refine ⟨j₀, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem), ?_⟩
  -- Step 3: Subtract the bad count to lower-bound the good prefix ratio for `y j₀`.
  have hcard_good : AF.card ≤
      prefixCard {n : ℕ | (k : ℝ) + 1 < ‖(T ^ n) (y j₀)‖} N + (Bad j₀).card := by
    rw [prefixCard_eq_card_filter]
    have hgood_sub : AF \ Bad j₀ ⊆
        (Finset.range N).filter (· ∈ {n : ℕ | (k : ℝ) + 1 < ‖(T ^ n) (y j₀)‖}) := fun n hn ↦ by
      rw [Finset.mem_sdiff] at hn
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn.1).1, ?_⟩
      by_contra hnot
      exact hn.2 (Finset.mem_filter.mpr ⟨hn.1, not_lt.mp hnot⟩)
    have h1 := Finset.card_le_card hgood_sub
    have h2 : (AF \ Bad j₀).card + (Bad j₀).card = AF.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ AF)
    omega
  have hreal_good : (prefixCard {n : ℕ | R < ‖(T ^ n) u‖} N : ℝ) ≤
      (prefixCard {n : ℕ | (k : ℝ) + 1 < ‖(T ^ n) (y j₀)‖} N : ℝ) + ((Bad j₀).card : ℝ) := by
    have hAF_eq : (AF.card : ℝ) = (prefixCard {n : ℕ | R < ‖(T ^ n) u‖} N : ℝ) := by
      rw [prefixCard_eq_card_filter]; rfl
    rw [← hAF_eq]; exact_mod_cast hcard_good
  have hL_eq : (L : ℝ) = 2 * ((k : ℝ) + 1) := by dsimp [L]; push_cast; ring
  rw [hL_eq] at hj₀_lt
  have hbad_div : ((Bad j₀).card : ℝ) / (N : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by
    rw [div_lt_iff₀ hN_pos]
    linarith [one_div_mul_eq_div (2 * ((k : ℝ) + 1)) (N : ℝ)]
  have hdiv_good := div_le_div_of_nonneg_right hreal_good hN_pos.le
  rw [add_div] at hdiv_good
  have hhalf :
      1 - 1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 1)) = 1 - 1 / ((k : ℝ) + 1) := by
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk1]; ring
  linarith

private lemma exists_perturbation_prefixCard_gt {T : X →L[𝕜] X} {z : X} {ε : ℝ} (hε : 0 < ε)
    (hz_big : upperNaturalDensity {n : ℕ | ε ≤ ‖(T ^ n) z‖} = 1)
    (hz_small : ∀ τ > 0, upperNaturalDensity {n : ℕ | ‖(T ^ n) z‖ < τ} = 1)
    (y₀ : X) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    ∃ (c : 𝕜) (p N : ℕ), ‖c • (T ^ p) z‖ < η ∧ k < N ∧
      1 - 1 / ((k : ℝ) + 1) <
        (prefixCard {n : ℕ | (k : ℝ) + 1 < ‖(T ^ n) (y₀ + c • (T ^ p) z)‖} N : ℝ) / (N : ℝ) := by
  let L : ℕ := 2 * (k + 1)
  have hL_pos : (0 : ℝ) < L := by positivity
  let R : ℝ := 2 * (L : ℝ) * ((k : ℝ) + 1) + 1
  have hR_pos : 0 < R := by positivity
  let α : ℝ := (R + 1) / ε
  have hα_pos : 0 < α := div_pos (add_pos hR_pos zero_lt_one) hε
  have hp_dens : 0 < upperNaturalDensity {p : ℕ | ‖(T ^ p) z‖ < η / α} := by
    rw [hz_small (η / α) (div_pos hη hα_pos)]; exact zero_lt_one
  obtain ⟨p, hp_lt⟩ := (infinite_of_upperNaturalDensity_pos hp_dens).nonempty
  let u : X := (α : 𝕜) • (T ^ p) z
  have hu_norm : ‖u‖ < η := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hα_pos]
    calc α * ‖(T ^ p) z‖ < α * (η / α) := mul_lt_mul_of_pos_left hp_lt hα_pos
      _ = η := mul_div_cancel₀ η hα_pos.ne'
  have hu_dens : upperNaturalDensity {n : ℕ | R < ‖(T ^ n) u‖} = 1 := by
    refine le_antisymm (upperNaturalDensity_le_one _) ?_
    have hshift : upperNaturalDensity ((· + p) ⁻¹' {m : ℕ | ε ≤ ‖(T ^ m) z‖}) = 1 := by
      rw [upperNaturalDensity_preimage_add, hz_big]
    rw [← hshift]
    refine upperNaturalDensity_mono fun n (hn : ε ≤ ‖(T ^ (n + p)) z‖) ↦ ?_
    rw [Set.mem_ofPred_eq]
    have hTu : (T ^ n) u = (α : 𝕜) • (T ^ (n + p)) z := by
      dsimp [u]; rw [map_smul, ← mul_apply_eq_comp, ← pow_add]
    rw [hTu, norm_smul, RCLike.norm_ofReal, abs_of_pos hα_pos]
    have hge : R + 1 ≤ α * ‖(T ^ (n + p)) z‖ := by
      calc R + 1 = ((R + 1) / ε) * ε := (div_mul_cancel₀ (R + 1) hε.ne').symm
        _ ≤ α * ‖(T ^ (n + p)) z‖ := mul_le_mul_of_nonneg_left hn hα_pos.le
    linarith
  have hδ_grow : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
  obtain ⟨N, hkN, hN_gt⟩ := exists_prefixCard_gt_of_upperNaturalDensity_eq_one hu_dens k hδ_grow
  obtain ⟨j₀, hj₀_le_nat, hj₀_gt⟩ :=
    exists_affine_step_prefixCard_gt T y₀ u hkN (by dsimp [R]; linarith) hN_gt
  let c₀ : 𝕜 := (((j₀ : ℝ) / (L : ℝ) : ℝ) : 𝕜) * (α : 𝕜)
  have hc₀_eq : c₀ • (T ^ p) z = (((j₀ : ℝ) / (L : ℝ) : ℝ) : 𝕜) • u := by
    dsimp [c₀, u]; rw [mul_smul]
  have hc₀_norm : ‖c₀ • (T ^ p) z‖ < η := by
    rw [hc₀_eq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    have hj₀_le : (j₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj₀_le_nat
    calc ((j₀ : ℝ) / (L : ℝ)) * ‖u‖ ≤ 1 * ‖u‖ :=
          mul_le_mul_of_nonneg_right ((div_le_one hL_pos).mpr hj₀_le) (norm_nonneg u)
      _ < η := by simpa using hu_norm
  exact ⟨c₀, p, N, hc₀_norm, hkN, hc₀_eq.symm ▸ hj₀_gt⟩

end PerturbationPigeonhole

section DistributionalChaosBanach
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- On any Banach space $X$ over `[RCLike 𝕜]`, if $T : X \to_L[\mathbb{K}] X$ admits a single
distributionally chaotic pair $(x_1, x_2)$ at scale $\varepsilon > 0$, then $T$ admits a
distributionally irregular vector $x \in X$. -/
theorem IsDistributionallyChaoticPairWith.exists_isDistributionallyIrregularVector
    {T : X →L[𝕜] X} {ε : ℝ} (hε : 0 < ε) {x₁ x₂ : X}
    (hpair : IsDistributionallyChaoticPairWith T ε x₁ x₂) :
    ∃ x : X, IsDistributionallyIrregularVector T x := by
  -- Step 1: Pass to the cyclic closed subspace `Y` of `z = x₁ - x₂` and define `G_decay`, `G_grow`.
  let z : X := x₁ - x₂
  have hz := (isDistributionallyChaoticPairWith_iff_sub_zero T ε x₁ x₂).mp hpair
  rw [isDistributionallyChaoticPairWith_iff] at hz
  simp only [map_zero, sub_zero] at hz
  obtain ⟨hz_big, hz_small⟩ := hz
  let Y₀ : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range fun p : ℕ ↦ (T ^ p) z)
  let Y : Submodule 𝕜 X := Y₀.topologicalClosure
  let G_decay : ℕ → Set Y := fun k ↦
    {y : Y | ∃ N : ℕ, k < N ∧
      1 - 1 / ((k : ℝ) + 1) <
        (prefixCard {n : ℕ | ‖(T ^ n) (y : X)‖ < 1 / ((k : ℝ) + 1)} N : ℝ) / (N : ℝ)}
  let G_grow : ℕ → Set Y := fun k ↦
    {y : Y | ∃ N : ℕ, k < N ∧
      1 - 1 / ((k : ℝ) + 1) <
        (prefixCard {n : ℕ | (k : ℝ) + 1 < ‖(T ^ n) (y : X)‖} N : ℝ) / (N : ℝ)}
  -- Step 2: Show each `G_decay k` and `G_grow k` is open and dense in `Y`.
  have hcont_norm : ∀ n : ℕ, Continuous (fun y : Y ↦ ‖(T ^ n) (y : X)‖) := fun n ↦
    continuous_norm.comp ((T ^ n).continuous.comp continuous_subtype_val)
  have hopen_decay : ∀ k : ℕ, IsOpen (G_decay k) := fun k ↦
    isOpen_setOf_exists_prefixCard_gt (fun n ↦ isOpen_Iio.preimage (hcont_norm n)) k
  have hopen_grow : ∀ k : ℕ, IsOpen (G_grow k) := fun k ↦
    isOpen_setOf_exists_prefixCard_gt (fun n ↦ isOpen_Ioi.preimage (hcont_norm n)) k
  have hdense_decay : ∀ k : ℕ, Dense (G_decay k) := fun k ↦
    Metric.dense_iff.mpr fun y₀ η hη ↦ by
      have hy₀_cl : (y₀ : X) ∈ closure (Y₀ : Set X) := Y₀.topologicalClosure_coe ▸ y₀.2
      obtain ⟨w, hwY₀, hw_dist⟩ := Metric.mem_closure_iff.mp hy₀_cl η hη
      have hτ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨N, hkN, hN⟩ := exists_prefixCard_gt_of_upperNaturalDensity_eq_one
        (upperNaturalDensity_clm_span_lt_eq_one hz_small hwY₀ hτ) k hτ
      exact ⟨⟨w, Y₀.le_topologicalClosure hwY₀⟩,
        by rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]; exact hw_dist, N, hkN, hN⟩
  have hdense_grow : ∀ k : ℕ, Dense (G_grow k) := fun k ↦
    Metric.dense_iff.mpr fun y₀ η hη ↦ by
      obtain ⟨c, p, N, hnorm, hkN, hgt⟩ :=
        exists_perturbation_prefixCard_gt hε hz_big hz_small (y₀ : X) hη k
      have hcTp_Y : c • (T ^ p) z ∈ Y :=
        Y₀.le_topologicalClosure (Y₀.smul_mem c (Submodule.subset_span ⟨p, rfl⟩))
      refine ⟨⟨(y₀ : X) + c • (T ^ p) z, Y.add_mem y₀.2 hcTp_Y⟩, ?_, N, hkN, hgt⟩
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      simpa only [add_sub_cancel_left] using hnorm
  -- Step 3: Apply the Baire category theorem on `Y` to select a residual vector `y`.
  have hdense_inter : Dense (⋂ k : ℕ, G_decay k ∩ G_grow k) :=
    dense_iInter_of_isOpen_nat (fun k ↦ (hopen_decay k).inter (hopen_grow k))
      (fun k ↦ (hdense_decay k).inter_of_isOpen_left (hdense_grow k) (hopen_decay k))
  have instNonemptyY : Nonempty Y := ⟨0⟩
  obtain ⟨y, hy⟩ := hdense_inter.nonempty
  -- Step 4: Verify unit upper natural density for decay and growth level sets of `(y : X)`.
  refine ⟨(y : X), (isDistributionallyIrregularVector_iff_upperNaturalDensity T (y : X)).mpr
    ⟨fun τ hτ ↦ ?_, fun M ↦ ?_⟩⟩
  · obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / τ)
    refine upperNaturalDensity_eq_one_of_forall_exists_prefixCard_gt
      (E := fun k ↦ {n : ℕ | ‖(T ^ n) (y : X)‖ < 1 / ((k : ℝ) + 1)}) (k₀ := k₀)
      (fun k hk n hn ↦ ?_) (fun k _ ↦ (Set.mem_iInter.mp hy k).1)
    rw [Set.mem_ofPred_eq] at hn ⊢
    have hk_real : (1 : ℝ) / τ < (k : ℝ) + 1 := by
      have hk₀_le : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hlt_τ : 1 / ((k : ℝ) + 1) < τ := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ hτ).mp hk_real]
    exact lt_trans hn hlt_τ
  · obtain ⟨k₀, hk₀⟩ := exists_nat_gt M
    refine upperNaturalDensity_eq_one_of_forall_exists_prefixCard_gt
      (E := fun k ↦ {n : ℕ | (k : ℝ) + 1 < ‖(T ^ n) (y : X)‖}) (k₀ := k₀)
      (fun k hk n hn ↦ ?_) (fun k _ ↦ (Set.mem_iInter.mp hy k).2)
    rw [Set.mem_ofPred_eq] at hn ⊢
    have hk₀_le : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith

/-- Bernardes--Bonilla--Müller--Peris converse direction: on any Banach space $X$ over
`[RCLike 𝕜]`, every uniformly distributionally chaotic continuous linear operator
$T : X \to_L[\mathbb{K}] X$ admits a distributionally irregular vector. -/
theorem IsDistributionallyChaotic.exists_isDistributionallyIrregularVector {T : X →L[𝕜] X}
    (hT : IsDistributionallyChaotic T) :
    ∃ x : X, IsDistributionallyIrregularVector T x := by
  obtain ⟨ε, hε, x₁, x₂, hpair⟩ := hT.exists_isDistributionallyChaoticPairWith
  exact IsDistributionallyChaoticPairWith.exists_isDistributionallyIrregularVector hε hpair

/-- Bernardes--Bonilla--Müller--Peris characterization of distributional chaos: on any Banach
space $X$ over `[RCLike 𝕜]`, a continuous linear operator $T : X \to_L[\mathbb{K}] X$ is uniformly
distributionally chaotic if and only if $T$ admits a distributionally irregular vector. -/
theorem isDistributionallyChaotic_iff_exists_isDistributionallyIrregularVector (T : X →L[𝕜] X) :
    IsDistributionallyChaotic T ↔ ∃ x : X, IsDistributionallyIrregularVector T x :=
  ⟨IsDistributionallyChaotic.exists_isDistributionallyIrregularVector,
    fun ⟨_, hx⟩ ↦ by
      have instUncountable : Uncountable 𝕜 := RCLike.ofReal_injective.uncountable
      exact hx.isDistributionallyChaotic⟩

/-- Four-way equivalence for distributional chaos of a continuous linear operator
$T : X \to_L[\mathbb{K}] X$ on a Banach space $X$ over `[RCLike 𝕜]`:
1. `IsDistributionallyChaotic T` (existence of an uncountable uniformly distributionally scrambled
   subset);
2. existence of a single distributionally chaotic pair at some positive scale $\varepsilon > 0$;
3. existence of a distributionally irregular vector $x \in X$;
4. existence of an uncountable $\mathbb{K}$-linear subspace $S \le X$ whose nonzero vectors are all
   distributionally irregular for $T$. -/
theorem isDistributionallyChaotic_tfae (T : X →L[𝕜] X) :
    List.TFAE
      [IsDistributionallyChaotic T,
       ∃ ε > 0, ∃ x y : X, IsDistributionallyChaoticPairWith T ε x y,
       ∃ x : X, IsDistributionallyIrregularVector T x,
       ∃ S : Submodule 𝕜 X, ¬ (S : Set X).Countable ∧
         ∀ x ∈ S, x ≠ 0 → IsDistributionallyIrregularVector T x] := by
  have instUncountable : Uncountable 𝕜 := RCLike.ofReal_injective.uncountable
  tfae_have 1 → 2 := IsDistributionallyChaotic.exists_isDistributionallyChaoticPairWith
  tfae_have 2 → 3 := fun ⟨_, hε, _, _, hpair⟩ ↦
    IsDistributionallyChaoticPairWith.exists_isDistributionallyIrregularVector hε hpair
  tfae_have 3 → 4 := fun ⟨x, hx⟩ ↦ by
    refine ⟨𝕜 ∙ x, hx.not_countable_span, fun y hy hy0 ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact hx.smul fun h0 ↦ hy0 (by simp [h0])
  tfae_have 4 → 1 := fun ⟨S, hunc, hirr⟩ ↦ by
    have hnt : (S : Set X).Nontrivial := by
      by_contra hsub
      exact hunc (Set.not_nontrivial_iff.mp hsub).countable
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnt
    exact (hirr (x₁ - x₂) (S.sub_mem hx₁ hx₂)
      (sub_ne_zero.mpr hne)).isDistributionallyChaotic
  tfae_finish

end DistributionalChaosBanach

section BanachWitnesses
open BoundedContinuousFunction

private def towerSeq : ℕ → ℕ
  | 0 => 4
  | k + 1 => 2 ^ towerSeq k

private lemma strictMono_towerSeq : StrictMono towerSeq :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_two_pow_self

private lemma four_le_towerSeq (k : ℕ) : 4 ≤ towerSeq k :=
  le_trans (by decide : 4 ≤ towerSeq 0) (strictMono_towerSeq.monotone (Nat.zero_le k))

private lemma sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    calc (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih (le_trans (by nlinarith) ih)
      _ = 2 ^ (m + 1) := by ring

private lemma ratio_towerSeq_tendsto_zero :
    Filter.Tendsto (fun k : ℕ ↦ (towerSeq k : ℝ) / (towerSeq (k + 1) : ℝ))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp strictMono_towerSeq.tendsto_atTop))
  have hm4 : 4 ≤ towerSeq k := four_le_towerSeq k
  have hpos : (0 : ℝ) < towerSeq k := Nat.cast_pos.mpr (by omega)
  have hpos1 : (0 : ℝ) < towerSeq (k + 1) :=
    Nat.cast_pos.mpr (by have hk1 := four_le_towerSeq (k + 1); omega)
  rw [Function.comp_apply, Function.comp_apply, inv_eq_one_div, div_le_div_iff₀ hpos1 hpos]
  have hsq_real : (towerSeq k : ℝ) * (towerSeq k : ℝ) ≤ towerSeq (k + 1) := by
    exact_mod_cast sq_le_two_pow hm4
  linarith

private lemma towerSeq_spike_inj {k r : ℕ}
    (h : towerSeq (2 * k + 2) + towerSeq (2 * k + 1) =
      towerSeq (2 * r + 2) + towerSeq (2 * r + 1)) : k = r := by
  rcases lt_trichotomy k r with hlt | rfl | hgt
  · exfalso
    have h1 := strictMono_towerSeq.monotone (by omega : 2 * k + 2 ≤ 2 * r + 1)
    have h2 := strictMono_towerSeq (by omega : 2 * k + 1 < 2 * r + 2)
    omega
  · rfl
  · exfalso
    have h1 := strictMono_towerSeq.monotone (by omega : 2 * r + 2 ≤ 2 * k + 1)
    have h2 := strictMono_towerSeq (by omega : 2 * r + 1 < 2 * k + 2)
    omega

private lemma upperNaturalDensity_towerBlock (c j : ℕ) :
    upperNaturalDensity {m : ℕ | ∃ k : ℕ, c * towerSeq (2 * k + j) < m ∧
      m ≤ towerSeq (2 * k + j + 1)} = 1 := by
  have h2mul : Filter.Tendsto (fun k : ℕ ↦ 2 * k + j) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun k hk ↦ by omega⟩
  refine upperNaturalDensity_of_contains_intervals
    (a := fun k ↦ c * towerSeq (2 * k + j)) (b := fun k ↦ towerSeq (2 * k + j + 1))
    (fun k ↦ by have hk4 := four_le_towerSeq (2 * k + j + 1); omega)
    (strictMono_towerSeq.tendsto_atTop.comp ((Filter.tendsto_add_atTop_nat 1).comp h2mul))
    ?_ (fun k m hm ↦ ⟨k, hm.1, hm.2⟩)
  simpa [mul_div_assoc] using (ratio_towerSeq_tendsto_zero.comp h2mul).const_mul (c : ℝ)

/-- The weighted left shift $f \mapsto (n \mapsto 2 f(n + 1))$ on the Banach space
$\ell^\infty(\mathbb{N}, \mathbb{R})$ (`ℕ →ᵇ ℝ`). -/
noncomputable def bcfWeightedLeftShift : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofNormedAddCommGroupDiscrete (fun n ↦ 2 * f (n + 1)) (2 * ‖f‖) fun n ↦ by
        rw [norm_mul, Real.norm_ofNat]
        exact mul_le_mul_of_nonneg_left (norm_coe_le_norm f (n + 1)) (by positivity)
      map_add' := fun f g ↦ by ext n; simp [mul_add]
      map_smul' := fun c f ↦ by ext n; simp [mul_left_comm] } 2 fun f ↦
    (norm_le (by positivity)).mpr fun n ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coe_ofNormedAddCommGroupDiscrete, norm_mul,
        Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_coe_le_norm f (n + 1)) (by positivity)

/-- Pointwise evaluation of `bcfWeightedLeftShift` on `ℕ →ᵇ ℝ`. -/
theorem bcfWeightedLeftShift_apply (f : ℕ →ᵇ ℝ) (n : ℕ) :
    bcfWeightedLeftShift f n = 2 * f (n + 1) := by
  simp only [bcfWeightedLeftShift, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    coe_ofNormedAddCommGroupDiscrete]

/-- Explicit formula for the $m$-th iterate of `bcfWeightedLeftShift` on `ℕ →ᵇ ℝ`. -/
theorem bcfWeightedLeftShift_pow_apply (m : ℕ) (f : ℕ →ᵇ ℝ) (j : ℕ) :
    (bcfWeightedLeftShift ^ m) f j = (2 : ℝ) ^ m * f (j + m) := by
  induction m generalizing f j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, bcfWeightedLeftShift_apply, Nat.add_assoc, pow_succ]
    ring

private noncomputable def bcfIrregularFun (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, n = towerSeq (2 * k + 2) + towerSeq (2 * k + 1) then
    (2 : ℝ) ^ (- (2 * (towerSeq (2 * Classical.choose h + 1) : ℤ)))
  else 0

/-- Explicit bounded sequence in `ℕ →ᵇ ℝ` supported on doubly exponential spike indices, forming a
distributionally irregular vector for `bcfWeightedLeftShift`. -/
noncomputable def bcfIrregularVec : ℕ →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete bcfIrregularFun 1 fun n ↦ by
    rw [Real.norm_eq_abs]; dsimp [bcfIrregularFun]; split_ifs with h
    · rw [abs_of_nonneg (zpow_nonneg (by norm_num) _)]
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    · simp

private lemma bcfIrregularVec_apply_spike (k : ℕ) :
    bcfIrregularVec (towerSeq (2 * k + 2) + towerSeq (2 * k + 1)) =
      (2 : ℝ) ^ (- (2 * (towerSeq (2 * k + 1) : ℤ))) := by
  simp only [bcfIrregularVec, coe_ofNormedAddCommGroupDiscrete, bcfIrregularFun]
  have hex : ∃ r : ℕ, towerSeq (2 * k + 2) + towerSeq (2 * k + 1) =
      towerSeq (2 * r + 2) + towerSeq (2 * r + 1) := ⟨k, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex), ← towerSeq_spike_inj (Classical.choose_spec hex)]

private lemma bcfIrregularVec_apply_of_not_spike {n : ℕ}
    (h : ¬ ∃ k : ℕ, n = towerSeq (2 * k + 2) + towerSeq (2 * k + 1)) :
    bcfIrregularVec n = 0 := by
  simp only [bcfIrregularVec, coe_ofNormedAddCommGroupDiscrete, bcfIrregularFun,
    dite_eq_right_of_eq_false (eq_false h)]

/-- The sequence `bcfIrregularVec` is a distributionally irregular vector for the weighted left
shift `bcfWeightedLeftShift` on `ℕ →ᵇ ℝ`. -/
theorem isDistributionallyIrregularVector_bcfIrregularVec :
    IsDistributionallyIrregularVector bcfWeightedLeftShift bcfIrregularVec := by
  -- Step 1: Define the tower-interval blocks `A`, `B` and verify both have upper natural density
  -- `1`.
  let A : Set ℕ := {m : ℕ | ∃ k : ℕ, 2 * towerSeq (2 * k) < m ∧ m ≤ towerSeq (2 * k + 1)}
  let B : Set ℕ := {m : ℕ | ∃ k : ℕ, 3 * towerSeq (2 * k + 1) < m ∧ m ≤ towerSeq (2 * k + 2)}
  have hdA : upperNaturalDensity A = 1 := upperNaturalDensity_towerBlock 2 0
  have hdB : upperNaturalDensity B = 1 := upperNaturalDensity_towerBlock 3 1
  refine isDistributionallyIrregularVector_iff.mpr ⟨A, B, hdA, hdB, ?_, ?_⟩
  -- Step 2: Show `‖(bcfWeightedLeftShift ^ m) bcfIrregularVec‖ ≤ 2^(-m)` on `A`, hence `→ 0`.
  · have hlim0 : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (- (m : ℤ)))
        (Filter.atTop ⊓ Filter.principal A) (nhds 0) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)).congr
        fun m ↦ by rw [one_div, inv_pow, zpow_neg, zpow_natCast]).mono_left inf_le_left
    refine squeeze_zero_norm' ?_ hlim0
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
    refine ⟨1, fun m _ ⟨k, hgt, hle⟩ ↦ ?_⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_le (zpow_nonneg (by norm_num) _)).mpr fun j ↦ ?_
    rw [bcfWeightedLeftShift_pow_apply, norm_mul, Real.norm_of_nonneg (by positivity)]
    by_cases hex : ∃ r : ℕ, j + m = towerSeq (2 * r + 2) + towerSeq (2 * r + 1)
    · obtain ⟨r, hr⟩ := hex
      rw [hr, bcfIrregularVec_apply_spike r, Real.norm_eq_abs,
        abs_of_nonneg (zpow_nonneg (by norm_num) _), ← zpow_natCast (2 : ℝ) m,
        ← zpow_add₀ (by norm_num)]
      have hkr : k ≤ r := by
        by_contra hlt
        have h1 := strictMono_towerSeq.monotone (by omega : 2 * r + 2 ≤ 2 * k)
        have h2 := strictMono_towerSeq (by omega : 2 * r + 1 < 2 * k)
        omega
      have htower_le := strictMono_towerSeq.monotone (by omega : 2 * k + 1 ≤ 2 * r + 1)
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · rw [bcfIrregularVec_apply_of_not_spike hex, norm_zero, mul_zero]
      exact zpow_nonneg (by norm_num) _
  -- Step 3: Show `m ≤ ‖(bcfWeightedLeftShift ^ m) bcfIrregularVec‖` on `B`, hence `→ +∞`.
  · refine Filter.tendsto_atTop_mono' _ ?_
      (tendsto_natCast_atTop_atTop.mono_left inf_le_left)
    rw [Filter.EventuallyLE, Filter.eventually_inf_principal, Filter.eventually_atTop]
    refine ⟨1, fun m _ ⟨k, hgt, hle⟩ ↦ ?_⟩
    let j := towerSeq (2 * k + 2) + towerSeq (2 * k + 1) - m
    have hjm : j + m = towerSeq (2 * k + 2) + towerSeq (2 * k + 1) := by omega
    have hnorm_ge := norm_coe_le_norm ((bcfWeightedLeftShift ^ m) bcfIrregularVec) j
    rw [bcfWeightedLeftShift_pow_apply, hjm, bcfIrregularVec_apply_spike k, norm_mul,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (zpow_nonneg (by norm_num) _), ← zpow_natCast (2 : ℝ) m,
      ← zpow_add₀ (by norm_num)] at hnorm_ge
    have hpow_ge : (m : ℝ) ≤ (2 : ℝ) ^ (m - 2 * towerSeq (2 * k + 1)) := by
      have hpow_eq : (2 : ℕ) ^ (towerSeq (2 * k + 1)) = towerSeq (2 * k + 2) := rfl
      have h2 : towerSeq (2 * k + 2) ≤ 2 ^ (m - 2 * towerSeq (2 * k + 1)) := by
        rw [← hpow_eq]; exact Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast le_trans hle h2
    calc (m : ℝ) ≤ (2 : ℝ) ^ (m - 2 * towerSeq (2 * k + 1)) := hpow_ge
      _ = (2 : ℝ) ^ (((m - 2 * towerSeq (2 * k + 1) : ℕ) : ℤ)) := (zpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ ((m : ℤ) + -(2 * (towerSeq (2 * k + 1) : ℤ))) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ ≤ ‖(bcfWeightedLeftShift ^ m) bcfIrregularVec‖ := hnorm_ge

/-- The weighted left shift `bcfWeightedLeftShift` on `ℕ →ᵇ ℝ` is uniformly distributionally
chaotic. -/
theorem isDistributionallyChaotic_bcfWeightedLeftShift :
    IsDistributionallyChaotic bcfWeightedLeftShift :=
  isDistributionallyIrregularVector_bcfIrregularVec.isDistributionallyChaotic

private def realDoublingCLM : ℝ →L[ℝ] ℝ :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private lemma realDoublingCLM_pow_apply (n : ℕ) (x : ℝ) :
    (realDoublingCLM ^ n) x = (2 : ℝ) ^ n * x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    simp [realDoublingCLM, pow_succ, mul_assoc]

private lemma not_isDistributionallyIrregularVector_realDoublingCLM (x : ℝ) :
    ¬ IsDistributionallyIrregularVector realDoublingCLM x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact fun h ↦ h.ne_zero rfl
  · intro h
    have hsmall := ((isDistributionallyIrregularVector_iff_upperNaturalDensity _ _).mp h).1
      |x| (abs_pos.mpr hx)
    have hemp : {n : ℕ | ‖(realDoublingCLM ^ n) x‖ < |x|} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        realDoublingCLM_pow_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ n)]
      have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      nlinarith [abs_pos.mpr hx]
    rw [hemp, upperNaturalDensity_empty] at hsmall
    norm_num at hsmall

private lemma realDoublingCLM_ne_zero : realDoublingCLM ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun S : ℝ →L[ℝ] ℝ ↦ S 1) h0
  simp [realDoublingCLM] at h1

private lemma realDoublingCLM_ne_id : realDoublingCLM ≠ ContinuousLinearMap.id ℝ ℝ := fun hid ↦ by
  have h1 := congrArg (fun S : ℝ →L[ℝ] ℝ ↦ S 1) hid
  simp [realDoublingCLM] at h1

/-- Joint `[Nontrivial]` Banach-space realization certifying a continuous $\mathbb{R}$-linear
operator $T$ and a nonzero distributionally irregular vector $x$ whose $1$-dimensional span
$\mathbb{R} \cdot x$ is an uncountable distributionally scrambled subspace at every positive scale
$\varepsilon > 0$, making $T$ both uniformly distributionally chaotic and Li--Yorke chaotic. -/
theorem exists_banach_isDistributionallyIrregularVector_and_chaotic :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (T : X →L[ℝ] X) (x : X),
      x ≠ 0 ∧ IsDistributionallyIrregularVector T x ∧
        (∀ ε > 0, ¬ ((ℝ ∙ x : Submodule ℝ X) : Set X).Countable ∧
          ((ℝ ∙ x : Submodule ℝ X) : Set X).Pairwise (IsDistributionallyChaoticPairWith T ε)) ∧
        IsDistributionallyChaotic T ∧ IsLiYorkeChaotic T := by
  have hirr := isDistributionallyIrregularVector_bcfIrregularVec
  exact ⟨ℕ →ᵇ ℝ, ⟨⟨bcfIrregularVec, 0, hirr.ne_zero⟩⟩, inferInstance, inferInstance,
    inferInstance, bcfWeightedLeftShift, bcfIrregularVec, hirr.ne_zero, hirr,
    fun ε _ ↦ ⟨hirr.not_countable_span, hirr.pairwise_span_isDistributionallyChaoticPairWith ε⟩,
    hirr.isDistributionallyChaotic, hirr.isDistributionallyChaotic.isLiYorkeChaotic⟩

/-- Positive `[Nontrivial]` Banach-space realization for `IsDistributionallyIrregularVector`. -/
theorem exists_isDistributionallyIrregularVector :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (T : X →L[ℝ] X) (x : X),
      IsDistributionallyIrregularVector T x :=
  ⟨ℕ →ᵇ ℝ, ⟨⟨bcfIrregularVec, 0, isDistributionallyIrregularVector_bcfIrregularVec.ne_zero⟩⟩,
    inferInstance, inferInstance, inferInstance, bcfWeightedLeftShift, bcfIrregularVec,
    isDistributionallyIrregularVector_bcfIrregularVec⟩

/-- Negative `[Nontrivial]` Banach-space realization for `IsDistributionallyIrregularVector`: a
nonzero continuous $\mathbb{R}$-linear operator $T \ne \mathrm{id}_X$ admitting no distributionally
irregular vector. -/
theorem exists_not_isDistributionallyIrregularVector :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (T : X →L[ℝ] X) (_ : T ≠ 0) (_ : T ≠ ContinuousLinearMap.id ℝ X),
      ∀ x : X, ¬ IsDistributionallyIrregularVector T x :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, realDoublingCLM,
    realDoublingCLM_ne_zero, realDoublingCLM_ne_id,
    not_isDistributionallyIrregularVector_realDoublingCLM⟩

/-- Positive `[Nontrivial]` Banach-space realization for `IsDistributionallyChaoticPairWith`. -/
theorem exists_isDistributionallyChaoticPairWith :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (T : X →L[ℝ] X) (ε : ℝ) (_ : 0 < ε) (x y : X) (_ : x ≠ y),
      IsDistributionallyChaoticPairWith T ε x y := by
  have hirr := isDistributionallyIrregularVector_bcfIrregularVec
  exact ⟨ℕ →ᵇ ℝ, ⟨⟨bcfIrregularVec, 0, hirr.ne_zero⟩⟩, inferInstance, inferInstance,
    inferInstance, bcfWeightedLeftShift, 1, zero_lt_one, (1 : ℝ) • bcfIrregularVec,
    (0 : ℝ) • bcfIrregularVec, by simpa using hirr.ne_zero,
    hirr.isDistributionallyChaoticPairWith_smul 1 one_ne_zero⟩

/-- Negative `[Nontrivial]` Banach-space realization for `IsDistributionallyChaoticPairWith`: a
nonzero continuous $\mathbb{R}$-linear operator $T \ne \mathrm{id}_X$ admitting no distributionally
chaotic pair at any positive scale $\varepsilon > 0$. -/
theorem exists_not_isDistributionallyChaoticPairWith :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (T : X →L[ℝ] X) (_ : T ≠ 0) (_ : T ≠ ContinuousLinearMap.id ℝ X),
      ∀ ε > 0, ∀ x y : X, ¬ IsDistributionallyChaoticPairWith T ε x y :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, realDoublingCLM,
    realDoublingCLM_ne_zero, realDoublingCLM_ne_id, fun _ hε _ _ hpair ↦
    let ⟨x, hx⟩ :=
      IsDistributionallyChaoticPairWith.exists_isDistributionallyIrregularVector hε hpair
    not_isDistributionallyIrregularVector_realDoublingCLM x hx⟩

/-- Positive `[Nontrivial]` Banach-space realization for `IsDistributionallyChaotic`. -/
theorem exists_isDistributionallyChaotic :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (T : X →L[ℝ] X),
      IsDistributionallyChaotic T :=
  ⟨ℕ →ᵇ ℝ, ⟨⟨bcfIrregularVec, 0, isDistributionallyIrregularVector_bcfIrregularVec.ne_zero⟩⟩,
    inferInstance, inferInstance, inferInstance, bcfWeightedLeftShift,
    isDistributionallyChaotic_bcfWeightedLeftShift⟩

/-- Negative `[Nontrivial]` Banach-space realization for `IsDistributionallyChaotic`: a nonzero
continuous $\mathbb{R}$-linear operator $T \ne \mathrm{id}_X$ that is not uniformly
distributionally chaotic. -/
theorem exists_not_isDistributionallyChaotic :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (T : X →L[ℝ] X) (_ : T ≠ 0) (_ : T ≠ ContinuousLinearMap.id ℝ X),
      ¬ IsDistributionallyChaotic T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, realDoublingCLM,
    realDoublingCLM_ne_zero, realDoublingCLM_ne_id, fun hdc ↦
    let ⟨x, hx⟩ := IsDistributionallyChaotic.exists_isDistributionallyIrregularVector hdc
    not_isDistributionallyIrregularVector_realDoublingCLM x hx⟩

end BanachWitnesses

end PaperLib.Dynamics

end
