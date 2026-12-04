/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.Duren.Discrete
public import Mathlib.Algebra.Module.ZLattice.Basic

import PaperLib.Analysis.HarmonicAnalysis.Duren.Continuous
import Mathlib.Analysis.PSeries
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Lattice Point Counting and Lattice Duren Lemmas

This module develops lattice point counting in closed balls and Duren-type weighted-tail
equivalences on discrete `ℤ`-submodules and full lattices $L \subset E$ in finite-dimensional real
normed spaces.

## Main declarations

### Lattice point counting
* `PaperLib.Duren.finite_lattice_closedBall`: every closed ball intersects a discrete `ℤ`-submodule
  in finitely many points.
* `PaperLib.Duren.countable_of_discrete_submodule`: every discrete `ℤ`-submodule of a
  finite-dimensional real normed space is countable.
* `PaperLib.Duren.exists_card_lattice_closedBall_le`: a full lattice $L \subset E$ satisfies
  $\#(L \cap \overline{B}(0, R)) \le C R^{\dim E}$ for all $R \ge 1$.

### Additive lattice Duren lemma
* `PaperLib.Duren.lattice_duren_add_forward_explicit`: quantitative forward transfer from weighted
  closed-ball sums to outer tails with explicit constant $2^a b / (b - a)$.
* `PaperLib.Duren.lattice_duren_add_converse_general`: quantitative converse transfer for arbitrary
  tail threshold $N_0' \in \mathbb{N}$.
* `PaperLib.Duren.lattice_duren_add_converse_of_le_one`: refined converse when $N_0' \le 1$.
* `PaperLib.Duren.lattice_duren_add_iff`: full asymptotic equivalence on a discrete `ℤ`-submodule
  $L \subset E$.
* `PaperLib.Duren.lattice_duren_add_converse_counterexample`: counterexample on
  $\mathbb{Z} \subset \mathbb{R}$ showing the $N_0' \le 1$ coefficient on $\sum c_\lambda$ fails
  for every $N_0' \ge 2$.

### Multiplicative lattice Duren lemma
* `PaperLib.Duren.latticeDurenRegionReal`, `PaperLib.Duren.latticeDurenRegion`,
  `PaperLib.Duren.latticeDurenWeight`: orthant-split lattice regions and weights in
  `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.Duren.lattice_duren_mult_forward`: unconditional forward transfer from the all-inner
  signature to all $2^d$ orthant-split signatures.
* `PaperLib.Duren.lattice_duren_mult_iff_of_slab`: full $2^d$ equivalence at threshold $N_0 \ge 1$
  under the coordinate-slab support condition
  $c(\lambda) \neq 0 \implies \forall j,\, N_0 < |\lambda_j|$.
* `PaperLib.Duren.lattice_duren_mult_iff_of_coord_lower_bound`,
  `PaperLib.Duren.lattice_duren_mult_iff_zero`: full $2^d$ equivalence with $(N_j + 1)$ scaling
  under uniform coordinate lower bounds (in particular on $\mathbb{Z}^d$ away from coordinate
  hyperplanes).
* `PaperLib.Duren.lattice_duren_mult_converse_counterexample`: counterexample on $\mathbb{Z}^2$
  refuting the unconditioned multidimensional converse at every threshold $N_0 \ge 1$.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace PaperLib.Duren

/-! ### Auxiliary Counting-Measure Helpers -/

section Helpers

private lemma summable_and_tsum_le_iff_ennreal_lat {ι : Type*} {f : ι → ℝ} {B : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hB : 0 ≤ B) :
    (Summable f ∧ ∑' i, f i ≤ B) ↔ ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal B := by
  constructor
  · rintro ⟨hsum, hle⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hsum]
    exact ENNReal.ofReal_le_ofReal hle
  · intro hle
    have hnn : Summable (fun i ↦ Real.toNNReal (f i)) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp
        (by simpa [ENNReal.ofReal] using (hle.trans_lt ENNReal.ofReal_lt_top).ne)
    have hsum : Summable f :=
      (NNReal.summable_coe.mpr hnn).congr fun i ↦ Real.coe_toNNReal (f i) (hf i)
    refine ⟨hsum, ?_⟩
    rwa [← ENNReal.ofReal_tsum_of_nonneg hf hsum, ENNReal.ofReal_le_ofReal_iff hB] at hle

private lemma lintegral_count_restrict_eq_tsum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) (f : α → ℝ≥0∞) (hs : MeasurableSet s) :
    ∫⁻ x in s, f x ∂Measure.count = ∑' x, s.indicator f x := by
  rw [← lintegral_indicator hs, lintegral_count]

private lemma lintegral_count_finite_eq_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Set α} (hs : s.Finite) (f : α → ℝ≥0∞) :
    ∫⁻ x in s, f x ∂Measure.count = ∑ x ∈ hs.toFinset, f x := by
  calc ∫⁻ x in s, f x ∂Measure.count
      = ∫⁻ x in (hs.toFinset : Set α), f x ∂Measure.count := by rw [hs.coe_toFinset]
    _ = ∑ x ∈ hs.toFinset, f x * Measure.count {x} := lintegral_finset hs.toFinset f
    _ = ∑ x ∈ hs.toFinset, f x := Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma lattice_indicator_nonneg {α : Type*} (s : Set α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∀ x, 0 ≤ s.indicator f x := fun x ↦
  Set.indicator_nonneg (fun y _ ↦ hf y) x

private lemma rpow_neg_two_mul_le {x y a b : ℝ} (hab : a < b) (hx : 0 < x) (hy : 0 < y)
    (hle : y ≤ 2 * x) : x ^ (a - b) ≤ (2 : ℝ) ^ (b - a) * y ^ (a - b) := by
  have h1 : (2 * x) ^ (a - b) ≤ y ^ (a - b) :=
    Real.rpow_le_rpow_of_nonpos hy hle (sub_nonpos.mpr hab.le)
  rw [Real.mul_rpow zero_le_two hx.le] at h1
  have hcancel : (2 : ℝ) ^ (b - a) * (2 : ℝ) ^ (a - b) = 1 := by
    rw [← Real.rpow_add zero_lt_two, show b - a + (a - b) = 0 by ring, Real.rpow_zero]
  calc x ^ (a - b) = (2 : ℝ) ^ (b - a) * ((2 : ℝ) ^ (a - b) * x ^ (a - b)) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (2 : ℝ) ^ (b - a) * y ^ (a - b) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg zero_le_two _)

end Helpers

/-! ### Lattice Point Counting -/

section LatticeCounting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every closed ball intersects a discrete `ℤ`-submodule `L` of a finite-dimensional real normed
space in finitely many points. -/
theorem finite_lattice_closedBall (L : Submodule ℤ E) [DiscreteTopology L] (R : ℝ) :
    {x : L | ‖(x : E)‖ ≤ R}.Finite := by
  have hclosed : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hcomp : IsCompact (Metric.closedBall (0 : E) R ∩ (L : Set E)) :=
    (isCompact_closedBall (0 : E) R).inter_right hclosed
  have hdisc : IsDiscrete (Metric.closedBall (0 : E) R ∩ (L : Set E)) :=
    ((isDiscrete_iff_discreteTopology (s := (L : Set E))).mpr ‹DiscreteTopology L›).mono
      Set.inter_subset_right
  have himg : Subtype.val '' {x : L | ‖(x : E)‖ ≤ R} =
      Metric.closedBall (0 : E) R ∩ (L : Set E) := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right, SetLike.mem_coe]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨hx, x.2⟩, fun ⟨hy, hyL⟩ ↦ ⟨⟨y, hyL⟩, hy, rfl⟩⟩
  exact Set.Finite.of_finite_image (himg ▸ hcomp.finite hdisc) Subtype.val_injective.injOn

/-- A discrete `ℤ`-submodule of a finite-dimensional real normed space is countable. -/
theorem countable_of_discrete_submodule (L : Submodule ℤ E) [DiscreteTopology L] :
    Countable L := by
  have huniv : (Set.univ : Set L) = ⋃ n : ℕ, {x : L | ‖(x : E)‖ ≤ (n : ℝ)} := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact exists_nat_ge ‖(x : E)‖
  exact Set.countable_univ_iff.mp <|
    huniv ▸ Set.countable_iUnion fun n ↦ (finite_lattice_closedBall L n).countable

/-- A full lattice `L` in a finite-dimensional real normed space `E` has at most
$C R^{\dim E}$ points in the closed ball of radius $R$ for every $R \ge 1$. -/
theorem exists_card_lattice_closedBall_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ C > 0, ∀ R : ℝ, 1 ≤ R →
      (({x : L | ‖(x : E)‖ ≤ R}.ncard : ℝ)) ≤ C * R ^ (Module.finrank ℝ E) := by
  have hncard_eq : ∀ R : ℝ,
      {x : L | ‖(x : E)‖ ≤ R}.ncard = (Metric.closedBall (0 : E) R ∩ (L : Set E)).ncard := by
    intro R
    have himg : Subtype.val '' {x : L | ‖(x : E)‖ ≤ R} =
        Metric.closedBall (0 : E) R ∩ (L : Set E) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall,
        dist_zero_right, SetLike.mem_coe]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨hx, x.2⟩, fun ⟨hy, hyL⟩ ↦ ⟨⟨y, hyL⟩, hy, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  obtain ⟨C₁, hbig⟩ := (ZLattice.ncard_closedBall_inter_isBigO L).bound
  rw [Filter.eventually_atTop] at hbig
  obtain ⟨R₀, hR₀⟩ := hbig
  set R₁ : ℝ := max R₀ 1
  set C : ℝ := max (max C₁ 1) (({x : L | ‖(x : E)‖ ≤ R₁}.ncard : ℝ))
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right C₁ 1).trans (le_max_left _ _))
  refine ⟨C, hCpos, fun R hR ↦ ?_⟩
  rcases le_or_gt R₁ R with hge | hlt
  · have hbound := hR₀ R ((le_max_left R₀ 1).trans hge)
    rw [Real.norm_natCast, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hR) _),
      ← hncard_eq R] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₁ 1).trans (le_max_left _ _)) (pow_nonneg (zero_le_one.trans hR) _))
  · have hsub : {x : L | ‖(x : E)‖ ≤ R} ⊆ {x : L | ‖(x : E)‖ ≤ R₁} :=
      fun _ hx ↦ Set.mem_ofPred_eq.mpr (hx.trans hlt.le)
    have hle : ({x : L | ‖(x : E)‖ ≤ R}.ncard : ℝ) ≤ ({x : L | ‖(x : E)‖ ≤ R₁}.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub (finite_lattice_closedBall L R₁)
    calc ({x : L | ‖(x : E)‖ ≤ R}.ncard : ℝ)
        ≤ C := hle.trans (le_max_right _ _)
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * R ^ Module.finrank ℝ E := mul_le_mul_of_nonneg_left (one_le_pow₀ hR) hCpos.le

end LatticeCounting

/-! ### Additive Lattice Duren Lemma -/

section AdditiveLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Quantitative forward additive lattice Duren lemma on any discrete `ℤ`-submodule `L` of a
finite-dimensional real normed space `E`: weighted closed-ball bounds for integer radii
$N \ge \max(N_0, 1)$ imply global summability of `c` and the explicit outer tail bound with
constant $2^a b / (b - a)$. -/
theorem lattice_duren_add_forward_explicit (L : Submodule ℤ E) [DiscreteTopology L]
    {c : L → ℝ} {a b C : ℝ} {N₀ : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : ∀ x, 0 ≤ c x) (hC : 0 ≤ C)
    (hbound : ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      ∑ x ∈ (finite_lattice_closedBall L N).toFinset, ‖(x : E)‖ ^ b * c x ≤ C * (N : ℝ) ^ a) :
    Summable c ∧
      ∀ N : ℕ, max N₀ 1 ≤ N →
        ∑' x : {x : L // (N : ℝ) < ‖(x : E)‖}, c x.1 ≤
          ((2 : ℝ) ^ a * (b / (b - a))) * C * (N : ℝ) ^ (a - b) := by
  let _ : MeasurableSpace L := ⊤
  have _ : MeasurableSingletonClass L := ⟨fun _ ↦ trivial⟩
  have _ : Countable L := countable_of_discrete_submodule L
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  set M₀ : ℕ := max N₀ 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right N₀ 1
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
  have hlint_bound : ∀ t : ℝ, (M₀ : ℝ) ≤ t →
      ∫⁻ x in {x : L | ‖(x : E)‖ ≤ t},
          ENNReal.ofReal (‖(x : E)‖ ^ b) * ENNReal.ofReal (c x) ∂Measure.count ≤
        ENNReal.ofReal (((2 : ℝ) ^ a * C) * t ^ a) := by
    intro t ht
    set m : ℕ := Nat.floor t + 1
    have ht_ge1 : (1 : ℝ) ≤ t := (by exact_mod_cast hM₀_ge1 : (1 : ℝ) ≤ (M₀ : ℝ)).trans ht
    have hm_gt : t < (m : ℝ) := by exact_mod_cast Nat.lt_floor_add_one t
    have hm_le_2t : (m : ℝ) ≤ 2 * t := by
      have hfl : (Nat.floor t : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht_ge1)
      push_cast [m]; linarith
    have hm_N₀ : N₀ ≤ m := (le_max_left N₀ 1).trans ((Nat.le_floor ht).trans (Nat.le_succ _))
    have hfin_eq : ∫⁻ x in {x : L | ‖(x : E)‖ ≤ (m : ℝ)},
        ENNReal.ofReal (‖(x : E)‖ ^ b) * ENNReal.ofReal (c x) ∂Measure.count =
        ENNReal.ofReal (∑ x ∈ (finite_lattice_closedBall L m).toFinset, ‖(x : E)‖ ^ b * c x) := by
      rw [lintegral_count_finite_eq_sum (finite_lattice_closedBall L m),
        ENNReal.ofReal_sum_of_nonneg fun x _ ↦
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hc x)]
      exact Finset.sum_congr rfl fun x _ ↦
        (ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)).symm
    calc ∫⁻ x in {x : L | ‖(x : E)‖ ≤ t},
            ENNReal.ofReal (‖(x : E)‖ ^ b) * ENNReal.ofReal (c x) ∂Measure.count
        ≤ ∫⁻ x in {x : L | ‖(x : E)‖ ≤ (m : ℝ)},
            ENNReal.ofReal (‖(x : E)‖ ^ b) * ENNReal.ofReal (c x) ∂Measure.count :=
          lintegral_mono_set fun _ hx ↦ Set.mem_ofPred_eq.mpr (hx.trans hm_gt.le)
      _ = ENNReal.ofReal (∑ x ∈ (finite_lattice_closedBall L m).toFinset,
            ‖(x : E)‖ ^ b * c x) := hfin_eq
      _ ≤ ENNReal.ofReal (C * (m : ℝ) ^ a) :=
          ENNReal.ofReal_le_ofReal (hbound m hm_N₀ (Nat.succ_pos _))
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ a * C) * t ^ a) := ENNReal.ofReal_le_ofReal <| by
          calc C * (m : ℝ) ^ a
              ≤ C * (2 * t) ^ a := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le_2t ha.le) hC
            _ = ((2 : ℝ) ^ a * C) * t ^ a := by
                  rw [Real.mul_rpow zero_le_two (zero_le_one.trans ht_ge1)]; ring
  have htail : ∀ N : ℕ, M₀ ≤ N →
      Summable (fun x : {x : L // (N : ℝ) < ‖(x : E)‖} ↦ c x.1) ∧
        ∑' x : {x : L // (N : ℝ) < ‖(x : E)‖}, c x.1 ≤
          ((2 : ℝ) ^ a * (b / (b - a))) * C * (N : ℝ) ^ (a - b) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := hM₀_pos.trans_le (by exact_mod_cast hN)
    have hstep := MeasureTheory.lintegral_duren_forward (μ := (Measure.count : Measure L))
      (r := fun x : L ↦ ‖(x : E)‖) (g := fun x : L ↦ ENNReal.ofReal (c x))
      (measurable_of_countable _) (measurable_of_countable _).aemeasurable ha hab
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) hC) hN_pos (by exact_mod_cast hN) hlint_bound
    have hset_eq : ∫⁻ x in {x : L | (N : ℝ) < ‖(x : E)‖},
          ENNReal.ofReal (c x) ∂Measure.count =
        ∑' x : {x : L // (N : ℝ) < ‖(x : E)‖}, ENNReal.ofReal (c x.1) := by
      rw [lintegral_count_restrict_eq_tsum _ _ MeasurableSet.of_discrete, ← tsum_subtype]; rfl
    rw [hset_eq, show (b / (b - a)) * ((2 : ℝ) ^ a * C) * (N : ℝ) ^ (a - b) =
      ((2 : ℝ) ^ a * (b / (b - a))) * C * (N : ℝ) ^ (a - b) by ring] at hstep
    exact (summable_and_tsum_le_iff_ennreal_lat
      (fun x : {x : L // (N : ℝ) < ‖(x : E)‖} ↦ hc x.1) (by positivity)).mpr hstep
  refine ⟨?_, fun N hN ↦ (htail N hN).2⟩
  let f_emb : {x : L // x ∉ (finite_lattice_closedBall L M₀).toFinset} →
      {x : L // (M₀ : ℝ) < ‖(x : E)‖} := fun x ↦
    ⟨x.1, by have hx := x.2; rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hx⟩
  have hf_inj : Function.Injective f_emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact (Finset.summable_compl_iff (finite_lattice_closedBall L M₀).toFinset).mp
    ((htail M₀ le_rfl).1.comp_injective hf_inj)

private lemma lattice_duren_add_converse_split (L : Submodule ℤ E) [DiscreteTopology L]
    {c : L → ℝ} {a b C' : ℝ} {M₀ N : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : ∀ x, 0 ≤ c x) (hsum : Summable c) (hC' : 0 ≤ C')
    (hM₀ : 1 ≤ M₀) (hN : 1 ≤ N)
    (hbound : ∀ n : ℕ, M₀ ≤ n →
      ∑' x : {x : L // (n : ℝ) < ‖(x : E)‖}, c x.1 ≤ C' * (n : ℝ) ^ (a - b)) :
    ∑ x ∈ (finite_lattice_closedBall L N).toFinset, ‖(x : E)‖ ^ b * c x ≤
      (M₀ : ℝ) ^ b * (∑' x, c x) +
        (b / a) * (2 : ℝ) ^ (b - a) * C' * (N : ℝ) ^ a := by
  let _ : MeasurableSpace L := ⊤
  have _ : MeasurableSingletonClass L := ⟨fun _ ↦ trivial⟩
  have _ : Countable L := countable_of_discrete_submodule L
  have hb : 0 < b := ha.trans hab
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htail_real : ∀ t : ℝ, (M₀ : ℝ) ≤ t →
      ∫⁻ x in {x : L | t < ‖(x : E)‖}, ENNReal.ofReal (c x) ∂Measure.count ≤
        ENNReal.ofReal (((2 : ℝ) ^ (b - a) * C') * t ^ (a - b)) := by
    intro t ht
    set m : ℕ := Nat.floor t
    have hm_ge : M₀ ≤ m := Nat.le_floor ht
    have hm_ge1 : 1 ≤ m := hM₀.trans hm_ge
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
    have hm_le_t : (m : ℝ) ≤ t := Nat.floor_le (hM₀_pos.le.trans ht)
    have ht_le_2m : t ≤ 2 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      linarith [Nat.lt_floor_add_one t]
    have hset_eq : ∫⁻ x in {x : L | (m : ℝ) < ‖(x : E)‖},
          ENNReal.ofReal (c x) ∂Measure.count =
        ENNReal.ofReal (∑' x : {x : L // (m : ℝ) < ‖(x : E)‖}, c x.1) := by
      rw [lintegral_count_restrict_eq_tsum _ _ MeasurableSet.of_discrete, ← tsum_subtype,
        ENNReal.ofReal_tsum_of_nonneg (fun x : {x : L // (m : ℝ) < ‖(x : E)‖} ↦ hc x.1)
          (hsum.subtype (fun x : L ↦ (m : ℝ) < ‖(x : E)‖))]
      rfl
    calc ∫⁻ x in {x : L | t < ‖(x : E)‖}, ENNReal.ofReal (c x) ∂Measure.count
        ≤ ∫⁻ x in {x : L | (m : ℝ) < ‖(x : E)‖}, ENNReal.ofReal (c x) ∂Measure.count :=
          lintegral_mono_set fun _ hx ↦ Set.mem_ofPred_eq.mpr (hm_le_t.trans_lt hx)
      _ = ENNReal.ofReal (∑' x : {x : L // (m : ℝ) < ‖(x : E)‖}, c x.1) := hset_eq
      _ ≤ ENNReal.ofReal (C' * (m : ℝ) ^ (a - b)) := ENNReal.ofReal_le_ofReal (hbound m hm_ge)
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (b - a) * C') * t ^ (a - b)) := ENNReal.ofReal_le_ofReal <| by
          calc C' * (m : ℝ) ^ (a - b)
              ≤ C' * ((2 : ℝ) ^ (b - a) * t ^ (a - b)) := mul_le_mul_of_nonneg_left
                  (rpow_neg_two_mul_le hab hm_pos (hM₀_pos.trans_le ht) ht_le_2m) hC'
            _ = ((2 : ℝ) ^ (b - a) * C') * t ^ (a - b) := by ring
  have hstep := MeasureTheory.lintegral_duren_converse (μ := (Measure.count : Measure L))
    (r := fun x : L ↦ ‖(x : E)‖) (g := fun x : L ↦ ENNReal.ofReal (c x))
    (measurable_of_countable _) (fun x ↦ norm_nonneg (x : E))
    (measurable_of_countable _).aemeasurable ha hab
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) hC') hM₀_pos hN_pos htail_real
  have hlhs : ∫⁻ x in {x : L | ‖(x : E)‖ ≤ (N : ℝ)},
      ENNReal.ofReal (‖(x : E)‖ ^ b) * ENNReal.ofReal (c x) ∂Measure.count =
      ENNReal.ofReal (∑ x ∈ (finite_lattice_closedBall L N).toFinset, ‖(x : E)‖ ^ b * c x) := by
    rw [lintegral_count_finite_eq_sum (finite_lattice_closedBall L N),
      ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hc x)]
    exact Finset.sum_congr rfl fun x _ ↦
      (ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)).symm
  have htot : ∫⁻ x : L, ENNReal.ofReal (c x) ∂Measure.count = ENNReal.ofReal (∑' x, c x) := by
    rw [lintegral_count, ENNReal.ofReal_tsum_of_nonneg hc hsum]
  rw [hlhs, htot, ← ENNReal.ofReal_mul (Real.rpow_nonneg hM₀_pos.le _),
    ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hM₀_pos.le _) (tsum_nonneg hc))
      (by positivity),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (mul_nonneg (Real.rpow_nonneg hM₀_pos.le _) (tsum_nonneg hc)) (by positivity))] at hstep
  linarith

/-- Quantitative converse additive lattice Duren lemma for an arbitrary tail threshold
$N_0' \in \mathbb{N}$. -/
theorem lattice_duren_add_converse_general (L : Submodule ℤ E) [DiscreteTopology L]
    {c : L → ℝ} {a b C' : ℝ} {N₀' : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : ∀ x, 0 ≤ c x) (hsum : Summable c) (hC' : 0 ≤ C')
    (hbound : ∀ N : ℕ, max 1 N₀' ≤ N →
      ∑' x : {x : L // (N : ℝ) < ‖(x : E)‖}, c x.1 ≤ C' * (N : ℝ) ^ (a - b)) :
    ∀ N : ℕ, 1 ≤ N →
      ∑ x ∈ (finite_lattice_closedBall L N).toFinset, ‖(x : E)‖ ^ b * c x ≤
        ((max 1 N₀' : ℝ) ^ b * (∑' x, c x) +
          (b / a) * (2 : ℝ) ^ (b - a) * C') * (N : ℝ) ^ a := by
  intro N hN
  have h1 := lattice_duren_add_converse_split L (M₀ := max 1 N₀') ha hab hc hsum hC'
    (le_max_left 1 N₀') hN hbound
  have hcast : ((max 1 N₀' : ℕ) : ℝ) = max (1 : ℝ) (N₀' : ℝ) := by push_cast; rfl
  rw [hcast] at h1
  have hpow : (max (1 : ℝ) (N₀' : ℝ)) ^ b * (∑' x, c x) ≤
      (max (1 : ℝ) (N₀' : ℝ)) ^ b * (∑' x, c x) * (N : ℝ) ^ a :=
    le_mul_of_one_le_right
      (mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (tsum_nonneg hc))
      (Real.one_le_rpow (by exact_mod_cast hN) ha.le)
  linarith

/-- Refined converse additive lattice Duren lemma when the tail threshold satisfies $N_0' \le 1$,
giving coefficient $1$ on $\sum_{\lambda \in L} c_\lambda$. -/
theorem lattice_duren_add_converse_of_le_one (L : Submodule ℤ E) [DiscreteTopology L]
    {c : L → ℝ} {a b C' : ℝ} {N₀' : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : ∀ x, 0 ≤ c x) (hsum : Summable c) (hC' : 0 ≤ C')
    (hN₀' : N₀' ≤ 1)
    (hbound : ∀ N : ℕ, max 1 N₀' ≤ N →
      ∑' x : {x : L // (N : ℝ) < ‖(x : E)‖}, c x.1 ≤ C' * (N : ℝ) ^ (a - b)) :
    ∀ N : ℕ, 1 ≤ N →
      ∑ x ∈ (finite_lattice_closedBall L N).toFinset, ‖(x : E)‖ ^ b * c x ≤
        (∑' x, c x + (b / a) * (2 : ℝ) ^ (b - a) * C') * (N : ℝ) ^ a := by
  intro N hN
  have hmax : (max (1 : ℝ) (N₀' : ℝ)) = 1 := max_eq_left (by exact_mod_cast hN₀')
  simpa only [hmax, Real.one_rpow, one_mul] using
    lattice_duren_add_converse_general L ha hab hc hsum hC' hbound N hN

/-- Full asymptotic equivalence of the additive lattice Duren lemma on a discrete `ℤ`-submodule
$L \subset E$. -/
theorem lattice_duren_add_iff (L : Submodule ℤ E) [DiscreteTopology L]
    {c : L → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hc : ∀ x, 0 ≤ c x) :
    (∃ C ≥ 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      ∑ x ∈ (finite_lattice_closedBall L N).toFinset, ‖(x : E)‖ ^ b * c x ≤ C * (N : ℝ) ^ a) ↔
    (Summable c ∧ ∃ C' ≥ 0, ∃ N₀' : ℕ, ∀ N : ℕ, N₀' ≤ N → 1 ≤ N →
      ∑' x : {x : L // (N : ℝ) < ‖(x : E)‖}, c x.1 ≤ C' * (N : ℝ) ^ (a - b)) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  constructor
  · rintro ⟨C, hC, N₀, hbound⟩
    obtain ⟨hsum, htail⟩ := lattice_duren_add_forward_explicit L ha hab hc hC hbound
    exact ⟨hsum, ((2 : ℝ) ^ a * (b / (b - a))) * C, by positivity, max N₀ 1,
      fun N hN _ ↦ htail N hN⟩
  · rintro ⟨hsum, C', hC', N₀', hbound⟩
    refine ⟨(max 1 N₀' : ℝ) ^ b * (∑' x, c x) + (b / a) * (2 : ℝ) ^ (b - a) * C',
      add_nonneg (mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
        (tsum_nonneg hc)) (by positivity),
      1, fun N _ hN ↦ lattice_duren_add_converse_general L ha hab hc hsum hC'
        (fun n hn ↦ hbound n ((le_max_right 1 N₀').trans hn) ((le_max_left 1 N₀').trans hn)) N hN⟩

/-- Sharpness counterexample for the additive lattice Duren converse on
$\mathbb{Z} \subset \mathbb{R}$: for any $a < b$, any $N_0' \ge 2$, and any constant $K$, the
unit-coefficient bound $(\sum_{\lambda \in L} c_\lambda + K C') N^a$ fails at $N = N_0'$ for a
point mass at $N_0'$. -/
theorem lattice_duren_add_converse_counterexample {a b K : ℝ} {N₀' : ℕ}
    (hab : a < b) (hN₀' : 2 ≤ N₀') :
    let L : Submodule ℤ ℝ := Submodule.span ℤ {(1 : ℝ)}
    ∃ (_ : DiscreteTopology L) (c : L → ℝ),
      (∀ x, 0 ≤ c x) ∧ Summable c ∧
      (∀ N : ℕ, N₀' ≤ N → ∑' x : {x : L // (N : ℝ) < ‖(x : ℝ)‖}, c x.1 ≤ 1 * (N : ℝ) ^ (a - b)) ∧
      ¬ (∑ x ∈ (finite_lattice_closedBall L N₀').toFinset, ‖(x : ℝ)‖ ^ b * c x ≤
          (∑' x, c x + K * 1) * (N₀' : ℝ) ^ a) := by
  intro L
  have hdisc : DiscreteTopology L := by
    have hL : L = Submodule.span ℤ (Set.range (Module.Basis.singleton Unit ℝ)) := by simp [L]
    rw [hL]; infer_instance
  have hN₀'_mem : (N₀' : ℝ) ∈ L := by
    simpa only [zsmul_eq_mul, mul_one, Int.cast_natCast] using
      L.smul_mem (N₀' : ℤ) (Submodule.subset_span (Set.mem_singleton 1))
  let x₀ : L := ⟨(N₀' : ℝ), hN₀'_mem⟩
  have hdiff_pos : 0 < (N₀' : ℝ) ^ b - (N₀' : ℝ) ^ a :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N₀')) hab)
  set M : ℝ := (max K 0 * (N₀' : ℝ) ^ a + 1) / ((N₀' : ℝ) ^ b - (N₀' : ℝ) ^ a)
  have hM_pos : 0 < M := div_pos (by positivity) hdiff_pos
  let c : L → ℝ := fun x ↦ if x = x₀ then M else 0
  have hc_nn : ∀ x, 0 ≤ c x := fun x ↦ by by_cases hx : x = x₀ <;> simp [c, hx, hM_pos.le]
  have hc_sum : Summable c := summable_of_ne_finset_zero (s := {x₀}) fun x hx ↦ by
    simp only [Finset.mem_singleton] at hx; simp [c, hx]
  refine ⟨hdisc, c, hc_nn, hc_sum, ?_, ?_⟩
  · intro N hN
    have hzero : ∀ x : {x : L // (N : ℝ) < ‖(x : ℝ)‖}, c x.1 = 0 := fun x ↦ by
      have hne : x.1 ≠ x₀ := fun heq ↦ by
        have hx2 : (N : ℝ) < ‖(x.1 : ℝ)‖ := x.2
        rw [heq] at hx2
        have hlt : (N : ℝ) < (N₀' : ℝ) := by simpa [x₀] using hx2
        have hle : (N₀' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      simp [c, hne]
    rw [tsum_congr hzero, tsum_zero, one_mul]
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  · intro hle
    have hx₀_mem : x₀ ∈ (finite_lattice_closedBall L N₀').toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; simp [x₀]
    have hlhs : ∑ x ∈ (finite_lattice_closedBall L N₀').toFinset, ‖(x : ℝ)‖ ^ b * c x =
        (N₀' : ℝ) ^ b * M := by
      rw [Finset.sum_eq_single x₀ (fun x _ hne ↦ by simp [c, hne]) (fun h ↦ absurd hx₀_mem h)]
      simp [c, x₀]
    rw [hlhs, show ∑' x, c x = M by simp [c], mul_one] at hle
    have hK_le : K * (N₀' : ℝ) ^ a ≤ max K 0 * (N₀' : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hM_mul : ((N₀' : ℝ) ^ b - (N₀' : ℝ) ^ a) * M = max K 0 * (N₀' : ℝ) ^ a + 1 := by
      simp only [M]; field_simp [hdiff_pos.ne']
    nlinarith

end AdditiveLattice

/-! ### Multiplicative Lattice Duren Lemma -/

section MultiplicativeLattice

variable {d : ℕ}

/-- Real-cutoff orthant-split lattice region in `EuclideanSpace ℝ (Fin d)`. -/
def latticeDurenRegionReal {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (ε : Fin d → Bool) (X : Fin d → ℝ) : Set L :=
  {x : L | ∀ j, if ε j then X j < |(x : EuclideanSpace ℝ (Fin d)) j|
    else |(x : EuclideanSpace ℝ (Fin d)) j| ≤ X j}

/-- Integer-cutoff orthant-split lattice region in `EuclideanSpace ℝ (Fin d)`. -/
def latticeDurenRegion {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (ε : Fin d → Bool) (N : Fin d → ℕ) : Set L :=
  latticeDurenRegionReal ε (fun j ↦ (N j : ℝ))

/-- Multiplicative coordinate weight $\prod_{j : \neg\varepsilon_j} |\lambda_j|^{b_j}$ on a
lattice `L` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def latticeDurenWeight {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (b : Fin d → ℝ) (ε : Fin d → Bool) (x : L) : ℝ :=
  ∏ j : Fin d, if ε j then 1 else |(x : EuclideanSpace ℝ (Fin d)) j| ^ b j

@[simp]
lemma mem_latticeDurenRegionReal {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {ε : Fin d → Bool} {X : Fin d → ℝ} {x : L} :
    x ∈ latticeDurenRegionReal ε X ↔
      ∀ j, if ε j then X j < |(x : EuclideanSpace ℝ (Fin d)) j|
        else |(x : EuclideanSpace ℝ (Fin d)) j| ≤ X j := Iff.rfl

@[simp]
lemma mem_latticeDurenRegion {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {ε : Fin d → Bool} {N : Fin d → ℕ} {x : L} :
    x ∈ latticeDurenRegion ε N ↔
      ∀ j, if ε j then (N j : ℝ) < |(x : EuclideanSpace ℝ (Fin d)) j|
        else |(x : EuclideanSpace ℝ (Fin d)) j| ≤ (N j : ℝ) := Iff.rfl

lemma latticeDurenWeight_def {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (b : Fin d → ℝ) (ε : Fin d → Bool) (x : L) :
    latticeDurenWeight b ε x =
      ∏ j : Fin d, if ε j then 1 else |(x : EuclideanSpace ℝ (Fin d)) j| ^ b j := by
  unfold latticeDurenWeight; rfl

lemma latticeDurenWeight_nonneg {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (b : Fin d → ℝ) (ε : Fin d → Bool) (x : L) :
    0 ≤ latticeDurenWeight b ε x :=
  Finset.prod_nonneg fun j _ ↦ by
    cases ε j <;> [exact Real.rpow_nonneg (abs_nonneg _) _; exact zero_le_one]

private lemma latticeDurenWeight_update_false {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (b : Fin d → ℝ) (ε : Fin d → Bool) (k : Fin d) (x : L) :
    latticeDurenWeight b (Function.update ε k false) x =
      |(x : EuclideanSpace ℝ (Fin d)) k| ^ b k *
        latticeDurenWeight b (Function.update ε k true) x := by
  rw [latticeDurenWeight_def, latticeDurenWeight_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma durenBound_update_split (a b : Fin d → ℝ) (ε : Fin d → Bool) (k : Fin d)
    (v : Bool) (X : Fin d → ℝ) (t : ℝ) :
    MeasureTheory.durenBound a b (Function.update ε k v) (Function.update X k t) =
      t ^ (if v then a k - b k else a k) *
        ∏ j ∈ Finset.univ.erase k, X j ^ (if ε j then a j - b j else a j) := by
  rw [MeasureTheory.durenBound_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma durenNatBound_eq_durenBound (a b : Fin d → ℝ) (ε : Fin d → Bool) (N : Fin d → ℕ) :
    durenNatBound a b ε N = MeasureTheory.durenBound a b ε (fun j ↦ (N j : ℝ)) := by
  rw [durenNatBound_def, MeasureTheory.durenBound_def]

private lemma lattice_update_decide_false {S : Finset (Fin d)} {k : Fin d} (hk : k ∉ S) :
    Function.update (fun j ↦ decide (j ∈ S)) k false = fun j ↦ decide (j ∈ S) := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp [hk]
  · simp [Function.update_of_ne hjk]

private lemma lattice_update_decide_true {S : Finset (Fin d)} {k : Fin d} :
    Function.update (fun j ↦ decide (j ∈ S)) k true = fun j ↦ decide (j ∈ insert k S) := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private lemma lattice_filter_decide_eq (ε : Fin d → Bool) :
    (fun j ↦ decide (j ∈ Finset.univ.filter (fun j ↦ ε j = true))) = ε := by
  ext j; simp

private lemma lattice_region_split {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (ε : Fin d → Bool) (k : Fin d) (X : Fin d → ℝ) (t : ℝ) :
    ({x : L | |(x : EuclideanSpace ℝ (Fin d)) k| ≤ t} ∩
      {x : L | ∀ j ≠ k, if ε j then X j < |(x : EuclideanSpace ℝ (Fin d)) j|
        else |(x : EuclideanSpace ℝ (Fin d)) j| ≤ X j} =
      latticeDurenRegionReal (Function.update ε k false) (Function.update X k t)) ∧
    ({x : L | t < |(x : EuclideanSpace ℝ (Fin d)) k|} ∩
      {x : L | ∀ j ≠ k, if ε j then X j < |(x : EuclideanSpace ℝ (Fin d)) j|
        else |(x : EuclideanSpace ℝ (Fin d)) j| ≤ X j} =
      latticeDurenRegionReal (Function.update ε k true) (Function.update X k t)) := by
  have hmk : ∀ (v : Bool) (P : L → Prop),
      (∀ x, P x ↔ if v then t < |(x : EuclideanSpace ℝ (Fin d)) k|
        else |(x : EuclideanSpace ℝ (Fin d)) k| ≤ t) →
      {x : L | P x} ∩ {x : L | ∀ j ≠ k, if ε j then X j < |(x : EuclideanSpace ℝ (Fin d)) j|
        else |(x : EuclideanSpace ℝ (Fin d)) j| ≤ X j} =
      latticeDurenRegionReal (Function.update ε k v) (Function.update X k t) := by
    intro v P hP
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_latticeDurenRegionReal, hP]
    exact ⟨fun ⟨hk, ho⟩ j ↦ by
        by_cases h : j = k
        · subst h; simpa using hk
        · simpa [Function.update_of_ne h] using ho j h,
      fun h ↦ ⟨by simpa using h k, fun j hj ↦ by simpa [Function.update_of_ne hj] using h j⟩⟩
  exact ⟨hmk false _ fun _ ↦ by simp, hmk true _ fun _ ↦ by simp⟩

private lemma lattice_lintegral_restrict_split (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [MeasurableSpace L] [DiscreteMeasurableSpace L]
    (b : Fin d → ℝ) (ε : Fin d → Bool) (k : Fin d) (c : L → ℝ) (X : Fin d → ℝ) (t : ℝ) :
    let other : Set L := {x | ∀ j ≠ k, if ε j then X j < |(x : EuclideanSpace ℝ (Fin d)) j|
      else |(x : EuclideanSpace ℝ (Fin d)) j| ≤ X j}
    let μ : Measure L := Measure.count.restrict other
    let g : L → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (latticeDurenWeight b (Function.update ε k true) x * c x)
    (∫⁻ x in {x : L | |(x : EuclideanSpace ℝ (Fin d)) k| ≤ t},
        ENNReal.ofReal (|(x : EuclideanSpace ℝ (Fin d)) k| ^ b k) * g x ∂μ =
      ∑' x : L, ENNReal.ofReal
        ((latticeDurenRegionReal (Function.update ε k false) (Function.update X k t)).indicator
          (fun x ↦ latticeDurenWeight b (Function.update ε k false) x * c x) x)) ∧
    (∫⁻ x in {x : L | t < |(x : EuclideanSpace ℝ (Fin d)) k|}, g x ∂μ =
      ∑' x : L, ENNReal.ofReal
        ((latticeDurenRegionReal (Function.update ε k true) (Function.update X k t)).indicator
          (fun x ↦ latticeDurenWeight b (Function.update ε k true) x * c x) x)) := by
  intro other μ g
  constructor
  · simp only [μ]
    rw [Measure.restrict_restrict MeasurableSet.of_discrete, (lattice_region_split ε k X t).1,
      lintegral_count_restrict_eq_tsum _ _ MeasurableSet.of_discrete]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ latticeDurenRegionReal (Function.update ε k false) (Function.update X k t)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, latticeDurenWeight_update_false,
        mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  · simp only [μ]
    rw [Measure.restrict_restrict MeasurableSet.of_discrete, (lattice_region_split ε k X t).2,
      lintegral_count_restrict_eq_tsum _ _ MeasurableSet.of_discrete]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ latticeDurenRegionReal (Function.update ε k true) (Function.update X k t)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]

private lemma durenBound_update_self_split (a b : Fin d → ℝ) (ε : Fin d → Bool) (k : Fin d)
    (v : Bool) (X : Fin d → ℝ) :
    MeasureTheory.durenBound a b (Function.update ε k v) X =
      X k ^ (if v then a k - b k else a k) *
        ∏ j ∈ Finset.univ.erase k, X j ^ (if ε j then a j - b j else a j) := by
  simpa only [Function.update_eq_self] using durenBound_update_split a b ε k v X (X k)

private lemma lattice_mult_transfer {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {c : L → ℝ} {b : Fin d → ℝ} {ε : Fin d → Bool} {S₁ S₂ : Set L} {B₁ B₂ : ℝ}
    (hc : ∀ x, 0 ≤ c x) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hsub : ∀ x, c x ≠ 0 → x ∈ S₁ → x ∈ S₂) (hB : B₂ ≤ B₁)
    (h2 : Summable (S₂.indicator fun x ↦ latticeDurenWeight b ε x * c x) ∧
      ∑' x, S₂.indicator (fun x ↦ latticeDurenWeight b ε x * c x) x ≤ B₂) :
    Summable (S₁.indicator fun x ↦ latticeDurenWeight b ε x * c x) ∧
      ∑' x, S₁.indicator (fun x ↦ latticeDurenWeight b ε x * c x) x ≤ B₁ := by
  have hnn : ∀ x, 0 ≤ latticeDurenWeight b ε x * c x :=
    fun x ↦ mul_nonneg (latticeDurenWeight_nonneg _ _ x) (hc x)
  rw [summable_and_tsum_le_iff_ennreal_lat (lattice_indicator_nonneg _ hnn) hB₁]
  have h2' := (summable_and_tsum_le_iff_ennreal_lat (lattice_indicator_nonneg _ hnn) hB₂).mp h2
  refine (tsum_le_tsum fun x ↦ ?_).trans (h2'.trans (ENNReal.ofReal_le_ofReal hB))
  by_cases hcx : c x = 0
  · by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;> simp [h1, h2, hcx]
  · by_cases hx : x ∈ S₁
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub x hcx hx)]
    · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]; exact bot_le

private lemma lattice_duren_mult_step_forward (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] {c : L → ℝ} {a b : Fin d → ℝ} {C : ℝ} {N₀ : ℕ}
    {ε : Fin d → Bool} (k : Fin d)
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ x, 0 ≤ c x) (hC : 0 ≤ C)
    (hbound : ∀ N : Fin d → ℕ, (∀ j, max 1 N₀ ≤ N j) →
      Summable ((latticeDurenRegion (Function.update ε k false) N).indicator
        (fun x ↦ latticeDurenWeight b (Function.update ε k false) x * c x)) ∧
      ∑' x, (latticeDurenRegion (Function.update ε k false) N).indicator
        (fun x ↦ latticeDurenWeight b (Function.update ε k false) x * c x) x ≤
          C * durenNatBound a b (Function.update ε k false) N) :
    ∀ N : Fin d → ℕ, (∀ j, max 1 N₀ ≤ N j) →
      Summable ((latticeDurenRegion (Function.update ε k true) N).indicator
        (fun x ↦ latticeDurenWeight b (Function.update ε k true) x * c x)) ∧
      ∑' x, (latticeDurenRegion (Function.update ε k true) N).indicator
        (fun x ↦ latticeDurenWeight b (Function.update ε k true) x * c x) x ≤
          ((2 : ℝ) ^ a k * (b k / (b k - a k))) * C *
            durenNatBound a b (Function.update ε k true) N := by
  let _ : MeasurableSpace L := ⊤
  have _ : DiscreteMeasurableSpace L := ⟨fun _ ↦ trivial⟩
  have _ : Countable L := countable_of_discrete_submodule L
  intro N hN
  have hb : 0 < b k := (ha k).trans (hab k)
  have hba : 0 < b k - a k := sub_pos.mpr (hab k)
  set M₀ : ℕ := max 1 N₀
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left 1 N₀
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
  set XN : Fin d → ℝ := fun j ↦ (N j : ℝ)
  set P_other : ℝ := ∏ j ∈ Finset.univ.erase k, XN j ^ (if ε j then a j - b j else a j)
  have hP_nn : 0 ≤ P_other := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  let other : Set L := {x | ∀ j ≠ k, if ε j then XN j < |(x : EuclideanSpace ℝ (Fin d)) j|
    else |(x : EuclideanSpace ℝ (Fin d)) j| ≤ XN j}
  let μ : Measure L := Measure.count.restrict other
  let g : L → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (latticeDurenWeight b (Function.update ε k true) x * c x)
  have hlint_bound : ∀ t : ℝ, (M₀ : ℝ) ≤ t →
      ∫⁻ x in {x : L | |(x : EuclideanSpace ℝ (Fin d)) k| ≤ t},
          ENNReal.ofReal (|(x : EuclideanSpace ℝ (Fin d)) k| ^ b k) * g x ∂μ ≤
        ENNReal.ofReal (((2 : ℝ) ^ a k * (C * P_other)) * t ^ a k) := by
    intro t ht
    set m : ℕ := Nat.floor t + 1
    have ht_ge1 : (1 : ℝ) ≤ t := (by exact_mod_cast hM₀_ge1 : (1 : ℝ) ≤ (M₀ : ℝ)).trans ht
    have hm_le_2t : (m : ℝ) ≤ 2 * t := by
      have hfl : (Nat.floor t : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht_ge1)
      push_cast [m]; linarith
    have hNm : ∀ j, M₀ ≤ Function.update N k m j := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa using (Nat.le_floor ht).trans (Nat.le_succ _)
      · simpa [Function.update_of_ne hjk] using hN j
    have h1 := (summable_and_tsum_le_iff_ennreal_lat
      (lattice_indicator_nonneg _ fun x ↦ mul_nonneg (latticeDurenWeight_nonneg _ _ x) (hc x))
      (mul_nonneg hC (durenNatBound_nonneg _ _ _ _))).mp (hbound _ hNm)
    have hupd_cast : (fun j ↦ (Function.update N k m j : ℝ)) = Function.update XN k (m : ℝ) := by
      ext j; by_cases hjk : j = k
      · subst hjk; simp [XN]
      · simp [XN, Function.update_of_ne hjk]
    rw [durenNatBound_eq_durenBound, hupd_cast, durenBound_update_split] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    have hrew := (lattice_lintegral_restrict_split L b ε k c XN (m : ℝ)).1
    rw [← hupd_cast] at hrew
    calc ∫⁻ x in {x : L | |(x : EuclideanSpace ℝ (Fin d)) k| ≤ t},
            ENNReal.ofReal (|(x : EuclideanSpace ℝ (Fin d)) k| ^ b k) * g x ∂μ
        ≤ ∫⁻ x in {x : L | |(x : EuclideanSpace ℝ (Fin d)) k| ≤ (m : ℝ)},
            ENNReal.ofReal (|(x : EuclideanSpace ℝ (Fin d)) k| ^ b k) * g x ∂μ :=
          lintegral_mono_set fun _ hx ↦
            Set.mem_ofPred_eq.mpr (hx.trans (by exact_mod_cast (Nat.lt_floor_add_one t).le))
      _ = ∑' x : L, ENNReal.ofReal
            ((latticeDurenRegion (Function.update ε k false) (Function.update N k m)).indicator
              (fun x ↦ latticeDurenWeight b (Function.update ε k false) x * c x) x) := hrew
      _ ≤ ENNReal.ofReal (C * ((m : ℝ) ^ a k * P_other)) := h1
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ a k * (C * P_other)) * t ^ a k) :=
          ENNReal.ofReal_le_ofReal <| by
            calc C * ((m : ℝ) ^ a k * P_other) = (C * P_other) * (m : ℝ) ^ a k := by ring
              _ ≤ (C * P_other) * (2 * t) ^ a k := mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le_2t (ha k).le) (mul_nonneg hC hP_nn)
              _ = ((2 : ℝ) ^ a k * (C * P_other)) * t ^ a k := by
                    rw [Real.mul_rpow zero_le_two (zero_le_one.trans ht_ge1)]; ring
  have hstep := MeasureTheory.lintegral_duren_forward (μ := μ)
    (r := fun x : L ↦ |(x : EuclideanSpace ℝ (Fin d)) k|) (g := g)
    (measurable_of_countable _) (measurable_of_countable _).aemeasurable (ha k) (hab k)
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (mul_nonneg hC hP_nn))
    (hM₀_pos.trans_le (by exact_mod_cast hN k : (M₀ : ℝ) ≤ (N k : ℝ)))
    (by exact_mod_cast hN k) hlint_bound
  have hlhs_eq : ∫⁻ x in {x : L | (N k : ℝ) < |(x : EuclideanSpace ℝ (Fin d)) k|}, g x ∂μ =
      ∑' x : L, ENNReal.ofReal ((latticeDurenRegion (Function.update ε k true) N).indicator
        (fun x ↦ latticeDurenWeight b (Function.update ε k true) x * c x) x) := by
    simpa only [Function.update_eq_self, latticeDurenRegion, XN] using
      (lattice_lintegral_restrict_split L b ε k c XN (XN k)).2
  have hbd_out : durenNatBound a b (Function.update ε k true) N =
      (N k : ℝ) ^ (a k - b k) * P_other := by
    rw [durenNatBound_eq_durenBound]
    simpa only [↓reduceIte] using durenBound_update_self_split a b ε k true XN
  rw [summable_and_tsum_le_iff_ennreal_lat
    (lattice_indicator_nonneg _ fun x ↦ mul_nonneg (latticeDurenWeight_nonneg _ _ x) (hc x))
    (mul_nonneg (mul_nonneg (by positivity) hC) (durenNatBound_nonneg _ _ _ _)),
    ← hlhs_eq, hbd_out]
  exact hstep.trans_eq (by congr 1; ring)

/-- Unconditional multidimensional multiplicative forward transfer on any discrete `ℤ`-submodule
`L ⊆ EuclideanSpace ℝ (Fin d)` from the all-inner signature `fun _ ↦ false` to every signature
`ε : Fin d → Bool` at any threshold $N_0 \in \mathbb{N}$. -/
theorem lattice_duren_mult_forward (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L]
    {c : L → ℝ} {a b : Fin d → ℝ} {C : ℝ} {N₀ : ℕ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ x, 0 ≤ c x) (hC : 0 ≤ C)
    (hbound : ∀ N : Fin d → ℕ, (∀ j, max 1 N₀ ≤ N j) →
      Summable ((latticeDurenRegion (fun _ ↦ false) N).indicator
        (fun x ↦ latticeDurenWeight b (fun _ ↦ false) x * c x)) ∧
      ∑' x, (latticeDurenRegion (fun _ ↦ false) N).indicator
        (fun x ↦ latticeDurenWeight b (fun _ ↦ false) x * c x) x ≤
          C * durenNatBound a b (fun _ ↦ false) N)
    (ε : Fin d → Bool) :
    ∀ N : Fin d → ℕ, (∀ j, max 1 N₀ ≤ N j) →
      Summable ((latticeDurenRegion ε N).indicator (fun x ↦ latticeDurenWeight b ε x * c x)) ∧
      ∑' x, (latticeDurenRegion ε N).indicator (fun x ↦ latticeDurenWeight b ε x * c x) x ≤
        (∏ j, if ε j then (2 : ℝ) ^ a j * (b j / (b j - a j)) else 1) * C *
          durenNatBound a b ε N := by
  have haux : ∀ S : Finset (Fin d), ∀ N : Fin d → ℕ, (∀ j, max 1 N₀ ≤ N j) →
      Summable ((latticeDurenRegion (fun j ↦ decide (j ∈ S)) N).indicator
        (fun x ↦ latticeDurenWeight b (fun j ↦ decide (j ∈ S)) x * c x)) ∧
      ∑' x, (latticeDurenRegion (fun j ↦ decide (j ∈ S)) N).indicator
        (fun x ↦ latticeDurenWeight b (fun j ↦ decide (j ∈ S)) x * c x) x ≤
          (∏ j ∈ S, (2 : ℝ) ^ a j * (b j / (b j - a j))) * C *
            durenNatBound a b (fun j ↦ decide (j ∈ S)) N := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hbound
    | @insert k S hk ih =>
      have hC_ih : 0 ≤ (∏ j ∈ S, (2 : ℝ) ^ a j * (b j / (b j - a j))) * C :=
        mul_nonneg (Finset.prod_nonneg fun j _ ↦
          mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (div_nonneg ((ha j).trans (hab j)).le (sub_pos.mpr (hab j)).le)) hC
      intro N hN
      have h := lattice_duren_mult_step_forward L (ε := fun j ↦ decide (j ∈ S)) k ha hab hc
        hC_ih (by simpa only [lattice_update_decide_false hk] using ih) N hN
      rw [lattice_update_decide_true] at h
      rw [Finset.prod_insert hk]
      simpa only [mul_assoc] using h
  simpa only [lattice_filter_decide_eq ε, Finset.prod_filter] using
    haux (Finset.univ.filter (fun j ↦ ε j = true))

private lemma lattice_duren_mult_real_step (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] {c : L → ℝ} {a b : Fin d → ℝ} {ε : Fin d → Bool} (k : Fin d)
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ x, 0 ≤ c x) :
    (∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      Summable ((latticeDurenRegionReal (Function.update ε k false) X).indicator
        (fun x ↦ latticeDurenWeight b (Function.update ε k false) x * c x)) ∧
      ∑' x, (latticeDurenRegionReal (Function.update ε k false) X).indicator
        (fun x ↦ latticeDurenWeight b (Function.update ε k false) x * c x) x ≤
          C * MeasureTheory.durenBound a b (Function.update ε k false) X) ↔
    (∃ C' ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      Summable ((latticeDurenRegionReal (Function.update ε k true) X).indicator
        (fun x ↦ latticeDurenWeight b (Function.update ε k true) x * c x)) ∧
      ∑' x, (latticeDurenRegionReal (Function.update ε k true) X).indicator
        (fun x ↦ latticeDurenWeight b (Function.update ε k true) x * c x) x ≤
          C' * MeasureTheory.durenBound a b (Function.update ε k true) X) := by
  let _ : MeasurableSpace L := ⊤
  have _ : DiscreteMeasurableSpace L := ⟨fun _ ↦ trivial⟩
  have _ : Countable L := countable_of_discrete_submodule L
  have hb : 0 < b k := (ha k).trans (hab k)
  have hba : 0 < b k - a k := sub_pos.mpr (hab k)
  constructor
  · rintro ⟨C, hC, hbound⟩
    have hK_nn : 0 ≤ (b k / (b k - a k)) * C := mul_nonneg (div_nonneg hb.le hba.le) hC
    refine ⟨(b k / (b k - a k)) * C, hK_nn, fun X hX ↦ ?_⟩
    set P_other : ℝ := ∏ j ∈ Finset.univ.erase k, X j ^ (if ε j then a j - b j else a j)
    have hP_nn : 0 ≤ P_other := Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hX j).le _
    let μ : Measure L := Measure.count.restrict
      {x | ∀ j ≠ k, if ε j then X j < |(x : EuclideanSpace ℝ (Fin d)) j|
        else |(x : EuclideanSpace ℝ (Fin d)) j| ≤ X j}
    let g : L → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (latticeDurenWeight b (Function.update ε k true) x * c x)
    have hstep := MeasureTheory.lintegral_duren_forward (μ := μ)
      (r := fun x : L ↦ |(x : EuclideanSpace ℝ (Fin d)) k|) (g := g)
      (measurable_of_countable _) (measurable_of_countable _).aemeasurable (ha k) (hab k)
      (mul_nonneg hC hP_nn) (hX k) le_rfl fun t ht ↦ by
        have hXt : ∀ j, 0 < Function.update X k t j := fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simpa using (hX j).trans_le ht
          · simpa [Function.update_of_ne hjk] using hX j
        have h1 := (summable_and_tsum_le_iff_ennreal_lat
          (lattice_indicator_nonneg _ fun x ↦ mul_nonneg (latticeDurenWeight_nonneg _ _ x) (hc x))
          (mul_nonneg hC (MeasureTheory.durenBound_nonneg _ _ _ fun j ↦ (hXt j).le))).mp
            (hbound _ hXt)
        rw [durenBound_update_split] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rw [(lattice_lintegral_restrict_split L b ε k c X t).1]
        exact h1.trans_eq (by congr 1; ring)
    have hlhs_eq := (lattice_lintegral_restrict_split L b ε k c X (X k)).2
    rw [Function.update_eq_self] at hlhs_eq
    have hbd_out : MeasureTheory.durenBound a b (Function.update ε k true) X =
        X k ^ (a k - b k) * P_other := by
      simpa only [↓reduceIte] using durenBound_update_self_split a b ε k true X
    rw [summable_and_tsum_le_iff_ennreal_lat
      (lattice_indicator_nonneg _ fun x ↦ mul_nonneg (latticeDurenWeight_nonneg _ _ x) (hc x))
      (mul_nonneg hK_nn (MeasureTheory.durenBound_nonneg _ _ _ fun j ↦ (hX j).le)),
      ← hlhs_eq, hbd_out]
    exact hstep.trans_eq (by congr 1; ring)
  · rintro ⟨C', hC', hbound⟩
    have hK'_nn : 0 ≤ (b k / a k) * C' := mul_nonneg (div_nonneg hb.le (ha k).le) hC'
    refine ⟨(b k / a k) * C', hK'_nn, fun X hX ↦ ?_⟩
    set P_other : ℝ := ∏ j ∈ Finset.univ.erase k, X j ^ (if ε j then a j - b j else a j)
    have hP_nn : 0 ≤ P_other := Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hX j).le _
    let μ : Measure L := Measure.count.restrict
      {x | ∀ j ≠ k, if ε j then X j < |(x : EuclideanSpace ℝ (Fin d)) j|
        else |(x : EuclideanSpace ℝ (Fin d)) j| ≤ X j}
    let g : L → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (latticeDurenWeight b (Function.update ε k true) x * c x)
    have hstep := MeasureTheory.lintegral_duren_converse_zero (μ := μ)
      (r := fun x : L ↦ |(x : EuclideanSpace ℝ (Fin d)) k|) (g := g)
      (measurable_of_countable _) (fun _ ↦ abs_nonneg _)
      (measurable_of_countable _).aemeasurable (ha k) (hab k)
      (mul_nonneg hC' hP_nn) (hX k) fun t ht ↦ by
        have hXt : ∀ j, 0 < Function.update X k t j := fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simpa using ht
          · simpa [Function.update_of_ne hjk] using hX j
        have h1 := (summable_and_tsum_le_iff_ennreal_lat
          (lattice_indicator_nonneg _ fun x ↦ mul_nonneg (latticeDurenWeight_nonneg _ _ x) (hc x))
          (mul_nonneg hC' (MeasureTheory.durenBound_nonneg _ _ _ fun j ↦ (hXt j).le))).mp
            (hbound _ hXt)
        rw [durenBound_update_split] at h1; simp only [↓reduceIte] at h1
        rw [(lattice_lintegral_restrict_split L b ε k c X t).2]
        exact h1.trans_eq (by congr 1; ring)
    have hlhs_eq := (lattice_lintegral_restrict_split L b ε k c X (X k)).1
    rw [Function.update_eq_self] at hlhs_eq
    have hbd_in : MeasureTheory.durenBound a b (Function.update ε k false) X =
        X k ^ a k * P_other := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using durenBound_update_self_split a b ε k false X
    rw [summable_and_tsum_le_iff_ennreal_lat
      (lattice_indicator_nonneg _ fun x ↦ mul_nonneg (latticeDurenWeight_nonneg _ _ x) (hc x))
      (mul_nonneg hK'_nn (MeasureTheory.durenBound_nonneg _ _ _ fun j ↦ (hX j).le)),
      ← hlhs_eq, hbd_in]
    exact hstep.trans_eq (by congr 1; ring)

private lemma lattice_duren_mult_real_iff (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] {c : L → ℝ} {a b : Fin d → ℝ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ x, 0 ≤ c x)
    (ε₁ ε₂ : Fin d → Bool) :
    (∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      Summable ((latticeDurenRegionReal ε₁ X).indicator
        (fun x ↦ latticeDurenWeight b ε₁ x * c x)) ∧
      ∑' x, (latticeDurenRegionReal ε₁ X).indicator
        (fun x ↦ latticeDurenWeight b ε₁ x * c x) x ≤
          C * MeasureTheory.durenBound a b ε₁ X) ↔
    (∃ C' ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      Summable ((latticeDurenRegionReal ε₂ X).indicator
        (fun x ↦ latticeDurenWeight b ε₂ x * c x)) ∧
      ∑' x, (latticeDurenRegionReal ε₂ X).indicator
        (fun x ↦ latticeDurenWeight b ε₂ x * c x) x ≤
          C' * MeasureTheory.durenBound a b ε₂ X) := by
  let P : (Fin d → Bool) → Prop := fun ε ↦
    ∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      Summable ((latticeDurenRegionReal ε X).indicator (fun x ↦ latticeDurenWeight b ε x * c x)) ∧
      ∑' x, (latticeDurenRegionReal ε X).indicator (fun x ↦ latticeDurenWeight b ε x * c x) x ≤
        C * MeasureTheory.durenBound a b ε X
  change P ε₁ ↔ P ε₂
  have hto_false : ∀ ε, P (fun _ ↦ false) ↔ P ε := fun ε ↦ by
    have haux : ∀ S : Finset (Fin d), P (fun _ ↦ false) ↔ P (fun j ↦ decide (j ∈ S)) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp [P]
      | @insert k S hk ih =>
        have hstep := lattice_duren_mult_real_step L (c := c) (a := a) (b := b)
          (ε := fun j ↦ decide (j ∈ S)) k ha hab hc
        rw [lattice_update_decide_false hk, lattice_update_decide_true] at hstep
        exact ih.trans hstep
    simpa only [lattice_filter_decide_eq ε] using haux (Finset.univ.filter (fun j ↦ ε j = true))
  exact (hto_false ε₁).symm.trans (hto_false ε₂)

/-- Full $2^d$ equivalence of all orthant-split multiplicative lattice Duren estimates at threshold
$N_0 \ge 1$ under the coordinate-slab support hypothesis
`∀ x : L, c x ≠ 0 → ∀ j, (N₀ : ℝ) < |(x : EuclideanSpace ℝ (Fin d)) j|`. -/
theorem lattice_duren_mult_iff_of_slab (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] {c : L → ℝ} {a b : Fin d → ℝ} {N₀ : ℕ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ x, 0 ≤ c x) (hN₀ : 1 ≤ N₀)
    (hslab : ∀ x : L, c x ≠ 0 → ∀ j, (N₀ : ℝ) < |(x : EuclideanSpace ℝ (Fin d)) j|)
    (ε₁ ε₂ : Fin d → Bool) :
    (∃ C ≥ 0, ∀ N : Fin d → ℕ, (∀ j, N₀ ≤ N j) →
      Summable ((latticeDurenRegion ε₁ N).indicator (fun x ↦ latticeDurenWeight b ε₁ x * c x)) ∧
      ∑' x, (latticeDurenRegion ε₁ N).indicator (fun x ↦ latticeDurenWeight b ε₁ x * c x) x ≤
        C * durenNatBound a b ε₁ N) ↔
    (∃ C' ≥ 0, ∀ N : Fin d → ℕ, (∀ j, N₀ ≤ N j) →
      Summable ((latticeDurenRegion ε₂ N).indicator (fun x ↦ latticeDurenWeight b ε₂ x * c x)) ∧
      ∑' x, (latticeDurenRegion ε₂ N).indicator (fun x ↦ latticeDurenWeight b ε₂ x * c x) x ≤
        C' * durenNatBound a b ε₂ N) := by
  have hN₀_real : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hext : ∀ ε : Fin d → Bool,
      (∃ C ≥ 0, ∀ N : Fin d → ℕ, (∀ j, N₀ ≤ N j) →
        Summable ((latticeDurenRegion ε N).indicator (fun x ↦ latticeDurenWeight b ε x * c x)) ∧
        ∑' x, (latticeDurenRegion ε N).indicator (fun x ↦ latticeDurenWeight b ε x * c x) x ≤
          C * durenNatBound a b ε N) ↔
      (∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
        Summable ((latticeDurenRegionReal ε X).indicator (fun x ↦ latticeDurenWeight b ε x * c x)) ∧
        ∑' x, (latticeDurenRegionReal ε X).indicator (fun x ↦ latticeDurenWeight b ε x * c x) x ≤
          C * MeasureTheory.durenBound a b ε X) := by
    intro ε
    constructor
    · rintro ⟨C, hC, hbound⟩
      set K : ℝ := ∏ j : Fin d, if ε j then (2 : ℝ) ^ (b j - a j) else (2 : ℝ) ^ a j
      have hK_nn : 0 ≤ K := Finset.prod_nonneg fun j _ ↦ by
        cases ε j <;> exact Real.rpow_nonneg zero_le_two _
      refine ⟨K * C, mul_nonneg hK_nn hC, fun X hX ↦ ?_⟩
      by_cases hex : ∃ j, ε j = false ∧ X j ≤ (N₀ : ℝ)
      · rcases hex with ⟨j₀, hj₀, hle⟩
        have hzero : ∀ x : L, (latticeDurenRegionReal ε X).indicator
            (fun x ↦ latticeDurenWeight b ε x * c x) x = 0 := fun x ↦ by
          by_cases hx : x ∈ latticeDurenRegionReal ε X
          · by_cases hcx : c x = 0
            · simp [Set.indicator_of_mem hx, hcx]
            · exfalso
              have h1 : |(x : EuclideanSpace ℝ (Fin d)) j₀| ≤ X j₀ := by simpa [hj₀] using hx j₀
              linarith [hslab x hcx j₀]
          · simp [Set.indicator_of_notMem hx]
        refine ⟨summable_zero.congr fun x ↦ (hzero x).symm, ?_⟩
        rw [tsum_congr hzero, tsum_zero]
        exact mul_nonneg (mul_nonneg hK_nn hC)
          (MeasureTheory.durenBound_nonneg _ _ _ fun j ↦ (hX j).le)
      · push Not at hex
        set M : Fin d → ℕ := fun j ↦ if ε j then max N₀ (Nat.floor (X j)) else Nat.ceil (X j)
        have hM : ∀ j, N₀ ≤ M j := fun j ↦ by
          cases hεj : ε j
          · simp only [M, hεj, Bool.false_eq_true, ↓reduceIte]
            exact_mod_cast (hex j hεj).le.trans (Nat.le_ceil (X j))
          · simp only [M, hεj, ↓reduceIte]; exact le_max_left _ _
        have hcomp : durenNatBound a b ε M ≤ K * MeasureTheory.durenBound a b ε X := by
          dsimp only [K]
          rw [durenNatBound_def, MeasureTheory.durenBound_def, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀
            (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun j _ ↦ ?_
          cases hεj : ε j
          · simp only [Bool.false_eq_true, ↓reduceIte, M, hεj]
            have hX_gt1 : (1 : ℝ) < X j := hN₀_real.trans_lt (hex j hεj)
            calc (Nat.ceil (X j) : ℝ) ^ a j
                ≤ (2 * X j) ^ a j := Real.rpow_le_rpow (Nat.cast_nonneg _)
                  (by linarith [Nat.ceil_lt_add_one (hX j).le]) (ha j).le
              _ = (2 : ℝ) ^ a j * (X j) ^ a j := Real.mul_rpow zero_le_two (hX j).le
          · simp only [↓reduceIte, M, hεj]
            have hM_pos : (0 : ℝ) < ((max N₀ (Nat.floor (X j)) : ℕ) : ℝ) := by
              exact_mod_cast (hN₀.trans (le_max_left _ _))
            have hX_le_2M : X j ≤ 2 * ((max N₀ (Nat.floor (X j)) : ℕ) : ℝ) := by
              rcases le_or_gt (1 : ℝ) (X j) with hge1 | hlt1
              · have h1le : (1 : ℝ) ≤ (Nat.floor (X j) : ℝ) := by
                  exact_mod_cast Nat.le_floor (by exact_mod_cast hge1)
                have hle : (Nat.floor (X j) : ℝ) ≤ ((max N₀ (Nat.floor (X j)) : ℕ) : ℝ) := by
                  exact_mod_cast le_max_right N₀ (Nat.floor (X j))
                linarith [Nat.lt_floor_add_one (X j)]
              · have h1le : (1 : ℝ) ≤ ((max N₀ (Nat.floor (X j)) : ℕ) : ℝ) := by
                  exact_mod_cast (hN₀.trans (le_max_left _ _))
                linarith
            exact rpow_neg_two_mul_le (hab j) hM_pos (hX j) hX_le_2M
        exact lattice_mult_transfer hc
          (mul_nonneg (mul_nonneg hK_nn hC)
            (MeasureTheory.durenBound_nonneg _ _ _ fun j ↦ (hX j).le))
          (mul_nonneg hC (durenNatBound_nonneg _ _ _ _))
          (fun x hcx hx j ↦ by
            cases hεj : ε j
            · simp only [Bool.false_eq_true, ↓reduceIte, M, hεj]
              exact (by simpa [hεj] using hx j : |(x : EuclideanSpace ℝ (Fin d)) j| ≤ X j).trans
                (Nat.le_ceil (X j))
            · simp only [↓reduceIte, M, hεj, Nat.cast_max, max_lt_iff]
              exact ⟨hslab x hcx j, (Nat.floor_le (hX j).le).trans_lt
                (by simpa [hεj] using hx j)⟩)
          (by calc C * durenNatBound a b ε M ≤ C * (K * MeasureTheory.durenBound a b ε X) :=
                mul_le_mul_of_nonneg_left hcomp hC
            _ = K * C * MeasureTheory.durenBound a b ε X := by ring)
          (hbound M hM)
    · rintro ⟨C, hC, hbound⟩
      refine ⟨C, hC, fun N hN ↦ ?_⟩
      rw [durenNatBound_eq_durenBound]
      exact hbound (fun j ↦ (N j : ℝ)) fun j ↦ by exact_mod_cast (hN₀.trans (hN j))
  exact (hext ε₁).trans
    ((lattice_duren_mult_real_iff L ha hab hc ε₁ ε₂).trans (hext ε₂).symm)

/-- Full $2^d$ equivalence of all orthant-split multiplicative lattice Duren estimates with
$(N_j + 1)$ scaling under a uniform coordinate lower bound
`∀ x : L, c x ≠ 0 → ∀ j, δ ≤ |(x : EuclideanSpace ℝ (Fin d)) j|` for some $\delta > 0$. -/
theorem lattice_duren_mult_iff_of_coord_lower_bound (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] {c : L → ℝ} {a b : Fin d → ℝ} {δ : ℝ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ x, 0 ≤ c x) (hδ : 0 < δ)
    (hcoord : ∀ x : L, c x ≠ 0 → ∀ j, δ ≤ |(x : EuclideanSpace ℝ (Fin d)) j|)
    (ε₁ ε₂ : Fin d → Bool) :
    (∃ C ≥ 0, ∀ N : Fin d → ℕ,
      Summable ((latticeDurenRegion ε₁ N).indicator (fun x ↦ latticeDurenWeight b ε₁ x * c x)) ∧
      ∑' x, (latticeDurenRegion ε₁ N).indicator (fun x ↦ latticeDurenWeight b ε₁ x * c x) x ≤
        C * durenNatSuccBound a b ε₁ N) ↔
    (∃ C' ≥ 0, ∀ N : Fin d → ℕ,
      Summable ((latticeDurenRegion ε₂ N).indicator (fun x ↦ latticeDurenWeight b ε₂ x * c x)) ∧
      ∑' x, (latticeDurenRegion ε₂ N).indicator (fun x ↦ latticeDurenWeight b ε₂ x * c x) x ≤
        C' * durenNatSuccBound a b ε₂ N) := by
  have hext : ∀ ε : Fin d → Bool,
      (∃ C ≥ 0, ∀ N : Fin d → ℕ,
        Summable ((latticeDurenRegion ε N).indicator (fun x ↦ latticeDurenWeight b ε x * c x)) ∧
        ∑' x, (latticeDurenRegion ε N).indicator (fun x ↦ latticeDurenWeight b ε x * c x) x ≤
          C * durenNatSuccBound a b ε N) ↔
      (∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
        Summable ((latticeDurenRegionReal ε X).indicator (fun x ↦ latticeDurenWeight b ε x * c x)) ∧
        ∑' x, (latticeDurenRegionReal ε X).indicator (fun x ↦ latticeDurenWeight b ε x * c x) x ≤
          C * MeasureTheory.durenBound a b ε X) := by
    intro ε
    constructor
    · rintro ⟨C, hC, hbound⟩
      set K : ℝ := ∏ j : Fin d, if ε j then 1 else (1 + 2 / δ) ^ a j
      have hK_nn : 0 ≤ K := Finset.prod_nonneg fun j _ ↦ by
        cases ε j <;> [exact Real.rpow_nonneg (by positivity) _; exact zero_le_one]
      refine ⟨K * C, mul_nonneg hK_nn hC, fun X hX ↦ ?_⟩
      by_cases hex : ∃ j, ε j = false ∧ X j < δ
      · rcases hex with ⟨j₀, hj₀, hlt⟩
        have hzero : ∀ x : L, (latticeDurenRegionReal ε X).indicator
            (fun x ↦ latticeDurenWeight b ε x * c x) x = 0 := fun x ↦ by
          by_cases hx : x ∈ latticeDurenRegionReal ε X
          · by_cases hcx : c x = 0
            · simp [Set.indicator_of_mem hx, hcx]
            · exfalso
              have h1 : |(x : EuclideanSpace ℝ (Fin d)) j₀| ≤ X j₀ := by simpa [hj₀] using hx j₀
              linarith [hcoord x hcx j₀]
          · simp [Set.indicator_of_notMem hx]
        refine ⟨summable_zero.congr fun x ↦ (hzero x).symm, ?_⟩
        rw [tsum_congr hzero, tsum_zero]
        exact mul_nonneg (mul_nonneg hK_nn hC)
          (MeasureTheory.durenBound_nonneg _ _ _ fun j ↦ (hX j).le)
      · push Not at hex
        set M : Fin d → ℕ := fun j ↦ if ε j then Nat.floor (X j) else Nat.ceil (X j)
        have hcomp : durenNatSuccBound a b ε M ≤ K * MeasureTheory.durenBound a b ε X := by
          dsimp only [K]
          rw [durenNatSuccBound_def, MeasureTheory.durenBound_def, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun j _ ↦ ?_
          cases hεj : ε j
          · simp only [Bool.false_eq_true, ↓reduceIte, M, hεj]
            have h2 : (2 : ℝ) ≤ (2 / δ) * X j := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith [hex j hεj]
            calc ((Nat.ceil (X j) : ℝ) + 1) ^ a j
                ≤ ((1 + 2 / δ) * X j) ^ a j := Real.rpow_le_rpow (by positivity)
                  (by linarith [Nat.ceil_lt_add_one (hX j).le]) (ha j).le
              _ = (1 + 2 / δ) ^ a j * (X j) ^ a j := Real.mul_rpow (by positivity) (hX j).le
          · simp only [↓reduceIte, one_mul, M, hεj]
            exact Real.rpow_le_rpow_of_nonpos (hX j) (Nat.lt_floor_add_one (X j)).le
              (sub_nonpos.mpr (hab j).le)
        exact lattice_mult_transfer hc
          (mul_nonneg (mul_nonneg hK_nn hC)
            (MeasureTheory.durenBound_nonneg _ _ _ fun j ↦ (hX j).le))
          (mul_nonneg hC (durenNatSuccBound_nonneg _ _ _ _))
          (fun x _ hx j ↦ by
            cases hεj : ε j
            · simp only [Bool.false_eq_true, ↓reduceIte, M, hεj]
              exact (by simpa [hεj] using hx j : |(x : EuclideanSpace ℝ (Fin d)) j| ≤ X j).trans
                (Nat.le_ceil (X j))
            · simp only [↓reduceIte, M, hεj]
              exact (Nat.floor_le (hX j).le).trans_lt (by simpa [hεj] using hx j))
          (by calc C * durenNatSuccBound a b ε M ≤ C * (K * MeasureTheory.durenBound a b ε X) :=
                mul_le_mul_of_nonneg_left hcomp hC
            _ = K * C * MeasureTheory.durenBound a b ε X := by ring)
          (hbound M)
    · rintro ⟨C, hC, hbound⟩
      set K : ℝ := ∏ j : Fin d, if ε j then max ((δ / 2) ^ (a j - b j)) ((2 : ℝ) ^ (b j - a j))
        else 1
      have hK_nn : 0 ≤ K := Finset.prod_nonneg fun j _ ↦ by
        cases ε j
        · exact zero_le_one
        · exact le_trans (Real.rpow_nonneg zero_le_two _) (le_max_right _ _)
      refine ⟨K * C, mul_nonneg hK_nn hC, fun N ↦ ?_⟩
      by_cases hex : ∃ j, ε j = false ∧ N j = 0
      · rcases hex with ⟨j₀, hj₀, h0⟩
        have hzero : ∀ x : L, (latticeDurenRegion ε N).indicator
            (fun x ↦ latticeDurenWeight b ε x * c x) x = 0 := fun x ↦ by
          by_cases hx : x ∈ latticeDurenRegion ε N
          · by_cases hcx : c x = 0
            · simp [Set.indicator_of_mem hx, hcx]
            · exfalso
              have h1 : |(x : EuclideanSpace ℝ (Fin d)) j₀| ≤ 0 := by simpa [hj₀, h0] using hx j₀
              linarith [hcoord x hcx j₀]
          · simp [Set.indicator_of_notMem hx]
        refine ⟨summable_zero.congr fun x ↦ (hzero x).symm, ?_⟩
        rw [tsum_congr hzero, tsum_zero]
        exact mul_nonneg (mul_nonneg hK_nn hC) (durenNatSuccBound_nonneg _ _ _ _)
      · push Not at hex
        set X : Fin d → ℝ := fun j ↦ if N j = 0 then δ / 2 else (N j : ℝ)
        have hX_pos : ∀ j, 0 < X j := fun j ↦ by
          by_cases h0 : N j = 0
          · simp [X, h0, hδ]
          · simp only [X, h0, ↓reduceIte]; exact_mod_cast Nat.pos_of_ne_zero h0
        have hcomp : MeasureTheory.durenBound a b ε X ≤ K * durenNatSuccBound a b ε N := by
          dsimp only [K]
          rw [MeasureTheory.durenBound_def, durenNatSuccBound_def, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (hX_pos j).le _) fun j _ ↦ ?_
          cases hεj : ε j
          · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, X, hex j hεj]
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (ha j).le
          · simp only [↓reduceIte]
            by_cases h0 : N j = 0
            · simp only [X, h0, ↓reduceIte, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
              exact le_max_left _ _
            · simp only [X, h0, ↓reduceIte]
              have hNj1 : (1 : ℝ) ≤ (N j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
              exact (rpow_neg_two_mul_le (hab j) (zero_lt_one.trans_le hNj1)
                (by positivity) (by linarith)).trans (mul_le_mul_of_nonneg_right
                (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
        exact lattice_mult_transfer hc
          (mul_nonneg (mul_nonneg hK_nn hC) (durenNatSuccBound_nonneg _ _ _ _))
          (mul_nonneg hC (MeasureTheory.durenBound_nonneg _ _ _ fun j ↦ (hX_pos j).le))
          (fun x hcx hx j ↦ by
            cases hεj : ε j
            · simpa [hεj, X, hex j hεj] using hx j
            · by_cases h0 : N j = 0
              · simp only [↓reduceIte, X, h0]; linarith [hcoord x hcx j]
              · simpa [hεj, X, h0] using hx j)
          (by calc C * MeasureTheory.durenBound a b ε X ≤ C * (K * durenNatSuccBound a b ε N) :=
                mul_le_mul_of_nonneg_left hcomp hC
            _ = K * C * durenNatSuccBound a b ε N := by ring)
          (hbound X hX_pos)
  exact (hext ε₁).trans
    ((lattice_duren_mult_real_iff L ha hab hc ε₁ ε₂).trans (hext ε₂).symm)

/-- Full $2^d$ equivalence on the standard integer lattice
$\mathbb{Z}^d \subset \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$ with
$(N_j + 1)$ scaling whenever `c` vanishes on the coordinate hyperplanes. -/
theorem lattice_duren_mult_iff_zero {c : Submodule.span ℤ
      (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)) → ℝ}
    {a b : Fin d → ℝ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hc : ∀ x, 0 ≤ c x)
    (hnonzero : ∀ x, c x ≠ 0 → ∀ j, (x : EuclideanSpace ℝ (Fin d)) j ≠ 0)
    (ε₁ ε₂ : Fin d → Bool) :
    (∃ C ≥ 0, ∀ N : Fin d → ℕ,
      Summable ((latticeDurenRegion ε₁ N).indicator (fun x ↦ latticeDurenWeight b ε₁ x * c x)) ∧
      ∑' x, (latticeDurenRegion ε₁ N).indicator (fun x ↦ latticeDurenWeight b ε₁ x * c x) x ≤
        C * durenNatSuccBound a b ε₁ N) ↔
    (∃ C' ≥ 0, ∀ N : Fin d → ℕ,
      Summable ((latticeDurenRegion ε₂ N).indicator (fun x ↦ latticeDurenWeight b ε₂ x * c x)) ∧
      ∑' x, (latticeDurenRegion ε₂ N).indicator (fun x ↦ latticeDurenWeight b ε₂ x * c x) x ≤
        C' * durenNatSuccBound a b ε₂ N) := by
  let L := Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))
  have hcoord : ∀ x : L, c x ≠ 0 → ∀ j, (1 : ℝ) ≤ |(x : EuclideanSpace ℝ (Fin d)) j| := by
    intro x hcx j
    obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp x.2
    have hxj : (x : EuclideanSpace ℝ (Fin d)) j = (m j : ℝ) := by
      rw [← hm]; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
    have hne : m j ≠ 0 := fun h0 ↦ hnonzero x hcx j (by rw [hxj, h0, Int.cast_zero])
    rw [hxj, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  exact lattice_duren_mult_iff_of_coord_lower_bound L ha hab hc zero_lt_one hcoord ε₁ ε₂

/-- Sharpness counterexample for the multidimensional multiplicative lattice Duren converse on
$\mathbb{Z}^2$: at every threshold $N_0 \ge 1$, there exists a nonnegative summable sequence `c`
on $\mathbb{Z}^2$ satisfying the all-outer `(true, true)` bound with $C = 0$ for all
$N_1, N_2 \ge N_0$, while failing the mixed `(false, true)` bound for $a = (1, 1)$ and
$b = (2, 4)$. -/
theorem lattice_duren_mult_converse_counterexample {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))
    ∃ c : L → ℝ, (∀ x, 0 ≤ c x) ∧ Summable c ∧
      (∀ N : Fin 2 → ℕ, (∀ j, N₀ ≤ N j) →
        ∑' x, (latticeDurenRegion ![true, true] N).indicator
          (fun x ↦ latticeDurenWeight ![2, 4] ![true, true] x * c x) x ≤
            0 * durenNatBound ![1, 1] ![2, 4] ![true, true] N) ∧
      ¬ (∃ C' ≥ 0, ∃ N₀' : ℕ, 1 ≤ N₀' ∧ ∀ N : Fin 2 → ℕ, (∀ j, N₀' ≤ N j) →
        ∑' x, (latticeDurenRegion ![false, true] N).indicator
          (fun x ↦ latticeDurenWeight ![2, 4] ![false, true] x * c x) x ≤
            C' * durenNatBound ![1, 1] ![2, 4] ![false, true] N) := by
  classical
  intro L
  let pt : ℕ → L := fun n ↦
    ⟨(1 : ℤ) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      ((n + 1 : ℕ) : ℤ) • EuclideanSpace.basisFun (Fin 2) ℝ 1,
      L.add_mem (L.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
        (L.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))⟩
  have hpt0 : ∀ n, (pt n : EuclideanSpace ℝ (Fin 2)) 0 = 1 := fun n ↦ by
    simp [pt, EuclideanSpace.basisFun_apply]
  have hpt1 : ∀ n, (pt n : EuclideanSpace ℝ (Fin 2)) 1 = (n + 1 : ℕ) := fun n ↦ by
    simp [pt, EuclideanSpace.basisFun_apply]
  have hpt_inj : Function.Injective pt := fun n₁ n₂ h ↦ by
    have h1 := congrArg (fun x : L ↦ (x : EuclideanSpace ℝ (Fin 2)) 1) h
    rw [hpt1, hpt1] at h1
    exact Nat.succ.inj (Nat.cast_injective h1)
  let c : L → ℝ := fun x ↦
    if x ∈ Set.range pt then ((x : EuclideanSpace ℝ (Fin 2)) 1) ^ (-2 : ℝ) else 0
  have hc_pt : ∀ n, c (pt n) = ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := fun n ↦ by
    simp only [c, Set.mem_range_self, ↓reduceIte, hpt1 n]
  have hc_zero_outside : ∀ x : L, x ∉ Set.range pt → c x = 0 := fun x hx ↦ by
    simp only [c, hx, ↓reduceIte]
  have hc_nn : ∀ x, 0 ≤ c x := fun x ↦ by
    by_cases hx : x ∈ Set.range pt
    · rcases hx with ⟨n, rfl⟩; rw [hc_pt n]; positivity
    · rw [hc_zero_outside x hx]
  have hsum_nat : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  have hc_sum : Summable c := by
    rw [← Function.Injective.summable_iff hpt_inj hc_zero_outside]
    exact hsum_nat.congr fun n ↦ (hc_pt n).symm
  refine ⟨c, hc_nn, hc_sum, ?_, ?_⟩
  · intro N hN
    have hzero : ∀ x : L, (latticeDurenRegion ![true, true] N).indicator
        (fun x ↦ latticeDurenWeight ![2, 4] ![true, true] x * c x) x = 0 := fun x ↦ by
      by_cases hx : x ∈ latticeDurenRegion ![true, true] N
      · have hgt : (N 0 : ℝ) < |(x : EuclideanSpace ℝ (Fin 2)) 0| := by simpa using hx 0
        have h1le : (1 : ℝ) ≤ (N 0 : ℝ) := by exact_mod_cast (hN₀.trans (hN 0))
        have hnot : x ∉ Set.range pt := by
          rintro ⟨n, rfl⟩; rw [hpt0 n, abs_one] at hgt; linarith
        rw [Set.indicator_of_mem hx, hc_zero_outside x hnot, mul_zero]
      · rw [Set.indicator_of_notMem hx]
    rw [tsum_congr hzero, tsum_zero, zero_mul]
  · rintro ⟨C', hC', N₀', hN₀', hbound⟩
    set M₀ : ℕ := max N₀' 1
    have hM₀_ge1 : 1 ≤ M₀ := le_max_right N₀' 1
    set K : ℕ := max M₀ (Nat.ceil (4 * C' * (M₀ : ℝ)) + 1)
    have hK_ge1 : 1 ≤ K := hM₀_ge1.trans (le_max_left _ _)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
    set N : Fin 2 → ℕ := ![M₀, K]
    have hle := hbound N fun j ↦ by
      fin_cases j <;> [exact le_max_left N₀' 1; exact (le_max_left N₀' 1).trans (le_max_left _ _)]
    have hterm_mem : pt K ∈ latticeDurenRegion ![false, true] N := fun j ↦ by
      fin_cases j
      · change |(pt K : EuclideanSpace ℝ (Fin 2)) 0| ≤ (M₀ : ℝ)
        rw [hpt0 K, abs_one]; exact_mod_cast hM₀_ge1
      · change (K : ℝ) < |(pt K : EuclideanSpace ℝ (Fin 2)) 1|
        rw [hpt1 K, abs_of_nonneg (Nat.cast_nonneg _)]; push_cast; linarith
    have hterm_val : (latticeDurenRegion ![false, true] N).indicator
        (fun x ↦ latticeDurenWeight ![2, 4] ![false, true] x * c x) (pt K) =
        ((K + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
      rw [Set.indicator_of_mem hterm_mem, hc_pt K]
      simp [latticeDurenWeight_def, Fin.prod_univ_two, hpt0 K]
    have hsum_ind : Summable ((latticeDurenRegion ![false, true] N).indicator
        (fun x ↦ latticeDurenWeight ![2, 4] ![false, true] x * c x)) :=
      Summable.of_nonneg_of_le
        (lattice_indicator_nonneg _ fun x ↦ mul_nonneg (latticeDurenWeight_nonneg _ _ x) (hc_nn x))
        (fun x ↦ by
          by_cases hx : x ∈ latticeDurenRegion ![false, true] N
          · rw [Set.indicator_of_mem hx]
            by_cases hr : x ∈ Set.range pt
            · rcases hr with ⟨n, rfl⟩
              simp [latticeDurenWeight_def, Fin.prod_univ_two, hpt0 n]
            · rw [hc_zero_outside x hr, mul_zero]
          · rw [Set.indicator_of_notMem hx]; exact hc_nn x) hc_sum
    have hsingle : ((K + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤
        ∑' x, (latticeDurenRegion ![false, true] N).indicator
          (fun x ↦ latticeDurenWeight ![2, 4] ![false, true] x * c x) x := by
      rw [← hterm_val]
      exact hsum_ind.le_tsum (pt K) fun x _ ↦
        lattice_indicator_nonneg _
          (fun y ↦ mul_nonneg (latticeDurenWeight_nonneg _ _ y) (hc_nn y)) x
    have hbd_val : durenNatBound ![1, 1] ![2, 4] ![false, true] N =
        (M₀ : ℝ) * (K : ℝ) ^ (-3 : ℝ) := by
      simp [durenNatBound_def, Fin.prod_univ_two, N]; norm_num
    rw [hbd_val] at hle
    have hlow : (2 * (K : ℝ)) ^ (-2 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
            push_cast; linarith) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right (hlow.trans (hsingle.trans hle))
      (Real.rpow_pos_of_pos hK_pos 3).le
    have hL : (2 * (K : ℝ)) ^ (-2 : ℝ) * (K : ℝ) ^ (3 : ℝ) = (K : ℝ) / 4 := by
      rw [Real.mul_rpow zero_le_two hK_pos.le, mul_assoc, ← Real.rpow_add hK_pos]; norm_num; ring
    have hR : C' * ((M₀ : ℝ) * (K : ℝ) ^ (-3 : ℝ)) * (K : ℝ) ^ (3 : ℝ) = C' * (M₀ : ℝ) := by
      rw [mul_assoc C', mul_assoc (M₀ : ℝ), ← Real.rpow_add hK_pos]; norm_num
    rw [hL, hR] at hmul
    have h1 : (Nat.ceil (4 * C' * (M₀ : ℝ)) : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast le_max_right M₀ (Nat.ceil (4 * C' * (M₀ : ℝ)) + 1)
    linarith [Nat.le_ceil (4 * C' * (M₀ : ℝ))]

end MultiplicativeLattice

end PaperLib.Duren
