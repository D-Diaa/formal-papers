/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dimension-Free Volumetric Covering on Euclidean Unit Spheres

On the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` in `d`-dimensional Euclidean
space, any subset admits an internal finite `ρ`-cover (`ρ > 0`) of cardinality at most
`(1 + 2 / ρ) ^ d`, proved unconditionally under standard Lean axioms.

Unlike coordinate-box grid coverings (which incur an extra `√d` factor in the base), selecting a
maximal `ρ`-separated finite subset of the unit sphere places pairwise disjoint open ambient balls
of radius `ρ / 2` inside the ambient ball `Metric.ball 0 (1 + ρ / 2)`, yielding the sharp
dimension-free volumetric bound `(1 + 2 / ρ) ^ d` for all `d ≥ 0` and `ρ > 0`.

## Main results

* `Metric.exists_finset_sphere_cover_volumetric`: internal finite `ρ`-cover of any subset of
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` with cardinality at most `(1 + 2 / ρ) ^ d`.

## References

* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018, Corollary 4.2.13, `doi:10.1017/9781108231596`.
* V. D. Milman and G. Schechtman, *Asymptotic Theory of Finite Dimensional Normed Spaces*,
  Lecture Notes in Mathematics **1200**, Springer-Verlag, 1986, `doi:10.1007/bfb0075912`.
* S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*, Mathematical Surveys and Monographs **202**, American Mathematical Society, 2015,
  `doi:10.1090/surv/202`.
* J.-L. Verger-Gaugry, *Covering a ball with smaller equal balls in $\mathbb{R}^n$*, Discrete
  Comput. Geom. **33** (2005), 143–155, `doi:10.1007/s00454-004-2916-2`.

## Tags

sphere, covering number, epsilon-net, volumetric bound, Euclidean space
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace Metric

private lemma card_separated_le_cover {α : Type*} [PseudoMetricSpace α] {ρ : ℝ} (hρ : 0 < ρ)
    {S : Set α} {B C : Finset α} (hCS : (C : Set α) ⊆ S)
    (hCsep : (C : Set α).Pairwise fun x y ↦ ρ ≤ dist x y)
    (hBcov : S ⊆ ⋃ ω ∈ B, closedBall ω (ρ / 3)) :
    C.card ≤ B.card := by
  classical
  have hex : ∀ x : α, x ∈ C → ∃ ω ∈ B, x ∈ closedBall ω (ρ / 3) := fun x hx ↦ by
    obtain ⟨ω, hω, hxω⟩ := mem_iUnion₂.1 (hBcov (hCS hx))
    exact ⟨ω, hω, hxω⟩
  choose f hfB hfball using hex
  refine Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ C then f x hx else x)
    (fun x hx ↦ ?_) ?_
  · have hx' : x ∈ C := Finset.mem_coe.1 hx
    simp only [hx', ↓reduceDIte]
    exact hfB x hx'
  · intro x hx y hy hxy
    have hx' : x ∈ C := Finset.mem_coe.1 hx
    have hy' : y ∈ C := Finset.mem_coe.1 hy
    simp only [hx', ↓reduceDIte, hy'] at hxy
    by_contra hne
    have hdist : ρ ≤ dist x y := hCsep hx hy hne
    have h1 : dist x (f x hx') ≤ ρ / 3 := mem_closedBall.1 (hfball x hx')
    have h2 : dist y (f x hx') ≤ ρ / 3 := by
      rw [hxy]
      exact mem_closedBall.1 (hfball y hy')
    have htri : dist x y ≤ 2 * (ρ / 3) := by
      calc dist x y ≤ dist x (f x hx') + dist y (f x hx') := dist_triangle_right _ _ _
        _ ≤ ρ / 3 + ρ / 3 := add_le_add h1 h2
        _ = 2 * (ρ / 3) := by ring
    linarith

private lemma exists_maximal_separated_finset {d : ℕ}
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      (C : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ⊆ S ∧
      (C : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).Pairwise (fun x y ↦ ρ ≤ dist x y) ∧
      ∀ x ∈ S, ∃ y ∈ C, dist x y ≤ ρ := by
  classical
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨t, htFin, htcov⟩ :=
    Metric.totallyBounded_iff.1
      (isCompact_univ (X := sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).totallyBounded
      (ρ / 3) (by positivity)
  let B : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := htFin.toFinset
  have hBcov : S ⊆ ⋃ ω ∈ B, closedBall ω (ρ / 3) := fun x _ ↦ by
    obtain ⟨ω, hω, hxω⟩ := mem_iUnion₂.1 (htcov (mem_univ x))
    exact mem_iUnion₂.2 ⟨ω, htFin.mem_toFinset.2 hω, ball_subset_closedBall hxω⟩
  let P : ℕ → Prop := fun k ↦
    ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      C.card = k ∧ (C : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ⊆ S ∧
      (C : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).Pairwise fun x y ↦ ρ ≤ dist x y
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  have hPbdd : ∀ k, P k → k ≤ B.card := fun k ⟨C, hk, hCS, hsep⟩ ↦
    hk ▸ card_separated_le_cover hρ hCS hsep hBcov
  let kMax := Nat.findGreatest P B.card
  obtain ⟨C, hkC, hCS, hsep⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le B.card) hP0
  refine ⟨C, hCS, hsep, fun x hxS ↦ ?_⟩
  by_contra! hfar
  have hxC : x ∉ C := fun hx ↦ by linarith [hfar x hx, dist_self x]
  have hsep' :
      ((insert x C : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
        Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).Pairwise fun a b ↦ ρ ≤ dist a b := by
    rw [Finset.coe_insert]
    exact hsep.insert fun y hy _ ↦ ⟨(hfar y hy).le, dist_comm x y ▸ (hfar y hy).le⟩
  have hCS' : ((insert x C : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
      Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ⊆ S := by
    rw [Finset.coe_insert]
    exact insert_subset hxS hCS
  have hPk1 : P (kMax + 1) :=
    ⟨insert x C, by rw [Finset.card_insert_of_notMem hxC, hkC], hCS', hsep'⟩
  have hle_B : kMax + 1 ≤ B.card := hPbdd (kMax + 1) hPk1
  have hle_max : kMax + 1 ≤ kMax := Nat.le_findGreatest hle_B hPk1
  omega

/-- Any subset `S` of the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` admits a
finite internal `ρ`-cover `C ⊆ S` (`ρ > 0`) with cardinality `(C.card : ℝ) ≤ (1 + 2 / ρ) ^ d`. -/
theorem exists_finset_sphere_cover_volumetric {d : ℕ}
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      (C : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ⊆ S ∧
      S ⊆ ⋃ ω ∈ C, closedBall ω ρ ∧
      (C.card : ℝ) ≤ (1 + 2 / ρ) ^ d := by
  classical
  -- Step 1: In dimension `d = 0`, the unit sphere is empty.
  rcases eq_or_ne d 0 with rfl | hd0
  · refine ⟨∅, by simp, fun x _ ↦ ?_, by simp⟩
    have h0 : (x : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
    have hxnorm := norm_eq_of_mem_sphere x
    rw [h0, norm_zero] at hxnorm
    norm_num at hxnorm
  -- Step 2: For `d ≥ 1`, pick a maximal `ρ`-separated finite subset `C ⊆ S`.
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero hd0)
  obtain ⟨C, hCS, hsep, hcov⟩ := exists_maximal_separated_finset S hρ
  refine ⟨C, hCS, fun x hx ↦ mem_iUnion₂.2 ?_, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hcov x hx
    exact ⟨y, hy, mem_closedBall.2 hxy⟩
  -- Step 3: Pack pairwise disjoint ambient balls `B(ω, ρ / 2)` inside `B(0, 1 + ρ / 2)`.
  set r : ℝ := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hdisj : Set.PairwiseDisjoint (C : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
      fun ω ↦ ball (ω : EuclideanSpace ℝ (Fin d)) r := by
    intro ω₁ hω₁ ω₂ hω₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz1 hz2
    rw [mem_ball, dist_eq_norm] at hz1 hz2
    have hsep12 :
        ρ ≤ ‖(ω₁ : EuclideanSpace ℝ (Fin d)) - (ω₂ : EuclideanSpace ℝ (Fin d))‖ := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hsep hω₁ hω₂ hne
    have htri :
        ‖(ω₁ : EuclideanSpace ℝ (Fin d)) - (ω₂ : EuclideanSpace ℝ (Fin d))‖ ≤
          ‖z - (ω₁ : EuclideanSpace ℝ (Fin d))‖ +
            ‖z - (ω₂ : EuclideanSpace ℝ (Fin d))‖ := by
      calc ‖(ω₁ : EuclideanSpace ℝ (Fin d)) - (ω₂ : EuclideanSpace ℝ (Fin d))‖
          = ‖((ω₁ : EuclideanSpace ℝ (Fin d)) - z) +
              (z - (ω₂ : EuclideanSpace ℝ (Fin d)))‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖(ω₁ : EuclideanSpace ℝ (Fin d)) - z‖ +
              ‖z - (ω₂ : EuclideanSpace ℝ (Fin d))‖ := norm_add_le _ _
        _ = ‖z - (ω₁ : EuclideanSpace ℝ (Fin d))‖ +
              ‖z - (ω₂ : EuclideanSpace ℝ (Fin d))‖ := by rw [norm_sub_rev]
    linarith [show 2 * r = ρ by ring]
  have hsub : (⋃ ω ∈ C, ball (ω : EuclideanSpace ℝ (Fin d)) r) ⊆
      ball (0 : EuclideanSpace ℝ (Fin d)) (1 + r) := by
    refine iUnion₂_subset fun ω _ z hz ↦ ?_
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(ω : EuclideanSpace ℝ (Fin d)) + (z - (ω : EuclideanSpace ℝ (Fin d)))‖ := by
            rw [add_sub_cancel]
      _ ≤ ‖(ω : EuclideanSpace ℝ (Fin d))‖ + ‖z - (ω : EuclideanSpace ℝ (Fin d))‖ :=
            norm_add_le _ _
      _ < 1 + r := by rw [norm_eq_of_mem_sphere ω]; linarith
  -- Step 4: Compare `d`-dimensional Lebesgue measures.
  have hmeas_eq :
      volume (⋃ ω ∈ C, ball (ω : EuclideanSpace ℝ (Fin d)) r) =
        ∑ ω ∈ C, volume (ball (ω : EuclideanSpace ℝ (Fin d)) r) :=
    measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball
  have hball_vol : ∀ c : EuclideanSpace ℝ (Fin d), ∀ s : ℝ, 0 < s →
      volume (ball c s) =
        ENNReal.ofReal s ^ d * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    fun c s hs ↦ by
      rw [Measure.addHaar_ball volume c hs.le, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow hs.le]
  have hle_vol :
      (C.card : ℝ≥0∞) * ENNReal.ofReal r ^ d *
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        ENNReal.ofReal (1 + r) ^ d *
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    calc (C.card : ℝ≥0∞) * ENNReal.ofReal r ^ d *
            volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
        = ∑ _ω ∈ C,
            ENNReal.ofReal r ^ d * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ∑ ω ∈ C, volume (ball (ω : EuclideanSpace ℝ (Fin d)) r) :=
            Finset.sum_congr rfl fun ω _ ↦ (hball_vol (ω : EuclideanSpace ℝ (Fin d)) r hr).symm
      _ = volume (⋃ ω ∈ C, ball (ω : EuclideanSpace ℝ (Fin d)) r) := hmeas_eq.symm
      _ ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 + r)) := measure_mono hsub
      _ = ENNReal.ofReal (1 + r) ^ d * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
            hball_vol 0 (1 + r) (by positivity)
  have hunit_ne0 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  have hunit_ne_top : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hpow_le : (C.card : ℝ≥0∞) * ENNReal.ofReal r ^ d ≤ ENNReal.ofReal (1 + r) ^ d :=
    (ENNReal.mul_le_mul_iff_left hunit_ne0 hunit_ne_top).1 hle_vol
  have hreal_le : (C.card : ℝ) * r ^ d ≤ (1 + r) ^ d := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg _), ← ENNReal.ofReal_pow (by positivity)] at hpow_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hpow_le
  calc (C.card : ℝ) ≤ (1 + r) ^ d / r ^ d := (le_div_iff₀ (pow_pos hr d)).2 hreal_le
    _ = ((1 + r) / r) ^ d := (div_pow _ _ _).symm
    _ = (1 + 2 / ρ) ^ d := by congr 1; dsimp [r]; field_simp; ring

end Metric

end
