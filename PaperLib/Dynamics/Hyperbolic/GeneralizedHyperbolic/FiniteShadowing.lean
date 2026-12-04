/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Finite-Horizon Shadowing, Quantitative Bernardes–Peris, and Correction Theorems

This module develops finite-horizon and bi-infinite pseudotrajectories, qualitative and
quantitative Lipschitz shadowing, proves the qualitative and quantitative Bernardes–Peris
theorems (upgrading finite shadowing for a continuous linear operator to finite Lipschitz shadowing
and finite shadowing for a continuous linear automorphism of a real Banach space to two-sided
shadowing with constant `2 * L`), establishes finite-horizon Birkhoff error halving and the
quantitative Lyusternik–Graves successive-corrections theorem on Banach spaces, and provides
`[Nontrivial]` positive, negative, and non-vacuity witnesses.

## Main declarations

* `PaperLib.Dynamics.IsFiniteDeltaPseudotrajectory`,
  `PaperLib.Dynamics.IsDeltaPseudotrajectory`,
  `PaperLib.Dynamics.IsDeltaPseudotrajectory.isFiniteDeltaPseudotrajectory`: finite-horizon and
  bi-infinite `d`-pseudotrajectories in seminormed additive commutative groups.
* `PaperLib.Dynamics.HasFiniteShadowing`, `PaperLib.Dynamics.HasBiInfiniteShadowing`,
  `PaperLib.Dynamics.HasFiniteLipschitzShadowingWith`,
  `PaperLib.Dynamics.HasTwoSidedLipschitzShadowingWith`: qualitative and quantitative Lipschitz
  shadowing predicates with `_def`, `@[grind =] *_iff`, `.pos`, `.hasFiniteShadowing`, and
  `.hasBiInfiniteShadowing` APIs.
* `PaperLib.Dynamics.hasFiniteLipschitzShadowingWith_of_hasFiniteShadowing`,
  `PaperLib.Dynamics.hasTwoSidedLipschitzShadowingWith_of_hasFiniteLipschitzShadowingWith`,
  `PaperLib.Dynamics.hasBiInfiniteShadowing_of_hasFiniteShadowing`: qualitative and quantitative
  Bernardes–Peris theorems.
* `PaperLib.Dynamics.birkhoffErrorHalving`: finite-horizon Birkhoff error-halving solvability
  theorem for `I - T`.
* `PaperLib.Dynamics.lyusternikGravesCorrection`: quantitative Lyusternik–Graves
  successive-corrections fixed-point theorem on a closed ball.
* `PaperLib.Dynamics.doubleCLE`, `PaperLib.Dynamics.hasFiniteLipschitzShadowingWith_doubleCLE`,
  `PaperLib.Dynamics.hasTwoSidedLipschitzShadowingWith_doubleCLE`,
  `PaperLib.Dynamics.not_hasFiniteLipschitzShadowingWith_refl`,
  `PaperLib.Dynamics.not_hasTwoSidedLipschitzShadowingWith_refl`,
  `PaperLib.Dynamics.not_hasFiniteShadowing_refl`,
  `PaperLib.Dynamics.not_hasBiInfiniteShadowing_refl`,
  `PaperLib.Dynamics.exists_nontrivial_hasFiniteLipschitzShadowingWith`,
  `PaperLib.Dynamics.exists_nontrivial_hasTwoSidedLipschitzShadowingWith`,
  `PaperLib.Dynamics.exists_nontrivial_not_hasFiniteLipschitzShadowingWith`,
  `PaperLib.Dynamics.exists_nontrivial_not_hasTwoSidedLipschitzShadowingWith`,
  `PaperLib.Dynamics.exists_nontrivial_birkhoffErrorHalving`,
  `PaperLib.Dynamics.exists_nontrivial_lyusternikGravesCorrection`: `[Nontrivial]` positive,
  negative, and non-vacuity witnesses.
-/

public section

open Filter Topology

namespace PaperLib.Dynamics

section ShadowingDefs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A sequence `y : ℕ → E` is a finite `d`-pseudotrajectory of length `N` for `F : E → E` if
`‖y (k + 1) - F (y k)‖ ≤ d` for every `k < N`. -/
def IsFiniteDeltaPseudotrajectory (F : E → E) (d : ℝ) (N : ℕ) (y : ℕ → E) : Prop :=
  ∀ k < N, ‖y (k + 1) - F (y k)‖ ≤ d

/-- Defining formula for `PaperLib.Dynamics.IsFiniteDeltaPseudotrajectory`. -/
lemma isFiniteDeltaPseudotrajectory_def (F : E → E) (d : ℝ) (N : ℕ) (y : ℕ → E) :
    IsFiniteDeltaPseudotrajectory F d N y = ∀ k < N, ‖y (k + 1) - F (y k)‖ ≤ d := by rfl

@[grind =]
lemma isFiniteDeltaPseudotrajectory_iff {F : E → E} {d : ℝ} {N : ℕ} {y : ℕ → E} :
    IsFiniteDeltaPseudotrajectory F d N y ↔ ∀ k < N, ‖y (k + 1) - F (y k)‖ ≤ d := Iff.rfl

/-- A bi-infinite sequence `y : ℤ → E` is a `d`-pseudotrajectory for `F : E → E` if
`‖y (k + 1) - F (y k)‖ ≤ d` for every `k : ℤ`. -/
def IsDeltaPseudotrajectory (F : E → E) (d : ℝ) (y : ℤ → E) : Prop :=
  ∀ k : ℤ, ‖y (k + 1) - F (y k)‖ ≤ d

/-- Defining formula for `PaperLib.Dynamics.IsDeltaPseudotrajectory`. -/
lemma isDeltaPseudotrajectory_def (F : E → E) (d : ℝ) (y : ℤ → E) :
    IsDeltaPseudotrajectory F d y = ∀ k : ℤ, ‖y (k + 1) - F (y k)‖ ≤ d := by rfl

@[grind =]
lemma isDeltaPseudotrajectory_iff {F : E → E} {d : ℝ} {y : ℤ → E} :
    IsDeltaPseudotrajectory F d y ↔ ∀ k : ℤ, ‖y (k + 1) - F (y k)‖ ≤ d := Iff.rfl

/-- Restricting and shifting a bi-infinite `d`-pseudotrajectory to `ℕ` yields a finite
`d`-pseudotrajectory of arbitrary length `N`. -/
lemma IsDeltaPseudotrajectory.isFiniteDeltaPseudotrajectory {F : E → E} {d : ℝ} {y : ℤ → E}
    (hy : IsDeltaPseudotrajectory F d y) (a : ℤ) (N : ℕ) :
    IsFiniteDeltaPseudotrajectory F d N (fun k ↦ y (a + k)) := fun k _ ↦ by
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hy (a + k)

/-- `F : E → E` has the finite shadowing property if for every `ε > 0` there exists `d > 0` such
that every finite `d`-pseudotrajectory of length `N` is shadowed within `ε` by the forward orbit of
some point `z : E`. -/
def HasFiniteShadowing (F : E → E) : Prop :=
  ∀ ε > 0, ∃ d > 0, ∀ (N : ℕ) (y : ℕ → E), IsFiniteDeltaPseudotrajectory F d N y →
    ∃ z : E, ∀ k ≤ N, ‖y k - (F^[k]) z‖ ≤ ε

/-- Defining formula for `PaperLib.Dynamics.HasFiniteShadowing`. -/
lemma hasFiniteShadowing_def (F : E → E) :
    HasFiniteShadowing F =
      (∀ ε > 0, ∃ d > 0, ∀ (N : ℕ) (y : ℕ → E), IsFiniteDeltaPseudotrajectory F d N y →
        ∃ z : E, ∀ k ≤ N, ‖y k - (F^[k]) z‖ ≤ ε) := by rfl

@[grind =]
lemma hasFiniteShadowing_iff {F : E → E} :
    HasFiniteShadowing F ↔
      ∀ ε > 0, ∃ d > 0, ∀ (N : ℕ) (y : ℕ → E), IsFiniteDeltaPseudotrajectory F d N y →
        ∃ z : E, ∀ k ≤ N, ‖y k - (F^[k]) z‖ ≤ ε := Iff.rfl

/-- A self-homeomorphism `F : E ≃ₜ E` has the two-sided shadowing property if for every `ε > 0`
there exists `d > 0` such that every bi-infinite `d`-pseudotrajectory is shadowed within `ε` by the
bi-infinite orbit `(F ^ k) z` of some `z : E`. -/
def HasBiInfiniteShadowing (F : E ≃ₜ E) : Prop :=
  ∀ ε > 0, ∃ d > 0, ∀ y : ℤ → E, IsDeltaPseudotrajectory F d y →
    ∃ z : E, ∀ k : ℤ, ‖y k - (F ^ k) z‖ ≤ ε

/-- Defining formula for `PaperLib.Dynamics.HasBiInfiniteShadowing`. -/
lemma hasBiInfiniteShadowing_def (F : E ≃ₜ E) :
    HasBiInfiniteShadowing F =
      (∀ ε > 0, ∃ d > 0, ∀ y : ℤ → E, IsDeltaPseudotrajectory F d y →
        ∃ z : E, ∀ k : ℤ, ‖y k - (F ^ k) z‖ ≤ ε) := by rfl

@[grind =]
lemma hasBiInfiniteShadowing_iff {F : E ≃ₜ E} :
    HasBiInfiniteShadowing F ↔
      ∀ ε > 0, ∃ d > 0, ∀ y : ℤ → E, IsDeltaPseudotrajectory F d y →
        ∃ z : E, ∀ k : ℤ, ‖y k - (F ^ k) z‖ ≤ ε := Iff.rfl

/-- `F : E → E` has finite Lipschitz shadowing with constant `L` if `0 < L` and every finite
`d`-pseudotrajectory (`d > 0`) of length `N` is shadowed within `L * d` by the forward orbit of
some point `z : E`. -/
def HasFiniteLipschitzShadowingWith (F : E → E) (L : ℝ) : Prop :=
  0 < L ∧ ∀ d > 0, ∀ (N : ℕ) (y : ℕ → E), IsFiniteDeltaPseudotrajectory F d N y →
    ∃ z : E, ∀ k ≤ N, ‖y k - (F^[k]) z‖ ≤ L * d

/-- Defining formula for `PaperLib.Dynamics.HasFiniteLipschitzShadowingWith`. -/
lemma hasFiniteLipschitzShadowingWith_def (F : E → E) (L : ℝ) :
    HasFiniteLipschitzShadowingWith F L =
      (0 < L ∧ ∀ d > 0, ∀ (N : ℕ) (y : ℕ → E), IsFiniteDeltaPseudotrajectory F d N y →
        ∃ z : E, ∀ k ≤ N, ‖y k - (F^[k]) z‖ ≤ L * d) := by rfl

@[grind =]
lemma hasFiniteLipschitzShadowingWith_iff {F : E → E} {L : ℝ} :
    HasFiniteLipschitzShadowingWith F L ↔
      0 < L ∧ ∀ d > 0, ∀ (N : ℕ) (y : ℕ → E), IsFiniteDeltaPseudotrajectory F d N y →
        ∃ z : E, ∀ k ≤ N, ‖y k - (F^[k]) z‖ ≤ L * d := Iff.rfl

/-- Positivity of the shadowing constant in
`PaperLib.Dynamics.HasFiniteLipschitzShadowingWith`. -/
lemma HasFiniteLipschitzShadowingWith.pos {F : E → E} {L : ℝ}
    (hF : HasFiniteLipschitzShadowingWith F L) : 0 < L := hF.1

/-- Finite Lipschitz shadowing implies qualitative finite shadowing. -/
lemma HasFiniteLipschitzShadowingWith.hasFiniteShadowing {F : E → E} {L : ℝ}
    (hF : HasFiniteLipschitzShadowingWith F L) : HasFiniteShadowing F := fun ε hε ↦ by
  refine ⟨ε / L, div_pos hε hF.pos, fun N y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hF.2 (ε / L) (div_pos hε hF.pos) N y hy
  exact ⟨z, fun k hk ↦ (hz k hk).trans_eq (mul_div_cancel₀ ε hF.pos.ne')⟩

/-- A self-homeomorphism `F : E ≃ₜ E` has two-sided Lipschitz shadowing with constant `L` if
`0 < L` and every bi-infinite `d`-pseudotrajectory (`d > 0`) is shadowed within `L * d` by the
bi-infinite orbit `(F ^ k) z` of some `z : E`. -/
def HasTwoSidedLipschitzShadowingWith (F : E ≃ₜ E) (L : ℝ) : Prop :=
  0 < L ∧ ∀ d > 0, ∀ y : ℤ → E, IsDeltaPseudotrajectory F d y →
    ∃ z : E, ∀ k : ℤ, ‖y k - (F ^ k) z‖ ≤ L * d

/-- Defining formula for `PaperLib.Dynamics.HasTwoSidedLipschitzShadowingWith`. -/
lemma hasTwoSidedLipschitzShadowingWith_def (F : E ≃ₜ E) (L : ℝ) :
    HasTwoSidedLipschitzShadowingWith F L =
      (0 < L ∧ ∀ d > 0, ∀ y : ℤ → E, IsDeltaPseudotrajectory F d y →
        ∃ z : E, ∀ k : ℤ, ‖y k - (F ^ k) z‖ ≤ L * d) := by rfl

@[grind =]
lemma hasTwoSidedLipschitzShadowingWith_iff {F : E ≃ₜ E} {L : ℝ} :
    HasTwoSidedLipschitzShadowingWith F L ↔
      0 < L ∧ ∀ d > 0, ∀ y : ℤ → E, IsDeltaPseudotrajectory F d y →
        ∃ z : E, ∀ k : ℤ, ‖y k - (F ^ k) z‖ ≤ L * d := Iff.rfl

/-- Positivity of the shadowing constant in
`PaperLib.Dynamics.HasTwoSidedLipschitzShadowingWith`. -/
lemma HasTwoSidedLipschitzShadowingWith.pos {F : E ≃ₜ E} {L : ℝ}
    (hF : HasTwoSidedLipschitzShadowingWith F L) : 0 < L := hF.1

/-- Two-sided Lipschitz shadowing implies qualitative two-sided shadowing. -/
lemma HasTwoSidedLipschitzShadowingWith.hasBiInfiniteShadowing {F : E ≃ₜ E} {L : ℝ}
    (hF : HasTwoSidedLipschitzShadowingWith F L) : HasBiInfiniteShadowing F := fun ε hε ↦ by
  refine ⟨ε / L, div_pos hε hF.pos, fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hF.2 (ε / L) (div_pos hε hF.pos) y hy
  exact ⟨z, fun k ↦ (hz k).trans_eq (mul_div_cancel₀ ε hF.pos.ne')⟩

end ShadowingDefs

section GeometricTelescoping

private lemma geom_sum_telescoping {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (S : F →L[ℝ] F) (w : F) {C κ : ℝ} (hC : 0 ≤ C) (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) (uSeq wSeq : ℕ → F) (hw0 : wSeq 0 = w)
    (htel : ∀ j : ℕ, S (uSeq j) = wSeq j - wSeq (j + 1))
    (hw_bd : ∀ j : ℕ, ‖wSeq j‖ ≤ κ ^ j * ‖w‖)
    (hu_bd : ∀ j : ℕ, ‖uSeq j‖ ≤ C * ‖wSeq j‖) :
    ∃ u : F, S u = w ∧ ‖u‖ ≤ C * (1 - κ)⁻¹ * ‖w‖ := by
  have hgeom : Summable fun j : ℕ ↦ (C * ‖w‖) * κ ^ j :=
    (summable_geometric_of_lt_one hκ0 hκ1).mul_left (C * ‖w‖)
  have hu_le : ∀ j : ℕ, ‖uSeq j‖ ≤ (C * ‖w‖) * κ ^ j := fun j ↦
    (hu_bd j).trans ((mul_le_mul_of_nonneg_left (hw_bd j) hC).trans_eq (by ring))
  have hsn : Summable fun j : ℕ ↦ ‖uSeq j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_le hgeom
  have hu_sum : Summable uSeq := Summable.of_norm hsn
  refine ⟨∑' j : ℕ, uSeq j, ?_, ?_⟩
  · have hpart : ∀ m : ℕ, S (∑ j ∈ Finset.range m, uSeq j) = w - wSeq m := fun m ↦ by
      induction m with
      | zero => simp [hw0]
      | succ m ih =>
        rw [Finset.sum_range_succ, map_add, ih, htel m]
        abel
    have hlim_u : Tendsto (fun m : ℕ ↦ S (∑ j ∈ Finset.range m, uSeq j)) atTop
        (𝓝 (S (∑' j : ℕ, uSeq j))) :=
      S.continuous.continuousAt.tendsto.comp hu_sum.hasSum.tendsto_sum_nat
    have hw_lim : Tendsto wSeq atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) hw_bd
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const ‖w‖)
    have hlim_w : Tendsto (fun m : ℕ ↦ w - wSeq m) atTop (𝓝 w) := by
      simpa using tendsto_const_nhds.sub hw_lim
    exact tendsto_nhds_unique hlim_u (by simpa only [hpart] using hlim_w)
  · refine (norm_tsum_le_tsum_norm hsn).trans <| (hsn.tsum_le_tsum hu_le hgeom).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hκ0 hκ1]
    ring

end GeometricTelescoping

section FiniteInfiniteShadowing

private noncomputable def fwdDiffCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) : BoundedContinuousFunction ℤ E →L[ℝ] BoundedContinuousFunction ℤ E :=
  have hbd : ∀ (u : BoundedContinuousFunction ℤ E) (k : ℤ),
      ‖u (k + 1) - T (u k)‖ ≤ (1 + ‖(T : E →L[ℝ] E)‖) * ‖u‖ := fun u k ↦
    (norm_sub_le _ _).trans <|
      (add_le_add (u.norm_coe_le_norm (k + 1)) ((T : E →L[ℝ] E).le_opNorm _)).trans <|
      (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm k) (norm_nonneg _))).trans_eq (by ring)
  LinearMap.mkContinuous
    { toFun := fun u ↦ BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun k : ℤ ↦ u (k + 1) - T (u k)) ((1 + ‖(T : E →L[ℝ] E)‖) * ‖u‖) (hbd u)
      map_add' := fun u v ↦ by
        ext k
        change (u + v) (k + 1) - T ((u + v) k) = (u (k + 1) - T (u k)) + (v (k + 1) - T (v k))
        simp only [add_apply, map_add]
        abel
      map_smul' := fun c u ↦ by
        ext k
        change (c • u) (k + 1) - T ((c • u) k) = c • (u (k + 1) - T (u k))
        simp only [smul_apply, map_smul, smul_sub] }
    (1 + ‖(T : E →L[ℝ] E)‖)
    fun u ↦ (BoundedContinuousFunction.norm_le (by positivity)).mpr (hbd u)

private lemma fwdDiffCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) (u : BoundedContinuousFunction ℤ E) (k : ℤ) :
    fwdDiffCLM T u k = u (k + 1) - T (u k) := rfl

private noncomputable def tentWeight (K : ℕ) (m k : ℤ) : ℝ :=
  max 0 (1 - |(k : ℝ) - (m : ℝ) * (K : ℝ)| / (K : ℝ))

private lemma tentWeight_nonneg (K : ℕ) (m k : ℤ) : 0 ≤ tentWeight K m k :=
  le_max_left _ _

private lemma tentWeight_eval_left {K : ℕ} (hK : 1 ≤ K) (q r : ℤ)
    (hr0 : 0 ≤ r) (hrK : r < K) :
    tentWeight K q (q * K + r) = 1 - (r : ℝ) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hr0' : (0 : ℝ) ≤ r := Int.cast_nonneg hr0
  have hrK' : (r : ℝ) ≤ K := Int.cast_le.mpr hrK.le
  dsimp only [tentWeight]
  push_cast
  rw [show (q : ℝ) * (K : ℝ) + r - q * K = r by ring, abs_of_nonneg hr0']
  exact max_eq_right (sub_nonneg.mpr ((div_le_one hKpos).mpr hrK'))

private lemma tentWeight_eval_right {K : ℕ} (hK : 1 ≤ K) (q r : ℤ)
    (hr0 : 0 ≤ r) (hrK : r < K) :
    tentWeight K (q + 1) (q * K + r) = (r : ℝ) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hr0' : (0 : ℝ) ≤ r := Int.cast_nonneg hr0
  have hrK' : (r : ℝ) ≤ K := Int.cast_le.mpr hrK.le
  dsimp only [tentWeight]
  push_cast
  rw [show (q : ℝ) * (K : ℝ) + r - (q + 1) * K = -(K - r) by ring, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr hrK'), sub_div, div_self hKpos.ne',
    show 1 - (1 - (r : ℝ) / K) = (r : ℝ) / K by ring]
  exact max_eq_right (div_nonneg hr0' hKpos.le)

private lemma tentWeight_eval_far_right {K : ℕ} (hK : 1 ≤ K) (q : ℤ) :
    tentWeight K (q + 1) (q * K) = 0 := by
  simpa using tentWeight_eval_right hK q 0 le_rfl (by omega)

private lemma int_ediv_emod_eq_of_eq_mul_add {a b c d : ℤ}
    (heq : a = b * c + d) (hd0 : 0 ≤ d) (hdc : d < c) :
    a / c = b ∧ a % c = d := by
  have hc : 0 < c := lt_of_le_of_lt hd0 hdc
  have hdiv : a = c * (a / c) + a % c := (Int.mul_ediv_add_emod a c).symm
  have hm0 : 0 ≤ a % c := Int.emod_nonneg a hc.ne'
  have hmc : a % c < c := Int.emod_lt_of_pos a hc
  have hq : a / c = b := by nlinarith
  refine ⟨hq, by rw [hq] at hdiv; linarith⟩

private lemma int_ediv_emod_spec {K : ℕ} (hK : 1 ≤ K) (k : ℤ) :
    0 ≤ k % (K : ℤ) ∧ k % (K : ℤ) < (K : ℤ) ∧ k = (k / (K : ℤ)) * (K : ℤ) + k % (K : ℤ) :=
  ⟨Int.emod_nonneg k (by positivity), Int.emod_lt_of_pos k (by positivity),
    by simpa [mul_comm] using (Int.mul_ediv_add_emod k (K : ℤ)).symm⟩

private lemma exists_block_fwdDiff_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E ≃L[ℝ] E} {L : ℝ} (hT : HasFiniteLipschitzShadowingWith T L)
    (g : BoundedContinuousFunction ℤ E) (m : ℤ) {K : ℕ} (hK : 1 ≤ K) (hg : 0 < ‖g‖) :
    ∃ u : ℤ → E, (∀ k : ℤ, ‖u k‖ ≤ L * ‖g‖) ∧
      ∀ k : ℤ, m * (K : ℤ) - (K : ℤ) ≤ k → k < m * (K : ℤ) + (K : ℤ) →
        u (k + 1) - T (u k) = g k := by
  let a : ℤ := m * (K : ℤ) - (K : ℤ)
  let p : ℕ → E := Nat.rec 0 (fun j prev ↦ T prev + g (a + (j : ℤ)))
  have hp_step : ∀ j : ℕ, p (j + 1) = T (p j) + g (a + (j : ℤ)) := fun _ ↦ rfl
  have hp_pseudo : IsFiniteDeltaPseudotrajectory T ‖g‖ (2 * K) p := fun j _ ↦ by
    rw [hp_step, add_sub_cancel_left]
    exact g.norm_coe_le_norm _
  obtain ⟨z, hz⟩ := hT.2 ‖g‖ hg (2 * K) p hp_pseudo
  let u : ℤ → E := fun k ↦
    if a ≤ k ∧ k ≤ a + ((2 * K : ℕ) : ℤ) then
      p (k - a).toNat - ((T : E → E)^[(k - a).toNat]) z
    else 0
  refine ⟨u, fun k ↦ ?_, fun k hklo hkhi ↦ ?_⟩
  · dsimp only [u]
    split_ifs with hk
    · exact hz (k - a).toNat (by omega)
    · rw [norm_zero]
      exact mul_nonneg hT.pos.le hg.le
  · let j : ℕ := (k - a).toNat
    have hjk : (k - a).toNat = j := rfl
    have hjk1 : (k + 1 - a).toNat = j + 1 := by omega
    have huk : u k = p j - ((T : E → E)^[j]) z := by
      simp only [u, show a ≤ k ∧ k ≤ a + ((2 * K : ℕ) : ℤ) by omega, and_self, ↓reduceIte, hjk]
    have huk1 : u (k + 1) = p (j + 1) - ((T : E → E)^[j + 1]) z := by
      simp only [u, show a ≤ k + 1 ∧ k + 1 ≤ a + ((2 * K : ℕ) : ℤ) by omega, and_self,
        ↓reduceIte, hjk1]
    rw [huk1, huk, hp_step, Function.iterate_succ_apply', map_sub,
      show a + (j : ℤ) = k by omega]
    abel

private noncomputable def tentGlue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℕ) (uBlock : ℤ → ℤ → E) (k : ℤ) : E :=
  tentWeight K (k / (K : ℤ)) k • uBlock (k / (K : ℤ)) k +
    tentWeight K (k / (K : ℤ) + 1) k • uBlock (k / (K : ℤ) + 1) k

private lemma tentGlue_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (hK : 1 ≤ K) (uBlock : ℤ → ℤ → E) (k : ℤ) :
    tentGlue K uBlock k = (1 - (k % (K : ℤ) : ℝ) / K) • uBlock (k / (K : ℤ)) k +
      ((k % (K : ℤ) : ℝ) / K) • uBlock (k / (K : ℤ) + 1) k := by
  let q := k / (K : ℤ)
  let r := k % (K : ℤ)
  obtain ⟨hr0, hrK, hkqr⟩ := int_ediv_emod_spec hK k
  have htw1 : tentWeight K q k = 1 - (r : ℝ) / K := by
    calc tentWeight K q k = tentWeight K q (q * (K : ℤ) + r) := congrArg (tentWeight K q) hkqr
      _ = 1 - (r : ℝ) / K := tentWeight_eval_left hK q r hr0 hrK
  have htw2 : tentWeight K (q + 1) k = (r : ℝ) / K := by
    calc tentWeight K (q + 1) k = tentWeight K (q + 1) (q * (K : ℤ) + r) :=
          congrArg (tentWeight K (q + 1)) hkqr
      _ = (r : ℝ) / K := tentWeight_eval_right hK q r hr0 hrK
  change tentWeight K q k • uBlock q k + tentWeight K (q + 1) k • uBlock (q + 1) k =
    (1 - (r : ℝ) / K) • uBlock q k + ((r : ℝ) / K) • uBlock (q + 1) k
  rw [htw1, htw2]

private lemma tentGlue_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (hK : 1 ≤ K) (uBlock : ℤ → ℤ → E) (k : ℤ) :
    tentGlue K uBlock (k + 1) = (1 - ((k % (K : ℤ) + 1 : ℤ) : ℝ) / K) •
        uBlock (k / (K : ℤ)) (k + 1) +
      (((k % (K : ℤ) + 1 : ℤ) : ℝ) / K) • uBlock (k / (K : ℤ) + 1) (k + 1) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let q := k / (K : ℤ)
  let r := k % (K : ℤ)
  obtain ⟨hr0, hrK, hkqr⟩ := int_ediv_emod_spec hK k
  rcases lt_or_eq_of_le (show r + 1 ≤ K by omega) with hr1 | hr1
  · have hqr1 := int_ediv_emod_eq_of_eq_mul_add
      (show k + 1 = q * (K : ℤ) + (r + 1) by dsimp only [q, r]; linarith) (by omega) hr1
    rw [tentGlue_eq hK uBlock (k + 1), hqr1.1, hqr1.2]
  · have hk1_eq : k + 1 = (q + 1) * (K : ℤ) := by
      rw [hkqr]; linear_combination hr1
    have hqr1 := int_ediv_emod_eq_of_eq_mul_add
      (show k + 1 = (q + 1) * (K : ℤ) + 0 by rw [hk1_eq, add_zero]) le_rfl (by omega)
    have htw1 : tentWeight K (q + 1) (k + 1) = 1 := by
      calc tentWeight K (q + 1) (k + 1)
          = tentWeight K (q + 1) ((q + 1) * (K : ℤ) + 0) :=
            congrArg (tentWeight K (q + 1)) (by rw [hk1_eq, add_zero])
        _ = 1 - ((0 : ℤ) : ℝ) / K := tentWeight_eval_left hK (q + 1) 0 le_rfl (by omega)
        _ = 1 := by simp
    have htw2 : tentWeight K (q + 1 + 1) (k + 1) = 0 := by
      calc tentWeight K (q + 1 + 1) (k + 1)
          = tentWeight K (q + 1 + 1) ((q + 1) * (K : ℤ)) :=
            congrArg (tentWeight K (q + 1 + 1)) hk1_eq
        _ = 0 := tentWeight_eval_far_right hK (q + 1)
    have hcoeff : ((r + 1 : ℤ) : ℝ) / K = 1 := by
      have hr1R : ((r + 1 : ℤ) : ℝ) = K := by exact_mod_cast hr1
      rw [hr1R, div_self hKpos.ne']
    change tentWeight K ((k + 1) / (K : ℤ)) (k + 1) • uBlock ((k + 1) / (K : ℤ)) (k + 1) +
        tentWeight K ((k + 1) / (K : ℤ) + 1) (k + 1) •
          uBlock ((k + 1) / (K : ℤ) + 1) (k + 1) =
      (1 - ((r + 1 : ℤ) : ℝ) / K) • uBlock q (k + 1) +
        (((r + 1 : ℤ) : ℝ) / K) • uBlock (q + 1) (k + 1)
    rw [hqr1.1, htw1, htw2, hcoeff]
    simp only [one_smul, zero_smul, add_zero, sub_self, zero_add]

private lemma tentGlue_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (hK : 1 ≤ K) {uBlock : ℤ → ℤ → E} {B : ℝ}
    (hu_norm : ∀ m k : ℤ, ‖uBlock m k‖ ≤ B) (k : ℤ) :
    ‖tentGlue K uBlock k‖ ≤ B := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hr0 : (0 : ℝ) ≤ (k % (K : ℤ) : ℝ) :=
    Int.cast_nonneg (Int.emod_nonneg k (by positivity))
  have hrK : (k % (K : ℤ) : ℝ) ≤ K := Int.cast_le.mpr (Int.emod_lt_of_pos k (by positivity)).le
  have hc0 : 0 ≤ 1 - (k % (K : ℤ) : ℝ) / K := sub_nonneg.mpr ((div_le_one hKpos).mpr hrK)
  have hc1 : 0 ≤ (k % (K : ℤ) : ℝ) / K := div_nonneg hr0 hKpos.le
  rw [tentGlue_eq hK uBlock k]
  calc ‖(1 - (k % (K : ℤ) : ℝ) / K) • uBlock (k / (K : ℤ)) k +
          ((k % (K : ℤ) : ℝ) / K) • uBlock (k / (K : ℤ) + 1) k‖
      ≤ ‖(1 - (k % (K : ℤ) : ℝ) / K) • uBlock (k / (K : ℤ)) k‖ +
          ‖((k % (K : ℤ) : ℝ) / K) • uBlock (k / (K : ℤ) + 1) k‖ := norm_add_le _ _
    _ = (1 - (k % (K : ℤ) : ℝ) / K) * ‖uBlock (k / (K : ℤ)) k‖ +
          ((k % (K : ℤ) : ℝ) / K) * ‖uBlock (k / (K : ℤ) + 1) k‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc0, Real.norm_of_nonneg hc1]
    _ ≤ (1 - (k % (K : ℤ) : ℝ) / K) * B + ((k % (K : ℤ) : ℝ) / K) * B :=
        add_le_add (mul_le_mul_of_nonneg_left (hu_norm _ _) hc0)
          (mul_le_mul_of_nonneg_left (hu_norm _ _) hc1)
    _ = B := by ring

private lemma exists_approx_fwdDiff_rightInv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E ≃L[ℝ] E} {L : ℝ} (hT : HasFiniteLipschitzShadowingWith T L)
    {K : ℕ} (hK : 1 ≤ K) (g : BoundedContinuousFunction ℤ E) :
    ∃ u : BoundedContinuousFunction ℤ E, ‖u‖ ≤ L * ‖g‖ ∧
      ‖fwdDiffCLM T u - g‖ ≤ (2 * L / (K : ℝ)) * ‖g‖ := by
  have hL : 0 < L := hT.pos
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hgpos
  · have hgn : g = 0 := norm_eq_zero.mp hg0.symm
    exact ⟨0, by simp [hgn], by simp [hgn]⟩
  · choose uBlock hu_norm hu_eq using fun m : ℤ ↦ exists_block_fwdDiff_eq hT g m hK hgpos
    let uRaw : ℤ → E := tentGlue K uBlock
    have huRaw_bd : ∀ k : ℤ, ‖uRaw k‖ ≤ L * ‖g‖ := tentGlue_norm_le hK hu_norm
    let u : BoundedContinuousFunction ℤ E :=
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete uRaw (L * ‖g‖) huRaw_bd
    refine ⟨u, (BoundedContinuousFunction.norm_le (mul_nonneg hL.le hgpos.le)).mpr huRaw_bd,
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun k ↦ ?_⟩
    let q := k / (K : ℤ)
    let r := k % (K : ℤ)
    obtain ⟨hr0, hrK, hkqr⟩ := int_ediv_emod_spec hK k
    have hstep_q : T (uBlock q k) + g k = uBlock q (k + 1) := by
      rw [← hu_eq q k (by nlinarith) (by nlinarith)]; abel
    have hstep_q1 : T (uBlock (q + 1) k) + g k = uBlock (q + 1) (k + 1) := by
      rw [← hu_eq (q + 1) k (by nlinarith) (by nlinarith)]; abel
    change ‖uRaw (k + 1) - T (uRaw k) - g k‖ ≤ 2 * L / (K : ℝ) * ‖g‖
    have hdiff : uRaw (k + 1) - T (uRaw k) - g k =
        (K : ℝ)⁻¹ • (uBlock (q + 1) (k + 1) - uBlock q (k + 1)) := by
      rw [show uRaw (k + 1) = tentGlue K uBlock (k + 1) from rfl,
        show uRaw k = tentGlue K uBlock k from rfl,
        tentGlue_succ hK uBlock k, tentGlue_eq hK uBlock k, map_add, map_smul, map_smul]
      have hg_split : g k = (1 - (r : ℝ) / K) • g k + ((r : ℝ) / K) • g k := by
        rw [← add_smul, sub_add_cancel, one_smul]
      calc (1 - ((r + 1 : ℤ) : ℝ) / K) • uBlock q (k + 1) +
              (((r + 1 : ℤ) : ℝ) / K) • uBlock (q + 1) (k + 1) -
              ((1 - (r : ℝ) / K) • T (uBlock q k) + ((r : ℝ) / K) • T (uBlock (q + 1) k)) - g k
          = (1 - ((r + 1 : ℤ) : ℝ) / K) • uBlock q (k + 1) +
              (((r + 1 : ℤ) : ℝ) / K) • uBlock (q + 1) (k + 1) -
              ((1 - (r : ℝ) / K) • (T (uBlock q k) + g k) +
                ((r : ℝ) / K) • (T (uBlock (q + 1) k) + g k)) := by
            conv_lhs => arg 2; rw [hg_split]
            simp only [smul_add]; abel
        _ = (1 - ((r + 1 : ℤ) : ℝ) / K - (1 - (r : ℝ) / K)) • uBlock q (k + 1) +
              (((r + 1 : ℤ) : ℝ) / K - (r : ℝ) / K) • uBlock (q + 1) (k + 1) := by
            rw [hstep_q, hstep_q1]; simp only [sub_smul]; abel
        _ = (-(K : ℝ)⁻¹) • uBlock q (k + 1) + (K : ℝ)⁻¹ • uBlock (q + 1) (k + 1) := by
            push_cast; congr 2 <;> ring
        _ = (K : ℝ)⁻¹ • (uBlock (q + 1) (k + 1) - uBlock q (k + 1)) := by
            rw [smul_sub, neg_smul]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le)]
    calc (K : ℝ)⁻¹ * ‖uBlock (q + 1) (k + 1) - uBlock q (k + 1)‖
        ≤ (K : ℝ)⁻¹ * (‖uBlock (q + 1) (k + 1)‖ + ‖uBlock q (k + 1)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hKpos.le)
      _ ≤ (K : ℝ)⁻¹ * (L * ‖g‖ + L * ‖g‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hu_norm _ _) (hu_norm _ _))
            (inv_nonneg.mpr hKpos.le)
      _ = 2 * L / (K : ℝ) * ‖g‖ := by ring

private lemma homeo_zpow_add_one_apply {E : Type*} [TopologicalSpace E]
    (F : E ≃ₜ E) (k : ℤ) (z : E) : (F ^ (k + 1)) z = F ((F ^ k) z) := by
  rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]

private lemma homeo_zpow_sub_one_apply {E : Type*} [TopologicalSpace E]
    (F : E ≃ₜ E) (k : ℤ) (z : E) : (F ^ (k - 1)) z = F.symm ((F ^ k) z) := by
  rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Homeomorph.mul_apply]
  rfl

/-- Quantitative Bernardes–Peris theorem: if a continuous linear automorphism `T : E ≃L[ℝ] E` of a
real Banach space `E` satisfies finite Lipschitz shadowing with constant `L`, then `T.toHomeomorph`
satisfies two-sided Lipschitz shadowing with constant `2 * L`. -/
theorem hasTwoSidedLipschitzShadowingWith_of_hasFiniteLipschitzShadowingWith
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : E ≃L[ℝ] E} {L : ℝ} (hT : HasFiniteLipschitzShadowingWith T L) :
    HasTwoSidedLipschitzShadowingWith T.toHomeomorph (2 * L) := by
  have hL : 0 < L := hT.pos
  refine ⟨by linarith, fun d hd y hy ↦ ?_⟩
  obtain ⟨K, hKgt⟩ := exists_nat_gt (4 * L)
  have hKpos : (0 : ℝ) < K := lt_trans (by linarith) hKgt
  have hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.mp hKpos)
  let κ : ℝ := 2 * L / (K : ℝ)
  have hκ0 : 0 ≤ κ := by positivity
  have hκ_half : κ < 1 / 2 := (div_lt_iff₀ hKpos).mpr (by linarith)
  have hκ1 : κ < 1 := lt_trans hκ_half (by norm_num)
  let w : BoundedContinuousFunction ℤ E :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun k : ℤ ↦ y (k + 1) - T (y k)) d fun k ↦ hy k
  have hw_norm : ‖w‖ ≤ d := (BoundedContinuousFunction.norm_le hd.le).mpr fun k ↦ hy k
  choose approxInv hAI_norm hAI_err using fun g : BoundedContinuousFunction ℤ E ↦
    exists_approx_fwdDiff_rightInv hT hK g
  let wSeq : ℕ → BoundedContinuousFunction ℤ E :=
    Nat.rec w (fun _ prev ↦ prev - fwdDiffCLM T (approxInv prev))
  let uSeq : ℕ → BoundedContinuousFunction ℤ E := fun j ↦ approxInv (wSeq j)
  have hw_bd : ∀ j : ℕ, ‖wSeq j‖ ≤ κ ^ j * ‖w‖ := fun j ↦ by
    induction j with
    | zero => simp [wSeq]
    | succ j ih =>
      calc ‖wSeq (j + 1)‖ = ‖fwdDiffCLM T (approxInv (wSeq j)) - wSeq j‖ := norm_sub_rev _ _
        _ ≤ κ * ‖wSeq j‖ := hAI_err (wSeq j)
        _ ≤ κ * (κ ^ j * ‖w‖) := mul_le_mul_of_nonneg_left ih hκ0
        _ = κ ^ (j + 1) * ‖w‖ := by rw [pow_succ']; ring
  obtain ⟨uInf, huInf_eq, huInf_norm⟩ := geom_sum_telescoping (fwdDiffCLM T) w hL.le hκ0 hκ1
    uSeq wSeq rfl (fun j ↦ by dsimp only [uSeq, wSeq]; abel) hw_bd fun j ↦ hAI_norm (wSeq j)
  have huInf_le : ‖uInf‖ ≤ 2 * L * d := by
    have hinv_le : (1 - κ)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hκ1)]
      linarith
    calc ‖uInf‖ ≤ L * (1 - κ)⁻¹ * ‖w‖ := huInf_norm
      _ ≤ L * 2 * d := mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hL.le) hw_norm
          (norm_nonneg w) (by positivity)
      _ = 2 * L * d := by ring
  refine ⟨y 0 - uInf 0, fun k ↦ ?_⟩
  have hstep : ∀ n : ℤ, y (n + 1) - uInf (n + 1) = T (y n - uInf n) := fun n ↦ by
    have hn : uInf (n + 1) - T (uInf n) = w n := by
      simpa only [fwdDiffCLM_apply] using DFunLike.congr_fun huInf_eq n
    change uInf (n + 1) - T (uInf n) = y (n + 1) - T (y n) at hn
    rw [map_sub]
    calc y (n + 1) - uInf (n + 1) = (y (n + 1) - T (y n)) - (uInf (n + 1) - T (uInf n)) +
          (T (y n) - T (uInf n)) := by abel
      _ = T (y n) - T (uInf n) := by rw [hn, sub_self, zero_add]
  have horb : ∀ n : ℤ, y n - uInf n = (T.toHomeomorph ^ n) (y 0 - uInf 0) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [homeo_zpow_add_one_apply, ← ih]
      exact hstep (i : ℤ)
    | pred i ih =>
      have hsub := hstep (-(i : ℤ) - 1)
      rw [sub_add_cancel] at hsub
      have hsymm : y (-(i : ℤ) - 1) - uInf (-(i : ℤ) - 1) =
          T.symm (y (-(i : ℤ)) - uInf (-(i : ℤ))) :=
        T.injective (by rw [T.apply_symm_apply, ← hsub])
      rw [hsymm, ih, show -(i : ℤ) - 1 = -(i : ℤ) - 1 from rfl, homeo_zpow_sub_one_apply]
      rfl
  rw [← horb k, sub_sub_cancel]
  exact (uInf.norm_coe_le_norm k).trans huInf_le

private lemma clm_iterate_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (c : ℝ) (k : ℕ) (z : E) :
    ((T : E → E)^[k]) (c • z) = c • ((T : E → E)^[k]) z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

/-- By linearity rescaling at `ε = 1`, any continuous linear operator `T : E →L[ℝ] E` with the
qualitative finite shadowing property satisfies finite Lipschitz shadowing with constant `L = d₁⁻¹`
for a `1`-shadowing threshold `d₁ > 0`. -/
theorem hasFiniteLipschitzShadowingWith_of_hasFiniteShadowing
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} (hT : HasFiniteShadowing T) :
    ∃ L : ℝ, HasFiniteLipschitzShadowingWith T L := by
  obtain ⟨d₁, hd₁, h₁⟩ := hT 1 one_pos
  refine ⟨d₁⁻¹, inv_pos.mpr hd₁, fun d hd N y hy ↦ ?_⟩
  let y' : ℕ → E := fun k ↦ (d₁ / d) • y k
  have hy' : IsFiniteDeltaPseudotrajectory T d₁ N y' := fun k hk ↦ by
    have hstep : y' (k + 1) - T (y' k) = (d₁ / d) • (y (k + 1) - T (y k)) := by
      dsimp only [y']; rw [map_smul, smul_sub]
    rw [hstep, norm_smul, Real.norm_of_nonneg (div_nonneg hd₁.le hd.le)]
    calc (d₁ / d) * ‖y (k + 1) - T (y k)‖ ≤ (d₁ / d) * d :=
          mul_le_mul_of_nonneg_left (hy k hk) (div_nonneg hd₁.le hd.le)
      _ = d₁ := div_mul_cancel₀ d₁ hd.ne'
  obtain ⟨z', hz'⟩ := h₁ N y' hy'
  refine ⟨(d / d₁) • z', fun k hk ↦ ?_⟩
  have hdiff : y k - ((T : E → E)^[k]) ((d / d₁) • z') =
      (d / d₁) • (y' k - ((T : E → E)^[k]) z') := by
    rw [clm_iterate_smul, smul_sub, smul_smul,
      show (d / d₁) * (d₁ / d) = 1 by field_simp [hd.ne', hd₁.ne'], one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hd.le hd₁.le)]
  calc (d / d₁) * ‖y' k - ((T : E → E)^[k]) z'‖ ≤ (d / d₁) * 1 :=
        mul_le_mul_of_nonneg_left (hz' k hk) (div_nonneg hd.le hd₁.le)
    _ = d₁⁻¹ * d := by ring

/-- Qualitative Bernardes–Peris theorem: if a continuous linear automorphism `T : E ≃L[ℝ] E` of a
real Banach space `E` has the finite shadowing property, then `T.toHomeomorph` has the two-sided
shadowing property. -/
theorem hasBiInfiniteShadowing_of_hasFiniteShadowing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : E ≃L[ℝ] E} (hT : HasFiniteShadowing T) :
    HasBiInfiniteShadowing T.toHomeomorph := by
  obtain ⟨L, hL⟩ := hasFiniteLipschitzShadowingWith_of_hasFiniteShadowing
    (T := (T : E →L[ℝ] E)) hT
  exact (hasTwoSidedLipschitzShadowingWith_of_hasFiniteLipschitzShadowingWith
    hL).hasBiInfiniteShadowing

end FiniteInfiniteShadowing

section BirkhoffErrorHalving

/-- Finite-horizon Birkhoff error halving: if `T : X →L[ℝ] X` on a real Banach space `X` admits,
for every forcing `w : X` and horizon `N ≥ 1`, a finite recurrence solution `v : Fin (N + 1) → X`
with `v (k + 1) = T (v k) + w` and `‖v k‖ ≤ M₀ * ‖w‖`, then for every `w : X` there exists `u : X`
satisfying `u - T u = w` and `‖u‖ ≤ 2 * M₀ * ‖w‖`. -/
theorem birkhoffErrorHalving
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : X →L[ℝ] X} {M₀ : ℝ} (hM₀ : 0 < M₀)
    (hrec : ∀ (w : X) (N : ℕ), 1 ≤ N →
      ∃ v : Fin (N + 1) → X,
        (∀ k : Fin N, v k.succ = T (v k.castSucc) + w) ∧
        (∀ k : Fin (N + 1), ‖v k‖ ≤ M₀ * ‖w‖)) :
    ∀ w : X, ∃ u : X, u - T u = w ∧ ‖u‖ ≤ 2 * M₀ * ‖w‖ := by
  intro w
  obtain ⟨N, hNgt⟩ := exists_nat_gt (4 * M₀)
  have hNpos : (0 : ℝ) < N := lt_trans (by linarith) hNgt
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.cast_pos.mp hNpos)
  let κ : ℝ := 2 * M₀ / (N : ℝ)
  have hκ0 : 0 ≤ κ := by positivity
  have hκ_half : κ < 1 / 2 := (div_lt_iff₀ hNpos).mpr (by linarith)
  have hκ1 : κ < 1 := lt_trans hκ_half (by norm_num)
  choose chooseV hv_rec hv_bd using fun g : X ↦ hrec g N hN
  let uOf : X → X := fun g ↦ (N : ℝ)⁻¹ • ∑ k : Fin N, chooseV g k.castSucc
  let wNext : X → X := fun g ↦ (N : ℝ)⁻¹ • (chooseV g (Fin.last N) - chooseV g 0)
  have huOf_bd : ∀ g : X, ‖uOf g‖ ≤ M₀ * ‖g‖ := fun g ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, chooseV g k.castSucc‖
        ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖chooseV g k.castSucc‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (M₀ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hv_bd g k.castSucc)
            (inv_nonneg.mpr hNpos.le)
      _ = (N : ℝ)⁻¹ * ((N : ℝ) * (M₀ * ‖g‖)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = M₀ * ‖g‖ := by
          rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have hwNext_bd : ∀ g : X, ‖wNext g‖ ≤ κ * ‖g‖ := fun g ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * ‖chooseV g (Fin.last N) - chooseV g 0‖
        ≤ (N : ℝ)⁻¹ * (‖chooseV g (Fin.last N)‖ + ‖chooseV g 0‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * (M₀ * ‖g‖ + M₀ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hv_bd g _) (hv_bd g _))
            (inv_nonneg.mpr hNpos.le)
      _ = κ * ‖g‖ := by simp only [κ]; ring
  have htel_step : ∀ g : X, (ContinuousLinearMap.id ℝ X - T) (uOf g) = g - wNext g := fun g ↦ by
    have hdiff_sum : (∑ k : Fin N, chooseV g k.castSucc) - ∑ k : Fin N, chooseV g k.succ =
        chooseV g 0 - chooseV g (Fin.last N) := by
      have h12 : (∑ k : Fin N, chooseV g k.castSucc) + chooseV g (Fin.last N) =
          chooseV g 0 + ∑ k : Fin N, chooseV g k.succ :=
        (Fin.sum_univ_castSucc (chooseV g)).symm.trans (Fin.sum_univ_succ (chooseV g))
      calc (∑ k : Fin N, chooseV g k.castSucc) - ∑ k : Fin N, chooseV g k.succ
          = ((∑ k : Fin N, chooseV g k.castSucc) + chooseV g (Fin.last N)) -
              (chooseV g (Fin.last N) + ∑ k : Fin N, chooseV g k.succ) := by abel
        _ = (chooseV g 0 + ∑ k : Fin N, chooseV g k.succ) -
              (chooseV g (Fin.last N) + ∑ k : Fin N, chooseV g k.succ) := by rw [h12]
        _ = chooseV g 0 - chooseV g (Fin.last N) := by abel
    have hTsum : T (∑ k : Fin N, chooseV g k.castSucc) =
        (∑ k : Fin N, chooseV g k.succ) - (N : ℝ) • g := by
      calc T (∑ k : Fin N, chooseV g k.castSucc)
          = ∑ k : Fin N, T (chooseV g k.castSucc) := map_sum T _ _
        _ = ∑ k : Fin N, (chooseV g k.succ - g) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hv_rec g k]; abel
        _ = (∑ k : Fin N, chooseV g k.succ) - (N : ℝ) • g := by
            rw [Finset.sum_sub_distrib]; simp [Finset.sum_const, Nat.cast_smul_eq_nsmul]
    rw [sub_apply, ContinuousLinearMap.id_apply]
    dsimp only [uOf, wNext]
    rw [map_smul, hTsum, ← smul_sub]
    calc (N : ℝ)⁻¹ • ((∑ k : Fin N, chooseV g k.castSucc) -
            ((∑ k : Fin N, chooseV g k.succ) - (N : ℝ) • g))
        = (N : ℝ)⁻¹ • ((N : ℝ) • g - (chooseV g (Fin.last N) - chooseV g 0)) := by
          congr 1
          calc (∑ k : Fin N, chooseV g k.castSucc) -
                  ((∑ k : Fin N, chooseV g k.succ) - (N : ℝ) • g)
              = ((∑ k : Fin N, chooseV g k.castSucc) - ∑ k : Fin N, chooseV g k.succ) +
                  (N : ℝ) • g := by abel
            _ = (N : ℝ) • g - (chooseV g (Fin.last N) - chooseV g 0) := by
                rw [hdiff_sum]; abel
      _ = g - (N : ℝ)⁻¹ • (chooseV g (Fin.last N) - chooseV g 0) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
  let wSeq : ℕ → X := Nat.rec w (fun _ prev ↦ wNext prev)
  let uSeq : ℕ → X := fun j ↦ uOf (wSeq j)
  have hw_bd : ∀ j : ℕ, ‖wSeq j‖ ≤ κ ^ j * ‖w‖ := fun j ↦ by
    induction j with
    | zero => simp [wSeq]
    | succ j ih =>
      calc ‖wSeq (j + 1)‖ = ‖wNext (wSeq j)‖ := rfl
        _ ≤ κ * ‖wSeq j‖ := hwNext_bd (wSeq j)
        _ ≤ κ * (κ ^ j * ‖w‖) := mul_le_mul_of_nonneg_left ih hκ0
        _ = κ ^ (j + 1) * ‖w‖ := by rw [pow_succ']; ring
  obtain ⟨u, hu_eq, hu_norm⟩ := geom_sum_telescoping (ContinuousLinearMap.id ℝ X - T) w
    hM₀.le hκ0 hκ1 uSeq wSeq rfl (fun j ↦ htel_step (wSeq j)) hw_bd fun j ↦ huOf_bd (wSeq j)
  have hinv_le : (1 - κ)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hκ1)]
    linarith
  refine ⟨u, by simpa using hu_eq, hu_norm.trans ?_⟩
  calc M₀ * (1 - κ)⁻¹ * ‖w‖ ≤ M₀ * 2 * ‖w‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hM₀.le) (norm_nonneg w)
    _ = 2 * M₀ * ‖w‖ := by ring

end BirkhoffErrorHalving

section LyusternikGravesCorrection

/-- Quantitative Lyusternik–Graves successive-corrections theorem: if `L : X →L[ℝ] Y` is a bounded
linear operator from a real Banach space `X` into a real normed space `Y` admitting preimages with
bound `‖q‖ ≤ K * ‖w‖`, and `N : X → Y` is `μ`-Lipschitz on `Metric.closedBall 0 ρ` with
`θ := K * μ < 1` and `K * ‖N 0‖ / (1 - θ) ≤ ρ`, then there exists `u : X` such that `L u = N u`
and `‖u‖ ≤ K * ‖N 0‖ / (1 - θ) ≤ ρ`. -/
theorem lyusternikGravesCorrection
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : X →L[ℝ] Y} {K : ℝ} (hK : 0 < K)
    (hsurj : ∀ w : Y, ∃ q : X, L q = w ∧ ‖q‖ ≤ K * ‖w‖)
    {ρ : ℝ} (hρ : 0 < ρ) {N : X → Y} {μ : ℝ} (hμ : 0 ≤ μ)
    (hN : LipschitzOnWith ⟨μ, hμ⟩ N (Metric.closedBall (0 : X) ρ))
    (hθ : K * μ < 1) (hball : K * ‖N 0‖ / (1 - K * μ) ≤ ρ) :
    ∃ u : X, L u = N u ∧ ‖u‖ ≤ K * ‖N 0‖ / (1 - K * μ) ∧ ‖u‖ ≤ ρ := by
  let θ : ℝ := K * μ
  have hθ0 : 0 ≤ θ := mul_nonneg hK.le hμ
  choose qf hqf_eq hqf_norm using hsurj
  let step : ℕ → X × X := Nat.rec (0, qf (N 0)) fun _ p ↦
    let uCur := p.1 + p.2
    (uCur, qf (N uCur - N p.1))
  let uSeq : ℕ → X := fun j ↦ (step j).1
  let qSeq : ℕ → X := fun j ↦ (step j).2
  have hu0 : uSeq 0 = 0 := rfl
  have hq0 : qSeq 0 = qf (N 0) := rfl
  have hu_succ : ∀ j : ℕ, uSeq (j + 1) = uSeq j + qSeq j := fun _ ↦ rfl
  have hq_succ : ∀ j : ℕ, qSeq (j + 1) = qf (N (uSeq (j + 1)) - N (uSeq j)) := fun _ ↦ rfl
  have hgeom_part_le : ∀ m : ℕ, K * ‖N 0‖ * (∑ i ∈ Finset.range m, θ ^ i) ≤ ρ := fun m ↦ by
    have hsum_le : ∑ i ∈ Finset.range m, θ ^ i ≤ (1 - θ)⁻¹ :=
      ((summable_geometric_of_lt_one hθ0 hθ).sum_le_tsum (Finset.range m)
        fun _ _ ↦ pow_nonneg hθ0 _).trans_eq (tsum_geometric_of_lt_one hθ0 hθ)
    have hKN0 : 0 ≤ K * ‖N 0‖ := mul_nonneg hK.le (norm_nonneg _)
    calc K * ‖N 0‖ * (∑ i ∈ Finset.range m, θ ^ i)
        ≤ K * ‖N 0‖ * (1 - θ)⁻¹ := mul_le_mul_of_nonneg_left hsum_le hKN0
      _ = K * ‖N 0‖ / (1 - K * μ) := (div_eq_mul_inv _ _).symm
      _ ≤ ρ := hball
  have hbounds : ∀ j : ℕ,
      ‖uSeq j‖ ≤ K * ‖N 0‖ * (∑ i ∈ Finset.range j, θ ^ i) ∧
        ‖qSeq j‖ ≤ K * ‖N 0‖ * θ ^ j := fun j ↦ by
    induction j with
    | zero =>
      refine ⟨by simp [hu0], ?_⟩
      simpa only [hq0, pow_zero, mul_one] using hqf_norm (N 0)
    | succ j ih =>
      have hu1_le : ‖uSeq (j + 1)‖ ≤ K * ‖N 0‖ * (∑ i ∈ Finset.range (j + 1), θ ^ i) := by
        rw [hu_succ]
        calc ‖uSeq j + qSeq j‖ ≤ ‖uSeq j‖ + ‖qSeq j‖ := norm_add_le _ _
          _ ≤ K * ‖N 0‖ * (∑ i ∈ Finset.range j, θ ^ i) + K * ‖N 0‖ * θ ^ j :=
              add_le_add ih.1 ih.2
          _ = K * ‖N 0‖ * (∑ i ∈ Finset.range (j + 1), θ ^ i) := by
              rw [Finset.sum_range_succ, mul_add]
      have hu_ball : uSeq j ∈ Metric.closedBall (0 : X) ρ := by
        rcases j with _ | j
        · simpa only [hu0] using Metric.mem_closedBall_self hρ.le
        · exact Metric.mem_closedBall.mpr
            (by rw [dist_zero_right]; exact ih.1.trans (hgeom_part_le _))
      have hu1_ball : uSeq (j + 1) ∈ Metric.closedBall (0 : X) ρ :=
        Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]
          exact hu1_le.trans (hgeom_part_le (j + 1)))
      refine ⟨hu1_le, ?_⟩
      rw [hq_succ]
      have hlip : ‖N (uSeq (j + 1)) - N (uSeq j)‖ ≤ μ * ‖qSeq j‖ := by
        have hd := hN.dist_le_mul (uSeq (j + 1)) hu1_ball (uSeq j) hu_ball
        rw [dist_eq_norm, dist_eq_norm, hu_succ, add_sub_cancel_left] at hd
        exact hd
      calc ‖qf (N (uSeq (j + 1)) - N (uSeq j))‖
          ≤ K * ‖N (uSeq (j + 1)) - N (uSeq j)‖ := hqf_norm _
        _ ≤ K * (μ * ‖qSeq j‖) := mul_le_mul_of_nonneg_left hlip hK.le
        _ ≤ K * (μ * (K * ‖N 0‖ * θ ^ j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih.2 hμ) hK.le
        _ = K * ‖N 0‖ * θ ^ (j + 1) := by
            simp only [θ, pow_succ]
            ring
  have hL_approx : ∀ j : ℕ, L (uSeq (j + 1)) = N (uSeq j) := fun j ↦ by
    induction j with
    | zero =>
      rw [hu_succ, hu0, zero_add, hq0, hqf_eq]
    | succ j ih =>
      rw [hu_succ (j + 1), map_add, ih, hq_succ, hqf_eq]
      abel
  have hq_geom : Summable fun j : ℕ ↦ (K * ‖N 0‖) * θ ^ j :=
    (summable_geometric_of_lt_one hθ0 hθ).mul_left (K * ‖N 0‖)
  have hqn : Summable fun j : ℕ ↦ ‖qSeq j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ (hbounds j).2) hq_geom
  have hq_sum : Summable qSeq := Summable.of_norm hqn
  let u : X := ∑' j : ℕ, qSeq j
  have hu_eq_sum : ∀ m : ℕ, uSeq m = ∑ i ∈ Finset.range m, qSeq i := fun m ↦ by
    induction m with
    | zero => simp [hu0]
    | succ m ih => rw [hu_succ, ih, Finset.sum_range_succ]
  have hu_tend : Tendsto uSeq atTop (𝓝 u) :=
    hq_sum.hasSum.tendsto_sum_nat.congr fun m ↦ (hu_eq_sum m).symm
  have hu1_tend : Tendsto (fun j : ℕ ↦ uSeq (j + 1)) atTop (𝓝 u) :=
    (tendsto_add_atTop_iff_nat 1).2 hu_tend
  have hu_norm : ‖u‖ ≤ K * ‖N 0‖ / (1 - K * μ) := by
    refine (norm_tsum_le_tsum_norm hqn).trans <|
      (hqn.tsum_le_tsum (fun j ↦ (hbounds j).2) hq_geom).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hθ0 hθ, ← div_eq_mul_inv]
  have hu_rho : ‖u‖ ≤ ρ := hu_norm.trans hball
  have hu_ball : u ∈ Metric.closedBall (0 : X) ρ :=
    Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hu_rho)
  have hN_tend : Tendsto (fun j : ℕ ↦ N (uSeq j)) atTop (𝓝 (N u)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu_tend).const_mul μ)
    have huj_ball : uSeq j ∈ Metric.closedBall (0 : X) ρ :=
      Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact (hbounds j).1.trans (hgeom_part_le j))
    have hd := hN.dist_le_mul (uSeq j) huj_ball u hu_ball
    rw [dist_eq_norm, dist_eq_norm] at hd
    exact hd
  have hL_tend : Tendsto (fun j : ℕ ↦ L (uSeq (j + 1))) atTop (𝓝 (L u)) :=
    L.continuous.continuousAt.tendsto.comp hu1_tend
  have hL_eq : L u = N u := tendsto_nhds_unique hL_tend (by simpa only [hL_approx] using hN_tend)
  exact ⟨u, hL_eq, hu_norm, hu_rho⟩

end LyusternikGravesCorrection

section Witnesses

/-- Scaling automorphism `x ↦ (2 : ℝ) • x` on a real seminormed space. -/
noncomputable def doubleCLE (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)

/-- Defining formula for `PaperLib.Dynamics.doubleCLE`. -/
lemma doubleCLE_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    doubleCLE E = ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero) := by rfl

@[simp, grind =]
lemma doubleCLE_apply (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    doubleCLE E x = (2 : ℝ) • x := by rfl

@[simp, grind =]
lemma doubleCLE_symm_apply (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    (doubleCLE E).symm x = (2 : ℝ)⁻¹ • x := by rfl

private lemma doubleCLE_iterate (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (x : E) : ((doubleCLE E : E → E)^[k]) x = (2 : ℝ) ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, doubleCLE_apply, smul_smul, pow_succ']

/-- Positive finite-shadowing witness: `doubleCLE E` satisfies finite Lipschitz shadowing with
constant `1` on any real seminormed space `E`. -/
theorem hasFiniteLipschitzShadowingWith_doubleCLE (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    HasFiniteLipschitzShadowingWith (doubleCLE E) 1 := by
  refine ⟨one_pos, fun d hd N y hy ↦ ?_⟩
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  let z : E := ((2 : ℝ)⁻¹ ^ N) • y N
  have hstep : ∀ m : ℕ, m ≤ N → ‖y (N - m) - ((doubleCLE E : E → E)^[N - m]) z‖ ≤ d := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero, doubleCLE_iterate, z, smul_smul, ← mul_pow,
        mul_inv_cancel₀ h2ne, one_pow, one_smul, sub_self, norm_zero]
      exact hd.le
    | succ m ih =>
      have hk_lt : N - (m + 1) < N := by omega
      have hsucc_eq : N - (m + 1) + 1 = N - m := by omega
      have hih : ‖y (N - (m + 1) + 1) - ((doubleCLE E : E → E)^[N - (m + 1) + 1]) z‖ ≤ d := by
        simpa only [hsucc_eq] using ih (by omega)
      have herr := hy (N - (m + 1)) hk_lt
      have hident : y (N - (m + 1)) - ((doubleCLE E : E → E)^[N - (m + 1)]) z =
          (2 : ℝ)⁻¹ • ((y (N - (m + 1) + 1) - ((doubleCLE E : E → E)^[N - (m + 1) + 1]) z) -
            (y (N - (m + 1) + 1) - doubleCLE E (y (N - (m + 1))))) := by
        simp only [doubleCLE_iterate, doubleCLE_apply, pow_succ', smul_sub, smul_smul]
        rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul, one_smul]
        abel
      rw [hident, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (2 : ℝ)⁻¹ * ‖(y (N - (m + 1) + 1) - ((doubleCLE E : E → E)^[N - (m + 1) + 1]) z) -
              (y (N - (m + 1) + 1) - doubleCLE E (y (N - (m + 1))))‖
          ≤ (2 : ℝ)⁻¹ * (‖y (N - (m + 1) + 1) - ((doubleCLE E : E → E)^[N - (m + 1) + 1]) z‖ +
              ‖y (N - (m + 1) + 1) - doubleCLE E (y (N - (m + 1)))‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ ≤ (2 : ℝ)⁻¹ * (d + d) :=
            mul_le_mul_of_nonneg_left (add_le_add hih herr) (by positivity)
        _ = d := by ring
  refine ⟨z, fun k hk ↦ ?_⟩
  simpa only [one_mul, show N - (N - k) = k by omega] using hstep (N - k) (Nat.sub_le N k)

/-- Positive two-sided shadowing witness: on any real Banach space `E`, `(doubleCLE E).toHomeomorph`
satisfies two-sided Lipschitz shadowing with constant `2`. -/
theorem hasTwoSidedLipschitzShadowingWith_doubleCLE (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    HasTwoSidedLipschitzShadowingWith (doubleCLE E).toHomeomorph 2 := by
  simpa only [mul_one] using hasTwoSidedLipschitzShadowingWith_of_hasFiniteLipschitzShadowingWith
    (hasFiniteLipschitzShadowingWith_doubleCLE E)

private lemma doubleCLE_ne_refl (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    doubleCLE E ≠ ContinuousLinearEquiv.refl ℝ E := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have heq : (2 : ℝ) • v = v := by
    simpa [doubleCLE_apply] using DFunLike.congr_fun h v
  have hzero : (2 - 1 : ℝ) • v = 0 := by rw [sub_smul, one_smul, heq, sub_self]
  norm_num at hzero
  exact hv hzero

/-- Non-vacuity witness for finite Lipschitz shadowing on any nontrivial real normed space `E`. -/
theorem exists_nontrivial_hasFiniteLipschitzShadowingWith (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (T : E ≃L[ℝ] E) (L : ℝ),
      T ≠ ContinuousLinearEquiv.refl ℝ E ∧ HasFiniteLipschitzShadowingWith T L :=
  ⟨doubleCLE E, 1, doubleCLE_ne_refl E, hasFiniteLipschitzShadowingWith_doubleCLE E⟩

/-- Non-vacuity witness for two-sided Lipschitz shadowing on any nontrivial real Banach space. -/
theorem exists_nontrivial_hasTwoSidedLipschitzShadowingWith (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (T : E ≃L[ℝ] E) (L : ℝ),
      T ≠ ContinuousLinearEquiv.refl ℝ E ∧ HasTwoSidedLipschitzShadowingWith T.toHomeomorph L :=
  ⟨doubleCLE E, 2, doubleCLE_ne_refl E, hasTwoSidedLipschitzShadowingWith_doubleCLE E⟩

/-- Negative witness: on any nontrivial real normed space `E`, `ContinuousLinearEquiv.refl ℝ E`
fails `HasFiniteLipschitzShadowingWith` for every `L : ℝ`, via unit-speed linear drift. -/
theorem not_hasFiniteLipschitzShadowingWith_refl (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (L : ℝ) :
    ¬ HasFiniteLipschitzShadowingWith (ContinuousLinearEquiv.refl ℝ E) L := by
  intro hL
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let u₀ : E := ‖v₀‖⁻¹ • v₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * L)
  let y : ℕ → E := fun k ↦ (k : ℝ) • u₀
  have hy : IsFiniteDeltaPseudotrajectory (ContinuousLinearEquiv.refl ℝ E) 1 N y := fun k _ ↦ by
    change ‖((k + 1 : ℕ) : ℝ) • u₀ - (k : ℝ) • u₀‖ ≤ 1
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_sub_cancel_left, hu₀_norm]
  obtain ⟨z, hz⟩ := hL.2 1 one_pos N y hy
  have hz0 : ‖z‖ ≤ L := by
    have h0 := hz 0 (Nat.zero_le N)
    simpa only [y, Nat.cast_zero, zero_smul, Function.iterate_zero, id_eq, zero_sub, norm_neg,
      mul_one] using h0
  have hzN : ‖(N : ℝ) • u₀ - z‖ ≤ L := by
    have hN' := hz N le_rfl
    have hid : ∀ n : ℕ, ((ContinuousLinearEquiv.refl ℝ E : E → E)^[n]) z = z := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ContinuousLinearEquiv.refl_apply, ih]
    simpa only [y, hid N, mul_one] using hN'
  have hle : (N : ℝ) ≤ 2 * L := by
    calc (N : ℝ) = (N : ℝ) * ‖u₀‖ := by rw [hu₀_norm, mul_one]
      _ = ‖(N : ℝ) • u₀‖ := by rw [norm_smul (N : ℝ) u₀, Real.norm_of_nonneg (Nat.cast_nonneg N)]
      _ = ‖((N : ℝ) • u₀ - z) + z‖ := by abel_nf
      _ ≤ ‖(N : ℝ) • u₀ - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ L + L := add_le_add hzN hz0
      _ = 2 * L := by ring
  exact hN.not_ge hle

/-- Negative witness: on any nontrivial real normed space `E`,
`(ContinuousLinearEquiv.refl ℝ E).toHomeomorph` fails `HasTwoSidedLipschitzShadowingWith` for every
`L : ℝ`, via bi-infinite unit-speed linear drift `k ↦ (k : ℝ) • u₀`. -/
theorem not_hasTwoSidedLipschitzShadowingWith_refl (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (L : ℝ) :
    ¬ HasTwoSidedLipschitzShadowingWith (ContinuousLinearEquiv.refl ℝ E).toHomeomorph L := by
  intro hL
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let u₀ : E := ‖v₀‖⁻¹ • v₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
  let y : ℤ → E := fun k ↦ (k : ℝ) • u₀
  have hy : IsDeltaPseudotrajectory (ContinuousLinearEquiv.refl ℝ E).toHomeomorph 1 y := fun k ↦ by
    change ‖((k + 1 : ℤ) : ℝ) • u₀ - (k : ℝ) • u₀‖ ≤ 1
    rw [Int.cast_add, Int.cast_one, add_smul, one_smul, add_sub_cancel_left, hu₀_norm]
  obtain ⟨z, hz⟩ := hL.2 1 one_pos y hy
  obtain ⟨N, hN⟩ := exists_nat_gt (L + ‖z‖)
  have hzN : ‖(N : ℝ) • u₀ - z‖ ≤ L := by
    have hN' := hz (N : ℤ)
    have hrefl : ((ContinuousLinearEquiv.refl ℝ E).toHomeomorph ^ (N : ℤ)) z = z := by
      have h1 : (ContinuousLinearEquiv.refl ℝ E).toHomeomorph = (1 : E ≃ₜ E) := rfl
      rw [h1, one_zpow]; rfl
    simpa only [y, Int.cast_natCast, hrefl, mul_one] using hN'
  have hle : (N : ℝ) ≤ L + ‖z‖ := by
    calc (N : ℝ) = (N : ℝ) * ‖u₀‖ := by rw [hu₀_norm, mul_one]
      _ = ‖(N : ℝ) • u₀‖ := by rw [norm_smul (N : ℝ) u₀, Real.norm_of_nonneg (Nat.cast_nonneg N)]
      _ = ‖((N : ℝ) • u₀ - z) + z‖ := by abel_nf
      _ ≤ ‖(N : ℝ) • u₀ - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ L + ‖z‖ := add_le_add hzN le_rfl
  exact hN.not_ge hle

/-- Non-tautology witness: every nontrivial real normed space admits a continuous linear
automorphism failing finite Lipschitz shadowing at every constant `L`. -/
theorem exists_nontrivial_not_hasFiniteLipschitzShadowingWith (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ T : E ≃L[ℝ] E, ∀ L : ℝ, ¬ HasFiniteLipschitzShadowingWith T L :=
  ⟨ContinuousLinearEquiv.refl ℝ E, not_hasFiniteLipschitzShadowingWith_refl E⟩

/-- Non-tautology witness: every nontrivial real normed space admits a continuous linear
automorphism failing two-sided Lipschitz shadowing at every constant `L`. -/
theorem exists_nontrivial_not_hasTwoSidedLipschitzShadowingWith (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ T : E ≃L[ℝ] E, ∀ L : ℝ, ¬ HasTwoSidedLipschitzShadowingWith T.toHomeomorph L :=
  ⟨ContinuousLinearEquiv.refl ℝ E, not_hasTwoSidedLipschitzShadowingWith_refl E⟩

/-- Negative witness: on any nontrivial real normed space `E`, `ContinuousLinearEquiv.refl ℝ E`
fails qualitative finite shadowing. -/
theorem not_hasFiniteShadowing_refl (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ¬ HasFiniteShadowing (ContinuousLinearEquiv.refl ℝ E) := fun h ↦ by
  obtain ⟨L, hL⟩ := hasFiniteLipschitzShadowingWith_of_hasFiniteShadowing
    (T := (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)) h
  exact not_hasFiniteLipschitzShadowingWith_refl E L hL

/-- Negative witness: on any nontrivial real normed space `E`,
`(ContinuousLinearEquiv.refl ℝ E).toHomeomorph` fails qualitative two-sided shadowing. -/
theorem not_hasBiInfiniteShadowing_refl (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ¬ HasBiInfiniteShadowing (ContinuousLinearEquiv.refl ℝ E).toHomeomorph := fun h ↦ by
  obtain ⟨d, hd, hshad⟩ := h 1 one_pos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let u₀ : E := (d / ‖v₀‖) • v₀
  have hu₀_norm : ‖u₀‖ = d := by
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hd.le hv₀_pos.le),
      div_mul_cancel₀ d hv₀_pos.ne']
  let y : ℤ → E := fun k ↦ (k : ℝ) • u₀
  have hy : IsDeltaPseudotrajectory (ContinuousLinearEquiv.refl ℝ E).toHomeomorph d y := fun k ↦ by
    change ‖((k + 1 : ℤ) : ℝ) • u₀ - (k : ℝ) • u₀‖ ≤ d
    rw [Int.cast_add, Int.cast_one, add_smul, one_smul, add_sub_cancel_left, hu₀_norm]
  obtain ⟨z, hz⟩ := hshad y hy
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + ‖z‖) / d)
  have hzN : ‖(N : ℝ) • u₀ - z‖ ≤ 1 := by
    have hN' := hz (N : ℤ)
    have hrefl : ((ContinuousLinearEquiv.refl ℝ E).toHomeomorph ^ (N : ℤ)) z = z := by
      have h1 : (ContinuousLinearEquiv.refl ℝ E).toHomeomorph = (1 : E ≃ₜ E) := rfl
      rw [h1, one_zpow]; rfl
    simpa only [y, Int.cast_natCast, hrefl] using hN'
  have hle : (N : ℝ) * d ≤ 1 + ‖z‖ := by
    calc (N : ℝ) * d = (N : ℝ) * ‖u₀‖ := by rw [hu₀_norm]
      _ = ‖(N : ℝ) • u₀‖ := by rw [norm_smul (N : ℝ) u₀, Real.norm_of_nonneg (Nat.cast_nonneg N)]
      _ = ‖((N : ℝ) • u₀ - z) + z‖ := by abel_nf
      _ ≤ ‖(N : ℝ) • u₀ - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 + ‖z‖ := add_le_add hzN le_rfl
  exact ((div_lt_iff₀ hd).mp hN).not_ge hle

/-- Non-vacuity witness for `PaperLib.Dynamics.birkhoffErrorHalving` on any nontrivial real Banach
space `X`, instantiated on `(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X` with constant `M₀ = 2`. -/
theorem exists_nontrivial_birkhoffErrorHalving (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    ∃ (T : X →L[ℝ] X) (M₀ : ℝ) (w u : X),
      0 < M₀ ∧ w ≠ 0 ∧ u - T u = w ∧ ‖u‖ ≤ 2 * M₀ * ‖w‖ := by
  let T : X →L[ℝ] X := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X
  have hrec : ∀ (w : X) (N : ℕ), 1 ≤ N →
      ∃ v : Fin (N + 1) → X,
        (∀ k : Fin N, v k.succ = T (v k.castSucc) + w) ∧
        (∀ k : Fin (N + 1), ‖v k‖ ≤ 2 * ‖w‖) := fun w N _ ↦ by
    let seq : ℕ → X := Nat.rec 0 fun _ prev ↦ T prev + w
    have hseq_bd : ∀ n : ℕ, ‖seq n‖ ≤ 2 * ‖w‖ := fun n ↦ by
      induction n with
      | zero => simp [seq]
      | succ n ih =>
        calc ‖seq (n + 1)‖ = ‖(1 / 2 : ℝ) • seq n + w‖ := rfl
          _ ≤ ‖(1 / 2 : ℝ) • seq n‖ + ‖w‖ := norm_add_le _ _
          _ = (1 / 2 : ℝ) * ‖seq n‖ + ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ ≤ (1 / 2 : ℝ) * (2 * ‖w‖) + ‖w‖ :=
              add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num)) le_rfl
          _ = 2 * ‖w‖ := by ring
    exact ⟨fun k ↦ seq k.val, fun k ↦ by simp [seq], fun k ↦ hseq_bd k.val⟩
  obtain ⟨w, hw⟩ := exists_ne (0 : X)
  obtain ⟨u, hu_eq, hu_norm⟩ := birkhoffErrorHalving (by norm_num : (0 : ℝ) < 2) hrec w
  exact ⟨T, 2, w, u, by norm_num, hw, hu_eq, hu_norm⟩

/-- Non-vacuity witness for `PaperLib.Dynamics.lyusternikGravesCorrection` on any nontrivial real
Banach space `X`, solving `u = (1 / 2 : ℝ) • u + v₀` for a nonzero vector `v₀`. -/
theorem exists_nontrivial_lyusternikGravesCorrection (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    ∃ (L : X →L[ℝ] X) (N : X → X) (u : X) (ρ : ℝ),
      0 < ρ ∧ u ≠ 0 ∧ L u = N u ∧ ‖u‖ ≤ ρ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : X)
  let L : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
  let N : X → X := fun x ↦ (1 / 2 : ℝ) • x + v₀
  let ρ : ℝ := 2 * ‖v₀‖ + 1
  have hρ : 0 < ρ := by positivity
  have hμ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hN : LipschitzOnWith ⟨1 / 2, hμ⟩ N (Metric.closedBall (0 : X) ρ) :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      have hdiff : N x - N y = (1 / 2 : ℝ) • (x - y) := by
        simp only [N]; rw [smul_sub]; abel
      rw [dist_eq_norm (N x), dist_eq_norm x y, hdiff, norm_smul, Real.norm_of_nonneg hμ]
      exact le_rfl
  have hball : 1 * ‖N 0‖ / (1 - 1 * (1 / 2 : ℝ)) ≤ ρ := by
    rw [show N 0 = v₀ by simp [N], show (1 : ℝ) - 1 * (1 / 2) = 1 / 2 by norm_num, div_eq_mul_inv]
    norm_num [ρ]; linarith
  obtain ⟨u, hu_eq, -, hu_rho⟩ := lyusternikGravesCorrection (by norm_num : (0 : ℝ) < 1)
    (fun w ↦ ⟨w, ContinuousLinearMap.id_apply w, by simp⟩) hρ hμ hN (by norm_num) hball
  have hu_ne : u ≠ 0 := fun hu0 ↦ hv₀ <| by
    simpa [L, N, hu0] using hu_eq.symm
  exact ⟨L, N, u, ρ, hρ, hu_ne, hu_eq, hu_rho⟩

end Witnesses

end PaperLib.Dynamics
