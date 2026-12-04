/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.SShapedCone

import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Inflection-Point Closedness and Finite Grid-Node Unions for S-Shaped Cones

This module establishes the closed convex cone structure of
`ProbabilityTheory.sShapedGridCone m x` for arbitrary inflection points $m \in [0, 1]$ (via
boundary reduction and Fourier–Motzkin elimination), proves the finite grid-node union
decompositions of `ProbabilityTheory.sShapedGridConeUnion` and
`ProbabilityTheory.sShapedGridClassUnion`, and proves non-convexity of the unrestricted grid cone
on an equispaced four-point grid.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* Closed convex cone structure for general $m \in [0, 1]$:
  `PaperLib.ProbabilityTheory.isClosed_sShapedGridCone`,
  `PaperLib.ProbabilityTheory.convex_sShapedGridCone`,
  `PaperLib.ProbabilityTheory.zero_mem_sShapedGridCone`,
  `PaperLib.ProbabilityTheory.nonempty_sShapedGridCone`,
  `PaperLib.ProbabilityTheory.smul_mem_sShapedGridCone`,
  `PaperLib.ProbabilityTheory.add_const_mem_sShapedGridCone`,
  `PaperLib.ProbabilityTheory.isClosedConvexCone_toLp_sShapedGridCone`.
* Finite grid-node union decompositions:
  `PaperLib.ProbabilityTheory.sShapedGridCone_subset_iUnion_grid`,
  `PaperLib.ProbabilityTheory.sShapedGridConeUnion_eq_iUnion_grid`,
  `PaperLib.ProbabilityTheory.sShapedGridClassUnion_eq_iUnion_grid`.
* Four-point non-convexity counterexample:
  `PaperLib.ProbabilityTheory.not_convex_sShapedGridConeUnion_fin4`.

## References

* P. Groeneboom and G. Jongbloed, *Nonparametric Estimation under Shape Constraints*,
  Cambridge University Press, 2014, doi:10.1017/cbo9781139020893.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*,
  Cambridge University Press, 2004, doi:10.1017/cbo9780511804441, ISBN 978-0-521-83378-3.

## Tags

S-shaped function, shape-constrained regression, closed convex cone, Fourier–Motzkin elimination
-/

public section

open ProbabilityTheory
open scoped InnerProductSpace

namespace PaperLib.ProbabilityTheory

section GeneralGridCones

variable {n : ℕ}

/-! ### Private slope, convexity, and cone helpers -/

private lemma convexOn_affine_set (a b : ℝ) {s : Set ℝ} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun t : ℝ ↦ a * t + b) := by
  refine ⟨hs, fun x _ y _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have : a * (u * x + v * y) + b = a * (u * x + v * y) + (u + v) * b := by rw [huv, one_mul]
  linarith

private lemma concaveOn_affine_set (a b : ℝ) {s : Set ℝ} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun t : ℝ ↦ a * t + b) := by
  refine ⟨hs, fun x _ y _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have : a * (u * x + v * y) + b = a * (u * x + v * y) + (u + v) * b := by rw [huv, one_mul]
  linarith

private lemma gridSlope_nonneg_of_monotoneOn {x : Fin n → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} {s : Set ℝ} (hf : MonotoneOn f s) (hxs : ∀ i, x i ∈ s) {θ : Fin n → ℝ}
    (hθ : ∀ i, f (x i) = θ i) {k : ℕ} (hk : k + 1 < n) : 0 ≤ gridSlope x θ k := by
  rw [gridSlope_of_lt x θ hk, ← hθ ⟨k + 1, hk⟩, ← hθ ⟨k, by omega⟩]
  have hlt : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ := hx (Fin.mk_lt_mk.mpr (by omega))
  exact div_nonneg (sub_nonneg.mpr (hf (hxs _) (hxs _) hlt.le)) (sub_pos.mpr hlt).le

private lemma gridSlope_mono_of_convexOn {x : Fin n → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f) {θ : Fin n → ℝ} (hθ : ∀ i, f (x i) = θ i)
    {k : ℕ} (hk : k + 2 < n) (hxk : x ⟨k, by omega⟩ ∈ s) (hxk2 : x ⟨k + 2, hk⟩ ∈ s) :
    gridSlope x θ k ≤ gridSlope x θ (k + 1) := by
  have h1 : x ⟨k, by omega⟩ < x ⟨k + 1, by omega⟩ := hx (Fin.mk_lt_mk.mpr (by omega))
  have h2 : x ⟨k + 1, by omega⟩ < x ⟨k + 2, hk⟩ := hx (Fin.mk_lt_mk.mpr (by omega))
  have hslope := hf.slope_mono_adjacent hxk hxk2 h1 h2
  rw [hθ ⟨k, by omega⟩, hθ ⟨k + 1, by omega⟩, hθ ⟨k + 2, hk⟩] at hslope
  rwa [gridSlope_of_lt x θ (by omega), gridSlope_of_lt x θ hk]

private lemma gridSlope_anti_of_concaveOn {x : Fin n → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f) {θ : Fin n → ℝ} (hθ : ∀ i, f (x i) = θ i)
    {k : ℕ} (hk : k + 2 < n) (hxk : x ⟨k, by omega⟩ ∈ s) (hxk2 : x ⟨k + 2, hk⟩ ∈ s) :
    gridSlope x θ (k + 1) ≤ gridSlope x θ k := by
  have hnegθ : ∀ i, (-f) (x i) = (-θ) i := fun i ↦ by simp [Pi.neg_apply, hθ i]
  have hmono := gridSlope_mono_of_convexOn hx hf.neg hnegθ hk hxk hxk2
  rw [gridSlope_of_lt x (-θ) hk, gridSlope_of_lt x (-θ) (by omega)] at hmono
  rw [gridSlope_of_lt x θ hk, gridSlope_of_lt x θ (by omega)]
  have h01 : ((-θ) ⟨k + 1, by omega⟩ - (-θ) ⟨k, by omega⟩) /
      (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩) =
      -((θ ⟨k + 1, by omega⟩ - θ ⟨k, by omega⟩) /
        (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩)) := by
    simp only [Pi.neg_apply]; ring
  have h12 : ((-θ) ⟨k + 1 + 1, hk⟩ - (-θ) ⟨k + 1, by omega⟩) /
      (x ⟨k + 1 + 1, hk⟩ - x ⟨k + 1, by omega⟩) =
      -((θ ⟨k + 1 + 1, hk⟩ - θ ⟨k + 1, by omega⟩) /
        (x ⟨k + 1 + 1, hk⟩ - x ⟨k + 1, by omega⟩)) := by
    simp only [Pi.neg_apply]; ring
  linarith

private lemma continuous_gridSlope (x : Fin n → ℝ) (k : ℕ) :
    Continuous (fun θ : Fin n → ℝ ↦ gridSlope x θ k) := by
  by_cases hk : k + 1 < n
  · have hfn : (fun θ : Fin n → ℝ ↦ gridSlope x θ k) =
        fun θ ↦ (θ ⟨k + 1, hk⟩ - θ ⟨k, by omega⟩) /
          (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩) :=
      funext fun θ ↦ gridSlope_of_lt x θ hk
    rw [hfn]
    exact Continuous.div_const
      ((continuous_apply (⟨k + 1, hk⟩ : Fin n)).sub (continuous_apply (⟨k, by omega⟩ : Fin n))) _
  · have hfn : (fun θ : Fin n → ℝ ↦ gridSlope x θ k) = fun _ ↦ (0 : ℝ) :=
      funext fun θ ↦ gridSlope_of_ge x θ (by omega)
    rw [hfn]
    exact continuous_const

private lemma isClosedConvexCone_toLp_of {Θ : Set (Fin n → ℝ)}
    (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ) (hzero : (0 : Fin n → ℝ) ∈ Θ)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ θ ∈ Θ, c • θ ∈ Θ) :
    Optimization.IsClosedConvexCone (WithLp.toLp 2 '' Θ) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have himage : (WithLp.toLp 2 '' Θ : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' Θ := by
    ext z; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hz ↦ ⟨e z, hz, rfl⟩⟩
  rw [Optimization.isClosedConvexCone_iff]
  refine ⟨himage ▸ hclosed.preimage e.continuous, himage ▸ hconv.linear_preimage e.toLinearMap,
    ⟨0, hzero, rfl⟩, ?_⟩
  rintro c hc _ ⟨θ, hθ, rfl⟩
  exact ⟨c • θ, hsmul c hc θ hθ, rfl⟩

private lemma exists_grid_interval_of_strict_between {x : Fin n → ℝ} (hn : 0 < n) {m : ℝ}
    (hmx : x ⟨0, hn⟩ < m) (hxm : m < x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (hgrid : ∀ j : Fin n, m ≠ x j) :
    ∃ k : ℕ, ∃ hk1 : k + 1 < n, x ⟨k, by omega⟩ < m ∧ m < x ⟨k + 1, hk1⟩ := by
  have hex : ∃ i : ℕ, ∃ hi : i < n, m < x ⟨i, hi⟩ :=
    ⟨n - 1, Nat.sub_lt hn zero_lt_one, hxm⟩
  let k1 := Nat.find hex
  obtain ⟨hk1_lt, hmk1⟩ := Nat.find_spec hex
  have hk1_pos : 0 < k1 := by
    by_contra h0
    have hk0 : k1 = 0 := by omega
    have hmk0 : m < x ⟨0, hn⟩ := by
      simpa [show (⟨0, hn⟩ : Fin n) = ⟨k1, hk1_lt⟩ from Fin.ext hk0.symm] using hmk1
    exact absurd hmk0 (not_lt.mpr hmx.le)
  refine ⟨k1 - 1, by omega, ?_, ?_⟩
  · have hnot : ¬ ∃ hi : k1 - 1 < n, m < x ⟨k1 - 1, hi⟩ := Nat.find_min hex (by omega)
    push Not at hnot
    exact lt_of_le_of_ne (hnot (by omega)) (Ne.symm (hgrid ⟨k1 - 1, by omega⟩))
  · have hfin : (⟨k1 - 1 + 1, by omega⟩ : Fin n) = ⟨k1, hk1_lt⟩ := Fin.ext (by simp; omega)
    rwa [hfin]

/-! ### Fourier–Motzkin helpers and closed convex cone structure for `sShapedGridCone m x` -/

private lemma sShapedGridCone_eq_incConcaveCone_of_le {x : Fin n → ℝ} (hx : StrictMono x)
    (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hn : 0 < n) (hmx : m ≤ x ⟨0, hn⟩) :
    sShapedGridCone m x = incConcaveCone x := by
  ext θ
  rw [mem_sShapedGridCone_iff, mem_incConcaveCone_iff]
  constructor
  · rintro ⟨f, hf, hθ⟩
    rw [mem_sShapedClassAt_iff, isSShapedAt_def, isSShapedOn_def] at hf
    rcases hf with ⟨_, hmono, _, hconc⟩
    exact ⟨fun _ hk ↦ gridSlope_nonneg_of_monotoneOn hx hmono hx01 hθ hk,
      fun k hk ↦ gridSlope_anti_of_concaveOn hx hconc hθ hk
        ⟨hmx.trans (hx.monotone (Fin.mk_le_mk.mpr (by omega))), (hx01 _).2⟩
        ⟨hmx.trans (hx.monotone (Fin.mk_le_mk.mpr (by omega))), (hx01 _).2⟩⟩
  · rintro ⟨hmono, hconc⟩
    refine ⟨piecewiseAffineInterp x θ, ?_, piecewiseAffineInterp_apply_grid hx θ⟩
    rw [mem_sShapedClassAt_iff, isSShapedAt_def, isSShapedOn_def]
    refine ⟨hm,
      (monotone_piecewiseAffineInterp_iff_gridSlope_nonneg hx θ).mpr hmono |>.monotoneOn _,
      ?_,
      ((concaveOn_univ_piecewiseAffineInterp_iff hx θ).mpr hconc).subset
        (Set.subset_univ _) (convex_Icc m 1)⟩
    by_cases h1 : 1 < n
    · refine (convexOn_affine_set (gridSlope x θ 0)
        (θ ⟨0, hn⟩ - gridSlope x θ 0 * x ⟨0, hn⟩) (convex_Icc 0 m)).congr fun t ht ↦ ?_
      have hle : t ≤ x ⟨1, h1⟩ :=
        ht.2.trans (hmx.trans (le_of_lt (hx (Fin.mk_lt_mk.mpr (by omega)))))
      rw [piecewiseAffineInterp_eq_of_le_one hx h1 θ hle]
      have h0eq : (⟨0, by omega⟩ : Fin n) = ⟨0, hn⟩ := rfl
      rw [h0eq]; ring
    · refine (convexOn_affine_set 0 (θ ⟨0, hn⟩) (convex_Icc 0 m)).congr fun t _ ↦ ?_
      have hconst : θ = fun _ ↦ θ ⟨0, hn⟩ := funext fun l ↦ congrArg θ (Fin.ext (by omega))
      conv_rhs => rw [hconst]
      rw [piecewiseAffineInterp_const hn x (θ ⟨0, hn⟩) t]; ring

private lemma sShapedGridCone_eq_incConvexCone_of_ge {x : Fin n → ℝ} (hx : StrictMono x)
    (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hn : 0 < n) (hxm : x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ m) :
    sShapedGridCone m x = incConvexCone x := by
  ext θ
  rw [mem_sShapedGridCone_iff, mem_incConvexCone_iff]
  constructor
  · rintro ⟨f, hf, hθ⟩
    rw [mem_sShapedClassAt_iff, isSShapedAt_def, isSShapedOn_def] at hf
    rcases hf with ⟨_, hmono, hconv, _⟩
    exact ⟨fun _ hk ↦ gridSlope_nonneg_of_monotoneOn hx hmono hx01 hθ hk,
      fun k hk ↦ gridSlope_mono_of_convexOn hx hconv hθ hk
        ⟨(hx01 _).1, (hx.monotone (Fin.mk_le_mk.mpr (by omega))).trans hxm⟩
        ⟨(hx01 _).1, (hx.monotone (Fin.mk_le_mk.mpr (by omega))).trans hxm⟩⟩
  · rintro ⟨hmono, hconv⟩
    refine ⟨piecewiseAffineInterp x θ, ?_, piecewiseAffineInterp_apply_grid hx θ⟩
    rw [mem_sShapedClassAt_iff, isSShapedAt_def, isSShapedOn_def]
    refine ⟨hm,
      (monotone_piecewiseAffineInterp_iff_gridSlope_nonneg hx θ).mpr hmono |>.monotoneOn _,
      ((convexOn_univ_piecewiseAffineInterp_iff hx θ).mpr hconv).subset
        (Set.subset_univ _) (convex_Icc 0 m),
      ?_⟩
    by_cases h1 : 1 < n
    · refine (concaveOn_affine_set (gridSlope x θ (n - 2))
        (θ ⟨n - 2, by omega⟩ - gridSlope x θ (n - 2) * x ⟨n - 2, by omega⟩)
        (convex_Icc m 1)).congr fun t ht ↦ ?_
      have hge : x ⟨n - 2, by omega⟩ ≤ t :=
        (le_of_lt (hx (Fin.mk_lt_mk.mpr (by omega)))).trans (hxm.trans ht.1)
      rw [piecewiseAffineInterp_eq_of_ge_last hx h1 θ hge]; ring
    · refine (concaveOn_affine_set 0 (θ ⟨0, hn⟩) (convex_Icc m 1)).congr fun t _ ↦ ?_
      have hconst : θ = fun _ ↦ θ ⟨0, hn⟩ := funext fun l ↦ congrArg θ (Fin.ext (by omega))
      conv_rhs => rw [hconst]
      rw [piecewiseAffineInterp_const hn x (θ ⟨0, hn⟩) t]; ring

private lemma gridSlope_mul_sub {x : Fin n → ℝ} (hx : StrictMono x) (θ : Fin n → ℝ)
    {k : ℕ} (hk : k + 1 < n) :
    gridSlope x θ k * (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩) =
      θ ⟨k + 1, hk⟩ - θ ⟨k, by omega⟩ := by
  rw [gridSlope_of_lt x θ hk]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (hx (Fin.mk_lt_mk.mpr (by omega)))))

private def insertGridFin (x : Fin n → ℝ) (k : ℕ) (hk : k + 1 < n) (m : ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.insertNth ⟨k + 1, by omega⟩ m x

private lemma exists_succAbove_eq {m : ℕ} (p i : Fin (m + 1)) (h : i ≠ p) :
    ∃ j : Fin m, p.succAbove j = i := by
  rcases lt_trichotomy i p with hip | rfl | hip
  · refine ⟨⟨i.val, Nat.lt_of_lt_of_le hip (Nat.le_of_lt_succ p.isLt)⟩, ?_⟩
    rw [Fin.succAbove_of_castSucc_lt _ _ hip]; rfl
  · exact absurd rfl h
  · have hpos : 0 < i.val := Nat.lt_of_le_of_lt (Nat.zero_le p.val) hip
    refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    rw [Fin.succAbove_of_lt_succ _ _ (by simp [Fin.lt_def]; omega)]
    ext; simp; omega

private lemma insertGridFin_strictMono {x : Fin n → ℝ} (hx : StrictMono x) {k : ℕ}
    (hk1 : k + 1 < n) {m : ℝ} (hxkm : x ⟨k, by omega⟩ < m)
    (hmk1 : m < x ⟨k + 1, hk1⟩) : StrictMono (insertGridFin x k hk1 m) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  simp only [insertGridFin]
  rcases lt_trichotomy i.val k with hik | rfl | hik
  · have h1 : i.castSucc = (⟨k + 1, by omega⟩ : Fin (n + 1)).succAbove i := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega))]
    have h2 : i.succ = (⟨k + 1, by omega⟩ : Fin (n + 1)).succAbove ⟨i.val + 1, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega))]; rfl
    rw [h1, h2, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    exact hx (Fin.mk_lt_mk.mpr (by simp))
  · have h1 : i.castSucc = (⟨i.val + 1, by omega⟩ : Fin (n + 1)).succAbove i := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp))]
    have h2 : i.succ = ⟨i.val + 1, by omega⟩ := rfl
    rw [h1, h2, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    exact hxkm
  · by_cases heq : i.val = k + 1
    · have h1 : i.castSucc = ⟨k + 1, by omega⟩ := Fin.ext (by simp [heq])
      have h2 : i.succ = (⟨k + 1, by omega⟩ : Fin (n + 1)).succAbove ⟨k + 1, hk1⟩ := by
        rw [Fin.succAbove_of_lt_succ _ _ (Fin.mk_lt_mk.mpr (by simp))]
        exact Fin.ext (by simp [heq])
      rw [h1, h2, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact hmk1
    · have h1 : i.castSucc =
          (⟨k + 1, by omega⟩ : Fin (n + 1)).succAbove ⟨i.val - 1, by omega⟩ := by
        rw [Fin.succAbove_of_lt_succ _ _ (Fin.mk_lt_mk.mpr (by simp; omega))]
        ext; simp; omega
      have h2 : i.succ = (⟨k + 1, by omega⟩ : Fin (n + 1)).succAbove i := by
        rw [Fin.succAbove_of_lt_succ _ _ (Fin.mk_lt_mk.mpr (by simp; omega))]
      rw [h1, h2, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hx (Fin.mk_lt_mk.mpr (by simp; omega))

private lemma insertGridFin_mem_Icc {x : Fin n → ℝ} (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk1 : k + 1 < n) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i : Fin (n + 1), insertGridFin x k hk1 m i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  by_cases hi : i = ⟨k + 1, by omega⟩
  · subst hi; simpa [insertGridFin] using hm
  · obtain ⟨j, rfl⟩ := exists_succAbove_eq ⟨k + 1, by omega⟩ i hi
    simpa [insertGridFin] using hx01 j

private lemma gridSlope_insertGridFin {x : Fin n → ℝ} {k : ℕ} (hk1 : k + 1 < n) (m : ℝ)
    (θ : Fin n → ℝ) (v : ℝ) {i : ℕ} (hi : i < n) :
    gridSlope (insertGridFin x k hk1 m) (insertGridFin θ k hk1 v) i =
      if i < k then gridSlope x θ i
      else if i = k then (v - θ ⟨k, by omega⟩) / (m - x ⟨k, by omega⟩)
      else if i = k + 1 then (θ ⟨k + 1, hk1⟩ - v) / (x ⟨k + 1, hk1⟩ - m)
      else gridSlope x θ (i - 1) := by
  have hi' : i + 1 < n + 1 := by omega
  rw [gridSlope_of_lt _ _ hi']
  simp only [insertGridFin]
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]
    have h1 : (⟨i + 1, hi'⟩ : Fin (n + 1)) =
        (⟨k + 1, by omega⟩ : Fin (n + 1)).succAbove ⟨i + 1, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega))]; rfl
    have h0 : (⟨i, by omega⟩ : Fin (n + 1)) =
        (⟨k + 1, by omega⟩ : Fin (n + 1)).succAbove ⟨i, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega))]; rfl
    rw [h1, h0, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, gridSlope_of_lt x θ (by omega)]
  · by_cases heq : i = k
    · subst heq
      simp only [lt_irrefl, ↓reduceIte]
      have h0 : (⟨i, by omega⟩ : Fin (n + 1)) =
          (⟨i + 1, by omega⟩ : Fin (n + 1)).succAbove ⟨i, by omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp))]; rfl
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, h0,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    · by_cases heq1 : i = k + 1
      · subst heq1
        have ha : ¬ (k + 1 < k) := by omega
        have hb : ¬ (k + 1 = k) := by omega
        simp only [ha, hb, ↓reduceIte]
        have h1 : (⟨k + 1 + 1, hi'⟩ : Fin (n + 1)) =
            (⟨k + 1, by omega⟩ : Fin (n + 1)).succAbove ⟨k + 1, hk1⟩ := by
          rw [Fin.succAbove_of_lt_succ _ _ (Fin.mk_lt_mk.mpr (by simp))]; ext; simp
        rw [h1, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
          Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      · have ha : ¬ (i < k) := hik
        have hb : ¬ (i = k) := heq
        have hc : ¬ (i = k + 1) := heq1
        have him1 : (i - 1) + 1 < n := by omega
        simp only [ha, hb, hc, ↓reduceIte, gridSlope_of_lt x θ him1]
        have h1 : (⟨i + 1, hi'⟩ : Fin (n + 1)) =
            (⟨k + 1, by omega⟩ : Fin (n + 1)).succAbove ⟨(i - 1) + 1, him1⟩ := by
          rw [Fin.succAbove_of_lt_succ _ _ (Fin.mk_lt_mk.mpr (by simp; omega))]
          ext; simp; omega
        have h0 : (⟨i, by omega⟩ : Fin (n + 1)) =
            (⟨k + 1, by omega⟩ : Fin (n + 1)).succAbove ⟨i - 1, by omega⟩ := by
          rw [Fin.succAbove_of_lt_succ _ _ (Fin.mk_lt_mk.mpr (by simp; omega))]
          ext; simp; omega
        rw [h1, h0, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
          Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

private lemma mem_sShapedGridCone_between_iff {x : Fin n → ℝ} (hx : StrictMono x)
    (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk1 : k + 1 < n) {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hxkm : x ⟨k, by omega⟩ < m) (hmk1 : m < x ⟨k + 1, hk1⟩)
    (θ : Fin n → ℝ) :
    θ ∈ sShapedGridCone m x ↔
      (∀ i, i + 1 < n → 0 ≤ gridSlope x θ i) ∧
      (∀ i, i + 1 < k → gridSlope x θ i ≤ gridSlope x θ (i + 1)) ∧
      (∀ i, k + 1 ≤ i → i + 2 < n → gridSlope x θ (i + 1) ≤ gridSlope x θ i) ∧
      θ ⟨k, by omega⟩ + (m - x ⟨k, by omega⟩) *
          (if 1 ≤ k then gridSlope x θ (k - 1) else 0) ≤
        θ ⟨k + 1, hk1⟩ - (x ⟨k + 1, hk1⟩ - m) *
          (if k + 2 < n then gridSlope x θ (k + 1) else 0) := by
  let x' := insertGridFin x k hk1 m
  have hx' : StrictMono x' := insertGridFin_strictMono hx hk1 hxkm hmk1
  have hx'01 : ∀ i, x' i ∈ Set.Icc (0 : ℝ) 1 := insertGridFin_mem_Icc hx01 hk1 hm
  let j' : Fin (n + 1) := ⟨k + 1, by omega⟩
  have hxj' : x' j' = m := by simp [x', insertGridFin, j']
  have hdL : 0 < m - x ⟨k, by omega⟩ := sub_pos.mpr hxkm
  have hdR : 0 < x ⟨k + 1, hk1⟩ - m := sub_pos.mpr hmk1
  have hcone : θ ∈ sShapedGridCone m x ↔
      ∃ v : ℝ, insertGridFin θ k hk1 v ∈ sShapedGridCone (x' j') x' := by
    simp only [hxj', mem_sShapedGridCone_iff]
    constructor
    · rintro ⟨f, hf, hθ⟩
      refine ⟨f m, f, hf, fun i ↦ ?_⟩
      by_cases hi : i = j'
      · subst hi; simp [x', insertGridFin, j']
      · obtain ⟨l, rfl⟩ := exists_succAbove_eq j' i hi
        simp [x', insertGridFin, j', hθ l]
    · rintro ⟨v, f, hf, hθ'⟩
      refine ⟨f, hf, fun i ↦ ?_⟩
      have h := hθ' (j'.succAbove i)
      simpa [x', insertGridFin, j'] using h
  rw [hcone]
  simp only [mem_sShapedGridCone_grid_iff hx' hx'01 j']
  constructor
  · rintro ⟨v, h1, h2, h3⟩
    have hvL : θ ⟨k, by omega⟩ ≤ v := by
      have hk_nn := h1 k (by omega)
      rw [gridSlope_insertGridFin hk1 m θ v (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega)] at hk_nn
      linarith [(le_div_iff₀ hdL).mp hk_nn]
    have hvR : v ≤ θ ⟨k + 1, hk1⟩ := by
      have hk_nn := h1 (k + 1) (by omega)
      rw [gridSlope_insertGridFin hk1 m θ v (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)] at hk_nn
      linarith [(le_div_iff₀ hdR).mp hk_nn]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hki hi ↦ ?_, ?_⟩
    · by_cases hik : i < k
      · have h := h1 i (by omega)
        rwa [gridSlope_insertGridFin hk1 m θ v (by omega), ite_eq_left_iff.mpr (by omega)] at h
      · by_cases heq : i = k
        · subst heq
          rw [gridSlope_of_lt x θ hk1]
          exact div_nonneg (by linarith) (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))).le
        · have h := h1 (i + 1) (by omega)
          rwa [gridSlope_insertGridFin hk1 m θ v (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)] at h
    · have h := h2 i (by simp [j']; omega)
      rwa [gridSlope_insertGridFin hk1 m θ v (by omega),
        gridSlope_insertGridFin hk1 m θ v (by omega),
        ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)] at h
    · have h := h3 (i + 1) (by simp [j']; omega) (by omega)
      rwa [gridSlope_insertGridFin hk1 m θ v (by omega),
        gridSlope_insertGridFin hk1 m θ v (by omega),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)] at h
    · have hlow : θ ⟨k, by omega⟩ + (m - x ⟨k, by omega⟩) *
          (if 1 ≤ k then gridSlope x θ (k - 1) else 0) ≤ v := by
        split_ifs with hkpos
        · have h := h2 (k - 1) (by simp [j']; omega)
          rw [gridSlope_insertGridFin hk1 m θ v (by omega),
            gridSlope_insertGridFin hk1 m θ v (by omega),
            ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (by omega)] at h
          linarith [(le_div_iff₀ hdL).mp h]
        · linarith
      have hupp : v ≤ θ ⟨k + 1, hk1⟩ - (x ⟨k + 1, hk1⟩ - m) *
          (if k + 2 < n then gridSlope x θ (k + 1) else 0) := by
        split_ifs with hk2
        · have h := h3 (k + 1) (by simp [j']) (by omega)
          rw [gridSlope_insertGridFin hk1 m θ v (by omega),
            gridSlope_insertGridFin hk1 m θ v (by omega),
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)] at h
          have hsub : k + 1 + 1 - 1 = k + 1 := by omega
          rw [hsub] at h
          linarith [(le_div_iff₀ hdR).mp h]
        · linarith
      exact hlow.trans hupp
  · rintro ⟨hmono, hleft, hright, hfm⟩
    set v : ℝ := θ ⟨k, by omega⟩ + (m - x ⟨k, by omega⟩) *
      (if 1 ≤ k then gridSlope x θ (k - 1) else 0)
    refine ⟨v, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hki hi ↦ ?_⟩
    · rw [gridSlope_insertGridFin hk1 m θ v (by omega)]
      split_ifs with hik heq heq1
      · exact hmono i (by omega)
      · rw [le_div_iff₀ hdL, zero_mul, sub_nonneg]
        have hnn : 0 ≤ (if 1 ≤ k then gridSlope x θ (k - 1) else 0) := by
          split_ifs with hkpos
          · exact hmono (k - 1) (by omega)
          · exact le_rfl
        linarith [mul_nonneg hdL.le hnn]
      · rw [le_div_iff₀ hdR, zero_mul, sub_nonneg]
        have hnn : 0 ≤ (if k + 2 < n then gridSlope x θ (k + 1) else 0) := by
          split_ifs with hk2
          · exact hmono (k + 1) hk2
          · exact le_rfl
        linarith [mul_nonneg hdR.le hnn]
      · exact hmono (i - 1) (by omega)
    · simp only [j'] at hi
      rw [gridSlope_insertGridFin hk1 m θ v (by omega),
        gridSlope_insertGridFin hk1 m θ v (by omega)]
      by_cases hik : i + 1 < k
      · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        exact hleft i hik
      · have hkpos : 1 ≤ k := by omega
        have hi_eq : i = k - 1 := by omega
        rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (by omega), le_div_iff₀ hdL]
        simp only [v, hkpos, ↓reduceIte, hi_eq]
        ring_nf; exact le_rfl
    · simp only [j'] at hki
      rw [gridSlope_insertGridFin hk1 m θ v (by omega),
        gridSlope_insertGridFin hk1 m θ v (by omega)]
      by_cases heq : i = k + 1
      · subst heq
        have hk2 : k + 2 < n := by omega
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), le_div_iff₀ hdR]
        simp only [hk2, ↓reduceIte] at hfm
        have hsub : k + 1 + 1 - 1 = k + 1 := by omega
        rw [hsub]
        linarith
      · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [hsub]
        exact hright (i - 1) (by omega) (by omega)

/-- For every $m \in [0, 1]$ and strictly increasing grid $x$ in $[0, 1]$, `sShapedGridCone m x`
is closed in $\mathbb{R}^n$. -/
theorem isClosed_sShapedGridCone {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) {x : Fin n → ℝ}
    (hx : StrictMono x) (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    IsClosed (sShapedGridCone m x) := by
  -- Step 1: Handle the degenerate empty-grid case ($n = 0$).
  by_cases hn : n = 0
  · subst hn
    have huniv : sShapedGridCone m x = Set.univ := by
      ext θ; simp only [mem_sShapedGridCone_iff, Set.mem_univ, iff_true]
      refine ⟨fun _ ↦ 0, ?_, fun i ↦ Fin.elim0 i⟩
      rw [mem_sShapedClassAt_iff, isSShapedAt_def]
      exact isSShapedOn_const hm 0
    exact huniv ▸ isClosed_univ
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    -- Step 2: Reduce boundary regimes $m \le x_0$ and $x_{n-1} \le m$ to endpoint cones.
    by_cases hmx : m ≤ x ⟨0, hn_pos⟩
    · rw [sShapedGridCone_eq_incConcaveCone_of_le hx hx01 hm hn_pos hmx]
      exact isClosed_incConcaveCone x
    · push Not at hmx
      by_cases hxm : x ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩ ≤ m
      · rw [sShapedGridCone_eq_incConvexCone_of_ge hx hx01 hm hn_pos hxm]
        exact isClosed_incConvexCone x
      · push Not at hxm
        -- Step 3: Handle grid-node inflection points $m = x_j$.
        by_cases hgrid : ∃ j : Fin n, m = x j
        · rcases hgrid with ⟨j, rfl⟩
          have heq : sShapedGridCone (x j) x =
              (⋂ k, ⋂ _ : k + 1 < n, {θ | 0 ≤ gridSlope x θ k}) ∩
              (⋂ k, ⋂ _ : k + 1 < j.val, {θ | gridSlope x θ k ≤ gridSlope x θ (k + 1)}) ∩
              (⋂ k, ⋂ _ : j.val ≤ k, ⋂ _ : k + 2 < n,
                {θ | gridSlope x θ (k + 1) ≤ gridSlope x θ k}) := by
            ext θ; simp [mem_sShapedGridCone_grid_iff hx hx01 j, and_assoc]
          rw [heq]
          exact ((isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
              isClosed_le continuous_const (continuous_gridSlope x k)).inter
            (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
              isClosed_le (continuous_gridSlope x k) (continuous_gridSlope x (k + 1)))).inter
            (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
              isClosed_le (continuous_gridSlope x (k + 1)) (continuous_gridSlope x k))
        · -- Step 4: Locate $x_k < m < x_{k+1}$ and intersect Fourier–Motzkin half-spaces.
          push Not at hgrid
          obtain ⟨k, hk1, hxkm, hmk1'⟩ :=
            exists_grid_interval_of_strict_between hn_pos hmx hxm hgrid
          have heq : sShapedGridCone m x =
              (⋂ i, ⋂ _ : i + 1 < n, {θ | 0 ≤ gridSlope x θ i}) ∩
              (⋂ i, ⋂ _ : i + 1 < k, {θ | gridSlope x θ i ≤ gridSlope x θ (i + 1)}) ∩
              (⋂ i, ⋂ _ : k + 1 ≤ i, ⋂ _ : i + 2 < n,
                {θ | gridSlope x θ (i + 1) ≤ gridSlope x θ i}) ∩
              {θ | θ ⟨k, by omega⟩ + (m - x ⟨k, by omega⟩) *
                  (if 1 ≤ k then gridSlope x θ (k - 1) else 0) ≤
                θ ⟨k + 1, hk1⟩ - (x ⟨k + 1, hk1⟩ - m) *
                  (if k + 2 < n then gridSlope x θ (k + 1) else 0)} := by
            ext θ
            simp only [mem_sShapedGridCone_between_iff hx hx01 hk1 hm hxkm hmk1' θ,
              Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
          rw [heq]
          have hcontL : Continuous (fun θ : Fin n → ℝ ↦
              θ ⟨k, by omega⟩ + (m - x ⟨k, by omega⟩) *
                (if 1 ≤ k then gridSlope x θ (k - 1) else 0)) := by
            refine Continuous.add (continuous_apply (⟨k, by omega⟩ : Fin n))
              (continuous_const.mul ?_)
            by_cases hkpos : 1 ≤ k
            · simp only [hkpos, ↓reduceIte]; exact continuous_gridSlope x (k - 1)
            · simp only [hkpos, ↓reduceIte]; exact continuous_const
          have hcontR : Continuous (fun θ : Fin n → ℝ ↦
              θ ⟨k + 1, hk1⟩ - (x ⟨k + 1, hk1⟩ - m) *
                (if k + 2 < n then gridSlope x θ (k + 1) else 0)) := by
            refine Continuous.sub (continuous_apply (⟨k + 1, hk1⟩ : Fin n))
              (continuous_const.mul ?_)
            by_cases hk2 : k + 2 < n
            · simp only [hk2, ↓reduceIte]; exact continuous_gridSlope x (k + 1)
            · simp only [hk2, ↓reduceIte]; exact continuous_const
          exact (((isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
              isClosed_le continuous_const (continuous_gridSlope x i)).inter
            (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
              isClosed_le (continuous_gridSlope x i) (continuous_gridSlope x (i + 1)))).inter
            (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
              isClosed_le (continuous_gridSlope x (i + 1)) (continuous_gridSlope x i))).inter
            (isClosed_le hcontL hcontR)

/-- For every $m \in \mathbb{R}$, `sShapedGridCone m x` is convex over $\mathbb{R}$. -/
theorem convex_sShapedGridCone {m : ℝ} (x : Fin n → ℝ) :
    Convex ℝ (sShapedGridCone m x) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  rw [mem_sShapedGridCone_iff] at hθ₁ hθ₂ ⊢
  rcases hθ₁ with ⟨f₁, hf₁, h1⟩
  rcases hθ₂ with ⟨f₂, hf₂, h2⟩
  refine ⟨a • f₁ + b • f₂, convex_sShapedClassAt m hf₁ hf₂ ha hb hab, fun i ↦ ?_⟩
  simp [h1 i, h2 i]

/-- For every $m \in [0, 1]$, the zero vector belongs to `sShapedGridCone m x`. -/
theorem zero_mem_sShapedGridCone {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → ℝ) :
    (0 : Fin n → ℝ) ∈ sShapedGridCone m x := by
  rw [mem_sShapedGridCone_iff]
  refine ⟨fun _ ↦ 0, ?_, fun _ ↦ rfl⟩
  rw [mem_sShapedClassAt_iff, isSShapedAt_def]
  exact isSShapedOn_const hm 0

/-- For every $m \in [0, 1]$, `sShapedGridCone m x` is nonempty. -/
theorem nonempty_sShapedGridCone {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → ℝ) :
    (sShapedGridCone m x).Nonempty :=
  ⟨0, zero_mem_sShapedGridCone hm x⟩

/-- For every $m \in \mathbb{R}$, `sShapedGridCone m x` is closed under nonnegative scaling. -/
theorem smul_mem_sShapedGridCone {m : ℝ} (x : Fin n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) {θ : Fin n → ℝ} (hθ : θ ∈ sShapedGridCone m x) :
    c • θ ∈ sShapedGridCone m x := by
  rw [mem_sShapedGridCone_iff] at hθ ⊢
  rcases hθ with ⟨f, hf, h1⟩
  rw [mem_sShapedClassAt_iff, isSShapedAt_def] at hf
  refine ⟨c • f, ?_, fun i ↦ by simp [h1 i]⟩
  rw [mem_sShapedClassAt_iff, isSShapedAt_def]
  exact hf.smul hc

/-- For every $m \in \mathbb{R}$, `sShapedGridCone m x` is closed under adding any constant
vector. -/
theorem add_const_mem_sShapedGridCone {m : ℝ} (x : Fin n → ℝ)
    {θ : Fin n → ℝ} (hθ : θ ∈ sShapedGridCone m x) (c : ℝ) :
    (fun i ↦ θ i + c) ∈ sShapedGridCone m x := by
  rw [mem_sShapedGridCone_iff] at hθ ⊢
  rcases hθ with ⟨f, hf, h1⟩
  rw [mem_sShapedClassAt_iff, isSShapedAt_def] at hf
  refine ⟨fun t ↦ f t + c, ?_, fun i ↦ by simp [h1 i]⟩
  rw [mem_sShapedClassAt_iff, isSShapedAt_def]
  exact hf.add_const c

/-- For every $m \in [0, 1]$ and strictly increasing grid $x$ in $[0, 1]$, the Euclidean image
of `sShapedGridCone m x` is a closed convex cone. -/
theorem isClosedConvexCone_toLp_sShapedGridCone {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin n → ℝ} (hx : StrictMono x) (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    Optimization.IsClosedConvexCone (WithLp.toLp 2 '' sShapedGridCone m x) :=
  isClosedConvexCone_toLp_of (isClosed_sShapedGridCone hm hx hx01)
    (convex_sShapedGridCone x) (zero_mem_sShapedGridCone hm x)
    (fun _ hc _ hθ ↦ smul_mem_sShapedGridCone x hc hθ)

/-! ### Finite grid-node union decompositions -/

/-- On a nonempty strictly increasing grid $x$ in $[0, 1]$, every fixed-$m$ grid cone
($m \in [0, 1]$) is contained in the finite union over the grid nodes $x_j$. -/
theorem sShapedGridCone_subset_iUnion_grid {x : Fin n → ℝ} (hx : StrictMono x)
    (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) [NeZero n] {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    sShapedGridCone m x ⊆ ⋃ j : Fin n, sShapedGridCone (x j) x := by
  have hn_pos : 0 < n := NeZero.pos n
  -- Step 1: Collapse boundary cases $m \le x_0$ and $x_{n-1} \le m$ onto endpoint nodes.
  by_cases hmx : m ≤ x ⟨0, hn_pos⟩
  · rw [sShapedGridCone_eq_incConcaveCone_of_le hx hx01 hm hn_pos hmx]
    refine Set.Subset.trans (fun θ hθ ↦ ?_)
      (Set.subset_iUnion (fun j ↦ sShapedGridCone (x j) x) ⟨0, hn_pos⟩)
    rw [mem_incConcaveCone_iff] at hθ
    rw [mem_sShapedGridCone_grid_iff hx hx01 ⟨0, hn_pos⟩]
    exact ⟨hθ.1, fun _ hk ↦ by simp at hk, fun k _ hk ↦ hθ.2 k hk⟩
  · push Not at hmx
    by_cases hxm : x ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩ ≤ m
    · rw [sShapedGridCone_eq_incConvexCone_of_ge hx hx01 hm hn_pos hxm]
      refine Set.Subset.trans (fun θ hθ ↦ ?_)
        (Set.subset_iUnion (fun j ↦ sShapedGridCone (x j) x)
          ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩)
      rw [mem_incConvexCone_iff] at hθ
      rw [mem_sShapedGridCone_grid_iff hx hx01 ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩]
      exact ⟨hθ.1, fun k hk ↦ hθ.2 k (by simp at hk; omega), fun k hjk hk ↦ by simp at hjk; omega⟩
    · push Not at hxm
      -- Step 2: Grid-node inflection points are immediate; otherwise locate $x_k < m < x_{k+1}$.
      by_cases hgrid : ∃ j : Fin n, m = x j
      · rcases hgrid with ⟨j, rfl⟩
        exact Set.subset_iUnion (fun j ↦ sShapedGridCone (x j) x) j
      · push Not at hgrid
        obtain ⟨k, hk1, hxkm, hmk1'⟩ :=
          exists_grid_interval_of_strict_between hn_pos hmx hxm hgrid
        intro θ hθ
        obtain ⟨hmono, hleft, hright, hfm⟩ :=
          (mem_sShapedGridCone_between_iff hx hx01 hk1 hm hxkm hmk1' θ).mp hθ
        -- Step 3: Deduce from the Fourier–Motzkin inequality that either $L \le s_k$ or $R \le
        -- s_k$.
        set dL : ℝ := m - x ⟨k, by omega⟩
        set dR : ℝ := x ⟨k + 1, hk1⟩ - m
        set L : ℝ := if 1 ≤ k then gridSlope x θ (k - 1) else 0
        set R : ℝ := if k + 2 < n then gridSlope x θ (k + 1) else 0
        have hdL : 0 < dL := sub_pos.mpr hxkm
        have hdR : 0 < dR := sub_pos.mpr hmk1'
        have hstep := gridSlope_mul_sub hx θ hk1
        have hsum : dL * (gridSlope x θ k - L) + dR * (gridSlope x θ k - R) ≥ 0 := by
          have h1 : dL * gridSlope x θ k + dR * gridSlope x θ k =
              θ ⟨k + 1, hk1⟩ - θ ⟨k, by omega⟩ := by
            have : (dL + dR) = x ⟨k + 1, hk1⟩ - x ⟨k, by omega⟩ := by simp [dL, dR]
            linarith
          linarith
        by_cases hL : L ≤ gridSlope x θ k
        · refine Set.mem_iUnion.mpr ⟨⟨k + 1, hk1⟩,
            (mem_sShapedGridCone_grid_iff hx hx01 ⟨k + 1, hk1⟩ θ).mpr
              ⟨hmono, fun i hi ↦ ?_, fun i hki hi ↦ hright i (by simp only at hki; exact hki) hi⟩⟩
          simp only at hi
          by_cases hik : i + 1 < k
          · exact hleft i hik
          · have hkpos : 1 ≤ k := by omega
            have hi_eq : i = k - 1 := by omega
            rw [hi_eq]
            simpa [L, hkpos] using hL
        · push Not at hL
          have hR : R ≤ gridSlope x θ k := by
            by_contra hR'
            push Not at hR'
            have hneg1 : dL * (gridSlope x θ k - L) < 0 :=
              mul_neg_of_pos_of_neg hdL (sub_neg.mpr hL)
            have hneg2 : dR * (gridSlope x θ k - R) < 0 :=
              mul_neg_of_pos_of_neg hdR (sub_neg.mpr hR')
            linarith
          refine Set.mem_iUnion.mpr ⟨⟨k, by omega⟩,
            (mem_sShapedGridCone_grid_iff hx hx01 ⟨k, by omega⟩ θ).mpr
              ⟨hmono, fun i hi ↦ hleft i (by simp only at hi; exact hi), fun i hki hi ↦ ?_⟩⟩
          simp only at hki
          by_cases heq : i = k
          · subst heq
            simpa [R, hi] using hR
          · exact hright i (by omega) hi

/-- On a nonempty strictly increasing grid $x$ in $[0, 1]$, `sShapedGridConeUnion x` is the
finite union of the grid-point cones `sShapedGridCone (x j) x`. -/
theorem sShapedGridConeUnion_eq_iUnion_grid {x : Fin n → ℝ} (hx : StrictMono x)
    (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) [NeZero n] :
    sShapedGridConeUnion x = ⋃ j : Fin n, sShapedGridCone (x j) x := by
  rw [sShapedGridConeUnion_eq_iUnion]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ hm ↦
      sShapedGridCone_subset_iUnion_grid hx hx01 hm)
    (Set.iUnion_subset fun j ↦ Set.subset_iUnion₂_of_subset (x j) (hx01 j) (fun _ h ↦ h))

/-- On a nonempty strictly increasing grid $x$ in $[0, 1]$, `sShapedGridClassUnion x` is the
finite union of the grid-point classes `sShapedGridClass (x j) x`. -/
theorem sShapedGridClassUnion_eq_iUnion_grid {x : Fin n → ℝ} (hx : StrictMono x)
    (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) [NeZero n] :
    sShapedGridClassUnion x = ⋃ j : Fin n, sShapedGridClass (x j) x := by
  ext f
  rw [mem_sShapedGridClassUnion_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨hf_s, hf_grid⟩
    rcases (mem_piecewiseAffineGrid_iff x f).mp hf_grid with ⟨θ, rfl⟩
    have hθ_u : θ ∈ sShapedGridConeUnion x :=
      (mem_sShapedGridConeUnion_iff x θ).mpr
        ⟨piecewiseAffineInterp x θ, hf_s, piecewiseAffineInterp_apply_grid hx θ⟩
    rw [sShapedGridConeUnion_eq_iUnion_grid hx hx01, Set.mem_iUnion] at hθ_u
    rcases hθ_u with ⟨j, hj⟩
    exact ⟨j, (piecewiseAffineInterp_mem_sShapedGridClass_iff hx (x j) θ).mpr hj⟩
  · rintro ⟨j, hj⟩
    rw [sShapedGridClass_eq_inter_at_grid hx hx01 j, Set.mem_inter_iff] at hj
    refine ⟨?_, hj.2⟩
    rw [mem_sShapedClass_iff, isSShaped_def]
    exact ⟨x j, (mem_sShapedClassAt_iff (x j) f).mp hj.1⟩

/-! ### Four-point counterexample and private grid witnesses -/

private lemma fin5_mid_strictMono :
    StrictMono (![0, 1 / 3, 1 / 2, 2 / 3, 1] : Fin 5 → ℝ) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> simp <;> norm_num

private lemma piecewiseAffineInterp_fin5_mid_mem_sShapedClassAt (θ' : Fin 5 → ℝ)
    (hmono : ∀ k : ℕ, k + 1 < 5 →
      0 ≤ gridSlope (![0, 1 / 3, 1 / 2, 2 / 3, 1] : Fin 5 → ℝ) θ' k)
    (hconv : gridSlope (![0, 1 / 3, 1 / 2, 2 / 3, 1] : Fin 5 → ℝ) θ' 0 ≤
      gridSlope (![0, 1 / 3, 1 / 2, 2 / 3, 1] : Fin 5 → ℝ) θ' 1)
    (hconc : gridSlope (![0, 1 / 3, 1 / 2, 2 / 3, 1] : Fin 5 → ℝ) θ' 3 ≤
      gridSlope (![0, 1 / 3, 1 / 2, 2 / 3, 1] : Fin 5 → ℝ) θ' 2) :
    piecewiseAffineInterp (![0, 1 / 3, 1 / 2, 2 / 3, 1] : Fin 5 → ℝ) θ' ∈
      sShapedClassAt (1 / 2) := by
  let x' : Fin 5 → ℝ := ![0, 1 / 3, 1 / 2, 2 / 3, 1]
  have hx' : StrictMono x' := fin5_mid_strictMono
  have hx'2 : x' 2 = 1 / 2 := by simp [x']
  rw [← hx'2, mem_sShapedClassAt_iff, isSShapedAt_def, isSShapedOn_def]
  refine ⟨by simp [x']; norm_num,
    (monotone_piecewiseAffineInterp_iff_gridSlope_nonneg hx' θ' |>.mpr hmono).monotoneOn _,
    (convexOn_Iic_piecewiseAffineInterp_of_slopes hx' θ' 2 fun k hk ↦ ?_).subset
      Set.Icc_subset_Iic_self (convex_Icc 0 (x' 2)),
    (concaveOn_Ici_piecewiseAffineInterp_of_slopes hx' θ' 2 fun k h2k hk ↦ ?_).subset
      Set.Icc_subset_Ici_self (convex_Icc (x' 2) 1)⟩
  · rw [show k = 0 by simp at hk; omega]
    exact hconv
  · simp at h2k
    rw [show k = 2 by omega]
    exact hconc

private theorem witness_mem_sShapedGridCone_fin4 :
    (![0, 0, 1, 2] : Fin 4 → ℝ) ∈ sShapedGridCone (1 / 2) ![0, 1 / 3, 2 / 3, 1] := by
  let x' : Fin 5 → ℝ := ![0, 1 / 3, 1 / 2, 2 / 3, 1]
  let θ' : Fin 5 → ℝ := ![0, 0, 1 / 2, 1, 2]
  have hg_at : piecewiseAffineInterp x' θ' ∈ sShapedClassAt (1 / 2) := by
    refine piecewiseAffineInterp_fin5_mid_mem_sShapedClassAt θ' (fun k hk ↦ ?_) ?_ ?_
    · have hlt : k < 4 := by omega
      interval_cases k <;> rw [gridSlope_of_lt x' θ' (by omega)] <;> simp [x', θ'] <;> norm_num
    · rw [gridSlope_of_lt x' θ' (by omega), gridSlope_of_lt x' θ' (by omega)]
      simp [x', θ']; norm_num
    · rw [gridSlope_of_lt x' θ' (by omega), gridSlope_of_lt x' θ' (by omega)]
      simp [x', θ']; norm_num
  rw [mem_sShapedGridCone_iff]
  refine ⟨piecewiseAffineInterp x' θ', hg_at, fun i ↦ ?_⟩
  fin_cases i
  · exact (congrArg _ (by simp [x'] : (![0, 1 / 3, 2 / 3, 1] : Fin 4 → ℝ) 0 = x' 0)).trans
      ((piecewiseAffineInterp_apply_grid fin5_mid_strictMono θ' 0).trans (by simp [θ']))
  · exact (congrArg _ (by simp [x'] : (![0, 1 / 3, 2 / 3, 1] : Fin 4 → ℝ) 1 = x' 1)).trans
      ((piecewiseAffineInterp_apply_grid fin5_mid_strictMono θ' 1).trans (by simp [θ']))
  · exact (congrArg _ (by simp [x'] : (![0, 1 / 3, 2 / 3, 1] : Fin 4 → ℝ) 2 = x' 3)).trans
      ((piecewiseAffineInterp_apply_grid fin5_mid_strictMono θ' 3).trans (by simp [θ']))
  · exact (congrArg _ (by simp [x'] : (![0, 1 / 3, 2 / 3, 1] : Fin 4 → ℝ) 3 = x' 4)).trans
      ((piecewiseAffineInterp_apply_grid fin5_mid_strictMono θ' 4).trans (by simp [θ']))

/-- `sShapedGridConeUnion` on the equispaced 4-point grid $(0, 1/3, 2/3, 1)$ is not convex. -/
theorem not_convex_sShapedGridConeUnion_fin4 :
    ¬ Convex ℝ (sShapedGridConeUnion (![0, 1 / 3, 2 / 3, 1] : Fin 4 → ℝ)) := by
  intro hconv
  let x : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> simp [x] <;> norm_num
  have hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> simp [x] <;> norm_num
  let θ₁ : Fin 4 → ℝ := ![0, 0, 0, 1]
  let θ₂ : Fin 4 → ℝ := ![0, 1, 1, 1]
  have hθ₁ : θ₁ ∈ sShapedGridConeUnion x := by
    rw [sShapedGridConeUnion_eq_iUnion]
    refine Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨by norm_num, ?_⟩⟩
    rw [← incConvexCone_eq_sShapedGridCone_one hx hx01, mem_incConvexCone_iff]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hlt : k < 3 := by omega
      interval_cases k
      · rw [gridSlope_of_lt x θ₁ (by omega)]; simp [x, θ₁]
      · rw [gridSlope_of_lt x θ₁ (by omega)]; simp [x, θ₁]
      · rw [gridSlope_of_lt x θ₁ (by omega)]; simp [x, θ₁]; norm_num
    · have hlt : k < 2 := by omega
      interval_cases k
      · rw [gridSlope_of_lt x θ₁ (by omega), gridSlope_of_lt x θ₁ (by omega)]
        simp [x, θ₁]
      · rw [gridSlope_of_lt x θ₁ (by omega), gridSlope_of_lt x θ₁ (by omega)]
        simp [x, θ₁]; norm_num
  have hθ₂ : θ₂ ∈ sShapedGridConeUnion x := by
    rw [sShapedGridConeUnion_eq_iUnion]
    refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨by norm_num, ?_⟩⟩
    rw [← incConcaveCone_eq_sShapedGridCone_zero hx hx01, mem_incConcaveCone_iff]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hlt : k < 3 := by omega
      interval_cases k <;> rw [gridSlope_of_lt x θ₂ (by omega)] <;> simp [x, θ₂]
    · have hlt : k < 2 := by omega
      interval_cases k <;>
        · rw [gridSlope_of_lt x θ₂ (by omega), gridSlope_of_lt x θ₂ (by omega)]
          simp [x, θ₂]
  have hmid : (1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂ ∈ sShapedGridConeUnion x :=
    hconv hθ₁ hθ₂ (by norm_num) (by norm_num) (by norm_num)
  rw [sShapedGridConeUnion_eq_iUnion_grid hx hx01, Set.mem_iUnion] at hmid
  rcases hmid with ⟨j, hj⟩
  rw [mem_sShapedGridCone_grid_iff hx hx01 j] at hj
  rcases hj with ⟨_, hleft, hright⟩
  let θm : Fin 4 → ℝ := (1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂
  have hs0 : gridSlope x θm 0 = 3 / 2 := by
    rw [gridSlope_of_lt x θm (by omega)]; simp [x, θm, θ₁, θ₂]; norm_num
  have hs1 : gridSlope x θm 1 = 0 := by
    rw [gridSlope_of_lt x θm (by omega)]; simp [x, θm, θ₁, θ₂]
  have hs2 : gridSlope x θm 2 = 3 / 2 := by
    rw [gridSlope_of_lt x θm (by omega)]; simp [x, θm, θ₁, θ₂]; norm_num
  rcases j with ⟨jv, hjv⟩
  simp only at hleft hright
  interval_cases jv
  · have h := hright 1 (by omega) (by omega)
    change gridSlope x θm 2 ≤ gridSlope x θm 1 at h
    rw [hs1, hs2] at h; norm_num at h
  · have h := hright 1 (by omega) (by omega)
    change gridSlope x θm 2 ≤ gridSlope x θm 1 at h
    rw [hs1, hs2] at h; norm_num at h
  · have h := hleft 0 (by omega)
    change gridSlope x θm 0 ≤ gridSlope x θm 1 at h
    rw [hs0, hs1] at h; norm_num at h
  · have h := hleft 0 (by omega)
    change gridSlope x θm 0 ≤ gridSlope x θm 1 at h
    rw [hs0, hs1] at h; norm_num at h

private theorem sShapedGridClass_ne_inter_witness :
    sShapedGridClass (1 / 2) (![0, 1 / 3, 2 / 3, 1] : Fin 4 → ℝ) ≠
      sShapedClassAt (1 / 2) ∩ piecewiseAffineGrid ![0, 1 / 3, 2 / 3, 1] := by
  let x : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> simp [x] <;> norm_num
  let θ : Fin 4 → ℝ := ![0, 0, 1, 7 / 3]
  let f : ℝ → ℝ := piecewiseAffineInterp x θ
  have hf_mem : f ∈ sShapedGridClass (1 / 2) x := by
    rw [piecewiseAffineInterp_mem_sShapedGridClass_iff hx]
    let x' : Fin 5 → ℝ := ![0, 1 / 3, 1 / 2, 2 / 3, 1]
    let θ' : Fin 5 → ℝ := ![0, 0, 0, 1, 7 / 3]
    have hg_at : piecewiseAffineInterp x' θ' ∈ sShapedClassAt (1 / 2) := by
      refine piecewiseAffineInterp_fin5_mid_mem_sShapedClassAt θ' (fun k hk ↦ ?_) ?_ ?_
      · have hlt : k < 4 := by omega
        interval_cases k <;> rw [gridSlope_of_lt x' θ' (by omega)] <;> simp [x', θ'] <;> norm_num
      · rw [gridSlope_of_lt x' θ' (by omega), gridSlope_of_lt x' θ' (by omega)]
        simp [x', θ']
      · rw [gridSlope_of_lt x' θ' (by omega), gridSlope_of_lt x' θ' (by omega)]
        simp [x', θ']; norm_num
    rw [mem_sShapedGridCone_iff]
    refine ⟨piecewiseAffineInterp x' θ', hg_at, fun i ↦ ?_⟩
    fin_cases i
    · exact (congrArg _ (by simp [x, x'] : x 0 = x' 0)).trans
        ((piecewiseAffineInterp_apply_grid fin5_mid_strictMono θ' 0).trans (by simp [θ, θ']))
    · exact (congrArg _ (by simp [x, x'] : x 1 = x' 1)).trans
        ((piecewiseAffineInterp_apply_grid fin5_mid_strictMono θ' 1).trans (by simp [θ, θ']))
    · exact (congrArg _ (by simp [x, x'] : x 2 = x' 3)).trans
        ((piecewiseAffineInterp_apply_grid fin5_mid_strictMono θ' 3).trans (by simp [θ, θ']))
    · exact (congrArg _ (by simp [x, x'] : x 3 = x' 4)).trans
        ((piecewiseAffineInterp_apply_grid fin5_mid_strictMono θ' 4).trans (by simp [θ, θ']))
  intro heq
  have hf_inter : f ∈ sShapedClassAt (1 / 2) ∩ piecewiseAffineGrid x := heq ▸ hf_mem
  have hf_at : IsSShapedAt (1 / 2) f := (mem_sShapedClassAt_iff (1 / 2) f).mp hf_inter.1
  rw [isSShapedAt_def] at hf_at
  have hconc : ConcaveOn ℝ (Set.Icc (1 / 2) 1) f := hf_at.concaveOn
  have hsec := hconc.2 (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc (1 / 2) 1)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  have hcomb : (2 / 3 : ℝ) • (1 / 2 : ℝ) + (1 / 3 : ℝ) • (1 : ℝ) = 2 / 3 := by
    simp only [smul_eq_mul]; norm_num
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hsec
  have hf12 : f (1 / 2) = 1 / 2 := by
    have hIcc := piecewiseAffineInterp_eq_on_Icc hx θ (k := 1) (by omega)
      (t := 1 / 2) (by simp [x]; norm_num) (by simp [x]; norm_num)
    have hs1 : gridSlope x θ 1 = 3 := by
      rw [gridSlope_of_lt x θ (by omega)]; simp [x, θ]; norm_num
    change f (1 / 2) = _
    rw [show f = piecewiseAffineInterp x θ from rfl, hIcc, hs1]
    simp [x, θ]; norm_num
  have hf23 : f (2 / 3) = 1 := by
    have h2 : (2 / 3 : ℝ) = x 2 := by simp [x]
    rw [h2]
    exact (piecewiseAffineInterp_apply_grid hx θ 2).trans (by simp [θ])
  have hf1 : f 1 = 7 / 3 := by
    have h3 : (1 : ℝ) = x 3 := by simp [x]
    rw [h3]
    exact (piecewiseAffineInterp_apply_grid hx θ 3).trans (by simp [θ])
  rw [hf12, hf23, hf1] at hsec
  norm_num at hsec

end GeneralGridCones

end PaperLib.ProbabilityTheory
