/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.BoundedVariation.DerivativeTurn
public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Polygonal Derivative Variation Bounds for Convex Functions

Uniform subgradient bounds over bounded sets and piecewise-linear interpolation derivative
variation bounds (using `IntervalSubdivision` and `IntervalSubdivision.piecewiseLinear`) for
globally convex functions on finite-dimensional real inner product spaces.

## Main declarations

* `Convex.exists_subgradient_norm_le_of_isBounded`,
  `Convex.exists_subgradient_norm_le_of_isBounded_on`: uniform subgradient norm bounds over the
  convex hull of bounded sets.
* `IntervalSubdivision.piecewiseLinear_eq_add_smul`,
  `IntervalSubdivision.hasDerivAt_piecewiseLinear_of_mem_Ioo`,
  `IntervalSubdivision.deriv_piecewiseLinear_of_mem_Ioo`,
  `IntervalSubdivision.sum_edist_velocity_le_eDerivVariationOn`,
  `IntervalSubdivision.eDerivVariationOn_piecewiseLinear_le_sum`: derivative calculus and exact
  velocity total variation for `P.piecewiseLinear r`.
* `Convex.slope_convex_comp_piecewiseLinear_mem_Icc`,
  `Convex.deriv_convex_comp_piecewiseLinear_mem_Icc`,
  `Convex.deriv_convex_comp_piecewiseLinear_node_bounds`,
  `Convex.sum_abs_sub_le_of_cell_bounds`,
  `Convex.cell_variation_bound_of_subgradients`,
  `Convex.eDerivVariationOn_comp_piecewiseLinear_le`: slope trapping and `4 * M` derivative
  variation bound for a convex function composed with a closed polygonal curve.
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open Filter Set

/-! ### Piecewise-linear calculus and discrete velocity variation on `IntervalSubdivision` -/

namespace IntervalSubdivision

section GroupInterp

variable {a b : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine segment representation of `P.piecewiseLinear r` on `[P.pts k.castSucc, P.pts k.succ]`
when `P.pts k.castSucc < P.pts k.succ`. -/
theorem piecewiseLinear_eq_add_smul (P : IntervalSubdivision a b) (r : ℝ → E) (k : Fin P.n)
    {t : ℝ} (ht : t ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ)) :
    P.piecewiseLinear r t =
      r (P.pts k.castSucc) +
        (t - P.pts k.castSucc) •
          ((P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))) := by
  rw [P.piecewiseLinear_eq_lineMap r k ht, AffineMap.lineMap_apply_module', div_eq_mul_inv,
    mul_smul, add_comm]

end GroupInterp

section NormedInterp

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On each open subinterval `(P.pts k.castSucc, P.pts k.succ)`, `P.piecewiseLinear r` has
constant derivative `(P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) -
r (P.pts k.castSucc))`. -/
theorem hasDerivAt_piecewiseLinear_of_mem_Ioo (P : IntervalSubdivision a b) (r : ℝ → E)
    (k : Fin P.n) {t : ℝ} (ht : t ∈ Set.Ioo (P.pts k.castSucc) (P.pts k.succ)) :
    HasDerivAt (P.piecewiseLinear r)
      ((P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))) t := by
  let u : E := (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
  have hev : P.piecewiseLinear r =ᶠ[𝓝 t]
      fun τ ↦ r (P.pts k.castSucc) + (τ - P.pts k.castSucc) • u := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ ↦ ?_
    exact P.piecewiseLinear_eq_add_smul r k ⟨hτ.1.le, hτ.2.le⟩
  have hd : HasDerivAt (fun τ ↦ r (P.pts k.castSucc) + (τ - P.pts k.castSucc) • u) u t := by
    simpa using
      ((hasDerivAt_id t).sub_const (P.pts k.castSucc)).smul_const u |>.const_add
        (r (P.pts k.castSucc))
  exact hd.congr_of_eventuallyEq hev

/-- Derivative formula for `P.piecewiseLinear r` on `(P.pts k.castSucc, P.pts k.succ)`. -/
theorem deriv_piecewiseLinear_of_mem_Ioo (P : IntervalSubdivision a b) (r : ℝ → E)
    (k : Fin P.n) {t : ℝ} (ht : t ∈ Set.Ioo (P.pts k.castSucc) (P.pts k.succ)) :
    deriv (P.piecewiseLinear r) t =
      (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc)) :=
  (P.hasDerivAt_piecewiseLinear_of_mem_Ioo r k ht).deriv

private noncomputable def strictCell {a b : ℝ} (P : IntervalSubdivision a b) (t : ℝ) : Fin P.n :=
  let S := Finset.univ.filter fun k : Fin P.n ↦ P.pts k.castSucc < t ∧ t ≤ P.pts k.succ
  if h : S.Nonempty then S.min' h else ⟨0, P.hn⟩

private lemma strictCell_spec {a b : ℝ} (P : IntervalSubdivision a b) {t : ℝ}
    (ht : t ∈ Set.Ioo a b) :
    P.pts (strictCell P t).castSucc < t ∧ t ≤ P.pts (strictCell P t).succ := by
  obtain ⟨k₀, hk₀⟩ := P.exists_pts_castSucc_lt_and_le_pts_succ ⟨ht.1, ht.2.le⟩
  let S := Finset.univ.filter fun k : Fin P.n ↦ P.pts k.castSucc < t ∧ t ≤ P.pts k.succ
  have hS : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
  have hmem := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have heq : strictCell P t = S.min' hS := by simp only [strictCell, S, hS, ↓reduceDIte]
  exact heq ▸ hmem

private lemma monotoneOn_strictCell {a b : ℝ} (P : IntervalSubdivision a b) :
    MonotoneOn (strictCell P) (Set.Ioo a b) := by
  intro t₁ ht₁ t₂ ht₂ ht12
  by_contra hlt
  push Not at hlt
  have h1 := strictCell_spec P ht₁
  have h2 := strictCell_spec P ht₂
  have hpts : P.pts (strictCell P t₂).succ ≤ P.pts (strictCell P t₁).castSucc :=
    P.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
  linarith

private lemma deriv_piecewiseLinear_eq_strictCell (P : IntervalSubdivision a b) (r : ℝ → E)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) (hd : DifferentiableAt ℝ (P.piecewiseLinear r) t) :
    deriv (P.piecewiseLinear r) t =
      (P.pts (strictCell P t).succ - P.pts (strictCell P t).castSucc)⁻¹ •
        (r (P.pts (strictCell P t).succ) - r (P.pts (strictCell P t).castSucc)) := by
  obtain ⟨hlt, hle⟩ := strictCell_spec P ht
  let k := strictCell P t
  have hsk : P.pts k.castSucc < P.pts k.succ := hlt.trans_le hle
  let u : E := (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
  have htend : Tendsto (fun h : ℝ ↦ h⁻¹ • (P.piecewiseLinear r (t + h) - P.piecewiseLinear r t))
      (𝓝[<] 0) (𝓝 (deriv (P.piecewiseLinear r) t)) :=
    hd.hasDerivAt.tendsto_slope_zero_left
  have hev : (fun h : ℝ ↦ h⁻¹ • (P.piecewiseLinear r (t + h) - P.piecewiseLinear r t)) =ᶠ[𝓝[<] 0]
      fun _ ↦ u := by
    have hmem : Set.Ioo (-(t - P.pts k.castSucc)) 0 ∈ 𝓝[<] (0 : ℝ) :=
      Ioo_mem_nhdsLT (by linarith)
    refine Filter.eventuallyEq_of_mem hmem fun h hh ↦ ?_
    have h1 : P.piecewiseLinear r (t + h) =
        r (P.pts k.castSucc) + (t + h - P.pts k.castSucc) • u :=
      P.piecewiseLinear_eq_add_smul r k ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have h2 : P.piecewiseLinear r t = r (P.pts k.castSucc) + (t - P.pts k.castSucc) • u :=
      P.piecewiseLinear_eq_add_smul r k ⟨hlt.le, hle⟩
    have hdiff : P.piecewiseLinear r (t + h) - P.piecewiseLinear r t = h • u := by
      rw [h1, h2]; module
    rw [hdiff, smul_smul, inv_mul_cancel₀ hh.2.ne, one_smul]
  exact (tendsto_const_nhds_iff.mp (htend.congr' hev)).symm

/-- Lower bound on `Analysis.eDerivVariationOn` of `P.piecewiseLinear r` via its segment
velocities. -/
theorem sum_edist_velocity_le_eDerivVariationOn (P : IntervalSubdivision a b)
    (hstrict : StrictMono P.pts) (r : ℝ → E) :
    let u : Fin P.n → E := fun k ↦
      (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
    (∑ i : Fin (P.n - 1),
      edist (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)
        (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩)) ≤
      Analysis.eDerivVariationOn (P.piecewiseLinear r) a b := by
  intro u
  let uN : ℕ → E := fun k ↦ if h : k < P.n then u ⟨k, h⟩ else 0
  have hsum_eq :
      (∑ i : Fin (P.n - 1),
        edist (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)
          (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩)) =
      ∑ i ∈ Finset.range (P.n - 1), edist (uN (i + 1)) (uN i) := by
    calc (∑ i : Fin (P.n - 1),
          edist (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)
            (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩))
        = ∑ i : Fin (P.n - 1), edist (uN (i.1 + 1)) (uN i.1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi0 : i.1 < P.n := Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)
          have hi1 : i.1 + 1 < P.n := Nat.add_lt_of_lt_sub i.2
          simp only [uN, hi0, hi1, ↓reduceDIte]
      _ = ∑ i ∈ Finset.range (P.n - 1), edist (uN (i + 1)) (uN i) :=
          Fin.sum_univ_eq_sum_range (fun k ↦ edist (uN (k + 1)) (uN k)) (P.n - 1)
  rw [hsum_eq]
  rcases Nat.eq_zero_or_pos (P.n - 1) with hn1 | hn1
  · simp [hn1]
  let τ : ℕ → ℝ := fun k ↦
    if h : k < P.n then (P.pts ⟨k, by omega⟩ + P.pts ⟨k + 1, by omega⟩) / 2 else b
  have hτ_mono : MonotoneOn τ (Set.Iic (P.n - 1)) := by
    intro i _ j hj hij
    have hj' : j ≤ P.n - 1 := hj
    have hi_lt : i < P.n := lt_of_le_of_lt hij (lt_of_le_of_lt hj' (Nat.pred_lt P.hn.ne'))
    have hj_lt : j < P.n := lt_of_le_of_lt hj' (Nat.pred_lt P.hn.ne')
    simp only [τ, hi_lt, hj_lt, ↓reduceDIte]
    have h1 : P.pts ⟨i, by omega⟩ ≤ P.pts ⟨j, by omega⟩ :=
      P.monotone (Fin.mk_le_mk.mpr hij)
    have h2 : P.pts ⟨i + 1, by omega⟩ ≤ P.pts ⟨j + 1, by omega⟩ :=
      P.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_succ hij))
    linarith
  have hτ_mem : ∀ k ≤ P.n - 1,
      τ k ∈ {t ∈ Set.Ioo a b | DifferentiableAt ℝ (P.piecewiseLinear r) t} := by
    intro k hk
    have hk_lt : k < P.n := lt_of_le_of_lt hk (Nat.pred_lt P.hn.ne')
    simp only [τ, hk_lt, ↓reduceDIte]
    let kf : Fin P.n := ⟨k, hk_lt⟩
    have hsk : P.pts kf.castSucc < P.pts kf.succ := hstrict Fin.castSucc_lt_succ
    have hmem_Ioo : (P.pts kf.castSucc + P.pts kf.succ) / 2 ∈
        Set.Ioo (P.pts kf.castSucc) (P.pts kf.succ) :=
      ⟨by linarith, by linarith⟩
    have ha : a ≤ P.pts kf.castSucc := (P.pts_mem_Icc kf.castSucc).1
    have hb : P.pts kf.succ ≤ b := (P.pts_mem_Icc kf.succ).2
    refine ⟨⟨lt_of_le_of_lt ha hmem_Ioo.1, lt_of_lt_of_le hmem_Ioo.2 hb⟩, ?_⟩
    exact (P.hasDerivAt_piecewiseLinear_of_mem_Ioo r kf hmem_Ioo).differentiableAt
  have hsum_le := eVariationOn.sum_le_of_monotoneOn_Iic
    (f := deriv (P.piecewiseLinear r)) hτ_mono hτ_mem
  have hcong : ∑ i ∈ Finset.range (P.n - 1), edist (uN (i + 1)) (uN i) =
      ∑ i ∈ Finset.range (P.n - 1),
        edist (deriv (P.piecewiseLinear r) (τ (i + 1))) (deriv (P.piecewiseLinear r) (τ i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < P.n - 1 := Finset.mem_range.mp hi
    have hi0 : i < P.n := by omega
    have hi1 : i + 1 < P.n := by omega
    simp only [uN, τ, hi0, hi1, ↓reduceDIte]
    let k0 : Fin P.n := ⟨i, hi0⟩
    let k1 : Fin P.n := ⟨i + 1, hi1⟩
    have hsk0 : P.pts k0.castSucc < P.pts k0.succ := hstrict Fin.castSucc_lt_succ
    have hsk1 : P.pts k1.castSucc < P.pts k1.succ := hstrict Fin.castSucc_lt_succ
    have hτ0 : (P.pts k0.castSucc + P.pts k0.succ) / 2 ∈
        Set.Ioo (P.pts k0.castSucc) (P.pts k0.succ) := ⟨by linarith, by linarith⟩
    have hτ1 : (P.pts k1.castSucc + P.pts k1.succ) / 2 ∈
        Set.Ioo (P.pts k1.castSucc) (P.pts k1.succ) := ⟨by linarith, by linarith⟩
    have h0 : deriv (P.piecewiseLinear r) ((P.pts k0.castSucc + P.pts k0.succ) / 2) =
        u k0 := P.deriv_piecewiseLinear_of_mem_Ioo r k0 hτ0
    have h1 : deriv (P.piecewiseLinear r) ((P.pts k1.castSucc + P.pts k1.succ) / 2) =
        u k1 := P.deriv_piecewiseLinear_of_mem_Ioo r k1 hτ1
    change edist (u k1) (u k0) =
      edist (deriv (P.piecewiseLinear r) ((P.pts k1.castSucc + P.pts k1.succ) / 2))
        (deriv (P.piecewiseLinear r) ((P.pts k0.castSucc + P.pts k0.succ) / 2))
    rw [h0, h1]
  exact hcong.trans_le hsum_le

/-- Upper bound on `Analysis.eDerivVariationOn` of `P.piecewiseLinear r` via its segment
velocities. -/
theorem eDerivVariationOn_piecewiseLinear_le_sum (P : IntervalSubdivision a b) (r : ℝ → E) :
    let u : Fin P.n → E := fun k ↦
      (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
    Analysis.eDerivVariationOn (P.piecewiseLinear r) a b ≤
      ∑ i : Fin (P.n - 1),
        edist (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)
          (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩) := by
  intro u
  let uN : ℕ → E := fun k ↦ if h : k < P.n then u ⟨k, h⟩ else 0
  have hsum_eq :
      (∑ i : Fin (P.n - 1),
          edist (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)
            (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩)) =
        ∑ i ∈ Finset.range (P.n - 1), edist (uN (i + 1)) (uN i) := by
    calc (∑ i : Fin (P.n - 1),
          edist (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)
            (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩))
        = ∑ i : Fin (P.n - 1), edist (uN (i.1 + 1)) (uN i.1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi0 : i.1 < P.n := Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)
          have hi1 : i.1 + 1 < P.n := Nat.add_lt_of_lt_sub i.2
          simp only [uN, hi0, hi1, ↓reduceDIte]
      _ = ∑ i ∈ Finset.range (P.n - 1), edist (uN (i + 1)) (uN i) :=
          Fin.sum_univ_eq_sum_range (fun k ↦ edist (uN (k + 1)) (uN k)) (P.n - 1)
  rw [hsum_eq, Analysis.eDerivVariationOn_def, eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, t, ht_strict, ht_mem⟩ ↦ ?_
  have hcell_mono : MonotoneOn (fun j ↦ (strictCell P (t j)).1) (Set.Iic n) := by
    intro i hi j hj hij
    exact Fin.val_le_of_le
      (monotoneOn_strictCell P (ht_mem i hi).1 (ht_mem j hj).1 (ht_strict.monotoneOn hi hj hij))
  have hchain : ∀ a d : ℕ,
      edist (uN (a + d)) (uN a) ≤ ∑ k ∈ Finset.Ico a (a + d), edist (uN (k + 1)) (uN k) := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d)]
      calc edist (uN (a + d + 1)) (uN a)
          ≤ edist (uN (a + d + 1)) (uN (a + d)) + edist (uN (a + d)) (uN a) := edist_triangle _ _ _
        _ ≤ edist (uN (a + d + 1)) (uN (a + d)) +
            ∑ k ∈ Finset.Ico a (a + d), edist (uN (k + 1)) (uN k) := add_le_add (le_refl _) ih
        _ = (∑ k ∈ Finset.Ico a (a + d), edist (uN (k + 1)) (uN k)) +
            edist (uN (a + d + 1)) (uN (a + d)) := add_comm _ _
  have hstep : ∑ j ∈ Finset.range n,
      edist (deriv (P.piecewiseLinear r) (t (j + 1))) (deriv (P.piecewiseLinear r) (t j)) ≤
      ∑ j ∈ Finset.range n,
        ∑ k ∈ Finset.Ico (strictCell P (t j)).1 (strictCell P (t (j + 1))).1,
          edist (uN (k + 1)) (uN k) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hj1_le : j + 1 ≤ n := Nat.succ_le_of_lt hj_lt
    have hm0 := ht_mem j (Set.mem_Iic.mpr (Nat.le_of_lt hj_lt))
    have hm1 := ht_mem (j + 1) (Set.mem_Iic.mpr hj1_le)
    rw [deriv_piecewiseLinear_eq_strictCell P r hm0.1 hm0.2,
      deriv_piecewiseLinear_eq_strictCell P r hm1.1 hm1.2]
    have h0_lt : (strictCell P (t j)).1 < P.n := (strictCell P (t j)).2
    have h1_lt : (strictCell P (t (j + 1))).1 < P.n := (strictCell P (t (j + 1))).2
    have hmono_j : (strictCell P (t j)).1 ≤ (strictCell P (t (j + 1))).1 :=
      hcell_mono (Set.mem_Iic.mpr (Nat.le_of_lt hj_lt)) (Set.mem_Iic.mpr hj1_le) (Nat.le_succ j)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmono_j
    change edist (u (strictCell P (t (j + 1)))) (u (strictCell P (t j))) ≤ _
    have he0 : u (strictCell P (t j)) = uN (strictCell P (t j)).1 := by
      simp [uN, h0_lt]
    have he1 : u (strictCell P (t (j + 1))) = uN (strictCell P (t (j + 1))).1 := by
      simp [uN, h1_lt]
    rw [he0, he1, hd]
    exact hchain (strictCell P (t j)).1 d
  refine hstep.trans ?_
  clear hstep
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hsub_le : ∀ q ≤ n,
        ∑ j ∈ Finset.range q,
          ∑ k ∈ Finset.Ico (strictCell P (t j)).1 (strictCell P (t (j + 1))).1,
            edist (uN (k + 1)) (uN k) ≤
        ∑ k ∈ Finset.range (strictCell P (t q)).1, edist (uN (k + 1)) (uN k) := by
      intro q hq
      induction q with
      | zero => simp
      | succ q ihq =>
        rw [Finset.sum_range_succ]
        have hq_le : q ≤ n := Nat.le_of_succ_le hq
        have hmono_q : (strictCell P (t q)).1 ≤ (strictCell P (t (q + 1))).1 :=
          hcell_mono (Set.mem_Iic.mpr hq_le) (Set.mem_Iic.mpr hq) (Nat.le_succ q)
        have hadd := add_le_add (ihq hq_le)
          (le_refl (∑ k ∈ Finset.Ico (strictCell P (t q)).1 (strictCell P (t (q + 1))).1,
            edist (uN (k + 1)) (uN k)))
        exact hadd.trans_eq
          (Finset.sum_range_add_sum_Ico (fun k ↦ edist (uN (k + 1)) (uN k)) hmono_q)
    have hlt_n : (strictCell P (t n)).1 < P.n := (strictCell P (t n)).2
    exact (hsub_le n le_rfl).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_pred_of_lt hlt_n)))

end NormedInterp

end IntervalSubdivision

/-! ### Uniform subgradient norm bounds and polygonal convex composition bounds -/

namespace Convex

section SubgradientBound

/-- On a finite-dimensional real inner product space, a globally convex real function admits a
uniform norm bound on supporting subgradients over the convex hull of any bounded set `D`. -/
theorem exists_subgradient_norm_le_of_isBounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : Bornology.IsBounded D) {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ convexHull ℝ D, ∃ p : E,
      ‖p‖ ≤ M ∧ ∀ y : E, g x + inner ℝ (y - x) p ≤ g y := by
  obtain ⟨R, hDR⟩ := (isBounded_convexHull.mpr hD).subset_closedBall (0 : E)
  let R₀ : ℝ := max R 0
  have hconv_sub : convexHull ℝ D ⊆ Metric.closedBall (0 : E) R₀ :=
    hDR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  have hcont : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  have hne : (Metric.closedBall (0 : E) (R₀ + 1)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨x₀, _, hx₀_max⟩ :=
    (isCompact_closedBall (0 : E) (R₀ + 1)).exists_isMaxOn hne hcont.abs.continuousOn
  let B : ℝ := |g x₀|
  refine ⟨2 * B, by positivity, fun x hx ↦ ?_⟩
  have hball : Metric.closedBall x 1 ⊆ Metric.closedBall (0 : E) (R₀ + 1) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    have hx0 : dist x 0 ≤ R₀ := Metric.mem_closedBall.mp (hconv_sub hx)
    linarith [dist_triangle z x 0]
  obtain ⟨p, hp⟩ := ConvexOn.exists_forall_add_inner_le isOpen_univ hg (Set.mem_univ x)
  have hnorm : 1 * ‖p‖ ≤ 2 * B :=
    TauCeti.mul_norm_le_of_forall_add_inner_le zero_le_one (Set.subset_univ _)
      (fun z hz ↦ hx₀_max (hball hz)) hp
  exact ⟨p, by linarith, fun y ↦ hp y trivial⟩

/-- Uniform norm bound on supporting subgradients of a globally convex function over any bounded
set `D`. -/
theorem exists_subgradient_norm_le_of_isBounded_on
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : Bornology.IsBounded D) {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ D, ∃ p : E,
      ‖p‖ ≤ M ∧ ∀ y : E, g x + inner ℝ (y - x) p ≤ g y :=
  let ⟨M, hM, hp⟩ := exists_subgradient_norm_le_of_isBounded hD hg
  ⟨M, hM, fun x hx ↦ hp x (subset_convexHull ℝ D hx)⟩

end SubgradientBound

section ConvexCompPiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convexOn_seg_affine {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) (x₀ u : E) (t₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ g (x₀ + (t - t₀) • u)) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  have h2 : (α * x + β * y) - t₀ = α * (x - t₀) + β * (y - t₀) := by
    linear_combination t₀ * hαβ
  have hsm : (α + β) • x₀ = x₀ := by rw [hαβ, one_smul]
  have haff : x₀ + ((α * x + β * y) - t₀) • u =
      α • (x₀ + (x - t₀) • u) + β • (x₀ + (y - t₀) • u) :=
    calc x₀ + ((α * x + β * y) - t₀) • u
        = (α + β) • x₀ + (α * (x - t₀) + β * (y - t₀)) • u := by rw [hsm, h2]
      _ = (α • x₀ + β • x₀) + (α • (x - t₀) • u + β • (y - t₀) • u) := by
          rw [add_smul, add_smul, mul_smul, mul_smul]
      _ = (α • x₀ + α • (x - t₀) • u) + (β • x₀ + β • (y - t₀) • u) := by
          ac_rfl
      _ = α • (x₀ + (x - t₀) • u) + β • (x₀ + (y - t₀) • u) := by
          rw [← smul_add, ← smul_add]
  rw [haff]
  simpa only [smul_eq_mul] using hg.2 trivial trivial hα hβ hαβ

/-- Segment difference-quotient bounds for the composition of a convex function `g` with
`P.piecewiseLinear r` on `[P.pts k.castSucc, P.pts k.succ]`. -/
theorem slope_convex_comp_piecewiseLinear_mem_Icc
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) {a₀ b₀ : ℝ}
    (P : IntervalSubdivision a₀ b₀) (hstrict : StrictMono P.pts)
    {r : ℝ → E} {k : Fin P.n} {v₀ v₁ : E}
    (hv₀ : ∀ y : E, g (r (P.pts k.castSucc)) + inner ℝ (y - r (P.pts k.castSucc)) v₀ ≤ g y)
    (hv₁ : ∀ y : E, g (r (P.pts k.succ)) + inner ℝ (y - r (P.pts k.succ)) v₁ ≤ g y)
    {a b : ℝ} (ha : P.pts k.castSucc ≤ a) (hab : a < b) (hb : b ≤ P.pts k.succ) :
    let L := P.piecewiseLinear r
    let u := (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
    inner ℝ u v₀ ≤ (g (L b) - g (L a)) / (b - a) ∧
      (g (L b) - g (L a)) / (b - a) ≤ inner ℝ u v₁ := by
  intro L u
  have hsk : P.pts k.castSucc < P.pts k.succ := hstrict Fin.castSucc_lt_succ
  let φ : ℝ → ℝ := fun t ↦ g (r (P.pts k.castSucc) + (t - P.pts k.castSucc) • u)
  have hφ_conv : ConvexOn ℝ Set.univ φ := convexOn_seg_affine hg (r (P.pts k.castSucc)) u
    (P.pts k.castSucc)
  have hP_eq : ∀ t ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ), g (L t) = φ t := fun t ht ↦ by
    dsimp [L, φ, u]
    rw [P.piecewiseLinear_eq_add_smul r k ht]
  have hφ_right : r (P.pts k.castSucc) + (P.pts k.succ - P.pts k.castSucc) • u =
      r (P.pts k.succ) := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr hsk).ne', one_smul, add_sub_cancel]
  have hlow_from_sk : ∀ z : ℝ, P.pts k.castSucc < z →
      inner ℝ u v₀ ≤ (φ z - φ (P.pts k.castSucc)) / (z - P.pts k.castSucc) := by
    intro z hkz
    have hsub := hv₀ (r (P.pts k.castSucc) + (z - P.pts k.castSucc) • u)
    have hdiff : (r (P.pts k.castSucc) + (z - P.pts k.castSucc) • u) - r (P.pts k.castSucc) =
        (z - P.pts k.castSucc) • u := by module
    rw [hdiff, real_inner_smul_left] at hsub
    have hz_pos : 0 < z - P.pts k.castSucc := sub_pos.mpr hkz
    rw [le_div_iff₀ hz_pos]
    dsimp [φ]
    simp only [sub_self, zero_smul, add_zero]
    linarith
  have hhigh_to_sk1 : ∀ z : ℝ, z < P.pts k.succ →
      (φ (P.pts k.succ) - φ z) / (P.pts k.succ - z) ≤ inner ℝ u v₁ := by
    intro z hzk
    have hsub := hv₁ (r (P.pts k.castSucc) + (z - P.pts k.castSucc) • u)
    have hdiff : (r (P.pts k.castSucc) + (z - P.pts k.castSucc) • u) - r (P.pts k.succ) =
        -(P.pts k.succ - z) • u := by
      rw [← hφ_right]; module
    rw [hdiff, real_inner_smul_left] at hsub
    have hz_pos : 0 < P.pts k.succ - z := sub_pos.mpr hzk
    rw [div_le_iff₀ hz_pos]
    dsimp [φ]
    rw [hφ_right]
    linarith
  have haIcc : a ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ) := ⟨ha, hab.le.trans hb⟩
  have hbIcc : b ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ) := ⟨ha.trans hab.le, hb⟩
  rw [hP_eq b hbIcc, hP_eq a haIcc]
  constructor
  · rcases eq_or_lt_of_le ha with rfl | hka
    · exact hlow_from_sk b hab
    · exact (hlow_from_sk a hka).trans
        (hφ_conv.slope_mono_adjacent (Set.mem_univ (P.pts k.castSucc)) (Set.mem_univ b) hka hab)
  · rcases eq_or_lt_of_le hb with rfl | hbk
    · exact hhigh_to_sk1 a hab
    · exact (hφ_conv.slope_mono_adjacent (Set.mem_univ a) (Set.mem_univ (P.pts k.succ)) hab
        hbk).trans (hhigh_to_sk1 b hbk)

/-- On each open subinterval `(P.pts k.castSucc, P.pts k.succ)`, the derivative of
`g ∘ P.piecewiseLinear r` lies in `[⟪u k, v₀⟫, ⟪u k, v₁⟫]`. -/
theorem deriv_convex_comp_piecewiseLinear_mem_Icc
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) {a₀ b₀ : ℝ}
    (P : IntervalSubdivision a₀ b₀) (hstrict : StrictMono P.pts)
    {r : ℝ → E} {k : Fin P.n} {v₀ v₁ : E}
    (hv₀ : ∀ y : E, g (r (P.pts k.castSucc)) + inner ℝ (y - r (P.pts k.castSucc)) v₀ ≤ g y)
    (hv₁ : ∀ y : E, g (r (P.pts k.succ)) + inner ℝ (y - r (P.pts k.succ)) v₁ ≤ g y)
    {t : ℝ} (ht : t ∈ Set.Ioo (P.pts k.castSucc) (P.pts k.succ))
    (hd : DifferentiableAt ℝ (g ∘ P.piecewiseLinear r) t) :
    let L := P.piecewiseLinear r
    let u := (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
    inner ℝ u v₀ ≤ deriv (g ∘ L) t ∧ deriv (g ∘ L) t ≤ inner ℝ u v₁ := by
  intro L u
  have htend : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (L (t + h)) - g (L t))) (𝓝[>] 0)
      (𝓝 (deriv (g ∘ L) t)) := by
    simpa [smul_eq_mul] using hd.hasDerivAt.tendsto_slope_zero_right
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0,
      inner ℝ u v₀ ≤ h⁻¹ * (g (L (t + h)) - g (L t)) ∧
        h⁻¹ * (g (L (t + h)) - g (L t)) ≤ inner ℝ u v₁ := by
    have hmem : Set.Ioo 0 (P.pts k.succ - t) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (sub_pos.mpr ht.2)
    refine Filter.eventually_of_mem hmem fun h hh ↦ ?_
    have hslope := slope_convex_comp_piecewiseLinear_mem_Icc hg P hstrict hv₀ hv₁
      (a := t) (b := t + h) ht.1.le (by linarith [hh.1]) (by linarith [hh.2])
    dsimp only at hslope
    simpa only [add_sub_cancel_left, div_eq_inv_mul] using hslope
  exact ⟨ge_of_tendsto htend (hev.mono fun _ h ↦ h.1),
    le_of_tendsto htend (hev.mono fun _ h ↦ h.2)⟩

/-- At any interior node `P.pts ⟨k + 1, _⟩` (`k < P.n - 1`) where `g ∘ P.piecewiseLinear r` is
differentiable, its derivative is trapped between the left and right difference quotients of
`g ∘ r` and satisfies both adjacent cell subgradient bounds. -/
theorem deriv_convex_comp_piecewiseLinear_node_bounds
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) {a₀ b₀ : ℝ}
    (P : IntervalSubdivision a₀ b₀) (hstrict : StrictMono P.pts)
    {r : ℝ → E} {k : Fin (P.n - 1)} {v₀ v₁ v₂ : E}
    (hv₀ : ∀ y : E, g (r (P.pts ⟨k.1, by omega⟩)) +
      inner ℝ (y - r (P.pts ⟨k.1, by omega⟩)) v₀ ≤ g y)
    (hv₁ : ∀ y : E, g (r (P.pts ⟨k.1 + 1, by omega⟩)) +
      inner ℝ (y - r (P.pts ⟨k.1 + 1, by omega⟩)) v₁ ≤ g y)
    (hv₂ : ∀ y : E, g (r (P.pts ⟨k.1 + 2, by omega⟩)) +
      inner ℝ (y - r (P.pts ⟨k.1 + 2, by omega⟩)) v₂ ≤ g y)
    (hd : DifferentiableAt ℝ (g ∘ P.piecewiseLinear r) (P.pts ⟨k.1 + 1, by omega⟩)) :
    let L := P.piecewiseLinear r
    let k₀ : Fin P.n := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.pred_le P.n)⟩
    let k₁ : Fin P.n := ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩
    let u₀ := (P.pts k₀.succ - P.pts k₀.castSucc)⁻¹ • (r (P.pts k₀.succ) - r (P.pts k₀.castSucc))
    let u₁ := (P.pts k₁.succ - P.pts k₁.castSucc)⁻¹ • (r (P.pts k₁.succ) - r (P.pts k₁.castSucc))
    (g (r (P.pts k₀.succ)) - g (r (P.pts k₀.castSucc))) / (P.pts k₀.succ - P.pts k₀.castSucc) ≤
        deriv (g ∘ L) (P.pts k₀.succ) ∧
      deriv (g ∘ L) (P.pts k₀.succ) ≤
        (g (r (P.pts k₁.succ)) - g (r (P.pts k₁.castSucc))) / (P.pts k₁.succ - P.pts k₁.castSucc) ∧
      inner ℝ u₀ v₀ ≤ deriv (g ∘ L) (P.pts k₀.succ) ∧
      deriv (g ∘ L) (P.pts k₀.succ) ≤ inner ℝ u₀ v₁ ∧
      inner ℝ u₁ v₁ ≤ deriv (g ∘ L) (P.pts k₀.succ) ∧
      deriv (g ∘ L) (P.pts k₀.succ) ≤ inner ℝ u₁ v₂ := by
  intro L k₀ k₁ u₀ u₁
  have hsk₀ : P.pts k₀.castSucc < P.pts k₀.succ := hstrict Fin.castSucc_lt_succ
  have hsk₁ : P.pts k₁.castSucc < P.pts k₁.succ := hstrict Fin.castSucc_lt_succ
  have hpt_eq : (P.pts k₀.succ : ℝ) = P.pts k₁.castSucc := rfl
  have hd' : DifferentiableAt ℝ (g ∘ L) (P.pts k₀.succ) := hd
  have htend_left : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (L (P.pts k₀.succ + h)) - g (L (P.pts k₀.succ))))
      (𝓝[<] 0) (𝓝 (deriv (g ∘ L) (P.pts k₀.succ))) := by
    simpa [smul_eq_mul] using hd'.hasDerivAt.tendsto_slope_zero_left
  have htend_right :
      Tendsto (fun h : ℝ ↦ h⁻¹ * (g (L (P.pts k₀.succ + h)) - g (L (P.pts k₀.succ))))
        (𝓝[>] 0) (𝓝 (deriv (g ∘ L) (P.pts k₀.succ))) := by
    simpa [smul_eq_mul] using hd'.hasDerivAt.tendsto_slope_zero_right
  have hev_left : ∀ᶠ h : ℝ in 𝓝[<] 0,
      inner ℝ u₀ v₀ ≤ h⁻¹ * (g (L (P.pts k₀.succ + h)) - g (L (P.pts k₀.succ))) ∧
        h⁻¹ * (g (L (P.pts k₀.succ + h)) - g (L (P.pts k₀.succ))) ≤ inner ℝ u₀ v₁ := by
    have hmem : Set.Ioo (-(P.pts k₀.succ - P.pts k₀.castSucc)) 0 ∈ 𝓝[<] (0 : ℝ) :=
      Ioo_mem_nhdsLT (by linarith)
    refine Filter.eventually_of_mem hmem fun h hh ↦ ?_
    have hslope := slope_convex_comp_piecewiseLinear_mem_Icc hg P hstrict (k := k₀) hv₀ hv₁
      (a := P.pts k₀.succ + h) (b := P.pts k₀.succ)
      (by linarith [hh.1]) (by linarith [hh.2]) le_rfl
    dsimp only at hslope
    have heq : h⁻¹ * (g (L (P.pts k₀.succ + h)) - g (L (P.pts k₀.succ))) =
        (g (L (P.pts k₀.succ)) - g (L (P.pts k₀.succ + h))) /
          (P.pts k₀.succ - (P.pts k₀.succ + h)) := by
      have hh0 : h ≠ 0 := hh.2.ne
      field_simp [hh0]; ring
    rw [heq]
    exact hslope
  have hev_right : ∀ᶠ h : ℝ in 𝓝[>] 0,
      inner ℝ u₁ v₁ ≤ h⁻¹ * (g (L (P.pts k₀.succ + h)) - g (L (P.pts k₀.succ))) ∧
        h⁻¹ * (g (L (P.pts k₀.succ + h)) - g (L (P.pts k₀.succ))) ≤ inner ℝ u₁ v₂ := by
    have hmem : Set.Ioo 0 (P.pts k₁.succ - P.pts k₁.castSucc) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (sub_pos.mpr hsk₁)
    refine Filter.eventually_of_mem hmem fun h hh ↦ ?_
    have hslope := slope_convex_comp_piecewiseLinear_mem_Icc hg P hstrict (k := k₁) hv₁ hv₂
      (a := P.pts k₁.castSucc) (b := P.pts k₁.castSucc + h)
      le_rfl (by linarith [hh.1]) (by linarith [hh.2])
    dsimp only at hslope
    simpa only [add_sub_cancel_left, div_eq_inv_mul, hpt_eq] using hslope
  have hleft_lo : inner ℝ u₀ v₀ ≤ deriv (g ∘ L) (P.pts k₀.succ) :=
    ge_of_tendsto htend_left (hev_left.mono fun _ h ↦ h.1)
  have hleft_hi : deriv (g ∘ L) (P.pts k₀.succ) ≤ inner ℝ u₀ v₁ :=
    le_of_tendsto htend_left (hev_left.mono fun _ h ↦ h.2)
  have hright_lo : inner ℝ u₁ v₁ ≤ deriv (g ∘ L) (P.pts k₀.succ) :=
    ge_of_tendsto htend_right (hev_right.mono fun _ h ↦ h.1)
  have hright_hi : deriv (g ∘ L) (P.pts k₀.succ) ≤ inner ℝ u₁ v₂ :=
    le_of_tendsto htend_right (hev_right.mono fun _ h ↦ h.2)
  have hq_left_deriv :
      (g (r (P.pts k₀.succ)) - g (r (P.pts k₀.castSucc))) / (P.pts k₀.succ - P.pts k₀.castSucc) ≤
        deriv (g ∘ L) (P.pts k₀.succ) := by
    let φ₀ : ℝ → ℝ := fun t ↦ g (r (P.pts k₀.castSucc) + (t - P.pts k₀.castSucc) • u₀)
    have hφ₀_conv : ConvexOn ℝ Set.univ φ₀ := convexOn_seg_affine hg (r (P.pts k₀.castSucc)) u₀
      (P.pts k₀.castSucc)
    have hP₀ : ∀ t ∈ Set.Icc (P.pts k₀.castSucc) (P.pts k₀.succ), g (L t) = φ₀ t := fun t ht ↦ by
      dsimp [L, φ₀, u₀]
      rw [P.piecewiseLinear_eq_add_smul r k₀ ht]
    have hev_sec : ∀ᶠ h : ℝ in 𝓝[<] 0,
        (g (r (P.pts k₀.succ)) - g (r (P.pts k₀.castSucc))) /
            (P.pts k₀.succ - P.pts k₀.castSucc) ≤
          h⁻¹ * (g (L (P.pts k₀.succ + h)) - g (L (P.pts k₀.succ))) := by
      have hmem : Set.Ioo (-(P.pts k₀.succ - P.pts k₀.castSucc)) 0 ∈ 𝓝[<] (0 : ℝ) :=
        Ioo_mem_nhdsLT (by linarith)
      refine Filter.eventually_of_mem hmem fun h hh ↦ ?_
      have haIcc : P.pts k₀.castSucc ∈ Set.Icc (P.pts k₀.castSucc) (P.pts k₀.succ) :=
        ⟨le_rfl, hsk₀.le⟩
      have hmIcc : P.pts k₀.succ + h ∈ Set.Icc (P.pts k₀.castSucc) (P.pts k₀.succ) :=
        ⟨by linarith [hh.1], by linarith [hh.2]⟩
      have hbIcc : P.pts k₀.succ ∈ Set.Icc (P.pts k₀.castSucc) (P.pts k₀.succ) :=
        ⟨hsk₀.le, le_rfl⟩
      rw [← P.piecewiseLinear_pts r k₀.castSucc, ← P.piecewiseLinear_pts r k₀.succ,
        show P.piecewiseLinear r = L from rfl, hP₀ (P.pts k₀.succ) hbIcc,
        hP₀ (P.pts k₀.castSucc) haIcc, hP₀ (P.pts k₀.succ + h) hmIcc]
      have hsec := hφ₀_conv.secant_mono (Set.mem_univ (P.pts k₀.succ))
        (Set.mem_univ (P.pts k₀.castSucc)) (Set.mem_univ (P.pts k₀.succ + h))
        hsk₀.ne (by linarith [hh.2]) (by linarith [hh.1])
      have hden1 : P.pts k₀.castSucc - P.pts k₀.succ = -(P.pts k₀.succ - P.pts k₀.castSucc) := by
        ring
      have hden2 : (P.pts k₀.succ + h) - P.pts k₀.succ = h := by ring
      rw [hden1, hden2] at hsec
      have heq1 : (φ₀ (P.pts k₀.castSucc) - φ₀ (P.pts k₀.succ)) /
            (-(P.pts k₀.succ - P.pts k₀.castSucc)) =
          (φ₀ (P.pts k₀.succ) - φ₀ (P.pts k₀.castSucc)) / (P.pts k₀.succ - P.pts k₀.castSucc) := by
        field_simp [(sub_pos.mpr hsk₀).ne']; ring
      have heq2 : (φ₀ (P.pts k₀.succ + h) - φ₀ (P.pts k₀.succ)) / h =
          h⁻¹ * (φ₀ (P.pts k₀.succ + h) - φ₀ (P.pts k₀.succ)) := by
        field_simp [hh.2.ne]
      rwa [heq1, heq2] at hsec
    exact ge_of_tendsto htend_left hev_sec
  have hderiv_q_right : deriv (g ∘ L) (P.pts k₀.succ) ≤
      (g (r (P.pts k₁.succ)) - g (r (P.pts k₁.castSucc))) /
        (P.pts k₁.succ - P.pts k₁.castSucc) := by
    let φ₁ : ℝ → ℝ := fun t ↦ g (r (P.pts k₁.castSucc) + (t - P.pts k₁.castSucc) • u₁)
    have hφ₁_conv : ConvexOn ℝ Set.univ φ₁ :=
      convexOn_seg_affine hg (r (P.pts k₁.castSucc)) u₁ (P.pts k₁.castSucc)
    have hP₁ : ∀ t ∈ Set.Icc (P.pts k₁.castSucc) (P.pts k₁.succ), g (L t) = φ₁ t := fun t ht ↦ by
      dsimp [L, φ₁, u₁]
      rw [P.piecewiseLinear_eq_add_smul r k₁ ht]
    have hev_sec : ∀ᶠ h : ℝ in 𝓝[>] 0,
        h⁻¹ * (g (L (P.pts k₁.castSucc + h)) - g (L (P.pts k₁.castSucc))) ≤
          (g (r (P.pts k₁.succ)) - g (r (P.pts k₁.castSucc))) /
            (P.pts k₁.succ - P.pts k₁.castSucc) := by
      have hmem : Set.Ioo 0 (P.pts k₁.succ - P.pts k₁.castSucc) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (sub_pos.mpr hsk₁)
      refine Filter.eventually_of_mem hmem fun h hh ↦ ?_
      have haIcc : P.pts k₁.castSucc ∈ Set.Icc (P.pts k₁.castSucc) (P.pts k₁.succ) :=
        ⟨le_rfl, hsk₁.le⟩
      have hmIcc : P.pts k₁.castSucc + h ∈ Set.Icc (P.pts k₁.castSucc) (P.pts k₁.succ) :=
        ⟨by linarith [hh.1], by linarith [hh.2]⟩
      have hbIcc : P.pts k₁.succ ∈ Set.Icc (P.pts k₁.castSucc) (P.pts k₁.succ) :=
        ⟨hsk₁.le, le_rfl⟩
      rw [← P.piecewiseLinear_pts r k₁.castSucc, ← P.piecewiseLinear_pts r k₁.succ,
        show P.piecewiseLinear r = L from rfl, hP₁ (P.pts k₁.castSucc) haIcc,
        hP₁ (P.pts k₁.castSucc + h) hmIcc, hP₁ (P.pts k₁.succ) hbIcc]
      have hsec := hφ₁_conv.secant_mono (Set.mem_univ (P.pts k₁.castSucc))
        (Set.mem_univ (P.pts k₁.castSucc + h)) (Set.mem_univ (P.pts k₁.succ))
        (by linarith [hh.1]) (by linarith) (by linarith [hh.2])
      have hden1 : (P.pts k₁.castSucc + h) - P.pts k₁.castSucc = h := by ring
      rw [hden1] at hsec
      simpa [div_eq_inv_mul] using hsec
    simpa [hpt_eq] using le_of_tendsto htend_right hev_sec
  exact ⟨hq_left_deriv, hderiv_q_right, hleft_lo, hleft_hi, hright_lo, hright_hi⟩

private lemma deriv_convex_comp_piecewiseLinear_mem_Icc_of_cell
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) {a₀ b₀ : ℝ}
    (P : IntervalSubdivision a₀ b₀) (hstrict : StrictMono P.pts)
    {r : ℝ → E} {v : Fin (P.n + 1) → E}
    (hv : ∀ k : Fin (P.n + 1), ∀ y : E, g (r (P.pts k)) + inner ℝ (y - r (P.pts k)) (v k) ≤ g y)
    {t : ℝ} (ht : t ∈ Set.Ioo a₀ b₀) (hd : DifferentiableAt ℝ (g ∘ P.piecewiseLinear r) t) :
    let k := IntervalSubdivision.strictCell P t
    let u := (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
    inner ℝ u (v k.castSucc) ≤ deriv (g ∘ P.piecewiseLinear r) t ∧
      deriv (g ∘ P.piecewiseLinear r) t ≤ inner ℝ u (v k.succ) := by
  obtain ⟨hlt, hle⟩ := IntervalSubdivision.strictCell_spec P ht
  set k := IntervalSubdivision.strictCell P t
  let L := P.piecewiseLinear r
  let u := (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
  have hsk : P.pts k.castSucc < P.pts k.succ := hstrict Fin.castSucc_lt_succ
  have htend : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (L (t + h)) - g (L t))) (𝓝[<] 0)
      (𝓝 (deriv (g ∘ L) t)) := by
    simpa [smul_eq_mul] using hd.hasDerivAt.tendsto_slope_zero_left
  have hev : ∀ᶠ h : ℝ in 𝓝[<] 0,
      inner ℝ u (v k.castSucc) ≤ h⁻¹ * (g (L (t + h)) - g (L t)) ∧
        h⁻¹ * (g (L (t + h)) - g (L t)) ≤ inner ℝ u (v k.succ) := by
    have hmem : Set.Ioo (-(t - P.pts k.castSucc)) 0 ∈ 𝓝[<] (0 : ℝ) :=
      Ioo_mem_nhdsLT (by linarith)
    refine Filter.eventually_of_mem hmem fun h hh ↦ ?_
    have hslope := slope_convex_comp_piecewiseLinear_mem_Icc hg P hstrict (k := k)
      (hv k.castSucc) (hv k.succ) (a := t + h) (b := t)
      (by linarith [hh.1]) (by linarith [hh.2]) hle
    dsimp only at hslope
    have heq : h⁻¹ * (g (L (t + h)) - g (L t)) = (g (L t) - g (L (t + h))) / (t - (t + h)) := by
      have hh0 : h ≠ 0 := hh.2.ne
      field_simp [hh0]; ring
    rw [heq]
    exact hslope
  exact ⟨ge_of_tendsto htend (hev.mono fun _ h ↦ h.1),
    le_of_tendsto htend (hev.mono fun _ h ↦ h.2)⟩

private lemma deriv_convex_comp_piecewiseLinear_mono_cell
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) {a₀ b₀ : ℝ}
    (P : IntervalSubdivision a₀ b₀) {r : ℝ → E}
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo a₀ b₀) (ht₂ : t₂ ∈ Set.Ioo a₀ b₀) (ht12 : t₁ < t₂)
    (hcell : IntervalSubdivision.strictCell P t₁ = IntervalSubdivision.strictCell P t₂)
    (hd₁ : DifferentiableAt ℝ (g ∘ P.piecewiseLinear r) t₁)
    (hd₂ : DifferentiableAt ℝ (g ∘ P.piecewiseLinear r) t₂) :
    deriv (g ∘ P.piecewiseLinear r) t₁ ≤ deriv (g ∘ P.piecewiseLinear r) t₂ := by
  obtain ⟨hlt₁, hle₁⟩ := IntervalSubdivision.strictCell_spec P ht₁
  obtain ⟨hlt₂, hle₂⟩ := IntervalSubdivision.strictCell_spec P ht₂
  set k := IntervalSubdivision.strictCell P t₁
  have hlt₂' : P.pts k.castSucc < t₂ := hcell ▸ hlt₂
  have hle₂' : t₂ ≤ P.pts k.succ := hcell ▸ hle₂
  let L := P.piecewiseLinear r
  let u := (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
  let φ : ℝ → ℝ := fun t ↦ g (r (P.pts k.castSucc) + (t - P.pts k.castSucc) • u)
  have hφ_conv : ConvexOn ℝ Set.univ φ :=
    convexOn_seg_affine hg (r (P.pts k.castSucc)) u (P.pts k.castSucc)
  have hP_eq : ∀ t ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ), g (L t) = φ t := fun t ht ↦ by
    dsimp [L, φ, u]
    rw [P.piecewiseLinear_eq_add_smul r k ht]
  let δ : ℝ := (t₂ - t₁) / 3
  have hδ_eq : δ = (t₂ - t₁) / 3 := rfl
  have hδ : 0 < δ := by linarith [hδ_eq]
  have ht1_le : deriv (g ∘ L) t₁ ≤ (φ (t₁ + δ) - φ t₁) / δ := by
    have htend : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (L (t₁ + h)) - g (L t₁))) (𝓝[>] 0)
        (𝓝 (deriv (g ∘ L) t₁)) := by
      simpa [smul_eq_mul] using hd₁.hasDerivAt.tendsto_slope_zero_right
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0,
        h⁻¹ * (g (L (t₁ + h)) - g (L t₁)) ≤ (φ (t₁ + δ) - φ t₁) / δ := by
      refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun h hh ↦ ?_
      have h1Icc : t₁ ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ) := ⟨hlt₁.le, hle₁⟩
      have h2Icc : t₁ + h ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ) :=
        ⟨by linarith [hh.1], by linarith [hh.2, hle₂', hδ_eq]⟩
      rw [hP_eq (t₁ + h) h2Icc, hP_eq t₁ h1Icc]
      have hsec := hφ_conv.secant_mono (Set.mem_univ t₁) (Set.mem_univ (t₁ + h))
        (Set.mem_univ (t₁ + δ)) (by linarith [hh.1]) (by linarith) (by linarith [hh.2])
      have hden1 : t₁ + h - t₁ = h := by ring
      have hden2 : t₁ + δ - t₁ = δ := by ring
      rw [hden1, hden2] at hsec
      simpa [div_eq_inv_mul] using hsec
    exact le_of_tendsto htend hev
  have hmid_le : (φ (t₁ + δ) - φ t₁) / δ ≤ (φ t₂ - φ (t₂ - δ)) / δ := by
    have h1 := hφ_conv.secant_mono (Set.mem_univ t₁) (Set.mem_univ (t₁ + δ))
      (Set.mem_univ (t₂ - δ)) (by linarith) (by linarith [hδ_eq]) (by linarith [hδ_eq])
    have hden1 : t₁ + δ - t₁ = δ := by ring
    rw [hden1] at h1
    have h2 := hφ_conv.slope_mono_adjacent (y := t₂ - δ) (Set.mem_univ t₁) (Set.mem_univ t₂)
      (by linarith [hδ_eq]) (by linarith [hδ_eq])
    have hden2 : t₂ - (t₂ - δ) = δ := by ring
    rw [hden2] at h2
    exact h1.trans h2
  have hle_t2 : (φ t₂ - φ (t₂ - δ)) / δ ≤ deriv (g ∘ L) t₂ := by
    have htend : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (L (t₂ + h)) - g (L t₂))) (𝓝[<] 0)
        (𝓝 (deriv (g ∘ L) t₂)) := by
      simpa [smul_eq_mul] using hd₂.hasDerivAt.tendsto_slope_zero_left
    have hev : ∀ᶠ h : ℝ in 𝓝[<] 0,
        (φ t₂ - φ (t₂ - δ)) / δ ≤ h⁻¹ * (g (L (t₂ + h)) - g (L t₂)) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)) fun h hh ↦ ?_
      have h1Icc : t₂ + h ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ) :=
        ⟨by linarith [hh.1, hlt₁, hδ_eq], by linarith [hh.2, hle₂']⟩
      have h2Icc : t₂ ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ) := ⟨hlt₂'.le, hle₂'⟩
      rw [hP_eq (t₂ + h) h1Icc, hP_eq t₂ h2Icc]
      have hsec := hφ_conv.secant_mono (Set.mem_univ t₂) (Set.mem_univ (t₂ - δ))
        (Set.mem_univ (t₂ + h)) (by linarith) (by linarith [hh.2]) (by linarith [hh.1])
      have hden1 : (t₂ - δ) - t₂ = -δ := by ring
      have hden2 : (t₂ + h) - t₂ = h := by ring
      rw [hden1, hden2] at hsec
      have heq1 : (φ (t₂ - δ) - φ t₂) / (-δ) = (φ t₂ - φ (t₂ - δ)) / δ := by
        field_simp [hδ.ne']; ring
      have heq2 : (φ (t₂ + h) - φ t₂) / h = h⁻¹ * (φ (t₂ + h) - φ t₂) := by
        field_simp [hh.2.ne]
      rwa [heq1, heq2] at hsec
    exact ge_of_tendsto htend hev
  exact ht1_le.trans (hmid_le.trans hle_t2)

/-- **Cell-trapped sequence total variation bound**: for any sequence `y 0, …, y N` assigned to a
monotone cell sequence `k 0 ≤ … ≤ k N < m`, bounded in `[A (k j), B (k j)]` and nondecreasing
within each cell, its total variation is bounded by the sum of cell widths plus adjacent inter-cell
boundary jumps. -/
theorem sum_abs_sub_le_of_cell_bounds {m : ℕ} (_hm : 0 < m)
    {A B : ℕ → ℝ} (hAB : ∀ c < m, A c ≤ B c) (N : ℕ)
    {k : ℕ → ℕ} (hk_mono : MonotoneOn k (Set.Iic N)) (hk_lt : ∀ j ≤ N, k j < m)
    {y : ℕ → ℝ} (hy_mem : ∀ j ≤ N, A (k j) ≤ y j ∧ y j ≤ B (k j))
    (hy_cell : ∀ j < N, k j = k (j + 1) → y j ≤ y (j + 1)) :
    ∑ j ∈ Finset.range N, |y (j + 1) - y j| ≤
      (∑ c ∈ Finset.range m, (B c - A c)) + ∑ i ∈ Finset.range (m - 1), |A (i + 1) - B i| := by
  have hinv : ∀ r ≤ N,
      (∑ j ∈ Finset.range r, |y (j + 1) - y j|) + (B (k r) - y r) ≤
        (∑ c ∈ Finset.range (k r + 1), (B c - A c)) +
          ∑ i ∈ Finset.range (k r), |A (i + 1) - B i| := by
    intro r hr
    induction r with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      have h0 : B (k 0) - y 0 ≤ B (k 0) - A (k 0) := sub_le_sub_left (hy_mem 0 hr).1 _
      have hsum : B (k 0) - A (k 0) ≤ ∑ c ∈ Finset.range (k 0 + 1), (B c - A c) := by
        rw [Finset.sum_range_succ]
        have hnn : 0 ≤ ∑ c ∈ Finset.range (k 0), (B c - A c) :=
          Finset.sum_nonneg fun c hc ↦
            sub_nonneg.mpr (hAB c ((Finset.mem_range.mp hc).trans (hk_lt 0 hr)))
        linarith
      have habs : 0 ≤ ∑ i ∈ Finset.range (k 0), |A (i + 1) - B i| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    | succ r ihr =>
      have hr_le : r ≤ N := Nat.le_of_succ_le hr
      have hk_le : k r ≤ k (r + 1) := hk_mono hr_le hr (Nat.le_succ r)
      rcases eq_or_lt_of_le hk_le with hkeq | hklt
      · have hy_le : y r ≤ y (r + 1) := hy_cell r hr hkeq
        rw [Finset.sum_range_succ, abs_of_nonneg (sub_nonneg.mpr hy_le)]
        have heq : (∑ j ∈ Finset.range r, |y (j + 1) - y j|) + (y (r + 1) - y r) +
            (B (k (r + 1)) - y (r + 1)) =
            (∑ j ∈ Finset.range r, |y (j + 1) - y j|) + (B (k r) - y r) := by
          rw [hkeq]
          ring
        rw [heq, ← hkeq]
        exact ihr hr_le
      · set c := k r
        set c' := k (r + 1)
        have hc'm : c' < m := hk_lt (r + 1) hr
        have hstep_abs : |y (r + 1) - y r| ≤
            (y (r + 1) - A c') + (B c - y r) + |A c' - B c| := by
          have hid : y (r + 1) - y r = (y (r + 1) - A c') + (B c - y r) + (A c' - B c) := by ring
          rw [hid]
          have h1 : 0 ≤ y (r + 1) - A c' := sub_nonneg.mpr (hy_mem (r + 1) hr).1
          have h2 : 0 ≤ B c - y r := sub_nonneg.mpr (hy_mem r hr_le).2
          calc |(y (r + 1) - A c') + (B c - y r) + (A c' - B c)|
              ≤ |(y (r + 1) - A c') + (B c - y r)| + |A c' - B c| := abs_add_le _ _
            _ = (y (r + 1) - A c') + (B c - y r) + |A c' - B c| := by
                rw [abs_of_nonneg (add_nonneg h1 h2)]
        have hbridge : A c' - B c =
            (∑ i ∈ Finset.Ico c c', (A (i + 1) - B i)) +
              ∑ i ∈ Finset.Ico (c + 1) c', (B i - A i) := by
          have h1 : ∑ i ∈ Finset.Ico c c', (A (i + 1) - B i) =
              (∑ i ∈ Finset.Ico c c', A (i + 1)) - ∑ i ∈ Finset.Ico c c', B i :=
            Finset.sum_sub_distrib (f := fun i ↦ A (i + 1)) (g := B)
          have h2 : ∑ i ∈ Finset.Ico (c + 1) c', (B i - A i) =
              (∑ i ∈ Finset.Ico (c + 1) c', B i) - ∑ i ∈ Finset.Ico (c + 1) c', A i :=
            Finset.sum_sub_distrib (f := B) (g := A)
          have hA : ∑ i ∈ Finset.Ico c c', A (i + 1) =
              (∑ i ∈ Finset.Ico (c + 1) c', A i) + A c' := by
            have hinj : ∑ i ∈ Finset.Ico c c', A (i + 1) =
                ∑ j ∈ Finset.Ico (c + 1) (c' + 1), A j := by
              refine Finset.sum_bij (fun i _ ↦ i + 1)
                (fun i hi ↦ Finset.mem_Ico.mpr
                  ⟨by have := (Finset.mem_Ico.mp hi).1; omega,
                   by have := (Finset.mem_Ico.mp hi).2; omega⟩)
                (fun _ _ _ _ h ↦ by omega)
                (fun j hj ↦ ⟨j - 1, Finset.mem_Ico.mpr
                  ⟨by have := (Finset.mem_Ico.mp hj).1; omega,
                   by have := (Finset.mem_Ico.mp hj).2; omega⟩,
                  by have := (Finset.mem_Ico.mp hj).1; omega⟩)
                (fun _ _ ↦ rfl)
            rw [hinj, Finset.sum_Ico_succ_top (Nat.succ_le_of_lt hklt)]
          have hB : ∑ i ∈ Finset.Ico c c', B i = B c + ∑ i ∈ Finset.Ico (c + 1) c', B i := by
            rw [← Finset.sum_eq_sum_Ico_succ_bot hklt]
          rw [h1, h2, hA, hB]
          ring
        have hbridge_abs : |A c' - B c| ≤
            (∑ i ∈ Finset.Ico c c', |A (i + 1) - B i|) +
              ∑ i ∈ Finset.Ico (c + 1) c', (B i - A i) := by
          rw [hbridge]
          have hnn : 0 ≤ ∑ i ∈ Finset.Ico (c + 1) c', (B i - A i) :=
            Finset.sum_nonneg fun i hi ↦
              sub_nonneg.mpr (hAB i ((Finset.mem_Ico.mp hi).2.trans hc'm))
          calc |(∑ i ∈ Finset.Ico c c', (A (i + 1) - B i)) +
                  ∑ i ∈ Finset.Ico (c + 1) c', (B i - A i)|
              ≤ |∑ i ∈ Finset.Ico c c', (A (i + 1) - B i)| +
                  |∑ i ∈ Finset.Ico (c + 1) c', (B i - A i)| := abs_add_le _ _
            _ ≤ (∑ i ∈ Finset.Ico c c', |A (i + 1) - B i|) +
                  ∑ i ∈ Finset.Ico (c + 1) c', (B i - A i) := by
                rw [abs_of_nonneg hnn]
                exact add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _
        have hsplit_B : (∑ i ∈ Finset.range (c + 1), (B i - A i)) +
            ((∑ i ∈ Finset.Ico (c + 1) c', (B i - A i)) + (B c' - A c')) =
            ∑ i ∈ Finset.range (c' + 1), (B i - A i) := by
          rw [← Finset.sum_Ico_succ_top (Nat.succ_le_of_lt hklt),
            Finset.range_eq_Ico, Finset.range_eq_Ico,
            Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)]
        have hsplit_A : (∑ i ∈ Finset.range c, |A (i + 1) - B i|) +
            ∑ i ∈ Finset.Ico c c', |A (i + 1) - B i| =
            ∑ i ∈ Finset.range c', |A (i + 1) - B i| := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
            Finset.sum_Ico_consecutive _ (Nat.zero_le _) hklt.le]
        rw [Finset.sum_range_succ]
        linarith [ihr hr_le]
  have hN := hinv N le_rfl
  have hBy : 0 ≤ B (k N) - y N := sub_nonneg.mpr (hy_mem N le_rfl).2
  have hkN_lt : k N < m := hk_lt N le_rfl
  have hsub1 : ∑ c ∈ Finset.range (k N + 1), (B c - A c) ≤
      ∑ c ∈ Finset.range m, (B c - A c) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hkN_lt))
      fun c hc _ ↦ sub_nonneg.mpr (hAB c (Finset.mem_range.mp hc))
  have hsub2 : ∑ i ∈ Finset.range (k N), |A (i + 1) - B i| ≤
      ∑ i ∈ Finset.range (m - 1), |A (i + 1) - B i| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_pred_of_lt hkN_lt))
      fun _ _ _ ↦ abs_nonneg _
  linarith

private lemma abel_sum_inner_sub_le {n : ℕ} (u v : ℕ → E) (hv_closed : v (n + 1) = v 0)
    {M : ℝ} (hv_norm : ∀ k ≤ n + 1, ‖v k‖ ≤ M) :
    ∑ k ∈ Finset.range (n + 1), (inner ℝ (u k) (v (k + 1)) - inner ℝ (u k) (v k)) ≤
      2 * M * ∑ k ∈ Finset.range n, ‖u (k + 1) - u k‖ := by
  have htele : ∑ k ∈ Finset.range (n + 1),
      (inner ℝ (u (k + 1)) (v (k + 1)) - inner ℝ (u k) (v k)) =
      inner ℝ (u (n + 1)) (v 0) - inner ℝ (u 0) (v 0) := by
    rw [Finset.sum_range_sub (fun k ↦ inner ℝ (u k) (v k)) (n + 1), hv_closed]
  have hsplit : ∑ k ∈ Finset.range (n + 1),
      (inner ℝ (u (k + 1)) (v (k + 1)) - inner ℝ (u k) (v k)) =
      (∑ k ∈ Finset.range (n + 1), inner ℝ (u (k + 1) - u k) (v (k + 1))) +
        ∑ k ∈ Finset.range (n + 1), (inner ℝ (u k) (v (k + 1)) - inner ℝ (u k) (v k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sub_left]
    ring
  have hlast : ∑ k ∈ Finset.range (n + 1), inner ℝ (u (k + 1) - u k) (v (k + 1)) =
      (∑ k ∈ Finset.range n, inner ℝ (u (k + 1) - u k) (v (k + 1))) +
        inner ℝ (u (n + 1) - u n) (v 0) := by
    rw [Finset.sum_range_succ, hv_closed]
  have hid : ∑ k ∈ Finset.range (n + 1),
      (inner ℝ (u k) (v (k + 1)) - inner ℝ (u k) (v k)) =
      inner ℝ (u n - u 0) (v 0) -
        ∑ k ∈ Finset.range n, inner ℝ (u (k + 1) - u k) (v (k + 1)) := by
    have hdiff_v0 : inner ℝ (u (n + 1)) (v 0) - inner ℝ (u 0) (v 0) -
        inner ℝ (u (n + 1) - u n) (v 0) = inner ℝ (u n - u 0) (v 0) := by
      simp only [inner_sub_left]
      ring
    linarith [htele, hsplit, hlast]
  have hsum_u : u n - u 0 = ∑ k ∈ Finset.range n, (u (k + 1) - u k) :=
    (Finset.sum_range_sub u n).symm
  have hnorm1 : inner ℝ (u n - u 0) (v 0) ≤ M * ∑ k ∈ Finset.range n, ‖u (k + 1) - u k‖ := by
    calc inner ℝ (u n - u 0) (v 0)
        ≤ ‖u n - u 0‖ * ‖v 0‖ := real_inner_le_norm _ _
      _ ≤ (∑ k ∈ Finset.range n, ‖u (k + 1) - u k‖) * M := by
          refine mul_le_mul ?_ (hv_norm 0 (Nat.zero_le _)) (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          rw [hsum_u]
          exact norm_sum_le _ _
      _ = M * ∑ k ∈ Finset.range n, ‖u (k + 1) - u k‖ := mul_comm _ _
  have hnorm2 : - ∑ k ∈ Finset.range n, inner ℝ (u (k + 1) - u k) (v (k + 1)) ≤
      M * ∑ k ∈ Finset.range n, ‖u (k + 1) - u k‖ := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.le_of_lt (Finset.mem_range.mp hk))
    calc - inner ℝ (u (k + 1) - u k) (v (k + 1))
        = inner ℝ (-(u (k + 1) - u k)) (v (k + 1)) := (inner_neg_left _ _).symm
      _ ≤ ‖-(u (k + 1) - u k)‖ * ‖v (k + 1)‖ := real_inner_le_norm _ _
      _ = ‖u (k + 1) - u k‖ * ‖v (k + 1)‖ := by rw [norm_neg]
      _ ≤ ‖u (k + 1) - u k‖ * M :=
          mul_le_mul_of_nonneg_left (hv_norm (k + 1) hk_le) (norm_nonneg _)
      _ = M * ‖u (k + 1) - u k‖ := mul_comm _ _
  linarith

/-- **Polygonal subgradient variation bound**: for a convex function `g` with subgradients uniformly
bounded by `M` on `convexHull ℝ D` and closed polygonal vertices along `P : IntervalSubdivision
a₀ b₀`, there exists a node subgradient family `v : Fin (P.n + 1) → E` satisfying
`v (Fin.last P.n) = v 0` whose cell-wise directional variation plus interior node jumps is bounded
by `3 * M` times the discrete velocity variation of the polygon. -/
theorem cell_variation_bound_of_subgradients
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) {a₀ b₀ : ℝ}
    (P : IntervalSubdivision a₀ b₀) (hstrict : StrictMono P.pts)
    {r : ℝ → E} {D : Set E} {M : ℝ}
    (hsub : ∀ x ∈ convexHull ℝ D, ∃ p : E, ‖p‖ ≤ M ∧ ∀ y : E, g x + inner ℝ (y - x) p ≤ g y)
    (hclosed : r (P.pts 0) = r (P.pts (Fin.last P.n)))
    (hr_mem : ∀ k : Fin (P.n + 1), r (P.pts k) ∈ convexHull ℝ D) :
    let u : Fin P.n → E := fun k ↦
      (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
    ∃ v : Fin (P.n + 1) → E,
      v (Fin.last P.n) = v 0 ∧
      (∀ k : Fin (P.n + 1), ∀ y : E, g (r (P.pts k)) + inner ℝ (y - r (P.pts k)) (v k) ≤ g y) ∧
      (∀ k : Fin P.n, inner ℝ (u k) (v k.castSucc) ≤ inner ℝ (u k) (v k.succ)) ∧
      (∑ k : Fin P.n, (inner ℝ (u k) (v k.succ) - inner ℝ (u k) (v k.castSucc))) +
        ∑ i : Fin (P.n - 1),
          |inner ℝ (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) (v ⟨i.1 + 1, by omega⟩) -
            inner ℝ (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩)
              (v ⟨i.1 + 1, by omega⟩)| ≤
        3 * M * ∑ i : Fin (P.n - 1),
          ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
            u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖ := by
  classical
  intro u
  choose p hp_norm hp_sub using fun k : Fin P.n ↦ hsub (r (P.pts k.castSucc)) (hr_mem k.castSucc)
  let v : Fin (P.n + 1) → E := fun k ↦ if h : k.1 < P.n then p ⟨k.1, h⟩ else p ⟨0, P.hn⟩
  have hv_closed : v (Fin.last P.n) = v 0 := by
    simp [v, P.hn]
  have hv_norm : ∀ k : Fin (P.n + 1), ‖v k‖ ≤ M := fun k ↦ by
    dsimp [v]
    split_ifs with hk
    · exact hp_norm ⟨k.1, hk⟩
    · exact hp_norm ⟨0, P.hn⟩
  have hv_sub : ∀ k : Fin (P.n + 1), ∀ y : E,
      g (r (P.pts k)) + inner ℝ (y - r (P.pts k)) (v k) ≤ g y := by
    intro k y
    rcases lt_or_ge k.1 P.n with hkn | hkn
    · have hk_eq : (⟨k.1, hkn⟩ : Fin P.n).castSucc = k := Fin.ext rfl
      simp only [v, hkn, ↓reduceDIte]
      simpa only [hk_eq] using hp_sub ⟨k.1, hkn⟩ y
    · have hk_last : k = Fin.last P.n := Fin.ext (by simp; omega)
      subst hk_last
      have h0 : ¬ (Fin.last P.n).1 < P.n := by simp
      simp only [v, h0, ↓reduceDIte, ← hclosed]
      simpa using hp_sub ⟨0, P.hn⟩ y
  have hAB : ∀ k : Fin P.n, inner ℝ (u k) (v k.castSucc) ≤ inner ℝ (u k) (v k.succ) := by
    intro k
    have hsk : P.pts k.castSucc < P.pts k.succ := hstrict Fin.castSucc_lt_succ
    have hslope := slope_convex_comp_piecewiseLinear_mem_Icc hg P hstrict (k := k)
      (hv_sub k.castSucc) (hv_sub k.succ) le_rfl hsk le_rfl
    exact hslope.1.trans hslope.2
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero P.hn.ne'
  let uN : ℕ → E := fun k ↦ if h : k < P.n then u ⟨k, h⟩ else 0
  let vN : ℕ → E := fun k ↦ if h : k ≤ P.n then v ⟨k, by omega⟩ else v 0
  have hvN_closed : vN (m + 1) = vN 0 := by
    have hle : m + 1 ≤ P.n := hm.symm.le
    have hlast : (⟨m + 1, Nat.lt_succ_of_le hle⟩ : Fin (P.n + 1)) = Fin.last P.n :=
      Fin.ext (by simp [hm])
    simp only [vN, hle, ↓reduceDIte, hlast, hv_closed, Nat.zero_le]
    rfl
  have hvN_norm : ∀ k ≤ m + 1, ‖vN k‖ ≤ M := fun k hk ↦ by
    have hk' : k ≤ P.n := hm ▸ hk
    simp only [vN, hk', ↓reduceDIte]
    exact hv_norm _
  have hsum1 :
      ∑ k : Fin P.n, (inner ℝ (u k) (v k.succ) - inner ℝ (u k) (v k.castSucc)) ≤
        2 * M * ∑ i : Fin (P.n - 1),
          ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
            u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖ := by
    have hlhs : (∑ k : Fin P.n, (inner ℝ (u k) (v k.succ) - inner ℝ (u k) (v k.castSucc))) =
        ∑ k ∈ Finset.range (m + 1), (inner ℝ (uN k) (vN (k + 1)) - inner ℝ (uN k) (vN k)) := by
      calc (∑ k : Fin P.n, (inner ℝ (u k) (v k.succ) - inner ℝ (u k) (v k.castSucc)))
          = ∑ k : Fin P.n, (inner ℝ (uN k.1) (vN (k.1 + 1)) - inner ℝ (uN k.1) (vN k.1)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hkP : k.1 < P.n := k.2
            have hk1 : k.1 + 1 ≤ P.n := Nat.succ_le_of_lt hkP
            simp only [uN, vN, hkP, hkP.le, hk1, ↓reduceDIte]
            rfl
        _ = ∑ k ∈ Finset.range (m + 1),
              (inner ℝ (uN k) (vN (k + 1)) - inner ℝ (uN k) (vN k)) := by
            rw [show m + 1 = P.n from hm.symm]
            exact Fin.sum_univ_eq_sum_range
              (fun k ↦ inner ℝ (uN k) (vN (k + 1)) - inner ℝ (uN k) (vN k)) P.n
    have hrhs : (∑ i : Fin (P.n - 1),
          ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
            u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖) =
        ∑ k ∈ Finset.range m, ‖uN (k + 1) - uN k‖ := by
      have hpred : P.n - 1 = m := by omega
      calc (∑ i : Fin (P.n - 1),
            ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
              u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖)
          = ∑ i : Fin (P.n - 1), ‖uN (i.1 + 1) - uN i.1‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hk0 : i.1 < P.n := Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)
            have hk1 : i.1 + 1 < P.n := Nat.add_lt_of_lt_sub i.2
            simp only [uN, hk0, hk1, ↓reduceDIte]
        _ = ∑ k ∈ Finset.range m, ‖uN (k + 1) - uN k‖ := by
            rw [← hpred]
            exact Fin.sum_univ_eq_sum_range (fun k ↦ ‖uN (k + 1) - uN k‖) (P.n - 1)
    rw [hlhs, hrhs]
    exact abel_sum_inner_sub_le uN vN hvN_closed hvN_norm
  have hsum2 :
      ∑ i : Fin (P.n - 1),
          |inner ℝ (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) (v ⟨i.1 + 1, by omega⟩) -
            inner ℝ (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩)
              (v ⟨i.1 + 1, by omega⟩)| ≤
        M * ∑ i : Fin (P.n - 1),
          ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
            u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc |inner ℝ (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) (v ⟨i.1 + 1, by omega⟩) -
            inner ℝ (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩)
              (v ⟨i.1 + 1, by omega⟩)|
        = |inner ℝ (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
            u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩) (v ⟨i.1 + 1, by omega⟩)| := by
          rw [inner_sub_left]
      _ ≤ ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
            u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖ *
            ‖v ⟨i.1 + 1, by omega⟩‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
            u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖ * M :=
          mul_le_mul_of_nonneg_left (hv_norm _) (norm_nonneg _)
      _ = M * ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
            u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖ := mul_comm _ _
  refine ⟨v, hv_closed, hv_sub, hAB, ?_⟩
  linarith

/-- **Closed polygonal derivative variation bound**: for a closed piecewise-linear curve
`L = P.piecewiseLinear r` over a strict subdivision `P : IntervalSubdivision 0 T` whose vertices lie
in `convexHull ℝ D` and whose convex objective `g` has subgradients bounded by `M` on
`convexHull ℝ D`,
`Analysis.eDerivVariationOn (g ∘ L) 0 T ≤ ENNReal.ofReal (4 * M) *
Analysis.eDerivVariationOn L 0 T`. -/
theorem eDerivVariationOn_comp_piecewiseLinear_le
    {D : Set E} {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {M : ℝ} (hsub : ∀ x ∈ convexHull ℝ D, ∃ p : E,
      ‖p‖ ≤ M ∧ ∀ y : E, g x + inner ℝ (y - x) p ≤ g y)
    {T : ℝ} (P : IntervalSubdivision 0 T) (hstrict : StrictMono P.pts)
    {r : ℝ → E} (hclosed : r (P.pts 0) = r (P.pts (Fin.last P.n)))
    (hr_mem : ∀ k : Fin (P.n + 1), r (P.pts k) ∈ convexHull ℝ D) :
    Analysis.eDerivVariationOn (g ∘ P.piecewiseLinear r) 0 T ≤
      ENNReal.ofReal (4 * M) * Analysis.eDerivVariationOn (P.piecewiseLinear r) 0 T := by
  let L := P.piecewiseLinear r
  let u : Fin P.n → E := fun k ↦
    (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
  obtain ⟨p₀, hp₀, _⟩ := hsub (r (P.pts 0)) (hr_mem 0)
  have hM : 0 ≤ M := (norm_nonneg p₀).trans hp₀
  obtain ⟨v, _, hv_sub, hAB, hcell_sum⟩ :=
    cell_variation_bound_of_subgradients hg P hstrict hsub hclosed hr_mem
  let V_P : ℝ := ∑ i : Fin (P.n - 1),
    ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
      u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖
  have hVP_nonneg : 0 ≤ V_P := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let A : ℕ → ℝ := fun c ↦ if h : c < P.n then inner ℝ (u ⟨c, h⟩) (v ⟨c, by omega⟩) else 0
  let B : ℕ → ℝ := fun c ↦ if h : c < P.n then inner ℝ (u ⟨c, h⟩) (v ⟨c + 1, by omega⟩) else 0
  have hAB_nat : ∀ c < P.n, A c ≤ B c := fun c hc ↦ by
    simp only [A, B, hc, ↓reduceDIte]
    exact hAB ⟨c, hc⟩
  have hcell_sum_nat :
      (∑ c ∈ Finset.range P.n, (B c - A c)) +
          ∑ i ∈ Finset.range (P.n - 1), |A (i + 1) - B i| ≤ 3 * M * V_P := by
    have hs1 : ∑ c ∈ Finset.range P.n, (B c - A c) =
        ∑ k : Fin P.n, (inner ℝ (u k) (v k.succ) - inner ℝ (u k) (v k.castSucc)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [A, B, k.2]
      rfl
    have hs2 : ∑ i ∈ Finset.range (P.n - 1), |A (i + 1) - B i| =
        ∑ i : Fin (P.n - 1),
          |inner ℝ (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) (v ⟨i.1 + 1, by omega⟩) -
            inner ℝ (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩)
              (v ⟨i.1 + 1, by omega⟩)| := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi0 : i.1 < P.n := Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)
      have hi1 : i.1 + 1 < P.n := Nat.add_lt_of_lt_sub i.2
      simp [A, B, hi0, hi1]
    rw [hs1, hs2]
    exact hcell_sum
  have hvar_le_real : ∀ (n : ℕ) (t : ℕ → ℝ), StrictMonoOn t (Set.Iic n) →
      (∀ j ≤ n, t j ∈ {τ ∈ Set.Ioo 0 T | DifferentiableAt ℝ (g ∘ L) τ}) →
      ∑ j ∈ Finset.range n, ‖deriv (g ∘ L) (t (j + 1)) - deriv (g ∘ L) (t j)‖ ≤ 4 * M * V_P := by
    intro n t ht_strict ht_mem
    let k : ℕ → ℕ := fun j ↦ (IntervalSubdivision.strictCell P (t j)).1
    let y : ℕ → ℝ := fun j ↦ deriv (g ∘ L) (t j)
    have hk_mono : MonotoneOn k (Set.Iic n) := fun i hi j hj hij ↦
      Fin.val_le_of_le (IntervalSubdivision.monotoneOn_strictCell P
        (ht_mem i hi).1 (ht_mem j hj).1 (ht_strict.monotoneOn hi hj hij))
    have hk_lt : ∀ j ≤ n, k j < P.n := fun j _ ↦ (IntervalSubdivision.strictCell P (t j)).2
    have hy_mem : ∀ j ≤ n, A (k j) ≤ y j ∧ y j ≤ B (k j) := fun j hj ↦ by
      have h := deriv_convex_comp_piecewiseLinear_mem_Icc_of_cell hg P hstrict hv_sub
        (ht_mem j hj).1 (ht_mem j hj).2
      have hk := (IntervalSubdivision.strictCell P (t j)).2
      dsimp only [A, B, k, y, L]
      simp only [hk, ↓reduceDIte]
      exact h
    have hy_cell : ∀ j < n, k j = k (j + 1) → y j ≤ y (j + 1) := fun j hj hkj ↦ by
      have hce : IntervalSubdivision.strictCell P (t j) =
          IntervalSubdivision.strictCell P (t (j + 1)) := Fin.ext hkj
      exact deriv_convex_comp_piecewiseLinear_mono_cell hg P
        (ht_mem j (Nat.le_of_lt hj)).1 (ht_mem (j + 1) (Nat.succ_le_of_lt hj)).1
        (ht_strict (Nat.le_of_lt hj) (Nat.succ_le_of_lt hj) (Nat.lt_succ_self j)) hce
        (ht_mem j (Nat.le_of_lt hj)).2 (ht_mem (j + 1) (Nat.succ_le_of_lt hj)).2
    have hsum := sum_abs_sub_le_of_cell_bounds P.hn hAB_nat n hk_mono hk_lt hy_mem hy_cell
    have h4 : 3 * M * V_P ≤ 4 * M * V_P := by nlinarith [mul_nonneg hM hVP_nonneg]
    simpa [Real.norm_eq_abs] using hsum.trans (hcell_sum_nat.trans h4)
  have hVP_enn : ENNReal.ofReal V_P ≤ Analysis.eDerivVariationOn L 0 T := by
    have heq : ENNReal.ofReal V_P =
        ∑ i : Fin (P.n - 1),
          edist (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)
            (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edist_dist, dist_eq_norm]
    exact heq ▸ P.sum_edist_velocity_le_eDerivVariationOn hstrict r
  rw [Analysis.eDerivVariationOn_def, eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, t, ht_strict, ht_mem⟩ ↦ ?_
  calc ∑ j ∈ Finset.range n, edist (deriv (g ∘ L) (t (j + 1))) (deriv (g ∘ L) (t j))
      = ENNReal.ofReal (∑ j ∈ Finset.range n,
          ‖deriv (g ∘ L) (t (j + 1)) - deriv (g ∘ L) (t j)‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal (4 * M * V_P) :=
        ENNReal.ofReal_le_ofReal (hvar_le_real n t ht_strict ht_mem)
    _ = ENNReal.ofReal (4 * M) * ENNReal.ofReal V_P := ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (4 * M) * Analysis.eDerivVariationOn L 0 T := by gcongr

end ConvexCompPiecewiseLinear

end Convex
