/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.MacroWeakHarnack

import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Kilpeläinen–Malý Test Functions and Boccardo–Gallouët Base Estimate

This module establishes the algebraic, test-function, and base-integrability ingredients for the
pointwise upper Wolff potential estimate for clean nonnegative renormalized `p`-Laplace solutions
(`1 < p ≤ N`):
1. Exponents `kmDelta`, `kmExpS`, `kmGamma`, `kmExpQ` satisfying `p - 1 < s ≤ p`, `s < q`, and
   `s < sobolevGain N p * (p - 1)`.
2. Smooth global `C¹` test functions `kmPsi` and `kmG` vanishing at `0` for `l ≥ 0`, together
   with the four exact pointwise inequalities linking `kmPsi`, `kmPsiDeriv`, `kmG`, and `kmGDeriv`.
3. Boccardo–Gallouët `L^s` base estimate (`TauCeti.PDE.exists_boccardoGallouet_const`) on any ball
   containing `Ω` via `hsol.energy`, `sobolev_ball_of_subset`, Markov's inequality, and the
   layer-cake formula.

## Main declarations

* `TauCeti.PDE.kmDelta`, `TauCeti.PDE.kmExpS`, `TauCeti.PDE.kmGamma`, `TauCeti.PDE.kmExpQ`:
  Kilpeläinen–Malý iteration exponents and their strict ordering inequalities.
* `TauCeti.PDE.kmPsi`, `TauCeti.PDE.kmPsiDeriv`, `TauCeti.PDE.kmG`, `TauCeti.PDE.kmGDeriv`:
  globally `C¹` Caccioppoli and Sobolev test functions with bounded derivatives.
* `TauCeti.PDE.kmGDeriv_rpow_le_kmPsiDeriv`, `TauCeti.PDE.kmPsi_rpow_le_kmPsiDeriv`,
  `TauCeti.PDE.kmG_rpow_le_max_rpow`, `TauCeti.PDE.max_sub_add_rpow_le_kmG`:
  the four pointwise inequalities connecting `kmPsi`, `kmG`, and their derivatives.
* `TauCeti.PDE.exists_boccardoGallouet_const`: scale-invariant Boccardo–Gallouët `L^s` base bound
  on any ball `B(x₀, r₀) ⊇ Ω`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE

/-! ### 1. Kilpeläinen–Malý Exponents -/

section KilpelainenMalyExponents

/-- Auxiliary Kilpeläinen–Malý exponent `δ = min(β_*, 1 / (p - 1))`. -/
@[expose] def kmDelta (N : ℕ) (p : ℝ) : ℝ :=
  min (wolffBeta N p) (1 / (p - 1))

/-- Definitional unfolding of `kmDelta`. -/
theorem kmDelta_def (N : ℕ) (p : ℝ) :
    kmDelta N p = min (wolffBeta N p) (1 / (p - 1)) := rfl

/-- Iterated `L^s` exponent `s = (δ + 1)(p - 1) ∈ (p - 1, p]`. -/
@[expose] def kmExpS (N : ℕ) (p : ℝ) : ℝ :=
  (kmDelta N p + 1) * (p - 1)

/-- Definitional unfolding of `kmExpS`. -/
theorem kmExpS_def (N : ℕ) (p : ℝ) :
    kmExpS N p = (kmDelta N p + 1) * (p - 1) := rfl

/-- Sobolev test exponent `γ = (p - 1 - δ) / p ∈ (0, 1)`. -/
@[expose] def kmGamma (N : ℕ) (p : ℝ) : ℝ :=
  (p - 1 - kmDelta N p) / p

/-- Definitional unfolding of `kmGamma`. -/
theorem kmGamma_def (N : ℕ) (p : ℝ) :
    kmGamma N p = (p - 1 - kmDelta N p) / p := rfl

/-- Gained integrability exponent `q = κ (p - 1 - δ) = κ γ p > s`. -/
@[expose] def kmExpQ (N : ℕ) (p : ℝ) : ℝ :=
  sobolevGain N p * (p - 1 - kmDelta N p)

/-- Positivity of `kmDelta N p` for `N ≥ 1` and `1 < p ≤ N`. -/
theorem kmDelta_pos {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    0 < kmDelta N p := by
  unfold kmDelta
  exact lt_min (wolffBeta_pos hp1 hpN) (one_div_pos.mpr (sub_pos.mpr hp1))

/-- Upper bound `kmDelta N p ≤ wolffBeta N p`. -/
theorem kmDelta_le_wolffBeta (N : ℕ) (p : ℝ) : kmDelta N p ≤ wolffBeta N p :=
  min_le_left _ _

/-- Strict bound `kmDelta N p < p - 1` for `N ≥ 1` and `1 < p ≤ N`. -/
theorem kmDelta_lt_sub_one {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    kmDelta N p < p - 1 :=
  (kmDelta_le_wolffBeta N p).trans_lt (wolffBeta_lt_sub_one hp1 hpN)

/-- Positivity of the residual exponent `p - 1 - kmDelta N p` for `N ≥ 1` and `1 < p ≤ N`. -/
theorem sub_one_sub_kmDelta_pos {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    0 < p - 1 - kmDelta N p :=
  sub_pos.mpr (kmDelta_lt_sub_one hp1 hpN)

/-- Upper bound `kmDelta N p * (p - 1) ≤ 1` for `1 < p`. -/
theorem kmDelta_mul_sub_one_le_one {N : ℕ} {p : ℝ} (hp1 : 1 < p) :
    kmDelta N p * (p - 1) ≤ 1 := by
  have hp : 0 < p - 1 := sub_pos.mpr hp1
  calc kmDelta N p * (p - 1) ≤ (1 / (p - 1)) * (p - 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
    _ = 1 := one_div_mul_cancel hp.ne'

/-- Strict lower bound `p - 1 < kmExpS N p` for `N ≥ 1` and `1 < p ≤ N`. -/
theorem sub_one_lt_kmExpS {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    p - 1 < kmExpS N p := by
  have hδ : 0 < kmDelta N p := kmDelta_pos hp1 hpN
  have hp : 0 < p - 1 := sub_pos.mpr hp1
  unfold kmExpS; nlinarith

/-- Positivity of `kmExpS N p` for `N ≥ 1` and `1 < p ≤ N`. -/
theorem kmExpS_pos {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    0 < kmExpS N p :=
  (sub_pos.mpr hp1).trans (sub_one_lt_kmExpS hp1 hpN)

/-- Upper bound `kmExpS N p ≤ p` for `1 < p`. -/
theorem kmExpS_le_self {N : ℕ} {p : ℝ} (hp1 : 1 < p) : kmExpS N p ≤ p := by
  unfold kmExpS
  have h := kmDelta_mul_sub_one_le_one (N := N) hp1
  linarith

/-- Positivity of `kmGamma N p` for `N ≥ 1` and `1 < p ≤ N`. -/
theorem kmGamma_pos {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    0 < kmGamma N p := by
  unfold kmGamma
  exact div_pos (sub_one_sub_kmDelta_pos hp1 hpN) (zero_lt_one.trans hp1)

/-- Strict upper bound `kmGamma N p < 1` for `N ≥ 1` and `1 < p ≤ N`. -/
theorem kmGamma_lt_one {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    kmGamma N p < 1 := by
  unfold kmGamma
  rw [div_lt_one (zero_lt_one.trans hp1)]
  linarith [kmDelta_pos hp1 hpN]

/-- Identity `kmGamma N p * p = p - 1 - kmDelta N p` for `1 < p`. -/
theorem kmGamma_mul_eq (N : ℕ) {p : ℝ} (hp1 : 1 < p) :
    kmGamma N p * p = p - 1 - kmDelta N p := by
  unfold kmGamma
  exact div_mul_cancel₀ _ (zero_lt_one.trans hp1).ne'

/-- Definitional unfolding of `kmExpQ`. -/
theorem kmExpQ_def (N : ℕ) (p : ℝ) :
    kmExpQ N p = sobolevGain N p * (p - 1 - kmDelta N p) := rfl

/-- Positivity of `kmExpQ N p` for `N ≥ 1` and `1 < p ≤ N`. -/
theorem kmExpQ_pos {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    0 < kmExpQ N p := by
  unfold kmExpQ
  exact mul_pos (zero_lt_one.trans (one_lt_sobolevGain hp1 hpN))
    (sub_one_sub_kmDelta_pos hp1 hpN)

/-- Strict integrability gain `kmExpS N p < kmExpQ N p` for `N ≥ 1` and `1 < p ≤ N`. -/
theorem kmExpS_lt_kmExpQ {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    kmExpS N p < kmExpQ N p := by
  have hp : 0 < p - 1 := sub_pos.mpr hp1
  have hκ : 0 < sobolevGain N p := zero_lt_one.trans (one_lt_sobolevGain hp1 hpN)
  have hδ : kmDelta N p ≤ wolffBeta N p := kmDelta_le_wolffBeta N p
  calc kmExpS N p = (kmDelta N p + 1) * (p - 1) := rfl
    _ ≤ (wolffBeta N p + 1) * (p - 1) := mul_le_mul_of_nonneg_right (by linarith) hp.le
    _ < wolffExp N p := mul_sub_one_lt_wolffExp hp1 hpN
    _ = sobolevGain N p * (p - 1 - wolffBeta N p) := rfl
    _ ≤ sobolevGain N p * (p - 1 - kmDelta N p) :=
        mul_le_mul_of_nonneg_left (by linarith) hκ.le
    _ = kmExpQ N p := rfl

/-- Strict upper bound `kmExpS N p < sobolevGain N p * (p - 1)` for `N ≥ 1` and `1 < p ≤ N`. -/
theorem kmExpS_lt_sobolevGain_mul_sub_one {N : ℕ} [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    kmExpS N p < sobolevGain N p * (p - 1) := by
  have hκ : 0 < sobolevGain N p := zero_lt_one.trans (one_lt_sobolevGain hp1 hpN)
  have hδ : 0 < kmDelta N p := kmDelta_pos hp1 hpN
  calc kmExpS N p < kmExpQ N p := kmExpS_lt_kmExpQ hp1 hpN
    _ = sobolevGain N p * (p - 1 - kmDelta N p) := rfl
    _ < sobolevGain N p * (p - 1) := mul_lt_mul_of_pos_left (by linarith) hκ

end KilpelainenMalyExponents

/-! ### 2. Smooth `C¹` Kilpeläinen–Malý Test Functions and Pointwise Inequalities -/

section KilpelainenMalyTestFuncs

private theorem one_sub_one_add_rpow_neg_le {α u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) :
    1 - (1 + u) ^ (-α) ≤ α * u := by
  let f : ℝ → ℝ := fun x ↦ α * x + (1 + x) ^ (-α) - 1
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ((continuous_const.mul continuous_id).continuousOn.add ?_).sub continuousOn_const
      refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
      intro x hx; exact Or.inl (by linarith [Set.mem_Ici.mp hx])
    · intro x hx
      have hx0 : 0 < 1 + x := by linarith [interior_subset hx |> Set.mem_Ici.mp]
      have hd1 : HasDerivAt (fun t ↦ α * t) α x := by simpa using (hasDerivAt_id x).const_mul α
      have hd2 : HasDerivAt (fun t ↦ (1 + t) ^ (-α)) ((-α) * (1 + x) ^ (-α - 1)) x := by
        simpa using ((hasDerivAt_id x).const_add 1).rpow_const (p := -α) (Or.inl hx0.ne')
      exact ((hd1.add hd2).sub_const 1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_nn : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      have hx0 : 0 < 1 + x := by linarith
      have hd1 : HasDerivAt (fun t ↦ α * t) α x := by simpa using (hasDerivAt_id x).const_mul α
      have hd2 : HasDerivAt (fun t ↦ (1 + t) ^ (-α)) ((-α) * (1 + x) ^ (-α - 1)) x := by
        simpa using ((hasDerivAt_id x).const_add 1).rpow_const (p := -α) (Or.inl hx0.ne')
      have hdf : HasDerivAt f (α + (-α) * (1 + x) ^ (-α - 1)) x := (hd1.add hd2).sub_const 1
      rw [hdf.deriv]
      have hrp : (1 + x) ^ (-α - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      nlinarith
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp only [f] at h0
  rw [mul_zero, add_zero, Real.one_rpow] at h0
  linarith

private theorem one_add_rpow_sub_one_le {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : 0 ≤ u) :
    (1 + u) ^ α - 1 ≤ α * u := by
  let f : ℝ → ℝ := fun x ↦ α * x - ((1 + x) ^ α - 1)
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine (continuous_const.mul continuous_id).continuousOn.sub ?_
      refine (ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_).sub
        continuousOn_const
      intro x hx
      exact Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [Set.mem_Ici.mp hx])
    · intro x hx
      have hx0 : 0 < 1 + x := by linarith [interior_subset hx |> Set.mem_Ici.mp]
      have hd1 : HasDerivAt (fun t ↦ α * t) α x := by simpa using (hasDerivAt_id x).const_mul α
      have hd2 : HasDerivAt (fun t ↦ (1 + t) ^ α - 1) (α * (1 + x) ^ (α - 1)) x := by
        simpa using
          (((hasDerivAt_id x).const_add 1).rpow_const (p := α) (Or.inl hx0.ne')).sub_const 1
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_nn : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      have hx0 : 0 < 1 + x := by linarith
      have hd1 : HasDerivAt (fun t ↦ α * t) α x := by simpa using (hasDerivAt_id x).const_mul α
      have hd2 : HasDerivAt (fun t ↦ (1 + t) ^ α - 1) (α * (1 + x) ^ (α - 1)) x := by
        simpa using
          (((hasDerivAt_id x).const_add 1).rpow_const (p := α) (Or.inl hx0.ne')).sub_const 1
      have hdf : HasDerivAt f (α - α * (1 + x) ^ (α - 1)) x := hd1.sub hd2
      rw [hdf.deriv]
      have hrp : (1 + x) ^ (α - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      nlinarith
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp only [f] at h0
  rw [mul_zero, add_zero, Real.one_rpow] at h0
  linarith

/-- Smooth Kilpeläinen–Malý Caccioppoli test function `ψ_{l, d, δ}`. -/
def kmPsi (l d δ t : ℝ) : ℝ :=
  if t < l then 0 else 1 - (1 + ((t - l) / d) ^ 2) ^ (-δ / 2)

/-- Definitional unfolding of `kmPsi`. -/
theorem kmPsi_def (l d δ t : ℝ) :
    kmPsi l d δ t =
      if t < l then 0 else 1 - (1 + ((t - l) / d) ^ 2) ^ (-δ / 2) := (rfl)

/-- Exact derivative of `kmPsi l d δ`. -/
def kmPsiDeriv (l d δ t : ℝ) : ℝ :=
  if t < l then 0 else (δ / d) * ((t - l) / d) * (1 + ((t - l) / d) ^ 2) ^ (-δ / 2 - 1)

/-- Definitional unfolding of `kmPsiDeriv`. -/
theorem kmPsiDeriv_def (l d δ t : ℝ) :
    kmPsiDeriv l d δ t =
      if t < l then 0 else (δ / d) * ((t - l) / d) * (1 + ((t - l) / d) ^ 2) ^ (-δ / 2 - 1) := (rfl)

/-- Vanishing of `kmPsi l d δ t` for `t ≤ l`. -/
@[simp]
theorem kmPsi_eq_zero_of_le {l d δ t : ℝ} (ht : t ≤ l) : kmPsi l d δ t = 0 := by
  unfold kmPsi
  split_ifs with h
  · rfl
  · have htl : t = l := le_antisymm ht (not_lt.mp h)
    simp [htl]

/-- Vanishing of `kmPsi l d δ 0` when `0 ≤ l`. -/
theorem kmPsi_zero_of_nonneg {l d δ : ℝ} (hl : 0 ≤ l) : kmPsi l d δ 0 = 0 :=
  kmPsi_eq_zero_of_le hl

/-- Nonnegativity of `kmPsi l d δ t` for `0 < δ`. -/
theorem kmPsi_nonneg {l d δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ kmPsi l d δ t := by
  unfold kmPsi
  split_ifs
  · exact le_rfl
  · have h1 : (1 + ((t - l) / d) ^ 2) ^ (-δ / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ((t - l) / d)]) (by linarith)
    linarith

/-- Uniform upper bound `kmPsi l d δ t ≤ 1`. -/
theorem kmPsi_le_one {l d δ : ℝ} (t : ℝ) : kmPsi l d δ t ≤ 1 := by
  unfold kmPsi
  split_ifs
  · exact zero_le_one
  · have hpos : 0 ≤ (1 + ((t - l) / d) ^ 2) ^ (-δ / 2) :=
      Real.rpow_nonneg (by linarith [sq_nonneg ((t - l) / d)]) _
    linarith

/-- Nonnegativity of `kmPsiDeriv l d δ t` for `0 < d` and `0 < δ`. -/
theorem kmPsiDeriv_nonneg {l d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ kmPsiDeriv l d δ t := by
  unfold kmPsiDeriv
  split_ifs with h
  · exact le_rfl
  · have hz : 0 ≤ (t - l) / d := div_nonneg (sub_nonneg.mpr (not_lt.mp h)) hd.le
    have hbase : 0 ≤ 1 + ((t - l) / d) ^ 2 := by positivity
    positivity

/-- Strict positivity of `kmPsiDeriv l d δ t` for `0 < d`, `0 < δ`, and `l < t`. -/
theorem kmPsiDeriv_pos_of_gt {l d δ t : ℝ} (hd : 0 < d) (hδ : 0 < δ) (ht : l < t) :
    0 < kmPsiDeriv l d δ t := by
  unfold kmPsiDeriv
  simp only [not_lt.mpr ht.le, ↓reduceIte]
  have hz : 0 < (t - l) / d := div_pos (sub_pos.mpr ht) hd
  have hbase : 0 < 1 + ((t - l) / d) ^ 2 := by positivity
  positivity

/-- `kmPsi l d δ` has derivative `kmPsiDeriv l d δ t` at every `t ∈ ℝ` when `0 < d`. -/
theorem hasDerivAt_kmPsi {l d δ : ℝ} (hd : 0 < d) (t : ℝ) :
    HasDerivAt (kmPsi l d δ) (kmPsiDeriv l d δ t) t := by
  refine hasDerivAt_piecewise_lt (c := l)
    (f₁ := fun _ ↦ 0)
    (f₂ := fun s ↦ 1 - (1 + ((s - l) / d) ^ 2) ^ (-δ / 2))
    (d₁ := fun _ ↦ 0)
    (d₂ := fun s ↦ (δ / d) * ((s - l) / d) * (1 + ((s - l) / d) ^ 2) ^ (-δ / 2 - 1))
    (fun s _ ↦ hasDerivAt_const s 0) (fun s _ ↦ ?_) (by simp) (by simp) t
  have hbase : 0 < 1 + ((s - l) / d) ^ 2 := by positivity
  have h1 : HasDerivAt (fun x ↦ (x - l) / d) (1 / d) s := by
    simpa using ((hasDerivAt_id s).sub_const l).div_const d
  have h2 : HasDerivAt (fun x ↦ 1 + ((x - l) / d) ^ 2) (2 * ((s - l) / d) * (1 / d)) s := by
    have hsq := (h1.pow 2).const_add 1
    simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hsq
  have h3 := h2.rpow_const (p := -δ / 2) (Or.inl hbase.ne')
  have h4 := h3.const_sub 1
  convert h4 using 1
  field_simp [hd.ne']

/-- Formula `deriv (kmPsi l d δ) t = kmPsiDeriv l d δ t` for `0 < d`. -/
theorem deriv_kmPsi {l d δ : ℝ} (hd : 0 < d) (t : ℝ) :
    deriv (kmPsi l d δ) t = kmPsiDeriv l d δ t :=
  (hasDerivAt_kmPsi hd t).deriv

/-- Global `C¹` regularity of `kmPsi l d δ` when `0 < d`. -/
theorem contDiff_kmPsi {l d δ : ℝ} (hd : 0 < d) : ContDiff ℝ 1 (kmPsi l d δ) := by
  refine contDiff_piecewise_lt (c := l)
    (f₁ := fun _ ↦ 0)
    (f₂ := fun s ↦ 1 - (1 + ((s - l) / d) ^ 2) ^ (-δ / 2))
    (d₁ := fun _ ↦ 0)
    (d₂ := fun s ↦ (δ / d) * ((s - l) / d) * (1 + ((s - l) / d) ^ 2) ^ (-δ / 2 - 1))
    (fun s _ ↦ hasDerivAt_const s 0) (fun s _ ↦ ?_)
    continuousOn_const ?_ (by simp) (by simp)
  · have hbase : 0 < 1 + ((s - l) / d) ^ 2 := by positivity
    have h1 : HasDerivAt (fun x ↦ (x - l) / d) (1 / d) s := by
      simpa using ((hasDerivAt_id s).sub_const l).div_const d
    have h2 : HasDerivAt (fun x ↦ 1 + ((x - l) / d) ^ 2) (2 * ((s - l) / d) * (1 / d)) s := by
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using (h1.pow 2).const_add 1
    convert ((h2.rpow_const (p := -δ / 2) (Or.inl hbase.ne')).const_sub 1) using 1
    field_simp [hd.ne']
  · have hz : Continuous fun s : ℝ ↦ (s - l) / d :=
      (continuous_id.sub continuous_const).div_const d
    refine ((continuous_const.mul hz).mul ?_).continuousOn
    refine Continuous.rpow_const (continuous_const.add (hz.pow 2)) fun s ↦ Or.inl ?_
    positivity

/-- Uniform derivative bound `|deriv (kmPsi l d δ) t| ≤ δ / d` for `0 < d` and `0 < δ`. -/
theorem abs_deriv_kmPsi_le {l d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (t : ℝ) :
    |deriv (kmPsi l d δ) t| ≤ δ / d := by
  rw [deriv_kmPsi hd t, abs_of_nonneg (kmPsiDeriv_nonneg hd hδ t)]
  unfold kmPsiDeriv
  split_ifs with h
  · positivity
  · set z : ℝ := (t - l) / d
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr (not_lt.mp h)) hd.le
    have hbase : 1 ≤ 1 + z ^ 2 := by nlinarith
    have hbase_pos : 0 < 1 + z ^ 2 := by linarith
    have hpow : (1 + z ^ 2) ^ (-δ / 2 - 1) ≤ (1 + z ^ 2) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
    have hz_le : z * (1 + z ^ 2) ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hbase_pos]
      nlinarith [sq_nonneg (z - 1)]
    calc (δ / d) * z * (1 + z ^ 2) ^ (-δ / 2 - 1)
        = (δ / d) * (z * (1 + z ^ 2) ^ (-δ / 2 - 1)) := by ring
      _ ≤ (δ / d) * (z * (1 + z ^ 2) ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hz) (by positivity)
      _ ≤ (δ / d) * 1 := mul_le_mul_of_nonneg_left hz_le (by positivity)
      _ = δ / d := mul_one _

/-- Smooth Kilpeläinen–Malý Sobolev test function `g_{l, d, γ}`. -/
def kmG (l d γ t : ℝ) : ℝ :=
  if t < l then 0 else (1 + ((t - l) / d) ^ 2) ^ (γ / 2) - 1

/-- Definitional unfolding of `kmG`. -/
theorem kmG_def (l d γ t : ℝ) :
    kmG l d γ t =
      if t < l then 0 else (1 + ((t - l) / d) ^ 2) ^ (γ / 2) - 1 := (rfl)

/-- Exact derivative of `kmG l d γ`. -/
def kmGDeriv (l d γ t : ℝ) : ℝ :=
  if t < l then 0 else (γ / d) * ((t - l) / d) * (1 + ((t - l) / d) ^ 2) ^ (γ / 2 - 1)

/-- Definitional unfolding of `kmGDeriv`. -/
theorem kmGDeriv_def (l d γ t : ℝ) :
    kmGDeriv l d γ t =
      if t < l then 0 else (γ / d) * ((t - l) / d) * (1 + ((t - l) / d) ^ 2) ^ (γ / 2 - 1) := (rfl)

/-- Vanishing of `kmG l d γ t` for `t ≤ l`. -/
@[simp]
theorem kmG_eq_zero_of_le {l d γ t : ℝ} (ht : t ≤ l) : kmG l d γ t = 0 := by
  unfold kmG
  split_ifs with h
  · rfl
  · have htl : t = l := le_antisymm ht (not_lt.mp h)
    simp [htl]

/-- Vanishing of `kmG l d γ 0` when `0 ≤ l`. -/
theorem kmG_zero_of_nonneg {l d γ : ℝ} (hl : 0 ≤ l) : kmG l d γ 0 = 0 :=
  kmG_eq_zero_of_le hl

/-- Nonnegativity of `kmG l d γ t` for `0 < γ`. -/
theorem kmG_nonneg {l d γ : ℝ} (hγ : 0 < γ) (t : ℝ) : 0 ≤ kmG l d γ t := by
  unfold kmG
  split_ifs
  · exact le_rfl
  · have h1 : 1 ≤ (1 + ((t - l) / d) ^ 2) ^ (γ / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg ((t - l) / d)]) (by linarith)
    linarith

/-- Nonnegativity of `kmGDeriv l d γ t` for `0 < d` and `0 < γ`. -/
theorem kmGDeriv_nonneg {l d γ : ℝ} (hd : 0 < d) (hγ : 0 < γ) (t : ℝ) :
    0 ≤ kmGDeriv l d γ t := by
  unfold kmGDeriv
  split_ifs with h
  · exact le_rfl
  · have hz : 0 ≤ (t - l) / d := div_nonneg (sub_nonneg.mpr (not_lt.mp h)) hd.le
    have hbase : 0 ≤ 1 + ((t - l) / d) ^ 2 := by positivity
    positivity

/-- `kmG l d γ` has derivative `kmGDeriv l d γ t` at every `t ∈ ℝ` when `0 < d`. -/
theorem hasDerivAt_kmG {l d γ : ℝ} (hd : 0 < d) (t : ℝ) :
    HasDerivAt (kmG l d γ) (kmGDeriv l d γ t) t := by
  refine hasDerivAt_piecewise_lt (c := l)
    (f₁ := fun _ ↦ 0)
    (f₂ := fun s ↦ (1 + ((s - l) / d) ^ 2) ^ (γ / 2) - 1)
    (d₁ := fun _ ↦ 0)
    (d₂ := fun s ↦ (γ / d) * ((s - l) / d) * (1 + ((s - l) / d) ^ 2) ^ (γ / 2 - 1))
    (fun s _ ↦ hasDerivAt_const s 0) (fun s _ ↦ ?_) (by simp) (by simp) t
  have hbase : 0 < 1 + ((s - l) / d) ^ 2 := by positivity
  have h1 : HasDerivAt (fun x ↦ (x - l) / d) (1 / d) s := by
    simpa using ((hasDerivAt_id s).sub_const l).div_const d
  have h2 : HasDerivAt (fun x ↦ 1 + ((x - l) / d) ^ 2) (2 * ((s - l) / d) * (1 / d)) s := by
    simpa [Nat.cast_ofNat, pow_one, mul_assoc] using (h1.pow 2).const_add 1
  convert (h2.rpow_const (p := γ / 2) (Or.inl hbase.ne')).sub_const 1 using 1
  field_simp [hd.ne']

/-- Formula `deriv (kmG l d γ) t = kmGDeriv l d γ t` for `0 < d`. -/
theorem deriv_kmG {l d γ : ℝ} (hd : 0 < d) (t : ℝ) :
    deriv (kmG l d γ) t = kmGDeriv l d γ t :=
  (hasDerivAt_kmG hd t).deriv

/-- Global `C¹` regularity of `kmG l d γ` when `0 < d`. -/
theorem contDiff_kmG {l d γ : ℝ} (hd : 0 < d) : ContDiff ℝ 1 (kmG l d γ) := by
  refine contDiff_piecewise_lt (c := l)
    (f₁ := fun _ ↦ 0)
    (f₂ := fun s ↦ (1 + ((s - l) / d) ^ 2) ^ (γ / 2) - 1)
    (d₁ := fun _ ↦ 0)
    (d₂ := fun s ↦ (γ / d) * ((s - l) / d) * (1 + ((s - l) / d) ^ 2) ^ (γ / 2 - 1))
    (fun s _ ↦ hasDerivAt_const s 0) (fun s _ ↦ ?_)
    continuousOn_const ?_ (by simp) (by simp)
  · have hbase : 0 < 1 + ((s - l) / d) ^ 2 := by positivity
    have h1 : HasDerivAt (fun x ↦ (x - l) / d) (1 / d) s := by
      simpa using ((hasDerivAt_id s).sub_const l).div_const d
    have h2 : HasDerivAt (fun x ↦ 1 + ((x - l) / d) ^ 2) (2 * ((s - l) / d) * (1 / d)) s := by
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using (h1.pow 2).const_add 1
    convert (h2.rpow_const (p := γ / 2) (Or.inl hbase.ne')).sub_const 1 using 1
    field_simp [hd.ne']
  · have hz : Continuous fun s : ℝ ↦ (s - l) / d :=
      (continuous_id.sub continuous_const).div_const d
    refine ((continuous_const.mul hz).mul ?_).continuousOn
    refine Continuous.rpow_const (continuous_const.add (hz.pow 2)) fun s ↦ Or.inl ?_
    positivity

/-- Uniform derivative bound `|deriv (kmG l d γ) t| ≤ γ / d` for `0 < d` and `0 < γ < 1`. -/
theorem abs_deriv_kmG_le {l d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ < 1) (t : ℝ) :
    |deriv (kmG l d γ) t| ≤ γ / d := by
  rw [deriv_kmG hd t, abs_of_nonneg (kmGDeriv_nonneg hd hγ0 t)]
  unfold kmGDeriv
  split_ifs with h
  · positivity
  · set z : ℝ := (t - l) / d
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr (not_lt.mp h)) hd.le
    have hbase : 1 ≤ 1 + z ^ 2 := by nlinarith
    have hbase_pos : 0 < 1 + z ^ 2 := by linarith
    have hpow : (1 + z ^ 2) ^ (γ / 2 - 1) ≤ (1 + z ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
    have hz_le : z * (1 + z ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hbase_pos.le, ← div_eq_mul_inv,
        div_le_one (Real.rpow_pos_of_pos hbase_pos _)]
      have hsq : z ^ 2 ≤ 1 + z ^ 2 := by linarith
      calc z = (z ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz]; norm_num
        _ ≤ (1 + z ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg z) hsq (by norm_num)
    calc (γ / d) * z * (1 + z ^ 2) ^ (γ / 2 - 1)
        = (γ / d) * (z * (1 + z ^ 2) ^ (γ / 2 - 1)) := by ring
      _ ≤ (γ / d) * (z * (1 + z ^ 2) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hz) (by positivity)
      _ ≤ (γ / d) * 1 := mul_le_mul_of_nonneg_left hz_le (by positivity)
      _ = γ / d := mul_one _

/-- Pointwise derivative comparison
`|kmGDeriv l d γ t|^p ≤ (γ^p / (δ d^{p-1})) * kmPsiDeriv l d δ t` for `N ≥ 1`, `1 < p ≤ N`, and
`0 < d`, with `γ = kmGamma N p` and `δ = kmDelta N p`. -/
theorem kmGDeriv_rpow_le_kmPsiDeriv {N : ℕ} [NeZero N] {p l d : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hd : 0 < d) (t : ℝ) :
    |kmGDeriv l d (kmGamma N p) t| ^ p ≤
      (kmGamma N p ^ p / (kmDelta N p * d ^ (p - 1))) * kmPsiDeriv l d (kmDelta N p) t := by
  set δ := kmDelta N p
  set γ := kmGamma N p
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hδ : 0 < δ := kmDelta_pos hp1 hpN
  have hγ : 0 < γ := kmGamma_pos hp1 hpN
  rw [abs_of_nonneg (kmGDeriv_nonneg hd hγ t)]
  unfold kmGDeriv kmPsiDeriv
  split_ifs with h
  · rw [Real.zero_rpow hp0.ne', mul_zero]
  · set z : ℝ := (t - l) / d
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr (not_lt.mp h)) hd.le
    have hbase : 0 < 1 + z ^ 2 := by positivity
    have hmul : γ * p = p - 1 - δ := kmGamma_mul_eq N hp1
    have hexp : (γ / 2 - 1) * p = (-δ / 2 - 1) + -((p - 1) / 2) := by
      have : (γ / 2 - 1) * p = (γ * p) / 2 - p := by ring
      rw [this, hmul]; ring
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hbase.le _),
      Real.mul_rpow (by positivity) hz, Real.div_rpow hγ.le hd.le,
      ← Real.rpow_mul hbase.le, hexp, Real.rpow_add hbase]
    have hzp : z ^ p = z * (z ^ 2) ^ ((p - 1) / 2) := by
      rcases eq_or_lt_of_le hz with hz0 | hzpos
      · rw [← hz0, Real.zero_rpow hp0.ne', zero_mul]
      · rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hzpos.le,
          show (2 : ℕ) * ((p - 1) / 2) = p - 1 by norm_num; ring,
          ← Real.rpow_one_add' hzpos.le (by linarith : 1 + (p - 1) ≠ 0)]
        congr 1; ring
    have hfrac_le : (z ^ 2) ^ ((p - 1) / 2) * (1 + z ^ 2) ^ (-((p - 1) / 2)) ≤ 1 := by
      rw [Real.rpow_neg hbase.le, ← div_eq_mul_inv,
        div_le_one (Real.rpow_pos_of_pos hbase _)]
      exact Real.rpow_le_rpow (sq_nonneg z) (by linarith) (by linarith)
    have hdp : d ^ p = d ^ (p - 1) * d := by
      rw [← Real.rpow_add_one hd.ne']; congr 1; ring
    rw [hzp, hdp]
    have hcoeff : γ ^ p / (d ^ (p - 1) * d) * z * (1 + z ^ 2) ^ (-δ / 2 - 1) =
        γ ^ p / (δ * d ^ (p - 1)) * (δ / d * z * (1 + z ^ 2) ^ (-δ / 2 - 1)) := by
      field_simp [hδ.ne', hd.ne', (Real.rpow_pos_of_pos hd (p - 1)).ne']
    calc γ ^ p / (d ^ (p - 1) * d) * (z * (z ^ 2) ^ ((p - 1) / 2)) *
            ((1 + z ^ 2) ^ (-δ / 2 - 1) * (1 + z ^ 2) ^ (-((p - 1) / 2)))
        = (γ ^ p / (d ^ (p - 1) * d) * z * (1 + z ^ 2) ^ (-δ / 2 - 1)) *
            ((z ^ 2) ^ ((p - 1) / 2) * (1 + z ^ 2) ^ (-((p - 1) / 2))) := by ring
      _ ≤ (γ ^ p / (d ^ (p - 1) * d) * z * (1 + z ^ 2) ^ (-δ / 2 - 1)) * 1 :=
          mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = γ ^ p / (δ * d ^ (p - 1)) * (δ / d * z * (1 + z ^ 2) ^ (-δ / 2 - 1)) := by
          rw [mul_one, hcoeff]

/-- Pointwise Young-absorption comparison
`kmPsi l d δ t ^ p ≤ C_ψ d^{p-1} max((t - l) / d, 0)^s kmPsiDeriv l d δ t ^ (p - 1)` for
`N ≥ 1`, `1 < p ≤ N`, and `0 < d`, with `δ = kmDelta N p` and `s = kmExpS N p`. -/
theorem kmPsi_rpow_le_kmPsiDeriv {N : ℕ} [NeZero N] {p l d : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hd : 0 < d) (t : ℝ) :
    kmPsi l d (kmDelta N p) t ^ p ≤
      (max (kmDelta N p / 2 ^ p) (kmDelta N p ^ (1 - p)) *
        2 ^ ((kmDelta N p / 2 + 1) * (p - 1))) *
      d ^ (p - 1) * max ((t - l) / d) 0 ^ kmExpS N p *
      kmPsiDeriv l d (kmDelta N p) t ^ (p - 1) := by
  set δ := kmDelta N p
  set s := kmExpS N p
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hδ : 0 < δ := kmDelta_pos hp1 hpN
  have hs_le_p : s ≤ p := kmExpS_le_self hp1
  have hs_pos : 0 < s := kmExpS_pos hp1 hpN
  set Cψ : ℝ := max (δ / 2 ^ p) (δ ^ (1 - p)) * 2 ^ ((δ / 2 + 1) * (p - 1))
  by_cases ht : t ≤ l
  · have hψ0 : kmPsi l d δ t = 0 := by
      unfold kmPsi
      split_ifs with hlt
      · rfl
      · have heq : t = l := le_antisymm ht (not_lt.mp hlt)
        simp [heq]
    rw [hψ0, Real.zero_rpow hp0.ne']
    have h1 : 0 ≤ Cψ := by
      dsimp only [Cψ]
      have : 0 ≤ max (δ / 2 ^ p) (δ ^ (1 - p)) := le_trans (by positivity) (le_max_left _ _)
      positivity
    have h2 : 0 ≤ kmPsiDeriv l d δ t ^ (p - 1) :=
      Real.rpow_nonneg (kmPsiDeriv_nonneg hd hδ t) _
    positivity
  · have hlt : l < t := not_le.mp ht
    set z : ℝ := (t - l) / d
    have hz : 0 < z := div_pos (sub_pos.mpr hlt) hd
    have hnot : ¬ t < l := not_lt.mpr hlt.le
    have hmax : max ((t - l) / d) 0 = z := max_eq_left hz.le
    have hbase : 0 < 1 + z ^ 2 := by positivity
    rw [hmax]
    unfold kmPsi kmPsiDeriv
    simp only [hnot, ↓reduceIte]
    have hd_cancel : d ^ (p - 1) * ((δ / d) * z * (1 + z ^ 2) ^ (-δ / 2 - 1)) ^ (p - 1) =
        δ ^ (p - 1) * z ^ (p - 1) * (1 + z ^ 2) ^ ((-δ / 2 - 1) * (p - 1)) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hbase.le _),
        Real.mul_rpow (by positivity) hz.le, Real.div_rpow hδ.le hd.le,
        ← Real.rpow_mul hbase.le]
      field_simp [(Real.rpow_pos_of_pos hd (p - 1)).ne']
    have hRHS_eq : Cψ * d ^ (p - 1) * z ^ s *
        ((δ / d) * z * (1 + z ^ 2) ^ (-δ / 2 - 1)) ^ (p - 1) =
        Cψ * δ ^ (p - 1) * z ^ (s + (p - 1)) * (1 + z ^ 2) ^ ((-δ / 2 - 1) * (p - 1)) := by
      calc Cψ * d ^ (p - 1) * z ^ s * ((δ / d) * z * (1 + z ^ 2) ^ (-δ / 2 - 1)) ^ (p - 1)
          = Cψ * z ^ s * (d ^ (p - 1) * ((δ / d) * z * (1 + z ^ 2) ^ (-δ / 2 - 1)) ^ (p - 1)) := by
            ring
        _ = Cψ * z ^ s * (δ ^ (p - 1) * z ^ (p - 1) * (1 + z ^ 2) ^ ((-δ / 2 - 1) * (p - 1))) := by
            rw [hd_cancel]
        _ = Cψ * δ ^ (p - 1) * (z ^ s * z ^ (p - 1)) * (1 + z ^ 2) ^ ((-δ / 2 - 1) * (p - 1)) := by
            ring
        _ = Cψ * δ ^ (p - 1) * z ^ (s + (p - 1)) * (1 + z ^ 2) ^ ((-δ / 2 - 1) * (p - 1)) := by
            rw [← Real.rpow_add hz]
    rw [hRHS_eq]
    by_cases hz1 : z ≤ 1
    · have hψ_le : 1 - (1 + z ^ 2) ^ (-δ / 2) ≤ (δ / 2) * z ^ 2 := by
        simpa [neg_div] using one_sub_one_add_rpow_neg_le (α := δ / 2) (by linarith) (sq_nonneg z)
      have hψ_nn : 0 ≤ 1 - (1 + z ^ 2) ^ (-δ / 2) := by
        have := Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith : 1 ≤ 1 + z ^ 2)
          (by linarith : -δ / 2 ≤ 0)
        linarith
      have hbase_le2 : 1 + z ^ 2 ≤ 2 := by nlinarith
      have hbase_pow : (2 : ℝ) ^ ((-δ / 2 - 1) * (p - 1)) ≤
          (1 + z ^ 2) ^ ((-δ / 2 - 1) * (p - 1)) :=
        Real.rpow_le_rpow_of_nonpos hbase hbase_le2 (by nlinarith)
      have hz_pow : z ^ (2 * p) ≤ z ^ (s + (p - 1)) :=
        Real.rpow_le_rpow_of_exponent_ge hz hz1 (by linarith)
      have hC_ge : (δ / 2 ^ p) * 2 ^ ((δ / 2 + 1) * (p - 1)) ≤ Cψ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hδ_pow : (δ / 2) ^ p = (δ / 2 ^ p) * δ ^ (p - 1) := by
        rw [Real.div_rpow hδ.le (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : δ ^ p = δ * δ ^ (p - 1) := by
          rw [← Real.rpow_one_add' hδ.le (by linarith : 1 + (p - 1) ≠ 0)]; congr 1; ring
        rw [h1]; ring
      have h2_cancel : (2 : ℝ) ^ ((δ / 2 + 1) * (p - 1)) * 2 ^ ((-δ / 2 - 1) * (p - 1)) = 1 := by
        rw [← Real.rpow_add two_pos,
          show (δ / 2 + 1) * (p - 1) + (-δ / 2 - 1) * (p - 1) = 0 by ring,
          Real.rpow_zero]
      calc (1 - (1 + z ^ 2) ^ (-δ / 2)) ^ p
          ≤ ((δ / 2) * z ^ 2) ^ p := Real.rpow_le_rpow hψ_nn hψ_le hp0.le
        _ = (δ / 2) ^ p * z ^ (2 * p) := by
            rw [Real.mul_rpow (by positivity) (sq_nonneg z), ← Real.rpow_natCast z 2,
              ← Real.rpow_mul hz.le]; norm_num
        _ ≤ (δ / 2) ^ p * z ^ (s + (p - 1)) := mul_le_mul_of_nonneg_left hz_pow (by positivity)
        _ = ((δ / 2 ^ p) * 2 ^ ((δ / 2 + 1) * (p - 1))) * δ ^ (p - 1) *
              z ^ (s + (p - 1)) * 2 ^ ((-δ / 2 - 1) * (p - 1)) := by
            rw [hδ_pow]
            calc (δ / 2 ^ p) * δ ^ (p - 1) * z ^ (s + (p - 1))
                = (δ / 2 ^ p) * δ ^ (p - 1) * z ^ (s + (p - 1)) *
                    (2 ^ ((δ / 2 + 1) * (p - 1)) * 2 ^ ((-δ / 2 - 1) * (p - 1))) := by
                  rw [h2_cancel, mul_one]
              _ = _ := by ring
        _ ≤ Cψ * δ ^ (p - 1) * z ^ (s + (p - 1)) * (1 + z ^ 2) ^ ((-δ / 2 - 1) * (p - 1)) := by
            have h1 : (δ / 2 ^ p) * 2 ^ ((δ / 2 + 1) * (p - 1)) * δ ^ (p - 1) *
                z ^ (s + (p - 1)) ≤ Cψ * δ ^ (p - 1) * z ^ (s + (p - 1)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (by positivity))
                (by positivity)
            exact mul_le_mul h1 hbase_pow (by positivity)
              (mul_nonneg (mul_nonneg (le_trans (by positivity) hC_ge) (by positivity))
                (by positivity))
    · have hz_ge1 : 1 ≤ z := le_of_not_ge hz1
      have hψ_le1 : (1 - (1 + z ^ 2) ^ (-δ / 2)) ^ p ≤ 1 := by
        have hψ_nn : 0 ≤ 1 - (1 + z ^ 2) ^ (-δ / 2) := by
          have := Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith : 1 ≤ 1 + z ^ 2)
            (by linarith : -δ / 2 ≤ 0)
          linarith
        have hψ1 : 1 - (1 + z ^ 2) ^ (-δ / 2) ≤ 1 := by
          linarith [Real.rpow_nonneg hbase.le (-δ / 2)]
        exact Real.rpow_le_one hψ_nn hψ1 hp0.le
      have hbase_le : 1 + z ^ 2 ≤ 2 * z ^ 2 := by nlinarith
      have hbase_pow : (2 * z ^ 2) ^ ((-δ / 2 - 1) * (p - 1)) ≤
          (1 + z ^ 2) ^ ((-δ / 2 - 1) * (p - 1)) :=
        Real.rpow_le_rpow_of_nonpos hbase hbase_le (by nlinarith)
      have hz_cancel : z ^ (s + (p - 1)) * (2 * z ^ 2) ^ ((-δ / 2 - 1) * (p - 1)) =
          2 ^ ((-δ / 2 - 1) * (p - 1)) := by
        rw [Real.mul_rpow two_pos.le (sq_nonneg z), ← Real.rpow_natCast z 2,
          ← Real.rpow_mul hz.le]
        have hexp0 : s + (p - 1) + (2 : ℕ) * ((-δ / 2 - 1) * (p - 1)) = 0 := by
          dsimp only [s, kmExpS]; norm_num; ring
        calc z ^ (s + (p - 1)) * (2 ^ ((-δ / 2 - 1) * (p - 1)) *
                z ^ ((2 : ℕ) * ((-δ / 2 - 1) * (p - 1))))
            = 2 ^ ((-δ / 2 - 1) * (p - 1)) *
                (z ^ (s + (p - 1)) * z ^ ((2 : ℕ) * ((-δ / 2 - 1) * (p - 1)))) := by ring
          _ = 2 ^ ((-δ / 2 - 1) * (p - 1)) * 1 := by
              rw [← Real.rpow_add hz, hexp0, Real.rpow_zero]
          _ = 2 ^ ((-δ / 2 - 1) * (p - 1)) := mul_one _
      have hC_ge : δ ^ (1 - p) * 2 ^ ((δ / 2 + 1) * (p - 1)) ≤ Cψ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hδ_cancel : δ ^ (1 - p) * δ ^ (p - 1) = 1 := by
        rw [← Real.rpow_add hδ, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero]
      have h2_cancel : (2 : ℝ) ^ ((δ / 2 + 1) * (p - 1)) * 2 ^ ((-δ / 2 - 1) * (p - 1)) = 1 := by
        rw [← Real.rpow_add two_pos,
          show (δ / 2 + 1) * (p - 1) + (-δ / 2 - 1) * (p - 1) = 0 by ring,
          Real.rpow_zero]
      calc (1 - (1 + z ^ 2) ^ (-δ / 2)) ^ p
          ≤ 1 := hψ_le1
        _ = (δ ^ (1 - p) * 2 ^ ((δ / 2 + 1) * (p - 1))) * δ ^ (p - 1) *
              2 ^ ((-δ / 2 - 1) * (p - 1)) := by
            rw [show (δ ^ (1 - p) * 2 ^ ((δ / 2 + 1) * (p - 1))) * δ ^ (p - 1) *
                  2 ^ ((-δ / 2 - 1) * (p - 1)) =
                  (δ ^ (1 - p) * δ ^ (p - 1)) *
                    (2 ^ ((δ / 2 + 1) * (p - 1)) * 2 ^ ((-δ / 2 - 1) * (p - 1))) by ring,
              hδ_cancel, h2_cancel, mul_one]
        _ ≤ Cψ * δ ^ (p - 1) * 2 ^ ((-δ / 2 - 1) * (p - 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (by positivity))
              (by positivity)
        _ = Cψ * δ ^ (p - 1) * (z ^ (s + (p - 1)) * (2 * z ^ 2) ^ ((-δ / 2 - 1) * (p - 1))) := by
            rw [hz_cancel]
        _ ≤ Cψ * δ ^ (p - 1) * (z ^ (s + (p - 1)) * (1 + z ^ 2) ^ ((-δ / 2 - 1) * (p - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbase_pow (by positivity))
              (mul_nonneg (le_trans (by positivity) hC_ge) (by positivity))
        _ = Cψ * δ ^ (p - 1) * z ^ (s + (p - 1)) * (1 + z ^ 2) ^ ((-δ / 2 - 1) * (p - 1)) := by
            ring

/-- Pointwise growth bound `kmG l d γ t ^ p ≤ C_g max((t - l) / d, 0)^s` for `N ≥ 1`, `1 < p ≤ N`,
and `0 < d`, with `γ = kmGamma N p` and `s = kmExpS N p`. -/
theorem kmG_rpow_le_max_rpow {N : ℕ} [NeZero N] {p l d : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hd : 0 < d) (t : ℝ) :
    kmG l d (kmGamma N p) t ^ p ≤
      max ((kmGamma N p / 2) ^ p) (2 ^ (kmGamma N p * p / 2)) *
        max ((t - l) / d) 0 ^ kmExpS N p := by
  set γ := kmGamma N p
  set s := kmExpS N p
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hγ0 : 0 < γ := kmGamma_pos hp1 hpN
  have hγ1 : γ < 1 := kmGamma_lt_one hp1 hpN
  have hs_le_p : s ≤ p := kmExpS_le_self hp1
  have hγp_lt_s : γ * p < s := by
    rw [kmGamma_mul_eq N hp1]
    have := sub_one_lt_kmExpS hp1 hpN
    linarith [kmDelta_pos hp1 hpN]
  by_cases ht : t ≤ l
  · have hg0 : kmG l d γ t = 0 := by
      unfold kmG
      split_ifs with hlt
      · rfl
      · have heq : t = l := le_antisymm ht (not_lt.mp hlt)
        simp [heq]
    rw [hg0, Real.zero_rpow hp0.ne']
    have hC0 : 0 ≤ max ((γ / 2) ^ p) (2 ^ (γ * p / 2)) :=
      le_trans (by positivity) (le_max_left _ _)
    positivity
  · have hlt : l < t := not_le.mp ht
    set z : ℝ := (t - l) / d
    have hz : 0 < z := div_pos (sub_pos.mpr hlt) hd
    have hmax : max ((t - l) / d) 0 = z := max_eq_left hz.le
    rw [hmax]
    unfold kmG
    simp only [not_lt.mpr hlt.le, ↓reduceIte]
    have hg_nn : 0 ≤ (1 + z ^ 2) ^ (γ / 2) - 1 := by
      have := Real.one_le_rpow (by nlinarith : 1 ≤ 1 + z ^ 2) (by linarith : 0 ≤ γ / 2)
      linarith
    by_cases hz1 : z ≤ 1
    · have hg_le : (1 + z ^ 2) ^ (γ / 2) - 1 ≤ (γ / 2) * z ^ 2 :=
        one_add_rpow_sub_one_le (by linarith) (by linarith) (sq_nonneg z)
      calc ((1 + z ^ 2) ^ (γ / 2) - 1) ^ p
          ≤ ((γ / 2) * z ^ 2) ^ p := Real.rpow_le_rpow hg_nn hg_le hp0.le
        _ = (γ / 2) ^ p * z ^ (2 * p) := by
            rw [Real.mul_rpow (by positivity) (sq_nonneg z), ← Real.rpow_natCast z 2,
              ← Real.rpow_mul hz.le]; norm_num
        _ ≤ (γ / 2) ^ p * z ^ s :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hz hz1 (by linarith)) (by positivity)
        _ ≤ max ((γ / 2) ^ p) (2 ^ (γ * p / 2)) * z ^ s :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hz_ge1 : 1 ≤ z := le_of_not_ge hz1
      have hg_le : (1 + z ^ 2) ^ (γ / 2) - 1 ≤ (2 * z ^ 2) ^ (γ / 2) := by
        have h1 : (1 + z ^ 2) ^ (γ / 2) ≤ (2 * z ^ 2) ^ (γ / 2) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
        linarith
      calc ((1 + z ^ 2) ^ (γ / 2) - 1) ^ p
          ≤ ((2 * z ^ 2) ^ (γ / 2)) ^ p := Real.rpow_le_rpow hg_nn hg_le hp0.le
        _ = (2 * z ^ 2) ^ (γ * p / 2) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; ring
        _ = 2 ^ (γ * p / 2) * z ^ (γ * p) := by
            rw [Real.mul_rpow two_pos.le (sq_nonneg z), ← Real.rpow_natCast z 2,
              ← Real.rpow_mul hz.le]; congr 2; norm_num; ring
        _ ≤ 2 ^ (γ * p / 2) * z ^ s :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hz_ge1 hγp_lt_s.le) (by positivity)
        _ ≤ max ((γ / 2) ^ p) (2 ^ (γ * p / 2)) * z ^ s :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Pointwise lower comparison `(max (t - (l + d)) 0 / d)^γ ≤ (1 - 2^{-γ/2})⁻¹ * kmG l d γ t`
for `0 < d` and `0 < γ`. -/
theorem max_sub_add_rpow_le_kmG {l d γ : ℝ} (hd : 0 < d) (hγ : 0 < γ) (t : ℝ) :
    (max (t - (l + d)) 0 / d) ^ γ ≤ (1 - 2 ^ (-γ / 2))⁻¹ * kmG l d γ t := by
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-γ / 2) := by
    have : (2 : ℝ) ^ (-γ / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith
  by_cases ht : t ≤ l + d
  · have hmax : max (t - (l + d)) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, zero_div, Real.zero_rpow hγ.ne']
    exact mul_nonneg (inv_nonneg.mpr h1m_pos.le) (kmG_nonneg hγ t)
  · have hlt : l + d < t := not_le.mp ht
    have hmax : max (t - (l + d)) 0 = t - (l + d) := max_eq_left (by linarith)
    rw [hmax]
    set z : ℝ := (t - l) / d
    have hz1 : 1 < z := by dsimp only [z]; rw [one_lt_div hd]; linarith
    have hnot : ¬ t < l := not_lt.mpr (by linarith)
    unfold kmG
    simp only [hnot, ↓reduceIte]
    have h2pow : (2 : ℝ) ^ (γ / 2) ≤ (1 + z ^ 2) ^ (γ / 2) :=
      Real.rpow_le_rpow two_pos.le (by nlinarith) (by linarith)
    have hone_le : 1 ≤ (2 : ℝ) ^ (-γ / 2) * (1 + z ^ 2) ^ (γ / 2) := by
      calc (1 : ℝ) = (2 : ℝ) ^ (-γ / 2) * (2 : ℝ) ^ (γ / 2) := by
            rw [← Real.rpow_add two_pos, show -γ / 2 + γ / 2 = 0 by ring, Real.rpow_zero]
        _ ≤ (2 : ℝ) ^ (-γ / 2) * (1 + z ^ 2) ^ (γ / 2) :=
            mul_le_mul_of_nonneg_left h2pow (by positivity)
    have hg_ge : (1 - (2 : ℝ) ^ (-γ / 2)) * (1 + z ^ 2) ^ (γ / 2) ≤
        (1 + z ^ 2) ^ (γ / 2) - 1 := by linarith
    have hz_le : (t - (l + d)) / d ≤ z := by
      dsimp only [z]; rw [div_le_div_iff_of_pos_right hd]; linarith
    have hz_pow : ((t - (l + d)) / d) ^ γ ≤ (1 + z ^ 2) ^ (γ / 2) := by
      calc ((t - (l + d)) / d) ^ γ ≤ z ^ γ :=
            Real.rpow_le_rpow (div_nonneg (by linarith) hd.le) hz_le hγ.le
        _ = (z ^ 2) ^ (γ / 2) := by
            rw [← Real.rpow_natCast z 2, ← Real.rpow_mul (by linarith)]; congr 1; norm_num; ring
        _ ≤ (1 + z ^ 2) ^ (γ / 2) :=
            Real.rpow_le_rpow (sq_nonneg z) (by linarith) (by linarith)
    calc ((t - (l + d)) / d) ^ γ
        = (1 - (2 : ℝ) ^ (-γ / 2))⁻¹ * ((1 - (2 : ℝ) ^ (-γ / 2)) * ((t - (l + d)) / d) ^ γ) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1m_pos.ne', one_mul]
      _ ≤ (1 - (2 : ℝ) ^ (-γ / 2))⁻¹ * ((1 - (2 : ℝ) ^ (-γ / 2)) * (1 + z ^ 2) ^ (γ / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_pow h1m_pos.le)
            (inv_nonneg.mpr h1m_pos.le)
      _ ≤ (1 - (2 : ℝ) ^ (-γ / 2))⁻¹ * ((1 + z ^ 2) ^ (γ / 2) - 1) :=
          mul_le_mul_of_nonneg_left hg_ge (inv_nonneg.mpr h1m_pos.le)

end KilpelainenMalyTestFuncs

/-! ### 3. Boccardo–Gallouët Base `L^s` Estimate -/

section BoccardoGallouetBase

variable {N : ℕ}

/-- **Boccardo–Gallouët base `L^s` bound**: for `N ≥ 1` and `1 < p ≤ N`, there exists `C_BG > 0`
depending only on `N` and `p` such that for every open `Ω`, Borel measure `μ` with `μ Ω < ⊤`,
clean nonnegative renormalized `p`-Laplace solution `u`, and ball `B(x₀, r₀) ⊇ Ω` (`r₀ > 0`),
`(⨍⁻_{B(x₀, r₀)} u^s)^{1/s} ≤ C_BG * (μ(Ω) * r₀^{p - N})^{1 / (p - 1)}` with `s = kmExpS N p`. -/
theorem exists_boccardoGallouet_const [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ C_BG : ℝ, 0 < C_BG ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}, μ Ω < ⊤ →
          ∀ {u : EuclideanSpace ℝ (Fin N) → EReal}
            {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
            {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
            {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
            CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
            ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r₀ : ℝ},
              0 < r₀ → Ω ⊆ Metric.ball x₀ r₀ →
              (⨍⁻ x in Metric.ball x₀ r₀, (u x).toENNReal ^ kmExpS N p ∂volume) ^
                  (1 / kmExpS N p) ≤
                ENNReal.ofReal C_BG *
                  (μ Ω * ENNReal.ofReal (r₀ ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set κ : ℝ := sobolevGain N p
  have hκ1 : 1 < κ := one_lt_sobolevGain hp1 hpN
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  set s : ℝ := kmExpS N p
  have hs : 0 < s := kmExpS_pos hp1 hpN
  have hs_lt : s < κ * (p - 1) := kmExpS_lt_sobolevGain_mul_sub_one hp1 hpN
  have hα : 0 < κ * (p - 1) - s := sub_pos.mpr hs_lt
  obtain ⟨C_sob, hC_sob, hsob⟩ := sobolev_ball_of_subset (N := N) hp1 hpN
  set volU : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hvolU : 0 < volU :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set C₁ : ℝ := C_sob * volU ^ (-(1 / p))
  have hC₁ : 0 < C₁ := by positivity
  set C_BG : ℝ := (1 + C₁ ^ (κ * p) * s / (κ * (p - 1) - s)) ^ (1 / s)
  have hCBG : 0 < C_BG := by positivity
  refine ⟨C_BG, hCBG, fun {Ω} hΩ {μ μ₀ μs} hμΩ {u gradU gradTrunc lamPos} hsol {x₀ r₀}
      hr₀ hΩB ↦ ?_⟩
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hvol_eq : volume (Metric.ball x₀ r₀) = ENNReal.ofReal (volU * r₀ ^ N) := by
    rw [volume_ball_eq_ofReal_pow x₀ hr₀, ENNReal.ofReal_mul hvolU.le]
    dsimp only [volU, Measure.real]
    rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_comm]
  have hvol_pos : volume (Metric.ball x₀ r₀) ≠ 0 := (measure_ball_pos volume x₀ hr₀).ne'
  have hvol_top : volume (Metric.ball x₀ r₀) ≠ ⊤ := measure_ball_lt_top.ne
  -- Distribution bound for `t > 0`: `|{x ∈ B₀ | t < u x}| ≤ |B₀| * C₁^{κp} * (W₀/t)^{κ(p-1)}`.
  have hsob_t : ∀ t : ℝ, 0 < t →
      ⨍⁻ x in Metric.ball x₀ r₀, ‖symmTruncEReal t (u x)‖ₑ ^ (κ * p) ∂volume ≤
        ENNReal.ofReal (C₁ ^ (κ * p) * (t * μ.real Ω * r₀ ^ (p - (N : ℝ))) ^ κ) := fun t ht ↦ by
    have hbd := hsob hΩm hr₀ hΩB (hsol.gradTrunc_wdg t ht)
    have hgrad_le : ∫⁻ x in Metric.ball x₀ r₀, ‖Ω.indicator (gradTrunc t) x‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal (t * μ.real Ω) := by
      have hgk_lp := (hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg t ht)).2.2.1
      have hgk_int : IntegrableOn (fun x ↦ ‖gradTrunc t x‖ ^ p) Ω volume := by
        change Integrable _ (volume.restrict Ω)
        simpa [ENNReal.toReal_ofReal hp0.le] using
          hgk_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      have h1 : ∫⁻ x in Metric.ball x₀ r₀, ‖Ω.indicator (gradTrunc t) x‖ₑ ^ p ∂volume =
          ∫⁻ x in Ω, ENNReal.ofReal (‖gradTrunc t x‖ ^ p) ∂volume := by
        calc ∫⁻ x in Metric.ball x₀ r₀, ‖Ω.indicator (gradTrunc t) x‖ₑ ^ p ∂volume
            = ∫⁻ x in Metric.ball x₀ r₀,
                Ω.indicator (fun y ↦ ENNReal.ofReal (‖gradTrunc t y‖ ^ p)) x ∂volume := by
              refine lintegral_congr fun x ↦ ?_
              by_cases hx : x ∈ Ω
              · rw [indicator_of_mem hx, indicator_of_mem hx, ← ofReal_norm,
                  ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
              · rw [indicator_of_notMem hx, indicator_of_notMem hx, eNorm_zero,
                  ENNReal.zero_rpow_of_pos hp0]
          _ = ∫⁻ x in Ω, ENNReal.ofReal (‖gradTrunc t x‖ ^ p) ∂volume := by
              rw [lintegral_indicator hΩm, Measure.restrict_restrict hΩm, inter_eq_left.mpr hΩB]
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal hgk_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (hsol.energy t ht)
    have hrhs_le : ENNReal.ofReal (C_sob * r₀) *
        (⨍⁻ x in Metric.ball x₀ r₀, ‖Ω.indicator (gradTrunc t) x‖ₑ ^ p ∂volume) ^ (1 / p) ≤
        ENNReal.ofReal (C₁ * (t * μ.real Ω * r₀ ^ (p - (N : ℝ))) ^ (1 / p)) := by
      rw [setLAverage_eq, hvol_eq]
      calc ENNReal.ofReal (C_sob * r₀) *
              ((∫⁻ x in Metric.ball x₀ r₀, ‖Ω.indicator (gradTrunc t) x‖ₑ ^ p ∂volume) /
                ENNReal.ofReal (volU * r₀ ^ N)) ^ (1 / p)
          ≤ ENNReal.ofReal (C_sob * r₀) *
              (ENNReal.ofReal (t * μ.real Ω) / ENNReal.ofReal (volU * r₀ ^ N)) ^ (1 / p) :=
            mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hgrad_le _)
              (by positivity))
        _ = ENNReal.ofReal (C_sob * r₀ * ((t * μ.real Ω) / (volU * r₀ ^ N)) ^ (1 / p)) := by
            rw [← ENNReal.ofReal_div_of_pos (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (C₁ * (t * μ.real Ω * r₀ ^ (p - (N : ℝ))) ^ (1 / p)) := by
            congr 1
            dsimp only [C₁]
            rw [Real.div_rpow (by positivity) (by positivity),
              Real.mul_rpow hvolU.le (pow_nonneg hr₀.le N),
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hr₀.le _),
              ← Real.rpow_mul hr₀.le, ← Real.rpow_natCast r₀ N, ← Real.rpow_mul hr₀.le,
              Real.rpow_neg hvolU.le]
            have hr0_pow : r₀ / r₀ ^ ((N : ℝ) * (1 / p)) = r₀ ^ ((p - (N : ℝ)) * (1 / p)) := by
              nth_rw 1 [← Real.rpow_one r₀]
              rw [← Real.rpow_sub hr₀]
              congr 1; field_simp [hp0.ne']
            calc C_sob * r₀ * ((t * μ.real Ω) ^ (1 / p) /
                    (volU ^ (1 / p) * r₀ ^ ((N : ℝ) * (1 / p))))
                = C_sob * (volU ^ (1 / p))⁻¹ *
                    ((t * μ.real Ω) ^ (1 / p) * (r₀ / r₀ ^ ((N : ℝ) * (1 / p)))) := by ring
              _ = _ := by rw [hr0_pow]
    have hpow := ENNReal.rpow_le_rpow (hbd.trans hrhs_le) (show 0 ≤ κ * p by positivity)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : κ * p ≠ 0), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hpow
    refine hpow.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity),
      show (1 / p) * (κ * p) = κ by field_simp [hp0.ne']]
  -- Handle `μ Ω = 0` separately from `0 < μ Ω`.
  by_cases hμ0 : μ Ω = 0
  · have hμr0 : μ.real Ω = 0 := by simp [Measure.real, hμ0]
    have hu_zero : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r₀)), (u x).toENNReal = 0 := by
      have h_each : ∀ j : ℕ, ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r₀)),
          symmTruncEReal ((j : ℝ) + 1) (u x) = 0 := fun j ↦ by
        have ht := hsob_t ((j : ℝ) + 1) (by positivity)
        rw [hμr0, mul_zero, zero_mul, Real.zero_rpow hκ0.ne', mul_zero, ENNReal.ofReal_zero,
          le_zero_iff, setLAverage_eq, ENNReal.div_eq_zero_iff] at ht
        have hint0 : ∫⁻ x in Metric.ball x₀ r₀,
            ‖symmTruncEReal ((j : ℝ) + 1) (u x)‖ₑ ^ (κ * p) ∂volume = 0 :=
          ht.resolve_right hvol_top
        have hae0 := (lintegral_eq_zero_iff
          (((continuous_symmTruncEReal (by positivity)).measurable.comp
            hsol.u_meas).eNorm.pow_const (κ * p))).mp hint0
        filter_upwards [hae0] with x hx
        have h1 : ‖symmTruncEReal ((j : ℝ) + 1) (u x)‖ₑ = 0 := by
          by_contra hne
          have hpos : (0 : ℝ≥0∞) < ‖symmTruncEReal ((j : ℝ) + 1) (u x)‖ₑ ^ (κ * p) :=
            ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) eNorm_ne_top
          exact hpos.ne' hx
        exact eNorm_eq_zero.mp h1
      have h_all : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r₀)),
          ∀ j : ℕ, symmTruncEReal ((j : ℝ) + 1) (u x) = 0 := ae_all_iff.mpr h_each
      filter_upwards [h_all] with x hx
      have h0 := hx 0
      cases hux : u x with
      | bot => simp
      | top => rw [hux, symmTruncEReal_top] at h0; norm_num at h0
      | coe y =>
        rw [hux, symmTruncEReal_coe, symmTrunc_def] at h0
        norm_num at h0
        by_contra hy_ne
        have hy_pos : 0 < y := by
          rw [EReal.real_coe_toENNReal] at hy_ne
          exact of_not_not fun hle ↦ hy_ne (ENNReal.ofReal_of_nonpos (not_lt.mp hle))
        have hmin : min 1 y > 0 := lt_min one_pos hy_pos
        have hmax : 0 < max (-1 : ℝ) (min 1 y) := lt_of_lt_of_le hmin (le_max_right _ _)
        linarith
    have hint0 : ∫⁻ x in Metric.ball x₀ r₀, (u x).toENNReal ^ s ∂volume = 0 := by
      rw [lintegral_congr_ae (hu_zero.mono fun x hx ↦ by rw [hx, ENNReal.zero_rpow_of_pos hs]),
        lintegral_zero]
    rw [setLAverage_eq, hint0, ENNReal.zero_div, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  · have hμr_pos : 0 < μ.real Ω := ENNReal.toReal_pos hμ0 hμΩ.ne
    set W₀ : ℝ := (μ.real Ω * r₀ ^ (p - (N : ℝ))) ^ (1 / (p - 1))
    have hW₀ : 0 < W₀ := by positivity
    have hW₀_pow : W₀ ^ (p - 1) = μ.real Ω * r₀ ^ (p - (N : ℝ)) := by
      dsimp only [W₀]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_sub.ne', Real.rpow_one]
    have hW₀_enn : ENNReal.ofReal W₀ =
        (μ Ω * ENNReal.ofReal (r₀ ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) := by
      dsimp only [W₀]
      rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_mul hμr_pos.le]
      dsimp only [Measure.real]
      rw [ENNReal.ofReal_toReal hμΩ.ne]
    -- Markov tail bound for every `t > 0`.
    have hmarkov : ∀ t : ℝ, 0 < t →
        (volume.restrict (Metric.ball x₀ r₀)) {x | t < (u x).toReal} ≤
          volume (Metric.ball x₀ r₀) *
            ENNReal.ofReal (C₁ ^ (κ * p) * (W₀ / t) ^ (κ * (p - 1))) := fun t ht ↦ by
      have hsub : {x | t < (u x).toReal} ⊆
          {x | ENNReal.ofReal (t ^ (κ * p)) ≤ ‖symmTruncEReal t (u x)‖ₑ ^ (κ * p)} := fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        cases hux : u x with
        | bot => rw [hux, EReal.toReal_bot] at hx; linarith
        | top => rw [hux, EReal.toReal_top] at hx; linarith
        | coe y =>
          rw [hux, EReal.toReal_coe] at hx
          have htrunc : symmTruncEReal t (y : EReal) = t := by
            rw [symmTruncEReal_coe, symmTrunc_def, min_eq_left hx.le, max_eq_right (by linarith)]
          rw [htrunc, Real.eNorm_eq_ofReal ht.le, ENNReal.ofReal_rpow_of_pos ht]
      have hmeas_le : ENNReal.ofReal (t ^ (κ * p)) *
          (volume.restrict (Metric.ball x₀ r₀)) {x | t < (u x).toReal} ≤
          ∫⁻ x in Metric.ball x₀ r₀, ‖symmTruncEReal t (u x)‖ₑ ^ (κ * p) ∂volume := by
        calc _ ≤ ENNReal.ofReal (t ^ (κ * p)) *
                (volume.restrict (Metric.ball x₀ r₀))
                  {x | ENNReal.ofReal (t ^ (κ * p)) ≤ ‖symmTruncEReal t (u x)‖ₑ ^ (κ * p)} :=
              mul_le_mul' le_rfl (measure_mono hsub)
          _ ≤ ∫⁻ x in Metric.ball x₀ r₀, ‖symmTruncEReal t (u x)‖ₑ ^ (κ * p) ∂volume :=
              mul_meas_ge_le_lintegral₀
                (((continuous_symmTruncEReal ht.le).measurable.comp
                  hsol.u_meas).eNorm.pow_const (κ * p)).aemeasurable _
      have hht := hsob_t t ht
      rw [setLAverage_eq, ENNReal.div_le_iff hvol_pos hvol_top] at hht
      have hcomb := hmeas_le.trans hht
      rw [mul_comm _ (volume (Metric.ball x₀ r₀))] at hcomb
      have hdiv : (volume.restrict (Metric.ball x₀ r₀)) {x | t < (u x).toReal} ≤
          (volume (Metric.ball x₀ r₀) *
            ENNReal.ofReal (C₁ ^ (κ * p) * (t * μ.real Ω * r₀ ^ (p - (N : ℝ))) ^ κ)) /
            ENNReal.ofReal (t ^ (κ * p)) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
      refine hdiv.trans_eq ?_
      rw [ENNReal.div_eq_inv_mul, mul_left_comm, ← ENNReal.div_eq_inv_mul,
        ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 2
      have hW_eq : t * μ.real Ω * r₀ ^ (p - (N : ℝ)) = t * W₀ ^ (p - 1) := by
        rw [mul_assoc, hW₀_pow]
      rw [hW_eq, Real.mul_rpow ht.le (by positivity), ← Real.rpow_mul hW₀.le,
        Real.div_rpow hW₀.le ht.le, mul_comm (p - 1) κ]
      have ht_div : t ^ κ / t ^ (κ * p) = (t ^ (κ * (p - 1)))⁻¹ := by
        rw [← Real.rpow_sub ht, ← Real.rpow_neg ht.le]; congr 1; ring
      calc C₁ ^ (κ * p) * (t ^ κ * W₀ ^ (κ * (p - 1))) / t ^ (κ * p)
          = C₁ ^ (κ * p) * W₀ ^ (κ * (p - 1)) * (t ^ κ / t ^ (κ * p)) := by ring
        _ = _ := by rw [ht_div]; ring
    -- Apply layer-cake (`lintegral_comp_eq_lintegral_meas_lt_mul`) to `f(x) = (u x).toReal`.
    have hu_fin_all : ∀ᵐ x ∂volume, u x ≠ ⊥ ∧ u x ≠ ⊤ ∧ (0 : EReal) ≤ u x := by
      have h1 := hsol.u_fin_vol
      have h2 := hsol.u_nonneg_vol
      rw [ae_restrict_iff' hΩm] at h1 h2
      filter_upwards [h1, h2] with x hx1 hx2
      by_cases hxΩ : x ∈ Ω
      · exact ⟨(hx1 hxΩ).1, (hx1 hxΩ).2, hx2 hxΩ⟩
      · rw [hsol.u_compl x hxΩ]; exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, le_rfl⟩
    set f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (u x).toReal
    have hf_nn : 0 ≤ᵐ[volume.restrict (Metric.ball x₀ r₀)] f := by
      filter_upwards [ae_restrict_of_ae hu_fin_all] with x hx
      exact EReal.toReal_nonneg hx.2.2
    have hf_meas : AEMeasurable f (volume.restrict (Metric.ball x₀ r₀)) :=
      hsol.u_meas.ereal_toReal.aemeasurable
    have hg_int : ∀ t > 0, IntervalIntegrable (fun y : ℝ ↦ s * y ^ (s - 1)) volume 0 t :=
      fun t _ ↦ (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)).const_mul s
    have hg_nn : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ s * t ^ (s - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hs.le (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _)
    have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul (volume.restrict (Metric.ball x₀ r₀))
      hf_nn hf_meas hg_int hg_nn
    have hLHS_eq : ∫⁻ x in Metric.ball x₀ r₀, (u x).toENNReal ^ s ∂volume =
        ∫⁻ x in Metric.ball x₀ r₀, ENNReal.ofReal (∫ t in 0..f x, s * t ^ (s - 1)) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hu_fin_all] with x hx
      have hfx_nn : 0 ≤ f x := EReal.toReal_nonneg hx.2.2
      have hu_eq : (u x).toENNReal = ENNReal.ofReal (f x) := by
        cases hux : u x with
        | bot => exact absurd hux hx.1
        | top => exact absurd hux hx.2.1
        | coe y => dsimp only [f]; rw [hux, EReal.real_coe_toENNReal, EReal.toReal_coe]
      have hint_val : ∫ t in (0 : ℝ)..f x, s * t ^ (s - 1) = (f x) ^ s := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : -1 < s - 1)),
          sub_add_cancel, Real.zero_rpow hs.ne', sub_zero, mul_div_cancel₀ _ hs.ne']
      rw [hu_eq, hint_val, ENNReal.ofReal_rpow_of_nonneg hfx_nn hs.le]
    -- Split `Ioi 0 = Ioc 0 W₀ ∪ Ioi W₀`.
    have hsplit : Ioi (0 : ℝ) = Ioc 0 W₀ ∪ Ioi W₀ := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro ht; by_cases h : t ≤ W₀
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · exact hW₀.trans ht
    have hdisj : Disjoint (Ioc (0 : ℝ) W₀) (Ioi W₀) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
    have hpart1 : ∫⁻ t in Ioc 0 W₀,
        (volume.restrict (Metric.ball x₀ r₀)) {x | t < f x} *
          ENNReal.ofReal (s * t ^ (s - 1)) ∂volume ≤
        volume (Metric.ball x₀ r₀) * ENNReal.ofReal (W₀ ^ s) := by
      have hmeas_le : ∀ t ∈ Ioc (0 : ℝ) W₀,
          (volume.restrict (Metric.ball x₀ r₀)) {x | t < f x} *
            ENNReal.ofReal (s * t ^ (s - 1)) ≤
          volume (Metric.ball x₀ r₀) * ENNReal.ofReal (s * t ^ (s - 1)) := fun t _ ↦
        mul_le_mul' (by
          calc (volume.restrict (Metric.ball x₀ r₀)) {x | t < f x}
              ≤ (volume.restrict (Metric.ball x₀ r₀)) univ := measure_mono (subset_univ _)
            _ = volume (Metric.ball x₀ r₀) := Measure.restrict_apply_univ _) le_rfl
      calc ∫⁻ t in Ioc 0 W₀, (volume.restrict (Metric.ball x₀ r₀)) {x | t < f x} *
              ENNReal.ofReal (s * t ^ (s - 1)) ∂volume
          ≤ ∫⁻ t in Ioc 0 W₀, volume (Metric.ball x₀ r₀) *
              ENNReal.ofReal (s * t ^ (s - 1)) ∂volume :=
            setLIntegral_mono' measurableSet_Ioc hmeas_le
        _ = volume (Metric.ball x₀ r₀) *
              ∫⁻ t in Ioc 0 W₀, ENNReal.ofReal (s * t ^ (s - 1)) ∂volume :=
            lintegral_const_mul' _ _ hvol_top
        _ = volume (Metric.ball x₀ r₀) * ENNReal.ofReal (W₀ ^ s) := by
            congr 1
            have hint : IntegrableOn (fun t : ℝ ↦ s * t ^ (s - 1)) (Ioc 0 W₀) volume :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hW₀.le).mp (hg_int W₀ hW₀)
            rw [← ofReal_integral_eq_lintegral_ofReal hint
              ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
                mul_nonneg hs.le (Real.rpow_nonneg ht.1.le _)),
              ← intervalIntegral.integral_of_le hW₀.le, intervalIntegral.integral_const_mul,
              integral_rpow (Or.inl (by linarith : -1 < s - 1)),
              sub_add_cancel, Real.zero_rpow hs.ne', sub_zero, mul_div_cancel₀ _ hs.ne']
    have hpart2 : ∫⁻ t in Ioi W₀,
        (volume.restrict (Metric.ball x₀ r₀)) {x | t < f x} *
          ENNReal.ofReal (s * t ^ (s - 1)) ∂volume ≤
        volume (Metric.ball x₀ r₀) *
          ENNReal.ofReal (C₁ ^ (κ * p) * s / (κ * (p - 1) - s) * W₀ ^ s) := by
      set e : ℝ := s - κ * (p - 1) - 1
      have he_lt : e < -1 := by dsimp only [e]; linarith
      have hpw_tail : ∀ t ∈ Ioi W₀,
          (volume.restrict (Metric.ball x₀ r₀)) {x | t < f x} *
            ENNReal.ofReal (s * t ^ (s - 1)) ≤
          volume (Metric.ball x₀ r₀) *
            ENNReal.ofReal (C₁ ^ (κ * p) * s * W₀ ^ (κ * (p - 1))) *
            ENNReal.ofReal (t ^ e) := fun t ht ↦ by
        have ht0 : 0 < t := hW₀.trans ht
        calc (volume.restrict (Metric.ball x₀ r₀)) {x | t < f x} *
                ENNReal.ofReal (s * t ^ (s - 1))
            ≤ (volume (Metric.ball x₀ r₀) *
                ENNReal.ofReal (C₁ ^ (κ * p) * (W₀ / t) ^ (κ * (p - 1)))) *
                ENNReal.ofReal (s * t ^ (s - 1)) :=
              mul_le_mul' (hmarkov t ht0) le_rfl
          _ = volume (Metric.ball x₀ r₀) *
                (ENNReal.ofReal (C₁ ^ (κ * p) * s * W₀ ^ (κ * (p - 1))) *
                  ENNReal.ofReal (t ^ e)) := by
              rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              rw [Real.div_rpow hW₀.le ht0.le]
              have hte : t ^ e = (t ^ (κ * (p - 1)))⁻¹ * t ^ (s - 1) := by
                rw [← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
                congr 1; dsimp only [e]; ring
              rw [hte]; ring
          _ = _ := by rw [← mul_assoc]
      calc ∫⁻ t in Ioi W₀, (volume.restrict (Metric.ball x₀ r₀)) {x | t < f x} *
              ENNReal.ofReal (s * t ^ (s - 1)) ∂volume
          ≤ ∫⁻ t in Ioi W₀,
              (volume (Metric.ball x₀ r₀) *
                ENNReal.ofReal (C₁ ^ (κ * p) * s * W₀ ^ (κ * (p - 1)))) *
              ENNReal.ofReal (t ^ e) ∂volume :=
            setLIntegral_mono' measurableSet_Ioi hpw_tail
        _ = volume (Metric.ball x₀ r₀) *
              ENNReal.ofReal (C₁ ^ (κ * p) * s * W₀ ^ (κ * (p - 1))) *
              ∫⁻ t in Ioi W₀, ENNReal.ofReal (t ^ e) ∂volume :=
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top hvol_top ENNReal.ofReal_ne_top)
        _ = volume (Metric.ball x₀ r₀) *
              ENNReal.ofReal (C₁ ^ (κ * p) * s / (κ * (p - 1) - s) * W₀ ^ s) := by
            have hint_tail : IntegrableOn (fun t : ℝ ↦ t ^ e) (Ioi W₀) volume :=
              integrableOn_Ioi_rpow_of_lt he_lt hW₀
            rw [← ofReal_integral_eq_lintegral_ofReal hint_tail
              ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
                Real.rpow_nonneg (hW₀.trans ht).le _),
              integral_Ioi_rpow_of_lt he_lt hW₀, mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            have he1 : e + 1 = -(κ * (p - 1) - s) := by dsimp only [e]; ring
            rw [he1, neg_div_neg_eq]
            have hW_comb : W₀ ^ (κ * (p - 1)) * W₀ ^ (-(κ * (p - 1) - s)) = W₀ ^ s := by
              rw [← Real.rpow_add hW₀]; congr 1; ring
            calc C₁ ^ (κ * p) * s * W₀ ^ (κ * (p - 1)) *
                    (W₀ ^ (-(κ * (p - 1) - s)) / (κ * (p - 1) - s))
                = C₁ ^ (κ * p) * s / (κ * (p - 1) - s) *
                    (W₀ ^ (κ * (p - 1)) * W₀ ^ (-(κ * (p - 1) - s))) := by ring
              _ = _ := by rw [hW_comb]
    have htot : ∫⁻ x in Metric.ball x₀ r₀, (u x).toENNReal ^ s ∂volume ≤
        volume (Metric.ball x₀ r₀) *
          ENNReal.ofReal ((1 + C₁ ^ (κ * p) * s / (κ * (p - 1) - s)) * W₀ ^ s) := by
      rw [hLHS_eq, hlayer, hsplit, lintegral_union measurableSet_Ioi hdisj]
      calc _ ≤ volume (Metric.ball x₀ r₀) * ENNReal.ofReal (W₀ ^ s) +
                volume (Metric.ball x₀ r₀) *
                  ENNReal.ofReal (C₁ ^ (κ * p) * s / (κ * (p - 1) - s) * W₀ ^ s) :=
            add_le_add hpart1 hpart2
        _ = volume (Metric.ball x₀ r₀) *
              ENNReal.ofReal ((1 + C₁ ^ (κ * p) * s / (κ * (p - 1) - s)) * W₀ ^ s) := by
            rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2; ring
    have havg : ⨍⁻ x in Metric.ball x₀ r₀, (u x).toENNReal ^ s ∂volume ≤
        ENNReal.ofReal ((1 + C₁ ^ (κ * p) * s / (κ * (p - 1) - s)) * W₀ ^ s) := by
      rw [setLAverage_eq, ENNReal.div_le_iff hvol_pos hvol_top, mul_comm]
      exact htot
    have hpow := ENNReal.rpow_le_rpow havg (one_div_nonneg.mpr hs.le)
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hW₀.le, mul_one_div_cancel hs.ne', Real.rpow_one,
      ENNReal.ofReal_mul hCBG.le, hW₀_enn] at hpow
    exact hpow

end BoccardoGallouetBase

end TauCeti.PDE
