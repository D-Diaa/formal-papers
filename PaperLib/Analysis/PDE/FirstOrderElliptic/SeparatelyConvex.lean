/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Separately Convex Homogeneous Functions, Periodic Averaging, and Measurable Selection

This module proves three foundational analytical results under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) used in the proof of the Kirchheim--Kristensen
$L^1$-estimate factorization theorem:

1. **Separately convex positively $1$-homogeneous functions**: every globally Lipschitz,
   positively $1$-homogeneous, separately convex function on $\mathbb{R}^N$ admits a linear minorant
   (hence is nonnegative when even), proved by dimension induction via asymptotic blow-down
   (Kirchheim--Kristensen 2016, Theorem 1.1).
2. **Smooth anti-periodic sawtooth antiderivatives and periodic averaging**: centered
   antidifferentiation preserves half-period anti-periodicity, producing smooth $1$-periodic
   antiderivatives of smoothed square waves together with $1$-dimensional periodic averaging.
3. **Measurable bounded factorization selection**: Tikhonov regularization
   $S T^*(T T^* + \varepsilon I)^{-1}$ converges pointwise as $\varepsilon \to 0^+$ to a uniformly
   bounded orthogonal-projection factorization, yielding an `AEStronglyMeasurable` bounded selector.

## Main results

* `PaperLib.exists_linear_le_of_separately_convex_posHom`
* `PaperLib.nonneg_of_even_separately_convex_posHom`
* `PaperLib.exists_smooth_periodic_antideriv_sawtooth`
* `PaperLib.exists_bound_of_continuous_periodic`
* `PaperLib.tendsto_intervalIntegral_periodic_mul`
* `PaperLib.exists_measurable_bounded_factorization_of_ae_norm_le`

## References

* B. Kirchheim and J. Kristensen, *On Rank One Convex Functions that are Homogeneous of Degree
  One*, Arch. Ration. Mech. Anal. **221** (2016), no. 1, 527--558, Theorem 1.1,
  doi:10.1007/s00205-016-0967-1.

## Tags

separately convex, positively 1-homogeneous, periodic averaging, measurable selection
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

namespace PaperLib

/-! ### Section 1: Separately Convex Positively 1-Homogeneous Functions -/

section SeparatelyConvex

/-- A continuous midpoint-convex function on `ℝ` is convex on `Set.univ`. -/
theorem convexOn_univ_of_continuous_midpoint_le {γ : ℝ → ℝ} (hcont : Continuous γ)
    (hmid : ∀ x y : ℝ, γ ((x + y) / 2) ≤ (γ x + γ y) / 2) : ConvexOn ℝ Set.univ γ := by
  have hdyad : ∀ (m : ℕ) (p : ℕ), p ≤ 2 ^ m → ∀ a b : ℝ,
      γ ((1 - (p : ℝ) / (2 ^ m : ℝ)) * a + ((p : ℝ) / (2 ^ m : ℝ)) * b) ≤
        (1 - (p : ℝ) / (2 ^ m : ℝ)) * γ a + ((p : ℝ) / (2 ^ m : ℝ)) * γ b := by
    intro m
    induction m with
    | zero =>
      intro p hp a b
      have hp01 : p = 0 ∨ p = 1 := by omega
      rcases hp01 with rfl | rfl <;> simp
    | succ m ih =>
      intro p hp a b
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      by_cases hle : p ≤ 2 ^ m
      · have harg : (1 - (p : ℝ) / (2 ^ (m + 1) : ℝ)) * a +
            ((p : ℝ) / (2 ^ (m + 1) : ℝ)) * b =
            (1 - (p : ℝ) / (2 ^ m : ℝ)) * a + ((p : ℝ) / (2 ^ m : ℝ)) * ((a + b) / 2) := by
          push_cast [pow_succ]; field_simp; ring
        rw [harg]
        have hstep := ih p hle a ((a + b) / 2)
        have hm := hmid a b
        have hcoef_nn : 0 ≤ (p : ℝ) / (2 ^ m : ℝ) := by positivity
        have hrhs : (1 - (p : ℝ) / (2 ^ m : ℝ)) * γ a +
            ((p : ℝ) / (2 ^ m : ℝ)) * ((γ a + γ b) / 2) =
            (1 - (p : ℝ) / (2 ^ (m + 1) : ℝ)) * γ a +
              ((p : ℝ) / (2 ^ (m + 1) : ℝ)) * γ b := by
          push_cast [pow_succ]; field_simp; ring
        linarith [mul_le_mul_of_nonneg_left hm hcoef_nn]
      · set q : ℕ := p - 2 ^ m
        have hqle : q ≤ 2 ^ m := by omega
        have hpq : (p : ℝ) = (q : ℝ) + (2 ^ m : ℝ) := by
          have : p = q + 2 ^ m := by omega
          exact_mod_cast this
        have harg : (1 - (p : ℝ) / (2 ^ (m + 1) : ℝ)) * a +
            ((p : ℝ) / (2 ^ (m + 1) : ℝ)) * b =
            (1 - (q : ℝ) / (2 ^ m : ℝ)) * ((a + b) / 2) + ((q : ℝ) / (2 ^ m : ℝ)) * b := by
          rw [hpq]; push_cast [pow_succ]; field_simp; ring
        rw [harg]
        have hstep := ih q hqle ((a + b) / 2) b
        have hm := hmid a b
        have hcoef_nn : 0 ≤ 1 - (q : ℝ) / (2 ^ m : ℝ) := by
          rw [sub_nonneg, div_le_one h2pos]
          exact_mod_cast hqle
        have hrhs : (1 - (q : ℝ) / (2 ^ m : ℝ)) * ((γ a + γ b) / 2) +
            ((q : ℝ) / (2 ^ m : ℝ)) * γ b =
            (1 - (p : ℝ) / (2 ^ (m + 1) : ℝ)) * γ a +
              ((p : ℝ) / (2 ^ (m + 1) : ℝ)) * γ b := by
          rw [hpq]; push_cast [pow_succ]; field_simp; ring
        linarith [mul_le_mul_of_nonneg_left hm hcoef_nn]
  refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
  have hu_eq : u = 1 - v := by linarith
  rw [hu_eq]
  let tSeq : ℕ → ℝ := fun m ↦ (Nat.floor (v * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m
  have ht_tend : Tendsto tSeq atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ m)
      (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · refine Eventually.of_forall fun m ↦ ?_
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hfl_le : (Nat.floor (v * (2 : ℝ) ^ m) : ℝ) ≤ v * (2 : ℝ) ^ m :=
        Nat.floor_le (mul_nonneg hv h2pos.le)
      have hlt_fl : v * (2 : ℝ) ^ m < (Nat.floor (v * (2 : ℝ) ^ m) : ℝ) + 1 :=
        Nat.lt_floor_add_one (v * (2 : ℝ) ^ m)
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have h1 : (v * (2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m ≤ tSeq m :=
          div_le_div_of_nonneg_right (by linarith) h2pos.le
        have h2 : (v * (2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m = v - 1 / (2 : ℝ) ^ m := by
          field_simp
        linarith
      · have h1 : tSeq m ≤ (v * (2 : ℝ) ^ m) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right hfl_le h2pos.le
        have h2 : (v * (2 : ℝ) ^ m) / (2 : ℝ) ^ m = v := by field_simp
        have h3 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m := by positivity
        linarith
    · simpa [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by positivity) (by norm_num)
  have hle_seq : ∀ m : ℕ, γ ((1 - tSeq m) * a + tSeq m * b) ≤
      (1 - tSeq m) * γ a + tSeq m * γ b := fun m ↦ by
    have hfl_le_pow : Nat.floor (v * (2 : ℝ) ^ m) ≤ 2 ^ m := by
      have hv1 : v ≤ 1 := by linarith
      have hmul : v * (2 : ℝ) ^ m ≤ ((2 ^ m : ℕ) : ℝ) := by
        push_cast; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m]
      exact Nat.floor_le_of_le hmul
    simpa [tSeq] using hdyad m (Nat.floor (v * (2 : ℝ) ^ m)) hfl_le_pow a b
  have hlhs_tend : Tendsto (fun m ↦ γ ((1 - tSeq m) * a + tSeq m * b)) atTop
      (𝓝 (γ ((1 - v) * a + v * b))) := by
    refine (hcont.tendsto _).comp ?_
    exact ((tendsto_const_nhds.sub ht_tend).mul_const a).add (ht_tend.mul_const b)
  have hrhs_tend : Tendsto (fun m ↦ (1 - tSeq m) * γ a + tSeq m * γ b) atTop
      (𝓝 ((1 - v) * γ a + v * γ b)) :=
    ((tendsto_const_nhds.sub ht_tend).mul_const (γ a)).add (ht_tend.mul_const (γ b))
  simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (.of_forall hle_seq)

/-- For a convex function `φ : ℝ → ℝ` whose asymptotic right slope `φ s / s` tends to `a₀`,
`s ↦ φ s - s * a₀` is antitone on `ℝ`. -/
private theorem antitone_sub_mul_of_convexOn_tendsto_div {φ : ℝ → ℝ} {a₀ : ℝ}
    (hconv : ConvexOn ℝ Set.univ φ)
    (hlim : Tendsto (fun s : ℝ ↦ φ s / s) atTop (𝓝 a₀)) :
    Antitone (fun s : ℝ ↦ φ s - s * a₀) := by
  intro s₁ s₂ hs
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact le_rfl
  · have hslope_le : (φ s₂ - φ s₁) / (s₂ - s₁) ≤ a₀ := by
      have hconv_le : ∀ᶠ t : ℝ in atTop,
          (φ s₂ - φ s₁) / (s₂ - s₁) ≤ (φ t - φ s₁) / (t - s₁) := by
        filter_upwards [eventually_gt_atTop s₂] with t ht
        exact hconv.secant_mono (mem_univ s₁) (mem_univ s₂) (mem_univ t)
          hlt.ne' (hlt.trans ht).ne' ht.le
      have hrhs_lim : Tendsto (fun t : ℝ ↦ (φ t - φ s₁) / (t - s₁)) atTop (𝓝 a₀) := by
        have hrew : (fun t : ℝ ↦ (φ t - φ s₁) / (t - s₁)) =ᶠ[atTop]
            fun t : ℝ ↦ (φ t / t - φ s₁ / t) / (1 - s₁ / t) := by
          filter_upwards [eventually_gt_atTop (max 0 s₁)] with t ht
          have ht0 : t ≠ 0 := (lt_of_le_of_lt (le_max_left 0 s₁) ht).ne'
          have hts : t - s₁ ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_right 0 s₁) ht).ne'
          field_simp [ht0, hts]
        rw [tendsto_congr' hrew]
        have h1 : Tendsto (fun t : ℝ ↦ φ t / t - φ s₁ / t) atTop (𝓝 (a₀ - 0)) :=
          hlim.sub (tendsto_const_nhds.div_atTop tendsto_id)
        have h2 : Tendsto (fun t : ℝ ↦ 1 - s₁ / t) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
        have h3 : Tendsto (fun t : ℝ ↦ (φ t / t - φ s₁ / t) / (1 - s₁ / t)) atTop
            (𝓝 ((a₀ - 0) / (1 - 0))) := h1.div h2 (by norm_num)
        simpa only [sub_zero, div_one] using h3
      exact ge_of_tendsto hrhs_lim hconv_le
    have hpos : 0 < s₂ - s₁ := sub_pos.mpr hlt
    have hmul := (div_le_iff₀ hpos).mp hslope_le
    linarith

/-- **Kirchheim--Kristensen convex-at-zero theorem for separately convex positively 1-homogeneous
functions**: every globally Lipschitz, positively 1-homogeneous, separately convex function on
`Fin N → ℝ` admits a linear minorant. -/
theorem exists_linear_le_of_separately_convex_posHom :
    ∀ {N : ℕ} {g : (Fin N → ℝ) → ℝ},
      (∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Fin N → ℝ, |g x - g y| ≤ L * ‖x - y‖) →
      (∀ (t : ℝ), 0 ≤ t → ∀ x : Fin N → ℝ, g (t • x) = t * g x) →
      (∀ (i : Fin N) (x : Fin N → ℝ),
        ConvexOn ℝ Set.univ (fun s : ℝ ↦ g (Function.update x i s))) →
      ∃ ℓ : (Fin N → ℝ) →ₗ[ℝ] ℝ, ∀ x : Fin N → ℝ, ℓ x ≤ g x
  | 0, g, _, hHom, _ => by
    refine ⟨0, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    have h0 : g 0 = 0 := by simpa using hHom 0 le_rfl 0
    rw [hx, map_zero, h0]
  | N + 1, g, ⟨L, hL0, hLip⟩, hHom, hSep => by
    let fc (s : ℝ) (y : Fin N → ℝ) : Fin (N + 1) → ℝ := Fin.cons s y
    let a₀ : ℝ := g (fc 1 0)
    have hnorm_cons_zero (y : Fin N → ℝ) : ‖fc 0 y‖ = ‖y‖ := by
      rw [Pi.norm_def, Pi.norm_def]
      congr 1
      simp only [Fin.univ_succ, Finset.sup_cons, Finset.sup_map, fc, Fin.cons_zero, nnNorm_zero]
      rw [max_eq_right zero_le]
      congr 1
    have hphi_conv (y : Fin N → ℝ) :
        ConvexOn ℝ Set.univ (fun s : ℝ ↦ g (fc s y)) := by
      have hupd : (fun s : ℝ ↦ g (fc s y)) =
          fun s : ℝ ↦ g (Function.update (fc 0 y) 0 s) := by
        funext s; congr 1; ext j
        refine Fin.cases ?_ ?_ j <;> simp [fc]
      rw [hupd]
      exact hSep 0 (fc 0 y)
    have hphi_sub_bound (y : Fin N → ℝ) {s : ℝ} (hs : 0 < s) :
        |g (fc s y) - s * a₀| ≤ L * ‖y‖ := by
      have hscale : fc s y = s • fc 1 (s⁻¹ • y) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp [fc, hs.ne']
      have hdiff : g (fc s y) - s * a₀ = s * (g (fc 1 (s⁻¹ • y)) - g (fc 1 0)) := by
        rw [hscale, hHom s hs.le, mul_sub]
      rw [hdiff, abs_mul, abs_of_pos hs]
      have hsub_eq : fc 1 (s⁻¹ • y) - fc 1 0 = fc 0 (s⁻¹ • y) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp [fc]
      calc s * |g (fc 1 (s⁻¹ • y)) - g (fc 1 0)|
          ≤ s * (L * ‖fc 1 (s⁻¹ • y) - fc 1 0‖) :=
            mul_le_mul_of_nonneg_left (hLip _ _) hs.le
        _ = s * (L * ‖s⁻¹ • y‖) := by rw [hsub_eq, hnorm_cons_zero]
        _ = L * ‖y‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
            field_simp [hs.ne']
    have hphi_div_lim (y : Fin N → ℝ) :
        Tendsto (fun s : ℝ ↦ g (fc s y) / s) atTop (𝓝 a₀) := by
      have hbd : ∀ᶠ s : ℝ in atTop, ‖g (fc s y) / s - a₀‖ ≤ (L * ‖y‖) / s := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [Real.norm_eq_abs]
        have hrew : g (fc s y) / s - a₀ = (g (fc s y) - s * a₀) / s := by
          field_simp [hs.ne']
        rw [hrew, abs_div, abs_of_pos hs]
        exact div_le_div_of_nonneg_right (hphi_sub_bound y hs) hs.le
      have h0 : Tendsto (fun s : ℝ ↦ (L * ‖y‖) / s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
        hbd h0)
    have hphi_anti (y : Fin N → ℝ) : Antitone (fun s : ℝ ↦ g (fc s y) - s * a₀) :=
      antitone_sub_mul_of_convexOn_tendsto_div (hphi_conv y) (hphi_div_lim y)
    have hphi_bdd (y : Fin N → ℝ) :
        BddBelow (Set.range fun s : ℝ ↦ g (fc s y) - s * a₀) := by
      refine ⟨-(L * ‖y‖), ?_⟩
      rintro _ ⟨s, rfl⟩
      by_cases hs : 0 < s
      · linarith [(abs_le.mp (hphi_sub_bound y hs)).1]
      · have hle1 : g (fc 1 y) - 1 * a₀ ≤ g (fc s y) - s * a₀ :=
          hphi_anti y (by linarith)
        linarith [(abs_le.mp (hphi_sub_bound y zero_lt_one)).1]
    let h : (Fin N → ℝ) → ℝ := fun y ↦ ⨅ s : ℝ, (g (fc s y) - s * a₀)
    have hh_lim (y : Fin N → ℝ) :
        Tendsto (fun s : ℝ ↦ g (fc s y) - s * a₀) atTop (𝓝 (h y)) :=
      tendsto_atTop_ciInf (hphi_anti y) (hphi_bdd y)
    have hh_le (y : Fin N → ℝ) (s : ℝ) : h y ≤ g (fc s y) - s * a₀ :=
      ciInf_le (hphi_bdd y) s
    have hh_Lip : ∃ L' : ℝ, 0 ≤ L' ∧ ∀ y₁ y₂ : Fin N → ℝ, |h y₁ - h y₂| ≤ L' * ‖y₁ - y₂‖ := by
      refine ⟨L, hL0, fun y₁ y₂ ↦ ?_⟩
      have hsub_lim : Tendsto (fun s : ℝ ↦ |(g (fc s y₁) - s * a₀) -
          (g (fc s y₂) - s * a₀)|) atTop (𝓝 |h y₁ - h y₂|) :=
        ((hh_lim y₁).sub (hh_lim y₂)).abs
      refine le_of_tendsto hsub_lim (.of_forall fun s ↦ ?_)
      have hcancel : (g (fc s y₁) - s * a₀) - (g (fc s y₂) - s * a₀) =
          g (fc s y₁) - g (fc s y₂) := by ring
      rw [hcancel]
      have hdiff : fc s y₁ - fc s y₂ = fc 0 (y₁ - y₂) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp [fc]
      calc |g (fc s y₁) - g (fc s y₂)|
          ≤ L * ‖fc s y₁ - fc s y₂‖ := hLip _ _
        _ = L * ‖y₁ - y₂‖ := by rw [hdiff, hnorm_cons_zero]
    have hh_Hom : ∀ (t : ℝ), 0 ≤ t → ∀ y : Fin N → ℝ, h (t • y) = t * h y := by
      intro t ht y
      rcases eq_or_lt_of_le ht with rfl | htpos
      · have h0 : ∀ s : ℝ, 0 < s → g (fc s 0) - s * a₀ = 0 := fun s hs ↦ by
          have hsc : fc s 0 = s • fc 1 0 := by
            ext j; refine Fin.cases ?_ ?_ j <;> simp [fc]
          rw [hsc, hHom s hs.le]; ring
        have hzero : Tendsto (fun s : ℝ ↦ g (fc s 0) - s * a₀) atTop (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
            exact (h0 s hs).symm)
        simpa using tendsto_nhds_unique (hh_lim 0) hzero
      · have hcomp : Tendsto (fun s : ℝ ↦ g (fc (t * s) (t • y)) - (t * s) * a₀)
            atTop (𝓝 (h (t • y))) :=
          (hh_lim (t • y)).comp (tendsto_id.const_mul_atTop htpos)
        have heq : (fun s : ℝ ↦ g (fc (t * s) (t • y)) - (t * s) * a₀) =
            fun s : ℝ ↦ t * (g (fc s y) - s * a₀) := by
          funext s
          have hsc : fc (t * s) (t • y) = t • fc s y := by
            ext j; refine Fin.cases ?_ ?_ j <;> simp [fc]
          rw [hsc, hHom t ht]; ring
        rw [heq] at hcomp
        exact tendsto_nhds_unique hcomp ((hh_lim y).const_mul t)
    have hh_Sep : ∀ (j : Fin N) (y : Fin N → ℝ),
        ConvexOn ℝ Set.univ (fun r : ℝ ↦ h (Function.update y j r)) := by
      intro j y
      refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
      have hconv_s : ∀ s : ℝ,
          g (fc s (Function.update y j (u * a + v * b))) - s * a₀ ≤
            u * (g (fc s (Function.update y j a)) - s * a₀) +
              v * (g (fc s (Function.update y j b)) - s * a₀) := fun s ↦ by
        have h1 := (hSep j.succ (fc s y)).2 (mem_univ a) (mem_univ b) hu hv huv
        have hupd (r : ℝ) :
            Function.update (fc s y) j.succ r = fc s (Function.update y j r) := by
          ext i
          refine Fin.cases ?_ (fun k ↦ ?_) i
          · simp [fc, Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · by_cases hkj : k = j
            · subst hkj; simp [fc]
            · simp [fc, hkj, Fin.succ_inj]
        simp only [smul_eq_mul, hupd] at h1
        linarith [show u * (s * a₀) + v * (s * a₀) = s * a₀ by linear_combination (s * a₀) * huv]
      have hlhs := hh_lim (Function.update y j (u * a + v * b))
      have hrhs := ((hh_lim (Function.update y j a)).const_mul u).add
        ((hh_lim (Function.update y j b)).const_mul v)
      simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto hlhs hrhs (.of_forall hconv_s)
    obtain ⟨ℓ', hℓ'⟩ := exists_linear_le_of_separately_convex_posHom hh_Lip hh_Hom hh_Sep
    let ℓ : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ a₀ * x 0 + ℓ' (fun j ↦ x j.succ)
        map_add' := fun x y ↦ by
          have hadd : (fun j : Fin N ↦ (x + y) j.succ) =
              (fun j ↦ x j.succ) + (fun j ↦ y j.succ) := rfl
          simp only [Pi.add_apply]
          rw [show (fun j : Fin N ↦ x j.succ + y j.succ) =
              (fun j ↦ x j.succ) + (fun j ↦ y j.succ) from rfl, map_add]
          ring
        map_smul' := fun r x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have htail : (fun j : Fin N ↦ r * x j.succ) = r • (fun j : Fin N ↦ x j.succ) := rfl
          rw [htail, map_smul, smul_eq_mul]; ring }
    refine ⟨ℓ, fun x ↦ ?_⟩
    have hx_eq : fc (x 0) (fun j : Fin N ↦ x j.succ) = x := Fin.cons_self_tail x
    have h1 : ℓ' (fun j : Fin N ↦ x j.succ) ≤ h (fun j : Fin N ↦ x j.succ) := hℓ' _
    have h2 : h (fun j : Fin N ↦ x j.succ) ≤ g (fc (x 0) (fun j ↦ x j.succ)) - x 0 * a₀ :=
      hh_le _ (x 0)
    rw [hx_eq] at h2
    change a₀ * x 0 + ℓ' (fun j : Fin N ↦ x j.succ) ≤ g x
    linarith

/-- Every globally Lipschitz, even, positively 1-homogeneous, separately convex function on
`Fin N → ℝ` is nonnegative everywhere. -/
theorem nonneg_of_even_separately_convex_posHom {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    (hLip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Fin N → ℝ, |g x - g y| ≤ L * ‖x - y‖)
    (hHom : ∀ (t : ℝ), 0 ≤ t → ∀ x : Fin N → ℝ, g (t • x) = t * g x)
    (hEven : ∀ x : Fin N → ℝ, g (-x) = g x)
    (hSep : ∀ (i : Fin N) (x : Fin N → ℝ),
      ConvexOn ℝ Set.univ (fun s : ℝ ↦ g (Function.update x i s))) :
    ∀ x : Fin N → ℝ, 0 ≤ g x := by
  obtain ⟨ℓ, hℓ⟩ := exists_linear_le_of_separately_convex_posHom hLip hHom hSep
  intro x
  have h1 := hℓ x
  have h2 := hℓ (-x)
  rw [map_neg, hEven] at h2
  linarith

end SeparatelyConvex

/-! ### Section 2: Smooth Anti-Periodic Sawtooth Antiderivatives and Periodic Averaging -/

section PeriodicSawtooth

/-- Construction of a smooth, `1/2`-anti-periodic approximation `w₀` to the unit square wave and
its `k`-th smooth `1/2`-anti-periodic (hence `1`-periodic and bounded) antiderivative `w_k`. -/
theorem exists_smooth_periodic_antideriv_sawtooth {δ : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∃ (w : ℕ → ℝ → ℝ),
      (∀ m, ContDiff ℝ ∞ (w m)) ∧
      (∀ m t, w m (t + 1 / 2) = -w m t) ∧
      (∀ m, deriv (w (m + 1)) = w m) ∧
      (∀ m, iteratedDeriv m (w m) = w 0) ∧
      (∀ t, |w 0 t| ≤ 1) ∧
      (∀ t ∈ Set.Icc δ (1 / 2 - δ), w 0 t = 1) ∧
      (∀ t ∈ Set.Icc (1 / 2 + δ) (1 - δ), w 0 t = -1) := by
  let b : ContDiffBump (1 / 4 : ℝ) :=
    { rIn := 1 / 4 - δ
      rOut := 1 / 4 - δ / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let w0 : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ ⌊2 * t⌋ * b (t - (⌊2 * t⌋ : ℝ) / 2)
  have hb_zero_of_lt {u : ℝ} (hu : u < δ / 2) : b u = 0 := by
    apply b.zero_of_le_dist
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    change 1 / 4 - δ / 2 ≤ -(u - 1 / 4)
    linarith
  have hb_zero_of_gt {u : ℝ} (hu : 1 / 2 - δ / 2 < u) : b u = 0 := by
    apply b.zero_of_le_dist
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    change 1 / 4 - δ / 2 ≤ u - 1 / 4
    linarith
  have hw0_anti : ∀ t : ℝ, w0 (t + 1 / 2) = -w0 t := fun t ↦ by
    have hfl : ⌊2 * (t + 1 / 2)⌋ = ⌊2 * t⌋ + 1 := by
      have : 2 * (t + 1 / 2) = 2 * t + 1 := by ring
      rw [this, Int.floor_add_one]
    simp only [w0, hfl, zpow_add_one₀ (show (-1 : ℝ) ≠ 0 by norm_num), Int.cast_add, Int.cast_one]
    have harg : t + 1 / 2 - ((⌊2 * t⌋ : ℝ) + 1) / 2 = t - (⌊2 * t⌋ : ℝ) / 2 := by ring
    rw [harg]; ring
  have hw0_abs : ∀ t : ℝ, |w0 t| ≤ 1 := fun t ↦ by
    simp only [w0, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_nonneg b.nonneg]
    exact b.le_one
  have hw0_pos : ∀ t ∈ Set.Icc δ (1 / 2 - δ), w0 t = 1 := fun t ht ↦ by
    have hfl : ⌊2 * t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [w0, hfl, zpow_zero, Int.cast_zero, zero_div, sub_zero, one_mul]
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(1 / 4 - δ) ≤ t - 1 / 4 ∧ t - 1 / 4 ≤ 1 / 4 - δ
    constructor <;> linarith [ht.1, ht.2]
  have hw0_neg : ∀ t ∈ Set.Icc (1 / 2 + δ) (1 - δ), w0 t = -1 := fun t ht ↦ by
    have hsub : t - 1 / 2 ∈ Set.Icc δ (1 / 2 - δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hw0_anti (t - 1 / 2)
    have harg : t - 1 / 2 + 1 / 2 = t := by ring
    rw [harg, hw0_pos (t - 1 / 2) hsub] at h1
    exact h1
  have hw0_cd : ContDiff ℝ ∞ w0 := by
    rw [contDiff_iff_contDiffAt]
    intro t₀
    set m : ℤ := ⌊2 * t₀⌋
    have hm_le : (m : ℝ) ≤ 2 * t₀ := Int.floor_le (2 * t₀)
    have hm_lt : 2 * t₀ < (m : ℝ) + 1 := Int.lt_floor_add_one (2 * t₀)
    by_cases hnear : t₀ - (m : ℝ) / 2 < δ / 2
    · have hmem : t₀ ∈ Set.Ioo ((m : ℝ) / 2 - δ / 2) ((m : ℝ) / 2 + δ / 2) :=
        ⟨by linarith, by linarith⟩
      have hzero : w0 =ᶠ[𝓝 t₀] (0 : ℝ → ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
        by_cases hge : (m : ℝ) / 2 ≤ t
        · have hfl : ⌊2 * t⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith [ht.2]⟩
          simp only [w0, hfl, Pi.zero_apply, mul_eq_zero]
          exact Or.inr (hb_zero_of_lt (by linarith [ht.2]))
        · have hfl : ⌊2 * t⌋ = m - 1 := Int.floor_eq_iff.mpr
            ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
          simp only [w0, hfl, Pi.zero_apply, mul_eq_zero]
          refine Or.inr (hb_zero_of_gt ?_)
          push_cast; linarith [ht.1]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
    · have hmem : t₀ ∈ Set.Ioo ((m : ℝ) / 2) (((m : ℝ) + 1) / 2) :=
        ⟨by linarith, by linarith⟩
      have hloc : w0 =ᶠ[𝓝 t₀] fun t ↦ (-1 : ℝ) ^ m * b (t - (m : ℝ) / 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
        have hfl : ⌊2 * t⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp only [w0, hfl]
      have hcd_loc : ContDiffAt ℝ ∞ (fun t ↦ (-1 : ℝ) ^ m * b (t - (m : ℝ) / 2)) t₀ :=
        contDiffAt_const.mul (b.contDiff.contDiffAt.comp t₀ (contDiffAt_id.sub contDiffAt_const))
      exact hcd_loc.congr_of_eventuallyEq hloc
  let w : ℕ → ℝ → ℝ :=
    Nat.rec w0 (fun _ prev t ↦ (∫ s in (0 : ℝ)..t, prev s) -
      (1 / 2) * (∫ s in (0 : ℝ)..(1 / 2 : ℝ), prev s))
  have hw_step (m : ℕ) (t : ℝ) :
      w (m + 1) t = (∫ s in (0 : ℝ)..t, w m s) -
        (1 / 2) * (∫ s in (0 : ℝ)..(1 / 2 : ℝ), w m s) := rfl
  have hw_cd_anti : ∀ m, ContDiff ℝ ∞ (w m) ∧ ∀ t, w m (t + 1 / 2) = -w m t := by
    intro m
    induction m with
    | zero => exact ⟨hw0_cd, hw0_anti⟩
    | succ m ih =>
      obtain ⟨hcd, hanti⟩ := ih
      have hcont : Continuous (w m) := hcd.continuous
      have hderiv : ∀ t : ℝ, HasDerivAt (w (m + 1)) (w m t) t := fun t ↦ by
        have h1 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, w m s) (w m t) t :=
          intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
            (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
        exact h1.sub_const ((1 / 2) * ∫ s in (0 : ℝ)..(1 / 2 : ℝ), w m s)
      have hderiv_eq : deriv (w (m + 1)) = w m := funext fun t ↦ (hderiv t).deriv
      have hcd' : ContDiff ℝ ∞ (w (m + 1)) :=
        contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hderiv t).differentiableAt, hderiv_eq ▸ hcd⟩
      have hanti' : ∀ t : ℝ, w (m + 1) (t + 1 / 2) = -w (m + 1) t := fun t ↦ by
        have hsplit : (∫ s in (0 : ℝ)..(t + 1 / 2), w m s) =
            (∫ s in (0 : ℝ)..(1 / 2 : ℝ), w m s) + ∫ s in (1 / 2 : ℝ)..(t + 1 / 2), w m s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
        have hshift : (∫ s in (1 / 2 : ℝ)..(t + 1 / 2), w m s) =
            -(∫ s in (0 : ℝ)..t, w m s) := by
          have h1 := intervalIntegral.integral_comp_add_right (f := w m)
            (1 / 2 : ℝ) (a := 0) (b := t)
          simp only [zero_add] at h1
          rw [← h1]
          simp_rw [hanti]
          exact intervalIntegral.integral_neg
        have hsum : w (m + 1) (t + 1 / 2) + w (m + 1) t = 0 := by
          rw [hw_step, hw_step, hsplit, hshift]; ring
        linarith
      exact ⟨hcd', hanti'⟩
  have hw_deriv : ∀ m, deriv (w (m + 1)) = w m := fun m ↦ by
    have hcont : Continuous (w m) := (hw_cd_anti m).1.continuous
    funext t
    have h1 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, w m s) (w m t) t :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
    exact (h1.sub_const ((1 / 2) * ∫ s in (0 : ℝ)..(1 / 2 : ℝ), w m s)).deriv
  have hw_iter : ∀ m, iteratedDeriv m (w m) = w 0 := by
    intro m
    induction m with
    | zero => simp [w]
    | succ m ih =>
      rw [iteratedDeriv_succ', hw_deriv m, ih]
  exact ⟨w, fun m ↦ (hw_cd_anti m).1, fun m ↦ (hw_cd_anti m).2, hw_deriv, hw_iter,
    hw0_abs, hw0_pos, hw0_neg⟩

/-- Every continuous `1`-periodic function on `ℝ` is globally bounded. -/
theorem exists_bound_of_continuous_periodic {F : ℝ → ℝ} (hcont : Continuous F)
    (hper : Function.Periodic F 1) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |F t| ≤ B := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun t ↦ ?_⟩
  have hmem : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hper_eq : F t = F (Int.fract t) := by
    have ht : t = Int.fract t + (⌊t⌋ : ℝ) * 1 := by rw [Int.fract]; ring
    conv_lhs => rw [ht]
    exact hper.int_mul ⌊t⌋ (Int.fract t)
  rw [hper_eq]
  exact (Real.norm_eq_abs _ ▸ hM (Int.fract t) hmem).trans (le_max_left M 0)

/-- Quantitative 1D periodic averaging bound uniform in the phase shift `c : ℝ`: if `F : ℝ → ℝ`
is continuous, `1`-periodic, and satisfies `|F t| ≤ B`, then for any `a ≤ b`, `α ≠ 0`, `N ≥ 1`,
and `c : ℝ`, `|(∫ t in a..b, F (N * α * t + c)) - (b - a) * ∫ u in 0..1, F u| ≤ (2 * B / |α|) / N`.
-/
theorem abs_intervalIntegral_periodic_mul_sub_le {F : ℝ → ℝ} (hcont : Continuous F)
    (hper : Function.Periodic F 1) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ t : ℝ, |F t| ≤ B)
    {a b : ℝ} (hab : a ≤ b) {α : ℝ} (hα : α ≠ 0) {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    |(∫ t in a..b, F ((N : ℝ) * α * t + c)) - (b - a) * ∫ u in (0 : ℝ)..1, F u| ≤
      (2 * B / |α|) / (N : ℝ) := by
  have hint_shift (p : ℝ) (m : ℕ) :
      (∫ u in p..(p + (m : ℝ)), F u) = (m : ℝ) * ∫ u in (0 : ℝ)..1, F u := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : (∫ u in p..(p + ((m + 1 : ℕ) : ℝ)), F u) =
          (∫ u in p..(p + (m : ℝ)), F u) + ∫ u in (p + (m : ℝ))..(p + (m : ℝ) + 1), F u := by
        have hadd : p + ((m + 1 : ℕ) : ℝ) = p + (m : ℝ) + 1 := by push_cast; ring
        rw [hadd]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
      rw [hsplit, ih, hper.intervalIntegral_add_eq (p + (m : ℝ)) 0, zero_add]
      push_cast; ring
  have hint_len_bound (p L : ℝ) (hL : 0 ≤ L) :
      |(∫ u in p..(p + L), F u) - L * ∫ u in (0 : ℝ)..1, F u| ≤ 2 * B := by
    set m : ℕ := Nat.floor L
    have hm_le : (m : ℝ) ≤ L := Nat.floor_le hL
    have hL_lt : L < (m : ℝ) + 1 := Nat.lt_floor_add_one L
    have hsplit : (∫ u in p..(p + L), F u) =
        (∫ u in p..(p + (m : ℝ)), F u) + ∫ u in (p + (m : ℝ))..(p + L), F u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    rw [hsplit, hint_shift p m]
    have hrem : |∫ u in (p + (m : ℝ))..(p + L), F u| ≤ B := by
      calc |∫ u in (p + (m : ℝ))..(p + L), F u|
          = ‖∫ u in (p + (m : ℝ))..(p + L), F u‖ := (Real.norm_eq_abs _).symm
        _ ≤ B * |(p + L) - (p + (m : ℝ))| :=
            intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ ↦ hB x)
        _ ≤ B * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hB0
            rw [show (p + L) - (p + (m : ℝ)) = L - (m : ℝ) by ring, abs_of_nonneg (by linarith)]
            linarith
        _ = B := mul_one B
    have havg : |∫ u in (0 : ℝ)..1, F u| ≤ B := by
      calc |∫ u in (0 : ℝ)..1, F u|
          = ‖∫ u in (0 : ℝ)..1, F u‖ := (Real.norm_eq_abs _).symm
        _ ≤ B * |(1 : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ ↦ hB x)
        _ = B := by norm_num
    have hdiff : ((m : ℝ) * (∫ u in (0 : ℝ)..1, F u) + ∫ u in (p + (m : ℝ))..(p + L), F u) -
        L * (∫ u in (0 : ℝ)..1, F u) =
        (∫ u in (p + (m : ℝ))..(p + L), F u) - (L - (m : ℝ)) * ∫ u in (0 : ℝ)..1, F u := by ring
    rw [hdiff]
    calc |(∫ u in (p + (m : ℝ))..(p + L), F u) - (L - (m : ℝ)) * ∫ u in (0 : ℝ)..1, F u|
        ≤ |∫ u in (p + (m : ℝ))..(p + L), F u| + |(L - (m : ℝ)) * ∫ u in (0 : ℝ)..1, F u| :=
          abs_sub _ _
      _ ≤ B + 1 * B := by
          gcongr
          rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul (by linarith) havg (abs_nonneg _) zero_le_one
      _ = 2 * B := by ring
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNa : (N : ℝ) * α ≠ 0 := mul_ne_zero hNpos.ne' hα
  have hchg : (∫ t in a..b, F ((N : ℝ) * α * t + c)) =
      ((N : ℝ) * α)⁻¹ * ∫ u in ((N : ℝ) * α * a + c)..((N : ℝ) * α * b + c), F u := by
    have h1 := intervalIntegral.integral_comp_mul_add (f := F) (a := a) (b := b) hNa c
    simpa only [smul_eq_mul] using h1
  rw [hchg]
  by_cases hαpos : 0 < α
  · set p : ℝ := (N : ℝ) * α * a + c
    set L : ℝ := (N : ℝ) * α * (b - a)
    have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg hNpos.le hαpos.le) (sub_nonneg.mpr hab)
    have hend : (N : ℝ) * α * b + c = p + L := by simp only [p, L]; ring
    rw [hend]
    have hfac : ((N : ℝ) * α)⁻¹ * (∫ u in p..(p + L), F u) -
        (b - a) * ∫ u in (0 : ℝ)..1, F u =
        ((N : ℝ) * α)⁻¹ * ((∫ u in p..(p + L), F u) - L * ∫ u in (0 : ℝ)..1, F u) := by
      simp only [L]; field_simp [hNa]
    rw [hfac, abs_mul, abs_inv, abs_of_pos (mul_pos hNpos hαpos)]
    calc ((N : ℝ) * α)⁻¹ * |(∫ u in p..(p + L), F u) - L * ∫ u in (0 : ℝ)..1, F u|
        ≤ ((N : ℝ) * α)⁻¹ * (2 * B) :=
          mul_le_mul_of_nonneg_left (hint_len_bound p L hL0) (by positivity)
      _ = (2 * B / |α|) / (N : ℝ) := by
          rw [abs_of_pos hαpos]; field_simp [hNpos.ne', hαpos.ne']
  · have hαneg : α < 0 := lt_of_le_of_ne (not_lt.mp hαpos) hα
    set p : ℝ := (N : ℝ) * α * b + c
    set L : ℝ := (N : ℝ) * (-α) * (b - a)
    have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg hNpos.le (neg_nonneg.mpr hαneg.le))
      (sub_nonneg.mpr hab)
    have hend : (N : ℝ) * α * a + c = p + L := by simp only [p, L]; ring
    rw [intervalIntegral.integral_symm, hend]
    have hfac : ((N : ℝ) * α)⁻¹ * (-(∫ u in p..(p + L), F u)) -
        (b - a) * ∫ u in (0 : ℝ)..1, F u =
        ((N : ℝ) * (-α))⁻¹ * ((∫ u in p..(p + L), F u) - L * ∫ u in (0 : ℝ)..1, F u) := by
      simp only [L]; field_simp [hNa]; ring
    rw [hfac, abs_mul, abs_inv, abs_of_pos (mul_pos hNpos (neg_pos.mpr hαneg))]
    calc ((N : ℝ) * (-α))⁻¹ * |(∫ u in p..(p + L), F u) - L * ∫ u in (0 : ℝ)..1, F u|
        ≤ ((N : ℝ) * (-α))⁻¹ * (2 * B) :=
          mul_le_mul_of_nonneg_left (hint_len_bound p L hL0)
            (inv_nonneg.mpr (mul_pos hNpos (neg_pos.mpr hαneg)).le)
      _ = (2 * B / |α|) / (N : ℝ) := by
          rw [abs_of_neg hαneg]; field_simp [hNpos.ne', hαneg.ne]

/-- 1D periodic averaging lemma: for any continuous `1`-periodic function `F : ℝ → ℝ`, `a ≤ b`,
`α ≠ 0`, and `c : ℝ`, `∫ t in a..b, F (N * α * t + c)` converges to `(b - a) * ∫ u in 0..1, F u`
as `N → ∞`. -/
theorem tendsto_intervalIntegral_periodic_mul {F : ℝ → ℝ} (hcont : Continuous F)
    (hper : Function.Periodic F 1) {a b : ℝ} (hab : a ≤ b) {α : ℝ} (hα : α ≠ 0) (c : ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ t in a..b, F ((N : ℝ) * α * t + c)) atTop
      (𝓝 ((b - a) * ∫ u in (0 : ℝ)..1, F u)) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_of_continuous_periodic hcont hper
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (g := fun N : ℕ ↦ (2 * B / |α|) / (N : ℝ))
    (.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  simpa only [Real.norm_eq_abs] using
    abs_intervalIntegral_periodic_mul_sub_le hcont hper hB0 hB hab hα hN c

end PeriodicSawtooth

/-! ### Section 3: Measurable Bounded Linear Factorization Selection -/

section MeasurableSelection

/-- Continuous regularized inverse `(A A* + ε I)⁻¹` on a finite-dimensional Euclidean space. -/
private def tikhonovRegInv {dE dW : ℕ} (ε : ℝ)
    (A : EuclideanSpace ℝ (Fin dE) →L[ℝ] EuclideanSpace ℝ (Fin dW)) :
    EuclideanSpace ℝ (Fin dW) →L[ℝ] EuclideanSpace ℝ (Fin dW) :=
  let b := EuclideanSpace.basisFun (Fin dW) ℝ
  let P : EuclideanSpace ℝ (Fin dW) →L[ℝ] EuclideanSpace ℝ (Fin dW) :=
    A.comp A.adjoint + ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dW))
  let M : Matrix (Fin dW) (Fin dW) ℝ := LinearMap.toMatrix b.toBasis b.toBasis P.toLinearMap
  let Minv : Matrix (Fin dW) (Fin dW) ℝ := M.det⁻¹ • M.adjugate
  (Matrix.toLin b.toBasis b.toBasis Minv).toContinuousLinearMap

private theorem tikhonovRegInv_isRightInv {dE dW : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A : EuclideanSpace ℝ (Fin dE) →L[ℝ] EuclideanSpace ℝ (Fin dW)) :
    (A.comp A.adjoint + ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dW))).comp
      (tikhonovRegInv ε A) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dW)) := by
  let b := EuclideanSpace.basisFun (Fin dW) ℝ
  let P : EuclideanSpace ℝ (Fin dW) →L[ℝ] EuclideanSpace ℝ (Fin dW) :=
    A.comp A.adjoint + ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dW))
  let M : Matrix (Fin dW) (Fin dW) ℝ := LinearMap.toMatrix b.toBasis b.toBasis P.toLinearMap
  have hP_inj : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hip : ⟪P w, w⟫_ℝ = 0 := by rw [hw, inner_zero_left]
    have hcalc : ⟪P w, w⟫_ℝ = ‖A.adjoint w‖ ^ 2 + ε * ‖w‖ ^ 2 := by
      have h1 : ⟪A (A.adjoint w), w⟫_ℝ = ‖A.adjoint w‖ ^ 2 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      have hPw_eq : P w = A (A.adjoint w) + ε • w := rfl
      rw [hPw_eq, inner_add_left, inner_smul_left, h1, real_inner_self_eq_norm_sq]
      simp
    rw [hcalc] at hip
    have hsq : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖A.adjoint w‖, sq_nonneg ‖w‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let w : EuclideanSpace ℝ (Fin dW) := b.toBasis.equivFun.symm v
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv_ne (by
      have h := congrArg b.toBasis.equivFun hw0
      simp only [w, LinearEquiv.apply_symm_apply, map_zero] at h
      exact h)
    have hPw : P w = 0 := by
      apply b.toBasis.equivFun.injective
      rw [map_zero]
      ext i
      have hw_sum : w = ∑ j : Fin dW, v j • b.toBasis j := by
        simp [w]
      rw [hw_sum, map_sum, map_sum, Finset.sum_apply]
      have hterm (j : Fin dW) :
          b.toBasis.equivFun (P (v j • b.toBasis j)) i = M i j * v j := by
        rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
          b.toBasis.equivFun_apply]
        simp [M, LinearMap.toMatrix_apply]
      simp_rw [hterm]
      exact congrFun hv_zero i
    exact hw_ne (hP_inj (hPw.trans (map_zero P).symm))
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hmul : M * (M.det⁻¹ • M.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hM_det_ne, one_smul]
  have hlin : P.toLinearMap.comp (Matrix.toLin b.toBasis b.toBasis (M.det⁻¹ • M.adjugate)) =
      LinearMap.id := by
    apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
    rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, LinearMap.toMatrix_toLin,
      LinearMap.toMatrix_id]
    exact hmul
  exact LinearMap.congr_fun hlin w

private theorem continuous_tikhonovRegInv {dE dW : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous (tikhonovRegInv (dE := dE) (dW := dW) ε) := by
  let b := EuclideanSpace.basisFun (Fin dW) ℝ
  let P_fn : (EuclideanSpace ℝ (Fin dE) →L[ℝ] EuclideanSpace ℝ (Fin dW)) →
      (EuclideanSpace ℝ (Fin dW) →L[ℝ] EuclideanSpace ℝ (Fin dW)) :=
    fun A ↦ A.comp A.adjoint + ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dW))
  have hP_cont : Continuous P_fn := by
    have hadj : Continuous (fun A : EuclideanSpace ℝ (Fin dE) →L[ℝ] EuclideanSpace ℝ (Fin dW) ↦
        A.adjoint) := ContinuousLinearMap.adjoint.continuous
    have hcomp : Continuous (fun p : (EuclideanSpace ℝ (Fin dE) →L[ℝ] EuclideanSpace ℝ (Fin dW)) ×
        (EuclideanSpace ℝ (Fin dW) →L[ℝ] EuclideanSpace ℝ (Fin dE)) ↦ p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin dW)) (EuclideanSpace ℝ (Fin dE))
        (EuclideanSpace ℝ (Fin dW))).continuous₂
    exact (hcomp.comp (continuous_id.prodMk hadj)).add continuous_const
  let M_fn : (EuclideanSpace ℝ (Fin dE) →L[ℝ] EuclideanSpace ℝ (Fin dW)) →
      Matrix (Fin dW) (Fin dW) ℝ :=
    fun A ↦ LinearMap.toMatrix b.toBasis b.toBasis (P_fn A).toLinearMap
  have hM_entry (i j : Fin dW) : Continuous (fun A ↦ M_fn A i j) := by
    have heq : (fun A ↦ M_fn A i j) = fun A ↦ ⟪b i, P_fn A (b j)⟫_ℝ := funext fun A ↦ by
      simp [M_fn, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
    rw [heq]
    exact continuous_const.inner ((ContinuousLinearMap.apply ℝ _ (b j)).continuous.comp hP_cont)
  have hdet_cont : Continuous (fun A ↦ (M_fn A).det) := by
    simp_rw [Matrix.det_apply]
    fun_prop (disch := assumption)
  have hdet_ne : ∀ A, (M_fn A).det ≠ 0 := fun A ↦ by
    intro h0
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let w : EuclideanSpace ℝ (Fin dW) := b.toBasis.equivFun.symm v
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv_ne (by
      have h := congrArg b.toBasis.equivFun hw0
      simp only [w, LinearEquiv.apply_symm_apply, map_zero] at h
      exact h)
    have hPw : P_fn A w = 0 := by
      apply b.toBasis.equivFun.injective
      rw [map_zero]
      ext i
      have hw_sum : w = ∑ j : Fin dW, v j • b.toBasis j := by
        simp [w]
      rw [hw_sum, map_sum, map_sum, Finset.sum_apply]
      have hterm (j : Fin dW) :
          b.toBasis.equivFun (P_fn A (v j • b.toBasis j)) i = M_fn A i j * v j := by
        rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
          b.toBasis.equivFun_apply]
        simp [M_fn, LinearMap.toMatrix_apply]
      simp_rw [hterm]
      exact congrFun hv_zero i
    have hip : ⟪P_fn A w, w⟫_ℝ = 0 := by rw [hPw, inner_zero_left]
    have hcalc : ⟪P_fn A w, w⟫_ℝ = ‖A.adjoint w‖ ^ 2 + ε * ‖w‖ ^ 2 := by
      have h1 : ⟪A (A.adjoint w), w⟫_ℝ = ‖A.adjoint w‖ ^ 2 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      have hPw_eq : P_fn A w = A (A.adjoint w) + ε • w := rfl
      rw [hPw_eq, inner_add_left, inner_smul_left, h1, real_inner_self_eq_norm_sq]
      simp
    rw [hcalc] at hip
    exact hw_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖A.adjoint w‖, sq_nonneg ‖w‖])))
  have hadj_entry (i j : Fin dW) : Continuous (fun A ↦ (M_fn A).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    have hrow (σ : Equiv.Perm (Fin dW)) (r : Fin dW) :
        Continuous (fun A ↦ (M_fn A).updateRow j (Pi.single i 1) (σ r) r) := by
      by_cases hr : σ r = j
      · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact continuous_const
      · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact hM_entry (σ r) r
    fun_prop (disch := assumption)
  have hMinv_entry (i j : Fin dW) :
      Continuous (fun A ↦ ((M_fn A).det⁻¹ • (M_fn A).adjugate) i j) :=
    (hdet_cont.inv₀ hdet_ne).mul (hadj_entry i j)
  let toCLM : Matrix (Fin dW) (Fin dW) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin dW) →L[ℝ] EuclideanSpace ℝ (Fin dW)) :=
    { toFun := fun Q ↦ (Matrix.toLin b.toBasis b.toBasis Q).toContinuousLinearMap
      map_add' := fun Q₁ Q₂ ↦ by ext w; simp
      map_smul' := fun r Q ↦ by ext w; simp }
  have htoCLM_cont : Continuous toCLM := toCLM.continuous_of_finiteDimensional
  have hMinv_cont : Continuous (fun A ↦ (M_fn A).det⁻¹ • (M_fn A).adjugate) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hMinv_entry i j
  exact htoCLM_cont.comp hMinv_cont

/-- **Measurable bounded linear factorization selector**: given finite-dimensional real normed
spaces `E, W, X` and `AEStronglyMeasurable` operator fields `L₁ : ℝⁿ → (E →L[ℝ] W)` and
`L₂ : ℝⁿ → (E →L[ℝ] X)` satisfying `‖L₂ x M‖ ≤ c * ‖L₁ x M‖` for all `M : E` at a.e. `x`, there
exists an `AEStronglyMeasurable` operator field `C : ℝⁿ → (W →L[ℝ] X)` bounded a.e. by a uniform
constant `c' ≥ 0` such that `L₂ x = (C x).comp (L₁ x)` a.e. -/
theorem exists_measurable_bounded_factorization_of_ae_norm_le {n : ℕ} {E W X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L₁ : EuclideanSpace ℝ (Fin n) → (E →L[ℝ] W)}
    {L₂ : EuclideanSpace ℝ (Fin n) → (E →L[ℝ] X)}
    (hL₁ : AEStronglyMeasurable L₁ volume)
    (hL₂ : AEStronglyMeasurable L₂ volume)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hdom : ∀ᵐ x ∂volume, ∀ M : E, ‖L₂ x M‖ ≤ c * ‖L₁ x M‖) :
    ∃ (c' : ℝ), 0 ≤ c' ∧ ∃ C : EuclideanSpace ℝ (Fin n) → (W →L[ℝ] X),
      AEStronglyMeasurable C volume ∧ (∀ᵐ x ∂volume, ‖C x‖ ≤ c') ∧
      ∀ᵐ x ∂volume, L₂ x = (C x).comp (L₁ x) := by
  let dE : ℕ := Module.finrank ℝ E
  let dW : ℕ := Module.finrank ℝ W
  let eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin dE) :=
    ((Module.finBasis ℝ E).equivFun.trans
      (EuclideanSpace.equiv (Fin dE) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let eW : W ≃L[ℝ] EuclideanSpace ℝ (Fin dW) :=
    ((Module.finBasis ℝ W).equivFun.trans
      (EuclideanSpace.equiv (Fin dW) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let T : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin dE) →L[ℝ] EuclideanSpace ℝ (Fin dW)) :=
    fun x ↦ eW.toContinuousLinearMap.comp ((L₁ x).comp eE.symm.toContinuousLinearMap)
  let S : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin dE) →L[ℝ] X) :=
    fun x ↦ (L₂ x).comp eE.symm.toContinuousLinearMap
  have hT_meas : AEStronglyMeasurable T volume := by
    have hcont : Continuous (fun A : E →L[ℝ] W ↦
        eW.toContinuousLinearMap.comp (A.comp eE.symm.toContinuousLinearMap)) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin dE)) W
        (EuclideanSpace ℝ (Fin dW)) eW.toContinuousLinearMap).continuous).comp
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin dE)) E W).flip
          eE.symm.toContinuousLinearMap).continuous
    exact hcont.comp_aestronglyMeasurable hL₁
  have hS_meas : AEStronglyMeasurable S volume := by
    have hcont : Continuous (fun A : E →L[ℝ] X ↦ A.comp eE.symm.toContinuousLinearMap) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin dE)) E X).flip
        eE.symm.toContinuousLinearMap).continuous
    exact hcont.comp_aestronglyMeasurable hL₂
  let c₀ : ℝ := c * ‖(eW.symm : EuclideanSpace ℝ (Fin dW) →L[ℝ] W)‖
  have hc₀0 : 0 ≤ c₀ := mul_nonneg hc0 (norm_nonneg _)
  have hTS_dom : ∀ᵐ x ∂volume, ∀ u : EuclideanSpace ℝ (Fin dE), ‖S x u‖ ≤ c₀ * ‖T x u‖ := by
    filter_upwards [hdom] with x hx u
    calc ‖S x u‖ = ‖L₂ x (eE.symm u)‖ := rfl
      _ ≤ c * ‖L₁ x (eE.symm u)‖ := hx (eE.symm u)
      _ = c * ‖eW.symm (T x u)‖ := by simp [T]
      _ ≤ c * (‖(eW.symm : EuclideanSpace ℝ (Fin dW) →L[ℝ] W)‖ * ‖T x u‖) :=
          mul_le_mul_of_nonneg_left (eW.symm.toContinuousLinearMap.le_opNorm _) hc0
      _ = c₀ * ‖T x u‖ := (mul_assoc _ _ _).symm
  let C_approx : ℕ → EuclideanSpace ℝ (Fin n) → (W →L[ℝ] X) := fun m x ↦
    ((S x).comp ((T x).adjoint.comp (tikhonovRegInv (1 / ((m : ℝ) + 1)) (T x)))).comp
      eW.toContinuousLinearMap
  have hC_approx_meas (m : ℕ) : AEStronglyMeasurable (C_approx m) volume := by
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    let F : (EuclideanSpace ℝ (Fin dE) →L[ℝ] EuclideanSpace ℝ (Fin dW)) ×
        (EuclideanSpace ℝ (Fin dE) →L[ℝ] X) → (W →L[ℝ] X) :=
      fun p ↦ (p.2.comp (p.1.adjoint.comp (tikhonovRegInv (1 / ((m : ℝ) + 1)) p.1))).comp
        eW.toContinuousLinearMap
    have hF_cont : Continuous F := by
      have hcomp1 : Continuous (fun A : EuclideanSpace ℝ (Fin dE) →L[ℝ]
          EuclideanSpace ℝ (Fin dW) ↦
          A.adjoint.comp (tikhonovRegInv (1 / ((m : ℝ) + 1)) A)) :=
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin dW)) (EuclideanSpace ℝ (Fin dW))
          (EuclideanSpace ℝ (Fin dE))).continuous₂.comp
          (ContinuousLinearMap.adjoint.continuous.prodMk (continuous_tikhonovRegInv hε))
      have hcomp2 : Continuous (fun p : (EuclideanSpace ℝ (Fin dE) →L[ℝ]
          EuclideanSpace ℝ (Fin dW)) × (EuclideanSpace ℝ (Fin dE) →L[ℝ] X) ↦
          p.2.comp (p.1.adjoint.comp (tikhonovRegInv (1 / ((m : ℝ) + 1)) p.1))) :=
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin dW)) (EuclideanSpace ℝ (Fin dE))
          X).continuous₂.comp (continuous_snd.prodMk (hcomp1.comp continuous_fst))
      exact (((ContinuousLinearMap.compL ℝ W (EuclideanSpace ℝ (Fin dW)) X).flip
        eW.toContinuousLinearMap).continuous).comp hcomp2
    exact hF_cont.comp_aestronglyMeasurable (hT_meas.prodMk hS_meas)
  have hex_pt (x : EuclideanSpace ℝ (Fin n))
      (hx : ∀ u : EuclideanSpace ℝ (Fin dE), ‖S x u‖ ≤ c₀ * ‖T x u‖) :
      ∃ C₀ : W →L[ℝ] X, ‖C₀‖ ≤ c₀ * ‖(eW : W →L[ℝ] EuclideanSpace ℝ (Fin dW))‖ ∧
        L₂ x = C₀.comp (L₁ x) ∧ Tendsto (fun m ↦ C_approx m x) atTop (𝓝 C₀) := by
    have hker : LinearMap.ker (T x).toLinearMap ≤ LinearMap.ker (S x).toLinearMap := by
      intro u hu
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu ⊢
      have hle := hx u
      rw [hu, norm_zero, mul_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin dW)) := LinearMap.range (T x).toLinearMap
    let liftQ : (EuclideanSpace ℝ (Fin dE) ⧸ LinearMap.ker (T x).toLinearMap) →ₗ[ℝ] X :=
      Submodule.liftQ (LinearMap.ker (T x).toLinearMap) (S x).toLinearMap hker
    let C_K : K →ₗ[ℝ] X :=
      liftQ.comp (T x).toLinearMap.quotKerEquivRange.symm.toLinearMap
    have hCK_apply (u : EuclideanSpace ℝ (Fin dE)) :
        C_K ⟨T x u, u, rfl⟩ = S x u := by
      have hq : (T x).toLinearMap.quotKerEquivRange.symm ⟨T x u, u, rfl⟩ =
          Submodule.Quotient.mk u := by
        apply (T x).toLinearMap.quotKerEquivRange.injective
        rw [LinearEquiv.apply_symm_apply]; rfl
      simp [C_K, liftQ, hq]
    let C_HW : EuclideanSpace ℝ (Fin dW) →L[ℝ] X :=
      (C_K.comp (Submodule.orthogonalProjectionOnto K).toLinearMap).toContinuousLinearMap
    have hCHW_comp : C_HW.comp (T x) = S x := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      change C_K (Submodule.orthogonalProjectionOnto K (T x u)) = S x u
      have hmem : T x u ∈ K := ⟨u, rfl⟩
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x u, hmem⟩]
      exact hCK_apply u
    have hCHW_norm : ‖C_HW‖ ≤ c₀ := by
      refine ContinuousLinearMap.opNorm_le_bound _ hc₀0 fun w ↦ ?_
      obtain ⟨u, hu⟩ := (Submodule.orthogonalProjectionOnto K w).property
      have hproj_eq : Submodule.orthogonalProjectionOnto K w = ⟨T x u, u, rfl⟩ :=
        Subtype.ext hu.symm
      change ‖C_K (Submodule.orthogonalProjectionOnto K w)‖ ≤ c₀ * ‖w‖
      rw [hproj_eq, hCK_apply u]
      have hnorm_proj : ‖(Submodule.orthogonalProjectionOnto K w :
          EuclideanSpace ℝ (Fin dW))‖ ≤ ‖w‖ := by
        simpa [Submodule.coe_orthogonalProjectionOnto_apply] using
          Submodule.norm_starProjection_apply_le K w
      calc ‖S x u‖ ≤ c₀ * ‖T x u‖ := hx u
        _ = c₀ * ‖(Submodule.orthogonalProjectionOnto K w : EuclideanSpace ℝ (Fin dW))‖ := by
            rw [← hu]; rfl
        _ ≤ c₀ * ‖w‖ := mul_le_mul_of_nonneg_left hnorm_proj hc₀0
    let C₀ : W →L[ℝ] X := C_HW.comp eW.toContinuousLinearMap
    have hC₀_norm : ‖C₀‖ ≤ c₀ * ‖(eW : W →L[ℝ] EuclideanSpace ℝ (Fin dW))‖ :=
      (ContinuousLinearMap.opNorm_comp_le C_HW eW.toContinuousLinearMap).trans
        (mul_le_mul_of_nonneg_right hCHW_norm (norm_nonneg _))
    have hC₀_fac : L₂ x = C₀.comp (L₁ x) := by
      refine ContinuousLinearMap.ext fun M ↦ ?_
      have h1 := DFunLike.congr_fun hCHW_comp (eE M)
      simpa [C₀, S, T] using h1.symm
    let Aop : EuclideanSpace ℝ (Fin dW) →L[ℝ] EuclideanSpace ℝ (Fin dW) :=
      (T x).comp (T x).adjoint
    have hA_sym : Aop.toLinearMap.IsSymmetric := fun u v ↦ by
      simp only [Aop, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
      rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
    let eigs := hA_sym.eigenvectorBasis (finrank_euclideanSpace_fin (n := dW))
    let lam : Fin dW → ℝ := hA_sym.eigenvalues (finrank_euclideanSpace_fin (n := dW))
    have hlam_nn (i : Fin dW) : 0 ≤ lam i := by
      have hev : Aop (eigs i) = lam i • eigs i :=
        hA_sym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (n := dW)) i
      have hip : ⟪Aop (eigs i), eigs i⟫_ℝ = lam i := by
        rw [hev, inner_smul_left, real_inner_self_eq_norm_sq, eigs.orthonormal.1 i]; simp
      have hsq : ⟪Aop (eigs i), eigs i⟫_ℝ = ‖(T x).adjoint (eigs i)‖ ^ 2 := by
        simp only [Aop, ContinuousLinearMap.comp_apply]
        rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      rw [← hip, hsq]
      exact sq_nonneg _
    have htend_eig (i : Fin dW) :
        Tendsto (fun m : ℕ ↦ ((S x).comp ((T x).adjoint.comp
          (tikhonovRegInv (1 / ((m : ℝ) + 1)) (T x)))) (eigs i))
          atTop (𝓝 (C_HW (eigs i))) := by
      have hpt (m : ℕ) :
          ((S x).comp ((T x).adjoint.comp
            (tikhonovRegInv (1 / ((m : ℝ) + 1)) (T x)))) (eigs i) =
          (lam i / (lam i + 1 / ((m : ℝ) + 1))) • C_HW (eigs i) := by
        set ε : ℝ := 1 / ((m : ℝ) + 1)
        have hε : 0 < ε := by positivity
        have hpos : 0 < lam i + ε := by linarith [hlam_nn i]
        have hev : Aop (eigs i) = lam i • eigs i :=
          hA_sym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (n := dW)) i
        have hP_eig : (Aop + ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dW))) (eigs i) =
            (lam i + ε) • eigs i := by
          simp [hev, add_smul]
        have hinv_eig : tikhonovRegInv ε (T x) (eigs i) = (lam i + ε)⁻¹ • eigs i := by
          have hP_inj : Function.Injective
              (Aop + ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dW))) := by
            rw [injective_iff_map_eq_zero]
            intro w hw
            have hip : ⟪(Aop + ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dW))) w, w⟫_ℝ =
                0 := by
              rw [hw, inner_zero_left]
            have h1 : ⟪Aop w, w⟫_ℝ = ‖(T x).adjoint w‖ ^ 2 := by
              simp only [Aop, ContinuousLinearMap.comp_apply]
              rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
            have hcalc : ⟪(Aop + ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dW))) w,
                w⟫_ℝ = ‖(T x).adjoint w‖ ^ 2 + ε * ‖w‖ ^ 2 := by
              have hPw_eq :
                  (Aop + ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dW))) w =
                    Aop w + ε • w := rfl
              rw [hPw_eq, inner_add_left, inner_smul_left, h1, real_inner_self_eq_norm_sq]
              simp
            rw [hcalc] at hip
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp
              (by nlinarith [sq_nonneg ‖(T x).adjoint w‖, sq_nonneg ‖w‖]))
          apply hP_inj
          have hright := DFunLike.congr_fun (tikhonovRegInv_isRightInv hε (T x)) (eigs i)
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hright
          rw [hright, map_smul, hP_eig, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        simp only [ContinuousLinearMap.comp_apply, hinv_eig, map_smul]
        have hST : S x ((T x).adjoint (eigs i)) = C_HW (Aop (eigs i)) := by
          rw [← hCHW_comp]; rfl
        rw [hST, hev, map_smul, smul_smul, div_eq_inv_mul]
      simp_rw [hpt]
      rcases eq_or_lt_of_le (hlam_nn i) with h0 | hpos
      · have hzero_orth : eigs i ∈ Kᗮ := by
          rw [Submodule.mem_orthogonal]
          rintro _ ⟨u, rfl⟩
          have hev : Aop (eigs i) = 0 := by
            have h1 : Aop (eigs i) = lam i • eigs i :=
              hA_sym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (n := dW)) i
            rw [h1, ← h0, zero_smul]
          have hnorm : ‖(T x).adjoint (eigs i)‖ ^ 2 = 0 := by
            have h1 : ⟪Aop (eigs i), eigs i⟫_ℝ = 0 := by rw [hev, inner_zero_left]
            have h2 : ⟪Aop (eigs i), eigs i⟫_ℝ = ‖(T x).adjoint (eigs i)‖ ^ 2 := by
              simp only [Aop, ContinuousLinearMap.comp_apply]
              rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
            rw [← h2]; exact h1
          have hadj0 : (T x).adjoint (eigs i) = 0 :=
            norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
          calc ⟪T x u, eigs i⟫_ℝ = ⟪u, (T x).adjoint (eigs i)⟫_ℝ :=
                (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
            _ = 0 := by rw [hadj0, inner_zero_right]
        have hC0 : C_HW (eigs i) = 0 := by
          change C_K (Submodule.orthogonalProjectionOnto K (eigs i)) = 0
          rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hzero_orth, map_zero]
        simp [hC0]
      · have hcoef : Tendsto (fun m : ℕ ↦ lam i / (lam i + 1 / ((m : ℝ) + 1))) atTop (𝓝 1) := by
          have hden : Tendsto (fun m : ℕ ↦ lam i + 1 / ((m : ℝ) + 1)) atTop (𝓝 (lam i + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          have hdiv : Tendsto (fun m : ℕ ↦ lam i / (lam i + 1 / ((m : ℝ) + 1)))
              atTop (𝓝 (lam i / (lam i + 0))) :=
            (tendsto_const_nhds (x := lam i)).div hden (by linarith)
          simpa only [add_zero, div_self hpos.ne'] using hdiv
        simpa using hcoef.smul_const (C_HW (eigs i))
    have htend_op : Tendsto (fun m : ℕ ↦ (S x).comp ((T x).adjoint.comp
        (tikhonovRegInv (1 / ((m : ℝ) + 1)) (T x)))) atTop (𝓝 C_HW) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun m : ℕ ↦ ∑ i : Fin dW,
          ‖((S x).comp ((T x).adjoint.comp
            (tikhonovRegInv (1 / ((m : ℝ) + 1)) (T x))) - C_HW) (eigs i)‖)
        (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
      · refine ContinuousLinearMap.opNorm_le_bound _
            (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) fun w ↦ ?_
        have hdecomp : w = ∑ i : Fin dW, ⟪eigs i, w⟫_ℝ • eigs i :=
          (eigs.sum_repr' w).symm
        conv_lhs => rw [hdecomp]
        rw [map_sum]
        calc ‖∑ i : Fin dW, ((S x).comp ((T x).adjoint.comp
                (tikhonovRegInv (1 / ((m : ℝ) + 1)) (T x))) - C_HW)
                (⟪eigs i, w⟫_ℝ • eigs i)‖
            ≤ ∑ i : Fin dW, ‖((S x).comp ((T x).adjoint.comp
                (tikhonovRegInv (1 / ((m : ℝ) + 1)) (T x))) - C_HW)
                (⟪eigs i, w⟫_ℝ • eigs i)‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin dW, ‖((S x).comp ((T x).adjoint.comp
                (tikhonovRegInv (1 / ((m : ℝ) + 1)) (T x))) - C_HW) (eigs i)‖ * ‖w‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              calc |⟪eigs i, w⟫_ℝ| ≤ ‖eigs i‖ * ‖w‖ := abs_real_inner_le_norm _ _
                _ = ‖w‖ := by rw [eigs.orthonormal.1 i, one_mul]
          _ = (∑ i : Fin dW, ‖((S x).comp ((T x).adjoint.comp
                (tikhonovRegInv (1 / ((m : ℝ) + 1)) (T x))) - C_HW) (eigs i)‖) * ‖w‖ :=
              (Finset.sum_mul _ _ _).symm
      · have h0 : Tendsto (fun m : ℕ ↦ ∑ i : Fin dW,
            ‖((S x).comp ((T x).adjoint.comp
              (tikhonovRegInv (1 / ((m : ℝ) + 1)) (T x))) - C_HW) (eigs i)‖)
            atTop (𝓝 (∑ _i : Fin dW, (0 : ℝ))) := by
          have hsum_cont : Continuous (fun f : Fin dW → ℝ ↦ ∑ i : Fin dW, f i) := by fun_prop
          exact (hsum_cont.tendsto (fun _ ↦ (0 : ℝ))).comp
            (tendsto_pi_nhds.mpr fun i ↦ tendsto_iff_norm_sub_tendsto_zero.mp (htend_eig i))
        simpa using h0
    have htend_C₀ : Tendsto (fun m : ℕ ↦ C_approx m x) atTop (𝓝 C₀) :=
      ((((ContinuousLinearMap.compL ℝ W (EuclideanSpace ℝ (Fin dW)) X).flip
        eW.toContinuousLinearMap).continuous).tendsto C_HW).comp htend_op
    exact ⟨C₀, hC₀_norm, hC₀_fac, htend_C₀⟩
  classical
  let C : EuclideanSpace ℝ (Fin n) → (W →L[ℝ] X) := fun x ↦
    if hx : ∀ u : EuclideanSpace ℝ (Fin dE), ‖S x u‖ ≤ c₀ * ‖T x u‖ then
      (hex_pt x hx).choose
    else 0
  have hC_eq (x : EuclideanSpace ℝ (Fin n))
      (hx : ∀ u : EuclideanSpace ℝ (Fin dE), ‖S x u‖ ≤ c₀ * ‖T x u‖) :
      C x = (hex_pt x hx).choose := by
    dsimp only [C]; split_ifs; rfl
  have hC_meas : AEStronglyMeasurable C volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop hC_approx_meas ?_
    filter_upwards [hTS_dom] with x hx
    rw [hC_eq x hx]
    exact (hex_pt x hx).choose_spec.2.2
  have hC_bd : ∀ᵐ x ∂volume, ‖C x‖ ≤ c₀ * ‖(eW : W →L[ℝ] EuclideanSpace ℝ (Fin dW))‖ := by
    filter_upwards [hTS_dom] with x hx
    rw [hC_eq x hx]
    exact (hex_pt x hx).choose_spec.1
  have hC_fac : ∀ᵐ x ∂volume, L₂ x = (C x).comp (L₁ x) := by
    filter_upwards [hTS_dom] with x hx
    rw [hC_eq x hx]
    exact (hex_pt x hx).choose_spec.2.1
  exact ⟨c₀ * ‖(eW : W →L[ℝ] EuclideanSpace ℝ (Fin dW))‖, mul_nonneg hc₀0 (norm_nonneg _),
    C, hC_meas, hC_bd, hC_fac⟩

end MeasurableSelection

end PaperLib
