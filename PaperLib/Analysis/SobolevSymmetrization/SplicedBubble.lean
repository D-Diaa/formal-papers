/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.Talenti

import PaperLib.Analysis.SobolevSymmetrization.SobolevConstant
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Piece Spliced Radial Talenti Bubble Profiles and Sobolev Assembly

Three-piece $C^1$-matched radial spliced Talenti bubble profiles on Euclidean balls for `1 < p < n`,
critical exponent `q = n p / (n - p)`, seam radius `R > 0`, and collar width `δ > 0`:

1. **Three-piece spliced radial profiles and ODE/flux estimates**: `PaperLib.splicedRadius`,
   `PaperLib.splicedPotentialProfile`, `C^1` seam matching at `R` and `R + δ`, Lipschitz
   regularity, critical `L^{n/p}` potential bounds (`PaperLib.memLp_splicedPotentialProfile`,
   `PaperLib.eLpNorm_splicedPotentialProfile_rpow_le`), gradient energy bounds, and ray-by-ray
   integration by parts under the sharp tail-shift and collar-positivity thresholds.
2. **Radial `W^{1,p}_0` assembly and weak `p`-Laplace PDE**: `PaperLib.splicedRadialW1p0` on
   `B_{splicedRadius n p R δ}(0)` together with nonnegativity (`PaperLib.splicedRadialW1p0_nonneg`),
   non-triviality (`PaperLib.splicedRadialW1p0_ne_zero`), weak `p`-Laplace equation
   (`PaperLib.splicedRadialW1p0_pde`), and sharp critical Sobolev quotient lower bound
   (`PaperLib.splicedRadialW1p0_quotient_ge`), proved under standard Lean axioms.

## Main definitions

* `PaperLib.splicedRadius`: outer support radius `R_hat` of the shifted `p`-harmonic tail.
* `PaperLib.splicedPotentialProfile`: radial potential profile `V_w(r)` supported on `[0, R + δ)`.
* `PaperLib.splicedRadialW1p0`: radial `W^{1,p}_0(B_{R_hat}(0))` spliced Talenti bubble.

## Main results

* `PaperLib.splicedRadius_pos`, `PaperLib.add_lt_splicedRadius`,
  `PaperLib.splicedPotentialProfile_nonneg`, `PaperLib.memLp_splicedPotentialProfile`,
  `PaperLib.eLpNorm_splicedPotentialProfile_rpow_le`.
* `PaperLib.splicedRadialW1p0_nonneg`, `PaperLib.splicedRadialW1p0_ne_zero`,
  `PaperLib.splicedRadialW1p0_pde`, `PaperLib.splicedRadialW1p0_quotient_ge`.

## References

* G. Talenti, *Best constant in Sobolev inequality*, Ann. Mat. Pura Appl. (4) **110** (1976),
  353–372.
* T. Aubin, *Problèmes isopérimétriques et espaces de Sobolev*, J. Differential Geom. **11**
  (1976), no. 4, 573–598.
* M. Struwe, *Variational Methods*, 2nd ed., Springer, Berlin, 1996.
-/

noncomputable section

namespace PaperLib

open Bornology Filter _root_.MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise

/-! ### 1. Three-Piece Spliced Radial Profiles and Parameter Bounds -/

section SplicedProfiles

private abbrev sphereArea (n : ℕ) : ℝ :=
  (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

private def splicedSlope (n : ℕ) (p R : ℝ) : ℝ :=
  (((n : ℝ) - p) / (p - 1)) * R ^ (p / (p - 1) - 1) * (1 + R ^ (p / (p - 1))) ^ (-(n : ℝ) / p)

private def splicedIntercept (n : ℕ) (p R : ℝ) : ℝ :=
  talentiBubbleProfile n p R + splicedSlope n p R * R

private def splicedTailCoeff (n : ℕ) (p R δ : ℝ) : ℝ :=
  (splicedSlope n p R / (((n : ℝ) - p) / (p - 1))) *
    (R + δ) ^ (((n : ℝ) - p) / (p - 1) + 1)

private def splicedTailShift (n : ℕ) (p R δ : ℝ) : ℝ :=
  (talentiBubbleProfile n p R - splicedSlope n p R * δ) -
    splicedTailCoeff n p R δ * (R + δ) ^ (-(((n : ℝ) - p) / (p - 1)))

/-- Outer support radius `R_hat > R + δ` where the shifted `p`-harmonic tail of the three-piece
spliced Talenti bubble with inner seam `R` and collar width `δ` vanishes. -/
public def splicedRadius (n : ℕ) (p R δ : ℝ) : ℝ :=
  (splicedTailCoeff n p R δ / (-splicedTailShift n p R δ)) ^ (1 / (((n : ℝ) - p) / (p - 1)))

private def splicedProfile (n : ℕ) (p R δ r : ℝ) : ℝ :=
  if r ≤ R then talentiBubbleProfile n p r
  else if r ≤ R + δ then splicedIntercept n p R - splicedSlope n p R * r
  else splicedTailCoeff n p R δ * r ^ (-(((n : ℝ) - p) / (p - 1))) + splicedTailShift n p R δ

private def splicedProfileDeriv (n : ℕ) (p R δ r : ℝ) : ℝ :=
  if r ≤ R then (if r ≤ 0 then 0 else deriv (talentiBubbleProfile n p) r)
  else if r ≤ R + δ then -splicedSlope n p R
  else -(((n : ℝ) - p) / (p - 1)) * splicedTailCoeff n p R δ *
    r ^ (-(((n : ℝ) - p) / (p - 1)) - 1)

/-- Nonnegative radial potential profile `V_w(r)` associated with the three-piece spliced Talenti
bubble at transition radius `R` and collar width `δ`: equal to `talentiPotentialProfile` on
`[0, R]`, the linear-collar radial `p`-Laplace ratio on `(R, R + δ)`, and `0` on
`[R + δ, ∞)`. -/
public def splicedPotentialProfile (n : ℕ) (p R δ r : ℝ) : ℝ :=
  if r ≤ R then talentiPotentialProfile n p r
  else if r < R + δ then
    ((n : ℝ) - 1) * splicedSlope n p R ^ (p - 1) /
      (r * (splicedIntercept n p R - splicedSlope n p R * r) ^ (p - 1))
  else 0

/-- On `[0, R]` (indeed for any `r ≤ R`), `splicedPotentialProfile` equals
`talentiPotentialProfile`. -/
@[simp, grind =]
public theorem splicedPotentialProfile_of_le (n : ℕ) (p : ℝ) {R δ r : ℝ} (hr : r ≤ R) :
    splicedPotentialProfile n p R δ r = talentiPotentialProfile n p r := by
  simp [splicedPotentialProfile, hr]

/-- On `[R + δ, ∞)` for `0 < δ`, `splicedPotentialProfile` vanishes identically. -/
@[simp, grind =]
public theorem splicedPotentialProfile_of_add_le (n : ℕ) (p : ℝ) {R δ r : ℝ} (hδ : 0 < δ)
    (hr : R + δ ≤ r) :
    splicedPotentialProfile n p R δ r = 0 := by
  simp [splicedPotentialProfile, not_le.mpr (by linarith : R < r), not_lt.mpr hr]

private lemma nat_pos_of_one_lt_lt {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) : 0 < n := by
  exact_mod_cast (zero_lt_one.trans (hp1.trans hpn))

private lemma nat_two_le_of_one_lt_lt {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    2 ≤ n := by exact_mod_cast (show 1 < n by exact_mod_cast (hp1.trans hpn))

private lemma nontrivial_euclideanSpace {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; infer_instance

private lemma sphereArea_pos {n : ℕ} (hn : 0 < n) : 0 < sphereArea n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact mul_pos (Nat.cast_pos.mpr hn)
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne)

private lemma one_add_rpow_pos {p r : ℝ} (hr : 0 ≤ r) : 0 < 1 + r ^ (p / (p - 1)) := by
  linarith [Real.rpow_nonneg hr (p / (p - 1))]

private lemma continuousOn_one_add_rpow_rpow {p : ℝ} (s : ℝ) (hp1 : 1 < p) :
    ContinuousOn (fun r : ℝ ↦ (1 + r ^ (p / (p - 1))) ^ s) (Ici 0) :=
  (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦
    Or.inr (div_pos (zero_lt_one.trans hp1) (sub_pos.mpr hp1)).le)).rpow_const
    fun _ hr ↦ Or.inl (one_add_rpow_pos hr).ne'

private lemma continuousOn_three_piece {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {f₁ f₂ f₃ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc b c))
    (hf₃ : ContinuousOn f₃ (Icc c d)) (h₁₂ : f₁ b = f₂ b) (h₂₃ : f₂ c = f₃ c) :
    ContinuousOn (fun r ↦ if r ≤ b then f₁ r else if r ≤ c then f₂ r else f₃ r) (Icc a d) := by
  have h12 : ContinuousOn (fun r ↦ if r ≤ b then f₁ r else f₂ r) (Icc a c) := by
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hf₁.congr fun r hr ↦ by simp [hr.2]).union_of_isClosed
      (hf₂.congr fun r hr ↦ (eq_or_lt_of_le hr.1).elim (fun h ↦ by simp [← h, h₁₂])
        fun h ↦ by simp [not_le.mpr h]) isClosed_Icc isClosed_Icc
  rw [← Icc_union_Icc_eq_Icc (hab.trans hbc) hcd]
  refine (h12.congr fun r hr ↦ by by_cases h : r ≤ b <;> simp [h, hr.2]).union_of_isClosed
    (hf₃.congr fun r hr ↦ ?_) isClosed_Icc isClosed_Icc
  rcases eq_or_lt_of_le hr.1 with rfl | hlt
  · exact (eq_or_lt_of_le hbc).elim (fun h ↦ by subst h; rw [ite_eq_left le_rfl, h₁₂, h₂₃])
      fun h ↦ by simp [not_le.mpr h, h₂₃]
  · simp [not_le.mpr (hbc.trans_lt hlt), not_le.mpr hlt]

private lemma setIntegral_Ioc_three {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {f : ℝ → ℝ} (h1 : IntegrableOn f (Ioc a b) volume) (h2 : IntegrableOn f (Ioc b c) volume)
    (h3 : IntegrableOn f (Ioc c d) volume) :
    ∫ r in Ioc a d, f r =
      (∫ r in Ioc a b, f r) + (∫ r in Ioc b c, f r) + ∫ r in Ioc c d, f r := by
  have h12 : IntegrableOn f (Ioc a c) volume := by
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc]; exact h1.union h2
  rw [← Ioc_union_Ioc_eq_Ioc (hab.trans hbc) hcd,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h12 h3,
    ← Ioc_union_Ioc_eq_Ioc hab hbc,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2]

private lemma integrableOn_radial_of_integrableOn {n : ℕ} (hn : 0 < n) {R : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn (fun r : ℝ ↦ g r * r ^ (n - 1)) (Ioc 0 R) volume) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) (ball 0 R) volume :=
  (integrableOn_fun_norm_ball_iff hn R g).mpr
    (hg.congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc)

private lemma eLpNorm_radial_of_continuousOn {n : ℕ} {q R : ℝ} (hn : 0 < n) (hq : 0 < q)
    {g : ℝ → ℝ} (hgc : ContinuousOn g (Icc 0 R)) (hgnn : ∀ r ∈ Icc 0 R, 0 ≤ g r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f =ᵐ[volume.restrict (ball 0 R)] fun x ↦ g ‖x‖) :
    eLpNorm f (ENNReal.ofReal q) (volume.restrict (ball 0 R)) =
      ENNReal.ofReal ((sphereArea n * ∫ r in Ioc 0 R, g r ^ q * r ^ (n - 1)) ^ (1 / q)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) (ENNReal.ofReal q)
      (volume.restrict (ball 0 R)) :=
    MemLp.of_bound ((hgc.comp continuous_norm.continuousOn fun x hx ↦
      ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩).aestronglyMeasurable measurableSet_ball) M
      ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
        hM ‖x‖ ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩)
  rw [eLpNorm_congr_ae hf, hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le, ← one_div]
  congr 2
  rw [setIntegral_congr_fun measurableSet_ball (g := fun x ↦ g ‖x‖ ^ q) fun x hx ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hgnn ‖x‖ ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩)],
    setIntegral_fun_norm_ball hn R (fun r ↦ g r ^ q)]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_comm _ _)

private lemma talentiBubbleProfile_eq_mul_neg_div {n : ℕ} {p R : ℝ} (hp1 : 1 < p) (hR : 0 ≤ R) :
    talentiBubbleProfile n p R =
      (1 + R ^ (p / (p - 1))) * (1 + R ^ (p / (p - 1))) ^ (-(n : ℝ) / p) := by
  have hp0 := zero_lt_one.trans hp1; have hbp := one_add_rpow_pos (p := p) hR
  rw [talentiBubbleProfile_def, show (1 + R ^ (p / (p - 1))) *
      (1 + R ^ (p / (p - 1))) ^ (-(n : ℝ) / p) =
      (1 + R ^ (p / (p - 1))) ^ (1 + -(n : ℝ) / p) by rw [Real.rpow_add hbp, Real.rpow_one]]
  congr 1; field_simp [hp0.ne']; ring

private lemma spliced_tail_params {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1)) :
    0 < splicedSlope n p R ∧ 0 < splicedTailCoeff n p R δ ∧
    splicedTailShift n p R δ < 0 ∧ 0 < splicedRadius n p R δ ∧
    splicedTailCoeff n p R δ * splicedRadius n p R δ ^ (-(((n : ℝ) - p) / (p - 1))) +
      splicedTailShift n p R δ = 0 ∧
    splicedSlope n p R ≤ (((n : ℝ) - p) / (p - 1)) * R ^ (-(((n : ℝ) - p) / (p - 1)) - 1) := by
  set β : ℝ := ((n : ℝ) - p) / (p - 1); set p' : ℝ := p / (p - 1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (nat_pos_of_one_lt_lt hp1 hpn)
  have hp0 := zero_lt_one.trans hp1; have hp1_pos := sub_pos.mpr hp1
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) hp1_pos
  have hRδ_pos : 0 < R + δ := add_pos hR hδ
  have hbp := one_add_rpow_pos (p := p) hR.le
  have hb_pos : 0 < splicedSlope n p R := by dsimp only [splicedSlope]; positivity
  have hc_pos : 0 < splicedTailCoeff n p R δ := by dsimp only [splicedTailCoeff]; positivity
  have hvR_eq := talentiBubbleProfile_eq_mul_neg_div (n := n) hp1 hR.le
  have hRp : R * R ^ (p' - 1) = R ^ p' := by
    rw [← Real.rpow_one_add' hR.le (by
      have : 0 < p' - 1 := sub_pos.mpr ((one_lt_div hp1_pos).mpr (by linarith))
      linarith), add_sub_cancel]
  have hd_eq : splicedTailShift n p R δ =
      (1 - (β + 1) * δ * R ^ (p' - 1)) * (1 + R ^ p') ^ (-(n : ℝ) / p) := by
    have hcRδ : splicedTailCoeff n p R δ * (R + δ) ^ (-β) =
        (R ^ p' + δ * R ^ (p' - 1)) * (1 + R ^ p') ^ (-(n : ℝ) / p) := by
      have hpow : (R + δ) ^ (β + 1) * (R + δ) ^ (-β) = R + δ := by
        rw [← Real.rpow_add hRδ_pos, show β + 1 + -β = 1 by ring, Real.rpow_one]
      change (β * R ^ (p' - 1) * (1 + R ^ p') ^ (-(n : ℝ) / p) / β) *
        (R + δ) ^ (β + 1) * (R + δ) ^ (-β) = _
      rw [mul_assoc, hpow]; field_simp [hβ_pos.ne']
      calc R ^ (p' - 1) * (R + δ) = R * R ^ (p' - 1) + R ^ (p' - 1) * δ := by ring
        _ = R ^ p' + R ^ (p' - 1) * δ := by rw [hRp]
    dsimp only [splicedTailShift]; rw [hvR_eq, hcRδ]
    change ((1 + R ^ p') * (1 + R ^ p') ^ (-(n : ℝ) / p) -
      β * R ^ (p' - 1) * (1 + R ^ p') ^ (-(n : ℝ) / p) * δ) - _ = _; ring
  have hd_neg : splicedTailShift n p R δ < 0 := by
    rw [hd_eq]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hsharp) (Real.rpow_pos_of_pos hbp _)
  have hnd_pos : 0 < -splicedTailShift n p R δ := neg_pos.mpr hd_neg
  have hR_hat_pos : 0 < splicedRadius n p R δ := by
    dsimp only [splicedRadius]; exact Real.rpow_pos_of_pos (div_pos hc_pos hnd_pos) _
  have htail_Rhat :
      splicedTailCoeff n p R δ * splicedRadius n p R δ ^ (-β) + splicedTailShift n p R δ = 0 := by
    dsimp only [splicedRadius]
    rw [← Real.rpow_mul (div_pos hc_pos hnd_pos).le,
      show (1 / β) * (-β) = -1 by field_simp [hβ_pos.ne'],
      Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hc_pos.ne']; ring
  have hb_decay : splicedSlope n p R ≤ β * R ^ (-β - 1) := by
    have hle : (1 + R ^ p') ^ (-(n : ℝ) / p) ≤ R ^ (p' * (-(n : ℝ) / p)) := by
      rw [Real.rpow_mul hR.le]
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR _) (by linarith)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn_pos.le) hp0.le)
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hR]; congr 2
    dsimp only [p', β]; field_simp [hp0.ne', hp1_pos.ne']; ring
  exact ⟨hb_pos, hc_pos, hd_neg, hR_hat_pos, htail_Rhat, hb_decay⟩

/-- Positivity of the outer support radius `splicedRadius n p R δ` under the sharp tail-shift
threshold `1 < (((n - p) / (p - 1)) + 1) * δ * R ^ (p / (p - 1) - 1)` for `1 < p < n`, `0 < R`,
and `0 < δ`. -/
public theorem splicedRadius_pos {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1)) :
    0 < splicedRadius n p R δ :=
  (spliced_tail_params hp1 hpn hR hδ hsharp).2.2.2.1

private lemma spliced_params {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1))) :
    0 < splicedSlope n p R ∧ 0 < splicedTailCoeff n p R δ ∧
    0 < talentiBubbleProfile n p R - splicedSlope n p R * δ ∧
    R + δ < splicedRadius n p R δ ∧
    splicedTailCoeff n p R δ * splicedRadius n p R δ ^ (-(((n : ℝ) - p) / (p - 1))) +
      splicedTailShift n p R δ = 0 ∧
    splicedSlope n p R ≤ (((n : ℝ) - p) / (p - 1)) * R ^ (-(((n : ℝ) - p) / (p - 1)) - 1) := by
  obtain ⟨hb_pos, hc_pos, hd_neg, -, htail_Rhat, hb_decay⟩ :=
    spliced_tail_params hp1 hpn hR hδ hsharp
  set β : ℝ := ((n : ℝ) - p) / (p - 1); set p' : ℝ := p / (p - 1)
  have hp1_pos := sub_pos.mpr hp1
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) hp1_pos
  have hRδ_pos : 0 < R + δ := add_pos hR hδ
  have hbp := one_add_rpow_pos (p := p) hR.le
  have hvRb_eq : talentiBubbleProfile n p R - splicedSlope n p R * δ =
      (1 + R ^ p' - β * δ * R ^ (p' - 1)) * (1 + R ^ p') ^ (-(n : ℝ) / p) := by
    rw [talentiBubbleProfile_eq_mul_neg_div hp1 hR.le]; dsimp only [splicedSlope]; ring
  have hvRb_pos : 0 < talentiBubbleProfile n p R - splicedSlope n p R * δ := by
    rw [hvRb_eq]
    exact mul_pos (sub_pos.mpr hcollar) (Real.rpow_pos_of_pos hbp _)
  have hnd_pos : 0 < -splicedTailShift n p R δ := neg_pos.mpr hd_neg
  have hR_hat_gt : R + δ < splicedRadius n p R δ := by
    have hlt : (R + δ) ^ β < splicedTailCoeff n p R δ / (-splicedTailShift n p R δ) := by
      rw [lt_div_iff₀ hnd_pos]
      have hsub : splicedTailCoeff n p R δ * (R + δ) ^ (-β) =
          (talentiBubbleProfile n p R - splicedSlope n p R * δ) + (-splicedTailShift n p R δ) := by
        dsimp only [splicedTailShift]; ring
      have hmul := mul_lt_mul_of_pos_left (by linarith :
          -splicedTailShift n p R δ < splicedTailCoeff n p R δ * (R + δ) ^ (-β))
        (Real.rpow_pos_of_pos hRδ_pos β)
      rwa [← mul_assoc, mul_comm ((R + δ) ^ β) (splicedTailCoeff n p R δ), mul_assoc,
        ← Real.rpow_add hRδ_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
    calc R + δ = ((R + δ) ^ β) ^ (1 / β) := by
          rw [← Real.rpow_mul hRδ_pos.le, mul_one_div_cancel hβ_pos.ne', Real.rpow_one]
      _ < splicedRadius n p R δ :=
          Real.rpow_lt_rpow (Real.rpow_nonneg hRδ_pos.le _) hlt (one_div_pos.mpr hβ_pos)
  exact ⟨hb_pos, hc_pos, hvRb_pos, hR_hat_gt, htail_Rhat, hb_decay⟩

/-- Strict ordering `R + δ < splicedRadius n p R δ` under the sharp tail-shift and
collar-positivity conditions. -/
public theorem add_lt_splicedRadius {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1))) :
    R + δ < splicedRadius n p R δ :=
  (spliced_params hp1 hpn hR hδ hsharp hcollar).2.2.2.1

private lemma splicedProfile_continuity {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1))) :
    splicedProfile n p R δ (splicedRadius n p R δ) = 0 ∧
    (∀ r ∈ Ico 0 (splicedRadius n p R δ), 0 < splicedProfile n p R δ r) ∧
    (∀ r ∈ Icc 0 (splicedRadius n p R δ), 0 ≤ splicedProfile n p R δ r) ∧
    (∀ r ∈ Icc 0 (splicedRadius n p R δ), splicedProfileDeriv n p R δ r ≤ 0) ∧
    ContinuousOn (splicedProfile n p R δ) (Icc 0 (splicedRadius n p R δ)) ∧
    ContinuousOn (splicedProfileDeriv n p R δ) (Icc 0 (splicedRadius n p R δ)) := by
  obtain ⟨hb_pos, hc_pos, hvRb_pos, hR_hat_gt, htail_Rhat, -⟩ :=
    spliced_params hp1 hpn hR hδ hsharp hcollar
  set β : ℝ := ((n : ℝ) - p) / (p - 1); set p' : ℝ := p / (p - 1)
  set R_hat : ℝ := splicedRadius n p R δ
  have hp1_pos := sub_pos.mpr hp1; have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) hp1_pos
  have hp'1 : 0 < p' - 1 := sub_pos.mpr ((one_lt_div hp1_pos).mpr (by linarith))
  have hRδ_pos : 0 < R + δ := add_pos hR hδ
  have hw_Rhat : splicedProfile n p R δ R_hat = 0 := by
    simp only [splicedProfile, not_le.mpr (by linarith : R < R_hat), not_le.mpr hR_hat_gt,
      ↓reduceIte]; exact htail_Rhat
  have hw_pos : ∀ r ∈ Ico 0 R_hat, 0 < splicedProfile n p R δ r := fun r hr ↦ by
    dsimp only [splicedProfile]; split_ifs with h1 h2
    · exact talentiBubbleProfile_pos n p hr.1
    · dsimp only [splicedIntercept]
      have : splicedSlope n p R * r ≤ splicedSlope n p R * (R + δ) :=
        mul_le_mul_of_nonneg_left h2 hb_pos.le
      linarith
    · push Not at h2
      have hmul := mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow_of_neg (hRδ_pos.trans h2) hr.2 (neg_lt_zero.mpr hβ_pos)) hc_pos
      dsimp only [β] at hmul htail_Rhat; linarith
  have hw_nn : ∀ r ∈ Icc 0 R_hat, 0 ≤ splicedProfile n p R δ r := fun r hr ↦
    (eq_or_lt_of_le hr.2).elim (fun h ↦ by simp [h, hw_Rhat]) fun h ↦ (hw_pos r ⟨hr.1, h⟩).le
  have hw'_nonpos : ∀ r ∈ Icc 0 R_hat, splicedProfileDeriv n p R δ r ≤ 0 := fun r hr ↦ by
    dsimp only [splicedProfileDeriv]; split_ifs with h1 h0 h2
    · exact le_rfl
    · rw [deriv_talentiBubbleProfile hp1 (not_le.mp h0)]
      have := one_add_rpow_pos (p := p) hr.1
      linarith [mul_nonneg (mul_nonneg hβ_pos.le (Real.rpow_nonneg hr.1 (p / (p - 1) - 1)))
        (Real.rpow_nonneg this.le (-(n : ℝ) / p))]
    · linarith
    · linarith [mul_nonneg (mul_nonneg hβ_pos.le hc_pos.le)
        (Real.rpow_nonneg (hRδ_pos.trans (not_le.mp h2)).le (-β - 1))]
  have hv'_cont : ContinuousOn
      (fun r : ℝ ↦ if r ≤ 0 then (0 : ℝ) else deriv (talentiBubbleProfile n p) r) (Icc 0 R) := by
    refine (((continuousOn_const (c := -β)).mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp'1.le)).mul
      ((continuousOn_one_add_rpow_rpow (-(n : ℝ) / p) hp1).mono
        Icc_subset_Ici_self)).congr fun r hr ↦ ?_
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp [Real.zero_rpow hp'1.ne']
    · simp only [not_le.mpr hr_pos, ↓reduceIte, deriv_talentiBubbleProfile hp1 hr_pos,
        Pi.mul_apply, id_eq, β, p', neg_mul]
  have hw'_cont : ContinuousOn (splicedProfileDeriv n p R δ) (Icc 0 R_hat) := by
    refine continuousOn_three_piece hR.le (by linarith) hR_hat_gt.le hv'_cont
      continuousOn_const
      ((continuousOn_const (c := -β * splicedTailCoeff n p R δ)).mul
        (continuousOn_id.rpow_const (p := -β - 1) fun r (hr : r ∈ Icc (R + δ) R_hat) ↦
          Or.inl (hRδ_pos.trans_le hr.1).ne'))
      (by simp [not_le.mpr hR, deriv_talentiBubbleProfile (n := n) hp1 hR,
        splicedSlope, neg_mul]) ?_
    change -splicedSlope n p R =
      -β * (splicedSlope n p R / β * (R + δ) ^ (β + 1)) * (R + δ) ^ (-β - 1)
    rw [show -β * (splicedSlope n p R / β * (R + δ) ^ (β + 1)) * (R + δ) ^ (-β - 1) =
        -β * (splicedSlope n p R / β) * ((R + δ) ^ (β + 1) * (R + δ) ^ (-β - 1)) by ring,
      ← Real.rpow_add hRδ_pos, show β + 1 + (-β - 1) = 0 by ring, Real.rpow_zero, mul_one]
    field_simp [hβ_pos.ne']
  have hw_cont : ContinuousOn (splicedProfile n p R δ) (Icc 0 R_hat) :=
    continuousOn_three_piece hR.le (by linarith) hR_hat_gt.le
      (((continuousOn_one_add_rpow_rpow ((p - (n : ℝ)) / p) hp1).mono Icc_subset_Ici_self).congr
        fun r _ ↦ talentiBubbleProfile_def n p r)
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      ((continuousOn_const.mul (continuousOn_id.rpow_const (p := -β)
        fun r (hr : r ∈ Icc (R + δ) R_hat) ↦ Or.inl (hRδ_pos.trans_le hr.1).ne')).add
        continuousOn_const)
      (by dsimp only [splicedIntercept]; ring)
      (by dsimp only [splicedIntercept, splicedTailShift, β]; ring)
  exact ⟨hw_Rhat, hw_pos, hw_nn, hw'_nonpos, hw_cont, hw'_cont⟩

private lemma splicedProfile_lipschitz {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1))) :
    (∀ r ∈ Ioo 0 (splicedRadius n p R δ) \ ({R, R + δ} : Set ℝ),
      HasDerivAt (splicedProfile n p R δ) (splicedProfileDeriv n p R δ r) r) ∧
    ∃ K : ℝ≥0, LipschitzOnWith K (splicedProfile n p R δ) (Icc 0 (splicedRadius n p R δ)) := by
  obtain ⟨-, -, -, -, hw_cont, hw'_cont⟩ :=
    splicedProfile_continuity hp1 hpn hR hδ hsharp hcollar
  set β : ℝ := ((n : ℝ) - p) / (p - 1); set R_hat : ℝ := splicedRadius n p R δ
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) (sub_pos.mpr hp1)
  have hRδ_pos : 0 < R + δ := add_pos hR hδ
  have hmid : ∀ r, HasDerivAt (fun t ↦ splicedIntercept n p R - splicedSlope n p R * t)
      (-splicedSlope n p R) r := fun r ↦
    ((hasDerivAt_const r _).sub ((hasDerivAt_id r).const_mul _)).congr_deriv (by ring)
  have htail : ∀ {r}, 0 < r → HasDerivAt
      (fun t ↦ splicedTailCoeff n p R δ * t ^ (-β) + splicedTailShift n p R δ)
      (-β * splicedTailCoeff n p R δ * r ^ (-β - 1)) r := fun hr ↦
    (((Real.hasDerivAt_rpow_const (p := -β) (Or.inl hr.ne')).const_mul _).add_const _).congr_deriv
      (by ring)
  have hw_deriv_off : ∀ r ∈ Ioo 0 R_hat \ ({R, R + δ} : Set ℝ),
      HasDerivAt (splicedProfile n p R δ) (splicedProfileDeriv n p R δ r) r := by
    rintro r ⟨hr, hne⟩
    rcases lt_trichotomy r R with hlt | rfl | hgt
    · simp only [splicedProfileDeriv, hlt.le, not_le.mpr hr.1, ↓reduceIte,
        deriv_talentiBubbleProfile hp1 hr.1]
      exact (hasDerivAt_talentiBubbleProfile (n := n) hp1 hr.1).congr_of_eventuallyEq
        (Filter.mem_of_superset (Iio_mem_nhds hlt) fun t (ht : t < R) ↦ by
          simp [splicedProfile, ht.le])
    · exact (hne (Or.inl rfl)).elim
    · rcases lt_trichotomy r (R + δ) with hlt2 | rfl | hgt2
      · simp only [splicedProfileDeriv, not_le.mpr hgt, hlt2.le, ↓reduceIte]
        exact (hmid r).congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds hgt hlt2)
          fun t (ht : R < t ∧ t < R + δ) ↦ by simp [splicedProfile, not_le.mpr ht.1, ht.2.le])
      · exact (hne (Or.inr rfl)).elim
      · simp only [splicedProfileDeriv, not_le.mpr hgt, not_le.mpr hgt2, ↓reduceIte]
        exact (htail hr.1).congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds hgt2)
          fun t (ht : R + δ < t) ↦ by
            simp [splicedProfile, not_le.mpr (by linarith : R < t), not_le.mpr ht, β])
  have hw_deriv_right : ∀ r ∈ Ioo 0 R_hat,
      HasDerivWithinAt (splicedProfile n p R δ) (splicedProfileDeriv n p R δ r) (Ioi r) r := by
    intro r hr; by_cases hne : r ∈ ({R, R + δ} : Set ℝ)
    · rcases hne with hr_eq | hr_eq <;> rw [hr_eq]
      · simp only [splicedProfileDeriv, le_rfl, not_le.mpr hR, ↓reduceIte,
          deriv_talentiBubbleProfile (n := n) hp1 hR, neg_mul]
        exact (hmid R).hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : R < R + δ))
            fun t (ht : R < t ∧ t < R + δ) ↦ by simp [splicedProfile, not_le.mpr ht.1, ht.2.le])
          (by simp [splicedProfile, splicedIntercept])
      · have hd1 : splicedProfileDeriv n p R δ (R + δ) =
            -β * splicedTailCoeff n p R δ * (R + δ) ^ (-β - 1) := by
          simp only [splicedProfileDeriv, not_le.mpr (by linarith : R < R + δ), le_rfl, ↓reduceIte]
          change -splicedSlope n p R =
            -β * (splicedSlope n p R / β * (R + δ) ^ (β + 1)) * (R + δ) ^ (-β - 1)
          rw [show -β * (splicedSlope n p R / β * (R + δ) ^ (β + 1)) * (R + δ) ^ (-β - 1) =
              -β * (splicedSlope n p R / β) * ((R + δ) ^ (β + 1) * (R + δ) ^ (-β - 1)) by ring,
            ← Real.rpow_add hRδ_pos, show β + 1 + (-β - 1) = 0 by ring, Real.rpow_zero, mul_one]
          field_simp [hβ_pos.ne']
        rw [hd1]
        exact (htail hRδ_pos).hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.mem_of_superset self_mem_nhdsWithin fun t (ht : R + δ < t) ↦ by
            simp [splicedProfile, not_le.mpr (by linarith : R < t), not_le.mpr ht, β])
          (by simp only [splicedProfile, not_le.mpr (by linarith : R < R + δ), le_rfl, ↓reduceIte,
            splicedIntercept, splicedTailShift, β]; ring)
    · exact (hw_deriv_off r ⟨hr, hne⟩).hasDerivWithinAt
  obtain ⟨M_d, hM_d⟩ := isCompact_Icc.exists_bound_of_continuousOn hw'_cont
  refine ⟨hw_deriv_off, ⟨max M_d 0, le_max_right _ _⟩,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
  have hsub := Icc_subset_Icc hx.1 hy.2
  have hftc : splicedProfile n p R δ y - splicedProfile n p R δ x =
      ∫ t in x..y, splicedProfileDeriv n p R δ t :=
    (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy (hw_cont.mono hsub)
      (fun t ht ↦ hw_deriv_right t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩)
      ((hw'_cont.mono hsub).intervalIntegrable_of_Icc hxy)).symm
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (splicedProfile n p R δ x), abs_sub_comm x,
    abs_of_nonneg (sub_nonneg.mpr hxy), hftc, ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
    rw [uIoc_of_le hxy] at ht
    exact (hM_d t ⟨hx.1.trans ht.1.le, ht.2.trans hy.2⟩).trans (le_max_left M_d 0)).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; rfl)

private lemma splicedPotential_nonneg_of_le {n : ℕ} {p R δ r : ℝ} (hp1 : 1 < p)
    (hpn : p < (n : ℝ)) (hR : 0 ≤ R)
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) ≤ 1 + R ^ (p / (p - 1)))
    (hr : 0 ≤ r) :
    0 ≤ splicedPotentialProfile n p R δ r := by
  set β : ℝ := ((n : ℝ) - p) / (p - 1); set p' : ℝ := p / (p - 1)
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp1_pos := sub_pos.mpr hp1
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) hp1_pos
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hb_nn : 0 ≤ splicedSlope n p R := by
    dsimp only [splicedSlope]; exact mul_nonneg (mul_nonneg hβ_pos.le
      (Real.rpow_nonneg hR _)) (Real.rpow_nonneg (one_add_rpow_pos (p := p) hR).le _)
  have hvRb_nn : 0 ≤ talentiBubbleProfile n p R - splicedSlope n p R * δ := by
    rw [talentiBubbleProfile_eq_mul_neg_div hp1 hR]
    have h1 : (1 + R ^ p') * (1 + R ^ p') ^ (-(n : ℝ) / p) - splicedSlope n p R * δ =
        (1 + R ^ p' - β * δ * R ^ (p' - 1)) * (1 + R ^ p') ^ (-(n : ℝ) / p) := by
      dsimp only [splicedSlope]; ring
    rw [h1]
    exact mul_nonneg (sub_nonneg.mpr hcollar) (Real.rpow_nonneg (one_add_rpow_pos (p := p) hR).le _)
  dsimp only [splicedPotentialProfile]; split_ifs with h1 h2
  · rw [talentiPotentialProfile_def]; have := one_add_rpow_pos (p := p) hr; positivity
  · have habr : 0 ≤ splicedIntercept n p R - splicedSlope n p R * r := by
      dsimp only [splicedIntercept]
      linarith [mul_le_mul_of_nonneg_left h2.le hb_nn]
    have hr_pos : 0 < r := hR.trans_lt (not_le.mp h1)
    exact div_nonneg (mul_nonneg hn1_nn (Real.rpow_nonneg hb_nn _))
      (mul_nonneg hr_pos.le (Real.rpow_nonneg habr _))
  · exact le_rfl

/-- Nonnegativity of `splicedPotentialProfile n p R δ r` on `[0, ∞)` under the sharp
collar-positivity bound. -/
public theorem splicedPotentialProfile_nonneg {n : ℕ} {p R δ r : ℝ} (hp1 : 1 < p)
    (hpn : p < (n : ℝ)) (hR : 0 ≤ R)
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) ≤ 1 + R ^ (p / (p - 1)))
    (hr : 0 ≤ r) :
    0 ≤ splicedPotentialProfile n p R δ r :=
  splicedPotential_nonneg_of_le hp1 hpn hR hcollar hr

private lemma splicedPotential_mid_le {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1))) :
    (∀ r ≥ 0, 0 ≤ splicedPotentialProfile n p R δ r) ∧
    Measurable (splicedPotentialProfile n p R δ) ∧
    (∀ r ∈ Ioc R (R + δ), splicedPotentialProfile n p R δ r ≤
      ((n : ℝ) - 1) * ((((n : ℝ) - p) / (p - 1)) * R ^ (p / (p - 1) - 1) /
        (1 + R ^ (p / (p - 1)) - (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1))) ^
          (p - 1) / R) := by
  obtain ⟨hb_pos, -, hvRb_pos, -, -, -⟩ := spliced_params hp1 hpn hR hδ hsharp hcollar
  set β : ℝ := ((n : ℝ) - p) / (p - 1); set p' : ℝ := p / (p - 1)
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp1_pos := sub_pos.mpr hp1
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) hp1_pos
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hV_rad_nn : ∀ r ≥ 0, 0 ≤ splicedPotentialProfile n p R δ r := fun r hr ↦
    splicedPotential_nonneg_of_le hp1 hpn hR.le hcollar.le hr
  have hV_rad_meas : Measurable (splicedPotentialProfile n p R δ) :=
    Measurable.ite measurableSet_Iic (by rw [funext (talentiPotentialProfile_def n p)]; fun_prop)
      (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)
  refine ⟨hV_rad_nn, hV_rad_meas, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · simp only [splicedPotentialProfile, not_le.mpr (by linarith : R < R + δ), lt_irrefl, ↓reduceIte]
    have hden_pos : 0 < 1 + R ^ p' - β * δ * R ^ (p' - 1) := sub_pos.mpr hcollar
    positivity
  · simp only [splicedPotentialProfile, not_le.mpr hr.1, hlt, ↓reduceIte]
    have habr : talentiBubbleProfile n p R - splicedSlope n p R * δ ≤
        splicedIntercept n p R - splicedSlope n p R * r := by
      dsimp only [splicedIntercept]; linarith [mul_le_mul_of_nonneg_left hr.2 hb_pos.le]
    have habr_pos := hvRb_pos.trans_le habr
    have hratio : splicedSlope n p R / (talentiBubbleProfile n p R - splicedSlope n p R * δ) =
        β * R ^ (p' - 1) / (1 + R ^ p' - β * δ * R ^ (p' - 1)) := by
      have hbp := one_add_rpow_pos (p := p) hR.le
      rw [talentiBubbleProfile_eq_mul_neg_div hp1 hR.le]
      have hfac : (1 + R ^ p') * (1 + R ^ p') ^ (-(n : ℝ) / p) - splicedSlope n p R * δ =
          (1 + R ^ p' - β * δ * R ^ (p' - 1)) * (1 + R ^ p') ^ (-(n : ℝ) / p) := by
        dsimp only [splicedSlope]; ring
      rw [hfac, show splicedSlope n p R = β * R ^ (p' - 1) * (1 + R ^ p') ^ (-(n : ℝ) / p) from rfl]
      field_simp [(Real.rpow_pos_of_pos hbp (-(n : ℝ) / p)).ne']
    have hpow_le : (splicedSlope n p R / (splicedIntercept n p R - splicedSlope n p R * r)) ^
        (p - 1) ≤ (β * R ^ (p' - 1) / (1 + R ^ p' - β * δ * R ^ (p' - 1))) ^ (p - 1) := by
      rw [← hratio]
      exact Real.rpow_le_rpow (div_nonneg hb_pos.le habr_pos.le)
        (div_le_div_of_nonneg_left hb_pos.le hvRb_pos habr) hp1_pos.le
    have hr_inv : r⁻¹ ≤ R⁻¹ := inv_anti₀ hR hr.1.le
    calc ((n : ℝ) - 1) * splicedSlope n p R ^ (p - 1) /
            (r * (splicedIntercept n p R - splicedSlope n p R * r) ^ (p - 1))
        = ((n : ℝ) - 1) * (splicedSlope n p R /
            (splicedIntercept n p R - splicedSlope n p R * r)) ^ (p - 1) * r⁻¹ := by
            rw [Real.div_rpow hb_pos.le habr_pos.le]; ring
      _ ≤ ((n : ℝ) - 1) * (β * R ^ (p' - 1) / (1 + R ^ p' - β * δ * R ^ (p' - 1))) ^
            (p - 1) * R⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hn1_nn) hr_inv
              (inv_nonneg.mpr (hR.trans hr.1).le)
              (mul_nonneg hn1_nn (Real.rpow_nonneg (by
                have := sub_pos.mpr hcollar; positivity) _))
      _ = ((n : ℝ) - 1) * (β * R ^ (p' - 1) / (1 + R ^ p' - β * δ * R ^ (p' - 1))) ^
            (p - 1) / R := by ring

private lemma splicedPotential_bounds {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1))) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ splicedPotentialProfile n p R δ ‖x‖)
      (ENNReal.ofReal ((n : ℝ) / p))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ))) ∧
    (eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ splicedPotentialProfile n p R δ ‖x‖)
        (ENNReal.ofReal ((n : ℝ) / p))
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ)))).toReal ^
          ((n : ℝ) / p) ≤
      sphereArea n *
        ((∫ r in Ioi (0 : ℝ), talentiPotentialProfile n p r ^ ((n : ℝ) / p) * r ^ (n - 1)) +
          δ * (((n : ℝ) - 1) * ((((n : ℝ) - p) / (p - 1)) * R ^ (p / (p - 1) - 1) /
            (1 + R ^ (p / (p - 1)) - (((n : ℝ) - p) / (p - 1)) * δ *
              R ^ (p / (p - 1) - 1))) ^ (p - 1) / R) ^ ((n : ℝ) / p) * (R + δ) ^ (n - 1)) := by
  obtain ⟨-, -, -, hR_hat_gt, -, -⟩ := spliced_params hp1 hpn hR hδ hsharp hcollar
  obtain ⟨hV_rad_nn, hV_rad_meas, hV_mid_bound⟩ :=
    splicedPotential_mid_le hp1 hpn hR hδ hsharp hcollar
  set β : ℝ := ((n : ℝ) - p) / (p - 1); set R_hat : ℝ := splicedRadius n p R δ
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ splicedPotentialProfile n p R δ ‖x‖
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) (sub_pos.mpr hp1)
  have hRδ_pos : 0 < R + δ := add_pos hR hδ
  have hnp_pos : 0 < (n : ℝ) / p := div_pos hn_pos hp0
  have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ hV_rad_nn ‖x‖ (norm_nonneg x)
  have hpot_Ioi : IntegrableOn
      (fun r : ℝ ↦ talentiPotentialProfile n p r ^ ((n : ℝ) / p) * r ^ (n - 1)) (Ioi 0) volume := by
    set C₀ : ℝ := (n : ℝ) * β ^ (p - 1)
    have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
    exact IntegrableOn.congr_fun
      ((integrableOn_talentiBubbleLq hp1 hpn).const_mul (C₀ ^ ((n : ℝ) / p))) (fun r hr ↦ by
        have hbp := one_add_rpow_pos (p := p) hr.out.le
        rw [talentiBubbleProfile_def, ← Real.rpow_mul hbp.le,
          show (p - (n : ℝ)) / p * ((n : ℝ) * p / ((n : ℝ) - p)) = -(n : ℝ) by
            field_simp [hp0.ne', (sub_pos.mpr hpn).ne']; ring,
          talentiPotentialProfile_def, Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hbp.le _),
          ← Real.rpow_mul hbp.le, show -p * ((n : ℝ) / p) = -(n : ℝ) by field_simp [hp0.ne']]; ring)
      measurableSet_Ioi
  have hint1 : IntegrableOn
      (fun r : ℝ ↦ splicedPotentialProfile n p R δ r ^ ((n : ℝ) / p) * r ^ (n - 1))
      (Ioc 0 R) volume :=
    (hpot_Ioi.mono_set Ioc_subset_Ioi_self).congr_fun
      (fun r hr ↦ by simp [splicedPotentialProfile, hr.2]) measurableSet_Ioc
  set M_V : ℝ := ((n : ℝ) - 1) * (β * R ^ (p / (p - 1) - 1) /
    (1 + R ^ (p / (p - 1)) - β * δ * R ^ (p / (p - 1) - 1))) ^ (p - 1) / R
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hden_pos : 0 < 1 + R ^ (p / (p - 1)) - β * δ * R ^ (p / (p - 1) - 1) :=
    sub_pos.mpr hcollar
  have hMV_nn : 0 ≤ M_V := by dsimp only [M_V]; positivity
  have hint2 : IntegrableOn
      (fun r : ℝ ↦ splicedPotentialProfile n p R δ r ^ ((n : ℝ) / p) * r ^ (n - 1))
      (Ioc R (R + δ)) volume := by
    refine (integrableOn_const (C := M_V ^ ((n : ℝ) / p) * (R + δ) ^ (n - 1)) (by simp)).mono'
      (((hV_rad_meas.pow_const _).mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 := (hR.trans hr.1).le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hV_rad_nn r hr0) _) (pow_nonneg hr0 _))]
    exact mul_le_mul (Real.rpow_le_rpow (hV_rad_nn r hr0) (hV_mid_bound r hr) hnp_pos.le)
      (pow_le_pow_left₀ hr0 hr.2 _) (pow_nonneg hr0 _) (Real.rpow_nonneg hMV_nn _)
  have hint3 : IntegrableOn
      (fun r : ℝ ↦ splicedPotentialProfile n p R δ r ^ ((n : ℝ) / p) * r ^ (n - 1))
      (Ioc (R + δ) R_hat) volume :=
    (integrableOn_zero (s := Ioc (R + δ) R_hat)).congr_fun (fun r hr ↦ by
      simp [splicedPotentialProfile, not_le.mpr (by linarith [hr.1] : R < r), not_lt.mpr hr.1.le,
        Real.zero_rpow hnp_pos.ne']) measurableSet_Ioc
  have hint_all : IntegrableOn
      (fun r : ℝ ↦ splicedPotentialProfile n p R δ r ^ ((n : ℝ) / p) * r ^ (n - 1))
      (Ioc 0 R_hat) volume := by
    rw [← Ioc_union_Ioc_eq_Ioc hRδ_pos.le hR_hat_gt.le,
      ← Ioc_union_Ioc_eq_Ioc hR.le (by linarith)]
    exact (hint1.union hint2).union hint3
  have hV_rad_le :
      ∫ r in Ioc 0 R_hat, splicedPotentialProfile n p R δ r ^ ((n : ℝ) / p) * r ^ (n - 1) ≤
        (∫ r in Ioi (0 : ℝ), talentiPotentialProfile n p r ^ ((n : ℝ) / p) * r ^ (n - 1)) +
          δ * M_V ^ ((n : ℝ) / p) * (R + δ) ^ (n - 1) := by
    rw [setIntegral_Ioc_three hR.le (by linarith) hR_hat_gt.le hint1 hint2 hint3,
      setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Ioc (R + δ) R_hat) ↦ by
        simp [splicedPotentialProfile, not_le.mpr (by linarith [hr.1] : R < r),
          not_lt.mpr hr.1.le, Real.zero_rpow hnp_pos.ne'], add_zero]
    refine add_le_add ?_ ?_
    · rw [setIntegral_congr_fun measurableSet_Ioc
        (g := fun r ↦ talentiPotentialProfile n p r ^ ((n : ℝ) / p) * r ^ (n - 1))
        fun r hr ↦ by simp [splicedPotentialProfile, hr.2]]
      refine setIntegral_mono_set hpot_Ioi ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)
        (Eventually.of_forall Ioc_subset_Ioi_self)
      have htp : 0 ≤ talentiPotentialProfile n p r := by
        rw [talentiPotentialProfile_def]; have := one_add_rpow_pos (p := p) hr.out.le; positivity
      exact mul_nonneg (Real.rpow_nonneg htp _) (pow_nonneg hr.out.le _)
    · exact (setIntegral_mono_on hint2
        (integrableOn_const (C := M_V ^ ((n : ℝ) / p) * (R + δ) ^ (n - 1)) (by simp))
        measurableSet_Ioc fun r hr ↦
        mul_le_mul (Real.rpow_le_rpow (hV_rad_nn r (hR.trans hr.1).le) (hV_mid_bound r hr)
          hnp_pos.le) (pow_le_pow_left₀ (hR.trans hr.1).le hr.2 _)
          (pow_nonneg (hR.trans hr.1).le _) (Real.rpow_nonneg hMV_nn _)).trans_eq (by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]; ring)
  have hVm :
      AEStronglyMeasurable V (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)) :=
    (hV_rad_meas.comp measurable_norm).aestronglyMeasurable
  have hV_memLp : MemLp V (ENNReal.ofReal ((n : ℝ) / p))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)) := by
    rw [← integrable_norm_rpow_iff hVm (ENNReal.ofReal_pos.mpr hnp_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hnp_pos.le]
    exact (integrableOn_radial_of_integrableOn hn hint_all).congr_fun
      (fun x _ ↦ by dsimp only [V]; rw [Real.norm_of_nonneg (hV_nn x)]) measurableSet_ball
  refine ⟨hV_memLp, ?_⟩
  rw [hV_memLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hnp_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnp_pos.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ hnp_pos.ne',
    Real.rpow_one, setIntegral_congr_fun measurableSet_ball
      (g := fun x ↦ splicedPotentialProfile n p R δ ‖x‖ ^ ((n : ℝ) / p))
      (fun x _ ↦ by dsimp only [V]; rw [Real.norm_of_nonneg (hV_nn x)]),
    setIntegral_fun_norm_ball hn R_hat (fun r ↦ splicedPotentialProfile n p R δ r ^ ((n : ℝ) / p)),
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_comm _ _]
  exact mul_le_mul_of_nonneg_left hV_rad_le (sphereArea_pos hn).le

/-- Membership of `x ↦ splicedPotentialProfile n p R δ ‖x‖` in
`L^{n/p}(B_{splicedRadius n p R δ}(0))`. -/
public theorem memLp_splicedPotentialProfile {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1))) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ splicedPotentialProfile n p R δ ‖x‖)
      (ENNReal.ofReal ((n : ℝ) / p))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ))) :=
  (splicedPotential_bounds hp1 hpn hR hδ hsharp hcollar).1

/-- Explicit collar upper bound on `‖V_w‖_{L^{n/p}(B_{splicedRadius n p R δ}(0))}^{n/p}`. -/
public theorem eLpNorm_splicedPotentialProfile_rpow_le {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p)
    (hpn : p < (n : ℝ)) (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1))) :
    (eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ splicedPotentialProfile n p R δ ‖x‖)
        (ENNReal.ofReal ((n : ℝ) / p))
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ)))).toReal ^
          ((n : ℝ) / p) ≤
      (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ((∫ r in Ioi (0 : ℝ), talentiPotentialProfile n p r ^ ((n : ℝ) / p) * r ^ (n - 1)) +
          δ * (((n : ℝ) - 1) * ((((n : ℝ) - p) / (p - 1)) * R ^ (p / (p - 1) - 1) /
            (1 + R ^ (p / (p - 1)) - (((n : ℝ) - p) / (p - 1)) * δ *
              R ^ (p / (p - 1) - 1))) ^ (p - 1) / R) ^ ((n : ℝ) / p) * (R + δ) ^ (n - 1)) :=
  (splicedPotential_bounds hp1 hpn hR hδ hsharp hcollar).2

private lemma spliced_grad_integral_le {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1))) :
    let β := ((n : ℝ) - p) / (p - 1)
    ∫ r in Ioc 0 (splicedRadius n p R δ), |splicedProfileDeriv n p R δ r| ^ p * r ^ (n - 1) ≤
      talentiBubbleGradIntegral n p + δ * β ^ p * (1 + δ / R) ^ (n - 1) * R ^ (-β - 1) +
        β ^ (p - 1) * (1 + δ / R) ^ (p * (β + 1)) * R ^ (-β) := by
  intro β
  obtain ⟨hb_pos, hc_pos, -, hR_hat_gt, -, hb_decay⟩ :=
    spliced_params hp1 hpn hR hδ hsharp hcollar
  obtain ⟨-, -, -, -, -, hw'_cont⟩ := splicedProfile_continuity hp1 hpn hR hδ hsharp hcollar
  set R_hat : ℝ := splicedRadius n p R δ
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  have hp1_pos := sub_pos.mpr hp1; have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) hp1_pos
  have hRδ_pos : 0 < R + δ := add_pos hR hδ
  have hRδ_eq : R + δ = R * (1 + δ / R) := by field_simp [hR.ne']
  have h1δR_nn : 0 ≤ 1 + δ / R := by positivity
  have hint_w' : IntegrableOn
      (fun r : ℝ ↦ |splicedProfileDeriv n p R δ r| ^ p * r ^ (n - 1)) (Ioc 0 R_hat) volume :=
    ((((continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).comp_continuousOn hw'_cont).mul
      (continuous_pow (n - 1)).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [setIntegral_Ioc_three hR.le (by linarith) hR_hat_gt.le
    (hint_w'.mono_set (Ioc_subset_Ioc_right (by linarith [hR_hat_gt.le])))
    (hint_w'.mono_set (Ioc_subset_Ioc hR.le hR_hat_gt.le))
    (hint_w'.mono_set (Ioc_subset_Ioc_left hRδ_pos.le))]
  have hg1 : ∫ r in Ioc 0 R, |splicedProfileDeriv n p R δ r| ^ p * r ^ (n - 1) ≤
      talentiBubbleGradIntegral n p := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun r ↦ |deriv (talentiBubbleProfile n p) r| ^ p * r ^ (n - 1))
      fun r hr ↦ by simp [splicedProfileDeriv, hr.2, not_le.mpr hr.1],
      talentiBubbleGradIntegral_def]
    exact setIntegral_mono_set (integrableOn_talentiBubbleGrad hp1 hpn)
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg hr.out.le _))
      (Eventually.of_forall Ioc_subset_Ioi_self)
  have hg2 : ∫ r in Ioc R (R + δ), |splicedProfileDeriv n p R δ r| ^ p * r ^ (n - 1) ≤
      δ * β ^ p * (1 + δ / R) ^ (n - 1) * R ^ (-β - 1) := by
    have h1 : ∫ r in Ioc R (R + δ), |splicedProfileDeriv n p R δ r| ^ p * r ^ (n - 1) ≤
        δ * splicedSlope n p R ^ p * (R + δ) ^ (n - 1) :=
      (setIntegral_mono_on (hint_w'.mono_set (Ioc_subset_Ioc hR.le hR_hat_gt.le))
        (integrableOn_const (C := splicedSlope n p R ^ p * (R + δ) ^ (n - 1)) (by simp))
        measurableSet_Ioc fun r hr ↦ by
          simp only [splicedProfileDeriv, not_le.mpr hr.1, hr.2, ↓reduceIte, abs_neg,
            abs_of_pos hb_pos]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hR.trans hr.1).le hr.2 _)
            (Real.rpow_nonneg hb_pos.le _)).trans_eq (by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]; ring)
    refine h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hb_pos.le hb_decay hp0.le) hδ.le) (by positivity)).trans_eq ?_)
    rw [hRδ_eq, Real.mul_rpow hβ_pos.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
      mul_pow, ← Real.rpow_natCast R (n - 1),
      show δ * (β ^ p * R ^ ((-β - 1) * p)) * (R ^ (((n - 1 : ℕ) : ℝ)) * (1 + δ / R) ^ (n - 1)) =
        δ * β ^ p * (1 + δ / R) ^ (n - 1) *
          (R ^ ((-β - 1) * p) * R ^ (((n - 1 : ℕ) : ℝ))) by ring,
      ← Real.rpow_add hR, Nat.cast_sub hn, Nat.cast_one]
    congr 2; dsimp only [β]; field_simp [hp1_pos.ne']; ring
  have hg3 : ∫ r in Ioc (R + δ) R_hat, |splicedProfileDeriv n p R δ r| ^ p * r ^ (n - 1) ≤
      β ^ (p - 1) * (1 + δ / R) ^ (p * (β + 1)) * R ^ (-β) := by
    have hexp_tail : (-β - 1) * p + ((n - 1 : ℕ) : ℝ) = -β - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]; dsimp only [β]; field_simp [hp1_pos.ne']; ring
    have hpt : EqOn (fun r : ℝ ↦ |splicedProfileDeriv n p R δ r| ^ p * r ^ (n - 1))
        (fun r : ℝ ↦ (β * splicedTailCoeff n p R δ) ^ p * r ^ (-β - 1)) (Ioc (R + δ) R_hat) :=
      fun r hr ↦ by
        have hr_pos := hRδ_pos.trans hr.1
        simp only [splicedProfileDeriv, not_le.mpr (by linarith [hr.1] : R < r),
          not_le.mpr hr.1, ↓reduceIte]
        rw [show -β * splicedTailCoeff n p R δ * r ^ (-β - 1) =
            -(β * splicedTailCoeff n p R δ * r ^ (-β - 1)) by ring,
          abs_neg, abs_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r (n - 1), mul_assoc,
          ← Real.rpow_add hr_pos, hexp_tail]
    have hftc_rpow : ∫ r in (R + δ)..R_hat, r ^ (-β - 1) ≤ R ^ (-β) / β := by
      have hint_eq : ∫ r in (R + δ)..R_hat, r ^ (-β - 1) =
          (R + δ) ^ (-β) / β - R_hat ^ (-β) / β :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_hat_gt.le
          ((continuousOn_id.rpow_const (p := -β) fun r (hr : r ∈ Icc (R + δ) R_hat) ↦
            Or.inl (hRδ_pos.trans_le hr.1).ne').div_const (-β))
          (fun r hr ↦ ((Real.hasDerivAt_rpow_const (p := -β)
            (Or.inl (hRδ_pos.trans hr.1).ne')).div_const (-β)).congr_deriv
            (by dsimp only [id]; field_simp [hβ_pos.ne']))
          ((continuousOn_id.rpow_const (p := -β - 1) fun r (hr : r ∈ Icc (R + δ) R_hat) ↦
            Or.inl (hRδ_pos.trans_le hr.1).ne').intervalIntegrable_of_Icc hR_hat_gt.le)).trans
          (by dsimp only [id]; field_simp [hβ_pos.ne']; ring)
      rw [hint_eq]
      have h1 : (R + δ) ^ (-β) / β ≤ R ^ (-β) / β := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR (by linarith) (neg_nonpos.mpr hβ_pos.le)) hβ_pos.le
      have h2 : 0 ≤ R_hat ^ (-β) / β := by
        have := hRδ_pos.trans hR_hat_gt; positivity
      linarith
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_const_mul,
      ← intervalIntegral.integral_of_le hR_hat_gt.le]
    have hbc_le : β * splicedTailCoeff n p R δ ≤ β * (1 + δ / R) ^ (β + 1) := by
      dsimp only [splicedTailCoeff]
      rw [show β * (splicedSlope n p R / β * (R + δ) ^ (β + 1)) =
        splicedSlope n p R * (R + δ) ^ (β + 1) by field_simp [hβ_pos.ne'], hRδ_eq,
        Real.mul_rpow hR.le h1δR_nn]
      refine (mul_le_mul_of_nonneg_right hb_decay (by positivity)).trans_eq ?_
      rw [show β * R ^ (-β - 1) * (R ^ (β + 1) * (1 + δ / R) ^ (β + 1)) =
          β * (1 + δ / R) ^ (β + 1) * (R ^ (-β - 1) * R ^ (β + 1)) by ring,
        ← Real.rpow_add hR, show -β - 1 + (β + 1) = 0 by ring, Real.rpow_zero, mul_one]
    refine (mul_le_mul (Real.rpow_le_rpow (by positivity) hbc_le hp0.le) hftc_rpow
      (intervalIntegral.integral_nonneg hR_hat_gt.le fun r hr ↦
        Real.rpow_nonneg (hRδ_pos.le.trans hr.1) _) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hβ_pos.le (by positivity), ← Real.rpow_mul h1δR_nn, mul_comm (β + 1) p,
      show β ^ p * (1 + δ / R) ^ (p * (β + 1)) * (R ^ (-β) / β) =
        (β ^ p / β) * (1 + δ / R) ^ (p * (β + 1)) * R ^ (-β) by ring,
      div_eq_mul_inv, ← Real.rpow_neg_one β, ← Real.rpow_add hβ_pos, show p + -1 = p - 1 by ring]
  linarith

private lemma spliced_flux_piece_eqOn {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1))) :
    let Φ : ℝ → ℝ := fun r ↦ -(|splicedProfileDeriv n p R δ r| ^ (p - 1)) * r ^ (n - 1)
    EqOn Φ (fun r : ℝ ↦ -((((n : ℝ) - p) / (p - 1)) ^ (p - 1)) * r ^ n *
        (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) * (p - 1) / p)) (Ioo 0 R) ∧
    EqOn Φ (fun r : ℝ ↦ -(splicedSlope n p R ^ (p - 1)) * r ^ (n - 1)) (Ioo R (R + δ)) ∧
    EqOn Φ (fun _ : ℝ ↦ -(splicedSlope n p R ^ (p - 1) * (R + δ) ^ (n - 1)))
      (Ioo (R + δ) (splicedRadius n p R δ)) := by
  intro Φ
  obtain ⟨hb_pos, hc_pos, -, -, -, -⟩ := spliced_params hp1 hpn hR hδ hsharp hcollar
  set β : ℝ := ((n : ℝ) - p) / (p - 1)
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp1_pos := sub_pos.mpr hp1
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hpn) hp1_pos
  have hRδ_pos : 0 < R + δ := add_pos hR hδ
  have hβ1_eq : (β + 1) * (p - 1) = (n : ℝ) - 1 := by
    dsimp only [β]; field_simp [hp1_pos.ne']; ring
  refine ⟨fun r hr ↦ ?_,
    fun r hr ↦ by simp [Φ, splicedProfileDeriv, not_le.mpr hr.1, hr.2.le, abs_of_pos hb_pos],
    fun r hr ↦ ?_⟩
  · have hbp := one_add_rpow_pos (p := p) hr.1.le
    have hprod_nn := mul_nonneg hβ_pos.le (Real.rpow_nonneg hr.1.le (p / (p - 1) - 1))
    have hpow_n : r * r ^ (n - 1) = r ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      exact mul_comm _ _
    simp only [Φ, splicedProfileDeriv, hr.2.le, not_le.mpr hr.1, ↓reduceIte,
      deriv_talentiBubbleProfile hp1 hr.1]
    rw [show -β * r ^ (p / (p - 1) - 1) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) =
        -(β * r ^ (p / (p - 1) - 1) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hprod_nn (Real.rpow_nonneg hbp.le _)),
      Real.mul_rpow hprod_nn (Real.rpow_nonneg hbp.le _),
      Real.mul_rpow hβ_pos.le (Real.rpow_nonneg hr.1.le _), ← Real.rpow_mul hr.1.le,
      ← Real.rpow_mul hbp.le,
      show (p / (p - 1) - 1) * (p - 1) = 1 by field_simp [hp1_pos.ne']; ring,
      Real.rpow_one, show -(n : ℝ) / p * (p - 1) = -(n : ℝ) * (p - 1) / p by ring]
    linear_combination
      -(β ^ (p - 1) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) * (p - 1) / p)) * hpow_n
  · have hr_pos := hRδ_pos.trans hr.1
    simp only [Φ, splicedProfileDeriv, not_le.mpr (by linarith [hr.1] : R < r),
      not_le.mpr hr.1, ↓reduceIte]
    rw [show -β * splicedTailCoeff n p R δ * r ^ (-β - 1) =
        -(β * splicedTailCoeff n p R δ * r ^ (-β - 1)) by ring, abs_neg,
      abs_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r (n - 1), neg_mul, mul_assoc,
      ← Real.rpow_add hr_pos,
      show (-β - 1) * (p - 1) + ((n - 1 : ℕ) : ℝ) = 0 by
        rw [Nat.cast_sub hn, Nat.cast_one]; linear_combination -hβ1_eq,
      Real.rpow_zero, mul_one,
      show β * splicedTailCoeff n p R δ = splicedSlope n p R * (R + δ) ^ (β + 1) by
        change β * (splicedSlope n p R / β * (R + δ) ^ (β + 1)) = _; field_simp [hβ_pos.ne'],
      Real.mul_rpow hb_pos.le (by positivity), ← Real.rpow_mul hRδ_pos.le, hβ1_eq,
      show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
      Real.rpow_natCast]

private lemma spliced_ray_ibp {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1)))
    {ψ_ray ψ_ray' : ℝ → ℝ} (hψ_cont : Continuous ψ_ray) (hψ'_cont : Continuous ψ_ray')
    (hψ_deriv : ∀ r, HasDerivAt ψ_ray (ψ_ray' r) r) (hψ_Rhat : ψ_ray (splicedRadius n p R δ) = 0)
    (hG_rad_int : IntegrableOn
      (fun r : ℝ ↦ splicedPotentialProfile n p R δ r * splicedProfile n p R δ r ^ (p - 1) *
        r ^ (n - 1)) (Ioc 0 (splicedRadius n p R δ)) volume) :
    ∫ r in Ioc 0 (splicedRadius n p R δ),
        (-(|splicedProfileDeriv n p R δ r| ^ (p - 1)) * r ^ (n - 1)) * ψ_ray' r =
      ∫ r in Ioc 0 (splicedRadius n p R δ),
        splicedPotentialProfile n p R δ r * splicedProfile n p R δ r ^ (p - 1) * r ^ (n - 1) *
          ψ_ray r := by
  obtain ⟨hb_pos, -, hvRb_pos, hR_hat_gt, -, -⟩ :=
    spliced_params hp1 hpn hR hδ hsharp hcollar
  obtain ⟨-, -, hw_nn, -, -, hw'_cont⟩ :=
    splicedProfile_continuity hp1 hpn hR hδ hsharp hcollar
  obtain ⟨hV_rad_nn, -, -⟩ := splicedPotential_mid_le hp1 hpn hR hδ hsharp hcollar
  obtain ⟨hΦ_eq1, hΦ_eq2, hΦ_eq3⟩ := spliced_flux_piece_eqOn hp1 hpn hR hδ hsharp hcollar
  set R_hat : ℝ := splicedRadius n p R δ
  set Φ : ℝ → ℝ := fun r ↦ -(|splicedProfileDeriv n p R δ r| ^ (p - 1)) * r ^ (n - 1)
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hn2 := nat_two_le_of_one_lt_lt hp1 hpn
  have hp1_pos := sub_pos.mpr hp1
  have hRδ_pos : 0 < R + δ := add_pos hR hδ
  have hΦ_cont : ContinuousOn Φ (Icc 0 R_hat) :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hp1_pos.le).comp_continuousOn hw'_cont).neg.mul
      (continuous_pow (n - 1)).continuousOn
  have hΦ0 : Φ 0 = 0 := by simp [Φ, zero_pow (Nat.sub_pos_of_lt hn2).ne']
  have hint_F_all : IntegrableOn (fun r : ℝ ↦ Φ r * ψ_ray' r) (Ioc 0 R_hat) volume :=
    ((hΦ_cont.mul hψ'_cont.continuousOn).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hint_G_all : IntegrableOn
      (fun r : ℝ ↦ splicedPotentialProfile n p R δ r * splicedProfile n p R δ r ^ (p - 1) *
        r ^ (n - 1) * ψ_ray r) (Ioc 0 R_hat) volume := by
    obtain ⟨M_ψ, hM_ψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hψ_cont.continuousOn (s := Icc 0 R_hat))
    refine (hG_rad_int.mul_const M_ψ).mono'
      (hG_rad_int.aestronglyMeasurable.mul
        ((hψ_cont.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hnn := mul_nonneg (mul_nonneg (hV_rad_nn r hr.1.le)
      (Real.rpow_nonneg (hw_nn r ⟨hr.1.le, hr.2⟩) (p - 1))) (pow_nonneg hr.1.le (n - 1))
    rw [norm_mul, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hM_ψ r ⟨hr.1.le, hr.2⟩) hnn
  have hsub1 : Ioc 0 R ⊆ Ioc 0 R_hat := Ioc_subset_Ioc_right (by linarith [hR_hat_gt.le])
  have hsub2 : Ioc R (R + δ) ⊆ Ioc 0 R_hat := Ioc_subset_Ioc hR.le hR_hat_gt.le
  have hsub3 : Ioc (R + δ) R_hat ⊆ Ioc 0 R_hat := Ioc_subset_Ioc hRδ_pos.le le_rfl
  have hsplit : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioc 0 R_hat) volume →
      ∫ r in Ioc 0 R_hat, f r = (∫ r in (0 : ℝ)..R, f r) + (∫ r in R..(R + δ), f r) +
        ∫ r in (R + δ)..R_hat, f r := fun hf ↦ by
    rw [intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_of_le (by linarith : R ≤ R + δ),
      intervalIntegral.integral_of_le hR_hat_gt.le]
    exact setIntegral_Ioc_three hR.le (by linarith) hR_hat_gt.le
      (hf.mono_set hsub1) (hf.mono_set hsub2) (hf.mono_set hsub3)
  have hii : ∀ {f : ℝ → ℝ} {a b : ℝ}, a ≤ b → Ioc a b ⊆ Ioc 0 R_hat →
      IntegrableOn f (Ioc 0 R_hat) volume → IntervalIntegrable f volume a b :=
    fun hab hsub hf ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hf.mono_set hsub)
  change ∫ r in Ioc 0 R_hat, Φ r * ψ_ray' r = _
  rw [hsplit hint_F_all, hsplit hint_G_all]
  have hftc1 : (∫ r in (0 : ℝ)..R, Φ r * ψ_ray' r) -
      (∫ r in (0 : ℝ)..R, splicedPotentialProfile n p R δ r *
        splicedProfile n p R δ r ^ (p - 1) * r ^ (n - 1) * ψ_ray r) =
      Φ R * ψ_ray R - Φ 0 * ψ_ray 0 := by
    rw [← intervalIntegral.integral_sub (hii hR.le hsub1 hint_F_all)
      (hii hR.le hsub1 hint_G_all)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
      ((hΦ_cont.mono (Icc_subset_Icc_right (by linarith [hR_hat_gt.le]))).mul hψ_cont.continuousOn)
      (fun r hr ↦ (((hasDerivAt_talentiRadialFlux hp1 hpn hr.1).congr_of_eventuallyEq
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) hΦ_eq1)).mul (hψ_deriv r)).congr_deriv
        (by simp only [splicedPotentialProfile, splicedProfile, hr.2.le, ↓reduceIte]; ring))
      (hii hR.le hsub1 (hint_F_all.sub hint_G_all))
  have hftc2 : (∫ r in R..(R + δ), Φ r * ψ_ray' r) -
      (∫ r in R..(R + δ), splicedPotentialProfile n p R δ r *
        splicedProfile n p R δ r ^ (p - 1) * r ^ (n - 1) * ψ_ray r) =
      Φ (R + δ) * ψ_ray (R + δ) - Φ R * ψ_ray R := by
    rw [← intervalIntegral.integral_sub (hii (by linarith) hsub2 hint_F_all)
      (hii (by linarith) hsub2 hint_G_all)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : R ≤ R + δ)
      ((hΦ_cont.mono (Icc_subset_Icc hR.le hR_hat_gt.le)).mul hψ_cont.continuousOn)
      (fun r hr ↦ ?_) (hii (by linarith) hsub2 (hint_F_all.sub hint_G_all))
    have hdΦ : HasDerivAt Φ
        (-(((n - 1 : ℕ) : ℝ) * splicedSlope n p R ^ (p - 1) * r ^ (n - 2))) r :=
      (((by simpa [Nat.sub_sub] using hasDerivAt_pow (n - 1) r :
        HasDerivAt (fun t : ℝ ↦ t ^ (n - 1)) (((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) r).const_mul
        (-(splicedSlope n p R ^ (p - 1)))).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) hΦ_eq2)
    refine (hdΦ.mul (hψ_deriv r)).congr_deriv ?_
    have hr_pos := hR.trans hr.1
    have habr : 0 < splicedIntercept n p R - splicedSlope n p R * r := by
      dsimp only [splicedIntercept]; linarith [mul_lt_mul_of_pos_left hr.2 hb_pos, hvRb_pos]
    have hr_pow : r ^ (n - 1) = r * r ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
      exact mul_comm _ _
    set A_p : ℝ := (splicedIntercept n p R - splicedSlope n p R * r) ^ (p - 1)
    have hAp_ne : A_p ≠ 0 := (Real.rpow_pos_of_pos habr (p - 1)).ne'
    simp only [splicedPotentialProfile, splicedProfile, not_le.mpr hr.1, hr.2, hr.2.le,
      ↓reduceIte, Nat.cast_sub hn, Nat.cast_one]
    change (((-(((n : ℝ) - 1) * splicedSlope n p R ^ (p - 1) * r ^ (n - 2))) * ψ_ray r) +
        Φ r * ψ_ray' r) = Φ r * ψ_ray' r -
      (((n : ℝ) - 1) * splicedSlope n p R ^ (p - 1) / (r * A_p)) * A_p * r ^ (n - 1) * ψ_ray r
    rw [hr_pow]; field_simp [hr_pos.ne', hAp_ne]; ring
  have hftc3 : (∫ r in (R + δ)..R_hat, Φ r * ψ_ray' r) -
      (∫ r in (R + δ)..R_hat, splicedPotentialProfile n p R δ r *
        splicedProfile n p R δ r ^ (p - 1) * r ^ (n - 1) * ψ_ray r) =
      Φ R_hat * ψ_ray R_hat - Φ (R + δ) * ψ_ray (R + δ) := by
    rw [show ∫ r in (R + δ)..R_hat, splicedPotentialProfile n p R δ r *
        splicedProfile n p R δ r ^ (p - 1) * r ^ (n - 1) * ψ_ray r = 0 by
      rw [intervalIntegral.integral_of_le hR_hat_gt.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        simp [splicedPotentialProfile, not_le.mpr (by linarith [hr.1] : R < r), not_lt.mpr hr.1.le],
      sub_zero]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_hat_gt.le
      ((hΦ_cont.mono (Icc_subset_Icc hRδ_pos.le le_rfl)).mul hψ_cont.continuousOn)
      (fun r hr ↦ (((hasDerivAt_const r (-(splicedSlope n p R ^ (p - 1) * (R + δ) ^ (n - 1))))
        |>.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) hΦ_eq3)).mul
        (hψ_deriv r)).congr_deriv (by ring)) (hii hR_hat_gt.le hsub3 hint_F_all)
  rw [hΦ0, zero_mul, sub_zero] at hftc1; rw [hψ_Rhat, mul_zero, zero_sub] at hftc3; linarith

end SplicedProfiles

/-! ### 2. Spliced Radial Sobolev Assembly and Weak `p`-Laplace Equation -/

section SplicedAssembly

private lemma spliced_rhs_integrableOn {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1))) :
    IntegrableOn (fun r : ℝ ↦ splicedPotentialProfile n p R δ r *
      splicedProfile n p R δ r ^ (p - 1) * r ^ (n - 1)) (Ioc 0 (splicedRadius n p R δ)) volume := by
  obtain ⟨-, -, hw_nn, -, hw_cont, -⟩ := splicedProfile_continuity hp1 hpn hR hδ hsharp hcollar
  obtain ⟨hV_rad_nn, hV_rad_meas, -⟩ := splicedPotential_mid_le hp1 hpn hR hδ hsharp hcollar
  obtain ⟨hV_memLp, -⟩ := splicedPotential_bounds hp1 hpn hR hδ hsharp hcollar
  set R_hat : ℝ := splicedRadius n p R δ
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  have hp1_pos := sub_pos.mpr hp1
  obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw_cont.rpow_const fun _ _ ↦ Or.inr hp1_pos.le)
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  have hV_mem1 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ splicedPotentialProfile n p R δ ‖x‖) 1
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)) :=
    hV_memLp.mono_exponent (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ((one_lt_div hp0).mpr hpn).le)
  have hV1 := ((integrableOn_fun_norm_ball_iff hn R_hat (splicedPotentialProfile n p R δ)).mp
    (memLp_one_iff_integrable.mp hV_mem1)).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc
  refine (hV1.const_mul M_w).mono'
    ((hV_rad_meas.aestronglyMeasurable.mul
      (((hw_cont.rpow_const fun _ _ ↦ Or.inr hp1_pos.le).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mul
      (continuous_pow (n - 1)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr0 := hr.1.le
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hV_rad_nn r hr0)
    (Real.rpow_nonneg (hw_nn r ⟨hr0, hr.2⟩) (p - 1))) (pow_nonneg hr0 (n - 1))),
    show splicedPotentialProfile n p R δ r * splicedProfile n p R δ r ^ (p - 1) * r ^ (n - 1) =
      splicedProfile n p R δ r ^ (p - 1) *
        (splicedPotentialProfile n p R δ r * r ^ (n - 1)) by ring]
  exact mul_le_mul_of_nonneg_right ((Real.le_norm_self _).trans (hM_w r ⟨hr0, hr.2⟩))
    (mul_nonneg (hV_rad_nn r hr0) (pow_nonneg hr0 _))

private lemma spliced_weak_pde {n : ℕ} {p R δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] (hR : 0 < R) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R ^ (p / (p - 1) - 1) < 1 + R ^ (p / (p - 1)))
    {u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ), isOpen_ball⟩
      (ENNReal.ofReal p)}
    (hu_val_ae : W1p.value (u : W1p volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ), isOpen_ball⟩
        (ENNReal.ofReal p))
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ))]
      fun x ↦ splicedProfile n p R δ ‖x‖)
    (hu_grad_ae : W1p.gradient (u : W1p volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ), isOpen_ball⟩
        (ENNReal.ofReal p))
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ))]
      fun x ↦ (splicedProfileDeriv n p R δ ‖x‖ / ‖x‖) • x)
    (ψ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ), isOpen_ball⟩, ℝ)) :
    PDE.pLaplacePairing
      (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ), isOpen_ball⟩
        (ENNReal.ofReal p))
      (W1p.ofTestFunctionₗ volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ), isOpen_ball⟩
        (ENNReal.ofReal p) ψ) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ),
        splicedPotentialProfile n p R δ ‖x‖ *
          |W1p.value (u : W1p volume
            ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ), isOpen_ball⟩
            (ENNReal.ofReal p)) x| ^ (p - 2) *
          W1p.value (u : W1p volume
            ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R δ), isOpen_ball⟩
            (ENNReal.ofReal p)) x * ψ x := by
  obtain ⟨-, -, -, hR_hat_gt, -, -⟩ := spliced_params hp1 hpn hR hδ hsharp hcollar
  obtain ⟨-, hw_pos, hw_nn, hw'_nonpos, hw_cont, -⟩ :=
    splicedProfile_continuity hp1 hpn hR hδ hsharp hcollar
  obtain ⟨hV_rad_nn, hV_rad_meas, -⟩ := splicedPotential_mid_le hp1 hpn hR hδ hsharp hcollar
  let R_hat : ℝ := splicedRadius n p R δ
  let B : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, isOpen_ball⟩
  let uW : W1p volume B (ENNReal.ofReal p) := u
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ splicedPotentialProfile n p R δ ‖x‖
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  have hp1_pos := sub_pos.mpr hp1
  have hR_hat_pos : 0 < R_hat := splicedRadius_pos hp1 hpn hR hδ hsharp
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hp1_e : (1 : ℝ≥0∞) < ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp1
  have hG_rad_int := spliced_rhs_integrableOn hp1 hpn hR hδ hsharp hcollar
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if ‖x‖ < R_hat then
    ⟪((-(|splicedProfileDeriv n p R δ ‖x‖| ^ (p - 1)) / ‖x‖) • x),
      ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ else 0
  have hae_F : (fun x ↦ ⟪PDE.pLaplaceVec (ENNReal.ofReal p).toReal (W1p.gradient uW x),
        W1p.gradient (W1p.ofTestFunctionₗ volume B (ENNReal.ofReal p) ψ) x⟫_ℝ)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)] F := by
    filter_upwards [hu_grad_ae, ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))),
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) (ENNReal.ofReal p) ψ]
      with x hxg hxb hx0 hxψ
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0; have hnx_lt := mem_ball_zero_iff.mp hxb
    rw [ENNReal.toReal_ofReal hp0.le, hxg, W1p.gradient_ofTestFunctionₗ, hxψ]
    dsimp only [F]; rw [ite_eq_left hnx_lt]; congr 1
    have hsmul : (splicedProfileDeriv n p R δ ‖x‖ / ‖x‖) • x =
        -((|splicedProfileDeriv n p R δ ‖x‖| / ‖x‖) • x) := by
      rw [abs_of_nonpos (hw'_nonpos ‖x‖ ⟨hnx_pos.le, hnx_lt.le⟩), neg_div, neg_smul, neg_neg]
    rw [hsmul, PDE.pLaplaceVec_neg, PDE.pLaplaceVec_smul_of_nonneg hp1 (by positivity),
      PDE.pLaplaceVec_def, smul_smul, ← neg_smul, Real.div_rpow (abs_nonneg _) hnx_pos.le]
    congr 1; rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hnx_pos,
      show (p - 2) - (p - 1) = -1 by ring, Real.rpow_neg_one, ← div_eq_mul_inv, neg_div]
  have hF_ind : (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat).indicator F = F :=
    indicator_eq_self.mpr fun x hx ↦
      by_contra fun hnot ↦ hx (by dsimp only [F]; rw [ite_eq_right (mt mem_ball_zero_iff.mpr hnot)])
  have hF_int : Integrable F volume := hF_ind ▸ IntegrableOn.integrable_indicator
    ((PDE.integrable_inner_pLaplaceVec_gradient hp1_e ENNReal.ofReal_ne_top uW
      (W1p.ofTestFunctionₗ volume B (ENNReal.ofReal p) ψ)).congr hae_F) measurableSet_ball
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if ‖x‖ < R_hat then V x * splicedProfile n p R δ ‖x‖ ^ (p - 1) * ψ x else 0
  have hG_ind : (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat).indicator G = G :=
    indicator_eq_self.mpr fun x hx ↦
      by_contra fun hnot ↦ hx (by dsimp only [G]; rw [ite_eq_right (mt mem_ball_zero_iff.mpr hnot)])
  have hG_intOn : IntegrableOn G (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat) volume := by
    obtain ⟨M_ψ, hM_ψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    have hGm : AEStronglyMeasurable G
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)) :=
      (((hV_rad_meas.comp measurable_norm).aestronglyMeasurable.mul
        (((hw_cont.rpow_const fun _ _ ↦ Or.inr hp1_pos.le).comp continuous_norm.continuousOn
          fun x hx ↦ ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩).aestronglyMeasurable
          measurableSet_ball)).mul ψ.continuous.aestronglyMeasurable).congr
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
          dsimp only [G, V]; rw [ite_eq_left (mem_ball_zero_iff.mp hx)]; rfl)
    refine ((integrableOn_radial_of_integrableOn hn hG_rad_int).const_mul M_ψ).mono' hGm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxb := mem_ball_zero_iff.mp hx
    have hnn := mul_nonneg (hV_rad_nn ‖x‖ (norm_nonneg x))
      (Real.rpow_nonneg (hw_nn ‖x‖ ⟨norm_nonneg x, hxb.le⟩) (p - 1))
    dsimp only [G, V]; rw [ite_eq_left hxb, norm_mul, Real.norm_of_nonneg hnn, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM_ψ x) hnn
  have hG_int : Integrable G volume := hG_ind ▸ hG_intOn.integrable_indicator measurableSet_ball
  have hpair_eq : PDE.pLaplacePairing uW
      (W1p.ofTestFunctionₗ volume B (ENNReal.ofReal p) ψ) = ∫ x, F x := by
    rw [PDE.pLaplacePairing_def]; change ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R_hat, _ = _
    rw [integral_congr_ae hae_F, ← integral_indicator measurableSet_ball, hF_ind]
  have hrhs_eq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R_hat,
      V x * |W1p.value uW x| ^ (p - 2) * W1p.value uW x * ψ x = ∫ x, G x := by
    have hae_G : (fun x ↦ V x * |W1p.value uW x| ^ (p - 2) * W1p.value uW x * ψ x)
        =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R_hat)] G := by
      filter_upwards [hu_val_ae, ae_restrict_mem measurableSet_ball] with x hxv hxb
      have hlt := mem_ball_zero_iff.mp hxb; have hpos_w := hw_pos ‖x‖ ⟨norm_nonneg x, hlt⟩
      rw [hxv]; dsimp only [G]; rw [ite_eq_left hlt, abs_of_pos hpos_w, mul_assoc (V x),
        ← Real.rpow_add_one hpos_w.ne', show p - 2 + 1 = p - 1 by ring]
    rw [integral_congr_ae hae_G, ← integral_indicator measurableSet_ball, hG_ind]
  rw [hpair_eq, hrhs_eq, integral_eq_integral_toSphere_Ioi hn hF_int,
    integral_eq_integral_toSphere_Ioi hn hG_int]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hθ_norm : ‖(θ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  let ψ_ray : ℝ → ℝ :=
    fun r ↦ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n)))
  let ψ_ray' : ℝ → ℝ := fun r ↦
    fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n)))
      (θ : EuclideanSpace ℝ (Fin n))
  have hF_ray : EqOn (fun r : ℝ ↦ r ^ (n - 1) * F (r • (θ : EuclideanSpace ℝ (Fin n))))
      ((Iio R_hat).indicator (fun r ↦
        (-(|splicedProfileDeriv n p R δ r| ^ (p - 1)) * r ^ (n - 1)) * ψ_ray' r)) (Ioi 0) :=
    fun r hr ↦ by
      have hnr : ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.out.le, hθ_norm, mul_one]
      by_cases hlt : r < R_hat
      · rw [indicator_of_mem hlt]; dsimp only [F, ψ_ray']; rw [hnr, ite_eq_left hlt,
          real_inner_smul_left, real_inner_comm, inner_gradient_left,
          ContinuousLinearMap.map_smul, smul_eq_mul]; field_simp [hr.out.ne']
      · rw [indicator_of_notMem hlt]; dsimp only [F]; rw [hnr, ite_eq_right hlt, mul_zero]
  have hG_ray : EqOn (fun r : ℝ ↦ r ^ (n - 1) * G (r • (θ : EuclideanSpace ℝ (Fin n))))
      ((Iio R_hat).indicator (fun r ↦
        splicedPotentialProfile n p R δ r * splicedProfile n p R δ r ^ (p - 1) * r ^ (n - 1) *
          ψ_ray r)) (Ioi 0) := fun r hr ↦ by
    have hnr : ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.out.le, hθ_norm, mul_one]
    by_cases hlt : r < R_hat
    · rw [indicator_of_mem hlt]; dsimp only [G, V, ψ_ray]; rw [hnr, ite_eq_left hlt]; ring
    · rw [indicator_of_notMem hlt]; dsimp only [G]; rw [hnr, ite_eq_right hlt, mul_zero]
  change ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F (r • (θ : EuclideanSpace ℝ (Fin n))) =
    ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * G (r • (θ : EuclideanSpace ℝ (Fin n)))
  rw [setIntegral_congr_fun measurableSet_Ioi hF_ray, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio, setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioi hG_ray, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio, setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact spliced_ray_ibp hp1 hpn hR hδ hsharp hcollar
    (ψ.continuous.comp (continuous_id.smul continuous_const))
    (((ψ.contDiff.continuous_fderiv (by simp)).comp
      (continuous_id.smul continuous_const)).clm_apply continuous_const)
    (fun r ↦ ((ψ.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r
      (by simpa using (hasDerivAt_id r).smul_const (θ : EuclideanSpace ℝ (Fin n))))
    (show (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (R_hat • (θ : EuclideanSpace ℝ (Fin n))) = 0 from
      image_eq_zero_of_notMem_tsupport fun ht ↦ by
        have hlt : ‖R_hat • (θ : EuclideanSpace ℝ (Fin n))‖ < R_hat :=
          mem_ball_zero_iff.mp (ψ.tsupport_subset ht)
        rw [norm_smul, Real.norm_of_nonneg hR_hat_pos.le, hθ_norm, mul_one] at hlt
        exact lt_irrefl _ hlt) hG_rad_int

private lemma splicedProfile_hasDerivAt_ae {n : ℕ} {p R₁ δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hR₁ : 0 < R₁) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R₁ ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R₁ ^ (p / (p - 1) - 1) < 1 + R₁ ^ (p / (p - 1))) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 (splicedRadius n p R₁ δ)),
      HasDerivAt (splicedProfile n p R₁ δ) (splicedProfileDeriv n p R₁ δ r) r := by
  have hnull : volume ({R₁, R₁ + δ} : Set ℝ) = 0 :=
    (Set.Countable.insert R₁ (countable_singleton (R₁ + δ))).measure_zero volume
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with r hr hne
  exact (splicedProfile_lipschitz hp1 hpn hR₁ hδ hsharp hcollar).1 r ⟨hr, hne⟩

/-- Radial `W^{1,p}_0(B_{splicedRadius n p R₁ δ}(0))` element given by
`x ↦ splicedProfile n p R₁ δ ‖x‖` for `1 < p < n`, `0 < R₁`, `0 < δ` under the sharp tail-shift
and collar-positivity conditions. -/
public def splicedRadialW1p0 {n : ℕ} {p R₁ δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] (hR₁ : 0 < R₁) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R₁ ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R₁ ^ (p / (p - 1) - 1) < 1 + R₁ ^ (p / (p - 1))) :
    W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
      (ENNReal.ofReal p) :=
  PDE.radialW1p0OfLipschitz (nat_pos_of_one_lt_lt hp1 hpn)
    (splicedRadius_pos hp1 hpn hR₁ hδ hsharp)
    (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    (splicedProfile_lipschitz hp1 hpn hR₁ hδ hsharp hcollar).2.choose_spec
    (splicedProfile_continuity hp1 hpn hR₁ hδ hsharp hcollar).1
    (splicedProfile_hasDerivAt_ae hp1 hpn hR₁ hδ hsharp hcollar)

/-- Almost-everywhere nonnegativity of `splicedRadialW1p0` on
`B_{splicedRadius n p R₁ δ}(0)`. -/
public theorem splicedRadialW1p0_nonneg {n : ℕ} {p R₁ δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] (hR₁ : 0 < R₁) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R₁ ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R₁ ^ (p / (p - 1) - 1) < 1 + R₁ ^ (p / (p - 1))) :
    0 ≤ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ))]
      W1p.value (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
          (ENNReal.ofReal p)) := by
  dsimp only [splicedRadialW1p0]
  have hval := PDE.value_radialW1p0OfLipschitz_ae (nat_pos_of_one_lt_lt hp1 hpn)
    (splicedRadius_pos hp1 hpn hR₁ hδ hsharp) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    (splicedProfile_lipschitz hp1 hpn hR₁ hδ hsharp hcollar).2.choose_spec
    (splicedProfile_continuity hp1 hpn hR₁ hδ hsharp hcollar).1
    (splicedProfile_hasDerivAt_ae hp1 hpn hR₁ hδ hsharp hcollar)
  exact (hval.and (ae_restrict_mem measurableSet_ball)).mono fun x ⟨hx, hxb⟩ ↦
    hx.symm ▸ (splicedProfile_continuity hp1 hpn hR₁ hδ hsharp hcollar).2.2.1 ‖x‖
      ⟨norm_nonneg x, (mem_ball_zero_iff.mp hxb).le⟩

/-- Weak `p`-Laplace equation `-Δ_p u = V_w |u|^{p - 2} u` satisfied by `splicedRadialW1p0` on
`B_{splicedRadius n p R₁ δ}(0)`. -/
public theorem splicedRadialW1p0_pde {n : ℕ} {p R₁ δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] (hR₁ : 0 < R₁) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R₁ ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R₁ ^ (p / (p - 1) - 1) < 1 + R₁ ^ (p / (p - 1)))
    (ψ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩, ℝ)) :
    PDE.pLaplacePairing (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
          (ENNReal.ofReal p))
      (W1p.ofTestFunctionₗ volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
        (ENNReal.ofReal p) ψ) =
    ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ),
      splicedPotentialProfile n p R₁ δ ‖z‖ *
        |W1p.value (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
          W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
            (ENNReal.ofReal p)) z| ^ (p - 2) *
        W1p.value (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
          W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
            (ENNReal.ofReal p)) z * ψ z := by
  dsimp only [splicedRadialW1p0]
  exact spliced_weak_pde hp1 hpn hR₁ hδ hsharp hcollar
    (PDE.value_radialW1p0OfLipschitz_ae _ _ ENNReal.ofReal_ne_top _ _ _)
    (PDE.gradient_radialW1p0OfLipschitz_ae _ _ ENNReal.ofReal_ne_top _ _ _) ψ

private lemma splicedRadialW1p0_Lq_ge {n : ℕ} {p R₁ δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] (hR₁ : 0 < R₁) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R₁ ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R₁ ^ (p / (p - 1) - 1) < 1 + R₁ ^ (p / (p - 1))) :
    sphereArea n * (∫ r in Ioc 0 R₁,
        talentiBubbleProfile n p r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1)) ≤
      (eLpNorm (W1p.value (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
          W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
            (ENNReal.ofReal p)))
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ)))).toReal ^
          ((n : ℝ) * p / ((n : ℝ) - p)) := by
  set q : ℝ := (n : ℝ) * p / ((n : ℝ) - p); set R_hat := splicedRadius n p R₁ δ
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  have hq_pos : 0 < q := div_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hpn)
  have hR_hat_gt := (spliced_params hp1 hpn hR₁ hδ hsharp hcollar).2.2.2.1
  obtain ⟨-, -, hw_nn, -, hw_cont, -⟩ :=
    splicedProfile_continuity hp1 hpn hR₁ hδ hsharp hcollar
  have hu_val_ae := PDE.value_radialW1p0OfLipschitz_ae hn
    (splicedRadius_pos hp1 hpn hR₁ hδ hsharp) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    (splicedProfile_lipschitz hp1 hpn hR₁ hδ hsharp hcollar).2.choose_spec
    (splicedProfile_continuity hp1 hpn hR₁ hδ hsharp hcollar).1
    (splicedProfile_hasDerivAt_ae hp1 hpn hR₁ hδ hsharp hcollar)
  have hnn_int : 0 ≤ sphereArea n *
      ∫ r in Ioc 0 R_hat, splicedProfile n p R₁ δ r ^ q * r ^ (n - 1) :=
    mul_nonneg (sphereArea_pos hn).le (setIntegral_nonneg measurableSet_Ioc fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (hw_nn r ⟨hr.1.le, hr.2⟩) _) (pow_nonneg hr.1.le _))
  dsimp only [splicedRadialW1p0]
  rw [eLpNorm_radial_of_continuousOn hn hq_pos hw_cont hw_nn hu_val_ae,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn_int _), ← Real.rpow_mul hnn_int,
    one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  refine mul_le_mul_of_nonneg_left ?_ (sphereArea_pos hn).le
  have hcongr : ∫ r in Ioc 0 R₁, talentiBubbleProfile n p r ^ q * r ^ (n - 1) =
      ∫ r in Ioc 0 R₁, splicedProfile n p R₁ δ r ^ q * r ^ (n - 1) :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by simp [splicedProfile, hr.2]
  rw [hcongr]
  exact setIntegral_mono_set
    ((((hw_cont.rpow_const fun _ _ ↦ Or.inr hq_pos.le).mul
      (continuous_pow (n - 1)).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (hw_nn r ⟨hr.1.le, hr.2⟩) _) (pow_nonneg hr.1.le _))
    (Eventually.of_forall (Ioc_subset_Ioc_right (by linarith [hR_hat_gt.le])))

/-- Non-triviality (`u ≠ 0`) of `splicedRadialW1p0`. -/
public theorem splicedRadialW1p0_ne_zero {n : ℕ} {p R₁ δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] (hR₁ : 0 < R₁) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R₁ ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R₁ ^ (p / (p - 1) - 1) < 1 + R₁ ^ (p / (p - 1))) :
    splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar ≠ 0 := by
  set q : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  have hq_pos : 0 < q := div_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hpn)
  intro hu0
  have hpos : 0 < sphereArea n * ∫ r in Ioc 0 R₁, talentiBubbleProfile n p r ^ q * r ^ (n - 1) := by
    refine mul_pos (sphereArea_pos hn) ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (talentiBubbleProfile_pos n p hr.1.le).le _)
          (pow_nonneg hr.1.le _))
      ((integrableOn_talentiBubbleLq hp1 hpn).mono_set Ioc_subset_Ioi_self)]
    exact lt_of_lt_of_le (by simp [hR₁]) (measure_mono (s := Ioo 0 R₁) fun r hr ↦
      ⟨(mul_pos (Real.rpow_pos_of_pos (talentiBubbleProfile_pos n p hr.1.le) _)
        (pow_pos hr.1 _)).ne', ⟨hr.1, hr.2.le⟩⟩)
  have hv0 : W1p.value (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
      W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
        (ENNReal.ofReal p)) = 0 := by
    rw [hu0, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
  have hz : (eLpNorm (W1p.value (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
      W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
        (ENNReal.ofReal p))) (ENNReal.ofReal q)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ)))).toReal ^
        q = 0 := by
    rw [hv0, eLpNorm_congr_ae (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ)))),
      eLpNorm_zero]
    simp [Real.zero_rpow hq_pos.ne']
  linarith [splicedRadialW1p0_Lq_ge hp1 hpn hR₁ hδ hsharp hcollar]

private lemma splicedRadialW1p0_grad_le {n : ℕ} {p R₁ δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] (hR₁ : 0 < R₁) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R₁ ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R₁ ^ (p / (p - 1) - 1) < 1 + R₁ ^ (p / (p - 1))) :
    (eLpNorm (W1p.gradient (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
          (ENNReal.ofReal p)))
      (ENNReal.ofReal p)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ)))).toReal ^
        p ≤
    sphereArea n * (talentiBubbleGradIntegral n p +
      δ * (((n : ℝ) - p) / (p - 1)) ^ p * (1 + δ / R₁) ^ (n - 1) *
        R₁ ^ (-(((n : ℝ) - p) / (p - 1)) - 1) +
      (((n : ℝ) - p) / (p - 1)) ^ (p - 1) *
        (1 + δ / R₁) ^ (p * ((((n : ℝ) - p) / (p - 1)) + 1)) *
        R₁ ^ (-(((n : ℝ) - p) / (p - 1)))) := by
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  have hE := PDE.integral_norm_gradient_rpow_radialW1p0OfLipschitz hn
    (splicedRadius_pos hp1 hpn hR₁ hδ hsharp) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    (splicedProfile_lipschitz hp1 hpn hR₁ hδ hsharp hcollar).2.choose_spec
    (splicedProfile_continuity hp1 hpn hR₁ hδ hsharp hcollar).1
    (splicedProfile_hasDerivAt_ae hp1 hpn hR₁ hδ hsharp hcollar)
  simp only [ENNReal.toReal_ofReal hp0.le] at hE
  have hmem : MemLp (W1p.gradient (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
      W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
        (ENNReal.ofReal p))) (ENNReal.ofReal p)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ))) :=
    Lp.memLp _
  rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  change ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ),
    ‖W1p.gradient (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
      W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
        (ENNReal.ofReal p)) x‖ ^ p ≤ _
  dsimp only [splicedRadialW1p0]; rw [hE]
  exact mul_le_mul_of_nonneg_left
    (spliced_grad_integral_le hp1 hpn hR₁ hδ hsharp hcollar) (sphereArea_pos hn).le

/-- Quantitative lower bound on the critical Sobolev quotient `‖u‖_{L^q} / ‖∇u‖_{L^p}` of
`splicedRadialW1p0` in terms of `R₁` and `δ`. -/
public theorem splicedRadialW1p0_quotient_ge {n : ℕ} {p R₁ δ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] (hR₁ : 0 < R₁) (hδ : 0 < δ)
    (hsharp : 1 < (((n : ℝ) - p) / (p - 1) + 1) * δ * R₁ ^ (p / (p - 1) - 1))
    (hcollar : (((n : ℝ) - p) / (p - 1)) * δ * R₁ ^ (p / (p - 1) - 1) < 1 + R₁ ^ (p / (p - 1))) :
    ((n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * ∫ r in Ioc 0 R₁,
        talentiBubbleProfile n p r ^ ((n : ℝ) * p / ((n : ℝ) - p)) * r ^ (n - 1)) ^
      (1 / ((n : ℝ) * p / ((n : ℝ) - p))) /
    ((n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
      (talentiBubbleGradIntegral n p +
        δ * (((n : ℝ) - p) / (p - 1)) ^ p * (1 + δ / R₁) ^ (n - 1) *
          R₁ ^ (-(((n : ℝ) - p) / (p - 1)) - 1) +
        (((n : ℝ) - p) / (p - 1)) ^ (p - 1) *
          (1 + δ / R₁) ^ (p * ((((n : ℝ) - p) / (p - 1)) + 1)) *
          R₁ ^ (-(((n : ℝ) - p) / (p - 1))))) ^ (1 / p) ≤
    (eLpNorm (W1p.value (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
          (ENNReal.ofReal p)))
      (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ)))).toReal /
    (eLpNorm (W1p.gradient (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
        W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
          (ENNReal.ofReal p)))
      (ENNReal.ofReal p)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ)))).toReal := by
  set q : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
  have hn := nat_pos_of_one_lt_lt hp1 hpn; have hp0 := zero_lt_one.trans hp1
  have hq_pos : 0 < q := div_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hpn)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hg_ne : eLpNorm (W1p.gradient (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
      W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
        (ENNReal.ofReal p))) (ENNReal.ofReal p)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ))) ≠ 0 :=
    fun h0 ↦ splicedRadialW1p0_ne_zero hp1 hpn hR₁ hδ hsharp hcollar
      (eq_zero_of_gradient_eq_zero_of_measure_ne_top ENNReal.ofReal_ne_top
        measure_ball_lt_top.ne (eNorm_eq_zero.mp (by rw [Lp.eNorm_def]; exact h0)))
  have hg_pos : 0 < (eLpNorm (W1p.gradient (splicedRadialW1p0 hp1 hpn hR₁ hδ hsharp hcollar :
      W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ), isOpen_ball⟩
        (ENNReal.ofReal p))) (ENNReal.ofReal p)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (splicedRadius n p R₁ δ)))).toReal :=
    ENNReal.toReal_pos hg_ne (Lp.eLpNorm_lt_top _).ne
  have hnum := Real.rpow_le_rpow (mul_nonneg (sphereArea_pos hn).le
    (setIntegral_nonneg measurableSet_Ioc fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (talentiBubbleProfile_pos n p hr.1.le).le _)
        (pow_nonneg hr.1.le _)))
    (splicedRadialW1p0_Lq_ge hp1 hpn hR₁ hδ hsharp hcollar) (one_div_nonneg.mpr hq_pos.le)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hnum
  have hden := Real.rpow_le_rpow (Real.rpow_nonneg hg_pos.le p)
    (splicedRadialW1p0_grad_le hp1 hpn hR₁ hδ hsharp hcollar) (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul hg_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hden
  exact div_le_div₀ ENNReal.toReal_nonneg hnum hg_pos hden

end SplicedAssembly

end PaperLib
