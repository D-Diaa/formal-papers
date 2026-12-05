module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Nesterov–Nemirovskii Self-Concordant Functions, Dikin Ellipsoids, and Descent Bounds

Normed-space foundations for Nesterov–Nemirovskii self-concordant optimization:
1. Auxiliary functions `nesterovOmega` / `nesterovOmegaStar`, sharp bounds, Fenchel step identity,
   and Zhao–Freund quadratic-gap recurrences.
2. Directional forms `hessianForm` and `thirdDerivForm`, `localNorm`, `dikinBall`, and
   `IsSelfConcordantOn` / `IsClosedSelfConcordantOn`.
3. Dikin inclusion (`dikinBall_one_subset`), universal models (`add_nesterovOmega_le`,
   `le_add_nesterovOmegaStar`), affine/sum/scaling closure, `-Real.log`, and `[Nontrivial E]`
   witnesses.

## Main declarations

`Optimization.InteriorPoint.nesterovOmega`, `Optimization.InteriorPoint.nesterovOmegaStar`,
`Optimization.InteriorPoint.div_two_mul_one_add_le_nesterovOmega`,
`Optimization.InteriorPoint.div_three_le_nesterovOmega`,
`Optimization.InteriorPoint.div_five_point_three_le_nesterovOmega`,
`Optimization.InteriorPoint.div_two_sub_le_nesterovOmegaStar`,
`Optimization.InteriorPoint.nesterovOmegaStar_le_div_two_mul_one_sub`,
`Optimization.InteriorPoint.fenchel_step_nesterovOmegaStar`,
`Optimization.InteriorPoint.zhaoFreund_quad_gap_le`,
`Optimization.InteriorPoint.zhaoFreund_inf_gap_le`,
`Optimization.InteriorPoint.zhaoFreund_exists_min_gap_le`, `Optimization.InteriorPoint.hessianForm`,
`Optimization.InteriorPoint.thirdDerivForm`, `Optimization.InteriorPoint.localNorm`,
`Optimization.InteriorPoint.dikinBall`, `Optimization.InteriorPoint.IsSelfConcordantOn`,
`Optimization.InteriorPoint.IsClosedSelfConcordantOn`,
`Optimization.InteriorPoint.IsSelfConcordantOn.hessianForm_add_smul_ge`,
`Optimization.InteriorPoint.IsSelfConcordantOn.add_nesterovOmega_le`,
`Optimization.InteriorPoint.IsClosedSelfConcordantOn.dikinBall_one_subset`,
`Optimization.InteriorPoint.IsClosedSelfConcordantOn.le_add_nesterovOmegaStar`,
`Optimization.InteriorPoint.IsSelfConcordantOn.comp_affine`,
`Optimization.InteriorPoint.IsClosedSelfConcordantOn.comp_affine`,
`Optimization.InteriorPoint.IsSelfConcordantOn.sum`,
`Optimization.InteriorPoint.IsClosedSelfConcordantOn.sum`,
`Optimization.InteriorPoint.IsSelfConcordantOn.const_mul`,
`Optimization.InteriorPoint.IsClosedSelfConcordantOn.const_mul`,
`Optimization.InteriorPoint.isClosedSelfConcordantOn_neg_log`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Optimization.InteriorPoint

/-! ### 1. Nesterov Auxiliary Functions and Sharp Estimates -/

section NesterovOmega

/-- Primal Nesterov auxiliary function `ω(t) = t - log(1 + t)` on `(-1, ∞)`. -/
noncomputable def nesterovOmega (t : ℝ) : ℝ := t - Real.log (1 + t)

lemma nesterovOmega_def (t : ℝ) : nesterovOmega t = t - Real.log (1 + t) := rfl

@[simp, grind =] lemma nesterovOmega_zero : nesterovOmega 0 = 0 := by simp [nesterovOmega_def]

/-- Dual Nesterov auxiliary function `ω_*(t) = -t - log(1 - t)` on `(-∞, 1)`. -/
noncomputable def nesterovOmegaStar (t : ℝ) : ℝ := -t - Real.log (1 - t)

lemma nesterovOmegaStar_def (t : ℝ) : nesterovOmegaStar t = -t - Real.log (1 - t) := rfl

@[simp, grind =] lemma nesterovOmegaStar_zero : nesterovOmegaStar 0 = 0 := by
  simp [nesterovOmegaStar_def]

theorem nesterovOmegaStar_eq_nesterovOmega_neg (t : ℝ) :
    nesterovOmegaStar t = nesterovOmega (-t) := by
  simp [nesterovOmegaStar_def, nesterovOmega_def, sub_eq_add_neg]

theorem nesterovOmega_eq_nesterovOmegaStar_neg (t : ℝ) :
    nesterovOmega t = nesterovOmegaStar (-t) := by
  rw [nesterovOmegaStar_eq_nesterovOmega_neg, neg_neg]

/-- First derivative `ω'(t) = t / (1 + t)` for `-1 < t`. -/
theorem hasDerivAt_nesterovOmega {t : ℝ} (ht : -1 < t) :
    HasDerivAt nesterovOmega (t / (1 + t)) t := by
  have hpos : 0 < 1 + t := by linarith
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id' t).const_add 1).log hpos.ne'
  exact ((hasDerivAt_id' t).fun_sub hlog).congr_deriv
    (show 1 - 1 / (1 + t) = t / (1 + t) by field_simp; ring)

theorem deriv_nesterovOmega {t : ℝ} (ht : -1 < t) :
    deriv nesterovOmega t = t / (1 + t) := (hasDerivAt_nesterovOmega ht).deriv

/-- Second derivative `ω''(t) = (1 + t)⁻¹ ^ 2` for `-1 < t`. -/
theorem hasDerivAt_deriv_nesterovOmega {t : ℝ} (ht : -1 < t) :
    HasDerivAt (deriv nesterovOmega) ((1 + t)⁻¹ ^ 2) t := by
  have heq : deriv nesterovOmega =ᶠ[𝓝 t] fun s : ℝ ↦ 1 - (1 + s)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
    rw [deriv_nesterovOmega hs]; field_simp; ring
  have hd := (hasDerivAt_const t (1 : ℝ)).fun_sub
    (((hasDerivAt_id' t).const_add 1).inv (by linarith : 1 + t ≠ 0))
  exact (hd.congr_deriv (by field_simp; ring)).congr_of_eventuallyEq heq

theorem deriv2_nesterovOmega {t : ℝ} (ht : -1 < t) :
    deriv^[2] nesterovOmega t = (1 + t)⁻¹ ^ 2 := (hasDerivAt_deriv_nesterovOmega ht).deriv

theorem contDiffOn_nesterovOmega {n : ℕ∞ω} : ContDiffOn ℝ n nesterovOmega (Ioi (-1)) := by
  rw [show nesterovOmega = fun t : ℝ ↦ t - Real.log (1 + t) from funext nesterovOmega_def]
  exact (contDiffOn_id (E := ℝ)).sub <| ((contDiffOn_const (c := (1 : ℝ))).add contDiffOn_id).log
    fun t ht ↦ by have : -1 < t := mem_Ioi.mp ht; change 1 + t ≠ 0; linarith

theorem strictConvexOn_nesterovOmega : StrictConvexOn ℝ (Ioi (-1)) nesterovOmega := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi (-1))
    (contDiffOn_nesterovOmega (n := ⊤)).continuousOn fun t ht ↦ ?_
  rw [deriv2_nesterovOmega ht]; have hpos : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
  positivity

theorem strictAntiOn_nesterovOmega : StrictAntiOn nesterovOmega (Ioc (-1) 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc (-1) 0)
    ((contDiffOn_nesterovOmega (n := ⊤)).continuousOn.mono Ioc_subset_Ioi_self) fun t ht ↦ ?_
  rw [interior_Ioc] at ht; rw [deriv_nesterovOmega ht.1]
  exact div_neg_of_neg_of_pos ht.2 (by linarith [ht.1])

theorem strictMonoOn_nesterovOmega : StrictMonoOn nesterovOmega (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    ((contDiffOn_nesterovOmega (n := ⊤)).continuousOn.mono fun t ht ↦ by
      have : 0 ≤ t := mem_Ici.mp ht; change -1 < t; linarith) fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [deriv_nesterovOmega (by linarith [mem_Ioi.mp ht])]
  exact div_pos ht (by linarith [mem_Ioi.mp ht])

theorem nesterovOmega_nonneg {t : ℝ} (ht : -1 < t) : 0 ≤ nesterovOmega t := by
  have h := Real.neg_log_one_sub_sub_nonneg (x := -t) (by linarith)
  rw [nesterovOmega_def, show 1 + t = 1 - -t by ring]; linarith

theorem nesterovOmega_eq_zero_iff {t : ℝ} (ht : -1 < t) : nesterovOmega t = 0 ↔ t = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ nesterovOmega_zero⟩
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have := strictAntiOn_nesterovOmega ⟨ht, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt; simp [h0] at this
  · rfl
  · have := strictMonoOn_nesterovOmega (le_refl (0 : ℝ)) hgt.le hgt; simp [h0] at this

/-- First derivative `ω_*'(t) = t / (1 - t)` for `t < 1`. -/
theorem hasDerivAt_nesterovOmegaStar {t : ℝ} (ht : t < 1) :
    HasDerivAt nesterovOmegaStar (t / (1 - t)) t := by
  rw [show nesterovOmegaStar = fun s : ℝ ↦ nesterovOmega (-s) from
    funext nesterovOmegaStar_eq_nesterovOmega_neg]
  have hd := (hasDerivAt_nesterovOmega (t := -t) (by linarith)).comp t (hasDerivAt_id' t).neg
  have hpos : 1 + -t ≠ 0 := by linarith
  exact hd.congr_deriv (by field_simp; ring)

theorem deriv_nesterovOmegaStar {t : ℝ} (ht : t < 1) :
    deriv nesterovOmegaStar t = t / (1 - t) := (hasDerivAt_nesterovOmegaStar ht).deriv

/-- Second derivative `ω_*''(t) = (1 - t)⁻¹ ^ 2` for `t < 1`. -/
theorem hasDerivAt_deriv_nesterovOmegaStar {t : ℝ} (ht : t < 1) :
    HasDerivAt (deriv nesterovOmegaStar) ((1 - t)⁻¹ ^ 2) t := by
  have heq : deriv nesterovOmegaStar =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - s)⁻¹ - 1 := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    have : 0 < 1 - s := by linarith [mem_Iio.mp hs]
    rw [deriv_nesterovOmegaStar hs]; field_simp; ring
  have hd := (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).inv
    (by linarith : 1 - t ≠ 0)).fun_sub (hasDerivAt_const t (1 : ℝ))
  exact (hd.congr_deriv (by field_simp; ring)).congr_of_eventuallyEq heq

theorem deriv2_nesterovOmegaStar {t : ℝ} (ht : t < 1) :
    deriv^[2] nesterovOmegaStar t = (1 - t)⁻¹ ^ 2 := (hasDerivAt_deriv_nesterovOmegaStar ht).deriv

theorem contDiffOn_nesterovOmegaStar {n : ℕ∞ω} : ContDiffOn ℝ n nesterovOmegaStar (Iio 1) := by
  rw [show nesterovOmegaStar = fun t : ℝ ↦ nesterovOmega (-t) from
    funext nesterovOmegaStar_eq_nesterovOmega_neg]
  exact contDiffOn_nesterovOmega.comp contDiffOn_id.neg fun t ht ↦ by
    have : t < 1 := mem_Iio.mp ht; change -1 < -t; linarith

theorem strictConvexOn_nesterovOmegaStar : StrictConvexOn ℝ (Iio 1) nesterovOmegaStar := by
  refine strictConvexOn_of_deriv2_pos' (convex_Iio 1)
    (contDiffOn_nesterovOmegaStar (n := ⊤)).continuousOn fun t ht ↦ ?_
  rw [deriv2_nesterovOmegaStar ht]; have hpos : 0 < 1 - t := by linarith [mem_Iio.mp ht]
  positivity

theorem strictAntiOn_nesterovOmegaStar : StrictAntiOn nesterovOmegaStar (Iic 0) :=
  fun _ hx _ hy hxy ↦ by
    simpa only [nesterovOmegaStar_eq_nesterovOmega_neg] using
      strictMonoOn_nesterovOmega (by simpa using hy) (by simpa using hx) (neg_lt_neg hxy)

theorem strictMonoOn_nesterovOmegaStar : StrictMonoOn nesterovOmegaStar (Ico 0 1) :=
  fun _ hx _ hy hxy ↦ by
    simpa only [nesterovOmegaStar_eq_nesterovOmega_neg] using
      strictAntiOn_nesterovOmega ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)

theorem nesterovOmegaStar_nonneg {t : ℝ} (ht : t < 1) : 0 ≤ nesterovOmegaStar t := by
  rw [nesterovOmegaStar_eq_nesterovOmega_neg]; exact nesterovOmega_nonneg (by linarith)

theorem nesterovOmegaStar_eq_zero_iff {t : ℝ} (ht : t < 1) :
    nesterovOmegaStar t = 0 ↔ t = 0 := by
  rw [nesterovOmegaStar_eq_nesterovOmega_neg, nesterovOmega_eq_zero_iff (by linarith), neg_eq_zero]

private lemma nonneg_on_Icc_of_hasDerivAt {φ : ℝ → ℝ} (φ' : ℝ → ℝ) {a t : ℝ} (hat : a ≤ t)
    (hφa : φ a = 0) (hd : ∀ s ∈ Icc a t, HasDerivAt φ (φ' s) s)
    (hnn : ∀ s ∈ Ioo a t, 0 ≤ φ' s) : 0 ≤ φ t := by
  have hmono : MonotoneOn φ (Icc a t) := monotoneOn_of_deriv_nonneg (convex_Icc a t)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hd s ⟨hs.1.le, hs.2.le⟩).deriv]; exact hnn s hs)
  linarith [hmono ⟨le_rfl, hat⟩ ⟨hat, le_rfl⟩ hat]

/-- Sharp rational lower bound `t ^ 2 / (2 * (1 + t)) ≤ nesterovOmega t` for `0 ≤ t`. -/
theorem div_two_mul_one_add_le_nesterovOmega {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / (2 * (1 + t)) ≤ nesterovOmega t := by
  let φ : ℝ → ℝ := fun s ↦ nesterovOmega s - s ^ 2 / (2 * (1 + s))
  suffices 0 ≤ φ t by dsimp [φ] at this; linarith
  refine nonneg_on_Icc_of_hasDerivAt (fun s ↦ s ^ 2 / (2 * (1 + s) ^ 2)) ht (by simp [φ])
    (fun s hs ↦ ?_) fun s hs ↦ ?_
  · have hpos : 0 < 1 + s := by linarith [hs.1]
    have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 + u)) 2 s := by
      simpa using ((hasDerivAt_id' s).const_add 1).const_mul (2 : ℝ)
    exact ((hasDerivAt_nesterovOmega (by linarith [hs.1])).fun_sub
      (hnum.fun_div hden (by positivity))).congr_deriv (by field_simp; ring)
  · have hpos : 0 < 1 + s := by linarith [hs.1]
    positivity

/-- Quadratic lower bound `t ^ 2 / 3 ≤ nesterovOmega t` for `0 ≤ t ≤ 1 / 2`. -/
theorem div_three_le_nesterovOmega {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    t ^ 2 / 3 ≤ nesterovOmega t :=
  (div_le_div_of_nonneg_left (sq_nonneg t) (by linarith) (by linarith : 2 * (1 + t) ≤ 3)).trans
    (div_two_mul_one_add_le_nesterovOmega ht0)

private lemma log_three_halves_le : Real.log (3 / 2) ≤ 73 / 180 := by
  let g : ℝ → ℝ := fun s ↦ 2 * s + 50 / 72 * s ^ 3 - (Real.log (1 + s) - Real.log (1 - s))
  have hge : 0 ≤ g (1 / 5) := by
    refine nonneg_on_Icc_of_hasDerivAt (fun s ↦ s ^ 2 * (1 - 25 * s ^ 2) / (12 * (1 - s ^ 2)))
      (a := 0) (t := 1 / 5) (by norm_num) (by simp [g]) (fun s hs ↦ ?_) fun s hs ↦
      div_nonneg (mul_nonneg (sq_nonneg s) (by nlinarith [hs.1, hs.2]))
        (by nlinarith [hs.1, hs.2] : (0 : ℝ) < 12 * (1 - s ^ 2)).le
    have hp1 : 0 < 1 + s := by linarith [hs.1]
    have hp2 : 0 < 1 - s := by linarith [hs.2]
    have hpsq : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    exact ((((hasDerivAt_id' s).const_mul (2 : ℝ)).fun_add
      ((hasDerivAt_pow 3 s).const_mul (50 / 72 : ℝ))).fun_sub
      ((((hasDerivAt_id' s).const_add 1).log hp1.ne').fun_sub
        (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).log hp2.ne'))).congr_deriv
      (by field_simp; ring)
  have hlog_eq : Real.log (1 + (1 / 5 : ℝ)) - Real.log (1 - (1 / 5 : ℝ)) = Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hg15 : g (1 / 5) = 73 / 180 - Real.log (3 / 2) := by dsimp [g]; rw [hlog_eq]; norm_num
  linarith

/-- Linear lower bound `t / 5.3 ≤ nesterovOmega t` for `1 / 2 ≤ t`. -/
theorem div_five_point_three_le_nesterovOmega {t : ℝ} (ht : 1 / 2 ≤ t) :
    t / (53 / 10 : ℝ) ≤ nesterovOmega t := by
  let q : ℝ → ℝ := fun s ↦ nesterovOmega s / s
  have hq_deriv : ∀ s : ℝ, 0 < s → HasDerivAt q ((Real.log (1 + s) - s / (1 + s)) / s ^ 2) s :=
    fun s hs ↦ by
      have hpos : 0 < 1 + s := by linarith
      exact ((hasDerivAt_nesterovOmega (by linarith : -1 < s)).fun_div (hasDerivAt_id' s)
        hs.ne').congr_deriv (by rw [nesterovOmega_def]; field_simp; ring)
  have hmono : MonotoneOn q (Ici (1 / 2)) := monotoneOn_of_deriv_nonneg (convex_Ici (1 / 2))
    (fun s hs ↦ (hq_deriv s (by linarith [mem_Ici.mp hs])).continuousAt.continuousWithinAt)
    (fun s hs ↦ by
      rw [interior_Ici] at hs
      exact (hq_deriv s (by linarith [mem_Ioi.mp hs])).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Ici] at hs
      have hs0 : 0 < s := by linarith [mem_Ioi.mp hs]
      have hpos : 0 < 1 + s := by linarith
      rw [(hq_deriv s hs0).deriv]
      have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hlog_inv
      have hsub : (1 + s)⁻¹ - 1 = -(s / (1 + s)) := by field_simp; ring
      exact div_nonneg (by linarith) (sq_nonneg s))
  have hq_half : 10 / 53 ≤ q (1 / 2) := by
    have hval : q (1 / 2) = 1 - 2 * Real.log (3 / 2) := by
      dsimp [q]; rw [nesterovOmega_def, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]; ring
    linarith [log_three_halves_le]
  have hdiv : 10 / 53 ≤ nesterovOmega t / t := hq_half.trans (hmono (le_refl (1 / 2)) ht ht)
  rw [le_div_iff₀ (by linarith : 0 < t)] at hdiv; linarith

/-- Sharp upper bound `nesterovOmegaStar t ≤ t ^ 2 / (2 * (1 - t))` for `0 ≤ t < 1`. -/
theorem nesterovOmegaStar_le_div_two_mul_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    nesterovOmegaStar t ≤ t ^ 2 / (2 * (1 - t)) := by
  have h := Real.neg_log_one_sub_sub_le ht0 ht1; rw [nesterovOmegaStar_def]; linarith

/-- Sharp lower bound `t ^ 2 / (2 - t) ≤ nesterovOmegaStar t` for `0 ≤ t < 1`. -/
theorem div_two_sub_le_nesterovOmegaStar {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ^ 2 / (2 - t) ≤ nesterovOmegaStar t := by
  let ψ : ℝ → ℝ := fun s ↦ nesterovOmegaStar s - s ^ 2 / (2 - s)
  suffices 0 ≤ ψ t by dsimp [ψ] at this; linarith
  refine nonneg_on_Icc_of_hasDerivAt (fun s ↦ s ^ 2 / ((1 - s) * (2 - s) ^ 2)) ht0 (by simp [ψ])
    (fun s hs ↦ ?_) fun s hs ↦ ?_
  · have hp1 : 1 - s ≠ 0 := by linarith [hs.2.trans_lt ht1]
    have hp2 : 2 - s ≠ 0 := by linarith [hs.2.trans_lt ht1]
    exact ((hasDerivAt_nesterovOmegaStar (hs.2.trans_lt ht1)).fun_sub
      ((hasDerivAt_pow 2 s).fun_div ((hasDerivAt_const s (2 : ℝ)).fun_sub (hasDerivAt_id' s))
        hp2)).congr_deriv (by field_simp; ring)
  · have hs_lt : s < t := (mem_Ioo.mp hs).2
    have hp1 : 0 < 1 - s := by linarith
    have hp2 : 0 < 2 - s := by linarith
    positivity

/-- Fenchel step identity: for `0 < e` and `0 ≤ g`, `α = g / (e * (e + g))` gives
`0 ≤ α * e < 1` and `-α * g + nesterovOmegaStar (α * e) = -nesterovOmega (g / e)`. -/
theorem fenchel_step_nesterovOmegaStar {e g : ℝ} (he : 0 < e) (hg : 0 ≤ g) :
    let α := g / (e * (e + g))
    0 ≤ α * e ∧ α * e < 1 ∧ -α * g + nesterovOmegaStar (α * e) = -nesterovOmega (g / e) := by
  intro α; have heg : 0 < e + g := by linarith
  have hαe : α * e = g / (e + g) := by dsimp [α]; field_simp
  refine ⟨by rw [hαe]; positivity, by rw [hαe, div_lt_one heg]; linarith, ?_⟩
  have h1 : 1 - α * e = ((e + g) / e)⁻¹ := by rw [hαe]; field_simp; ring
  have h2 : 1 + g / e = (e + g) / e := by field_simp
  rw [nesterovOmegaStar_def, nesterovOmega_def, h1, Real.log_inv, h2, hαe]
  dsimp [α]; field_simp; ring

private lemma zhaoFreund_quad_gap_le_add_three {M : ℝ} (hM : 0 < M) {d Γ : ℕ → ℝ} {j : ℕ}
    (hd0 : ∀ i ≤ j, 0 ≤ d i) (hdΓ : ∀ i ≤ j, d i ≤ Γ i)
    (hrec : ∀ i < j, d (i + 1) ≤ d i - Γ i ^ 2 / M) :
    ∀ k, 1 ≤ k → k ≤ j → d k ≤ M / ((k : ℝ) + 3) := by
  intro k hk1 hkj
  induction k with
  | zero => omega
  | succ m ih =>
    have hm_le : m ≤ j := Nat.le_of_succ_le hkj
    have hsq : d m ^ 2 / M ≤ Γ m ^ 2 / M :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (hd0 m hm_le) (hdΓ m hm_le) 2) hM.le
    have hstep : d (m + 1) ≤ d m - d m ^ 2 / M := (hrec m hkj).trans (by linarith)
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.succ_le_iff.mp hk1)) with rfl | hm_pos
    · have hid : M / 4 - (d 0 - d 0 ^ 2 / M) = (2 * d 0 - M) ^ 2 / (4 * M) := by field_simp; ring
      have hnn : 0 ≤ (2 * d 0 - M) ^ 2 / (4 * M) := by positivity
      simpa [Nat.cast_one, show (1 : ℝ) + 3 = 4 by norm_num] using (by linarith : d 1 ≤ M / 4)
    · have hih := ih hm_pos hm_le; let v : ℝ := M / ((m : ℝ) + 3)
      have hv_le : v ≤ M / 4 := div_le_div_of_nonneg_left hM.le (by norm_num)
        (by have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos; linarith)
      have hdiff : (v - v ^ 2 / M) - (d m - d m ^ 2 / M) = (v - d m) * (M - (d m + v)) / M := by
        field_simp; ring
      have hpos_prod : 0 ≤ (v - d m) * (M - (d m + v)) / M :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hih) (by linarith)) hM.le
      have hm3_pos : 0 < (m : ℝ) + 3 := by linarith
      have hm4_pos : 0 < (m : ℝ) + 4 := by linarith
      have hid : M / ((m : ℝ) + 4) - (v - v ^ 2 / M) =
          M / (((m : ℝ) + 3) ^ 2 * ((m : ℝ) + 4)) := by dsimp [v]; field_simp; ring
      have hgap : 0 < M / (((m : ℝ) + 3) ^ 2 * ((m : ℝ) + 4)) := by positivity
      rw [show ((m + 1 : ℕ) : ℝ) + 3 = (m : ℝ) + 4 by push_cast; ring]; linarith

/-- Zhao–Freund finite-horizon quadratic-gap recurrence: `d j ≤ M / j`. -/
theorem zhaoFreund_quad_gap_le {M : ℝ} (hM : 0 < M) {d Γ : ℕ → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hd0 : ∀ i ≤ j, 0 ≤ d i) (hdΓ : ∀ i ≤ j, d i ≤ Γ i)
    (hrec : ∀ i < j, d (i + 1) ≤ d i - Γ i ^ 2 / M) : d j ≤ M / (j : ℝ) :=
  (zhaoFreund_quad_gap_le_add_three hM hd0 hdΓ hrec j hj le_rfl).trans
    (div_le_div_of_nonneg_left hM.le (Nat.cast_pos.mpr hj) (by linarith))

/-- Zhao–Freund finite-horizon minimum-gap bound: `inf' (Iic j) _ Γ ≤ 2 * M / j`. -/
theorem zhaoFreund_inf_gap_le {M : ℝ} (hM : 0 < M) {d Γ : ℕ → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hd0 : ∀ i ≤ j, 0 ≤ d i) (hdΓ : ∀ i ≤ j, d i ≤ Γ i)
    (hrec : ∀ i < j, d (i + 1) ≤ d i - Γ i ^ 2 / M) :
    (Finset.Iic j).inf' Finset.nonempty_Iic Γ ≤ 2 * M / (j : ℝ) := by
  let μ : ℝ := (Finset.Iic j).inf' Finset.nonempty_Iic Γ
  have hμ_nonneg : 0 ≤ μ := (Finset.le_inf'_iff _ _).mpr fun i hi ↦
    (hd0 i (Finset.mem_Iic.mp hi)).trans (hdΓ i (Finset.mem_Iic.mp hi))
  rcases eq_or_lt_of_le hj with rfl | hj2
  · have hμ0 : μ ≤ Γ 0 := Finset.inf'_le Γ (Finset.mem_Iic.mpr (Nat.zero_le 1))
    have hΓ0_nonneg : 0 ≤ Γ 0 := (hd0 0 (Nat.zero_le 1)).trans (hdΓ 0 (Nat.zero_le 1))
    have hsq : Γ 0 ^ 2 ≤ M * Γ 0 := by
      have : Γ 0 ^ 2 / M ≤ Γ 0 := by
        linarith [hrec 0 Nat.zero_lt_one, hd0 1 le_rfl, hdΓ 0 (Nat.zero_le 1)]
      rwa [div_le_iff₀ hM, mul_comm] at this
    simpa [μ] using hμ0.trans (by nlinarith : Γ 0 ≤ 2 * M / (1 : ℝ))
  · let k : ℕ := j / 2; have hk1 : 1 ≤ k := by omega
    have hkj : k ≤ j := Nat.div_le_self j 2
    have hsum_le : ((j - k : ℕ) : ℝ) * μ ^ 2 ≤ M * (d k - d j) := by
      have h1 : ((j - k : ℕ) : ℝ) * μ ^ 2 ≤ ∑ i ∈ Finset.Ico k j, Γ i ^ 2 := by
        rw [← nsmul_eq_mul, ← Nat.card_Ico, ← Finset.sum_const]
        exact Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ hμ_nonneg
          (Finset.inf'_le Γ (Finset.mem_Iic.mpr (Finset.mem_Ico.mp hi).2.le)) 2
      have h2 : ∑ i ∈ Finset.Ico k j, Γ i ^ 2 ≤ ∑ i ∈ Finset.Ico k j, M * (d i - d (i + 1)) :=
        Finset.sum_le_sum fun i hi ↦ by
          have : Γ i ^ 2 / M ≤ d i - d (i + 1) := by linarith [hrec i (Finset.mem_Ico.mp hi).2]
          rwa [div_le_iff₀ hM, mul_comm] at this
      have htele : ∑ i ∈ Finset.Ico k j, (d i - d (i + 1)) = d k - d j := by
        rw [(Nat.add_sub_of_le hkj).symm]; generalize j - k = m
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k m), ihm]; ring
      rw [← Finset.mul_sum, htele] at h2; exact h1.trans h2
    have hk3_pos : 0 < (k : ℝ) + 3 := by positivity
    have hprod_bound : ((j - k : ℕ) : ℝ) * μ ^ 2 ≤ M ^ 2 / ((k : ℝ) + 3) := by
      have hdk := zhaoFreund_quad_gap_le_add_three hM hd0 hdΓ hrec k hk1 hkj
      calc ((j - k : ℕ) : ℝ) * μ ^ 2 ≤ M * (d k - d j) := hsum_le
        _ ≤ M * d k := mul_le_mul_of_nonneg_left (by linarith [hd0 j le_rfl]) hM.le
        _ ≤ M * (M / ((k : ℝ) + 3)) := mul_le_mul_of_nonneg_left hdk hM.le
        _ = M ^ 2 / ((k : ℝ) + 3) := by ring
    have h4 : (j : ℝ) ^ 2 ≤ 4 * ((k : ℝ) + 3) * ((j - k : ℕ) : ℝ) := by
      let r : ℕ := j % 2; have hr_cast : (r : ℝ) ≤ 1 := by exact_mod_cast (by omega : r ≤ 1)
      have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
      have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      rw [show j - k = k + r by omega, show (j : ℝ) = 2 * (k : ℝ) + (r : ℝ) by
        rw [show j = 2 * k + r by omega]; push_cast; ring]
      push_cast; nlinarith [mul_nonneg (by linarith : 0 ≤ 4 - (r : ℝ)) hr0]
    have hj_pos : 0 < (j : ℝ) := by positivity
    rw [le_div_iff₀ hk3_pos] at hprod_bound
    have hjμ : (j : ℝ) * μ ≤ 2 * M := by nlinarith [sq_nonneg μ]
    rwa [le_div_iff₀ hj_pos, mul_comm]

/-- Existential witness form of `zhaoFreund_inf_gap_le`: `∃ i ≤ j, Γ i ≤ 2 * M / j`. -/
theorem zhaoFreund_exists_min_gap_le {M : ℝ} (hM : 0 < M) {d Γ : ℕ → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hd0 : ∀ i ≤ j, 0 ≤ d i) (hdΓ : ∀ i ≤ j, d i ≤ Γ i)
    (hrec : ∀ i < j, d (i + 1) ≤ d i - Γ i ^ 2 / M) : ∃ i ≤ j, Γ i ≤ 2 * M / (j : ℝ) := by
  obtain ⟨i, hi, hΓi⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_Iic Γ
  exact ⟨i, Finset.mem_Iic.mp hi, hΓi ▸ zhaoFreund_inf_gap_le hM hj hd0 hdΓ hrec⟩

theorem zhaoFreund_quad_gap_le_of_forall {M : ℝ} (hM : 0 < M) {d Γ : ℕ → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hdΓ : ∀ i, d i ≤ Γ i)
    (hrec : ∀ i, d (i + 1) ≤ d i - Γ i ^ 2 / M) {j : ℕ} (hj : 1 ≤ j) : d j ≤ M / (j : ℝ) :=
  zhaoFreund_quad_gap_le hM hj (fun i _ ↦ hd0 i) (fun i _ ↦ hdΓ i) (fun i _ ↦ hrec i)

theorem zhaoFreund_inf_gap_le_of_forall {M : ℝ} (hM : 0 < M) {d Γ : ℕ → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hdΓ : ∀ i, d i ≤ Γ i)
    (hrec : ∀ i, d (i + 1) ≤ d i - Γ i ^ 2 / M) {j : ℕ} (hj : 1 ≤ j) :
    (Finset.Iic j).inf' Finset.nonempty_Iic Γ ≤ 2 * M / (j : ℝ) :=
  zhaoFreund_inf_gap_le hM hj (fun i _ ↦ hd0 i) (fun i _ ↦ hdΓ i) (fun i _ ↦ hrec i)

theorem zhaoFreund_exists_min_gap_le_of_forall {M : ℝ} (hM : 0 < M) {d Γ : ℕ → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hdΓ : ∀ i, d i ≤ Γ i)
    (hrec : ∀ i, d (i + 1) ≤ d i - Γ i ^ 2 / M) {j : ℕ} (hj : 1 ≤ j) :
    ∃ i ≤ j, Γ i ≤ 2 * M / (j : ℝ) :=
  zhaoFreund_exists_min_gap_le hM hj (fun i _ ↦ hd0 i) (fun i _ ↦ hdΓ i) (fun i _ ↦ hrec i)

end NesterovOmega

/-! ### 2. Directional Hessian, Third Derivative, Local Norm, Dikin Ball, and Self-Concordance -/

section SelfConcordantDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma fderiv_const_smul_real {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : ℝ) (g : E → G) (x : E) : fderiv ℝ (fun y ↦ c • g y) x = c • fderiv ℝ g x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · let _ : Invertible c := invertibleOfNonzero hc; exact fderiv_const_smul_of_invertible c

/-- Directional second Fréchet derivative `D²f(x)[h₁, h₂] = D(y ↦ Df(y)[h₁])(x)[h₂]`. -/
noncomputable def hessianForm (f : E → ℝ) (x h₁ h₂ : E) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ f y h₁) x h₂

lemma hessianForm_def (f : E → ℝ) (x h₁ h₂ : E) :
    hessianForm f x h₁ h₂ = fderiv ℝ (fun y ↦ fderiv ℝ f y h₁) x h₂ := rfl

@[simp, grind =] lemma hessianForm_zero_left (f : E → ℝ) (x h₂ : E) :
    hessianForm f x 0 h₂ = 0 := by simp [hessianForm_def]

@[simp, grind =] lemma hessianForm_zero_right (f : E → ℝ) (x h₁ : E) :
    hessianForm f x h₁ 0 = 0 := by simp [hessianForm_def]

/-- Symmetry `D²f(x)[h₁, h₂] = D²f(x)[h₂, h₁]` when `f` is `C²` at `x`. -/
theorem hessianForm_comm {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (h₁ h₂ : E) :
    hessianForm f x h₁ h₂ = hessianForm f x h₂ h₁ := by
  have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : ∀ u v, hessianForm f x u v = fderiv ℝ (fderiv ℝ f) x v u := fun u v ↦ by
    have hd : HasFDerivAt (fun y ↦ fderiv ℝ f y u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hf'.hasFDerivAt
    rw [hessianForm_def, hd.fderiv]; rfl
  rw [h1, h1]; exact hf.isSymmSndFDerivAt (by simp) h₂ h₁

theorem hessianForm_add_right (f : E → ℝ) (x h₁ h₂ h₃ : E) :
    hessianForm f x h₁ (h₂ + h₃) = hessianForm f x h₁ h₂ + hessianForm f x h₁ h₃ :=
  (fderiv ℝ (fun y ↦ fderiv ℝ f y h₁) x).map_add h₂ h₃

theorem hessianForm_add_left {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (h₁ h₂ h₃ : E) :
    hessianForm f x (h₁ + h₂) h₃ = hessianForm f x h₁ h₃ + hessianForm f x h₂ h₃ := by
  rw [hessianForm_comm hf, hessianForm_add_right, hessianForm_comm hf h₃ h₁,
    hessianForm_comm hf h₃ h₂]

theorem hessianForm_smul_left (f : E → ℝ) (x : E) (c : ℝ) (h₁ h₂ : E) :
    hessianForm f x (c • h₁) h₂ = c * hessianForm f x h₁ h₂ := by
  have hfun : (fun y ↦ fderiv ℝ f y (c • h₁)) = fun y ↦ c • fderiv ℝ f y h₁ := by
    ext y; exact (fderiv ℝ f y).map_smul c h₁
  rw [hessianForm_def, hfun, fderiv_const_smul_real]; rfl

theorem hessianForm_smul_right (f : E → ℝ) (x : E) (c : ℝ) (h₁ h₂ : E) :
    hessianForm f x h₁ (c • h₂) = c * hessianForm f x h₁ h₂ :=
  (fderiv ℝ (fun y ↦ fderiv ℝ f y h₁) x).map_smul c h₂

theorem hessianForm_neg_left (f : E → ℝ) (x h₁ h₂ : E) :
    hessianForm f x (-h₁) h₂ = -hessianForm f x h₁ h₂ := by
  simpa using hessianForm_smul_left f x (-1 : ℝ) h₁ h₂

theorem hessianForm_neg_right (f : E → ℝ) (x h₁ h₂ : E) :
    hessianForm f x h₁ (-h₂) = -hessianForm f x h₁ h₂ :=
  (fderiv ℝ (fun y ↦ fderiv ℝ f y h₁) x).map_neg h₂

theorem hessianForm_sub_right (f : E → ℝ) (x h₁ h₂ h₃ : E) :
    hessianForm f x h₁ (h₂ - h₃) = hessianForm f x h₁ h₂ - hessianForm f x h₁ h₃ :=
  (fderiv ℝ (fun y ↦ fderiv ℝ f y h₁) x).map_sub h₂ h₃

theorem hessianForm_sub_left {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (h₁ h₂ h₃ : E) :
    hessianForm f x (h₁ - h₂) h₃ = hessianForm f x h₁ h₃ - hessianForm f x h₂ h₃ := by
  rw [sub_eq_add_neg, hessianForm_add_left hf, hessianForm_neg_left, sub_eq_add_neg]

private lemma hasDerivAt_comp_ray {g : E → ℝ} {x h : E} {t : ℝ}
    (hg : DifferentiableAt ℝ g (x + t • h)) :
    HasDerivAt (fun s : ℝ ↦ g (x + s • h)) (fderiv ℝ g (x + t • h) h) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ x + s • h) ((0 : E) + (1 : ℝ) • h) t :=
    (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const h)
  exact hg.hasFDerivAt.comp_hasDerivAt t (by simpa only [zero_add, one_smul] using h0)

/-- Nonnegativity `D²f(x)[h, h] ≥ 0` for a `C²` convex function on an open set `Q`. -/
theorem hessianForm_self_nonneg {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q) (hconv : ConvexOn ℝ Q f)
    (hc2 : ContDiffOn ℝ 2 f Q) {x : E} (hx : x ∈ Q) (h : E) : 0 ≤ hessianForm f x h h := by
  let I : Set ℝ := {t : ℝ | x + t • h ∈ Q}
  have hI_open : IsOpen I :=
    (continuous_const.add (continuous_id.smul continuous_const)).isOpen_preimage _ hQ
  have h0I : (0 : ℝ) ∈ I := by simp [I, hx]
  have hcombo : ∀ {t₁ t₂ a b : ℝ}, a + b = 1 →
      x + (a * t₁ + b * t₂) • h = a • (x + t₁ • h) + b • (x + t₂ • h) := fun {t₁ t₂ a b} hab ↦ by
    calc x + (a * t₁ + b * t₂) • h = (a + b) • x + (a * t₁ + b * t₂) • h := by rw [hab, one_smul]
      _ = a • (x + t₁ • h) + b • (x + t₂ • h) := by module
  have hψ_conv : ConvexOn ℝ I (fun t ↦ f (x + t • h)) := by
    refine ⟨fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    · change x + (a * t₁ + b * t₂) • h ∈ Q
      have h1 : x + (a * t₁ + b * t₂) • h = a • (x + t₁ • h) + b • (x + t₂ • h) := hcombo hab
      rw [h1]; exact hconv.1 ht₁ ht₂ ha hb hab
    · dsimp
      have h1 : x + (a * t₁ + b * t₂) • h = a • (x + t₁ • h) + b • (x + t₂ • h) := hcombo hab
      rw [h1]; exact hconv.2 ht₁ ht₂ ha hb hab
  have hψ_deriv : ∀ t ∈ I, HasDerivAt (fun s ↦ f (x + s • h)) (fderiv ℝ f (x + t • h) h) t :=
    fun t ht ↦ hasDerivAt_comp_ray ((hc2.contDiffAt (hQ.mem_nhds ht)).differentiableAt two_ne_zero)
  have hmono_dψ := hψ_conv.monotoneOn_deriv fun t ht ↦ (hψ_deriv t ht).differentiableAt
  have hf' := ((hc2.contDiffAt (hQ.mem_nhds hx)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  have hg1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y h) (x + (0 : ℝ) • h) := by
    have hd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y h) x :=
      (ContinuousLinearMap.apply ℝ ℝ h).differentiableAt.comp x hf'
    simpa using hd
  have hray0 := hasDerivAt_comp_ray (t := 0) hg1
  simp only [zero_smul, add_zero, ← hessianForm_def] at hray0
  have hd2_at_0 : HasDerivAt (deriv (fun s : ℝ ↦ f (x + s • h))) (hessianForm f x h h) 0 := by
    refine hray0.congr_of_eventuallyEq ?_
    filter_upwards [hI_open.mem_nhds h0I] with s hs; exact (hψ_deriv s hs).deriv
  have hnonneg : 0 ≤ derivWithin (deriv (fun s : ℝ ↦ f (x + s • h))) I 0 :=
    hmono_dψ.derivWithin_nonneg
  rwa [derivWithin_of_isOpen hI_open h0I, hd2_at_0.deriv] at hnonneg

/-- Directional third Fréchet derivative `D³f(x)[h₁, h₂, h₃] = D(y ↦ D²f(y)[h₁, h₂])(x)[h₃]`. -/
noncomputable def thirdDerivForm (f : E → ℝ) (x h₁ h₂ h₃ : E) : ℝ :=
  fderiv ℝ (fun y ↦ hessianForm f y h₁ h₂) x h₃

lemma thirdDerivForm_def (f : E → ℝ) (x h₁ h₂ h₃ : E) :
    thirdDerivForm f x h₁ h₂ h₃ = fderiv ℝ (fun y ↦ hessianForm f y h₁ h₂) x h₃ := rfl

/-- Cubic homogeneity `D³f(x)[c • h, c • h, c • h] = c ^ 3 * D³f(x)[h, h, h]`. -/
theorem thirdDerivForm_smul_self (f : E → ℝ) (x : E) (c : ℝ) (h : E) :
    thirdDerivForm f x (c • h) (c • h) (c • h) = c ^ 3 * thirdDerivForm f x h h h := by
  have hfun : (fun y ↦ hessianForm f y (c • h) (c • h)) =
      fun y ↦ (c ^ 2) • hessianForm f y h h := by
    ext y; rw [hessianForm_smul_left, hessianForm_smul_right, smul_eq_mul]; ring
  rw [thirdDerivForm_def, hfun, fderiv_const_smul_real]
  simp only [smul_apply, map_smul, smul_eq_mul, thirdDerivForm_def]; ring

/-- Local Hessian seminorm `‖h‖_{f, x} = √(D²f(x)[h, h])`. -/
noncomputable def localNorm (f : E → ℝ) (x h : E) : ℝ := Real.sqrt (hessianForm f x h h)

lemma localNorm_def (f : E → ℝ) (x h : E) :
    localNorm f x h = Real.sqrt (hessianForm f x h h) := rfl

theorem localNorm_nonneg (f : E → ℝ) (x h : E) : 0 ≤ localNorm f x h := Real.sqrt_nonneg _

@[simp, grind =] lemma localNorm_zero (f : E → ℝ) (x : E) : localNorm f x 0 = 0 := by
  simp [localNorm_def]

theorem localNorm_neg (f : E → ℝ) (x h : E) : localNorm f x (-h) = localNorm f x h := by
  rw [localNorm_def, hessianForm_neg_left, hessianForm_neg_right, neg_neg, ← localNorm_def]

theorem localNorm_smul (f : E → ℝ) (x : E) (c : ℝ) (h : E) :
    localNorm f x (c • h) = |c| * localNorm f x h := by
  rw [localNorm_def, hessianForm_smul_left, hessianForm_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← localNorm_def]

theorem localNorm_sq {f : E → ℝ} {x h : E} (hpos : 0 ≤ hessianForm f x h h) :
    localNorm f x h ^ 2 = hessianForm f x h h := Real.sq_sqrt hpos

/-- Cauchy–Schwarz inequality `|D²f(x)[h₁, h₂]| ≤ ‖h₁‖_{f, x} * ‖h₂‖_{f, x}`. -/
theorem abs_hessianForm_le_mul_localNorm {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    (hconv : ConvexOn ℝ Q f) (hc2 : ContDiffOn ℝ 2 f Q) {x : E} (hx : x ∈ Q) (h₁ h₂ : E) :
    |hessianForm f x h₁ h₂| ≤ localNorm f x h₁ * localNorm f x h₂ := by
  have hf := hc2.contDiffAt (hQ.mem_nhds hx)
  have hpos := hessianForm_self_nonneg hQ hconv hc2 hx
  let A := hessianForm f x h₁ h₁; let B := hessianForm f x h₁ h₂; let C := hessianForm f x h₂ h₂
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2 := fun t ↦ by
    have h0 := hpos (h₁ + t • h₂)
    rw [hessianForm_add_left hf, hessianForm_add_right, hessianForm_add_right,
      hessianForm_smul_left, hessianForm_smul_right, hessianForm_smul_left,
      hessianForm_smul_right, hessianForm_comm hf h₂ h₁] at h0
    dsimp [A, B, C]; linarith
  rcases eq_or_lt_of_le (hpos h₂) with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad (-(A + 1) / (2 * B))
      have hC0' : C = 0 := hC0.symm; rw [hC0'] at hq
      have hmul : 2 * B * (-(A + 1) / (2 * B)) = -(A + 1) := by field_simp
      linarith [hpos h₁]
    simpa [show hessianForm f x h₁ h₂ = 0 from hB0] using
      mul_nonneg (localNorm_nonneg f x h₁) (localNorm_nonneg f x h₂)
  · have hq := hquad (-B / C)
    have hdisc : B ^ 2 ≤ A * C := by
      rw [show A + 2 * B * (-B / C) + C * (-B / C) ^ 2 = A - B ^ 2 / C by field_simp; ring] at hq
      have : B ^ 2 / C ≤ A := by linarith
      rwa [div_le_iff₀ hCpos] at this
    calc |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
      _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
      _ = localNorm f x h₁ * localNorm f x h₂ := Real.sqrt_mul (hpos h₁) C

/-- Triangle inequality `‖h₁ + h₂‖_{f, x} ≤ ‖h₁‖_{f, x} + ‖h₂‖_{f, x}`. -/
theorem localNorm_add_le {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q) (hconv : ConvexOn ℝ Q f)
    (hc2 : ContDiffOn ℝ 2 f Q) {x : E} (hx : x ∈ Q) (h₁ h₂ : E) :
    localNorm f x (h₁ + h₂) ≤ localNorm f x h₁ + localNorm f x h₂ := by
  have hf2 := hc2.contDiffAt (hQ.mem_nhds hx)
  have hpos := hessianForm_self_nonneg hQ hconv hc2 hx
  have hcs := (le_abs_self _).trans (abs_hessianForm_le_mul_localNorm hQ hconv hc2 hx h₁ h₂)
  have hsum_le : hessianForm f x (h₁ + h₂) (h₁ + h₂) ≤
      (localNorm f x h₁ + localNorm f x h₂) ^ 2 := by
    rw [hessianForm_add_left hf2, hessianForm_add_right, hessianForm_add_right,
      hessianForm_comm hf2 h₂ h₁, ← localNorm_sq (hpos h₁), ← localNorm_sq (hpos h₂)]; linarith
  calc localNorm f x (h₁ + h₂) ≤ Real.sqrt ((localNorm f x h₁ + localNorm f x h₂) ^ 2) :=
        Real.sqrt_le_sqrt hsum_le
    _ = localNorm f x h₁ + localNorm f x h₂ :=
        Real.sqrt_sq (add_nonneg (localNorm_nonneg f x h₁) (localNorm_nonneg f x h₂))

/-- Difference triangle inequality `‖h₁ - h₂‖_{f, x} ≤ ‖h₁‖_{f, x} + ‖h₂‖_{f, x}`. -/
theorem localNorm_sub_le {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q) (hconv : ConvexOn ℝ Q f)
    (hc2 : ContDiffOn ℝ 2 f Q) {x : E} (hx : x ∈ Q) (h₁ h₂ : E) :
    localNorm f x (h₁ - h₂) ≤ localNorm f x h₁ + localNorm f x h₂ := by
  rw [sub_eq_add_neg, ← localNorm_neg f x h₂]; exact localNorm_add_le hQ hconv hc2 hx h₁ (-h₂)

/-- Open Dikin ball `W_r(x) = {y : E | ‖y - x‖_{f, x} < r}`. -/
def dikinBall (f : E → ℝ) (x : E) (r : ℝ) : Set E := {y : E | localNorm f x (y - x) < r}

lemma dikinBall_def (f : E → ℝ) (x : E) (r : ℝ) :
    dikinBall f x r = {y : E | localNorm f x (y - x) < r} := rfl

@[simp, grind =] lemma mem_dikinBall_iff {f : E → ℝ} {x y : E} {r : ℝ} :
    y ∈ dikinBall f x r ↔ localNorm f x (y - x) < r := Iff.rfl

theorem self_mem_dikinBall (f : E → ℝ) (x : E) {r : ℝ} (hr : 0 < r) :
    x ∈ dikinBall f x r := by simp [hr]

/-- Standard Nesterov–Nemirovskii self-concordance of `f : E → ℝ` on `Q ⊆ E`. -/
def IsSelfConcordantOn (f : E → ℝ) (Q : Set E) : Prop :=
  IsOpen Q ∧ Convex ℝ Q ∧ ConvexOn ℝ Q f ∧ ContDiffOn ℝ 3 f Q ∧
    ∀ x ∈ Q, ∀ h : E, |thirdDerivForm f x h h h| ≤ 2 * (hessianForm f x h h) ^ ((3 : ℝ) / 2)

lemma isSelfConcordantOn_def (f : E → ℝ) (Q : Set E) :
    IsSelfConcordantOn f Q = (IsOpen Q ∧ Convex ℝ Q ∧ ConvexOn ℝ Q f ∧ ContDiffOn ℝ 3 f Q ∧
      ∀ x ∈ Q, ∀ h : E, |thirdDerivForm f x h h h| ≤ 2 * (hessianForm f x h h) ^ ((3 : ℝ) / 2)) :=
  rfl

@[simp, grind =] lemma isSelfConcordantOn_iff {f : E → ℝ} {Q : Set E} :
    IsSelfConcordantOn f Q ↔ IsOpen Q ∧ Convex ℝ Q ∧ ConvexOn ℝ Q f ∧ ContDiffOn ℝ 3 f Q ∧
      ∀ x ∈ Q, ∀ h : E, |thirdDerivForm f x h h h| ≤ 2 * (hessianForm f x h h) ^ ((3 : ℝ) / 2) :=
  Iff.rfl

lemma IsSelfConcordantOn.isOpen {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q) :
    IsOpen Q := hf.1

lemma IsSelfConcordantOn.convex {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q) :
    Convex ℝ Q := hf.2.1

lemma IsSelfConcordantOn.convexOn {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q) :
    ConvexOn ℝ Q f := hf.2.2.1

lemma IsSelfConcordantOn.contDiffOn {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q) :
    ContDiffOn ℝ 3 f Q := hf.2.2.2.1

lemma IsSelfConcordantOn.contDiffOn_two {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q) :
    ContDiffOn ℝ 2 f Q := hf.contDiffOn.of_le (by norm_num)

lemma IsSelfConcordantOn.contDiffAt {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q)
    {x : E} (hx : x ∈ Q) : ContDiffAt ℝ 3 f x := hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hx)

lemma IsSelfConcordantOn.hessianForm_self_nonneg {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x : E} (hx : x ∈ Q) (h : E) : 0 ≤ hessianForm f x h h :=
  InteriorPoint.hessianForm_self_nonneg hf.isOpen hf.convexOn hf.contDiffOn_two hx h

lemma IsSelfConcordantOn.abs_thirdDerivForm_le {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x : E} (hx : x ∈ Q) (h : E) :
    |thirdDerivForm f x h h h| ≤ 2 * (hessianForm f x h h) ^ ((3 : ℝ) / 2) := hf.2.2.2.2 x hx h

/-- Self-concordance third-derivative bound expressed in terms of `localNorm f x h ^ 3`. -/
theorem IsSelfConcordantOn.abs_thirdDerivForm_le_two_mul_localNorm_cube {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x : E} (hx : x ∈ Q) (h : E) :
    |thirdDerivForm f x h h h| ≤ 2 * localNorm f x h ^ 3 := by
  have hrpow : (hessianForm f x h h) ^ ((3 : ℝ) / 2) = localNorm f x h ^ 3 := by
    rw [localNorm_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (hf.hessianForm_self_nonneg hx h)]
    norm_num
  rw [← hrpow]; exact hf.abs_thirdDerivForm_le hx h

/-- Closed self-concordance of `f : E → ℝ` on `Q ⊆ E`. -/
def IsClosedSelfConcordantOn (f : E → ℝ) (Q : Set E) : Prop :=
  IsSelfConcordantOn f Q ∧ ∀ x₀ ∈ frontier Q, Tendsto f (𝓝[Q] x₀) atTop

lemma isClosedSelfConcordantOn_def (f : E → ℝ) (Q : Set E) :
    IsClosedSelfConcordantOn f Q =
      (IsSelfConcordantOn f Q ∧ ∀ x₀ ∈ frontier Q, Tendsto f (𝓝[Q] x₀) atTop) := rfl

@[simp, grind =] lemma isClosedSelfConcordantOn_iff {f : E → ℝ} {Q : Set E} :
    IsClosedSelfConcordantOn f Q ↔
      IsSelfConcordantOn f Q ∧ ∀ x₀ ∈ frontier Q, Tendsto f (𝓝[Q] x₀) atTop := Iff.rfl

lemma IsClosedSelfConcordantOn.isSelfConcordantOn {f : E → ℝ} {Q : Set E}
    (hf : IsClosedSelfConcordantOn f Q) : IsSelfConcordantOn f Q := hf.1

lemma IsClosedSelfConcordantOn.tendsto_frontier {f : E → ℝ} {Q : Set E}
    (hf : IsClosedSelfConcordantOn f Q) {x₀ : E} (hx₀ : x₀ ∈ frontier Q) :
    Tendsto f (𝓝[Q] x₀) atTop := hf.2 x₀ hx₀

/-- Metric `ε`-`δ` characterization of `IsClosedSelfConcordantOn`. -/
theorem isClosedSelfConcordantOn_iff_forall_mem_frontier {f : E → ℝ} {Q : Set E} :
    IsClosedSelfConcordantOn f Q ↔
      IsSelfConcordantOn f Q ∧
        ∀ x₀ ∈ frontier Q, ∀ M : ℝ, ∃ δ > 0, ∀ y ∈ Q, ‖y - x₀‖ < δ → M ≤ f y := by
  refine and_congr_right fun _ ↦ forall₂_congr fun x₀ _ ↦ ?_
  rw [tendsto_atTop]; refine forall_congr' fun M ↦ ?_
  rw [eventually_iff, Metric.mem_nhdsWithin_iff]
  exact ⟨fun ⟨ε, hε, hs⟩ ↦ ⟨ε, hε, fun y hy hn ↦
      hs ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hn, hy⟩⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun y ⟨hn, hy⟩ ↦ h y hy (by rw [← dist_eq_norm]; exact hn)⟩⟩

end SelfConcordantDefs

/-! ### 3. Dikin Ellipsoid Inclusion, Lower/Upper Bounds, and Closure Operations -/

section SelfConcordantTheorems

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma ray_mem_of_endpoints {Q : Set E} (hQ : Convex ℝ Q) {x h : E} {b : ℝ} (hb0 : 0 ≤ b)
    (hx : x ∈ Q) (hb : x + b • h ∈ Q) : ∀ t ∈ Icc 0 b, x + t • h ∈ Q := fun t ht ↦ by
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · simpa [le_antisymm ht.2 ht.1] using hx
  · have heq : x + t • h = (1 - t / b) • x + (t / b) • (x + b • h) := by
      calc x + t • h = ((1 - t / b) + t / b) • x + t • h := by ring_nf; rw [one_smul]
        _ = (1 - t / b) • x + (t / b) • (x + b • h) := by
          rw [smul_add, smul_smul, div_mul_cancel₀ _ hb_pos.ne']; module
    rw [heq]; exact hQ hx hb (sub_nonneg.mpr ((div_le_one hb_pos).mpr ht.2))
      (div_nonneg ht.1 hb_pos.le) (by ring)

private lemma ray_hasDerivAt_one {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    (hc3 : ContDiffOn ℝ 3 f Q) {x h : E} {t : ℝ} (ht : x + t • h ∈ Q) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • h)) (fderiv ℝ f (x + t • h) h) t :=
  hasDerivAt_comp_ray ((hc3.contDiffAt (hQ.mem_nhds ht)).differentiableAt (by norm_num))

private lemma ray_hasDerivAt_two {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    (hc3 : ContDiffOn ℝ 3 f Q) {x h : E} {t : ℝ} (ht : x + t • h ∈ Q) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • h) h) (hessianForm f (x + t • h) h h) t := by
  have hf' := ((hc3.contDiffAt (hQ.mem_nhds ht)).fderiv_right (m := 2)
    (by norm_num)).differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y h) (x + t • h) :=
    (ContinuousLinearMap.apply ℝ ℝ h).differentiableAt.comp (x + t • h) hf'
  simpa only [hessianForm_def] using hasDerivAt_comp_ray hd

private lemma contDiffOn_hessianForm_eval {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    (hc3 : ContDiffOn ℝ 3 f Q) (h₁ h₂ : E) :
    ContDiffOn ℝ 1 (fun y ↦ hessianForm f y h₁ h₂) Q :=
  (((hc3.fderiv_of_isOpen hQ (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).clm_apply
    contDiffOn_const).fderiv_of_isOpen hQ (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
    contDiffOn_const

private lemma ray_hasDerivAt_three {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    (hc3 : ContDiffOn ℝ 3 f Q) {x h : E} {t : ℝ} (ht : x + t • h ∈ Q) :
    HasDerivAt (fun s : ℝ ↦ hessianForm f (x + s • h) h h)
      (thirdDerivForm f (x + t • h) h h h) t := by
  have hdiff := ((contDiffOn_hessianForm_eval hQ hc3 h h).contDiffAt
    (hQ.mem_nhds ht)).differentiableAt one_ne_zero
  simpa only [thirdDerivForm_def] using hasDerivAt_comp_ray hdiff

private lemma inv_sqrt_lip_on_pos_interval {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q)
    {x h : E} {u v : ℝ} (huv : u ≤ v) (hseg : ∀ s ∈ Icc u v, x + s • h ∈ Q)
    (hpos : ∀ s ∈ Icc u v, 0 < hessianForm f (x + s • h) h h) :
    |(hessianForm f (x + v • h) h h) ^ (-(1 / 2 : ℝ)) -
      (hessianForm f (x + u • h) h h) ^ (-(1 / 2 : ℝ))| ≤ v - u := by
  let ψ2 : ℝ → ℝ := fun s ↦ hessianForm f (x + s • h) h h
  let d : ℝ → ℝ :=
    fun s ↦ -(1 / 2 : ℝ) * thirdDerivForm f (x + s • h) h h h * ψ2 s ^ (-(3 / 2 : ℝ))
  have hhd : ∀ s ∈ Icc u v, HasDerivAt (fun w ↦ ψ2 w ^ (-(1 / 2 : ℝ))) (d s) s := fun s hs ↦ by
    have hd := HasDerivAt.rpow_const (ray_hasDerivAt_three hf.isOpen hf.contDiffOn (hseg s hs))
      (p := -(1 / 2 : ℝ)) (Or.inl (hpos s hs).ne')
    refine hd.congr_deriv ?_; dsimp [d, ψ2]
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
  have hnorm : ∀ s ∈ Ico u v, ‖d s‖ ≤ 1 := fun s hs ↦ by
    have hps := hpos s ⟨hs.1, hs.2.le⟩
    have hpow : ψ2 s ^ ((3 : ℝ) / 2) * ψ2 s ^ (-(3 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hps]; norm_num
    have hsc := hf.abs_thirdDerivForm_le (hseg s ⟨hs.1, hs.2.le⟩) h
    have hrp := Real.rpow_pos_of_pos hps (-(3 / 2 : ℝ))
    rw [Real.norm_eq_abs]
    calc |d s| = (1 / 2 : ℝ) * |thirdDerivForm f (x + s • h) h h h| * ψ2 s ^ (-(3 / 2 : ℝ)) := by
          dsimp [d]; rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos hrp]
      _ ≤ (1 / 2 : ℝ) * (2 * ψ2 s ^ ((3 : ℝ) / 2)) * ψ2 s ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = 1 := by linear_combination hpow
  simpa [Real.norm_eq_abs, one_mul, ψ2] using
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s hs ↦ (hhd s hs).hasDerivWithinAt) hnorm v
      (right_mem_Icc.mpr huv)

private lemma ray_hessian_pos_right {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q)
    {x h : E} {a b : ℝ} (_hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, x + t • h ∈ Q)
    (hpos₀ : 0 < hessianForm f (x + a • h) h h) :
    ∀ t ∈ Icc a b, 0 < hessianForm f (x + t • h) h h := by
  let ψ2 : ℝ → ℝ := fun s ↦ hessianForm f (x + s • h) h h
  have hψ2_cont : ContinuousOn ψ2 (Icc a b) := fun s hs ↦
    (ray_hasDerivAt_three hf.isOpen hf.contDiffOn (hseg s hs)).continuousAt.continuousWithinAt
  intro t ht; by_contra hle
  have ht0 : ψ2 t = 0 := le_antisymm (not_lt.mp hle) (hf.hessianForm_self_nonneg (hseg t ht) h)
  let Z := {s ∈ Icc a t | ψ2 s = 0}
  have hZ_closed : IsClosed Z :=
    (hψ2_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  let c := sInf Z
  have hc : c ∈ Z := hZ_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, ht0⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hac : a < c := lt_of_le_of_ne hc.1.1 fun heq ↦ by
    have : ψ2 a = 0 := heq ▸ hc.2; linarith
  have hopen : ∀ s ∈ Ico a c, 0 < ψ2 s := fun s hs ↦ by
    have hnn := hf.hessianForm_self_nonneg (hseg s ⟨hs.1, hs.2.le.trans (hc.1.2.trans ht.2)⟩) h
    rcases eq_or_lt_of_le hnn with hs0 | hspos
    · exfalso; exact absurd (csInf_le (⟨a, fun _ hz ↦ hz.1.1⟩ : BddBelow Z)
        (⟨⟨hs.1, hs.2.le.trans hc.1.2⟩, hs0.symm⟩ : s ∈ Z)) (not_le.mpr hs.2)
    · exact hspos
  have hbd : ∀ s ∈ Ico a c, (ψ2 a ^ (-(1 / 2 : ℝ)) + (c - a)) ^ (-2 : ℝ) ≤ ψ2 s := fun s hs ↦ by
    have hpos_s : ∀ w ∈ Icc a s, 0 < ψ2 w := fun w hw ↦ hopen w ⟨hw.1, lt_of_le_of_lt hw.2 hs.2⟩
    have hlip := inv_sqrt_lip_on_pos_interval hf hs.1
      (fun w hw ↦ hseg w ⟨hw.1, (hw.2.trans hs.2.le).trans (hc.1.2.trans ht.2)⟩) hpos_s
    have hle : ψ2 s ^ (-(1 / 2 : ℝ)) ≤ ψ2 a ^ (-(1 / 2 : ℝ)) + (c - a) := by
      have := (abs_le.mp hlip).2; linarith [hs.2]
    rw [← show (ψ2 s ^ (-(1 / 2 : ℝ))) ^ (-2 : ℝ) = ψ2 s by
      rw [← Real.rpow_mul (hpos_s s ⟨hs.1, le_rfl⟩).le]; norm_num]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (hpos_s s ⟨hs.1, le_rfl⟩) _) hle
      (by norm_num)
  have hcont : ContinuousWithinAt ψ2 (Ico a c) c :=
    (ray_hasDerivAt_three hf.isOpen hf.contDiffOn
      (hseg c ⟨hc.1.1, hc.1.2.trans ht.2⟩)).continuousAt.continuousWithinAt
  have hne : (𝓝[Ico a c] c).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico hac.ne]; exact ⟨hac.le, le_rfl⟩)
  have hlim : (ψ2 a ^ (-(1 / 2 : ℝ)) + (c - a)) ^ (-2 : ℝ) ≤ ψ2 c :=
    ge_of_tendsto hcont (eventually_nhdsWithin_of_forall hbd)
  have hbp : 0 < ψ2 a ^ (-(1 / 2 : ℝ)) + (c - a) := by
    linarith [Real.rpow_pos_of_pos hpos₀ (-(1 / 2 : ℝ))]
  linarith [Real.rpow_pos_of_pos hbp (-2 : ℝ), hc.2]

private lemma ray_hessian_pos_of_pos {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q)
    {x h : E} {a b : ℝ} (hseg : ∀ t ∈ Icc a b, x + t • h ∈ Q)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hpos₀ : 0 < hessianForm f (x + t₀ • h) h h) :
    ∀ t ∈ Icc a b, 0 < hessianForm f (x + t • h) h h := by
  intro t ht
  rcases le_total t₀ t with htt₀ | htt₀
  · exact ray_hessian_pos_right hf htt₀ (fun s hs ↦ hseg s ⟨ht₀.1.trans hs.1, hs.2.trans ht.2⟩)
      hpos₀ t ⟨htt₀, le_rfl⟩
  · have hseg' : ∀ s ∈ Icc (-t₀) (-t), x + s • (-h) ∈ Q := fun s hs ↦ by
      have hs1 : t ≤ -s := by linarith [hs.2]
      have hs2 : -s ≤ t₀ := by linarith [hs.1]
      simpa only [smul_neg, ← neg_smul] using hseg (-s) ⟨ht.1.trans hs1, hs2.trans ht₀.2⟩
    have hpos' : 0 < hessianForm f (x + (-t₀) • (-h)) (-h) (-h) := by
      simpa [hessianForm_neg_left, hessianForm_neg_right] using hpos₀
    simpa [hessianForm_neg_left, hessianForm_neg_right] using
      ray_hessian_pos_right hf (neg_le_neg htt₀) hseg' hpos' (-t) ⟨neg_le_neg htt₀, le_rfl⟩

private lemma rpow_neg_two_inv_eq {r s : ℝ} (hr : 0 < r) (hs : 0 < 1 + s * r) :
    (1 / r + s) ^ (-2 : ℝ) = r ^ 2 / (1 + s * r) ^ 2 := by
  have h1 : 1 / r + s = (1 + s * r) / r := by field_simp
  rw [h1, show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast,
    div_pow, inv_div]

private lemma ray_inv_sqrt_hessian_bounds {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q)
    {x h : E} (hx : x ∈ Q) {b : ℝ} (hb0 : 0 ≤ b) (hb : x + b • h ∈ Q)
    (hpos0 : 0 < hessianForm f x h h) :
    ∀ t ∈ Icc 0 b,
      (localNorm f x h) ^ 2 / (1 + t * localNorm f x h) ^ 2 ≤ hessianForm f (x + t • h) h h ∧
      ((t * localNorm f x h < 1) →
        hessianForm f (x + t • h) h h ≤ (localNorm f x h) ^ 2 / (1 - t * localNorm f x h) ^ 2) := by
  have hseg := ray_mem_of_endpoints hf.convex hb0 hx hb
  have hpos_seg := ray_hessian_pos_of_pos hf hseg ⟨le_rfl, hb0⟩ (by simpa using hpos0)
  let r : ℝ := localNorm f x h; have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos0
  have hr_sq : r ^ 2 = hessianForm f x h h := localNorm_sq hpos0.le
  let φ : ℝ → ℝ := fun s ↦ (hessianForm f (x + s • h) h h) ^ (-(1 / 2 : ℝ))
  have hφ0 : φ 0 = 1 / r := by
    dsimp [φ]; rw [zero_smul, add_zero, ← hr_sq, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
    norm_num [Real.rpow_neg_one]
  intro t ht
  have hlip := inv_sqrt_lip_on_pos_interval hf ht.1
    (fun s hs ↦ hseg s ⟨hs.1, hs.2.trans ht.2⟩) (fun s hs ↦ hpos_seg s ⟨hs.1, hs.2.trans ht.2⟩)
  have hφt_pos : 0 < φ t := Real.rpow_pos_of_pos (hpos_seg t ht) _
  have hinv_eq : φ t ^ (-2 : ℝ) = hessianForm f (x + t • h) h h := by
    dsimp [φ]; rw [← Real.rpow_mul (hpos_seg t ht).le]; norm_num
  refine ⟨?_, fun htr ↦ ?_⟩
  · have hup : φ t ≤ 1 / r + t := by linarith [(abs_le.mp hlip).2, hφ0]
    change r ^ 2 / (1 + t * r) ^ 2 ≤ hessianForm f (x + t • h) h h
    rw [← hinv_eq, ← rpow_neg_two_inv_eq hr_pos (by nlinarith [ht.1, hr_pos])]
    exact Real.rpow_le_rpow_of_nonpos hφt_pos hup (by norm_num)
  · have hlo : 1 / r - t ≤ φ t := by linarith [(abs_le.mp hlip).1, hφ0]
    have hlow_pos : 0 < 1 / r - t := by
      have h1 : (1 - t * r) / r = 1 / r - t := by field_simp
      rw [← h1]; exact div_pos (by linarith) hr_pos
    have hfrac : (1 / r - t) ^ (-2 : ℝ) = r ^ 2 / (1 - t * r) ^ 2 := by
      simpa only [neg_mul, ← sub_eq_add_neg] using
        rpow_neg_two_inv_eq (s := -t) hr_pos (by linarith)
    change hessianForm f (x + t • h) h h ≤ r ^ 2 / (1 - t * r) ^ 2
    rw [← hinv_eq, ← hfrac]; exact Real.rpow_le_rpow_of_nonpos hlow_pos hlo (by norm_num)

/-- Hessian evolution lower bound for self-concordant functions. -/
theorem IsSelfConcordantOn.hessianForm_add_smul_ge {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x : E} (hx : x ∈ Q) {t : ℝ} (ht : 0 ≤ t) {h : E}
    (hxth : x + t • h ∈ Q) :
    localNorm f x h ^ 2 / (1 + t * localNorm f x h) ^ 2 ≤ hessianForm f (x + t • h) h h := by
  rcases eq_or_lt_of_le (hf.hessianForm_self_nonneg hx h) with h0 | hpos0
  · have hzero : localNorm f x h ^ 2 / (1 + t * localNorm f x h) ^ 2 = 0 := by
      simp [localNorm_def, ← h0]
    rw [hzero]; exact hf.hessianForm_self_nonneg hxth h
  · exact (ray_inv_sqrt_hessian_bounds hf hx ht hxth hpos0 t ⟨ht, le_rfl⟩).1

private lemma nonneg_on_Icc_of_second_deriv {φ φ' : ℝ → ℝ} (φ'' : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h0 : φ 0 = 0) (hd0 : φ' 0 = 0) (hd1 : ∀ t ∈ Icc 0 b, HasDerivAt φ (φ' t) t)
    (hd2 : ∀ t ∈ Icc 0 b, HasDerivAt φ' (φ'' t) t) (hnn : ∀ t ∈ Ioo 0 b, 0 ≤ φ'' t) :
    0 ≤ φ b :=
  nonneg_on_Icc_of_hasDerivAt φ' hb h0 hd1 fun _ ht ↦
    nonneg_on_Icc_of_hasDerivAt φ'' ht.1.le hd0 (fun s hs ↦ hd2 s ⟨hs.1, hs.2.trans ht.2.le⟩)
      fun s hs ↦ hnn s ⟨hs.1, hs.2.trans ht.2⟩

/-- Universal lower convexity bound `f x + Df(x)[h] + ω(‖h‖_{f, x}) ≤ f (x + h)`. -/
theorem IsSelfConcordantOn.add_nesterovOmega_le {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x h : E} (hx : x ∈ Q) (hxh : x + h ∈ Q) :
    f x + fderiv ℝ f x h + nesterovOmega (localNorm f x h) ≤ f (x + h) := by
  let r := localNorm f x h; have hr0 := localNorm_nonneg f x h
  have hseg := ray_mem_of_endpoints hf.convex zero_le_one hx (by simpa using hxh)
  let Φ : ℝ → ℝ := fun t ↦ f (x + t • h) - f x - t * fderiv ℝ f x h - nesterovOmega (t * r)
  let Φ' : ℝ → ℝ := fun t ↦ fderiv ℝ f (x + t • h) h - fderiv ℝ f x h - r * (t * r) / (1 + t * r)
  suffices 0 ≤ Φ 1 by simp only [Φ, one_smul, one_mul] at this; linarith
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦ'0 : Φ' 0 = 0 := by simp [Φ']
  refine nonneg_on_Icc_of_second_deriv
    (fun t ↦ hessianForm f (x + t • h) h h - r ^ 2 / (1 + t * r) ^ 2)
    zero_le_one hΦ0 hΦ'0 (fun t ht ↦ ?_) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · have hmul : HasDerivAt (fun s : ℝ ↦ s * r) r t := by simpa using (hasDerivAt_id' t).mul_const r
    have hω : HasDerivAt (fun s : ℝ ↦ nesterovOmega (s * r)) (r * (t * r / (1 + t * r))) t :=
      ((hasDerivAt_nesterovOmega (by nlinarith [ht.1, hr0])).comp t hmul).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ f x + s * fderiv ℝ f x h) (fderiv ℝ f x h) t :=
      ((hasDerivAt_const t (f x)).fun_add
        ((hasDerivAt_id' t).mul_const (fderiv ℝ f x h))).congr_deriv (by ring)
    have h1 := (((ray_hasDerivAt_one hf.isOpen hf.contDiffOn (hseg t ht)).fun_sub hlin).fun_sub
      hω).congr_deriv (show fderiv ℝ f (x + t • h) h - fderiv ℝ f x h -
        r * (t * r / (1 + t * r)) = Φ' t by dsimp [Φ']; ring)
    simpa only [Φ, sub_sub] using h1
  · have hpos_den : 0 < 1 + t * r := by nlinarith [ht.1, hr0]
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + s * r) r t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).mul_const r)).congr_deriv (by ring)
    have hnum : HasDerivAt (fun s : ℝ ↦ r * (s * r)) (r * r) t :=
      (((hasDerivAt_id' t).mul_const r).const_mul r).congr_deriv (by ring)
    have hq := (hnum.fun_div hden hpos_den.ne').congr_deriv (show (r * r * (1 + t * r) -
      r * (t * r) * r) / (1 + t * r) ^ 2 = r ^ 2 / (1 + t * r) ^ 2 by field_simp; ring)
    exact (((ray_hasDerivAt_two hf.isOpen hf.contDiffOn (hseg t ht)).fun_sub
      (hasDerivAt_const t (fderiv ℝ f x h))).fun_sub hq).congr_deriv (by ring)
  · have := hf.hessianForm_add_smul_ge hx ht.1.le (hseg t ⟨ht.1.le, ht.2.le⟩); dsimp [r]; linarith

private lemma le_add_nesterovOmegaStar_on_segment {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x h : E} (hx : x ∈ Q) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : x + b • h ∈ Q) (hbr : b * localNorm f x h < 1) :
    f (x + b • h) ≤ f x + b * fderiv ℝ f x h + nesterovOmegaStar (b * localNorm f x h) := by
  let r := localNorm f x h; have hr0 := localNorm_nonneg f x h
  have hseg := ray_mem_of_endpoints hf.convex hb0 hx hb
  let Ψ : ℝ → ℝ := fun t ↦ nesterovOmegaStar (t * r) + f x + t * fderiv ℝ f x h - f (x + t • h)
  let Ψ' : ℝ → ℝ := fun t ↦ r * (t * r) / (1 - t * r) + fderiv ℝ f x h - fderiv ℝ f (x + t • h) h
  suffices 0 ≤ Ψ b by dsimp [Ψ] at this; linarith
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hΨ'0 : Ψ' 0 = 0 := by simp [Ψ']
  refine nonneg_on_Icc_of_second_deriv
    (fun t ↦ r ^ 2 / (1 - t * r) ^ 2 - hessianForm f (x + t • h) h h)
    hb0 hΨ0 hΨ'0 (fun t ht ↦ ?_) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · have htr : t * r < 1 := (mul_le_mul_of_nonneg_right ht.2 hr0).trans_lt hbr
    have hmul : HasDerivAt (fun s : ℝ ↦ s * r) r t := by simpa using (hasDerivAt_id' t).mul_const r
    have hω : HasDerivAt (fun s : ℝ ↦ nesterovOmegaStar (s * r)) (r * (t * r / (1 - t * r))) t := by
      have hc : HasDerivAt (nesterovOmegaStar ∘ fun s : ℝ ↦ s * r) (t * r / (1 - t * r) * r) t :=
        (hasDerivAt_nesterovOmegaStar htr).comp t hmul
      exact hc.congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ f x + s * fderiv ℝ f x h) (fderiv ℝ f x h) t :=
      ((hasDerivAt_const t (f x)).fun_add
        ((hasDerivAt_id' t).mul_const (fderiv ℝ f x h))).congr_deriv (by ring)
    have hd := ((hω.fun_add hlin).fun_sub
      (ray_hasDerivAt_one hf.isOpen hf.contDiffOn (hseg t ht))).congr_deriv
        (show r * (t * r / (1 - t * r)) + fderiv ℝ f x h - fderiv ℝ f (x + t • h) h = Ψ' t by
          dsimp [Ψ']; ring)
    simpa only [Ψ, add_assoc] using hd
  · have htr : t * r < 1 := (mul_le_mul_of_nonneg_right ht.2 hr0).trans_lt hbr
    have hpos_den : 0 < 1 - t * r := sub_pos.mpr htr
    have hden : HasDerivAt (fun s : ℝ ↦ 1 - s * r) (-r) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).mul_const r)).congr_deriv (by ring)
    have hnum : HasDerivAt (fun s : ℝ ↦ r * (s * r)) (r * r) t :=
      (((hasDerivAt_id' t).mul_const r).const_mul r).congr_deriv (by ring)
    have hq := (hnum.fun_div hden hpos_den.ne').congr_deriv (show (r * r * (1 - t * r) -
      r * (t * r) * -r) / (1 - t * r) ^ 2 = r ^ 2 / (1 - t * r) ^ 2 by field_simp; ring)
    exact ((hq.fun_add (hasDerivAt_const t (fderiv ℝ f x h))).fun_sub
      (ray_hasDerivAt_two hf.isOpen hf.contDiffOn (hseg t ht))).congr_deriv (by ring)
  · have htr : t * r < 1 := (mul_le_mul_of_nonneg_right ht.2.le hr0).trans_lt hbr
    rcases eq_or_lt_of_le (hf.hessianForm_self_nonneg hx h) with h0 | hpos0
    · have hzero : hessianForm f (x + t • h) h h = 0 := by
        by_contra hne
        have hp := ray_hessian_pos_of_pos hf hseg ⟨ht.1.le, ht.2.le⟩
          (lt_of_le_of_ne (hf.hessianForm_self_nonneg (hseg t ⟨ht.1.le, ht.2.le⟩) h)
            (Ne.symm hne)) 0 ⟨le_rfl, hb0⟩
        simp only [zero_smul, add_zero] at hp; linarith [h0]
      simp [r, localNorm_def, ← h0, hzero]
    · have hbd := (ray_inv_sqrt_hessian_bounds hf hx hb0 hb hpos0 t ⟨ht.1.le, ht.2.le⟩).2 htr
      dsimp [r]; linarith

/-- For a closed self-concordant function `f` on `Q` and `x ∈ Q`, `‖h‖_{f, x} < 1 → x + h ∈ Q`. -/
theorem IsClosedSelfConcordantOn.add_mem_of_localNorm_lt_one {f : E → ℝ} {Q : Set E}
    (hf : IsClosedSelfConcordantOn f Q) {x h : E} (hx : x ∈ Q) (hh : localNorm f x h < 1) :
    x + h ∈ Q := by
  by_contra hnot
  let B : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | x + t • h ∉ Q}
  have hB_closed : IsClosed B := isClosed_Icc.inter <|
    hf.isSelfConcordantOn.isOpen.isClosed_compl.preimage
      (continuous_const.add (continuous_id.smul continuous_const))
  let tPlus : ℝ := sInf B
  have htPlus : tPlus ∈ B :=
    hB_closed.csInf_mem ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hnot⟩ ⟨0, fun _ ht ↦ ht.1.1⟩
  have htPlus_pos : 0 < tPlus :=
    lt_of_le_of_ne htPlus.1.1 fun h0 ↦ htPlus.2 (h0 ▸ by simpa using hx)
  have hseg_lt : ∀ t ∈ Ico 0 tPlus, x + t • h ∈ Q := fun t ht ↦ by
    by_contra hn
    linarith [csInf_le (⟨0, fun _ hz ↦ hz.1.1⟩ : BddBelow B)
      (⟨⟨ht.1, ht.2.le.trans htPlus.1.2⟩, hn⟩ : t ∈ B), ht.2]
  let x₀ : E := x + tPlus • h
  have hnear : ∀ ε > 0, ∃ t ∈ Ico 0 tPlus, ‖(x + t • h) - x₀‖ < ε := fun ε hε ↦ by
    rcases eq_or_ne ‖h‖ 0 with hh0 | hhne
    · exact ⟨0, ⟨le_rfl, htPlus_pos⟩, by simpa [x₀, norm_eq_zero.mp hh0] using hε⟩
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hhne)
      let δ := min (tPlus / 2) (ε / (2 * ‖h‖))
      have hδ : 0 < δ := lt_min (half_pos htPlus_pos) (div_pos hε (by positivity))
      refine ⟨tPlus - δ, ⟨by linarith [min_le_left (tPlus / 2) (ε / (2 * ‖h‖))], by linarith⟩, ?_⟩
      rw [show x + (tPlus - δ) • h - x₀ = (-δ) • h by dsimp [x₀]; module, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
      calc δ * ‖h‖ ≤ (ε / (2 * ‖h‖)) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hh_pos.le
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  have hx₀_frontier : x₀ ∈ frontier Q := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, subset_closure htPlus.2⟩
    obtain ⟨t, ht, hdt⟩ := hnear ε hε
    exact ⟨x + t • h, hseg_lt t ht, by simpa [dist_eq_norm, norm_sub_rev] using hdt⟩
  let r := localNorm f x h; have hr0 := localNorm_nonneg f x h
  let M := f x + |fderiv ℝ f x h| + nesterovOmegaStar r + 1
  obtain ⟨δ, hδ, hδ_bound⟩ :=
    (isClosedSelfConcordantOn_iff_forall_mem_frontier.mp hf).2 x₀ hx₀_frontier M
  obtain ⟨t, ht_mem, ht_dist⟩ := hnear δ hδ
  have ht1 : t ≤ 1 := ht_mem.2.le.trans htPlus.1.2
  have htr : t * r < 1 := (mul_le_of_le_one_left hr0 ht1).trans_lt hh
  have hle_seg := le_add_nesterovOmegaStar_on_segment hf.isSelfConcordantOn hx ht_mem.1
    (hseg_lt t ht_mem) htr
  have h1 : t * fderiv ℝ f x h ≤ |fderiv ℝ f x h| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) ht_mem.1).trans
      (by simpa using mul_le_mul_of_nonneg_right ht1 (abs_nonneg _))
  have h2 : nesterovOmegaStar (t * r) ≤ nesterovOmegaStar r :=
    strictMonoOn_nesterovOmegaStar.monotoneOn ⟨mul_nonneg ht_mem.1 hr0, htr⟩ ⟨hr0, hh⟩
      (mul_le_of_le_one_left hr0 ht1)
  linarith [hδ_bound (x + t • h) (hseg_lt t ht_mem) ht_dist]

/-- Dikin ellipsoid inclusion theorem: `dikinBall f x 1 ⊆ Q`. -/
theorem IsClosedSelfConcordantOn.dikinBall_one_subset {f : E → ℝ} {Q : Set E}
    (hf : IsClosedSelfConcordantOn f Q) {x : E} (hx : x ∈ Q) :
    dikinBall f x 1 ⊆ Q := fun _ hy ↦ by
  simpa using hf.add_mem_of_localNorm_lt_one hx (mem_dikinBall_iff.mp hy)

/-- Universal descent upper bound `f (x + h) ≤ f x + Df(x)[h] + ω_*(‖h‖_{f, x})`. -/
theorem IsClosedSelfConcordantOn.le_add_nesterovOmegaStar {f : E → ℝ} {Q : Set E}
    (hf : IsClosedSelfConcordantOn f Q) {x h : E} (hx : x ∈ Q) (hh : localNorm f x h < 1) :
    f (x + h) ≤ f x + fderiv ℝ f x h + nesterovOmegaStar (localNorm f x h) := by
  simpa using le_add_nesterovOmegaStar_on_segment hf.isSelfConcordantOn hx zero_le_one
    (by simpa using hf.add_mem_of_localNorm_lt_one hx hh) (by simpa using hh)

private lemma fderiv_comp_affine_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g₁ : F → G} {g₂ : E → G} {Q : Set E} (hQ : IsOpen Q) (L : F →L[ℝ] E) (b : E)
    {z : F} (hz : L z + b ∈ Q) (hg₂ : DifferentiableAt ℝ g₂ (L z + b))
    (heq : ∀ w, L w + b ∈ Q → g₁ w = g₂ (L w + b)) (v : F) :
    fderiv ℝ g₁ z v = fderiv ℝ g₂ (L z + b) (L v) := by
  have hpre : (fun w : F ↦ L w + b) ⁻¹' Q ∈ 𝓝 z :=
    (L.continuous.add continuous_const).continuousAt.preimage_mem_nhds (hQ.mem_nhds hz)
  have heq_nhds : g₁ =ᶠ[𝓝 z] fun w : F ↦ g₂ (L w + b) := by
    filter_upwards [hpre] with w hw; exact heq w hw
  have hA : HasFDerivAt (fun w : F ↦ L w + b) L z := by simpa using L.hasFDerivAt.add_const b
  have hcomp : HasFDerivAt (fun w : F ↦ g₂ (L w + b)) ((fderiv ℝ g₂ (L z + b)).comp L) z :=
    hg₂.hasFDerivAt.comp z hA
  rw [heq_nhds.fderiv_eq, hcomp.fderiv]; rfl

/-- Hessian form transforms naturally under continuous affine pullbacks `z ↦ L z + b`. -/
theorem hessianForm_comp_affine {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q) (hc2 : ContDiffOn ℝ 2 f Q)
    (L : F →L[ℝ] E) (b : E) {z : F} (hz : L z + b ∈ Q) (u v : F) :
    hessianForm (fun w : F ↦ f (L w + b)) z u v = hessianForm f (L z + b) (L u) (L v) := by
  have hf' := ((hc2.contDiffAt (hQ.mem_nhds hz)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  have hg₂ := (ContinuousLinearMap.apply ℝ ℝ (L u)).differentiableAt.comp (L z + b) hf'
  exact fderiv_comp_affine_apply hQ L b hz hg₂ (fun w hw ↦ by
    have hd := (hc2.contDiffAt (hQ.mem_nhds hw)).differentiableAt two_ne_zero
    have hA : HasFDerivAt (fun w' : F ↦ L w' + b) L w := by
      simpa using L.hasFDerivAt.add_const b
    have hcomp : HasFDerivAt (fun w' : F ↦ f (L w' + b)) ((fderiv ℝ f (L w + b)).comp L) w :=
      hd.hasFDerivAt.comp w hA
    rw [hcomp.fderiv]; rfl) v

/-- Local Hessian seminorm transforms naturally under continuous affine pullbacks `z ↦ L z + b`. -/
theorem localNorm_comp_affine {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q) (hc2 : ContDiffOn ℝ 2 f Q)
    (L : F →L[ℝ] E) (b : E) {z : F} (hz : L z + b ∈ Q) (u : F) :
    localNorm (fun w : F ↦ f (L w + b)) z u = localNorm f (L z + b) (L u) := by
  rw [localNorm_def, hessianForm_comp_affine hQ hc2 L b hz u u, ← localNorm_def]

private lemma thirdDerivForm_comp_affine {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    (hc3 : ContDiffOn ℝ 3 f Q) (L : F →L[ℝ] E) (b : E) {z : F} (hz : L z + b ∈ Q) (u : F) :
    thirdDerivForm (fun w : F ↦ f (L w + b)) z u u u =
      thirdDerivForm f (L z + b) (L u) (L u) (L u) :=
  fderiv_comp_affine_apply hQ L b hz
    (((contDiffOn_hessianForm_eval hQ hc3 (L u) (L u)).contDiffAt
      (hQ.mem_nhds hz)).differentiableAt one_ne_zero)
    (fun _ hw ↦ hessianForm_comp_affine hQ (hc3.of_le (by norm_num)) L b hw u u) u

/-- Self-concordance is preserved under continuous affine pullback `z ↦ L z + b`. -/
theorem IsSelfConcordantOn.comp_affine {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q)
    (L : F →L[ℝ] E) (b : E) :
    IsSelfConcordantOn (fun z : F ↦ f (L z + b)) ((fun z : F ↦ L z + b) ⁻¹' Q) := by
  let A_aff : F →ᵃ[ℝ] E := L.toLinearMap.toAffineMap + AffineMap.const ℝ F b
  have hA_eq : (fun z : F ↦ L z + b) = A_aff := by ext z; simp [A_aff]
  have hA_cont : Continuous (fun z : F ↦ L z + b) := L.continuous.add continuous_const
  have hconv_on : ConvexOn ℝ ((fun z : F ↦ L z + b) ⁻¹' Q) (fun z : F ↦ f (L z + b)) := by
    simpa only [← hA_eq, Function.comp_def] using hf.convexOn.comp_affineMap A_aff
  refine ⟨hf.isOpen.preimage hA_cont, by rw [hA_eq]; exact hf.convex.affine_preimage A_aff,
    hconv_on, hf.contDiffOn.comp (L.contDiff.add contDiff_const).contDiffOn (fun _ hz ↦ hz),
    fun z hz u ↦ ?_⟩
  rw [thirdDerivForm_comp_affine hf.isOpen hf.contDiffOn L b hz u,
    hessianForm_comp_affine hf.isOpen hf.contDiffOn_two L b hz u u]
  exact hf.abs_thirdDerivForm_le hz (L u)

/-- Closed self-concordance is preserved under continuous affine pullback `z ↦ L z + b`. -/
theorem IsClosedSelfConcordantOn.comp_affine {f : E → ℝ} {Q : Set E}
    (hf : IsClosedSelfConcordantOn f Q) (L : F →L[ℝ] E) (b : E) :
    IsClosedSelfConcordantOn (fun z : F ↦ f (L z + b)) ((fun z : F ↦ L z + b) ⁻¹' Q) := by
  refine ⟨hf.isSelfConcordantOn.comp_affine L b, fun z₀ hz₀ ↦ ?_⟩
  let A : F → E := fun z ↦ L z + b; have hA_cont : Continuous A := L.continuous.add continuous_const
  have hAz₀ : A z₀ ∈ frontier Q := by
    have hnot_mem : A z₀ ∉ Q := fun hmem ↦ by
      have hopen : IsOpen (A ⁻¹' Q) := hf.isSelfConcordantOn.isOpen.preimage hA_cont
      exact hz₀.2 (hopen.interior_eq.symm ▸ hmem)
    exact ⟨(image_closure_subset_closure_image hA_cont).trans
      (closure_mono (image_preimage_subset A Q)) ⟨z₀, frontier_subset_closure hz₀, rfl⟩,
      fun hint ↦ hnot_mem (hf.isSelfConcordantOn.isOpen.interior_eq.subset hint)⟩
  exact (hf.tendsto_frontier hAz₀).comp
    (hA_cont.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun _ hz ↦ hz)

theorem IsSelfConcordantOn.comp_continuousLinearMap {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) (L : F →L[ℝ] E) : IsSelfConcordantOn (f ∘ L) (L ⁻¹' Q) := by
  simpa [Function.comp_def] using hf.comp_affine L 0

theorem IsClosedSelfConcordantOn.comp_continuousLinearMap {f : E → ℝ} {Q : Set E}
    (hf : IsClosedSelfConcordantOn f Q) (L : F →L[ℝ] E) :
    IsClosedSelfConcordantOn (f ∘ L) (L ⁻¹' Q) := by
  simpa [Function.comp_def] using hf.comp_affine L 0

private lemma fderiv_sum_eq_apply {ι : Type*} [Fintype ι] {Q : Set E} (hQ : IsOpen Q)
    {g : E → ℝ} {gi : ι → E → ℝ} {x : E} (hx : x ∈ Q)
    (heq : ∀ y ∈ Q, g y = ∑ i : ι, gi i y) (hdiff : ∀ i, DifferentiableAt ℝ (gi i) x) (h : E) :
    fderiv ℝ g x h = ∑ i : ι, fderiv ℝ (gi i) x h := by
  have heq_nhds : g =ᶠ[𝓝 x] fun y ↦ ∑ i : ι, gi i y := by
    filter_upwards [hQ.mem_nhds hx] with y hy; exact heq y hy
  have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ (hdiff i).hasFDerivAt
  have hfun : (∑ i : ι, gi i) = fun y ↦ ∑ i : ι, gi i y := by ext y; simp
  rw [hfun] at hs; rw [heq_nhds.fderiv_eq, hs.fderiv]; simp

private lemma hessianForm_sum {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    (hc2 : ∀ i : ι, ContDiffOn ℝ 2 (f i) Q) {x : E} (hx : x ∈ Q) (h₁ h₂ : E) :
    hessianForm (fun y ↦ ∑ i : ι, f i y) x h₁ h₂ = ∑ i : ι, hessianForm (f i) x h₁ h₂ :=
  fderiv_sum_eq_apply hQ hx (fun y hy ↦ by
    have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
      (((hc2 i).contDiffAt (hQ.mem_nhds hy)).differentiableAt two_ne_zero).hasFDerivAt
    have hfun : (∑ i : ι, f i) = fun z ↦ ∑ i : ι, f i z := by ext z; simp
    rw [hfun] at hs; rw [hs.fderiv]; simp)
    (fun i ↦ by
      have hf' := (((hc2 i).contDiffAt (hQ.mem_nhds hx)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
      exact (ContinuousLinearMap.apply ℝ ℝ h₁).differentiableAt.comp x hf') h₂

private lemma thirdDerivForm_sum {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {Q : Set E}
    (hQ : IsOpen Q) (hc3 : ∀ i : ι, ContDiffOn ℝ 3 (f i) Q) {x : E} (hx : x ∈ Q)
    (h₁ h₂ h₃ : E) :
    thirdDerivForm (fun y ↦ ∑ i : ι, f i y) x h₁ h₂ h₃ =
      ∑ i : ι, thirdDerivForm (f i) x h₁ h₂ h₃ :=
  fderiv_sum_eq_apply hQ hx
    (fun y hy ↦ hessianForm_sum hQ (fun i ↦ (hc3 i).of_le (by norm_num)) hy h₁ h₂)
    (fun i ↦ ((contDiffOn_hessianForm_eval hQ (hc3 i) h₁ h₂).contDiffAt
      (hQ.mem_nhds hx)).differentiableAt one_ne_zero) h₃

/-- Self-concordance is preserved under finite sums `∑ i : ι, f i x` on `⋂ i : ι, Q i`. -/
theorem IsSelfConcordantOn.sum {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {Q : ι → Set E}
    (hf : ∀ i : ι, IsSelfConcordantOn (f i) (Q i)) :
    IsSelfConcordantOn (fun x ↦ ∑ i : ι, f i x) (⋂ i : ι, Q i) := by
  let Qint : Set E := ⋂ i : ι, Q i
  have hQ_open : IsOpen Qint := isOpen_iInter_of_finite fun i ↦ (hf i).isOpen
  have hQ_conv : Convex ℝ Qint := convex_iInter fun i ↦ (hf i).convex
  have hQ_sub : ∀ i : ι, Qint ⊆ Q i := fun i ↦ iInter_subset Q i
  have hconv_on : ConvexOn ℝ Qint (fun x ↦ ∑ i : ι, f i x) :=
    ⟨hQ_conv, fun x hx y hy a b ha hb hab ↦ by
      calc ∑ i : ι, f i (a • x + b • y)
          ≤ ∑ i : ι, (a • f i x + b • f i y) :=
            Finset.sum_le_sum fun i _ ↦
              ((hf i).convexOn.subset (hQ_sub i) hQ_conv).2 hx hy ha hb hab
        _ = a • ∑ i : ι, f i x + b • ∑ i : ι, f i y := by
            simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]⟩
  refine ⟨hQ_open, hQ_conv, hconv_on, ContDiffOn.sum fun i _ ↦ (hf i).contDiffOn.mono (hQ_sub i),
    fun x hx h ↦ ?_⟩
  have hx_i : ∀ i : ι, x ∈ Q i := fun i ↦ hQ_sub i hx
  rw [thirdDerivForm_sum hQ_open (fun i ↦ (hf i).contDiffOn.mono (hQ_sub i)) hx h h h,
    hessianForm_sum hQ_open (fun i ↦ (hf i).contDiffOn_two.mono (hQ_sub i)) hx h h]
  let a : ι → ℝ := fun i ↦ localNorm (f i) x h; let S : ℝ := ∑ i : ι, a i ^ 2
  have hS_sum : ∑ i : ι, hessianForm (f i) x h h = S :=
    Finset.sum_congr rfl fun i _ ↦ (localNorm_sq ((hf i).hessianForm_self_nonneg (hx_i i) h)).symm
  have hrpow_S : (∑ i : ι, hessianForm (f i) x h h) ^ ((3 : ℝ) / 2) = S * Real.sqrt S := by
    rw [hS_sum, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have ha_le : ∀ i : ι, a i ≤ Real.sqrt S := fun i ↦ by
    rw [show a i = Real.sqrt (a i ^ 2) from (Real.sqrt_sq (localNorm_nonneg (f i) x h)).symm]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i))
  have hcube : ∑ i : ι, a i ^ 3 ≤ S * Real.sqrt S :=
    calc ∑ i : ι, a i ^ 3 = ∑ i : ι, a i ^ 2 * a i := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : ι, a i ^ 2 * Real.sqrt S :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ha_le i) (sq_nonneg (a i))
      _ = S * Real.sqrt S := (Finset.sum_mul _ _ _).symm
  calc |∑ i : ι, thirdDerivForm (f i) x h h h|
      ≤ ∑ i : ι, |thirdDerivForm (f i) x h h h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, 2 * a i ^ 3 :=
        Finset.sum_le_sum fun i _ ↦ (hf i).abs_thirdDerivForm_le_two_mul_localNorm_cube (hx_i i) h
    _ = 2 * ∑ i : ι, a i ^ 3 := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (S * Real.sqrt S) := by gcongr
    _ = 2 * (∑ i : ι, hessianForm (f i) x h h) ^ ((3 : ℝ) / 2) := by rw [hrpow_S]

/-- Closed self-concordance is preserved under finite sums `∑ i : ι, f i x` on `⋂ i : ι, Q i`. -/
theorem IsClosedSelfConcordantOn.sum {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {Q : ι → Set E}
    (hf : ∀ i : ι, IsClosedSelfConcordantOn (f i) (Q i)) :
    IsClosedSelfConcordantOn (fun x ↦ ∑ i : ι, f i x) (⋂ i : ι, Q i) := by
  refine ⟨IsSelfConcordantOn.sum fun i ↦ (hf i).isSelfConcordantOn, fun x₀ hx₀ ↦ ?_⟩
  let Qint : Set E := ⋂ i : ι, Q i; have hQ_sub : ∀ i : ι, Qint ⊆ Q i := fun i ↦ iInter_subset Q i
  have hnot_all : ¬ ∀ i : ι, x₀ ∈ Q i := fun hall ↦
    hx₀.2 (by rw [(isOpen_iInter_of_finite fun i ↦ (hf i).isSelfConcordantOn.isOpen).interior_eq]
              exact mem_iInter.mpr hall)
  push Not at hnot_all; obtain ⟨i₀, hi₀⟩ := hnot_all
  have hx₀_closure : ∀ i : ι, x₀ ∈ closure (Q i) := fun i ↦ closure_mono (hQ_sub i) hx₀.1
  have hi₀_frontier : x₀ ∈ frontier (Q i₀) :=
    ⟨hx₀_closure i₀, by simpa [(hf i₀).isSelfConcordantOn.isOpen.interior_eq] using hi₀⟩
  classical
  have hbdd : ∀ i : ι, ∃ C : ℝ, ∀ᶠ y in 𝓝[Qint] x₀, C ≤ f i y := fun i ↦ by
    by_cases hmem : x₀ ∈ Q i
    · have hev := ((hf i).isSelfConcordantOn.contDiffAt hmem).continuousAt.eventually
        (Ioi_mem_nhds (by linarith : f i x₀ - 1 < f i x₀))
      exact ⟨f i x₀ - 1, (hev.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le⟩
    · have hfr : x₀ ∈ frontier (Q i) :=
        ⟨hx₀_closure i, by simpa [(hf i).isSelfConcordantOn.isOpen.interior_eq] using hmem⟩
      exact ⟨0, tendsto_atTop.mp (((hf i).tendsto_frontier hfr).mono_left
        (nhdsWithin_mono x₀ (hQ_sub i))) 0⟩
  choose C hC using hbdd
  have htend_i₀ : Tendsto (f i₀) (𝓝[Qint] x₀) atTop :=
    ((hf i₀).tendsto_frontier hi₀_frontier).mono_left (nhdsWithin_mono x₀ (hQ_sub i₀))
  rw [tendsto_atTop]; intro M; let S_other := ∑ i ∈ Finset.univ.erase i₀, C i
  have hev_all : ∀ᶠ y in 𝓝[Qint] x₀, ∀ i ∈ Finset.univ.erase i₀, C i ≤ f i y :=
    Filter.eventually_all.mpr fun i ↦ (hC i).mono fun _ hy _ ↦ hy
  filter_upwards [tendsto_atTop.mp htend_i₀ (M - S_other), hev_all] with y hy₀ hy_rest
  have hsum_rest := Finset.sum_le_sum fun i hi ↦ hy_rest i hi
  have hsplit := (Finset.add_sum_erase Finset.univ (fun i ↦ f i y) (Finset.mem_univ i₀)).symm
  linarith

private lemma fderiv_const_mul_eq_apply {Q : Set E} (hQ : IsOpen Q) {c : ℝ} {g₁ g₂ : E → ℝ}
    {x : E} (hx : x ∈ Q) (heq : ∀ y ∈ Q, g₁ y = c • g₂ y) (h : E) :
    fderiv ℝ g₁ x h = c * fderiv ℝ g₂ x h := by
  have heq_nhds : g₁ =ᶠ[𝓝 x] fun y ↦ c • g₂ y := by
    filter_upwards [hQ.mem_nhds hx] with y hy; exact heq y hy
  rw [heq_nhds.fderiv_eq, fderiv_const_smul_real]; rfl

private lemma hessianForm_const_mul {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    {c : ℝ} {x : E} (hx : x ∈ Q) (h₁ h₂ : E) :
    hessianForm (fun y ↦ c * f y) x h₁ h₂ = c * hessianForm f x h₁ h₂ :=
  fderiv_const_mul_eq_apply hQ hx (fun _ _ ↦ by
    change (fderiv ℝ (fun z ↦ c • f z) _) h₁ = c • (fderiv ℝ f _) h₁
    rw [fderiv_const_smul_real]; rfl) h₂

private lemma thirdDerivForm_const_mul {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    {c : ℝ} {x : E} (hx : x ∈ Q) (h₁ h₂ h₃ : E) :
    thirdDerivForm (fun y ↦ c * f y) x h₁ h₂ h₃ = c * thirdDerivForm f x h₁ h₂ h₃ :=
  fderiv_const_mul_eq_apply hQ hx (fun _ hy ↦ hessianForm_const_mul hQ hy h₁ h₂) h₃

/-- Self-concordance is preserved under scaling `c * f` for `1 ≤ c`. -/
theorem IsSelfConcordantOn.const_mul {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q)
    {c : ℝ} (hc : 1 ≤ c) : IsSelfConcordantOn (fun x ↦ c * f x) Q := by
  have hc0 : 0 ≤ c := by linarith
  refine ⟨hf.isOpen, hf.convex, by simpa only [smul_eq_mul] using hf.convexOn.smul hc0,
    contDiffOn_const.mul hf.contDiffOn, fun x hx h ↦ ?_⟩
  have hnn := hf.hessianForm_self_nonneg hx h
  have hrpow : (c * hessianForm f x h h) ^ ((3 : ℝ) / 2) =
      c ^ ((3 : ℝ) / 2) * (hessianForm f x h h) ^ ((3 : ℝ) / 2) := Real.mul_rpow hc0 hnn
  rw [thirdDerivForm_const_mul hf.isOpen hx h h h, hessianForm_const_mul hf.isOpen hx h h,
    abs_mul, abs_of_nonneg hc0, hrpow]
  have hsqrt : c ≤ c ^ ((3 : ℝ) / 2) := by
    calc c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
      _ ≤ c ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  have hrpow_nn : 0 ≤ hessianForm f x h h ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hnn _
  have hlin_bd :
      c * |thirdDerivForm f x h h h| ≤ c * (2 * (hessianForm f x h h) ^ ((3 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left (hf.abs_thirdDerivForm_le hx h) hc0
  have hrhs_bd :
      2 * (c * (hessianForm f x h h) ^ ((3 : ℝ) / 2)) ≤
        2 * (c ^ ((3 : ℝ) / 2) * (hessianForm f x h h) ^ ((3 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt hrpow_nn) (by norm_num)
  linarith

theorem IsSelfConcordantOn.smul {f : E → ℝ} {Q : Set E} (hf : IsSelfConcordantOn f Q)
    {c : ℝ} (hc : 1 ≤ c) : IsSelfConcordantOn (c • f) Q := hf.const_mul hc

/-- Closed self-concordance is preserved under scaling `c * f` for `1 ≤ c`. -/
theorem IsClosedSelfConcordantOn.const_mul {f : E → ℝ} {Q : Set E}
    (hf : IsClosedSelfConcordantOn f Q) {c : ℝ} (hc : 1 ≤ c) :
    IsClosedSelfConcordantOn (fun x ↦ c * f x) Q :=
  ⟨hf.isSelfConcordantOn.const_mul hc, fun _ hx₀ ↦
    (hf.tendsto_frontier hx₀).const_mul_atTop (by linarith)⟩

theorem IsClosedSelfConcordantOn.smul {f : E → ℝ} {Q : Set E}
    (hf : IsClosedSelfConcordantOn f Q) {c : ℝ} (hc : 1 ≤ c) :
    IsClosedSelfConcordantOn (c • f) Q := hf.const_mul hc

/-- First Fréchet derivative of `t ↦ -Real.log t` on `(0, ∞)`. -/
theorem fderiv_neg_log {t : ℝ} (ht : 0 < t) (h : ℝ) :
    fderiv ℝ (fun s : ℝ ↦ -Real.log s) t h = -(t⁻¹ * h) := by
  have hd : HasDerivAt (fun s : ℝ ↦ -Real.log s) (-t⁻¹) t := (Real.hasDerivAt_log ht.ne').neg
  rw [hd.hasFDerivAt.fderiv]; simp [smul_eq_mul, mul_comm]

/-- Directional Hessian form of `t ↦ -Real.log t` on `(0, ∞)`. -/
theorem hessianForm_neg_log {t : ℝ} (ht : 0 < t) (h₁ h₂ : ℝ) :
    hessianForm (fun s : ℝ ↦ -Real.log s) t h₁ h₂ = h₁ * h₂ / t ^ 2 := by
  have heq : (fun s : ℝ ↦ fderiv ℝ (fun u : ℝ ↦ -Real.log u) s h₁) =ᶠ[𝓝 t]
      fun s : ℝ ↦ -(h₁ * s⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    rw [fderiv_neg_log (mem_Ioi.mp hs) h₁]; ring
  have hd : HasDerivAt (fun s : ℝ ↦ -(h₁ * s⁻¹)) (h₁ / t ^ 2) t :=
    (((hasDerivAt_id' t).inv ht.ne').const_mul h₁).neg.congr_deriv (by field_simp)
  rw [hessianForm_def, heq.fderiv_eq, hd.hasFDerivAt.fderiv]; simp [smul_eq_mul]; ring

/-- Directional third derivative of `t ↦ -Real.log t` on `(0, ∞)`. -/
theorem thirdDerivForm_neg_log {t : ℝ} (ht : 0 < t) (h₁ h₂ h₃ : ℝ) :
    thirdDerivForm (fun s : ℝ ↦ -Real.log s) t h₁ h₂ h₃ = -2 * h₁ * h₂ * h₃ / t ^ 3 := by
  have heq : (fun s : ℝ ↦ hessianForm (fun u : ℝ ↦ -Real.log u) s h₁ h₂) =ᶠ[𝓝 t]
      fun s : ℝ ↦ h₁ * h₂ * (s ^ 2)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    rw [hessianForm_neg_log (mem_Ioi.mp hs) h₁ h₂, div_eq_mul_inv]
  have hd : HasDerivAt (fun s : ℝ ↦ h₁ * h₂ * (s ^ 2)⁻¹) (-2 * h₁ * h₂ / t ^ 3) t :=
    (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')).const_mul (h₁ * h₂)).congr_deriv
      (show h₁ * h₂ * (-(↑2 * t ^ (2 - 1)) / (t ^ 2) ^ 2) = -2 * h₁ * h₂ / t ^ 3 by
        field_simp; ring)
  rw [thirdDerivForm_def, heq.fderiv_eq, hd.hasFDerivAt.fderiv]; simp [smul_eq_mul]; ring

/-- The scalar logarithmic barrier `t ↦ -Real.log t` is closed self-concordant on `(0, ∞)`. -/
theorem isClosedSelfConcordantOn_neg_log :
    IsClosedSelfConcordantOn (fun t : ℝ ↦ -Real.log t) (Ioi (0 : ℝ)) := by
  have hcd : ContDiffOn ℝ 3 (fun t : ℝ ↦ -Real.log t) (Ioi (0 : ℝ)) :=
    (Real.contDiffOn_log.mono fun t ht ↦ ne_of_gt (mem_Ioi.mp ht)).neg
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) := by
    refine convexOn_of_deriv2_nonneg' (convex_Ioi 0) (hcd.differentiableOn (by norm_num))
      (DifferentiableOn.congr (fun t ht ↦ ((hasDerivAt_id' t).inv
        (mem_Ioi.mp ht).ne').neg.differentiableAt.differentiableWithinAt) fun t ht ↦
        ((Real.hasDerivAt_log (mem_Ioi.mp ht).ne').neg).deriv) fun t ht ↦ ?_
    have hpos : 0 < t := mem_Ioi.mp ht
    have heq : deriv (fun s : ℝ ↦ -Real.log s) =ᶠ[𝓝 t] fun s : ℝ ↦ -s⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
      exact ((Real.hasDerivAt_log (mem_Ioi.mp hs).ne').neg).deriv
    have hd : HasDerivAt (fun s : ℝ ↦ -s⁻¹) (t ^ (-2 : ℤ)) t :=
      ((hasDerivAt_id' t).inv hpos.ne').neg.congr_deriv (by rw [zpow_neg, zpow_two]; ring)
    change 0 ≤ deriv (deriv (fun s : ℝ ↦ -Real.log s)) t
    rw [heq.deriv_eq, hd.deriv]; positivity
  have hsc : IsSelfConcordantOn (fun t : ℝ ↦ -Real.log t) (Ioi (0 : ℝ)) := by
    refine ⟨isOpen_Ioi, convex_Ioi 0, hconv, hcd, fun t ht h ↦ ?_⟩
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [thirdDerivForm_neg_log ht_pos h h h, hessianForm_neg_log ht_pos h h]
    have hrpow : (h * h / t ^ 2) ^ ((3 : ℝ) / 2) = |h| ^ 3 / t ^ 3 := by
      rw [show h * h / t ^ 2 = (|h| / t) ^ 2 by rw [div_pow, sq_abs]; ring,
        ← Real.rpow_natCast (|h| / t) 2, ← Real.rpow_mul (by positivity)]
      norm_num [div_pow]
    rw [hrpow, abs_div, abs_of_pos (pow_pos ht_pos 3),
      show |-2 * h * h * h| = 2 * |h| ^ 3 by simp only [abs_mul]; norm_num; ring,
      div_eq_mul_inv, div_eq_mul_inv]
    ring_nf; rfl
  refine ⟨hsc, fun t₀ ht₀ ↦ ?_⟩
  rw [frontier_Ioi, mem_singleton_iff] at ht₀; subst ht₀
  exact Filter.tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero

theorem isSelfConcordantOn_neg_log :
    IsSelfConcordantOn (fun t : ℝ ↦ -Real.log t) (Ioi (0 : ℝ)) :=
  isClosedSelfConcordantOn_neg_log.isSelfConcordantOn

end SelfConcordantTheorems

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Non-vacuity witness on `[Nontrivial E]`: `∃ f Q, Q.Nonempty ∧ IsClosedSelfConcordantOn f Q`. -/
theorem exists_isClosedSelfConcordantOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ (f : E → ℝ) (Q : Set E), Q.Nonempty ∧ IsClosedSelfConcordantOn f Q := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨φ, _, hφv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  refine ⟨fun x : E ↦ -Real.log (φ x), φ ⁻¹' Ioi 0,
    ⟨v, by change 0 < φ v; rw [hφv]; exact norm_pos_iff.mpr hv⟩, ?_⟩
  simpa [Function.comp_def] using isClosedSelfConcordantOn_neg_log.comp_continuousLinearMap φ

/-- Separation witness on `[Nontrivial E]`: self-concordant without boundary divergence. -/
theorem exists_isSelfConcordantOn_not_isClosedSelfConcordantOn (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ) (Q : Set E), Q.Nonempty ∧
      IsSelfConcordantOn f Q ∧ ¬ IsClosedSelfConcordantOn f Q := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨φ, _, hφv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  let Q : Set E := φ ⁻¹' Ioi 0
  have hQ_conv : Convex ℝ Q := (convex_Ioi (0 : ℝ)).linear_preimage φ.toLinearMap
  have hsc : IsSelfConcordantOn (fun _ : E ↦ (0 : ℝ)) Q :=
    ⟨isOpen_Ioi.preimage φ.continuous, hQ_conv, convexOn_const 0 hQ_conv, contDiffOn_const,
      fun _ _ _ ↦ by simp [thirdDerivForm_def, hessianForm_def]⟩
  have h0_frontier : (0 : E) ∈ frontier Q := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, subset_closure (by simp [Q])⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t := ε / (2 * ‖v‖)
    refine ⟨t • v, by change 0 < φ (t • v); rw [map_smul, smul_eq_mul, hφv]; positivity, ?_⟩
    rw [dist_eq_norm, norm_sub_rev, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hε (by positivity))]
    calc t * ‖v‖ = ε / 2 := by dsimp [t]; field_simp
      _ < ε := half_lt_self hε
  refine ⟨fun _ ↦ 0, Q, ⟨v, by change 0 < φ v; rw [hφv]; exact norm_pos_iff.mpr hv⟩, hsc,
    fun hclosed ↦ ?_⟩
  have hev : ∀ᶠ _y in 𝓝[Q] (0 : E), (1 : ℝ) ≤ (0 : ℝ) :=
    tendsto_atTop.mp (hclosed.tendsto_frontier h0_frontier) 1
  have hne : (𝓝[Q] (0 : E)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure h0_frontier)
  obtain ⟨_, h1, _⟩ := (hev.and self_mem_nhdsWithin).exists
  linarith

/-- Negative witness on `[Nontrivial E]`: `∃ f Q, Q.Nonempty ∧ ¬ IsSelfConcordantOn f Q`. -/
theorem exists_not_isSelfConcordantOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ (f : E → ℝ) (Q : Set E), Q.Nonempty ∧ ¬ IsSelfConcordantOn f Q := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨φ, _, hφv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  refine ⟨fun x : E ↦ -(φ x) ^ 2, univ, ⟨0, mem_univ 0⟩, fun hsc ↦ ?_⟩
  have hmid := hsc.convexOn.2 (mem_univ (0 : E)) (mem_univ ((2 : ℝ) • v)) (by norm_num)
    (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hφ_pos : 0 < φ v := by rw [hφv]; exact norm_pos_iff.mpr hv
  simp only [smul_zero, zero_add, smul_smul, map_smul, map_zero, smul_eq_mul, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, mul_zero] at hmid
  nlinarith [sq_pos_of_pos hφ_pos]

end Witnesses

end Optimization.InteriorPoint
