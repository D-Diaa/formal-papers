module

public import PaperLib.Analysis.Sobolev.IntervalRegularity.Gluing

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Active Contact and Derivative-Jump Witnesses on `(0, 1)`

This module provides two concrete witnesses on the unit interval `(0, 1)` on canonical
`TauCeti.W1p`, `TauCeti.W1p0`, and `TauCeti.Wkp` carriers illustrating optimal one-dimensional
`W^{2,∞}` obstacle regularity with an active contact set and the derivative-jump obstruction to
`W^{2,2}` gluing:

1. **Active unilateral obstacle contact witness**: the glued quadratic function
   `y(x) = -(max (1 / 2 - x) 0)^2` belongs to `W^{2,∞}(0, 1)` (and hence to `H¹(0, 1)`),
   satisfies `y ≤ 0` on `[0, 1]` with contact set `[1 / 2, 1]` and non-contact set `(0, 1 / 2)`,
   satisfies the unilateral variational inequality
   `∫_{(0, 1)} (y' ξ' - 2 ξ) ≥ 0` for all `ξ ∈ H¹_0(0, 1)` with `ξ̃ ≤ 0` on `[1 / 2, 1)`, and has
   weak second derivative `y'' = -2` a.e. on `(0, 1 / 2)` and `y'' = 0` a.e. on `(1 / 2, 1)`.
2. **Derivative-jump gluing obstruction witness**: the symmetric tent function
   `w(x) = 1 / 2 - |x - 1 / 2|` glues from smooth affine pieces on `(0, 1 / 2)` and `(1 / 2, 1)`
   to a nonzero element of `W^{1,2}_0(0, 1)` with weak derivative
   `1_{(0, 1 / 2)} - 1_{(1 / 2, 1)}`, yet admits no `W^{2,2}(0, 1)` representative because its
   one-sided derivatives at `1 / 2` satisfy `1 ≠ -1`.

## Main declarations

* `PaperLib.Analysis.Sobolev.IntervalRegularity.exists_unilateral_obstacle_contact_witness_Ioo`:
  active-contact `W^{2,∞}(0, 1)` witness `y(x) = -(max (1 / 2 - x) 0)^2`.
* `PaperLib.Analysis.Sobolev.IntervalRegularity.exists_symmetric_tent_not_W22_Ioo`:
  derivative-jump gluing witness `w(x) = 1 / 2 - |x - 1 / 2|` in `W^{1,2}_0(0, 1) \ W^{2,2}(0, 1)`.

## References

* David Kinderlehrer and Guido Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, SIAM (2000), DOI `10.1137/1.9780898719451`.
* Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer
  (2010), DOI `10.1007/978-0-387-70914-7`.
-/

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology

local instance instIsFiniteMeasureIooExamples (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

namespace PaperLib.Analysis.Sobolev.IntervalRegularity

/-- **Witness (i): active unilateral obstacle contact in `W^{2,∞}(0, 1)`.**
The glued quadratic function `y(x) = -(max (1 / 2 - x) 0)^2` belongs to `W^{2,∞}(0, 1)` (and
hence to `H¹(0, 1)` via `W1p.exponentInclusionL`), satisfies `y(x) ≤ 0` everywhere on `[0, 1]`
with contact set `{t ∈ [0, 1] : y(t) = 0} = [1 / 2, 1]` and non-contact set
`{t ∈ (0, 1) : y(t) < 0} = (0, 1 / 2)`, satisfies the unilateral variational inequality with
`k = 1`, `z ≡ -2`, and `M = 2`, and has `y'' = -2` a.e. on `(0, 1 / 2)` and `y'' = 0` a.e. on
`(1 / 2, 1)`. -/
public theorem exists_unilateral_obstacle_contact_witness_Ioo :
    ∃ (v : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤ 2)
      (y : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2),
      Wkp.value 2 v =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] W1p.value y ∧
      (∀ t : Icc (0 : ℝ) 1,
        W1p.intervalRepresentativeL (by norm_num : (0 : ℝ) < 1) y t =
          -(max (1 / 2 - t.1) 0) ^ 2) ∧
      (∀ t : Icc (0 : ℝ) 1,
        W1p.intervalRepresentativeL (by norm_num : (0 : ℝ) < 1) y t ≤ 0) ∧
      ({x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧
        W1p.intervalRepresentativeL (by norm_num : (0 : ℝ) < 1) y
          (projIcc 0 1 (by norm_num) x) = 0} = Icc (1 / 2 : ℝ) 1) ∧
      ({x ∈ Ioo (0 : ℝ) 1 |
        W1p.intervalRepresentativeL (by norm_num : (0 : ℝ) < 1) y
          (projIcc 0 1 (by norm_num) x) < 0} = Ioo (0 : ℝ) (1 / 2)) ∧
      (∀ ξ ∈ w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        (∀ t : Icc (0 : ℝ) 1, t.1 ∈ Ioo (0 : ℝ) 1 →
          W1p.intervalRepresentativeL (by norm_num : (0 : ℝ) < 1) y t = 0 →
          W1p.intervalRepresentativeL (by norm_num : (0 : ℝ) < 1) ξ t ≤ 0) →
        0 ≤ ∫ x in Ioo (0 : ℝ) 1,
          (1 * W1p.gradient y x * W1p.gradient ξ x + (-2 : ℝ) * W1p.value ξ x)) ∧
      ((fun x ↦ Wkp.iteratedGradient 1 v x 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))]
        fun _ ↦ (-2 : ℝ)) ∧
      ((fun x ↦ Wkp.iteratedGradient 1 v x 1) =ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)]
        fun _ ↦ (0 : ℝ)) := by
  have h0h : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h01 : (0 : ℝ) < 1 := by norm_num
  let f₁ : ℝ → ℝ := fun x ↦ -(1 / 2 - x) ^ 2
  have hf₁_cd : ContDiffOn ℝ 2 f₁ (Ioo 0 (1 / 2)) :=
    (((contDiff_const.sub contDiff_id).pow 2).neg).contDiffOn
  have hf₁_d1 : deriv f₁ = fun x ↦ 1 - 2 * x := by
    ext x
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 - t) (-1) x := (hasDerivAt_id x).const_sub (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 - t) ^ 2) (2 * (1 / 2 - x) ^ 1 * (-1)) x :=
      h1.pow 2
    have h3 : HasDerivAt f₁ (-(2 * (1 / 2 - x) ^ 1 * (-1))) x := h2.neg
    rw [h3.deriv]; ring
  have hf₁_d2 : iteratedDeriv 2 f₁ = fun _ ↦ -2 := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hf₁_d1]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    exact h1.deriv
  have hf₁_m0 : MemLp f₁ ⊤ (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
    ((((continuous_const.sub continuous_id).pow 2).neg).continuousOn :
      ContinuousOn f₁ (Icc 0 (1 / 2))).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self ⊤
  have hf₁_m1 : MemLp (deriv f₁) ⊤ (volume.restrict (Ioo (0 : ℝ) (1 / 2))) := by
    rw [hf₁_d1]
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn :
      ContinuousOn (fun x : ℝ ↦ 1 - 2 * x) (Icc 0 (1 / 2))).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self ⊤
  have hf₁_m2 : MemLp (iteratedDeriv 2 f₁) ⊤ (volume.restrict (Ioo (0 : ℝ) (1 / 2))) := by
    rw [hf₁_d2]
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-2 : ℝ))
      (Icc 0 (1 / 2))).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self ⊤
  obtain ⟨u₁, hu₁_val, hu₁_grad, hu₁_d2⟩ :=
    Wkp.exists_two_of_contDiffOn hf₁_cd hf₁_m0 hf₁_m1 hf₁_m2
  rw [hf₁_d1] at hu₁_grad; rw [hf₁_d2] at hu₁_d2
  let u₂ : Wkp volume ⟨Ioo (1 / 2 : ℝ) 1, isOpen_Ioo⟩ ⊤ 2 := 0
  have hu₁_rep : ∀ t : Icc (0 : ℝ) (1 / 2),
      W1p.intervalRepresentativeL h0h (Wkp.lowerOrder 1 u₁) t = -(1 / 2 - t.1) ^ 2 := by
    let w : C(Icc (0 : ℝ) (1 / 2), ℝ) :=
      ⟨fun s ↦ f₁ s.1,
        ((((continuous_const.sub continuous_id).pow 2).neg)).comp continuous_subtype_val⟩
    have hw : W1p.intervalRepresentativeL h0h (Wkp.lowerOrder 1 u₁) = w := by
      refine (W1p.intervalRepresentativeL_eq_iff h0h _ w).2 ?_
      rw [Wkp.value_lowerOrder_one]
      filter_upwards [hu₁_val, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      change Wkp.value 2 u₁ x = f₁ (projIcc 0 (1 / 2) h0h.le x)
      rw [hx, congrArg Subtype.val (projIcc_of_mem h0h.le (Ioo_subset_Icc_self hxI))]
    intro t; exact DFunLike.congr_fun hw t
  have hu₁_drep : ∀ t : Icc (0 : ℝ) (1 / 2),
      Wkp.derivIntervalRepresentativeL h0h u₁ t = 1 - 2 * t.1 := by
    let w : C(Icc (0 : ℝ) (1 / 2), ℝ) :=
      ⟨fun s ↦ 1 - 2 * s.1,
        (continuous_const.sub (continuous_const.mul continuous_id)).comp continuous_subtype_val⟩
    have hw : Wkp.derivIntervalRepresentativeL h0h u₁ = w := by
      rw [Wkp.derivIntervalRepresentativeL_def]
      refine (W1p.intervalRepresentativeL_eq_iff h0h _ w).2 ?_
      rw [Wkp.value_derivW1pL]
      filter_upwards [hu₁_grad, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      change W1p.gradient (Wkp.lowerOrder 1 u₁) x = 1 - 2 * (projIcc 0 (1 / 2) h0h.le x)
      rw [hx, congrArg Subtype.val (projIcc_of_mem h0h.le (Ioo_subset_Icc_self hxI))]
    intro t; exact DFunLike.congr_fun hw t
  have hu₂_rep : ∀ t : Icc (1 / 2 : ℝ) 1,
      W1p.intervalRepresentativeL hh1 (Wkp.lowerOrder 1 u₂) t = 0 := fun t ↦ by
    rw [← Wkp.firstOrder_one u₂, ← Wkp.firstOrderL_apply 1 u₂]
    change W1p.intervalRepresentativeL hh1 (Wkp.firstOrderL 1 (0 : Wkp volume _ ⊤ 2)) t = 0
    rw [map_zero, map_zero]; rfl
  have hu₂_drep : ∀ t : Icc (1 / 2 : ℝ) 1,
      Wkp.derivIntervalRepresentativeL hh1 u₂ t = 0 := fun t ↦ by
    change Wkp.derivIntervalRepresentativeL hh1 0 t = 0
    rw [map_zero]; rfl
  have hval_match : W1p.intervalRepresentativeL h0h (Wkp.lowerOrder 1 u₁)
        ⟨1 / 2, right_mem_Icc.2 h0h.le⟩ =
      W1p.intervalRepresentativeL hh1 (Wkp.lowerOrder 1 u₂)
        ⟨1 / 2, left_mem_Icc.2 hh1.le⟩ := by
    rw [hu₁_rep, hu₂_rep]; norm_num
  have hderiv_match : Wkp.derivIntervalRepresentativeL h0h u₁ ⟨1 / 2, right_mem_Icc.2 h0h.le⟩ =
      Wkp.derivIntervalRepresentativeL hh1 u₂ ⟨1 / 2, left_mem_Icc.2 hh1.le⟩ := by
    rw [hu₁_drep, hu₂_drep]; norm_num
  let v : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤ 2 :=
    Wkp.glueTwoAt h0h hh1 u₁ u₂ hval_match hderiv_match
  have hfin : volume ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ) ≠ ⊤ := by
    simp [Real.volume_Ioo]
  let y : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    W1p.exponentInclusionL hfin (le_top : (2 : ℝ≥0∞) ≤ ⊤) (Wkp.lowerOrder 1 v)
  have hvy_val : Wkp.value 2 v =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] W1p.value y := by
    rw [← Wkp.value_lowerOrder_one v]
    exact (W1p.value_exponentInclusionL_ae hfin le_top (Wkp.lowerOrder 1 v)).symm
  have hvy_grad : (W1p.gradient y : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      W1p.gradient (Wkp.lowerOrder 1 v) :=
    W1p.gradient_exponentInclusionL_ae hfin le_top (Wkp.lowerOrder 1 v)
  have hy_rep_eq : W1p.intervalRepresentativeL h01 y =
      W1p.intervalRepresentativeL h01 (Wkp.lowerOrder 1 v) := by
    refine (W1p.intervalRepresentativeL_eq_iff h01 y _).2 ?_
    exact (W1p.value_exponentInclusionL_ae hfin le_top (Wkp.lowerOrder 1 v)).trans
      (W1p.value_ae_eq_intervalRepresentativeL h01 (Wkp.lowerOrder 1 v))
  have hy_formula : ∀ t : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL h01 y t = -(max (1 / 2 - t.1) 0) ^ 2 := fun t ↦ by
    rw [hy_rep_eq]
    rcases le_or_gt t.1 (1 / 2) with hle | hgt
    · rw [Wkp.intervalRepresentativeL_glueTwoAt_of_le h0h hh1 u₁ u₂ hval_match hderiv_match hle,
        hu₁_rep, max_eq_left (by linarith)]
    · rw [Wkp.intervalRepresentativeL_glueTwoAt_of_ge h0h hh1 u₁ u₂ hval_match hderiv_match hgt.le,
        hu₂_rep, max_eq_right (by linarith)]; norm_num
  have hy_nonpos : ∀ t : Icc (0 : ℝ) 1, W1p.intervalRepresentativeL h01 y t ≤ 0 := fun t ↦ by
    rw [hy_formula t]; exact neg_nonpos.2 (sq_nonneg _)
  have hcontact : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧
      W1p.intervalRepresentativeL h01 y (projIcc 0 1 h01.le x) = 0} = Icc (1 / 2 : ℝ) 1 := by
    ext x; simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨hx, h0⟩
      rw [projIcc_of_mem h01.le hx, hy_formula] at h0
      have hmax0 : max (1 / 2 - x) 0 = 0 := by nlinarith [le_max_right (1 / 2 - x) 0]
      exact ⟨by linarith [le_max_left (1 / 2 - x) 0], hx.2⟩
    · rintro ⟨hx1, hx2⟩
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hx2⟩
      refine ⟨hx01, ?_⟩
      rw [projIcc_of_mem h01.le hx01, hy_formula, max_eq_right (by linarith)]; norm_num
  have hnoncontact : {x ∈ Ioo (0 : ℝ) 1 |
      W1p.intervalRepresentativeL h01 y (projIcc 0 1 h01.le x) < 0} = Ioo (0 : ℝ) (1 / 2) := by
    ext x; simp only [mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨hx, hlt⟩
      rw [projIcc_of_mem h01.le (Ioo_subset_Icc_self hx), hy_formula] at hlt
      have hpos : 0 < max (1 / 2 - x) 0 := by
        by_contra h; push Not at h
        have h0 : max (1 / 2 - x) 0 = 0 := le_antisymm h (le_max_right _ _)
        rw [h0] at hlt; norm_num at hlt
      exact ⟨hx.1, by rcases lt_max_iff.1 hpos with h | h <;> linarith⟩
    · rintro ⟨hx1, hx2⟩
      have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx1, by linarith⟩
      refine ⟨hx01, ?_⟩
      rw [projIcc_of_mem h01.le (Ioo_subset_Icc_self hx01), hy_formula,
        max_eq_left (by linarith)]
      nlinarith
  have hy_grad_ae : (W1p.gradient y : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (Ioo (0 : ℝ) (1 / 2)).indicator (fun x ↦ 1 - 2 * x) := by
    have hgv_ind := W1p.gradient_glueAt_ae_indicator h0h hh1 (Wkp.lowerOrder 1 u₁)
      (Wkp.lowerOrder 1 u₂) hval_match
    have hu₁g := (ae_restrict_iff' measurableSet_Ioo).1 hu₁_grad
    have hu₂g : (W1p.gradient (Wkp.lowerOrder 1 u₂) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)] fun _ ↦ 0 := by
      rw [← Wkp.firstOrder_one u₂, ← Wkp.firstOrderL_apply 1 u₂, ← W1p.gradientL_apply]
      change (W1p.gradientL (Wkp.firstOrderL 1 (0 : Wkp volume _ ⊤ 2)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)] fun _ ↦ 0
      rw [map_zero, map_zero]; exact Lp.coeFn_zero ℝ ⊤ _
    have hu₂g' := (ae_restrict_iff' measurableSet_Ioo).1 hu₂g
    filter_upwards [hvy_grad, hgv_ind, ae_restrict_of_ae hu₁g, ae_restrict_of_ae hu₂g']
      with x hgy hgl h1 h2
    rw [Wkp.lowerOrder_glueTwoAt] at hgy
    rw [hgy, hgl, Pi.add_apply]
    by_cases hxL : x ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [indicator_of_mem hxL, indicator_of_mem hxL, h1 hxL,
        indicator_of_notMem (fun h : x ∈ Ioo (1 / 2 : ℝ) 1 ↦ lt_asymm hxL.2 h.1), add_zero]
    · rw [indicator_of_notMem hxL, indicator_of_notMem hxL, zero_add]
      by_cases hxR : x ∈ Ioo (1 / 2 : ℝ) 1
      · rw [indicator_of_mem hxR, h2 hxR]
      · rw [indicator_of_notMem hxR]
  have hvi : ∀ ξ ∈ w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      (∀ t : Icc (0 : ℝ) 1, t.1 ∈ Ioo (0 : ℝ) 1 →
        W1p.intervalRepresentativeL h01 y t = 0 → W1p.intervalRepresentativeL h01 ξ t ≤ 0) →
      0 ≤ ∫ x in Ioo (0 : ℝ) 1,
        (1 * W1p.gradient y x * W1p.gradient ξ x + (-2 : ℝ) * W1p.value ξ x) := by
    intro ξ hξ hξ_sign
    have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule h01 hξ
    rw [W1p.intervalTraceL_apply] at htr
    have hξ0 : W1p.intervalRepresentativeL h01 ξ ⟨0, left_mem_Icc.2 h01.le⟩ = 0 :=
      congrArg Prod.fst htr
    have hξ1 : W1p.intervalRepresentativeL h01 ξ ⟨1, right_mem_Icc.2 h01.le⟩ = 0 :=
      congrArg Prod.snd htr
    have h1int : IntegrableOn (fun x ↦ 1 * W1p.gradient y x * W1p.gradient ξ x)
        (Ioo (0 : ℝ) 1) volume :=
      ((Lp.memLp (W1p.gradient y)).const_mul (1 : ℝ)).integrable_mul (Lp.memLp (W1p.gradient ξ))
    have h2int : IntegrableOn (fun x ↦ (-2 : ℝ) * W1p.value ξ x) (Ioo (0 : ℝ) 1) volume :=
      ((Lp.memLp (W1p.value ξ)).integrable one_le_two).const_mul (-2 : ℝ)
    rw [integral_add h1int h2int]
    have hsubL : (⟨Ioo (0 : ℝ) (1 / 2), isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ :=
      Ioo_subset_Ioo_right hh1.le
    let ξL := W1p.restrictL hsubL ξ
    have hterm1 : ∫ x in Ioo (0 : ℝ) 1, 1 * W1p.gradient y x * W1p.gradient ξ x =
        2 * ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
          W1p.intervalRepresentativeL h01 ξ (projIcc 0 1 h01.le x) := by
      have hae : (fun x ↦ 1 * W1p.gradient y x * W1p.gradient ξ x)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          (Ioo (0 : ℝ) (1 / 2)).indicator (fun x ↦ (1 - 2 * x) * W1p.gradient ξ x) := by
        filter_upwards [hy_grad_ae] with x hx
        rw [one_mul, hx]
        by_cases hxL : x ∈ Ioo (0 : ℝ) (1 / 2)
        · rw [indicator_of_mem hxL, indicator_of_mem hxL]
        · rw [indicator_of_notMem hxL, indicator_of_notMem hxL, zero_mul]
      rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hh1.le),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0h.le]
      have hrew : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (1 - 2 * x) * W1p.gradient ξ x =
          ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
            W1p.intervalRepresentativeL h0h (Wkp.derivW1pL 0 (1 / 2) ⊤ u₁)
              (projIcc 0 (1 / 2) h0h.le x) * W1p.gradient ξL x := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
            (W1p.gradient_restrictL_ae hsubL ξ),
          volume.ae_ne (1 / 2 : ℝ)] with x hx hxne hxI
        rw [uIoc_of_le h0h.le] at hxI
        have hxL : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hxI.1, lt_of_le_of_ne hxI.2 hxne⟩
        have hrep : W1p.intervalRepresentativeL h0h (Wkp.derivW1pL 0 (1 / 2) ⊤ u₁)
            (projIcc 0 (1 / 2) h0h.le x) = 1 - 2 * x := by
          rw [← Wkp.derivIntervalRepresentativeL_def, hu₁_drep,
            congrArg Subtype.val (projIcc_of_mem h0h.le (Ioo_subset_Icc_self hxL))]
        rw [hrep, hx hxL]
      rw [hrew]
      have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub h0h
        (p := ⊤) (q := 2) (Wkp.derivW1pL 0 (1 / 2) ⊤ u₁) ξL
      have hbd_r : (W1p.intervalTraceL h0h (Wkp.derivW1pL 0 (1 / 2) ⊤ u₁)).2 = 0 := by
        rw [W1p.intervalTraceL_apply, ← Wkp.derivIntervalRepresentativeL_def]
        rw [hu₁_drep ⟨1 / 2, right_mem_Icc.2 h0h.le⟩]; norm_num
      have hbd_l : (W1p.intervalTraceL h0h ξL).1 = 0 := by
        rw [W1p.intervalTraceL_apply,
          W1p.intervalRepresentativeL_restrictL le_rfl h0h hh1.le hsubL]
        exact hξ0
      rw [hibp, hbd_r, hbd_l, zero_mul, mul_zero, sub_self, zero_sub]
      have hgrad_du : (W1p.gradient (Wkp.derivW1pL 0 (1 / 2) ⊤ u₁) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] fun _ ↦ (-2 : ℝ) :=
        (Wkp.gradient_derivW1pL_ae u₁).trans hu₁_d2
      have hcongr : ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
          W1p.gradient (Wkp.derivW1pL 0 (1 / 2) ⊤ u₁) x *
            W1p.intervalRepresentativeL h0h ξL (projIcc 0 (1 / 2) h0h.le x) =
          ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
            (-2 : ℝ) * W1p.intervalRepresentativeL h01 ξ (projIcc 0 1 h01.le x) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hgrad_du,
          volume.ae_ne (1 / 2 : ℝ)] with x hx hxne hxI
        rw [uIoc_of_le h0h.le] at hxI
        have hxL : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hxI.1, lt_of_le_of_ne hxI.2 hxne⟩
        rw [hx hxL, projIcc_of_mem h0h.le (Ioo_subset_Icc_self hxL),
          W1p.intervalRepresentativeL_restrictL le_rfl h0h hh1.le hsubL,
          projIcc_of_mem h01.le (Ioo_subset_Icc_self ⟨hxL.1, hxL.2.trans hh1⟩)]
      rw [hcongr, intervalIntegral.integral_const_mul]; ring
    have hterm2 : ∫ x in Ioo (0 : ℝ) 1, (-2 : ℝ) * W1p.value ξ x =
        (-2 : ℝ) * (∫ x in (0 : ℝ)..(1 / 2 : ℝ),
            W1p.intervalRepresentativeL h01 ξ (projIcc 0 1 h01.le x)) +
        (-2 : ℝ) * (∫ x in (1 / 2 : ℝ)..(1 : ℝ),
            W1p.intervalRepresentativeL h01 ξ (projIcc 0 1 h01.le x)) := by
      have hae : (fun x ↦ (-2 : ℝ) * W1p.value ξ x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ (-2 : ℝ) * W1p.intervalRepresentativeL h01 ξ (projIcc 0 1 h01.le x) := by
        filter_upwards [W1p.value_ae_eq_intervalRepresentativeL h01 ξ] with x hx; rw [hx]
      have hcont : Continuous (fun x ↦ W1p.intervalRepresentativeL h01 ξ (projIcc 0 1 h01.le x)) :=
        (W1p.intervalRepresentativeL h01 ξ).continuous.comp continuous_projIcc
      rw [integral_congr_ae hae, MeasureTheory.integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h01.le,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
      ring
    have hright_nonpos : ∫ x in (1 / 2 : ℝ)..(1 : ℝ),
        W1p.intervalRepresentativeL h01 ξ (projIcc 0 1 h01.le x) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hh1.le fun x hx ↦ ?_
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      rw [neg_nonneg, projIcc_of_mem h01.le hx01]
      rcases eq_or_lt_of_le hx.2 with rfl | hlt1
      · rw [hξ1]
      · refine hξ_sign ⟨x, hx01⟩ ⟨by linarith [hx.1], hlt1⟩ ?_
        rw [hy_formula, max_eq_right (by linarith [hx.1])]; norm_num
    rw [hterm1, hterm2]
    linarith
  have hd2_left : (fun x ↦ Wkp.iteratedGradient 1 v x 1)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] fun _ ↦ (-2 : ℝ) := by
    filter_upwards [Wkp.iteratedGradient_glueTwoAt_ae_left h0h hh1 u₁ u₂ hval_match hderiv_match,
      hu₁_d2] with x h1 h2
    rw [h1, h2]
  have hd2_right : (fun x ↦ Wkp.iteratedGradient 1 v x 1)
      =ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
    have hu₂_d2 : (Wkp.iteratedGradient 1 u₂ : ℝ → ℝ →L[ℝ] ℝ)
        =ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)] 0 := by
      rw [← Wkp.iteratedGradientL_apply 1 u₂]
      change (Wkp.iteratedGradientL 1 (0 : Wkp volume ⟨Ioo (1 / 2 : ℝ) 1, isOpen_Ioo⟩ ⊤ 2) : _)
        =ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)] 0
      rw [map_zero]; exact Lp.coeFn_zero _ ⊤ _
    filter_upwards [Wkp.iteratedGradient_glueTwoAt_ae_right h0h hh1 u₁ u₂ hval_match hderiv_match,
      hu₂_d2] with x h1 h2
    rw [h1, h2]; rfl
  exact ⟨v, y, hvy_val, hy_formula, hy_nonpos, hcontact, hnoncontact, hvi, hd2_left, hd2_right⟩

/-- **Witness (ii): derivative-jump gluing obstruction in `W^{1,2}_0(0, 1) \ W^{2,2}(0, 1)`.**
The symmetric tent function `w(x) = 1 / 2 - |x - 1 / 2|` glues from smooth affine pieces on
`(0, 1 / 2)` and `(1 / 2, 1)` to a nonzero element of `W^{1,2}_0(0, 1)` with weak derivative
`1_{(0, 1 / 2)} - 1_{(1 / 2, 1)}`, yet admits no `W^{2,2}(0, 1)` representative because its
left and right derivatives at `1 / 2` satisfy `1 ≠ -1`. -/
public theorem exists_symmetric_tent_not_W22_Ioo :
    ∃ w : W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      w ≠ 0 ∧
      (∀ t : Icc (0 : ℝ) 1,
        W1p.intervalRepresentativeL (by norm_num : (0 : ℝ) < 1) w.1 t =
          1 / 2 - |t.1 - 1 / 2|) ∧
      ((W1p.gradient w.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) +
          (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (-1 : ℝ))) ∧
      (¬ ∃ u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
        Wkp.value 2 u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] W1p.value w.1) := by
  have h01 : (0 : ℝ) < 1 := by norm_num
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hL : (0 : ℝ) ≤ 1 / 2 - 1 / 2 := by norm_num
  have hR : (1 / 2 : ℝ) + 1 / 2 ≤ 1 := by norm_num
  let t0 := W1p0.tent (a := 0) (b := 1) (c := 1 / 2) (δ := 1 / 2) (p := 2)
    ENNReal.ofNat_ne_top hδ hL hR
  let w : W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := (1 / 2 : ℝ) • t0
  have hw_rep : ∀ t : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL h01 w.1 t = 1 / 2 - |t.1 - 1 / 2| := fun t ↦ by
    change W1p.intervalRepresentativeL h01 ((1 / 2 : ℝ) • t0.1) t = _
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul,
      W1p0.intervalRepresentativeL_tent (p := 2) ENNReal.ofNat_ne_top hδ hL hR t]
    have habs_le : |t.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have hnn : 0 ≤ 1 - |t.1 - 1 / 2| / (1 / 2) := by linarith
    rw [max_eq_left hnn]; ring
  have hw_ne : w ≠ 0 := by
    intro h0
    have hval := hw_rep ⟨1 / 2, by norm_num, by norm_num⟩
    have hzero : W1p.intervalRepresentativeL h01 w.1 ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by
      rw [h0]; change W1p.intervalRepresentativeL h01 0 _ = 0; rw [map_zero]; rfl
    rw [hzero] at hval; norm_num at hval
  have hw_grad : (W1p.gradient w.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) +
        (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (-1 : ℝ)) := by
    have hsm : W1p.gradient w.1 = (1 / 2 : ℝ) • W1p.gradient t0.1 := by
      change W1p.gradient ((1 / 2 : ℝ) • t0.1) = _
      rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
    rw [hsm]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient t0.1),
      W1p0.gradient_tent_ae (p := 2) ENNReal.ofNat_ne_top hδ hL hR] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, Pi.add_apply,
      show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, mul_add]
    congr 1
    · by_cases hx : x ∈ Ioo (0 : ℝ) (1 / 2)
      · rw [indicator_of_mem hx, indicator_of_mem hx]; norm_num
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    · by_cases hx : x ∈ Ioo (1 / 2 : ℝ) 1
      · rw [indicator_of_mem hx, indicator_of_mem hx]; norm_num
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  have hw_not_W22 : ¬ ∃ u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] W1p.value w.1 := by
    let g : ℝ → ℝ := fun x ↦ 1 / 2 - |x - 1 / 2|
    have hg_cont : Continuous g :=
      continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))
    have hL_lim : Tendsto (deriv g) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1 / 2)
      have heq : g =ᶠ[𝓝 x] fun t ↦ t := by
        filter_upwards [Iio_mem_nhds hx] with t (ht : t < 1 / 2)
        dsimp only [g]; rw [abs_of_neg (by linarith)]; ring
      rw [heq.deriv_eq, deriv_id'']
    have hR_lim : Tendsto (deriv g) (𝓝[>] (1 / 2 : ℝ)) (𝓝 (-1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 / 2 < x)
      have heq : g =ᶠ[𝓝 x] fun t ↦ 1 - t := by
        filter_upwards [Ioi_mem_nhds hx] with t (ht : 1 / 2 < t)
        dsimp only [g]; rw [abs_of_pos (by linarith)]; ring
      rw [heq.deriv_eq]
      have hd : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
      exact hd.deriv.symm
    have hnot_g := Wkp.not_exists_value_ae_eq_of_deriv_jump (p := 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      hg_cont.continuousOn hg_cont.continuousOn hL_lim hR_lim (by norm_num)
    rintro ⟨u, hu⟩
    refine hnot_g ⟨u, hu.trans ?_⟩
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL h01 w.1,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, hw_rep, congrArg Subtype.val (projIcc_of_mem h01.le (Ioo_subset_Icc_self hxI))]
  exact ⟨w, hw_ne, hw_rep, hw_grad, hw_not_W22⟩

end PaperLib.Analysis.Sobolev.IntervalRegularity

end
