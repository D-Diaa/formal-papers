module

public import PaperLib.Geometry.StrebelDessinModuli.CriticalLocalStructure

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Analytic.Inverse

/-!
# Flat-Chart Operations and Ray Coordinate Calculus

Local holomorphic chart operations (`negChart`, `restrBallChart`, `shiftBallChart`), sector-ray
identities (`sectorCoord_ofReal_pos`, `sectorCoord_neg_pred`), regular flat charts along outgoing
critical rays (`exists_rayFlatChart`), and the `±1` transition rigidity lemma
(`flatChart_transition_eq_self_or_neg`).

## Main declarations

* `TauCeti.RiemannSurface.sectorCoord_ofReal_pos`, `TauCeti.RiemannSurface.sectorCoord_neg_pred`.
* `TauCeti.RiemannSurface.negChart`, `TauCeti.RiemannSurface.restrBallChart`,
  `TauCeti.RiemannSurface.shiftBallChart`.
* `TauCeti.RiemannSurface.exists_rayFlatChart`,
  `TauCeti.RiemannSurface.flatChart_transition_eq_self_or_neg`.
-/

@[expose] public noncomputable section

open Filter IsManifold Set Topology Metric
open scoped Manifold

namespace TauCeti.RiemannSurface

/-! ### 1. Sector Ray Identities and Flat-Chart Operations -/

section ChartHelpers

/-- Along the positive real axis `t > 0`, `sectorCoord k j (t : ℂ)` lies on `criticalRay` at
radius `t ^ (2 / k)`. -/
theorem sectorCoord_ofReal_pos {k : ℕ} (j : Fin k) {t : ℝ} (ht : 0 < t) :
    sectorCoord k j (t : ℂ) = ((t ^ ((2 : ℝ) / (k : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) := by
  rw [sectorCoord_def, mul_comm, ← Complex.ofReal_log ht.le]
  congr 1
  have h1 : ((2 : ℂ) / (k : ℂ)) * (Real.log t : ℂ) = (((Real.log t * ((2 : ℝ) / k)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos ht]

/-- For `t ∈ (0, r ^ (k / 2))`, `sectorCoord k j (t : ℂ)` lies in `criticalRay r k j \ {0}`. -/
theorem sectorCoord_ofReal_mem_criticalRay {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : k ≠ 0) (j : Fin k)
    {t : ℝ} (ht0 : 0 < t) (htR : t < r ^ ((k : ℝ) / 2)) :
    sectorCoord k j (t : ℂ) ∈ criticalRay r k j ∧ sectorCoord k j (t : ℂ) ≠ 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hrpow : t ^ ((2 : ℝ) / (k : ℝ)) < r := by
    have h1 := Real.rpow_lt_rpow ht0.le htR (by positivity : (0 : ℝ) < 2 / (k : ℝ))
    rwa [← Real.rpow_mul hr.le, show ((k : ℝ) / 2) * (2 / (k : ℝ)) = 1 by field_simp [hkpos.ne'],
      Real.rpow_one] at h1
  refine ⟨⟨t ^ ((2 : ℝ) / (k : ℝ)), ⟨(Real.rpow_pos_of_pos ht0 _).le, hrpow⟩,
    sectorCoord_ofReal_pos j ht0⟩, ?_⟩
  rw [sectorCoord_ofReal_pos j ht0]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht0 _).ne')
    (Complex.exp_ne_zero _)

/-- Crossing outgoing ray `j` into the lower half-plane `ζ.im < 0` (`ζ.re > 0`) identifies
`sectorCoord k j ζ` with `sectorCoord k (j - 1) (-ζ)` in the adjacent sector `j - 1`. -/
theorem sectorCoord_neg_pred {k : ℕ} (hk : 2 ≤ k) (j : Fin k) {ζ : ℂ}
    (him : ζ.im < 0) :
    sectorCoord k ⟨(j.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ (-ζ) = sectorCoord k j ζ := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Complex.log (-ζ) = Complex.log ζ + Real.pi * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
  rw [sectorCoord_def, sectorCoord_def, hlog, mul_add, Complex.exp_add,
    mul_comm (Complex.exp (((2 : ℂ) / (k : ℂ)) * Complex.log ζ)), ← mul_assoc, ← Complex.exp_add]
  congr 1
  by_cases hj : j.1 = 0
  · have hmod : (j.1 + k - 1) % k = k - 1 := by
      rw [hj, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only
    rw [hmod, hj]
    have harg : Complex.I * ((2 * Real.pi * (((k - 1 : ℕ) : ℝ)) / (k : ℝ) : ℝ) : ℂ) +
        ((2 : ℂ) / (k : ℂ)) * (Real.pi * Complex.I) = 2 * Real.pi * Complex.I := by
      have hk1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      push_cast; rw [hk1]; field_simp [hkC]; ring
    rw [harg, Complex.exp_two_pi_mul_I]
    simp
  · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
    have hmod : (j.1 + k - 1) % k = j.1 - 1 := by
      have h1 : j.1 + k - 1 = (j.1 - 1) + k := by omega
      rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only
    rw [hmod]
    congr 1
    have hjc : ((j.1 - 1 : ℕ) : ℂ) = (j.1 : ℂ) - 1 := by
      rw [Nat.cast_sub hj1, Nat.cast_one]
    push_cast; rw [hjc]; field_simp [hkC]; ring

/-- `sectorCoord k j` satisfies `(sectorCoord k j ζ) ^ k = ζ ^ 2` for every `ζ ∈ Complex.slitPlane`
when `k ≠ 0`. -/
theorem sectorCoord_pow_eq_sq_of_slitPlane {k : ℕ} (hk : k ≠ 0) (j : Fin k) {ζ : ℂ}
    (hζ : ζ ∈ Complex.slitPlane) :
    (sectorCoord k j ζ) ^ k = ζ ^ 2 := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hζ0 : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
  rw [sectorCoord_def, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : (k : ℂ) * (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) =
      (j : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hkC]
  have h2 : (k : ℂ) * (((2 : ℂ) / (k : ℂ)) * Complex.log ζ) = (2 : ℕ) * Complex.log ζ := by
    push_cast; field_simp [hkC]
  rw [h1, h2, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
    Complex.exp_nat_mul, Complex.exp_log hζ0]

/-- Complex derivative of `sectorCoord k j` at any `ζ ∈ Complex.slitPlane`. -/
theorem hasDerivAt_sectorCoord_of_slitPlane {k : ℕ} (j : Fin k) {ζ : ℂ}
    (hζ : ζ ∈ Complex.slitPlane) :
    HasDerivAt (sectorCoord k j) (((2 : ℂ) / (k : ℂ)) * sectorCoord k j ζ / ζ) ζ := by
  have hlog : HasDerivAt Complex.log ζ⁻¹ ζ := Complex.hasDerivAt_log hζ
  have hmul : HasDerivAt (fun z ↦ ((2 : ℂ) / (k : ℂ)) * Complex.log z)
      (((2 : ℂ) / (k : ℂ)) * ζ⁻¹) ζ := hlog.const_mul ((2 : ℂ) / (k : ℂ))
  have hexp : HasDerivAt (sectorCoord k j)
      (Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) *
        (Complex.exp (((2 : ℂ) / (k : ℂ)) * Complex.log ζ) * (((2 : ℂ) / (k : ℂ)) * ζ⁻¹))) ζ :=
    hmul.cexp.const_mul (Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)))
  refine hexp.congr_deriv ?_
  simp only [sectorCoord_def, div_eq_mul_inv]; ring

variable {X : Type*} [TopologicalSpace X]

/-- Negation of a complex chart `e : OpenPartialHomeomorph X ℂ`: sends `x ↦ -e x`. -/
def negChart (e : OpenPartialHomeomorph X ℂ) : OpenPartialHomeomorph X ℂ :=
  e.trans (Homeomorph.neg ℂ).toOpenPartialHomeomorph

/-- The source of `negChart e` is `e.source`. -/
@[simp] theorem negChart_source (e : OpenPartialHomeomorph X ℂ) :
    (negChart e).source = e.source := by
  simp [negChart]

/-- Applying `negChart e` negates `e x`. -/
@[simp] theorem negChart_apply (e : OpenPartialHomeomorph X ℂ) (x : X) :
    negChart e x = -(e x) := rfl

/-- Applying `(negChart e).symm` evaluates `e.symm` at `-w`. -/
@[simp] theorem negChart_symm_apply (e : OpenPartialHomeomorph X ℂ) (w : ℂ) :
    (negChart e).symm w = e.symm (-w) := rfl

/-- When `e.target = Metric.ball 0 r`, `(negChart e).target = Metric.ball 0 r`. -/
theorem negChart_target {e : OpenPartialHomeomorph X ℂ} {r : ℝ}
    (he : e.target = Metric.ball 0 r) : (negChart e).target = Metric.ball 0 r := by
  ext w; simp [negChart, he]

/-- Negating a chart in the holomorphic maximal atlas stays in the maximal atlas. -/
theorem negChart_mem_maximalAtlas [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    negChart e ∈ maximalAtlas 𝓘(ℂ) 1 X := by
  refine mem_maximalAtlas_one_of_mdifferentiableOn (fun x hx ↦ ?_) (fun w hw ↦ ?_)
  · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e x :=
      mdifferentiableAt_of_mem_maximalAtlas he (negChart_source e ▸ hx)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ -z) (e x) :=
      differentiableAt_id.neg.mdifferentiableAt
    exact (h2.comp x h1).mdifferentiableWithinAt
  · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm (-w) :=
      mdifferentiableAt_symm_of_mem_maximalAtlas he hw.2
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ -z) w :=
      differentiableAt_id.neg.mdifferentiableAt
    exact (h1.comp w h2).mdifferentiableWithinAt

/-- Coefficient of `q` in `negChart e` at `w` equals `q.coeff e (-w)`. -/
theorem coeff_negChart [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (q : QuadraticDifferential X)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {w : ℂ} (hw : w ∈ (negChart e).target) :
    q.coeff (negChart e) w = q.coeff e (-w) := by
  have hy_neg : (negChart e).symm w ∈ (negChart e).source := (negChart e).map_target hw
  have hy_e : e.symm (-w) ∈ e.source := negChart_source e ▸ hy_neg
  have hmw : -w ∈ e.target := hw.2
  have htr := q.coeff_eq_coeff_mul_deriv_sq he (negChart_mem_maximalAtlas he) hy_e hy_neg
  have h1 : (negChart e) (e.symm (-w)) = w := by
    rw [negChart_apply, e.right_inv hmw, neg_neg]
  rw [h1, e.right_inv hmw] at htr
  have hcomp : (e ∘ (negChart e).symm) =ᶠ[𝓝 w] fun z : ℂ ↦ -z := by
    filter_upwards [(negChart e).open_target.mem_nhds hw] with z hz
    exact e.right_inv hz.2
  have hd : deriv (e ∘ (negChart e).symm) w = -1 := by
    rw [hcomp.deriv_eq]; exact (hasDerivAt_id w).neg.deriv
  rw [htr, hd]; ring

/-- Restriction of a ball chart `e` (`e.target = ball 0 r`) to a smaller ball `ball 0 δ` (`δ ≤ r`).
-/
def restrBallChart (e : OpenPartialHomeomorph X ℂ) (δ : ℝ) : OpenPartialHomeomorph X ℂ :=
  (e.symm.restrOpen (Metric.ball 0 δ) Metric.isOpen_ball).symm

/-- The target of `restrBallChart e δ` is `Metric.ball 0 δ` when `e.target = Metric.ball 0 r` and
`δ ≤ r`. -/
theorem restrBallChart_target {e : OpenPartialHomeomorph X ℂ} {r δ : ℝ}
    (he : e.target = Metric.ball 0 r) (hδ : δ ≤ r) :
    (restrBallChart e δ).target = Metric.ball 0 δ := by
  simp [restrBallChart, he, inter_eq_right.mpr (Metric.ball_subset_ball hδ)]

/-- The source of `restrBallChart e δ` is contained in `e.source`. -/
theorem restrBallChart_source_subset (e : OpenPartialHomeomorph X ℂ) (δ : ℝ) :
    (restrBallChart e δ).source ⊆ e.source := fun _ hx ↦ hx.1

/-- Forward evaluation of `restrBallChart e δ` agrees with `e`. -/
@[simp] theorem restrBallChart_apply (e : OpenPartialHomeomorph X ℂ) (δ : ℝ) (x : X) :
    restrBallChart e δ x = e x := rfl

/-- Inverse evaluation of `restrBallChart e δ` agrees with `e.symm`. -/
@[simp] theorem restrBallChart_symm_apply (e : OpenPartialHomeomorph X ℂ) (δ : ℝ) (w : ℂ) :
    (restrBallChart e δ).symm w = e.symm w := rfl

/-- Restricting a chart in the maximal atlas stays in the maximal atlas. -/
theorem restrBallChart_mem_maximalAtlas [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (δ : ℝ) :
    restrBallChart e δ ∈ maximalAtlas 𝓘(ℂ) 1 X :=
  mem_maximalAtlas_one_of_mdifferentiableOn
    (fun _ hx ↦ (mdifferentiableAt_of_mem_maximalAtlas he hx.1).mdifferentiableWithinAt)
    (fun _ hw ↦ (mdifferentiableAt_symm_of_mem_maximalAtlas he hw.1).mdifferentiableWithinAt)

/-- Coefficient of `q` in `restrBallChart e δ` agrees with `q.coeff e` on the target. -/
theorem coeff_restrBallChart [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (q : QuadraticDifferential X)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {δ : ℝ}
    {w : ℂ} (hw : w ∈ (restrBallChart e δ).target) :
    q.coeff (restrBallChart e δ) w = q.coeff e w := by
  have hy_r : (restrBallChart e δ).symm w ∈ (restrBallChart e δ).source :=
    (restrBallChart e δ).map_target hw
  have hy_e : e.symm w ∈ e.source := hy_r.1
  have htr := q.coeff_eq_coeff_mul_deriv_sq he (restrBallChart_mem_maximalAtlas he δ) hy_e hy_r
  have h1 : (restrBallChart e δ) (e.symm w) = w := e.right_inv hw.1
  rw [h1, e.right_inv hw.1] at htr
  have hcomp : (e ∘ (restrBallChart e δ).symm) =ᶠ[𝓝 w] id := by
    filter_upwards [(restrBallChart e δ).open_target.mem_nhds hw] with z hz
    exact e.right_inv hz.1
  rw [htr, hcomp.deriv_eq, deriv_id, one_pow, mul_one]

/-- Shift and restrict a ball chart `e` (`e.target = ball 0 r`) to center at `c ∈ ball 0 r` with
radius `δ` (`ball c δ ⊆ ball 0 r`). -/
def shiftBallChart (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (δ : ℝ) :
    OpenPartialHomeomorph X ℂ :=
  restrBallChart (e.trans (Homeomorph.subRight c).toOpenPartialHomeomorph) δ

/-- Forward evaluation of `shiftBallChart e c δ` sends `x ↦ e x - c`. -/
@[simp] theorem shiftBallChart_apply (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (δ : ℝ) (x : X) :
    shiftBallChart e c δ x = e x - c := rfl

/-- Inverse evaluation of `shiftBallChart e c δ` sends `w ↦ e.symm (w + c)`. -/
@[simp] theorem shiftBallChart_symm_apply (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (δ : ℝ) (w : ℂ) :
    (shiftBallChart e c δ).symm w = e.symm (w + c) := rfl

/-- Source of `shiftBallChart e c δ` is contained in `e.source`. -/
theorem shiftBallChart_source_subset (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (δ : ℝ) :
    (shiftBallChart e c δ).source ⊆ e.source := fun _ hx ↦ hx.1.1

/-- Target of `shiftBallChart e c δ` is `Metric.ball 0 δ` whenever `ball c δ ⊆ e.target`. -/
theorem shiftBallChart_target {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {δ : ℝ}
    (hsub : Metric.ball c δ ⊆ e.target) :
    (shiftBallChart e c δ).target = Metric.ball 0 δ := by
  ext w
  simp only [shiftBallChart, restrBallChart, OpenPartialHomeomorph.symm_target,
    OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.subRight_symm_apply,
    mem_inter_iff, mem_univ, true_and, mem_preimage, and_iff_right_iff_imp]
  intro hw
  apply hsub
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
  exact mem_ball_zero_iff.mp hw

/-- `shiftBallChart e c δ` lies in `maximalAtlas 𝓘(ℂ) 1 X`. -/
theorem shiftBallChart_mem_maximalAtlas [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (c : ℂ) (δ : ℝ) :
    shiftBallChart e c δ ∈ maximalAtlas 𝓘(ℂ) 1 X := by
  refine restrBallChart_mem_maximalAtlas ?_ δ
  refine mem_maximalAtlas_one_of_mdifferentiableOn (fun x hx ↦ ?_) (fun w hw ↦ ?_)
  · have h1 := mdifferentiableAt_of_mem_maximalAtlas he hx.1
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ z - c) (e x) :=
      (differentiableAt_id.sub (differentiableAt_const c)).mdifferentiableAt
    exact (h2.comp x h1).mdifferentiableWithinAt
  · have h1 := mdifferentiableAt_symm_of_mem_maximalAtlas he hw.2
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ z + c) w :=
      (differentiableAt_id.add (differentiableAt_const c)).mdifferentiableAt
    exact (h1.comp w h2).mdifferentiableWithinAt

/-- Coefficient of `q` in `shiftBallChart e c δ` at `w` equals `q.coeff e (w + c)`. -/
theorem coeff_shiftBallChart [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (q : QuadraticDifferential X)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {δ : ℝ}
    {w : ℂ} (hw : w ∈ (shiftBallChart e c δ).target) :
    q.coeff (shiftBallChart e c δ) w = q.coeff e (w + c) := by
  have hy_s : (shiftBallChart e c δ).symm w ∈ (shiftBallChart e c δ).source :=
    (shiftBallChart e c δ).map_target hw
  have hy_e : e.symm (w + c) ∈ e.source := hy_s.1.1
  have hwc : w + c ∈ e.target := hw.1.2
  have htr := q.coeff_eq_coeff_mul_deriv_sq he (shiftBallChart_mem_maximalAtlas he c δ) hy_e hy_s
  have h1 : (shiftBallChart e c δ) (e.symm (w + c)) = w := by
    rw [shiftBallChart_apply, e.right_inv hwc, add_sub_cancel_right]
  rw [h1, e.right_inv hwc] at htr
  have hcomp : (e ∘ (shiftBallChart e c δ).symm) =ᶠ[𝓝 w] fun z : ℂ ↦ z + c := by
    filter_upwards [(shiftBallChart e c δ).open_target.mem_nhds hw] with z hz
    exact e.right_inv hz.1.2
  have hd : deriv (e ∘ (shiftBallChart e c δ).symm) w = 1 := by
    rw [hcomp.deriv_eq]; exact ((hasDerivAt_id w).add_const c).deriv
  rw [htr, hd, one_pow, mul_one]

/-- Along any outgoing critical ray `j` of a `k`-prong local flat chart `e` (`k = m + 2`,
`e.target = ball 0 r`), at any `t ∈ (0, r ^ (k / 2))` there exists a regular flat chart `e_ray`
(`q.coeff e_ray ≡ 1`) with `e_ray.symm u = e.symm (sectorCoord k j (t + u))` on `ball 0 δ`. -/
theorem exists_rayFlatChart [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {r : ℝ} (hr : 0 < r) {m : ℕ}
    {e : OpenPartialHomeomorph X ℂ} (he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he_tgt : e.target = Metric.ball 0 r)
    (hcoeff : ∀ w ∈ Metric.ball (0 : ℂ) r,
      q.coeff e w = ((((m + 2 : ℕ) : ℂ) / 2) ^ 2) * w ^ m)
    (j : Fin (m + 2)) {t : ℝ} (ht0 : 0 < t)
    (htR : t < r ^ (((m + 2 : ℕ) : ℝ) / 2)) :
    ∃ (δ : ℝ) (e_ray : OpenPartialHomeomorph X ℂ),
      0 < δ ∧ δ ≤ min t (r ^ (((m + 2 : ℕ) : ℝ) / 2) - t) ∧
      e_ray ∈ maximalAtlas 𝓘(ℂ) 1 X ∧
      e_ray.source ⊆ e.source ∧
      e_ray.target = Metric.ball 0 δ ∧
      (∀ u ∈ Metric.ball (0 : ℂ) δ,
        e_ray.symm u = e.symm (sectorCoord (m + 2) j ((t : ℂ) + u))) ∧
      (∀ u ∈ Metric.ball (0 : ℂ) δ, q.coeff e_ray u = 1) := by
  let k : ℕ := m + 2
  have hk_ne : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
  let R : ℝ := r ^ ((k : ℝ) / 2)
  let ρ : ℝ := min t (R - t)
  have hρ_pos : 0 < ρ := lt_min ht0 (sub_pos.mpr htR)
  let g : ℂ → ℂ := fun u ↦ sectorCoord k j ((t : ℂ) + u)
  have hg_slit : ∀ u ∈ Metric.ball (0 : ℂ) ρ, (t : ℂ) + u ∈ Complex.slitPlane := fun u hu ↦ by
    left
    have hnorm : ‖u‖ < t := lt_of_lt_of_le (mem_ball_zero_iff.mp hu) (min_le_left _ _)
    have hre : |u.re| < t := lt_of_le_of_lt (Complex.abs_re_le_norm u) hnorm
    simp only [Complex.add_re, Complex.ofReal_re]; linarith [(abs_lt.mp hre).1]
  have hg_ball : ∀ u ∈ Metric.ball (0 : ℂ) ρ, g u ∈ Metric.ball (0 : ℂ) r := fun u hu ↦ by
    have htu_slit := hg_slit u hu
    have htu_ne : (t : ℂ) + u ≠ 0 := Complex.slitPlane_ne_zero htu_slit
    have htu_lt : ‖(t : ℂ) + u‖ < R := by
      have h1 : ‖u‖ < R - t := lt_of_lt_of_le (mem_ball_zero_iff.mp hu) (min_le_right _ _)
      calc ‖(t : ℂ) + u‖ ≤ ‖(t : ℂ)‖ + ‖u‖ := norm_add_le _ _
        _ = t + ‖u‖ := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
        _ < R := by linarith
    rw [mem_ball_zero_iff]
    have hnorm_g : ‖g u‖ = ‖(t : ℂ) + u‖ ^ ((2 : ℝ) / (k : ℝ)) := by
      dsimp only [g]; rw [sectorCoord_def, norm_mul, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp]
      have hre : (((2 : ℂ) / (k : ℂ)) * Complex.log ((t : ℂ) + u)).re =
          ((2 : ℝ) / (k : ℝ)) * Real.log ‖(t : ℂ) + u‖ := by
        have h2k : ((2 : ℂ) / (k : ℂ)) = (((2 : ℝ) / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [h2k, Complex.re_ofReal_mul, Complex.log_re]
      rw [hre, mul_comm, Real.rpow_def_of_pos (norm_pos_iff.mpr htu_ne)]
    rw [hnorm_g]
    have h1 := Real.rpow_lt_rpow (norm_nonneg _) htu_lt (by positivity : (0 : ℝ) < 2 / (k : ℝ))
    rwa [← Real.rpow_mul hr.le, show ((k : ℝ) / 2) * (2 / (k : ℝ)) = 1 by field_simp [hkpos.ne'],
      Real.rpow_one] at h1
  have hg_deriv : ∀ u ∈ Metric.ball (0 : ℂ) ρ,
      HasDerivAt g (((2 : ℂ) / (k : ℂ)) * g u / ((t : ℂ) + u)) u := fun u hu ↦ by
    have h1 := hasDerivAt_sectorCoord_of_slitPlane j (hg_slit u hu)
    have h2 : HasDerivAt (fun z : ℂ ↦ (t : ℂ) + z) 1 u := (hasDerivAt_id u).const_add (t : ℂ)
    exact (h1.comp u h2).congr_deriv (mul_one _)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) ρ) :=
    fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt
  have hg_ana0 : AnalyticAt ℂ g 0 :=
    hg_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
  have hgd0 : deriv g 0 ≠ 0 := by
    rw [(hg_deriv 0 (Metric.mem_ball_self hρ_pos)).deriv, add_zero]
    have hg0_ne : g 0 ≠ 0 := by
      dsimp only [g]; rw [add_zero]; exact (sectorCoord_ofReal_mem_criticalRay hr hk_ne j ht0 htR).2
    exact div_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero hkC) hg0_ne)
      (Complex.ofReal_ne_zero.mpr ht0.ne')
  obtain ⟨Θ, hΘ_coe, h0Θ, hΘ_sub, hΘ_ana, hΘ_inv⟩ := hg_ana0.exists_openPartialHomeomorph
    (hg_ana0.hasStrictDerivAt.hasStrictFDerivAt_equiv hgd0).hasFDerivAt.fderiv
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Θ.open_source 0 h0Θ
  have hδ_le : δ ≤ ρ := by
    by_contra hlt; push Not at hlt
    have hmem : (((ρ + δ) / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hmemρ : (((ρ + δ) / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ρ := hΘ_sub (hδ_sub hmem)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hmemρ
    linarith
  let Θd : OpenPartialHomeomorph ℂ ℂ := Θ.restrOpen (Metric.ball 0 δ) Metric.isOpen_ball
  have hΘd_src : Θd.source = Metric.ball 0 δ := by
    simp [Θd, inter_eq_right.mpr hδ_sub]
  let e_ray : OpenPartialHomeomorph X ℂ := e.trans Θd.symm
  have heray_tgt : e_ray.target = Metric.ball 0 δ := by
    ext u
    simp only [e_ray, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, hΘd_src, mem_inter_iff, mem_preimage,
      and_iff_left_iff_imp]
    intro hu
    change Θ u ∈ e.target
    rw [hΘ_coe, he_tgt]
    exact hg_ball u (Metric.ball_subset_ball hδ_le hu)
  have heray_symm : ∀ u ∈ Metric.ball (0 : ℂ) δ, e_ray.symm u = e.symm (g u) := fun u _ ↦ by
    change e.symm (Θ u) = e.symm (g u); rw [hΘ_coe]
  have heray_max : e_ray ∈ maximalAtlas 𝓘(ℂ) 1 X := by
    refine mem_maximalAtlas_one_of_mdifferentiableOn (fun x hx ↦ ?_) (fun u hu ↦ ?_)
    · have h1 := mdifferentiableAt_of_mem_maximalAtlas he_max hx.1
      have h2 : DifferentiableAt ℂ Θ.symm (e x) := (hΘ_inv _ hx.2.1).differentiableAt
      exact (h2.mdifferentiableAt.comp x h1).mdifferentiableWithinAt
    · rw [heray_tgt] at hu
      have h1 : DifferentiableAt ℂ Θ u := by
        rw [hΘ_coe]; exact (hΘ_ana u (hδ_sub hu)).differentiableAt
      have h2 := mdifferentiableAt_symm_of_mem_maximalAtlas he_max
        (he_tgt.symm ▸ hg_ball u (Metric.ball_subset_ball hδ_le hu))
      have hΘu : Θ u = g u := by rw [hΘ_coe]
      exact (hΘu ▸ h2).comp u h1.mdifferentiableAt |>.mdifferentiableWithinAt
  refine ⟨δ, e_ray, hδ_pos, hδ_le, heray_max, fun _ hx ↦ hx.1, heray_tgt, heray_symm, ?_⟩
  intro u hu
  have hu_t : u ∈ e_ray.target := heray_tgt.symm ▸ hu
  have huρ : u ∈ Metric.ball (0 : ℂ) ρ := Metric.ball_subset_ball hδ_le hu
  have hy_r : e_ray.symm u ∈ e_ray.source := e_ray.map_target hu_t
  have hy_e : e_ray.symm u ∈ e.source := hy_r.1
  have htr := q.coeff_eq_coeff_mul_deriv_sq he_max heray_max hy_e hy_r
  rw [e_ray.right_inv hu_t, heray_symm u hu, e.right_inv (he_tgt.symm ▸ hg_ball u huρ)] at htr
  have hcomp : (e ∘ e_ray.symm) =ᶠ[𝓝 u] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with z hz
    simp only [Function.comp_apply, heray_symm z hz]
    exact e.right_inv (he_tgt.symm ▸ hg_ball z (Metric.ball_subset_ball hδ_le hz))
  rw [htr, hcomp.deriv_eq, (hg_deriv u huρ).deriv, hcoeff (g u) (hg_ball u huρ)]
  have hpow : (g u) ^ k = ((t : ℂ) + u) ^ 2 :=
    sectorCoord_pow_eq_sq_of_slitPlane hk_ne j (hg_slit u huρ)
  have htu_ne : (t : ℂ) + u ≠ 0 := Complex.slitPlane_ne_zero (hg_slit u huρ)
  have hpow_split : (g u) ^ m * (g u) ^ 2 = ((t : ℂ) + u) ^ 2 := by
    rw [← pow_add]; exact hpow
  field_simp [hkC, htu_ne]
  rw [mul_assoc, hpow_split]

/-- Any two flat charts (`q.coeff ≡ 1`) centered at the same point `x` agree up to sign `±1` on a
small ball around `0`. -/
theorem flatChart_transition_eq_self_or_neg [ChartedSpace ℂ X]
    {q : QuadraticDifferential X} {x : X} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (he₁_max : e₁ ∈ maximalAtlas 𝓘(ℂ) 1 X) (he₂_max : e₂ ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) (he₁x : e₁ x = 0) (he₂x : e₂ x = 0)
    (he₁_tgt : e₁.target = Metric.ball 0 r₁) (he₂_tgt : e₂.target = Metric.ball 0 r₂)
    (hc₁ : ∀ w ∈ Metric.ball (0 : ℂ) r₁, q.coeff e₁ w = 1)
    (hc₂ : ∀ w ∈ Metric.ball (0 : ℂ) r₂, q.coeff e₂ w = 1) :
    ∃ δ > 0, δ ≤ min r₁ r₂ ∧
      ((∀ w ∈ Metric.ball (0 : ℂ) δ, e₂.symm w = e₁.symm w) ∨
       (∀ w ∈ Metric.ball (0 : ℂ) δ, e₂.symm w = e₁.symm (-w))) := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) r₁ ∩ e₁.symm ⁻¹' e₂.source) :=
    (e₁.continuousOn_symm.mono (by rw [he₁_tgt])).isOpen_inter_preimage
      Metric.isOpen_ball e₂.open_source
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r₁ ∩ e₁.symm ⁻¹' e₂.source := by
    refine ⟨Metric.mem_ball_self hr₁, ?_⟩
    rw [mem_preimage, ← he₁x, e₁.left_inv hx₁]; exact hx₂
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  let δ : ℝ := min δ₀ (min r₁ r₂)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min hr₁ hr₂)
  have hδ_sub : Metric.ball (0 : ℂ) δ ⊆ Metric.ball (0 : ℂ) r₁ ∩ e₁.symm ⁻¹' e₂.source :=
    fun w hw ↦ hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hw)
  let g : ℂ → ℂ := e₂ ∘ e₁.symm
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) δ) := fun w hw ↦ by
    have hw' := hδ_sub hw
    have h1 := mdifferentiableAt_symm_of_mem_maximalAtlas he₁_max (he₁_tgt.symm ▸ hw'.1)
    have h2 := mdifferentiableAt_of_mem_maximalAtlas he₂_max hw'.2
    exact (h2.comp w h1).differentiableAt.differentiableWithinAt
  have hg0 : g 0 = 0 := calc
    g 0 = e₂ (e₁.symm (e₁ x)) := by dsimp only [g, Function.comp_apply]; rw [he₁x]
    _ = e₂ x := by rw [e₁.left_inv hx₁]
    _ = 0 := he₂x
  have hdsq : ∀ w ∈ Metric.ball (0 : ℂ) δ, (deriv g w) ^ 2 = 1 := fun w hw ↦ by
    have hw' := hδ_sub hw
    have hy₁ : e₁.symm w ∈ e₁.source := e₁.map_target (he₁_tgt.symm ▸ hw'.1)
    have hy₂ : e₁.symm w ∈ e₂.source := hw'.2
    have htr := q.coeff_eq_coeff_mul_deriv_sq he₂_max he₁_max hy₂ hy₁
    rw [e₁.right_inv (he₁_tgt.symm ▸ hw'.1)] at htr
    have hgw_t : e₂ (e₁.symm w) ∈ Metric.ball (0 : ℂ) r₂ := by
      rw [← he₂_tgt]; exact e₂.map_source hy₂
    rw [hc₁ w hw'.1, hc₂ (e₂ (e₁.symm w)) hgw_t, one_mul] at htr
    exact htr.symm
  have hd_cont : ContinuousOn (deriv g) (Metric.ball (0 : ℂ) δ) :=
    (hg_diff.deriv Metric.isOpen_ball).continuousOn
  have hd_pm : ∀ w ∈ Metric.ball (0 : ℂ) δ, deriv g w = 1 ∨ deriv g w = -1 := fun w hw ↦
    sq_eq_one_iff.mp (hdsq w hw)
  have hd_const : (∀ w ∈ Metric.ball (0 : ℂ) δ, deriv g w = 1) ∨
      (∀ w ∈ Metric.ball (0 : ℂ) δ, deriv g w = -1) := by
    rcases hd_pm 0 (Metric.mem_ball_self hδ_pos) with h0 | h0
    · left
      let A : Set ℂ := {w ∈ Metric.ball (0 : ℂ) δ | deriv g w = 1}
      have hsub := subset_of_isPreconnected_clopen (S := Metric.ball (0 : ℂ) δ) (A := A)
        (convex_ball 0 δ).isPreconnected (fun _ hw ↦ hw.1) ⟨Metric.mem_ball_self hδ_pos, h0⟩
        (fun w hw ↦ by
          have hpre : IsOpen (Metric.ball (0 : ℂ) δ ∩ deriv g ⁻¹' Metric.ball (1 : ℂ) 1) :=
            hd_cont.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
          refine ⟨_, hpre, ⟨hw.1, by simp [hw.2]⟩, fun z ⟨hzb, _, hz1⟩ ↦ ⟨hzb, ?_⟩⟩
          rcases hd_pm z hzb with h | h
          · exact h
          · rw [mem_preimage, Metric.mem_ball, h, dist_eq_norm] at hz1
            norm_num at hz1)
        (fun w hw hcl ↦ by
          refine ⟨hw, ?_⟩
          rcases hd_pm w hw with h | h
          · exact h
          · have hpre : IsOpen (Metric.ball (0 : ℂ) δ ∩ deriv g ⁻¹' Metric.ball (-1 : ℂ) 1) :=
              hd_cont.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
            obtain ⟨z, ⟨_, hzm1⟩, hzA⟩ := mem_closure_iff.mp hcl _ hpre ⟨hw, by simp [h]⟩
            rw [mem_preimage, Metric.mem_ball, hzA.2, dist_eq_norm] at hzm1
            norm_num at hzm1)
      exact fun w hw ↦ (hsub hw).2
    · right
      let A : Set ℂ := {w ∈ Metric.ball (0 : ℂ) δ | deriv g w = -1}
      have hsub := subset_of_isPreconnected_clopen (S := Metric.ball (0 : ℂ) δ) (A := A)
        (convex_ball 0 δ).isPreconnected (fun _ hw ↦ hw.1) ⟨Metric.mem_ball_self hδ_pos, h0⟩
        (fun w hw ↦ by
          have hpre : IsOpen (Metric.ball (0 : ℂ) δ ∩ deriv g ⁻¹' Metric.ball (-1 : ℂ) 1) :=
            hd_cont.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
          refine ⟨_, hpre, ⟨hw.1, by simp [hw.2]⟩, fun z ⟨hzb, _, hzm1⟩ ↦ ⟨hzb, ?_⟩⟩
          rcases hd_pm z hzb with h | h
          · rw [mem_preimage, Metric.mem_ball, h, dist_eq_norm] at hzm1
            norm_num at hzm1
          · exact h)
        (fun w hw hcl ↦ by
          refine ⟨hw, ?_⟩
          rcases hd_pm w hw with h | h
          · have hpre : IsOpen (Metric.ball (0 : ℂ) δ ∩ deriv g ⁻¹' Metric.ball (1 : ℂ) 1) :=
              hd_cont.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
            obtain ⟨z, ⟨_, hz1⟩, hzA⟩ := mem_closure_iff.mp hcl _ hpre ⟨hw, by simp [h]⟩
            rw [mem_preimage, Metric.mem_ball, hzA.2, dist_eq_norm] at hz1
            norm_num at hz1
          · exact h)
      exact fun w hw ↦ (hsub hw).2
  refine ⟨δ, hδ_pos, min_le_right _ _, ?_⟩
  rcases hd_const with h1 | hm1
  · left
    have hg_id : ∀ w ∈ Metric.ball (0 : ℂ) δ, g w = w := fun w hw ↦ by
      have hdiff : DifferentiableOn ℂ (g - id) (Metric.ball (0 : ℂ) δ) :=
        hg_diff.sub differentiableOn_id
      have hzero : ∀ z ∈ Metric.ball (0 : ℂ) δ, deriv (g - id) z = 0 := fun z hz ↦ by
        have hd1 : HasDerivAt g (deriv g z) z :=
          (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
        rw [(hd1.sub (hasDerivAt_id z)).deriv, h1 z hz, sub_self]
      have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball (0 : ℂ) δ).isPreconnected hdiff hzero hw (Metric.mem_ball_self hδ_pos)
      simp only [Pi.sub_apply, id_eq, hg0, sub_zero] at hconst
      exact sub_eq_zero.mp hconst
    intro w hw
    have hgw := hg_id w hw
    have h1 := congrArg e₂.symm hgw
    simpa [g, e₂.left_inv (hδ_sub hw).2] using h1.symm
  · right
    have hg_neg : ∀ w ∈ Metric.ball (0 : ℂ) δ, g w = -w := fun w hw ↦ by
      have hdiff : DifferentiableOn ℂ (g + id) (Metric.ball (0 : ℂ) δ) :=
        hg_diff.add differentiableOn_id
      have hzero : ∀ z ∈ Metric.ball (0 : ℂ) δ, deriv (g + id) z = 0 := fun z hz ↦ by
        have hd1 : HasDerivAt g (deriv g z) z :=
          (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
        rw [(hd1.add (hasDerivAt_id z)).deriv, hm1 z hz, neg_add_cancel]
      have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball (0 : ℂ) δ).isPreconnected hdiff hzero hw (Metric.mem_ball_self hδ_pos)
      simp only [Pi.add_apply, id_eq, hg0, add_zero] at hconst
      exact eq_neg_of_add_eq_zero_left hconst
    intro w hw
    have hmw : -w ∈ Metric.ball (0 : ℂ) δ := by simpa [mem_ball_zero_iff] using hw
    have hgw := hg_neg (-w) hmw
    rw [neg_neg] at hgw
    have h1 := congrArg e₂.symm hgw
    simpa [g, e₂.left_inv (hδ_sub hmw).2] using h1.symm

end ChartHelpers

end TauCeti.RiemannSurface
