/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compactly Supported Euclidean Shift Diffeomorphisms and 1D Isotopies

Provides smooth global inverse criteria
(`PaperLib.Geometry.Manifold.Diffeomorphism.contDiff_symm_of_equiv_hasFDerivAt`), explicit
rank-one perturbations of the identity
(`PaperLib.Geometry.Manifold.Diffeomorphism.rankOnePerturbCLE`), canonical smooth bump functions on
`ℝ` and `EuclideanSpace ℝ (Fin d)` (`PaperLib.Geometry.Manifold.Diffeomorphism.smoothBump1D`,
`PaperLib.Geometry.Manifold.Diffeomorphism.smoothBumpDisc`), global coordinate-shift and
vertical-shear diffeomorphisms (`PaperLib.Geometry.Manifold.Diffeomorphism.coordShiftDiffeo`,
`PaperLib.Geometry.Manifold.Diffeomorphism.verticalShearDiffeo`), rescaled and
shrinking-and-sliding families
(`PaperLib.Geometry.Manifold.Diffeomorphism.alexanderRescaleEquiv`,
`PaperLib.Geometry.Manifold.Diffeomorphism.slidingBumpDisc`), compact-open $1$-jet convergence
obstructions (`PaperLib.Geometry.Manifold.Diffeomorphism.not_tendsto_jetOne_of_ridge`), and
convex-combination smooth isotopies of compactly supported 1-dimensional diffeomorphisms
(`PaperLib.Geometry.Manifold.Diffeomorphism.oneDimCompactDiffFamily`) continuous in every
compact-open jet space `C(EuclideanSpace ℝ (Fin 1), ·)`.

## Main definitions

* `PaperLib.Geometry.Manifold.Diffeomorphism.rankOnePerturbCLE`: explicit continuous linear
  equivalence inverting a rank-one perturbation $v \mapsto v + \ell(v) w$ when
  $1 + \ell(w) \ne 0$.
* `PaperLib.Geometry.Manifold.Diffeomorphism.smoothBump1D`,
  `PaperLib.Geometry.Manifold.Diffeomorphism.smoothBumpDisc`,
  `PaperLib.Geometry.Manifold.Diffeomorphism.slidingBumpDisc`: canonical $C^\infty$ bump functions
  on $\mathbb{R}$ and $\mathbb{R}^d$.
* `PaperLib.Geometry.Manifold.Diffeomorphism.coordShiftDiffeo`,
  `PaperLib.Geometry.Manifold.Diffeomorphism.verticalShearDiffeo`,
  `PaperLib.Geometry.Manifold.Diffeomorphism.discRadialBumpShift`,
  `PaperLib.Geometry.Manifold.Diffeomorphism.alexanderRescaleEquiv`: global coordinate-shift,
  vertical-shear, nontrivial disc-shift, and rescaled diffeomorphisms.
* `PaperLib.Geometry.Manifold.Diffeomorphism.oneDimCompactDiffFamily`: convex-combination isotopy
  joining a compactly supported $C^\infty$ diffeomorphism of `EuclideanSpace ℝ (Fin 1)` to the
  identity.

## Main results

* `PaperLib.Geometry.Manifold.Diffeomorphism.contDiff_symm_of_equiv_hasFDerivAt`: global
  $C^\infty$ inverse criterion for bijections with pointwise invertible Fréchet derivatives.
* `PaperLib.Geometry.Manifold.Diffeomorphism.continuous_oneDimCompactDiffFamily_jet`: continuity
  of the 1D convex-combination isotopy into compact-open $C^0$ and all-order $m$-jet spaces.
* `PaperLib.Geometry.Manifold.Diffeomorphism.not_tendsto_compactOpen_of_not_mapsTo`,
  `PaperLib.Geometry.Manifold.Diffeomorphism.not_tendsto_jetOne_of_ridge`: general compact-open
  and $1$-jet convergence obstructions.
* `PaperLib.Geometry.Manifold.Diffeomorphism.slidingVerticalShear_eventuallyEq_id`,
  `PaperLib.Geometry.Manifold.Diffeomorphism.slidingVerticalShear_fderiv_last`: local eventual
  equality to `id` vs. constant vertical derivative along the shrinking-and-sliding ridge.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., *Grad. Texts in Math.* **218**,
  Springer, 2012.
* M. W. Hirsch, *Differential Topology*, *Grad. Texts in Math.* **33**, Springer, 1976.
-/

public section
noncomputable section

open Set Topology unitInterval
open scoped ContinuousMap ContDiff

namespace PaperLib.Geometry.Manifold.Diffeomorphism

/-- Global $C^\infty$ inverse criterion on normed spaces: a bijection $e \colon E \simeq F$ that
is $C^\infty$ and has invertible Fréchet derivative at every point has a $C^\infty$ inverse. -/
theorem contDiff_symm_of_equiv_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ F) (he : ContDiff ℝ ∞ e)
    (hL : ∀ a, ∃ L : E ≃L[ℝ] F, HasFDerivAt e (L : E →L[ℝ] F) a) :
    ContDiff ℝ ∞ e.symm := by
  refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
  obtain ⟨L, hLa⟩ := hL (e.symm y)
  have hf := he.contDiffAt (x := e.symm y)
  have ha : e (e.symm y) = y := e.apply_symm_apply y
  have hinv := hf.to_localInverse hLa (by simp)
  rw [ha] at hinv
  have hpe : e.symm =ᶠ[𝓝 y] hf.localInverse hLa (by simp) := by
    filter_upwards [(hf.toOpenPartialHomeomorph e hLa (by simp)).open_target.mem_nhds
      (by simpa [ha] using hf.image_mem_toOpenPartialHomeomorph_target hLa (by simp))] with z hz
    exact e.symm_apply_eq.mpr ((hf.toOpenPartialHomeomorph e hLa (by simp)).right_inv hz).symm
  exact hinv.congr_of_eventuallyEq hpe

/-- Explicit continuous linear equivalence inverting a rank-one perturbation
$v \mapsto v + \ell(v) w$ whenever $1 + \ell(w) \ne 0$. -/
@[expose] def rankOnePerturbCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : E →L[ℝ] ℝ) (w : E) (hw : 1 + l w ≠ 0) : E ≃L[ℝ] E where
  toFun v := v + l v • w
  map_add' v₁ v₂ := by simp only [map_add, add_smul]; abel
  map_smul' c v := by simp only [map_smul, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]
  invFun u := u - (l u / (1 + l w)) • w
  left_inv v := by
    dsimp only
    have h : l (v + l v • w) / (1 + l w) = l v := by
      simp only [map_add, map_smul, smul_eq_mul]; field_simp [hw]
    rw [h, add_sub_cancel_right]
  right_inv u := by
    dsimp only
    have h : l (u - (l u / (1 + l w)) • w) = l u / (1 + l w) := by
      simp only [map_sub, map_smul, smul_eq_mul]; field_simp [hw]; ring
    rw [h, sub_add_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem rankOnePerturbCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : E →L[ℝ] ℝ) (w : E) (hw : 1 + l w ≠ 0) (v : E) :
    rankOnePerturbCLE l w hw v = v + l v • w := rfl

@[simp]
theorem rankOnePerturbCLE_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : E →L[ℝ] ℝ) (w : E) (hw : 1 + l w ≠ 0) (u : E) :
    (rankOnePerturbCLE l w hw).symm u = u - (l u / (1 + l w)) • w := rfl

/-- Smooth bump function on $\mathbb{R}$ supported in $[0, 1]$ with value $1$ at $1/2$. -/
def smoothBump1D (t : ℝ) : ℝ :=
  Real.smoothTransition (3 * t) * Real.smoothTransition (3 * (1 - t))

theorem contDiff_smoothBump1D : ContDiff ℝ ∞ smoothBump1D :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem smoothBump1D_nonneg (t : ℝ) : 0 ≤ smoothBump1D t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem smoothBump1D_le_one (t : ℝ) : smoothBump1D t ≤ 1 := by
  calc smoothBump1D t
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem smoothBump1D_eq_zero {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) : smoothBump1D t = 0 := by
  rcases ht with h | h
  · have hz : Real.smoothTransition (3 * t) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [smoothBump1D, hz]
  · have hz : Real.smoothTransition (3 * (1 - t)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [smoothBump1D, hz]

theorem smoothBump1D_half : smoothBump1D (1 / 2) = 1 := by
  have h1 : Real.smoothTransition (3 * (1 / 2 : ℝ)) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have h2 : Real.smoothTransition (3 * (1 - (1 / 2 : ℝ))) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  rw [smoothBump1D, h1, h2, mul_one]

theorem exists_deriv_smoothBump1D_ne_zero :
    ∃ u₀ ∈ Ioo (0 : ℝ) (1 / 2), deriv smoothBump1D u₀ ≠ 0 := by
  have hc : ContinuousOn smoothBump1D (Icc 0 (1 / 2)) :=
    contDiff_smoothBump1D.continuous.continuousOn
  have hd : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt smoothBump1D (deriv smoothBump1D x) x :=
    fun x _ ↦ (contDiff_smoothBump1D.differentiable (by simp) x).hasDerivAt
  obtain ⟨u₀, hu₀, hslope⟩ := exists_hasDerivAt_eq_slope smoothBump1D (deriv smoothBump1D)
    (by norm_num : (0 : ℝ) < 1 / 2) hc hd
  refine ⟨u₀, hu₀, fun hz ↦ ?_⟩
  rw [hz, smoothBump1D_half, smoothBump1D_eq_zero (Or.inl le_rfl)] at hslope
  norm_num at hslope

theorem exists_smoothBump1D_coeff :
    ∃ c : ℝ, 0 < c ∧ ∀ t, |c * deriv smoothBump1D t| ≤ 1 / 2 := by
  have hcont : Continuous (fun t ↦ |deriv smoothBump1D t|) :=
    (contDiff_smoothBump1D.continuous_deriv (by simp)).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hcont.continuousOn
  refine ⟨1 / (2 * (max M 0 + 1)), by positivity, fun t ↦ ?_⟩
  have hbd : |deriv smoothBump1D t| ≤ max M 0 := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact le_trans (hM ⟨t, ht, rfl⟩) (le_max_left M 0)
    · simp only [mem_Icc, not_and, not_le] at ht
      have hev : smoothBump1D =ᶠ[𝓝 t] 0 := by
        rcases lt_or_ge t 0 with h | h
        · filter_upwards [gt_mem_nhds h] with s hs; exact smoothBump1D_eq_zero (Or.inl hs.le)
        · filter_upwards [lt_mem_nhds (ht h)] with s hs; exact smoothBump1D_eq_zero (Or.inr hs.le)
      simp [hev.deriv_eq]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (max M 0 + 1)))]
  calc (1 / (2 * (max M 0 + 1))) * |deriv smoothBump1D t|
      ≤ (1 / (2 * (max M 0 + 1))) * max M 0 := by gcongr
    _ ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [le_max_right M 0]

/-- Smooth radial bump function on `EuclideanSpace ℝ (Fin d)` supported inside the unit ball
$\{\|y\|^2 < 1\}$ with value $1$ near $0$. -/
def smoothBumpDisc (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.smoothTransition (2 - 4 * ∑ i : Fin d, (y i) ^ 2)

theorem contDiff_smoothBumpDisc (d : ℕ) : ContDiff ℝ ∞ (smoothBumpDisc d) :=
  Real.smoothTransition.contDiff.comp <| contDiff_const.sub <| contDiff_const.mul <|
    ContDiff.sum fun i _ ↦
      (contDiff_piLp_apply (𝕜 := ℝ) 2 (E := fun _ : Fin d ↦ ℝ) (i := i)).pow 2

theorem smoothBumpDisc_nonneg {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ smoothBumpDisc d y := Real.smoothTransition.nonneg _

theorem smoothBumpDisc_le_one {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    smoothBumpDisc d y ≤ 1 := Real.smoothTransition.le_one _

theorem smoothBumpDisc_zero (d : ℕ) : smoothBumpDisc d 0 = 1 := by
  have h : (2 - 4 * ∑ i : Fin d, ((0 : EuclideanSpace ℝ (Fin d)) i) ^ 2) = 2 := by simp
  rw [smoothBumpDisc, h, Real.smoothTransition.one_of_one_le (by norm_num)]

theorem smoothBumpDisc_eq_zero {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : 1 ≤ ∑ i : Fin d, (y i) ^ 2) : smoothBumpDisc d y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem fderiv_smoothBumpDisc_zero (d : ℕ) : fderiv ℝ (smoothBumpDisc d) 0 = 0 := by
  have hev : smoothBumpDisc d =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin d))] fun _ ↦ 1 := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
        2 - 4 * ∑ i : Fin d, (y i) ^ 2) := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds
      (by simp : (1 : ℝ) < 2 - 4 * ∑ i : Fin d, ((0 : EuclideanSpace ℝ (Fin d)) i) ^ 2)] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  simp [hev.fderiv_eq]

theorem exists_smoothBumpDisc_coeff (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ y, ‖fderiv ℝ (smoothBumpDisc d) y‖ * c ≤ 1 / 2 := by
  have hcont : Continuous (fun y ↦ ‖fderiv ℝ (smoothBumpDisc d) y‖) :=
    ((contDiff_smoothBumpDisc d).continuous_fderiv (by simp)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).bddAbove_image
    hcont.continuousOn
  refine ⟨1 / (2 * (max M 0 + 1)), by positivity, fun y ↦ ?_⟩
  have hbd : ‖fderiv ℝ (smoothBumpDisc d) y‖ ≤ max M 0 := by
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    · exact le_trans (hM ⟨y, hy, rfl⟩) (le_max_left M 0)
    · have hnorm : 1 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hev : smoothBumpDisc d =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnorm] with z hz
        exact smoothBumpDisc_eq_zero (by rw [← EuclideanSpace.real_norm_sq_eq z]; nlinarith [hz.le])
      simp [hev.fderiv_eq]
  calc ‖fderiv ℝ (smoothBumpDisc d) y‖ * (1 / (2 * (max M 0 + 1)))
      ≤ max M 0 * (1 / (2 * (max M 0 + 1))) := by gcongr
    _ ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [le_max_right M 0]

theorem norm_basis_single {m : ℕ} (k : Fin m) :
    ‖(WithLp.toLp 2 (Pi.single k (1 : ℝ)) : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 (Pi.single k (1 : ℝ)) : EuclideanSpace ℝ (Fin m))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [Pi.single_apply]
  nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single k (1 : ℝ)) : EuclideanSpace ℝ (Fin m))]

/-- Global coordinate-shift diffeomorphism $x \mapsto x + g(x) e_k$ on
`EuclideanSpace ℝ (Fin m)` when $|\partial_k g| \le 1/2$ and $g$ vanishes for $|x_k| \ge R$. -/
def coordShiftDiffeo {m : ℕ} (k : Fin m) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (hg : ContDiff ℝ ∞ g)
    (hbound : ∀ x, |fderiv ℝ g x (WithLp.toLp 2 (Pi.single k 1))| ≤ 1 / 2)
    (hsupp : ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x k| → g x = 0) :
    EuclideanSpace ℝ (Fin m) ≃ EuclideanSpace ℝ (Fin m) :=
  let e : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single k 1)
  let T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun x ↦ x + g x • e
  have hslice_mono : ∀ x, StrictMono (fun t ↦ t + g (x + (t - x k) • e)) := fun x ↦ by
    refine strictMono_of_deriv_pos fun s ↦ ?_
    have hmap : HasFDerivAt (fun t : ℝ ↦ x + (t - x k) • e)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight e) s :=
      ((hasFDerivAt_id s).sub_const (x k)).smul_const e |>.const_add x
    have hg' := ((hg.differentiable (by simp) _).hasFDerivAt.comp s hmap).hasDerivAt
    have hcomp : HasDerivAt (fun t ↦ g (x + (t - x k) • e))
        (fderiv ℝ g (x + (s - x k) • e) e) s := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using hg'
    have hsum : HasDerivAt (fun t ↦ t + g (x + (t - x k) • e))
        (1 + fderiv ℝ g (x + (s - x k) • e) e) s := (hasDerivAt_id s).add hcomp
    rw [hsum.deriv]
    have hb := abs_le.mp (hbound (x + (s - x k) • e))
    linarith
  have hTbij : Function.Bijective T := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · have hcoord : ∀ j, j ≠ k → x₁ j = x₂ j := fun j hj ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) hx
        simpa [T, e, hj] using this
      have hkx : x₁ + (x₂ k - x₁ k) • e = x₂ := by
        ext j; by_cases hj : j = k <;> simp [e, hj, hcoord]
      have hk1 : x₁ k + g x₁ = x₂ k + g x₂ := by
        simpa [T, e] using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v k) hx
      have hinj := (hslice_mono x₁).injective (a₁ := x₁ k) (a₂ := x₂ k) (by simpa [hkx] using hk1)
      simpa [hinj] using hkx
    · rcases hsupp with ⟨R, _, hR⟩
      let lo := min (-R) (y k) - 1; let hi := max R (y k) + 1
      have hlo : g (y + (lo - y k) • e) = 0 := hR _ <| by
        have : (y + (lo - y k) • e) k = lo := by simp [e]
        rw [this, abs_of_neg (by linarith [min_le_left (-R) (y k)])]
        linarith [min_le_left (-R) (y k)]
      have hhi : g (y + (hi - y k) • e) = 0 := hR _ <| by
        have : (y + (hi - y k) • e) k = hi := by simp [e]
        rw [this, abs_of_pos (by linarith [le_max_left R (y k)])]
        linarith [le_max_left R (y k)]
      have hcont : Continuous (fun t ↦ t + g (y + (t - y k) • e)) :=
        continuous_id.add (hg.continuous.comp
          (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)))
      have hy_mem : y k ∈ Icc (lo + g (y + (lo - y k) • e)) (hi + g (y + (hi - y k) • e)) := by
        rw [hlo, hhi, add_zero, add_zero]
        exact ⟨by linarith [min_le_right (-R) (y k)], by linarith [le_max_right R (y k)]⟩
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc
        (by linarith [min_le_left (-R) (y k), le_max_left R (y k)]) hcont.continuousOn hy_mem
      refine ⟨y + (t - y k) • e, ?_⟩
      ext j; by_cases hj : j = k
      · subst hj; simpa [T, e] using ht
      · simp [T, e, hj]
  Equiv.ofBijective T hTbij

@[simp, grind =] theorem coordShiftDiffeo_apply {m : ℕ} (k : Fin m)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (hg : ContDiff ℝ ∞ g)
    (hbound : ∀ x, |fderiv ℝ g x (WithLp.toLp 2 (Pi.single k 1))| ≤ 1 / 2)
    (hsupp : ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x k| → g x = 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    coordShiftDiffeo k g hg hbound hsupp x = x + g x • WithLp.toLp 2 (Pi.single k 1) := by rfl

theorem contDiff_coordShiftDiffeo {m : ℕ} (k : Fin m) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (hg : ContDiff ℝ ∞ g)
    (hbound : ∀ x, |fderiv ℝ g x (WithLp.toLp 2 (Pi.single k 1))| ≤ 1 / 2)
    (hsupp : ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x k| → g x = 0) :
    ContDiff ℝ ∞ (coordShiftDiffeo k g hg hbound hsupp) := by
  have hfun : (coordShiftDiffeo k g hg hbound hsupp :
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      fun x ↦ x + g x • WithLp.toLp 2 (Pi.single k 1) := rfl
  rw [hfun]; exact contDiff_id.add (hg.smul contDiff_const)

theorem contDiff_coordShiftDiffeo_symm {m : ℕ} (k : Fin m) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (hg : ContDiff ℝ ∞ g)
    (hbound : ∀ x, |fderiv ℝ g x (WithLp.toLp 2 (Pi.single k 1))| ≤ 1 / 2)
    (hsupp : ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x k| → g x = 0) :
    ContDiff ℝ ∞ (coordShiftDiffeo k g hg hbound hsupp).symm := by
  let e : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single k 1)
  have hfun : (coordShiftDiffeo k g hg hbound hsupp :
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) = fun x ↦ x + g x • e := rfl
  refine contDiff_symm_of_equiv_hasFDerivAt _
    (contDiff_coordShiftDiffeo k g hg hbound hsupp) fun x ↦ ?_
  have hne : 1 + fderiv ℝ g x e ≠ 0 := by have := abs_le.mp (hbound x); linarith
  refine ⟨rankOnePerturbCLE (fderiv ℝ g x) e hne, ?_⟩
  have hderiv : HasFDerivAt (fun x ↦ x + g x • e)
      (ContinuousLinearMap.id ℝ _ + (fderiv ℝ g x).smulRight e) x :=
    (hasFDerivAt_id x).add ((hg.differentiable (by simp) _).hasFDerivAt.smul_const e)
  have hlin : (rankOnePerturbCLE (fderiv ℝ g x) e hne :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) =
      ContinuousLinearMap.id ℝ _ + (fderiv ℝ g x).smulRight e := by
    ext v j; simp [rankOnePerturbCLE, e]
  rw [hfun, hlin]; exact hderiv

private def finOneToReal : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := WithLp.toLp 2 fun _ ↦ u
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 _ 0
  continuous_invFun := (contDiff_piLp' (𝕜 := ℝ) (H := ℝ) (n := ∞) 2 fun _ ↦ contDiff_id).continuous

private lemma contDiff_finOne_toReal (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun u : ℝ ↦ (f (finOneToReal.symm u)) 0) :=
  finOneToReal.contDiff.comp (hf.comp finOneToReal.symm.contDiff)

private lemma deriv_pos_of_oneDim_diffeo (g ginv : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (hgi : ContDiff ℝ ∞ ginv)
    (hinv : ∀ u, ginv (g u) = u) (a : ℝ) (hfix : ∀ u ≤ a, g u = u) :
    ∀ u, 0 < deriv g u := by
  have hne : ∀ u, deriv g u ≠ 0 := fun u hz ↦ by
    have hc : HasDerivAt (fun v ↦ ginv (g v)) (deriv ginv (g u) * deriv g u) u := by
      change HasDerivAt (ginv ∘ g) _ u
      exact (hgi.differentiable (by simp) (g u)).hasDerivAt.comp u
        (hg.differentiable (by simp) u).hasDerivAt
    have hid : deriv (fun v ↦ ginv (g v)) u = 1 := by
      have hf : (fun v ↦ ginv (g v)) = id := funext hinv
      rw [hf]; exact deriv_id u
    rw [hc.deriv, hz, mul_zero] at hid
    exact one_ne_zero hid.symm
  have h1 : deriv g (a - 1) = 1 := by
    have hev : g =ᶠ[𝓝 (a - 1)] id := by
      filter_upwards [gt_mem_nhds (by linarith : a - 1 < a)] with u hu
      exact hfix u hu.le
    rw [hev.deriv_eq]; exact deriv_id (a - 1)
  intro u
  by_contra hle
  have hle' : deriv g u ≤ 0 := not_lt.mp hle
  have hc : Continuous (deriv g) := hg.continuous_deriv (by simp)
  rcases le_or_gt (a - 1) u with h | h
  · obtain ⟨w, _, hw⟩ := intermediate_value_Icc' h hc.continuousOn ⟨hle', by linarith⟩
    exact hne w hw
  · obtain ⟨w, _, hw⟩ := intermediate_value_Icc h.le hc.continuousOn ⟨hle', by linarith⟩
    exact hne w hw

private def oneDimAmbientEquiv (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x) :
    ℝ × ℝ ≃ ℝ × ℝ :=
  let g : ℝ → ℝ := fun u ↦ (f (finOneToReal.symm u)) 0
  let gi : ℝ → ℝ := fun v ↦ (f.symm (finOneToReal.symm v)) 0
  have hg : ContDiff ℝ ∞ g := contDiff_finOne_toReal f hf
  have hgi : ContDiff ℝ ∞ gi := contDiff_finOne_toReal f.symm hfi
  have hfixg : ∀ u, u ≤ a ∨ b ≤ u → g u = u := fun u hu ↦ by
    have hu' : (finOneToReal.symm u) 0 ≤ a ∨ b ≤ (finOneToReal.symm u) 0 := hu
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (hfix (finOneToReal.symm u) hu')
  have hpos : ∀ u, 0 < deriv g u :=
    deriv_pos_of_oneDim_diffeo g gi hg hgi (fun u ↦ by
      have : finOneToReal.symm (g u) = f (finOneToReal.symm u) := by
        ext i; fin_cases i; rfl
      dsimp only [gi]; rw [this, f.symm_apply_apply]; rfl) a (fun u hu ↦ hfixg u (Or.inl hu))
  let h : ℝ → ℝ → ℝ := fun s u ↦
    (1 - Real.smoothTransition s) * u + Real.smoothTransition s * g u
  have hh_mono : ∀ s, StrictMono (h s) := fun s ↦ by
    refine strictMono_of_deriv_pos fun u ↦ ?_
    have hd : HasDerivAt (h s) ((1 - Real.smoothTransition s) * 1 +
        Real.smoothTransition s * deriv g u) u :=
      ((hasDerivAt_id u).const_mul _).add
        ((hg.differentiable (by simp) u).hasDerivAt.const_mul _)
    rw [hd.deriv]
    have ht0 := Real.smoothTransition.nonneg s
    have ht1 := Real.smoothTransition.le_one s
    rcases eq_or_lt_of_le ht0 with hz | hp
    · rw [← hz]; norm_num
    · have : 0 ≤ 1 - Real.smoothTransition s := by linarith
      have hpg := hpos u
      nlinarith
  have hh_bij : ∀ s, Function.Bijective (h s) := fun s ↦ by
    refine ⟨(hh_mono s).injective, fun y ↦ ?_⟩
    let lo := min a y - 1; let hi := max b y + 1
    have hlo : h s lo = lo := by
      have := hfixg lo (Or.inl (by linarith [min_le_left a y]))
      simp only [h, this]; ring
    have hhi : h s hi = hi := by
      have := hfixg hi (Or.inr (by linarith [le_max_left b y]))
      simp only [h, this]; ring
    have hcont : Continuous (h s) :=
      (continuous_const.mul continuous_id).add (continuous_const.mul hg.continuous)
    have hy_mem : y ∈ Icc (h s lo) (h s hi) := by
      rw [hlo, hhi]; exact ⟨by linarith [min_le_right a y], by linarith [le_max_right b y]⟩
    obtain ⟨w, _, hw⟩ := intermediate_value_Icc
      (by linarith [min_le_left a y, le_max_left b y, hab]) hcont.continuousOn hy_mem
    exact ⟨w, hw⟩
  { toFun p := (p.1, h p.1 p.2)
    invFun q := (q.1, (Equiv.ofBijective (h q.1) (hh_bij q.1)).symm q.2)
    left_inv p := Prod.ext rfl ((Equiv.ofBijective (h p.1) (hh_bij p.1)).symm_apply_apply p.2)
    right_inv q := Prod.ext rfl ((Equiv.ofBijective (h q.1) (hh_bij q.1)).apply_symm_apply q.2) }

private lemma contDiff_oneDimAmbientEquiv (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b)
    (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x) :
    ContDiff ℝ ∞ (oneDimAmbientEquiv f hf hfi hab hfix) := by
  have hg : ContDiff ℝ ∞ (fun u : ℝ ↦ (f (finOneToReal.symm u)) 0) :=
    contDiff_finOne_toReal f hf
  refine contDiff_fst.prodMk ?_
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (1 - Real.smoothTransition p.1) * p.2) :=
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.smoothTransition p.1 *
      (f (finOneToReal.symm p.2)) 0) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul (hg.comp contDiff_snd)
  exact h1.add h2

private lemma contDiff_symm_oneDimAmbientEquiv
    (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x) :
    ContDiff ℝ ∞ (oneDimAmbientEquiv f hf hfi hab hfix).symm := by
  let g : ℝ → ℝ := fun u ↦ (f (finOneToReal.symm u)) 0
  let gi : ℝ → ℝ := fun v ↦ (f.symm (finOneToReal.symm v)) 0
  have hg : ContDiff ℝ ∞ g := contDiff_finOne_toReal f hf
  have hgi : ContDiff ℝ ∞ gi := contDiff_finOne_toReal f.symm hfi
  have hfixg : ∀ u, u ≤ a ∨ b ≤ u → g u = u := fun u hu ↦ by
    have hu' : (finOneToReal.symm u) 0 ≤ a ∨ b ≤ (finOneToReal.symm u) 0 := hu
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (hfix (finOneToReal.symm u) hu')
  have hpos : ∀ u, 0 < deriv g u :=
    deriv_pos_of_oneDim_diffeo g gi hg hgi (fun u ↦ by
      have : finOneToReal.symm (g u) = f (finOneToReal.symm u) := by
        ext i; fin_cases i; rfl
      dsimp only [gi]; rw [this, f.symm_apply_apply]; rfl) a (fun u hu ↦ hfixg u (Or.inl hu))
  refine contDiff_symm_of_equiv_hasFDerivAt _ (contDiff_oneDimAmbientEquiv f hf hfi hab hfix) ?_
  intro ⟨s, u⟩
  let a₁ : ℝ := deriv Real.smoothTransition s * (g u - u)
  let a₂ : ℝ := (1 - Real.smoothTransition s) + Real.smoothTransition s * deriv g u
  have ha₂ : a₂ ≠ 0 := by
    have ht0 := Real.smoothTransition.nonneg s
    have ht1 := Real.smoothTransition.le_one s
    have hpg := hpos u
    rcases eq_or_lt_of_le ht0 with hz | hp
    · simp [a₂, ← hz]
    · have : 0 ≤ 1 - Real.smoothTransition s := by linarith
      have : 0 < a₂ := by dsimp [a₂]; nlinarith
      exact this.ne'
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun v := (v.1, a₁ * v.1 + a₂ * v.2)
      map_add' v₁ v₂ := by
        apply Prod.ext
        · rfl
        · dsimp; ring
      map_smul' c v := by
        apply Prod.ext
        · rfl
        · dsimp; ring
      invFun w := (w.1, (w.2 - a₁ * w.1) / a₂)
      left_inv v := by
        apply Prod.ext
        · rfl
        · dsimp; field_simp [ha₂]; ring
      right_inv w := by
        apply Prod.ext
        · rfl
        · dsimp; field_simp [ha₂]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨L, ?_⟩
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, u))
  have h2_snd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, u))
  have hdτ : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by decide) s).hasDerivAt
  have hτ := hdτ.hasFDerivAt.comp (s, u) h1
  have hdg : HasDerivAt g (deriv g u) u :=
    (hg.differentiable (by simp) u).hasDerivAt
  have hg' := hdg.hasFDerivAt.comp (s, u) h2_snd
  have h2 := (((hasFDerivAt_const (1 : ℝ) (s, u)).sub hτ).mul h2_snd).add (hτ.mul hg')
  have hfun : (oneDimAmbientEquiv f hf hfi hab hfix : ℝ × ℝ → ℝ × ℝ) =
      fun p ↦ (p.1, (1 - Real.smoothTransition p.1) * p.2 + Real.smoothTransition p.1 * g p.2) :=
    rfl
  rw [hfun]
  refine (h1.prodMk h2).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨ds, du⟩
  apply Prod.ext
  · rfl
  · simp [L, a₁, a₂, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply]
    ring

/-- Convex-combination isotopy of a compactly supported smooth diffeomorphism of
`EuclideanSpace ℝ (Fin 1)` to the identity, smooth in all orders and continuous in the
compact-open $m$-jet topology for every $m \in \mathbb{N}$. -/
def oneDimCompactDiffFamily (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x)
    (t : I) : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1) where
  toFun x := finOneToReal.symm (oneDimAmbientEquiv f hf hfi hab hfix ((t : ℝ), finOneToReal x)).2
  invFun y :=
    finOneToReal.symm ((oneDimAmbientEquiv f hf hfi hab hfix).symm ((t : ℝ), finOneToReal y)).2
  left_inv x := by
    let E := oneDimAmbientEquiv f hf hfi hab hfix
    have h1 : (E ((t : ℝ), finOneToReal x)).1 = (t : ℝ) := rfl
    have heq : ((t : ℝ), (E ((t : ℝ), finOneToReal x)).2) = E ((t : ℝ), finOneToReal x) :=
      Prod.ext h1.symm rfl
    change finOneToReal.symm (E.symm ((t : ℝ), finOneToReal (finOneToReal.symm
      (E ((t : ℝ), finOneToReal x)).2))).2 = x
    rw [finOneToReal.apply_symm_apply, heq, E.symm_apply_apply, finOneToReal.symm_apply_apply]
  right_inv y := by
    let E := oneDimAmbientEquiv f hf hfi hab hfix
    have h1 : (E.symm ((t : ℝ), finOneToReal y)).1 = (t : ℝ) := rfl
    have heq : ((t : ℝ), (E.symm ((t : ℝ), finOneToReal y)).2) =
        E.symm ((t : ℝ), finOneToReal y) := Prod.ext h1.symm rfl
    change finOneToReal.symm (E ((t : ℝ), finOneToReal (finOneToReal.symm
      (E.symm ((t : ℝ), finOneToReal y)).2))).2 = y
    rw [finOneToReal.apply_symm_apply, heq, E.apply_symm_apply, finOneToReal.symm_apply_apply]

/-- Coordinatewise convex-combination formula for `oneDimCompactDiffFamily`. -/
theorem oneDimCompactDiffFamily_apply
    (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x)
    (t : I) (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    (oneDimCompactDiffFamily f hf hfi hab hfix t x) i =
      (1 - Real.smoothTransition (t : ℝ)) * x 0 +
        Real.smoothTransition (t : ℝ) * (f x) 0 := by
  have h : finOneToReal.symm (finOneToReal x) = x := finOneToReal.symm_apply_apply x
  change (finOneToReal.symm ((1 - Real.smoothTransition (t : ℝ)) * finOneToReal x +
    Real.smoothTransition (t : ℝ) * (f (finOneToReal.symm (finOneToReal x))) 0)) i = _
  rw [h]
  rfl

theorem oneDimCompactDiffFamily_zero
    (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x) :
    oneDimCompactDiffFamily f hf hfi hab hfix 0 = Equiv.refl _ := by
  ext x i
  rw [oneDimCompactDiffFamily_apply]
  have hz : Real.smoothTransition ((0 : I) : ℝ) = 0 :=
    Real.smoothTransition.zero_of_nonpos le_rfl
  rw [hz]
  fin_cases i
  simp

theorem oneDimCompactDiffFamily_one
    (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x) :
    oneDimCompactDiffFamily f hf hfi hab hfix 1 = f := by
  ext x i
  rw [oneDimCompactDiffFamily_apply]
  have h1 : Real.smoothTransition ((1 : I) : ℝ) = 1 :=
    Real.smoothTransition.one_of_one_le le_rfl
  rw [h1]
  fin_cases i
  simp

theorem oneDimCompactDiffFamily_fixes
    (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x)
    (t : I) {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≤ a ∨ b ≤ x 0) :
    oneDimCompactDiffFamily f hf hfi hab hfix t x = x := by
  ext i
  rw [oneDimCompactDiffFamily_apply, hfix x hx]
  fin_cases i
  simp; ring

theorem contDiff_oneDimCompactDiffFamily
    (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x)
    (t : I) :
    ContDiff ℝ ∞ (oneDimCompactDiffFamily f hf hfi hab hfix t) := by
  have hamb := contDiff_oneDimAmbientEquiv f hf hfi hab hfix
  exact finOneToReal.symm.contDiff.comp (contDiff_snd.comp (hamb.comp
    (contDiff_const.prodMk finOneToReal.contDiff)))

theorem contDiff_symm_oneDimCompactDiffFamily
    (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x)
    (t : I) :
    ContDiff ℝ ∞ (oneDimCompactDiffFamily f hf hfi hab hfix t).symm := by
  have hamb := contDiff_symm_oneDimAmbientEquiv f hf hfi hab hfix
  exact finOneToReal.symm.contDiff.comp (contDiff_snd.comp (hamb.comp
    (contDiff_const.prodMk finOneToReal.contDiff)))

theorem continuous_oneDimCompactDiffFamily
    (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x) :
    Continuous (fun t : I ↦
      (⟨oneDimCompactDiffFamily f hf hfi hab hfix t,
        (contDiff_oneDimCompactDiffFamily f hf hfi hab hfix t).continuous⟩ :
        C(EuclideanSpace ℝ (Fin 1), EuclideanSpace ℝ (Fin 1)))) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hamb := (contDiff_oneDimAmbientEquiv f hf hfi hab hfix).continuous
  exact finOneToReal.symm.continuous.comp (continuous_snd.comp (hamb.comp
    (continuous_subtype_val.prodMap finOneToReal.continuous)))

theorem continuous_symm_oneDimCompactDiffFamily
    (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x) :
    Continuous (fun t : I ↦
      (⟨(oneDimCompactDiffFamily f hf hfi hab hfix t).symm,
        (contDiff_symm_oneDimCompactDiffFamily f hf hfi hab hfix t).continuous⟩ :
        C(EuclideanSpace ℝ (Fin 1), EuclideanSpace ℝ (Fin 1)))) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hamb := (contDiff_symm_oneDimAmbientEquiv f hf hfi hab hfix).continuous
  exact finOneToReal.symm.continuous.comp (continuous_snd.comp (hamb.comp
    (continuous_subtype_val.prodMap finOneToReal.continuous)))

private lemma continuous_jet_of_ambient {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 1)}
    (hG : ContDiff ℝ ∞ G) (m : ℕ) :
    Continuous (fun p : I × EuclideanSpace ℝ (Fin 1) ↦
      iteratedFDeriv ℝ m (fun z ↦ G ((p.1 : ℝ), finOneToReal z)) p.2) := by
  let ι : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).comp finOneToReal.toContinuousLinearMap
  have hformula : ∀ (s : ℝ) (z : EuclideanSpace ℝ (Fin 1)),
      iteratedFDeriv ℝ m (fun w ↦ G (s, finOneToReal w)) z =
        (iteratedFDeriv ℝ m G (s, finOneToReal z)).compContinuousLinearMap (fun _ ↦ ι) := by
    intro s z
    have hfun : (fun w ↦ G (s, finOneToReal w)) = (fun q ↦ G (q + (s, 0))) ∘ ι := by
      funext w; simp [ι, finOneToReal]
    have hshift : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ G (q + (s, 0))) :=
      hG.comp (contDiff_id.add contDiff_const)
    rw [hfun, ι.iteratedFDeriv_comp_right hshift z (mod_cast le_top),
      iteratedFDeriv_comp_add_right m (s, (0 : ℝ)) (ι z)]
    have hpt : ι z + (s, (0 : ℝ)) = (s, finOneToReal z) := by ext <;> simp [ι]
    rw [hpt]
  have hc : Continuous (fun p : I × EuclideanSpace ℝ (Fin 1) ↦
      (iteratedFDeriv ℝ m G ((p.1 : ℝ), finOneToReal p.2)).compContinuousLinearMap
        (fun _ ↦ ι)) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m ↦ ι)).continuous.comp
      ((hG.continuous_iteratedFDeriv (mod_cast le_top)).comp
        (continuous_subtype_val.prodMap finOneToReal.continuous))
  exact hc.congr fun ⟨t, z⟩ ↦ (hformula (t : ℝ) z).symm

theorem continuous_iteratedFDeriv_oneDimCompactDiffFamily
    (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x)
    (m : ℕ) :
    Continuous (fun t : I ↦
      (⟨iteratedFDeriv ℝ m (oneDimCompactDiffFamily f hf hfi hab hfix t),
        (contDiff_oneDimCompactDiffFamily f hf hfi hab hfix t).continuous_iteratedFDeriv
          (mod_cast le_top)⟩ :
        C(EuclideanSpace ℝ (Fin 1),
          ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 1))))) := by
  let G : ℝ × ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ finOneToReal.symm (oneDimAmbientEquiv f hf hfi hab hfix p).2
  have hG : ContDiff ℝ ∞ G :=
    finOneToReal.symm.contDiff.comp
      (contDiff_snd.comp (contDiff_oneDimAmbientEquiv f hf hfi hab hfix))
  exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_jet_of_ambient hG m)

theorem continuous_iteratedFDeriv_symm_oneDimCompactDiffFamily
    (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x)
    (m : ℕ) :
    Continuous (fun t : I ↦
      (⟨iteratedFDeriv ℝ m (oneDimCompactDiffFamily f hf hfi hab hfix t).symm,
        (contDiff_symm_oneDimCompactDiffFamily f hf hfi hab hfix t).continuous_iteratedFDeriv
          (mod_cast le_top)⟩ :
        C(EuclideanSpace ℝ (Fin 1),
          ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 1))))) := by
  let G : ℝ × ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ finOneToReal.symm ((oneDimAmbientEquiv f hf hfi hab hfix).symm p).2
  have hG : ContDiff ℝ ∞ G :=
    finOneToReal.symm.contDiff.comp
      (contDiff_snd.comp (contDiff_symm_oneDimAmbientEquiv f hf hfi hab hfix))
  exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_jet_of_ambient hG m)

/-- Joint Fréchet $C^\infty$-jet continuity of `oneDimCompactDiffFamily` into the compact-open
$C^0$ and all-order $m$-jet spaces. -/
theorem continuous_oneDimCompactDiffFamily_jet
    (f : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a b : ℝ} (hab : a < b) (hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ a ∨ b ≤ x 0 → f x = x) :
    Continuous (fun t : I ↦
      ((({ toFun := oneDimCompactDiffFamily f hf hfi hab hfix t
           continuous_toFun :=
             (contDiff_oneDimCompactDiffFamily f hf hfi hab hfix t).continuous } :
          C(EuclideanSpace ℝ (Fin 1), EuclideanSpace ℝ (Fin 1))),
        ({ toFun := (oneDimCompactDiffFamily f hf hfi hab hfix t).symm
           continuous_toFun :=
             (contDiff_symm_oneDimCompactDiffFamily f hf hfi hab hfix t).continuous } :
          C(EuclideanSpace ℝ (Fin 1), EuclideanSpace ℝ (Fin 1)))),
       fun m : ℕ ↦
        (({ toFun := iteratedFDeriv ℝ m (oneDimCompactDiffFamily f hf hfi hab hfix t)
            continuous_toFun :=
              (contDiff_oneDimCompactDiffFamily f hf hfi hab hfix t).continuous_iteratedFDeriv
                (mod_cast le_top) } :
          C(EuclideanSpace ℝ (Fin 1),
            ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 1))
              (EuclideanSpace ℝ (Fin 1)))),
         ({ toFun := iteratedFDeriv ℝ m (oneDimCompactDiffFamily f hf hfi hab hfix t).symm
            continuous_toFun :=
              (contDiff_symm_oneDimCompactDiffFamily f hf hfi hab hfix t).continuous_iteratedFDeriv
                (mod_cast le_top) } :
          C(EuclideanSpace ℝ (Fin 1),
            ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 1))
              (EuclideanSpace ℝ (Fin 1))))))) :=
  ((continuous_oneDimCompactDiffFamily f hf hfi hab hfix).prodMk
    (continuous_symm_oneDimCompactDiffFamily f hf hfi hab hfix)).prodMk <|
    continuous_pi fun m ↦
      (continuous_iteratedFDeriv_oneDimCompactDiffFamily f hf hfi hab hfix m).prodMk
        (continuous_iteratedFDeriv_symm_oneDimCompactDiffFamily f hf hfi hab hfix m)

/-- General compact-open convergence obstruction: if a family `F : α → C(E, Y)` maps a compact
set `K ⊆ E` into an open set `U ⊆ Y` at the limit `F₀`, yet eventually along a nontrivial filter
`l` each `F a` sends some point of `K` outside `U`, then `F` does not converge to `F₀` in
`C(E, Y)`. -/
theorem not_tendsto_compactOpen_of_not_mapsTo {α E Y : Type*}
    [TopologicalSpace E] [TopologicalSpace Y] {l : Filter α} [Filter.NeBot l]
    {F : α → C(E, Y)} {F₀ : C(E, Y)} {K : Set E} (hK : IsCompact K)
    {U : Set Y} (hU : IsOpen U) (hF₀ : MapsTo F₀ K U)
    (hbad : ∀ᶠ a in l, ∃ x ∈ K, F a x ∉ U) :
    ¬ Filter.Tendsto F l (𝓝 F₀) := by
  intro htend
  have hev : ∀ᶠ a in l, MapsTo (F a) K U :=
    htend.eventually (ContinuousMap.eventually_mapsTo hK hU hF₀)
  obtain ⟨a, haU, x, hxK, hxU⟩ := (hev.and hbad).exists
  exact hxU (haU hxK)

/-- Compact-open 1-jet obstruction: a family `F t` whose 1-jet deviates by constant norm
$\varepsilon > 0$ along a bounded sequence $p(t) \in \overline{B}(0, R)$ fails to converge to `F₀`
in `C(E, E [×1]→L[ℝ] E)` as $t \to 0^+$. -/
theorem not_tendsto_jetOne_of_ridge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (F : ℝ → C(E, ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ E) E))
    (F₀ : C(E, ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ E) E))
    (R ε : ℝ) (hε : 0 < ε) (v w : E)
    (hF₀ : ∀ x ∈ Metric.closedBall (0 : E) R, F₀ x (fun _ ↦ v) = w)
    (p : ℝ → E) (hp : ∀ t ∈ Ioc (0 : ℝ) 1, p t ∈ Metric.closedBall (0 : E) R)
    (hdiff : ∀ t ∈ Ioc (0 : ℝ) 1, ‖F t (p t) (fun _ ↦ v) - w‖ = ε) :
    ¬ Filter.Tendsto F (𝓝[>] 0) (𝓝 F₀) := by
  let U : Set (ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ E) E) :=
    {T | ‖T (fun _ ↦ v) - w‖ < ε / 2}
  have hUopen : IsOpen U := isOpen_lt
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) E (fun _ ↦ v)).continuous.sub
      continuous_const).norm continuous_const
  refine not_tendsto_compactOpen_of_not_mapsTo (isCompact_closedBall (0 : E) R) hUopen
    (fun x hx ↦ by simp [U, hF₀ x hx, hε]) ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  refine ⟨p t, hp t ht, fun hlt ↦ ?_⟩
  simp only [U, Set.mem_ofPred_eq, hdiff t ht] at hlt
  linarith

private def discBumpFn (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (exists_smoothBumpDisc_coeff d).choose * smoothBumpDisc d y

private lemma contDiff_discBumpFn (d : ℕ) : ContDiff ℝ ∞ (discBumpFn d) :=
  contDiff_const.mul (contDiff_smoothBumpDisc d)

private lemma discBumpFn_bound (d : ℕ) (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ (discBumpFn d) x (WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1))| ≤ 1 / 2 := by
  let k₀ : Fin d := ⟨0, hd⟩
  have hc := (exists_smoothBumpDisc_coeff d).choose_spec
  have hf := fderiv_const_mul ((contDiff_smoothBumpDisc d).differentiable (by simp) x)
    (exists_smoothBumpDisc_coeff d).choose
  change |fderiv ℝ (fun y ↦ _ * smoothBumpDisc d y) x _| ≤ 1 / 2
  rw [hf, smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc.1, ← Real.norm_eq_abs]
  have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ (smoothBumpDisc d) x)
    (WithLp.toLp 2 (Pi.single k₀ 1))
  rw [norm_basis_single k₀, mul_one] at hle
  nlinarith [hc.2 x]

private lemma discBumpFn_supp (d : ℕ) (hd : 1 ≤ d) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x ⟨0, hd⟩| → discBumpFn d x = 0 := by
  let k₀ : Fin d := ⟨0, hd⟩
  refine ⟨1, one_pos, fun x hx ↦ ?_⟩
  have h1 : 1 ≤ (x k₀) ^ 2 := by nlinarith [abs_nonneg (x k₀), sq_abs (x k₀)]
  simp [discBumpFn, smoothBumpDisc_eq_zero (h1.trans (Finset.single_le_sum
    (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ k₀)))]

/-- Nontrivial compactly supported coordinate-shift diffeomorphism of `EuclideanSpace ℝ (Fin d)`
fixing the exterior $\{\|x\| \ge 1\}$. -/
def discRadialBumpShift (d : ℕ) (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d) :=
  coordShiftDiffeo ⟨0, hd⟩ (discBumpFn d) (contDiff_discBumpFn d)
    (discBumpFn_bound d hd) (discBumpFn_supp d hd)

theorem discRadialBumpShift_apply (d : ℕ) (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    discRadialBumpShift d hd x =
      x + ((exists_smoothBumpDisc_coeff d).choose * smoothBumpDisc d x) •
        WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1) := by
  rfl

theorem contDiff_discRadialBumpShift (d : ℕ) (hd : 1 ≤ d) :
    ContDiff ℝ ∞ (discRadialBumpShift d hd) :=
  contDiff_coordShiftDiffeo ⟨0, hd⟩ (discBumpFn d) (contDiff_discBumpFn d)
    (discBumpFn_bound d hd) (discBumpFn_supp d hd)

theorem contDiff_symm_discRadialBumpShift (d : ℕ) (hd : 1 ≤ d) :
    ContDiff ℝ ∞ (discRadialBumpShift d hd).symm :=
  contDiff_coordShiftDiffeo_symm ⟨0, hd⟩ (discBumpFn d) (contDiff_discBumpFn d)
    (discBumpFn_bound d hd) (discBumpFn_supp d hd)

theorem discRadialBumpShift_fixes (d : ℕ) (hd : 1 ≤ d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 1 ≤ ‖x‖) : discRadialBumpShift d hd x = x := by
  have hsq : 1 ≤ ∑ i : Fin d, (x i) ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq x]; nlinarith [norm_nonneg x]
  change x + discBumpFn d x • WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1) = x
  simp [discBumpFn, smoothBumpDisc_eq_zero hsq]

theorem discRadialBumpShift_zero_ne (d : ℕ) (hd : 1 ≤ d) :
    discRadialBumpShift d hd 0 ≠ 0 := by
  intro h
  have h0 : (discRadialBumpShift d hd 0) ⟨0, hd⟩ = (exists_smoothBumpDisc_coeff d).choose := by
    let k₀ : Fin d := ⟨0, hd⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single k₀ 1)
    change ((0 : EuclideanSpace ℝ (Fin d)) + discBumpFn d 0 • e₀) k₀ = _
    simp [discBumpFn, smoothBumpDisc_zero, e₀, k₀]
  have heq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
  rw [h0] at heq
  exact (exists_smoothBumpDisc_coeff d).choose_spec.1.ne' heq

theorem discRadialBumpShift_deriv_ne (d : ℕ) (hd : 1 ≤ d) :
    ∃ s₀ ∈ Ioo (0 : ℝ) 1,
      fderiv ℝ (discRadialBumpShift d hd)
        (s₀ • WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)) (WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)) ≠
        WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1) := by
  let k₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single k₀ 1)
  let ψ : ℝ → ℝ := fun s ↦ (discRadialBumpShift d hd (s • e₀) - s • e₀) k₀
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := ((PiLp.continuous_apply 2 _ k₀).comp
    (((contDiff_discRadialBumpShift d hd).continuous.comp (continuous_id.smul continuous_const)).sub
      (continuous_id.smul continuous_const))).continuousOn
  let pr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    { toFun x := x k₀
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := PiLp.continuous_apply 2 _ k₀ }
  have hψ_diff : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ
      ((fderiv ℝ (discRadialBumpShift d hd) (s • e₀) e₀ - e₀) k₀) s := fun s _ ↦ by
    have hm : HasFDerivAt (fun t : ℝ ↦ t • e₀) ((1 : ℝ →L[ℝ] ℝ).smulRight e₀) s :=
      (hasFDerivAt_id s).smul_const e₀
    have hsub := (((contDiff_discRadialBumpShift d hd).differentiable
      (by simp) _).hasFDerivAt.comp s hm).sub hm
    have hc := (pr.hasFDerivAt.comp s hsub).hasDerivAt
    change HasDerivAt (fun t ↦ pr (discRadialBumpShift d hd (t • e₀) - t • e₀))
      (pr (fderiv ℝ (discRadialBumpShift d hd) (s • e₀) e₀ - e₀)) s
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, Pi.sub_apply] using hc
  obtain ⟨s₀, hs₀, hsl⟩ := exists_hasDerivAt_eq_slope ψ
    (fun s ↦ (fderiv ℝ (discRadialBumpShift d hd) (s • e₀) e₀ - e₀) k₀) one_pos hψ_cont hψ_diff
  refine ⟨s₀, hs₀, fun heq ↦ ?_⟩
  have h1 : ψ 1 = 0 := by
    have hnorm : 1 ≤ ‖e₀‖ := by rw [norm_basis_single k₀]
    simp [ψ, discRadialBumpShift_fixes d hd hnorm]
  have h0v : ψ 0 = (exists_smoothBumpDisc_coeff d).choose := by
    have hp : (discRadialBumpShift d hd 0) k₀ = (exists_smoothBumpDisc_coeff d).choose := by
      change ((0 : EuclideanSpace ℝ (Fin d)) + discBumpFn d 0 • e₀) k₀ = _
      simp [discBumpFn, smoothBumpDisc_zero, e₀, k₀]
    simp [ψ, hp]
  rw [heq, sub_self, PiLp.zero_apply] at hsl
  have hc := (exists_smoothBumpDisc_coeff d).choose_spec.1
  rw [h1, h0v] at hsl
  linarith

/-- Orthogonal projection `EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)` forgetting
the last coordinate. -/
def shearSliceProj (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ x i.castSucc

@[simp]
theorem shearSliceProj_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    shearSliceProj d x i = x i.castSucc := by
  rfl

theorem contDiff_shearSliceProj (d : ℕ) : ContDiff ℝ ∞ (shearSliceProj d) :=
  contDiff_piLp' 2 fun i ↦
    contDiff_piLp_apply 2 (E := fun _ : Fin (d + 1) ↦ ℝ) (i := i.castSucc)

private lemma shearSliceProj_add_last (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) (s : ℝ) :
    shearSliceProj d (x + s • WithLp.toLp 2 (Pi.single (Fin.last d) 1)) = shearSliceProj d x := by
  ext i
  simp [shearSliceProj, Fin.castSucc_ne_last]

private lemma shear_fderiv_last {d : ℕ} (c : ℝ) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (hβ : ContDiff ℝ ∞ β) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    fderiv ℝ (fun z ↦ c * β (shearSliceProj d z) * smoothBump1D (z (Fin.last d))) x
        (WithLp.toLp 2 (Pi.single (Fin.last d) 1)) =
      c * β (shearSliceProj d x) * deriv smoothBump1D (x (Fin.last d)) := by
  let e : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Pi.single (Fin.last d) 1)
  let g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun z ↦ c * β (shearSliceProj d z) * smoothBump1D (z (Fin.last d))
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (hβ.comp (contDiff_shearSliceProj d))).mul
      (contDiff_smoothBump1D.comp
        (contDiff_piLp_apply (𝕜 := ℝ) 2 (E := fun _ : Fin (d + 1) ↦ ℝ) (i := Fin.last d)))
  have hmap : HasFDerivAt (fun s : ℝ ↦ x + s • e)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight e) 0 := by
    simpa using ((hasFDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hd1 : HasDerivAt (fun s : ℝ ↦ g (x + s • e)) (fderiv ℝ g x e) 0 := by
    have hg' := ((hg.differentiable (by simp) (x + (0 : ℝ) • e)).hasFDerivAt.comp
      (0 : ℝ) hmap).hasDerivAt
    simpa only [Function.comp_def, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using hg'
  have hfun : (fun s : ℝ ↦ g (x + s • e)) =
      fun s ↦ (c * β (shearSliceProj d x)) * smoothBump1D (x (Fin.last d) + s) := by
    funext s
    change c * β (shearSliceProj d (x + s • e)) * smoothBump1D ((x + s • e) (Fin.last d)) = _
    rw [shearSliceProj_add_last d x s]
    simp [e]
  have hd_shift : HasDerivAt (fun s : ℝ ↦ smoothBump1D (x (Fin.last d) + s))
      (deriv smoothBump1D (x (Fin.last d))) 0 := by
    have hcomp := ((contDiff_smoothBump1D.differentiable (by simp)
      (x (Fin.last d) + 0)).hasDerivAt).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add (x (Fin.last d)))
    simpa only [Function.comp_def, add_zero, mul_one] using hcomp
  have hd2 : HasDerivAt (fun s : ℝ ↦ g (x + s • e))
      (c * β (shearSliceProj d x) * deriv smoothBump1D (x (Fin.last d))) 0 := by
    rw [hfun]
    exact hd_shift.const_mul (c * β (shearSliceProj d x))
  exact hd1.unique hd2

private lemma verticalShear_bound {d : ℕ} (c : ℝ) (hc : ∀ u, |c * deriv smoothBump1D u| ≤ 1 / 2)
    (β : EuclideanSpace ℝ (Fin d) → ℝ) (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    |fderiv ℝ (fun z ↦ c * β (shearSliceProj d z) * smoothBump1D (z (Fin.last d))) x
        (WithLp.toLp 2 (Pi.single (Fin.last d) 1))| ≤ 1 / 2 := by
  rw [shear_fderiv_last c β hβ x]
  have hrw : c * β (shearSliceProj d x) * deriv smoothBump1D (x (Fin.last d)) =
      β (shearSliceProj d x) * (c * deriv smoothBump1D (x (Fin.last d))) := by ring
  rw [hrw, abs_mul, abs_of_nonneg (hβ01 _).1]
  calc β (shearSliceProj d x) * |c * deriv smoothBump1D (x (Fin.last d))|
      ≤ 1 * (1 / 2) :=
        mul_le_mul (hβ01 _).2 (hc _) (abs_nonneg _) zero_le_one
    _ = 1 / 2 := one_mul _

private lemma verticalShear_supp {d : ℕ} (c : ℝ) (β : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ R : ℝ, 0 < R ∧
      ∀ x, R ≤ |x (Fin.last d)| → c * β (shearSliceProj d x) * smoothBump1D (x (Fin.last d)) = 0 :=
  ⟨1, one_pos, fun x hx ↦ by
    have h0 : smoothBump1D (x (Fin.last d)) = 0 := by
      rcases le_abs.mp hx with h | h
      · exact smoothBump1D_eq_zero (Or.inr h)
      · exact smoothBump1D_eq_zero (Or.inl (by linarith))
    simp [h0]⟩

/-- Vertical shear diffeomorphism $(y, u) \mapsto (y, u + c \beta(y) b(u))$ on
`EuclideanSpace ℝ (Fin (d + 1))` supported in $\{0 \le u \le 1\}$. -/
def verticalShearDiffeo (d : ℕ) (c : ℝ) (hc : ∀ u, |c * deriv smoothBump1D u| ≤ 1 / 2)
    (β : EuclideanSpace ℝ (Fin d) → ℝ) (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ EuclideanSpace ℝ (Fin (d + 1)) :=
  coordShiftDiffeo (Fin.last d)
    (fun z ↦ c * β (shearSliceProj d z) * smoothBump1D (z (Fin.last d)))
    ((contDiff_const.mul (hβ.comp (contDiff_shearSliceProj d))).mul
      (contDiff_smoothBump1D.comp
        (contDiff_piLp_apply (𝕜 := ℝ) 2 (E := fun _ : Fin (d + 1) ↦ ℝ) (i := Fin.last d))))
    (verticalShear_bound c hc β hβ hβ01) (verticalShear_supp c β)

theorem verticalShearDiffeo_apply (d : ℕ) (c : ℝ)
    (hc : ∀ u, |c * deriv smoothBump1D u| ≤ 1 / 2)
    (β : EuclideanSpace ℝ (Fin d) → ℝ) (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    verticalShearDiffeo d c hc β hβ hβ01 x =
      x + (c * β (shearSliceProj d x) * smoothBump1D (x (Fin.last d))) •
        WithLp.toLp 2 (Pi.single (Fin.last d) 1) := by
  rfl

theorem contDiff_verticalShearDiffeo (d : ℕ) (c : ℝ)
    (hc : ∀ u, |c * deriv smoothBump1D u| ≤ 1 / 2)
    (β : EuclideanSpace ℝ (Fin d) → ℝ) (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1) :
    ContDiff ℝ ∞ (verticalShearDiffeo d c hc β hβ hβ01) :=
  contDiff_coordShiftDiffeo (Fin.last d) _ _ _ _

theorem contDiff_symm_verticalShearDiffeo (d : ℕ) (c : ℝ)
    (hc : ∀ u, |c * deriv smoothBump1D u| ≤ 1 / 2)
    (β : EuclideanSpace ℝ (Fin d) → ℝ) (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1) :
    ContDiff ℝ ∞ (verticalShearDiffeo d c hc β hβ hβ01).symm :=
  contDiff_coordShiftDiffeo_symm (Fin.last d) _ _ _ _

theorem verticalShearDiffeo_fixes (d : ℕ) (c : ℝ)
    (hc : ∀ u, |c * deriv smoothBump1D u| ≤ 1 / 2)
    (β : EuclideanSpace ℝ (Fin d) → ℝ) (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1)
    {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x (Fin.last d) ≤ 0 ∨ 1 ≤ x (Fin.last d) ∨ β (shearSliceProj d x) = 0) :
    verticalShearDiffeo d c hc β hβ hβ01 x = x := by
  rw [verticalShearDiffeo_apply]
  rcases hx with h | h | h
  · simp [smoothBump1D_eq_zero (Or.inl h)]
  · simp [smoothBump1D_eq_zero (Or.inr h)]
  · simp [h]

theorem shearSliceProj_verticalShearDiffeo (d : ℕ) (c : ℝ)
    (hc : ∀ u, |c * deriv smoothBump1D u| ≤ 1 / 2)
    (β : EuclideanSpace ℝ (Fin d) → ℝ) (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    shearSliceProj d (verticalShearDiffeo d c hc β hβ hβ01 x) = shearSliceProj d x := by
  rw [verticalShearDiffeo_apply]
  exact shearSliceProj_add_last d x _

theorem shearSliceProj_verticalShearDiffeo_symm (d : ℕ) (c : ℝ)
    (hc : ∀ u, |c * deriv smoothBump1D u| ≤ 1 / 2)
    (β : EuclideanSpace ℝ (Fin d) → ℝ) (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    shearSliceProj d ((verticalShearDiffeo d c hc β hβ hβ01).symm x) = shearSliceProj d x := by
  have h := shearSliceProj_verticalShearDiffeo d c hc β hβ hβ01
    ((verticalShearDiffeo d c hc β hβ hβ01).symm x)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem fderiv_verticalShearDiffeo_last (d : ℕ) (c : ℝ)
    (hc : ∀ u, |c * deriv smoothBump1D u| ≤ 1 / 2)
    (β : EuclideanSpace ℝ (Fin d) → ℝ) (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    fderiv ℝ (verticalShearDiffeo d c hc β hβ hβ01) x
        (WithLp.toLp 2 (Pi.single (Fin.last d) 1)) =
      WithLp.toLp 2 (Pi.single (Fin.last d) 1) +
        (c * β (shearSliceProj d x) * deriv smoothBump1D (x (Fin.last d))) •
          WithLp.toLp 2 (Pi.single (Fin.last d) 1) := by
  let e : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Pi.single (Fin.last d) 1)
  let g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun z ↦ c * β (shearSliceProj d z) * smoothBump1D (z (Fin.last d))
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (hβ.comp (contDiff_shearSliceProj d))).mul
      (contDiff_smoothBump1D.comp
        (contDiff_piLp_apply (𝕜 := ℝ) 2 (E := fun _ : Fin (d + 1) ↦ ℝ) (i := Fin.last d)))
  have hfun : (verticalShearDiffeo d c hc β hβ hβ01 :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) =
      fun z ↦ z + g z • e := by rfl
  have hd : HasFDerivAt (fun z ↦ z + g z • e)
      (ContinuousLinearMap.id ℝ _ + (fderiv ℝ g x).smulRight e) x :=
    (hasFDerivAt_id x).add ((hg.differentiable (by simp) x).hasFDerivAt.smul_const e)
  rw [hfun, hd.fderiv, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply]
  change e + (fderiv ℝ g x e) • e = _
  rw [show fderiv ℝ g x e = c * β (shearSliceProj d x) * deriv smoothBump1D (x (Fin.last d))
    from shear_fderiv_last c β hβ x]

/-- Rescaled diffeomorphism $x \mapsto t \, e(t^{-1} x)$ on a real normed space for $t \ne 0$. -/
def alexanderRescaleEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ E) (t : ℝ) (ht : t ≠ 0) : E ≃ E where
  toFun x := t • e (t⁻¹ • x)
  invFun x := t • e.symm (t⁻¹ • x)
  left_inv x := by simp [ht]
  right_inv x := by simp [ht]

@[simp]
theorem alexanderRescaleEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ E) (t : ℝ) (ht : t ≠ 0) (x : E) :
    alexanderRescaleEquiv e t ht x = t • e (t⁻¹ • x) := by
  rfl

theorem contDiff_alexanderRescaleEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : E ≃ E} (he : ContDiff ℝ ∞ e) {t : ℝ} (ht : t ≠ 0) :
    ContDiff ℝ ∞ (alexanderRescaleEquiv e t ht) :=
  contDiff_const.smul (he.comp (contDiff_const.smul contDiff_id))

theorem contDiff_symm_alexanderRescaleEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : E ≃ E} (hei : ContDiff ℝ ∞ e.symm) {t : ℝ} (ht : t ≠ 0) :
    ContDiff ℝ ∞ (alexanderRescaleEquiv e t ht).symm :=
  contDiff_const.smul (hei.comp (contDiff_const.smul contDiff_id))

theorem fderiv_alexanderRescaleEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : E ≃ E} (he : ContDiff ℝ ∞ e) {t : ℝ} (ht : t ≠ 0) (y v : E) :
    fderiv ℝ (alexanderRescaleEquiv e t ht) (t • y) v = fderiv ℝ e y v := by
  have hd : HasFDerivAt (alexanderRescaleEquiv e t ht)
      (t • ((fderiv ℝ e (t⁻¹ • (t • y))).comp (t⁻¹ • ContinuousLinearMap.id ℝ E))) (t • y) := by
    have h1 := ((he.differentiable (by simp) _).hasFDerivAt).comp (t • y)
      ((hasFDerivAt_id (t • y)).const_smul t⁻¹)
    change HasFDerivAt (fun z ↦ t • e (t⁻¹ • z)) _ (t • y)
    convert h1.const_smul t <;> rfl
  rw [hd.fderiv, smul_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, inv_smul_smul₀ ht, map_smul, smul_inv_smul₀ ht]

/-- Shrinking-and-sliding radial bump $\beta_t(y)$ centered at $(t/2) e_0$ of radius $t/4$. -/
def slidingBumpDisc (d : ℕ) (hd : 1 ≤ d) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  smoothBumpDisc d ((4 / t) • (y - (t / 2) • WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)))

theorem slidingBumpDisc_apply (d : ℕ) (hd : 1 ≤ d) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    slidingBumpDisc d hd t y =
      smoothBumpDisc d ((4 / t) • (y - (t / 2) • WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1))) := by
  rfl

theorem contDiff_slidingBumpDisc (d : ℕ) (hd : 1 ≤ d) (t : ℝ) :
    ContDiff ℝ ∞ (slidingBumpDisc d hd t) :=
  (contDiff_smoothBumpDisc d).comp
    ((contDiff_const (c := 4 / t)).smul (contDiff_id.sub contDiff_const))

theorem slidingBumpDisc_bounds (d : ℕ) (hd : 1 ≤ d) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ slidingBumpDisc d hd t y ∧ slidingBumpDisc d hd t y ≤ 1 :=
  ⟨smoothBumpDisc_nonneg _, smoothBumpDisc_le_one _⟩

theorem slidingBumpDisc_vanish (d : ℕ) (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t ∧ t ≤ 1)
    {y : EuclideanSpace ℝ (Fin d)}
    (hy : t / 4 ≤ ‖y - (t / 2) • WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)‖) :
    slidingBumpDisc d hd t y = 0 := by
  have hpos : 0 ≤ 4 / t := div_nonneg (by norm_num) ht.1.le
  have hnorm : 1 ≤ ‖(4 / t) • (y - (t / 2) • WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1))‖ := by
    rw [norm_smul, Real.norm_of_nonneg hpos]
    calc (1 : ℝ) = (4 / t) * (t / 4) := by field_simp [ht.1.ne']
      _ ≤ (4 / t) * ‖y - (t / 2) • WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)‖ := by gcongr
  refine smoothBumpDisc_eq_zero ?_
  rw [← EuclideanSpace.real_norm_sq_eq]
  nlinarith [norm_nonneg ((4 / t) • (y - (t / 2) • WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)))]

theorem slidingBumpDisc_exterior (d : ℕ) (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t ∧ t ≤ 1)
    {y : EuclideanSpace ℝ (Fin d)} (hy : 1 ≤ ‖y‖ ^ 2) : slidingBumpDisc d hd t y = 0 := by
  let k₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single k₀ 1)
  have hy1 : 1 ≤ ‖y‖ := by nlinarith [norm_nonneg y]
  have htri : ‖y‖ ≤ ‖y - (t / 2) • e₀‖ + ‖(t / 2) • e₀‖ := by
    simpa using norm_add_le (y - (t / 2) • e₀) ((t / 2) • e₀)
  have he : ‖(t / 2) • e₀‖ = t / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht.1.le (by norm_num)),
      norm_basis_single k₀, mul_one]
  exact slidingBumpDisc_vanish d hd ht (by linarith [ht.2])

theorem slidingBumpDisc_center (d : ℕ) (hd : 1 ≤ d) (t : ℝ) :
    slidingBumpDisc d hd t ((t / 2) • WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)) = 1 := by
  simp [slidingBumpDisc, smoothBumpDisc_zero]

theorem slidingVerticalShear_eventuallyEq_id (d : ℕ) (hd : 1 ≤ d) (c : ℝ)
    (hc : ∀ u, |c * deriv smoothBump1D u| ≤ 1 / 2)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (fun z ↦ (verticalShearDiffeo d c hc (slidingBumpDisc d hd t)
        (contDiff_slidingBumpDisc d hd t) (slidingBumpDisc_bounds d hd t)) z) =ᶠ[𝓝 x] id ∧
      (fun z ↦ (verticalShearDiffeo d c hc (slidingBumpDisc d hd t)
        (contDiff_slidingBumpDisc d hd t) (slidingBumpDisc_bounds d hd t)).symm z) =ᶠ[𝓝 x] id := by
  let k₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single k₀ 1)
  let y := shearSliceProj d x
  have hbase : ∀ (t : ℝ), 0 < t → t ≤ 1 → t / 4 < ‖y - (t / 2) • e₀‖ →
      (fun z ↦ (verticalShearDiffeo d c hc (slidingBumpDisc d hd t)
        (contDiff_slidingBumpDisc d hd t) (slidingBumpDisc_bounds d hd t)) z) =ᶠ[𝓝 x] id ∧
      (fun z ↦ (verticalShearDiffeo d c hc (slidingBumpDisc d hd t)
        (contDiff_slidingBumpDisc d hd t) (slidingBumpDisc_bounds d hd t)).symm z) =ᶠ[𝓝 x]
        id := by
    intro t ht0 ht1 hlt
    let E := verticalShearDiffeo d c hc (slidingBumpDisc d hd t)
      (contDiff_slidingBumpDisc d hd t) (slidingBumpDisc_bounds d hd t)
    let V : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      {z | t / 4 < ‖shearSliceProj d z - (t / 2) • e₀‖}
    have hVopen : IsOpen V := isOpen_lt continuous_const
      (((contDiff_shearSliceProj d).continuous.sub continuous_const).norm)
    have hfix : ∀ z ∈ V, E z = z := fun z hz ↦ verticalShearDiffeo_fixes d c hc _ _ _
      (Or.inr (Or.inr (slidingBumpDisc_vanish d hd ⟨ht0, ht1⟩ (Set.mem_ofPred_eq.mp hz).le)))
    refine ⟨?_, ?_⟩
    · filter_upwards [hVopen.mem_nhds hlt] with z hz; exact hfix z hz
    · filter_upwards [hVopen.mem_nhds hlt] with z hz; exact E.symm_apply_eq.mpr (hfix z hz).symm
  by_cases hy0 : y = 0
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    refine hbase t ht.1 ht.2 ?_
    rw [hy0, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg ht.1.le (by norm_num)),
      norm_basis_single k₀, mul_one]
    linarith [ht.1]
  · have hpos : 0 < min 1 ‖y‖ := lt_min one_pos (norm_pos_iff.mpr hy0)
    filter_upwards [Ioc_mem_nhdsGT hpos] with t ht
    refine hbase t ht.1 (ht.2.trans (min_le_left _ _)) ?_
    have hty : t ≤ ‖y‖ := ht.2.trans (min_le_right _ _)
    have htri : ‖y‖ ≤ ‖y - (t / 2) • e₀‖ + ‖(t / 2) • e₀‖ := by
      simpa using norm_add_le (y - (t / 2) • e₀) ((t / 2) • e₀)
    have he : ‖(t / 2) • e₀‖ = t / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht.1.le (by norm_num)),
        norm_basis_single k₀, mul_one]
    linarith [ht.1]

/-- Vertical Fréchet derivative of the shrinking-and-sliding vertical shear along the ridge point
$((t/2) e_0, u_0)$: the directional derivative along $e_d$ equals $e_d + (c \, b'(u_0)) e_d$,
independent of $t > 0$. -/
theorem slidingVerticalShear_fderiv_last (d : ℕ) (hd : 1 ≤ d) (c : ℝ)
    (hc : ∀ u, |c * deriv smoothBump1D u| ≤ 1 / 2) (t u₀ : ℝ) :
    fderiv ℝ (verticalShearDiffeo d c hc (slidingBumpDisc d hd t)
        (contDiff_slidingBumpDisc d hd t) (slidingBumpDisc_bounds d hd t))
      (WithLp.toLp 2 (Fin.snoc
        ((t / 2) • (WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1) : EuclideanSpace ℝ (Fin d))) u₀))
      (WithLp.toLp 2 (Pi.single (Fin.last d) 1)) =
      WithLp.toLp 2 (Pi.single (Fin.last d) 1) +
        (c * deriv smoothBump1D u₀) • WithLp.toLp 2 (Pi.single (Fin.last d) 1) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)
  let p : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.snoc ((t / 2) • e₀) u₀)
  have hproj : shearSliceProj d p = (t / 2) • e₀ := by ext i; simp [p]
  have hlast : p (Fin.last d) = u₀ := by simp [p]
  rw [fderiv_verticalShearDiffeo_last, hproj, hlast, slidingBumpDisc_center, mul_one]

end PaperLib.Geometry.Manifold.Diffeomorphism
