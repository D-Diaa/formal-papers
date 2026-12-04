module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pointwise Gradient Interpolation and Square-Root Lipschitz Regularity

This module proves Krylov's sharp pointwise gradient interpolation inequality for nonnegative
$C^2$ functions and the resulting sharp Lipschitz regularity of $\sqrt{u}$ (Krylov, *Lectures on
Elliptic and Parabolic Equations in Hölder Spaces*):

* For any real normed space $E$ and any nonnegative $C^2$ function $u : E \to \mathbb{R}$ whose
  second Fréchet derivative satisfies $\|D^2 u(y)\| \le M$ everywhere,
  $$\|Du(x)\|^2 \le 2\,u(x)\,M \qquad (x \in E),$$
  with sharp dimension-independent constant $2$.
* Consequently, $\sqrt{u}$ is globally Lipschitz with sharp constant $\sqrt{M / 2}$.
* Both inequalities are sharp, attained identically by $u(x) = x^2$ on $\mathbb{R}$.

## Main declarations

* `ContDiff.norm_fderiv_sq_le_two_mul`: pointwise gradient interpolation
  `‖fderiv ℝ u x‖ ^ 2 ≤ 2 * u x * M` for nonnegative `C^2` functions on any real normed space.
* `ContDiff.norm_fderiv_sq_le_two_mul_ciSup`: supremum-norm formulation using
  `⨆ y, ‖fderiv ℝ (fderiv ℝ u) y‖`.
* `ContDiff.lipschitzWith_sqrt_comp`: sharp `√(M / 2)`-Lipschitz bound for `x ↦ √(u x)`.
* `ContDiff.lipschitzWith_sqrt_comp_ciSup`: supremum-norm formulation of `√u`-Lipschitz regularity.
* `ContDiff.pointwise_gradient_interpolation_and_sqrt_lipschitz_euclideanSpace`: combined statement
  on `EuclideanSpace ℝ (Fin d)`.
* `ContDiff.norm_fderiv_fderiv_sq_eq_two`: constant second-derivative norm `‖D²(t ↦ t^2) x‖ = 2`.
* `ContDiff.norm_fderiv_sq_eq_two_mul_sq`: part-(i) sharpness witness on `u(x) = x^2`.
* `ContDiff.abs_sqrt_sq_sub_sqrt_sq_eq`: part-(ii) sharpness witness for `√(x^2)` on `x, y ≥ 0`.
-/

public section

noncomputable section

namespace ContDiff

open Filter Set
open scoped Topology

section GeneralNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Krylov's sharp pointwise gradient interpolation inequality.**
If `u : E → ℝ` is `C^2`, nonnegative everywhere, and satisfies `‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M` for
all `y : E`, then `‖fderiv ℝ u x‖ ^ 2 ≤ 2 * u x * M` for every `x : E`. -/
theorem norm_fderiv_sq_le_two_mul {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_nonneg : ∀ x, 0 ≤ u x) {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) (x : E) :
    ‖fderiv ℝ u x‖ ^ 2 ≤ 2 * u x * M := by
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hu_diff : Differentiable ℝ u := hu.differentiable (by decide)
  have hdu_diff : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hdu_lip (a b : E) : ‖fderiv ℝ u b - fderiv ℝ u a‖ ≤ M * ‖b - a‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdu_diff.differentiableAt)
      (fun z _ ↦ hM z) convex_univ (mem_univ a) (mem_univ b)
  have hquad (y : E) : 0 ≤ u x + fderiv ℝ u x y + 1 / 2 * M * ‖y‖ ^ 2 := by
    let g : ℝ → ℝ :=
      fun t ↦ u (x + t • y) - u x - t * fderiv ℝ u x y - 1 / 2 * M * ‖y‖ ^ 2 * t ^ 2
    have hg_deriv (t : ℝ) : HasDerivAt g
        (fderiv ℝ u (x + t • y) y - fderiv ℝ u x y - M * ‖y‖ ^ 2 * t) t := by
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • y) y t := by
        simpa [one_smul] using ((hasDerivAt_id t).smul_const y).const_add x
      have h1 : HasDerivAt (fun s : ℝ ↦ u (x + s • y)) (fderiv ℝ u (x + t • y) y) t :=
        (hu_diff (x + t • y)).hasFDerivAt.comp_hasDerivAt t hline
      have h2 : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ u x y) (1 * fderiv ℝ u x y) t :=
        (hasDerivAt_id t).mul_const (fderiv ℝ u x y)
      have h3 : HasDerivAt (fun s : ℝ ↦ 1 / 2 * M * ‖y‖ ^ 2 * s ^ 2)
          (1 / 2 * M * ‖y‖ ^ 2 * (2 * t ^ 1)) t :=
        (hasDerivAt_pow 2 t).const_mul (1 / 2 * M * ‖y‖ ^ 2)
      exact (((h1.sub_const (u x)).sub h2).sub h3).congr_deriv (by ring)
    have hg_diff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
    have hg_anti : AntitoneOn g (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_diff.continuous.continuousOn
        hg_diff.differentiableOn
      intro t ht
      rw [(hg_deriv t).deriv]
      have ht0 : 0 ≤ t := interior_subset ht
      have hsub : fderiv ℝ u (x + t • y) y - fderiv ℝ u x y ≤ M * ‖y‖ ^ 2 * t := by
        calc
          fderiv ℝ u (x + t • y) y - fderiv ℝ u x y
              = (fderiv ℝ u (x + t • y) - fderiv ℝ u x) y := by simp
          _ ≤ ‖(fderiv ℝ u (x + t • y) - fderiv ℝ u x) y‖ := le_abs_self _
          _ ≤ ‖fderiv ℝ u (x + t • y) - fderiv ℝ u x‖ * ‖y‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * ‖(x + t • y) - x‖ * ‖y‖ := by
              gcongr
              exact hdu_lip x (x + t • y)
          _ = M * ‖y‖ ^ 2 * t := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
              ring
      linarith
    have hle : g 1 ≤ g 0 := hg_anti (by norm_num : (0 : ℝ) ∈ Ici 0)
      (by norm_num : (1 : ℝ) ∈ Ici 0) (by norm_num)
    simp only [g, zero_smul, add_zero, sub_self, zero_mul, one_smul, one_mul, one_pow] at hle
    linarith [hu_nonneg (x + y)]
  have hdisc (a B c : ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B)
      (hpoly : ∀ t : ℝ, 0 ≤ c + t * a + 1 / 2 * B * t ^ 2) : a ^ 2 ≤ 2 * c * B := by
    rcases eq_or_lt_of_le hB with rfl | hB_pos
    · have ha : a = 0 := by
        by_contra hne
        have h := hpoly (-(c + 1) / a)
        rw [mul_zero, zero_mul, add_zero, div_mul_cancel₀ _ hne] at h
        linarith
      simp [ha]
    · have h := hpoly (-a / B)
      have hsimp : (-a / B) * a + 1 / 2 * B * (-a / B) ^ 2 = -(a ^ 2 / (2 * B)) := by
        field_simp [hB_pos.ne']
        ring
      have hle : a ^ 2 / (2 * B) ≤ c := by linarith
      rw [div_le_iff₀ (by positivity)] at hle
      linarith
  have hux : 0 ≤ u x := hu_nonneg x
  have hbound (w : E) : ‖fderiv ℝ u x w‖ ≤ Real.sqrt (2 * u x * M) * ‖w‖ := by
    have hsq : (fderiv ℝ u x w) ^ 2 ≤ 2 * u x * (M * ‖w‖ ^ 2) := by
      apply hdisc (fderiv ℝ u x w) (M * ‖w‖ ^ 2) (u x) hux (by positivity)
      intro t
      have h := hquad (t • w)
      rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
      linarith
    have hsq_norm : ‖fderiv ℝ u x w‖ ^ 2 ≤ (Real.sqrt (2 * u x * M) * ‖w‖) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    calc
      ‖fderiv ℝ u x w‖ = Real.sqrt (‖fderiv ℝ u x w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.sqrt (2 * u x * M) * ‖w‖) ^ 2) := Real.sqrt_le_sqrt hsq_norm
      _ = Real.sqrt (2 * u x * M) * ‖w‖ := Real.sqrt_sq (by positivity)
  have hop : ‖fderiv ℝ u x‖ ≤ Real.sqrt (2 * u x * M) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hbound
  calc
    ‖fderiv ℝ u x‖ ^ 2 ≤ (Real.sqrt (2 * u x * M)) ^ 2 := by gcongr
    _ = 2 * u x * M := Real.sq_sqrt (by positivity)

/-- Supremum-seminorm version of `norm_fderiv_sq_le_two_mul`. -/
theorem norm_fderiv_sq_le_two_mul_ciSup {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_nonneg : ∀ x, 0 ≤ u x) (hbdd : BddAbove (range fun y ↦ ‖fderiv ℝ (fderiv ℝ u) y‖))
    (x : E) :
    ‖fderiv ℝ u x‖ ^ 2 ≤ 2 * u x * ⨆ y, ‖fderiv ℝ (fderiv ℝ u) y‖ :=
  hu.norm_fderiv_sq_le_two_mul hu_nonneg (fun y ↦ le_ciSup hbdd y) x

/-- **Sharp `√(M / 2)`-Lipschitz regularity of `√u`.**
If `u : E → ℝ` is `C^2`, nonnegative everywhere, and satisfies `‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M` for
all `y : E`, then `x ↦ Real.sqrt (u x)` is Lipschitz with constant `Real.toNNReal √(M / 2)`. -/
theorem lipschitzWith_sqrt_comp {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_nonneg : ∀ x, 0 ≤ u x) {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) :
    LipschitzWith (Real.toNNReal (Real.sqrt (M / 2))) (fun x ↦ Real.sqrt (u x)) := by
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hu_diff : Differentiable ℝ u := hu.differentiable (by decide)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have heps (ε : ℝ) (hε : 0 < ε) :
      ‖Real.sqrt (u x + ε) - Real.sqrt (u y + ε)‖ ≤ Real.sqrt (M / 2) * ‖x - y‖ := by
    let fε : E → ℝ := fun z ↦ Real.sqrt (u z + ε)
    have hfε_deriv (z : E) : HasFDerivAt fε
        ((1 / (2 * Real.sqrt (u z + ε))) • fderiv ℝ u z) z := by
      have hz_pos : 0 < u z + ε := by linarith [hu_nonneg z]
      exact (Real.hasDerivAt_sqrt hz_pos.ne').comp_hasFDerivAt z
        ((hu_diff z).hasFDerivAt.add_const ε)
    have hfε_bound (z : E) : ‖fderiv ℝ fε z‖ ≤ Real.sqrt (M / 2) := by
      have hz_pos : 0 < u z + ε := by linarith [hu_nonneg z]
      rw [(hfε_deriv z).fderiv, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt (u z + ε)))]
      apply Real.le_sqrt_of_sq_le
      have hsq : (1 / (2 * Real.sqrt (u z + ε)) * ‖fderiv ℝ u z‖) ^ 2 =
          ‖fderiv ℝ u z‖ ^ 2 / (4 * (u z + ε)) := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hz_pos.le]
        ring
      rw [hsq, div_le_iff₀ (by positivity)]
      have hb : ‖fderiv ℝ u z‖ ^ 2 ≤ 2 * u z * M :=
        hu.norm_fderiv_sq_le_two_mul hu_nonneg hM z
      have hεM : 0 ≤ ε * M := mul_nonneg hε.le hM_nonneg
      linarith
    simpa [fε] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hfε_deriv z).differentiableAt) (fun z _ ↦ hfε_bound z)
      convex_univ (mem_univ y) (mem_univ x)
  have hcont : Continuous fun t : ℝ ↦ ‖Real.sqrt (u x + t) - Real.sqrt (u y + t)‖ := by fun_prop
  have htend : Tendsto
      (fun n : ℕ ↦ ‖Real.sqrt (u x + 1 / ((n : ℝ) + 1)) - Real.sqrt (u y + 1 / ((n : ℝ) + 1))‖)
      atTop (𝓝 ‖Real.sqrt (u x + 0) - Real.sqrt (u y + 0)‖) :=
    (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : ‖Real.sqrt (u x + 0) - Real.sqrt (u y + 0)‖ ≤ Real.sqrt (M / 2) * ‖x - y‖ :=
    le_of_tendsto htend (Eventually.of_forall fun n ↦ heps _ (by positivity))
  simpa using hlim

/-- Supremum-seminorm version of `lipschitzWith_sqrt_comp`. -/
theorem lipschitzWith_sqrt_comp_ciSup {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_nonneg : ∀ x, 0 ≤ u x) (hbdd : BddAbove (range fun y ↦ ‖fderiv ℝ (fderiv ℝ u) y‖)) :
    LipschitzWith (Real.toNNReal (Real.sqrt ((⨆ y, ‖fderiv ℝ (fderiv ℝ u) y‖) / 2)))
      (fun x ↦ Real.sqrt (u x)) :=
  hu.lipschitzWith_sqrt_comp hu_nonneg fun y ↦ le_ciSup hbdd y

end GeneralNormedSpace

/-- Combined specialization to `EuclideanSpace ℝ (Fin d)`: both the pointwise gradient
interpolation inequality (with constant `2`, independent of `d`) and global Lipschitz regularity of
`√u` hold for every nonnegative `C^2` function with bounded second derivative. -/
theorem pointwise_gradient_interpolation_and_sqrt_lipschitz_euclideanSpace (d : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_nonneg : ∀ x, 0 ≤ u x)
    (hbdd : BddAbove (range fun y ↦ ‖fderiv ℝ (fderiv ℝ u) y‖)) :
    (∀ x, ‖fderiv ℝ u x‖ ^ 2 ≤ 2 * u x * ⨆ y, ‖fderiv ℝ (fderiv ℝ u) y‖) ∧
      LipschitzWith (Real.toNNReal (Real.sqrt ((⨆ y, ‖fderiv ℝ (fderiv ℝ u) y‖) / 2)))
        (fun x ↦ Real.sqrt (u x)) :=
  ⟨hu.norm_fderiv_sq_le_two_mul_ciSup hu_nonneg hbdd,
    hu.lipschitzWith_sqrt_comp_ciSup hu_nonneg hbdd⟩

/-- **Second-derivative norm of `t ↦ t ^ 2`.** On `ℝ`, the second Fréchet derivative of
`t ↦ t ^ 2` has constant operator norm `2`. -/
theorem norm_fderiv_fderiv_sq_eq_two (x : ℝ) :
    ‖fderiv ℝ (fderiv ℝ (fun t : ℝ ↦ t ^ 2)) x‖ = 2 := by
  have hfd1 (t : ℝ) : fderiv ℝ (fun s : ℝ ↦ s ^ 2) t =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * t) := by
    apply ContinuousLinearMap.ext_ring
    simp [(hasDerivAt_pow 2 t).hasFDerivAt.fderiv]
  have hfd2 : fderiv ℝ (fderiv ℝ (fun t : ℝ ↦ t ^ 2)) x =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 : ℝ)) := by
    have hfun : fderiv ℝ (fun t : ℝ ↦ t ^ 2) =
        fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * t) := funext hfd1
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * t))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 : ℝ)) x := by
      have heq : (fun t : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * t)) =
          fun t ↦ (2 * t) • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) := by
        ext t
        simp
      rw [heq]
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hsmul : (2 : ℝ) • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 : ℝ) := by
        apply ContinuousLinearMap.ext_ring
        simp
      rw [← hsmul]
      exact h2.smul_const (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ))
    exact hlin.hasFDerivAt.fderiv
  rw [hfd2, ContinuousLinearMap.norm_smulRight_apply,
    ContinuousLinearMap.norm_smulRight_apply]
  simp

/-- **Sharpness witness for part (i).** For `u(x) = x ^ 2` on `ℝ`, the second derivative has
constant norm `2` (`norm_fderiv_fderiv_sq_eq_two`) and `‖fderiv ℝ u x‖ ^ 2 = 2 * u x * ‖D²u x‖`
holds with equality at every `x : ℝ`. -/
theorem norm_fderiv_sq_eq_two_mul_sq (x : ℝ) :
    ‖fderiv ℝ (fun t : ℝ ↦ t ^ 2) x‖ ^ 2 =
      2 * x ^ 2 * ‖fderiv ℝ (fderiv ℝ (fun t : ℝ ↦ t ^ 2)) x‖ := by
  have hfd1 : fderiv ℝ (fun s : ℝ ↦ s ^ 2) x =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * x) := by
    apply ContinuousLinearMap.ext_ring
    simp [(hasDerivAt_pow 2 x).hasFDerivAt.fderiv]
  have hnorm1 : ‖fderiv ℝ (fun t : ℝ ↦ t ^ 2) x‖ = |2 * x| := by
    rw [hfd1, ContinuousLinearMap.norm_smulRight_apply]
    simp [Real.norm_eq_abs]
  rw [hnorm1, norm_fderiv_fderiv_sq_eq_two x, sq_abs]
  ring

/-- **Sharpness witness for part (ii).** For `u(x) = x ^ 2` on `ℝ` (`M = 2`), equality holds in
the square-root Lipschitz bound `|√(u x) - √(u y)| = √(M / 2) * |x - y|` for all `x, y ≥ 0`. -/
theorem abs_sqrt_sq_sub_sqrt_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt (x ^ 2) - Real.sqrt (y ^ 2)| = Real.sqrt (2 / 2) * |x - y| := by
  rw [Real.sqrt_sq hx, Real.sqrt_sq hy]
  norm_num

end ContDiff
