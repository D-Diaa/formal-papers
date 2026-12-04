module

public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Monotone Univariate Newton–Raphson Convergence and Parameterized Roots

Global interval invariance, monotone convergence, and uniform quadratic error bounds for univariate
Newton–Raphson iteration `PaperLib.Optimization.newtonIter` on smooth monotone convex and concave
intervals, together with continuous dependence of parameterized strictly monotone roots:

1. **Scalar Newton step and reflection/negation symmetries**:
   `PaperLib.Optimization.newtonStep_eq_sub_div_deriv` identifies
   `PaperLib.Optimization.newtonStep h y` with `y - h y / deriv h y` whenever `h : ℝ → ℝ` is
   differentiable at `y`, while `PaperLib.Optimization.newtonStep_neg`,
   `PaperLib.Optimization.newtonIter_neg`, `PaperLib.Optimization.newtonStep_comp_neg`, and
   `PaperLib.Optimization.newtonIter_comp_neg` establish unconditional invariance under output
   negation and equivariance under input negation.
2. **Global monotone and quadratic convergence of univariate Newton–Raphson iteration**:
   `PaperLib.Optimization.newtonStep_bounds_Icc_right_pos`,
   `PaperLib.Optimization.newtonStep_bounds_right`, and
   `PaperLib.Optimization.newtonStep_bounds_left` prove one-step interval invariance and
   monotonicity on compact one-sided intervals, and
   `PaperLib.Optimization.newtonIter_converges_quadratically_Icc_right_pos`,
   `PaperLib.Optimization.newtonIter_converges_quadratically_right`, and
   `PaperLib.Optimization.newtonIter_converges_quadratically_left` (with global `ContDiff`
   specializations `PaperLib.Optimization.newtonIter_converges_quadratically_right_of_contDiff` and
   `PaperLib.Optimization.newtonIter_converges_quadratically_left_of_contDiff`) prove global
   monotone convergence and uniform quadratic convergence `|y_{k+1} - ŷ| ≤ C * |y_k - ŷ| ^ 2`
   across all four Süli–Mayers sign combinations of `deriv h` and `deriv (deriv h)`.
3. **Parameterized monotone root continuity**:
   `PaperLib.Optimization.continuousAt_uniqueRoot_of_strictMonoOn`,
   `PaperLib.Optimization.continuousAt_uniqueRoot_of_strictAntiOn`,
   `PaperLib.Optimization.continuousAt_uniqueRoot_of_strictMonoOn_or_strictAntiOn`,
   `PaperLib.Optimization.continuousOn_uniqueRoot_of_strictMonoOn`,
   `PaperLib.Optimization.continuousOn_uniqueRoot_of_strictAntiOn`,
   `PaperLib.Optimization.continuousAt_uniqueRoot_of_strictMonoOn_Ioi`,
   `PaperLib.Optimization.continuousAt_uniqueRoot_of_strictAntiOn_Ioi`,
   `PaperLib.Optimization.continuousOn_uniqueRoot_of_strictMonoOn_Ioi`, and
   `PaperLib.Optimization.continuousOn_uniqueRoot_of_strictAntiOn_Ioi` prove continuity of
   implicitly defined strictly monotone scalar roots without differentiability assumptions.
4. **Concrete convergence and sharpness examples**:
   `PaperLib.Optimization.newtonIter_sq_sub_two_converges_quadratically`,
   `PaperLib.Optimization.newtonIter_sq_sub_two_zero_sharpness`, and
   `PaperLib.Optimization.continuousAt_sqrt_via_uniqueRoot` provide concrete positive and
   hypothesis-sharpness examples (with `newtonIter_sq_sub_two_zero_sharpness` illustrating
   the totalized `0 / 0 = 0` convention of `newtonStep` at the singular point `deriv h 0 = 0`).

## Main results

- `PaperLib.Optimization.newtonStep_eq_sub_div_deriv`, `PaperLib.Optimization.newtonStep_neg`,
  `PaperLib.Optimization.newtonIter_neg`, `PaperLib.Optimization.newtonStep_comp_neg`,
  `PaperLib.Optimization.newtonIter_comp_neg`.
- `PaperLib.Optimization.newtonStep_bounds_Icc_right_pos`,
  `PaperLib.Optimization.newtonStep_bounds_right`, `PaperLib.Optimization.newtonStep_bounds_left`.
- `PaperLib.Optimization.newtonIter_converges_quadratically_Icc_right_pos`,
  `PaperLib.Optimization.newtonIter_converges_quadratically_right`,
  `PaperLib.Optimization.newtonIter_converges_quadratically_left`,
  `PaperLib.Optimization.newtonIter_converges_quadratically_right_of_contDiff`,
  `PaperLib.Optimization.newtonIter_converges_quadratically_left_of_contDiff`.
- `PaperLib.Optimization.continuousAt_uniqueRoot_of_strictMonoOn`,
  `PaperLib.Optimization.continuousAt_uniqueRoot_of_strictAntiOn`,
  `PaperLib.Optimization.continuousAt_uniqueRoot_of_strictMonoOn_or_strictAntiOn`,
  `PaperLib.Optimization.continuousOn_uniqueRoot_of_strictMonoOn`,
  `PaperLib.Optimization.continuousOn_uniqueRoot_of_strictAntiOn`,
  `PaperLib.Optimization.continuousAt_uniqueRoot_of_strictMonoOn_Ioi`,
  `PaperLib.Optimization.continuousAt_uniqueRoot_of_strictAntiOn_Ioi`,
  `PaperLib.Optimization.continuousOn_uniqueRoot_of_strictMonoOn_Ioi`,
  `PaperLib.Optimization.continuousOn_uniqueRoot_of_strictAntiOn_Ioi`.
- `PaperLib.Optimization.newtonIter_sq_sub_two_converges_quadratically`,
  `PaperLib.Optimization.newtonIter_sq_sub_two_zero_sharpness`,
  `PaperLib.Optimization.continuousAt_sqrt_via_uniqueRoot`.

## References

- J. M. Ortega and W. C. Rheinboldt,
  *Iterative Solution of Nonlinear Equations in Several Variables*,
  Society for Industrial and Applied Mathematics, 2000.
  DOI: `10.1137/1.9780898719468`, ISBN: `9780898714616`.
- Jorge Nocedal and Stephen J. Wright, *Numerical Optimization*,
  2nd ed., Springer New York, 2006.
  DOI: `10.1007/978-0-387-40065-5`, ISBN: `9780387303031`.
- Endre Süli and David F. Mayers, *An Introduction to Numerical Analysis*,
  Cambridge University Press, 2003.
  DOI: `10.1017/CBO9780511801181`, ISBN: `9780521007948`.
-/

public section

open Filter Set Topology

namespace PaperLib.Optimization

/-! ### Scalar Newton step and reflection/negation symmetries -/

section Symmetries

/-- For `h : ℝ → ℝ` differentiable at `y`, `newtonStep h y` equals the classical univariate
Newton–Raphson step `y - h y / deriv h y`. -/
theorem newtonStep_eq_sub_div_deriv {h : ℝ → ℝ} {y : ℝ} (hh : DifferentiableAt ℝ h y) :
    newtonStep h y = y - h y / deriv h y :=
  HasDerivAt.newtonStep_eq hh.hasDerivAt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Negating the values of a map leaves `newtonStep` unchanged at every point. -/
@[simp]
theorem newtonStep_neg (h : E → F) (y : E) :
    newtonStep (fun t ↦ -h t) y = newtonStep h y := by
  let L : F ≃L[ℝ] F := ContinuousLinearEquiv.neg ℝ
  by_cases hh : DifferentiableAt ℝ h y
  · have hcomp : fderiv ℝ (fun t ↦ -h t) y = (L : F →L[ℝ] F).comp (fderiv ℝ h y) :=
      ((L : F →L[ℝ] F).hasFDerivAt.comp y hh.hasFDerivAt).fderiv
    rw [newtonStep_def, newtonStep_def, hcomp, ContinuousLinearMap.inverse_equiv_comp]
    simp [L]
  · have hneg : ¬ DifferentiableAt ℝ (fun t ↦ -h t) y := fun hc ↦ hh <| by
      simpa using hc.neg
    rw [newtonStep_def, newtonStep_def, fderiv_zero_of_not_differentiableAt hh,
      fderiv_zero_of_not_differentiableAt hneg]
    simp

/-- Negating the values of a map leaves all iterates of `newtonIter` unchanged. -/
@[simp]
theorem newtonIter_neg (h : E → F) (y₀ : E) (k : ℕ) :
    newtonIter (fun t ↦ -h t) y₀ k = newtonIter h y₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Precomposing a map with negation conjugates `newtonStep` by negation:
`newtonStep (fun t ↦ h (-t)) z = -newtonStep h (-z)`. -/
@[simp]
theorem newtonStep_comp_neg (h : E → F) (z : E) :
    newtonStep (fun t ↦ h (-t)) z = -newtonStep h (-z) := by
  let N : E ≃L[ℝ] E := ContinuousLinearEquiv.neg ℝ
  by_cases hh : DifferentiableAt ℝ h (-z)
  · have hcomp : fderiv ℝ (fun t ↦ h (-t)) z = (-1 : ℝ) • fderiv ℝ h (-z) := by
      have hf : HasFDerivAt (fun t ↦ h (-t)) ((fderiv ℝ h (-z)).comp (N : E →L[ℝ] E)) z :=
        hh.hasFDerivAt.comp z (N : E →L[ℝ] E).hasFDerivAt
      rw [hf.fderiv]
      ext v
      simp [N]
    have hinv : ((-1 : ℝ)⁻¹ • (fderiv ℝ h (-z)).inverse) (h (-z)) =
        -(fderiv ℝ h (-z)).inverse (h (-z)) := by simp
    rw [newtonStep_def, newtonStep_def, hcomp, ContinuousLinearMap.inverse_smul, hinv]
    abel
  · have hneg : ¬ DifferentiableAt ℝ (fun t ↦ h (-t)) z := fun hc ↦ hh <| by
      have hc' : DifferentiableAt ℝ ((fun t ↦ h (-t)) ∘ (N : E → E)) (-z) :=
        DifferentiableAt.comp (-z) (by simpa [N] using hc) (N : E →L[ℝ] E).differentiableAt
      simpa [Function.comp_def, N] using hc'
    rw [newtonStep_def, newtonStep_def, fderiv_zero_of_not_differentiableAt hh,
      fderiv_zero_of_not_differentiableAt hneg]
    simp

/-- Precomposing a map with negation negates the Newton trajectory started at the reflected point:
`newtonIter (fun t ↦ h (-t)) z₀ k = -newtonIter h (-z₀) k`. -/
@[simp]
theorem newtonIter_comp_neg (h : E → F) (z₀ : E) (k : ℕ) :
    newtonIter (fun t ↦ h (-t)) z₀ k = -newtonIter h (-z₀) k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

end Symmetries

/-! ### Global monotone and quadratic convergence of univariate Newton–Raphson -/

section MonotoneConvergence

private lemma monotoneOn_of_hasDerivAt_nonneg_on {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hf' x (interior_subset hx))

private lemma deriv_neg_fun (f : ℝ → ℝ) :
    deriv (fun t ↦ -f t) = fun x ↦ -deriv f x :=
  funext fun _ ↦ deriv.neg

private lemma deriv_comp_neg_eq (f : ℝ → ℝ) (z : ℝ) :
    deriv (fun t : ℝ ↦ f (-t)) z = -deriv f (-z) := by
  by_cases hf : DifferentiableAt ℝ f (-z)
  · have hd : HasDerivAt (fun t : ℝ ↦ f (-t)) (deriv f (-z) * (-1)) z :=
      HasDerivAt.comp z hf.hasDerivAt (hasDerivAt_id z).neg
    simpa using hd.deriv
  · have hneg : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ f (-t)) z := fun hc ↦ hf <| by
      have hc' : DifferentiableAt ℝ ((fun t : ℝ ↦ f (-t)) ∘ Neg.neg) (-z) :=
        DifferentiableAt.comp (-z) (by simpa using hc) differentiable_neg.differentiableAt
      simpa [Function.comp_def] using hc'
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hneg, neg_zero]

/-- Taylor linear-remainder identity and derivative bounds on `[ŷ, y] ⊆ U` for a `C^2` function
`h : ℝ → ℝ` with root `h ŷ = 0`: for every `y ∈ Set.Icc ŷ b`, `0 ≤ deriv h y * (newtonStep h y - ŷ)`
and, when `deriv (deriv h)` is bounded in absolute value by `M` on `Set.Icc ŷ b`,
`deriv h y * (newtonStep h y - ŷ) ≤ (M / 2) * (y - ŷ) ^ 2`. -/
private lemma newtonStep_sub_root_mul_deriv_bounds {U : Set ℝ} {h : ℝ → ℝ} {ŷ b : ℝ}
    (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) (hroot : h ŷ = 0) (hJ : Set.Icc ŷ b ⊆ U)
    (hderiv_pos : ∀ y ∈ Set.Icc ŷ b, 0 < deriv h y)
    (hderiv2_nonneg : ∀ y ∈ Set.Icc ŷ b, 0 ≤ deriv (deriv h) y)
    {M : ℝ} (hM : ∀ x ∈ Set.Icc ŷ b, |deriv (deriv h) x| ≤ M)
    {y : ℝ} (hy : y ∈ Set.Icc ŷ b) :
    0 ≤ deriv h y * (newtonStep h y - ŷ) ∧
      deriv h y * (newtonStep h y - ŷ) ≤ M / 2 * (y - ŷ) ^ 2 := by
  have hh_deriv : ContDiffOn ℝ 1 (deriv h) U := hh.deriv_of_isOpen hU (by norm_num)
  have hsub : Set.Icc ŷ y ⊆ Set.Icc ŷ b := Set.Icc_subset_Icc_right hy.2
  let φ : ℝ → ℝ := fun t ↦ h ŷ - h t - deriv h t * (ŷ - t)
  have hφ_deriv : ∀ t ∈ Set.Icc ŷ y, HasDerivAt φ (deriv (deriv h) t * (t - ŷ)) t := by
    intro t ht
    have htU : t ∈ U := hJ (hsub ht)
    have hd_h : HasDerivAt h (deriv h t) t :=
      ((hh.contDiffAt (hU.mem_nhds htU)).differentiableAt (by norm_num)).hasDerivAt
    have hd_dh : HasDerivAt (deriv h) (deriv (deriv h) t) t :=
      ((hh_deriv.contDiffAt (hU.mem_nhds htU)).differentiableAt one_ne_zero).hasDerivAt
    have hd_lin : HasDerivAt (fun s : ℝ ↦ ŷ - s) (-1) t := (hasDerivAt_id t).const_sub ŷ
    convert (hd_h.const_sub (h ŷ)).sub (hd_dh.mul hd_lin) using 1
    ring
  have hŷ_mem : ŷ ∈ Set.Icc ŷ y := Set.left_mem_Icc.mpr hy.1
  have hy_mem : y ∈ Set.Icc ŷ y := Set.right_mem_Icc.mpr hy.1
  have hφ_ŷ : φ ŷ = 0 := by simp [φ]
  have hφ_nonneg : 0 ≤ φ y := by
    have hmono := monotoneOn_of_hasDerivAt_nonneg_on (convex_Icc ŷ y) hφ_deriv fun t ht ↦
      mul_nonneg (hderiv2_nonneg t (hsub ht)) (sub_nonneg.mpr ht.1)
    simpa [hφ_ŷ] using hmono hŷ_mem hy_mem hy.1
  have hφ_le : φ y ≤ M / 2 * (y - ŷ) ^ 2 := by
    let ψ : ℝ → ℝ := fun t ↦ M / 2 * (t - ŷ) ^ 2 - φ t
    have hψ_deriv : ∀ t ∈ Set.Icc ŷ y,
        HasDerivAt ψ ((M - deriv (deriv h) t) * (t - ŷ)) t := by
      intro t ht
      have hd_sq : HasDerivAt (fun s : ℝ ↦ M / 2 * (s - ŷ) ^ 2) (M * (t - ŷ)) t := by
        have hd_sub : HasDerivAt (fun s : ℝ ↦ s - ŷ) 1 t := (hasDerivAt_id t).sub_const ŷ
        convert (hd_sub.pow 2).const_mul (M / 2) using 1
        ring
      convert hd_sq.sub (hφ_deriv t ht) using 1
      ring
    have hmono := monotoneOn_of_hasDerivAt_nonneg_on (convex_Icc ŷ y) hψ_deriv fun t ht ↦ by
      have hle_M : deriv (deriv h) t ≤ M :=
        (le_abs_self _).trans (hM t (hsub ht))
      exact mul_nonneg (sub_nonneg.mpr hle_M) (sub_nonneg.mpr ht.1)
    exact sub_nonneg.mp (by simpa [ψ, hφ_ŷ] using hmono hŷ_mem hy_mem hy.1)
  have hyU : y ∈ U := hJ hy
  have hd_y : DifferentiableAt ℝ h y :=
    (hh.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by norm_num)
  have hdy_ne : deriv h y ≠ 0 := (hderiv_pos y hy).ne'
  have hφ_eq : φ y = deriv h y * (newtonStep h y - ŷ) := by
    rw [newtonStep_eq_sub_div_deriv hd_y]
    dsimp [φ]
    rw [hroot]
    field_simp [hdy_ne]
    ring
  rw [hφ_eq] at hφ_nonneg hφ_le
  exact ⟨hφ_nonneg, hφ_le⟩

/-- One-step interval invariance and decrease on `J = Set.Icc ŷ b ⊆ U` when `h` is `C^2` on the
open set `U` with `h ŷ = 0`, `0 < deriv h` on `J`, and `0 ≤ deriv (deriv h)` on `J`: for every
`y ∈ Set.Icc ŷ b`, `ŷ ≤ newtonStep h y` and `newtonStep h y ≤ y`. -/
theorem newtonStep_bounds_Icc_right_pos {U : Set ℝ} {h : ℝ → ℝ} {ŷ b : ℝ}
    (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) (hroot : h ŷ = 0) (hle : ŷ ≤ b)
    (hJ : Set.Icc ŷ b ⊆ U) (hderiv_pos : ∀ y ∈ Set.Icc ŷ b, 0 < deriv h y)
    (hderiv2_nonneg : ∀ y ∈ Set.Icc ŷ b, 0 ≤ deriv (deriv h) y)
    {y : ℝ} (hy : y ∈ Set.Icc ŷ b) :
    ŷ ≤ newtonStep h y ∧ newtonStep h y ≤ y := by
  have hh_deriv : ContDiffOn ℝ 1 (deriv h) U := hh.deriv_of_isOpen hU (by norm_num)
  have hcont_d2 : ContinuousOn (fun x ↦ |deriv (deriv h) x|) (Set.Icc ŷ b) :=
    (hh_deriv.continuousOn_deriv_of_isOpen hU le_rfl).mono hJ |>.abs
  have hbdd : BddAbove ((fun x ↦ |deriv (deriv h) x|) '' Set.Icc ŷ b) :=
    (isCompact_Icc.image_of_continuousOn hcont_d2).bddAbove
  have hM : ∀ x ∈ Set.Icc ŷ b,
      |deriv (deriv h) x| ≤ sSup ((fun z ↦ |deriv (deriv h) z|) '' Set.Icc ŷ b) :=
    fun x hx ↦ le_csSup hbdd (Set.mem_image_of_mem _ hx)
  have hmul := (newtonStep_sub_root_mul_deriv_bounds hU hh hroot hJ hderiv_pos
    hderiv2_nonneg hM hy).1
  have hdy_pos : 0 < deriv h y := hderiv_pos y hy
  have hlower : ŷ ≤ newtonStep h y := by
    have hsub_nonneg : 0 ≤ newtonStep h y - ŷ :=
      nonneg_of_mul_nonneg_right hmul hdy_pos
    linarith
  have hstrict : StrictMonoOn h (Set.Icc ŷ b) :=
    strictMonoOn_of_deriv_pos (convex_Icc ŷ b) (hh.continuousOn.mono hJ)
      fun x hx ↦ hderiv_pos x (interior_subset hx)
  have hhy_nonneg : 0 ≤ h y := by
    have hle_h := hstrict.monotoneOn (Set.left_mem_Icc.mpr hle) hy hy.1
    rwa [hroot] at hle_h
  have hd_y : DifferentiableAt ℝ h y :=
    (hh.contDiffAt (hU.mem_nhds (hJ hy))).differentiableAt (by norm_num)
  have hupper : newtonStep h y ≤ y := by
    rw [newtonStep_eq_sub_div_deriv hd_y]
    linarith [div_nonneg hhy_nonneg hdy_pos.le]
  exact ⟨hlower, hupper⟩

/-- One-step interval invariance and decrease on `J = Set.Icc ŷ b ⊆ U` when either
(`0 < deriv h` and `0 ≤ deriv (deriv h)` on `J`) or (`deriv h < 0` and `deriv (deriv h) ≤ 0` on
`J`). -/
theorem newtonStep_bounds_right {U : Set ℝ} {h : ℝ → ℝ} {ŷ b : ℝ}
    (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) (hroot : h ŷ = 0) (hle : ŷ ≤ b)
    (hJ : Set.Icc ŷ b ⊆ U)
    (hsign : ((∀ y ∈ Set.Icc ŷ b, 0 < deriv h y) ∧
        ∀ y ∈ Set.Icc ŷ b, 0 ≤ deriv (deriv h) y) ∨
      ((∀ y ∈ Set.Icc ŷ b, deriv h y < 0) ∧
        ∀ y ∈ Set.Icc ŷ b, deriv (deriv h) y ≤ 0))
    {y : ℝ} (hy : y ∈ Set.Icc ŷ b) :
    ŷ ≤ newtonStep h y ∧ newtonStep h y ≤ y := by
  rcases hsign with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · exact newtonStep_bounds_Icc_right_pos hU hh hroot hle hJ hd1 hd2 hy
  · have hres := newtonStep_bounds_Icc_right_pos hU hh.neg (by simp [hroot]) hle hJ
      (fun x hx ↦ by rw [deriv_neg_fun h]; linarith [hd1 x hx])
      (fun x hx ↦ by rw [deriv_neg_fun h, deriv_neg_fun (deriv h)]; linarith [hd2 x hx]) hy
    simpa only [newtonStep_neg] using hres

/-- Transfers the left-hand derivative sign disjunction on `Set.Icc a ŷ` for `h` to the right-hand
derivative sign disjunction on `Set.Icc (-ŷ) (-a)` for `z ↦ h (-z)`. -/
private lemma sign_comp_neg_Icc {h : ℝ → ℝ} {a ŷ : ℝ}
    (hsign : ((∀ y ∈ Set.Icc a ŷ, 0 < deriv h y) ∧
        ∀ y ∈ Set.Icc a ŷ, deriv (deriv h) y ≤ 0) ∨
      ((∀ y ∈ Set.Icc a ŷ, deriv h y < 0) ∧
        ∀ y ∈ Set.Icc a ŷ, 0 ≤ deriv (deriv h) y)) :
    ((∀ z ∈ Set.Icc (-ŷ) (-a), 0 < deriv (fun t ↦ h (-t)) z) ∧
        ∀ z ∈ Set.Icc (-ŷ) (-a), 0 ≤ deriv (deriv (fun t ↦ h (-t))) z) ∨
      ((∀ z ∈ Set.Icc (-ŷ) (-a), deriv (fun t ↦ h (-t)) z < 0) ∧
        ∀ z ∈ Set.Icc (-ŷ) (-a), deriv (deriv (fun t ↦ h (-t))) z ≤ 0) := by
  have hdg : deriv (fun t ↦ h (-t)) = fun z ↦ -deriv h (-z) := funext (deriv_comp_neg_eq h)
  have hddg : ∀ z, deriv (deriv (fun t ↦ h (-t))) z = deriv (deriv h) (-z) := fun z ↦ by
    rw [hdg, deriv_neg_fun (fun t ↦ deriv h (-t))]
    dsimp only
    rw [deriv_comp_neg_eq, neg_neg]
  rcases hsign with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · right
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hdg]; linarith [hd1 (-z) ⟨le_neg.mp hz.2, neg_le.mp hz.1⟩]
    · rw [hddg]; exact hd2 (-z) ⟨le_neg.mp hz.2, neg_le.mp hz.1⟩
  · left
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hdg]; linarith [hd1 (-z) ⟨le_neg.mp hz.2, neg_le.mp hz.1⟩]
    · rw [hddg]; exact hd2 (-z) ⟨le_neg.mp hz.2, neg_le.mp hz.1⟩

/-- One-step interval invariance and increase on `J = Set.Icc a ŷ ⊆ U` when either
(`0 < deriv h` and `deriv (deriv h) ≤ 0` on `J`) or (`deriv h < 0` and `0 ≤ deriv (deriv h)` on
`J`). -/
theorem newtonStep_bounds_left {U : Set ℝ} {h : ℝ → ℝ} {a ŷ : ℝ}
    (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) (hroot : h ŷ = 0) (hle : a ≤ ŷ)
    (hJ : Set.Icc a ŷ ⊆ U)
    (hsign : ((∀ y ∈ Set.Icc a ŷ, 0 < deriv h y) ∧
        ∀ y ∈ Set.Icc a ŷ, deriv (deriv h) y ≤ 0) ∨
      ((∀ y ∈ Set.Icc a ŷ, deriv h y < 0) ∧
        ∀ y ∈ Set.Icc a ŷ, 0 ≤ deriv (deriv h) y))
    {y : ℝ} (hy : y ∈ Set.Icc a ŷ) :
    y ≤ newtonStep h y ∧ newtonStep h y ≤ ŷ := by
  let U' : Set ℝ := (fun z : ℝ ↦ -z) ⁻¹' U
  let g : ℝ → ℝ := fun z ↦ h (-z)
  have hU' : IsOpen U' := hU.preimage continuous_neg
  have hg : ContDiffOn ℝ 2 g U' := hh.comp contDiff_neg.contDiffOn fun _ hz ↦ hz
  have hJ' : Set.Icc (-ŷ) (-a) ⊆ U' := fun z hz ↦
    show -z ∈ U from hJ ⟨le_neg.mp hz.2, neg_le.mp hz.1⟩
  have hz : -y ∈ Set.Icc (-ŷ) (-a) := ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
  have hres := newtonStep_bounds_right hU' hg (by simp [g, hroot]) (neg_le_neg hle)
    hJ' (sign_comp_neg_Icc hsign) hz
  rw [show newtonStep g (-y) = -newtonStep h y by simp [g]] at hres
  exact ⟨neg_le_neg_iff.mp hres.2, neg_le_neg_iff.mp hres.1⟩

/-- **Global monotone and quadratic convergence of univariate Newton–Raphson iteration** (positive
monotone convex base case): if `h : ℝ → ℝ` is `C^2` on an open set `U` containing
`J = Set.Icc ŷ b` (`ŷ ≤ b`) with `h ŷ = 0`, `0 < deriv h` on `J`, and `0 ≤ deriv (deriv h)` on
`J`, then there exists a uniform constant `C > 0` such that for every initial iterate `y₀ ∈ J`,
`newtonIter h y₀` remains in `J`, decreases monotonically (`Antitone`), converges to `ŷ`, and
satisfies `|y_{k+1} - ŷ| ≤ C * |y_k - ŷ| ^ 2` for all `k : ℕ`. -/
theorem newtonIter_converges_quadratically_Icc_right_pos {U : Set ℝ} {h : ℝ → ℝ}
    {ŷ b : ℝ} (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) (hroot : h ŷ = 0)
    (hle : ŷ ≤ b) (hJ : Set.Icc ŷ b ⊆ U)
    (hderiv_pos : ∀ y ∈ Set.Icc ŷ b, 0 < deriv h y)
    (hderiv2_nonneg : ∀ y ∈ Set.Icc ŷ b, 0 ≤ deriv (deriv h) y) :
    ∃ C > 0, ∀ y₀ ∈ Set.Icc ŷ b,
      (∀ k, newtonIter h y₀ k ∈ Set.Icc ŷ b) ∧
      Antitone (newtonIter h y₀) ∧
      Tendsto (newtonIter h y₀) atTop (𝓝 ŷ) ∧
      ∀ k, |newtonIter h y₀ (k + 1) - ŷ| ≤
        C * |newtonIter h y₀ k - ŷ| ^ 2 := by
  have hh_deriv : ContDiffOn ℝ 1 (deriv h) U := hh.deriv_of_isOpen hU (by norm_num)
  have hcont_d2 : ContinuousOn (fun x ↦ |deriv (deriv h) x|) (Set.Icc ŷ b) :=
    (hh_deriv.continuousOn_deriv_of_isOpen hU le_rfl).mono hJ |>.abs
  have hbdd : BddAbove ((fun x ↦ |deriv (deriv h) x|) '' Set.Icc ŷ b) :=
    (isCompact_Icc.image_of_continuousOn hcont_d2).bddAbove
  let M : ℝ := sSup ((fun z ↦ |deriv (deriv h) z|) '' Set.Icc ŷ b)
  have hM : ∀ x ∈ Set.Icc ŷ b, |deriv (deriv h) x| ≤ M :=
    fun x hx ↦ le_csSup hbdd (Set.mem_image_of_mem _ hx)
  have hŷ_mem : ŷ ∈ Set.Icc ŷ b := Set.left_mem_Icc.mpr hle
  have hm_pos : 0 < deriv h ŷ := hderiv_pos ŷ hŷ_mem
  have hdh_mono : MonotoneOn (deriv h) (Set.Icc ŷ b) :=
    monotoneOn_of_hasDerivAt_nonneg_on (convex_Icc ŷ b)
      (fun x hx ↦
        ((hh_deriv.contDiffAt (hU.mem_nhds (hJ hx))).differentiableAt one_ne_zero).hasDerivAt)
      hderiv2_nonneg
  let C : ℝ := max (M / (2 * deriv h ŷ)) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hquad_step : ∀ y ∈ Set.Icc ŷ b,
      |newtonStep h y - ŷ| ≤ C * |y - ŷ| ^ 2 := by
    intro y hy
    obtain ⟨hnonneg, hupper⟩ := newtonStep_sub_root_mul_deriv_bounds hU hh hroot hJ
      hderiv_pos hderiv2_nonneg hM hy
    have hstep_ge : 0 ≤ newtonStep h y - ŷ :=
      nonneg_of_mul_nonneg_right hnonneg (hderiv_pos y hy)
    have hm_le : deriv h ŷ ≤ deriv h y := hdh_mono hŷ_mem hy hy.1
    have hmul_le : deriv h ŷ * (newtonStep h y - ŷ) ≤ M / 2 * (y - ŷ) ^ 2 :=
      (mul_le_mul_of_nonneg_right hm_le hstep_ge).trans hupper
    have hdiv_le :
        newtonStep h y - ŷ ≤ M / (2 * deriv h ŷ) * (y - ŷ) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    rw [abs_of_nonneg hstep_ge, sq_abs]
    exact hdiv_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hstrict : StrictMonoOn h (Set.Icc ŷ b) :=
    strictMonoOn_of_deriv_pos (convex_Icc ŷ b) (hh.continuousOn.mono hJ)
      fun x hx ↦ hderiv_pos x (interior_subset hx)
  refine ⟨C, hC_pos, fun y₀ hy₀ ↦ ?_⟩
  have hmem_and_step : ∀ k, newtonIter h y₀ k ∈ Set.Icc ŷ b ∧
      newtonIter h y₀ (k + 1) ≤ newtonIter h y₀ k := by
    intro k
    induction k with
    | zero =>
      have hb := newtonStep_bounds_Icc_right_pos hU hh hroot hle hJ hderiv_pos hderiv2_nonneg hy₀
      exact ⟨hy₀, by simpa using hb.2⟩
    | succ k ih =>
      have hb_k := newtonStep_bounds_Icc_right_pos hU hh hroot hle hJ
        hderiv_pos hderiv2_nonneg ih.1
      have hmem_k1 : newtonIter h y₀ (k + 1) ∈ Set.Icc ŷ b := by
        rw [newtonIter_succ]
        exact ⟨hb_k.1, hb_k.2.trans ih.1.2⟩
      have hb_k1 := newtonStep_bounds_Icc_right_pos hU hh hroot hle hJ
        hderiv_pos hderiv2_nonneg hmem_k1
      exact ⟨hmem_k1, by simpa using hb_k1.2⟩
  have hmem : ∀ k, newtonIter h y₀ k ∈ Set.Icc ŷ b :=
    fun k ↦ (hmem_and_step k).1
  have hanti : Antitone (newtonIter h y₀) :=
    antitone_nat_of_succ_le fun k ↦ (hmem_and_step k).2
  have hbdd_seq : BddBelow (Set.range (newtonIter h y₀)) :=
    ⟨ŷ, by rintro _ ⟨k, rfl⟩; exact (hmem k).1⟩
  have htend_L : Tendsto (newtonIter h y₀) atTop
      (𝓝 (⨅ k, newtonIter h y₀ k)) :=
    tendsto_atTop_ciInf hanti hbdd_seq
  set L := ⨅ k, newtonIter h y₀ k
  have hL_mem : L ∈ Set.Icc ŷ b :=
    isClosed_Icc.mem_of_tendsto htend_L (Eventually.of_forall hmem)
  have hL_U : L ∈ U := hJ hL_mem
  have hcont_h_L : ContinuousAt h L := (hh.contDiffAt (hU.mem_nhds hL_U)).continuousAt
  have hcont_dh_L : ContinuousAt (deriv h) L :=
    (hh_deriv.contDiffAt (hU.mem_nhds hL_U)).continuousAt
  have hrec : ∀ k, newtonIter h y₀ (k + 1) =
      newtonIter h y₀ k - h (newtonIter h y₀ k) /
        deriv h (newtonIter h y₀ k) := by
    intro k
    have hd_k : DifferentiableAt ℝ h (newtonIter h y₀ k) :=
      (hh.contDiffAt (hU.mem_nhds (hJ (hmem k)))).differentiableAt (by norm_num)
    rw [newtonIter_succ, newtonStep_eq_sub_div_deriv hd_k]
  have htend_lhs : Tendsto (fun k ↦ newtonIter h y₀ (k + 1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr htend_L
  have htend_rhs : Tendsto (fun k ↦ newtonIter h y₀ k -
      h (newtonIter h y₀ k) / deriv h (newtonIter h y₀ k))
      atTop (𝓝 (L - h L / deriv h L)) :=
    htend_L.sub ((hcont_h_L.tendsto.comp htend_L).div
      (hcont_dh_L.tendsto.comp htend_L) (hderiv_pos L hL_mem).ne')
  have hfp : L = L - h L / deriv h L :=
    tendsto_nhds_unique htend_lhs (htend_rhs.congr fun k ↦ (hrec k).symm)
  have hhL : h L = 0 := by
    have hdiv_zero : h L / deriv h L = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv_zero).resolve_right (hderiv_pos L hL_mem).ne'
  have hL_eq : L = ŷ := hstrict.injOn hL_mem hŷ_mem (hhL.trans hroot.symm)
  refine ⟨hmem, hanti, hL_eq ▸ htend_L, fun k ↦ ?_⟩
  rw [newtonIter_succ]
  exact hquad_step (newtonIter h y₀ k) (hmem k)

/-- **Global monotone and quadratic convergence of univariate Newton–Raphson iteration** on a
right-hand interval `J = Set.Icc ŷ b ⊆ U` (`ŷ ≤ b`): if `h : ℝ → ℝ` is `C^2` on an open set `U`
with `h ŷ = 0` and either (`0 < deriv h` and `0 ≤ deriv (deriv h)` on `J`) or (`deriv h < 0` and
`deriv (deriv h) ≤ 0` on `J`), then there exists a uniform constant `C > 0` such that for every
`y₀ ∈ J`, `newtonIter h y₀` remains in `J`, decreases monotonically, converges to `ŷ`, and
satisfies `|y_{k+1} - ŷ| ≤ C * |y_k - ŷ| ^ 2` for all `k : ℕ`. -/
theorem newtonIter_converges_quadratically_right {U : Set ℝ} {h : ℝ → ℝ}
    {ŷ b : ℝ} (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) (hroot : h ŷ = 0)
    (hle : ŷ ≤ b) (hJ : Set.Icc ŷ b ⊆ U)
    (hsign : ((∀ y ∈ Set.Icc ŷ b, 0 < deriv h y) ∧
        ∀ y ∈ Set.Icc ŷ b, 0 ≤ deriv (deriv h) y) ∨
      ((∀ y ∈ Set.Icc ŷ b, deriv h y < 0) ∧
        ∀ y ∈ Set.Icc ŷ b, deriv (deriv h) y ≤ 0)) :
    ∃ C > 0, ∀ y₀ ∈ Set.Icc ŷ b,
      (∀ k, newtonIter h y₀ k ∈ Set.Icc ŷ b) ∧
      Antitone (newtonIter h y₀) ∧
      Tendsto (newtonIter h y₀) atTop (𝓝 ŷ) ∧
      ∀ k, |newtonIter h y₀ (k + 1) - ŷ| ≤
        C * |newtonIter h y₀ k - ŷ| ^ 2 := by
  rcases hsign with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · exact newtonIter_converges_quadratically_Icc_right_pos hU hh hroot hle hJ hd1 hd2
  · obtain ⟨C, hC_pos, hconv⟩ := newtonIter_converges_quadratically_Icc_right_pos hU hh.neg
      (by simp [hroot]) hle hJ
      (fun y hy ↦ by rw [deriv_neg_fun h]; linarith [hd1 y hy])
      (fun y hy ↦ by rw [deriv_neg_fun h, deriv_neg_fun (deriv h)]; linarith [hd2 y hy])
    refine ⟨C, hC_pos, fun y₀ hy₀ ↦ ?_⟩
    have hiter_eq :
        newtonIter (fun t ↦ -h t) y₀ = newtonIter h y₀ :=
      funext (newtonIter_neg h y₀)
    simpa only [hiter_eq] using hconv y₀ hy₀

/-- **Global monotone and quadratic convergence of univariate Newton–Raphson iteration** on a
left-hand interval `J = Set.Icc a ŷ ⊆ U` (`a ≤ ŷ`): if `h : ℝ → ℝ` is `C^2` on an open set `U`
with `h ŷ = 0` and either (`0 < deriv h` and `deriv (deriv h) ≤ 0` on `J`) or (`deriv h < 0` and
`0 ≤ deriv (deriv h)` on `J`), then there exists a uniform constant `C > 0` such that for every
`y₀ ∈ J`, `newtonIter h y₀` remains in `J`, increases monotonically, converges to `ŷ`, and
satisfies `|y_{k+1} - ŷ| ≤ C * |y_k - ŷ| ^ 2` for all `k : ℕ`. -/
theorem newtonIter_converges_quadratically_left {U : Set ℝ} {h : ℝ → ℝ}
    {a ŷ : ℝ} (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) (hroot : h ŷ = 0)
    (hle : a ≤ ŷ) (hJ : Set.Icc a ŷ ⊆ U)
    (hsign : ((∀ y ∈ Set.Icc a ŷ, 0 < deriv h y) ∧
        ∀ y ∈ Set.Icc a ŷ, deriv (deriv h) y ≤ 0) ∨
      ((∀ y ∈ Set.Icc a ŷ, deriv h y < 0) ∧
        ∀ y ∈ Set.Icc a ŷ, 0 ≤ deriv (deriv h) y)) :
    ∃ C > 0, ∀ y₀ ∈ Set.Icc a ŷ,
      (∀ k, newtonIter h y₀ k ∈ Set.Icc a ŷ) ∧
      Monotone (newtonIter h y₀) ∧
      Tendsto (newtonIter h y₀) atTop (𝓝 ŷ) ∧
      ∀ k, |newtonIter h y₀ (k + 1) - ŷ| ≤
        C * |newtonIter h y₀ k - ŷ| ^ 2 := by
  let U' : Set ℝ := (fun z : ℝ ↦ -z) ⁻¹' U
  let g : ℝ → ℝ := fun z ↦ h (-z)
  have hU' : IsOpen U' := hU.preimage continuous_neg
  have hg : ContDiffOn ℝ 2 g U' := hh.comp contDiff_neg.contDiffOn fun _ hz ↦ hz
  have hJ' : Set.Icc (-ŷ) (-a) ⊆ U' := fun z hz ↦
    show -z ∈ U from hJ ⟨le_neg.mp hz.2, neg_le.mp hz.1⟩
  obtain ⟨C, hC_pos, hconv⟩ := newtonIter_converges_quadratically_right hU' hg
    (by simp [g, hroot]) (neg_le_neg hle) hJ' (sign_comp_neg_Icc hsign)
  refine ⟨C, hC_pos, fun y₀ hy₀ ↦ ?_⟩
  have hz₀ : -y₀ ∈ Set.Icc (-ŷ) (-a) := ⟨neg_le_neg hy₀.2, neg_le_neg hy₀.1⟩
  obtain ⟨hmem_g, hanti_g, htend_g, hquad_g⟩ := hconv (-y₀) hz₀
  have hiter_eq : ∀ k, newtonIter g (-y₀) k = -newtonIter h y₀ k := fun k ↦ by
    simp [g]
  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_, ?_, fun k ↦ ?_⟩
  · have hm := hmem_g k
    rw [hiter_eq k] at hm
    exact ⟨neg_le_neg_iff.mp hm.2, neg_le_neg_iff.mp hm.1⟩
  · have ha := hanti_g hij
    rw [hiter_eq i, hiter_eq j] at ha
    exact neg_le_neg_iff.mp ha
  · have ht := htend_g.neg
    rw [neg_neg] at ht
    exact ht.congr fun k ↦ by rw [hiter_eq k, neg_neg]
  · have hq := hquad_g k
    rw [hiter_eq (k + 1), hiter_eq k] at hq
    have habs1 : |-newtonIter h y₀ (k + 1) - -ŷ| =
        |newtonIter h y₀ (k + 1) - ŷ| := by
      rw [← abs_neg]; congr 1; ring
    have habs2 : |-newtonIter h y₀ k - -ŷ| =
        |newtonIter h y₀ k - ŷ| := by
      rw [← abs_neg]; congr 1; ring
    rwa [habs1, habs2] at hq

/-- Right-hand monotone and quadratic Newton–Raphson convergence for globally `C^2` functions
`h : ℝ → ℝ` on `Set.Icc ŷ b`. -/
theorem newtonIter_converges_quadratically_right_of_contDiff {h : ℝ → ℝ}
    {ŷ b : ℝ} (hh : ContDiff ℝ 2 h) (hroot : h ŷ = 0) (hle : ŷ ≤ b)
    (hsign : ((∀ y ∈ Set.Icc ŷ b, 0 < deriv h y) ∧
        ∀ y ∈ Set.Icc ŷ b, 0 ≤ deriv (deriv h) y) ∨
      ((∀ y ∈ Set.Icc ŷ b, deriv h y < 0) ∧
        ∀ y ∈ Set.Icc ŷ b, deriv (deriv h) y ≤ 0)) :
    ∃ C > 0, ∀ y₀ ∈ Set.Icc ŷ b,
      (∀ k, newtonIter h y₀ k ∈ Set.Icc ŷ b) ∧
      Antitone (newtonIter h y₀) ∧
      Tendsto (newtonIter h y₀) atTop (𝓝 ŷ) ∧
      ∀ k, |newtonIter h y₀ (k + 1) - ŷ| ≤
        C * |newtonIter h y₀ k - ŷ| ^ 2 :=
  newtonIter_converges_quadratically_right isOpen_univ hh.contDiffOn hroot hle
    (Set.subset_univ _) hsign

/-- Left-hand monotone and quadratic Newton–Raphson convergence for globally `C^2` functions
`h : ℝ → ℝ` on `Set.Icc a ŷ`. -/
theorem newtonIter_converges_quadratically_left_of_contDiff {h : ℝ → ℝ}
    {a ŷ : ℝ} (hh : ContDiff ℝ 2 h) (hroot : h ŷ = 0) (hle : a ≤ ŷ)
    (hsign : ((∀ y ∈ Set.Icc a ŷ, 0 < deriv h y) ∧
        ∀ y ∈ Set.Icc a ŷ, deriv (deriv h) y ≤ 0) ∨
      ((∀ y ∈ Set.Icc a ŷ, deriv h y < 0) ∧
        ∀ y ∈ Set.Icc a ŷ, 0 ≤ deriv (deriv h) y)) :
    ∃ C > 0, ∀ y₀ ∈ Set.Icc a ŷ,
      (∀ k, newtonIter h y₀ k ∈ Set.Icc a ŷ) ∧
      Monotone (newtonIter h y₀) ∧
      Tendsto (newtonIter h y₀) atTop (𝓝 ŷ) ∧
      ∀ k, |newtonIter h y₀ (k + 1) - ŷ| ≤
        C * |newtonIter h y₀ k - ŷ| ^ 2 :=
  newtonIter_converges_quadratically_left isOpen_univ hh.contDiffOn hroot hle
    (Set.subset_univ _) hsign

end MonotoneConvergence

/-! ### Parameterized monotone root continuity -/

section ParameterizedRoot

/-- General neighborhood-domain root continuity helper: if `s x₀ ∈ 𝓝 (ŷ x₀)` and near `x₀` each
`H x` is strictly increasing on `s x` with zero `ŷ x ∈ s x`, while every fixed `y ∈ s x₀`
eventually stays in `s x` with `x ↦ H x y` continuous at `x₀`, then `ŷ` is continuous at `x₀`. -/
private lemma continuousAt_uniqueRoot_of_strictMonoOn_nhds {X : Type*} [TopologicalSpace X]
    {H : X → ℝ → ℝ} {s : X → Set ℝ} {ŷ : X → ℝ} {x₀ : X}
    (hs₀ : s x₀ ∈ 𝓝 (ŷ x₀))
    (hmono : ∀ᶠ x in 𝓝 x₀, StrictMonoOn (H x) (s x))
    (hmem : ∀ᶠ x in 𝓝 x₀, ŷ x ∈ s x)
    (hroot : ∀ᶠ x in 𝓝 x₀, H x (ŷ x) = 0)
    (hdom : ∀ y ∈ s x₀, ∀ᶠ x in 𝓝 x₀, y ∈ s x)
    (hcont : ∀ y ∈ s x₀, ContinuousAt (fun x ↦ H x y) x₀) :
    ContinuousAt ŷ x₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs₀
  let δ : ℝ := min (ε / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hr_pos)
  have hδ_lt_r : δ < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let yLow : ℝ := ŷ x₀ - δ
  let yHigh : ℝ := ŷ x₀ + δ
  have hyLow_s₀ : yLow ∈ s x₀ := hr_sub <| by
    rw [Metric.mem_ball, Real.dist_eq]
    have heq : yLow - ŷ x₀ = -δ := by dsimp [yLow]; ring
    rw [heq, abs_neg, abs_of_pos hδ_pos]
    exact hδ_lt_r
  have hyHigh_s₀ : yHigh ∈ s x₀ := hr_sub <| by
    rw [Metric.mem_ball, Real.dist_eq]
    have heq : yHigh - ŷ x₀ = δ := by dsimp [yHigh]; ring
    rw [heq, abs_of_pos hδ_pos]
    exact hδ_lt_r
  have hmono₀ : StrictMonoOn (H x₀) (s x₀) := hmono.self_of_nhds
  have hmem₀ : ŷ x₀ ∈ s x₀ := hmem.self_of_nhds
  have hroot₀ : H x₀ (ŷ x₀) = 0 := hroot.self_of_nhds
  have hHLow_neg : H x₀ yLow < 0 := by
    rw [← hroot₀]
    exact hmono₀ hyLow_s₀ hmem₀ (by dsimp [yLow]; linarith)
  have hHHigh_pos : 0 < H x₀ yHigh := by
    rw [← hroot₀]
    exact hmono₀ hmem₀ hyHigh_s₀ (by dsimp [yHigh]; linarith)
  have hevLow : ∀ᶠ x in 𝓝 x₀, H x yLow < 0 :=
    (hcont yLow hyLow_s₀).eventually (gt_mem_nhds hHLow_neg)
  have hevHigh : ∀ᶠ x in 𝓝 x₀, 0 < H x yHigh :=
    (hcont yHigh hyHigh_s₀).eventually (lt_mem_nhds hHHigh_pos)
  filter_upwards [hmono, hmem, hroot, hdom yLow hyLow_s₀, hdom yHigh hyHigh_s₀, hevLow, hevHigh]
    with x hmx hmemx hrx hyLowx hyHighx hltLow hltHigh
  have hgt : yLow < ŷ x := by
    by_contra hle
    push Not at hle
    have hle_H := hmx.monotoneOn hmemx hyLowx hle
    linarith
  have hlt : ŷ x < yHigh := by
    by_contra hge
    push Not at hge
    have hle_H := hmx.monotoneOn hyHighx hmemx hge
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp [yLow] at hgt; linarith, by dsimp [yHigh] at hlt; linarith⟩

/-- **Continuous dependence of parameterized strictly increasing roots** on open intervals
`Set.Ioo (a x) (b x)`: if eventually near `x₀` the map `y ↦ H x y` is strictly increasing on
`Set.Ioo (a x) (b x)` with zero `ŷ x ∈ Set.Ioo (a x) (b x)`, and every fixed
`y ∈ Set.Ioo (a x₀) (b x₀)` eventually remains in `Set.Ioo (a x) (b x)` with `x ↦ H x y`
continuous at `x₀`, then `ŷ` is continuous at `x₀`. -/
theorem continuousAt_uniqueRoot_of_strictMonoOn {X : Type*} [TopologicalSpace X]
    {H : X → ℝ → ℝ} {a b ŷ : X → ℝ} {x₀ : X}
    (hmono : ∀ᶠ x in 𝓝 x₀, StrictMonoOn (H x) (Set.Ioo (a x) (b x)))
    (hmem : ∀ᶠ x in 𝓝 x₀, ŷ x ∈ Set.Ioo (a x) (b x))
    (hroot : ∀ᶠ x in 𝓝 x₀, H x (ŷ x) = 0)
    (hdom : ∀ y ∈ Set.Ioo (a x₀) (b x₀), ∀ᶠ x in 𝓝 x₀, y ∈ Set.Ioo (a x) (b x))
    (hcont : ∀ y ∈ Set.Ioo (a x₀) (b x₀), ContinuousAt (fun x ↦ H x y) x₀) :
    ContinuousAt ŷ x₀ :=
  continuousAt_uniqueRoot_of_strictMonoOn_nhds
    (Ioo_mem_nhds hmem.self_of_nhds.1 hmem.self_of_nhds.2) hmono hmem hroot hdom hcont

/-- **Continuous dependence of parameterized strictly decreasing roots** on open intervals
`Set.Ioo (a x) (b x)`: if eventually near `x₀` the map `y ↦ H x y` is strictly decreasing on
`Set.Ioo (a x) (b x)` with zero `ŷ x ∈ Set.Ioo (a x) (b x)`, and every fixed
`y ∈ Set.Ioo (a x₀) (b x₀)` eventually remains in `Set.Ioo (a x) (b x)` with `x ↦ H x y`
continuous at `x₀`, then `ŷ` is continuous at `x₀`. -/
theorem continuousAt_uniqueRoot_of_strictAntiOn {X : Type*} [TopologicalSpace X]
    {H : X → ℝ → ℝ} {a b ŷ : X → ℝ} {x₀ : X}
    (hanti : ∀ᶠ x in 𝓝 x₀, StrictAntiOn (H x) (Set.Ioo (a x) (b x)))
    (hmem : ∀ᶠ x in 𝓝 x₀, ŷ x ∈ Set.Ioo (a x) (b x))
    (hroot : ∀ᶠ x in 𝓝 x₀, H x (ŷ x) = 0)
    (hdom : ∀ y ∈ Set.Ioo (a x₀) (b x₀), ∀ᶠ x in 𝓝 x₀, y ∈ Set.Ioo (a x) (b x))
    (hcont : ∀ y ∈ Set.Ioo (a x₀) (b x₀), ContinuousAt (fun x ↦ H x y) x₀) :
    ContinuousAt ŷ x₀ :=
  continuousAt_uniqueRoot_of_strictMonoOn (H := fun x y ↦ -H x y)
    (hanti.mono fun _ hx ↦ hx.neg) hmem (hroot.mono fun _ hx ↦ by simp [hx])
    hdom (fun y hy ↦ (hcont y hy).neg)

/-- **Continuous dependence of parameterized strictly monotone roots** (allowing `H x` to be
either strictly increasing or strictly decreasing at each parameter `x ∈ W` on an open set
`W ⊆ X`). -/
theorem continuousAt_uniqueRoot_of_strictMonoOn_or_strictAntiOn {X : Type*} [TopologicalSpace X]
    {W : Set X} {H : X → ℝ → ℝ} {a b ŷ : X → ℝ} {x₀ : X}
    (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    (hmono : ∀ x ∈ W, StrictMonoOn (H x) (Set.Ioo (a x) (b x)) ∨
      StrictAntiOn (H x) (Set.Ioo (a x) (b x)))
    (hmem : ∀ x ∈ W, ŷ x ∈ Set.Ioo (a x) (b x))
    (hroot : ∀ x ∈ W, H x (ŷ x) = 0)
    (hdom : ∀ y ∈ Set.Ioo (a x₀) (b x₀), ∀ᶠ x in 𝓝 x₀, y ∈ Set.Ioo (a x) (b x))
    (hcont : ∀ y ∈ Set.Ioo (a x₀) (b x₀), ContinuousAt (fun x ↦ H x y) x₀) :
    ContinuousAt ŷ x₀ := by
  have hW_nhds : W ∈ 𝓝 x₀ := hW.mem_nhds hx₀
  have hy₂_mem : ŷ x₀ ∈ Set.Ioo (a x₀) (b x₀) := hmem x₀ hx₀
  let y₁ : ℝ := (a x₀ + ŷ x₀) / 2
  have hy₁_mem : y₁ ∈ Set.Ioo (a x₀) (b x₀) :=
    ⟨by dsimp [y₁]; linarith [hy₂_mem.1], by dsimp [y₁]; linarith [hy₂_mem.1, hy₂_mem.2]⟩
  have hy₁_lt : y₁ < ŷ x₀ := by dsimp [y₁]; linarith [hy₂_mem.1]
  have hev_mem : ∀ᶠ x in 𝓝 x₀, ŷ x ∈ Set.Ioo (a x) (b x) := by
    filter_upwards [hW_nhds] with x hx using hmem x hx
  have hev_root : ∀ᶠ x in 𝓝 x₀, H x (ŷ x) = 0 := by
    filter_upwards [hW_nhds] with x hx using hroot x hx
  rcases hmono x₀ hx₀ with hm₀ | ha₀
  · have hlt₀ : 0 < H x₀ (ŷ x₀) - H x₀ y₁ :=
      sub_pos.mpr (hm₀ hy₁_mem hy₂_mem hy₁_lt)
    have hev_diff : ∀ᶠ x in 𝓝 x₀, 0 < H x (ŷ x₀) - H x y₁ :=
      ((hcont (ŷ x₀) hy₂_mem).sub (hcont y₁ hy₁_mem)).eventually (lt_mem_nhds hlt₀)
    have hev_mono : ∀ᶠ x in 𝓝 x₀, StrictMonoOn (H x) (Set.Ioo (a x) (b x)) := by
      filter_upwards [hW_nhds, hdom y₁ hy₁_mem, hdom (ŷ x₀) hy₂_mem, hev_diff]
        with x hx hy₁x hy₂x hpos
      rcases hmono x hx with hmx | hax
      · exact hmx
      · exfalso
        linarith [hax hy₁x hy₂x hy₁_lt]
    exact continuousAt_uniqueRoot_of_strictMonoOn hev_mono hev_mem hev_root hdom hcont
  · have hlt₀ : 0 < H x₀ y₁ - H x₀ (ŷ x₀) :=
      sub_pos.mpr (ha₀ hy₁_mem hy₂_mem hy₁_lt)
    have hev_diff : ∀ᶠ x in 𝓝 x₀, 0 < H x y₁ - H x (ŷ x₀) :=
      ((hcont y₁ hy₁_mem).sub (hcont (ŷ x₀) hy₂_mem)).eventually (lt_mem_nhds hlt₀)
    have hev_anti : ∀ᶠ x in 𝓝 x₀, StrictAntiOn (H x) (Set.Ioo (a x) (b x)) := by
      filter_upwards [hW_nhds, hdom y₁ hy₁_mem, hdom (ŷ x₀) hy₂_mem, hev_diff]
        with x hx hy₁x hy₂x hpos
      rcases hmono x hx with hmx | hax
      · exfalso
        linarith [hmx hy₁x hy₂x hy₁_lt]
      · exact hax
    exact continuousAt_uniqueRoot_of_strictAntiOn hev_anti hev_mem hev_root hdom hcont

/-- Continuity on an open parameter domain `W ⊆ X` for roots of strictly increasing scalar
equations `H x (ŷ x) = 0` on `Set.Ioo (a x) (b x)`. -/
theorem continuousOn_uniqueRoot_of_strictMonoOn {X : Type*} [TopologicalSpace X]
    {W : Set X} {H : X → ℝ → ℝ} {a b ŷ : X → ℝ} (hW : IsOpen W)
    (hmono : ∀ x ∈ W, StrictMonoOn (H x) (Set.Ioo (a x) (b x)))
    (hmem : ∀ x ∈ W, ŷ x ∈ Set.Ioo (a x) (b x))
    (hroot : ∀ x ∈ W, H x (ŷ x) = 0)
    (hdom : ∀ x₀ ∈ W, ∀ y ∈ Set.Ioo (a x₀) (b x₀), ∀ᶠ x in 𝓝 x₀, y ∈ Set.Ioo (a x) (b x))
    (hcont : ∀ x₀ ∈ W, ∀ y ∈ Set.Ioo (a x₀) (b x₀), ContinuousAt (fun x ↦ H x y) x₀) :
    ContinuousOn ŷ W := fun x₀ hx₀ ↦
  (continuousAt_uniqueRoot_of_strictMonoOn
    (by filter_upwards [hW.mem_nhds hx₀] with x hx using hmono x hx)
    (by filter_upwards [hW.mem_nhds hx₀] with x hx using hmem x hx)
    (by filter_upwards [hW.mem_nhds hx₀] with x hx using hroot x hx)
    (hdom x₀ hx₀) (hcont x₀ hx₀)).continuousWithinAt

/-- Continuity on an open parameter domain `W ⊆ X` for roots of strictly decreasing scalar
equations `H x (ŷ x) = 0` on `Set.Ioo (a x) (b x)`. -/
theorem continuousOn_uniqueRoot_of_strictAntiOn {X : Type*} [TopologicalSpace X]
    {W : Set X} {H : X → ℝ → ℝ} {a b ŷ : X → ℝ} (hW : IsOpen W)
    (hanti : ∀ x ∈ W, StrictAntiOn (H x) (Set.Ioo (a x) (b x)))
    (hmem : ∀ x ∈ W, ŷ x ∈ Set.Ioo (a x) (b x))
    (hroot : ∀ x ∈ W, H x (ŷ x) = 0)
    (hdom : ∀ x₀ ∈ W, ∀ y ∈ Set.Ioo (a x₀) (b x₀), ∀ᶠ x in 𝓝 x₀, y ∈ Set.Ioo (a x) (b x))
    (hcont : ∀ x₀ ∈ W, ∀ y ∈ Set.Ioo (a x₀) (b x₀), ContinuousAt (fun x ↦ H x y) x₀) :
    ContinuousOn ŷ W := fun x₀ hx₀ ↦
  (continuousAt_uniqueRoot_of_strictAntiOn
    (by filter_upwards [hW.mem_nhds hx₀] with x hx using hanti x hx)
    (by filter_upwards [hW.mem_nhds hx₀] with x hx using hmem x hx)
    (by filter_upwards [hW.mem_nhds hx₀] with x hx using hroot x hx)
    (hdom x₀ hx₀) (hcont x₀ hx₀)).continuousWithinAt

/-- Continuous dependence of parameterized strictly increasing roots on open rays
`Set.Ioi (a x) = (a x, +∞)`. -/
theorem continuousAt_uniqueRoot_of_strictMonoOn_Ioi {X : Type*} [TopologicalSpace X]
    {H : X → ℝ → ℝ} {a ŷ : X → ℝ} {x₀ : X}
    (hmono : ∀ᶠ x in 𝓝 x₀, StrictMonoOn (H x) (Set.Ioi (a x)))
    (hmem : ∀ᶠ x in 𝓝 x₀, a x < ŷ x)
    (hroot : ∀ᶠ x in 𝓝 x₀, H x (ŷ x) = 0)
    (hdom : ∀ y > a x₀, ∀ᶠ x in 𝓝 x₀, a x < y)
    (hcont : ∀ y > a x₀, ContinuousAt (fun x ↦ H x y) x₀) :
    ContinuousAt ŷ x₀ :=
  continuousAt_uniqueRoot_of_strictMonoOn_nhds (s := fun x ↦ Set.Ioi (a x))
    (Ioi_mem_nhds hmem.self_of_nhds) hmono hmem hroot hdom hcont

/-- Continuous dependence of parameterized strictly decreasing roots on open rays
`Set.Ioi (a x) = (a x, +∞)`. -/
theorem continuousAt_uniqueRoot_of_strictAntiOn_Ioi {X : Type*} [TopologicalSpace X]
    {H : X → ℝ → ℝ} {a ŷ : X → ℝ} {x₀ : X}
    (hanti : ∀ᶠ x in 𝓝 x₀, StrictAntiOn (H x) (Set.Ioi (a x)))
    (hmem : ∀ᶠ x in 𝓝 x₀, a x < ŷ x)
    (hroot : ∀ᶠ x in 𝓝 x₀, H x (ŷ x) = 0)
    (hdom : ∀ y > a x₀, ∀ᶠ x in 𝓝 x₀, a x < y)
    (hcont : ∀ y > a x₀, ContinuousAt (fun x ↦ H x y) x₀) :
    ContinuousAt ŷ x₀ :=
  continuousAt_uniqueRoot_of_strictMonoOn_Ioi (H := fun x y ↦ -H x y)
    (hanti.mono fun _ hx ↦ hx.neg) hmem (hroot.mono fun _ hx ↦ by simp [hx])
    hdom (fun y hy ↦ (hcont y hy).neg)

/-- Continuity on an open parameter domain `W ⊆ X` for roots of strictly increasing scalar
equations `H x (ŷ x) = 0` on open rays `Set.Ioi (a x) = (a x, +∞)`. -/
theorem continuousOn_uniqueRoot_of_strictMonoOn_Ioi {X : Type*} [TopologicalSpace X]
    {W : Set X} {H : X → ℝ → ℝ} {a ŷ : X → ℝ} (hW : IsOpen W)
    (hmono : ∀ x ∈ W, StrictMonoOn (H x) (Set.Ioi (a x)))
    (hmem : ∀ x ∈ W, a x < ŷ x)
    (hroot : ∀ x ∈ W, H x (ŷ x) = 0)
    (hdom : ∀ x₀ ∈ W, ∀ y > a x₀, ∀ᶠ x in 𝓝 x₀, a x < y)
    (hcont : ∀ x₀ ∈ W, ∀ y > a x₀, ContinuousAt (fun x ↦ H x y) x₀) :
    ContinuousOn ŷ W := fun x₀ hx₀ ↦
  (continuousAt_uniqueRoot_of_strictMonoOn_Ioi
    (by filter_upwards [hW.mem_nhds hx₀] with x hx using hmono x hx)
    (by filter_upwards [hW.mem_nhds hx₀] with x hx using hmem x hx)
    (by filter_upwards [hW.mem_nhds hx₀] with x hx using hroot x hx)
    (hdom x₀ hx₀) (hcont x₀ hx₀)).continuousWithinAt

/-- Continuity on an open parameter domain `W ⊆ X` for roots of strictly decreasing scalar
equations `H x (ŷ x) = 0` on open rays `Set.Ioi (a x) = (a x, +∞)`. -/
theorem continuousOn_uniqueRoot_of_strictAntiOn_Ioi {X : Type*} [TopologicalSpace X]
    {W : Set X} {H : X → ℝ → ℝ} {a ŷ : X → ℝ} (hW : IsOpen W)
    (hanti : ∀ x ∈ W, StrictAntiOn (H x) (Set.Ioi (a x)))
    (hmem : ∀ x ∈ W, a x < ŷ x)
    (hroot : ∀ x ∈ W, H x (ŷ x) = 0)
    (hdom : ∀ x₀ ∈ W, ∀ y > a x₀, ∀ᶠ x in 𝓝 x₀, a x < y)
    (hcont : ∀ x₀ ∈ W, ∀ y > a x₀, ContinuousAt (fun x ↦ H x y) x₀) :
    ContinuousOn ŷ W := fun x₀ hx₀ ↦
  (continuousAt_uniqueRoot_of_strictAntiOn_Ioi
    (by filter_upwards [hW.mem_nhds hx₀] with x hx using hanti x hx)
    (by filter_upwards [hW.mem_nhds hx₀] with x hx using hmem x hx)
    (by filter_upwards [hW.mem_nhds hx₀] with x hx using hroot x hx)
    (hdom x₀ hx₀) (hcont x₀ hx₀)).continuousWithinAt

end ParameterizedRoot

/-! ### Concrete quadratic convergence and sharpness witnesses -/

section Witnesses

private lemma deriv_sq_sub_two :
    deriv (fun y : ℝ ↦ y ^ 2 - 2) = fun y ↦ 2 * y := by
  ext y
  exact ((hasDerivAt_pow 2 y).sub_const 2 |>.congr_deriv (by ring)).deriv

private lemma deriv_deriv_sq_sub_two :
    deriv (deriv (fun y : ℝ ↦ y ^ 2 - 2)) = fun _ ↦ 2 := by
  rw [deriv_sq_sub_two]
  ext y
  exact (((hasDerivAt_id y).const_mul 2).congr_deriv (by ring)).deriv

/-- Positive witness for `newtonIter_converges_quadratically_Icc_right_pos`: on `J = [√2, 2]`,
Newton–Raphson iteration for `h(y) = y ^ 2 - 2` started at `y₀ = 2` stays in `[√2, 2]`,
decreases monotonically, and converges quadratically to `√2`. -/
theorem newtonIter_sq_sub_two_converges_quadratically :
    ∃ C > 0,
      (∀ k, newtonIter (fun y : ℝ ↦ y ^ 2 - 2) 2 k ∈ Set.Icc (Real.sqrt 2) 2) ∧
      Antitone (newtonIter (fun y : ℝ ↦ y ^ 2 - 2) 2) ∧
      Tendsto (newtonIter (fun y : ℝ ↦ y ^ 2 - 2) 2) atTop (𝓝 (Real.sqrt 2)) ∧
      ∀ k, |newtonIter (fun y : ℝ ↦ y ^ 2 - 2) 2 (k + 1) - Real.sqrt 2| ≤
        C * |newtonIter (fun y : ℝ ↦ y ^ 2 - 2) 2 k - Real.sqrt 2| ^ 2 := by
  have hh : ContDiff ℝ 2 (fun y : ℝ ↦ y ^ 2 - 2) :=
    ((contDiff_id (𝕜 := ℝ) (n := 2)).pow 2).sub contDiff_const
  have hroot : (Real.sqrt 2) ^ 2 - 2 = 0 := by
    rw [Real.sq_sqrt (by norm_num), sub_self]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hle : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨C, hC_pos, hconv⟩ := newtonIter_converges_quadratically_Icc_right_pos
    isOpen_univ hh.contDiffOn hroot hle (Set.subset_univ _)
    (fun y hy ↦ by rw [deriv_sq_sub_two]; linarith [hy.1])
    (fun y _ ↦ by rw [deriv_deriv_sq_sub_two]; norm_num)
  exact ⟨C, hC_pos, hconv 2 (Set.right_mem_Icc.mpr hle)⟩

/-- Sharpness witness for the nonvanishing-derivative hypothesis of
`newtonIter_converges_quadratically_Icc_right_pos`: for `h(y) = y ^ 2 - 2` at the critical point
`y₀ = 0`, `deriv h 0 = 0`, so the classical Newton–Raphson step is undefined. Under Lean's
totalized `0 / 0 = 0` (`ContinuousLinearMap.inverse 0 = 0`) convention in `newtonStep`, every
iterate `newtonIter h 0 k` remains fixed at `0` and fails to converge to `√2`. -/
theorem newtonIter_sq_sub_two_zero_sharpness :
    deriv (fun y : ℝ ↦ y ^ 2 - 2) 0 = 0 ∧
    (∀ k, newtonIter (fun y : ℝ ↦ y ^ 2 - 2) 0 k = 0) ∧
    ¬ Tendsto (newtonIter (fun y : ℝ ↦ y ^ 2 - 2) 0) atTop (𝓝 (Real.sqrt 2)) := by
  have hd0 : deriv (fun y : ℝ ↦ y ^ 2 - 2) 0 = 0 := by
    rw [deriv_sq_sub_two]; ring
  have hstep0 : newtonStep (fun y : ℝ ↦ y ^ 2 - 2) 0 = 0 := by
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).sub_const 2
    rw [HasDerivAt.newtonStep_eq hd, div_zero, sub_zero]
  have hiter0 : ∀ k, newtonIter (fun y : ℝ ↦ y ^ 2 - 2) 0 k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [newtonIter_succ, ih, hstep0]
  refine ⟨hd0, hiter0, fun htend ↦ ?_⟩
  have htend0 : Tendsto (newtonIter (fun y : ℝ ↦ y ^ 2 - 2) 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k ↦ (hiter0 k).symm
  have heq : (0 : ℝ) = Real.sqrt 2 := tendsto_nhds_unique htend0 htend
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

/-- Concrete witness for `continuousAt_uniqueRoot_of_strictMonoOn`: for every `x₀ > 0`, continuity
of `Real.sqrt` at `x₀` follows as the unique positive root `√x ∈ (0, x + 1)` of `y ^ 2 - x = 0`. -/
theorem continuousAt_sqrt_via_uniqueRoot {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousAt Real.sqrt x₀ := by
  refine continuousAt_uniqueRoot_of_strictMonoOn
    (H := fun x y ↦ y ^ 2 - x) (a := fun _ ↦ 0) (b := fun x ↦ x + 1) ?_ ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun x y₁ hy₁ y₂ hy₂ hlt ↦ ?_
    dsimp
    nlinarith [hy₁.1, hy₂.1]
  · filter_upwards [lt_mem_nhds hx₀] with x hx
    refine ⟨Real.sqrt_pos.mpr hx, ?_⟩
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    nlinarith [Real.sqrt_nonneg x]
  · filter_upwards [lt_mem_nhds hx₀] with x hx
    exact sub_eq_zero.mpr (Real.sq_sqrt hx.le)
  · intro y hy
    have hlt_b : y < x₀ + 1 := hy.2
    filter_upwards [(continuousAt_id.add continuousAt_const).eventually (lt_mem_nhds hlt_b)]
      with x hx
    exact ⟨hy.1, hx⟩
  · intro y _
    exact continuousAt_const.sub continuousAt_id

end Witnesses

end PaperLib.Optimization
