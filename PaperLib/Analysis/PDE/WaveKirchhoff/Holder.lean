module

public import PaperLib.Analysis.PDE.WaveKirchhoff.Kirchhoff
public import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform Space-Time Hölder Regularity for the 3D Kirchhoff Wave Evolution

This module establishes uniform temporal, spatial, and joint space-time Hölder continuity estimates
on compact cylinders $[0, T] \times D \subset \mathbb{R} \times \mathbb{R}^3$ for the homogeneous
three-dimensional wave evolution, proved under standard Lean axioms:
$$
  u(t, x) = \partial_t \mathcal{S}_t(v_0)(x) + \mathcal{S}_t(\tilde{v}_0)(x)
  = v_0(x) + \int_0^t \mathcal{S}_s(\Delta v_0)(x)\, ds + \mathcal{S}_t(\tilde{v}_0)(x)
$$
under the Dalang–Sanz-Solé initial-data regularity assumptions ($v_0 \in C^2(\mathbb{R}^3)$ with
$\Delta v_0$ globally $\gamma_1$-Hölder and $\tilde{v}_0$ globally $\gamma_2$-Hölder,
$\gamma_1, \gamma_2 \in (0, 1]$).

1. **Admissible wave initial data** (`PaperLib.MeasureTheory.IsWaveInitialData`):
   - Predicate `IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde : Prop` requiring
     $0 < \gamma_1 \le 1$, $0 < \gamma_2 \le 1$, $v_0 \in C^2(\mathbb{R}^3)$,
     $\Delta v_0 \in C^{0,\gamma_1}(\mathbb{R}^3)$, and
     $\tilde{v}_0 \in C^{0,\gamma_2}(\mathbb{R}^3)$.
   - Constructor from $D^2 v_0 \in C^{0,\gamma_1}(\mathbb{R}^3)$ via
     `TauCeti.norm_laplacian_sub_laplacian_le`.
   - Non-vacuity and non-tautology witnesses: `PaperLib.MeasureTheory.isWaveInitialData_cos_sin`
     ($v_0(x) = \cos(x_0)$, $\tilde{v}_0(x) = \sin(x_0)$, $\gamma_1 = \gamma_2 = 1$) and
     `PaperLib.MeasureTheory.not_isWaveInitialData_zero_norm_sq` ($v_0 = 0$,
     $\tilde{v}_0(x) = \|x\|^2$, which fails global Hölder continuity for every
     $\gamma_2 \in (0, 1]$).
2. **Componentwise Hölder estimates**:
   - Uniform time and space $\alpha$-Hölder bounds on $[0, T] \times D$ for $v_0$,
     `PaperLib.MeasureTheory.kirchhoffLaplacianIntegral v₀`, and
     `PaperLib.MeasureTheory.waveSphereConv · v₀Tilde` for every
     $\alpha \in [0, \min(\gamma_1, \gamma_2)]$, bounded nonempty $D \subset \mathbb{R}^3$, and
     $T > 0$.
3. **Uniform space-time Hölder bounds for Kirchhoff evolutions**:
   - Uniform time-increment, space-increment, and joint space-time `HolderOnWith` estimates on
     $[0, T] \times D$ for both `PaperLib.MeasureTheory.kirchhoffWaveOperator` and
     `PaperLib.MeasureTheory.kirchhoffWaveEvolution`.

## Main definitions

* `PaperLib.MeasureTheory.IsWaveInitialData`: predicate for Hölder-regular 3D wave initial data.

## Main results

* `PaperLib.MeasureTheory.isWaveInitialData_of_holderWith_fderiv_fderiv`: constructor from Hölder
  continuity of the second Fréchet derivative via `TauCeti.norm_laplacian_sub_laplacian_le`.
* `PaperLib.MeasureTheory.isWaveInitialData_cos_sin`,
  `PaperLib.MeasureTheory.not_isWaveInitialData_zero_norm_sq`:
  positive and negative witnesses showing `PaperLib.MeasureTheory.IsWaveInitialData` is nontrivial
  and non-vacuous.
* `PaperLib.MeasureTheory.exists_holderOnWith_of_contDiff_one`,
  `PaperLib.MeasureTheory.exists_waveSphereConv_time_holder`,
  `PaperLib.MeasureTheory.exists_waveSphereConv_space_holder`,
  `PaperLib.MeasureTheory.exists_kirchhoffLaplacianIntegral_time_holder`,
  `PaperLib.MeasureTheory.exists_kirchhoffLaplacianIntegral_space_holder`:
  componentwise uniform Hölder estimates.
* `PaperLib.MeasureTheory.exists_kirchhoffWaveOperator_time_holder`,
  `PaperLib.MeasureTheory.exists_kirchhoffWaveOperator_space_holder`,
  `PaperLib.MeasureTheory.exists_holderOnWith_kirchhoffWaveOperator`: uniform temporal, spatial,
  and joint space-time Hölder bounds for `PaperLib.MeasureTheory.kirchhoffWaveOperator`.
* `PaperLib.MeasureTheory.exists_kirchhoffWaveEvolution_time_holder`,
  `PaperLib.MeasureTheory.exists_kirchhoffWaveEvolution_space_holder`,
  `PaperLib.MeasureTheory.exists_holderOnWith_kirchhoffWaveEvolution`,
  `PaperLib.MeasureTheory.exists_kirchhoffWaveEvolution_joint_holder_real`: uniform temporal,
  spatial, and joint space-time Hölder bounds for `PaperLib.MeasureTheory.kirchhoffWaveEvolution`.

## References

* R. C. Dalang and M. Sanz-Solé, *Hölder-Sobolev regularity of the solution to the stochastic wave
  equation in dimension three*, Mem. Amer. Math. Soc. **199** (2009), no. 931,
  doi:10.1090/memo/0931.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Grad. Stud. Math. **19**, Amer. Math.
  Soc., Providence, RI, 2010, doi:10.1090/gsm/019.
* F. John, *Partial Differential Equations*, Appl. Math. Sci. **1**, Springer, New York, 1971,
  doi:10.1007/978-1-4615-9966-1.
* G. B. Folland, *Introduction to Partial Differential Equations*, Princeton University Press,
  Princeton, NJ, 1976, doi:10.1515/9780691213033.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory
open scoped InnerProductSpace NNReal

namespace PaperLib.MeasureTheory

/-! ### Admissible initial data for the 3D wave equation -/

/-- Regularity predicate for 3D wave initial data `(v₀, v₀Tilde)` with Hölder exponents
`γ₁, γ₂ ∈ (0, 1]`: `v₀` is `C²` on `ℝ³`, `Δ v₀` is globally `γ₁`-Hölder, and `v₀Tilde` is
globally `γ₂`-Hölder. -/
@[expose] def IsWaveInitialData (γ₁ γ₂ : ℝ≥0) (v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  0 < γ₁ ∧ γ₁ ≤ 1 ∧ 0 < γ₂ ∧ γ₂ ≤ 1 ∧ ContDiff ℝ 2 v₀ ∧
    (∃ K₁ : ℝ≥0, HolderWith K₁ γ₁ (Δ v₀)) ∧
    (∃ K₂ : ℝ≥0, HolderWith K₂ γ₂ v₀Tilde)

/-- Definitional formula for `PaperLib.MeasureTheory.IsWaveInitialData`. -/
theorem isWaveInitialData_def (γ₁ γ₂ : ℝ≥0) (v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde ↔
      0 < γ₁ ∧ γ₁ ≤ 1 ∧ 0 < γ₂ ∧ γ₂ ≤ 1 ∧ ContDiff ℝ 2 v₀ ∧
        (∃ K₁ : ℝ≥0, HolderWith K₁ γ₁ (Δ v₀)) ∧
        (∃ K₂ : ℝ≥0, HolderWith K₂ γ₂ v₀Tilde) := Iff.rfl

/-- Characterization lemma for `PaperLib.MeasureTheory.IsWaveInitialData`. -/
@[grind =]
theorem isWaveInitialData_iff (γ₁ γ₂ : ℝ≥0) (v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde ↔
      0 < γ₁ ∧ γ₁ ≤ 1 ∧ 0 < γ₂ ∧ γ₂ ≤ 1 ∧ ContDiff ℝ 2 v₀ ∧
        (∃ K₁ : ℝ≥0, HolderWith K₁ γ₁ (Δ v₀)) ∧
        (∃ K₂ : ℝ≥0, HolderWith K₂ γ₂ v₀Tilde) := Iff.rfl

namespace IsWaveInitialData

variable {γ₁ γ₂ : ℝ≥0} {v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- Positivity of the Laplacian Hölder exponent `γ₁`. -/
theorem gamma₁_pos (h : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde) : 0 < γ₁ := h.1

/-- Upper bound `γ₁ ≤ 1`. -/
theorem gamma₁_le_one (h : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde) : γ₁ ≤ 1 := h.2.1

/-- Positivity of the velocity Hölder exponent `γ₂`. -/
theorem gamma₂_pos (h : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde) : 0 < γ₂ := h.2.2.1

/-- Upper bound `γ₂ ≤ 1`. -/
theorem gamma₂_le_one (h : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde) : γ₂ ≤ 1 := h.2.2.2.1

/-- `C²` regularity of the initial position `v₀`. -/
theorem contDiff (h : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde) : ContDiff ℝ 2 v₀ := h.2.2.2.2.1

/-- Global `γ₁`-Hölder regularity of `Δ v₀`. -/
theorem exists_holderWith_laplacian (h : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde) :
    ∃ K₁ : ℝ≥0, HolderWith K₁ γ₁ (Δ v₀) := h.2.2.2.2.2.1

/-- Global `γ₂`-Hölder regularity of the initial velocity `v₀Tilde`. -/
theorem exists_holderWith_vel (h : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde) :
    ∃ K₂ : ℝ≥0, HolderWith K₂ γ₂ v₀Tilde := h.2.2.2.2.2.2

/-- Continuity of the initial velocity `v₀Tilde` (follows from global `γ₂`-Hölder continuity with
`0 < γ₂`). -/
theorem continuous_vel (h : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde) : Continuous v₀Tilde := by
  obtain ⟨K₂, hK₂⟩ := h.exists_holderWith_vel
  exact hK₂.continuous h.gamma₂_pos

end IsWaveInitialData

/-- If `v₀` is `C²` with globally `γ₁`-Hölder second Fréchet derivative `fderiv ℝ (fderiv ℝ v₀)`
and `v₀Tilde` is globally `γ₂`-Hölder, then `(v₀, v₀Tilde)` satisfies `IsWaveInitialData γ₁ γ₂`
(via `TauCeti.norm_laplacian_sub_laplacian_le`). -/
theorem isWaveInitialData_of_holderWith_fderiv_fderiv {γ₁ γ₂ K₁ K₂ : ℝ≥0}
    {v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ ≤ 1) (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1)
    (hv₀ : ContDiff ℝ 2 v₀)
    (hD₂ : HolderWith K₁ γ₁ (fderiv ℝ (fderiv ℝ v₀)))
    (hv₀Tilde : HolderWith K₂ γ₂ v₀Tilde) :
    IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde := by
  refine ⟨hγ₁0, hγ₁1, hγ₂0, hγ₂1, hv₀, ⟨3 * K₁, ?_⟩, ⟨K₂, hv₀Tilde⟩⟩
  rw [← holderOnWith_univ, holderOnWith_iff_dist_le]
  intro x _ y _
  have hlap := TauCeti.norm_laplacian_sub_laplacian_le v₀ x y
  rw [finrank_euclideanSpace_fin] at hlap
  norm_num at hlap
  have hdist := hD₂.dist_le x y
  rw [dist_eq_norm] at hdist ⊢
  calc
    ‖Δ v₀ x - Δ v₀ y‖ ≤ 3 * ‖fderiv ℝ (fderiv ℝ v₀) x - fderiv ℝ (fderiv ℝ v₀) y‖ := hlap
    _ ≤ 3 * ((K₁ : ℝ) * dist x y ^ (γ₁ : ℝ)) := mul_le_mul_of_nonneg_left hdist (by norm_num)
    _ = ((3 * K₁ : ℝ≥0) : ℝ) * dist x y ^ (γ₁ : ℝ) := by push_cast; ring

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Positive witness for `IsWaveInitialData`: `v₀ x = cos (x 0)`, `v₀Tilde x = sin (x 0)` with
exponents `γ₁ = 1`, `γ₂ = 1`. -/
theorem isWaveInitialData_cos_sin :
    IsWaveInitialData 1 1
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (x 0))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (x 0)) := by
  set p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hv₀ : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (x 0)) :=
    Real.contDiff_cos.comp p₀.contDiff
  have hderiv1 : ∀ x : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (y 0)) x =
        (-Real.sin (x 0)) • p₀ := fun x ↦ by
    have h := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x p₀.hasFDerivAt
    exact h.fderiv
  have hderiv2 : ∀ x : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (y 0))) x =
        ((-Real.cos (x 0)) • p₀).smulRight p₀ := fun x ↦ by
    have hfun : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (y 0)) =
        fun y ↦ (-Real.sin (y 0)) • p₀ := funext hderiv1
    rw [hfun]
    have hsc := ((Real.hasDerivAt_sin (x 0)).neg).comp_hasFDerivAt x p₀.hasFDerivAt
    have hsmul := hsc.smul_const p₀
    have hEq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (-Real.sin (y 0)) • p₀) =
        fun y ↦ ((-Real.sin) ∘ p₀) y • p₀ := by
      ext y
      simp [p₀]
    rw [hEq]
    exact hsmul.fderiv
  have hlap : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (y 0)) =
      fun x ↦ -Real.cos (x 0) := by
    funext x
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 3) ℝ)) x, Fin.sum_univ_three]
    simp [iteratedFDeriv_two_apply, hderiv2 x, p₀, EuclideanSpace.basisFun_apply]
  have hcos_holder : HolderWith 1 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ -Real.cos (x 0)) := by
    rw [← holderOnWith_univ, holderOnWith_iff_dist_le]
    intro x _ y _
    rw [Real.dist_eq, neg_sub_neg, abs_sub_comm]
    have h1 := Real.abs_cos_sub_cos_le (x 0) (y 0)
    have h2 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 3)
    simpa [dist_eq_norm] using h1.trans h2
  have hsin_holder : HolderWith 1 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (x 0)) := by
    rw [← holderOnWith_univ, holderOnWith_iff_dist_le]
    intro x _ y _
    rw [Real.dist_eq]
    have h1 := Real.abs_sin_sub_sin_le (x 0) (y 0)
    have h2 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 3)
    simpa [dist_eq_norm] using h1.trans h2
  refine ⟨zero_lt_one, le_rfl, zero_lt_one, le_rfl, hv₀, ⟨1, ?_⟩, ⟨1, hsin_holder⟩⟩
  rw [hlap]
  exact hcos_holder

/-- Negative witness for `IsWaveInitialData`: `v₀ = 0` and `v₀Tilde x = ‖x‖ ^ 2` fail
`IsWaveInitialData γ₁ γ₂` for every pair of exponents `γ₁, γ₂ : ℝ≥0`, because `‖x‖ ^ 2` is not
globally `γ₂`-Hölder on `ℝ³`. -/
theorem not_isWaveInitialData_zero_norm_sq (γ₁ γ₂ : ℝ≥0) :
    ¬ IsWaveInitialData γ₁ γ₂ (fun _ ↦ 0) (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) := by
  intro h
  obtain ⟨K₂, hK₂⟩ := h.exists_holderWith_vel
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨n, hn⟩ := exists_nat_gt ((K₂ : ℝ))
  have hdist := hK₂.dist_le (((n : ℝ) + 1) • e) ((n : ℝ) • e)
  have hdx : dist (((n : ℝ) + 1) • e) ((n : ℝ) • e) = 1 := by
    rw [dist_eq_norm, ← sub_smul, add_sub_cancel_left, one_smul, he]
  have hfx : dist (‖((n : ℝ) + 1) • e‖ ^ 2) (‖(n : ℝ) • e‖ ^ 2) = 2 * (n : ℝ) + 1 := by
    rw [norm_smul, norm_smul, he, mul_one, mul_one,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg n),
      Real.dist_eq, abs_of_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n])]
    ring
  rw [hdx, hfx, Real.one_rpow, mul_one] at hdist
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### Auxiliary bounded-domain exponent-lowering and `v₀` Hölder bounds -/

/-- On a bounded interval `0 ≤ d ≤ B`, any larger exponent `β ≥ α ≥ 0` satisfies
`d ^ β ≤ B ^ (β - α) * d ^ α`. -/
private lemma rpow_le_mul_rpow_of_le {d B α β : ℝ} (hd0 : 0 ≤ d) (hdB : d ≤ B)
    (hα : 0 ≤ α) (hαβ : α ≤ β) :
    d ^ β ≤ B ^ (β - α) * d ^ α := by
  have hdiff : 0 ≤ β - α := sub_nonneg.mpr hαβ
  calc
    d ^ β = d ^ (β - α) * d ^ α := by
      rw [← Real.rpow_add_of_nonneg hd0 hdiff hα, sub_add_cancel]
    _ ≤ B ^ (β - α) * d ^ α :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd0 hdB hdiff)
        (Real.rpow_nonneg hd0 α)

/-- A `C¹` function `v₀` on `ℝ³` is `α`-Hölder on any bounded nonempty set `D` for every
`α ∈ [0, 1]`. -/
theorem exists_holderOnWith_of_contDiff_one {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hv₀ : ContDiff ℝ 1 v₀) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ≥0, HolderOnWith C α v₀ D := by
  obtain ⟨x₀, _hx₀⟩ := hD
  obtain ⟨R, hR⟩ := hDbdd.subset_closedBall x₀
  set R' : ℝ := max R 0
  have hDR' : D ⊆ Metric.closedBall x₀ R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ R').exists_bound_of_continuousOn
    hv₀.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x₀ R').exists_bound_of_continuousOn
    (hv₀.continuous_fderiv one_ne_zero).continuousOn
  have hM₀_nn : 0 ≤ M₀ :=
    (norm_nonneg _).trans (hM₀ x₀ (Metric.mem_closedBall_self (le_max_right R 0)))
  have hM₁_nn : 0 ≤ M₁ :=
    (norm_nonneg _).trans (hM₁ x₀ (Metric.mem_closedBall_self (le_max_right R 0)))
  let L : ℝ≥0 := ⟨M₁, hM₁_nn⟩
  let M : ℝ≥0 := ⟨M₀, hM₀_nn⟩
  have hlip : LipschitzOnWith L v₀ D := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall x₀ R').norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hv₀.differentiable one_ne_zero z) (fun z hz ↦ hM₁ z hz)
      (hDR' hy) (hDR' hx)
  exact ⟨L + 2 * M, hlip.holderOnWith_of_norm_le (fun x hx ↦ hM₀ x (hDR' hx)) hα⟩

/-! ### Uniform Hölder estimates for `waveSphereConv` and `kirchhoffLaplacianIntegral` -/

/-- **Temporal Hölder bound for `waveSphereConv`.** If `φ` is globally `γ`-Hölder with
`0 < γ ≤ 1`, `0 < T`, and `D ⊂ ℝ³` is bounded and nonempty, then for every `α ≤ γ` there exists
`C ≥ 0` such that `|waveSphereConv t φ x - waveSphereConv s φ x| ≤ C * |t - s| ^ (α : ℝ)`
uniformly for all `s, t ∈ [0, T]` and `x ∈ D`. -/
theorem exists_waveSphereConv_time_holder {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {γ K : ℝ≥0}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hφ : HolderWith K γ φ)
    {T : ℝ} (hT : 0 < T) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) {α : ℝ≥0} (hαγ : α ≤ γ) :
    ∃ C : ℝ≥0, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ D,
      |waveSphereConv t φ x - waveSphereConv s φ x| ≤ (C : ℝ) * |t - s| ^ (α : ℝ) := by
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have hφc : Continuous φ := hφ.continuous hγ0
  have hKcomp : IsCompact (PaperLib.Metric.closedNeighborhood D T) :=
    PaperLib.Metric.isCompact_closedNeighborhood hDbdd hD T
  obtain ⟨M, hM⟩ := hKcomp.exists_bound_of_continuousOn hφc.continuousOn
  have hM_nn : 0 ≤ M := by
    obtain ⟨x₀, hx₀⟩ := hD
    exact (norm_nonneg _).trans
      (hM x₀ (PaperLib.Metric.subset_closedNeighborhood D hT.le hx₀))
  have hα1 : (α : ℝ) ≤ 1 := by exact_mod_cast hαγ.trans hγ1
  set Cval : ℝ := M * T ^ (1 - (α : ℝ)) + T * (K : ℝ) * T ^ ((γ : ℝ) - (α : ℝ))
  have hCval_nn : 0 ≤ Cval := by positivity
  refine ⟨⟨Cval, hCval_nn⟩, fun s hs t ht x hx ↦ ?_⟩
  have hint_t : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      φ (x - t • (u : EuclideanSpace ℝ (Fin 3)))) σ :=
    (hφc.comp (continuous_const.sub
      ((continuous_const_smul t).comp continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_s : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      φ (x - s • (u : EuclideanSpace ℝ (Fin 3)))) σ :=
    (hφc.comp (continuous_const.sub
      ((continuous_const_smul s).comp continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hdecomp : waveSphereConv t φ x - waveSphereConv s φ x =
      (t - s) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ (x - t • (u : EuclideanSpace ℝ (Fin 3))) ∂σ) +
      s * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (φ (x - t • (u : EuclideanSpace ℝ (Fin 3))) -
          φ (x - s • (u : EuclideanSpace ℝ (Fin 3)))) ∂σ) := by
    rw [waveSphereConv_def, waveSphereConv_def, integral_sub hint_t hint_s]
    ring
  have hterm1 : |(t - s) * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      φ (x - t • (u : EuclideanSpace ℝ (Fin 3))) ∂σ| ≤ M * |t - s| := by
    rw [abs_mul]
    have hint_le : |∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ (x - t • (u : EuclideanSpace ℝ (Fin 3))) ∂σ| ≤ M := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := M)
        (Filter.Eventually.of_forall fun u ↦ ?_)).trans (by simp)
      refine hM _ (PaperLib.Metric.sub_mem_closedNeighborhood_of_mem_of_norm_le hx ?_)
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg ht.1]
      exact ht.2
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hint_le (abs_nonneg (t - s))
  have hterm2 : |s * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (φ (x - t • (u : EuclideanSpace ℝ (Fin 3))) -
        φ (x - s • (u : EuclideanSpace ℝ (Fin 3)))) ∂σ| ≤
      T * (K : ℝ) * |t - s| ^ (γ : ℝ) := by
    rw [abs_mul, abs_of_nonneg hs.1]
    have hint_le : |∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (φ (x - t • (u : EuclideanSpace ℝ (Fin 3))) -
          φ (x - s • (u : EuclideanSpace ℝ (Fin 3)))) ∂σ| ≤
        (K : ℝ) * |t - s| ^ (γ : ℝ) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := (K : ℝ) * |t - s| ^ (γ : ℝ))
        (Filter.Eventually.of_forall fun u ↦ ?_)).trans (by simp)
      have hd := hφ.dist_le (x - t • (u : EuclideanSpace ℝ (Fin 3)))
        (x - s • (u : EuclideanSpace ℝ (Fin 3)))
      rw [Real.dist_eq, dist_eq_norm] at hd
      have harg : ‖(x - t • (u : EuclideanSpace ℝ (Fin 3))) -
          (x - s • (u : EuclideanSpace ℝ (Fin 3)))‖ = |t - s| := by
        have heq : (x - t • (u : EuclideanSpace ℝ (Fin 3))) -
            (x - s • (u : EuclideanSpace ℝ (Fin 3))) =
            (-(t - s)) • (u : EuclideanSpace ℝ (Fin 3)) := by
          rw [neg_sub, sub_smul]
          abel
        rw [heq, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, abs_neg]
      rw [harg] at hd
      simpa [Real.norm_eq_abs] using hd
    calc
      s * |∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (φ (x - t • (u : EuclideanSpace ℝ (Fin 3))) -
            φ (x - s • (u : EuclideanSpace ℝ (Fin 3)))) ∂σ|
          ≤ s * ((K : ℝ) * |t - s| ^ (γ : ℝ)) := mul_le_mul_of_nonneg_left hint_le hs.1
      _ ≤ T * ((K : ℝ) * |t - s| ^ (γ : ℝ)) :=
        mul_le_mul_of_nonneg_right hs.2 (by positivity)
      _ = T * (K : ℝ) * |t - s| ^ (γ : ℝ) := by ring
  have hts_le : |t - s| ≤ T := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hpow1 : |t - s| ≤ T ^ (1 - (α : ℝ)) * |t - s| ^ (α : ℝ) := by
    simpa using rpow_le_mul_rpow_of_le (abs_nonneg (t - s)) hts_le α.coe_nonneg hα1
  have hpow2 : |t - s| ^ (γ : ℝ) ≤ T ^ ((γ : ℝ) - (α : ℝ)) * |t - s| ^ (α : ℝ) :=
    rpow_le_mul_rpow_of_le (abs_nonneg (t - s)) hts_le α.coe_nonneg (by exact_mod_cast hαγ)
  rw [hdecomp]
  calc
    |(t - s) * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ (x - t • (u : EuclideanSpace ℝ (Fin 3))) ∂σ) +
      s * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (φ (x - t • (u : EuclideanSpace ℝ (Fin 3))) -
          φ (x - s • (u : EuclideanSpace ℝ (Fin 3)))) ∂σ)|
        ≤ M * |t - s| + T * (K : ℝ) * |t - s| ^ (γ : ℝ) :=
      (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ ≤ M * (T ^ (1 - (α : ℝ)) * |t - s| ^ (α : ℝ)) +
          T * (K : ℝ) * (T ^ ((γ : ℝ) - (α : ℝ)) * |t - s| ^ (α : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hpow1 hM_nn)
        (mul_le_mul_of_nonneg_left hpow2 (by positivity))
    _ = Cval * |t - s| ^ (α : ℝ) := by simp only [Cval]; ring

/-- **Spatial Hölder bound for `waveSphereConv`.** If `φ` is globally `γ`-Hölder with `0 < γ`,
`0 < T`, and `D ⊂ ℝ³` is bounded and nonempty, then for every `α ≤ γ` there exists `C ≥ 0` such
that `|waveSphereConv t φ x - waveSphereConv t φ y| ≤ C * ‖x - y‖ ^ (α : ℝ)` uniformly for all
`t ∈ [0, T]` and `x, y ∈ D`. -/
theorem exists_waveSphereConv_space_holder {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {γ K : ℝ≥0}
    (hγ0 : 0 < γ) (hφ : HolderWith K γ φ)
    {T : ℝ} (hT : 0 < T) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) {α : ℝ≥0} (hαγ : α ≤ γ) :
    ∃ C : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ D, ∀ y ∈ D,
      |waveSphereConv t φ x - waveSphereConv t φ y| ≤ (C : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have hφc : Continuous φ := hφ.continuous hγ0
  obtain ⟨x₀, _hx₀⟩ := hD
  obtain ⟨R, hR⟩ := hDbdd.subset_closedBall x₀
  set B : ℝ := 2 * max R 0 + 1
  set Cval : ℝ := T * (K : ℝ) * B ^ ((γ : ℝ) - (α : ℝ))
  have hCval_nn : 0 ≤ Cval := by positivity
  refine ⟨⟨Cval, hCval_nn⟩, fun t ht x hx y hy ↦ ?_⟩
  have hintx : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      φ (x - t • (u : EuclideanSpace ℝ (Fin 3)))) σ :=
    (hφc.comp (continuous_const.sub
      ((continuous_const_smul t).comp continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hinty : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      φ (y - t • (u : EuclideanSpace ℝ (Fin 3)))) σ :=
    (hφc.comp (continuous_const.sub
      ((continuous_const_smul t).comp continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hxy_le : ‖x - y‖ ≤ B := by
    have hx_le : dist x x₀ ≤ max R 0 := (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
    have hy_le : dist y x₀ ≤ max R 0 := (Metric.mem_closedBall.mp (hR hy)).trans (le_max_left R 0)
    have htri : dist x y ≤ dist x x₀ + dist y x₀ := dist_triangle_right x y x₀
    rw [dist_eq_norm] at htri
    linarith
  have hdiff : |waveSphereConv t φ x - waveSphereConv t φ y| ≤
      T * (K : ℝ) * ‖x - y‖ ^ (γ : ℝ) := by
    rw [waveSphereConv_def, waveSphereConv_def, ← mul_sub, ← integral_sub hintx hinty,
      abs_mul, abs_of_nonneg ht.1]
    have hint_le : |∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (φ (x - t • (u : EuclideanSpace ℝ (Fin 3))) -
          φ (y - t • (u : EuclideanSpace ℝ (Fin 3)))) ∂σ| ≤
        (K : ℝ) * ‖x - y‖ ^ (γ : ℝ) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := (K : ℝ) * ‖x - y‖ ^ (γ : ℝ))
        (Filter.Eventually.of_forall fun u ↦ ?_)).trans (by simp)
      have hd := hφ.dist_le (x - t • (u : EuclideanSpace ℝ (Fin 3)))
        (y - t • (u : EuclideanSpace ℝ (Fin 3)))
      rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] at hd
      simpa [Real.norm_eq_abs] using hd
    calc
      t * |∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (φ (x - t • (u : EuclideanSpace ℝ (Fin 3))) -
            φ (y - t • (u : EuclideanSpace ℝ (Fin 3)))) ∂σ|
          ≤ t * ((K : ℝ) * ‖x - y‖ ^ (γ : ℝ)) := mul_le_mul_of_nonneg_left hint_le ht.1
      _ ≤ T * ((K : ℝ) * ‖x - y‖ ^ (γ : ℝ)) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
      _ = T * (K : ℝ) * ‖x - y‖ ^ (γ : ℝ) := by ring
  have hpow : ‖x - y‖ ^ (γ : ℝ) ≤ B ^ ((γ : ℝ) - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) :=
    rpow_le_mul_rpow_of_le (norm_nonneg _) hxy_le α.coe_nonneg (by exact_mod_cast hαγ)
  calc
    |waveSphereConv t φ x - waveSphereConv t φ y| ≤ T * (K : ℝ) * ‖x - y‖ ^ (γ : ℝ) := hdiff
    _ ≤ T * (K : ℝ) * (B ^ ((γ : ℝ) - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = Cval * ‖x - y‖ ^ (α : ℝ) := by simp only [Cval]; ring

/-- Uniform temporal `α`-Hölder bound for `kirchhoffLaplacianIntegral v₀` on `[0, T] × D` when
`v₀ ∈ C²` and `α ≤ 1`. -/
theorem exists_kirchhoffLaplacianIntegral_time_holder {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hv₀ : ContDiff ℝ 2 v₀) {T : ℝ} (hT : 0 < T) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ D,
      |kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ s x| ≤
        (C : ℝ) * |t - s| ^ (α : ℝ) := by
  have hKcomp : IsCompact (PaperLib.Metric.closedNeighborhood D T) :=
    PaperLib.Metric.isCompact_closedNeighborhood hDbdd hD T
  obtain ⟨M, hM⟩ := hKcomp.exists_bound_of_continuousOn hv₀.continuous_laplacian.continuousOn
  have hM_nn : 0 ≤ M := by
    obtain ⟨x₀, hx₀⟩ := hD
    exact (norm_nonneg _).trans
      (hM x₀ (PaperLib.Metric.subset_closedNeighborhood D hT.le hx₀))
  set Cval : ℝ := T * M * T ^ (1 - (α : ℝ))
  have hCval_nn : 0 ≤ Cval := by positivity
  refine ⟨⟨Cval, hCval_nn⟩, fun s hs t ht x hx ↦ ?_⟩
  have hball : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ y ∈ Metric.closedBall x r, |Δ v₀ y| ≤ M := by
    intro r hr y hy
    have hmem : y ∈ PaperLib.Metric.closedNeighborhood D T :=
      PaperLib.Metric.mem_closedNeighborhood_of_dist_le hx
        ((Metric.mem_closedBall.mp hy).trans hr.2)
    simpa [Real.norm_eq_abs] using hM y hmem
  have hlip : |kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ s x| ≤
      T * M * |t - s| := by
    rcases le_total s t with hst | hts
    · have h := abs_kirchhoffLaplacianIntegral_sub_time_le hv₀ hs.1 hst (hball t ht)
      rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ht.2 hM_nn) (sub_nonneg.mpr hst))
    · have h := abs_kirchhoffLaplacianIntegral_sub_time_le hv₀ ht.1 hts (hball s hs)
      rw [abs_sub_comm (kirchhoffLaplacianIntegral v₀ t x) (kirchhoffLaplacianIntegral v₀ s x),
        abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs.2 hM_nn) (sub_nonneg.mpr hts))
  have hts_le : |t - s| ≤ T := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hpow : |t - s| ≤ T ^ (1 - (α : ℝ)) * |t - s| ^ (α : ℝ) := by
    simpa [Real.rpow_one] using rpow_le_mul_rpow_of_le (abs_nonneg (t - s)) hts_le α.coe_nonneg
      (show (α : ℝ) ≤ 1 by exact_mod_cast hα1)
  calc
    |kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ s x|
        ≤ T * M * |t - s| := hlip
    _ ≤ T * M * (T ^ (1 - (α : ℝ)) * |t - s| ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = Cval * |t - s| ^ (α : ℝ) := by simp only [Cval]; ring

/-- Uniform spatial `α`-Hölder bound for `kirchhoffLaplacianIntegral v₀` on `[0, T] × D` when
`v₀ ∈ C²`, `Δ v₀` is globally `γ₁`-Hölder, and `α ≤ γ₁`. -/
theorem exists_kirchhoffLaplacianIntegral_space_holder {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {γ₁ K₁ : ℝ≥0} (hv₀ : ContDiff ℝ 2 v₀) (hΔ : HolderWith K₁ γ₁ (Δ v₀))
    {T : ℝ} (hT : 0 < T) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) {α : ℝ≥0} (hαγ : α ≤ γ₁) :
    ∃ C : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ D, ∀ y ∈ D,
      |kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ t y| ≤
        (C : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
  obtain ⟨x₀, _hx₀⟩ := hD
  obtain ⟨R, hR⟩ := hDbdd.subset_closedBall x₀
  set B : ℝ := 2 * max R 0 + 1
  set Cval : ℝ := (T ^ 2 / 2) * (K₁ : ℝ) * B ^ ((γ₁ : ℝ) - (α : ℝ))
  have hCval_nn : 0 ≤ Cval := by positivity
  refine ⟨⟨Cval, hCval_nn⟩, fun t ht x hx y hy ↦ ?_⟩
  have hxy_le : ‖x - y‖ ≤ B := by
    have hx_le : dist x x₀ ≤ max R 0 := (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
    have hy_le : dist y x₀ ≤ max R 0 := (Metric.mem_closedBall.mp (hR hy)).trans (le_max_left R 0)
    have htri : dist x y ≤ dist x x₀ + dist y x₀ := dist_triangle_right x y x₀
    rw [dist_eq_norm] at htri
    linarith
  have hδ : ∀ r ∈ Set.Icc (0 : ℝ) t, ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      |Δ v₀ (x - r • (u : EuclideanSpace ℝ (Fin 3))) -
        Δ v₀ (y - r • (u : EuclideanSpace ℝ (Fin 3)))| ≤ (K₁ : ℝ) * ‖x - y‖ ^ (γ₁ : ℝ) := by
    intro r _ u
    have hd := hΔ.dist_le (x - r • (u : EuclideanSpace ℝ (Fin 3)))
      (y - r • (u : EuclideanSpace ℝ (Fin 3)))
    rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] at hd
    exact hd
  have hsp := abs_kirchhoffLaplacianIntegral_sub_space_le hv₀ ht.1 hδ
  have hpow : ‖x - y‖ ^ (γ₁ : ℝ) ≤ B ^ ((γ₁ : ℝ) - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) :=
    rpow_le_mul_rpow_of_le (norm_nonneg _) hxy_le α.coe_nonneg (by exact_mod_cast hαγ)
  have ht2 : t ^ 2 / 2 ≤ T ^ 2 / 2 := by nlinarith [ht.1, ht.2]
  calc
    |kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ t y|
        ≤ (t ^ 2 / 2) * ((K₁ : ℝ) * ‖x - y‖ ^ (γ₁ : ℝ)) := hsp
    _ ≤ (T ^ 2 / 2) * ((K₁ : ℝ) * ‖x - y‖ ^ (γ₁ : ℝ)) :=
      mul_le_mul_of_nonneg_right ht2 (by positivity)
    _ ≤ (T ^ 2 / 2) * ((K₁ : ℝ) * (B ^ ((γ₁ : ℝ) - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow K₁.coe_nonneg) (by positivity)
    _ = Cval * ‖x - y‖ ^ (α : ℝ) := by simp only [Cval]; ring

/-! ### Uniform space-time Hölder regularity for Kirchhoff wave operators and evolutions -/

/-- **Uniform temporal Hölder bound for `kirchhoffWaveOperator`.** Under
`IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde`, for `0 < T`, bounded nonempty `D ⊂ ℝ³`, and
`α ≤ min γ₁ γ₂`, there exists `C : ℝ≥0` such that
`|kirchhoffWaveOperator v₀ v₀Tilde t x - kirchhoffWaveOperator v₀ v₀Tilde s x| ≤ C * |t - s| ^ α`
for all `s, t ∈ [0, T]` and `x ∈ D`. -/
theorem exists_kirchhoffWaveOperator_time_holder {γ₁ γ₂ : ℝ≥0}
    {v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ} (hinit : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde)
    {T : ℝ} (hT : 0 < T) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) {α : ℝ≥0} (hα : α ≤ min γ₁ γ₂) :
    ∃ C : ℝ≥0, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ D,
      |kirchhoffWaveOperator v₀ v₀Tilde t x - kirchhoffWaveOperator v₀ v₀Tilde s x| ≤
        (C : ℝ) * |t - s| ^ (α : ℝ) := by
  have hα1 : α ≤ 1 := (hα.trans (min_le_left _ _)).trans hinit.gamma₁_le_one
  have hαγ₂ : α ≤ γ₂ := hα.trans (min_le_right _ _)
  obtain ⟨K₂, hK₂⟩ := hinit.exists_holderWith_vel
  obtain ⟨C₁, hC₁⟩ := exists_kirchhoffLaplacianIntegral_time_holder hinit.contDiff hT hDbdd hD hα1
  obtain ⟨C₂, hC₂⟩ := exists_waveSphereConv_time_holder hinit.gamma₂_pos hinit.gamma₂_le_one
    hK₂ hT hDbdd hD hαγ₂
  refine ⟨C₁ + C₂, fun s hs t ht x hx ↦ ?_⟩
  have hsub : kirchhoffWaveOperator v₀ v₀Tilde t x - kirchhoffWaveOperator v₀ v₀Tilde s x =
      (kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ s x) +
        (waveSphereConv t v₀Tilde x - waveSphereConv s v₀Tilde x) := by
    simp only [kirchhoffWaveOperator_apply]
    ring
  rw [hsub]
  calc
    |(kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ s x) +
      (waveSphereConv t v₀Tilde x - waveSphereConv s v₀Tilde x)|
        ≤ (C₁ : ℝ) * |t - s| ^ (α : ℝ) + (C₂ : ℝ) * |t - s| ^ (α : ℝ) :=
      (abs_add_le _ _).trans (add_le_add (hC₁ s hs t ht x hx) (hC₂ s hs t ht x hx))
    _ = ((C₁ + C₂ : ℝ≥0) : ℝ) * |t - s| ^ (α : ℝ) := by push_cast; ring

/-- **Uniform spatial Hölder bound for `kirchhoffWaveOperator`.** Under
`IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde`, for `0 < T`, bounded nonempty `D ⊂ ℝ³`, and
`α ≤ min γ₁ γ₂`, there exists `C : ℝ≥0` such that
`|kirchhoffWaveOperator v₀ v₀Tilde t x - kirchhoffWaveOperator v₀ v₀Tilde t y| ≤ C * ‖x - y‖ ^ α`
for all `t ∈ [0, T]` and `x, y ∈ D`. -/
theorem exists_kirchhoffWaveOperator_space_holder {γ₁ γ₂ : ℝ≥0}
    {v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ} (hinit : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde)
    {T : ℝ} (hT : 0 < T) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) {α : ℝ≥0} (hα : α ≤ min γ₁ γ₂) :
    ∃ C : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ D, ∀ y ∈ D,
      |kirchhoffWaveOperator v₀ v₀Tilde t x - kirchhoffWaveOperator v₀ v₀Tilde t y| ≤
        (C : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
  have hαγ₁ : α ≤ γ₁ := hα.trans (min_le_left _ _)
  have hαγ₂ : α ≤ γ₂ := hα.trans (min_le_right _ _)
  have hα1 : α ≤ 1 := hαγ₁.trans hinit.gamma₁_le_one
  obtain ⟨K₁, hK₁⟩ := hinit.exists_holderWith_laplacian
  obtain ⟨K₂, hK₂⟩ := hinit.exists_holderWith_vel
  obtain ⟨C₀, hC₀⟩ := exists_holderOnWith_of_contDiff_one (hinit.contDiff.of_le (by norm_num))
    hDbdd hD hα1
  obtain ⟨C₁, hC₁⟩ := exists_kirchhoffLaplacianIntegral_space_holder hinit.contDiff hK₁ hT hDbdd
    hD hαγ₁
  obtain ⟨C₂, hC₂⟩ := exists_waveSphereConv_space_holder hinit.gamma₂_pos hK₂ hT hDbdd hD hαγ₂
  refine ⟨C₀ + C₁ + C₂, fun t ht x hx y hy ↦ ?_⟩
  have hsub : kirchhoffWaveOperator v₀ v₀Tilde t x - kirchhoffWaveOperator v₀ v₀Tilde t y =
      (v₀ x - v₀ y) +
        (kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ t y) +
        (waveSphereConv t v₀Tilde x - waveSphereConv t v₀Tilde y) := by
    simp only [kirchhoffWaveOperator_apply]
    ring
  have hv0 : |v₀ x - v₀ y| ≤ (C₀ : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    have hd := hC₀.dist_le hx hy
    simpa [Real.dist_eq, dist_eq_norm] using hd
  rw [hsub]
  calc
    |(v₀ x - v₀ y) +
      (kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ t y) +
      (waveSphereConv t v₀Tilde x - waveSphereConv t v₀Tilde y)|
        ≤ |v₀ x - v₀ y| +
            |kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ t y| +
            |waveSphereConv t v₀Tilde x - waveSphereConv t v₀Tilde y| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (C₀ : ℝ) * ‖x - y‖ ^ (α : ℝ) + (C₁ : ℝ) * ‖x - y‖ ^ (α : ℝ) +
          (C₂ : ℝ) * ‖x - y‖ ^ (α : ℝ) :=
      add_le_add (add_le_add hv0 (hC₁ t ht x hx y hy)) (hC₂ t ht x hx y hy)
    _ = ((C₀ + C₁ + C₂ : ℝ≥0) : ℝ) * ‖x - y‖ ^ (α : ℝ) := by push_cast; ring

/-- **Joint space-time `HolderOnWith` estimate for `kirchhoffWaveOperator`.** On the product
cylinder `[0, T] × D` (with the standard product metric `dist (t, x) (s, y) = max |t - s| ‖x - y‖`),
`(t, x) ↦ kirchhoffWaveOperator v₀ v₀Tilde t x` is `α`-Hölder for every `α ≤ min γ₁ γ₂`. -/
theorem exists_holderOnWith_kirchhoffWaveOperator {γ₁ γ₂ : ℝ≥0}
    {v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ} (hinit : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde)
    {T : ℝ} (hT : 0 < T) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) {α : ℝ≥0} (hα : α ≤ min γ₁ γ₂) :
    ∃ C : ℝ≥0, HolderOnWith C α
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ kirchhoffWaveOperator v₀ v₀Tilde p.1 p.2)
      (Set.Icc (0 : ℝ) T ×ˢ D) := by
  obtain ⟨Ct, hCt⟩ := exists_kirchhoffWaveOperator_time_holder hinit hT hDbdd hD hα
  obtain ⟨Cx, hCx⟩ := exists_kirchhoffWaveOperator_space_holder hinit hT hDbdd hD hα
  refine ⟨Ct + Cx, HolderOnWith.of_dist_le fun p hp q hq ↦ ?_⟩
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  have hsplit :
      kirchhoffWaveOperator v₀ v₀Tilde p.1 p.2 - kirchhoffWaveOperator v₀ v₀Tilde q.1 q.2 =
      (kirchhoffWaveOperator v₀ v₀Tilde p.1 p.2 - kirchhoffWaveOperator v₀ v₀Tilde q.1 p.2) +
        (kirchhoffWaveOperator v₀ v₀Tilde q.1 p.2 - kirchhoffWaveOperator v₀ v₀Tilde q.1 q.2) := by
    ring
  have h1 : |p.1 - q.1| ^ (α : ℝ) ≤ (max |p.1 - q.1| ‖p.2 - q.2‖) ^ (α : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) α.coe_nonneg
  have h2 : ‖p.2 - q.2‖ ^ (α : ℝ) ≤ (max |p.1 - q.1| ‖p.2 - q.2‖) ^ (α : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) α.coe_nonneg
  rw [hsplit]
  calc
    |(kirchhoffWaveOperator v₀ v₀Tilde p.1 p.2 - kirchhoffWaveOperator v₀ v₀Tilde q.1 p.2) +
      (kirchhoffWaveOperator v₀ v₀Tilde q.1 p.2 - kirchhoffWaveOperator v₀ v₀Tilde q.1 q.2)|
        ≤ (Ct : ℝ) * |p.1 - q.1| ^ (α : ℝ) + (Cx : ℝ) * ‖p.2 - q.2‖ ^ (α : ℝ) :=
      (abs_add_le _ _).trans (add_le_add (hCt q.1 hq.1 p.1 hp.1 p.2 hp.2)
        (hCx q.1 hq.1 p.2 hp.2 q.2 hq.2))
    _ ≤ (Ct : ℝ) * (max |p.1 - q.1| ‖p.2 - q.2‖) ^ (α : ℝ) +
          (Cx : ℝ) * (max |p.1 - q.1| ‖p.2 - q.2‖) ^ (α : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 Ct.coe_nonneg)
        (mul_le_mul_of_nonneg_left h2 Cx.coe_nonneg)
    _ = ((Ct + Cx : ℝ≥0) : ℝ) * (max |p.1 - q.1| ‖p.2 - q.2‖) ^ (α : ℝ) := by push_cast; ring

/-- **Uniform temporal Hölder bound for `kirchhoffWaveEvolution`.** Directly transfers
`exists_kirchhoffWaveOperator_time_holder` to the intrinsic derivative form
`kirchhoffWaveEvolution` via `kirchhoffWaveEvolution_eq_kirchhoffWaveOperator`. -/
theorem exists_kirchhoffWaveEvolution_time_holder {γ₁ γ₂ : ℝ≥0}
    {v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ} (hinit : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde)
    {T : ℝ} (hT : 0 < T) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) {α : ℝ≥0} (hα : α ≤ min γ₁ γ₂) :
    ∃ C : ℝ≥0, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ D,
      |kirchhoffWaveEvolution v₀ v₀Tilde t x - kirchhoffWaveEvolution v₀ v₀Tilde s x| ≤
        (C : ℝ) * |t - s| ^ (α : ℝ) := by
  obtain ⟨C, hC⟩ := exists_kirchhoffWaveOperator_time_holder hinit hT hDbdd hD hα
  refine ⟨C, fun s hs t ht x hx ↦ ?_⟩
  rw [kirchhoffWaveEvolution_eq_kirchhoffWaveOperator hinit.contDiff,
    kirchhoffWaveEvolution_eq_kirchhoffWaveOperator hinit.contDiff]
  exact hC s hs t ht x hx

/-- **Uniform spatial Hölder bound for `kirchhoffWaveEvolution`.** Directly transfers
`exists_kirchhoffWaveOperator_space_holder` to the intrinsic derivative form
`kirchhoffWaveEvolution` via `kirchhoffWaveEvolution_eq_kirchhoffWaveOperator`. -/
theorem exists_kirchhoffWaveEvolution_space_holder {γ₁ γ₂ : ℝ≥0}
    {v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ} (hinit : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde)
    {T : ℝ} (hT : 0 < T) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) {α : ℝ≥0} (hα : α ≤ min γ₁ γ₂) :
    ∃ C : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ D, ∀ y ∈ D,
      |kirchhoffWaveEvolution v₀ v₀Tilde t x - kirchhoffWaveEvolution v₀ v₀Tilde t y| ≤
        (C : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
  obtain ⟨C, hC⟩ := exists_kirchhoffWaveOperator_space_holder hinit hT hDbdd hD hα
  refine ⟨C, fun t ht x hx y hy ↦ ?_⟩
  rw [kirchhoffWaveEvolution_eq_kirchhoffWaveOperator hinit.contDiff,
    kirchhoffWaveEvolution_eq_kirchhoffWaveOperator hinit.contDiff]
  exact hC t ht x hx y hy

/-- **Joint space-time `HolderOnWith` estimate for `kirchhoffWaveEvolution`.** On `[0, T] × D`,
`(t, x) ↦ kirchhoffWaveEvolution v₀ v₀Tilde t x` is `α`-Hölder for every `α ≤ min γ₁ γ₂`. -/
theorem exists_holderOnWith_kirchhoffWaveEvolution {γ₁ γ₂ : ℝ≥0}
    {v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ} (hinit : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde)
    {T : ℝ} (hT : 0 < T) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) {α : ℝ≥0} (hα : α ≤ min γ₁ γ₂) :
    ∃ C : ℝ≥0, HolderOnWith C α
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ kirchhoffWaveEvolution v₀ v₀Tilde p.1 p.2)
      (Set.Icc (0 : ℝ) T ×ˢ D) := by
  obtain ⟨C, hC⟩ := exists_holderOnWith_kirchhoffWaveOperator hinit hT hDbdd hD hα
  refine ⟨C, ?_⟩
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ kirchhoffWaveEvolution v₀ v₀Tilde p.1 p.2) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ kirchhoffWaveOperator v₀ v₀Tilde p.1 p.2 := by
    funext p
    exact kirchhoffWaveEvolution_eq_kirchhoffWaveOperator hinit.contDiff v₀Tilde p.1 p.2
  rw [heq]
  exact hC

/-- Explicit real-exponent joint space-time Hölder bound on `[0, T] × D` for every
`α ∈ Set.Ioc 0 (min (γ₁ : ℝ) (γ₂ : ℝ))`, matching the Dalang–Sanz-Solé statement for both
`kirchhoffWaveOperator` and `kirchhoffWaveEvolution`. -/
theorem exists_kirchhoffWaveEvolution_joint_holder_real {γ₁ γ₂ : ℝ≥0}
    {v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ} (hinit : IsWaveInitialData γ₁ γ₂ v₀ v₀Tilde)
    {T : ℝ} (hT : 0 < T) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (min (γ₁ : ℝ) (γ₂ : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ D, ∀ y ∈ D,
      |kirchhoffWaveEvolution v₀ v₀Tilde t x - kirchhoffWaveEvolution v₀ v₀Tilde s y| ≤
        C * (|t - s| ^ α + ‖x - y‖ ^ α) := by
  let αnn : ℝ≥0 := ⟨α, hα.1.le⟩
  have hαnn : αnn ≤ min γ₁ γ₂ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_min]
    exact hα.2
  obtain ⟨Ct, hCt⟩ := exists_kirchhoffWaveEvolution_time_holder hinit hT hDbdd hD hαnn
  obtain ⟨Cx, hCx⟩ := exists_kirchhoffWaveEvolution_space_holder hinit hT hDbdd hD hαnn
  refine ⟨max (Ct : ℝ) (Cx : ℝ), le_max_of_le_left Ct.coe_nonneg, fun s hs t ht x hx y hy ↦ ?_⟩
  have hsplit : kirchhoffWaveEvolution v₀ v₀Tilde t x - kirchhoffWaveEvolution v₀ v₀Tilde s y =
      (kirchhoffWaveEvolution v₀ v₀Tilde t x - kirchhoffWaveEvolution v₀ v₀Tilde s x) +
        (kirchhoffWaveEvolution v₀ v₀Tilde s x - kirchhoffWaveEvolution v₀ v₀Tilde s y) := by
    ring
  rw [hsplit]
  calc
    |(kirchhoffWaveEvolution v₀ v₀Tilde t x - kirchhoffWaveEvolution v₀ v₀Tilde s x) +
      (kirchhoffWaveEvolution v₀ v₀Tilde s x - kirchhoffWaveEvolution v₀ v₀Tilde s y)|
        ≤ (Ct : ℝ) * |t - s| ^ α + (Cx : ℝ) * ‖x - y‖ ^ α :=
      (abs_add_le _ _).trans (add_le_add (hCt s hs t ht x hx) (hCx s hs x hx y hy))
    _ ≤ max (Ct : ℝ) (Cx : ℝ) * |t - s| ^ α + max (Ct : ℝ) (Cx : ℝ) * ‖x - y‖ ^ α :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
    _ = max (Ct : ℝ) (Cx : ℝ) * (|t - s| ^ α + ‖x - y‖ ^ α) := by ring

end PaperLib.MeasureTheory
