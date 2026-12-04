module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannGradColumn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gradient-Heat and Divergence-Heat Operators on `L^p(Ω)`

This module constructs the gradient-heat operator family `e^{tΔ} ↦ ∇e^{tΔ}` and its formal
`L²`-adjoint divergence-heat operator family `e^{tΔ} ∇·` on a smooth bounded connected domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`), and establishes Winkler–Cao Clauses 3, 6, and 7:

* `neumannGradHeatOp`: `L^q(Ω) →L[ℝ] L^p(Ω; ℝⁿ)` with integral kernel
  `r ↦ r • ∇_x p(t, x, y)` for `t > 0` (`0` for `t ≤ 0`).
* `neumannDivHeatOp`: `L^q(Ω; ℝⁿ) →L[ℝ] L^p(Ω)` with integral kernel
  `v ↦ -⟪∇_y p(t, y, x), v⟫` for `t > 0` (`0` for `t ≤ 0`).
* `exists_norm_neumannGradHeatOp_bounds`: Winkler–Cao Clause 3 (`1 ≤ q ≤ p ≤ ∞`, `t > 0`).
* `exists_norm_neumannDivHeatOp_bounds`: Winkler–Cao Clause 6 (`1 ≤ q ≤ p ≤ ∞`, `t > 0`).
* `integral_neumannDivHeatOp_mul_eq_neg_inner_gradHeatOp`: Winkler–Cao Clause 7 duality
  `∫_Ω (divHeatOp W) · φ = -∫_Ω ⟪W, gradHeatOp φ⟫`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ENNReal ContDiff InnerProductSpace BigOperators

namespace TauCeti.PDE

section GradientAndDivergenceHeatOps

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Gradient-heat operator `∇e^{tΔ} : L^q(Ω) →L[ℝ] L^p(Ω; ℝⁿ)` on a smooth connected domain.
For `t > 0`, it is the integral operator with kernel `K(x, y)(r) = r • ∇_x p(t, x, y)`;
for `t ≤ 0`, it is `0`. -/
def neumannGradHeatOp (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] (t : ℝ) :
    Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  if ht : 0 < t then
    continuousKernelOpLp hΩ.isBounded q p
      (fun x y ↦ ContinuousLinearMap.toSpanSingletonLIE ℝ (EuclideanSpace ℝ (Fin n))
        (gradient (fun z ↦ neumannHeatKernel S t z y) x))
      (((ContinuousLinearMap.toSpanSingletonLIE ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
        (contDiff_gradient_neumannHeatKernel_uncurry S ht).continuous).continuousOn)
  else 0

theorem neumannGradHeatOp_def (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] (t : ℝ) :
    neumannGradHeatOp S q p t =
      if ht : 0 < t then
        continuousKernelOpLp hΩ.isBounded q p
          (fun x y ↦ ContinuousLinearMap.toSpanSingletonLIE ℝ (EuclideanSpace ℝ (Fin n))
            (gradient (fun z ↦ neumannHeatKernel S t z y) x))
          (((ContinuousLinearMap.toSpanSingletonLIE ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
            (contDiff_gradient_neumannHeatKernel_uncurry S ht).continuous).continuousOn)
      else 0 := by
  rw [neumannGradHeatOp]

@[simp]
theorem neumannGradHeatOp_of_nonpos (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] {t : ℝ} (ht : t ≤ 0) :
    neumannGradHeatOp S q p t = 0 := by
  rw [neumannGradHeatOp_def, dite_eq_right (not_lt.mpr ht)]

/-- Divergence-heat operator `e^{tΔ} ∇· : L^q(Ω; ℝⁿ) →L[ℝ] L^p(Ω)` defined as the formal
negative `L²`-adjoint of `∇e^{tΔ}`. For `t > 0`, it is the integral operator with kernel
`K(x, y)(v) = -⟪∇_y p(t, y, x), v⟫`; for `t ≤ 0`, it is `0`. -/
def neumannDivHeatOp (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] (t : ℝ) :
    Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  if ht : 0 < t then
    continuousKernelOpLp hΩ.isBounded q p
      (fun x y ↦ -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient (fun z ↦ neumannHeatKernel S t z x) y)))
      ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
        ((contDiff_gradient_neumannHeatKernel_uncurry S ht).continuous.comp
          continuous_swap)).neg).continuousOn)
  else 0

theorem neumannDivHeatOp_def (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] (t : ℝ) :
    neumannDivHeatOp S q p t =
      if ht : 0 < t then
        continuousKernelOpLp hΩ.isBounded q p
          (fun x y ↦ -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (gradient (fun z ↦ neumannHeatKernel S t z x) y)))
          ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
            ((contDiff_gradient_neumannHeatKernel_uncurry S ht).continuous.comp
              continuous_swap)).neg).continuousOn)
      else 0 := by
  rw [neumannDivHeatOp]

@[simp]
theorem neumannDivHeatOp_of_nonpos (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] {t : ℝ} (ht : t ≤ 0) :
    neumannDivHeatOp S q p t = 0 := by
  rw [neumannDivHeatOp_def, dite_eq_right (not_lt.mpr ht)]

/-- Almost-everywhere integral representation of `neumannGradHeatOp S q p t f` for `t > 0`. -/
theorem neumannGradHeatOp_ae_eq_integral (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (neumannGradHeatOp S q p t f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        f y • gradient (fun z ↦ neumannHeatKernel S t z y) x := by
  rw [neumannGradHeatOp_def, dite_eq_left ht]
  refine (continuousKernelOpLp_ae_eq hΩ.isBounded q p _ _ f).trans ?_
  filter_upwards with x
  rw [continuousKernelEval_def]
  simp [ContinuousLinearMap.toSpanSingletonLIE_apply]

/-- Agreement of `neumannGradHeatOp S q p t f` with `gradient (neumannHeatSemigroup S h t)`
whenever `f ∈ L^q(Ω)` and `h ∈ L²(Ω)` agree a.e. on `Ω`. -/
theorem neumannGradHeatOp_ae_eq_gradient_semigroup (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] {t : ℝ} (ht : 0 < t)
    {f : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hfh : (f : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      (h : EuclideanSpace ℝ (Fin n) → ℝ)) :
    (neumannGradHeatOp S q p t f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ gradient (neumannHeatSemigroup S h t) x := by
  refine (neumannGradHeatOp_ae_eq_integral S q p ht f).trans ?_
  filter_upwards with x
  rw [gradient_neumannHeatSemigroup_eq_integral S h ht x]
  refine integral_congr_ae ?_
  filter_upwards [hfh] with y hy
  rw [hy]

/-- Almost-everywhere integral representation of `neumannDivHeatOp S q p t W` for `t > 0`. -/
theorem neumannDivHeatOp_ae_eq_integral (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] {t : ℝ} (ht : 0 < t)
    (W : Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (neumannDivHeatOp S q p t W : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        -⟪gradient (fun z ↦ neumannHeatKernel S t z x) y, W y⟫_ℝ := by
  rw [neumannDivHeatOp_def, dite_eq_left ht]
  refine (continuousKernelOpLp_ae_eq hΩ.isBounded q p _ _ W).trans ?_
  filter_upwards with x
  rw [continuousKernelEval_def]
  simp

/-- **Gradient-heat dispersive and exponential decay estimates** (Winkler–Cao Clause 3):
there exists `k₂ > 0` such that for all `1 ≤ q ≤ p ≤ ∞`, `t > 0`, and `w ∈ L^q(Ω)`,
`‖∇e^{tΔ} w‖_p ≤ k₂ (1 + t^{-1/2 - (n/2)(1/q - 1/p)}) e^{-S.gap · t} ‖w‖_q`. -/
theorem exists_norm_neumannGradHeatOp_bounds (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ k₂ : ℝ, 0 < k₂ ∧
      ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
        ∀ w : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ‖neumannGradHeatOp S q p t w‖ ≤
            k₂ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-S.gap * t) * ‖w‖ := by
  obtain ⟨C_pt, hCpt_pos, hpt⟩ :=
    exists_norm_gradient_neumannHeatKernel_pointwise_bound S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨C_row, hCrow_pos, hrow⟩ :=
    exists_integral_norm_gradient_neumannHeatKernel_row_bound S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨C_col, hCcol_pos, hcol⟩ :=
    exists_integral_norm_gradient_neumannHeatKernel_col_bound S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨C_L, hCL_nn, hlarge⟩ := exists_gradient_neumannHeatKernel_largeTime_bound S
  let V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let C₁ : ℝ := max C_row C_col
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hCrow_pos (le_max_left _ _)
  let k₂ : ℝ := max (Real.exp S.gap * max C_pt C₁) (max 1 V * C_L) + 1
  have hk₂_pos : 0 < k₂ := by positivity
  refine ⟨k₂, hk₂_pos, fun q p _ _ hqp {t} ht w ↦ ?_⟩
  rw [neumannGradHeatOp_def, dite_eq_left ht]
  let K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x y ↦ ContinuousLinearMap.toSpanSingletonLIE ℝ (EuclideanSpace ℝ (Fin n))
      (gradient (fun z ↦ neumannHeatKernel S t z y) x)
  have hK_norm : ∀ x y, ‖K x y‖ = ‖gradient (fun z ↦ neumannHeatKernel S t z y) x‖ :=
    fun x y ↦ (ContinuousLinearMap.toSpanSingletonLIE ℝ (EuclideanSpace ℝ (Fin n))).norm_map _
  rcases le_or_gt t 1 with ht1 | ht1
  · have hbd := norm_continuousKernelOpLp_le_scaling hΩ.isBounded hqp K
      (((ContinuousLinearMap.toSpanSingletonLIE ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
        (contDiff_gradient_neumannHeatKernel_uncurry S ht).continuous).continuousOn)
      (t := t) (α := 1 / 2) (C₀ := C_pt) (C₁ := C₁) ht hCpt_pos.le hC₁_pos.le
      (fun x hx y hy ↦ by
        rw [hK_norm]
        have h1 := hpt ht ht1 x (subset_closure hx) y (subset_closure hy)
        simpa [neg_div] using h1)
      (fun x hx ↦ by
        have heq : ∫ y in (Ω : Set _), ‖K x y‖ =
            ∫ y in (Ω : Set _), ‖gradient (fun z ↦ neumannHeatKernel S t z y) x‖ :=
          setIntegral_congr_fun Ω.isOpen.measurableSet fun y _ ↦ hK_norm x y
        rw [heq]
        refine (hrow ht ht1 x (subset_closure hx)).trans ?_
        have h1 : t ^ (-(1 : ℝ) / 2) = t ^ (-(1 / 2 : ℝ)) := by congr 1; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _))
      (fun y hy ↦ by
        have heq : ∫ x in (Ω : Set _), ‖K x y‖ =
            ∫ x in (Ω : Set _), ‖gradient (fun z ↦ neumannHeatKernel S t z y) x‖ :=
          setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ hK_norm x y
        rw [heq]
        refine (hcol ht ht1 y (subset_closure hy)).trans ?_
        have h1 : t ^ (-(1 : ℝ) / 2) = t ^ (-(1 / 2 : ℝ)) := by congr 1; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)) w
    have hexp : 1 ≤ Real.exp S.gap * Real.exp (-S.gap * t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [S.gap_pos]
    have hpow_eq : -(1 / 2 : ℝ) - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹) =
        -1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹) := by ring
    rw [hpow_eq] at hbd
    have hC_le : max C_pt C₁ * Real.exp S.gap ≤ k₂ := by
      have h1 : Real.exp S.gap * max C_pt C₁ ≤ k₂ :=
        (le_max_left _ _).trans (by dsimp only [k₂]; linarith)
      linarith
    have hpow_nn : 0 ≤ t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) :=
      Real.rpow_nonneg ht.le _
    calc ‖continuousKernelOpLp hΩ.isBounded q p K _ w‖
        ≤ max C_pt C₁ * t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) * ‖w‖ := hbd
      _ ≤ max C_pt C₁ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) * ‖w‖ := by
          gcongr; linarith
      _ ≤ max C_pt C₁ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
            (Real.exp S.gap * Real.exp (-S.gap * t)) * ‖w‖ := by
          have hmul := le_mul_of_one_le_right
            (a := max C_pt C₁ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))))
            (by positivity) hexp
          exact mul_le_mul_of_nonneg_right hmul (norm_nonneg w)
      _ = (max C_pt C₁ * Real.exp S.gap) *
            (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
            Real.exp (-S.gap * t) * ‖w‖ := by ring
      _ ≤ k₂ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
            Real.exp (-S.gap * t) * ‖w‖ := by
          have hfac_nn : 0 ≤ (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-S.gap * t) * ‖w‖ := by positivity
          have hstep := mul_le_mul_of_nonneg_right hC_le hfac_nn
          linarith
  · have hpt_L : ∀ x ∈ (Ω : Set _), ∀ y ∈ (Ω : Set _),
        ‖K x y‖ ≤ C_L * Real.exp (-S.gap * t) := fun x hx y hy ↦ by
      rw [hK_norm]
      exact hlarge ht1.le x (subset_closure hx) y (subset_closure hy)
    have hbd := norm_continuousKernelOpLp_le_of_pointwise hΩ.isBounded hqp K
      (((ContinuousLinearMap.toSpanSingletonLIE ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
        (contDiff_gradient_neumannHeatKernel_uncurry S ht).continuous).continuousOn)
      (by positivity) hpt_L w
    have hC_le : max 1 V * C_L ≤ k₂ :=
      (le_max_right _ _).trans (by dsimp only [k₂]; linarith)
    have hpow_nn : 0 ≤ t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) :=
      Real.rpow_nonneg ht.le _
    have hfac : max 1 V * C_L ≤
        k₂ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) :=
      hC_le.trans (le_mul_of_one_le_right hk₂_pos.le (by linarith))
    calc ‖continuousKernelOpLp hΩ.isBounded q p K _ w‖
        ≤ max 1 V * (C_L * Real.exp (-S.gap * t)) * ‖w‖ := hbd
      _ = (max 1 V * C_L) * Real.exp (-S.gap * t) * ‖w‖ := by ring
      _ ≤ k₂ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
            Real.exp (-S.gap * t) * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le) (norm_nonneg _)

/-- **Divergence-heat dispersive and exponential decay estimates** (Winkler–Cao Clause 6):
there exists `k₄ > 0` such that for all `1 ≤ q ≤ p ≤ ∞`, `t > 0`, and `W ∈ L^q(Ω; ℝⁿ)`,
`‖e^{tΔ} ∇· W‖_p ≤ k₄ (1 + t^{-1/2 - (n/2)(1/q - 1/p)}) e^{-S.gap · t} ‖W‖_q`. -/
theorem exists_norm_neumannDivHeatOp_bounds (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ k₄ : ℝ, 0 < k₄ ∧
      ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
        ∀ W : Lp (EuclideanSpace ℝ (Fin n)) q
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ‖neumannDivHeatOp S q p t W‖ ≤
            k₄ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-S.gap * t) * ‖W‖ := by
  obtain ⟨C_pt, hCpt_pos, hpt⟩ :=
    exists_norm_gradient_neumannHeatKernel_pointwise_bound S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨C_row, hCrow_pos, hrow⟩ :=
    exists_integral_norm_gradient_neumannHeatKernel_row_bound S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨C_col, hCcol_pos, hcol⟩ :=
    exists_integral_norm_gradient_neumannHeatKernel_col_bound S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨C_L, hCL_nn, hlarge⟩ := exists_gradient_neumannHeatKernel_largeTime_bound S
  let V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let C₁ : ℝ := max C_row C_col
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hCrow_pos (le_max_left _ _)
  let k₄ : ℝ := max (Real.exp S.gap * max C_pt C₁) (max 1 V * C_L) + 1
  have hk₄_pos : 0 < k₄ := by positivity
  refine ⟨k₄, hk₄_pos, fun q p _ _ hqp {t} ht W ↦ ?_⟩
  rw [neumannDivHeatOp_def, dite_eq_left ht]
  let K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun x y ↦ -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient (fun z ↦ neumannHeatKernel S t z x) y))
  have hK_norm : ∀ x y, ‖K x y‖ = ‖gradient (fun z ↦ neumannHeatKernel S t z x) y‖ :=
    fun x y ↦ by
      dsimp only [K]
      rw [norm_neg, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map]
  rcases le_or_gt t 1 with ht1 | ht1
  · have hbd := norm_continuousKernelOpLp_le_scaling hΩ.isBounded hqp K
      ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
        ((contDiff_gradient_neumannHeatKernel_uncurry S ht).continuous.comp
          continuous_swap)).neg).continuousOn)
      (t := t) (α := 1 / 2) (C₀ := C_pt) (C₁ := C₁) ht hCpt_pos.le hC₁_pos.le
      (fun x hx y hy ↦ by
        rw [hK_norm]
        have h1 := hpt ht ht1 y (subset_closure hy) x (subset_closure hx)
        simpa [neg_div] using h1)
      (fun x hx ↦ by
        have heq : ∫ y in (Ω : Set _), ‖K x y‖ =
            ∫ y in (Ω : Set _), ‖gradient (fun z ↦ neumannHeatKernel S t z x) y‖ :=
          setIntegral_congr_fun Ω.isOpen.measurableSet fun y _ ↦ hK_norm x y
        rw [heq]
        refine (hcol ht ht1 x (subset_closure hx)).trans ?_
        have h1 : t ^ (-(1 : ℝ) / 2) = t ^ (-(1 / 2 : ℝ)) := by congr 1; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _))
      (fun y hy ↦ by
        have heq : ∫ x in (Ω : Set _), ‖K x y‖ =
            ∫ x in (Ω : Set _), ‖gradient (fun z ↦ neumannHeatKernel S t z x) y‖ :=
          setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ hK_norm x y
        rw [heq]
        refine (hrow ht ht1 y (subset_closure hy)).trans ?_
        have h1 : t ^ (-(1 : ℝ) / 2) = t ^ (-(1 / 2 : ℝ)) := by congr 1; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _)) W
    have hexp : 1 ≤ Real.exp S.gap * Real.exp (-S.gap * t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [S.gap_pos]
    have hpow_eq : -(1 / 2 : ℝ) - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹) =
        -1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹) := by ring
    rw [hpow_eq] at hbd
    have hC_le : max C_pt C₁ * Real.exp S.gap ≤ k₄ := by
      have h1 : Real.exp S.gap * max C_pt C₁ ≤ k₄ :=
        (le_max_left _ _).trans (by dsimp only [k₄]; linarith)
      linarith
    have hpow_nn : 0 ≤ t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) :=
      Real.rpow_nonneg ht.le _
    calc ‖continuousKernelOpLp hΩ.isBounded q p K _ W‖
        ≤ max C_pt C₁ * t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) * ‖W‖ := hbd
      _ ≤ max C_pt C₁ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) * ‖W‖ := by
          gcongr; linarith
      _ ≤ max C_pt C₁ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
            (Real.exp S.gap * Real.exp (-S.gap * t)) * ‖W‖ := by
          have hmul := le_mul_of_one_le_right
            (a := max C_pt C₁ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))))
            (by positivity) hexp
          exact mul_le_mul_of_nonneg_right hmul (norm_nonneg W)
      _ = (max C_pt C₁ * Real.exp S.gap) *
            (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
            Real.exp (-S.gap * t) * ‖W‖ := by ring
      _ ≤ k₄ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
            Real.exp (-S.gap * t) * ‖W‖ := by
          have hfac_nn : 0 ≤ (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-S.gap * t) * ‖W‖ := by positivity
          have hstep := mul_le_mul_of_nonneg_right hC_le hfac_nn
          linarith
  · have hpt_L : ∀ x ∈ (Ω : Set _), ∀ y ∈ (Ω : Set _),
        ‖K x y‖ ≤ C_L * Real.exp (-S.gap * t) := fun x hx y hy ↦ by
      rw [hK_norm]
      exact hlarge ht1.le y (subset_closure hy) x (subset_closure hx)
    have hbd := norm_continuousKernelOpLp_le_of_pointwise hΩ.isBounded hqp K
      ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
        ((contDiff_gradient_neumannHeatKernel_uncurry S ht).continuous.comp
          continuous_swap)).neg).continuousOn)
      (by positivity) hpt_L W
    have hC_le : max 1 V * C_L ≤ k₄ :=
      (le_max_right _ _).trans (by dsimp only [k₄]; linarith)
    have hpow_nn : 0 ≤ t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) :=
      Real.rpow_nonneg ht.le _
    have hfac : max 1 V * C_L ≤
        k₄ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) :=
      hC_le.trans (le_mul_of_one_le_right hk₄_pos.le (by linarith))
    calc ‖continuousKernelOpLp hΩ.isBounded q p K _ W‖
        ≤ max 1 V * (C_L * Real.exp (-S.gap * t)) * ‖W‖ := hbd
      _ = (max 1 V * C_L) * Real.exp (-S.gap * t) * ‖W‖ := by ring
      _ ≤ k₄ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
            Real.exp (-S.gap * t) * ‖W‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le) (norm_nonneg _)

/-- **Formal negative adjoint duality between `neumannDivHeatOp` and `neumannGradHeatOp`**
(Winkler–Cao Clause 7): for any `1 ≤ q, p, q', p' ≤ ∞`, `t > 0`, `W ∈ L^q(Ω; ℝⁿ)`, and
`φ ∈ L^{p'}(Ω)`,
`∫_Ω (divHeatOp q p t W) · φ = -∫_Ω ⟪W, gradHeatOp p' q' t φ⟫`. -/
theorem integral_neumannDivHeatOp_mul_eq_neg_inner_gradHeatOp (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p q' p' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] [Fact (1 ≤ q')] [Fact (1 ≤ p')]
    {t : ℝ} (ht : 0 < t)
    (W : Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (φ : Lp ℝ p' (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (neumannDivHeatOp S q p t W) x * φ x =
      -∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W y, (neumannGradHeatOp S p' q' t φ) y⟫_ℝ := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hfin : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hW_int : Integrable (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) μ :=
    (Lp.memLp W).integrable Fact.out
  have hφ_int : Integrable (φ : EuclideanSpace ℝ (Fin n) → ℝ) μ :=
    (Lp.memLp φ).integrable Fact.out
  let K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x y ↦ gradient (fun z ↦ neumannHeatKernel S t z x) y
  have hK_cont : Continuous (Function.uncurry K) :=
    (contDiff_gradient_neumannHeatKernel_uncurry S ht).continuous.comp continuous_swap
  have hKprod : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΩ.isBounded.isCompact_closure.prod hΩ.isBounded.isCompact_closure
  obtain ⟨M₀, hM₀⟩ := hKprod.exists_bound_of_continuousOn hK_cont.continuousOn
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  have hK_bd : ∀ x ∈ closure (Ω : Set _), ∀ y ∈ closure (Ω : Set _), ‖K x y‖ ≤ M :=
    fun x hx y hy ↦ (hM₀ (x, y) ⟨hx, hy⟩).trans (le_max_right 0 M₀)
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ ⟪W z.2, K z.1 z.2⟫_ℝ * φ z.1
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
    ((hW_int.aestronglyMeasurable.comp_snd (μ := μ)).inner hK_cont.aestronglyMeasurable).mul
      (hφ_int.aestronglyMeasurable.comp_fst (ν := μ))
  have hdom_int : Integrable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (M * ‖φ z.1‖) * ‖W z.2‖) (μ.prod μ) :=
    (hφ_int.norm.const_mul M).mul_prod hW_int.norm
  have hG_int : Integrable G (μ.prod μ) := by
    refine hdom_int.mono' hG_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Ω.isOpen.measurableSet),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Ω.isOpen.measurableSet)] with z hx hy
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |⟪W z.2, K z.1 z.2⟫_ℝ| ≤ ‖W z.2‖ * M :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hK_bd z.1 (subset_closure hx) z.2 (subset_closure hy))
          (norm_nonneg _))
    calc |⟪W z.2, K z.1 z.2⟫_ℝ| * |φ z.1|
        ≤ (‖W z.2‖ * M) * |φ z.1| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (M * ‖φ z.1‖) * ‖W z.2‖ := by rw [Real.norm_eq_abs]; ring
  have hlhs : ∫ x, (neumannDivHeatOp S q p t W) x * φ x ∂μ =
      -∫ x, (∫ y, G (x, y) ∂μ) ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [neumannDivHeatOp_ae_eq_integral S q p ht W] with x hx
    rw [hx, ← integral_mul_const, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [G, K]
    rw [real_inner_comm (W y), neg_mul]
  have hrhs : -∫ y, ⟪W y, (neumannGradHeatOp S p' q' t φ) y⟫_ℝ ∂μ =
      -∫ y, (∫ x, G (x, y) ∂μ) ∂μ := by
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [neumannGradHeatOp_ae_eq_integral S p' q' ht φ,
      ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
    rw [hy]
    have hky_cont : Continuous (fun x ↦ K x y) :=
      hK_cont.comp (continuous_id.prodMk continuous_const)
    have hslice_int : Integrable (fun x ↦ φ x • K x y) μ := by
      refine (hφ_int.norm.const_mul M).mono'
        (hφ_int.aestronglyMeasurable.smul hky_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
      rw [norm_smul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hK_bd x (subset_closure hxΩ) y (subset_closure hyΩ))
        (norm_nonneg _)
    have hcomm := (innerSL ℝ (W y)).integral_comp_comm hslice_int
    change (innerSL ℝ (W y)) (∫ x, φ x • K x y ∂μ) = ∫ x, G (x, y) ∂μ
    rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [G, K]
    rw [innerSL_apply_apply, real_inner_smul_right, mul_comm]
  change ∫ x, (neumannDivHeatOp S q p t W) x * φ x ∂μ =
    -∫ y, ⟪W y, (neumannGradHeatOp S p' q' t φ) y⟫_ℝ ∂μ
  rw [hlhs, hrhs, integral_integral_swap hG_int]

end GradientAndDivergenceHeatOps

end TauCeti.PDE
end
end
