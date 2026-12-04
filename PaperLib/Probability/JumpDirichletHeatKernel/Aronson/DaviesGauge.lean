module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.DaviesBound
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.MeyerCompare

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pointwise Davies–Meyer Bounds and Radial Davies Jump-Gauge Estimates

Passes from the $L^2$-bilinear Davies and Meyer estimates of `DaviesBound` and `MeyerCompare` to
pointwise upper bounds on the ambient jump heat kernel $p(t, x, y)$, evaluates the radial Davies
jump gauge across all four tempering regimes ($\beta = 0$, $0 < \beta \le 1$, $1 < \beta < \infty$,
$\beta = \infty$), and derives on-diagonal upper bounds and the universal small-jump off-diagonal
upper bound.

## Main declarations

* `ProbabilityTheory.heatKernel_le_of_inner_bound`: pointwise heat-kernel passage from tilted
  bilinear bounds via spatial continuity of $p(t, \cdot, \cdot)$.
* `ProbabilityTheory.daviesCutoff`, `ProbabilityTheory.radialDaviesGauge`: truncated linear Davies
  test function and radial Davies jump gauge integral.
* `ProbabilityTheory.heatKernel_le_davies_meyer_massive`,
  `ProbabilityTheory.heatKernel_le_davies_meyer_twoRegime`,
  `ProbabilityTheory.heatKernel_le_davies_twoRegime_of_uniform_gauge`: master pointwise
  Davies–Meyer heat-kernel inequalities.
* `ProbabilityTheory.radialDaviesGauge_le_universal`,
  `ProbabilityTheory.radialDaviesGauge_le_subexp`,
  `ProbabilityTheory.radialDaviesGauge_le_superexp`,
  `ProbabilityTheory.radialDaviesGauge_le_top`: radial jump-gauge bounds in all regimes.
* `ProbabilityTheory.heatKernel_le_onDiag_zero`,
  `ProbabilityTheory.heatKernel_le_onDiag_twoRegime`,
  `ProbabilityTheory.heatKernel_le_smallJump`: on-diagonal and universal small-jump upper bounds.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Pointwise Passage from Bilinear Heat-Semigroup Bounds -/

section PointwisePassage

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma inner_jumpContractionSemigroup_eq_double_integral
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {t : ℝ} (ht : 0 < t)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_L2 : MemLp f 2 volume) (hg_L2 : MemLp g 2 volume) :
    ⟪hg_L2.toLp g, (jumpContractionSemigroup hsys).op t (hf_L2.toLp f)⟫ =
      ∫ x, g x * ∫ y, p t x y * f y := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hcoe := coeFn_jumpSemigroupLp_toLp hp ht.le hf_L2
  rw [L2_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hg_L2, hcoe] with x hxg hxP
  rw [hxg]
  have hxP' : (jumpContractionSemigroup hsys).op t (hf_L2.toLp f) x =
      jumpSemigroup p t f x := hxP
  rw [hxP', jumpSemigroup_of_pos ht]

private lemma ball_indicator_norm_mem (x₀ : EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : 0 < δ) :
    let v : ℝ := volume.real (Metric.ball x₀ δ)
    let u : EuclideanSpace ℝ (Fin d) → ℝ := (Metric.ball x₀ δ).indicator (fun _ ↦ v⁻¹)
    0 < v ∧ MemLp u 2 volume ∧ Integrable u volume ∧
      (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≤ v⁻¹) ∧ ∫ x, u x = 1 := by
  intro v u
  have hv_pos : 0 < v := by
    dsimp only [v]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hδ).ne'
      measure_ball_lt_top.ne
  have hm : MeasurableSet (Metric.ball x₀ δ) := Metric.isOpen_ball.measurableSet
  have hfin : volume (Metric.ball x₀ δ) < ⊤ := measure_ball_lt_top
  have hu_L2 : MemLp u 2 volume :=
    memLp_indicator_const 2 hm.nullMeasurableSet (v⁻¹) (Or.inr hfin.ne)
  have hu_L1 : Integrable u volume := (integrableOn_const hfin.ne).integrable_indicator hm
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hv_pos.le) x
  have hu_le : ∀ x, u x ≤ v⁻¹ := fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ δ
    · simp [u, hx]
    · simp [u, hx, inv_nonneg.mpr hv_pos.le]
  have hu_int : ∫ x, u x = 1 := by
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hv_pos.ne']
  exact ⟨hv_pos, hu_L2, hu_L1, hu_nn, hu_le, hu_int⟩

/-- Pointwise passage from a tilted $L^2$-bilinear bound on `jumpContractionSemigroup hsys` to a
pointwise upper bound on the ambient heat kernel $p(t, x_0, y_0)$. -/
theorem heatKernel_le_of_inner_bound (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {t A B : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : Continuous φ)
    (hinner : ∀ {M_f M_g : ℝ}, 0 ≤ M_f → 0 ≤ M_g →
      ∀ {f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
        (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, f x ≤ M_f) →
        Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        (∀ᵐ x, 0 ≤ g x) → (∀ᵐ x, g x ≤ M_g) →
        Integrable (g : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        ⟪g, (jumpContractionSemigroup hsys).op t f⟫ ≤
          A * (∫ z, Real.exp (φ z) * f z) * (∫ z, Real.exp (-φ z) * g z) +
            B * (∫ z, f z) * (∫ z, g z))
    (x₀ y₀ : EuclideanSpace ℝ (Fin d)) :
    p t x₀ y₀ ≤ A * Real.exp (φ y₀ - φ x₀) + B := by
  have hp_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p t q.1 q.2) := by
    have hc := hsys.killedFamily.continuousOn_space isOpen_univ ht
    rw [univ_prod_univ, continuousOn_univ] at hc
    exact hc.congr fun q ↦ by rw [hsys.killedFamily.pD_univ]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (hp_cont.continuousAt (x := (x₀, y₀))) (ε / 2) hε2
  let a₀ : ℝ := Real.exp (φ y₀)
  let b₀ : ℝ := Real.exp (-φ x₀)
  have ha₀ : 0 < a₀ := Real.exp_pos _
  have hb₀ : 0 < b₀ := Real.exp_pos _
  let D_η : ℝ := (A + 1) * (a₀ + b₀ + 1)
  have hD_pos : 0 < D_η := by positivity
  let η : ℝ := min 1 ((ε / 2) / D_η)
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε2 hD_pos)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_bound : A * ((a₀ + η) * (b₀ + η) - a₀ * b₀) ≤ ε / 2 := by
    have hdiff : (a₀ + η) * (b₀ + η) - a₀ * b₀ = η * (a₀ + b₀ + η) := by ring
    rw [hdiff]
    calc A * (η * (a₀ + b₀ + η))
        ≤ (A + 1) * (η * (a₀ + b₀ + 1)) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
      _ = η * D_η := by dsimp only [D_η]; ring
      _ ≤ ((ε / 2) / D_η) * D_η := mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le
      _ = ε / 2 := div_mul_cancel₀ _ hD_pos.ne'
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    ((Real.continuous_exp.comp hφ_cont).continuousAt (x := y₀)) η hη_pos
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousAt_iff.mp
    ((Real.continuous_exp.comp hφ_cont.neg).continuousAt (x := x₀)) η hη_pos
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
  obtain ⟨hvf_pos, hf_L2, hf_L1, hf_nn, hf_le, hf_int⟩ := ball_indicator_norm_mem y₀ hδ_pos
  obtain ⟨hvg_pos, hg_L2, hg_L1, hg_nn, hg_le, hg_int⟩ := ball_indicator_norm_mem x₀ hδ_pos
  let vf : ℝ := volume.real (Metric.ball y₀ δ)
  let vg : ℝ := volume.real (Metric.ball x₀ δ)
  let f_fn : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.ball y₀ δ).indicator (fun _ ↦ vf⁻¹)
  let g_fn : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.ball x₀ δ).indicator (fun _ ↦ vg⁻¹)
  let fLp := hf_L2.toLp f_fn
  let gLp := hg_L2.toLp g_fn
  have hf_coe : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f_fn :=
    MemLp.coeFn_toLp hf_L2
  have hg_coe : (gLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] g_fn :=
    MemLp.coeFn_toLp hg_L2
  have hbil := hinner (inv_nonneg.mpr hvf_pos.le) (inv_nonneg.mpr hvg_pos.le)
    (f := fLp) (g := gLp)
    (by filter_upwards [hf_coe] with z hz; rw [hz]; exact hf_nn z)
    (by filter_upwards [hf_coe] with z hz; rw [hz]; exact hf_le z)
    (hf_L1.congr hf_coe.symm)
    (by filter_upwards [hg_coe] with z hz; rw [hz]; exact hg_nn z)
    (by filter_upwards [hg_coe] with z hz; rw [hz]; exact hg_le z)
    (hg_L1.congr hg_coe.symm)
  have hlhs_eq : ⟪gLp, (jumpContractionSemigroup hsys).op t fLp⟫ =
      ∫ x, g_fn x * ∫ y, p t x y * f_fn y :=
    inner_jumpContractionSemigroup_eq_double_integral hsys ht hf_L2 hg_L2
  have hp_lo : ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Metric.ball y₀ δ,
      p t x₀ y₀ - ε / 2 ≤ p t x y := by
    intro x hx y hy
    have hdist : dist (x, y) (x₀, y₀) < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hx).trans_le (min_le_left _ _),
        (Metric.mem_ball.mp hy).trans_le (min_le_left _ _)⟩
    have habs := hδ₁ hdist
    rw [Real.dist_eq] at habs
    linarith [neg_abs_le (p t x y - p t x₀ y₀)]
  have hlower : p t x₀ y₀ - ε / 2 ≤ ∫ x, g_fn x * ∫ y, p t x y * f_fn y := by
    have hinner_lo : ∀ x ∈ Metric.ball x₀ δ,
        p t x₀ y₀ - ε / 2 ≤ ∫ y, p t x y * f_fn y := by
      intro x hx
      have hp_int : Integrable (fun y ↦ p t x y * f_fn y) volume := by
        have hp_sm := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
        have hslice : MemLp (p t x) 2 volume := by
          simpa only [Measure.restrict_univ] using
            (memLp_two_slice_of_isSymmetricSubMarkovDensity hp_sm ht x).1
        exact hslice.integrable_mul hf_L2
      calc p t x₀ y₀ - ε / 2
          = (p t x₀ y₀ - ε / 2) * ∫ y, f_fn y := by rw [hf_int, mul_one]
        _ = ∫ y, (p t x₀ y₀ - ε / 2) * f_fn y := (integral_const_mul _ _).symm
        _ ≤ ∫ y, p t x y * f_fn y := by
            refine integral_mono (hf_L1.const_mul _) hp_int fun y ↦ ?_
            by_cases hy : y ∈ Metric.ball y₀ δ
            · exact mul_le_mul_of_nonneg_right (hp_lo x hx y hy) (hf_nn y)
            · simp [f_fn, hy]
    have houter_int : Integrable (fun x ↦ g_fn x * ∫ y, p t x y * f_fn y) volume := by
      have h1 : Integrable
          (fun x ↦ gLp x * (jumpContractionSemigroup hsys).op t fLp x) volume :=
        (Lp.memLp gLp).integrable_mul (Lp.memLp _)
      refine h1.congr ?_
      have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
      filter_upwards [hg_coe, coeFn_jumpSemigroupLp_toLp hp ht.le hf_L2] with x hxg hxP
      rw [hxg]
      have hxP' : (jumpContractionSemigroup hsys).op t fLp x = jumpSemigroup p t f_fn x := hxP
      rw [hxP', jumpSemigroup_of_pos ht]
    calc p t x₀ y₀ - ε / 2
        = (∫ x, g_fn x) * (p t x₀ y₀ - ε / 2) := by rw [hg_int, one_mul]
      _ = ∫ x, g_fn x * (p t x₀ y₀ - ε / 2) := (integral_mul_const _ _).symm
      _ ≤ ∫ x, g_fn x * ∫ y, p t x y * f_fn y := by
          refine integral_mono (hg_L1.mul_const _) houter_int fun x ↦ ?_
          by_cases hx : x ∈ Metric.ball x₀ δ
          · exact mul_le_mul_of_nonneg_left (hinner_lo x hx) (hg_nn x)
          · simp [g_fn, hx]
  have hfg_int_eq : (∫ z, fLp z) = 1 ∧ (∫ z, gLp z) = 1 :=
    ⟨(integral_congr_ae hf_coe).trans hf_int, (integral_congr_ae hg_coe).trans hg_int⟩
  have hef_le : ∫ z, Real.exp (φ z) * fLp z ≤ a₀ + η := by
    have heq : ∫ z, Real.exp (φ z) * fLp z = ∫ z, Real.exp (φ z) * f_fn z :=
      integral_congr_ae (by filter_upwards [hf_coe] with z hz; rw [hz])
    rw [heq]
    have hpt : ∀ z, Real.exp (φ z) * f_fn z ≤ (a₀ + η) * f_fn z := fun z ↦ by
      by_cases hz : z ∈ Metric.ball y₀ δ
      · have hdist : dist z y₀ < δ₂ :=
          (Metric.mem_ball.mp hz).trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have habs := hδ₂ hdist
        rw [Real.dist_eq] at habs
        simp only [Function.comp_apply] at habs
        have hle : Real.exp (φ z) ≤ a₀ + η := by
          dsimp only [a₀]; linarith [le_abs_self (Real.exp (φ z) - Real.exp (φ y₀))]
        exact mul_le_mul_of_nonneg_right hle (hf_nn z)
      · simp [f_fn, hz]
    have hint : Integrable (fun z ↦ Real.exp (φ z) * f_fn z) volume := by
      refine (hf_L1.const_mul (a₀ + η)).mono'
        ((Real.continuous_exp.comp hφ_cont).measurable.aestronglyMeasurable.mul
          hf_L1.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf_nn z))]
      exact hpt z
    calc ∫ z, Real.exp (φ z) * f_fn z
        ≤ ∫ z, (a₀ + η) * f_fn z := integral_mono hint (hf_L1.const_mul _) hpt
      _ = (a₀ + η) * ∫ z, f_fn z := integral_const_mul _ _
      _ = a₀ + η := by rw [hf_int, mul_one]
  have heg_le : ∫ z, Real.exp (-φ z) * gLp z ≤ b₀ + η := by
    have heq : ∫ z, Real.exp (-φ z) * gLp z = ∫ z, Real.exp (-φ z) * g_fn z :=
      integral_congr_ae (by filter_upwards [hg_coe] with z hz; rw [hz])
    rw [heq]
    have hpt : ∀ z, Real.exp (-φ z) * g_fn z ≤ (b₀ + η) * g_fn z := fun z ↦ by
      by_cases hz : z ∈ Metric.ball x₀ δ
      · have hdist : dist z x₀ < δ₃ :=
          (Metric.mem_ball.mp hz).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have habs := hδ₃ hdist
        rw [Real.dist_eq] at habs
        simp only [Function.comp_apply, Pi.neg_apply] at habs
        have hle : Real.exp (-φ z) ≤ b₀ + η := by
          dsimp only [b₀]; linarith [le_abs_self (Real.exp (-φ z) - Real.exp (-φ x₀))]
        exact mul_le_mul_of_nonneg_right hle (hg_nn z)
      · simp [g_fn, hz]
    have hint : Integrable (fun z ↦ Real.exp (-φ z) * g_fn z) volume := by
      refine (hg_L1.const_mul (b₀ + η)).mono'
        ((Real.continuous_exp.comp hφ_cont.neg).measurable.aestronglyMeasurable.mul
          hg_L1.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hg_nn z))]
      exact hpt z
    calc ∫ z, Real.exp (-φ z) * g_fn z
        ≤ ∫ z, (b₀ + η) * g_fn z := integral_mono hint (hg_L1.const_mul _) hpt
      _ = (b₀ + η) * ∫ z, g_fn z := integral_const_mul _ _
      _ = b₀ + η := by rw [hg_int, mul_one]
  have hef_nn : 0 ≤ ∫ z, Real.exp (φ z) * fLp z :=
    integral_nonneg_of_ae (by
      filter_upwards [hf_coe] with z hz
      rw [hz]; exact mul_nonneg (Real.exp_nonneg _) (hf_nn z))
  have heg_nn : 0 ≤ ∫ z, Real.exp (-φ z) * gLp z :=
    integral_nonneg_of_ae (by
      filter_upwards [hg_coe] with z hz
      rw [hz]; exact mul_nonneg (Real.exp_nonneg _) (hg_nn z))
  rw [hlhs_eq, hfg_int_eq.1, hfg_int_eq.2, mul_one, mul_one] at hbil
  have hprod : A * (∫ z, Real.exp (φ z) * fLp z) * (∫ z, Real.exp (-φ z) * gLp z) ≤
      A * (a₀ + η) * (b₀ + η) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hef_le heg_le heg_nn (by positivity)) hA
  have hexp_eq : a₀ * b₀ = Real.exp (φ y₀ - φ x₀) := by
    dsimp only [a₀, b₀]; rw [← Real.exp_add, sub_eq_add_neg]
  have hprod_le : A * (a₀ + η) * (b₀ + η) ≤ A * Real.exp (φ y₀ - φ x₀) + ε / 2 := by
    rw [← hexp_eq]
    have hrew : A * (a₀ + η) * (b₀ + η) - A * (a₀ * b₀) =
        A * ((a₀ + η) * (b₀ + η) - a₀ * b₀) := by ring
    linarith
  linarith

end PointwisePassage

/-! ### 2. Davies Cutoff, Radial Jump Gauge, and Master Pointwise Bounds -/

section CutoffAndMasterBounds

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Bounded $\lambda$-Lipschitz Davies test function anchored at $x_0$ with cutoff radius $r$:
$$\varphi_{x_0, r, \lambda}(z) = \frac{\lambda r}{2} - \lambda \min(\|z - x_0\|, r).$$ -/
noncomputable def daviesCutoff (x₀ : EuclideanSpace ℝ (Fin d)) (r lam : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam * r / 2 - lam * min ‖z - x₀‖ r

/-- Pointwise evaluation of `ProbabilityTheory.daviesCutoff`. -/
@[simp, grind =]
lemma daviesCutoff_apply (x₀ : EuclideanSpace ℝ (Fin d)) (r lam : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    daviesCutoff x₀ r lam z = lam * r / 2 - lam * min ‖z - x₀‖ r := rfl

lemma continuous_daviesCutoff (x₀ : EuclideanSpace ℝ (Fin d)) (r lam : ℝ) :
    Continuous (daviesCutoff x₀ r lam) :=
  continuous_const.sub (continuous_const.mul
    ((continuous_id.sub continuous_const).norm.min continuous_const))

lemma abs_daviesCutoff_le {r lam : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam)
    (x₀ z : EuclideanSpace ℝ (Fin d)) :
    |daviesCutoff x₀ r lam z| ≤ lam * r / 2 := by
  rw [daviesCutoff_apply, abs_le]
  have h1 : 0 ≤ min ‖z - x₀‖ r := le_min (norm_nonneg _) hr
  have h2 : min ‖z - x₀‖ r ≤ r := min_le_right _ _
  constructor <;> nlinarith

lemma abs_daviesCutoff_sub_le {lam : ℝ} (hlam : 0 ≤ lam) (x₀ : EuclideanSpace ℝ (Fin d))
    (r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    |daviesCutoff x₀ r lam x - daviesCutoff x₀ r lam y| ≤ lam * ‖x - y‖ := by
  rw [daviesCutoff_apply, daviesCutoff_apply,
    show (lam * r / 2 - lam * min ‖x - x₀‖ r) - (lam * r / 2 - lam * min ‖y - x₀‖ r) =
      lam * (min ‖y - x₀‖ r - min ‖x - x₀‖ r) by ring,
    abs_mul, abs_of_nonneg hlam]
  refine mul_le_mul_of_nonneg_left ?_ hlam
  have hmin :
      |min ‖y - x₀‖ r - min ‖x - x₀‖ r| ≤ |‖y - x₀‖ - ‖x - x₀‖| := by
    rw [abs_le]
    have hle1 :
        min ‖y - x₀‖ r - min ‖x - x₀‖ r ≤ |‖y - x₀‖ - ‖x - x₀‖| := by
      rcases le_total ‖x - x₀‖ r with hx | hx
      · rw [min_eq_left hx]
        linarith [min_le_left ‖y - x₀‖ r, le_abs_self (‖y - x₀‖ - ‖x - x₀‖)]
      · rw [min_eq_right hx]
        linarith [min_le_right ‖y - x₀‖ r, abs_nonneg (‖y - x₀‖ - ‖x - x₀‖)]
    have hle2 :
        min ‖x - x₀‖ r - min ‖y - x₀‖ r ≤ |‖y - x₀‖ - ‖x - x₀‖| := by
      rcases le_total ‖y - x₀‖ r with hy | hy
      · rw [min_eq_left hy]
        linarith [min_le_left ‖x - x₀‖ r, neg_le_abs (‖y - x₀‖ - ‖x - x₀‖)]
      · rw [min_eq_right hy]
        linarith [min_le_right ‖x - x₀‖ r, abs_nonneg (‖y - x₀‖ - ‖x - x₀‖)]
    exact ⟨by linarith, hle1⟩
  have htri : |‖y - x₀‖ - ‖x - x₀‖| ≤ ‖x - y‖ := by
    calc |‖y - x₀‖ - ‖x - x₀‖|
        ≤ ‖(y - x₀) - (x - x₀)‖ := abs_norm_sub_norm_le _ _
      _ = ‖y - x‖ := by congr 1; abel
      _ = ‖x - y‖ := norm_sub_rev y x
  exact hmin.trans htri

lemma daviesCutoff_sub_at_dist (x₀ y₀ : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    daviesCutoff x₀ ‖x₀ - y₀‖ lam y₀ - daviesCutoff x₀ ‖x₀ - y₀‖ lam x₀ =
      -lam * ‖x₀ - y₀‖ := by
  simp only [daviesCutoff_apply, sub_self, norm_zero, min_eq_left (norm_nonneg _),
    norm_sub_rev y₀ x₀, min_self]
  ring

/-- Radial Davies jump-gauge integral up to cutoff scale $\rho > 0$ at exponential slope
$\lambda \ge 0$:
$$\Gamma_{\beta, \alpha, \psi}(\rho, \lambda) =
  \int_{\overline{B}(0, \rho)} \left(e^{\lambda \|u\|} - 1\right)^2 j(\|u\|)\,du.$$ -/
noncomputable def radialDaviesGauge (β : ℝ≥0∞) (d : ℕ) (α : ℝ) (ψ : ℝ → ℝ)
    (ρ lam : ℝ) : ℝ :=
  ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
    (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖

/-- Definitional unfolding of `ProbabilityTheory.radialDaviesGauge`. -/
lemma radialDaviesGauge_def (β : ℝ≥0∞) (d : ℕ) (α : ℝ) (ψ : ℝ → ℝ)
    (ρ lam : ℝ) :
    radialDaviesGauge β d α ψ ρ lam =
      ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
        (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ := rfl

lemma radialDaviesGauge_nonneg (hψ : HasTemperingProfile β ψ) (ρ lam : ℝ) :
    0 ≤ radialDaviesGauge β d α ψ ρ lam := by
  rw [radialDaviesGauge_def]
  exact setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun u _ ↦
    mul_nonneg (sq_nonneg _) (stableLikeRadialProfile_nonneg d α hψ _)

@[simp]
lemma radialDaviesGauge_zero (β : ℝ≥0∞) (d : ℕ) (α : ℝ) (ψ : ℝ → ℝ) (ρ : ℝ) :
    radialDaviesGauge β d α ψ ρ 0 = 0 := by
  simp [radialDaviesGauge_def]

lemma exp_sub_one_sq_le {u : ℝ} (hu : 0 ≤ u) :
    (Real.exp u - 1) ^ 2 ≤ u ^ 2 * Real.exp (2 * u) := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg u)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have h3 : Real.exp u - 1 ≤ u * Real.exp u := by linarith
  have h4 : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu)
  calc (Real.exp u - 1) ^ 2
      ≤ (u * Real.exp u) ^ 2 := pow_le_pow_left₀ h4 h3 2
    _ = u ^ 2 * (Real.exp u * Real.exp u) := by ring
    _ = u ^ 2 * Real.exp (2 * u) := by rw [← Real.exp_add, two_mul]

lemma sq_le_four_mul_exp {v : ℝ} (hv : 0 ≤ v) : v ^ 2 ≤ 4 * Real.exp v := by
  have h1 : v / 2 ≤ Real.exp (v / 2) := by linarith [Real.add_one_le_exp (v / 2)]
  have h2 : (v / 2) ^ 2 ≤ Real.exp (v / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : Real.exp (v / 2) ^ 2 = Real.exp v := by rw [sq, ← Real.exp_add]; congr 1; ring
  linarith

private lemma volume_sphere_zero_eq_zero {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r) = 0 := by
  cases d with
  | zero => omega
  | succ n => exact Measure.addHaar_sphere volume 0 r

private lemma closedBall_ae_eq_ball {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r : Set _) =ᵐ[volume]
      Metric.ball 0 r := by
  rw [← Metric.ball_union_sphere]
  exact union_ae_eq_left_of_ae_eq_empty
    (ae_eq_empty.mpr (volume_sphere_zero_eq_zero hd r))

lemma radialDaviesGauge_eq_ball (hadm : IsAdmissibleJumpKernel β α ψ κ) (ρ lam : ℝ) :
    radialDaviesGauge β d α ψ ρ lam =
      ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
        (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ := by
  rw [radialDaviesGauge_def]
  exact setIntegral_congr_set (closedBall_ae_eq_ball hadm.one_le_dim ρ)

lemma radialDaviesGauge_integrableOn (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 ≤ lam) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖)
      (Metric.closedBall 0 ρ) volume := by
  have hball := (integral_norm_sq_mul_radialProfile_ball_le hadm hρ).1
  have hcb : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      ‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖)
      (Metric.closedBall 0 ρ) volume :=
    hball.congr_set_ae (closedBall_ae_eq_ball hadm.one_le_dim ρ)
  have hmeas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖) :=
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).sub
      continuous_const).pow 2).measurable).mul
      ((measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
        continuous_norm.measurable)
  refine (hcb.const_mul (lam ^ 2 * Real.exp (2 * lam * ρ))).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hj_nn : 0 ≤ stableLikeRadialProfile β d α ψ ‖u‖ :=
    stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hj_nn)]
  have h1 := exp_sub_one_sq_le (mul_nonneg hlam (norm_nonneg u))
  have h2 : Real.exp (2 * (lam * ‖u‖)) ≤ Real.exp (2 * lam * ρ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : (Real.exp (lam * ‖u‖) - 1) ^ 2 ≤
      lam ^ 2 * Real.exp (2 * lam * ρ) * ‖u‖ ^ 2 := by
    calc (Real.exp (lam * ‖u‖) - 1) ^ 2
        ≤ (lam * ‖u‖) ^ 2 * Real.exp (2 * (lam * ‖u‖)) := h1
      _ ≤ (lam * ‖u‖) ^ 2 * Real.exp (2 * lam * ρ) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = lam ^ 2 * Real.exp (2 * lam * ρ) * ‖u‖ ^ 2 := by ring
  calc (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖
      ≤ (lam ^ 2 * Real.exp (2 * lam * ρ) * ‖u‖ ^ 2) *
          stableLikeRadialProfile β d α ψ ‖u‖ := mul_le_mul_of_nonneg_right h3 hj_nn
    _ = lam ^ 2 * Real.exp (2 * lam * ρ) *
          (‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖) := by ring

lemma integral_daviesJumpGauge_truncJumpKernel_le
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {L₃ L₄ r₀ : ℝ} (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ r₀ κ)
    {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_m : Measurable φ)
    (hφ_lip : ∀ x y, |φ x - φ y| ≤ lam * ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y ≤
      L₃ * radialDaviesGauge β d α ψ ρ lam := by
  have hcb_m : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) :=
    Metric.isClosed_closedBall.measurableSet
  have hint_rad : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      L₃ * ((Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) volume :=
    (radialDaviesGauge_integrableOn hadm hρ hlam).const_mul L₃
  let F : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ).indicator fun u ↦
      L₃ * ((Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖)
  have hF_int : Integrable F volume := (integrable_indicator_iff hcb_m).mpr hint_rad
  have hF_shift : Integrable (fun y ↦ F (x - y)) volume := hF_int.comp_sub_left x
  have hmeas_lhs : Measurable (fun y ↦
      daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y) := by
    have h1 : Measurable (fun y ↦ daviesJumpGauge (φ x - φ y)) :=
      measurable_daviesJumpGauge.comp (measurable_const.sub hφ_m)
    have h2 : Measurable (fun y ↦ aronsonTruncJK β α ψ κ ρ x y) :=
      (measurable_uncurry_truncJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff ρ).of_uncurry_left
    exact h1.mul h2
  have hpt : ∀ y,
      daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y ≤ F (x - y) := by
    intro y
    rw [truncJumpKernel_apply]
    by_cases hle : ‖x - y‖ ≤ ρ
    · have hmem : x - y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hle
      simp only [hle, ↓reduceIte]
      dsimp only [F]
      rw [stableLikeJumpKernel_apply, Set.indicator_of_mem hmem]
      have hgauge_le :
          daviesJumpGauge (φ x - φ y) ≤ (Real.exp (lam * ‖x - y‖) - 1) ^ 2 := by
        have h1 := daviesJumpGauge_mono_abs (s₁ := φ x - φ y) (s₂ := lam * ‖x - y‖)
          (by rw [abs_of_nonneg (mul_nonneg hlam (norm_nonneg _))]; exact hφ_lip x y)
        exact h1.trans_eq (by
          rw [daviesJumpGauge_apply, abs_of_nonneg (mul_nonneg hlam (norm_nonneg _))])
      have hj_nn : 0 ≤ stableLikeRadialProfile β d α ψ ‖x - y‖ :=
        stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _
      calc daviesJumpGauge (φ x - φ y) * (κ x y * stableLikeRadialProfile β d α ψ ‖x - y‖)
          ≤ (Real.exp (lam * ‖x - y‖) - 1) ^ 2 *
              (L₃ * stableLikeRadialProfile β d α ψ ‖x - y‖) :=
            mul_le_mul hgauge_le (mul_le_mul_of_nonneg_right (hκ.le_upper x y) hj_nn)
              (mul_nonneg (hκ.nonneg x y) hj_nn) (sq_nonneg _)
        _ = L₃ * ((Real.exp (lam * ‖x - y‖) - 1) ^ 2 *
              stableLikeRadialProfile β d α ψ ‖x - y‖) := by ring
    · have hnot : x - y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hle
      simp only [hle, ↓reduceIte, mul_zero]
      dsimp only [F]
      rw [Set.indicator_of_notMem hnot]
  have hnorm_le : ∀ y,
      ‖daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y‖ ≤ F (x - y) := fun y ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (daviesJumpGauge_nonneg _)
      (aronsonTruncJK_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ x y))]
    exact hpt y
  have hlhs_int : Integrable (fun y ↦
      daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y) volume :=
    hF_shift.mono' hmeas_lhs.aestronglyMeasurable (ae_of_all volume hnorm_le)
  have hstep1 : (∫ y, daviesJumpGauge (φ x - φ y) * aronsonTruncJK β α ψ κ ρ x y) ≤
      ∫ y, F (x - y) := integral_mono hlhs_int hF_shift hpt
  have hstep2 : (∫ y, F (x - y)) = ∫ u, F u :=
    MeasureTheory.integral_sub_left_eq_self F volume x
  have hstep3 : (∫ u, F u) = L₃ * radialDaviesGauge β d α ψ ρ lam := by
    dsimp only [F]
    rw [integral_indicator hcb_m, integral_const_mul, radialDaviesGauge_def]
  exact hstep1.trans_eq (hstep2.trans hstep3)

/-- Master pointwise massive Davies–Meyer heat-kernel bound for all $\rho > 0$, $\lambda \ge 0$,
$t > 0$, and $x, y \in \mathbb{R}^d$. -/
theorem heatKernel_le_davies_meyer_massive (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C > 0, ∃ C_M > 0, ∃ L₃ > 0, ∀ {ρ lam t : ℝ}, 0 < ρ → 0 ≤ lam → 0 < t →
      ∀ x y : EuclideanSpace ℝ (Fin d),
        let ρ₀ : ℝ := if β = 0 then ρ else min ρ 1
        p t x y ≤ C * t ^ (-(d : ℝ) / α) *
            Real.exp (-lam * ‖x - y‖ +
              14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t + C_M * ρ₀ ^ (-α) * t) +
          t * (L₃ * stableLikeRadialProfile β d α ψ ρ) := by
  obtain ⟨L₃, L₄, r₀, hκ⟩ := hsys.admissible.hasEllipticHolderJumpCoeff
  obtain ⟨C, hC, C_M, hC_M, hdav⟩ := davies_truncSemigroup_inner_le_massive hsys
  refine ⟨C, hC, C_M, hC_M, L₃, hκ.L₃_pos, fun {ρ lam t} hρ hlam ht x y ↦ ?_⟩
  let ρ₀ : ℝ := if β = 0 then ρ else min ρ 1
  let G : ℝ := L₃ * radialDaviesGauge β d α ψ ρ lam
  have hG_nn : 0 ≤ G :=
    mul_nonneg hκ.L₃_pos.le (radialDaviesGauge_nonneg hsys.admissible.hasTemperingProfile ρ lam)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := daviesCutoff x ‖x - y‖ lam
  have hφ_cont : Continuous φ := continuous_daviesCutoff x ‖x - y‖ lam
  have hφ_bd : ∀ z, |φ z| ≤ lam * ‖x - y‖ / 2 :=
    abs_daviesCutoff_le (norm_nonneg _) hlam x
  have hφ_lip : ∀ u v, |φ u - φ v| ≤ lam * ‖u - v‖ :=
    abs_daviesCutoff_sub_le hlam x ‖x - y‖
  have hgauge : ∀ z,
      ∫ w, daviesJumpGauge (φ z - φ w) * aronsonTruncJK β α ψ κ ρ z w ≤ G :=
    integral_daviesJumpGauge_truncJumpKernel_le hsys.admissible hκ hρ hlam
      hφ_cont.measurable hφ_lip
  let A : ℝ := C * t ^ (-(d : ℝ) / α) * Real.exp (14 * G * t + C_M * ρ₀ ^ (-α) * t)
  let B : ℝ := t * (L₃ * stableLikeRadialProfile β d α ψ ρ)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := mul_nonneg ht.le (mul_nonneg hκ.L₃_pos.le
    (stableLikeRadialProfile_nonneg d α hsys.admissible.hasTemperingProfile ρ))
  have hpt := heatKernel_le_of_inner_bound hsys ht hA_nn hB_nn hφ_cont
    (fun {M_f M_g} hMf hMg {f g} hf_nn hf_le hf_L1 hg_nn hg_le hg_L1 ↦ by
      have hm := meyer_comparison_inner_le hsys hκ hρ ht.le hf_nn hg_nn hf_L1 hg_L1
      have hd := hdav hρ (by positivity) hlam hG_nn hMf hMg ht hφ_cont.measurable hφ_bd hφ_lip
        hgauge hf_nn hf_le hf_L1 hg_nn hg_le hg_L1
      exact hm.trans (add_le_add hd le_rfl)) x y
  refine hpt.trans_eq ?_
  rw [daviesCutoff_sub_at_dist]
  dsimp only [A, B, G, ρ₀]
  rw [mul_assoc (C * t ^ (-(d : ℝ) / α)), ← Real.exp_add]
  congr 1; congr 1; congr 1; ring

/-- Master pointwise massless two-regime Davies–Meyer heat-kernel bound for all $\rho \ge 1$,
$\lambda \ge 0$, $t > 0$, and $x, y \in \mathbb{R}^d$. -/
theorem heatKernel_le_davies_meyer_twoRegime (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C > 0, ∃ L₃ > 0, ∀ {ρ lam t : ℝ}, 1 ≤ ρ → 0 ≤ lam → 0 < t →
      ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ C * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
            Real.exp (-lam * ‖x - y‖ + 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t) +
          t * (L₃ * stableLikeRadialProfile β d α ψ ρ) := by
  obtain ⟨L₃, L₄, r₀, hκ⟩ := hsys.admissible.hasEllipticHolderJumpCoeff
  obtain ⟨C, hC, hdav⟩ := davies_truncSemigroup_inner_le_twoRegime hsys
  refine ⟨C, hC, L₃, hκ.L₃_pos, fun {ρ lam t} hρ hlam ht x y ↦ ?_⟩
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  let G : ℝ := L₃ * radialDaviesGauge β d α ψ ρ lam
  have hG_nn : 0 ≤ G :=
    mul_nonneg hκ.L₃_pos.le (radialDaviesGauge_nonneg hsys.admissible.hasTemperingProfile ρ lam)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := daviesCutoff x ‖x - y‖ lam
  have hφ_cont : Continuous φ := continuous_daviesCutoff x ‖x - y‖ lam
  have hφ_bd : ∀ z, |φ z| ≤ lam * ‖x - y‖ / 2 :=
    abs_daviesCutoff_le (norm_nonneg _) hlam x
  have hφ_lip : ∀ u v, |φ u - φ v| ≤ lam * ‖u - v‖ :=
    abs_daviesCutoff_sub_le hlam x ‖x - y‖
  have hgauge : ∀ z,
      ∫ w, daviesJumpGauge (φ z - φ w) * aronsonTruncJK β α ψ κ ρ z w ≤ G :=
    integral_daviesJumpGauge_truncJumpKernel_le hsys.admissible hκ hρ_pos hlam
      hφ_cont.measurable hφ_lip
  let A : ℝ := C * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) * Real.exp (14 * G * t)
  let B : ℝ := t * (L₃ * stableLikeRadialProfile β d α ψ ρ)
  have hmax_nn : 0 ≤ max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) :=
    le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := mul_nonneg ht.le (mul_nonneg hκ.L₃_pos.le
    (stableLikeRadialProfile_nonneg d α hsys.admissible.hasTemperingProfile ρ))
  have hpt := heatKernel_le_of_inner_bound hsys ht hA_nn hB_nn hφ_cont
    (fun {M_f M_g} hMf hMg {f g} hf_nn hf_le hf_L1 hg_nn hg_le hg_L1 ↦ by
      have hm := meyer_comparison_inner_le hsys hκ hρ_pos ht.le hf_nn hg_nn hf_L1 hg_L1
      have hd := hdav hρ (by positivity) hlam hG_nn hMf hMg ht hφ_cont.measurable hφ_bd hφ_lip
        hgauge hf_nn hf_le hf_L1 hg_nn hg_le hg_L1
      exact hm.trans (add_le_add hd le_rfl)) x y
  refine hpt.trans_eq ?_
  rw [daviesCutoff_sub_at_dist]
  dsimp only [A, B, G]
  rw [mul_assoc (C * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2))), ← Real.exp_add]
  congr 1; congr 1; congr 1; ring

/-- Sending $\rho \to \infty$ in `heatKernel_le_davies_meyer_twoRegime` removes the Meyer tail term
whenever the radial Davies gauge is uniformly bounded in $\rho \ge 1$. -/
theorem heatKernel_le_davies_twoRegime_of_uniform_gauge
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C > 0, ∃ L₃ > 0, ∀ {lam G t : ℝ}, 0 ≤ lam → 0 < t →
      (∀ ρ ≥ 1, radialDaviesGauge β d α ψ ρ lam ≤ G) →
      ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ C * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
          Real.exp (-lam * ‖x - y‖ + 14 * L₃ * G * t) := by
  obtain ⟨C, hC, L₃, hL₃, hdm⟩ := heatKernel_le_davies_meyer_twoRegime hsys
  refine ⟨C, hC, L₃, hL₃, fun {lam G t} hlam ht hG_unif x y ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hdα_pos : 0 < (d : ℝ) + α := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsys.admissible.one_le_dim
    linarith [hsys.admissible.alpha_pos]
  let ρ : ℝ := max 1 ((t * L₃ / ε) ^ ((1 : ℝ) / ((d : ℝ) + α)))
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1
  have htail : t * (L₃ * stableLikeRadialProfile β d α ψ ρ) ≤ ε := by
    have hj := stableLikeRadialProfile_le_rpow d α hsys.admissible.hasTemperingProfile hρ_pos
    have hρ_pow : t * L₃ / ε ≤ ρ ^ ((d : ℝ) + α) := by
      have hge : (t * L₃ / ε) ^ ((1 : ℝ) / ((d : ℝ) + α)) ≤ ρ := le_max_right _ _
      have hrp := Real.rpow_le_rpow (by positivity) hge hdα_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hdα_pos.ne', Real.rpow_one] at hrp
    have hρ_neg : ρ ^ (-(d : ℝ) - α) ≤ ε / (t * L₃) := by
      rw [show -(d : ℝ) - α = -((d : ℝ) + α) by ring, Real.rpow_neg hρ_pos.le]
      have h1 : (ρ ^ ((d : ℝ) + α))⁻¹ ≤ (t * L₃ / ε)⁻¹ :=
        inv_anti₀ (by positivity) hρ_pow
      rwa [inv_div] at h1
    calc t * (L₃ * stableLikeRadialProfile β d α ψ ρ)
        ≤ t * (L₃ * ρ ^ (-(d : ℝ) - α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hL₃.le) ht.le
      _ = (t * L₃) * ρ ^ (-(d : ℝ) - α) := by ring
      _ ≤ (t * L₃) * (ε / (t * L₃)) := mul_le_mul_of_nonneg_left hρ_neg (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hbound := hdm hρ1 hlam ht x y
  have hexp_le :
      Real.exp (-lam * ‖x - y‖ + 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t) ≤
      Real.exp (-lam * ‖x - y‖ + 14 * L₃ * G * t) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := hG_unif ρ hρ1
    nlinarith [mul_pos hL₃ ht]
  have hmax_nn : 0 ≤ max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) :=
    le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _)
  have hfirst : C * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
      Real.exp (-lam * ‖x - y‖ + 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t) ≤
      C * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
      Real.exp (-lam * ‖x - y‖ + 14 * L₃ * G * t) :=
    mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC.le hmax_nn)
  linarith

end CutoffAndMasterBounds

/-! ### 3. Radial Davies Jump-Gauge Estimates in All Tempering Regimes -/

section RadialGaugeBounds

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Universal small-jump radial Davies gauge bound valid for every $\beta \in [0, \infty]$,
$\rho > 0$, and $\lambda \ge 0$:
$$\Gamma_{\beta, \alpha, \psi}(\rho, \lambda) \le C\,\rho^{-\alpha}\,e^{3\lambda\rho}.$$ -/
theorem radialDaviesGauge_le_universal (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C > 0, ∀ {ρ lam : ℝ}, 0 < ρ → 0 ≤ lam →
      radialDaviesGauge β d α ψ ρ lam ≤ C * ρ ^ (-α) * Real.exp (3 * lam * ρ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hadm.one_le_dim
  have hω_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have h2α : 0 < 2 - α := sub_pos.mpr hadm.alpha_lt_two
  let C : ℝ := 4 * ((d : ℝ) *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 - α))
  refine ⟨C, by positivity, fun {ρ lam} hρ hlam ↦ ?_⟩
  rw [radialDaviesGauge_eq_ball hadm]
  obtain ⟨hball_int, hball_le⟩ := integral_norm_sq_mul_radialProfile_ball_le hadm hρ
  have hrad_int : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖)
      (Metric.ball 0 ρ) volume :=
    (radialDaviesGauge_integrableOn hadm hρ hlam).mono_set Metric.ball_subset_closedBall
  have hpt : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
      (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ ≤
        (4 * Real.exp (3 * lam * ρ) * ρ ^ (-(2 : ℝ))) *
          (‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have h1 := exp_sub_one_sq_le (mul_nonneg hlam (norm_nonneg u))
    have h2 : Real.exp (2 * (lam * ‖u‖)) ≤ Real.exp (2 * lam * ρ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h3 : (lam * ρ) ^ 2 ≤ 4 * Real.exp (lam * ρ) :=
      sq_le_four_mul_exp (mul_nonneg hlam hρ.le)
    have h4 : (Real.exp (lam * ‖u‖) - 1) ^ 2 ≤
        4 * Real.exp (3 * lam * ρ) * ρ ^ (-(2 : ℝ)) * ‖u‖ ^ 2 := by
      have hρ2 : ρ ^ (-(2 : ℝ)) = (ρ ^ 2)⁻¹ := by
        rw [Real.rpow_neg hρ.le, Real.rpow_two]
      rw [hρ2]
      calc (Real.exp (lam * ‖u‖) - 1) ^ 2
          ≤ (lam * ‖u‖) ^ 2 * Real.exp (2 * (lam * ‖u‖)) := h1
        _ ≤ (lam * ‖u‖) ^ 2 * Real.exp (2 * lam * ρ) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = (lam * ρ) ^ 2 * Real.exp (2 * lam * ρ) * (ρ ^ 2)⁻¹ * ‖u‖ ^ 2 := by
            field_simp [hρ.ne']
        _ ≤ (4 * Real.exp (lam * ρ)) * Real.exp (2 * lam * ρ) *
              (ρ ^ 2)⁻¹ * ‖u‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
        _ = 4 * Real.exp (3 * lam * ρ) * (ρ ^ 2)⁻¹ * ‖u‖ ^ 2 := by
            rw [mul_assoc 4, ← Real.exp_add, show lam * ρ + 2 * lam * ρ = 3 * lam * ρ by ring]
    have hj_nn := stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖u‖
    calc (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖
        ≤ (4 * Real.exp (3 * lam * ρ) * ρ ^ (-(2 : ℝ)) * ‖u‖ ^ 2) *
            stableLikeRadialProfile β d α ψ ‖u‖ := mul_le_mul_of_nonneg_right h4 hj_nn
      _ = (4 * Real.exp (3 * lam * ρ) * ρ ^ (-(2 : ℝ))) *
            (‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖) := by ring
  have hmono := setIntegral_mono_on hrad_int
    (hball_int.const_mul (4 * Real.exp (3 * lam * ρ) * ρ ^ (-(2 : ℝ))))
    Metric.isOpen_ball.measurableSet hpt
  rw [integral_const_mul] at hmono
  calc ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
        (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖
      ≤ (4 * Real.exp (3 * lam * ρ) * ρ ^ (-(2 : ℝ))) *
          ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
            ‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ := hmono
    _ ≤ (4 * Real.exp (3 * lam * ρ) * ρ ^ (-(2 : ℝ))) *
          ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
            (ρ ^ (2 - α) / (2 - α))) :=
        mul_le_mul_of_nonneg_left hball_le (by positivity)
    _ = C * (ρ ^ (-(2 : ℝ)) * ρ ^ (2 - α)) * Real.exp (3 * lam * ρ) := by
        dsimp only [C]; ring
    _ = C * ρ ^ (-α) * Real.exp (3 * lam * ρ) := by
        rw [← Real.rpow_add hρ, show -(2 : ℝ) + (2 - α) = -α by ring]

/-- Split the radial Davies gauge integral across the unit closed ball $\overline{B}(0, 1)$ and
its complement. -/
private lemma radialDaviesGauge_split_unit (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 ≤ lam) :
    radialDaviesGauge β d α ψ ρ lam =
      (∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩ Metric.closedBall 0 1,
        (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖) +
      (∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩
          (Metric.closedBall 0 1)ᶜ,
        (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖) := by
  rw [radialDaviesGauge_def]
  have hrad_int := radialDaviesGauge_integrableOn hadm hρ hlam
  have hunion : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ =
      (Metric.closedBall 0 ρ ∩ Metric.closedBall 0 1) ∪
      (Metric.closedBall 0 ρ ∩ (Metric.closedBall 0 1)ᶜ) := by
    ext u; by_cases h : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 <;> simp
  have hdisj : Disjoint
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩ Metric.closedBall 0 1)
      (Metric.closedBall 0 ρ ∩ (Metric.closedBall 0 1)ᶜ) :=
    Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
  conv_lhs => rw [hunion]
  exact setIntegral_union hdisj
    (Metric.isClosed_closedBall.measurableSet.inter
      Metric.isClosed_closedBall.measurableSet.compl)
    (hrad_int.mono_set inter_subset_left) (hrad_int.mono_set inter_subset_left)

/-- Uniform bound on the unit-ball piece of `radialDaviesGauge`. -/
private lemma radialDaviesGauge_inner_unit_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 ≤ lam) :
    ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩ Metric.closedBall 0 1,
        (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ ≤
      lam ^ 2 * Real.exp (2 * lam) *
        ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ := by
  have hrad_int := radialDaviesGauge_integrableOn hadm hρ hlam
  have hball1 := (integral_norm_sq_mul_radialProfile_ball_le hadm zero_lt_one).1
  have hcb1 : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      ‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖)
      (Metric.closedBall 0 1) volume :=
    hball1.congr_set_ae (closedBall_ae_eq_ball hadm.one_le_dim 1)
  have hpt : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩
      Metric.closedBall 0 1,
      (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ ≤
        (lam ^ 2 * Real.exp (2 * lam)) *
          (‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖) := by
    intro u hu
    have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
    have h1 := exp_sub_one_sq_le (mul_nonneg hlam (norm_nonneg u))
    have h2 : Real.exp (2 * (lam * ‖u‖)) ≤ Real.exp (2 * lam) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hj_nn := stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖u‖
    calc (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖
        ≤ ((lam * ‖u‖) ^ 2 * Real.exp (2 * (lam * ‖u‖))) *
            stableLikeRadialProfile β d α ψ ‖u‖ := mul_le_mul_of_nonneg_right h1 hj_nn
      _ ≤ ((lam * ‖u‖) ^ 2 * Real.exp (2 * lam)) *
            stableLikeRadialProfile β d α ψ ‖u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) hj_nn
      _ = (lam ^ 2 * Real.exp (2 * lam)) *
            (‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖) := by ring
  have hmono := setIntegral_mono_on (hrad_int.mono_set inter_subset_left)
    ((hcb1.mono_set inter_subset_right).const_mul (lam ^ 2 * Real.exp (2 * lam)))
    (Metric.isClosed_closedBall.measurableSet.inter Metric.isClosed_closedBall.measurableSet) hpt
  rw [integral_const_mul] at hmono
  have hsub : ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩
      Metric.closedBall 0 1,
      ‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ ≤
      ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ := by
    have h1 := setIntegral_mono_set hcb1 (ae_of_all _ fun u ↦ mul_nonneg (sq_nonneg _)
      (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _))
      (Eventually.of_forall (inter_subset_right (s := Metric.closedBall 0 ρ)))
    exact h1.trans_eq (setIntegral_congr_set (closedBall_ae_eq_ball hadm.one_le_dim 1))
  exact hmono.trans (mul_le_mul_of_nonneg_left hsub (by positivity))

private lemma radialProfile_le_exp_of_one_lt {L₁ L₂ γ₁ γ₂ r : ℝ}
    (hβtop : β ≠ ⊤) (htemp : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ) (hr : 1 < r) :
    stableLikeRadialProfile β d α ψ r ≤
      L₁⁻¹ * r ^ (-(d : ℝ) - α) * Real.exp (-(γ₁ * r ^ β.toReal)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hψ_lb : L₁ * Real.exp (γ₁ * r ^ β.toReal) ≤ ψ r :=
    (htemp.bounds_of_ne_top hβtop hr).1
  have hinv_le : (ψ r)⁻¹ ≤ L₁⁻¹ * Real.exp (-(γ₁ * r ^ β.toReal)) := by
    calc (ψ r)⁻¹ ≤ (L₁ * Real.exp (γ₁ * r ^ β.toReal))⁻¹ :=
          inv_anti₀ (mul_pos htemp.L₁_pos (Real.exp_pos _)) hψ_lb
      _ = L₁⁻¹ * Real.exp (-(γ₁ * r ^ β.toReal)) := by rw [mul_inv, Real.exp_neg]
  rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hr0]
  calc r ^ (-(d : ℝ) - α) * (ψ r)⁻¹
      ≤ r ^ (-(d : ℝ) - α) * (L₁⁻¹ * Real.exp (-(γ₁ * r ^ β.toReal))) :=
        mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hr0.le _)
    _ = L₁⁻¹ * r ^ (-(d : ℝ) - α) * Real.exp (-(γ₁ * r ^ β.toReal)) := by ring

/-- Exponentially damped outer-ball integrability for any positive exponent $p > 0$ and rate
$c > 0$. -/
private lemma integrableOn_exp_damped_compl_ball
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      ‖u‖ ^ (2 - (d : ℝ) - α) * Real.exp (-c * ‖u‖ ^ p))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume := by
  let m : ℕ := Nat.ceil (3 / p) + 1
  have hm_ge : 3 ≤ (m : ℝ) * p := by
    have h1 : 3 / p ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hp).mp h1
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := hadm.nontrivial_space
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  let K : ℝ := (m.factorial : ℝ) / c ^ m
  have hdom : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      K * ‖u‖ ^ (-(d : ℝ) - α - 1)) (Metric.closedBall 0 1)ᶜ volume := by
    have hpow : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
        ‖u‖ ^ (-(d : ℝ) - α - 1)) (Metric.closedBall 0 1)ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := 1) zero_lt_one, hfinrank]
      linarith [hadm.alpha_pos]
    exact hpow.const_mul K
  have hmeas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ‖u‖ ^ (2 - (d : ℝ) - α) * Real.exp (-c * ‖u‖ ^ p)) :=
    (continuous_norm.measurable.pow_const _).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_norm.measurable.pow_const _)))
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl] with u hu
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hu
  have hu0 : 0 < ‖u‖ := zero_lt_one.trans hu
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_nonneg _))]
  have hexp_lb : (c * ‖u‖ ^ p) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * ‖u‖ ^ p) :=
    Real.pow_div_factorial_le_exp _ (mul_nonneg hc.le (Real.rpow_nonneg hu0.le _)) m
  have hpow_pos : 0 < (c * ‖u‖ ^ p) ^ m / (m.factorial : ℝ) := by
    have hrp := Real.rpow_pos_of_pos hu0 p
    positivity
  have hexp_inv : Real.exp (-c * ‖u‖ ^ p) ≤ K * ‖u‖ ^ (-(3 : ℝ)) := by
    have h1 : Real.exp (-c * ‖u‖ ^ p) ≤
        ((c * ‖u‖ ^ p) ^ m / (m.factorial : ℝ))⁻¹ := by
      rw [show -c * ‖u‖ ^ p = -(c * ‖u‖ ^ p) by ring, Real.exp_neg]
      exact inv_anti₀ hpow_pos hexp_lb
    have h2 : ((c * ‖u‖ ^ p) ^ m / (m.factorial : ℝ))⁻¹ =
        K * ‖u‖ ^ (-((m : ℝ) * p)) := by
      dsimp only [K]
      rw [inv_div, mul_pow, ← Real.rpow_natCast (‖u‖ ^ p) m, ← Real.rpow_mul hu0.le,
        mul_comm p (m : ℝ), div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg hu0.le]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)) (by positivity))
  calc ‖u‖ ^ (2 - (d : ℝ) - α) * Real.exp (-c * ‖u‖ ^ p)
      ≤ ‖u‖ ^ (2 - (d : ℝ) - α) * (K * ‖u‖ ^ (-(3 : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_inv (Real.rpow_nonneg hu0.le _)
    _ = K * (‖u‖ ^ (2 - (d : ℝ) - α) * ‖u‖ ^ (-(3 : ℝ))) := by ring
    _ = K * ‖u‖ ^ (-(d : ℝ) - α - 1) := by
        rw [← Real.rpow_add hu0]; congr 2; ring

/-- Sub-exponential ($0 < \beta \le 1$) quadratic radial Davies gauge bound: for
$0 \le \lambda \le \gamma_0 \max(\rho, 1)^{\beta - 1}$,
$$\Gamma_{\beta, \alpha, \psi}(\rho, \lambda) \le C\,\lambda^2.$$ -/
theorem radialDaviesGauge_le_subexp (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (hβ0 : β ≠ 0) (hβ1 : β ≤ 1) :
    ∃ γ₀ > 0, ∃ C > 0, ∀ {ρ lam : ℝ}, 0 < ρ → 0 ≤ lam →
      lam ≤ γ₀ * (max ρ 1) ^ (β.toReal - 1) →
      radialDaviesGauge β d α ψ ρ lam ≤ C * lam ^ 2 := by
  have htop : β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hβ1
  have hβ_pos : 0 < β.toReal := ENNReal.toReal_pos hβ0 htop
  have hβ_le1 : β.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hβ1
  obtain ⟨L₁, L₂, γ₁, γ₂, htemp⟩ := hadm.hasTemperingProfile
  have hγ₁ : 0 < γ₁ := htemp.γ₁_pos
  have hL₁ : 0 < L₁ := htemp.L₁_pos
  let γ₀ : ℝ := γ₁ / 4
  have hγ₀ : 0 < γ₀ := by positivity
  have hout_int := integrableOn_exp_damped_compl_ball hadm hβ_pos (half_pos hγ₁)
  let I₁ : ℝ := ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
    ‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖
  let I₂ : ℝ := ∫ u in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
    ‖u‖ ^ (2 - (d : ℝ) - α) * Real.exp (-(γ₁ / 2) * ‖u‖ ^ β.toReal)
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg Metric.isOpen_ball.measurableSet fun u _ ↦
    mul_nonneg (sq_nonneg _) (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
  have hI₂_nn : 0 ≤ I₂ :=
    setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl fun u _ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _)
  let C : ℝ := Real.exp (2 * γ₀) * I₁ + L₁⁻¹ * I₂ + 1
  refine ⟨γ₀, hγ₀, C, by positivity, fun {ρ lam} hρ hlam hlam_le ↦ ?_⟩
  rw [radialDaviesGauge_split_unit hadm hρ hlam]
  have hrad_int := radialDaviesGauge_integrableOn hadm hρ hlam
  have hlam_le_γ₀ : lam ≤ γ₀ := by
    have h1 : (max ρ 1) ^ (β.toReal - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_max_right ρ 1) (by linarith)
    exact hlam_le.trans (mul_le_of_le_one_right hγ₀.le h1)
  have hpart1 :
      ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩ Metric.closedBall 0 1,
        (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ ≤
      lam ^ 2 * Real.exp (2 * γ₀) * I₁ := by
    refine (radialDaviesGauge_inner_unit_le hadm hρ hlam).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg lam)) hI₁_nn
  have hpart2 : ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩
      (Metric.closedBall 0 1)ᶜ,
      (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ ≤
      lam ^ 2 * L₁⁻¹ * I₂ := by
    have hpt2 : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩
        (Metric.closedBall 0 1)ᶜ,
        (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ ≤
          (lam ^ 2 * L₁⁻¹) *
            (‖u‖ ^ (2 - (d : ℝ) - α) * Real.exp (-(γ₁ / 2) * ‖u‖ ^ β.toReal)) := by
      intro u hu
      have huρ : ‖u‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
      have hu1 : 1 < ‖u‖ := by
        simpa [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hu.2
      have hu0 : 0 < ‖u‖ := zero_lt_one.trans hu1
      have h1 := exp_sub_one_sq_le (mul_nonneg hlam hu0.le)
      have hpow_le : (max ρ 1) ^ (β.toReal - 1) ≤ ‖u‖ ^ (β.toReal - 1) := by
        have hmax_ge : ‖u‖ ≤ max ρ 1 := huρ.trans (le_max_left ρ 1)
        rw [show β.toReal - 1 = -(1 - β.toReal) by ring,
          Real.rpow_neg (lt_of_lt_of_le zero_lt_one (le_max_right ρ 1)).le,
          Real.rpow_neg hu0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hu0 _)
          (Real.rpow_le_rpow hu0.le hmax_ge (by linarith))
      have h2lam : 2 * (lam * ‖u‖) ≤ (γ₁ / 2) * ‖u‖ ^ β.toReal := by
        have hmul : ‖u‖ ^ (β.toReal - 1) * ‖u‖ = ‖u‖ ^ β.toReal := by
          conv_lhs => arg 2; rw [← Real.rpow_one ‖u‖]
          rw [← Real.rpow_add hu0]; congr 1; ring
        calc 2 * (lam * ‖u‖)
            ≤ 2 * (γ₀ * (max ρ 1) ^ (β.toReal - 1) * ‖u‖) := by
              nlinarith [mul_le_mul_of_nonneg_right hlam_le hu0.le]
          _ ≤ 2 * (γ₀ * ‖u‖ ^ (β.toReal - 1) * ‖u‖) := by
              have := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le hγ₀.le) hu0.le
              linarith
          _ = (γ₁ / 2) * (‖u‖ ^ (β.toReal - 1) * ‖u‖) := by dsimp only [γ₀]; ring
          _ = (γ₁ / 2) * ‖u‖ ^ β.toReal := by rw [hmul]
      have hj_le := radialProfile_le_exp_of_one_lt (d := d) (α := α) htop htemp hu1
      have hpow_comb :
          ‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α) = ‖u‖ ^ (2 - (d : ℝ) - α) := by
        rw [← Real.rpow_two, ← Real.rpow_add hu0]; congr 1; ring
      calc (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖
          ≤ ((lam * ‖u‖) ^ 2 * Real.exp (2 * (lam * ‖u‖))) *
              (L₁⁻¹ * ‖u‖ ^ (-(d : ℝ) - α) *
                Real.exp (-(γ₁ * ‖u‖ ^ β.toReal))) :=
            mul_le_mul h1 hj_le (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
              (by positivity)
        _ ≤ ((lam * ‖u‖) ^ 2 * Real.exp ((γ₁ / 2) * ‖u‖ ^ β.toReal)) *
              (L₁⁻¹ * ‖u‖ ^ (-(d : ℝ) - α) *
                Real.exp (-(γ₁ * ‖u‖ ^ β.toReal))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2lam) (sq_nonneg _))
              (by positivity)
        _ = (lam ^ 2 * L₁⁻¹) * ((‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α)) *
              (Real.exp ((γ₁ / 2) * ‖u‖ ^ β.toReal) *
                Real.exp (-(γ₁ * ‖u‖ ^ β.toReal)))) := by ring
        _ = (lam ^ 2 * L₁⁻¹) *
              (‖u‖ ^ (2 - (d : ℝ) - α) * Real.exp (-(γ₁ / 2) * ‖u‖ ^ β.toReal)) := by
            rw [hpow_comb, ← Real.exp_add]; congr 3; ring
    have hmono2 := setIntegral_mono_on (hrad_int.mono_set inter_subset_left)
      ((hout_int.mono_set inter_subset_right).const_mul (lam ^ 2 * L₁⁻¹))
      (Metric.isClosed_closedBall.measurableSet.inter
        Metric.isClosed_closedBall.measurableSet.compl) hpt2
    rw [integral_const_mul] at hmono2
    have hsub2 : ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩
        (Metric.closedBall 0 1)ᶜ,
        ‖u‖ ^ (2 - (d : ℝ) - α) * Real.exp (-(γ₁ / 2) * ‖u‖ ^ β.toReal) ≤ I₂ :=
      setIntegral_mono_set hout_int
        (ae_of_all _ fun u ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _))
        (Eventually.of_forall inter_subset_right)
    exact hmono2.trans (mul_le_mul_of_nonneg_left hsub2 (by positivity))
  dsimp only [C]
  nlinarith [sq_nonneg lam]

/-- Elementary Young inequality for $p > 1$, $q = p / (p - 1)$: for all $a, b \ge 0$,
$a b \le a^p / p + b^q / q$. -/
private lemma young_rpow_le {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let q : ℝ := p / (p - 1)
    a * b ≤ a ^ p / p + b ^ q / q := by
  intro q
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := div_pos hp0 hp1
  have hsum : p⁻¹ + q⁻¹ = 1 := by dsimp only [q]; field_simp [hp0.ne', hp1.ne']; ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hp0.le)
    (inv_nonneg.mpr hq0.le) (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb q) hsum
  rw [← Real.rpow_mul ha, mul_inv_cancel₀ hp0.ne', Real.rpow_one,
    ← Real.rpow_mul hb, mul_inv_cancel₀ hq0.ne', Real.rpow_one,
    inv_mul_eq_div, inv_mul_eq_div] at hgm
  exact hgm

/-- Super-exponential ($1 < \beta < \infty$) uniform-in-$\rho$ radial Davies gauge bounds:
with conjugate exponent $q = \beta / (\beta - 1)$,
$$\Gamma_{\beta, \alpha, \psi}(\rho, \lambda) \le C_q \lambda^2 \quad (0 \le \lambda \le 1),$$
$$\Gamma_{\beta, \alpha, \psi}(\rho, \lambda) \le C_s \exp(K \lambda^q) \quad (\lambda \ge 0).$$ -/
theorem radialDaviesGauge_le_superexp (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (hβ1 : 1 < β) (hβtop : β ≠ ⊤) :
    ∃ C_q > 0, ∃ C_s > 0, ∃ K > 0,
      (∀ {ρ lam : ℝ}, 0 < ρ → 0 ≤ lam → lam ≤ 1 →
        radialDaviesGauge β d α ψ ρ lam ≤ C_q * lam ^ 2) ∧
      (∀ {ρ lam : ℝ}, 0 < ρ → 0 ≤ lam →
        radialDaviesGauge β d α ψ ρ lam ≤
          C_s * Real.exp (K * lam ^ (β.toReal / (β.toReal - 1)))) := by
  have hβr : 1 < β.toReal :=
    ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hβtop hβ1
  have hβ_pos : 0 < β.toReal := zero_lt_one.trans hβr
  have hβm1 : 0 < β.toReal - 1 := sub_pos.mpr hβr
  let q : ℝ := β.toReal / (β.toReal - 1)
  have hq_gt1 : 1 < q := (one_lt_div hβm1).mpr (by linarith)
  obtain ⟨L₁, L₂, γ₁, γ₂, htemp⟩ := hadm.hasTemperingProfile
  have hγ₁ : 0 < γ₁ := htemp.γ₁_pos
  have hL₁ : 0 < L₁ := htemp.L₁_pos
  let c_s : ℝ := (β.toReal * (γ₁ / 2)) ^ (β.toReal⁻¹)
  have hc_s : 0 < c_s := Real.rpow_pos_of_pos (by positivity) _
  let K₁ : ℝ := (2 / c_s) ^ q / q
  have hK₁_pos : 0 < K₁ := by positivity
  have hyoung : ∀ {lam s : ℝ}, 0 ≤ lam → 0 ≤ s →
      2 * lam * s ≤ (γ₁ / 2) * s ^ β.toReal + K₁ * lam ^ q := by
    intro lam s hlam hs
    have h1 := young_rpow_le hβr (a := c_s * s) (b := (2 / c_s) * lam)
      (mul_nonneg hc_s.le hs) (by positivity)
    dsimp only at h1
    have hlhs : (c_s * s) * ((2 / c_s) * lam) = 2 * lam * s := by
      field_simp [hc_s.ne']
    have ha : (c_s * s) ^ β.toReal / β.toReal = (γ₁ / 2) * s ^ β.toReal := by
      rw [Real.mul_rpow hc_s.le hs, show c_s ^ β.toReal = β.toReal * (γ₁ / 2) by
        dsimp only [c_s]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hβ_pos.ne',
          Real.rpow_one]]
      field_simp [hβ_pos.ne']
    have hb : ((2 / c_s) * lam) ^ q / q = K₁ * lam ^ q := by
      dsimp only [K₁]; rw [Real.mul_rpow (by positivity) hlam]; ring
    dsimp only [q] at hb
    linarith
  have hout_int := integrableOn_exp_damped_compl_ball hadm hβ_pos (half_pos hγ₁)
  let I₁ : ℝ := ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
    ‖u‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖
  let I₂ : ℝ := ∫ u in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
    ‖u‖ ^ (2 - (d : ℝ) - α) * Real.exp (-(γ₁ / 2) * ‖u‖ ^ β.toReal)
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg Metric.isOpen_ball.measurableSet fun u _ ↦
    mul_nonneg (sq_nonneg _) (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
  have hI₂_nn : 0 ≤ I₂ :=
    setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl fun u _ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _)
  have hmaster : ∀ {ρ lam : ℝ}, 0 < ρ → 0 ≤ lam →
      radialDaviesGauge β d α ψ ρ lam ≤
        lam ^ 2 * (Real.exp (2 * lam) * I₁ + L₁⁻¹ * Real.exp (K₁ * lam ^ q) * I₂) := by
    intro ρ lam hρ hlam
    rw [radialDaviesGauge_split_unit hadm hρ hlam]
    have hrad_int := radialDaviesGauge_integrableOn hadm hρ hlam
    have hpart1 := radialDaviesGauge_inner_unit_le hadm hρ hlam
    have hpart2 : ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩
        (Metric.closedBall 0 1)ᶜ,
        (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ ≤
        lam ^ 2 * L₁⁻¹ * Real.exp (K₁ * lam ^ q) * I₂ := by
      have hpt2 : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩
          (Metric.closedBall 0 1)ᶜ,
          (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖ ≤
            (lam ^ 2 * L₁⁻¹ * Real.exp (K₁ * lam ^ q)) *
              (‖u‖ ^ (2 - (d : ℝ) - α) * Real.exp (-(γ₁ / 2) * ‖u‖ ^ β.toReal)) := by
        intro u hu
        have hu1 : 1 < ‖u‖ := by
          simpa [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hu.2
        have hu0 : 0 < ‖u‖ := zero_lt_one.trans hu1
        have h1 := exp_sub_one_sq_le (mul_nonneg hlam hu0.le)
        have h2 := hyoung hlam hu0.le
        have hj_le := radialProfile_le_exp_of_one_lt (d := d) (α := α) hβtop htemp hu1
        have hpow_comb :
            ‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α) = ‖u‖ ^ (2 - (d : ℝ) - α) := by
          rw [← Real.rpow_two, ← Real.rpow_add hu0]; congr 1; ring
        have hexp_le : Real.exp (2 * (lam * ‖u‖)) ≤
            Real.exp (K₁ * lam ^ q) * Real.exp ((γ₁ / 2) * ‖u‖ ^ β.toReal) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        calc (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile β d α ψ ‖u‖
            ≤ ((lam * ‖u‖) ^ 2 * Real.exp (2 * (lam * ‖u‖))) *
                (L₁⁻¹ * ‖u‖ ^ (-(d : ℝ) - α) *
                  Real.exp (-(γ₁ * ‖u‖ ^ β.toReal))) :=
              mul_le_mul h1 hj_le (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
                (by positivity)
          _ ≤ ((lam * ‖u‖) ^ 2 *
                (Real.exp (K₁ * lam ^ q) * Real.exp ((γ₁ / 2) * ‖u‖ ^ β.toReal))) *
                (L₁⁻¹ * ‖u‖ ^ (-(d : ℝ) - α) *
                  Real.exp (-(γ₁ * ‖u‖ ^ β.toReal))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)) (by positivity)
          _ = (lam ^ 2 * L₁⁻¹ * Real.exp (K₁ * lam ^ q)) *
                ((‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α)) *
                  (Real.exp ((γ₁ / 2) * ‖u‖ ^ β.toReal) *
                    Real.exp (-(γ₁ * ‖u‖ ^ β.toReal)))) := by ring
          _ = (lam ^ 2 * L₁⁻¹ * Real.exp (K₁ * lam ^ q)) *
                (‖u‖ ^ (2 - (d : ℝ) - α) *
                  Real.exp (-(γ₁ / 2) * ‖u‖ ^ β.toReal)) := by
              rw [hpow_comb, ← Real.exp_add]; congr 3; ring
      have hmono2 := setIntegral_mono_on (hrad_int.mono_set inter_subset_left)
        ((hout_int.mono_set inter_subset_right).const_mul
          (lam ^ 2 * L₁⁻¹ * Real.exp (K₁ * lam ^ q)))
        (Metric.isClosed_closedBall.measurableSet.inter
          Metric.isClosed_closedBall.measurableSet.compl) hpt2
      rw [integral_const_mul] at hmono2
      have hsub2 : ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩
          (Metric.closedBall 0 1)ᶜ,
          ‖u‖ ^ (2 - (d : ℝ) - α) * Real.exp (-(γ₁ / 2) * ‖u‖ ^ β.toReal) ≤ I₂ :=
        setIntegral_mono_set hout_int
          (ae_of_all _ fun u ↦
            mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _))
          (Eventually.of_forall inter_subset_right)
      exact hmono2.trans (mul_le_mul_of_nonneg_left hsub2 (by positivity))
    linarith
  let C_q : ℝ := Real.exp 2 * I₁ + L₁⁻¹ * Real.exp K₁ * I₂ + 1
  let K : ℝ := K₁ + 3
  let C_s : ℝ := 4 * Real.exp 3 * (I₁ + L₁⁻¹ * I₂ + 1)
  refine ⟨C_q, by positivity, C_s, by positivity, K, by positivity, ?_, ?_⟩
  · intro ρ lam hρ hlam hlam1
    have hq_le1 : lam ^ q ≤ 1 := Real.rpow_le_one hlam hlam1 (by positivity)
    have h1 := hmaster hρ hlam
    have he1 : Real.exp (2 * lam) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (K₁ * lam ^ q) ≤ Real.exp K₁ :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hbr :
        Real.exp (2 * lam) * I₁ + L₁⁻¹ * Real.exp (K₁ * lam ^ q) * I₂ ≤ C_q := by
      dsimp only [C_q]
      have ha := mul_le_mul_of_nonneg_right he1 hI₁_nn
      have hb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he2 (inv_nonneg.mpr hL₁.le)) hI₂_nn
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hbr (sq_nonneg lam)).trans_eq (mul_comm _ _))
  · intro ρ lam hρ hlam
    have h1 := hmaster hρ hlam
    have hlam_le_q : lam ≤ 1 + lam ^ q := by
      rcases le_total lam 1 with h | h
      · linarith [Real.rpow_nonneg hlam q]
      · have : lam ^ (1 : ℝ) ≤ lam ^ q := Real.rpow_le_rpow_of_exponent_le h hq_gt1.le
        rw [Real.rpow_one] at this; linarith
    have hsq : lam ^ 2 ≤ 4 * Real.exp (1 + lam ^ q) :=
      (sq_le_four_mul_exp hlam).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlam_le_q) (by norm_num))
    have he1 : Real.exp (2 * lam) ≤ Real.exp (2 + 2 * lam ^ q) :=
      Real.exp_le_exp.mpr (by linarith)
    have hcomb1 : lam ^ 2 * Real.exp (2 * lam) ≤ 4 * Real.exp 3 * Real.exp (K * lam ^ q) := by
      calc lam ^ 2 * Real.exp (2 * lam)
          ≤ (4 * Real.exp (1 + lam ^ q)) * Real.exp (2 + 2 * lam ^ q) :=
            mul_le_mul hsq he1 (Real.exp_nonneg _) (by positivity)
        _ = 4 * Real.exp 3 * Real.exp (3 * lam ^ q) := by
            rw [mul_assoc 4, ← Real.exp_add, mul_assoc 4, ← Real.exp_add]; congr 2; ring
        _ ≤ 4 * Real.exp 3 * Real.exp (K * lam ^ q) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            dsimp only [K]; nlinarith [Real.rpow_nonneg hlam q]
    have hcomb2 : lam ^ 2 * Real.exp (K₁ * lam ^ q) ≤
        4 * Real.exp 3 * Real.exp (K * lam ^ q) := by
      calc lam ^ 2 * Real.exp (K₁ * lam ^ q)
          ≤ (4 * Real.exp (1 + lam ^ q)) * Real.exp (K₁ * lam ^ q) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
        _ = 4 * Real.exp 1 * Real.exp ((K₁ + 1) * lam ^ q) := by
            rw [mul_assoc 4, ← Real.exp_add, mul_assoc 4, ← Real.exp_add]; congr 2; ring
        _ ≤ 4 * Real.exp 3 * Real.exp (K * lam ^ q) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num))
              (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
            dsimp only [K]; nlinarith [Real.rpow_nonneg hlam q]
    have hstep1 :
        lam ^ 2 * (Real.exp (2 * lam) * I₁ + L₁⁻¹ * Real.exp (K₁ * lam ^ q) * I₂) =
        (lam ^ 2 * Real.exp (2 * lam)) * I₁ +
          L₁⁻¹ * (lam ^ 2 * Real.exp (K₁ * lam ^ q)) * I₂ := by ring
    rw [hstep1] at h1
    refine h1.trans ?_
    have ha := mul_le_mul_of_nonneg_right hcomb1 hI₁_nn
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcomb2 (inv_nonneg.mpr hL₁.le)) hI₂_nn
    have hpos_e : 0 ≤ 4 * Real.exp 3 * Real.exp (K * lam ^ q) := by positivity
    dsimp only [C_s, q] at *
    linarith

/-- Truncated ($\beta = \infty$) uniform-in-$\rho$ radial Davies gauge bounds:
$$\Gamma_{\infty, \alpha, \psi}(\rho, \lambda) \le C_q \lambda^2 \quad (0 \le \lambda \le 1),$$
$$\Gamma_{\infty, \alpha, \psi}(\rho, \lambda) \le C_t e^{3\lambda} \quad (\lambda \ge 0).$$ -/
theorem radialDaviesGauge_le_top (hadm : IsAdmissibleJumpKernel ⊤ α ψ κ) :
    ∃ C_q > 0, ∃ C_t > 0,
      (∀ {ρ lam : ℝ}, 0 < ρ → 0 ≤ lam → lam ≤ 1 →
        radialDaviesGauge ⊤ d α ψ ρ lam ≤ C_q * lam ^ 2) ∧
      (∀ {ρ lam : ℝ}, 0 < ρ → 0 ≤ lam →
        radialDaviesGauge ⊤ d α ψ ρ lam ≤ C_t * Real.exp (3 * lam)) := by
  let I₁ : ℝ := ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
    ‖u‖ ^ 2 * stableLikeRadialProfile ⊤ d α ψ ‖u‖
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg Metric.isOpen_ball.measurableSet fun u _ ↦
    mul_nonneg (sq_nonneg _) (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
  have hmaster : ∀ {ρ lam : ℝ}, 0 < ρ → 0 ≤ lam →
      radialDaviesGauge ⊤ d α ψ ρ lam ≤ lam ^ 2 * Real.exp (2 * lam) * I₁ := by
    intro ρ lam hρ hlam
    rw [radialDaviesGauge_split_unit hadm hρ hlam]
    have hzero : ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ∩
        (Metric.closedBall 0 1)ᶜ,
        (Real.exp (lam * ‖u‖) - 1) ^ 2 * stableLikeRadialProfile ⊤ d α ψ ‖u‖ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      have hu1 : 1 < ‖u‖ := by
        simpa [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hu.2
      simp [stableLikeRadialProfile_top_of_one_lt d α ψ hu1]
    rw [hzero, add_zero]
    exact radialDaviesGauge_inner_unit_le hadm hρ hlam
  refine ⟨Real.exp 2 * I₁ + 1, by positivity, 4 * I₁ + 1, by positivity, ?_, ?_⟩
  · intro ρ lam hρ hlam hlam1
    have h1 := hmaster hρ hlam
    have he : Real.exp (2 * lam) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    nlinarith [sq_nonneg lam, mul_le_mul_of_nonneg_right he hI₁_nn]
  · intro ρ lam hρ hlam
    have h1 := hmaster hρ hlam
    have hsq := sq_le_four_mul_exp hlam
    have hcomb : lam ^ 2 * Real.exp (2 * lam) ≤ 4 * Real.exp (3 * lam) := by
      calc lam ^ 2 * Real.exp (2 * lam)
          ≤ (4 * Real.exp lam) * Real.exp (2 * lam) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
        _ = 4 * Real.exp (3 * lam) := by
            rw [mul_assoc, ← Real.exp_add, show lam + 2 * lam = 3 * lam by ring]
    have h2 := mul_le_mul_of_nonneg_right hcomb hI₁_nn
    linarith [Real.exp_pos (3 * lam)]

end RadialGaugeBounds

/-! ### 4. On-Diagonal Upper Bounds and Universal Small-Jump Bound -/

section OnDiagonalAndSmallJump

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Global on-diagonal upper bound in the pure-stable regime $\beta = 0$:
$p(t, x, y) \le C\,t^{-d/\alpha}$ for all $t > 0$ and $x, y \in \mathbb{R}^d$. -/
theorem heatKernel_le_onDiag_zero (hsys : IsJumpHuntHeatKernel 0 α ψ κ p pD) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      p t x y ≤ C * t ^ (-(d : ℝ) / α) := by
  obtain ⟨C₀, hC₀, C_M, hC_M, L₃, hL₃, hdm⟩ := heatKernel_le_davies_meyer_massive hsys
  have hα : 0 < α := hsys.admissible.alpha_pos
  refine ⟨C₀ * Real.exp C_M + L₃, by positivity, fun {t} ht x y ↦ ?_⟩
  let ρ : ℝ := t ^ (1 / α)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos ht _
  have hbound := hdm hρ le_rfl ht x y
  simp only [↓reduceIte, neg_zero, zero_mul, radialDaviesGauge_zero, mul_zero, add_zero,
    zero_add] at hbound
  have hρ_neg : ρ ^ (-α) * t = 1 := by
    dsimp only [ρ]
    rw [← Real.rpow_mul ht.le, show (1 / α) * (-α) = -1 by field_simp [hα.ne'],
      Real.rpow_neg_one, inv_mul_cancel₀ ht.ne']
  have hj_le :
      t * (L₃ * stableLikeRadialProfile 0 d α ψ ρ) ≤ L₃ * t ^ (-(d : ℝ) / α) := by
    have hj := stableLikeRadialProfile_le_rpow d α hsys.admissible.hasTemperingProfile hρ
    have hpow : t * ρ ^ (-(d : ℝ) - α) = t ^ (-(d : ℝ) / α) := by
      dsimp only [ρ]
      rw [← Real.rpow_mul ht.le, show (1 / α) * (-(d : ℝ) - α) = -(d : ℝ) / α - 1 by
        field_simp [hα.ne']]
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; congr 1; ring
    calc t * (L₃ * stableLikeRadialProfile 0 d α ψ ρ)
        ≤ t * (L₃ * ρ ^ (-(d : ℝ) - α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hL₃.le) ht.le
      _ = L₃ * (t * ρ ^ (-(d : ℝ) - α)) := by ring
      _ = L₃ * t ^ (-(d : ℝ) / α) := by rw [hpow]
  rw [mul_assoc C_M, hρ_neg, mul_one] at hbound
  linarith

/-- Global two-regime on-diagonal upper bound valid for every $\beta \in [0, \infty]$:
$p(t, x, y) \le C\,\max(t^{-d/\alpha}, t^{-d/2})$ for all $t > 0$ and $x, y \in \mathbb{R}^d$. -/
theorem heatKernel_le_onDiag_twoRegime (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      p t x y ≤ C * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) := by
  obtain ⟨C, hC, L₃, _, hdm⟩ := heatKernel_le_davies_twoRegime_of_uniform_gauge hsys
  refine ⟨C, hC, fun {t} ht x y ↦ ?_⟩
  have h := hdm (lam := 0) (G := 0) le_rfl ht
    (fun ρ _ ↦ by simp only [radialDaviesGauge_zero, le_rfl]) x y
  simpa only [neg_zero, zero_mul, mul_zero, add_zero, Real.exp_zero, mul_one] using h

/-- Universal small-jump off-diagonal Davies–Meyer upper bound: letting
$K = \lceil 12 (d / \alpha + 1) \rceil + 1$, whenever $c_0 e^3 K^\alpha t \le \|x - y\|^\alpha$,
$$p(t, x, y) \le C_0 e^{\mathbf{1}_{\beta \ne 0} C_M t}\,t\,\|x - y\|^{-d - \alpha}
    \left(\frac{c_0 K^\alpha t}{\|x - y\|^\alpha}\right)^{K / 6}
  + t L_3 j(\|x - y\| / K).$$ -/
theorem heatKernel_le_smallJump (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    let K : ℕ := Nat.ceil (12 * ((d : ℝ) / α + 1)) + 1
    ∃ c₀ > 0, ∃ L₃ > 0, ∃ C₀ > 0, ∃ C_M > 0,
      ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
        let r : ℝ := ‖x - y‖
        0 < r → c₀ * Real.exp 3 * (K : ℝ) ^ α * t ≤ r ^ α →
        p t x y ≤
          (C₀ * Real.exp (if β = 0 then 0 else C_M * t)) * t * r ^ (-(d : ℝ) - α) *
            (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6) +
          t * (L₃ * stableLikeRadialProfile β d α ψ (r / (K : ℝ))) := by
  intro K
  obtain ⟨C_d, hC_d, C_M, hC_M, L₃, hL₃, hdm⟩ := heatKernel_le_davies_meyer_massive hsys
  obtain ⟨C_g, hC_g, hgauge⟩ := radialDaviesGauge_le_universal hsys.admissible
  have hα : 0 < α := hsys.admissible.alpha_pos
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hK_ge : 12 * ((d : ℝ) / α + 1) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let c₀ : ℝ := 14 * L₃ * C_g + C_M
  have hc₀ : 0 < c₀ := by positivity
  let C₀ : ℝ := C_d * Real.exp 2 * c₀ ^ ((d : ℝ) / α + 1) * (K : ℝ) ^ ((d : ℝ) + α)
  refine ⟨c₀, hc₀, L₃, hL₃, C₀, by positivity, C_M, hC_M,
    fun {t} ht x y hr hcond ↦ ?_⟩
  let r : ℝ := ‖x - y‖
  let ρ : ℝ := r / (K : ℝ)
  have hρ : 0 < ρ := div_pos hr hK_pos
  have hρ_α : ρ ^ α = r ^ α / (K : ℝ) ^ α := Real.div_rpow hr.le hK_pos.le α
  have hratio_ge : Real.exp 3 ≤ ρ ^ α / (c₀ * t) := by
    rw [le_div_iff₀ (mul_pos hc₀ ht), hρ_α, le_div_iff₀ (Real.rpow_pos_of_pos hK_pos α)]
    linarith
  have hratio_pos : 0 < ρ ^ α / (c₀ * t) := lt_of_lt_of_le (Real.exp_pos 3) hratio_ge
  have hlog_ge : 3 ≤ Real.log (ρ ^ α / (c₀ * t)) := by
    have := Real.log_le_log (Real.exp_pos 3) hratio_ge
    rwa [Real.log_exp] at this
  let lam : ℝ := (1 / (3 * ρ)) * Real.log (ρ ^ α / (c₀ * t))
  have hlam : 0 ≤ lam := mul_nonneg (by positivity) (by linarith)
  have h3lam : 3 * lam * ρ = Real.log (ρ ^ α / (c₀ * t)) := by
    dsimp only [lam]; field_simp [hρ.ne']
  have hbound := hdm hρ hlam ht x y
  have hG_term : 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t ≤ 1 := by
    have hg := hgauge hρ hlam
    have hρ_inv : ρ ^ (-α) * ρ ^ α = 1 := by
      rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero]
    calc 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t
        ≤ 14 * L₃ * (C_g * ρ ^ (-α) * Real.exp (3 * lam * ρ)) * t := by
          have := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 14 * L₃)
          exact mul_le_mul_of_nonneg_right this ht.le
      _ = (14 * L₃ * C_g) * ρ ^ (-α) * t * (ρ ^ α / (c₀ * t)) := by
          rw [h3lam, Real.exp_log hratio_pos]; ring
      _ = ((14 * L₃ * C_g) / c₀) * (ρ ^ (-α) * ρ ^ α) := by
          field_simp [hc₀.ne', ht.ne']
      _ ≤ 1 * 1 := by
          rw [hρ_inv]
          have hdiv : (14 * L₃ * C_g) / c₀ ≤ 1 :=
            (div_le_one hc₀).mpr (by dsimp only [c₀]; linarith)
          linarith
      _ = 1 := mul_one 1
  let ρ₀ : ℝ := if β = 0 then ρ else min ρ 1
  have hM_small : C_M * ρ ^ (-α) * t ≤ 1 := by
    have hinv_le : c₀ * t / ρ ^ α ≤ Real.exp (-3) := by
      rw [Real.exp_neg, div_eq_mul_inv,
        show c₀ * t * (ρ ^ α)⁻¹ = (ρ ^ α / (c₀ * t))⁻¹ by
          rw [inv_div, div_eq_mul_inv]]
      exact inv_anti₀ (Real.exp_pos 3) hratio_ge
    have he3 : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hle1 : c₀ * t * ρ ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg hρ.le, ← div_eq_mul_inv]
      exact hinv_le.trans he3
    have hCM_le : C_M ≤ c₀ := by
      dsimp only [c₀]
      linarith [mul_pos (mul_pos hL₃ hC_g) (by norm_num : (0 : ℝ) < 14)]
    calc C_M * ρ ^ (-α) * t = C_M * (t * ρ ^ (-α)) := by ring
      _ ≤ c₀ * (t * ρ ^ (-α)) := mul_le_mul_of_nonneg_right hCM_le (by positivity)
      _ = c₀ * t * ρ ^ (-α) := by ring
      _ ≤ 1 := hle1
  have hM_term : C_M * ρ₀ ^ (-α) * t ≤ 1 + (if β = 0 then 0 else C_M * t) := by
    by_cases hβ : β = 0
    · simp only [ρ₀, hβ, ↓reduceIte, add_zero]; exact hM_small
    · simp only [ρ₀, hβ, ↓reduceIte]
      rcases le_total ρ 1 with hρ1 | h1ρ
      · rw [min_eq_left hρ1]; linarith [mul_pos hC_M ht]
      · rw [min_eq_right h1ρ, Real.one_rpow, mul_one]; linarith
  let u : ℝ := c₀ * (K : ℝ) ^ α * t / r ^ α
  have hu_pos : 0 < u := by positivity
  have hu_eq : u = (ρ ^ α / (c₀ * t))⁻¹ := by
    dsimp only [u]; rw [hρ_α, inv_div]
    field_simp [hc₀.ne', ht.ne', (Real.rpow_pos_of_pos hr α).ne']
  have hu_le1 : u ≤ 1 := by
    rw [hu_eq]
    exact (inv_anti₀ (Real.exp_pos 3) hratio_ge).trans
      (by rw [← Real.exp_neg]; exact Real.exp_le_one_iff.mpr (by norm_num))
  have hexp_r : Real.exp (-lam * r) = u ^ ((K : ℝ) / 3) := by
    have hlam_r : -lam * r = ((K : ℝ) / 3) * Real.log u := by
      rw [hu_eq, Real.log_inv]
      dsimp only [lam, ρ]
      field_simp [hr.ne', hK_pos.ne']
      rw [mul_div_cancel_left₀ _ hr.ne']
    rw [hlam_r, mul_comm, ← Real.rpow_def_of_pos hu_pos]
  have hu_split : u ^ ((K : ℝ) / 3) ≤ u ^ ((d : ℝ) / α + 1) * u ^ ((K : ℝ) / 6) := by
    have h1 : u ^ ((K : ℝ) / 3) =
        u ^ ((d : ℝ) / α + 1) * u ^ ((K : ℝ) / 3 - ((d : ℝ) / α + 1)) := by
      rw [← Real.rpow_add hu_pos]; congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu_pos.le _)
    exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 (by linarith)
  have ht_comb : t ^ (-(d : ℝ) / α) * u ^ ((d : ℝ) / α + 1) =
      c₀ ^ ((d : ℝ) / α + 1) * (K : ℝ) ^ ((d : ℝ) + α) * t * r ^ (-(d : ℝ) - α) := by
    dsimp only [u]
    rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hr.le _),
      Real.mul_rpow (by positivity) ht.le,
      Real.mul_rpow hc₀.le (Real.rpow_nonneg hK_pos.le _),
      ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hr.le]
    have hK_exp : α * ((d : ℝ) / α + 1) = (d : ℝ) + α := by field_simp [hα.ne']
    have ht_exp : t ^ (-(d : ℝ) / α) * t ^ ((d : ℝ) / α + 1) = t := by
      rw [← Real.rpow_add ht,
        show -(d : ℝ) / α + ((d : ℝ) / α + 1) = 1 by ring, Real.rpow_one]
    have hr_div : ∀ a : ℝ, a / ‖x - y‖ ^ ((d : ℝ) + α) = a * r ^ (-(d : ℝ) - α) := fun a ↦ by
      rw [div_eq_mul_inv, show -(d : ℝ) - α = -((d : ℝ) + α) by ring, Real.rpow_neg hr.le]
    rw [hK_exp, hr_div]
    calc t ^ (-(d : ℝ) / α) *
          (c₀ ^ ((d : ℝ) / α + 1) * (K : ℝ) ^ ((d : ℝ) + α) * t ^ ((d : ℝ) / α + 1) *
            r ^ (-(d : ℝ) - α))
        = c₀ ^ ((d : ℝ) / α + 1) * (K : ℝ) ^ ((d : ℝ) + α) *
            (t ^ (-(d : ℝ) / α) * t ^ ((d : ℝ) / α + 1)) * r ^ (-(d : ℝ) - α) := by ring
      _ = c₀ ^ ((d : ℝ) / α + 1) * (K : ℝ) ^ ((d : ℝ) + α) * t *
            r ^ (-(d : ℝ) - α) := by rw [ht_exp]
  refine hbound.trans (add_le_add ?_ le_rfl)
  have hexp_bd : Real.exp (-lam * r + 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t +
      C_M * ρ₀ ^ (-α) * t) ≤
      Real.exp (-lam * r) * Real.exp 2 * Real.exp (if β = 0 then 0 else C_M * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc C_d * t ^ (-(d : ℝ) / α) *
        Real.exp (-lam * r + 14 * L₃ * radialDaviesGauge β d α ψ ρ lam * t +
          C_M * ρ₀ ^ (-α) * t)
      ≤ C_d * t ^ (-(d : ℝ) / α) *
          (Real.exp (-lam * r) * Real.exp 2 * Real.exp (if β = 0 then 0 else C_M * t)) :=
        mul_le_mul_of_nonneg_left hexp_bd (by positivity)
    _ ≤ C_d * t ^ (-(d : ℝ) / α) *
          ((u ^ ((d : ℝ) / α + 1) * u ^ ((K : ℝ) / 6)) *
            Real.exp 2 * Real.exp (if β = 0 then 0 else C_M * t)) := by
        rw [hexp_r]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hu_split (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = C_d * Real.exp 2 * Real.exp (if β = 0 then 0 else C_M * t) *
          (t ^ (-(d : ℝ) / α) * u ^ ((d : ℝ) / α + 1)) * u ^ ((K : ℝ) / 6) := by ring
    _ = (C₀ * Real.exp (if β = 0 then 0 else C_M * t)) * t * r ^ (-(d : ℝ) - α) *
          u ^ ((K : ℝ) / 6) := by
        rw [ht_comb]; dsimp only [C₀]; ring

end OnDiagonalAndSmallJump

end ProbabilityTheory
