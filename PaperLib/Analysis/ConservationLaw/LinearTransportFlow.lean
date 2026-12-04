module

public import PaperLib.Analysis.ConservationLaw.CharacteristicFlowCalc
public import PaperLib.Analysis.ConservationLaw.NonlocalScalar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Transport Characteristic Calculus

This module develops (under standard Lean axioms) the complete one-dimensional linear transport
characteristic calculus on $[0, T] \times \mathbb{R}$ for the continuity / linear transport
equation
$$\partial_t u(t, x) + \partial_x\bigl(a(t, x)\,u(t, x)\bigr) = 0, \qquad u(0, x) = u_0(x),$$
via the characteristic representation
$$u(t, x) = u_0\bigl(\xi_a(0; t, x)\bigr)\,J_{a,b}(t, x),$$
where $\xi_a$ is `ConservationLaw.charFlow`, $J_{a,b}$ is `ConservationLaw.charJacobian`, and
$b = \partial_x a$.

## Main declarations

* `ConservationLaw.charJacobianAt_pos`, `ConservationLaw.charJacobian_pos`,
  `ConservationLaw.charJacobianAt_le_exp`, `ConservationLaw.charJacobian_le_exp`: positivity and
  exponential upper bounds for characteristic Jacobian factors.
* `ConservationLaw.continuousOn_charJacobianAt`, `ConservationLaw.continuousOn_charJacobian`,
  `ConservationLaw.abs_charJacobianAt_sub_le`, `ConservationLaw.abs_charJacobian_sub_le`,
  `ConservationLaw.abs_charJacobian_space_sub_le_weighted`: joint continuity, spacetime Lipschitz
  bounds, and time-weighted spatial Lipschitz bounds for characteristic Jacobians.
* `ConservationLaw.hasDerivAt_charJacobianAt_space`,
  `ConservationLaw.hasDerivAt_charJacobian_space`: exact spatial derivatives of characteristic
  Jacobians.
* `ConservationLaw.linearTransportSol`, `ConservationLaw.linearTransportSol_def`,
  `ConservationLaw.linearTransportSol_apply`, `ConservationLaw.linearTransportSol_zero`,
  `ConservationLaw.linearTransportSol_comp_charFlow`,
  `ConservationLaw.linearTransportSol_semigroup`: linear transport characteristic formula and
  semigroup identities.
* `ConservationLaw.continuousOn_linearTransportSol`, `ConservationLaw.abs_linearTransportSol_le`,
  `ConservationLaw.abs_linearTransportSol_space_lip_weighted`,
  `ConservationLaw.abs_linearTransportSol_field_sub_le`: continuity, $L^\infty$ bound,
  time-weighted spatial Lipschitz bound, and two-field perturbation estimate.
* `ConservationLaw.hasDerivAt_linearTransportSol_space`,
  `ConservationLaw.continuousOn_deriv_linearTransportSol_space`,
  `ConservationLaw.abs_deriv_linearTransportSol_space_lip_weighted`,
  `ConservationLaw.abs_deriv_linearTransportSol_time_lip`: exact spatial derivative, joint
  continuity, and spatial/temporal Lipschitz bounds for $\partial_x u$.
* `ConservationLaw.hasDerivWithinAt_linearTransportSol_time`: proof that `linearTransportSol`
  satisfies the linear transport PDE $\partial_t u + a\,\partial_x u + b\,u = 0$ on
  $[0, T] \times \mathbb{R}$.
-/

public section

noncomputable section

namespace ConservationLaw

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology

/-! ### 1. Private analytic helpers -/

/-- Helper converting an `abs`-Lipschitz hypothesis into a `norm`-Lipschitz hypothesis on `ℝ`. -/
private lemma norm_lip_of_abs_lip {a : ℝ → ℝ → ℝ} {T C : ℝ}
    (hlip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C * |y - z|) :
    ∀ τ ∈ Icc 0 T, ∀ y z, ‖a τ y - a τ z‖ ≤ C * ‖y - z‖ := fun τ hτ y z ↦ by
  simpa [Real.norm_eq_abs] using hlip τ hτ y z

/-- Helper deriving global spatial Lipschitz continuity from a uniformly bounded derivative. -/
private lemma abs_lip_of_hasDerivAt_bdd {f f' : ℝ → ℝ} {C : ℝ}
    (hderiv : ∀ y, HasDerivAt f (f' y) y) (hbdd : ∀ y, |f' y| ≤ C) :
    ∀ y z, |f y - f z| ≤ C * |y - z| := fun y z ↦ by
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ ↦ (hderiv w).hasDerivWithinAt)
      (fun w _ ↦ by rw [Real.norm_eq_abs]; exact hbdd w)
      convex_univ (mem_univ z) (mem_univ y)

/-- Mean-value Lipschitz bound for `Real.exp` on `(-∞, M]`. -/
private lemma abs_exp_sub_exp_le {A B M : ℝ} (hA : A ≤ M) (hB : B ≤ M) :
    |Real.exp A - Real.exp B| ≤ Real.exp M * |A - B| := by
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ ↦ (Real.hasDerivAt_exp w).hasDerivWithinAt)
      (fun w hw ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos w)]
        exact Real.exp_le_exp.mpr hw)
      (convex_Iic M) hB hA

/-- Product difference bound `|a₂ * b₂ - a₁ * b₁| ≤ dA * B + A * dB`. -/
private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ A B dA dB : ℝ}
    (hA : 0 ≤ A)
    (ha₁ : |a₁| ≤ A) (hb₂ : |b₂| ≤ B)
    (hda : |a₂ - a₁| ≤ dA) (hdb : |b₂ - b₁| ≤ dB) :
    |a₂ * b₂ - a₁ * b₁| ≤ dA * B + A * dB := by
  have hsp : a₂ * b₂ - a₁ * b₁ = (a₂ - a₁) * b₂ + a₁ * (b₂ - b₁) := by ring
  rw [hsp]
  have h1 : |(a₂ - a₁) * b₂| ≤ dA * B := by
    rw [abs_mul]; exact mul_le_mul hda hb₂ (abs_nonneg _) ((abs_nonneg _).trans hda)
  have h2 : |a₁ * (b₂ - b₁)| ≤ A * dB := by
    rw [abs_mul]; exact mul_le_mul ha₁ hdb (abs_nonneg _) hA
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Square difference bound `|a₂ ^ 2 - a₁ ^ 2| ≤ 2 * M * d` for nonnegative bounded reals. -/
private lemma abs_sq_sub_sq_le {a₁ a₂ M d : ℝ}
    (ha₁_nn : 0 ≤ a₁) (ha₂_nn : 0 ≤ a₂) (ha₁ : a₁ ≤ M) (ha₂ : a₂ ≤ M)
    (hd : |a₂ - a₁| ≤ d) :
    |a₂ ^ 2 - a₁ ^ 2| ≤ 2 * M * d := by
  rw [show a₂ ^ 2 - a₁ ^ 2 = (a₂ + a₁) * (a₂ - a₁) by ring, abs_mul,
    abs_of_nonneg (add_nonneg ha₂_nn ha₁_nn)]
  exact mul_le_mul (by linarith) hd (abs_nonneg _) (by linarith)

/-- Continuity of `τ ↦ charFlow a T τ t x` on `[0, T]`. -/
private lemma continuousOn_charFlow_time {a : ℝ → ℝ → ℝ} {T C_b t : ℝ}
    (ht : t ∈ Icc 0 T) (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|) (x : ℝ) :
    ContinuousOn (fun τ ↦ charFlow a T τ t x) (Icc 0 T) := by
  have h := ODE.continuousOn_nonautFlow ht ha_cont (norm_lip_of_abs_lip ha_lip) x
  simpa only [charFlow_apply] using h

/-- Spatial Lipschitz bound `|charFlow a T τ t y - charFlow a T τ t x| ≤ exp (C_b * T) * |y - x|`
for `τ, t ∈ [0, T]`. -/
private lemma abs_charFlow_space_sub_le {a : ℝ → ℝ → ℝ} {T C_b : ℝ}
    (hCb : 0 ≤ C_b) (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    {τ t : ℝ} (hτ : τ ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x y : ℝ) :
    |charFlow a T τ t y - charFlow a T τ t x| ≤ Real.exp (C_b * T) * |y - x| := by
  have hd := ODE.dist_nonautFlow_self_le ht hτ ha_cont (norm_lip_of_abs_lip ha_lip) y x
  rw [Real.dist_eq, Real.dist_eq] at hd
  have hτt : |τ - t| ≤ T := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2, ht.1, ht.2]
  rw [charFlow_apply, charFlow_apply, mul_comm (Real.exp (C_b * T))]
  exact hd.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτt hCb)) (abs_nonneg _))

/-- Continuity of `τ ↦ charJacobianAt a b T τ t x` on `[0, T]`. -/
private lemma continuousOn_charJacobianAt_time {a b : ℝ → ℝ → ℝ} {T C_b t : ℝ}
    (ht : t ∈ Icc 0 T)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ)) (x : ℝ) :
    ContinuousOn (fun τ ↦ charJacobianAt a b T τ t x) (Icc 0 T) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hF : ContinuousOn (fun τ ↦ b τ (charFlow a T τ t x)) (Icc 0 T) :=
    hb_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time ht ha_cont ha_lip x))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  let g : ℝ → ℝ := fun r ↦ b (projIcc 0 T hT r) (charFlow a T (projIcc 0 T hT r) t x)
  have hg : Continuous g :=
    hF.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
      fun r ↦ (projIcc 0 T hT r).2
  refine (continuous_exp.comp (intervalIntegral.continuous_primitive
    (fun u v ↦ hg.intervalIntegrable (μ := volume) u v) t)).continuousOn.congr fun τ hτ ↦ ?_
  simp only [charJacobianAt_apply]
  congr 1
  exact intervalIntegral.integral_congr fun r hr ↦ by
    simp only [g, projIcc_of_mem hT (uIcc_subset_Icc ht hτ hr)]

/-- Upper bound `∫ τ in t..s, b τ (charFlow a T τ t x) ≤ C_b * T` when `|b| ≤ C_b`. -/
private lemma integral_b_charFlow_le (a : ℝ → ℝ → ℝ) {b : ℝ → ℝ → ℝ} {T C_b : ℝ}
    (hCb : 0 ≤ C_b) (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    ∫ τ in t..s, b τ (charFlow a T τ t x) ≤ C_b * T := by
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s)
    (f := fun τ ↦ b τ (charFlow a T τ t x)) (C := C_b) fun τ hτ ↦ by
      rw [Real.norm_eq_abs]
      exact hb_bdd τ (uIcc_subset_Icc ht hs (uIoc_subset_uIcc hτ)) _
  rw [Real.norm_eq_abs] at hbd
  have hlen : |s - t| ≤ T := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  exact (le_abs_self _).trans (hbd.trans (mul_le_mul_of_nonneg_left hlen hCb))

/-- Upper bound `-∫ τ in (0 : ℝ)..t, b τ (charFlow a T τ t x) ≤ C_b * T` when `|b| ≤ C_b`. -/
private lemma neg_integral_b_charFlow_le (a : ℝ → ℝ → ℝ) {b : ℝ → ℝ → ℝ} {T C_b : ℝ}
    (hCb : 0 ≤ C_b) (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    -∫ τ in (0 : ℝ)..t, b τ (charFlow a T τ t x) ≤ C_b * T := by
  rw [← intervalIntegral.integral_symm]
  exact integral_b_charFlow_le a hCb hb_bdd ⟨le_rfl, ht.1.trans ht.2⟩ ht x

/-- Joint continuity of a parameter-dependent interval integral
`(s, t, x) ↦ ∫ τ in t..s, f τ t x` on `[0, T] × [0, T] × ℝ`. -/
private lemma continuousOn_intervalIntegral_spacetime {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ))) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ ∫ τ in p.2.1..p.1, f τ p.2.1 p.2.2)
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  have hT : 0 ≤ T := hp.1.1.trans hp.1.2
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 T ×ˢ (Icc 0 T ×ˢ closedBall p.2.2 1)
  have hK_sub : K ⊆ Icc 0 T ×ˢ (Icc 0 T ×ˢ univ) :=
    prod_mono Subset.rfl (prod_mono Subset.rfl (subset_univ _))
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall p.2.2 1))
  have hK_ne : K.Nonempty := ⟨p, hp.1, hp.2.1, mem_closedBall_self zero_le_one⟩
  have hf_K : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) K := hf.mono hK_sub
  obtain ⟨q₀, _, hq₀_max⟩ := hK_comp.exists_isMaxOn hK_ne (continuous_abs.comp_continuousOn hf_K)
  let M : ℝ := |f q₀.1 q₀.2.1 q₀.2.2| + 1
  have hM_pos : 0 < M := by positivity
  have hM_bd : ∀ q ∈ K, |f q.1 q.2.1 q.2.2| ≤ M := fun q hq ↦ by
    have hle : |f q.1 q.2.1 q.2.2| ≤ |f q₀.1 q₀.2.1 q₀.2.2| := hq₀_max hq
    dsimp [M]; linarith
  have huc : UniformContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) K :=
    hK_comp.uniformContinuousOn_of_continuous hf_K
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc
    (ε / (3 * (T + 1))) (by positivity)
  let δ : ℝ := min 1 (min δ₁ (ε / (3 * M)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁_pos (by positivity))
  refine ⟨δ, hδ_pos, fun q hq hdist ↦ ?_⟩
  have hs_d : |q.1 - p.1| < δ := by
    have h1 : dist q.1 p.1 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_left _ _
    simpa [Real.dist_eq] using h1.trans_lt hdist
  have ht_d : |q.2.1 - p.2.1| < δ := by
    have h1 : dist q.2.1 p.2.1 ≤ dist q p := by
      rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
    simpa [Real.dist_eq] using h1.trans_lt hdist
  have hx_d : |q.2.2 - p.2.2| < δ := by
    have h1 : dist q.2.2 p.2.2 ≤ dist q p := by
      rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
    simpa [Real.dist_eq] using h1.trans_lt hdist
  have hq_ball : q.2.2 ∈ closedBall p.2.2 1 := by
    rw [mem_closedBall, Real.dist_eq]
    exact (lt_of_lt_of_le hx_d (min_le_left _ _)).le
  have hcont_q : ContinuousOn (fun τ ↦ f τ q.2.1 q.2.2) (Icc 0 T) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hq.2.1, mem_univ _⟩
  have hcont_p : ContinuousOn (fun τ ↦ f τ p.2.1 p.2.2) (Icc 0 T) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hp.2.1, mem_univ _⟩
  have hsplit : (∫ τ in q.2.1..q.1, f τ q.2.1 q.2.2) -
      (∫ τ in p.2.1..p.1, f τ p.2.1 p.2.2) =
      (∫ τ in q.2.1..p.2.1, f τ q.2.1 q.2.2) +
      (∫ τ in p.1..q.1, f τ q.2.1 q.2.2) +
      (∫ τ in p.2.1..p.1, (f τ q.2.1 q.2.2 - f τ p.2.1 p.2.2)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_q.mono (uIcc_subset_Icc hq.2.1 hp.2.1)).intervalIntegrable (μ := volume))
      ((hcont_q.mono (uIcc_subset_Icc hp.2.1 hp.1)).intervalIntegrable (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_q.mono (uIcc_subset_Icc hq.2.1 hp.1)).intervalIntegrable (μ := volume))
      ((hcont_q.mono (uIcc_subset_Icc hp.1 hq.1)).intervalIntegrable (μ := volume))
    have h3 := intervalIntegral.integral_sub
      ((hcont_q.mono (uIcc_subset_Icc hp.2.1 hp.1)).intervalIntegrable (μ := volume))
      ((hcont_p.mono (uIcc_subset_Icc hp.2.1 hp.1)).intervalIntegrable (μ := volume))
    linarith
  have hI1 : |∫ τ in q.2.1..p.2.1, f τ q.2.1 q.2.2| ≤ M * |q.2.1 - p.2.1| := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := q.2.1) (b := p.2.1)
      (f := fun τ ↦ f τ q.2.1 q.2.2) (C := M) fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact hM_bd (τ, q.2.1, q.2.2)
          ⟨uIcc_subset_Icc hq.2.1 hp.2.1 (uIoc_subset_uIcc hτ), hq.2.1, hq_ball⟩
    simpa [Real.norm_eq_abs, abs_sub_comm] using hbd
  have hI2 : |∫ τ in p.1..q.1, f τ q.2.1 q.2.2| ≤ M * |q.1 - p.1| := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := p.1) (b := q.1)
      (f := fun τ ↦ f τ q.2.1 q.2.2) (C := M) fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact hM_bd (τ, q.2.1, q.2.2)
          ⟨uIcc_subset_Icc hp.1 hq.1 (uIoc_subset_uIcc hτ), hq.2.1, hq_ball⟩
    simpa [Real.norm_eq_abs] using hbd
  have hI3 : |∫ τ in p.2.1..p.1, (f τ q.2.1 q.2.2 - f τ p.2.1 p.2.2)| ≤
      (ε / (3 * (T + 1))) * T := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := p.2.1) (b := p.1)
      (f := fun τ ↦ f τ q.2.1 q.2.2 - f τ p.2.1 p.2.2) (C := ε / (3 * (T + 1)))
      fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Icc 0 T := uIcc_subset_Icc hp.2.1 hp.1 (uIoc_subset_uIcc hτ)
        have hpair : dist (τ, q.2.1, q.2.2) (τ, p.2.1, p.2.2) < δ₁ := by
          rw [Prod.dist_eq, Prod.dist_eq, dist_self]
          refine max_lt hδ₁_pos (max_lt ?_ ?_)
          · rw [Real.dist_eq]
            exact lt_of_lt_of_le ht_d ((min_le_right _ _).trans (min_le_left _ _))
          · rw [Real.dist_eq]
            exact lt_of_lt_of_le hx_d ((min_le_right _ _).trans (min_le_left _ _))
        have hlt := hδ₁ (τ, q.2.1, q.2.2) ⟨hτ_Icc, hq.2.1, hq_ball⟩
          (τ, p.2.1, p.2.2) ⟨hτ_Icc, hp.2.1, mem_closedBall_self zero_le_one⟩ hpair
        rw [Real.norm_eq_abs]; rw [Real.dist_eq] at hlt; exact hlt.le
    rw [Real.norm_eq_abs] at hbd
    have hlen : |p.1 - p.2.1| ≤ T := by
      rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1.1, hp.2.1.2]
    exact hbd.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
  have h1_lt : M * |q.2.1 - p.2.1| < ε / 3 := by
    have hlt := lt_of_lt_of_le ht_d ((min_le_right _ _).trans (min_le_right _ _))
    calc M * |q.2.1 - p.2.1| < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hlt hM_pos
      _ = ε / 3 := by field_simp [hM_pos.ne']
  have h2_lt : M * |q.1 - p.1| < ε / 3 := by
    have hlt := lt_of_lt_of_le hs_d ((min_le_right _ _).trans (min_le_right _ _))
    calc M * |q.1 - p.1| < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hlt hM_pos
      _ = ε / 3 := by field_simp [hM_pos.ne']
  have h3_lt : (ε / (3 * (T + 1))) * T < ε / 3 := by
    have hT1 : 0 < T + 1 := by linarith
    rw [show (ε / (3 * (T + 1))) * T = (ε * T) / (3 * (T + 1)) by ring]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  rw [Real.dist_eq, hsplit]
  have htri1 := abs_add_le
    ((∫ τ in q.2.1..p.2.1, f τ q.2.1 q.2.2) + (∫ τ in p.1..q.1, f τ q.2.1 q.2.2))
    (∫ τ in p.2.1..p.1, (f τ q.2.1 q.2.2 - f τ p.2.1 p.2.2))
  have htri2 := abs_add_le
    (∫ τ in q.2.1..p.2.1, f τ q.2.1 q.2.2) (∫ τ in p.1..q.1, f τ q.2.1 q.2.2)
  linarith

/-- Diagonal FTC derivative for a parameter-dependent integral `s ↦ ∫ τ in t..s, G τ s`
within `[0, T]` when `G` is jointly continuous on `[0, T] × [0, T]`. -/
private lemma hasDerivWithinAt_diag_integral {T : ℝ} {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (uncurry G) (Icc 0 T ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ∫ τ in t..s, G τ s) (G t t) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hG (t, t) ⟨ht, ht⟩ (ε / 2) (half_pos hε)
  have hsmall : ∀ᶠ s in 𝓝[Icc 0 T \ {t}] t, |s - t| < δ := by
    have htend : Tendsto (fun s : ℝ ↦ |s - t|) (𝓝[Icc 0 T \ {t}] t) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ |s - t|) :=
        continuous_abs.comp (continuous_id.sub continuous_const)
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto t)
    exact htend.eventually (gt_mem_nhds hδ_pos)
  filter_upwards [self_mem_nhdsWithin, hsmall] with s hs hlt
  have hs_Icc : s ∈ Icc 0 T := hs.1
  have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hs.2
  have hG_s_cont : ContinuousOn (fun τ ↦ G τ s) (Icc 0 T) :=
    hG.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hs_Icc⟩
  have hrew : slope (fun r ↦ ∫ τ in t..r, G τ r) t s - G t t =
      (s - t)⁻¹ * ∫ τ in t..s, (G τ s - G t t) := by
    rw [slope_def_field, intervalIntegral.integral_same, sub_zero,
      intervalIntegral.integral_sub
        ((hG_s_cont.mono (uIcc_subset_Icc ht hs_Icc)).intervalIntegrable (μ := volume))
        continuousOn_const.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hst_ne]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s)
    (f := fun τ ↦ G τ s - G t t) (C := ε / 2) fun τ hτ ↦ by
      have hτ_uIcc : τ ∈ uIcc t s := uIoc_subset_uIcc hτ
      have hτ_Icc : τ ∈ Icc 0 T := uIcc_subset_Icc ht hs_Icc hτ_uIcc
      have hτ_dist : |τ - t| ≤ |s - t| := by
        rcases le_total t s with hle | hle
        · rw [uIcc_of_le hle] at hτ_uIcc
          rw [abs_of_nonneg (sub_nonneg.mpr hτ_uIcc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hτ_uIcc.2]
        · rw [uIcc_of_ge hle] at hτ_uIcc
          rw [abs_of_nonpos (sub_nonpos.mpr hτ_uIcc.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hτ_uIcc.1]
      have hpair : dist (τ, s) (t, t) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (hτ_dist.trans_lt hlt) hlt
      have hclose := hδ (τ, s) ⟨hτ_Icc, hs_Icc⟩ hpair
      rw [Real.norm_eq_abs]; rw [Real.dist_eq] at hclose; exact hclose.le
  rw [Real.norm_eq_abs] at hbd
  rw [Real.dist_eq, hrew, abs_mul, abs_inv]
  calc |s - t|⁻¹ * |∫ τ in t..s, (G τ s - G t t)|
      ≤ |s - t|⁻¹ * (ε / 2 * |s - t|) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (abs_nonneg _))
    _ = ε / 2 := by field_simp [abs_ne_zero.mpr hst_ne]
    _ < ε := half_lt_self hε

/-! ### 2. Jacobian bounds, continuity, Lipschitz estimates, and spatial derivative -/

/-- Strict positivity of `charJacobianAt`. -/
theorem charJacobianAt_pos (a b : ℝ → ℝ → ℝ) (T s t x : ℝ) :
    0 < charJacobianAt a b T s t x := by
  rw [charJacobianAt_apply]; exact Real.exp_pos _

/-- Strict positivity of `charJacobian`. -/
theorem charJacobian_pos (a b : ℝ → ℝ → ℝ) (T t x : ℝ) :
    0 < charJacobian a b T t x := by
  rw [charJacobian_apply]; exact Real.exp_pos _

/-- Exponential upper bound $J_{a,b}(s; t, x) \le e^{C_b T}$ when $|b(\tau, y)| \le C_b$. -/
theorem charJacobianAt_le_exp {a b : ℝ → ℝ → ℝ} {T C_b : ℝ}
    (hCb : 0 ≤ C_b)
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    charJacobianAt a b T s t x ≤ Real.exp (C_b * T) := by
  rw [charJacobianAt_apply]
  exact Real.exp_le_exp.mpr (integral_b_charFlow_le a hCb hb_bdd hs ht x)

/-- Exponential upper bound $J_{a,b}(t, x) \le e^{C_b T}$ when $|b(\tau, y)| \le C_b$. -/
theorem charJacobian_le_exp {a b : ℝ → ℝ → ℝ} {T C_b : ℝ}
    (hCb : 0 ≤ C_b)
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    charJacobian a b T t x ≤ Real.exp (C_b * T) := by
  rw [← charJacobianAt_zero]
  exact charJacobianAt_le_exp hCb hb_bdd ⟨le_rfl, ht.1.trans ht.2⟩ ht x

/-- **Joint continuity of `charJacobianAt`** in `(s, t, x)` on `[0, T] × [0, T] × ℝ`. -/
theorem continuousOn_charJacobianAt {a b : ℝ → ℝ → ℝ} {T B_a C_b : ℝ}
    (hBa : 0 ≤ B_a) (hCb : 0 ≤ C_b)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |a τ y| ≤ B_a)
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ charJacobianAt a b T p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) := by
  have hflow := continuousOn_charFlow hBa hCb ha_cont ha_bdd ha_lip
  have hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ b p.1 (charFlow a T p.1 p.2.1 p.2.2))
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
    hb_cont.comp (continuousOn_fst.prodMk hflow) fun p hp ↦ ⟨hp.1, mem_univ _⟩
  exact (continuous_exp.comp_continuousOn
    (continuousOn_intervalIntegral_spacetime (f := fun τ t x ↦ b τ (charFlow a T τ t x)) hf)).congr
      fun p _ ↦ charJacobianAt_apply a b T p.1 p.2.1 p.2.2

/-- **Joint continuity of `charJacobian`** in `(t, x)` on `[0, T] × ℝ`. -/
theorem continuousOn_charJacobian {a b : ℝ → ℝ → ℝ} {T B_a C_b : ℝ}
    (hBa : 0 ≤ B_a) (hCb : 0 ≤ C_b)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |a τ y| ≤ B_a)
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ charJacobian a b T q.1 q.2) (Icc 0 T ×ˢ univ) := by
  have hJ := continuousOn_charJacobianAt hBa hCb ha_cont ha_bdd ha_lip hb_cont
  have hcomp : ContinuousOn (fun q : ℝ × ℝ ↦ charJacobianAt a b T 0 q.1 q.2) (Icc 0 T ×ˢ univ) :=
    hJ.comp (continuousOn_const.prodMk continuousOn_id)
      fun q hq ↦ ⟨⟨le_rfl, hq.1.1.trans hq.1.2⟩, hq.1, mem_univ _⟩
  exact hcomp.congr fun q _ ↦ (charJacobianAt_zero a b T q.1 q.2).symm

/-- **Spacetime Lipschitz bound for `charJacobianAt`**: for $s, t_1, t_2 \in [0, T]$ and
$x_1, x_2 \in \mathbb{R}$,
$$|J_{a,b}(s; t_2, x_2) - J_{a,b}(s; t_1, x_1)| \le
  e^{C_b T}\bigl(C_b |t_2 - t_1| + T L_b e^{C_b T}(|x_2 - x_1| + B_a |t_2 - t_1|)\bigr).$$ -/
theorem abs_charJacobianAt_sub_le {a b : ℝ → ℝ → ℝ} {T B_a C_b L_b : ℝ}
    (hBa : 0 ≤ B_a) (hCb : 0 ≤ C_b) (hLb : 0 ≤ L_b)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |a τ y| ≤ B_a)
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    (hb_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |b τ y - b τ z| ≤ L_b * |y - z|)
    {s t₁ t₂ : ℝ} (hs : s ∈ Icc 0 T) (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T)
    (x₁ x₂ : ℝ) :
    |charJacobianAt a b T s t₂ x₂ - charJacobianAt a b T s t₁ x₁| ≤
      Real.exp (C_b * T) *
        (C_b * |t₂ - t₁| + T * L_b * Real.exp (C_b * T) * (|x₂ - x₁| + B_a * |t₂ - t₁|)) := by
  have hexp := abs_exp_sub_exp_le
    (integral_b_charFlow_le a hCb hb_bdd hs ht₂ x₂) (integral_b_charFlow_le a hCb hb_bdd hs ht₁ x₁)
  have hc1 : ContinuousOn (fun τ ↦ b τ (charFlow a T τ t₁ x₁)) (Icc 0 T) :=
    hb_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time ht₁ ha_cont ha_lip x₁))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hc2 : ContinuousOn (fun τ ↦ b τ (charFlow a T τ t₂ x₂)) (Icc 0 T) :=
    hb_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time ht₂ ha_cont ha_lip x₂))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hsplit : (∫ τ in t₂..s, b τ (charFlow a T τ t₂ x₂)) -
      (∫ τ in t₁..s, b τ (charFlow a T τ t₁ x₁)) =
      (∫ τ in t₂..t₁, b τ (charFlow a T τ t₂ x₂)) +
      (∫ τ in t₁..s, (b τ (charFlow a T τ t₂ x₂) - b τ (charFlow a T τ t₁ x₁))) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hc2.mono (uIcc_subset_Icc ht₂ ht₁)).intervalIntegrable (μ := volume))
      ((hc2.mono (uIcc_subset_Icc ht₁ hs)).intervalIntegrable (μ := volume))
    have hsub := intervalIntegral.integral_sub
      ((hc2.mono (uIcc_subset_Icc ht₁ hs)).intervalIntegrable (μ := volume))
      ((hc1.mono (uIcc_subset_Icc ht₁ hs)).intervalIntegrable (μ := volume))
    linarith
  have hbd1 : |∫ τ in t₂..t₁, b τ (charFlow a T τ t₂ x₂)| ≤ C_b * |t₂ - t₁| := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₂) (b := t₁)
      (f := fun τ ↦ b τ (charFlow a T τ t₂ x₂)) (C := C_b) fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact hb_bdd τ (uIcc_subset_Icc ht₂ ht₁ (uIoc_subset_uIcc hτ)) _
    simpa [Real.norm_eq_abs, abs_sub_comm] using hbd
  have hbd2 : |∫ τ in t₁..s, (b τ (charFlow a T τ t₂ x₂) - b τ (charFlow a T τ t₁ x₁))| ≤
      T * L_b * Real.exp (C_b * T) * (|x₂ - x₁| + B_a * |t₂ - t₁|) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := s)
      (f := fun τ ↦ b τ (charFlow a T τ t₂ x₂) - b τ (charFlow a T τ t₁ x₁))
      (C := L_b * Real.exp (C_b * T) * (|x₂ - x₁| + B_a * |t₂ - t₁|)) fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Icc 0 T := uIcc_subset_Icc ht₁ hs (uIoc_subset_uIcc hτ)
        rw [Real.norm_eq_abs]
        calc |b τ (charFlow a T τ t₂ x₂) - b τ (charFlow a T τ t₁ x₁)|
            ≤ L_b * |charFlow a T τ t₂ x₂ - charFlow a T τ t₁ x₁| := hb_lip τ hτ_Icc _ _
          _ ≤ L_b * (Real.exp (C_b * T) * (|x₂ - x₁| + B_a * |t₂ - t₁|)) :=
              mul_le_mul_of_nonneg_left
                (abs_charFlow_sub_le hBa hCb ha_cont ha_bdd ha_lip hτ_Icc ht₁ ht₂ x₁ x₂) hLb
          _ = L_b * Real.exp (C_b * T) * (|x₂ - x₁| + B_a * |t₂ - t₁|) := by ring
    rw [Real.norm_eq_abs] at hbd
    have hlen : |s - t₁| ≤ T := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht₁.1, ht₁.2]
    exact hbd.trans ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (by ring))
  rw [charJacobianAt_apply, charJacobianAt_apply]
  refine hexp.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hbd1 hbd2)

/-- **Spacetime Lipschitz bound for `charJacobian`**: specialization of
`abs_charJacobianAt_sub_le` to $s = 0$. -/
theorem abs_charJacobian_sub_le {a b : ℝ → ℝ → ℝ} {T B_a C_b L_b : ℝ}
    (hBa : 0 ≤ B_a) (hCb : 0 ≤ C_b) (hLb : 0 ≤ L_b)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |a τ y| ≤ B_a)
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    (hb_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |b τ y - b τ z| ≤ L_b * |y - z|)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (x₁ x₂ : ℝ) :
    |charJacobian a b T t₂ x₂ - charJacobian a b T t₁ x₁| ≤
      Real.exp (C_b * T) *
        (C_b * |t₂ - t₁| + T * L_b * Real.exp (C_b * T) * (|x₂ - x₁| + B_a * |t₂ - t₁|)) := by
  rw [← charJacobianAt_zero, ← charJacobianAt_zero]
  exact abs_charJacobianAt_sub_le hBa hCb hLb ha_cont ha_bdd ha_lip hb_cont hb_bdd hb_lip
    ⟨le_rfl, ht₁.1.trans ht₁.2⟩ ht₁ ht₂ x₁ x₂

/-- **Time-weighted spatial Lipschitz bound for `charJacobian`**: when $b(\tau, \cdot)$ is
$L_b(\tau)$-Lipschitz with $L_b \ge 0$ continuous on $[0, T]$,
$$|J_{a,b}(t, x_2) - J_{a,b}(t, x_1)| \le
  e^{2 C_b T}\left(\int_0^t L_b(\tau)\,d\tau\right)|x_2 - x_1|.$$ -/
theorem abs_charJacobian_space_sub_le_weighted {a b : ℝ → ℝ → ℝ} {L_b : ℝ → ℝ} {T C_b : ℝ}
    (hCb : 0 ≤ C_b)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    (hLb_cont : ContinuousOn L_b (Icc 0 T))
    (hLb_nn : ∀ τ ∈ Icc 0 T, 0 ≤ L_b τ)
    (hb_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |b τ y - b τ z| ≤ L_b τ * |y - z|)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x₁ x₂ : ℝ) :
    |charJacobian a b T t x₂ - charJacobian a b T t x₁| ≤
      Real.exp (2 * C_b * T) * (∫ τ in (0 : ℝ)..t, L_b τ) * |x₂ - x₁| := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hexp := abs_exp_sub_exp_le
    (neg_integral_b_charFlow_le a hCb hb_bdd ht x₂) (neg_integral_b_charFlow_le a hCb hb_bdd ht x₁)
  have hc1 : ContinuousOn (fun τ ↦ b τ (charFlow a T τ t x₁)) (Icc 0 T) :=
    hb_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time ht ha_cont ha_lip x₁))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hc2 : ContinuousOn (fun τ ↦ b τ (charFlow a T τ t x₂)) (Icc 0 T) :=
    hb_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time ht ha_cont ha_lip x₂))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hsub_eq : (-∫ τ in (0 : ℝ)..t, b τ (charFlow a T τ t x₂)) -
      (-∫ τ in (0 : ℝ)..t, b τ (charFlow a T τ t x₁)) =
      -(∫ τ in (0 : ℝ)..t, (b τ (charFlow a T τ t x₂) - b τ (charFlow a T τ t x₁))) := by
    rw [intervalIntegral.integral_sub
      ((hc2.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume))
      ((hc1.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume))]
    ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := t)
    (g := fun τ ↦ (Real.exp (C_b * T) * |x₂ - x₁|) * L_b τ) ht.1
    (Filter.Eventually.of_forall fun τ hτ ↦ by
      have hτ_Icc : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
      rw [Real.norm_eq_abs]
      calc |b τ (charFlow a T τ t x₂) - b τ (charFlow a T τ t x₁)|
          ≤ L_b τ * |charFlow a T τ t x₂ - charFlow a T τ t x₁| := hb_lip τ hτ_Icc _ _
        _ ≤ L_b τ * (Real.exp (C_b * T) * |x₂ - x₁|) :=
            mul_le_mul_of_nonneg_left
              (abs_charFlow_space_sub_le hCb ha_cont ha_lip hτ_Icc ht x₁ x₂) (hLb_nn τ hτ_Icc)
        _ = (Real.exp (C_b * T) * |x₂ - x₁|) * L_b τ := by ring)
    (((continuousOn_const.mul hLb_cont).mono (uIcc_subset_Icc h0 ht)).intervalIntegrable
      (μ := volume))
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hnorm
  rw [charJacobian_apply, charJacobian_apply]
  refine hexp.trans ?_
  rw [hsub_eq, abs_neg]
  calc Real.exp (C_b * T) *
        |∫ τ in (0 : ℝ)..t, (b τ (charFlow a T τ t x₂) - b τ (charFlow a T τ t x₁))|
      ≤ Real.exp (C_b * T) * (Real.exp (C_b * T) * |x₂ - x₁| * ∫ τ in (0 : ℝ)..t, L_b τ) :=
        mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
    _ = Real.exp (2 * C_b * T) * (∫ τ in (0 : ℝ)..t, L_b τ) * |x₂ - x₁| := by
        rw [show Real.exp (C_b * T) * (Real.exp (C_b * T) * |x₂ - x₁| * ∫ τ in (0 : ℝ)..t, L_b τ) =
            (Real.exp (C_b * T) * Real.exp (C_b * T)) * (∫ τ in (0 : ℝ)..t, L_b τ) * |x₂ - x₁|
            by ring,
          ← Real.exp_add, show C_b * T + C_b * T = 2 * C_b * T by ring]

/-- Spatial Lipschitz helper for `charJacobianAt` with constant `L_b` (no `ha_bdd` required). -/
private lemma abs_charJacobianAt_space_sub_le {a b : ℝ → ℝ → ℝ} {T C_b L_b : ℝ}
    (hCb : 0 ≤ C_b) (hLb : 0 ≤ L_b)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    (hb_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |b τ y - b τ z| ≤ L_b * |y - z|)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x y : ℝ) :
    |charJacobianAt a b T s t y - charJacobianAt a b T s t x| ≤
      T * L_b * Real.exp (C_b * T) ^ 2 * |y - x| := by
  have hc : ∀ z, ContinuousOn (fun r ↦ b r (charFlow a T r t z)) (Icc 0 T) := fun z ↦
    hb_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time ht ha_cont ha_lip z))
      fun r hr ↦ ⟨hr, mem_univ _⟩
  rw [charJacobianAt_apply, charJacobianAt_apply]
  refine (abs_exp_sub_exp_le (integral_b_charFlow_le a hCb hb_bdd hs ht y)
    (integral_b_charFlow_le a hCb hb_bdd hs ht x)).trans ?_
  rw [← intervalIntegral.integral_sub
    (((hc y).mono (uIcc_subset_Icc ht hs)).intervalIntegrable (μ := volume))
    (((hc x).mono (uIcc_subset_Icc ht hs)).intervalIntegrable (μ := volume))]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s)
    (f := fun r ↦ b r (charFlow a T r t y) - b r (charFlow a T r t x))
    (C := L_b * Real.exp (C_b * T) * |y - x|) fun r hr ↦ by
      have hr_Icc : r ∈ Icc 0 T := uIcc_subset_Icc ht hs (uIoc_subset_uIcc hr)
      rw [Real.norm_eq_abs]
      calc |b r (charFlow a T r t y) - b r (charFlow a T r t x)|
          ≤ L_b * |charFlow a T r t y - charFlow a T r t x| := hb_lip r hr_Icc _ _
        _ ≤ L_b * (Real.exp (C_b * T) * |y - x|) :=
            mul_le_mul_of_nonneg_left
              (abs_charFlow_space_sub_le hCb ha_cont ha_lip hr_Icc ht x y) hLb
        _ = L_b * Real.exp (C_b * T) * |y - x| := by ring
  rw [Real.norm_eq_abs] at hbd
  have hlen : |s - t| ≤ T := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  exact (mul_le_mul_of_nonneg_left
    (hbd.trans (mul_le_mul_of_nonneg_left hlen (by positivity))) (Real.exp_pos _).le).trans_eq
    (by ring)

/-- **Exact spatial derivative of `charJacobianAt`**: if $\partial_x a = b$ and $\partial_x b = c$
with uniform bounds $|b| \le C_b$ and $|c| \le C_c$ on $[0, T] \times \mathbb{R}$, then
$$\partial_x J_{a,b}(s; t, x) =
  J_{a,b}(s; t, x) \int_t^s c\bigl(\tau, \xi_a(\tau; t, x)\bigr)\,J_{a,b}(\tau; t, x)\,d\tau.$$ -/
theorem hasDerivAt_charJacobianAt_space {a b c : ℝ → ℝ → ℝ} {T C_b C_c : ℝ}
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (a τ) (b τ y) y)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    (hb_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (b τ) (c τ y) y)
    (hc_cont : ContinuousOn (uncurry c) (Icc 0 T ×ˢ univ))
    (hc_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |c τ y| ≤ C_c)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ charJacobianAt a b T s t y)
      (charJacobianAt a b T s t x *
        ∫ τ in t..s, c τ (charFlow a T τ t x) * charJacobianAt a b T τ t x) x := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hCb : 0 ≤ C_b := (abs_nonneg _).trans (hb_bdd 0 h0 0)
  have hCc : 0 ≤ C_c := (abs_nonneg _).trans (hc_bdd 0 h0 0)
  have ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z| := fun τ hτ ↦
    abs_lip_of_hasDerivAt_bdd (ha_deriv τ hτ) (hb_bdd τ hτ)
  have hb_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |b τ y - b τ z| ≤ C_c * |y - z| := fun τ hτ ↦
    abs_lip_of_hasDerivAt_bdd (hb_deriv τ hτ) (hc_bdd τ hτ)
  let F : ℝ → ℝ → ℝ := fun y τ ↦ b τ (charFlow a T τ t y)
  let F' : ℝ → ℝ → ℝ := fun y τ ↦ c τ (charFlow a T τ t y) * charJacobianAt a b T τ t y
  have hF_cont : ∀ y, ContinuousOn (F y) (Icc 0 T) := fun y ↦
    hb_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time ht ha_cont ha_lip y))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hF'_cont : ContinuousOn (F' x) (Icc 0 T) :=
    (hc_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time ht ha_cont ha_lip x))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mul
      (continuousOn_charJacobianAt_time ht ha_cont ha_lip hb_cont x)
  have hint_deriv : HasDerivAt (fun y ↦ ∫ τ in t..s, F y τ) (∫ τ in t..s, F' x τ) x :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ ↦ C_c * Real.exp (C_b * T))
      (s := univ) (a := t) (b := s) (x₀ := x) (μ := volume)
      univ_mem
      (Filter.Eventually.of_forall fun y ↦
        ((hF_cont y).mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht hs))).aestronglyMeasurable
          measurableSet_uIoc)
      (((hF_cont x).mono (uIcc_subset_Icc ht hs)).intervalIntegrable (μ := volume))
      ((hF'_cont.mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht hs))).aestronglyMeasurable
        measurableSet_uIoc)
      (Filter.Eventually.of_forall fun τ hτ y _ ↦ by
        have hτ_Icc : τ ∈ Icc 0 T := uIcc_subset_Icc ht hs (uIoc_subset_uIcc hτ)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (charJacobianAt_pos a b T τ t y)]
        exact mul_le_mul (hc_bdd τ hτ_Icc _) (charJacobianAt_le_exp hCb hb_bdd hτ_Icc ht y)
          (charJacobianAt_pos a b T τ t y).le hCc)
      continuousOn_const.intervalIntegrable
      (Filter.Eventually.of_forall fun τ hτ y _ ↦ by
        have hτ_Icc : τ ∈ Icc 0 T := uIcc_subset_Icc ht hs (uIoc_subset_uIcc hτ)
        exact (hb_deriv τ hτ_Icc (charFlow a T τ t y)).comp y
          (hasDerivAt_charFlow_space hT hCb hCc ha_cont ha_deriv hb_cont hb_bdd hb_lip hτ_Icc ht
            y))).2
  simpa only [charJacobianAt_apply, F, F'] using hint_deriv.exp

/-- **Exact spatial derivative of `charJacobian`**: specialization of
`hasDerivAt_charJacobianAt_space` to $s = 0$. -/
theorem hasDerivAt_charJacobian_space {a b c : ℝ → ℝ → ℝ} {T C_b C_c : ℝ}
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (a τ) (b τ y) y)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    (hb_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (b τ) (c τ y) y)
    (hc_cont : ContinuousOn (uncurry c) (Icc 0 T ×ˢ univ))
    (hc_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |c τ y| ≤ C_c)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ charJacobian a b T t y)
      (-charJacobian a b T t x *
        ∫ τ in (0 : ℝ)..t, c τ (charFlow a T τ t x) * charJacobianAt a b T τ t x) x := by
  have h := hasDerivAt_charJacobianAt_space ha_cont ha_deriv hb_cont hb_bdd hb_deriv hc_cont
    hc_bdd ⟨le_rfl, ht.1.trans ht.2⟩ ht x
  have hfun : (fun y ↦ charJacobianAt a b T 0 t y) = fun y ↦ charJacobian a b T t y := by
    ext y; exact charJacobianAt_zero a b T t y
  rw [hfun, charJacobianAt_zero, intervalIntegral.integral_symm] at h
  simpa only [mul_neg, neg_mul] using h

/-! ### 3. Linear transport characteristic representation and semigroup identities -/

/-- Characteristic representation
$u(t, x) = u_0(\xi_a(0; t, x))\,J_{a,b}(t, x)$
of the linear continuity / transport equation
$\partial_t u + \partial_x(a u) = 0$, $u(0, x) = u_0(x)$ on $[0, T] \times \mathbb{R}$. -/
def linearTransportSol (u₀ : ℝ → ℝ) (a b : ℝ → ℝ → ℝ) (T : ℝ) (q : ℝ × ℝ) : ℝ :=
  u₀ (charFlow a T 0 q.1 q.2) * charJacobian a b T q.1 q.2

/-- Unfolding equality for `linearTransportSol`. -/
theorem linearTransportSol_def (u₀ : ℝ → ℝ) (a b : ℝ → ℝ → ℝ) (T : ℝ) (q : ℝ × ℝ) :
    linearTransportSol u₀ a b T q =
      u₀ (charFlow a T 0 q.1 q.2) * charJacobian a b T q.1 q.2 := by rfl

/-- Evaluation formula for `linearTransportSol`. -/
@[simp, grind =]
theorem linearTransportSol_apply (u₀ : ℝ → ℝ) (a b : ℝ → ℝ → ℝ) (T : ℝ) (q : ℝ × ℝ) :
    linearTransportSol u₀ a b T q =
      u₀ (charFlow a T 0 q.1 q.2) * charJacobian a b T q.1 q.2 := by rfl

/-- Initial condition $u(0, x) = u_0(x)$ for $T \ge 0$. -/
theorem linearTransportSol_zero (u₀ : ℝ → ℝ) (a b : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    linearTransportSol u₀ a b T (0, x) = u₀ x := by
  rw [linearTransportSol_apply, charFlow_self a ⟨le_rfl, hT⟩ x, charJacobian_zero, mul_one]

/-- Evaluation of `linearTransportSol` along a characteristic curve
$\tau \mapsto \xi_a(\tau; t, x)$. -/
theorem linearTransportSol_comp_charFlow {u₀ : ℝ → ℝ} {a b : ℝ → ℝ → ℝ} {T C_b : ℝ}
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    {t τ : ℝ} (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    linearTransportSol u₀ a b T (τ, charFlow a T τ t x) =
      u₀ (charFlow a T 0 t x) * Real.exp (-∫ s in (0 : ℝ)..τ, b s (charFlow a T s t x)) := by
  have hlip := norm_lip_of_abs_lip ha_lip
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [linearTransportSol_apply, charJacobian_apply]
  have hflow0 : charFlow a T 0 τ (charFlow a T τ t x) = charFlow a T 0 t x := by
    simp only [charFlow_apply]; exact ODE.nonautFlow_comp ht hτ h0 ha_cont hlip x
  have hint : ∫ s in (0 : ℝ)..τ, b s (charFlow a T s τ (charFlow a T τ t x)) =
      ∫ s in (0 : ℝ)..τ, b s (charFlow a T s t x) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 T := uIcc_subset_Icc h0 hτ hs
      have hcomp : charFlow a T s τ (charFlow a T τ t x) = charFlow a T s t x := by
        simp only [charFlow_apply]; exact ODE.nonautFlow_comp ht hτ hs_Icc ha_cont hlip x
      rw [hcomp]
  rw [hflow0, hint]

/-- **Semigroup identity for `linearTransportSol`**: for all $t, s \in [0, T]$ and
$x \in \mathbb{R}$,
$$u(s, x) = u\bigl(t, \xi_a(t; s, x)\bigr)\,
  \exp\!\left(-\int_t^s b\bigl(\tau, \xi_a(\tau; s, x)\bigr)\,d\tau\right).$$ -/
theorem linearTransportSol_semigroup {u₀ : ℝ → ℝ} {a b : ℝ → ℝ → ℝ} {T C_b : ℝ}
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (x : ℝ) :
    linearTransportSol u₀ a b T (s, x) =
      linearTransportSol u₀ a b T (t, charFlow a T t s x) *
        Real.exp (-∫ τ in t..s, b τ (charFlow a T τ s x)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
  rw [linearTransportSol_comp_charFlow ha_cont ha_lip hs ht x, mul_assoc, ← Real.exp_add]
  have hc : ContinuousOn (fun τ ↦ b τ (charFlow a T τ s x)) (Icc 0 T) :=
    hb_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time hs ha_cont ha_lip x))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume))
    ((hc.mono (uIcc_subset_Icc ht hs)).intervalIntegrable (μ := volume))
  rw [linearTransportSol_apply, charJacobian_apply]
  congr 2
  linarith

/-! ### 4. Continuity, $L^\infty$, Lipschitz, and perturbation estimates for `linearTransportSol` -/

/-- **Joint continuity of `linearTransportSol`** on $[0, T] \times \mathbb{R}$. -/
theorem continuousOn_linearTransportSol {u₀ : ℝ → ℝ} {a b : ℝ → ℝ → ℝ} {T B_a C_b : ℝ}
    (hBa : 0 ≤ B_a) (hCb : 0 ≤ C_b)
    (hu₀_cont : Continuous u₀)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |a τ y| ≤ B_a)
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (linearTransportSol u₀ a b T) (Icc 0 T ×ˢ univ) := by
  have hflow0 : ContinuousOn (fun q : ℝ × ℝ ↦ charFlow a T 0 q.1 q.2) (Icc 0 T ×ˢ univ) :=
    (continuousOn_charFlow hBa hCb ha_cont ha_bdd ha_lip).comp
      (continuousOn_const.prodMk continuousOn_id)
      fun q hq ↦ ⟨⟨le_rfl, hq.1.1.trans hq.1.2⟩, hq.1, mem_univ _⟩
  exact ((hu₀_cont.comp_continuousOn hflow0).mul
    (continuousOn_charJacobian hBa hCb ha_cont ha_bdd ha_lip hb_cont)).congr
      fun q _ ↦ (linearTransportSol_apply u₀ a b T q).symm

/-- Uniform $L^\infty$ bound $|u(t, x)| \le M_0 e^{C_b T}$ for `linearTransportSol`. -/
theorem abs_linearTransportSol_le {u₀ : ℝ → ℝ} {a b : ℝ → ℝ → ℝ} {T M₀ C_b : ℝ}
    (hu₀_bdd : ∀ y, |u₀ y| ≤ M₀)
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    |linearTransportSol u₀ a b T (t, x)| ≤ M₀ * Real.exp (C_b * T) := by
  have hCb : 0 ≤ C_b := (abs_nonneg _).trans (hb_bdd 0 ⟨le_rfl, ht.1.trans ht.2⟩ 0)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hu₀_bdd 0)
  rw [linearTransportSol_apply, abs_mul, abs_of_pos (charJacobian_pos a b T t x)]
  exact mul_le_mul (hu₀_bdd _) (charJacobian_le_exp hCb hb_bdd ht x)
    (charJacobian_pos a b T t x).le hM₀

/-- **Time-weighted spatial Lipschitz bound for `linearTransportSol`**:
$$|u(t, x_2) - u(t, x_1)| \le
  \left(M_1 e^{2 C_b T} + M_0 e^{2 C_b T} \int_0^t L_b(\tau)\,d\tau\right)|x_2 - x_1|.$$ -/
theorem abs_linearTransportSol_space_lip_weighted {u₀ : ℝ → ℝ} {a b : ℝ → ℝ → ℝ} {L_b : ℝ → ℝ}
    {T M₀ M₁ C_b : ℝ}
    (hu₀_bdd : ∀ y, |u₀ y| ≤ M₀)
    (hu₀_lip : ∀ y z, |u₀ y - u₀ z| ≤ M₁ * |y - z|)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z|)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    (hLb_cont : ContinuousOn L_b (Icc 0 T))
    (hLb_nn : ∀ τ ∈ Icc 0 T, 0 ≤ L_b τ)
    (hb_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |b τ y - b τ z| ≤ L_b τ * |y - z|)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x₁ x₂ : ℝ) :
    |linearTransportSol u₀ a b T (t, x₂) - linearTransportSol u₀ a b T (t, x₁)| ≤
      (M₁ * Real.exp (2 * C_b * T) +
        M₀ * Real.exp (2 * C_b * T) * ∫ τ in (0 : ℝ)..t, L_b τ) * |x₂ - x₁| := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hCb : 0 ≤ C_b := (abs_nonneg _).trans (hb_bdd 0 h0 0)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hu₀_bdd 0)
  have hM₁ : 0 ≤ M₁ := by simpa using (abs_nonneg (u₀ 1 - u₀ 0)).trans (hu₀_lip 1 0)
  rw [linearTransportSol_apply, linearTransportSol_apply]
  have hprod := abs_mul_sub_mul_le (B := Real.exp (C_b * T)) hM₀ (hu₀_bdd _)
    (by rw [abs_of_pos (charJacobian_pos a b T t x₂)]; exact charJacobian_le_exp hCb hb_bdd ht x₂)
    ((hu₀_lip _ _).trans (mul_le_mul_of_nonneg_left
      (abs_charFlow_space_sub_le hCb ha_cont ha_lip h0 ht x₁ x₂) hM₁))
    (abs_charJacobian_space_sub_le_weighted hCb ha_cont ha_lip hb_cont hb_bdd
      hLb_cont hLb_nn hb_lip ht x₁ x₂)
  refine hprod.trans_eq ?_
  rw [show M₁ * (Real.exp (C_b * T) * |x₂ - x₁|) * Real.exp (C_b * T) =
      M₁ * (Real.exp (C_b * T) * Real.exp (C_b * T)) * |x₂ - x₁| by ring,
    ← Real.exp_add, show C_b * T + C_b * T = 2 * C_b * T by ring]
  ring

/-- **Two-field perturbation bound for `linearTransportSol`**: if
$|a_1(\tau, y) - a_2(\tau, y)| \le d_a(\tau)$ and $|b_1(\tau, y) - b_2(\tau, y)| \le d_b(\tau)$
with $d_a, d_b \ge 0$ continuous on $[0, T]$, then for all $t \in [0, T]$ and $x \in \mathbb{R}$,
\begin{align*}
|u_1(t, x) - u_2(t, x)| &\le M_1 e^{2 C_b T}\int_0^t d_a(\tau)\,d\tau \\
&\quad + M_0 e^{C_b T}\left(T L_b e^{C_b T}\int_0^t d_a(\tau)\,d\tau
  + \int_0^t d_b(\tau)\,d\tau\right).
\end{align*} -/
theorem abs_linearTransportSol_field_sub_le {u₀ : ℝ → ℝ} {a₁ a₂ b₁ b₂ : ℝ → ℝ → ℝ}
    {d_a d_b : ℝ → ℝ} {T M₀ M₁ C_b C₂ L_b : ℝ}
    (hu₀_bdd : ∀ y, |u₀ y| ≤ M₀)
    (hu₀_lip : ∀ y z, |u₀ y - u₀ z| ≤ M₁ * |y - z|)
    (ha₁_cont : ContinuousOn (uncurry a₁) (Icc 0 T ×ˢ univ))
    (ha₁_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a₁ τ y - a₁ τ z| ≤ C_b * |y - z|)
    (ha₂_cont : ContinuousOn (uncurry a₂) (Icc 0 T ×ˢ univ))
    (ha₂_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a₂ τ y - a₂ τ z| ≤ C₂ * |y - z|)
    (hb₁_cont : ContinuousOn (uncurry b₁) (Icc 0 T ×ˢ univ))
    (hb₁_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b₁ τ y| ≤ C_b)
    (hb₁_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |b₁ τ y - b₁ τ z| ≤ L_b * |y - z|)
    (hb₂_cont : ContinuousOn (uncurry b₂) (Icc 0 T ×ˢ univ))
    (hb₂_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b₂ τ y| ≤ C_b)
    (hda_cont : ContinuousOn d_a (Icc 0 T))
    (hda_nn : ∀ τ ∈ Icc 0 T, 0 ≤ d_a τ)
    (hdiff_a : ∀ τ ∈ Icc 0 T, ∀ y, |a₁ τ y - a₂ τ y| ≤ d_a τ)
    (hdb_cont : ContinuousOn d_b (Icc 0 T))
    (hdiff_b : ∀ τ ∈ Icc 0 T, ∀ y, |b₁ τ y - b₂ τ y| ≤ d_b τ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    |linearTransportSol u₀ a₁ b₁ T (t, x) - linearTransportSol u₀ a₂ b₂ T (t, x)| ≤
      M₁ * Real.exp (2 * C_b * T) * (∫ τ in (0 : ℝ)..t, d_a τ) +
        M₀ * Real.exp (C_b * T) *
          (T * L_b * Real.exp (C_b * T) * (∫ τ in (0 : ℝ)..t, d_a τ) +
            ∫ τ in (0 : ℝ)..t, d_b τ) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hCb : 0 ≤ C_b := (abs_nonneg _).trans (hb₁_bdd 0 h0 0)
  have hLb : 0 ≤ L_b := by simpa using (abs_nonneg (b₁ 0 1 - b₁ 0 0)).trans (hb₁_lip 0 h0 1 0)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hu₀_bdd 0)
  have hM₁ : 0 ≤ M₁ := by simpa using (abs_nonneg (u₀ 1 - u₀ 0)).trans (hu₀_lip 1 0)
  have hda_int_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, d_a τ :=
    intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ hda_nn τ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hflow_bd : ∀ τ ∈ Icc 0 t,
      |charFlow a₁ T τ t x - charFlow a₂ T τ t x| ≤
        Real.exp (C_b * T) * ∫ r in (0 : ℝ)..t, d_a r := fun τ hτ ↦ by
    have hτ_Icc : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hf := abs_charFlow_field_sub_le hCb ha₁_cont ha₁_lip ha₂_cont ha₂_lip
      hda_cont hda_nn hdiff_a ht hτ x
    have hmono : ∫ r in τ..t, d_a r ≤ ∫ r in (0 : ℝ)..t, d_a r := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hda_cont.mono (uIcc_subset_Icc h0 hτ_Icc)).intervalIntegrable (μ := volume))
        ((hda_cont.mono (uIcc_subset_Icc hτ_Icc ht)).intervalIntegrable (μ := volume))
      have hnn : 0 ≤ ∫ r in (0 : ℝ)..τ, d_a r :=
        intervalIntegral.integral_nonneg hτ.1 fun r hr ↦ hda_nn r ⟨hr.1, hr.2.trans hτ_Icc.2⟩
      linarith
    have hexp_le : Real.exp (C_b * (t - τ)) ≤ Real.exp (C_b * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hτ.1, ht.2]) hCb)
    have hint_τ_nn : 0 ≤ ∫ r in τ..t, d_a r :=
      intervalIntegral.integral_nonneg hτ.2 fun r hr ↦
        hda_nn r ⟨hτ.1.trans hr.1, hr.2.trans ht.2⟩
    exact hf.trans (mul_le_mul hexp_le hmono hint_τ_nn (Real.exp_pos _).le)
  have hc1 : ContinuousOn (fun τ ↦ b₁ τ (charFlow a₁ T τ t x)) (Icc 0 T) :=
    hb₁_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time ht ha₁_cont ha₁_lip x))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hc2 : ContinuousOn (fun τ ↦ b₂ τ (charFlow a₂ T τ t x)) (Icc 0 T) :=
    hb₂_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time ht ha₂_cont ha₂_lip x))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hJ_diff : |charJacobian a₁ b₁ T t x - charJacobian a₂ b₂ T t x| ≤
      Real.exp (C_b * T) *
        (T * L_b * Real.exp (C_b * T) * (∫ τ in (0 : ℝ)..t, d_a τ) +
          ∫ τ in (0 : ℝ)..t, d_b τ) := by
    rw [charJacobian_apply, charJacobian_apply]
    refine (abs_exp_sub_exp_le (neg_integral_b_charFlow_le a₁ hCb hb₁_bdd ht x)
      (neg_integral_b_charFlow_le a₂ hCb hb₂_bdd ht x)).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have hsub_eq : (-∫ τ in (0 : ℝ)..t, b₁ τ (charFlow a₁ T τ t x)) -
        (-∫ τ in (0 : ℝ)..t, b₂ τ (charFlow a₂ T τ t x)) =
        -(∫ τ in (0 : ℝ)..t, (b₁ τ (charFlow a₁ T τ t x) - b₂ τ (charFlow a₂ T τ t x))) := by
      rw [intervalIntegral.integral_sub
        ((hc1.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume))
        ((hc2.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume))]
      ring
    rw [hsub_eq, abs_neg]
    let K_a : ℝ := L_b * Real.exp (C_b * T) * ∫ r in (0 : ℝ)..t, d_a r
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le
      (g := fun τ ↦ K_a + d_b τ) (a := 0) (b := t) ht.1
      (Filter.Eventually.of_forall fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        rw [Real.norm_eq_abs]
        calc |b₁ τ (charFlow a₁ T τ t x) - b₂ τ (charFlow a₂ T τ t x)|
            = |(b₁ τ (charFlow a₁ T τ t x) - b₁ τ (charFlow a₂ T τ t x)) +
                (b₁ τ (charFlow a₂ T τ t x) - b₂ τ (charFlow a₂ T τ t x))| := by ring_nf
          _ ≤ |b₁ τ (charFlow a₁ T τ t x) - b₁ τ (charFlow a₂ T τ t x)| +
                |b₁ τ (charFlow a₂ T τ t x) - b₂ τ (charFlow a₂ T τ t x)| := abs_add_le _ _
          _ ≤ L_b * |charFlow a₁ T τ t x - charFlow a₂ T τ t x| + d_b τ :=
              add_le_add (hb₁_lip τ hτ_Icc _ _) (hdiff_b τ hτ_Icc _)
          _ ≤ L_b * (Real.exp (C_b * T) * ∫ r in (0 : ℝ)..t, d_a r) + d_b τ :=
              add_le_add (mul_le_mul_of_nonneg_left (hflow_bd τ ⟨hτ.1.le, hτ.2⟩) hLb) le_rfl
          _ = K_a + d_b τ := by dsimp [K_a]; ring)
      (((continuousOn_const.add hdb_cont : ContinuousOn (fun τ ↦ K_a + d_b τ) (Icc 0 T)).mono
        (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume))
    rw [Real.norm_eq_abs, intervalIntegral.integral_add continuousOn_const.intervalIntegrable
      ((hdb_cont.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnorm
    have hK_nn : 0 ≤ K_a := by dsimp [K_a]; positivity
    have htK : t * K_a ≤ T * K_a := mul_le_mul_of_nonneg_right ht.2 hK_nn
    calc _ ≤ t * K_a + ∫ τ in (0 : ℝ)..t, d_b τ := hnorm
      _ ≤ T * K_a + ∫ τ in (0 : ℝ)..t, d_b τ := by linarith
      _ = T * L_b * Real.exp (C_b * T) * (∫ τ in (0 : ℝ)..t, d_a τ) +
            ∫ τ in (0 : ℝ)..t, d_b τ := by dsimp [K_a]; ring
  rw [linearTransportSol_apply, linearTransportSol_apply]
  have hprod := abs_mul_sub_mul_le (B := Real.exp (C_b * T)) hM₀ (hu₀_bdd _)
    (by rw [abs_of_pos (charJacobian_pos a₁ b₁ T t x)]; exact charJacobian_le_exp hCb hb₁_bdd ht x)
    ((hu₀_lip _ _).trans (mul_le_mul_of_nonneg_left (hflow_bd 0 ⟨le_rfl, ht.1⟩) hM₁)) hJ_diff
  refine hprod.trans_eq ?_
  rw [show M₁ * (Real.exp (C_b * T) * ∫ r in (0 : ℝ)..t, d_a r) * Real.exp (C_b * T) =
      M₁ * (Real.exp (C_b * T) * Real.exp (C_b * T)) * (∫ r in (0 : ℝ)..t, d_a r) by ring,
    ← Real.exp_add, show C_b * T + C_b * T = 2 * C_b * T by ring]
  ring

/-! ### 5. Spatial derivative, regularity, and Lipschitz bounds of `∂_x linearTransportSol` -/

/-- **Exact spatial derivative of `linearTransportSol`**:
$$\partial_x u(t, x) = u_0'\bigl(\xi_a(0; t, x)\bigr)\,J_{a,b}(t, x)^2
  - u(t, x) \int_0^t c\bigl(\tau, \xi_a(\tau; t, x)\bigr)\,J_{a,b}(\tau; t, x)\,d\tau.$$ -/
theorem hasDerivAt_linearTransportSol_space {u₀ : ℝ → ℝ} {a b c : ℝ → ℝ → ℝ} {T C_b C_c : ℝ}
    (hu₀ : MemW2InftyReal u₀)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (a τ) (b τ y) y)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    (hb_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (b τ) (c τ y) y)
    (hc_cont : ContinuousOn (uncurry c) (Icc 0 T ×ˢ univ))
    (hc_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |c τ y| ≤ C_c)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ linearTransportSol u₀ a b T (t, y))
      (deriv u₀ (charFlow a T 0 t x) * (charJacobian a b T t x) ^ 2 -
        linearTransportSol u₀ a b T (t, x) *
          ∫ τ in (0 : ℝ)..t, c τ (charFlow a T τ t x) * charJacobianAt a b T τ t x) x := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hCb : 0 ≤ C_b := (abs_nonneg _).trans (hb_bdd 0 h0 0)
  have hCc : 0 ≤ C_c := (abs_nonneg _).trans (hc_bdd 0 h0 0)
  have hb_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |b τ y - b τ z| ≤ C_c * |y - z| := fun τ hτ ↦
    abs_lip_of_hasDerivAt_bdd (hb_deriv τ hτ) (hc_bdd τ hτ)
  have hflow_d : HasDerivAt (fun y ↦ charFlow a T 0 t y) (charJacobian a b T t x) x := by
    simpa only [charJacobianAt_zero] using
      hasDerivAt_charFlow_space hT hCb hCc ha_cont ha_deriv hb_cont hb_bdd hb_lip h0 ht x
  have hu₀_d : HasDerivAt (fun y ↦ u₀ (charFlow a T 0 t y))
      (deriv u₀ (charFlow a T 0 t x) * charJacobian a b T t x) x :=
    (hu₀.differentiable.differentiableAt.hasDerivAt).comp x hflow_d
  have hJ_d := hasDerivAt_charJacobian_space ha_cont ha_deriv hb_cont hb_bdd hb_deriv hc_cont
    hc_bdd ht x
  have hfun : (fun y ↦ linearTransportSol u₀ a b T (t, y)) =
      (fun y ↦ u₀ (charFlow a T 0 t y)) * (fun y ↦ charJacobian a b T t y) := by
    ext y; rfl
  rw [hfun]
  exact (hu₀_d.mul hJ_d).congr_deriv (by simp only [linearTransportSol_apply]; ring)

/-- **Joint continuity of `∂_x (linearTransportSol u₀ a b T)`** on $[0, T] \times \mathbb{R}$. -/
theorem continuousOn_deriv_linearTransportSol_space {u₀ : ℝ → ℝ} {a b c : ℝ → ℝ → ℝ}
    {T B_a C_b C_c : ℝ}
    (hu₀ : MemW2InftyReal u₀)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |a τ y| ≤ B_a)
    (ha_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (a τ) (b τ y) y)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    (hb_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (b τ) (c τ y) y)
    (hc_cont : ContinuousOn (uncurry c) (Icc 0 T ×ˢ univ))
    (hc_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |c τ y| ≤ C_c) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ linearTransportSol u₀ a b T (q.1, y)) q.2)
      (Icc 0 T ×ˢ univ) := by
  by_cases hT : 0 ≤ T
  · have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hBa : 0 ≤ B_a := (abs_nonneg _).trans (ha_bdd 0 h0 0)
    have hCb : 0 ≤ C_b := (abs_nonneg _).trans (hb_bdd 0 h0 0)
    have ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z| := fun τ hτ ↦
      abs_lip_of_hasDerivAt_bdd (ha_deriv τ hτ) (hb_bdd τ hτ)
    have hflow := continuousOn_charFlow hBa hCb ha_cont ha_bdd ha_lip
    have hJAt := continuousOn_charJacobianAt hBa hCb ha_cont ha_bdd ha_lip hb_cont
    have hJ := continuousOn_charJacobian hBa hCb ha_cont ha_bdd ha_lip hb_cont
    have hflow0 : ContinuousOn (fun q : ℝ × ℝ ↦ charFlow a T 0 q.1 q.2) (Icc 0 T ×ˢ univ) :=
      hflow.comp (continuousOn_const.prodMk continuousOn_id) fun q hq ↦ ⟨h0, hq.1, mem_univ _⟩
    have hu₀'_cont : Continuous (deriv u₀) := by
      obtain ⟨_, _, M₂, _, _, hM₂, _, _, hlip⟩ := hu₀.hasBounds
      exact (LipschitzWith.of_dist_le_mul (K := ⟨M₂, hM₂⟩) fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq]
        change |deriv u₀ x - deriv u₀ y| ≤ M₂ * |x - y|
        simpa [abs_sub_comm] using hlip x y).continuous
    have hu_cont := continuousOn_linearTransportSol hBa hCb hu₀.continuous ha_cont ha_bdd ha_lip
      hb_cont
    have hf_int : ContinuousOn
        (fun p : ℝ × ℝ × ℝ ↦ c p.1 (charFlow a T p.1 p.2.1 p.2.2) *
          charJacobianAt a b T p.1 p.2.1 p.2.2)
        (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      (hc_cont.comp (continuousOn_fst.prodMk hflow) fun p hp ↦ ⟨hp.1, mem_univ _⟩).mul hJAt
    have hK_cont : ContinuousOn
        (fun q : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..q.1,
          c τ (charFlow a T τ q.1 q.2) * charJacobianAt a b T τ q.1 q.2)
        (Icc 0 T ×ˢ univ) := by
      have hneg : ContinuousOn
          (fun q : ℝ × ℝ ↦ ∫ τ in q.1..(0 : ℝ),
            c τ (charFlow a T τ q.1 q.2) * charJacobianAt a b T τ q.1 q.2)
          (Icc 0 T ×ˢ univ) :=
        (continuousOn_intervalIntegral_spacetime
          (f := fun τ t x ↦ c τ (charFlow a T τ t x) * charJacobianAt a b T τ t x) hf_int).comp
          (continuousOn_const.prodMk continuousOn_id) fun q hq ↦ ⟨h0, hq.1, mem_univ _⟩
      exact hneg.neg.congr fun q _ ↦ by
        dsimp only [Pi.neg_apply]; rw [intervalIntegral.integral_symm]
    have hform : ContinuousOn
        (fun q : ℝ × ℝ ↦
          deriv u₀ (charFlow a T 0 q.1 q.2) * (charJacobian a b T q.1 q.2) ^ 2 -
            linearTransportSol u₀ a b T q *
              ∫ τ in (0 : ℝ)..q.1, c τ (charFlow a T τ q.1 q.2) * charJacobianAt a b T τ q.1 q.2)
        (Icc 0 T ×ˢ univ) :=
      ((hu₀'_cont.comp_continuousOn hflow0).mul (hJ.pow 2)).sub (hu_cont.mul hK_cont)
    exact hform.congr fun q hq ↦
      (hasDerivAt_linearTransportSol_space hu₀ ha_cont ha_deriv hb_cont hb_bdd hb_deriv
        hc_cont hc_bdd hq.1 q.2).deriv
  · rw [Icc_eq_empty hT, empty_prod]; exact continuousOn_empty _

/-- Uniform bound `|∫ τ in 0..s, c τ (ξ τ) * J τ| ≤ T * C_c * exp (C_b * T)`. -/
private lemma abs_integral_c_jac_le {a b c : ℝ → ℝ → ℝ} {T C_b C_c : ℝ}
    (hCb : 0 ≤ C_b) (hCc : 0 ≤ C_c)
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ z, |b τ z| ≤ C_b)
    (hc_bdd : ∀ τ ∈ Icc 0 T, ∀ z, |c τ z| ≤ C_c)
    {s : ℝ} (hs : s ∈ Icc 0 T) (x : ℝ) :
    |∫ τ in (0 : ℝ)..s, c τ (charFlow a T τ s x) * charJacobianAt a b T τ s x| ≤
      T * C_c * Real.exp (C_b * T) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
    (f := fun τ ↦ c τ (charFlow a T τ s x) * charJacobianAt a b T τ s x)
    (C := C_c * Real.exp (C_b * T)) fun τ hτ ↦ by
      have hτ_Icc : τ ∈ Icc 0 T := uIcc_subset_Icc h0 hs (uIoc_subset_uIcc hτ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (charJacobianAt_pos a b T τ s x)]
      exact mul_le_mul (hc_bdd τ hτ_Icc _) (charJacobianAt_le_exp hCb hb_bdd hτ_Icc hs x)
        (charJacobianAt_pos a b T τ s x).le hCc
  rw [Real.norm_eq_abs] at hbd
  have hlen : |s - 0| ≤ T := by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2
  exact hbd.trans ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (by ring))

/-- **Time-weighted spatial Lipschitz bound for `∂_x (linearTransportSol u₀ a b T)`**:
when $c(\tau, \cdot)$ is $L_c(\tau)$-Lipschitz with $L_c \ge 0$ continuous on $[0, T]$,
\begin{align*}
|\partial_x u(t, y) - \partial_x u(t, x)| &\le
  \Bigl(\bigl(M_2 + 3 M_1 T C_c + 2 M_0 T^2 C_c^2\bigr)\,e^{3 C_b T} \\
&\qquad + M_0 e^{3 C_b T}\int_0^t L_c(\tau)\,d\tau\Bigr)\,|y - x|.
\end{align*} -/
theorem abs_deriv_linearTransportSol_space_lip_weighted {u₀ : ℝ → ℝ} {a b c : ℝ → ℝ → ℝ}
    {L_c : ℝ → ℝ} {T M₀ M₁ M₂ C_b C_c : ℝ}
    (hu₀_diff : Differentiable ℝ u₀)
    (hu₀_bdd : ∀ z, |u₀ z| ≤ M₀)
    (hu₀_deriv_bdd : ∀ z, |deriv u₀ z| ≤ M₁)
    (hu₀_deriv_lip : ∀ z w, |deriv u₀ w - deriv u₀ z| ≤ M₂ * |w - z|)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_deriv : ∀ τ ∈ Icc 0 T, ∀ z, HasDerivAt (a τ) (b τ z) z)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ z, |b τ z| ≤ C_b)
    (hb_deriv : ∀ τ ∈ Icc 0 T, ∀ z, HasDerivAt (b τ) (c τ z) z)
    (hc_cont : ContinuousOn (uncurry c) (Icc 0 T ×ˢ univ))
    (hc_bdd : ∀ τ ∈ Icc 0 T, ∀ z, |c τ z| ≤ C_c)
    (hLc_cont : ContinuousOn L_c (Icc 0 T))
    (hLc_nn : ∀ τ ∈ Icc 0 T, 0 ≤ L_c τ)
    (hc_lip : ∀ τ ∈ Icc 0 T, ∀ z w, |c τ z - c τ w| ≤ L_c τ * |z - w|)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x y : ℝ) :
    |deriv (fun z ↦ linearTransportSol u₀ a b T (t, z)) y -
        deriv (fun z ↦ linearTransportSol u₀ a b T (t, z)) x| ≤
      ((M₂ + 3 * M₁ * T * C_c + 2 * M₀ * T ^ 2 * C_c ^ 2) * Real.exp (3 * C_b * T) +
        M₀ * Real.exp (3 * C_b * T) * ∫ τ in (0 : ℝ)..t, L_c τ) * |y - x| := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hCb : 0 ≤ C_b := (abs_nonneg _).trans (hb_bdd 0 h0 0)
  have hCc : 0 ≤ C_c := (abs_nonneg _).trans (hc_bdd 0 h0 0)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hu₀_bdd 0)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hu₀_deriv_bdd 0)
  have hM₂ : 0 ≤ M₂ := by
    simpa using (abs_nonneg (deriv u₀ 1 - deriv u₀ 0)).trans (hu₀_deriv_lip 0 1)
  have hu₀ : MemW2InftyReal u₀ :=
    ⟨hu₀_diff, M₀, M₁, M₂, hM₀, hM₁, hM₂, hu₀_bdd, hu₀_deriv_bdd, hu₀_deriv_lip⟩
  have ha_lip : ∀ τ ∈ Icc 0 T, ∀ z w, |a τ z - a τ w| ≤ C_b * |z - w| := fun τ hτ ↦
    abs_lip_of_hasDerivAt_bdd (ha_deriv τ hτ) (hb_bdd τ hτ)
  have hb_lip : ∀ τ ∈ Icc 0 T, ∀ z w, |b τ z - b τ w| ≤ C_c * |z - w| := fun τ hτ ↦
    abs_lip_of_hasDerivAt_bdd (hb_deriv τ hτ) (hc_bdd τ hτ)
  have hu₀_lip : ∀ z w, |u₀ z - u₀ w| ≤ M₁ * |z - w| :=
    abs_lip_of_hasDerivAt_bdd (fun z ↦ (hu₀_diff z).hasDerivAt) hu₀_deriv_bdd
  let E : ℝ := Real.exp (C_b * T)
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  have hE2 : Real.exp (2 * C_b * T) = E ^ 2 := by
    dsimp [E]; rw [show 2 * C_b * T = C_b * T + C_b * T by ring, Real.exp_add]; ring
  have hE3 : Real.exp (3 * C_b * T) = E ^ 3 := by
    dsimp [E]; rw [show 3 * C_b * T = C_b * T + C_b * T + C_b * T by ring,
      Real.exp_add, Real.exp_add]; ring
  have hJ_diff : |charJacobian a b T t y - charJacobian a b T t x| ≤ T * C_c * E ^ 2 * |y - x| := by
    rw [← charJacobianAt_zero, ← charJacobianAt_zero]
    exact abs_charJacobianAt_space_sub_le hCb hCc ha_cont ha_lip hb_cont hb_bdd hb_lip h0 ht x y
  let K : ℝ → ℝ := fun z ↦
    ∫ τ in (0 : ℝ)..t, c τ (charFlow a T τ t z) * charJacobianAt a b T τ t z
  have hK_diff : |K y - K x| ≤
      (E ^ 2 * (∫ τ in (0 : ℝ)..t, L_c τ) + T ^ 2 * C_c ^ 2 * E ^ 2) * |y - x| := by
    have hcont_K : ∀ z, ContinuousOn
        (fun τ ↦ c τ (charFlow a T τ t z) * charJacobianAt a b T τ t z) (Icc 0 T) := fun z ↦
      (hc_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time ht ha_cont ha_lip z))
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mul
        (continuousOn_charJacobianAt_time ht ha_cont ha_lip hb_cont z)
    have hsub : K y - K x = ∫ τ in (0 : ℝ)..t,
        (c τ (charFlow a T τ t y) * charJacobianAt a b T τ t y -
          c τ (charFlow a T τ t x) * charJacobianAt a b T τ t x) :=
      (intervalIntegral.integral_sub
        (((hcont_K y).mono (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume))
        (((hcont_K x).mono (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume))).symm
    rw [hsub]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := t)
      (g := fun τ ↦ E ^ 2 * |y - x| * L_c τ + T * C_c ^ 2 * E ^ 2 * |y - x|) ht.1
      (Filter.Eventually.of_forall fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        rw [Real.norm_eq_abs]
        have hm := abs_mul_sub_mul_le (B := E) hCc (hc_bdd τ hτ_Icc _)
          (by rw [abs_of_pos (charJacobianAt_pos a b T τ t y)]
              exact charJacobianAt_le_exp hCb hb_bdd hτ_Icc ht y)
          ((hc_lip τ hτ_Icc _ _).trans (mul_le_mul_of_nonneg_left
            (abs_charFlow_space_sub_le hCb ha_cont ha_lip hτ_Icc ht x y) (hLc_nn τ hτ_Icc)))
          (abs_charJacobianAt_space_sub_le hCb hCc ha_cont ha_lip hb_cont hb_bdd hb_lip
            hτ_Icc ht x y)
        exact hm.trans_eq (by dsimp [E]; ring))
      ((((continuousOn_const.mul hLc_cont).add continuousOn_const).mono
        (uIcc_subset_Icc h0 ht)).intervalIntegrable (μ := volume))
    have hi1 : IntervalIntegrable (fun τ ↦ E ^ 2 * |y - x| * L_c τ) volume 0 t :=
      ((continuousOn_const.mul hLc_cont).mono (uIcc_subset_Icc h0 ht)).intervalIntegrable
        (μ := volume)
    rw [Real.norm_eq_abs,
      intervalIntegral.integral_add hi1 continuousOn_const.intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at hnorm
    have ht_le : t * (T * C_c ^ 2 * E ^ 2 * |y - x|) ≤ T * (T * C_c ^ 2 * E ^ 2 * |y - x|) :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    calc _ ≤ E ^ 2 * |y - x| * (∫ τ in (0 : ℝ)..t, L_c τ) +
            t * (T * C_c ^ 2 * E ^ 2 * |y - x|) := hnorm
      _ ≤ E ^ 2 * |y - x| * (∫ τ in (0 : ℝ)..t, L_c τ) +
            T * (T * C_c ^ 2 * E ^ 2 * |y - x|) := by linarith
      _ = (E ^ 2 * (∫ τ in (0 : ℝ)..t, L_c τ) + T ^ 2 * C_c ^ 2 * E ^ 2) * |y - x| := by ring
  have hu_diff : |linearTransportSol u₀ a b T (t, y) - linearTransportSol u₀ a b T (t, x)| ≤
      (M₁ * E ^ 2 + M₀ * T * C_c * E ^ 2) * |y - x| := by
    have hsp := abs_linearTransportSol_space_lip_weighted (L_b := fun _ ↦ C_c)
      hu₀_bdd hu₀_lip ha_cont ha_lip hb_cont hb_bdd continuousOn_const (fun _ _ ↦ hCc)
      hb_lip ht x y
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hE2] at hsp
    have ht_le : M₀ * E ^ 2 * (t * C_c) ≤ M₀ * E ^ 2 * (T * C_c) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 hCc) (by positivity)
    exact hsp.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  rw [(hasDerivAt_linearTransportSol_space hu₀ ha_cont ha_deriv hb_cont hb_bdd hb_deriv
      hc_cont hc_bdd ht y).deriv,
    (hasDerivAt_linearTransportSol_space hu₀ ha_cont ha_deriv hb_cont hb_bdd hb_deriv
      hc_cont hc_bdd ht x).deriv]
  have hA := abs_mul_sub_mul_le (B := E ^ 2) hM₁ (hu₀_deriv_bdd _)
    (by rw [abs_of_pos (sq_pos_of_pos (charJacobian_pos a b T t y))]
        exact pow_le_pow_left₀ (charJacobian_pos a b T t y).le
          (charJacobian_le_exp hCb hb_bdd ht y) 2)
    ((hu₀_deriv_lip _ _).trans (mul_le_mul_of_nonneg_left
      (abs_charFlow_space_sub_le hCb ha_cont ha_lip h0 ht x y) hM₂))
    (abs_sq_sub_sq_le (charJacobian_pos a b T t x).le (charJacobian_pos a b T t y).le
      (charJacobian_le_exp hCb hb_bdd ht x) (charJacobian_le_exp hCb hb_bdd ht y) hJ_diff)
  have hB := abs_mul_sub_mul_le (B := T * C_c * E) (mul_nonneg hM₀ hE_nn)
    (abs_linearTransportSol_le hu₀_bdd hb_bdd ht x)
    (abs_integral_c_jac_le hCb hCc hb_bdd hc_bdd ht y) hu_diff hK_diff
  change |(_ - linearTransportSol u₀ a b T (t, y) * K y) -
      (_ - linearTransportSol u₀ a b T (t, x) * K x)| ≤ _
  have hcomb : (deriv u₀ (charFlow a T 0 t y) * (charJacobian a b T t y) ^ 2 -
        linearTransportSol u₀ a b T (t, y) * K y) -
      (deriv u₀ (charFlow a T 0 t x) * (charJacobian a b T t x) ^ 2 -
        linearTransportSol u₀ a b T (t, x) * K x) =
      (deriv u₀ (charFlow a T 0 t y) * (charJacobian a b T t y) ^ 2 -
        deriv u₀ (charFlow a T 0 t x) * (charJacobian a b T t x) ^ 2) -
      (linearTransportSol u₀ a b T (t, y) * K y -
        linearTransportSol u₀ a b T (t, x) * K x) := by ring
  rw [hcomb, hE3]
  exact ((abs_sub _ _).trans (add_le_add hA hB)).trans_eq (by dsimp [E]; ring)

/-- **Temporal Lipschitz bound for `∂_x (linearTransportSol u₀ a b T)`** with an explicit constant
depending only on $(M_0, M_1, M_2, T, B_a, C_b, C_c, L_c)$. -/
theorem abs_deriv_linearTransportSol_time_lip {u₀ : ℝ → ℝ} {a b c : ℝ → ℝ → ℝ}
    {T M₀ M₁ M₂ B_a C_b C_c L_c : ℝ}
    (hu₀_diff : Differentiable ℝ u₀)
    (hu₀_bdd : ∀ z, |u₀ z| ≤ M₀)
    (hu₀_deriv_bdd : ∀ z, |deriv u₀ z| ≤ M₁)
    (hu₀_deriv_lip : ∀ z w, |deriv u₀ w - deriv u₀ z| ≤ M₂ * |w - z|)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_bdd : ∀ τ ∈ Icc 0 T, ∀ z, |a τ z| ≤ B_a)
    (ha_deriv : ∀ τ ∈ Icc 0 T, ∀ z, HasDerivAt (a τ) (b τ z) z)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ z, |b τ z| ≤ C_b)
    (hb_deriv : ∀ τ ∈ Icc 0 T, ∀ z, HasDerivAt (b τ) (c τ z) z)
    (hc_cont : ContinuousOn (uncurry c) (Icc 0 T ×ˢ univ))
    (hc_bdd : ∀ τ ∈ Icc 0 T, ∀ z, |c τ z| ≤ C_c)
    (hc_lip : ∀ τ ∈ Icc 0 T, ∀ z w, |c τ z - c τ w| ≤ L_c * |z - w|)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (x : ℝ) :
    |deriv (fun z ↦ linearTransportSol u₀ a b T (t₂, z)) x -
        deriv (fun z ↦ linearTransportSol u₀ a b T (t₁, z)) x| ≤
      (M₂ * B_a * Real.exp (3 * C_b * T) +
        (2 * M₁ * Real.exp (2 * C_b * T) + 2 * M₀ * T * C_c * Real.exp (2 * C_b * T)) *
          (C_b + T * C_c * B_a * Real.exp (C_b * T)) +
        M₁ * B_a * T * C_c * Real.exp (3 * C_b * T) +
        M₀ * C_c * Real.exp (2 * C_b * T) +
        M₀ * T * L_c * B_a * Real.exp (3 * C_b * T)) * |t₂ - t₁| := by
  have hT : 0 ≤ T := ht₁.1.trans ht₁.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hBa : 0 ≤ B_a := (abs_nonneg _).trans (ha_bdd 0 h0 0)
  have hCb : 0 ≤ C_b := (abs_nonneg _).trans (hb_bdd 0 h0 0)
  have hCc : 0 ≤ C_c := (abs_nonneg _).trans (hc_bdd 0 h0 0)
  have hLc : 0 ≤ L_c := by simpa using (abs_nonneg (c 0 1 - c 0 0)).trans (hc_lip 0 h0 1 0)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hu₀_bdd 0)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hu₀_deriv_bdd 0)
  have hM₂ : 0 ≤ M₂ := by
    simpa using (abs_nonneg (deriv u₀ 1 - deriv u₀ 0)).trans (hu₀_deriv_lip 0 1)
  have hu₀ : MemW2InftyReal u₀ :=
    ⟨hu₀_diff, M₀, M₁, M₂, hM₀, hM₁, hM₂, hu₀_bdd, hu₀_deriv_bdd, hu₀_deriv_lip⟩
  have ha_lip : ∀ τ ∈ Icc 0 T, ∀ z w, |a τ z - a τ w| ≤ C_b * |z - w| := fun τ hτ ↦
    abs_lip_of_hasDerivAt_bdd (ha_deriv τ hτ) (hb_bdd τ hτ)
  have hb_lip : ∀ τ ∈ Icc 0 T, ∀ z w, |b τ z - b τ w| ≤ C_c * |z - w| := fun τ hτ ↦
    abs_lip_of_hasDerivAt_bdd (hb_deriv τ hτ) (hc_bdd τ hτ)
  have hu₀_lip : ∀ z w, |u₀ z - u₀ w| ≤ M₁ * |z - w| :=
    abs_lip_of_hasDerivAt_bdd (fun z ↦ (hu₀_diff z).hasDerivAt) hu₀_deriv_bdd
  let E : ℝ := Real.exp (C_b * T)
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  have hE2 : Real.exp (2 * C_b * T) = E ^ 2 := by
    dsimp [E]; rw [show 2 * C_b * T = C_b * T + C_b * T by ring, Real.exp_add]; ring
  have hE3 : Real.exp (3 * C_b * T) = E ^ 3 := by
    dsimp [E]; rw [show 3 * C_b * T = C_b * T + C_b * T + C_b * T by ring,
      Real.exp_add, Real.exp_add]; ring
  let D_J : ℝ := E * (C_b + T * C_c * B_a * E)
  have hDJ_nn : 0 ≤ D_J := by dsimp [D_J]; positivity
  have hflow_t : ∀ τ ∈ Icc 0 T,
      |charFlow a T τ t₂ x - charFlow a T τ t₁ x| ≤ B_a * E * |t₂ - t₁| := fun τ hτ ↦ by
    have h := abs_charFlow_sub_le hBa hCb ha_cont ha_bdd ha_lip hτ ht₁ ht₂ x x
    simpa [E, sub_self, abs_zero, zero_add, mul_comm, mul_left_comm, mul_assoc] using h
  have hJAt_t : ∀ τ ∈ Icc 0 T,
      |charJacobianAt a b T τ t₂ x - charJacobianAt a b T τ t₁ x| ≤ D_J * |t₂ - t₁| := by
    intro τ hτ
    have h := abs_charJacobianAt_sub_le hBa hCb hCc ha_cont ha_bdd ha_lip hb_cont hb_bdd hb_lip
      hτ ht₁ ht₂ x x
    simpa only [E, D_J, sub_self, abs_zero, zero_add,
      show Real.exp (C_b * T) * (C_b * |t₂ - t₁| +
        T * C_c * Real.exp (C_b * T) * (B_a * |t₂ - t₁|)) =
      Real.exp (C_b * T) * (C_b + T * C_c * B_a * Real.exp (C_b * T)) * |t₂ - t₁| by ring] using h
  have hJ_t : |charJacobian a b T t₂ x - charJacobian a b T t₁ x| ≤ D_J * |t₂ - t₁| := by
    rw [← charJacobianAt_zero, ← charJacobianAt_zero]; exact hJAt_t 0 h0
  let K : ℝ → ℝ := fun s ↦
    ∫ τ in (0 : ℝ)..s, c τ (charFlow a T τ s x) * charJacobianAt a b T τ s x
  have hK_t : |K t₂ - K t₁| ≤ (C_c * E + T * (L_c * B_a * E ^ 2 + C_c * D_J)) * |t₂ - t₁| := by
    have hcont_K : ∀ {s : ℝ}, s ∈ Icc 0 T → ContinuousOn
        (fun τ ↦ c τ (charFlow a T τ s x) * charJacobianAt a b T τ s x) (Icc 0 T) := fun {s} hs ↦
      (hc_cont.comp (continuousOn_id.prodMk (continuousOn_charFlow_time hs ha_cont ha_lip x))
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mul
        (continuousOn_charJacobianAt_time hs ha_cont ha_lip hb_cont x)
    have hsplit : K t₂ - K t₁ =
        (∫ τ in t₁..t₂, c τ (charFlow a T τ t₂ x) * charJacobianAt a b T τ t₂ x) +
        (∫ τ in (0 : ℝ)..t₁,
          (c τ (charFlow a T τ t₂ x) * charJacobianAt a b T τ t₂ x -
            c τ (charFlow a T τ t₁ x) * charJacobianAt a b T τ t₁ x)) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (((hcont_K ht₂).mono (uIcc_subset_Icc h0 ht₁)).intervalIntegrable (μ := volume))
        (((hcont_K ht₂).mono (uIcc_subset_Icc ht₁ ht₂)).intervalIntegrable (μ := volume))
      have hsub := intervalIntegral.integral_sub
        (((hcont_K ht₂).mono (uIcc_subset_Icc h0 ht₁)).intervalIntegrable (μ := volume))
        (((hcont_K ht₁).mono (uIcc_subset_Icc h0 ht₁)).intervalIntegrable (μ := volume))
      dsimp [K]; linarith
    have hp1 : |∫ τ in t₁..t₂, c τ (charFlow a T τ t₂ x) * charJacobianAt a b T τ t₂ x| ≤
        C_c * E * |t₂ - t₁| := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
        (f := fun τ ↦ c τ (charFlow a T τ t₂ x) * charJacobianAt a b T τ t₂ x) (C := C_c * E)
        fun τ hτ ↦ by
          have hτ_Icc : τ ∈ Icc 0 T := uIcc_subset_Icc ht₁ ht₂ (uIoc_subset_uIcc hτ)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (charJacobianAt_pos a b T τ t₂ x)]
          exact mul_le_mul (hc_bdd τ hτ_Icc _) (charJacobianAt_le_exp hCb hb_bdd hτ_Icc ht₂ x)
            (charJacobianAt_pos a b T τ t₂ x).le hCc
      simpa [Real.norm_eq_abs] using hbd
    have hp2 : |∫ τ in (0 : ℝ)..t₁,
        (c τ (charFlow a T τ t₂ x) * charJacobianAt a b T τ t₂ x -
          c τ (charFlow a T τ t₁ x) * charJacobianAt a b T τ t₁ x)| ≤
        T * (L_c * B_a * E ^ 2 + C_c * D_J) * |t₂ - t₁| := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t₁)
        (f := fun τ ↦ c τ (charFlow a T τ t₂ x) * charJacobianAt a b T τ t₂ x -
          c τ (charFlow a T τ t₁ x) * charJacobianAt a b T τ t₁ x)
        (C := (L_c * B_a * E ^ 2 + C_c * D_J) * |t₂ - t₁|) fun τ hτ ↦ by
          have hτ_Icc : τ ∈ Icc 0 T := uIcc_subset_Icc h0 ht₁ (uIoc_subset_uIcc hτ)
          rw [Real.norm_eq_abs]
          have hm := abs_mul_sub_mul_le (B := E) hCc (hc_bdd τ hτ_Icc _)
            (by rw [abs_of_pos (charJacobianAt_pos a b T τ t₂ x)]
                exact charJacobianAt_le_exp hCb hb_bdd hτ_Icc ht₂ x)
            ((hc_lip τ hτ_Icc _ _).trans (mul_le_mul_of_nonneg_left (hflow_t τ hτ_Icc) hLc))
            (hJAt_t τ hτ_Icc)
          exact hm.trans_eq (by ring)
      rw [Real.norm_eq_abs] at hbd
      have hlen : |t₁ - 0| ≤ T := by rw [sub_zero, abs_of_nonneg ht₁.1]; exact ht₁.2
      exact hbd.trans ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (by ring))
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  have hu_t : |linearTransportSol u₀ a b T (t₂, x) - linearTransportSol u₀ a b T (t₁, x)| ≤
      (M₁ * B_a * E ^ 2 + M₀ * D_J) * |t₂ - t₁| := by
    rw [linearTransportSol_apply, linearTransportSol_apply]
    exact (abs_mul_sub_mul_le (B := E) hM₀ (hu₀_bdd _)
      (by rw [abs_of_pos (charJacobian_pos a b T t₂ x)]
          exact charJacobian_le_exp hCb hb_bdd ht₂ x)
      ((hu₀_lip _ _).trans (mul_le_mul_of_nonneg_left (hflow_t 0 h0) hM₁))
      hJ_t).trans_eq (by ring)
  rw [(hasDerivAt_linearTransportSol_space hu₀ ha_cont ha_deriv hb_cont hb_bdd hb_deriv
      hc_cont hc_bdd ht₂ x).deriv,
    (hasDerivAt_linearTransportSol_space hu₀ ha_cont ha_deriv hb_cont hb_bdd hb_deriv
      hc_cont hc_bdd ht₁ x).deriv]
  have hA := abs_mul_sub_mul_le (B := E ^ 2) hM₁ (hu₀_deriv_bdd _)
    (by rw [abs_of_pos (sq_pos_of_pos (charJacobian_pos a b T t₂ x))]
        exact pow_le_pow_left₀ (charJacobian_pos a b T t₂ x).le
          (charJacobian_le_exp hCb hb_bdd ht₂ x) 2)
    ((hu₀_deriv_lip _ _).trans (mul_le_mul_of_nonneg_left (hflow_t 0 h0) hM₂))
    (abs_sq_sub_sq_le (charJacobian_pos a b T t₁ x).le (charJacobian_pos a b T t₂ x).le
      (charJacobian_le_exp hCb hb_bdd ht₁ x) (charJacobian_le_exp hCb hb_bdd ht₂ x) hJ_t)
  have hB := abs_mul_sub_mul_le (B := T * C_c * E) (mul_nonneg hM₀ hE_nn)
    (abs_linearTransportSol_le hu₀_bdd hb_bdd ht₁ x)
    (abs_integral_c_jac_le hCb hCc hb_bdd hc_bdd ht₂ x) hu_t hK_t
  change |(_ - linearTransportSol u₀ a b T (t₂, x) * K t₂) -
      (_ - linearTransportSol u₀ a b T (t₁, x) * K t₁)| ≤ _
  have hcomb : (deriv u₀ (charFlow a T 0 t₂ x) * (charJacobian a b T t₂ x) ^ 2 -
        linearTransportSol u₀ a b T (t₂, x) * K t₂) -
      (deriv u₀ (charFlow a T 0 t₁ x) * (charJacobian a b T t₁ x) ^ 2 -
        linearTransportSol u₀ a b T (t₁, x) * K t₁) =
      (deriv u₀ (charFlow a T 0 t₂ x) * (charJacobian a b T t₂ x) ^ 2 -
        deriv u₀ (charFlow a T 0 t₁ x) * (charJacobian a b T t₁ x) ^ 2) -
      (linearTransportSol u₀ a b T (t₂, x) * K t₂ -
        linearTransportSol u₀ a b T (t₁, x) * K t₁) := by ring
  rw [hcomb, hE2, hE3]
  exact ((abs_sub _ _).trans (add_le_add hA hB)).trans_eq (by dsimp [D_J, E]; ring)

/-! ### 6. The linear transport PDE on $[0, T] \times \mathbb{R}$ -/

/-- **Linear transport PDE**: on $[0, T] \times \mathbb{R}$, `linearTransportSol u₀ a b T`
satisfies the continuity / linear transport equation
$$\partial_t u(t, x) = -\bigl(a(t, x)\,\partial_x u(t, x) + b(t, x)\,u(t, x)\bigr)$$
as a within-$[0, T]$ time derivative at every $t \in [0, T]$ and $x \in \mathbb{R}$. -/
theorem hasDerivWithinAt_linearTransportSol_time {u₀ : ℝ → ℝ} {a b c : ℝ → ℝ → ℝ}
    {T B_a C_b C_c : ℝ}
    (hT : 0 ≤ T)
    (hu₀ : MemW2InftyReal u₀)
    (ha_cont : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (ha_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |a τ y| ≤ B_a)
    (ha_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (a τ) (b τ y) y)
    (hb_cont : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ))
    (hb_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |b τ y| ≤ C_b)
    (hb_deriv : ∀ τ ∈ Icc 0 T, ∀ y, HasDerivAt (b τ) (c τ y) y)
    (hc_cont : ContinuousOn (uncurry c) (Icc 0 T ×ˢ univ))
    (hc_bdd : ∀ τ ∈ Icc 0 T, ∀ y, |c τ y| ≤ C_c)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ linearTransportSol u₀ a b T (s, x))
      (-(a t x * deriv (fun y ↦ linearTransportSol u₀ a b T (t, y)) x +
        b t x * linearTransportSol u₀ a b T (t, x))) (Icc 0 T) t := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hBa : 0 ≤ B_a := (abs_nonneg _).trans (ha_bdd 0 h0 0)
  have hCb : 0 ≤ C_b := (abs_nonneg _).trans (hb_bdd 0 h0 0)
  have ha_lip : ∀ τ ∈ Icc 0 T, ∀ y z, |a τ y - a τ z| ≤ C_b * |y - z| := fun τ hτ ↦
    abs_lip_of_hasDerivAt_bdd (ha_deriv τ hτ) (hb_bdd τ hτ)
  have hlip := norm_lip_of_abs_lip ha_lip
  have hflow_2d : ContinuousOn (fun p : ℝ × ℝ ↦ charFlow a T p.1 p.2 x) (Icc 0 T ×ˢ Icc 0 T) :=
    (continuousOn_charFlow hBa hCb ha_cont ha_bdd ha_lip).comp
      (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
      fun p hp ↦ ⟨hp.1, hp.2, mem_univ _⟩
  have hGa : ContinuousOn (uncurry fun τ s ↦ a τ (charFlow a T τ s x)) (Icc 0 T ×ˢ Icc 0 T) :=
    ha_cont.comp (continuousOn_fst.prodMk hflow_2d) fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hGb : ContinuousOn (uncurry fun τ s ↦ b τ (charFlow a T τ s x)) (Icc 0 T ×ˢ Icc 0 T) :=
    hb_cont.comp (continuousOn_fst.prodMk hflow_2d) fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hda : HasDerivWithinAt (fun s ↦ charFlow a T t s x) (-a t x) (Icc 0 T) t := by
    have hdiag := hasDerivWithinAt_diag_integral hGa ht
    rw [charFlow_self a ht x] at hdiag
    refine (hdiag.const_sub x).congr (fun s hs ↦ ?_) ?_
    · have hint := ODE.nonautFlow_eq_integral hs ha_cont hlip x ht
      simp only [charFlow_apply] at hint ⊢
      rw [hint, intervalIntegral.integral_symm]
      ring
    · rw [charFlow_self a ht x, intervalIntegral.integral_same, sub_zero]
  have hdb : HasDerivWithinAt (fun s ↦ Real.exp (-∫ τ in t..s, b τ (charFlow a T τ s x)))
      (-b t x) (Icc 0 T) t := by
    have hdiag := hasDerivWithinAt_diag_integral hGb ht
    rw [charFlow_self a ht x] at hdiag
    have hneg : HasDerivWithinAt (fun s ↦ -∫ τ in t..s, b τ (charFlow a T τ s x))
        (-b t x) (Icc 0 T) t := hdiag.neg
    simpa only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] using hneg.exp
  have hu_space : HasDerivAt (fun y ↦ linearTransportSol u₀ a b T (t, y))
      (deriv (fun y ↦ linearTransportSol u₀ a b T (t, y)) x) (charFlow a T t t x) := by
    rw [charFlow_self a ht x]
    exact (hasDerivAt_linearTransportSol_space hu₀ ha_cont ha_deriv hb_cont hb_bdd hb_deriv
      hc_cont hc_bdd ht x).differentiableAt.hasDerivAt
  have hcomp : HasDerivWithinAt (fun s ↦ linearTransportSol u₀ a b T (t, charFlow a T t s x))
      (deriv (fun y ↦ linearTransportSol u₀ a b T (t, y)) x * (-a t x)) (Icc 0 T) t := by
    simpa [Function.comp_def] using hu_space.comp_hasDerivWithinAt t hda
  refine ((hcomp.mul hdb).congr
    (fun s hs ↦ linearTransportSol_semigroup ha_cont ha_lip hb_cont ht hs x)
    (linearTransportSol_semigroup ha_cont ha_lip hb_cont ht ht x)).congr_deriv ?_
  simp only [charFlow_self a ht x, intervalIntegral.integral_same, neg_zero, Real.exp_zero]
  ring

end ConservationLaw

end
