module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import TauCeti.Analysis.Calculus.Gradient

import PaperLib.Analysis.NonlinearParabolicRegularity.KrylovBoundaryHarnack
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicBarriers
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearInterior
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Boundary Gradient Hölder Estimate for Quasilinear Parabolic Equations

This module combines the Krylov boundary Harnack slope estimate (`krylov_boundary_holder_slope`)
with the interior quasilinear gradient Hölder estimate (`quasilinear_interior_grad_holder`) via
1D interpolation and interior rescaling to prove quantitative parabolic `C^{0,β}` regularity of
`∇_x u` up to the flat Dirichlet boundary `{y_n = 0}`.

## Main declarations

* `TauCeti.PDE.quasilinear_halfSpace_grad_holder`: uniform parabolic Hölder bound for `∇_x u` on
  `(closedBall 0 (1 / 4) ∩ {y | 0 < y ⟨n - 1, _⟩}) ×ˢ Icc (-1 / 16) 0`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Metric Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

variable {n : ℕ}

section HalfSpaceGradHolder

/-- 1D interpolation bound along the gradient direction `e = ∇f(0) / ‖∇f(0)‖`:
`|f| ≤ A` and `‖∇f(y) - ∇f(0)‖ ≤ B ‖y‖^γ` on `closedBall 0 (1 / 2)` imply
`‖∇f(0)‖ ≤ 2 A / h + B h^γ` for any `h ∈ (0, 1 / 2]`. -/
private lemma grad_norm_le_of_holder_and_sup {f : EuclideanSpace ℝ (Fin n) → ℝ} {A B γ h : ℝ}
    (hB : 0 ≤ B) (hγ : 0 < γ) (hh_pos : 0 < h) (hh_le : h ≤ 1 / 2)
    (hf_diff : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), DifferentiableAt ℝ f y)
    (hf_sup : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), |f y| ≤ A)
    (hf_hold : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ‖gradient f y - gradient f 0‖ ≤ B * ‖y‖ ^ γ) :
    ‖gradient f 0‖ ≤ 2 * A / h + B * h ^ γ := by
  have hA_nn : 0 ≤ A := (abs_nonneg (f 0)).trans (hf_sup 0 (mem_closedBall_self (by norm_num)))
  by_cases hg0 : gradient f 0 = 0
  · rw [hg0, norm_zero]
    exact add_nonneg (div_nonneg (by positivity) hh_pos.le)
      (mul_nonneg hB (Real.rpow_nonneg hh_pos.le γ))
  · have hng_pos : 0 < ‖gradient f 0‖ := norm_pos_iff.mpr hg0
    let e : EuclideanSpace ℝ (Fin n) := ‖gradient f 0‖⁻¹ • gradient f 0
    have he : ‖e‖ = 1 := by
      dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hng_pos.le),
        inv_mul_cancel₀ hng_pos.ne']
    let g : ℝ → ℝ := fun s ↦ f (s • e)
    have hmem : ∀ s ∈ Icc (0 : ℝ) h, s • e ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
      fun s hs ↦ by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.1, he, mul_one]
        exact hs.2.trans hh_le
    have hgd : ∀ s ∈ Icc (0 : ℝ) h, HasDerivAt g (inner ℝ (gradient f (s • e)) e) s := fun s hs ↦ by
      have hfd := (hf_diff (s • e) (hmem s hs)).hasGradientAt.hasFDerivAt
      have hlin : HasDerivAt (fun τ : ℝ ↦ τ • e) e s := by
        simpa using (hasDerivAt_id s).smul_const e
      have hcomp := hfd.comp_hasDerivAt s hlin
      have hval : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f (s • e))) e =
          inner ℝ (gradient f (s • e)) e := InnerProductSpace.toDual_apply_apply
      rw [hval] at hcomp
      exact hcomp
    have hcont : ContinuousOn g (Icc 0 h) := fun s hs ↦ (hgd s hs).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ inner ℝ (gradient f (s • e)) e)
      hh_pos hcont (fun s hs ↦ hgd s ⟨hs.1.le, hs.2.le⟩)
    have hge : inner ℝ (gradient f 0) e = ‖gradient f 0‖ := by
      dsimp only [e]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hng_pos.ne']
    have hdiff_eq : ‖gradient f 0‖ = (f (h • e) - f 0) / h -
        inner ℝ (gradient f (ξ • e) - gradient f 0) e := by
      have h1 : g h = f (h • e) := rfl
      have h2 : g 0 = f 0 := by simp [g]
      rw [h1, h2, sub_zero] at hslope
      rw [inner_sub_left, hge, hslope]; ring
    have hterm1 : (f (h • e) - f 0) / h ≤ 2 * A / h := by
      refine div_le_div_of_nonneg_right ?_ hh_pos.le
      have h1 := (abs_le.mp (hf_sup (h • e) (hmem h ⟨hh_pos.le, le_rfl⟩))).2
      have h2 := (abs_le.mp (hf_sup 0 (mem_closedBall_self (by norm_num)))).1
      linarith only [h1, h2]
    have hterm2 : -(inner ℝ (gradient f (ξ • e) - gradient f 0) e) ≤ B * h ^ γ := by
      have hcs : |inner ℝ (gradient f (ξ • e) - gradient f 0) e| ≤
          ‖gradient f (ξ • e) - gradient f 0‖ * ‖e‖ := abs_real_inner_le_norm _ _
      rw [he, mul_one] at hcs
      have hh_ξ := hf_hold (ξ • e) (hmem ξ ⟨hξ.1.le, hξ.2.le⟩)
      rw [norm_smul, Real.norm_of_nonneg hξ.1.le, he, mul_one] at hh_ξ
      have hξ_rpow : ξ ^ γ ≤ h ^ γ := Real.rpow_le_rpow hξ.1.le hξ.2.le hγ.le
      have hle := (abs_le.mp hcs).1
      nlinarith only [hle, hh_ξ, hξ_rpow, hB]
    linarith only [hdiff_eq, hterm1, hterm2]

/-- Per-point interior rescaling and boundary gradient decay around `z₀ ∈ Q_{1/4}^+` given the
Krylov boundary slope `q₀ = q(projBdy z₀)`. -/
private theorem halfSpace_point_rescaling (hn : 0 < n) {lam Lam M₁ L_a L_b L_F β₁ C₁ γ C_γ : ℝ}
    (hM₁ : 0 ≤ M₁) (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b) (hLF : 0 ≤ L_F)
    (hβ₁_pos : 0 < β₁) (hβ₁_lt1 : β₁ < 1) (hC₁_nn : 0 ≤ C₁)
    (hγ_pos : 0 < γ) (hCγ_nn : 0 ≤ C_γ)
    (hint : ∀ {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
          Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
        {F v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
          ContDiffAt ℝ 3 (uncurry v) z) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          IsUniformlyParabolicMatrix lam Lam (a x (v x t) (gradient (fun y ↦ v y t) x))) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ i j,
          DifferentiableAt ℝ
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              a q.1 q.2.1 q.2.2 i j) (x, v x t, gradient (fun y ↦ v y t) x)) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ i j,
          ‖fderiv ℝ
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              a q.1 q.2.1 q.2.2 i j) (x, v x t, gradient (fun y ↦ v y t) x)‖ ≤ L_a * (1 + M₁)) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          DifferentiableAt ℝ
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              b q.1 q.2.1 q.2.2) (x, v x t, gradient (fun y ↦ v y t) x)) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          ‖fderiv ℝ
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              b q.1 q.2.1 q.2.2) (x, v x t, gradient (fun y ↦ v y t) x)‖ ≤ L_b * (1 + M₁)) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          DifferentiableAt ℝ (fun y ↦ F y t) x) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          ‖fderiv ℝ (fun y ↦ F y t) x‖ ≤ L_F) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
          deriv (v x) t =
            (∑ i, ∑ j, a x (v x t) (gradient (fun z ↦ v z t) x) i j *
              hessianMatrix (fun z ↦ v z t) x i j) +
            b x (v x t) (gradient (fun z ↦ v z t) x) + F x t) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Icc (-1 : ℝ) 0,
          ‖gradient (fun y ↦ v y t) x‖ ≤ 2 * M₁) →
        ∀ z₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Icc (-1 / 4 : ℝ) 0,
        ∀ z₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Icc (-1 / 4 : ℝ) 0,
          ‖gradient (fun y ↦ v y z₁.2) z₁.1 - gradient (fun y ↦ v y z₂.2) z₂.1‖ ≤
            C_γ * parabolicDist z₁ z₂ ^ γ)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {F u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n) × ℝ} {q₀ : ℝ}
    (hz₀ : z₀ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) ∩
      {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-1 / 16 : ℝ) 0)
    (hq₀_bd : |q₀| ≤ M₁)
    (hq₀_approx : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩},
      ∀ s ∈ Icc (-1 / 2 : ℝ) z₀.2,
        |u y s - q₀ * y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩| ≤
          C₁ * parabolicDist (y, s)
            (z₀.1 - (z₀.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) •
              EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1, z₀.2) ^ β₁ *
            y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (hu_cd : ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-1 : ℝ) 0,
      ContDiffAt ℝ 3 (uncurry u) z)
    (ha_parab : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}, ∀ t ∈ Ioo (-1 : ℝ) 0,
      IsUniformlyParabolicMatrix lam Lam (a x (u x t) (gradient (fun y ↦ u y t) x)))
    (ha_diff : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}, ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ i j,
      DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j)
        (x, u x t, gradient (fun y ↦ u y t) x))
    (ha_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}, ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ i j,
      ‖fderiv ℝ
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j)
        (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ L_a)
    (hb_diff : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}, ∀ t ∈ Ioo (-1 : ℝ) 0,
      DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2)
        (x, u x t, gradient (fun y ↦ u y t) x))
    (hb_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}, ∀ t ∈ Ioo (-1 : ℝ) 0,
      ‖fderiv ℝ
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2)
        (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ L_b)
    (hF_diff : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}, ∀ t ∈ Ioo (-1 : ℝ) 0,
      DifferentiableAt ℝ (fun y ↦ F y t) x)
    (hF_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}, ∀ t ∈ Ioo (-1 : ℝ) 0,
      ‖fderiv ℝ (fun y ↦ F y t) x‖ ≤ L_F)
    (hpde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}, ∀ t ∈ Ioo (-1 : ℝ) 0,
      deriv (u x) t =
        (∑ i, ∑ j, a x (u x t) (gradient (fun z ↦ u z t) x) i j *
          hessianMatrix (fun z ↦ u z t) x i j) +
        b x (u x t) (gradient (fun z ↦ u z t) x) + F x t)
    (hgrad_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}, ∀ t ∈ Icc (-1 : ℝ) 0,
      ‖gradient (fun y ↦ u y t) x‖ ≤ M₁) :
    let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let d : ℝ := z₀.1 i_last
    (∀ z ∈ closedBall z₀.1 (d / 4) ×ˢ Icc (z₀.2 - (d / 4) ^ 2) z₀.2,
      ‖gradient (fun y ↦ u y z.2) z.1 - gradient (fun y ↦ u y z₀.2) z₀.1‖ ≤
        C_γ * (2 * parabolicDist z z₀ / d) ^ γ) ∧
    ‖gradient (fun y ↦ u y z₀.2) z₀.1 - q₀ • EuclideanSpace.single i_last 1‖ ≤
      (24 * C₁ + C_γ) * d ^ (β₁ * γ / (1 + γ)) := by
  intro i_last d
  let Ω_half : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 ∩ {y | 0 < y i_last}
  have hd_pos : 0 < d := hz₀.1.2
  have hx₀_n : ‖z₀.1‖ ≤ 1 / 4 := by simpa [mem_closedBall_zero_iff] using hz₀.1.1
  have hd_le_qtr : d ≤ 1 / 4 :=
    (le_abs_self _).trans ((PiLp.norm_apply_le z₀.1 i_last).trans hx₀_n)
  let r : ℝ := d / 2
  have hr : 0 < r := by positivity
  have hr_le : r ≤ 1 / 8 := by dsimp only [r]; linarith only [hd_le_qtr]
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  let e_l : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i_last 1
  let z₀_b : EuclideanSpace ℝ (Fin n) × ℝ := (z₀.1 - d • e_l, z₀.2)
  let T_x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun X ↦ z₀.1 + r • X
  let T_t : ℝ → ℝ := fun S ↦ z₀.2 + r ^ 2 * S
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun X S ↦ r⁻¹ * (u (T_x X) (T_t S) - q₀ * (T_x X) i_last)
  have hT_sub_cl : ∀ X ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ S ∈ Icc (-1 : ℝ) 0,
      T_x X ∈ Ω_half ∧ T_t S ∈ Icc (-1 : ℝ) 0 := fun X hX S hS ↦ by
    have hX1 : ‖X‖ < 1 := by simpa [mem_ball_zero_iff] using hX
    have hS1 : -1 ≤ S := hS.1
    have hS2 : S ≤ 0 := hS.2
    have htri := norm_add_le z₀.1 (r • X)
    rw [norm_smul, Real.norm_of_nonneg hr.le] at htri
    have hxl : (T_x X) i_last = d + r * X i_last := by dsimp only [T_x, d]; simp
    have hXi : |X i_last| < 1 := (PiLp.norm_apply_le X i_last).trans_lt hX1
    refine ⟨⟨mem_ball_zero_iff.mpr
      (by dsimp only [T_x]; nlinarith only [htri, hx₀_n, hr_le, hr, hX1, norm_nonneg X]),
      ?_⟩, ⟨by dsimp only [T_t]; nlinarith only [hz₀.2.1, hr_le, hr, hS1],
      by dsimp only [T_t]; nlinarith only [hz₀.2.2, hr2, hS2]⟩⟩
    change 0 < (T_x X) i_last
    rw [hxl]; dsimp only [r]; nlinarith only [(abs_lt.mp hXi).1, hd_pos]
  have hT_sub_op : ∀ X ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ S ∈ Ioo (-1 : ℝ) 0,
      T_x X ∈ Ω_half ∧ T_t S ∈ Ioo (-1 : ℝ) 0 := fun X hX S hS ↦
    ⟨(hT_sub_cl X hX S ⟨hS.1.le, hS.2.le⟩).1,
      ⟨by dsimp only [T_t]; nlinarith only [hz₀.2.1, hr_le, hr, hS.1],
       by dsimp only [T_t]; nlinarith only [hz₀.2.2, hr2, hS.2]⟩⟩
  have hv_cd : ∀ Z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
      ContDiffAt ℝ 3 (uncurry v) Z := fun Z hZ ↦ by
    have hT_cd : ContDiffAt ℝ 3 (fun W : EuclideanSpace ℝ (Fin n) × ℝ ↦ (T_x W.1, T_t W.2)) Z := by
      dsimp only [T_x, T_t]; fun_prop
    have h1 : ContDiffAt ℝ 3 (fun W : EuclideanSpace ℝ (Fin n) × ℝ ↦ u (T_x W.1) (T_t W.2)) Z := by
      simpa only [Function.comp_def, uncurry] using
        (hu_cd (T_x Z.1, T_t Z.2) (hT_sub_cl Z.1 hZ.1 Z.2 hZ.2)).comp Z hT_cd
    have h2 : ContDiffAt ℝ 3 (fun W : EuclideanSpace ℝ (Fin n) × ℝ ↦ q₀ * (T_x W.1) i_last) Z := by
      have hTx : ContDiffAt ℝ 3 (fun W : EuclideanSpace ℝ (Fin n) × ℝ ↦ T_x W.1) Z := by
        dsimp only [T_x]; fun_prop
      exact contDiffAt_const.mul
        ((EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt.comp
          Z hTx)
    exact contDiffAt_const.mul (h1.sub h2)
  have hv_grad : ∀ X ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ S ∈ Icc (-1 : ℝ) 0,
      gradient (fun Y ↦ v Y S) X = gradient (fun y ↦ u y (T_t S)) (T_x X) - q₀ • e_l := by
    intro X hX S hS
    have hu_x : DifferentiableAt ℝ (fun y ↦ u y (T_t S)) (T_x X) :=
      (contDiffAt_space_of_uncurry ((hu_cd (T_x X, T_t S)
        (hT_sub_cl X hX S hS)).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3))).differentiableAt
        (by decide)
    have haff : HasFDerivAt T_x (r • ContinuousLinearMap.id ℝ _) X := by
      simpa [T_x] using ((hasFDerivAt_id X).const_smul r).const_add z₀.1
    have h1 : HasFDerivAt (fun Y ↦ u (T_x Y) (T_t S))
        (r • fderiv ℝ (fun y ↦ u y (T_t S)) (T_x X)) X :=
      (hu_x.hasFDerivAt.comp X haff).congr_fderiv (by ext w; simp)
    have h2 : HasFDerivAt (fun Y ↦ q₀ * (T_x Y) i_last)
        ((q₀ * r) • (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) X := by
      have hp : HasFDerivAt (fun Y ↦ (T_x Y) i_last)
          (r • (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) X :=
        ((EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp
          X haff).congr_fderiv (by ext w; simp)
      exact (hp.const_mul q₀).congr_fderiv (by ext w; simp; ring)
    have h3 : HasFDerivAt (fun Y ↦ v Y S)
        (fderiv ℝ (fun y ↦ u y (T_t S)) (T_x X) -
          q₀ • (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) X := by
      convert (h1.sub h2).const_mul r⁻¹ using 1
      ext w
      simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hr.ne']
    apply ext_inner_right ℝ
    intro w
    rw [gradient, InnerProductSpace.toDual_symm_apply, h3.fderiv]
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      EuclideanSpace.proj, PiLp.proj_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real]
    have hgu : inner ℝ (gradient (fun y ↦ u y (T_t S)) (T_x X)) w =
        fderiv ℝ (fun y ↦ u y (T_t S)) (T_x X) w := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    have hel : inner ℝ e_l w = w i_last := by
      simp [e_l, EuclideanSpace.inner_single_left]
    rw [hgu, hel, smul_eq_mul]
  let Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) :=
    fun q_in ↦ (T_x q_in.1, r * q_in.2.1 + q₀ * (T_x q_in.1) i_last, q_in.2.2 + q₀ • e_l)
  let LΦ : (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) :=
    (r • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
        (ℝ × EuclideanSpace ℝ (Fin n))).prod
      (((r • (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) _)) +
        ((q₀ * r) • (EuclideanSpace.proj i_last).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) _))).prod
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) _)))
  have hΦ_fd : ∀ q_in, HasFDerivAt Φ LΦ q_in := fun q_in ↦ by
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
        T_x w.1) (r • ContinuousLinearMap.fst ℝ _ _) q_in := by
      simpa [T_x] using ((hasFDerivAt_fst (p := q_in)).const_smul r).const_add z₀.1
    have h2a : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
        r * w.2.1)
        (r • (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) _)) q_in := by
      simpa using ((hasFDerivAt_fst.comp q_in hasFDerivAt_snd).const_mul r)
    have h2b : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
        q₀ * (T_x w.1) i_last)
        ((q₀ * r) • (EuclideanSpace.proj i_last).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) _)) q_in := by
      have hp := (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp
        q_in h1
      exact (hp.const_mul q₀).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp; ring)
    have h3 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
        w.2.2 + q₀ • e_l)
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) _)) q_in :=
      (hasFDerivAt_snd.comp q_in hasFDerivAt_snd).add_const (q₀ • e_l)
    exact h1.prodMk ((h2a.add h2b).prodMk h3)
  have hLΦ_norm : ‖LΦ‖ ≤ 1 + M₁ := by
    refine ContinuousLinearMap.opNorm_le_bound LΦ (by positivity) fun w ↦ ?_
    have h1 : ‖r • w.1‖ ≤ (1 + M₁) * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      have hw1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
      nlinarith only [hw1, hr_le, hr, hM₁, norm_nonneg w]
    have h2 : ‖r * w.2.1 + q₀ * r * w.1 i_last‖ ≤ (1 + M₁) * ‖w‖ := by
      have hw1 : |w.1 i_last| ≤ ‖w‖ := (PiLp.norm_apply_le w.1 i_last).trans (norm_fst_le w)
      have hw2 : |w.2.1| ≤ ‖w‖ := (norm_fst_le w.2).trans (norm_snd_le w)
      rw [Real.norm_eq_abs]
      have hterm_a : r * |w.2.1| ≤ r * ‖w‖ := mul_le_mul_of_nonneg_left hw2 hr.le
      have hterm_b : |q₀| * r * |w.1 i_last| ≤ M₁ * r * ‖w‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hq₀_bd hr.le) hw1 (abs_nonneg _) (by positivity)
      have hMw : 0 ≤ (1 + M₁) * ‖w‖ := by positivity
      calc |r * w.2.1 + q₀ * r * w.1 i_last|
          ≤ |r * w.2.1| + |q₀ * r * w.1 i_last| := abs_add_le _ _
        _ = r * |w.2.1| + |q₀| * r * |w.1 i_last| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr]
        _ ≤ r * ‖w‖ + M₁ * r * ‖w‖ := add_le_add hterm_a hterm_b
        _ = r * ((1 + M₁) * ‖w‖) := by ring
        _ ≤ (1 + M₁) * ‖w‖ := by nlinarith only [hr_le, hr, hMw]
    have h3 : ‖w.2.2‖ ≤ (1 + M₁) * ‖w‖ := by
      have hw3 : ‖w.2.2‖ ≤ ‖w‖ := (norm_snd_le w.2).trans (norm_snd_le w)
      nlinarith only [hw3, hM₁, norm_nonneg w]
    have heval : LΦ w = (r • w.1, r * w.2.1 + q₀ * r * w.1 i_last, w.2.2) := by
      simp [LΦ]
    rw [heval]
    exact max_le h1 (max_le h2 h3)
  let a_v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun X z p ↦ a (Φ (X, z, p)).1 (Φ (X, z, p)).2.1 (Φ (X, z, p)).2.2
  let b_v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun X z p ↦ r * b (Φ (X, z, p)).1 (Φ (X, z, p)).2.1 (Φ (X, z, p)).2.2
  let F_v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun X S ↦ r * F (T_x X) (T_t S)
  have hΦ_pt : ∀ X ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ S ∈ Ioo (-1 : ℝ) 0,
      Φ (X, v X S, gradient (fun Y ↦ v Y S) X) =
        (T_x X, u (T_x X) (T_t S), gradient (fun y ↦ u y (T_t S)) (T_x X)) := fun X hX S hS ↦ by
    dsimp only [Φ, v]
    rw [hv_grad X hX S ⟨hS.1.le, hS.2.le⟩]
    refine Prod.ext rfl (Prod.ext ?_ (sub_add_cancel _ _))
    field_simp [hr.ne']; ring
  have hint_res := hint (a := a_v) (b := b_v) (F := F_v) (v := v) hv_cd
    (fun X hX S hS ↦ by
      dsimp only [a_v]; rw [hΦ_pt X hX S hS]
      exact ha_parab _ (hT_sub_op X hX S hS).1 _ (hT_sub_op X hX S hS).2)
    (fun X hX S hS i j ↦ by
      have hcomp : DifferentiableAt ℝ
          ((fun q_in : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              a q_in.1 q_in.2.1 q_in.2.2 i j) ∘ Φ) (X, v X S, gradient (fun Y ↦ v Y S) X) := by
        refine DifferentiableAt.comp _ ?_ (hΦ_fd _).differentiableAt
        rw [hΦ_pt X hX S hS]
        exact ha_diff _ (hT_sub_op X hX S hS).1 _ (hT_sub_op X hX S hS).2 i j
      exact hcomp)
    (fun X hX S hS i j ↦ by
      have hd1 : DifferentiableAt ℝ
          (fun q_in : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
            a q_in.1 q_in.2.1 q_in.2.2 i j) (Φ (X, v X S, gradient (fun Y ↦ v Y S) X)) := by
        rw [hΦ_pt X hX S hS]
        exact ha_diff _ (hT_sub_op X hX S hS).1 _ (hT_sub_op X hX S hS).2 i j
      have hcomp := (hd1.hasFDerivAt.comp _ (hΦ_fd _)).fderiv
      change fderiv ℝ (fun q_in : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
          a_v q_in.1 q_in.2.1 q_in.2.2 i j) _ = _ at hcomp
      rw [hcomp]
      have hbn : ‖fderiv ℝ (fun q_in : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
          a q_in.1 q_in.2.1 q_in.2.2 i j) (Φ (X, v X S, gradient (fun Y ↦ v Y S) X))‖ ≤ L_a := by
        rw [hΦ_pt X hX S hS]
        exact ha_bd _ (hT_sub_op X hX S hS).1 _ (hT_sub_op X hX S hS).2 i j
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hbn hLΦ_norm (norm_nonneg _) hLa))
    (fun X hX S hS ↦ by
      have hd1 : DifferentiableAt ℝ
          (fun q_in : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
            b q_in.1 q_in.2.1 q_in.2.2) (Φ (X, v X S, gradient (fun Y ↦ v Y S) X)) := by
        rw [hΦ_pt X hX S hS]
        exact hb_diff _ (hT_sub_op X hX S hS).1 _ (hT_sub_op X hX S hS).2
      exact (hd1.hasFDerivAt.comp _ (hΦ_fd _) |>.const_mul r).differentiableAt)
    (fun X hX S hS ↦ by
      have hd1 : DifferentiableAt ℝ
          (fun q_in : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
            b q_in.1 q_in.2.1 q_in.2.2) (Φ (X, v X S, gradient (fun Y ↦ v Y S) X)) := by
        rw [hΦ_pt X hX S hS]
        exact hb_diff _ (hT_sub_op X hX S hS).1 _ (hT_sub_op X hX S hS).2
      have hcomp := ((hd1.hasFDerivAt.comp _ (hΦ_fd _)).const_mul r).fderiv
      change fderiv ℝ (fun q_in : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
          b_v q_in.1 q_in.2.1 q_in.2.2) _ = _ at hcomp
      rw [hcomp, norm_smul, Real.norm_of_nonneg hr.le]
      have hbn : ‖fderiv ℝ (fun q_in : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
          b q_in.1 q_in.2.1 q_in.2.2) (Φ (X, v X S, gradient (fun Y ↦ v Y S) X))‖ ≤ L_b := by
        rw [hΦ_pt X hX S hS]
        exact hb_bd _ (hT_sub_op X hX S hS).1 _ (hT_sub_op X hX S hS).2
      have hprod := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hbn hLΦ_norm (norm_nonneg _) hLb)
      have hLM : 0 ≤ L_b * (1 + M₁) := by positivity
      nlinarith only [hprod, hr_le, hr, hLM])
    (fun X hX S hS ↦ by
      have hdF := hF_diff _ (hT_sub_op X hX S hS).1 _ (hT_sub_op X hX S hS).2
      have haff : HasFDerivAt T_x (r • ContinuousLinearMap.id ℝ _) X := by
        simpa [T_x] using ((hasFDerivAt_id X).const_smul r).const_add z₀.1
      exact ((hdF.hasFDerivAt.comp X haff).const_mul r).differentiableAt)
    (fun X hX S hS ↦ by
      have hdF := hF_diff _ (hT_sub_op X hX S hS).1 _ (hT_sub_op X hX S hS).2
      have haff : HasFDerivAt T_x (r • ContinuousLinearMap.id ℝ _) X := by
        simpa [T_x] using ((hasFDerivAt_id X).const_smul r).const_add z₀.1
      have hcomp := ((hdF.hasFDerivAt.comp X haff).const_mul r).fderiv
      change fderiv ℝ (fun Y ↦ F_v Y S) X = _ at hcomp
      rw [hcomp, norm_smul, Real.norm_of_nonneg hr.le]
      have hbn := hF_bd _ (hT_sub_op X hX S hS).1 _ (hT_sub_op X hX S hS).2
      have h1 : ‖(fderiv ℝ (fun y ↦ F y (T_t S)) (T_x X)).comp
          (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ r * L_F := by
        calc ‖(fderiv ℝ (fun y ↦ F y (T_t S)) (T_x X)).comp
                (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))‖
            ≤ ‖fderiv ℝ (fun y ↦ F y (T_t S)) (T_x X)‖ *
                ‖r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ L_F * r := by
              refine mul_le_mul hbn ?_ (norm_nonneg _) hLF
              rw [norm_smul, Real.norm_of_nonneg hr.le]
              exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
          _ = r * L_F := mul_comm _ _
      have hrL : 0 ≤ r * L_F := by positivity
      nlinarith only [h1, hr_le, hr, hLF, hrL])
    (fun X hX S hS ↦ by
      have hu_at : ContDiffAt ℝ 2 (uncurry u) (T_x X, T_t S) :=
        (hu_cd (T_x X, T_t S) (hT_sub_cl X hX S ⟨hS.1.le, hS.2.le⟩)).of_le
          (by decide : (2 : WithTop ℕ∞) ≤ 3)
      have hdt_v : deriv (v X) S = deriv (fun τ ↦ r⁻¹ * u (T_x X) (T_t τ)) S := by
        have h1 : v X = fun τ ↦ r⁻¹ * u (T_x X) (T_t τ) - r⁻¹ * (q₀ * (T_x X) i_last) :=
          funext fun τ ↦ by dsimp only [v]; ring
        rw [h1, deriv_sub_const]
      have hhess_v : ∀ i j, hessianMatrix (fun Y ↦ v Y S) X i j =
          hessianMatrix (fun Y ↦ r⁻¹ * u (T_x Y) (T_t S)) X i j := fun i j ↦ by
        have hcd1 : ContDiffAt ℝ 2 (fun Y ↦ r⁻¹ * u (T_x Y) (T_t S)) X := by
          have hT_cd : ContDiffAt ℝ 2 T_x X := by dsimp only [T_x]; fun_prop
          exact contDiffAt_const.mul ((contDiffAt_space_of_uncurry hu_at).comp X hT_cd)
        have hcd2 : ContDiffAt ℝ 2 (fun Y ↦ r⁻¹ * (q₀ * (T_x Y) i_last)) X := by
          have hT_cd : ContDiffAt ℝ 2 T_x X := by dsimp only [T_x]; fun_prop
          exact contDiffAt_const.mul (contDiffAt_const.mul
            ((EuclideanSpace.proj i_last :
              EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt.comp X hT_cd))
        have hlin0 : hessianMatrix (fun Y ↦ r⁻¹ * (q₀ * (T_x Y) i_last)) X i j = 0 := by
          have hfd : fderiv ℝ (fun Y ↦ r⁻¹ * (q₀ * (T_x Y) i_last)) =
              fun _ ↦ q₀ • (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
            funext fun Y ↦ by
              have haff : HasFDerivAt T_x (r • ContinuousLinearMap.id ℝ _) Y := by
                simpa [T_x] using ((hasFDerivAt_id Y).const_smul r).const_add z₀.1
              have hp : HasFDerivAt (fun Z ↦ (T_x Z) i_last)
                  (r • (EuclideanSpace.proj i_last : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) Y :=
                ((EuclideanSpace.proj i_last :
                  EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp Y haff).congr_fderiv
                  (by ext w; simp)
              convert ((hp.const_mul q₀).const_mul r⁻¹).fderiv using 1
              ext w
              simp only [FunLike.coe_smul, Pi.smul_apply, EuclideanSpace.proj,
                PiLp.proj_apply, smul_eq_mul]
              field_simp [hr.ne']
          rw [hessianMatrix_apply, hfd, fderiv_const_apply]; simp
        have hsub_eq : (fun Y ↦ v Y S) =
            fun Y ↦ r⁻¹ * u (T_x Y) (T_t S) - r⁻¹ * (q₀ * (T_x Y) i_last) :=
          funext fun Y ↦ by dsimp only [v]; ring
        rw [hsub_eq, lsu_hessMat_sub hcd1 hcd2 i j, hlin0, sub_zero]
      have hop := rescale_op_halfBall (a := fun y s ↦ a y (u y s) (gradient (fun w ↦ u w s) y))
        hr hu_at
      dsimp only [a_v, b_v, F_v]
      rw [hΦ_pt X hX S hS, hdt_v]
      simp_rw [hhess_v]
      have hp := hpde _ (hT_sub_op X hX S hS).1 _ (hT_sub_op X hX S hS).2
      dsimp only [T_x, T_t] at hp ⊢
      rw [hp] at hop; linarith only [hop])
    (fun X hX S hS ↦ by
      rw [hv_grad X hX S hS]
      have hg := hgrad_bd _ (hT_sub_cl X hX S hS).1 _ (hT_sub_cl X hX S hS).2
      have htri := norm_sub_le (gradient (fun y ↦ u y (T_t S)) (T_x X)) (q₀ • e_l)
      rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.orthonormal_single.1 i_last, mul_one] at htri
      linarith only [htri, hg, hq₀_bd])
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · let X : EuclideanSpace ℝ (Fin n) := r⁻¹ • (z.1 - z₀.1)
    let S : ℝ := (z.2 - z₀.2) / r ^ 2
    have hX_cb : X ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
      rw [mem_closedBall_zero_iff]; dsimp only [X]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]
      have h1 : ‖z.1 - z₀.1‖ ≤ d / 4 := by simpa [mem_closedBall, dist_eq_norm] using hz.1
      dsimp only [r]; linarith only [h1]
    have hS_cb : S ∈ Icc (-1 / 4 : ℝ) 0 := by
      dsimp only [S]
      refine ⟨(le_div_iff₀ hr2).mpr ?_,
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.2.2) hr2.le⟩
      dsimp only [r]; nlinarith only [hz.2.1]
    have hTX : T_x X = z.1 := by
      dsimp only [T_x, X]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    have hTS : T_t S = z.2 := by
      dsimp only [T_t, S]; rw [mul_div_cancel₀ _ hr2.ne', add_sub_cancel]
    have h0_cb : (0 : EuclideanSpace ℝ (Fin n)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
      mem_closedBall_self (by norm_num)
    have hres := hint_res (X, S) ⟨hX_cb, hS_cb⟩ (0, 0) ⟨h0_cb, ⟨by norm_num, le_rfl⟩⟩
    rw [hv_grad X (closedBall_subset_ball (by norm_num) hX_cb) S
        ⟨by linarith only [hS_cb.1], hS_cb.2⟩,
      hv_grad 0 (mem_ball_self zero_lt_one) 0 ⟨by norm_num, le_rfl⟩, hTX, hTS] at hres
    have hT0 : T_x 0 = z₀.1 ∧ T_t 0 = z₀.2 := by simp [T_x, T_t]
    rw [hT0.1, hT0.2] at hres
    have hsub_eq : (gradient (fun y ↦ u y z.2) z.1 - q₀ • e_l) -
        (gradient (fun y ↦ u y z₀.2) z₀.1 - q₀ • e_l) =
        gradient (fun y ↦ u y z.2) z.1 - gradient (fun y ↦ u y z₀.2) z₀.1 := by abel
    rw [hsub_eq] at hres
    have hdist_eq : parabolicDist (X, S) (0, 0) = 2 * parabolicDist z z₀ / d := by
      rw [parabolicDist_def, parabolicDist_def]
      dsimp only [X, S]
      rw [sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        abs_div, abs_of_pos hr2, Real.sqrt_div (abs_nonneg _), Real.sqrt_sq hr.le]
      dsimp only [r]; field_simp [hd_pos.ne']
    rwa [hdist_eq] at hres
  · have hv0_sup : ∀ X ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        |v X 0| ≤ 6 * C₁ * d ^ β₁ := fun X hX ↦ by
      have hX1 : ‖X‖ ≤ 1 / 2 := by simpa [mem_closedBall_zero_iff] using hX
      have hTX_n : ‖T_x X‖ ≤ 3 / 4 := by
        have htri := norm_add_le z₀.1 (r • X)
        rw [norm_smul, Real.norm_of_nonneg hr.le] at htri
        nlinarith only [htri, hx₀_n, hr_le, hr, hX1]
      have hTX_l : (T_x X) i_last = d + r * X i_last := by dsimp only [T_x, d]; simp
      have hXi : |X i_last| ≤ 1 / 2 := (PiLp.norm_apply_le X i_last).trans hX1
      have hTX_nn : 0 ≤ (T_x X) i_last := by
        rw [hTX_l]; dsimp only [r]; nlinarith only [(abs_le.mp hXi).1, hd_pos]
      have hTX_le : (T_x X) i_last ≤ 3 / 2 * d := by
        rw [hTX_l]; dsimp only [r]; nlinarith only [(abs_le.mp hXi).2, hd_pos]
      have hdist_le : parabolicDist (T_x X, z₀.2) z₀_b ≤ 2 * d := by
        rw [parabolicDist_def]
        have hsub : T_x X - z₀_b.1 = d • e_l + r • X := by
          dsimp only [T_x, z₀_b, d, e_l]; abel
        have htri := norm_add_le (d • e_l) (r • X)
        rw [norm_smul, Real.norm_of_nonneg hd_pos.le, EuclideanSpace.orthonormal_single.1 i_last,
          mul_one, norm_smul, Real.norm_of_nonneg hr.le] at htri
        rw [hsub]; simp only [z₀_b, sub_self, abs_zero, Real.sqrt_zero, add_zero]
        dsimp only [r] at htri ⊢; nlinarith only [htri, hX1, hd_pos]
      have hq_b := hq₀_approx (T_x X) ⟨mem_closedBall_zero_iff.mpr hTX_n, hTX_nn⟩
        z₀.2 ⟨by linarith only [hz₀.2.1], le_rfl⟩
      have h2β : (2 : ℝ) ^ β₁ ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ₁_lt1.le
        simpa using this
      have hd_rpow : parabolicDist (T_x X, z₀.2) z₀_b ^ β₁ ≤ 2 * d ^ β₁ := by
        calc parabolicDist (T_x X, z₀.2) z₀_b ^ β₁
            ≤ (2 * d) ^ β₁ := Real.rpow_le_rpow (parabolicDist_nonneg _ _) hdist_le hβ₁_pos.le
          _ = (2 : ℝ) ^ β₁ * d ^ β₁ := Real.mul_rpow (by norm_num) hd_pos.le
          _ ≤ 2 * d ^ β₁ := mul_le_mul_of_nonneg_right h2β (Real.rpow_nonneg hd_pos.le β₁)
      dsimp only [v, T_t]; rw [mul_zero, add_zero, abs_mul, abs_of_pos (inv_pos.mpr hr)]
      rw [inv_mul_le_iff₀ hr]
      calc |u (T_x X) z₀.2 - q₀ * (T_x X) i_last|
          ≤ C₁ * parabolicDist (T_x X, z₀.2) z₀_b ^ β₁ * (T_x X) i_last := hq_b
        _ ≤ C₁ * (2 * d ^ β₁) * (3 / 2 * d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hd_rpow hC₁_nn) hTX_le hTX_nn (by positivity)
        _ = r * (6 * C₁ * d ^ β₁) := by dsimp only [r]; ring
    let h_int : ℝ := (1 / 2 : ℝ) * d ^ (β₁ / (1 + γ))
    have hh_pos : 0 < h_int := by positivity
    have hh_le : h_int ≤ 1 / 2 := by
      dsimp only [h_int]
      have h1 : d ^ (β₁ / (1 + γ)) ≤ 1 :=
        Real.rpow_le_one hd_pos.le (by linarith only [hd_le_qtr]) (by positivity)
      linarith only [h1]
    have hinterp := grad_norm_le_of_holder_and_sup (f := fun X ↦ v X 0)
      (A := 6 * C₁ * d ^ β₁) (B := C_γ) (γ := γ) (h := h_int) hCγ_nn hγ_pos hh_pos hh_le
      (fun X hX ↦ (contDiffAt_space_of_uncurry
        ((hv_cd (X, 0) ⟨closedBall_subset_ball (by norm_num) hX,
          ⟨by norm_num, le_rfl⟩⟩).of_le
          (by decide : (2 : WithTop ℕ∞) ≤ 3))).differentiableAt (by decide))
      hv0_sup
      (fun X hX ↦ by
        have h1 := hint_res (X, 0) ⟨hX, ⟨by norm_num, le_rfl⟩⟩
          (0, 0) ⟨mem_closedBall_self (by norm_num), ⟨by norm_num, le_rfl⟩⟩
        have hd_eq : parabolicDist (X, (0 : ℝ)) (0, 0) = ‖X‖ := by simp [parabolicDist_def]
        rwa [hd_eq] at h1)
    have hv0_grad : gradient (fun X ↦ v X 0) 0 =
        gradient (fun y ↦ u y z₀.2) z₀.1 - q₀ • e_l := by
      rw [hv_grad 0 (mem_ball_self zero_lt_one) 0 ⟨by norm_num, le_rfl⟩]
      simp [T_x, T_t]
    rw [hv0_grad] at hinterp
    have hterm1 : 2 * (6 * C₁ * d ^ β₁) / h_int = 24 * C₁ * d ^ (β₁ * γ / (1 + γ)) := by
      dsimp only [h_int]
      rw [show 2 * (6 * C₁ * d ^ β₁) / (1 / 2 * d ^ (β₁ / (1 + γ))) =
        24 * C₁ * (d ^ β₁ / d ^ (β₁ / (1 + γ))) by ring, ← Real.rpow_sub hd_pos]
      congr 2
      field_simp [(by positivity : (0 : ℝ) < 1 + γ).ne']; ring
    have hterm2 : C_γ * h_int ^ γ ≤ C_γ * d ^ (β₁ * γ / (1 + γ)) := by
      dsimp only [h_int]
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hd_pos.le _), ← Real.rpow_mul hd_pos.le]
      have hhalf_le : (1 / 2 : ℝ) ^ γ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hγ_pos.le
      have hexp : β₁ / (1 + γ) * γ = β₁ * γ / (1 + γ) := by ring
      rw [hexp]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) hhalf_le) hCγ_nn
    dsimp only [e_l] at hinterp ⊢
    linarith only [hinterp, hterm1, hterm2]

/-- **Half-space quasilinear gradient Hölder estimate**: for a `C³` solution on the open
half-cylinder `(ball 0 1 ∩ {0 < y_n}) ×ˢ Icc (-1) 0` continuous up to `{y_n = 0}` and vanishing
on `{y_n = 0}`, `∇_x u` satisfies a uniform parabolic Hölder bound on
`(closedBall 0 (1 / 4) ∩ {0 < y_n}) ×ˢ Icc (-1 / 16) 0` depending only on
`(n, lam, Lam, M₁, L_a, L_b, L_F, B₀)`. -/
theorem quasilinear_halfSpace_grad_holder (hn : 0 < n) {lam Lam M₁ L_a L_b L_F B₀ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM₁ : 0 ≤ M₁) (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (hLF : 0 ≤ L_F) (hB₀ : 0 ≤ B₀) :
    let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let Ω_half : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 ∩ {y | 0 < y i_last}
    let Ω_half_cl : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 ∩ {y | 0 ≤ y i_last}
    ∃ β C_β : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C_β ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
        {F u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        ContinuousOn (uncurry u) (Ω_half_cl ×ˢ Icc (-1 : ℝ) 0) →
        (∀ z ∈ Ω_half ×ˢ Icc (-1 : ℝ) 0, ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, x i_last = 0 →
          ∀ t ∈ Icc (-1 : ℝ) 0, u x t = 0) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
          IsUniformlyParabolicMatrix lam Lam (a x (u x t) (gradient (fun y ↦ u y t) x))) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ i j,
          DifferentiableAt ℝ
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              a q.1 q.2.1 q.2.2 i j) (x, u x t, gradient (fun y ↦ u y t) x)) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ i j,
          ‖fderiv ℝ
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              a q.1 q.2.1 q.2.2 i j) (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ L_a) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
          DifferentiableAt ℝ
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              b q.1 q.2.1 q.2.2) (x, u x t, gradient (fun y ↦ u y t) x)) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
          ‖fderiv ℝ
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
              b q.1 q.2.1 q.2.2) (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ L_b) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
          DifferentiableAt ℝ (fun y ↦ F y t) x) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
          ‖fderiv ℝ (fun y ↦ F y t) x‖ ≤ L_F) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
          deriv (u x) t =
            (∑ i, ∑ j, a x (u x t) (gradient (fun z ↦ u z t) x) i j *
              hessianMatrix (fun z ↦ u z t) x i j) +
            b x (u x t) (gradient (fun z ↦ u z t) x) + F x t) →
        (∀ x ∈ Ω_half, ∀ t ∈ Ioo (-1 : ℝ) 0,
          |b x (u x t) (gradient (fun z ↦ u z t) x) + F x t| ≤ B₀) →
        (∀ x ∈ Ω_half, ∀ t ∈ Icc (-1 : ℝ) 0,
          ‖gradient (fun y ↦ u y t) x‖ ≤ M₁) →
        ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) ∩ {y | 0 < y i_last}) ×ˢ
            Icc (-1 / 16 : ℝ) 0,
        ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) ∩ {y | 0 < y i_last}) ×ˢ
            Icc (-1 / 16 : ℝ) 0,
          ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ ≤
            C_β * parabolicDist z₁ z₂ ^ β := by
  intro i_last Ω_half Ω_half_cl
  obtain ⟨β₁, C₁, hβ₁_pos, hβ₁_lt1, hC₁_nn, hkrylov⟩ :=
    krylov_boundary_holder_slope (n := n) hn hlam hLam hM₁ hB₀
  obtain ⟨γ, C_γ, hγ_pos, hγ_lt1, hCγ_nn, hint⟩ :=
    quasilinear_interior_grad_holder (n := n) hn hlam hLam (M₁ := 2 * M₁)
      (L_a := L_a * (1 + M₁)) (L_b := L_b * (1 + M₁)) (L_F := L_F)
      (by positivity) (by positivity) (by positivity) hLF
  let β₂ : ℝ := β₁ * γ / (1 + γ)
  have hβ₂_pos : 0 < β₂ := by positivity
  have hβ₂_lt_β₁ : β₂ < β₁ := by
    dsimp only [β₂]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + γ)]
    nlinarith only [hβ₁_pos, hγ_pos]
  have hβ₂_lt1 : β₂ < 1 := hβ₂_lt_β₁.trans hβ₁_lt1
  let β : ℝ := γ * β₂ / (γ + β₂)
  have hβ_pos : 0 < β := by positivity
  have hβ_lt_β₂ : β < β₂ := by
    dsimp only [β]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < γ + β₂)]
    nlinarith only [hγ_pos, hβ₂_pos]
  have hβ_lt_β₁ : β < β₁ := hβ_lt_β₂.trans hβ₂_lt_β₁
  have hβ_lt1 : β < 1 := hβ_lt_β₂.trans hβ₂_lt1
  let C_b : ℝ := 24 * C₁ + C_γ
  have hCb_nn : 0 ≤ C_b := by positivity
  let C_int : ℝ := C_γ * (2 : ℝ) ^ γ
  let C_3 : ℝ := C_b * (5 / 4 : ℝ) ^ β₂ + 3 * C₁ + C_b
  let C_4 : ℝ := C_b * (5 : ℝ) ^ β₂ + 3 * C₁ + C_b * (4 : ℝ) ^ β₂
  let C_β : ℝ := max C_int (max C_3 C_4)
  refine ⟨β, C_β, hβ_pos, hβ_lt1, by positivity, ?_⟩
  intro a b F u hu_cont hu_cd hu_zero ha_parab ha_diff ha_bd hb_diff hb_bd hF_diff hF_bd
    hpde hRHS_bd hgrad_bd
  have hu_lin_bd : ∀ x ∈ Ω_half_cl, ∀ t ∈ Icc (-1 : ℝ) 0, |u x t| ≤ M₁ * x i_last := by
    intro x hx t ht
    have hx_nn : 0 ≤ x i_last := hx.2
    rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
    · rw [← hx0, hu_zero x hx.1 hx0.symm t ht, abs_zero, mul_zero]
    · let e_l : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i_last 1
      let x_b : EuclideanSpace ℝ (Fin n) := x - (x i_last) • e_l
      have hxb_l : x_b i_last = 0 := by dsimp only [x_b, e_l]; simp
      have hxb_norm_sq : ∀ s ∈ Icc (0 : ℝ) (x i_last), ‖x_b + s • e_l‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        fun s hs ↦ by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : k = i_last
        · subst hk
          have h1 : (x_b + s • e_l) i_last = s := by dsimp only [x_b, e_l]; simp
          rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
          exact pow_le_pow_left₀ hs.1 hs.2 2
        · have h1 : (x_b + s • e_l) k = x k := by
            dsimp only [x_b, e_l]; simp [hk]
          rw [h1]
      have hmem_cl : ∀ s ∈ Icc (0 : ℝ) (x i_last), x_b + s • e_l ∈ Ω_half_cl := fun s hs ↦ by
        have hx1 : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hx.1
        have hn_lt : ‖x_b + s • e_l‖ < 1 := by
          have hsq := hxb_norm_sq s hs
          nlinarith only [hsq, hx1, norm_nonneg (x_b + s • e_l), norm_nonneg x]
        refine ⟨mem_ball_zero_iff.mpr hn_lt, ?_⟩
        change 0 ≤ (x_b + s • e_l) i_last
        have : (x_b + s • e_l) i_last = s := by dsimp only [x_b, e_l]; simp
        rw [this]; exact hs.1
      have hmem_op : ∀ s ∈ Ioo (0 : ℝ) (x i_last), x_b + s • e_l ∈ Ω_half := fun s hs ↦
        ⟨(hmem_cl s ⟨hs.1.le, hs.2.le⟩).1, by
          change 0 < (x_b + s • e_l) i_last
          have : (x_b + s • e_l) i_last = s := by dsimp only [x_b, e_l]; simp
          rw [this]; exact hs.1⟩
      let g : ℝ → ℝ := fun s ↦ u (x_b + s • e_l) t
      have hg_cont : ContinuousOn g (Icc 0 (x i_last)) := by
        have hmap : Continuous (fun s : ℝ ↦ (x_b + s • e_l, t)) := by fun_prop
        exact hu_cont.comp hmap.continuousOn (fun s hs ↦ ⟨hmem_cl s hs, ht⟩)
      have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) (x i_last),
          HasDerivAt g (inner ℝ (gradient (fun y ↦ u y t) (x_b + s • e_l)) e_l) s := fun s hs ↦ by
        have hu_at := hu_cd (x_b + s • e_l, t) ⟨hmem_op s hs, ht⟩
        have hfd := ((contDiffAt_space_of_uncurry
          (hu_at.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3))).differentiableAt
          (by decide)).hasGradientAt.hasFDerivAt
        have hlin : HasDerivAt (fun τ : ℝ ↦ x_b + τ • e_l) e_l s := by
          simpa using ((hasDerivAt_id s).smul_const e_l).const_add x_b
        have hcomp := hfd.comp_hasDerivAt s hlin
        have hval : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (gradient (fun y ↦ u y t) (x_b + s • e_l))) e_l =
            inner ℝ (gradient (fun y ↦ u y t) (x_b + s • e_l)) e_l :=
          InnerProductSpace.toDual_apply_apply
        rw [hval] at hcomp
        exact hcomp
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun s ↦ inner ℝ (gradient (fun y ↦ u y t) (x_b + s • e_l)) e_l) hx_pos hg_cont hg_deriv
      have hg0 : g 0 = 0 := by
        have hx_b1 : x_b ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          have := (hmem_cl 0 ⟨le_rfl, hx_pos.le⟩).1; simpa using this
        simpa [g] using hu_zero x_b hx_b1 hxb_l t ht
      have hgx : g (x i_last) = u x t := by dsimp only [g, x_b]; rw [sub_add_cancel]
      rw [hg0, hgx, sub_zero, sub_zero] at hslope
      have habs : |inner ℝ (gradient (fun y ↦ u y t) (x_b + ξ • e_l)) e_l| ≤ M₁ := by
        have h1 := abs_real_inner_le_norm (gradient (fun y ↦ u y t) (x_b + ξ • e_l)) e_l
        have he : ‖e_l‖ = 1 := EuclideanSpace.orthonormal_single.1 i_last
        rw [he, mul_one] at h1
        exact h1.trans (hgrad_bd _ (hmem_op ξ hξ) t ht)
      rw [hslope, abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos] at habs
      exact habs
  let a_lin : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x)
  have hu_cd2 : ContDiffOn ℝ 2 (uncurry u) (Ω_half ×ˢ Ioo (-1 : ℝ) 0) := fun z hz ↦
    (hu_cd z ⟨hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩).of_le (by decide) |>.contDiffWithinAt
  obtain ⟨q, hq_abs, hq_approx, hq_hold⟩ := hkrylov ha_parab hu_cont hu_cd2 hu_lin_bd
    (fun x hx t ht ↦ by
      have h1 := hpde x hx t ht
      have heq : deriv (u x) t - ∑ i, ∑ j, a_lin x t i j * hessianMatrix (fun y ↦ u y t) x i j =
          b x (u x t) (gradient (fun z ↦ u z t) x) + F x t := by
        dsimp only [a_lin]; linarith only [h1]
      rw [heq]; exact hRHS_bd x hx t ht)
  let Q_qtr : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) ∩ {y | 0 < y i_last}) ×ˢ Icc (-1 / 16 : ℝ) 0
  let projBdy : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun z ↦ (z.1 - (z.1 i_last) • EuclideanSpace.single i_last 1, z.2)
  have hproj_mem : ∀ z ∈ Q_qtr,
      projBdy z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∩ {y | y i_last = 0}) ×ˢ
        Icc (-1 / 4 : ℝ) 0 := fun z hz ↦ by
    have hzn : ‖z.1‖ ≤ 1 / 4 := by simpa [mem_closedBall_zero_iff] using hz.1.1
    have hnorm_le : ‖(projBdy z).1‖ ≤ ‖z.1‖ := by
      have hsq : ‖(projBdy z).1‖ ^ 2 ≤ ‖z.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : k = i_last
        · subst hk; simp only [projBdy, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
            ↓reduceIte, smul_eq_mul, mul_one, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]; positivity
        · have : (projBdy z).1 k = z.1 k := by simp [projBdy, hk]
          rw [this]
      nlinarith only [hsq, norm_nonneg (projBdy z).1, norm_nonneg z.1]
    exact ⟨⟨mem_closedBall_zero_iff.mpr (by linarith only [hnorm_le, hzn]),
      by simp [projBdy]⟩, ⟨by linarith only [hz.2.1], hz.2.2⟩⟩
  have hrescaled : ∀ z₀ ∈ Q_qtr,
      (∀ z ∈ closedBall z₀.1 (z₀.1 i_last / 4) ×ˢ Icc (z₀.2 - (z₀.1 i_last / 4) ^ 2) z₀.2,
        ‖gradient (fun y ↦ u y z.2) z.1 - gradient (fun y ↦ u y z₀.2) z₀.1‖ ≤
          C_γ * (2 * parabolicDist z z₀ / z₀.1 i_last) ^ γ) ∧
      ‖gradient (fun y ↦ u y z₀.2) z₀.1 -
        q (projBdy z₀) • EuclideanSpace.single i_last 1‖ ≤ C_b * (z₀.1 i_last) ^ β₂ :=
    fun z₀ hz₀ ↦ halfSpace_point_rescaling hn hM₁ hLa hLb hLF hβ₁_pos hβ₁_lt1 hC₁_nn hγ_pos hCγ_nn
      hint hz₀ (hq_abs (projBdy z₀) (hproj_mem z₀ hz₀))
      (hq_approx (projBdy z₀) (hproj_mem z₀ hz₀)) hu_cd ha_parab ha_diff ha_bd hb_diff hb_bd
      hF_diff hF_bd hpde hgrad_bd
  have hpair : ∀ z₁ ∈ Q_qtr, ∀ z₂ ∈ Q_qtr, z₁.2 ≤ z₂.2 →
      ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ ≤
        C_β * parabolicDist z₁ z₂ ^ β := by
    intro z₁ hz₁ z₂ hz₂ htle
    let d_p : ℝ := parabolicDist z₁ z₂
    let d₁ : ℝ := z₁.1 i_last
    let d₂ : ℝ := z₂.1 i_last
    have hd_nn : 0 ≤ d_p := parabolicDist_nonneg z₁ z₂
    have hd₁_pos : 0 < d₁ := hz₁.1.2
    have hd₂_pos : 0 < d₂ := hz₂.1.2
    have hd_le1 : d_p ≤ 1 := by
      have hx1 : ‖z₁.1‖ ≤ 1 / 4 := by simpa [mem_closedBall_zero_iff] using hz₁.1.1
      have hx2 : ‖z₂.1‖ ≤ 1 / 4 := by simpa [mem_closedBall_zero_iff] using hz₂.1.1
      have h1 : ‖z₁.1 - z₂.1‖ ≤ 1 / 2 := (norm_sub_le z₁.1 z₂.1).trans (by linarith only [hx1, hx2])
      have h2 : |z₁.2 - z₂.2| ≤ 1 / 16 := abs_le.mpr
        ⟨by linarith only [hz₁.2.1, hz₂.2.2], by linarith only [hz₁.2.2, hz₂.2.1]⟩
      have h3 : Real.sqrt |z₁.2 - z₂.2| ≤ 1 / 4 := by
        have := Real.sqrt_le_sqrt h2
        rwa [show Real.sqrt (1 / 16 : ℝ) = 1 / 4 by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num] at this
      have hdef := parabolicDist_def z₁ z₂
      linarith only [hdef, h1, h3]
    have hproj_dist : parabolicDist (projBdy z₁) (projBdy z₂) ≤ d_p := by
      dsimp only [d_p]
      rw [parabolicDist_def, parabolicDist_def]
      have hsq : ‖(projBdy z₁).1 - (projBdy z₂).1‖ ^ 2 ≤ ‖z₁.1 - z₂.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : k = i_last
        · subst hk; simp only [projBdy, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
            ↓reduceIte, smul_eq_mul, mul_one, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]; positivity
        · have h1 : ((projBdy z₁).1 - (projBdy z₂).1) k = (z₁.1 - z₂.1) k := by
            simp [projBdy, hk]
          rw [h1]
      have h1 : ‖(projBdy z₁).1 - (projBdy z₂).1‖ ≤ ‖z₁.1 - z₂.1‖ := by
        nlinarith only [hsq, norm_nonneg ((projBdy z₁).1 - (projBdy z₂).1),
          norm_nonneg (z₁.1 - z₂.1)]
      have ht : (projBdy z₁).2 - (projBdy z₂).2 = z₁.2 - z₂.2 := rfl
      rw [ht]; linarith only [h1]
    have hbound_bdy : ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ ≤
        C_b * d₁ ^ β₂ + 3 * C₁ * d_p ^ β₁ + C_b * d₂ ^ β₂ := by
      let e_l : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i_last 1
      have h1 := (hrescaled z₁ hz₁).2
      have h2 := (hrescaled z₂ hz₂).2
      have hq12 := hq_hold (projBdy z₁) (hproj_mem z₁ hz₁) (projBdy z₂) (hproj_mem z₂ hz₂)
      have hqr : parabolicDist (projBdy z₁) (projBdy z₂) ^ β₁ ≤ d_p ^ β₁ :=
        Real.rpow_le_rpow (parabolicDist_nonneg _ _) hproj_dist hβ₁_pos.le
      have hsplit : gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1 =
          (gradient (fun y ↦ u y z₁.2) z₁.1 - q (projBdy z₁) • e_l) +
          ((q (projBdy z₁) - q (projBdy z₂)) • e_l) -
          (gradient (fun y ↦ u y z₂.2) z₂.1 - q (projBdy z₂) • e_l) := by
        rw [sub_smul]; abel
      rw [hsplit]
      have htri := (norm_sub_le
          ((gradient (fun y ↦ u y z₁.2) z₁.1 - q (projBdy z₁) • e_l) +
            (q (projBdy z₁) - q (projBdy z₂)) • e_l)
          (gradient (fun y ↦ u y z₂.2) z₂.1 - q (projBdy z₂) • e_l)).trans
        (add_le_add (norm_add_le
          (gradient (fun y ↦ u y z₁.2) z₁.1 - q (projBdy z₁) • e_l)
          ((q (projBdy z₁) - q (projBdy z₂)) • e_l)) le_rfl)
      rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.orthonormal_single.1 i_last, mul_one] at htri
      nlinarith only [htri, h1, h2, hq12, hqr, hC₁_nn]
    have hd₁_le : d₁ ≤ d₂ + d_p := by
      have h1 : |d₁ - d₂| ≤ ‖z₁.1 - z₂.1‖ := PiLp.norm_apply_le (z₁.1 - z₂.1) i_last
      have hdef := parabolicDist_def z₁ z₂
      linarith only [(abs_le.mp h1).2, hdef, Real.sqrt_nonneg |z₁.2 - z₂.2|]
    by_cases hd0 : d_p = 0
    · have hz_eq : z₁ = z₂ := by
        have hdef := parabolicDist_def z₁ z₂
        have hx : z₁.1 = z₂.1 := sub_eq_zero.mp (norm_le_zero_iff.mp
          (by linarith only [hdef, hd0, Real.sqrt_nonneg |z₁.2 - z₂.2|]))
        have ht : z₁.2 = z₂.2 := by
          have h1 : Real.sqrt |z₁.2 - z₂.2| ≤ 0 := by
            linarith only [hdef, hd0, norm_nonneg (z₁.1 - z₂.1)]
          have h2 : |z₁.2 - z₂.2| = 0 := by
            have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
            rw [Real.sq_sqrt (abs_nonneg _), zero_pow two_ne_zero] at this
            exact le_antisymm this (abs_nonneg _)
          exact sub_eq_zero.mp (abs_eq_zero.mp h2)
        exact Prod.ext hx ht
      rw [hz_eq, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (parabolicDist_nonneg z₂ z₂) β)
    · have hd_pos : 0 < d_p := lt_of_le_of_ne hd_nn (Ne.symm hd0)
      have hdp_β₁ : d_p ^ β₁ ≤ d_p ^ β :=
        Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 hβ_lt_β₁.le
      have hdp_β₂ : d_p ^ β₂ ≤ d_p ^ β :=
        Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 hβ_lt_β₂.le
      by_cases hclose : d_p ≤ d₂ / 4
      · let p : ℝ := γ / (γ + β₂)
        by_cases hregime : d_p ^ p ≤ d₂
        · have hz1_in : z₁ ∈ closedBall z₂.1 (d₂ / 4) ×ˢ Icc (z₂.2 - (d₂ / 4) ^ 2) z₂.2 := by
            have hdef := parabolicDist_def z₁ z₂
            refine ⟨mem_closedBall.mpr (by
              rw [dist_eq_norm]; linarith only [hdef, hclose, Real.sqrt_nonneg |z₁.2 - z₂.2|]),
              ⟨?_, htle⟩⟩
            have hsq_le : Real.sqrt |z₁.2 - z₂.2| ≤ d₂ / 4 := by
              linarith only [hdef, hclose, norm_nonneg (z₁.1 - z₂.1)]
            have habs : |z₁.2 - z₂.2| ≤ (d₂ / 4) ^ 2 := by
              have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
              rwa [Real.sq_sqrt (abs_nonneg _)] at this
            rw [abs_of_nonpos (sub_nonpos.mpr htle)] at habs
            linarith only [habs]
          have hloc := (hrescaled z₂ hz₂).1 z₁ hz1_in
          have hratio : d_p / d₂ ≤ d_p ^ (1 - p) := by
            calc d_p / d₂ ≤ d_p / d_p ^ p :=
                  div_le_div_of_nonneg_left hd_nn (Real.rpow_pos_of_pos hd_pos p) hregime
              _ = d_p ^ (1 : ℝ) / d_p ^ p := by rw [Real.rpow_one]
              _ = d_p ^ (1 - p) := (Real.rpow_sub hd_pos 1 p).symm
          have hrpow : (2 * d_p / d₂) ^ γ ≤ (2 : ℝ) ^ γ * d_p ^ β := by
            rw [mul_div_assoc, Real.mul_rpow (by norm_num) (div_nonneg hd_nn hd₂_pos.le)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (d_p / d₂) ^ γ ≤ (d_p ^ (1 - p)) ^ γ :=
                  Real.rpow_le_rpow (div_nonneg hd_nn hd₂_pos.le) hratio hγ_pos.le
              _ = d_p ^ ((1 - p) * γ) := (Real.rpow_mul hd_nn (1 - p) γ).symm
              _ = d_p ^ β := by
                  congr 1; dsimp only [p, β]
                  field_simp [(by positivity : (0 : ℝ) < γ + β₂).ne']; ring
          calc ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖
              ≤ C_γ * (2 * d_p / d₂) ^ γ := hloc
            _ ≤ C_γ * ((2 : ℝ) ^ γ * d_p ^ β) := mul_le_mul_of_nonneg_left hrpow hCγ_nn
            _ = C_int * d_p ^ β := by dsimp only [C_int]; ring
            _ ≤ C_β * d_p ^ β :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_nn β)
        · have hd₂_lt : d₂ ≤ d_p ^ p := le_of_not_ge hregime
          have hd₂_rpow : d₂ ^ β₂ ≤ d_p ^ β := by
            calc d₂ ^ β₂ ≤ (d_p ^ p) ^ β₂ := Real.rpow_le_rpow hd₂_pos.le hd₂_lt hβ₂_pos.le
              _ = d_p ^ (p * β₂) := (Real.rpow_mul hd_nn p β₂).symm
              _ = d_p ^ β := by congr 1; dsimp only [p, β]; ring
          have hd₁_rpow : d₁ ^ β₂ ≤ (5 / 4 : ℝ) ^ β₂ * d_p ^ β := by
            calc d₁ ^ β₂ ≤ (5 / 4 * d₂) ^ β₂ :=
                  Real.rpow_le_rpow hd₁_pos.le (by linarith only [hd₁_le, hclose]) hβ₂_pos.le
              _ = (5 / 4 : ℝ) ^ β₂ * d₂ ^ β₂ := Real.mul_rpow (by norm_num) hd₂_pos.le
              _ ≤ (5 / 4 : ℝ) ^ β₂ * d_p ^ β :=
                  mul_le_mul_of_nonneg_left hd₂_rpow (by positivity)
          have hC3_le : C_3 ≤ C_β := (le_max_left C_3 C_4).trans (le_max_right C_int _)
          calc ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖
              ≤ C_b * d₁ ^ β₂ + 3 * C₁ * d_p ^ β₁ + C_b * d₂ ^ β₂ := hbound_bdy
            _ ≤ C_b * ((5 / 4 : ℝ) ^ β₂ * d_p ^ β) + 3 * C₁ * d_p ^ β + C_b * d_p ^ β := by
                nlinarith only [hd₁_rpow, hdp_β₁, hd₂_rpow, hCb_nn, hC₁_nn]
            _ = C_3 * d_p ^ β := by dsimp only [C_3]; ring
            _ ≤ C_β * d_p ^ β := mul_le_mul_of_nonneg_right hC3_le (Real.rpow_nonneg hd_nn β)
      · have hd₂_lt : d₂ ≤ 4 * d_p := by linarith only [lt_of_not_ge hclose]
        have hd₁_lt : d₁ ≤ 5 * d_p := by linarith only [hd₁_le, hd₂_lt]
        have hd₁_rpow : d₁ ^ β₂ ≤ (5 : ℝ) ^ β₂ * d_p ^ β := by
          calc d₁ ^ β₂ ≤ (5 * d_p) ^ β₂ := Real.rpow_le_rpow hd₁_pos.le hd₁_lt hβ₂_pos.le
            _ = (5 : ℝ) ^ β₂ * d_p ^ β₂ := Real.mul_rpow (by norm_num) hd_nn
            _ ≤ (5 : ℝ) ^ β₂ * d_p ^ β := mul_le_mul_of_nonneg_left hdp_β₂ (by positivity)
        have hd₂_rpow : d₂ ^ β₂ ≤ (4 : ℝ) ^ β₂ * d_p ^ β := by
          calc d₂ ^ β₂ ≤ (4 * d_p) ^ β₂ := Real.rpow_le_rpow hd₂_pos.le hd₂_lt hβ₂_pos.le
            _ = (4 : ℝ) ^ β₂ * d_p ^ β₂ := Real.mul_rpow (by norm_num) hd_nn
            _ ≤ (4 : ℝ) ^ β₂ * d_p ^ β := mul_le_mul_of_nonneg_left hdp_β₂ (by positivity)
        have hC4_le : C_4 ≤ C_β := (le_max_right C_3 C_4).trans (le_max_right C_int _)
        calc ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖
            ≤ C_b * d₁ ^ β₂ + 3 * C₁ * d_p ^ β₁ + C_b * d₂ ^ β₂ := hbound_bdy
          _ ≤ C_b * ((5 : ℝ) ^ β₂ * d_p ^ β) + 3 * C₁ * d_p ^ β +
                C_b * ((4 : ℝ) ^ β₂ * d_p ^ β) := by
              nlinarith only [hd₁_rpow, hdp_β₁, hd₂_rpow, hCb_nn, hC₁_nn]
          _ = C_4 * d_p ^ β := by dsimp only [C_4]; ring
          _ ≤ C_β * d_p ^ β := mul_le_mul_of_nonneg_right hC4_le (Real.rpow_nonneg hd_nn β)
  intro z₁ hz₁ z₂ hz₂
  by_cases htle : z₁.2 ≤ z₂.2
  · exact hpair z₁ hz₁ z₂ hz₂ htle
  · rw [norm_sub_rev, parabolicDist_comm]
    exact hpair z₂ hz₂ z₁ hz₁ (le_of_not_ge htle)

end HalfSpaceGradHolder

end TauCeti.PDE

end
