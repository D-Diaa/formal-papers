module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SubharmonicMollifier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Laplacian Nonnegativity and Mass Bound for Mollified Subharmonic Functions

Proves `vLap u η a x y ≥ 0` on `[0, 1] × [-(5/4) a, (5/4) a]` using a 4-point symmetric 1D
fundamental-theorem-of-calculus identity (avoiding mixed partial derivatives), and derives the
total Laplacian mass bound `∫_{-a}^a ∫_0^1 Δv(s, t) ds dt ≤ 128 M / a` via a `C²` cutoff.
-/

open MeasureTheory Set Filter Topology

namespace Dynamics

public section

private lemma second_symm_diff_eq {g g' g'' : ℝ → ℝ}
    (hg1 : ∀ s, HasDerivAt g (g' s) s) (hg2 : ∀ s, HasDerivAt g' (g'' s) s)
    (hg'' : Continuous g'') (x₀ h : ℝ) :
    g (x₀ + h) + g (x₀ - h) - 2 * g x₀ =
      h ^ 2 * ∫ τ in (0 : ℝ)..1, (1 - τ) * (g'' (x₀ + τ * h) + g'' (x₀ - τ * h)) := by
  let H : ℝ → ℝ := fun τ ↦
    (1 - τ) * h * (g' (x₀ + τ * h) - g' (x₀ - τ * h)) + g (x₀ + τ * h) + g (x₀ - τ * h)
  have hH : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt H (h ^ 2 * ((1 - τ) * (g'' (x₀ + τ * h) + g'' (x₀ - τ * h)))) τ := by
    intro τ _
    have hp : HasDerivAt (fun τ ↦ x₀ + τ * h) h τ :=
      (((hasDerivAt_id τ).mul_const h).const_add x₀).congr_deriv (by ring)
    have hm : HasDerivAt (fun τ ↦ x₀ - τ * h) (-h) τ :=
      (((hasDerivAt_id τ).mul_const h).const_sub x₀).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun τ ↦ (1 - τ) * h) (-h) τ :=
      (((hasDerivAt_id τ).const_sub (1 : ℝ)).mul_const h).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun τ ↦ g' (x₀ + τ * h) - g' (x₀ - τ * h))
        (g'' (x₀ + τ * h) * h - g'' (x₀ - τ * h) * (-h)) τ :=
      ((hg2 _).comp τ hp).sub ((hg2 _).comp τ hm)
    have hgp : HasDerivAt (fun τ ↦ g (x₀ + τ * h)) (g' (x₀ + τ * h) * h) τ := (hg1 _).comp τ hp
    have hgm : HasDerivAt (fun τ ↦ g (x₀ - τ * h)) (g' (x₀ - τ * h) * (-h)) τ := (hg1 _).comp τ hm
    exact (((hd1.mul hd2).add hgp).add hgm).congr_deriv (by ring)
  have hint : Continuous (fun τ ↦ (1 - τ) * (g'' (x₀ + τ * h) + g'' (x₀ - τ * h))) :=
    (continuous_const.sub continuous_id).mul
      ((hg''.comp (continuous_const.add (continuous_id.mul continuous_const))).add
        (hg''.comp (continuous_const.sub (continuous_id.mul continuous_const))))
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hH
      ((continuous_const.mul hint).intervalIntegrable _ _)]
  dsimp only [H]
  simp only [sub_self, zero_mul, one_mul, add_zero, sub_zero]
  ring

private lemma integral_cos_sq_two_pi : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ ^ 2 = Real.pi := by
  let F : ℝ → ℝ := fun θ ↦ θ / 2 + Real.sin (2 * θ) / 4
  have hF : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (Real.cos θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ ↦ θ / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun θ ↦ Real.sin (2 * θ) / 4) (Real.cos (2 * θ) / 2) θ := by
      have ha : HasDerivAt (fun θ ↦ 2 * θ) 2 θ :=
        ((hasDerivAt_id θ).const_mul 2).congr_deriv (by ring)
      exact (((Real.hasDerivAt_sin (2 * θ)).comp θ ha).div_const 4).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by rw [Real.cos_two_mul]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((Real.continuous_cos.pow 2).intervalIntegrable _ _)]
  dsimp only [F]
  have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 4
  rw [hsin, mul_zero, Real.sin_zero]; ring

private lemma integral_sin_sq_two_pi : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin θ ^ 2 = Real.pi := by
  have hsum : ∫ θ in (0 : ℝ)..2 * Real.pi, (Real.cos θ ^ 2 + Real.sin θ ^ 2) = 2 * Real.pi := by
    simp_rw [Real.cos_sq_add_sin_sq]; simp
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ Real.sin θ ^ 2).intervalIntegrable _ _),
    integral_cos_sq_two_pi] at hsum
  linarith

lemma vLap_nonneg {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a r₀ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hηa : η ≤ a / 8) (hr₀ : 0 < r₀)
    (hsub : ∀ x y, |y| ≤ (3 / 2 : ℝ) * a → ∀ r ∈ Ioo 0 r₀,
      u x y ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        u (x + r * Real.cos θ) (y + r * Real.sin θ))
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hy₀ : |y₀| ≤ (5 / 4 : ℝ) * a) :
    0 ≤ vLap u η a x₀ y₀ := by
  have ha : 0 < a := by linarith
  obtain ⟨hvC, _, hvXXC, _, hvYYC⟩ := continuous_vFixed_family hu η a
  by_contra hneg
  push Not at hneg
  set ε : ℝ := -(vLap u η a x₀ y₀) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ1, hδ1, hcloseXX⟩ := Metric.continuousAt_iff.mp
    (hvXXC.continuousAt (x := (x₀, y₀))) ε hε
  obtain ⟨δ2, hδ2, hcloseYY⟩ := Metric.continuousAt_iff.mp
    (hvYYC.continuousAt (x := (x₀, y₀))) ε hε
  set r : ℝ := min (min (r₀ / 2) (min (δ1 / 2) (δ2 / 2))) (min (1 / 2) (a / 16))
  have hr_pos : 0 < r := by
    dsimp [r]; positivity
  have hr_lt_r0 : r < r₀ := by
    have : r ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hr_lt_d1 : r < δ1 := by
    have : r ≤ δ1 / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hr_lt_d2 : r < δ2 := by
    have : r ≤ δ2 / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hr_half : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_a16 : r ≤ a / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have h4pt : ∀ h k : ℝ, |h| ≤ r → |k| ≤ r →
      vFixed u η a (x₀ + h) (y₀ + k) + vFixed u η a (x₀ - h) (y₀ + k) +
      vFixed u η a (x₀ + h) (y₀ - k) + vFixed u η a (x₀ - h) (y₀ - k) -
        4 * vFixed u η a x₀ y₀ ≤
      2 * h ^ 2 * (vFixedXX u η a x₀ y₀ + ε) + 2 * k ^ 2 * (vFixedYY u η a x₀ y₀ + ε) := by
    intro h k hh hk
    have h1 := second_symm_diff_eq (fun s ↦ hasDerivAt_vFixed_x hu hM hnn hle hη ha s (y₀ + k))
      (fun s ↦ hasDerivAt_vFixedX_x hu hM hnn hle hη ha s (y₀ + k))
      (hvXXC.comp (continuous_id.prodMk continuous_const)) x₀ h
    have h2 := second_symm_diff_eq (fun s ↦ hasDerivAt_vFixed_x hu hM hnn hle hη ha s (y₀ - k))
      (fun s ↦ hasDerivAt_vFixedX_x hu hM hnn hle hη ha s (y₀ - k))
      (hvXXC.comp (continuous_id.prodMk continuous_const)) x₀ h
    have h3 := second_symm_diff_eq (fun t ↦ hasDerivAt_vFixed_y hu hM hnn hle hη ha x₀ t)
      (fun t ↦ hasDerivAt_vFixedY_y hu hM hnn hle hη ha x₀ t)
      (hvYYC.comp (continuous_const.prodMk continuous_id)) y₀ k
    have hxx_bnd : ∀ s t : ℝ, |s| ≤ r → |t| ≤ r →
        vFixedXX u η a (x₀ + s) (y₀ + t) ≤ vFixedXX u η a x₀ y₀ + ε := by
      intro s t hs ht
      have hd : dist (x₀ + s, y₀ + t) (x₀, y₀) < δ1 := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [add_sub_cancel_left]
        exact max_lt (lt_of_le_of_lt hs hr_lt_d1) (lt_of_le_of_lt ht hr_lt_d1)
      have hc := hcloseXX hd
      rw [Real.dist_eq] at hc
      dsimp only [Function.uncurry] at hc
      linarith [(abs_lt.mp hc).2]
    have hyy_bnd : ∀ t : ℝ, |t| ≤ r →
        vFixedYY u η a x₀ (y₀ + t) ≤ vFixedYY u η a x₀ y₀ + ε := by
      intro t ht
      have hd : dist (x₀, y₀ + t) (x₀, y₀) < δ2 := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        simp only [add_sub_cancel_left]
        exact max_lt hδ2 (lt_of_le_of_lt ht hr_lt_d2)
      have hc := hcloseYY hd
      rw [Real.dist_eq] at hc
      dsimp only [Function.uncurry] at hc
      linarith [(abs_lt.mp hc).2]
    have hint01 : ∫ τ in (0 : ℝ)..1, (1 - τ) = 1 / 2 := by
      let F : ℝ → ℝ := fun τ ↦ τ - τ ^ 2 / 2
      have hF : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt F (1 - τ) τ := fun τ _ ↦
        ((hasDerivAt_id τ).sub ((hasDerivAt_pow 2 τ).div_const 2)).congr_deriv
          (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
      dsimp only [F]; norm_num
    have hI_bound : ∀ (t : ℝ), |t| ≤ r →
        ∫ τ in (0 : ℝ)..1, (1 - τ) *
          (vFixedXX u η a (x₀ + τ * h) (y₀ + t) + vFixedXX u η a (x₀ - τ * h) (y₀ + t)) ≤
        vFixedXX u η a x₀ y₀ + ε := by
      intro t ht
      have hc : Continuous (fun τ ↦ (1 - τ) *
          (vFixedXX u η a (x₀ + τ * h) (y₀ + t) + vFixedXX u η a (x₀ - τ * h) (y₀ + t))) :=
        (continuous_const.sub continuous_id).mul
          ((hvXXC.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
              continuous_const)).add
            (hvXXC.comp ((continuous_const.sub (continuous_id.mul continuous_const)).prodMk
              continuous_const)))
      calc ∫ τ in (0 : ℝ)..1, (1 - τ) *
            (vFixedXX u η a (x₀ + τ * h) (y₀ + t) + vFixedXX u η a (x₀ - τ * h) (y₀ + t))
          ≤ ∫ τ in (0 : ℝ)..1, (1 - τ) * (2 * (vFixedXX u η a x₀ y₀ + ε)) := by
            refine intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
              (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _)
              fun τ hτ ↦ mul_le_mul_of_nonneg_left ?_ (by linarith [hτ.2])
            have hτh : |τ * h| ≤ r := by
              rw [abs_mul, abs_of_nonneg hτ.1]
              exact (mul_le_of_le_one_left (abs_nonneg h) hτ.2).trans hh
            have ha1 := hxx_bnd (τ * h) t hτh ht
            have ha2 := hxx_bnd (-(τ * h)) t (by rwa [abs_neg]) ht
            rw [← sub_eq_add_neg] at ha2
            linarith
        _ = vFixedXX u η a x₀ y₀ + ε := by
            rw [intervalIntegral.integral_mul_const, hint01]; ring
    have hJ_bound :
        ∫ τ in (0 : ℝ)..1, (1 - τ) *
          (vFixedYY u η a x₀ (y₀ + τ * k) + vFixedYY u η a x₀ (y₀ - τ * k)) ≤
        vFixedYY u η a x₀ y₀ + ε := by
      have hc : Continuous (fun τ ↦ (1 - τ) *
          (vFixedYY u η a x₀ (y₀ + τ * k) + vFixedYY u η a x₀ (y₀ - τ * k))) :=
        (continuous_const.sub continuous_id).mul
          ((hvYYC.comp (continuous_const.prodMk
              (continuous_const.add (continuous_id.mul continuous_const)))).add
            (hvYYC.comp (continuous_const.prodMk
              (continuous_const.sub (continuous_id.mul continuous_const)))))
      calc ∫ τ in (0 : ℝ)..1, (1 - τ) *
            (vFixedYY u η a x₀ (y₀ + τ * k) + vFixedYY u η a x₀ (y₀ - τ * k))
          ≤ ∫ τ in (0 : ℝ)..1, (1 - τ) * (2 * (vFixedYY u η a x₀ y₀ + ε)) := by
            refine intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
              (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _)
              fun τ hτ ↦ mul_le_mul_of_nonneg_left ?_ (by linarith [hτ.2])
            have hτk : |τ * k| ≤ r := by
              rw [abs_mul, abs_of_nonneg hτ.1]
              exact (mul_le_of_le_one_left (abs_nonneg k) hτ.2).trans hk
            have hb1 := hyy_bnd (τ * k) hτk
            have hb2 := hyy_bnd (-(τ * k)) (by rwa [abs_neg])
            rw [← sub_eq_add_neg] at hb2
            linarith
        _ = vFixedYY u η a x₀ y₀ + ε := by
            rw [intervalIntegral.integral_mul_const, hint01]; ring
    have hb1 := mul_le_mul_of_nonneg_left (hI_bound k hk) (sq_nonneg h)
    have hb2 := mul_le_mul_of_nonneg_left (hI_bound (-k) (by rwa [abs_neg])) (sq_nonneg h)
    rw [← sub_eq_add_neg] at hb2
    have hb3 := mul_le_mul_of_nonneg_left hJ_bound (sq_nonneg k)
    linarith
  let Fθ : ℝ → ℝ := fun θ ↦ vFixed u η a (x₀ + r * Real.cos θ) (y₀ + r * Real.sin θ)
  have hFθ_cont : Continuous Fθ :=
    hvC.comp ((continuous_const.add (continuous_const.mul Real.continuous_cos)).prodMk
      (continuous_const.add (continuous_const.mul Real.continuous_sin)))
  have hFθ_per : Function.Periodic Fθ (2 * Real.pi) := fun θ ↦ by
    dsimp only [Fθ]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hI_symm : ∫ θ in (0 : ℝ)..2 * Real.pi,
      (vFixed u η a (x₀ + r * Real.cos θ) (y₀ + r * Real.sin θ) +
       vFixed u η a (x₀ - r * Real.cos θ) (y₀ + r * Real.sin θ) +
       vFixed u η a (x₀ + r * Real.cos θ) (y₀ - r * Real.sin θ) +
       vFixed u η a (x₀ - r * Real.cos θ) (y₀ - r * Real.sin θ)) =
      4 * ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ := by
    have hshift : ∀ c, ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ (θ + c) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ :=
      fun c ↦ by
        have hp := hFθ_per.intervalIntegral_add_eq c 0
        rw [zero_add] at hp
        rw [intervalIntegral.integral_comp_add_right (f := Fθ) c (a := (0 : ℝ)) (b := 2 * Real.pi),
          zero_add, add_comm (2 * Real.pi) c]
        exact hp
    have hrefl : ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ (2 * Real.pi - θ) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ := by
      simp [intervalIntegral.integral_comp_sub_left]
    have h1 : ∫ θ in (0 : ℝ)..2 * Real.pi,
        vFixed u η a (x₀ - r * Real.cos θ) (y₀ + r * Real.sin θ) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ := by
      calc ∫ θ in (0 : ℝ)..2 * Real.pi,
              vFixed u η a (x₀ - r * Real.cos θ) (y₀ + r * Real.sin θ)
          = ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ (Real.pi - θ) :=
            intervalIntegral.integral_congr fun θ _ ↦ by
              dsimp only [Fθ]; rw [Real.cos_pi_sub, Real.sin_pi_sub]; ring_nf
        _ = ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ (2 * Real.pi - (θ + Real.pi)) :=
            intervalIntegral.integral_congr fun θ _ ↦ by
              dsimp only [Fθ]
              rw [show 2 * Real.pi - (θ + Real.pi) = Real.pi - θ by ring]
        _ = ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ (θ + Real.pi) := by
            have hc := intervalIntegral.integral_comp_sub_left
              (f := fun s ↦ Fθ (s + Real.pi)) (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
            simp only [sub_self, sub_zero] at hc
            rw [← hc]
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            have hper := hFθ_per (2 * Real.pi - (θ + Real.pi))
            rw [show 2 * Real.pi - (θ + Real.pi) + 2 * Real.pi = 2 * Real.pi - θ + Real.pi by ring]
              at hper
            exact hper.symm
        _ = ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ := hshift Real.pi
    have h2 : ∫ θ in (0 : ℝ)..2 * Real.pi,
        vFixed u η a (x₀ + r * Real.cos θ) (y₀ - r * Real.sin θ) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ := by
      calc ∫ θ in (0 : ℝ)..2 * Real.pi,
              vFixed u η a (x₀ + r * Real.cos θ) (y₀ - r * Real.sin θ)
          = ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ (2 * Real.pi - θ) :=
            intervalIntegral.integral_congr fun θ _ ↦ by
              dsimp only [Fθ]; rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]; ring_nf
        _ = ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ := hrefl
    have h3 : ∫ θ in (0 : ℝ)..2 * Real.pi,
        vFixed u η a (x₀ - r * Real.cos θ) (y₀ - r * Real.sin θ) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ := by
      calc ∫ θ in (0 : ℝ)..2 * Real.pi,
              vFixed u η a (x₀ - r * Real.cos θ) (y₀ - r * Real.sin θ)
          = ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ (θ + Real.pi) :=
            intervalIntegral.integral_congr fun θ _ ↦ by
              dsimp only [Fθ]; rw [Real.cos_add_pi, Real.sin_add_pi]; ring_nf
        _ = ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ := hshift Real.pi
    have hc1 : Continuous (fun θ ↦ vFixed u η a (x₀ - r * Real.cos θ) (y₀ + r * Real.sin θ)) :=
      hvC.comp ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).prodMk
        (continuous_const.add (continuous_const.mul Real.continuous_sin)))
    have hc2 : Continuous (fun θ ↦ vFixed u η a (x₀ + r * Real.cos θ) (y₀ - r * Real.sin θ)) :=
      hvC.comp ((continuous_const.add (continuous_const.mul Real.continuous_cos)).prodMk
        (continuous_const.sub (continuous_const.mul Real.continuous_sin)))
    have hc3 : Continuous (fun θ ↦ vFixed u η a (x₀ - r * Real.cos θ) (y₀ - r * Real.sin θ)) :=
      hvC.comp ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).prodMk
        (continuous_const.sub (continuous_const.mul Real.continuous_sin)))
    have hc01 : Continuous (fun θ ↦ Fθ θ +
        vFixed u η a (x₀ - r * Real.cos θ) (y₀ + r * Real.sin θ)) := hFθ_cont.add hc1
    have hc012 : Continuous (fun θ ↦ Fθ θ +
        vFixed u η a (x₀ - r * Real.cos θ) (y₀ + r * Real.sin θ) +
        vFixed u η a (x₀ + r * Real.cos θ) (y₀ - r * Real.sin θ)) := hc01.add hc2
    change ∫ θ in (0 : ℝ)..2 * Real.pi,
        (Fθ θ + vFixed u η a (x₀ - r * Real.cos θ) (y₀ + r * Real.sin θ) +
         vFixed u η a (x₀ + r * Real.cos θ) (y₀ - r * Real.sin θ) +
         vFixed u η a (x₀ - r * Real.cos θ) (y₀ - r * Real.sin θ)) =
      4 * ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ
    rw [intervalIntegral.integral_add (hc012.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
        intervalIntegral.integral_add (hc01.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_add
          (hFθ_cont.intervalIntegrable _ _) (hc1.intervalIntegrable _ _),
        h1, h2, h3]
    ring
  have hsub_v : 0 ≤ 4 * (∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ) -
      4 * (2 * Real.pi * vFixed u η a x₀ y₀) := by
    have hms := mollify2D_subharmonic hu hη hηa hr₀ hsub (x₀ := x₀) hy₀ ⟨hr_pos, hr_lt_r0⟩
    have h0eq : mollify2D u η x₀ y₀ = vFixed u η a x₀ y₀ :=
      mollify2D_eq_fixed hu hη hη1 hηa ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
        (hy₀.trans (by linarith))
    have hθeq : ∫ θ in (0 : ℝ)..2 * Real.pi,
        mollify2D u η (x₀ + r * Real.cos θ) (y₀ + r * Real.sin θ) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hrc : |r * Real.cos θ| ≤ r := by
        rw [abs_mul, abs_of_pos hr_pos]
        exact mul_le_of_le_one_right hr_pos.le (Real.abs_cos_le_one θ)
      have hrs : |r * Real.sin θ| ≤ r := by
        rw [abs_mul, abs_of_pos hr_pos]
        exact mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one θ)
      have hrcb := abs_le.mp hrc
      refine mollify2D_eq_fixed hu hη hη1 hηa
        ⟨by linarith [hx₀.1, hrcb.1, hr_half], by linarith [hx₀.2, hrcb.2, hr_half]⟩ ?_
      calc |y₀ + r * Real.sin θ| ≤ |y₀| + |r * Real.sin θ| := abs_add_le _ _
        _ ≤ (5 / 4 : ℝ) * a + a / 16 := by linarith
        _ ≤ (11 / 8 : ℝ) * a := by linarith
    rw [h0eq, hθeq] at hms
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hmul := mul_le_mul_of_nonneg_left hms h2pi_pos.le
    rw [mul_inv_cancel_left₀ h2pi_pos.ne'] at hmul
    linarith
  have hupper : 4 * (∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ) -
      4 * (2 * Real.pi * vFixed u η a x₀ y₀) ≤ -4 * Real.pi * r ^ 2 * ε := by
    have hLHS_eq : 4 * (∫ θ in (0 : ℝ)..2 * Real.pi, Fθ θ) -
        4 * (2 * Real.pi * vFixed u η a x₀ y₀) =
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (vFixed u η a (x₀ + r * Real.cos θ) (y₀ + r * Real.sin θ) +
           vFixed u η a (x₀ - r * Real.cos θ) (y₀ + r * Real.sin θ) +
           vFixed u η a (x₀ + r * Real.cos θ) (y₀ - r * Real.sin θ) +
           vFixed u η a (x₀ - r * Real.cos θ) (y₀ - r * Real.sin θ) -
             4 * vFixed u η a x₀ y₀) := by
      rw [intervalIntegral.integral_sub ?_ intervalIntegrable_const, hI_symm]
      · simp
      · exact ((((hvC.comp ((continuous_const.add (continuous_const.mul Real.continuous_cos)).prodMk
            (continuous_const.add (continuous_const.mul Real.continuous_sin)))).add
          (hvC.comp ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).prodMk
            (continuous_const.add (continuous_const.mul Real.continuous_sin))))).add
          (hvC.comp ((continuous_const.add (continuous_const.mul Real.continuous_cos)).prodMk
            (continuous_const.sub (continuous_const.mul Real.continuous_sin))))).add
          (hvC.comp ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).prodMk
            (continuous_const.sub (continuous_const.mul Real.continuous_sin))))).intervalIntegrable
            _ _
    rw [hLHS_eq]
    have hcont_L : Continuous (fun θ ↦
        vFixed u η a (x₀ + r * Real.cos θ) (y₀ + r * Real.sin θ) +
        vFixed u η a (x₀ - r * Real.cos θ) (y₀ + r * Real.sin θ) +
        vFixed u η a (x₀ + r * Real.cos θ) (y₀ - r * Real.sin θ) +
        vFixed u η a (x₀ - r * Real.cos θ) (y₀ - r * Real.sin θ) -
          4 * vFixed u η a x₀ y₀) := by
      refine ((((hvC.comp ((continuous_const.add (continuous_const.mul Real.continuous_cos)).prodMk
            (continuous_const.add (continuous_const.mul Real.continuous_sin)))).add
          (hvC.comp ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).prodMk
            (continuous_const.add (continuous_const.mul Real.continuous_sin))))).add
          (hvC.comp ((continuous_const.add (continuous_const.mul Real.continuous_cos)).prodMk
            (continuous_const.sub (continuous_const.mul Real.continuous_sin))))).add
          (hvC.comp ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).prodMk
            (continuous_const.sub (continuous_const.mul Real.continuous_sin))))).sub
        continuous_const
    have hcont_R : Continuous (fun θ ↦
        2 * (r * Real.cos θ) ^ 2 * (vFixedXX u η a x₀ y₀ + ε) +
        2 * (r * Real.sin θ) ^ 2 * (vFixedYY u η a x₀ y₀ + ε)) := by fun_prop
    calc ∫ θ in (0 : ℝ)..2 * Real.pi,
            (vFixed u η a (x₀ + r * Real.cos θ) (y₀ + r * Real.sin θ) +
             vFixed u η a (x₀ - r * Real.cos θ) (y₀ + r * Real.sin θ) +
             vFixed u η a (x₀ + r * Real.cos θ) (y₀ - r * Real.sin θ) +
             vFixed u η a (x₀ - r * Real.cos θ) (y₀ - r * Real.sin θ) -
               4 * vFixed u η a x₀ y₀)
        ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
            (2 * (r * Real.cos θ) ^ 2 * (vFixedXX u η a x₀ y₀ + ε) +
             2 * (r * Real.sin θ) ^ 2 * (vFixedYY u η a x₀ y₀ + ε)) := by
          refine intervalIntegral.integral_mono_on (by positivity) (hcont_L.intervalIntegrable _ _)
            (hcont_R.intervalIntegrable _ _) fun θ _ ↦ h4pt _ _ ?_ ?_
          · rw [abs_mul, abs_of_pos hr_pos]
            exact mul_le_of_le_one_right hr_pos.le (Real.abs_cos_le_one θ)
          · rw [abs_mul, abs_of_pos hr_pos]
            exact mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one θ)
      _ = 2 * r ^ 2 * (vFixedXX u η a x₀ y₀ + ε) *
            (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ ^ 2) +
          2 * r ^ 2 * (vFixedYY u η a x₀ y₀ + ε) *
            (∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin θ ^ 2) := by
          have hr1 : (fun θ ↦ 2 * (r * Real.cos θ) ^ 2 * (vFixedXX u η a x₀ y₀ + ε)) =
              fun θ ↦ (2 * r ^ 2 * (vFixedXX u η a x₀ y₀ + ε)) * Real.cos θ ^ 2 := by ext θ; ring
          have hr2 : (fun θ ↦ 2 * (r * Real.sin θ) ^ 2 * (vFixedYY u η a x₀ y₀ + ε)) =
              fun θ ↦ (2 * r ^ 2 * (vFixedYY u η a x₀ y₀ + ε)) * Real.sin θ ^ 2 := by ext θ; ring
          rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun θ ↦
              2 * (r * Real.cos θ) ^ 2 * (vFixedXX u η a x₀ y₀ + ε)).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun θ ↦
              2 * (r * Real.sin θ) ^ 2 * (vFixedYY u η a x₀ y₀ + ε)).intervalIntegrable _ _),
            hr1, hr2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ = -4 * Real.pi * r ^ 2 * ε := by
          rw [integral_cos_sq_two_pi, integral_sin_sq_two_pi]
          dsimp only [ε]; rw [vLap_def]; ring
  have hneg_rhs : -4 * Real.pi * r ^ 2 * ε < 0 := by
    have : 0 < 4 * Real.pi * r ^ 2 * ε := by positivity
    linarith
  linarith

lemma vLap_mass_le {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (hper : ∀ x y, u (x + 1) y = u x y)
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a r₀ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hηa : η ≤ a / 8) (hr₀ : 0 < r₀)
    (hsub : ∀ x y, |y| ≤ (3 / 2 : ℝ) * a → ∀ r ∈ Ioo 0 r₀,
      u x y ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        u (x + r * Real.cos θ) (y + r * Real.sin θ)) :
    ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, vLap u η a s t ≤ 128 * M / a := by
  have ha : 0 < a := by linarith
  obtain ⟨hvC, _, hvXXC, hvYC, hvYYC⟩ := continuous_vFixed_family hu η a
  set a' : ℝ := (5 / 4 : ℝ) * a
  have ha' : 0 < a' := by positivity
  let ψ : ℝ → ℝ := fun y ↦ (1 - (y / a') ^ 2) ^ 2
  let ψ1 : ℝ → ℝ := fun y ↦ -(4 / a' ^ 2) * y * (1 - (y / a') ^ 2)
  let ψ2 : ℝ → ℝ := fun y ↦ (4 / a' ^ 2) * (3 * (y / a') ^ 2 - 1)
  have hψ_d1 : ∀ y, HasDerivAt ψ (ψ1 y) y := fun y ↦ by
    have h1 : HasDerivAt (fun y ↦ 1 - (y / a') ^ 2) (-(2 / a' ^ 2) * y) y := by
      have hdiv := ((hasDerivAt_id y).div_const a').pow 2
      exact (hdiv.const_sub (1 : ℝ)).congr_deriv (by
        dsimp only [id]; norm_num; field_simp [ha'.ne'])
    exact (h1.pow 2).congr_deriv (by dsimp only [ψ1]; norm_num; field_simp [ha'.ne']; ring)
  have hψ_d2 : ∀ y, HasDerivAt ψ1 (ψ2 y) y := fun y ↦ by
    have h1 : HasDerivAt (fun y ↦ -(4 / a' ^ 2) * y) (-(4 / a' ^ 2)) y :=
      ((hasDerivAt_id y).const_mul (-(4 / a' ^ 2))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y ↦ 1 - (y / a') ^ 2) (-(2 / a' ^ 2) * y) y := by
      have hdiv := ((hasDerivAt_id y).div_const a').pow 2
      exact (hdiv.const_sub (1 : ℝ)).congr_deriv (by
        dsimp only [id]; norm_num; field_simp [ha'.ne'])
    exact (h1.mul h2).congr_deriv (by dsimp only [ψ2]; field_simp [ha'.ne']; ring)
  have hψ_end : ψ a' = 0 ∧ ψ (-a') = 0 ∧ ψ1 a' = 0 ∧ ψ1 (-a') = 0 := by
    dsimp only [ψ, ψ1]
    simp [div_self ha'.ne', neg_div]
  have hψ_ibp : ∀ s ∈ Icc (0 : ℝ) 1,
      ∫ t in (-a')..a', ψ t * vFixedYY u η a s t ≤ (64 / 5 : ℝ) * M / a := by
    intro s hs
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := ψ) (u' := ψ1) (v := fun t ↦ vFixedY u η a s t) (v' := fun t ↦ vFixedYY u η a s t)
      (a := -a') (b := a')
      (by fun_prop : Continuous ψ).continuousOn
      (hvYC.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t _ ↦ hψ_d1 t) (fun t _ ↦ hasDerivAt_vFixedY_y hu hM hnn hle hη ha s t)
      ((by fun_prop : Continuous ψ1).intervalIntegrable _ _)
      ((hvYYC.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := ψ1) (u' := ψ2) (v := fun t ↦ vFixed u η a s t) (v' := fun t ↦ vFixedY u η a s t)
      (a := -a') (b := a')
      (by fun_prop : Continuous ψ1).continuousOn
      (hvC.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t _ ↦ hψ_d2 t) (fun t _ ↦ hasDerivAt_vFixed_y hu hM hnn hle hη ha s t)
      ((by fun_prop : Continuous ψ2).intervalIntegrable _ _)
      ((hvYC.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    rw [hψ_end.1, hψ_end.2.1, zero_mul, zero_mul, sub_zero, zero_sub] at h1
    rw [hψ_end.2.2.1, hψ_end.2.2.2, zero_mul, zero_mul, sub_zero, zero_sub] at h2
    rw [h1, h2, neg_neg]
    have hc : Continuous (fun t ↦ ψ2 t * vFixed u η a s t) :=
      (by fun_prop : Continuous ψ2).mul (hvC.comp (continuous_const.prodMk continuous_id))
    calc ∫ t in (-a')..a', ψ2 t * vFixed u η a s t
        ≤ ∫ _ in (-a')..a', (8 / a' ^ 2) * M := by
          refine intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht ↦ ?_
          have htb : |t| ≤ a' := abs_le.mpr ht
          have hrat : (t / a') ^ 2 ≤ 1 := by
            have : |t / a'| ≤ 1 := by rw [abs_div, abs_of_pos ha', div_le_one ha']; exact htb
            nlinarith [sq_abs (t / a'), abs_nonneg (t / a')]
          have hψ2_le : ψ2 t ≤ 8 / a' ^ 2 := by
            dsimp only [ψ2]
            have h3 : 3 * (t / a') ^ 2 - 1 ≤ 2 := by linarith
            calc (4 / a' ^ 2) * (3 * (t / a') ^ 2 - 1)
                ≤ (4 / a' ^ 2) * 2 :=
                  mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 / a' ^ 2)
              _ = 8 / a' ^ 2 := by ring
          have hv_eq : vFixed u η a s t = mollify2D u η s t :=
            (mollify2D_eq_fixed hu hη hη1 hηa ⟨by linarith [hs.1], by linarith [hs.2]⟩
              (htb.trans (by dsimp [a']; linarith))).symm
          obtain ⟨hv_nn, hv_le⟩ := mollify2D_nonneg_le hu hnn hle hη s t
          rw [hv_eq]
          calc ψ2 t * mollify2D u η s t ≤ (8 / a' ^ 2) * mollify2D u η s t :=
                mul_le_mul_of_nonneg_right hψ2_le hv_nn
            _ ≤ (8 / a' ^ 2) * M := mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = (64 / 5 : ℝ) * M / a := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          dsimp only [a']; field_simp [ha.ne']; ring
  have hxx_zero : ∀ t, |t| ≤ a' → ∫ s in (0 : ℝ)..1, vFixedXX u η a s t = 0 := by
    intro t ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_vFixedX_x hu hM hnn hle hη ha s t)
      ((hvXXC.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    rw [vFixedX_one_eq_zero hu hper hM hnn hle hη hη1 hηa (ht.trans (by dsimp [a']; linarith)),
      sub_self]
  have hLap_cont : Continuous (Function.uncurry (vLap u η a)) := hvXXC.add hvYYC
  let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, vLap u η a s t
  have hI_cont : Continuous I :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun t s ↦ vLap u η a s t)
      (hLap_cont.comp (continuous_snd.prodMk continuous_fst)) 0 1
  have hI_nn : ∀ t, |t| ≤ a' → 0 ≤ I t := fun t ht ↦
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      vLap_nonneg hu hM hnn hle hη hη1 hηa hr₀ hsub hs ht
  have hlow : (1 / 8 : ℝ) * ∫ t in (-a)..a, I t ≤ ∫ t in (-a')..a', ψ t * I t := by
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (((by fun_prop : Continuous ψ).mul hI_cont).intervalIntegrable (μ := volume) (-a') (-a))
      (((by fun_prop : Continuous ψ).mul hI_cont).intervalIntegrable (μ := volume) (-a) a)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (((by fun_prop : Continuous ψ).mul hI_cont).intervalIntegrable (μ := volume) (-a') a)
      (((by fun_prop : Continuous ψ).mul hI_cont).intervalIntegrable (μ := volume) a a')).symm
    have hnn1 : 0 ≤ ∫ t in (-a')..(-a), ψ t * I t :=
      intervalIntegral.integral_nonneg (by dsimp [a']; linarith) fun t ht ↦
        mul_nonneg (sq_nonneg _) (hI_nn t (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩))
    have hnn2 : 0 ≤ ∫ t in a..a', ψ t * I t :=
      intervalIntegral.integral_nonneg (by dsimp [a']; linarith) fun t ht ↦
        mul_nonneg (sq_nonneg _) (hI_nn t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
    have hmid : (1 / 8 : ℝ) * ∫ t in (-a)..a, I t ≤ ∫ t in (-a)..a, ψ t * I t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul hI_cont).intervalIntegrable _ _)
        (((by fun_prop : Continuous ψ).mul hI_cont).intervalIntegrable _ _) fun t ht ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (hI_nn t (by
        have := abs_le.mpr ht; dsimp [a']; linarith))
      have hta : |t / a'| ≤ 4 / 5 := by
        rw [abs_div, abs_of_pos ha', div_le_iff₀ ha']
        have := abs_le.mpr ht; dsimp [a']; linarith
      have hsq : (t / a') ^ 2 ≤ 16 / 25 := by nlinarith [sq_abs (t / a'), abs_nonneg (t / a')]
      dsimp only [ψ]; nlinarith
    simp only [Pi.mul_apply] at hsplit1 hsplit2
    linarith
  have htop : ∫ t in (-a')..a', ψ t * I t ≤ (64 / 5 : ℝ) * M / a := by
    have heq : ∫ t in (-a')..a', ψ t * I t =
        ∫ t in (-a')..a', ∫ s in (0 : ℝ)..1, ψ t * vFixedYY u η a s t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by linarith)] at ht
      dsimp only [I]; simp_rw [vLap_def]
      have hc_xx : Continuous (fun s ↦ vFixedXX u η a s t) :=
        hvXXC.comp (continuous_id.prodMk continuous_const)
      have hc_yy : Continuous (fun s ↦ vFixedYY u η a s t) :=
        hvYYC.comp (continuous_id.prodMk continuous_const)
      rw [intervalIntegral.integral_add
          (hc_xx.intervalIntegrable _ _) (hc_yy.intervalIntegrable _ _),
        hxx_zero t (abs_le.mpr ht), zero_add, intervalIntegral.integral_const_mul]
    have hswap_c : Continuous (Function.uncurry fun t s ↦ ψ t * vFixedYY u η a s t) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ ψ p.1).mul
        (hvYYC.comp (continuous_snd.prodMk continuous_fst))
    rw [heq, intervalIntegral_swap_continuous hswap_c (by linarith) zero_le_one]
    have hc_s : Continuous (fun s ↦ ∫ t in (-a')..a', ψ t * vFixedYY u η a s t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun s t ↦ ψ t * vFixedYY u η a s t)
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ ψ p.2).mul hvYYC) (-a') a'
    calc ∫ s in (0 : ℝ)..1, ∫ t in (-a')..a', ψ t * vFixedYY u η a s t
        ≤ ∫ _ in (0 : ℝ)..1, (64 / 5 : ℝ) * M / a :=
          intervalIntegral.integral_mono_on zero_le_one (hc_s.intervalIntegrable _ _)
            intervalIntegrable_const fun s hs ↦ hψ_ibp s hs
      _ = (64 / 5 : ℝ) * M / a := by simp
  dsimp only [I] at hlow htop
  have hMa : 0 ≤ M / a := by positivity
  have h64 : (64 / 5 : ℝ) * M / a = (64 / 5 : ℝ) * (M / a) := by ring
  have h128 : 128 * M / a = 128 * (M / a) := by ring
  linarith


/-! ### 4. Logarithmic Series, Dirichlet Kernel, and Exponential Sum Bounds -/

lemma log_norm_exp_sub_eq_tsum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (u : ℝ) :
    HasSum
      (fun n : ℕ ↦ -(r ^ (n + 1) / ((n : ℝ) + 1) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)))
      (Real.log ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖) := by
  set z : ℂ := (r : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ))
  have hexp_norm : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I
  have hz_norm : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      show -2 * Real.pi * Complex.I * (u : ℂ) = ((-2 * Real.pi * u : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      hexp_norm, mul_one]
    exact hr1
  have hts := (Complex.hasSum_taylorSeries_neg_log' hz_norm).neg
  have hre := Complex.reCLM.hasSum hts
  have hlog : (Complex.reCLM (- -Complex.log (1 - z))) =
      Real.log ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ := by
    rw [neg_neg, Complex.reCLM_apply, Complex.log_re]
    congr 1
    have hfac : Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) * (1 - z) := by
      dsimp only [z]
      rw [mul_sub, mul_one, mul_left_comm, ← Complex.exp_add]
      have : 2 * Real.pi * Complex.I * (u : ℂ) + -2 * Real.pi * Complex.I * (u : ℂ) = 0 := by
        ring
      rw [this, Complex.exp_zero, mul_one]
    rw [hfac, norm_mul,
      show 2 * Real.pi * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      hexp_norm, one_mul]
  rw [hlog] at hre
  refine hre.congr_fun fun n ↦ ?_
  rw [Complex.reCLM_apply, Complex.neg_re]
  congr 1
  have hpow : z ^ (n + 1) = ((r ^ (n + 1) : ℝ) : ℂ) *
      Complex.exp (((-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) : ℝ) : ℂ) * Complex.I) := by
    dsimp only [z]
    rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
    congr 2; push_cast; ring
  have hdiv : z ^ (n + 1) / ((n : ℂ) + 1) =
      (((r ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ)) *
        Complex.exp (((-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) : ℝ) : ℂ) * Complex.I) := by
    rw [hpow, Complex.ofReal_div, div_mul_eq_mul_div]; push_cast; rfl
  rw [hdiv, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]


lemma norm_exp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hfac : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I := by push_cast; ring
    have h2 : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((-(θ / 2) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h1, h2, Complex.exp_zero]
  have hdiff : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) =
      (2 * Real.sin (θ / 2) : ℝ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hdiff, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos two_pos]
  have hsin := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] at hsin
  linarith

lemma norm_dirichlet_avg_le {β : ℝ} {a₀ : ℤ} {b m : ℕ}
    (hb : 2 ≤ b) (hcop : Nat.Coprime a₀.natAbs b)
    (happrox : |β - (a₀ : ℝ) / (b : ℝ)| ≤ 2 / ((b : ℝ) ^ 2)) (hm : 1 ≤ m) :
    ‖(1 / (b : ℂ)) * ∑ j ∈ Finset.range b,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) * (β : ℂ))‖ ≤
      4 * Real.pi * (m : ℝ) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hmb : b ≤ m
  · have hmb' : (b : ℝ) ≤ m := by exact_mod_cast hmb
    have htriv : ‖(1 / (b : ℂ)) * ∑ j ∈ Finset.range b,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) * (β : ℂ))‖ ≤ 1 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div]
      calc (b : ℝ)⁻¹ * ‖∑ j ∈ Finset.range b,
              Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) * (β : ℂ))‖
          ≤ (b : ℝ)⁻¹ * ∑ j ∈ Finset.range b,
              ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) * (β : ℂ))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = (b : ℝ)⁻¹ * ∑ _j ∈ Finset.range b, (1 : ℝ) := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show 2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) * (β : ℂ) =
              ((2 * Real.pi * (m : ℝ) * (j : ℝ) * β : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
        _ = 1 := by simp [inv_mul_cancel₀ hb_pos.ne']
    have h4pi : 1 ≤ 4 * Real.pi * (m : ℝ) / (b : ℝ) := by
      rw [one_le_div hb_pos]; nlinarith [Real.two_le_pi]
    exact htriv.trans h4pi
  · push Not at hmb
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * ((a₀ : ℝ) / (b : ℝ)))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ] at h1
      rw [show 2 * Real.pi * Complex.I * (m : ℝ) * ((a₀ : ℝ) / (b : ℝ)) =
        ((((m : ℝ) * (a₀ : ℝ) / (b : ℝ)) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_pos.ne', Complex.I_ne_zero]
      have hk_eq : ((((m : ℝ) * (a₀ : ℝ) / (b : ℝ)) : ℝ) : ℂ) = (k : ℂ) :=
        mul_right_cancel₀ h2pi hk
      have hreal : (m : ℝ) * (a₀ : ℝ) / (b : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
      have hint_r : ((m : ℤ) * a₀ : ℝ) = ((k * (b : ℤ) : ℤ) : ℝ) := by
        have := (div_eq_iff hb_pos.ne').mp hreal
        push_cast; linarith
      have hint : (m : ℤ) * a₀ = k * (b : ℤ) := by exact_mod_cast hint_r
      have hdvd : (b : ℤ) ∣ (m : ℤ) * a₀ := ⟨k, by linarith⟩
      have hdvd_nat : b ∣ m * a₀.natAbs := by
        have h1' : ((b : ℤ).natAbs) ∣ ((m : ℤ) * a₀).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
        simpa [Int.natAbs_mul] using h1'
      have hdvd_m : b ∣ m := hcop.symm.dvd_of_dvd_mul_right hdvd_nat
      have hle : b ≤ m := Nat.le_of_dvd (by omega) hdvd_m
      omega
    have hζ_pow : ζ ^ b = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hmul : (b : ℂ) * (2 * Real.pi * Complex.I * (m : ℝ) * ((a₀ : ℝ) / (b : ℝ))) =
          (((m : ℤ) * a₀ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hbne : (b : ℂ) ≠ 0 := by exact_mod_cast hb_pos.ne'
        push_cast; field_simp [hbne]
      rw [hmul]
      exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) * a₀)
    have hsum0 : ∑ j ∈ Finset.range b, ζ ^ j = 0 := by
      have hgeom := geom_sum_mul ζ b
      rw [hζ_pow, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
    have hζ_j : ∀ j : ℕ,
        ζ ^ j = Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) *
          ((a₀ : ℝ) / (b : ℝ))) := fun j ↦ by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hsub_eq : ∑ j ∈ Finset.range b,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) * (β : ℂ)) =
        ∑ j ∈ Finset.range b,
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) * (β : ℂ)) - ζ ^ j) := by
      rw [Finset.sum_sub_distrib, hsum0, sub_zero]
    rw [hsub_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div]
    have hterm_le : ∀ j ∈ Finset.range b,
        ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) * (β : ℂ)) - ζ ^ j‖ ≤
          2 * Real.pi * (m : ℝ) * (b : ℝ) * (2 / ((b : ℝ) ^ 2)) := by
      intro j hj
      have hj_le : (j : ℝ) ≤ b := by exact_mod_cast (Finset.mem_range.mp hj).le
      rw [hζ_j j]
      have hfac : Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) * (β : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) * ((a₀ : ℝ) / (b : ℝ))) =
          Complex.exp (((2 * Real.pi * (m : ℝ) * (j : ℝ) * ((a₀ : ℝ) / (b : ℝ)) : ℝ) : ℂ) *
            Complex.I) *
          (Complex.exp (((2 * Real.pi * (m : ℝ) * (j : ℝ) * (β - (a₀ : ℝ) / (b : ℝ)) : ℝ) : ℂ) *
            Complex.I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (norm_exp_mul_I_sub_one_le _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (m : ℝ) * (j : ℝ))]
      exact mul_le_mul (by gcongr) happrox (abs_nonneg _) (by positivity)
    calc (b : ℝ)⁻¹ * ‖∑ j ∈ Finset.range b,
            (Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) * (β : ℂ)) - ζ ^ j)‖
        ≤ (b : ℝ)⁻¹ * ∑ j ∈ Finset.range b,
            ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (j : ℝ) * (β : ℂ)) - ζ ^ j‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (b : ℝ)⁻¹ * ∑ _j ∈ Finset.range b,
            (2 * Real.pi * (m : ℝ) * (b : ℝ) * (2 / ((b : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = 4 * Real.pi * (m : ℝ) / (b : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hb_pos.ne']; ring

lemma tsum_succ_mul_exp_neg_le {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * Real.exp (-α * ((n + 1 : ℕ) : ℝ))) ∧
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.exp (-α * ((n + 1 : ℕ) : ℝ)) ≤ 1 / α ^ 2 := by
  set r : ℝ := Real.exp (-α)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have hsum_all := hasSum_coe_mul_geometric_of_norm_lt_one hr_norm
  have hshift : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) (r / (1 - r) ^ 2) := by
    have hs := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (n : ℝ) * r ^ n)).mpr hsum_all
    simpa using hs
  have heq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * Real.exp (-α * ((n + 1 : ℕ) : ℝ))) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) := by
    ext n; dsimp only [r]; rw [← Real.exp_nat_mul]; congr 2; ring
  rw [heq]
  refine ⟨hshift.summable, ?_⟩
  rw [hshift.tsum_eq]
  have hdiff_ge : α ≤ Real.exp (α / 2) - Real.exp (-(α / 2)) := by
    let f : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
    have hf_d : ∀ t, HasDerivAt f (Real.exp t + Real.exp (-t) - 2) t := fun t ↦ by
      have h1' : HasDerivAt (fun s ↦ Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
      have h2' : HasDerivAt (fun s ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have h3' : HasDerivAt (fun s ↦ 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
      exact ((h1'.sub h2').sub h3').congr_deriv (by ring)
    have hf_mono : Monotone f := monotone_of_deriv_nonneg (fun t ↦ (hf_d t).differentiableAt)
      fun t ↦ by
        rw [(hf_d t).deriv]
        have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
        have ha1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; congr 1; ring
        have ha2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have ha3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith
    have h0 : f 0 ≤ f (α / 2) := hf_mono (by linarith)
    dsimp only [f] at h0
    simp only [Real.exp_zero, neg_zero, sub_self, mul_zero] at h0
    linarith
  have hrel : r / (1 - r) ^ 2 = 1 / (Real.exp (α / 2) - Real.exp (-(α / 2))) ^ 2 := by
    dsimp only [r]
    have h1 : Real.exp (-α) = Real.exp (-(α / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (α / 2) * Real.exp (-(α / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2' : Real.exp (-(α / 2)) * Real.exp (α / 2) = 1 := by rw [mul_comm]; exact h2
    have h3 : (1 - Real.exp (-α)) * Real.exp (α / 2) =
        Real.exp (α / 2) - Real.exp (-(α / 2)) := by
      rw [sub_mul, one_mul, h1, sq, mul_assoc, h2', mul_one]
    have hne1 : 1 - Real.exp (-α) ≠ 0 := by linarith
    have hne2 : Real.exp (α / 2) - Real.exp (-(α / 2)) ≠ 0 := by linarith
    have h4 : Real.exp (-α) * (Real.exp (α / 2) - Real.exp (-(α / 2))) ^ 2 =
        (1 - Real.exp (-α)) ^ 2 := by
      have hsq1 : Real.exp (-(α / 2)) ^ 2 * Real.exp (α / 2) ^ 2 = 1 := by
        rw [← mul_pow, h2', one_pow]
      rw [← h3, mul_pow, h1]
      calc Real.exp (-(α / 2)) ^ 2 * ((1 - Real.exp (-(α / 2)) ^ 2) ^ 2 * Real.exp (α / 2) ^ 2)
          = (1 - Real.exp (-(α / 2)) ^ 2) ^ 2 *
              (Real.exp (-(α / 2)) ^ 2 * Real.exp (α / 2) ^ 2) := by ring
        _ = (1 - Real.exp (-(α / 2)) ^ 2) ^ 2 := by rw [hsq1, mul_one]
    rw [div_eq_div_iff (pow_ne_zero 2 hne1) (pow_ne_zero 2 hne2)]
    linarith
  rw [hrel]
  exact one_div_le_one_div_of_le (sq_pos_of_pos hα) (pow_le_pow_left₀ hα.le hdiff_ge 2)


end

end Dynamics
