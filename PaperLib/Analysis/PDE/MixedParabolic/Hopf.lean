module

import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.NonDivergence
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Triangle
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The Parabolic Hopf Boundary-Point Lemma in Oblique Directions

This module develops the quantitative parabolic Hopf boundary-point lemma and its directional and
Fréchet derivative corollaries for linear second-order parabolic operators in non-divergence form

`P u(t, x) = ∂ₜu(t, x) - ∑ᵢⱼ aᵢⱼ(t, x) ∂ᵢ∂ⱼu(t, x) - ∑ᵢ bᵢ(t, x) ∂ᵢu(t, x) - c(t, x) u(t, x)`

on parabolic half-cylinders `[t₀ / 2, t₀] × closedBall y R` in `ℝ × EuclideanSpace ℝ ι`.

## Main declarations

* `ParabolicPDE.parabolicNonDivOp`: the non-divergence linear second-order parabolic differential
  operator `P u(t, x)`, with unfolding lemma `ParabolicPDE.parabolicNonDivOp_def`, `@[simp]`
  evaluation lemma `ParabolicPDE.parabolicNonDivOp_apply`, and linearity lemmas
  `ParabolicPDE.parabolicNonDivOp_add`, `ParabolicPDE.parabolicNonDivOp_smul`, and
  `ParabolicPDE.parabolicNonDivOp_sub_const`.
* `ParabolicPDE.exists_pos_mul_le_sub_of_parabolic_hopf`: quantitative parabolic Hopf
  boundary-point lemma in outward oblique directions `0 < ⟪x₀ - y, β⟫`.
* `ParabolicPDE.pos_of_leftDeriv_parabolic_hopf`,
  `ParabolicPDE.pos_of_hasFDerivWithinAt_parabolic_hopf`: left directional derivative and
  within-set Fréchet derivative forms at `(t₀, x₀)`.
* `ParabolicPDE.exists_pos_mul_le_sub_of_parabolic_hopf_of_pos`,
  `ParabolicPDE.pos_of_hasFDerivWithinAt_parabolic_hopf_of_pos`: sharp variants for `c ≤ 0` and
  strictly positive maximum `0 < u t₀ x₀` requiring no lower bound on `c`.
* `ParabolicPDE.not_exists_pos_mul_le_sub_of_one_sided_c_bound`: explicit counterexample showing
  that a one-sided upper bound `c(t, x) ≤ γ` without a lower bound on `c` is insufficient when
  `u(t₀, x₀) = 0`.
* `ParabolicPDE.parabolicHopfWitness`: concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`.
-/

@[expose] public section

noncomputable section

namespace ParabolicPDE

open Filter Function Matrix Metric Set RealInnerProductSpace TauCeti TauCeti.PDE Topology

section Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear second-order parabolic differential operator in non-divergence form:
`P u(t, x) = ∂ₜu(t, x) - ∑ᵢⱼ aᵢⱼ(t, x) ∂ᵢ∂ⱼu(t, x) - ∑ᵢ bᵢ(t, x) ∂ᵢu(t, x) - c(t, x) u(t, x)`. -/
def parabolicNonDivOp
    (a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c : ℝ → EuclideanSpace ℝ ι → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  deriv (fun s ↦ u s x) t -
    ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
    fderiv ℝ (u t) x (b t x) - c t x * u t x

/-- Unfolding equation for `parabolicNonDivOp`. -/
theorem parabolicNonDivOp_def
    (a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c : ℝ → EuclideanSpace ℝ ι → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) :
    parabolicNonDivOp a b c u = fun t x ↦
      deriv (fun s ↦ u s x) t -
        ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (u t) x (b t x) - c t x * u t x :=
  rfl

/-- Pointwise evaluation of `parabolicNonDivOp`. -/
@[simp, grind =]
theorem parabolicNonDivOp_apply
    (a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c : ℝ → EuclideanSpace ℝ ι → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    parabolicNonDivOp a b c u t x =
      deriv (fun s ↦ u s x) t -
        ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (u t) x (b t x) - c t x * u t x :=
  rfl

/-- Additivity of `parabolicNonDivOp` at a point where both functions are spatially `C²` and
temporally differentiable. -/
theorem parabolicNonDivOp_add
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u v : ℝ → EuclideanSpace ℝ ι → ℝ} {t : ℝ} {x : EuclideanSpace ℝ ι}
    (hu : ContDiffAt ℝ 2 (u t) x) (hv : ContDiffAt ℝ 2 (v t) x)
    (hud : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvd : DifferentiableAt ℝ (fun s ↦ v s x) t) :
    parabolicNonDivOp a b c (u + v) t x =
      parabolicNonDivOp a b c u t x + parabolicNonDivOp a b c v t x := by
  have hdt : deriv (fun s ↦ (u + v) s x) t =
      deriv (fun s ↦ u s x) t + deriv (fun s ↦ v s x) t :=
    deriv_fun_add hud hvd
  have hdx := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a t x) hu hv 1 (b t x)
  rw [one_smul] at hdx
  have huv : (u + v) t = u t + v t := rfl
  have huv_pt : (u t + v t) x = u t x + v t x := rfl
  rw [parabolicNonDivOp_apply, parabolicNonDivOp_apply, parabolicNonDivOp_apply,
    hdt, huv, huv_pt]
  linarith [hdx]

/-- Homogeneity of `parabolicNonDivOp` under scalar multiplication. -/
theorem parabolicNonDivOp_smul
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : ℝ → EuclideanSpace ℝ ι → ℝ} (r : ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    parabolicNonDivOp a b c (r • u) t x = r * parabolicNonDivOp a b c u t x := by
  have hdt : deriv (fun s ↦ (r • u) s x) t = r * deriv (fun s ↦ u s x) t :=
    deriv_const_mul_field r
  have hru : (r • u) t = r • u t := rfl
  have hru_pt : (r • u t) x = r * u t x := rfl
  rw [parabolicNonDivOp_apply, parabolicNonDivOp_apply, hdt, hru, hru_pt,
    fderiv_fderiv_const_smul, fderiv_const_smul_field]
  have hsmul2 : ((r • fderiv ℝ (u t)) x) = r • fderiv ℝ (u t) x := rfl
  rw [hsmul2]
  simp only [_root_.smul_apply, smul_eq_mul]
  have hsum : ∑ i, ∑ j, a t x i j * (r * fderiv ℝ (fderiv ℝ (u t)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      r * ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- Effect of subtracting a constant on `parabolicNonDivOp`:
`P (u - m) = P u + c * m`. -/
theorem parabolicNonDivOp_sub_const
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : ℝ → EuclideanSpace ℝ ι → ℝ}
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) (m t : ℝ) (x : EuclideanSpace ℝ ι) :
    parabolicNonDivOp a b c (fun s y ↦ u s y - m) t x =
      parabolicNonDivOp a b c u t x + c t x * m := by
  simp only [parabolicNonDivOp_apply]
  have hdt : deriv (fun s ↦ u s x - m) t = deriv (fun s ↦ u s x) t :=
    deriv_sub_const m
  have hdx : fderiv ℝ (fun y ↦ u t y - m) = fderiv ℝ (u t) :=
    funext fun _ ↦ fderiv_sub_const m
  rw [hdt, hdx]
  ring

end Operator

section Hopf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weak parabolic maximum principle on a shifted cylinder `[t₁, t₂] × K` with `t₁ ≤ t₂`,
`c ≤ 0`, and nonnegative boundary bound `m ≥ 0`. -/
private theorem le_of_parabolicNonDivOp_nonpos_parabolicBoundary
    {K : Set (EuclideanSpace ℝ ι)} {t₁ t₂ : ℝ}
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hK : IsCompact K)
    (ha : ∀ ⦃t⦄, t ∈ Ioo t₁ t₂ → ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      0 ≤ (a t x).toQuadraticForm' ξ)
    (hc : ∀ ⦃t⦄, t ∈ Ioo t₁ t₂ → ∀ ⦃x⦄, x ∈ interior K → c t x ≤ 0) {m : ℝ} (hm : 0 ≤ m)
    (hcont : ContinuousOn (Function.uncurry u) (Icc t₁ t₂ ×ˢ K))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo t₁ t₂ → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo t₁ t₂ → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo t₁ t₂ → ∀ ⦃x⦄, x ∈ interior K →
      parabolicNonDivOp a b c u t x ≤ 0)
    (hinit : ∀ ⦃x⦄, x ∈ K → u t₁ x ≤ m)
    (hlat : ∀ ⦃t⦄, t ∈ Icc t₁ t₂ → ∀ ⦃x⦄, x ∈ frontier K → u t x ≤ m) :
    ∀ ⦃t⦄, t ∈ Icc t₁ t₂ → ∀ ⦃x⦄, x ∈ K → u t x ≤ m := by
  set T := t₂ - t₁
  let a' : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun τ ↦ a (t₁ + τ)
  let b' : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun τ ↦ b (t₁ + τ)
  let c' : ℝ → EuclideanSpace ℝ ι → ℝ := fun τ ↦ c (t₁ + τ)
  let u' : ℝ → EuclideanSpace ℝ ι → ℝ := fun τ ↦ u (t₁ + τ)
  have hshift_oo : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → t₁ + τ ∈ Ioo t₁ t₂ := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hshift_cc : ∀ ⦃τ⦄, τ ∈ Icc 0 T → t₁ + τ ∈ Icc t₁ t₂ := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hcont' : ContinuousOn (Function.uncurry u') (Icc 0 T ×ˢ K) :=
    hcont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨hshift_cc hp.1, hp.2⟩
  have hle' := le_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_parabolicBoundary
    (T := T) (a := a') (b := b') (c := c') (u := u') hK
    (fun _ hτ _ hx ξ ↦ ha (hshift_oo hτ) hx ξ)
    (fun _ hτ _ hx ↦ hc (hshift_oo hτ) hx) hm hcont'
    (fun _ hτ _ hx ↦ hcd (hshift_oo hτ) hx)
    (fun τ hτ x hx ↦
      ((hdiff (hshift_oo hτ) hx).hasDerivAt.comp τ
        ((hasDerivAt_id τ).const_add t₁)).differentiableAt)
    (fun τ hτ x hx ↦ by
      have ht' := hshift_oo hτ
      have hd : HasDerivAt (fun s ↦ u (t₁ + s) x) (deriv (fun s ↦ u s x) (t₁ + τ)) τ := by
        have hcomp := (hdiff ht' hx).hasDerivAt.comp_of_eq τ
          ((hasDerivAt_id τ).const_add t₁) (by simp)
        rw [mul_one] at hcomp
        exact hcomp
      have hP := hsub ht' hx
      rw [parabolicNonDivOp_apply] at hP
      change deriv (fun s ↦ u (t₁ + s) x) τ ≤ _
      rw [hd.deriv]
      linarith)
    (fun x hx ↦ by simpa [u'] using hinit hx)
    (fun τ hτ x hx ↦ hlat (hshift_cc hτ) hx)
  intro t ht x hx
  have hτ : t - t₁ ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₁⟩
  have hres := hle' hτ hx
  simpa [u'] using hres

/-- Pointwise barrier estimate on the annulus `ρ ≤ ‖x - y'‖ ≤ r`: the shifted Gaussian
`v(x) = exp (-α ‖x - y'‖²) - exp (-α r²)` satisfies `P v(t, x) ≤ 0` when `c ≤ 0`, `|c| ≤ γ`,
and `α ≥ 1` is sufficiently large. -/
private lemma parabolicNonDivOp_barrier_nonpos
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : ℝ → EuclideanSpace ℝ ι → ℝ}
    {y' x : EuclideanSpace ℝ ι} {t lam Λ β₀ γ ρ r α : ℝ}
    (hlam : 0 ≤ lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a t x).toQuadraticForm' ξ)
    (htr : (a t x).trace ≤ Λ) (hb : ‖b t x‖ ≤ β₀) (hc0 : c t x ≤ 0) (hcγ : |c t x| ≤ γ)
    (hρ : 0 ≤ ρ) (hρx : ρ ≤ ‖x - y'‖) (hxr : ‖x - y'‖ ≤ r) (hα : 1 ≤ α)
    (hαbig : 2 * |Λ| + 2 * r * |β₀| + |γ| ≤ 4 * lam * ρ ^ 2 * α) :
    parabolicNonDivOp a b c
      (fun _ z ↦ Real.exp (-α * ‖z - y'‖ ^ 2) - Real.exp (-α * r ^ 2)) t x ≤ 0 := by
  rw [parabolicNonDivOp_apply, deriv_const]
  have hD : fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ Real.exp (-α * ‖z - y'‖ ^ 2) -
      Real.exp (-α * r ^ 2)) = fderiv ℝ fun z ↦ Real.exp (-α * ‖z - y'‖ ^ 2) :=
    funext fun _ ↦ fderiv_sub_const _
  rw [hD, sub_nonpos]
  have hL := sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq (a t x) α y' x (b t x)
  set g := Real.exp (-α * ‖x - y'‖ ^ 2)
  have hg : 0 < g := Real.exp_pos _
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hxr
  have hc_neg_le : -c t x ≤ |γ| := (neg_le.mp (abs_le.mp hcγ).1).trans (le_abs_self γ)
  have hlhs : -c t x * (g - Real.exp (-α * r ^ 2)) ≤ |γ| * g := by
    have hexp := Real.exp_pos (-α * r ^ 2)
    nlinarith
  have hQ : lam * ρ ^ 2 ≤ (a t x).toQuadraticForm' (x - y') :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρx 2) hlam).trans (hA (x - y'))
  have hinner : ⟪x - y', b t x⟫ ≤ r * |β₀| :=
    (real_inner_le_norm _ _).trans (mul_le_mul hxr (hb.trans (le_abs_self β₀)) (norm_nonneg _) hr0)
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hquad : |γ| ≤ 4 * α ^ 2 * (a t x).toQuadraticForm' (x - y') - 2 * α * (a t x).trace -
      2 * α * ⟪x - y', b t x⟫ := by
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 4 * α ^ 2),
      mul_le_mul_of_nonneg_left hαbig hα0, mul_le_mul_of_nonneg_left (le_abs_self Λ) hα0,
      mul_le_mul_of_nonneg_left hinner hα0, mul_le_mul_of_nonneg_right hα (abs_nonneg γ)]
  have hrhs : |γ| * g ≤ (4 * α ^ 2 * (a t x).toQuadraticForm' (x - y') - 2 * α * (a t x).trace -
      2 * α * ⟪x - y', b t x⟫) * g :=
    mul_le_mul_of_nonneg_right hquad hg.le
  linarith [hlhs, hrhs, hL]

omit [DecidableEq ι] in
/-- Geometric inclusion and quadratic lower bound along an outward oblique ray `x₀ - s • β`
inside the touching ball `closedBall (midpoint ℝ y x₀) (R / 2) \ ball (midpoint ℝ y x₀) (R / 4)`. -/
private lemma oblique_step_mem_annulus
    {y x₀ β : EuclideanSpace ℝ ι} {R : ℝ}
    (hR : 0 < R) (hx₀ : x₀ ∈ Metric.sphere y R) (hβ : 0 < ⟪x₀ - y, β⟫) :
    0 < min (⟪x₀ - y, β⟫ / (2 * (‖β‖ ^ 2 + 1))) ((R / 2 - R / 4) / (‖β‖ + 1)) ∧
    ∀ s ∈ Ioo 0 (min (⟪x₀ - y, β⟫ / (2 * (‖β‖ ^ 2 + 1))) ((R / 2 - R / 4) / (‖β‖ + 1))),
      x₀ - s • β ∈ Metric.ball y R ∧
      x₀ - s • β ∈ Metric.closedBall (midpoint ℝ y x₀) (R / 2) \
        Metric.ball (midpoint ℝ y x₀) (R / 4) ∧
      (1 / 2 : ℝ) * s * ⟪x₀ - y, β⟫ ≤
        (R / 2) ^ 2 - ‖(x₀ - s • β) - midpoint ℝ y x₀‖ ^ 2 := by
  set y' := midpoint ℝ y x₀ with hy'
  set r := R / 2 with hr
  set ρ := R / 4 with hρ
  set δ := min (⟪x₀ - y, β⟫ / (2 * (‖β‖ ^ 2 + 1))) ((r - ρ) / (‖β‖ + 1))
  rw [mem_sphere] at hx₀
  have hr0 : 0 < r := by positivity
  have hρr : ρ < r := by simp only [r, ρ]; linarith
  have hx₀y' : dist x₀ y' = r := by
    rw [dist_comm, dist_midpoint_right, Real.norm_two, dist_comm, hx₀]
    ring
  have hδ : 0 < δ := by
    have h1 : 0 < ⟪x₀ - y, β⟫ / (2 * (‖β‖ ^ 2 + 1)) := by positivity
    have h2 : 0 < (r - ρ) / (‖β‖ + 1) := by positivity
    exact lt_min h1 h2
  refine ⟨hδ, fun s hs ↦ ?_⟩
  have hs1 : s < ⟪x₀ - y, β⟫ / (2 * (‖β‖ ^ 2 + 1)) := hs.2.trans_le (min_le_left _ _)
  have hs2 : s < (r - ρ) / (‖β‖ + 1) := hs.2.trans_le (min_le_right _ _)
  have hsub_eq : (x₀ - s • β) - y' = (2⁻¹ : ℝ) • (x₀ - y) - s • β := by
    rw [hy', midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hnorm_sq : ‖(x₀ - s • β) - y'‖ ^ 2 =
      r ^ 2 - s * ⟪x₀ - y, β⟫ + s ^ 2 * ‖β‖ ^ 2 := by
    rw [hsub_eq, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg hs.1.le, ← dist_eq_norm x₀ y, hx₀, inner_smul_left, inner_smul_right,
      conj_trivial]
    simp only [r]
    ring
  have hs_beta_sq : s * ‖β‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪x₀ - y, β⟫ := by
    have hlt1 : s * (‖β‖ ^ 2 + 1) < (1 / 2 : ℝ) * ⟪x₀ - y, β⟫ := by
      rw [lt_div_iff₀ (by positivity)] at hs1
      linarith
    nlinarith [hs.1]
  have hdiff_sq : (1 / 2 : ℝ) * s * ⟪x₀ - y, β⟫ ≤ r ^ 2 - ‖(x₀ - s • β) - y'‖ ^ 2 := by
    have hmul : s ^ 2 * ‖β‖ ^ 2 ≤ (1 / 2 : ℝ) * s * ⟪x₀ - y, β⟫ := by
      nlinarith [hs.1]
    linarith
  have hdist_lt : dist (x₀ - s • β) y' < r := by
    have hlt_sq : ‖(x₀ - s • β) - y'‖ ^ 2 < r ^ 2 := by
      have hpos : 0 < (1 / 2 : ℝ) * s * ⟪x₀ - y, β⟫ := mul_pos (mul_pos (by positivity) hs.1) hβ
      linarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hr0.le hlt_sq
  have hne_x₀ : x₀ - s • β ≠ x₀ := fun h ↦ by
    rw [h, hx₀y'] at hdist_lt
    exact lt_irrefl _ hdist_lt
  have hmem_ball : x₀ - s • β ∈ Metric.ball y R := by
    have hap := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      (x₀ - s • β) y x₀
    rw [← hy', dist_comm y x₀, hx₀] at hap
    have hpos : 0 < dist (x₀ - s • β) x₀ := dist_pos.mpr hne_x₀
    rw [mem_ball]
    have hR2 : R ^ 2 = 4 * r ^ 2 := by simp only [r]; ring
    nlinarith [dist_nonneg (x := x₀ - s • β) (y := y), dist_nonneg (x := x₀ - s • β) (y := y')]
  have hdist_gt : ρ < dist (x₀ - s • β) y' := by
    have hrev : ‖x₀ - y'‖ - ‖s • β‖ ≤ ‖(x₀ - y') - s • β‖ := norm_sub_norm_le (x₀ - y') (s • β)
    have hrew : (x₀ - s • β) - y' = (x₀ - y') - s • β := by module
    have hs_beta : s * ‖β‖ < r - ρ := by
      have hlt2 : s * (‖β‖ + 1) < r - ρ := (lt_div_iff₀ (by positivity)).mp hs2
      nlinarith [hs.1, norm_nonneg β]
    rw [dist_eq_norm, hrew]
    rw [dist_eq_norm] at hx₀y'
    rw [norm_smul, Real.norm_of_nonneg hs.1.le] at hrev
    linarith
  refine ⟨hmem_ball, ⟨mem_closedBall.mpr hdist_lt.le, ?_⟩, hdiff_sq⟩
  rw [mem_ball, not_lt]
  exact hdist_gt.le

/-- Core quantitative parabolic Hopf lemma on a half-cylinder `Icc t₁ t₀ ×ˢ closedBall y R`
with `t₁ < t₀` under the sign condition `c ≤ 0`, `|c| ≤ γ`, and `0 ≤ u t₀ x₀`. -/
private theorem exists_pos_mul_le_sub_of_parabolic_hopf_core
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {y x₀ : EuclideanSpace ℝ ι} {R t₁ t₀ lam Λ β₀ γ : ℝ}
    (hR : 0 < R) (hx₀ : x₀ ∈ Metric.sphere y R) (ht₁₀ : t₁ < t₀) (hlam : 0 < lam)
    (ha : ∀ p ∈ Ioo t₁ t₀ ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ)
    (htr : ∀ p ∈ Ioo t₁ t₀ ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ)
    (hb : ∀ p ∈ Ioo t₁ t₀ ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀)
    (hc : ∀ p ∈ Ioo t₁ t₀ ×ˢ Metric.ball y R, c p.1 p.2 ≤ 0)
    (hcγ : ∀ p ∈ Ioo t₁ t₀ ×ˢ Metric.ball y R, |c p.1 p.2| ≤ γ)
    (hcont : ContinuousOn (Function.uncurry u) (Icc t₁ t₀ ×ˢ Metric.closedBall y R))
    (hcd : ∀ p ∈ Ioo t₁ t₀ ×ˢ Metric.ball y R, ContDiffAt ℝ 2 (u p.1) p.2)
    (hdiff : ∀ p ∈ Ioo t₁ t₀ ×ˢ Metric.ball y R,
      DifferentiableAt ℝ (fun s ↦ u s p.2) p.1)
    (hsub : ∀ p ∈ Ioo t₁ t₀ ×ˢ Metric.ball y R,
      parabolicNonDivOp a b c u p.1 p.2 ≤ 0)
    (hlt : ∀ p ∈ Icc t₁ t₀ ×ˢ Metric.closedBall y R,
      p ≠ (t₀, x₀) → u p.1 p.2 < u t₀ x₀)
    (hnonneg : 0 ≤ u t₀ x₀)
    {β : EuclideanSpace ℝ ι} (hβ : 0 < ⟪x₀ - y, β⟫) :
    ∃ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ,
      x₀ - s • β ∈ Metric.ball y R ∧ ε * s ≤ u t₀ x₀ - u t₀ (x₀ - s • β) := by
  have hx₀_dist : dist x₀ y = R := mem_sphere.mp hx₀
  have hne : x₀ ≠ y := fun h ↦ by rw [h, dist_self] at hx₀_dist; exact hR.ne hx₀_dist
  have : Nontrivial (EuclideanSpace ℝ ι) := ⟨⟨x₀, y, hne⟩⟩
  set y' := midpoint ℝ y x₀ with hy'
  set r := R / 2 with hr
  set ρ := R / 4 with hρ
  have hr0 : 0 < r := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by linarith
  have hx₀y' : dist x₀ y' = r := by
    rw [hy', dist_comm, dist_midpoint_right, Real.norm_two, dist_comm, hx₀_dist]
    ring
  have hball : ∀ x, dist x y' ≤ r → x ≠ x₀ → x ∈ Metric.ball y R := fun x hx hxx₀ ↦ by
    have hap := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      x y x₀
    rw [← hy', dist_comm y x₀, hx₀_dist] at hap
    have hpos : 0 < dist x x₀ := dist_pos.mpr hxx₀
    rw [mem_ball]
    nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x) (y := y')]
  have hclosed : ∀ x, dist x y' ≤ r → x ∈ Metric.closedBall y R := fun x hx ↦ by
    by_cases hxx₀ : x = x₀
    · rw [hxx₀, mem_closedBall, hx₀_dist]
    · exact ball_subset_closedBall (hball x hx hxx₀)
  set A := Metric.closedBall y' r \ Metric.ball y' ρ with hA
  have hAc : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have hint : ∀ ⦃x⦄, x ∈ interior A →
      x ∈ Metric.ball y R ∧ ρ ≤ dist x y' ∧ dist x y' ≤ r := by
    intro x hx
    have hxB : x ∈ Metric.ball y' r := by
      rw [← interior_closedBall y' hr0.ne']
      exact interior_mono sdiff_subset hx
    have hxA := interior_subset hx
    refine ⟨hball x hxA.1 fun h ↦ ?_, not_lt.mp hxA.2, hxA.1⟩
    rw [h, mem_ball, hx₀y'] at hxB
    exact lt_irrefl _ hxB
  set K₁ := Icc t₁ t₀ ×ˢ Metric.sphere y' ρ
  have hK₁c : IsCompact K₁ := isCompact_Icc.prod (isCompact_sphere y' ρ)
  have hK₁Q : K₁ ⊆ Icc t₁ t₀ ×ˢ Metric.closedBall y R := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨ht, hclosed x (by rw [mem_sphere.mp hx]; exact hρr.le)⟩
  obtain ⟨z₁, hz₁⟩ := (NormedSpace.sphere_nonempty : (Metric.sphere y' ρ).Nonempty ↔ _).mpr hρ0.le
  obtain ⟨⟨t₁', x₁'⟩, ht₁'mem, hmax₁⟩ :=
    hK₁c.exists_isMaxOn ⟨(t₀, z₁), right_mem_Icc.mpr ht₁₀.le, hz₁⟩ (hcont.mono hK₁Q)
  have hmax₁_pt : ∀ t ∈ Icc t₁ t₀, ∀ x ∈ Metric.sphere y' ρ, u t x ≤ u t₁' x₁' :=
    fun t ht x hx ↦ hmax₁ (mk_mem_prod ht hx)
  set m₁ := u t₀ x₀ - u t₁' x₁'
  have hm₁pos : 0 < m₁ := by
    refine sub_pos.mpr (hlt (t₁', x₁') (hK₁Q ht₁'mem) fun h ↦ ?_)
    have hx₁'eq : x₁' = x₀ := congrArg Prod.snd h
    have hdist1 : dist x₁' y' = ρ := mem_sphere.mp ht₁'mem.2
    rw [hx₁'eq, hx₀y'] at hdist1
    exact hρr.ne' hdist1
  have hx₀A : x₀ ∈ A := ⟨mem_closedBall.mpr hx₀y'.le, fun h ↦ by
    rw [mem_ball, hx₀y'] at h
    exact lt_irrefl _ (hρr.trans h)⟩
  have hcontA : ContinuousOn (fun x ↦ u t₁ x) A :=
    hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
      ⟨left_mem_Icc.mpr ht₁₀.le, hclosed x hx.1⟩
  obtain ⟨x₂', hx₂'mem, hmax₂⟩ := hAc.exists_isMaxOn ⟨x₀, hx₀A⟩ hcontA
  have hmax₂_pt : ∀ x ∈ A, u t₁ x ≤ u t₁ x₂' := fun x hx ↦ hmax₂ hx
  set m₂ := u t₀ x₀ - u t₁ x₂'
  have hm₂pos : 0 < m₂ := by
    refine sub_pos.mpr (hlt (t₁, x₂') ⟨left_mem_Icc.mpr ht₁₀.le, hclosed x₂' hx₂'mem.1⟩ fun h ↦ ?_)
    exact ht₁₀.ne (congrArg Prod.fst h)
  set m₀ := min m₁ m₂
  have hm₀pos : 0 < m₀ := lt_min hm₁pos hm₂pos
  set α := 1 + (2 * |Λ| + 2 * r * |β₀| + |γ|) / (4 * lam * ρ ^ 2) with hα
  have hα1 : 1 ≤ α := by
    have hdiv : 0 ≤ (2 * |Λ| + 2 * r * |β₀| + |γ|) / (4 * lam * ρ ^ 2) := by positivity
    linarith
  have hαbig : 2 * |Λ| + 2 * r * |β₀| + |γ| ≤ 4 * lam * ρ ^ 2 * α := by
    have hpos : 0 < 4 * lam * ρ ^ 2 := by positivity
    rw [hα, mul_add, mul_one, mul_div_cancel₀ _ hpos.ne']
    linarith
  set v : EuclideanSpace ℝ ι → ℝ := fun x ↦
    Real.exp (-α * ‖x - y'‖ ^ 2) - Real.exp (-α * r ^ 2) with hv
  have hvcd : ContDiff ℝ 2 v :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).sub contDiff_const
  have hvle : ∀ x, v x ≤ 1 := fun x ↦ by
    have h1 : Real.exp (-α * ‖x - y'‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - y'‖])
    linarith [Real.exp_pos (-α * r ^ 2)]
  set w : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦ u t x + m₀ * v x - u t₀ x₀
  have hwcont : ContinuousOn (Function.uncurry w) (Icc t₁ t₀ ×ˢ A) := by
    have h1 : ContinuousOn (Function.uncurry u) (Icc t₁ t₀ ×ˢ A) :=
      hcont.mono fun p hp ↦ ⟨hp.1, hclosed p.2 hp.2.1⟩
    have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ m₀ * v p.2 - u t₀ x₀)
        (Icc t₁ t₀ ×ˢ A) :=
      ((continuous_const.mul (hvcd.continuous.comp continuous_snd)).sub
        continuous_const).continuousOn
    exact (h1.add h2).congr fun ⟨t, x⟩ _ ↦ by
      simp only [w, Function.uncurry_apply_pair, Pi.add_apply]
      ring
  have hw_le : ∀ ⦃t⦄, t ∈ Icc t₁ t₀ → ∀ ⦃x⦄, x ∈ A → w t x ≤ 0 := by
    refine le_of_parabolicNonDivOp_nonpos_parabolicBoundary (b := b) hAc
      (fun t ht x hx ξ ↦ (mul_nonneg hlam.le (sq_nonneg _)).trans
        (ha (t, x) ⟨ht, (hint hx).1⟩ ξ))
      (fun t ht x hx ↦ hc (t, x) ⟨ht, (hint hx).1⟩) le_rfl hwcont ?_ ?_ ?_ ?_ ?_
    · intro t ht x hx
      have h1 := (hcd (t, x) ⟨ht, (hint hx).1⟩).add (hvcd.contDiffAt.const_smul m₀)
      simpa [w, add_sub_assoc] using h1.sub contDiffAt_const
    · intro t ht x hx
      have h1 := (hdiff (t, x) ⟨ht, (hint hx).1⟩).add (differentiableAt_const (m₀ * v x))
      simpa [w, add_sub_assoc] using h1.sub (differentiableAt_const (u t₀ x₀))
    · intro t ht x hx
      obtain ⟨hxB, hρx, hxr⟩ := hint hx
      have hmem : (t, x) ∈ Ioo t₁ t₀ ×ˢ Metric.ball y R := ⟨ht, hxB⟩
      let gv : ℝ → EuclideanSpace ℝ ι → ℝ := fun _ z ↦
        Real.exp (-α * ‖z - y'‖ ^ 2) - Real.exp (-α * r ^ 2)
      have hw_eq : w = fun s z ↦ (u + m₀ • gv) s z - u t₀ x₀ := rfl
      rw [hw_eq, parabolicNonDivOp_sub_const,
        parabolicNonDivOp_add (hcd (t, x) hmem) (hvcd.contDiffAt.const_smul m₀)
          (hdiff (t, x) hmem) (differentiableAt_const (m₀ * v x)),
        parabolicNonDivOp_smul]
      have hbar := parabolicNonDivOp_barrier_nonpos hlam.le
        (ha (t, x) hmem) (htr (t, x) hmem) (hb (t, x) hmem) (hc (t, x) hmem)
        (hcγ (t, x) hmem) hρ0.le (by rwa [← dist_eq_norm]) (by rwa [← dist_eq_norm]) hα1 hαbig
      have h1 : parabolicNonDivOp a b c u t x ≤ 0 := hsub (t, x) hmem
      have h2 : m₀ * parabolicNonDivOp a b c gv t x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hm₀pos.le hbar
      have h3 : c t x * u t₀ x₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hc (t, x) hmem) hnonneg
      exact add_nonpos (add_nonpos h1 h2) h3
    · intro x hx
      have huz := hmax₂_pt x hx
      have hmv : m₀ * v x ≤ m₀ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hvle x) hm₀pos.le
      have hm02 : m₀ ≤ u t₀ x₀ - u t₁ x₂' := min_le_right _ _
      exact sub_nonpos.mpr ((add_le_add huz hmv).trans (add_le_of_le_sub_left hm02))
    · intro t ht x hx
      rcases frontier_closedBall_sdiff_ball_subset y' ρ r hx with hxr | hxρ
      · rw [mem_sphere] at hxr
        have hv0 : v x = 0 := by simp only [hv, ← dist_eq_norm, hxr, sub_self]
        change u t x + m₀ * v x - u t₀ x₀ ≤ 0
        rw [hv0, mul_zero, add_zero, sub_nonpos]
        by_cases htx : (t, x) = (t₀, x₀)
        · rcases htx with ⟨rfl, rfl⟩
          exact le_rfl
        · exact (hlt (t, x) ⟨ht, hclosed x hxr.le⟩ htx).le
      · have huz := hmax₁_pt t ht x hxρ
        have hmv : m₀ * v x ≤ m₀ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hvle x) hm₀pos.le
        have hm01 : m₀ ≤ u t₀ x₀ - u t₁' x₁' := min_le_left _ _
        exact sub_nonpos.mpr ((add_le_add huz hmv).trans (add_le_of_le_sub_left hm01))
  obtain ⟨hδ, hob⟩ := oblique_step_mem_annulus hR hx₀ hβ
  refine ⟨(1 / 2 : ℝ) * m₀ * α * Real.exp (-α * r ^ 2) * ⟪x₀ - y, β⟫,
    by positivity, _, hδ, fun s hs ↦ ?_⟩
  obtain ⟨hmem_ball, hmem_A, hdiff_sq⟩ := hob s hs
  refine ⟨hmem_ball, ?_⟩
  have hw_s := hw_le (right_mem_Icc.mpr ht₁₀.le) hmem_A
  simp only [w] at hw_s
  have hv_lb : (1 / 2 : ℝ) * α * Real.exp (-α * r ^ 2) * ⟪x₀ - y, β⟫ * s ≤
      v (x₀ - s • β) := by
    set z := α * (r ^ 2 - ‖(x₀ - s • β) - y'‖ ^ 2)
    have hexp : Real.exp (-α * ‖(x₀ - s • β) - y'‖ ^ 2) =
        Real.exp (-α * r ^ 2) * Real.exp z := by
      rw [← Real.exp_add]
      congr 1
      simp only [z]
      ring
    have h1 := Real.add_one_le_exp z
    have h2 : (1 / 2 : ℝ) * α * ⟪x₀ - y, β⟫ * s ≤ z := by
      have hmul := mul_le_mul_of_nonneg_left hdiff_sq (zero_le_one.trans hα1)
      simp only [z, r, y']
      linarith
    simp only [hv, hexp]
    nlinarith [Real.exp_pos (-α * r ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left hv_lb hm₀pos.le]

/-- **Quantitative parabolic Hopf boundary-point lemma in oblique directions.**

On the parabolic half-cylinder `Q = Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R` with open interior
`Q₀ = Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R` (`0 < R`, `x₀ ∈ Metric.sphere y R`, `0 < t₀`), suppose
that on `Q₀`:
* `a` is uniformly elliptic (`lam * ‖ξ‖ ^ 2 ≤ (a t x).toQuadraticForm' ξ` with `0 < lam`) and
  has bounded trace (`(a t x).trace ≤ Λ`),
* the drift and zeroth-order coefficients are bounded (`‖b t x‖ ≤ β₀` and `|c t x| ≤ γ`),
* `u` is continuous on `Q`, `C²` in space and differentiable in time on `Q₀`, and satisfies
  `parabolicNonDivOp a b c u t x ≤ 0` on `Q₀`,
* `u` attains a strict maximum over `Q` at `(t₀, x₀)` (`u t x < u t₀ x₀` for `(t, x) ≠ (t₀, x₀)`),
* and either `c = 0` on `Q₀`, or `c ≤ 0` on `Q₀` with `0 ≤ u t₀ x₀`, or `u t₀ x₀ = 0`.

Then for every outward oblique vector `β` (`0 < ⟪x₀ - y, β⟫`), there exist `ε > 0` and `δ > 0`
such that `x₀ - s • β ∈ Metric.ball y R` and `ε * s ≤ u t₀ x₀ - u t₀ (x₀ - s • β)` for all
`s ∈ Ioo 0 δ`. -/
theorem exists_pos_mul_le_sub_of_parabolic_hopf
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {y x₀ : EuclideanSpace ℝ ι} {R t₀ lam Λ β₀ γ : ℝ}
    (hR : 0 < R) (hx₀ : x₀ ∈ Metric.sphere y R) (ht₀ : 0 < t₀) (hlam : 0 < lam)
    (ha : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ)
    (htr : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ)
    (hb : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀)
    (hcγ : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, |c p.1 p.2| ≤ γ)
    (hcont : ContinuousOn (Function.uncurry u) (Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R))
    (hcd : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ContDiffAt ℝ 2 (u p.1) p.2)
    (hdiff : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R,
      DifferentiableAt ℝ (fun s ↦ u s p.2) p.1)
    (hsub : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R,
      parabolicNonDivOp a b c u p.1 p.2 ≤ 0)
    (hlt : ∀ p ∈ Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R,
      p ≠ (t₀, x₀) → u p.1 p.2 < u t₀ x₀)
    (hsign : (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 = 0) ∨
      ((∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 ≤ 0) ∧ 0 ≤ u t₀ x₀) ∨
      u t₀ x₀ = 0)
    {β : EuclideanSpace ℝ ι} (hβ : 0 < ⟪x₀ - y, β⟫) :
    ∃ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ,
      x₀ - s • β ∈ Metric.ball y R ∧ ε * s ≤ u t₀ x₀ - u t₀ (x₀ - s • β) := by
  have ht₁₀ : t₀ / 2 < t₀ := half_lt_self ht₀
  rcases hsign with hc0 | ⟨hc, hnonneg⟩ | hzero
  · obtain ⟨ε, hε, δ, hδ, h⟩ := exists_pos_mul_le_sub_of_parabolic_hopf_core
      (u := fun t x ↦ u t x - u t₀ x₀) hR hx₀ ht₁₀ hlam ha htr hb
      (fun p hp ↦ (hc0 p hp).le) hcγ
      (hcont.sub continuousOn_const)
      (fun p hp ↦ (hcd p hp).sub contDiffAt_const)
      (fun p hp ↦ (hdiff p hp).sub (differentiableAt_const _))
      (fun p hp ↦ by
        rw [parabolicNonDivOp_sub_const, hc0 p hp, zero_mul, add_zero]
        exact hsub p hp)
      (fun p hp hne ↦ sub_lt_sub_right (hlt p hp hne) _)
      (sub_self _).ge hβ
    exact ⟨ε, hε, δ, hδ, fun s hs ↦ by simpa only [sub_sub_sub_cancel_right] using h s hs⟩
  · exact exists_pos_mul_le_sub_of_parabolic_hopf_core hR hx₀ ht₁₀ hlam ha htr hb hc hcγ
      hcont hcd hdiff hsub hlt hnonneg hβ
  · refine exists_pos_mul_le_sub_of_parabolic_hopf_core (c := fun t x ↦ min (c t x) 0) (γ := γ)
      hR hx₀ ht₁₀ hlam ha htr hb (fun _ _ ↦ min_le_right _ _)
      (fun p hp ↦ ?_) hcont hcd hdiff (fun p hp ↦ ?_) hlt hzero.ge hβ
    · have hcx := hcγ p hp
      rcases le_total (c p.1 p.2) 0 with hle | hge
      · simpa [min_eq_left hle] using hcx
      · simpa [min_eq_right hge] using (abs_nonneg (c p.1 p.2)).trans hcx
    · have hu : u p.1 p.2 ≤ 0 := by
        have hmemQ : p ∈ Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R :=
          ⟨Ioo_subset_Icc_self hp.1, ball_subset_closedBall hp.2⟩
        have hne : p ≠ (t₀, x₀) := fun h ↦ hp.1.2.ne (congrArg Prod.fst h)
        exact hzero ▸ (hlt p hmemQ hne).le
      have hmul : c p.1 p.2 * u p.1 p.2 ≤ min (c p.1 p.2) 0 * u p.1 p.2 :=
        mul_le_mul_of_nonpos_right (min_le_left _ _) hu
      have hP := hsub p hp
      simp only [parabolicNonDivOp_apply] at hP ⊢
      linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Deduction of positive left directional derivative from a linear growth bound along `-s • β`. -/
private lemma pos_of_leftDeriv_of_linear_growth
    {f : EuclideanSpace ℝ ι → ℝ} {x₀ β : EuclideanSpace ℝ ι} {ε δ d : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (h : ∀ s ∈ Ioo 0 δ, ε * s ≤ f x₀ - f (x₀ - s • β))
    (hd : HasDerivWithinAt (fun s : ℝ ↦ f (x₀ + s • β)) d (Iio 0) 0) :
    0 < d := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [sdiff_eq_left.mpr (disjoint_singleton_right.mpr (lt_irrefl (0 : ℝ)))] at hslope
  refine hε.trans_le (ge_of_tendsto hslope ?_)
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)] with s hs
  have hmem : -s ∈ Ioo 0 δ := ⟨neg_pos.mpr hs.2, by linarith [hs.1]⟩
  have h' := h (-s) hmem
  rw [neg_smul, sub_neg_eq_add] at h'
  rw [slope_def_field, zero_smul, add_zero, sub_zero, le_div_iff_of_neg hs.2]
  linarith

omit [DecidableEq ι] in
/-- Deduction of positive within-set Fréchet derivative from interior ball membership and a linear
growth bound along `-s • β`. -/
private lemma pos_of_hasFDerivWithinAt_of_linear_growth
    {f : EuclideanSpace ℝ ι → ℝ} {y x₀ β : EuclideanSpace ℝ ι} {R ε δ : ℝ}
    {S : Set (EuclideanSpace ℝ ι)} {L : EuclideanSpace ℝ ι →L[ℝ] ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (h : ∀ s ∈ Ioo 0 δ, x₀ - s • β ∈ Metric.ball y R ∧ ε * s ≤ f x₀ - f (x₀ - s • β))
    (hS : Metric.closedBall y R ⊆ S) (hL : HasFDerivWithinAt f L S x₀) :
    0 < L β := by
  have hline : HasDerivWithinAt (fun s : ℝ ↦ x₀ + s • β) β (Ioo (-δ) 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const β).const_add x₀ |>.hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ ↦ x₀ + s • β) (Ioo (-δ) 0) S := by
    intro s hs
    have hmem : -s ∈ Ioo 0 δ := ⟨neg_pos.mpr hs.2, by linarith [hs.1]⟩
    have hball := (h (-s) hmem).1
    rw [neg_smul, sub_neg_eq_add] at hball
    exact hS (ball_subset_closedBall hball)
  have hd : HasDerivWithinAt (fun s : ℝ ↦ f (x₀ + s • β)) (L β) (Iio 0) 0 :=
    (hL.comp_hasDerivWithinAt_of_eq 0 hline hmaps (by simp)).mono_of_mem_nhdsWithin
      (Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ))
  exact pos_of_leftDeriv_of_linear_growth hε hδ (fun s hs ↦ (h s hs).2) hd

/-- **Parabolic Hopf boundary-point lemma, left directional derivative form.**

Under the hypotheses of `exists_pos_mul_le_sub_of_parabolic_hopf` with `0 < ⟪x₀ - y, β⟫`, if
`s ↦ u t₀ (x₀ + s • β)` admits a left derivative `d` at `0`, then `0 < d`. -/
theorem pos_of_leftDeriv_parabolic_hopf
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {y x₀ : EuclideanSpace ℝ ι} {R t₀ lam Λ β₀ γ : ℝ}
    (hR : 0 < R) (hx₀ : x₀ ∈ Metric.sphere y R) (ht₀ : 0 < t₀) (hlam : 0 < lam)
    (ha : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ)
    (htr : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ)
    (hb : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀)
    (hcγ : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, |c p.1 p.2| ≤ γ)
    (hcont : ContinuousOn (Function.uncurry u) (Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R))
    (hcd : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ContDiffAt ℝ 2 (u p.1) p.2)
    (hdiff : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R,
      DifferentiableAt ℝ (fun s ↦ u s p.2) p.1)
    (hsub : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R,
      parabolicNonDivOp a b c u p.1 p.2 ≤ 0)
    (hlt : ∀ p ∈ Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R,
      p ≠ (t₀, x₀) → u p.1 p.2 < u t₀ x₀)
    (hsign : (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 = 0) ∨
      ((∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 ≤ 0) ∧ 0 ≤ u t₀ x₀) ∨
      u t₀ x₀ = 0)
    {β : EuclideanSpace ℝ ι} (hβ : 0 < ⟪x₀ - y, β⟫)
    {d : ℝ} (hd : HasDerivWithinAt (fun s : ℝ ↦ u t₀ (x₀ + s • β)) d (Iio 0) 0) :
    0 < d := by
  obtain ⟨ε, hε, δ, hδ, h⟩ := exists_pos_mul_le_sub_of_parabolic_hopf hR hx₀ ht₀ hlam ha htr hb
    hcγ hcont hcd hdiff hsub hlt hsign hβ
  exact pos_of_leftDeriv_of_linear_growth hε hδ (fun s hs ↦ (h s hs).2) hd

/-- **Parabolic Hopf boundary-point lemma, within-set Fréchet derivative form.**

Under the hypotheses of `exists_pos_mul_le_sub_of_parabolic_hopf` with `0 < ⟪x₀ - y, β⟫`, if
`Metric.closedBall y R ⊆ S` and `u t₀` has within-`S` Fréchet derivative `L` at `x₀`, then
`0 < L β`. -/
theorem pos_of_hasFDerivWithinAt_parabolic_hopf
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {y x₀ : EuclideanSpace ℝ ι} {R t₀ lam Λ β₀ γ : ℝ}
    (hR : 0 < R) (hx₀ : x₀ ∈ Metric.sphere y R) (ht₀ : 0 < t₀) (hlam : 0 < lam)
    (ha : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ)
    (htr : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ)
    (hb : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀)
    (hcγ : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, |c p.1 p.2| ≤ γ)
    (hcont : ContinuousOn (Function.uncurry u) (Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R))
    (hcd : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ContDiffAt ℝ 2 (u p.1) p.2)
    (hdiff : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R,
      DifferentiableAt ℝ (fun s ↦ u s p.2) p.1)
    (hsub : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R,
      parabolicNonDivOp a b c u p.1 p.2 ≤ 0)
    (hlt : ∀ p ∈ Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R,
      p ≠ (t₀, x₀) → u p.1 p.2 < u t₀ x₀)
    (hsign : (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 = 0) ∨
      ((∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 ≤ 0) ∧ 0 ≤ u t₀ x₀) ∨
      u t₀ x₀ = 0)
    {β : EuclideanSpace ℝ ι} (hβ : 0 < ⟪x₀ - y, β⟫)
    {S : Set (EuclideanSpace ℝ ι)} {L : EuclideanSpace ℝ ι →L[ℝ] ℝ}
    (hS : Metric.closedBall y R ⊆ S) (hL : HasFDerivWithinAt (u t₀) L S x₀) :
    0 < L β := by
  obtain ⟨ε, hε, δ, hδ, h⟩ := exists_pos_mul_le_sub_of_parabolic_hopf hR hx₀ ht₀ hlam ha htr hb
    hcγ hcont hcd hdiff hsub hlt hsign hβ
  exact pos_of_hasFDerivWithinAt_of_linear_growth hε hδ h hS hL

/-- **Sharp parabolic Hopf lemma for `c ≤ 0` and strictly positive maximum.**

When `c(t, x) ≤ 0` on `Q₀` and `0 < u t₀ x₀` strictly, continuity of `u` at `(t₀, x₀)` keeps `u > 0`
on a smaller interior touching parabolic cylinder, so no lower bound on `c` is required. -/
theorem exists_pos_mul_le_sub_of_parabolic_hopf_of_pos
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {y x₀ : EuclideanSpace ℝ ι} {R t₀ lam Λ β₀ : ℝ}
    (hR : 0 < R) (hx₀ : x₀ ∈ Metric.sphere y R) (ht₀ : 0 < t₀) (hlam : 0 < lam)
    (ha : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ)
    (htr : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ)
    (hb : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀)
    (hc : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 ≤ 0)
    (hcont : ContinuousOn (Function.uncurry u) (Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R))
    (hcd : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ContDiffAt ℝ 2 (u p.1) p.2)
    (hdiff : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R,
      DifferentiableAt ℝ (fun s ↦ u s p.2) p.1)
    (hsub : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R,
      parabolicNonDivOp a b c u p.1 p.2 ≤ 0)
    (hlt : ∀ p ∈ Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R,
      p ≠ (t₀, x₀) → u p.1 p.2 < u t₀ x₀)
    (hpos : 0 < u t₀ x₀)
    {β : EuclideanSpace ℝ ι} (hβ : 0 < ⟪x₀ - y, β⟫) :
    ∃ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ,
      x₀ - s • β ∈ Metric.ball y R ∧ ε * s ≤ u t₀ x₀ - u t₀ (x₀ - s • β) := by
  have hx₀_dist : dist x₀ y = R := mem_sphere.mp hx₀
  have hx₀Q : (t₀, x₀) ∈ Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R :=
    ⟨right_mem_Icc.mpr (half_lt_self ht₀).le, sphere_subset_closedBall hx₀⟩
  obtain ⟨η, hη, hηu⟩ := Metric.continuousWithinAt_iff.mp (hcont (t₀, x₀) hx₀Q) (u t₀ x₀) hpos
  set R₁ := min (R / 2) (η / 4) with hR₁
  have hR₁0 : 0 < R₁ := lt_min (by positivity) (by positivity)
  have hR₁R : R₁ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  set y₁ := x₀ + (R₁ / R) • (y - x₀) with hy₁
  have hx₀y₁ : x₀ ∈ Metric.sphere y₁ R₁ := by
    rw [mem_sphere, dist_eq_norm, hy₁]
    have hdiff_vec : x₀ - (x₀ + (R₁ / R) • (y - x₀)) = (R₁ / R) • (x₀ - y) := by module
    rw [hdiff_vec, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, hx₀_dist,
      div_mul_cancel₀ _ hR.ne']
  have hy₁y : dist y₁ y = R - R₁ := by
    rw [dist_eq_norm, hy₁]
    have hdiff_vec : x₀ + (R₁ / R) • (y - x₀) - y = (1 - R₁ / R) • (x₀ - y) := by module
    have h1_nonneg : 0 ≤ 1 - R₁ / R := sub_nonneg.mpr ((div_le_one hR).mpr hR₁R.le)
    rw [hdiff_vec, norm_smul, Real.norm_of_nonneg h1_nonneg, ← dist_eq_norm, hx₀_dist]
    field_simp
  have hclosed₁ : Metric.closedBall y₁ R₁ ⊆ Metric.closedBall y R := fun x hx ↦ by
    rw [mem_closedBall] at hx ⊢
    linarith [dist_triangle x y₁ y]
  have hball₁ : Metric.ball y₁ R₁ ⊆ Metric.ball y R := fun x hx ↦ by
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle x y₁ y]
  set t₁ := max (t₀ / 2) (t₀ - η / 2) with ht₁
  have ht₁₀ : t₁ < t₀ := max_lt (half_lt_self ht₀) (by linarith)
  have ht₁_ge : t₀ / 2 ≤ t₁ := le_max_left _ _
  have hQ₁_sub : Icc t₁ t₀ ×ˢ Metric.closedBall y₁ R₁ ⊆
      Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R :=
    prod_mono (Icc_subset_Icc_left ht₁_ge) hclosed₁
  have hQ₁₀_sub : Ioo t₁ t₀ ×ˢ Metric.ball y₁ R₁ ⊆ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R :=
    prod_mono (Ioo_subset_Ioo_left ht₁_ge) hball₁
  have hu_pos : ∀ p ∈ Icc t₁ t₀ ×ˢ Metric.closedBall y₁ R₁, 0 < u p.1 p.2 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hmemQ : (t, x) ∈ Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R := hQ₁_sub ⟨ht, hx⟩
    have hdt : dist t t₀ < η := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      have ht_low : t₀ - η / 2 ≤ t := (le_max_right _ _).trans ht.1
      linarith
    have hdx : dist x x₀ < η := by
      have hx₁ : dist x y₁ ≤ R₁ := mem_closedBall.mp hx
      have hx₀₁ : dist y₁ x₀ = R₁ := dist_comm x₀ y₁ ▸ mem_sphere.mp hx₀y₁
      have hR₁η : R₁ ≤ η / 4 := min_le_right _ _
      linarith [dist_triangle x y₁ x₀]
    have hd_prod : dist (t, x) (t₀, x₀) < η := max_lt hdt hdx
    have hlt_abs := hηu hmemQ hd_prod
    rw [Real.dist_eq, abs_sub_lt_iff] at hlt_abs
    simp only [Function.uncurry_apply_pair] at hlt_abs
    linarith
  have hβ₁ : 0 < ⟪x₀ - y₁, β⟫ := by
    have hdiff_vec : x₀ - y₁ = (R₁ / R) • (x₀ - y) := by rw [hy₁]; module
    rw [hdiff_vec, inner_smul_left, conj_trivial]
    exact mul_pos (div_pos hR₁0 hR) hβ
  obtain ⟨ε, hε, δ, hδ, h⟩ := exists_pos_mul_le_sub_of_parabolic_hopf_core
    (c := 0) (γ := 0) hR₁0 hx₀y₁ ht₁₀ hlam
    (fun p hp ξ ↦ ha p (hQ₁₀_sub hp) ξ)
    (fun p hp ↦ htr p (hQ₁₀_sub hp))
    (fun p hp ↦ hb p (hQ₁₀_sub hp))
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (hcont.mono hQ₁_sub)
    (fun p hp ↦ hcd p (hQ₁₀_sub hp))
    (fun p hp ↦ hdiff p (hQ₁₀_sub hp))
    (fun p hp ↦ by
      have hmem₀ := hQ₁₀_sub hp
      have hmem₁ : p ∈ Icc t₁ t₀ ×ˢ Metric.closedBall y₁ R₁ :=
        ⟨Ioo_subset_Icc_self hp.1, ball_subset_closedBall hp.2⟩
      have hcu : c p.1 p.2 * u p.1 p.2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hc p hmem₀) (hu_pos p hmem₁).le
      have hP := hsub p hmem₀
      simp only [parabolicNonDivOp_apply, Pi.zero_apply, zero_mul, sub_zero] at hP ⊢
      linarith)
    (fun p hp hne ↦ hlt p (hQ₁_sub hp) hne) hpos.le hβ₁
  exact ⟨ε, hε, δ, hδ, fun s hs ↦ ⟨hball₁ (h s hs).1, (h s hs).2⟩⟩

/-- **Sharp parabolic Hopf lemma, within-set Fréchet derivative form for `c ≤ 0` and
`0 < u t₀ x₀`.**

Requires no lower bound on `c`. -/
theorem pos_of_hasFDerivWithinAt_parabolic_hopf_of_pos
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {y x₀ : EuclideanSpace ℝ ι} {R t₀ lam Λ β₀ : ℝ}
    (hR : 0 < R) (hx₀ : x₀ ∈ Metric.sphere y R) (ht₀ : 0 < t₀) (hlam : 0 < lam)
    (ha : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ)
    (htr : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ)
    (hb : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀)
    (hc : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 ≤ 0)
    (hcont : ContinuousOn (Function.uncurry u) (Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R))
    (hcd : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ContDiffAt ℝ 2 (u p.1) p.2)
    (hdiff : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R,
      DifferentiableAt ℝ (fun s ↦ u s p.2) p.1)
    (hsub : ∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R,
      parabolicNonDivOp a b c u p.1 p.2 ≤ 0)
    (hlt : ∀ p ∈ Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R,
      p ≠ (t₀, x₀) → u p.1 p.2 < u t₀ x₀)
    (hpos : 0 < u t₀ x₀)
    {β : EuclideanSpace ℝ ι} (hβ : 0 < ⟪x₀ - y, β⟫)
    {S : Set (EuclideanSpace ℝ ι)} {L : EuclideanSpace ℝ ι →L[ℝ] ℝ}
    (hS : Metric.closedBall y R ⊆ S) (hL : HasFDerivWithinAt (u t₀) L S x₀) :
    0 < L β := by
  obtain ⟨ε, hε, δ, hδ, h⟩ := exists_pos_mul_le_sub_of_parabolic_hopf_of_pos
    hR hx₀ ht₀ hlam ha htr hb hc hcont hcd hdiff hsub hlt hpos hβ
  exact pos_of_hasFDerivWithinAt_of_linear_growth hε hδ h hS hL

end Hopf

section Witnesses

private lemma toQuadraticForm'_one_vec1 (ξ : EuclideanSpace ℝ (Fin 1)) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
  rw [toQuadraticForm'_apply, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one,
    EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq]

private lemma trace_one_vec1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).trace = 1 := by
  simp

private lemma fderiv_fderiv_norm_sub_sq_single (x₀ x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - x₀‖ ^ 2) x
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 2 := by
  have h := fderiv_fderiv_norm_sq_sub_comp_apply (i := fun z : EuclideanSpace ℝ (Fin 1) ↦ z)
    (a := x₀) (x := x) contDiff_id.contDiffAt
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  have h1 : (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 1) ↦ z) =
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    funext fun _ ↦ fderiv_fun_id
  rw [h, h1, fderiv_fun_const]
  simp

/-- **Counterexample to the one-sided zeroth-order bound in the source statement.**

With `y = 0`, `R = 1`, `x₀ = e₀`, `t₀ = 1`, `a = I`, `b = 0`,
`u(t, x) = -(1 - t) - ‖x - x₀‖ ^ 2`, and `c(t, x) = -3 / ((1 - t) + ‖x - x₀‖ ^ 2) ≤ 0`, every
hypothesis of the parabolic Hopf lemma with one-sided upper bound `c(t, x) ≤ 0` holds (including
`u(t₀, x₀) = 0`, `c(t, x) ≤ 0`, and `P u = 0` on `Q₀`), yet `u(t₀, x₀) - u(t₀, x₀ - s e₀) = s ^ 2`
admits no positive linear lower bound `ε * s ≤ s ^ 2` on `(0, δ)`. -/
theorem not_exists_pos_mul_le_sub_of_one_sided_c_bound :
    ∃ (a : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (c u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (y x₀ : EuclideanSpace ℝ (Fin 1)) (R t₀ lam Λ β₀ γ : ℝ)
      (β : EuclideanSpace ℝ (Fin 1)),
      0 < R ∧ x₀ ∈ Metric.sphere y R ∧ 0 < t₀ ∧ 0 < lam ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ (Fin 1),
        lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ) ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ) ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀) ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 ≤ γ) ∧
      ContinuousOn (Function.uncurry u) (Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R) ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ContDiffAt ℝ 2 (u p.1) p.2) ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, DifferentiableAt ℝ (fun s ↦ u s p.2) p.1) ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, parabolicNonDivOp a b c u p.1 p.2 ≤ 0) ∧
      (∀ p ∈ Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R,
        p ≠ (t₀, x₀) → u p.1 p.2 < u t₀ x₀) ∧
      ((∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 = 0) ∨
        ((∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 ≤ 0) ∧ 0 ≤ u t₀ x₀) ∨
        u t₀ x₀ = 0) ∧
      0 < ⟪x₀ - y, β⟫ ∧
      ¬ ∃ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ,
        x₀ - s • β ∈ Metric.ball y R ∧ ε * s ≤ u t₀ x₀ - u t₀ (x₀ - s • β) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let a : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ -(1 - t) - ‖x - x₀‖ ^ 2
  let c : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ -3 / ((1 - t) + ‖x - x₀‖ ^ 2)
  refine ⟨a, b, c, u, 0, x₀, 1, 1, 1, 1, 0, 0, x₀, zero_lt_one, ?_, zero_lt_one, zero_lt_one,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x₀]
  · intro _ _ ξ
    rw [one_mul, toQuadraticForm'_one_vec1]
  · intro _ _
    rw [trace_one_vec1]
  · intro _ _
    simp [b]
  · rintro ⟨t, x⟩ ⟨ht, _⟩
    have hden : 0 ≤ (1 - t) + ‖x - x₀‖ ^ 2 := add_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg _)
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden
  · exact (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      -(1 - p.1) - ‖p.2 - x₀‖ ^ 2).continuousOn
  · intro _ _
    exact (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffAt
  · intro _ _
    fun_prop
  · rintro ⟨t, x⟩ ⟨ht, _⟩
    rw [parabolicNonDivOp_apply]
    have hdt : deriv (fun s ↦ -(1 - s) - ‖x - x₀‖ ^ 2) t = 1 := by
      have hd : HasDerivAt (fun s : ℝ ↦ -(1 - s) - ‖x - x₀‖ ^ 2) (-(0 - 1)) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).neg).sub_const (‖x - x₀‖ ^ 2)
      linarith [hd.deriv]
    have hdx : fderiv ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 1) ↦
        -(1 - t) - ‖z - x₀‖ ^ 2) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = -2 := by
      have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(1 - t) - ‖z - x₀‖ ^ 2) =
          (fun _ ↦ -(1 - t)) +
            (-1 : ℝ) • (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - x₀‖ ^ 2) := by
        ext z
        simp [sub_eq_add_neg]
      rw [heq]
      have hcd1 : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ -(1 - t)) x :=
        contDiffAt_const
      have hcd2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - x₀‖ ^ 2) x :=
        ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
      have hlin := sum_mul_fderiv_fderiv_add_fderiv_add_smul
        (A := (1 : Matrix (Fin 1) (Fin 1) ℝ)) hcd1 hcd2 (-1) 0
      simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, fderiv_fun_const,
        fderiv_zero, Pi.zero_apply, zero_apply, add_zero, zero_add,
        fderiv_fderiv_norm_sub_sq_single, map_zero] at hlin
      linarith
    have hden_pos : 0 < (1 - t) + ‖x - x₀‖ ^ 2 :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2) (sq_nonneg _)
    have hcu : c t x * u t x = 3 := by
      simp only [c, u]
      have hne0 : (1 - t) + ‖x - x₀‖ ^ 2 ≠ 0 := hden_pos.ne'
      field_simp
      ring
    simp only [a, b, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, map_zero]
    linarith
  · rintro ⟨t, x⟩ ⟨ht, _⟩ hne
    have hu0 : u 1 x₀ = 0 := by simp [u]
    rw [hu0]
    by_cases ht1 : t = 1
    · subst ht1
      have hxne : x ≠ x₀ := fun h ↦ hne (by rw [h])
      have hnorm : 0 < ‖x - x₀‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxne)
      simp only [u, sub_self, neg_zero, zero_sub, neg_lt_zero]
      exact hnorm
    · have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
      have htpos : 0 < 1 - t := sub_pos.mpr htlt
      have hsq : 0 ≤ ‖x - x₀‖ ^ 2 := sq_nonneg _
      simp only [u]
      linarith
  · exact Or.inr (Or.inr (by simp [u]))
  · simp [x₀]
  · rintro ⟨ε, hε, δ, hδ, hs⟩
    set s := min (δ / 2) (ε / 2)
    have hs0 : 0 < s := lt_min (by positivity) (by positivity)
    have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hsε : s ≤ ε / 2 := min_le_right _ _
    have hineq := (hs s ⟨hs0, hsδ⟩).2
    have hdiff_u : u 1 x₀ - u 1 (x₀ - s • x₀) = s ^ 2 := by
      simp only [u, sub_self, neg_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_sub, sub_neg_eq_add, zero_add]
      have hsub_eq : x₀ - s • x₀ - x₀ = -s • x₀ := by module
      rw [hsub_eq, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr hs0.le)]
      have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
      rw [hx₀_norm, mul_one]
      ring
    rw [hdiff_u] at hineq
    have hle_s : ε ≤ s := by
      nlinarith
    linarith

/-- **Non-vacuity witness for the quantitative parabolic Hopf lemma.**

On `EuclideanSpace ℝ (Fin 1)` with `y = 0`, `R = 1`, `x₀ = e₀`, `t₀ = 1`, `a = I`, `b = 0`,
`c = -1`, and `u(t, x) = t + ‖x + e₀‖ ^ 2`, every hypothesis of
`exists_pos_mul_le_sub_of_parabolic_hopf` is satisfied (with `lam = 1`, `Λ = 1`, `β₀ = 0`,
`γ = 1`, and `u(t₀, x₀) = 5 > 0`), yielding a concrete linear growth witness along `β = e₀`. -/
theorem parabolicHopfWitness :
    ∃ (a : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (c u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (y x₀ : EuclideanSpace ℝ (Fin 1)) (R t₀ lam Λ β₀ γ : ℝ)
      (β : EuclideanSpace ℝ (Fin 1)),
      0 < R ∧ x₀ ∈ Metric.sphere y R ∧ 0 < t₀ ∧ 0 < lam ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ∀ ξ : EuclideanSpace ℝ (Fin 1),
        lam * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ) ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, (a p.1 p.2).trace ≤ Λ) ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ‖b p.1 p.2‖ ≤ β₀) ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, |c p.1 p.2| ≤ γ) ∧
      ContinuousOn (Function.uncurry u) (Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R) ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, ContDiffAt ℝ 2 (u p.1) p.2) ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, DifferentiableAt ℝ (fun s ↦ u s p.2) p.1) ∧
      (∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, parabolicNonDivOp a b c u p.1 p.2 ≤ 0) ∧
      (∀ p ∈ Icc (t₀ / 2) t₀ ×ˢ Metric.closedBall y R,
        p ≠ (t₀, x₀) → u p.1 p.2 < u t₀ x₀) ∧
      ((∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 = 0) ∨
        ((∀ p ∈ Ioo (t₀ / 2) t₀ ×ˢ Metric.ball y R, c p.1 p.2 ≤ 0) ∧ 0 ≤ u t₀ x₀) ∨
        u t₀ x₀ = 0) ∧
      0 < ⟪x₀ - y, β⟫ ∧
      (∃ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ,
        x₀ - s • β ∈ Metric.ball y R ∧ ε * s ≤ u t₀ x₀ - u t₀ (x₀ - s • β)) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let a : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ (10 : ℝ) • 1
  let b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let c : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ -1
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ t + ‖x - (-x₀)‖ ^ 2
  have hx₀_mem : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by simp [x₀]
  have ha_ell : ∀ p ∈ Ioo ((1 : ℝ) / 2) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ∀ ξ : EuclideanSpace ℝ (Fin 1), 10 * ‖ξ‖ ^ 2 ≤ (a p.1 p.2).toQuadraticForm' ξ := by
    intro _ _ ξ
    dsimp only [a]
    rw [toQuadraticForm'_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← toQuadraticForm'_apply, toQuadraticForm'_one_vec1]
  have htr_le : ∀ p ∈ Ioo ((1 : ℝ) / 2) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (a p.1 p.2).trace ≤ 10 := by
    intro _ _
    dsimp only [a]
    rw [Matrix.trace_smul, smul_eq_mul, trace_one_vec1, mul_one]
  have hb_le : ∀ p ∈ Ioo ((1 : ℝ) / 2) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ‖b p.1 p.2‖ ≤ 0 := fun _ _ ↦ by
    simp [b]
  have hc_abs : ∀ p ∈ Ioo ((1 : ℝ) / 2) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      |c p.1 p.2| ≤ 1 := fun _ _ ↦ by
    simp [c]
  have hcont_u : ContinuousOn (Function.uncurry u)
      (Icc ((1 : ℝ) / 2) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      p.1 + ‖p.2 - (-x₀)‖ ^ 2).continuousOn
  have hcd_u : ∀ p ∈ Ioo ((1 : ℝ) / 2) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ContDiffAt ℝ 2 (u p.1) p.2 := fun _ _ ↦
    (contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffAt
  have hdiff_u : ∀ p ∈ Ioo ((1 : ℝ) / 2) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      DifferentiableAt ℝ (fun s ↦ u s p.2) p.1 := fun _ _ ↦ by
    fun_prop
  have hsub_u : ∀ p ∈ Ioo ((1 : ℝ) / 2) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      parabolicNonDivOp a b c u p.1 p.2 ≤ 0 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    dsimp only
    rw [parabolicNonDivOp_apply]
    have hdt : deriv (fun s ↦ u s x) t = 1 := by
      simp [u]
    have hdx : fderiv ℝ (fderiv ℝ (u t)) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 2 := by
      have heq : u t = (fun _ ↦ t) +
          (1 : ℝ) • (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - (-x₀)‖ ^ 2) := by
        ext z
        simp [u]
      rw [heq]
      have hcd2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - (-x₀)‖ ^ 2) x :=
        ((contDiff_id.sub (contDiff_const (c := -x₀))).norm_sq ℝ).contDiffAt
      have hlin := sum_mul_fderiv_fderiv_add_fderiv_add_smul
        (A := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (contDiffAt_const (c := t)) hcd2 1 0
      simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, fderiv_fun_const,
        fderiv_zero, Pi.zero_apply, zero_apply, add_zero, zero_add,
        fderiv_fderiv_norm_sub_sq_single, map_zero] at hlin
      linarith
    have hnorm_le : ‖x - (-x₀)‖ ≤ 2 := by
      have hx_norm : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
      have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
      have hsub_eq : x - (-x₀) = x + x₀ := sub_neg_eq_add x x₀
      calc ‖x - (-x₀)‖ = ‖x + x₀‖ := by rw [hsub_eq]
        _ ≤ ‖x‖ + ‖x₀‖ := norm_add_le x x₀
        _ ≤ 1 + 1 := by linarith [hx_norm.le]
        _ = 2 := by norm_num
    have hsq_le : ‖x - (-x₀)‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (x - (-x₀))]
    rw [hdt]
    dsimp only [a, b, c]
    simp only [Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      map_zero, sub_zero, neg_one_mul, sub_neg_eq_add]
    rw [hdx]
    dsimp only [u]
    linarith [ht.2]
  have hlt_u : ∀ p ∈ Icc ((1 : ℝ) / 2) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      p ≠ (1, x₀) → u p.1 p.2 < u 1 x₀ := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ hne
    have hx_norm : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
    have hu_top : u 1 x₀ = 5 := by
      have h2 : x₀ - (-x₀) = (2 : ℝ) • x₀ := by module
      simp only [u, h2, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), hx₀_norm]
      norm_num
    have hnorm_le : ‖x - (-x₀)‖ ≤ 2 := by
      have hsub_eq : x - (-x₀) = x + x₀ := sub_neg_eq_add x x₀
      calc ‖x - (-x₀)‖ = ‖x + x₀‖ := by rw [hsub_eq]
        _ ≤ ‖x‖ + ‖x₀‖ := norm_add_le x x₀
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    have hsq_le : ‖x - (-x₀)‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (x - (-x₀))]
    rw [hu_top]
    by_cases ht1 : t = 1
    · subst ht1
      have hxne : x ≠ x₀ := fun h ↦ hne (by rw [h])
      have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      have hx_coord_sq : (x 0) ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hx_sq
        exact hx_sq
      have hx_coord_lt : x 0 < 1 := by
        by_contra hge
        have hx01 : x 0 = 1 := by nlinarith
        exact hxne (PiLp.ext fun i ↦ by fin_cases i; simpa [x₀] using hx01)
      have hsq_lt : ‖x - (-x₀)‖ ^ 2 < 4 := by
        have hsub_eq : x - (-x₀) = x + x₀ := sub_neg_eq_add x x₀
        rw [hsub_eq, norm_add_sq_real, hx₀_norm]
        have hinner : ⟪x, x₀⟫ = x 0 := by
          simp [x₀, EuclideanSpace.inner_single_right]
        have hxn2 : ‖x‖ ^ 2 = (x 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        nlinarith
      dsimp only [u]
      linarith
    · have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
      dsimp only [u]
      linarith
  have hsign_u : (∀ p ∈ Ioo ((1 : ℝ) / 2) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      c p.1 p.2 = 0) ∨
      ((∀ p ∈ Ioo ((1 : ℝ) / 2) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        c p.1 p.2 ≤ 0) ∧ 0 ≤ u 1 x₀) ∨
      u 1 x₀ = 0 := by
    refine Or.inr (Or.inl ⟨fun _ _ ↦ by norm_num [c], ?_⟩)
    have h0 : (0 : ℝ) ≤ 1 := zero_le_one
    have hsq : 0 ≤ ‖x₀ - (-x₀)‖ ^ 2 := sq_nonneg _
    dsimp only [u]
    linarith
  have hβ_pos : 0 < ⟪x₀ - (0 : EuclideanSpace ℝ (Fin 1)), x₀⟫ := by simp [x₀]
  exact ⟨a, b, c, u, 0, x₀, 1, 1, 10, 10, 0, 1, x₀, zero_lt_one, hx₀_mem, zero_lt_one,
    by norm_num, ha_ell, htr_le, hb_le, hc_abs, hcont_u, hcd_u, hdiff_u, hsub_u, hlt_u, hsign_u,
    hβ_pos, exists_pos_mul_le_sub_of_parabolic_hopf zero_lt_one hx₀_mem zero_lt_one (by norm_num)
      ha_ell htr_le hb_le hc_abs hcont_u hcd_u hdiff_u hsub_u hlt_u hsign_u hβ_pos⟩

end Witnesses

end ParabolicPDE
