module

public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic
public import PaperLib.Geometry.EuclideanConeSurface.ConicalMetric
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Marked Riemann Surfaces, Riemann Theta Functions, and Verlinde Potentials

This module develops the Siegel period quadratic form, Riemann theta series, global holomorphic
`1`-forms with canonical Abel path primitives, and the canonical structure of a marked closed
Riemann surface supporting Fay--Verlinde prime-form potentials and Bergman densities.

## Main definitions

- `PaperLib.RiemannSurface.abelPeriodQuadForm`, `PaperLib.RiemannSurface.torusSiegelMatrix`:
  the positive-definite Abel--period quadratic form `(Im w)ᵀ (Im Ω)⁻¹ (Im w)` and the `1 × 1`
  torus Siegel matrix `!![τ]`.
- `PaperLib.RiemannSurface.riemannTheta`: the Riemann theta series `θ(z; Ω)` on Siegel upper
  half-space.
- `PaperLib.RiemannSurface.HolomorphicOneForm`, `PaperLib.RiemannSurface.IsAbelPrimitiveAlong`,
  `PaperLib.RiemannSurface.HasPathIntegral`: global holomorphic `1`-forms and path integrals via
  local antiderivatives.
- `PaperLib.RiemannSurface.MarkedRiemannSurface`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.verlindeLogRatio`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.verlindePhi`: canonical marking with surface-group
  dissection, normalized holomorphic `1`-form basis, branched Abel map, Riemann constants coupled
  to the theta divisor, Bergman density, and conformally covariant prime-form ratio.

## Main results

- `PaperLib.RiemannSurface.abelPeriodQuadForm_neg`,
  `PaperLib.RiemannSurface.abelPeriodQuadForm_nonneg`,
  `PaperLib.RiemannSurface.abelPeriodQuadForm_eq_zero_iff`,
  `PaperLib.RiemannSurface.abelPeriodQuadForm_torusSiegelMatrix`,
  `PaperLib.RiemannSurface.double_unit_integral_sub_sq`: algebraic, positivity, and variance
  properties of the Abel--period quadratic form.
- `PaperLib.RiemannSurface.summable_riemannTheta_term`,
  `PaperLib.RiemannSurface.riemannTheta_zero_dim`, `PaperLib.RiemannSurface.riemannTheta_neg`,
  `PaperLib.RiemannSurface.riemannTheta_torus_half_period_eq_zero`: absolute summability, symmetry,
  and genus-`1` odd half-period vanishing of the Riemann theta series.
- `PaperLib.RiemannSurface.isAbelPrimitiveAlong_unique`,
  `PaperLib.RiemannSurface.HasPathIntegral.unique`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.abelMapOn_continuousOn`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.abelMapOn_sub_eq_pathIntegral`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.not_exists_rescaled_abelForm`: path-integral
  uniqueness, Abel primitive identities on the fundamental polygon, and `a`-period rigidity.
- `PaperLib.RiemannSurface.MarkedRiemannSurface.metricPrimeFormNorm_nonneg`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.verlindePhi_symm`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.verlindePhi_self`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.verlindePhi_eq`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.verlindePhi_of_mem_coneSet`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.verlindePhi_conformal`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.tendsto_verlindePhi_add_log_dist`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.integral_robin_of_verlinde`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.pointwise_robin_of_verlinde`,
  `PaperLib.RiemannSurface.MarkedRiemannSurface.regZetaOne_of_steiner_and_verlinde`: Verlinde
  potential asymptotics, conformal transformation, cone-point convention, and integrated/pointwise
  Robin mass identities.

## References

- J. D. Fay, *Theta Functions on Riemann Surfaces*, Lecture Notes in Mathematics, Vol. 352,
  Springer (1973), Chs. I--II.
- J. D. Fay, *Kernel Functions, Analytic Torsion, and Moduli Spaces*, Memoirs of the American
  Mathematical Society, Vol. 96, No. 464 (1992).
- E. Verlinde and H. Verlinde, *Chiral bosonization, determinants and the string partition
  function*, Nuclear Phys. B **288** (1987), 357--396.
-/

public noncomputable section

open Complex PaperLib.ConicalSurface Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Interval Manifold Matrix UpperHalfPlane

namespace PaperLib.RiemannSurface

/-! ### Abel--Period Quadratic Form and Riemann Theta Function -/

/-- Positive-definite real quadratic form `(Im w)ᵀ (Im Ω)⁻¹ (Im w)` for `Ω ∈ 𝔖_n`. -/
@[expose]
def abelPeriodQuadForm {n : ℕ} (Ω : Matrix.SiegelUpperHalfSpace (Fin n)) (w : Fin n → ℂ) : ℝ :=
  (fun i ↦ (w i).im) ⬝ᵥ (((Ω.1.map Complex.im)⁻¹) *ᵥ (fun i ↦ (w i).im))

/-- `abelPeriodQuadForm Ω (-w) = abelPeriodQuadForm Ω w`. -/
@[simp, grind =]
theorem abelPeriodQuadForm_neg {n : ℕ} (Ω : Matrix.SiegelUpperHalfSpace (Fin n))
    (w : Fin n → ℂ) :
    abelPeriodQuadForm Ω (-w) = abelPeriodQuadForm Ω w := by
  have him : (fun i ↦ ((-w) i).im) = -(fun i ↦ (w i).im) := by ext i; simp
  rw [abelPeriodQuadForm, abelPeriodQuadForm, him, Matrix.mulVec_neg, dotProduct_neg,
    neg_dotProduct, neg_neg]

private theorem posDef_im_inv {n : ℕ} (Ω : Matrix.SiegelUpperHalfSpace (Fin n)) :
    ((Ω.1.map Complex.im)⁻¹).PosDef :=
  Ω.isSiegelUpperHalf.posDef_im.inv

/-- Nonnegativity of `abelPeriodQuadForm Ω w` for every `Ω ∈ 𝔖_n` and `w : Fin n → ℂ`. -/
theorem abelPeriodQuadForm_nonneg {n : ℕ} (Ω : Matrix.SiegelUpperHalfSpace (Fin n))
    (w : Fin n → ℂ) :
    0 ≤ abelPeriodQuadForm Ω w := by
  rw [abelPeriodQuadForm]
  by_cases him : (fun i ↦ (w i).im) = 0
  · simp [him]
  · exact ((posDef_im_inv Ω).dotProduct_mulVec_pos him).le

/-- `abelPeriodQuadForm Ω w = 0` if and only if every coordinate of `w` is real. -/
theorem abelPeriodQuadForm_eq_zero_iff {n : ℕ} (Ω : Matrix.SiegelUpperHalfSpace (Fin n))
    (w : Fin n → ℂ) :
    abelPeriodQuadForm Ω w = 0 ↔ ∀ j : Fin n, (w j).im = 0 := by
  constructor
  · intro h0 j
    by_contra hj
    have hne : (fun i ↦ (w i).im) ≠ 0 := fun hfun ↦ hj (congrFun hfun j)
    have hpos : 0 < abelPeriodQuadForm Ω w := by
      rw [abelPeriodQuadForm]
      simpa using (posDef_im_inv Ω).dotProduct_mulVec_pos hne
    linarith
  · intro him
    have hfun : (fun i ↦ (w i).im) = 0 := funext him
    rw [abelPeriodQuadForm, hfun, zero_dotProduct]

/-- `1 × 1` Siegel period matrix `!![τ]` associated to `τ : ℍ`. -/
@[expose]
def torusSiegelMatrix (τ : ℍ) : Matrix.SiegelUpperHalfSpace (Fin 1) where
  val := Matrix.of fun _ _ ↦ (τ : ℂ)
  isSymm := by ext i j; rfl
  posDef_im := by
    refine ((Matrix.isSiegelUpperHalf_iff_dotProduct_mulVec
      (τ := Matrix.of fun _ _ : Fin 1 ↦ (τ : ℂ))).mpr
      ⟨by ext i j; rfl, by ext i j; rfl, fun x hx ↦ ?_⟩).posDef_im
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      rw [Fin.eq_zero i]
      exact h0
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_one,
      UpperHalfPlane.coe_im]
    nlinarith [τ.im_pos, sq_pos_of_ne_zero hx0]

/-- Explicit evaluation `(w 0).im ^ 2 / τ.im` of `abelPeriodQuadForm (torusSiegelMatrix τ)`. -/
theorem abelPeriodQuadForm_torusSiegelMatrix (τ : ℍ) (w : Fin 1 → ℂ) :
    abelPeriodQuadForm (torusSiegelMatrix τ) w = (w 0).im ^ 2 / τ.im := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := (torusSiegelMatrix τ).1.map Complex.im
  let N : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (τ.im)⁻¹
  have hNM : N * M = 1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq]
    have hN0 : N 0 0 = (τ.im)⁻¹ := rfl
    have hM0 : M 0 0 = τ.im := by
      change ((torusSiegelMatrix τ).1.map Complex.im) 0 0 = τ.im
      rw [Matrix.map_apply]
      rfl
    rw [hN0, hM0]
    exact inv_mul_cancel₀ τ.im_ne_zero
  have hinv : M⁻¹ = N := Matrix.inv_eq_left_inv hNM
  rw [abelPeriodQuadForm]
  change (fun i ↦ (w i).im) ⬝ᵥ (M⁻¹ *ᵥ (fun i ↦ (w i).im)) = (w 0).im ^ 2 / τ.im
  rw [hinv]
  simp [N, dotProduct, Matrix.mulVec]
  ring

/-- Exact double unit-interval variance integral `∫₀¹ ∫₀¹ (x - y)² dy dx = 1 / 6`. -/
theorem double_unit_integral_sub_sq :
    ∫ x in (0 : ℝ)..1, (∫ y in (0 : ℝ)..1, (x - y) ^ 2) = (1 : ℝ) / 6 := by
  have hinner : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, (x - y) ^ 2 = (x ^ 3 - (x - 1) ^ 3) / 3 := by
    intro x
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(x - t) ^ 3 / 3) ((x - y) ^ 2) y := by
      intro y _
      have hsub : HasDerivAt (fun t : ℝ ↦ x - t) (0 - 1) y :=
        (hasDerivAt_const y x).sub (hasDerivAt_id' y)
      exact (hsub.pow 3).neg.div_const 3 |>.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun y : ℝ ↦ (x - y) ^ 2) MeasureTheory.volume 0 1 :=
      ((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  simp_rw [hinner]
  have hd2 : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t ^ 4 - (t - 1) ^ 4) / 12) ((x ^ 3 - (x - 1) ^ 3) / 3) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 4 - (t - 1) ^ 4)
        ((4 : ℕ) * x ^ 3 * 1 - (4 : ℕ) * (x - 1) ^ 3 * (1 - 0)) x :=
      ((hasDerivAt_id' x).pow 4).sub (((hasDerivAt_id' x).sub (hasDerivAt_const x 1)).pow 4)
    exact (h1.div_const 12).congr_deriv (by push_cast; ring)
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (x ^ 3 - (x - 1) ^ 3) / 3)
      MeasureTheory.volume 0 1 :=
    (((continuous_id.pow 3).sub ((continuous_id.sub continuous_const).pow 3)).div_const
      3).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hint2]
  norm_num

/-- Standard Riemann theta series `θ(z; Ω) = ∑_{n ∈ ℤ^g} exp(π i nᵀ Ω n + 2π i nᵀ z)` for
`Ω ∈ 𝔖_g` and `z ∈ ℂ^g`. -/
@[expose]
def riemannTheta {n : ℕ} (Ω : Matrix.SiegelUpperHalfSpace (Fin n)) (z : Fin n → ℂ) : ℂ :=
  ∑' k : Fin n → ℤ,
    Complex.exp
      (Real.pi * Complex.I * ((fun j ↦ (k j : ℂ)) ⬝ᵥ (Ω.1 *ᵥ (fun j ↦ (k j : ℂ)))) +
        2 * Real.pi * Complex.I * ((fun j ↦ (k j : ℂ)) ⬝ᵥ z))

private theorem norm_riemannTheta_term {n : ℕ} (Ω : Matrix.SiegelUpperHalfSpace (Fin n))
    (z : Fin n → ℂ) (k : Fin n → ℤ) :
    ‖Complex.exp
        (Real.pi * Complex.I * ((fun j ↦ (k j : ℂ)) ⬝ᵥ (Ω.1 *ᵥ (fun j ↦ (k j : ℂ)))) +
          2 * Real.pi * Complex.I * ((fun j ↦ (k j : ℂ)) ⬝ᵥ z))‖ =
      Real.exp
        (-Real.pi * ((fun j ↦ (k j : ℝ)) ⬝ᵥ ((Ω.1.map Complex.im) *ᵥ (fun j ↦ (k j : ℝ)))) -
          2 * Real.pi * ((fun j ↦ (k j : ℝ)) ⬝ᵥ (fun j ↦ (z j).im))) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : (Real.pi * Complex.I * ((fun j ↦ (k j : ℂ)) ⬝ᵥ (Ω.1 *ᵥ (fun j ↦ (k j : ℂ))))).re =
      -Real.pi * ((fun j ↦ (k j : ℝ)) ⬝ᵥ ((Ω.1.map Complex.im) *ᵥ (fun j ↦ (k j : ℝ)))) := by
    have hmul : (Real.pi * Complex.I *
        ((fun j ↦ (k j : ℂ)) ⬝ᵥ (Ω.1 *ᵥ (fun j ↦ (k j : ℂ))))).re =
        -Real.pi * ((fun j ↦ (k j : ℂ)) ⬝ᵥ (Ω.1 *ᵥ (fun j ↦ (k j : ℂ)))).im := by
      simp [mul_assoc]
    rw [hmul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((k j : ℂ) * ∑ l : Fin n, Ω.1 j l * (k l : ℂ)).im =
      (k j : ℝ) * ∑ l : Fin n, (Ω.1 j l).im * (k l : ℝ)
    rw [show (k j : ℂ) = ((k j : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show (k l : ℂ) = ((k l : ℝ) : ℂ) by norm_cast, mul_comm (Ω.1 j l), Complex.im_ofReal_mul,
      mul_comm]
  have h2 : (2 * Real.pi * Complex.I * ((fun j ↦ (k j : ℂ)) ⬝ᵥ z)).re =
      -(2 * Real.pi * ((fun j ↦ (k j : ℝ)) ⬝ᵥ (fun j ↦ (z j).im))) := by
    have hmul : (2 * Real.pi * Complex.I * ((fun j ↦ (k j : ℂ)) ⬝ᵥ z)).re =
        -2 * Real.pi * ((fun j ↦ (k j : ℂ)) ⬝ᵥ z).im := by
      simp [mul_assoc]
    rw [hmul]
    have him : ((fun j ↦ (k j : ℂ)) ⬝ᵥ z).im = (fun j ↦ (k j : ℝ)) ⬝ᵥ (fun j ↦ (z j).im) := by
      simp only [dotProduct, Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (k j : ℂ) = ((k j : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
    rw [him]
    ring
  rw [Complex.add_re, h1, h2]
  ring

private theorem summable_exp_neg_quad_int {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable (fun m : ℤ ↦ Real.exp (-a * (m : ℝ) ^ 2 + b * |(m : ℝ)|)) := by
  let N : ℕ := Nat.ceil ((b + 1) / a)
  have hdom : ∀ m : ℤ, N < m.natAbs →
      Real.exp (-a * (m : ℝ) ^ 2 + b * |(m : ℝ)|) ≤ (Real.exp (-1)) ^ m.natAbs := by
    intro m hm
    have hm_ge : (b + 1) / a ≤ (m.natAbs : ℝ) := by
      have h1 : (N : ℝ) < (m.natAbs : ℝ) := Nat.cast_lt.mpr hm
      exact (Nat.le_ceil _).trans h1.le
    have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hmul : b + 1 ≤ a * |(m : ℝ)| := by
      rw [habs]
      exact (div_le_iff₀' ha).mp hm_ge
    have hexp : -a * (m : ℝ) ^ 2 + b * |(m : ℝ)| ≤ -(m.natAbs : ℝ) := by
      have hsq : (m : ℝ) ^ 2 = |(m : ℝ)| * |(m : ℝ)| := by rw [← sq_abs (m : ℝ), sq]
      rw [hsq]
      nlinarith [abs_nonneg (m : ℝ), habs]
    calc Real.exp (-a * (m : ℝ) ^ 2 + b * |(m : ℝ)|)
        ≤ Real.exp (-(m.natAbs : ℝ)) := Real.exp_le_exp.mpr hexp
      _ = (Real.exp (-1)) ^ m.natAbs := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hpos : Summable (fun k : ℕ ↦ (Real.exp (-1)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hgeom : Summable (fun m : ℤ ↦ (Real.exp (-1)) ^ m.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simp [Int.natAbs_natCast, hpos]
    · simp [Int.natAbs_neg, Int.natAbs_natCast, hpos]
  refine Summable.of_norm_bounded_eventually hgeom ?_
  rw [Filter.eventually_cofinite]
  have hfin : {m : ℤ | m.natAbs ≤ N}.Finite := by
    refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun m hm ↦ ?_
    have hm' : m.natAbs ≤ N := hm
    exact ⟨by omega, by omega⟩
  refine hfin.subset fun m hm ↦ ?_
  by_contra hgt
  have hm_lt : N < m.natAbs := Nat.lt_of_not_ge (fun hle ↦ hgt hle)
  have hle := hdom m hm_lt
  change ¬ ‖Real.exp (-a * (m : ℝ) ^ 2 + b * |(m : ℝ)|)‖ ≤ (Real.exp (-1)) ^ m.natAbs at hm
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hm
  exact hm hle

private theorem summable_prod_exp_neg_quad {n : ℕ} {a : ℝ} (ha : 0 < a) (b : Fin n → ℝ) :
    Summable (fun k : Fin n → ℤ ↦
      ∏ j : Fin n, Real.exp (-a * (k j : ℝ) ^ 2 + b j * |(k j : ℝ)|)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
      let e : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
        { toFun := fun k ↦ (k 0, Fin.tail k)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun k ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          right_inv := fun p ↦ by ext <;> simp }
      have hhead : Summable (fun m : ℤ ↦ Real.exp (-a * (m : ℝ) ^ 2 + b 0 * |(m : ℝ)|)) :=
        summable_exp_neg_quad_int ha (b 0)
      have htail : Summable (fun k : Fin n → ℤ ↦
          ∏ j : Fin n, Real.exp (-a * (k j : ℝ) ^ 2 + b j.succ * |(k j : ℝ)|)) :=
        ih (fun j ↦ b j.succ)
      have hprod : Summable (fun p : ℤ × (Fin n → ℤ) ↦
          Real.exp (-a * (p.1 : ℝ) ^ 2 + b 0 * |(p.1 : ℝ)|) *
            ∏ j : Fin n, Real.exp (-a * (p.2 j : ℝ) ^ 2 + b j.succ * |(p.2 j : ℝ)|)) :=
        hhead.mul_of_nonneg htail (fun _ ↦ (Real.exp_pos _).le)
          (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      exact ((Equiv.summable_iff e).mpr hprod).congr fun k ↦
        (Fin.prod_univ_succ (fun j : Fin (n + 1) ↦
          Real.exp (-a * (k j : ℝ) ^ 2 + b j * |(k j : ℝ)|))).symm

/-- Absolute summability of the Riemann theta series for every `Ω ∈ 𝔖_n` and `z : Fin n → ℂ`. -/
theorem summable_riemannTheta_term {n : ℕ} (Ω : Matrix.SiegelUpperHalfSpace (Fin n))
    (z : Fin n → ℂ) :
    Summable (fun k : Fin n → ℤ ↦
      Complex.exp
        (Real.pi * Complex.I * ((fun j ↦ (k j : ℂ)) ⬝ᵥ (Ω.1 *ᵥ (fun j ↦ (k j : ℂ)))) +
          2 * Real.pi * Complex.I * ((fun j ↦ (k j : ℂ)) ⬝ᵥ z))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Summable.of_finite
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let f : (Fin (m + 1) → ℝ) → ℝ :=
      fun v ↦ v ⬝ᵥ ((Ω.1.map Complex.im) *ᵥ v)
    have hf_cont : Continuous f := by
      unfold f dotProduct Matrix.mulVec
      fun_prop
    have hs_ne : (sphere (0 : Fin (m + 1) → ℝ) 1).Nonempty := by
      refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_⟩
      rw [mem_sphere_zero_iff_norm, Pi.norm_def]
      have hsup : (Finset.univ.sup fun i : Fin (m + 1) ↦
          ‖(if i = 0 then (1 : ℝ) else 0)‖₊) = 1 := by
        refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
        · split_ifs <;> simp
        · exact Finset.le_sup (f := fun i : Fin (m + 1) ↦
            ‖(if i = 0 then (1 : ℝ) else 0)‖₊) (Finset.mem_univ 0) |>.trans_eq' (by simp)
      simpa [NNReal.coe_eq_one] using hsup
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      (isCompact_sphere (0 : Fin (m + 1) → ℝ) 1).exists_isMinOn hs_ne hf_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hv₀_mem
      norm_num at hv₀_mem
    have hc_pos : 0 < f v₀ := Ω.isSiegelUpperHalf.dotProduct_im_mulVec_pos hv₀_ne
    have hquad : ∀ v : Fin (m + 1) → ℝ, f v₀ * ‖v‖ ^ 2 ≤ f v := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp [f]
      · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hw_mem : (‖v‖⁻¹ • v) ∈ sphere (0 : Fin (m + 1) → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hmin : f v₀ ≤ f (‖v‖⁻¹ • v) := hv₀_min hw_mem
        have hscale : f (‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * f v := by
          simp only [f, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
          ring
        rw [hscale] at hmin
        have hmul := (le_inv_mul_iff₀ (sq_pos_of_pos hnorm_pos)).mp hmin
        linarith
    have ha_pos : 0 < Real.pi * f v₀ / (m + 1 : ℝ) := by positivity
    have hdom := summable_prod_exp_neg_quad (n := m + 1) ha_pos
      (fun j ↦ 2 * Real.pi * |(z j).im|)
    refine Summable.of_norm_bounded hdom fun k ↦ ?_
    rw [norm_riemannTheta_term]
    let kv : Fin (m + 1) → ℝ := fun j ↦ (k j : ℝ)
    have hsum_sq : ∑ j : Fin (m + 1), kv j ^ 2 ≤ (m + 1 : ℝ) * ‖kv‖ ^ 2 := by
      calc ∑ j : Fin (m + 1), kv j ^ 2
          ≤ ∑ _ : Fin (m + 1), ‖kv‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hle : |kv j| ≤ ‖kv‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm kv j
            have hsq := mul_le_mul hle hle (abs_nonneg _) (norm_nonneg _)
            simpa [sq, sq_abs] using hsq
        _ = (m + 1 : ℝ) * ‖kv‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hquad_k : (f v₀ / (m + 1 : ℝ)) * ∑ j : Fin (m + 1), kv j ^ 2 ≤ f kv := by
      have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      calc (f v₀ / (m + 1 : ℝ)) * ∑ j : Fin (m + 1), kv j ^ 2
          ≤ (f v₀ / (m + 1 : ℝ)) * ((m + 1 : ℝ) * ‖kv‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_sq (div_nonneg hc_pos.le hm1.le)
        _ = f v₀ * ‖kv‖ ^ 2 := by field_simp [hm1.ne']
        _ ≤ f kv := hquad kv
    have hlin_k : -(2 * Real.pi * (kv ⬝ᵥ fun j ↦ (z j).im)) ≤
        ∑ j : Fin (m + 1), 2 * Real.pi * |(z j).im| * |kv j| := by
      have hle1 : -(2 * Real.pi * (kv ⬝ᵥ fun j ↦ (z j).im)) ≤
          |2 * Real.pi * (kv ⬝ᵥ fun j ↦ (z j).im)| := neg_le_abs _
      refine hle1.trans ?_
      rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      simp only [dotProduct]
      calc 2 * Real.pi * |∑ j : Fin (m + 1), kv j * (z j).im|
          ≤ 2 * Real.pi * ∑ j : Fin (m + 1), |kv j * (z j).im| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (mul_pos two_pos Real.pi_pos).le
        _ = ∑ j : Fin (m + 1), 2 * Real.pi * |(z j).im| * |kv j| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul]
            ring
    have hexp_le : -Real.pi * f kv - 2 * Real.pi * (kv ⬝ᵥ fun j ↦ (z j).im) ≤
        ∑ j : Fin (m + 1), (-(Real.pi * f v₀ / (m + 1 : ℝ)) * kv j ^ 2 +
          2 * Real.pi * |(z j).im| * |kv j|) := by
      have hq : -Real.pi * f kv ≤
          ∑ j : Fin (m + 1), -(Real.pi * f v₀ / (m + 1 : ℝ)) * kv j ^ 2 := by
        calc -Real.pi * f kv
            ≤ -Real.pi * ((f v₀ / (m + 1 : ℝ)) * ∑ j : Fin (m + 1), kv j ^ 2) := by
              nlinarith [Real.pi_pos]
          _ = ∑ j : Fin (m + 1), -(Real.pi * f v₀ / (m + 1 : ℝ)) * kv j ^ 2 := by
              rw [← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
      rw [Finset.sum_add_distrib]
      linarith
    calc Real.exp (-Real.pi * f kv - 2 * Real.pi * (kv ⬝ᵥ fun j ↦ (z j).im))
        ≤ Real.exp (∑ j : Fin (m + 1), (-(Real.pi * f v₀ / (m + 1 : ℝ)) * kv j ^ 2 +
            2 * Real.pi * |(z j).im| * |kv j|)) := Real.exp_le_exp.mpr hexp_le
      _ = ∏ j : Fin (m + 1), Real.exp (-(Real.pi * f v₀ / (m + 1 : ℝ)) * kv j ^ 2 +
            2 * Real.pi * |(z j).im| * |kv j|) := Real.exp_sum _ _

/-- In genus `0`, `riemannTheta` equals `1`. -/
@[simp]
theorem riemannTheta_zero_dim (Ω : Matrix.SiegelUpperHalfSpace (Fin 0)) (z : Fin 0 → ℂ) :
    riemannTheta Ω z = 1 := by
  rw [riemannTheta, tsum_fintype]
  simp [Finset.univ_unique, dotProduct]

/-- Evenness `riemannTheta Ω (-z) = riemannTheta Ω z`. -/
@[simp, grind =]
theorem riemannTheta_neg {n : ℕ} (Ω : Matrix.SiegelUpperHalfSpace (Fin n)) (z : Fin n → ℂ) :
    riemannTheta Ω (-z) = riemannTheta Ω z := by
  rw [riemannTheta, riemannTheta]
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.neg _
  rw [← e.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  congr 1
  simp only [e, Equiv.neg_apply, Pi.neg_apply, Int.cast_neg, dotProduct, Matrix.mulVec]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg]
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Vanishing of the genus-`1` theta function at the half-period `(1 + τ) / 2`. -/
theorem riemannTheta_torus_half_period_eq_zero (τ : ℍ) :
    riemannTheta (torusSiegelMatrix τ) (fun _ ↦ (1 + (τ : ℂ)) / 2) = 0 := by
  rw [riemannTheta]
  let f : (Fin 1 → ℤ) → ℂ := fun k ↦
    Complex.exp
      (Real.pi * Complex.I *
          ((fun j ↦ (k j : ℂ)) ⬝ᵥ ((torusSiegelMatrix τ).1 *ᵥ (fun j ↦ (k j : ℂ)))) +
        2 * Real.pi * Complex.I * ((fun j ↦ (k j : ℂ)) ⬝ᵥ fun _ ↦ (1 + (τ : ℂ)) / 2))
  let σfun : (Fin 1 → ℤ) → (Fin 1 → ℤ) := fun k _ ↦ -1 - k 0
  let σ : (Fin 1 → ℤ) ≃ (Fin 1 → ℤ) :=
    { toFun := σfun
      invFun := σfun
      left_inv := fun k ↦ by ext i; rw [Fin.eq_zero i]; simp [σfun]
      right_inv := fun k ↦ by ext i; rw [Fin.eq_zero i]; simp [σfun] }
  have hpair : ∀ k : Fin 1 → ℤ, f (σ k) = -f k := by
    intro k
    have hexp_shift :
        (Real.pi * Complex.I *
            ((fun j ↦ ((σ k) j : ℂ)) ⬝ᵥ ((torusSiegelMatrix τ).1 *ᵥ (fun j ↦ ((σ k) j : ℂ)))) +
          2 * Real.pi * Complex.I * ((fun j ↦ ((σ k) j : ℂ)) ⬝ᵥ fun _ ↦ (1 + (τ : ℂ)) / 2)) =
        (Real.pi * Complex.I *
            ((fun j ↦ (k j : ℂ)) ⬝ᵥ ((torusSiegelMatrix τ).1 *ᵥ (fun j ↦ (k j : ℂ)))) +
          2 * Real.pi * Complex.I * ((fun j ↦ (k j : ℂ)) ⬝ᵥ fun _ ↦ (1 + (τ : ℂ)) / 2)) -
          ((2 * (k 0 : ℂ) + 1) * (Real.pi * Complex.I)) := by
      simp only [σ, Equiv.coe_fn_mk, σfun, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
        torusSiegelMatrix, Matrix.of_apply]
      push_cast
      ring
    change Complex.exp _ = -Complex.exp _
    rw [hexp_shift, Complex.exp_sub,
      show (2 * (k 0 : ℂ) + 1) * (Real.pi * Complex.I) =
        ((2 * (k 0 : ℂ) + 1) * Real.pi) * Complex.I by ring,
      Complex.exp_mul_I]
    have hsin : Complex.sin ((2 * (k 0 : ℂ) + 1) * Real.pi) = 0 := by
      have harg : (2 * (k 0 : ℂ) + 1) * (Real.pi : ℂ) = (((2 * k 0 + 1 : ℤ) : ℂ) * Real.pi) := by
        push_cast; ring
      rw [harg, Complex.sin_int_mul_pi]
    have hcos : Complex.cos ((2 * (k 0 : ℂ) + 1) * Real.pi) = -1 := by
      have harg : (2 * (k 0 : ℂ) + 1) * (Real.pi : ℂ) =
          Real.pi + ((k 0 : ℤ) : ℂ) * (2 * Real.pi) := by
        ring
      rw [harg, Complex.cos_add_int_mul_two_pi, Complex.cos_pi]
    rw [hcos, hsin, zero_mul, add_zero, div_neg, div_one]
  have hsum : (∑' k, f k) = -(∑' k, f k) := by
    calc ∑' k, f k
        = ∑' k, f (σ k) := (σ.tsum_eq f).symm
      _ = ∑' k, -f k := tsum_congr hpair
      _ = -(∑' k, f k) := tsum_neg
  have h2 : (2 : ℂ) * (∑' k, f k) = 0 := by linear_combination hsum
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### Global Holomorphic `1`-Forms and Path Integration -/

/-- A global holomorphic `1`-form `ω` on a Riemann surface `X`, given in every chart
`e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X` by a holomorphic coefficient `chartForm e : ℂ → ℂ`
obeying `ω_e(e x) = deriv (e' ∘ e.symm) (e x) * ω_{e'}(e' x)` on chart overlaps. -/
@[ext]
structure HolomorphicOneForm (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] where
  /-- Local holomorphic coordinate coefficient `ω_e(z)` of `ω = ω_e(z) dz`. -/
  chartForm : OpenPartialHomeomorph X ℂ → ℂ → ℂ
  /-- Holomorphicity of `chartForm e` at `e x` for every `x ∈ e.source`. -/
  holomorphic : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source,
    DifferentiableAt ℂ (chartForm e) (e x)
  /-- Holomorphic `1`-form transition law on overlaps `e.source ∩ e'.source`. -/
  coord_change : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X,
    ∀ e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ e'.source,
      chartForm e (e x) = deriv (e' ∘ e.symm) (e x) * chartForm e' (e' x)

/-- Predicate asserting that `F : unitInterval → ℂ` is a continuous Abel primitive of a global
holomorphic `1`-form `ω` along a continuous path `γ : Path p q`: near every parameter
`t : unitInterval`, `F` equals a local holomorphic antiderivative of `ω.chartForm e` composed with
`e ∘ γ` up to an additive constant. -/
@[expose]
def IsAbelPrimitiveAlong {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (ω : HolomorphicOneForm X) {p q : X} (γ : Path p q)
    (F : unitInterval → ℂ) : Prop :=
  Continuous F ∧
  ∀ t : unitInterval, ∃ (e : OpenPartialHomeomorph X ℂ) (r : ℝ) (φ : ℂ → ℂ),
    e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X ∧
    0 < r ∧
    γ t ∈ e.source ∧
    Metric.ball (e (γ t)) r ⊆ e.target ∧
    (∀ z ∈ Metric.ball (e (γ t)) r, HasDerivAt φ (ω.chartForm e z) z) ∧
    ∀ᶠ s in 𝓝 t, γ s ∈ e.source ∧ e (γ s) ∈ Metric.ball (e (γ t)) r ∧
      F s - F t = φ (e (γ s)) - φ (e (γ t))

private theorem transition_differentiableAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {z : ℂ}
    (hz : z ∈ (e₁.symm ⁻¹' e₂.source ∩ e₁.target)) :
    DifferentiableAt ℂ (e₂ ∘ e₁.symm) z := by
  have hmem := (IsManifold.compatible_of_mem_maximalAtlas he₁ he₂).1
  dsimp [contDiffPregroupoid] at hmem
  have hc : ContDiffOn ℂ 1 (e₂ ∘ e₁.symm) (e₁.symm ⁻¹' e₂.source ∩ e₁.target) := by
    simpa [ContDiffOn, Set.inter_comm, OpenPartialHomeomorph.trans_source,
      e₁.symm_source] using hmem
  have hopen : IsOpen (e₁.symm ⁻¹' e₂.source ∩ e₁.target) := by
    rw [inter_comm]
    exact e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
  exact (hc.differentiableOn one_ne_zero z hz).differentiableAt (hopen.mem_nhds hz)

/-- Uniqueness up to an additive constant for Abel primitives along `γ`: if `F₁` and `F₂` satisfy
`IsAbelPrimitiveAlong ω γ` and agree at `0`, then `F₁ = F₂`. -/
theorem isAbelPrimitiveAlong_unique {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {ω : HolomorphicOneForm X} {p q : X} {γ : Path p q}
    {F₁ F₂ : unitInterval → ℂ} (h₁ : IsAbelPrimitiveAlong ω γ F₁)
    (h₂ : IsAbelPrimitiveAlong ω γ F₂) (h0 : F₁ 0 = F₂ 0) : F₁ = F₂ := by
  let D : unitInterval → ℂ := fun t ↦ F₁ t - F₂ t
  have hloc : ∀ t : unitInterval, ∀ᶠ s in 𝓝 t, D s = D t := by
    intro t
    obtain ⟨e₁, r₁, φ₁, he₁, hr₁, ht₁, hball₁, hderiv₁, hev₁⟩ := h₁.2 t
    obtain ⟨e₂, r₂, φ₂, he₂, hr₂, ht₂, _, hderiv₂, hev₂⟩ := h₂.2 t
    let z₀ : ℂ := e₁ (γ t)
    have hcont_tr : ContinuousAt (e₂ ∘ e₁.symm) z₀ := by
      have hz₀ : z₀ ∈ e₁.symm ⁻¹' e₂.source ∩ e₁.target := by
        refine ⟨?_, e₁.map_source ht₁⟩
        rw [mem_preimage, e₁.left_inv ht₁]
        exact ht₂
      exact (transition_differentiableAt he₁ he₂ hz₀).continuousAt
    have hpre_ball : (e₂ ∘ e₁.symm) ⁻¹' Metric.ball (e₂ (γ t)) r₂ ∈ 𝓝 z₀ := by
      apply hcont_tr.preimage_mem_nhds
      change Metric.ball (e₂ (γ t)) r₂ ∈ 𝓝 (e₂ (e₁.symm z₀))
      have hsymm : e₂ (e₁.symm z₀) = e₂ (γ t) := by
        dsimp [z₀]
        rw [e₁.left_inv ht₁]
      rw [hsymm]
      exact Metric.ball_mem_nhds _ hr₂
    have hopen_tr : (e₁.symm ⁻¹' e₂.source ∩ e₁.target) ∈ 𝓝 z₀ := by
      have hopen : IsOpen (e₁.symm ⁻¹' e₂.source ∩ e₁.target) := by
        rw [inter_comm]
        exact e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
      refine hopen.mem_nhds ⟨?_, e₁.map_source ht₁⟩
      rw [mem_preimage, e₁.left_inv ht₁]
      exact ht₂
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Metric.ball_mem_nhds z₀ hr₁)
        (Filter.inter_mem hopen_tr hpre_ball))
    let ψ : ℂ → ℂ := fun z ↦ φ₁ z - φ₂ (e₂ (e₁.symm z))
    have hψ_diff : ∀ w ∈ Metric.ball z₀ δ, DifferentiableAt ℂ ψ w := fun w hw ↦ by
      obtain ⟨hw₁, htr_w, hw₂⟩ := hδ_sub hw
      exact ((hderiv₁ w hw₁).differentiableAt).sub
        (((hderiv₂ _ hw₂).differentiableAt).comp w
          (transition_differentiableAt he₁ he₂ htr_w))
    have hψ_deriv0 : ∀ z ∈ Metric.ball z₀ δ, deriv ψ z = 0 := by
      intro z hz
      obtain ⟨hz₁, htr_z, hz₂⟩ := hδ_sub hz
      have hd₁ : HasDerivAt φ₁ (ω.chartForm e₁ z) z := hderiv₁ z hz₁
      have htr_diff : DifferentiableAt ℂ (e₂ ∘ e₁.symm) z :=
        transition_differentiableAt he₁ he₂ htr_z
      have hd₂ : HasDerivAt φ₂ (ω.chartForm e₂ (e₂ (e₁.symm z))) (e₂ (e₁.symm z)) :=
        hderiv₂ (e₂ (e₁.symm z)) hz₂
      have hcomp : HasDerivAt (fun w ↦ φ₂ (e₂ (e₁.symm w)))
          (ω.chartForm e₂ (e₂ (e₁.symm z)) * deriv (e₂ ∘ e₁.symm) z) z :=
        hd₂.comp z htr_diff.hasDerivAt
      have hdiff_ψ : HasDerivAt ψ
          (ω.chartForm e₁ z - ω.chartForm e₂ (e₂ (e₁.symm z)) * deriv (e₂ ∘ e₁.symm) z) z :=
        hd₁.sub hcomp
      rw [hdiff_ψ.deriv]
      have hx_eq : e₁ (e₁.symm z) = z := e₁.right_inv (hball₁ hz₁)
      have hx_ov : e₁.symm z ∈ e₁.source ∩ e₂.source :=
        ⟨e₁.map_target (hball₁ hz₁), htr_z.1⟩
      have hcc := ω.coord_change e₁ he₁ e₂ he₂ (e₁.symm z) hx_ov
      rw [hx_eq] at hcc
      rw [hcc]
      ring
    have hψ_const : ∀ z ∈ Metric.ball z₀ δ, ψ z = ψ z₀ := fun z hz ↦
      (convex_ball z₀ δ).is_const_of_fderivWithin_eq_zero
        (fun w hw ↦ (hψ_diff w hw).differentiableWithinAt)
        (fun w hw ↦ by
          rw [(hψ_diff w hw).fderivWithin (isOpen_ball.uniqueDiffOn w hw),
            (hψ_diff w hw).hasDerivAt.hasFDerivAt.fderiv, hψ_deriv0 w hw,
            ContinuousLinearMap.toSpanSingleton_zero])
        hz (mem_ball_self hδ_pos)
    have hev_ball : ∀ᶠ s in 𝓝 t, e₁ (γ s) ∈ Metric.ball z₀ δ := by
      have hcont_comp : ContinuousAt (fun s : unitInterval ↦ e₁ (γ s)) t :=
        (e₁.continuousAt ht₁).comp γ.continuous.continuousAt
      exact hcont_comp.preimage_mem_nhds (Metric.ball_mem_nhds z₀ hδ_pos)
    filter_upwards [hev₁, hev₂, hev_ball] with s hs₁ hs₂ hs_ball
    have hφ₂_eq : φ₂ (e₂ (e₁.symm (e₁ (γ s)))) = φ₂ (e₂ (γ s)) := by
      rw [e₁.left_inv hs₁.1]
    have hφ₂_t : φ₂ (e₂ (e₁.symm z₀)) = φ₂ (e₂ (γ t)) := by
      rw [e₁.left_inv ht₁]
    have hps := hψ_const (e₁ (γ s)) hs_ball
    dsimp only [ψ] at hps
    rw [hφ₂_eq, hφ₂_t] at hps
    have hd_sub : D s - D t = (F₁ s - F₁ t) - (F₂ s - F₂ t) := by dsimp [D]; ring
    apply sub_eq_zero.mp
    rw [hd_sub, hs₁.2.2, hs₂.2.2]
    linear_combination hps
  have hconst : IsLocallyConstant D := (IsLocallyConstant.iff_eventually_eq D).mpr hloc
  funext t
  have ht := hconst.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ 0)
  dsimp only [D] at ht
  linear_combination ht + h0

/-- Canonical holomorphic `1`-form path integral `∫_γ ω = val` via Abel primitives along `γ`. -/
@[expose]
def HasPathIntegral {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (ω : HolomorphicOneForm X) {p q : X} (γ : Path p q)
    (val : ℂ) : Prop :=
  ∃ F : unitInterval → ℂ, IsAbelPrimitiveAlong ω γ F ∧ F 1 - F 0 = val

/-- Scaling a `HasPathIntegral` witness by a complex scalar `c`. -/
theorem HasPathIntegral.const_smul {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {ω₁ ω₂ : HolomorphicOneForm X} {p q : X} {γ : Path p q}
    {val c : ℂ} (h : HasPathIntegral ω₁ γ val)
    (hsmul : ∀ e z, ω₂.chartForm e z = c * ω₁.chartForm e z) :
    HasPathIntegral ω₂ γ (c * val) := by
  obtain ⟨F, hF, hval⟩ := h
  refine ⟨fun t ↦ c * F t, ⟨continuous_const.mul hF.1, fun t ↦ ?_⟩, ?_⟩
  · obtain ⟨e, r, φ, he, hr, ht, hball, hderiv, hev⟩ := hF.2 t
    refine ⟨e, r, fun z ↦ c * φ z, he, hr, ht, hball, fun z hz ↦ ?_, hev.mono fun s hs ↦ ?_⟩
    · have hc := (hderiv z hz).const_mul c
      rwa [← hsmul e z] at hc
    · refine ⟨hs.1, hs.2.1, ?_⟩
      linear_combination c * hs.2.2
  · linear_combination c * hval

/-- Uniqueness of `HasPathIntegral`. -/
theorem HasPathIntegral.unique {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {ω : HolomorphicOneForm X} {p q : X} {γ : Path p q} {v₁ v₂ : ℂ}
    (h₁ : HasPathIntegral ω γ v₁) (h₂ : HasPathIntegral ω γ v₂) : v₁ = v₂ := by
  obtain ⟨F₁, hF₁, hv₁⟩ := h₁
  obtain ⟨F₂, hF₂, hv₂⟩ := h₂
  let G₂ : unitInterval → ℂ := fun t ↦ F₂ t - F₂ 0 + F₁ 0
  have hG₂ : IsAbelPrimitiveAlong ω γ G₂ := by
    refine ⟨(hF₂.1.sub continuous_const).add continuous_const, fun t ↦ ?_⟩
    obtain ⟨e, r, φ, he, hr, ht, hb, hd, hev⟩ := hF₂.2 t
    refine ⟨e, r, φ, he, hr, ht, hb, hd, hev.mono fun s hs ↦ ?_⟩
    refine ⟨hs.1, hs.2.1, ?_⟩
    dsimp [G₂]
    linear_combination hs.2.2
  have hG0 : F₁ 0 = G₂ 0 := by dsimp [G₂]; ring
  have heq := isAbelPrimitiveAlong_unique hF₁ hG₂ hG0
  have h1 := congrFun heq 1
  dsimp [G₂] at h1
  calc v₁ = F₁ 1 - F₁ 0 := hv₁.symm
    _ = (F₂ 1 - F₂ 0 + F₁ 0) - F₁ 0 := by rw [h1]
    _ = F₂ 1 - F₂ 0 := by ring
    _ = v₂ := hv₂

/-! ### Canonical `MarkedRiemannSurface` Structure and Verlinde Potential -/

/-- A **marked Riemann surface** `(X, 𝔅, x₀, a, b, 𝒟, ω, 𝒜, K, B, R)` of genus
`g = TauCeti.surfaceGenus X`, recording its Siegel `b`-period matrix `periodMatrix`, canonical
homotopy basis `(basePoint, cycleA, cycleB)` realizing `TauCeti.SurfaceGroup.Orientable g 0 ≃*
FundamentalGroup X basePoint`, dissected simply-connected full-measure fundamental polygon
`fundamentalDomain = (⋃ j, range (cycleA j) ∪ range (cycleB j))ᶜ`, normalized global
holomorphic `1`-form basis `abelForm`, branched Abel map `abelMapOn`, vector of Riemann constants
`riemannConstantOn` coupled to the `riemannTheta` divisor, Bergman metric density
`bergmanDensity`, and conformally covariant coordinate-independent prime-form ratio
`metricPrimeFormNorm`. -/
structure MarkedRiemannSurface (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] where
  /-- Matrix `𝔅 ∈ 𝔖_g` of `b`-periods of normalized holomorphic `1`-forms. -/
  periodMatrix : Matrix.SiegelUpperHalfSpace (Fin (TauCeti.surfaceGenus X))
  /-- Canonical dissection basepoint `x₀ ∈ X`. -/
  basePoint : X
  /-- Canonical `a`-cycles `a_j` (`j : Fin g`) based at `basePoint`. -/
  cycleA : Fin (TauCeti.surfaceGenus X) → Path basePoint basePoint
  /-- Canonical `b`-cycles `b_j` (`j : Fin g`) based at `basePoint`. -/
  cycleB : Fin (TauCeti.surfaceGenus X) → Path basePoint basePoint
  /-- Surface-group marking `S⁺(g, 0) ≃* π₁(X, basePoint)`. -/
  fundamentalGroupEquiv :
    TauCeti.SurfaceGroup.Orientable (TauCeti.surfaceGenus X) 0 ≃*
      FundamentalGroup X basePoint
  /-- Identification of `a_j` with `cycleA j` in `π₁(X, basePoint)`. -/
  fundamentalGroupEquiv_a : ∀ j : Fin (TauCeti.surfaceGenus X),
    fundamentalGroupEquiv (TauCeti.SurfaceGroup.Orientable.a (TauCeti.surfaceGenus X) 0 j) =
      FundamentalGroup.fromPath ⟦cycleA j⟧
  /-- Identification of `b_j` with `cycleB j` in `π₁(X, basePoint)`. -/
  fundamentalGroupEquiv_b : ∀ j : Fin (TauCeti.surfaceGenus X),
    fundamentalGroupEquiv (TauCeti.SurfaceGroup.Orientable.b (TauCeti.surfaceGenus X) 0 j) =
      FundamentalGroup.fromPath ⟦cycleB j⟧
  /-- Dissected open fundamental polygon `𝒟 ⊆ X`. -/
  fundamentalDomain : Set X
  /-- Dissection identity `𝒟 = (⋃ j, range (cycleA j) ∪ range (cycleB j))ᶜ`. -/
  fundamentalDomain_eq_compl_cycles :
    fundamentalDomain =
      (⋃ j : Fin (TauCeti.surfaceGenus X), Set.range (cycleA j) ∪ Set.range (cycleB j))ᶜ
  /-- Openness of `fundamentalDomain`. -/
  isOpen_fundamentalDomain : IsOpen fundamentalDomain
  /-- Simple connectedness of `fundamentalDomain`. -/
  simplyConnectedSpace_fundamentalDomain : SimplyConnectedSpace fundamentalDomain
  /-- Full-measure property of `fundamentalDomain` (`X \ 𝒟` has surface measure `0`). -/
  measure_compl_fundamentalDomain : ∀ g : ConicalConformalMetric X,
    g.areaMeasure (BorelCarrier.val ⁻¹' fundamentalDomainᶜ) = 0
  /-- Normalized global holomorphic `1`-forms `ω_j` (`j : Fin g`) on `X`. -/
  abelForm : Fin (TauCeti.surfaceGenus X) → HolomorphicOneForm X
  /-- Spanning property of `abelForm` in the space of global holomorphic `1`-forms on `X`. -/
  abelForm_spanning : ∀ η : HolomorphicOneForm X,
    ∃ c : Fin (TauCeti.surfaceGenus X) → ℂ,
      ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source,
        η.chartForm e (e x) = ∑ j : Fin (TauCeti.surfaceGenus X),
          c j * (abelForm j).chartForm e (e x)
  /-- `a`-period normalization `∫_{a_j} ω_k = δ_{jk}`. -/
  abelForm_a_period : ∀ j k : Fin (TauCeti.surfaceGenus X),
    HasPathIntegral (abelForm k) (cycleA j) (if j = k then 1 else 0)
  /-- `b`-period normalization `∫_{b_j} ω_k = 𝔅_{jk}`. -/
  abelForm_b_period : ∀ j k : Fin (TauCeti.surfaceGenus X),
    HasPathIntegral (abelForm k) (cycleB j) (periodMatrix.1 j k)
  /-- Riemann bilinear inner-product normalization `(i/2) ∫_X ω_j ∧ \bar{ω}_k = Im 𝔅_{jk}`. -/
  abelForm_riemannBilinear : ∀ g : ConicalConformalMetric X, g.IsSmoothConicalMetric →
    ∀ j k : Fin (TauCeti.surfaceGenus X),
      g.IntegrableOnSurface (fun x ↦
        (g.chartRho (chartAt ℂ x) (chartAt ℂ x x) ^ 2 : ℂ) *
          ((abelForm j).chartForm (chartAt ℂ x) (chartAt ℂ x x) *
            starRingEnd ℂ ((abelForm k).chartForm (chartAt ℂ x) (chartAt ℂ x x)))) ∧
      g.integral (fun x ↦
        (g.chartRho (chartAt ℂ x) (chartAt ℂ x x) ^ 2 : ℂ) *
          ((abelForm j).chartForm (chartAt ℂ x) (chartAt ℂ x x) *
            starRingEnd ℂ ((abelForm k).chartForm (chartAt ℂ x) (chartAt ℂ x x)))) =
        ((periodMatrix.1 j k).im : ℂ)
  /-- Holomorphic Abel map `𝒜 : X → ℂ^g` branched along `X \ 𝒟`. -/
  abelMapOn : X → Fin (TauCeti.surfaceGenus X) → ℂ
  /-- Holomorphicity of `abelMapOn` in charts inside `fundamentalDomain`. -/
  abelMapOn_holomorphic :
    ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ fundamentalDomain,
      ∀ j : Fin (TauCeti.surfaceGenus X),
        DifferentiableAt ℂ (fun w : ℂ ↦ abelMapOn (e.symm w) j) (e x)
  /-- Identification `d 𝒜_j = ω_j` on `fundamentalDomain`. -/
  abelForm_eq_deriv_abelMapOn :
    ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ fundamentalDomain,
      ∀ j : Fin (TauCeti.surfaceGenus X),
        deriv (fun w : ℂ ↦ abelMapOn (e.symm w) j) (e x) = (abelForm j).chartForm e (e x)
  /-- Global uniform boundedness of the chosen branched Abel map representative on `X`. -/
  abelMapOn_bounded : ∃ C : ℝ, ∀ x : X, ∀ j : Fin (TauCeti.surfaceGenus X), ‖abelMapOn x j‖ ≤ C
  /-- Vector of Riemann constants `K^x` on `𝒟`. -/
  riemannConstantOn : X → Fin (TauCeti.surfaceGenus X) → ℂ
  /-- Fay's Proposition 1.1 basepoint shift law `K^x - (g - 1)(𝒜(x) - 𝒜(y)) = K^y` on `𝒟`. -/
  riemannConstantOn_sub : ∀ x ∈ fundamentalDomain, ∀ y ∈ fundamentalDomain,
    riemannConstantOn x -
      (((TauCeti.surfaceGenus X : ℂ) - 1) • (abelMapOn x - abelMapOn y)) =
      riemannConstantOn y
  /-- Riemann's vanishing characterization of `riemannConstantOn x` via the `riemannTheta`
  divisor (`g ≥ 1`). -/
  riemannTheta_eq_zero_iff : 1 ≤ TauCeti.surfaceGenus X →
    ∀ x ∈ fundamentalDomain, ∀ e : Fin (TauCeti.surfaceGenus X) → ℂ,
      riemannTheta periodMatrix e = 0 ↔
        ∃ (p : Fin (TauCeti.surfaceGenus X - 1) → X)
          (γ : ∀ i : Fin (TauCeti.surfaceGenus X - 1), Path x (p i))
          (v : Fin (TauCeti.surfaceGenus X - 1) → Fin (TauCeti.surfaceGenus X) → ℂ)
          (m n : Fin (TauCeti.surfaceGenus X) → ℤ),
          (∀ i k, HasPathIntegral (abelForm k) (γ i) (v i k)) ∧
          e = riemannConstantOn x + (∑ i, v i) + (fun k ↦ (m k : ℂ)) +
            periodMatrix.1 *ᵥ (fun k ↦ (n k : ℂ))
  /-- Bergman metric density `x ↦ 𝔗(x)⁻¹ B(x, x)` on `(X, g)`. -/
  bergmanDensity : ConicalConformalMetric X → X → ℝ
  /-- Chart formula for `bergmanDensity g x` at every smooth point `x ∉ g.coneSet`. -/
  bergmanDensity_eq :
    ∀ (g : ConicalConformalMetric X) (e : OpenPartialHomeomorph X ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X →
      ∀ x ∈ e.source, x ∉ g.coneSet →
        bergmanDensity g x =
          g.chartRho e (e x) ^ 2 *
            ∑ j : Fin (TauCeti.surfaceGenus X), ∑ k : Fin (TauCeti.surfaceGenus X),
              ((periodMatrix.1.map Complex.im)⁻¹ j k) *
                ((abelForm j).chartForm e (e x) *
                  starRingEnd ℂ ((abelForm k).chartForm e (e x))).re
  /-- Integrability and Fay's trace identity `∫_X B(x, x) = g` for smooth-conical `g`. -/
  integral_bergmanDensity : ∀ g : ConicalConformalMetric X, g.IsSmoothConicalMetric →
    g.IntegrableOnSurface (bergmanDensity g) ∧
      g.integral (bergmanDensity g) = (TauCeti.surfaceGenus X : ℝ)
  /-- Coordinate-independent prime-form metric ratio `|E(x, y)| / (ρ(x)^(1/2) ρ(y)^(1/2))` on
  `𝒟 × 𝒟` (extended by `0` on `x = y ∨ x ∈ coneSet ∨ y ∈ coneSet`). -/
  metricPrimeFormNorm : ConicalConformalMetric X → X → X → ℝ
  /-- Symmetry of `metricPrimeFormNorm`. -/
  metricPrimeFormNorm_symm : ∀ (g : ConicalConformalMetric X) (x y : X),
    metricPrimeFormNorm g x y = metricPrimeFormNorm g y x
  /-- Zeroing convention on the diagonal and conical vertices. -/
  metricPrimeFormNorm_eq_zero_of_diag_or_cone : ∀ (g : ConicalConformalMetric X) (x y : X),
    (x = y ∨ x ∈ g.coneSet ∨ y ∈ g.coneSet) → metricPrimeFormNorm g x y = 0
  /-- Strict positivity off the diagonal and conical locus. -/
  metricPrimeFormNorm_pos : ∀ (g : ConicalConformalMetric X) (x y : X),
    x ∉ g.coneSet → y ∉ g.coneSet → x ≠ y → 0 < metricPrimeFormNorm g x y
  /-- Cross-metric conformal weight `(-1/2, -1/2)` covariance of `metricPrimeFormNorm`. -/
  metricPrimeFormNorm_conformal :
    ∀ (g₁ g₂ : ConicalConformalMetric X) (e₁ e₂ : OpenPartialHomeomorph X ℂ),
      e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X → e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X →
      ∀ x ∈ e₁.source, ∀ y ∈ e₂.source,
      x ∉ g₁.coneSet → x ∉ g₂.coneSet → y ∉ g₁.coneSet → y ∉ g₂.coneSet →
      Real.sqrt (g₁.chartRho e₁ (e₁ x)) * Real.sqrt (g₁.chartRho e₂ (e₂ y)) *
        metricPrimeFormNorm g₁ x y =
      Real.sqrt (g₂.chartRho e₁ (e₁ x)) * Real.sqrt (g₂.chartRho e₂ (e₂ y)) *
        metricPrimeFormNorm g₂ x y
  /-- Near-diagonal unit asymptotic `metricPrimeFormNorm g x y / d_g(x, y) → 1` on `𝒟 \ coneSet`. -/
  metricPrimeFormNorm_diag : ∀ (g : ConicalConformalMetric X), g.IsSmoothConicalMetric →
    ∀ y ∈ fundamentalDomain, y ∉ g.coneSet →
    Tendsto (fun x : X ↦ metricPrimeFormNorm g x y / g.geodesicDist x y) (𝓝[≠] y) (𝓝 1)
  /-- Global single-valued continuity of Verlinde's potential off `g.coneSet ∪ {y}`. -/
  verlindePhi_continuousOn : ∀ (g : ConicalConformalMetric X), g.IsSmoothConicalMetric →
    ∀ y ∉ g.coneSet,
      ContinuousOn (fun x : X ↦
        -(1 / (4 * Real.pi)) *
          (2 * Real.log (metricPrimeFormNorm g x y) -
            2 * Real.pi * abelPeriodQuadForm periodMatrix (abelMapOn x - abelMapOn y)))
        ((g.coneSet : Set X) ∪ {y})ᶜ
  /-- Local `C^2` regularity of Verlinde's potential off `g.coneSet ∪ {y}` across all cuts. -/
  verlindePhi_contDiffAt : ∀ (g : ConicalConformalMetric X), g.IsSmoothConicalMetric →
    ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source, ∀ y : X,
      x ∉ g.coneSet → y ∉ g.coneSet → x ≠ y →
      ContDiffAt ℝ 2 (fun w : ℂ ↦
        -(1 / (4 * Real.pi)) *
          (2 * Real.log (metricPrimeFormNorm g (e.symm w) y) -
            2 * Real.pi * abelPeriodQuadForm periodMatrix
              (abelMapOn (e.symm w) - abelMapOn y))) (e x)
  /-- Fay's off-diagonal curvature--Bergman PDE `Δ_x Φ(x, y) = -𝔗(x)⁻¹ B(x, x) - K(x) / (4π)`
  across all cuts on `e.source \ (g.coneSet ∪ {y})`. -/
  verlinde_laplacian_pde : ∀ (g : ConicalConformalMetric X), g.IsSmoothConicalMetric →
    ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X,
      ∀ x ∈ e.source, ∀ y : X,
        x ∉ g.coneSet → y ∉ g.coneSet → x ≠ y →
        g.chartRho e (e x) ^ 2 *
          (planarLaplacian (fun w : ℂ ↦
            ((-(1 / (4 * Real.pi)) *
              (2 * Real.log (metricPrimeFormNorm g (e.symm w) y) -
                2 * Real.pi * abelPeriodQuadForm periodMatrix
                  (abelMapOn (e.symm w) - abelMapOn y)) : ℝ) : ℂ)) (e x)).re =
          -bergmanDensity g x - g.gaussianCurvature x / (4 * Real.pi)
  /-- Global near-diagonal logarithmic asymptotic `Φ(x, y) + log d_g(x, y) / (2π) → 0` at every
  smooth point `y ∉ g.coneSet` (even on `∂𝒟`). -/
  verlindePhi_diag : ∀ (g : ConicalConformalMetric X), g.IsSmoothConicalMetric →
    ∀ y ∉ g.coneSet,
      Tendsto (fun x : X ↦
        -(1 / (4 * Real.pi)) *
          (2 * Real.log (metricPrimeFormNorm g x y) -
            2 * Real.pi * abelPeriodQuadForm periodMatrix (abelMapOn x - abelMapOn y)) +
          Real.log (g.geodesicDist x y) / (2 * Real.pi))
        (𝓝[≠] y) (𝓝 0)
  /-- Conical-vertex asymptotic `Φ(e⁻¹ z, y) + (b_p / (4π)) log ‖z‖ → L` in centered charts at
  `p ∈ g.coneSet`. -/
  verlindePhi_cone_asymp : ∀ (g : ConicalConformalMetric X), g.IsSmoothConicalMetric →
    ∀ p ∈ g.coneSet, ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X,
      p ∈ e.source → e p = 0 → ∀ y ∉ g.coneSet,
      ∃ L : ℝ, Tendsto (fun z : ℂ ↦
        -(1 / (4 * Real.pi)) *
          (2 * Real.log (metricPrimeFormNorm g (e.symm z) y) -
            2 * Real.pi * abelPeriodQuadForm periodMatrix
              (abelMapOn (e.symm z) - abelMapOn y)) +
          (g.coneOrder p / (4 * Real.pi)) * Real.log ‖z‖)
        (𝓝[≠] (0 : ℂ)) (𝓝 L)

namespace MarkedRiemannSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- Continuity of `M.abelMapOn` on `M.fundamentalDomain`, deduced from `M.abelMapOn_holomorphic`. -/
theorem abelMapOn_continuousOn (M : MarkedRiemannSurface X) :
    ContinuousOn M.abelMapOn M.fundamentalDomain := by
  intro x hx
  have hcomp : ∀ j : Fin (TauCeti.surfaceGenus X),
    ContinuousAt (fun z : X ↦ M.abelMapOn z j) x := by
    intro j
    let e := chartAt ℂ x
    have hsrc : x ∈ e.source := mem_chart_source ℂ x
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ M.abelMapOn (e.symm w) j) (e x) :=
      M.abelMapOn_holomorphic e (IsManifold.chart_mem_maximalAtlas x) x ⟨hsrc, hx⟩ j
    have hc : ContinuousAt (fun z : X ↦ M.abelMapOn (e.symm (e z)) j) x :=
      (hd.continuousAt).comp (e.continuousAt hsrc)
    refine hc.congr ?_
    filter_upwards [e.open_source.mem_nhds hsrc] with z hz
    rw [e.left_inv hz]
  exact (continuousAt_pi.mpr hcomp).continuousWithinAt

/-- Along any continuous path `γ` lying entirely in `M.fundamentalDomain`, the difference of the
branched Abel map equals the canonical path integral `HasPathIntegral (M.abelForm j) γ`. -/
theorem abelMapOn_sub_eq_pathIntegral (M : MarkedRiemannSurface X) {p q : X} (γ : Path p q)
    (hγ : ∀ t : unitInterval, γ t ∈ M.fundamentalDomain) (j : Fin (TauCeti.surfaceGenus X)) :
    HasPathIntegral (M.abelForm j) γ (M.abelMapOn q j - M.abelMapOn p j) := by
  refine ⟨fun t ↦ M.abelMapOn (γ t) j, ⟨?_, fun t ↦ ?_⟩, ?_⟩
  · exact ((continuous_apply j).comp_continuousOn M.abelMapOn_continuousOn).comp_continuous
      γ.continuous hγ
  · let e := chartAt ℂ (γ t)
    have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas (γ t)
    have hsrc : γ t ∈ e.source := mem_chart_source ℂ (γ t)
    have hopen_pre : IsOpen (e.symm ⁻¹' (e.source ∩ M.fundamentalDomain) ∩ e.target) := by
      rw [inter_comm]
      exact e.continuousOn_symm.isOpen_inter_preimage e.open_target
        (e.open_source.inter M.isOpen_fundamentalDomain)
    have hmem_z : e (γ t) ∈ e.symm ⁻¹' (e.source ∩ M.fundamentalDomain) ∩ e.target := by
      refine ⟨⟨?_, ?_⟩, e.map_source hsrc⟩
      · rw [e.left_inv hsrc]; exact hsrc
      · rw [e.left_inv hsrc]; exact hγ t
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (hopen_pre.mem_nhds hmem_z)
    let φ : ℂ → ℂ := fun z ↦ M.abelMapOn (e.symm z) j
    refine ⟨e, r, φ, he, hr_pos, hsrc, fun z hz ↦ (hball hz).2, fun z hz ↦ ?_, ?_⟩
    · have hz_dom := (hball hz).1
      have hd := M.abelMapOn_holomorphic e he (e.symm z) hz_dom j
      have heq := M.abelForm_eq_deriv_abelMapOn e he (e.symm z) hz_dom j
      have hrt : e (e.symm z) = z := e.right_inv (hball hz).2
      rw [hrt] at hd heq
      exact heq ▸ hd.hasDerivAt
    · have hev_src : ∀ᶠ s in 𝓝 t, γ s ∈ e.source :=
        γ.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
      have hev_ball : ∀ᶠ s in 𝓝 t, e (γ s) ∈ Metric.ball (e (γ t)) r :=
        ((e.continuousAt hsrc).comp γ.continuous.continuousAt).preimage_mem_nhds
          (Metric.ball_mem_nhds _ hr_pos)
      filter_upwards [hev_src, hev_ball] with s hs_src hs_ball
      refine ⟨hs_src, hs_ball, ?_⟩
      dsimp only [φ]
      rw [e.left_inv hs_src, e.left_inv hsrc]
  · simp

/-- **Anti-rescaling rigidity for `a`-periods (`g ≥ 1`)**: if two `MarkedRiemannSurface` structures
`M₁, M₂` share the basepoint `M₂.basePoint = M₁.basePoint` and first `a`-cycle `cycleA ⟨0, hg⟩`
and `(M₂.abelForm ⟨0, hg⟩)` is a scalar multiple `c • (M₁.abelForm ⟨0, hg⟩)` across charts,
then `c = 1`. -/
theorem not_exists_rescaled_abelForm {M₁ M₂ : MarkedRiemannSurface X}
    (hg : 0 < TauCeti.surfaceGenus X) (hbase : M₂.basePoint = M₁.basePoint)
    (hcycle : M₂.cycleA ⟨0, hg⟩ = hbase ▸ M₁.cycleA ⟨0, hg⟩) {c : ℂ}
    (hsmul : ∀ e z, (M₂.abelForm ⟨0, hg⟩).chartForm e z =
      c * (M₁.abelForm ⟨0, hg⟩).chartForm e z) :
    c = 1 := by
  have h1 : HasPathIntegral (M₁.abelForm ⟨0, hg⟩) (M₁.cycleA ⟨0, hg⟩) 1 := by
    simpa using M₁.abelForm_a_period ⟨0, hg⟩ ⟨0, hg⟩
  have h2 : HasPathIntegral (M₂.abelForm ⟨0, hg⟩) (M₁.cycleA ⟨0, hg⟩) 1 := by
    have ha := M₂.abelForm_a_period ⟨0, hg⟩ ⟨0, hg⟩
    simp only [↓reduceIte] at ha
    rw [hcycle] at ha
    have htransport : ∀ {b₁ b₂ : X} (hb : b₂ = b₁) (γ : Path b₁ b₁) {ω : HolomorphicOneForm X}
        {v : ℂ}, HasPathIntegral ω (hb ▸ γ) v → HasPathIntegral ω γ v := by
      intro b₁ b₂ hb γ ω v h
      cases hb
      exact h
    exact htransport hbase (M₁.cycleA ⟨0, hg⟩) ha
  have h1s := h1.const_smul hsmul
  have heq := h1s.unique h2
  simpa using heq

/-- Nonnegativity of `M.metricPrimeFormNorm g x y` everywhere on `X × X`. -/
theorem metricPrimeFormNorm_nonneg (M : MarkedRiemannSurface X) (g : ConicalConformalMetric X)
    (x y : X) : 0 ≤ M.metricPrimeFormNorm g x y := by
  by_cases h : x = y ∨ x ∈ g.coneSet ∨ y ∈ g.coneSet
  · rw [M.metricPrimeFormNorm_eq_zero_of_diag_or_cone g x y h]
  · push Not at h
    exact (M.metricPrimeFormNorm_pos g x y h.2.1 h.2.2 h.1).le

/-- Logarithmic Verlinde ratio `log (F(x, y) / (ρ(x) ρ(y)))` evaluated via `𝒟 × 𝒟`:
`2 log(|E(x, y)| / (ρ(x)^(1/2) ρ(y)^(1/2))) - 2π Im 𝒜(x - y)ᵀ (Im 𝔅)⁻¹ Im 𝒜(x - y)`. -/
@[expose]
def verlindeLogRatio (M : MarkedRiemannSurface X) (g : ConicalConformalMetric X)
    (x y : X) : ℝ :=
  2 * Real.log (M.metricPrimeFormNorm g x y) -
    2 * Real.pi * abelPeriodQuadForm M.periodMatrix (M.abelMapOn x - M.abelMapOn y)

/-- Verlinde potential `Φ(x, y) = -(4π)⁻¹ log(F(x, y) / (ρ(x) ρ(y)))`. -/
@[expose]
def verlindePhi (M : MarkedRiemannSurface X) (g : ConicalConformalMetric X)
    (x y : X) : ℝ :=
  -(1 / (4 * Real.pi)) * M.verlindeLogRatio g x y

/-- Symmetry of `verlindePhi`. -/
theorem verlindePhi_symm (M : MarkedRiemannSurface X) (g : ConicalConformalMetric X)
    (x y : X) : M.verlindePhi g x y = M.verlindePhi g y x := by
  have hsub : M.abelMapOn y - M.abelMapOn x = -(M.abelMapOn x - M.abelMapOn y) := by abel
  rw [verlindePhi, verlindePhi, verlindeLogRatio, verlindeLogRatio,
    M.metricPrimeFormNorm_symm g x y, hsub, abelPeriodQuadForm_neg]

/-- Diagonal vanishing `M.verlindePhi g x x = 0` under the zeroing convention. -/
@[simp]
theorem verlindePhi_self (M : MarkedRiemannSurface X) (g : ConicalConformalMetric X) (x : X) :
    M.verlindePhi g x x = 0 := by
  rw [verlindePhi, verlindeLogRatio,
    M.metricPrimeFormNorm_eq_zero_of_diag_or_cone g x x (Or.inl rfl), Real.log_zero, sub_self,
    (abelPeriodQuadForm_eq_zero_iff _ _).mpr fun _ ↦ rfl]
  simp

/-- **Exact half-factor algebraic form of `verlindePhi`**: factoring `2` out of
`2 log(|E| / (ρ^(1/2) ρ^(1/2))) - 2π Im 𝒜ᵀ (Im 𝔅)⁻¹ Im 𝒜` yields coefficient **`-π`** (not
`-2π`) on the Abel--period quadratic form. -/
theorem verlindePhi_eq (M : MarkedRiemannSurface X) (g : ConicalConformalMetric X)
    (x y : X) :
    M.verlindePhi g x y =
      -(1 / (2 * Real.pi)) *
        (Real.log (M.metricPrimeFormNorm g x y) -
          Real.pi * abelPeriodQuadForm M.periodMatrix (M.abelMapOn x - M.abelMapOn y)) := by
  unfold verlindePhi verlindeLogRatio
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- At a conical vertex `p ∈ g.coneSet`, `metricPrimeFormNorm g p y = 0` by convention, so
`M.verlindePhi g p y` degenerates to `(1 / 2) * abelPeriodQuadForm M.periodMatrix
(M.abelMapOn p - M.abelMapOn y)` (motivating the regular-point slice domain `x ∉ g.coneSet`). -/
theorem verlindePhi_of_mem_coneSet (M : MarkedRiemannSurface X) (g : ConicalConformalMetric X)
    {p : X} (hp : p ∈ g.coneSet) (y : X) :
    M.verlindePhi g p y =
      (1 / 2) * abelPeriodQuadForm M.periodMatrix (M.abelMapOn p - M.abelMapOn y) := by
  rw [verlindePhi_eq, M.metricPrimeFormNorm_eq_zero_of_diag_or_cone g p y (Or.inr (Or.inl hp)),
    Real.log_zero, zero_sub]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- **Polyakov--Verlinde conformal transformation law** for `M.verlindePhi` between two conical
conformal metrics `g₁, g₂` at distinct smooth points `x, y`:
`Φ_{g₁}(x, y) - Φ_{g₂}(x, y) = (4π)⁻¹ (log(ρ₁(x) / ρ₂(x)) + log(ρ₁(y) / ρ₂(y)))`. -/
theorem verlindePhi_conformal (M : MarkedRiemannSurface X)
    (g₁ g₂ : ConicalConformalMetric X) {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {x y : X} (hx : x ∈ e₁.source) (hy : y ∈ e₂.source)
    (hx₁ : x ∉ g₁.coneSet) (hx₂ : x ∉ g₂.coneSet)
    (hy₁ : y ∉ g₁.coneSet) (hy₂ : y ∉ g₂.coneSet) (hne : x ≠ y) :
    M.verlindePhi g₁ x y - M.verlindePhi g₂ x y =
      (1 / (4 * Real.pi)) *
        (Real.log (g₁.chartRho e₁ (e₁ x) / g₂.chartRho e₁ (e₁ x)) +
          Real.log (g₁.chartRho e₂ (e₂ y) / g₂.chartRho e₂ (e₂ y))) := by
  have hx1_pos := g₁.chartRho_pos e₁ he₁ x hx hx₁
  have hx2_pos := g₂.chartRho_pos e₁ he₁ x hx hx₂
  have hy1_pos := g₁.chartRho_pos e₂ he₂ y hy hy₁
  have hy2_pos := g₂.chartRho_pos e₂ he₂ y hy hy₂
  have hR1_pos := M.metricPrimeFormNorm_pos g₁ x y hx₁ hy₁ hne
  have hR2_pos := M.metricPrimeFormNorm_pos g₂ x y hx₂ hy₂ hne
  have hconf := M.metricPrimeFormNorm_conformal g₁ g₂ e₁ e₂ he₁ he₂ x hx y hy hx₁ hx₂ hy₁ hy₂
  have hlog := congrArg Real.log hconf
  have hsx1 := Real.sqrt_pos.mpr hx1_pos
  have hsy1 := Real.sqrt_pos.mpr hy1_pos
  have hsx2 := Real.sqrt_pos.mpr hx2_pos
  have hsy2 := Real.sqrt_pos.mpr hy2_pos
  rw [Real.log_mul (mul_pos hsx1 hsy1).ne' hR1_pos.ne', Real.log_mul hsx1.ne' hsy1.ne',
    Real.log_mul (mul_pos hsx2 hsy2).ne' hR2_pos.ne', Real.log_mul hsx2.ne' hsy2.ne',
    Real.log_sqrt hx1_pos.le, Real.log_sqrt hy1_pos.le,
    Real.log_sqrt hx2_pos.le, Real.log_sqrt hy2_pos.le] at hlog
  rw [M.verlindePhi_eq g₁ x y, M.verlindePhi_eq g₂ x y,
    Real.log_div hx1_pos.ne' hx2_pos.ne', Real.log_div hy1_pos.ne' hy2_pos.ne']
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  linarith

/-- Near-diagonal logarithmic singularity `verlindePhi g x y + log d_g(x, y) / (2π) → 0` for
`y ∉ g.coneSet` when `g.IsSmoothConicalMetric`. -/
theorem tendsto_verlindePhi_add_log_dist (M : MarkedRiemannSurface X)
    (g : ConicalConformalMetric X) (hg : g.IsSmoothConicalMetric) {y : X}
    (hyC : y ∉ g.coneSet) :
    Tendsto (fun x : X ↦ M.verlindePhi g x y + Real.log (g.geodesicDist x y) / (2 * Real.pi))
      (𝓝[≠] y) (𝓝 0) := by
  simpa only [verlindePhi, verlindeLogRatio] using M.verlindePhi_diag g hg y hyC

/-- **Integrated Robin mass formula from Verlinde's Green decomposition**:
if `G(x, y) = (m(x) + m(y)) / 2 + Φ(x, y)` holds off the diagonal and `g.coneSet` with
zero-mean kernel `G`, then `∫_X m dS = -(1 / A) ∫_X ∫_X Φ(x, y) dS(y) dS(x)`. -/
theorem integral_robin_of_verlinde (M : MarkedRiemannSurface X) (g : ConicalConformalMetric X)
    {G : X → X → ℝ} {m : X → ℝ}
    (hG_zero : ∀ x : X, g.integral (fun y ↦ G x y) = 0)
    (hm_int : g.IntegrableOnSurface m)
    (hPhi_y : ∀ x : X, x ∉ g.coneSet → g.IntegrableOnSurface (fun y ↦ M.verlindePhi g x y))
    (hPhi_xy : g.IntegrableOnSurface (fun x ↦ g.integral (fun y ↦ M.verlindePhi g x y)))
    (hver : ∀ x y : X, x ∉ g.coneSet → y ∉ g.coneSet → x ≠ y →
      G x y = (m x + m y) / 2 + M.verlindePhi g x y) :
    g.integral m =
      -(1 / g.area) * g.integral (fun x ↦ g.integral (fun y ↦ M.verlindePhi g x y)) := by
  have hA : g.area ≠ 0 := g.area_pos.ne'
  have hslice : ∀ x ∉ g.coneSet,
      0 = (m x * g.area + g.integral m) / 2 + g.integral (fun y ↦ M.verlindePhi g x y) := by
    intro x hx
    rw [← hG_zero x]
    have hae : (fun y : BorelCarrier X ↦ G x y.val) =ᵐ[g.areaMeasure]
        fun y : BorelCarrier X ↦ (m x + m y.val) / 2 + M.verlindePhi g x y.val := by
      rw [Filter.EventuallyEq, ae_iff]
      have hnull : g.areaMeasure ((BorelCarrier.val ⁻¹' (g.coneSet : Set X)) ∪ {⟨x⟩}) = 0 :=
        measure_union_null g.areaMeasure_coneSet_eq_zero (g.areaMeasure_singleton ⟨x⟩)
      refine measure_mono_null (fun y hy ↦ ?_) hnull
      change y.val ∈ (g.coneSet : Set X) ∨ y = ⟨x⟩
      by_contra hnot
      rw [not_or] at hnot
      have hne : x ≠ y.val := fun heq ↦ hnot.2 (BorelCarrier.ext heq.symm)
      exact hy (hver x y.val hx hnot.1 hne)
    have hsum_int : g.IntegrableOnSurface (fun y ↦ (m x + m y) / 2) :=
      ((g.integrableOnSurface_const (m x)).add hm_int).div_const 2
    calc g.integral (fun y ↦ G x y)
        = g.integral (fun y ↦ (m x + m y) / 2 + M.verlindePhi g x y) :=
            integral_congr_ae hae
      _ = g.integral (fun y ↦ (m x + m y) / 2) + g.integral (fun y ↦ M.verlindePhi g x y) :=
            g.integral_add hsum_int (hPhi_y x hx)
      _ = (m x * g.area + g.integral m) / 2 + g.integral (fun y ↦ M.verlindePhi g x y) := by
            have hdiv : (fun y : X ↦ (m x + m y) / 2) = fun y ↦ (1 / 2 : ℝ) * (m x + m y) := by
              funext y; ring
            rw [hdiv, g.integral_const_mul, g.integral_add (g.integrableOnSurface_const (m x))
              hm_int, g.integral_const_real]
            ring
  have hae_x : (fun _ : BorelCarrier X ↦ (0 : ℝ)) =ᵐ[g.areaMeasure]
      fun x : BorelCarrier X ↦
        (m x.val * g.area + g.integral m) / 2 +
          g.integral (fun y ↦ M.verlindePhi g x.val y) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) g.areaMeasure_coneSet_eq_zero
    by_contra hnot
    exact hx (hslice x.val hnot)
  have hzero_int : (0 : ℝ) =
      g.integral (fun x ↦ (m x * g.area + g.integral m) / 2 +
        g.integral (fun y ↦ M.verlindePhi g x y)) := by
    have h0 : g.integral (fun _ : X ↦ (0 : ℝ)) = 0 := by simp
    rw [← h0]
    exact integral_congr_ae hae_x
  have hlin_int : g.IntegrableOnSurface (fun x ↦ (m x * g.area + g.integral m) / 2) := by
    have h1 : (fun x : X ↦ (m x * g.area + g.integral m) / 2) =
        fun x ↦ (g.area / 2) * m x + g.integral m / 2 := by funext x; ring
    rw [h1]
    exact (hm_int.const_mul (g.area / 2)).add (g.integrableOnSurface_const _)
  rw [g.integral_add hlin_int hPhi_xy] at hzero_int
  have heval : g.integral (fun x ↦ (m x * g.area + g.integral m) / 2) =
      g.area * g.integral m := by
    have h1 : (fun x : X ↦ (m x * g.area + g.integral m) / 2) =
        fun x ↦ (g.area / 2) * m x + g.integral m / 2 := by funext x; ring
    rw [h1, g.integral_add (hm_int.const_mul _) (g.integrableOnSurface_const _),
      g.integral_const_mul, g.integral_const_real]
    ring
  rw [heval] at hzero_int
  field_simp [hA]
  linarith

/-- **Pointwise Robin mass formula from Verlinde's decomposition**:
`m(x) = A⁻² ∫_X ∫_X Φ(u, v) dS(v) dS(u) - 2 A⁻¹ ∫_X Φ(x, y) dS(y)` for `x ∉ g.coneSet`. -/
theorem pointwise_robin_of_verlinde (M : MarkedRiemannSurface X) (g : ConicalConformalMetric X)
    {G : X → X → ℝ} {m : X → ℝ}
    (hG_zero : ∀ x : X, g.integral (fun y ↦ G x y) = 0)
    (hm_int : g.IntegrableOnSurface m)
    (hPhi_y : ∀ x : X, x ∉ g.coneSet → g.IntegrableOnSurface (fun y ↦ M.verlindePhi g x y))
    (hPhi_xy : g.IntegrableOnSurface (fun x ↦ g.integral (fun y ↦ M.verlindePhi g x y)))
    (hver : ∀ x y : X, x ∉ g.coneSet → y ∉ g.coneSet → x ≠ y →
      G x y = (m x + m y) / 2 + M.verlindePhi g x y)
    {x : X} (hx : x ∉ g.coneSet) :
    m x = (1 / g.area ^ 2) * g.integral (fun u ↦ g.integral (fun v ↦ M.verlindePhi g u v)) -
      (2 / g.area) * g.integral (fun y ↦ M.verlindePhi g x y) := by
  have hA : g.area ≠ 0 := g.area_pos.ne'
  have hint_m := M.integral_robin_of_verlinde g hG_zero hm_int hPhi_y hPhi_xy hver
  have hae : (fun y : BorelCarrier X ↦ G x y.val) =ᵐ[g.areaMeasure]
      fun y : BorelCarrier X ↦ (m x + m y.val) / 2 + M.verlindePhi g x y.val := by
    rw [Filter.EventuallyEq, ae_iff]
    have hnull : g.areaMeasure ((BorelCarrier.val ⁻¹' (g.coneSet : Set X)) ∪ {⟨x⟩}) = 0 :=
      measure_union_null g.areaMeasure_coneSet_eq_zero (g.areaMeasure_singleton ⟨x⟩)
    refine measure_mono_null (fun y hy ↦ ?_) hnull
    change y.val ∈ (g.coneSet : Set X) ∨ y = ⟨x⟩
    by_contra hnot
    rw [not_or] at hnot
    have hne : x ≠ y.val := fun heq ↦ hnot.2 (BorelCarrier.ext heq.symm)
    exact hy (hver x y.val hx hnot.1 hne)
  have hsum_int : g.IntegrableOnSurface (fun y ↦ (m x + m y) / 2) :=
    ((g.integrableOnSurface_const (m x)).add hm_int).div_const 2
  have hslice : 0 = (m x * g.area + g.integral m) / 2 +
      g.integral (fun y ↦ M.verlindePhi g x y) := by
    rw [← hG_zero x]
    calc g.integral (fun y ↦ G x y)
        = g.integral (fun y ↦ (m x + m y) / 2 + M.verlindePhi g x y) :=
            integral_congr_ae hae
      _ = g.integral (fun y ↦ (m x + m y) / 2) + g.integral (fun y ↦ M.verlindePhi g x y) :=
            g.integral_add hsum_int (hPhi_y x hx)
      _ = (m x * g.area + g.integral m) / 2 + g.integral (fun y ↦ M.verlindePhi g x y) := by
            have hdiv : (fun y : X ↦ (m x + m y) / 2) = fun y ↦ (1 / 2 : ℝ) * (m x + m y) := by
              funext y; ring
            rw [hdiv, g.integral_const_mul, g.integral_add (g.integrableOnSurface_const (m x))
              hm_int, g.integral_const_real]
            ring
  rw [hint_m] at hslice
  field_simp [hA] at hslice ⊢
  linarith

/-- **Repaired explicit `reg ζ_Δ(1)` formula via metric and holomorphic invariants**: combining
Steiner's relation `reg ζ_Δ(1) = ∫_X (m - (log 2 - γ)/(2π)) dS` with Verlinde's formula yields
coefficient `-π` on `abelPeriodQuadForm`. -/
theorem regZetaOne_of_steiner_and_verlinde (M : MarkedRiemannSurface X)
    (g : ConicalConformalMetric X) {G : X → X → ℝ} {m : X → ℝ}
    (hsteiner : g.regZetaOne =
      g.integral (fun x ↦ m x - (Real.log 2 - Real.eulerMascheroniConstant) / (2 * Real.pi)))
    (hG_zero : ∀ x : X, g.integral (fun y ↦ G x y) = 0)
    (hm_int : g.IntegrableOnSurface m)
    (hPhi_y : ∀ x : X, x ∉ g.coneSet → g.IntegrableOnSurface (fun y ↦ M.verlindePhi g x y))
    (hPhi_xy : g.IntegrableOnSurface (fun x ↦ g.integral (fun y ↦ M.verlindePhi g x y)))
    (hver : ∀ x y : X, x ∉ g.coneSet → y ∉ g.coneSet → x ≠ y →
      G x y = (m x + m y) / 2 + M.verlindePhi g x y) :
    g.regZetaOne =
      (g.area / (2 * Real.pi)) *
        (Real.eulerMascheroniConstant - Real.log 2 +
          (1 / g.area ^ 2) *
            g.integral (fun x ↦ g.integral (fun y ↦
              Real.log (M.metricPrimeFormNorm g x y) -
                Real.pi * abelPeriodQuadForm M.periodMatrix
                  (M.abelMapOn x - M.abelMapOn y)))) := by
  have hA : g.area ≠ 0 := g.area_pos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hint_m := M.integral_robin_of_verlinde g hG_zero hm_int hPhi_y hPhi_xy hver
  rw [hsteiner, g.integral_sub hm_int (g.integrableOnSurface_const _), g.integral_const_real,
    hint_m]
  have hinner : ∀ x : X,
      g.integral (fun y ↦ M.verlindePhi g x y) =
        -(1 / (2 * Real.pi)) *
          g.integral (fun y ↦
            Real.log (M.metricPrimeFormNorm g x y) -
              Real.pi * abelPeriodQuadForm M.periodMatrix (M.abelMapOn x - M.abelMapOn y)) := by
    intro x
    simp_rw [M.verlindePhi_eq g x]
    exact g.integral_const_mul _ _
  simp_rw [hinner]
  rw [g.integral_const_mul]
  field_simp [hA, hpi]
  ring

end MarkedRiemannSurface

end PaperLib.RiemannSurface
