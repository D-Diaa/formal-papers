module

public import PaperLib.Analysis.FractionalSobolev.InhomogGagliardo
public import PaperLib.Analysis.FractionalSobolev.ResolventPDE

import PaperLib.Analysis.FractionalSobolev.MoserIteration
import PaperLib.Analysis.FractionalSobolev.SingularWeighted
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Inhomogeneous Fractional Ground States: Euler–Lagrange PDE, Regularity, Positivity, and Decay

For a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E`
equipped with Lebesgue measure, fractional order `0 < s < 1` with `2 * s < N`, singular weight
exponent `0 < b < 2 * s`, and superlinear subcritical exponent
`2 < m < (2 * N - 2 * b) / (N - 2 * s)`, this module establishes the Euler–Lagrange equation,
ground-state PDE, Pohozaev–Nehari identities, Moser `L^∞` regularity, resolvent convolution
representation, continuity, `C₀(E)` decay, strict everywhere positivity, `O(‖x‖^{-N - 2s})` tail
decay, and mass-critical specialization for optimizers of `inhomogGNConst E s b m`:

1. **Euler–Lagrange equation and radial ground-state existence**: differentiating the singular
   power functional `t ↦ ∫ x, ‖x‖ ^ (-b) * |Q x + t * v x| ^ m` under the integral sign yields
   the Euler–Lagrange PDE for any normalized optimizer (`eulerLagrange_of_inhomogGN_optimizer`),
   and rescaling `Q₀ = α • Q.dilate r` yields a nonzero radial nonincreasing nonnegative ground
   state solving `(-Δ)^s Q₀ + Q₀ = ‖x‖ ^ (-b) * |Q₀| ^ (m - 2) * Q₀` weakly together with exact
   Pohozaev–Nehari identities (`exists_inhomogGN_groundState`).
2. **Moser `L^∞` regularity, resolvent identity, continuity, strict positivity, and decay**:
   every nonnegative weak subsolution of `(-Δ)^s u + η u ≤ ‖x‖ ^ (-b) * |u| ^ (m - 2) * u` belongs
   to `L^∞(E)` (`memLp_top_of_singularGroundState`), and every nonzero nonnegative weak solution
   with `0 < η` agrees a.e. with
   `u_pt := fracResolventConv s η (fun x ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x)`, which is
   continuous, vanishes at infinity (`Bornology.cobounded E`), satisfies `0 < u_pt x` everywhere
   on `E`, and obeys `u_pt x ≤ C * ‖x‖ ^ (-N - 2 * s)` for all `1 ≤ ‖x‖`
   (`exists_continuous_pos_decay_of_singularGroundState`).
3. **Combined ground state and mass-critical specialization**:
   `exists_pos_radial_inhomogGN_groundState` packages the radial nonincreasing positive continuous
   decaying ground state, and `massCritical_inhomogGN` specializes to `β² = (2 * s - b) / N`,
   `m = 2 + 2 * β²`, giving the sharp inequality
   `(a^* / (1 + β²)) * ∫ ‖x‖ ^ (-b) * |u| ^ (2 + 2 * β²) ≤ [u]_{H^s}^2 * ‖u‖_{L²}^{2 * β²}` with
   `a^* = ‖Q₀.toLp‖ ^ (2 * β²)`, together with a concrete `EuclideanSpace ℝ (Fin 3)` witness
   (`exists_massCritical_inhomogGN_fin3`).

## Main declarations

* `TauCeti.RealFracSobolev.eulerLagrange_of_inhomogGN_optimizer`,
  `TauCeti.RealFracSobolev.exists_inhomogGN_groundState`.
* `TauCeti.RealFracSobolev.memLp_top_of_singularGroundState`,
  `TauCeti.RealFracSobolev.exists_continuous_pos_decay_of_singularGroundState`,
  `TauCeti.RealFracSobolev.exists_pos_radial_inhomogGN_groundState`.
* `TauCeti.RealFracSobolev.massCritical_inhomogGN`,
  `TauCeti.RealFracSobolev.exists_massCritical_inhomogGN_fin3`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal _root_.Real Topology

/-! ### 1. Euler–Lagrange Equation and Ground-State Existence -/

section EulerLagrange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Real derivative of `y ↦ |y| ^ m` for `m > 1` is `m * |y| ^ (m - 2) * y` everywhere on `ℝ`. -/
private lemma hasDerivAt_abs_rpow_of_one_lt {m : ℝ} (hm1 : 1 < m) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ m) (m * |y| ^ (m - 2) * y) y := by
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hm1_pos : 0 < m - 1 := sub_pos.mpr hm1
    have hm0 : 0 < m := zero_lt_one.trans hm1
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (m - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (m - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hm1_pos.le
      have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (m - 1)) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ (m - 1))) :=
        hcont.continuousAt.tendsto
      rw [abs_zero, Real.zero_rpow hm1_pos.ne'] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hta : 0 < |t| := abs_pos.mpr ht
    rw [zero_add, abs_zero, Real.zero_rpow hm0.ne', sub_zero, smul_eq_mul, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.rpow_nonneg hta.le m),
      ← Real.rpow_neg_one, ← Real.rpow_add hta, show -1 + m = m - 1 by ring]
  · rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
    · have h1 : HasDerivAt (fun x : ℝ ↦ (-x) ^ m) (m * (-y) ^ (m - 1) * (-1)) y :=
        (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hy_neg).ne')).comp y (hasDerivAt_neg y)
      have hderiv : m * (-y) ^ (m - 1) * (-1) = m * |y| ^ (m - 2) * y := by
        rw [abs_of_neg hy_neg, show m - 1 = (m - 2) + 1 by ring,
          Real.rpow_add (neg_pos.mpr hy_neg), Real.rpow_one]
        ring
      rw [hderiv] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hy_neg] with x hx
      rw [abs_of_neg hx]
    · have h1 : HasDerivAt (fun x : ℝ ↦ x ^ m) (m * y ^ (m - 1)) y :=
        Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')
      have hderiv : m * y ^ (m - 1) = m * |y| ^ (m - 2) * y := by
        rw [abs_of_pos hy_pos, show m - 1 = (m - 2) + 1 by ring,
          Real.rpow_add hy_pos, Real.rpow_one]
        ring
      rw [hderiv] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hy_pos] with x hx
      rw [abs_of_pos hx]

/-- Pointwise bound `|a + t * b| ^ (m - 1) * |b| ≤ 2 ^ (m - 1) * (|a| ^ m + |b| ^ m)` for
`|t| ≤ 1` and `m > 1`. -/
private lemma abs_add_mul_rpow_sub_one_mul_le {m : ℝ} (hm1 : 1 < m) {a b t : ℝ} (ht : |t| ≤ 1) :
    |a + t * b| ^ (m - 1) * |b| ≤ (2 : ℝ) ^ (m - 1) * (|a| ^ m + |b| ^ m) := by
  have hm1_nn : 0 ≤ m - 1 := sub_nonneg.mpr hm1.le
  have hsum : |a + t * b| ≤ |a| + |b| := by
    calc |a + t * b| ≤ |a| + |t * b| := abs_add_le a (t * b)
      _ = |a| + |t| * |b| := by rw [abs_mul]
      _ ≤ |a| + 1 * |b| := add_le_add_right (mul_le_mul_of_nonneg_right ht (abs_nonneg b)) _
      _ = |a| + |b| := by rw [one_mul]
  have hab : |a| + |b| ≤ 2 * max |a| |b| := by
    linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  have hmax_nn : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  calc |a + t * b| ^ (m - 1) * |b|
      ≤ (2 * max |a| |b|) ^ (m - 1) * max |a| |b| :=
        mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hsum.trans hab) hm1_nn)
          (le_max_right |a| |b|) (abs_nonneg b) (by positivity)
    _ = (2 : ℝ) ^ (m - 1) * (max |a| |b| ^ (m - 1) * max |a| |b|) := by
        rw [Real.mul_rpow zero_le_two hmax_nn, mul_assoc]
    _ = (2 : ℝ) ^ (m - 1) * max |a| |b| ^ m := by
        congr 1
        by_cases h0 : max |a| |b| = 0
        · rw [h0, mul_zero, Real.zero_rpow (by linarith)]
        · have hpos : 0 < max |a| |b| := lt_of_le_of_ne hmax_nn (Ne.symm h0)
          conv_rhs => rw [show m = (m - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    _ ≤ (2 : ℝ) ^ (m - 1) * (|a| ^ m + |b| ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total |a| |b| with hle | hle
        · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (abs_nonneg a) m]
        · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (abs_nonneg b) m]

/-- Directional derivative of the singular power functional
`t ↦ ∫ x, ‖x‖ ^ (-b) * |(u + t • v).toLp x| ^ m` at `t = 0` for `m > 1`. -/
private lemma hasDerivAt_integral_norm_neg_rpow_mul_abs_rpow {s b m : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u v : RealFracSobolev E s) :
    HasDerivAt (fun t : ℝ ↦ ∫ x : E, ‖x‖ ^ (-b) * |(u + t • v).toLp x| ^ m)
      (m * ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 2) * u.toLp x * v.toLp x) 0 := by
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hu_int := integrable_norm_neg_rpow_mul_abs_rpow_of_gt hs hN hb0 hm0 hm_low hm_high u
  have hv_int := integrable_norm_neg_rpow_mul_abs_rpow_of_gt hs hN hb0 hm0 hm_low hm_high v
  set F : ℝ → E → ℝ := fun t x ↦ ‖x‖ ^ (-b) * |u.toLp x + t * v.toLp x| ^ m
  set F' : ℝ → E → ℝ := fun t x ↦
    ‖x‖ ^ (-b) * (m * |u.toLp x + t * v.toLp x| ^ (m - 2) * (u.toLp x + t * v.toLp x) * v.toLp x)
  set bound : E → ℝ := fun x ↦
    (m * (2 : ℝ) ^ (m - 1)) * (‖x‖ ^ (-b) * |u.toLp x| ^ m + ‖x‖ ^ (-b) * |v.toLp x| ^ m)
  have hF_eq : ∀ t : ℝ, (∫ x : E, ‖x‖ ^ (-b) * |(u + t • v).toLp x| ^ m) = ∫ x : E, F t x :=
    fun t ↦ integral_congr_ae <| by
      filter_upwards [toLp_add u (t • v) ▸ Lp.coeFn_add u.toLp (t • v).toLp,
        toLp_smul t v ▸ Lp.coeFn_smul t v.toLp] with x hx1 hx2
      dsimp only [F]; rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun t ↦
      ((measurable_norm.pow_const (-b)).aemeasurable.mul
        (((Lp.aestronglyMeasurable u.toLp).add
          ((Lp.aestronglyMeasurable v.toLp).const_mul t)).norm.aemeasurable.pow_const m)
      ).aestronglyMeasurable
  have hF_int0 : Integrable (F 0) volume := by
    simpa [F] using hu_int
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have h0 : F' 0 = fun x : E ↦
        ‖x‖ ^ (-b) * (m * |u.toLp x| ^ (m - 2) * u.toLp x * v.toLp x) := by
      ext x; simp [F']
    rw [h0]
    exact ((measurable_norm.pow_const (-b)).aemeasurable.mul
      ((((aemeasurable_const.mul
        ((Lp.aestronglyMeasurable u.toLp).norm.aemeasurable.pow_const (m - 2))).mul
        (Lp.aestronglyMeasurable u.toLp).aemeasurable).mul
        (Lp.aestronglyMeasurable v.toLp).aemeasurable))).aestronglyMeasurable
  have hbound_int : Integrable bound volume := (hu_int.add hv_int).const_mul _
  have hbound : ∀ᵐ x : E ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x :=
    Filter.Eventually.of_forall fun x t ht ↦ by
      have ht_lt : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_le : |t| ≤ 1 := ht_lt.le
      have hfactor : |u.toLp x + t * v.toLp x| ^ (m - 2) * |u.toLp x + t * v.toLp x| =
          |u.toLp x + t * v.toLp x| ^ (m - 1) := by
        by_cases h0 : u.toLp x + t * v.toLp x = 0
        · rw [h0, abs_zero, mul_zero, Real.zero_rpow (sub_pos.mpr hm1).ne']
        · have hpos : 0 < |u.toLp x + t * v.toLp x| := abs_pos.mpr h0
          rw [show m - 1 = (m - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      have hnorm : ‖F' t x‖ =
          m * ‖x‖ ^ (-b) * (|u.toLp x + t * v.toLp x| ^ (m - 1) * |v.toLp x|) := by
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
          abs_of_pos hm0, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        calc ‖x‖ ^ (-b) * (m * |u.toLp x + t * v.toLp x| ^ (m - 2) *
                |u.toLp x + t * v.toLp x| * |v.toLp x|)
            = m * ‖x‖ ^ (-b) * ((|u.toLp x + t * v.toLp x| ^ (m - 2) *
                |u.toLp x + t * v.toLp x|) * |v.toLp x|) := by ring
          _ = m * ‖x‖ ^ (-b) * (|u.toLp x + t * v.toLp x| ^ (m - 1) * |v.toLp x|) := by
                rw [hfactor]
      rw [hnorm]
      calc m * ‖x‖ ^ (-b) * (|u.toLp x + t * v.toLp x| ^ (m - 1) * |v.toLp x|)
          ≤ m * ‖x‖ ^ (-b) * ((2 : ℝ) ^ (m - 1) * (|u.toLp x| ^ m + |v.toLp x| ^ m)) :=
            mul_le_mul_of_nonneg_left (abs_add_mul_rpow_sub_one_mul_le hm1 ht_le) (by positivity)
        _ = bound x := by dsimp only [bound]; ring
  have hderiv : ∀ᵐ x : E ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ F τ x) (F' t x) t :=
    Filter.Eventually.of_forall fun x t _ ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ u.toLp x + τ * v.toLp x) (v.toLp x) t := by
        simpa [one_mul] using ((hasDerivAt_id t).mul_const (v.toLp x)).const_add (u.toLp x)
      have hcomp := (hasDerivAt_abs_rpow_of_one_lt hm1 (u.toLp x + t * v.toLp x)).comp t hlin
      simpa only [F, F', Function.comp_def] using hcomp.const_mul (‖x‖ ^ (-b))
  have hmain :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      hF_meas hF_int0 hF'_meas hbound hbound_int hderiv).2
  have hval : (∫ x : E, F' 0 x) =
      m * ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 2) * u.toLp x * v.toLp x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [F', zero_mul, add_zero]; ring
  rw [hval] at hmain
  exact hmain.congr_of_eventuallyEq (.of_forall hF_eq)

/-- **Euler–Lagrange equation for normalized inhomogeneous Gagliardo–Nirenberg optimizers**:
if `Q : RealFracSobolev E s` satisfies `Q.fracSeminormSq = 1`, `‖Q.toLp‖ = 1`, and
`∫ x, ‖x‖ ^ (-b) * |Q x| ^ m = inhomogGNConst E s b m`, then for every `v : RealFracSobolev E s`,
`θ * Q.fracDirichletForm v + (1 - θ) * ⟪Q.toLp, v.toLp⟫_ℝ` equals
`(inhomogGNConst E s b m)⁻¹ * ∫ x, ‖x‖ ^ (-b) * |Q x| ^ (m - 2) * Q x * v x`. -/
theorem eulerLagrange_of_inhomogGN_optimizer {s b m : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    {Q : RealFracSobolev E s} (hQ_semi : Q.fracSeminormSq = 1) (hQ_norm : ‖Q.toLp‖ = 1)
    (hQ_den : (∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ m) = inhomogGNConst E s b m)
    (v : RealFracSobolev E s) :
    inhomogGNExp E s b m * Q.fracDirichletForm v +
        (1 - inhomogGNExp E s b m) * ⟪Q.toLp, v.toLp⟫_ℝ =
      (inhomogGNConst E s b m)⁻¹ *
        ∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ (m - 2) * Q.toLp x * v.toLp x := by
  set θ := inhomogGNExp E s b m
  set C := inhomogGNConst E s b m
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hC_pos : 0 < C := inhomogGNConst_pos hs hN hb0 hm0 hm_low hm_high
  set a : ℝ → ℝ := fun t ↦ (Q + t • v).fracSeminormSq
  set n2 : ℝ → ℝ := fun t ↦ ‖(Q + t • v).toLp‖ ^ 2
  set D : ℝ → ℝ := fun t ↦ ∫ x : E, ‖x‖ ^ (-b) * |(Q + t • v).toLp x| ^ m
  set φ : ℝ → ℝ := fun t ↦ C * a t ^ (m * θ / 2) * n2 t ^ (m * (1 - θ) / 2) - D t
  have ha_eq : ∀ t : ℝ, a t = 1 + 2 * t * Q.fracDirichletForm v + t ^ 2 * v.fracSeminormSq := by
    intro t
    dsimp only [a]
    rw [fracSeminormSq_def, fracDirichletForm_add_left, fracDirichletForm_add_right,
      fracDirichletForm_add_right, fracDirichletForm_smul_left, fracDirichletForm_smul_right,
      fracDirichletForm_smul_right, fracDirichletForm_smul_left, fracDirichletForm_symm v Q,
      ← fracSeminormSq_def Q, ← fracSeminormSq_def v, hQ_semi]
    ring
  have hn2_eq : ∀ t : ℝ, n2 t = 1 + 2 * t * ⟪Q.toLp, v.toLp⟫_ℝ + t ^ 2 * ‖v.toLp‖ ^ 2 := by
    intro t
    dsimp only [n2]
    rw [toLp_add, toLp_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, hQ_norm, one_pow]
    ring
  have ha_deriv : HasDerivAt a (2 * Q.fracDirichletForm v) 0 := by
    have h1 : HasDerivAt
        (fun t : ℝ ↦ 1 + 2 * t * Q.fracDirichletForm v + t ^ 2 * v.fracSeminormSq)
        (0 + 2 * 1 * Q.fracDirichletForm v + 2 * 0 * v.fracSeminormSq) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t * Q.fracDirichletForm v)
          (2 * 1 * Q.fracDirichletForm v) 0 :=
        ((hasDerivAt_id 0).const_mul 2).mul_const (Q.fracDirichletForm v)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * v.fracSeminormSq)
          (2 * 0 * v.fracSeminormSq) 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const v.fracSeminormSq)
      exact ((hasDerivAt_const 0 (1 : ℝ)).add hd1).add hd2
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t * Q.fracDirichletForm v + t ^ 2 * v.fracSeminormSq)
        (2 * Q.fracDirichletForm v) 0 := by
      simpa using h1
    exact h2.congr_of_eventuallyEq (.of_forall ha_eq)
  have hn2_deriv : HasDerivAt n2 (2 * ⟪Q.toLp, v.toLp⟫_ℝ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t * ⟪Q.toLp, v.toLp⟫_ℝ + t ^ 2 * ‖v.toLp‖ ^ 2)
        (0 + 2 * 1 * ⟪Q.toLp, v.toLp⟫_ℝ + 2 * 0 * ‖v.toLp‖ ^ 2) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t * ⟪Q.toLp, v.toLp⟫_ℝ)
          (2 * 1 * ⟪Q.toLp, v.toLp⟫_ℝ) 0 :=
        ((hasDerivAt_id 0).const_mul 2).mul_const ⟪Q.toLp, v.toLp⟫_ℝ
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ‖v.toLp‖ ^ 2) (2 * 0 * ‖v.toLp‖ ^ 2) 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v.toLp‖ ^ 2))
      exact ((hasDerivAt_const 0 (1 : ℝ)).add hd1).add hd2
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t * ⟪Q.toLp, v.toLp⟫_ℝ + t ^ 2 * ‖v.toLp‖ ^ 2)
        (2 * ⟪Q.toLp, v.toLp⟫_ℝ) 0 := by
      simpa using h1
    exact h2.congr_of_eventuallyEq (.of_forall hn2_eq)
  have ha0 : a 0 = 1 := by simp [a, hQ_semi]
  have hn20 : n2 0 = 1 := by simp [n2, hQ_norm]
  have hpow1 : HasDerivAt (fun t : ℝ ↦ a t ^ (m * θ / 2))
      (m * θ * Q.fracDirichletForm v) 0 := by
    have h := ha_deriv.rpow_const (Or.inl (by rw [ha0]; norm_num)) (p := m * θ / 2)
    rw [ha0, Real.one_rpow, mul_one] at h
    convert h using 1; ring
  have hpow2 : HasDerivAt (fun t : ℝ ↦ n2 t ^ (m * (1 - θ) / 2))
      (m * (1 - θ) * ⟪Q.toLp, v.toLp⟫_ℝ) 0 := by
    have h := hn2_deriv.rpow_const (Or.inl (by rw [hn20]; norm_num)) (p := m * (1 - θ) / 2)
    rw [hn20, Real.one_rpow, mul_one] at h
    convert h using 1; ring
  have hprod : HasDerivAt (fun t : ℝ ↦ C * a t ^ (m * θ / 2) * n2 t ^ (m * (1 - θ) / 2))
      (C * m * (θ * Q.fracDirichletForm v + (1 - θ) * ⟪Q.toLp, v.toLp⟫_ℝ)) 0 := by
    have h := (hpow1.const_mul C).mul hpow2
    rw [ha0, hn20, Real.one_rpow, Real.one_rpow] at h
    convert h using 1; ring
  have hD_deriv : HasDerivAt D
      (m * ∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ (m - 2) * Q.toLp x * v.toLp x) 0 :=
    hasDerivAt_integral_norm_neg_rpow_mul_abs_rpow hs hN hb0 hm1 hm_low hm_high Q v
  have hφ_deriv : HasDerivAt φ
      (C * m * (θ * Q.fracDirichletForm v + (1 - θ) * ⟪Q.toLp, v.toLp⟫_ℝ) -
        m * ∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ (m - 2) * Q.toLp x * v.toLp x) 0 :=
    hprod.sub hD_deriv
  have hφ_min : IsLocalMin φ 0 := Filter.Eventually.of_forall fun t ↦ by
    have h0 : φ 0 = 0 := by
      simp [φ, a, n2, D, hQ_semi, hQ_norm, hQ_den]
    have hnonneg : 0 ≤ φ t := by
      have hGN := integral_norm_neg_rpow_mul_abs_rpow_le_inhomogGNConst hs hN hb0 hm0 hm_low
        hm_high (Q + t • v)
      have hn2_pow : n2 t ^ (m * (1 - θ) / 2) = ‖(Q + t • v).toLp‖ ^ (m * (1 - θ)) := by
        dsimp only [n2]
        rw [← Real.rpow_natCast ‖(Q + t • v).toLp‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      dsimp only [φ, a, D]
      rw [hn2_pow]
      linarith
    linarith
  have hderiv0 := hφ_min.hasDerivAt_eq_zero hφ_deriv
  have hmul : C * (θ * Q.fracDirichletForm v + (1 - θ) * ⟪Q.toLp, v.toLp⟫_ℝ) =
      ∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ (m - 2) * Q.toLp x * v.toLp x := by
    have h1 : m * (C * (θ * Q.fracDirichletForm v + (1 - θ) * ⟪Q.toLp, v.toLp⟫_ℝ) -
        ∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ (m - 2) * Q.toLp x * v.toLp x) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hm0.ne')
  calc θ * Q.fracDirichletForm v + (1 - θ) * ⟪Q.toLp, v.toLp⟫_ℝ
      = C⁻¹ * (C * (θ * Q.fracDirichletForm v + (1 - θ) * ⟪Q.toLp, v.toLp⟫_ℝ)) := by
        rw [inv_mul_cancel_left₀ hC_pos.ne']
    _ = C⁻¹ * ∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ (m - 2) * Q.toLp x * v.toLp x := by
        rw [hmul]

/-- **Existence of a radial ground-state solution and Pohozaev–Nehari identities**: for
`0 < s < 1`, `2 * s < dim E`, `0 < b < 2 * s`, and `2 < m < (2 * dim E - 2 * b) / (dim E - 2 * s)`,
there exists a nonzero nonnegative radial nonincreasing ground state `Q₀ : RealFracSobolev E s`
solving
`Q₀.fracDirichletForm v + ⟪Q₀.toLp, v.toLp⟫_ℝ = ∫ x, ‖x‖ ^ (-b) * |Q₀ x| ^ (m - 2) * Q₀ x * v x`
for all `v : RealFracSobolev E s`, together with the exact Pohozaev–Nehari relations and optimal
constant formula. -/
theorem exists_inhomogGN_groundState {s b m : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hbs : b < 2 * s) (hm2 : 2 < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) /
      ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    let θ := inhomogGNExp E s b m
    ∃ Q₀ : RealFracSobolev E s, Q₀ ≠ 0 ∧
      (0 ≤ᵐ[volume] (Q₀.toLp : E → ℝ)) ∧
      (Q₀.toLp =ᵐ[volume] symmRearrFun Q₀) ∧
      (∀ v : RealFracSobolev E s,
        Q₀.fracDirichletForm v + ⟪Q₀.toLp, v.toLp⟫_ℝ =
          ∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ (m - 2) * Q₀.toLp x * v.toLp x) ∧
      Q₀.fracSeminormSq = (θ / (1 - θ)) * ‖Q₀.toLp‖ ^ 2 ∧
      (∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ m) = (1 - θ)⁻¹ * ‖Q₀.toLp‖ ^ 2 ∧
      inhomogGNConst E s b m =
        (1 - θ)⁻¹ * ((1 - θ) / θ) ^ (m * θ / 2) * ‖Q₀.toLp‖ ^ (2 - m) := by
  intro θ
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hm1 : 1 < m := by linarith
  have hm0 : 0 < m := by linarith
  have hm2_pos : 0 < m - 2 := sub_pos.mpr hm2
  have hm_low : 2 - 2 * b / N < m := by
    have : 0 < 2 * b / N := by positivity
    linarith
  have hθ_pos : 0 < θ := inhomogGNExp_pos hs₀ hN_pos hm0 hm_low
  have hθ_lt1 : θ < 1 := inhomogGNExp_lt_one hs₀ hN hm0 hm_high
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  set C := inhomogGNConst E s b m
  have hC_pos : 0 < C := inhomogGNConst_pos hs₀ hN hb0 hm0 hm_low hm_high
  obtain ⟨Q, hQ_ne, hQ_semi, hQ_norm, hQ_nn, hQ_symm, hQ_den⟩ :=
    exists_symmRearr_inhomogGN_optimizer (E := E) hs₀ hs₁ hN hb0 hbs hm1 hm_low hm_high
  -- Choose dilation `r = (θ / (1 - θ)) ^ (1 / (2 * s))` and amplitude `α`.
  set r : ℝ := (θ / (1 - θ)) ^ (1 / (2 * s))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hθ_pos h1mθ_pos) _
  have hr_2s : r ^ (2 * s) = θ / (1 - θ) := by
    dsimp only [r]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
  set α : ℝ := (C⁻¹ * (1 - θ)⁻¹ * r ^ (-b)) ^ (1 / (m - 2))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by positivity) _
  have hα_m2 : α ^ (m - 2) = C⁻¹ * (1 - θ)⁻¹ * r ^ (-b) := by
    dsimp only [α]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm2_pos.ne', Real.rpow_one]
  set Q₀ : RealFracSobolev E s := α • Q.dilate hs₀.le hr_pos
  have hQ₀_norm_sq : ‖Q₀.toLp‖ ^ 2 = α ^ 2 * r ^ (-N) := by
    dsimp only [Q₀]
    rw [toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow,
      norm_toLp_dilate_sq hs₀.le hr_pos, hQ_norm, one_pow, mul_one]
  have hQ₀_norm_pos : 0 < ‖Q₀.toLp‖ := by
    have hsq : 0 < ‖Q₀.toLp‖ ^ 2 := by rw [hQ₀_norm_sq]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hsq))
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ by
    rw [h0, toLp_zero, norm_zero] at hQ₀_norm_pos; exact lt_irrefl 0 hQ₀_norm_pos
  have hQ₀_ae : (Q₀.toLp : E → ℝ) =ᵐ[volume] fun x : E ↦ α * Q.toLp (r • x) := by
    filter_upwards [toLp_smul α (Q.dilate hs₀.le hr_pos) ▸
      Lp.coeFn_smul α (Q.dilate hs₀.le hr_pos).toLp, dilate_toLp_ae hs₀.le hr_pos Q] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  have hqmp_r : QuasiMeasurePreserving (fun x : E ↦ r • x) (volume : Measure E) volume := by
    refine ⟨(continuous_const_smul r).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul (volume : Measure E) hr_pos.ne']
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hQ₀_nn : 0 ≤ᵐ[volume] (Q₀.toLp : E → ℝ) := by
    filter_upwards [hQ₀_ae, hqmp_r.ae hQ_nn] with x hx hnn
    rw [hx]; exact mul_nonneg hα_pos.le hnn
  have hQ₀_symm : Q₀.toLp =ᵐ[volume] symmRearrFun Q₀ := by
    have hQ₀_abs : (fun x : E ↦ ENNReal.ofReal |Q₀.toLp x|) =ᵐ[volume]
        fun x : E ↦ ENNReal.ofReal α * ENNReal.ofReal |Q.toLp (r • x)| := by
      filter_upwards [hQ₀_ae] with x hx
      rw [hx, abs_mul, abs_of_pos hα_pos, ENNReal.ofReal_mul hα_pos.le]
    have hsch_eq : TauCeti.schwarzRearrangement volume (fun y : E ↦ ENNReal.ofReal |Q₀.toLp y|) =
        fun x : E ↦ ENNReal.ofReal α *
          TauCeti.schwarzRearrangement volume (fun y : E ↦ ENNReal.ofReal |Q.toLp y|) (r • x) := by
      rw [TauCeti.schwarzRearrangement_congr_ae volume hQ₀_abs]
      ext x
      rw [TauCeti.schwarzRearrangement_def, TauCeti.schwarzRearrangement_def]
      have hvol_smul : ∀ (S : Set E), volume ((fun y : E ↦ r • y) ⁻¹' S) =
          ENNReal.ofReal (r ^ N)⁻¹ * volume S := fun S ↦ by
        have hpre := Measure.addHaar_preimage_smul (volume : Measure E) hr_pos.ne' S
        rw [hpre, abs_of_pos (inv_pos.mpr (pow_pos hr_pos _)), Real.rpow_natCast]
      have hvol_ball : volume (ball (0 : E) ‖r • x‖) =
          ENNReal.ofReal (r ^ N) * volume (ball (0 : E) ‖x‖) := by
        have hball_eq : ball (0 : E) ‖r • x‖ = (fun y : E ↦ r⁻¹ • y) ⁻¹' ball (0 : E) ‖x‖ := by
          ext y
          simp only [mem_ball, dist_zero_right, mem_preimage, norm_smul, Real.norm_eq_abs,
            abs_of_pos hr_pos, abs_of_pos (inv_pos.mpr hr_pos)]
          rw [inv_mul_lt_iff₀ hr_pos]
        rw [hball_eq, Measure.addHaar_preimage_smul (volume : Measure E) (inv_ne_zero hr_pos.ne'),
          inv_pow, inv_inv, abs_of_pos (pow_pos hr_pos _), Real.rpow_natCast]
      have hsub_eq : ∀ t : ℝ≥0∞,
          volume {y : E | t < ENNReal.ofReal α * ENNReal.ofReal |Q.toLp (r • y)|} =
            ENNReal.ofReal (r ^ N)⁻¹ *
              volume {z : E | t / ENNReal.ofReal α < ENNReal.ofReal |Q.toLp z|} := fun t ↦ by
        rw [← hvol_smul]
        congr 1; ext y
        simp only [mem_preimage, mem_ofPred_eq]
        rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hα_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      have hmul_sup : ENNReal.ofReal α *
          (⨆ (u : ℝ≥0∞) (_ : volume (ball (0 : E) ‖r • x‖) <
            volume {z : E | u < ENNReal.ofReal |Q.toLp z|}), u) =
          ⨆ (u : ℝ≥0∞) (_ : volume (ball (0 : E) ‖r • x‖) <
            volume {z : E | u < ENNReal.ofReal |Q.toLp z|}), ENNReal.ofReal α * u := by
        rw [ENNReal.mul_iSup]
        congr 1; ext u; rw [ENNReal.mul_iSup]
      rw [hmul_sup]
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun t ht ↦ ?_
        rw [hsub_eq t] at ht
        have ht' : volume (ball (0 : E) ‖r • x‖) <
            volume {z : E | t / ENNReal.ofReal α < ENNReal.ofReal |Q.toLp z|} := by
          rw [hvol_ball]
          have hrN_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (r ^ N) :=
            ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr_pos N)
          have h1 := ENNReal.mul_lt_mul_right hrN_pos.ne' ENNReal.ofReal_ne_top ht
          rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le N),
            mul_inv_cancel₀ (Real.rpow_pos_of_pos hr_pos N).ne', ENNReal.ofReal_one, one_mul] at h1
        have hle := le_iSup₂ (f := fun (u : ℝ≥0∞)
          (_ : volume (ball (0 : E) ‖r • x‖) <
            volume {z : E | u < ENNReal.ofReal |Q.toLp z|}) ↦ ENNReal.ofReal α * u)
          (t / ENNReal.ofReal α) ht'
        rwa [ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hα_pos).ne'
          ENNReal.ofReal_ne_top] at hle
      · refine iSup₂_le fun u hu ↦ ?_
        have ht' : volume (ball (0 : E) ‖x‖) <
            volume {y : E | ENNReal.ofReal α * u <
              ENNReal.ofReal α * ENNReal.ofReal |Q.toLp (r • y)|} := by
          rw [hsub_eq, mul_comm (ENNReal.ofReal α) u,
            ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hα_pos).ne' ENNReal.ofReal_ne_top]
          rw [hvol_ball] at hu
          have hrN_inv_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (r ^ N)⁻¹ :=
            ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.rpow_pos_of_pos hr_pos N))
          have h1 := ENNReal.mul_lt_mul_right hrN_inv_pos.ne' ENNReal.ofReal_ne_top hu
          rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hr_pos.le N)),
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hr_pos N).ne', ENNReal.ofReal_one, one_mul] at h1
        exact le_iSup₂ (f := fun (t : ℝ≥0∞)
          (_ : volume (ball (0 : E) ‖x‖) <
            volume {y : E | t < ENNReal.ofReal α * ENNReal.ofReal |Q.toLp (r • y)|}) ↦ t)
          (ENNReal.ofReal α * u) ht'
    filter_upwards [hQ₀_ae, hqmp_r.ae hQ_symm] with x hx hxs
    rw [hx, symmRearrFun_apply, hsch_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα_pos.le,
      ← symmRearrFun_apply, hxs]
  -- Weak ground-state PDE for `Q₀`.
  have hPDE : ∀ v : RealFracSobolev E s,
      Q₀.fracDirichletForm v + ⟪Q₀.toLp, v.toLp⟫_ℝ =
        ∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ (m - 2) * Q₀.toLp x * v.toLp x := by
    intro v
    set w : RealFracSobolev E s := v.dilate hs₀.le (inv_pos.mpr hr_pos)
    have hv_eq : v = w.dilate hs₀.le hr_pos := by
      apply toLp_injective; refine Lp.ext ?_
      filter_upwards [dilate_toLp_ae hs₀.le hr_pos w,
        hqmp_r.ae_eq_comp (dilate_toLp_ae hs₀.le (inv_pos.mpr hr_pos) v)] with x hx1 hx2
      simp only [Function.comp_apply] at hx2
      rw [hx1, hx2, inv_smul_smul₀ hr_pos.ne']
    have hEL := eulerLagrange_of_inhomogGN_optimizer hs₀ hN hb0 hm1 hm_low hm_high
      hQ_semi hQ_norm hQ_den w
    have hdir : Q₀.fracDirichletForm v = α * r ^ (2 * s - N) * Q.fracDirichletForm w := by
      dsimp only [Q₀]
      rw [hv_eq, fracDirichletForm_smul_left, fracDirichletForm_dilate hs₀.le hr_pos, mul_assoc]
    have hinn : ⟪Q₀.toLp, v.toLp⟫_ℝ = α * r ^ (-N) * ⟪Q.toLp, w.toLp⟫_ℝ := by
      dsimp only [Q₀]
      rw [hv_eq, toLp_smul, real_inner_smul_left, inner_toLp_dilate hs₀.le hr_pos, mul_assoc]
    have hnonlin : (∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ (m - 2) * Q₀.toLp x * v.toLp x) =
        α ^ (m - 1) * r ^ (b - N) *
          ∫ y : E, ‖y‖ ^ (-b) * |Q.toLp y| ^ (m - 2) * Q.toLp y * w.toLp y := by
      have hcongr : (∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ (m - 2) * Q₀.toLp x * v.toLp x) =
          ∫ x : E, α ^ (m - 1) * (‖x‖ ^ (-b) * |Q.toLp (r • x)| ^ (m - 2) *
            Q.toLp (r • x) * w.toLp (r • x)) := by
        refine integral_congr_ae ?_
        filter_upwards [hQ₀_ae, hv_eq ▸ dilate_toLp_ae hs₀.le hr_pos w] with x hx1 hx2
        rw [hx1, hx2, abs_mul, abs_of_pos hα_pos, Real.mul_rpow hα_pos.le (abs_nonneg _),
          show α ^ (m - 1) = α ^ (m - 2) * α by
            rw [show m - 1 = (m - 2) + 1 by ring, Real.rpow_add hα_pos, Real.rpow_one]]
        ring
      rw [hcongr, integral_const_mul]
      have hsub := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
        (fun y : E ↦ ‖y‖ ^ (-b) * |Q.toLp y| ^ (m - 2) * Q.toLp y * w.toLp y) r (hR := hr_pos.le)
      have hpt : ∀ x : E, ‖r • x‖ ^ (-b) * |Q.toLp (r • x)| ^ (m - 2) * Q.toLp (r • x) *
            w.toLp (r • x) =
          r ^ (-b) * (‖x‖ ^ (-b) * |Q.toLp (r • x)| ^ (m - 2) * Q.toLp (r • x) *
            w.toLp (r • x)) := fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, Real.mul_rpow hr_pos.le (norm_nonneg x)]
        ring
      have h1 : (∫ x : E, ‖r • x‖ ^ (-b) * |Q.toLp (r • x)| ^ (m - 2) * Q.toLp (r • x) *
            w.toLp (r • x)) =
          r ^ (-b) * ∫ x : E, ‖x‖ ^ (-b) * |Q.toLp (r • x)| ^ (m - 2) * Q.toLp (r • x) *
            w.toLp (r • x) := by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall hpt)
      rw [h1, smul_eq_mul] at hsub
      have hr_neg : r ^ (-b) ≠ 0 := (Real.rpow_pos_of_pos hr_pos (-b)).ne'
      have hpow : (r ^ (-b))⁻¹ * (r ^ (Module.finrank ℝ E))⁻¹ = r ^ (b - N) := by
        rw [← Real.rpow_natCast r (Module.finrank ℝ E), ← Real.rpow_neg hr_pos.le,
          ← Real.rpow_neg hr_pos.le, neg_neg, ← Real.rpow_add hr_pos, sub_eq_add_neg]
      have h2 : (∫ x : E, ‖x‖ ^ (-b) * |Q.toLp (r • x)| ^ (m - 2) * Q.toLp (r • x) *
            w.toLp (r • x)) =
          r ^ (b - N) * ∫ y : E, ‖y‖ ^ (-b) * |Q.toLp y| ^ (m - 2) * Q.toLp y * w.toLp y := by
        calc _ = (r ^ (-b))⁻¹ * (r ^ (-b) * ∫ x : E, ‖x‖ ^ (-b) * |Q.toLp (r • x)| ^ (m - 2) *
                Q.toLp (r • x) * w.toLp (r • x)) := by rw [inv_mul_cancel_left₀ hr_neg]
          _ = (r ^ (-b))⁻¹ * ((r ^ (Module.finrank ℝ E))⁻¹ *
                ∫ y : E, ‖y‖ ^ (-b) * |Q.toLp y| ^ (m - 2) * Q.toLp y * w.toLp y) := by rw [hsub]
          _ = r ^ (b - N) * ∫ y : E, ‖y‖ ^ (-b) * |Q.toLp y| ^ (m - 2) * Q.toLp y * w.toLp y := by
                rw [← mul_assoc, hpow]
      rw [h2, mul_assoc]
    have hcoeff1 : α * r ^ (2 * s - N) = (α * r ^ (-N) / (1 - θ)) * θ := by
      rw [show 2 * s - N = 2 * s + (-N) by ring, Real.rpow_add hr_pos, hr_2s]
      field_simp [h1mθ_pos.ne']
    have hcoeff3 : α ^ (m - 1) * r ^ (b - N) = (α * r ^ (-N) / (1 - θ)) * C⁻¹ := by
      rw [show m - 1 = (m - 2) + 1 by ring, Real.rpow_add hα_pos, Real.rpow_one, hα_m2,
        show b - N = b + (-N) by ring, Real.rpow_add hr_pos]
      have hrb : r ^ (-b) * r ^ b = 1 := by
        rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
      calc C⁻¹ * (1 - θ)⁻¹ * r ^ (-b) * α * (r ^ b * r ^ (-N))
          = (α * r ^ (-N) * (1 - θ)⁻¹ * C⁻¹) * (r ^ (-b) * r ^ b) := by ring
        _ = (α * r ^ (-N) / (1 - θ)) * C⁻¹ := by rw [hrb, mul_one, div_eq_mul_inv]
    rw [hdir, hinn, hnonlin, hcoeff1, hcoeff3]
    calc (α * r ^ (-N) / (1 - θ)) * θ * Q.fracDirichletForm w +
          α * r ^ (-N) * ⟪Q.toLp, w.toLp⟫_ℝ
        = (α * r ^ (-N) / (1 - θ)) *
            (θ * Q.fracDirichletForm w + (1 - θ) * ⟪Q.toLp, w.toLp⟫_ℝ) := by
          field_simp [h1mθ_pos.ne']
      _ = (α * r ^ (-N) / (1 - θ)) *
            (C⁻¹ * ∫ y : E, ‖y‖ ^ (-b) * |Q.toLp y| ^ (m - 2) * Q.toLp y * w.toLp y) := by
          rw [hEL]
      _ = (α * r ^ (-N) / (1 - θ)) * C⁻¹ *
            ∫ y : E, ‖y‖ ^ (-b) * |Q.toLp y| ^ (m - 2) * Q.toLp y * w.toLp y := by ring
  -- Pohozaev–Nehari identities and optimal constant formula.
  have hQ₀_semi : Q₀.fracSeminormSq = (θ / (1 - θ)) * ‖Q₀.toLp‖ ^ 2 := by
    dsimp only [Q₀]
    rw [fracSeminormSq_smul, fracSeminormSq_dilate hs₀.le hr_pos, hQ_semi, mul_one,
      hQ₀_norm_sq, show 2 * s - N = 2 * s + (-N) by ring, Real.rpow_add hr_pos, hr_2s]
    ring
  have hQ₀_int : (∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ m) = (1 - θ)⁻¹ * ‖Q₀.toLp‖ ^ 2 := by
    have htest := hPDE Q₀
    rw [← fracSeminormSq_def, real_inner_self_eq_norm_sq, hQ₀_semi] at htest
    have heq_int : (∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ (m - 2) * Q₀.toLp x * Q₀.toLp x) =
        ∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ m := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases h0 : Q₀.toLp x = 0
      · simp [h0, Real.zero_rpow hm0.ne']
      · have hpos : 0 < |Q₀.toLp x| := abs_pos.mpr h0
        calc ‖x‖ ^ (-b) * |Q₀.toLp x| ^ (m - 2) * Q₀.toLp x * Q₀.toLp x
            = ‖x‖ ^ (-b) * (|Q₀.toLp x| ^ (m - 2) * (Q₀.toLp x) ^ 2) := by ring
          _ = ‖x‖ ^ (-b) * (|Q₀.toLp x| ^ (m - 2) * |Q₀.toLp x| ^ (2 : ℝ)) := by
              rw [← sq_abs, ← Real.rpow_natCast |Q₀.toLp x| 2, Nat.cast_ofNat]
          _ = ‖x‖ ^ (-b) * |Q₀.toLp x| ^ m := by
              rw [← Real.rpow_add hpos, show m - 2 + 2 = m by ring]
    rw [heq_int] at htest
    rw [← htest]
    field_simp [h1mθ_pos.ne']; ring
  have hC_eq : C = (1 - θ)⁻¹ * ((1 - θ) / θ) ^ (m * θ / 2) * ‖Q₀.toLp‖ ^ (2 - m) := by
    have hquot : inhomogGNQuotient s b m Q₀ = C⁻¹ := by
      dsimp only [Q₀]
      rw [inhomogGNQuotient_smul hα_pos.ne', inhomogGNQuotient_dilate hs₀ hm0 hr_pos,
        inhomogGNQuotient_def, hQ_semi, hQ_norm, hQ_den, Real.one_rpow, Real.one_rpow, mul_one,
        one_div]
    rw [inhomogGNQuotient_def, hQ₀_semi, hQ₀_int] at hquot
    have hinv := congrArg Inv.inv hquot
    rw [inv_inv, inv_div] at hinv
    have hpow_norm : ‖Q₀.toLp‖ ^ (2 : ℝ) / (‖Q₀.toLp‖ ^ (m * θ) * ‖Q₀.toLp‖ ^ (m * (1 - θ))) =
        ‖Q₀.toLp‖ ^ (2 - m) := by
      rw [← Real.rpow_add hQ₀_norm_pos, show m * θ + m * (1 - θ) = m by ring,
        ← Real.rpow_sub hQ₀_norm_pos]
    have hpow_θ : ((θ / (1 - θ)) ^ (m * θ / 2))⁻¹ = ((1 - θ) / θ) ^ (m * θ / 2) := by
      rw [← Real.inv_rpow (div_nonneg hθ_pos.le h1mθ_pos.le), inv_div]
    have hpow_sq : (‖Q₀.toLp‖ ^ 2) ^ (m * θ / 2) = ‖Q₀.toLp‖ ^ (m * θ) := by
      rw [← Real.rpow_natCast ‖Q₀.toLp‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    rw [← hinv, Real.mul_rpow (div_nonneg hθ_pos.le h1mθ_pos.le) (sq_nonneg _), hpow_sq,
      ← Real.rpow_natCast ‖Q₀.toLp‖ 2, Nat.cast_ofNat]
    change (1 - θ)⁻¹ * ‖Q₀.toLp‖ ^ (2 : ℝ) /
        ((θ / (1 - θ)) ^ (m * θ / 2) * ‖Q₀.toLp‖ ^ (m * θ) * ‖Q₀.toLp‖ ^ (m * (1 - θ))) = _
    calc (1 - θ)⁻¹ * ‖Q₀.toLp‖ ^ (2 : ℝ) /
          ((θ / (1 - θ)) ^ (m * θ / 2) * ‖Q₀.toLp‖ ^ (m * θ) * ‖Q₀.toLp‖ ^ (m * (1 - θ)))
        = (1 - θ)⁻¹ * ((θ / (1 - θ)) ^ (m * θ / 2))⁻¹ *
            (‖Q₀.toLp‖ ^ (2 : ℝ) / (‖Q₀.toLp‖ ^ (m * θ) * ‖Q₀.toLp‖ ^ (m * (1 - θ)))) := by
          ring
      _ = (1 - θ)⁻¹ * ((1 - θ) / θ) ^ (m * θ / 2) * ‖Q₀.toLp‖ ^ (2 - m) := by
          rw [hpow_θ, hpow_norm]
  exact ⟨Q₀, hQ₀_ne, hQ₀_nn, hQ₀_symm, hPDE, hQ₀_semi, hQ₀_int, hC_eq⟩

end EulerLagrange

/-! ### 2. `L^∞` Regularity, Resolvent Representation, Continuity, Strict Positivity, and Decay -/

section RegularityAndDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Moser `L^∞` regularity for singular fractional ground states**: if `0 < s < 1`,
`2 * s < dim E`, `0 < b < 2 * s`, `2 < m < (2 * dim E - 2 * b) / (dim E - 2 * s)`, and `0 ≤ η`,
then every nonnegative weak subsolution `u : RealFracSobolev E s` of
`u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ ≤ ∫ x, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v x`
belongs to `L^∞(E)`. -/
theorem memLp_top_of_singularGroundState {s b m η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hm2 : 2 < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) /
      ((Module.finrank ℝ E : ℝ) - 2 * s))
    (hη : 0 ≤ η) {u : RealFracSobolev E s} (hu_nn : 0 ≤ᵐ[volume] (u.toLp : E → ℝ))
    (hsub : ∀ v : RealFracSobolev E s, 0 ≤ᵐ[volume] (v.toLp : E → ℝ) →
      u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ ≤
        ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 2) * u.toLp x * v.toLp x) :
    MemLp u.toLp ⊤ volume := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hsub_pos : 0 < N - 2 * s := sub_pos.mpr hN
  have hm2_pos : 0 < m - 2 := sub_pos.mpr hm2
  have hcrit_gt2 : 2 < critExp E s := two_lt_critExp hs₀ hN
  have hcrit_pos : 0 < critExp E s := zero_lt_two.trans hcrit_gt2
  have hupper_gt : max (N / (2 * s)) (2 * N / (N * (m - 2) + 2 * b)) <
      critExp E s * N / (N * (m - 2) + critExp E s * b) := by
    have hden_crit : 0 < N * (m - 2) + critExp E s * b := by positivity
    refine max_lt ?_ ?_
    · rw [div_lt_div_iff₀ (by positivity) hden_crit, critExp_def]
      have hm_sub : m * (N - 2 * s) < 2 * N - 2 * b := (lt_div_iff₀ hsub_pos).mp hm_high
      have hkey : (N * (m - 2) * (N - 2 * s) + 2 * N * b) * N < 2 * N * N * (2 * s) := by
        have h1 : N * (m - 2) * (N - 2 * s) + 2 * N * b < 2 * N * (2 * s) := by nlinarith [hm_sub]
        exact (mul_lt_mul_of_pos_right h1 hN_pos).trans_eq (by ring)
      have heq1 : N * (N * (m - 2) + 2 * N / (N - 2 * s) * b) =
          (N * (m - 2) * (N - 2 * s) + 2 * N * b) * N / (N - 2 * s) := by
        field_simp [hsub_pos.ne']
      have heq2 : 2 * N / (N - 2 * s) * N * (2 * s) = 2 * N * N * (2 * s) / (N - 2 * s) := by
        field_simp [hsub_pos.ne']
      rw [heq1, heq2]
      exact (div_lt_div_iff_of_pos_right hsub_pos).mpr hkey
    · rw [div_lt_div_iff₀ (by positivity) hden_crit]
      have h1 : 0 < N * N * (m - 2) := by positivity
      nlinarith
  obtain ⟨p, hp_low, hp_high⟩ := exists_between hupper_gt
  have hp_moser : N / (2 * s) < p := (le_max_left _ _).trans_lt hp_low
  have hp_emb_low : 2 * N / (N * (m - 2) + 2 * b) < p := (le_max_right _ _).trans_lt hp_low
  set c : E → ℝ := fun x ↦ ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 2)
  have hc_mem : MemLp c (ENNReal.ofReal p) volume :=
    (memLp_abs_rpow_mul_norm_neg_rpow hs₀ hN hb0 hm2_pos hp_emb_low hp_high u).ae_eq
      (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hc_nn : 0 ≤ᵐ[volume] c := Filter.Eventually.of_forall fun _ ↦ by positivity
  obtain ⟨_, _, hmoser⟩ := exists_eLpNorm_top_le_of_subsolution (E := E) hs₀ hs₁ hN hp_moser
    ENNReal.toReal_nonneg
  refine (hmoser u c hu_nn hc_nn hc_mem le_rfl fun φ hφ_nn _ ↦ ?_).1
  have hinn_nn : 0 ≤ ⟪u.toLp, φ.toLp⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_nonneg_of_ae (hu_nn.mp (hφ_nn.mono fun x hφ hu ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; exact mul_nonneg hφ hu))
  have hrew : (∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 2) * u.toLp x * φ.toLp x) =
      ∫ x : E, c x * u x * φ x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)
  linarith [hsub φ hφ_nn, mul_nonneg hη hinn_nn, hrew]

/-- Local and exterior `L^1` and `L^{p₀}` membership for the singular nonlinearity
`g(x) = ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x` given `L^∞` and `O(‖x‖^{-N - 2s})` exterior bounds. -/
private lemma memLp_one_and_subcrit_of_bdd_decay {s b m R M C_tail : ℝ} (_hs₀ : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hbs : b < 2 * s) (hm2 : 2 < m)
    (hR : 0 < R) (_hM : 0 < M) (hC : 0 < C_tail) {u : RealFracSobolev E s}
    (hu_nn : 0 ≤ᵐ[volume] (u.toLp : E → ℝ))
    (hu_bdd : ∀ᵐ x : E ∂volume, |u.toLp x| ≤ M)
    (hu_tail : ∀ᵐ x : E ∂volume, 2 * R ≤ ‖x‖ →
      u.toLp x ≤ C_tail * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s)) :
    let g : E → ℝ := fun x ↦ ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 2) * u.toLp x
    MemLp g 1 volume ∧
      ∃ p₀ : ℝ, (Module.finrank ℝ E : ℝ) / (2 * s) < p₀ ∧ MemLp g (ENNReal.ofReal p₀) volume := by
  intro g
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
  have hm1_gt1 : 1 < m - 1 := by linarith
  have hm1_pos : 0 < m - 1 := zero_lt_one.trans hm1_gt1
  have hg_meas : AEStronglyMeasurable g volume :=
    (((measurable_norm.pow_const (-b)).aemeasurable.mul
      ((Lp.aestronglyMeasurable u.toLp).norm.aemeasurable.pow_const (m - 2))).mul
      (Lp.aestronglyMeasurable u.toLp).aemeasurable).aestronglyMeasurable
  have hg_norm : ∀ x : E, ‖g x‖ = ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 1) := fun x ↦ by
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc]
    congr 1
    by_cases h0 : u.toLp x = 0
    · rw [h0, abs_zero, mul_zero, Real.zero_rpow hm1_pos.ne']
    · rw [show m - 1 = (m - 2) + 1 by ring, Real.rpow_add (abs_pos.mpr h0), Real.rpow_one]
  -- Helper proving `MemLp g (ofReal q) volume` for any `1 ≤ q` with `b * q < N`.
  have hmem_q : ∀ {q : ℝ}, 1 ≤ q → b * q < N → MemLp g (ENNReal.ofReal q) volume := by
    intro q hq1 hbq
    have hq_pos : 0 < q := zero_lt_one.trans_le hq1
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hB_mem : MemLp g (ENNReal.ofReal q) (volume.restrict (ball (0 : E) (2 * R))) := by
      have hw := (memLp_norm_neg_rpow_ball (E := E) (R := 2 * R) hq_pos hbq).const_mul (M ^ (m - 1))
      refine hw.mono' hg_meas.restrict ?_
      filter_upwards [ae_restrict_of_ae hu_bdd] with x hx
      rw [hg_norm x, mul_comm (M ^ (m - 1))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hx hm1_pos.le) (Real.rpow_nonneg (norm_nonneg x) _)
    have hC_mem : MemLp g (ENNReal.ofReal q) (volume.restrict (ball (0 : E) (2 * R))ᶜ) := by
      set α : ℝ := b + (N + 2 * s) * (m - 1)
      have hαq : N < α * q := by
        have h1 : N < α := by dsimp [α]; nlinarith
        nlinarith
      have hw :=
        (memLp_norm_neg_rpow_compl_ball (E := E) (R := 2 * R) (by positivity) hq_pos hαq).const_mul
          (C_tail ^ (m - 1))
      refine hw.mono' hg_meas.restrict ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl,
        ae_restrict_of_ae hu_nn, ae_restrict_of_ae hu_tail] with x hx hnn htail
      rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
      have hx_pos : 0 < ‖x‖ := by linarith
      have hle_u : |u.toLp x| ≤ C_tail * ‖x‖ ^ (-N - 2 * s) := by
        rw [abs_of_nonneg hnn]; exact htail hx
      rw [hg_norm x]
      calc ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 1)
          ≤ ‖x‖ ^ (-b) * (C_tail * ‖x‖ ^ (-N - 2 * s)) ^ (m - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hle_u hm1_pos.le)
              (Real.rpow_nonneg hx_pos.le _)
        _ = C_tail ^ (m - 1) * ‖x‖ ^ (-α) := by
            rw [Real.mul_rpow hC.le (Real.rpow_nonneg hx_pos.le _),
              ← Real.rpow_mul hx_pos.le, ← mul_assoc, mul_comm (‖x‖ ^ (-b)), mul_assoc,
              ← Real.rpow_add hx_pos]
            congr 2; dsimp [α]; ring
    rw [← integrable_norm_rpow_iff hg_meas hq0 ENNReal.ofReal_ne_top]
    have hB_int := hB_mem.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
    have hC_int := hC_mem.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
    have hB_ind : Integrable
        ((ball (0 : E) (2 * R)).indicator fun x ↦ ‖g x‖ ^ (ENNReal.ofReal q).toReal) volume :=
      (integrable_indicator_iff isOpen_ball.measurableSet).mpr hB_int
    have hC_ind : Integrable
        ((ball (0 : E) (2 * R))ᶜ.indicator fun x ↦ ‖g x‖ ^ (ENNReal.ofReal q).toReal) volume :=
      (integrable_indicator_iff isOpen_ball.measurableSet.compl).mpr hC_int
    refine (hB_ind.add hC_ind).congr (.of_forall fun x ↦ ?_)
    by_cases hxB : x ∈ ball (0 : E) (2 * R)
    · simp [hxB]
    · simp [hxB]
  have h1 : MemLp g 1 volume := by
    rw [← ENNReal.ofReal_one]
    exact hmem_q le_rfl (by linarith)
  have hp_gap : N / (2 * s) < N / b := div_lt_div_of_pos_left hN_pos hb0 hbs
  obtain ⟨p₀, hp₀_low, hp₀_high⟩ := exists_between hp_gap
  have hp₀_ge1 : 1 ≤ p₀ := le_of_lt (((one_lt_div (by positivity)).mpr hN).trans hp₀_low)
  have hbp₀ : b * p₀ < N := by
    have := (lt_div_iff₀ hb0).mp hp₀_high
    linarith
  exact ⟨h1, p₀, hp₀_low, hmem_q hp₀_ge1 hbp₀⟩

/-- Exact `L¹` identification `u.toLp =ᵐ[volume] fracResolventConv s η g` for any weak solution of
`(-Δ)^s u + η u = g` with `Integrable g volume`, without assuming `g ∈ L²(E)`. -/
private lemma eq_ae_fracResolventConv_of_weak_sol_integrable {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) {u : RealFracSobolev E s} {g : E → ℝ} (hg_int : Integrable g volume)
    (hsol : ∀ v : RealFracSobolev E s,
      u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ = ∫ x : E, g x * v.toLp x) :
    (u.toLp : E → ℝ) =ᵐ[volume] fracResolventConv s η g := by
  have hle : (u.toLp : E → ℝ) ≤ᵐ[volume] fracResolventConv s η g :=
    fracResolvent_le_conv_of_subsolution hs₀ hs₁ hη le_rfl u (memLp_one_iff_integrable.mpr hg_int)
      fun v _ ↦ (hsol v).le
  have hle_neg : ((-u).toLp : E → ℝ) ≤ᵐ[volume] fracResolventConv s η (-g) := by
    refine fracResolvent_le_conv_of_subsolution hs₀ hs₁ hη le_rfl (-u)
      (memLp_one_iff_integrable.mpr hg_int.neg) fun v _ ↦ ?_
    have h1 := hsol v
    have hdir : (-u).fracDirichletForm v = -u.fracDirichletForm v := by
      rw [← neg_one_smul ℝ u, fracDirichletForm_smul_left]; ring
    have hinn : ⟪(-u).toLp, v.toLp⟫_ℝ = -⟪u.toLp, v.toLp⟫_ℝ := by
      rw [toLp_neg, inner_neg_left]
    have hint_neg : (∫ x : E, (-g) x * v.toLp x) = -(∫ x : E, g x * v.toLp x) := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun x ↦ by simp)
    rw [hdir, hinn, hint_neg]
    linarith
  have hconv_neg : ∀ x : E, fracResolventConv s η (-g) x = -fracResolventConv s η g x := fun x ↦ by
    rw [fracResolventConv_apply, fracResolventConv_apply, ← integral_neg]
    exact integral_congr_ae (.of_forall fun y ↦ by simp)
  filter_upwards [hle, hle_neg, toLp_neg u ▸ Lp.coeFn_neg u.toLp] with x hx1 hx2 hx3
  rw [hx3, Pi.neg_apply, hconv_neg x] at hx2
  linarith

/-- **Resolvent representation, continuity, `C₀(E)` decay, strict positivity, and
`O(‖x‖^{-N - 2s})` tail decay for singular fractional ground states**: for `0 < s < 1`,
`2 * s < dim E`, `0 < b < 2 * s`, `2 < m < (2 * dim E - 2 * b) / (dim E - 2 * s)`, and `0 < η`,
every nonzero nonnegative weak solution `u : RealFracSobolev E s` of
`u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ = ∫ x, ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x * v x`
agrees a.e. with a continuous representative `u_pt : E → ℝ` (explicitly
`fracResolventConv s η (fun x ↦ ‖x‖ ^ (-b) * |u x| ^ (m - 2) * u x)`) that vanishes at infinity,
is strictly positive everywhere on `E`, and obeys `u_pt x ≤ C * ‖x‖ ^ (-dim E - 2 * s)` for all
`x : E` with `1 ≤ ‖x‖`. -/
theorem exists_continuous_pos_decay_of_singularGroundState {s b m η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hbs : b < 2 * s) (hm2 : 2 < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) /
      ((Module.finrank ℝ E : ℝ) - 2 * s))
    (hη : 0 < η) {u : RealFracSobolev E s} (hu_ne : u ≠ 0) (hu_nn : 0 ≤ᵐ[volume] (u.toLp : E → ℝ))
    (hsol : ∀ v : RealFracSobolev E s,
      u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ =
        ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 2) * u.toLp x * v.toLp x) :
    let g : E → ℝ := fun x ↦ ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 2) * u.toLp x
    let u_pt : E → ℝ := fracResolventConv s η g
    MemLp u.toLp ⊤ volume ∧
      (u.toLp : E → ℝ) =ᵐ[volume] u_pt ∧
      Continuous u_pt ∧
      Tendsto u_pt (Bornology.cobounded E) (𝓝 0) ∧
      (∀ x : E, 0 < u_pt x) ∧
      (∀ᵐ x : E ∂volume, 0 < u.toLp x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : E, 1 ≤ ‖x‖ →
        u_pt x ≤ C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) := by
  intro g u_pt
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
  have hm1 : 1 < m := by linarith
  have hm0 : 0 < m := by linarith
  have hm2_pos : 0 < m - 2 := sub_pos.mpr hm2
  have hm1_pos : 0 < m - 1 := by linarith
  have hm_low : 2 - 2 * b / N < m := by
    have : 0 < 2 * b / N := by positivity
    linarith
  -- Step 1: `L^∞` bound via fractional Moser iteration.
  have hu_top : MemLp u.toLp ⊤ volume :=
    memLp_top_of_singularGroundState hs₀ hs₁ hN hb0 hm2 hm_high hη.le hu_nn fun v _ ↦ (hsol v).le
  set M_top : ℝ := (eLpNorm u.toLp ⊤ volume).toReal
  set M : ℝ := M_top + 1
  have hM_pos : 0 < M := by dsimp [M, M_top]; positivity
  have hu_bdd : ∀ᵐ x : E ∂volume, |u.toLp x| ≤ M := by
    have hu_ess := ae_le_eLpNormEssSup (f := (u.toLp : E → ℝ)) (μ := volume)
    filter_upwards [hu_ess] with x hx
    have hu_meas : AEStronglyMeasurable (u.toLp : E → ℝ) volume :=
      Lp.aestronglyMeasurable u.toLp
    have hfin : eLpNormEssSup (u.toLp : E → ℝ) volume ≠ ⊤ := by
      have hne := hu_top.eLpNorm_ne_top
      rwa [eLpNorm_exponent_top hu_meas] at hne
    have hle : ‖u.toLp x‖ ≤ M_top := by
      have h1 : ‖u.toLp x‖ₑ.toReal ≤ (eLpNormEssSup (u.toLp : E → ℝ) volume).toReal :=
        ENNReal.toReal_mono hfin hx
      rwa [toReal_eNorm, ← eLpNorm_exponent_top hu_meas] at h1
    rw [Real.norm_eq_abs] at hle
    dsimp [M]; linarith
  -- Step 2: Exterior `O(‖x‖^{-N - 2s})` bound via compactly supported subsolution comparison.
  set R : ℝ := max 1 ((2 * M ^ (m - 2) / η) ^ (1 / b) + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hR_small : R ^ (-b) * M ^ (m - 2) ≤ η / 2 := by
    have hR_gt : (2 * M ^ (m - 2) / η) ^ (1 / b) < R := (lt_add_one _).trans_le (le_max_right _ _)
    have hRb : 2 * M ^ (m - 2) / η < R ^ b := by
      have := Real.rpow_lt_rpow (by positivity) hR_gt hb0
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hb0.ne', Real.rpow_one] at this
    rw [Real.rpow_neg hR_pos.le, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hR_pos b)]
    linarith [(div_lt_iff₀ hη).mp hRb]
  set f_in : E → ℝ := (closedBall (0 : E) R).indicator g
  have hg_nn : 0 ≤ᵐ[volume] g :=
    hu_nn.mono fun x hx ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) hx
  have hf_in_nn : 0 ≤ᵐ[volume] f_in :=
    hg_nn.mono fun x hx ↦ indicator_nonneg (fun _ _ ↦ hx) x
  have hf_in_supp : ∀ᵐ y : E ∂volume, y ∉ closedBall (0 : E) R → f_in y = 0 :=
    .of_forall fun y hy ↦ indicator_of_notMem hy g
  have hg_meas : AEStronglyMeasurable g volume :=
    (((measurable_norm.pow_const (-b)).aemeasurable.mul
      ((Lp.aestronglyMeasurable u.toLp).norm.aemeasurable.pow_const (m - 2))).mul
      (Lp.aestronglyMeasurable u.toLp).aemeasurable).aestronglyMeasurable
  have hf_in_int : Integrable f_in volume := by
    have hball_int : IntegrableOn (fun x : E ↦ M ^ (m - 1) * ‖x‖ ^ (-b)) (ball (0 : E) (R + 1))
        volume :=
      (integrableOn_norm_neg_rpow_ball (E := E) (R := R + 1) (by linarith)).const_mul _
    refine (hball_int.integrable_indicator isOpen_ball.measurableSet).mono'
      (hg_meas.indicator isClosed_closedBall.measurableSet) ?_
    filter_upwards [hu_bdd] with x hx
    by_cases hxB : x ∈ closedBall (0 : E) R
    · have hxB1 : x ∈ ball (0 : E) (R + 1) := closedBall_subset_ball (lt_add_one R) hxB
      rw [show f_in x = g x from indicator_of_mem hxB g,
        indicator_of_mem hxB1, Real.norm_eq_abs]
      dsimp only [g]
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc]
      have hpow : |u.toLp x| ^ (m - 2) * |u.toLp x| ≤ M ^ (m - 1) := by
        by_cases h0 : u.toLp x = 0
        · rw [h0, abs_zero, mul_zero]; positivity
        · rw [show m - 1 = (m - 2) + 1 by ring, Real.rpow_add hM_pos, Real.rpow_one]
          exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hx hm2_pos.le) hx (abs_nonneg _)
            (by positivity)
      rw [mul_comm (M ^ (m - 1))]
      exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (norm_nonneg x) _)
    · rw [show f_in x = 0 from indicator_of_notMem hxB g, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) x
  have hsub_in : ∀ v : RealFracSobolev E s, 0 ≤ᵐ[volume] (v.toLp : E → ℝ) →
      u.fracDirichletForm v + (η / 2) * ⟪u.toLp, v.toLp⟫_ℝ ≤ ∫ x : E, f_in x * v.toLp x := by
    intro v hv_nn
    have hgv_int : Integrable (fun x : E ↦ g x * v.toLp x) volume := by
      have hu_m := integrable_norm_neg_rpow_mul_abs_rpow_of_gt hs₀ hN hb0 hm0 hm_low hm_high u
      have hv_m := integrable_norm_neg_rpow_mul_abs_rpow_of_gt hs₀ hN hb0 hm0 hm_low hm_high v
      refine ((hu_m.add hv_m).const_mul ((2 : ℝ) ^ (m - 1))).mono'
        (hg_meas.mul (Lp.aestronglyMeasurable v.toLp)) (.of_forall fun x ↦ ?_)
      have hbd := abs_add_mul_rpow_sub_one_mul_le (a := u.toLp x) (b := v.toLp x) (t := 0) hm1
        (by simp)
      simp only [zero_mul, add_zero] at hbd
      have hnorm : ‖g x * v.toLp x‖ = ‖x‖ ^ (-b) * (|u.toLp x| ^ (m - 1) * |v.toLp x|) := by
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hfac : |u.toLp x| ^ (m - 2) * |u.toLp x| = |u.toLp x| ^ (m - 1) := by
          by_cases h0 : u.toLp x = 0
          · rw [h0, abs_zero, mul_zero, Real.zero_rpow hm1_pos.ne']
          · rw [show m - 1 = (m - 2) + 1 by ring, Real.rpow_add (abs_pos.mpr h0), Real.rpow_one]
        calc ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 2) * |u.toLp x| * |v.toLp x|
            = ‖x‖ ^ (-b) * ((|u.toLp x| ^ (m - 2) * |u.toLp x|) * |v.toLp x|) := by ring
          _ = ‖x‖ ^ (-b) * (|u.toLp x| ^ (m - 1) * |v.toLp x|) := by rw [hfac]
      rw [hnorm]
      change ‖x‖ ^ (-b) * (|u.toLp x| ^ (m - 1) * |v.toLp x|) ≤
          (2 : ℝ) ^ (m - 1) * (‖x‖ ^ (-b) * |u.toLp x| ^ m + ‖x‖ ^ (-b) * |v.toLp x| ^ m)
      calc ‖x‖ ^ (-b) * (|u.toLp x| ^ (m - 1) * |v.toLp x|)
          ≤ ‖x‖ ^ (-b) * ((2 : ℝ) ^ (m - 1) * (|u.toLp x| ^ m + |v.toLp x| ^ m)) :=
            mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg (norm_nonneg x) _)
        _ = (2 : ℝ) ^ (m - 1) * (‖x‖ ^ (-b) * |u.toLp x| ^ m + ‖x‖ ^ (-b) * |v.toLp x| ^ m) := by
            ring
    have hfinv_int : Integrable (fun x : E ↦ f_in x * v.toLp x) volume := by
      refine hgv_int.mono
        ((hg_meas.indicator isClosed_closedBall.measurableSet).mul (Lp.aestronglyMeasurable v.toLp))
        (.of_forall fun x ↦ ?_)
      by_cases hxB : x ∈ closedBall (0 : E) R
      · simp [f_in, hxB]
      · simp only [f_in, indicator_of_notMem hxB, zero_mul, norm_zero]
        exact norm_nonneg _
    have huv_int : Integrable (fun x : E ↦ (η / 2) * (u.toLp x * v.toLp x)) volume :=
      ((L2.integrable_inner u.toLp v.toLp).congr
        (.of_forall fun x ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm])).const_mul (η / 2)
    have hle_pt : ∀ᵐ x : E ∂volume,
        g x * v.toLp x ≤ f_in x * v.toLp x + (η / 2) * (u.toLp x * v.toLp x) := by
      filter_upwards [hu_nn, hu_bdd, hv_nn] with x hxu hxb hxv
      by_cases hxB : x ∈ closedBall (0 : E) R
      · simp only [f_in, indicator_of_mem hxB]
        linarith [mul_nonneg (half_pos hη).le (mul_nonneg hxu hxv)]
      · simp only [f_in, indicator_of_notMem hxB, zero_mul, zero_add]
        have hxR : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hxB
        have hxb_le : ‖x‖ ^ (-b) ≤ R ^ (-b) :=
          Real.rpow_le_rpow_of_nonpos hR_pos hxR.le (by linarith)
        have hcoeff : ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 2) ≤ η / 2 :=
          (mul_le_mul hxb_le (Real.rpow_le_rpow (abs_nonneg _) hxb hm2_pos.le)
            (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hR_pos.le _)).trans hR_small
        dsimp only [g]
        calc ‖x‖ ^ (-b) * |u.toLp x| ^ (m - 2) * u.toLp x * v.toLp x
            = (‖x‖ ^ (-b) * |u.toLp x| ^ (m - 2)) * (u.toLp x * v.toLp x) := by ring
          _ ≤ (η / 2) * (u.toLp x * v.toLp x) :=
              mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hxu hxv)
    have hint_le : (∫ x : E, g x * v.toLp x) ≤
        (∫ x : E, f_in x * v.toLp x) + (η / 2) * ⟪u.toLp, v.toLp⟫_ℝ := by
      calc (∫ x : E, g x * v.toLp x)
          ≤ ∫ x : E, (f_in x * v.toLp x + (η / 2) * (u.toLp x * v.toLp x)) :=
            integral_mono_ae hgv_int (hfinv_int.add huv_int) hle_pt
        _ = (∫ x : E, f_in x * v.toLp x) + (η / 2) * ∫ x : E, u.toLp x * v.toLp x := by
            rw [integral_add hfinv_int huv_int, integral_const_mul]
        _ = (∫ x : E, f_in x * v.toLp x) + (η / 2) * ⟪u.toLp, v.toLp⟫_ℝ := by
            congr 2; rw [L2.inner_def]
            exact integral_congr_ae (.of_forall fun x ↦ by
              simp [RCLike.inner_apply, conj_trivial, mul_comm])
    linarith [hsol v]
  obtain ⟨C_tail, hC_tail_pos, hu_tail⟩ :=
    exists_ae_le_rpow_of_subsolution_closedBall hs₀ hs₁ (half_pos hη) hR_pos u
      hf_in_nn hf_in_int hf_in_supp hsub_in
  -- Step 3: `g ∈ L¹ ∩ L^{p₀}` (`p₀ > N / (2 * s)`) and exact resolvent representation.
  obtain ⟨hg_mem1, p₀, hp₀_gt, hg_mem_p₀⟩ :=
    memLp_one_and_subcrit_of_bdd_decay hs₀ hN hb0 hbs hm2 hR_pos hM_pos hC_tail_pos
      hu_nn hu_bdd hu_tail
  have hg_int : Integrable g volume := memLp_one_iff_integrable.mp hg_mem1
  have hu_ae : (u.toLp : E → ℝ) =ᵐ[volume] u_pt :=
    eq_ae_fracResolventConv_of_weak_sol_integrable hs₀ hs₁ hη hg_int hsol
  -- Step 4: Continuity and `C₀(E)` decay of `u_pt`.
  have hu_cont : Continuous u_pt :=
    continuous_fracResolventConv hs₀ hs₁ hN hη hp₀_gt hg_mem_p₀
  have hu_cob : Tendsto u_pt (Bornology.cobounded E) (𝓝 0) :=
    tendsto_conv_fracResolventKernel_cobounded_zero hs₀ hs₁ hN hη hp₀_gt hg_mem_p₀
  -- Step 5: Strict everywhere positivity `∀ x, 0 < u_pt x` and `∀ᵐ x, 0 < u.toLp x`.
  have hsupp_pos : 0 < volume {y : E | 0 < g y} := by
    by_contra h0
    have hvol0 : volume {y : E | 0 < g y} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hg_le0 : ∀ᵐ y : E ∂volume, g y ≤ 0 := by
      have hmem : {y : E | 0 < g y}ᶜ ∈ ae volume := compl_mem_ae_iff.mpr hvol0
      filter_upwards [hmem] with y hy
      exact not_lt.mp hy
    have hg_ae0 : g =ᵐ[volume] 0 :=
      hg_nn.mp (hg_le0.mono fun y hle hge ↦ le_antisymm hle hge)
    have htest := hsol u
    have hrhs0 : (∫ x : E, g x * u.toLp x) = 0 := by
      have : (fun x : E ↦ g x * u.toLp x) =ᵐ[volume] 0 :=
        hg_ae0.mono fun x hx ↦ by simp [hx]
      rw [integral_congr_ae this]
      exact integral_zero _ _
    rw [← fracSeminormSq_def, real_inner_self_eq_norm_sq] at htest
    have hnorm0 : ‖u.toLp‖ = 0 := by
      have hsemi_nn := fracSeminormSq_nonneg u
      have hsq0 : ‖u.toLp‖ ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq0
    exact hu_ne (toLp_injective (norm_eq_zero.mp hnorm0))
  have hu_pos : ∀ x : E, 0 < u_pt x := by
    intro x
    have hk_m' :=
      (memLp_conjExponent_fracResolventKernel (E := E) hs₀ hs₁ hN hη hp₀_gt).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)
    have hconj : (ENNReal.ofReal p₀.conjExponent).HolderConjugate (ENNReal.ofReal p₀) := by
      have hp₀_gt1 : 1 < p₀ := ((one_lt_div (by positivity)).mpr hN).trans hp₀_gt
      have hcr : p₀.conjExponent.HolderConjugate p₀ :=
        (Real.HolderConjugate.conjExponent hp₀_gt1).symm
      exact ENNReal.HolderConjugate.of_toReal (by
        rwa [ENNReal.toReal_ofReal hcr.pos.le,
          ENNReal.toReal_ofReal (zero_lt_one.trans hp₀_gt1).le])
    have hint_x : Integrable (fun y : E ↦ fracResolventKernel s η (x - y) * g y) volume :=
      memLp_one_iff_integrable.mp
        ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hk_m' hg_mem_p₀)
    have hnn_x : 0 ≤ᵐ[volume] fun y : E ↦ fracResolventKernel s η (x - y) * g y :=
      hg_nn.mono fun y hy ↦ mul_nonneg (fracResolventKernel_nonneg s η (x - y)) hy
    dsimp only [u_pt]
    rw [fracResolventConv_apply]
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn_x) (Ne.symm ?_)
    intro hint0
    have hae0 : ∀ᵐ y : E ∂volume, fracResolventKernel s η (x - y) * g y = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn_x hint_x).mp hint0
    have hne_x : ∀ᵐ y : E ∂volume, y ≠ x := compl_mem_ae_iff.mpr (measure_singleton x)
    have hzero_on_pos : volume {y : E | 0 < g y} = 0 := by
      refine measure_mono_null (t := {y : E | ¬(fracResolventKernel s η (x - y) * g y = 0 ∧ y ≠ x)})
        ?_ ?_
      · intro y hy ⟨hmul0, hyx⟩
        have hK_pos : 0 < fracResolventKernel s η (x - y) :=
          fracResolventKernel_pos hs₀ hs₁ hη (sub_ne_zero.mpr hyx.symm)
        have hgy_pos : 0 < g y := hy
        exact (mul_pos hK_pos hgy_pos).ne' hmul0
      · rw [ae_iff] at hae0 hne_x
        have hcompl : {y : E | ¬(fracResolventKernel s η (x - y) * g y = 0 ∧ y ≠ x)} ⊆
            {y : E | ¬(fracResolventKernel s η (x - y) * g y = 0)} ∪ {y : E | ¬(y ≠ x)} := by
          intro y hy
          simp only [mem_union, mem_ofPred_eq, not_and] at hy ⊢
          by_cases h1 : fracResolventKernel s η (x - y) * g y = 0
          · exact Or.inr (hy h1)
          · exact Or.inl h1
        exact measure_mono_null hcompl (measure_union_null hae0 hne_x)
    exact hsupp_pos.ne' hzero_on_pos
  have hu_pos_ae : ∀ᵐ x : E ∂volume, 0 < u.toLp x :=
    hu_ae.mono fun x hx ↦ hx ▸ hu_pos x
  -- Step 6: Everywhere pointwise `O(‖x‖^{-N - 2s})` tail decay for `1 ≤ ‖x‖`.
  have hu_tail_pt : ∀ x : E, 2 * R < ‖x‖ → u_pt x ≤ C_tail * ‖x‖ ^ (-N - 2 * s) := by
    intro x hx
    by_contra hgt
    push Not at hgt
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hcont_rhs : ContinuousAt (fun y : E ↦ C_tail * ‖y‖ ^ (-N - 2 * s)) x :=
      continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hx_ne)))
    have hopen_diff : IsOpen {y : E | 2 * R < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hev : ∀ᶠ y in 𝓝 x, 2 * R < ‖y‖ ∧ C_tail * ‖y‖ ^ (-N - 2 * s) < u_pt y :=
      Filter.Eventually.and (hopen_diff.mem_nhds hx)
        ((hu_cont.continuousAt.sub hcont_rhs).eventually (Ioi_mem_nhds (sub_pos.mpr hgt)) |>.mono
          fun _ hy ↦ sub_pos.mp hy)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    have hball_pos : 0 < volume (ball x δ) := Metric.measure_ball_pos volume x hδ_pos
    have hnull : volume (ball x δ) = 0 := by
      have hbad : ∀ᵐ y : E ∂volume, y ∉ ball x δ := by
        filter_upwards [hu_ae, hu_tail] with y hyae hytail hyB
        obtain ⟨hnorm_y, hgt_y⟩ := hδ hyB
        have hle_y : u_pt y ≤ C_tail * ‖y‖ ^ (-N - 2 * s) := hyae ▸ hytail hnorm_y.le
        linarith
      exact compl_mem_ae_iff.mp hbad
    exact hball_pos.ne' hnull
  have hu_pt_le_M : ∀ x : E, u_pt x ≤ M := by
    intro x
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.eventually_nhds_iff.mp (hu_cont.continuousAt.eventually (Ioi_mem_nhds hgt))
    have hball_pos : 0 < volume (ball x δ) := Metric.measure_ball_pos volume x hδ_pos
    have hnull : volume (ball x δ) = 0 := by
      have hbad : ∀ᵐ y : E ∂volume, y ∉ ball x δ := by
        filter_upwards [hu_ae, hu_bdd] with y hyae hyb hyB
        have hle_y : u_pt y ≤ M := by
          rw [← hyae]; exact (le_abs_self _).trans hyb
        linarith [hδ hyB]
      exact compl_mem_ae_iff.mp hbad
    exact hball_pos.ne' hnull
  set C_decay : ℝ := max C_tail (M * (2 * R) ^ (N + 2 * s))
  have hC_decay_pos : 0 < C_decay := lt_of_lt_of_le hC_tail_pos (le_max_left _ _)
  have hdecay : ∀ x : E, 1 ≤ ‖x‖ → u_pt x ≤ C_decay * ‖x‖ ^ (-N - 2 * s) := by
    intro x hx1
    rcases lt_or_ge (2 * R) ‖x‖ with hfar | hnear
    · exact (hu_tail_pt x hfar).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg x) _))
    · have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
      have hpow : (2 * R) ^ (-N - 2 * s) ≤ ‖x‖ ^ (-N - 2 * s) :=
        Real.rpow_le_rpow_of_nonpos hx_pos hnear (by linarith)
      calc u_pt x ≤ M := hu_pt_le_M x
        _ = M * (2 * R) ^ (N + 2 * s) * (2 * R) ^ (-N - 2 * s) := by
            rw [mul_assoc, ← Real.rpow_add (by positivity),
              show (N + 2 * s) + (-N - 2 * s) = 0 by ring, Real.rpow_zero, mul_one]
        _ ≤ C_decay * (2 * R) ^ (-N - 2 * s) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
        _ ≤ C_decay * ‖x‖ ^ (-N - 2 * s) :=
            mul_le_mul_of_nonneg_left hpow hC_decay_pos.le
  exact ⟨hu_top, hu_ae, hu_cont, hu_cob, hu_pos, hu_pos_ae, C_decay, hC_decay_pos, hdecay⟩

/-- **Combined existence of a positive, continuous, radial nonincreasing, decaying ground state**:
for `0 < s < 1`, `2 * s < dim E`, `0 < b < 2 * s`, and
`2 < m < (2 * dim E - 2 * b) / (dim E - 2 * s)`, there exists a ground state
`Q₀ : RealFracSobolev E s` with a continuous representative `Q_pt : E → ℝ` satisfying:
1. `Q₀ ≠ 0`, `Q₀.toLp =ᵐ[volume] Q₀.symmRearrFun`, `Q₀.toLp =ᵐ[volume] Q_pt`, and `MemLp Q₀.toLp ⊤`;
2. `Continuous Q_pt`, `Tendsto Q_pt (Bornology.cobounded E) (𝓝 0)`, `∀ x, 0 < Q_pt x`, and
   `∀ᵐ x, 0 < Q₀.toLp x`;
3. `∃ C > 0, ∀ x, 1 ≤ ‖x‖ → Q_pt x ≤ C * ‖x‖ ^ (-dim E - 2 * s)`;
4. weak PDE
   `Q₀.fracDirichletForm v + ⟪Q₀.toLp, v.toLp⟫_ℝ = ∫ x, ‖x‖ ^ (-b) * |Q₀ x| ^ (m - 2) * Q₀ x * v x`;
5. exact Pohozaev–Nehari identities and optimal constant formula for `inhomogGNConst E s b m`. -/
theorem exists_pos_radial_inhomogGN_groundState {s b m : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hbs : b < 2 * s) (hm2 : 2 < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) /
      ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    let θ := inhomogGNExp E s b m
    ∃ (Q₀ : RealFracSobolev E s) (Q_pt : E → ℝ),
      Q₀ ≠ 0 ∧
      MemLp Q₀.toLp ⊤ volume ∧
      (Q₀.toLp =ᵐ[volume] symmRearrFun Q₀) ∧
      ((Q₀.toLp : E → ℝ) =ᵐ[volume] Q_pt) ∧
      Continuous Q_pt ∧
      Tendsto Q_pt (Bornology.cobounded E) (𝓝 0) ∧
      (∀ x : E, 0 < Q_pt x) ∧
      (∀ᵐ x : E ∂volume, 0 < Q₀.toLp x) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x : E, 1 ≤ ‖x‖ →
        Q_pt x ≤ C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s)) ∧
      (∀ v : RealFracSobolev E s,
        Q₀.fracDirichletForm v + ⟪Q₀.toLp, v.toLp⟫_ℝ =
          ∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ (m - 2) * Q₀.toLp x * v.toLp x) ∧
      Q₀.fracSeminormSq = (θ / (1 - θ)) * ‖Q₀.toLp‖ ^ 2 ∧
      (∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ m) = (1 - θ)⁻¹ * ‖Q₀.toLp‖ ^ 2 ∧
      inhomogGNConst E s b m =
        (1 - θ)⁻¹ * ((1 - θ) / θ) ^ (m * θ / 2) * ‖Q₀.toLp‖ ^ (2 - m) := by
  intro θ
  obtain ⟨Q₀, hQ₀_ne, hQ₀_nn, hQ₀_symm, hPDE, hsemi, hint, hC⟩ :=
    exists_inhomogGN_groundState (E := E) hs₀ hs₁ hN hb0 hbs hm2 hm_high
  have hPDE1 : ∀ v : RealFracSobolev E s,
      Q₀.fracDirichletForm v + 1 * ⟪Q₀.toLp, v.toLp⟫_ℝ =
        ∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ (m - 2) * Q₀.toLp x * v.toLp x := fun v ↦ by
    simpa only [one_mul] using hPDE v
  obtain ⟨hQ₀_top, hQ₀_ae, hcont, hcob, hpos, hpos_ae, hdecay⟩ :=
    exists_continuous_pos_decay_of_singularGroundState hs₀ hs₁ hN hb0 hbs hm2 hm_high
      zero_lt_one hQ₀_ne hQ₀_nn hPDE1
  exact ⟨Q₀, _, hQ₀_ne, hQ₀_top, hQ₀_symm, hQ₀_ae, hcont, hcob, hpos, hpos_ae, hdecay, hPDE, hsemi,
    hint, hC⟩

end RegularityAndDecay

/-! ### 3. Mass-Critical Specialization (`m = 2 + 2β²`) and Non-Vacuity Witness -/

section MassCritical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Mass-critical inhomogeneous fractional Gagliardo–Nirenberg inequality and ground state**:
for `0 < s < 1`, `2 * s < dim E`, `0 < b < 2 * s`, `βsq = (2 * s - b) / dim E`, and
`m = 2 + 2 * βsq`, there exists a positive continuous radial nonincreasing decaying ground state
`Q₀ : RealFracSobolev E s` (with continuous representative `Q_pt : E → ℝ`) such that with
`a_star := ‖Q₀.toLp‖ ^ (2 * βsq) > 0`:
1. `(a_star / (1 + βsq)) * ∫ ‖x‖ ^ (-b) * |u x| ^ (2 + 2 * βsq) ≤`
   `u.fracSeminormSq * ‖u.toLp‖ ^ (2 * βsq)` for every `u : RealFracSobolev E s`,
   with optimality (`inhomogGNConst E s b m = (1 + βsq) / a_star`);
2. `Q₀` solves
   `Q₀.fracDirichletForm v + ⟪Q₀.toLp, v.toLp⟫_ℝ = ∫ ‖x‖ ^ (-b) * |Q₀ x| ^ (2 * βsq) * Q₀ x * v x`
   for all `v : RealFracSobolev E s`;
3. Pohozaev–Nehari identity:
   `Q₀.fracSeminormSq = βsq⁻¹ * ‖Q₀.toLp‖ ^ 2` and
   `Q₀.fracSeminormSq = (1 + βsq)⁻¹ * ∫ ‖x‖ ^ (-b) * |Q₀ x| ^ (2 + 2 * βsq)`;
4. `MemLp Q₀.toLp ⊤ volume`, `Q₀.toLp =ᵐ Q₀.symmRearrFun`, `Q₀.toLp =ᵐ Q_pt`, `Continuous Q_pt`,
   `Tendsto Q_pt (Bornology.cobounded E) (𝓝 0)`, `∀ x, 0 < Q_pt x`, `∀ᵐ x, 0 < Q₀.toLp x`, and
   `∃ C > 0, ∀ x, 1 ≤ ‖x‖ → Q_pt x ≤ C * ‖x‖ ^ (-dim E - 2 * s)`. -/
theorem massCritical_inhomogGN {s b : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hbs : b < 2 * s) :
    let βsq : ℝ := (2 * s - b) / (Module.finrank ℝ E : ℝ)
    let m : ℝ := 2 + 2 * βsq
    ∃ (Q₀ : RealFracSobolev E s) (Q_pt : E → ℝ),
      let a_star : ℝ := ‖Q₀.toLp‖ ^ (2 * βsq)
      0 < a_star ∧
      inhomogGNConst E s b m = (1 + βsq) / a_star ∧
      (∀ u : RealFracSobolev E s,
        (a_star / (1 + βsq)) * (∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m) ≤
          u.fracSeminormSq * ‖u.toLp‖ ^ (2 * βsq)) ∧
      (∀ v : RealFracSobolev E s,
        Q₀.fracDirichletForm v + ⟪Q₀.toLp, v.toLp⟫_ℝ =
          ∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ (2 * βsq) * Q₀.toLp x * v.toLp x) ∧
      Q₀.fracSeminormSq = βsq⁻¹ * ‖Q₀.toLp‖ ^ 2 ∧
      Q₀.fracSeminormSq = (1 + βsq)⁻¹ * (∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ m) ∧
      MemLp Q₀.toLp ⊤ volume ∧
      (Q₀.toLp =ᵐ[volume] symmRearrFun Q₀) ∧
      ((Q₀.toLp : E → ℝ) =ᵐ[volume] Q_pt) ∧
      Continuous Q_pt ∧
      Tendsto Q_pt (Bornology.cobounded E) (𝓝 0) ∧
      (∀ x : E, 0 < Q_pt x) ∧
      (∀ᵐ x : E ∂volume, 0 < Q₀.toLp x) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x : E, 1 ≤ ‖x‖ →
        Q_pt x ≤ C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s)) := by
  intro βsq m
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hsub_pos : 0 < N - 2 * s := sub_pos.mpr hN
  have hβ_pos : 0 < βsq := div_pos (sub_pos.mpr hbs) hN_pos
  have h1β_pos : 0 < 1 + βsq := by linarith
  have hm2 : 2 < m := by dsimp [m]; linarith
  have hm0 : 0 < m := by linarith
  have hm_low : 2 - 2 * b / N < m := by
    have : 0 < 2 * b / N := by positivity
    linarith
  have hm_high : m < (2 * N - 2 * b) / (N - 2 * s) := by
    rw [lt_div_iff₀ hsub_pos]
    have hNβ : N * βsq = 2 * s - b := mul_div_cancel₀ _ hN_pos.ne'
    dsimp [m]
    have hdiff : (2 * N - 2 * b) - (2 + 2 * βsq) * (N - 2 * s) = 4 * s * βsq := by
      nlinarith [hNβ]
    have hpos : 0 < 4 * s * βsq := by positivity
    linarith
  obtain ⟨hθ_eq, hmθ_eq, hm1θ_eq, h1mθ_eq⟩ := inhomogGNExp_massCritical (E := E) hs₀ hN hbs
  obtain ⟨Q₀, Q_pt, hQ₀_ne, hQ₀_top, hQ₀_symm, hQ₀_ae, hcont, hcob, hpos, hpos_ae, hdecay, hPDE,
    hsemi, hint, hC⟩ :=
    exists_pos_radial_inhomogGN_groundState (E := E) hs₀ hs₁ hN hb0 hbs hm2 hm_high
  have hQ₀_norm_pos : 0 < ‖Q₀.toLp‖ := (fracSeminormSq_pos_of_ne_zero hs₀ hN hQ₀_ne).2
  set a_star : ℝ := ‖Q₀.toLp‖ ^ (2 * βsq)
  have ha_pos : 0 < a_star := Real.rpow_pos_of_pos hQ₀_norm_pos _
  have hC_mass : inhomogGNConst E s b m = (1 + βsq) / a_star := by
    rw [hC, hmθ_eq, hθ_eq]
    have h1mθ_val : 1 - (1 + βsq)⁻¹ = βsq / (1 + βsq) := by
      field_simp [h1β_pos.ne']; ring
    have hdiv : (βsq / (1 + βsq)) / (1 + βsq)⁻¹ = βsq := by
      field_simp [h1β_pos.ne']
    have hinv_ratio : (βsq / (1 + βsq))⁻¹ * βsq ^ ((2 : ℝ) / 2) = 1 + βsq := by
      rw [div_self two_ne_zero, Real.rpow_one]
      field_simp [hβ_pos.ne', h1β_pos.ne']
    have h2m : 2 - m = -(2 * βsq) := by dsimp [m]; ring
    change (1 - (1 + βsq)⁻¹)⁻¹ * ((1 - (1 + βsq)⁻¹) / (1 + βsq)⁻¹) ^ ((2 : ℝ) / 2) *
        ‖Q₀.toLp‖ ^ (2 - m) = _
    rw [h1mθ_val, hdiv, hinv_ratio, h2m, Real.rpow_neg hQ₀_norm_pos.le, div_eq_mul_inv]
  have hGN_mass : ∀ u : RealFracSobolev E s,
      (a_star / (1 + βsq)) * (∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m) ≤
        u.fracSeminormSq * ‖u.toLp‖ ^ (2 * βsq) := by
    intro u
    have h := integral_norm_neg_rpow_mul_abs_rpow_le_inhomogGNConst hs₀ hN hb0 hm0 hm_low hm_high u
    rw [hC_mass, hmθ_eq, hm1θ_eq, div_self two_ne_zero, Real.rpow_one] at h
    have hmul := mul_le_mul_of_nonneg_left h (div_nonneg ha_pos.le h1β_pos.le)
    refine hmul.trans_eq ?_
    have hcancel : (a_star / (1 + βsq)) * ((1 + βsq) / a_star) = 1 := by
      field_simp [ha_pos.ne', h1β_pos.ne']
    calc (a_star / (1 + βsq)) * ((1 + βsq) / a_star * u.fracSeminormSq * ‖u.toLp‖ ^ (2 * βsq))
        = ((a_star / (1 + βsq)) * ((1 + βsq) / a_star)) *
            (u.fracSeminormSq * ‖u.toLp‖ ^ (2 * βsq)) := by ring
      _ = u.fracSeminormSq * ‖u.toLp‖ ^ (2 * βsq) := by rw [hcancel, one_mul]
  have hPDE_mass : ∀ v : RealFracSobolev E s,
      Q₀.fracDirichletForm v + ⟪Q₀.toLp, v.toLp⟫_ℝ =
        ∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ (2 * βsq) * Q₀.toLp x * v.toLp x := fun v ↦ by
    simpa only [show m - 2 = 2 * βsq by dsimp [m]; ring] using hPDE v
  have hsemi_mass : Q₀.fracSeminormSq = βsq⁻¹ * ‖Q₀.toLp‖ ^ 2 := by
    rw [hsemi, hθ_eq]
    have h1mθ_val : 1 - (1 + βsq)⁻¹ = βsq / (1 + βsq) := by
      field_simp [h1β_pos.ne']; ring
    change (1 + βsq)⁻¹ / (1 - (1 + βsq)⁻¹) * ‖Q₀.toLp‖ ^ 2 = _
    rw [h1mθ_val]
    congr 1; field_simp [hβ_pos.ne', h1β_pos.ne']
  have hint_mass : Q₀.fracSeminormSq = (1 + βsq)⁻¹ * (∫ x : E, ‖x‖ ^ (-b) * |Q₀.toLp x| ^ m) := by
    rw [hint, hsemi_mass, h1mθ_eq]
    change βsq⁻¹ * ‖Q₀.toLp‖ ^ 2 = (1 + βsq)⁻¹ * ((βsq / (1 + βsq))⁻¹ * ‖Q₀.toLp‖ ^ 2)
    field_simp [hβ_pos.ne', h1β_pos.ne']
  exact ⟨Q₀, Q_pt, ha_pos, hC_mass, hGN_mass, hPDE_mass, hsemi_mass, hint_mass, hQ₀_top, hQ₀_symm,
    hQ₀_ae, hcont, hcob, hpos, hpos_ae, hdecay⟩

/-- Concrete non-vacuity witness for `massCritical_inhomogGN` on `E = EuclideanSpace ℝ (Fin 3)`
with `s = 3 / 4 ∈ (1 / 2, 1)`, `b = 1 / 2 ∈ (0, 2 * s)`, `β² = 1 / 3`, and `m = 8 / 3`. -/
theorem exists_massCritical_inhomogGN_fin3 :
    ∃ (Q₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (3 / 4))
      (Q_pt : EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < ‖Q₀.toLp‖ ^ (2 / 3 : ℝ) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), 0 < Q_pt x) ∧
      Continuous Q_pt ∧
      ((Q₀.toLp : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] Q_pt) ∧
      ∀ u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (3 / 4),
        (‖Q₀.toLp‖ ^ (2 / 3 : ℝ) / (4 / 3 : ℝ)) *
            (∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ (-(1 / 2 : ℝ)) * |u.toLp x| ^ (8 / 3 : ℝ)) ≤
          u.fracSeminormSq * ‖u.toLp‖ ^ (2 / 3 : ℝ) := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  have hs₀ : (0 : ℝ) < 3 / 4 := by norm_num
  have hs₁ : (3 / 4 : ℝ) < 1 := by norm_num
  have hN : 2 * (3 / 4 : ℝ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [hfin]; norm_num
  have hb0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hbs : (1 / 2 : ℝ) < 2 * (3 / 4 : ℝ) := by norm_num
  obtain ⟨Q₀, Q_pt, ha_pos, _, hGN, _, _, _, _, _, hQ₀_ae, hcont, _, hpos, _, _⟩ :=
    massCritical_inhomogGN (E := EuclideanSpace ℝ (Fin 3)) hs₀ hs₁ hN hb0 hbs
  have hβ : (2 * (3 / 4 : ℝ) - 1 / 2) / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) =
      1 / 3 := by
    rw [hfin]; norm_num
  have h2β : 2 * ((2 * (3 / 4 : ℝ) - 1 / 2) /
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) = 2 / 3 := by
    rw [hβ]; norm_num
  have h1β : 1 + (2 * (3 / 4 : ℝ) - 1 / 2) /
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 4 / 3 := by
    rw [hβ]; norm_num
  have hm : 2 + 2 * ((2 * (3 / 4 : ℝ) - 1 / 2) /
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) = 8 / 3 := by
    rw [hβ]; norm_num
  refine ⟨Q₀, Q_pt, ?_, hpos, hcont, hQ₀_ae, ?_⟩
  · simpa only [h2β] using ha_pos
  · intro u
    have h1 := hGN u
    rw [h2β, h1β] at h1
    simpa only [hm, show (2 : ℝ) + 2 / 3 = 8 / 3 by norm_num] using h1

end MassCritical

end TauCeti.RealFracSobolev
