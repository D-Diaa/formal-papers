module

public import PaperLib.Analysis.Distribution.LogarithmicLaplacian.RadialHankel
public import PaperLib.Analysis.FractionalSobolev.RieszChoquard
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Heat-Subordination Calculus for the Outgoing Helmholtz Kernel

This module establishes the heat-semigroup subordination formulas and improper ball Riesz limits
for the outgoing `d`-dimensional Helmholtz radial profile (`d ≥ 3`) under standard Lean axioms:

1. **Schwinger heat-subordination identity** (`Distribution.integral_heatKernel_mul_rpow_Ioi`,
   `Distribution.rieszConst_mul_norm_rpow_eq_heatKernel_integral`): for every `β < d / 2` and
   `z ≠ 0`, `∫_{v > 0} K_v(z) v ^ (β - 1) dv` evaluates to the exact Gamma-power kernel, giving
   `(I_{2t} δ_0)(z) = Γ(t)⁻¹ ∫_{v > 0} K_v(z) v ^ (t - 1) dv` for `0 < 2t < d`.
2. **Heat convolution and improper ball Riesz potential of `helmholtzRadialProfile`**
   (`Distribution.integrable_heatKernel_smul_helmholtzRadialProfile`,
   `Distribution.integral_heatKernel_smul_helmholtzRadialProfile`,
   `Distribution.tendsto_riesz_ball_helmholtzRadialProfile`): solving the linear inhomogeneous ODE
   induced by `Distribution.integral_ball_laplacian_add_smul_helmholtzRadialProfile` on `ball 0 R`
   yields both the exact whole-space heat–Helmholtz resolvent formula and convergence of the
   improper ball Riesz potential `(I_{2t}^{rad} Φ_1)(x)` as `R → ∞` for `t ∈ (0, 1)`, `x ≠ 0`.

## Main declarations

* `Distribution.integral_heatKernel_mul_rpow_Ioi`,
  `Distribution.rieszConst_mul_norm_rpow_eq_heatKernel_integral`: Schwinger heat-kernel power
  integrals and Riesz kernel subordination.
* `Distribution.integrable_heatKernel_smul_helmholtzRadialProfile`,
  `Distribution.integral_heatKernel_smul_helmholtzRadialProfile`: global heat convolution of the
  outgoing Helmholtz kernel.
* `Distribution.tendsto_riesz_ball_helmholtzRadialProfile`: convergence and explicit limit of the
  improper ball Riesz potential of the Helmholtz profile for `t ∈ (0, 1)`, `x ≠ 0`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Convolution Real RealInnerProductSpace

namespace Distribution

/-! ### 1. Schwinger heat-subordination identity -/

section HeatSubordination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Schwinger heat-kernel power integral**: for every `β < dim E / 2` and `z ≠ 0`,
`v ↦ K_v(z) * v ^ (β - 1)` is integrable on `(0, ∞)` and integrates to
`Γ(d / 2 - β) / (π ^ (d / 2) * 2 ^ (2 β)) * ‖z‖ ^ (2 β - d)`. -/
theorem integral_heatKernel_mul_rpow_Ioi {β : ℝ} (hβ : β < (Module.finrank ℝ E : ℝ) / 2)
    {z : E} (hz : z ≠ 0) :
    IntegrableOn (fun v : ℝ ↦ TauCeti.heatKernel v z * v ^ (β - 1)) (Ioi 0) volume ∧
      ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v z * v ^ (β - 1) =
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 - β) /
          (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) * (2 : ℝ) ^ (2 * β)) *
          ‖z‖ ^ (2 * β - (Module.finrank ℝ E : ℝ)) := by
  let d : ℕ := Module.finrank ℝ E
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let a : ℝ := ‖z‖ ^ 2 / 4
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let p : ℝ := (d : ℝ) / 2 - β
  have hp_pos : 0 < p := sub_pos.mpr hβ
  let g : ℝ → ℝ := fun w ↦ a / w
  let g' : ℝ → ℝ := fun w ↦ -a / w ^ 2
  have hg_img : g '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext v; simp only [mem_image, mem_Ioi, g]
    refine ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ div_pos ha_pos hw, fun hv ↦ ⟨a / v, div_pos ha_pos hv, ?_⟩⟩
    field_simp [hv.ne']
  have hg_deriv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt g (g' w) (Ioi 0) w := fun w hw ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ a * w⁻¹) (a * -(w ^ 2)⁻¹) w :=
      (hasDerivAt_inv (mem_Ioi.mp hw).ne').const_mul a
    refine (h1.congr_of_eventuallyEq (.of_forall fun u ↦ (div_eq_mul_inv a u).symm)
      |>.congr_deriv ?_).hasDerivWithinAt
    dsimp [g']; ring
  have hg_anti : AntitoneOn g (Ioi (0 : ℝ)) := fun _ hw₁ _ _ hle ↦
    div_le_div_of_nonneg_left ha_pos.le hw₁ hle
  let F : ℝ → ℝ := fun v ↦ TauCeti.heatKernel v z * v ^ (β - 1)
  let c : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * a ^ (-p)
  have hpull : EqOn (fun w : ℝ ↦ (-g' w) • F (g w))
      (fun w : ℝ ↦ c * (Real.exp (-w) * w ^ (p - 1))) (Ioi (0 : ℝ)) := fun w hw ↦ by
    have hw_pos : 0 < w := hw
    have hgw_pos : 0 < g w := div_pos ha_pos hw_pos
    dsimp only [F, g, g', c, smul_eq_mul]
    have hw2 : -(-a / w ^ 2) = a * w ^ (-(2 : ℝ)) := by
      rw [neg_div, neg_neg, div_eq_mul_inv, Real.rpow_neg hw_pos.le]; norm_num
    rw [TauCeti.heatKernel_apply, show 4 * Real.pi * (a / w) = (4 * Real.pi) * (a / w) by ring,
      Real.mul_rpow (by positivity) hgw_pos.le,
      show -‖z‖ ^ 2 / (4 * (a / w)) = -w by dsimp [a]; field_simp [hw_pos.ne', hz_pos.ne'], hw2]
    have hrpow : (a / w) ^ (-(d : ℝ) / 2) * (a / w) ^ (β - 1) * (a * w ^ (-(2 : ℝ))) =
        a ^ (-p) * w ^ (p - 1) := by
      rw [Real.div_rpow ha_pos.le hw_pos.le, Real.div_rpow ha_pos.le hw_pos.le]
      have ha_comb : a ^ (-(d : ℝ) / 2) * a ^ (β - 1) * a = a ^ (-p) := by
        rw [← Real.rpow_add ha_pos, ← Real.rpow_add_one ha_pos.ne']; congr 1; dsimp [p]; ring
      have hw_comb : (w ^ (-(d : ℝ) / 2))⁻¹ * (w ^ (β - 1))⁻¹ * w ^ (-(2 : ℝ)) = w ^ (p - 1) := by
        rw [← Real.rpow_neg hw_pos.le, ← Real.rpow_neg hw_pos.le,
          ← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]; congr 1; dsimp [p]; ring
      calc a ^ (-(d : ℝ) / 2) / w ^ (-(d : ℝ) / 2) * (a ^ (β - 1) / w ^ (β - 1)) *
              (a * w ^ (-(2 : ℝ)))
          = (a ^ (-(d : ℝ) / 2) * a ^ (β - 1) * a) *
              ((w ^ (-(d : ℝ) / 2))⁻¹ * (w ^ (β - 1))⁻¹ * w ^ (-(2 : ℝ))) := by
            simp only [div_eq_mul_inv]; ring
        _ = a ^ (-p) * w ^ (p - 1) := by rw [ha_comb, hw_comb]
    calc a * w ^ (-(2 : ℝ)) * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (a / w) ^ (-(d : ℝ) / 2) *
            Real.exp (-w) * (a / w) ^ (β - 1))
        = (4 * Real.pi) ^ (-(d : ℝ) / 2) *
            ((a / w) ^ (-(d : ℝ) / 2) * (a / w) ^ (β - 1) * (a * w ^ (-(2 : ℝ)))) *
            Real.exp (-w) := by ring
      _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * (a ^ (-p) * w ^ (p - 1)) * Real.exp (-w) := by rw [hrpow]
      _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * a ^ (-p) * (Real.exp (-w) * w ^ (p - 1)) := by ring
  have hgam_int : IntegrableOn (fun w : ℝ ↦ c * (Real.exp (-w) * w ^ (p - 1))) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent hp_pos).const_mul c
  have hF_int : IntegrableOn F (Ioi 0) volume := by
    rw [← hg_img]
    exact (integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
      measurableSet_Ioi hg_deriv hg_anti F).mpr (hgam_int.congr_fun hpull.symm measurableSet_Ioi)
  refine ⟨hF_int, ?_⟩
  have hint_eq : ∫ v in Ioi (0 : ℝ), F v = c * Real.Gamma p := by
    calc ∫ v in Ioi (0 : ℝ), F v
        = ∫ v in g '' Ioi (0 : ℝ), F v := by rw [hg_img]
      _ = ∫ w in Ioi (0 : ℝ), (-g' w) • F (g w) :=
          integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi hg_deriv hg_anti F
      _ = ∫ w in Ioi (0 : ℝ), c * (Real.exp (-w) * w ^ (p - 1)) :=
          setIntegral_congr_fun measurableSet_Ioi hpull
      _ = c * ∫ w in Ioi (0 : ℝ), Real.exp (-w) * w ^ (p - 1) := integral_const_mul c _
      _ = c * Real.Gamma p := by rw [← Real.Gamma_eq_integral hp_pos]
  rw [hint_eq]; dsimp only [c, a, p, d]
  have h4pi : (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      (2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ)) * (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ := by
    rw [show (4 * Real.pi : ℝ) = (2 : ℝ) ^ (2 : ℝ) * Real.pi by norm_num,
      Real.mul_rpow (by positivity) Real.pi_pos.le, ← Real.rpow_mul zero_le_two,
      show (2 : ℝ) * (-(Module.finrank ℝ E : ℝ) / 2) = -(Module.finrank ℝ E : ℝ) by ring,
      neg_div, Real.rpow_neg Real.pi_pos.le]
  have ha_pow : (‖z‖ ^ 2 / 4) ^ (-((Module.finrank ℝ E : ℝ) / 2 - β)) =
      ‖z‖ ^ (2 * β - (Module.finrank ℝ E : ℝ)) *
        (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2 * β) := by
    rw [show ‖z‖ ^ 2 / 4 = (‖z‖ / 2) ^ (2 : ℝ) by norm_num; ring, ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * -((Module.finrank ℝ E : ℝ) / 2 - β) =
        2 * β - (Module.finrank ℝ E : ℝ) by ring,
      Real.div_rpow hz_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      show -(2 * β - (Module.finrank ℝ E : ℝ)) = (Module.finrank ℝ E : ℝ) - 2 * β by ring]
  have h2_comb : (2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ)) *
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2 * β) = ((2 : ℝ) ^ (2 * β))⁻¹ := by
    rw [← Real.rpow_add zero_lt_two,
      show -(Module.finrank ℝ E : ℝ) + ((Module.finrank ℝ E : ℝ) - 2 * β) = -(2 * β) by ring,
      Real.rpow_neg zero_le_two]
  rw [h4pi, ha_pow]
  calc (2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ)) * (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
          (‖z‖ ^ (2 * β - (Module.finrank ℝ E : ℝ)) *
            (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2 * β)) *
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 - β)
      = Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 - β) *
          (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
          ((2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ)) *
            (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2 * β)) *
          ‖z‖ ^ (2 * β - (Module.finrank ℝ E : ℝ)) := by ring
    _ = Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 - β) /
          (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) * (2 : ℝ) ^ (2 * β)) *
          ‖z‖ ^ (2 * β - (Module.finrank ℝ E : ℝ)) := by
        rw [h2_comb]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Riesz potential heat subordination**: for `0 < t`, `2 * t < dim E`, and `z ≠ 0`,
`c_{d, 2t} ‖z‖ ^ (2t - d) = Γ(t)⁻¹ ∫_{v > 0} K_v(z) v ^ (t - 1) dv`. -/
theorem rieszConst_mul_norm_rpow_eq_heatKernel_integral {t : ℝ} (ht0 : 0 < t)
    (htd : 2 * t < (Module.finrank ℝ E : ℝ)) {z : E} (hz : z ≠ 0) :
    TauCeti.rieszPotentialConst (Module.finrank ℝ E) (2 * t) * ‖z‖ ^ (2 *
      t - (Module.finrank ℝ E : ℝ)) =
      (Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v z * v ^ (t - 1) := by
  rw [(integral_heatKernel_mul_rpow_Ioi (by linarith) hz).2, TauCeti.rieszPotentialConst_def,
    show ((Module.finrank ℝ E : ℝ) - 2 * t) / 2 = (Module.finrank ℝ E : ℝ) / 2 - t by ring,
    show (2 * t) / 2 = t by ring]
  have hgt : Real.Gamma t ≠ 0 := (Real.Gamma_pos_of_pos ht0).ne'
  have hpi : Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2 : (2 : ℝ) ^ (2 * t) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  field_simp [hgt, hpi, h2]

end HeatSubordination

/-! ### 2. Heat convolution of the outgoing Helmholtz profile and improper ball Riesz limit -/

section HelmholtzHeatConvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_heatKernel_sub_left {u : ℝ} (hu : 0 < u) (x : E) :
    Integrable (fun y : E ↦ TauCeti.heatKernel u (x - y)) volume := by
  let e : E ≃ᵐ E := (Homeomorph.subLeft x).toMeasurableEquiv
  exact ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
    e.measurableEmbedding).mpr (TauCeti.integrable_heatKernel hu)

private lemma exists_norm_helmholtzRadialProfile_le_of_ge {d : ℕ} (hd : 3 ≤ d)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ M > 0, ∀ r : ℝ, r₀ ≤ r → ‖helmholtzRadialProfile d r‖ ≤ M := by
  obtain ⟨C₀, hC₀, hnear⟩ := exists_norm_helmholtzRadialProfile_le_near_zero hd
  obtain ⟨C₁, hC₁, hfar⟩ := exists_norm_helmholtzRadialProfile_le_atTop d
  have hd_real : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  refine ⟨C₀ * r₀ ^ (2 - (d : ℝ)) + C₁, by positivity, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr₀.trans_le hr
  by_cases hr2 : r ≤ 2
  · exact ((hnear r hr_pos hr2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr₀ hr (by linarith)) hC₀.le)).trans
      (le_add_of_nonneg_right hC₁.le)
  · push Not at hr2
    exact ((hfar r (by linarith)).1.trans (mul_le_of_le_one_right hC₁.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))).trans
      (le_add_of_nonneg_left (by positivity))

/-- Global Lebesgue integrability of `y ↦ K_u(x - y) • ψ_d ‖y‖` on `E` (`dim E ≥ 3`, `u > 0`). -/
theorem integrable_heatKernel_smul_helmholtzRadialProfile
    (hd : 3 ≤ Module.finrank ℝ E) {u : ℝ} (hu : 0 < u) (x : E) :
    Integrable (fun y : E ↦
      TauCeti.heatKernel u (x - y) • helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖) volume := by
  let d : ℕ := Module.finrank ℝ E
  have hloc := locallyIntegrable_helmholtzRadialProfile_norm (E := E) hd
  have hmeas : AEStronglyMeasurable
      (fun y : E ↦ TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖y‖) volume :=
    ((TauCeti.contDiff_heatKernel u (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hloc.aestronglyMeasurable
  let M : ℝ := (4 * Real.pi * u) ^ (-(d : ℝ) / 2)
  have hball : IntegrableOn
      (fun y : E ↦ TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖y‖)
      (closedBall (0 : E) 1) volume := by
    refine ((hloc.integrableOn_isCompact (isCompact_closedBall (0 : E) 1)).norm.const_mul M).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y _
    rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hu _).le]
    exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le hu _) (norm_nonneg _)
  obtain ⟨C₁, _, hfar⟩ := exists_norm_helmholtzRadialProfile_le_of_ge hd one_pos
  have hout : IntegrableOn
      (fun y : E ↦ TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖y‖)
      (closedBall (0 : E) 1)ᶜ volume := by
    refine ((integrable_heatKernel_sub_left hu x).norm.integrableOn.const_mul C₁).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
    have hy1 : 1 ≤ ‖y‖ := le_of_lt (by simpa [mem_closedBall] using hy)
    rw [norm_smul, Real.norm_eq_abs, mul_comm C₁]
    exact mul_le_mul_of_nonneg_left (hfar ‖y‖ hy1) (abs_nonneg _)
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) 1)]
  exact hball.union hout

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise directional derivative bound `|Df(w)(v)| ≤ (‖w‖ / (2 s)) * K_s(w) * ‖v‖` for `K_s`. -/
private lemma abs_fderiv_heatKernel_apply_le {s : ℝ} (hs : 0 < s) (w v : E) :
    |fderiv ℝ (TauCeti.heatKernel s : E → ℝ) w v| ≤
      (‖w‖ / (2 * s)) * TauCeti.heatKernel s w * ‖v‖ := by
  let c : ℝ := (4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hns : HasFDerivAt (fun z : E ↦ -‖z‖ ^ 2 / (4 * s))
      ((-(1 / (4 * s))) • (2 • innerSL ℝ w)) w := by
    refine (((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_mul (-(1 / (4 * s))))
      |>.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    dsimp only; ring
  have hexp : HasFDerivAt (fun z : E ↦ c * Real.exp (-‖z‖ ^ 2 / (4 * s)))
      (c • (Real.exp (-‖w‖ ^ 2 / (4 * s)) • ((-(1 / (4 * s))) • (2 • innerSL ℝ w)))) w :=
    (hns.exp).const_mul c
  have hK : (TauCeti.heatKernel s : E → ℝ) = fun z : E ↦ c * Real.exp (-‖z‖ ^ 2 / (4 * s)) :=
    funext fun z ↦ TauCeti.heatKernel_apply s z
  conv_lhs => rw [hK, hexp.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have heq : c * (Real.exp (-‖w‖ ^ 2 / (4 * s)) * (-(1 / (4 * s)) * (2 * ⟪w, v⟫_ℝ))) =
      -(TauCeti.heatKernel s w / (2 * s)) * ⟪w, v⟫_ℝ := by
    rw [TauCeti.heatKernel_apply]; dsimp [c]; field_simp [hs.ne']; ring
  have hKs_nn : 0 ≤ TauCeti.heatKernel s w / (2 * s) :=
    div_nonneg (TauCeti.heatKernel_pos hs w).le (by positivity)
  rw [heq, abs_mul, abs_neg, abs_of_nonneg hKs_nn]
  calc TauCeti.heatKernel s w / (2 * s) * |⟪w, v⟫_ℝ|
      ≤ TauCeti.heatKernel s w / (2 * s) * (‖w‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w v) hKs_nn
    _ = ‖w‖ / (2 * s) * TauCeti.heatKernel s w * ‖v‖ := by ring

/-- Boundary Wronskian term on `∂B(0, R)` for `f_{s, x}(y) = K_s(y - x) = K_s(x - y)`. -/
private def heatHelmholtzBoundary (x : E) (R s : ℝ) : ℂ :=
  let d : ℕ := Module.finrank ℝ E
  let f : E → ℝ := fun y ↦ TauCeti.heatKernel s (y + (-x))
  ((((volume : Measure E).toSphere.real univ * R ^ (d - 1) : ℝ) : ℂ)) *
    (Complex.ofReal (deriv (fun r : ℝ ↦ TauCeti.sphericalMean f r (0 : E)) R) *
      helmholtzRadialProfile d R -
      Complex.ofReal (TauCeti.sphericalMean f R (0 : E)) * deriv (helmholtzRadialProfile d) R)

/-- General Gaussian bound on `heatHelmholtzBoundary x R s` whenever `0 < ‖z‖ ≤ R - ‖x‖`. -/
private lemma norm_heatHelmholtzBoundary_le_of_sub (hd : 3 ≤ Module.finrank ℝ E)
    {x z : E} {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (hz_pos : 0 < ‖z‖) (hz : ‖z‖ ≤ R - ‖x‖) :
    ‖heatHelmholtzBoundary x R s‖ ≤
      (volume : Measure E).toSphere.real univ * R ^ (Module.finrank ℝ E - 1) *
        (((R + ‖x‖) / (2 * s)) * TauCeti.heatKernel s z *
            ‖helmholtzRadialProfile (Module.finrank ℝ E) R‖ +
          TauCeti.heatKernel s z * ‖deriv (helmholtzRadialProfile (Module.finrank ℝ E)) R‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  let σ_d : ℝ := (volume : Measure E).toSphere.real univ
  have hσ_pos : 0 < σ_d := by
    have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 := by
      have h3 : (3 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hd; linarith
    dsimp [σ_d]
    rw [Measure.real, TauCeti.toSphere_volume_apply_univ,
      ENNReal.toReal_ofReal (div_nonneg (by positivity) (Real.Gamma_pos_of_pos hd_pos).le)]
    exact div_pos (by positivity) (Real.Gamma_pos_of_pos hd_pos)
  have : IsFiniteMeasure ((volume : Measure E).toSphere) :=
    ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  let f : E → ℝ := fun y ↦ TauCeti.heatKernel s (y + (-x))
  have hf_smooth : ContDiff ℝ ∞ f :=
    (TauCeti.contDiff_heatKernel s).comp (contDiff_id.add contDiff_const)
  have hK_θ : ∀ θ : sphere (0 : E) 1, f (R • (θ : E)) ≤ TauCeti.heatKernel s z := fun θ ↦ by
    have hnorm_θ : ‖R • (θ : E)‖ = R := by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hR.le]
    have hlb : ‖z‖ ≤ ‖R • (θ : E) + (-x)‖ := by
      have htri := norm_sub_norm_le (R • (θ : E)) x
      rw [hnorm_θ] at htri; rw [← sub_eq_add_neg]; linarith
    dsimp only [f]; rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hz_pos.le hlb 2) (by positivity)
  have hdf_θ : ∀ θ : sphere (0 : E) 1,
      |fderiv ℝ f (R • (θ : E)) (θ : E)| ≤ ((R + ‖x‖) / (2 * s)) * TauCeti.heatKernel s z :=
    fun θ ↦ by
      have hcomp : HasFDerivAt f
          ((fderiv ℝ (TauCeti.heatKernel s : E → ℝ) (R • (θ : E) + (-x))).comp
            (ContinuousLinearMap.id ℝ E)) (R • (θ : E)) :=
        ((TauCeti.contDiff_heatKernel s (k := 1)).differentiable one_ne_zero _).hasFDerivAt.comp
          (R • (θ : E)) ((hasFDerivAt_id (R • (θ : E))).add_const (-x))
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      have hub : ‖R • (θ : E) + (-x)‖ ≤ R + ‖x‖ :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hR.le, norm_neg])
      calc |fderiv ℝ (TauCeti.heatKernel s : E → ℝ) (R • (θ : E) + (-x)) (θ : E)|
          ≤ (‖R • (θ : E) + (-x)‖ / (2 * s)) *
              TauCeti.heatKernel s (R • (θ : E) + (-x)) * ‖(θ : E)‖ :=
            abs_fderiv_heatKernel_apply_le hs _ _
        _ ≤ ((R + ‖x‖) / (2 * s)) * TauCeti.heatKernel s z * 1 := by
            rw [norm_eq_of_mem_sphere θ]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (div_le_div_of_nonneg_right hub (by positivity)) (hK_θ θ)
                (TauCeti.heatKernel_pos hs _).le (by positivity)) zero_le_one
        _ = ((R + ‖x‖) / (2 * s)) * TauCeti.heatKernel s z := mul_one _
  have hM_le : |TauCeti.sphericalMean f R (0 : E)| ≤ TauCeti.heatKernel s z := by
    rw [TauCeti.sphericalMean_eq_integral]; simp only [zero_add, smul_eq_mul]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hσ_pos)]
    have hi : Integrable (fun θ : sphere (0 : E) 1 ↦ f (R • (θ : E)))
        (volume : Measure E).toSphere :=
      (hf_smooth.continuous.comp (continuous_const.smul continuous_subtype_val))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc σ_d⁻¹ * |∫ θ : sphere (0 : E) 1, f (R • (θ : E)) ∂(volume : Measure E).toSphere|
        ≤ σ_d⁻¹ * ∫ θ : sphere (0 : E) 1, |f (R • (θ : E))| ∂(volume : Measure E).toSphere :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_pos.mpr hσ_pos).le
      _ ≤ σ_d⁻¹ * ∫ _ : sphere (0 : E) 1, TauCeti.heatKernel s z ∂(volume : Measure E).toSphere :=
          mul_le_mul_of_nonneg_left (integral_mono hi.abs (integrable_const _) fun θ ↦ by
            rw [abs_of_pos (TauCeti.heatKernel_pos hs _)]; exact hK_θ θ) (inv_pos.mpr hσ_pos).le
      _ = TauCeti.heatKernel s z := by
          rw [integral_const, smul_eq_mul]
          change σ_d⁻¹ * (σ_d * TauCeti.heatKernel s z) = _; rw [inv_mul_cancel_left₀ hσ_pos.ne']
  have hdM_le : |deriv (fun r : ℝ ↦ TauCeti.sphericalMean f r (0 : E)) R| ≤
      ((R + ‖x‖) / (2 * s)) * TauCeti.heatKernel s z := by
    rw [TauCeti.deriv_sphericalMean (hf_smooth.of_le (by simp)) R (0 : E),
      TauCeti.radialDerivSphericalMean_eq_integral]; simp only [zero_add, smul_eq_mul]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hσ_pos)]
    have hi : Integrable (fun θ : sphere (0 : E) 1 ↦ fderiv ℝ f (R • (θ : E)) (θ : E))
        (volume : Measure E).toSphere :=
      (((hf_smooth.continuous_fderiv (by simp)).comp
        (continuous_const.smul continuous_subtype_val)).clm_apply continuous_subtype_val)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc σ_d⁻¹ * |∫ θ : sphere (0 : E) 1, fderiv ℝ f (R • (θ : E)) (θ : E)
            ∂(volume : Measure E).toSphere|
        ≤ σ_d⁻¹ * ∫ θ : sphere (0 : E) 1, |fderiv ℝ f (R • (θ : E)) (θ : E)|
            ∂(volume : Measure E).toSphere :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_pos.mpr hσ_pos).le
      _ ≤ σ_d⁻¹ * ∫ _ : sphere (0 : E) 1, (((R + ‖x‖) / (2 * s)) * TauCeti.heatKernel s z)
            ∂(volume : Measure E).toSphere :=
          mul_le_mul_of_nonneg_left (integral_mono hi.abs (integrable_const _) hdf_θ)
            (inv_pos.mpr hσ_pos).le
      _ = ((R + ‖x‖) / (2 * s)) * TauCeti.heatKernel s z := by
          rw [integral_const, smul_eq_mul]
          change σ_d⁻¹ * (σ_d * (((R + ‖x‖) / (2 * s)) * TauCeti.heatKernel s z)) = _
          rw [inv_mul_cancel_left₀ hσ_pos.ne']
  dsimp only [heatHelmholtzBoundary]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hσ_pos.le (pow_nonneg hR.le _))]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_)
    (mul_nonneg hσ_pos.le (pow_nonneg hR.le _))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right hdM_le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _))

/-- Exterior Gaussian decay bound on `heatHelmholtzBoundary x R s` for `R ≥ max 2 (2 * ‖x‖)`. -/
private lemma norm_heatHelmholtzBoundary_le_atTop (hd : 3 ≤ Module.finrank ℝ E)
    {C₁ : ℝ}
    (hfar : ∀ r : ℝ, 1 ≤ r →
      ‖helmholtzRadialProfile (Module.finrank ℝ E) r‖ ≤
          C₁ * r ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) ∧
        ‖deriv (helmholtzRadialProfile (Module.finrank ℝ E)) r‖ ≤
          C₁ * r ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)))
    {x z_R : E} {R s : ℝ} (hR2 : 2 ≤ R) (hRx : 2 * ‖x‖ ≤ R) (hzR : ‖z_R‖ = R / 2) (hs : 0 < s) :
    ‖heatHelmholtzBoundary x R s‖ ≤
      (volume : Measure E).toSphere.real univ * C₁ * R ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) *
        (TauCeti.heatKernel s z_R + R * s⁻¹ * TauCeti.heatKernel s z_R) := by
  let d : ℕ := Module.finrank ℝ E
  let σ_d : ℝ := (volume : Measure E).toSphere.real univ
  have hσ_nn : 0 ≤ σ_d := measureReal_nonneg
  have hR_pos : 0 < R := by linarith
  have hfarR := hfar R (by linarith)
  have hpow_R : R ^ (d - 1) * R ^ (-(((d : ℝ) - 1) / 2)) = R ^ (((d : ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast R (d - 1), ← Real.rpow_add hR_pos,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; congr 1; ring
  have h1 := norm_heatHelmholtzBoundary_le_of_sub hd (x := x) (z := z_R) hR_pos hs
    (by linarith [hzR]) (by linarith [hzR])
  have hR_coef : (R + ‖x‖) / (2 * s) ≤ R * s⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right (show R + ‖x‖ ≤ 2 * R by linarith) (by positivity)).trans_eq
      (by field_simp [hs.ne'])
  calc ‖heatHelmholtzBoundary x R s‖
      ≤ σ_d * R ^ (d - 1) *
          ((R * s⁻¹) * TauCeti.heatKernel s z_R * (C₁ * R ^ (-(((d : ℝ) - 1) / 2))) +
            TauCeti.heatKernel s z_R * (C₁ * R ^ (-(((d : ℝ) - 1) / 2)))) :=
        h1.trans (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_right hR_coef (TauCeti.heatKernel_pos hs _).le)
            hfarR.1 (norm_nonneg _) (mul_nonneg (mul_nonneg hR_pos.le (inv_pos.mpr hs).le)
              (TauCeti.heatKernel_pos hs _).le))
          (mul_le_mul_of_nonneg_left hfarR.2 (TauCeti.heatKernel_pos hs _).le))
          (mul_nonneg hσ_nn (pow_nonneg hR_pos.le _)))
    _ = σ_d * C₁ * (R ^ (d - 1) * R ^ (-(((d : ℝ) - 1) / 2))) *
          (TauCeti.heatKernel s z_R + R * s⁻¹ * TauCeti.heatKernel s z_R) := by ring
    _ = σ_d * C₁ * R ^ (((d : ℝ) - 1) / 2) *
          (TauCeti.heatKernel s z_R + R * s⁻¹ * TauCeti.heatKernel s z_R) := by rw [hpow_R]

/-- Ball Darboux identity, time derivative, and continuity of `heatHelmholtzBoundary x R` on
`Ioi 0`. -/
private lemma hasDerivAt_and_boundary_ball_heatKernel_helmholtz
    (hd : 3 ≤ Module.finrank ℝ E) (x : E) {R : ℝ} (hR : 0 < R) :
    (∀ s₀ > (0 : ℝ), HasDerivAt
      (fun s : ℝ ↦ ∫ y in ball (0 : E) R,
        TauCeti.heatKernel s (x - y) • helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖)
      (∫ y in ball (0 : E) R,
        Δ (TauCeti.heatKernel s₀ : E → ℝ) (x - y) •
          helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖) s₀) ∧
    (∀ s > (0 : ℝ),
      (∫ y in ball (0 : E) R,
          Δ (TauCeti.heatKernel s : E → ℝ) (x - y) •
            helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖) +
        (∫ y in ball (0 : E) R,
          TauCeti.heatKernel s (x - y) • helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖) =
      -(TauCeti.heatKernel s x : ℂ) + heatHelmholtzBoundary x R s) ∧
    ContinuousOn (heatHelmholtzBoundary x R) (Ioi 0) := by
  let d : ℕ := Module.finrank ℝ E
  have hloc := locallyIntegrable_helmholtzRadialProfile_norm (E := E) hd
  have hball_int : Integrable (fun y : E ↦ ‖helmholtzRadialProfile d ‖y‖‖)
      (volume.restrict (ball (0 : E) R)) :=
    ((hloc.integrableOn_isCompact (isCompact_closedBall (0 : E) R)).mono_set
      ball_subset_closedBall).norm
  have hloc_lap_bd : ∀ s₀ > (0 : ℝ), ∀ s ∈ Metric.ball s₀ (s₀ / 2), ∀ y ∈ ball (0 : E) R,
      |Δ (TauCeti.heatKernel s : E → ℝ) (x - y)| ≤
        ((‖x‖ + R) ^ 2 / s₀ ^ 2 + (d : ℝ) / s₀) *
          (4 * Real.pi * (s₀ / 2)) ^ (-(d : ℝ) / 2) := fun s₀ hs₀ s hs y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_lb : s₀ / 2 < s := by linarith
    have hs_pos : 0 < s := by linarith
    have hxy_le : ‖x - y‖ ≤ ‖x‖ + R := by
      have hyR : ‖y‖ < R := by simpa [mem_ball] using hy
      exact (norm_sub_le x y).trans (by linarith)
    have hneg_d : -(Module.finrank ℝ E : ℝ) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two
    have hK_le : TauCeti.heatKernel s (x - y) ≤ (4 * Real.pi * (s₀ / 2)) ^ (-(d : ℝ) / 2) :=
      (TauCeti.heatKernel_le hs_pos (x - y)).trans
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left hs_lb.le (by positivity)) hneg_d)
    rw [TauCeti.laplacian_heatKernel, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hs_pos _)]
    refine mul_le_mul ((abs_sub _ _).trans ?_) hK_le
      (TauCeti.heatKernel_pos hs_pos _).le (by positivity)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact add_le_add
      (div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hxy_le 2)
        (by positivity) (by nlinarith))
      (div_le_div_of_nonneg_left (by positivity) hs₀ (by linarith))
  have hderiv : ∀ s₀ > (0 : ℝ), HasDerivAt
      (fun s : ℝ ↦ ∫ y in ball (0 : E) R,
        TauCeti.heatKernel s (x - y) • helmholtzRadialProfile d ‖y‖)
      (∫ y in ball (0 : E) R,
        Δ (TauCeti.heatKernel s₀ : E → ℝ) (x - y) • helmholtzRadialProfile d ‖y‖) s₀ :=
    fun s₀ hs₀ ↦ by
      let B_c : ℝ := ((‖x‖ + R) ^ 2 / s₀ ^ 2 + (d : ℝ) / s₀) *
        (4 * Real.pi * (s₀ / 2)) ^ (-(d : ℝ) / 2)
      have hΔ_cont : Continuous (Δ (TauCeti.heatKernel s₀ : E → ℝ)) :=
        (TauCeti.contDiff_heatKernel s₀ (k := 2)).continuous_laplacian
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds s₀ (half_pos hs₀))
        (F := fun s y ↦ TauCeti.heatKernel s (x - y) • helmholtzRadialProfile d ‖y‖)
        (F' := fun s y ↦ Δ (TauCeti.heatKernel s : E → ℝ) (x - y) • helmholtzRadialProfile d ‖y‖)
        (bound := fun y ↦ B_c * ‖helmholtzRadialProfile d ‖y‖‖)
        (Eventually.of_forall fun s ↦
          ((TauCeti.contDiff_heatKernel s (k := 0)).continuous.comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.restrict.smul
            hloc.aestronglyMeasurable.restrict)
        ((integrable_heatKernel_smul_helmholtzRadialProfile hd hs₀ x).integrableOn)
        ((hΔ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.restrict.smul
          hloc.aestronglyMeasurable.restrict)
        (ae_restrict_mem measurableSet_ball |>.mono fun y hy s hs ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hloc_lap_bd s₀ hs₀ s hs y hy) (norm_nonneg _))
        (hball_int.const_mul B_c)
        (.of_forall fun y s hs ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
          exact (TauCeti.hasDerivAt_heatKernel (by linarith) (x - y)).smul_const
            (helmholtzRadialProfile d ‖y‖))).2
  have hdarb_eq : ∀ s > (0 : ℝ),
      (∫ y in ball (0 : E) R,
          Δ (TauCeti.heatKernel s : E → ℝ) (x - y) • helmholtzRadialProfile d ‖y‖) +
        (∫ y in ball (0 : E) R,
          TauCeti.heatKernel s (x - y) • helmholtzRadialProfile d ‖y‖) =
      -(TauCeti.heatKernel s x : ℂ) + heatHelmholtzBoundary x R s := fun s hs ↦ by
    let f : E → ℝ := fun y ↦ TauCeti.heatKernel s (y + (-x))
    have hf_c2 : ContDiff ℝ 2 f :=
      (TauCeti.contDiff_heatKernel s (k := 2)).comp (contDiff_id.add contDiff_const)
    have hdarb := integral_ball_laplacian_add_smul_helmholtzRadialProfile hd hf_c2 hR
    have hf0 : f 0 = TauCeti.heatKernel s x := by dsimp [f]; rw [zero_add, TauCeti.heatKernel_neg]
    have hlap_eq : ∀ y : E, Δ f y + f y =
        Δ (TauCeti.heatKernel s : E → ℝ) (x - y) + TauCeti.heatKernel s (x - y) := fun y ↦ by
      have h1 : Δ f y = Δ (TauCeti.heatKernel s : E → ℝ) (y + (-x)) :=
        congrFun (TauCeti.laplacian_comp_add_right (TauCeti.heatKernel s : E → ℝ) (-x)) y
      have h2 : Δ (TauCeti.heatKernel s : E → ℝ) (y + (-x)) =
          Δ (TauCeti.heatKernel s : E → ℝ) (x - y) := by
        rw [TauCeti.laplacian_heatKernel, TauCeti.laplacian_heatKernel,
          show y + (-x) = -(x - y) by abel, norm_neg, TauCeti.heatKernel_neg]
      have h3 : f y = TauCeti.heatKernel s (x - y) := by
        dsimp [f]; rw [show y + (-x) = -(x - y) by abel, TauCeti.heatKernel_neg]
      rw [h1, h2, h3]
    have hi_H : IntegrableOn (fun y : E ↦
        TauCeti.heatKernel s (x - y) • helmholtzRadialProfile d ‖y‖) (ball (0 : E) R) volume :=
      (integrable_heatKernel_smul_helmholtzRadialProfile hd hs x).integrableOn
    have hi_lap : IntegrableOn (fun y : E ↦
        Δ (TauCeti.heatKernel s : E → ℝ) (x - y) • helmholtzRadialProfile d ‖y‖)
        (ball (0 : E) R) volume := by
      let B_s : ℝ := ((‖x‖ + R) ^ 2 / s ^ 2 + (d : ℝ) / s) *
        (4 * Real.pi * (s / 2)) ^ (-(d : ℝ) / 2)
      refine (hball_int.const_mul B_s).mono'
        (((TauCeti.contDiff_heatKernel s (k := 2)).continuous_laplacian.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.restrict.smul
          hloc.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (hloc_lap_bd s hs s (Metric.mem_ball_self (half_pos hs)) y hy) (norm_nonneg _)
    rw [← integral_add hi_lap hi_H]
    have hcongr : (∫ y in ball (0 : E) R,
        Δ (TauCeti.heatKernel s : E → ℝ) (x - y) • helmholtzRadialProfile d ‖y‖ +
          TauCeti.heatKernel s (x - y) • helmholtzRadialProfile d ‖y‖) =
        ∫ y in ball (0 : E) R, (Δ f y + f y) • helmholtzRadialProfile d ‖y‖ :=
      setIntegral_congr_fun measurableSet_ball fun y _ ↦ by rw [hlap_eq y, add_smul]
    rw [hcongr, hdarb, hf0]; rfl
  refine ⟨hderiv, hdarb_eq, fun s₀ (hs₀ : 0 < s₀) ↦ ?_⟩
  let B_c : ℝ := ((‖x‖ + R) ^ 2 / s₀ ^ 2 + (d : ℝ) / s₀) *
    (4 * Real.pi * (s₀ / 2)) ^ (-(d : ℝ) / 2)
  have hcont_lap : ContinuousAt
      (fun s : ℝ ↦ ∫ y in ball (0 : E) R,
        Δ (TauCeti.heatKernel s : E → ℝ) (x - y) • helmholtzRadialProfile d ‖y‖) s₀ := by
    refine continuousAt_of_dominated
      (bound := fun y ↦ B_c * ‖helmholtzRadialProfile d ‖y‖‖) ?_ ?_ (hball_int.const_mul B_c) ?_
    · exact Eventually.of_forall fun s ↦
        (((TauCeti.contDiff_heatKernel s (k := 2)).continuous_laplacian.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.restrict.smul
          hloc.aestronglyMeasurable.restrict)
    · filter_upwards [Metric.ball_mem_nhds s₀ (half_pos hs₀)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hloc_lap_bd s₀ hs₀ s hs y hy) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y _
      have hc : ContinuousAt (fun s : ℝ ↦ Δ (TauCeti.heatKernel s : E → ℝ) (x - y)) s₀ := by
        simp only [TauCeti.laplacian_heatKernel]
        refine ContinuousAt.mul ?_ (TauCeti.hasDerivAt_heatKernel hs₀ (x - y)).continuousAt
        exact (continuousAt_const.div (continuousAt_const.mul (continuous_pow 2).continuousAt)
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs₀.ne'))).sub
          (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
            (mul_ne_zero two_ne_zero hs₀.ne'))
      exact hc.smul continuousAt_const
  have hcont_K : ContinuousAt (fun s : ℝ ↦ (TauCeti.heatKernel s x : ℂ)) s₀ :=
    Complex.continuous_ofReal.continuousAt.comp (TauCeti.hasDerivAt_heatKernel hs₀ x).continuousAt
  refine ((hcont_K.add (hcont_lap.add (hderiv s₀ hs₀).continuousAt)).congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds hs₀] with s (hs : 0 < s)
  dsimp only [Pi.add_apply]; rw [hdarb_eq s hs]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Exponential vanishing of `s ^ p * K_s(z)` as `s → 0⁺` for any `z ≠ 0` and `p : ℝ`. -/
private lemma tendsto_rpow_mul_heatKernel_nhdsGT_zero {z : E} (hz : z ≠ 0) (p : ℝ) :
    Tendsto (fun s : ℝ ↦ s ^ p * TauCeti.heatKernel s z) (𝓝[>] 0) (𝓝 0) := by
  let d : ℕ := Module.finrank ℝ E
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinv : Tendsto (fun s : ℝ ↦ ‖z‖ ^ 2 / (4 * s)) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv, mul_inv] using
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr (by norm_num : (0 : ℝ) < 4)))
        |>.const_mul_atTop (sq_pos_of_pos hz_pos)
  let q : ℝ := (d : ℝ) / 2 - p
  have hgam_lim : Tendsto (fun u : ℝ ↦ u ^ q * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q 1 one_pos
  let c : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * (‖z‖ ^ 2 / 4) ^ (-q)
  have hexp := (hgam_lim.comp hinv).const_mul c
  simp only [mul_zero] at hexp
  refine hexp.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
  dsimp only [Function.comp_apply, c, q]
  rw [TauCeti.heatKernel_apply, neg_div, show ‖z‖ ^ 2 / (4 * s) = (‖z‖ ^ 2 / 4) / s by ring,
    Real.div_rpow (by positivity) hs.le, show (4 * Real.pi * s : ℝ) = (4 * Real.pi) * s by ring,
    Real.mul_rpow (by positivity) hs.le, div_eq_mul_inv ((‖z‖ ^ 2 / 4) ^ _), ← Real.rpow_neg hs.le]
  have ha : (‖z‖ ^ 2 / 4) ^ (-((d : ℝ) / 2 - p)) * (‖z‖ ^ 2 / 4) ^ ((d : ℝ) / 2 - p) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  have hs_eq : s ^ (-((d : ℝ) / 2 - p)) = s ^ p * s ^ (-((d : ℝ) / 2)) := by
    rw [show -((d : ℝ) / 2 - p) = p + -((d : ℝ) / 2) by ring, Real.rpow_add hs]
  rw [hs_eq, show -(‖z‖ ^ 2 / 4 / s) = -‖z‖ ^ 2 / (4 * s) by ring]
  linear_combination (4 * Real.pi) ^ (-((d : ℝ) / 2)) * s ^ p * s ^ (-((d : ℝ) / 2)) *
    Real.exp (-‖z‖ ^ 2 / (4 * s)) * ha

/-- Initial-value limit `s → 0⁺` for the ball-truncated heat convolution of
`helmholtzRadialProfile` at any `x ∈ ball 0 R \ {0}`. -/
private lemma tendsto_ball_heatKernel_helmholtz_nhdsGT_zero
    (hd : 3 ≤ Module.finrank ℝ E) {x : E} (hx : x ≠ 0) {R : ℝ} (hxR : ‖x‖ < R) :
    Tendsto
      (fun s : ℝ ↦ ∫ y in ball (0 : E) R,
        TauCeti.heatKernel s (x - y) • helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖)
      (𝓝[>] 0) (𝓝 (helmholtzRadialProfile (Module.finrank ℝ E) ‖x‖)) := by
  let d : ℕ := Module.finrank ℝ E
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let r₀ : ℝ := ‖x‖ / 3
  have hr₀_pos : 0 < r₀ := by positivity
  let ψE : E → ℂ := fun y ↦ helmholtzRadialProfile d ‖y‖
  let g₁ : E → ℂ := (ball (0 : E) R \ ball (0 : E) r₀).indicator ψE
  let g₂ : E → ℂ := (ball (0 : E) R ∩ ball (0 : E) r₀).indicator ψE
  have hloc := locallyIntegrable_helmholtzRadialProfile_norm (E := E) hd
  obtain ⟨M₁, hM₁_pos, hψ_ge⟩ := exists_norm_helmholtzRadialProfile_le_of_ge hd hr₀_pos
  have hg₁_bd : ∀ y : E, ‖g₁ y‖ ≤ M₁ := fun y ↦ by
    dsimp only [g₁, ψE]
    by_cases hy : y ∈ ball (0 : E) R \ ball (0 : E) r₀
    · rw [indicator_of_mem hy]
      exact hψ_ge ‖y‖ (not_lt.mp (by simpa [mem_ball] using hy.2))
    · rw [indicator_of_notMem hy, norm_zero]; exact hM₁_pos.le
  have hg₁_meas : AEStronglyMeasurable g₁ volume :=
    hloc.aestronglyMeasurable.indicator (measurableSet_ball.diff measurableSet_ball)
  have hx_mem : x ∈ ball (0 : E) R \ ball (0 : E) r₀ :=
    ⟨by simpa [mem_ball] using hxR, by simp [mem_ball, r₀]; linarith⟩
  have hg₁_eq : g₁ x = helmholtzRadialProfile d ‖x‖ := indicator_of_mem hx_mem ψE
  have hg₁_contAt : ContinuousAt g₁ x := by
    have hψ_contAt : ContinuousAt ψE x :=
      (contDiffAt_helmholtzRadialProfile d hx_pos).continuousAt.comp continuous_norm.continuousAt
    rw [show ContinuousAt g₁ x ↔ Tendsto g₁ (𝓝 x) (𝓝 (g₁ x)) from Iff.rfl, hg₁_eq]
    refine hψ_contAt.tendsto.congr' ?_
    filter_upwards [Metric.ball_mem_nhds x (lt_min (sub_pos.mpr hxR) hr₀_pos)] with y hy
    have hy_lt : ‖y - x‖ < min (R - ‖x‖) r₀ := by simpa [mem_ball, dist_eq_norm] using hy
    have hyR : y ∈ ball (0 : E) R := by
      rw [mem_ball_zero_iff]
      calc ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_norm_add_norm_sub' y x
        _ < R := by linarith [hy_lt.trans_le (min_le_left _ _)]
    have hy_not_r0 : y ∉ ball (0 : E) r₀ := by
      rw [mem_ball_zero_iff, not_lt]
      have htri := norm_sub_norm_le x y; rw [norm_sub_rev] at htri
      have h1 : ‖y - x‖ < r₀ := hy_lt.trans_le (min_le_right _ _)
      dsimp [r₀] at h1 ⊢; linarith
    exact (Set.indicator_of_mem (s := ball (0 : E) R \ ball (0 : E) r₀) ⟨hyR, hy_not_r0⟩ ψE).symm
  have hlim₁ : Tendsto (fun s : ℝ ↦ (TauCeti.heatKernel s ⋆ g₁) x)
      (𝓝[>] 0) (𝓝 (helmholtzRadialProfile d ‖x‖)) := by
    have h := (TauCeti.tendsto_heatKernel_convolution hg₁_meas (.of_forall hg₁_bd) hg₁_contAt).comp
      (tendsto_id.prodMk tendsto_const_nhds)
    rwa [hg₁_eq] at h
  have hg₂_int : Integrable g₂ volume := by
    rw [integrable_indicator_iff (measurableSet_ball.inter measurableSet_ball)]
    exact (hloc.integrableOn_isCompact (isCompact_closedBall (0 : E) r₀)).mono_set
      (inter_subset_right.trans ball_subset_closedBall)
  have hlim₂ : Tendsto (fun s : ℝ ↦ ∫ y : E, TauCeti.heatKernel s (x - y) • g₂ y)
      (𝓝[>] 0) (𝓝 0) := by
    let z₂ : E := (2 / 3 : ℝ) • x
    have hz₂_ne : z₂ ≠ 0 := smul_ne_zero (by norm_num) hx
    have hz₂_norm : ‖z₂‖ = 2 * r₀ := by
      dsimp [z₂, r₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    have hb_tend : Tendsto (fun s : ℝ ↦ TauCeti.heatKernel s z₂ * ∫ y : E, ‖g₂ y‖)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_rpow_mul_heatKernel_nhdsGT_zero hz₂_ne 0).mul_const (∫ y : E, ‖g₂ y‖)
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_) hb_tend
    calc ‖∫ y : E, TauCeti.heatKernel s (x - y) • g₂ y‖
        ≤ ∫ y : E, TauCeti.heatKernel s z₂ * ‖g₂ y‖ := by
          refine norm_integral_le_of_norm_le (hg₂_int.norm.const_mul _) (.of_forall fun y ↦ ?_)
          by_cases hy : y ∈ ball (0 : E) R ∩ ball (0 : E) r₀
          · rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hs _).le]
            have hy_lt : ‖y‖ < r₀ := by simpa [mem_ball] using hy.2
            have hxy_ge : ‖z₂‖ ≤ ‖x - y‖ := by
              have htri := norm_sub_norm_le x y; rw [hz₂_norm]; dsimp [r₀] at hy_lt ⊢; linarith
            have hK : TauCeti.heatKernel s (x - y) ≤ TauCeti.heatKernel s z₂ := by
              rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) hxy_ge 2) (by positivity)
            exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
          · simp [g₂, indicator_of_notMem hy]
      _ = TauCeti.heatKernel s z₂ * ∫ y : E, ‖g₂ y‖ := integral_const_mul _ _
  have hsum := hlim₁.add hlim₂; rw [add_zero] at hsum
  refine hsum.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
  dsimp only
  have hK_meas : AEStronglyMeasurable (fun y : E ↦ TauCeti.heatKernel s (x - y)) volume :=
    ((TauCeti.contDiff_heatKernel s (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hi₁ : Integrable (fun y : E ↦ TauCeti.heatKernel s (x - y) • g₁ y) volume := by
    refine ((integrable_heatKernel_sub_left hs x).norm.const_mul M₁).mono'
      (hK_meas.smul hg₁_meas) (.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm M₁]
    exact mul_le_mul_of_nonneg_left (hg₁_bd y) (abs_nonneg _)
  have hi₂ : Integrable (fun y : E ↦ TauCeti.heatKernel s (x - y) • g₂ y) volume := by
    refine (hg₂_int.norm.const_mul ((4 * Real.pi * s) ^ (-(d : ℝ) / 2))).mono'
      (hK_meas.smul hg₂_int.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hs _).le]
    exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le hs _) (norm_nonneg _)
  rw [convolution_lsmul_swap, ← integral_add hi₁ hi₂, ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hyR : y ∈ ball (0 : E) R <;> by_cases hyr : y ∈ ball (0 : E) r₀ <;>
    simp [g₁, g₂, ψE, hyR, hyr, d]

/-- Continuity-at-`0⁺` extension helper yielding `IntervalIntegrable` on `0..u` and `IntegrableOn`
on `Ioo 0 u`. -/
private lemma intervalIntegrable_of_continuousOn_Ioi_tendsto_zero {f : ℝ → ℂ} {u : ℝ} (hu : 0 < u)
    (hcont : ContinuousOn f (Ioi 0)) (hzero : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    IntervalIntegrable f volume 0 u ∧ IntegrableOn f (Ioo 0 u) volume := by
  let f_ext : ℝ → ℂ := fun s ↦ if 0 < s then f s else 0
  have hcont_ext : ContinuousOn f_ext (Icc 0 u) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [ContinuousWithinAt, show f_ext 0 = 0 by simp [f_ext], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hbd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hzero ε hε
      refine ⟨δ, hδ, fun τ hτ hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · simpa [f_ext] using hε
      · simpa [f_ext, hτ_pos] using hbd hτ_pos hdist
    · exact ((hcont.continuousAt (Ioi_mem_nhds hs_pos)).congr (Filter.Eventually.mono
        (Ioi_mem_nhds hs_pos) fun τ (hτ : 0 < τ) ↦ by simp [f_ext, hτ])).continuousWithinAt
  have hint_ext : IntervalIntegrable f_ext volume 0 u := hcont_ext.intervalIntegrable_of_Icc hu.le
  have hint_f : IntervalIntegrable f volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le] at hint_ext ⊢
    exact hint_ext.congr_fun (fun s hs ↦ by simp [f_ext, hs.1]) measurableSet_Ioc
  refine ⟨hint_f, ?_⟩
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mp hint_f

/-- Exact Duhamel formula on `ball 0 R` (`R > ‖x‖`, `x ≠ 0`, `u > 0`) for the heat convolution of
`helmholtzRadialProfile`. -/
private lemma integral_ball_heatKernel_smul_helmholtzRadialProfile
    (hd : 3 ≤ Module.finrank ℝ E) {u : ℝ} (hu : 0 < u) {x : E} (hx : x ≠ 0)
    {R : ℝ} (hxR : ‖x‖ < R) :
    ∫ y in ball (0 : E) R,
        TauCeti.heatKernel u (x - y) • helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖ =
      Real.exp (-u) • helmholtzRadialProfile (Module.finrank ℝ E) ‖x‖ -
        (∫ v in Ioo (0 : ℝ) u, ((Real.exp (-(u - v)) * TauCeti.heatKernel v x : ℝ) : ℂ)) +
        ∫ s in Ioo (0 : ℝ) u, Real.exp (-(u - s)) • heatHelmholtzBoundary x R s := by
  let d : ℕ := Module.finrank ℝ E
  have hR_pos : 0 < R := (norm_pos_iff.mpr hx).trans hxR
  obtain ⟨hderiv, hdarb_eq, hB_cont_raw⟩ :=
    hasDerivAt_and_boundary_ball_heatKernel_helmholtz hd x hR_pos
  let H : ℝ → ℂ := fun s ↦ ∫ y in ball (0 : E) R,
    TauCeti.heatKernel s (x - y) • helmholtzRadialProfile d ‖y‖
  let G : ℝ → ℂ := fun s ↦ ((Real.exp s : ℝ) : ℂ) * H s
  let g_rhs : ℝ → ℂ := fun s ↦
    ((Real.exp s : ℝ) : ℂ) * heatHelmholtzBoundary x R s -
      ((Real.exp s * TauCeti.heatKernel s x : ℝ) : ℂ)
  have hode : ∀ s > 0, HasDerivAt G (g_rhs s) s := fun s hs ↦ by
    refine (((Real.hasDerivAt_exp s).ofReal_comp).mul (hderiv s hs)).congr_deriv ?_
    dsimp only [g_rhs, H]
    have hd_eq := hdarb_eq s hs
    have h1 : ∫ y in ball (0 : E) R,
        Δ (TauCeti.heatKernel s : E → ℝ) (x - y) • helmholtzRadialProfile d ‖y‖ =
        -(TauCeti.heatKernel s x : ℂ) + heatHelmholtzBoundary x R s - H s := by
      dsimp only [H]; linear_combination hd_eq
    rw [h1]; push_cast; ring
  have hB_zero : Tendsto (heatHelmholtzBoundary x R) (𝓝[>] 0) (𝓝 0) := by
    let δ : ℝ := R - ‖x‖
    have hδ_pos : 0 < δ := sub_pos.mpr hxR
    let z_δ : E := (δ / ‖x‖) • x
    have hzδ_norm : ‖z_δ‖ = δ := by
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp [z_δ]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hx_pos.ne']
    have hzδ_ne : z_δ ≠ 0 := norm_pos_iff.mp (hzδ_norm ▸ hδ_pos)
    have h1 := tendsto_rpow_mul_heatKernel_nhdsGT_zero hzδ_ne 0
    have h2 := tendsto_rpow_mul_heatKernel_nhdsGT_zero hzδ_ne (-1)
    let C₁ : ℝ := (volume : Measure E).toSphere.real univ * R ^ (d - 1) *
      (((R + ‖x‖) / 2) * ‖helmholtzRadialProfile d R‖)
    let C₂ : ℝ := (volume : Measure E).toSphere.real univ * R ^ (d - 1) *
      ‖deriv (helmholtzRadialProfile d) R‖
    have hdom : Tendsto (fun s : ℝ ↦
        C₁ * (s ^ (-1 : ℝ) * TauCeti.heatKernel s z_δ) +
          C₂ * (s ^ (0 : ℝ) * TauCeti.heatKernel s z_δ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h2.const_mul C₁).add (h1.const_mul C₂)
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_) hdom
    refine (norm_heatHelmholtzBoundary_le_of_sub hd (x := x) (z := z_δ) hR_pos hs
      (hzδ_norm ▸ hδ_pos) hzδ_norm.le).trans_eq ?_
    dsimp only [C₁, C₂, d]; rw [Real.rpow_zero, one_mul, Real.rpow_neg_one]; field_simp [hs.ne']
  have hexp0 : Tendsto (fun s : ℝ ↦ ((Real.exp s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    rw [← Complex.ofReal_one, ← Real.exp_zero]
    exact (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hK_term_zero : Tendsto
      (fun s : ℝ ↦ ((Real.exp s * TauCeti.heatKernel s x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_rpow_mul_heatKernel_nhdsGT_zero hx 0
    simp only [Real.rpow_zero, one_mul] at h
    have hK0 : Tendsto (fun s : ℝ ↦ (TauCeti.heatKernel s x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      rw [← Complex.ofReal_zero]; exact Complex.continuous_ofReal.continuousAt.tendsto.comp h
    have hm := hexp0.mul hK0; rw [mul_zero] at hm
    exact hm.congr fun s ↦ (Complex.ofReal_mul _ _).symm
  have hB_term_zero : Tendsto
      (fun s : ℝ ↦ ((Real.exp s : ℝ) : ℂ) * heatHelmholtzBoundary x R s) (𝓝[>] 0) (𝓝 0) := by
    have hm := hexp0.mul hB_zero; rwa [mul_zero] at hm
  have hg_zero : Tendsto g_rhs (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_zero] using hB_term_zero.sub hK_term_zero
  have hexp_cont : ContinuousOn (fun s : ℝ ↦ ((Real.exp s : ℝ) : ℂ)) (Ioi 0) :=
    (Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn
  have hK_cont : ContinuousOn
      (fun s : ℝ ↦ ((Real.exp s * TauCeti.heatKernel s x : ℝ) : ℂ)) (Ioi 0) := fun s hs ↦
    (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.mul
      (TauCeti.hasDerivAt_heatKernel hs x).continuousAt)).continuousWithinAt
  have hB_cont : ContinuousOn
      (fun s : ℝ ↦ ((Real.exp s : ℝ) : ℂ) * heatHelmholtzBoundary x R s) (Ioi 0) :=
    hexp_cont.mul hB_cont_raw
  have hg_ii := (intervalIntegrable_of_continuousOn_Ioi_tendsto_zero hu
    (hB_cont.sub hK_cont) hg_zero).1
  have hK_ioo := (intervalIntegrable_of_continuousOn_Ioi_tendsto_zero hu hK_cont hK_term_zero).2
  have hB_ioo := (intervalIntegrable_of_continuousOn_Ioi_tendsto_zero hu hB_cont hB_term_zero).2
  have hG0 : Tendsto G (𝓝[>] 0) (𝓝 (helmholtzRadialProfile d ‖x‖)) := by
    have hm := hexp0.mul (tendsto_ball_heatKernel_helmholtz_nhdsGT_zero hd hx hxR)
    rwa [one_mul] at hm
  have hGu : Tendsto G (𝓝[<] u) (𝓝 (G u)) :=
    (hode u hu).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hu
    (fun s hs ↦ hode s hs.1) hg_ii hG0 hGu
  rw [intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo] at hftc
  have hsplit : ∫ s in Ioo (0 : ℝ) u, g_rhs s =
      (∫ s in Ioo (0 : ℝ) u, ((Real.exp s : ℝ) : ℂ) * heatHelmholtzBoundary x R s) -
        ∫ s in Ioo (0 : ℝ) u, ((Real.exp s * TauCeti.heatKernel s x : ℝ) : ℂ) :=
    integral_sub hB_ioo hK_ioo
  have hGu_eq : G u = helmholtzRadialProfile d ‖x‖ + ∫ s in Ioo (0 : ℝ) u, g_rhs s := by
    linear_combination -hftc
  have hHu : H u = ((Real.exp (-u) : ℝ) : ℂ) * G u := by
    dsimp [G]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  change H u = _
  rw [hHu, hGu_eq, hsplit, mul_add, mul_sub, ← integral_const_mul, ← integral_const_mul]
  have h1 : ((Real.exp (-u) : ℝ) : ℂ) * helmholtzRadialProfile d ‖x‖ =
      Real.exp (-u) • helmholtzRadialProfile d ‖x‖ := by rw [Complex.real_smul]
  have h2 : (∫ v in Ioo (0 : ℝ) u,
      ((Real.exp (-u) : ℝ) : ℂ) * ((Real.exp v * TauCeti.heatKernel v x : ℝ) : ℂ)) =
      ∫ v in Ioo (0 : ℝ) u, ((Real.exp (-(u - v)) * TauCeti.heatKernel v x : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by
      rw [← Complex.ofReal_mul, ← mul_assoc, ← Real.exp_add, show -u + v = -(u - v) by ring]
  have h3 : (∫ s in Ioo (0 : ℝ) u,
      ((Real.exp (-u) : ℝ) : ℂ) * (((Real.exp s : ℝ) : ℂ) * heatHelmholtzBoundary x R s)) =
      ∫ s in Ioo (0 : ℝ) u, Real.exp (-(u - s)) • heatHelmholtzBoundary x R s :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show -u + s = -(u - s) by ring,
        Complex.real_smul]
  rw [h1, h2, h3]; ring

/-- Unified `R → ∞` vanishing of `∫_{s > 0} ‖heatHelmholtzBoundary x R s‖ * s ^ (β - 1) ds` for
every `β < (dim E + 1) / 4` (`dim E ≥ 3`, `x ≠ 0`). -/
private lemma tendsto_integral_heatHelmholtzBoundary_mul_rpow_atTop
    (hd : 3 ≤ Module.finrank ℝ E) {β : ℝ} (hβ : 2 * β < ((Module.finrank ℝ E : ℝ) + 1) / 2)
    {x : E} (hx : x ≠ 0) :
    (∀ R ≥ max 2 (2 * ‖x‖),
      IntegrableOn (fun s : ℝ ↦ ‖heatHelmholtzBoundary x R s‖ * s ^ (β - 1)) (Ioi 0) volume) ∧
    Tendsto
      (fun R : ℝ ↦ ∫ s in Ioi (0 : ℝ), ‖heatHelmholtzBoundary x R s‖ * s ^ (β - 1))
      atTop (𝓝 0) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_real : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hβ_d : β < (d : ℝ) / 2 := by linarith
  let σ_d : ℝ := (volume : Measure E).toSphere.real univ
  obtain ⟨C₁, _, hfar⟩ := exists_norm_helmholtzRadialProfile_le_atTop (Module.finrank ℝ E)
  let c₁ : ℝ := Real.Gamma ((d : ℝ) / 2 - β) / (Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * β))
  let c₂ : ℝ := Real.Gamma ((d : ℝ) / 2 - (β - 1)) /
    (Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * (β - 1)))
  let K₁ : ℝ := σ_d * C₁ * c₁ * (2 : ℝ) ^ ((d : ℝ) - 2 * β)
  let K₂ : ℝ := σ_d * C₁ * c₂ * (2 : ℝ) ^ ((d : ℝ) + 2 - 2 * β)
  have hcore : ∀ R ≥ max 2 (2 * ‖x‖),
      IntegrableOn (fun s : ℝ ↦ ‖heatHelmholtzBoundary x R s‖ * s ^ (β - 1)) (Ioi 0) volume ∧
      ∫ s in Ioi (0 : ℝ), ‖heatHelmholtzBoundary x R s‖ * s ^ (β - 1) ≤
        K₁ * R ^ (2 * β - ((d : ℝ) + 1) / 2) + K₂ * R ^ (2 * β - ((d : ℝ) + 3) / 2) :=
    fun R hR ↦ by
      have hR2 : 2 ≤ R := (le_max_left 2 _).trans hR
      have hRx : 2 * ‖x‖ ≤ R := (le_max_right 2 _).trans hR
      have hR_pos : 0 < R := by linarith
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let z_R : E := (R / (2 * ‖x‖)) • x
      have hzR_norm : ‖z_R‖ = R / 2 := by
        dsimp [z_R]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hx_pos.ne']
      have hzR_ne : z_R ≠ 0 := norm_pos_iff.mp (by linarith [hzR_norm])
      have hi₁ := integral_heatKernel_mul_rpow_Ioi (E := E) (β := β) hβ_d hzR_ne
      have hi₂ := integral_heatKernel_mul_rpow_Ioi (E := E) (β := β - 1) (by linarith) hzR_ne
      have hB_meas : AEStronglyMeasurable (heatHelmholtzBoundary x R) (volume.restrict (Ioi 0)) :=
        (hasDerivAt_and_boundary_ball_heatKernel_helmholtz hd x hR_pos).2.2
          |>.aestronglyMeasurable measurableSet_Ioi
      let dom_s : ℝ → ℝ := fun s ↦ σ_d * C₁ * R ^ (((d : ℝ) - 1) / 2) *
        (TauCeti.heatKernel s z_R * s ^ (β - 1) +
          R * (TauCeti.heatKernel s z_R * s ^ ((β - 1) - 1)))
      have hdom_int : IntegrableOn dom_s (Ioi 0) volume :=
        (hi₁.1.add (hi₂.1.const_mul R)).const_mul _
      have hpt : ∀ s > (0 : ℝ), ‖heatHelmholtzBoundary x R s‖ * s ^ (β - 1) ≤ dom_s s :=
        fun s hs ↦ by
          have hbd := norm_heatHelmholtzBoundary_le_atTop hd hfar hR2 hRx hzR_norm hs
          have hs_exp : s ^ ((β - 1) - 1) = s⁻¹ * s ^ (β - 1) := by
            rw [show (β - 1) - 1 = -1 + (β - 1) by ring, Real.rpow_add hs, Real.rpow_neg_one]
          dsimp only [dom_s]; rw [hs_exp]
          calc ‖heatHelmholtzBoundary x R s‖ * s ^ (β - 1)
              ≤ (σ_d * C₁ * R ^ (((d : ℝ) - 1) / 2) *
                  (TauCeti.heatKernel s z_R + R * s⁻¹ * TauCeti.heatKernel s z_R)) * s ^ (β - 1) :=
                mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hs.le _)
            _ = _ := by ring
      have hint_B : IntegrableOn (fun s : ℝ ↦ ‖heatHelmholtzBoundary x R s‖ * s ^ (β - 1))
          (Ioi 0) volume := by
        refine hdom_int.mono'
          (hB_meas.norm.mul (measurable_id.pow_const (β - 1)).aestronglyMeasurable.restrict) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs.le _))]
        exact hpt s hs
      refine ⟨hint_B, ?_⟩
      calc ∫ s in Ioi (0 : ℝ), ‖heatHelmholtzBoundary x R s‖ * s ^ (β - 1)
          ≤ ∫ s in Ioi (0 : ℝ), dom_s s := setIntegral_mono_on hint_B hdom_int measurableSet_Ioi hpt
        _ = K₁ * R ^ (2 * β - ((d : ℝ) + 1) / 2) + K₂ * R ^ (2 * β - ((d : ℝ) + 3) / 2) := by
            dsimp only [dom_s]
            rw [integral_const_mul, integral_add hi₁.1 (hi₂.1.const_mul R),
              integral_const_mul, hi₁.2, hi₂.2, hzR_norm]
            have hr1 : (R / 2) ^ (2 * β - (d : ℝ)) =
                (2 : ℝ) ^ ((d : ℝ) - 2 * β) * R ^ (2 * β - (d : ℝ)) := by
              rw [Real.div_rpow hR_pos.le zero_le_two, div_eq_mul_inv,
                ← Real.rpow_neg zero_le_two, show -(2 * β - (d : ℝ)) = (d : ℝ) - 2 * β by ring,
                mul_comm]
            have hr2 : (R / 2) ^ (2 * (β - 1) - (d : ℝ)) =
                (2 : ℝ) ^ ((d : ℝ) + 2 - 2 * β) * R ^ (2 * β - 2 - (d : ℝ)) := by
              rw [show 2 * (β - 1) - (d : ℝ) = 2 * β - 2 - (d : ℝ) by ring,
                Real.div_rpow hR_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
                show -(2 * β - 2 - (d : ℝ)) = (d : ℝ) + 2 - 2 * β by ring, mul_comm]
            have hp1 : R ^ (((d : ℝ) - 1) / 2) * R ^ (2 * β - (d : ℝ)) =
                R ^ (2 * β - ((d : ℝ) + 1) / 2) := by
              rw [← Real.rpow_add hR_pos]; congr 1; ring
            have hp2 : R ^ (((d : ℝ) - 1) / 2) * (R * R ^ (2 * β - 2 - (d : ℝ))) =
                R ^ (2 * β - ((d : ℝ) + 3) / 2) := by
              conv_lhs => rw [show R * R ^ (2 * β - 2 - (d : ℝ)) =
                R ^ (1 : ℝ) * R ^ (2 * β - 2 - (d : ℝ)) by rw [Real.rpow_one]]
              rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
            rw [hr1, hr2]; dsimp only [K₁, K₂, c₁, c₂, d]
            linear_combination σ_d * C₁ * c₁ * (2 : ℝ) ^ ((d : ℝ) - 2 * β) * hp1 +
              σ_d * C₁ * c₂ * (2 : ℝ) ^ ((d : ℝ) + 2 - 2 * β) * hp2
  refine ⟨fun R hR ↦ (hcore R hR).1, ?_⟩
  have ht1 : Tendsto (fun R : ℝ ↦ K₁ * R ^ (2 * β - ((d : ℝ) + 1) / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).const_mul K₁ |>.congr fun R ↦ by
      rw [show -(((d : ℝ) + 1) / 2 - 2 * β) = 2 * β - ((d : ℝ) + 1) / 2 by ring]
  have ht2 : Tendsto (fun R : ℝ ↦ K₂ * R ^ (2 * β - ((d : ℝ) + 3) / 2)) atTop (𝓝 0) := by
    have hpos : 0 < ((d : ℝ) + 3) / 2 - 2 * β := by linarith
    simpa using (tendsto_rpow_neg_atTop hpos).const_mul K₂ |>.congr fun R ↦ by
      rw [show -(((d : ℝ) + 3) / 2 - 2 * β) = 2 * β - ((d : ℝ) + 3) / 2 by ring]
  refine squeeze_zero' ?_ ?_ (by simpa using ht1.add ht2)
  · exact Eventually.of_forall fun R ↦ setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs.le _)
  · filter_upwards [eventually_ge_atTop (max 2 (2 * ‖x‖))] with R hR using (hcore R hR).2

/-- **Whole-space heat convolution of the outgoing Helmholtz profile** (`dim E ≥ 3`, `u > 0`,
`x ≠ 0`):
`∫ y : E, K_u(x - y) • ψ_d ‖y‖ = e ^ (-u) • ψ_d ‖x‖ - ∫_{v ∈ (0, u)} e ^ (-(u - v)) K_v(x) dv`. -/
theorem integral_heatKernel_smul_helmholtzRadialProfile
    (hd : 3 ≤ Module.finrank ℝ E) {u : ℝ} (hu : 0 < u) {x : E} (hx : x ≠ 0) :
    ∫ y : E, TauCeti.heatKernel u (x - y) • helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖ =
      Real.exp (-u) • helmholtzRadialProfile (Module.finrank ℝ E) ‖x‖ -
        ∫ v in Ioo (0 : ℝ) u, ((Real.exp (-(u - v)) * TauCeti.heatKernel v x : ℝ) : ℂ) := by
  let d : ℕ := Module.finrank ℝ E
  have hint := integrable_heatKernel_smul_helmholtzRadialProfile hd hu x
  have hLHS : Tendsto
      (fun R : ℝ ↦ ∫ y in ball (0 : E) R,
        TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖y‖)
      atTop (𝓝 (∫ y : E, TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖y‖)) := by
    have hrew : (fun R : ℝ ↦ ∫ y in ball (0 : E) R,
        TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖y‖) =
        fun R : ℝ ↦ ∫ y : E, (ball (0 : E) R).indicator
          (fun y ↦ TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖y‖) y :=
      funext fun R ↦ (integral_indicator measurableSet_ball).symm
    rw [hrew]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ ‖TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖y‖‖)
      (Eventually.of_forall fun R ↦ hint.aestronglyMeasurable.indicator measurableSet_ball)
      (Eventually.of_forall fun R ↦ .of_forall fun y ↦ norm_indicator_le_norm_self _ y)
      hint.norm (.of_forall fun y ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop ‖y‖] with R hR
    rw [indicator_of_mem (by simpa [mem_ball] using hR)]
  have h3_le : (3 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hd
  have hB_half := tendsto_integral_heatHelmholtzBoundary_mul_rpow_atTop hd (β := 1 / 2)
    (by linarith) hx
  have hrem_zero : Tendsto
      (fun R : ℝ ↦ ∫ s in Ioo (0 : ℝ) u, Real.exp (-(u - s)) • heatHelmholtzBoundary x R s)
      atTop (𝓝 0) := by
    have hdom := hB_half.2.const_mul (u ^ (1 / 2 : ℝ)); rw [mul_zero] at hdom
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max 2 (2 * ‖x‖))] with R hR
    have hint_R : IntegrableOn (fun s : ℝ ↦ u ^ (1 / 2 : ℝ) *
        (‖heatHelmholtzBoundary x R s‖ * s ^ ((1 / 2 : ℝ) - 1))) (Ioi 0) volume :=
      (hB_half.1 R hR).const_mul (u ^ (1 / 2 : ℝ))
    calc ‖∫ s in Ioo (0 : ℝ) u, Real.exp (-(u - s)) • heatHelmholtzBoundary x R s‖
        ≤ ∫ s in Ioo (0 : ℝ) u, u ^ (1 / 2 : ℝ) *
            (‖heatHelmholtzBoundary x R s‖ * s ^ ((1 / 2 : ℝ) - 1)) := by
          refine norm_integral_le_of_norm_le (IntegrableOn.mono_set hint_R Ioo_subset_Ioi_self)
            (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦ ?_)
          have hexp_le : Real.exp (-(u - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
          have hu_s : 1 ≤ u ^ (1 / 2 : ℝ) * s ^ ((1 / 2 : ℝ) - 1) := by
            rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hs.1.le,
              ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hs.1 _)]
            exact Real.rpow_le_rpow hs.1.le hs.2.le (by norm_num)
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          calc Real.exp (-(u - s)) * ‖heatHelmholtzBoundary x R s‖
              ≤ ‖heatHelmholtzBoundary x R s‖ := mul_le_of_le_one_left (norm_nonneg _) hexp_le
            _ ≤ (u ^ (1 / 2 : ℝ) * s ^ ((1 / 2 : ℝ) - 1)) * ‖heatHelmholtzBoundary x R s‖ :=
                le_mul_of_one_le_left (norm_nonneg _) hu_s
            _ = _ := by ring
      _ ≤ ∫ s in Ioi (0 : ℝ), u ^ (1 / 2 : ℝ) *
            (‖heatHelmholtzBoundary x R s‖ * s ^ ((1 / 2 : ℝ) - 1)) := by
          refine setIntegral_mono_set hint_R ?_ (Eventually.of_forall Ioo_subset_Ioi_self)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs.le _))
      _ = u ^ (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ),
            ‖heatHelmholtzBoundary x R s‖ * s ^ ((1 / 2 : ℝ) - 1) := integral_const_mul _ _
  have hRHS : Tendsto
      (fun R : ℝ ↦ Real.exp (-u) • helmholtzRadialProfile d ‖x‖ -
        (∫ v in Ioo (0 : ℝ) u, ((Real.exp (-(u - v)) * TauCeti.heatKernel v x : ℝ) : ℂ)) +
        ∫ s in Ioo (0 : ℝ) u, Real.exp (-(u - s)) • heatHelmholtzBoundary x R s)
      atTop (𝓝 (Real.exp (-u) • helmholtzRadialProfile d ‖x‖ -
        ∫ v in Ioo (0 : ℝ) u, ((Real.exp (-(u - v)) * TauCeti.heatKernel v x : ℝ) : ℂ))) := by
    simpa using tendsto_const_nhds.add hrem_zero
  refine tendsto_nhds_unique hLHS (hRHS.congr' ?_)
  filter_upwards [eventually_gt_atTop ‖x‖] with R hxR
  exact (integral_ball_heatKernel_smul_helmholtzRadialProfile hd hu hx hxR).symm

/-- Integrability and `v ^ (t - 1)` upper bound for `w ↦ (v + w) ^ (t - 1) * exp (-w)` (`t < 1`). -/
private lemma integrableOn_add_rpow_mul_exp_Ioi {t v : ℝ} (ht1 : t < 1) (hv : 0 < v) :
    IntegrableOn (fun w : ℝ ↦ (v + w) ^ (t - 1) * Real.exp (-w)) (Ioi 0) volume ∧
      0 ≤ ∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w) ∧
      ∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w) ≤ v ^ (t - 1) := by
  have hexp_int : IntegrableOn (fun w : ℝ ↦ Real.exp (-w)) (Ioi (0 : ℝ)) volume := by
    simpa using Real.GammaIntegral_convergent (s := 1) one_pos
  have hvw_int : IntegrableOn (fun w : ℝ ↦ (v + w) ^ (t - 1) * Real.exp (-w)) (Ioi 0) volume := by
    have hc : ContinuousOn (fun w : ℝ ↦ (v + w) ^ (t - 1) * Real.exp (-w)) (Ioi 0) :=
      fun w (hw : 0 < w) ↦
        (((continuousAt_const.add continuousAt_id).rpow continuousAt_const
          (Or.inl (show v + w ≠ 0 by linarith))).mul
          (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
    refine (hexp_int.const_mul (v ^ (t - 1))).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hv (by linarith) (by linarith)) (Real.exp_pos _).le
  have hnn : 0 ≤ ∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w) :=
    setIntegral_nonneg measurableSet_Ioi fun w (hw : 0 < w) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  have h1 : ∫ w in Ioi (0 : ℝ), Real.exp (-w) = 1 := by
    simpa [Real.Gamma_one] using (Real.Gamma_eq_integral one_pos).symm
  refine ⟨hvw_int, hnn, ?_⟩
  calc ∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w)
      ≤ ∫ w in Ioi (0 : ℝ), v ^ (t - 1) * Real.exp (-w) :=
        setIntegral_mono_on hvw_int (hexp_int.const_mul _) measurableSet_Ioi fun w hw ↦
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hv (by linarith [mem_Ioi.mp hw]) (by linarith))
            (Real.exp_pos _).le
    _ = v ^ (t - 1) * ∫ w in Ioi (0 : ℝ), Real.exp (-w) := integral_const_mul _ _
    _ = v ^ (t - 1) := by rw [h1, mul_one]

/-- Fubini swap on `{(u, v) | 0 < v < u}` for `u ^ (t - 1) * exp (-(u - v)) • g v` (`0 < t < 1`). -/
private lemma integral_Ioi_rpow_mul_Ioo_exp {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun v : ℝ ↦ ‖g v‖ * v ^ (t - 1)) (Ioi 0) volume) :
    IntegrableOn (fun u : ℝ ↦ ((u ^ (t - 1) : ℝ) : ℂ) * ∫ v in Ioo (0 : ℝ) u,
        Real.exp (-(u - v)) • g v) (Ioi 0) volume ∧
      ∫ u in Ioi (0 : ℝ), ((u ^ (t - 1) : ℝ) : ℂ) *
          (∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) • g v) =
        ∫ v in Ioi (0 : ℝ), (∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w)) • g v ∧
      ‖∫ u in Ioi (0 : ℝ), ((u ^ (t - 1) : ℝ) : ℂ) *
          (∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) • g v)‖ ≤
        ∫ v in Ioi (0 : ℝ), ‖g v‖ * v ^ (t - 1) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let Φ : ℝ × ℝ → ℂ := S.indicator fun p ↦ (p.1 ^ (t - 1) * Real.exp (-(p.1 - p.2))) • g p.2
  have hΦ_meas : AEStronglyMeasurable Φ (μ.prod μ) := by
    have hscal : Measurable fun p : ℝ × ℝ ↦ p.1 ^ (t - 1) * Real.exp (-(p.1 - p.2)) :=
      (measurable_fst.pow_const (t - 1)).mul (measurable_fst.sub measurable_snd).neg.exp
    exact (hscal.aestronglyMeasurable.smul hg_meas.comp_snd).indicator hS_meas
  have hshift : ∀ v > (0 : ℝ),
      IntegrableOn (fun u : ℝ ↦ u ^ (t - 1) * Real.exp (-(u - v))) (Ioi v) volume ∧
      ∫ u in Ioi v, u ^ (t - 1) * Real.exp (-(u - v)) =
        ∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w) ∧
      ∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w) ≤ v ^ (t - 1) := fun v hv ↦ by
    let sh : ℝ → ℝ := fun w ↦ v + w
    have hsh_img : sh '' Ioi (0 : ℝ) = Ioi v := by
      ext u; simp only [mem_image, mem_Ioi, sh]
      exact ⟨fun ⟨w, hw, hwu⟩ ↦ by linarith, fun hu ↦ ⟨u - v, sub_pos.mpr hu, by ring⟩⟩
    have hsh_deriv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt sh 1 (Ioi 0) w := fun w _ ↦ by
      simpa using ((hasDerivAt_id w).const_add v).hasDerivWithinAt
    have hsh_mono : MonotoneOn sh (Ioi (0 : ℝ)) := fun _ _ _ _ hle ↦ by dsimp [sh]; linarith
    have hvw := integrableOn_add_rpow_mul_exp_Ioi ht.2 hv
    refine ⟨?_, ?_, hvw.2.2⟩
    · rw [← hsh_img, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
        measurableSet_Ioi hsh_deriv hsh_mono]
      exact hvw.1.congr_fun (fun w _ ↦ by dsimp only [sh]; simp [show v + w - v = w by ring])
        measurableSet_Ioi
    · rw [← hsh_img, integral_image_eq_integral_deriv_smul_of_monotoneOn
        measurableSet_Ioi hsh_deriv hsh_mono]
      exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
        dsimp only [sh]; simp [show v + w - v = w by ring]
  have hΦ_int : Integrable Φ (μ.prod μ) := by
    rw [integrable_prod_iff' hΦ_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      have heq_v : (fun u : ℝ ↦ Φ (u, v)) =
          (Ioi v).indicator (fun u ↦ (u ^ (t - 1) * Real.exp (-(u - v))) • g v) := by
        ext u; by_cases huv : v < u <;> simp [Φ, S, huv]
      rw [heq_v, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_left (Ioi_subset_Ioi hv.le)]
      exact (hshift v hv).1.smul_const (g v)
    · refine hg_int.mono' hΦ_meas.prod_swap.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq_n : EqOn (fun u : ℝ ↦ ‖Φ (u, v)‖)
          ((Ioi v).indicator fun u ↦ (u ^ (t - 1) * Real.exp (-(u - v))) * ‖g v‖) (Ioi 0) :=
        fun u (hu : 0 < u) ↦ by
          by_cases huv : v < u
          · have hmem : (u, v) ∈ S := huv
            dsimp only [Φ]
            rw [indicator_of_mem hmem, indicator_of_mem (mem_Ioi.mpr huv), norm_smul,
              Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)]
          · simp [Φ, S, huv]
      calc ∫ u, ‖Φ (u, v)‖ ∂μ
          = ∫ u in Ioi (0 : ℝ), (Ioi v).indicator
              (fun u ↦ (u ^ (t - 1) * Real.exp (-(u - v))) * ‖g v‖) u :=
            setIntegral_congr_fun measurableSet_Ioi heq_n
        _ = ∫ u in Ioi v, (u ^ (t - 1) * Real.exp (-(u - v))) * ‖g v‖ := by
            rw [setIntegral_indicator measurableSet_Ioi,
              inter_eq_self_of_subset_right (Ioi_subset_Ioi hv.le)]
        _ = (∫ u in Ioi v, u ^ (t - 1) * Real.exp (-(u - v))) * ‖g v‖ := integral_mul_const _ _
        _ ≤ v ^ (t - 1) * ‖g v‖ :=
            mul_le_mul_of_nonneg_right
              ((hshift v hv).2.1.trans_le (hshift v hv).2.2) (norm_nonneg _)
        _ = ‖g v‖ * v ^ (t - 1) := mul_comm _ _
  have hu_slice : EqOn (fun u : ℝ ↦ ∫ v, Φ (u, v) ∂μ)
      (fun u : ℝ ↦ ((u ^ (t - 1) : ℝ) : ℂ) * ∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) • g v)
      (Ioi 0) := fun u _ ↦ by
    have heq : EqOn (fun v : ℝ ↦ Φ (u, v))
        ((Iio u).indicator fun v ↦ ((u ^ (t - 1) : ℝ) : ℂ) * (Real.exp (-(u - v)) • g v))
        (Ioi 0) := fun v _ ↦ by
      by_cases hvu : v < u <;> simp [Φ, S, hvu, mul_smul, Complex.real_smul]
    calc ∫ v, Φ (u, v) ∂μ
        = ∫ v in Ioi (0 : ℝ), (Iio u).indicator
            (fun v ↦ ((u ^ (t - 1) : ℝ) : ℂ) * (Real.exp (-(u - v)) • g v)) v :=
          setIntegral_congr_fun measurableSet_Ioi heq
      _ = ∫ v in Ioo (0 : ℝ) u, ((u ^ (t - 1) : ℝ) : ℂ) * (Real.exp (-(u - v)) • g v) := by
          rw [setIntegral_indicator measurableSet_Iio]; rfl
      _ = ((u ^ (t - 1) : ℝ) : ℂ) * ∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) • g v :=
          integral_const_mul _ _
  have hv_slice : ∀ v > (0 : ℝ), ∫ u, Φ (u, v) ∂μ =
      (∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w)) • g v := fun v hv ↦ by
    have heq : EqOn (fun u : ℝ ↦ Φ (u, v))
        ((Ioi v).indicator fun u ↦ (u ^ (t - 1) * Real.exp (-(u - v))) • g v) (Ioi 0) :=
      fun u _ ↦ by by_cases huv : v < u <;> simp [Φ, S, huv]
    calc ∫ u, Φ (u, v) ∂μ
        = ∫ u in Ioi (0 : ℝ), (Ioi v).indicator
            (fun u ↦ (u ^ (t - 1) * Real.exp (-(u - v))) • g v) u :=
          setIntegral_congr_fun measurableSet_Ioi heq
      _ = ∫ u in Ioi v, (u ^ (t - 1) * Real.exp (-(u - v))) • g v := by
          rw [setIntegral_indicator measurableSet_Ioi,
            inter_eq_self_of_subset_right (Ioi_subset_Ioi hv.le)]
      _ = (∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w)) • g v := by
          rw [integral_smul_const, (hshift v hv).2.1]
  have hint_u : IntegrableOn
      (fun u : ℝ ↦ ((u ^ (t - 1) : ℝ) : ℂ) * ∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) • g v)
      (Ioi 0) volume :=
    IntegrableOn.congr_fun hΦ_int.integral_prod_left hu_slice measurableSet_Ioi
  have hswap_eq : ∫ u in Ioi (0 : ℝ), ((u ^ (t - 1) : ℝ) : ℂ) *
      (∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) • g v) =
      ∫ v in Ioi (0 : ℝ), (∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w)) • g v := by
    calc ∫ u, ((u ^ (t - 1) : ℝ) : ℂ) * (∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) • g v) ∂μ
        = ∫ u, ∫ v, Φ (u, v) ∂μ ∂μ := setIntegral_congr_fun measurableSet_Ioi hu_slice.symm
      _ = ∫ v, ∫ u, Φ (u, v) ∂μ ∂μ := integral_integral_swap hΦ_int
      _ = ∫ v, (∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w)) • g v ∂μ :=
          setIntegral_congr_fun measurableSet_Ioi hv_slice
  refine ⟨hint_u, hswap_eq, ?_⟩
  rw [hswap_eq]
  refine norm_integral_le_of_norm_le hg_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  have hvw := integrableOn_add_rpow_mul_exp_Ioi ht.2 hv
  rw [norm_smul, Real.norm_of_nonneg hvw.2.1, mul_comm]
  exact mul_le_mul_of_nonneg_left hvw.2.2 (norm_nonneg _)

/-- **Improper ball Riesz limit for the outgoing Helmholtz profile** (`dim E ≥ 3`, `t ∈ (0, 1)`,
`x ≠ 0`):
`c_{d, 2t} ∫_{y ∈ ball 0 R} ψ_d ‖y‖ / ‖x - y‖ ^ (d - 2t) dy` converges as `R → ∞` to
`ψ_d ‖x‖ - Γ(t)⁻¹ ∫_{v > 0} K_v(x) (∫_{s > 0} (v + s) ^ (t - 1) e ^ (-s) ds) dv`. -/
theorem tendsto_riesz_ball_helmholtzRadialProfile
    (hd : 3 ≤ Module.finrank ℝ E) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x : E} (hx : x ≠ 0) :
    Tendsto
      (fun R : ℝ ↦ (TauCeti.rieszPotentialConst (Module.finrank ℝ E) (2 * t) : ℂ) *
        ∫ y in ball (0 : E) R, helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖ /
          ((‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) - 2 * t) : ℝ) : ℂ))
      atTop
      (𝓝 (helmholtzRadialProfile (Module.finrank ℝ E) ‖x‖ -
        (((Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x *
          ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s) : ℝ) : ℂ))) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_real : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have h2t_lt : 2 * t < (d : ℝ) := by linarith [ht.2]
  have hgam_pos : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht.1
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  -- Step 1: For every `R > 0`, rewrite the ball Riesz integral via Schwinger + Fubini.
  have hball_schwinger : ∀ R : ℝ, 0 < R →
      (TauCeti.rieszPotentialConst d (2 * t) : ℂ) * (∫ y in ball (0 : E) R,
          helmholtzRadialProfile d ‖y‖ / ((‖x - y‖ ^ ((d : ℝ) - 2 * t) : ℝ) : ℂ)) =
      (((Real.Gamma t)⁻¹ : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ), ((u ^ (t - 1) : ℝ) : ℂ) *
        ∫ y in ball (0 : E) R, TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖y‖ := by
    intro R _
    have hy_dom : IntegrableOn (fun y : E ↦ ‖helmholtzRadialProfile d ‖y‖‖ *
        (TauCeti.rieszPotentialConst d (2 * t) * ‖x - y‖ ^ (2 *
          t - (d : ℝ)))) (ball (0 : E) R) volume := by
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let r₀ : ℝ := ‖x‖ / 2
      have hr₀_pos : 0 < r₀ := by positivity
      have hloc := locallyIntegrable_helmholtzRadialProfile_norm (E := E) hd
      have hrc_pos : 0 < TauCeti.rieszPotentialConst d (2 * t) :=
        TauCeti.rieszPotentialConst_pos (by linarith [ht.1]) h2t_lt
      have hm_dom : AEStronglyMeasurable (fun y : E ↦ ‖helmholtzRadialProfile d ‖y‖‖ *
          (TauCeti.rieszPotentialConst d (2 * t) * ‖x - y‖ ^ (2 * t - (d : ℝ)))) volume :=
        hloc.aestronglyMeasurable.norm.mul ((measurable_const.mul
          ((continuous_const.sub continuous_id).norm.measurable.pow_const _)).aestronglyMeasurable)
      have hin₁ : IntegrableOn (fun y : E ↦ ‖helmholtzRadialProfile d ‖y‖‖ *
          (TauCeti.rieszPotentialConst d (2 * t) * ‖x - y‖ ^ (2 * t - (d : ℝ))))
          (ball (0 : E) R ∩ ball (0 : E) r₀) volume := by
        let C_in : ℝ := TauCeti.rieszPotentialConst d (2 * t) * r₀ ^ (2 * t - (d : ℝ))
        refine ((((hloc.integrableOn_isCompact (isCompact_closedBall (0 : E) r₀)).mono_set
          (inter_subset_right.trans ball_subset_closedBall)).norm).mul_const C_in).mono'
          hm_dom.restrict ?_
        filter_upwards [ae_restrict_mem (measurableSet_ball.inter measurableSet_ball)] with y hy
        have hy_lt : ‖y‖ < r₀ := by simpa [mem_ball] using hy.2
        have hxy_ge : r₀ ≤ ‖x - y‖ := by
          have htri := norm_sub_norm_le x y; dsimp [r₀] at hy_lt ⊢; linarith
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (mul_nonneg hrc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hr₀_pos hxy_ge (by linarith)) hrc_pos.le) (norm_nonneg _)
      obtain ⟨M₀, _, hψ_ge⟩ := exists_norm_helmholtzRadialProfile_le_of_ge hd hr₀_pos
      have hrpow_ball : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (2 * t - (d : ℝ)))
          (ball (0 : E) R) volume := by
        have hsub : ball (0 : E) R ⊆ ball x (R + ‖x‖) := fun y hy ↦ by
          rw [mem_ball, dist_eq_norm] at hy ⊢; rw [sub_zero] at hy; linarith [norm_sub_le y x]
        exact (TauCeti.integrableOn_norm_sub_rpow_ball (E := E) (mu := volume)
          (s := 2 * t - (d : ℝ)) (by linarith [ht.1]) x (R := R + ‖x‖)).mono_set hsub
      have hin₂ : IntegrableOn (fun y : E ↦ ‖helmholtzRadialProfile d ‖y‖‖ *
          (TauCeti.rieszPotentialConst d (2 * t) * ‖x - y‖ ^ (2 * t - (d : ℝ))))
          (ball (0 : E) R \ ball (0 : E) r₀) volume := by
        refine ((hrpow_ball.mono_set sdiff_subset).const_mul
          (M₀ * TauCeti.rieszPotentialConst d (2 * t))).mono' hm_dom.restrict ?_
        filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
        have hy_ge : r₀ ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball] using hy.2)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (mul_nonneg hrc_pos.le (Real.rpow_nonneg (norm_nonneg _) _))), mul_assoc M₀]
        exact mul_le_mul_of_nonneg_right (hψ_ge ‖y‖ hy_ge) (by positivity)
      exact (hin₁.union hin₂).mono_set fun y hy ↦
        by_cases (fun h : y ∈ ball (0 : E) r₀ ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩)
    let μ_y : Measure E := volume.restrict (ball (0 : E) R)
    let μ_u : Measure ℝ := volume.restrict (Ioi 0)
    let Ψ : E × ℝ → ℂ := fun p ↦
      (TauCeti.heatKernel p.2 (x - p.1) * p.2 ^ (t - 1)) • helmholtzRadialProfile d ‖p.1‖
    have hΨ_meas : AEStronglyMeasurable Ψ (μ_y.prod μ_u) := by
      have hk : Measurable fun p : E × ℝ ↦ TauCeti.heatKernel p.2 (x - p.1) * p.2 ^ (t - 1) := by
        simp only [TauCeti.heatKernel_apply]
        exact (((measurable_const.mul measurable_snd).pow_const _).mul
          ((((continuous_const.sub continuous_fst).norm.pow 2).measurable.neg.div
            (measurable_const.mul measurable_snd)).exp)).mul (measurable_snd.pow_const _)
      exact hk.aestronglyMeasurable.smul
        ((locallyIntegrable_helmholtzRadialProfile_norm (E := E)
          hd).aestronglyMeasurable.restrict.comp_fst)
    have hne_x : ∀ᵐ y ∂μ_y, y ≠ x :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))
    have hΨ_int : Integrable Ψ (μ_y.prod μ_u) := by
      rw [integrable_prod_iff hΨ_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [hne_x] with y hy
        exact ((integral_heatKernel_mul_rpow_Ioi (E := E) (β := t) (by linarith)
          (sub_ne_zero.mpr hy.symm)).1).smul_const (helmholtzRadialProfile d ‖y‖)
      · refine Integrable.congr (hy_dom.const_mul (Real.Gamma t)) ?_
        filter_upwards [hne_x] with y hy
        have hxy : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
        have heq_n : EqOn (fun u : ℝ ↦ ‖Ψ (y, u)‖)
            (fun u ↦ ‖helmholtzRadialProfile d ‖y‖‖ *
              (TauCeti.heatKernel u (x - y) * u ^ (t - 1))) (Ioi 0) := fun u (hu : 0 < u) ↦ by
          dsimp only [Ψ]
          rw [norm_smul, Real.norm_of_nonneg
            (mul_nonneg (TauCeti.heatKernel_pos hu _).le (Real.rpow_nonneg hu.le _)), mul_comm]
        change Real.Gamma t * (‖helmholtzRadialProfile d ‖y‖‖ *
            (TauCeti.rieszPotentialConst d (2 * t) * ‖x - y‖ ^ (2 * t - (d : ℝ)))) =
          ∫ u, ‖Ψ (y, u)‖ ∂μ_u
        rw [setIntegral_congr_fun measurableSet_Ioi heq_n, integral_const_mul]
        have hsch := rieszConst_mul_norm_rpow_eq_heatKernel_integral ht.1 h2t_lt hxy
        have hsch' : ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v (x - y) * v ^ (t - 1) =
            Real.Gamma t * (TauCeti.rieszPotentialConst d (2 * t) * ‖x - y‖ ^ (2 *
              t - (d : ℝ))) := by
          rw [hsch, mul_inv_cancel_left₀ hgam_pos.ne']
        rw [hsch']; ring
    have hL : (TauCeti.rieszPotentialConst d (2 * t) : ℂ) * (∫ y in ball (0 : E) R,
        helmholtzRadialProfile d ‖y‖ / ((‖x - y‖ ^ ((d : ℝ) - 2 * t) : ℝ) : ℂ)) =
        (((Real.Gamma t)⁻¹ : ℝ) : ℂ) * ∫ y, ∫ u, Ψ (y, u) ∂μ_u ∂μ_y := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (hne_x.mono fun y hy ↦ ?_)
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
      dsimp only [Ψ, μ_u]
      rw [integral_smul_const]
      have hsch := rieszConst_mul_norm_rpow_eq_heatKernel_integral ht.1 h2t_lt hxy
      have hrp : (‖x - y‖ ^ ((d : ℝ) - 2 * t))⁻¹ = ‖x - y‖ ^ (2 * t - (d : ℝ)) := by
        rw [← Real.rpow_neg hxy_pos.le, show -((d : ℝ) - 2 * t) = 2 * t - (d : ℝ) by ring]
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← hsch, div_eq_mul_inv,
        ← Complex.ofReal_inv, hrp]
      push_cast; ring
    rw [hL, integral_integral_swap hΨ_int]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [Ψ, μ_y]
    simp_rw [mul_comm (TauCeti.heatKernel u _) (u ^ (t - 1)), mul_smul, Complex.real_smul]
    exact integral_const_mul _ _
  -- Step 2: Evaluate the `u`-integral for `R ≥ max 2 (2 * ‖x‖)` via Duhamel + `R → ∞` decay.
  have hK_meas : AEStronglyMeasurable
      (fun v : ℝ ↦ (TauCeti.heatKernel v x : ℂ)) (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.measurable.comp
      (by simp only [TauCeti.heatKernel_apply]; fun_prop)).aestronglyMeasurable
  have hK_int : IntegrableOn (fun v : ℝ ↦ ‖(TauCeti.heatKernel v x : ℂ)‖ * v ^ (t - 1))
      (Ioi 0) volume :=
    (integral_heatKernel_mul_rpow_Ioi (E := E) (β := t) (by linarith) hx).1.congr_fun
      (fun v (hv : 0 < v) ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (TauCeti.heatKernel_pos hv x).le])
      measurableSet_Ioi
  have hswap_K := integral_Ioi_rpow_mul_Ioo_exp ht hK_meas hK_int
  let f₁ : ℝ → ℂ := fun u ↦ ((u ^ (t - 1) : ℝ) : ℂ) *
    (Real.exp (-u) • helmholtzRadialProfile d ‖x‖)
  let f₂ : ℝ → ℂ := fun u ↦ ((u ^ (t - 1) : ℝ) : ℂ) *
    ∫ v in Ioo (0 : ℝ) u, ((Real.exp (-(u - v)) * TauCeti.heatKernel v x : ℝ) : ℂ)
  have heq_t1 : EqOn f₁
      (fun u : ℝ ↦ (Real.exp (-u) * u ^ (t - 1)) • helmholtzRadialProfile d ‖x‖) (Ioi 0) :=
    fun u _ ↦ by dsimp only [f₁]; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
  have hterm1_int : IntegrableOn f₁ (Ioi 0) volume :=
    IntegrableOn.congr_fun
      ((Real.GammaIntegral_convergent ht.1).smul_const (helmholtzRadialProfile d ‖x‖))
      heq_t1.symm measurableSet_Ioi
  have hterm1 : (((Real.Gamma t)⁻¹ : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ), f₁ u =
      helmholtzRadialProfile d ‖x‖ := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq_t1, integral_smul_const,
      ← Real.Gamma_eq_integral ht.1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hgam_pos.ne', Complex.ofReal_one, one_mul]
  have heq_uK : EqOn f₂ (fun u : ℝ ↦ ((u ^ (t - 1) : ℝ) : ℂ) *
      ∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) • (TauCeti.heatKernel v x : ℂ)) (Ioi 0) :=
    fun u _ ↦ congrArg _ (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      simp [Complex.real_smul])
  have hterm2_int : IntegrableOn f₂ (Ioi 0) volume :=
    IntegrableOn.congr_fun hswap_K.1 heq_uK.symm measurableSet_Ioi
  have hterm2_eq : (((Real.Gamma t)⁻¹ : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ), f₂ u =
      (((Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x *
        ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s) : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq_uK, hswap_K.2.1]
    have hreal_int : IntegrableOn (fun v : ℝ ↦ TauCeti.heatKernel v x *
        ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s)) (Ioi 0) volume := by
      have hp : Measurable fun q : ℝ × ℝ ↦
          if 0 < q.1 ∧ 0 < q.2 then (q.1 + q.2) ^ (t - 1) * Real.exp (-q.2) else 0 :=
        Measurable.ite ((measurableSet_Ioi.preimage measurable_fst).inter
          (measurableSet_Ioi.preimage measurable_snd))
          (((measurable_fst.add measurable_snd).pow_const _).mul measurable_snd.neg.exp)
          measurable_const
      have hs_m : StronglyMeasurable fun v : ℝ ↦
          ∫ s in Ioi (0 : ℝ), if 0 < v ∧ 0 < s then (v + s) ^ (t - 1) * Real.exp (-s) else 0 :=
        hp.stronglyMeasurable.integral_prod_right
      have hs_meas : AEStronglyMeasurable
          (fun v : ℝ ↦ ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s))
          (volume.restrict (Ioi 0)) :=
        hs_m.aestronglyMeasurable.restrict.congr
          (ae_restrict_mem measurableSet_Ioi |>.mono fun v (hv : 0 < v) ↦
            setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ite_eq_left ⟨hv, hs⟩)
      refine (integral_heatKernel_mul_rpow_Ioi (E := E) (β := t) (by linarith) hx).1.mono'
        ((by simp only [TauCeti.heatKernel_apply]; fun_prop :
          Measurable fun v : ℝ ↦ TauCeti.heatKernel v x).aestronglyMeasurable.restrict.mul
          hs_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      have hvw := integrableOn_add_rpow_mul_exp_Ioi ht.2 hv
      rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos hv x).le hvw.2.1)]
      exact mul_le_mul_of_nonneg_left hvw.2.2 (TauCeti.heatKernel_pos hv x).le
    have hofReal : ((∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x *
        ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s) : ℝ) : ℂ) =
        ∫ v in Ioi (0 : ℝ), ((TauCeti.heatKernel v x *
          ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hreal_int).symm
    rw [Complex.ofReal_mul, hofReal]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by simp [Complex.real_smul, mul_comm]
  -- Boundary error `E_R → 0` as `R → ∞`.
  have hB_t := tendsto_integral_heatHelmholtzBoundary_mul_rpow_atTop hd (β := t)
    (by linarith [ht.2]) hx
  have hB_swap (R : ℝ) (hR : max 2 (2 * ‖x‖) ≤ R) :
      IntegrableOn (fun u : ℝ ↦ ((u ^ (t - 1) : ℝ) : ℂ) *
        ∫ s in Ioo (0 : ℝ) u, Real.exp (-(u - s)) • heatHelmholtzBoundary x R s) (Ioi 0) volume ∧
      ‖∫ u in Ioi (0 : ℝ), ((u ^ (t - 1) : ℝ) : ℂ) *
          ∫ s in Ioo (0 : ℝ) u, Real.exp (-(u - s)) • heatHelmholtzBoundary x R s‖ ≤
        ∫ s in Ioi (0 : ℝ), ‖heatHelmholtzBoundary x R s‖ * s ^ (t - 1) := by
    have hR_pos : 0 < R := lt_of_lt_of_le two_pos ((le_max_left 2 _).trans hR)
    have hB_meas : AEStronglyMeasurable (heatHelmholtzBoundary x R) (volume.restrict (Ioi 0)) :=
      (hasDerivAt_and_boundary_ball_heatKernel_helmholtz hd x hR_pos).2.2
        |>.aestronglyMeasurable measurableSet_Ioi
    have hsw := integral_Ioi_rpow_mul_Ioo_exp ht hB_meas (hB_t.1 R hR)
    exact ⟨hsw.1, hsw.2.2⟩
  let E_R : ℝ → ℂ := fun R ↦ (((Real.Gamma t)⁻¹ : ℝ) : ℂ) *
    ∫ u in Ioi (0 : ℝ), ((u ^ (t - 1) : ℝ) : ℂ) *
      ∫ s in Ioo (0 : ℝ) u, Real.exp (-(u - s)) • heatHelmholtzBoundary x R s
  have hER_zero : Tendsto E_R atTop (𝓝 0) := by
    have hdom := hB_t.2.const_mul (Real.Gamma t)⁻¹; rw [mul_zero] at hdom
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max 2 (2 * ‖x‖))] with R hR
    dsimp only [E_R]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hgam_pos).le]
    exact mul_le_mul_of_nonneg_left (hB_swap R hR).2 (inv_pos.mpr hgam_pos).le
  have hRHS : Tendsto
      (fun R : ℝ ↦ helmholtzRadialProfile d ‖x‖ -
        (((Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x *
          ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s) : ℝ) : ℂ) + E_R R)
      atTop
      (𝓝 (helmholtzRadialProfile d ‖x‖ -
        (((Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x *
          ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s) : ℝ) : ℂ))) := by
    simpa using tendsto_const_nhds.add hER_zero
  refine hRHS.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 * ‖x‖))] with R hR
  have hR2 : 2 ≤ R := (le_max_left 2 _).trans hR
  have hRx : 2 * ‖x‖ ≤ R := (le_max_right 2 _).trans hR
  have hxR : ‖x‖ < R := by linarith
  have hR_pos : 0 < R := by linarith
  rw [hball_schwinger R hR_pos]
  let f₃ : ℝ → ℂ := fun u ↦ ((u ^ (t - 1) : ℝ) : ℂ) *
    ∫ s in Ioo (0 : ℝ) u, Real.exp (-(u - s)) • heatHelmholtzBoundary x R s
  have heq_duhamel : EqOn
      (fun u : ℝ ↦ ((u ^ (t - 1) : ℝ) : ℂ) *
        ∫ y in ball (0 : E) R, TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖y‖)
      (fun u ↦ (f₁ u - f₂ u) + f₃ u) (Ioi 0) :=
    fun u (hu : 0 < u) ↦ by
      dsimp only [f₁, f₂, f₃, d]
      rw [integral_ball_heatKernel_smul_helmholtzRadialProfile hd hu hx hxR]; ring
  have h12_int : IntegrableOn (fun u : ℝ ↦ f₁ u - f₂ u) (Ioi 0) volume :=
    Integrable.sub hterm1_int hterm2_int
  have hf₃_int : IntegrableOn f₃ (Ioi 0) volume := (hB_swap R hR).1
  rw [setIntegral_congr_fun measurableSet_Ioi heq_duhamel, integral_add h12_int hf₃_int,
    integral_sub hterm1_int hterm2_int, mul_add, mul_sub, hterm1, hterm2_eq]

end HelmholtzHeatConvolution

end Distribution

end
