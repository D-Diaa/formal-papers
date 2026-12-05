module

public import PaperLib.Analysis.MetricGraph.Metric
public import PaperLib.Probability.MetricGraphSkewDiffusion.SkewHeatKernel.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Walsh Resolvent Green Kernels, Laplace Transforms, and Screened Poisson Equations

One-dimensional Gaussian Laplace transform, coordinate and point-carrier Walsh $\lambda$-resolvent
Green kernels, total resolvent mass, weighted detailed balance, raywise $C^2$ potential regularity,
outward $p$-weighted Kirchhoff vertex law, screened Poisson equations, and positive/negative
sharpness witnesses.

## Main declarations

- `ProbabilityTheory.integral_Ioi_exp_neg_mul_heatKernel1D`,
  `ProbabilityTheory.walshSpiderResolvent`,
  `ProbabilityTheory.walshSpiderResolvent_nonneg`,
  `ProbabilityTheory.walshSpiderResolvent_detailed_balance`
- `ProbabilityTheory.walshResolventKernel`, `ProbabilityTheory.walshResolventOp`,
  `ProbabilityTheory.walshResolventKernel_nonneg`,
  `ProbabilityTheory.integral_Ioi_exp_neg_mul_walshGraphDensity`,
  `ProbabilityTheory.sum_integral_Ioi_walshResolventKernel`,
  `ProbabilityTheory.walshResolventKernel_detailed_balance`
- `ProbabilityTheory.contDiffOn_walshResolventOp_rayMap`,
  `ProbabilityTheory.walshResolventOp_kirchhoff_zero`,
  `ProbabilityTheory.walshResolventOp_screened_poisson`,
  `ProbabilityTheory.walshResolventOp_screened_poisson_of_continuous`,
  `ProbabilityTheory.exists_nontrivial_walshResolventKernel_pos`,
  `ProbabilityTheory.exists_walshResolventKernel_neg`
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter PaperLib.ProbabilityTheory Set Real
open scoped Topology
open TauCeti.Real (erfc)

private noncomputable def laplaceAntideriv (θ z t : ℝ) : ℝ :=
  if 0 < t then
    (rexp (-θ * z) / (2 * θ)) * erfc (z / √(2 * t) - θ * √(t / 2)) -
    (rexp (θ * z) / (2 * θ)) * erfc (z / √(2 * t) + θ * √(t / 2))
  else 0

private lemma hasDerivAt_laplace_arg (θ z : ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun u ↦ z / √(2 * u) + s * θ * √(u / 2))
      (-(z / (2 * t * √(2 * t))) + s * θ / (2 * √(2 * t))) t := by
  have h2t : 0 < 2 * t := by positivity
  have ht2 : 0 < t / 2 := by positivity
  have hsum := (((by simpa using HasDerivAt.sqrt ((hasDerivAt_id t).const_mul 2) h2t.ne' :
    HasDerivAt (fun u ↦ √(2 * u)) (2 / (2 * √(2 * t))) t).inv (by positivity)).const_mul z).add
    ((by simpa using HasDerivAt.sqrt ((hasDerivAt_id t).div_const 2) ht2.ne' :
      HasDerivAt (fun u ↦ √(u / 2)) ((1 / 2) / (2 * √(t / 2))) t).const_mul (s * θ))
  rw [show ((fun y ↦ z * (fun u ↦ √(2 * u))⁻¹ y) + fun u ↦ s * θ * √(u / 2)) =
    fun u ↦ z / √(2 * u) + s * θ * √(u / 2) by ext u; simp [div_eq_mul_inv]] at hsum
  refine hsum.congr_deriv ?_
  have hrel : 2 * √(t / 2) = √(2 * t) := (sq_eq_sq₀ (by positivity) (by positivity)).mp
    (by rw [mul_pow, sq_sqrt ht2.le, sq_sqrt h2t.le]; ring)
  rw [sq_sqrt h2t.le, hrel]; field_simp

private lemma hasDerivAt_laplaceAntideriv {lam z : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (laplaceAntideriv (√(2 * lam)) z) (rexp (-lam * t) * heatKernel1D t z) t := by
  set θ := √(2 * lam); have hθ : 0 < θ := by positivity
  have hθ2 : θ ^ 2 = 2 * lam := sq_sqrt (by positivity)
  have hsub := (((TauCeti.Real.hasDerivAt_erfc _).comp t
    (hasDerivAt_laplace_arg θ z ht (-1))).const_mul (rexp (-θ * z) / (2 * θ))).sub
    (((TauCeti.Real.hasDerivAt_erfc _).comp t
      (hasDerivAt_laplace_arg θ z ht 1)).const_mul (rexp (θ * z) / (2 * θ)))
  refine (hsub.congr_deriv ?_).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    simp only [laplaceAntideriv, mem_Ioi.mp hu, ↓reduceIte, Pi.sub_apply, Function.comp_apply]
    ring_nf)
  rw [heatKernel1D_of_pos ht z, show 2 * π * t = π * (2 * t) by ring, sqrt_mul pi_pos.le]
  have hprod : √(2 * t) * √(t / 2) = t := by
    rw [← sqrt_mul (by positivity), show 2 * t * (t / 2) = t ^ 2 by ring, sqrt_sq ht.le]
  have hexp : ∀ s : ℝ, s ^ 2 = 1 →
      rexp (s * θ * z) * rexp (-(z / √(2 * t) + s * θ * √(t / 2)) ^ 2) =
        rexp (-lam * t) * rexp (-z ^ 2 / (2 * t)) := fun s hs2 ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have h1 : s * θ * z + -(z / √(2 * t) + s * θ * √(t / 2)) ^ 2 =
        s * θ * z - (z ^ 2 / √(2 * t) ^ 2 +
          2 * s * z * θ * ((√(2 * t) * √(t / 2)) / √(2 * t) ^ 2) +
          s ^ 2 * θ ^ 2 * √(t / 2) ^ 2) := by
      have : √(2 * t) ≠ 0 := by positivity
      field_simp; ring
    rw [h1, sq_sqrt (by positivity : 0 ≤ 2 * t), sq_sqrt (by positivity : 0 ≤ t / 2),
      hprod, hs2, hθ2]; field_simp; ring
  rw [show rexp (-θ * z) / (2 * θ) *
        (-(2 / √π * rexp (-(z / √(2 * t) + -1 * θ * √(t / 2)) ^ 2)) *
          (-(z / (2 * t * √(2 * t))) + -1 * θ / (2 * √(2 * t)))) -
      rexp (θ * z) / (2 * θ) *
        (-(2 / √π * rexp (-(z / √(2 * t) + 1 * θ * √(t / 2)) ^ 2)) *
          (-(z / (2 * t * √(2 * t))) + 1 * θ / (2 * √(2 * t)))) =
      (rexp (-1 * θ * z) * rexp (-(z / √(2 * t) + -1 * θ * √(t / 2)) ^ 2)) *
        (-(2 / √π) / (2 * θ) * (-(z / (2 * t * √(2 * t))) - θ / (2 * √(2 * t)))) +
      (rexp (1 * θ * z) * rexp (-(z / √(2 * t) + 1 * θ * √(t / 2)) ^ 2)) *
        ((2 / √π) / (2 * θ) * (-(z / (2 * t * √(2 * t))) + θ / (2 * √(2 * t)))) by ring_nf,
    hexp (-1) (by norm_num), hexp 1 (by norm_num)]; field_simp; ring

private lemma continuousWithinAt_laplaceAntideriv {θ z : ℝ} (hz : 0 < z) :
    ContinuousWithinAt (laplaceAntideriv θ z) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
  simp only [laplaceAntideriv, lt_irrefl, ↓reduceIte]
  have hinv : Tendsto (fun u : ℝ ↦ z / √(2 * u)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun u : ℝ ↦ (2 * u)⁻¹) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : (0 : ℝ) < 2⁻¹)).congr
        fun u ↦ by rw [mul_inv, mul_comm]
    exact ((tendsto_sqrt_atTop.comp h1).const_mul_atTop hz).congr fun u ↦ by
      dsimp only [Function.comp_apply]; rw [sqrt_inv, div_eq_mul_inv]
  have hsq0 : Tendsto (fun u : ℝ ↦ θ * √(u / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun u : ℝ ↦ θ * √(u / 2)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have he := ((TauCeti.Real.tendsto_erfc_atTop.comp
    (by simpa [sub_eq_add_neg] using hinv.atTop_add hsq0.neg :
      Tendsto (fun u : ℝ ↦ z / √(2 * u) - θ * √(u / 2)) (𝓝[>] 0) atTop)).const_mul
    (rexp (-θ * z) / (2 * θ))).sub
    ((TauCeti.Real.tendsto_erfc_atTop.comp (hinv.atTop_add hsq0)).const_mul
      (rexp (θ * z) / (2 * θ)))
  rw [mul_zero, mul_zero, sub_self] at he
  exact he.congr' (by
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); simp [laplaceAntideriv, hu])

private lemma tendsto_laplaceAntideriv_atTop {θ z : ℝ} (hθ : 0 < θ) :
    Tendsto (laplaceAntideriv θ z) atTop (𝓝 ((1 / θ) * rexp (-θ * z))) := by
  have hinv : Tendsto (fun u : ℝ ↦ z / √(2 * u)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop two_pos))
  have hsq : Tendsto (fun u : ℝ ↦ θ * √(u / 2)) atTop atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const two_pos)).const_mul_atTop hθ
  have ha1 : Tendsto (fun u : ℝ ↦ z / √(2 * u) - θ * √(u / 2)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (by simpa [sub_eq_add_neg] using hsq.atTop_add hinv.neg :
      Tendsto (fun u : ℝ ↦ θ * √(u / 2) - z / √(2 * u)) atTop atTop)).congr fun u ↦ by
      dsimp only [Function.comp_apply]; ring
  have ha2 : Tendsto (fun u : ℝ ↦ z / √(2 * u) + θ * √(u / 2)) atTop atTop := by
    simpa [add_comm] using hsq.atTop_add hinv
  have he := ((TauCeti.Real.tendsto_erfc_atBot.comp ha1).const_mul (rexp (-θ * z) / (2 * θ))).sub
    ((TauCeti.Real.tendsto_erfc_atTop.comp ha2).const_mul (rexp (θ * z) / (2 * θ)))
  rw [show (rexp (-θ * z) / (2 * θ)) * 2 - (rexp (θ * z) / (2 * θ)) * 0 =
    (1 / θ) * rexp (-θ * z) by have := hθ.ne'; field_simp; ring] at he
  exact he.congr' (by
    filter_upwards [Ioi_mem_atTop 0] with u (hu : 0 < u); simp [laplaceAntideriv, hu])

private lemma integrableOn_exp_neg_mul_heatKernel1D {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    IntegrableOn (fun t ↦ rexp (-lam * t) * heatKernel1D t z) (Ioi 0) := by
  by_cases hz0 : z = 0
  · subst hz0
    refine (integrableOn_Ioi_comp_rpow_iff'
      (fun t ↦ rexp (-lam * t) * heatKernel1D t 0) two_ne_zero).mp
      ((((integrable_exp_neg_mul_sq hlam).const_mul (√(2 * π))⁻¹).integrableOn).congr_fun
        (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi)
    have hx2 : 0 < x ^ (2 : ℝ) := by positivity
    simp only [smul_eq_mul, heatKernel1D_of_pos hx2]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_two,
      sqrt_mul (by positivity : 0 ≤ 2 * π), sqrt_sq hx.le]; simp; field_simp
  · exact (integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_laplaceAntideriv (abs_pos.mpr hz0))
      (fun _ ht ↦ hasDerivAt_laplaceAntideriv hlam ht)
      (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (heatKernel1D_nonneg t |z|))
      (tendsto_laplaceAntideriv_atTop (by positivity))).congr_fun
      (fun t _ ↦ by dsimp only; rw [heatKernel1D_abs]) measurableSet_Ioi

/-- One-dimensional Gaussian Laplace transform: for $\lambda > 0$ and all $z \in \mathbb{R}$,
$\int_0^{+\infty} e^{-\lambda t}\,\phi_t(z)\,dt =
\frac{1}{\sqrt{2\lambda}} e^{-\sqrt{2\lambda}|z|}$. -/
theorem integral_Ioi_exp_neg_mul_heatKernel1D {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    ∫ t in Ioi (0 : ℝ), rexp (-lam * t) * heatKernel1D t z =
      (1 / √(2 * lam)) * rexp (-√(2 * lam) * |z|) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [← integral_comp_rpow_Ioi_of_pos
      (g := fun t : ℝ ↦ rexp (-lam * t) * heatKernel1D t 0) zero_lt_two,
      show ∫ x in Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) •
          (rexp (-lam * x ^ (2 : ℝ)) * heatKernel1D (x ^ (2 : ℝ)) 0) =
        (2 * (√(2 * π))⁻¹) * ∫ x in Ioi (0 : ℝ), rexp (-lam * x ^ 2) by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        have hx2 : 0 < x ^ (2 : ℝ) := by positivity
        simp only [smul_eq_mul, heatKernel1D_of_pos hx2]
        rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_two,
          sqrt_mul (by positivity : 0 ≤ 2 * π), sqrt_sq hx.le]; simp; field_simp,
      integral_gaussian_Ioi lam, abs_zero, mul_zero, Real.exp_zero, mul_one]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, inv_pow, div_pow, one_div, inv_pow, sq_sqrt (by positivity),
      sq_sqrt (by positivity), sq_sqrt (by positivity)]; field_simp
  · simp_rw [← heatKernel1D_abs _ z]
    rw [integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_laplaceAntideriv (abs_pos.mpr hz0))
      (fun _ ht ↦ hasDerivAt_laplaceAntideriv hlam ht)
      (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (heatKernel1D_nonneg t |z|))
      (tendsto_laplaceAntideriv_atTop (by positivity))]; simp [laplaceAntideriv]

/-- Coordinate Walsh $\lambda$-resolvent Green kernel $R_\lambda^{(p)}(\iota_i(r), \iota_j(s))$. -/
noncomputable def walshSpiderResolvent {ι : Type*} (p : ι → ℝ) (lam : ℝ)
    (i : ι) (r : ℝ) (j : ι) (s : ℝ) : ℝ := by
  classical
  exact if 0 < lam then (1 / √(2 * lam)) *
    ((if i = j then rexp (-√(2 * lam) * |r - s|) - rexp (-√(2 * lam) * (r + s)) else 0) +
      2 * p j * rexp (-√(2 * lam) * (r + s)))
  else 0

/-- Definitional unfolding of `walshSpiderResolvent`. -/
lemma walshSpiderResolvent_def {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (lam : ℝ)
    (i : ι) (r : ℝ) (j : ι) (s : ℝ) : walshSpiderResolvent p lam i r j s =
      if 0 < lam then (1 / √(2 * lam)) *
        ((if i = j then rexp (-√(2 * lam) * |r - s|) - rexp (-√(2 * lam) * (r + s)) else 0) +
          2 * p j * rexp (-√(2 * lam) * (r + s)))
      else 0 := by simp only [walshSpiderResolvent]; split_ifs <;> rfl

/-- `walshSpiderResolvent` vanishes for nonpositive spectral parameter $\lambda \le 0$. -/
@[simp, grind =] lemma walshSpiderResolvent_of_nonpos {ι : Type*} {lam : ℝ} (hlam : lam ≤ 0)
    (p : ι → ℝ) (i : ι) (r : ℝ) (j : ι) (s : ℝ) : walshSpiderResolvent p lam i r j s = 0 := by
  classical simp [walshSpiderResolvent_def, not_lt.mpr hlam]

/-- Same-ray formula for `walshSpiderResolvent` when $\lambda > 0$. -/
@[simp, grind =] lemma walshSpiderResolvent_same_of_pos {ι : Type*} (p : ι → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (i : ι) (r s : ℝ) : walshSpiderResolvent p lam i r i s =
      (1 / √(2 * lam)) *
        (rexp (-√(2 * lam) * |r - s|) + (2 * p i - 1) * rexp (-√(2 * lam) * (r + s))) := by
  classical simp only [walshSpiderResolvent_def, hlam, ↓reduceIte]; ring

/-- Cross-ray formula for `walshSpiderResolvent` when $\lambda > 0$ and $i \ne j$. -/
@[simp, grind =] lemma walshSpiderResolvent_of_ne_of_pos {ι : Type*} (p : ι → ℝ) {lam : ℝ}
    (hlam : 0 < lam) {i j : ι} (hij : i ≠ j) (r s : ℝ) :
    walshSpiderResolvent p lam i r j s =
      (1 / √(2 * lam)) * (2 * p j * rexp (-√(2 * lam) * (r + s))) := by
  classical simp [walshSpiderResolvent_def, hlam, hij]

/-- Pointwise nonnegativity of `walshSpiderResolvent` for nonnegative weights $p$ and
$r, s \ge 0$. -/
theorem walshSpiderResolvent_nonneg {ι : Type*} {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (lam : ℝ)
    (i : ι) {r : ℝ} (hr : 0 ≤ r) (j : ι) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ walshSpiderResolvent p lam i r j s := by
  classical rw [walshSpiderResolvent_def]
  by_cases hlam : 0 < lam <;> simp only [hlam, ↓reduceIte]
  · refine mul_nonneg (by positivity) (add_nonneg ?_
      (mul_nonneg (mul_nonneg zero_le_two (hp j)) (Real.exp_pos _).le))
    split_ifs
    · rw [sub_nonneg]; apply Real.exp_le_exp.mpr
      have habs : |r - s| ≤ r + s := abs_le.mpr ⟨by linarith, by linarith⟩
      have hθ : 0 < √(2 * lam) := by positivity
      nlinarith
    · exact le_rfl
  · exact le_rfl

/-- Weighted detailed-balance symmetry for `walshSpiderResolvent`. -/
theorem walshSpiderResolvent_detailed_balance {ι : Type*} (p : ι → ℝ) (lam : ℝ)
    (i : ι) (r : ℝ) (j : ι) (s : ℝ) :
    p i * walshSpiderResolvent p lam i r j s = p j * walshSpiderResolvent p lam j s i r := by
  classical rw [walshSpiderResolvent_def, walshSpiderResolvent_def]
  by_cases hlam : 0 < lam <;> simp only [hlam, ↓reduceIte]
  · by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, abs_sub_comm, add_comm r s]
    · simp only [hij, Ne.symm hij, ↓reduceIte, add_comm r s]; ring
  · ring

private lemma integrableOn_exp_abs_mul {θ M : ℝ} (hθ : 0 < θ) (r : ℝ) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bdd : ∀ s ∈ Ici (0 : ℝ), |g s| ≤ M) :
    IntegrableOn (fun s ↦ rexp (-θ * |r - s|) * g s) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0).const_mul (max M 0 * rexp (θ * r))).mono'
    (((Continuous.aestronglyMeasurable (by fun_prop)) :
      AEStronglyMeasurable (fun s ↦ rexp (-θ * |r - s|)) _).mul hg_meas)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle2 : -θ * |r - s| ≤ θ * r + -θ * s := by
        have := le_abs_self (s - r); rw [abs_sub_comm] at this; nlinarith
      exact (mul_le_mul (Real.exp_le_exp.mpr hle2)
        ((hg_bdd s (le_of_lt hs)).trans (le_max_left M 0)) (abs_nonneg _)
        (Real.exp_pos _).le).trans_eq (by rw [Real.exp_add]; ring))

private lemma integral_Ioi_exp_abs_sub {θ : ℝ} (hθ : 0 < θ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ s in Ioi (0 : ℝ), rexp (-θ * |r - s|) = (2 - rexp (-θ * r)) / θ := by
  have hint : IntegrableOn (fun s ↦ rexp (-θ * |r - s|)) (Ioi 0) := by
    simpa using integrableOn_exp_abs_mul hθ r (M := 1) (g := fun _ ↦ 1)
      aemeasurable_const.aestronglyMeasurable (fun _ _ ↦ by norm_num)
  rw [(Ioc_union_Ioi_eq_Ioi hr).symm, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hr))]
  have h1 : ∫ s in Ioc 0 r, rexp (-θ * |r - s|) = (1 - rexp (-θ * r)) / θ := by
    rw [← intervalIntegral.integral_of_le hr, intervalIntegral.integral_congr (g := fun s ↦
        rexp (-θ * r) * rexp (θ * s)) (fun s hs ↦ by
          rw [Set.uIcc_of_le hr] at hs
          dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hs.2), ← Real.exp_add]; congr 1; ring),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ rexp (θ * s) / θ) (f' := fun s ↦ rexp (θ * s))
        (fun x _ ↦ (((hasDerivAt_id x).const_mul θ).exp.div_const θ).congr_deriv
          (by have := hθ.ne'; simp only [id_eq]; field_simp))
        (Continuous.intervalIntegrable (by fun_prop) 0 r)]
    simp only [mul_zero, Real.exp_zero]
    rw [show rexp (-θ * r) * (rexp (θ * r) / θ - 1 / θ) =
      (rexp (-θ * r) * rexp (θ * r) - rexp (-θ * r)) / θ by ring, ← Real.exp_add,
      show -θ * r + θ * r = 0 by ring, Real.exp_zero]
  have h2 : ∫ s in Ioi r, rexp (-θ * |r - s|) = 1 / θ := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s ↦ rexp (θ * r) * rexp (-θ * s))
        (fun s (hs : r < s) ↦ by
          dsimp only; rw [abs_of_neg (sub_lt_zero.mpr hs), ← Real.exp_add]; congr 1; ring),
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hθ) r]
    have := hθ.ne'
    rw [show rexp (θ * r) * (-rexp (-θ * r) / -θ) = (rexp (θ * r) * rexp (-θ * r)) / θ by
      field_simp, ← Real.exp_add, show θ * r + -θ * r = 0 by ring, Real.exp_zero]
  rw [h1, h2]; ring

private lemma resolvent_green_ray_calculus {θ M : ℝ} (hθ : 0 < θ) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_bdd : ∀ s ∈ Ici (0 : ℝ), |g s| ≤ M) :
    let F : ℝ → ℝ := fun r ↦ ∫ s in Ioi (0 : ℝ), rexp (-θ * |r - s|) * g s
    let F' : ℝ → ℝ := fun r ↦ -θ * rexp (-θ * r) * (∫ s in (0 : ℝ)..r, rexp (θ * s) * g s) +
      θ * rexp (θ * r) * (∫ s in Ioi r, rexp (-θ * s) * g s)
    ContDiffOn ℝ 2 F (Ici 0) ∧ (∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F (F' r) (Ici 0) r) ∧
      (∀ r > 0, HasDerivAt F (F' r) r) ∧
      (∀ r > 0, HasDerivAt F' (-2 * θ * g r + θ ^ 2 * F r) r) := by
  intro F F'
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    (hg_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hint_neg : IntegrableOn (fun s ↦ rexp (-θ * s) * g s) (Ioi 0) :=
    (integrableOn_exp_abs_mul hθ 0 hg_meas hg_bdd).congr_fun
      (fun s (hs : 0 < s) ↦ by dsimp only; rw [zero_sub, abs_neg, abs_of_pos hs]) measurableSet_Ioi
  set I_inf := ∫ s in Ioi (0 : ℝ), rexp (-θ * s) * g s
  let g_ext : ℝ → ℝ := fun s ↦ g (max s 0)
  have hg_ext_cont : Continuous g_ext :=
    hg_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hg_ext_eq : EqOn g_ext g (Ici 0) := fun s (hs : 0 ≤ s) ↦ by simp [g_ext, max_eq_left hs]
  let A_pos : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, rexp (θ * s) * g_ext s
  let A_neg : ℝ → ℝ := fun r ↦ I_inf - ∫ s in (0 : ℝ)..r, rexp (-θ * s) * g_ext s
  let G : ℝ → ℝ := fun r ↦ rexp (-θ * r) * A_pos r + rexp (θ * r) * A_neg r
  let G' : ℝ → ℝ := fun r ↦ -θ * rexp (-θ * r) * A_pos r + θ * rexp (θ * r) * A_neg r
  let G'' : ℝ → ℝ := fun r ↦ -2 * θ * g_ext r + θ ^ 2 * G r
  have hA_pos_eq : ∀ r ≥ 0, A_pos r = ∫ s in (0 : ℝ)..r, rexp (θ * s) * g s := fun r hr ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hr] at hs; exact congrArg (_ * ·) (hg_ext_eq hs.1)
  have hA_neg_eq : ∀ r ≥ 0, A_neg r = ∫ s in Ioi r, rexp (-θ * s) * g s := fun r hr ↦ by
    dsimp only [A_neg]
    rw [show ∫ s in (0 : ℝ)..r, rexp (-θ * s) * g_ext s =
        ∫ s in (0 : ℝ)..r, rexp (-θ * s) * g s from
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hr] at hs; exact congrArg (_ * ·) (hg_ext_eq hs.1),
      sub_eq_iff_eq_add',
      intervalIntegral.integral_interval_add_Ioi hint_neg (hint_neg.mono_set (Ioi_subset_Ioi hr))]
  have hFG : EqOn F G (Ici 0) := fun r (hr : 0 ≤ r) ↦ by
    dsimp only [F, G]; rw [hA_pos_eq r hr, hA_neg_eq r hr]
    have hint_r := integrableOn_exp_abs_mul hθ r hg_meas hg_bdd
    rw [(Ioc_union_Ioi_eq_Ioi hr).symm, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_r.mono_set Ioc_subset_Ioi_self) (hint_r.mono_set (Ioi_subset_Ioi hr))]
    congr 1
    · rw [intervalIntegral.integral_of_le hr, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2), ← mul_assoc, ← Real.exp_add]; congr 2; ring
    · rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        rw [abs_of_neg (sub_lt_zero.mpr hs), ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hF'G' : EqOn F' G' (Ici 0) := fun r (hr : 0 ≤ r) ↦ by
    dsimp only [F', G']; rw [hA_pos_eq r hr, hA_neg_eq r hr]
  have hdA_pos : ∀ r, HasDerivAt A_pos (rexp (θ * r) * g_ext r) r := fun r ↦
    ((Continuous.mul (by fun_prop) hg_ext_cont).integral_hasStrictDerivAt 0 r).hasDerivAt
  have hdA_neg : ∀ r, HasDerivAt A_neg (-(rexp (-θ * r) * g_ext r)) r := fun r ↦
    (((Continuous.mul (by fun_prop) hg_ext_cont).integral_hasStrictDerivAt
      0 r).hasDerivAt).const_sub
      I_inf
  have hdG : ∀ r, HasDerivAt G (G' r) r := fun r ↦
    (((by simpa [mul_comm] using ((hasDerivAt_id r).const_mul (-θ)).exp :
        HasDerivAt (fun x ↦ rexp (-θ * x)) (-θ * rexp (-θ * r)) r).mul (hdA_pos r)).add
      ((by simpa [mul_comm] using ((hasDerivAt_id r).const_mul θ).exp :
        HasDerivAt (fun x ↦ rexp (θ * x)) (θ * rexp (θ * r)) r).mul (hdA_neg r))).congr_deriv
      (by dsimp [G']; ring)
  have hdG' : ∀ r, HasDerivAt G' (G'' r) r := fun r ↦ by
    refine ((((((hasDerivAt_id r).const_mul (-θ)).exp.const_mul (-θ)).congr_deriv
        (by simp; ring) : HasDerivAt (fun x ↦ -θ * rexp (-θ * x)) (θ ^ 2 * rexp (-θ * r)) r).mul
        (hdA_pos r)).add
      (((((hasDerivAt_id r).const_mul θ).exp.const_mul θ).congr_deriv
        (by simp; ring) : HasDerivAt (fun x ↦ θ * rexp (θ * x)) (θ ^ 2 * rexp (θ * r)) r).mul
        (hdA_neg r))).congr_deriv ?_
    dsimp only [G'', G]; simp only [id_eq]
    rw [show θ ^ 2 * rexp (-θ * r) * A_pos r + -θ * rexp (-θ * r) * (rexp (θ * r) * g_ext r) +
        (θ ^ 2 * rexp (θ * r) * A_neg r + θ * rexp (θ * r) * -(rexp (-θ * r) * g_ext r)) =
      -2 * θ * (rexp (-θ * r) * rexp (θ * r)) * g_ext r +
        θ ^ 2 * (rexp (-θ * r) * A_pos r + rexp (θ * r) * A_neg r) by ring,
      ← Real.exp_add, show -θ * r + θ * r = 0 by ring, Real.exp_zero]; ring
  have hG_c2 : ContDiff ℝ 2 G :=
    (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mpr ⟨fun r ↦ (hdG r).differentiableAt, by simp,
      (funext fun r ↦ (hdG r).deriv) ▸ contDiff_one_iff_deriv.mpr
        ⟨fun r ↦ (hdG' r).differentiableAt, (funext fun r ↦ (hdG' r).deriv) ▸
          (continuous_const.mul hg_ext_cont).add (continuous_const.mul
            (Differentiable.continuous fun r ↦ (hdG r).differentiableAt))⟩⟩
  exact ⟨hG_c2.contDiffOn.congr hFG,
    fun r hr ↦ by rw [hF'G' hr]; exact (hdG r).hasDerivWithinAt.congr hFG (hFG hr),
    fun r hr ↦ by
      rw [hF'G' hr.le]
      exact (hdG r).congr_of_eventuallyEq (eventuallyEq_of_mem (Ici_mem_nhds hr) hFG),
    fun r hr ↦ by
      rw [show -2 * θ * g r + θ ^ 2 * F r = G'' r by
        dsimp only [G'']; rw [hg_ext_eq hr.le, hFG hr.le]]
      exact (hdG' r).congr_of_eventuallyEq (eventuallyEq_of_mem (Ici_mem_nhds hr) hF'G')⟩

section StarGraphResolvent

variable {V BEdge ι : Type*} [IsEmpty BEdge]

/-- Walsh $\lambda$-resolvent Green kernel $R_\lambda^{(p)}(x, y)$ on `G.Point`. -/
noncomputable def walshResolventKernel (G : MetricGraph V BEdge ι) (p : ι → ℝ) (lam : ℝ)
    (x y : G.Point) : ℝ := match y with
  | .vertex _ => 0 | .edge e _ => (IsEmpty.false e).elim
  | .ray j s => match x with
    | .vertex _ => if 0 < lam then (1 / √(2 * lam)) * (2 * p j * rexp (-√(2 * lam) * s.1)) else 0
    | .edge e _ => (IsEmpty.false e).elim
    | .ray i r => walshSpiderResolvent p lam i r.1 j s.1

/-- Casewise unfolding of `walshResolventKernel`. -/
lemma walshResolventKernel_def (G : MetricGraph V BEdge ι) (p : ι → ℝ) (lam : ℝ) (x y : G.Point) :
    walshResolventKernel G p lam x y = match y with
      | .vertex _ => 0 | .edge e _ => (IsEmpty.false e).elim
      | .ray j s => match x with
        | .vertex _ =>
          if 0 < lam then (1 / √(2 * lam)) * (2 * p j * rexp (-√(2 * lam) * s.1)) else 0
        | .edge e _ => (IsEmpty.false e).elim
        | .ray i r => walshSpiderResolvent p lam i r.1 j s.1 := rfl

/-- `walshResolventKernel` vanishes when the target point is a vertex. -/
@[simp, grind =] lemma walshResolventKernel_vertex_right (G : MetricGraph V BEdge ι) (p : ι → ℝ)
    (lam : ℝ) (x : G.Point) (v : V) : walshResolventKernel G p lam x (.vertex v) = 0 := rfl

/-- `walshResolventKernel` vanishes for nonpositive spectral parameter $\lambda \le 0$. -/
@[simp, grind =] lemma walshResolventKernel_of_nonpos (G : MetricGraph V BEdge ι) (p : ι → ℝ)
    {lam : ℝ} (hlam : lam ≤ 0) (x y : G.Point) : walshResolventKernel G p lam x y = 0 := by
  rw [walshResolventKernel_def]
  cases y with
  | vertex _ => rfl | edge e _ => exact (IsEmpty.false e).elim
  | ray j s => cases x with
    | vertex _ => simp [not_lt.mpr hlam]
    | edge e _ => exact (IsEmpty.false e).elim
    | ray i r => exact walshSpiderResolvent_of_nonpos hlam p i r.1 j s.1

/-- Evaluation of `walshResolventKernel` on ray coordinates with $r \ge 0$ and $s > 0$. -/
@[simp, grind =] lemma walshResolventKernel_rayMap_of_pos (G : MetricGraph V BEdge ι) (p : ι → ℝ)
    (lam : ℝ) (i : ι) {r : ℝ} (hr : 0 ≤ r) (j : ι) {s : ℝ} (hs : 0 < s) :
    walshResolventKernel G p lam (G.rayMap i r) (G.rayMap j s) =
      walshSpiderResolvent p lam i r j s := by
  classical
  rw [G.rayMap_of_pos j hs]; rcases eq_or_lt_of_le hr with rfl | h
  · rw [G.rayMap_zero, walshResolventKernel_def, walshSpiderResolvent_def]; simp [abs_of_pos hs]
  · rw [G.rayMap_of_pos i h]; rfl

/-- Walsh $\lambda$-resolvent potential operator $(U_\lambda^{(p)} f)(x)$ on `G.Point`. -/
noncomputable def walshResolventOp [Fintype ι] (G : MetricGraph V BEdge ι) (p : ι → ℝ) (lam : ℝ)
    (f : G.Point → ℝ) (x : G.Point) : ℝ :=
  ∑ j : ι, ∫ s in Ioi (0 : ℝ), walshResolventKernel G p lam x (G.rayMap j s) * f (G.rayMap j s)

/-- Functional unfolding of `walshResolventOp`. -/
lemma walshResolventOp_def [Fintype ι] (G : MetricGraph V BEdge ι) (p : ι → ℝ) (lam : ℝ)
    (f : G.Point → ℝ) : walshResolventOp G p lam f = fun x ↦
      ∑ j : ι, ∫ s in Ioi (0 : ℝ),
        walshResolventKernel G p lam x (G.rayMap j s) * f (G.rayMap j s) := rfl

/-- Pointwise evaluation of `walshResolventOp`. -/
@[simp, grind =] lemma walshResolventOp_apply [Fintype ι] (G : MetricGraph V BEdge ι) (p : ι → ℝ)
    (lam : ℝ) (f : G.Point → ℝ) (x : G.Point) : walshResolventOp G p lam f x =
      ∑ j : ι, ∫ s in Ioi (0 : ℝ),
        walshResolventKernel G p lam x (G.rayMap j s) * f (G.rayMap j s) := rfl

/-- Pointwise nonnegativity of `walshResolventKernel` for nonnegative weights $p$. -/
theorem walshResolventKernel_nonneg (G : MetricGraph V BEdge ι) {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    (lam : ℝ) (x y : G.Point) : 0 ≤ walshResolventKernel G p lam x y := by
  rw [walshResolventKernel_def]
  cases y with
  | vertex _ => exact le_rfl | edge e _ => exact (IsEmpty.false e).elim
  | ray j s => cases x with
    | vertex _ =>
      by_cases hlam : 0 < lam <;> simp only [hlam, ↓reduceIte]
      · exact mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg zero_le_two (hp j)) (Real.exp_pos _).le)
      · exact le_rfl
    | edge e _ => exact (IsEmpty.false e).elim
    | ray i r => exact walshSpiderResolvent_nonneg hp lam i r.2.le j s.2.le

/-- Laplace transform identity $\int_0^{+\infty} e^{-\lambda t}\,q_t^{(p)}(x, y)\,dt =
R_\lambda^{(p)}(x, y)$ on `G.Point` for $\lambda > 0$. -/
theorem integral_Ioi_exp_neg_mul_walshGraphDensity [Unique V] (G : MetricGraph V BEdge ι)
    (p : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (x y : G.Point) :
    ∫ t in Ioi (0 : ℝ), rexp (-lam * t) * walshGraphDensity G p t x y =
      walshResolventKernel G p lam x y := by
  classical cases y with
  | vertex _ => simp | edge e _ => exact (IsEmpty.false e).elim
  | ray j s =>
    have hray : ∀ (i : ι) {r : ℝ}, 0 ≤ r →
        ∫ t in Ioi (0 : ℝ), rexp (-lam * t) * walshGraphDensity G p t (G.rayMap i r) (.ray j s) =
          walshResolventKernel G p lam (G.rayMap i r) (.ray j s) := fun i {r} hr ↦ by
      rw [← G.rayMap_coe_Ioi j s]
      have hint_sub := integrableOn_exp_neg_mul_heatKernel1D hlam (r - s.1)
      have hint_add := integrableOn_exp_neg_mul_heatKernel1D hlam (r + s.1)
      have hpos_rs : 0 ≤ r + s.1 := add_nonneg hr s.2.le
      rw [walshResolventKernel_rayMap_of_pos G p lam i hr j s.2, walshSpiderResolvent_def]
      simp only [hlam, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have hd_int : IntegrableOn (fun t ↦ rexp (-lam * t) * heatKernel1D t (r - s.1) -
            rexp (-lam * t) * heatKernel1D t (r + s.1)) (Ioi 0) := hint_sub.sub hint_add
        rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦
            (rexp (-lam * t) * heatKernel1D t (r - s.1) -
              rexp (-lam * t) * heatKernel1D t (r + s.1)) +
              (2 * p i) * (rexp (-lam * t) * heatKernel1D t (r + s.1))) (fun t _ ↦ by
            dsimp only; rw [walshGraphDensity_rayMap_of_pos G p t i hr i s.2,
              walshSpiderDensity_same]; ring),
          integral_add hd_int (hint_add.const_mul (2 * p i)), integral_sub hint_sub hint_add,
          integral_const_mul, integral_Ioi_exp_neg_mul_heatKernel1D hlam (r - s.1),
          integral_Ioi_exp_neg_mul_heatKernel1D hlam (r + s.1), abs_of_nonneg hpos_rs]; ring
      · simp only [hij, ↓reduceIte, zero_add]
        rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦
            (2 * p j) * (rexp (-lam * t) * heatKernel1D t (r + s.1))) (fun t _ ↦ by
            dsimp only; rw [walshGraphDensity_rayMap_of_pos G p t i hr j s.2,
              walshSpiderDensity_of_ne p t hij]; ring),
          integral_const_mul, integral_Ioi_exp_neg_mul_heatKernel1D hlam (r + s.1),
          abs_of_nonneg hpos_rs]; ring
    cases x with
    | vertex v =>
      rw [show MetricGraph.Point.vertex v = G.rayMap j 0 by
        rw [G.rayMap_zero, Unique.eq_default v, Unique.eq_default (G.rayOrigin j)]]
      exact hray j le_rfl
    | edge e _ => exact (IsEmpty.false e).elim
    | ray i r => rw [← G.rayMap_coe_Ioi i r]; exact hray i r.2.le

private lemma walshResolventOp_rayMap_decomp [Fintype ι] (G : MetricGraph V BEdge ι) (p : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {f : G.Point → ℝ} {M : ℝ}
    (hf_cont : ∀ j : ι, ContinuousOn (fun s ↦ f (G.rayMap j s)) (Ici 0))
    (hf_bdd : ∀ j : ι, ∀ s ∈ Ici (0 : ℝ), |f (G.rayMap j s)| ≤ M) (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    let θ := √(2 * lam)
    walshResolventOp G p lam f (G.rayMap i r) =
      (1 / θ) * (∫ s in Ioi (0 : ℝ), rexp (-θ * |r - s|) * f (G.rayMap i s)) +
      (rexp (-θ * r) / θ) *
        (-(∫ s in Ioi (0 : ℝ), rexp (-θ * s) * f (G.rayMap i s)) +
          ∑ j : ι, 2 * p j * ∫ s in Ioi (0 : ℝ), rexp (-θ * s) * f (G.rayMap j s)) := by
  intro θ; classical
  have hθ : 0 < θ := by positivity
  have hmeas : ∀ j, AEStronglyMeasurable (fun s ↦ f (G.rayMap j s)) (volume.restrict (Ioi 0)) :=
    fun j ↦ ((hf_cont j).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hint_exp : ∀ j : ι, IntegrableOn (fun s ↦ rexp (-θ * s) * f (G.rayMap j s)) (Ioi 0) :=
    fun j ↦ (integrableOn_exp_abs_mul hθ 0 (hmeas j) (hf_bdd j)).congr_fun
      (fun s (hs : 0 < s) ↦ by dsimp only; rw [zero_sub, abs_neg, abs_of_pos hs]) measurableSet_Ioi
  have hint_abs := integrableOn_exp_abs_mul hθ r (hmeas i) (hf_bdd i)
  have hint_sum_r : ∀ j : ι,
      IntegrableOn (fun s ↦ rexp (-θ * (r + s)) * f (G.rayMap j s)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), rexp (-θ * (r + s)) * f (G.rayMap j s) =
        rexp (-θ * r) * ∫ s in Ioi (0 : ℝ), rexp (-θ * s) * f (G.rayMap j s) := fun j ↦ by
    rw [show (fun s ↦ rexp (-θ * (r + s)) * f (G.rayMap j s)) =
      fun s ↦ rexp (-θ * r) * (rexp (-θ * s) * f (G.rayMap j s)) by
      ext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
    exact ⟨(hint_exp j).const_mul _, integral_const_mul _ _⟩
  rw [walshResolventOp_apply]
  have hj_term : ∀ j : ι,
      ∫ s in Ioi (0 : ℝ), walshResolventKernel G p lam (G.rayMap i r) (G.rayMap j s) *
        f (G.rayMap j s) =
      (if i = j then (1 / θ) * (∫ s in Ioi (0 : ℝ), rexp (-θ * |r - s|) * f (G.rayMap i s)) -
        (rexp (-θ * r) / θ) * (∫ s in Ioi (0 : ℝ), rexp (-θ * s) * f (G.rayMap i s)) else 0) +
      (rexp (-θ * r) / θ) * (2 * p j * ∫ s in Ioi (0 : ℝ), rexp (-θ * s) * f (G.rayMap j s)) :=
      fun j ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s ↦ (1 / θ) *
        (((if i = j then rexp (-θ * |r - s|) * f (G.rayMap j s) -
          rexp (-θ * (r + s)) * f (G.rayMap j s) else 0) +
          (2 * p j) * (rexp (-θ * (r + s)) * f (G.rayMap j s))))) (fun s hs ↦ by
        dsimp only; rw [walshResolventKernel_rayMap_of_pos G p lam i hr j hs,
          walshSpiderResolvent_def]; simp only [hlam, ↓reduceIte]; split_ifs <;> ring),
      integral_const_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have h1 : IntegrableOn (fun s ↦ rexp (-θ * |r - s|) * f (G.rayMap i s) -
          rexp (-θ * (r + s)) * f (G.rayMap i s)) (Ioi 0) := hint_abs.sub (hint_sum_r i).1
      have h2 : IntegrableOn (fun s ↦ (2 * p i) * (rexp (-θ * (r + s)) * f (G.rayMap i s)))
          (Ioi 0) := ((hint_sum_r i).1).const_mul (2 * p i)
      rw [integral_add h1 h2, integral_sub hint_abs (hint_sum_r i).1,
        integral_const_mul, (hint_sum_r i).2]; ring
    · simp only [hij, ↓reduceIte, zero_add]; rw [integral_const_mul, (hint_sum_r j).2]; ring
  simp_rw [hj_term]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]; ring

/-- Total resolvent mass $\sum_{j \in \iota} \int_0^{+\infty} R_\lambda^{(p)}(x, \iota_j(s))\,ds =
\frac{1}{\lambda}$ when $\sum_{j \in \iota} p_j = 1$ and $\lambda > 0$. -/
theorem sum_integral_Ioi_walshResolventKernel [Unique V] [Fintype ι] (G : MetricGraph V BEdge ι)
    {p : ι → ℝ} (hp_sum : ∑ j : ι, p j = 1) {lam : ℝ} (hlam : 0 < lam) (x : G.Point) :
    ∑ j : ι, ∫ s in Ioi (0 : ℝ), walshResolventKernel G p lam x (G.rayMap j s) = 1 / lam := by
  set θ := √(2 * lam); have hθ : 0 < θ := by positivity
  have hθ2 : θ ^ 2 = 2 * lam := sq_sqrt (by positivity)
  have hray : ∀ (i : ι) {r : ℝ}, 0 ≤ r →
      ∑ j : ι, ∫ s in Ioi (0 : ℝ), walshResolventKernel G p lam (G.rayMap i r) (G.rayMap j s) =
        1 / lam := fun i {r} hr ↦ by
    have hd := walshResolventOp_rayMap_decomp G p hlam (f := fun _ ↦ 1) (M := 1)
      (fun _ ↦ continuousOn_const) (fun _ _ _ ↦ by simp) i hr
    simp only [walshResolventOp_apply, mul_one] at hd
    rw [hd, integral_Ioi_exp_abs_sub hθ hr, integral_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0]
    have hsum_p : (∑ x : ι, 2 * p x * (-rexp (-√(2 * lam) * 0) / -√(2 * lam))) =
        2 * (-1 / -θ) := by
      simp only [mul_zero, Real.exp_zero]
      rw [show (∑ x : ι, 2 * p x * (-1 / -√(2 * lam))) =
        2 * (∑ x : ι, p x) * (-1 / -θ) by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; rfl, hp_sum, mul_one]
    rw [hsum_p]; simp only [mul_zero, Real.exp_zero]
    have := hθ.ne'; have := hlam.ne'
    rw [show 1 / √(2 * lam) * ((2 - rexp (-θ * r)) / θ) +
          rexp (-√(2 * lam) * r) / √(2 * lam) * (-(-1 / -√(2 * lam)) + 2 * (-1 / -θ)) =
        2 / θ ^ 2 by
      change 1 / θ * ((2 - rexp (-θ * r)) / θ) +
        rexp (-θ * r) / θ * (-(-1 / -θ) + 2 * (-1 / -θ)) = 2 / θ ^ 2
      field_simp; ring, hθ2]
    field_simp
  cases x with
  | vertex v =>
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      rw [show MetricGraph.Point.vertex v = G.rayMap i₀ 0 by
        rw [G.rayMap_zero, Unique.eq_default v, Unique.eq_default (G.rayOrigin i₀)]]
      exact hray i₀ le_rfl
    · rw [not_nonempty_iff] at hι; simp at hp_sum
  | edge e _ => exact (IsEmpty.false e).elim
  | ray i r => rw [← G.rayMap_coe_Ioi i r]; exact hray i r.2.le

/-- Weighted detailed-balance symmetry for `walshResolventKernel` along open rays. -/
theorem walshResolventKernel_detailed_balance (G : MetricGraph V BEdge ι) (p : ι → ℝ) (lam : ℝ)
    (i : ι) {r : ℝ} (hr : 0 < r) (j : ι) {s : ℝ} (hs : 0 < s) :
    p i * walshResolventKernel G p lam (G.rayMap i r) (G.rayMap j s) =
      p j * walshResolventKernel G p lam (G.rayMap j s) (G.rayMap i r) := by
  rw [walshResolventKernel_rayMap_of_pos G p lam i hr.le j hs,
    walshResolventKernel_rayMap_of_pos G p lam j hs.le i hr]
  exact walshSpiderResolvent_detailed_balance p lam i r j s

/-- Along every closed ray $[0, +\infty)$, $r \mapsto (U_\lambda^{(p)} f)(\iota_i(r))$ is $C^2$. -/
theorem contDiffOn_walshResolventOp_rayMap [Fintype ι] (G : MetricGraph V BEdge ι) (p : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {f : G.Point → ℝ} {M : ℝ}
    (hf_cont : ∀ j : ι, ContinuousOn (fun s ↦ f (G.rayMap j s)) (Ici 0))
    (hf_bdd : ∀ j : ι, ∀ s ∈ Ici (0 : ℝ), |f (G.rayMap j s)| ≤ M) (i : ι) :
    ContDiffOn ℝ 2 (fun r ↦ walshResolventOp G p lam f (G.rayMap i r)) (Ici 0) := by
  set θ := √(2 * lam)
  have hcalc := resolvent_green_ray_calculus (by positivity : 0 < θ) (hf_cont i) (hf_bdd i)
  let C_rem := -(∫ s in Ioi (0 : ℝ), rexp (-θ * s) * f (G.rayMap i s)) +
    ∑ j : ι, 2 * p j * ∫ s in Ioi (0 : ℝ), rexp (-θ * s) * f (G.rayMap j s)
  have hrem : ContDiffOn ℝ 2 (fun r ↦ (rexp (-θ * r) / θ) * C_rem) (Ici 0) := by fun_prop
  exact (((contDiffOn_const (c := 1 / θ)).mul hcalc.1).add hrem).congr fun r hr ↦
    walshResolventOp_rayMap_decomp G p hlam hf_cont hf_bdd i hr

/-- The resolvent potential $U_\lambda^{(p)} f$ satisfies the $p$-weighted Kirchhoff condition
$\sum_{i \in \iota} p_i\,\partial_r|_{r = 0^+}(U_\lambda^{(p)} f)(\iota_i(r)) = 0$
($\lambda > 0$). -/
theorem walshResolventOp_kirchhoff_zero [Fintype ι] (G : MetricGraph V BEdge ι)
    {p : ι → ℝ} (hp_sum : ∑ i : ι, p i = 1) {lam : ℝ} (hlam : 0 < lam) {f : G.Point → ℝ} {M : ℝ}
    (hf_cont : ∀ j : ι, ContinuousOn (fun s ↦ f (G.rayMap j s)) (Ici 0))
    (hf_bdd : ∀ j : ι, ∀ s ∈ Ici (0 : ℝ), |f (G.rayMap j s)| ≤ M) :
    ∑ i : ι, p i * derivWithin
      (fun r ↦ walshResolventOp G p lam f (G.rayMap i r)) (Ici 0) 0 = 0 := by
  set θ := √(2 * lam); have hθ : 0 < θ := by positivity
  let J : ι → ℝ := fun j ↦ ∫ s in Ioi (0 : ℝ), rexp (-θ * s) * f (G.rayMap j s)
  have hi_deriv : ∀ i : ι,
      derivWithin (fun r ↦ walshResolventOp G p lam f (G.rayMap i r)) (Ici 0) 0 =
        2 * J i - 2 * ∑ j : ι, p j * J j := fun i ↦ by
    have hcalc := resolvent_green_ray_calculus hθ (hf_cont i) (hf_bdd i)
    let C_rem := -J i + ∑ j : ι, 2 * p j * J j; have h0 : (0 : ℝ) ∈ Ici 0 := le_rfl
    have hd_rem : HasDerivWithinAt (fun r ↦ (rexp (-θ * r) / θ) * C_rem) (-C_rem) (Ici 0) 0 :=
      (((((hasDerivAt_id (0 : ℝ)).const_mul (-θ)).exp.div_const θ).mul_const C_rem).congr_deriv
        (by have := hθ.ne'; simp only [id_eq, mul_zero, Real.exp_zero]
            field_simp)).hasDerivWithinAt
    have heq : EqOn (fun r ↦ walshResolventOp G p lam f (G.rayMap i r))
        (fun r ↦ (1 / θ) * (∫ s in Ioi (0 : ℝ), rexp (-θ * |r - s|) * f (G.rayMap i s)) +
          (rexp (-θ * r) / θ) * C_rem) (Ici 0) :=
      fun r hr ↦ walshResolventOp_rayMap_decomp G p hlam hf_cont hf_bdd i hr
    rw [((((hcalc.2.1 0 h0).const_mul (1 / θ)).add hd_rem).congr heq (heq h0)).derivWithin
      (uniqueDiffWithinAt_Ici 0)]
    have := hθ.ne'; simp only [mul_zero, Real.exp_zero, intervalIntegral.integral_same, zero_add]
    dsimp only [C_rem, J]
    rw [show (∑ j : ι, 2 * p j * ∫ s in Ioi (0 : ℝ), rexp (-θ * s) * f (G.rayMap j s)) =
      2 * ∑ j : ι, p j * ∫ s in Ioi (0 : ℝ), rexp (-θ * s) * f (G.rayMap j s) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; field_simp; ring
  simp_rw [hi_deriv, show ∀ i : ι, p i * (2 * J i - 2 * ∑ j : ι, p j * J j) =
    2 * (p i * J i) - p i * (2 * ∑ j : ι, p j * J j) from fun _ ↦ by ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]; ring

/-- Screened Poisson resolvent ODE: for $\lambda > 0$ and bounded raywise-continuous $f$,
$\lambda\,(U_\lambda^{(p)} f)(\iota_i(r)) -
\frac{1}{2}\,\frac{d^2}{dr^2}(U_\lambda^{(p)} f)(\iota_i(r)) = f(\iota_i(r))$ at all $r > 0$. -/
theorem walshResolventOp_screened_poisson [Fintype ι] (G : MetricGraph V BEdge ι) (p : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {f : G.Point → ℝ} {M : ℝ}
    (hf_cont : ∀ j : ι, ContinuousOn (fun s ↦ f (G.rayMap j s)) (Ici 0))
    (hf_bdd : ∀ j : ι, ∀ s ∈ Ici (0 : ℝ), |f (G.rayMap j s)| ≤ M)
    (i : ι) {r : ℝ} (hr : 0 < r) :
    lam * walshResolventOp G p lam f (G.rayMap i r) -
      (1 / 2) * deriv (deriv (fun x ↦ walshResolventOp G p lam f (G.rayMap i x))) r =
      f (G.rayMap i r) := by
  set θ := √(2 * lam); have hθ : 0 < θ := by positivity
  have hθ2 : θ ^ 2 = 2 * lam := sq_sqrt (by positivity)
  have hcalc := resolvent_green_ray_calculus hθ (hf_cont i) (hf_bdd i)
  let F : ℝ → ℝ := fun x ↦ ∫ s in Ioi (0 : ℝ), rexp (-θ * |x - s|) * f (G.rayMap i s)
  let F' : ℝ → ℝ := fun x ↦
    -θ * rexp (-θ * x) * (∫ s in (0 : ℝ)..x, rexp (θ * s) * f (G.rayMap i s)) +
     θ * rexp (θ * x) * (∫ s in Ioi x, rexp (-θ * s) * f (G.rayMap i s))
  let C_rem := -(∫ s in Ioi (0 : ℝ), rexp (-θ * s) * f (G.rayMap i s)) +
    ∑ j : ι, 2 * p j * ∫ s in Ioi (0 : ℝ), rexp (-θ * s) * f (G.rayMap j s)
  let R_rem : ℝ → ℝ := fun x ↦ (rexp (-θ * x) / θ) * C_rem; have hθ_ne := hθ.ne'
  have hd1_rem : ∀ x, HasDerivAt R_rem (-rexp (-θ * x) * C_rem) x := fun x ↦
    ((((hasDerivAt_id x).const_mul (-θ)).exp.div_const θ).mul_const C_rem).congr_deriv
      (by simp only [id_eq]; field_simp)
  have hd2_rem : HasDerivAt (fun x ↦ -rexp (-θ * x) * C_rem) (θ ^ 2 * R_rem r) r :=
    (((hasDerivAt_id r).const_mul (-θ)).exp.neg.mul_const C_rem).congr_deriv
      (by dsimp only [R_rem]; simp only [id_eq]; field_simp)
  have hd1_ev : (deriv fun x ↦ walshResolventOp G p lam f (G.rayMap i x)) =ᶠ[𝓝 r]
      fun x ↦ (1 / θ) * F' x + (-rexp (-θ * x) * C_rem) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact ((((hcalc.2.2.1 x hx).const_mul (1 / θ)).add (hd1_rem x)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx] with y hy
          exact walshResolventOp_rayMap_decomp G p hlam hf_cont hf_bdd i hy.le)).deriv
  rw [((((hcalc.2.2.2 r hr).const_mul (1 / θ)).add hd2_rem).congr_of_eventuallyEq hd1_ev).deriv,
    walshResolventOp_rayMap_decomp G p hlam hf_cont hf_bdd i hr.le]
  change lam * ((1 / θ) * F r + R_rem r) -
      (1 / 2) * ((1 / θ) * (-2 * θ * f (G.rayMap i r) + θ ^ 2 * F r) + θ ^ 2 * R_rem r) =
      f (G.rayMap i r)
  rw [show lam = (1 / 2) * θ ^ 2 by rw [hθ2]; ring]; field_simp; ring

/-- Metric-topology specialization of `walshResolventOp_screened_poisson` for bounded continuous
$f : G.\mathrm{Point} \to \mathbb{R}$ on a walk-preconnected star metric multigraph. -/
theorem walshResolventOp_screened_poisson_of_continuous [Fintype ι] (G : MetricGraph V BEdge ι)
    [Fact G.IsPreconnected] (p : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) {f : G.Point → ℝ} {M : ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∀ x : G.Point, |f x| ≤ M) (i : ι) {r : ℝ} (hr : 0 < r) :
    lam * walshResolventOp G p lam f (G.rayMap i r) -
      (1 / 2) * deriv (deriv (fun x ↦ walshResolventOp G p lam f (G.rayMap i x))) r =
      f (G.rayMap i r) :=
  walshResolventOp_screened_poisson G p hlam
    (fun j ↦ (hf_cont.comp (G.continuous_rayMap j)).continuousOn)
    (fun j s _ ↦ hf_bdd (G.rayMap j s)) i hr

end StarGraphResolvent

/-- Nontrivial positive witness on the `Bool`-indexed 2-ray star metric multigraph (whose point
carrier `G.Point` is `[Nontrivial]`): at $\lambda = 1$ and symmetric weights $p_b = 1/2$,
`walshResolventKernel` is strictly positive between open-ray points and integrates to $1$. -/
theorem exists_nontrivial_walshResolventKernel_pos :
    ∃ (G : MetricGraph Unit Empty Bool) (p : Bool → ℝ) (lam : ℝ),
      Nontrivial G.Point ∧ 0 < lam ∧ (∀ b, 0 < p b) ∧ ∑ b : Bool, p b = 1 ∧
      (∀ (i j : Bool) {r s : ℝ}, 0 ≤ r → 0 < s →
        0 < walshResolventKernel G p lam (G.rayMap i r) (G.rayMap j s)) ∧
      ∀ x : G.Point, ∑ j : Bool, ∫ s in Ioi (0 : ℝ),
        walshResolventKernel G p lam x (G.rayMap j s) = 1 := by
  let G : MetricGraph Unit Empty Bool :=
    MetricGraph.ofEdgeLen Empty.elim Empty.elim Empty.elim (fun e ↦ Empty.elim e) (fun _ ↦ ())
  have hnt : Nontrivial G.Point := ⟨⟨.vertex (), G.rayMap true 1, fun h ↦ by
    rw [G.rayMap_of_pos true zero_lt_one] at h; cases h⟩⟩
  refine ⟨G, fun _ ↦ 1 / 2, 1, hnt, zero_lt_one, fun _ ↦ by norm_num, by simp,
    fun i j {r s} hr hs ↦ ?_, fun x ↦ by
      simpa using sum_integral_Ioi_walshResolventKernel G (p := fun _ ↦ 1 / 2) (by simp)
        zero_lt_one x⟩
  rw [walshResolventKernel_rayMap_of_pos G _ 1 i hr j hs]
  by_cases hij : i = j
  · subst hij; rw [walshSpiderResolvent_same_of_pos _ zero_lt_one]
    have hcoeff : (2 : ℝ) * (1 / 2) - 1 = 0 := by ring
    rw [hcoeff, zero_mul, add_zero]
    positivity
  · rw [walshSpiderResolvent_of_ne_of_pos _ zero_lt_one hij]
    positivity

/-- Nontrivial negative witness on the `Bool`-indexed 2-ray star metric multigraph: when a ray
weight is negative (e.g. $p_{\mathrm{false}} = -1$), `walshResolventKernel` takes strictly negative
values across distinct rays, showing nonnegativity of $p$ is essential in
`walshResolventKernel_nonneg`. -/
theorem exists_walshResolventKernel_neg :
    ∃ (G : MetricGraph Unit Empty Bool) (p : Bool → ℝ) (lam : ℝ) (x y : G.Point),
      Nontrivial G.Point ∧ 0 < lam ∧ ∑ b : Bool, p b = 1 ∧
      walshResolventKernel G p lam x y < 0 := by
  let G : MetricGraph Unit Empty Bool :=
    MetricGraph.ofEdgeLen Empty.elim Empty.elim Empty.elim (fun e ↦ Empty.elim e) (fun _ ↦ ())
  have hnt : Nontrivial G.Point := ⟨⟨.vertex (), G.rayMap true 1, fun h ↦ by
    rw [G.rayMap_of_pos true zero_lt_one] at h; cases h⟩⟩
  let p : Bool → ℝ := fun b ↦ if b then 2 else -1
  refine ⟨G, p, 1, G.rayMap true 1, G.rayMap false 1, hnt, zero_lt_one, by simp [p]; ring, ?_⟩
  rw [walshResolventKernel_rayMap_of_pos G p 1 true zero_le_one false zero_lt_one,
    walshSpiderResolvent_of_ne_of_pos p zero_lt_one Bool.noConfusion]
  have hp_false : p false = -1 := rfl
  rw [hp_false]
  have hpos : 0 < (1 / √(2 * (1 : ℝ))) * rexp (-√(2 * (1 : ℝ)) * (1 + 1)) := by positivity
  linarith

end ProbabilityTheory
