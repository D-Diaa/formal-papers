module

public import PaperLib.Probability.JumpDirichletHeatKernel.TiltedSemigroup
import Mathlib.Analysis.Convex.Continuous

/-!
# Ground-State Nash Inequality and Brownian Diagonal Bound on Uniform-Cone Domains

This module establishes the Davies–Bañuelos diagonal bound
$p_D(s, x, x) \le C(s)\,\varphi(x)^2$ for Brownian motion ($\alpha = 2$) on any nonempty bounded
open domain $D \subseteq \mathbb{R}^d$ satisfying `HasUniformConeCondition D ε`:

1. **Ground-State Nash Inequality**: combines `groundState_ge_boundaryDist_rpow`,
   `hardy_inequality_uniformCone`, `euclidean_nash_of_gaussEnergy`, and
   `gaussEnergy_le_tiltedEnergy` via Hölder's inequality in $\mathbb{R}_{\ge 0}^\infty$.
2. **Elementary Convex Power-ODE Bound**: proves that any nonnegative, antitone, midpoint-convex
   function $v$ on $(0, \infty)$ satisfying the discrete Nash differential inequality satisfies
   $v(T) \le e^{\alpha_0 T}\,(\theta \kappa T)^{-1/\theta}$.
3. **Diagonal Bound** (`ProbabilityTheory.diag_le_sq_of_brownian_uniformCone`): derives
   $p_D(s, x, x) \le C(s)\,\varphi(x)^2$ via compact exhaustion and monotone convergence.
-/

open MeasureTheory Metric Set Filter Topology PaperLib.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

public section GroundStateNash

variable {d : ℕ}

/-! ### 3. Ground-State Nash Inequality -/

private lemma groundState_nash_inequality {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hp_gauss : p = gaussianWholeSpaceKernel (d := d))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_ne : D.Nonempty) (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) {ε : ℝ} (hcone : HasUniformConeCondition D ε)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ} (heig_pos : 0 < eig)
    (hφ_meas : Measurable φ) (hφ_cont : ContinuousOn φ D)
    (hφ_pos : ∀ x ∈ D, 0 < φ x) (hφ_bdd : ∃ M_φ > 0, ∀ x ∈ D, φ x ≤ M_φ)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D,
      ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ C_N : ℝ, 0 < C_N ∧
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable u →
      (∃ M ≥ 0, (∀ x ∈ D, 0 ≤ u x) ∧ ∀ x ∈ D, u x ≤ M) →
      tiltedEnergy pD D φ eig u ≠ ⊤ →
      (∫ x in D, u x ^ 2 * φ x ^ 2) ^ (1 + 2 / ν) ≤
        C_N * ((tiltedEnergy pD D φ eig u).toReal + (eig + 1) * ∫ x in D, u x ^ 2 * φ x ^ 2) *
          (∫ x in D, u x * φ x ^ 2) ^ (4 / ν) := by
  have hd : 1 ≤ d := hsys.1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨M_φ, hMφ_pos, hMφ_bd⟩ := hφ_bdd
  obtain ⟨C_φ, hCφ_pos, γ, hγ_pos, hφ_lb⟩ :=
    groundState_ge_boundaryDist_rpow hsys hp_gauss hD_ne hD_open hD_bdd hcone heig_pos
      hφ_meas hφ_cont hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩ hφ_eigt
  obtain ⟨C_H, hCH_pos, hHardy⟩ := hardy_inequality_uniformCone hd hD_open hD_bdd hcone
  obtain ⟨C_E, hCE_pos, hNash⟩ := euclidean_nash_of_gaussEnergy hd hD_bdd
  have hDc_ne : Dᶜ.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hD_ne
    obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall x₀
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    refine ⟨x₀ + (|R| + 1) • e0, fun hD ↦ ?_⟩
    have h1 := mem_closedBall.mp (hR hD)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mul_one] at h1
    linarith [le_abs_self R]
  let a : ℝ := 1 / (1 + γ)
  let b : ℝ := γ / (2 * (1 + γ))
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hab_one : a + 2 * b = 1 := by
    dsimp only [a, b]; field_simp [(show (1 : ℝ) + γ ≠ 0 by linarith)]
  have hγa_eq : γ * a = 2 * b := by
    dsimp only [a, b]; field_simp [(show (1 : ℝ) + γ ≠ 0 by linarith)]
  let ν : ℝ := (d : ℝ) * (1 + γ) + 2 * γ
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  let p₁ : ℝ := 1 / a
  let q₁ : ℝ := 1 / (2 * b)
  have hpq₁ : p₁.HolderConjugate q₁ := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [p₁, a]; rw [one_div_one_div]; linarith
    · dsimp only [p₁, q₁]; rw [one_div, inv_inv, one_div, inv_inv]; exact hab_one
  have hpq₂ : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hvol_pos : 0 < volume.real D := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hD_open.measure_pos volume hD_ne).ne' hD_bdd.measure_lt_top.ne
  let K_h : ℝ := C_φ ^ (-a) * C_H ^ b * volume.real D ^ b
  have hKh_pos : 0 < K_h := by dsimp only [K_h]; positivity
  let θ_inv : ℝ := (1 + 4 * b / (d : ℝ))⁻¹
  have hθinv_pos : 0 < θ_inv := by dsimp only [θ_inv]; positivity
  let C_N : ℝ := (C_E * K_h ^ (4 / (d : ℝ))) ^ θ_inv
  have hCN_pos : 0 < C_N := by dsimp only [C_N]; positivity
  refine ⟨ν, hν_pos, C_N, hCN_pos, ?_⟩
  intro u hu_meas ⟨M, hM, hu_nn, hu_le⟩ hEt_ne
  let g : EuclideanSpace ℝ (Fin d) → ℝ := D.indicator (fun x ↦ u x * φ x)
  have hg_meas : Measurable g := (hu_meas.mul hφ_meas).indicator hD_open.measurableSet
  have hg_zero : ∀ x ∉ D, g x = 0 := fun x hx ↦ Set.indicator_of_notMem hx _
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]; exact mul_nonneg (hu_nn x hx) (hφ_pos x hx).le
    · rw [Set.indicator_of_notMem hx]
  have hg_bd : ∀ x, |g x| ≤ M * M_φ := fun x ↦ by
    rw [abs_of_nonneg (hg_nn x)]
    dsimp only [g]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      exact mul_le_mul (hu_le x hx) (hMφ_bd x hx) (hφ_pos x hx).le hM
    · rw [Set.indicator_of_notMem hx]; positivity
  let I2 : ℝ := ∫ x in D, u x ^ 2 * φ x ^ 2
  let J1 : ℝ := ∫ x in D, u x * φ x ^ 2
  let I1 : ℝ := ∫ x in D, |g x|
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hJ1_nn : 0 ≤ J1 := setIntegral_nonneg hD_open.measurableSet fun x hx ↦
    mul_nonneg (hu_nn x hx) (sq_nonneg _)
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ ↦ abs_nonneg _
  have hI2_eq_g : (∫ x in D, g x ^ 2) = I2 :=
    setIntegral_congr_fun hD_open.measurableSet fun x hx ↦ by
      dsimp only [g]; rw [Set.indicator_of_mem hx, mul_pow]
  have hEg_le := gaussEnergy_le_tiltedEnergy hsys hp_gauss hD_open hD_bdd heig_pos hφ_meas
    hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩ hφ_eigt hu_meas hM hu_nn hu_le
  have hEg_ne : gaussEnergy g ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hEt_ne, ENNReal.ofReal_ne_top⟩) hEg_le
  have hEg_toReal :
      (gaussEnergy g).toReal ≤ (tiltedEnergy pD D φ eig u).toReal + eig * I2 := by
    have h1 :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hEt_ne, ENNReal.ofReal_ne_top⟩) hEg_le
    rwa [ENNReal.toReal_add hEt_ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg heig_pos.le hI2_nn)] at h1
  let E_g : ℝ := (gaussEnergy g).toReal
  have hEg_nn : 0 ≤ E_g := ENNReal.toReal_nonneg
  have hI1_holder : I1 ≤ K_h * (E_g + I2) ^ b * J1 ^ a := by
    have hpt : ∀ x ∈ D,
        ENNReal.ofReal |g x| ≤
          ENNReal.ofReal (C_φ ^ (-a)) *
            (ENNReal.ofReal (u x * φ x ^ 2) ^ a *
              ENNReal.ofReal ((g x / boundaryDist D x) ^ 2) ^ b) := by
      intro x hx
      rw [abs_of_nonneg (hg_nn x)]
      dsimp only [g]; rw [Set.indicator_of_mem hx]
      by_cases hu0 : u x = 0
      · simp [hu0]
      · have hux_pos : 0 < u x := lt_of_le_of_ne (hu_nn x hx) (Ne.symm hu0)
        have hφx_pos : 0 < φ x := hφ_pos x hx
        have hδx_pos : 0 < boundaryDist D x := boundaryDist_pos_of_isOpen hD_open hDc_ne hx
        have hreal :
            u x * φ x ≤ C_φ ^ (-a) *
              ((u x * φ x ^ 2) ^ a * ((u x * φ x / boundaryDist D x) ^ 2) ^ b) := by
          have hφ_pow : C_φ ^ a * boundaryDist D x ^ (2 * b) ≤ φ x ^ a := by
            have h1 := Real.rpow_le_rpow (by positivity) (hφ_lb x hx) ha_pos.le
            rwa [Real.mul_rpow hCφ_pos.le (Real.rpow_nonneg hδx_pos.le _),
              ← Real.rpow_mul hδx_pos.le, hγa_eq] at h1
          have hident :
              (u x * φ x ^ 2) ^ a * ((u x * φ x / boundaryDist D x) ^ 2) ^ b =
                u x * φ x * (φ x ^ a * boundaryDist D x ^ (-(2 * b))) := by
            rw [Real.mul_rpow hux_pos.le (sq_nonneg _),
              ← Real.rpow_natCast (φ x) 2, ← Real.rpow_mul hφx_pos.le,
              ← Real.rpow_natCast (u x * φ x / boundaryDist D x) 2,
              ← Real.rpow_mul (by positivity),
              Real.div_rpow (mul_nonneg hux_pos.le hφx_pos.le) hδx_pos.le,
              Real.mul_rpow hux_pos.le hφx_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg hδx_pos.le]
            have h2a : ((2 : ℕ) : ℝ) * a = a + a := by push_cast; ring
            have h2b : ((2 : ℕ) : ℝ) * b = 2 * b := by push_cast; ring
            rw [h2a, h2b, Real.rpow_add hφx_pos]
            calc u x ^ a * (φ x ^ a * φ x ^ a) *
                  (u x ^ (2 * b) * φ x ^ (2 * b) * boundaryDist D x ^ (-(2 * b)))
                = (u x ^ a * u x ^ (2 * b)) * (φ x ^ a * φ x ^ (2 * b)) *
                    (φ x ^ a * boundaryDist D x ^ (-(2 * b))) := by ring
              _ = u x ^ (a + 2 * b) * φ x ^ (a + 2 * b) *
                    (φ x ^ a * boundaryDist D x ^ (-(2 * b))) := by
                  rw [← Real.rpow_add hux_pos, ← Real.rpow_add hφx_pos]
              _ = u x * φ x * (φ x ^ a * boundaryDist D x ^ (-(2 * b))) := by
                  rw [hab_one, Real.rpow_one, Real.rpow_one]
          rw [hident]
          have hC_ge : C_φ ^ a ≤ φ x ^ a * boundaryDist D x ^ (-(2 * b)) := by
            calc C_φ ^ a = C_φ ^ a * (boundaryDist D x ^ (2 * b) *
                    boundaryDist D x ^ (-(2 * b))) := by
                  rw [← Real.rpow_add hδx_pos, add_neg_cancel, Real.rpow_zero, mul_one]
              _ = (C_φ ^ a * boundaryDist D x ^ (2 * b)) * boundaryDist D x ^ (-(2 * b)) := by
                  ring
              _ ≤ φ x ^ a * boundaryDist D x ^ (-(2 * b)) :=
                  mul_le_mul_of_nonneg_right hφ_pow (Real.rpow_nonneg hδx_pos.le _)
          calc u x * φ x = C_φ ^ (-a) * (u x * φ x * C_φ ^ a) := by
                have hinv : C_φ ^ (-a) * C_φ ^ a = 1 := by
                  rw [← Real.rpow_add hCφ_pos, neg_add_cancel, Real.rpow_zero]
                calc u x * φ x = (C_φ ^ (-a) * C_φ ^ a) * (u x * φ x) := by rw [hinv, one_mul]
                  _ = C_φ ^ (-a) * (u x * φ x * C_φ ^ a) := by ring
            _ ≤ C_φ ^ (-a) * (u x * φ x * (φ x ^ a * boundaryDist D x ^ (-(2 * b)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hC_ge (mul_nonneg hux_pos.le hφx_pos.le))
                  (Real.rpow_nonneg hCφ_pos.le _)
        calc ENNReal.ofReal (u x * φ x)
            ≤ ENNReal.ofReal (C_φ ^ (-a) *
                ((u x * φ x ^ 2) ^ a * ((u x * φ x / boundaryDist D x) ^ 2) ^ b)) :=
              ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal (C_φ ^ (-a)) *
                (ENNReal.ofReal (u x * φ x ^ 2) ^ a *
                  ENNReal.ofReal ((u x * φ x / boundaryDist D x) ^ 2) ^ b) := by
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hCφ_pos.le _),
                ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hux_pos.le (sq_nonneg _)) _),
                ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hux_pos.le (sq_nonneg _)) ha_pos.le,
                ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hb_pos.le]
    let f₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x ↦ ENNReal.ofReal (u x * φ x ^ 2) ^ a
    let f₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x ↦ ENNReal.ofReal ((g x / boundaryDist D x) ^ 2) ^ b
    have hf₁_m : AEMeasurable f₁ (volume.restrict D) :=
      ((ENNReal.measurable_ofReal.comp
        (hu_meas.mul (hφ_meas.pow_const 2))).pow_const a).aemeasurable
    have hf₂_m : AEMeasurable f₂ (volume.restrict D) :=
      ((ENNReal.measurable_ofReal.comp
        ((hg_meas.div
          (continuous_boundaryDist D).measurable).pow_const 2)).pow_const b).aemeasurable
    have hlint1 :
        ∫⁻ x in D, ENNReal.ofReal |g x| ≤
          ENNReal.ofReal (C_φ ^ (-a)) *
            ((∫⁻ x in D, f₁ x ^ p₁) ^ (1 / p₁) *
              (∫⁻ x in D, f₂ x ^ q₁) ^ (1 / q₁)) := by
      calc ∫⁻ x in D, ENNReal.ofReal |g x|
          ≤ ∫⁻ x in D, ENNReal.ofReal (C_φ ^ (-a)) * (f₁ x * f₂ x) :=
            setLIntegral_mono_ae' hD_open.measurableSet (ae_of_all _ hpt)
        _ = ENNReal.ofReal (C_φ ^ (-a)) * ∫⁻ x in D, f₁ x * f₂ x :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (C_φ ^ (-a)) *
              ((∫⁻ x in D, f₁ x ^ p₁) ^ (1 / p₁) *
                (∫⁻ x in D, f₂ x ^ q₁) ^ (1 / q₁)) :=
            mul_le_mul' le_rfl
              (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict D) hpq₁ hf₁_m hf₂_m)
    have hfac1 : (∫⁻ x in D, f₁ x ^ p₁) ^ (1 / p₁) = ENNReal.ofReal J1 ^ a := by
      have h1 : (fun x ↦ f₁ x ^ p₁) = fun x ↦ ENNReal.ofReal (u x * φ x ^ 2) := by
        ext x; dsimp only [f₁, p₁]
        rw [← ENNReal.rpow_mul, mul_one_div_cancel ha_pos.ne', ENNReal.rpow_one]
      have hJ1_int : IntegrableOn (fun x ↦ u x * φ x ^ 2) D volume :=
        integrableOn_bounded_of_isBounded hD_bdd (hu_meas.mul (hφ_meas.pow_const 2))
          (C := M * M_φ ^ 2) (fun x hx ↦ by
            rw [abs_of_nonneg (mul_nonneg (hu_nn x hx) (sq_nonneg _))]
            exact mul_le_mul (hu_le x hx) (pow_le_pow_left₀ (hφ_pos x hx).le (hMφ_bd x hx) 2)
              (sq_nonneg _) hM)
          hD_open.measurableSet
      rw [h1, show 1 / p₁ = a by dsimp only [p₁]; rw [one_div_one_div],
        ← ofReal_integral_eq_lintegral_ofReal hJ1_int
          (by filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
              exact mul_nonneg (hu_nn x hx) (sq_nonneg _))]
    have hfac2 :
        (∫⁻ x in D, f₂ x ^ q₁) ^ (1 / q₁) ≤
          (ENNReal.ofReal C_H * (gaussEnergy g + ENNReal.ofReal I2)) ^ b * volume D ^ b := by
      have h1 : (fun x ↦ f₂ x ^ q₁) =
          fun x ↦ ENNReal.ofReal ((g x / boundaryDist D x) ^ 2) ^ (1 / 2 : ℝ) * 1 := by
        ext x; dsimp only [f₂, q₁]
        rw [← ENNReal.rpow_mul, mul_one,
          show b * (1 / (2 * b)) = 1 / 2 by field_simp [hb_pos.ne']]
      have hm_half : AEMeasurable
          (fun x ↦ ENNReal.ofReal ((g x / boundaryDist D x) ^ 2) ^ (1 / 2 : ℝ))
          (volume.restrict D) :=
        ((ENNReal.measurable_ofReal.comp
          ((hg_meas.div
            (continuous_boundaryDist D).measurable).pow_const 2)).pow_const _).aemeasurable
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict D) hpq₂ hm_half
        (aemeasurable_const (b := (1 : ℝ≥0∞)))
      have hsq :
          (fun x ↦ (ENNReal.ofReal ((g x / boundaryDist D x) ^ 2) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) =
          fun x ↦ ENNReal.ofReal ((g x / boundaryDist D x) ^ 2) := by
        ext x; rw [← ENNReal.rpow_mul]; norm_num
      have hone : (∫⁻ _ in D, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
          volume D ^ (1 / 2 : ℝ) := by
        simp
      rw [hsq, hone] at hcs
      have hhardy := hHardy hg_meas hg_zero
      have hI2_int : IntegrableOn (fun x ↦ g x ^ 2) D volume :=
        integrableOn_bounded_of_isBounded hD_bdd (hg_meas.pow_const 2) (C := (M * M_φ) ^ 2)
          (fun x _ ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd x) 2)
          hD_open.measurableSet
      have hI2_enn : ∫⁻ x in D, ENNReal.ofReal (g x ^ 2) = ENNReal.ofReal I2 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hI2_int (ae_of_all _ fun _ ↦ sq_nonneg _),
          hI2_eq_g]
      rw [hI2_enn] at hhardy
      have hcs2 : (∫⁻ x in D, f₂ x ^ q₁) ≤
          (ENNReal.ofReal C_H * (gaussEnergy g + ENNReal.ofReal I2)) ^ (1 / 2 : ℝ) *
            volume D ^ (1 / 2 : ℝ) := by
        rw [h1]
        exact hcs.trans (mul_le_mul' (ENNReal.rpow_le_rpow hhardy (by positivity)) le_rfl)
      have hpow :=
        ENNReal.rpow_le_rpow hcs2 (show (0 : ℝ) ≤ 1 / q₁ by dsimp only [q₁]; positivity)
      have hq1_inv : 1 / q₁ = 2 * b := by dsimp only [q₁]; rw [one_div_one_div]
      rw [hq1_inv, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 * b) = b by ring] at hpow
      rwa [hq1_inv]
    have hI1_int : IntegrableOn (fun x ↦ |g x|) D volume :=
      integrableOn_bounded_of_isBounded hD_bdd (continuous_abs.measurable.comp hg_meas)
        (C := M * M_φ) (fun x _ ↦ by rw [abs_abs]; exact hg_bd x) hD_open.measurableSet
    have hI1_enn : ENNReal.ofReal I1 = ∫⁻ x in D, ENNReal.ofReal |g x| :=
      ofReal_integral_eq_lintegral_ofReal hI1_int (ae_of_all _ fun _ ↦ abs_nonneg _)
    have hcomb :
        ENNReal.ofReal I1 ≤
          ENNReal.ofReal (C_φ ^ (-a)) *
            (ENNReal.ofReal J1 ^ a *
              ((ENNReal.ofReal C_H * (gaussEnergy g + ENNReal.ofReal I2)) ^ b * volume D ^ b)) := by
      rw [hI1_enn]
      exact hlint1.trans (mul_le_mul' le_rfl
        (by rw [hfac1]; exact mul_le_mul' le_rfl hfac2))
    have hrhs_eq :
        ENNReal.ofReal (C_φ ^ (-a)) *
            (ENNReal.ofReal J1 ^ a *
              ((ENNReal.ofReal C_H * (gaussEnergy g + ENNReal.ofReal I2)) ^ b * volume D ^ b)) =
          ENNReal.ofReal (K_h * (E_g + I2) ^ b * J1 ^ a) := by
      have hEg_of : gaussEnergy g = ENNReal.ofReal E_g := (ENNReal.ofReal_toReal hEg_ne).symm
      have hvol_of : volume D = ENNReal.ofReal (volume.real D) := by
        rw [measureReal_def, ENNReal.ofReal_toReal hD_bdd.measure_lt_top.ne]
      rw [hEg_of, hvol_of, ← ENNReal.ofReal_add hEg_nn hI2_nn,
        ← ENNReal.ofReal_mul hCH_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hJ1_nn ha_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCH_pos.le (by linarith)) hb_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hvol_pos.le hb_pos.le,
        Real.mul_rpow hCH_pos.le (by linarith),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [K_h]; ring
    rw [hrhs_eq] at hcomb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  have hNash_g := hNash hg_meas ⟨M * M_φ, by positivity, hg_bd⟩ hg_zero hEg_ne
  rw [hI2_eq_g] at hNash_g
  have hpow_I2 :
      I2 ^ (1 + 2 / (d : ℝ)) ≤
        (C_E * K_h ^ (4 / (d : ℝ))) * (E_g + I2) ^ (1 + 4 * b / (d : ℝ)) *
          J1 ^ (4 * a / (d : ℝ)) := by
    have hI1_pow :
        I1 ^ (4 / (d : ℝ)) ≤
          K_h ^ (4 / (d : ℝ)) * (E_g + I2) ^ (4 * b / (d : ℝ)) * J1 ^ (4 * a / (d : ℝ)) := by
      have h1 := Real.rpow_le_rpow hI1_nn hI1_holder (by positivity : (0 : ℝ) ≤ 4 / (d : ℝ))
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hJ1_nn _),
        Real.mul_rpow hKh_pos.le (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul hJ1_nn,
        show b * (4 / (d : ℝ)) = 4 * b / (d : ℝ) by ring,
        show a * (4 / (d : ℝ)) = 4 * a / (d : ℝ) by ring]
    have hEg_add : E_g ≤ E_g + I2 := le_add_of_nonneg_right hI2_nn
    calc I2 ^ (1 + 2 / (d : ℝ))
        ≤ C_E * E_g * I1 ^ (4 / (d : ℝ)) := hNash_g
      _ ≤ C_E * (E_g + I2) *
            (K_h ^ (4 / (d : ℝ)) * (E_g + I2) ^ (4 * b / (d : ℝ)) * J1 ^ (4 * a / (d : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hEg_add hCE_pos.le) hI1_pow
            (Real.rpow_nonneg hI1_nn _) (by positivity)
      _ = (C_E * K_h ^ (4 / (d : ℝ))) * ((E_g + I2) * (E_g + I2) ^ (4 * b / (d : ℝ))) *
            J1 ^ (4 * a / (d : ℝ)) := by ring
      _ = (C_E * K_h ^ (4 / (d : ℝ))) * (E_g + I2) ^ (1 + 4 * b / (d : ℝ)) *
            J1 ^ (4 * a / (d : ℝ)) := by
          congr 2
          rw [Real.rpow_one_add' (by linarith) (by positivity)]
  have hexp_lhs : (1 + 2 / (d : ℝ)) * θ_inv = 1 + 2 / ν := by
    dsimp only [θ_inv, ν, b]
    have hd1 : (d : ℝ) ≠ 0 := hd_pos.ne'
    have h1g : (1 : ℝ) + γ ≠ 0 := by linarith
    have hν0 : (d : ℝ) * (1 + γ) + 2 * γ ≠ 0 := hν_pos.ne'
    field_simp [hd1, h1g, hν0]; ring
  have hexp_J1 : (4 * a / (d : ℝ)) * θ_inv = 4 / ν := by
    dsimp only [θ_inv, ν, a, b]
    have hd1 : (d : ℝ) ≠ 0 := hd_pos.ne'
    have h1g : (1 : ℝ) + γ ≠ 0 := by linarith
    have hν0 : (d : ℝ) * (1 + γ) + 2 * γ ≠ 0 := hν_pos.ne'
    field_simp [hd1, h1g, hν0]; ring
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hI2_nn _) hpow_I2 hθinv_pos.le
  rw [← Real.rpow_mul hI2_nn, hexp_lhs,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hJ1_nn _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
    ← Real.rpow_mul (by linarith),
    mul_inv_cancel₀ (by positivity : 1 + 4 * b / (d : ℝ) ≠ 0), Real.rpow_one,
    ← Real.rpow_mul hJ1_nn, hexp_J1] at hraise
  have hEt_bd : E_g + I2 ≤ (tiltedEnergy pD D φ eig u).toReal + (eig + 1) * I2 := by
    dsimp only [E_g]; linarith
  change I2 ^ (1 + 2 / ν) ≤
    C_N * ((tiltedEnergy pD D φ eig u).toReal + (eig + 1) * I2) * J1 ^ (4 / ν)
  exact hraise.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hEt_bd hCN_pos.le) (Real.rpow_nonneg hJ1_nn _))

/-! ### 4. Elementary Convex Power-ODE Bound -/

private lemma convexOn_Ioi_of_antitone_midconvex {v : ℝ → ℝ}
    (hv_anti : ∀ a > 0, ∀ b, a ≤ b → v b ≤ v a)
    (hv_mid : ∀ a > 0, ∀ b > 0, v ((a + b) / 2) ≤ (v a + v b) / 2) :
    ConvexOn ℝ (Ioi 0) v := by
  have hdyadic : ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n → ∀ a > 0, ∀ b > 0,
      let t : ℝ := (k : ℝ) / (2 : ℝ) ^ n
      v ((1 - t) * a + t * b) ≤ (1 - t) * v a + t * v b := by
    intro n
    induction n with
    | zero =>
        intro k hk a _ b _
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl <;> simp
    | succ n ih =>
        intro k hk a ha b hb t
        by_cases heven : Even k
        · obtain ⟨m, rfl⟩ := heven
          have hm : m ≤ 2 ^ n := by
            have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
            omega
          have ht_eq : t = (m : ℝ) / (2 : ℝ) ^ n := by
            dsimp only [t]; rw [pow_succ]; push_cast; ring
          rw [ht_eq]
          exact ih m hm a ha b hb
        · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp heven
          have hm1 : m + 1 ≤ 2 ^ n := by
            have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
            omega
          have hm : m ≤ 2 ^ n := Nat.le_of_succ_le hm1
          let t₁ : ℝ := (m : ℝ) / (2 : ℝ) ^ n
          let t₂ : ℝ := ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
          have ht_mid : t = (t₁ + t₂) / 2 := by
            dsimp only [t, t₁, t₂]; rw [pow_succ]; push_cast; ring
          have ht₁_01 : 0 ≤ t₁ ∧ t₁ ≤ 1 := by
            refine ⟨by dsimp only [t₁]; positivity, ?_⟩
            dsimp only [t₁]; rw [div_le_one (by positivity)]; exact_mod_cast hm
          have ht₂_01 : 0 ≤ t₂ ∧ t₂ ≤ 1 := by
            refine ⟨by dsimp only [t₂]; positivity, ?_⟩
            dsimp only [t₂]; rw [div_le_one (by positivity)]; exact_mod_cast hm1
          have hx₁_pos : 0 < (1 - t₁) * a + t₁ * b := by
            nlinarith [ht₁_01.1, ht₁_01.2, lt_min ha hb, min_le_left a b, min_le_right a b]
          have hx₂_pos : 0 < (1 - t₂) * a + t₂ * b := by
            nlinarith [ht₂_01.1, ht₂_01.2, lt_min ha hb, min_le_left a b, min_le_right a b]
          have harg : (1 - t) * a + t * b =
              (((1 - t₁) * a + t₁ * b) + ((1 - t₂) * a + t₂ * b)) / 2 := by
            rw [ht_mid]; ring
          rw [harg]
          calc v ((((1 - t₁) * a + t₁ * b) + ((1 - t₂) * a + t₂ * b)) / 2)
              ≤ (v ((1 - t₁) * a + t₁ * b) + v ((1 - t₂) * a + t₂ * b)) / 2 :=
                hv_mid _ hx₁_pos _ hx₂_pos
            _ ≤ (((1 - t₁) * v a + t₁ * v b) + ((1 - t₂) * v a + t₂ * v b)) / 2 := by
                linarith [ih m hm a ha b hb, ih (m + 1) hm1 a ha b hb]
            _ = (1 - t) * v a + t * v b := by rw [ht_mid]; ring
  refine ⟨convex_Ioi 0, ?_⟩
  have hordered : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      v (a * x + b * y) ≤ a * v x + b * v y := by
    intro x y hx hxy a b ha hb hab
    have hax : a = 1 - b := by linarith
    rw [hax]
    have htend : Tendsto (fun n : ℕ ↦
        (1 - (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n) * v x +
          ((Nat.floor (b * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n) * v y)
        atTop (𝓝 ((1 - b) * v x + b * v y)) := by
      have ht_tend : Tendsto (fun n : ℕ ↦ (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n)
          atTop (𝓝 b) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero_norm' (a := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) ?_
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        refine Eventually.of_forall fun n ↦ ?_
        have hfl_le : (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) ≤ b * (2 : ℝ) ^ n :=
          Nat.floor_le (by positivity)
        have hfl_gt : b * (2 : ℝ) ^ n - 1 < (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) := by
          linarith [Nat.lt_floor_add_one (b * (2 : ℝ) ^ n)]
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hle1 : (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤ b := by
          rw [div_le_iff₀ h2n]; exact hfl_le
        have hgt1 :
            b - (1 / 2 : ℝ) ^ n < (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n := by
          rw [one_div, inv_pow, lt_div_iff₀ h2n, sub_mul, inv_mul_cancel₀ h2n.ne']
          exact hfl_gt
        rw [norm_norm, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      exact ((tendsto_const_nhds.sub ht_tend).mul_const (v x)).add (ht_tend.mul_const (v y))
    refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    let k := Nat.floor (b * (2 : ℝ) ^ n)
    have hk_le_real : (k : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : (k : ℝ) ≤ b * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
      have hb1 : b ≤ 1 := by linarith
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
    have hk_le : k ≤ 2 ^ n := by exact_mod_cast hk_le_real
    let tn : ℝ := (k : ℝ) / (2 : ℝ) ^ n
    have htn_nn : 0 ≤ tn := by dsimp only [tn]; positivity
    have htn_le_b : tn ≤ b := by
      dsimp only [tn]; rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
    have htn_le1 : tn ≤ 1 := htn_le_b.trans (by linarith)
    have harg_pos : 0 < (1 - tn) * x + tn * y := by nlinarith
    have harg_le : (1 - tn) * x + tn * y ≤ (1 - b) * x + b * y := by nlinarith
    exact (hv_anti _ harg_pos _ harg_le).trans (hdyadic n k hk_le x hx y (hx.trans_le hxy))
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact hordered hx hxy ha hb hab
  · rw [add_comm (a * x), add_comm (a * v x)]
    exact hordered hy hyx hb ha (by linarith)

private lemma rpow_neg_sub_ge {a b θ : ℝ} (hb : 0 < b) (hba : b ≤ a) (hθ : 0 < θ) :
    θ * a ^ (-1 - θ) * (a - b) ≤ b ^ (-θ) - a ^ (-θ) := by
  have ha : 0 < a := hb.trans_le hba
  let x : ℝ := b / a
  have hx : 0 < x := div_pos hb ha
  have hlog : 1 - x ≤ -Real.log x := by
    have := Real.log_le_sub_one_of_pos hx; linarith
  have hexp : 1 + θ * (1 - x) ≤ x ^ (-θ) := by
    calc 1 + θ * (1 - x) ≤ 1 + θ * (-Real.log x) := by
          linarith [mul_le_mul_of_nonneg_left hlog hθ.le]
      _ = (-θ * Real.log x) + 1 := by ring
      _ ≤ Real.exp (-θ * Real.log x) := Real.add_one_le_exp _
      _ = x ^ (-θ) := by
          rw [Real.rpow_def_of_pos hx]; congr 1; ring
  have h1 : θ * (1 - x) ≤ x ^ (-θ) - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha.le (-θ))
  have hlhs : a ^ (-θ) * (θ * (1 - x)) = θ * a ^ (-1 - θ) * (a - b) := by
    dsimp only [x]
    have h1mx : 1 - b / a = (a - b) * a ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]; field_simp [ha.ne']
    rw [h1mx]
    have hpow : a ^ (-θ) * a ^ (-1 : ℝ) = a ^ (-1 - θ) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    calc a ^ (-θ) * (θ * ((a - b) * a ^ (-1 : ℝ)))
        = θ * (a ^ (-θ) * a ^ (-1 : ℝ)) * (a - b) := by ring
      _ = θ * a ^ (-1 - θ) * (a - b) := by rw [hpow]
  have hrhs : a ^ (-θ) * (x ^ (-θ) - 1) = b ^ (-θ) - a ^ (-θ) := by
    dsimp only [x]
    rw [mul_sub, mul_one, ← Real.mul_rpow ha.le hx.le, mul_div_cancel₀ _ ha.ne']
  rwa [hlhs, hrhs] at hmul

private lemma convex_antitone_ode_bound {v : ℝ → ℝ} {κ θ α₀ : ℝ}
    (hκ : 0 < κ) (hθ : 0 < θ) (hα₀ : 0 ≤ α₀)
    (hv_nn : ∀ t > 0, 0 ≤ v t)
    (hv_anti : ∀ a > 0, ∀ b, a ≤ b → v b ≤ v a)
    (hv_mid : ∀ a > 0, ∀ b > 0, v ((a + b) / 2) ≤ (v a + v b) / 2)
    (hv_diff : ∀ t₁ > 0, ∀ t₂, t₁ < t₂ →
      (t₂ - t₁) * (κ * v t₂ ^ (1 + θ) - α₀ * v t₂) ≤ v t₁ - v t₂)
    {T : ℝ} (hT : 0 < T) :
    v T ≤ Real.exp (α₀ * T) * (θ * κ * T) ^ (-1 / θ) := by
  have hv_cvx : ConvexOn ℝ (Ioi 0) v := convexOn_Ioi_of_antitone_midconvex hv_anti hv_mid
  have hv_cont : ContinuousOn v (Ioi 0) := ConvexOn.continuousOn isOpen_Ioi hv_cvx
  let w : ℝ → ℝ := fun t ↦ Real.exp (-α₀ * t) * v t
  have hw_cont : ContinuousOn w (Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hv_cont
  have hw_nn : ∀ t > 0, 0 ≤ w t := fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hv_nn t ht)
  have hw_anti : ∀ a > 0, ∀ b, a ≤ b → w b ≤ w a := by
    intro a ha b hab
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
      (hv_anti a ha b hab) (hv_nn b (ha.trans_le hab)) (Real.exp_pos _).le
  have hw_diff : ∀ t₁ > 0, ∀ t₂, t₁ < t₂ →
      (t₂ - t₁) * κ * w t₂ ^ (1 + θ) ≤ w t₁ - w t₂ := by
    intro t₁ ht₁ t₂ h12
    have hh : 0 < t₂ - t₁ := sub_pos.mpr h12
    have ht₂ : 0 < t₂ := ht₁.trans h12
    have hexp_ge : 1 + α₀ * (t₂ - t₁) ≤ Real.exp (α₀ * (t₂ - t₁)) :=
      by linarith [Real.add_one_le_exp (α₀ * (t₂ - t₁))]
    have hsplit :
        w t₁ - w t₂ = Real.exp (-α₀ * t₂) *
          (Real.exp (α₀ * (t₂ - t₁)) * (v t₁ - v t₂) +
            (Real.exp (α₀ * (t₂ - t₁)) - 1) * v t₂) := by
      dsimp only [w]
      have heq : Real.exp (-α₀ * t₁) =
          Real.exp (-α₀ * t₂) * Real.exp (α₀ * (t₂ - t₁)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]; ring
    have hv_sub_nn : 0 ≤ v t₁ - v t₂ := sub_nonneg.mpr (hv_anti t₁ ht₁ t₂ h12.le)
    have hbrack :
        (t₂ - t₁) * κ * v t₂ ^ (1 + θ) ≤
          Real.exp (α₀ * (t₂ - t₁)) * (v t₁ - v t₂) +
            (Real.exp (α₀ * (t₂ - t₁)) - 1) * v t₂ := by
      have h1 : 1 * (v t₁ - v t₂) ≤ Real.exp (α₀ * (t₂ - t₁)) * (v t₁ - v t₂) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hv_sub_nn
      have h2 :
          (α₀ * (t₂ - t₁)) * v t₂ ≤ (Real.exp (α₀ * (t₂ - t₁)) - 1) * v t₂ :=
        mul_le_mul_of_nonneg_right (by linarith) (hv_nn t₂ ht₂)
      linarith [hv_diff t₁ ht₁ t₂ h12]
    have hpow_le : w t₂ ^ (1 + θ) ≤ Real.exp (-α₀ * t₂) * v t₂ ^ (1 + θ) := by
      dsimp only [w]
      rw [Real.mul_rpow (Real.exp_pos _).le (hv_nn t₂ ht₂), ← Real.exp_mul]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (Real.rpow_nonneg (hv_nn t₂ ht₂) _)
      have hprod_nn : 0 ≤ α₀ * t₂ * θ := mul_nonneg (mul_nonneg hα₀ ht₂.le) hθ.le
      linarith
    rw [hsplit]
    calc (t₂ - t₁) * κ * w t₂ ^ (1 + θ)
        ≤ (t₂ - t₁) * κ * (Real.exp (-α₀ * t₂) * v t₂ ^ (1 + θ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = Real.exp (-α₀ * t₂) * ((t₂ - t₁) * κ * v t₂ ^ (1 + θ)) := by ring
      _ ≤ Real.exp (-α₀ * t₂) *
            (Real.exp (α₀ * (t₂ - t₁)) * (v t₁ - v t₂) +
              (Real.exp (α₀ * (t₂ - t₁)) - 1) * v t₂) :=
          mul_le_mul_of_nonneg_left hbrack (Real.exp_pos _).le
  by_cases hwT0 : w T = 0
  · have hvT0 : v T = 0 := by
      dsimp only [w] at hwT0
      exact (mul_eq_zero.mp hwT0).resolve_left (Real.exp_pos _).ne'
    rw [hvT0]; positivity
  · have hwT_pos : 0 < w T := lt_of_le_of_ne (hw_nn T hT) (Ne.symm hwT0)
    have hstep_eps : ∀ t₀ > 0, t₀ < T → ∀ ε > 0,
        (1 + ε) ^ (-1 - θ) * (θ * κ * (T - t₀)) ≤ w T ^ (-θ) := by
      intro t₀ ht₀ ht₀T ε hε
      have hT0 : 0 < T - t₀ := sub_pos.mpr ht₀T
      have hsub_Ioi : Icc t₀ T ⊆ Ioi 0 := fun t ht ↦ ht₀.trans_le ht.1
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hw_cont.mono hsub_Ioi)
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.uniformContinuousOn_iff.mp huc (ε * w T) (by positivity)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((T - t₀) / δ)
      let N : ℕ := N₀ + 1
      have hN_pos : (0 : ℝ) < N := by positivity
      have hdt_lt : (T - t₀) / N < δ := by
        rw [div_lt_iff₀ hN_pos]
        have h1 : T - t₀ < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
        have h2 : (N₀ : ℝ) * δ < (N : ℝ) * δ := by
          dsimp only [N]; push_cast; nlinarith
        linarith
      let g : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * ((T - t₀) / N)
      have hg_mem : ∀ k ≤ N, g k ∈ Icc t₀ T := fun k hk ↦ by
        dsimp only [g]
        have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
        refine ⟨?_, ?_⟩
        · have hnn : 0 ≤ (k : ℝ) * ((T - t₀) / N) := by positivity
          linarith
        · have h1 : (k : ℝ) * ((T - t₀) / N) ≤ (N : ℝ) * ((T - t₀) / N) :=
            mul_le_mul_of_nonneg_right hkN (by positivity)
          have h2 : (N : ℝ) * ((T - t₀) / N) = T - t₀ := by field_simp [hN_pos.ne']
          linarith
      have hterm : ∀ k < N,
          (1 + ε) ^ (-1 - θ) * (θ * κ * ((T - t₀) / N)) ≤
            w (g (k + 1)) ^ (-θ) - w (g k) ^ (-θ) := by
        intro k hk
        have hk_mem := hg_mem k (Nat.le_of_lt hk)
        have hk1_mem := hg_mem (k + 1) (Nat.succ_le_of_lt hk)
        have hgk_pos : 0 < g k := hsub_Ioi hk_mem
        have hgk1_pos : 0 < g (k + 1) := hsub_Ioi hk1_mem
        have hdiff_g : g (k + 1) - g k = (T - t₀) / N := by
          dsimp only [g]; push_cast; ring
        have hgk_lt : g k < g (k + 1) := by linarith [show 0 < (T - t₀) / N by positivity]
        have hdist : dist (g k) (g (k + 1)) < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub, hdiff_g]; exact hdt_lt
        have hw_close : dist (w (g k)) (w (g (k + 1))) < ε * w T :=
          hδ (g k) hk_mem (g (k + 1)) hk1_mem hdist
        have hwk1_pos : 0 < w (g (k + 1)) :=
          hwT_pos.trans_le (hw_anti (g (k + 1)) hgk1_pos T hk1_mem.2)
        have hwk_ge : w (g (k + 1)) ≤ w (g k) := hw_anti (g k) hgk_pos (g (k + 1)) hgk_lt.le
        have hwk_le : w (g k) ≤ (1 + ε) * w (g (k + 1)) := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hwk_ge)] at hw_close
          have hT_le : w T ≤ w (g (k + 1)) := hw_anti (g (k + 1)) hgk1_pos T hk1_mem.2
          nlinarith
        have hpow_a :
            (1 + ε) ^ (-1 - θ) * w (g (k + 1)) ^ (-1 - θ) ≤ w (g k) ^ (-1 - θ) := by
          rw [← Real.mul_rpow (by positivity) hwk1_pos.le]
          exact Real.rpow_le_rpow_of_nonpos (hwk1_pos.trans_le hwk_ge) hwk_le (by linarith)
        have hstep := rpow_neg_sub_ge hwk1_pos hwk_ge hθ
        have hwd := hw_diff (g k) hgk_pos (g (k + 1)) hgk_lt
        rw [hdiff_g] at hwd
        calc (1 + ε) ^ (-1 - θ) * (θ * κ * ((T - t₀) / N))
            = θ * ((1 + ε) ^ (-1 - θ) * w (g (k + 1)) ^ (-1 - θ)) *
                (((T - t₀) / N) * κ * w (g (k + 1)) ^ (1 + θ)) := by
              have hcancel : w (g (k + 1)) ^ (-1 - θ) * w (g (k + 1)) ^ (1 + θ) = 1 := by
                rw [← Real.rpow_add hwk1_pos,
                  show (-1 - θ) + (1 + θ) = 0 by ring, Real.rpow_zero]
              calc (1 + ε) ^ (-1 - θ) * (θ * κ * ((T - t₀) / N))
                  = (1 + ε) ^ (-1 - θ) * (θ * κ * ((T - t₀) / N)) *
                      (w (g (k + 1)) ^ (-1 - θ) * w (g (k + 1)) ^ (1 + θ)) := by
                    rw [hcancel, mul_one]
                _ = θ * ((1 + ε) ^ (-1 - θ) * w (g (k + 1)) ^ (-1 - θ)) *
                      (((T - t₀) / N) * κ * w (g (k + 1)) ^ (1 + θ)) := by ring
          _ ≤ θ * w (g k) ^ (-1 - θ) * (w (g k) - w (g (k + 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_a hθ.le) hwd
                (by positivity)
                (mul_nonneg hθ.le (Real.rpow_nonneg (hwk1_pos.trans_le hwk_ge).le _))
          _ ≤ w (g (k + 1)) ^ (-θ) - w (g k) ^ (-θ) := hstep
      have hsum :
          ∑ k ∈ Finset.range N, ((1 + ε) ^ (-1 - θ) * (θ * κ * ((T - t₀) / N))) ≤
            ∑ k ∈ Finset.range N, (w (g (k + 1)) ^ (-θ) - w (g k) ^ (-θ)) :=
        Finset.sum_le_sum fun k hk ↦ hterm k (Finset.mem_range.mp hk)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_range_sub (fun k ↦ w (g k) ^ (-θ)) N] at hsum
      have hg0 : g 0 = t₀ := by dsimp only [g]; simp
      have hgN : g N = T := by
        dsimp only [g]; field_simp [hN_pos.ne']; ring
      have hcancelN : (N : ℝ) * ((1 + ε) ^ (-1 - θ) * (θ * κ * ((T - t₀) / N))) =
          (1 + ε) ^ (-1 - θ) * (θ * κ * (T - t₀)) := by
        field_simp [hN_pos.ne']
      rw [hg0, hgN, hcancelN] at hsum
      have hwt0_pos : 0 < w t₀ ^ (-θ) :=
        Real.rpow_pos_of_pos (hwT_pos.trans_le (hw_anti t₀ ht₀ T ht₀T.le)) _
      linarith
    have hstep_t0 : ∀ t₀ > 0, t₀ < T → θ * κ * (T - t₀) ≤ w T ^ (-θ) := by
      intro t₀ ht₀ ht₀T
      have htend : Tendsto (fun n : ℕ ↦
          (1 + 1 / ((n : ℝ) + 1)) ^ (-1 - θ) * (θ * κ * (T - t₀)))
          atTop (𝓝 (θ * κ * (T - t₀))) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h1
        have h2 :=
          (h1.rpow_const (p := -1 - θ) (Or.inl one_ne_zero)).mul_const (θ * κ * (T - t₀))
        simpa using h2
      exact le_of_tendsto htend (Eventually.of_forall fun n ↦
        hstep_eps t₀ ht₀ ht₀T (1 / ((n : ℝ) + 1)) (by positivity))
    have hfinal : θ * κ * T ≤ w T ^ (-θ) := by
      have htend : Tendsto (fun n : ℕ ↦ θ * κ * (T - T / ((n : ℝ) + 2)))
          atTop (𝓝 (θ * κ * T)) := by
        have h1 : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n : ℕ ↦ T * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (T * 0)) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul T
          rw [mul_zero] at h0
          refine h0.congr fun n ↦ ?_
          push_cast; ring
        simpa using (tendsto_const_nhds.sub h1).const_mul (θ * κ)
      refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
      have ht0_pos : 0 < T / ((n : ℝ) + 2) := by positivity
      have ht0_lt : T / ((n : ℝ) + 2) < T := by
        rw [div_lt_iff₀ (by positivity)]
        have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      exact hstep_t0 _ ht0_pos ht0_lt
    have hwT_le : w T ≤ (θ * κ * T) ^ (-1 / θ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (z := -1 / θ) (by positivity : 0 < θ * κ * T) hfinal
        (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      rwa [← Real.rpow_mul hwT_pos.le,
        show (-θ) * (-1 / θ) = 1 by field_simp [hθ.ne'], Real.rpow_one] at h1
    calc v T = Real.exp (α₀ * T) * w T := by
          dsimp only [w]
          rw [← mul_assoc, ← Real.exp_add, show α₀ * T + -α₀ * T = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (α₀ * T) * (θ * κ * T) ^ (-1 / θ) :=
          mul_le_mul_of_nonneg_left hwT_le (Real.exp_pos _).le

/-! ### 5. Diagonal Bound for Brownian Motion on Uniform-Cone Domains -/

/-- Davies–Bañuelos diagonal upper bound $p_D(s, x, x) \le C(s)\,\varphi(x)^2$ for Brownian
($\alpha = 2$) on any nonempty bounded open domain $D \subseteq \mathbb{R}^d$ satisfying
`HasUniformConeCondition D ε`. -/
theorem diag_le_sq_of_brownian_uniformCone {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hp_gauss : p = gaussianWholeSpaceKernel (d := d))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_ne : D.Nonempty) (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) {ε : ℝ} (hcone : HasUniformConeCondition D ε)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ} (heig_pos : 0 < eig)
    (hφ_meas : Measurable φ) (hφ_cont : ContinuousOn φ D)
    (hφ_pos : ∀ x ∈ D, 0 < φ x) (hφ_bdd : ∃ M_φ > 0, ∀ x ∈ D, φ x ≤ M_φ)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D,
      ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x) :
    ∀ s > 0, ∃ C > 0, ∀ x ∈ D, pD D s x x ≤ C * φ x ^ 2 := by
  have hd : 1 ≤ d := hsys.1
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨M_φ, hMφ_pos, hMφ_bd⟩ := hφ_bdd
  obtain ⟨ν, hν_pos, C_N, hCN_pos, hNash_Q⟩ :=
    groundState_nash_inequality hsys hp_gauss hD_ne hD_open hD_bdd hcone heig_pos
      hφ_meas hφ_cont hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩ hφ_eigt
  let κ : ℝ := 2 / C_N
  let θ : ℝ := 2 / ν
  let α₀ : ℝ := 2 * (eig + 1)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hα₀_nn : 0 ≤ α₀ := by dsimp only [α₀]; linarith
  have hL1L2_unit : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f →
      (∃ M ≥ 0, (∀ x ∈ D, 0 ≤ f x) ∧ ∀ x ∈ D, f x ≤ M) →
      (∫ x in D, f x * φ x ^ 2) = 1 →
      ∀ T > 0, ∫ x in D, tiltedOp pD D φ eig T f x ^ 2 * φ x ^ 2 ≤
        Real.exp (α₀ * T) * (θ * κ * T) ^ (-1 / θ) := by
    intro f hf_meas ⟨M, hM, hf_nn, hf_le⟩ hf_l1 T hT
    let v : ℝ → ℝ := fun r ↦ ∫ x in D, tiltedOp pD D φ eig r f x ^ 2 * φ x ^ 2
    obtain ⟨hv_nn, hv_mid, hv_step, hv_anti⟩ :=
      tiltedOp_l2_midconvex_and_step hsys hD_open hD_bdd hφ_meas hφ_pos
        ⟨M_φ, hMφ_pos, hMφ_bd⟩
        hφ_eigt hf_meas hM hf_nn hf_le
    have hv_cvx : ConvexOn ℝ (Ioi 0) v := convexOn_Ioi_of_antitone_midconvex hv_anti hv_mid
    have hv_diff : ∀ t₁ > 0, ∀ t₂, t₁ < t₂ →
        (t₂ - t₁) * (κ * v t₂ ^ (1 + θ) - α₀ * v t₂) ≤ v t₁ - v t₂ := by
      intro t₁ ht₁ t₂ h12
      have ht₂ : 0 < t₂ := ht₁.trans h12
      let u := tiltedOp pD D φ eig t₂ f
      have hu_meas : Measurable u := tiltedOp_measurable hsys hD_open hφ_meas hf_meas
      have hu_bd : (∀ x ∈ D, 0 ≤ u x) ∧ ∀ x ∈ D, u x ≤ M :=
        ⟨fun x _ ↦ (tiltedOp_nonneg_le hsys hD_open hD_bdd hφ_meas hφ_pos
            ⟨M_φ, hMφ_pos, hMφ_bd⟩
            hφ_eigt ht₂ hf_meas hM hf_nn hf_le x).1,
         fun x _ ↦ (tiltedOp_nonneg_le hsys hD_open hD_bdd hφ_meas hφ_pos
            ⟨M_φ, hMφ_pos, hMφ_bd⟩
            hφ_eigt ht₂ hf_meas hM hf_nn hf_le x).2⟩
      have hu_l1 : ∫ x in D, u x * φ x ^ 2 = 1 := by
        dsimp only [u]
        rw [tiltedOp_l1_eq hsys hD_open hD_bdd hφ_meas hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩
          hφ_eigt ht₂ hf_meas hM
            (fun x hx ↦ by rw [abs_of_nonneg (hf_nn x hx)]; exact hf_le x hx),
          hf_l1]
      have hsecant : ∀ h > 0,
          tiltedEnergyStep pD D φ eig (2 * h) u ≤ (v t₁ - v t₂) / (2 * (t₂ - t₁)) := by
        intro h hh
        have hstep := hv_step t₂ ht₂ h hh
        have hconv : v t₂ ≤ (h / (t₂ - t₁ + h)) * v t₁ +
            ((t₂ - t₁) / (t₂ - t₁ + h)) * v (t₂ + h) := by
          have hden : 0 < t₂ - t₁ + h := by linarith
          have ha : 0 ≤ h / (t₂ - t₁ + h) := by positivity
          have hb : 0 ≤ (t₂ - t₁) / (t₂ - t₁ + h) := by positivity
          have hab : h / (t₂ - t₁ + h) + (t₂ - t₁) / (t₂ - t₁ + h) = 1 := by
            field_simp [hden.ne']; ring
          have harg : (h / (t₂ - t₁ + h)) * t₁ +
              ((t₂ - t₁) / (t₂ - t₁ + h)) * (t₂ + h) = t₂ := by
            field_simp [hden.ne']; ring
          have hc := hv_cvx.2 ht₁ (show 0 < t₂ + h by linarith) ha hb hab
          simp only [smul_eq_mul] at hc
          rwa [harg] at hc
        have hmul_den := mul_le_mul_of_nonneg_left hconv (show 0 ≤ t₂ - t₁ + h by linarith)
        have hden_ne : t₂ - t₁ + h ≠ 0 := by linarith
        have hlin : (t₂ - t₁) * (v t₂ - v (t₂ + h)) ≤ h * (v t₁ - v t₂) := by
          have hrhs : (t₂ - t₁ + h) * ((h / (t₂ - t₁ + h)) * v t₁ +
              ((t₂ - t₁) / (t₂ - t₁ + h)) * v (t₂ + h)) =
              h * v t₁ + (t₂ - t₁) * v (t₂ + h) := by field_simp [hden_ne]
          linarith
        rw [hstep] at hlin
        rw [le_div_iff₀ (by linarith)]
        have : (2 * h) * (t₂ - t₁) * tiltedEnergyStep pD D φ eig (2 * h) u ≤
            h * (v t₁ - v t₂) := by linarith
        have h2 : h * (tiltedEnergyStep pD D φ eig (2 * h) u * (2 * (t₂ - t₁))) ≤
            h * (v t₁ - v t₂) := by linarith
        exact le_of_mul_le_mul_left h2 hh
      have hEt_le : tiltedEnergy pD D φ eig u ≤
          ENNReal.ofReal ((v t₁ - v t₂) / (2 * (t₂ - t₁))) := by
        refine tiltedEnergy_le_of_forall fun n ↦ ?_
        have h2eq : (1 : ℝ) / (2 : ℝ) ^ n = 2 * (1 / (2 : ℝ) ^ (n + 1)) := by
          rw [pow_succ]; ring
        rw [h2eq]
        exact hsecant (1 / (2 : ℝ) ^ (n + 1)) (by positivity)
      have hEt_ne : tiltedEnergy pD D φ eig u ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEt_le
      have hEt_real :
          (tiltedEnergy pD D φ eig u).toReal ≤ (v t₁ - v t₂) / (2 * (t₂ - t₁)) := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEt_le
        have hnn : 0 ≤ (v t₁ - v t₂) / (2 * (t₂ - t₁)) :=
          div_nonneg (sub_nonneg.mpr (hv_anti t₁ ht₁ t₂ h12.le)) (by linarith)
        rwa [ENNReal.toReal_ofReal hnn] at h1
      have hN := hNash_Q hu_meas ⟨M, hM, hu_bd⟩ hEt_ne
      rw [hu_l1, Real.one_rpow, mul_one] at hN
      have hN2 : v t₂ ^ (1 + θ) ≤
          C_N * ((v t₁ - v t₂) / (2 * (t₂ - t₁)) + (eig + 1) * v t₂) := by
        dsimp only [v, u, θ] at hN ⊢
        exact hN.trans (mul_le_mul_of_nonneg_left (by linarith) hCN_pos.le)
      have hmul : (2 * (t₂ - t₁)) * (v t₂ ^ (1 + θ) / C_N) ≤
          (v t₁ - v t₂) + (2 * (t₂ - t₁)) * ((eig + 1) * v t₂) := by
        have h1 : v t₂ ^ (1 + θ) / C_N ≤
            (v t₁ - v t₂) / (2 * (t₂ - t₁)) + (eig + 1) * v t₂ := by
          rw [div_le_iff₀ hCN_pos]; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (t₂ - t₁) by linarith)
        have hne : 2 * (t₂ - t₁) ≠ 0 := by linarith
        have h3 :
            (2 * (t₂ - t₁)) * ((v t₁ - v t₂) / (2 * (t₂ - t₁)) + (eig + 1) * v t₂) =
            (v t₁ - v t₂) + (2 * (t₂ - t₁)) * ((eig + 1) * v t₂) := by
          rw [mul_add, mul_div_cancel₀ _ hne]
        linarith
      dsimp only [κ, α₀]
      have hrewrite : (t₂ - t₁) * (2 / C_N * v t₂ ^ (1 + θ) - 2 * (eig + 1) * v t₂) =
          (2 * (t₂ - t₁)) * (v t₂ ^ (1 + θ) / C_N) -
            (2 * (t₂ - t₁)) * ((eig + 1) * v t₂) := by
        ring
      linarith
    exact convex_antitone_ode_bound hκ_pos hθ_pos hα₀_nn hv_nn hv_anti hv_mid hv_diff hT
  have hL1L2 : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f →
      (∃ M ≥ 0, (∀ x ∈ D, 0 ≤ f x) ∧ ∀ x ∈ D, f x ≤ M) →
      ∀ T > 0, ∫ x in D, tiltedOp pD D φ eig T f x ^ 2 * φ x ^ 2 ≤
        (Real.exp (α₀ * T) * (θ * κ * T) ^ (-1 / θ)) * (∫ x in D, f x * φ x ^ 2) ^ 2 := by
    intro f hf_meas ⟨M, hM, hf_nn, hf_le⟩ T hT
    let J := ∫ x in D, f x * φ x ^ 2
    have hJ_nn : 0 ≤ J := setIntegral_nonneg hD_open.measurableSet fun x hx ↦
      mul_nonneg (hf_nn x hx) (sq_nonneg _)
    by_cases hJ0 : J = 0
    · have hf_int : IntegrableOn (fun x ↦ f x * φ x ^ 2) D volume :=
        integrableOn_bounded_of_isBounded hD_bdd (hf_meas.mul (hφ_meas.pow_const 2))
          (C := M * M_φ ^ 2) (fun x hx ↦ by
            rw [abs_of_nonneg (mul_nonneg (hf_nn x hx) (sq_nonneg _))]
            exact mul_le_mul (hf_le x hx) (pow_le_pow_left₀ (hφ_pos x hx).le (hMφ_bd x hx) 2)
              (sq_nonneg _) hM)
          hD_open.measurableSet
      have hf_ae0 : (fun x ↦ f x * φ x ^ 2) =ᵐ[volume.restrict D] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (by filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
              exact mul_nonneg (hf_nn x hx) (sq_nonneg _)) hf_int).mp hJ0
      have hQ0 : ∀ x ∈ D, tiltedOp pD D φ eig T f x = 0 := fun x hx ↦ by
        rw [tiltedOp_mem hx]
        have hint0 : ∫ y in D, pD D T x y * φ y * f y = 0 := by
          have hae : (fun y ↦ pD D T x y * φ y * f y) =ᵐ[volume.restrict D] fun _ ↦ 0 := by
            filter_upwards [ae_restrict_mem hD_open.measurableSet, hf_ae0] with y hy hy0
            dsimp only [Pi.zero_apply] at hy0
            have hfy0 : f y = 0 :=
              (mul_eq_zero.mp hy0).resolve_right (sq_pos_of_pos (hφ_pos y hy)).ne'
            rw [hfy0, mul_zero]
          rw [integral_congr_ae hae, integral_zero]
        rw [hint0, mul_zero]
      have hlhs0 : ∫ x in D, tiltedOp pD D φ eig T f x ^ 2 * φ x ^ 2 = 0 := by
        rw [setIntegral_congr_fun hD_open.measurableSet (g := fun _ ↦ 0)
            fun x hx ↦ by rw [hQ0 x hx]; ring,
          integral_zero]
      rw [hlhs0]; positivity
    · have hJ_pos : 0 < J := lt_of_le_of_ne hJ_nn (Ne.symm hJ0)
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ J⁻¹ * f x
      have hg_l1 : ∫ x in D, g x * φ x ^ 2 = 1 := by
        have heq : (fun x ↦ g x * φ x ^ 2) = fun x ↦ J⁻¹ * (f x * φ x ^ 2) := by
          ext x; dsimp only [g]; ring
        rw [heq, integral_const_mul, inv_mul_cancel₀ hJ_pos.ne']
      have hunit := hL1L2_unit (f := g) (show Measurable g from measurable_const.mul hf_meas)
        ⟨J⁻¹ * M, by positivity,
          fun x hx ↦ mul_nonneg (inv_nonneg.mpr hJ_pos.le) (hf_nn x hx),
          fun x hx ↦ mul_le_mul_of_nonneg_left (hf_le x hx) (inv_nonneg.mpr hJ_pos.le)⟩
        hg_l1 T hT
      have hscale :
          (∫ x in D, tiltedOp pD D φ eig T g x ^ 2 * φ x ^ 2) =
            (J⁻¹) ^ 2 * ∫ x in D, tiltedOp pD D φ eig T f x ^ 2 * φ x ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hD_open.measurableSet fun x _ ↦ ?_
        dsimp only [g]; rw [tiltedOp_const_mul]; ring
      rw [hscale] at hunit
      have hmul := mul_le_mul_of_nonneg_right hunit (sq_nonneg J)
      calc ∫ x in D, tiltedOp pD D φ eig T f x ^ 2 * φ x ^ 2
          = (J⁻¹) ^ 2 * (∫ x in D, tiltedOp pD D φ eig T f x ^ 2 * φ x ^ 2) * J ^ 2 := by
            field_simp [hJ_pos.ne']
        _ ≤ (Real.exp (α₀ * T) * (θ * κ * T) ^ (-1 / θ)) * J ^ 2 := hmul
  intro s hs
  let T : ℝ := s / 4
  have hT : 0 < T := by dsimp only [T]; positivity
  let M_T : ℝ := Real.exp (α₀ * T) * (θ * κ * T) ^ (-1 / θ)
  have hMT_pos : 0 < M_T := by dsimp only [M_T]; positivity
  refine ⟨M_T * Real.exp (-eig * s), by positivity, fun x hx ↦ ?_⟩
  have hDc_ne : Dᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall x
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    refine ⟨x + (|R| + 1) • e0, fun hD ↦ ?_⟩
    have h1 := mem_closedBall.mp (hR hD)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mul_one] at h1
    linarith [le_abs_self R]
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ {y ∈ closure D | 1 / ((n : ℝ) + 1) ≤ boundaryDist D y}
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦
    isClosed_closure.inter (isClosed_le continuous_const (continuous_boundaryDist D))
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦
    hD_bdd.isCompact_closure.of_isClosed_subset (hK_closed n) fun _ hy ↦ hy.1
  have hK_sub : ∀ n, K n ⊆ D := fun n y hy ↦ by
    by_contra hnotD
    have h0 : boundaryDist D y = 0 := by
      have hle := boundaryDist_le_dist_of_notMem (D := D) (x := y) hnotD
      rw [dist_self] at hle
      exact le_antisymm hle (boundaryDist_nonneg D y)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith [hy.2]
  have hK_mono : Monotone K := fun m n hmn y hy ↦ by
    refine ⟨hy.1, le_trans ?_ hy.2⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hK_union : (⋃ n, K n) = D := by
    ext y
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, hy⟩; exact hK_sub n hy
    · intro hy
      have hδ : 0 < boundaryDist D y := boundaryDist_pos_of_isOpen hD_open hDc_ne hy
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / boundaryDist D y)
      refine mem_iUnion.mpr ⟨n, subset_closure hy, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < (n : ℝ) * boundaryDist D y := (div_lt_iff₀ hδ).mp hn
      nlinarith
  obtain ⟨C_T, hCT_pos, hCT_bd⟩ := hsys.exists_upperBound hT
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n ↦ (K n).indicator (fun y ↦ pD D T x y / φ y)
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    ((hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).div
      hφ_meas).indicator (hK_closed n).measurableSet
  have hf_nn : ∀ n y, 0 ≤ f n y := fun n y ↦ by
    dsimp only [f]
    by_cases hy : y ∈ K n
    · rw [Set.indicator_of_mem hy]
      exact div_nonneg (hk.nonneg hT x y) (hφ_pos y (hK_sub n hy)).le
    · rw [Set.indicator_of_notMem hy]
  have hf_mono : ∀ ⦃m n⦄, m ≤ n → ∀ y, f m y ≤ f n y := fun m n hmn y ↦ by
    dsimp only [f]
    by_cases hym : y ∈ K m
    · rw [Set.indicator_of_mem hym, Set.indicator_of_mem (hK_mono hmn hym)]
    · rw [Set.indicator_of_notMem hym]
      by_cases hyn : y ∈ K n
      · rw [Set.indicator_of_mem hyn]
        exact div_nonneg (hk.nonneg hT x y) (hφ_pos y (hK_sub n hyn)).le
      · rw [Set.indicator_of_notMem hyn]
  have hf_bdd :
      ∀ n, ∃ M ≥ 0, (∀ y ∈ D, 0 ≤ f n y) ∧ ∀ y ∈ D, f n y ≤ M := fun n ↦ by
    by_cases hne : (K n).Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := (hK_comp n).exists_isMinOn hne (hφ_cont.mono (hK_sub n))
      have hm_pos : 0 < φ y₀ := hφ_pos y₀ (hK_sub n hy₀)
      refine ⟨C_T / φ y₀, by positivity, fun y _ ↦ hf_nn n y, fun y _ ↦ ?_⟩
      dsimp only [f]
      by_cases hy : y ∈ K n
      · rw [Set.indicator_of_mem hy]
        exact div_le_div₀ hCT_pos.le
          ((hsys.killedFamily.le_ambient hD_open hT x y).trans (hCT_bd x y)) hm_pos (hmin hy)
      · rw [Set.indicator_of_notMem hy]; positivity
    · refine ⟨0, le_rfl, fun y _ ↦ hf_nn n y, fun y _ ↦ ?_⟩
      dsimp only [f]
      rw [Set.indicator_of_notMem (fun hy ↦ hne ⟨y, hy⟩)]
  have hf_l1_le : ∀ n, ∫ y in D, f n y * φ y ^ 2 ≤ Real.exp (-eig * T) * φ x := fun n ↦ by
    have hpt : ∀ y ∈ D, f n y * φ y ^ 2 ≤ pD D T x y * φ y := fun y hy ↦ by
      dsimp only [f]
      by_cases hyK : y ∈ K n
      · rw [Set.indicator_of_mem hyK]
        have hne := (hφ_pos y hy).ne'
        rw [show pD D T x y / φ y * φ y ^ 2 = pD D T x y * φ y by field_simp [hne]]
      · rw [Set.indicator_of_notMem hyK, zero_mul]
        exact mul_nonneg (hk.nonneg hT x y) (hφ_pos y hy).le
    obtain ⟨Mn, hMn, _, hMn_le⟩ := hf_bdd n
    have hint_lhs : IntegrableOn (fun y ↦ f n y * φ y ^ 2) D volume :=
      integrableOn_bounded_of_isBounded hD_bdd ((hf_meas n).mul (hφ_meas.pow_const 2))
        (C := Mn * M_φ ^ 2) (fun y hy ↦ by
          rw [abs_of_nonneg (mul_nonneg (hf_nn n y) (sq_nonneg _))]
          exact mul_le_mul (hMn_le y hy) (pow_le_pow_left₀ (hφ_pos y hy).le (hMφ_bd y hy) 2)
            (sq_nonneg _) hMn)
        hD_open.measurableSet
    have hint_rhs : IntegrableOn (fun y ↦ pD D T x y * φ y) D volume :=
      integrableOn_bounded_of_isBounded hD_bdd
        ((hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
          hφ_meas)
        (C := C_T * M_φ) (fun y hy ↦ by
          rw [abs_of_nonneg (mul_nonneg (hk.nonneg hT x y) (hφ_pos y hy).le)]
          exact mul_le_mul ((hsys.killedFamily.le_ambient hD_open hT x y).trans (hCT_bd x y))
            (hMφ_bd y hy) (hφ_pos y hy).le hCT_pos.le)
        hD_open.measurableSet
    calc ∫ y in D, f n y * φ y ^ 2
        ≤ ∫ y in D, pD D T x y * φ y :=
          setIntegral_mono_on hint_lhs hint_rhs hD_open.measurableSet hpt
      _ = Real.exp (-eig * T) * φ x := hφ_eigt T hT x hx
  have hQ_bound : ∀ n,
      ∫⁻ z in D, ENNReal.ofReal (tiltedOp pD D φ eig T (f n) z ^ 2 * φ z ^ 2) ≤
        ENNReal.ofReal (M_T * (Real.exp (-eig * T) * φ x) ^ 2) := fun n ↦ by
    obtain ⟨Mn, hMn, hMn_nn, hMn_le⟩ := hf_bdd n
    have hQn_m := tiltedOp_measurable hsys hD_open hφ_meas (hf_meas n) (eig := eig) (t := T)
    have hQn_int :
        IntegrableOn (fun z ↦ tiltedOp pD D φ eig T (f n) z ^ 2 * φ z ^ 2) D volume :=
      integrableOn_bounded_of_isBounded hD_bdd ((hQn_m.pow_const 2).mul (hφ_meas.pow_const 2))
        (C := Mn ^ 2 * M_φ ^ 2) (fun z hz ↦ by
          have hq := tiltedOp_nonneg_le hsys hD_open hD_bdd hφ_meas hφ_pos
            ⟨M_φ, hMφ_pos, hMφ_bd⟩
            hφ_eigt hT (hf_meas n) hMn hMn_nn hMn_le z
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact mul_le_mul (pow_le_pow_left₀ hq.1 hq.2 2)
            (pow_le_pow_left₀ (hφ_pos z hz).le (hMφ_bd z hz) 2) (sq_nonneg _) (sq_nonneg Mn))
        hD_open.measurableSet
    rw [← ofReal_integral_eq_lintegral_ofReal hQn_int
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hl1_nn : 0 ≤ ∫ y in D, f n y * φ y ^ 2 :=
      setIntegral_nonneg hD_open.measurableSet fun y _ ↦ mul_nonneg (hf_nn n y) (sq_nonneg _)
    exact (hL1L2 (hf_meas n) ⟨Mn, hMn, hMn_nn, hMn_le⟩ T hT).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl1_nn (hf_l1_le n) 2) hMT_pos.le)
  have hQ_mono : ∀ z ∈ D, Monotone (fun n ↦ tiltedOp pD D φ eig T (f n) z) := by
    intro z hz m n hmn
    dsimp only
    rw [tiltedOp_mem hz, tiltedOp_mem hz]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (hφ_pos z hz).le))
    obtain ⟨Mm, hMm, _, hMm_le⟩ := hf_bdd m
    obtain ⟨Mn, hMn, _, hMn_le⟩ := hf_bdd n
    have hint : ∀ (k : ℕ) (Mk : ℝ), 0 ≤ Mk → (∀ y ∈ D, f k y ≤ Mk) →
        IntegrableOn (fun y ↦ pD D T z y * φ y * f k y) D volume := fun k Mk hMk hMk_le ↦
      integrableOn_bounded_of_isBounded hD_bdd
        (((hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
          hφ_meas).mul (hf_meas k))
        (C := C_T * M_φ * Mk) (fun y hy ↦ by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hk.nonneg hT z y) (hφ_pos y hy).le)
            (hf_nn k y))]
          exact mul_le_mul
            (mul_le_mul ((hsys.killedFamily.le_ambient hD_open hT z y).trans (hCT_bd z y))
              (hMφ_bd y hy) (hφ_pos y hy).le hCT_pos.le)
            (hMk_le y hy) (hf_nn k y) (by positivity))
        hD_open.measurableSet
    exact setIntegral_mono_on (hint m Mm hMm hMm_le) (hint n Mn hMn hMn_le)
      hD_open.measurableSet fun y hy ↦
        mul_le_mul_of_nonneg_left (hf_mono hmn y) (mul_nonneg (hk.nonneg hT z y) (hφ_pos y hy).le)
  have hQ_sup : ∀ z ∈ D,
      (⨆ n : ℕ, ENNReal.ofReal (tiltedOp pD D φ eig T (f n) z ^ 2 * φ z ^ 2)) =
        ENNReal.ofReal (Real.exp (2 * eig * T) * pD D (2 * T) x z ^ 2) := by
    intro z hz
    have hinner_tend : Tendsto (fun n : ℕ ↦ ∫ y in D, pD D T z y * φ y * f n y)
        atTop (𝓝 (pD D (2 * T) x z)) := by
      have heq_ck : pD D (2 * T) x z = ∫ y in D, pD D T z y * pD D T x y := by
        rw [show 2 * T = T + T by ring, hk.chapmanKolmogorov hT hT x z]
        refine setIntegral_congr_fun hD_open.measurableSet fun y _ ↦ ?_
        rw [hk.symm hT x y, hk.symm hT y z]; ring
      rw [heq_ck]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun y ↦ C_T * pD D T x y) ?_ ?_ ?_ ?_
      · intro n
        exact (((hk.measurable.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul hφ_meas).mul
          (hf_meas n)).aestronglyMeasurable
      · exact (hk.integrableOn hT x).const_mul C_T
      · intro n
        filter_upwards [ae_restrict_mem hD_open.measurableSet] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hk.nonneg hT z y) (hφ_pos y hy).le)
          (hf_nn n y))]
        dsimp only [f]
        by_cases hyK : y ∈ K n
        · rw [Set.indicator_of_mem hyK]
          have hne := (hφ_pos y hy).ne'
          rw [show pD D T z y * φ y * (pD D T x y / φ y) = pD D T z y * pD D T x y by
            field_simp [hne]]
          exact mul_le_mul_of_nonneg_right
            ((hsys.killedFamily.le_ambient hD_open hT z y).trans (hCT_bd z y))
            (hk.nonneg hT x y)
        · rw [Set.indicator_of_notMem hyK, mul_zero]
          exact mul_nonneg hCT_pos.le (hk.nonneg hT x y)
      · filter_upwards [ae_restrict_mem hD_open.measurableSet] with y hy
        have hy_u : y ∈ ⋃ n, K n := by rwa [hK_union]
        obtain ⟨N, hN⟩ := mem_iUnion.mp hy_u
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        dsimp only [f]
        rw [Set.indicator_of_mem (hK_mono hn hN)]
        have hne := (hφ_pos y hy).ne'
        field_simp [hne]
    have hsq_tend :
        Tendsto (fun n : ℕ ↦ tiltedOp pD D φ eig T (f n) z ^ 2 * φ z ^ 2)
          atTop (𝓝 (Real.exp (2 * eig * T) * pD D (2 * T) x z ^ 2)) := by
      have h1 : ∀ n, tiltedOp pD D φ eig T (f n) z ^ 2 * φ z ^ 2 =
          Real.exp (2 * eig * T) * (∫ y in D, pD D T z y * φ y * f n y) ^ 2 := fun n ↦ by
        rw [tiltedOp_mem hz]
        have hne := (hφ_pos z hz).ne'
        have hexp : Real.exp (eig * T) ^ 2 = Real.exp (2 * eig * T) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc (Real.exp (eig * T) * (φ z)⁻¹ *
                ∫ y in D, pD D T z y * φ y * f n y) ^ 2 * φ z ^ 2
            = Real.exp (eig * T) ^ 2 * ((φ z)⁻¹ * φ z) ^ 2 *
                (∫ y in D, pD D T z y * φ y * f n y) ^ 2 := by ring
          _ = Real.exp (2 * eig * T) * (∫ y in D, pD D T z y * φ y * f n y) ^ 2 := by
              rw [hexp, inv_mul_cancel₀ hne, one_pow, mul_one]
      simp_rw [h1]
      exact (hinner_tend.pow 2).const_mul _
    have hmon_enn : Monotone (fun n : ℕ ↦
        ENNReal.ofReal (tiltedOp pD D φ eig T (f n) z ^ 2 * φ z ^ 2)) := fun m n hmn ↦ by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have hnn : 0 ≤ tiltedOp pD D φ eig T (f m) z := by
        obtain ⟨Mm, hMm, hMm_nn, hMm_le⟩ := hf_bdd m
        exact (tiltedOp_nonneg_le hsys hD_open hD_bdd hφ_meas hφ_pos ⟨M_φ, hMφ_pos, hMφ_bd⟩
          hφ_eigt hT (hf_meas m) hMm hMm_nn hMm_le z).1
      exact pow_le_pow_left₀ hnn (hQ_mono z hz hmn) 2
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmon_enn)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq_tend)
  have hlim_le :
      ∫⁻ z in D, ENNReal.ofReal (Real.exp (2 * eig * T) * pD D (2 * T) x z ^ 2) ≤
        ENNReal.ofReal (M_T * (Real.exp (-eig * T) * φ x) ^ 2) := by
    have hcongr :
        (∫⁻ z in D, ENNReal.ofReal (Real.exp (2 * eig * T) * pD D (2 * T) x z ^ 2)) =
          ∫⁻ z in D, ⨆ n : ℕ,
            ENNReal.ofReal (tiltedOp pD D φ eig T (f n) z ^ 2 * φ z ^ 2) :=
      setLIntegral_congr_fun hD_open.measurableSet fun z hz ↦ (hQ_sup z hz).symm
    rw [hcongr]
    have hmeas_seq : ∀ n, AEMeasurable
        (fun z ↦ ENNReal.ofReal (tiltedOp pD D φ eig T (f n) z ^ 2 * φ z ^ 2))
        (volume.restrict D) := fun n ↦
      (ENNReal.measurable_ofReal.comp
        (((tiltedOp_measurable hsys hD_open hφ_meas (hf_meas n)).pow_const 2).mul
          (hφ_meas.pow_const 2))).aemeasurable
    have hmono_ae : ∀ᵐ z ∂(volume.restrict D),
        Monotone (fun n ↦ ENNReal.ofReal (tiltedOp pD D φ eig T (f n) z ^ 2 * φ z ^ 2)) := by
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hz m n hmn
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      obtain ⟨Mm, hMm, hMm_nn, hMm_le⟩ := hf_bdd m
      have hnn := (tiltedOp_nonneg_le hsys hD_open hD_bdd hφ_meas hφ_pos
        ⟨M_φ, hMφ_pos, hMφ_bd⟩
        hφ_eigt hT (hf_meas m) hMm hMm_nn hMm_le z).1
      exact pow_le_pow_left₀ hnn (hQ_mono z hz hmn) 2
    rw [lintegral_iSup' hmeas_seq hmono_ae]
    exact iSup_le hQ_bound
  have hpD_int :
      IntegrableOn (fun z ↦ Real.exp (2 * eig * T) * pD D (2 * T) x z ^ 2) D volume := by
    have h2T : 0 < 2 * T := by positivity
    obtain ⟨C_2T, hC2T_pos, hC2T_bd⟩ := hsys.exists_upperBound h2T
    exact integrableOn_bounded_of_isBounded hD_bdd
      (measurable_const.mul
        ((hk.measurable.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).pow_const 2))
      (C := Real.exp (2 * eig * T) * C_2T ^ 2) (fun z _ ↦ by
        rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hk.nonneg h2T x z)
            ((hsys.killedFamily.le_ambient hD_open h2T x z).trans (hC2T_bd x z)) 2)
          (Real.exp_pos _).le)
      hD_open.measurableSet
  rw [← ofReal_integral_eq_lintegral_ofReal hpD_int
    (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))] at hlim_le
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlim_le
  have hdiag : (∫ z in D, Real.exp (2 * eig * T) * pD D (2 * T) x z ^ 2) =
      Real.exp (2 * eig * T) * pD D s x x := by
    rw [integral_const_mul]
    congr 1
    have hs_eq : s = 2 * T + 2 * T := by dsimp only [T]; ring
    rw [hs_eq, hk.chapmanKolmogorov (by positivity) (by positivity) x x]
    refine setIntegral_congr_fun hD_open.measurableSet fun z _ ↦ ?_
    rw [hk.symm (by positivity) z x, sq]
  rw [hdiag] at hreal_le
  have hmul_e := mul_le_mul_of_nonneg_left hreal_le (Real.exp_pos (-(2 * eig * T))).le
  have hlhs_e : Real.exp (-(2 * eig * T)) * (Real.exp (2 * eig * T) * pD D s x x) = pD D s x x := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hrhs_e :
      Real.exp (-(2 * eig * T)) * (M_T * (Real.exp (-eig * T) * φ x) ^ 2) =
        M_T * Real.exp (-eig * s) * φ x ^ 2 := by
    have hexp : Real.exp (-(2 * eig * T)) * Real.exp (-eig * T) ^ 2 = Real.exp (-eig * s) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp only [T]; ring
    calc Real.exp (-(2 * eig * T)) * (M_T * (Real.exp (-eig * T) * φ x) ^ 2)
        = M_T * (Real.exp (-(2 * eig * T)) * Real.exp (-eig * T) ^ 2) * φ x ^ 2 := by ring
      _ = M_T * Real.exp (-eig * s) * φ x ^ 2 := by rw [hexp]
  rwa [hlhs_e, hrhs_e] at hmul_e

end GroundStateNash

end ProbabilityTheory
