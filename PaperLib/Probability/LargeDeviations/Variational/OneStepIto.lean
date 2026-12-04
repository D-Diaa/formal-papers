module

public import PaperLib.Probability.LargeDeviations.Variational.ColeHopf
public import PaperLib.Probability.LargeDeviations.Variational.PicardODE
public import PaperLib.Probability.StochasticDifferentialEquation.CaratheodorySolution
public import TauCeti.Probability.BrownianMotion.UsualFiltration

import PaperLib.Probability.LargeDeviations.Variational.ItoSubstep
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Expectation-Only Second-Order Itô Step for Cole–Hopf Potentials

This module establishes the one-step expectation-only second-order Itô expansion
(`PaperLib.expectation_coleHopf_ito_step`) for smooth Cole–Hopf potentials
$V(u, x) = -\log (P_u \psi)(x)$ driven by a pathwise Picard feedback control
$v(s) = -\nabla V(b - s + \delta, X(s))$ on $[a, b]$:
$$\mathbb{E}_P\bigl[V(\delta, X(b)) - V(b - a + \delta, 0)\bigr] =
  -\frac{1}{2}\,\mathbb{E}_P\left[\int_{(a, b]} \sum_{k=1}^m v_k(r)^2\,\mathrm{d}r\right].$$

## Main results

* `PaperLib.expectation_coleHopf_ito_step`

## References

* M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*,
  Ann. Probab. **26** (1998), no. 4, 1641–1659, doi:10.1214/aop/1022855876.
* A. Budhiraja and P. Dupuis, *A variational representation for positive functionals of infinite
  dimensional Brownian motion*, Probab. Math. Statist. **20** (2000), no. 1, 39–61.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open PaperLib.MeasureTheory.Filtration
open scoped ENNReal NNReal

namespace PaperLib

/-- **Expectation-only second-order Itô step for Cole–Hopf potentials**:
on any interval `[a, b]` (`a < b`) with variance offset `δ > 0`, given an `ℱ a`-measurable family
of terminal weights `ψ ω` uniformly in `[α_lo, α_hi]` (`0 < α_lo`), there exist a uniformly bounded
continuous adapted feedback control `v` and its cumulative drift `z` on `[a, b]` satisfying the
exact Cole–Hopf expectation identity. -/
theorem expectation_coleHopf_ito_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hℱ : SatisfiesUsualConditions ℱ P)
    {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {a b : ℝ≥0} (hab : a < b) {δ α_lo α_hi : ℝ} (hδ : 0 < δ)
    (hα_lo : 0 < α_lo) (hα_le : α_lo ≤ α_hi)
    {ψ : Ω → (Fin m → ℝ) → ℝ}
    (hψ_aesm : ∀ ω, AEStronglyMeasurable (ψ ω) volume)
    (hψ_bdd : ∀ ω w, α_lo ≤ ψ ω w ∧ ψ ω w ≤ α_hi)
    (hψ_meas : ∀ u ∈ Set.Icc δ ((b : ℝ) - (a : ℝ) + δ), ∀ x : Fin m → ℝ,
      Measurable[ℱ a] (fun ω ↦ coleHopfPotential m (ψ ω) u x) ∧
      ∀ k : Fin m, Measurable[ℱ a] (fun ω ↦ coleHopfGrad m (ψ ω) u x k)) :
    ∃ (K : ℝ) (v z : ℝ≥0 → Ω → (Fin m → ℝ)),
      0 ≤ K ∧
      (∀ s ∈ Set.Icc a b, ∀ ω k, |v s ω k| ≤ K) ∧
      (∀ ω, ContinuousOn (fun s : ℝ≥0 ↦ v s ω) (Set.Icc a b)) ∧
      (∀ s ∈ Set.Icc a b, ∀ k, Measurable[ℱ s] (fun ω ↦ v s ω k)) ∧
      (∀ s ∈ Set.Icc a b, ∀ ω k, z s ω k = ∫ r in Set.Ioc a s, v r ω k ∂nnvolume) ∧
      (∀ ω, ContinuousOn (fun s : ℝ≥0 ↦ z s ω) (Set.Icc a b)) ∧
      (∀ s ∈ Set.Icc a b, ∀ k, Measurable[ℱ s] (fun ω ↦ z s ω k)) ∧
      (∫ ω, (coleHopfPotential m (ψ ω) δ (fun i ↦ z b ω i + (B i b ω - B i a ω)) -
          coleHopfPotential m (ψ ω) ((b : ℝ) - (a : ℝ) + δ) 0) ∂P =
        -(1 / 2 : ℝ) *
          ∫ ω, (∫ r in Set.Ioc a b, (∑ k : Fin m, (v r ω k) ^ 2) ∂nnvolume) ∂P) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let S : ℝ := (b : ℝ) - (a : ℝ) + δ
  have hab_r : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hδS : δ ≤ S := by dsimp only [S]; linarith
  obtain ⟨K, L, C₃, hK, hL, hC₃, hreg⟩ :=
    coleHopf_uniform_regularity m hδ hδS hα_lo hα_le
  let Nset : Set Ω := {ω | ¬ ∀ k : Fin m, Continuous (fun t ↦ B k t ω)}
  have hN_null : P Nset = 0 := by
    have hae : ∀ᵐ ω ∂P, ∀ k : Fin m, Continuous (fun t ↦ B k t ω) := ae_all_iff.mpr hB_cont
    rwa [ae_iff] at hae
  have hN_meas0 : MeasurableSet[ℱ 0] Nset := hℱ.2 Nset hN_null
  classical
  let Bc (k : Fin m) (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ Nset then 0 else B k t ω
  have hBc_cont (k : Fin m) (ω : Ω) : Continuous (fun t ↦ Bc k t ω) := by
    by_cases hω : ω ∈ Nset
    · simpa [Bc, hω] using continuous_const
    · simpa [Bc, hω] using not_not.mp hω k
  have hBc_meas (k : Fin m) (t : ℝ≥0) : Measurable[ℱ t] (Bc k t) :=
    Measurable.ite (ℱ.mono bot_le Nset hN_meas0) (@measurable_const _ _ _ (ℱ t) _)
      ((hB.coord_isFilteredPreBrownianReal k).adapted t)
  have hBc_ae : ∀ᵐ ω ∂P, ∀ k t, Bc k t ω = B k t ω := by
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω k t
    simp [Bc, show ω ∉ Nset from hω]
  let uTime (r : ℝ) : ℝ := (b : ℝ) - r + δ
  have huTime_mem (r : ℝ) (hr : r ∈ Set.Icc (a : ℝ) (b : ℝ)) : uTime r ∈ Set.Icc δ S := by
    dsimp only [uTime, S]; constructor <;> linarith [hr.1, hr.2]
  let F_ode (r : ℝ≥0) (ω : Ω) (x : Fin m → ℝ) (k : Fin m) : ℝ :=
    -coleHopfGrad m (ψ ω) (uTime (r : ℝ)) (fun i ↦ x i + (Bc i r ω - Bc i a ω)) k
  have hF_bdd (ω : Ω) (r : ℝ) (hr : r ∈ Set.Icc (a : ℝ) (b : ℝ))
      (x : Fin m → ℝ) (k : Fin m) : |F_ode r.toNNReal ω x k| ≤ K := by
    have hr_eq : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (a.coe_nonneg.trans hr.1)
    dsimp only [F_ode]
    rw [hr_eq, abs_neg]
    exact (hreg (ψ ω) (hψ_aesm ω) (hψ_bdd ω)).1 (uTime r) (huTime_mem r hr) _ k
  have hF_lip (ω : Ω) (r : ℝ) (hr : r ∈ Set.Icc (a : ℝ) (b : ℝ))
      (x y : Fin m → ℝ) (k : Fin m) :
      |F_ode r.toNNReal ω x k - F_ode r.toNNReal ω y k| ≤ L * ∑ i : Fin m, |x i - y i| := by
    have hr_eq : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (a.coe_nonneg.trans hr.1)
    dsimp only [F_ode]
    rw [hr_eq]
    have hneg :
        -coleHopfGrad m (ψ ω) (uTime r) (fun i ↦ x i + (Bc i r.toNNReal ω - Bc i a ω)) k -
        -coleHopfGrad m (ψ ω) (uTime r) (fun i ↦ y i + (Bc i r.toNNReal ω - Bc i a ω)) k =
        -(coleHopfGrad m (ψ ω) (uTime r) (fun i ↦ x i + (Bc i r.toNNReal ω - Bc i a ω)) k -
          coleHopfGrad m (ψ ω) (uTime r) (fun i ↦ y i + (Bc i r.toNNReal ω - Bc i a ω)) k) := by
      ring
    rw [hneg, abs_neg]
    have h1 := (hreg (ψ ω) (hψ_aesm ω) (hψ_bdd ω)).2.1 (uTime r) (huTime_mem r hr)
      (fun i ↦ x i + (Bc i r.toNNReal ω - Bc i a ω))
      (fun i ↦ y i + (Bc i r.toNNReal ω - Bc i a ω)) k
    simpa only [add_sub_add_right_eq_sub] using h1
  have hF_cont (ω : Ω) (x : Fin m → ℝ) :
      ContinuousOn (fun r : ℝ ↦ F_ode r.toNNReal ω x) (Set.Icc (a : ℝ) (b : ℝ)) := by
    rw [continuousOn_pi]
    intro k
    rw [Metric.continuousOn_iff]
    intro r₀ hr₀ ε hε
    have hBc_c (i : Fin m) : Continuous (fun r : ℝ ↦ Bc i r.toNNReal ω) :=
      (hBc_cont i ω).comp continuous_real_toNNReal
    have hdel_b (i : Fin m) :=
      (Metric.continuous_iff.mp (hBc_c i)) r₀ (ε / (2 * ((m : ℝ) * L + 1))) (by positivity)
    choose δi hδi_pos hδi_bd using hdel_b
    let δ_t : ℝ := ε / (2 * (L + 1))
    have hδ_t_pos : 0 < δ_t := by positivity
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨k, Finset.mem_univ k⟩
    let δ_all : ℝ := min δ_t (Finset.univ.inf' hne δi)
    have hδ_all_pos : 0 < δ_all := by
      refine lt_min hδ_t_pos ?_
      rw [Finset.lt_inf'_iff]; intro i _; exact hδi_pos i
    refine ⟨δ_all, hδ_all_pos, fun r hr hdist ↦ ?_⟩
    have hr_eq : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (a.coe_nonneg.trans hr.1)
    have hr0_eq : (r₀.toNNReal : ℝ) = r₀ := Real.coe_toNNReal r₀ (a.coe_nonneg.trans hr₀.1)
    have hregω := hreg (ψ ω) (hψ_aesm ω) (hψ_bdd ω)
    rw [Real.dist_eq]
    dsimp only [F_ode]
    rw [hr_eq, hr0_eq]
    set Xr := fun i ↦ x i + (Bc i r.toNNReal ω - Bc i a ω)
    set Xr0 := fun i ↦ x i + (Bc i r₀.toNNReal ω - Bc i a ω)
    have h1 : |-coleHopfGrad m (ψ ω) (uTime r) Xr k -
        -coleHopfGrad m (ψ ω) (uTime r₀) Xr0 k| ≤
        |coleHopfGrad m (ψ ω) (uTime r) Xr k - coleHopfGrad m (ψ ω) (uTime r) Xr0 k| +
        |coleHopfGrad m (ψ ω) (uTime r) Xr0 k - coleHopfGrad m (ψ ω) (uTime r₀) Xr0 k| := by
      calc |-coleHopfGrad m (ψ ω) (uTime r) Xr k - -coleHopfGrad m (ψ ω) (uTime r₀) Xr0 k|
          = |-(coleHopfGrad m (ψ ω) (uTime r) Xr k -
              coleHopfGrad m (ψ ω) (uTime r₀) Xr0 k)| := by ring_nf
        _ = |coleHopfGrad m (ψ ω) (uTime r) Xr k - coleHopfGrad m (ψ ω) (uTime r₀) Xr0 k| :=
            abs_neg _
        _ ≤ _ := abs_sub_le _ _ _
    have hp1 : |coleHopfGrad m (ψ ω) (uTime r) Xr k -
        coleHopfGrad m (ψ ω) (uTime r) Xr0 k| ≤ ε / 2 := by
      calc |coleHopfGrad m (ψ ω) (uTime r) Xr k - coleHopfGrad m (ψ ω) (uTime r) Xr0 k|
          ≤ L * ∑ i : Fin m, |Xr i - Xr0 i| := hregω.2.1 (uTime r) (huTime_mem r hr) Xr Xr0 k
        _ = L * ∑ i : Fin m, |Bc i r.toNNReal ω - Bc i r₀.toNNReal ω| := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [Xr, Xr0]; ring_nf
        _ ≤ L * ∑ _i : Fin m, (ε / (2 * ((m : ℝ) * L + 1))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hL
            have hdi : dist r r₀ < δi i :=
              hdist.trans_le ((min_le_right _ _).trans (Finset.inf'_le δi (Finset.mem_univ i)))
            exact (Real.dist_eq _ _ ▸ hδi_bd i r hdi).le
        _ = ((m : ℝ) * L) / ((m : ℝ) * L + 1) * (ε / 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [show (m : ℝ) * L + 1 ≠ 0 by positivity]
        _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity)).mpr (by linarith)) (half_pos hε).le
        _ = ε / 2 := one_mul _
    have hp2 : |coleHopfGrad m (ψ ω) (uTime r) Xr0 k -
        coleHopfGrad m (ψ ω) (uTime r₀) Xr0 k| < ε / 2 := by
      have hlip_t := hregω.2.2.1 (uTime r₀) (huTime_mem r₀ hr₀) (uTime r) (huTime_mem r hr) Xr0 k
      have hu_sub : |uTime r - uTime r₀| = |r - r₀| := by
        dsimp only [uTime]; rw [show (b : ℝ) - r + δ - ((b : ℝ) - r₀ + δ) = -(r - r₀) by ring,
          abs_neg]
      rw [hu_sub] at hlip_t
      have hdt : |r - r₀| < δ_t := by
        simpa only [Real.dist_eq] using hdist.trans_le (min_le_left _ _)
      calc |coleHopfGrad m (ψ ω) (uTime r) Xr0 k - coleHopfGrad m (ψ ω) (uTime r₀) Xr0 k|
          ≤ L * |r - r₀| := hlip_t
        _ ≤ (L + 1) * |r - r₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (L + 1) * δ_t := mul_lt_mul_of_pos_left hdt (by positivity)
        _ = ε / 2 := by dsimp only [δ_t]; field_simp [show L + 1 ≠ 0 by positivity]
    linarith
  have hF_meas (r : ℝ≥0) (hr : r ∈ Set.Icc a b) (x : Fin m → ℝ) (k : Fin m) :
      Measurable[ℱ r] (fun ω ↦ F_ode r ω x k) := by
    have hr_r : (r : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) :=
      ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
    have hX_m : Measurable[ℱ r] (fun ω i ↦ x i + (Bc i r ω - Bc i a ω)) := by
      let _ : MeasurableSpace Ω := ℱ r
      exact measurable_pi_iff.mpr fun i ↦
        measurable_const.add ((hBc_meas i r).sub ((hBc_meas i a).mono (ℱ.mono hr.1) le_rfl))
    exact (measurable_caratheodory_of_lipschitz (m₀ := ℱ r) hL
      (fun y ↦ ((hψ_meas (uTime (r : ℝ)) (huTime_mem (r : ℝ) hr_r) y).2 k).mono
        (ℱ.mono hr.1) le_rfl)
      (fun ω y₁ y₂ ↦ (hreg (ψ ω) (hψ_aesm ω) (hψ_bdd ω)).2.1 (uTime (r : ℝ))
        (huTime_mem (r : ℝ) hr_r) y₁ y₂ k) hX_m).neg
  let z (s : ℝ≥0) (ω : Ω) : Fin m → ℝ :=
    picardSol (a : ℝ) (fun r x ↦ F_ode r.toNNReal ω x) (s : ℝ)
  let v (s : ℝ≥0) (ω : Ω) : Fin m → ℝ := F_ode s ω (z s ω)
  have hz_cont (ω : Ω) : ContinuousOn (fun s : ℝ≥0 ↦ z s ω) (Set.Icc a b) := by
    have hc := continuousOn_picardSol hK hL (hF_cont ω) (hF_bdd ω) (hF_lip ω)
    exact hc.comp NNReal.continuous_coe.continuousOn fun s hs ↦
      ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  have hv_cont (ω : Ω) : ContinuousOn (fun s : ℝ≥0 ↦ v s ω) (Set.Icc a b) := by
    have hc_z := continuousOn_picardSol hK hL (hF_cont ω) (hF_bdd ω) (hF_lip ω)
    have hc_F := continuousOn_comp_lipschitz hL (hF_cont ω) (hF_lip ω) hc_z
    have hcomp := hc_F.comp NNReal.continuous_coe.continuousOn fun s (hs : s ∈ Set.Icc a b) ↦
      (⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩ : (s : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ))
    refine hcomp.congr fun s _ ↦ ?_
    simp [v, z]
  have hz_meas (s : ℝ≥0) (hs : s ∈ Set.Icc a b) : Measurable[ℱ s] (fun ω ↦ z s ω) :=
    measurable_picardSol hK hL hF_cont hF_bdd hF_lip hF_meas hs
  have hv_meas (s : ℝ≥0) (hs : s ∈ Set.Icc a b) (k : Fin m) :
      Measurable[ℱ s] (fun ω ↦ v s ω k) := by
    have hs_r : (s : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) :=
      ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
    refine measurable_caratheodory_of_lipschitz (m₀ := ℱ s) hL
      (fun x ↦ hF_meas s hs x k)
      (fun ω x y ↦ by
        have h := hF_lip ω (s : ℝ) hs_r x y k
        simpa only [Real.toNNReal_coe] using h)
      (hz_meas s hs)
  have hv_bdd (s : ℝ≥0) (hs : s ∈ Set.Icc a b) (ω : Ω) (k : Fin m) : |v s ω k| ≤ K := by
    have hs_r : (s : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) :=
      ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
    simpa only [v, Real.toNNReal_coe] using hF_bdd ω (s : ℝ) hs_r (z s ω) k
  have hz_int_real (ω : Ω) (s : ℝ≥0) (hs : s ∈ Set.Icc a b) (k : Fin m) :
      z s ω k = ∫ r in (a : ℝ)..(s : ℝ), v r.toNNReal ω k := by
    have hs_r : (s : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) :=
      ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
    have heq := picardSol_eq_integral hK hL (hF_cont ω) (hF_bdd ω) (hF_lip ω) hs_r k
    have hrw : ∫ r in (a : ℝ)..(s : ℝ), F_ode r.toNNReal ω
        (picardSol (a : ℝ) (fun u x ↦ F_ode u.toNNReal ω x) r) k =
        ∫ r in (a : ℝ)..(s : ℝ), v r.toNNReal ω k := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le (by exact_mod_cast hs.1)] at hr
      have hr_eq : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (a.coe_nonneg.trans hr.1)
      simp only [v, z, hr_eq]
    rw [show z s ω k = picardSol (a : ℝ) (fun r x ↦ F_ode r.toNNReal ω x) (s : ℝ) k from rfl,
      heq, hrw]
  have hz_eq_int (s : ℝ≥0) (hs : s ∈ Set.Icc a b) (ω : Ω) (k : Fin m) :
      z s ω k = ∫ r in Set.Ioc a s, v r ω k ∂nnvolume := by
    rw [hz_int_real ω s hs k, intervalIntegral_eq_setIntegral_nnvolume hs.1 (fun r ↦ v r ω k)]
  have hz_a (ω : Ω) (k : Fin m) : z a ω k = 0 :=
    picardSol_zero (by exact_mod_cast hab.le) hK hL (hF_cont ω) (hF_bdd ω) (hF_lip ω) k
  let X (s : ℝ≥0) (ω : Ω) (i : Fin m) : ℝ := z s ω i + (Bc i s ω - Bc i a ω)
  have hX_meas (s : ℝ≥0) (hs : s ∈ Set.Icc a b) : Measurable[ℱ s] (fun ω ↦ X s ω) := by
    let _ : MeasurableSpace Ω := ℱ s
    exact measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp (hz_meas s hs)).add
        ((hBc_meas i s).sub ((hBc_meas i a).mono (ℱ.mono hs.1) le_rfl))
  have hV_lip (ω : Ω) (u : ℝ) (hu : u ∈ Set.Icc δ S) (x y : Fin m → ℝ) :
      |coleHopfPotential m (ψ ω) u x - coleHopfPotential m (ψ ω) u y| ≤
        K * ∑ k : Fin m, |x k - y k| := by
    have hregω := hreg (ψ ω) (hψ_aesm ω) (hψ_bdd ω)
    have hu_pos : 0 < u := lt_of_lt_of_le hδ hu.1
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ coleHopfPotential m (ψ ω) u (y + t • (x - y)))
      (f' := fun t : ℝ ↦ ∑ k : Fin m,
        coleHopfGrad m (ψ ω) u (y + t • (x - y)) k * (x - y) k)
      (s := Set.Icc 0 1) (C := K * ∑ k : Fin m, |x k - y k|)
      (fun t _ ↦ (hasDerivAt_coleHopfPotential_dir (hψ_aesm ω) hα_lo (hψ_bdd ω) hu_pos y (x - y)
        t).hasDerivWithinAt)
      (fun t _ ↦ by
        rw [Real.norm_eq_abs]
        calc |∑ k : Fin m, coleHopfGrad m (ψ ω) u (y + t • (x - y)) k * (x - y) k|
            ≤ ∑ k : Fin m, |coleHopfGrad m (ψ ω) u (y + t • (x - y)) k * (x - y) k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin m, K * |x k - y k| := Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hregω.1 u hu _ k) (abs_nonneg _)
          _ = K * ∑ k : Fin m, |x k - y k| := (Finset.mul_sum _ _ _).symm)
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simpa only [one_smul, zero_smul, add_sub_cancel, add_zero, Real.norm_eq_abs, sub_zero,
      abs_one, mul_one] using hmv
  have hV_bdd (ω : Ω) (u : ℝ) (hu : u ∈ Set.Icc δ S) (x : Fin m → ℝ) :
      |coleHopfPotential m (ψ ω) u x| ≤ max |Real.log α_lo| |Real.log α_hi| := by
    have hb := heatSemigroup_bounds (hψ_aesm ω) (hψ_bdd ω) (lt_of_lt_of_le hδ hu.1) x
    rw [coleHopfPotential_def, abs_neg]
    have hlog1 : Real.log α_lo ≤ Real.log (heatSemigroup m (ψ ω) u x) :=
      Real.log_le_log hα_lo hb.1
    have hlog2 : Real.log (heatSemigroup m (ψ ω) u x) ≤ Real.log α_hi :=
      Real.log_le_log (lt_of_lt_of_le hα_lo hb.1) hb.2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log α_lo), le_max_left |Real.log α_lo| |Real.log α_hi|]
    · linarith [le_abs_self (Real.log α_hi), le_max_right |Real.log α_lo| |Real.log α_hi|]
  have hV_int (s : ℝ≥0) (hs : s ∈ Set.Icc a b) :
      Integrable (fun ω ↦ coleHopfPotential m (ψ ω) (uTime (s : ℝ)) (X s ω)) P := by
    have hs_r : (s : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) :=
      ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
    have hm : Measurable[ℱ s] (fun ω ↦ coleHopfPotential m (ψ ω) (uTime (s : ℝ)) (X s ω)) :=
      measurable_caratheodory_of_lipschitz (m₀ := ℱ s) hK
        (fun x ↦ ((hψ_meas (uTime (s : ℝ)) (huTime_mem (s : ℝ) hs_r) x).1).mono
          (ℱ.mono hs.1) le_rfl)
        (fun ω x y ↦ hV_lip ω (uTime (s : ℝ)) (huTime_mem (s : ℝ) hs_r) x y)
        (hX_meas s hs)
    exact Integrable.of_bound (hm.mono (ℱ.le s) le_rfl).aestronglyMeasurable
      (max |Real.log α_lo| |Real.log α_hi|)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact hV_bdd ω (uTime (s : ℝ)) (huTime_mem (s : ℝ) hs_r) (X s ω))
  -- Telescope over `M + 1` uniform sub-steps and send `M → ∞`.
  let Cg3 : ℝ := ∫ w : ℝ, |w| ^ 3 ∂(gaussianReal 0 1)
  have hCg3_nn : 0 ≤ Cg3 := integral_nonneg fun _ ↦ by positivity
  let C_err : ℝ :=
    (m : ℝ) * K * L * ((b : ℝ) - (a : ℝ) + 1) * (1 + (m : ℝ) * K + (m : ℝ)) +
    (1 / 2 : ℝ) * (m : ℝ) ^ 2 * L * (2 * K * (Real.sqrt ((b : ℝ) - (a : ℝ)) + 1) +
      K ^ 2 * ((b : ℝ) - (a : ℝ) + 1)) +
    C₃ * (((b : ℝ) - (a : ℝ) + 1) + ((m : ℝ) * K * ((b : ℝ) - (a : ℝ) + 1) + (m : ℝ)) +
      4 * ((m : ℝ) * K) ^ 3 * ((b : ℝ) - (a : ℝ) + 1) ^ 2 +
      4 * (m : ℝ) ^ 3 * Cg3)
  have hC_err_nn : 0 ≤ C_err := by
    have : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab_r.le
    dsimp only [C_err]; positivity
  let lhs : ℝ := ∫ ω, (coleHopfPotential m (ψ ω) δ (X b ω) -
      coleHopfPotential m (ψ ω) ((b : ℝ) - (a : ℝ) + δ) 0) ∂P
  let rhs : ℝ := -(1 / 2 : ℝ) *
    ∫ ω, (∫ r in Set.Ioc a b, (∑ k : Fin m, (v r ω k) ^ 2) ∂nnvolume) ∂P
  let riemE (M : ℕ) : ℝ :=
    -(1 / 2 : ℝ) *
      ∑ j : Fin (M + 1), (((b : ℝ) - (a : ℝ)) / ((M + 1 : ℕ) : ℝ)) *
        ∫ ω, (∑ k : Fin m,
          (v (a + (j : ℕ) • ((b - a) / ((M + 1 : ℕ) : ℝ≥0))) ω k) ^ 2) ∂P
  have ht_lhs : Tendsto riemE atTop (𝓝 lhs) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((C_err * ((b : ℝ) - (a : ℝ)) *
      Real.sqrt ((b : ℝ) - (a : ℝ)) / ε) ^ 2)
    refine ⟨M₀, fun M hM ↦ ?_⟩
    let N : ℕ := M + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let stepNN : ℝ≥0 := (b - a) / (N : ℝ≥0)
    let pt (j : ℕ) : ℝ≥0 := a + j • stepNN
    have hstep_coe : (stepNN : ℝ) = ((b : ℝ) - (a : ℝ)) / (N : ℝ) := by
      simp [stepNN, NNReal.coe_sub hab.le]
    have hpt_coe (j : ℕ) :
        (pt j : ℝ) = (a : ℝ) + (j : ℝ) * (((b : ℝ) - (a : ℝ)) / (N : ℝ)) := by
      simp [pt, hstep_coe]
    have hpt_sub (j : ℕ) :
        (pt (j + 1) : ℝ) - (pt j : ℝ) = ((b : ℝ) - (a : ℝ)) / (N : ℝ) := by
      rw [hpt_coe (j + 1), hpt_coe j]; push_cast; ring
    have hpt_mono (j : ℕ) : pt j ≤ pt (j + 1) := by
      have hnn : 0 ≤ ((b : ℝ) - (a : ℝ)) / (N : ℝ) := by
        have := sub_nonneg.mpr hab_r.le; positivity
      exact_mod_cast (by linarith [hpt_sub j, hnn] : (pt j : ℝ) ≤ (pt (j + 1) : ℝ))
    have hpt_ge_a (j : ℕ) : a ≤ pt j := le_self_add
    have hpt_le_b (j : ℕ) (hj : j ≤ N) : pt j ≤ b := by
      have hj' : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
      have : (pt j : ℝ) ≤ (b : ℝ) := by
        rw [hpt_coe j]
        have hdiv : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hj'
        nlinarith [show (j : ℝ) * (((b : ℝ) - (a : ℝ)) / (N : ℝ)) =
          ((j : ℝ) / (N : ℝ)) * ((b : ℝ) - (a : ℝ)) by ring, sub_pos.mpr hab_r]
      exact_mod_cast this
    have hpt0 : pt 0 = a := by simp [pt]
    have hptN : pt N = b := by
      apply NNReal.eq
      rw [hpt_coe N]; field_simp [hN_pos.ne']; ring
    have hXa (ω : Ω) : X a ω = 0 := by ext i; simp [X, hz_a ω i]
    have htele : lhs = ∑ j : Fin N,
        ∫ ω, (coleHopfPotential m (ψ ω) (uTime (pt (j.1 + 1) : ℝ)) (X (pt (j.1 + 1)) ω) -
          coleHopfPotential m (ψ ω) (uTime (pt j.1 : ℝ)) (X (pt j.1) ω)) ∂P := by
      rw [← integral_finsetSum Finset.univ fun j _ ↦
        (hV_int (pt (j.1 + 1)) ⟨hpt_ge_a _, hpt_le_b _ j.isLt⟩).sub
          (hV_int (pt j.1) ⟨hpt_ge_a _, hpt_le_b _ j.isLt.le⟩)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      symm
      dsimp only
      rw [Fin.sum_univ_eq_sum_range (fun j ↦
        coleHopfPotential m (ψ ω) (uTime (pt (j + 1) : ℝ)) (X (pt (j + 1)) ω) -
          coleHopfPotential m (ψ ω) (uTime (pt j : ℝ)) (X (pt j) ω)) N,
        Finset.sum_range_sub (fun j ↦
          coleHopfPotential m (ψ ω) (uTime (pt j : ℝ)) (X (pt j) ω)) N,
        hptN, hpt0, hXa ω]
      simp [uTime]
    rw [Real.dist_eq, abs_sub_comm]
    have hdiff : lhs - riemE M = ∑ j : Fin N,
        (∫ ω, (coleHopfPotential m (ψ ω) (uTime (pt (j.1 + 1) : ℝ)) (X (pt (j.1 + 1)) ω) -
            coleHopfPotential m (ψ ω) (uTime (pt j.1 : ℝ)) (X (pt j.1) ω)) ∂P +
          (1 / 2 : ℝ) * ((pt (j.1 + 1) : ℝ) - (pt j.1 : ℝ)) *
            ∫ ω, (∑ k : Fin m, (v (pt j.1) ω k) ^ 2) ∂P) := by
      rw [htele]
      dsimp only [riemE]
      rw [neg_mul, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpt_sub j.1]; dsimp only [pt, stepNN, N]; ring
    rw [hdiff]
    have hbd_sum : |∑ j : Fin N,
        (∫ ω, (coleHopfPotential m (ψ ω) (uTime (pt (j.1 + 1) : ℝ)) (X (pt (j.1 + 1)) ω) -
            coleHopfPotential m (ψ ω) (uTime (pt j.1 : ℝ)) (X (pt j.1) ω)) ∂P +
          (1 / 2 : ℝ) * ((pt (j.1 + 1) : ℝ) - (pt j.1 : ℝ)) *
            ∫ ω, (∑ k : Fin m, (v (pt j.1) ω k) ^ 2) ∂P)| ≤
        C_err * ((b : ℝ) - (a : ℝ)) * Real.sqrt ((b : ℝ) - (a : ℝ)) /
          Real.sqrt (N : ℝ) := by
      calc _ ≤ ∑ j : Fin N,
              |∫ ω, (coleHopfPotential m (ψ ω) (uTime (pt (j.1 + 1) : ℝ))
                    (X (pt (j.1 + 1)) ω) -
                  coleHopfPotential m (ψ ω) (uTime (pt j.1 : ℝ)) (X (pt j.1) ω)) ∂P +
                (1 / 2 : ℝ) * ((pt (j.1 + 1) : ℝ) - (pt j.1 : ℝ)) *
                  ∫ ω, (∑ k : Fin m, (v (pt j.1) ω k) ^ 2) ∂P| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin N,
              (C_err * (((b : ℝ) - (a : ℝ)) / (N : ℝ)) *
                Real.sqrt (((b : ℝ) - (a : ℝ)) / (N : ℝ))) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hb_j := coleHopf_substep_expectation_bound hB hBc_cont hBc_meas hBc_ae hab hδ
              hα_lo hK hL hC₃ hψ_aesm hψ_bdd hψ_meas
              (fun ω ↦ hreg (ψ ω) (hψ_aesm ω) (hψ_bdd ω))
              (fun _ _ _ _ ↦ rfl) hv_bdd hv_cont hv_meas hz_meas
              (fun ω s₁ hs₁ s₀ hs₀ k ↦
                picardSol_lipschitz hK hL (hF_cont ω) (hF_bdd ω) (hF_lip ω)
                  ⟨by exact_mod_cast hs₁.1, by exact_mod_cast hs₁.2⟩
                  ⟨by exact_mod_cast hs₀.1, by exact_mod_cast hs₀.2⟩ k)
              hz_int_real hV_int (hpt_ge_a j.1) (hpt_mono j.1) (hpt_le_b (j.1 + 1) j.isLt)
            simpa only [hpt_sub j.1] using hb_j
        _ = (N : ℝ) * (C_err * (((b : ℝ) - (a : ℝ)) / (N : ℝ)) *
              (Real.sqrt ((b : ℝ) - (a : ℝ)) / Real.sqrt (N : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Real.sqrt_div (sub_nonneg.mpr hab_r.le)]
        _ = C_err * ((b : ℝ) - (a : ℝ)) * Real.sqrt ((b : ℝ) - (a : ℝ)) /
              Real.sqrt (N : ℝ) := by
            field_simp [hN_pos.ne']
    refine hbd_sum.trans_lt ?_
    have hsq_gt :
        (C_err * ((b : ℝ) - (a : ℝ)) *
          Real.sqrt ((b : ℝ) - (a : ℝ)) / ε) ^ 2 < (N : ℝ) := by
      calc _ < (M₀ : ℝ) := hM₀
        _ ≤ (M : ℝ) := by exact_mod_cast hM
        _ < (N : ℝ) := by dsimp only [N]; push_cast; linarith
    have hlt_sqrt : C_err * ((b : ℝ) - (a : ℝ)) * Real.sqrt ((b : ℝ) - (a : ℝ)) / ε <
        Real.sqrt (N : ℝ) := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_gt
      rwa [Real.sqrt_sq (by have := sub_nonneg.mpr hab_r.le; positivity)] at h1
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hN_pos)]
    exact ((div_lt_iff₀ hε).mp hlt_sqrt).trans_eq (mul_comm _ _)
  have ht_rhs : Tendsto riemE atTop (𝓝 rhs) := by
    let gridPt (M : ℕ) (j : Fin (M + 1)) : ℝ≥0 :=
      a + (j : ℕ) • ((b - a) / ((M + 1 : ℕ) : ℝ≥0))
    have hgrid_coe (M : ℕ) (j : Fin (M + 1)) :
        (gridPt M j : ℝ) =
          (a : ℝ) + ((j : ℕ) : ℝ) * (((b : ℝ) - (a : ℝ)) / ((M + 1 : ℕ) : ℝ)) := by
      simp [gridPt, NNReal.coe_sub hab.le]
    have hgrid_mem (M : ℕ) (j : Fin (M + 1)) : gridPt M j ∈ Set.Icc a b := by
      refine ⟨le_self_add, ?_⟩
      have hN_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      have hle : ((j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hN_pos).mpr (by exact_mod_cast j.isLt.le)
      have : (gridPt M j : ℝ) ≤ (b : ℝ) := by
        rw [hgrid_coe]
        nlinarith [show ((j : ℕ) : ℝ) * (((b : ℝ) - (a : ℝ)) / ((M + 1 : ℕ) : ℝ)) =
          (((j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * ((b : ℝ) - (a : ℝ)) by ring,
          sub_pos.mpr hab_r]
      exact_mod_cast this
    have hv_sq_int (M : ℕ) (j : Fin (M + 1)) :
        Integrable (fun ω ↦ ∑ k : Fin m, (v (gridPt M j) ω k) ^ 2) P :=
      integrable_finsetSum Finset.univ fun k _ ↦
        Integrable.of_bound
          (((hv_meas (gridPt M j) (hgrid_mem M j) k).mono (ℱ.le _) le_rfl).pow_const
            2).aestronglyMeasurable (K ^ 2)
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd _ (hgrid_mem M j) ω k) 2)
    let gM (M : ℕ) (ω : Ω) : ℝ :=
      (((b : ℝ) - (a : ℝ)) / ((M + 1 : ℕ) : ℝ)) *
        ∑ j : Fin (M + 1), ∑ k : Fin m, (v (gridPt M j) ω k) ^ 2
    let gLim (ω : Ω) : ℝ := ∫ r in Set.Ioc a b, (∑ k : Fin m, (v r ω k) ^ 2) ∂nnvolume
    have hgM_int (M : ℕ) : Integrable (gM M) P :=
      Integrable.const_mul (integrable_finsetSum Finset.univ fun j _ ↦ hv_sq_int M j) _
    have hriem_eq (M : ℕ) : riemE M = -(1 / 2 : ℝ) * ∫ ω, gM M ω ∂P := by
      dsimp only [riemE, gM, gridPt]
      congr 1
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hv_sq_int M j,
        Finset.mul_sum]
    have hpt_lim (ω : Ω) : Tendsto (fun M ↦ gM M ω) atTop (𝓝 (gLim ω)) := by
      have hφ_c : ContinuousOn (fun r : ℝ ↦ ∑ k : Fin m, (v r.toNNReal ω k) ^ 2)
          (Set.Icc (a : ℝ) (b : ℝ)) :=
        continuousOn_finsetSum Finset.univ fun k _ ↦
          ((continuousOn_pi.mp (hv_cont ω) k).comp continuous_real_toNNReal.continuousOn
            fun r (hr : r ∈ Set.Icc (a : ℝ) (b : ℝ)) ↦ by
              have hr_eq : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (a.coe_nonneg.trans hr.1)
              exact ⟨by exact_mod_cast (hr_eq.symm ▸ hr.1),
                by exact_mod_cast (hr_eq.symm ▸ hr.2)⟩).pow 2
      have htr := tendsto_riemannSum_intervalIntegral (by exact_mod_cast hab.le) hφ_c
      rw [intervalIntegral_eq_setIntegral_nnvolume hab.le
        (fun r ↦ ∑ k : Fin m, (v r ω k) ^ 2)] at htr
      refine htr.congr fun M ↦ ?_
      dsimp only [gM]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : gridPt M j =
          ((a : ℝ) + ((j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) *
            ((b : ℝ) - (a : ℝ))).toNNReal := by
        apply NNReal.eq
        have hnn : 0 ≤ (a : ℝ) +
            ((j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) := by
          have := sub_nonneg.mpr hab_r.le; positivity
        rw [Real.coe_toNNReal _ hnn, hgrid_coe M j]
        ring
      rw [harg]
    have hdom_gM (M : ℕ) (ω : Ω) :
        ‖gM M ω‖ ≤ ((b : ℝ) - (a : ℝ)) * (m : ℝ) * K ^ 2 := by
      dsimp only [gM]
      have hN_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by have := sub_nonneg.mpr hab_r.le; positivity),
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hsum_bd : ∑ j : Fin (M + 1), ∑ k : Fin m, (v (gridPt M j) ω k) ^ 2 ≤
          ((M + 1 : ℕ) : ℝ) * ((m : ℝ) * K ^ 2) := by
        calc _ ≤ ∑ _j : Fin (M + 1), ∑ _k : Fin m, K ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
                simpa only [sq_abs] using
                  pow_le_pow_left₀ (abs_nonneg _) (hv_bdd _ (hgrid_mem M j) ω k) 2
          _ = ((M + 1 : ℕ) : ℝ) * ((m : ℝ) * K ^ 2) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (((b : ℝ) - (a : ℝ)) / ((M + 1 : ℕ) : ℝ)) * _
          ≤ (((b : ℝ) - (a : ℝ)) / ((M + 1 : ℕ) : ℝ)) *
              (((M + 1 : ℕ) : ℝ) * ((m : ℝ) * K ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_bd (by have := sub_nonneg.mpr hab_r.le; positivity)
        _ = ((b : ℝ) - (a : ℝ)) * (m : ℝ) * K ^ 2 := by field_simp [hN_pos.ne']
    have hdct := tendsto_integral_of_dominated_convergence
      (fun _ : Ω ↦ ((b : ℝ) - (a : ℝ)) * (m : ℝ) * K ^ 2)
      (fun M ↦ (hgM_int M).aestronglyMeasurable) (integrable_const _)
      (fun M ↦ .of_forall fun ω ↦ hdom_gM M ω) (.of_forall hpt_lim)
    exact (hdct.const_mul (-(1 / 2 : ℝ))).congr fun M ↦ (hriem_eq M).symm
  have hlhs_eq_rhs : lhs = rhs := tendsto_nhds_unique ht_lhs ht_rhs
  have hlhs_B : lhs = ∫ ω, (coleHopfPotential m (ψ ω) δ
        (fun i ↦ z b ω i + (B i b ω - B i a ω)) -
      coleHopfPotential m (ψ ω) ((b : ℝ) - (a : ℝ) + δ) 0) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hBc_ae] with ω hω
    have heq : X b ω = fun i ↦ z b ω i + (B i b ω - B i a ω) := by
      ext i; simp only [X, hω]
    rw [heq]
  exact ⟨K, v, z, hK, hv_bdd, hv_cont, hv_meas, hz_eq_int, hz_cont,
    fun s hs k ↦ (measurable_pi_apply k).comp (hz_meas s hs), hlhs_B.symm.trans hlhs_eq_rhs⟩

end PaperLib
