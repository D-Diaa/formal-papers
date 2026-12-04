module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.RenormCov
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.WickExpansion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Feynman–Kac Path Noise Kernel, White-Noise Fubini, and KPZ Counterterms

This module connects the smooth mollified white noise $\xi_\varepsilon$ along a Brownian path to
the white-noise evaluation $W(\varphi_{\varepsilon, t, x, \gamma})$ and defines the deterministic
KPZ BPHZ counterterms and Feynman–Kac renormalization weights:

* `ProbabilityTheory.KpzColeHopf.pathNoiseKernel` and `pathQuad`: the Brownian-path test function
  $\varphi_{\varepsilon, t, x, \gamma}$ and quadratic self-interaction $Q_\varepsilon(t, \gamma)$.
* `ProbabilityTheory.KpzColeHopf.integral_pathNoiseKernel_mul` and
  `half_integral_pathNoiseKernel_sq`: $L^2$ inner-product and norm identities.
* `ProbabilityTheory.KpzColeHopf.integral_ξEps_along_path_ae_eq_W`: white-noise Fubini identity
  $\int_0^t \xi_\varepsilon(t - u, x + \sqrt{2}\,\gamma_u)\,\mathrm{d}u
  = W(\varphi_{\varepsilon, t, x, \gamma})$ almost surely.
* `ProbabilityTheory.KpzColeHopf.pathQuadReal`, `kpzZ`, `kpzC0`, `kpzC1`, `renormFactor`,
  `renormFactorReal`: the unperiodized quadratic functional, stationary finite-range functional
  $Z_s$, deterministic BPHZ constants $(c_0(\rho), c_1(\rho))$, and renormalized weights.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory.KpzColeHopf

section Helpers

/-- Partition `Ioc 0 t` into `N + 1` uniform subintervals `(j*t/(N+1), (j+1)*t/(N+1)]`. -/
private lemma integral_Ioc_eq_sum_uniform {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (N : ℕ) :
    ∫ u in Ioc (0 : ℝ) t, f u =
      ∑ j : Fin (N + 1),
        ∫ u in Ioc (((j : ℝ) / ((N + 1 : ℕ) : ℝ)) * t)
            (((j : ℝ) / ((N + 1 : ℕ) : ℝ)) * t + t / ((N + 1 : ℕ) : ℝ)), f u := by
  let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
  let uPt : Fin (N + 1) → ℝ := fun j ↦ ((j : ℝ) / ((N + 1 : ℕ) : ℝ)) * t
  have hh_pos : 0 < h := by positivity
  have hun : Ioc (0 : ℝ) t =
      ⋃ j ∈ (Finset.univ : Finset (Fin (N + 1))), Ioc (uPt j) (uPt j + h) := by
    ext u; simp only [mem_Ioc, mem_iUnion, Finset.mem_univ, exists_const]
    constructor
    · rintro ⟨hu0, hut⟩
      let m : ℕ := Nat.ceil (u / h) - 1
      have hceil_pos : 1 ≤ Nat.ceil (u / h) := Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr (div_pos hu0 hh_pos)).ne'
      have hceil_le : Nat.ceil (u / h) ≤ N + 1 := Nat.ceil_le.mpr (by
        have hth : t / h = ((N + 1 : ℕ) : ℝ) := by dsimp only [h]; field_simp [ht.ne']
        rw [← hth]; exact div_le_div_of_nonneg_right hut hh_pos.le)
      have hm_lt : m < N + 1 := by omega
      refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
      · have hm_lt_uh : (m : ℝ) < u / h := by
          have := Nat.ceil_lt_add_one (div_nonneg hu0.le hh_pos.le)
          have h2 : (m : ℝ) = (Nat.ceil (u / h) : ℝ) - 1 := by
            dsimp only [m]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
          linarith
        have hu_eq : uPt ⟨m, hm_lt⟩ = (m : ℝ) * h := by dsimp only [uPt, h]; ring
        rw [hu_eq]; exact (lt_div_iff₀ hh_pos).mp hm_lt_uh
      · have huh_le : u / h ≤ (m : ℝ) + 1 := by
          have h2 : (m : ℝ) + 1 = (Nat.ceil (u / h) : ℝ) := by
            dsimp only [m]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
          rw [h2]; exact Nat.le_ceil _
        have hu_eq : uPt ⟨m, hm_lt⟩ + h = ((m : ℝ) + 1) * h := by dsimp only [uPt, h]; ring
        rw [hu_eq]; exact (div_le_iff₀ hh_pos).mp huh_le
    · rintro ⟨j, hj1, hj2⟩
      have hj0 : 0 ≤ uPt j := by dsimp only [uPt]; positivity
      have hj_le : uPt j + h ≤ t := by
        dsimp only [uPt, h]
        have : (j : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
        calc ((j : ℝ) / ((N + 1 : ℕ) : ℝ)) * t + t / ((N + 1 : ℕ) : ℝ)
            = (((j : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) * t := by ring
          _ ≤ 1 * t := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr this) ht.le
          _ = t := one_mul t
      exact ⟨lt_of_le_of_lt hj0 hj1, hj2.trans hj_le⟩
  have hdisj : PairwiseDisjoint ((Finset.univ : Finset (Fin (N + 1))) : Set (Fin (N + 1)))
      fun j : Fin (N + 1) ↦ Ioc (uPt j) (uPt j + h) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]; rintro u ⟨hi, hj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hle : uPt i + h ≤ uPt j := by
        dsimp only [uPt, h]
        calc ((i : ℝ) / ((N + 1 : ℕ) : ℝ)) * t + t / ((N + 1 : ℕ) : ℝ)
            = (((i : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) * t := by ring
          _ ≤ ((j : ℝ) / ((N + 1 : ℕ) : ℝ)) * t :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right this (by positivity)) ht.le
      linarith [hi.2, hj.1]
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hle : uPt j + h ≤ uPt i := by
        dsimp only [uPt, h]
        calc ((j : ℝ) / ((N + 1 : ℕ) : ℝ)) * t + t / ((N + 1 : ℕ) : ℝ)
            = (((j : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) * t := by ring
          _ ≤ ((i : ℝ) / ((N + 1 : ℕ) : ℝ)) * t :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right this (by positivity)) ht.le
      linarith [hj.2, hi.1]
  rw [hun]
  exact MeasureTheory.integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioc)
    hdisj fun j _ ↦ hf.integrableOn_Ioc

end Helpers

section PathKernelAndQuad

/-- Brownian-path test function
$\varphi_{\varepsilon, t, x, \gamma}(s, y) = \int_0^t \rho_\varepsilon^{\mathrm{per}}(t - u - s,
x + \sqrt{2}\,\gamma_u - y)\,\mathrm{d}u$ in $L^2(\mathbb{R} \times \mathbb{T}^1)$. -/
public noncomputable def pathNoiseKernel (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) (sy : ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  ∫ u in Ioc (0 : ℝ) t,
    torusPeriodizedKernel 1 ρ ε
      (t - u - sy.1, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2)

@[simp] public lemma pathNoiseKernel_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) (sy : ℝ × UnitAddTorus (Fin 1)) :
    pathNoiseKernel ρ ε t x γ sy =
      ∫ u in Ioc (0 : ℝ) t,
        torusPeriodizedKernel 1 ρ ε
          (t - u - sy.1, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2) := by rfl

/-- Periodized quadratic self-interaction functional
$Q_\varepsilon(t, \gamma) = \frac{1}{2} \int_0^t \int_0^t K_\varepsilon^{\mathrm{per}}(u - v,
\sqrt{2}(\gamma_u - \gamma_v))\,\mathrm{d}v\,\mathrm{d}u$. -/
public noncomputable def pathQuad (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ) (γ : C(ℝ≥0, ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in Ioc (0 : ℝ) t, ∫ v in Ioc (0 : ℝ) t,
    torusPeriodizedKernel 1 (mollCov ρ) ε
      (u - v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))

@[simp] public lemma pathQuad_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ) (γ : C(ℝ≥0, ℝ)) :
    pathQuad ρ ε t γ = (1 / 2 : ℝ) * ∫ u in Ioc (0 : ℝ) t, ∫ v in Ioc (0 : ℝ) t,
      torusPeriodizedKernel 1 (mollCov ρ) ε
        (u - v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal)) := by rfl

public lemma pathNoiseKernel_continuous_and_compactSupport {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) :
    Continuous (pathNoiseKernel ρ ε t x γ) ∧
      ∃ A : ℝ, ∀ sy : ℝ × UnitAddTorus (Fin 1), A < |sy.1| → pathNoiseKernel ρ ε t x γ sy = 0 := by
  have hper_c := continuous_torusPeriodizedKernel_of_continuous hρ.1.continuous hρ.2.1 ε
  obtain ⟨R, _, hker_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.2.1 ε
  obtain ⟨C, _, hC_all⟩ := exists_bound_torusPeriodizedKernel hρ.1.continuous hρ.2.1 ε
  have hγ_c : Continuous fun u : ℝ ↦ x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal :=
    continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
      (continuous_pi fun _ ↦ continuous_const.mul (γ.continuous.comp continuous_real_toNNReal)))
  constructor
  · refine continuous_of_dominated (bound := fun _ ↦ C)
      (fun sy ↦ (hper_c.comp ((continuous_const.sub continuous_id |>.sub continuous_const).prodMk
        (hγ_c.sub continuous_const))).aestronglyMeasurable)
      (fun sy ↦ .of_forall fun u ↦ hC_all _)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun u ↦ hper_c.comp ((continuous_const.sub continuous_fst).prodMk
        (continuous_const.sub continuous_snd)))
  · refine ⟨t + R + 1, fun sy hsy ↦ ?_⟩
    rw [pathNoiseKernel_apply]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hker_zero _ ?_ _
    have htri := abs_sub_abs_le_abs_sub sy.1 (t - u)
    have htu : |t - u| ≤ t := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
    rw [abs_sub_comm sy.1 (t - u)] at htri
    linarith

public lemma pathNoiseKernel_memLp_two {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) :
    MemLp (pathNoiseKernel ρ ε t x γ) 2 (torusSpaceTimeMeasure 1) := by
  obtain ⟨hc, A, hA⟩ := pathNoiseKernel_continuous_and_compactSupport hρ ε ht x γ
  have hcs : HasCompactSupport (pathNoiseKernel ρ ε t x γ) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : ℝ) (max 0 A + 1)).prod isCompact_univ) fun sy hne ↦ by
        refine ⟨?_, mem_univ _⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        by_contra hgt; push Not at hgt
        exact hne (hA sy (by linarith [le_max_right (0 : ℝ) A]))
  change MemLp (pathNoiseKernel ρ ε t x γ) 2
    ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1))))
  exact hc.memLp_of_hasCompactSupport hcs

/-- Inner product of two Brownian-path noise kernels equals the double time integral of the
periodized autocorrelation kernel. -/
public theorem integral_pathNoiseKernel_mul {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t)
    (x₁ x₂ : UnitAddTorus (Fin 1)) (γ₁ γ₂ : C(ℝ≥0, ℝ)) :
    ∫ sy, pathNoiseKernel ρ ε t x₁ γ₁ sy * pathNoiseKernel ρ ε t x₂ γ₂ sy
        ∂torusSpaceTimeMeasure 1 =
      ∫ u in Ioc (0 : ℝ) t, ∫ v in Ioc (0 : ℝ) t,
        torusPeriodizedKernel 1 (mollCov ρ) ε
          (u - v, (x₁ - x₂) + torusQuotient 1 fun _ ↦
            Real.sqrt 2 * (γ₁ u.toNNReal - γ₂ v.toNNReal)) := by
  have hper_c := continuous_torusPeriodizedKernel_of_continuous hρ.1.1.continuous hρ.1.2.1 ε
  obtain ⟨R, _, hker_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.1.2.1 ε
  let X₁ : ℝ → UnitAddTorus (Fin 1) := fun u ↦
    x₁ + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₁ u.toNNReal
  let X₂ : ℝ → UnitAddTorus (Fin 1) := fun v ↦
    x₂ + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₂ v.toNNReal
  have hX₁_c : Continuous X₁ := continuous_const.add
    ((isOpenQuotientMap_torusQuotient 1).continuous.comp
      (continuous_pi fun _ ↦ continuous_const.mul (γ₁.continuous.comp continuous_real_toNNReal)))
  have hX₂_c : Continuous X₂ := continuous_const.add
    ((isOpenQuotientMap_torusQuotient 1).continuous.comp
      (continuous_pi fun _ ↦ continuous_const.mul (γ₂.continuous.comp continuous_real_toNNReal)))
  let F : (ℝ × UnitAddTorus (Fin 1)) × (ℝ × ℝ) → ℝ := fun p ↦
    torusPeriodizedKernel 1 ρ ε (t - p.2.1 - p.1.1, X₁ p.2.1 - p.1.2) *
    torusPeriodizedKernel 1 ρ ε (t - p.2.2 - p.1.1, X₂ p.2.2 - p.1.2)
  have hF_c : Continuous F :=
    (hper_c.comp (((continuous_const.sub (continuous_fst.comp continuous_snd)).sub
        (continuous_fst.comp continuous_fst)).prodMk
      ((hX₁_c.comp (continuous_fst.comp continuous_snd)).sub
        (continuous_snd.comp continuous_fst)))).mul
    (hper_c.comp (((continuous_const.sub (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp continuous_fst)).prodMk
      ((hX₂_c.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_snd.comp continuous_fst))))
  let ν : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) t))
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hF_int : Integrable F ((torusSpaceTimeMeasure 1).prod ν) := by
    have hcomp : IsCompact ((Icc (-(t + R + 1)) (t + R + 1) ×ˢ
        (univ : Set (UnitAddTorus (Fin 1)))) ×ˢ (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t)) :=
      (isCompact_Icc.prod isCompact_univ).prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF_c.continuousOn
    let Bset : Set (ℝ × UnitAddTorus (Fin 1)) := Icc (-(t + R + 1)) (t + R + 1) ×ˢ univ
    have hBset_m : MeasurableSet Bset := measurableSet_Icc.prod MeasurableSet.univ
    have hBset_fin : torusSpaceTimeMeasure 1 Bset < ⊤ := by
      change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) Bset < ⊤
      rw [Measure.prod_prod, Real.volume_Icc, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    have hind_int : Integrable (fun p : (ℝ × UnitAddTorus (Fin 1)) × (ℝ × ℝ) ↦
        (Bset ×ˢ (univ : Set (ℝ × ℝ))).indicator (fun _ ↦ max 0 C) p)
        ((torusSpaceTimeMeasure 1).prod ν) := by
      refine (integrable_indicator_iff (hBset_m.prod MeasurableSet.univ)).mpr
        (integrableOn_const (hs := ?_))
      rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hBset_fin (measure_lt_top ν univ)).ne
    refine hind_int.mono' hF_c.aestronglyMeasurable ?_
    have hν_ae : ∀ᵐ uv ∂ν, uv.1 ∈ Ioc (0 : ℝ) t ∧ uv.2 ∈ Ioc (0 : ℝ) t := by
      have h1 : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) t), u ∈ Ioc (0 : ℝ) t :=
        ae_restrict_mem measurableSet_Ioc
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
        (h1.mono fun u hu ↦ h1.mono fun v hv ↦ ⟨hu, hv⟩)
    have hprod_ae : ∀ᵐ p ∂((torusSpaceTimeMeasure 1).prod ν),
        p.2.1 ∈ Ioc (0 : ℝ) t ∧ p.2.2 ∈ Ioc (0 : ℝ) t :=
      ((Measure.ae_prod_iff_ae_ae (MeasurableSet.univ.prod
        (measurableSet_Ioc.prod measurableSet_Ioc))).mpr
        (.of_forall fun _ ↦ hν_ae.mono fun _ h ↦ ⟨mem_univ _, h⟩)).mono fun _ h ↦ h.2
    filter_upwards [hprod_ae] with p ⟨hu, hv⟩
    by_cases hp1 : p.1 ∈ Bset
    · have hmem : p ∈ (Icc (-(t + R + 1)) (t + R + 1) ×ˢ
          (univ : Set (UnitAddTorus (Fin 1)))) ×ˢ (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t) :=
        ⟨hp1, ⟨⟨hu.1.le, hu.2⟩, ⟨hv.1.le, hv.2⟩⟩⟩
      rw [Set.indicator_of_mem (s := Bset ×ˢ (univ : Set (ℝ × ℝ))) ⟨hp1, mem_univ _⟩]
      exact (hC p hmem).trans (le_max_right _ _)
    · have hnot : ¬ (|p.1.1| ≤ t + R + 1) := fun hle ↦ hp1 ⟨abs_le.mp hle, mem_univ _⟩
      push Not at hnot
      have htri := abs_sub_abs_le_abs_sub p.1.1 (t - p.2.1)
      have htu : |t - p.2.1| ≤ t := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      rw [abs_sub_comm p.1.1 (t - p.2.1)] at htri
      have h0 : torusPeriodizedKernel 1 ρ ε (t - p.2.1 - p.1.1, X₁ p.2.1 - p.1.2) = 0 :=
        hker_zero _ (by linarith) _
      have hF0 : F p = 0 := by dsimp only [F]; rw [h0, zero_mul]
      rw [hF0, norm_zero, Set.indicator_of_notMem (s := Bset ×ˢ (univ : Set (ℝ × ℝ)))
        (fun hm ↦ hp1 hm.1)]
  have hlhs_eq : (∫ sy, pathNoiseKernel ρ ε t x₁ γ₁ sy * pathNoiseKernel ρ ε t x₂ γ₂ sy
        ∂torusSpaceTimeMeasure 1) =
      ∫ sy, (∫ uv, F (sy, uv) ∂ν) ∂torusSpaceTimeMeasure 1 := by
    refine integral_congr_ae (.of_forall fun sy ↦ ?_)
    dsimp only [F, ν]
    have h1 : Integrable (fun u ↦ torusPeriodizedKernel 1 ρ ε (t - u - sy.1, X₁ u - sy.2))
        (volume.restrict (Ioc (0 : ℝ) t)) :=
      (hper_c.comp (((continuous_const.sub continuous_id).sub continuous_const).prodMk
        (hX₁_c.sub continuous_const))).integrableOn_Ioc
    have h2 : Integrable (fun v ↦ torusPeriodizedKernel 1 ρ ε (t - v - sy.1, X₂ v - sy.2))
        (volume.restrict (Ioc (0 : ℝ) t)) :=
      (hper_c.comp (((continuous_const.sub continuous_id).sub continuous_const).prodMk
        (hX₂_c.sub continuous_const))).integrableOn_Ioc
    rw [integral_prod _ (h1.mul_prod h2)]
    simp only [pathNoiseKernel_apply, X₁, X₂, integral_const_mul, integral_mul_const]
  rw [hlhs_eq, ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  have hinner : ∀ uv : ℝ × ℝ, (∫ sy, F (sy, uv) ∂torusSpaceTimeMeasure 1) =
      torusPeriodizedKernel 1 (mollCov ρ) ε
        (uv.1 - uv.2, (x₁ - x₂) + torusQuotient 1 fun _ ↦
          Real.sqrt 2 * (γ₁ uv.1.toNNReal - γ₂ uv.2.toNNReal)) := fun uv ↦ by
    refine (integral_torusPeriodizedKernel_mul hρ hε t uv.1 uv.2 (X₁ uv.1) (X₂ uv.2)).trans ?_
    congr 2
    dsimp only [X₁, X₂]
    have hsub : (torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₁ uv.1.toNNReal) -
        (torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ₂ uv.2.toNNReal) =
        torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ₁ uv.1.toNNReal - γ₂ uv.2.toNNReal) := by
      ext i; simp [torusQuotient_apply, mul_sub]
    rw [add_sub_add_comm, hsub]
  simp_rw [hinner]
  have hcov_c := continuous_torusPeriodizedKernel_of_continuous (mollCov_continuous hρ.1)
    (mollCov_hasCompactSupport hρ.1) ε
  have hint_cov : Integrable (fun uv : ℝ × ℝ ↦
      torusPeriodizedKernel 1 (mollCov ρ) ε
        (uv.1 - uv.2, (x₁ - x₂) + torusQuotient 1 fun _ ↦
          Real.sqrt 2 * (γ₁ uv.1.toNNReal - γ₂ uv.2.toNNReal))) ν := by
    have hc : Continuous fun uv : ℝ × ℝ ↦
        torusPeriodizedKernel 1 (mollCov ρ) ε
          (uv.1 - uv.2, (x₁ - x₂) + torusQuotient 1 fun _ ↦
            Real.sqrt 2 * (γ₁ uv.1.toNNReal - γ₂ uv.2.toNNReal)) :=
      hcov_c.comp ((continuous_fst.sub continuous_snd).prodMk
        (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_const.mul
            ((γ₁.continuous.comp (continuous_real_toNNReal.comp continuous_fst)).sub
              (γ₂.continuous.comp (continuous_real_toNNReal.comp continuous_snd)))))))
    have hle : ν ≤ ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t) := by
      rw [← Measure.prod_restrict]
      exact Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    exact Integrable.mono_measure
      (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hle
  exact integral_prod _ hint_cov

public theorem half_integral_pathNoiseKernel_sq {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) :
    (1 / 2 : ℝ) * ∫ sy, pathNoiseKernel ρ ε t x γ sy ^ 2 ∂torusSpaceTimeMeasure 1 =
      pathQuad ρ ε t γ := by
  simp_rw [sq]
  rw [integral_pathNoiseKernel_mul hρ hε ht x x γ γ, sub_self]
  simp_rw [zero_add]
  rw [pathQuad_apply]

public lemma pathQuad_nonneg {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t)
    (γ : C(ℝ≥0, ℝ)) : 0 ≤ pathQuad ρ ε t γ := by
  rw [← half_integral_pathNoiseKernel_sq hρ hε ht 0 γ]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

public lemma continuous_pathQuad {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (pathQuad ρ ε t) := by
  have hcov_c := continuous_torusPeriodizedKernel_of_continuous (mollCov_continuous hρ)
    (mollCov_hasCompactSupport hρ) ε
  obtain ⟨C, _, hC⟩ := exists_bound_torusPeriodizedKernel (mollCov_continuous hρ)
    (mollCov_hasCompactSupport hρ) ε
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ ↦ t * C) (fun γ ↦ ?_) (fun γ ↦ ?_)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · have hc_u : Continuous fun u : ℝ ↦ ∫ v in Ioc (0 : ℝ) t,
        torusPeriodizedKernel 1 (mollCov ρ) ε
          (u - v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal)) :=
      continuous_of_dominated (bound := fun _ ↦ C)
        (fun u ↦ (hcov_c.comp ((continuous_const.sub continuous_id).prodMk
          ((isOpenQuotientMap_torusQuotient 1).continuous.comp (continuous_pi fun _ ↦
            continuous_const.mul (continuous_const.sub
              (γ.continuous.comp continuous_real_toNNReal)))))).aestronglyMeasurable)
        (fun _ ↦ .of_forall fun _ ↦ hC _)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (.of_forall fun _ ↦ hcov_c.comp ((continuous_id.sub continuous_const).prodMk
          ((isOpenQuotientMap_torusQuotient 1).continuous.comp (continuous_pi fun _ ↦
            continuous_const.mul ((γ.continuous.comp continuous_real_toNNReal).sub
              continuous_const)))))
    exact hc_u.aestronglyMeasurable
  · refine .of_forall fun u ↦ (norm_integral_le_integral_norm _).trans ?_
    calc ∫ v in Ioc (0 : ℝ) t, ‖torusPeriodizedKernel 1 (mollCov ρ) ε
            (u - v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))‖
        ≤ ∫ _ in Ioc (0 : ℝ) t, C := setIntegral_mono_on
            ((hcov_c.comp ((continuous_const.sub continuous_id).prodMk
              ((isOpenQuotientMap_torusQuotient 1).continuous.comp (continuous_pi fun _ ↦
                continuous_const.mul (continuous_const.sub
                  (γ.continuous.comp continuous_real_toNNReal)))))).norm.integrableOn_Ioc)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun _ _ ↦ hC _
      _ = t * C := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal ht]
  · refine .of_forall fun u ↦ continuous_of_dominated (bound := fun _ ↦ C)
      (fun γ ↦ (hcov_c.comp ((continuous_const.sub continuous_id).prodMk
        ((isOpenQuotientMap_torusQuotient 1).continuous.comp (continuous_pi fun _ ↦
          continuous_const.mul (continuous_const.sub
            (γ.continuous.comp continuous_real_toNNReal)))))).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ hC _)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun v ↦ hcov_c.comp (continuous_const.prodMk
        ((isOpenQuotientMap_torusQuotient 1).continuous.comp (continuous_pi fun _ ↦
          continuous_const.mul
            ((continuous_eval_const u.toNNReal).sub (continuous_eval_const v.toNNReal))))))

/-- **White-noise Fubini identity along a continuous Brownian path**: for any smooth modification
`ξEps` of mollified periodic white noise, the time integral along a fixed path $\gamma$ equals
$W(\varphi_{\varepsilon, t, x, \gamma})$ almost surely. -/
public theorem integral_ξEps_along_path_ae_eq_W {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ) {ε : ℝ} (_ : 0 < ε)
    {ξEps : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε ξEps)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) :
    (fun om ↦ ∫ u in (0 : ℝ)..t,
        ξEps om (t - u, x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal)) =ᵐ[μ]
      W (pathNoiseKernel ρ ε t x γ) := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hker0 : pathNoiseKernel ρ ε 0 x γ = 0 := funext fun sy ↦ by
      simp [pathNoiseKernel_apply]
    rw [hker0]
    filter_upwards [hW.map_zero] with om h0
    simp only [intervalIntegral.integral_same]
    exact h0.symm
  have hper_c := continuous_torusPeriodizedKernel_of_continuous hρ.1.continuous hρ.2.1 ε
  obtain ⟨R, _, hker_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.2.1 ε
  let X : ℝ → UnitAddTorus (Fin 1) := fun u ↦
    x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal
  have hX_c : Continuous X := continuous_const.add
    ((isOpenQuotientMap_torusQuotient 1).continuous.comp
      (continuous_pi fun _ ↦ continuous_const.mul (γ.continuous.comp continuous_real_toNNReal)))
  let uPt (N : ℕ) (j : Fin (N + 1)) : ℝ := ((j : ℝ) / ((N + 1 : ℕ) : ℝ)) * t
  let φN (N : ℕ) (sy : ℝ × UnitAddTorus (Fin 1)) : ℝ :=
    (t / ((N + 1 : ℕ) : ℝ)) * ∑ j : Fin (N + 1),
      torusPeriodizedKernel 1 ρ ε (t - uPt N j - sy.1, X (uPt N j) - sy.2)
  let SN (N : ℕ) (om : Ω) : ℝ :=
    (t / ((N + 1 : ℕ) : ℝ)) * ∑ j : Fin (N + 1), ξEps om (t - uPt N j, X (uPt N j))
  have hmem_pt : ∀ (N : ℕ) (j : Fin (N + 1)),
      MemLp (fun sy : ℝ × UnitAddTorus (Fin 1) ↦
        torusPeriodizedKernel 1 ρ ε (t - uPt N j - sy.1, X (uPt N j) - sy.2)) 2
        (torusSpaceTimeMeasure 1) := fun N j ↦ by
    change MemLp _ 2 ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1))))
    refine (hper_c.comp ((continuous_const.sub continuous_fst).prodMk
      (continuous_const.sub continuous_snd))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (t - uPt N j) (R + 1)).prod isCompact_univ) fun sy hne ↦ by
          refine ⟨?_, mem_univ _⟩
          rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
          by_contra hgt; push Not at hgt
          exact hne (hker_zero (t - uPt N j - sy.1) (by linarith) _))
  have hmem_sum : ∀ (N : ℕ) (s : Finset (Fin (N + 1))),
      MemLp (fun sy : ℝ × UnitAddTorus (Fin 1) ↦
        ∑ j ∈ s, torusPeriodizedKernel 1 ρ ε (t - uPt N j - sy.1, X (uPt N j) - sy.2)) 2
        (torusSpaceTimeMeasure 1) := fun N s ↦
    memLp_finsetSum s fun j _ ↦ hmem_pt N j
  -- 1. `SN N =ᵐ[μ] W (φN N)` for every `N`
  have hSN_ae : ∀ N : ℕ, SN N =ᵐ[μ] W (φN N) := fun N ↦ by
    have hsum_ae : ∀ s : Finset (Fin (N + 1)),
        (fun om ↦ ∑ j ∈ s, ξEps om (t - uPt N j, X (uPt N j))) =ᵐ[μ]
        W (fun sy ↦ ∑ j ∈ s,
          torusPeriodizedKernel 1 ρ ε (t - uPt N j - sy.1, X (uPt N j) - sy.2)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        filter_upwards [hW.map_zero] with om h0
        simp only [Finset.sum_empty]
        exact h0.symm
      | cons a s ha ih =>
        have hadd := hW.map_add
          (fun sy ↦ torusPeriodizedKernel 1 ρ ε (t - uPt N a - sy.1, X (uPt N a) - sy.2))
          (fun sy ↦ ∑ j ∈ s,
            torusPeriodizedKernel 1 ρ ε (t - uPt N j - sy.1, X (uPt N j) - sy.2))
          (hmem_pt N a) (hmem_sum N s)
        filter_upwards [hξ.2.2 (t - uPt N a, X (uPt N a)), ih, hadd] with om h1 h2 h3
        simp only [Finset.sum_cons]
        rw [h1, h2]
        exact h3.symm
    have hsmul := hW.map_smul (t / ((N + 1 : ℕ) : ℝ))
      (fun sy ↦ ∑ j : Fin (N + 1),
        torusPeriodizedKernel 1 ρ ε (t - uPt N j - sy.1, X (uPt N j) - sy.2))
      (hmem_sum N Finset.univ)
    filter_upwards [hsum_ae Finset.univ, hsmul] with om h1 h2
    dsimp only [SN, φN]
    rw [h1]
    exact h2.symm
  -- 2. `φN N → pathNoiseKernel ρ ε t x γ` in `L^2`
  have hφ_L2 : Tendsto (fun N ↦ ∫ sy, (φN N sy - pathNoiseKernel ρ ε t x γ sy) ^ 2
      ∂torusSpaceTimeMeasure 1) atTop (𝓝 0) := by
    let Bset : Set (ℝ × UnitAddTorus (Fin 1)) := Icc (-(t + R + 1)) (t + R + 1) ×ˢ univ
    have hB_comp : IsCompact Bset := isCompact_Icc.prod isCompact_univ
    have hB_fin : torusSpaceTimeMeasure 1 Bset < ⊤ := by
      change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) Bset < ⊤
      rw [Measure.prod_prod, Real.volume_Icc, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    have hsupp : ∀ N : ℕ, ∀ sy ∉ Bset,
        φN N sy - pathNoiseKernel ρ ε t x γ sy = 0 := fun N sy hsy ↦ by
      have hgt : t + R + 1 < |sy.1| := by
        by_contra hle; exact hsy ⟨abs_le.mp (not_lt.mp hle), mem_univ _⟩
      have h1 : φN N sy = 0 := by
        dsimp only [φN]
        rw [Finset.sum_eq_zero fun j _ ↦ hker_zero _ ?_ _, mul_zero]
        have hu_mem : 0 ≤ uPt N j ∧ uPt N j ≤ t := by
          refine ⟨by positivity, ?_⟩
          have hj : (j : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt.le
          exact mul_le_of_le_one_left ht ((div_le_one (by positivity)).mpr hj)
        have htu : |t - uPt N j| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
        have htri := abs_sub_abs_le_abs_sub sy.1 (t - uPt N j)
        rw [abs_sub_comm sy.1 (t - uPt N j)] at htri
        linarith
      have h2 : pathNoiseKernel ρ ε t x γ sy = 0 := by
        rw [pathNoiseKernel_apply]
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hker_zero _ ?_ _
        have htu : |t - u| ≤ t := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
        have htri := abs_sub_abs_le_abs_sub sy.1 (t - u)
        rw [abs_sub_comm sy.1 (t - u)] at htri
        linarith
      rw [h1, h2, sub_self]
    let G : ℝ × (ℝ × UnitAddTorus (Fin 1)) → ℝ := fun p ↦
      torusPeriodizedKernel 1 ρ ε (t - p.1 - p.2.1, X p.1 - p.2.2)
    have hG_c : Continuous G := hper_c.comp
      (((continuous_const.sub continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
        ((hX_c.comp continuous_fst).sub (continuous_snd.comp continuous_snd)))
    have hG_uc : UniformContinuousOn G (Icc (0 : ℝ) t ×ˢ Bset) :=
      (isCompact_Icc.prod hB_comp).uniformContinuousOn_of_continuous hG_c.continuousOn
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let volB : ℝ := (torusSpaceTimeMeasure 1 Bset).toReal
    have hvolB_nn : 0 ≤ volB := ENNReal.toReal_nonneg
    have hη_pos : 0 < Real.sqrt (δ / (2 * (volB + 1))) / (t + 1) := by positivity
    rw [Metric.uniformContinuousOn_iff] at hG_uc
    obtain ⟨r, hr_pos, hr⟩ := hG_uc (Real.sqrt (δ / (2 * (volB + 1))) / (t + 1)) hη_pos
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / r)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
    have hh_pos : 0 < h := by positivity
    have hstep_lt : h < r := by
      have hN1 : t / r < ((N + 1 : ℕ) : ℝ) := hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hN)
      exact (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hr_pos).mp hN1)
    have hpt_bd : ∀ sy ∈ Bset, |φN N sy - pathNoiseKernel ρ ε t x γ sy| ≤
        Real.sqrt (δ / (2 * (volB + 1))) := fun sy hsy ↦ by
      have hGu_c : Continuous fun u : ℝ ↦ G (u, sy) :=
        hG_c.comp (continuous_id.prodMk continuous_const)
      have hpart : pathNoiseKernel ρ ε t x γ sy =
          ∑ j : Fin (N + 1), ∫ u in Ioc (uPt N j) (uPt N j + h), G (u, sy) :=
        integral_Ioc_eq_sum_uniform hGu_c ht_pos N
      have hφ_eq : φN N sy = ∑ j : Fin (N + 1), ∫ _ in Ioc (uPt N j) (uPt N j + h),
          G (uPt N j, sy) := by
        dsimp only [φN, G, h]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          add_sub_cancel_left, ENNReal.toReal_ofReal hh_pos.le]
      rw [hφ_eq, hpart, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ j : Fin (N + 1),
          |(∫ _ in Ioc (uPt N j) (uPt N j + h), G (uPt N j, sy)) -
            ∫ u in Ioc (uPt N j) (uPt N j + h), G (u, sy)| ≤
          h * (Real.sqrt (δ / (2 * (volB + 1))) / (t + 1)) := fun j ↦ by
        rw [← integral_sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          hGu_c.integrableOn_Ioc, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ u in Ioc (uPt N j) (uPt N j + h), ‖G (uPt N j, sy) - G (u, sy)‖
            ≤ ∫ _ in Ioc (uPt N j) (uPt N j + h),
                Real.sqrt (δ / (2 * (volB + 1))) / (t + 1) := by
              refine setIntegral_mono_on (continuous_const.sub hGu_c).norm.integrableOn_Ioc
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ ?_
              have hj0 : 0 ≤ uPt N j := by dsimp only [uPt]; positivity
              have hj_le : uPt N j + h ≤ t := by
                dsimp only [uPt, h]
                have : (j : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
                calc ((j : ℝ) / ((N + 1 : ℕ) : ℝ)) * t + t / ((N + 1 : ℕ) : ℝ)
                    = (((j : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) * t := by ring
                  _ ≤ 1 * t := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr this) ht
                  _ = t := one_mul t
              have hdist : dist (uPt N j, sy) (u, sy) < r := by
                rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
                  abs_of_neg (by linarith [hu.1])]
                linarith [hu.2]
              have hres := hr (uPt N j, sy) ⟨⟨hj0, by linarith⟩, hsy⟩
                (u, sy) ⟨⟨by linarith [hu.1], hu.2.trans hj_le⟩, hsy⟩ hdist
              rw [Real.dist_eq, ← Real.norm_eq_abs] at hres
              exact hres.le
          _ = h * (Real.sqrt (δ / (2 * (volB + 1))) / (t + 1)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                add_sub_cancel_left, ENNReal.toReal_ofReal hh_pos.le]
      refine (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      have hNh : ((N + 1 : ℕ) : ℝ) * h = t := mul_div_cancel₀ t (by positivity)
      rw [hNh]
      have hdiv_le : t / (t + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc t * (Real.sqrt (δ / (2 * (volB + 1))) / (t + 1))
          = (t / (t + 1)) * Real.sqrt (δ / (2 * (volB + 1))) := by ring
        _ ≤ 1 * Real.sqrt (δ / (2 * (volB + 1))) :=
            mul_le_mul_of_nonneg_right hdiv_le (Real.sqrt_nonneg _)
        _ = Real.sqrt (δ / (2 * (volB + 1))) := one_mul _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hsq_le : ∀ sy : ℝ × UnitAddTorus (Fin 1),
        (φN N sy - pathNoiseKernel ρ ε t x γ sy) ^ 2 ≤
          Bset.indicator (fun _ ↦ δ / (2 * (volB + 1))) sy := fun sy ↦ by
      by_cases hsy : sy ∈ Bset
      · rw [Set.indicator_of_mem hsy, ← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) (hpt_bd sy hsy) 2
        rwa [Real.sq_sqrt (by positivity)] at this
      · rw [Set.indicator_of_notMem hsy, hsupp N sy hsy, zero_pow two_ne_zero]
    have hind_int : Integrable (Bset.indicator (fun _ ↦ δ / (2 * (volB + 1))))
        (torusSpaceTimeMeasure 1) :=
      (integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)).mpr
        (integrableOn_const (hs := hB_fin.ne))
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hind_int
      (.of_forall hsq_le)).trans_lt ?_
    rw [integral_indicator (measurableSet_Icc.prod MeasurableSet.univ), setIntegral_const,
      smul_eq_mul, Measure.real_def]
    calc volB * (δ / (2 * (volB + 1)))
        < (volB + 1) * (δ / (2 * (volB + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = δ / 2 := by field_simp [(by positivity : volB + 1 ≠ 0)]
      _ < δ := half_lt_self hδ
  -- 3. `SN N → W (pathNoiseKernel)` in `L^2(μ)`
  have hL2_W : Tendsto (fun N ↦ ∫ om, (SN N om - W (pathNoiseKernel ρ ε t x γ) om) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    refine hφ_L2.congr fun N ↦ ?_
    have hmem_N : MemLp (φN N) 2 (torusSpaceTimeMeasure 1) := (hmem_sum N Finset.univ).const_mul _
    have hmem_k := pathNoiseKernel_memLp_two hρ ε ht x γ
    have hsub_ae : W (φN N - pathNoiseKernel ρ ε t x γ) =ᵐ[μ]
        W (φN N) - W (pathNoiseKernel ρ ε t x γ) := by
      have hadd := hW.map_add (φN N) (-pathNoiseKernel ρ ε t x γ) hmem_N hmem_k.neg
      have hsm := hW.map_smul (-1 : ℝ) (pathNoiseKernel ρ ε t x γ) hmem_k
      filter_upwards [hadd, hsm] with om ha hs
      have h1 : φN N - pathNoiseKernel ρ ε t x γ = φN N + -pathNoiseKernel ρ ε t x γ :=
        sub_eq_add_neg _ _
      have h2 : (-1 : ℝ) • pathNoiseKernel ρ ε t x γ = -pathNoiseKernel ρ ε t x γ := by
        ext sy; simp
      rw [h1, ha, ← h2]
      change W (φN N) om + W ((-1 : ℝ) • pathNoiseKernel ρ ε t x γ) om =
        W (φN N) om - W (pathNoiseKernel ρ ε t x γ) om
      rw [hs]
      simp [sub_eq_add_neg]
    have hisom := hW.integral_mul_eq (φN N - pathNoiseKernel ρ ε t x γ)
      (φN N - pathNoiseKernel ρ ε t x γ) (hmem_N.sub hmem_k) (hmem_N.sub hmem_k)
    simp_rw [← sq] at hisom
    change (∫ sy, (φN N - pathNoiseKernel ρ ε t x γ) sy ^ 2 ∂torusSpaceTimeMeasure 1) = _
    rw [← hisom]
    exact integral_congr_ae <| (hSN_ae N).mp (hsub_ae.mono fun om hsub hsn ↦ by
      change (W (φN N - pathNoiseKernel ρ ε t x γ) om) ^ 2 =
        (SN N om - W (pathNoiseKernel ρ ε t x γ) om) ^ 2
      rw [hsn, hsub]; rfl)
  -- 4. Pointwise a.e. convergence `SN N om → ∫ u in 0..t, ξEps om (t - u, X u)`
  have hSN_tend_ae : ∀ᵐ om ∂μ, Tendsto (fun N ↦ SN N om) atTop
      (𝓝 (∫ u in (0 : ℝ)..t, ξEps om (t - u, X u))) := by
    filter_upwards [hξ.1] with om hom
    have hξ_c : Continuous (ξEps om) :=
      (IsOpenQuotientMap.id.prodMap
        (isOpenQuotientMap_torusQuotient 1)).isQuotientMap.continuous_iff.mpr hom.continuous
    let f : ℝ → ℝ := fun u ↦ ξEps om (t - u, X u)
    have hf_c : Continuous f := hξ_c.comp ((continuous_const.sub continuous_id).prodMk hX_c)
    have hf_uc : UniformContinuousOn f (Icc (0 : ℝ) t) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf_c.continuousOn
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rw [Metric.uniformContinuousOn_iff] at hf_uc
    obtain ⟨r, hr_pos, hr⟩ := hf_uc (δ / (t + 1)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / r)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
    have hh_pos : 0 < h := by positivity
    have hstep_lt : h < r := by
      have hN1 : t / r < ((N + 1 : ℕ) : ℝ) := hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hN)
      exact (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hr_pos).mp hN1)
    rw [intervalIntegral.integral_of_le ht]
    have hpart := integral_Ioc_eq_sum_uniform hf_c ht_pos N
    have hSN_eq : SN N om = ∑ j : Fin (N + 1), ∫ _ in Ioc (uPt N j) (uPt N j + h),
        f (uPt N j) := by
      dsimp only [SN, f, h]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        add_sub_cancel_left, ENNReal.toReal_ofReal hh_pos.le]
    rw [Real.dist_eq, hSN_eq, hpart, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    have hterm_le : ∀ j : Fin (N + 1),
        |(∫ _ in Ioc (uPt N j) (uPt N j + h), f (uPt N j)) -
          ∫ u in Ioc (uPt N j) (uPt N j + h), f u| ≤ h * (δ / (t + 1)) := fun j ↦ by
      rw [← integral_sub (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hf_c.integrableOn_Ioc,
        ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ u in Ioc (uPt N j) (uPt N j + h), ‖f (uPt N j) - f u‖
          ≤ ∫ _ in Ioc (uPt N j) (uPt N j + h), δ / (t + 1) := by
            refine setIntegral_mono_on (continuous_const.sub hf_c).norm.integrableOn_Ioc
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ ?_
            have hj0 : 0 ≤ uPt N j := by dsimp only [uPt]; positivity
            have hj_le : uPt N j + h ≤ t := by
              dsimp only [uPt, h]
              have : (j : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
              calc ((j : ℝ) / ((N + 1 : ℕ) : ℝ)) * t + t / ((N + 1 : ℕ) : ℝ)
                  = (((j : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) * t := by ring
                _ ≤ 1 * t := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr this) ht
                _ = t := one_mul t
            have hdist : dist (uPt N j) u < r := by
              rw [Real.dist_eq, abs_of_neg (by linarith [hu.1])]; linarith [hu.2]
            have hres := hr (uPt N j) ⟨hj0, by linarith⟩ u ⟨by linarith [hu.1], hu.2.trans hj_le⟩
              hdist
            rw [Real.dist_eq, ← Real.norm_eq_abs] at hres
            exact hres.le
        _ = h * (δ / (t + 1)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
              add_sub_cancel_left, ENNReal.toReal_ofReal hh_pos.le]
    refine (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have hNh : ((N + 1 : ℕ) : ℝ) * h = t := mul_div_cancel₀ t (by positivity)
    rw [hNh]
    calc t * (δ / (t + 1)) < (t + 1) * (δ / (t + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  -- 5. Combine `L^2` convergence `SN → W(φ)` with a.s. convergence `SN → ∫ ξEps` via Fatou
  have hfatou : ∫⁻ om, ENNReal.ofReal
      (((∫ u in (0 : ℝ)..t, ξEps om (t - u, X u)) -
        W (pathNoiseKernel ρ ε t x γ) om) ^ 2) ∂μ = 0 := by
    refine le_antisymm ?_ bot_le
    have hliminf : ∀ᵐ om ∂μ, ENNReal.ofReal
        (((∫ u in (0 : ℝ)..t, ξEps om (t - u, X u)) - W (pathNoiseKernel ρ ε t x γ) om) ^ 2) =
        liminf (fun N ↦ ENNReal.ofReal
          ((SN N om - W (pathNoiseKernel ρ ε t x γ) om) ^ 2)) atTop := by
      filter_upwards [hSN_tend_ae] with om hom
      have htend : Tendsto (fun N ↦ ENNReal.ofReal
          ((SN N om - W (pathNoiseKernel ρ ε t x γ) om) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal
            (((∫ u in (0 : ℝ)..t, ξEps om (t - u, X u)) -
              W (pathNoiseKernel ρ ε t x γ) om) ^ 2))) :=
        (ENNReal.continuous_ofReal.comp
          ((continuous_id.sub continuous_const).pow 2)).continuousAt.tendsto.comp hom
      exact htend.liminf_eq.symm
    have hSN_m : ∀ N : ℕ, AEMeasurable (fun om ↦ ENNReal.ofReal
        ((SN N om - W (pathNoiseKernel ρ ε t x γ) om) ^ 2)) μ := fun N ↦ by
      have h1 : Measurable (SN N) :=
        measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hξ.2.1 _)
      have h2 : AEMeasurable (W (pathNoiseKernel ρ ε t x γ)) μ :=
        (hW.memLp_two (pathNoiseKernel ρ ε t x γ)).aestronglyMeasurable.aemeasurable
      exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((h1.aemeasurable.sub h2).pow_const 2)
    rw [lintegral_congr_ae hliminf]
    refine (lintegral_liminf_le' hSN_m).trans ?_
    have hl_eq : ∀ N : ℕ, (∫⁻ om, ENNReal.ofReal
        ((SN N om - W (pathNoiseKernel ρ ε t x γ) om) ^ 2) ∂μ) =
        ENNReal.ofReal (∫ om, (SN N om - W (pathNoiseKernel ρ ε t x γ) om) ^ 2 ∂μ) := fun N ↦ by
      have hmem_SN : MemLp (SN N) 2 μ :=
        (hW.memLp_two (φN N)).ae_eq (hSN_ae N).symm
      have hint_N : Integrable (fun om ↦ (SN N om - W (pathNoiseKernel ρ ε t x γ) om) ^ 2) μ :=
        (hmem_SN.sub (hW.memLp_two (pathNoiseKernel ρ ε t x γ))).integrable_sq
      exact (ofReal_integral_eq_lintegral_ofReal hint_N (.of_forall fun _ ↦ sq_nonneg _)).symm
    simp_rw [hl_eq]
    have htend0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL2_W
    rw [ENNReal.ofReal_zero] at htend0
    exact htend0.liminf_eq.le
  have hae0 := (lintegral_eq_zero_iff' ?_).mp hfatou
  · filter_upwards [hae0] with om hom
    have hsq0 : ((∫ u in (0 : ℝ)..t, ξEps om (t - u, X u)) -
        W (pathNoiseKernel ρ ε t x γ) om) ^ 2 = 0 :=
      (ENNReal.ofReal_eq_zero.mp hom).antisymm (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · have hm_lim : AEMeasurable (fun om ↦ ∫ u in (0 : ℝ)..t, ξEps om (t - u, X u)) μ :=
      aemeasurable_of_tendsto_metrizable_ae atTop
        (fun N ↦ (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hξ.2.1 _)).aemeasurable)
        hSN_tend_ae
    have hm_W : AEMeasurable (W (pathNoiseKernel ρ ε t x γ)) μ :=
      (hW.memLp_two (pathNoiseKernel ρ ε t x γ)).aestronglyMeasurable.aemeasurable
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((hm_lim.sub hm_W).pow_const 2)

end PathKernelAndQuad

section Counterterms

/-- Unperiodized real-line quadratic functional
$Q_\varepsilon^{\mathbb{R}}(t, \gamma) = \frac{1}{2} \int_0^t \int_0^t
K_\varepsilon(u - v, \sqrt{2}(\gamma_u - \gamma_v))\,\mathrm{d}v\,\mathrm{d}u$. -/
public noncomputable def pathQuadReal (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ) (γ : C(ℝ≥0, ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in Ioc (0 : ℝ) t, ∫ v in Ioc (0 : ℝ) t,
    parabolicRescale 1 (mollCov ρ) ε
      (u - v, fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))

@[simp] public lemma pathQuadReal_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ) (γ : C(ℝ≥0, ℝ)) :
    pathQuadReal ρ ε t γ = (1 / 2 : ℝ) * ∫ u in Ioc (0 : ℝ) t, ∫ v in Ioc (0 : ℝ) t,
      parabolicRescale 1 (mollCov ρ) ε
        (u - v, fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal)) := by rfl

/-- Stationary finite-range Brownian functional
$Z_s(\gamma) = \int_0^\infty K(\tau, \sqrt{2}(\gamma_{s + \tau} - \gamma_s))\,\mathrm{d}\tau$. -/
public noncomputable def kpzZ (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (s : ℝ) (γ : C(ℝ≥0, ℝ)) : ℝ :=
  ∫ τ in Ioi (0 : ℝ),
    mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γ (s + τ).toNNReal - γ s.toNNReal))

@[simp] public lemma kpzZ_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (s : ℝ) (γ : C(ℝ≥0, ℝ)) :
    kpzZ ρ s γ = ∫ τ in Ioi (0 : ℝ),
      mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γ (s + τ).toNNReal - γ s.toNNReal)) := by rfl

/-- Leading BPHZ counterterm functional $c_0(\rho) = \mathbb{E}[Z_0(B)]$ for 1D KPZ. -/
public noncomputable def kpzC0 (ρ : ℝ × (Fin 1 → ℝ) → ℝ) : ℝ :=
  ∫ om, kpzZ ρ 0 (gluedWienerPath om) ∂stdWienerInfinitePi

@[simp] public lemma kpzC0_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) :
    kpzC0 ρ = ∫ om, kpzZ ρ 0 (gluedWienerPath om) ∂stdWienerInfinitePi := by rfl

/-- Finite $O(1)$ BPHZ counterterm functional
$c_1(\rho) = \int_0^\infty \mathrm{Cov}(Z_0(B), Z_h(B))\,\mathrm{d}h$ for 1D KPZ. -/
public noncomputable def kpzC1 (ρ : ℝ × (Fin 1 → ℝ) → ℝ) : ℝ :=
  ∫ h in Ioi (0 : ℝ),
    ∫ om, (kpzZ ρ 0 (gluedWienerPath om) - kpzC0 ρ) *
      (kpzZ ρ h (gluedWienerPath om) - kpzC0 ρ) ∂stdWienerInfinitePi

@[simp] public lemma kpzC1_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) :
    kpzC1 ρ = ∫ h in Ioi (0 : ℝ),
      ∫ om, (kpzZ ρ 0 (gluedWienerPath om) - kpzC0 ρ) *
        (kpzZ ρ h (gluedWienerPath om) - kpzC0 ρ) ∂stdWienerInfinitePi := by rfl

/-- Renormalized Feynman–Kac weight
$\Phi_\varepsilon(t, \gamma) = \exp(Q_\varepsilon(t, \gamma) - c_\varepsilon t)$. -/
public noncomputable def renormFactor (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ) (γ : C(ℝ≥0, ℝ)) : ℝ :=
  Real.exp (pathQuad ρ ε t γ - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t)

@[simp] public lemma renormFactor_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ) (γ : C(ℝ≥0, ℝ)) :
    renormFactor ρ ε t γ =
      Real.exp (pathQuad ρ ε t γ - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t) := by rfl

/-- Unperiodized real-line renormalized weight
$\Phi_\varepsilon^{\mathbb{R}}(t, \gamma) =
\exp(Q_\varepsilon^{\mathbb{R}}(t, \gamma) - c_\varepsilon t)$. -/
public noncomputable def renormFactorReal (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ)
    (γ : C(ℝ≥0, ℝ)) : ℝ :=
  Real.exp (pathQuadReal ρ ε t γ - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t)

@[simp] public lemma renormFactorReal_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ) (γ : C(ℝ≥0, ℝ)) :
    renormFactorReal ρ ε t γ =
      Real.exp (pathQuadReal ρ ε t γ - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t) := by rfl

public lemma kpzZ_eq_Ioc {ρ : ℝ × (Fin 1 → ℝ) → ℝ} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (s : ℝ) (γ : C(ℝ≥0, ℝ)) :
    kpzZ ρ s γ = ∫ τ in Ioc (0 : ℝ) R₀,
      mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γ (s + τ).toNNReal - γ s.toNNReal)) := by
  rw [kpzZ_apply]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun τ hτ ↦ ?_
  have hlt : R₀ < τ := not_le.mp fun hle ↦ hτ.2 ⟨hτ.1, hle⟩
  exact hsupp τ _ (by rw [abs_of_pos (lt_of_le_of_lt hR₀ hlt)]; exact hlt.le)

public lemma kpzZ_continuous {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ) (s : ℝ) :
    Continuous (kpzZ ρ s) := by
  obtain ⟨R₀, M_K, hR₀, _, hsupp, hbd, _⟩ := exists_mollCov_support_bound hρ
  have heq : kpzZ ρ s = fun γ ↦ ∫ τ in Ioc (0 : ℝ) R₀,
      mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γ (s + τ).toNNReal - γ s.toNNReal)) :=
    funext fun γ ↦ kpzZ_eq_Ioc (by linarith) (fun τ y h ↦ (hsupp τ y (Or.inl h)).2) s γ
  rw [heq]
  exact continuous_of_dominated (bound := fun _ ↦ M_K)
    (fun γ ↦ ((mollCov_continuous hρ).comp (continuous_id.prodMk (continuous_pi fun _ ↦
      continuous_const.mul ((γ.continuous.comp (continuous_real_toNNReal.comp
        (continuous_const.add continuous_id))).sub continuous_const)))).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hbd _))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (.of_forall fun τ ↦ (mollCov_continuous hρ).comp (continuous_const.prodMk
      (continuous_pi fun _ ↦ continuous_const.mul
        ((continuous_eval_const (s + τ).toNNReal).sub (continuous_eval_const s.toNNReal)))))

public lemma abs_kpzZ_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {R₀ M_K : ℝ} (hR₀ : 0 ≤ R₀)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K) (s : ℝ) (γ : C(ℝ≥0, ℝ)) :
    |kpzZ ρ s γ| ≤ R₀ * M_K := by
  rw [kpzZ_eq_Ioc hR₀ hsupp s γ, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ τ in Ioc (0 : ℝ) R₀,
          ‖mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (γ (s + τ).toNNReal - γ s.toNNReal))‖
      ≤ ∫ _ in Ioc (0 : ℝ) R₀, M_K := setIntegral_mono_on
          ((mollCov_continuous hρ).comp (continuous_id.prodMk (continuous_pi fun _ ↦
            continuous_const.mul ((γ.continuous.comp (continuous_real_toNNReal.comp
              (continuous_const.add continuous_id))).sub continuous_const)))).norm.integrableOn_Ioc
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          fun _ _ ↦ (Real.norm_eq_abs _).trans_le (hbd _)
    _ = R₀ * M_K := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hR₀]

public lemma kpzZ_negPath {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ)
    (s : ℝ) (γ : C(ℝ≥0, ℝ)) :
    kpzZ ρ s (negPath γ) = kpzZ ρ s γ := by
  simp only [kpzZ_apply, negPath_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  have heq : (fun _ : Fin 1 ↦ Real.sqrt 2 * (-γ (s + τ).toNNReal - -γ s.toNNReal)) =
      -(fun _ : Fin 1 ↦ Real.sqrt 2 * (γ (s + τ).toNNReal - γ s.toNNReal)) := by
    ext _; simp; ring
  rw [heq, mollCov_even_space hρ]

public lemma kpzZ_shift {ρ : ℝ × (Fin 1 → ℝ) → ℝ} {s : ℝ} (hs : 0 ≤ s) (γ : C(ℝ≥0, ℝ)) :
    kpzZ ρ s γ = kpzZ ρ 0 (shiftPath s.toNNReal γ) := by
  simp only [kpzZ_apply, shiftPath_apply, zero_add]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  have h1 : (s + τ).toNNReal = s.toNNReal + τ.toNNReal := Real.toNNReal_add hs (le_of_lt hτ)
  have h2 : (0 : ℝ).toNNReal = 0 := Real.toNNReal_zero
  rw [h1, h2, add_zero, sub_self, sub_zero]

public lemma kpzZ_trunc {ρ : ℝ × (Fin 1 → ℝ) → ℝ} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (γ : C(ℝ≥0, ℝ)) :
    kpzZ ρ 0 (truncPath R₀.toNNReal γ) = kpzZ ρ 0 γ := by
  rw [kpzZ_eq_Ioc hR₀ hsupp 0, kpzZ_eq_Ioc hR₀ hsupp 0]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  simp only [zero_add, truncPath_apply]
  have h1 : min τ.toNNReal R₀.toNNReal = τ.toNNReal :=
    min_eq_left (Real.toNNReal_le_toNNReal hτ.2)
  have h2 : min (0 : ℝ).toNNReal R₀.toNNReal = (0 : ℝ).toNNReal := by simp
  rw [h1, h2]

public lemma kpzZ_cov_eq_zero_of_ge {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    {h : ℝ} (hh : R₀ ≤ h) :
    ∫ om, (kpzZ ρ 0 (gluedWienerPath om) - kpzC0 ρ) *
        (kpzZ ρ h (gluedWienerPath om) - kpzC0 ρ) ∂stdWienerInfinitePi = 0 := by
  have hh_nn : 0 ≤ h := hR₀.trans hh
  have hF_m : Measurable fun γ : C(ℝ≥0, ℝ) ↦ kpzZ ρ 0 γ - kpzC0 ρ :=
    (kpzZ_continuous hρ 0).measurable.sub measurable_const
  obtain ⟨R₁, M₁, hR₁, _, hsupp₁, hbd₁, _⟩ := exists_mollCov_support_bound hρ
  have hF_int : Integrable (fun om ↦ kpzZ ρ 0 (truncPath R₀.toNNReal (gluedWienerPath om)) -
      kpzC0 ρ) stdWienerInfinitePi := by
    refine Integrable.of_bound
      ((hF_m.comp ((measurable_truncPath _).comp measurable_gluedWienerPath)).aestronglyMeasurable)
      (R₁ * M₁ + |kpzC0 ρ|) (.of_forall fun om ↦ ?_)
    have h1 := abs_kpzZ_le hρ (by linarith) (fun τ y h ↦ (hsupp₁ τ y (Or.inl h)).2) hbd₁ 0
      (truncPath R₀.toNNReal (gluedWienerPath om))
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add h1 le_rfl)
  let a : Fin 2 → ℝ≥0 := ![0, h.toNNReal]
  let b : Fin 2 → ℝ≥0 := ![R₀.toNNReal, h.toNNReal + R₀.toNNReal]
  have hab : ∀ j : Fin 2, a j ≤ b j := fun j ↦ by fin_cases j <;> simp [a, b]
  have hsep : ∀ i j : Fin 2, i < j → b i ≤ a j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a, b, Real.toNNReal_le_toNNReal hh]
  have hba : ∀ j : Fin 2, b j - a j = R₀.toNNReal := fun j ↦ by fin_cases j <;> simp [a, b]
  let F : Fin 2 → C(ℝ≥0, ℝ) → ℝ := fun _ γ ↦ kpzZ ρ 0 γ - kpzC0 ρ
  have hprod := integral_prod_disjoint_blocks hab hsep (F := F) (fun _ ↦ hF_m)
    (fun j ↦ by rw [hba j]; exact hF_int)
  have hlhs_eq : (fun om ↦ (kpzZ ρ 0 (gluedWienerPath om) - kpzC0 ρ) *
        (kpzZ ρ h (gluedWienerPath om) - kpzC0 ρ)) =
      fun om ↦ ∏ j : Fin 2,
        F j (truncPath (b j - a j) (shiftPath (a j) (gluedWienerPath om))) := funext fun om ↦ by
    rw [Fin.prod_univ_two]
    dsimp only [F, a, b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [tsub_zero, add_tsub_cancel_left]
    have h0 : shiftPath 0 (gluedWienerPath om) = gluedWienerPath om := by
      ext t; simp [gluedWienerProcess_zero]
    rw [h0, kpzZ_trunc hR₀ hsupp, kpzZ_trunc hR₀ hsupp, ← kpzZ_shift hh_nn]
  rw [hlhs_eq, hprod, Fin.prod_univ_two]
  have hmean0 : (∫ om, F 0 (truncPath (b 0 - a 0) (gluedWienerPath om))
      ∂stdWienerInfinitePi) = 0 := by
    dsimp only [F, a, b]
    simp only [Matrix.cons_val_zero]
    rw [tsub_zero]
    simp_rw [kpzZ_trunc hR₀ hsupp]
    have hint_z : Integrable (fun om ↦ kpzZ ρ 0 (gluedWienerPath om)) stdWienerInfinitePi := by
      refine Integrable.of_bound
        (((kpzZ_continuous hρ 0).measurable.comp measurable_gluedWienerPath).aestronglyMeasurable)
        (R₁ * M₁) (.of_forall fun om ↦ (Real.norm_eq_abs _).trans_le
          (abs_kpzZ_le hρ (by linarith) (fun τ y h ↦ (hsupp₁ τ y (Or.inl h)).2) hbd₁ 0 _))
    rw [integral_sub hint_z (integrable_const _), integral_const, probReal_univ, one_smul,
      kpzC0_apply, sub_self]
  rw [hmean0, zero_mul]

public lemma continuous_pathQuadReal {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (pathQuadReal ρ ε t) := by
  obtain ⟨_, M_K, _, _, _, hbd, _⟩ := exists_mollCov_support_bound hρ
  have hres_c : Continuous (parabolicRescale 1 (mollCov ρ) ε) := by
    have heq : parabolicRescale 1 (mollCov ρ) ε =
        fun tx ↦ (ε ^ 3)⁻¹ * mollCov ρ (tx.1 / ε ^ 2, ε⁻¹ • tx.2) :=
      funext fun tx ↦ by simp [parabolicRescale_of_pos _ hε]
    rw [heq]
    exact continuous_const.mul ((mollCov_continuous hρ).comp
      ((continuous_fst.div_const _).prodMk (continuous_snd.const_smul ε⁻¹)))
  have hC : ∀ z, ‖parabolicRescale 1 (mollCov ρ) ε z‖ ≤ (ε ^ 3)⁻¹ * M_K := fun z ↦ by
    rw [parabolicRescale_of_pos _ hε, norm_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbd _) (by positivity)
  refine continuous_const.mul (continuous_of_dominated (bound := fun _ ↦ t * ((ε ^ 3)⁻¹ * M_K))
    (fun γ ↦ ?_) (fun γ ↦ ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_)
  · exact (continuous_of_dominated (bound := fun _ ↦ (ε ^ 3)⁻¹ * M_K)
      (fun u ↦ (hres_c.comp ((continuous_const.sub continuous_id).prodMk (continuous_pi fun _ ↦
        continuous_const.mul (continuous_const.sub
          (γ.continuous.comp continuous_real_toNNReal))))).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ hC _) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun _ ↦ hres_c.comp ((continuous_id.sub continuous_const).prodMk
        (continuous_pi fun _ ↦ continuous_const.mul
          ((γ.continuous.comp continuous_real_toNNReal).sub
            continuous_const))))).aestronglyMeasurable
  · refine .of_forall fun u ↦ (norm_integral_le_integral_norm _).trans ?_
    calc ∫ v in Ioc (0 : ℝ) t, ‖parabolicRescale 1 (mollCov ρ) ε
            (u - v, fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))‖
        ≤ ∫ _ in Ioc (0 : ℝ) t, (ε ^ 3)⁻¹ * M_K := setIntegral_mono_on
            ((hres_c.comp ((continuous_const.sub continuous_id).prodMk (continuous_pi fun _ ↦
              continuous_const.mul (continuous_const.sub
                (γ.continuous.comp continuous_real_toNNReal))))).norm.integrableOn_Ioc)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun _ _ ↦ hC _
      _ = t * ((ε ^ 3)⁻¹ * M_K) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal ht]
  · refine .of_forall fun u ↦ continuous_of_dominated (bound := fun _ ↦ (ε ^ 3)⁻¹ * M_K)
      (fun γ ↦ (hres_c.comp ((continuous_const.sub continuous_id).prodMk (continuous_pi fun _ ↦
        continuous_const.mul (continuous_const.sub
          (γ.continuous.comp continuous_real_toNNReal))))).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ hC _) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun v ↦ hres_c.comp (continuous_const.prodMk (continuous_pi fun _ ↦
        continuous_const.mul
          ((continuous_eval_const u.toNNReal).sub (continuous_eval_const v.toNNReal)))))

public lemma continuous_renormFactor {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (renormFactor ρ ε t) :=
  Real.continuous_exp.comp ((continuous_pathQuad hρ ε ht).sub continuous_const)

public lemma continuous_renormFactorReal {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (renormFactorReal ρ ε t) :=
  Real.continuous_exp.comp ((continuous_pathQuadReal hρ hε ht).sub continuous_const)

end Counterterms

end ProbabilityTheory.KpzColeHopf
