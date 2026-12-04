module

public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Origin Lower Bounds and Thin-Shell Concentration for Isotropic Log-Concave Densities

Origin density lower bounds and radial thin-shell concentration inequalities for isotropic
log-concave probability densities on finite-dimensional real inner product spaces `E`.

## Main declarations

- **Unconditional layer-cake & Stirling origin lower bounds**:
  `MeasureTheory.isIsotropicDensity_origin_ge` (`2 * Γ((m + 2) / 2) / (π ^ (m / 2) *
  exp ((m + 2) / 2) * (m + 2) ^ (m / 2)) ≤ φ 0`), `MeasureTheory.stirling_origin_lower_bound`,
  `MeasureTheory.isIsotropicDensity_origin_ge_stirling`.
- **Unconditional Gibbs–Jensen `(2πe) ^ (-m / 2)` & `0.24 ^ m` origin lower bounds**:
  `MeasureTheory.isIsotropicDensity_origin_ge_inv_sqrt_two_pi_exp`,
  `MeasureTheory.point_two_four_le_inv_sqrt_two_pi_exp`,
  `MeasureTheory.isIsotropicDensity_origin_ge_point_two_four`,
  `MeasureTheory.isIsotropicDensity_origin_ge_exp_sqrt_log`,
  `MeasureTheory.isIsotropicDensity_origin_ge_exp_sqrt_log_point_two_four`,
  `MeasureTheory.exists_pos_isIsotropicDensity_origin_ge`.
- **Coordinate-free per-density thin-shell predicate, Chebyshev tail & radial truncation bounds**:
  `MeasureTheory.HasThinShellVariance`, `MeasureTheory.hasThinShellVariance_def`,
  `MeasureTheory.hasThinShellVariance_iff`, `MeasureTheory.HasThinShellVariance.mono`,
  `MeasureTheory.HasThinShellVariance.comp_linearIsometryEquiv`,
  `MeasureTheory.hasThinShellVariance_comp_linearIsometryEquiv_iff`,
  `MeasureTheory.thinShell_tail_le`, `MeasureTheory.withDensity_real_tail_le`,
  `MeasureTheory.HasThinShellVariance.tail_le`,
  `MeasureTheory.HasThinShellVariance.withDensity_real_tail_le`,
  `MeasureTheory.isIsotropicDensity_origin_ge_of_hasThinShellVariance`.
- **Positive and negative `[Nontrivial]` witnesses**:
  `MeasureTheory.hasThinShellVariance_prod_uniform_sqrt_three` (isotropic log-concave product
  uniform on `[-√3, √3]²` in `EuclideanSpace ℝ (Fin 2)` with `γ = 1000`),
  `MeasureTheory.not_hasThinShellVariance_prod_uniform_sqrt_three_half` (sharp constant failure at
  `γ = 1 / 2`), `MeasureTheory.not_hasThinShellVariance_of_nonpos`,
  `MeasureTheory.not_isIsotropicDensity_uniform_ten_origin_lt` (non-isotropic centered log-concave
  uniform on `[-10, 10]` violating `0.24 ^ m`),
  `MeasureTheory.not_origin_ge_exp_sqrt_log_neg_gamma` (sharpness of `0 ≤ γ` at `γ = -10`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace MeasureTheory

section OriginLowerBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma orthogonal_singleton_ne_top {v : E} (hv : v ≠ 0) : (ℝ ∙ v)ᗮ ≠ ⊤ := fun htop ↦
  hv (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    have hv_mem : v ∈ (ℝ ∙ v)ᗮ := htop ▸ Submodule.mem_top
    rwa [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq] at hv_mem)))

private lemma volume_real_halfspace_inter_ball {v : E} (hv : v ≠ 0) {r : ℝ} :
    volume.real ({x : E | 0 ≤ ⟪v, x⟫} ∩ Metric.ball 0 r) =
      (1 / 2 : ℝ) * volume.real (Metric.ball (0 : E) r) := by
  let H : Set E := {x : E | 0 ≤ ⟪v, x⟫}; let B : Set E := Metric.ball (0 : E) r
  let A : Set E := H ∩ B; let A' : Set E := (-H) ∩ B
  have hH_meas : MeasurableSet H :=
    (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
  have hA_meas : MeasurableSet A := hH_meas.inter Metric.isOpen_ball.measurableSet
  have hA'_meas : MeasurableSet A' := hH_meas.neg.inter Metric.isOpen_ball.measurableSet
  have hvol_neg : volume.real A' = volume.real A := by
    rw [show A' = -A by ext x; simp [A', A, H, B], measureReal_def, measureReal_def]
    have he := (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving
    have hpre : ((LinearIsometryEquiv.neg ℝ (E := E)) ⁻¹' (-A)) = A := by ext x; simp
    conv_rhs => rw [← hpre, he.measure_preimage hA_meas.neg.nullMeasurableSet]
  have hunion : A ∪ A' = B := by
    ext x; simp only [A, A', H, B, Set.mem_union, Set.mem_inter_iff, Set.mem_neg, mem_ofPred_eq,
      inner_neg_right, neg_nonneg]
    exact ⟨fun h ↦ h.elim And.right And.right, fun hx ↦
      (le_total 0 ⟪v, x⟫).elim (fun h ↦ Or.inl ⟨h, hx⟩) (fun h ↦ Or.inr ⟨h, hx⟩)⟩
  have hinter : volume (A ∩ A') = 0 := measure_mono_null (fun x hx ↦ by
      change x ∈ (ℝ ∙ v)ᗮ; rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact le_antisymm (by simpa [H, inner_neg_right] using hx.2.1) hx.1.1)
    (Measure.addHaar_submodule volume (ℝ ∙ v)ᗮ (orthogonal_singleton_ne_top hv))
  have hB_fin : volume B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have h := measure_union_add_inter (μ := volume) A hA'_meas; rw [hunion, hinter, add_zero] at h
  have hr' : volume.real B = volume.real A + volume.real A' := by
    simp only [measureReal_def]; rw [h, ENNReal.toReal_add
      (ne_top_of_le_ne_top hB_fin (measure_mono inter_subset_right))
      (ne_top_of_le_ne_top hB_fin (measure_mono inter_subset_right))]
  change volume.real A = (1 / 2 : ℝ) * volume.real B; linarith

private lemma halfspace_layercake_bound {φ : E → ℝ} (hiso : IsIsotropicDensity φ)
    (hlc : IsLogConcaveDensity φ) (hm_pos : 0 < Module.finrank ℝ E)
    {v : E} (hv : v ≠ 0) (hle_H : ∀ x : E, 0 ≤ ⟪v, x⟫ → φ x ≤ φ 0) {ρ : ℝ} (hρ_pos : 0 < ρ) :
    ρ * (∫ x in {x : E | 0 ≤ ⟪v, x⟫}, φ x) -
        (volume.real (Metric.ball (0 : E) 1) * φ 0 / ((Module.finrank ℝ E : ℝ) + 2)) *
          ρ ^ (((Module.finrank ℝ E : ℝ) + 2) / 2) ≤ (Module.finrank ℝ E : ℝ) := by
  have hprob := hlc.isProbabilityDensity
  set m : ℕ := Module.finrank ℝ E; let H : Set E := {x : E | 0 ≤ ⟪v, x⟫}
  set β : ℝ := ∫ x in H, φ x; set κ : ℝ := volume.real (Metric.ball (0 : E) 1)
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hm_pos
  have hH_meas : MeasurableSet H :=
    (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
  let φ₀ : E → ℝ := (interior (Function.support φ)).indicator φ
  have hφ₀_meas : Measurable φ₀ := hlc.measurable_indicator_interior_support
  have hφ₀_ae : φ₀ =ᵐ[volume] φ := hlc.indicator_interior_support_ae_eq
  have hφ₀_nn (x : E) : 0 ≤ φ₀ x := indicator_nonneg (fun y _ ↦ hprob.nonneg y) x
  let μH : Measure E := volume.restrict H; let μI : Measure ℝ := volume.restrict (Ioc 0 ρ)
  have _ : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let G : E × ℝ → ℝ := fun p ↦ if p.2 ≤ ‖p.1‖ ^ 2 then φ₀ p.1 else 0
  have hG_meas : Measurable G := Measurable.ite
    (measurableSet_le measurable_snd
      (by fun_prop : Continuous fun p : E × ℝ ↦ ‖p.1‖ ^ 2).measurable)
    (hφ₀_meas.comp measurable_fst) measurable_const
  have hIoc_fin : volume (Ioc 0 ρ) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hIoc_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 ρ) volume := integrableOn_const hIoc_fin
  have hG_int : Integrable G (μH.prod μI) :=
    (((hprob.integrable.congr hφ₀_ae.symm).integrableOn).smul_prod hIoc_int).mono'
      hG_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ by
        dsimp only [G, smul_eq_mul]
        split_ifs <;> simp [Real.norm_of_nonneg (hφ₀_nn p.1), hφ₀_nn p.1])
  have hG_lhs : ∫ p : E × ℝ, G p ∂(μH.prod μI) = ∫ x in H, min (‖x‖ ^ 2) ρ * φ x := by
    rw [integral_prod _ hG_int]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hφ₀_ae] with x hx
    have hslice : (∫ τ : ℝ, G (x, τ) ∂μI) =
        φ₀ x * ∫ τ in Ioc 0 ρ, (if τ ≤ ‖x‖ ^ 2 then (1 : ℝ) else 0) := by
      rw [← integral_const_mul]; congr 1; ext τ; dsimp only [G]; split_ifs <;> ring
    have hind_sq : (fun τ : ℝ ↦ if τ ≤ ‖x‖ ^ 2 then (1 : ℝ) else 0) =
        (Iic (‖x‖ ^ 2)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext τ; by_cases hτ : τ ≤ ‖x‖ ^ 2 <;> simp [hτ]
    rw [hslice, hind_sq, setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
      mul_one, show Ioc 0 ρ ∩ Iic (‖x‖ ^ 2) = Ioc 0 (min (‖x‖ ^ 2) ρ) by ext τ; simp [and_comm],
      Real.volume_real_Ioc, sub_zero, max_eq_left (le_min (sq_nonneg ‖x‖) hρ_pos.le), hx, mul_comm]
  have hslice_eq (τ : ℝ) : ∫ x in H, G (x, τ) = ∫ x in {x ∈ H | τ ≤ ‖x‖ ^ 2}, φ x := by
    rw [show (fun x : E ↦ G (x, τ)) = fun x ↦ {x : E | τ ≤ ‖x‖ ^ 2}.indicator φ₀ x by
        ext x; by_cases hx : τ ≤ ‖x‖ ^ 2 <;> simp [G, hx],
      setIntegral_indicator
        (isClosed_le continuous_const (by fun_prop : Continuous fun x : E ↦ ‖x‖ ^ 2)).measurableSet,
      show H ∩ {x : E | τ ≤ ‖x‖ ^ 2} = {x ∈ H | τ ≤ ‖x‖ ^ 2} by ext x; simp]
    exact integral_congr_ae (ae_restrict_of_ae hφ₀_ae)
  have hG_rhs : ∫ p : E × ℝ, G p ∂(μH.prod μI) =
      ∫ τ in Ioc 0 ρ, ∫ x in {x ∈ H | τ ≤ ‖x‖ ^ 2}, φ x :=
    (integral_prod_symm _ hG_int).trans
      (setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ hslice_eq τ)
  have hupper : ∫ x in H, min (‖x‖ ^ 2) ρ * φ x ≤ (m : ℝ) := by
    have h1 : ∫ x in H, min (‖x‖ ^ 2) ρ * φ x ≤ ∫ x in H, ‖x‖ ^ 2 * φ x :=
      setIntegral_mono_on ((hprob.integrable.const_mul ρ).integrableOn.mono'
        ((continuous_norm.pow 2 |>.min continuous_const).measurable.aestronglyMeasurable.mul
          hprob.integrable.integrableOn.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg ‖x‖) hρ_pos.le) (hprob.nonneg x))]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hprob.nonneg x)))
        hiso.integrable_norm_sq_mul.integrableOn hH_meas
        fun x _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (hprob.nonneg x)
    linarith [setIntegral_le_integral (s := H) hiso.integrable_norm_sq_mul
      (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hprob.nonneg x)),
      hiso.integral_norm_sq_mul_eq_finrank]
  have hlower_pt : ∀ τ ∈ Ioc 0 ρ,
      β - (1 / 2 : ℝ) * κ * φ 0 * τ ^ ((m : ℝ) / 2) ≤
        ∫ x in {x ∈ H | τ ≤ ‖x‖ ^ 2}, φ x := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := hτ.1; let r : ℝ := Real.sqrt τ
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hτ_pos
    have hdiff : {x ∈ H | τ ≤ ‖x‖ ^ 2} = H \ (H ∩ Metric.ball 0 r) := by
      ext x; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, Metric.mem_ball,
        dist_zero_right, not_and, not_lt]
      refine ⟨fun ⟨hxH, hτx⟩ ↦ ⟨hxH, fun _ ↦ ?_⟩, fun ⟨hxH, hrx⟩ ↦ ⟨hxH, ?_⟩⟩
      · rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt hτx
      · have hle : r ≤ ‖x‖ := hrx hxH; nlinarith [Real.mul_self_sqrt hτ_pos.le]
    rw [hdiff, setIntegral_sdiff (hH_meas.inter Metric.isOpen_ball.measurableSet)
      hprob.integrable.integrableOn inter_subset_left]
    have hle_const : ∫ x in H ∩ Metric.ball 0 r, φ x ≤ ∫ _ in H ∩ Metric.ball 0 r, φ 0 :=
      setIntegral_mono_on hprob.integrable.integrableOn
        (integrableOn_const (ne_top_of_le_ne_top Metric.isBounded_ball.measure_lt_top.ne
          (measure_mono inter_subset_right))) (hH_meas.inter Metric.isOpen_ball.measurableSet)
        fun x hx ↦ hle_H x hx.1
    rw [setIntegral_const, smul_eq_mul, volume_real_halfspace_inter_ball hv,
      show volume.real (Metric.ball (0 : E) r) = κ * r ^ m by
        rw [measureReal_def, Measure.addHaar_ball volume 0 hr_pos.le, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hr_pos.le _), mul_comm]; rfl,
      show r ^ m = τ ^ ((m : ℝ) / 2) by
        rw [← Real.rpow_natCast r m, show r = τ ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow τ,
          ← Real.rpow_mul hτ_pos.le]; congr 1; ring] at hle_const; linarith
  have hrpow_int : IntegrableOn (fun τ : ℝ ↦ (1 / 2 : ℝ) * κ * φ 0 * τ ^ ((m : ℝ) / 2))
      (Ioc 0 ρ) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ_pos.le).mp
      (intervalIntegral.intervalIntegrable_rpow (μ := volume)
        (Or.inl (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)))).const_mul ((1 / 2 : ℝ) * κ * φ 0)
  have hc_int : IntegrableOn (fun _ : ℝ ↦ β) (Ioc 0 ρ) volume := integrableOn_const hIoc_fin
  have hmono : ∫ τ in Ioc 0 ρ, (β - (1 / 2 : ℝ) * κ * φ 0 * τ ^ ((m : ℝ) / 2)) ≤
      ∫ τ in Ioc 0 ρ, ∫ x in {x ∈ H | τ ≤ ‖x‖ ^ 2}, φ x :=
    setIntegral_mono_on (hc_int.sub hrpow_int)
      (hG_int.integral_prod_right.congr (ae_of_all _ fun τ ↦ hslice_eq τ))
      measurableSet_Ioc hlower_pt
  have heval : ∫ τ in Ioc 0 ρ, (β - (1 / 2 : ℝ) * κ * φ 0 * τ ^ ((m : ℝ) / 2)) =
      ρ * β - (κ * φ 0 / ((m : ℝ) + 2)) * ρ ^ (((m : ℝ) + 2) / 2) := by
    rw [integral_sub hc_int hrpow_int, setIntegral_const, Real.volume_real_Ioc_of_le hρ_pos.le,
      sub_zero, smul_eq_mul, integral_const_mul, ← intervalIntegral.integral_of_le hρ_pos.le,
      integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) m] : (-1 : ℝ) < (m : ℝ) / 2)),
      Real.zero_rpow (by positivity : (m : ℝ) / 2 + 1 ≠ 0), sub_zero,
      show (m : ℝ) / 2 + 1 = ((m : ℝ) + 2) / 2 by ring]
    field_simp [(by positivity : (m : ℝ) + 2 ≠ 0)]
  linarith [hG_lhs, hG_rhs]

/-- **Origin lower bound for isotropic log-concave densities** (layer-cake / Markov bound):
for any isotropic log-concave probability density `φ` on `E` (`m := Module.finrank ℝ E`),
`2 * Γ((m + 2) / 2) / (π^(m/2) * exp((m + 2)/2) * (m + 2)^(m/2)) ≤ φ 0`. -/
theorem isIsotropicDensity_origin_ge {φ : E → ℝ} (hiso : IsIsotropicDensity φ)
    (hlc : IsLogConcaveDensity φ) :
    2 * Real.Gamma (((Module.finrank ℝ E : ℝ) + 2) / 2) /
        (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (((Module.finrank ℝ E : ℝ) + 2) / 2) *
          ((Module.finrank ℝ E : ℝ) + 2) ^ ((Module.finrank ℝ E : ℝ) / 2)) ≤ φ 0 := by
  set m : ℕ := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have _ : Subsingleton E := Module.finrank_zero_iff.mp hm0
    have hphi0_eq : φ 0 = 1 := by
      have h1 := hiso.isProbabilityDensity.integral_eq_one
      rwa [show φ = fun _ ↦ φ 0 from funext fun x ↦ by rw [Subsingleton.elim x 0],
        integral_const, measureReal_def, TauCeti.volume_eq_one_of_subsingleton Set.univ_nonempty,
        ENNReal.toReal_one, smul_eq_mul, one_mul] at h1
    rw [hm0, Nat.cast_zero, zero_add, zero_div, Real.rpow_zero, Real.rpow_zero, mul_one,
      one_mul, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, mul_one, hphi0_eq]
    exact (div_le_one (Real.exp_pos 1)).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  · obtain ⟨v, hv, hle_H⟩ := hiso.exists_halfspace_le_origin hlc hm_pos
    have hφ0_pos : 0 < φ 0 := hlc.pos_at_zero_of_isCentered hiso.isCenteredDensity
    set β : ℝ := ∫ x in {x : E | 0 ≤ ⟪v, x⟫}, φ x
    have hβ_ge : Real.exp (-1) ≤ β :=
      grunbaum_centered_logConcave_zero hiso.isCenteredDensity hlc v
    have hβ_pos : 0 < β := (Real.exp_pos (-1)).trans_le hβ_ge
    set κ : ℝ := volume.real (Metric.ball (0 : E) 1)
    have hκ_eq : κ = Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) :=
      TauCeti.volume_real_unitBall
    have hκ_pos : 0 < κ := hκ_eq ▸
      div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
    set ρ : ℝ := (2 * β / (κ * φ 0)) ^ ((2 : ℝ) / (m : ℝ))
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
    have hcomb := halfspace_layercake_bound hiso hlc hm_pos hv hle_H hρ_pos
    have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hpow_m2 : ρ ^ ((m : ℝ) / 2) = 2 * β / (κ * φ 0) := by
      dsimp only [ρ]; rw [← Real.rpow_mul (by positivity),
        show (2 : ℝ) / (m : ℝ) * ((m : ℝ) / 2) = 1 by field_simp [hm_pos'.ne'], Real.rpow_one]
    rw [show ρ ^ (((m : ℝ) + 2) / 2) = ρ * ρ ^ ((m : ℝ) / 2) by
        rw [show (((m : ℝ) + 2) / 2) = 1 + (m : ℝ) / 2 by ring, Real.rpow_add hρ_pos,
          Real.rpow_one],
      hpow_m2, show ρ * β - (κ * φ 0 / ((m : ℝ) + 2)) * (ρ * (2 * β / (κ * φ 0))) =
        ρ * β * ((m : ℝ) / ((m : ℝ) + 2)) by
          field_simp [hκ_pos.ne', hφ0_pos.ne', (by positivity : (m : ℝ) + 2 ≠ 0)]; ring] at hcomb
    have hle_m2 : ρ * (β / ((m : ℝ) + 2)) ≤ 1 :=
      le_of_mul_le_mul_right (by convert hcomb using 1 <;> ring :
        ρ * (β / ((m : ℝ) + 2)) * (m : ℝ) ≤ 1 * (m : ℝ)) hm_pos'
    have hρ_le : ρ ≤ ((m : ℝ) + 2) / β := by
      rwa [← le_div_iff₀ (div_pos hβ_pos (by positivity)), div_div_eq_mul_div, one_mul] at hle_m2
    have hpow_le := Real.rpow_le_rpow hρ_pos.le hρ_le (by positivity : 0 ≤ (m : ℝ) / 2)
    rw [hpow_m2, Real.div_rpow (by positivity) hβ_pos.le] at hpow_le
    have hphi0_ge : 2 * β ^ (((m : ℝ) + 2) / 2) / (κ * ((m : ℝ) + 2) ^ ((m : ℝ) / 2)) ≤ φ 0 := by
      rw [div_le_iff₀ (by positivity : 0 < κ * ((m : ℝ) + 2) ^ ((m : ℝ) / 2))]
      have hmul :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ κ * φ 0 * β ^ ((m : ℝ) / 2))
      have hlhs : κ * φ 0 * β ^ ((m : ℝ) / 2) * (2 * β / (κ * φ 0)) =
          2 * β ^ (((m : ℝ) + 2) / 2) := by
        rw [show (((m : ℝ) + 2) / 2) = (m : ℝ) / 2 + 1 by ring, Real.rpow_add hβ_pos, Real.rpow_one]
        field_simp [hκ_pos.ne', hφ0_pos.ne']
      have hrhs : κ * φ 0 * β ^ ((m : ℝ) / 2) *
          (((m : ℝ) + 2) ^ ((m : ℝ) / 2) / β ^ ((m : ℝ) / 2)) =
          φ 0 * (κ * ((m : ℝ) + 2) ^ ((m : ℝ) / 2)) := by
        field_simp [(Real.rpow_pos_of_pos hβ_pos _).ne']
      linarith
    have hβ_exp : Real.exp (-(((m : ℝ) + 2) / 2)) ≤ β ^ (((m : ℝ) + 2) / 2) := by
      rw [show -(((m : ℝ) + 2) / 2) = (-1) * (((m : ℝ) + 2) / 2) by ring, Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_pos _).le hβ_ge (by positivity)
    refine le_trans ?_ ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβ_exp (by norm_num)) (by positivity)).trans hphi0_ge)
    rw [hκ_eq, show (m : ℝ) / 2 + 1 = ((m : ℝ) + 2) / 2 by ring, Real.exp_neg]
    field_simp [(Real.Gamma_pos_of_pos (by positivity)).ne',
      (Real.rpow_pos_of_pos Real.pi_pos _).ne',
      (Real.rpow_pos_of_pos (by positivity) _).ne', (Real.exp_pos _).ne']; exact le_rfl

/-- **Stirling lower bound** on the layer-cake origin estimate for `1 ≤ m`:
`√(π * (m + 2)) / e² * (1 / (e * √(2π))) ^ m ≤
2 * Γ((m + 2) / 2) / (π^(m/2) * exp((m + 2)/2) * (m + 2)^(m/2))`. -/
theorem stirling_origin_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (Real.pi * ((m : ℝ) + 2)) / Real.exp 2 *
        (1 / (Real.exp 1 * Real.sqrt (2 * Real.pi))) ^ m ≤
      2 * Real.Gamma (((m : ℝ) + 2) / 2) /
        (Real.pi ^ ((m : ℝ) / 2) * Real.exp (((m : ℝ) + 2) / 2) *
          ((m : ℝ) + 2) ^ ((m : ℝ) / 2)) := by
  have ht : (1 : ℝ) ≤ ((m : ℝ) + 2) / 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hst := Real.stirling_le_Gamma_of_one_le ht
  have hden1 : 0 < Real.pi ^ ((m : ℝ) / 2) * ((m : ℝ) + 2) ^ ((m : ℝ) / 2) := by positivity
  have hdiv := div_le_div_of_nonneg_right hst hden1.le
  rw [show ((m : ℝ) + 2) / 2 - 1 / 2 = ((m : ℝ) + 1) / 2 by ring,
    Real.stirling_half_add_one_div_pi_mul_add_two_eq m] at hdiv
  have hmul := mul_le_mul_of_nonneg_left hdiv
    (div_nonneg zero_le_two (Real.exp_pos (((m : ℝ) + 2) / 2)).le)
  have hrhs_eq : (2 / Real.exp (((m : ℝ) + 2) / 2)) *
      (Real.Gamma (((m : ℝ) + 2) / 2) /
        (Real.pi ^ ((m : ℝ) / 2) * ((m : ℝ) + 2) ^ ((m : ℝ) / 2))) =
      2 * Real.Gamma (((m : ℝ) + 2) / 2) /
        (Real.pi ^ ((m : ℝ) / 2) * Real.exp (((m : ℝ) + 2) / 2) *
          ((m : ℝ) + 2) ^ ((m : ℝ) / 2)) := by ring
  have hlhs_eq : (1 / Real.exp (((m : ℝ) + 2) / 2)) *
      (Real.sqrt (Real.pi * ((m : ℝ) + 2)) / Real.exp 1 *
        (2 * Real.pi * Real.exp 1) ^ (-((m : ℝ) / 2))) =
      Real.sqrt (Real.pi * ((m : ℝ) + 2)) / Real.exp 2 *
        (1 / (Real.exp 1 * Real.sqrt (2 * Real.pi))) ^ m := by
    have hexp_split : Real.exp (((m : ℝ) + 2) / 2) = Real.exp 1 * Real.exp ((m : ℝ) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_two : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hpow_rhs : (1 / (Real.exp 1 * Real.sqrt (2 * Real.pi))) ^ m =
        (Real.exp ((m : ℝ) / 2))⁻¹ * (2 * Real.pi * Real.exp 1) ^ (-((m : ℝ) / 2)) := by
      rw [one_div, inv_pow, mul_pow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (Real.exp 1) m,
        ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) m,
        ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (m : ℝ) = (m : ℝ) / 2 by ring,
        Real.exp_one_rpow (m : ℝ),
        Real.rpow_neg (by positivity),
        Real.mul_rpow (by positivity) (Real.exp_pos 1).le,
        Real.exp_one_rpow ((m : ℝ) / 2),
        show Real.exp (m : ℝ) = Real.exp ((m : ℝ) / 2) * Real.exp ((m : ℝ) / 2) by
          rw [← Real.exp_add]; congr 1; ring]
      rw [mul_inv, mul_inv, mul_inv]; ring
    rw [hexp_split, hexp_two, hpow_rhs]; ring
  have h12 : (1 / Real.exp (((m : ℝ) + 2) / 2)) *
      (Real.sqrt (Real.pi * ((m : ℝ) + 2)) / Real.exp 1 *
        (2 * Real.pi * Real.exp 1) ^ (-((m : ℝ) / 2))) ≤
      (2 / Real.exp (((m : ℝ) + 2) / 2)) *
      (Real.sqrt (Real.pi * ((m : ℝ) + 2)) / Real.exp 1 *
        (2 * Real.pi * Real.exp 1) ^ (-((m : ℝ) / 2))) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right one_le_two (Real.exp_pos _).le) (by positivity)
  linarith [hlhs_eq, hrhs_eq]

/-- **Stirling form of the unconditional layer-cake origin lower bound** (`1 ≤ finrank ℝ E`):
`√(π * (m + 2)) / e² * (1 / (e * √(2π))) ^ m ≤ φ 0`. -/
theorem isIsotropicDensity_origin_ge_stirling {φ : E → ℝ} (hiso : IsIsotropicDensity φ)
    (hlc : IsLogConcaveDensity φ) (hm : 1 ≤ Module.finrank ℝ E) :
    Real.sqrt (Real.pi * ((Module.finrank ℝ E : ℝ) + 2)) / Real.exp 2 *
        (1 / (Real.exp 1 * Real.sqrt (2 * Real.pi))) ^ Module.finrank ℝ E ≤ φ 0 :=
  (stirling_origin_lower_bound hm).trans (isIsotropicDensity_origin_ge hiso hlc)

end OriginLowerBound

section GibbsJensen
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_inner_support_log_le {φ : E → ℝ} (hcent : IsCenteredDensity φ)
    (hlc : IsLogConcaveDensity φ) :
    ∃ v : E, ∀ x ∈ interior (Function.support φ), Real.log (φ x) ≤ Real.log (φ 0) + ⟪v, x⟫ := by
  let U : Set E := interior (Function.support φ)
  have h0U : (0 : E) ∈ U := hlc.zero_mem_interior_support_of_isCentered hcent
  have hU_open : IsOpen U := isOpen_interior
  have hU_conv : Convex ℝ U := hlc.convex_support.interior
  have hφ_pos : ∀ x ∈ U, 0 < φ x := fun x hx ↦
    lt_of_le_of_ne (hlc.isProbabilityDensity.nonneg x)
      (Ne.symm (Function.mem_support.mp (interior_subset hx)))
  have hlog_conc : ConcaveOn ℝ U (Real.log ∘ φ) :=
    (isLogConcaveDensity_iff_concaveOn_log.mp hlc).2.2.subset interior_subset hU_conv
  have hlog_cont : ContinuousOn (Real.log ∘ φ) U :=
    hlc.continuousOn_interior_support.log fun x hx ↦ (hφ_pos x hx).ne'
  let S : Set (E × ℝ) := {p : E × ℝ | p.1 ∈ U ∧ p.2 < Real.log (φ p.1)}
  have hS_conv : Convex ℝ S := fun p hp q hq a b ha hb hab ↦ by
    change p.1 ∈ U ∧ p.2 < Real.log (φ p.1) at hp
    change q.1 ∈ U ∧ q.2 < Real.log (φ q.1) at hq
    refine ⟨hU_conv hp.1 hq.1 ha hb hab, ?_⟩
    have hc := hlog_conc.2 hp.1 hq.1 ha hb hab
    simp only [Function.comp_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add] at hc ⊢
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp only [zero_mul, zero_smul, zero_add, one_mul, one_smul]; exact hq.2
    · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2 ha_pos)
        (mul_le_mul_of_nonneg_left hq.2.le hb)).trans_le hc
  have hS_open : IsOpen S := by
    have hcont_diff : ContinuousOn (fun p : E × ℝ ↦ Real.log (φ p.1) - p.2) (U ×ˢ Set.univ) :=
      (hlog_cont.comp continuous_fst.continuousOn Set.mapsTo_fst_prod).sub
        continuous_snd.continuousOn
    rw [show S = (U ×ˢ (Set.univ : Set ℝ)) ∩
        (fun p : E × ℝ ↦ Real.log (φ p.1) - p.2) ⁻¹' Ioi 0 by
      ext p; simp [S, sub_pos]]
    exact hcont_diff.isOpen_inter_preimage (hU_open.prod isOpen_univ) isOpen_Ioi
  have h0_not_mem : (0, Real.log (φ 0)) ∉ S := fun h ↦ lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hS_conv hS_open h0_not_mem
  have hsub1 : (0, Real.log (φ 0) - 1) ∈ S := ⟨h0U, by linarith⟩
  have hf_sub := hf (0, Real.log (φ 0) - 1) hsub1
  have hc_pos : 0 < -f (0, (1 : ℝ)) := by
    have hdecomp : ((0 : E), Real.log (φ 0) - 1) =
        ((0 : E), Real.log (φ 0)) - ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_sub] at hf_sub; linarith
  set c : ℝ := -f (0, (1 : ℝ))
  let ι : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  let v : E := (InnerProductSpace.toDual ℝ E).symm (c⁻¹ • (f.comp ι))
  refine ⟨v, fun x hx ↦ ?_⟩
  have hfx_eq (y : ℝ) : f (x, y) = f (x, 0) - y * c := by
    have hdecomp : (x, y) = (x, (0 : ℝ)) + y • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul]; simp only [c]; ring
  have hf0_eq : f (0, Real.log (φ 0)) = -(Real.log (φ 0) * c) := by
    have hdecomp : ((0 : E), Real.log (φ 0)) = Real.log (φ 0) • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_smul, smul_eq_mul]; simp only [c]; ring
  have hv_eq : ⟪v, x⟫ = c⁻¹ * f (x, 0) := by
    change ⟪(InnerProductSpace.toDual ℝ E).symm (c⁻¹ • (f.comp ι)), x⟫ = _
    rw [InnerProductSpace.toDual_symm_apply]; simp [ι]
  by_contra hlt; push Not at hlt
  let y : ℝ := (Real.log (φ 0) + ⟪v, x⟫ + Real.log (φ x)) / 2
  have hy_lt : y < Real.log (φ x) := by dsimp only [y]; linarith
  have hfy := hf (x, y) ⟨hx, hy_lt⟩
  rw [hfx_eq y, hf0_eq] at hfy
  have h1 : y < Real.log (φ 0) + c⁻¹ * f (x, 0) := by
    have hmul := mul_lt_mul_of_pos_left (by linarith : y * c < Real.log (φ 0) * c + f (x, 0))
      (inv_pos.mpr hc_pos)
    have hl : c⁻¹ * (y * c) = y := by field_simp [hc_pos.ne']
    have hr : c⁻¹ * (Real.log (φ 0) * c + f (x, 0)) = Real.log (φ 0) + c⁻¹ * f (x, 0) := by
      field_simp [hc_pos.ne']
    linarith
  rw [← hv_eq] at h1; dsimp only [y] at h1; linarith

/-- **Sharp unconditional Gibbs–Jensen origin lower bound**: for every isotropic log-concave
probability density `φ` on `E`, `(1 / √(2πe)) ^ Module.finrank ℝ E ≤ φ 0`. -/
theorem isIsotropicDensity_origin_ge_inv_sqrt_two_pi_exp {φ : E → ℝ}
    (hiso : IsIsotropicDensity φ) (hlc : IsLogConcaveDensity φ) :
    (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) ^ Module.finrank ℝ E ≤ φ 0 := by
  set m : ℕ := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos m with hm0 | _hm_pos
  · have _ : Subsingleton E := Module.finrank_zero_iff.mp hm0
    have hphi0_eq : φ 0 = 1 := by
      have h1 := hiso.isProbabilityDensity.integral_eq_one
      rwa [show φ = fun _ ↦ φ 0 from funext fun x ↦ by rw [Subsingleton.elim x 0],
        integral_const, measureReal_def, TauCeti.volume_eq_one_of_subsingleton Set.univ_nonempty,
        ENNReal.toReal_one, smul_eq_mul, one_mul] at h1
    rw [hm0, pow_zero, hphi0_eq]
  · let U : Set E := interior (Function.support φ)
    have hU_meas : MeasurableSet U := isOpen_interior.measurableSet
    have hφ0_pos : 0 < φ 0 := hlc.pos_at_zero_of_isCentered hiso.isCenteredDensity
    have hφ_pos : ∀ x ∈ U, 0 < φ x := fun x hx ↦
      lt_of_le_of_ne (hlc.isProbabilityDensity.nonneg x)
        (Ne.symm (Function.mem_support.mp (interior_subset hx)))
    obtain ⟨v, hv⟩ := exists_inner_support_log_le hiso.isCenteredDensity hlc
    let γG : E → ℝ := InformationTheory.isotropicGaussianPDF (1 : ℝ)
    let C₀ : ℝ := -(m : ℝ) / 2 * Real.log (2 * Real.pi) - Real.log (φ 0)
    let L : E → ℝ := fun x ↦ C₀ * φ x - (1 / 2 : ℝ) * (‖x‖ ^ 2 * φ x) - ⟪v, x⟫ * φ x
    have hpt : ∀ x ∈ U, L x ≤ γG x - φ x := fun x hx ↦ by
      have hγ_pos := InformationTheory.isotropicGaussianPDF_pos (E := E) one_pos x
      have hφx_pos := hφ_pos x hx
      have hkl := Real.log_le_sub_one_of_pos (div_pos hγ_pos hφx_pos)
      rw [Real.log_div hγ_pos.ne' hφx_pos.ne'] at hkl
      have hmul := mul_le_mul_of_nonneg_left hkl hφx_pos.le
      rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hφx_pos.ne'] at hmul
      have hlog_γ : Real.log (γG x) = -(m : ℝ) / 2 * Real.log (2 * Real.pi) -
          (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
        simp only [γG, InformationTheory.isotropicGaussianPDF_apply one_pos, mul_one]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow (by positivity),
          Real.log_exp]; ring
      have hlog_φ := hv x hx
      have hsub_le : C₀ - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪v, x⟫ ≤ Real.log (γG x) - Real.log (φ x) := by
        dsimp only [C₀]; linarith
      have hmul2 := mul_le_mul_of_nonneg_left hsub_le hφx_pos.le
      have hL_eq : L x = φ x * (C₀ - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪v, x⟫) := by
        dsimp only [L]; ring
      linarith
    have hL_int : Integrable L volume :=
      ((hlc.isProbabilityDensity.integrable.const_mul C₀).sub
        (hiso.integrable_norm_sq_mul.const_mul (1 / 2))).sub
        (hiso.isCenteredDensity.integrable_inner_mul v)
    have hR_int : Integrable (fun x ↦ γG x - φ x) volume :=
      (InformationTheory.integrable_isotropicGaussianPDF 1).sub
        hlc.isProbabilityDensity.integrable
    have hint_le : ∫ x in U, L x ≤ ∫ x in U, (γG x - φ x) :=
      setIntegral_mono_on hL_int.integrableOn hR_int.integrableOn hU_meas hpt
    have hU_ae : ∀ {w : E → ℝ}, Integrable (fun x ↦ w x * φ x) volume →
        ∫ x in U, w x * φ x = ∫ x : E, w x * φ x := fun {w} _ ↦ by
      rw [← integral_indicator hU_meas]
      refine integral_congr_ae ?_
      filter_upwards [hlc.indicator_interior_support_ae_eq] with x hx
      by_cases hxU : x ∈ U
      · simp [hxU]
      · have hx0 : φ x = 0 := by simpa [U, hxU] using hx.symm
        simp [hxU, hx0]
    have hL_eval : ∫ x in U, L x = C₀ - (m : ℝ) / 2 := by
      have hL_rew : ∫ x in U, L x = C₀ * (∫ x in U, φ x) -
          (1 / 2 : ℝ) * (∫ x in U, ‖x‖ ^ 2 * φ x) - ∫ x in U, ⟪v, x⟫ * φ x := by
        dsimp only [L]
        have h1 : IntegrableOn (fun x ↦ C₀ * φ x) U volume :=
          (hlc.isProbabilityDensity.integrable.const_mul C₀).integrableOn
        have h2 : IntegrableOn (fun x ↦ 1 / 2 * (‖x‖ ^ 2 * φ x)) U volume :=
          (hiso.integrable_norm_sq_mul.const_mul (1 / 2)).integrableOn
        have h12 : IntegrableOn (fun x ↦ C₀ * φ x - 1 / 2 * (‖x‖ ^ 2 * φ x)) U volume :=
          h1.sub h2
        rw [integral_sub (f := fun x ↦ C₀ * φ x - 1 / 2 * (‖x‖ ^ 2 * φ x))
            (g := fun x ↦ ⟪v, x⟫ * φ x) h12
            (hiso.isCenteredDensity.integrable_inner_mul v).integrableOn,
          integral_sub (f := fun x ↦ C₀ * φ x) (g := fun x ↦ 1 / 2 * (‖x‖ ^ 2 * φ x)) h1 h2,
          integral_const_mul, integral_const_mul]
      have hφ_U : ∫ x in U, φ x = 1 := by
        simpa using (hU_ae (w := fun _ ↦ (1 : ℝ))
          (by simpa using hlc.isProbabilityDensity.integrable)).trans
          (by simpa using hlc.isProbabilityDensity.integral_eq_one)
      have hsq_U : ∫ x in U, ‖x‖ ^ 2 * φ x = (m : ℝ) :=
        (hU_ae hiso.integrable_norm_sq_mul).trans hiso.integral_norm_sq_mul_eq_finrank
      have hv_U : ∫ x in U, ⟪v, x⟫ * φ x = 0 :=
        (hU_ae (hiso.isCenteredDensity.integrable_inner_mul v)).trans
          (hiso.isCenteredDensity.integral_inner_mul_eq_zero v)
      rw [hL_rew, hφ_U, hsq_U, hv_U]; ring
    have hR_eval : ∫ x in U, (γG x - φ x) ≤ 0 := by
      rw [integral_sub (InformationTheory.integrable_isotropicGaussianPDF 1).integrableOn
          hlc.isProbabilityDensity.integrable.integrableOn]
      have hγ_le : ∫ x in U, γG x ≤ 1 := by
        calc ∫ x in U, γG x ≤ ∫ x : E, γG x :=
              setIntegral_le_integral (InformationTheory.integrable_isotropicGaussianPDF 1)
                (ae_of_all _ (InformationTheory.isotropicGaussianPDF_nonneg 1))
          _ = 1 := InformationTheory.integral_isotropicGaussianPDF one_pos
      have hφ_U : ∫ x in U, φ x = 1 := by
        simpa using (hU_ae (w := fun _ ↦ (1 : ℝ))
          (by simpa using hlc.isProbabilityDensity.integrable)).trans
          (by simpa using hlc.isProbabilityDensity.integral_eq_one)
      linarith
    have hlog_bound : -((m : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1) ≤ Real.log (φ 0) := by
      have hlog_pi_e : Real.log (2 * Real.pi * Real.exp 1) = Real.log (2 * Real.pi) + 1 := by
        rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
      rw [hlog_pi_e]; dsimp only [C₀] at hL_eval; linarith
    have hexp_le := Real.exp_le_exp.mpr hlog_bound
    rw [Real.exp_log hφ0_pos] at hexp_le
    refine le_trans ?_ hexp_le
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), Real.rpow_def_of_pos (by positivity)]
    exact (Real.exp_eq_exp.mpr (by ring)).le

/-- Numerical bound `(0.24 : ℝ) ≤ 1 / √(2 * π * e)`. -/
theorem point_two_four_le_inv_sqrt_two_pi_exp :
    (0.24 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi * Real.exp 1) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hprod : 2 * Real.pi * Real.exp 1 < (0.24 : ℝ)⁻¹ ^ 2 := by
    have h1 : 2 * Real.pi * Real.exp 1 < 2 * 3.1416 * 2.7182818286 := by nlinarith [Real.pi_pos]
    norm_num at h1 ⊢; linarith
  have hsqrt : Real.sqrt (2 * Real.pi * Real.exp 1) ≤ (0.24 : ℝ)⁻¹ :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num, hprod.le⟩)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  nlinarith

/-- Concrete numerical origin lower bound `(0.24 : ℝ) ^ Module.finrank ℝ E ≤ φ 0` for any
isotropic log-concave probability density `φ`. -/
theorem isIsotropicDensity_origin_ge_point_two_four {φ : E → ℝ}
    (hiso : IsIsotropicDensity φ) (hlc : IsLogConcaveDensity φ) :
    (0.24 : ℝ) ^ Module.finrank ℝ E ≤ φ 0 :=
  (pow_le_pow_left₀ (by norm_num) point_two_four_le_inv_sqrt_two_pi_exp _).trans
    (isIsotropicDensity_origin_ge_inv_sqrt_two_pi_exp hiso hlc)

/-- Unconditional (under standard Lean axioms) subexponentially attenuated `(1 / √(2πe))^m` origin
lower bound for any
`γ ≥ 0` and any isotropic log-concave probability density `φ` on `E`:
`exp (-γ * √m * (log (m + 1)) ^ 4) * (1 / √(2πe)) ^ m ≤ φ 0`. -/
theorem isIsotropicDensity_origin_ge_exp_sqrt_log {φ : E → ℝ}
    (hiso : IsIsotropicDensity φ) (hlc : IsLogConcaveDensity φ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.exp (-γ * Real.sqrt (Module.finrank ℝ E) *
        (Real.log ((Module.finrank ℝ E : ℝ) + 1)) ^ 4) *
      (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) ^ Module.finrank ℝ E ≤ φ 0 := by
  have hexp_le_one : Real.exp (-γ * Real.sqrt (Module.finrank ℝ E) *
      (Real.log ((Module.finrank ℝ E : ℝ) + 1)) ^ 4) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hpow_nn : 0 ≤ (Real.log ((Module.finrank ℝ E : ℝ) + 1)) ^ 4 :=
      (even_iff_two_dvd.mpr ⟨2, rfl⟩).pow_nonneg _
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (Real.sqrt_nonneg _)) hpow_nn
  have hmul : Real.exp (-γ * Real.sqrt (Module.finrank ℝ E) *
        (Real.log ((Module.finrank ℝ E : ℝ) + 1)) ^ 4) *
      (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) ^ Module.finrank ℝ E ≤
      (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) ^ Module.finrank ℝ E := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hexp_le_one (by positivity)
  exact hmul.trans (isIsotropicDensity_origin_ge_inv_sqrt_two_pi_exp hiso hlc)

/-- Unconditional (under standard Lean axioms) subexponentially attenuated `0.24 ^ m` origin lower
bound for any
`γ ≥ 0` and any isotropic log-concave probability density `φ` on `E`. -/
theorem isIsotropicDensity_origin_ge_exp_sqrt_log_point_two_four {φ : E → ℝ}
    (hiso : IsIsotropicDensity φ) (hlc : IsLogConcaveDensity φ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.exp (-γ * Real.sqrt (Module.finrank ℝ E) *
        (Real.log ((Module.finrank ℝ E : ℝ) + 1)) ^ 4) *
      (0.24 : ℝ) ^ Module.finrank ℝ E ≤ φ 0 :=
  (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) point_two_four_le_inv_sqrt_two_pi_exp _)
    (Real.exp_pos _).le).trans (isIsotropicDensity_origin_ge_exp_sqrt_log hiso hlc hγ)

/-- Existential (under standard Lean axioms) Theorem 6.2 lower bound: there exists `γ > 0`
  (witnessed
by `γ = 1`) such
that every isotropic log-concave probability density `φ` on `EuclideanSpace ℝ (Fin m)` satisfies
`exp (-γ * √m * (log (m + 1)) ^ 4) * (1 / √(2πe)) ^ m ≤ φ 0`. -/
theorem exists_pos_isIsotropicDensity_origin_ge :
    ∃ γ > (0 : ℝ), ∀ (m : ℕ) (φ : EuclideanSpace ℝ (Fin m) → ℝ),
      IsIsotropicDensity φ → IsLogConcaveDensity φ →
        Real.exp (-γ * Real.sqrt m * (Real.log ((m : ℝ) + 1)) ^ 4) *
          (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) ^ m ≤ φ 0 :=
  ⟨1, one_pos, fun m φ hiso hlc ↦ by
    simpa using isIsotropicDensity_origin_ge_exp_sqrt_log hiso hlc zero_le_one⟩

end GibbsJensen

section ThinShell

section ThinShellAPI
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Coordinate-free per-density thin-shell radial variance bound with constant `γ > 0`:
`∫ x, (‖x‖² - m)² φ(x) dx ≤ γ * m * (log m)^8`, where `m = Module.finrank ℝ E`. -/
def HasThinShellVariance (φ : E → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧
    Integrable (fun x : E ↦ (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x) volume ∧
    ∫ x : E, (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x ≤
      γ * (Module.finrank ℝ E : ℝ) * (Real.log (Module.finrank ℝ E : ℝ)) ^ 8

theorem hasThinShellVariance_def (φ : E → ℝ) (γ : ℝ) : HasThinShellVariance φ γ ↔
    0 < γ ∧
      Integrable (fun x : E ↦ (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x) volume ∧
      ∫ x : E, (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x ≤
        γ * (Module.finrank ℝ E : ℝ) * (Real.log (Module.finrank ℝ E : ℝ)) ^ 8 := Iff.rfl

@[simp, grind =] theorem hasThinShellVariance_iff {φ : E → ℝ} {γ : ℝ} :
    HasThinShellVariance φ γ ↔
      0 < γ ∧
        Integrable (fun x : E ↦ (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x) volume ∧
        ∫ x : E, (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x ≤
          γ * (Module.finrank ℝ E : ℝ) * (Real.log (Module.finrank ℝ E : ℝ)) ^ 8 := Iff.rfl

/-- Extract positivity of the thin-shell constant `γ`. -/
theorem HasThinShellVariance.pos {φ : E → ℝ} {γ : ℝ} (h : HasThinShellVariance φ γ) : 0 < γ := h.1

/-- Extract integrability of `(‖x‖² - m)² * φ x`. -/
theorem HasThinShellVariance.integrable {φ : E → ℝ} {γ : ℝ} (h : HasThinShellVariance φ γ) :
    Integrable (fun x : E ↦ (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x) volume := h.2.1

/-- Extract the radial variance bound `∫ x, (‖x‖² - m)² * φ x ≤ γ * m * (log m)^8`. -/
theorem HasThinShellVariance.integral_le {φ : E → ℝ} {γ : ℝ} (h : HasThinShellVariance φ γ) :
    ∫ x : E, (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x ≤
      γ * (Module.finrank ℝ E : ℝ) * (Real.log (Module.finrank ℝ E : ℝ)) ^ 8 := h.2.2

/-- Monotonicity of `HasThinShellVariance` in the constant `γ`. -/
theorem HasThinShellVariance.mono {φ : E → ℝ} {γ₁ γ₂ : ℝ} (h₁ : HasThinShellVariance φ γ₁)
    (hle : γ₁ ≤ γ₂) : HasThinShellVariance φ γ₂ :=
  ⟨h₁.pos.trans_le hle, h₁.integrable, h₁.integral_le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
    ((even_iff_two_dvd.mpr ⟨4, rfl⟩).pow_nonneg _))⟩

/-- Precomposing a density with a linear isometry equivalence preserves `HasThinShellVariance`. -/
theorem HasThinShellVariance.comp_linearIsometryEquiv {φ : E → ℝ} {γ : ℝ}
    (h : HasThinShellVariance φ γ) (e : F ≃ₗᵢ[ℝ] E) : HasThinShellVariance (φ ∘ e) γ := by
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := e.toLinearEquiv.finrank_eq
  have heq : (fun y : F ↦ (‖y‖ ^ 2 - (Module.finrank ℝ F : ℝ)) ^ 2 * (φ ∘ e) y) =
      (fun x : E ↦ (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x) ∘ e :=
    funext fun y ↦ by simp only [Function.comp_apply, e.norm_map, hdim]
  refine ⟨h.pos,
    heq ▸ (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr
      h.integrable, ?_⟩
  rw [heq]
  change ∫ y : F, (fun x : E ↦ (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x) (e y) ≤ _
  rw [e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun x : E ↦ (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x), hdim]
  exact h.integral_le

/-- Linear isometry equivalences preserve `HasThinShellVariance`. -/
theorem hasThinShellVariance_comp_linearIsometryEquiv_iff {φ : E → ℝ} {γ : ℝ}
    (e : F ≃ₗᵢ[ℝ] E) : HasThinShellVariance (φ ∘ e) γ ↔ HasThinShellVariance φ γ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_linearIsometryEquiv e.symm,
    fun h ↦ h.comp_linearIsometryEquiv e⟩

end ThinShellAPI

section ThinShellBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Chebyshev radial tail inequality**: if `φ : E → ℝ` has radial fourth-moment variance
`∫ x, (‖x‖² - m)² φ(x) ≤ γ * m * (log m)^8`, then for every `τ > 0`,
`∫ x in {x | √m + τ ≤ ‖x‖}, φ x ≤ γ * m * (log m)^8 / (2 * τ * √m + τ^2)^2`. -/
theorem thinShell_tail_le {φ : E → ℝ} (hprob : InformationTheory.IsProbabilityDensity φ)
    {γ : ℝ} (hint : Integrable (fun x : E ↦ (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x) volume)
    (hvar : ∫ x : E, (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x ≤
      γ * (Module.finrank ℝ E : ℝ) * (Real.log (Module.finrank ℝ E : ℝ)) ^ 8)
    {τ : ℝ} (hτ : 0 < τ) :
    ∫ x in {x : E | Real.sqrt (Module.finrank ℝ E) + τ ≤ ‖x‖}, φ x ≤
      γ * (Module.finrank ℝ E : ℝ) * (Real.log (Module.finrank ℝ E : ℝ)) ^ 8 /
        (2 * τ * Real.sqrt (Module.finrank ℝ E) + τ ^ 2) ^ 2 := by
  set m : ℕ := Module.finrank ℝ E; set S : Set E := {x : E | Real.sqrt m + τ ≤ ‖x‖}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  set δ : ℝ := 2 * τ * Real.sqrt m + τ ^ 2; have hδ_pos : 0 < δ := by positivity
  have hpt : ∀ x ∈ S, δ ^ 2 * φ x ≤ (‖x‖ ^ 2 - (m : ℝ)) ^ 2 * φ x := fun x hx ↦ by
    have hsq : (Real.sqrt m + τ) ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mem_ofPred_eq.mp hx) 2
    have hdiff : δ ≤ ‖x‖ ^ 2 - (m : ℝ) := by
      have h1 : (Real.sqrt m + τ) ^ 2 = (m : ℝ) + δ := by
        dsimp only [δ]; rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
      linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ_pos.le hdiff 2) (hprob.nonneg x)
  have h1 : δ ^ 2 * ∫ x in S, φ x ≤ ∫ x in S, (‖x‖ ^ 2 - (m : ℝ)) ^ 2 * φ x := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hprob.integrable.const_mul (δ ^ 2)).integrableOn
      hint.integrableOn hS_meas hpt
  have h2 := setIntegral_le_integral (s := S) hint
    (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hprob.nonneg x))
  exact (le_div_iff₀' (sq_pos_of_pos hδ_pos)).mpr ((h1.trans h2).trans hvar)

/-- Measure-theoretic formulation of `thinShell_tail_le` via `(volume.withDensity ...).real`. -/
theorem withDensity_real_tail_le {φ : E → ℝ} (hprob : InformationTheory.IsProbabilityDensity φ)
    {γ : ℝ} (hint : Integrable (fun x : E ↦ (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x) volume)
    (hvar : ∫ x : E, (‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 * φ x ≤
      γ * (Module.finrank ℝ E : ℝ) * (Real.log (Module.finrank ℝ E : ℝ)) ^ 8)
    {τ : ℝ} (hτ : 0 < τ) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (φ x))).real
        {x : E | Real.sqrt (Module.finrank ℝ E) + τ ≤ ‖x‖} ≤
      γ * (Module.finrank ℝ E : ℝ) * (Real.log (Module.finrank ℝ E : ℝ)) ^ 8 /
        (2 * τ * Real.sqrt (Module.finrank ℝ E) + τ ^ 2) ^ 2 := by
  have hS_meas : MeasurableSet {x : E | Real.sqrt (Module.finrank ℝ E) + τ ≤ ‖x‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  rw [measureReal_def, withDensity_apply _ hS_meas,
    ← ofReal_integral_eq_lintegral_ofReal hprob.integrable.integrableOn (ae_of_all _ hprob.nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS_meas fun x _ ↦ hprob.nonneg x)]
  exact thinShell_tail_le hprob hint hvar hτ

/-- Chebyshev radial tail bound in terms of `HasThinShellVariance`. -/
theorem HasThinShellVariance.tail_le {φ : E → ℝ} {γ : ℝ} (hTS : HasThinShellVariance φ γ)
    (hprob : InformationTheory.IsProbabilityDensity φ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x in {x : E | Real.sqrt (Module.finrank ℝ E) + τ ≤ ‖x‖}, φ x ≤
      γ * (Module.finrank ℝ E : ℝ) * (Real.log (Module.finrank ℝ E : ℝ)) ^ 8 /
        (2 * τ * Real.sqrt (Module.finrank ℝ E) + τ ^ 2) ^ 2 :=
  thinShell_tail_le hprob hTS.integrable hTS.integral_le hτ

/-- Measure-theoretic Chebyshev radial tail bound in terms of `HasThinShellVariance`. -/
theorem HasThinShellVariance.withDensity_real_tail_le {φ : E → ℝ} {γ : ℝ}
    (hTS : HasThinShellVariance φ γ) (hprob : InformationTheory.IsProbabilityDensity φ)
    {τ : ℝ} (hτ : 0 < τ) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (φ x))).real
        {x : E | Real.sqrt (Module.finrank ℝ E) + τ ≤ ‖x‖} ≤
      γ * (Module.finrank ℝ E : ℝ) * (Real.log (Module.finrank ℝ E : ℝ)) ^ 8 /
        (2 * τ * Real.sqrt (Module.finrank ℝ E) + τ ^ 2) ^ 2 :=
  MeasureTheory.withDensity_real_tail_le hprob hTS.integrable hTS.integral_le hτ

/-- **Radial ball-truncation origin lower bound** under a thin-shell variance estimate:
for `1 < Module.finrank ℝ E` and any isotropic log-concave density `φ` satisfying
`HasThinShellVariance φ γ`,
`Γ((m + 2) / 2) / (e * π ^ (m / 2) * (√m + √(2 * γ) * (log m) ^ 4) ^ m) ≤ φ 0`. -/
theorem isIsotropicDensity_origin_ge_of_hasThinShellVariance {φ : E → ℝ}
    (hiso : IsIsotropicDensity φ) (hlc : IsLogConcaveDensity φ)
    (hm : 1 < Module.finrank ℝ E) {γ : ℝ} (hTS : HasThinShellVariance φ γ) :
    Real.Gamma (((Module.finrank ℝ E : ℝ) + 2) / 2) /
        (Real.exp 1 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (Real.sqrt (Module.finrank ℝ E) +
            Real.sqrt (2 * γ) * (Real.log (Module.finrank ℝ E : ℝ)) ^ 4) ^
              Module.finrank ℝ E) ≤ φ 0 := by
  set m : ℕ := Module.finrank ℝ E
  have hm_pos : 0 < m := lt_trans zero_lt_one hm
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hm_pos
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hγ_pos : 0 < γ := hTS.pos
  set τ : ℝ := Real.sqrt (2 * γ) * (Real.log (m : ℝ)) ^ 4
  have hτ_pos : 0 < τ := mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos hlog_pos 4)
  set R : ℝ := Real.sqrt m + τ
  have hR_pos : 0 < R := by positivity
  have htail := hTS.tail_le hiso.isProbabilityDensity hτ_pos
  have hden_ge : 8 * γ * (m : ℝ) * (Real.log (m : ℝ)) ^ 8 ≤
      (2 * τ * Real.sqrt m + τ ^ 2) ^ 2 := by
    have h1 : 2 * τ * Real.sqrt m ≤ 2 * τ * Real.sqrt m + τ ^ 2 := by linarith [sq_nonneg τ]
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    have h2 : (2 * τ * Real.sqrt m) ^ 2 = 8 * γ * (m : ℝ) * (Real.log (m : ℝ)) ^ 8 := by
      dsimp only [τ]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (Nat.cast_nonneg m), show ((Real.log (m : ℝ)) ^ 4) ^ 2 =
          (Real.log (m : ℝ)) ^ 8 by ring]
      ring
    linarith
  have htail_eighth : ∫ x in {x : E | R ≤ ‖x‖}, φ x ≤ (1 / 8 : ℝ) := by
    refine htail.trans ?_
    rw [div_le_iff₀ (by positivity : 0 < (2 * τ * Real.sqrt m + τ ^ 2) ^ 2)]
    have hnum_nn : 0 ≤ γ * (m : ℝ) * (Real.log (m : ℝ)) ^ 8 := by positivity
    nlinarith
  obtain ⟨v, hv, hle_H⟩ := hiso.exists_halfspace_le_origin hlc hm_pos
  let H : Set E := {x : E | 0 ≤ ⟪v, x⟫}; let B : Set E := Metric.ball (0 : E) R
  have hH_meas : MeasurableSet H :=
    (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
  have hgrun : Real.exp (-1) ≤ ∫ x in H, φ x :=
    grunbaum_centered_logConcave_zero hiso.isCenteredDensity hlc v
  have hsplit : ∫ x in H, φ x = (∫ x in H ∩ B, φ x) + ∫ x in H \ B, φ x := by
    have hsdiff := setIntegral_sdiff (s := H) (t := H ∩ B)
      (hH_meas.inter Metric.isOpen_ball.measurableSet)
      hiso.isProbabilityDensity.integrable.integrableOn inter_subset_left
    rw [show H \ (H ∩ B) = H \ B by ext x; simp] at hsdiff
    linarith
  have hout_le : ∫ x in H \ B, φ x ≤ (1 / 8 : ℝ) := by
    have hmono : ∫ x in H \ B, φ x ≤ ∫ x in {x : E | R ≤ ‖x‖}, φ x :=
      setIntegral_mono_set hiso.isProbabilityDensity.integrable.integrableOn
        (ae_of_all _ hiso.isProbabilityDensity.nonneg)
        (ae_of_all _ fun x hx ↦ by
          simpa [B, Metric.mem_ball, dist_zero_right] using hx.2)
    exact hmono.trans htail_eighth
  have hexp_eighth : (1 / (2 * Real.exp 1) : ℝ) ≤ Real.exp (-1) - 1 / 8 := by
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [Real.exp_neg, one_div]
    have hexp_pos := Real.exp_pos (1 : ℝ)
    have hpos_diff : 0 < (4 - Real.exp 1) / (8 * Real.exp 1) :=
      div_pos (by linarith) (by positivity)
    have hid : (Real.exp 1)⁻¹ - ((2 * Real.exp 1)⁻¹ + 1 / 8) =
        (4 - Real.exp 1) / (8 * Real.exp 1) := by
      field_simp [hexp_pos.ne']; ring
    linarith
  have hball_mass : (1 / (2 * Real.exp 1) : ℝ) ≤ ∫ x in H ∩ B, φ x := by linarith
  have hball_upper : ∫ x in H ∩ B, φ x ≤ φ 0 * volume.real (H ∩ B) := by
    have hmono : ∫ x in H ∩ B, φ x ≤ ∫ _ in H ∩ B, φ 0 :=
      setIntegral_mono_on hiso.isProbabilityDensity.integrable.integrableOn
        (integrableOn_const (ne_top_of_le_ne_top Metric.isBounded_ball.measure_lt_top.ne
          (measure_mono inter_subset_right)))
        (hH_meas.inter Metric.isOpen_ball.measurableSet) fun x hx ↦ hle_H x hx.1
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
  set κ : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hκ_eq : κ = Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) :=
    TauCeti.volume_real_unitBall
  have hκ_pos : 0 < κ := hκ_eq ▸
    div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
  have hvol_eq : volume.real (H ∩ B) = (1 / 2 : ℝ) * (κ * R ^ m) := by
    rw [volume_real_halfspace_inter_ball hv]
    congr 1
    rw [measureReal_def, Measure.addHaar_ball volume 0 hR_pos.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR_pos.le _), mul_comm]; rfl
  rw [hvol_eq] at hball_upper
  have hlower_comb : (1 / (2 * Real.exp 1) : ℝ) ≤ φ 0 * ((1 / 2 : ℝ) * (κ * R ^ m)) :=
    hball_mass.trans hball_upper
  have hfinal_div : 1 / (Real.exp 1 * κ * R ^ m) ≤ φ 0 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlower_comb (by positivity : 0 ≤ 2 * Real.exp 1)
    have hlhs : 2 * Real.exp 1 * (1 / (2 * Real.exp 1)) = 1 := by
      field_simp [(Real.exp_pos 1).ne']
    have hrhs : 2 * Real.exp 1 * (φ 0 * ((1 / 2 : ℝ) * (κ * R ^ m))) =
        φ 0 * (Real.exp 1 * κ * R ^ m) := by ring
    linarith
  refine le_trans ?_ hfinal_div
  rw [hκ_eq, show (m : ℝ) / 2 + 1 = ((m : ℝ) + 2) / 2 by ring]
  field_simp [(Real.Gamma_pos_of_pos (by positivity)).ne', (Real.exp_pos 1).ne',
    (Real.rpow_pos_of_pos Real.pi_pos _).ne', (pow_pos hR_pos m).ne']
  exact le_rfl

end ThinShellBounds

end ThinShell

section Witnesses

private noncomputable def uniformSymm (a x : ℝ) : ℝ :=
  if x ∈ Icc (-a) a then (2 * a)⁻¹ else 0

private lemma uniformSymm_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ uniformSymm a x := by
  dsimp only [uniformSymm]; split_ifs <;> positivity

private lemma isCenteredDensity_uniformSymm {a : ℝ} (ha : 0 < a) :
    IsCenteredDensity (uniformSymm a) := by
  have hφ_ind : uniformSymm a = (Icc (-a) a).indicator (fun _ ↦ (2 * a)⁻¹) :=
    funext fun x ↦ by simp only [uniformSymm, Set.indicator_apply]
  refine isCenteredDensity_iff.mpr ⟨⟨uniformSymm_nonneg ha,
    hφ_ind ▸ (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)), ?_⟩, ?_, ?_⟩
  · rw [hφ_ind, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
      show a - -a = 2 * a by ring, mul_inv_cancel₀ (by positivity)]
  · rw [show (fun x : ℝ ↦ uniformSymm a x • x) =
          (Icc (-a) a).indicator (fun x ↦ (2 * a)⁻¹ * x) by
        ext x; simp only [uniformSymm, Set.indicator_apply, smul_eq_mul]; split_ifs <;> ring,
      integrable_indicator_iff measurableSet_Icc]
    exact (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc
  · rw [InformationTheory.densityFirstMoment_def]
    have hneg : (∫ x : ℝ, uniformSymm a x • x) = -(∫ x : ℝ, uniformSymm a x • x) := by
      conv_lhs => rw [← integral_neg_eq_self (fun x : ℝ ↦ uniformSymm a x • x)]
      rw [← integral_neg]; congr 1; ext x
      have hsym : uniformSymm a (-x) = uniformSymm a x := by
        dsimp only [uniformSymm]
        have hmem : -x ∈ Icc (-a) a ↔ x ∈ Icc (-a) a := by
          simp only [mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        split_ifs with h1 h2 <;> simp_all
      simp [hsym]
    linarith

private lemma isLogConcaveDensity_uniformSymm {a : ℝ} (ha : 0 < a) :
    IsLogConcaveDensity (uniformSymm a) := by
  refine isLogConcaveDensity_iff.mpr ⟨(isCenteredDensity_uniformSymm ha).isProbabilityDensity, ?_⟩
  rw [show (fun x : ℝ ↦ ENNReal.ofReal (uniformSymm a x)) =
      (Icc (-a) a).indicator (fun _ ↦ ENNReal.ofReal ((2 * a)⁻¹)) by
    ext x; simp only [uniformSymm, Set.indicator_apply]; split_ifs <;> simp]
  exact (convex_Icc (-a) a).logConcave_indicator _

private lemma integral_even_pow_uniformSymm {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2 * k) * uniformSymm a x) volume ∧
      ∫ x : ℝ, x ^ (2 * k) * uniformSymm a x = a ^ (2 * k) / (2 * k + 1) := by
  have hind : (fun x : ℝ ↦ x ^ (2 * k) * uniformSymm a x) =
      (Icc (-a) a).indicator (fun x ↦ (2 * a)⁻¹ * x ^ (2 * k)) :=
    funext fun x ↦ by simp only [uniformSymm, Set.indicator_apply]; split_ifs <;> ring
  refine ⟨hind ▸ (integrable_indicator_iff measurableSet_Icc).mpr
    ((continuous_const.mul (continuous_id.pow (2 * k))).continuousOn.integrableOn_Icc), ?_⟩
  rw [hind, integral_indicator measurableSet_Icc, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_pow]
  have hneg : (-a) ^ (2 * k + 1) = -(a ^ (2 * k + 1)) := Odd.neg_pow ⟨k, rfl⟩ a
  rw [hneg]; push_cast
  have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [ha.ne', hden]; ring

private lemma prodUniformSqrtThree_isIsotropic_isLogConcave :
    let u : ℝ → ℝ := uniformSymm (Real.sqrt 3)
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u (x 0) * u (x 1)
    IsIsotropicDensity φ ∧ IsLogConcaveDensity φ := by
  intro u φ
  have ha : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu_cent := isCenteredDensity_uniformSymm ha
  have hu_lc := isLogConcaveDensity_uniformSymm ha
  have hu_prob := hu_cent.isProbabilityDensity
  obtain ⟨hu_sq_int, hu_sq_val⟩ := integral_even_pow_uniformSymm ha 1
  have hu_sq_one : ∫ t : ℝ, t ^ 2 * u t = 1 := by
    rw [pow_mul, Real.sq_sqrt (by norm_num)] at hu_sq_val
    norm_num at hu_sq_val; simpa using hu_sq_val
  have hu_id_int : Integrable (fun t : ℝ ↦ t * u t) volume := by
    simpa [smul_eq_mul, mul_comm] using hu_cent.integrable_smul
  have hu_id_zero : ∫ t : ℝ, t * u t = 0 := by
    have h := hu_cent.integral_inner_mul_eq_zero (1 : ℝ)
    simpa using h
  have hu_tot : ∫ x : ℝ, u x = 1 := hu_prob.integral_eq_one
  let mp := PiLp.volume_preserving_toLp (Fin 2)
  let emb := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
  have hcomp : φ ∘ WithLp.toLp 2 = fun y : Fin 2 → ℝ ↦ ∏ j : Fin 2, u (y j) :=
    funext fun y ↦ by simp only [Function.comp_apply, Fin.prod_univ_two, φ]
  have hprob : InformationTheory.IsProbabilityDensity φ := by
    refine ⟨fun x ↦ mul_nonneg (uniformSymm_nonneg ha _) (uniformSymm_nonneg ha _),
      (mp.integrable_comp_emb emb).mp (hcomp ▸ Integrable.fintype_prod fun _ ↦ hu_prob.integrable),
      ?_⟩
    rw [← mp.integral_comp emb]
    change ∫ y : Fin 2 → ℝ, (φ ∘ WithLp.toLp 2) y = 1
    rw [hcomp, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_two, hu_tot, one_mul]
  have hcoord_int (i : Fin 2) : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * φ x) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), x i * φ x = 0 := by
    let g : Fin 2 → ℝ → ℝ := fun k t ↦ (if k = i then t else 1) * u t
    have hcomp_i : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * φ x) ∘ WithLp.toLp 2 =
        fun y : Fin 2 → ℝ ↦ ∏ k : Fin 2, g k (y k) := funext fun y ↦ by
      fin_cases i <;> simp [g, φ, Fin.prod_univ_two] <;> ring
    have hg_int (k : Fin 2) : Integrable (g k) volume := by
      dsimp only [g]; split_ifs
      · exact hu_id_int
      · simpa using hu_prob.integrable
    refine ⟨(mp.integrable_comp_emb emb).mp (hcomp_i ▸ Integrable.fintype_prod hg_int), ?_⟩
    rw [← mp.integral_comp emb]
    change ∫ y : Fin 2 → ℝ, ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * φ x) ∘ WithLp.toLp 2) y = 0
    rw [hcomp_i, integral_fintype_prod_volume_eq_prod]
    fin_cases i <;> simp [g, Fin.prod_univ_two, hu_id_zero]
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  have hsmul_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ x • x) = fun x ↦
      ∑ i : Fin 2, (x i * φ x) • e i := by
    ext x j
    fin_cases j <;> simp [e, Fin.sum_univ_two] <;> ring
  have hcent : IsCenteredDensity φ := by
    refine isCenteredDensity_iff.mpr ⟨hprob, hsmul_eq ▸ integrable_finsetSum Finset.univ fun i _ ↦
      (hcoord_int i).1.smul_const _, ?_⟩
    rw [InformationTheory.densityFirstMoment_def, hsmul_eq,
      integral_finsetSum Finset.univ fun i _ ↦ (hcoord_int i).1.smul_const _]
    simp_rw [integral_smul_const, (hcoord_int _).2, zero_smul, Finset.sum_const_zero]
  have hiso : IsIsotropicDensity φ := by
    rw [isIsotropicDensity_iff_euclidean]
    refine ⟨hcent, fun i j ↦ ?_⟩
    let g : Fin 2 → ℝ → ℝ := fun k t ↦ (if k = i then t else 1) * (if k = j then t else 1) * u t
    have hcomp_ij : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j * φ x) ∘ WithLp.toLp 2 =
        fun y : Fin 2 → ℝ ↦ ∏ k : Fin 2, g k (y k) := funext fun y ↦ by
      fin_cases i <;> fin_cases j <;> simp [g, φ, Fin.prod_univ_two] <;> ring
    have hg_int (k : Fin 2) : Integrable (g k) volume := by
      dsimp only [g]; split_ifs
      · simpa only [← sq] using hu_sq_int
      · simpa only [mul_one] using hu_id_int
      · simpa only [one_mul] using hu_id_int
      · simpa only [one_mul] using hu_prob.integrable
    refine ⟨(mp.integrable_comp_emb emb).mp (hcomp_ij ▸ Integrable.fintype_prod hg_int), ?_⟩
    rw [← mp.integral_comp emb]
    change ∫ y : Fin 2 → ℝ,
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j * φ x) ∘ WithLp.toLp 2) y = _
    rw [hcomp_ij, integral_fintype_prod_volume_eq_prod]
    fin_cases i <;> fin_cases j <;>
      simp [g, Fin.prod_univ_two, ← sq, hu_sq_one, hu_id_zero, hu_tot]
  have hlc : IsLogConcaveDensity φ := by
    refine isLogConcaveDensity_iff.mpr ⟨hprob, ?_⟩
    have h0 : TauCeti.LogConcave (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (u (x 0))) :=
      hu_lc.logConcave.comp_linearMap (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
    have h1 : TauCeti.LogConcave (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (u (x 1))) :=
      hu_lc.logConcave.comp_linearMap (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (φ x)) =
        (fun x ↦ ENNReal.ofReal (u (x 0))) * (fun x ↦ ENNReal.ofReal (u (x 1))) by
      ext x; dsimp only [Pi.mul_apply, φ]
      rw [ENNReal.ofReal_mul (uniformSymm_nonneg ha _)]]
    exact h0.mul h1
  exact ⟨hiso, hlc⟩

private lemma prodUniformSqrtThree_radial_variance :
    let u : ℝ → ℝ := uniformSymm (Real.sqrt 3)
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u (x 0) * u (x 1)
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (‖x‖ ^ 2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) ^ 2 * φ x) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin 2),
        (‖x‖ ^ 2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) ^ 2 * φ x = 8 / 5 := by
  intro u φ
  have ha : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu0_prob := (isCenteredDensity_uniformSymm ha).isProbabilityDensity
  have hu0_int := hu0_prob.integrable
  have hu0_val : ∫ t : ℝ, u t = 1 := hu0_prob.integral_eq_one
  obtain ⟨hu2_int, hu2_val⟩ := integral_even_pow_uniformSymm ha 1
  obtain ⟨hu4_int, hu4_val⟩ := integral_even_pow_uniformSymm ha 2
  have hu2_eq : ∫ t : ℝ, t ^ 2 * u t = 1 := by
    rw [pow_mul, Real.sq_sqrt (by norm_num)] at hu2_val
    norm_num at hu2_val; simpa using hu2_val
  have hu4_eq : ∫ t : ℝ, t ^ 4 * u t = 9 / 5 := by
    rw [show (Real.sqrt 3) ^ (2 * 2) = ((Real.sqrt 3) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)] at hu4_val
    norm_num at hu4_val; exact hu4_val
  let p₁ : ℝ → ℝ := fun t ↦ (t ^ 2 - 1) * u t
  let p₂ : ℝ → ℝ := fun t ↦ (t ^ 2 - 1) ^ 2 * u t
  have hp₁_rew : p₁ = fun t ↦ t ^ 2 * u t - u t := funext fun t ↦ by dsimp only [p₁]; ring
  have hp₁_int : Integrable p₁ volume := by
    rw [hp₁_rew]; exact hu2_int.sub hu0_int
  have hp₁_val : ∫ t : ℝ, p₁ t = 0 := by
    rw [hp₁_rew, integral_sub (f := fun t ↦ t ^ 2 * u t) (g := u) hu2_int hu0_int,
      hu2_eq, hu0_val, sub_self]
  have hp₂_rew : p₂ = fun t ↦ t ^ 4 * u t - 2 * (t ^ 2 * u t) + u t :=
    funext fun t ↦ by dsimp only [p₂]; ring
  have hp₂_int : Integrable p₂ volume := by
    rw [hp₂_rew]; exact (hu4_int.sub (hu2_int.const_mul 2)).add hu0_int
  have hp₂_val : ∫ t : ℝ, p₂ t = 4 / 5 := by
    rw [hp₂_rew,
      integral_add (f := fun t ↦ t ^ 4 * u t - 2 * (t ^ 2 * u t)) (g := u)
        (hu4_int.sub (hu2_int.const_mul 2)) hu0_int,
      integral_sub (f := fun t ↦ t ^ 4 * u t) (g := fun t ↦ 2 * (t ^ 2 * u t))
        hu4_int (hu2_int.const_mul 2),
      integral_const_mul, hu4_eq, hu2_eq, hu0_val]
    norm_num
  let mp := PiLp.volume_preserving_toLp (Fin 2)
  let emb := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
  let T₀ : (Fin 2 → ℝ) → ℝ := fun y ↦ p₂ (y 0) * u (y 1)
  let T₁ : (Fin 2 → ℝ) → ℝ := fun y ↦ (2 * p₁ (y 0)) * p₁ (y 1)
  let T₂ : (Fin 2 → ℝ) → ℝ := fun y ↦ u (y 0) * p₂ (y 1)
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (‖x‖ ^ 2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) ^ 2 * φ x) ∘
        WithLp.toLp 2 = fun y ↦ T₀ y + T₁ y + T₂ y := funext fun y ↦ by
    simp only [Function.comp_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat,
      PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, T₀, T₁, T₂, p₁, p₂, φ]
    change ((y 0 ^ 2 + y 1 ^ 2 - 2) ^ 2) * (u (y 0) * u (y 1)) = _
    ring
  have hT₀_int : Integrable T₀ volume := by
    let g : Fin 2 → ℝ → ℝ := ![p₂, u]
    have hg : T₀ = fun y ↦ ∏ k : Fin 2, g k (y k) := funext fun y ↦ by
      simp [T₀, g, Fin.prod_univ_two]
    exact hg ▸ Integrable.fintype_prod fun k ↦ by fin_cases k <;> [exact hp₂_int; exact hu0_int]
  have hT₁_int : Integrable T₁ volume := by
    let g : Fin 2 → ℝ → ℝ := ![fun t ↦ 2 * p₁ t, p₁]
    have hg : T₁ = fun y ↦ ∏ k : Fin 2, g k (y k) := funext fun y ↦ by
      simp [T₁, g, Fin.prod_univ_two]
    exact hg ▸ Integrable.fintype_prod fun k ↦ by
      fin_cases k <;> [exact hp₁_int.const_mul 2; exact hp₁_int]
  have hT₂_int : Integrable T₂ volume := by
    let g : Fin 2 → ℝ → ℝ := ![u, p₂]
    have hg : T₂ = fun y ↦ ∏ k : Fin 2, g k (y k) := funext fun y ↦ by
      simp [T₂, g, Fin.prod_univ_two]
    exact hg ▸ Integrable.fintype_prod fun k ↦ by fin_cases k <;> [exact hu0_int; exact hp₂_int]
  refine ⟨(mp.integrable_comp_emb emb).mp (hcomp ▸ (hT₀_int.add hT₁_int).add hT₂_int), ?_⟩
  rw [← mp.integral_comp emb]
  change ∫ y : Fin 2 → ℝ, ((fun x : EuclideanSpace ℝ (Fin 2) ↦
    (‖x‖ ^ 2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) ^ 2 * φ x) ∘
      WithLp.toLp 2) y = 8 / 5
  rw [hcomp, integral_add (f := fun y ↦ T₀ y + T₁ y) (g := T₂) (hT₀_int.add hT₁_int) hT₂_int,
    integral_add (f := T₀) (g := T₁) hT₀_int hT₁_int]
  have hT₀_val : ∫ y : Fin 2 → ℝ, T₀ y = 4 / 5 := by
    let g : Fin 2 → ℝ → ℝ := ![p₂, u]
    have hg : T₀ = fun y ↦ ∏ k : Fin 2, g k (y k) := funext fun y ↦ by
      simp [T₀, g, Fin.prod_univ_two]
    rw [hg, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_two]
    simp [g, hp₂_val, hu0_val]
  have hT₁_val : ∫ y : Fin 2 → ℝ, T₁ y = 0 := by
    let g : Fin 2 → ℝ → ℝ := ![fun t ↦ 2 * p₁ t, p₁]
    have hg : T₁ = fun y ↦ ∏ k : Fin 2, g k (y k) := funext fun y ↦ by
      simp [T₁, g, Fin.prod_univ_two]
    rw [hg, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_two]
    simp [g, hp₁_val]
  have hT₂_val : ∫ y : Fin 2 → ℝ, T₂ y = 4 / 5 := by
    let g : Fin 2 → ℝ → ℝ := ![u, p₂]
    have hg : T₂ = fun y ↦ ∏ k : Fin 2, g k (y k) := funext fun y ↦ by
      simp [T₂, g, Fin.prod_univ_two]
    rw [hg, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_two]
    simp [g, hp₂_val, hu0_val]
  rw [hT₀_val, hT₁_val, hT₂_val]; norm_num

/-- **Positive `[Nontrivial]` witness** (`EuclideanSpace ℝ (Fin 2)`, `m = 2 > 1`):
the product uniform density on `[-√3, √3]²` is isotropic, log-concave, and satisfies
`HasThinShellVariance` with `γ = 1000`. -/
theorem hasThinShellVariance_prod_uniform_sqrt_three :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsIsotropicDensity φ ∧ IsLogConcaveDensity φ ∧ HasThinShellVariance φ 1000 := by
  let u : ℝ → ℝ := uniformSymm (Real.sqrt 3)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u (x 0) * u (x 1)
  obtain ⟨hiso, hlc⟩ := prodUniformSqrtThree_isIsotropic_isLogConcave
  obtain ⟨hint, hval⟩ := prodUniformSqrtThree_radial_variance
  refine ⟨φ, hiso, hlc, by norm_num, hint, ?_⟩
  rw [hval, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  have hlog : (0.69 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
  have hpow : (0.69 : ℝ) ^ 8 ≤ (Real.log 2) ^ 8 := pow_le_pow_left₀ (by norm_num) hlog 8
  nlinarith

/-- **Negative sharpness witness** on `EuclideanSpace ℝ (Fin 2)`:
for the product uniform density on `[-√3, √3]²`, `HasThinShellVariance φ (1 / 2)` fails even though
`0 < 1 / 2` and the fourth-moment integrand is integrable (exact variance `8 / 5 > (log 2)^8`). -/
theorem not_hasThinShellVariance_prod_uniform_sqrt_three_half :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsIsotropicDensity φ ∧ IsLogConcaveDensity φ ∧ ¬ HasThinShellVariance φ (1 / 2) := by
  let u : ℝ → ℝ := uniformSymm (Real.sqrt 3)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u (x 0) * u (x 1)
  obtain ⟨hiso, hlc⟩ := prodUniformSqrtThree_isIsotropic_isLogConcave
  obtain ⟨_, hval⟩ := prodUniformSqrtThree_radial_variance
  refine ⟨φ, hiso, hlc, fun hTS ↦ ?_⟩
  have hle := hTS.integral_le
  rw [hval, finrank_euclideanSpace_fin, Nat.cast_ofNat] at hle
  have hlog : Real.log 2 ≤ 0.7 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hpow : (Real.log 2) ^ 8 ≤ (0.7 : ℝ) ^ 8 :=
    pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlog 8
  norm_num at hpow; linarith

/-- **Negative witness** for `HasThinShellVariance`: any nonpositive constant `γ ≤ 0` fails
`HasThinShellVariance φ γ` for every density `φ` on `E`. -/
theorem not_hasThinShellVariance_of_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ : E → ℝ) {γ : ℝ} (hγ : γ ≤ 0) : ¬ HasThinShellVariance φ γ := fun h ↦
  not_lt_of_ge hγ h.pos

/-- **Sharpness witness for `IsIsotropicDensity`** on `ℝ`: the uniform density on `[-10, 10]` is
centered and log-concave, yet not isotropic, and its origin value `1 / 20` is strictly below
`(0.24 : ℝ) ^ Module.finrank ℝ ℝ`. -/
theorem not_isIsotropicDensity_uniform_ten_origin_lt :
    let φ : ℝ → ℝ := fun x ↦ if x ∈ Icc (-10 : ℝ) 10 then (20 : ℝ)⁻¹ else 0
    IsCenteredDensity φ ∧ IsLogConcaveDensity φ ∧ ¬ IsIsotropicDensity φ ∧
      φ 0 < (0.24 : ℝ) ^ Module.finrank ℝ ℝ := by
  have ha : (0 : ℝ) < 10 := by norm_num
  have heq : (fun x : ℝ ↦ if x ∈ Icc (-10 : ℝ) 10 then (20 : ℝ)⁻¹ else 0) = uniformSymm 10 := by
    ext x; simp [uniformSymm]; norm_num
  refine ⟨heq ▸ isCenteredDensity_uniformSymm ha, heq ▸ isLogConcaveDensity_uniformSymm ha,
    fun hiso ↦ ?_, ?_⟩
  · have h2 := ((isIsotropicDensity_iff.mp hiso).2 (1 : ℝ) 1).2
    have hval := (integral_even_pow_uniformSymm ha 1).2
    have heq' : ∫ x : ℝ, ⟪x, (1 : ℝ)⟫ * ⟪x, (1 : ℝ)⟫ *
        (if x ∈ Icc (-10 : ℝ) 10 then (20 : ℝ)⁻¹ else 0) =
        ∫ x : ℝ, x ^ (2 * 1) * uniformSymm 10 x := by
      congr 1; ext x
      simp only [RCLike.inner_apply, conj_trivial, uniformSymm]
      split_ifs
      · norm_num; ring
      · norm_num
    rw [heq', hval] at h2; norm_num at h2
  · simp only [Module.finrank_self, pow_one, mem_Icc]
    split_ifs <;> norm_num

/-- **Sharpness witness for `0 ≤ γ`** in `isIsotropicDensity_origin_ge_exp_sqrt_log` on `ℝ`:
the uniform density on `[-√3, √3]` is isotropic and log-concave, yet for `γ = -10` the bound
fails. -/
theorem not_origin_ge_exp_sqrt_log_neg_gamma :
    let φ : ℝ → ℝ := fun x ↦
      if x ∈ Icc (-(Real.sqrt 3)) (Real.sqrt 3) then (2 * Real.sqrt 3)⁻¹ else 0
    IsIsotropicDensity φ ∧ IsLogConcaveDensity φ ∧
      φ 0 < Real.exp (-(-10 : ℝ) * Real.sqrt (Module.finrank ℝ ℝ) *
          (Real.log ((Module.finrank ℝ ℝ : ℝ) + 1)) ^ 4) *
        (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) ^ Module.finrank ℝ ℝ := by
  have ha : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have heq : (fun x : ℝ ↦
      if x ∈ Icc (-(Real.sqrt 3)) (Real.sqrt 3) then (2 * Real.sqrt 3)⁻¹ else 0) =
      uniformSymm (Real.sqrt 3) := rfl
  have hcent := heq ▸ isCenteredDensity_uniformSymm ha
  have hlc := heq ▸ isLogConcaveDensity_uniformSymm ha
  have hiso : IsIsotropicDensity (uniformSymm (Real.sqrt 3)) := by
    obtain ⟨hint, hval⟩ := integral_even_pow_uniformSymm ha 1
    refine isIsotropicDensity_iff.mpr ⟨hcent, fun u v ↦ ?_⟩
    rw [show (fun x : ℝ ↦ ⟪x, u⟫ * ⟪x, v⟫ * uniformSymm (Real.sqrt 3) x) =
        fun x ↦ (u * v) * (x ^ (2 * 1) * uniformSymm (Real.sqrt 3) x) by
      ext x; simp only [RCLike.inner_apply, conj_trivial]; ring]
    refine ⟨hint.const_mul _, ?_⟩
    rw [integral_const_mul, hval, pow_mul, Real.sq_sqrt (by norm_num)]
    simp only [RCLike.inner_apply, conj_trivial]; ring_nf
  refine ⟨hiso, hlc, ?_⟩
  have hsqrt3_gt : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hphi0_lt : (if (0 : ℝ) ∈ Icc (-(Real.sqrt 3)) (Real.sqrt 3)
      then (2 * Real.sqrt 3)⁻¹ else 0) < 1 / 2 := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, ha.le⟩ h, one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
  have hexp_gt : (7 : ℝ) < Real.exp (10 * (Real.log 2) ^ 4) := by
    have harg : (2 : ℝ) ≤ 10 * (Real.log 2) ^ 4 := by
      have hpow := pow_le_pow_left₀ (by norm_num) hlog2 4
      norm_num at hpow; linarith
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (7 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    exact he2.trans_le (Real.exp_le_exp.mpr harg)
  have hden_lt : Real.sqrt (2 * Real.pi * Real.exp 1) < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d4.trans (by norm_num)
    have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.pi_pos]
  have hrhs_gt : (1 : ℝ) < Real.exp (10 * (Real.log 2) ^ 4) *
      (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) := by
    rw [mul_one_div, one_lt_div (Real.sqrt_pos.mpr (by positivity))]
    linarith
  simp only [Module.finrank_self, Nat.cast_one, Real.sqrt_one, mul_one, pow_one,
    show -(-10 : ℝ) = 10 by ring, show (1 : ℝ) + 1 = 2 by norm_num]
  linarith

end Witnesses

end MeasureTheory
