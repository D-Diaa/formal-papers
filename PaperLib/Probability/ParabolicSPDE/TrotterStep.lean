module

public import PaperLib.Probability.ParabolicSPDE.TrotterBounds
public import PaperLib.Probability.ParabolicSPDE.TrotterExpansion
public import PaperLib.Probability.ParabolicSPDE.HeatFlowIto
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Single-Step Time-Freezing and Averaged `L²` Increment Bounds

This module proves the family-averaged `L²` increment inequalities and single-step time-freezing
estimates needed for the Trotter duality comparison:
* `modeQuadForm`: finite-mode quadratic form `⟨f², ν⟩ + ∑ i, ⟨h_i f, ν⟩²`;
* `finAvg_sq_heatSemigroupApply_sub_le`: averaged `L²` heat-flow increment bound via FTC;
* `IsSuperprocessMartingaleSolution.finAvg_integral_sq_measurePairing_sub_le`:
  averaged `L²` increment bound linear in `finAvg (f_a²)` and `finAvg ((Δ f_a)²)`;
* `IsSuperprocessMartingaleSolution.finAvg_integral_abs_measurePairing_sq_sub_le`:
  averaged `L¹` increment bound for `⟨v_a², X_t⟩ - ⟨v_a², X_s⟩`;
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian Gradient TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section ModeQuadAndHelpers

variable {d : ℕ}

/-- Finite-mode quadratic form `⟨f², ν⟩ + ∑ i, ⟨h_i f, ν⟩²`. -/
noncomputable def modeQuadForm {N : ℕ}
    (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  measurePairing (fun x ↦ (f x) ^ 2) ν +
    ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * f x) ν) ^ 2

/-- Definitional unfolding of `modeQuadForm`. -/
lemma modeQuadForm_def {N : ℕ}
    (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    modeQuadForm h f ν =
      measurePairing (fun x ↦ (f x) ^ 2) ν +
        ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * f x) ν) ^ 2 := rfl

/-- `modeQuadForm` vanishes on the zero function. -/
@[simp] lemma modeQuadForm_zero {N : ℕ}
    (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    modeQuadForm h (fun _ ↦ (0 : ℝ)) ν = 0 := by
  simp [modeQuadForm, measurePairing_apply]

/-- `modeQuadForm` is nonnegative. -/
lemma modeQuadForm_nonneg {N : ℕ}
    (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ modeQuadForm h f ν :=
  add_nonneg (measurePairing_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Upper bound `modeQuadForm h f ν ≤ (1 + C_g * ν(ℝ^d)) * ⟨f², ν⟩`. -/
lemma modeQuadForm_le {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ} {C_g : ℝ}
    (hh_cont : ∀ i, Continuous (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] :
    modeQuadForm h f ν ≤
      (1 + C_g * ν.real Set.univ) * measurePairing (fun x ↦ (f x) ^ 2) ν := by
  have hCg_nn : 0 ≤ C_g := (Finset.sum_nonneg fun i _ ↦ sq_nonneg (h i 0)).trans (hsum_sq 0)
  have hh_bdd : ∀ i x, |h i x| ≤ Real.sqrt C_g := fun i x ↦ by
    have hsq : |h i x| ^ 2 ≤ (Real.sqrt C_g) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hCg_nn]
      exact (Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ (h j x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hsum_sq x)
    nlinarith [abs_nonneg (h i x), Real.sqrt_nonneg C_g]
  have hsum_hi2 : ∑ i : Fin (N + 1), measurePairing (fun x ↦ (h i x) ^ 2) ν ≤
      C_g * ν.real Set.univ := by
    have hsum_int : ∑ i : Fin (N + 1), measurePairing (fun x ↦ (h i x) ^ 2) ν =
        measurePairing (fun x ↦ ∑ i : Fin (N + 1), (h i x) ^ 2) ν := by
      simp only [measurePairing_apply]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        (integrable_const ((Real.sqrt C_g) ^ 2)).mono'
          ((hh_cont i).measurable.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd i x) 2)]
    rw [hsum_int]
    exact (measurePairing_mono
      (Finset.measurable_sum _ fun i _ ↦ (hh_cont i).measurable.pow_const 2)
      ⟨C_g, fun x ↦ by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsum_sq x⟩
      measurable_const ⟨C_g, fun _ ↦ by rw [abs_of_nonneg hCg_nn]⟩ hsum_sq).trans_eq
      (by rw [measurePairing_apply, integral_const, smul_eq_mul, mul_comm])
  have hsum_le : ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * f x) ν) ^ 2 ≤
      C_g * ν.real Set.univ * measurePairing (fun x ↦ (f x) ^ 2) ν := by
    refine (Finset.sum_le_sum fun i _ ↦
      sq_measurePairing_mul_le (hh_cont i).measurable ⟨_, hh_bdd i⟩ hf_meas hf_bdd).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum_hi2 (measurePairing_nonneg fun _ ↦ sq_nonneg _)
  rw [modeQuadForm_def]; linarith

/-- Jensen's inequality for `Real.sqrt` under `finAvg`. -/
lemma finAvg_sqrt_le {α : Type*} [Fintype α] [Nonempty α]
    {c : α → ℝ} (hc : ∀ a, 0 ≤ c a) :
    finAvg (fun a ↦ Real.sqrt (c a)) ≤ Real.sqrt (finAvg c) := by
  have h := finAvg_mul_le_sqrt_mul_sqrt (fun a ↦ Real.sqrt (c a)) (fun _ ↦ (1 : ℝ))
  have hlhs : (fun a ↦ |Real.sqrt (c a)| * |(1 : ℝ)|) = fun a ↦ Real.sqrt (c a) := by
    ext a; rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_one, mul_one]
  have hrhs1 : (fun a ↦ (Real.sqrt (c a)) ^ 2) = c := by ext a; exact Real.sq_sqrt (hc a)
  rw [hlhs, hrhs1] at h
  simpa only [one_pow, finAvg_const, Real.sqrt_one, mul_one] using h

/-- Joint Cauchy–Schwarz inequality over a finite average and a restricted measure. -/
lemma finAvg_setIntegral_mul_le {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype α] {E : Set Ω} {F G : α → Ω → ℝ}
    (hF : ∀ a, MemLp (F a) 2 (P.restrict E)) (hG : ∀ a, MemLp (G a) 2 (P.restrict E)) :
    finAvg (fun a ↦ ∫ ω in E, |F a ω * G a ω| ∂P) ≤
      Real.sqrt (finAvg (fun a ↦ ∫ ω in E, (F a ω) ^ 2 ∂P)) *
        Real.sqrt (finAvg (fun a ↦ ∫ ω in E, (G a ω) ^ 2 ∂P)) := by
  have hpt : ∀ a : α, ∫ ω in E, |F a ω * G a ω| ∂P ≤
      Real.sqrt (∫ ω in E, (F a ω) ^ 2 ∂P) *
        Real.sqrt (∫ ω in E, (G a ω) ^ 2 ∂P) := fun a ↦ by
    have hcs := integral_mul_le_sqrt_mul_sqrt (P := P.restrict E)
      (u := fun ω ↦ |F a ω|) (v := fun ω ↦ |G a ω|) (hF a).abs (hG a).abs
    simpa only [abs_mul, sq_abs] using hcs
  refine (finAvg_mono hpt).trans ?_
  have h2 := finAvg_mul_le_sqrt_mul_sqrt
    (fun a ↦ Real.sqrt (∫ ω in E, (F a ω) ^ 2 ∂P))
    (fun a ↦ Real.sqrt (∫ ω in E, (G a ω) ^ 2 ∂P))
  have hl : (fun a ↦ |Real.sqrt (∫ ω in E, (F a ω) ^ 2 ∂P)| *
      |Real.sqrt (∫ ω in E, (G a ω) ^ 2 ∂P)|) =
      fun a ↦ Real.sqrt (∫ ω in E, (F a ω) ^ 2 ∂P) *
        Real.sqrt (∫ ω in E, (G a ω) ^ 2 ∂P) := by
    ext a; rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hf2 : (fun a ↦ (Real.sqrt (∫ ω in E, (F a ω) ^ 2 ∂P)) ^ 2) =
      fun a ↦ ∫ ω in E, (F a ω) ^ 2 ∂P := by
    ext a; exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hg2 : (fun a ↦ (Real.sqrt (∫ ω in E, (G a ω) ^ 2 ∂P)) ^ 2) =
      fun a ↦ ∫ ω in E, (G a ω) ^ 2 ∂P := by
    ext a; exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  rwa [hl, hf2, hg2] at h2

/-- Bilinear covariance bound `|∫∫ g(x,y) f(x) f(y) dν dν| ≤ C_g * ν(ℝ^d) * ⟨f², ν⟩`. -/
lemma abs_integral_integral_cov_le_sq
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) :
    |∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν| ≤
      C_g * ν.real Set.univ * measurePairing (fun x ↦ (f x) ^ 2) ν := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hf_abs_meas : Measurable (fun x ↦ |f x|) := continuous_abs.measurable.comp hf_meas
  have hf_abs_int : Integrable (fun x ↦ |f x|) ν :=
    (integrable_const M).mono' hf_abs_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hM x)
  have houter : ∀ x, |∫ y, g (x, y) * f x * f y ∂ν| ≤
      C_g * |f x| * measurePairing (fun y ↦ |f y|) ν := fun x ↦ by
    have hpt : ∀ y, ‖g (x, y) * f x * f y‖ ≤ (C_g * |f x|) * |f y| := fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hCg (x, y)) (abs_nonneg _)) (abs_nonneg _)
    have h := norm_integral_le_of_norm_le (hf_abs_int.const_mul (C_g * |f x|)) (ae_of_all _ hpt)
    rw [Real.norm_eq_abs, integral_const_mul] at h
    simpa only [measurePairing_apply] using h
  have h1 : |∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν| ≤
      C_g * (measurePairing (fun x ↦ |f x|) ν) ^ 2 := by
    have h := norm_integral_le_of_norm_le
      ((hf_abs_int.const_mul C_g).mul_const (measurePairing (fun y ↦ |f y|) ν))
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact houter x)
    rw [Real.norm_eq_abs, integral_mul_const, integral_const_mul] at h
    have hpair : ∫ x, |f x| ∂ν = measurePairing (fun x ↦ |f x|) ν :=
      (measurePairing_apply (fun x ↦ |f x|) ν).symm
    rw [hpair] at h
    exact h.trans_eq (by ring)
  have hsq : (measurePairing (fun x ↦ |f x|) ν) ^ 2 ≤
      ν.real Set.univ * measurePairing (fun x ↦ (f x) ^ 2) ν := by
    have h := sq_measurePairing_le (ν := ν) hf_abs_meas
      ⟨M, fun x ↦ by rw [abs_abs]; exact hM x⟩
    simpa only [sq_abs] using h
  exact h1.trans ((mul_le_mul_of_nonneg_left hsq hCg_nn).trans_eq (by ring))

end ModeQuadAndHelpers

section HeatFlowL2Increment

variable {d : ℕ}

/-- Fundamental theorem of calculus for the heat semigroup on `IsBoundedC2` functions. -/
lemma heatSemigroupApply_sub_eq_setIntegral {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsBoundedC2 w) {τ₁ τ₂ : ℝ≥0} (hτ : τ₁ ≤ τ₂) (x : EuclideanSpace ℝ (Fin d)) :
    heatSemigroupApply τ₂ w x - heatSemigroupApply τ₁ w x =
      ∫ t in Ioc (τ₁ : ℝ) (τ₂ : ℝ), TauCeti.heatCauchyPotential (Δ w) t x ∂volume := by
  obtain ⟨M₀, hM₀⟩ := hw.2.1
  obtain ⟨M₂, hM₂⟩ := hw.2.2.2
  let φ : ℝ → ℝ := fun t ↦ TauCeti.heatCauchyPotential w t x
  let φ' : ℝ → ℝ := fun t ↦ TauCeti.heatCauchyPotential (Δ w) t x
  have hφ_cont : Continuous φ :=
    (TauCeti.continuous_heatCauchyPotential (g := w) hw.continuous
      (fun y ↦ by simpa only [Real.norm_eq_abs] using hM₀ y)).comp
      (continuous_id.prodMk (continuous_const (y := x)))
  have hφ'_cont : Continuous φ' :=
    (TauCeti.continuous_heatCauchyPotential (g := Δ w) hw.1.continuous_laplacian
      (fun y ↦ by simpa only [Real.norm_eq_abs] using hM₂ y)).comp
      (continuous_id.prodMk (continuous_const (y := x)))
  have hderiv : ∀ t ∈ Ioo (τ₁ : ℝ) (τ₂ : ℝ), HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_le_of_lt τ₁.coe_nonneg ht.1
    have hd := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le (g := w)
      (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hM₀ y) ht_pos x
    let t_nn : ℝ≥0 := ⟨t, ht_pos.le⟩
    have hΔ : Δ (TauCeti.heatCauchyPotential w t) x = φ' t := by
      have heq : TauCeti.heatCauchyPotential w t = heatSemigroupApply t_nn w := by
        ext y; exact (heatSemigroupApply_eq_heatCauchyPotential t_nn w y).symm
      rw [heq, laplacian_heatSemigroupApply_of_isBoundedC2 hw t_nn,
        heatSemigroupApply_eq_heatCauchyPotential]
      rfl
    rwa [hΔ] at hd
  have hle : (τ₁ : ℝ) ≤ (τ₂ : ℝ) := hτ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hφ_cont.continuousOn
    hderiv (hφ'_cont.intervalIntegrable (τ₁ : ℝ) (τ₂ : ℝ))
  rw [intervalIntegral.integral_of_le hle] at hftc
  rw [heatSemigroupApply_eq_heatCauchyPotential, heatSemigroupApply_eq_heatCauchyPotential]
  exact hftc.symm

/-- Family-averaged `L²` heat-flow time-increment bound. -/
theorem finAvg_sq_heatSemigroupApply_sub_le {α : Type*} [Fintype α]
    {w : α → EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ a, IsBoundedC2 (w a))
    {L₂ : ℝ} (hL₂ : ∀ y, finAvg (fun a ↦ (Δ (w a) y) ^ 2) ≤ L₂)
    {τ₁ τ₂ : ℝ≥0} (hτ : τ₁ ≤ τ₂) (x : EuclideanSpace ℝ (Fin d)) :
    finAvg (fun a ↦ (heatSemigroupApply τ₂ (w a) x - heatSemigroupApply τ₁ (w a) x) ^ 2) ≤
      L₂ * ((τ₂ : ℝ) - (τ₁ : ℝ)) ^ 2 := by
  have hle : (τ₁ : ℝ) ≤ (τ₂ : ℝ) := hτ
  have hvol_eq : (volume.restrict (Ioc (τ₁ : ℝ) (τ₂ : ℝ))).real Set.univ =
      (τ₂ : ℝ) - (τ₁ : ℝ) := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  have : IsFiniteMeasure (volume.restrict (Ioc (τ₁ : ℝ) (τ₂ : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hpt : ∀ a : α,
      (heatSemigroupApply τ₂ (w a) x - heatSemigroupApply τ₁ (w a) x) ^ 2 ≤
        ((τ₂ : ℝ) - (τ₁ : ℝ)) *
          ∫ t in Ioc (τ₁ : ℝ) (τ₂ : ℝ),
            TauCeti.heatCauchyPotential (fun y ↦ (Δ (w a) y) ^ 2) t x ∂volume := fun a ↦ by
    rw [heatSemigroupApply_sub_eq_setIntegral (hw a) hτ x]
    obtain ⟨M₂, hM₂⟩ := (hw a).2.2.2
    have hφ'_cont : Continuous (fun t : ℝ ↦ TauCeti.heatCauchyPotential (Δ (w a)) t x) :=
      (TauCeti.continuous_heatCauchyPotential (g := Δ (w a)) (hw a).1.continuous_laplacian
        (fun y ↦ by simpa only [Real.norm_eq_abs] using hM₂ y)).comp
        (continuous_id.prodMk (continuous_const (y := x)))
    have hφ'_L2 : MemLp (fun t : ℝ ↦ TauCeti.heatCauchyPotential (Δ (w a)) t x) 2
        (volume.restrict (Ioc (τ₁ : ℝ) (τ₂ : ℝ))) :=
      (memLp_const (max M₂ 0)).mono' hφ'_cont.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
          let t_nn : ℝ≥0 := ⟨t, (τ₁.coe_nonneg.trans ht.1.le)⟩
          have heq : TauCeti.heatCauchyPotential (Δ (w a)) t x =
              heatSemigroupApply t_nn (Δ (w a)) x :=
            (heatSemigroupApply_eq_heatCauchyPotential t_nn (Δ (w a)) x).symm
          rw [Real.norm_eq_abs, heq]
          exact (abs_heatSemigroupApply_le hM₂ t_nn x).trans (le_max_left _ _))
    have hcs := integral_mul_le_sqrt_mul_sqrt (P := volume.restrict (Ioc (τ₁ : ℝ) (τ₂ : ℝ)))
      (u := fun _ ↦ (1 : ℝ)) (v := fun t ↦ |TauCeti.heatCauchyPotential (Δ (w a)) t x|)
      (memLp_const 1) hφ'_L2.abs
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, hvol_eq, sq_abs] at hcs
    have hsq1 : (∫ t in Ioc (τ₁ : ℝ) (τ₂ : ℝ),
        TauCeti.heatCauchyPotential (Δ (w a)) t x ∂volume) ^ 2 ≤
        ((τ₂ : ℝ) - (τ₁ : ℝ)) * ∫ t in Ioc (τ₁ : ℝ) (τ₂ : ℝ),
          (TauCeti.heatCauchyPotential (Δ (w a)) t x) ^ 2 ∂volume := by
      have h1 := abs_integral_le_integral_abs
        (f := fun t ↦ TauCeti.heatCauchyPotential (Δ (w a)) t x)
        (μ := volume.restrict (Ioc (τ₁ : ℝ) (τ₂ : ℝ)))
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans hcs) 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hle),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at h2
      exact h2
    refine hsq1.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hle))
    have hcont2 : Continuous (fun t : ℝ ↦
        TauCeti.heatCauchyPotential (fun y ↦ (Δ (w a) y) ^ 2) t x) :=
      (TauCeti.continuous_heatCauchyPotential (g := fun y ↦ (Δ (w a) y) ^ 2)
        ((hw a).1.continuous_laplacian.pow 2)
        (fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM₂ y) 2)).comp
        (continuous_id.prodMk (continuous_const (y := x)))
    refine setIntegral_mono_on (hφ'_L2.integrable_sq)
      ((hcont2.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self) measurableSet_Ioc ?_
    intro t ht
    let t_nn : ℝ≥0 := ⟨t, τ₁.coe_nonneg.trans ht.1.le⟩
    rw [show TauCeti.heatCauchyPotential (Δ (w a)) t x = heatSemigroupApply t_nn (Δ (w a)) x from
        (heatSemigroupApply_eq_heatCauchyPotential t_nn (Δ (w a)) x).symm,
      show TauCeti.heatCauchyPotential (fun y ↦ (Δ (w a) y) ^ 2) t x =
          heatSemigroupApply t_nn (fun y ↦ (Δ (w a) y) ^ 2) x from
        (heatSemigroupApply_eq_heatCauchyPotential t_nn _ x).symm]
    exact sq_heatSemigroupApply_le (hw a).1.continuous_laplacian.measurable ⟨M₂, hM₂⟩ t_nn x
  refine (finAvg_mono hpt).trans ?_
  rw [finAvg_const_mul]
  have hint_a : ∀ a : α, Integrable (fun t : ℝ ↦
      TauCeti.heatCauchyPotential (fun y ↦ (Δ (w a) y) ^ 2) t x)
      (volume.restrict (Ioc (τ₁ : ℝ) (τ₂ : ℝ))) := fun a ↦ by
    obtain ⟨M₂, hM₂⟩ := (hw a).2.2.2
    have hcont2 : Continuous (fun t : ℝ ↦
        TauCeti.heatCauchyPotential (fun y ↦ (Δ (w a) y) ^ 2) t x) :=
      (TauCeti.continuous_heatCauchyPotential (g := fun y ↦ (Δ (w a) y) ^ 2)
        ((hw a).1.continuous_laplacian.pow 2)
        (fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM₂ y) 2)).comp
        (continuous_id.prodMk (continuous_const (y := x)))
    exact (hcont2.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [finAvg_integral hint_a]
  have hle_int : ∫ t in Ioc (τ₁ : ℝ) (τ₂ : ℝ),
      finAvg (fun a ↦ TauCeti.heatCauchyPotential (fun y ↦ (Δ (w a) y) ^ 2) t x) ∂volume ≤
      L₂ * ((τ₂ : ℝ) - (τ₁ : ℝ)) := by
    have hint_avg : IntegrableOn (fun t : ℝ ↦ finAvg (fun a ↦
        TauCeti.heatCauchyPotential (fun y ↦ (Δ (w a) y) ^ 2) t x))
        (Ioc (τ₁ : ℝ) (τ₂ : ℝ)) volume := by
      simp only [finAvg_def]
      exact (integrable_finsetSum _ fun a _ ↦ hint_a a).div_const _
    have h1 := setIntegral_mono_on hint_avg
      (integrableOn_const (C := L₂) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioc (fun t ht ↦ by
        let t_nn : ℝ≥0 := ⟨t, τ₁.coe_nonneg.trans ht.1.le⟩
        have heq : (fun a ↦ TauCeti.heatCauchyPotential (fun y ↦ (Δ (w a) y) ^ 2) t x) =
            fun a ↦ heatSemigroupApply t_nn (fun y ↦ (Δ (w a) y) ^ 2) x := by
          ext a; exact (heatSemigroupApply_eq_heatCauchyPotential t_nn _ x).symm
        rw [heq, finAvg_heatSemigroupApply (f := fun a y ↦ (Δ (w a) y) ^ 2)
          (fun a ↦ (hw a).1.continuous_laplacian.measurable.pow_const 2)
          (fun a ↦ by
            obtain ⟨M₂, hM₂⟩ := (hw a).2.2.2
            exact ⟨M₂ ^ 2, fun y ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₂ y) 2⟩)]
        have hm : Measurable (fun y ↦ finAvg (fun a ↦ (Δ (w a) y) ^ 2)) :=
          measurable_finAvg fun a ↦ (hw a).1.continuous_laplacian.measurable.pow_const 2
        exact (heatSemigroupApply_mono hm
          ⟨L₂, fun y ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hL₂ y⟩
          measurable_const ⟨|L₂|, fun _ ↦ le_rfl⟩ hL₂ t_nn x).trans_eq
          (heatSemigroupApply_const t_nn L₂ x))
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle)] at h1
    linarith
  exact (mul_le_mul_of_nonneg_left hle_int (sub_nonneg.mpr hle)).trans_eq (by ring)

/-- The heat semigroup preserves `finAvg` `L²`, `L⁴`, gradient `L⁴`, and Laplacian `L²` bounds. -/
lemma finAvg_heatSemigroupApply_bounds {α : Type*} [Fintype α]
    {w : α → EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ a, IsBoundedC2 (w a))
    {A₂ A₄ G₄ L₂ : ℝ}
    (hA₂ : ∀ x, finAvg (fun a ↦ (w a x) ^ 2) ≤ A₂)
    (hA₄ : ∀ x, finAvg (fun a ↦ (w a x) ^ 4) ≤ A₄)
    (hG₄ : ∀ x, finAvg (fun a ↦ ‖fderiv ℝ (w a) x‖ ^ 4) ≤ G₄)
    (hL₂ : ∀ x, finAvg (fun a ↦ (Δ (w a) x) ^ 2) ≤ L₂)
    (τ : ℝ≥0) :
    (∀ a, IsBoundedC2 (heatSemigroupApply τ (w a))) ∧
    (∀ x, finAvg (fun a ↦ (heatSemigroupApply τ (w a) x) ^ 2) ≤ A₂) ∧
    (∀ x, finAvg (fun a ↦ (heatSemigroupApply τ (w a) x) ^ 4) ≤ A₄) ∧
    (∀ x, finAvg (fun a ↦ ‖fderiv ℝ (heatSemigroupApply τ (w a)) x‖ ^ 4) ≤ G₄) ∧
    (∀ x, finAvg (fun a ↦ (Δ (heatSemigroupApply τ (w a)) x) ^ 2) ≤ L₂) := by
  refine ⟨fun a ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hτ : 0 < τ
    · exact isBoundedC2_heatSemigroupApply hτ (hw a).measurable (hw a).2.1
    · have h0 : τ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hτ)
      subst h0
      simpa only [show heatSemigroupApply 0 (w a) = w a from by ext y; simp] using hw a
  · refine (finAvg_mono fun a ↦
      sq_heatSemigroupApply_le (hw a).measurable (hw a).2.1 τ x).trans ?_
    rw [finAvg_heatSemigroupApply (f := fun a y ↦ (w a y) ^ 2)
      (fun a ↦ (hw a).measurable.pow_const 2)
      (fun a ↦ by
        obtain ⟨M, hM⟩ := (hw a).2.1
        exact ⟨M ^ 2, fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2⟩)]
    exact (heatSemigroupApply_mono (measurable_finAvg fun a ↦ (hw a).measurable.pow_const 2)
      ⟨A₂, fun y ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hA₂ y⟩
      measurable_const ⟨|A₂|, fun _ ↦ le_rfl⟩ hA₂ τ x).trans_eq
      (heatSemigroupApply_const τ A₂ x)
  · refine (finAvg_mono fun a ↦
      pow4_heatSemigroupApply_le (hw a).measurable (hw a).2.1 τ x).trans ?_
    rw [finAvg_heatSemigroupApply (f := fun a y ↦ (w a y) ^ 4)
      (fun a ↦ (hw a).measurable.pow_const 4)
      (fun a ↦ by
        obtain ⟨M, hM⟩ := (hw a).2.1
        exact ⟨M ^ 4, fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 4⟩)]
    exact (heatSemigroupApply_mono (measurable_finAvg fun a ↦ (hw a).measurable.pow_const 4)
      ⟨A₄, fun y ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ by positivity)]; exact hA₄ y⟩
      measurable_const ⟨|A₄|, fun _ ↦ le_rfl⟩ hA₄ τ x).trans_eq
      (heatSemigroupApply_const τ A₄ x)
  · refine (finAvg_mono fun a ↦ norm_fderiv_heatSemigroupApply_pow4_le (hw a) τ x).trans ?_
    rw [finAvg_heatSemigroupApply (f := fun a y ↦ ‖fderiv ℝ (w a) y‖ ^ 4)
      (fun a ↦ ((hw a).1.continuous_fderiv (by norm_num)).norm.measurable.pow_const 4)
      (fun a ↦ by
        obtain ⟨B, hB⟩ := (hw a).2.2.1
        exact ⟨B ^ 4, fun y ↦ by
          rw [abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hB y) 4⟩)]
    exact (heatSemigroupApply_mono
      (measurable_finAvg fun a ↦
        ((hw a).1.continuous_fderiv (by norm_num)).norm.measurable.pow_const 4)
      ⟨G₄, fun y ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ by positivity)]; exact hG₄ y⟩
      measurable_const ⟨|G₄|, fun _ ↦ le_rfl⟩ hG₄ τ x).trans_eq
      (heatSemigroupApply_const τ G₄ x)
  · refine (finAvg_mono fun a ↦ sq_laplacian_heatSemigroupApply_le (hw a) τ x).trans ?_
    rw [finAvg_heatSemigroupApply (f := fun a y ↦ (Δ (w a) y) ^ 2)
      (fun a ↦ (hw a).1.continuous_laplacian.measurable.pow_const 2)
      (fun a ↦ by
        obtain ⟨B, hB⟩ := (hw a).2.2.2
        exact ⟨B ^ 2, fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2⟩)]
    exact (heatSemigroupApply_mono
      (measurable_finAvg fun a ↦ (hw a).1.continuous_laplacian.measurable.pow_const 2)
      ⟨L₂, fun y ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hL₂ y⟩
      measurable_const ⟨|L₂|, fun _ ↦ le_rfl⟩ hL₂ τ x).trans_eq
      (heatSemigroupApply_const τ L₂ x)

end HeatFlowL2Increment

section AveragedMartingaleIncrements

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
variable {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
variable {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- Family-averaged `L²` increment bound for the test martingale `M^{f_a}`. -/
lemma IsSuperprocessMartingaleSolution.finAvg_integral_sq_testMartingale_sub_le
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    {α : Type*} [Fintype α]
    {f : α → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ a, IsBoundedC2 (f a))
    {A₂ : ℝ} (hA₂ : ∀ x, finAvg (fun a ↦ (f a x) ^ 2) ≤ A₂)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    finAvg (fun a ↦ ∫ ω, (superprocessTestMartingale X (f a) t ω -
        superprocessTestMartingale X (f a) s ω) ^ 2 ∂P) ≤
      A₂ * (μ.real Set.univ + C_g * ∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) *
        ((t : ℝ) - (s : ℝ)) := by
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have ⟨hY1_prod, hY2_prod⟩ := integrable_totalMass_and_sq_prod hX s t
  have hY_int : ∀ r, Integrable (fun ω ↦ (X r ω).real Set.univ) P := fun r ↦ by
    simpa [measurePairing_const_one] using
      ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const
        ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable one_le_two
  have hY2_int : ∀ r, Integrable (fun ω ↦ ((X r ω).real Set.univ) ^ 2) P := fun r ↦ by
    simpa [measurePairing_const_one] using
      ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const
        ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable_sq
  have hdom_a : ∀ a : α, Integrable (fun p : ℝ≥0 × Ω ↦
      (1 + C_g * (X p.1 p.2).real Set.univ) *
        measurePairing (fun x ↦ (f a x) ^ 2) (X p.1 p.2))
      ((nnvolume.restrict (Ioc s t)).prod P) := fun a ↦ by
    obtain ⟨M₀, hM₀⟩ := (hf a).2.1
    have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (f a 0)).trans (hM₀ 0)
    have hpair_am : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ measurePairing (fun x ↦ (f a x) ^ 2) (X p.1 p.2))
        ((nnvolume.restrict (Ioc s t)).prod P) := by
      simpa only [Function.uncurry_def] using
        aestronglyMeasurable_uncurry_of_ae_continuous (μt := nnvolume.restrict (Ioc s t))
          (fun r ↦ hX.stronglyMeasurable_measurePairing ((hf a).measurable.pow_const 2)
            ⟨M₀ ^ 2, fun x ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ x) 2⟩ r)
          (ae_of_all P (hX.2.2.2.2.2.1 _ ((hf a).continuous.pow 2)
            ⟨M₀ ^ 2, fun x ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ x) 2⟩))
    have hY_am : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).real Set.univ)
        ((nnvolume.restrict (Ioc s t)).prod P) := hY1_prod.aestronglyMeasurable
    refine ((hY1_prod.add (hY2_prod.const_mul C_g)).const_mul (M₀ ^ 2)).mono'
      ((aestronglyMeasurable_const.add (hY_am.const_mul C_g)).mul hpair_am)
      (ae_of_all _ fun ⟨r, ω⟩ ↦ ?_)
    have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    have hY_nn : 0 ≤ (X r ω).real Set.univ := ENNReal.toReal_nonneg
    have h1 := measurePairing_abs_le (ν := X r ω) (f := fun x ↦ (f a x) ^ 2) (C := M₀ ^ 2)
      (fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ x) 2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
      (by dsimp only [Pi.add_apply]; ring)
  have hstep_a : ∀ a : α, ∫ ω, (superprocessTestMartingale X (f a) t ω -
      superprocessTestMartingale X (f a) s ω) ^ 2 ∂P ≤
      ∫ p, (1 + C_g * (X p.1 p.2).real Set.univ) *
        measurePairing (fun x ↦ (f a x) ^ 2) (X p.1 p.2)
        ∂((nnvolume.restrict (Ioc s t)).prod P) := fun a ↦ by
    have heq := hX.integral_mul_sq_testMartingale_sub_eq (hf a) hst
      (W := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const (C_W := 1) (fun _ ↦ by norm_num)
    simp only [one_mul] at heq
    rw [heq, integral_congr_ae (superprocessQuadVar_sub_eq_setIntegral hX hg (hf a).continuous
      (hf a).2.1 hst)]
    have hprod := integrable_quadVar_integrand_prod hX hg (hf a).continuous (hf a).2.1 s t
    rw [(integral_prod_symm _ hprod).symm]
    refine integral_mono hprod (hdom_a a) fun ⟨r, ω⟩ ↦ ?_
    have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    have hcov := (le_abs_self _).trans
      (abs_integral_integral_cov_le_sq hCg_nn hCg (X r ω) (hf a).measurable (hf a).2.1)
    linarith
  refine (finAvg_mono hstep_a).trans ?_
  rw [finAvg_integral hdom_a]
  have havg_le : ∀ p : ℝ≥0 × Ω,
      finAvg (fun a ↦ (1 + C_g * (X p.1 p.2).real Set.univ) *
        measurePairing (fun x ↦ (f a x) ^ 2) (X p.1 p.2)) ≤
      A₂ * ((X p.1 p.2).real Set.univ + C_g * ((X p.1 p.2).real Set.univ) ^ 2) := fun ⟨r, ω⟩ ↦ by
    have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    have hY_nn : 0 ≤ (X r ω).real Set.univ := ENNReal.toReal_nonneg
    rw [finAvg_const_mul, finAvg_measurePairing (fun a ↦ (hf a).measurable.pow_const 2)
      (fun a ↦ by
        obtain ⟨M₀, hM₀⟩ := (hf a).2.1
        exact ⟨M₀ ^ 2, fun x ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ x) 2⟩)]
    have hle := measurePairing_mono (ν := X r ω)
      (measurable_finAvg fun a ↦ (hf a).measurable.pow_const 2)
      ⟨A₂, fun x ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hA₂ x⟩
      measurable_const ⟨|A₂|, fun _ ↦ le_rfl⟩ hA₂
    rw [measurePairing_apply (fun _ ↦ A₂), integral_const, smul_eq_mul] at hle
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
  have hint_avg : Integrable (fun p : ℝ≥0 × Ω ↦ finAvg (fun a ↦
      (1 + C_g * (X p.1 p.2).real Set.univ) *
        measurePairing (fun x ↦ (f a x) ^ 2) (X p.1 p.2)))
      ((nnvolume.restrict (Ioc s t)).prod P) := by
    simp only [finAvg_def]
    exact (integrable_finsetSum _ fun a _ ↦ hdom_a a).div_const _
  have hdom_int : Integrable (fun p : ℝ≥0 × Ω ↦
      A₂ * ((X p.1 p.2).real Set.univ + C_g * ((X p.1 p.2).real Set.univ) ^ 2))
      ((nnvolume.restrict (Ioc s t)).prod P) :=
    (hY1_prod.add (hY2_prod.const_mul C_g)).const_mul A₂
  refine (integral_mono hint_avg hdom_int havg_le).trans ?_
  rw [integral_prod _ hdom_int]
  have hbd_r : ∀ r ∈ Ioc s t, ∫ ω, A₂ * ((X r ω).real Set.univ +
      C_g * ((X r ω).real Set.univ) ^ 2) ∂P ≤
      A₂ * (μ.real Set.univ + C_g * ∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) := fun r hr ↦ by
    have hA₂_nn : 0 ≤ A₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hA₂ 0)
    rw [integral_const_mul, integral_add (hY_int r) ((hY2_int r).const_mul C_g),
      integral_const_mul, hX.integral_totalMass_eq r]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hX.integral_totalMass_sq_le (hr.2.trans htT)) hCg_nn)) hA₂_nn
  have hle_int := setIntegral_mono_on hdom_int.integral_prod_left
    (integrableOn_const (hs := by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
    measurableSet_Ioc hbd_r
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
    ENNReal.coe_toReal, NNReal.coe_sub hst] at hle_int
  linarith

/-- Family-averaged `L²` increment bound for `⟨f_a, X_t⟩ - ⟨f_a, X_s⟩`, linear in `finAvg (f_a²)`
and `finAvg ((Δ f_a)²)`. -/
theorem IsSuperprocessMartingaleSolution.finAvg_integral_sq_measurePairing_sub_le
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    {α : Type*} [Fintype α]
    {f : α → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ a, IsBoundedC2 (f a))
    {A₂ L₂ : ℝ} (hA₂ : ∀ x, finAvg (fun a ↦ (f a x) ^ 2) ≤ A₂)
    (hL₂ : ∀ x, finAvg (fun a ↦ (Δ (f a) x) ^ 2) ≤ L₂)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    finAvg (fun a ↦ ∫ ω, (measurePairing (f a) (X t ω) -
        measurePairing (f a) (X s ω)) ^ 2 ∂P) ≤
      2 * A₂ * (μ.real Set.univ + C_g * ∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) *
        ((t : ℝ) - (s : ℝ)) +
      2 * L₂ * (∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have ⟨_, hY2_prod⟩ := integrable_totalMass_and_sq_prod hX s t
  have hY2_int : ∀ r, Integrable (fun ω ↦ ((X r ω).real Set.univ) ^ 2) P := fun r ↦ by
    simpa [measurePairing_const_one] using
      ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const
        ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable_sq
  have hdrift_prod : ∀ a : α, Integrable (fun p : ℝ≥0 × Ω ↦
      (X p.1 p.2).real Set.univ * measurePairing (fun x ↦ (Δ (f a) x) ^ 2) (X p.1 p.2))
      ((nnvolume.restrict (Ioc s t)).prod P) := fun a ↦ by
    obtain ⟨M₂, hM₂⟩ := (hf a).2.2.2
    have hM₂_nn : 0 ≤ M₂ := (abs_nonneg (Δ (f a) 0)).trans (hM₂ 0)
    have hpair_am : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ measurePairing (fun x ↦ (Δ (f a) x) ^ 2) (X p.1 p.2))
        ((nnvolume.restrict (Ioc s t)).prod P) := by
      simpa only [Function.uncurry_def] using
        aestronglyMeasurable_uncurry_of_ae_continuous (μt := nnvolume.restrict (Ioc s t))
          (fun r ↦ hX.stronglyMeasurable_measurePairing
            ((hf a).1.continuous_laplacian.measurable.pow_const 2)
            ⟨M₂ ^ 2, fun x ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₂ x) 2⟩ r)
          (ae_of_all P (hX.2.2.2.2.2.1 _ ((hf a).1.continuous_laplacian.pow 2)
            ⟨M₂ ^ 2, fun x ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₂ x) 2⟩))
    have hY_am : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).real Set.univ)
        ((nnvolume.restrict (Ioc s t)).prod P) :=
      (integrable_totalMass_and_sq_prod hX s t).1.aestronglyMeasurable
    refine (hY2_prod.const_mul (M₂ ^ 2)).mono' (hY_am.mul hpair_am)
      (ae_of_all _ fun ⟨r, ω⟩ ↦ ?_)
    have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    have hY_nn : 0 ≤ (X r ω).real Set.univ := ENNReal.toReal_nonneg
    have h1 := measurePairing_abs_le (ν := X r ω) (f := fun x ↦ (Δ (f a) x) ^ 2) (C := M₂ ^ 2)
      (fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₂ x) 2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hY_nn]
    exact (mul_le_mul_of_nonneg_left h1 hY_nn).trans_eq (by ring)
  have hsplit_a : ∀ a : α, ∫ ω, (measurePairing (f a) (X t ω) -
      measurePairing (f a) (X s ω)) ^ 2 ∂P ≤
      2 * ∫ ω, (superprocessTestMartingale X (f a) t ω -
          superprocessTestMartingale X (f a) s ω) ^ 2 ∂P +
      2 * ((t : ℝ) - (s : ℝ)) * ∫ p, (X p.1 p.2).real Set.univ *
        measurePairing (fun x ↦ (Δ (f a) x) ^ 2) (X p.1 p.2)
        ∂((nnvolume.restrict (Ioc s t)).prod P) := fun a ↦ by
    have hmp := hX.2.2.2.2.2.2 (f a) (hf a)
    have hΔ_cont := (hf a).1.continuous_laplacian
    have hΔ_path := ae_of_all P (hX.2.2.2.2.2.1 (Δ (f a)) hΔ_cont (hf a).2.2.2)
    have hdecomp : ∀ᵐ ω ∂P, measurePairing (f a) (X t ω) - measurePairing (f a) (X s ω) =
        (superprocessTestMartingale X (f a) t ω - superprocessTestMartingale X (f a) s ω) +
          ∫ r in Ioc s t, measurePairing (Δ (f a)) (X r ω) ∂nnvolume := by
      filter_upwards [hΔ_path] with ω hω
      have hint : IntegrableOn (fun r ↦ measurePairing (Δ (f a)) (X r ω)) (Ioc (0 : ℝ≥0) t)
          nnvolume := (hω.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hunion : Ioc (0 : ℝ≥0) s ∪ Ioc s t = Ioc (0 : ℝ≥0) t :=
        Ioc_union_Ioc_eq_Ioc bot_le hst
      have hsplit := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl s)) measurableSet_Ioc
        (hint.mono_set (Ioc_subset_Ioc_right hst)) (hint.mono_set (Ioc_subset_Ioc_left bot_le))
      rw [hunion] at hsplit
      simp only [superprocessTestMartingale_def, hsplit]; ring
    have hfL2 := (hX.2.2.2.2.1 (f a) (hf a).measurable (hf a).2.1).2
    have hD_int_sq : Integrable (fun ω ↦
        (∫ r in Ioc s t, measurePairing (Δ (f a)) (X r ω) ∂nnvolume) ^ 2) P := by
      have hD_eq : (fun ω ↦ ∫ r in Ioc s t, measurePairing (Δ (f a)) (X r ω) ∂nnvolume) =ᵐ[P]
          fun ω ↦ (measurePairing (f a) (X t ω) - measurePairing (f a) (X s ω)) -
            (superprocessTestMartingale X (f a) t ω -
              superprocessTestMartingale X (f a) s ω) := by
        filter_upwards [hdecomp] with ω hω; linarith
      exact (((hfL2 t).sub (hfL2 s)).sub ((hmp.2.1 t).1.sub (hmp.2.1 s).1)).ae_eq hD_eq.symm
        |>.integrable_sq
    have hM_int_sq : Integrable (fun ω ↦ (superprocessTestMartingale X (f a) t ω -
        superprocessTestMartingale X (f a) s ω) ^ 2) P :=
      ((hmp.2.1 t).1.sub (hmp.2.1 s).1).integrable_sq
    have h1 : ∫ ω, (measurePairing (f a) (X t ω) - measurePairing (f a) (X s ω)) ^ 2 ∂P ≤
        2 * ∫ ω, (superprocessTestMartingale X (f a) t ω -
            superprocessTestMartingale X (f a) s ω) ^ 2 ∂P +
        2 * ∫ ω, (∫ r in Ioc s t, measurePairing (Δ (f a)) (X r ω) ∂nnvolume) ^ 2 ∂P := by
      have hpt : ∀ᵐ ω ∂P, (measurePairing (f a) (X t ω) - measurePairing (f a) (X s ω)) ^ 2 ≤
          2 * (superprocessTestMartingale X (f a) t ω -
              superprocessTestMartingale X (f a) s ω) ^ 2 +
          2 * (∫ r in Ioc s t, measurePairing (Δ (f a)) (X r ω) ∂nnvolume) ^ 2 := by
        filter_upwards [hdecomp] with ω hω
        rw [hω]; nlinarith [sq_nonneg ((superprocessTestMartingale X (f a) t ω -
          superprocessTestMartingale X (f a) s ω) -
            ∫ r in Ioc s t, measurePairing (Δ (f a)) (X r ω) ∂nnvolume)]
      have hl_int : Integrable (fun ω ↦
          (measurePairing (f a) (X t ω) - measurePairing (f a) (X s ω)) ^ 2) P :=
        ((hfL2 t).sub (hfL2 s)).integrable_sq
      have hr_int : Integrable (fun ω ↦
          2 * (superprocessTestMartingale X (f a) t ω -
              superprocessTestMartingale X (f a) s ω) ^ 2 +
          2 * (∫ r in Ioc s t, measurePairing (Δ (f a)) (X r ω) ∂nnvolume) ^ 2) P :=
        (hM_int_sq.const_mul 2).add (hD_int_sq.const_mul 2)
      have hle := integral_mono_ae hl_int hr_int hpt
      rwa [integral_add (hM_int_sq.const_mul 2) (hD_int_sq.const_mul 2),
        integral_const_mul, integral_const_mul] at hle
    have hD_le : ∫ ω, (∫ r in Ioc s t, measurePairing (Δ (f a)) (X r ω) ∂nnvolume) ^ 2 ∂P ≤
        ((t : ℝ) - (s : ℝ)) * ∫ p, (X p.1 p.2).real Set.univ *
          measurePairing (fun x ↦ (Δ (f a) x) ^ 2) (X p.1 p.2)
          ∂((nnvolume.restrict (Ioc s t)).prod P) := by
      have hpt : ∀ᵐ ω ∂P, (∫ r in Ioc s t, measurePairing (Δ (f a)) (X r ω) ∂nnvolume) ^ 2 ≤
          ((t : ℝ) - (s : ℝ)) * ∫ r in Ioc s t, (X r ω).real Set.univ *
            measurePairing (fun x ↦ (Δ (f a) x) ^ 2) (X r ω) ∂nnvolume := by
        filter_upwards [hΔ_path,
          ((integrable_prod_iff' (hdrift_prod a).aestronglyMeasurable).mp
            (hdrift_prod a)).1] with ω hω hω_int
        have hvol_eq : (nnvolume.restrict (Ioc s t)).real Set.univ = (t : ℝ) - (s : ℝ) := by
          rw [Measure.real_def, Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc,
            ENNReal.coe_toReal, NNReal.coe_sub hst]
        have hsq_int : Integrable (fun r ↦ (measurePairing (Δ (f a)) (X r ω)) ^ 2)
            (nnvolume.restrict (Ioc s t)) := by
          have hc2 : Continuous (fun r ↦ (measurePairing (Δ (f a)) (X r ω)) ^ 2) := hω.pow 2
          exact (hc2.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
        have hL2 : MemLp (fun r ↦ |measurePairing (Δ (f a)) (X r ω)|) 2
            (nnvolume.restrict (Ioc s t)) :=
          (memLp_two_iff_integrable_sq
            ((hω.abs.continuousOn.integrableOn_Icc).mono_set
              Ioc_subset_Icc_self).aestronglyMeasurable).mpr
            (by simpa only [sq_abs] using hsq_int)
        have hcs := integral_mul_le_sqrt_mul_sqrt (P := nnvolume.restrict (Ioc s t))
          (u := fun _ ↦ (1 : ℝ)) (v := fun r ↦ |measurePairing (Δ (f a)) (X r ω)|)
          (memLp_const 1) hL2
        simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, hvol_eq, sq_abs] at hcs
        have hsq1 : (∫ r in Ioc s t, measurePairing (Δ (f a)) (X r ω) ∂nnvolume) ^ 2 ≤
            ((t : ℝ) - (s : ℝ)) *
              ∫ r in Ioc s t, (measurePairing (Δ (f a)) (X r ω)) ^ 2 ∂nnvolume := by
          have ha1 := abs_integral_le_integral_abs
            (f := fun r ↦ measurePairing (Δ (f a)) (X r ω)) (μ := nnvolume.restrict (Ioc s t))
          have h2 := pow_le_pow_left₀ (abs_nonneg _) (ha1.trans hcs) 2
          rw [sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)),
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at h2
          exact h2
        refine hsq1.trans (mul_le_mul_of_nonneg_left ?_
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)))
        refine integral_mono hsq_int hω_int fun r ↦ ?_
        have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
        exact sq_measurePairing_le hΔ_cont.measurable (hf a).2.2.2
      have h2 := integral_mono_ae hD_int_sq
        ((hdrift_prod a).integral_prod_right.const_mul ((t : ℝ) - (s : ℝ))) hpt
      rwa [integral_const_mul, ← integral_prod_symm _ (hdrift_prod a)] at h2
    linarith
  refine (finAvg_mono hsplit_a).trans ?_
  rw [finAvg_add, finAvg_const_mul, finAvg_const_mul, finAvg_integral hdrift_prod]
  have hM_bd := hX.finAvg_integral_sq_testMartingale_sub_le hg hCg_nn hCg hf hA₂ hst htT
  have hD_avg : ∫ p, finAvg (fun a ↦ (X p.1 p.2).real Set.univ *
      measurePairing (fun x ↦ (Δ (f a) x) ^ 2) (X p.1 p.2))
      ∂((nnvolume.restrict (Ioc s t)).prod P) ≤
      L₂ * (∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) * ((t : ℝ) - (s : ℝ)) := by
    have hpt : ∀ p : ℝ≥0 × Ω, finAvg (fun a ↦ (X p.1 p.2).real Set.univ *
        measurePairing (fun x ↦ (Δ (f a) x) ^ 2) (X p.1 p.2)) ≤
        L₂ * ((X p.1 p.2).real Set.univ) ^ 2 := fun ⟨r, ω⟩ ↦ by
      have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
      have hY_nn : 0 ≤ (X r ω).real Set.univ := ENNReal.toReal_nonneg
      rw [finAvg_const_mul, finAvg_measurePairing
        (fun a ↦ (hf a).1.continuous_laplacian.measurable.pow_const 2)
        (fun a ↦ by
          obtain ⟨M₂, hM₂⟩ := (hf a).2.2.2
          exact ⟨M₂ ^ 2, fun x ↦ by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₂ x) 2⟩)]
      have hle := measurePairing_mono (ν := X r ω)
        (measurable_finAvg fun a ↦ (hf a).1.continuous_laplacian.measurable.pow_const 2)
        ⟨L₂, fun x ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hL₂ x⟩
        measurable_const ⟨|L₂|, fun _ ↦ le_rfl⟩ hL₂
      rw [measurePairing_apply (fun _ ↦ L₂), integral_const, smul_eq_mul] at hle
      exact (mul_le_mul_of_nonneg_left hle hY_nn).trans_eq (by ring)
    have hint_avg : Integrable (fun p : ℝ≥0 × Ω ↦ finAvg (fun a ↦
        (X p.1 p.2).real Set.univ * measurePairing (fun x ↦ (Δ (f a) x) ^ 2) (X p.1 p.2)))
        ((nnvolume.restrict (Ioc s t)).prod P) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum _ fun a _ ↦ hdrift_prod a).div_const _
    refine (integral_mono hint_avg (hY2_prod.const_mul L₂) hpt).trans ?_
    rw [integral_prod _ (hY2_prod.const_mul L₂)]
    have hL₂_nn : 0 ≤ L₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hL₂ 0)
    have hbd_r : ∀ r ∈ Ioc s t, ∫ ω, L₂ * ((X r ω).real Set.univ) ^ 2 ∂P ≤
        L₂ * ∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P := fun r hr ↦ by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hX.integral_totalMass_sq_le (hr.2.trans htT)) hL₂_nn
    have hle := setIntegral_mono_on (hY2_prod.const_mul L₂).integral_prod_left
      (integrableOn_const (hs := by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
      measurableSet_Ioc hbd_r
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
      ENNReal.coe_toReal, NNReal.coe_sub hst] at hle
    linarith
  have hdt_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hD_mul := mul_le_mul_of_nonneg_left hD_avg (a := 2 * ((t : ℝ) - (s : ℝ))) (by positivity)
  linarith

/-- Family-averaged `L¹` increment bound for `⟨v_a², X_t⟩ - ⟨v_a², X_s⟩`. -/
theorem IsSuperprocessMartingaleSolution.finAvg_integral_abs_measurePairing_sq_sub_le
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    {α : Type*} [Fintype α] [Nonempty α]
    {v : α → EuclideanSpace ℝ (Fin d) → ℝ} (hv : ∀ a, IsBoundedC2 (v a))
    {A₂ A₄ G₄ L₂ : ℝ}
    (hA₂ : ∀ x, finAvg (fun a ↦ (v a x) ^ 2) ≤ A₂)
    (hA₄ : ∀ x, finAvg (fun a ↦ (v a x) ^ 4) ≤ A₄)
    (hG₄ : ∀ x, finAvg (fun a ↦ ‖fderiv ℝ (v a) x‖ ^ 4) ≤ G₄)
    (hL₂ : ∀ x, finAvg (fun a ↦ (Δ (v a) x) ^ 2) ≤ L₂)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    finAvg (fun a ↦ ∫ ω, |measurePairing (fun x ↦ (v a x) ^ 2) (X t ω) -
        measurePairing (fun x ↦ (v a x) ^ 2) (X s ω)| ∂P) ≤
      Real.sqrt (A₄ * (μ.real Set.univ + C_g * ∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) *
        ((t : ℝ) - (s : ℝ))) +
      (A₂ + L₂ + 1 + G₄) * μ.real Set.univ * ((t : ℝ) - (s : ℝ)) := by
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have ⟨hY1_prod, _⟩ := integrable_totalMass_and_sq_prod hX s t
  have hY_int : ∀ r, Integrable (fun ω ↦ (X r ω).real Set.univ) P := fun r ↦ by
    simpa [measurePairing_const_one] using
      ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const
        ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable one_le_two
  let sqv : α → EuclideanSpace ℝ (Fin d) → ℝ := fun a x ↦ (v a x) ^ 2
  have hsqv_c2 : ∀ a, IsBoundedC2 (sqv a) := fun a ↦ by
    have heq : sqv a = fun x ↦ v a x * v a x := by ext x; dsimp only [sqv]; ring
    rw [heq]; exact isBoundedC2_mul (hv a) (hv a)
  have hlap_sqv : ∀ a x, |Δ (sqv a) x| ≤
      (v a x) ^ 2 + (Δ (v a) x) ^ 2 + 1 + ‖fderiv ℝ (v a) x‖ ^ 4 := fun a x ↦ by
    have heq : sqv a = fun y ↦ v a y * v a y := by ext y; dsimp only [sqv]; ring
    rw [heq, (hv a).1.contDiffAt.laplacian_fun_mul (hv a).1.contDiffAt, real_inner_self_eq_norm_sq]
    have hgn : ‖∇ (v a) x‖ = ‖fderiv ℝ (v a) x‖ := LinearIsometryEquiv.norm_map _ _
    rw [hgn]
    have h1 : |v a x * Δ (v a) x + 2 * ‖fderiv ℝ (v a) x‖ ^ 2 + v a x * Δ (v a) x| ≤
        2 * |v a x| * |Δ (v a) x| + 2 * ‖fderiv ℝ (v a) x‖ ^ 2 := by
      have : v a x * Δ (v a) x + 2 * ‖fderiv ℝ (v a) x‖ ^ 2 + v a x * Δ (v a) x =
          2 * (v a x * Δ (v a) x) + 2 * ‖fderiv ℝ (v a) x‖ ^ 2 := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf; rfl
      · rw [abs_of_nonneg (by positivity)]
    have h2 : 2 * |v a x| * |Δ (v a) x| ≤ (v a x) ^ 2 + (Δ (v a) x) ^ 2 := by
      have := sq_nonneg (|v a x| - |Δ (v a) x|); rw [sub_sq, sq_abs, sq_abs] at this; linarith
    have h3 : 2 * ‖fderiv ℝ (v a) x‖ ^ 2 ≤ 1 + ‖fderiv ℝ (v a) x‖ ^ 4 := by
      nlinarith [sq_nonneg (‖fderiv ℝ (v a) x‖ ^ 2 - 1)]
    linarith
  have hdrift_prod : ∀ a : α, Integrable (fun p : ℝ≥0 × Ω ↦
      measurePairing (fun x ↦ |Δ (sqv a) x|) (X p.1 p.2))
      ((nnvolume.restrict (Ioc s t)).prod P) := fun a ↦ by
    obtain ⟨M₂, hM₂⟩ := (hsqv_c2 a).2.2.2
    have hpair_am : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ measurePairing (fun x ↦ |Δ (sqv a) x|) (X p.1 p.2))
        ((nnvolume.restrict (Ioc s t)).prod P) := by
      simpa only [Function.uncurry_def] using
        aestronglyMeasurable_uncurry_of_ae_continuous (μt := nnvolume.restrict (Ioc s t))
          (fun r ↦ hX.stronglyMeasurable_measurePairing
            (hsqv_c2 a).1.continuous_laplacian.abs.measurable
            ⟨M₂, fun x ↦ by rw [abs_abs]; exact hM₂ x⟩ r)
          (ae_of_all P (hX.2.2.2.2.2.1 _ (hsqv_c2 a).1.continuous_laplacian.abs
            ⟨M₂, fun x ↦ by rw [abs_abs]; exact hM₂ x⟩))
    refine (hY1_prod.const_mul M₂).mono' hpair_am (ae_of_all _ fun ⟨r, ω⟩ ↦ ?_)
    have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    rw [Real.norm_eq_abs]
    exact measurePairing_abs_le fun x ↦ by rw [abs_abs]; exact hM₂ x
  have hsplit_a : ∀ a : α, ∫ ω, |measurePairing (sqv a) (X t ω) -
      measurePairing (sqv a) (X s ω)| ∂P ≤
      Real.sqrt (∫ ω, (superprocessTestMartingale X (sqv a) t ω -
          superprocessTestMartingale X (sqv a) s ω) ^ 2 ∂P) +
      ∫ p, measurePairing (fun x ↦ |Δ (sqv a) x|) (X p.1 p.2)
        ∂((nnvolume.restrict (Ioc s t)).prod P) := fun a ↦ by
    have hmp := hX.2.2.2.2.2.2 (sqv a) (hsqv_c2 a)
    have hΔ_cont := (hsqv_c2 a).1.continuous_laplacian
    have hΔ_path := ae_of_all P (hX.2.2.2.2.2.1 (Δ (sqv a)) hΔ_cont (hsqv_c2 a).2.2.2)
    have hdecomp : ∀ᵐ ω ∂P, measurePairing (sqv a) (X t ω) - measurePairing (sqv a) (X s ω) =
        (superprocessTestMartingale X (sqv a) t ω - superprocessTestMartingale X (sqv a) s ω) +
          ∫ r in Ioc s t, measurePairing (Δ (sqv a)) (X r ω) ∂nnvolume := by
      filter_upwards [hΔ_path] with ω hω
      have hint : IntegrableOn (fun r ↦ measurePairing (Δ (sqv a)) (X r ω)) (Ioc (0 : ℝ≥0) t)
          nnvolume := (hω.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hunion : Ioc (0 : ℝ≥0) s ∪ Ioc s t = Ioc (0 : ℝ≥0) t :=
        Ioc_union_Ioc_eq_Ioc bot_le hst
      have hsplit := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl s)) measurableSet_Ioc
        (hint.mono_set (Ioc_subset_Ioc_right hst)) (hint.mono_set (Ioc_subset_Ioc_left bot_le))
      rw [hunion] at hsplit
      simp only [superprocessTestMartingale_def, hsplit]; ring
    have hfL2 := (hX.2.2.2.2.1 (sqv a) (hsqv_c2 a).measurable (hsqv_c2 a).2.1).2
    have hM_L2 : MemLp (fun ω ↦ superprocessTestMartingale X (sqv a) t ω -
        superprocessTestMartingale X (sqv a) s ω) 2 P :=
      (hmp.2.1 t).1.sub (hmp.2.1 s).1
    have hpt : ∀ᵐ ω ∂P, |measurePairing (sqv a) (X t ω) - measurePairing (sqv a) (X s ω)| ≤
        |superprocessTestMartingale X (sqv a) t ω - superprocessTestMartingale X (sqv a) s ω| +
        ∫ r in Ioc s t, measurePairing (fun x ↦ |Δ (sqv a) x|) (X r ω) ∂nnvolume := by
      filter_upwards [hdecomp, hΔ_path,
        ((integrable_prod_iff' (hdrift_prod a).aestronglyMeasurable).mp
          (hdrift_prod a)).1] with ω hω hωc hωi
      rw [hω]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (abs_integral_le_integral_abs).trans
        (integral_mono (((hωc.abs.continuousOn).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
          hωi fun r ↦ ?_)
      have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
      exact abs_integral_le_integral_abs
    have hl_int : Integrable (fun ω ↦
        |measurePairing (sqv a) (X t ω) - measurePairing (sqv a) (X s ω)|) P :=
      ((hfL2 t).sub (hfL2 s)).abs.integrable one_le_two
    have hM_abs_int : Integrable (fun ω ↦
        |superprocessTestMartingale X (sqv a) t ω - superprocessTestMartingale X (sqv a) s ω|) P :=
      hM_L2.abs.integrable one_le_two
    have hr_int : Integrable (fun ω ↦
        |superprocessTestMartingale X (sqv a) t ω - superprocessTestMartingale X (sqv a) s ω| +
        ∫ r in Ioc s t, measurePairing (fun x ↦ |Δ (sqv a) x|) (X r ω) ∂nnvolume) P :=
      hM_abs_int.add (hdrift_prod a).integral_prod_right
    have h1 := integral_mono_ae hl_int hr_int hpt
    rw [integral_add hM_abs_int (hdrift_prod a).integral_prod_right,
      ← integral_prod_symm _ (hdrift_prod a)] at h1
    have hcs := integral_mul_le_sqrt_mul_sqrt (P := P) (u := fun _ ↦ (1 : ℝ))
      (v := fun ω ↦ |superprocessTestMartingale X (sqv a) t ω -
        superprocessTestMartingale X (sqv a) s ω|) (memLp_const 1) hM_L2.abs
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, mul_one, Real.sqrt_one, sq_abs] at hcs
    linarith
  refine (finAvg_mono hsplit_a).trans ?_
  rw [finAvg_add, finAvg_integral hdrift_prod]
  have hM_part : finAvg (fun a ↦ Real.sqrt (∫ ω, (superprocessTestMartingale X (sqv a) t ω -
        superprocessTestMartingale X (sqv a) s ω) ^ 2 ∂P)) ≤
      Real.sqrt (A₄ * (μ.real Set.univ + C_g * ∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) *
        ((t : ℝ) - (s : ℝ))) := by
    refine (finAvg_sqrt_le fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
      (Real.sqrt_le_sqrt ?_)
    refine hX.finAvg_integral_sq_testMartingale_sub_le hg hCg_nn hCg hsqv_c2 ?_ hst htT
    intro x
    simpa only [sqv, show ∀ y : ℝ, (y ^ 2) ^ 2 = y ^ 4 from fun y ↦ by ring] using hA₄ x
  have hD_part : ∫ p, finAvg (fun a ↦ measurePairing (fun x ↦ |Δ (sqv a) x|) (X p.1 p.2))
      ∂((nnvolume.restrict (Ioc s t)).prod P) ≤
      (A₂ + L₂ + 1 + G₄) * μ.real Set.univ * ((t : ℝ) - (s : ℝ)) := by
    have hbound_x : ∀ x, finAvg (fun a ↦ |Δ (sqv a) x|) ≤ A₂ + L₂ + 1 + G₄ := fun x ↦ by
      refine (finAvg_mono fun a ↦ hlap_sqv a x).trans ?_
      rw [finAvg_add, finAvg_add, finAvg_add, finAvg_const]
      linarith [hA₂ x, hL₂ x, hG₄ x]
    have hpt : ∀ p : ℝ≥0 × Ω,
        finAvg (fun a ↦ measurePairing (fun x ↦ |Δ (sqv a) x|) (X p.1 p.2)) ≤
        (A₂ + L₂ + 1 + G₄) * (X p.1 p.2).real Set.univ := fun ⟨r, ω⟩ ↦ by
      have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
      rw [finAvg_measurePairing (fun a ↦ (hsqv_c2 a).1.continuous_laplacian.abs.measurable)
        (fun a ↦ by
          obtain ⟨M₂, hM₂⟩ := (hsqv_c2 a).2.2.2
          exact ⟨M₂, fun x ↦ by rw [abs_abs]; exact hM₂ x⟩)]
      have hle := measurePairing_mono (ν := X r ω)
        (measurable_finAvg fun a ↦ (hsqv_c2 a).1.continuous_laplacian.abs.measurable)
        ⟨A₂ + L₂ + 1 + G₄, fun x ↦ by
          rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ abs_nonneg _)]; exact hbound_x x⟩
        measurable_const ⟨|A₂ + L₂ + 1 + G₄|, fun _ ↦ le_rfl⟩ hbound_x
      rw [measurePairing_apply (fun _ ↦ A₂ + L₂ + 1 + G₄), integral_const, smul_eq_mul] at hle
      linarith
    have hint_avg : Integrable (fun p : ℝ≥0 × Ω ↦ finAvg (fun a ↦
        measurePairing (fun x ↦ |Δ (sqv a) x|) (X p.1 p.2)))
        ((nnvolume.restrict (Ioc s t)).prod P) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum _ fun a _ ↦ hdrift_prod a).div_const _
    refine (integral_mono hint_avg (hY1_prod.const_mul (A₂ + L₂ + 1 + G₄)) hpt).trans ?_
    rw [integral_prod _ (hY1_prod.const_mul _)]
    have heq_r : ∀ r : ℝ≥0, ∫ ω, (A₂ + L₂ + 1 + G₄) * (X r ω).real Set.univ ∂P =
        (A₂ + L₂ + 1 + G₄) * μ.real Set.univ := fun r ↦ by
      rw [integral_const_mul, hX.integral_totalMass_eq r]
    simp_rw [heq_r]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
      ENNReal.coe_toReal, NNReal.coe_sub hst]
    ring_nf; exact le_rfl
  linarith

end AveragedMartingaleIncrements

end ProbabilityTheory
