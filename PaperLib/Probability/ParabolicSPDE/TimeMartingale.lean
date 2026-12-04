module

public import PaperLib.Probability.ParabolicSPDE.SpaceTimeProcess

/-!
# Time-Dependent $C^{1,2}_b$ Martingale Problem for Random-Environment Superprocesses

This module proves Part 1 of the Perkins–Walsh martingale-measure calculus
(`timeDependentMP_of_superprocessEnv`): from the time-independent $C^2_b$ martingale problem
(`SuperprocessEnv`), every space-time test function $\varphi \in C^{1,2}_b$ yields an $L^2$
martingale `timeTestMart X φ` whose predictable quadratic variation is `timeQuadVar g X φ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

section TimeDependentProof

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- Helper: `IntegrableOn` over `Ioc u v` for any continuous function on `ℝ≥0`. -/
private lemma integrableOn_Ioc_of_continuous {F : ℝ≥0 → ℝ} (hF : Continuous F) (u v : ℝ≥0) :
    IntegrableOn F (Ioc u v) nnvolume :=
  (hF.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- Helper: Fubini swap `∫ x, (φ v x - φ u x) d(X v ω) = ∫_{Ioc u v} (∫ ∂_r φ d(X v ω))`. -/
private lemma integral_sub_slice_eq_double_dt (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ)
    {u v : ℝ≥0} (huv : u ≤ v) (ω : Ω) :
    ∫ x, φ (v : ℝ) x ∂(X v ω) - ∫ x, φ (u : ℝ) x ∂(X v ω) =
      ∫ r in Ioc u v, (∫ x, deriv (fun s ↦ φ s x) (r : ℝ) ∂(X v ω)) ∂nnvolume := by
  rcases hφ.hbdd with ⟨C₀, hC₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩
  have : IsFiniteMeasure (X v ω) := hE.hX_fin v ω
  have hφv_int : Integrable (φ (v : ℝ)) (X v ω) :=
    Integrable.of_bound (hφ.contDiff_slice _).continuous.measurable.aestronglyMeasurable
      (max C₀ 0) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hC₀ _ x).trans (le_max_left _ _))
  have hφu_int : Integrable (φ (u : ℝ)) (X v ω) :=
    Integrable.of_bound (hφ.contDiff_slice _).continuous.measurable.aestronglyMeasurable
      (max C₀ 0) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hC₀ _ x).trans (le_max_left _ _))
  have : IsFiniteMeasure (nnvolume.restrict (Ioc u v)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hfub_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 ↦
      deriv (fun s ↦ φ s p.1) (p.2 : ℝ)) ((X v ω).prod (nnvolume.restrict (Ioc u v))) :=
    Integrable.of_bound
      ((hφ.continuous_uncurry_dt.comp
        ((NNReal.continuous_coe.comp continuous_snd).prodMk continuous_fst)).measurable
          |>.aestronglyMeasurable)
      (max Ct 0) (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact (hCt _ _).trans (le_max_left _ _))
  rw [← integral_sub hφv_int hφu_int]
  have heq : (fun x ↦ φ (v : ℝ) x - φ (u : ℝ) x) =
      fun x ↦ ∫ r in Ioc u v, deriv (fun s ↦ φ s x) (r : ℝ) ∂nnvolume := by
    ext x; exact hφ.sub_eq_integral_dt huv x
  rw [heq, integral_integral_swap hfub_int]

/-- Helper: splitting `∫ (∂_r φ + Δ φ) dX_r` over `Ioc u v` into two `nnvolume` integrals. -/
private lemma integral_dt_add_lap_eq_add (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) (u v : ℝ≥0) (ω : Ω) :
    ∫ r in Ioc u v, (∫ x, (deriv (fun s ↦ φ s x) (r : ℝ) + Δ (φ (r : ℝ)) x) ∂(X r ω)) ∂nnvolume =
      ∫ r in Ioc u v, (∫ x, deriv (fun s ↦ φ s x) (r : ℝ) ∂(X r ω)) ∂nnvolume +
        ∫ r in Ioc u v, (∫ x, Δ (φ (r : ℝ)) x ∂(X r ω)) ∂nnvolume := by
  rcases hφ.hdt with ⟨Ct, hCt⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩
  have hdtr_int : IntegrableOn (fun r : ℝ≥0 ↦ ∫ x, deriv (fun s ↦ φ s x) (r : ℝ) ∂(X r ω))
      (Ioc u v) nnvolume :=
    integrableOn_Ioc_of_continuous
      (hE.continuous_pairing_diag hφ.continuous_uncurry_dt ⟨Ct, hCt⟩ ω) u v
  have hlapr_int : IntegrableOn (fun r : ℝ≥0 ↦ ∫ x, Δ (φ (r : ℝ)) x ∂(X r ω))
      (Ioc u v) nnvolume :=
    integrableOn_Ioc_of_continuous
      (hE.continuous_pairing_diag hφ.continuous_uncurry_lap ⟨CΔ, hCΔ⟩ ω) u v
  have hpt : ∀ r : ℝ≥0,
      ∫ x, (deriv (fun s ↦ φ s x) (r : ℝ) + Δ (φ (r : ℝ)) x) ∂(X r ω) =
      (∫ x, deriv (fun s ↦ φ s x) (r : ℝ) ∂(X r ω)) + ∫ x, Δ (φ (r : ℝ)) x ∂(X r ω) := by
    intro r
    have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
    refine integral_add ?_ ?_
    · exact Integrable.of_bound
        (hφ.continuous_dt_slice (r : ℝ)).measurable.aestronglyMeasurable
        (max Ct 0) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact (hCt _ x).trans (le_max_left _ _))
    · exact Integrable.of_bound
        (hφ.continuous_lap_slice (r : ℝ)).measurable.aestronglyMeasurable
        (max CΔ 0) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact (hCΔ _ x).trans (le_max_left _ _))
  simp_rw [hpt]
  exact integral_add hdtr_int hlapr_int

/-- Exact decomposition of the increment difference between the time-dependent martingale and the
frozen-time martingale over `[u, v]`. -/
private lemma timeTestMart_sub_fixedTestMart_eq (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ)
    {u v : ℝ≥0} (huv : u ≤ v) (ω : Ω) :
    (timeTestMart X φ v ω - timeTestMart X φ u ω) -
        (fixedTestMart X (φ (u : ℝ)) v ω - fixedTestMart X (φ (u : ℝ)) u ω) =
      ∫ r in Ioc u v,
        ((∫ x, deriv (fun s ↦ φ s x) (r : ℝ) ∂(X v ω) -
            ∫ x, deriv (fun s ↦ φ s x) (r : ℝ) ∂(X r ω)) -
          (∫ x, Δ (φ (r : ℝ)) x ∂(X r ω) - ∫ x, Δ (φ (u : ℝ)) x ∂(X r ω))) ∂nnvolume := by
  rcases hφ.hdt with ⟨Ct, hCt⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩
  let f1 : ℝ≥0 → ℝ := fun r ↦ ∫ x, deriv (fun s ↦ φ s x) (r : ℝ) ∂(X v ω)
  let f2 : ℝ≥0 → ℝ := fun r ↦ ∫ x, deriv (fun s ↦ φ s x) (r : ℝ) ∂(X r ω)
  let f3 : ℝ≥0 → ℝ := fun r ↦ ∫ x, Δ (φ (r : ℝ)) x ∂(X r ω)
  let f4 : ℝ≥0 → ℝ := fun r ↦ ∫ x, Δ (φ (u : ℝ)) x ∂(X r ω)
  let ftd : ℝ≥0 → ℝ := fun r ↦
    ∫ x, (deriv (fun s ↦ φ s x) (r : ℝ) + Δ (φ (r : ℝ)) x) ∂(X r ω)
  have htd_int : IntegrableOn ftd (Ioc (0 : ℝ≥0) v) nnvolume :=
    integrableOn_Ioc_of_continuous (hE.continuous_pairing_diag hφ.continuous_uncurry_dt_add_lap
      ⟨Ct + CΔ, fun r x ↦ (abs_add_le _ _).trans (add_le_add (hCt r x) (hCΔ r x))⟩ ω) 0 v
  have hlapu_cont : Continuous f4 :=
    hE.hX_cont (Δ (φ (u : ℝ))) (hφ.continuous_lap_slice (u : ℝ)) ⟨CΔ, fun x ↦ hCΔ _ x⟩ ω
  have hlapu_int : IntegrableOn f4 (Ioc (0 : ℝ≥0) v) nnvolume :=
    integrableOn_Ioc_of_continuous hlapu_cont 0 v
  have h1_int : IntegrableOn f1 (Ioc u v) nnvolume :=
    integrableOn_Ioc_of_continuous
      (hE.continuous_pairing_fixed_measure hφ.continuous_uncurry_dt ⟨Ct, hCt⟩ v ω) u v
  have h2_int : IntegrableOn f2 (Ioc u v) nnvolume :=
    integrableOn_Ioc_of_continuous
      (hE.continuous_pairing_diag hφ.continuous_uncurry_dt ⟨Ct, hCt⟩ ω) u v
  have h3_int : IntegrableOn f3 (Ioc u v) nnvolume :=
    integrableOn_Ioc_of_continuous
      (hE.continuous_pairing_diag hφ.continuous_uncurry_lap ⟨CΔ, hCΔ⟩ ω) u v
  have h4_int : IntegrableOn f4 (Ioc u v) nnvolume :=
    integrableOn_Ioc_of_continuous hlapu_cont u v
  have hsplit_M := setIntegral_Ioc_sub_eq_Ioc huv htd_int
  have hsplit_N := setIntegral_Ioc_sub_eq_Ioc huv hlapu_int
  have hsub_slice : ∫ x, φ (v : ℝ) x ∂(X v ω) - ∫ x, φ (u : ℝ) x ∂(X v ω) =
      ∫ r in Ioc u v, f1 r ∂nnvolume :=
    integral_sub_slice_eq_double_dt hE hφ huv ω
  have hadd_td : ∫ r in Ioc u v, ftd r ∂nnvolume =
      (∫ r in Ioc u v, f2 r ∂nnvolume) + ∫ r in Ioc u v, f3 r ∂nnvolume :=
    integral_dt_add_lap_eq_add hE hφ u v ω
  have h12 : IntegrableOn (fun r ↦ f1 r - f2 r) (Ioc u v) nnvolume := h1_int.sub h2_int
  have h34 : IntegrableOn (fun r ↦ f3 r - f4 r) (Ioc u v) nnvolume := h3_int.sub h4_int
  have hrhs : ∫ r in Ioc u v, ((f1 r - f2 r) - (f3 r - f4 r)) ∂nnvolume =
      ((∫ r in Ioc u v, f1 r ∂nnvolume) - (∫ r in Ioc u v, f2 r ∂nnvolume)) -
      ((∫ r in Ioc u v, f3 r ∂nnvolume) - (∫ r in Ioc u v, f4 r ∂nnvolume)) := by
    rw [integral_sub h12 h34, integral_sub h1_int h2_int, integral_sub h3_int h4_int]
  change (timeTestMart X φ v ω - timeTestMart X φ u ω) -
      (fixedTestMart X (φ (u : ℝ)) v ω - fixedTestMart X (φ (u : ℝ)) u ω) =
    ∫ r in Ioc u v, ((f1 r - f2 r) - (f3 r - f4 r)) ∂nnvolume
  rw [hrhs]
  set pvv := ∫ x, φ (v : ℝ) x ∂(X v ω)
  set puu := ∫ x, φ (u : ℝ) x ∂(X u ω)
  set p00 := ∫ x, φ 0 x ∂(X 0 ω)
  set puv := ∫ x, φ (u : ℝ) x ∂(X v ω)
  set pu0 := ∫ x, φ (u : ℝ) x ∂(X 0 ω)
  set Iv := ∫ r in Ioc (0 : ℝ≥0) v, ftd r ∂nnvolume
  set Iu := ∫ r in Ioc (0 : ℝ≥0) u, ftd r ∂nnvolume
  set Iuv := ∫ r in Ioc u v, ftd r ∂nnvolume
  set Jv := ∫ r in Ioc (0 : ℝ≥0) v, f4 r ∂nnvolume
  set Ju := ∫ r in Ioc (0 : ℝ≥0) u, f4 r ∂nnvolume
  set Juv := ∫ r in Ioc u v, f4 r ∂nnvolume
  set K1 := ∫ r in Ioc u v, f1 r ∂nnvolume
  set K2 := ∫ r in Ioc u v, f2 r ∂nnvolume
  set K3 := ∫ r in Ioc u v, f3 r ∂nnvolume
  have hMv : timeTestMart X φ v ω = pvv - p00 - Iv := rfl
  have hMu : timeTestMart X φ u ω = puu - p00 - Iu := rfl
  have hNv : fixedTestMart X (φ (u : ℝ)) v ω = puv - pu0 - Jv := rfl
  have hNu : fixedTestMart X (φ (u : ℝ)) u ω = puu - pu0 - Ju := rfl
  rw [hMv, hMu, hNv, hNu]
  linarith [hsplit_M, hsplit_N, hsub_slice, hadd_td]

/-- Uniform pointwise estimate on `|(ΔM) - (ΔN)|` over `[u, v] ⊆ [0, t]`. -/
private lemma abs_timeTestMart_sub_fixedTestMart_le (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ)
    {Ct CΔ : ℝ} (hCt : ∀ r x, |deriv (fun s ↦ φ s x) r| ≤ Ct) (hCt0 : 0 ≤ Ct)
    (hCΔ : ∀ r x, |Δ (φ r) x| ≤ CΔ) (hCΔ0 : 0 ≤ CΔ)
    {u v t : ℝ≥0} (huv : u ≤ v) (hvt : v ≤ t) (ω : Ω) :
    |(timeTestMart X φ v ω - timeTestMart X φ u ω) -
        (fixedTestMart X (φ (u : ℝ)) v ω - fixedTestMart X (φ (u : ℝ)) u ω)| ≤
      2 * (Ct + CΔ) * ((v : ℝ) - (u : ℝ)) * supMass X t ω := by
  rw [timeTestMart_sub_fixedTestMart_eq hE hφ huv ω]
  let f1 : ℝ≥0 → ℝ := fun r ↦ ∫ x, deriv (fun s ↦ φ s x) (r : ℝ) ∂(X v ω)
  let f2 : ℝ≥0 → ℝ := fun r ↦ ∫ x, deriv (fun s ↦ φ s x) (r : ℝ) ∂(X r ω)
  let f3 : ℝ≥0 → ℝ := fun r ↦ ∫ x, Δ (φ (r : ℝ)) x ∂(X r ω)
  let f4 : ℝ≥0 → ℝ := fun r ↦ ∫ x, Δ (φ (u : ℝ)) x ∂(X r ω)
  have h1_int : IntegrableOn f1 (Ioc u v) nnvolume :=
    integrableOn_Ioc_of_continuous
      (hE.continuous_pairing_fixed_measure hφ.continuous_uncurry_dt ⟨Ct, hCt⟩ v ω) u v
  have h2_int : IntegrableOn f2 (Ioc u v) nnvolume :=
    integrableOn_Ioc_of_continuous
      (hE.continuous_pairing_diag hφ.continuous_uncurry_dt ⟨Ct, hCt⟩ ω) u v
  have h3_int : IntegrableOn f3 (Ioc u v) nnvolume :=
    integrableOn_Ioc_of_continuous
      (hE.continuous_pairing_diag hφ.continuous_uncurry_lap ⟨CΔ, hCΔ⟩ ω) u v
  have h4_int : IntegrableOn f4 (Ioc u v) nnvolume :=
    integrableOn_Ioc_of_continuous
      (hE.hX_cont (Δ (φ (u : ℝ))) (hφ.continuous_lap_slice (u : ℝ)) ⟨CΔ, fun x ↦ hCΔ _ x⟩ ω) u v
  have hint : IntegrableOn (fun r ↦ (f1 r - f2 r) - (f3 r - f4 r)) (Ioc u v) nnvolume :=
    (h1_int.sub h2_int).sub (h3_int.sub h4_int)
  change |∫ r in Ioc u v, ((f1 r - f2 r) - (f3 r - f4 r)) ∂nnvolume| ≤ _
  calc |∫ r in Ioc u v, ((f1 r - f2 r) - (f3 r - f4 r)) ∂nnvolume|
      ≤ ∫ r in Ioc u v, |(f1 r - f2 r) - (f3 r - f4 r)| ∂nnvolume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc u v, (2 * (Ct + CΔ) * supMass X t ω) ∂nnvolume := by
        refine setIntegral_mono_on hint.abs
          (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc fun r hr ↦ ?_
        have : IsFiniteMeasure (X v ω) := hE.hX_fin v ω
        have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
        have hrt : r ≤ t := hr.2.trans hvt
        have hmdt : Measurable (fun x ↦ deriv (fun s ↦ φ s x) (r : ℝ)) :=
          (hφ.continuous_dt_slice (r : ℝ)).measurable
        have hmlr : Measurable (fun x ↦ Δ (φ (r : ℝ)) x) :=
          (hφ.continuous_lap_slice (r : ℝ)).measurable
        have hmlu : Measurable (fun x ↦ Δ (φ (u : ℝ)) x) :=
          (hφ.continuous_lap_slice (u : ℝ)).measurable
        have b1 : |f1 r| ≤ Ct * supMass X t ω :=
          (abs_integral_le_mul_totalMass hmdt (fun x ↦ hCt _ x)).trans
            (mul_le_mul_of_nonneg_left (hE.le_supMass hvt ω) hCt0)
        have b2 : |f2 r| ≤ Ct * supMass X t ω :=
          (abs_integral_le_mul_totalMass hmdt (fun x ↦ hCt _ x)).trans
            (mul_le_mul_of_nonneg_left (hE.le_supMass hrt ω) hCt0)
        have b3 : |f3 r| ≤ CΔ * supMass X t ω :=
          (abs_integral_le_mul_totalMass hmlr (fun x ↦ hCΔ _ x)).trans
            (mul_le_mul_of_nonneg_left (hE.le_supMass hrt ω) hCΔ0)
        have b4 : |f4 r| ≤ CΔ * supMass X t ω :=
          (abs_integral_le_mul_totalMass hmlu (fun x ↦ hCΔ _ x)).trans
            (mul_le_mul_of_nonneg_left (hE.le_supMass hrt ω) hCΔ0)
        calc |(f1 r - f2 r) - (f3 r - f4 r)|
            ≤ |f1 r - f2 r| + |f3 r - f4 r| := abs_sub _ _
          _ ≤ (|f1 r| + |f2 r|) + (|f3 r| + |f4 r|) := add_le_add (abs_sub _ _) (abs_sub _ _)
          _ ≤ (Ct * supMass X t ω + Ct * supMass X t ω) +
              (CΔ * supMass X t ω + CΔ * supMass X t ω) :=
            add_le_add (add_le_add b1 b2) (add_le_add b3 b4)
          _ = 2 * (Ct + CΔ) * supMass X t ω := by ring
    _ = 2 * (Ct + CΔ) * ((v : ℝ) - (u : ℝ)) * supMass X t ω := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, TauCeti.nnvolume_Ioc,
          ENNReal.coe_toReal, NNReal.coe_sub huv]
        ring

/-- Pathwise convergence to `0` of the summed remainder along `uniformGrid s t n`. -/
private lemma tendsto_sum_remainder_zero (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ)
    {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
            timeTestMart X φ (uniformGrid s t n k) ω) -
          (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
            fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω)))
      atTop (𝓝 0) := by
  by_cases hst_eq : s = t
  · subst hst_eq
    have h0 : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
        ((timeTestMart X φ (uniformGrid s s n (k + 1)) ω -
            timeTestMart X φ (uniformGrid s s n k) ω) -
          (fixedTestMart X (φ (uniformGrid s s n k : ℝ)) (uniformGrid s s n (k + 1)) ω -
            fixedTestMart X (φ (uniformGrid s s n k : ℝ)) (uniformGrid s s n k) ω)) = 0 := by
      intro n
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hgk : uniformGrid s s n k = s := by simp [uniformGrid]
      have hgk1 : uniformGrid s s n (k + 1) = s := by simp [uniformGrid]
      rw [hgk, hgk1]; ring
    simp_rw [h0]; exact tendsto_const_nhds
  have hst_lt : s < t := lt_of_le_of_ne hst hst_eq
  have hts_pos : (0 : ℝ) < (t : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst_lt)
  let Fdt : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦ ∫ x, deriv (fun r ↦ φ r x) (p.1 : ℝ) ∂(X p.2 ω)
  let Flap : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦ ∫ x, Δ (φ (p.1 : ℝ)) x ∂(X p.2 ω)
  have hFdt_cont : Continuous Fdt :=
    continuous_integral_time_dep (fun r ↦ hE.hX_fin r ω)
      (fun f hf hfb ↦ hE.hX_cont f hf hfb ω) hφ.continuous_uncurry_dt hφ.hdt
  have hFlap_cont : Continuous Flap :=
    continuous_integral_time_dep (fun r ↦ hE.hX_fin r ω)
      (fun f hf hfb ↦ hE.hX_cont f hf hfb ω) hφ.continuous_uncurry_lap hφ.hlap
  have hK : IsCompact (Icc s t ×ˢ Icc s t) := isCompact_Icc.prod isCompact_Icc
  have hUdt := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hFdt_cont.continuousOn)
  have hUlap := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hFlap_cont.continuousOn)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (4 * ((t : ℝ) - (s : ℝ)))
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hUdt η hη
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := hUlap η hη
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨N, hN⟩ := exists_nat_gt (((t : ℝ) - (s : ℝ)) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hstep_lt : ((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1) < δ := by
    have h1 : ((t : ℝ) - (s : ℝ)) / δ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (div_lt_iff₀ (by positivity)).mpr (by
      have := (div_lt_iff₀ hδ).mp h1; linarith)
  rw [Real.dist_eq, sub_zero]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      |(timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
          timeTestMart X φ (uniformGrid s t n k) ω) -
        (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
          fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω)| ≤
      2 * η * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) := by
    intro k hk
    have hk_le : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    let u := uniformGrid s t n k
    let v := uniformGrid s t n (k + 1)
    have huv : u ≤ v := uniformGrid_mono s t n (Nat.le_succ k)
    have hvu : (v : ℝ) - (u : ℝ) = ((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1) := by
      have hsub := congrArg NNReal.toReal (uniformGrid_sub (a := s) (b := t) n k)
      rw [NNReal.coe_sub huv, NNReal.coe_div, NNReal.coe_sub hst] at hsub
      simpa [u, v] using hsub
    rw [timeTestMart_sub_fixedTestMart_eq hE hφ huv ω]
    have hF_int : IntegrableOn (fun r : ℝ≥0 ↦ (Fdt (r, v) - Fdt (r, r)) -
        (Flap (r, r) - Flap (u, r))) (Ioc u v) nnvolume := by
      have hc1 : Continuous (fun r : ℝ≥0 ↦ Fdt (r, v)) :=
        hFdt_cont.comp (continuous_id.prodMk (continuous_const (y := v)))
      have hc2 : Continuous (fun r : ℝ≥0 ↦ Fdt (r, r)) :=
        hFdt_cont.comp (continuous_id.prodMk continuous_id)
      have hc3 : Continuous (fun r : ℝ≥0 ↦ Flap (r, r)) :=
        hFlap_cont.comp (continuous_id.prodMk continuous_id)
      have hc4 : Continuous (fun r : ℝ≥0 ↦ Flap (u, r)) :=
        hFlap_cont.comp ((continuous_const (y := u)).prodMk continuous_id)
      exact integrableOn_Ioc_of_continuous ((hc1.sub hc2).sub (hc3.sub hc4)) u v
    calc |∫ r in Ioc u v, ((Fdt (r, v) - Fdt (r, r)) - (Flap (r, r) - Flap (u, r))) ∂nnvolume|
        ≤ ∫ r in Ioc u v, |(Fdt (r, v) - Fdt (r, r)) - (Flap (r, r) - Flap (u, r))| ∂nnvolume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc u v, (2 * η) ∂nnvolume := by
          refine setIntegral_mono_on hF_int.abs
            (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; simp))
            measurableSet_Ioc fun r hr ↦ ?_
          have hu_mem : u ∈ Icc s t := uniformGrid_mem_Icc hst n (Nat.le_of_succ_le hk_le)
          have hv_mem : v ∈ Icc s t := uniformGrid_mem_Icc hst n hk_le
          have hr_mem : r ∈ Icc s t := ⟨hu_mem.1.trans hr.1.le, hr.2.trans hv_mem.2⟩
          have hd1 : dist (r, v) (r, r) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            have hvr : dist v r = (v : ℝ) - (r : ℝ) := by
              change |(v : ℝ) - (r : ℝ)| = (v : ℝ) - (r : ℝ)
              exact abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2))
            rw [hvr]
            have hur : (u : ℝ) ≤ (r : ℝ) := NNReal.coe_le_coe.mpr hr.1.le
            linarith [min_le_left δ₁ δ₂]
          have hd2 : dist (r, r) (u, r) < δ₂ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            have hru : dist r u = (r : ℝ) - (u : ℝ) := by
              change |(r : ℝ) - (u : ℝ)| = (r : ℝ) - (u : ℝ)
              exact abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.1.le))
            rw [hru]
            have hrv : (r : ℝ) ≤ (v : ℝ) := NNReal.coe_le_coe.mpr hr.2
            linarith [min_le_right δ₁ δ₂]
          have h1 := hδ₁_spec (r, v) ⟨hr_mem, hv_mem⟩ (r, r) ⟨hr_mem, hr_mem⟩ hd1
          have h2 := hδ₂_spec (r, r) ⟨hr_mem, hr_mem⟩ (u, r) ⟨hu_mem, hr_mem⟩ hd2
          rw [Real.dist_eq] at h1 h2
          linarith [abs_sub (Fdt (r, v) - Fdt (r, r)) (Flap (r, r) - Flap (u, r))]
      _ = 2 * η * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, TauCeti.nnvolume_Ioc,
            ENNReal.coe_toReal, NNReal.coe_sub huv, hvu, mul_comm]
  calc |∑ k ∈ Finset.range (n + 1),
          ((timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
              timeTestMart X φ (uniformGrid s t n k) ω) -
            (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
              fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω))|
      ≤ ∑ k ∈ Finset.range (n + 1),
          |(timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
              timeTestMart X φ (uniformGrid s t n k) ω) -
            (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
              fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (n + 1), (2 * η * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1))) :=
        Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hcast]; dsimp [η]; field_simp; ring
    _ < ε := half_lt_self hε

/-- Martingale property of `timeTestMart X φ` for every `SpaceTimeC12 φ`. -/
theorem SuperprocessEnv.martingale_timeTestMart (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) :
    Martingale (timeTestMart X φ) ℱ P := by
  have : IsProbabilityMeasure P := hE.hP_prob
  rcases hφ.hbdd with ⟨C₀, hC₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩
  rcases hφ.hgrad with ⟨Cg₁, hCg₁⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩
  let Ct' : ℝ := max Ct 0
  let CΔ' : ℝ := max CΔ 0
  have hCt' : ∀ r x, |deriv (fun s ↦ φ s x) r| ≤ Ct' :=
    fun r x ↦ (hCt r x).trans (le_max_left _ _)
  have hCΔ' : ∀ r x, |Δ (φ r) x| ≤ CΔ' := fun r x ↦ (hCΔ r x).trans (le_max_left _ _)
  rw [(hE.stronglyAdapted_timeTestMart hφ).martingale_iff_setIntegral_eq
    (fun t ↦ (hE.memLp_timeTestMart hφ t).integrable one_le_two)]
  intro s t hst A hA
  let R : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1),
    ((timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
        timeTestMart X φ (uniformGrid s t n k) ω) -
      (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
        fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω))
  have hMP_slice : ∀ r : ℝ,
      Martingale (fixedTestMart X (φ r)) ℱ P := fun r ↦
    (hE.hMP (φ r) (hφ.contDiff_slice r) ⟨C₀, fun x ↦ hC₀ r x⟩
      ⟨Cg₁, fun x ↦ hCg₁ r x⟩ ⟨CΔ, fun x ↦ hCΔ r x⟩).1
  have hR_int_eq : ∀ n : ℕ, ∫ ω in A, R n ω ∂P =
      ∫ ω in A, timeTestMart X φ t ω ∂P - ∫ ω in A, timeTestMart X φ s ω ∂P := by
    intro n
    have hterm_int : ∀ k ∈ Finset.range (n + 1),
        IntegrableOn (fun ω ↦
          (timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
              timeTestMart X φ (uniformGrid s t n k) ω) -
            (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
              fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω)) A P := by
      intro k _
      exact (((hE.memLp_timeTestMart hφ _).integrable one_le_two).sub
        ((hE.memLp_timeTestMart hφ _).integrable one_le_two)).sub
        (((hMP_slice _).integrable _).sub ((hMP_slice _).integrable _)) |>.integrableOn
    have hsum_int : ∫ ω in A, R n ω ∂P = ∑ k ∈ Finset.range (n + 1),
        (∫ ω in A, timeTestMart X φ (uniformGrid s t n (k + 1)) ω ∂P -
          ∫ ω in A, timeTestMart X φ (uniformGrid s t n k) ω ∂P) := by
      dsimp only [R]
      rw [integral_finsetSum _ hterm_int]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hM1 := ((hE.memLp_timeTestMart hφ (uniformGrid s t n (k + 1))).integrable
        one_le_two).integrableOn (s := A)
      have hM0 := ((hE.memLp_timeTestMart hφ (uniformGrid s t n k)).integrable
        one_le_two).integrableOn (s := A)
      have hN1 := ((hMP_slice (uniformGrid s t n k : ℝ)).integrable
        (uniformGrid s t n (k + 1))).integrableOn (s := A)
      have hN0 := ((hMP_slice (uniformGrid s t n k : ℝ)).integrable
        (uniformGrid s t n k)).integrableOn (s := A)
      have hsk : s ≤ uniformGrid s t n k := by
        simpa [uniformGrid_zero] using uniformGrid_mono s t n (Nat.zero_le k)
      have hN_eq : ∫ ω in A, fixedTestMart X (φ (uniformGrid s t n k : ℝ))
            (uniformGrid s t n k) ω ∂P =
          ∫ ω in A, fixedTestMart X (φ (uniformGrid s t n k : ℝ))
            (uniformGrid s t n (k + 1)) ω ∂P :=
        (hMP_slice _).setIntegral_eq (uniformGrid_mono s t n (Nat.le_succ k)) (ℱ.mono hsk A hA)
      have hM10 : IntegrableOn (fun ω ↦
          timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
            timeTestMart X φ (uniformGrid s t n k) ω) A P := hM1.sub hM0
      have hN10 : IntegrableOn (fun ω ↦
          fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
            fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) A P :=
        hN1.sub hN0
      rw [integral_sub hM10 hN10, integral_sub hM1 hM0,
        integral_sub hN1 hN0, hN_eq, sub_self, sub_zero]
    rw [hsum_int,
      Finset.sum_range_sub (fun k ↦ ∫ ω in A, timeTestMart X φ (uniformGrid s t n k) ω ∂P) (n + 1),
      uniformGrid_zero, uniformGrid_end hst]
  have hR_tendsto : Tendsto (fun n ↦ ∫ ω in A, R n ω ∂P) atTop (𝓝 0) := by
    have hR_aesm : ∀ n, AEStronglyMeasurable (R n) (P.restrict A) := fun n ↦
      Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ by
        let tk := uniformGrid s t n k
        let tk1 := uniformGrid s t n (k + 1)
        have h1 : StronglyMeasurable (timeTestMart X φ tk1) :=
          (hE.stronglyAdapted_timeTestMart hφ tk1).mono (ℱ.le tk1)
        have h2 : StronglyMeasurable (timeTestMart X φ tk) :=
          (hE.stronglyAdapted_timeTestMart hφ tk).mono (ℱ.le tk)
        have h3 : StronglyMeasurable (fixedTestMart X (φ (tk : ℝ)) tk1) :=
          ((hMP_slice (tk : ℝ)).stronglyAdapted tk1).mono (ℱ.le tk1)
        have h4 : StronglyMeasurable (fixedTestMart X (φ (tk : ℝ)) tk) :=
          ((hMP_slice (tk : ℝ)).stronglyAdapted tk).mono (ℱ.le tk)
        exact ((h1.sub h2).sub (h3.sub h4)).aestronglyMeasurable
    have hbound : ∀ n, ∀ᵐ ω ∂(P.restrict A),
        ‖R n ω‖ ≤ 2 * (Ct' + CΔ') * ((t : ℝ) - (s : ℝ)) * supMass X t ω := fun n ↦
      Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        calc |R n ω|
            ≤ ∑ k ∈ Finset.range (n + 1),
                |(timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
                    timeTestMart X φ (uniformGrid s t n k) ω) -
                  (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
                    fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range (n + 1),
                (2 * (Ct' + CΔ') * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) * supMass X t ω) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_le : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
              have huv : uniformGrid s t n k ≤ uniformGrid s t n (k + 1) :=
                uniformGrid_mono s t n (Nat.le_succ k)
              have hvt : uniformGrid s t n (k + 1) ≤ t := uniformGrid_le hst n hk_le
              have hvu : (uniformGrid s t n (k + 1) : ℝ) - (uniformGrid s t n k : ℝ) =
                  ((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1) := by
                have hsub := congrArg NNReal.toReal (uniformGrid_sub (a := s) (b := t) n k)
                rw [NNReal.coe_sub huv, NNReal.coe_div, NNReal.coe_sub hst] at hsub
                simpa using hsub
              simpa only [hvu] using abs_timeTestMart_sub_fixedTestMart_le hE hφ
                hCt' (le_max_right _ _) hCΔ' (le_max_right _ _) huv hvt ω
          _ = 2 * (Ct' + CΔ') * ((t : ℝ) - (s : ℝ)) * supMass X t ω := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
              rw [hcast]; field_simp
    have hdom_int : Integrable (fun ω ↦ 2 * (Ct' + CΔ') * ((t : ℝ) - (s : ℝ)) * supMass X t ω)
        (P.restrict A) :=
      ((hE.integrable_supMass t).const_mul _).integrableOn
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun ω ↦ 2 * (Ct' + CΔ') * ((t : ℝ) - (s : ℝ)) * supMass X t ω)
      hR_aesm hdom_int hbound (Eventually.of_forall fun ω ↦ tendsto_sum_remainder_zero hE hφ hst ω)
  have hconst : Tendsto (fun _ : ℕ ↦
      ∫ ω in A, timeTestMart X φ t ω ∂P - ∫ ω in A, timeTestMart X φ s ω ∂P) atTop (𝓝 0) := by
    simpa only [hR_int_eq] using hR_tendsto
  have hzero : ∫ ω in A, timeTestMart X φ t ω ∂P - ∫ ω in A, timeTestMart X φ s ω ∂P = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  linarith

/-- Pointwise quadratic-variation integrand difference at a single time `r ∈ Ioc u v`. -/
private lemma abs_quadVar_integrand_sub_le (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ)
    {Cg C₀ Ct : ℝ} (hCg : ∀ p, |g p| ≤ Cg) (hCg0 : 0 ≤ Cg)
    (hC₀ : ∀ r x, |φ r x| ≤ C₀) (hC₀0 : 0 ≤ C₀)
    (hCt : ∀ r x, |deriv (fun s ↦ φ s x) r| ≤ Ct) (hCt0 : 0 ≤ Ct)
    {u r v t : ℝ≥0} (hur : u ≤ r) (hrv : r ≤ v) (hvt : v ≤ t) (ω : Ω) :
    |((∫ x, (φ (u : ℝ) x) ^ 2 ∂(X r ω)) +
          ∫ x, (∫ y, g (x, y) * φ (u : ℝ) x * φ (u : ℝ) y ∂(X r ω)) ∂(X r ω)) -
        ((∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω)) +
          ∫ x, (∫ y, g (x, y) * φ (r : ℝ) x * φ (r : ℝ) y ∂(X r ω)) ∂(X r ω))| ≤
      2 * C₀ * Ct * ((v : ℝ) - (u : ℝ)) * (supMass X t ω + Cg * (supMass X t ω) ^ 2) := by
  have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
  have huv : u ≤ v := hur.trans hrv
  have hrt : r ≤ t := hrv.trans hvt
  have hvu_nn : 0 ≤ (v : ℝ) - (u : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv)
  have hlip : ∀ x, |φ (u : ℝ) x - φ (r : ℝ) x| ≤ Ct * ((v : ℝ) - (u : ℝ)) := fun x ↦ by
    rw [abs_sub_comm]
    exact (hφ.abs_sub_le_dt hCt hur x).trans
      (mul_le_mul_of_nonneg_left (by linarith [NNReal.coe_le_coe.mpr hrv]) hCt0)
  have hmu : Measurable (φ (u : ℝ)) := (hφ.contDiff_slice _).continuous.measurable
  have hmr : Measurable (φ (r : ℝ)) := (hφ.contDiff_slice _).continuous.measurable
  have hsq_diff : |∫ x, (φ (u : ℝ) x) ^ 2 ∂(X r ω) - ∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω)| ≤
      2 * C₀ * Ct * ((v : ℝ) - (u : ℝ)) * supMass X t ω := by
    have hint_u : Integrable (fun x ↦ (φ (u : ℝ) x) ^ 2) (X r ω) :=
      Integrable.of_bound (hmu.pow_const 2).aestronglyMeasurable (C₀ ^ 2)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hC₀ _ x) 2)
    have hint_r : Integrable (fun x ↦ (φ (r : ℝ) x) ^ 2) (X r ω) :=
      Integrable.of_bound (hmr.pow_const 2).aestronglyMeasurable (C₀ ^ 2)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hC₀ _ x) 2)
    rw [← integral_sub hint_u hint_r]
    refine (abs_integral_le_mul_totalMass ((hmu.pow_const 2).sub (hmr.pow_const 2))
      (fun x ↦ ?_)).trans
      (mul_le_mul_of_nonneg_left (hE.le_supMass hrt ω) (by positivity))
    dsimp only [Pi.sub_apply]
    have hfac : (φ (u : ℝ) x) ^ 2 - (φ (r : ℝ) x) ^ 2 =
        (φ (u : ℝ) x - φ (r : ℝ) x) * (φ (u : ℝ) x + φ (r : ℝ) x) := by ring
    rw [hfac, abs_mul]
    have hsum : |φ (u : ℝ) x + φ (r : ℝ) x| ≤ 2 * C₀ := by
      have htri := abs_add_le (φ (u : ℝ) x) (φ (r : ℝ) x)
      linarith [hC₀ (u : ℝ) x, hC₀ (r : ℝ) x]
    calc |φ (u : ℝ) x - φ (r : ℝ) x| * |φ (u : ℝ) x + φ (r : ℝ) x|
        ≤ (Ct * ((v : ℝ) - (u : ℝ))) * (2 * C₀) :=
          mul_le_mul (hlip x) hsum (abs_nonneg _) (mul_nonneg hCt0 hvu_nn)
      _ = 2 * C₀ * Ct * ((v : ℝ) - (u : ℝ)) := by ring
  have hdbl_diff :
      |(∫ x, (∫ y, g (x, y) * φ (u : ℝ) x * φ (u : ℝ) y ∂(X r ω)) ∂(X r ω)) -
        (∫ x, (∫ y, g (x, y) * φ (r : ℝ) x * φ (r : ℝ) y ∂(X r ω)) ∂(X r ω))| ≤
      2 * C₀ * Ct * ((v : ℝ) - (u : ℝ)) * (Cg * (supMass X t ω) ^ 2) := by
    have hint_p1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g p * φ (u : ℝ) p.1 * φ (u : ℝ) p.2) ((X r ω).prod (X r ω)) :=
      Integrable.of_bound
        (((hE.hg_cont.measurable.mul (hmu.comp measurable_fst)).mul
          (hmu.comp measurable_snd)).aestronglyMeasurable) (Cg * C₀ * C₀)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hCg p) (hC₀ _ p.1) (abs_nonneg _) hCg0)
            (hC₀ _ p.2) (abs_nonneg _) (mul_nonneg hCg0 hC₀0))
    have hint_p2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g p * φ (r : ℝ) p.1 * φ (r : ℝ) p.2) ((X r ω).prod (X r ω)) :=
      Integrable.of_bound
        (((hE.hg_cont.measurable.mul (hmr.comp measurable_fst)).mul
          (hmr.comp measurable_snd)).aestronglyMeasurable) (Cg * C₀ * C₀)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hCg p) (hC₀ _ p.1) (abs_nonneg _) hCg0)
            (hC₀ _ p.2) (abs_nonneg _) (mul_nonneg hCg0 hC₀0))
    rw [← integral_prod _ hint_p1, ← integral_prod _ hint_p2, ← integral_sub hint_p1 hint_p2]
    calc |∫ p, (g p * φ (u : ℝ) p.1 * φ (u : ℝ) p.2 -
            g p * φ (r : ℝ) p.1 * φ (r : ℝ) p.2) ∂((X r ω).prod (X r ω))|
        ≤ ∫ p, |g p * φ (u : ℝ) p.1 * φ (u : ℝ) p.2 -
            g p * φ (r : ℝ) p.1 * φ (r : ℝ) p.2| ∂((X r ω).prod (X r ω)) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, (2 * Cg * C₀ * Ct * ((v : ℝ) - (u : ℝ))) ∂((X r ω).prod (X r ω)) := by
          refine integral_mono (hint_p1.sub hint_p2).abs (integrable_const _) fun p ↦ ?_
          have hfac : g p * φ (u : ℝ) p.1 * φ (u : ℝ) p.2 -
              g p * φ (r : ℝ) p.1 * φ (r : ℝ) p.2 =
              g p * ((φ (u : ℝ) p.1 - φ (r : ℝ) p.1) * φ (u : ℝ) p.2 +
                φ (r : ℝ) p.1 * (φ (u : ℝ) p.2 - φ (r : ℝ) p.2)) := by ring
          rw [hfac, abs_mul]
          have h1 : |(φ (u : ℝ) p.1 - φ (r : ℝ) p.1) * φ (u : ℝ) p.2| ≤
              Ct * ((v : ℝ) - (u : ℝ)) * C₀ := by
            rw [abs_mul]
            exact mul_le_mul (hlip p.1) (hC₀ _ p.2) (abs_nonneg _) (mul_nonneg hCt0 hvu_nn)
          have h2 : |φ (r : ℝ) p.1 * (φ (u : ℝ) p.2 - φ (r : ℝ) p.2)| ≤
              C₀ * (Ct * ((v : ℝ) - (u : ℝ))) := by
            rw [abs_mul]
            exact mul_le_mul (hC₀ _ p.1) (hlip p.2) (abs_nonneg _) hC₀0
          have hsum_le : |(φ (u : ℝ) p.1 - φ (r : ℝ) p.1) * φ (u : ℝ) p.2 +
              φ (r : ℝ) p.1 * (φ (u : ℝ) p.2 - φ (r : ℝ) p.2)| ≤
              2 * C₀ * Ct * ((v : ℝ) - (u : ℝ)) := by
            linarith [abs_add_le ((φ (u : ℝ) p.1 - φ (r : ℝ) p.1) * φ (u : ℝ) p.2)
              (φ (r : ℝ) p.1 * (φ (u : ℝ) p.2 - φ (r : ℝ) p.2))]
          calc |g p| * |(φ (u : ℝ) p.1 - φ (r : ℝ) p.1) * φ (u : ℝ) p.2 +
                  φ (r : ℝ) p.1 * (φ (u : ℝ) p.2 - φ (r : ℝ) p.2)|
              ≤ Cg * (2 * C₀ * Ct * ((v : ℝ) - (u : ℝ))) :=
                mul_le_mul (hCg p) hsum_le (abs_nonneg _) hCg0
            _ = 2 * Cg * C₀ * Ct * ((v : ℝ) - (u : ℝ)) := by ring
      _ = 2 * Cg * C₀ * Ct * ((v : ℝ) - (u : ℝ)) * (totalMass X r ω) ^ 2 := by
          rw [integral_const, smul_eq_mul, mul_comm, measureReal_def,
            ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
            sq, totalMass_def]
      _ ≤ 2 * C₀ * Ct * ((v : ℝ) - (u : ℝ)) * (Cg * (supMass X t ω) ^ 2) := by
          have hsq_le : (totalMass X r ω) ^ 2 ≤ (supMass X t ω) ^ 2 :=
            pow_le_pow_left₀ measureReal_nonneg (hE.le_supMass hrt ω) 2
          have hmul := mul_le_mul_of_nonneg_left hsq_le
            (show 0 ≤ 2 * Cg * C₀ * Ct * ((v : ℝ) - (u : ℝ)) by positivity)
          linarith
  have hrearr : ((∫ x, (φ (u : ℝ) x) ^ 2 ∂(X r ω)) +
        ∫ x, (∫ y, g (x, y) * φ (u : ℝ) x * φ (u : ℝ) y ∂(X r ω)) ∂(X r ω)) -
      ((∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω)) +
        ∫ x, (∫ y, g (x, y) * φ (r : ℝ) x * φ (r : ℝ) y ∂(X r ω)) ∂(X r ω)) =
      (∫ x, (φ (u : ℝ) x) ^ 2 ∂(X r ω) - ∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω)) +
      ((∫ x, (∫ y, g (x, y) * φ (u : ℝ) x * φ (u : ℝ) y ∂(X r ω)) ∂(X r ω)) -
        (∫ x, (∫ y, g (x, y) * φ (r : ℝ) x * φ (r : ℝ) y ∂(X r ω)) ∂(X r ω))) := by ring
  rw [hrearr]
  have htri := abs_add_le
    (∫ x, (φ (u : ℝ) x) ^ 2 ∂(X r ω) - ∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω))
    ((∫ x, (∫ y, g (x, y) * φ (u : ℝ) x * φ (u : ℝ) y ∂(X r ω)) ∂(X r ω)) -
      (∫ x, (∫ y, g (x, y) * φ (r : ℝ) x * φ (r : ℝ) y ∂(X r ω)) ∂(X r ω)))
  linarith

/-- Pointwise quadratic-variation comparison between `fixedQuadVar (φ u)` and `timeQuadVar φ`
on a subinterval `Ioc u v ⊆ Ioc 0 t`. -/
private lemma abs_fixedQuadVar_sub_timeQuadVar_le (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ)
    {Cg C₀ Ct : ℝ} (hCg : ∀ p, |g p| ≤ Cg) (hCg0 : 0 ≤ Cg)
    (hC₀ : ∀ r x, |φ r x| ≤ C₀) (hC₀0 : 0 ≤ C₀)
    (hCt : ∀ r x, |deriv (fun s ↦ φ s x) r| ≤ Ct) (hCt0 : 0 ≤ Ct)
    {u v t : ℝ≥0} (huv : u ≤ v) (hvt : v ≤ t) (ω : Ω) :
    |(fixedQuadVar g X (φ (u : ℝ)) v ω - fixedQuadVar g X (φ (u : ℝ)) u ω) -
        (timeQuadVar g X φ v ω - timeQuadVar g X φ u ω)| ≤
      2 * C₀ * Ct * ((v : ℝ) - (u : ℝ)) ^ 2 *
        (supMass X t ω + Cg * (supMass X t ω) ^ 2) := by
  have hfu_int : IntegrableOn (fun r : ℝ≥0 ↦ (∫ x, (φ (u : ℝ) x) ^ 2 ∂(X r ω)) +
      ∫ x, (∫ y, g (x, y) * φ (u : ℝ) x * φ (u : ℝ) y ∂(X r ω)) ∂(X r ω))
      (Ioc (0 : ℝ≥0) v) nnvolume :=
    integrableOn_Ioc_of_continuous
      (hE.continuous_quadVar_fixed (hφ.contDiff_slice _).continuous ⟨C₀, fun x ↦ hC₀ _ x⟩ ω) 0 v
  have htd_int : IntegrableOn (fun r : ℝ≥0 ↦ (∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω)) +
      ∫ x, (∫ y, g (x, y) * φ (r : ℝ) x * φ (r : ℝ) y ∂(X r ω)) ∂(X r ω))
      (Ioc (0 : ℝ≥0) v) nnvolume :=
    ((hE.continuousOn_quadVar_time hφ v ω).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hsub_uv : Ioc u v ⊆ Ioc (0 : ℝ≥0) v := Ioc_subset_Ioc zero_le le_rfl
  rw [fixedQuadVar_def, fixedQuadVar_def, timeQuadVar_def, timeQuadVar_def,
    setIntegral_Ioc_sub_eq_Ioc huv hfu_int, setIntegral_Ioc_sub_eq_Ioc huv htd_int,
    ← integral_sub (hfu_int.mono_set hsub_uv) (htd_int.mono_set hsub_uv)]
  have hdiff_int := (hfu_int.mono_set hsub_uv).sub (htd_int.mono_set hsub_uv)
  calc |∫ r in Ioc u v, (((∫ x, (φ (u : ℝ) x) ^ 2 ∂(X r ω)) +
            ∫ x, (∫ y, g (x, y) * φ (u : ℝ) x * φ (u : ℝ) y ∂(X r ω)) ∂(X r ω)) -
          ((∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω)) +
            ∫ x, (∫ y, g (x, y) * φ (r : ℝ) x * φ (r : ℝ) y ∂(X r ω)) ∂(X r ω))) ∂nnvolume|
      ≤ ∫ r in Ioc u v, |((∫ x, (φ (u : ℝ) x) ^ 2 ∂(X r ω)) +
            ∫ x, (∫ y, g (x, y) * φ (u : ℝ) x * φ (u : ℝ) y ∂(X r ω)) ∂(X r ω)) -
          ((∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω)) +
            ∫ x, (∫ y, g (x, y) * φ (r : ℝ) x * φ (r : ℝ) y ∂(X r ω)) ∂(X r ω))| ∂nnvolume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc u v, (2 * C₀ * Ct * ((v : ℝ) - (u : ℝ)) *
          (supMass X t ω + Cg * (supMass X t ω) ^ 2)) ∂nnvolume :=
        setIntegral_mono_on hdiff_int.abs
          (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; simp))
          measurableSet_Ioc fun r hr ↦
            abs_quadVar_integrand_sub_le hE hφ hCg hCg0 hC₀ hC₀0 hCt hCt0 hr.1.le hr.2 hvt ω
    _ = 2 * C₀ * Ct * ((v : ℝ) - (u : ℝ)) ^ 2 *
          (supMass X t ω + Cg * (supMass X t ω) ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, TauCeti.nnvolume_Ioc,
          ENNReal.coe_toReal, NNReal.coe_sub huv]
        ring

/-- Martingale property of `(timeTestMart X φ)^2 - timeQuadVar g X φ` for every
`SpaceTimeC12 φ`. -/
theorem SuperprocessEnv.martingale_timeTestMart_sq_sub_quadVar (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) :
    Martingale (fun t ω ↦ (timeTestMart X φ t ω) ^ 2 - timeQuadVar g X φ t ω) ℱ P := by
  have : IsProbabilityMeasure P := hE.hP_prob
  have hM := hE.martingale_timeTestMart hφ
  have hadapt : StronglyAdapted ℱ
      (fun t ω ↦ (timeTestMart X φ t ω) ^ 2 - timeQuadVar g X φ t ω) := fun t ↦
    ((hE.stronglyAdapted_timeTestMart hφ t).pow 2).sub (hE.stronglyAdapted_timeQuadVar hφ t)
  have hint : ∀ t, Integrable (fun ω ↦ (timeTestMart X φ t ω) ^ 2 - timeQuadVar g X φ t ω) P :=
    fun t ↦ (hE.memLp_timeTestMart hφ t).integrable_sq.sub (hE.integrable_timeQuadVar hφ t)
  rw [hadapt.martingale_iff_setIntegral_eq hint]
  intro s t hst A hA
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  rcases hφ.hbdd with ⟨C₀, hC₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩
  rcases hφ.hgrad with ⟨Cg₁, hCg₁⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩
  let Cg' : ℝ := max Cg 0
  let C₀' : ℝ := max C₀ 0
  let Ct' : ℝ := max Ct 0
  let CΔ' : ℝ := max CΔ 0
  have hCg'_nn : 0 ≤ Cg' := le_max_right _ _
  have hC₀'_nn : 0 ≤ C₀' := le_max_right _ _
  have hCt'_nn : 0 ≤ Ct' := le_max_right _ _
  have hCΔ'_nn : 0 ≤ CΔ' := le_max_right _ _
  have hMP_slice : ∀ r : ℝ,
      Martingale (fixedTestMart X (φ r)) ℱ P ∧
      (∀ w : ℝ≥0, MemLp (fixedTestMart X (φ r) w) 2 P ∧
        Integrable (fixedQuadVar g X (φ r) w) P) ∧
      Martingale (fun w ω ↦ (fixedTestMart X (φ r) w ω) ^ 2 - fixedQuadVar g X (φ r) w ω) ℱ P :=
    fun r ↦ hE.hMP (φ r) (hφ.contDiff_slice r) ⟨C₀, fun x ↦ hC₀ r x⟩
      ⟨Cg₁, fun x ↦ hCg₁ r x⟩ ⟨CΔ, fun x ↦ hCΔ r x⟩
  let u : ℕ → ℝ := fun _ ↦
    ∫ ω in A, (timeTestMart X φ t ω) ^ 2 ∂P - ∫ ω in A, (timeTestMart X φ s ω) ^ 2 ∂P
  let v : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1),
    ∫ ω in A, (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
      fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) ^ 2 ∂P
  let err : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1),
    ∫ ω in A, ((timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
        timeTestMart X φ (uniformGrid s t n k) ω) -
      (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
        fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω)) ^ 2 ∂P
  let L : ℝ := ∫ ω in A, (timeQuadVar g X φ t ω - timeQuadVar g X φ s ω) ∂P
  have hu_eq : ∀ n, u n = ∑ k ∈ Finset.range (n + 1),
      ∫ ω in A, (timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
        timeTestMart X φ (uniformGrid s t n k) ω) ^ 2 ∂P := fun n ↦
    setIntegral_sq_sub_eq_sum_increments hM (hE.memLp_timeTestMart hφ) hst n hA
  have hv_nn : ∀ n, 0 ≤ v n := fun n ↦
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    let I₁ : ℝ := ∫ ω, (supMass X t ω) ^ 2 ∂P
    let B : ℝ := 4 * (Ct' + CΔ') ^ 2 * ((t : ℝ) - (s : ℝ)) ^ 2 * I₁
    have hlim : Tendsto (fun n : ℕ ↦ B / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat B).comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ ?_) hlim
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ∫ ω in A, ((timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
            timeTestMart X φ (uniformGrid s t n k) ω) -
          (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
            fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω)) ^ 2 ∂P ≤
        (4 * (Ct' + CΔ') ^ 2 * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) ^ 2) * I₁ := by
      intro k hk
      have hk_le : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have huv : uniformGrid s t n k ≤ uniformGrid s t n (k + 1) :=
        uniformGrid_mono s t n (Nat.le_succ k)
      have hvt : uniformGrid s t n (k + 1) ≤ t := uniformGrid_le hst n hk_le
      have hvu : (uniformGrid s t n (k + 1) : ℝ) - (uniformGrid s t n k : ℝ) =
          ((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1) := by
        have hsub := congrArg NNReal.toReal (uniformGrid_sub (a := s) (b := t) n k)
        rw [NNReal.coe_sub huv, NNReal.coe_div, NNReal.coe_sub hst] at hsub
        simpa using hsub
      have hdiff_L2 : MemLp (fun ω ↦
          (timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
              timeTestMart X φ (uniformGrid s t n k) ω) -
            (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
              fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω)) 2 P :=
        ((hE.memLp_timeTestMart hφ _).sub (hE.memLp_timeTestMart hφ _)).sub
          (((hMP_slice _).2.1 _).1.sub ((hMP_slice _).2.1 _).1)
      have hle_pt : ∀ ω,
          ((timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
              timeTestMart X φ (uniformGrid s t n k) ω) -
            (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
              fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω)) ^ 2 ≤
          (4 * (Ct' + CΔ') ^ 2 * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) ^ 2) *
            (supMass X t ω) ^ 2 := fun ω ↦ by
        have h1 := abs_timeTestMart_sub_fixedTestMart_le hE hφ
          (fun r x ↦ (hCt r x).trans (le_max_left _ _)) hCt'_nn
          (fun r x ↦ (hCΔ r x).trans (le_max_left _ _)) hCΔ'_nn huv hvt ω
        rw [hvu] at h1
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at hsq
        linarith
      calc ∫ ω in A, ((timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
              timeTestMart X φ (uniformGrid s t n k) ω) -
            (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
              fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω)) ^ 2 ∂P
          ≤ ∫ ω in A, ((4 * (Ct' + CΔ') ^ 2 * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) ^ 2) *
              (supMass X t ω) ^ 2) ∂P :=
            integral_mono hdiff_L2.integrable_sq.integrableOn
              ((hE.integrable_sq_supMass t).const_mul _).integrableOn hle_pt
        _ ≤ ∫ ω, ((4 * (Ct' + CΔ') ^ 2 * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) ^ 2) *
              (supMass X t ω) ^ 2) ∂P :=
            setIntegral_le_integral ((hE.integrable_sq_supMass t).const_mul _)
              (Eventually.of_forall fun ω ↦ mul_nonneg (by positivity) (sq_nonneg _))
        _ = (4 * (Ct' + CΔ') ^ 2 * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) ^ 2) * I₁ :=
            integral_const_mul _ _
    calc err n ≤ ∑ _ ∈ Finset.range (n + 1),
            ((4 * (Ct' + CΔ') ^ 2 * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) ^ 2) * I₁) :=
          Finset.sum_le_sum hterm
      _ = B / ((n : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          rw [hcast]; dsimp [B]; field_simp [hne]
  have hv_tendsto : Tendsto v atTop (𝓝 L) := by
    let I₂ : ℝ := ∫ ω, (supMass X t ω + Cg' * (supMass X t ω) ^ 2) ∂P
    let B₂ : ℝ := 2 * C₀' * Ct' * ((t : ℝ) - (s : ℝ)) ^ 2 * I₂
    have hlim : Tendsto (fun n : ℕ ↦ B₂ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat B₂).comp (tendsto_add_atTop_nat 1)
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    rw [Real.norm_eq_abs]
    have hv_eq : v n = ∑ k ∈ Finset.range (n + 1),
        ∫ ω in A, (fixedQuadVar g X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
          fixedQuadVar g X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) ∂P := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsk : s ≤ uniformGrid s t n k := by
        simpa [uniformGrid_zero] using uniformGrid_mono s t n (Nat.zero_le k)
      have hsl := hMP_slice (uniformGrid s t n k : ℝ)
      exact setIntegral_sq_sub_eq_setIntegral_sub_of_quadVar hsl.1 hsl.2.2
        (uniformGrid_mono s t n (Nat.le_succ k)) (hsl.2.1 _).1 (hsl.2.1 _).1
        (hsl.2.1 _).2 (hsl.2.1 _).2 (ℱ.mono hsk A hA)
    have hL_eq : L = ∑ k ∈ Finset.range (n + 1),
        ∫ ω in A, (timeQuadVar g X φ (uniformGrid s t n (k + 1)) ω -
          timeQuadVar g X φ (uniformGrid s t n k) ω) ∂P := by
      have hterm_eq : ∀ k ∈ Finset.range (n + 1),
          ∫ ω in A, (timeQuadVar g X φ (uniformGrid s t n (k + 1)) ω -
            timeQuadVar g X φ (uniformGrid s t n k) ω) ∂P =
          ∫ ω in A, timeQuadVar g X φ (uniformGrid s t n (k + 1)) ω ∂P -
            ∫ ω in A, timeQuadVar g X φ (uniformGrid s t n k) ω ∂P := fun k _ ↦
        integral_sub (hE.integrable_timeQuadVar hφ _).integrableOn
          (hE.integrable_timeQuadVar hφ _).integrableOn
      rw [Finset.sum_congr rfl hterm_eq,
        Finset.sum_range_sub (fun k ↦ ∫ ω in A, timeQuadVar g X φ (uniformGrid s t n k) ω ∂P)
          (n + 1),
        uniformGrid_zero, uniformGrid_end hst,
        ← integral_sub (hE.integrable_timeQuadVar hφ t).integrableOn
          (hE.integrable_timeQuadVar hφ s).integrableOn]
    rw [hv_eq, hL_eq, ← Finset.sum_sub_distrib]
    have hdom_int : Integrable (fun ω ↦ supMass X t ω + Cg' * (supMass X t ω) ^ 2) P :=
      (hE.integrable_supMass t).add ((hE.integrable_sq_supMass t).const_mul Cg')
    have hterm_le : ∀ k ∈ Finset.range (n + 1),
        |(∫ ω in A, (fixedQuadVar g X (φ (uniformGrid s t n k : ℝ))
              (uniformGrid s t n (k + 1)) ω -
            fixedQuadVar g X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) ∂P) -
          (∫ ω in A, (timeQuadVar g X φ (uniformGrid s t n (k + 1)) ω -
            timeQuadVar g X φ (uniformGrid s t n k) ω) ∂P)| ≤
        (2 * C₀' * Ct' * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) ^ 2) * I₂ := by
      intro k hk
      have hk_le : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have huv : uniformGrid s t n k ≤ uniformGrid s t n (k + 1) :=
        uniformGrid_mono s t n (Nat.le_succ k)
      have hvt : uniformGrid s t n (k + 1) ≤ t := uniformGrid_le hst n hk_le
      have hvu : (uniformGrid s t n (k + 1) : ℝ) - (uniformGrid s t n k : ℝ) =
          ((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1) := by
        have hsub := congrArg NNReal.toReal (uniformGrid_sub (a := s) (b := t) n k)
        rw [NNReal.coe_sub huv, NNReal.coe_div, NNReal.coe_sub hst] at hsub
        simpa using hsub
      have hfq_int : IntegrableOn (fun ω ↦
          fixedQuadVar g X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
          fixedQuadVar g X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) A P :=
        (((hMP_slice _).2.1 _).2.sub ((hMP_slice _).2.1 _).2).integrableOn
      have htq_int : IntegrableOn (fun ω ↦
          timeQuadVar g X φ (uniformGrid s t n (k + 1)) ω -
          timeQuadVar g X φ (uniformGrid s t n k) ω) A P :=
        ((hE.integrable_timeQuadVar hφ _).sub (hE.integrable_timeQuadVar hφ _)).integrableOn
      rw [← integral_sub hfq_int htq_int]
      calc |∫ ω in A, ((fixedQuadVar g X (φ (uniformGrid s t n k : ℝ))
                (uniformGrid s t n (k + 1)) ω -
              fixedQuadVar g X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) -
            (timeQuadVar g X φ (uniformGrid s t n (k + 1)) ω -
              timeQuadVar g X φ (uniformGrid s t n k) ω)) ∂P|
          ≤ ∫ ω in A, |(fixedQuadVar g X (φ (uniformGrid s t n k : ℝ))
                (uniformGrid s t n (k + 1)) ω -
              fixedQuadVar g X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) -
            (timeQuadVar g X φ (uniformGrid s t n (k + 1)) ω -
              timeQuadVar g X φ (uniformGrid s t n k) ω)| ∂P :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω in A, ((2 * C₀' * Ct' * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) ^ 2) *
              (supMass X t ω + Cg' * (supMass X t ω) ^ 2)) ∂P :=
            integral_mono (hfq_int.sub htq_int).abs (hdom_int.const_mul _).integrableOn fun ω ↦ by
              simpa only [hvu] using abs_fixedQuadVar_sub_timeQuadVar_le hE hφ
                (fun p ↦ (hCg p).trans (le_max_left _ _)) hCg'_nn
                (fun r x ↦ (hC₀ r x).trans (le_max_left _ _)) hC₀'_nn
                (fun r x ↦ (hCt r x).trans (le_max_left _ _)) hCt'_nn huv hvt ω
        _ ≤ ∫ ω, ((2 * C₀' * Ct' * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) ^ 2) *
              (supMass X t ω + Cg' * (supMass X t ω) ^ 2)) ∂P :=
            setIntegral_le_integral (hdom_int.const_mul _)
              (Eventually.of_forall fun ω ↦ mul_nonneg (by positivity)
                (add_nonneg (hE.supMass_nonneg t ω) (mul_nonneg hCg'_nn (sq_nonneg _))))
        _ = (2 * C₀' * Ct' * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) ^ 2) * I₂ :=
            integral_const_mul _ _
    calc |∑ k ∈ Finset.range (n + 1),
            ((∫ ω in A, (fixedQuadVar g X (φ (uniformGrid s t n k : ℝ))
                  (uniformGrid s t n (k + 1)) ω -
                fixedQuadVar g X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) ∂P) -
              (∫ ω in A, (timeQuadVar g X φ (uniformGrid s t n (k + 1)) ω -
                timeQuadVar g X φ (uniformGrid s t n k) ω) ∂P))|
        ≤ ∑ k ∈ Finset.range (n + 1),
            |(∫ ω in A, (fixedQuadVar g X (φ (uniformGrid s t n k : ℝ))
                  (uniformGrid s t n (k + 1)) ω -
                fixedQuadVar g X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) ∂P) -
              (∫ ω in A, (timeQuadVar g X φ (uniformGrid s t n (k + 1)) ω -
                timeQuadVar g X φ (uniformGrid s t n k) ω) ∂P)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (n + 1),
            ((2 * C₀' * Ct' * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) ^ 2) * I₂) :=
          Finset.sum_le_sum hterm_le
      _ = B₂ / ((n : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          rw [hcast]; dsimp [B₂]; field_simp [hne]
  have hweighted : ∀ ε : ℝ, 0 < ε → ∀ n, |u n - v n| ≤ (1 + ε⁻¹) * err n + ε * v n := by
    intro ε hε n
    rw [hu_eq n]
    dsimp only [v, err]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hM_sq : IntegrableOn (fun ω ↦
        (timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
          timeTestMart X φ (uniformGrid s t n k) ω) ^ 2) A P :=
      ((hE.memLp_timeTestMart hφ _).sub (hE.memLp_timeTestMart hφ _)).integrable_sq.integrableOn
    have hN_sq : IntegrableOn (fun ω ↦
        (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
          fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) ^ 2) A P :=
      (((hMP_slice _).2.1 _).1.sub ((hMP_slice _).2.1 _).1).integrable_sq.integrableOn
    have hD_sq : IntegrableOn (fun ω ↦
        ((timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
            timeTestMart X φ (uniformGrid s t n k) ω) -
          (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
            fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω)) ^ 2) A P :=
      (((hE.memLp_timeTestMart hφ _).sub (hE.memLp_timeTestMart hφ _)).sub
        (((hMP_slice _).2.1 _).1.sub ((hMP_slice _).2.1 _).1)).integrable_sq.integrableOn
    rw [← integral_sub hM_sq hN_sq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hD_sq.const_mul _) (hN_sq.const_mul _)]
    calc |∫ ω in A, ((timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
              timeTestMart X φ (uniformGrid s t n k) ω) ^ 2 -
            (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
              fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) ^ 2) ∂P|
        ≤ ∫ ω in A, |(timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
              timeTestMart X φ (uniformGrid s t n k) ω) ^ 2 -
            (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
              fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) ^ 2| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω in A, ((1 + ε⁻¹) *
              ((timeTestMart X φ (uniformGrid s t n (k + 1)) ω -
                  timeTestMart X φ (uniformGrid s t n k) ω) -
                (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
                  fixedTestMart X (φ (uniformGrid s t n k : ℝ))
                    (uniformGrid s t n k) ω)) ^ 2 +
            ε * (fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n (k + 1)) ω -
              fixedTestMart X (φ (uniformGrid s t n k : ℝ)) (uniformGrid s t n k) ω) ^ 2) ∂P :=
          integral_mono (hM_sq.sub hN_sq).abs ((hD_sq.const_mul _).add (hN_sq.const_mul _))
            fun ω ↦ abs_sq_sub_sq_le_weighted hε _ _
  have hu_tendsto := tendsto_of_abs_sub_le_weighted herr_tendsto hv_tendsto hv_nn hweighted
  have hu_eq_L : ∫ ω in A, (timeTestMart X φ t ω) ^ 2 ∂P -
      ∫ ω in A, (timeTestMart X φ s ω) ^ 2 ∂P = L :=
    tendsto_nhds_unique tendsto_const_nhds hu_tendsto
  rw [integral_sub (hE.memLp_timeTestMart hφ s).integrable_sq.integrableOn
      (hE.integrable_timeQuadVar hφ s).integrableOn,
    integral_sub (hE.memLp_timeTestMart hφ t).integrable_sq.integrableOn
      (hE.integrable_timeQuadVar hφ t).integrableOn]
  have hL_sub : L = ∫ ω in A, timeQuadVar g X φ t ω ∂P - ∫ ω in A, timeQuadVar g X φ s ω ∂P :=
    integral_sub (hE.integrable_timeQuadVar hφ t).integrableOn
      (hE.integrable_timeQuadVar hφ s).integrableOn
  linarith

/-- **Part 1 of Perkins–Walsh Calculus**: every `SuperprocessEnv` satisfies the time-dependent
$C^{1,2}_b$ martingale problem and predictable quadratic-variation characterization. -/
theorem timeDependentMP_of_superprocessEnv (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) :
    Martingale (timeTestMart X φ) ℱ P ∧
      (∀ t : ℝ≥0, MemLp (timeTestMart X φ t) 2 P ∧ Integrable (timeQuadVar g X φ t) P) ∧
      Martingale (fun t ω ↦ (timeTestMart X φ t ω) ^ 2 - timeQuadVar g X φ t ω) ℱ P :=
  ⟨hE.martingale_timeTestMart hφ,
   fun t ↦ ⟨hE.memLp_timeTestMart hφ t, hE.integrable_timeQuadVar hφ t⟩,
   hE.martingale_timeTestMart_sq_sub_quadVar hφ⟩

end TimeDependentProof

end ProbabilityTheory
