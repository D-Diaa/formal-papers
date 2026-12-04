module

public import PaperLib.Probability.ParabolicSPDE.HeatFlowBounds

/-!
# Time-Dependent Heat-Flow Exponential Itô Identity

This module proves the backward heat-flow exponential Itô identity
`IsSuperprocessMartingaleSolution.integral_mul_exp_neg_heatFlow_sub`: for any solution `X` of
`IsSuperprocessMartingaleSolution ℱ P μ g X`, bounded continuous nonnegative `u`, `a ≤ b`, and
bounded `ℱ_a`-measurable weight `Z`,
`E[Z exp(-⟨u, X_b⟩)] - E[Z exp(-⟨P_{b-a} u, X_a⟩)]` equals
`∫ r in Ioc a b, (1 / 2) * E[Z exp(-⟨P_{b-r} u, X_r⟩) * q(P_{b-r} u, X_r)] dr`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section RegularizedHeatFlow

variable {d : ℕ}

/-- Uniform error bound for the Laplacian cancellation step `Err_Δ(j, r)`. -/
private lemma abs_integral_errDelta_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    {v : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {M M₂ M₄ : ℝ} (hM₂_nn : 0 ≤ M₂) (hM₄_nn : 0 ≤ M₄)
    (hv_c2 : ∀ r, IsBoundedC2 (v r)) (hv_Δc2 : ∀ r, IsBoundedC2 (Δ (v r)))
    (hv_nn : ∀ r x, 0 ≤ v r x) (hv_bdd : ∀ r x, |v r x| ≤ M)
    (hv_Δbdd : ∀ r x, |Δ (v r) x| ≤ M₂) (hv_ΔΔbdd : ∀ r x, |Δ (Δ (v r)) x| ≤ M₄)
    (hv_lip : ∀ r₁ r₂ x, |v r₁ x - v r₂ x| ≤ M₂ * |(r₁ : ℝ) - (r₂ : ℝ)|)
    (hv_Δlip : ∀ r₁ r₂ x, |Δ (v r₁) x - Δ (v r₂) x| ≤ M₄ * |(r₁ : ℝ) - (r₂ : ℝ)|)
    {Z : Ω → ℝ} (hZ_meas : StronglyMeasurable Z) {C_Z : ℝ} (hCZ_nn : 0 ≤ C_Z)
    (hCZ : ∀ ω, |Z ω| ≤ C_Z)
    {s r t b : ℝ≥0} (hsr : s ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ1 : (r : ℝ) - (s : ℝ) ≤ δ) (hδ2 : (t : ℝ) - (r : ℝ) ≤ δ) :
    let E2 := ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P
    let K1 := 2 * M ^ 2 * (μ.real Set.univ + C_g * E2) + 2 * M₂ ^ 2 * E2 * (b : ℝ)
    let K2 := 2 * M₂ ^ 2 * (μ.real Set.univ + C_g * E2) + 2 * M₄ ^ 2 * E2 * (b : ℝ)
    |∫ ω, Z ω * (Real.exp (-measurePairing (v r) (X t ω)) * measurePairing (Δ (v r)) (X t ω) -
        Real.exp (-measurePairing (v s) (X r ω)) * measurePairing (Δ (v s)) (X r ω)) ∂P| ≤
      C_Z * ((M₂ ^ 2 * E2 + M₄ * μ.real Set.univ) * δ +
        (M₂ * Real.sqrt E2 * Real.sqrt K1 + Real.sqrt K2) * Real.sqrt δ) := by
  have : IsProbabilityMeasure P := hX.1
  set E2 := ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P
  have hE2_nn : 0 ≤ E2 := integral_nonneg fun _ ↦ sq_nonneg _
  set K1 := 2 * M ^ 2 * (μ.real Set.univ + C_g * E2) + 2 * M₂ ^ 2 * E2 * (b : ℝ)
  set K2 := 2 * M₂ ^ 2 * (μ.real Set.univ + C_g * E2) + 2 * M₄ ^ 2 * E2 * (b : ℝ)
  have hK1_nn : 0 ≤ K1 := by positivity
  have hK2_nn : 0 ≤ K2 := by positivity
  let Y : ℝ≥0 → Ω → ℝ := fun q ω ↦ (X q ω).real Set.univ
  have hY_L2 : ∀ q, MemLp (Y q) 2 P := fun q ↦ by
    simpa [Y, measurePairing_const_one] using
      (hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 q
  have hY_int : ∀ q, Integrable (Y q) P := fun q ↦ (hY_L2 q).integrable one_le_two
  have hY2_int : ∀ q, Integrable (fun ω ↦ (Y q ω) ^ 2) P := fun q ↦ (hY_L2 q).integrable_sq
  have hpair_L2 : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous f →
      (∃ C, ∀ x, |f x| ≤ C) → ∀ q, MemLp (fun ω ↦ measurePairing f (X q ω)) 2 P :=
    fun {f} hf hC q ↦ (hX.2.2.2.2.1 f hf.measurable hC).2 q
  have hpair_meas : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous f →
      (∃ C, ∀ x, |f x| ≤ C) → ∀ q, StronglyMeasurable (fun ω ↦ measurePairing f (X q ω)) :=
    fun hf hC q ↦ hX.stronglyMeasurable_measurePairing hf.measurable hC q
  let A1 : Ω → ℝ := fun ω ↦ Real.exp (-measurePairing (v r) (X t ω))
  let A2 : Ω → ℝ := fun ω ↦ Real.exp (-measurePairing (v s) (X t ω))
  let A3 : Ω → ℝ := fun ω ↦ Real.exp (-measurePairing (v s) (X r ω))
  let B1 : Ω → ℝ := fun ω ↦ measurePairing (Δ (v r)) (X t ω)
  let B2 : Ω → ℝ := fun ω ↦ measurePairing (Δ (v s)) (X t ω)
  let B3 : Ω → ℝ := fun ω ↦ measurePairing (Δ (v s)) (X r ω)
  have hA_bdd : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ≥0) (ω : Ω),
      (∀ x, 0 ≤ f x) → |Real.exp (-measurePairing f (X q ω))| ≤ 1 := fun f q ω hf ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (measurePairing_nonneg hf))
  have hT1_int : Integrable (fun ω ↦ (M₂ ^ 2 * (Y t ω) ^ 2 + M₄ * Y t ω) * δ) P :=
    (((hY2_int t).const_mul (M₂ ^ 2)).add ((hY_int t).const_mul M₄)).mul_const δ
  have hB2_L2 : MemLp B2 2 P := hpair_L2 (hv_Δc2 s).continuous ⟨M₂, hv_Δbdd s⟩ t
  have hdiffV_L2 : MemLp (fun ω ↦ |measurePairing (v s) (X t ω) - measurePairing (v s) (X r ω)|)
      2 P := ((hpair_L2 (hv_c2 s).continuous ⟨M, hv_bdd s⟩ t).sub
        (hpair_L2 (hv_c2 s).continuous ⟨M, hv_bdd s⟩ r)).abs
  have hdiffΔ_L2 : MemLp (fun ω ↦ |B2 ω - B3 ω|) 2 P :=
    (hB2_L2.sub (hpair_L2 (hv_Δc2 s).continuous ⟨M₂, hv_Δbdd s⟩ r)).abs
  have hT2_int : Integrable (fun ω ↦
      |measurePairing (v s) (X t ω) - measurePairing (v s) (X r ω)| * (M₂ * Y t ω)) P :=
    hdiffV_L2.integrable_mul ((hY_L2 t).const_mul M₂)
  have hT3_int : Integrable (fun ω ↦ |B2 ω - B3 ω|) P := hdiffΔ_L2.integrable one_le_two
  have hmain_int : Integrable (fun ω ↦ Z ω * (A1 ω * B1 ω - A3 ω * B3 ω)) P := by
    have h1 := ((hpair_L2 (hv_Δc2 r).continuous ⟨M₂, hv_Δbdd r⟩ t).integrable one_le_two).bdd_mul
      (Real.continuous_exp.comp_stronglyMeasurable
        (hpair_meas (hv_c2 r).continuous ⟨M, hv_bdd r⟩ t).neg).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        dsimp only [Pi.neg_apply]; rw [Real.norm_eq_abs]; exact hA_bdd (v r) t ω (hv_nn r))
    have h3 := ((hpair_L2 (hv_Δc2 s).continuous ⟨M₂, hv_Δbdd s⟩ r).integrable one_le_two).bdd_mul
      (Real.continuous_exp.comp_stronglyMeasurable
        (hpair_meas (hv_c2 s).continuous ⟨M, hv_bdd s⟩ r).neg).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        dsimp only [Pi.neg_apply]; rw [Real.norm_eq_abs]; exact hA_bdd (v s) r ω (hv_nn s))
    exact (h1.sub h3).bdd_mul hZ_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hCZ ω)
  have hpt : ∀ ω, |Z ω * (A1 ω * B1 ω - A3 ω * B3 ω)| ≤
      C_Z * ((M₂ ^ 2 * (Y t ω) ^ 2 + M₄ * Y t ω) * δ +
        |measurePairing (v s) (X t ω) - measurePairing (v s) (X r ω)| * (M₂ * Y t ω) +
        |B2 ω - B3 ω|) := fun ω ↦ by
    have : IsFiniteMeasure (X t ω) := hX.2.2.1 t ω
    have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    rw [abs_mul]
    have hdecomp : A1 ω * B1 ω - A3 ω * B3 ω =
        (A1 ω - A2 ω) * B1 ω + A2 ω * (B1 ω - B2 ω) +
        (A2 ω - A3 ω) * B2 ω + A3 ω * (B2 ω - B3 ω) := by ring
    have hA12 : |A1 ω - A2 ω| ≤ M₂ * δ * Y t ω := by
      refine (abs_exp_neg_sub_le (measurePairing_nonneg (hv_nn r))
        (measurePairing_nonneg (hv_nn s))).trans ?_
      rw [← measurePairing_sub (hv_c2 r).continuous.measurable ⟨M, hv_bdd r⟩
        (hv_c2 s).continuous.measurable ⟨M, hv_bdd s⟩]
      exact measurePairing_abs_le fun x ↦ (hv_lip r s x).trans (mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (r : ℝ) from hsr))]; exact hδ1)
        hM₂_nn)
    have hB1_le : |B1 ω| ≤ M₂ * Y t ω := measurePairing_abs_le (hv_Δbdd r)
    have hB2_le : |B2 ω| ≤ M₂ * Y t ω := measurePairing_abs_le (hv_Δbdd s)
    have hB12 : |B1 ω - B2 ω| ≤ M₄ * δ * Y t ω := by
      rw [← measurePairing_sub (hv_Δc2 r).continuous.measurable ⟨M₂, hv_Δbdd r⟩
        (hv_Δc2 s).continuous.measurable ⟨M₂, hv_Δbdd s⟩]
      exact measurePairing_abs_le fun x ↦ (hv_Δlip r s x).trans (mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (r : ℝ) from hsr))]; exact hδ1)
        hM₄_nn)
    have hA23 : |A2 ω - A3 ω| ≤ |measurePairing (v s) (X t ω) - measurePairing (v s) (X r ω)| :=
      abs_exp_neg_sub_le (measurePairing_nonneg (hv_nn s)) (measurePairing_nonneg (hv_nn s))
    have hterm1 : |(A1 ω - A2 ω) * B1 ω| ≤ M₂ ^ 2 * (Y t ω) ^ 2 * δ := by
      rw [abs_mul]
      exact (mul_le_mul hA12 hB1_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hterm2 : |A2 ω * (B1 ω - B2 ω)| ≤ M₄ * Y t ω * δ := by
      rw [abs_mul]
      exact (mul_le_mul (hA_bdd (v s) t ω (hv_nn s)) hB12 (abs_nonneg _) zero_le_one).trans_eq
        (by ring)
    have hterm3 : |(A2 ω - A3 ω) * B2 ω| ≤
        |measurePairing (v s) (X t ω) - measurePairing (v s) (X r ω)| * (M₂ * Y t ω) := by
      rw [abs_mul]; exact mul_le_mul hA23 hB2_le (abs_nonneg _) (abs_nonneg _)
    have hterm4 : |A3 ω * (B2 ω - B3 ω)| ≤ |B2 ω - B3 ω| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hA_bdd (v s) r ω (hv_nn s)) (abs_nonneg _)).trans_eq
        (one_mul _)
    have hinner : |A1 ω * B1 ω - A3 ω * B3 ω| ≤
        (M₂ ^ 2 * (Y t ω) ^ 2 + M₄ * Y t ω) * δ +
          |measurePairing (v s) (X t ω) - measurePairing (v s) (X r ω)| * (M₂ * Y t ω) +
          |B2 ω - B3 ω| := by
      rw [hdecomp]
      have ha1 := abs_add_le ((A1 ω - A2 ω) * B1 ω + A2 ω * (B1 ω - B2 ω) + (A2 ω - A3 ω) * B2 ω)
        (A3 ω * (B2 ω - B3 ω))
      have ha2 := abs_add_le ((A1 ω - A2 ω) * B1 ω + A2 ω * (B1 ω - B2 ω)) ((A2 ω - A3 ω) * B2 ω)
      have ha3 := abs_add_le ((A1 ω - A2 ω) * B1 ω) (A2 ω * (B1 ω - B2 ω))
      linarith
    exact mul_le_mul (hCZ ω) hinner (abs_nonneg _) hCZ_nn
  have h12 : Integrable (fun ω ↦ (M₂ ^ 2 * (Y t ω) ^ 2 + M₄ * Y t ω) * δ +
      |measurePairing (v s) (X t ω) - measurePairing (v s) (X r ω)| * (M₂ * Y t ω)) P :=
    hT1_int.add hT2_int
  have h123 : Integrable (fun ω ↦ C_Z * ((M₂ ^ 2 * (Y t ω) ^ 2 + M₄ * Y t ω) * δ +
      |measurePairing (v s) (X t ω) - measurePairing (v s) (X r ω)| * (M₂ * Y t ω) +
      |B2 ω - B3 ω|)) P := (h12.add hT3_int).const_mul C_Z
  have hint_le := abs_integral_le_integral_abs.trans (integral_mono hmain_int.abs h123 hpt)
  rw [integral_const_mul, integral_add h12 hT3_int, integral_add hT1_int hT2_int] at hint_le
  have hI1 : ∫ ω, (M₂ ^ 2 * (Y t ω) ^ 2 + M₄ * Y t ω) * δ ∂P ≤
      (M₂ ^ 2 * E2 + M₄ * μ.real Set.univ) * δ := by
    rw [integral_mul_const, integral_add ((hY2_int t).const_mul _) ((hY_int t).const_mul _),
      integral_const_mul, integral_const_mul, hX.integral_totalMass_eq t]
    have hE2_le : ∫ ω, (Y t ω) ^ 2 ∂P ≤ E2 := hX.integral_totalMass_sq_le htb
    exact mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hE2_le (sq_nonneg M₂)) le_rfl) hδ_nn
  have htr_le_b : (t : ℝ) - (r : ℝ) ≤ (b : ℝ) := by
    linarith [show (t : ℝ) ≤ (b : ℝ) from htb, r.coe_nonneg]
  have htr_nn : 0 ≤ (t : ℝ) - (r : ℝ) := sub_nonneg.mpr hrt
  have hsq_le : ((t : ℝ) - (r : ℝ)) ^ 2 ≤ (b : ℝ) * δ := by nlinarith
  have hsq_v : ∫ ω, (measurePairing (v s) (X t ω) - measurePairing (v s) (X r ω)) ^ 2 ∂P ≤
      K1 * δ := by
    have h1 := hX.integral_sq_measurePairing_sub_le hg hCg_nn hCg (hv_c2 s)
      (hv_bdd s) (hv_Δbdd s) hrt htb
    have ha := mul_le_mul_of_nonneg_left hδ2
      (show 0 ≤ 2 * M ^ 2 * (μ.real Set.univ + C_g * E2) by positivity)
    have hb := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ 2 * M₂ ^ 2 * E2 by positivity)
    linarith
  have hsq_Δ : ∫ ω, (B2 ω - B3 ω) ^ 2 ∂P ≤ K2 * δ := by
    have h1 := hX.integral_sq_measurePairing_sub_le hg hCg_nn hCg (hv_Δc2 s)
      (hv_Δbdd s) (hv_ΔΔbdd s) hrt htb
    have ha := mul_le_mul_of_nonneg_left hδ2
      (show 0 ≤ 2 * M₂ ^ 2 * (μ.real Set.univ + C_g * E2) by positivity)
    have hb := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ 2 * M₄ ^ 2 * E2 by positivity)
    linarith
  have hI2 : ∫ ω, |measurePairing (v s) (X t ω) - measurePairing (v s) (X r ω)| * (M₂ * Y t ω) ∂P ≤
      M₂ * Real.sqrt E2 * Real.sqrt K1 * Real.sqrt δ := by
    have hcs := integral_mul_le_sqrt_mul_sqrt hdiffV_L2 ((hY_L2 t).const_mul M₂)
    have h1 : ∫ ω, |measurePairing (v s) (X t ω) - measurePairing (v s) (X r ω)| ^ 2 ∂P ≤
        K1 * δ := by
      simpa only [sq_abs] using hsq_v
    have h2 : ∫ ω, (M₂ * Y t ω) ^ 2 ∂P ≤ M₂ ^ 2 * E2 := by
      rw [show (fun ω ↦ (M₂ * Y t ω) ^ 2) = fun ω ↦ M₂ ^ 2 * (Y t ω) ^ 2 from by ext ω; ring,
        integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hX.integral_totalMass_sq_le htb) (sq_nonneg M₂)
    have hle1 : Real.sqrt (∫ ω, |measurePairing (v s) (X t ω) -
        measurePairing (v s) (X r ω)| ^ 2 ∂P) ≤ Real.sqrt K1 * Real.sqrt δ := by
      rw [← Real.sqrt_mul hK1_nn]; exact Real.sqrt_le_sqrt h1
    have hle2 : Real.sqrt (∫ ω, (M₂ * Y t ω) ^ 2 ∂P) ≤ M₂ * Real.sqrt E2 := by
      calc Real.sqrt (∫ ω, (M₂ * Y t ω) ^ 2 ∂P) ≤ Real.sqrt (M₂ ^ 2 * E2) := Real.sqrt_le_sqrt h2
        _ = M₂ * Real.sqrt E2 := by rw [Real.sqrt_mul (sq_nonneg M₂) E2, Real.sqrt_sq hM₂_nn]
    exact hcs.trans ((mul_le_mul hle1 hle2 (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))
  have hI3 : ∫ ω, |B2 ω - B3 ω| ∂P ≤ Real.sqrt K2 * Real.sqrt δ := by
    have hcs := integral_mul_le_sqrt_mul_sqrt hdiffΔ_L2 (memLp_const (1 : ℝ))
    have h1 : ∫ ω, |B2 ω - B3 ω| ^ 2 ∂P ≤ K2 * δ := by simpa only [sq_abs] using hsq_Δ
    calc ∫ ω, |B2 ω - B3 ω| ∂P
        = ∫ ω, |B2 ω - B3 ω| * (1 : ℝ) ∂P := by simp
      _ ≤ Real.sqrt (∫ ω, |B2 ω - B3 ω| ^ 2 ∂P) * Real.sqrt (∫ ω, (1 : ℝ) ^ 2 ∂P) := hcs
      _ = Real.sqrt (∫ ω, |B2 ω - B3 ω| ^ 2 ∂P) := by simp
      _ ≤ Real.sqrt (K2 * δ) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt K2 * Real.sqrt δ := Real.sqrt_mul hK2_nn δ
  refine hint_le.trans ?_
  have hcomb : (M₂ ^ 2 * E2 + M₄ * μ.real Set.univ) * δ +
      M₂ * Real.sqrt E2 * Real.sqrt K1 * Real.sqrt δ + Real.sqrt K2 * Real.sqrt δ =
      (M₂ ^ 2 * E2 + M₄ * μ.real Set.univ) * δ +
        (M₂ * Real.sqrt E2 * Real.sqrt K1 + Real.sqrt K2) * Real.sqrt δ := by ring
  rw [← hcomb]; exact mul_le_mul_of_nonneg_left (by linarith) hCZ_nn

/-- Integrability and `m → ∞` convergence to `0` of the dyadic exponential difference in `Err_q`. -/
private lemma diffQ_int_and_tendsto
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X)
    {v : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ} {M M₂ : ℝ} (hM₂_nn : 0 ≤ M₂)
    (hv_cont : ∀ r, Continuous (v r)) (hv_nn : ∀ r x, 0 ≤ v r x)
    (hv_bdd : ∀ r x, |v r x| ≤ M)
    (hv_lip : ∀ r₁ r₂ x, |v r₁ x - v r₂ x| ≤ M₂ * |(r₁ : ℝ) - (r₂ : ℝ)|)
    {a b : ℝ≥0} (hab : a ≤ b)
    (hvX_am : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ measurePairing (v p.1) (X p.1 p.2))
      ((nnvolume.restrict (Ioc a b)).prod P))
    {Qval : ℝ≥0 × Ω → ℝ} (hQ_prod : Integrable Qval ((nnvolume.restrict (Ioc a b)).prod P)) :
    let diffQ : ℕ → ℝ≥0 × Ω → ℝ := fun m p ↦
      (∑ j ∈ Finset.range (2 ^ m),
        if p.1 ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
          |Real.exp (-measurePairing (v (dyadicPt a b m j)) (X p.1 p.2)) -
            Real.exp (-measurePairing (v p.1) (X p.1 p.2))|
        else 0) * |Qval p|
    (∀ m, Integrable (diffQ m) ((nnvolume.restrict (Ioc a b)).prod P)) ∧
    Tendsto (fun m ↦ ∫ p, diffQ m p ∂((nnvolume.restrict (Ioc a b)).prod P)) atTop (𝓝 0) := by
  let diffQ : ℕ → ℝ≥0 × Ω → ℝ := fun m p ↦
    (∑ j ∈ Finset.range (2 ^ m),
      if p.1 ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
        |Real.exp (-measurePairing (v (dyadicPt a b m j)) (X p.1 p.2)) -
          Real.exp (-measurePairing (v p.1) (X p.1 p.2))|
      else 0) * |Qval p|
  have hsum_le1 : ∀ m (r : ℝ≥0) (ω : Ω),
      0 ≤ (∑ j ∈ Finset.range (2 ^ m),
        if r ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
          |Real.exp (-measurePairing (v (dyadicPt a b m j)) (X r ω)) -
            Real.exp (-measurePairing (v r) (X r ω))|
        else 0) ∧
      (∑ j ∈ Finset.range (2 ^ m),
        if r ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
          |Real.exp (-measurePairing (v (dyadicPt a b m j)) (X r ω)) -
            Real.exp (-measurePairing (v r) (X r ω))|
        else 0) ≤ 1 := fun m r ω ↦ by
    refine ⟨Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl, ?_⟩
    by_cases hex : ∃ j ∈ Finset.range (2 ^ m), r ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1))
    · obtain ⟨j₀, hj₀, hr₀⟩ := hex
      rw [Finset.sum_eq_single j₀]
      · simp only [hr₀, ite_true]
        have h1 := Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (measurePairing_nonneg (ν := X r ω) (hv_nn (dyadicPt a b m j₀))))
        have h2 := Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (measurePairing_nonneg (ν := X r ω) (hv_nn r)))
        rw [abs_le]
        constructor <;> linarith [Real.exp_pos (-measurePairing (v (dyadicPt a b m j₀)) (X r ω)),
          Real.exp_pos (-measurePairing (v r) (X r ω))]
      · intro j _ hne
        have hnot : r ∉ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) := by
          intro hrj
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact not_lt_of_ge (hrj.2.trans (dyadicPt_mono a b m (Nat.succ_le_of_lt hlt))) hr₀.1
          · exact not_lt_of_ge (hr₀.2.trans (dyadicPt_mono a b m (Nat.succ_le_of_lt hgt))) hrj.1
        simp only [hnot, ite_false]
      · intro hnot; exact absurd hj₀ hnot
    · push Not at hex
      rw [Finset.sum_eq_zero fun j hj ↦ by simp only [hex j hj, ite_false]]
      exact zero_le_one
  have hint : ∀ m, Integrable (diffQ m) ((nnvolume.restrict (Ioc a b)).prod P) := fun m ↦ by
    dsimp only [diffQ]
    refine hQ_prod.abs.bdd_mul (c := 1) ?_ (ae_of_all _ fun ⟨r, ω⟩ ↦ ?_)
    · refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
      have hs : MeasurableSet
          ((Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1))) ×ˢ (Set.univ : Set Ω)) :=
        measurableSet_Ioc.prod MeasurableSet.univ
      have h1 : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
          measurePairing (v (dyadicPt a b m j)) (X p.1 p.2))
          ((nnvolume.restrict (Ioc a b)).prod P) :=
        aestronglyMeasurable_uncurry_of_ae_continuous (μt := nnvolume.restrict (Ioc a b))
          (fun r ↦ hX.stronglyMeasurable_measurePairing (hv_cont _).measurable ⟨M, hv_bdd _⟩ r)
          (ae_of_all P (hX.2.2.2.2.2.1 (v (dyadicPt a b m j)) (hv_cont _) ⟨M, hv_bdd _⟩))
      have hterm := continuous_abs.comp_aestronglyMeasurable
        ((Real.continuous_exp.comp_aestronglyMeasurable h1.neg).sub
          (Real.continuous_exp.comp_aestronglyMeasurable hvX_am.neg))
      exact (hterm.indicator hs).congr (ae_of_all _ fun ⟨r, ω⟩ ↦ by simp [Set.indicator])
    · dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (hsum_le1 m r ω).1]
      exact (hsum_le1 m r ω).2
  refine ⟨hint, ?_⟩
  have hlim := tendsto_integral_of_dominated_convergence (F := diffQ) (f := fun _ ↦ (0 : ℝ))
    (fun p ↦ |Qval p|) (fun m ↦ (hint m).aestronglyMeasurable) hQ_prod.abs
    (fun m ↦ ae_of_all _ fun ⟨r, ω⟩ ↦ by
      dsimp only [diffQ]
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hsum_le1 m r ω).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hsum_le1 m r ω).2)
    (ae_of_all _ fun ⟨r, ω⟩ ↦ ?_)
  · simpa only [integral_zero] using hlim
  have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
  have hδ_lim : Tendsto (fun m : ℕ ↦ ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m ↦ Nat.le_of_lt Nat.lt_two_pow_self) tendsto_id))
  refine squeeze_zero (fun m ↦ mul_nonneg (hsum_le1 m r ω).1 (abs_nonneg _)) (fun m ↦ ?_)
    (by simpa [mul_zero] using
      (hδ_lim.const_mul (M₂ * (X r ω).real Set.univ)).mul_const |Qval (r, ω)|)
  dsimp only [diffQ]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  by_cases hex : ∃ j ∈ Finset.range (2 ^ m), r ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1))
  · obtain ⟨j₀, hj₀, hr₀⟩ := hex
    rw [Finset.sum_eq_single j₀]
    · simp only [hr₀, ite_true]
      refine (abs_exp_neg_sub_le (measurePairing_nonneg (hv_nn _))
        (measurePairing_nonneg (hv_nn _))).trans ?_
      rw [← measurePairing_sub (hv_cont _).measurable ⟨M, hv_bdd _⟩
        (hv_cont r).measurable ⟨M, hv_bdd r⟩]
      have hdist : |(dyadicPt a b m j₀ : ℝ) - (r : ℝ)| ≤
          ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ) := by
        have h1 : (dyadicPt a b m j₀ : ℝ) ≤ (r : ℝ) := hr₀.1.le
        have h2 : (r : ℝ) ≤ (dyadicPt a b m (j₀ + 1) : ℝ) := hr₀.2
        have h3 := dyadicPt_coe_sub hab (Finset.mem_range.mp hj₀)
        rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]; linarith
      exact (measurePairing_abs_le fun x ↦
        (hv_lip _ r x).trans (mul_le_mul_of_nonneg_left hdist hM₂_nn)).trans_eq (by push_cast; ring)
    · intro j _ hne
      have hnot : r ∉ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) := by
        intro hrj
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact not_lt_of_ge (hrj.2.trans (dyadicPt_mono a b m (Nat.succ_le_of_lt hlt))) hr₀.1
        · exact not_lt_of_ge (hr₀.2.trans (dyadicPt_mono a b m (Nat.succ_le_of_lt hgt))) hrj.1
      simp only [hnot, ite_false]
    · intro hnot; exact absurd hj₀ hnot
  · push Not at hex
    rw [Finset.sum_eq_zero fun j hj ↦ by simp only [hex j hj, ite_false]]
    have hba : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
    exact mul_nonneg (mul_nonneg hM₂_nn ENNReal.toReal_nonneg) (by positivity)

/-- Time-step + space-step identity on a single subinterval `Ioc s t`. -/
private lemma step_time_plus_space_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u) (hu_nn : ∀ x, 0 ≤ u x)
    {M M₂ M₄ : ℝ} (hM₂_nn : 0 ≤ M₂) (hM₄_nn : 0 ≤ M₄) (hM : ∀ x, |u x| ≤ M)
    {η : ℝ≥0} (hη : 0 < η) {b s t : ℝ≥0} (hst : s ≤ t) (htb : t ≤ b)
    (hv_c2 : ∀ r, IsBoundedC2 (heatSemigroupApply ((b - r) + η) u))
    (hv_Δc2 : ∀ r, IsBoundedC2 (Δ (heatSemigroupApply ((b - r) + η) u)))
    (hv_Δbdd : ∀ r x, |Δ (heatSemigroupApply ((b - r) + η) u) x| ≤ M₂)
    (hv_lip : ∀ r₁ r₂ x, |heatSemigroupApply ((b - r₁) + η) u x -
        heatSemigroupApply ((b - r₂) + η) u x| ≤ M₂ * |(r₁ : ℝ) - (r₂ : ℝ)|)
    (hv_Δlip : ∀ r₁ r₂ x, |Δ (heatSemigroupApply ((b - r₁) + η) u) x -
        Δ (heatSemigroupApply ((b - r₂) + η) u) x| ≤ M₄ * |(r₁ : ℝ) - (r₂ : ℝ)|)
    {Z : Ω → ℝ} (hZ_s : StronglyMeasurable[ℱ s] Z) {C_Z : ℝ} (hCZ_nn : 0 ≤ C_Z)
    (hCZ : ∀ ω, |Z ω| ≤ C_Z) :
    let v : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun r ↦ heatSemigroupApply ((b - r) + η) u
    let q : (EuclideanSpace ℝ (Fin d) → ℝ) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun f ν ↦ measurePairing (fun x ↦ (f x) ^ 2) ν + ∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν
    IntegrableOn (fun r ↦
        ∫ ω, Z ω * Real.exp (-measurePairing (v r) (X t ω)) * measurePairing (Δ (v r)) (X t ω) ∂P +
        ∫ ω, Z ω * Real.exp (-measurePairing (v s) (X r ω)) *
          (-measurePairing (Δ (v s)) (X r ω) + (1 / 2 : ℝ) * q (v s) (X r ω)) ∂P)
      (Ioc s t) nnvolume ∧
    ((∫ ω, Z ω * Real.exp (-measurePairing (v t) (X t ω)) ∂P -
        ∫ ω, Z ω * Real.exp (-measurePairing (v s) (X t ω)) ∂P) +
      (∫ ω, Z ω * Real.exp (-measurePairing (v s) (X t ω)) ∂P -
        ∫ ω, Z ω * Real.exp (-measurePairing (v s) (X s ω)) ∂P) =
      ∫ r in Ioc s t,
        (∫ ω, Z ω * Real.exp (-measurePairing (v r) (X t ω)) *
            measurePairing (Δ (v r)) (X t ω) ∂P +
          ∫ ω, Z ω * Real.exp (-measurePairing (v s) (X r ω)) *
            (-measurePairing (Δ (v s)) (X r ω) + (1 / 2 : ℝ) * q (v s) (X r ω)) ∂P) ∂nnvolume) := by
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let v : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun r ↦ heatSemigroupApply ((b - r) + η) u
  let q : (EuclideanSpace ℝ (Fin d) → ℝ) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun f ν ↦ measurePairing (fun x ↦ (f x) ^ 2) ν + ∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν
  have hv_nn : ∀ r x, 0 ≤ v r x := fun r x ↦ heatSemigroupApply_nonneg hu_nn _ x
  have hv_bdd : ∀ r x, |v r x| ≤ M := fun r x ↦ abs_heatSemigroupApply_le hM _ x
  have hZ_sm : StronglyMeasurable Z := hZ_s.mono (ℱ.le s)
  let G : ℝ≥0 → Ω → ℝ := fun r ω ↦
    Z ω * Real.exp (-measurePairing (v r) (X t ω)) * measurePairing (Δ (v r)) (X t ω)
  have hG_am : AEStronglyMeasurable (Function.uncurry G) ((nnvolume.restrict (Ioc s t)).prod P) :=
    aestronglyMeasurable_uncurry_of_ae_continuous
      (fun r ↦ (hZ_sm.mul (Real.continuous_exp.comp_stronglyMeasurable
        (hX.stronglyMeasurable_measurePairing (hv_c2 r).continuous.measurable ⟨M, hv_bdd r⟩ t).neg
          )).mul
        (hX.stronglyMeasurable_measurePairing (hv_Δc2 r).continuous.measurable ⟨M₂, hv_Δbdd r⟩ t))
      (ae_of_all _ fun ω ↦ by
        have : IsFiniteMeasure (X t ω) := hX.2.2.1 t ω
        have hc1 := continuous_measurePairing_of_lipschitz (X t ω) (fun r ↦ (hv_c2 r).continuous)
          hv_bdd hM₂_nn hv_lip
        have hc2 := continuous_measurePairing_of_lipschitz (X t ω) (fun r ↦ (hv_Δc2 r).continuous)
          hv_Δbdd hM₄_nn hv_Δlip
        exact (continuous_const.mul (Real.continuous_exp.comp hc1.neg)).mul hc2)
  have hY_t_int : Integrable (fun ω ↦ (X t ω).real Set.univ) P := by
    simpa [measurePairing_const_one] using
      ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 t).integrable
        one_le_two
  have hG_prod : Integrable (Function.uncurry G) ((nnvolume.restrict (Ioc s t)).prod P) := by
    have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ C_Z * M₂ * (X t p.2).real Set.univ)
        ((nnvolume.restrict (Ioc s t)).prod P) :=
      ((integrable_const (1 : ℝ)).mul_prod (hY_t_int.const_mul (C_Z * M₂))).congr
        (ae_of_all _ fun ⟨_, ω⟩ ↦ by simp)
    refine hdom.mono' hG_am (ae_of_all _ fun ⟨r, ω⟩ ↦ ?_)
    have : IsFiniteMeasure (X t ω) := hX.2.2.1 t ω
    simp only [Function.uncurry, G, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (measurePairing_nonneg (ν := X t ω) (hv_nn r)))
    exact (mul_le_mul (mul_le_mul (hCZ ω) hexp (Real.exp_pos _).le hCZ_nn)
      (measurePairing_abs_le (hv_Δbdd r)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hS_prod : Integrable (fun p : ℝ≥0 × Ω ↦
      Z p.2 * Real.exp (-measurePairing (v s) (X p.1 p.2)) *
        (-measurePairing (Δ (v s)) (X p.1 p.2) + (1 / 2 : ℝ) * q (v s) (X p.1 p.2)))
      ((nnvolume.restrict (Ioc s t)).prod P) := by
    have hY1_sub := (integrable_totalMass_and_sq_prod hX s t).1
    have hΔs := (hY1_sub.const_mul M₂).mono'
      (aestronglyMeasurable_uncurry_of_ae_continuous
        (fun r ↦ hX.stronglyMeasurable_measurePairing
          (hv_Δc2 s).continuous.measurable ⟨M₂, hv_Δbdd s⟩ r)
        (ae_of_all P (hX.2.2.2.2.2.1 (Δ (v s)) (hv_Δc2 s).continuous ⟨M₂, hv_Δbdd s⟩)))
      (ae_of_all _ fun ⟨r, ω⟩ ↦ by
        have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
        dsimp only [Function.uncurry]; rw [Real.norm_eq_abs]
        exact measurePairing_abs_le (hv_Δbdd s))
    have hqs := integrable_quadVar_integrand_prod hX hg (hv_c2 s).continuous ⟨M, hv_bdd s⟩ s t
    have hexps : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
        Z p.2 * Real.exp (-measurePairing (v s) (X p.1 p.2)))
        ((nnvolume.restrict (Ioc s t)).prod P) :=
      (hZ_sm.comp_measurable measurable_snd).aestronglyMeasurable.mul
        (Real.continuous_exp.comp_aestronglyMeasurable
          (aestronglyMeasurable_uncurry_of_ae_continuous
            (fun r ↦ hX.stronglyMeasurable_measurePairing
              (hv_c2 s).continuous.measurable ⟨M, hv_bdd s⟩ r)
            (ae_of_all P (hX.2.2.2.2.2.1 (v s) (hv_c2 s).continuous ⟨M, hv_bdd s⟩))).neg)
    exact (hΔs.neg.add (hqs.const_mul (1 / 2 : ℝ))).bdd_mul hexps
      (ae_of_all _ fun ⟨r, ω⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (hCZ ω)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (measurePairing_nonneg (hv_nn s))))
          (Real.exp_pos _).le hCZ_nn).trans (by linarith))
  refine ⟨hG_prod.integral_prod_left.add hS_prod.integral_prod_left, ?_⟩
  have htime :
      ∫ ω, Z ω * Real.exp (-measurePairing (v t) (X t ω)) ∂P -
        ∫ ω, Z ω * Real.exp (-measurePairing (v s) (X t ω)) ∂P =
      ∫ r in Ioc s t, ∫ ω, G r ω ∂P ∂nnvolume := by
    have hint_end : ∀ q0 : ℝ≥0, Integrable (fun ω ↦
        Z ω * Real.exp (-measurePairing (v q0) (X t ω))) P := fun q0 ↦
      Integrable.of_bound
        (hZ_sm.mul (Real.continuous_exp.comp_stronglyMeasurable
          (hX.stronglyMeasurable_measurePairing (hv_c2 q0).continuous.measurable
            ⟨M, hv_bdd q0⟩ t).neg)).aestronglyMeasurable C_Z
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul (hCZ ω) (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (measurePairing_nonneg (hv_nn q0))))
            (Real.exp_pos _).le hCZ_nn).trans (by linarith))
    rw [← integral_sub (hint_end t) (hint_end s)]
    have hpt : ∀ ω, Z ω * Real.exp (-measurePairing (v t) (X t ω)) -
        Z ω * Real.exp (-measurePairing (v s) (X t ω)) = ∫ r in Ioc s t, G r ω ∂nnvolume :=
      fun ω ↦ by
        have : IsFiniteMeasure (X t ω) := hX.2.2.1 t ω
        rw [← mul_sub, exp_neg_measurePairing_heatSemigroup_sub (X t ω) hu_cont hM hη hst htb,
          ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by simp only [G, v, mul_assoc]
    simp_rw [hpt]
    exact (integral_prod_symm _ hG_prod).symm.trans (integral_prod _ hG_prod)
  have hspace := hX.integral_mul_exp_neg_measurePairing_sub hg (hv_c2 s) (hv_nn s) hst hZ_s hCZ
  rw [htime, hspace]
  exact (integral_add hG_prod.integral_prod_left hS_prod.integral_prod_left).symm

/-- Regularized (`η > 0`) backward heat-flow exponential Itô identity. -/
private lemma integral_mul_exp_neg_heatFlow_reg
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u) (hu_nn : ∀ x, 0 ≤ u x)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x, |u x| ≤ M)
    {η : ℝ≥0} (hη : 0 < η)
    {a b : ℝ≥0} (hab : a ≤ b) {Z : Ω → ℝ} (hZ_meas : StronglyMeasurable[ℱ a] Z)
    {C_Z : ℝ} (hCZ_nn : 0 ≤ C_Z) (hCZ : ∀ ω, |Z ω| ≤ C_Z) :
    ∫ ω, Z ω * Real.exp (-measurePairing (heatSemigroupApply η u) (X b ω)) ∂P -
      ∫ ω, Z ω * Real.exp (-measurePairing (heatSemigroupApply ((b - a) + η) u) (X a ω)) ∂P =
      ∫ r in Ioc a b, (∫ ω, Z ω *
        Real.exp (-measurePairing (heatSemigroupApply ((b - r) + η) u) (X r ω)) *
        ((1 / 2 : ℝ) * (measurePairing (fun x ↦ (heatSemigroupApply ((b - r) + η) u x) ^ 2)
            (X r ω) +
          ∫ x, (∫ y, g (x, y) * heatSemigroupApply ((b - r) + η) u x *
            heatSemigroupApply ((b - r) + η) u y ∂(X r ω)) ∂(X r ω))) ∂P) ∂nnvolume := by
  have : IsProbabilityMeasure P := hX.1
  by_cases heq_ab : a = b
  · subst heq_ab; simp
  have hab_lt : a < b := lt_of_le_of_ne hab heq_ab
  have : IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨C_g, hCg⟩ := hg.2.1
  have hCg_nn : 0 ≤ C_g := (abs_nonneg (g 0)).trans (hCg 0)
  let η₃ : ℝ≥0 := η / 3
  have hη₃ : 0 < η₃ := div_pos hη (by norm_num)
  have hη_split : 2 * η₃ + η₃ = η := by
    have : (3 : ℝ≥0) ≠ 0 := by norm_num
    dsimp only [η₃]; rw [← add_one_mul, show (2 : ℝ≥0) + 1 = 3 by norm_num, mul_div_cancel₀ _ this]
  let w₁ := heatSemigroupApply η₃ u
  have hw₁ : IsBoundedC2 w₁ := isBoundedC2_heatSemigroupApply hη₃ hu_cont.measurable ⟨M, hM⟩
  obtain ⟨M₂₀, hM₂₀⟩ := hw₁.2.2.2
  set M₂ := max M₂₀ 0
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  have hM₂ : ∀ x, |Δ w₁ x| ≤ M₂ := fun x ↦ (hM₂₀ x).trans (le_max_left _ _)
  let w₂ := heatSemigroupApply η₃ (Δ w₁)
  have hw₂ : IsBoundedC2 w₂ :=
    isBoundedC2_heatSemigroupApply hη₃ hw₁.1.continuous_laplacian.measurable ⟨M₂, hM₂⟩
  obtain ⟨M₄₀, hM₄₀⟩ := hw₂.2.2.2
  set M₄ := max M₄₀ 0
  have hM₄_nn : 0 ≤ M₄ := le_max_right _ _
  have hM₄ : ∀ x, |Δ w₂ x| ≤ M₄ := fun x ↦ (hM₄₀ x).trans (le_max_left _ _)
  let v : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun r ↦ heatSemigroupApply ((b - r) + η) u
  have hv_eq_w1 : ∀ r, v r = heatSemigroupApply ((b - r) + 2 * η₃) w₁ := fun r ↦ by
    dsimp only [v, w₁]
    rw [← heatSemigroupApply_add_time hu_cont ⟨M, hM⟩ ((b - r) + 2 * η₃) η₃, add_assoc, hη_split]
  have hv_Δ_eq_w2 : ∀ r, Δ (v r) = heatSemigroupApply ((b - r) + η₃) w₂ := fun r ↦ by
    rw [hv_eq_w1 r, laplacian_heatSemigroupApply_of_isBoundedC2 hw₁]
    dsimp only [w₂]
    rw [← heatSemigroupApply_add_time hw₁.1.continuous_laplacian ⟨M₂, hM₂⟩ ((b - r) + η₃) η₃,
      add_assoc, two_mul]
  have hv_c2 : ∀ r, IsBoundedC2 (v r) := fun r ↦
    isBoundedC2_heatSemigroupApply (add_pos_of_nonneg_of_pos bot_le hη) hu_cont.measurable ⟨M, hM⟩
  have hv_Δc2 : ∀ r, IsBoundedC2 (Δ (v r)) := fun r ↦ by
    rw [hv_Δ_eq_w2 r]
    exact isBoundedC2_heatSemigroupApply (add_pos_of_nonneg_of_pos bot_le hη₃)
      hw₂.continuous.measurable ⟨M₂, abs_heatSemigroupApply_le hM₂ η₃⟩
  have hv_nn : ∀ r x, 0 ≤ v r x := fun r x ↦ heatSemigroupApply_nonneg hu_nn _ x
  have hv_bdd : ∀ r x, |v r x| ≤ M := fun r x ↦ abs_heatSemigroupApply_le hM _ x
  have hv_Δbdd : ∀ r x, |Δ (v r) x| ≤ M₂ := fun r x ↦ by
    rw [hv_eq_w1 r, laplacian_heatSemigroupApply_of_isBoundedC2 hw₁]
    exact abs_heatSemigroupApply_le hM₂ _ x
  have hv_ΔΔbdd : ∀ r x, |Δ (Δ (v r)) x| ≤ M₄ := fun r x ↦ by
    rw [hv_Δ_eq_w2 r, laplacian_heatSemigroupApply_of_isBoundedC2 hw₂]
    exact abs_heatSemigroupApply_le hM₄ _ x
  have hv_lip : ∀ r₁ r₂ x, |v r₁ x - v r₂ x| ≤ M₂ * |(r₁ : ℝ) - (r₂ : ℝ)| := fun r₁ r₂ x ↦ by
    rw [hv_eq_w1 r₁, hv_eq_w1 r₂]
    refine (heatSemigroupApply_abs_sub_le hw₁ hM₂ _ _ x).trans ?_
    have hd : |(((b - r₁) + 2 * η₃ : ℝ≥0) : ℝ) - (((b - r₂) + 2 * η₃ : ℝ≥0) : ℝ)| =
        |((b - r₁ : ℝ≥0) : ℝ) - ((b - r₂ : ℝ≥0) : ℝ)| := by simp [NNReal.coe_add]
    rw [hd]; exact mul_le_mul_of_nonneg_left (abs_coe_tsub_sub_le b r₁ r₂) hM₂_nn
  have hv_Δlip : ∀ r₁ r₂ x, |Δ (v r₁) x - Δ (v r₂) x| ≤ M₄ * |(r₁ : ℝ) - (r₂ : ℝ)| :=
    fun r₁ r₂ x ↦ by
      rw [hv_Δ_eq_w2 r₁, hv_Δ_eq_w2 r₂]
      refine (heatSemigroupApply_abs_sub_le hw₂ hM₄ _ _ x).trans ?_
      have hd : |(((b - r₁) + η₃ : ℝ≥0) : ℝ) - (((b - r₂) + η₃ : ℝ≥0) : ℝ)| =
          |((b - r₁ : ℝ≥0) : ℝ) - ((b - r₂ : ℝ≥0) : ℝ)| := by simp [NNReal.coe_add]
      rw [hd]; exact mul_le_mul_of_nonneg_left (abs_coe_tsub_sub_le b r₁ r₂) hM₄_nn
  let q : (EuclideanSpace ℝ (Fin d) → ℝ) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun f ν ↦ measurePairing (fun x ↦ (f x) ^ 2) ν + ∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν
  let Y : ℝ≥0 → Ω → ℝ := fun r ω ↦ (X r ω).real Set.univ
  have ⟨hY1_prod, hY2_prod⟩ := integrable_totalMass_and_sq_prod hX a b
  have hqv_am : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ q (v p.1) (X p.1 p.2))
      ((nnvolume.restrict (Ioc a b)).prod P) := by
    have hsq_lip : ∀ r₁ r₂ x, |(v r₁ x) ^ 2 - (v r₂ x) ^ 2| ≤
        (2 * M * M₂) * |(r₁ : ℝ) - (r₂ : ℝ)| := fun r₁ r₂ x ↦ by
      rw [show (v r₁ x) ^ 2 - (v r₂ x) ^ 2 = (v r₁ x - v r₂ x) * (v r₁ x + v r₂ x) by ring, abs_mul]
      have hsum : |v r₁ x + v r₂ x| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith [hv_bdd r₁ x, hv_bdd r₂ x])
      exact (mul_le_mul (hv_lip r₁ r₂ x) hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h1 := aestronglyMeasurable_uncurry_of_ae_continuous (μt := nnvolume.restrict (Ioc a b))
      (fun r ↦ hX.stronglyMeasurable_measurePairing ((hv_c2 r).continuous.measurable.pow_const 2)
        ⟨M ^ 2, fun x ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd r x) 2⟩ r)
      (ae_continuous_measurePairing_of_lipschitz hX (fun r ↦ (hv_c2 r).continuous.pow 2)
        (fun r x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd r x) 2)
        (by positivity) hsq_lip)
    exact h1.add (aestronglyMeasurable_timeDep_cov hX hg (μt := nnvolume.restrict (Ioc a b))
      (fun r ↦ (hv_c2 r).continuous) hv_bdd hM₂_nn hv_lip)
  have hqv_prod : Integrable (fun p : ℝ≥0 × Ω ↦ q (v p.1) (X p.1 p.2))
      ((nnvolume.restrict (Ioc a b)).prod P) :=
    ((hY1_prod.add (hY2_prod.const_mul C_g)).const_mul (M ^ 2)).mono' hqv_am
      (ae_of_all _ fun ⟨r, ω⟩ ↦ by
        have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
        dsimp only [Pi.add_apply, q]
        rw [Real.norm_eq_abs]
        have h1 : |measurePairing (fun x ↦ (v r x) ^ 2) (X r ω)| ≤ M ^ 2 * Y r ω :=
          measurePairing_abs_le fun x ↦ by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd r x) 2
        have h2 := abs_integral_integral_cov_le hCg_nn hCg (X r ω) (hv_bdd r)
        dsimp only [Y] at h1
        exact (abs_add_le _ _).trans (by linarith))
  have hvX_am : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ measurePairing (v p.1) (X p.1 p.2))
      ((nnvolume.restrict (Ioc a b)).prod P) :=
    aestronglyMeasurable_uncurry_of_ae_continuous (μt := nnvolume.restrict (Ioc a b))
      (fun r ↦ hX.stronglyMeasurable_measurePairing (hv_c2 r).continuous.measurable ⟨M, hv_bdd r⟩ r)
      (ae_continuous_measurePairing_of_lipschitz hX (fun r ↦ (hv_c2 r).continuous)
        hv_bdd hM₂_nn hv_lip)
  have hZ_sm : StronglyMeasurable Z := hZ_meas.mono (ℱ.le a)
  have hRHS_prod : Integrable (fun p : ℝ≥0 × Ω ↦
      Z p.2 * Real.exp (-measurePairing (v p.1) (X p.1 p.2)) *
        ((1 / 2 : ℝ) * q (v p.1) (X p.1 p.2)))
      ((nnvolume.restrict (Ioc a b)).prod P) :=
    (hqv_prod.const_mul (1 / 2 : ℝ)).bdd_mul (c := C_Z)
      ((hZ_sm.comp_measurable measurable_snd).aestronglyMeasurable.mul
        (Real.continuous_exp.comp_aestronglyMeasurable hvX_am.neg))
      (ae_of_all _ fun ⟨r, ω⟩ ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (hCZ ω)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (measurePairing_nonneg (hv_nn r))))
          (Real.exp_pos _).le hCZ_nn).trans (by linarith))
  let LHS : ℝ :=
    ∫ ω, Z ω * Real.exp (-measurePairing (heatSemigroupApply η u) (X b ω)) ∂P -
      ∫ ω, Z ω * Real.exp (-measurePairing (heatSemigroupApply ((b - a) + η) u) (X a ω)) ∂P
  let RHS : ℝ :=
    ∫ r in Ioc a b, (∫ ω, Z ω * Real.exp (-measurePairing (v r) (X r ω)) *
      ((1 / 2 : ℝ) * q (v r) (X r ω)) ∂P) ∂nnvolume
  change LHS = RHS
  suffices hzero : |LHS - RHS| ≤ 0 by linarith [abs_nonpos_iff.mp hzero]
  set E2 := ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P
  set K1 := 2 * M ^ 2 * (μ.real Set.univ + C_g * E2) + 2 * M₂ ^ 2 * E2 * (b : ℝ)
  set K2 := 2 * M₂ ^ 2 * (μ.real Set.univ + C_g * E2) + 2 * M₄ ^ 2 * E2 * (b : ℝ)
  let diffQ : ℕ → ℝ≥0 × Ω → ℝ := fun m p ↦
    (∑ j ∈ Finset.range (2 ^ m),
      if p.1 ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
        |Real.exp (-measurePairing (v (dyadicPt a b m j)) (X p.1 p.2)) -
          Real.exp (-measurePairing (v p.1) (X p.1 p.2))|
      else 0) * |q (v p.1) (X p.1 p.2)|
  have ⟨hdiffQ_int, hdiffQ_lim⟩ := diffQ_int_and_tendsto hX hM₂_nn (fun r ↦ (hv_c2 r).continuous)
    hv_nn hv_bdd hv_lip hab hvX_am hqv_prod
  have hbound_m : ∀ m : ℕ,
      let δ := ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)
      |LHS - RHS| ≤
        C_Z * ((b : ℝ) - (a : ℝ)) *
          ((M₂ ^ 2 * E2 + M₄ * μ.real Set.univ) * δ +
            (M₂ * Real.sqrt E2 * Real.sqrt K1 + Real.sqrt K2) * Real.sqrt δ) +
        C_Z * M * M₂ * (μ.real Set.univ + C_g * E2) * ((b : ℝ) - (a : ℝ)) * δ +
        (1 / 2 : ℝ) * C_Z * ∫ p, diffQ m p ∂((nnvolume.restrict (Ioc a b)).prod P) := by
    intro m
    let δ : ℝ := ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)
    have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) (by positivity)
    let t : ℕ → ℝ≥0 := dyadicPt a b m
    have hLHS_tele : LHS = ∑ j ∈ Finset.range (2 ^ m),
        ((∫ ω, Z ω * Real.exp (-measurePairing (v (t (j + 1))) (X (t (j + 1)) ω)) ∂P -
          ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X (t (j + 1)) ω)) ∂P) +
         (∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X (t (j + 1)) ω)) ∂P -
          ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X (t j) ω)) ∂P)) := by
      have hsimp : ∀ j,
          (∫ ω, Z ω * Real.exp (-measurePairing (v (t (j + 1))) (X (t (j + 1)) ω)) ∂P -
            ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X (t (j + 1)) ω)) ∂P) +
          (∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X (t (j + 1)) ω)) ∂P -
            ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X (t j) ω)) ∂P) =
          ∫ ω, Z ω * Real.exp (-measurePairing (v (t (j + 1))) (X (t (j + 1)) ω)) ∂P -
            ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X (t j) ω)) ∂P := fun j ↦ by ring
      simp_rw [hsimp]
      rw [Finset.sum_range_sub (fun j ↦
        ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X (t j) ω)) ∂P) (2 ^ m)]
      simp [LHS, v, t, dyadicPt_end hab m, dyadicPt_zero]
    have hRHS_split : RHS = ∑ j ∈ Finset.range (2 ^ m),
        ∫ r in Ioc (t j) (t (j + 1)),
          ∫ ω, Z ω * Real.exp (-measurePairing (v r) (X r ω)) *
            ((1 / 2 : ℝ) * q (v r) (X r ω)) ∂P ∂nnvolume :=
      (setIntegral_Ioc_dyadic_sum hab m hRHS_prod.integral_prod_left).symm
    rw [hLHS_tele, hRHS_split, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_bd : ∀ j ∈ Finset.range (2 ^ m),
        |((∫ ω, Z ω * Real.exp (-measurePairing (v (t (j + 1))) (X (t (j + 1)) ω)) ∂P -
            ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X (t (j + 1)) ω)) ∂P) +
           (∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X (t (j + 1)) ω)) ∂P -
            ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X (t j) ω)) ∂P)) -
          ∫ r in Ioc (t j) (t (j + 1)),
            ∫ ω, Z ω * Real.exp (-measurePairing (v r) (X r ω)) *
              ((1 / 2 : ℝ) * q (v r) (X r ω)) ∂P ∂nnvolume| ≤
        (C_Z * ((M₂ ^ 2 * E2 + M₄ * μ.real Set.univ) * δ +
            (M₂ * Real.sqrt E2 * Real.sqrt K1 + Real.sqrt K2) * Real.sqrt δ) +
          C_Z * M * M₂ * (μ.real Set.univ + C_g * E2) * δ) * δ +
        (1 / 2 : ℝ) * C_Z * ∫ r in Ioc (t j) (t (j + 1)),
          ∫ ω, diffQ m (r, ω) ∂P ∂nnvolume := fun j hj ↦ by
      have hj_le : t j ≤ t (j + 1) := dyadicPt_mono a b m (Nat.le_succ j)
      have hj_b : t (j + 1) ≤ b := dyadicPt_le hab m (j + 1)
      have ⟨hstep_j_int, hstep_eq⟩ := step_time_plus_space_eq hX hg hu_cont hu_nn hM₂_nn hM₄_nn hM
        hη hj_le hj_b hv_c2 hv_Δc2 hv_Δbdd hv_lip hv_Δlip
        (hZ_meas.mono (ℱ.mono (le_dyadicPt a b m j))) hCZ_nn hCZ
      rw [hstep_eq]
      have hlen : (nnvolume (Ioc (t j) (t (j + 1)))).toReal = δ := by
        rw [TauCeti.nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hj_le]
        exact dyadicPt_coe_sub hab (Finset.mem_range.mp hj)
      have : IsFiniteMeasure (nnvolume.restrict (Ioc (t j) (t (j + 1)))) :=
        ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      have hRHS_j_int := IntegrableOn.mono_set hRHS_prod.integral_prod_left
        (Ioc_subset_Ioc (le_dyadicPt a b m j) hj_b)
      have hdiffQ_j_int := IntegrableOn.mono_set (hdiffQ_int m).integral_prod_left
        (Ioc_subset_Ioc (le_dyadicPt a b m j) hj_b)
      rw [← integral_sub hstep_j_int hRHS_j_int]
      refine abs_integral_le_integral_abs.trans ?_
      set Cstep := C_Z * ((M₂ ^ 2 * E2 + M₄ * μ.real Set.univ) * δ +
          (M₂ * Real.sqrt E2 * Real.sqrt K1 + Real.sqrt K2) * Real.sqrt δ) +
        C_Z * M * M₂ * (μ.real Set.univ + C_g * E2) * δ
      have hle_r := integral_mono_ae (hstep_j_int.sub hRHS_j_int).abs
        ((integrable_const Cstep).add (hdiffQ_j_int.const_mul ((1 / 2 : ℝ) * C_Z))) ?_
      · dsimp only [Pi.sub_apply, Pi.add_apply] at hle_r
        rw [integral_add (integrable_const Cstep) (hdiffQ_j_int.const_mul ((1 / 2 : ℝ) * C_Z)),
          setIntegral_const, smul_eq_mul, Measure.real_def, show dyadicPt a b m j = t j from rfl,
          hlen, mul_comm δ Cstep, integral_const_mul] at hle_r
        exact hle_r
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr ↦ ?_)
        have hr_le_b : r ≤ b := hr.2.trans hj_b
        have hδ1 : (r : ℝ) - (t j : ℝ) ≤ δ := by
          linarith [dyadicPt_coe_sub hab (Finset.mem_range.mp hj),
            show (r : ℝ) ≤ (t (j + 1) : ℝ) from hr.2]
        have hδ2 : (t (j + 1) : ℝ) - (r : ℝ) ≤ δ := by
          linarith [dyadicPt_coe_sub hab (Finset.mem_range.mp hj),
            show (t j : ℝ) ≤ (r : ℝ) from hr.1.le]
        have hbnd_Zexp : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (q0 : ℝ≥0),
            Continuous f → (∀ x, 0 ≤ f x) → (∀ x, |f x| ≤ M) →
            AEStronglyMeasurable (fun ω ↦ Z ω * Real.exp (-measurePairing f (X q0 ω))) P ∧
            ∀ ω, ‖Z ω * Real.exp (-measurePairing f (X q0 ω))‖ ≤ C_Z :=
          fun f q0 hf hfnn hfb ↦ ⟨hZ_sm.aestronglyMeasurable.mul
            (Real.continuous_exp.comp_stronglyMeasurable
              (hX.stronglyMeasurable_measurePairing hf.measurable ⟨M, hfb⟩ q0).neg
                ).aestronglyMeasurable,
            fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact (mul_le_mul (hCZ ω) (Real.exp_le_one_iff.mpr
                (neg_nonpos.mpr (measurePairing_nonneg hfnn)))
                (Real.exp_pos _).le hCZ_nn).trans (by linarith)⟩
        have hI_A := ((hX.2.2.2.2.1 (Δ (v r)) (hv_Δc2 r).continuous.measurable
            ⟨M₂, hv_Δbdd r⟩).2 (t (j + 1))).integrable one_le_two |>.bdd_mul
          (hbnd_Zexp (v r) (t (j + 1)) (hv_c2 r).continuous (hv_nn r) (hv_bdd r)).1
          (ae_of_all _ (hbnd_Zexp (v r) (t (j + 1)) (hv_c2 r).continuous (hv_nn r) (hv_bdd r)).2)
        have hI_B : Integrable (fun ω ↦ Z ω * Real.exp (-measurePairing (v (t j)) (X r ω)) *
            (-measurePairing (Δ (v (t j))) (X r ω))) P :=
          (((hX.2.2.2.2.1 (Δ (v (t j))) (hv_Δc2 (t j)).continuous.measurable
              ⟨M₂, hv_Δbdd (t j)⟩).2 r).integrable one_le_two).neg.bdd_mul
            (hbnd_Zexp (v (t j)) r (hv_c2 (t j)).continuous (hv_nn (t j)) (hv_bdd (t j))).1
            (ae_of_all _ (hbnd_Zexp (v (t j)) r (hv_c2 (t j)).continuous
              (hv_nn (t j)) (hv_bdd (t j))).2)
        have hI_C := ((integrable_q_at_time hX hg hCg_nn hCg (hv_c2 (t j)).continuous
            (hv_bdd (t j)) r).const_mul (1 / 2 : ℝ)).bdd_mul
          (hbnd_Zexp (v (t j)) r (hv_c2 (t j)).continuous (hv_nn (t j)) (hv_bdd (t j))).1
          (ae_of_all _ (hbnd_Zexp (v (t j)) r (hv_c2 (t j)).continuous
            (hv_nn (t j)) (hv_bdd (t j))).2)
        have hI_D := ((integrable_q_at_time hX hg hCg_nn hCg (hv_c2 r).continuous
            (hv_bdd r) r).const_mul (1 / 2 : ℝ)).bdd_mul
          (hbnd_Zexp (v r) r (hv_c2 r).continuous (hv_nn r) (hv_bdd r)).1
          (ae_of_all _ (hbnd_Zexp (v r) r (hv_c2 r).continuous (hv_nn r) (hv_bdd r)).2)
        have hsplit_ω :
            (∫ ω, Z ω * Real.exp (-measurePairing (v r) (X (t (j + 1)) ω)) *
              measurePairing (Δ (v r)) (X (t (j + 1)) ω) ∂P +
            ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X r ω)) *
              (-measurePairing (Δ (v (t j))) (X r ω) + (1 / 2 : ℝ) * q (v (t j)) (X r ω)) ∂P) -
            ∫ ω, Z ω * Real.exp (-measurePairing (v r) (X r ω)) *
              ((1 / 2 : ℝ) * q (v r) (X r ω)) ∂P =
            ∫ ω, Z ω * (Real.exp (-measurePairing (v r) (X (t (j + 1)) ω)) *
                measurePairing (Δ (v r)) (X (t (j + 1)) ω) -
              Real.exp (-measurePairing (v (t j)) (X r ω)) *
                measurePairing (Δ (v (t j))) (X r ω)) ∂P +
            ∫ ω, (1 / 2 : ℝ) * Z ω *
              (Real.exp (-measurePairing (v (t j)) (X r ω)) * q (v (t j)) (X r ω) -
                Real.exp (-measurePairing (v r) (X r ω)) * q (v r) (X r ω)) ∂P := by
          have hS_eq : ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X r ω)) *
              (-measurePairing (Δ (v (t j))) (X r ω) + (1 / 2 : ℝ) * q (v (t j)) (X r ω)) ∂P =
              ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X r ω)) *
                (-measurePairing (Δ (v (t j))) (X r ω)) ∂P +
              ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X r ω)) *
                ((1 / 2 : ℝ) * q (v (t j)) (X r ω)) ∂P := by
            rw [← integral_add hI_B hI_C]; congr 1; ext ω; ring
          rw [hS_eq, show ∀ a1 a2 a3 a4 : ℝ, (a1 + (a2 + a3)) - a4 = (a1 + a2) + (a3 - a4)
            from fun _ _ _ _ ↦ by ring, ← integral_add hI_A hI_B, ← integral_sub hI_C hI_D]
          congr 1 <;> (congr 1; ext ω; ring)
        dsimp only [Pi.sub_apply, Pi.add_apply]
        change |((∫ ω, Z ω * Real.exp (-measurePairing (v r) (X (t (j + 1)) ω)) *
              measurePairing (Δ (v r)) (X (t (j + 1)) ω) ∂P +
            ∫ ω, Z ω * Real.exp (-measurePairing (v (t j)) (X r ω)) *
              (-measurePairing (Δ (v (t j))) (X r ω) + (1 / 2 : ℝ) * q (v (t j)) (X r ω)) ∂P) -
            ∫ ω, Z ω * Real.exp (-measurePairing (v r) (X r ω)) *
              ((1 / 2 : ℝ) * q (v r) (X r ω)) ∂P)| ≤
          Cstep + (1 / 2 : ℝ) * C_Z * ∫ ω, diffQ m (r, ω) ∂P
        rw [hsplit_ω]
        refine (abs_add_le _ _).trans ?_
        have hΔ_bd := abs_integral_errDelta_le hX hg hCg_nn hCg hM₂_nn hM₄_nn
          hv_c2 hv_Δc2 hv_nn hv_bdd hv_Δbdd hv_ΔΔbdd hv_lip hv_Δlip hZ_sm hCZ_nn hCZ
          hr.1.le hr.2 hj_b hδ_nn hδ1 hδ2
        have hdiffQ_eq : ∀ ω, diffQ m (r, ω) =
            |Real.exp (-measurePairing (v (t j)) (X r ω)) -
              Real.exp (-measurePairing (v r) (X r ω))| * |q (v r) (X r ω)| := fun ω ↦ by
          dsimp only [diffQ]
          rw [Finset.sum_eq_single j]
          · simp only [t, hr, ite_true]
          · intro j' _ hne
            have hnot : r ∉ Ioc (dyadicPt a b m j') (dyadicPt a b m (j' + 1)) := by
              intro hrj'
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · exact not_lt_of_ge (hrj'.2.trans (dyadicPt_mono a b m (Nat.succ_le_of_lt hlt))) hr.1
              · exact not_lt_of_ge (hr.2.trans (dyadicPt_mono a b m (Nat.succ_le_of_lt hgt))) hrj'.1
            simp only [hnot, ite_false]
          · intro hnot; exact absurd hj hnot
        have hdiffQ_ω_int : Integrable (fun ω ↦ diffQ m (r, ω)) P := by
          simp_rw [hdiffQ_eq]
          refine (integrable_q_at_time hX hg hCg_nn hCg (hv_c2 r).continuous
              (hv_bdd r) r).abs.bdd_mul (c := 1)
            (continuous_abs.comp_aestronglyMeasurable
              ((Real.continuous_exp.comp_stronglyMeasurable
                (hX.stronglyMeasurable_measurePairing (hv_c2 (t j)).continuous.measurable
                  ⟨M, hv_bdd (t j)⟩ r).neg).sub
              (Real.continuous_exp.comp_stronglyMeasurable
                (hX.stronglyMeasurable_measurePairing (hv_c2 r).continuous.measurable
                  ⟨M, hv_bdd r⟩ r).neg)).aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              have h1 := Real.exp_le_one_iff.mpr
                (neg_nonpos.mpr (measurePairing_nonneg (ν := X r ω) (hv_nn (t j))))
              have h2 := Real.exp_le_one_iff.mpr
                (neg_nonpos.mpr (measurePairing_nonneg (ν := X r ω) (hv_nn r)))
              rw [abs_le]
              constructor <;> linarith [Real.exp_pos (-measurePairing (v (t j)) (X r ω)),
                Real.exp_pos (-measurePairing (v r) (X r ω))])
        have hY_r_int : Integrable (Y r) P := by
          simpa [Y, measurePairing_const_one] using
            ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 r
              ).integrable one_le_two
        have hY2_r_int : Integrable (fun ω ↦ (Y r ω) ^ 2) P := by
          simpa [Y, measurePairing_const_one] using
            ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 r
              ).integrable_sq
        have hq_bd : |∫ ω, (1 / 2 : ℝ) * Z ω *
            (Real.exp (-measurePairing (v (t j)) (X r ω)) * q (v (t j)) (X r ω) -
              Real.exp (-measurePairing (v r) (X r ω)) * q (v r) (X r ω)) ∂P| ≤
            C_Z * M * M₂ * (μ.real Set.univ + C_g * E2) * δ +
              (1 / 2 : ℝ) * C_Z * ∫ ω, diffQ m (r, ω) ∂P := by
          have hqdiff_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * Z ω *
              (Real.exp (-measurePairing (v (t j)) (X r ω)) * q (v (t j)) (X r ω) -
                Real.exp (-measurePairing (v r) (X r ω)) * q (v r) (X r ω))) P :=
            (hI_C.sub hI_D).congr (ae_of_all _ fun ω ↦ by dsimp only [Pi.sub_apply, q]; ring)
          have hdom_q1 : Integrable (fun ω ↦
              C_Z * M * M₂ * δ * (Y r ω + C_g * (Y r ω) ^ 2)) P :=
            (hY_r_int.add (hY2_r_int.const_mul C_g)).const_mul (C_Z * M * M₂ * δ)
          have hdom_q : Integrable (fun ω ↦
              C_Z * M * M₂ * δ * (Y r ω + C_g * (Y r ω) ^ 2) +
                (1 / 2 : ℝ) * C_Z * diffQ m (r, ω)) P :=
            hdom_q1.add (hdiffQ_ω_int.const_mul ((1 / 2 : ℝ) * C_Z))
          have hle_q := abs_integral_le_integral_abs.trans
            (integral_mono hqdiff_int.abs hdom_q fun ω ↦ ?_)
          · rw [integral_add hdom_q1 (hdiffQ_ω_int.const_mul ((1 / 2 : ℝ) * C_Z)),
              integral_const_mul, integral_add hY_r_int (hY2_r_int.const_mul C_g),
              integral_const_mul, hX.integral_totalMass_eq r, integral_const_mul] at hle_q
            have hE2_r : ∫ ω, (Y r ω) ^ 2 ∂P ≤ E2 := hX.integral_totalMass_sq_le hr_le_b
            have h1 : C_Z * M * M₂ * δ * (μ.real Set.univ + C_g * ∫ ω, (Y r ω) ^ 2 ∂P) ≤
                C_Z * M * M₂ * (μ.real Set.univ + C_g * E2) * δ := by
              have : μ.real Set.univ + C_g * ∫ ω, (Y r ω) ^ 2 ∂P ≤
                  μ.real Set.univ + C_g * E2 := by nlinarith
              nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hCZ_nn hM_nn) hM₂_nn) hδ_nn]
            linarith
          · have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
            have hq_diff := abs_q_sub_le hg hCg_nn hCg (X r ω) (hv_c2 (t j)).continuous
              (hv_c2 r).continuous hM_nn (mul_nonneg hM₂_nn hδ_nn) (hv_bdd (t j)) (hv_bdd r)
              (fun x ↦ (hv_lip (t j) r x).trans (mul_le_mul_of_nonneg_left
                (by rw [abs_sub_comm, abs_of_nonneg
                      (sub_nonneg.mpr (show (t j : ℝ) ≤ (r : ℝ) from hr.1.le))]; exact hδ1)
                hM₂_nn))
            have hdecomp :
                Real.exp (-measurePairing (v (t j)) (X r ω)) * q (v (t j)) (X r ω) -
                  Real.exp (-measurePairing (v r) (X r ω)) * q (v r) (X r ω) =
                Real.exp (-measurePairing (v (t j)) (X r ω)) *
                  (q (v (t j)) (X r ω) - q (v r) (X r ω)) +
                (Real.exp (-measurePairing (v (t j)) (X r ω)) -
                  Real.exp (-measurePairing (v r) (X r ω))) * q (v r) (X r ω) := by ring
            rw [hdecomp, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hdiffQ_eq]
            have hexp1 := Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (measurePairing_nonneg (ν := X r ω) (hv_nn (t j))))
            have hinner : |Real.exp (-measurePairing (v (t j)) (X r ω)) *
                (q (v (t j)) (X r ω) - q (v r) (X r ω)) +
                (Real.exp (-measurePairing (v (t j)) (X r ω)) -
                  Real.exp (-measurePairing (v r) (X r ω))) * q (v r) (X r ω)| ≤
                2 * M * (M₂ * δ) * (Y r ω + C_g * (Y r ω) ^ 2) +
                |Real.exp (-measurePairing (v (t j)) (X r ω)) -
                  Real.exp (-measurePairing (v r) (X r ω))| * |q (v r) (X r ω)| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              linarith [mul_le_mul hexp1 hq_diff (abs_nonneg _) zero_le_one]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left (hCZ ω) (by norm_num)) hinner
              (abs_nonneg _) (by positivity)).trans_eq (by ring)
        linarith
    refine (Finset.sum_le_sum hterm_bd).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, setIntegral_Ioc_dyadic_sum hab m (hdiffQ_int m).integral_prod_left,
      ← integral_prod _ (hdiffQ_int m)]
    have hmul : ((2 ^ m : ℕ) : ℝ) * δ = (b : ℝ) - (a : ℝ) :=
      mul_div_cancel₀ _ (by positivity : ((2 ^ m : ℕ) : ℝ) ≠ 0)
    have hcalc : ((2 ^ m : ℕ) : ℝ) *
        ((C_Z * ((M₂ ^ 2 * E2 + M₄ * μ.real Set.univ) * δ +
            (M₂ * Real.sqrt E2 * Real.sqrt K1 + Real.sqrt K2) * Real.sqrt δ) +
          C_Z * M * M₂ * (μ.real Set.univ + C_g * E2) * δ) * δ) =
        C_Z * ((b : ℝ) - (a : ℝ)) *
          ((M₂ ^ 2 * E2 + M₄ * μ.real Set.univ) * δ +
            (M₂ * Real.sqrt E2 * Real.sqrt K1 + Real.sqrt K2) * Real.sqrt δ) +
        C_Z * M * M₂ * (μ.real Set.univ + C_g * E2) * ((b : ℝ) - (a : ℝ)) * δ := by
      have h1 : ((2 ^ m : ℕ) : ℝ) * ((C_Z * ((M₂ ^ 2 * E2 + M₄ * μ.real Set.univ) * δ +
          (M₂ * Real.sqrt E2 * Real.sqrt K1 + Real.sqrt K2) * Real.sqrt δ) +
          C_Z * M * M₂ * (μ.real Set.univ + C_g * E2) * δ) * δ) =
        (C_Z * ((M₂ ^ 2 * E2 + M₄ * μ.real Set.univ) * δ +
          (M₂ * Real.sqrt E2 * Real.sqrt K1 + Real.sqrt K2) * Real.sqrt δ) +
          C_Z * M * M₂ * (μ.real Set.univ + C_g * E2) * δ) * (((2 ^ m : ℕ) : ℝ) * δ) := by ring
      rw [h1, hmul]; ring
    linarith
  have hδ_lim : Tendsto (fun m : ℕ ↦ ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m ↦ Nat.le_of_lt Nat.lt_two_pow_self) tendsto_id))
  have hsq_δ : Tendsto (fun m : ℕ ↦ Real.sqrt (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hδ_lim)
  have hlim_rhs : Tendsto (fun m : ℕ ↦
      C_Z * ((b : ℝ) - (a : ℝ)) *
        ((M₂ ^ 2 * E2 + M₄ * μ.real Set.univ) * (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) +
          (M₂ * Real.sqrt E2 * Real.sqrt K1 + Real.sqrt K2) *
            Real.sqrt (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ))) +
      C_Z * M * M₂ * (μ.real Set.univ + C_g * E2) * ((b : ℝ) - (a : ℝ)) *
        (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) +
      (1 / 2 : ℝ) * C_Z * ∫ p, diffQ m p ∂((nnvolume.restrict (Ioc a b)).prod P))
      atTop (𝓝 0) := by
    have h1 := ((hδ_lim.const_mul (M₂ ^ 2 * E2 + M₄ * μ.real Set.univ)).add
      (hsq_δ.const_mul (M₂ * Real.sqrt E2 * Real.sqrt K1 + Real.sqrt K2))).const_mul
      (C_Z * ((b : ℝ) - (a : ℝ)))
    have h2 := hδ_lim.const_mul (C_Z * M * M₂ * (μ.real Set.univ + C_g * E2) * ((b : ℝ) - (a : ℝ)))
    have h3 := hdiffQ_lim.const_mul ((1 / 2 : ℝ) * C_Z)
    simpa only [add_zero, mul_zero] using (h1.add h2).add h3
  exact ge_of_tendsto hlim_rhs (Eventually.of_forall hbound_m)

end RegularizedHeatFlow

section MainHeatFlowIto

variable {d : ℕ}

/-- **Backward heat-flow exponential Itô identity** for any solution `X` of
`IsSuperprocessMartingaleSolution ℱ P μ g X`, bounded continuous nonnegative `u`, `a ≤ b`,
and bounded `ℱ_a`-measurable weight `Z`. -/
theorem IsSuperprocessMartingaleSolution.integral_mul_exp_neg_heatFlow_sub
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u) (hu_nn : ∀ x, 0 ≤ u x)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M)
    {a b : ℝ≥0} (hab : a ≤ b) {Z : Ω → ℝ} (hZ_meas : StronglyMeasurable[ℱ a] Z)
    {C_Z : ℝ} (hCZ : ∀ ω, |Z ω| ≤ C_Z) :
    ∫ ω, Z ω * Real.exp (-measurePairing u (X b ω)) ∂P -
      ∫ ω, Z ω * Real.exp (-measurePairing (heatSemigroupApply (b - a) u) (X a ω)) ∂P =
      ∫ r in Ioc a b, (∫ ω, Z ω *
        Real.exp (-measurePairing (heatSemigroupApply (b - r) u) (X r ω)) *
        ((1 / 2 : ℝ) * (measurePairing (fun x ↦ (heatSemigroupApply (b - r) u x) ^ 2) (X r ω) +
          ∫ x, (∫ y, g (x, y) * heatSemigroupApply (b - r) u x *
            heatSemigroupApply (b - r) u y ∂(X r ω)) ∂(X r ω))) ∂P) ∂nnvolume := by
  have : IsProbabilityMeasure P := hX.1
  have hM_nn : 0 ≤ M := (abs_nonneg (u 0)).trans (hM 0)
  have hCZ_nn : 0 ≤ C_Z := by
    by_cases hΩ : Nonempty Ω
    · exact (abs_nonneg (Z hΩ.some)).trans (hCZ hΩ.some)
    · exfalso
      have h0 : P Set.univ = 0 := by
        rw [show (Set.univ : Set Ω) = ∅ from eq_empty_of_forall_notMem fun ω _ ↦ hΩ ⟨ω⟩,
          measure_empty]
      exact one_ne_zero (measure_univ.symm.trans h0)
  have : IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨C_g, hCg⟩ := hg.2.1
  have hCg_nn : 0 ≤ C_g := (abs_nonneg (g 0)).trans (hCg 0)
  have hZ_sm : StronglyMeasurable Z := hZ_meas.mono (ℱ.le a)
  let η : ℕ → ℝ≥0 := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by change (0 : ℝ) < 1 / ((k : ℝ) + 1); positivity
  have hη_lim : Tendsto (fun k : ℕ ↦ (η k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hPt_lim : ∀ (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun k ↦ heatSemigroupApply (s + η k) u x) atTop (𝓝 (heatSemigroupApply s u x)) :=
    fun s x ↦ by
      simp_rw [heatSemigroupApply_eq_heatCauchyPotential, NNReal.coe_add]
      have hc : Continuous (fun t : ℝ ↦ TauCeti.heatCauchyPotential u t x) :=
        (TauCeti.continuous_heatCauchyPotential hu_cont
          (fun y ↦ by simpa only [Real.norm_eq_abs] using hM y)).comp
          (continuous_id.prodMk continuous_const)
      exact hc.continuousAt.tendsto.comp
        (by simpa [add_zero] using tendsto_const_nhds.add hη_lim)
  have hpair_lim : ∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), [IsFiniteMeasure ν] →
      Tendsto (fun k ↦ measurePairing (heatSemigroupApply (s + η k) u) ν) atTop
        (𝓝 (measurePairing (heatSemigroupApply s u) ν)) := fun s ν _ ↦
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun k ↦ (isBoundedC2_heatSemigroupApply (add_pos_of_nonneg_of_pos bot_le (hη_pos k))
        hu_cont.measurable ⟨M, hM⟩).continuous.aestronglyMeasurable)
      (integrable_const M)
      (fun k ↦ ae_of_all _ fun x ↦ by
        simpa only [Real.norm_eq_abs] using abs_heatSemigroupApply_le hM (s + η k) x)
      (ae_of_all _ fun x ↦ hPt_lim s x)
  have hLHS1 : Tendsto (fun k ↦
      ∫ ω, Z ω * Real.exp (-measurePairing (heatSemigroupApply (η k) u) (X b ω)) ∂P)
      atTop (𝓝 (∫ ω, Z ω * Real.exp (-measurePairing u (X b ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_Z)
      (fun k ↦ (hZ_sm.mul (Real.continuous_exp.comp_stronglyMeasurable
        (hX.stronglyMeasurable_measurePairing (isBoundedC2_heatSemigroupApply (hη_pos k)
          hu_cont.measurable ⟨M, hM⟩).continuous.measurable
          ⟨M, abs_heatSemigroupApply_le hM (η k)⟩ b).neg)).aestronglyMeasurable)
      (integrable_const C_Z)
      (fun k ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (hCZ ω) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (measurePairing_nonneg (heatSemigroupApply_nonneg hu_nn (η k)))))
          (Real.exp_pos _).le hCZ_nn).trans (by linarith))
      (ae_of_all _ fun ω ↦ by
        have : IsFiniteMeasure (X b ω) := hX.2.2.1 b ω
        have h1 := hpair_lim 0 (X b ω)
        have h0 : heatSemigroupApply 0 u = u := by ext x; exact heatSemigroupApply_zero u x
        simp only [zero_add, h0] at h1
        exact (Real.continuous_exp.continuousAt.tendsto.comp h1.neg).const_mul (Z ω))
  have hLHS2 : Tendsto (fun k ↦
      ∫ ω, Z ω * Real.exp (-measurePairing (heatSemigroupApply ((b - a) + η k) u) (X a ω)) ∂P)
      atTop (𝓝 (∫ ω, Z ω * Real.exp (-measurePairing (heatSemigroupApply (b - a) u) (X a ω)) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C_Z)
      (fun k ↦ (hZ_sm.mul (Real.continuous_exp.comp_stronglyMeasurable
        (hX.stronglyMeasurable_measurePairing (isBoundedC2_heatSemigroupApply
          (add_pos_of_nonneg_of_pos bot_le (hη_pos k)) hu_cont.measurable ⟨M, hM⟩
          ).continuous.measurable ⟨M, abs_heatSemigroupApply_le hM _⟩ a).neg)).aestronglyMeasurable)
      (integrable_const C_Z)
      (fun k ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (hCZ ω) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (measurePairing_nonneg (heatSemigroupApply_nonneg hu_nn _))))
          (Real.exp_pos _).le hCZ_nn).trans (by linarith))
      (ae_of_all _ fun ω ↦ by
        have : IsFiniteMeasure (X a ω) := hX.2.2.1 a ω
        exact (Real.continuous_exp.continuousAt.tendsto.comp
          (hpair_lim (b - a) (X a ω)).neg).const_mul (Z ω))
  let q : (EuclideanSpace ℝ (Fin d) → ℝ) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun f ν ↦ measurePairing (fun x ↦ (f x) ^ 2) ν + ∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν
  let Φk : ℕ → ℝ≥0 × Ω → ℝ := fun k p ↦
    Z p.2 * Real.exp (-measurePairing (heatSemigroupApply ((b - p.1) + η k) u) (X p.1 p.2)) *
      ((1 / 2 : ℝ) * q (heatSemigroupApply ((b - p.1) + η k) u) (X p.1 p.2))
  let Φ : ℝ≥0 × Ω → ℝ := fun p ↦
    Z p.2 * Real.exp (-measurePairing (heatSemigroupApply (b - p.1) u) (X p.1 p.2)) *
      ((1 / 2 : ℝ) * q (heatSemigroupApply (b - p.1) u) (X p.1 p.2))
  have ⟨hY1_prod, hY2_prod⟩ := integrable_totalMass_and_sq_prod hX a b
  let bound : ℝ≥0 × Ω → ℝ := fun p ↦
    C_Z * ((1 / 2 : ℝ) * (M ^ 2 * ((X p.1 p.2).real Set.univ +
      C_g * ((X p.1 p.2).real Set.univ) ^ 2)))
  have hbound_int : Integrable bound ((nnvolume.restrict (Ioc a b)).prod P) :=
    (((hY1_prod.add (hY2_prod.const_mul C_g)).const_mul (M ^ 2)).const_mul
      (1 / 2 : ℝ)).const_mul C_Z
  have hΦk_am : ∀ k, AEStronglyMeasurable (Φk k)
      ((nnvolume.restrict (Ioc a b)).prod P) := fun k ↦ by
    let w := heatSemigroupApply (η k / 2) u
    have hw : IsBoundedC2 w :=
      isBoundedC2_heatSemigroupApply (half_pos (hη_pos k)) hu_cont.measurable ⟨M, hM⟩
    obtain ⟨M₂₀, hM₂₀⟩ := hw.2.2.2
    set M₂ := max M₂₀ 0
    have hM₂ : ∀ x, |Δ w x| ≤ M₂ := fun x ↦ (hM₂₀ x).trans (le_max_left _ _)
    let vk : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun r ↦ heatSemigroupApply ((b - r) + η k) u
    have hvk_c2 : ∀ r, IsBoundedC2 (vk r) := fun r ↦
      isBoundedC2_heatSemigroupApply (add_pos_of_nonneg_of_pos bot_le (hη_pos k))
        hu_cont.measurable ⟨M, hM⟩
    have hvk_bdd : ∀ r x, |vk r x| ≤ M := fun r x ↦ abs_heatSemigroupApply_le hM _ x
    have hvk_lip : ∀ r₁ r₂ x, |vk r₁ x - vk r₂ x| ≤ M₂ * |(r₁ : ℝ) - (r₂ : ℝ)| := fun r₁ r₂ x ↦ by
      have heq : ∀ r, vk r = heatSemigroupApply ((b - r) + η k / 2) w := fun r ↦ by
        dsimp only [vk, w]
        rw [← heatSemigroupApply_add_time hu_cont ⟨M, hM⟩ _ _, add_assoc, add_halves]
      rw [heq r₁, heq r₂]
      refine (heatSemigroupApply_abs_sub_le hw hM₂ _ _ x).trans ?_
      have hd : |(((b - r₁) + η k / 2 : ℝ≥0) : ℝ) - (((b - r₂) + η k / 2 : ℝ≥0) : ℝ)| =
          |((b - r₁ : ℝ≥0) : ℝ) - ((b - r₂ : ℝ≥0) : ℝ)| := by simp [NNReal.coe_add]
      rw [hd]; exact mul_le_mul_of_nonneg_left (abs_coe_tsub_sub_le b r₁ r₂) (le_max_right _ _)
    have h1 := aestronglyMeasurable_uncurry_of_ae_continuous (μt := nnvolume.restrict (Ioc a b))
      (fun r ↦ hX.stronglyMeasurable_measurePairing (hvk_c2 r).continuous.measurable
        ⟨M, hvk_bdd r⟩ r)
      (ae_continuous_measurePairing_of_lipschitz hX (fun r ↦ (hvk_c2 r).continuous)
        hvk_bdd (le_max_right _ _) hvk_lip)
    have hsq_lip : ∀ r₁ r₂ x, |(vk r₁ x) ^ 2 - (vk r₂ x) ^ 2| ≤
        (2 * M * M₂) * |(r₁ : ℝ) - (r₂ : ℝ)| := fun r₁ r₂ x ↦ by
      rw [show (vk r₁ x) ^ 2 - (vk r₂ x) ^ 2 = (vk r₁ x - vk r₂ x) * (vk r₁ x + vk r₂ x) by ring,
        abs_mul]
      have hsum : |vk r₁ x + vk r₂ x| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith [hvk_bdd r₁ x, hvk_bdd r₂ x])
      exact (mul_le_mul (hvk_lip r₁ r₂ x) hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 := aestronglyMeasurable_uncurry_of_ae_continuous (μt := nnvolume.restrict (Ioc a b))
      (fun r ↦ hX.stronglyMeasurable_measurePairing ((hvk_c2 r).continuous.measurable.pow_const 2)
        ⟨M ^ 2, fun x ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hvk_bdd r x) 2⟩ r)
      (ae_continuous_measurePairing_of_lipschitz hX (fun r ↦ (hvk_c2 r).continuous.pow 2)
        (fun r x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hvk_bdd r x) 2)
        (by positivity) hsq_lip)
    have h3 := aestronglyMeasurable_timeDep_cov hX hg (μt := nnvolume.restrict (Ioc a b))
      (fun r ↦ (hvk_c2 r).continuous) hvk_bdd (le_max_right _ _) hvk_lip
    exact ((hZ_sm.comp_measurable measurable_snd).aestronglyMeasurable.mul
      (Real.continuous_exp.comp_aestronglyMeasurable h1.neg)).mul
      ((h2.add h3).const_mul (1 / 2 : ℝ))
  have hΦ_bd_gen : ∀ (s : ℝ≥0) (r : ℝ≥0) (ω : Ω),
      Continuous (heatSemigroupApply s u) →
      ‖Z ω * Real.exp (-measurePairing (heatSemigroupApply s u) (X r ω)) *
        ((1 / 2 : ℝ) * q (heatSemigroupApply s u) (X r ω))‖ ≤ bound (r, ω) := fun s r ω _ ↦ by
    have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    simp only [bound, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hexp := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (measurePairing_nonneg (ν := X r ω) (heatSemigroupApply_nonneg hu_nn s)))
    have h1 : |measurePairing (fun x ↦ (heatSemigroupApply s u x) ^ 2) (X r ω)| ≤
        M ^ 2 * (X r ω).real Set.univ :=
      measurePairing_abs_le fun x ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_heatSemigroupApply_le hM s x) 2
    have h2 := abs_integral_integral_cov_le hCg_nn hCg (X r ω) (abs_heatSemigroupApply_le hM s)
    have hq_le : |q (heatSemigroupApply s u) (X r ω)| ≤
        M ^ 2 * ((X r ω).real Set.univ + C_g * ((X r ω).real Set.univ) ^ 2) :=
      (abs_add_le _ _).trans (by linarith)
    exact (mul_le_mul (mul_le_mul (hCZ ω) hexp (Real.exp_pos _).le hCZ_nn)
      (mul_le_mul_of_nonneg_left hq_le (by norm_num)) (by positivity) (by positivity)).trans_eq
      (by ring)
  have hu_s_cont : ∀ s : ℝ≥0, Continuous (heatSemigroupApply s u) := fun s ↦
    ((TauCeti.continuous_heatCauchyPotential hu_cont
      (fun y ↦ by simpa only [Real.norm_eq_abs] using hM y)).comp
      (continuous_const (y := (s : ℝ)).prodMk continuous_id)).congr fun x ↦
      (heatSemigroupApply_eq_heatCauchyPotential s u x).symm
  have hΦk_le : ∀ k, ∀ᵐ p ∂((nnvolume.restrict (Ioc a b)).prod P), ‖Φk k p‖ ≤ bound p :=
    fun k ↦ ae_of_all _ fun ⟨r, ω⟩ ↦ hΦ_bd_gen ((b - r) + η k) r ω (hu_s_cont _)
  have hΦk_pt : ∀ᵐ p ∂((nnvolume.restrict (Ioc a b)).prod P),
      Tendsto (fun k ↦ Φk k p) atTop (𝓝 (Φ p)) := ae_of_all _ fun ⟨r, ω⟩ ↦ by
    have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    have h1 := Real.continuous_exp.continuousAt.tendsto.comp (hpair_lim (b - r) (X r ω)).neg
    have h2 : Tendsto (fun k ↦
        measurePairing (fun x ↦ (heatSemigroupApply ((b - r) + η k) u x) ^ 2) (X r ω))
        atTop (𝓝 (measurePairing (fun x ↦ (heatSemigroupApply (b - r) u x) ^ 2) (X r ω))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
        (fun k ↦ ((continuous_pow 2).comp (hu_s_cont _)).aestronglyMeasurable)
        (integrable_const (M ^ 2))
        (fun k ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_heatSemigroupApply_le hM _ x) 2)
        (ae_of_all _ fun x ↦ (hPt_lim (b - r) x).pow 2)
    have hint_g : ∀ s : ℝ≥0, Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          g p * heatSemigroupApply s u p.1 * heatSemigroupApply s u p.2)
        ((X r ω).prod (X r ω)) := fun s ↦
      Integrable.of_bound
        ((hg.1.measurable.mul ((hu_s_cont s).measurable.comp measurable_fst)).mul
          ((hu_s_cont s).measurable.comp measurable_snd)).aestronglyMeasurable (C_g * M * M)
        (ae_of_all _ fun ⟨x, y⟩ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hCg (x, y)) (abs_heatSemigroupApply_le hM s x)
            (abs_nonneg _) hCg_nn) (abs_heatSemigroupApply_le hM s y)
            (abs_nonneg _) (by positivity))
    have h3 : Tendsto (fun k ↦
        ∫ x, (∫ y, g (x, y) * heatSemigroupApply ((b - r) + η k) u x *
          heatSemigroupApply ((b - r) + η k) u y ∂(X r ω)) ∂(X r ω))
        atTop (𝓝 (∫ x, (∫ y, g (x, y) * heatSemigroupApply (b - r) u x *
          heatSemigroupApply (b - r) u y ∂(X r ω)) ∂(X r ω))) := by
      simp_rw [← integral_prod _ (hint_g _)]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ C_g * M * M)
        (fun k ↦ (hint_g _).aestronglyMeasurable) (integrable_const _)
        (fun k ↦ ae_of_all _ fun ⟨x, y⟩ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hCg (x, y)) (abs_heatSemigroupApply_le hM _ x)
            (abs_nonneg _) hCg_nn) (abs_heatSemigroupApply_le hM _ y)
            (abs_nonneg _) (by positivity))
        (ae_of_all _ fun ⟨x, y⟩ ↦
          ((hPt_lim (b - r) x).const_mul (g (x, y))).mul (hPt_lim (b - r) y))
    exact (h1.const_mul (Z ω)).mul ((h2.add h3).const_mul (1 / 2 : ℝ))
  have hΦk_int : ∀ k, Integrable (Φk k) ((nnvolume.restrict (Ioc a b)).prod P) := fun k ↦
    hbound_int.mono' (hΦk_am k) (hΦk_le k)
  have hΦ_int : Integrable Φ ((nnvolume.restrict (Ioc a b)).prod P) :=
    hbound_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop hΦk_am hΦk_pt)
      (ae_of_all _ fun ⟨r, ω⟩ ↦ hΦ_bd_gen (b - r) r ω (hu_s_cont _))
  have hRHS_lim : Tendsto (fun k ↦ ∫ p, Φk k p ∂((nnvolume.restrict (Ioc a b)).prod P))
      atTop (𝓝 (∫ p, Φ p ∂((nnvolume.restrict (Ioc a b)).prod P))) :=
    tendsto_integral_of_dominated_convergence bound hΦk_am hbound_int hΦk_le hΦk_pt
  have heq_k : ∀ k,
      (∫ ω, Z ω * Real.exp (-measurePairing (heatSemigroupApply (η k) u) (X b ω)) ∂P -
        ∫ ω, Z ω * Real.exp (-measurePairing (heatSemigroupApply ((b - a) + η k) u) (X a ω)) ∂P) =
      ∫ p, Φk k p ∂((nnvolume.restrict (Ioc a b)).prod P) := fun k ↦ by
    rw [integral_prod _ (hΦk_int k)]
    exact integral_mul_exp_neg_heatFlow_reg hX hg hu_cont hu_nn hM_nn hM (hη_pos k) hab hZ_meas
      hCZ_nn hCZ
  rw [← integral_prod _ hΦ_int]
  exact tendsto_nhds_unique ((hLHS1.sub hLHS2).congr heq_k) hRHS_lim

end MainHeatFlowIto

end ProbabilityTheory
