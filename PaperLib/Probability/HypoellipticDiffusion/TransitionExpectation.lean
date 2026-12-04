module

public import PaperLib.Probability.HypoellipticDiffusion.TransitionDensity

/-!
# Polynomial-Growth Expectation Transfer, Time-Continuity, and Lifted Fourier Dynkin Identities

This module establishes polynomial-growth expectation transfer for `B.evolvedMeasure f₀ t` at every
`t ≥ 0`, proves continuity of `t ↦ ∫ y, G y ∂(B.evolvedMeasure f₀ t)` on `[0, ∞)` (and hence
`IntegrableOn` on every compact horizon `[0, t]`), and lifts the conditional Gaussian cosine and
sine characteristic-function Itô–Dynkin identities to `B.evolvedMeasure f₀ t`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
  PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion Filter Set Finset Topology TauCeti
  TauCeti.Probability
open scoped NNReal ENNReal Matrix BigOperators

namespace ProbabilityTheory

/-! ### Section 1: Polynomial-Growth Expectation Transfer and Time-Continuity on `[0, ∞)` -/

section PolynomialExpectationAndContinuity

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Uniform-in-`(t ≤ T, ω)` polynomial bound on the conditional Gaussian expectation of a
polynomial-growth observable `G`. -/
private lemma exists_condExpect_poly_bound
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {G : (ι → ℝ) → ℝ} (hG_poly : HasPolynomialGrowth G) (T : ℝ≥0) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, t ≤ T →
        (∀ x : ι → ℝ, ‖G x‖ ≤ C * (1 + ‖x‖ ^ k)) ∧
        ∀ (hC : (covMat B t ω).PosDef) (x : ι → ℝ),
          ∫ z, ‖G (B.condMean t ω x + (posDefFactor hC).mulVec z)‖ ∂(gaussianRefMeasure ι 1) ≤
            C * (1 + ‖x‖ ^ k) := by
  rw [hasPolynomialGrowth_iff] at hG_poly
  obtain ⟨K, k, hK_nn, hG_bd⟩ := hG_poly
  obtain ⟨KF, hKF_nn, hKF⟩ := B.exists_forcingIntegral_dot_le_mul_sq T
  let Mmax : ℝ := max (B.TMinus : ℝ) (B.TPlus : ℝ)
  have hMmax_nn : 0 ≤ Mmax := le_trans B.TMinus.coe_nonneg (le_max_left _ _)
  let d : ℕ := Fintype.card ι
  let CF : ℝ := 4 * (KF * (T : ℝ) ^ 2)
  have hCF_nn : 0 ≤ CF := by positivity
  let α : ℝ := 1 + CF + 4 * (d : ℝ) + 2 * Mmax * (d : ℝ)
  have hα_ge : 1 ≤ α := by
    dsimp only [α]
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith [mul_nonneg hMmax_nn hd]
  have hsq_bound (ω : MultiWienerSpace κ) (t : ℝ≥0) (ht : t ≤ T)
      (hΦ : ∀ v, dotProduct ((flowMat B t ω).mulVec v) ((flowMat B t ω).mulVec v) ≤
        dotProduct v v)
      (hC : (covMat B t ω).PosDef)
      (hCov : ∀ v, dotProduct v ((covMat B t ω).mulVec v) ≤ Mmax * dotProduct v v)
      (x z : ι → ℝ) :
      ‖B.condMean t ω x + (posDefFactor hC).mulVec z‖ ≤
        Real.sqrt α * (1 + ‖x‖ + ‖z‖) := by
    have h1 : ‖B.condMean t ω x + (posDefFactor hC).mulVec z‖ ^ 2 ≤
        dotProduct (B.condMean t ω x + (posDefFactor hC).mulVec z)
          (B.condMean t ω x + (posDefFactor hC).mulVec z) :=
      norm_sq_le_dotProduct_self _
    have h2 : dotProduct (B.condMean t ω x + (posDefFactor hC).mulVec z)
          (B.condMean t ω x + (posDefFactor hC).mulVec z) ≤
        2 * dotProduct (B.condMean t ω x) (B.condMean t ω x) +
          2 * dotProduct ((posDefFactor hC).mulVec z) ((posDefFactor hC).mulVec z) := by
      simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith [sq_nonneg (B.condMean t ω x i - (posDefFactor hC).mulVec z i)]
    have h3 : dotProduct (B.condMean t ω x) (B.condMean t ω x) ≤
        2 * dotProduct x x + 2 * (KF * (T : ℝ) ^ 2) := by
      have h4 : dotProduct (B.condMean t ω x) (B.condMean t ω x) ≤
          dotProduct (x + B.forcingIntegral t ω) (x + B.forcingIntegral t ω) := hΦ _
      have h5 : dotProduct (x + B.forcingIntegral t ω) (x + B.forcingIntegral t ω) ≤
          2 * dotProduct x x + 2 * dotProduct (B.forcingIntegral t ω) (B.forcingIntegral t ω) := by
        simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        nlinarith [sq_nonneg (x i - B.forcingIntegral t ω i)]
      have h6 : dotProduct (B.forcingIntegral t ω) (B.forcingIntegral t ω) ≤ KF * (T : ℝ) ^ 2 :=
        (hKF t ht ω).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ t.coe_nonneg (NNReal.coe_le_coe.mpr ht) 2) hKF_nn)
      linarith
    have h7 : dotProduct ((posDefFactor hC).mulVec z) ((posDefFactor hC).mulVec z) ≤
        Mmax * dotProduct z z := dotProduct_posDefFactor_mulVec_le hC hCov z
    have hsq_tot : ‖B.condMean t ω x + (posDefFactor hC).mulVec z‖ ^ 2 ≤
        α * (1 + ‖x‖ + ‖z‖) ^ 2 := by
      have hx_le := dotProduct_self_le_card_mul_norm_sq x
      have hz_le := dotProduct_self_le_card_mul_norm_sq z
      have hsq_x : ‖x‖ ^ 2 ≤ (1 + ‖x‖ + ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) (by linarith [norm_nonneg z]) 2
      have hsq_z : ‖z‖ ^ 2 ≤ (1 + ‖x‖ + ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) (by linarith [norm_nonneg x]) 2
      have h1_le : (1 : ℝ) ≤ (1 + ‖x‖ + ‖z‖) ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg z]
      have hcomb : ‖B.condMean t ω x + (posDefFactor hC).mulVec z‖ ^ 2 ≤
          CF + 4 * ((d : ℝ) * ‖x‖ ^ 2) + 2 * Mmax * ((d : ℝ) * ‖z‖ ^ 2) := by
        dsimp only [CF, d]; nlinarith
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hMzd : 0 ≤ 2 * Mmax * (d : ℝ) := by positivity
      have ht1 : CF ≤ CF * (1 + ‖x‖ + ‖z‖) ^ 2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le hCF_nn
      have ht2 : 4 * ((d : ℝ) * ‖x‖ ^ 2) ≤ 4 * (d : ℝ) * (1 + ‖x‖ + ‖z‖) ^ 2 := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hsq_x (by positivity)
      have ht3 : 2 * Mmax * ((d : ℝ) * ‖z‖ ^ 2) ≤ 2 * Mmax * (d : ℝ) * (1 + ‖x‖ + ‖z‖) ^ 2 := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hsq_z hMzd
      have ht0 : (0 : ℝ) ≤ (1 + ‖x‖ + ‖z‖) ^ 2 := sq_nonneg _
      dsimp only [α]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (show 0 ≤ Real.sqrt α * (1 + ‖x‖ + ‖z‖) by positivity),
      mul_pow, Real.sq_sqrt (by linarith)]
    exact Real.sqrt_le_sqrt hsq_tot
  have hint_z : Integrable (fun z : ι → ℝ ↦ ‖z‖ ^ k) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (continuous_norm.pow k)
      (by rw [hasPolynomialGrowth_iff]; exact ⟨1, k, zero_le_one, fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z) k)]; linarith⟩)
  let Iz : ℝ := ∫ z : ι → ℝ, ‖z‖ ^ k ∂(gaussianRefMeasure ι 1)
  have hIz_nn : 0 ≤ Iz := integral_nonneg fun z ↦ pow_nonneg (norm_nonneg z) k
  let C : ℝ := max K (K * (1 + (3 * Real.sqrt α) ^ k * (1 + Iz)))
  have hC_nn : 0 ≤ C := le_trans hK_nn (le_max_left _ _)
  refine ⟨C, k, hC_nn, ?_⟩
  filter_upwards [ae_forall_flowMat_props B hA₀ hX,
    ae_forall_covMat_identity_and_bounds B hA₀ hX] with ω hprops hcov t ht
  refine ⟨fun x ↦ (hG_bd x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun hC x ↦ ?_⟩
  have hpt (z : ι → ℝ) :
      ‖G (B.condMean t ω x + (posDefFactor hC).mulVec z)‖ ≤
        K * (1 + (3 * Real.sqrt α) ^ k * (1 + ‖x‖ ^ k + ‖z‖ ^ k)) := by
    have h1 := hG_bd (B.condMean t ω x + (posDefFactor hC).mulVec z)
    have h2 := hsq_bound ω t ht (fun v ↦ (hprops.2.2.2.2.2.1 t v).2.1) hC
      (fun v ↦ (hcov t).2 v |>.2.2.2) x z
    have h3 : (1 + ‖x‖ + ‖z‖) ^ k ≤ 3 ^ k * (1 + ‖x‖ ^ k + ‖z‖ ^ k) := by
      let m : ℝ := max 1 (max ‖x‖ ‖z‖)
      have hm1 : 1 ≤ m := le_max_left _ _
      have hmx : ‖x‖ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
      have hmz : ‖z‖ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
      have hsum : 1 + ‖x‖ + ‖z‖ ≤ 3 * m := by linarith
      have hp1 : (1 + ‖x‖ + ‖z‖) ^ k ≤ 3 ^ k * m ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsum k
      have hp2 : m ^ k ≤ 1 + ‖x‖ ^ k + ‖z‖ ^ k := by
        have hmk : m = 1 ∨ m = ‖x‖ ∨ m = ‖z‖ := by
          rcases max_choice 1 (max ‖x‖ ‖z‖) with h | h
          · exact Or.inl h
          · rcases max_choice ‖x‖ ‖z‖ with h' | h'
            · exact Or.inr (Or.inl (h.trans h'))
            · exact Or.inr (Or.inr (h.trans h'))
        rcases hmk with hm | hm | hm
        · rw [hm, one_pow]; linarith [pow_nonneg (norm_nonneg x) k, pow_nonneg (norm_nonneg z) k]
        · rw [hm]; linarith [pow_nonneg (norm_nonneg z) k]
        · rw [hm]; linarith [pow_nonneg (norm_nonneg x) k]
      exact hp1.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
    have h4 : ‖B.condMean t ω x + (posDefFactor hC).mulVec z‖ ^ k ≤
        (3 * Real.sqrt α) ^ k * (1 + ‖x‖ ^ k + ‖z‖ ^ k) := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) h2 k
      rw [mul_pow] at hp
      calc ‖B.condMean t ω x + (posDefFactor hC).mulVec z‖ ^ k
          ≤ (Real.sqrt α) ^ k * (1 + ‖x‖ + ‖z‖) ^ k := hp
        _ ≤ (Real.sqrt α) ^ k * (3 ^ k * (1 + ‖x‖ ^ k + ‖z‖ ^ k)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (3 * Real.sqrt α) ^ k * (1 + ‖x‖ ^ k + ‖z‖ ^ k) := by rw [mul_pow]; ring
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h4) hK_nn)
  have hint_inner : Integrable (fun z : ι → ℝ ↦ 1 + ‖x‖ ^ k + ‖z‖ ^ k) (gaussianRefMeasure ι 1) :=
    (integrable_const (1 + ‖x‖ ^ k)).add hint_z
  have hint_scaled : Integrable (fun z : ι → ℝ ↦
      (3 * Real.sqrt α) ^ k * (1 + ‖x‖ ^ k + ‖z‖ ^ k)) (gaussianRefMeasure ι 1) :=
    hint_inner.const_mul _
  have hdom_int : Integrable (fun z : ι → ℝ ↦
      K * (1 + (3 * Real.sqrt α) ^ k * (1 + ‖x‖ ^ k + ‖z‖ ^ k))) (gaussianRefMeasure ι 1) :=
    ((integrable_const (1 : ℝ)).add hint_scaled).const_mul K
  have hnorm_le : ∫ z, ‖G (B.condMean t ω x + (posDefFactor hC).mulVec z)‖
        ∂(gaussianRefMeasure ι 1) ≤
      ∫ z, K * (1 + (3 * Real.sqrt α) ^ k * (1 + ‖x‖ ^ k + ‖z‖ ^ k))
        ∂(gaussianRefMeasure ι 1) := by
    by_cases hi : Integrable (fun z ↦ ‖G (B.condMean t ω x + (posDefFactor hC).mulVec z)‖)
        (gaussianRefMeasure ι 1)
    · exact integral_mono hi hdom_int hpt
    · rw [integral_undef hi]
      exact integral_nonneg fun z ↦ by positivity
  refine hnorm_le.trans ?_
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hint_scaled,
    integral_const_mul, integral_add (integrable_const (1 + ‖x‖ ^ k)) hint_z]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  change K * (1 + (3 * Real.sqrt α) ^ k * (1 + ‖x‖ ^ k + Iz)) ≤ C * (1 + ‖x‖ ^ k)
  have h1 : K * (1 + (3 * Real.sqrt α) ^ k * (1 + ‖x‖ ^ k + Iz)) ≤
      K * (1 + (3 * Real.sqrt α) ^ k * (1 + Iz)) * (1 + ‖x‖ ^ k) := by
    have hxn : 0 ≤ ‖x‖ ^ k := pow_nonneg (norm_nonneg x) k
    have h3n : 0 ≤ (3 * Real.sqrt α) ^ k := by positivity
    nlinarith [mul_nonneg hK_nn hxn, mul_nonneg h3n hIz_nn, mul_nonneg (mul_nonneg hK_nn h3n) hxn,
      mul_nonneg (mul_nonneg hK_nn h3n) (mul_nonneg hIz_nn hxn)]
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Polynomial-growth expectation transfer for `B.evolvedRho f₀ t` and `B.evolvedMeasure f₀ t`. -/
theorem BoundaryLangevinDiffusion.integrable_mul_evolvedRho_and_integral_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {G : (ι → ℝ) → ℝ} (hG_cont : Continuous G) (hG_poly : HasPolynomialGrowth G)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ G y * B.evolvedRho f₀ t y) volume ∧
      ∫ y, G y * B.evolvedRho f₀ t y =
        ∫ x, f₀ x * (∫ ω, (∫ y, G y *
          gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y)
            ∂(multiWienerMeasure κ)) ∂(gaussianRefMeasure ι B.TPlus) := by
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  obtain ⟨C, k, hC_nn, hbd⟩ := exists_condExpect_poly_bound B hA₀ hX hG_poly t.toNNReal
  have hinner_int (x : ι → ℝ) :
      Integrable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦
        G p.1 * gaussDensity (B.condMean t.toNNReal p.2 x) (covMat B t.toNNReal p.2) p.1)
        ((volume : Measure (ι → ℝ)).prod (multiWienerMeasure κ)) := by
    have hasm : AEStronglyMeasurable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦
        G p.1 * gaussDensity (B.condMean t.toNNReal p.2 x) (covMat B t.toNNReal p.2) p.1)
        ((volume : Measure (ι → ℝ)).prod (multiWienerMeasure κ)) :=
      (hG_cont.comp continuous_fst).aestronglyMeasurable.mul
        (B.aestronglyMeasurable_gaussDensity_prod_y_omega hA₀ hX ht x)
    refine (integrable_prod_iff' hasm).mpr ⟨?_, ?_⟩
    · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
      exact integrable_mul_gaussDensity_of_hasPolynomialGrowth (hpos t.toNNReal ht') hG_cont hG_poly
    · refine (integrable_const (C * (1 + ‖x‖ ^ k))).mono'
        (hasm.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right' ?_
      filter_upwards [B.ae_forall_covMat_posDef hA₀ hX, hbd] with ω hpos hω
      have hC := hpos t.toNNReal ht'
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hrew : (fun y ↦ ‖G y * gaussDensity (B.condMean t.toNNReal ω x)
            (covMat B t.toNNReal ω) y‖) =
          fun y ↦ ‖G y‖ * gaussDensity (B.condMean t.toNNReal ω x)
            (covMat B t.toNNReal ω) y := funext fun y ↦ by
        rw [norm_mul, Real.norm_of_nonneg (gaussDensity_nonneg hC y)]
      rw [hrew, integral_mul_gaussDensity_eq hC (fun y ↦ ‖G y‖)]
      exact (hω t.toNNReal le_rfl).2 hC x
  have hG_tk_int (x : ι → ℝ) :
      Integrable (fun y ↦ G y * B.transitionKernel t x y) volume := by
    have h1 := (hinner_int x).integral_prod_left
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [BoundaryLangevinDiffusion.transitionKernel_apply, integral_const_mul]
  have hG_tk_eq (x : ι → ℝ) :
      ∫ y, G y * B.transitionKernel t x y =
        ∫ ω, (∫ y, G y * gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y)
          ∂(multiWienerMeasure κ) := by
    have hrew : (fun y ↦ G y * B.transitionKernel t x y) = fun y ↦
        ∫ ω, G y * gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y
          ∂(multiWienerMeasure κ) :=
      funext fun y ↦ by rw [BoundaryLangevinDiffusion.transitionKernel_apply, integral_const_mul]
    rw [hrew, ← integral_prod _ (hinner_int x), integral_prod_symm _ (hinner_int x)]
  have hG_tk_norm (x : ι → ℝ) :
      ∫ y, ‖G y * B.transitionKernel t x y‖ ≤ C * (1 + ‖x‖ ^ k) := by
    have hle1 : ∫ y, ‖G y * B.transitionKernel t x y‖ ≤
        ∫ y, ∫ ω, ‖G y * gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y‖
          ∂(multiWienerMeasure κ) := by
      refine integral_mono (hG_tk_int x).norm (hinner_int x).norm.integral_prod_left fun y ↦ ?_
      rw [BoundaryLangevinDiffusion.transitionKernel_apply, ← integral_const_mul]
      exact norm_integral_le_integral_norm _
    refine hle1.trans ?_
    rw [← integral_prod _ (hinner_int x).norm, integral_prod_symm _ (hinner_int x).norm]
    have hdom : Integrable (fun _ : MultiWienerSpace κ ↦ C * (1 + ‖x‖ ^ k))
        (multiWienerMeasure κ) := integrable_const _
    refine (integral_mono_ae (hinner_int x).norm.integral_prod_right hdom ?_).trans_eq (by simp)
    filter_upwards [B.ae_forall_covMat_posDef hA₀ hX, hbd] with ω hpos hω
    have hC := hpos t.toNNReal ht'
    have hrew : (fun y ↦ ‖G y * gaussDensity (B.condMean t.toNNReal ω x)
          (covMat B t.toNNReal ω) y‖) =
        fun y ↦ ‖G y‖ * gaussDensity (B.condMean t.toNNReal ω x)
          (covMat B t.toNNReal ω) y := funext fun y ↦ by
      rw [norm_mul, Real.norm_of_nonneg (gaussDensity_nonneg hC y)]
    rw [hrew, integral_mul_gaussDensity_eq hC (fun y ↦ ‖G y‖)]
    exact (hω t.toNNReal le_rfl).2 hC x
  have houter_cont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
      G p.1 * (f₀ p.2 * B.transitionKernel t p.2 p.1)) :=
    (hG_cont.comp continuous_fst).mul
      ((hf₀.1.continuous.comp continuous_snd).mul (B.continuous_transitionKernel_prod hA₀ hX ht))
  have houter_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
      G p.1 * (f₀ p.2 * B.transitionKernel t p.2 p.1))
      ((volume : Measure (ι → ℝ)).prod (gaussianRefMeasure ι B.TPlus)) := by
    refine (integrable_prod_iff' houter_cont.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · have hrew : (fun y ↦ G y * (f₀ x * B.transitionKernel t x y)) =
          fun y ↦ f₀ x * (G y * B.transitionKernel t x y) := funext fun y ↦ by ring
      rw [hrew]; exact (hG_tk_int x).const_mul (f₀ x)
    · have hdom_x : Integrable (fun x : ι → ℝ ↦ (C * (1 + ‖x‖ ^ k)) * f₀ x)
          (gaussianRefMeasure ι B.TPlus) :=
        hf₀.2.2.2.1 (continuous_const.mul (continuous_const.add (continuous_norm.pow k)))
          (by rw [hasPolynomialGrowth_iff]; exact ⟨C, k, hC_nn, fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]⟩)
      refine hdom_x.mono'
        houter_cont.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hrew : (fun y ↦ ‖G y * (f₀ x * B.transitionKernel t x y)‖) =
          fun y ↦ f₀ x * ‖G y * B.transitionKernel t x y‖ := funext fun y ↦ by
        rw [show G y * (f₀ x * B.transitionKernel t x y) =
          f₀ x * (G y * B.transitionKernel t x y) by ring, norm_mul, Real.norm_eq_abs,
          abs_of_pos (hf₀.2.1 x)]
      rw [hrew, integral_const_mul, mul_comm (C * (1 + ‖x‖ ^ k))]
      exact mul_le_mul_of_nonneg_left (hG_tk_norm x) (hf₀.2.1 x).le
  have hG_rho_eq : (fun y ↦ G y * B.evolvedRho f₀ t y) = fun y ↦
      ∫ x, G y * (f₀ x * B.transitionKernel t x y) ∂(gaussianRefMeasure ι B.TPlus) :=
    funext fun y ↦ by rw [B.evolvedRho_of_pos f₀ ht y, integral_const_mul]
  constructor
  · rw [hG_rho_eq]; exact houter_int.integral_prod_left
  · rw [hG_rho_eq, ← integral_prod _ houter_int, integral_prod_symm _ houter_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hrew : (fun y ↦ G y * (f₀ x * B.transitionKernel t x y)) =
        fun y ↦ f₀ x * (G y * B.transitionKernel t x y) := funext fun y ↦ by ring
    dsimp only
    rw [hrew, integral_const_mul, hG_tk_eq x]

/-- Full polynomial-growth expectation transfer for `B.evolvedMeasure f₀ t` at every `t ≥ 0`. -/
theorem BoundaryLangevinDiffusion.integrable_evolvedMeasure_of_hasPolynomialGrowth
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {G : (ι → ℝ) → ℝ} (hG_cont : Continuous G) (hG_poly : HasPolynomialGrowth G)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable G (B.evolvedMeasure f₀ t) ∧
      Integrable (fun y ↦ G y * B.evolvedDensity f₀ t y) (gaussianRefMeasure ι B.TPlus) ∧
      ∫ y, G y ∂(B.evolvedMeasure f₀ t) =
        ∫ y, G y * B.evolvedDensity f₀ t y ∂(gaussianRefMeasure ι B.TPlus) := by
  have hm_f : Measurable (fun y ↦ ENNReal.ofReal (B.evolvedDensity f₀ t y)) :=
    (B.contDiff_evolvedDensity hA₀ hX hf₀ ht).continuous.measurable.ennreal_ofReal
  have hlt_f : ∀ᵐ y ∂(gaussianRefMeasure ι B.TPlus),
      ENNReal.ofReal (B.evolvedDensity f₀ t y) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hint_gf : Integrable (fun y ↦ G y * B.evolvedDensity f₀ t y)
      (gaussianRefMeasure ι B.TPlus) := by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [B.evolvedDensity_zero]; exact hf₀.2.2.2.1 hG_cont hG_poly
    · have hρ := (B.integrable_mul_evolvedRho_and_integral_eq hA₀ hX hf₀ hG_cont hG_poly hpos).1
      have hwd := gaussianRefMeasure_eq_withDensity (ι := ι) B.TPlus_ne_zero
      have hm_g :=
        (contDiff_gaussianRefDensity (ι := ι) B.TPlus).continuous.measurable.ennreal_ofReal
      rw [hwd, integrable_withDensity_iff hm_g (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine hρ.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussianRefDensity_nonneg B.TPlus y), mul_assoc,
        B.evolvedDensity_mul_gaussianRefDensity]
  refine ⟨?_, hint_gf, ?_⟩
  · rw [BoundaryLangevinDiffusion.evolvedMeasure_def, integrable_withDensity_iff hm_f hlt_f]
    refine hint_gf.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (B.evolvedDensity_pos hA₀ hX hf₀ ht y).le]
  · rw [BoundaryLangevinDiffusion.evolvedMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hm_f hlt_f]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (B.evolvedDensity_pos hA₀ hX hf₀ ht y).le, mul_comm]

theorem BoundaryLangevinDiffusion.integral_evolvedMeasure_eq_integral_mul_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    (G : (ι → ℝ) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y, G y ∂(B.evolvedMeasure f₀ t) = ∫ y, G y * B.evolvedRho f₀ t y := by
  rw [B.evolvedMeasure_eq_volume_withDensity_evolvedRho hA₀ hX hf₀ ht,
    integral_withDensity_eq_integral_toReal_smul
      (B.contDiff_evolvedRho hA₀ hX hf₀ ht).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (B.evolvedRho_pos hA₀ hX hf₀ ht y).le, mul_comm]

/-- Helper: for a.e. `ω` and every `x`, the conditional Gaussian expectation
`t ↦ if t ≤ 0 then G x else ∫ y, G y * gaussDensity (m_t ω x) (C_t ω) y` is continuous on `[0, ∞)`.
-/
private lemma BoundaryLangevinDiffusion.ae_forall_continuousOn_condExpect
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {G : (ι → ℝ) → ℝ} (hG_cont : Continuous G) (hG_poly : HasPolynomialGrowth G) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ x : ι → ℝ,
      ContinuousOn (fun t : ℝ ↦ if t ≤ 0 then G x else
        ∫ y, G y * gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y)
        (Set.Ici 0) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  rw [hasPolynomialGrowth_iff] at hG_poly
  obtain ⟨KG, kG, hKG_nn, hG_bd⟩ := hG_poly
  let d : ℕ := Fintype.card ι
  obtain ⟨K0, hK0_nn, hK0⟩ :=
    exists_weighted_norm_iteratedFDeriv_gaussDensity_le (ι := ι) 0 (kG + d)
  let Mmax : ℝ := max (B.TMinus : ℝ) (B.TPlus : ℝ)
  have hMmax_pos : 0 < Mmax :=
    lt_of_lt_of_le (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TMinus_ne_zero)) (le_max_left _ _)
  filter_upwards [B.ae_forall_condMean_covMat_cont hA₀ hX,
    B.ae_forall_covMat_posDef hA₀ hX,
    ae_forall_covMat_identity_and_bounds B hA₀ hX] with ω hcont hpos hcov x t₀ ht₀
  let Φ : ℝ → ℝ := fun t ↦ if t ≤ 0 then G x else
    ∫ y, G y * gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y
  have hcont_m : Continuous (fun t : ℝ ↦ B.condMean t.toNNReal ω x) :=
    (hcont.2.2.1 x).comp continuous_real_toNNReal
  have hcont_C : Continuous (fun t : ℝ ↦ covMat B t.toNNReal ω) :=
    hcont.2.2.2.2.1.comp continuous_real_toNNReal
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · -- Continuity at `t₀ = 0` from the right: Gaussian change of variables + DCT on `ν_1`
    have hΦ0 : Φ 0 = G x := by simp [Φ]
    change ContinuousWithinAt Φ (Set.Ici 0) 0
    rw [ContinuousWithinAt, hΦ0, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let matF : ℝ → Matrix ι ι ℝ := fun t ↦
      if h : 0 < t then posDefFactor (hpos t.toNNReal (Real.toNNReal_pos.mpr h)) else 0
    have hpos_tendsto : Tendsto (fun t : ℝ ↦ ∫ z,
        G (B.condMean t.toNNReal ω x + (matF t).mulVec z)
        ∂(gaussianRefMeasure ι 1)) (𝓝[>] 0) (𝓝 (G x)) := by
      obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hcont_m.continuousOn (s := Set.Icc (0 : ℝ) 1))
      let M1' : ℝ := max 0 M1
      let A : ℝ := 1 + (d : ℝ) * M1' ^ 2 + Mmax * (d : ℝ)
      let dom : (ι → ℝ) → ℝ := fun z ↦
        KG * (1 + (2 * Real.sqrt (2 * A)) ^ kG * (1 + ‖z‖ ^ kG))
      have hdom_int : Integrable dom (gaussianRefMeasure ι 1) :=
        integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
          (continuous_const.mul (continuous_const.add
            (continuous_const.mul (continuous_const.add (continuous_norm.pow kG)))))
          (by rw [hasPolynomialGrowth_iff]; exact ⟨KG * (1 + (2 * Real.sqrt (2 * A)) ^ kG), kG,
            by positivity, fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have hzn : 0 ≤ ‖z‖ ^ kG := pow_nonneg (norm_nonneg z) kG
              have h2n : 0 ≤ (2 * Real.sqrt (2 * A)) ^ kG := by positivity
              nlinarith [mul_nonneg hKG_nn hzn, mul_nonneg (mul_nonneg hKG_nn h2n) hzn]⟩)
      have hlim_pt (z : ι → ℝ) : Tendsto (fun t : ℝ ↦
          G (B.condMean t.toNNReal ω x + (matF t).mulVec z))
          (𝓝[>] 0) (𝓝 (G x)) := by
        have hm_lim : Tendsto (fun t : ℝ ↦ B.condMean t.toNNReal ω x) (𝓝[>] 0) (𝓝 x) := by
          have h1 := (hcont_m.continuousAt (x := 0)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0))
          rw [Real.toNNReal_zero, hcont.2.2.2.1 x] at h1
          exact h1
        have hAz_lim : Tendsto (fun t : ℝ ↦ (matF t).mulVec z) (𝓝[>] 0) (𝓝 0) := by
          let M_t : ℝ → ℝ := fun t ↦ ∑ a : ι, ∑ b : ι, |covMat B t.toNNReal ω a b|
          have hMt_cont : Continuous M_t := by
            have hent (a b : ι) : Continuous (fun t : ℝ ↦ |covMat B t.toNNReal ω a b|) :=
              ((continuous_apply b).comp ((continuous_apply a).comp hcont_C)).abs
            dsimp only [M_t]
            fun_prop
          have hMt_0 : M_t 0 = 0 := by
            simp only [M_t, Real.toNNReal_zero, hcont.2.2.2.2.2, Matrix.zero_apply, abs_zero,
              Finset.sum_const_zero]
          have hMt_lim : Tendsto (fun t : ℝ ↦ Real.sqrt (M_t t * dotProduct z z))
              (𝓝[>] 0) (𝓝 0) := by
            have h1 : Tendsto (fun t : ℝ ↦ Real.sqrt (M_t t * dotProduct z z)) (𝓝 0) (𝓝 0) := by
              have hc : Continuous (fun t : ℝ ↦ Real.sqrt (M_t t * dotProduct z z)) :=
                Real.continuous_sqrt.comp (hMt_cont.mul continuous_const)
              simpa [hMt_0] using (hc.continuousAt (x := 0)).tendsto
            exact h1.mono_left nhdsWithin_le_nhds
          refine squeeze_zero_norm' ?_ hMt_lim
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          have hC : (covMat B t.toNNReal ω).PosDef := hpos t.toNNReal (Real.toNNReal_pos.mpr ht)
          have hmatF : matF t = posDefFactor hC := dite_eq_left ht
          rw [hmatF]
          have hquad (v : ι → ℝ) : dotProduct v ((covMat B t.toNNReal ω).mulVec v) ≤
              M_t t * dotProduct v v := by
            have h1 : dotProduct v ((covMat B t.toNNReal ω).mulVec v) ≤
                ∑ a : ι, ∑ b : ι, |covMat B t.toNNReal ω a b| * |v a| * |v b| := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
              have hle := le_abs_self (v a * (covMat B t.toNNReal ω a b * v b))
              rw [abs_mul, abs_mul] at hle; linarith
            refine h1.trans ?_
            simp only [M_t, Finset.sum_mul]
            refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
            have hvab : |v a| * |v b| ≤ dotProduct v v := by
              have ha : |v a| ^ 2 ≤ dotProduct v v := by
                rw [sq_abs]; exact sq_le_dotProduct_self v a
              have hb : |v b| ^ 2 ≤ dotProduct v v := by
                rw [sq_abs]; exact sq_le_dotProduct_self v b
              nlinarith [sq_nonneg (|v a| - |v b|)]
            calc |covMat B t.toNNReal ω a b| * |v a| * |v b|
                = |covMat B t.toNNReal ω a b| * (|v a| * |v b|) := by ring
              _ ≤ |covMat B t.toNNReal ω a b| * dotProduct v v :=
                  mul_le_mul_of_nonneg_left hvab (abs_nonneg _)
          have hsq : ‖(posDefFactor hC).mulVec z‖ ^ 2 ≤ M_t t * dotProduct z z :=
            (norm_sq_le_dotProduct_self _).trans (dotProduct_posDefFactor_mulVec_le hC hquad z)
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt hsq
        have hadd := hm_lim.add hAz_lim
        rw [add_zero] at hadd
        exact hG_cont.continuousAt.tendsto.comp hadd
      have hconst_int : ∫ _z : ι → ℝ, G x ∂(gaussianRefMeasure ι 1) = G x := by simp
      rw [← hconst_int]
      refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int
        (ae_of_all _ hlim_pt)
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hC := hpos t.toNNReal (Real.toNNReal_pos.mpr ht)
        have hmatF : matF t = posDefFactor hC := dite_eq_left ht
        rw [hmatF]
        exact (hG_cont.comp (continuous_const.add
          (Matrix.mulVecLin (posDefFactor hC)).toContinuousLinearMap.continuous)
          ).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
        refine ae_of_all _ fun z ↦ ?_
        have hC := hpos t.toNNReal (Real.toNNReal_pos.mpr ht0)
        have hmatF : matF t = posDefFactor hC := dite_eq_left ht0
        rw [hmatF]
        have hm_norm : ‖B.condMean t.toNNReal ω x‖ ≤ M1' :=
          (hM1 t ⟨ht0.le, ht1.le⟩).trans (le_max_right _ _)
        have hsum_sq : ‖B.condMean t.toNNReal ω x + (posDefFactor hC).mulVec z‖ ^ 2 ≤
            2 * A * (1 + ‖z‖) ^ 2 := by
          have h1 : ‖B.condMean t.toNNReal ω x + (posDefFactor hC).mulVec z‖ ^ 2 ≤
              2 * dotProduct (B.condMean t.toNNReal ω x) (B.condMean t.toNNReal ω x) +
              2 * dotProduct ((posDefFactor hC).mulVec z) ((posDefFactor hC).mulVec z) := by
            refine (norm_sq_le_dotProduct_self _).trans ?_
            simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            nlinarith [sq_nonneg (B.condMean t.toNNReal ω x i - (posDefFactor hC).mulVec z i)]
          have h2 : dotProduct (B.condMean t.toNNReal ω x) (B.condMean t.toNNReal ω x) ≤
              (d : ℝ) * M1' ^ 2 :=
            (dotProduct_self_le_card_mul_norm_sq _).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hm_norm 2) (Nat.cast_nonneg d))
          have h3 : dotProduct ((posDefFactor hC).mulVec z) ((posDefFactor hC).mulVec z) ≤
              Mmax * ((d : ℝ) * ‖z‖ ^ 2) :=
            (dotProduct_posDefFactor_mulVec_le hC (fun v ↦ (hcov t.toNNReal).2 v |>.2.2.2) z).trans
              (mul_le_mul_of_nonneg_left (dotProduct_self_le_card_mul_norm_sq z) hMmax_pos.le)
          have h1z : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
          have hzz : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg z) (by linarith) 2
          have hM1' : 0 ≤ (d : ℝ) * M1' ^ 2 := by positivity
          have hMd : 0 ≤ Mmax * (d : ℝ) := by positivity
          have ha1 : (d : ℝ) * M1' ^ 2 ≤ (d : ℝ) * M1' ^ 2 * (1 + ‖z‖) ^ 2 := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left h1z hM1'
          have ha2 : Mmax * ((d : ℝ) * ‖z‖ ^ 2) ≤ Mmax * (d : ℝ) * (1 + ‖z‖) ^ 2 := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hzz hMd
          have ha3 : (0 : ℝ) ≤ (1 + ‖z‖) ^ 2 := sq_nonneg _
          dsimp only [A]
          linarith
        have hnorm_le : ‖B.condMean t.toNNReal ω x + (posDefFactor hC).mulVec z‖ ≤
            Real.sqrt (2 * A) * (1 + ‖z‖) := by
          have hA_nn : 0 ≤ 2 * A := by dsimp only [A]; positivity
          rw [← Real.sqrt_sq (norm_nonneg _),
            ← Real.sqrt_sq (show 0 ≤ Real.sqrt (2 * A) * (1 + ‖z‖) by positivity),
            mul_pow, Real.sq_sqrt hA_nn]
          exact Real.sqrt_le_sqrt hsum_sq
        have hpow_le : ‖B.condMean t.toNNReal ω x + (posDefFactor hC).mulVec z‖ ^ kG ≤
            (2 * Real.sqrt (2 * A)) ^ kG * (1 + ‖z‖ ^ kG) := by
          have hp1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le kG
          rw [mul_pow] at hp1
          have hp2 : (1 + ‖z‖) ^ kG ≤ 2 ^ kG * (1 + ‖z‖ ^ kG) := by
            have hm : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
              linarith [le_max_left 1 ‖z‖, le_max_right 1 ‖z‖]
            have h3 : (1 + ‖z‖) ^ kG ≤ 2 ^ kG * (max 1 ‖z‖) ^ kG := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hm kG
            have h4 : (max 1 ‖z‖) ^ kG ≤ 1 + ‖z‖ ^ kG := by
              rcases le_total 1 ‖z‖ with h | h
              · rw [max_eq_right h]; linarith
              · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg z) kG]
            exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
          calc ‖B.condMean t.toNNReal ω x + (posDefFactor hC).mulVec z‖ ^ kG
              ≤ (Real.sqrt (2 * A)) ^ kG * (1 + ‖z‖) ^ kG := hp1
            _ ≤ (Real.sqrt (2 * A)) ^ kG * (2 ^ kG * (1 + ‖z‖ ^ kG)) :=
                mul_le_mul_of_nonneg_left hp2 (by positivity)
            _ = (2 * Real.sqrt (2 * A)) ^ kG * (1 + ‖z‖ ^ kG) := by rw [mul_pow]; ring
        exact (hG_bd _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow_le) hKG_nn)
    rw [Metric.tendsto_nhdsWithin_nhds] at hpos_tendsto
    obtain ⟨δ, hδ_pos, hδ⟩ := hpos_tendsto ε hε
    refine ⟨δ, hδ_pos, fun t (ht0 : 0 ≤ t) hdist ↦ ?_⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa [hΦ0] using hε
    · have hC := hpos t.toNNReal (Real.toNNReal_pos.mpr ht_pos)
      have hmatF : matF t = posDefFactor hC := dite_eq_left ht_pos
      have hΦt : Φ t = ∫ z, G (B.condMean t.toNNReal ω x + (matF t).mulVec z)
          ∂(gaussianRefMeasure ι 1) := by
        simp only [Φ, not_le.mpr ht_pos, ↓reduceIte, hmatF]
        exact integral_mul_gaussDensity_eq hC G
      rw [hΦt]
      exact hδ ht_pos hdist
  · -- Continuity at `t₀ > 0`: uniform weighted Gaussian bound on `[t₀/2, t₀+1]` + DCT on `volume`
    let a : ℝ := t₀ / 2
    let b : ℝ := t₀ + 1
    have ha_pos : 0 < a := half_pos ht₀_pos
    have ha_lt : a < t₀ := half_lt_self ht₀_pos
    have ht₀_lt_b : t₀ < b := lt_add_one t₀
    obtain ⟨Mm, hMm⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont_m.continuousOn (s := Set.Icc a b))
    let Mm' : ℝ := max 0 Mm
    have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr (by linarith)⟩
    obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn hne
      (continuous_minQuadForm.comp hcont_C).continuousOn
    let δ : ℝ := minQuadForm (covMat B t_min.toNNReal ω)
    have hδ_pos : 0 < δ := minQuadForm_pos_of_posDef
      (hpos t_min.toNNReal (Real.toNNReal_pos.mpr (lt_of_lt_of_le ha_pos ht_min_mem.1)))
    have hmin_lb (t : ℝ) (ht : t ∈ Set.Icc a b) : δ ≤ minQuadForm (covMat B t.toNNReal ω) :=
      ht_min ht
    let D0 : ℝ := (2 * KG) * (K0 * (1 + (d : ℝ) * Mm' ^ 2) ^ (kG + d) * (1 + Mmax) ^ (kG + d) *
      (Real.sqrt δ)⁻¹ ^ (d + 0))
    let dom : (ι → ℝ) → ℝ := fun y ↦ D0 * (1 + dotProduct y y)⁻¹ ^ d
    have hdom_int : Integrable dom volume :=
      (integrable_inv_one_add_dotProduct_pow (ι := ι)).const_mul D0
    have hcont_pt (y : ι → ℝ) : ContinuousOn (fun t : ℝ ↦
        G y * gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y)
        (Set.Ioo a b) := by
      have hg_cont : ContinuousOn (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦
          gaussDensity q.1.1 q.1.2 q.2)
          ((Set.univ ×ˢ {C : Matrix ι ι ℝ | 0 < C.det}) ×ˢ Set.univ) := by
        have h0 := continuousOn_iteratedFDeriv_gaussDensity (ι := ι) 0
        have heval : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ ι → ℝ) ℝ ↦
            L 0) := continuous_eval_const 0
        exact (heval.comp_continuousOn h0).congr
          (fun q _ ↦ (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := gaussDensity q.1.1 q.1.2)
            (x := q.2) (m := 0)).symm)
      refine continuousOn_const.mul (hg_cont.comp
        ((hcont_m.prodMk hcont_C).prodMk continuous_const).continuousOn fun t ht ↦ ?_)
      exact ⟨⟨Set.mem_univ _, (hpos t.toNNReal
        (Real.toNNReal_pos.mpr (lt_trans ha_pos ht.1))).det_pos⟩, Set.mem_univ _⟩
    have hIoo_tendsto : Tendsto (fun t : ℝ ↦
        ∫ y, G y * gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y)
        (𝓝 t₀) (𝓝 (∫ y, G y * gaussDensity (B.condMean t₀.toNNReal ω x)
          (covMat B t₀.toNNReal ω) y)) := by
      refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int
        (ae_of_all _ fun y ↦ (hcont_pt y t₀ ⟨ha_lt, ht₀_lt_b⟩).continuousAt
          (isOpen_Ioo.mem_nhds ⟨ha_lt, ht₀_lt_b⟩))
      · filter_upwards [isOpen_Ioo.mem_nhds ⟨ha_lt, ht₀_lt_b⟩] with t ht
        exact (hG_cont.mul (contDiff_gaussDensity _ _).continuous).aestronglyMeasurable
      · filter_upwards [isOpen_Ioo.mem_nhds ⟨ha_lt, ht₀_lt_b⟩] with t ht
        refine ae_of_all _ fun y ↦ ?_
        have ht_pos : 0 < t := lt_trans ha_pos ht.1
        have hC := hpos t.toNNReal (Real.toNNReal_pos.mpr ht_pos)
        have hm_norm : ‖B.condMean t.toNNReal ω x‖ ≤ Mm' :=
          (hMm t ⟨ht.1.le, ht.2.le⟩).trans (le_max_right _ _)
        have hm_dot : dotProduct (B.condMean t.toNNReal ω x) (B.condMean t.toNNReal ω x) ≤
            (d : ℝ) * Mm' ^ 2 :=
          (dotProduct_self_le_card_mul_norm_sq _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hm_norm 2) (Nat.cast_nonneg d))
        have hy_nn : 0 ≤ dotProduct y y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
        have h1y_ge : 1 ≤ 1 + dotProduct y y := by linarith
        have h1y_pos : 0 < 1 + dotProduct y y := by linarith
        have hGy : ‖G y‖ ≤ 2 * KG * (1 + dotProduct y y) ^ kG := by
          have hnorm_y : ‖y‖ ≤ 1 + dotProduct y y := by
            have := norm_sq_le_dotProduct_self y
            nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y]
          have h1p : (1 : ℝ) ≤ (1 + dotProduct y y) ^ kG := one_le_pow₀ h1y_ge
          have h2p : ‖y‖ ^ kG ≤ (1 + dotProduct y y) ^ kG :=
            pow_le_pow_left₀ (norm_nonneg y) hnorm_y kG
          calc ‖G y‖ ≤ KG * (1 + ‖y‖ ^ kG) := hG_bd y
            _ ≤ KG * (2 * (1 + dotProduct y y) ^ kG) :=
                mul_le_mul_of_nonneg_left (by linarith) hKG_nn
            _ = 2 * KG * (1 + dotProduct y y) ^ kG := by ring
        have hgd_wt := hK0 (m := B.condMean t.toNNReal ω x) hC hMmax_pos
          (fun v ↦ (hcov t.toNNReal).2 v |>.2.2.2) y
        rw [norm_iteratedFDeriv_zero] at hgd_wt
        have hmin_t : δ ≤ minQuadForm (covMat B t.toNNReal ω) := hmin_lb t ⟨ht.1.le, ht.2.le⟩
        have hsqrt_inv : (Real.sqrt (minQuadForm (covMat B t.toNNReal ω)))⁻¹ ^ (d + 0) ≤
            (Real.sqrt δ)⁻¹ ^ (d + 0) :=
          pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _))
            (inv_anti₀ (Real.sqrt_pos.mpr hδ_pos) (Real.sqrt_le_sqrt hmin_t)) (d + 0)
        have hgd_ub : (1 + dotProduct y y) ^ (kG + d) *
            ‖gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y‖ ≤
            K0 * (1 + (d : ℝ) * Mm' ^ 2) ^ (kG + d) * (1 + Mmax) ^ (kG + d) *
              (Real.sqrt δ)⁻¹ ^ (d + 0) := by
          refine hgd_wt.trans ?_
          have hm_nn : 0 ≤ dotProduct (B.condMean t.toNNReal ω x) (B.condMean t.toNNReal ω x) :=
            Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (B.condMean t.toNNReal ω x i)
          have hm_pow : (1 + dotProduct (B.condMean t.toNNReal ω x)
              (B.condMean t.toNNReal ω x)) ^ (kG + d) ≤
              (1 + (d : ℝ) * Mm' ^ 2) ^ (kG + d) :=
            pow_le_pow_left₀ (by linarith) (by linarith) (kG + d)
          have h1 : K0 * (1 + dotProduct (B.condMean t.toNNReal ω x)
                (B.condMean t.toNNReal ω x)) ^ (kG + d) * (1 + Mmax) ^ (kG + d) ≤
              K0 * (1 + (d : ℝ) * Mm' ^ 2) ^ (kG + d) * (1 + Mmax) ^ (kG + d) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_pow hK0_nn) (by positivity)
          exact mul_le_mul h1 hsqrt_inv (by positivity) (by positivity)
        have hgd_div : ‖gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y‖ ≤
            (K0 * (1 + (d : ℝ) * Mm' ^ 2) ^ (kG + d) * (1 + Mmax) ^ (kG + d) *
              (Real.sqrt δ)⁻¹ ^ (d + 0)) * (1 + dotProduct y y)⁻¹ ^ (kG + d) := by
          have h1 := mul_le_mul_of_nonneg_right hgd_ub
            (pow_nonneg (inv_nonneg.mpr h1y_pos.le) (kG + d))
          have hcan : (1 + dotProduct y y) ^ (kG + d) * (1 + dotProduct y y)⁻¹ ^ (kG + d) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ h1y_pos.ne', one_pow]
          have hlhs : (1 + dotProduct y y) ^ (kG + d) *
              ‖gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y‖ *
              (1 + dotProduct y y)⁻¹ ^ (kG + d) =
              ‖gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y‖ := by
            calc _ = ((1 + dotProduct y y) ^ (kG + d) * (1 + dotProduct y y)⁻¹ ^ (kG + d)) *
                    ‖gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y‖ := by ring
              _ = _ := by rw [hcan, one_mul]
          rwa [hlhs] at h1
        rw [norm_mul]
        calc ‖G y‖ * ‖gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y‖
            ≤ (2 * KG * (1 + dotProduct y y) ^ kG) *
                ((K0 * (1 + (d : ℝ) * Mm' ^ 2) ^ (kG + d) * (1 + Mmax) ^ (kG + d) *
                  (Real.sqrt δ)⁻¹ ^ (d + 0)) * (1 + dotProduct y y)⁻¹ ^ (kG + d)) :=
              mul_le_mul hGy hgd_div (norm_nonneg _) (by positivity)
          _ = dom y := by
              dsimp only [dom, D0]
              have hpow : (1 + dotProduct y y)⁻¹ ^ (kG + d) =
                  (1 + dotProduct y y)⁻¹ ^ kG * (1 + dotProduct y y)⁻¹ ^ d := pow_add _ kG d
              have hcancel : (1 + dotProduct y y) ^ kG * (1 + dotProduct y y)⁻¹ ^ kG = 1 := by
                rw [← mul_pow, mul_inv_cancel₀ h1y_pos.ne', one_pow]
              rw [hpow]
              calc (2 * KG * (1 + dotProduct y y) ^ kG) *
                    (K0 * (1 + (d : ℝ) * Mm' ^ 2) ^ (kG + d) * (1 + Mmax) ^ (kG + d) *
                      (Real.sqrt δ)⁻¹ ^ (d + 0) *
                      ((1 + dotProduct y y)⁻¹ ^ kG * (1 + dotProduct y y)⁻¹ ^ d))
                  = (2 * KG * (K0 * (1 + (d : ℝ) * Mm' ^ 2) ^ (kG + d) * (1 + Mmax) ^ (kG + d) *
                      (Real.sqrt δ)⁻¹ ^ (d + 0))) *
                    ((1 + dotProduct y y) ^ kG * (1 + dotProduct y y)⁻¹ ^ kG) *
                    (1 + dotProduct y y)⁻¹ ^ d := by ring
                _ = _ := by rw [hcancel, mul_one]
    have hΦ_eq : Φ =ᶠ[𝓝 t₀] fun t : ℝ ↦
        ∫ y, G y * gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y := by
      filter_upwards [isOpen_Ioi.mem_nhds ht₀_pos] with t (ht : 0 < t)
      simp [Φ, not_le.mpr ht]
    have hΦ_t0 : Φ t₀ =
        ∫ y, G y * gaussDensity (B.condMean t₀.toNNReal ω x) (covMat B t₀.toNNReal ω) y := by
      simp [Φ, not_le.mpr ht₀_pos]
    have hcontAt : ContinuousAt Φ t₀ := by
      rw [ContinuousAt, hΦ_t0]
      exact hIoo_tendsto.congr' hΦ_eq.symm
    exact hcontAt.continuousWithinAt

/-- Continuity of `t ↦ ∫ y, G y ∂(B.evolvedMeasure f₀ t)` on `[0, ∞)` for every continuous
polynomial-growth observable `G`. -/
theorem BoundaryLangevinDiffusion.continuousOn_integral_evolvedMeasure
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {G : (ι → ℝ) → ℝ} (hG_cont : Continuous G) (hG_poly : HasPolynomialGrowth G) :
    ContinuousOn (fun t : ℝ ↦ ∫ y, G y ∂(B.evolvedMeasure f₀ t)) (Set.Ici 0) := by
  intro t₀ ht₀
  let T : ℝ := max 1 (t₀ + 1)
  have ht₀_lt_T : t₀ < T := lt_of_lt_of_le (lt_add_one t₀) (le_max_right _ _)
  obtain ⟨C, k, hC_nn, hbd⟩ := exists_condExpect_poly_bound B hA₀ hX hG_poly T.toNNReal
  let Φ : ℝ → (ι → ℝ) → MultiWienerSpace κ → ℝ := fun t x ω ↦
    if t ≤ 0 then G x else
      ∫ y, G y * gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y
  have hΦ_meas (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : ι → ℝ) :
      AEStronglyMeasurable (fun ω ↦ Φ t x ω) (multiWienerMeasure κ) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [Φ, le_rfl, ↓reduceIte]; exact aestronglyMeasurable_const
    · simp only [Φ, not_le.mpr ht_pos, ↓reduceIte]
      have hasm : AEStronglyMeasurable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦
          G p.1 * gaussDensity (B.condMean t.toNNReal p.2 x) (covMat B t.toNNReal p.2) p.1)
          ((volume : Measure (ι → ℝ)).prod (multiWienerMeasure κ)) :=
        (hG_cont.comp continuous_fst).aestronglyMeasurable.mul
          (B.aestronglyMeasurable_gaussDensity_prod_y_omega hA₀ hX ht_pos x)
      exact (hasm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
  have hΦ_bound (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : ι → ℝ) :
      ∀ᵐ ω ∂(multiWienerMeasure κ), ‖Φ t x ω‖ ≤ C * (1 + ‖x‖ ^ k) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · filter_upwards [hbd] with ω hω
      simp only [Φ, le_rfl, ↓reduceIte]
      exact (hω 0 zero_le).1 x
    · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX, hbd] with ω hpos hω
      simp only [Φ, not_le.mpr ht_pos, ↓reduceIte]
      have hC := hpos t.toNNReal (Real.toNNReal_pos.mpr ht_pos)
      have htT : t.toNNReal ≤ T.toNNReal := Real.toNNReal_le_toNNReal ht.2
      rw [integral_mul_gaussDensity_eq hC G]
      exact (norm_integral_le_integral_norm _).trans ((hω t.toNNReal htT).2 hC x)
  have hinner_cont (x : ι → ℝ) :
      ContinuousOn (fun t : ℝ ↦ ∫ ω, Φ t x ω ∂(multiWienerMeasure κ)) (Set.Icc 0 T) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ C * (1 + ‖x‖ ^ k))
      (fun t ht ↦ hΦ_meas t ht x) (fun t ht ↦ hΦ_bound t ht x) (integrable_const _) ?_
    filter_upwards [B.ae_forall_continuousOn_condExpect hA₀ hX hG_cont hG_poly] with ω hω
    exact (hω x).mono fun t ht ↦ ht.1
  have hdom_x : Integrable (fun x : ι → ℝ ↦ (C * (1 + ‖x‖ ^ k)) * f₀ x)
      (gaussianRefMeasure ι B.TPlus) :=
    hf₀.2.2.2.1 (continuous_const.mul (continuous_const.add (continuous_norm.pow k)))
      (by rw [hasPolynomialGrowth_iff]; exact ⟨C, k, hC_nn, fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]⟩)
  have houter_cont : ContinuousOn (fun t : ℝ ↦
      ∫ x, f₀ x * (∫ ω, Φ t x ω ∂(multiWienerMeasure κ)) ∂(gaussianRefMeasure ι B.TPlus))
      (Set.Icc 0 T) := by
    refine continuousOn_of_dominated (bound := fun x ↦ (C * (1 + ‖x‖ ^ k)) * f₀ x) ?_ ?_
      hdom_x (ae_of_all _ fun x ↦ continuousOn_const.mul (hinner_cont x))
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · have hrew : (fun x ↦ f₀ x * ∫ ω, Φ 0 x ω ∂(multiWienerMeasure κ)) =
            fun x ↦ f₀ x * G x := funext fun x ↦ by simp [Φ]
        rw [hrew]; exact (hf₀.1.continuous.mul hG_cont).aestronglyMeasurable
      · have hrew : (fun x ↦ f₀ x * ∫ ω, Φ t x ω ∂(multiWienerMeasure κ)) =
            fun x ↦ f₀ x * (∫ y, G y * B.transitionKernel t x y) := funext fun x ↦ by
          congr 1
          have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht_pos
          have hasm : AEStronglyMeasurable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦
              G p.1 * gaussDensity (B.condMean t.toNNReal p.2 x) (covMat B t.toNNReal p.2) p.1)
              ((volume : Measure (ι → ℝ)).prod (multiWienerMeasure κ)) :=
            (hG_cont.comp continuous_fst).aestronglyMeasurable.mul
              (B.aestronglyMeasurable_gaussDensity_prod_y_omega hA₀ hX ht_pos x)
          have hprod : Integrable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦
              G p.1 * gaussDensity (B.condMean t.toNNReal p.2 x) (covMat B t.toNNReal p.2) p.1)
              ((volume : Measure (ι → ℝ)).prod (multiWienerMeasure κ)) := by
            refine (integrable_prod_iff' hasm).mpr ⟨?_, ?_⟩
            · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
              exact integrable_mul_gaussDensity_of_hasPolynomialGrowth
                (hpos t.toNNReal ht') hG_cont hG_poly
            · refine (integrable_const (C * (1 + ‖x‖ ^ k))).mono'
                ((hasm.norm.comp_measurePreserving
                  Measure.measurePreserving_swap).integral_prod_right') ?_
              filter_upwards [B.ae_forall_covMat_posDef hA₀ hX, hbd] with ω hpos hω
              have hC := hpos t.toNNReal ht'
              rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
              have hr : (fun y ↦ ‖G y * gaussDensity (B.condMean t.toNNReal ω x)
                    (covMat B t.toNNReal ω) y‖) =
                  fun y ↦ ‖G y‖ * gaussDensity (B.condMean t.toNNReal ω x)
                    (covMat B t.toNNReal ω) y := funext fun y ↦ by
                rw [norm_mul, Real.norm_of_nonneg (gaussDensity_nonneg hC y)]
              rw [hr, integral_mul_gaussDensity_eq hC (fun y ↦ ‖G y‖)]
              exact (hω t.toNNReal (Real.toNNReal_le_toNNReal ht.2)).2 hC x
          have hrew2 : (fun y ↦ G y * B.transitionKernel t x y) = fun y ↦
              ∫ ω, G y * gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y
                ∂(multiWienerMeasure κ) := funext fun y ↦ by
            rw [BoundaryLangevinDiffusion.transitionKernel_apply, integral_const_mul]
          simp only [Φ, not_le.mpr ht_pos, ↓reduceIte]
          rw [hrew2, ← integral_prod _ hprod, integral_prod_symm _ hprod]
        rw [hrew]
        have hcont_p : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
            G p.1 * B.transitionKernel t p.2 p.1) :=
          (hG_cont.comp continuous_fst).mul (B.continuous_transitionKernel_prod hA₀ hX ht_pos)
        exact hf₀.1.continuous.aestronglyMeasurable.mul
          hcont_p.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    · intro t ht
      refine ae_of_all _ fun x ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hf₀.2.1 x), mul_comm (C * (1 + ‖x‖ ^ k))]
      refine mul_le_mul_of_nonneg_left ?_ (hf₀.2.1 x).le
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom_w : Integrable (fun _ : MultiWienerSpace κ ↦ C * (1 + ‖x‖ ^ k))
          (multiWienerMeasure κ) := integrable_const _
      have hint_w : Integrable (fun ω ↦ ‖Φ t x ω‖) (multiWienerMeasure κ) :=
        hdom_w.mono' (hΦ_meas t ht x).norm (by
          filter_upwards [hΦ_bound t ht x] with ω hω
          rwa [norm_norm])
      exact (integral_mono_ae hint_w hdom_w (hΦ_bound t ht x)).trans_eq (by simp)
  have heq : EqOn (fun t : ℝ ↦ ∫ y, G y ∂(B.evolvedMeasure f₀ t))
      (fun t : ℝ ↦ ∫ x, f₀ x * (∫ ω, Φ t x ω ∂(multiWienerMeasure κ))
        ∂(gaussianRefMeasure ι B.TPlus)) (Set.Icc 0 T) := by
    intro t ht
    dsimp only
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [(B.integrable_evolvedMeasure_of_hasPolynomialGrowth
        hA₀ hX hf₀ hG_cont hG_poly le_rfl).2.2, B.evolvedDensity_zero]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [Φ, mul_comm]
    · rw [B.integral_evolvedMeasure_eq_integral_mul_evolvedRho hA₀ hX hf₀ G ht_pos.le,
        (B.integrable_mul_evolvedRho_and_integral_eq hA₀ hX hf₀ hG_cont hG_poly ht_pos).2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [Φ, not_le.mpr ht_pos]
  have hcont_Icc : ContinuousOn (fun t : ℝ ↦ ∫ y, G y ∂(B.evolvedMeasure f₀ t)) (Set.Icc 0 T) :=
    houter_cont.congr heq
  have hmem : Set.Icc 0 T ∈ 𝓝[Set.Ici 0] t₀ := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio T, isOpen_Iio, ht₀_lt_T, fun t ⟨ht1, ht2⟩ ↦ ⟨ht2, ht1.le⟩⟩
  exact (hcont_Icc t₀ ⟨ht₀, ht₀_lt_T.le⟩).mono_of_mem_nhdsWithin hmem

theorem BoundaryLangevinDiffusion.integrableOn_integral_evolvedMeasure
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {G : (ι → ℝ) → ℝ} (hG_cont : Continuous G) (hG_poly : HasPolynomialGrowth G)
    {t : ℝ} (_ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ ∫ y, G y ∂(B.evolvedMeasure f₀ s)) (Set.Icc 0 t) volume :=
  ((B.continuousOn_integral_evolvedMeasure hA₀ hX hf₀ hG_cont hG_poly).mono
    Set.Icc_subset_Ici_self).integrableOn_Icc

end PolynomialExpectationAndContinuity

/-! ### Section 2: Lifted Characteristic-Function Dynkin Identities on `B.evolvedMeasure` -/

section LiftedFourierDynkin

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private lemma setIntegral_Ioc_nnvolume_eq_Icc_volume {t : ℝ} (ht : 0 ≤ t) (h : ℝ → ℝ) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t.toNNReal, h (s : ℝ) ∂nnvolume =
      ∫ s in Set.Icc 0 t, h s := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc 0 t = Set.Ioc (0 : ℝ≥0) t.toNNReal := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_pos, Real.le_toNNReal_iff_coe_le ht]
  conv_rhs => rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hsub : Set.Ioc 0 t ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
  calc ∫ s in Set.Ioc (0 : ℝ≥0) t.toNNReal, h (s : ℝ) ∂nnvolume
      = ∫ s in ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc 0 t, h (s : ℝ) ∂nnvolume := by rw [hpre]
    _ = ∫ s in Set.Ioc 0 t, h s ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) :=
        (he.setIntegral_map (g := h) (s := Set.Ioc 0 t)).symm
    _ = ∫ s in Set.Ioc 0 t, h s ∂(volume.restrict (Set.Ici 0)) := by
        rw [TauCeti.map_coe_nnvolume]
    _ = ∫ s in Set.Ioc 0 t, h s := by
        rw [Measure.restrict_restrict_of_subset hsub]

/-- Unified Fubini lift turning a conditional Gaussian characteristic-function Itô–Dynkin identity
into an integrated Dynkin identity on `B.evolvedMeasure f₀ t`. -/
private lemma BoundaryLangevinDiffusion.integral_evolvedMeasure_sub_eq_of_charFun_dynkin
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {F G₁ G₂ : (ι → ℝ) → ℝ} {c : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_poly : HasPolynomialGrowth F)
    (hG₁_cont : Continuous G₁) (hG₁_poly : HasPolynomialGrowth G₁)
    (hG₂_cont : Continuous G₂) (hG₂_poly : HasPolynomialGrowth G₂)
    (hc_cont : Continuous c)
    (hgen : ∀ s y, B.generatorAt s F y = G₁ y + c s * G₂ y)
    {Φ drift : ℝ≥0 → MultiWienerSpace κ → (ι → ℝ) → ℝ}
    (hdyn : ∀ (T : ℝ≥0) (x : ι → ℝ),
      (∫ ω, Φ T ω x ∂(multiWienerMeasure κ)) - F x =
        ∫ s in Set.Ioc 0 T, (∫ ω, drift s ω x ∂(multiWienerMeasure κ)) ∂nnvolume)
    (hΦ_eq : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ s : ℝ≥0, 0 < s → ∀ x,
      Φ s ω x = ∫ y, F y * gaussDensity (B.condMean s ω x) (covMat B s ω) y)
    (hdrift_eq : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ s : ℝ≥0, 0 < s → ∀ x,
      drift s ω x =
        ∫ y, B.generatorAt (s : ℝ) F y * gaussDensity (B.condMean s ω x) (covMat B s ω) y)
    (hdrift_cont : ∀ᵐ ω ∂(multiWienerMeasure κ),
      Continuous (fun p : ℝ≥0 × (ι → ℝ) ↦ drift p.1 ω p.2))
    (hdrift_meas : ∀ (s : ℝ≥0) (x : ι → ℝ), Measurable (fun ω ↦ drift s ω x))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ y, F y ∂(B.evolvedMeasure f₀ t)) - (∫ y, F y ∂(B.evolvedMeasure f₀ 0)) =
      ∫ s in Set.Icc 0 t, (∫ y, B.generatorAt s F y ∂(B.evolvedMeasure f₀ s)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let T : ℝ≥0 := t.toNNReal
  have hT_pos : 0 < T := Real.toNNReal_pos.mpr ht_pos
  have hT_coe : (T : ℝ) = t := Real.coe_toNNReal t ht
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc_cont.continuousOn (s := Set.Icc 0 t))
  let Mc' : ℝ := max 0 Mc
  have hMc'_nn : 0 ≤ Mc' := le_max_left _ _
  let Gabs : (ι → ℝ) → ℝ := fun y ↦ ‖G₁ y‖ + Mc' * ‖G₂ y‖
  have hGabs_cont : Continuous Gabs := hG₁_cont.norm.add (continuous_const.mul hG₂_cont.norm)
  have hGabs_poly : HasPolynomialGrowth Gabs :=
    (show HasPolynomialGrowth (fun y ↦ ‖G₁ y‖) by
      rw [hasPolynomialGrowth_norm_iff]; exact hG₁_poly).add
      ((show HasPolynomialGrowth (fun y ↦ ‖G₂ y‖) by
        rw [hasPolynomialGrowth_norm_iff]; exact hG₂_poly).const_mul Mc')
  obtain ⟨CG, kG, hCG_nn, hbd⟩ := exists_condExpect_poly_bound B hA₀ hX hGabs_poly T
  have hdrift_bd (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) (x : ι → ℝ) :
      ∀ᵐ ω ∂(multiWienerMeasure κ), ‖drift s ω x‖ ≤ CG * (1 + ‖x‖ ^ kG) := by
    filter_upwards [B.ae_forall_covMat_posDef hA₀ hX, hdrift_eq, hbd] with ω hpos hdr hω
    have hC := hpos s hs.1
    rw [hdr s hs.1 x]
    have hgen_le (y : ι → ℝ) : ‖B.generatorAt (s : ℝ) F y‖ ≤ Gabs y := by
      rw [hgen (s : ℝ) y]
      have hcs : ‖c (s : ℝ)‖ ≤ Mc' :=
        (hMc (s : ℝ) ⟨s.coe_nonneg, hT_coe ▸ NNReal.coe_le_coe.mpr hs.2⟩).trans (le_max_right _ _)
      calc ‖G₁ y + c (s : ℝ) * G₂ y‖
          ≤ ‖G₁ y‖ + ‖c (s : ℝ)‖ * ‖G₂ y‖ := (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ ‖G₁ y‖ + Mc' * ‖G₂ y‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hcs (norm_nonneg _))
    have hint1 : Integrable (fun y ↦ ‖B.generatorAt (s : ℝ) F y *
        gaussDensity (B.condMean s ω x) (covMat B s ω) y‖) volume := by
      have hc : Continuous (fun y ↦ B.generatorAt (s : ℝ) F y) := by
        have hrew : (fun y ↦ B.generatorAt (s : ℝ) F y) = fun y ↦ G₁ y + c (s : ℝ) * G₂ y :=
          funext (hgen (s : ℝ))
        rw [hrew]; exact hG₁_cont.add (continuous_const.mul hG₂_cont)
      have hp : HasPolynomialGrowth (fun y ↦ B.generatorAt (s : ℝ) F y) := by
        rw [hasPolynomialGrowth_iff] at hGabs_poly ⊢
        obtain ⟨K, k, hK, hKa⟩ := hGabs_poly
        exact ⟨K, k, hK, fun y ↦ (hgen_le y).trans (by
          simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Gabs y by dsimp [Gabs]; positivity)]
            using hKa y)⟩
      exact (integrable_mul_gaussDensity_of_hasPolynomialGrowth hC hc hp).norm
    have hint2 : Integrable (fun y ↦ Gabs y *
        gaussDensity (B.condMean s ω x) (covMat B s ω) y) volume :=
      integrable_mul_gaussDensity_of_hasPolynomialGrowth hC hGabs_cont hGabs_poly
    calc ‖∫ y, B.generatorAt (s : ℝ) F y * gaussDensity (B.condMean s ω x) (covMat B s ω) y‖
        ≤ ∫ y, ‖B.generatorAt (s : ℝ) F y * gaussDensity (B.condMean s ω x) (covMat B s ω) y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, Gabs y * gaussDensity (B.condMean s ω x) (covMat B s ω) y := by
          refine integral_mono hint1 hint2 fun y ↦ ?_
          rw [norm_mul, Real.norm_of_nonneg (gaussDensity_nonneg hC y)]
          exact mul_le_mul_of_nonneg_right (hgen_le y) (gaussDensity_nonneg hC y)
      _ = ∫ z, ‖Gabs (B.condMean s ω x + (posDefFactor hC).mulVec z)‖
            ∂(gaussianRefMeasure ι 1) := by
          rw [integral_mul_gaussDensity_eq hC Gabs]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          exact (Real.norm_of_nonneg (by dsimp [Gabs]; positivity)).symm
      _ ≤ CG * (1 + ‖x‖ ^ kG) := (hω s hs.2).2 hC x
  let D : ℝ≥0 → (ι → ℝ) → ℝ := fun s x ↦ ∫ ω, drift s ω x ∂(multiWienerMeasure κ)
  have hD_cont : ContinuousOn (fun p : ℝ≥0 × (ι → ℝ) ↦ D p.1 p.2) (Set.Ioc 0 T ×ˢ Set.univ) := by
    intro ⟨s₀, x₀⟩ hp₀
    let R : ℝ := ‖x₀‖ + 1
    have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
    have hball_cont : ContinuousOn (fun p : ℝ≥0 × (ι → ℝ) ↦ D p.1 p.2)
        (Set.Ioc 0 T ×ˢ Metric.ball (0 : ι → ℝ) R) := by
      refine continuousOn_of_dominated (bound := fun _ ↦ CG * (1 + R ^ kG))
        (fun p _ ↦ (hdrift_meas p.1 p.2).aestronglyMeasurable)
        (fun p hp ↦ ?_) (integrable_const _) ?_
      · filter_upwards [hdrift_bd p.1 hp.1 p.2] with ω hω
        have hxR : ‖p.2‖ ≤ R := (mem_ball_zero_iff.mp hp.2).le
        exact hω.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hxR kG)) hCG_nn)
      · filter_upwards [hdrift_cont] with ω hω
        exact hω.continuousOn
    have hmem : Set.Ioc 0 T ×ˢ Metric.ball (0 : ι → ℝ) R ∈
        𝓝[Set.Ioc 0 T ×ˢ Set.univ] (s₀, x₀) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.univ ×ˢ Metric.ball (0 : ι → ℝ) R, isOpen_univ.prod Metric.isOpen_ball,
        ⟨Set.mem_univ _, by simp [Metric.mem_ball, dist_zero_right, R]⟩, ?_⟩
      rintro ⟨s, x⟩ ⟨⟨_, hx⟩, ⟨hs, _⟩⟩
      exact ⟨hs, hx⟩
    exact (hball_cont (s₀, x₀)
      ⟨hp₀.1, by simp [Metric.mem_ball, dist_zero_right, R]⟩).mono_of_mem_nhdsWithin hmem
  have hD_bd (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) (x : ι → ℝ) :
      ‖D s x‖ ≤ CG * (1 + ‖x‖ ^ kG) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : Integrable (fun _ : MultiWienerSpace κ ↦ CG * (1 + ‖x‖ ^ kG))
        (multiWienerMeasure κ) := integrable_const _
    have hint : Integrable (fun ω ↦ ‖drift s ω x‖) (multiWienerMeasure κ) :=
      hdom.mono' (hdrift_meas s x).aestronglyMeasurable.norm (by
        filter_upwards [hdrift_bd s hs x] with ω hω; rwa [norm_norm])
    exact (integral_mono_ae hint hdom (hdrift_bd s hs x)).trans_eq (by simp)
  have hdom_x : Integrable (fun x : ι → ℝ ↦ (CG * (1 + ‖x‖ ^ kG)) * f₀ x)
      (gaussianRefMeasure ι B.TPlus) :=
    hf₀.2.2.2.1 (continuous_const.mul (continuous_const.add (continuous_norm.pow kG)))
      (by rw [hasPolynomialGrowth_iff]; exact ⟨CG, kG, hCG_nn, fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]⟩)
  have hprod_int : Integrable (fun p : ℝ≥0 × (ι → ℝ) ↦ f₀ p.2 * D p.1 p.2)
      ((nnvolume.restrict (Set.Ioc 0 T)).prod (gaussianRefMeasure ι B.TPlus)) := by
    have hasm : AEStronglyMeasurable (fun p : ℝ≥0 × (ι → ℝ) ↦ f₀ p.2 * D p.1 p.2)
        ((nnvolume.restrict (Set.Ioc 0 T)).prod (gaussianRefMeasure ι B.TPlus)) := by
      have hmeas_eq : (nnvolume.restrict (Set.Ioc 0 T)).prod (gaussianRefMeasure ι B.TPlus) =
          (nnvolume.prod (gaussianRefMeasure ι B.TPlus)).restrict (Set.Ioc 0 T ×ˢ Set.univ) := by
        conv_lhs => rw [← Measure.restrict_univ (μ := gaussianRefMeasure ι B.TPlus)]
        rw [Measure.prod_restrict]
      rw [hmeas_eq]
      exact ((hf₀.1.continuous.comp continuous_snd).continuousOn.mul hD_cont).aestronglyMeasurable
        (measurableSet_Ioc.prod MeasurableSet.univ)
    have hdom_prod : Integrable (fun p : ℝ≥0 × (ι → ℝ) ↦ (CG * (1 + ‖p.2‖ ^ kG)) * f₀ p.2)
        ((nnvolume.restrict (Set.Ioc 0 T)).prod (gaussianRefMeasure ι B.TPlus)) := by
      have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      exact hdom_x.comp_snd (nnvolume.restrict (Set.Ioc 0 T))
    refine hdom_prod.mono' hasm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hf₀.2.1 p.2), mul_comm (CG * (1 + ‖p.2‖ ^ kG))]
    exact mul_le_mul_of_nonneg_left (hD_bd p.1 hp p.2) (hf₀.2.1 p.2).le
  have hF_t : ∫ x, f₀ x * (∫ ω, Φ T ω x ∂(multiWienerMeasure κ))
        ∂(gaussianRefMeasure ι B.TPlus) =
      ∫ y, F y ∂(B.evolvedMeasure f₀ t) := by
    rw [B.integral_evolvedMeasure_eq_integral_mul_evolvedRho hA₀ hX hf₀ F ht,
      (B.integrable_mul_evolvedRho_and_integral_eq hA₀ hX hf₀ hF_cont hF_poly ht_pos).2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hΦ_eq] with ω hω
    exact hω T hT_pos x
  have hF_0 : ∫ x, f₀ x * F x ∂(gaussianRefMeasure ι B.TPlus) =
      ∫ y, F y ∂(B.evolvedMeasure f₀ 0) := by
    rw [(B.integrable_evolvedMeasure_of_hasPolynomialGrowth hA₀ hX hf₀ hF_cont hF_poly le_rfl).2.2,
      B.evolvedDensity_zero]
    refine integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hint_f0F : Integrable (fun x ↦ f₀ x * F x) (gaussianRefMeasure ι B.TPlus) := by
    have h1 := hf₀.2.2.2.1 hF_cont hF_poly
    exact h1.congr (ae_of_all _ fun x ↦ mul_comm _ _)
  have hint_f0Φ : Integrable (fun x ↦ f₀ x * ∫ ω, Φ T ω x ∂(multiWienerMeasure κ))
      (gaussianRefMeasure ι B.TPlus) := by
    have hsub_eq : (fun x ↦ f₀ x * ∫ ω, Φ T ω x ∂(multiWienerMeasure κ)) =
        fun x ↦ (∫ s in Set.Ioc 0 T, f₀ x * D s x ∂nnvolume) + f₀ x * F x := funext fun x ↦ by
      have h1 := congrArg (f₀ x * ·) (hdyn T x)
      rw [mul_sub] at h1
      have h2 : f₀ x * ∫ s in Set.Ioc 0 T, D s x ∂nnvolume =
          ∫ s in Set.Ioc 0 T, f₀ x * D s x ∂nnvolume :=
        (integral_const_mul (f₀ x) (fun s ↦ D s x)).symm
      dsimp only [D] at h2
      linarith
    rw [hsub_eq]
    exact hprod_int.integral_prod_right.add hint_f0F
  have hlhs : (∫ y, F y ∂(B.evolvedMeasure f₀ t)) - (∫ y, F y ∂(B.evolvedMeasure f₀ 0)) =
      ∫ x, f₀ x * (∫ s in Set.Ioc 0 T, D s x ∂nnvolume) ∂(gaussianRefMeasure ι B.TPlus) := by
    rw [← hF_t, ← hF_0, ← integral_sub hint_f0Φ hint_f0F]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← mul_sub, hdyn T x]
  rw [hlhs]
  have hswap : ∫ x, f₀ x * (∫ s in Set.Ioc 0 T, D s x ∂nnvolume) ∂(gaussianRefMeasure ι B.TPlus) =
      ∫ s in Set.Ioc 0 T, (∫ x, f₀ x * D s x ∂(gaussianRefMeasure ι B.TPlus)) ∂nnvolume := by
    have hrew : (fun x ↦ f₀ x * ∫ s in Set.Ioc 0 T, D s x ∂nnvolume) =
        fun x ↦ ∫ s in Set.Ioc 0 T, f₀ x * D s x ∂nnvolume :=
      funext fun x ↦ (integral_const_mul (f₀ x) _).symm
    rw [hrew, ← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
  rw [hswap]
  have hinner_eq : ∫ s in Set.Ioc 0 T, (∫ x, f₀ x * D s x ∂(gaussianRefMeasure ι B.TPlus))
        ∂nnvolume =
      ∫ s in Set.Ioc 0 T, (∫ y, B.generatorAt (s : ℝ) F y ∂(B.evolvedMeasure f₀ (s : ℝ)))
        ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_pos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs.1
    have hgen_cont : Continuous (fun y ↦ B.generatorAt (s : ℝ) F y) := by
      have hrew : (fun y ↦ B.generatorAt (s : ℝ) F y) = fun y ↦ G₁ y + c (s : ℝ) * G₂ y :=
        funext (hgen (s : ℝ))
      rw [hrew]; exact hG₁_cont.add (continuous_const.mul hG₂_cont)
    have hgen_poly : HasPolynomialGrowth (fun y ↦ B.generatorAt (s : ℝ) F y) := by
      rw [hasPolynomialGrowth_iff] at hGabs_poly ⊢
      obtain ⟨K, k, hK, hKa⟩ := hGabs_poly
      refine ⟨K, k, hK, fun y ↦ ?_⟩
      have hcs : ‖c (s : ℝ)‖ ≤ Mc' :=
        (hMc (s : ℝ) ⟨s.coe_nonneg, hT_coe ▸ NNReal.coe_le_coe.mpr hs.2⟩).trans (le_max_right _ _)
      have hle : ‖B.generatorAt (s : ℝ) F y‖ ≤ Gabs y := by
        rw [hgen (s : ℝ) y]
        calc ‖G₁ y + c (s : ℝ) * G₂ y‖
            ≤ ‖G₁ y‖ + ‖c (s : ℝ)‖ * ‖G₂ y‖ := (norm_add_le _ _).trans (by rw [norm_mul])
          _ ≤ ‖G₁ y‖ + Mc' * ‖G₂ y‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hcs (norm_nonneg _))
      exact hle.trans (by
        simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Gabs y by dsimp [Gabs]; positivity)]
          using hKa y)
    rw [B.integral_evolvedMeasure_eq_integral_mul_evolvedRho hA₀ hX hf₀ _ hs_pos.le,
      (B.integrable_mul_evolvedRho_and_integral_eq hA₀ hX hf₀ hgen_cont hgen_poly hs_pos).2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hdrift_eq] with ω hω
    simpa [Real.toNNReal_coe] using hω s hs.1 x
  rw [hinner_eq]
  exact setIntegral_Ioc_nnvolume_eq_Icc_volume ht
    (fun s ↦ ∫ y, B.generatorAt s F y ∂(B.evolvedMeasure f₀ s))

private lemma BoundaryLangevinDiffusion.continuous_charFun_of
    (B : BoundaryLangevinDiffusion ι κ) {X : Type*} [TopologicalSpace X]
    {t : X → ℝ} {m : X → ι → ℝ} {C : X → Matrix ι ι ℝ}
    (ht : Continuous t) (hm : Continuous m) (hC : Continuous C) (ξ : ι → ℝ) :
    Continuous (fun p ↦ charFunRe ξ (m p) (C p)) ∧
      Continuous (fun p ↦ charFunIm ξ (m p) (C p)) ∧
      Continuous (fun p ↦ B.charFunDriftCoeffRe ξ (m p) (C p)) ∧
      Continuous (fun p ↦ B.charFunDriftCoeffIm (t p) ξ (m p) (C p)) := by
  have hC_ent (i j : ι) : Continuous (fun p ↦ C p i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hC)
  have hlin_m (u : ι → ℝ) : Continuous (fun p ↦ dotProduct u (m p)) :=
    continuous_finsetSum Finset.univ fun i _ ↦ ((continuous_apply i).comp hm).const_mul (u i)
  have hlin_Mm (u : ι → ℝ) (M : Matrix ι ι ℝ) :
      Continuous (fun p ↦ dotProduct u (M.mulVec (m p))) := by
    have hrew : (fun p ↦ dotProduct u (M.mulVec (m p))) = fun p ↦ dotProduct (Mᵀ.mulVec u) (m p) :=
      funext fun p ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hrew]; exact hlin_m _
  have hlin_C (u v : ι → ℝ) : Continuous (fun p ↦ dotProduct u ((C p).mulVec v)) := by
    have hrew : (fun p ↦ dotProduct u ((C p).mulVec v)) =
        fun p ↦ ∑ i : ι, u i * ∑ j : ι, C p i j * v j :=
      funext fun p ↦ by simp only [dotProduct, Matrix.mulVec]
    rw [hrew]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_finsetSum Finset.univ fun j _ ↦ (hC_ent i j).mul_const (v j)).const_mul (u i)
  have hlin_MC (u v : ι → ℝ) (M : Matrix ι ι ℝ) :
      Continuous (fun p ↦ dotProduct u (M.mulVec ((C p).mulVec v))) := by
    have hrew : (fun p ↦ dotProduct u (M.mulVec ((C p).mulVec v))) =
        fun p ↦ dotProduct (Mᵀ.mulVec u) ((C p).mulVec v) :=
      funext fun p ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hrew]; exact hlin_C _ _
  have hvecB : Continuous (fun p ↦ dotProduct ξ (B.vecB (t p))) := by
    have hrew : (fun p ↦ dotProduct ξ (B.vecB (t p))) =
        fun p ↦ ∑ i : ι, ξ i * ((B.scale * B.τExt (t p)) * (Pi.single B.iPlus (1 : ℝ) : ι → ℝ) i) :=
      funext fun p ↦ by
        simp only [dotProduct, BoundaryLangevinDiffusion.vecB_def, Pi.smul_apply, smul_eq_mul]
    rw [hrew]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (((B.contDiff_τExt.continuous.comp ht).const_mul B.scale).mul_const
        ((Pi.single B.iPlus (1 : ℝ) : ι → ℝ) i)).const_mul (ξ i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hrew : (fun p ↦ charFunRe ξ (m p) (C p)) =
        fun p ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct ξ ((C p).mulVec ξ)) *
          Real.cos (dotProduct ξ (m p)) :=
      funext fun p ↦ charFunRe_apply ξ _ _
    rw [hrew]
    exact (Real.continuous_exp.comp ((hlin_C ξ ξ).const_mul (-(1 / 2 : ℝ)))).mul
      (Real.continuous_cos.comp (hlin_m ξ))
  · have hrew : (fun p ↦ charFunIm ξ (m p) (C p)) =
        fun p ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct ξ ((C p).mulVec ξ)) *
          Real.sin (dotProduct ξ (m p)) :=
      funext fun p ↦ charFunIm_apply ξ _ _
    rw [hrew]
    exact (Real.continuous_exp.comp ((hlin_C ξ ξ).const_mul (-(1 / 2 : ℝ)))).mul
      (Real.continuous_sin.comp (hlin_m ξ))
  · have hrew : (fun p ↦ B.charFunDriftCoeffRe ξ (m p) (C p)) =
        fun p ↦ -dotProduct ξ (B.matD.mulVec ((C p).mulVec ξ)) -
          (1 / 2 : ℝ) * dotProduct ξ (B.matQ.mulVec ξ) -
          (1 / 2 : ℝ) * ∑ k : κ,
            dotProduct ((B.matN k).mulVec ξ) ((C p).mulVec ((B.matN k).mulVec ξ)) +
          (1 / 2 : ℝ) * ∑ k : κ,
            ((-dotProduct ξ ((B.matN k).mulVec ((C p).mulVec ξ))) ^ 2 -
              (dotProduct ξ ((B.matN k).mulVec (m p))) ^ 2) :=
      funext fun p ↦ B.charFunDriftCoeffRe_apply ξ _ _
    rw [hrew]
    have h1 := (hlin_MC ξ ξ B.matD).neg.sub
      (continuous_const (y := (1 / 2 : ℝ) * dotProduct ξ (B.matQ.mulVec ξ)))
    have h2 := h1.sub ((continuous_finsetSum Finset.univ fun k _ ↦
      hlin_C ((B.matN k).mulVec ξ) ((B.matN k).mulVec ξ)).const_mul (1 / 2 : ℝ))
    exact h2.add ((continuous_finsetSum Finset.univ fun k _ ↦
      ((hlin_MC ξ ξ (B.matN k)).neg.pow 2).sub ((hlin_Mm ξ (B.matN k)).pow 2)).const_mul
        (1 / 2 : ℝ))
  · have hrew : (fun p ↦ B.charFunDriftCoeffIm (t p) ξ (m p) (C p)) =
        fun p ↦ (dotProduct ξ (B.matD.mulVec (m p)) + dotProduct ξ (B.vecB (t p))) +
          ∑ k : κ, (-dotProduct ξ ((B.matN k).mulVec ((C p).mulVec ξ))) *
            dotProduct ξ ((B.matN k).mulVec (m p)) :=
      funext fun p ↦ by rw [B.charFunDriftCoeffIm_apply, dotProduct_add]
    rw [hrew]
    exact ((hlin_Mm ξ B.matD).add hvecB).add (continuous_finsetSum Finset.univ fun k _ ↦
      (hlin_MC ξ ξ (B.matN k)).neg.mul (hlin_Mm ξ (B.matN k)))

private lemma BoundaryLangevinDiffusion.ae_continuous_charFun_parts
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (ξ : ι → ℝ) :
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      Continuous (fun p : ℝ≥0 × (ι → ℝ) ↦
        charFunRe ξ (B.condMean p.1 ω p.2) (covMat B p.1 ω)) ∧
      Continuous (fun p : ℝ≥0 × (ι → ℝ) ↦
        charFunIm ξ (B.condMean p.1 ω p.2) (covMat B p.1 ω)) ∧
      Continuous (fun p : ℝ≥0 × (ι → ℝ) ↦
        B.charFunDriftCoeffRe ξ (B.condMean p.1 ω p.2) (covMat B p.1 ω)) ∧
      Continuous (fun p : ℝ≥0 × (ι → ℝ) ↦
        B.charFunDriftCoeffIm (p.1 : ℝ) ξ (B.condMean p.1 ω p.2) (covMat B p.1 ω)) := by
  filter_upwards [ae_forall_flowMat_props B hA₀ hX,
    B.ae_forall_condMean_covMat_cont hA₀ hX] with ω hprops hcont
  have hcm : Continuous (fun p : ℝ≥0 × (ι → ℝ) ↦ B.condMean p.1 ω p.2) := by
    refine continuous_pi fun a ↦ ?_
    have hrew : (fun p : ℝ≥0 × (ι → ℝ) ↦ B.condMean p.1 ω p.2 a) =
        fun p ↦ ∑ b : ι, flowMat B p.1 ω a b * (p.2 b + B.forcingIntegral p.1 ω b) :=
      funext fun p ↦ by simp only [BoundaryLangevinDiffusion.condMean_def, Matrix.mulVec,
        dotProduct, Pi.add_apply]
    rw [hrew]
    refine continuous_finsetSum Finset.univ fun b _ ↦ ?_
    have hΦ : Continuous (fun p : ℝ≥0 × (ι → ℝ) ↦ flowMat B p.1 ω a b) :=
      ((continuous_apply b).comp ((continuous_apply a).comp hprops.1)).comp continuous_fst
    have hF : Continuous (fun p : ℝ≥0 × (ι → ℝ) ↦ B.forcingIntegral p.1 ω b) :=
      ((continuous_apply b).comp hcont.1).comp continuous_fst
    have hx : Continuous (fun p : ℝ≥0 × (ι → ℝ) ↦ p.2 b) :=
      (continuous_apply b).comp continuous_snd
    exact hΦ.mul (hx.add hF)
  exact B.continuous_charFun_of (NNReal.continuous_coe.comp continuous_fst) hcm
    (hcont.2.2.2.2.1.comp continuous_fst) ξ

private lemma BoundaryLangevinDiffusion.measurable_charFun_of
    (B : BoundaryLangevinDiffusion ι κ) {Ω : Type*} [MeasurableSpace Ω]
    {m : Ω → ι → ℝ} {C : Ω → Matrix ι ι ℝ} (hm : Measurable m) (hC : Measurable C)
    (ξ : ι → ℝ) (t : ℝ) :
    Measurable (fun ω ↦ charFunRe ξ (m ω) (C ω)) ∧
      Measurable (fun ω ↦ charFunIm ξ (m ω) (C ω)) ∧
      Measurable (fun ω ↦ B.charFunDriftCoeffRe ξ (m ω) (C ω)) ∧
      Measurable (fun ω ↦ B.charFunDriftCoeffIm t ξ (m ω) (C ω)) := by
  have hC_ent (i j : ι) : Measurable (fun ω ↦ C ω i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hC)
  have hlin_m (u : ι → ℝ) : Measurable (fun ω ↦ dotProduct u (m ω)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ ((measurable_pi_apply i).comp hm).const_mul (u i)
  have hlin_Mm (u : ι → ℝ) (M : Matrix ι ι ℝ) :
      Measurable (fun ω ↦ dotProduct u (M.mulVec (m ω))) := by
    have hrew : (fun ω ↦ dotProduct u (M.mulVec (m ω))) = fun ω ↦ dotProduct (Mᵀ.mulVec u) (m ω) :=
      funext fun ω ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hrew]; exact hlin_m _
  have hlin_C (u v : ι → ℝ) : Measurable (fun ω ↦ dotProduct u ((C ω).mulVec v)) := by
    have hrew : (fun ω ↦ dotProduct u ((C ω).mulVec v)) =
        fun ω ↦ ∑ i : ι, u i * ∑ j : ι, C ω i j * v j :=
      funext fun ω ↦ by simp only [dotProduct, Matrix.mulVec]
    rw [hrew]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (Finset.measurable_sum Finset.univ fun j _ ↦ (hC_ent i j).mul_const (v j)).const_mul (u i)
  have hlin_MC (u v : ι → ℝ) (M : Matrix ι ι ℝ) :
      Measurable (fun ω ↦ dotProduct u (M.mulVec ((C ω).mulVec v))) := by
    have hrew : (fun ω ↦ dotProduct u (M.mulVec ((C ω).mulVec v))) =
        fun ω ↦ dotProduct (Mᵀ.mulVec u) ((C ω).mulVec v) :=
      funext fun ω ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hrew]; exact hlin_C _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hrew : (fun ω ↦ charFunRe ξ (m ω) (C ω)) =
        fun ω ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct ξ ((C ω).mulVec ξ)) *
          Real.cos (dotProduct ξ (m ω)) :=
      funext fun ω ↦ charFunRe_apply ξ _ _
    rw [hrew]
    exact (Real.measurable_exp.comp ((hlin_C ξ ξ).const_mul (-(1 / 2 : ℝ)))).mul
      (Real.measurable_cos.comp (hlin_m ξ))
  · have hrew : (fun ω ↦ charFunIm ξ (m ω) (C ω)) =
        fun ω ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct ξ ((C ω).mulVec ξ)) *
          Real.sin (dotProduct ξ (m ω)) :=
      funext fun ω ↦ charFunIm_apply ξ _ _
    rw [hrew]
    exact (Real.measurable_exp.comp ((hlin_C ξ ξ).const_mul (-(1 / 2 : ℝ)))).mul
      (Real.measurable_sin.comp (hlin_m ξ))
  · have hrew : (fun ω ↦ B.charFunDriftCoeffRe ξ (m ω) (C ω)) =
        fun ω ↦ -dotProduct ξ (B.matD.mulVec ((C ω).mulVec ξ)) -
          (1 / 2 : ℝ) * dotProduct ξ (B.matQ.mulVec ξ) -
          (1 / 2 : ℝ) * ∑ k : κ,
            dotProduct ((B.matN k).mulVec ξ) ((C ω).mulVec ((B.matN k).mulVec ξ)) +
          (1 / 2 : ℝ) * ∑ k : κ,
            ((-dotProduct ξ ((B.matN k).mulVec ((C ω).mulVec ξ))) ^ 2 -
              (dotProduct ξ ((B.matN k).mulVec (m ω))) ^ 2) :=
      funext fun ω ↦ B.charFunDriftCoeffRe_apply ξ _ _
    rw [hrew]
    have h1 := (hlin_MC ξ ξ B.matD).neg.sub_const ((1 / 2 : ℝ) * dotProduct ξ (B.matQ.mulVec ξ))
    have h2 := h1.sub ((Finset.measurable_sum Finset.univ fun k _ ↦
      hlin_C ((B.matN k).mulVec ξ) ((B.matN k).mulVec ξ)).const_mul (1 / 2 : ℝ))
    exact h2.add ((Finset.measurable_sum Finset.univ fun k _ ↦
      ((hlin_MC ξ ξ (B.matN k)).neg.pow_const 2).sub ((hlin_Mm ξ (B.matN k)).pow_const 2)).const_mul
        (1 / 2 : ℝ))
  · have hrew : (fun ω ↦ B.charFunDriftCoeffIm t ξ (m ω) (C ω)) =
        fun ω ↦ (dotProduct ξ (B.matD.mulVec (m ω)) + dotProduct ξ (B.vecB t)) +
          ∑ k : κ, (-dotProduct ξ ((B.matN k).mulVec ((C ω).mulVec ξ))) *
            dotProduct ξ ((B.matN k).mulVec (m ω)) :=
      funext fun ω ↦ by rw [B.charFunDriftCoeffIm_apply, dotProduct_add]
    rw [hrew]
    exact ((hlin_Mm ξ B.matD).add_const (dotProduct ξ (B.vecB t))).add
      (Finset.measurable_sum Finset.univ fun k _ ↦
        (hlin_MC ξ ξ (B.matN k)).neg.mul (hlin_Mm ξ (B.matN k)))

private lemma BoundaryLangevinDiffusion.measurable_charFun_parts
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (ξ : ι → ℝ) (s : ℝ≥0) (x : ι → ℝ) :
    Measurable (fun ω ↦ charFunRe ξ (B.condMean s ω x) (covMat B s ω)) ∧
      Measurable (fun ω ↦ charFunIm ξ (B.condMean s ω x) (covMat B s ω)) ∧
      Measurable (fun ω ↦ B.charFunDriftCoeffRe ξ (B.condMean s ω x) (covMat B s ω)) ∧
      Measurable (fun ω ↦ B.charFunDriftCoeffIm (s : ℝ) ξ (B.condMean s ω x) (covMat B s ω)) := by
  have hpair : Measurable (fun ω : MultiWienerSpace κ ↦ (x, ω)) :=
    measurable_const.prodMk measurable_id
  exact B.measurable_charFun_of ((B.measurable_condMean hA₀ hX s).comp hpair)
    (B.measurable_covMat s) ξ (s : ℝ)

omit [DecidableEq ι] [Fintype κ] in
private lemma hasPolynomialGrowth_dotProduct_mulVec (ξ : ι → ℝ) (M : Matrix ι ι ℝ) :
    HasPolynomialGrowth (fun y : ι → ℝ ↦ dotProduct ξ (M.mulVec y)) := by
  rw [hasPolynomialGrowth_iff]
  let w : ι → ℝ := Mᵀ.mulVec ξ
  refine ⟨∑ i : ι, |w i|, 1, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun y ↦ ?_⟩
  have hrew : dotProduct ξ (M.mulVec y) = dotProduct w y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hrew, Real.norm_eq_abs, pow_one]
  calc |dotProduct w y| = |∑ i : ι, w i * y i| := rfl
    _ ≤ ∑ i : ι, |w i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, |w i| * ‖y‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (abs_nonneg _)
    _ = (∑ i : ι, |w i|) * ‖y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i : ι, |w i|) * (1 + ‖y‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- **Lifted cosine characteristic-function Dynkin identity** on `B.evolvedMeasure f₀`. -/
theorem BoundaryLangevinDiffusion.integral_cos_evolvedMeasure_sub_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    (ξ : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ y, Real.cos (dotProduct ξ y) ∂(B.evolvedMeasure f₀ t)) -
        (∫ y, Real.cos (dotProduct ξ y) ∂(B.evolvedMeasure f₀ 0)) =
      ∫ s in Set.Icc 0 t,
        (∫ y, B.generatorAt s (fun z ↦ Real.cos (dotProduct ξ z)) y
          ∂(B.evolvedMeasure f₀ s)) := by
  let F : (ι → ℝ) → ℝ := fun y ↦ Real.cos (dotProduct ξ y)
  let G₁ : (ι → ℝ) → ℝ := fun y ↦
    -Real.sin (dotProduct ξ y) * dotProduct ξ (B.matD.mulVec y) -
      (1 / 2 : ℝ) * Real.cos (dotProduct ξ y) *
        (dotProduct ξ (B.matQ.mulVec ξ) + ∑ k : κ, (dotProduct ξ ((B.matN k).mulVec y)) ^ 2)
  let G₂ : (ι → ℝ) → ℝ := fun y ↦ -Real.sin (dotProduct ξ y)
  let c : ℝ → ℝ := fun s ↦ dotProduct ξ (B.vecB s)
  have hF_cont : Continuous F := by simp only [F, dotProduct]; fun_prop
  have hF_poly : HasPolynomialGrowth F := by
    rw [hasPolynomialGrowth_iff]
    exact ⟨1, 0, zero_le_one, fun y ↦ by
      rw [Real.norm_eq_abs]; linarith [Real.abs_cos_le_one (dotProduct ξ y)]⟩
  have hG₂_cont : Continuous G₂ := by simp only [G₂, dotProduct]; fun_prop
  have hG₂_poly : HasPolynomialGrowth G₂ := by
    rw [hasPolynomialGrowth_iff]
    exact ⟨1, 0, zero_le_one, fun y ↦ by
      rw [Real.norm_eq_abs, abs_neg]; linarith [Real.abs_sin_le_one (dotProduct ξ y)]⟩
  have hG₁_cont : Continuous G₁ := by
    simp only [G₁, dotProduct, Matrix.mulVec]; fun_prop
  have hG₁_poly : HasPolynomialGrowth G₁ := by
    have hlinD := hasPolynomialGrowth_dotProduct_mulVec ξ B.matD
    have hsin : HasPolynomialGrowth (fun y : ι → ℝ ↦ -Real.sin (dotProduct ξ y)) := hG₂_poly
    have hcos : HasPolynomialGrowth (fun y : ι → ℝ ↦ (1 / 2 : ℝ) * Real.cos (dotProduct ξ y)) :=
      (hasPolynomialGrowth_const (1 / 2 : ℝ)).mul hF_poly
    have hquad : HasPolynomialGrowth (fun y : ι → ℝ ↦
        dotProduct ξ (B.matQ.mulVec ξ) + ∑ k : κ, (dotProduct ξ ((B.matN k).mulVec y)) ^ 2) := by
      refine (hasPolynomialGrowth_const _).add ?_
      have hterm (k : κ) : HasPolynomialGrowth (fun y : ι → ℝ ↦
          (dotProduct ξ ((B.matN k).mulVec y)) ^ 2) := by
        have hk := hasPolynomialGrowth_dotProduct_mulVec ξ (B.matN k)
        simpa only [sq] using hk.mul hk
      exact HasPolynomialGrowth.finsetSum Finset.univ fun k _ ↦ hterm k
    exact (hsin.mul hlinD).sub (hcos.mul hquad)
  have hc_cont : Continuous c := by
    simp only [c, BoundaryLangevinDiffusion.vecB_def, dotProduct, Pi.smul_apply, smul_eq_mul]
    have := B.contDiff_τExt.continuous
    fun_prop
  refine B.integral_evolvedMeasure_sub_eq_of_charFun_dynkin hA₀ hX hf₀
    hF_cont hF_poly hG₁_cont hG₁_poly hG₂_cont hG₂_poly hc_cont
    (fun s y ↦ by
      rw [B.generatorAt_cos_dotProduct hA₀ hX s ξ y, dotProduct_add]
      dsimp only [G₁, G₂, c]; ring)
    (Φ := fun s ω x ↦ charFunRe ξ (B.condMean s ω x) (covMat B s ω))
    (drift := fun s ω x ↦
      charFunRe ξ (B.condMean s ω x) (covMat B s ω) *
          B.charFunDriftCoeffRe ξ (B.condMean s ω x) (covMat B s ω) -
        charFunIm ξ (B.condMean s ω x) (covMat B s ω) *
          B.charFunDriftCoeffIm (s : ℝ) ξ (B.condMean s ω x) (covMat B s ω))
    (fun T x ↦ B.integral_charFunRe_eq hA₀ hX ξ x T)
    ?_ ?_ ?_ ?_ ht
  · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos s hs x
    exact (integral_cos_dotProduct_mul_gaussDensity (hpos s hs) ξ).symm
  · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos s hs x
    exact (B.integral_generatorAt_cos_mul_gaussDensity hA₀ hX (hpos s hs) (s : ℝ) ξ).symm
  · filter_upwards [B.ae_continuous_charFun_parts hA₀ hX ξ] with ω ⟨h1, h2, h3, h4⟩
    exact (h1.mul h3).sub (h2.mul h4)
  · intro s x
    obtain ⟨h1, h2, h3, h4⟩ := B.measurable_charFun_parts hA₀ hX ξ s x
    exact (h1.mul h3).sub (h2.mul h4)

/-- **Lifted sine characteristic-function Dynkin identity** on `B.evolvedMeasure f₀`. -/
theorem BoundaryLangevinDiffusion.integral_sin_evolvedMeasure_sub_eq
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    (ξ : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ y, Real.sin (dotProduct ξ y) ∂(B.evolvedMeasure f₀ t)) -
        (∫ y, Real.sin (dotProduct ξ y) ∂(B.evolvedMeasure f₀ 0)) =
      ∫ s in Set.Icc 0 t,
        (∫ y, B.generatorAt s (fun z ↦ Real.sin (dotProduct ξ z)) y
          ∂(B.evolvedMeasure f₀ s)) := by
  let F : (ι → ℝ) → ℝ := fun y ↦ Real.sin (dotProduct ξ y)
  let G₁ : (ι → ℝ) → ℝ := fun y ↦
    Real.cos (dotProduct ξ y) * dotProduct ξ (B.matD.mulVec y) -
      (1 / 2 : ℝ) * Real.sin (dotProduct ξ y) *
        (dotProduct ξ (B.matQ.mulVec ξ) + ∑ k : κ, (dotProduct ξ ((B.matN k).mulVec y)) ^ 2)
  let G₂ : (ι → ℝ) → ℝ := fun y ↦ Real.cos (dotProduct ξ y)
  let c : ℝ → ℝ := fun s ↦ dotProduct ξ (B.vecB s)
  have hF_cont : Continuous F := by simp only [F, dotProduct]; fun_prop
  have hF_poly : HasPolynomialGrowth F := by
    rw [hasPolynomialGrowth_iff]
    exact ⟨1, 0, zero_le_one, fun y ↦ by
      rw [Real.norm_eq_abs]; linarith [Real.abs_sin_le_one (dotProduct ξ y)]⟩
  have hG₂_cont : Continuous G₂ := by simp only [G₂, dotProduct]; fun_prop
  have hG₂_poly : HasPolynomialGrowth G₂ := by
    rw [hasPolynomialGrowth_iff]
    exact ⟨1, 0, zero_le_one, fun y ↦ by
      rw [Real.norm_eq_abs]; linarith [Real.abs_cos_le_one (dotProduct ξ y)]⟩
  have hG₁_cont : Continuous G₁ := by
    simp only [G₁, dotProduct, Matrix.mulVec]; fun_prop
  have hG₁_poly : HasPolynomialGrowth G₁ := by
    have hlinD := hasPolynomialGrowth_dotProduct_mulVec ξ B.matD
    have hsin : HasPolynomialGrowth (fun y : ι → ℝ ↦ (1 / 2 : ℝ) * Real.sin (dotProduct ξ y)) :=
      (hasPolynomialGrowth_const (1 / 2 : ℝ)).mul hF_poly
    have hquad : HasPolynomialGrowth (fun y : ι → ℝ ↦
        dotProduct ξ (B.matQ.mulVec ξ) + ∑ k : κ, (dotProduct ξ ((B.matN k).mulVec y)) ^ 2) := by
      refine (hasPolynomialGrowth_const _).add ?_
      have hterm (k : κ) : HasPolynomialGrowth (fun y : ι → ℝ ↦
          (dotProduct ξ ((B.matN k).mulVec y)) ^ 2) := by
        have hk := hasPolynomialGrowth_dotProduct_mulVec ξ (B.matN k)
        simpa only [sq] using hk.mul hk
      exact HasPolynomialGrowth.finsetSum Finset.univ fun k _ ↦ hterm k
    exact (hG₂_poly.mul hlinD).sub (hsin.mul hquad)
  have hc_cont : Continuous c := by
    simp only [c, BoundaryLangevinDiffusion.vecB_def, dotProduct, Pi.smul_apply, smul_eq_mul]
    have := B.contDiff_τExt.continuous
    fun_prop
  refine B.integral_evolvedMeasure_sub_eq_of_charFun_dynkin hA₀ hX hf₀
    hF_cont hF_poly hG₁_cont hG₁_poly hG₂_cont hG₂_poly hc_cont
    (fun s y ↦ by
      rw [B.generatorAt_sin_dotProduct hA₀ hX s ξ y, dotProduct_add]
      dsimp only [G₁, G₂, c]; ring)
    (Φ := fun s ω x ↦ charFunIm ξ (B.condMean s ω x) (covMat B s ω))
    (drift := fun s ω x ↦
      charFunIm ξ (B.condMean s ω x) (covMat B s ω) *
          B.charFunDriftCoeffRe ξ (B.condMean s ω x) (covMat B s ω) +
        charFunRe ξ (B.condMean s ω x) (covMat B s ω) *
          B.charFunDriftCoeffIm (s : ℝ) ξ (B.condMean s ω x) (covMat B s ω))
    (fun T x ↦ B.integral_charFunIm_eq hA₀ hX ξ x T)
    ?_ ?_ ?_ ?_ ht
  · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos s hs x
    exact (integral_sin_dotProduct_mul_gaussDensity (hpos s hs) ξ).symm
  · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos s hs x
    exact (B.integral_generatorAt_sin_mul_gaussDensity hA₀ hX (hpos s hs) (s : ℝ) ξ).symm
  · filter_upwards [B.ae_continuous_charFun_parts hA₀ hX ξ] with ω ⟨h1, h2, h3, h4⟩
    exact (h2.mul h3).add (h1.mul h4)
  · intro s x
    obtain ⟨h1, h2, h3, h4⟩ := B.measurable_charFun_parts hA₀ hX ξ s x
    exact (h2.mul h3).add (h1.mul h4)

end LiftedFourierDynkin

end ProbabilityTheory
