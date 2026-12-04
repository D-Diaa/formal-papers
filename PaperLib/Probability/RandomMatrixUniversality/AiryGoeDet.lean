module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFredholmCore

/-!
# The `2 × 2` GOE Airy Fredholm Determinant and Its Entire Complexification

This module defines the `2 × 2` block measure `twBlockMeas₁ s` on `ℝ × Fin 2`, the general
`2 × 2` matrix kernel `blockKernel2`, the GOE Airy matrix kernel `goeAiryKernel2`, its
Fredholm determinant `goeAiryFredholmDet`, and its entire complexification `goeAiryFredholmDetC`
via exponential gauge conjugation `goeAiryGauge`.

## Main results

- `ProbabilityTheory.goeAiryFredholmDet_eq_shift`: translation invariance to `twBlockMeas₁ 0`.
- `ProbabilityTheory.goeAiryFredholmDetC_ofReal`: agreement of `goeAiryFredholmDetC` with
  `goeAiryFredholmDet` on `ℝ`.
- `ProbabilityTheory.differentiable_goeAiryFredholmDetC`: entirety of `goeAiryFredholmDetC`.
- `ProbabilityTheory.continuous_goeAiryFredholmDet`: continuity of `goeAiryFredholmDet` on `ℝ`.
- `ProbabilityTheory.summable_goeAiryFredholmTerm`: summability of the `2 × 2` Fredholm series.
-/

open scoped BigOperators Topology
open MeasureTheory Set Filter

public section

noncomputable section

namespace ProbabilityTheory

/-- Product measure `(volume.restrict (Ioi s)) × Measure.count` on `ℝ × Fin 2`. -/
def twBlockMeas₁ (s : ℝ) : Measure (ℝ × Fin 2) :=
  (volume.restrict (Ioi s)).prod Measure.count

/-- Definitional expansion of `ProbabilityTheory.twBlockMeas₁`. -/
theorem twBlockMeas_def₁ (s : ℝ) :
    twBlockMeas₁ s = (volume.restrict (Ioi s)).prod Measure.count := (rfl)

/-- `twBlockMeas₁ s` is `SigmaFinite`. -/
instance instSigmaFiniteBlockMeasure (s : ℝ) : SigmaFinite (twBlockMeas₁ s) := by
  rw [twBlockMeas_def₁]; infer_instance

/-- General `2 × 2` matrix-valued kernel on `ℝ × Fin 2` built from scalar blocks `(S, D, I_ker)`,
with `(1, 1)` entry equal to the transpose `S(η, ξ)`. -/
def blockKernel2 (S D I_ker : ℝ → ℝ → ℝ) (p q : ℝ × Fin 2) : ℝ :=
  match p.2, q.2 with
  | 0, 0 => S p.1 q.1
  | 0, 1 => D p.1 q.1
  | 1, 0 => I_ker p.1 q.1
  | 1, 1 => S q.1 p.1

/-- Definitional expansion of `ProbabilityTheory.blockKernel2`. -/
theorem blockKernel2_def (S D I_ker : ℝ → ℝ → ℝ) (p q : ℝ × Fin 2) :
    blockKernel2 S D I_ker p q =
      match p.2, q.2 with
      | 0, 0 => S p.1 q.1
      | 0, 1 => D p.1 q.1
      | 1, 0 => I_ker p.1 q.1
      | 1, 1 => S q.1 p.1 := (rfl)

/-- `(0, 0)` block evaluation of `blockKernel2`. -/
@[simp] theorem blockKernel2_zero_zero (S D I_ker : ℝ → ℝ → ℝ) (x y : ℝ) :
    blockKernel2 S D I_ker (x, 0) (y, 0) = S x y := (rfl)

/-- `(0, 1)` block evaluation of `blockKernel2`. -/
@[simp] theorem blockKernel2_zero_one (S D I_ker : ℝ → ℝ → ℝ) (x y : ℝ) :
    blockKernel2 S D I_ker (x, 0) (y, 1) = D x y := (rfl)

/-- `(1, 0)` block evaluation of `blockKernel2`. -/
@[simp] theorem blockKernel2_one_zero (S D I_ker : ℝ → ℝ → ℝ) (x y : ℝ) :
    blockKernel2 S D I_ker (x, 1) (y, 0) = I_ker x y := (rfl)

/-- `(1, 1)` block evaluation of `blockKernel2`. -/
@[simp] theorem blockKernel2_one_one (S D I_ker : ℝ → ℝ → ℝ) (x y : ℝ) :
    blockKernel2 S D I_ker (x, 1) (y, 1) = S y x := (rfl)

/-- The `2 × 2` GOE Airy matrix kernel `K_GOE` on `ℝ × Fin 2`. -/
def goeAiryKernel2 (p q : ℝ × Fin 2) : ℝ :=
  blockKernel2 goeAiryS goeAiryD goeAiryI p q

/-- Definitional expansion of `ProbabilityTheory.goeAiryKernel2`. -/
theorem goeAiryKernel2_def (p q : ℝ × Fin 2) :
    goeAiryKernel2 p q = blockKernel2 goeAiryS goeAiryD goeAiryI p q := (rfl)

/-- The `2 × 2` GOE Airy Fredholm determinant `det(I - K_GOE)` on `(s, ∞) × Fin 2`. -/
def goeAiryFredholmDet (s : ℝ) : ℝ :=
  measureFredholmDet (twBlockMeas₁ s) goeAiryKernel2

/-- Definitional expansion of `ProbabilityTheory.goeAiryFredholmDet`. -/
theorem goeAiryFredholmDet_def (s : ℝ) :
    goeAiryFredholmDet s = measureFredholmDet (twBlockMeas₁ s) goeAiryKernel2 := (rfl)

/-- Exponential gauge weight `g(x, 0) = exp(x / 4)`, `g(x, 1) = exp(-x / 4)` for conjugating
`2 × 2` GOE kernels to Hadamard-bounded kernels. -/
def goeAiryGauge (p : ℝ × Fin 2) : ℝ :=
  match p.2 with
  | 0 => Real.exp (p.1 / 4)
  | 1 => Real.exp (-p.1 / 4)

/-- Definitional expansion of `ProbabilityTheory.goeAiryGauge`. -/
theorem goeAiryGauge_def (p : ℝ × Fin 2) :
    goeAiryGauge p = match p.2 with | 0 => Real.exp (p.1 / 4) | 1 => Real.exp (-p.1 / 4) := (rfl)

/-- `goeAiryGauge` is strictly positive everywhere. -/
theorem goeAiryGauge_pos (p : ℝ × Fin 2) : 0 < goeAiryGauge p := by
  rcases p with ⟨x, a⟩; rw [goeAiryGauge_def]; fin_cases a <;> exact Real.exp_pos _

/-- Measure-preserving translation `(x, a) ↦ (x + s, a)` between `twBlockMeas₁ 0` and
`twBlockMeas₁ s`. -/
theorem measurePreserving_shift_blockMeasure (s : ℝ) :
    MeasurePreserving (fun p : ℝ × Fin 2 ↦ (p.1 + s, p.2)) (twBlockMeas₁ 0) (twBlockMeas₁ s) := by
  rw [twBlockMeas_def₁, twBlockMeas_def₁]
  exact (measurePreserving_add_right_Ioi s).prod (MeasurePreserving.id Measure.count)

private lemma measureFredholmTerm_goeAiry_shift (s : ℝ) (k : ℕ) :
    measureFredholmTerm (twBlockMeas₁ s) goeAiryKernel2 k =
      measureFredholmTerm (twBlockMeas₁ 0)
        (fun p q ↦ goeAiryKernel2 (p.1 + s, p.2) (q.1 + s, q.2)) k := by
  rw [measureFredholmTerm_def, measureFredholmTerm_def]
  let e1 : (ℝ × Fin 2) ≃ᵐ (ℝ × Fin 2) :=
    (MeasurableEquiv.addRight s).prodCongr (MeasurableEquiv.refl _)
  let e : (Fin k → ℝ × Fin 2) ≃ᵐ (Fin k → ℝ × Fin 2) := MeasurableEquiv.piCongrRight fun _ ↦ e1
  have hmp : MeasurePreserving e
      (Measure.pi (fun _ : Fin k ↦ twBlockMeas₁ 0))
      (Measure.pi (fun _ : Fin k ↦ twBlockMeas₁ s)) := by
    refine ⟨e.measurable, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi ht)]
    have hpre : e ⁻¹' Set.univ.pi t = Set.univ.pi (fun i ↦ e1 ⁻¹' (t i)) := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]; rfl
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply e1.measurable (ht i)]
    exact congrArg (fun μ ↦ μ (t i)) (measurePreserving_shift_blockMeasure s).map_eq
  exact (hmp.integral_comp' (fun x ↦ (Matrix.of fun i j ↦ goeAiryKernel2 (x i) (x j)).det)).symm

/-- Shifting `goeAiryFredholmDet s` from `twBlockMeas₁ s` to `twBlockMeas₁ 0`. -/
theorem goeAiryFredholmDet_eq_shift (s : ℝ) :
    goeAiryFredholmDet s =
      measureFredholmDet (twBlockMeas₁ 0)
        (fun p q ↦ goeAiryKernel2 (p.1 + s, p.2) (q.1 + s, q.2)) := by
  rw [goeAiryFredholmDet_def, measureFredholmDet_def, measureFredholmDet_def]
  congr 1; funext k; rw [measureFredholmTerm_goeAiry_shift]

private lemma integrable_exp_neg_half_blockMeasure (s : ℝ) :
    Integrable (fun p : ℝ × Fin 2 ↦ Real.exp (-p.1 / 2)) (twBlockMeas₁ s) := by
  rw [twBlockMeas_def₁]
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-x / 2)) (volume.restrict (Ioi s)) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x)) (Ioi s) :=
      integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) s
    have hfun : (fun x : ℝ ↦ Real.exp (-x / 2)) = fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x) :=
      funext fun x ↦ by congr 1; ring
    rw [hfun]; exact h0
  have h2 : Integrable (fun _ : Fin 2 ↦ (1 : ℝ)) Measure.count := integrable_const 1
  simpa using h1.mul_prod h2

private lemma integrable_clamped_exp_blockMeasure (M : ℝ) :
    Integrable (fun p : ℝ × Fin 2 ↦
      M * Real.exp (-max p.1 0 / 4) * Real.exp (-max p.1 0 / 4)) (twBlockMeas₁ 0) := by
  have hint := (integrable_exp_neg_half_blockMeasure 0).const_mul M
  refine hint.congr ?_
  change ∀ᵐ p ∂twBlockMeas₁ 0,
    M * Real.exp (-p.1 / 2) = M * Real.exp (-max p.1 0 / 4) * Real.exp (-max p.1 0 / 4)
  have hpos : ∀ᵐ p ∂twBlockMeas₁ 0, (0 : ℝ) < p.1 := by
    rw [twBlockMeas_def₁, Measure.ae_prod_iff_ae_ae
      (measurableSet_lt measurable_const measurable_fst)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Eventually.of_forall fun _ ↦ hx
  filter_upwards [hpos] with p hp
  rw [max_eq_left hp.le, mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ u in Ioi x, Real.exp (-a * u) = Real.exp (-a * x) / a := by
  simpa [div_eq_mul_inv, mul_comm] using integral_exp_mul_Ioi (a := -a) (by linarith) x

private lemma norm_integral_Ioi_le_of_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {C a : ℝ} (ha : 0 < a) (x : ℝ)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi x)))
    (hbd : ∀ u : ℝ, x < u → ‖f u‖ ≤ C * Real.exp (-a * u)) :
    ‖∫ u in Ioi x, f u‖ ≤ (C / a) * Real.exp (-a * x) := by
  have hint_exp : IntegrableOn (fun u : ℝ ↦ C * Real.exp (-a * u)) (Ioi x) :=
    (integrableOn_exp_mul_Ioi (a := -a) (by linarith) x).const_mul C
  have hint_f : IntegrableOn f (Ioi x) :=
    hint_exp.mono' hm ((ae_restrict_mem measurableSet_Ioi).mono hbd)
  calc ‖∫ u in Ioi x, f u‖ ≤ ∫ u in Ioi x, ‖f u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi x, C * Real.exp (-a * u) :=
        setIntegral_mono_on hint_f.norm hint_exp measurableSet_Ioi hbd
    _ = (C / a) * Real.exp (-a * x) := by
        rw [integral_const_mul, integral_Ioi_exp_neg_mul ha x]; ring

private lemma integrable_Ioi_of_exp {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {C a : ℝ} (ha : 0 < a) (x : ℝ)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi x)))
    (hbd : ∀ u : ℝ, x < u → ‖f u‖ ≤ C * Real.exp (-a * u)) :
    IntegrableOn f (Ioi x) :=
  ((integrableOn_exp_mul_Ioi (a := -a) (by linarith) x).const_mul C).mono' hm
    ((ae_restrict_mem measurableSet_Ioi).mono hbd)

private lemma complex_airy_bounds_ball (R : ℝ) (hR : 0 ≤ R) :
    ∃ A > 0, ∀ z : ℂ, ‖z‖ ≤ R → ∀ u : ℝ,
      ‖TauCeti.airyAi ((u : ℂ) + z)‖ ≤ A * Real.exp (-2 * u) ∧
      ‖deriv TauCeti.airyAi ((u : ℂ) + z)‖ ≤ A * Real.exp (-2 * u) ∧
      (0 ≤ u → ‖deriv (deriv TauCeti.airyAi) ((u : ℂ) + z)‖ ≤ A * Real.exp (-u)) := by
  obtain ⟨A₁, hA₁, hbd1⟩ := norm_deriv_airyAi_le_exp_complex (σ := 2) (by norm_num) R
  let A₀ : ℝ := (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / 2) *
    Real.exp ((2 : ℝ) ^ 3 / 3 + R ^ 2 / 8 + 2 * R)
  have hA₀ : 0 < A₀ := by positivity
  let A : ℝ := max (max A₀ (A₁ * Real.exp (2 * R))) ((1 + R) * A₀)
  refine ⟨A, lt_of_lt_of_le (by positivity : 0 < (1 + R) * A₀) (le_max_right _ _),
    fun z hz u ↦ ?_⟩
  have him : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz
  have him2 : z.im ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs z.im]; exact sq_le_sq' (by linarith [abs_nonneg z.im]) him
  have hre : -z.re ≤ R := (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hz)
  have h0 : ‖TauCeti.airyAi ((u : ℂ) + z)‖ ≤ A₀ * Real.exp (-2 * u) := by
    have h := norm_airyAi_le_exp_complex (σ := 2) (by norm_num) ((u : ℂ) + z)
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.add_re, Complex.ofReal_re] at h
    refine h.trans ?_
    have hexp : Real.exp ((2 : ℝ) ^ 3 / 3 + z.im ^ 2 / (4 * 2) - 2 * (u + z.re)) ≤
        Real.exp ((2 : ℝ) ^ 3 / 3 + R ^ 2 / 8 + 2 * R) * Real.exp (-2 * u) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hexp (by positivity :
      (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / 2))
    dsimp only [A₀]; linarith
  have h1 : ‖deriv TauCeti.airyAi ((u : ℂ) + z)‖ ≤ (A₁ * Real.exp (2 * R)) * Real.exp (-2 * u) := by
    have h := hbd1 ((u : ℂ) + z) (by simpa using him)
    simp only [Complex.add_re, Complex.ofReal_re] at h
    refine h.trans ?_
    have hexp : Real.exp (-2 * (u + z.re)) ≤ Real.exp (2 * R) * Real.exp (-2 * u) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have := mul_le_mul_of_nonneg_left hexp hA₁.le; linarith
  refine ⟨h0.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_pos _).le),
    h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_pos _).le), fun hu ↦ ?_⟩
  rw [TauCeti.deriv_deriv_airyAi, norm_mul]
  have hnorm : ‖(u : ℂ) + z‖ ≤ u + R :=
    (norm_add_le _ _).trans (by simp [Complex.norm_real, abs_of_nonneg hu, hz])
  have hue : (u + R) * Real.exp (-2 * u) ≤ (1 + R) * Real.exp (-u) := by
    have hex1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hex2 : 1 ≤ Real.exp u := Real.one_le_exp hu
    have hsum : u + R ≤ (1 + R) * Real.exp u := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (-2 * u)).le
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc ‖(u : ℂ) + z‖ * ‖TauCeti.airyAi ((u : ℂ) + z)‖
      ≤ (u + R) * (A₀ * Real.exp (-2 * u)) :=
        mul_le_mul hnorm h0 (norm_nonneg _) (by linarith)
    _ = A₀ * ((u + R) * Real.exp (-2 * u)) := by ring
    _ ≤ A₀ * ((1 + R) * Real.exp (-u)) := mul_le_mul_of_nonneg_left hue hA₀.le
    _ = ((1 + R) * A₀) * Real.exp (-u) := by ring
    _ ≤ A * Real.exp (-u) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma integral_Ioi_add_right (f : ℝ → ℝ) (x s : ℝ) :
    ∫ u in Ioi x, f (u + s) = ∫ u in Ioi (x + s), f u := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) s).setIntegral_preimage_emb
    (measurableEmbedding_addRight s) f (Ioi (x + s))
  have hpre : (fun u : ℝ ↦ u + s) ⁻¹' Ioi (x + s) = Ioi x := by ext u; simp
  simpa [hpre] using h

private lemma hasDerivAt_airyAi_const_add (c ζ : ℂ) :
    HasDerivAt (fun u : ℂ ↦ TauCeti.airyAi (c + u)) (deriv TauCeti.airyAi (c + ζ)) ζ := by
  simpa [Function.comp_def] using
    (TauCeti.differentiable_airyAi (c + ζ)).hasDerivAt.comp ζ ((hasDerivAt_id ζ).const_add c)

private lemma hasDerivAt_deriv_airyAi_const_add (c ζ : ℂ) :
    HasDerivAt (fun u : ℂ ↦ deriv TauCeti.airyAi (c + u))
      (deriv (deriv TauCeti.airyAi) (c + ζ)) ζ := by
  simpa [Function.comp_def] using
    (differentiable_deriv_airyAi (c + ζ)).hasDerivAt.comp ζ ((hasDerivAt_id ζ).const_add c)

private lemma continuous_airyAi_add_w (c z : ℂ) :
    Continuous fun w : ℝ ↦ TauCeti.airyAi (c + (w : ℂ) + z) :=
  TauCeti.differentiable_airyAi.continuous.comp
    ((continuous_const.add Complex.continuous_ofReal).add continuous_const)

private lemma continuous_deriv_airyAi_add_w (c z : ℂ) :
    Continuous fun w : ℝ ↦ deriv TauCeti.airyAi (c + (w : ℂ) + z) :=
  differentiable_deriv_airyAi.continuous.comp
    ((continuous_const.add Complex.continuous_ofReal).add continuous_const)

private lemma continuous_deriv_deriv_airyAi : Continuous (deriv (deriv TauCeti.airyAi)) := by
  have h : deriv (deriv TauCeti.airyAi) = fun ζ ↦ ζ * TauCeti.airyAi ζ :=
    funext TauCeti.deriv_deriv_airyAi
  rw [h]; exact continuous_id.mul TauCeti.differentiable_airyAi.continuous

private lemma continuous_deriv_deriv_airyAi_add_w (c z : ℂ) :
    Continuous fun w : ℝ ↦ deriv (deriv TauCeti.airyAi) (c + (w : ℂ) + z) :=
  continuous_deriv_deriv_airyAi.comp
    ((continuous_const.add Complex.continuous_ofReal).add continuous_const)

private def airyPsiC (x : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi x, TauCeti.airyAi ((u : ℂ) + z)

private def airyKernelShiftC (x y : ℝ) (z : ℂ) : ℂ :=
  ∫ w in Ioi (0 : ℝ), TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
    TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z)

private def goeAirySC (x y : ℝ) (z : ℂ) : ℂ :=
  airyKernelShiftC x y z + (1 / 2 : ℂ) * TauCeti.airyAi ((x : ℂ) + z) * (1 - airyPsiC y z)

private def goeAiryDC (x y : ℝ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∫ w in Ioi (0 : ℝ),
    (deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) -
      TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z))

private def goeAiryISmoothC (x y : ℝ) (z : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * ∫ w in Ioi (0 : ℝ),
    (TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (y + w) z) -
      TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (x + w) z))

private def goeAiryIC (x y : ℝ) (z : ℂ) : ℂ :=
  goeAiryISmoothC x y z - (skewSign (x - y) : ℂ)

/-- Complexified gauge-conjugated `2 × 2` GOE Airy kernel on `ℝ × Fin 2` (clamped at `0` on the
left so bounds hold globally; agrees a.e. on `twBlockMeas₁ 0`). -/
def goeAiryKernel2C (z : ℂ) (p q : ℝ × Fin 2) : ℂ :=
  let x := max p.1 0
  let y := max q.1 0
  let psi : ℝ → ℂ := fun t ↦ ∫ u in Ioi t, TauCeti.airyAi ((u : ℂ) + z)
  let kerS : ℝ → ℝ → ℂ := fun a b ↦
    (∫ w in Ioi (0 : ℝ), TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) *
      TauCeti.airyAi ((b : ℂ) + (w : ℂ) + z)) +
    (1 / 2 : ℂ) * TauCeti.airyAi ((a : ℂ) + z) * (1 - psi b)
  let kerD : ℝ → ℝ → ℂ := fun a b ↦
    (1 / 2 : ℂ) * ∫ w in Ioi (0 : ℝ),
      (deriv TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) * TauCeti.airyAi ((b : ℂ) + (w : ℂ) + z) -
        TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) * deriv TauCeti.airyAi ((b : ℂ) + (w : ℂ) + z))
  let kerI : ℝ → ℝ → ℂ := fun a b ↦
    (-(1 / 2 : ℂ) * ∫ w in Ioi (0 : ℝ),
      (TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) * (1 - psi (b + w)) -
        TauCeti.airyAi ((b : ℂ) + (w : ℂ) + z) * (1 - psi (a + w)))) - (skewSign (a - b) : ℂ)
  (goeAiryGauge (x, p.2) : ℂ) *
    (match p.2, q.2 with
      | 0, 0 => kerS x y
      | 0, 1 => kerD x y
      | 1, 0 => kerI x y
      | 1, 1 => kerS y x) *
    ((goeAiryGauge (y, q.2) : ℂ))⁻¹

/-- Complexification of `goeAiryFredholmDet` on `ℂ` via `measureFredholmDetC`. -/
def goeAiryFredholmDetC (z : ℂ) : ℂ :=
  measureFredholmDetC (twBlockMeas₁ 0) (goeAiryKernel2C z)

/-- Definitional expansion of `ProbabilityTheory.goeAiryFredholmDetC`. -/
theorem goeAiryFredholmDetC_def (z : ℂ) :
    goeAiryFredholmDetC z = measureFredholmDetC (twBlockMeas₁ 0) (goeAiryKernel2C z) := (rfl)

private lemma goeAiryKernel2C_eq (z : ℂ) (p q : ℝ × Fin 2) :
    goeAiryKernel2C z p q =
      (goeAiryGauge (max p.1 0, p.2) : ℂ) *
        (match p.2, q.2 with
          | 0, 0 => goeAirySC (max p.1 0) (max q.1 0) z
          | 0, 1 => goeAiryDC (max p.1 0) (max q.1 0) z
          | 1, 0 => goeAiryIC (max p.1 0) (max q.1 0) z
          | 1, 1 => goeAirySC (max q.1 0) (max p.1 0) z) *
        ((goeAiryGauge (max q.1 0, q.2) : ℂ))⁻¹ := by
  rcases p with ⟨xp, ap⟩; rcases q with ⟨xq, aq⟩
  have hap : ap = 0 ∨ ap = 1 := by omega
  have haq : aq = 0 ∨ aq = 1 := by omega
  rcases hap with rfl | rfl <;> rcases haq with rfl | rfl <;>
    simp only [goeAiryKernel2C, goeAirySC, goeAiryDC, goeAiryIC, goeAiryISmoothC,
      airyKernelShiftC, airyPsiC]

private lemma integral_ofReal_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : (∫ x, (f x : ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm' Complex.isometry_ofReal.antilipschitzWith f

private lemma airyPsiC_ofReal (x s : ℝ) :
    airyPsiC x (s : ℂ) = ((∫ u in Ioi (x + s), Real.airyAi u : ℝ) : ℂ) := by
  rw [airyPsiC]
  have h1 : (fun u : ℝ ↦ TauCeti.airyAi ((u : ℂ) + (s : ℂ))) =
      fun u : ℝ ↦ (Real.airyAi (u + s) : ℂ) := funext fun u ↦ by
    rw [← Complex.ofReal_add, TauCeti.airyAi_ofReal]
  rw [h1, integral_ofReal_complex, integral_Ioi_add_right]

private lemma airyKernelShiftC_ofReal (x y s : ℝ) :
    airyKernelShiftC x y (s : ℂ) =
      (((airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re : ℝ) : ℂ) := by
  rw [airyKernelShiftC, tw_re_aiKer_eq_int_Ioi₁]
  have h1 : (fun w : ℝ ↦ TauCeti.airyAi ((x : ℂ) + (w : ℂ) + (s : ℂ)) *
      TauCeti.airyAi ((y : ℂ) + (w : ℂ) + (s : ℂ))) =
      fun w : ℝ ↦ ((Real.airyAi (x + s + w) * Real.airyAi (y + s + w) : ℝ) : ℂ) := funext fun w ↦ by
    have hxw : (x : ℂ) + (w : ℂ) + (s : ℂ) = ((x + s + w : ℝ) : ℂ) := by push_cast; ring
    have hyw : (y : ℂ) + (w : ℂ) + (s : ℂ) = ((y + s + w : ℝ) : ℂ) := by push_cast; ring
    rw [hxw, hyw, TauCeti.airyAi_ofReal, TauCeti.airyAi_ofReal, Complex.ofReal_mul]
  rw [h1, integral_ofReal_complex]

private lemma goeAirySC_ofReal (x y s : ℝ) :
    goeAirySC x y (s : ℂ) = (goeAiryS (x + s) (y + s) : ℂ) := by
  rw [goeAirySC, goeAiryS_def, airyKernelShiftC_ofReal, airyPsiC_ofReal,
    ← Complex.ofReal_add, TauCeti.airyAi_ofReal]
  push_cast; ring

private lemma goeAiryDC_ofReal (x y s : ℝ) :
    goeAiryDC x y (s : ℂ) = (goeAiryD (x + s) (y + s) : ℂ) := by
  rw [goeAiryDC, goeAiryD_def]
  have h1 : (fun w : ℝ ↦
      deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + (s : ℂ)) *
        TauCeti.airyAi ((y : ℂ) + (w : ℂ) + (s : ℂ)) -
      TauCeti.airyAi ((x : ℂ) + (w : ℂ) + (s : ℂ)) *
        deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + (s : ℂ))) =
      fun w : ℝ ↦ ((deriv Real.airyAi (x + s + w) * Real.airyAi (y + s + w) -
        Real.airyAi (x + s + w) * deriv Real.airyAi (y + s + w) : ℝ) : ℂ) := funext fun w ↦ by
    have hxw : (x : ℂ) + (w : ℂ) + (s : ℂ) = ((x + s + w : ℝ) : ℂ) := by push_cast; ring
    have hyw : (y : ℂ) + (w : ℂ) + (s : ℂ) = ((y + s + w : ℝ) : ℂ) := by push_cast; ring
    rw [hxw, hyw, TauCeti.airyAi_ofReal, TauCeti.airyAi_ofReal,
      TauCeti.deriv_airyAi_ofReal, TauCeti.deriv_airyAi_ofReal]
    push_cast; ring
  rw [h1, integral_ofReal_complex]; push_cast; ring

private lemma goeAiryISmoothC_ofReal (x y s : ℝ) :
    goeAiryISmoothC x y (s : ℂ) = (goeAiryISmooth (x + s) (y + s) : ℂ) := by
  rw [goeAiryISmoothC, goeAiryISmooth_def]
  have h1 : (fun w : ℝ ↦
      TauCeti.airyAi ((x : ℂ) + (w : ℂ) + (s : ℂ)) * (1 - airyPsiC (y + w) (s : ℂ)) -
      TauCeti.airyAi ((y : ℂ) + (w : ℂ) + (s : ℂ)) * (1 - airyPsiC (x + w) (s : ℂ))) =
      fun w : ℝ ↦ ((Real.airyAi (x + s + w) * (1 - ∫ u in Ioi (y + s + w), Real.airyAi u) -
        Real.airyAi (y + s + w) * (1 - ∫ u in Ioi (x + s + w), Real.airyAi u) : ℝ) : ℂ) :=
    funext fun w ↦ by
      have hxw : (x : ℂ) + (w : ℂ) + (s : ℂ) = ((x + s + w : ℝ) : ℂ) := by push_cast; ring
      have hyw : (y : ℂ) + (w : ℂ) + (s : ℂ) = ((y + s + w : ℝ) : ℂ) := by push_cast; ring
      rw [hxw, hyw, TauCeti.airyAi_ofReal, TauCeti.airyAi_ofReal, airyPsiC_ofReal,
        airyPsiC_ofReal, show y + w + s = y + s + w by ring, show x + w + s = x + s + w by ring]
      push_cast; ring
  rw [h1, integral_ofReal_complex]; push_cast; ring

private lemma goeAiryIC_ofReal (x y s : ℝ) :
    goeAiryIC x y (s : ℂ) = (goeAiryI (x + s) (y + s) : ℂ) := by
  rw [goeAiryIC, goeAiryI_def, goeAiryISmoothC_ofReal, show x + s - (y + s) = x - y by ring]
  push_cast; ring

private lemma goeAiryKernel2C_ofReal_pos (s : ℝ) {p q : ℝ × Fin 2}
    (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    goeAiryKernel2C (s : ℂ) p q =
      ((goeAiryGauge p * goeAiryKernel2 (p.1 + s, p.2) (q.1 + s, q.2) *
        (goeAiryGauge q)⁻¹ : ℝ) : ℂ) := by
  simp only [goeAiryKernel2C_eq, max_eq_left hp, max_eq_left hq, goeAiryKernel2_def,
    blockKernel2_def]
  rcases p with ⟨xi, ai⟩; rcases q with ⟨xj, aj⟩
  fin_cases ai <;> fin_cases aj <;>
    simp [goeAirySC_ofReal, goeAiryDC_ofReal, goeAiryIC_ofReal, Complex.ofReal_mul,
      Complex.ofReal_inv]

private lemma ae_pi_pos_blockMeasure (k : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin k ↦ twBlockMeas₁ 0), ∀ i : Fin k, 0 < (x i).1 := by
  rw [ae_all_iff]; intro i
  rw [ae_iff]
  have hsub : {x : Fin k → ℝ × Fin 2 | ¬ (0 : ℝ) < (x i).1} =
      Set.univ.pi (Function.update (fun _ : Fin k ↦ (Set.univ : Set (ℝ × Fin 2))) i
        {p : ℝ × Fin 2 | ¬ (0 : ℝ) < p.1}) := by
    ext x; simp [Function.update_apply]
  rw [hsub, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Function.update_self]
  have h1 : ∀ᵐ p ∂twBlockMeas₁ 0, (0 : ℝ) < p.1 := by
    rw [twBlockMeas_def₁, Measure.ae_prod_iff_ae_ae
      (measurableSet_lt measurable_const measurable_fst)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Eventually.of_forall fun _ ↦ hx
  exact ae_iff.mp h1

private lemma measureFredholmTermC_ofReal_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (K : α → α → ℝ) (k : ℕ) :
    measureFredholmTermC μ (fun x y ↦ (K x y : ℂ)) k = (measureFredholmTerm μ K k : ℂ) := by
  rw [measureFredholmTermC_def, measureFredholmTerm_def, ← integral_ofReal_complex]
  congr 1; funext x
  have hmat : (Matrix.of fun i j ↦ (K (x i) (x j) : ℂ)) =
      (algebraMap ℝ ℂ).mapMatrix (Matrix.of fun i j ↦ K (x i) (x j)) := by
    ext i j; simp
  rw [hmat, ← RingHom.map_det (algebraMap ℝ ℂ)]; rfl

private lemma measureFredholmTermC_goeAiry_ofReal (s : ℝ) (k : ℕ) :
    measureFredholmTermC (twBlockMeas₁ 0) (goeAiryKernel2C (s : ℂ)) k =
      (measureFredholmTerm (twBlockMeas₁ s) goeAiryKernel2 k : ℂ) := by
  rw [measureFredholmTerm_goeAiry_shift]
  have hconj : measureFredholmTerm (twBlockMeas₁ 0)
      (fun p q ↦ goeAiryKernel2 (p.1 + s, p.2) (q.1 + s, q.2)) k =
      measureFredholmTerm (twBlockMeas₁ 0)
        (fun p q ↦ goeAiryGauge p * goeAiryKernel2 (p.1 + s, p.2) (q.1 + s, q.2) *
          (goeAiryGauge q)⁻¹) k := by
    rw [measureFredholmTerm_def, measureFredholmTerm_def]
    congr 1; funext x
    exact (det_conj_kernel goeAiryGauge
      (fun p q ↦ goeAiryKernel2 (p.1 + s, p.2) (q.1 + s, q.2)) x
      fun i ↦ (goeAiryGauge_pos (x i)).ne').symm
  rw [hconj, ← measureFredholmTermC_ofReal_eq, measureFredholmTermC_def, measureFredholmTermC_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_pi_pos_blockMeasure k] with x hx
  congr 1; ext i j
  exact goeAiryKernel2C_ofReal_pos s (hx i).le (hx j).le

/-- On real arguments, `goeAiryFredholmDetC` agrees with `goeAiryFredholmDet`. -/
theorem goeAiryFredholmDetC_ofReal (s : ℝ) :
    goeAiryFredholmDetC (s : ℂ) = (goeAiryFredholmDet s : ℂ) := by
  rw [goeAiryFredholmDetC_def, goeAiryFredholmDet_def, ← measureFredholmDetC_ofReal,
    measureFredholmDetC_def, measureFredholmDetC_def]
  congr 1; funext k; congr 1
  rw [measureFredholmTermC_goeAiry_ofReal, measureFredholmTermC_ofReal_eq]

private lemma hasDerivAt_airyPsiC (x : ℝ) (z : ℂ) :
    HasDerivAt (airyPsiC x) (∫ u in Ioi x, deriv TauCeti.airyAi ((u : ℂ) + z)) z := by
  let R : ℝ := ‖z‖ + 1
  obtain ⟨A, hA, hbd⟩ := complex_airy_bounds_ball R (by positivity)
  have hcont : ∀ w : ℂ, Continuous fun u : ℝ ↦ TauCeti.airyAi ((u : ℂ) + w) := fun w ↦
    TauCeti.differentiable_airyAi.continuous.comp (Complex.continuous_ofReal.add continuous_const)
  have hcont' : Continuous fun u : ℝ ↦ deriv TauCeti.airyAi ((u : ℂ) + z) :=
    differentiable_deriv_airyAi.continuous.comp (Complex.continuous_ofReal.add continuous_const)
  have hint0 : IntegrableOn (fun u : ℝ ↦ TauCeti.airyAi ((u : ℂ) + z)) (Ioi x) :=
    integrable_Ioi_of_exp (by norm_num : (0 : ℝ) < 2) x (hcont z).aestronglyMeasurable
      fun u _ ↦ (hbd z (by dsimp only [R]; linarith) u).1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w ↦ (hcont w).aestronglyMeasurable) hint0
    hcont'.aestronglyMeasurable ?_
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) x).const_mul A)
    (Eventually.of_forall fun u w _ ↦ hasDerivAt_airyAi_const_add (u : ℂ) w)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ w hw
  have hwR : ‖w‖ ≤ R := by
    have h1 : ‖w - z‖ < 1 := mem_ball_iff_norm.mp hw
    dsimp only [R]; linarith [norm_sub_norm_le w z]
  exact (hbd w hwR u).2.1

private lemma hasDerivAt_airyKernelShiftC (x y : ℝ) (z : ℂ) :
    HasDerivAt (airyKernelShiftC x y)
      (∫ w in Ioi (0 : ℝ),
        (deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) +
          TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
            deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z))) z := by
  let R : ℝ := ‖z‖ + 1
  obtain ⟨A, hA, hbd⟩ := complex_airy_bounds_ball R (by positivity)
  have hcont : ∀ ζ : ℂ, Continuous fun w : ℝ ↦
      TauCeti.airyAi ((x : ℂ) + (w : ℂ) + ζ) * TauCeti.airyAi ((y : ℂ) + (w : ℂ) + ζ) :=
    fun ζ ↦ (continuous_airyAi_add_w x ζ).mul (continuous_airyAi_add_w y ζ)
  have hcont' : Continuous fun w : ℝ ↦
      deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) +
        TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) :=
    ((continuous_deriv_airyAi_add_w x z).mul (continuous_airyAi_add_w y z)).add
      ((continuous_airyAi_add_w x z).mul (continuous_deriv_airyAi_add_w y z))
  have hint0 : IntegrableOn (fun w : ℝ ↦
      TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z))
      (Ioi (0 : ℝ)) := by
    refine integrable_Ioi_of_exp (by norm_num : (0 : ℝ) < 4) 0 (hcont z).aestronglyMeasurable
      (C := A ^ 2 * Real.exp (-2 * x - 2 * y)) fun w _ ↦ ?_
    have hzR : ‖z‖ ≤ R := by dsimp only [R]; linarith
    rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    have hex : Real.exp (-2 * (x + w)) * Real.exp (-2 * (y + w)) =
        Real.exp (-2 * x - 2 * y) * Real.exp (-4 * w) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ ≤ (A * Real.exp (-2 * (x + w))) * (A * Real.exp (-2 * (y + w))) :=
          mul_le_mul (hbd z hzR (x + w)).1 (hbd z hzR (y + w)).1 (norm_nonneg _) (by positivity)
      _ = _ := by linear_combination A ^ 2 * hex
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun ζ w ↦
      deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + ζ) * TauCeti.airyAi ((y : ℂ) + (w : ℂ) + ζ) +
        TauCeti.airyAi ((x : ℂ) + (w : ℂ) + ζ) * deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + ζ))
    (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun ζ ↦ (hcont ζ).aestronglyMeasurable) hint0
    hcont'.aestronglyMeasurable ?_
    ((integrableOn_exp_mul_Ioi (a := -4) (by norm_num) 0).const_mul
      (2 * A ^ 2 * Real.exp (-2 * x - 2 * y)))
    (Eventually.of_forall fun w ζ _ ↦
      (hasDerivAt_airyAi_const_add ((x : ℂ) + (w : ℂ)) ζ).mul
        (hasDerivAt_airyAi_const_add ((y : ℂ) + (w : ℂ)) ζ))).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w _ ζ hζ
  have hζR : ‖ζ‖ ≤ R := by
    have h1 : ‖ζ - z‖ < 1 := mem_ball_iff_norm.mp hζ
    dsimp only [R]; linarith [norm_sub_norm_le ζ z]
  have hex : Real.exp (-2 * (x + w)) * Real.exp (-2 * (y + w)) =
      Real.exp (-2 * x - 2 * y) * Real.exp (-4 * w) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have ht1 : ‖deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + ζ) *
      TauCeti.airyAi ((y : ℂ) + (w : ℂ) + ζ)‖ ≤
      A ^ 2 * Real.exp (-2 * x - 2 * y) * Real.exp (-4 * w) := by
    rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    calc _ ≤ (A * Real.exp (-2 * (x + w))) * (A * Real.exp (-2 * (y + w))) :=
          mul_le_mul (hbd ζ hζR (x + w)).2.1 (hbd ζ hζR (y + w)).1 (norm_nonneg _) (by positivity)
      _ = _ := by linear_combination A ^ 2 * hex
  have ht2 : ‖TauCeti.airyAi ((x : ℂ) + (w : ℂ) + ζ) *
      deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + ζ)‖ ≤
      A ^ 2 * Real.exp (-2 * x - 2 * y) * Real.exp (-4 * w) := by
    rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    calc _ ≤ (A * Real.exp (-2 * (x + w))) * (A * Real.exp (-2 * (y + w))) :=
          mul_le_mul (hbd ζ hζR (x + w)).1 (hbd ζ hζR (y + w)).2.1 (norm_nonneg _) (by positivity)
      _ = _ := by linear_combination A ^ 2 * hex
  exact (norm_add_le _ _).trans (by linarith)

private lemma hasDerivAt_goeAiryDC {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℂ) :
    HasDerivAt (goeAiryDC x y)
      ((1 / 2 : ℂ) * ∫ w in Ioi (0 : ℝ),
        (deriv (deriv TauCeti.airyAi) ((x : ℂ) + (w : ℂ) + z) *
            TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) -
          TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
            deriv (deriv TauCeti.airyAi) ((y : ℂ) + (w : ℂ) + z))) z := by
  let R : ℝ := ‖z‖ + 1
  obtain ⟨A, hA, hbd⟩ := complex_airy_bounds_ball R (by positivity)
  have hcont : ∀ ζ : ℂ, Continuous fun w : ℝ ↦
      deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + ζ) * TauCeti.airyAi ((y : ℂ) + (w : ℂ) + ζ) -
        TauCeti.airyAi ((x : ℂ) + (w : ℂ) + ζ) * deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + ζ) :=
    fun ζ ↦ ((continuous_deriv_airyAi_add_w x ζ).mul (continuous_airyAi_add_w y ζ)).sub
      ((continuous_airyAi_add_w x ζ).mul (continuous_deriv_airyAi_add_w y ζ))
  have hcont' : Continuous fun w : ℝ ↦
      deriv (deriv TauCeti.airyAi) ((x : ℂ) + (w : ℂ) + z) *
          TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) -
        TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
          deriv (deriv TauCeti.airyAi) ((y : ℂ) + (w : ℂ) + z) :=
    ((continuous_deriv_deriv_airyAi_add_w x z).mul (continuous_airyAi_add_w y z)).sub
      ((continuous_airyAi_add_w x z).mul (continuous_deriv_deriv_airyAi_add_w y z))
  have hint0 : IntegrableOn (fun w : ℝ ↦
      deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) -
        TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z))
      (Ioi (0 : ℝ)) := by
    refine integrable_Ioi_of_exp (by norm_num : (0 : ℝ) < 4) 0 (hcont z).aestronglyMeasurable
      (C := 2 * A ^ 2 * Real.exp (-2 * x - 2 * y)) fun w _ ↦ ?_
    have hzR : ‖z‖ ≤ R := by dsimp only [R]; linarith
    have hex : Real.exp (-2 * (x + w)) * Real.exp (-2 * (y + w)) =
        Real.exp (-2 * x - 2 * y) * Real.exp (-4 * w) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have ht1 : ‖deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
        TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z)‖ ≤
        A ^ 2 * Real.exp (-2 * x - 2 * y) * Real.exp (-4 * w) := by
      rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
      calc _ ≤ (A * Real.exp (-2 * (x + w))) * (A * Real.exp (-2 * (y + w))) :=
            mul_le_mul (hbd z hzR (x + w)).2.1 (hbd z hzR (y + w)).1 (norm_nonneg _) (by positivity)
        _ = _ := by linear_combination A ^ 2 * hex
    have ht2 : ‖TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
        deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z)‖ ≤
        A ^ 2 * Real.exp (-2 * x - 2 * y) * Real.exp (-4 * w) := by
      rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
      calc _ ≤ (A * Real.exp (-2 * (x + w))) * (A * Real.exp (-2 * (y + w))) :=
            mul_le_mul (hbd z hzR (x + w)).1 (hbd z hzR (y + w)).2.1 (norm_nonneg _) (by positivity)
        _ = _ := by linear_combination A ^ 2 * hex
    exact (norm_sub_le _ _).trans (by linarith)
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun ζ w ↦
      deriv (deriv TauCeti.airyAi) ((x : ℂ) + (w : ℂ) + ζ) *
          TauCeti.airyAi ((y : ℂ) + (w : ℂ) + ζ) -
        TauCeti.airyAi ((x : ℂ) + (w : ℂ) + ζ) *
          deriv (deriv TauCeti.airyAi) ((y : ℂ) + (w : ℂ) + ζ))
    (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun ζ ↦ (hcont ζ).aestronglyMeasurable) hint0
    hcont'.aestronglyMeasurable ?_
    ((integrableOn_exp_mul_Ioi (a := -3) (by norm_num) 0).const_mul
      (2 * A ^ 2 * Real.exp (-x - y)))
    (Eventually.of_forall fun w ζ _ ↦
      (((hasDerivAt_deriv_airyAi_const_add ((x : ℂ) + (w : ℂ)) ζ).mul
          (hasDerivAt_airyAi_const_add ((y : ℂ) + (w : ℂ)) ζ)).sub
        ((hasDerivAt_airyAi_const_add ((x : ℂ) + (w : ℂ)) ζ).mul
          (hasDerivAt_deriv_airyAi_const_add ((y : ℂ) + (w : ℂ)) ζ))).congr_deriv (by ring))).2
    ).const_mul (1 / 2 : ℂ)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw ζ hζ
  have hζR : ‖ζ‖ ≤ R := by
    have h1 : ‖ζ - z‖ < 1 := mem_ball_iff_norm.mp hζ
    dsimp only [R]; linarith [norm_sub_norm_le ζ z]
  have hex1 : Real.exp (-(x + w)) * Real.exp (-2 * (y + w)) ≤
      Real.exp (-x - y) * Real.exp (-3 * w) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hex2 : Real.exp (-2 * (x + w)) * Real.exp (-(y + w)) ≤
      Real.exp (-x - y) * Real.exp (-3 * w) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have ht1 : ‖deriv (deriv TauCeti.airyAi) ((x : ℂ) + (w : ℂ) + ζ) *
      TauCeti.airyAi ((y : ℂ) + (w : ℂ) + ζ)‖ ≤
      A ^ 2 * Real.exp (-x - y) * Real.exp (-3 * w) := by
    rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    calc _ ≤ (A * Real.exp (-(x + w))) * (A * Real.exp (-2 * (y + w))) :=
          mul_le_mul ((hbd ζ hζR (x + w)).2.2 (by linarith [hw.out])) (hbd ζ hζR (y + w)).1
            (norm_nonneg _) (by positivity)
      _ = A ^ 2 * (Real.exp (-(x + w)) * Real.exp (-2 * (y + w))) := by ring
      _ ≤ A ^ 2 * (Real.exp (-x - y) * Real.exp (-3 * w)) :=
          mul_le_mul_of_nonneg_left hex1 (by positivity)
      _ = _ := by ring
  have ht2 : ‖TauCeti.airyAi ((x : ℂ) + (w : ℂ) + ζ) *
      deriv (deriv TauCeti.airyAi) ((y : ℂ) + (w : ℂ) + ζ)‖ ≤
      A ^ 2 * Real.exp (-x - y) * Real.exp (-3 * w) := by
    rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    calc _ ≤ (A * Real.exp (-2 * (x + w))) * (A * Real.exp (-(y + w))) :=
          mul_le_mul (hbd ζ hζR (x + w)).1 ((hbd ζ hζR (y + w)).2.2 (by linarith [hw.out]))
            (norm_nonneg _) (by positivity)
      _ = A ^ 2 * (Real.exp (-2 * (x + w)) * Real.exp (-(y + w))) := by ring
      _ ≤ A ^ 2 * (Real.exp (-x - y) * Real.exp (-3 * w)) :=
          mul_le_mul_of_nonneg_left hex2 (by positivity)
      _ = _ := by ring
  exact (norm_sub_le _ _).trans (by linarith)

private lemma continuous_airyPsiC_x (z : ℂ) : Continuous (fun t : ℝ ↦ airyPsiC t z) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨A, hA, hbd⟩ := complex_airy_bounds_ball ‖z‖ (norm_nonneg z)
  have hint : IntegrableOn (fun u : ℝ ↦ TauCeti.airyAi ((u : ℂ) + z)) (Ioi (t₀ - 1)) :=
    integrable_Ioi_of_exp (by norm_num : (0 : ℝ) < 2) (t₀ - 1)
      (TauCeti.differentiable_airyAi.continuous.comp
        (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
      fun u _ ↦ (hbd z le_rfl u).1
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := A * Real.exp (-2 * (t₀ - 1))
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (by positivity), fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht
  have ht1 : |t - t₀| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : |t - t₀| < ε / (2 * M) := lt_of_lt_of_le ht (min_le_right _ _)
  have hsub : ∀ a b : ℝ, t₀ - 1 ≤ a → a ≤ b →
      ‖airyPsiC a z - airyPsiC b z‖ ≤ M * (b - a) := fun a b ha hab ↦ by
    have hsplit : airyPsiC a z - airyPsiC b z =
        ∫ u in Ioc a b, TauCeti.airyAi ((u : ℂ) + z) := by
      have hi1 : IntegrableOn (fun u : ℝ ↦ TauCeti.airyAi ((u : ℂ) + z)) (Ioc a b) :=
        hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))
      have hi2 : IntegrableOn (fun u : ℝ ↦ TauCeti.airyAi ((u : ℂ) + z)) (Ioi b) :=
        hint.mono_set (Ioi_subset_Ioi (ha.trans hab))
      rw [airyPsiC, airyPsiC, ← Ioc_union_Ioi_eq_Ioi hab,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi1 hi2]
      ring
    rw [hsplit]
    calc ‖∫ u in Ioc a b, TauCeti.airyAi ((u : ℂ) + z)‖
        ≤ ∫ u in Ioc a b, ‖TauCeti.airyAi ((u : ℂ) + z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioc a b, M := by
          refine setIntegral_mono_on
            (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))).norm
            (integrableOn_const (by simp)) measurableSet_Ioc fun u hu ↦ ?_
          exact (hbd z le_rfl u).1.trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.1])) hA.le)
      _ = M * (b - a) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]; ring
  rw [dist_eq_norm]
  rcases le_total t t₀ with hle | hle
  · calc ‖airyPsiC t z - airyPsiC t₀ z‖ ≤ M * (t₀ - t) :=
          hsub t t₀ (by linarith [(abs_sub_le_iff.mp ht1.le).2]) hle
      _ = M * |t - t₀| := by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left ht2 hM
      _ = ε / 2 := by field_simp [hM.ne']
      _ < ε := half_lt_self hε
  · rw [norm_sub_rev]
    calc ‖airyPsiC t₀ z - airyPsiC t z‖ ≤ M * (t - t₀) :=
          hsub t₀ t (by linarith) hle
      _ = M * |t - t₀| := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left ht2 hM
      _ = ε / 2 := by field_simp [hM.ne']
      _ < ε := half_lt_self hε

private lemma measurable_deriv_airyPsiC_add (c : ℝ) (z : ℂ) :
    Measurable fun w : ℝ ↦ ∫ u in Ioi (c + w), deriv TauCeti.airyAi ((u : ℂ) + z) := by
  have hshift : (fun w : ℝ ↦ ∫ u in Ioi (c + w), deriv TauCeti.airyAi ((u : ℂ) + z)) =
      fun w : ℝ ↦ ∫ v in Ioi (0 : ℝ),
        deriv TauCeti.airyAi (((c + w : ℝ) : ℂ) + (v : ℂ) + z) := funext fun w ↦ by
    have h := (measurePreserving_add_right (volume : Measure ℝ) (c + w)).setIntegral_preimage_emb
      (measurableEmbedding_addRight (c + w))
      (fun u : ℝ ↦ deriv TauCeti.airyAi ((u : ℂ) + z)) (Ioi (c + w))
    have hpre : (fun v : ℝ ↦ v + (c + w)) ⁻¹' Ioi (c + w) = Ioi (0 : ℝ) := by ext v; simp
    rw [hpre] at h; rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by congr 1; push_cast; ring
  rw [hshift]
  have hsm : StronglyMeasurable (Function.uncurry fun w v : ℝ ↦
      deriv TauCeti.airyAi (((c + w : ℝ) : ℂ) + (v : ℂ) + z)) :=
    (differentiable_deriv_airyAi.continuous.comp
      (((Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).add
        (Complex.continuous_ofReal.comp continuous_snd)).add
        continuous_const)).stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

private lemma aestronglyMeasurable_goeAiryISmoothC_deriv (x y : ℝ) (z : ℂ) :
    AEStronglyMeasurable (fun w : ℝ ↦
      (deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (y + w) z) -
        TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
          (∫ u in Ioi (y + w), deriv TauCeti.airyAi ((u : ℂ) + z))) -
      (deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (x + w) z) -
        TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) *
          (∫ u in Ioi (x + w), deriv TauCeti.airyAi ((u : ℂ) + z))))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hm : ∀ a b : ℝ, Measurable fun w : ℝ ↦
      deriv TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (b + w) z) -
        TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) *
          (∫ u in Ioi (b + w), deriv TauCeti.airyAi ((u : ℂ) + z)) := fun a b ↦
    ((continuous_deriv_airyAi_add_w a z).mul
      (continuous_const.sub ((continuous_airyPsiC_x z).comp
        (continuous_const.add continuous_id)))).measurable.sub
      ((continuous_airyAi_add_w a z).measurable.mul (measurable_deriv_airyPsiC_add b z))
  exact ((hm x y).sub (hm y x)).aestronglyMeasurable

private lemma hasDerivAt_goeAiryISmoothC {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℂ) :
    HasDerivAt (goeAiryISmoothC x y)
      (-(1 / 2 : ℂ) * ∫ w in Ioi (0 : ℝ),
        ((deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (y + w) z) -
          TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
            (∫ u in Ioi (y + w), deriv TauCeti.airyAi ((u : ℂ) + z))) -
        (deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (x + w) z) -
          TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) *
            (∫ u in Ioi (x + w), deriv TauCeti.airyAi ((u : ℂ) + z))))) z := by
  let R : ℝ := ‖z‖ + 1
  obtain ⟨A, hA, hbd⟩ := complex_airy_bounds_ball R (by positivity)
  have hpsi_bd : ∀ t ≥ 0, ∀ ζ : ℂ, ‖ζ‖ ≤ R →
      ‖airyPsiC t ζ‖ ≤ A / 2 ∧
      ‖∫ u in Ioi t, deriv TauCeti.airyAi ((u : ℂ) + ζ)‖ ≤ A / 2 := fun t ht ζ hζ ↦ by
    have h1 := norm_integral_Ioi_le_of_exp (by norm_num : (0 : ℝ) < 2) t
      (TauCeti.differentiable_airyAi.continuous.comp
        (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
      fun u _ ↦ (hbd ζ hζ u).1
    have h2 := norm_integral_Ioi_le_of_exp (by norm_num : (0 : ℝ) < 2) t
      (differentiable_deriv_airyAi.continuous.comp
        (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
      fun u _ ↦ (hbd ζ hζ u).2.1
    have hex : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨h1.trans (mul_le_of_le_one_right (by positivity) hex),
      h2.trans (mul_le_of_le_one_right (by positivity) hex)⟩
  have hcont : ∀ ζ : ℂ, Continuous fun w : ℝ ↦
      TauCeti.airyAi ((x : ℂ) + (w : ℂ) + ζ) * (1 - airyPsiC (y + w) ζ) -
        TauCeti.airyAi ((y : ℂ) + (w : ℂ) + ζ) * (1 - airyPsiC (x + w) ζ) := fun ζ ↦
    ((continuous_airyAi_add_w x ζ).mul (continuous_const.sub
      ((continuous_airyPsiC_x ζ).comp (continuous_const.add continuous_id)))).sub
    ((continuous_airyAi_add_w y ζ).mul (continuous_const.sub
      ((continuous_airyPsiC_x ζ).comp (continuous_const.add continuous_id))))
  have hint0 : IntegrableOn (fun w : ℝ ↦
      TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (y + w) z) -
        TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (x + w) z)) (Ioi (0 : ℝ)) := by
    refine integrable_Ioi_of_exp (by norm_num : (0 : ℝ) < 2) 0 (hcont z).aestronglyMeasurable
      (C := 2 * A * (1 + A / 2)) fun w hw ↦ ?_
    have hzR : ‖z‖ ≤ R := by dsimp only [R]; linarith
    have ht : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        ‖TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (b + w) z)‖ ≤
          A * (1 + A / 2) * Real.exp (-2 * w) := fun a b ha hb ↦ by
      rw [norm_mul, ← Complex.ofReal_add]
      have h1 : ‖TauCeti.airyAi (((a + w : ℝ) : ℂ) + z)‖ ≤ A * Real.exp (-2 * w) :=
        (hbd z hzR (a + w)).1.trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA.le)
      have h2 : ‖1 - airyPsiC (b + w) z‖ ≤ 1 + A / 2 :=
        (norm_sub_le _ _).trans (by
          rw [norm_one]; linarith [(hpsi_bd (b + w) (by linarith) z hzR).1])
      calc _ ≤ (A * Real.exp (-2 * w)) * (1 + A / 2) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    exact (norm_sub_le _ _).trans (by linarith [ht x y hx hy, ht y x hy hx])
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun ζ w ↦
      (deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + ζ) * (1 - airyPsiC (y + w) ζ) -
        TauCeti.airyAi ((x : ℂ) + (w : ℂ) + ζ) *
          (∫ u in Ioi (y + w), deriv TauCeti.airyAi ((u : ℂ) + ζ))) -
      (deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + ζ) * (1 - airyPsiC (x + w) ζ) -
        TauCeti.airyAi ((y : ℂ) + (w : ℂ) + ζ) *
          (∫ u in Ioi (x + w), deriv TauCeti.airyAi ((u : ℂ) + ζ))))
    (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun ζ ↦ (hcont ζ).aestronglyMeasurable) hint0
    (aestronglyMeasurable_goeAiryISmoothC_deriv x y z) ?_
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul (2 * A * (1 + A)))
    (Eventually.of_forall fun w ζ _ ↦
      (((hasDerivAt_airyAi_const_add ((x : ℂ) + (w : ℂ)) ζ).mul
          ((hasDerivAt_airyPsiC (y + w) ζ).const_sub (1 : ℂ))).sub
        ((hasDerivAt_airyAi_const_add ((y : ℂ) + (w : ℂ)) ζ).mul
          ((hasDerivAt_airyPsiC (x + w) ζ).const_sub (1 : ℂ)))).congr_deriv (by ring))).2
    ).const_mul (-(1 / 2 : ℂ))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw ζ hζ
  have hζR : ‖ζ‖ ≤ R := by
    have h1 : ‖ζ - z‖ < 1 := mem_ball_iff_norm.mp hζ
    dsimp only [R]; linarith [norm_sub_norm_le ζ z]
  have hbd_term : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ‖deriv TauCeti.airyAi ((a : ℂ) + (w : ℂ) + ζ) * (1 - airyPsiC (b + w) ζ) -
        TauCeti.airyAi ((a : ℂ) + (w : ℂ) + ζ) *
          (∫ u in Ioi (b + w), deriv TauCeti.airyAi ((u : ℂ) + ζ))‖ ≤
        A * (1 + A) * Real.exp (-2 * w) := fun a b ha hb ↦ by
    have hp := hpsi_bd (b + w) (by linarith [hw.out]) ζ hζR
    have h1 : ‖deriv TauCeti.airyAi ((a : ℂ) + (w : ℂ) + ζ)‖ ≤ A * Real.exp (-2 * w) := by
      rw [← Complex.ofReal_add]
      exact (hbd ζ hζR (a + w)).2.1.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA.le)
    have h2 : ‖TauCeti.airyAi ((a : ℂ) + (w : ℂ) + ζ)‖ ≤ A * Real.exp (-2 * w) := by
      rw [← Complex.ofReal_add]
      exact (hbd ζ hζR (a + w)).1.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA.le)
    have h3 : ‖1 - airyPsiC (b + w) ζ‖ ≤ 1 + A / 2 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hp.1])
    have ht1 : ‖deriv TauCeti.airyAi ((a : ℂ) + (w : ℂ) + ζ) * (1 - airyPsiC (b + w) ζ)‖ ≤
        A * (1 + A / 2) * Real.exp (-2 * w) := by
      rw [norm_mul]
      calc _ ≤ (A * Real.exp (-2 * w)) * (1 + A / 2) :=
            mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have ht2 : ‖TauCeti.airyAi ((a : ℂ) + (w : ℂ) + ζ) *
        (∫ u in Ioi (b + w), deriv TauCeti.airyAi ((u : ℂ) + ζ))‖ ≤
        A * (A / 2) * Real.exp (-2 * w) := by
      rw [norm_mul]
      calc _ ≤ (A * Real.exp (-2 * w)) * (A / 2) :=
            mul_le_mul h2 hp.2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  exact (norm_sub_le _ _).trans (by linarith [hbd_term x y hx hy, hbd_term y x hy hx])

private lemma measurable_goeAirySC (z : ℂ) :
    Measurable fun q : ℝ × ℝ ↦ goeAirySC q.1 q.2 z := by
  have hK : Measurable fun q : ℝ × ℝ ↦ airyKernelShiftC q.1 q.2 z := by
    have hsm : StronglyMeasurable (Function.uncurry fun (q : ℝ × ℝ) (w : ℝ) ↦
        TauCeti.airyAi ((q.1 : ℂ) + (w : ℂ) + z) *
          TauCeti.airyAi ((q.2 : ℂ) + (w : ℂ) + z)) :=
      ((TauCeti.differentiable_airyAi.continuous.comp
        (((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).add
          (Complex.continuous_ofReal.comp continuous_snd)).add continuous_const)).mul
        (TauCeti.differentiable_airyAi.continuous.comp
          (((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).add
            (Complex.continuous_ofReal.comp continuous_snd)).add
            continuous_const))).stronglyMeasurable
    exact (hsm.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  have hA : Measurable fun q : ℝ × ℝ ↦ TauCeti.airyAi ((q.1 : ℂ) + z) :=
    (TauCeti.differentiable_airyAi.continuous.comp
      ((Complex.continuous_ofReal.comp continuous_fst).add continuous_const)).measurable
  have hP : Measurable fun q : ℝ × ℝ ↦ (1 : ℂ) - airyPsiC q.2 z :=
    (continuous_const.sub ((continuous_airyPsiC_x z).comp continuous_snd)).measurable
  exact hK.add ((measurable_const.mul hA).mul hP)

private lemma measurable_goeAiryDC (z : ℂ) :
    Measurable fun q : ℝ × ℝ ↦ goeAiryDC q.1 q.2 z := by
  have h1 : Continuous fun qw : (ℝ × ℝ) × ℝ ↦
      deriv TauCeti.airyAi ((qw.1.1 : ℂ) + (qw.2 : ℂ) + z) *
        TauCeti.airyAi ((qw.1.2 : ℂ) + (qw.2 : ℂ) + z) :=
    (differentiable_deriv_airyAi.continuous.comp
      (((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).add
        (Complex.continuous_ofReal.comp continuous_snd)).add continuous_const)).mul
      (TauCeti.differentiable_airyAi.continuous.comp
        (((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).add
          (Complex.continuous_ofReal.comp continuous_snd)).add continuous_const))
  have h2 : Continuous fun qw : (ℝ × ℝ) × ℝ ↦
      TauCeti.airyAi ((qw.1.1 : ℂ) + (qw.2 : ℂ) + z) *
        deriv TauCeti.airyAi ((qw.1.2 : ℂ) + (qw.2 : ℂ) + z) :=
    (TauCeti.differentiable_airyAi.continuous.comp
      (((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).add
        (Complex.continuous_ofReal.comp continuous_snd)).add continuous_const)).mul
      (differentiable_deriv_airyAi.continuous.comp
        (((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).add
          (Complex.continuous_ofReal.comp continuous_snd)).add continuous_const))
  have hsm : StronglyMeasurable (Function.uncurry fun (q : ℝ × ℝ) (w : ℝ) ↦
      deriv TauCeti.airyAi ((q.1 : ℂ) + (w : ℂ) + z) * TauCeti.airyAi ((q.2 : ℂ) + (w : ℂ) + z) -
        TauCeti.airyAi ((q.1 : ℂ) + (w : ℂ) + z) *
          deriv TauCeti.airyAi ((q.2 : ℂ) + (w : ℂ) + z)) := (h1.sub h2).stronglyMeasurable
  exact measurable_const.mul
    (hsm.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

private lemma measurable_goeAiryIC (z : ℂ) :
    Measurable fun q : ℝ × ℝ ↦ goeAiryIC q.1 q.2 z := by
  have hIs : Measurable fun q : ℝ × ℝ ↦ goeAiryISmoothC q.1 q.2 z := by
    have h1 : Continuous fun qw : (ℝ × ℝ) × ℝ ↦
        TauCeti.airyAi ((qw.1.1 : ℂ) + (qw.2 : ℂ) + z) * (1 - airyPsiC (qw.1.2 + qw.2) z) :=
      (TauCeti.differentiable_airyAi.continuous.comp
        (((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).add
          (Complex.continuous_ofReal.comp continuous_snd)).add continuous_const)).mul
        (continuous_const.sub ((continuous_airyPsiC_x z).comp
          ((continuous_snd.comp continuous_fst).add continuous_snd)))
    have h2 : Continuous fun qw : (ℝ × ℝ) × ℝ ↦
        TauCeti.airyAi ((qw.1.2 : ℂ) + (qw.2 : ℂ) + z) * (1 - airyPsiC (qw.1.1 + qw.2) z) :=
      (TauCeti.differentiable_airyAi.continuous.comp
        (((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).add
          (Complex.continuous_ofReal.comp continuous_snd)).add continuous_const)).mul
        (continuous_const.sub ((continuous_airyPsiC_x z).comp
          ((continuous_fst.comp continuous_fst).add continuous_snd)))
    have hsm : StronglyMeasurable (Function.uncurry fun (q : ℝ × ℝ) (w : ℝ) ↦
        TauCeti.airyAi ((q.1 : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (q.2 + w) z) -
          TauCeti.airyAi ((q.2 : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (q.1 + w) z)) :=
      (h1.sub h2).stronglyMeasurable
    exact measurable_const.mul
      (hsm.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  have hsk : Measurable fun q : ℝ × ℝ ↦ (skewSign (q.1 - q.2) : ℂ) := by
    have hskR : Measurable fun t : ℝ ↦ skewSign t := by
      have hdef : (fun t : ℝ ↦ skewSign t) = fun t ↦
          if 0 < t then (1 / 2 : ℝ) else if t < 0 then -(1 / 2 : ℝ) else 0 :=
        funext fun t ↦ by rw [skewSign_def]
      rw [hdef]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          measurable_const)
    exact Complex.continuous_ofReal.measurable.comp
      (hskR.comp (measurable_fst.sub measurable_snd))
  exact hIs.sub hsk

private lemma measurable_of_fin2_cases {f : (ℝ × Fin 2) × (ℝ × Fin 2) → ℂ}
    (h : ∀ a b : Fin 2, Measurable fun q : ℝ × ℝ ↦ f ((q.1, a), (q.2, b))) :
    Measurable f := by
  let e : ((ℝ × Fin 2) × (ℝ × Fin 2)) ≃ᵐ (ℝ × ℝ) × (Fin 2 × Fin 2) :=
    { toFun := fun pq ↦ ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))
      invFun := fun qp ↦ ((qp.1.1, qp.2.1), (qp.1.2, qp.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      measurable_toFun :=
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
      measurable_invFun :=
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
  have hcomp : Measurable (f ∘ e.symm) :=
    measurable_from_prod_countable_left fun ab ↦ h ab.1 ab.2
  have heq : f = (f ∘ e.symm) ∘ e := funext fun pq ↦ by simp [e]
  rw [heq]; exact hcomp.comp e.measurable

private lemma measurable_goeAiryKernel2C (z : ℂ) :
    Measurable (Function.uncurry (goeAiryKernel2C z)) := by
  refine measurable_of_fin2_cases fun a b ↦ ?_
  have hcl : Measurable fun q : ℝ × ℝ ↦ (max q.1 0, max q.2 0) :=
    (measurable_fst.max measurable_const).prodMk (measurable_snd.max measurable_const)
  have hg0 : Measurable fun t : ℝ ↦ (goeAiryGauge (max t 0, (0 : Fin 2)) : ℂ) := by
    have hf : (fun t : ℝ ↦ (goeAiryGauge (max t 0, (0 : Fin 2)) : ℂ)) =
        fun t ↦ (Real.exp (max t 0 / 4) : ℂ) := funext fun _ ↦ by rw [goeAiryGauge_def]
    rw [hf]
    exact Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp ((measurable_id.max measurable_const).div_const 4))
  have hg1 : Measurable fun t : ℝ ↦ (goeAiryGauge (max t 0, (1 : Fin 2)) : ℂ) := by
    have hf : (fun t : ℝ ↦ (goeAiryGauge (max t 0, (1 : Fin 2)) : ℂ)) =
        fun t ↦ (Real.exp (-max t 0 / 4) : ℂ) := funext fun _ ↦ by rw [goeAiryGauge_def]
    rw [hf]
    exact Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp ((measurable_id.max measurable_const).neg.div_const 4))
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · have hf : (fun q : ℝ × ℝ ↦ Function.uncurry (goeAiryKernel2C z) ((q.1, 0), (q.2, 0))) =
        fun q ↦ (goeAiryGauge (max q.1 0, (0 : Fin 2)) : ℂ) *
          goeAirySC (max q.1 0) (max q.2 0) z *
          ((goeAiryGauge (max q.2 0, (0 : Fin 2)) : ℂ))⁻¹ :=
      funext fun ⟨x, y⟩ ↦ goeAiryKernel2C_eq z (x, 0) (y, 0)
    rw [hf]
    exact ((hg0.comp measurable_fst).mul ((measurable_goeAirySC z).comp hcl)).mul
      (hg0.comp measurable_snd).inv
  · have hf : (fun q : ℝ × ℝ ↦ Function.uncurry (goeAiryKernel2C z) ((q.1, 0), (q.2, 1))) =
        fun q ↦ (goeAiryGauge (max q.1 0, (0 : Fin 2)) : ℂ) *
          goeAiryDC (max q.1 0) (max q.2 0) z *
          ((goeAiryGauge (max q.2 0, (1 : Fin 2)) : ℂ))⁻¹ :=
      funext fun ⟨x, y⟩ ↦ goeAiryKernel2C_eq z (x, 0) (y, 1)
    rw [hf]
    exact ((hg0.comp measurable_fst).mul ((measurable_goeAiryDC z).comp hcl)).mul
      (hg1.comp measurable_snd).inv
  · have hf : (fun q : ℝ × ℝ ↦ Function.uncurry (goeAiryKernel2C z) ((q.1, 1), (q.2, 0))) =
        fun q ↦ (goeAiryGauge (max q.1 0, (1 : Fin 2)) : ℂ) *
          goeAiryIC (max q.1 0) (max q.2 0) z *
          ((goeAiryGauge (max q.2 0, (0 : Fin 2)) : ℂ))⁻¹ :=
      funext fun ⟨x, y⟩ ↦ goeAiryKernel2C_eq z (x, 1) (y, 0)
    rw [hf]
    exact ((hg1.comp measurable_fst).mul ((measurable_goeAiryIC z).comp hcl)).mul
      (hg0.comp measurable_snd).inv
  · have hf : (fun q : ℝ × ℝ ↦ Function.uncurry (goeAiryKernel2C z) ((q.1, 1), (q.2, 1))) =
        fun q ↦ (goeAiryGauge (max q.1 0, (1 : Fin 2)) : ℂ) *
          goeAirySC (max q.2 0) (max q.1 0) z *
          ((goeAiryGauge (max q.2 0, (1 : Fin 2)) : ℂ))⁻¹ :=
      funext fun ⟨x, y⟩ ↦ goeAiryKernel2C_eq z (x, 1) (y, 1)
    rw [hf]
    exact ((hg1.comp measurable_fst).mul
      ((measurable_goeAirySC z).comp (measurable_swap.comp hcl))).mul
      (hg1.comp measurable_snd).inv

private lemma goeAiryKernel2C_bounds_and_deriv (R : ℝ) (hR : 0 ≤ R) :
    ∃ M > 0, ∀ z : ℂ, ‖z‖ ≤ R → ∀ p q : ℝ × Fin 2,
      ‖goeAiryKernel2C z p q‖ ≤ M * Real.exp (-max p.1 0 / 4) * Real.exp (-max q.1 0 / 4) ∧
      ∃ d : ℂ, HasDerivAt (fun w : ℂ ↦ goeAiryKernel2C w p q) d z ∧
        ‖d‖ ≤ M * Real.exp (-max p.1 0 / 4) * Real.exp (-max q.1 0 / 4) := by
  obtain ⟨A, hA, hbd⟩ := complex_airy_bounds_ball R hR
  let M : ℝ := 2 + 2 * A + 2 * A ^ 2
  have hM : 0 < M := by positivity
  refine ⟨M, hM, fun z hz p q ↦ ?_⟩
  set x := max p.1 0
  set y := max q.1 0
  have hx : 0 ≤ x := le_max_right _ _
  have hy : 0 ≤ y := le_max_right _ _
  have hpsi : ∀ t ≥ 0, ‖airyPsiC t z‖ ≤ (A / 2) * Real.exp (-2 * t) ∧
      ‖∫ u in Ioi t, deriv TauCeti.airyAi ((u : ℂ) + z)‖ ≤ (A / 2) * Real.exp (-2 * t) :=
    fun t _ ↦ ⟨norm_integral_Ioi_le_of_exp (by norm_num : (0 : ℝ) < 2) t
        (TauCeti.differentiable_airyAi.continuous.comp
          (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
        fun u _ ↦ (hbd z hz u).1,
      norm_integral_Ioi_le_of_exp (by norm_num : (0 : ℝ) < 2) t
        (differentiable_deriv_airyAi.continuous.comp
          (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
        fun u _ ↦ (hbd z hz u).2.1⟩
  have hS_bd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ‖goeAirySC a b z‖ ≤ (A + A ^ 2) * Real.exp (-2 * a) ∧
      ∃ dS : ℂ, HasDerivAt (goeAirySC a b) dS z ∧ ‖dS‖ ≤ (A + A ^ 2) * Real.exp (-2 * a) := by
    intro a b ha hb
    have hK_bd : ‖airyKernelShiftC a b z‖ ≤ (A ^ 2 / 4) * Real.exp (-2 * a) := by
      have hmK : Continuous fun w : ℝ ↦
          TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) * TauCeti.airyAi ((b : ℂ) + (w : ℂ) + z) :=
        (continuous_airyAi_add_w a z).mul (continuous_airyAi_add_w b z)
      have h1 := norm_integral_Ioi_le_of_exp (by norm_num : (0 : ℝ) < 4) 0
        hmK.aestronglyMeasurable
        (C := A ^ 2 * Real.exp (-2 * a)) fun w _ ↦ by
          rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
          have hb1 := (hbd z hz (a + w)).1
          have hb2 : ‖TauCeti.airyAi (((b + w : ℝ) : ℂ) + z)‖ ≤ A * Real.exp (-2 * w) :=
            (hbd z hz (b + w)).1.trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA.le)
          have hex : Real.exp (-2 * (a + w)) * Real.exp (-2 * w) =
              Real.exp (-2 * a) * Real.exp (-4 * w) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc _ ≤ (A * Real.exp (-2 * (a + w))) * (A * Real.exp (-2 * w)) :=
                mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
            _ = _ := by linear_combination A ^ 2 * hex
      simp only [mul_zero, Real.exp_zero, mul_one] at h1
      rw [airyKernelShiftC]; linarith
    have h1m : ‖1 - airyPsiC b z‖ ≤ 1 + A / 2 :=
      (norm_sub_le _ _).trans (by
        rw [norm_one]
        have hex : Real.exp (-2 * b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith [(hpsi b hb).1])
    have hval : ‖goeAirySC a b z‖ ≤ (A + A ^ 2) * Real.exp (-2 * a) := by
      rw [goeAirySC]
      have ht2 : ‖(1 / 2 : ℂ) * TauCeti.airyAi ((a : ℂ) + z) * (1 - airyPsiC b z)‖ ≤
          (1 / 2) * (A * Real.exp (-2 * a)) * (1 + A / 2) := by
        rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        gcongr; exact (hbd z hz a).1
      exact (norm_add_le _ _).trans (by nlinarith [Real.exp_pos (-2 * a)])
    have hdK := hasDerivAt_airyKernelShiftC a b z
    have hdAi := hasDerivAt_airyAi_const_add (a : ℂ) z
    have hdP := (hasDerivAt_airyPsiC b z).const_sub (1 : ℂ)
    refine ⟨hval, _, hdK.add ((hdAi.const_mul (1 / 2 : ℂ)).mul hdP), ?_⟩
    have hdK_bd : ‖∫ w in Ioi (0 : ℝ),
        (deriv TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) * TauCeti.airyAi ((b : ℂ) + (w : ℂ) + z) +
          TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) * deriv TauCeti.airyAi ((b : ℂ) + (w : ℂ) + z))‖ ≤
        (A ^ 2 / 2) * Real.exp (-2 * a) := by
      have hmK' : Continuous fun w : ℝ ↦
          deriv TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) * TauCeti.airyAi ((b : ℂ) + (w : ℂ) + z) +
            TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) *
              deriv TauCeti.airyAi ((b : ℂ) + (w : ℂ) + z) :=
        ((continuous_deriv_airyAi_add_w a z).mul (continuous_airyAi_add_w b z)).add
          ((continuous_airyAi_add_w a z).mul (continuous_deriv_airyAi_add_w b z))
      have h1 := norm_integral_Ioi_le_of_exp (by norm_num : (0 : ℝ) < 4) 0
        hmK'.aestronglyMeasurable (C := 2 * A ^ 2 * Real.exp (-2 * a)) fun w _ ↦ by
          have hex : Real.exp (-2 * (a + w)) * Real.exp (-2 * w) =
              Real.exp (-2 * a) * Real.exp (-4 * w) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have hb1 : ‖TauCeti.airyAi (((b + w : ℝ) : ℂ) + z)‖ ≤ A * Real.exp (-2 * w) :=
            (hbd z hz (b + w)).1.trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA.le)
          have hb2 : ‖deriv TauCeti.airyAi (((b + w : ℝ) : ℂ) + z)‖ ≤ A * Real.exp (-2 * w) :=
            (hbd z hz (b + w)).2.1.trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA.le)
          have ht1 : ‖deriv TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) *
              TauCeti.airyAi ((b : ℂ) + (w : ℂ) + z)‖ ≤
              A ^ 2 * Real.exp (-2 * a) * Real.exp (-4 * w) := by
            rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
            calc _ ≤ (A * Real.exp (-2 * (a + w))) * (A * Real.exp (-2 * w)) :=
                  mul_le_mul (hbd z hz (a + w)).2.1 hb1 (norm_nonneg _) (by positivity)
              _ = _ := by linear_combination A ^ 2 * hex
          have ht2 : ‖TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) *
              deriv TauCeti.airyAi ((b : ℂ) + (w : ℂ) + z)‖ ≤
              A ^ 2 * Real.exp (-2 * a) * Real.exp (-4 * w) := by
            rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
            calc _ ≤ (A * Real.exp (-2 * (a + w))) * (A * Real.exp (-2 * w)) :=
                  mul_le_mul (hbd z hz (a + w)).1 hb2 (norm_nonneg _) (by positivity)
              _ = _ := by linear_combination A ^ 2 * hex
          exact (norm_add_le _ _).trans (by linarith)
      simp only [mul_zero, Real.exp_zero, mul_one] at h1; linarith
    have hex_b : Real.exp (-2 * b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have ht2 : ‖(1 / 2 : ℂ) * deriv TauCeti.airyAi ((a : ℂ) + z) * (1 - airyPsiC b z)‖ ≤
        (1 / 2) * (A * Real.exp (-2 * a)) * (1 + A / 2) := by
      rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      gcongr; exact (hbd z hz a).2.1
    have ht3 : ‖(1 / 2 : ℂ) * TauCeti.airyAi ((a : ℂ) + z) *
        -(∫ u in Ioi b, deriv TauCeti.airyAi ((u : ℂ) + z))‖ ≤
        (1 / 2) * (A * Real.exp (-2 * a)) * (A / 2) := by
      rw [norm_mul, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hp2 : ‖∫ u in Ioi b, deriv TauCeti.airyAi ((u : ℂ) + z)‖ ≤ A / 2 :=
        (hpsi b hb).2.trans (mul_le_of_le_one_right (by positivity) hex_b)
      gcongr; exact (hbd z hz a).1
    refine (norm_add_le _ _).trans ?_
    have hmul_le := norm_add_le
      ((1 / 2 : ℂ) * deriv TauCeti.airyAi ((a : ℂ) + z) * (1 - airyPsiC b z))
      ((1 / 2 : ℂ) * TauCeti.airyAi ((a : ℂ) + z) *
        -(∫ u in Ioi b, deriv TauCeti.airyAi ((u : ℂ) + z)))
    nlinarith [Real.exp_pos (-2 * a)]
  have hD_bd : ‖goeAiryDC x y z‖ ≤ (A ^ 2 / 4) * Real.exp (-2 * x) * Real.exp (-2 * y) ∧
      ∃ dD : ℂ, HasDerivAt (goeAiryDC x y) dD z ∧
        ‖dD‖ ≤ (A ^ 2 / 3) * Real.exp (-x) * Real.exp (-y) := by
    have h1 : ‖goeAiryDC x y z‖ ≤ (A ^ 2 / 4) * Real.exp (-2 * x) * Real.exp (-2 * y) := by
      rw [goeAiryDC, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hmD : Continuous fun w : ℝ ↦
          deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) -
            TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
              deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) :=
        ((continuous_deriv_airyAi_add_w x z).mul (continuous_airyAi_add_w y z)).sub
          ((continuous_airyAi_add_w x z).mul (continuous_deriv_airyAi_add_w y z))
      have hi := norm_integral_Ioi_le_of_exp (by norm_num : (0 : ℝ) < 4) 0
        hmD.aestronglyMeasurable
        (C := 2 * A ^ 2 * Real.exp (-2 * x) * Real.exp (-2 * y)) fun w _ ↦ by
          have hex : Real.exp (-2 * (x + w)) * Real.exp (-2 * (y + w)) =
              Real.exp (-2 * x) * Real.exp (-2 * y) * Real.exp (-4 * w) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have ht1 : ‖deriv TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
              TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z)‖ ≤
              A ^ 2 * Real.exp (-2 * x) * Real.exp (-2 * y) * Real.exp (-4 * w) := by
            rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
            calc _ ≤ (A * Real.exp (-2 * (x + w))) * (A * Real.exp (-2 * (y + w))) :=
                  mul_le_mul (hbd z hz (x + w)).2.1 (hbd z hz (y + w)).1 (norm_nonneg _)
                    (by positivity)
              _ = _ := by linear_combination A ^ 2 * hex
          have ht2 : ‖TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
              deriv TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z)‖ ≤
              A ^ 2 * Real.exp (-2 * x) * Real.exp (-2 * y) * Real.exp (-4 * w) := by
            rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
            calc _ ≤ (A * Real.exp (-2 * (x + w))) * (A * Real.exp (-2 * (y + w))) :=
                  mul_le_mul (hbd z hz (x + w)).1 (hbd z hz (y + w)).2.1 (norm_nonneg _)
                    (by positivity)
              _ = _ := by linear_combination A ^ 2 * hex
          exact (norm_sub_le _ _).trans (by linarith)
      simp only [mul_zero, Real.exp_zero, mul_one] at hi; linarith
    refine ⟨h1, _, hasDerivAt_goeAiryDC hx hy z, ?_⟩
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hmD' : Continuous fun w : ℝ ↦
        deriv (deriv TauCeti.airyAi) ((x : ℂ) + (w : ℂ) + z) *
            TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) -
          TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
            deriv (deriv TauCeti.airyAi) ((y : ℂ) + (w : ℂ) + z) :=
      ((continuous_deriv_deriv_airyAi_add_w x z).mul (continuous_airyAi_add_w y z)).sub
        ((continuous_airyAi_add_w x z).mul (continuous_deriv_deriv_airyAi_add_w y z))
    have hi := norm_integral_Ioi_le_of_exp (by norm_num : (0 : ℝ) < 3) 0
      hmD'.aestronglyMeasurable (C := 2 * A ^ 2 * Real.exp (-x) * Real.exp (-y)) fun w hw ↦ by
        have hex1 : Real.exp (-(x + w)) * Real.exp (-2 * (y + w)) ≤
            Real.exp (-x) * Real.exp (-y) * Real.exp (-3 * w) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have hex2 : Real.exp (-2 * (x + w)) * Real.exp (-(y + w)) ≤
            Real.exp (-x) * Real.exp (-y) * Real.exp (-3 * w) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have ht1 : ‖deriv (deriv TauCeti.airyAi) ((x : ℂ) + (w : ℂ) + z) *
            TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z)‖ ≤
            A ^ 2 * Real.exp (-x) * Real.exp (-y) * Real.exp (-3 * w) := by
          rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
          calc _ ≤ (A * Real.exp (-(x + w))) * (A * Real.exp (-2 * (y + w))) :=
                mul_le_mul ((hbd z hz (x + w)).2.2 (by linarith)) (hbd z hz (y + w)).1
                  (norm_nonneg _) (by positivity)
            _ = A ^ 2 * (Real.exp (-(x + w)) * Real.exp (-2 * (y + w))) := by ring
            _ ≤ A ^ 2 * (Real.exp (-x) * Real.exp (-y) * Real.exp (-3 * w)) :=
                mul_le_mul_of_nonneg_left hex1 (by positivity)
            _ = _ := by ring
        have ht2 : ‖TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) *
            deriv (deriv TauCeti.airyAi) ((y : ℂ) + (w : ℂ) + z)‖ ≤
            A ^ 2 * Real.exp (-x) * Real.exp (-y) * Real.exp (-3 * w) := by
          rw [norm_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
          calc _ ≤ (A * Real.exp (-2 * (x + w))) * (A * Real.exp (-(y + w))) :=
                mul_le_mul (hbd z hz (x + w)).1 ((hbd z hz (y + w)).2.2 (by linarith))
                  (norm_nonneg _) (by positivity)
            _ = A ^ 2 * (Real.exp (-2 * (x + w)) * Real.exp (-(y + w))) := by ring
            _ ≤ A ^ 2 * (Real.exp (-x) * Real.exp (-y) * Real.exp (-3 * w)) :=
                mul_le_mul_of_nonneg_left hex2 (by positivity)
            _ = _ := by ring
        exact (norm_sub_le _ _).trans (by linarith)
    simp only [mul_zero, Real.exp_zero, mul_one] at hi; linarith
  have hI_bd : ‖goeAiryIC x y z‖ ≤ 1 + A + A ^ 2 ∧
      ∃ dI : ℂ, HasDerivAt (goeAiryIC x y) dI z ∧ ‖dI‖ ≤ A + A ^ 2 := by
    have h1 : ‖goeAiryIC x y z‖ ≤ 1 + A + A ^ 2 := by
      rw [goeAiryIC]
      have hsk : ‖(skewSign (x - y) : ℂ)‖ ≤ 1 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, skewSign_def]; split_ifs <;> norm_num
      have his : ‖goeAiryISmoothC x y z‖ ≤ (1 / 2) * (A * (1 + A / 2)) := by
        rw [goeAiryISmoothC, norm_mul, show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by simp]
        have hmI : Continuous fun w : ℝ ↦
            TauCeti.airyAi ((x : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (y + w) z) -
              TauCeti.airyAi ((y : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (x + w) z) :=
          ((continuous_airyAi_add_w x z).mul (continuous_const.sub
            ((continuous_airyPsiC_x z).comp (continuous_const.add continuous_id)))).sub
          ((continuous_airyAi_add_w y z).mul (continuous_const.sub
            ((continuous_airyPsiC_x z).comp (continuous_const.add continuous_id))))
        have hi := norm_integral_Ioi_le_of_exp (by norm_num : (0 : ℝ) < 2) 0
          hmI.aestronglyMeasurable (C := 2 * A * (1 + A / 2)) fun w hw ↦ by
            have hterm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
                ‖TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (b + w) z)‖ ≤
                  A * (1 + A / 2) * Real.exp (-2 * w) := fun a b ha hb ↦ by
              rw [norm_mul, ← Complex.ofReal_add]
              have ha' : ‖TauCeti.airyAi (((a + w : ℝ) : ℂ) + z)‖ ≤ A * Real.exp (-2 * w) :=
                (hbd z hz (a + w)).1.trans
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA.le)
              have hex : Real.exp (-2 * (b + w)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by linarith)
              have hp' : ‖1 - airyPsiC (b + w) z‖ ≤ 1 + A / 2 :=
                (norm_sub_le _ _).trans (by
                  rw [norm_one]; nlinarith [(hpsi (b + w) (by linarith)).1])
              calc _ ≤ (A * Real.exp (-2 * w)) * (1 + A / 2) :=
                    mul_le_mul ha' hp' (norm_nonneg _) (by positivity)
                _ = _ := by ring
            exact (norm_sub_le _ _).trans (by linarith [hterm x y hx hy, hterm y x hy hx])
        simp only [mul_zero, Real.exp_zero, mul_one] at hi; linarith
      exact (norm_sub_le _ _).trans (by nlinarith)
    have hdI := (hasDerivAt_goeAiryISmoothC hx hy z).sub_const (skewSign (x - y) : ℂ)
    refine ⟨h1, _, hdI, ?_⟩
    rw [norm_mul, show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by simp]
    have hi := norm_integral_Ioi_le_of_exp (by norm_num : (0 : ℝ) < 2) 0
      (aestronglyMeasurable_goeAiryISmoothC_deriv x y z)
      (C := 2 * A * (1 + A)) fun w hw ↦ by
      have ht : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          ‖deriv TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (b + w) z) -
            TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) *
              (∫ u in Ioi (b + w), deriv TauCeti.airyAi ((u : ℂ) + z))‖ ≤
          A * (1 + A) * Real.exp (-2 * w) := fun a b ha hb ↦ by
        have hp := hpsi (b + w) (by linarith)
        have hex : Real.exp (-2 * (b + w)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have ha1 : ‖deriv TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z)‖ ≤ A * Real.exp (-2 * w) := by
          rw [← Complex.ofReal_add]
          exact (hbd z hz (a + w)).2.1.trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA.le)
        have ha2 : ‖TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z)‖ ≤ A * Real.exp (-2 * w) := by
          rw [← Complex.ofReal_add]
          exact (hbd z hz (a + w)).1.trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA.le)
        have h1m : ‖1 - airyPsiC (b + w) z‖ ≤ 1 + A / 2 :=
          (norm_sub_le _ _).trans (by rw [norm_one]; nlinarith [hp.1])
        have h2m : ‖∫ u in Ioi (b + w), deriv TauCeti.airyAi ((u : ℂ) + z)‖ ≤ A / 2 :=
          hp.2.trans (mul_le_of_le_one_right (by positivity) hex)
        have t1 : ‖deriv TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) * (1 - airyPsiC (b + w) z)‖ ≤
            A * (1 + A / 2) * Real.exp (-2 * w) := by
          rw [norm_mul]
          calc _ ≤ (A * Real.exp (-2 * w)) * (1 + A / 2) :=
                mul_le_mul ha1 h1m (norm_nonneg _) (by positivity)
            _ = _ := by ring
        have t2 : ‖TauCeti.airyAi ((a : ℂ) + (w : ℂ) + z) *
            (∫ u in Ioi (b + w), deriv TauCeti.airyAi ((u : ℂ) + z))‖ ≤
            A * (A / 2) * Real.exp (-2 * w) := by
          rw [norm_mul]
          calc _ ≤ (A * Real.exp (-2 * w)) * (A / 2) :=
                mul_le_mul ha2 h2m (norm_nonneg _) (by positivity)
            _ = _ := by ring
        exact (norm_sub_le _ _).trans (by linarith)
      exact (norm_sub_le _ _).trans (by linarith [ht x y hx hy, ht y x hy hx])
    simp only [mul_zero, Real.exp_zero, mul_one] at hi; nlinarith
  have hfun_eq : (fun w : ℂ ↦ goeAiryKernel2C w p q) = fun w ↦
      (goeAiryGauge (x, p.2) : ℂ) *
        (match p.2, q.2 with
          | 0, 0 => goeAirySC x y w
          | 0, 1 => goeAiryDC x y w
          | 1, 0 => goeAiryIC x y w
          | 1, 1 => goeAirySC y x w) *
        ((goeAiryGauge (y, q.2) : ℂ))⁻¹ := funext fun w ↦ goeAiryKernel2C_eq w p q
  rw [hfun_eq]
  rcases p with ⟨xp, ap⟩; rcases q with ⟨xq, aq⟩
  have hxp : x = max xp 0 := rfl
  have hxq : y = max xq 0 := rfl
  have hnorm_g0 : ∀ t : ℝ, ‖(goeAiryGauge (t, (0 : Fin 2)) : ℂ)‖ = Real.exp (t / 4) := fun t ↦ by
    rw [goeAiryGauge_def, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnorm_g1 : ∀ t : ℝ, ‖(goeAiryGauge (t, (1 : Fin 2)) : ℂ)‖ = Real.exp (-t / 4) := fun t ↦ by
    rw [goeAiryGauge_def, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hap : ap = 0 ∨ ap = 1 := by omega
  have haq : aq = 0 ∨ aq = 1 := by omega
  rcases hap with rfl | rfl <;> rcases haq with rfl | rfl
  · obtain ⟨hval, dS, hdS, hndS⟩ := hS_bd x y hx hy
    have hcomb : ∀ c : ℂ, ‖c‖ ≤ (A + A ^ 2) * Real.exp (-2 * x) →
        ‖(goeAiryGauge (x, (0 : Fin 2)) : ℂ) * c * ((goeAiryGauge (y, (0 : Fin 2)) : ℂ))⁻¹‖ ≤
          M * Real.exp (-x / 4) * Real.exp (-y / 4) := fun c hc ↦ by
      rw [norm_mul, norm_mul, norm_inv, hnorm_g0, hnorm_g0, ← Real.exp_neg, ← neg_div]
      have hex : Real.exp (x / 4) * Real.exp (-2 * x) ≤ Real.exp (-x / 4) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (x / 4) * ‖c‖ * Real.exp (-y / 4)
          ≤ Real.exp (x / 4) * ((A + A ^ 2) * Real.exp (-2 * x)) * Real.exp (-y / 4) := by gcongr
        _ = (A + A ^ 2) * (Real.exp (x / 4) * Real.exp (-2 * x)) * Real.exp (-y / 4) := by ring
        _ ≤ (A + A ^ 2) * Real.exp (-x / 4) * Real.exp (-y / 4) := by gcongr
        _ ≤ M * Real.exp (-x / 4) * Real.exp (-y / 4) := by gcongr; dsimp only [M]; linarith
    refine ⟨hcomb _ hval, _, (hdS.const_mul _).mul_const _, hcomb _ hndS⟩
  · obtain ⟨hval, dD, hdD, hndD⟩ := hD_bd
    have hcomb : ∀ c : ℂ, ‖c‖ ≤ A ^ 2 * Real.exp (-x) * Real.exp (-y) →
        ‖(goeAiryGauge (x, (0 : Fin 2)) : ℂ) * c * ((goeAiryGauge (y, (1 : Fin 2)) : ℂ))⁻¹‖ ≤
          M * Real.exp (-x / 4) * Real.exp (-y / 4) := fun c hc ↦ by
      rw [norm_mul, norm_mul, norm_inv, hnorm_g0, hnorm_g1, ← Real.exp_neg,
        show -(-y / 4) = y / 4 by ring]
      have hex1 : Real.exp (x / 4) * Real.exp (-x) ≤ Real.exp (-x / 4) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hex2 : Real.exp (-y) * Real.exp (y / 4) ≤ Real.exp (-y / 4) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (x / 4) * ‖c‖ * Real.exp (y / 4)
          ≤ Real.exp (x / 4) * (A ^ 2 * Real.exp (-x) * Real.exp (-y)) * Real.exp (y / 4) := by
            gcongr
        _ = A ^ 2 * (Real.exp (x / 4) * Real.exp (-x)) * (Real.exp (-y) * Real.exp (y / 4)) := by
            ring
        _ ≤ A ^ 2 * Real.exp (-x / 4) * Real.exp (-y / 4) := by gcongr
        _ ≤ M * Real.exp (-x / 4) * Real.exp (-y / 4) := by gcongr; dsimp only [M]; nlinarith
    have hv' : ‖goeAiryDC x y z‖ ≤ A ^ 2 * Real.exp (-x) * Real.exp (-y) :=
      hval.trans (by
        have e1 : Real.exp (-2 * x) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
        have e2 : Real.exp (-2 * y) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
        calc (A ^ 2 / 4) * Real.exp (-2 * x) * Real.exp (-2 * y)
            ≤ A ^ 2 * Real.exp (-x) * Real.exp (-y) := by gcongr; nlinarith)
    have hd' : ‖dD‖ ≤ A ^ 2 * Real.exp (-x) * Real.exp (-y) :=
      hndD.trans (by gcongr; nlinarith)
    refine ⟨hcomb _ hv', _, (hdD.const_mul _).mul_const _, hcomb _ hd'⟩
  · obtain ⟨hval, dI, hdI, hndI⟩ := hI_bd
    have hcomb : ∀ c : ℂ, ‖c‖ ≤ M →
        ‖(goeAiryGauge (x, (1 : Fin 2)) : ℂ) * c * ((goeAiryGauge (y, (0 : Fin 2)) : ℂ))⁻¹‖ ≤
          M * Real.exp (-x / 4) * Real.exp (-y / 4) := fun c hc ↦ by
      rw [norm_mul, norm_mul, norm_inv, hnorm_g1, hnorm_g0, ← Real.exp_neg, ← neg_div]
      calc Real.exp (-x / 4) * ‖c‖ * Real.exp (-y / 4)
          = ‖c‖ * Real.exp (-x / 4) * Real.exp (-y / 4) := by ring
        _ ≤ M * Real.exp (-x / 4) * Real.exp (-y / 4) := by gcongr
    refine ⟨hcomb _ (hval.trans (by dsimp only [M]; nlinarith)), _,
      (hdI.const_mul _).mul_const _, hcomb _ (hndI.trans (by dsimp only [M]; nlinarith))⟩
  · obtain ⟨hval, dS, hdS, hndS⟩ := hS_bd y x hy hx
    have hcomb : ∀ c : ℂ, ‖c‖ ≤ (A + A ^ 2) * Real.exp (-2 * y) →
        ‖(goeAiryGauge (x, (1 : Fin 2)) : ℂ) * c * ((goeAiryGauge (y, (1 : Fin 2)) : ℂ))⁻¹‖ ≤
          M * Real.exp (-x / 4) * Real.exp (-y / 4) := fun c hc ↦ by
      rw [norm_mul, norm_mul, norm_inv, hnorm_g1, hnorm_g1, ← Real.exp_neg,
        show -(-y / 4) = y / 4 by ring]
      have hex : Real.exp (y / 4) * Real.exp (-2 * y) ≤ Real.exp (-y / 4) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (-x / 4) * ‖c‖ * Real.exp (y / 4)
          ≤ Real.exp (-x / 4) * ((A + A ^ 2) * Real.exp (-2 * y)) * Real.exp (y / 4) := by gcongr
        _ = (A + A ^ 2) * Real.exp (-x / 4) * (Real.exp (y / 4) * Real.exp (-2 * y)) := by ring
        _ ≤ (A + A ^ 2) * Real.exp (-x / 4) * Real.exp (-y / 4) := by gcongr
        _ ≤ M * Real.exp (-x / 4) * Real.exp (-y / 4) := by gcongr; dsimp only [M]; linarith
    refine ⟨hcomb _ hval, _, (hdS.const_mul _).mul_const _, hcomb _ hndS⟩

/-- The complexified `2 × 2` GOE Airy Fredholm determinant `goeAiryFredholmDetC` is entire
on `ℂ`. -/
theorem differentiable_goeAiryFredholmDetC : Differentiable ℂ goeAiryFredholmDetC := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  obtain ⟨M, hM, hbd⟩ := goeAiryKernel2C_bounds_and_deriv R (by positivity)
  have hdiff : DifferentiableOn ℂ goeAiryFredholmDetC (Metric.ball 0 R) := by
    refine differentiableOn_measureFredholmDetC
      (K := goeAiryKernel2C)
      (K' := fun z p q ↦ deriv (fun w ↦ goeAiryKernel2C w p q) z)
      (w₁ := fun p : ℝ × Fin 2 ↦ M * Real.exp (-max p.1 0 / 4))
      (w₂ := fun q : ℝ × Fin 2 ↦ Real.exp (-max q.1 0 / 4))
      Metric.isOpen_ball (fun z _ ↦ measurable_goeAiryKernel2C z)
      (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le)
      (fun z hz p q ↦
        (hbd z (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)) p q).1)
      (fun z hz p q ↦ by
        obtain ⟨_, d, hd, hnd⟩ :=
          hbd z (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)) p q
        rwa [hd.deriv])
      (fun z hz p q ↦ by
        obtain ⟨_, d, hd, _⟩ :=
          hbd z (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)) p q
        rwa [hd.deriv])
      (integrable_clamped_exp_blockMeasure M)
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by simp [Metric.mem_ball, dist_zero_right, R]))

/-- Continuity of `goeAiryFredholmDet` on `ℝ`. -/
theorem continuous_goeAiryFredholmDet : Continuous goeAiryFredholmDet := by
  have hfun : goeAiryFredholmDet = fun s : ℝ ↦ (goeAiryFredholmDetC (s : ℂ)).re :=
    funext fun s ↦ by rw [goeAiryFredholmDetC_ofReal, Complex.ofReal_re]
  rw [hfun]
  exact Complex.continuous_re.comp
    (differentiable_goeAiryFredholmDetC.continuous.comp Complex.continuous_ofReal)

/-- Absolute summability of the `2 × 2` GOE Airy Fredholm series for every `s : ℝ`. -/
theorem summable_goeAiryFredholmTerm (s : ℝ) :
    Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ) *
      measureFredholmTerm (twBlockMeas₁ s) goeAiryKernel2 k) := by
  obtain ⟨M, hM, hbd⟩ := goeAiryKernel2C_bounds_and_deriv |s| (abs_nonneg s)
  let K0 : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦ (goeAiryKernel2C (s : ℂ) p q).re
  have hsumm0 : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ) *
      measureFredholmTerm (twBlockMeas₁ 0) K0 k) :=
    summable_measureFredholmTerm
      (Complex.continuous_re.measurable.comp (measurable_goeAiryKernel2C (s : ℂ)))
      (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le)
      (fun p q ↦ (Complex.abs_re_le_norm _).trans
        (hbd (s : ℂ) (by simp [Complex.norm_real]) p q).1)
      (integrable_clamped_exp_blockMeasure M)
  have hterm : ∀ k : ℕ, measureFredholmTerm (twBlockMeas₁ s) goeAiryKernel2 k =
      measureFredholmTerm (twBlockMeas₁ 0) K0 k := fun k ↦ by
    have h1 := measureFredholmTermC_goeAiry_ofReal s k
    have hre : (measureFredholmTermC (twBlockMeas₁ 0) (goeAiryKernel2C (s : ℂ)) k).re =
        measureFredholmTerm (twBlockMeas₁ 0) K0 k := by
      have hreal : ∀ᵐ x ∂Measure.pi (fun _ : Fin k ↦ twBlockMeas₁ 0),
          (Matrix.of fun i j ↦ goeAiryKernel2C (s : ℂ) (x i) (x j)).det =
            ((Matrix.of fun i j ↦ K0 (x i) (x j)).det : ℂ) := by
        filter_upwards [ae_pi_pos_blockMeasure k] with x hx
        have hmat : (Matrix.of fun i j ↦ goeAiryKernel2C (s : ℂ) (x i) (x j)) =
            (algebraMap ℝ ℂ).mapMatrix (Matrix.of fun i j ↦ K0 (x i) (x j)) := by
          ext i j
          simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, K0]
          rw [goeAiryKernel2C_ofReal_pos s (hx i).le (hx j).le, Complex.ofReal_re]; rfl
        rw [hmat, ← RingHom.map_det (algebraMap ℝ ℂ)]; rfl
      rw [measureFredholmTermC_def, measureFredholmTerm_def, integral_congr_ae hreal,
        integral_ofReal_complex, Complex.ofReal_re]
    rw [← hre, h1, Complex.ofReal_re]
  simpa only [hterm] using hsumm0

end ProbabilityTheory

end
