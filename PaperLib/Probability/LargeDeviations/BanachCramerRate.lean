module

public import PaperLib.Probability.LargeDeviations.MultivariateCramer
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Probability.Moments.Tilted

/-!
# The Banach Cramér Rate Function: Fenchel Duality, Structural Properties, and Bridges

Legendre–Fenchel Cramér rate functions for probability measures on real normed and Banach
spaces `E` via the topological dual `StrongDual ℝ E`: the canonical product dual isomorphism
`prodStrongDualEquiv`, exponential-integrability domain `banachIntegrableExpSet`, real-valued
cumulant-generating function `banachCgf`, extended-real log-MGF `banachLogMgf`, Banach Cramér
rate `banachCramerRate`, identification with `TauCeti.fenchelConjugate` under `topDualPairing ℝ E`,
projected univariate lower bounds, lower semicontinuity, convexity, law invariance, Jensen's
inequality and vanishing at the Bochner mean, finite-rate point existence on separable Banach
spaces, product-space representation, exact bridges to `cramerRate` on `ℝ` and `mvCramerRate` on
`EuclideanSpace ℝ (Fin d)`, and Dirac, Gaussian, and Cauchy witnesses.

## Main declarations

- `ProbabilityTheory.prodStrongDualEquiv`, `ProbabilityTheory.prodStrongDualEquiv_def`,
  `ProbabilityTheory.prodStrongDualEquiv_apply`,
  `ProbabilityTheory.prodStrongDualEquiv_symm_apply`.
- `ProbabilityTheory.banachIntegrableExpSet`, `ProbabilityTheory.banachIntegrableExpSet_def`,
  `ProbabilityTheory.mem_banachIntegrableExpSet_iff`,
  `ProbabilityTheory.zero_mem_banachIntegrableExpSet`,
  `ProbabilityTheory.convex_banachIntegrableExpSet`,
  `ProbabilityTheory.smul_mem_banachIntegrableExpSet_iff`.
- `ProbabilityTheory.banachCgf`, `ProbabilityTheory.banachCgf_def`,
  `ProbabilityTheory.banachCgf_zero`, `ProbabilityTheory.exp_banachCgf`,
  `ProbabilityTheory.banachCgf_smul`, `ProbabilityTheory.convexOn_banachCgf`.
- `ProbabilityTheory.banachLogMgf`, `ProbabilityTheory.banachLogMgf_def`,
  `ProbabilityTheory.banachLogMgf_zero`, `ProbabilityTheory.banachLogMgf_eq_coe_banachCgf`,
  `ProbabilityTheory.banachLogMgf_eq_top_of_notMem`,
  `ProbabilityTheory.convex_real_epigraph_banachLogMgf`.
- `ProbabilityTheory.banachCramerRate`, `ProbabilityTheory.banachCramerRate_def`,
  `ProbabilityTheory.le_banachCramerRate_of_mem`,
  `ProbabilityTheory.banachCramerRate_ereal_eq_sSup`,
  `ProbabilityTheory.banachCramerRate_ereal_eq_fenchelConjugate`.
- `ProbabilityTheory.cramerRate_apply_le_banachCramerRate`,
  `ProbabilityTheory.lowerSemicontinuous_banachCramerRate`,
  `ProbabilityTheory.banachCramerRate_combo_le`,
  `ProbabilityTheory.convexOn_banachCramerRate`,
  `ProbabilityTheory.convex_real_epigraph_banachCramerRate`,
  `ProbabilityTheory.banachCramerRate_id_map`,
  `ProbabilityTheory.IdentDistrib.banachCramerRate_eq`,
  `ProbabilityTheory.apply_integral_le_banachCgf`,
  `ProbabilityTheory.banachCramerRate_integral_eq_zero`,
  `ProbabilityTheory.exists_banachCramerRate_ne_top`,
  `ProbabilityTheory.banachCramerRate_prod_eq_sSup`,
  `ProbabilityTheory.banachCramerRate_real_eq_cramerRate`,
  `ProbabilityTheory.banachCramerRate_euclidean_eq_mvCramerRate`,
  `ProbabilityTheory.banachCramerRate_dirac_self`,
  `ProbabilityTheory.banachCramerRate_dirac_of_ne`,
  `ProbabilityTheory.banachCramerRate_dirac`,
  `ProbabilityTheory.banachCramerRate_euclideanFinOne_gaussianReal`,
  `ProbabilityTheory.not_isCompact_sublevel_banachCramerRate_cauchyMeasure`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Product dual equivalence -/

section ProdDual

/-- Canonical continuous linear equivalence identifying `ℝ × StrongDual ℝ E` with
`StrongDual ℝ (ℝ × E)` via `(ζ, φ) ↦ ((s, w) ↦ ζ * s + φ w)`. -/
def prodStrongDualEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℝ × StrongDual ℝ E) ≃L[ℝ] StrongDual ℝ (ℝ × E) :=
  ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ (StrongDual ℝ E))).trans
    (ContinuousLinearMap.coprodEquivL ℝ)

/-- Definitional expansion of `prodStrongDualEquiv`. -/
theorem prodStrongDualEquiv_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    prodStrongDualEquiv E =
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).prodCongr
        (ContinuousLinearEquiv.refl ℝ (StrongDual ℝ E))).trans
        (ContinuousLinearMap.coprodEquivL ℝ) :=
  rfl

/-- Forward evaluation of `prodStrongDualEquiv E`. -/
@[simp, grind =]
theorem prodStrongDualEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ × StrongDual ℝ E) (q : ℝ × E) :
    prodStrongDualEquiv E p q = p.1 * q.1 + p.2 q.2 := by
  simp [prodStrongDualEquiv_def, smul_eq_mul, mul_comm]

/-- Inverse evaluation of `prodStrongDualEquiv E`. -/
@[simp, grind =]
theorem prodStrongDualEquiv_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : StrongDual ℝ (ℝ × E)) :
    (prodStrongDualEquiv E).symm ψ = (ψ (1, 0), ψ.comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
  rfl

end ProdDual

/-! ### Banach exponential-integrability domain, CGF, log-MGF, and Cramér rate -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {φ : StrongDual ℝ E}

/-- Exponential-integrability domain `{φ : StrongDual ℝ E | Integrable (fun x ↦ exp (φ x)) μ}`. -/
def banachIntegrableExpSet (μ : Measure E) : Set (StrongDual ℝ E) :=
  {φ | Integrable (fun x ↦ Real.exp (φ x)) μ}

/-- Definitional expansion of `banachIntegrableExpSet`. -/
theorem banachIntegrableExpSet_def (μ : Measure E) :
    banachIntegrableExpSet μ = {φ | Integrable (fun x ↦ Real.exp (φ x)) μ} := rfl

/-- Membership characterization of `banachIntegrableExpSet`. -/
@[simp, grind =]
theorem mem_banachIntegrableExpSet_iff :
    φ ∈ banachIntegrableExpSet μ ↔ Integrable (fun x ↦ Real.exp (φ x)) μ := Iff.rfl

/-- Zero belongs to `banachIntegrableExpSet μ` for every finite measure `μ`. -/
theorem zero_mem_banachIntegrableExpSet (μ : Measure E) [IsFiniteMeasure μ] :
    (0 : StrongDual ℝ E) ∈ banachIntegrableExpSet μ := by
  simp [banachIntegrableExpSet_def]

/-- `banachIntegrableExpSet μ` is convex over `ℝ`. -/
theorem convex_banachIntegrableExpSet (μ : Measure E) :
    Convex ℝ (banachIntegrableExpSet μ) := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  rw [mem_banachIntegrableExpSet_iff] at hφ₁ hφ₂ ⊢
  have hm₁ : AEStronglyMeasurable φ₁ μ :=
    (measurable_log.comp_aemeasurable
      hφ₁.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.congr
      (ae_of_all _ fun x ↦ Real.log_exp (φ₁ x))
  have hm₂ : AEStronglyMeasurable φ₂ μ :=
    (measurable_log.comp_aemeasurable
      hφ₂.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.congr
      (ae_of_all _ fun x ↦ Real.log_exp (φ₂ x))
  have hm : AEStronglyMeasurable (fun x ↦ Real.exp ((a • φ₁ + b • φ₂) x)) μ :=
    continuous_exp.comp_aestronglyMeasurable ((hm₁.const_mul a).add (hm₂.const_mul b))
  refine ((hφ₁.const_mul a).add (hφ₂.const_mul b)).mono' hm (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, add_apply, smul_apply, smul_apply]
  simpa only [Pi.add_apply, smul_eq_mul] using
    convexOn_exp.2 (mem_univ (φ₁ x)) (mem_univ (φ₂ x)) ha hb hab

/-- Ray bridge for `banachIntegrableExpSet`: `t • φ ∈ banachIntegrableExpSet μ` iff
`t ∈ integrableExpSet (fun x ↦ φ x) μ`. -/
theorem smul_mem_banachIntegrableExpSet_iff (φ : StrongDual ℝ E) (t : ℝ) :
    t • φ ∈ banachIntegrableExpSet μ ↔ t ∈ integrableExpSet (fun x ↦ φ x) μ := by
  simp [banachIntegrableExpSet_def, integrableExpSet]

/-- Real-valued cumulant-generating function `Λ_μ(φ) = log ∫ exp (φ x) ∂μ`. -/
def banachCgf (μ : Measure E) (φ : StrongDual ℝ E) : ℝ :=
  Real.log (∫ x, Real.exp (φ x) ∂μ)

/-- Definitional expansion of `banachCgf`. -/
theorem banachCgf_def (μ : Measure E) (φ : StrongDual ℝ E) :
    banachCgf μ φ = Real.log (∫ x, Real.exp (φ x) ∂μ) := rfl

/-- For a probability measure `μ`, `banachCgf μ 0 = 0`. -/
@[simp, grind =]
theorem banachCgf_zero (μ : Measure E) [IsProbabilityMeasure μ] : banachCgf μ 0 = 0 := by
  simp [banachCgf_def]

/-- Exponentiating `banachCgf μ φ` recovers `∫ x, exp (φ x) ∂μ` on
`banachIntegrableExpSet μ`. -/
theorem exp_banachCgf [NeZero μ] (hφ : φ ∈ banachIntegrableExpSet μ) :
    Real.exp (banachCgf μ φ) = ∫ x, Real.exp (φ x) ∂μ :=
  exp_log (integral_exp_pos hφ)

/-- Ray bridge for `banachCgf`: along `t • φ`, `banachCgf` equals univariate `cgf` of
`x ↦ φ x`. -/
theorem banachCgf_smul (μ : Measure E) (φ : StrongDual ℝ E) (t : ℝ) :
    banachCgf μ (t • φ) = cgf (fun x ↦ φ x) μ t := by
  simp [banachCgf_def, cgf, mgf]

/-- `banachCgf μ` is convex on `banachIntegrableExpSet μ`. -/
theorem convexOn_banachCgf (μ : Measure E) :
    ConvexOn ℝ (banachIntegrableExpSet μ) (banachCgf μ) := by
  refine ⟨convex_banachIntegrableExpSet μ, fun φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab ↦ ?_⟩
  by_cases hμ : μ = 0
  · subst hμ; simp [banachCgf_def]
  have : NeZero μ := ⟨hμ⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  let Z₁ := ∫ x, Real.exp (φ₁ x) ∂μ
  let Z₂ := ∫ x, Real.exp (φ₂ x) ∂μ
  have hZ₁ : 0 < Z₁ := integral_exp_pos hφ₁
  have hZ₂ : 0 < Z₂ := integral_exp_pos hφ₂
  have hφ₁₂ : a • φ₁ + b • φ₂ ∈ banachIntegrableExpSet μ :=
    convex_banachIntegrableExpSet μ hφ₁ hφ₂ ha hb hab
  have hZ₁₂ : 0 < ∫ x, Real.exp ((a • φ₁ + b • φ₂) x) ∂μ := integral_exp_pos hφ₁₂
  have hpt (x : E) : Real.exp ((a • φ₁ + b • φ₂) x) / (Z₁ ^ a * Z₂ ^ b) ≤
      a * (Real.exp (φ₁ x) / Z₁) + b * (Real.exp (φ₂ x) / Z₂) := by
    have hgeom := Real.geom_mean_le_arith_mean2_weighted ha hb
      (div_nonneg (exp_pos (φ₁ x)).le hZ₁.le) (div_nonneg (exp_pos (φ₂ x)).le hZ₂.le) hab
    refine le_trans (le_of_eq ?_) hgeom
    rw [Real.div_rpow (exp_pos _).le hZ₁.le, Real.div_rpow (exp_pos _).le hZ₂.le,
      ← Real.exp_mul, ← Real.exp_mul, mul_comm (φ₁ x) a, mul_comm (φ₂ x) b]
    simp only [add_apply, smul_apply, smul_eq_mul, Real.exp_add]
    ring
  have hint_lhs : Integrable (fun x ↦ Real.exp ((a • φ₁ + b • φ₂) x) / (Z₁ ^ a * Z₂ ^ b)) μ :=
    hφ₁₂.div_const _
  have hint_rhs : Integrable (fun x ↦ a * (Real.exp (φ₁ x) / Z₁) + b * (Real.exp (φ₂ x) / Z₂)) μ :=
    ((hφ₁.div_const Z₁).const_mul a).add ((hφ₂.div_const Z₂).const_mul b)
  have hint_mono :
      (∫ x, Real.exp ((a • φ₁ + b • φ₂) x) ∂μ) / (Z₁ ^ a * Z₂ ^ b) ≤ 1 := by
    calc (∫ x, Real.exp ((a • φ₁ + b • φ₂) x) ∂μ) / (Z₁ ^ a * Z₂ ^ b)
      _ = ∫ x, Real.exp ((a • φ₁ + b • φ₂) x) / (Z₁ ^ a * Z₂ ^ b) ∂μ := by rw [integral_div]
      _ ≤ ∫ x, (a * (Real.exp (φ₁ x) / Z₁) + b * (Real.exp (φ₂ x) / Z₂)) ∂μ :=
          integral_mono hint_lhs hint_rhs hpt
      _ = a * (Z₁ / Z₁) + b * (Z₂ / Z₂) := by
          rw [integral_add ((hφ₁.div_const Z₁).const_mul a) ((hφ₂.div_const Z₂).const_mul b),
            integral_const_mul, integral_const_mul, integral_div, integral_div]
      _ = 1 := by rw [div_self hZ₁.ne', div_self hZ₂.ne', mul_one, mul_one, hab]
  have hprod_pos : 0 < Z₁ ^ a * Z₂ ^ b := mul_pos (rpow_pos_of_pos hZ₁ a) (rpow_pos_of_pos hZ₂ b)
  have hle_prod : ∫ x, Real.exp ((a • φ₁ + b • φ₂) x) ∂μ ≤ Z₁ ^ a * Z₂ ^ b :=
    (div_le_one hprod_pos).mp hint_mono
  have hlog := Real.log_le_log hZ₁₂ hle_prod
  rw [Real.log_mul (rpow_pos_of_pos hZ₁ a).ne' (rpow_pos_of_pos hZ₂ b).ne',
    Real.log_rpow hZ₁, Real.log_rpow hZ₂] at hlog
  simpa only [banachCgf_def, smul_eq_mul] using hlog

/-- Extended-real log-MGF `Λ_μ(φ) = ENNReal.log (∫⁻ x, ENNReal.ofReal (exp (φ x)) ∂μ)`. -/
def banachLogMgf (μ : Measure E) (φ : StrongDual ℝ E) : EReal :=
  ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ)

/-- Definitional expansion of `banachLogMgf`. -/
theorem banachLogMgf_def (μ : Measure E) (φ : StrongDual ℝ E) :
    banachLogMgf μ φ = ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ) := rfl

/-- For a probability measure `μ`, `banachLogMgf μ 0 = 0`. -/
@[simp, grind =]
theorem banachLogMgf_zero (μ : Measure E) [IsProbabilityMeasure μ] :
    banachLogMgf μ 0 = 0 := by
  simp [banachLogMgf_def]

/-- On `banachIntegrableExpSet μ` for nonzero `μ`, `banachLogMgf μ φ` equals
`(banachCgf μ φ : EReal)`. -/
theorem banachLogMgf_eq_coe_banachCgf [NeZero μ] (hφ : φ ∈ banachIntegrableExpSet μ) :
    banachLogMgf μ φ = (banachCgf μ φ : EReal) := by
  rw [banachLogMgf_def,
    ← ofReal_integral_eq_lintegral_ofReal hφ (ae_of_all _ fun _ ↦ (exp_pos _).le),
    ENNReal.log_ofReal_of_pos (integral_exp_pos hφ), banachCgf_def]

/-- Outside `banachIntegrableExpSet μ` (when opens are measurable), `banachLogMgf μ φ = ⊤`. -/
theorem banachLogMgf_eq_top_of_notMem [OpensMeasurableSpace E]
    (hφ : φ ∉ banachIntegrableExpSet μ) :
    banachLogMgf μ φ = ⊤ := by
  rw [banachLogMgf_def]
  have htop : ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ = ∞ := by
    by_contra hne
    exact hφ ((lintegral_ofReal_ne_top_iff_integrable
      (Real.continuous_exp.comp φ.continuous).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (exp_pos _).le)).mp hne)
  simp [htop]

/-- When opens are measurable, the real epigraph
`{p : StrongDual ℝ E × ℝ | banachLogMgf μ p.1 ≤ (p.2 : EReal)}` is convex over `ℝ`. -/
theorem convex_real_epigraph_banachLogMgf [OpensMeasurableSpace E] (μ : Measure E) :
    Convex ℝ {p : StrongDual ℝ E × ℝ | banachLogMgf μ p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨φ₁, r₁⟩ h₁ ⟨φ₂, r₂⟩ h₂ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at h₁ h₂ ⊢
  by_cases hμ : μ = 0
  · subst hμ; simp [banachLogMgf_def]
  have : NeZero μ := ⟨hμ⟩
  have hmem₁ : φ₁ ∈ banachIntegrableExpSet μ := by
    by_contra hnot
    rw [banachLogMgf_eq_top_of_notMem hnot] at h₁
    exact (EReal.coe_lt_top r₁).not_ge h₁
  have hmem₂ : φ₂ ∈ banachIntegrableExpSet μ := by
    by_contra hnot
    rw [banachLogMgf_eq_top_of_notMem hnot] at h₂
    exact (EReal.coe_lt_top r₂).not_ge h₂
  rw [banachLogMgf_eq_coe_banachCgf hmem₁, EReal.coe_le_coe_iff] at h₁
  rw [banachLogMgf_eq_coe_banachCgf hmem₂, EReal.coe_le_coe_iff] at h₂
  have hmem₁₂ : a • φ₁ + b • φ₂ ∈ banachIntegrableExpSet μ :=
    convex_banachIntegrableExpSet μ hmem₁ hmem₂ ha hb hab
  rw [banachLogMgf_eq_coe_banachCgf hmem₁₂, EReal.coe_le_coe_iff]
  have hcv := (convexOn_banachCgf μ).2 hmem₁ hmem₂ ha hb hab
  simp only [smul_eq_mul] at hcv
  linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- Banach Cramér rate function
`I_μ(x) = sup_{φ ∈ D_μ} (φ(x) - Λ_μ(φ))_+` valued in `ℝ≥0∞`. -/
def banachCramerRate (μ : Measure E) (x : E) : ℝ≥0∞ :=
  sSup ((fun φ : StrongDual ℝ E ↦ ENNReal.ofReal (φ x - banachCgf μ φ)) ''
    banachIntegrableExpSet μ)

/-- Definitional expansion of `banachCramerRate`. -/
theorem banachCramerRate_def (μ : Measure E) (x : E) :
    banachCramerRate μ x =
      sSup ((fun φ : StrongDual ℝ E ↦ ENNReal.ofReal (φ x - banachCgf μ φ)) ''
        banachIntegrableExpSet μ) := rfl

/-- Pointwise Legendre lower bound `ENNReal.ofReal (φ x - banachCgf μ φ) ≤ banachCramerRate μ x`
for every `φ ∈ banachIntegrableExpSet μ`. -/
theorem le_banachCramerRate_of_mem (hφ : φ ∈ banachIntegrableExpSet μ) (x : E) :
    ENNReal.ofReal (φ x - banachCgf μ φ) ≤ banachCramerRate μ x :=
  le_sSup ⟨φ, hφ, rfl⟩

/-- `EReal` representation of `banachCramerRate μ x` as a supremum over
`banachIntegrableExpSet μ` for a probability measure `μ`. -/
theorem banachCramerRate_ereal_eq_sSup (μ : Measure E) [IsProbabilityMeasure μ] (x : E) :
    (banachCramerRate μ x : EReal) =
      sSup ((fun φ : StrongDual ℝ E ↦ ((φ x - banachCgf μ φ : ℝ) : EReal)) ''
        banachIntegrableExpSet μ) := by
  let g : StrongDual ℝ E → EReal := fun φ ↦ ((φ x - banachCgf μ φ : ℝ) : EReal)
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_) (sSup_le ?_)
  · have h0S : (0 : EReal) ≤ sSup (g '' banachIntegrableExpSet μ) :=
      le_sSup ⟨0, zero_mem_banachIntegrableExpSet μ, by simp [g]⟩
    have hz_pos : 0 < z := EReal.coe_pos.mp (h0S.trans_lt hz)
    have hle : banachCramerRate μ x ≤ ENNReal.ofReal z := sSup_le fun _ ⟨φ, hφ, h⟩ ↦ h ▸
      ENNReal.ofReal_le_ofReal (EReal.coe_lt_coe_iff.mp
        ((le_sSup (mem_image_of_mem g hφ)).trans_lt hz)).le
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle).trans_eq
      (by rw [EReal.coe_ennreal_ofReal, max_eq_left hz_pos.le])
  · rintro _ ⟨φ, hφ, rfl⟩
    refine (EReal.coe_le_coe_iff.mpr (le_max_left _ 0)).trans ?_
    rw [← EReal.coe_ennreal_ofReal]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_banachCramerRate_of_mem hφ x)

/-- Identification of `(banachCramerRate μ · : E → EReal)` as the Legendre–Fenchel conjugate
`TauCeti.fenchelConjugate (topDualPairing ℝ E) (banachLogMgf μ)`. -/
theorem banachCramerRate_ereal_eq_fenchelConjugate (μ : Measure E) [IsProbabilityMeasure μ]
    [OpensMeasurableSpace E] :
    (fun x ↦ (banachCramerRate μ x : EReal)) =
      TauCeti.fenchelConjugate (topDualPairing ℝ E) (banachLogMgf μ) := by
  ext x
  rw [banachCramerRate_ereal_eq_sSup, TauCeti.fenchelConjugate_apply, sSup_image]
  refine le_antisymm (iSup₂_le fun φ hφ ↦ ?_) (iSup_le fun φ ↦ ?_)
  · have hle := le_iSup
      (fun ψ : StrongDual ℝ E ↦ ((topDualPairing ℝ E ψ x : EReal) - banachLogMgf μ ψ)) φ
    rwa [banachLogMgf_eq_coe_banachCgf hφ, topDualPairing_apply, ← EReal.coe_sub] at hle
  · by_cases hφ : φ ∈ banachIntegrableExpSet μ
    · rw [banachLogMgf_eq_coe_banachCgf hφ, topDualPairing_apply, ← EReal.coe_sub]
      exact le_iSup₂ (f := fun ψ _ ↦ ((ψ x - banachCgf μ ψ : ℝ) : EReal)) φ hφ
    · rw [banachLogMgf_eq_top_of_notMem hφ, EReal.sub_top]
      exact bot_le

end Defs

/-! ### Structural properties, Jensen, finite-rate existence, and bridges -/

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E}

/-- Univariate Cramér rate along `y ↦ φ y` is bounded above by `banachCramerRate μ x`. -/
theorem cramerRate_apply_le_banachCramerRate (μ : Measure E) (φ : StrongDual ℝ E) (x : E) :
    cramerRate (fun y ↦ φ y) μ (φ x) ≤ banachCramerRate μ x := by
  rw [cramerRate_def]; refine sSup_le ?_; rintro _ ⟨t, ht, rfl⟩
  simpa only [smul_apply, smul_eq_mul, banachCgf_smul] using
    le_banachCramerRate_of_mem ((smul_mem_banachIntegrableExpSet_iff φ t).mpr ht) x

/-- `banachCramerRate μ` is lower semicontinuous on `E`. -/
theorem lowerSemicontinuous_banachCramerRate (μ : Measure E) :
    LowerSemicontinuous (banachCramerRate μ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro α
  have h_eq : (banachCramerRate μ ⁻¹' Iic α) = ⋂ φ ∈ banachIntegrableExpSet μ,
      (fun x ↦ ENNReal.ofReal (φ x - banachCgf μ φ)) ⁻¹' Iic α := by
    ext x; simp [banachCramerRate_def, sSup_le_iff]
  rw [h_eq]; refine isClosed_biInter fun φ _ ↦ isClosed_Iic.preimage ?_
  exact ENNReal.continuous_ofReal.comp (φ.continuous.sub continuous_const)

/-- Convexity inequality for `banachCramerRate μ` in `ℝ≥0∞` for `a + b = 1` in `ℝ≥0`. -/
theorem banachCramerRate_combo_le (μ : Measure E) {x y : E} {a b : ℝ≥0} (hab : a + b = 1) :
    banachCramerRate μ ((a : ℝ) • x + (b : ℝ) • y) ≤
      (a : ℝ≥0∞) * banachCramerRate μ x + (b : ℝ≥0∞) * banachCramerRate μ y := by
  rw [banachCramerRate_def]; refine sSup_le ?_; rintro _ ⟨φ, hφ, rfl⟩
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hsplit : φ ((a : ℝ) • x + (b : ℝ) • y) - banachCgf μ φ =
      (a : ℝ) * (φ x - banachCgf μ φ) + (b : ℝ) * (φ y - banachCgf μ φ) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination banachCgf μ φ * habR
  calc ENNReal.ofReal (φ ((a : ℝ) • x + (b : ℝ) • y) - banachCgf μ φ)
    _ ≤ ENNReal.ofReal ((a : ℝ) * (φ x - banachCgf μ φ)) +
          ENNReal.ofReal ((b : ℝ) * (φ y - banachCgf μ φ)) := hsplit ▸ ENNReal.ofReal_add_le
    _ = (a : ℝ≥0∞) * ENNReal.ofReal (φ x - banachCgf μ φ) +
          (b : ℝ≥0∞) * ENNReal.ofReal (φ y - banachCgf μ φ) := by
        rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by gcongr <;> exact le_banachCramerRate_of_mem hφ _

/-- `banachCramerRate μ` is convex on `E` (`ConvexOn ℝ≥0 univ`). -/
theorem convexOn_banachCramerRate (μ : Measure E) :
    ConvexOn ℝ≥0 univ (banachCramerRate μ) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ hab ↦ by
    rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    exact banachCramerRate_combo_le μ hab⟩

/-- Embedded in `E × ℝ`, `{p : E × ℝ | 0 ≤ p.2 ∧ banachCramerRate μ p.1 ≤ ENNReal.ofReal p.2}`
is convex over `ℝ`. -/
theorem convex_real_epigraph_banachCramerRate (μ : Measure E) :
    Convex ℝ {p : E × ℝ | 0 ≤ p.2 ∧ banachCramerRate μ p.1 ≤ ENNReal.ofReal p.2} := by
  rintro ⟨x₁, r₁⟩ ⟨hr₁, hx₁⟩ ⟨x₂, r₂⟩ ⟨hr₂, hx₂⟩ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, mem_ofPred_eq] at hr₁ hx₁ hr₂ hx₂ ⊢
  let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := NNReal.eq hab
  refine ⟨by positivity, (banachCramerRate_combo_le μ hab').trans ?_⟩
  calc (a' : ℝ≥0∞) * banachCramerRate μ x₁ + (b' : ℝ≥0∞) * banachCramerRate μ x₂
    _ ≤ (a' : ℝ≥0∞) * ENNReal.ofReal r₁ + (b' : ℝ≥0∞) * ENNReal.ofReal r₂ :=
        add_le_add (by gcongr) (by gcongr)
    _ = ENNReal.ofReal (a • r₁ + b • r₂) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
        change ENNReal.ofReal a * ENNReal.ofReal r₁ + ENNReal.ofReal b * ENNReal.ofReal r₂ = _
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (by positivity) (by positivity), smul_eq_mul, smul_eq_mul]

/-- Pushforward formula expressing `banachCramerRate (μ.map X)` directly in terms of `X` and
`μ`. -/
theorem banachCramerRate_id_map [OpensMeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → E} {μ : Measure Ω} (hX : AEMeasurable X μ) (x : E) :
    banachCramerRate (μ.map X) x =
      sSup ((fun φ : StrongDual ℝ E ↦
        ENNReal.ofReal (φ x - Real.log (∫ ω, Real.exp (φ (X ω)) ∂μ))) ''
        {φ : StrongDual ℝ E | Integrable (fun ω ↦ Real.exp (φ (X ω))) μ}) := by
  have hmeas (φ : StrongDual ℝ E) :
      AEStronglyMeasurable (fun y ↦ Real.exp (φ y)) (μ.map X) :=
    (Real.continuous_exp.comp φ.continuous).aestronglyMeasurable
  rw [banachCramerRate_def]; congr 1; ext y; constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨φ, (integrable_map_measure (hmeas φ) hX).mp hφ, ?_⟩
    simp only [banachCgf_def, integral_map hX (hmeas φ)]
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨φ, (integrable_map_measure (hmeas φ) hX).mpr hφ, ?_⟩
    simp only [banachCgf_def, integral_map hX (hmeas φ)]

/-- Identically distributed random variables in `E` have equal Banach Cramér rate functions. -/
theorem IdentDistrib.banachCramerRate_eq {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {X : Ω → E} {Y : Ω' → E} {μ : Measure Ω} {μ' : Measure Ω'}
    (h : IdentDistrib X Y μ μ') :
    banachCramerRate (μ.map X) = banachCramerRate (μ'.map Y) := by
  rw [h.map_eq]

/-- **Banach Jensen inequality for `banachCgf`**: `φ (∫ x, x ∂μ) ≤ banachCgf μ φ` on
`banachIntegrableExpSet μ` for a Banach space `E`. -/
theorem apply_integral_le_banachCgf [CompleteSpace E] [IsProbabilityMeasure μ]
    (hint : Integrable (id : E → E) μ) {φ : StrongDual ℝ E}
    (hφ : φ ∈ banachIntegrableExpSet μ) :
    φ (∫ x, x ∂μ) ≤ banachCgf μ φ := by
  have hφ_int : Integrable (fun x ↦ φ x) μ := φ.integrable_comp hint
  have h1 : (1 : ℝ) ∈ integrableExpSet (fun x ↦ φ x) μ := by
    rwa [← smul_mem_banachIntegrableExpSet_iff, one_smul]
  have hj := mul_integral_le_cgf hφ_int h1
  rwa [one_mul, φ.integral_comp_id_comm hint, ← banachCgf_smul, one_smul] at hj

/-- At the Bochner expectation `∫ x, x ∂μ` in a Banach space, `banachCramerRate μ` vanishes. -/
@[simp, grind =]
theorem banachCramerRate_integral_eq_zero [CompleteSpace E] [IsProbabilityMeasure μ]
    (hint : Integrable (id : E → E) μ) :
    banachCramerRate μ (∫ x, x ∂μ) = 0 := by
  rw [banachCramerRate_def]; refine le_antisymm (sSup_le ?_) bot_le; rintro _ ⟨φ, hφ, rfl⟩
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  linarith [apply_integral_le_banachCgf hint hφ]

/-- On a separable Banach space whose measurable space contains the open sets, every probability
measure admits at least one point `x₀` with finite Banach Cramér rate
`banachCramerRate μ x₀ < ⊤`. -/
theorem exists_banachCramerRate_ne_top [CompleteSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃ x₀ : E, banachCramerRate μ x₀ < ⊤ := by
  obtain ⟨R, hq_pos⟩ : ∃ R : ℕ, 0 < μ (Metric.closedBall (0 : E) (R : ℝ)) :=
    lt_iSup_iff.mp (by
      have hu : (⋃ k : ℕ, Metric.closedBall (0 : E) (k : ℝ)) = univ := by
        ext y; simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
        exact exists_nat_ge ‖y‖
      have hmono : Monotone fun k : ℕ ↦ Metric.closedBall (0 : E) (k : ℝ) :=
        fun _ _ h ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
      rw [← hmono.measure_iUnion, hu, measure_univ]; exact zero_lt_one)
  let K : Set E := Metric.closedBall (0 : E) (R : ℝ)
  let q : ℝ≥0∞ := μ K
  have hq_top : q ≠ ∞ := measure_ne_top μ K
  have hq_r : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq_top
  let ν : Measure E := q⁻¹ • μ.restrict K
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hq_pos.ne' hq_top⟩
  have hae_K : ∀ᵐ x ∂ν, x ∈ K := by
    rw [ae_iff]; change ν Kᶜ = 0
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl,
      compl_inter_self, measure_empty, mul_zero]
  have hint_id : Integrable (id : E → E) ν :=
    (integrable_const (R : ℝ)).mono' aestronglyMeasurable_id (hae_K.mono fun x hx ↦ by
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hx)
  let x₀ : E := ∫ x, x ∂ν
  refine ⟨x₀, lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := -Real.log q.toReal))⟩
  rw [banachCramerRate_def]; refine sSup_le ?_; rintro _ ⟨φ, hφ, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have hφ_ν : φ ∈ banachIntegrableExpSet ν := by
    refine (integrable_const (Real.exp (‖φ‖ * (R : ℝ)))).mono'
      (Real.continuous_exp.comp φ.continuous).aestronglyMeasurable (hae_K.mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (le_abs_self _).trans ((φ.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg φ)))
  have hj : φ x₀ ≤ banachCgf ν φ := apply_integral_le_banachCgf hint_id hφ_ν
  have hle_int : ∫ x, Real.exp (φ x) ∂ν ≤ q.toReal⁻¹ * ∫ x, Real.exp (φ x) ∂μ := by
    rw [show ∫ x, Real.exp (φ x) ∂ν = q.toReal⁻¹ * ∫ x in K, Real.exp (φ x) ∂μ by
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hφ (ae_of_all _ fun _ ↦ (exp_pos _).le)) (inv_nonneg.mpr hq_r.le)
  have hlog := Real.log_le_log (integral_exp_pos hφ_ν) hle_int
  rw [Real.log_mul (inv_pos.mpr hq_r).ne' (integral_exp_pos hφ).ne', Real.log_inv] at hlog
  change banachCgf ν φ ≤ -Real.log q.toReal + banachCgf μ φ at hlog
  linarith

/-- Product-space Cramér rate formula: for a measure `μ` on `ℝ × E`, `banachCramerRate μ (s, w)`
is the supremum over `(ζ, φ) ∈ ℝ × StrongDual ℝ E` with `exp (ζ * · + φ ·) ∈ L¹(μ)`. -/
theorem banachCramerRate_prod_eq_sSup (μ : Measure (ℝ × E)) (s : ℝ) (w : E) :
    banachCramerRate μ (s, w) =
      sSup ((fun q : ℝ × StrongDual ℝ E ↦
        ENNReal.ofReal (q.1 * s + q.2 w -
          Real.log (∫ p : ℝ × E, Real.exp (q.1 * p.1 + q.2 p.2) ∂μ))) ''
        {q : ℝ × StrongDual ℝ E |
          Integrable (fun p : ℝ × E ↦ Real.exp (q.1 * p.1 + q.2 p.2)) μ}) := by
  let e := prodStrongDualEquiv E
  have he_apply (q : ℝ × StrongDual ℝ E) (p : ℝ × E) : e q p = q.1 * p.1 + q.2 p.2 :=
    prodStrongDualEquiv_apply q p
  have he_symm (ψ : StrongDual ℝ (ℝ × E)) (p : ℝ × E) :
      (e.symm ψ).1 * p.1 + (e.symm ψ).2 p.2 = ψ p := by
    rw [← he_apply (e.symm ψ) p, e.apply_symm_apply]
  rw [banachCramerRate_def]; congr 1; ext y; constructor
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨e.symm ψ, ?_, ?_⟩
    · rw [mem_ofPred_eq]; rw [mem_banachIntegrableExpSet_iff] at hψ
      simpa only [he_symm] using hψ
    · dsimp only; rw [banachCgf_def]; simp_rw [he_symm]
      have hsw := he_symm ψ (s, w); dsimp only at hsw; rw [hsw]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨e q, ?_, ?_⟩
    · rw [mem_banachIntegrableExpSet_iff]; rw [mem_ofPred_eq] at hq
      simpa only [he_apply] using hq
    · dsimp only; rw [banachCgf_def]; simp_rw [he_apply]

end Properties

/-! ### Bridges to `cramerRate` and `mvCramerRate`, and concrete witnesses -/

section BridgesAndWitnesses

/-- One-dimensional bridge: on `ℝ`, `banachCramerRate μ x = cramerRate id μ x`. -/
theorem banachCramerRate_real_eq_cramerRate (μ : Measure ℝ) (x : ℝ) :
    banachCramerRate μ x = cramerRate id μ x := by
  let e := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)
  have he_apply (t y : ℝ) : e t y = t * y := by
    change (ContinuousLinearMap.toSpanSingleton ℝ t) y = t * y
    simp [mul_comm]
  have he_symm (φ : StrongDual ℝ ℝ) (y : ℝ) : e.symm φ * y = φ y := by
    rw [← he_apply (e.symm φ) y, e.apply_symm_apply]
  rw [banachCramerRate_def, cramerRate_def]; congr 1; ext z; constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨e.symm φ, ?_, ?_⟩
    · rw [mem_banachIntegrableExpSet_iff] at hφ
      change Integrable (fun ω ↦ Real.exp (e.symm φ * ω)) μ
      simpa only [he_symm] using hφ
    · dsimp only; rw [banachCgf_def, cgf, mgf]; simp_rw [id_eq, he_symm]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨e t, ?_, ?_⟩
    · rw [mem_banachIntegrableExpSet_iff]
      change Integrable (fun ω ↦ Real.exp (t * ω)) μ at ht
      simpa only [he_apply] using ht
    · dsimp only; rw [banachCgf_def, cgf, mgf]; simp_rw [he_apply, id_eq]

/-- Finite-dimensional Euclidean bridge: on `EuclideanSpace ℝ (Fin d)`,
`banachCramerRate μ x = mvCramerRate μ x`. -/
theorem banachCramerRate_euclidean_eq_mvCramerRate {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    banachCramerRate μ x = mvCramerRate μ x := by
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  have he_apply (θ y : EuclideanSpace ℝ (Fin d)) : e θ y = ⟪θ, y⟫_ℝ :=
    InnerProductSpace.toDual_apply_apply
  have he_symm (φ : StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
      (y : EuclideanSpace ℝ (Fin d)) : ⟪e.symm φ, y⟫_ℝ = φ y :=
    InnerProductSpace.toDual_symm_apply
  rw [banachCramerRate_def, mvCramerRate_def]; congr 1; ext z; constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨e.symm φ, ?_, ?_⟩
    · rw [mem_mvIntegrableExpSet_iff]; rw [mem_banachIntegrableExpSet_iff] at hφ
      simpa only [he_symm] using hφ
    · dsimp only; rw [banachCgf_def, mvCgf_def]; simp_rw [he_symm]
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨e θ, ?_, ?_⟩
    · rw [mem_banachIntegrableExpSet_iff]; rw [mem_mvIntegrableExpSet_iff] at hθ
      simpa only [he_apply] using hθ
    · dsimp only; rw [banachCgf_def, mvCgf_def]; simp_rw [he_apply]

/-- Dirac rate at the atom `x₀` vanishes. -/
@[simp]
theorem banachCramerRate_dirac_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (x₀ : E) :
    banachCramerRate (Measure.dirac x₀) x₀ = 0 := by
  have hcgf (φ : StrongDual ℝ E) : banachCgf (Measure.dirac x₀) φ = φ x₀ := by
    simp [banachCgf_def]
  rw [banachCramerRate_def]
  refine le_antisymm (sSup_le ?_) bot_le
  rintro _ ⟨φ, -, rfl⟩
  simp [hcgf]

/-- Dirac rate away from `x₀` is `∞`. -/
theorem banachCramerRate_dirac_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {x₀ x : E} (hxx : x ≠ x₀) :
    banachCramerRate (Measure.dirac x₀) x = ∞ := by
  have hdom : banachIntegrableExpSet (Measure.dirac x₀) = univ := by
    ext φ; simp [integrable_dirac]
  have hcgf (φ : StrongDual ℝ E) : banachCgf (Measure.dirac x₀) φ = φ x₀ := by
    simp [banachCgf_def]
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hxx
  rw [banachCramerRate_def, hdom]
  refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
  lift b to ℝ≥0 using hb.ne_top
  let t : ℝ := ((b : ℝ) + 1) / (φ x - φ x₀)
  refine lt_sSup_iff.mpr ⟨ENNReal.ofReal ((b : ℝ) + 1), ⟨t • φ, trivial, ?_⟩, ?_⟩
  · dsimp only; rw [hcgf, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    simp only [t, div_mul_cancel₀ _ (sub_ne_zero.mpr hφ)]
  · rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

/-- Dirac witness: in any normed space with measurable singletons,
`banachCramerRate (Measure.dirac x₀) x = if x = x₀ then 0 else ∞`. -/
theorem banachCramerRate_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (x₀ x : E) [Decidable (x = x₀)] :
    banachCramerRate (Measure.dirac x₀) x = if x = x₀ then 0 else ∞ := by
  split_ifs with hxx
  · subst hxx; exact banachCramerRate_dirac_self x
  · exact banachCramerRate_dirac_of_ne hxx

/-- Positive Gaussian witness: `banachCramerRate` for `gaussianReal m v` (`v ≠ 0`) pushed forward
to `EuclideanSpace ℝ (Fin 1)`. -/
@[simp]
theorem banachCramerRate_euclideanFinOne_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin 1)) :
    banachCramerRate ((gaussianReal m v).map euclideanFinOneEquiv) x =
      ENNReal.ofReal ((x 0 - m) ^ 2 / (2 * (v : ℝ))) := by
  rw [banachCramerRate_euclidean_eq_mvCramerRate,
    mvCramerRate_map_euclideanFinOneEquiv_gaussianReal m hv x]

/-- Negative sublevel-compactness witness: for nondegenerate `cauchyMeasure x₀ γ` (`γ ≠ 0`),
every sublevel set `{x : ℝ | banachCramerRate (cauchyMeasure x₀ γ) x ≤ α}` is non-compact. -/
theorem not_isCompact_sublevel_banachCramerRate_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0)
    (α : ℝ≥0∞) :
    ¬ IsCompact {x : ℝ | banachCramerRate (cauchyMeasure x₀ γ) x ≤ α} := by
  have huniv : {x : ℝ | banachCramerRate (cauchyMeasure x₀ γ) x ≤ α} = univ := by
    ext x; simp [banachCramerRate_real_eq_cramerRate, cramerRate_id_cauchyMeasure_eq_zero x₀ hγ]
  rw [huniv]
  exact noncompact_univ ℝ

end BridgesAndWitnesses

end ProbabilityTheory
