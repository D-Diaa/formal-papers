module

public import PaperLib.InformationTheory.Divergence.AlphaVariational
public import PaperLib.InformationTheory.Divergence.AlphaTiltRatio

/-!
# Log-Ratio Surrogates, Monotone Descent, and Mean-Field Decoupling for $\alpha$-Divergence

This module develops the general theory of extended-real log-ratio majorization surrogates for
the unnormalized $\alpha$-divergence `InformationTheory.unnormAlphaDiv` with $\alpha \in [0, 1)$,
together with monotone descent sequences, Gibbs-regularized KL-surrogate inequalities, and
mean-field coordinate decoupling.

All results are proved under standard Lean axioms.

## Main declarations

* `InformationTheory.erealIntegral`, `erealIntegral_def`, `erealIntegral_congr_ae`,
  `erealIntegral_ne_bot`, `erealIntegral_eq_coe_integral`, `erealIntegral_zero`,
  `erealIntegral_const_mul`, `erealIntegral_neg`, `erealIntegral_mono_ae`, `erealIntegral_add`,
  `erealIntegral_add_of_pos_lt_top`, `erealIntegral_add_of_integrable_left`,
  `erealIntegral_finset_sum`, `integrable_of_erealIntegral_le_coe`,
  `erealIntegral_eq_coe_of_le_zero`: extended-real Lebesgue integral avoiding Bochner
  totalization when the positive or negative part is infinite.
* `InformationTheory.alphaLogSurrogateIntegrand`, `alphaLogSurrogateIntegrand_def`,
  `alphaLogSurrogateIntegrand_apply`, `alphaLogSurrogate`, `alphaLogSurrogate_def`,
  `measurable_alphaLogSurrogateIntegrand`, `lintegral_neg_alphaLogSurrogateIntegrand_lt_top`,
  `unnormAlphaDiv_le_alphaLogSurrogate_add`, `unnormAlphaDiv_eq_alphaLogSurrogate_add_zero`,
  `unnormAlphaDiv_eq_alphaLogSurrogate_add_iff_of_Ioo`,
  `unnormAlphaDiv_le_integral_logRatio_add`: log-ratio majorization surrogate for
  `unnormAlphaDiv` with equality characterization for $\alpha = 0$ and $\alpha \in (0, 1)$.
* `InformationTheory.unnormAlphaDiv_antitone_of_surrogate_nonpos`,
  `integral_density_mul_log_ratio_nonpos`, `integral_density_mul_log_ratio_nonpos_of_integrable`,
  `alphaLogSurrogate_nonpos_of_reg_logRatio_nonneg`,
  `alphaLogSurrogate_nonpos_of_reg_logRatio_integral_nonneg`, `isMaxOn_product_logRatio_iff`:
  monotone descent sequences, Gibbs-regularized log-ratio surrogates, and mean-field coordinate
  decoupling.
* `InformationTheory.exists_bool_alphaSurrogate_strict_descent`: explicit two-point witness.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Extended-real Lebesgue integral (`erealIntegral`) -/

section ERealIntegral

variable {Y : Type*} [MeasurableSpace Y]

/-- Extended-real Lebesgue integral $\int_Y f \, d\nu \in [-\infty, +\infty]$ of a real-valued
function, defined as the difference of the positive-part and negative-part `lintegral`s. -/
noncomputable def erealIntegral (f : Y → ℝ) (ν : Measure Y) : EReal :=
  ((∫⁻ y, ENNReal.ofReal (f y) ∂ν : ℝ≥0∞) : EReal) -
    ((∫⁻ y, ENNReal.ofReal (-f y) ∂ν : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `erealIntegral`. -/
theorem erealIntegral_def (f : Y → ℝ) (ν : Measure Y) :
    erealIntegral f ν =
      ((∫⁻ y, ENNReal.ofReal (f y) ∂ν : ℝ≥0∞) : EReal) -
        ((∫⁻ y, ENNReal.ofReal (-f y) ∂ν : ℝ≥0∞) : EReal) := by
  rfl

private lemma coe_ennreal_eq_coe_toReal {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    (x : EReal) = ((x.toReal : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_toReal hx, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hx]

private lemma sub_top_eq_bot (x : EReal) : x - ⊤ = ⊥ := by
  rw [sub_eq_add_neg]; change x + ⊥ = ⊥; exact EReal.add_bot x

private lemma lintegral_ofReal_lt_top_of_integrable {f : Y → ℝ} {ν : Measure Y}
    (hf : Integrable f ν) : ∫⁻ y, ENNReal.ofReal (f y) ∂ν < ⊤ :=
  (lintegral_mono fun y ↦ by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
    hf.hasFiniteIntegral

private lemma lintegral_ofReal_neg_lt_top_of_integrable {f : Y → ℝ} {ν : Measure Y}
    (hf : Integrable f ν) : ∫⁻ y, ENNReal.ofReal (-f y) ∂ν < ⊤ :=
  (lintegral_mono fun y ↦ by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans_lt
    hf.hasFiniteIntegral

/-- `erealIntegral` is invariant under $\nu$-a.e. equality. -/
theorem erealIntegral_congr_ae {f g : Y → ℝ} {ν : Measure Y} (h : f =ᵐ[ν] g) :
    erealIntegral f ν = erealIntegral g ν := by
  rw [erealIntegral_def, erealIntegral_def,
    lintegral_congr_ae (h.mono fun _ hy ↦ congrArg ENNReal.ofReal hy),
    lintegral_congr_ae (h.mono fun _ hy ↦ congrArg (fun t ↦ ENNReal.ofReal (-t)) hy)]

/-- If the negative part of `f` has finite `lintegral`, then `erealIntegral f ν ≠ ⊥`. -/
theorem erealIntegral_ne_bot {f : Y → ℝ} {ν : Measure Y}
    (hneg : ∫⁻ y, ENNReal.ofReal (-f y) ∂ν < ⊤) : erealIntegral f ν ≠ ⊥ := by
  rw [erealIntegral_def, sub_eq_add_neg, EReal.add_ne_bot_iff]
  exact ⟨EReal.coe_ennreal_ne_bot _, by
    rw [ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]; exact hneg.ne⟩

/-- For an integrable function, `erealIntegral` coincides with the Bochner integral coerced to
`EReal`. -/
theorem erealIntegral_eq_coe_integral {f : Y → ℝ} {ν : Measure Y} (hf : Integrable f ν) :
    erealIntegral f ν = ((∫ y, f y ∂ν : ℝ) : EReal) := by
  rw [erealIntegral_def, coe_ennreal_eq_coe_toReal (lintegral_ofReal_lt_top_of_integrable hf).ne,
    coe_ennreal_eq_coe_toReal (lintegral_ofReal_neg_lt_top_of_integrable hf).ne,
    ← EReal.coe_sub, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]

/-- The extended-real integral of the zero function is `0`. -/
@[simp]
theorem erealIntegral_zero (ν : Measure Y) : erealIntegral (fun _ : Y ↦ (0 : ℝ)) ν = 0 := by
  simp [erealIntegral_def]

/-- Positive homogeneity of `erealIntegral` for any scalar $c \ge 0$. -/
theorem erealIntegral_const_mul {c : ℝ} (hc : 0 ≤ c) (f : Y → ℝ) (ν : Measure Y) :
    erealIntegral (fun y ↦ c * f y) ν = ((c : ℝ) : EReal) * erealIntegral f ν := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [erealIntegral_zero]
  rw [erealIntegral_def, erealIntegral_def]
  have hpos : (∫⁻ y, ENNReal.ofReal (c * f y) ∂ν) =
      ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (f y) ∂ν := by
    simp_rw [ENNReal.ofReal_mul hc_pos.le]
    exact lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top
  have hneg : (∫⁻ y, ENNReal.ofReal (-(c * f y)) ∂ν) =
      ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (-f y) ∂ν := by
    simp_rw [show ∀ y, -(c * f y) = c * (-f y) from fun y ↦ by ring, ENNReal.ofReal_mul hc_pos.le]
    exact lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top
  rw [hpos, hneg]
  set P := ∫⁻ y, ENNReal.ofReal (f y) ∂ν; set N := ∫⁻ y, ENNReal.ofReal (-f y) ∂ν
  have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc_zero : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc_pos).ne'
  by_cases hP : P = ⊤ <;> by_cases hN : N = ⊤
  · rw [hP, hN, ENNReal.mul_top hc_zero, EReal.coe_ennreal_top, sub_top_eq_bot,
      EReal.mul_bot_of_pos (EReal.coe_pos.2 hc_pos)]
  · rw [hP, ENNReal.mul_top hc_zero, EReal.coe_ennreal_top,
      coe_ennreal_eq_coe_toReal (ENNReal.mul_ne_top hc_top hN),
      coe_ennreal_eq_coe_toReal hN, EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.mul_top_of_pos (EReal.coe_pos.2 hc_pos)]
  · rw [hN, ENNReal.mul_top hc_zero, EReal.coe_ennreal_top,
      coe_ennreal_eq_coe_toReal (ENNReal.mul_ne_top hc_top hP),
      coe_ennreal_eq_coe_toReal hP, sub_top_eq_bot, sub_top_eq_bot,
      EReal.mul_bot_of_pos (EReal.coe_pos.2 hc_pos)]
  · rw [coe_ennreal_eq_coe_toReal (ENNReal.mul_ne_top hc_top hP),
      coe_ennreal_eq_coe_toReal (ENNReal.mul_ne_top hc_top hN),
      coe_ennreal_eq_coe_toReal hP, coe_ennreal_eq_coe_toReal hN,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul]
    congr 1; ring

/-- Negation of `erealIntegral` when at least one of the positive or negative parts has finite
`lintegral`. -/
theorem erealIntegral_neg {f : Y → ℝ} {ν : Measure Y}
    (hfin : ∫⁻ y, ENNReal.ofReal (-f y) ∂ν < ⊤ ∨ ∫⁻ y, ENNReal.ofReal (f y) ∂ν < ⊤) :
    erealIntegral (fun y ↦ -f y) ν = -erealIntegral f ν := by
  rw [erealIntegral_def, erealIntegral_def]; simp only [neg_neg]
  set P := ∫⁻ y, ENNReal.ofReal (f y) ∂ν; set N := ∫⁻ y, ENNReal.ofReal (-f y) ∂ν
  rcases hfin with hN | hP
  · by_cases hPt : P = ⊤
    · rw [hPt, EReal.coe_ennreal_top, coe_ennreal_eq_coe_toReal hN.ne,
        sub_top_eq_bot, EReal.top_sub_coe]; rfl
    · rw [coe_ennreal_eq_coe_toReal hPt, coe_ennreal_eq_coe_toReal hN.ne,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg]; congr 1; ring
  · by_cases hNt : N = ⊤
    · rw [hNt, EReal.coe_ennreal_top, coe_ennreal_eq_coe_toReal hP.ne,
        EReal.top_sub_coe, sub_top_eq_bot]; rfl
    · rw [coe_ennreal_eq_coe_toReal hP.ne, coe_ennreal_eq_coe_toReal hNt,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg]; congr 1; ring

/-- Almost-everywhere monotonicity of `erealIntegral`, provided either the negative part of `f` or
the positive part of `g` has finite `lintegral`. -/
theorem erealIntegral_mono_ae {f g : Y → ℝ} {ν : Measure Y}
    (hle : ∀ᵐ y ∂ν, f y ≤ g y)
    (hfin : ∫⁻ y, ENNReal.ofReal (-f y) ∂ν < ⊤ ∨ ∫⁻ y, ENNReal.ofReal (g y) ∂ν < ⊤) :
    erealIntegral f ν ≤ erealIntegral g ν := by
  rw [erealIntegral_def, erealIntegral_def]
  have hP : ∫⁻ y, ENNReal.ofReal (f y) ∂ν ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂ν :=
    lintegral_mono_ae (hle.mono fun _ hy ↦ ENNReal.ofReal_le_ofReal hy)
  have hN : ∫⁻ y, ENNReal.ofReal (-g y) ∂ν ≤ ∫⁻ y, ENNReal.ofReal (-f y) ∂ν :=
    lintegral_mono_ae (hle.mono fun _ hy ↦ ENNReal.ofReal_le_ofReal (neg_le_neg hy))
  set Pf := ∫⁻ y, ENNReal.ofReal (f y) ∂ν; set Nf := ∫⁻ y, ENNReal.ofReal (-f y) ∂ν
  set Pg := ∫⁻ y, ENNReal.ofReal (g y) ∂ν; set Ng := ∫⁻ y, ENNReal.ofReal (-g y) ∂ν
  rcases hfin with hNf | hPg
  · have hNg : Ng < ⊤ := hN.trans_lt hNf
    by_cases hPg_top : Pg = ⊤
    · rw [hPg_top, EReal.coe_ennreal_top, coe_ennreal_eq_coe_toReal hNg.ne, EReal.top_sub_coe]
      exact le_top
    · have hPf_top : Pf ≠ ⊤ := (hP.trans_lt (lt_top_iff_ne_top.2 hPg_top)).ne
      rw [coe_ennreal_eq_coe_toReal hPf_top, coe_ennreal_eq_coe_toReal hNf.ne,
        coe_ennreal_eq_coe_toReal hPg_top, coe_ennreal_eq_coe_toReal hNg.ne,
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [ENNReal.toReal_mono hPg_top hP, ENNReal.toReal_mono hNf.ne hN]
  · have hPf : Pf < ⊤ := hP.trans_lt hPg
    by_cases hNf_top : Nf = ⊤
    · rw [hNf_top, EReal.coe_ennreal_top, coe_ennreal_eq_coe_toReal hPf.ne, sub_top_eq_bot]
      exact bot_le
    · have hNg_top : Ng ≠ ⊤ := (hN.trans_lt (lt_top_iff_ne_top.2 hNf_top)).ne
      rw [coe_ennreal_eq_coe_toReal hPf.ne, coe_ennreal_eq_coe_toReal hNf_top,
        coe_ennreal_eq_coe_toReal hPg.ne, coe_ennreal_eq_coe_toReal hNg_top,
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [ENNReal.toReal_mono hPg.ne hP, ENNReal.toReal_mono hNf_top hN]

private lemma ofReal_add_balance (a b : ℝ) :
    ENNReal.ofReal (a + b) + ENNReal.ofReal (-a) + ENNReal.ofReal (-b) =
      ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal (-(a + b)) := by
  have hmax : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx]
    · rw [max_eq_right hx, ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_zero]
  rw [hmax (a + b), hmax (-a), hmax (-b), hmax a, hmax b, hmax (-(a + b)),
    ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
    ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
    ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
    ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)]
  congr 1
  have h1 : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx)]; ring
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx)]; ring
  have ha := h1 a; have hb := h1 b; have hab := h1 (a + b)
  linarith

private lemma lintegral_ofReal_add_balance {f g : Y → ℝ} {ν : Measure Y}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    (∫⁻ y, ENNReal.ofReal (f y + g y) ∂ν) + (∫⁻ y, ENNReal.ofReal (-f y) ∂ν) +
        (∫⁻ y, ENNReal.ofReal (-g y) ∂ν) =
      (∫⁻ y, ENNReal.ofReal (f y) ∂ν) + (∫⁻ y, ENNReal.ofReal (g y) ∂ν) +
        (∫⁻ y, ENNReal.ofReal (-(f y + g y)) ∂ν) := by
  have h1 : AEMeasurable (fun y ↦ ENNReal.ofReal (f y + g y)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hf.add hg)
  have h2 : AEMeasurable (fun y ↦ ENNReal.ofReal (-f y)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.neg
  have h12 : AEMeasurable (fun y ↦ ENNReal.ofReal (f y + g y) + ENNReal.ofReal (-f y)) ν :=
    h1.add h2
  have h4 : AEMeasurable (fun y ↦ ENNReal.ofReal (f y)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf
  have h5 : AEMeasurable (fun y ↦ ENNReal.ofReal (g y)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg
  have h45 : AEMeasurable (fun y ↦ ENNReal.ofReal (f y) + ENNReal.ofReal (g y)) ν := h4.add h5
  rw [← lintegral_add_left' h1, ← lintegral_add_left' h12,
    ← lintegral_add_left' h4, ← lintegral_add_left' h45]
  exact lintegral_congr fun y ↦ ofReal_add_balance (f y) (g y)

private lemma erealIntegral_ne_top_of_pos_lt_top {f : Y → ℝ} {ν : Measure Y}
    (hpos : ∫⁻ y, ENNReal.ofReal (f y) ∂ν < ⊤) : erealIntegral f ν ≠ ⊤ := by
  rw [erealIntegral_def, coe_ennreal_eq_coe_toReal hpos.ne]
  by_cases hN : ∫⁻ y, ENNReal.ofReal (-f y) ∂ν = ⊤
  · rw [hN, EReal.coe_ennreal_top, sub_top_eq_bot]; exact bot_ne_top
  · rw [coe_ennreal_eq_coe_toReal hN, ← EReal.coe_sub]; exact EReal.coe_ne_top _

private lemma erealIntegral_add_top_aux {Pf Nf Pg Ng Pfg Nfg : ℝ≥0∞}
    (hbal : Pfg + Nf + Ng = Pf + Pg + Nfg) (hPf : Pf = ⊤) (hf_neg : Nf < ⊤) (hg_neg : Ng < ⊤)
    (hfg_neg : Nfg < ⊤) :
    (Pfg : EReal) - (Nfg : EReal) =
      ((Pf : EReal) - (Nf : EReal)) + ((Pg : EReal) - (Ng : EReal)) := by
  have hPfg : Pfg = ⊤ := by
    by_contra hne
    have hlt : Pfg + Nf + Ng < ⊤ :=
      ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hne, hf_neg⟩, hg_neg⟩
    rw [hbal, hPf, top_add, top_add] at hlt
    exact lt_irrefl ⊤ hlt
  rw [hPfg, hPf, EReal.coe_ennreal_top, coe_ennreal_eq_coe_toReal hfg_neg.ne,
    coe_ennreal_eq_coe_toReal hf_neg.ne, EReal.top_sub_coe, EReal.top_sub_coe,
    EReal.top_add_of_ne_bot]
  rw [sub_eq_add_neg, EReal.add_ne_bot_iff]
  exact ⟨EReal.coe_ennreal_ne_bot _, by
    rw [ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]; exact hg_neg.ne⟩

/-- Additivity of `erealIntegral` when both negative parts have finite `lintegral`. -/
theorem erealIntegral_add {f g : Y → ℝ} {ν : Measure Y}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν)
    (hf_neg : ∫⁻ y, ENNReal.ofReal (-f y) ∂ν < ⊤)
    (hg_neg : ∫⁻ y, ENNReal.ofReal (-g y) ∂ν < ⊤) :
    erealIntegral (fun y ↦ f y + g y) ν = erealIntegral f ν + erealIntegral g ν := by
  have hbal := lintegral_ofReal_add_balance hf hg
  have hfg_neg : ∫⁻ y, ENNReal.ofReal (-(f y + g y)) ∂ν < ⊤ := by
    refine (lintegral_mono (g := fun y ↦ ENNReal.ofReal (-f y) + ENNReal.ofReal (-g y))
      fun y ↦ ?_).trans_lt ?_
    · rw [show -(f y + g y) = -f y + -g y by ring]; exact ENNReal.ofReal_add_le
    · have hfn : AEMeasurable (fun y ↦ ENNReal.ofReal (-f y)) ν :=
        ENNReal.measurable_ofReal.comp_aemeasurable hf.neg
      rw [lintegral_add_left' hfn]; exact ENNReal.add_lt_top.2 ⟨hf_neg, hg_neg⟩
  rw [erealIntegral_def, erealIntegral_def, erealIntegral_def]
  set Pf := ∫⁻ y, ENNReal.ofReal (f y) ∂ν
  set Nf := ∫⁻ y, ENNReal.ofReal (-f y) ∂ν
  set Pg := ∫⁻ y, ENNReal.ofReal (g y) ∂ν
  set Ng := ∫⁻ y, ENNReal.ofReal (-g y) ∂ν
  set Pfg := ∫⁻ y, ENNReal.ofReal (f y + g y) ∂ν
  set Nfg := ∫⁻ y, ENNReal.ofReal (-(f y + g y)) ∂ν
  by_cases hPf : Pf = ⊤
  · exact erealIntegral_add_top_aux hbal hPf hf_neg hg_neg hfg_neg
  · by_cases hPg : Pg = ⊤
    · have hbal' : Pfg + Ng + Nf = Pg + Pf + Nfg := by
        simpa [add_assoc, add_comm, add_left_comm] using hbal
      rw [add_comm]; exact erealIntegral_add_top_aux hbal' hPg hg_neg hf_neg hfg_neg
    · have hPfg : Pfg ≠ ⊤ := by
        intro htop
        have hlt : Pf + Pg + Nfg < ⊤ := ENNReal.add_lt_top.2
          ⟨ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hPf, lt_top_iff_ne_top.2 hPg⟩, hfg_neg⟩
        rw [← hbal, htop, top_add, top_add] at hlt; exact lt_irrefl ⊤ hlt
      rw [coe_ennreal_eq_coe_toReal hPfg, coe_ennreal_eq_coe_toReal hfg_neg.ne,
        coe_ennreal_eq_coe_toReal hPf, coe_ennreal_eq_coe_toReal hf_neg.ne,
        coe_ennreal_eq_coe_toReal hPg, coe_ennreal_eq_coe_toReal hg_neg.ne,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
      congr 1
      have hbalR := congrArg ENNReal.toReal hbal
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hPfg, hf_neg.ne⟩) hg_neg.ne,
        ENNReal.toReal_add hPfg hf_neg.ne,
        ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hPf, hPg⟩) hfg_neg.ne,
        ENNReal.toReal_add hPf hPg] at hbalR
      linarith

/-- Additivity of `erealIntegral` when both positive parts have finite `lintegral`. -/
theorem erealIntegral_add_of_pos_lt_top {f g : Y → ℝ} {ν : Measure Y}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν)
    (hf_pos : ∫⁻ y, ENNReal.ofReal (f y) ∂ν < ⊤)
    (hg_pos : ∫⁻ y, ENNReal.ofReal (g y) ∂ν < ⊤) :
    erealIntegral (fun y ↦ f y + g y) ν = erealIntegral f ν + erealIntegral g ν := by
  have hfg_pos : ∫⁻ y, ENNReal.ofReal (f y + g y) ∂ν < ⊤ := by
    refine (lintegral_mono fun y ↦ ENNReal.ofReal_add_le).trans_lt ?_
    have hfp : AEMeasurable (fun y ↦ ENNReal.ofReal (f y)) ν :=
      ENNReal.measurable_ofReal.comp_aemeasurable hf
    rw [lintegral_add_left' hfp]; exact ENNReal.add_lt_top.2 ⟨hf_pos, hg_pos⟩
  have hneg : erealIntegral (fun y ↦ -f y + -g y) ν =
      erealIntegral (fun y ↦ -f y) ν + erealIntegral (fun y ↦ -g y) ν :=
    erealIntegral_add (f := fun y ↦ -f y) (g := fun y ↦ -g y) hf.neg hg.neg
      (by simpa using hf_pos) (by simpa using hg_pos)
  have hsum : (fun y ↦ -f y + -g y) = fun y ↦ -(f y + g y) := funext fun y ↦ by ring
  rw [hsum, erealIntegral_neg (Or.inr hfg_pos), erealIntegral_neg (Or.inr hf_pos),
    erealIntegral_neg (Or.inr hg_pos)] at hneg
  have hneg_add : -(erealIntegral f ν + erealIntegral g ν) =
      -erealIntegral f ν + -erealIntegral g ν := by
    rw [EReal.neg_add (Or.inr (erealIntegral_ne_top_of_pos_lt_top hg_pos))
      (Or.inl (erealIntegral_ne_top_of_pos_lt_top hf_pos)), sub_eq_add_neg, add_comm]
  rw [← hneg_add] at hneg
  simpa using congrArg Neg.neg hneg

/-- Additivity of `erealIntegral` when the left summand is integrable. -/
theorem erealIntegral_add_of_integrable_left {f g : Y → ℝ} {ν : Measure Y}
    (hf : Integrable f ν) (hg : AEMeasurable g ν) :
    erealIntegral (fun y ↦ f y + g y) ν = erealIntegral f ν + erealIntegral g ν := by
  have hf_pos := lintegral_ofReal_lt_top_of_integrable hf
  have hf_neg := lintegral_ofReal_neg_lt_top_of_integrable hf
  by_cases hg_neg : ∫⁻ y, ENNReal.ofReal (-g y) ∂ν < ⊤
  · exact erealIntegral_add hf.aemeasurable hg hf_neg hg_neg
  · by_cases hg_pos : ∫⁻ y, ENNReal.ofReal (g y) ∂ν < ⊤
    · exact erealIntegral_add_of_pos_lt_top hf.aemeasurable hg hf_pos hg_pos
    · have hNg : ∫⁻ y, ENNReal.ofReal (-g y) ∂ν = ⊤ := eq_top_iff.2 (not_lt.1 hg_neg)
      have hPg : ∫⁻ y, ENNReal.ofReal (g y) ∂ν = ⊤ := eq_top_iff.2 (not_lt.1 hg_pos)
      have hNfg : ∫⁻ y, ENNReal.ofReal (-(f y + g y)) ∂ν = ⊤ := by
        by_contra hne
        have hlt : ∫⁻ y, ENNReal.ofReal (-g y) ∂ν < ⊤ := by
          refine (lintegral_mono (g := fun y ↦ ENNReal.ofReal (-(f y + g y)) +
            ENNReal.ofReal (f y)) fun y ↦ ?_).trans_lt ?_
          · rw [show -g y = -(f y + g y) + f y by ring]; exact ENNReal.ofReal_add_le
          · have hfg_m : AEMeasurable (fun y ↦ ENNReal.ofReal (-(f y + g y))) ν :=
              ENNReal.measurable_ofReal.comp_aemeasurable (hf.aemeasurable.add hg).neg
            rw [lintegral_add_left' hfg_m]
            exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hne, hf_pos⟩
        exact lt_irrefl ⊤ (hNg ▸ hlt)
      rw [erealIntegral_eq_coe_integral hf, erealIntegral_def, erealIntegral_def, hPg, hNg, hNfg,
        EReal.coe_ennreal_top, sub_top_eq_bot, sub_top_eq_bot, EReal.add_bot]

/-- Finite-sum additivity of `erealIntegral` when every summand is a.e.-measurable with finite
negative-part `lintegral`. -/
theorem erealIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Y → ℝ} {ν : Measure Y}
    (hm : ∀ i ∈ s, AEMeasurable (f i) ν)
    (hneg : ∀ i ∈ s, ∫⁻ y, ENNReal.ofReal (-f i y) ∂ν < ⊤) :
    erealIntegral (fun y ↦ ∑ i ∈ s, f i y) ν = ∑ i ∈ s, erealIntegral (f i) ν := by
  classical
  suffices h : ∫⁻ y, ENNReal.ofReal (-(∑ i ∈ s, f i y)) ∂ν < ⊤ ∧
      erealIntegral (fun y ↦ ∑ i ∈ s, f i y) ν = ∑ i ∈ s, erealIntegral (f i) ν from h.2
  induction s using Finset.induction_on with
  | empty => simp [erealIntegral_zero]
  | insert a s ha ih =>
    have hma := hm a (mem_insert_self a s)
    have hms : ∀ i ∈ s, AEMeasurable (f i) ν := fun i hi ↦ hm i (mem_insert_of_mem hi)
    have hna := hneg a (mem_insert_self a s)
    have hns : ∀ i ∈ s, ∫⁻ y, ENNReal.ofReal (-f i y) ∂ν < ⊤ :=
      fun i hi ↦ hneg i (mem_insert_of_mem hi)
    have ⟨hsum_neg, hsum_eq⟩ := ih hms hns
    refine ⟨?_, ?_⟩
    · refine (lintegral_mono (g := fun y ↦ ENNReal.ofReal (-f a y) +
        ENNReal.ofReal (-(∑ i ∈ s, f i y))) fun y ↦ ?_).trans_lt ?_
      · rw [Finset.sum_insert ha, neg_add]; exact ENNReal.ofReal_add_le
      · have hfa : AEMeasurable (fun y ↦ ENNReal.ofReal (-f a y)) ν :=
          ENNReal.measurable_ofReal.comp_aemeasurable hma.neg
        rw [lintegral_add_left' hfa]; exact ENNReal.add_lt_top.2 ⟨hna, hsum_neg⟩
    · simp_rw [Finset.sum_insert ha]
      rw [erealIntegral_add hma (Finset.aemeasurable_fun_sum s hms) hna hsum_neg, hsum_eq]

/-- If `f` is a.e. strongly measurable with finite negative-part `lintegral` and `erealIntegral`
bounded above by a finite real number `c`, then `f` is Bochner integrable and `erealIntegral f ν`
equals the coerced Bochner integral. -/
theorem integrable_of_erealIntegral_le_coe {f : Y → ℝ} {ν : Measure Y} {c : ℝ}
    (hf_meas : AEStronglyMeasurable f ν)
    (hneg : ∫⁻ y, ENNReal.ofReal (-f y) ∂ν < ⊤)
    (hle : erealIntegral f ν ≤ (c : EReal)) :
    Integrable f ν ∧ erealIntegral f ν = ((∫ y, f y ∂ν : ℝ) : EReal) := by
  have hpos : ∫⁻ y, ENNReal.ofReal (f y) ∂ν < ⊤ := by
    by_contra htop
    have hEq : ∫⁻ y, ENNReal.ofReal (f y) ∂ν = ⊤ := eq_top_iff.2 (not_lt.1 htop)
    rw [erealIntegral_def, hEq, EReal.coe_ennreal_top, coe_ennreal_eq_coe_toReal hneg.ne,
      EReal.top_sub_coe] at hle
    exact (EReal.coe_lt_top c).not_ge hle
  have hf_int : Integrable f ν := by
    refine ⟨hf_meas, (lintegral_mono (g := fun y ↦ ENNReal.ofReal (f y) + ENNReal.ofReal (-f y))
      fun y ↦ ?_).trans_lt ?_⟩
    · rw [Real.eNorm_eq_ofReal_abs]
      rcases le_total 0 (f y) with hy | hy
      · rw [abs_of_nonneg hy]; exact le_self_add
      · rw [abs_of_nonpos hy]; exact le_add_self
    · have hfp : AEMeasurable (fun y ↦ ENNReal.ofReal (f y)) ν :=
        ENNReal.measurable_ofReal.comp_aemeasurable hf_meas.aemeasurable
      rw [lintegral_add_left' hfp]; exact ENNReal.add_lt_top.2 ⟨hpos, hneg⟩
  exact ⟨hf_int, erealIntegral_eq_coe_integral hf_int⟩

/-- If `f` is a.e. strongly measurable with finite negative-part `lintegral` and
`erealIntegral f ν ≤ 0`, then `f` is Bochner integrable and `∫ y, f y ∂ν ≤ 0`. -/
theorem erealIntegral_eq_coe_of_le_zero {f : Y → ℝ} {ν : Measure Y}
    (hf_meas : AEStronglyMeasurable f ν)
    (hneg : ∫⁻ y, ENNReal.ofReal (-f y) ∂ν < ⊤)
    (hle : erealIntegral f ν ≤ 0) :
    Integrable f ν ∧ ∫ y, f y ∂ν ≤ 0 := by
  have ⟨hf_int, heq⟩ := integrable_of_erealIntegral_le_coe hf_meas hneg (c := 0) hle
  rw [heq] at hle
  exact ⟨hf_int, EReal.coe_le_coe_iff.1 hle⟩

end ERealIntegral

/-! ### Core log-ratio surrogate bound for `unnormAlphaDiv` -/

section AlphaLogSurrogate

variable {Y : Type*}

/-- Pointwise log-ratio surrogate integrand
$\frac{q'(y)^\alpha p(y)^{1-\alpha}}{\alpha - 1} \log \frac{q(y)}{q'(y)}$. -/
noncomputable def alphaLogSurrogateIntegrand (α : ℝ) (q q' p : Y → ℝ) (y : Y) : ℝ :=
  (alphaGeoTilt α q' p y / (α - 1)) * Real.log (q y / q' y)

/-- Definitional unfolding of `alphaLogSurrogateIntegrand`. -/
theorem alphaLogSurrogateIntegrand_def (α : ℝ) (q q' p : Y → ℝ) :
    alphaLogSurrogateIntegrand α q q' p =
      fun y ↦ (alphaGeoTilt α q' p y / (α - 1)) * Real.log (q y / q' y) := by rfl

/-- Pointwise evaluation of `alphaLogSurrogateIntegrand`. -/
@[simp, grind =]
theorem alphaLogSurrogateIntegrand_apply (α : ℝ) (q q' p : Y → ℝ) (y : Y) :
    alphaLogSurrogateIntegrand α q q' p y =
      (alphaGeoTilt α q' p y / (α - 1)) * Real.log (q y / q' y) := by rfl

variable [MeasurableSpace Y]

/-- Extended-real log-ratio surrogate functional for `unnormAlphaDiv`. -/
noncomputable def alphaLogSurrogate (α : ℝ) (q q' p : Y → ℝ) (ν : Measure Y) : EReal :=
  erealIntegral (alphaLogSurrogateIntegrand α q q' p) ν

/-- Definitional unfolding of `alphaLogSurrogate`. -/
theorem alphaLogSurrogate_def (α : ℝ) (q q' p : Y → ℝ) (ν : Measure Y) :
    alphaLogSurrogate α q q' p ν = erealIntegral (alphaLogSurrogateIntegrand α q q' p) ν := by rfl

/-- Measurability of `alphaLogSurrogateIntegrand`. -/
theorem measurable_alphaLogSurrogateIntegrand (α : ℝ) {q q' p : Y → ℝ}
    (hq : Measurable q) (hq' : Measurable q') (hp : Measurable p) :
    Measurable (alphaLogSurrogateIntegrand α q q' p) := by
  rw [alphaLogSurrogateIntegrand_def]
  exact ((measurable_alphaGeoTilt α hq' hp).div_const _).mul (hq.div hq').log

private lemma unnormAlphaDiv_eq_erealIntegral_of_pos {α : ℝ} (hα₁ : α < 1)
    {q p : Y → ℝ} {ν : Measure Y} (hq : ∀ y, 0 < q y) (hp : ∀ y, 0 ≤ p y) :
    unnormAlphaDiv α q p ν = erealIntegral (fun y ↦ alphaDivPerspReal α (q y) (p y)) ν := by
  rw [unnormAlphaDiv_def, erealIntegral_def]
  have h1 : ∀ y, (alphaDivPersp α (q y) (p y)).toENNReal =
      ENNReal.ofReal (alphaDivPerspReal α (q y) (p y)) := fun y ↦ by
    rw [alphaDivPersp_eq_of_pos_left hα₁ (hq y) (hp y),
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  have h2 : ∀ y, (-alphaDivPersp α (q y) (p y)).toENNReal =
      ENNReal.ofReal (-alphaDivPerspReal α (q y) (p y)) := fun y ↦ by
    rw [alphaDivPersp_eq_of_pos_left hα₁ (hq y) (hp y), ← EReal.coe_neg,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  simp_rw [h1, h2]

private lemma integrable_alphaDivPerspReal_of_lt_top {α : ℝ} (hα₁ : α < 1)
    {q p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hpm : Measurable p) (hq : ∀ y, 0 < q y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν)
    (hlt : unnormAlphaDiv α q p ν < ⊤) :
    Integrable (fun y ↦ alphaDivPerspReal α (q y) (p y)) ν := by
  have heq := unnormAlphaDiv_eq_erealIntegral_of_pos hα₁ hq hp (ν := ν)
  have hne_bot : unnormAlphaDiv α q p ν ≠ ⊥ :=
    unnormAlphaDiv_ne_bot α (fun y ↦ (hq y).le) hp hq_int hp_int
  have hneg : ∫⁻ y, ENNReal.ofReal (-alphaDivPerspReal α (q y) (p y)) ∂ν < ⊤ := by
    by_contra htop
    have hEq : ∫⁻ y, ENNReal.ofReal (-alphaDivPerspReal α (q y) (p y)) ∂ν = ⊤ :=
      eq_top_iff.2 (not_lt.1 htop)
    rw [heq, erealIntegral_def, hEq, EReal.coe_ennreal_top] at hne_bot
    exact hne_bot (sub_top_eq_bot _)
  have hmeas : Measurable (fun y ↦ alphaDivPerspReal α (q y) (p y)) := by
    have hcomp : (fun y ↦ alphaDivPerspReal α (q y) (p y)) =
        fun y ↦ (alphaDivPersp α (q y) (p y)).toReal := funext fun y ↦ by
      rw [alphaDivPersp_eq_of_pos_left hα₁ (hq y) (hp y), EReal.toReal_coe]
    rw [hcomp]
    exact measurable_ereal_toReal.comp ((measurable_alphaDivPersp α).comp (hqm.prodMk hpm))
  have hcoe : unnormAlphaDiv α q p ν = (((unnormAlphaDiv α q p ν).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hlt.ne hne_bot).symm
  rw [heq] at hcoe
  exact (integrable_of_erealIntegral_le_coe hmeas.aestronglyMeasurable hneg hcoe.le).1

private lemma alphaDivPerspReal_sub_eq_zero {q q' p : ℝ} (hq : 0 < q) (hq' : 0 < q')
    (hp : 0 ≤ p) :
    alphaDivPerspReal 0 q p - alphaDivPerspReal 0 q' p =
      (p / (0 - 1)) * Real.log (q / q') := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp [alphaDivPerspReal_apply]
  · rw [alphaDivPerspReal_apply, alphaDivPerspReal_apply, alphaDivGen_zero, alphaDivGen_zero,
      Real.log_div hq.ne' hp_pos.ne', Real.log_div hq'.ne' hp_pos.ne',
      Real.log_div hq.ne' hq'.ne']
    ring

private lemma alphaDivPerspReal_sub_eq_of_Ioo {α q q' p : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hq : 0 < q) (hq' : 0 < q') (hp : 0 ≤ p) :
    alphaDivPerspReal α q p - alphaDivPerspReal α q' p =
      (q' ^ α * p ^ (1 - α)) * alphaDivGen α (q / q') := by
  rw [alphaDivPerspReal_eq_of_Ioo hα₀ hα₁ hq.le hp,
    alphaDivPerspReal_eq_of_Ioo hα₀ hα₁ hq'.le hp,
    alphaDivGen_of_ne hα₀.ne' hα₁.ne, Real.div_rpow hq.le hq'.le]
  have hq'a : q' ^ α ≠ 0 := (Real.rpow_pos_of_pos hq' α).ne'
  field_simp [hq'a]
  ring

private lemma alphaDivPerspReal_sub_le_surrogate {α q q' p : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hq : 0 < q) (hq' : 0 < q') (hp : 0 ≤ p) :
    alphaDivPerspReal α q p - alphaDivPerspReal α q' p ≤
      (q' ^ α * p ^ (1 - α) / (α - 1)) * Real.log (q / q') := by
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · rw [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
    exact (alphaDivPerspReal_sub_eq_zero hq hq' hp).le
  · rw [alphaDivPerspReal_sub_eq_of_Ioo hα_pos hα.2 hq hq' hp]
    have hnn : 0 ≤ q' ^ α * p ^ (1 - α) :=
      mul_nonneg (Real.rpow_nonneg hq'.le _) (Real.rpow_nonneg hp _)
    have hgen := alphaDivGen_le_log_div_sub_one hα.1 hα.2 (div_pos hq hq')
    calc q' ^ α * p ^ (1 - α) * alphaDivGen α (q / q')
        ≤ q' ^ α * p ^ (1 - α) * (Real.log (q / q') / (α - 1)) :=
          mul_le_mul_of_nonneg_left hgen hnn
      _ = (q' ^ α * p ^ (1 - α) / (α - 1)) * Real.log (q / q') := by ring

/-- The negative part of `alphaLogSurrogateIntegrand α q q' p` always has finite `lintegral` for
$\alpha \in [0, 1)$ when $q, q', p$ are integrable and $D_\alpha(q' \| p) < \infty$. -/
theorem lintegral_neg_alphaLogSurrogateIntegrand_lt_top {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {q q' p : Y → ℝ} {ν : Measure Y}
    (hq'm : Measurable q') (hpm : Measurable p)
    (hq : ∀ y, 0 < q y) (hq' : ∀ y, 0 < q' y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hq'_int : Integrable q' ν) (hp_int : Integrable p ν)
    (hfin : unnormAlphaDiv α q' p ν < ⊤) :
    ∫⁻ y, ENNReal.ofReal (-alphaLogSurrogateIntegrand α q q' p y) ∂ν < ⊤ := by
  have hq'_persp_int : Integrable (fun y ↦ alphaDivPerspReal α (q' y) (p y)) ν :=
    integrable_alphaDivPerspReal_of_lt_top hα.2 hq'm hpm hq' hp hq'_int hp_int hfin
  have hsub_int : Integrable (fun y ↦ (p y - q y) / (α - 1) +
      alphaDivPerspReal α (q' y) (p y)) ν :=
    ((hp_int.sub hq_int).div_const _).add hq'_persp_int
  have hpt : ∀ y, ENNReal.ofReal (-alphaLogSurrogateIntegrand α q q' p y) ≤
      ENNReal.ofReal |(p y - q y) / (α - 1) + alphaDivPerspReal α (q' y) (p y)| := fun y ↦ by
    apply ENNReal.ofReal_le_ofReal
    have h1 := alphaDivPerspReal_sub_le_surrogate hα (hq y) (hq' y) (hp y)
    have h2 : (q y - p y) / (α - 1) ≤ alphaDivPerspReal α (q y) (p y) := by
      have h2e := sub_div_le_alphaDivPersp hα.2.ne (hq y).le (hp y)
      rw [alphaDivPersp_eq_of_pos_left hα.2 (hq y) (hp y), EReal.coe_le_coe_iff] at h2e
      exact h2e
    rw [alphaLogSurrogateIntegrand_apply, alphaGeoTilt_apply]
    have hneg_le : -((q' y ^ α * p y ^ (1 - α) / (α - 1)) * Real.log (q y / q' y)) ≤
        (p y - q y) / (α - 1) + alphaDivPerspReal α (q' y) (p y) := by
      have hsub_eq : (p y - q y) / (α - 1) = -((q y - p y) / (α - 1)) := by ring
      linarith
    exact hneg_le.trans (le_abs_self _)
  exact (lintegral_mono hpt).trans_lt (by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hsub_int.hasFiniteIntegral)

/-- Core log-ratio majorization inequality for unnormalized $\alpha$-divergence with
$\alpha \in [0, 1)$:
$D_\alpha(q \| p) \le \mathcal{S}_\alpha(q \| q'; p) + D_\alpha(q' \| p)$. -/
theorem unnormAlphaDiv_le_alphaLogSurrogate_add {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {q q' p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hq'm : Measurable q') (hpm : Measurable p)
    (hq : ∀ y, 0 < q y) (hq' : ∀ y, 0 < q' y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hq'_int : Integrable q' ν) (hp_int : Integrable p ν)
    (hfin : unnormAlphaDiv α q' p ν < ⊤) :
    unnormAlphaDiv α q p ν ≤ alphaLogSurrogate α q q' p ν + unnormAlphaDiv α q' p ν := by
  rw [unnormAlphaDiv_eq_erealIntegral_of_pos hα.2 hq hp,
    unnormAlphaDiv_eq_erealIntegral_of_pos hα.2 hq' hp, alphaLogSurrogate_def]
  have hq'_int_persp :=
    integrable_alphaDivPerspReal_of_lt_top hα.2 hq'm hpm hq' hp hq'_int hp_int hfin
  have hsurr_meas := (measurable_alphaLogSurrogateIntegrand α hqm hq'm hpm).aemeasurable (μ := ν)
  rw [add_comm, ← erealIntegral_add_of_integrable_left hq'_int_persp hsurr_meas]
  have hneg_q : ∫⁻ y, ENNReal.ofReal (-alphaDivPerspReal α (q y) (p y)) ∂ν < ⊤ := by
    have hsub : Integrable (fun y ↦ (p y - q y) / (α - 1)) ν := (hp_int.sub hq_int).div_const _
    refine (lintegral_mono fun y ↦ ?_).trans_lt (by
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hsub.hasFiniteIntegral)
    apply ENNReal.ofReal_le_ofReal
    have h2e := sub_div_le_alphaDivPersp hα.2.ne (hq y).le (hp y)
    rw [alphaDivPersp_eq_of_pos_left hα.2 (hq y) (hp y), EReal.coe_le_coe_iff] at h2e
    have hsub_eq : (p y - q y) / (α - 1) = -((q y - p y) / (α - 1)) := by ring
    exact (by linarith : -alphaDivPerspReal α (q y) (p y) ≤ (p y - q y) / (α - 1)).trans
      (le_abs_self _)
  refine erealIntegral_mono_ae (Filter.Eventually.of_forall fun y ↦ ?_) (Or.inl hneg_q)
  have hpt := alphaDivPerspReal_sub_le_surrogate hα (hq y) (hq' y) (hp y)
  rw [alphaLogSurrogateIntegrand_apply, alphaGeoTilt_apply]
  linarith

/-- For $\alpha = 0$, the log-ratio surrogate bound holds with exact equality. -/
theorem unnormAlphaDiv_eq_alphaLogSurrogate_add_zero
    {q q' p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hq'm : Measurable q') (hpm : Measurable p)
    (hq : ∀ y, 0 < q y) (hq' : ∀ y, 0 < q' y) (hp : ∀ y, 0 ≤ p y)
    (hq'_int : Integrable q' ν) (hp_int : Integrable p ν)
    (hfin : unnormAlphaDiv 0 q' p ν < ⊤) :
    unnormAlphaDiv 0 q p ν = alphaLogSurrogate 0 q q' p ν + unnormAlphaDiv 0 q' p ν := by
  rw [unnormAlphaDiv_eq_erealIntegral_of_pos zero_lt_one hq hp,
    unnormAlphaDiv_eq_erealIntegral_of_pos zero_lt_one hq' hp, alphaLogSurrogate_def]
  have hq'_int_persp :=
    integrable_alphaDivPerspReal_of_lt_top zero_lt_one hq'm hpm hq' hp hq'_int hp_int hfin
  have hsurr_meas := (measurable_alphaLogSurrogateIntegrand 0 hqm hq'm hpm).aemeasurable (μ := ν)
  rw [add_comm, ← erealIntegral_add_of_integrable_left hq'_int_persp hsurr_meas]
  refine erealIntegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hpt := alphaDivPerspReal_sub_eq_zero (hq y) (hq' y) (hp y)
  rw [alphaLogSurrogateIntegrand_apply, alphaGeoTilt_zero]
  linarith

/-- Equality characterization for the log-ratio surrogate bound when $\alpha \in (0, 1)$:
equality holds if and only if $q = q'$ $\nu$-a.e. on $\{y : p(y) > 0\}$. -/
theorem unnormAlphaDiv_eq_alphaLogSurrogate_add_iff_of_Ioo {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {q q' p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hq'm : Measurable q') (hpm : Measurable p)
    (hq : ∀ y, 0 < q y) (hq' : ∀ y, 0 < q' y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hq'_int : Integrable q' ν) (hp_int : Integrable p ν) :
    unnormAlphaDiv α q p ν = alphaLogSurrogate α q q' p ν + unnormAlphaDiv α q' p ν ↔
      ∀ᵐ y ∂ν, 0 < p y → q y = q' y := by
  have hq_lt : unnormAlphaDiv α q p ν < ⊤ :=
    unnormAlphaDiv_lt_top_of_Ioo hα.1 hα.2 hqm hpm (fun y ↦ (hq y).le) hp hq_int hp_int
  have hq'_lt : unnormAlphaDiv α q' p ν < ⊤ :=
    unnormAlphaDiv_lt_top_of_Ioo hα.1 hα.2 hq'm hpm (fun y ↦ (hq' y).le) hp hq'_int hp_int
  have hq_persp := integrable_alphaDivPerspReal_of_lt_top hα.2 hqm hpm hq hp hq_int hp_int hq_lt
  have hq'_persp :=
    integrable_alphaDivPerspReal_of_lt_top hα.2 hq'm hpm hq' hp hq'_int hp_int hq'_lt
  have hDq : unnormAlphaDiv α q p ν = ((∫ y, alphaDivPerspReal α (q y) (p y) ∂ν : ℝ) : EReal) := by
    rw [unnormAlphaDiv_eq_erealIntegral_of_pos hα.2 hq hp,
      erealIntegral_eq_coe_integral hq_persp]
  have hDq' : unnormAlphaDiv α q' p ν =
      ((∫ y, alphaDivPerspReal α (q' y) (p y) ∂ν : ℝ) : EReal) := by
    rw [unnormAlphaDiv_eq_erealIntegral_of_pos hα.2 hq' hp,
      erealIntegral_eq_coe_integral hq'_persp]
  have hsurr_neg := lintegral_neg_alphaLogSurrogateIntegrand_lt_top ⟨hα.1.le, hα.2⟩
    hq'm hpm hq hq' hp hq_int hq'_int hp_int hq'_lt
  have hpt_le : ∀ y, alphaDivPerspReal α (q y) (p y) - alphaDivPerspReal α (q' y) (p y) ≤
      alphaLogSurrogateIntegrand α q q' p y := fun y ↦ by
    rw [alphaLogSurrogateIntegrand_apply, alphaGeoTilt_apply]
    exact alphaDivPerspReal_sub_le_surrogate ⟨hα.1.le, hα.2⟩ (hq y) (hq' y) (hp y)
  have hpt_eq_iff : ∀ y, alphaDivPerspReal α (q y) (p y) - alphaDivPerspReal α (q' y) (p y) =
      alphaLogSurrogateIntegrand α q q' p y ↔ (0 < p y → q y = q' y) := fun y ↦ by
    rw [alphaDivPerspReal_sub_eq_of_Ioo hα.1 hα.2 (hq y) (hq' y) (hp y),
      alphaLogSurrogateIntegrand_apply, alphaGeoTilt_apply]
    have hrhs : (q' y ^ α * p y ^ (1 - α) / (α - 1)) * Real.log (q y / q' y) =
        (q' y ^ α * p y ^ (1 - α)) * (Real.log (q y / q' y) / (α - 1)) := by ring
    rw [hrhs]
    constructor
    · intro heq hpy
      have htilt_pos : 0 < q' y ^ α * p y ^ (1 - α) :=
        mul_pos (Real.rpow_pos_of_pos (hq' y) α) (Real.rpow_pos_of_pos hpy (1 - α))
      have hgen_eq : alphaDivGen α (q y / q' y) = Real.log (q y / q' y) / (α - 1) :=
        mul_left_cancel₀ htilt_pos.ne' heq
      rcases (alphaDivGen_eq_log_div_sub_one_iff hα.1.le hα.2 (div_pos (hq y) (hq' y))).1 hgen_eq
        with h0 | hdiv1
      · exact absurd h0 hα.1.ne'
      · exact (div_eq_one_iff_eq (hq' y).ne').1 hdiv1
    · intro hqp
      rcases (hp y).eq_or_lt with hp0 | hp_pos
      · simp [← hp0, Real.zero_rpow (sub_ne_zero.2 hα.2.ne')]
      · rw [hqp hp_pos, div_self (hq' y).ne', alphaDivGen_one_pt, Real.log_one, zero_div,
          mul_zero]
  constructor
  · intro heq
    rw [hDq, hDq', alphaLogSurrogate_def] at heq
    have hsurr_eq : erealIntegral (alphaLogSurrogateIntegrand α q q' p) ν =
        ((∫ y, alphaDivPerspReal α (q y) (p y) ∂ν -
          ∫ y, alphaDivPerspReal α (q' y) (p y) ∂ν : ℝ) : EReal) := by
      have hne_top : erealIntegral (alphaLogSurrogateIntegrand α q q' p) ν ≠ ⊤ := by
        intro htop
        rw [htop, EReal.top_add_coe] at heq
        exact EReal.coe_ne_top _ heq
      have hne_bot : erealIntegral (alphaLogSurrogateIntegrand α q q' p) ν ≠ ⊥ :=
        erealIntegral_ne_bot hsurr_neg
      set s := (erealIntegral (alphaLogSurrogateIntegrand α q q' p) ν).toReal
      have hs : erealIntegral (alphaLogSurrogateIntegrand α q q' p) ν = (s : EReal) :=
        (EReal.coe_toReal hne_top hne_bot).symm
      rw [hs, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
      rw [hs, EReal.coe_eq_coe_iff]; linarith
    have ⟨hsurr_int, hsurr_coe⟩ := integrable_of_erealIntegral_le_coe
      (measurable_alphaLogSurrogateIntegrand α hqm hq'm hpm).aestronglyMeasurable
      hsurr_neg hsurr_eq.le
    rw [hsurr_coe, EReal.coe_eq_coe_iff] at hsurr_eq
    have hsub_persp : Integrable
        (fun y ↦ alphaDivPerspReal α (q y) (p y) - alphaDivPerspReal α (q' y) (p y)) ν :=
      hq_persp.sub hq'_persp
    let diff : Y → ℝ := fun y ↦ alphaLogSurrogateIntegrand α q q' p y -
      (alphaDivPerspReal α (q y) (p y) - alphaDivPerspReal α (q' y) (p y))
    have hdiff_int : Integrable diff ν := hsurr_int.sub hsub_persp
    have hdiff_nn : 0 ≤ᵐ[ν] diff :=
      Filter.Eventually.of_forall fun y ↦ sub_nonneg.2 (hpt_le y)
    have hdiff_zero : ∫ y, diff y ∂ν = 0 := by
      have h1 := integral_sub hsurr_int hsub_persp
      have h2 := integral_sub hq_persp hq'_persp
      dsimp only [diff]
      linarith
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).1 hdiff_zero
    filter_upwards [hae0] with y hy
    exact (hpt_eq_iff y).1 (by dsimp [diff] at hy; linarith)
  · intro hae
    have hae_eq : alphaLogSurrogateIntegrand α q q' p =ᵐ[ν]
        fun y ↦ alphaDivPerspReal α (q y) (p y) - alphaDivPerspReal α (q' y) (p y) := by
      filter_upwards [hae] with y hy
      exact ((hpt_eq_iff y).2 hy).symm
    have hsub_persp : Integrable
        (fun y ↦ alphaDivPerspReal α (q y) (p y) - alphaDivPerspReal α (q' y) (p y)) ν :=
      hq_persp.sub hq'_persp
    rw [hDq, hDq', alphaLogSurrogate_def, erealIntegral_congr_ae hae_eq,
      erealIntegral_eq_coe_integral hsub_persp, integral_sub hq_persp hq'_persp, ← EReal.coe_add]
    congr 1; ring

/-- Bochner-integral specialization of `unnormAlphaDiv_le_alphaLogSurrogate_add` when the surrogate
integrand is integrable. -/
theorem unnormAlphaDiv_le_integral_logRatio_add {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {q q' p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hq'm : Measurable q') (hpm : Measurable p)
    (hq : ∀ y, 0 < q y) (hq' : ∀ y, 0 < q' y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hq'_int : Integrable q' ν) (hp_int : Integrable p ν)
    (hfin : unnormAlphaDiv α q' p ν < ⊤)
    (hint : Integrable (alphaLogSurrogateIntegrand α q q' p) ν) :
    unnormAlphaDiv α q p ν ≤
      ((∫ y, alphaLogSurrogateIntegrand α q q' p y ∂ν : ℝ) : EReal) +
        unnormAlphaDiv α q' p ν := by
  have h := unnormAlphaDiv_le_alphaLogSurrogate_add hα hqm hq'm hpm hq hq' hp
    hq_int hq'_int hp_int hfin
  rwa [alphaLogSurrogate_def, erealIntegral_eq_coe_integral hint] at h

end AlphaLogSurrogate

/-! ### Monotone descent, regularized KL surrogates, and mean-field decoupling -/

section DescentAndDecoupling

variable {Y : Type*} [MeasurableSpace Y]

/-- Monotone descent for a sequence of positive integrable densities with nonpositive log-ratio
surrogates: finiteness is preserved, the divergence decreases monotonically, and any flat step
forces the surrogate to vanish. -/
theorem unnormAlphaDiv_antitone_of_surrogate_nonpos {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {p : Y → ℝ} {ν : Measure Y} (hpm : Measurable p) (hp : ∀ y, 0 ≤ p y) (hp_int : Integrable p ν)
    {q : ℕ → Y → ℝ} (hqm : ∀ n, Measurable (q n)) (hq : ∀ n y, 0 < q n y)
    (hq_int : ∀ n, Integrable (q n) ν)
    (h0 : unnormAlphaDiv α (q 0) p ν < ⊤)
    (hsurr : ∀ n, alphaLogSurrogate α (q (n + 1)) (q n) p ν ≤ 0) :
    ∀ n, unnormAlphaDiv α (q n) p ν < ⊤ ∧
      unnormAlphaDiv α (q (n + 1)) p ν ≤ unnormAlphaDiv α (q n) p ν ∧
      (unnormAlphaDiv α (q (n + 1)) p ν = unnormAlphaDiv α (q n) p ν →
        alphaLogSurrogate α (q (n + 1)) (q n) p ν = 0) := by
  have hstep : ∀ n, unnormAlphaDiv α (q n) p ν < ⊤ →
      unnormAlphaDiv α (q (n + 1)) p ν ≤ unnormAlphaDiv α (q n) p ν ∧
      (unnormAlphaDiv α (q (n + 1)) p ν = unnormAlphaDiv α (q n) p ν →
        alphaLogSurrogate α (q (n + 1)) (q n) p ν = 0) := by
    intro n hlt
    have hmaj := unnormAlphaDiv_le_alphaLogSurrogate_add hα (hqm (n + 1)) (hqm n) hpm
      (hq (n + 1)) (hq n) hp (hq_int (n + 1)) (hq_int n) hp_int hlt
    have hle : unnormAlphaDiv α (q (n + 1)) p ν ≤ unnormAlphaDiv α (q n) p ν :=
      hmaj.trans (by simpa using add_le_add (hsurr n) le_rfl)
    refine ⟨hle, fun heq ↦ le_antisymm (hsurr n) ?_⟩
    have hne_bot : unnormAlphaDiv α (q n) p ν ≠ ⊥ :=
      unnormAlphaDiv_ne_bot α (fun y ↦ (hq n y).le) hp (hq_int n) hp_int
    set d := (unnormAlphaDiv α (q n) p ν).toReal
    have hd : unnormAlphaDiv α (q n) p ν = (d : EReal) := (EReal.coe_toReal hlt.ne hne_bot).symm
    rw [heq, hd] at hmaj
    by_cases hbot : alphaLogSurrogate α (q (n + 1)) (q n) p ν = ⊥
    · rw [hbot, EReal.bot_add] at hmaj
      exact absurd hmaj (not_le.2 (EReal.bot_lt_coe d))
    · have htop : alphaLogSurrogate α (q (n + 1)) (q n) p ν ≠ ⊤ :=
        ((hsurr n).trans_lt (EReal.coe_lt_top 0)).ne
      set s := (alphaLogSurrogate α (q (n + 1)) (q n) p ν).toReal
      have hs : alphaLogSurrogate α (q (n + 1)) (q n) p ν = (s : EReal) :=
        (EReal.coe_toReal htop hbot).symm
      rw [hs, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmaj
      rw [hs]; exact EReal.coe_nonneg.2 (by linarith)
  have hfin : ∀ n, unnormAlphaDiv α (q n) p ν < ⊤ := fun n ↦ by
    induction n with
    | zero => exact h0
    | succ k ih => exact (hstep k ih).1.trans_lt ih
  intro n
  exact ⟨hfin n, hstep n (hfin n)⟩

/-- Gibbs inequality in extended-real density form: for positive probability densities `q` and `q'`
with $\int q \, d\nu = \int q' \, d\nu = 1$,
$\int q'(y) \log (q(y) / q'(y)) \, d\nu \le 0$. -/
theorem integral_density_mul_log_ratio_nonpos {q q' : Y → ℝ} {ν : Measure Y}
    (hq : ∀ y, 0 < q y) (hq' : ∀ y, 0 < q' y)
    (hq_int : Integrable q ν) (hq'_int : Integrable q' ν)
    (hq_one : ∫ y, q y ∂ν = 1) (hq'_one : ∫ y, q' y ∂ν = 1) :
    erealIntegral (fun y ↦ q' y * Real.log (q y / q' y)) ν ≤ 0 := by
  have hsub_int : Integrable (fun y ↦ q y - q' y) ν := hq_int.sub hq'_int
  have hpos_sub : ∫⁻ y, ENNReal.ofReal (q y - q' y) ∂ν < ⊤ :=
    lintegral_ofReal_lt_top_of_integrable hsub_int
  have hle : erealIntegral (fun y ↦ q' y * Real.log (q y / q' y)) ν ≤
      erealIntegral (fun y ↦ q y - q' y) ν := by
    refine erealIntegral_mono_ae (Filter.Eventually.of_forall fun y ↦ ?_) (Or.inr hpos_sub)
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq y) (hq' y))
    have hmul := mul_le_mul_of_nonneg_left hlog (hq' y).le
    have hsimp : q' y * (q y / q' y - 1) = q y - q' y := by
      field_simp [(hq' y).ne']
    linarith
  rw [erealIntegral_eq_coe_integral hsub_int, integral_sub hq_int hq'_int, hq_one, hq'_one,
    sub_self, EReal.coe_zero] at hle
  exact hle

/-- Bochner-integral specialization of `integral_density_mul_log_ratio_nonpos` when the integrand is
integrable. -/
theorem integral_density_mul_log_ratio_nonpos_of_integrable {q q' : Y → ℝ} {ν : Measure Y}
    (hq : ∀ y, 0 < q y) (hq' : ∀ y, 0 < q' y)
    (hq_int : Integrable q ν) (hq'_int : Integrable q' ν)
    (hq_one : ∫ y, q y ∂ν = 1) (hq'_one : ∫ y, q' y ∂ν = 1)
    (hint : Integrable (fun y ↦ q' y * Real.log (q y / q' y)) ν) :
    ∫ y, q' y * Real.log (q y / q' y) ∂ν ≤ 0 := by
  have h := integral_density_mul_log_ratio_nonpos hq hq' hq_int hq'_int hq_one hq'_one
  rw [erealIntegral_eq_coe_integral hint] at h
  exact EReal.coe_le_coe_iff.1 h

private lemma ereal_coe_mul_nonpos {b : ℝ} {x : EReal} (hb : 0 ≤ b) (hx : x ≤ 0) :
    ((b : ℝ) : EReal) * x ≤ 0 := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp
  · by_cases hbot : x = ⊥
    · rw [hbot, EReal.mul_bot_of_pos (EReal.coe_pos.2 hb_pos)]
      exact bot_le
    · have htop : x ≠ ⊤ := (hx.trans_lt (EReal.coe_lt_top 0)).ne
      set r := x.toReal
      have hr : x = (r : EReal) := (EReal.coe_toReal htop hbot).symm
      rw [hr] at hx ⊢
      rw [← EReal.coe_mul]
      exact EReal.coe_nonpos.2 (mul_nonpos_of_nonneg_of_nonpos hb_pos.le (EReal.coe_nonpos.1 hx))

/-- Regularized KL-surrogate criterion: for $\alpha \in [0, 1)$, $b \ge 0$, and positive
probability densities $q, q'$, nonnegativity of the regularized extended-real log-ratio integral
implies nonpositivity of `alphaLogSurrogate α q q' p ν`. -/
theorem alphaLogSurrogate_nonpos_of_reg_logRatio_nonneg {α b : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hb : 0 ≤ b) {q q' p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hq'm : Measurable q') (hpm : Measurable p)
    (hq : ∀ y, 0 < q y) (hq' : ∀ y, 0 < q' y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hq'_int : Integrable q' ν) (hp_int : Integrable p ν)
    (hq_one : ∫ y, q y ∂ν = 1) (hq'_one : ∫ y, q' y ∂ν = 1)
    (hfin : unnormAlphaDiv α q' p ν < ⊤)
    (hreg : 0 ≤ erealIntegral
      (fun y ↦ (alphaGeoTilt α q' p y + b * q' y) * Real.log (q y / q' y)) ν) :
    alphaLogSurrogate α q q' p ν ≤ 0 := by
  let u : Y → ℝ := fun y ↦ alphaGeoTilt α q' p y * Real.log (q y / q' y)
  let v : Y → ℝ := fun y ↦ b * (q' y * Real.log (q y / q' y))
  have h1mα : 0 < 1 - α := sub_pos.2 hα.2
  have hu_eq : u = fun y ↦ (1 - α) * (-alphaLogSurrogateIntegrand α q q' p y) := by
    funext y; dsimp [u]; rw [alphaLogSurrogateIntegrand_apply]
    field_simp [sub_ne_zero.2 hα.2.ne]; ring
  have hsurr_neg := lintegral_neg_alphaLogSurrogateIntegrand_lt_top hα hq'm hpm hq hq' hp
    hq_int hq'_int hp_int hfin
  have hu_pos : ∫⁻ y, ENNReal.ofReal (u y) ∂ν < ⊤ := by
    rw [hu_eq]
    simp_rw [ENNReal.ofReal_mul h1mα.le]
    rw [lintegral_const_mul' (ENNReal.ofReal (1 - α)) _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsurr_neg
  have hv_pos : ∫⁻ y, ENNReal.ofReal (v y) ∂ν < ⊤ := by
    have hbd : Integrable (fun y ↦ b * (q y - q' y)) ν := (hq_int.sub hq'_int).const_mul b
    refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt
      (lintegral_ofReal_lt_top_of_integrable hbd)
    dsimp [v]
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq y) (hq' y))
    have hmul := mul_le_mul_of_nonneg_left hlog (hq' y).le
    have hsimp : q' y * (q y / q' y - 1) = q y - q' y := by field_simp [(hq' y).ne']
    exact mul_le_mul_of_nonneg_left (by linarith) hb
  have hu_meas : AEMeasurable u ν :=
    ((measurable_alphaGeoTilt α hq'm hpm).mul (hqm.div hq'm).log).aemeasurable
  have hv_meas : AEMeasurable v ν :=
    ((measurable_const.mul (hq'm.mul (hqm.div hq'm).log))).aemeasurable
  have hsum_eq : (fun y ↦ (alphaGeoTilt α q' p y + b * q' y) * Real.log (q y / q' y)) =
      fun y ↦ u y + v y := funext fun y ↦ by dsimp [u, v]; ring
  rw [hsum_eq, erealIntegral_add_of_pos_lt_top hu_meas hv_meas hu_pos hv_pos] at hreg
  have hv_le : erealIntegral v ν ≤ 0 := by
    dsimp [v]
    rw [erealIntegral_const_mul hb]
    have hgibbs := integral_density_mul_log_ratio_nonpos hq hq' hq_int hq'_int hq_one hq'_one
    exact ereal_coe_mul_nonpos hb hgibbs
  have hu_nonneg : 0 ≤ erealIntegral u ν :=
    hreg.trans (by simpa using add_le_add le_rfl hv_le)
  rw [alphaLogSurrogate_def]
  have hsurr_eq : alphaLogSurrogateIntegrand α q q' p = fun y ↦ -((1 - α)⁻¹ * u y) := by
    funext y; dsimp [u]; rw [alphaLogSurrogateIntegrand_apply]
    field_simp [h1mα.ne', sub_ne_zero.2 hα.2.ne]; ring
  have hscale_pos : ∫⁻ y, ENNReal.ofReal ((1 - α)⁻¹ * u y) ∂ν < ⊤ := by
    simp_rw [ENNReal.ofReal_mul (inv_nonneg.2 h1mα.le)]
    rw [lintegral_const_mul' (ENNReal.ofReal (1 - α)⁻¹) _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_pos
  rw [hsurr_eq, erealIntegral_neg (Or.inr hscale_pos),
    erealIntegral_const_mul (inv_nonneg.2 h1mα.le), show (0 : EReal) = -0 by simp,
    EReal.neg_le_neg_iff]
  exact EReal.mul_nonneg (EReal.coe_nonneg.2 (inv_nonneg.2 h1mα.le)) hu_nonneg

/-- Bochner-integral specialization of `alphaLogSurrogate_nonpos_of_reg_logRatio_nonneg`. -/
theorem alphaLogSurrogate_nonpos_of_reg_logRatio_integral_nonneg {α b : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hb : 0 ≤ b) {q q' p : Y → ℝ} {ν : Measure Y}
    (hqm : Measurable q) (hq'm : Measurable q') (hpm : Measurable p)
    (hq : ∀ y, 0 < q y) (hq' : ∀ y, 0 < q' y) (hp : ∀ y, 0 ≤ p y)
    (hq_int : Integrable q ν) (hq'_int : Integrable q' ν) (hp_int : Integrable p ν)
    (hq_one : ∫ y, q y ∂ν = 1) (hq'_one : ∫ y, q' y ∂ν = 1)
    (hfin : unnormAlphaDiv α q' p ν < ⊤)
    (hint : Integrable
      (fun y ↦ (alphaGeoTilt α q' p y + b * q' y) * Real.log (q y / q' y)) ν)
    (hreg : 0 ≤ ∫ y, (alphaGeoTilt α q' p y + b * q' y) * Real.log (q y / q' y) ∂ν) :
    alphaLogSurrogate α q q' p ν ≤ 0 := by
  refine alphaLogSurrogate_nonpos_of_reg_logRatio_nonneg hα hb hqm hq'm hpm hq hq' hp
    hq_int hq'_int hp_int hq_one hq'_one hfin ?_
  rw [erealIntegral_eq_coe_integral hint]
  exact EReal.coe_nonneg.2 hreg

/-- Mean-field coordinate decoupling: maximizing a weighted log-ratio integral over a product
factorization $\prod_{i=0}^{L-1} k_i(\theta_i, y)$ on a product domain $\prod_i S_i$ is equivalent
to maximizing each coordinate integral over $S_i$ independently. -/
theorem isMaxOn_product_logRatio_iff {L : ℕ} {T : Fin L → Type*}
    {S : ∀ i : Fin L, Set (T i)} {w : Y → ℝ} {k : ∀ i : Fin L, T i → Y → ℝ}
    {θ₀ θ : ∀ i : Fin L, T i} {ν : Measure Y}
    (hθ : θ ∈ Set.pi Set.univ S)
    (hk_pos : ∀ i, ∀ t ∈ S i, ∀ y, 0 < k i t y)
    (hk₀_pos : ∀ i y, 0 < k i (θ₀ i) y)
    (hint : ∀ i, ∀ t ∈ S i, Integrable (fun y ↦ w y * Real.log (k i t y / k i (θ₀ i) y)) ν) :
    IsMaxOn (fun θ' : ∀ i, T i ↦
        ∫ y, w y * Real.log ((∏ i, k i (θ' i) y) / (∏ i, k i (θ₀ i) y)) ∂ν)
      (Set.pi Set.univ S) θ ↔
      ∀ i : Fin L, IsMaxOn (fun t : T i ↦ ∫ y, w y * Real.log (k i t y / k i (θ₀ i) y) ∂ν)
        (S i) (θ i) := by
  have hdecomp : ∀ θ' ∈ Set.pi Set.univ S,
      ∫ y, w y * Real.log ((∏ i, k i (θ' i) y) / (∏ i, k i (θ₀ i) y)) ∂ν =
        ∑ i, ∫ y, w y * Real.log (k i (θ' i) y / k i (θ₀ i) y) ∂ν := by
    intro θ' hθ'
    have hpt : (fun y ↦ w y * Real.log ((∏ i, k i (θ' i) y) / (∏ i, k i (θ₀ i) y))) =
        fun y ↦ ∑ i, w y * Real.log (k i (θ' i) y / k i (θ₀ i) y) := by
      funext y
      rw [← Finset.prod_div_distrib, Real.log_prod fun i _ ↦
        (div_pos (hk_pos i (θ' i) (hθ' i (Set.mem_univ i)) y) (hk₀_pos i y)).ne', Finset.mul_sum]
    rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ hint i (θ' i) (hθ' i (Set.mem_univ i))]
  constructor
  · intro hmax i t ht
    classical
    let θ' : ∀ j : Fin L, T j := Function.update θ i t
    have hθ' : θ' ∈ Set.pi Set.univ S := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa [θ'] using ht
      · simpa [θ', hji] using hθ j (Set.mem_univ j)
    have hle : ∫ y, w y * Real.log ((∏ j, k j (θ' j) y) / (∏ j, k j (θ₀ j) y)) ∂ν ≤
        ∫ y, w y * Real.log ((∏ j, k j (θ j) y) / (∏ j, k j (θ₀ j) y)) ∂ν := hmax hθ'
    rw [hdecomp θ' hθ', hdecomp θ hθ] at hle
    have hdiff :
        (∑ j, ∫ y, w y * Real.log (k j (θ' j) y / k j (θ₀ j) y) ∂ν) -
          (∑ j, ∫ y, w y * Real.log (k j (θ j) y / k j (θ₀ j) y) ∂ν) =
          (∫ y, w y * Real.log (k i t y / k i (θ₀ i) y) ∂ν) -
            (∫ y, w y * Real.log (k i (θ i) y / k i (θ₀ i) y) ∂ν) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [θ']
      · intro j _ hji; simp [θ', hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    change ∫ y, w y * Real.log (k i t y / k i (θ₀ i) y) ∂ν ≤
      ∫ y, w y * Real.log (k i (θ i) y / k i (θ₀ i) y) ∂ν
    linarith
  · intro hcoord θ' hθ'
    change ∫ y, w y * Real.log ((∏ i, k i (θ' i) y) / (∏ i, k i (θ₀ i) y)) ∂ν ≤
      ∫ y, w y * Real.log ((∏ i, k i (θ i) y) / (∏ i, k i (θ₀ i) y)) ∂ν
    rw [hdecomp θ' hθ', hdecomp θ hθ]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i (hθ' i (Set.mem_univ i))

end DescentAndDecoupling

/-! ### Non-vacuity witness -/

section Witnesses

/-- Explicit two-point witness on `Bool` with counting measure demonstrating a strictly negative
log-ratio surrogate and strict descent of `unnormAlphaDiv` for $\alpha = 1 / 2$. -/
theorem exists_bool_alphaSurrogate_strict_descent :
    ∃ (α : ℝ) (q₁ q₀ p : Bool → ℝ),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ b, 0 < q₁ b) ∧ (∀ b, 0 < q₀ b) ∧ (∀ b, 0 < p b) ∧
      (∫ b, q₁ b ∂Measure.count = 1) ∧ (∫ b, q₀ b ∂Measure.count = 1) ∧
      (∫ b, p b ∂Measure.count = 1) ∧
      alphaLogSurrogate α q₁ q₀ p Measure.count < 0 ∧
      unnormAlphaDiv α q₁ p Measure.count < unnormAlphaDiv α q₀ p Measure.count := by
  let q₀ : Bool → ℝ := fun _ ↦ 1 / 2
  let q₁ : Bool → ℝ := fun b ↦ if b then 4 / 5 else 1 / 5
  let p : Bool → ℝ := q₁
  have hq₁_pos : ∀ b, 0 < q₁ b := fun b ↦ by cases b <;> norm_num [q₁]
  have hq₀_pos : ∀ b, 0 < q₀ b := fun _ ↦ by norm_num [q₀]
  have hp_pos : ∀ b, 0 < p b := hq₁_pos
  have hint : Integrable (alphaLogSurrogateIntegrand (1 / 2) q₁ q₀ p) Measure.count :=
    Integrable.of_finite
  have hsurr_coe : alphaLogSurrogate (1 / 2) q₁ q₀ p Measure.count =
      ((∫ b, alphaLogSurrogateIntegrand (1 / 2) q₁ q₀ p b ∂Measure.count : ℝ) : EReal) := by
    rw [alphaLogSurrogate_def, erealIntegral_eq_coe_integral hint]
  have hsurr_real : ∫ b, alphaLogSurrogateIntegrand (1 / 2) q₁ q₀ p b ∂Measure.count < 0 := by
    rw [integral_count, Fintype.sum_bool]
    simp only [alphaLogSurrogateIntegrand_apply, alphaGeoTilt_apply, q₀, q₁, p,
      ite_true, Bool.false_eq_true, ite_false]
    have hsqrt : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ (1 - 1 / 2 : ℝ) =
        2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (1 - 1 / 2 : ℝ)) := by
      have h4r : (4 : ℝ) ^ (1 - 1 / 2 : ℝ) = 2 := by
        rw [show (1 - 1 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show (4 / 5 : ℝ) = 4 * (1 / 5) by norm_num,
        Real.mul_rpow (by norm_num) (by norm_num), h4r]; ring
    set c := (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (1 - 1 / 2 : ℝ)
    have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (by norm_num) _)
    rw [hsqrt]
    have hlog : Real.log (125 / 128 : ℝ) =
        -(2 * Real.log (4 / 5 / (1 / 2)) + Real.log (1 / 5 / (1 / 2))) := by
      rw [show (4 / 5 / (1 / 2) : ℝ) = 8 / 5 by norm_num,
        show (1 / 5 / (1 / 2) : ℝ) = 2 / 5 by norm_num,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
        ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_inv]
      congr 1; norm_num
    have hcalc : (2 * c / (1 / 2 - 1)) * Real.log (4 / 5 / (1 / 2)) +
        (c / (1 / 2 - 1)) * Real.log (1 / 5 / (1 / 2)) = 2 * c * Real.log (125 / 128) := by
      rw [hlog]; ring
    rw [hcalc]
    exact mul_neg_of_pos_of_neg (by linarith) (Real.log_neg (by norm_num) (by norm_num))
  have hsurr_lt : alphaLogSurrogate (1 / 2) q₁ q₀ p Measure.count < 0 := by
    rw [hsurr_coe, EReal.coe_neg']; exact hsurr_real
  refine ⟨1 / 2, q₁, q₀, p, by norm_num, hq₁_pos, hq₀_pos, hp_pos, ?_, ?_, ?_, hsurr_lt, ?_⟩
  · rw [integral_count, Fintype.sum_bool]; norm_num [q₁]
  · rw [integral_count, Fintype.sum_bool]; norm_num [q₀]
  · rw [integral_count, Fintype.sum_bool]; norm_num [p, q₁]
  · have hp_nn : ∀ b, 0 ≤ p b := fun b ↦ (hp_pos b).le
    have hfin : unnormAlphaDiv (1 / 2) q₀ p Measure.count < ⊤ :=
      unnormAlphaDiv_lt_top_of_Ioo (by norm_num) (by norm_num) (measurable_of_finite q₀)
        (measurable_of_finite p) (fun b ↦ (hq₀_pos b).le) hp_nn Integrable.of_finite
        Integrable.of_finite
    have hne_bot : unnormAlphaDiv (1 / 2) q₀ p Measure.count ≠ ⊥ :=
      unnormAlphaDiv_ne_bot (1 / 2) (fun b ↦ (hq₀_pos b).le) hp_nn
        Integrable.of_finite Integrable.of_finite
    have hmaj := unnormAlphaDiv_le_alphaLogSurrogate_add ⟨by norm_num, by norm_num⟩
      (measurable_of_finite q₁) (measurable_of_finite q₀) (measurable_of_finite p)
      hq₁_pos hq₀_pos hp_nn Integrable.of_finite Integrable.of_finite Integrable.of_finite hfin
    set d := (unnormAlphaDiv (1 / 2) q₀ p Measure.count).toReal
    have hd : unnormAlphaDiv (1 / 2) q₀ p Measure.count = (d : EReal) :=
      (EReal.coe_toReal hfin.ne hne_bot).symm
    refine hmaj.trans_lt ?_
    rw [hsurr_coe, hd, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith

end Witnesses

end InformationTheory
