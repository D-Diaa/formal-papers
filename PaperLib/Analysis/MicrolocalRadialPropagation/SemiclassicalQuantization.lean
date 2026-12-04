module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalCalderon
public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalSymbolClass
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Uniform Sobolev Boundedness for Right-Quantized Semiclassical Symbols

We define the right-quantized Fourier representation `fourierOpR b v ζ`, prove its exact
integration-by-parts identities against `coordDerivOp` and `listCoordDerivOp`, and establish
uniform-in-$h \in (0, 1]$ $H^s \to H^{s - m}$ boundedness for `fourierOpR (scaleX h b)` for all
real orders $s, m \in \mathbb{R}$ via `exists_opL_L2_bound` and `sobolev_interpolation_of_int`.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.fourierOpR`: right-quantized Fourier representation on
  Schwartz space, with unfolding identity `fourierOpR_def`, bilinearity (`fourierOpR_add_sym`,
  `fourierOpR_sub_sym`, `fourierOpR_smul_sym`, `fourierOpR_zero_sym`, `fourierOpR_add_fun`,
  `fourierOpR_smul_fun`), spatial specialization `fourierOpR_ofSpatial`, and frequency continuity
  `continuous_fourierOpR`.
- `Microlocal.SemiclassicalAnalysis.fourierOpR_coordDerivOp`,
  `Microlocal.SemiclassicalAnalysis.fourierOpR_scaleX_coordDerivOp`,
  `Microlocal.SemiclassicalAnalysis.fourierOpR_scaleX_listCoordDerivOp`: exact one-step and
  multi-index integration-by-parts identities commuting coordinate derivatives through
  `fourierOpR` and `fourierOpR (scaleX h b)`.
- `Microlocal.SemiclassicalAnalysis.exists_fourierOpR_sobolev_bound`: uniform-in-$h \in (0, 1]$
  $H^s \to H^{s - m}$ boundedness of `fourierOpR (scaleX h b)` for all real orders $s, m$ and
  every $b \in S^m_{1,0}(\mathbb{R}^d \times \mathbb{R}^d)$.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset ContinuousLinearMap Set Filter
open scoped SchwartzMap RealInnerProductSpace ENNReal NNReal ContDiff Topology

namespace Microlocal

namespace SemiclassicalAnalysis

section FourierOpR

variable {d : ℕ}
/-- Right-quantized Fourier representation on Schwartz space:
`fourierOpR b v ζ = ∫ y, exp(-2πi ⟪y, ζ⟫) b(y, 2π ζ) v(y) dy`. -/
@[expose] def fourierOpR (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (ζ : TauCeti.CoordinateSpace d) : ℂ :=
  ∫ y : TauCeti.CoordinateSpace d,
    (𝐞 (-⟪y, ζ⟫) : ℂ) * b (y, (2 * π) • ζ) * v y

/-- Unfolding identity for the right-quantized Fourier representation `fourierOpR`. -/
lemma fourierOpR_def (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (ζ : TauCeti.CoordinateSpace d) :
    fourierOpR b v ζ =
      ∫ y : TauCeti.CoordinateSpace d, (𝐞 (-⟪y, ζ⟫) : ℂ) * b (y, (2 * π) • ζ) * v y := rfl

/-- Additivity of `fourierOpR` in the symbol argument for uniform symbols `a` and `b`. -/
lemma fourierOpR_add_sym (a b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    {ma mb : ℝ} (ha : IsUnifSymbol ma a) (hb : IsUnifSymbol mb b)
    (v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (ζ : TauCeti.CoordinateSpace d) :
    fourierOpR (a + b) v ζ = fourierOpR a v ζ + fourierOpR b v ζ := by
  have hint : ∀ {m : ℝ} {c : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ},
      IsUnifSymbol m c →
      Integrable (fun y : TauCeti.CoordinateSpace d ↦
        (𝐞 (-⟪y, ζ⟫) : ℂ) * c (y, (2 * π) • ζ) * v y) volume := by
    intro m c hc
    obtain ⟨C, hC, hbd⟩ := hc.2 [] []
    refine (v.integrable.norm.const_mul (C * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2))).mono' ?_
      (.of_forall fun y ↦ ?_)
    · exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg)).mul
        (hc.1.continuous.comp (continuous_id.prodMk continuous_const))).mul
        v.continuous |>.aestronglyMeasurable
    · simp only [norm_mul, Circle.norm_coe, one_mul]
      have h0 := hbd y ((2 * π) • ζ)
      rw [TauCeti.mixedDeriv_nil_nil] at h0
      simp only [List.length_nil, CharP.cast_eq_zero, sub_zero] at h0
      exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
  unfold fourierOpR
  have hfn : (fun y : TauCeti.CoordinateSpace d ↦
      (𝐞 (-⟪y, ζ⟫) : ℂ) * (a + b) (y, (2 * π) • ζ) * v y) =
      (fun y ↦ (𝐞 (-⟪y, ζ⟫) : ℂ) * a (y, (2 * π) • ζ) * v y +
        (𝐞 (-⟪y, ζ⟫) : ℂ) * b (y, (2 * π) • ζ) * v y) := by
    funext y; simp only [Pi.add_apply]; ring
  rw [hfn, integral_add (hint ha) (hint hb)]

/-- Subtractivity of `fourierOpR` in the symbol argument for uniform symbols `a` and `b`. -/
lemma fourierOpR_sub_sym (a b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    {ma mb : ℝ} (ha : IsUnifSymbol ma a) (hb : IsUnifSymbol mb b)
    (v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (ζ : TauCeti.CoordinateSpace d) :
    fourierOpR (a - b) v ζ = fourierOpR a v ζ - fourierOpR b v ζ := by
  have h1 := fourierOpR_add_sym a (-b) ha hb.neg v ζ
  have hneg : fourierOpR (-b) v ζ = -fourierOpR b v ζ := by
    unfold fourierOpR
    rw [← integral_neg]
    congr 1; funext y; simp only [Pi.neg_apply]; ring
  rw [sub_eq_add_neg, h1, hneg, sub_eq_add_neg]

/-- Complex homogeneity of `fourierOpR` in the symbol argument. -/
lemma fourierOpR_smul_sym (c : ℂ)
    (a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (ζ : TauCeti.CoordinateSpace d) :
    fourierOpR (c • a) v ζ = c * fourierOpR a v ζ := by
  unfold fourierOpR
  rw [← integral_const_mul]
  congr 1; funext y; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Vanishing of `fourierOpR` on the zero symbol. -/
@[simp] lemma fourierOpR_zero_sym (v : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (ζ : TauCeti.CoordinateSpace d) :
    fourierOpR (0 : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) v ζ = 0 := by
  simp [fourierOpR]

/-- A purely spatial $C_b^\infty$ symbol acts under `fourierOpR` as the Fourier transform of
pointwise multiplication `SchwartzMap.smulLeftCLM ℂ f v`. -/
lemma fourierOpR_ofSpatial {f : TauCeti.CoordinateSpace d → ℂ} (hf : IsCbSmooth f)
    (v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (ζ : TauCeti.CoordinateSpace d) :
    fourierOpR (fun p ↦ f p.1) v ζ = 𝓕 (SchwartzMap.smulLeftCLM ℂ f v) ζ := by
  unfold fourierOpR
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  congr 1; funext y
  rw [Circle.smul_def, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply hf.hasTemperateGrowth, smul_eq_mul, mul_assoc]

/-- Additivity of `fourierOpR b` in the Schwartz function argument for a uniform symbol `b`. -/
lemma fourierOpR_add_fun {m : ℝ}
    {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hb : IsUnifSymbol m b) (v₁ v₂ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (ζ : TauCeti.CoordinateSpace d) :
    fourierOpR b (v₁ + v₂) ζ = fourierOpR b v₁ ζ + fourierOpR b v₂ ζ := by
  have hint : ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      Integrable (fun y : TauCeti.CoordinateSpace d ↦
        (𝐞 (-⟪y, ζ⟫) : ℂ) * b (y, (2 * π) • ζ) * v y) volume := fun v ↦ by
    obtain ⟨C, hC, hbd⟩ := hb.2 [] []
    refine (v.integrable.norm.const_mul (C * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2))).mono' ?_
      (.of_forall fun y ↦ ?_)
    · exact (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg)).mul
        (hb.1.continuous.comp (continuous_id.prodMk continuous_const))).mul
        v.continuous).aestronglyMeasurable
    · simp only [norm_mul, Circle.norm_coe, one_mul]
      have h0 := hbd y ((2 * π) • ζ)
      rw [TauCeti.mixedDeriv_nil_nil] at h0
      simp only [List.length_nil, CharP.cast_eq_zero, sub_zero] at h0
      exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
  unfold fourierOpR
  have hfn : (fun y : TauCeti.CoordinateSpace d ↦
      (𝐞 (-⟪y, ζ⟫) : ℂ) * b (y, (2 * π) • ζ) * (v₁ + v₂) y) =
      (fun y ↦ (𝐞 (-⟪y, ζ⟫) : ℂ) * b (y, (2 * π) • ζ) * v₁ y +
        (𝐞 (-⟪y, ζ⟫) : ℂ) * b (y, (2 * π) • ζ) * v₂ y) := by
    funext y; simp only [add_apply]; ring
  rw [hfn, integral_add (hint v₁) (hint v₂)]

/-- Complex homogeneity of `fourierOpR b` in the Schwartz function argument. -/
lemma fourierOpR_smul_fun
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (c : ℂ) (v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (ζ : TauCeti.CoordinateSpace d) :
    fourierOpR b (c • v) ζ = c * fourierOpR b v ζ := by
  unfold fourierOpR
  rw [← integral_const_mul]
  congr 1; funext y; simp only [smul_apply, smul_eq_mul]; ring

/-- Continuity of `fourierOpR b v` in the frequency variable for every uniform symbol `b` and
Schwartz function `v`. -/
lemma continuous_fourierOpR {m : ℝ}
    {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hb : IsUnifSymbol m b) (v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    Continuous (fourierOpR b v) := by
  rw [continuous_iff_continuousAt]
  intro ζ₀
  obtain ⟨C, hC, hbd⟩ := hb.2 [] []
  let M : ℝ := C * max ((1 + (2 * π * (‖ζ₀‖ + 1)) ^ 2) ^ (m / 2)) 1
  have hM : 0 ≤ M := mul_nonneg hC (le_max_of_le_right zero_le_one)
  refine continuousAt_of_dominated (bound := fun y ↦ M * ‖v y‖) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun ζ ↦ ?_
    exact (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const).neg)).mul
      (hb.1.continuous.comp (continuous_id.prodMk continuous_const))).mul
      v.continuous).aestronglyMeasurable
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds ζ₀ zero_lt_one) fun ζ hζ ↦
      Filter.Eventually.of_forall fun y ↦ ?_
    simp only [norm_mul, Circle.norm_coe, one_mul]
    have h0 := hbd y ((2 * π) • ζ)
    rw [TauCeti.mixedDeriv_nil_nil] at h0
    simp only [List.length_nil, CharP.cast_eq_zero, sub_zero] at h0
    have hζ_norm : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
      have h1 : ‖ζ - ζ₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
      calc ‖ζ‖ = ‖(ζ - ζ₀) + ζ₀‖ := by simp
        _ ≤ ‖ζ - ζ₀‖ + ‖ζ₀‖ := norm_add_le _ _
        _ ≤ ‖ζ₀‖ + 1 := by linarith
    have hpow : (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) ≤
        max ((1 + (2 * π * (‖ζ₀‖ + 1)) ^ 2) ^ (m / 2)) 1 := by
      rcases le_total 0 (m / 2) with hm | hm
      · refine le_trans ?_ (le_max_left _ _)
        refine Real.rpow_le_rpow (by positivity) ?_ hm
        rw [norm_smul, Real.norm_of_nonneg two_pi_pos.le]
        gcongr
      · refine le_trans ?_ (le_max_right _ _)
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖(2 * π) • ζ‖]) hm
    exact mul_le_mul_of_nonneg_right
      (h0.trans (mul_le_mul_of_nonneg_left hpow hC)) (norm_nonneg _)
  · exact v.integrable.norm.const_mul M
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    exact (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.inner continuous_id).neg)).mul
      (hb.1.continuous.comp (continuous_const.prodMk (continuous_id.const_smul (2 * π))))).mul
      continuous_const).continuousAt

/-- Extract a uniform-in-`h ∈ (0, 1]` Calderón-Vaillancourt `L²` operator for the conjugated
rescaled symbol `fun p ↦ conj (scaleX h c p)` of an order-0 uniform symbol `c`. -/
private lemma exists_opL_of_unifSymbol_zero
    {c : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hc : IsUnifSymbol 0 c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      (∀ y ξ, ‖scaleX h c (y, ξ)‖ ≤ M) ∧
      ∃ T : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ]
            Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
        ‖T‖ ≤ cvConst d * M ∧
        ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
          (T (w.toLp 2) : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
            opLValue (fun p ↦ starRingEnd ℂ (scaleX h c p)) w := by
  choose K hK_nn hK_bd using hc.2
  let Mx : ℕ → ℝ := fun p ↦ ∑ r : Fin p → Fin d, K (List.ofFn r) []
  let Mξ : ℕ → ℝ := fun p ↦ ∑ r : Fin p → Fin d, K [] (List.ofFn r)
  let M : ℝ := ∑ p ∈ Finset.range (4 * d + 1), (Mx p + Mξ p)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun p _ ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ hK_nn _ _) (Finset.sum_nonneg fun _ _ ↦ hK_nn _ _)
  refine ⟨M, hM_nn, fun h hh ↦ ?_⟩
  let ch := scaleX h c
  let a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ := fun p ↦ starRingEnd ℂ (ch p)
  have hch_cd : ContDiff ℝ ∞ ch := contDiff_scaleX hc.1 h
  have ha_cd : ContDiff ℝ ∞ a := Complex.conjCLE.contDiff.comp hch_cd
  have hM_x : ∀ p ≤ 4 * d, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a (y, ξ)) x‖ ≤ M := fun p hp x ξ ↦ by
    have hcdy : ContDiff ℝ p (fun y ↦ a (y, ξ)) :=
      (ha_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have h1 := TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hcdy x
    calc ‖iteratedFDeriv ℝ p (fun y ↦ a (y, ξ)) x‖
        ≤ ∑ r : Fin p → Fin d,
            ‖TauCeti.coordinateDeriv (List.ofFn r) (fun y ↦ a (y, ξ)) x‖ := h1
      _ ≤ Mx p := Finset.sum_le_sum fun r _ ↦ by
          have hconj : TauCeti.coordinateDeriv (List.ofFn r) (fun y ↦ a (y, ξ)) x =
              starRingEnd ℂ (TauCeti.mixedDeriv (List.ofFn r) [] ch x ξ) := by
            rw [TauCeti.mixedDeriv_def]
            simp_rw [TauCeti.coordinateDeriv_nil]
            exact Complex.conjCLE.toContinuousLinearMap.coordinateDeriv_comp_left (List.ofFn r)
              ((hch_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)) x
          rw [hconj, Complex.norm_conj, mixedDeriv_scaleX hc.1 h, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg hh.1.le _)]
          have hpow : h ^ (List.ofFn r).length ≤ 1 := pow_le_one₀ hh.1.le hh.2
          have hbd := hK_bd (List.ofFn r) [] (h • x) ξ
          simp only [List.length_nil, CharP.cast_eq_zero, sub_zero, zero_div, Real.rpow_zero,
            mul_one] at hbd
          calc h ^ (List.ofFn r).length * ‖TauCeti.mixedDeriv (List.ofFn r) [] c (h • x) ξ‖
              ≤ 1 * K (List.ofFn r) [] := mul_le_mul hpow hbd (norm_nonneg _) zero_le_one
            _ = K (List.ofFn r) [] := one_mul _
      _ ≤ Mx p + Mξ p := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hK_nn _ _)
      _ ≤ M := Finset.single_le_sum
          (f := fun q ↦ Mx q + Mξ q)
          (fun q _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ hK_nn _ _)
            (Finset.sum_nonneg fun _ _ ↦ hK_nn _ _))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hp))
  have hM_ξ : ∀ p ≤ 4 * d, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun η ↦ a (x, η)) ξ‖ ≤ M := fun p hp x ξ ↦ by
    have hcdξ : ContDiff ℝ p (fun η ↦ a (x, η)) :=
      (ha_cd.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
    have h1 := TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hcdξ ξ
    calc ‖iteratedFDeriv ℝ p (fun η ↦ a (x, η)) ξ‖
        ≤ ∑ r : Fin p → Fin d,
            ‖TauCeti.coordinateDeriv (List.ofFn r) (fun η ↦ a (x, η)) ξ‖ := h1
      _ ≤ Mξ p := Finset.sum_le_sum fun r _ ↦ by
          have hconj : TauCeti.coordinateDeriv (List.ofFn r) (fun η ↦ a (x, η)) ξ =
              starRingEnd ℂ (TauCeti.mixedDeriv [] (List.ofFn r) ch x ξ) := by
            rw [TauCeti.mixedDeriv_def, TauCeti.coordinateDeriv_nil]
            exact Complex.conjCLE.toContinuousLinearMap.coordinateDeriv_comp_left (List.ofFn r)
              ((hch_cd.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) ξ
          rw [hconj, Complex.norm_conj, mixedDeriv_scaleX hc.1 h]
          simp only [List.length_nil, pow_zero, one_smul]
          have hbd := hK_bd [] (List.ofFn r) (h • x) ξ
          have hrp : (1 + ‖ξ‖ ^ 2) ^ ((0 - ((List.ofFn r).length : ℝ)) / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖])
              (div_nonpos_of_nonpos_of_nonneg (by simp) zero_le_two)
          exact hbd.trans (by simpa using mul_le_mul_of_nonneg_left hrp (hK_nn [] (List.ofFn r)))
      _ ≤ Mx p + Mξ p := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ hK_nn _ _)
      _ ≤ M := Finset.single_le_sum
          (f := fun q ↦ Mx q + Mξ q)
          (fun q _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ hK_nn _ _)
            (Finset.sum_nonneg fun _ _ ↦ hK_nn _ _))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hp))
  have hch_bd : ∀ y ξ, ‖ch (y, ξ)‖ ≤ M := fun y ξ ↦ by
    have h0 := hM_x 0 (Nat.zero_le _) y ξ
    simpa [a, norm_iteratedFDeriv_zero] using h0
  have h4d_le' : (4 : WithTop ℕ∞) * (d : WithTop ℕ∞) ≤ (∞ : ℕ∞ω) := by
    have h4d : (((4 * d : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h4d
  exact ⟨hch_bd, exists_opL_L2_bound a ha_cd.continuous
    (fun ξ ↦ (ha_cd.comp (contDiff_id.prodMk contDiff_const)).of_le h4d_le')
    (fun x ↦ (ha_cd.comp (contDiff_const.prodMk contDiff_id)).of_le h4d_le')
    hM_nn hM_x hM_ξ⟩

/-- Identify an `L²` function `f` a.e. with `fourierOpR ch v` from pairing against all Schwartz
functions when `ch` is a bounded order-0 uniform symbol. -/
private lemma fourierOpR_ae_eq_of_pairing
    {ch : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hch_sym : IsUnifSymbol 0 ch) {M : ℝ} (hM_nn : 0 ≤ M) (hch_bd : ∀ y ξ, ‖ch (y, ξ)‖ ≤ M)
    (v : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)))
    (hpair : ∀ g : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ∫ ζ : TauCeti.CoordinateSpace d,
        starRingEnd ℂ (g ζ) * (f : TauCeti.CoordinateSpace d → ℂ) ζ =
      ∫ ζ : TauCeti.CoordinateSpace d,
        starRingEnd ℂ (g ζ) * fourierOpR ch v ζ) :
    (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume] fourierOpR ch v := by
  let ψ : TauCeti.CoordinateSpace d → ℂ := jWeight 1 (-(2 * (d : ℝ) + 2))
  have hψ_tg : ψ.HasTemperateGrowth := hasTemperateGrowth_jWeight 1 _
  have hψ_real : ∀ ζ, starRingEnd ℂ (ψ ζ) = ψ ζ := fun ζ ↦ by
    dsimp only [ψ]; rw [jWeight_def]; exact Complex.conj_ofReal _
  have hψ_ne : ∀ ζ, ψ ζ ≠ 0 := fun ζ ↦ by
    dsimp only [ψ]; rw [jWeight_def]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hψ_le1 : ∀ ζ, ‖ψ ζ‖ ≤ 1 := fun ζ ↦ by
    dsimp only [ψ]; rw [jWeight_def, one_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ζ‖])
      (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hψ_memLp : MemLp ψ 2 (volume : Measure (TauCeti.CoordinateSpace d)) := by
    have h2 : Integrable (fun ζ : TauCeti.CoordinateSpace d ↦
        ((1 + ‖ζ‖ ^ 2) ^ (-(2 * (d : ℝ) + 2) / 2)) ^ 2) volume := by
      have hpow : ∀ ζ : TauCeti.CoordinateSpace d,
          ((1 + ‖ζ‖ ^ 2) ^ (-(2 * (d : ℝ) + 2) / 2)) ^ 2 =
            (1 + ‖ζ‖ ^ 2) ^ (-((2 * d + 2 : ℕ) : ℝ)) := fun ζ ↦ by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      simp_rw [hpow]
      have hle : ∀ ζ : TauCeti.CoordinateSpace d,
          (1 + ‖ζ‖ ^ 2) ^ (-((2 * d + 2 : ℕ) : ℝ)) ≤
            2 ^ (d + 1 : ℝ) * (1 + ‖ζ‖) ^ (-(d + 1 : ℝ)) := fun ζ ↦ by
        have h1z : (1 + ‖ζ‖) ^ (d + 1 : ℝ) ≤ (2 * (1 + ‖ζ‖ ^ 2)) ^ (d + 1 : ℝ) := by
          have hsq : 1 + ‖ζ‖ ≤ 2 * (1 + ‖ζ‖ ^ 2) := by
            nlinarith [sq_nonneg (‖ζ‖ - 1), norm_nonneg ζ]
          exact Real.rpow_le_rpow (by positivity) hsq (by positivity)
        have h2p : (1 + ‖ζ‖ ^ 2) ^ (d + 1 : ℝ) ≤ (1 + ‖ζ‖ ^ 2) ^ ((2 * d + 2 : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ζ‖]) ?_
          push_cast; linarith
        have hcomb : (1 + ‖ζ‖) ^ (d + 1 : ℝ) ≤
            2 ^ (d + 1 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ ((2 * d + 2 : ℕ) : ℝ) := by
          calc (1 + ‖ζ‖) ^ (d + 1 : ℝ)
              ≤ (2 * (1 + ‖ζ‖ ^ 2)) ^ (d + 1 : ℝ) := h1z
            _ = 2 ^ (d + 1 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (d + 1 : ℝ) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ ≤ 2 ^ (d + 1 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ ((2 * d + 2 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left h2p (by positivity)
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        have ha : 0 < (1 + ‖ζ‖) ^ (d + 1 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
        have hb : 0 < (1 + ‖ζ‖ ^ 2) ^ ((2 * d + 2 : ℕ) : ℝ) :=
          Real.rpow_pos_of_pos (by positivity) _
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hb ha, one_mul]
        exact hcomb
      refine ((integrable_one_add_norm (E := TauCeti.CoordinateSpace d)
        (r := (d + 1 : ℝ)) (by simp)).const_mul (2 ^ (d + 1 : ℝ))).mono' ?_
        (.of_forall fun ζ ↦ ?_)
      · exact ((continuous_const.add (continuous_norm.pow 2)).rpow_const
          fun ζ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ζ‖ ^ 2).ne').aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact hle ζ
    refine (memLp_two_iff_integrable_sq_norm hψ_tg.1.continuous.aestronglyMeasurable).2 ?_
    refine h2.congr (.of_forall fun ζ ↦ ?_)
    dsimp only [ψ]; rw [jWeight_def, one_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hF_bd : ∀ ζ, ‖fourierOpR ch v ζ‖ ≤ M * ∫ y, ‖v y‖ := fun ζ ↦ by
    unfold fourierOpR
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (v.integrable.norm.const_mul M) (.of_forall fun y ↦ ?_)
    simp only [norm_mul, Circle.norm_coe, one_mul]
    exact mul_le_mul_of_nonneg_right (hch_bd y ((2 * π) • ζ)) (norm_nonneg _)
  have hψF_memLp : MemLp (fun ζ ↦ ψ ζ * fourierOpR ch v ζ) 2 volume := by
    have hcont := hψ_tg.1.continuous.mul (continuous_fourierOpR hch_sym v)
    have hMv_nn : 0 ≤ M * ∫ y, ‖v y‖ :=
      mul_nonneg hM_nn (integral_nonneg fun _ ↦ norm_nonneg _)
    refine (hψ_memLp.const_mul ((M * ∫ y, ‖v y‖ : ℝ) : ℂ)).mono
      hcont.aestronglyMeasurable (.of_forall fun ζ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hMv_nn,
      mul_comm (M * ∫ y, ‖v y‖)]
    exact mul_le_mul_of_nonneg_left (hF_bd ζ) (norm_nonneg _)
  let hLp : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
    mulBoundedLp ψ hψ_tg.1.continuous.aestronglyMeasurable hψ_le1 f -
      hψF_memLp.toLp (fun ζ ↦ ψ ζ * fourierOpR ch v ζ)
  have hinner_zero : ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      inner ℂ (u.toLp 2) hLp = 0 := fun u ↦ by
    rw [L2.inner_def]
    have hcongr : ∫ ζ : TauCeti.CoordinateSpace d,
          inner ℂ ((u.toLp 2 : TauCeti.CoordinateSpace d → ℂ) ζ)
            ((hLp : TauCeti.CoordinateSpace d → ℂ) ζ) =
        ∫ ζ : TauCeti.CoordinateSpace d,
          (starRingEnd ℂ ((SchwartzMap.smulLeftCLM ℂ ψ u) ζ) *
            (f : TauCeti.CoordinateSpace d → ℂ) ζ -
          starRingEnd ℂ ((SchwartzMap.smulLeftCLM ℂ ψ u) ζ) * fourierOpR ch v ζ) := by
      refine integral_congr_ae ?_
      filter_upwards [u.coeFn_toLp 2, Lp.coeFn_sub
        (mulBoundedLp ψ hψ_tg.1.continuous.aestronglyMeasurable hψ_le1 f)
        (hψF_memLp.toLp _), mulBoundedLp_coeFn ψ _ _ f, hψF_memLp.coeFn_toLp]
        with ζ h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, h4, RCLike.inner_apply,
        SchwartzMap.smulLeftCLM_apply_apply hψ_tg, smul_eq_mul, map_mul, hψ_real]
      change (ψ ζ * (f : TauCeti.CoordinateSpace d → ℂ) ζ - ψ ζ * fourierOpR ch v ζ) *
        starRingEnd ℂ (u ζ) = _
      ring
    rw [hcongr]
    have hint1 : Integrable (fun ζ : TauCeti.CoordinateSpace d ↦
        starRingEnd ℂ ((SchwartzMap.smulLeftCLM ℂ ψ u) ζ) *
          (f : TauCeti.CoordinateSpace d → ℂ) ζ) volume := by
      have h1' := ((((SchwartzMap.smulLeftCLM ℂ ψ u).memLp 2 volume).norm).integrable_mul
        (Lp.memLp f).norm)
      refine h1'.mono' ?_ (.of_forall fun ζ ↦ ?_)
      · exact (Complex.conjCLE.continuous.comp
          (SchwartzMap.smulLeftCLM ℂ ψ u).continuous).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable f)
      · rw [norm_mul, Complex.norm_conj]; exact le_rfl
    have hint2 : Integrable (fun ζ : TauCeti.CoordinateSpace d ↦
        starRingEnd ℂ ((SchwartzMap.smulLeftCLM ℂ ψ u) ζ) * fourierOpR ch v ζ) volume := by
      refine ((SchwartzMap.smulLeftCLM ℂ ψ u).integrable.norm.const_mul
        (M * ∫ y, ‖v y‖)).mono' ?_ (.of_forall fun ζ ↦ ?_)
      · exact ((Complex.conjCLE.continuous.comp
          (SchwartzMap.smulLeftCLM ℂ ψ u).continuous).mul
          (continuous_fourierOpR hch_sym v)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_conj, mul_comm (M * ∫ y, ‖v y‖)]
        exact mul_le_mul_of_nonneg_left (hF_bd ζ) (norm_nonneg _)
    rw [integral_sub hint1 hint2, hpair (SchwartzMap.smulLeftCLM ℂ ψ u), sub_self]
  have hhLp_zero : hLp = 0 := by
    have hdense : DenseRange (SchwartzMap.toLpCLM ℝ (E := TauCeti.CoordinateSpace d) ℂ 2 volume) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    have h0 : ∀ x : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)), inner ℂ x hLp = 0 := by
      intro x
      exact congrFun (hdense.equalizer (continuous_id.inner continuous_const) continuous_const
        (funext hinner_zero)) x
    exact inner_self_eq_zero.mp (h0 hLp)
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
    Lp.coeFn_sub (mulBoundedLp ψ hψ_tg.1.continuous.aestronglyMeasurable hψ_le1 f)
      (hψF_memLp.toLp _), mulBoundedLp_coeFn ψ _ _ f, hψF_memLp.coeFn_toLp]
    with ζ h0 hsub hmul hto
  have hz : (hLp : TauCeti.CoordinateSpace d → ℂ) ζ = 0 := by
    rw [hhLp_zero]; exact h0
  rw [hsub, Pi.sub_apply, hmul, hto] at hz
  exact mul_left_cancel₀ (hψ_ne ζ) (sub_eq_zero.mp hz)

/-- Adjoint vector bound in `L²`, isolated to keep typeclass synthesis fast. -/
private lemma fourier_adjoint_aux
    (T : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ]
         Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)))
    (x : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    ∃ w : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
      ‖w‖ ≤ ‖T‖ * ‖x‖ ∧
      ∀ y : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
        inner ℂ (T y) x = inner ℂ y w := by
  refine ⟨ContinuousLinearMap.adjoint T x, ?_, fun y ↦
    (ContinuousLinearMap.adjoint_inner_right T y x).symm⟩
  set w := ContinuousLinearMap.adjoint T x
  by_cases hz : ‖w‖ = 0
  · rw [hz]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hsq : ‖w‖ * ‖w‖ ≤ (‖T‖ * ‖x‖) * ‖w‖ := by
      calc ‖w‖ * ‖w‖ = ‖inner ℂ w w‖ := by
            rw [inner_self_eq_norm_sq_to_K]
            simp [sq]
        _ = ‖inner ℂ (T w) x‖ := by rw [ContinuousLinearMap.adjoint_inner_right]
        _ ≤ ‖T w‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖w‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (T.le_opNorm w) (norm_nonneg _)
        _ = (‖T‖ * ‖x‖) * ‖w‖ := by ring
    exact le_of_mul_le_mul_right hsq hpos

/-- Fourier transform of the `L²`-adjoint image `T^* x`. -/
private lemma exists_fourier_adjoint_apply
    (T : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ]
         Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)))
    (x : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
      ‖f‖ ≤ ‖T‖ * ‖x‖ ∧
      ∀ y : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
        inner ℂ (T y) x = inner ℂ ((Lp.fourierTransformₗᵢ (TauCeti.CoordinateSpace d) ℂ) y) f := by
  obtain ⟨w, hw_norm, hw_inner⟩ := fourier_adjoint_aux T x
  refine ⟨(Lp.fourierTransformₗᵢ (TauCeti.CoordinateSpace d) ℂ) w, ?_, fun y ↦ ?_⟩
  · rwa [(Lp.fourierTransformₗᵢ (TauCeti.CoordinateSpace d) ℂ).norm_map]
  · rw [hw_inner y, (Lp.fourierTransformₗᵢ (TauCeti.CoordinateSpace d) ℂ).inner_map_map]

/-- `L²` inner product of a Schwartz function against an `L²` element as a Bochner integral. -/
private lemma l2_inner_toLp_eq_integral
    (g : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    inner ℂ (g.toLp 2) f =
      ∫ ζ : TauCeti.CoordinateSpace d,
        starRingEnd ℂ (g ζ) * (f : TauCeti.CoordinateSpace d → ℂ) ζ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp 2] with ζ hζ
  rw [hζ, RCLike.inner_apply, mul_comm]

/-- `L²` inner product of an `L²` element identified a.e. with `F` against a Schwartz function. -/
private lemma l2_inner_ae_toLp_eq_integral
    (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)))
    (F : TauCeti.CoordinateSpace d → ℂ) (v : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hf : (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume] F) :
    inner ℂ f (v.toLp 2) =
      ∫ y : TauCeti.CoordinateSpace d, starRingEnd ℂ (F y) * v y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, v.coeFn_toLp 2] with y h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- Fubini pairing identity relating `opLValue (conj ch) (𝓕⁻ g)` and `fourierOpR ch v`. -/
private lemma integral_conj_opLValue_mul
    {ch : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hch_cont : Continuous ch) {M : ℝ} (hch_bd : ∀ y ξ, ‖ch (y, ξ)‖ ≤ M)
    (v g : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ∫ y : TauCeti.CoordinateSpace d,
      starRingEnd ℂ (opLValue (fun p ↦ starRingEnd ℂ (ch p)) (𝓕⁻ g) y) * v y =
    ∫ ζ : TauCeti.CoordinateSpace d,
      starRingEnd ℂ (g ζ) * fourierOpR ch v ζ := by
  have hFw : 𝓕 (𝓕⁻ g) = g := FourierTransform.fourier_fourierInv_eq g
  have hprod_int : Integrable (fun p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦
      starRingEnd ℂ (g p.2) * ((𝐞 (-⟪p.1, p.2⟫) : ℂ) * ch (p.1, (2 * π) • p.2) * v p.1))
      (volume.prod volume) := by
    have hdom : Integrable (fun p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦
        (M * ‖v p.1‖) * ‖g p.2‖) (volume.prod volume) :=
      (v.integrable.norm.const_mul M).mul_prod g.integrable.norm
    refine hdom.mono' ?_ (.of_forall fun p ↦ ?_)
    · exact ((Complex.conjCLE.continuous.comp (g.continuous.comp continuous_snd)).mul
        (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_fst.inner continuous_snd).neg)).mul
          (hch_cont.comp (continuous_fst.prodMk
            (continuous_snd.const_smul (2 * π))))).mul
          (v.continuous.comp continuous_fst))).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]
      have h1 := hch_bd p.1 ((2 * π) • p.2)
      calc ‖g p.2‖ * (‖ch (p.1, (2 * π) • p.2)‖ * ‖v p.1‖)
          ≤ ‖g p.2‖ * (M * ‖v p.1‖) := by gcongr
        _ = M * ‖v p.1‖ * ‖g p.2‖ := by ring
  have hinner_eq : ∀ y : TauCeti.CoordinateSpace d,
      starRingEnd ℂ (opLValue (fun p ↦ starRingEnd ℂ (ch p)) (𝓕⁻ g) y) * v y =
        ∫ ζ : TauCeti.CoordinateSpace d,
          starRingEnd ℂ (g ζ) * ((𝐞 (-⟪y, ζ⟫) : ℂ) * ch (y, (2 * π) • ζ) * v y) := fun y ↦ by
    rw [opLValue_def, ← integral_conj, ← integral_mul_const]
    congr 1; funext ζ
    simp only [map_mul, hFw]
    have hph : starRingEnd ℂ (𝐞 ⟪ζ, y⟫ : ℂ) = (𝐞 (-⟪y, ζ⟫) : ℂ) := by
      rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, real_inner_comm]
    rw [hph, Complex.conj_conj]; ring
  simp_rw [hinner_eq]
  rw [integral_integral_swap hprod_int]
  congr 1; funext ζ
  rw [integral_const_mul]; rfl

/-- Applying the $L^2$ Fourier transform to `𝓕⁻ g` recovers `g` in $L^2$. -/
private lemma fourierTransform_toLp_fourierInv_eq (g : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    (Lp.fourierTransformₗᵢ (TauCeti.CoordinateSpace d) ℂ)
      ((𝓕⁻ g : 𝓢(TauCeti.CoordinateSpace d, ℂ)).toLp 2) = g.toLp 2 := by
  let w : 𝓢(TauCeti.CoordinateSpace d, ℂ) := 𝓕⁻ g
  have hFw : 𝓕 w = g := FourierTransform.fourier_fourierInv_eq g
  have h1 : (Lp.fourierTransformₗᵢ (TauCeti.CoordinateSpace d) ℂ) (w.toLp 2) = (𝓕 w).toLp 2 :=
    SchwartzMap.toLp_fourier_eq w
  exact h1.trans (by rw [hFw])

/-- Pairing equality between the Fourier transform of `T^* v` and `fourierOpR ch v`. -/
private lemma fourierOpR_pairing_eq
    {ch : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hch_cont : Continuous ch) {M : ℝ} (hch_bd : ∀ y ξ, ‖ch (y, ξ)‖ ≤ M)
    (T : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ]
         Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)))
    (hT_ae : ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      (T (w.toLp 2) : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
        opLValue (fun p ↦ starRingEnd ℂ (ch p)) w)
    (v : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)))
    (hf_inner : ∀ y : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
      inner ℂ (T y) (v.toLp 2) =
        inner ℂ ((Lp.fourierTransformₗᵢ (TauCeti.CoordinateSpace d) ℂ) y) f)
    (g : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ∫ ζ : TauCeti.CoordinateSpace d,
      starRingEnd ℂ (g ζ) * (f : TauCeti.CoordinateSpace d → ℂ) ζ =
    ∫ ζ : TauCeti.CoordinateSpace d,
      starRingEnd ℂ (g ζ) * fourierOpR ch v ζ := by
  let w : 𝓢(TauCeti.CoordinateSpace d, ℂ) := 𝓕⁻ g
  let wLp : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) := w.toLp 2
  have hFwLp := fourierTransform_toLp_fourierInv_eq g
  have h2 : inner ℂ (g.toLp 2) f = inner ℂ (T wLp) (v.toLp 2) :=
    (congrArg (fun z ↦ inner ℂ z f) hFwLp.symm).trans (hf_inner wLp).symm
  exact (l2_inner_toLp_eq_integral g f).symm.trans
    (h2.trans ((l2_inner_ae_toLp_eq_integral (T wLp) _ v (hT_ae w)).trans
      (integral_conj_opLValue_mul hch_cont hch_bd v g)))

/-- Uniform-in-`h ∈ (0, 1]` $L^2 \to L^2$ bound for `fourierOpR (scaleX h c)` when `c ∈ S^0`. -/
private lemma exists_fourierOpR_L2_bound_zero
    {c : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hc : IsUnifSymbol 0 c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
        (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume] fourierOpR (scaleX h c) v ∧
        ‖f‖ ≤ C * ‖sobolevLp 0 v‖ := by
  obtain ⟨M, hM_nn, hM⟩ := exists_opL_of_unifSymbol_zero hc
  refine ⟨cvConst d * M, mul_nonneg (cvConst_nonneg d) hM_nn, fun h hh v ↦ ?_⟩
  obtain ⟨hch_bd, T, hT_norm, hT_ae⟩ := hM h hh
  obtain ⟨f, hf_adj_norm, hf_inner⟩ := exists_fourier_adjoint_apply T (v.toLp 2)
  have hf_norm : ‖f‖ ≤ cvConst d * M * ‖sobolevLp 0 v‖ := by
    rw [norm_sobolevLp_zero v]
    exact hf_adj_norm.trans (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _))
  refine ⟨f, fourierOpR_ae_eq_of_pairing (isUnifSymbol_scaleX hc h) hM_nn hch_bd v f ?_, hf_norm⟩
  exact fourierOpR_pairing_eq (contDiff_scaleX hc.1 h).continuous hch_bd T hT_ae v f hf_inner

/-- Uniform-in-`h ∈ (0, 1]` $H^0 \to H^{-m}$ bound for `fourierOpR (scaleX h b)` when `b ∈ S^m`. -/
private lemma exists_fourierOpR_bound_s0 {m : ℝ}
    {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hb : IsUnifSymbol m b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
        (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
          (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ ((0 - m) / 2) : ℝ) : ℂ) * fourierOpR (scaleX h b) v ζ) ∧
        ‖f‖ ≤ C * ‖sobolevLp 0 v‖ := by
  let w : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ :=
    fun p ↦ (((1 + ‖(2 * π)⁻¹ • p.2‖ ^ 2) ^ ((-m) / 2) : ℝ) : ℂ)
  have hw : IsUnifSymbol (-m) w :=
    isUnifSymbol_bracketPow (inv_ne_zero two_pi_pos.ne') (-m)
  let c : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ := fun p ↦ w p * b p
  have hc : IsUnifSymbol 0 c := by simpa using hw.mul hb
  obtain ⟨C, hC, hbd⟩ := exists_fourierOpR_L2_bound_zero hc
  refine ⟨C, hC, fun h hh v ↦ ?_⟩
  obtain ⟨f, hfae, hfnorm⟩ := hbd h hh v
  refine ⟨f, hfae.trans (.of_forall fun ζ ↦ ?_), hfnorm⟩
  unfold fourierOpR
  dsimp only
  rw [← integral_const_mul]
  congr 1; funext y
  simp only [c, w, scaleX_apply, inv_smul_smul₀ two_pi_pos.ne', zero_sub]
  ring

/-- Fundamental 1-step integration by parts identity for `fourierOpR`:
`fourierOpR b (∂_j v) ζ = (2πi ζ_j) * fourierOpR b v ζ - fourierOpR (∂_{x_j} b) v ζ`. -/
lemma fourierOpR_coordDerivOp {m : ℝ}
    {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hb : IsUnifSymbol m b) (j : Fin d) (v : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (ζ : TauCeti.CoordinateSpace d) :
    fourierOpR b (coordDerivOp j v) ζ =
      (2 * π * Complex.I * (ζ j : ℂ)) * fourierOpR b v ζ -
        fourierOpR (spatialDeriv j b) v ζ := by
  let e : TauCeti.CoordinateSpace d := EuclideanSpace.single j (1 : ℝ)
  let f : TauCeti.CoordinateSpace d → ℂ := fun y ↦ (𝐞 (-⟪y, ζ⟫) : ℂ)
  let f' : TauCeti.CoordinateSpace d → ℂ := fun y ↦ -(2 * π * Complex.I * (ζ j : ℂ)) * f y
  let g : TauCeti.CoordinateSpace d → ℂ := fun y ↦ b (y, (2 * π) • ζ) * v y
  let g' : TauCeti.CoordinateSpace d → ℂ :=
    fun y ↦ spatialDeriv j b (y, (2 * π) • ζ) * v y + b (y, (2 * π) • ζ) * coordDerivOp j v y
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  have hf : ∀ y, HasLineDerivAt ℝ f (f' y) y e := fun y ↦ by
    have hfd := (Real.hasFDerivAt_fourierChar_neg_bilinear_left (innerSL ℝ) y ζ).hasLineDerivAt e
    change HasLineDerivAt ℝ f
      (((-2 * (π : ℂ) * Complex.I * (𝐞 (-⟪y, ζ⟫) : ℂ)) •
        (Complex.ofRealCLM.comp ((innerSL ℝ).flip ζ))) e) y e at hfd
    have hval : ((-2 * (π : ℂ) * Complex.I * (𝐞 (-⟪y, ζ⟫) : ℂ)) •
        (Complex.ofRealCLM.comp ((innerSL ℝ).flip ζ))) e = f' y := by
      simp only [f', f, neg_mul, neg_smul, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, innerSL_apply_apply, Complex.ofRealCLM_apply,
        e, EuclideanSpace.inner_single_left, smul_eq_mul, starRingEnd_apply, star_one, one_mul]
      ring
    rwa [hval] at hfd
  have hg : ∀ y, HasLineDerivAt ℝ g (g' y) y e := fun y ↦ by
    have hb_fd : HasFDerivAt (fun z ↦ b (z, (2 * π) • ζ))
        (fderiv ℝ (fun z ↦ b (z, (2 * π) • ζ)) y) y :=
      ((hb.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) y).hasFDerivAt
    have hv_fd : HasFDerivAt (v : TauCeti.CoordinateSpace d → ℂ)
        (fderiv ℝ (v : TauCeti.CoordinateSpace d → ℂ) y) y :=
      (v.smooth'.differentiable (by simp) y).hasFDerivAt
    have hmul := (hb_fd.mul hv_fd).hasLineDerivAt e
    have hval : (b (y, (2 * π) • ζ) • fderiv ℝ (v : TauCeti.CoordinateSpace d → ℂ) y +
        v y • fderiv ℝ (fun z ↦ b (z, (2 * π) • ζ)) y) e = g' y := by
      simp only [g', spatialDeriv_def, coordDerivOp_apply, TauCeti.coordinateDeriv_cons,
        TauCeti.coordinateDeriv_nil, e, add_apply, smul_apply, smul_eq_mul]
      ring
    rwa [hval] at hmul
  have hint_fn : ∀ {m' : ℝ} {c : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ},
      IsUnifSymbol m' c → ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      Integrable (fun y : TauCeti.CoordinateSpace d ↦
        f y * (c (y, (2 * π) • ζ) * w y)) volume := by
    intro m' c hc w
    obtain ⟨C, hC, hbd⟩ := hc.2 [] []
    refine (w.integrable.norm.const_mul (C * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m' / 2))).mono' ?_
      (.of_forall fun y ↦ ?_)
    · exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg)).mul
        ((hc.1.continuous.comp (continuous_id.prodMk continuous_const)).mul
          w.continuous)).aestronglyMeasurable
    · simp only [f, norm_mul, Circle.norm_coe, one_mul]
      have h0 := hbd y ((2 * π) • ζ)
      rw [TauCeti.mixedDeriv_nil_nil] at h0
      simp only [List.length_nil, CharP.cast_eq_zero, sub_zero] at h0
      exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
  have hfg : Integrable (fun y ↦ B (f y) (g y)) volume := hint_fn hb v
  have hf'g : Integrable (fun y ↦ B (f' y) (g y)) volume := by
    have h1 := (hint_fn hb v).const_mul (-(2 * π * Complex.I * (ζ j : ℂ)))
    exact h1.congr (.of_forall fun y ↦ by
      simp only [B, ContinuousLinearMap.mul_apply', f', g]; ring)
  have hfg' : Integrable (fun y ↦ B (f y) (g' y)) volume := by
    have h1 := (hint_fn (hb.spatialDeriv j) v).add (hint_fn hb (coordDerivOp j v))
    exact h1.congr (.of_forall fun y ↦ by
      change f y * (spatialDeriv j b (y, (2 * π) • ζ) * v y) +
          f y * (b (y, (2 * π) • ζ) * coordDerivOp j v y) = f y * g' y
      dsimp only [g']; ring)
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    hf'g hfg' hfg (fun y _ ↦ hf y) (fun y _ ↦ hg y)
  have hL : ∫ y, B (f y) (g' y) =
      fourierOpR (spatialDeriv j b) v ζ + fourierOpR b (coordDerivOp j v) ζ := by
    have h1 : (fun y ↦ B (f y) (g' y)) =
        (fun y ↦ f y * (spatialDeriv j b (y, (2 * π) • ζ) * v y) +
          f y * (b (y, (2 * π) • ζ) * coordDerivOp j v y)) := by
      funext y; simp only [B, ContinuousLinearMap.mul_apply', g']; ring
    rw [h1, integral_add (hint_fn (hb.spatialDeriv j) v) (hint_fn hb (coordDerivOp j v))]
    unfold fourierOpR; congr 1 <;> (congr 1; funext y; simp only [f]; ring)
  have hR : -∫ y, B (f' y) (g y) = (2 * π * Complex.I * (ζ j : ℂ)) * fourierOpR b v ζ := by
    have h1 : (fun y ↦ B (f' y) (g y)) =
        (fun y ↦ -(2 * π * Complex.I * (ζ j : ℂ)) * (f y * b (y, (2 * π) • ζ) * v y)) := by
      funext y; simp only [B, ContinuousLinearMap.mul_apply', f', g]; ring
    rw [h1, integral_const_mul]; unfold fourierOpR; simp only [f]; ring
  rw [hL, hR] at hibp
  exact eq_sub_of_add_eq' hibp

/-- One-step integration-by-parts identity commuting `coordDerivOp j` out of
`fourierOpR (scaleX h b)`, producing `mulIxi j b` and `-h * spatialDeriv j b`. -/
lemma fourierOpR_scaleX_coordDerivOp {m : ℝ}
    {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hb : IsUnifSymbol m b) (h : ℝ) (j : Fin d) (v : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (ζ : TauCeti.CoordinateSpace d) :
    fourierOpR (scaleX h b) (coordDerivOp j v) ζ =
      fourierOpR (scaleX h (mulIxi j b)) v ζ -
        (h : ℂ) * fourierOpR (scaleX h (spatialDeriv j b)) v ζ := by
  have hsb : IsUnifSymbol m (scaleX h b) := by
    refine ⟨contDiff_scaleX hb.1 h, fun α β ↦ ?_⟩
    obtain ⟨C, hC, hbd⟩ := hb.2 α β
    refine ⟨|h| ^ α.length * C, by positivity, fun w ξ ↦ ?_⟩
    rw [mixedDeriv_scaleX hb.1 h, norm_smul, Real.norm_eq_abs, abs_pow]
    calc |h| ^ α.length * ‖TauCeti.mixedDeriv α β b (h • w) ξ‖
        ≤ |h| ^ α.length * (C * (1 + ‖ξ‖ ^ 2) ^ ((m - (β.length : ℝ)) / 2)) :=
          mul_le_mul_of_nonneg_left (hbd (h • w) ξ) (by positivity)
      _ = (|h| ^ α.length * C) * (1 + ‖ξ‖ ^ 2) ^ ((m - (β.length : ℝ)) / 2) := by ring
  have h1 := fourierOpR_coordDerivOp hsb j v ζ
  have hmul : (2 * π * Complex.I * (ζ j : ℂ)) * fourierOpR (scaleX h b) v ζ =
      fourierOpR (scaleX h (mulIxi j b)) v ζ := by
    unfold fourierOpR
    rw [← integral_const_mul]
    congr 1; funext y
    simp only [scaleX_apply, mulIxi_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hder : spatialDeriv j (scaleX h b) = (h : ℂ) • scaleX h (spatialDeriv j b) := by
    funext p
    have hcd : ContDiff ℝ ∞ (fun y ↦ b (y, p.2)) :=
      hb.1.comp (contDiff_id.prodMk contDiff_const)
    have h2 := coordinateDeriv_comp_smul hcd h [j] p.1
    simpa [spatialDeriv_def, scaleX_apply, Complex.real_smul] using h2
  rw [h1, hmul, hder, fourierOpR_smul_sym]

private def lpNorm (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    Lp ℝ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
  (Lp.memLp f).norm.toLp (fun ζ ↦ ‖(f : TauCeti.CoordinateSpace d → ℂ) ζ‖)

private lemma lpNorm_coeFn (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    (lpNorm f : TauCeti.CoordinateSpace d → ℝ) =ᵐ[volume]
      fun ζ ↦ ‖(f : TauCeti.CoordinateSpace d → ℂ) ζ‖ :=
  (Lp.memLp f).norm.coeFn_toLp

private lemma norm_lpNorm (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    ‖lpNorm f‖ = ‖f‖ := by
  have h1 : ‖lpNorm f‖ ≤ ‖f‖ := Lp.norm_le_norm_of_ae_le <|
    (lpNorm_coeFn f).mono fun ζ hζ ↦ by rw [hζ, Real.norm_of_nonneg (norm_nonneg _)]
  have h2 : ‖f‖ ≤ ‖lpNorm f‖ := Lp.norm_le_norm_of_ae_le <|
    (lpNorm_coeFn f).mono fun ζ hζ ↦ by rw [hζ, Real.norm_of_nonneg (norm_nonneg _)]
  exact le_antisymm h1 h2

private lemma lp_coeFn_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → Lp E 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    ((∑ i ∈ s, f i : Lp E 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
      TauCeti.CoordinateSpace d → E) =ᵐ[volume]
      fun ζ ↦ ∑ i ∈ s, (f i : TauCeti.CoordinateSpace d → E) ζ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero E 2 (volume : Measure (TauCeti.CoordinateSpace d))).trans
      (.of_forall fun _ ↦ rfl)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ζ hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

/-- Uniform-in-`h ∈ (0, 1]` $H^r \to H^{r - m}$ bound for nonnegative integers `r : ℕ`. -/
private lemma exists_fourierOpR_bound_nat (r : ℕ) :
    ∀ {m : ℝ} {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ},
      IsUnifSymbol m b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
          (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
            (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) : ℝ) : ℂ) *
              fourierOpR (scaleX h b) v ζ) ∧
          ‖f‖ ≤ C * ‖sobolevLp (r : ℝ) v‖ := by
  induction r with
  | zero =>
    intro m b hb
    simpa using exists_fourierOpR_bound_s0 hb
  | succ r ih =>
    intro m b hb
    obtain ⟨C0, hC0, hbd0⟩ := ih hb
    choose Cj hCj_nn hbdj using fun j : Fin d ↦ ih (hb.spatialDeriv j)
    let C : ℝ := C0 + ∑ j : Fin d, (2 * π * C0 + Cj j)
    have hC_nn : 0 ≤ C := add_nonneg hC0
      (Finset.sum_nonneg fun j _ ↦ add_nonneg (by positivity) (hCj_nn j))
    refine ⟨C, hC_nn, fun h hh v ↦ ?_⟩
    obtain ⟨f0, hf0_ae, hf0_norm⟩ := hbd0 h hh v
    choose fj1 hfj1_ae hfj1_norm using fun j : Fin d ↦ hbd0 h hh (coordDerivOp j v)
    choose fj2 hfj2_ae hfj2_norm using fun j : Fin d ↦ hbdj j h hh v
    have hsb : IsUnifSymbol m (scaleX h b) := isUnifSymbol_scaleX hb h
    let g : TauCeti.CoordinateSpace d → ℂ := fun ζ ↦
      (((1 + ‖ζ‖ ^ 2) ^ ((((r + 1 : ℕ) : ℝ) - m) / 2) : ℝ) : ℂ) * fourierOpR (scaleX h b) v ζ
    have hg_meas : AEStronglyMeasurable g volume :=
      ((Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun ζ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ζ‖ ^ 2).ne')).mul
          (continuous_fourierOpR hsb v)).aestronglyMeasurable
    let domLp : Lp ℝ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
      lpNorm f0 + ∑ j : Fin d, (lpNorm (fj1 j) + lpNorm (fj2 j))
    have hdom_ae : ∀ᵐ ζ ∂volume, ‖g ζ‖ ≤ (domLp : TauCeti.CoordinateSpace d → ℝ) ζ := by
      have hae_j : ∀ᵐ ζ ∂volume, ∀ j : Fin d,
          (fj1 j : TauCeti.CoordinateSpace d → ℂ) ζ =
            (((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) : ℝ) : ℂ) *
              fourierOpR (scaleX h b) (coordDerivOp j v) ζ ∧
          (fj2 j : TauCeti.CoordinateSpace d → ℂ) ζ =
            (((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) : ℝ) : ℂ) *
              fourierOpR (scaleX h (spatialDeriv j b)) v ζ :=
        ae_all_iff.2 fun j ↦ (hfj1_ae j).and (hfj2_ae j)
      have hdom_eval : (domLp : TauCeti.CoordinateSpace d → ℝ) =ᵐ[volume]
          fun ζ ↦ ‖(f0 : TauCeti.CoordinateSpace d → ℂ) ζ‖ +
            ∑ j : Fin d, (‖(fj1 j : TauCeti.CoordinateSpace d → ℂ) ζ‖ +
              ‖(fj2 j : TauCeti.CoordinateSpace d → ℂ) ζ‖) := by
        have hsum_ae : ((∑ j : Fin d, (lpNorm (fj1 j) + lpNorm (fj2 j)) :
              Lp ℝ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
            TauCeti.CoordinateSpace d → ℝ) =ᵐ[volume]
            fun ζ ↦ ∑ j : Fin d, (‖(fj1 j : TauCeti.CoordinateSpace d → ℂ) ζ‖ +
              ‖(fj2 j : TauCeti.CoordinateSpace d → ℂ) ζ‖) := by
          have hs := lp_coeFn_sum Finset.univ (fun j : Fin d ↦ lpNorm (fj1 j) + lpNorm (fj2 j))
          have hpt : ∀ᵐ ζ ∂volume, ∀ j : Fin d,
              ((lpNorm (fj1 j) + lpNorm (fj2 j) : Lp ℝ 2 volume) :
                TauCeti.CoordinateSpace d → ℝ) ζ =
              ‖(fj1 j : TauCeti.CoordinateSpace d → ℂ) ζ‖ +
                ‖(fj2 j : TauCeti.CoordinateSpace d → ℂ) ζ‖ :=
            ae_all_iff.2 fun j ↦ by
              filter_upwards [Lp.coeFn_add (lpNorm (fj1 j)) (lpNorm (fj2 j)),
                lpNorm_coeFn (fj1 j), lpNorm_coeFn (fj2 j)] with ζ ha h1 h2
              rw [ha, Pi.add_apply, h1, h2]
          filter_upwards [hs, hpt] with ζ h1 h2
          rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ h2 j
        filter_upwards [Lp.coeFn_add (lpNorm f0) _, lpNorm_coeFn f0, hsum_ae] with ζ h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3]
      filter_upwards [hf0_ae, hae_j, hdom_eval] with ζ h0 hj hdom
      rw [hdom]
      have hsplit : (1 + ‖ζ‖ ^ 2) ^ ((((r + 1 : ℕ) : ℝ) - m) / 2) =
          √(1 + ‖ζ‖ ^ 2) * (1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
        congr 1; push_cast; ring
      have hsqrt_le : √(1 + ‖ζ‖ ^ 2) ≤ 1 + ∑ j : Fin d, (2 * π * |ζ j|) := by
        have hsum_nn : 0 ≤ ∑ j : Fin d, |ζ j| :=
          Finset.sum_nonneg fun j _ ↦ abs_nonneg (ζ j)
        have h1 : 1 + ‖ζ‖ ^ 2 ≤ (1 + ∑ j : Fin d, |ζ j|) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsq : ∑ j : Fin d, ‖ζ j‖ ^ 2 ≤ (∑ j : Fin d, |ζ j|) ^ 2 := by
            have hle := Finset.sum_le_sum (s := Finset.univ)
              (f := fun j : Fin d ↦ |ζ j| ^ 2)
              (g := fun j : Fin d ↦ |ζ j| * ∑ k : Fin d, |ζ k|) fun j _ ↦ by
                rw [sq]
                exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (fun k _ ↦ abs_nonneg (ζ k)) (Finset.mem_univ j))
                  (abs_nonneg (ζ j))
            rw [← Finset.sum_mul, ← sq] at hle
            simpa [Real.norm_eq_abs] using hle
          nlinarith
        have h2 : √(1 + ‖ζ‖ ^ 2) ≤ 1 + ∑ j : Fin d, |ζ j| :=
          calc √(1 + ‖ζ‖ ^ 2) ≤ √((1 + ∑ j : Fin d, |ζ j|) ^ 2) := Real.sqrt_le_sqrt h1
            _ = 1 + ∑ j : Fin d, |ζ j| := Real.sqrt_sq (by linarith)
        have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
        have h3 : ∑ j : Fin d, |ζ j| ≤ ∑ j : Fin d, (2 * π * |ζ j|) :=
          Finset.sum_le_sum fun j _ ↦ by
            simpa using mul_le_mul_of_nonneg_right h2pi (abs_nonneg (ζ j))
        linarith
      have hterm_j : ∀ j : Fin d,
          2 * π * |ζ j| * ((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) *
            ‖fourierOpR (scaleX h b) v ζ‖) ≤
            ‖(fj1 j : TauCeti.CoordinateSpace d → ℂ) ζ‖ +
              ‖(fj2 j : TauCeti.CoordinateSpace d → ℂ) ζ‖ := fun j ↦ by
        have hibp := fourierOpR_scaleX_coordDerivOp hb h j v ζ
        have hmul : fourierOpR (scaleX h (mulIxi j b)) v ζ =
            (2 * π * Complex.I * (ζ j : ℂ)) * fourierOpR (scaleX h b) v ζ := by
          unfold fourierOpR; rw [← integral_const_mul]; congr 1; funext y
          simp only [scaleX_apply, mulIxi_apply, PiLp.smul_apply, smul_eq_mul,
            Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
        have heq : (2 * π * Complex.I * (ζ j : ℂ)) * fourierOpR (scaleX h b) v ζ =
            fourierOpR (scaleX h b) (coordDerivOp j v) ζ +
              (h : ℂ) * fourierOpR (scaleX h (spatialDeriv j b)) v ζ := by
          rw [← hmul]; exact eq_add_of_sub_eq hibp.symm
        have hwt_nn : 0 ≤ (1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) := Real.rpow_nonneg (by positivity) _
        have h2c : ‖(2 * π * Complex.I * (ζ j : ℂ))‖ = 2 * π * |ζ j| := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs]
        calc 2 * π * |ζ j| * ((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) *
              ‖fourierOpR (scaleX h b) v ζ‖)
            = ‖(((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) : ℝ) : ℂ) *
                ((2 * π * Complex.I * (ζ j : ℂ)) * fourierOpR (scaleX h b) v ζ)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hwt_nn, h2c]; ring
          _ = ‖(((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) : ℝ) : ℂ) *
                fourierOpR (scaleX h b) (coordDerivOp j v) ζ +
              (h : ℂ) * ((((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) : ℝ) : ℂ) *
                fourierOpR (scaleX h (spatialDeriv j b)) v ζ)‖ := by
              rw [heq]; ring_nf
          _ ≤ ‖(((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) : ℝ) : ℂ) *
                fourierOpR (scaleX h b) (coordDerivOp j v) ζ‖ +
              ‖(h : ℂ) * ((((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) : ℝ) : ℂ) *
                fourierOpR (scaleX h (spatialDeriv j b)) v ζ)‖ := norm_add_le _ _
          _ ≤ ‖(fj1 j : TauCeti.CoordinateSpace d → ℂ) ζ‖ +
              ‖(fj2 j : TauCeti.CoordinateSpace d → ℂ) ζ‖ := by
              rw [(hj j).1, (hj j).2]
              refine add_le_add le_rfl ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.1.le]
              exact mul_le_of_le_one_left (norm_nonneg _) hh.2
      have hwt_nn : 0 ≤ (1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) := Real.rpow_nonneg (by positivity) _
      calc ‖g ζ‖
          = √(1 + ‖ζ‖ ^ 2) * ((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) *
              ‖fourierOpR (scaleX h b) v ζ‖) := by
            dsimp only [g]
            rw [norm_mul, Complex.norm_real, hsplit, norm_mul,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hwt_nn]
            ring
        _ ≤ (1 + ∑ j : Fin d, 2 * π * |ζ j|) * ((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) *
              ‖fourierOpR (scaleX h b) v ζ‖) :=
            mul_le_mul_of_nonneg_right hsqrt_le (mul_nonneg hwt_nn (norm_nonneg _))
        _ = ((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) * ‖fourierOpR (scaleX h b) v ζ‖) +
              ∑ j : Fin d, 2 * π * |ζ j| * ((1 + ‖ζ‖ ^ 2) ^ (((r : ℝ) - m) / 2) *
                ‖fourierOpR (scaleX h b) v ζ‖) := by
            rw [add_mul, one_mul, Finset.sum_mul]
        _ ≤ ‖(f0 : TauCeti.CoordinateSpace d → ℂ) ζ‖ +
              ∑ j : Fin d, (‖(fj1 j : TauCeti.CoordinateSpace d → ℂ) ζ‖ +
                ‖(fj2 j : TauCeti.CoordinateSpace d → ℂ) ζ‖) := by
            refine add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ hterm_j j)
            rw [h0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hwt_nn]
    have hg_memLp : MemLp g 2 volume :=
      (Lp.memLp domLp).mono' hg_meas (hdom_ae.mono fun ζ hζ ↦ hζ)
    refine ⟨hg_memLp.toLp g, hg_memLp.coeFn_toLp, ?_⟩
    have hnorm_le : ‖hg_memLp.toLp g‖ ≤ ‖domLp‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hg_memLp.coeFn_toLp, hdom_ae] with ζ h1 h2
      rw [h1, Real.norm_eq_abs]; exact h2.trans (le_abs_self _)
    have hmono : ‖sobolevLp (r : ℝ) v‖ ≤ ‖sobolevLp ((r + 1 : ℕ) : ℝ) v‖ :=
      norm_sobolevLp_mono (by push_cast; linarith) v
    have hdom_norm : ‖domLp‖ ≤ C * ‖sobolevLp ((r + 1 : ℕ) : ℝ) v‖ := by
      have h1 : ‖domLp‖ ≤ ‖f0‖ + ∑ j : Fin d, (‖fj1 j‖ + ‖fj2 j‖) := by
        calc ‖domLp‖ ≤ ‖lpNorm f0‖ + ‖∑ j : Fin d, (lpNorm (fj1 j) + lpNorm (fj2 j))‖ :=
              norm_add_le _ _
          _ ≤ ‖lpNorm f0‖ + ∑ j : Fin d, ‖lpNorm (fj1 j) + lpNorm (fj2 j)‖ :=
              add_le_add le_rfl (norm_sum_le _ _)
          _ ≤ ‖lpNorm f0‖ + ∑ j : Fin d, (‖lpNorm (fj1 j)‖ + ‖lpNorm (fj2 j)‖) :=
              add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ norm_add_le _ _)
          _ = ‖f0‖ + ∑ j : Fin d, (‖fj1 j‖ + ‖fj2 j‖) := by simp [norm_lpNorm]
      refine h1.trans ?_
      have hr1 : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
      calc ‖f0‖ + ∑ j : Fin d, (‖fj1 j‖ + ‖fj2 j‖)
          ≤ C0 * ‖sobolevLp ((r + 1 : ℕ) : ℝ) v‖ +
              ∑ j : Fin d, (C0 * (2 * π * ‖sobolevLp ((r + 1 : ℕ) : ℝ) v‖) +
                Cj j * ‖sobolevLp ((r + 1 : ℕ) : ℝ) v‖) := by
            refine add_le_add (hf0_norm.trans (mul_le_mul_of_nonneg_left hmono hC0))
              (Finset.sum_le_sum fun j _ ↦ add_le_add ?_
                ((hfj2_norm j).trans (mul_le_mul_of_nonneg_left hmono (hCj_nn j))))
            have hcd := norm_sobolevLp_coordDerivOp_le j ((r + 1 : ℕ) : ℝ) v
            rw [hr1] at hcd
            exact (hfj1_norm j).trans (mul_le_mul_of_nonneg_left hcd hC0)
        _ = C * ‖sobolevLp ((r + 1 : ℕ) : ℝ) v‖ := by
            dsimp only [C]; rw [add_mul, Finset.sum_mul]; congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    exact hnorm_le.trans hdom_norm

/-- Exact finite IBP formula for `listCoordDerivOp α` inside `fourierOpR (scaleX h b)`. -/
lemma fourierOpR_scaleX_listCoordDerivOp (α : List (Fin d)) :
    ∀ {m : ℝ} {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ},
      IsUnifSymbol m b → ∀ (h : ℝ) (v : 𝓢(TauCeti.CoordinateSpace d, ℂ))
      (ζ : TauCeti.CoordinateSpace d),
      fourierOpR (scaleX h b) (listCoordDerivOp α v) ζ =
        ∑ r ∈ Finset.range (α.length + 1),
          (h : ℂ) ^ r * fourierOpR (scaleX h (ibpTerm α r b)) v ζ := by
  induction α with
  | nil =>
    intro m b _ h v ζ
    have hv : listCoordDerivOp [] v = v := rfl
    rw [hv]; simp [ibpTerm_nil_zero]
  | cons j js ih =>
    intro m b hb h v ζ
    have h1 := fourierOpR_scaleX_coordDerivOp hb h j (listCoordDerivOp js v) ζ
    have h2 := ih (hb.mulIxi j) h v ζ
    have h3 := ih (hb.spatialDeriv j) h v ζ
    change fourierOpR (scaleX h b) (coordDerivOp j (listCoordDerivOp js v)) ζ = _
    rw [h1, h2, h3]
    have hscale_sub : ∀ r : ℕ,
        fourierOpR (scaleX h (ibpTerm (j :: js) (r + 1) b)) v ζ =
          fourierOpR (scaleX h (ibpTerm js (r + 1) (mulIxi j b))) v ζ -
            fourierOpR (scaleX h (ibpTerm js r (spatialDeriv j b))) v ζ := fun r ↦ by
      have heq : scaleX h (ibpTerm (j :: js) (r + 1) b) =
          scaleX h (ibpTerm js (r + 1) (mulIxi j b)) -
            scaleX h (ibpTerm js r (spatialDeriv j b)) := by
        funext p; simp [scaleX_apply, ibpTerm_cons_succ]
      rw [heq]
      exact fourierOpR_sub_sym _ _
        (isUnifSymbol_scaleX (isUnifSymbol_ibpTerm js (r + 1) (hb.mulIxi j)) h)
        (isUnifSymbol_scaleX (isUnifSymbol_ibpTerm js r (hb.spatialDeriv j)) h) v ζ
    have hrhs : ∑ r ∈ Finset.range ((j :: js).length + 1),
          (h : ℂ) ^ r * fourierOpR (scaleX h (ibpTerm (j :: js) r b)) v ζ =
        (∑ x ∈ Finset.range (js.length + 1),
            (h : ℂ) ^ (x + 1) * fourierOpR (scaleX h (ibpTerm js (x + 1) (mulIxi j b))) v ζ -
          ∑ x ∈ Finset.range (js.length + 1),
            (h : ℂ) ^ (x + 1) * fourierOpR (scaleX h (ibpTerm js x (spatialDeriv j b))) v ζ) +
          fourierOpR (scaleX h (ibpTerm js 0 (mulIxi j b))) v ζ := by
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, ibpTerm_cons_zero]
      simp_rw [hscale_sub, mul_sub, Finset.sum_sub_distrib]
    rw [hrhs]
    have hleft :
        ∑ x ∈ Finset.range (js.length + 1),
            (h : ℂ) ^ (x + 1) * fourierOpR (scaleX h (ibpTerm js (x + 1) (mulIxi j b))) v ζ +
          fourierOpR (scaleX h (ibpTerm js 0 (mulIxi j b))) v ζ =
        ∑ r ∈ Finset.range (js.length + 1),
            (h : ℂ) ^ r * fourierOpR (scaleX h (ibpTerm js r (mulIxi j b))) v ζ := by
      rw [Finset.sum_range_succ (f := fun x ↦
        (h : ℂ) ^ (x + 1) * fourierOpR (scaleX h (ibpTerm js (x + 1) (mulIxi j b))) v ζ)]
      rw [ibpTerm_eq_zero_of_gt js (js.length + 1) (mulIxi j b) (Nat.lt_succ_self _)]
      have hz0 : scaleX h (0 : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) = 0 := rfl
      rw [hz0, fourierOpR_zero_sym, mul_zero, add_zero]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul]
    have hright :
        ∑ x ∈ Finset.range (js.length + 1),
            (h : ℂ) ^ (x + 1) * fourierOpR (scaleX h (ibpTerm js x (spatialDeriv j b))) v ζ =
        (h : ℂ) * ∑ r ∈ Finset.range (js.length + 1),
            (h : ℂ) ^ r * fourierOpR (scaleX h (ibpTerm js r (spatialDeriv j b))) v ζ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_succ']; ring
    rw [← hleft, hright]; ring

/-- Uniform-in-`h ∈ (0, 1]` $H^{r_0 - 2k} \to H^{r_0 - 2k - m}$ bound for all `r₀, k : ℕ`. -/
private lemma exists_fourierOpR_bound_sub_two_mul (k : ℕ) :
    ∀ (r₀ : ℕ) {m : ℝ} {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ},
      IsUnifSymbol m b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
          (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
            (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (((r₀ : ℝ) - 2 * k - m) / 2) : ℝ) : ℂ) *
              fourierOpR (scaleX h b) v ζ) ∧
          ‖f‖ ≤ C * ‖sobolevLp ((r₀ : ℝ) - 2 * k) v‖ := by
  induction k with
  | zero =>
    intro r₀ m b hb
    simpa using exists_fourierOpR_bound_nat r₀ hb
  | succ k ih =>
    intro r₀ m b hb
    obtain ⟨C0, hC0, hbd0⟩ := ih r₀ (hb.mono (by linarith : m ≤ m + 2))
    have hsym_jr : ∀ (j : Fin d) (t : ℕ), IsUnifSymbol (m + 2) (ibpTerm [j, j] t b) := fun j t ↦
      (isUnifSymbol_ibpTerm [j, j] t hb).mono (by simp)
    choose Cjt hCjt_nn hbdjt using fun (j : Fin d) (t : Fin 3) ↦ ih r₀ (hsym_jr j t.val)
    let C : ℝ := C0 + ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d, ∑ t : Fin 3, Cjt j t
    have hC_nn : 0 ≤ C := add_nonneg hC0
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun t _ ↦
        hCjt_nn j t))
    refine ⟨C, hC_nn, fun h hh v ↦ ?_⟩
    -- Define `w = 𝓕⁻¹ ((1 + ‖ζ‖²)⁻¹ * 𝓕 v)` so `v = (1 - (2π)⁻² Δ) w`
    let w : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
      𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-2)) (𝓕 v))
    have hFw : ∀ ζ, 𝓕 w ζ = (((1 + ‖ζ‖ ^ 2)⁻¹ : ℝ) : ℂ) * 𝓕 v ζ := fun ζ ↦ by
      dsimp only [w]
      rw [FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jWeight 1 (-2)), jWeight_def]
      simp only [one_smul, smul_eq_mul, show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hw_norm : ‖sobolevLp ((r₀ : ℝ) - 2 * k) w‖ =
        ‖sobolevLp ((r₀ : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) v‖ := by
      have hsq : ‖sobolevLp ((r₀ : ℝ) - 2 * k) w‖ ^ 2 =
          ‖sobolevLp ((r₀ : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) v‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral_norm_sq, l2_norm_sq_eq_integral_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [sobolevLp_coeFn ((r₀ : ℝ) - 2 * k) w,
          sobolevLp_coeFn ((r₀ : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) v] with ζ h1 h2
        rw [h1, h2, hFw, ← mul_assoc, ← Complex.ofReal_mul]
        have hpow : (1 + ‖ζ‖ ^ 2) ^ (((r₀ : ℝ) - 2 * k) / 2) * (1 + ‖ζ‖ ^ 2)⁻¹ =
            (1 + ‖ζ‖ ^ 2) ^ (((r₀ : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) / 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]
          congr 1; push_cast; ring
        rw [hpow]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hv_eq : v = w - ((2 * π : ℂ) ^ 2)⁻¹ • ∑ j : Fin d, listCoordDerivOp [j, j] w := by
      set rhs : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
        w - ((2 * π : ℂ) ^ 2)⁻¹ • ∑ j : Fin d, listCoordDerivOp [j, j] w
      have hFi1 : 𝓕⁻ (𝓕 v) = v := FourierTransform.fourierInv_fourier_eq v
      have hFi2 : 𝓕⁻ (𝓕 rhs) = rhs := FourierTransform.fourierInv_fourier_eq rhs
      rw [← hFi1, ← hFi2]
      congr 1
      ext ζ
      dsimp only [rhs]
      change 𝓕 v ζ = (SchwartzMap.fourierTransformCLM ℂ
        (w - ((2 * π : ℂ) ^ 2)⁻¹ • ∑ j : Fin d, listCoordDerivOp [j, j] w)) ζ
      rw [map_sub, map_smul, map_sum, sub_apply, smul_apply, smul_eq_mul, sum_apply]
      simp_rw [SchwartzMap.fourierTransformCLM_apply]
      have hsum : ∑ j : Fin d, (𝓕 (listCoordDerivOp [j, j] w)) ζ =
          -((2 * π : ℂ) ^ 2) * ((‖ζ‖ ^ 2 : ℝ) : ℂ) * 𝓕 w ζ := by
        simp_rw [fourier_listCoordDerivOp]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
        push_cast
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
        linear_combination (2 * π * (ζ j : ℂ)) ^ 2 * hI
      rw [hsum, hFw]
      have h2pi_ne : (2 * π : ℂ) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      have h1z_ne : ((1 + ‖ζ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      rw [Complex.ofReal_inv]
      field_simp [h2pi_ne, h1z_ne]
      push_cast; ring
    have hsb : IsUnifSymbol m (scaleX h b) := isUnifSymbol_scaleX hb h
    have hfop_eq : ∀ ζ, fourierOpR (scaleX h b) v ζ =
        fourierOpR (scaleX h b) w ζ -
          ((2 * π : ℂ) ^ 2)⁻¹ * ∑ j : Fin d, ∑ t : Fin 3,
            (h : ℂ) ^ t.val * fourierOpR (scaleX h (ibpTerm [j, j] t.val b)) w ζ := fun ζ ↦ by
      have hsub : fourierOpR (scaleX h b) (w - ((2 * π : ℂ) ^ 2)⁻¹ •
            ∑ j : Fin d, listCoordDerivOp [j, j] w) ζ =
          fourierOpR (scaleX h b) w ζ -
            ((2 * π : ℂ) ^ 2)⁻¹ *
              fourierOpR (scaleX h b) (∑ j : Fin d, listCoordDerivOp [j, j] w) ζ := by
        rw [sub_eq_add_neg, fourierOpR_add_fun hsb, ← neg_one_smul ℂ,
          fourierOpR_smul_fun, fourierOpR_smul_fun]
        ring
      have hsum_op : ∀ s : Finset (Fin d),
          fourierOpR (scaleX h b) (∑ j ∈ s, listCoordDerivOp [j, j] w) ζ =
            ∑ j ∈ s, fourierOpR (scaleX h b) (listCoordDerivOp [j, j] w) ζ := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty]
          change ∫ y, (𝐞 (-⟪y, ζ⟫) : ℂ) * scaleX h b (y, (2 * π) • ζ) * (0 : ℂ) = 0
          simp
        | cons a s ha ihs =>
          rw [Finset.sum_cons, Finset.sum_cons, fourierOpR_add_fun hsb, ihs]
      rw [hv_eq, hsub, hsum_op]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fourierOpR_scaleX_listCoordDerivOp [j, j] hb h w ζ]
      change ∑ r ∈ Finset.range 3,
          (h : ℂ) ^ r * fourierOpR (scaleX h (ibpTerm [j, j] r b)) w ζ = _
      exact (Fin.sum_univ_eq_sum_range _ 3).symm
    obtain ⟨f0, hf0_ae, hf0_norm⟩ := hbd0 h hh w
    choose fjt hfjt_ae hfjt_norm using fun (j : Fin d) (t : Fin 3) ↦ hbdjt j t h hh w
    let f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
      f0 - ((2 * π : ℂ) ^ 2)⁻¹ • ∑ j : Fin d, ∑ t : Fin 3, (h : ℂ) ^ t.val • fjt j t
    refine ⟨f, ?_, ?_⟩
    · have hae_jt : ∀ᵐ ζ ∂volume, ∀ j : Fin d, ∀ t : Fin 3,
          (fjt j t : TauCeti.CoordinateSpace d → ℂ) ζ =
            (((1 + ‖ζ‖ ^ 2) ^ (((r₀ : ℝ) - 2 * k - (m + 2)) / 2) : ℝ) : ℂ) *
              fourierOpR (scaleX h (ibpTerm [j, j] t.val b)) w ζ :=
        ae_all_iff.2 fun j ↦ ae_all_iff.2 fun t ↦ hfjt_ae j t
      have hsum_ae : ((∑ j : Fin d, ∑ t : Fin 3, (h : ℂ) ^ t.val • fjt j t :
            Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
          TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
          fun ζ ↦ ∑ j : Fin d, ∑ t : Fin 3,
            (h : ℂ) ^ t.val * (fjt j t : TauCeti.CoordinateSpace d → ℂ) ζ := by
        have h1 := lp_coeFn_sum Finset.univ
          (fun j : Fin d ↦ ∑ t : Fin 3, (h : ℂ) ^ t.val • fjt j t)
        have h2 : ∀ᵐ ζ ∂volume, ∀ j : Fin d,
            ((∑ t : Fin 3, (h : ℂ) ^ t.val • fjt j t : Lp ℂ 2 volume) :
              TauCeti.CoordinateSpace d → ℂ) ζ =
            ∑ t : Fin 3, (h : ℂ) ^ t.val * (fjt j t : TauCeti.CoordinateSpace d → ℂ) ζ :=
          ae_all_iff.2 fun j ↦ by
            have hs := lp_coeFn_sum Finset.univ (fun t : Fin 3 ↦ (h : ℂ) ^ t.val • fjt j t)
            have hsm : ∀ᵐ ζ ∂volume, ∀ t : Fin 3,
                (((h : ℂ) ^ t.val • fjt j t : Lp ℂ 2 volume) :
                  TauCeti.CoordinateSpace d → ℂ) ζ =
                (h : ℂ) ^ t.val * (fjt j t : TauCeti.CoordinateSpace d → ℂ) ζ :=
              ae_all_iff.2 fun t ↦ Lp.coeFn_smul ((h : ℂ) ^ t.val) (fjt j t)
            filter_upwards [hs, hsm] with ζ ha hb'
            rw [ha]; exact Finset.sum_congr rfl fun t _ ↦ hb' t
        filter_upwards [h1, h2] with ζ ha hb'
        rw [ha]; exact Finset.sum_congr rfl fun j _ ↦ hb' j
      let fsum : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
        ∑ j : Fin d, ∑ t : Fin 3, (h : ℂ) ^ t.val • fjt j t
      filter_upwards [Lp.coeFn_sub f0 (((2 * π : ℂ) ^ 2)⁻¹ • fsum),
        Lp.coeFn_smul (((2 * π : ℂ) ^ 2)⁻¹) fsum, hf0_ae, hsum_ae, hae_jt]
        with ζ hsub hsm h0 hsum hjt
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, h0, hsum, hfop_eq]
      have hexp : (((r₀ : ℝ) - 2 * k - (m + 2)) / 2) =
          (((r₀ : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) - m) / 2) := by push_cast; ring
      rw [hexp]
      simp_rw [hjt, hexp]
      rw [mul_sub]
      congr 1
      rw [← mul_assoc, mul_comm _ (((2 * π : ℂ) ^ 2)⁻¹), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; ring
    · have hnorm_c : ‖((2 * π : ℂ) ^ 2)⁻¹‖ = ((2 * π) ^ 2)⁻¹ := by
        rw [norm_inv, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
      calc ‖f‖
          ≤ ‖f0‖ + ‖((2 * π : ℂ) ^ 2)⁻¹ • ∑ j : Fin d, ∑ t : Fin 3, (h : ℂ) ^ t.val • fjt j t‖ :=
            norm_sub_le _ _
        _ ≤ ‖f0‖ + ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d, ∑ t : Fin 3, ‖(h : ℂ) ^ t.val • fjt j t‖ := by
            rw [norm_smul, hnorm_c]
            gcongr
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _)
        _ ≤ C0 * ‖sobolevLp ((r₀ : ℝ) - 2 * k) w‖ +
              ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d, ∑ t : Fin 3,
                Cjt j t * ‖sobolevLp ((r₀ : ℝ) - 2 * k) w‖ := by
            refine add_le_add hf0_norm (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t _ ↦ ?_) (by positivity))
            rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.1.le]
            exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.1.le hh.2)).trans
              (hfjt_norm j t)
        _ = C * ‖sobolevLp ((r₀ : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) v‖ := by
            rw [hw_norm]; dsimp only [C]
            simp_rw [← Finset.sum_mul]; ring

/-- Uniform-in-`h ∈ (0, 1]` $H^s \to H^{s - m}$ bound for `fourierOpR (scaleX h b)` for ALL
real orders `s m : ℝ` and every `b ∈ IsUnifSymbol m`. -/
theorem exists_fourierOpR_sobolev_bound (s m : ℝ)
    {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hb : IsUnifSymbol m b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
        (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
          (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) *
            fourierOpR (scaleX h b) v ζ) ∧
        ‖f‖ ≤ C * ‖sobolevLp s v‖ := by
  have hint_bd : ∀ z : ℤ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
          (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
            (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (((z : ℝ) - m) / 2) : ℝ) : ℂ) *
              fourierOpR (scaleX h b) v ζ) ∧
          ‖f‖ ≤ C * ‖sobolevLp (z : ℝ) v‖ := fun z ↦ by
    rcases le_or_gt 0 z with hz | hz
    · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      simpa using exists_fourierOpR_bound_nat r hb
    · let k : ℕ := z.natAbs
      have hk : ((k : ℕ) : ℝ) - 2 * k = (z : ℝ) := by
        have hzn : (z : ℝ) = -(k : ℝ) := by
          have : z = -(k : ℤ) := by omega
          exact_mod_cast this
        linarith
      obtain ⟨C, hC, hbd⟩ := exists_fourierOpR_bound_sub_two_mul k k hb
      refine ⟨C, hC, fun h hh v ↦ ?_⟩
      simpa [hk] using hbd h hh v
  let k : ℤ := ⌊s⌋
  have hk0 : (k : ℝ) ≤ s := Int.floor_le s
  have hk1 : s ≤ (k : ℝ) + 1 := (Int.lt_floor_add_one s).le
  obtain ⟨M₀, hM₀, hbd0⟩ := hint_bd k
  obtain ⟨M₁, hM₁, hbd1⟩ := hint_bd (k + 1)
  let C : ℝ := M₀ ^ ((k : ℝ) + 1 - s) * M₁ ^ (s - (k : ℝ))
  refine ⟨C, mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _), fun h hh v ↦ ?_⟩
  have hsb : IsUnifSymbol m (scaleX h b) := isUnifSymbol_scaleX hb h
  let T : 𝓢(TauCeti.CoordinateSpace d, ℂ) →ₗ[ℂ] (TauCeti.CoordinateSpace d → ℂ) :=
    { toFun := fourierOpR (scaleX h b)
      map_add' := fun v₁ v₂ ↦ funext (fourierOpR_add_fun hsb v₁ v₂)
      map_smul' := fun c v₁ ↦ funext (fourierOpR_smul_fun (scaleX h b) c v₁) }
  exact sobolev_interpolation_of_int T k m hM₀ hM₁
    (fun u ↦ (continuous_fourierOpR hsb u).aestronglyMeasurable)
    (fun u ↦ hbd0 h hh u)
    (fun u ↦ by
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      simpa [Int.cast_add, Int.cast_one] using hbd1 h hh u)
    hk0 hk1 v

end FourierOpR


end SemiclassicalAnalysis

end Microlocal
