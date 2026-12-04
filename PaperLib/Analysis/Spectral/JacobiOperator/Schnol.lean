module

public import PaperLib.Analysis.Spectral.JacobiOperator.Transfer
public import PaperLib.Analysis.Spectral.JacobiPurity

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Berezanskii–Schnol Spectral Concentration for Discrete Schrödinger Operators

Berezanskii–Schnol dominating-measure concentration and closed-support spectral containment for
bounded whole-line discrete Schrödinger operators
`PaperLib.JacobiOperator.discreteSchrodinger V` on $\ell^2(\mathbb{Z}; \mathbb{C})$.

## Main declarations

- `JacobiOperator.ae_exists_linearlyBounded_formalDiff_of_discreteSchrodinger`:
  Berezanskii–Schnol dominating-measure concentration showing that for almost every energy $E$
  with respect to $\mu = \mu_{\delta_0} + \mu_{\delta_1}$, there exists a nonzero linearly bounded
  formal eigensolution $u : \mathbb{Z} \to \mathbb{C}$ of $\tau_{1,V} u = E u$.
- `JacobiOperator.spectrum_discreteSchrodinger_subset_of_isClosed_ae_mem`:
  closed-support containment $\mathrm{Spec}_{\mathbb{R}}(H_V) \subseteq S$ whenever $S \subseteq
  \mathbb{R}$ is closed and holds $\mu$-almost everywhere.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

namespace JacobiOperator

open PaperLib.JacobiOperator

private abbrev basisVec (n : ℤ) : ℓ²ℤ := lp.single 2 n (1 : ℂ)

private lemma nontrivial_l2 : Nontrivial ℓ²ℤ :=
  ⟨⟨basisVec 0, 0, fun h ↦ by simpa [basisVec] using congrArg (fun v : ℓ²ℤ ↦ v 0) h⟩⟩

private lemma isSelfAdjoint_discreteSchrodinger (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    IsSelfAdjoint (discreteSchrodinger V) := by
  rw [discreteSchrodinger_def]
  exact isSelfAdjoint_jacobiOperator 1 V

private lemma discreteSchrodinger_basisVec (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (n : ℤ) :
    discreteSchrodinger V (basisVec n) =
      basisVec (n + 1) + (V n : ℂ) • basisVec n + basisVec (n - 1) := by
  ext k
  rw [discreteSchrodinger_apply]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec,
    lp.coeFn_single, Pi.single_apply]
  split_ifs <;> simp_all <;> omega

/-! ### 1. Berezanskii–Schnol Dominating-Measure Concentration -/

private lemma exists_cutoff_symbol (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    ∃ g₀ : TauCeti.BoundedBorelFunction ℝ,
      (schrodingerSpectralPVM V).integral g₀ = discreteSchrodinger V ∧
      ∀ E : ℝ, E ∈ Icc (-‖discreteSchrodinger V‖) ‖discreteSchrodinger V‖ →
        g₀ E = (E : ℂ) := by
  let H := discreteSchrodinger V
  have hH : IsSelfAdjoint H := isSelfAdjoint_discreteSchrodinger V
  have := hH.isStarNormal
  let f₀ : ℝ → ℂ := (Icc (-‖H‖) ‖H‖).indicator fun x : ℝ ↦ (x : ℂ)
  have hf₀_meas : Measurable f₀ :=
    Complex.continuous_ofReal.measurable.indicator measurableSet_Icc
  have hf₀_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖f₀ x‖ ≤ M := by
    refine ⟨‖H‖, norm_nonneg H, fun x ↦ ?_⟩
    by_cases hx : x ∈ Icc (-‖H‖) ‖H‖
    · simp only [f₀, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.2 hx
    · simp [f₀, indicator_of_notMem hx, norm_nonneg H]
  let g₀ : TauCeti.BoundedBorelFunction ℝ :=
    TauCeti.BoundedBorelFunction.ofFunction f₀ hf₀_meas hf₀_bound
  refine ⟨g₀, ?_, fun E hE ↦ ?_⟩
  · have hPVM : schrodingerSpectralPVM V = H.realSpectralPVM hH := by
      rw [schrodingerSpectralPVM_def, jacobiSpectralPVM_def]
      simp only [H, discreteSchrodinger_def]
    rw [hPVM, H.integral_realSpectralPVM hH g₀]
    have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
        (fun z : spectrum ℂ H ↦ (z : ℂ).re)
        (Complex.continuous_re.measurable.comp measurable_subtype_coe) g₀ =
        TauCeti.BoundedBorelFunction.ofContinuousMap
          ((ContinuousMap.id ℂ).restrict (spectrum ℂ H)) := by
      ext z
      have hnorm : |(z : ℂ).re| ≤ ‖H‖ := by
        have := nontrivial_l2
        exact (Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.2)
      have hzIcc : (z : ℂ).re ∈ Icc (-‖H‖) ‖H‖ := abs_le.1 hnorm
      rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
        TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply]
      dsimp only [g₀]
      rw [TauCeti.BoundedBorelFunction.ofFunction_apply]
      simpa only [f₀, indicator_of_mem hzIcc] using (hH.mem_spectrum_eq_re z.2).symm
    exact (congrArg H.borelCalculus hcomp).trans H.borelCalculus_restrict_id
  · dsimp only [g₀]
    rw [TauCeti.BoundedBorelFunction.ofFunction_apply]
    exact indicator_of_mem hE _

private lemma schrodingerScalarMeasure_compl_norm_eq_zero (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : ℓ²ℤ) :
    schrodingerScalarMeasure V ψ
      (Icc (-‖discreteSchrodinger V‖) ‖discreteSchrodinger V‖)ᶜ = 0 := by
  have := nontrivial_l2
  let H := discreteSchrodinger V
  have hH : IsSelfAdjoint H := isSelfAdjoint_discreteSchrodinger V
  have := hH.isStarNormal
  have hdiag : schrodingerScalarMeasure V ψ = (H.realSpectralPVM hH).diag ψ := by
    rw [schrodingerScalarMeasure_def, jacobiScalarMeasure_def, jacobiSpectralPVM_def]
    simp only [H, discreteSchrodinger_def]
  have hκ : Measurable (fun z : spectrum ℂ H ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [hdiag, H.realSpectralPVM_diag hH ψ, Measure.map_apply hκ measurableSet_Icc.compl]
  have hempty : ((fun z : spectrum ℂ H ↦ (z : ℂ).re) ⁻¹' (Icc (-‖H‖) ‖H‖)ᶜ) = ∅ := by
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.2))
  rw [hempty, measure_empty]

private lemma ae_nonneg_of_forall_setIntegral_nonneg {μ : Measure ℝ}
    {f : ℝ → ℝ} (hf : Integrable f μ)
    (hnonneg : ∀ B : Set ℝ, MeasurableSet B → 0 ≤ ∫ E in B, f E ∂μ) :
    ∀ᵐ E ∂μ, 0 ≤ f E := by
  let g := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g μ := hf.congr hfg
  let B : Set ℝ := {E : ℝ | g E < 0}
  have hB_meas : MeasurableSet B := hg_meas measurableSet_Iio
  have hB_zero : μ B = 0 := by
    by_contra hne
    have hB_pos : 0 < μ B := pos_iff_ne_zero.mpr hne
    have hneg_ae : ∀ᵐ E ∂(μ.restrict B), 0 ≤ -g E := by
      rw [ae_restrict_iff' hB_meas]
      exact Eventually.of_forall fun E hEB ↦ by dsimp [B] at hEB; linarith
    have hsup : Function.support (fun E ↦ -g E) ∩ B = B := by
      ext E; simp only [mem_inter_iff, Function.mem_support, ne_eq, neg_eq_zero,
        and_iff_right_iff_imp]
      intro hEB; exact ne_of_lt hEB
    have hpos_neg : 0 < ∫ E in B, (-g E) ∂μ := by
      refine (integral_pos_iff_support_of_nonneg_ae hneg_ae hg_int.neg.integrableOn).mpr ?_
      rw [Measure.restrict_apply' hB_meas, hsup]; exact hB_pos
    rw [integral_neg] at hpos_neg
    have hge : 0 ≤ ∫ E in B, g E ∂μ := by
      rw [← setIntegral_congr_ae hB_meas (hfg.mono fun E hE _ ↦ hE)]
      exact hnonneg B hB_meas
    linarith
  have hg_nonneg : ∀ᵐ E ∂μ, 0 ≤ g E := by
    rw [ae_iff, show {E : ℝ | ¬0 ≤ g E} = B by ext E; simp [B, not_le]]; exact hB_zero
  filter_upwards [hfg, hg_nonneg] with E hE1 hE2
  linarith

private lemma norm_sq_le_of_forall_quad_nonneg {a b : ℝ} {z : ℂ} (hb : 0 ≤ b)
    (hquad : ∀ q : ℚ × ℚ,
      0 ≤ a + 2 * (((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) * z).re +
        ‖((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ ^ 2 * b) :
    ‖z‖ ^ 2 ≤ a * b := by
  have hcont : Continuous (fun c : ℂ ↦ a + 2 * (c * z).re + ‖c‖ ^ 2 * b) := by fun_prop
  have hall : ∀ c : ℂ, 0 ≤ a + 2 * (c * z).re + ‖c‖ ^ 2 * b := by
    intro c
    have hdense : DenseRange (fun q : ℚ × ℚ ↦ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) := by
      rw [Metric.denseRange_iff]
      intro w r hr
      obtain ⟨q1, hq1⟩ := exists_rat_btwn (show w.re - r / 2 < w.re + r / 2 by linarith)
      obtain ⟨q2, hq2⟩ := exists_rat_btwn (show w.im - r / 2 < w.im + r / 2 by linarith)
      refine ⟨(q1, q2), ?_⟩
      rw [dist_eq_norm]
      have hre : |(w - ((q1 : ℂ) + (q2 : ℂ) * Complex.I)).re| < r / 2 := by
        simp [abs_lt]; constructor <;> linarith
      have him : |(w - ((q1 : ℂ) + (q2 : ℂ) * Complex.I)).im| < r / 2 := by
        simp [abs_lt]; constructor <;> linarith
      calc ‖w - ((q1 : ℂ) + (q2 : ℂ) * Complex.I)‖
          ≤ |(w - ((q1 : ℂ) + (q2 : ℂ) * Complex.I)).re| +
            |(w - ((q1 : ℂ) + (q2 : ℂ) * Complex.I)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ < r / 2 + r / 2 := add_lt_add hre him
        _ = r := by ring
    exact hdense.induction_on c (isClosed_le continuous_const hcont) hquad
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hz0 : ‖z‖ ^ 2 = 0 := by
      by_contra hne
      have hzn_ne : ‖z‖ ≠ 0 := fun h0 ↦ hne (by simp [h0])
      let t : ℝ := (a + 1) / (2 * ‖z‖ ^ 2)
      have hct := hall (-(t : ℂ) * starRingEnd ℂ z)
      have hre : ((-(t : ℂ) * starRingEnd ℂ z) * z).re = -t * ‖z‖ ^ 2 := by
        rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_neg,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre, mul_zero, add_zero] at hct
      have ht_val : 2 * (-t * ‖z‖ ^ 2) = -(a + 1) := by dsimp only [t]; field_simp [hzn_ne]
      linarith
    rw [hz0, mul_zero]
  · have hct := hall (-(1 / (b : ℂ)) * starRingEnd ℂ z)
    have hre : ((-(1 / (b : ℂ)) * starRingEnd ℂ z) * z).re = -(‖z‖ ^ 2 / b) := by
      rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, one_div, ← Complex.ofReal_inv,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have hnorm : ‖-(1 / (b : ℂ)) * starRingEnd ℂ z‖ ^ 2 = ‖z‖ ^ 2 / b ^ 2 := by
      rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hb_pos.le,
        RCLike.norm_conj, mul_pow, one_div, inv_pow, div_eq_inv_mul]
    rw [hre, hnorm] at hct
    have hsimpl : a + 2 * -(‖z‖ ^ 2 / b) + ‖z‖ ^ 2 / b ^ 2 * b = (a * b - ‖z‖ ^ 2) / b := by
      field_simp [hb_pos.ne']; ring
    rw [hsimpl] at hct
    have := mul_nonneg hct hb_pos.le
    rw [div_mul_cancel₀ _ hb_pos.ne'] at this
    linarith

private lemma summable_inv_one_add_abs_sq :
    Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-2 : ℝ)) := by
  have hnat : Summable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-2 : ℝ)) := by
    have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr one_lt_two
    refine ((summable_nat_add_iff 1).mpr hp).congr fun k ↦ ?_
    rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one, add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun k ↦ by simp, hnat.congr fun k ↦ by simp⟩

private def univMeasure (V : lp (fun _ : ℤ ↦ ℝ) ⊤) : Measure ℝ :=
  schrodingerScalarMeasure V (basisVec 0) + schrodingerScalarMeasure V (basisVec 1)

private instance instIsFiniteMeasureUnivMeasure (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    IsFiniteMeasure (univMeasure V) := by
  rw [univMeasure, schrodingerScalarMeasure_def, schrodingerScalarMeasure_def]
  infer_instance

private def rnDiag (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : ℓ²ℤ) (E : ℝ) : ℝ :=
  (((schrodingerSpectralPVM V).diag ψ).rnDeriv (univMeasure V) E).toReal

private def polDensity (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (n : ℤ) (j : Fin 2) (E : ℝ) : ℂ :=
  (1 / 4 : ℂ) *
    (((rnDiag V (basisVec (j : ℤ) + basisVec n) E : ℂ) +
        Complex.I * (rnDiag V (basisVec (j : ℤ) + Complex.I • basisVec n) E : ℂ)) -
      (rnDiag V (basisVec (j : ℤ) - basisVec n) E : ℂ) -
      Complex.I * (rnDiag V (basisVec (j : ℤ) - Complex.I • basisVec n) E : ℂ))

private lemma diag_ac_univMeasure (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : ℓ²ℤ) :
    (schrodingerSpectralPVM V).diag ψ ≪ univMeasure V := by
  simpa only [univMeasure, schrodingerSpectralPVM_diag] using
    schrodingerScalarMeasure_absolutelyContinuous V ψ

private lemma rnDiag_integrable (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : ℓ²ℤ) :
    Integrable (rnDiag V ψ) (univMeasure V) := by
  change Integrable (fun E ↦ (((schrodingerSpectralPVM V).diag ψ).rnDeriv (univMeasure V) E).toReal)
    (univMeasure V)
  simpa only [mul_one] using
    (integrable_toReal_rnDeriv_mul_iff (diag_ac_univMeasure V ψ)).mpr (integrable_const 1)

private lemma setIntegral_rnDiag (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : ℓ²ℤ) (B : Set ℝ)
    (hB : MeasurableSet B) :
    ∫ E in B, rnDiag V ψ E ∂(univMeasure V) = (((schrodingerSpectralPVM V).diag ψ) B).toReal := by
  have h := setIntegral_toReal_rnDeriv_mul (diag_ac_univMeasure V ψ) (f := fun _ ↦ (1 : ℝ)) hB
  change ∫ E in B, (((schrodingerSpectralPVM V).diag ψ).rnDeriv (univMeasure V) E).toReal * 1
    ∂(univMeasure V) = _ at h
  simp only [mul_one, setIntegral_const, smul_eq_mul, measureReal_def] at h
  exact h

private lemma setIntegral_rnDiag_mul_bdd (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : ℓ²ℤ)
    (f : TauCeti.BoundedBorelFunction ℝ) (B : Set ℝ) (hB : MeasurableSet B) :
    ∫ E in B, (rnDiag V ψ E : ℂ) * f E ∂(univMeasure V) =
      ⟪ψ, ((schrodingerSpectralPVM V).integral f *
        (schrodingerSpectralPVM V).proj B hB) ψ⟫_ℂ := by
  let P := schrodingerSpectralPVM V
  let hB_fun : TauCeti.BoundedBorelFunction ℝ := TauCeti.BoundedBorelFunction.indicator B hB 1
  have h1 := setIntegral_rnDeriv_smul (diag_ac_univMeasure V ψ) (f := fun E ↦ f E) hB
  have h2 : ∫ E in B, f E ∂(P.diag ψ) = ∫ E, (f * hB_fun) E ∂(P.diag ψ) := by
    rw [← integral_indicator hB]
    congr 1; ext E
    by_cases hEB : E ∈ B <;> simp [hB_fun, hEB]
  calc ∫ E in B, (rnDiag V ψ E : ℂ) * f E ∂(univMeasure V)
      = ∫ E in B, rnDiag V ψ E • f E ∂(univMeasure V) := by simp [Complex.real_smul]
    _ = ∫ E in B, f E ∂(P.diag ψ) := h1
    _ = ∫ E, (f * hB_fun) E ∂(P.diag ψ) := h2
    _ = ⟪ψ, P.integral (f * hB_fun) ψ⟫_ℂ := P.integral_diag_eq_inner_integral (f * hB_fun) ψ
    _ = ⟪ψ, (P.integral f * P.proj B hB) ψ⟫_ℂ := by rw [map_mul, P.integral_indicator hB]

private lemma polDensity_integrable (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (n : ℤ) (j : Fin 2) :
    Integrable (polDensity V n j) (univMeasure V) := by
  have hci : ∀ ψ : ℓ²ℤ, Integrable (fun E ↦ (rnDiag V ψ E : ℂ)) (univMeasure V) := fun ψ ↦
    (rnDiag_integrable V ψ).ofReal
  exact ((((hci _).add ((hci _).const_mul _)).sub (hci _)).sub
    ((hci _).const_mul _)).const_mul _

private lemma setIntegral_bdd_mul_polDensity (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (n : ℤ) (j : Fin 2)
    (f : TauCeti.BoundedBorelFunction ℝ) (B : Set ℝ) (hB : MeasurableSet B) :
    ∫ E in B, f E * polDensity V n j E ∂(univMeasure V) =
      ⟪basisVec n, ((schrodingerSpectralPVM V).integral f *
        (schrodingerSpectralPVM V).proj B hB) (basisVec (j : ℤ))⟫_ℂ := by
  let μ := univMeasure V
  let δj := basisVec (j : ℤ)
  have hfi : ∀ ψ : ℓ²ℤ, IntegrableOn (fun E ↦ (rnDiag V ψ E : ℂ) * f E) B μ := fun ψ ↦ by
    refine (((rnDiag_integrable V ψ).norm.const_mul ‖f‖).mono'
      ((rnDiag_integrable V ψ).ofReal.aestronglyMeasurable.mul f.measurable.aestronglyMeasurable)
      (Eventually.of_forall fun E ↦ ?_)).integrableOn
    change ‖(rnDiag V ψ E : ℂ) * f E‖ ≤ ‖f‖ * ‖rnDiag V ψ E‖
    rw [norm_mul, Complex.norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm E) (norm_nonneg _)
  have hsplit : ∀ E : ℝ, f E * polDensity V n j E =
      (1 / 4 : ℂ) * (((rnDiag V (δj + basisVec n) E : ℂ) * f E +
        Complex.I * ((rnDiag V (δj + Complex.I • basisVec n) E : ℂ) * f E)) -
        (rnDiag V (δj - basisVec n) E : ℂ) * f E -
        Complex.I * ((rnDiag V (δj - Complex.I • basisVec n) E : ℂ) * f E)) := fun E ↦ by
    dsimp only [polDensity, δj]; ring
  simp_rw [hsplit]
  rw [integral_const_mul]
  have hI1 : IntegrableOn (fun E ↦ Complex.I * ((rnDiag V (δj + Complex.I • basisVec n) E : ℂ) *
      f E)) B μ := (hfi _).const_mul _
  have hI2 : IntegrableOn (fun E ↦ Complex.I * ((rnDiag V (δj - Complex.I • basisVec n) E : ℂ) *
      f E)) B μ := (hfi _).const_mul _
  have hadd1 : IntegrableOn (fun E ↦ (rnDiag V (δj + basisVec n) E : ℂ) * f E +
      Complex.I * ((rnDiag V (δj + Complex.I • basisVec n) E : ℂ) * f E)) B μ :=
    (hfi _).add hI1
  have hsub1 : IntegrableOn (fun E ↦ (rnDiag V (δj + basisVec n) E : ℂ) * f E +
      Complex.I * ((rnDiag V (δj + Complex.I • basisVec n) E : ℂ) * f E) -
      (rnDiag V (δj - basisVec n) E : ℂ) * f E) B μ := hadd1.sub (hfi _)
  rw [integral_sub hsub1 hI2, integral_sub hadd1 (hfi _), integral_add (hfi _) hI1,
    integral_const_mul, integral_const_mul, setIntegral_rnDiag_mul_bdd,
    setIntegral_rnDiag_mul_bdd, setIntegral_rnDiag_mul_bdd, setIntegral_rnDiag_mul_bdd]
  exact ContinuousLinearMap.inner_polarization
    ((schrodingerSpectralPVM V).integral f * (schrodingerSpectralPVM V).proj B hB)
    (basisVec n) δj

private lemma setIntegral_polDensity (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (n : ℤ) (j : Fin 2)
    (B : Set ℝ) (hB : MeasurableSet B) :
    ∫ E in B, polDensity V n j E ∂(univMeasure V) =
      ⟪basisVec n, (schrodingerSpectralPVM V).proj B hB (basisVec (j : ℤ))⟫_ℂ := by
  simpa [map_one, ContinuousLinearMap.one_def] using
    setIntegral_bdd_mul_polDensity V n j 1 B hB

private lemma ae_polDensity_formalDiff (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (n : ℤ) (j : Fin 2) :
    ∀ᵐ (E : ℝ) ∂(univMeasure V),
      (E : ℂ) * polDensity V n j E =
        polDensity V (n + 1) j E + (V n : ℂ) * polDensity V n j E +
          polDensity V (n - 1) j E := by
  let μ := univMeasure V
  let H := discreteSchrodinger V
  have hH : IsSelfAdjoint H := isSelfAdjoint_discreteSchrodinger V
  let P := schrodingerSpectralPVM V
  obtain ⟨g₀, hg₀_int, hg₀_eq⟩ := exists_cutoff_symbol V
  have hμ_supp : ∀ᵐ E ∂μ, g₀ E = (E : ℂ) := by
    have h0 : μ (Icc (-‖H‖) ‖H‖)ᶜ = 0 := by
      change (schrodingerScalarMeasure V (basisVec 0) +
        schrodingerScalarMeasure V (basisVec 1)) (Icc (-‖H‖) ‖H‖)ᶜ = 0
      rw [add_apply, schrodingerScalarMeasure_compl_norm_eq_zero,
        schrodingerScalarMeasure_compl_norm_eq_zero, add_zero]
    rw [ae_iff]
    refine measure_mono_null (fun E hE ↦ ?_) h0
    intro hmem
    exact hE (hg₀_eq E hmem)
  have hlhs_int : Integrable (fun E ↦ g₀ E * polDensity V n j E) μ := by
    refine ((polDensity_integrable V n j).norm.const_mul ‖g₀‖).mono'
      (g₀.measurable.aestronglyMeasurable.mul
        (polDensity_integrable V n j).aestronglyMeasurable)
      (Eventually.of_forall fun E ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (g₀.norm_coe_le_norm E) (norm_nonneg _)
  have hrhs_int : Integrable (fun E ↦
      polDensity V (n + 1) j E + (V n : ℂ) * polDensity V n j E +
        polDensity V (n - 1) j E) μ :=
    ((polDensity_integrable V (n + 1) j).add
      ((polDensity_integrable V n j).const_mul _)).add (polDensity_integrable V (n - 1) j)
  have hae_g₀ : ∀ᵐ E ∂μ, g₀ E * polDensity V n j E =
      polDensity V (n + 1) j E + (V n : ℂ) * polDensity V n j E +
        polDensity V (n - 1) j E := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hlhs_int hrhs_int fun B hB _ ↦ ?_
    rw [setIntegral_bdd_mul_polDensity V n j g₀ B hB, hg₀_int]
    have hVmul : IntegrableOn (fun E ↦ (V n : ℂ) * polDensity V n j E) B μ :=
      ((polDensity_integrable V n j).const_mul (V n : ℂ)).integrableOn
    have hadd1 : IntegrableOn (fun E ↦ polDensity V (n + 1) j E +
        (V n : ℂ) * polDensity V n j E) B μ :=
      (polDensity_integrable V (n + 1) j).integrableOn.add hVmul
    rw [integral_add hadd1 (polDensity_integrable V (n - 1) j).integrableOn,
      integral_add (polDensity_integrable V (n + 1) j).integrableOn hVmul,
      setIntegral_polDensity V (n + 1) j B hB, setIntegral_polDensity V (n - 1) j B hB,
      integral_const_mul (V n : ℂ) (polDensity V n j), setIntegral_polDensity V n j B hB]
    have hHadj : ⟪basisVec n, (H * P.proj B hB) (basisVec (j : ℤ))⟫_ℂ =
        ⟪H (basisVec n), P.proj B hB (basisVec (j : ℤ))⟫_ℂ := by
      change ⟪basisVec n, H (P.proj B hB (basisVec (j : ℤ)))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hH.star_eq]
    dsimp only [P] at hHadj ⊢
    rw [hHadj, discreteSchrodinger_basisVec V n]
    simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal]
  filter_upwards [hμ_supp, hae_g₀] with E hEs hEg
  simpa [hEs] using hEg

private lemma ae_polDensity_trace (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    ∀ᵐ E ∂(univMeasure V), polDensity V 0 0 E + polDensity V 1 1 E = 1 := by
  let P := schrodingerSpectralPVM V
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((polDensity_integrable V 0 0).add (polDensity_integrable V 1 1))
    (integrable_const 1) fun B hB _ ↦ ?_
  rw [integral_add (polDensity_integrable V 0 0).integrableOn
    (polDensity_integrable V 1 1).integrableOn,
    setIntegral_polDensity V 0 0 B hB, setIntegral_polDensity V 1 1 B hB,
    setIntegral_const, Complex.real_smul, mul_one]
  have h0 : ⟪basisVec 0, P.proj B hB (basisVec ((0 : Fin 2) : ℤ))⟫_ℂ =
      ((P.diag (basisVec 0) B).toReal : ℂ) := by
    simpa using P.inner_proj B hB (basisVec 0)
  have h1 : ⟪basisVec 1, P.proj B hB (basisVec ((1 : Fin 2) : ℤ))⟫_ℂ =
      ((P.diag (basisVec 1) B).toReal : ℂ) := by
    simpa using P.inner_proj B hB (basisVec 1)
  rw [h0, h1, ← Complex.ofReal_add]
  congr 1
  simp only [measureReal_def, univMeasure, add_apply, ← schrodingerSpectralPVM_diag]
  exact (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)).symm

private lemma ae_polDensity_cs (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (n : ℤ) (j : Fin 2) :
    ∀ᵐ E ∂(univMeasure V),
      ‖polDensity V n j E‖ ^ 2 ≤ rnDiag V (basisVec n) E * rnDiag V (basisVec (j : ℤ)) E := by
  let μ := univMeasure V
  let P := schrodingerSpectralPVM V
  let δj := basisVec (j : ℤ)
  have hquad_ae : ∀ q : ℚ × ℚ, ∀ᵐ E ∂μ,
      0 ≤ rnDiag V (basisVec n) E +
        2 * (((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) * polDensity V n j E).re +
        ‖((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ ^ 2 * rnDiag V δj E := by
    intro q
    let c : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
    let f : ℝ → ℝ := fun E ↦
      rnDiag V (basisVec n) E + 2 * (c * polDensity V n j E).re + ‖c‖ ^ 2 * rnDiag V δj E
    have hre_int : Integrable (fun E ↦ (c * polDensity V n j E).re) μ :=
      Complex.reCLM.integrable_comp ((polDensity_integrable V n j).const_mul c)
    have hf_int : Integrable f μ :=
      ((rnDiag_integrable V _).add (hre_int.const_mul 2)).add ((rnDiag_integrable V _).const_mul _)
    refine ae_nonneg_of_forall_setIntegral_nonneg hf_int fun B hB ↦ ?_
    have hint_re : ∫ E in B, (c * polDensity V n j E).re ∂μ =
        (c * ⟪basisVec n, P.proj B hB δj⟫_ℂ).re := by
      have hcomp := Complex.reCLM.integral_comp_comm (μ := μ.restrict B)
        (((polDensity_integrable V n j).const_mul c).integrableOn (s := B))
      dsimp only [μ] at hcomp
      simpa [Complex.reCLM_apply, integral_const_mul, setIntegral_polDensity V n j B hB] using
        hcomp
    have h_lhs : ∫ E in B, f E ∂μ = ((P.diag (basisVec n) B).toReal) +
        2 * (c * ⟪basisVec n, P.proj B hB δj⟫_ℂ).re + ‖c‖ ^ 2 * ((P.diag δj B).toReal) := by
      dsimp only [f]
      have h1 : IntegrableOn (fun E ↦ 2 * (c * polDensity V n j E).re) B μ :=
        (hre_int.const_mul 2).integrableOn
      have h2 : IntegrableOn (fun E ↦ ‖c‖ ^ 2 * rnDiag V δj E) B μ :=
        ((rnDiag_integrable V δj).const_mul _).integrableOn
      have h12 : IntegrableOn (fun E ↦ rnDiag V (basisVec n) E +
          2 * (c * polDensity V n j E).re) B μ :=
        (rnDiag_integrable V (basisVec n)).integrableOn.add h1
      rw [integral_add h12 h2, integral_add (rnDiag_integrable V (basisVec n)).integrableOn h1,
        integral_const_mul, integral_const_mul, setIntegral_rnDiag V (basisVec n) B hB,
        setIntegral_rnDiag V δj B hB, hint_re]
    rw [h_lhs]
    have hpos_vec : 0 ≤ (P.diag (basisVec n + c • δj) B).toReal := ENNReal.toReal_nonneg
    have h_exp : ((P.diag (basisVec n + c • δj) B).toReal : ℂ) =
        (((P.diag (basisVec n) B).toReal +
          2 * (c * ⟪basisVec n, P.proj B hB δj⟫_ℂ).re +
          ‖c‖ ^ 2 * (P.diag δj B).toReal : ℝ) : ℂ) := by
      rw [← P.inner_proj B hB (basisVec n + c • δj), map_add, map_smul, inner_add_left,
        inner_add_right, inner_add_right, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, P.inner_proj B hB (basisVec n), P.inner_proj B hB δj]
      have hsym : ⟪δj, P.proj B hB (basisVec n)⟫_ℂ =
          starRingEnd ℂ ⟪basisVec n, P.proj B hB δj⟫_ℂ := by
        rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, (P.isSelfAdjoint_proj B hB).star_eq]
      rw [hsym]
      have hcc : c * (starRingEnd ℂ c * ((P.diag δj B).toReal : ℂ)) =
          ((‖c‖ ^ 2 * (P.diag δj B).toReal : ℝ) : ℂ) := by
        rw [← mul_assoc, Complex.mul_conj']; push_cast; ring
      have h2re : c * ⟪basisVec n, P.proj B hB δj⟫_ℂ +
          starRingEnd ℂ c * starRingEnd ℂ ⟪basisVec n, P.proj B hB δj⟫_ℂ =
          ((2 * (c * ⟪basisVec n, P.proj B hB δj⟫_ℂ).re : ℝ) : ℂ) := by
        rw [← map_mul, Complex.add_conj]
      rw [show ((P.diag (basisVec n) B).toReal : ℂ) + c * ⟪basisVec n, P.proj B hB δj⟫_ℂ +
          (starRingEnd ℂ c * starRingEnd ℂ ⟪basisVec n, P.proj B hB δj⟫_ℂ +
            c * (starRingEnd ℂ c * ((P.diag δj B).toReal : ℂ))) =
          ((P.diag (basisVec n) B).toReal : ℂ) +
            (c * ⟪basisVec n, P.proj B hB δj⟫_ℂ +
              starRingEnd ℂ c * starRingEnd ℂ ⟪basisVec n, P.proj B hB δj⟫_ℂ) +
            c * (starRingEnd ℂ c * ((P.diag δj B).toReal : ℂ)) by ring, h2re, hcc]
      push_cast; ring
    have h_eq := Complex.ofReal_injective h_exp
    linarith
  filter_upwards [ae_all_iff.mpr hquad_ae] with E hE
  exact norm_sq_le_of_forall_quad_nonneg ENNReal.toReal_nonneg hE

private lemma ae_tsum_weighted_rnDeriv_lt_top (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    ∀ᵐ E ∂(univMeasure V),
      (∑' n : ℤ, ENNReal.ofReal ((1 + |(n : ℝ)|) ^ (-2 : ℝ)) *
        ((schrodingerSpectralPVM V).diag (basisVec n)).rnDeriv (univMeasure V) E) < ⊤ := by
  let μ := univMeasure V
  let P := schrodingerSpectralPVM V
  let w : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((1 + |(n : ℝ)|) ^ (-2 : ℝ))
  refine ae_lt_top (Measurable.tsum fun n ↦
    measurable_const.mul (Measure.measurable_rnDeriv _ _)) ?_
  rw [lintegral_tsum (f := fun n E ↦ w n * (P.diag (basisVec n)).rnDeriv μ E) fun n ↦
    (measurable_const.mul (Measure.measurable_rnDeriv _ _)).aemeasurable]
  have hterm : ∀ n : ℤ, ∫⁻ E, w n * (P.diag (basisVec n)).rnDeriv μ E ∂μ = w n := fun n ↦ by
    rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
      Measure.lintegral_rnDeriv (diag_ac_univMeasure V (basisVec n))]
    have huniv : P.diag (basisVec n) Set.univ = 1 := by
      rw [← P.enorm_sq_proj_apply Set.univ MeasurableSet.univ (basisVec n), P.proj_univ,
        ContinuousLinearMap.id_apply, ← ofReal_norm,
        show ‖basisVec n‖ = 1 by simp [basisVec], ENNReal.ofReal_one, one_pow]
    rw [huniv, mul_one]
  rw [tsum_congr hterm]
  dsimp only [w]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) summable_inv_one_add_abs_sq]
  exact ENNReal.ofReal_lt_top.ne

/-- **Berezanskii–Schnol dominating-measure concentration**: for any bounded real potential
$V \in \ell^\infty(\mathbb{Z}; \mathbb{R})$ and almost every energy $E \in \mathbb{R}$ with respect
to $\mu = \mu_{\delta_0} + \mu_{\delta_1}$, there exists a nonzero formal solution
$u : \mathbb{Z} \to \mathbb{C}$ of $\tau_{1,V} u = E u$ satisfying the linear growth bound
$\|u_n\| \le C(1 + |n|)$. -/
theorem ae_exists_linearlyBounded_formalDiff_of_discreteSchrodinger
    (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    ∀ᵐ (E : ℝ) ∂(schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1) +
      schrodingerScalarMeasure V (lp.single 2 (1 : ℤ) 1)),
      ∃ u : ℤ → ℂ, u ≠ 0 ∧
        (∀ n : ℤ, formalDiff 1 V u n = (E : ℂ) * u n) ∧
        ∃ C > 0, ∀ n : ℤ, ‖u n‖ ≤ C * (1 + |(n : ℝ)|) := by
  let μ := univMeasure V
  let P := schrodingerSpectralPVM V
  let w : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((1 + |(n : ℝ)|) ^ (-2 : ℝ))
  have hae_le_one : ∀ j : Fin 2, ∀ᵐ E ∂μ, rnDiag V (basisVec (j : ℤ)) E ≤ 1 := fun j ↦ by
    have hle : (schrodingerSpectralPVM V).diag (basisVec (j : ℤ)) ≤ univMeasure V := by
      rw [schrodingerSpectralPVM_diag, univMeasure]
      fin_cases j
      · exact le_add_of_nonneg_right bot_le
      · exact le_add_of_nonneg_left bot_le
    filter_upwards [Measure.rnDeriv_le_one_of_le hle] with E hE
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [rnDiag] using hE)
  change ∀ᵐ (E : ℝ) ∂μ, _
  filter_upwards [ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ ae_polDensity_formalDiff V n j,
    ae_polDensity_trace V, ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ ae_polDensity_cs V n j,
    ae_all_iff.mpr hae_le_one, ae_tsum_weighted_rnDeriv_lt_top V]
    with E hE_sol hE_tr hE_cs hE_le1 hE_tsum
  have hex_j : ∃ j : Fin 2, (fun n : ℤ ↦ polDensity V n j E) ≠ 0 := by
    by_contra h0
    push Not at h0
    have h00 : polDensity V 0 0 E = 0 := congrFun (h0 0) 0
    have h11 : polDensity V 1 1 E = 0 := congrFun (h0 1) 1
    rw [h00, h11, add_zero] at hE_tr
    exact zero_ne_one hE_tr
  obtain ⟨j, hj_ne⟩ := hex_j
  let u : ℤ → ℂ := fun n ↦ polDensity V n j E
  refine ⟨u, hj_ne, fun n ↦ ?_, ?_⟩
  · rw [formalDiff_apply]
    simpa [u] using (hE_sol n j).symm
  · let M : ℝ := (∑' n : ℤ, w n * (P.diag (basisVec n)).rnDeriv μ E).toReal
    refine ⟨Real.sqrt M + 1, by positivity, fun n ↦ ?_⟩
    have hle_M := le_tsum (fun m ↦ w m * (P.diag (basisVec m)).rnDeriv μ E) n
    have htoReal : ((1 + |(n : ℝ)|) ^ (-2 : ℝ)) * rnDiag V (basisVec n) E ≤ M := by
      have h1 := ENNReal.toReal_mono hE_tsum.ne hle_M
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have hpos1 : (0 : ℝ) < 1 + |(n : ℝ)| := by positivity
    have hr_bound : rnDiag V (basisVec n) E ≤ M * (1 + |(n : ℝ)|) ^ 2 := by
      have h2 : (1 + |(n : ℝ)|) ^ (-2 : ℝ) = ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos1.le, Real.rpow_natCast]
      rw [h2, inv_mul_le_iff₀ (by positivity)] at htoReal
      linarith
    have hsq : ‖u n‖ ^ 2 ≤ ((Real.sqrt M + 1) * (1 + |(n : ℝ)|)) ^ 2 := by
      calc ‖u n‖ ^ 2
          ≤ rnDiag V (basisVec n) E * rnDiag V (basisVec (j : ℤ)) E := hE_cs n j
        _ ≤ (M * (1 + |(n : ℝ)|) ^ 2) * 1 :=
            mul_le_mul hr_bound (hE_le1 j) ENNReal.toReal_nonneg (by positivity)
        _ = (Real.sqrt M * (1 + |(n : ℝ)|)) ^ 2 := by
            rw [mul_one, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
        _ ≤ ((Real.sqrt M + 1) * (1 + |(n : ℝ)|)) ^ 2 := by
            gcongr; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Closed-support spectral containment**: if $S \subseteq \mathbb{R}$ is closed and holds
almost everywhere with respect to the dominating scalar spectral measure
$\mu = \mu_{\delta_0} + \mu_{\delta_1}$, then $\mathrm{Spec}_{\mathbb{R}}(H_V) \subseteq S$. -/
theorem spectrum_discreteSchrodinger_subset_of_isClosed_ae_mem
    (V : lp (fun _ : ℤ ↦ ℝ) ⊤) {S : Set ℝ} (hS : IsClosed S)
    (hae : ∀ᵐ E ∂(schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1) +
      schrodingerScalarMeasure V (lp.single 2 (1 : ℤ) 1)), E ∈ S) :
    spectrum ℝ (discreteSchrodinger V) ⊆ S := by
  intro E hE_spec
  by_contra hE_not
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl E hE_not
  have hμ_null :
      (schrodingerScalarMeasure V (basisVec 0) +
        schrodingerScalarMeasure V (basisVec 1)) (Metric.ball E r) = 0 :=
    measure_mono_null hball (ae_iff.mp hae)
  rw [add_apply, add_eq_zero] at hμ_null
  have hproj0 : (schrodingerSpectralPVM V).proj (Metric.ball E r) measurableSet_ball = 0 := by
    rw [schrodingerSpectralPVM_def]
    rw [schrodingerScalarMeasure_def, schrodingerScalarMeasure_def] at hμ_null
    exact (jacobiSpectralPVM_proj_eq_zero_iff V (fun _ ↦ one_ne_zero) measurableSet_ball).mpr
      hμ_null
  let H := discreteSchrodinger V
  have hH : IsSelfAdjoint H := isSelfAdjoint_discreteSchrodinger V
  have := hH.isStarNormal
  have := nontrivial_l2
  let κ : spectrum ℂ H → ℝ := fun z ↦ (z : ℂ).re
  let U : Set (spectrum ℂ H) := κ ⁻¹' Metric.ball E r
  have hU : IsOpen U := isOpen_ball.preimage (Complex.continuous_re.comp continuous_subtype_val)
  have hspec_proj0 : H.spectralPVM.proj U hU.measurableSet = 0 := by
    have hPVM : schrodingerSpectralPVM V = H.realSpectralPVM hH := by
      rw [schrodingerSpectralPVM_def, jacobiSpectralPVM_def]
      simp only [H, discreteSchrodinger_def]
    rw [hPVM, H.realSpectralPVM_proj hH (Metric.ball E r) measurableSet_ball] at hproj0
    exact (H.spectralPVM.proj_congr rfl _ _).trans hproj0
  have hU_empty : U = ∅ := (H.spectralPVM_proj_eq_zero_iff hU).mp hspec_proj0
  have hEC : (E : ℂ) ∈ spectrum ℂ H :=
    hH.spectrumRestricts.algebraMap_image ▸ ⟨E, hE_spec, rfl⟩
  have hmemU : (⟨(E : ℂ), hEC⟩ : spectrum ℂ H) ∈ U := by
    change E ∈ Metric.ball E r
    exact Metric.mem_ball_self hr
  rw [hU_empty] at hmemU
  exact hmemU

end JacobiOperator
