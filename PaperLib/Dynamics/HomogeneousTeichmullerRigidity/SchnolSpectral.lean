module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger

import PaperLib.Analysis.Spectral.JacobiOperator.Cyclicity
import PaperLib.Analysis.Spectral.JacobiPurity
import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral

/-!
# Berezanskii–Schnol Spectral Criterion for Discrete Schrödinger Operators

This helper module establishes the Berezanskii–Schnol criterion for Anderson localization of
bounded discrete Schrödinger operators $H_V = \Delta + V$ on $\ell^2(\mathbb{Z}; \mathbb{C})$:
if every nonzero linearly bounded formal generalized eigenfunction of $H_V$ at a real energy
$E \in \mathbb{R}$ decays exponentially, then $H_V$ exhibits Anderson localization
(`HasAndersonLocalization`).

The proof differentiates the polarized matrix elements
$\langle \delta_n, E_{H_V}(\cdot)\delta_j\rangle$ ($j \in \{0, 1\}$) with respect to the
universal dominating spectral measure $\mu = \mu_{\delta_0} + \mu_{\delta_1}$ via Radon–Nikodym
derivatives, obtaining a family of linearly bounded formal generalized eigenfunctions for
$\mu$-a.e. energy $E \in \mathbb{R}$.

## Main declarations

- `Dynamics.hasAndersonLocalization_discreteSchrodinger_of_poly_bound_exp_decay`: proved under
  standard Lean axioms, Berezanskii–Schnol criterion for `HasAndersonLocalization
  (discreteSchrodinger V)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology PaperLib.Dynamics
open scoped ENNReal NNReal InnerProductSpace

local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

namespace Dynamics

private abbrev basisVec (n : ℤ) : ℓ²ℤ := lp.single 2 n (1 : ℂ)

private lemma discreteSchrodinger_basisVec (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (n : ℤ) :
    JacobiOperator.discreteSchrodinger V (basisVec n) =
      basisVec (n + 1) + (V n : ℂ) • basisVec n + basisVec (n - 1) := by
  ext k
  rw [JacobiOperator.discreteSchrodinger_apply]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec,
    lp.coeFn_single, Pi.single_apply]
  split_ifs <;> simp_all <;> omega

private lemma isSelfAdjoint_discreteSchrodinger (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    IsSelfAdjoint (JacobiOperator.discreteSchrodinger V) := by
  rw [JacobiOperator.discreteSchrodinger_def]
  exact JacobiOperator.isSelfAdjoint_jacobiOperator 1 V

private lemma nontrivial_l2 : Nontrivial ℓ²ℤ :=
  ⟨⟨basisVec 0, 0, fun h ↦ by simpa [basisVec] using congrArg (fun v : ℓ²ℤ ↦ v 0) h⟩⟩

private lemma exists_cutoff_symbol (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    ∃ g₀ : TauCeti.BoundedBorelFunction ℝ,
      (PaperLib.JacobiOperator.schrodingerSpectralPVM V).integral g₀ =
        JacobiOperator.discreteSchrodinger V ∧
      ∀ E : ℝ, E ∈ Icc (-‖JacobiOperator.discreteSchrodinger V‖)
        ‖JacobiOperator.discreteSchrodinger V‖ → g₀ E = (E : ℂ) := by
  let H := JacobiOperator.discreteSchrodinger V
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
  · have hPVM : PaperLib.JacobiOperator.schrodingerSpectralPVM V = H.realSpectralPVM hH := by
      rw [PaperLib.JacobiOperator.schrodingerSpectralPVM_def,
        PaperLib.JacobiOperator.jacobiSpectralPVM_def]
      simp only [H, JacobiOperator.discreteSchrodinger_def]
    rw [hPVM]
    change (H.realSpectralPVM hH).integral g₀ = H
    rw [H.integral_realSpectralPVM hH g₀]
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
    PaperLib.JacobiOperator.schrodingerScalarMeasure V ψ
      (Icc (-‖JacobiOperator.discreteSchrodinger V‖)
        ‖JacobiOperator.discreteSchrodinger V‖)ᶜ = 0 := by
  have := nontrivial_l2
  let H := JacobiOperator.discreteSchrodinger V
  have hH : IsSelfAdjoint H := isSelfAdjoint_discreteSchrodinger V
  have := hH.isStarNormal
  have hdiag : PaperLib.JacobiOperator.schrodingerScalarMeasure V ψ =
      (H.realSpectralPVM hH).diag ψ := by
    rw [PaperLib.JacobiOperator.schrodingerScalarMeasure_def,
      PaperLib.JacobiOperator.jacobiScalarMeasure_def,
      PaperLib.JacobiOperator.jacobiSpectralPVM_def]
    simp only [H, JacobiOperator.discreteSchrodinger_def]
  rw [hdiag]
  change (H.realSpectralPVM hH).diag ψ (Icc (-‖H‖) ‖H‖)ᶜ = 0
  have hκ : Measurable (fun z : spectrum ℂ H ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [H.realSpectralPVM_diag hH ψ, Measure.map_apply hκ measurableSet_Icc.compl]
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
      ext E
      simp only [mem_inter_iff, Function.mem_support, ne_eq, neg_eq_zero, and_iff_right_iff_imp]
      intro hEB; exact ne_of_lt hEB
    have hpos_neg : 0 < ∫ E in B, (-g E) ∂μ := by
      refine (integral_pos_iff_support_of_nonneg_ae hneg_ae hg_int.neg.integrableOn).mpr ?_
      rw [Measure.restrict_apply' hB_meas, hsup]
      exact hB_pos
    rw [integral_neg] at hpos_neg
    have hge : 0 ≤ ∫ E in B, g E ∂μ := by
      rw [← setIntegral_congr_ae hB_meas (hfg.mono fun E hE _ ↦ hE)]
      exact hnonneg B hB_meas
    linarith
  have hg_nonneg : ∀ᵐ E ∂μ, 0 ≤ g E := by
    rw [ae_iff]
    have hset : {E : ℝ | ¬0 ≤ g E} = B := by ext E; simp [B, not_le]
    rw [hset]; exact hB_zero
  filter_upwards [hfg, hg_nonneg] with E hE1 hE2
  linarith

private lemma norm_sq_le_of_forall_quad_nonneg {a b : ℝ} {z : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hquad : ∀ q : ℚ × ℚ,
      0 ≤ a + 2 * (((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) * z).re +
        ‖((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ ^ 2 * b) :
    ‖z‖ ^ 2 ≤ a * b := by
  have hcont : Continuous (fun c : ℂ ↦ a + 2 * (c * z).re + ‖c‖ ^ 2 * b) := by
    fun_prop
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
      have hz_pos : 0 < ‖z‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hzn_ne : ‖z‖ ≠ 0 := fun h0 ↦ hne (by simp [h0])
      let t : ℝ := (a + 1) / (2 * ‖z‖ ^ 2)
      have hct := hall (-(t : ℂ) * starRingEnd ℂ z)
      have hre : ((-(t : ℂ) * starRingEnd ℂ z) * z).re = -t * ‖z‖ ^ 2 := by
        rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_neg,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre, mul_zero, add_zero] at hct
      have ht_val : 2 * (-t * ‖z‖ ^ 2) = -(a + 1) := by
        dsimp only [t]; field_simp [hzn_ne]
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
    have hp_shift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hp
    refine hp_shift.congr fun k ↦ ?_
    rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one, add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun k ↦ ?_, hnat.congr fun k ↦ ?_⟩
  · simp
  · simp

private lemma measure_compl_positiveSingletons_eq_zero_of_countable {μ : Measure ℝ}
    {D : Set ℝ} (hD : D.Countable) (hμ : μ Dᶜ = 0) :
    μ (Measure.positiveSingletons μ)ᶜ = 0 := by
  have hsub : (Measure.positiveSingletons μ)ᶜ ⊆ Dᶜ ∪ (D \ Measure.positiveSingletons μ) := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inr ⟨hxD, hx⟩
    · exact Or.inl hxD
  refine measure_mono_null hsub (measure_union_null hμ ?_)
  have hDc : (D \ Measure.positiveSingletons μ).Countable := hD.mono sdiff_subset
  have : Countable ↥(D \ Measure.positiveSingletons μ) := hDc.to_subtype
  have hcov : (D \ Measure.positiveSingletons μ) =
      ⋃ x : ↥(D \ Measure.positiveSingletons μ), ({(x : ℝ)} : Set ℝ) := by ext; simp
  rw [hcov]
  exact measure_iUnion_null fun x ↦ by simpa using (x.2.2 : (x : ℝ) ∉ Measure.positiveSingletons μ)

/-- **Berezanskii–Schnol criterion for Anderson localization**: for any bounded real potential
$V \in \ell^\infty(\mathbb{Z}; \mathbb{R})$, if every nonzero linearly bounded formal solution
$u : \mathbb{Z} \to \mathbb{C}$ of $\tau_{1,V} u = E u$ ($E \in \mathbb{R}$) decays
exponentially, then `JacobiOperator.discreteSchrodinger V` exhibits Anderson localization. -/
theorem hasAndersonLocalization_discreteSchrodinger_of_poly_bound_exp_decay
    (V : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (hdec : ∀ (E : ℝ) (u : ℤ → ℂ), u ≠ 0 →
      (∀ n : ℤ, JacobiOperator.formalDiff 1 V u n = (E : ℂ) * u n) →
      (∃ C > 0, ∀ n : ℤ, ‖u n‖ ≤ C * (1 + |(n : ℝ)|)) →
      ∃ C' > 0, ∃ γ > 0, ∀ n : ℤ, ‖u n‖ ≤ C' * Real.exp (-γ * |(n : ℝ)|)) :
    HasAndersonLocalization (JacobiOperator.discreteSchrodinger V) := by
  let H := JacobiOperator.discreteSchrodinger V
  have hH : IsSelfAdjoint H := isSelfAdjoint_discreteSchrodinger V
  let P := PaperLib.JacobiOperator.schrodingerSpectralPVM V
  let μ : Measure ℝ := P.diag (basisVec 0) + P.diag (basisVec 1)
  have hdiag_fin : ∀ ψ : ℓ²ℤ, IsFiniteMeasure (P.diag ψ) := fun ψ ↦ P.diag_finite ψ
  have hμ_fin : IsFiniteMeasure μ := by
    have := hdiag_fin (basisVec 0)
    have := hdiag_fin (basisVec 1)
    infer_instance
  have h_ac : ∀ ψ : ℓ²ℤ, P.diag ψ ≪ μ := fun ψ ↦ by
    simpa only [P, μ, PaperLib.JacobiOperator.schrodingerSpectralPVM_diag] using
      PaperLib.JacobiOperator.schrodingerScalarMeasure_absolutelyContinuous V ψ
  let r : ℓ²ℤ → ℝ → ℝ := fun ψ E ↦ ((P.diag ψ).rnDeriv μ E).toReal
  have hr_nonneg : ∀ ψ E, 0 ≤ r ψ E := fun _ _ ↦ ENNReal.toReal_nonneg
  have hr_int : ∀ ψ : ℓ²ℤ, Integrable (r ψ) μ := fun ψ ↦ by
    have := hdiag_fin ψ
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (P.diag ψ) := integrable_const 1
    simpa [r] using (integrable_toReal_rnDeriv_mul_iff (h_ac ψ)).mpr h1
  have hr_setInt : ∀ (ψ : ℓ²ℤ) (B : Set ℝ), MeasurableSet B →
      ∫ E in B, r ψ E ∂μ = ((P.diag ψ) B).toReal := fun ψ B hB ↦ by
    have := hdiag_fin ψ
    have h := setIntegral_toReal_rnDeriv_mul (h_ac ψ) (f := fun _ ↦ (1 : ℝ)) hB
    simpa [r, measureReal_def] using h
  have hr_setInt_bdd : ∀ (ψ : ℓ²ℤ) (f : TauCeti.BoundedBorelFunction ℝ) (B : Set ℝ)
      (hB : MeasurableSet B),
      ∫ E in B, (r ψ E : ℂ) * f E ∂μ =
        ⟪ψ, (P.integral f * P.proj B hB) ψ⟫_ℂ := fun ψ f B hB ↦ by
    have := hdiag_fin ψ
    let hB_fun : TauCeti.BoundedBorelFunction ℝ :=
      TauCeti.BoundedBorelFunction.indicator B hB 1
    have h1 := setIntegral_rnDeriv_smul (h_ac ψ) (f := fun E ↦ f E) hB
    have h2 : ∫ E in B, f E ∂(P.diag ψ) = ∫ E, (f * hB_fun) E ∂(P.diag ψ) := by
      rw [← integral_indicator hB]
      congr 1; ext E
      by_cases hEB : E ∈ B
      · simp [hB_fun, indicator_of_mem hEB]
      · simp [hB_fun, indicator_of_notMem hEB]
    have h3 : P.integral (f * hB_fun) = P.integral f * P.proj B hB := by
      rw [map_mul, P.integral_indicator hB]
    calc ∫ E in B, (r ψ E : ℂ) * f E ∂μ
        = ∫ E in B, r ψ E • f E ∂μ := by simp [Complex.real_smul]
      _ = ∫ E in B, f E ∂(P.diag ψ) := h1
      _ = ∫ E, (f * hB_fun) E ∂(P.diag ψ) := h2
      _ = ⟪ψ, P.integral (f * hB_fun) ψ⟫_ℂ := P.integral_diag_eq_inner_integral (f * hB_fun) ψ
      _ = ⟪ψ, (P.integral f * P.proj B hB) ψ⟫_ℂ := by rw [h3]
  -- Define polarized Radon-Nikodym densities g_{n, j}(E)
  let δj : Fin 2 → ℓ²ℤ := fun j ↦ basisVec (j : ℤ)
  let g : ℤ → Fin 2 → ℝ → ℂ := fun n j E ↦
    (1 / 4 : ℂ) *
      (((r (δj j + basisVec n) E : ℂ) + Complex.I * (r (δj j + Complex.I • basisVec n) E : ℂ)) -
        (r (δj j - basisVec n) E : ℂ) - Complex.I * (r (δj j - Complex.I • basisVec n) E : ℂ))
  have hg_int : ∀ n j, Integrable (g n j) μ := fun n j ↦ by
    have hci : ∀ ψ : ℓ²ℤ, Integrable (fun E ↦ (r ψ E : ℂ)) μ := fun ψ ↦
      (hr_int ψ).ofReal
    exact ((((hci _).add ((hci _).const_mul _)).sub (hci _)).sub
      ((hci _).const_mul _)).const_mul _
  have hg_setInt_bdd : ∀ (n : ℤ) (j : Fin 2) (f : TauCeti.BoundedBorelFunction ℝ)
      (B : Set ℝ) (hB : MeasurableSet B),
      ∫ E in B, f E * g n j E ∂μ = ⟪basisVec n, (P.integral f * P.proj B hB) (δj j)⟫_ℂ := by
    intro n j f B hB
    have hfi : ∀ ψ : ℓ²ℤ, IntegrableOn (fun E ↦ (r ψ E : ℂ) * f E) B μ := fun ψ ↦ by
      have hint : Integrable (fun E ↦ (r ψ E : ℂ) * f E) μ := by
        refine ((hr_int ψ).norm.const_mul ‖f‖).mono' ?_ (Eventually.of_forall fun E ↦ ?_)
        · exact ((hr_int ψ).ofReal.aestronglyMeasurable).mul f.measurable.aestronglyMeasurable
        · rw [norm_mul, Complex.norm_real, mul_comm]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm E) (norm_nonneg _)
      exact hint.integrableOn
    have hsplit : ∀ E : ℝ, f E * g n j E =
        (1 / 4 : ℂ) * (((r (δj j + basisVec n) E : ℂ) * f E +
          Complex.I * ((r (δj j + Complex.I • basisVec n) E : ℂ) * f E)) -
          (r (δj j - basisVec n) E : ℂ) * f E -
          Complex.I * ((r (δj j - Complex.I • basisVec n) E : ℂ) * f E)) := fun E ↦ by
      dsimp only [g]; ring
    simp_rw [hsplit]
    rw [integral_const_mul]
    have hI1 : IntegrableOn (fun E ↦ Complex.I * ((r (δj j + Complex.I • basisVec n) E : ℂ) * f E))
        B μ := (hfi _).const_mul _
    have hI2 : IntegrableOn (fun E ↦ Complex.I * ((r (δj j - Complex.I • basisVec n) E : ℂ) * f E))
        B μ := (hfi _).const_mul _
    have hadd1 : IntegrableOn (fun E ↦ (r (δj j + basisVec n) E : ℂ) * f E +
        Complex.I * ((r (δj j + Complex.I • basisVec n) E : ℂ) * f E)) B μ := (hfi _).add hI1
    have hsub1 : IntegrableOn (fun E ↦ (r (δj j + basisVec n) E : ℂ) * f E +
        Complex.I * ((r (δj j + Complex.I • basisVec n) E : ℂ) * f E) -
        (r (δj j - basisVec n) E : ℂ) * f E) B μ := hadd1.sub (hfi _)
    rw [integral_sub hsub1 hI2, integral_sub hadd1 (hfi _), integral_add (hfi _) hI1,
      integral_const_mul, integral_const_mul,
      hr_setInt_bdd _ f B hB, hr_setInt_bdd _ f B hB,
      hr_setInt_bdd _ f B hB, hr_setInt_bdd _ f B hB]
    exact ContinuousLinearMap.inner_polarization (P.integral f * P.proj B hB)
      (basisVec n) (δj j)
  have hg_setInt : ∀ (n : ℤ) (j : Fin 2) (B : Set ℝ) (hB : MeasurableSet B),
      ∫ E in B, g n j E ∂μ = ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ := fun n j B hB ↦ by
    have h1 := hg_setInt_bdd n j 1 B hB
    simpa [map_one, ContinuousLinearMap.one_def] using h1
  -- Step 1: Cutoff symbol g₀ and a.e. formal eigenfunction equation
  obtain ⟨g₀, hg₀_int, hg₀_eq⟩ := exists_cutoff_symbol V
  have hμ_supp : ∀ᵐ E ∂μ, g₀ E = (E : ℂ) := by
    have h0 : μ (Icc (-‖H‖) ‖H‖)ᶜ = 0 := by
      simp only [μ, P, add_apply, PaperLib.JacobiOperator.schrodingerSpectralPVM_diag]
      rw [schrodingerScalarMeasure_compl_norm_eq_zero,
        schrodingerScalarMeasure_compl_norm_eq_zero, add_zero]
    rw [ae_iff]
    refine measure_mono_null (fun E hE ↦ ?_) h0
    intro hmem
    exact hE (hg₀_eq E hmem)
  have hae_sol : ∀ (n : ℤ) (j : Fin 2), ∀ᵐ E ∂μ,
      g₀ E * g n j E =
        g (n + 1) j E + (V n : ℂ) * g n j E + g (n - 1) j E := by
    intro n j
    have hlhs_int : Integrable (fun E ↦ g₀ E * g n j E) μ := by
      refine ((hg_int n j).norm.const_mul ‖g₀‖).mono'
        (g₀.measurable.aestronglyMeasurable.mul (hg_int n j).aestronglyMeasurable)
        (Eventually.of_forall fun E ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (g₀.norm_coe_le_norm E) (norm_nonneg _)
    have hrhs_int : Integrable (fun E ↦ g (n + 1) j E + (V n : ℂ) * g n j E + g (n - 1) j E) μ :=
      ((hg_int (n + 1) j).add ((hg_int n j).const_mul _)).add (hg_int (n - 1) j)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hlhs_int hrhs_int fun B hB _ ↦ ?_
    rw [hg_setInt_bdd n j g₀ B hB, hg₀_int]
    have hVmul : IntegrableOn (fun E ↦ (V n : ℂ) * g n j E) B μ :=
      ((hg_int n j).const_mul (V n : ℂ)).integrableOn
    have hadd1 : IntegrableOn (fun E ↦ g (n + 1) j E + (V n : ℂ) * g n j E) B μ :=
      (hg_int (n + 1) j).integrableOn.add hVmul
    rw [integral_add hadd1 (hg_int (n - 1) j).integrableOn,
      integral_add (hg_int (n + 1) j).integrableOn hVmul,
      hg_setInt (n + 1) j B hB, hg_setInt (n - 1) j B hB,
      integral_const_mul (V n : ℂ) (g n j), hg_setInt n j B hB]
    have hHadj : ⟪basisVec n, (H * P.proj B hB) (δj j)⟫_ℂ =
        ⟪H (basisVec n), P.proj B hB (δj j)⟫_ℂ := by
      change ⟪basisVec n, H (P.proj B hB (δj j))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hH.star_eq]
    rw [hHadj, discreteSchrodinger_basisVec V n]
    simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal]
  -- Step 2: Non-vanishing a.e.: g 0 0 E + g 1 1 E = 1
  have hae_trace : ∀ᵐ E ∂μ, g 0 0 E + g 1 1 E = 1 := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      ((hg_int 0 0).add (hg_int 1 1)) (integrable_const 1) fun B hB _ ↦ ?_
    rw [integral_add (hg_int 0 0).integrableOn (hg_int 1 1).integrableOn,
      hg_setInt 0 0 B hB, hg_setInt 1 1 B hB, setIntegral_const, Complex.real_smul, mul_one]
    have h0 : ⟪basisVec 0, P.proj B hB (δj 0)⟫_ℂ = ((P.diag (basisVec 0) B).toReal : ℂ) := by
      simpa [δj] using P.inner_proj B hB (basisVec 0)
    have h1 : ⟪basisVec 1, P.proj B hB (δj 1)⟫_ℂ = ((P.diag (basisVec 1) B).toReal : ℂ) := by
      simpa [δj] using P.inner_proj B hB (basisVec 1)
    rw [h0, h1, ← Complex.ofReal_add, measureReal_def]
    congr 1
    have := hdiag_fin (basisVec 0)
    have := hdiag_fin (basisVec 1)
    change ((P.diag (basisVec 0) B).toReal + (P.diag (basisVec 1) B).toReal) =
      (P.diag (basisVec 0) B + P.diag (basisVec 1) B).toReal
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  -- Step 3: Cauchy-Schwarz a.e.: ‖g n j E‖ ^ 2 ≤ r (basisVec n) E * r (δj j) E
  have hae_cs : ∀ (n : ℤ) (j : Fin 2), ∀ᵐ E ∂μ,
      ‖g n j E‖ ^ 2 ≤ r (basisVec n) E * r (δj j) E := by
    intro n j
    have hquad_ae : ∀ q : ℚ × ℚ, ∀ᵐ E ∂μ,
        0 ≤ r (basisVec n) E +
          2 * (((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) * g n j E).re +
          ‖((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ ^ 2 * r (δj j) E := by
      intro q
      let c : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
      let f : ℝ → ℝ := fun E ↦
        r (basisVec n) E + 2 * (c * g n j E).re + ‖c‖ ^ 2 * r (δj j) E
      have hre_int : Integrable (fun E ↦ (c * g n j E).re) μ :=
        Complex.reCLM.integrable_comp ((hg_int n j).const_mul c)
      have hf_int : Integrable f μ :=
        ((hr_int _).add (hre_int.const_mul 2)).add ((hr_int _).const_mul _)
      refine ae_nonneg_of_forall_setIntegral_nonneg hf_int fun B hB ↦ ?_
      have hint_re : ∫ E in B, (c * g n j E).re ∂μ =
          (c * ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ).re := by
        have hcomp := Complex.reCLM.integral_comp_comm (μ := μ.restrict B)
          (((hg_int n j).const_mul c).integrableOn (s := B))
        simpa [integral_const_mul, hg_setInt n j B hB] using hcomp
      have h_lhs : ∫ E in B, f E ∂μ =
          ((P.diag (basisVec n) B).toReal) +
            2 * (c * ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ).re +
            ‖c‖ ^ 2 * ((P.diag (δj j) B).toReal) := by
        dsimp only [f]
        have h1 : IntegrableOn (fun E ↦ 2 * (c * g n j E).re) B μ :=
          (hre_int.const_mul 2).integrableOn
        have h2 : IntegrableOn (fun E ↦ ‖c‖ ^ 2 * r (δj j) E) B μ :=
          ((hr_int (δj j)).const_mul _).integrableOn
        have h12 : IntegrableOn (fun E ↦ r (basisVec n) E + 2 * (c * g n j E).re) B μ :=
          (hr_int (basisVec n)).integrableOn.add h1
        rw [integral_add h12 h2, integral_add (hr_int (basisVec n)).integrableOn h1,
          integral_const_mul, integral_const_mul, hr_setInt _ B hB, hr_setInt _ B hB, hint_re]
      rw [h_lhs]
      have hpos_vec : 0 ≤ (P.diag (basisVec n + c • δj j) B).toReal := ENNReal.toReal_nonneg
      have h_exp : ((P.diag (basisVec n + c • δj j) B).toReal : ℂ) =
          (((P.diag (basisVec n) B).toReal +
            2 * (c * ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ).re +
            ‖c‖ ^ 2 * (P.diag (δj j) B).toReal : ℝ) : ℂ) := by
        rw [← P.inner_proj B hB (basisVec n + c • δj j)]
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
          P.inner_proj B hB (basisVec n), P.inner_proj B hB (δj j)]
        have hsym : ⟪δj j, P.proj B hB (basisVec n)⟫_ℂ =
            starRingEnd ℂ ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ := by
          rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, (P.isSelfAdjoint_proj B hB).star_eq]
        rw [hsym]
        have hcc : c * (starRingEnd ℂ c * ((P.diag (δj j) B).toReal : ℂ)) =
            ((‖c‖ ^ 2 * (P.diag (δj j) B).toReal : ℝ) : ℂ) := by
          rw [← mul_assoc, Complex.mul_conj']
          push_cast; ring
        have h2re : c * ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ +
            starRingEnd ℂ c * starRingEnd ℂ ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ =
            ((2 * (c * ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ).re : ℝ) : ℂ) := by
          rw [← map_mul, Complex.add_conj]
        have hrearr :
            ((P.diag (basisVec n) B).toReal : ℂ) + c * ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ +
              (starRingEnd ℂ c * starRingEnd ℂ ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ +
                c * (starRingEnd ℂ c * ((P.diag (δj j) B).toReal : ℂ))) =
            ((P.diag (basisVec n) B).toReal : ℂ) +
              (c * ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ +
                starRingEnd ℂ c * starRingEnd ℂ ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ) +
              c * (starRingEnd ℂ c * ((P.diag (δj j) B).toReal : ℂ)) := by ring
        rw [hrearr, h2re, hcc]
        push_cast; ring
      have h_eq : (P.diag (basisVec n + c • δj j) B).toReal =
          (P.diag (basisVec n) B).toReal +
            2 * (c * ⟪basisVec n, P.proj B hB (δj j)⟫_ℂ).re +
            ‖c‖ ^ 2 * (P.diag (δj j) B).toReal := Complex.ofReal_injective h_exp
      linarith
    filter_upwards [ae_all_iff.mpr hquad_ae] with E hE
    exact norm_sq_le_of_forall_quad_nonneg (hr_nonneg _ E) (hr_nonneg _ E) hE
  -- Step 4: r (δj j) E ≤ 1 a.e.
  have hae_le_one : ∀ j : Fin 2, ∀ᵐ E ∂μ, r (δj j) E ≤ 1 := fun j ↦ by
    have hle : P.diag (δj j) ≤ μ := by
      fin_cases j
      · exact le_add_of_nonneg_right bot_le
      · exact le_add_of_nonneg_left bot_le
    filter_upwards [Measure.rnDeriv_le_one_of_le hle] with E hE
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hE)
  -- Step 5: Weighted sum bound via Tonelli
  let w : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((1 + |(n : ℝ)|) ^ (-2 : ℝ))
  have hae_tsum_lt_top : ∀ᵐ E ∂μ, (∑' n : ℤ, w n * (P.diag (basisVec n)).rnDeriv μ E) < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun n ↦
      measurable_const.mul (Measure.measurable_rnDeriv _ _)) ?_
    rw [lintegral_tsum (f := fun n E ↦ w n * (P.diag (basisVec n)).rnDeriv μ E) fun n ↦
      (measurable_const.mul (Measure.measurable_rnDeriv _ _)).aemeasurable]
    have hterm : ∀ n : ℤ, ∫⁻ E, w n * (P.diag (basisVec n)).rnDeriv μ E ∂μ = w n := fun n ↦ by
      rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
        Measure.lintegral_rnDeriv (h_ac (basisVec n))]
      have huniv : P.diag (basisVec n) Set.univ = 1 := by
        rw [← P.enorm_sq_proj_apply Set.univ MeasurableSet.univ (basisVec n), P.proj_univ,
          ContinuousLinearMap.id_apply, ← ofReal_norm,
          show ‖basisVec n‖ = 1 by simp [basisVec], ENNReal.ofReal_one, one_pow]
      rw [huniv, mul_one]
    simp_rw [hterm]
    dsimp only [w]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) summable_inv_one_add_abs_sq]
    exact ENNReal.ofReal_lt_top.ne
  -- Step 6: Combine all a.e. properties to get μ(EigSetᶜ) = 0
  let EigSet : Set ℝ :=
    {E : ℝ | LinearMap.ker (H - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ).toLinearMap ≠ ⊥}
  have hae_eig : ∀ᵐ E ∂μ, E ∈ EigSet := by
    filter_upwards [hμ_supp, ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ hae_sol n j,
      hae_trace, ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ hae_cs n j,
      ae_all_iff.mpr hae_le_one, hae_tsum_lt_top] with E hE_supp hE_sol hE_tr hE_cs hE_le1 hE_tsum
    have hex_j : ∃ j : Fin 2, (fun n : ℤ ↦ g n j E) ≠ 0 := by
      by_contra h0
      push Not at h0
      have h00 : g 0 0 E = 0 := congrFun (h0 0) 0
      have h11 : g 1 1 E = 0 := congrFun (h0 1) 1
      rw [h00, h11, add_zero] at hE_tr
      exact zero_ne_one hE_tr
    obtain ⟨j, hj_ne⟩ := hex_j
    let u : ℤ → ℂ := fun n ↦ g n j E
    have hu_sol : ∀ n : ℤ, JacobiOperator.formalDiff 1 V u n = (E : ℂ) * u n := fun n ↦ by
      rw [JacobiOperator.formalDiff_apply]
      simpa [u, hE_supp] using (hE_sol n j).symm
    have hu_poly : ∃ C > 0, ∀ n : ℤ, ‖u n‖ ≤ C * (1 + |(n : ℝ)|) := by
      let M : ℝ := (∑' n : ℤ, w n * (P.diag (basisVec n)).rnDeriv μ E).toReal
      refine ⟨Real.sqrt M + 1, by positivity, fun n ↦ ?_⟩
      have hle_M : w n * (P.diag (basisVec n)).rnDeriv μ E ≤
          ∑' m : ℤ, w m * (P.diag (basisVec m)).rnDeriv μ E :=
        le_tsum (fun m ↦ w m * (P.diag (basisVec m)).rnDeriv μ E) n
      have htoReal : ((1 + |(n : ℝ)|) ^ (-2 : ℝ)) * r (basisVec n) E ≤ M := by
        have h1 := ENNReal.toReal_mono hE_tsum.ne hle_M
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
        exact h1
      have hpos1 : (0 : ℝ) < 1 + |(n : ℝ)| := by positivity
      have hr_bound : r (basisVec n) E ≤ M * (1 + |(n : ℝ)|) ^ 2 := by
        have h2 : (1 + |(n : ℝ)|) ^ (-2 : ℝ) = ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos1.le,
            Real.rpow_natCast]
        rw [h2, inv_mul_le_iff₀ (by positivity)] at htoReal
        linarith
      have hsq : ‖u n‖ ^ 2 ≤ ((Real.sqrt M + 1) * (1 + |(n : ℝ)|)) ^ 2 := by
        have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
        calc ‖u n‖ ^ 2
            ≤ r (basisVec n) E * r (δj j) E := hE_cs n j
          _ ≤ (M * (1 + |(n : ℝ)|) ^ 2) * 1 :=
              mul_le_mul hr_bound (hE_le1 j) (hr_nonneg _ _) (by positivity)
          _ = (Real.sqrt M * (1 + |(n : ℝ)|)) ^ 2 := by
              rw [mul_one, mul_pow, Real.sq_sqrt hM_nonneg]
          _ ≤ ((Real.sqrt M + 1) * (1 + |(n : ℝ)|)) ^ 2 := by
              gcongr; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    obtain ⟨C', _, γ, hγ, hu_exp⟩ := hdec E u hj_ne hu_sol hu_poly
    have h2 : Memℓp u 2 := JacobiOperator.memℓp_two_of_exp_decay hγ hu_exp
    have hker : (⟨u, h2⟩ : ℓ²ℤ) ∈
        LinearMap.ker (H - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ).toLinearMap := by
      rw [LinearMap.mem_ker]
      have hsub := JacobiOperator.jacobiOperator_sub_apply_eq_zero_of_formalDiff_eq 1 V h2 hu_sol
      simpa only [H, JacobiOperator.discreteSchrodinger_def, ContinuousLinearMap.coe_coe] using hsub
    have hne : (⟨u, h2⟩ : ℓ²ℤ) ≠ 0 := fun h0 ↦
      hj_ne (funext fun n ↦ congrArg (fun v : ℓ²ℤ ↦ v n) h0)
    exact (Submodule.ne_bot_iff _).mpr ⟨⟨u, h2⟩, hker, hne⟩
  have hμ_compl : μ EigSetᶜ = 0 := ae_iff.mp hae_eig
  -- Step 7: Pure point subspace is ⊤ and all eigenvectors decay exponentially
  have hEig_cnt : EigSet.Countable := by
    have hcnt := PaperLib.JacobiOperator.countable_eigenspace_ne_bot_set
      (a := 1) V (fun _ ↦ one_ne_zero)
    simpa only [EigSet, H, JacobiOperator.discreteSchrodinger_def] using hcnt
  have hpp_top : P.purePointSubspace = ⊤ := by
    rw [eq_top_iff]
    intro ψ _
    rw [TauCeti.ProjValMeasure.mem_purePointSubspace_iff]
    exact measure_compl_positiveSingletons_eq_zero_of_countable hEig_cnt (h_ac ψ hμ_compl)
  have hiSup_top :
      (⨆ E : ℝ, (H - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ).ker).topologicalClosure = ⊤ := by
    have h1 := H.purePointSubspace_realSpectralPVM hH
    have hPVM : H.realSpectralPVM hH = P := by
      dsimp only [P]
      rw [PaperLib.JacobiOperator.schrodingerSpectralPVM_def,
        PaperLib.JacobiOperator.jacobiSpectralPVM_def]
      simp only [H, JacobiOperator.discreteSchrodinger_def]
    rw [hPVM, hpp_top] at h1
    exact h1.symm
  rw [hasAndersonLocalization_iff]
  refine ⟨hH, eq_top_iff.mpr ?_⟩
  rw [← hiSup_top]
  refine Submodule.topologicalClosure_mono (iSup_le fun E ψ hψ ↦ ?_)
  by_cases hψ0 : ψ = 0
  · subst hψ0; exact Submodule.zero_mem _
  · refine Submodule.subset_span ⟨E, isExponentiallyDecayingEigenvec_iff.mpr ?_⟩
    have hHψ : H ψ = (E : ℂ) • ψ := by
      rw [LinearMap.mem_ker] at hψ
      exact sub_eq_zero.mp hψ
    have hsol : ∀ n : ℤ, JacobiOperator.formalDiff 1 V ψ n = (E : ℂ) * ψ n := fun n ↦ by
      have hEq : H ψ n = (E : ℂ) * ψ n := by
        rw [hHψ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [JacobiOperator.formalDiff_apply]
      simpa only [H, JacobiOperator.discreteSchrodinger_apply, Pi.one_apply, Complex.ofReal_one,
        one_mul] using hEq
    have hpoly : ∃ C > 0, ∀ n : ℤ, ‖ψ n‖ ≤ C * (1 + |(n : ℝ)|) := by
      refine ⟨‖ψ‖ + 1, by positivity, fun n ↦ ?_⟩
      calc ‖ψ n‖ ≤ ‖ψ‖ := lp.norm_apply_le_norm (by norm_num) ψ n
        _ ≤ (‖ψ‖ + 1) * 1 := by linarith
        _ ≤ (‖ψ‖ + 1) * (1 + |(n : ℝ)|) := by
            gcongr; linarith [abs_nonneg (n : ℝ)]
    have hψ_fn_ne : (ψ : ℤ → ℂ) ≠ 0 := fun h0 ↦ hψ0 (by ext n; exact congrFun h0 n)
    obtain ⟨C', hC', γ, hγ, hdecay⟩ := hdec E ψ hψ_fn_ne hsol hpoly
    exact ⟨hψ0, hHψ, C', hC', γ, hγ, hdecay⟩

end Dynamics
