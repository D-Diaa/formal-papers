module

public import PaperLib.Dynamics.Algebraic.LaurentPolynomial
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Lawton's Theorem for Kronecker Specializations of Integer Laurent Polynomials

This module proves **Lawton's theorem** (Wayne Lawton, *A problem of Boyd concerning geometric
means of polynomials*, J. Number Theory **16** (1983), 356–362) for Kronecker specializations
$g_M(t) = f(t, t^M, \dots, t^{M^{d-1}})$ of multivariate integer Laurent polynomials
$f \in \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}] \setminus \{0\}$ with nonnegative support.

The proof consists of three self-contained components:
1. **Sparse trigonometric sublevel inequality** (`exists_const_volume_sparseTrig_lt`): for every
   $k \ge 1$, there exist $C_k > 0$ and $\alpha_k > 0$ such that any $k$-term trigonometric
   polynomial $p(\theta) = \sum_{j=1}^k a_j e^{2\pi i n_j \theta}$ with distinct integer
   frequencies $n_j$ satisfies
   $\mu_{\mathbb{T}}(\{\theta : \|p(\theta)\| < \delta\}) \le C_k (\delta / A)^{\alpha_k}$
   whenever $0 < A \le \max_j \|a_j\|$, proved by induction on $k$ via finite-difference shifts
   $q(\theta + h) - q(\theta)$ and Fubini.
2. **Uniform negative-logarithm tail integrability** (`setLIntegral_abs_log_le_of_sublevel_pow`):
   dyadic decomposition turning a power-law sublevel estimate into a uniform $L^1$ tail bound
   for $\log^- \|p(\theta)\|$.
3. **Kronecker torus equidistribution and convergence** (`tendsto_integral_kronecker_of_continuous`,
   `tendsto_log_mahlerMeasure_kronecker`): density of multivariate trigonometric polynomials
   (`UnitAddTorus.mFourierSubalgebra_closure_eq_top`) gives convergence of truncated integrals
   $\int_{\mathbb{T}} \log \max(\|g_M(e^{2\pi i \theta})\|, \delta)\, d\theta$, and combining
   with uniform tail integrability yields $\log M(g_M) \to \log M(f)$.

## Main declarations

- `PaperLib.Dynamics.TopologicalEntropy.kroneckerNat`,
  `PaperLib.Dynamics.TopologicalEntropy.kroneckerInt`,
  `PaperLib.Dynamics.TopologicalEntropy.kroneckerPoly`: base-$M$ Kronecker specialization of a
  nonnegative-support integer Laurent polynomial.
- `PaperLib.Dynamics.TopologicalEntropy.exists_const_volume_sparseTrig_lt`: sparse trigonometric
  sublevel inequality on `UnitAddCircle`.
- `PaperLib.Dynamics.TopologicalEntropy.tendsto_log_mahlerMeasure_kronecker`: Lawton's limit theorem
  $\log M(g_M) \to \log M(f)$ as $M \to \infty$.

## References

- W. M. Lawton, *A problem of Boyd concerning geometric means of polynomials*, J. Number Theory
  **16** (1983), no. 3, 356–362, DOI: `10.1016/0022-314X(83)90063-X`.
- D. Lind, K. Schmidt, and T. Ward, *Mahler measure and entropy for commuting automorphisms of
  compact groups*, Invent. Math. **101** (1990), no. 3, 593–629, DOI: `10.1007/BF01231517`.
-/

public section

open Filter Function MeasureTheory Set Topology UnitAddTorus
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Dynamics.TopologicalEntropy

/-! ### Section 1: Measure-Preserving Endomorphisms and Circle Sublevel Bounds -/

section CircleSublevel

private lemma measurePreserving_zsmul_unitAddCircle {m : ℤ} (hm : m ≠ 0) :
    MeasurePreserving (fun x : UnitAddCircle ↦ m • x)
      (volume : Measure UnitAddCircle) (volume : Measure UnitAddCircle) := by
  have hcont : Continuous (fun x : UnitAddCircle ↦ m • x) := continuous_zsmul m
  have hsurj : Function.Surjective (fun x : UnitAddCircle ↦ m • x) := fun y ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨((r / (m : ℝ)) : UnitAddCircle), ?_⟩
    change m • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) (r / (m : ℝ))) =
      QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) r
    rw [← map_zsmul, zsmul_eq_mul, mul_div_cancel₀ r (Int.cast_ne_zero.mpr hm)]
  have hprob : IsProbabilityMeasure (Measure.map (fun x : UnitAddCircle ↦ m • x) volume) :=
    (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).mpr inferInstance
  have hinv : Measure.IsAddLeftInvariant
      (Measure.map (fun x : UnitAddCircle ↦ m • x) (volume : Measure UnitAddCircle)) := by
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨b, rfl⟩ := hsurj a
    rw [Measure.map_map (continuous_const_add _).measurable hcont.measurable]
    have hcomp : (fun x : UnitAddCircle ↦ m • b + x) ∘ (fun x : UnitAddCircle ↦ m • x) =
        (fun x : UnitAddCircle ↦ m • x) ∘ (fun x : UnitAddCircle ↦ b + x) := by
      ext x; simp [smul_add]
    rw [hcomp, ← Measure.map_map hcont.measurable (continuous_const_add _).measurable,
      Measure.IsAddLeftInvariant.map_add_left_eq_self]
  refine ⟨hcont.measurable, ?_⟩
  have huniq := Measure.isAddLeftInvariant_eq_smul
    (Measure.map (fun x : UnitAddCircle ↦ m • x) (volume : Measure UnitAddCircle))
    (volume : Measure UnitAddCircle)
  have h1 := congrArg (fun μ : Measure UnitAddCircle ↦ μ Set.univ) huniq
  rw [smul_apply, measure_univ, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
  have hc : Measure.addHaarScalarFactor
      (Measure.map (fun x : UnitAddCircle ↦ m • x) (volume : Measure UnitAddCircle))
      (volume : Measure UnitAddCircle) = 1 := by
    simpa using h1.symm
  simpa [hc] using huniq

private lemma norm_fourier_one_sub_one_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    4 * min t (1 - t) ≤ ‖fourier 1 (t : UnitAddCircle) - 1‖ := by
  have hnorm : ‖fourier 1 (t : UnitAddCircle) - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
    rw [fourier_coe_apply]
    simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one]
    have h1 : Complex.exp (2 * ↑Real.pi * Complex.I * ↑t) - 1 =
        Complex.exp (↑(Real.pi * t) * Complex.I) *
          (Complex.exp (↑(Real.pi * t) * Complex.I) -
            Complex.exp (↑(-(Real.pi * t)) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have ha : ↑(Real.pi * t) * Complex.I + ↑(Real.pi * t) * Complex.I =
          2 * ↑Real.pi * Complex.I * ↑t := by push_cast; ring
      have hb : ↑(Real.pi * t) * Complex.I + ↑(-(Real.pi * t)) * Complex.I = 0 := by
        push_cast; ring
      rw [ha, hb, Complex.exp_zero]
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h2 : Complex.exp (↑(Real.pi * t) * Complex.I) -
        Complex.exp (↑(-(Real.pi * t)) * Complex.I) =
        2 * ↑(Real.sin (Real.pi * t)) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [h2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one]
  rw [hnorm]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [abs_of_nonneg hsin_nonneg]
  by_cases hhalf : t ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * t)
      (by nlinarith [Real.pi_pos] : Real.pi * t ≤ Real.pi / 2)
    have hmul : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp [Real.pi_ne_zero]
    linarith
  · push Not at hhalf
    rw [min_eq_right (by linarith)]
    have hsin_eq : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]
    rw [hsin_eq]
    have h := Real.mul_le_sin (by nlinarith [Real.pi_pos] : 0 ≤ Real.pi * (1 - t))
      (by nlinarith [Real.pi_pos] : Real.pi * (1 - t) ≤ Real.pi / 2)
    have hmul : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by
      field_simp [Real.pi_ne_zero]
    linarith

private lemma volume_fourier_sub_one_lt {m : ℤ} (hm : m ≠ 0) {η : ℝ} (hη : 0 ≤ η) :
    (volume : Measure UnitAddCircle) {h : UnitAddCircle | ‖fourier m h - 1‖ < η} ≤
      ENNReal.ofReal (η / 2) := by
  have hfourier_eq : ∀ h : UnitAddCircle, fourier m h = fourier 1 (m • h) := fun h ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective h
    change fourier m (r : UnitAddCircle) =
      fourier 1 (m • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) r))
    rw [← map_zsmul, zsmul_eq_mul]
    change fourier m (r : UnitAddCircle) = fourier 1 (((m : ℝ) * r : ℝ) : UnitAddCircle)
    rw [fourier_coe_apply, fourier_coe_apply]
    congr 1; push_cast; ring
  have hpre : {h : UnitAddCircle | ‖fourier m h - 1‖ < η} =
      (fun h : UnitAddCircle ↦ m • h) ⁻¹' {t : UnitAddCircle | ‖fourier 1 t - 1‖ < η} := by
    ext h; simp [hfourier_eq]
  rw [hpre]
  have hmeas : MeasurableSet {t : UnitAddCircle | ‖fourier 1 t - 1‖ < η} :=
    isOpen_lt ((fourier 1).continuous.sub continuous_const).norm continuous_const |>.measurableSet
  rw [(measurePreserving_zsmul_unitAddCircle hm).measure_preimage hmeas.nullMeasurableSet]
  have hmp := UnitAddCircle.measurePreserving_mk 0
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet, zero_add,
    Measure.restrict_apply' measurableSet_Ioc]
  have hsub : ((↑) : ℝ → UnitAddCircle) ⁻¹' {t : UnitAddCircle | ‖fourier 1 t - 1‖ < η} ∩
      Set.Ioc 0 1 ⊆ Set.Ioo 0 (η / 4) ∪ Set.Ioo (1 - η / 4) 1 ∪ {1} := by
    intro t ⟨ht, ht0, ht1⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at ht
    by_cases ht1' : t = 1
    · exact Or.inr ht1'
    · have ht1_lt : t < 1 := lt_of_le_of_ne ht1 ht1'
      have hle := norm_fourier_one_sub_one_ge ht0.le ht1
      have hmin : min t (1 - t) < η / 4 := by linarith
      rcases lt_or_ge t (1 - t) with hlt | hge
      · rw [min_eq_left hlt.le] at hmin
        exact Or.inl (Or.inl ⟨ht0, hmin⟩)
      · rw [min_eq_right hge] at hmin
        exact Or.inl (Or.inr ⟨by linarith, ht1_lt⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_singleton, add_zero]
  refine (measure_union_le _ _).trans ?_
  rw [Real.volume_Ioo, Real.volume_Ioo, sub_zero, show 1 - (1 - η / 4) = η / 4 by ring,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma integrable_indicator_inter_prod (E : Set UnitAddCircle) (hE : MeasurableSet E) :
    Integrable
      (fun p : UnitAddCircle × UnitAddCircle ↦
        E.indicator (1 : UnitAddCircle → ℝ) p.1 * E.indicator (1 : UnitAddCircle → ℝ) (p.1 + p.2))
      ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun p ↦ ?_)
  · exact ((measurable_const.indicator hE).comp measurable_fst).mul
      ((measurable_const.indicator hE).comp continuous_add.measurable) |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have hb : ∀ x : UnitAddCircle, |E.indicator (1 : UnitAddCircle → ℝ) x| ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ E <;> simp [hx]
    exact (mul_le_mul (hb p.1) (hb (p.1 + p.2)) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma fubin_inter_translate (E : Set UnitAddCircle) (hE : MeasurableSet E) :
    ∫ h : UnitAddCircle, ((volume : Measure UnitAddCircle) (E ∩ (fun θ ↦ θ + h) ⁻¹' E)).toReal =
      (((volume : Measure UnitAddCircle) E).toReal) ^ 2 := by
  have hprod : ∀ h : UnitAddCircle,
      ((volume : Measure UnitAddCircle) (E ∩ (fun θ ↦ θ + h) ⁻¹' E)).toReal =
        ∫ θ : UnitAddCircle, (E.indicator (1 : UnitAddCircle → ℝ) θ) *
          (E.indicator (1 : UnitAddCircle → ℝ) (θ + h)) := fun h ↦ by
    have hind : (fun θ : UnitAddCircle ↦ E.indicator (1 : UnitAddCircle → ℝ) θ *
        E.indicator (1 : UnitAddCircle → ℝ) (θ + h)) =
        (E ∩ (fun θ ↦ θ + h) ⁻¹' E).indicator (1 : UnitAddCircle → ℝ) := by
      ext θ; by_cases h1 : θ ∈ E <;> by_cases h2 : θ + h ∈ E <;> simp [h1, h2]
    rw [hind, integral_indicator_one (hE.inter (hE.preimage (continuous_add_const h).measurable)),
      Measure.real]
  simp_rw [hprod]
  rw [← integral_integral_swap (integrable_indicator_inter_prod E hE)]
  have hinner : ∀ θ : UnitAddCircle,
      (∫ h : UnitAddCircle,
        E.indicator (1 : UnitAddCircle → ℝ) θ * E.indicator (1 : UnitAddCircle → ℝ) (θ + h)) =
        E.indicator (1 : UnitAddCircle → ℝ) θ * ((volume : Measure UnitAddCircle) E).toReal :=
    fun θ ↦ by
      rw [integral_const_mul, MeasureTheory.integral_add_left_eq_self
        (E.indicator (1 : UnitAddCircle → ℝ)) θ, integral_indicator_one hE, Measure.real]
  simp_rw [hinner]
  rw [integral_mul_const, integral_indicator_one hE, Measure.real, sq]

private lemma integral_fourier_eq_zero_of_ne_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ t : UnitAddCircle, fourier m t = 0 := by
  have h1 : ∫ t : UnitAddCircle, fourier m t =
      ∫ t in (0 : ℝ)..(0 + 1), fourier m (t : UnitAddCircle) :=
    (UnitAddCircle.intervalIntegral_preimage 0 (fun t : UnitAddCircle ↦ fourier m t)).symm
  rw [h1, zero_add]
  have hc : (2 * ↑Real.pi * Complex.I * (m : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hm)
  have hprim : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ ↦ (2 * ↑Real.pi * Complex.I * (m : ℂ))⁻¹ *
        Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * ↑x))
      (fourier m (t : UnitAddCircle)) t := fun t ↦ by
    have hd := ((hasDerivAt_id' t).ofReal_comp.const_mul
      (2 * ↑Real.pi * Complex.I * (m : ℂ))).cexp.const_mul
      (2 * ↑Real.pi * Complex.I * (m : ℂ))⁻¹
    convert hd using 1
    rw [fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
    have hcancel : (2 * ↑Real.pi * Complex.I * (m : ℂ))⁻¹ *
        (Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * ↑t) *
          (2 * ↑Real.pi * Complex.I * (m : ℂ) * 1)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * ↑t) := by
      field_simp [hc]
    exact hcancel.symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
    (((fourier m).continuous.comp continuous_quotient_mk').intervalIntegrable 0 1)]
  have hexp1 : Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * ↑(1 : ℝ)) = 1 := by
    rw [Complex.ofReal_one, mul_one,
      show 2 * ↑Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma exists_shift_inter_ge {E B : Set UnitAddCircle}
    (hE_meas : MeasurableSet E) (hB_meas : MeasurableSet B)
    (hB_le_enn : (volume : Measure UnitAddCircle) B ≤
      ENNReal.ofReal ((((volume : Measure UnitAddCircle) E).toReal) ^ 2 / 2))
    (hμ_pos : 0 < ((volume : Measure UnitAddCircle) E).toReal)
    (hμ_le_one : ((volume : Measure UnitAddCircle) E).toReal ≤ 1) :
    ∃ h : UnitAddCircle, h ∉ B ∧
      (((volume : Measure UnitAddCircle) E).toReal) ^ 2 / 2 ≤
        ((volume : Measure UnitAddCircle) (E ∩ (fun θ ↦ θ + h) ⁻¹' E)).toReal := by
  set μ : ℝ := ((volume : Measure UnitAddCircle) E).toReal
  have hB_vol : ((volume : Measure UnitAddCircle) B).toReal ≤ μ ^ 2 / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hB_le_enn
  by_contra hno; push Not at hno
  let g : UnitAddCircle → ℝ :=
    fun h ↦ ((volume : Measure UnitAddCircle) (E ∩ (fun θ ↦ θ + h) ⁻¹' E)).toReal
  have hg_le1 : ∀ h, g h ≤ 1 := fun h ↦ by
    have := measure_mono (μ := (volume : Measure UnitAddCircle))
      (Set.subset_univ (E ∩ (fun θ ↦ θ + h) ⁻¹' E))
    rw [measure_univ] at this
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hg_int : Integrable g (volume : Measure UnitAddCircle) := by
    have hprod_eq : g = fun h ↦ ∫ θ : UnitAddCircle,
        E.indicator (1 : UnitAddCircle → ℝ) θ *
          E.indicator (1 : UnitAddCircle → ℝ) (θ + h) := funext fun h ↦ by
      have hind : (fun θ : UnitAddCircle ↦ E.indicator (1 : UnitAddCircle → ℝ) θ *
          E.indicator (1 : UnitAddCircle → ℝ) (θ + h)) =
          (E ∩ (fun θ ↦ θ + h) ⁻¹' E).indicator (1 : UnitAddCircle → ℝ) := by
        ext θ; by_cases h1 : θ ∈ E <;> by_cases h2 : θ + h ∈ E <;> simp [h1, h2]
      rw [hind, integral_indicator_one
        (hE_meas.inter (hE_meas.preimage (continuous_add_const h).measurable)), Measure.real]
    rw [hprod_eq]
    exact (integrable_indicator_inter_prod E hE_meas).swap.integral_prod_left
  have htot : ∫ h : UnitAddCircle, g h = μ ^ 2 := fubin_inter_translate E hE_meas
  have hsplit := integral_add_compl hB_meas hg_int
  have hB_le : ∫ h in B, g h ≤ ((volume : Measure UnitAddCircle) B).toReal := by
    simpa [Measure.real] using
      setIntegral_mono_on hg_int.integrableOn integrableOn_const hB_meas fun h _ ↦ hg_le1 h
  have hBc_lt : ∫ h in Bᶜ, g h < μ ^ 2 / 2 := by
    have hBc_pos : 0 < (volume : Measure UnitAddCircle) Bᶜ := by
      have hlt1 : (volume : Measure UnitAddCircle) B < 1 := lt_of_le_of_lt hB_le_enn <| by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by nlinarith)
      rw [measure_compl hB_meas (measure_ne_top _ _), measure_univ]
      exact tsub_pos_of_lt hlt1
    have hdiff_int : IntegrableOn (fun h : UnitAddCircle ↦ μ ^ 2 / 2 - g h) Bᶜ volume :=
      IntegrableOn.sub integrableOn_const hg_int.integrableOn
    have hsub_pos : 0 < ∫ h in Bᶜ, (μ ^ 2 / 2 - g h) := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hdiff_int).mpr ?_
      · filter_upwards [ae_restrict_mem hB_meas.compl] with h hh
        exact sub_nonneg.mpr (hno h hh).le
      · have hsupp : Function.support (fun h : UnitAddCircle ↦ μ ^ 2 / 2 - g h) ∩ Bᶜ = Bᶜ := by
          ext h; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq,
            sub_eq_zero, and_iff_right_iff_imp]
          exact fun hh heq ↦ (hno h hh).ne' heq
        rwa [hsupp]
    rw [integral_sub integrableOn_const hg_int.integrableOn] at hsub_pos
    have hconst : ∫ _ in Bᶜ, (μ ^ 2 / 2 : ℝ) ≤ μ ^ 2 / 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
      have hBc_le1 : ((volume : Measure UnitAddCircle) Bᶜ).toReal ≤ 1 := by
        have h := measure_mono (μ := (volume : Measure UnitAddCircle)) (Set.subset_univ Bᶜ)
        rw [measure_univ] at h
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
      nlinarith
    linarith
  linarith

end CircleSublevel

/-! ### Section 2: Sparse Trigonometric Sublevel Inequality -/

section SparseSublevel

/-- **Elementary sparse trigonometric sublevel inequality** (Lawton-type estimate): for every
$k \ge 1$, there exist constants $C > 0$ and $\alpha > 0$ depending only on $k$ such that for any
$k$ pairwise distinct integer frequencies $n_1, \dots, n_k \in \mathbb{Z}$, complex coefficients
$a_1, \dots, a_k \in \mathbb{C}$ with $0 < A \le \max_j \|a_j\|$, and every $\delta > 0$,
$$\mu_{\mathbb{T}}\!\left(\left\{\theta \in \mathbb{T} :
  \left\|\sum_{j=1}^k a_j e^{2\pi i n_j \theta}\right\| < \delta\right\}\right)
  \le C \left(\frac{\delta}{A}\right)^{\alpha}.$$ -/
theorem exists_const_volume_sparseTrig_lt :
    ∀ k : ℕ, 1 ≤ k →
      ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
        ∀ (n : Fin k → ℤ), Function.Injective n → ∀ (a : Fin k → ℂ)
          (A : ℝ), 0 < A → (∃ j, A ≤ ‖a j‖) → ∀ (δ : ℝ), 0 < δ →
          ((volume : Measure UnitAddCircle)
            {θ : UnitAddCircle | ‖∑ j : Fin k, a j * fourier (n j) θ‖ < δ}).toReal ≤
            C * (δ / A) ^ α := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · refine ⟨1, 1, one_pos, one_pos, fun n _ a A hApos ⟨j₀, hj₀⟩ δ hδ ↦ ?_⟩
      rw [one_mul, Real.rpow_one]
      by_cases hδA : δ ≤ A
      · have hempty : {θ : UnitAddCircle | ‖∑ j : Fin 1, a j * fourier (n j) θ‖ < δ} = ∅ := by
          ext θ
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
            Fin.sum_univ_one]
          rw [Subsingleton.elim (0 : Fin 1) j₀, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
          exact hδA.trans hj₀
        rw [hempty, measure_empty, ENNReal.toReal_zero]
        exact div_nonneg hδ.le hApos.le
      · push Not at hδA
        have hle1 : ((volume : Measure UnitAddCircle)
            {θ : UnitAddCircle | ‖∑ j : Fin 1, a j * fourier (n j) θ‖ < δ}).toReal ≤ 1 := by
          have := measure_mono (μ := (volume : Measure UnitAddCircle))
            (Set.subset_univ {θ : UnitAddCircle | ‖∑ j : Fin 1, a j * fourier (n j) θ‖ < δ})
          rw [measure_univ] at this
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
        exact hle1.trans (by rw [one_le_div hApos]; exact hδA.le)
    · obtain ⟨C', α', hC'pos, hα'pos, hIH⟩ := ih hmpos
      let α : ℝ := α' / (2 + 2 * α')
      have hdenom_pos : 0 < 2 + 2 * α' := by linarith
      have hαpos : 0 < α := div_pos hα'pos hdenom_pos
      let K : ℝ := 2 * C' * ((4 * (m : ℝ)) ^ α')
      have hKpos : 0 < K := by positivity
      let C : ℝ := max ((2 : ℝ) ^ α) (K ^ ((2 + 2 * α')⁻¹))
      have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      refine ⟨C, α, hCpos, hαpos, fun n hn a A hApos ⟨j₁, hj₁⟩ δ hδ ↦ ?_⟩
      let E : Set UnitAddCircle :=
        {θ : UnitAddCircle | ‖∑ j : Fin (m + 1), a j * fourier (n j) θ‖ < δ}
      have hE_meas : MeasurableSet E :=
        (isOpen_lt (Continuous.norm (by fun_prop)) continuous_const).measurableSet
      set μ : ℝ := ((volume : Measure UnitAddCircle) E).toReal
      have hμ_nonneg : 0 ≤ μ := ENNReal.toReal_nonneg
      have hμ_le_one : μ ≤ 1 := by
        have h := measure_mono (μ := (volume : Measure UnitAddCircle)) (Set.subset_univ E)
        rw [measure_univ] at h
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
      by_cases hμ0 : μ = 0
      · rw [hμ0]; positivity
      have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ0)
      let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 j₁
      let n' : Fin (m + 1) → ℤ := n ∘ e
      let a' : Fin (m + 1) → ℂ := a ∘ e
      have hn' : Function.Injective n' := hn.comp e.injective
      have ha'0 : A ≤ ‖a' 0‖ := by simpa [a', e] using hj₁
      have hE_eq : E = {θ : UnitAddCircle | ‖∑ j : Fin (m + 1), a' j * fourier (n' j) θ‖ < δ} := by
        ext θ
        simp only [E, Set.mem_ofPred_eq, a', n', Function.comp_apply]
        rw [Equiv.sum_comp e (fun j ↦ a j * fourier (n j) θ)]
      by_cases htail : ∑ j : Fin m, ‖a' j.succ‖ ≤ ‖a' 0‖ / 2
      · have hne : E.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          exact hμ0 (by simp [μ, hempty])
        obtain ⟨θ₀, hθ₀⟩ := hne
        rw [hE_eq, Set.mem_ofPred_eq, Fin.sum_univ_succ] at hθ₀
        have hlow : ‖a' 0‖ / 2 ≤
            ‖a' 0 * fourier (n' 0) θ₀ + ∑ j : Fin m, a' j.succ * fourier (n' j.succ) θ₀‖ := by
          have h1 : ‖a' 0 * fourier (n' 0) θ₀‖ = ‖a' 0‖ := by
            rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
          have h2 : ‖∑ j : Fin m, a' j.succ * fourier (n' j.succ) θ₀‖ ≤ ‖a' 0‖ / 2 := by
            refine (norm_sum_le _ _).trans ?_
            simpa [norm_mul, fourier_apply, Circle.norm_coe] using htail
          have htri := norm_sub_norm_le (a' 0 * fourier (n' 0) θ₀)
            (-(∑ j : Fin m, a' j.succ * fourier (n' j.succ) θ₀))
          rw [sub_neg_eq_add, norm_neg, h1] at htri
          linarith
        have hδ_gt : A / 2 < δ := by linarith
        have h1_le : 1 ≤ (2 : ℝ) ^ α * (δ / A) ^ α := by
          rw [← Real.mul_rpow (by norm_num) (div_nonneg hδ.le hApos.le)]
          refine Real.one_le_rpow ?_ hαpos.le
          rw [mul_div_assoc', le_div_iff₀ hApos]; linarith
        exact hμ_le_one.trans (h1_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)))
      · push Not at htail
        have hex_j0 : ∃ j₀ : Fin m, A / (2 * (m : ℝ)) ≤ ‖a' j₀.succ‖ := by
          by_contra hall; push Not at hall
          have hsum_lt : ∑ j : Fin m, ‖a' j.succ‖ < (m : ℝ) * (A / (2 * (m : ℝ))) := by
            have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨⟨0, hmpos⟩⟩
            simpa [Finset.sum_const, nsmul_eq_mul] using
              Finset.sum_lt_sum_of_nonempty hne_univ (fun j _ ↦ hall j)
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
          have hsimp : (m : ℝ) * (A / (2 * (m : ℝ))) = A / 2 := by field_simp [hm_ne]
          linarith
        obtain ⟨j₀, hj₀⟩ := hex_j0
        let n₂ : Fin m → ℤ := fun j ↦ n' j.succ - n' 0
        have hn₂_inj : Function.Injective n₂ := fun i j hij ↦
          Fin.succ_injective _ (hn' (sub_left_inj.mp hij))
        have hn₂_ne : ∀ j : Fin m, n₂ j ≠ 0 := fun j h0 ↦
          Fin.succ_ne_zero j (hn' (sub_eq_zero.mp h0))
        let B : Set UnitAddCircle := {h : UnitAddCircle | ‖fourier (n₂ j₀) h - 1‖ < μ ^ 2}
        have hB_meas : MeasurableSet B :=
          (isOpen_lt ((fourier (n₂ j₀)).continuous.sub continuous_const).norm
            continuous_const).measurableSet
        have hB_vol : ((volume : Measure UnitAddCircle) B).toReal ≤ μ ^ 2 / 2 :=
          ENNReal.toReal_le_of_le_ofReal (by positivity)
            (volume_fourier_sub_one_lt (hn₂_ne j₀) (sq_nonneg μ))
        have hex_h : ∃ h : UnitAddCircle, h ∉ B ∧
            μ ^ 2 / 2 ≤ ((volume : Measure UnitAddCircle) (E ∩ (fun θ ↦ θ + h) ⁻¹' E)).toReal :=
          exists_shift_inter_ge hE_meas hB_meas
            (volume_fourier_sub_one_lt (hn₂_ne j₀) (sq_nonneg μ)) hμ_pos hμ_le_one
        obtain ⟨h, hhB, hh_vol⟩ := hex_h
        have hh_norm : μ ^ 2 ≤ ‖fourier (n₂ j₀) h - 1‖ := not_lt.mp hhB
        let b : Fin m → ℂ := fun j ↦ a' j.succ * (fourier (n₂ j) h - 1)
        let A₂ : ℝ := A / (2 * (m : ℝ)) * μ ^ 2
        have hA₂_pos : 0 < A₂ := by positivity
        have hA₂_le : ∃ j : Fin m, A₂ ≤ ‖b j‖ := ⟨j₀, by
          simp only [b, norm_mul, A₂]
          exact mul_le_mul hj₀ hh_norm (sq_nonneg μ) (norm_nonneg _)⟩
        have hsub_diff : E ∩ (fun θ ↦ θ + h) ⁻¹' E ⊆
            {θ : UnitAddCircle | ‖∑ j : Fin m, b j * fourier (n₂ j) θ‖ < 2 * δ} := by
          intro θ ⟨hθ1, hθ2⟩
          rw [hE_eq, Set.mem_ofPred_eq] at hθ1
          rw [Set.mem_preimage, hE_eq, Set.mem_ofPred_eq] at hθ2
          rw [Set.mem_ofPred_eq]
          let q : UnitAddCircle → ℂ := fun t ↦
            a' 0 + ∑ j : Fin m, a' j.succ * fourier (n₂ j) t
          have hq_norm : ∀ t : UnitAddCircle,
              ‖q t‖ = ‖∑ j : Fin (m + 1), a' j * fourier (n' j) t‖ := fun t ↦ by
            have hmul : fourier (-n' 0) t * (∑ j : Fin (m + 1), a' j * fourier (n' j) t) = q t := by
              rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
              congr 1
              · rw [← mul_assoc, mul_comm (fourier (-n' 0) t) (a' 0), mul_assoc, ← fourier_add,
                  neg_add_cancel, fourier_zero]
                change a' 0 * 1 = a' 0; rw [mul_one]
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← mul_assoc, mul_comm (fourier (-n' 0) t) (a' j.succ), mul_assoc,
                  ← fourier_add, neg_add_eq_sub]
            rw [← hmul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
          have hdiff : ∑ j : Fin m, b j * fourier (n₂ j) θ = q (θ + h) - q θ := by
            simp only [q, b, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hadd : fourier (n₂ j) (θ + h) = fourier (n₂ j) θ * fourier (n₂ j) h := by
              obtain ⟨r₁, rfl⟩ := QuotientAddGroup.mk_surjective θ
              obtain ⟨r₂, rfl⟩ := QuotientAddGroup.mk_surjective h
              rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply,
                fourier_coe_apply, ← Complex.exp_add]
              congr 1; push_cast; ring
            rw [hadd]; ring
          rw [hdiff]
          calc ‖q (θ + h) - q θ‖ ≤ ‖q (θ + h)‖ + ‖q θ‖ := norm_sub_le _ _
            _ < δ + δ := by rw [hq_norm (θ + h), hq_norm θ]; linarith
            _ = 2 * δ := by ring
        have hvol_le : ((volume : Measure UnitAddCircle) (E ∩ (fun θ ↦ θ + h) ⁻¹' E)).toReal ≤
            C' * (2 * δ / A₂) ^ α' :=
          (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_diff)).trans
            (hIH n₂ hn₂_inj b A₂ hA₂_pos hA₂_le (2 * δ) (by linarith))
        have hchain : μ ^ 2 / 2 ≤ C' * (2 * δ / A₂) ^ α' := hh_vol.trans hvol_le
        have hfrac : 2 * δ / A₂ = (4 * (m : ℝ)) * (δ / A) * (μ ^ 2)⁻¹ := by
          simp only [A₂]
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
          field_simp [hApos.ne', hμ_pos.ne', hm_ne]; norm_num
        rw [hfrac, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)] at hchain
        have hpow_mul : μ ^ (2 + 2 * α') ≤ K * (δ / A) ^ α' := by
          have hμ_rpow : (μ ^ 2) ^ α' = μ ^ (2 * α') := by
            rw [← Real.rpow_natCast μ 2, ← Real.rpow_mul hμ_nonneg]; norm_num
          have hinv_rpow : ((μ ^ 2)⁻¹) ^ α' = (μ ^ (2 * α'))⁻¹ := by
            rw [Real.inv_rpow (sq_nonneg μ), hμ_rpow]
          rw [hinv_rpow] at hchain
          have hpos_rpow : 0 < μ ^ (2 * α') := Real.rpow_pos_of_pos hμ_pos _
          have h2 : μ ^ 2 * μ ^ (2 * α') ≤
              2 * C' * (4 * (m : ℝ)) ^ α' * (δ / A) ^ α' := by
            have hmul := mul_le_mul_of_nonneg_right hchain (by positivity : 0 ≤ 2 * μ ^ (2 * α'))
            have hlhs : μ ^ 2 / 2 * (2 * μ ^ (2 * α')) = μ ^ 2 * μ ^ (2 * α') := by ring
            have hrhs : C' * ((4 * (m : ℝ)) ^ α' * (δ / A) ^ α' * (μ ^ (2 * α'))⁻¹) *
                (2 * μ ^ (2 * α')) = 2 * C' * (4 * (m : ℝ)) ^ α' * (δ / A) ^ α' := by
              field_simp [hpos_rpow.ne']
            linarith
          have hadd_rpow : μ ^ (2 + 2 * α') = μ ^ 2 * μ ^ (2 * α') := by
            rw [Real.rpow_add hμ_pos, Real.rpow_two]
          rw [hadd_rpow]; exact h2
        have hfinal : μ ≤ (K ^ ((2 + 2 * α')⁻¹)) * (δ / A) ^ α := by
          have hr := Real.rpow_le_rpow (Real.rpow_nonneg hμ_nonneg _) hpow_mul
            (inv_nonneg.mpr hdenom_pos.le)
          rw [← Real.rpow_mul hμ_nonneg, mul_inv_cancel₀ hdenom_pos.ne', Real.rpow_one,
            Real.mul_rpow hKpos.le (by positivity),
            ← Real.rpow_mul (div_nonneg hδ.le hApos.le), ← div_eq_mul_inv] at hr
          exact hr
        exact hfinal.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end SparseSublevel

/-! ### Section 3: Uniform Negative-Logarithm Tail Integrability -/

section TailIntegrability

private lemma volume_eq_zero_of_sublevel_pow {F : UnitAddCircle → ℝ}
    {C α : ℝ} (hα : 0 < α)
    (hsub : ∀ δ : ℝ, 0 < δ → ((volume : Measure UnitAddCircle) {θ | F θ < δ}).toReal ≤ C * δ ^ α) :
    (volume : Measure UnitAddCircle) {θ | F θ = 0} = 0 := by
  have htoReal0 : ((volume : Measure UnitAddCircle) {θ | F θ = 0}).toReal = 0 := by
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    by_contra hpos; push Not at hpos
    have htend : Tendsto (fun n : ℕ ↦ C * ((1 / ((n : ℝ) + 1)) ^ α)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp h1).const_mul C
      simpa [Real.zero_rpow hα.ne'] using h2
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
    have hinc : {θ : UnitAddCircle | F θ = 0} ⊆ {θ | F θ < 1 / ((n : ℝ) + 1)} :=
      fun θ hθ ↦ by change F θ < _; rw [show F θ = 0 from hθ]; positivity
    have hle := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hinc)).trans
      (hsub (1 / ((n : ℝ) + 1)) (by positivity))
    linarith
  exact ((ENNReal.toReal_eq_zero_iff _).mp htoReal0).resolve_right (measure_ne_top _ _)

private lemma setLIntegral_abs_log_le_of_sublevel_pow {F : UnitAddCircle → ℝ}
    (hF_meas : Measurable F) (hF_nonneg : ∀ θ, 0 ≤ F θ)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hsub : ∀ δ : ℝ, 0 < δ → ((volume : Measure UnitAddCircle) {θ | F θ < δ}).toReal ≤ C * δ ^ α)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∫⁻ θ in {θ : UnitAddCircle | F θ < δ}, ENNReal.ofReal |Real.log (F θ)| ≤
      ENNReal.ofReal (C * δ ^ α *
        (Real.log (δ⁻¹) / (1 - (2 : ℝ) ^ (-α)) +
          Real.log 2 / (1 - (2 : ℝ) ^ (-α)) ^ 2)) := by
  have hzero_null : (volume : Measure UnitAddCircle) {θ | F θ = 0} = 0 :=
    volume_eq_zero_of_sublevel_pow hα hsub
  let S : ℕ → Set UnitAddCircle := fun j ↦
    {θ | δ * ((2 : ℝ) ^ (j + 1))⁻¹ ≤ F θ ∧ F θ < δ * ((2 : ℝ) ^ j)⁻¹}
  have hcover : {θ : UnitAddCircle | F θ < δ} ⊆ {θ | F θ = 0} ∪ ⋃ j : ℕ, S j := by
    intro θ hθ
    by_cases h0 : F θ = 0
    · exact Or.inl h0
    · refine Or.inr (Set.mem_iUnion.mpr ?_)
      have hFpos : 0 < F θ := lt_of_le_of_ne (hF_nonneg θ) (Ne.symm h0)
      have hlt : 1 < δ / F θ := (one_lt_div hFpos).mpr hθ
      have hex : ∃ j : ℕ, δ / F θ ≤ (2 : ℝ) ^ (j + 1) := by
        obtain ⟨j, hj⟩ := exists_nat_gt (δ / F θ)
        refine ⟨j, hj.le.trans ?_⟩
        exact_mod_cast (Nat.lt_two_pow_self (n := j + 1)).le.trans' (Nat.le_succ j)
      let j := Nat.find hex
      have hj_le : δ / F θ ≤ (2 : ℝ) ^ (j + 1) := Nat.find_spec hex
      have hj_gt : (2 : ℝ) ^ j < δ / F θ := by
        by_cases hj0 : j = 0
        · simpa [hj0] using hlt
        · have := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hj0) Nat.one_pos)
          push Not at this
          rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)] at this
      refine ⟨j, ?_, ?_⟩
      · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hFpos] at hj_le; linarith
      · rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
        rw [lt_div_iff₀ hFpos] at hj_gt; linarith
  have hstep : ∀ j : ℕ,
      ∫⁻ θ in S j, ENNReal.ofReal |Real.log (F θ)| ≤
        ENNReal.ofReal ((Real.log (δ⁻¹) + ((j : ℝ) + 1) * Real.log 2) *
          (C * (δ * ((2 : ℝ) ^ j)⁻¹) ^ α)) := fun j ↦ by
    have hbd : ∀ θ ∈ S j,
        ENNReal.ofReal |Real.log (F θ)| ≤
          ENNReal.ofReal (Real.log (δ⁻¹) + ((j : ℝ) + 1) * Real.log 2) := fun θ ⟨hlo, hhi⟩ ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hFpos : 0 < F θ := lt_of_lt_of_le (by positivity) hlo
      have hFlt1 : F θ < 1 := hhi.trans_le <| by
        have h2 : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        nlinarith
      rw [abs_of_neg (Real.log_neg hFpos hFlt1), neg_le]
      have hlog_lo := Real.log_le_log (by positivity) hlo
      rw [Real.log_mul hδ0.ne' (by positivity), Real.log_inv, Real.log_pow] at hlog_lo
      rw [Real.log_inv]
      push_cast at hlog_lo; linarith
    refine (setLIntegral_mono' ((measurableSet_Ici.preimage hF_meas).inter
      (measurableSet_Iio.preimage hF_meas)) hbd).trans ?_
    rw [setLIntegral_const]
    have hvol : (volume : Measure UnitAddCircle) (S j) ≤
        ENNReal.ofReal (C * (δ * ((2 : ℝ) ^ j)⁻¹) ^ α) := by
      refine (measure_mono (show S j ⊆ {θ | F θ < δ * ((2 : ℝ) ^ j)⁻¹} from
        fun _ ⟨_, h2⟩ ↦ h2)).trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hsub _ (by positivity))
    refine (mul_le_mul_right hvol _).trans ?_
    rw [← ENNReal.ofReal_mul (by
      have h1 : 0 ≤ Real.log (δ⁻¹) := Real.log_nonneg ((one_le_inv₀ hδ0).mpr (by linarith))
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity)]
  have hsum_le : ∫⁻ θ in {θ : UnitAddCircle | F θ < δ}, ENNReal.ofReal |Real.log (F θ)| ≤
      ∑' j : ℕ, ENNReal.ofReal ((Real.log (δ⁻¹) + ((j : ℝ) + 1) * Real.log 2) *
        (C * (δ * ((2 : ℝ) ^ j)⁻¹) ^ α)) := by
    calc ∫⁻ θ in {θ : UnitAddCircle | F θ < δ}, ENNReal.ofReal |Real.log (F θ)|
        ≤ ∫⁻ θ in {θ | F θ = 0} ∪ ⋃ j : ℕ, S j, ENNReal.ofReal |Real.log (F θ)| :=
          lintegral_mono_set hcover
      _ ≤ (∫⁻ θ in {θ | F θ = 0}, ENNReal.ofReal |Real.log (F θ)|) +
          ∫⁻ θ in ⋃ j : ℕ, S j, ENNReal.ofReal |Real.log (F θ)| :=
          lintegral_union_le _ _ _
      _ = ∫⁻ θ in ⋃ j : ℕ, S j, ENNReal.ofReal |Real.log (F θ)| := by
          rw [Measure.restrict_eq_zero.mpr hzero_null, lintegral_zero_measure, zero_add]
      _ ≤ ∑' j : ℕ, ∫⁻ θ in S j, ENNReal.ofReal |Real.log (F θ)| := lintegral_iUnion_le _ _
      _ ≤ _ := tsum_le_tsum hstep
  refine hsum_le.trans ?_
  set r : ℝ := (2 : ℝ) ^ (-α)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  have hterm : ∀ j : ℕ,
      (Real.log (δ⁻¹) + ((j : ℝ) + 1) * Real.log 2) * (C * (δ * ((2 : ℝ) ^ j)⁻¹) ^ α) =
        C * δ ^ α * (Real.log (δ⁻¹) * r ^ j + Real.log 2 * (((j : ℝ) + 1) * r ^ j)) := fun j ↦ by
    have hpow : (δ * ((2 : ℝ) ^ j)⁻¹) ^ α = δ ^ α * r ^ j := by
      rw [Real.mul_rpow hδ0.le (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast r j, ← Real.rpow_mul (by positivity)]
      congr 2; ring
    rw [hpow]; ring
  simp_rw [hterm]
  have hhs1 : HasSum (fun j : ℕ ↦ r ^ j) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hhs2 : HasSum (fun j : ℕ ↦ ((j : ℝ) + 1) * r ^ j) ((1 - r) ^ 2)⁻¹ := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hr0]; exact hr1)
    convert h1.add hhs1 using 1
    · ext j; ring
    · have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
      field_simp [hne]; ring
  have hhs_tot : HasSum
      (fun j : ℕ ↦ C * δ ^ α * (Real.log (δ⁻¹) * r ^ j + Real.log 2 * (((j : ℝ) + 1) * r ^ j)))
      (C * δ ^ α * (Real.log (δ⁻¹) / (1 - r) + Real.log 2 / (1 - r) ^ 2)) := by
    simpa [div_eq_mul_inv] using
      ((hhs1.mul_left (Real.log (δ⁻¹))).add (hhs2.mul_left (Real.log 2))).mul_left (C * δ ^ α)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by
    have h1 : 0 ≤ Real.log (δ⁻¹) := Real.log_nonneg ((one_le_inv₀ hδ0).mpr (by linarith))
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity) hhs_tot.summable, hhs_tot.tsum_eq]

end TailIntegrability

/-! ### Section 4: Kronecker Specialization and Torus Equidistribution -/

section KroneckerEquidistribution

/-- Base-$M$ Kronecker exponent $\sum_{i=0}^{d-1} m_i M^i$ for nonnegative exponents
$m \in \mathbb{Z}^d$. -/
def kroneckerNat (d M : ℕ) (m : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (m i).toNat * M ^ i.val

@[simp] lemma kroneckerNat_zero (d M : ℕ) : kroneckerNat d M 0 = 0 := by
  simp [kroneckerNat]

lemma kroneckerNat_eq (d M : ℕ) (m : Fin d → ℤ) :
    kroneckerNat d M m = ∑ i : Fin d, (m i).toNat * M ^ i.val := by rfl

/-- Signed base-$M$ Kronecker linear form $\sum_{i=0}^{d-1} m_i M^i$ on $\mathbb{Z}^d$. -/
def kroneckerInt (d M : ℕ) (m : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, m i * (M : ℤ) ^ i.val

@[simp] lemma kroneckerInt_zero (d M : ℕ) : kroneckerInt d M 0 = 0 := by
  simp [kroneckerInt]

lemma kroneckerInt_eq (d M : ℕ) (m : Fin d → ℤ) :
    kroneckerInt d M m = ∑ i : Fin d, m i * (M : ℤ) ^ i.val := by rfl

/-- The Kronecker specialization polynomial $g_M(t) = f(t, t^M, \dots, t^{M^{d-1}})
\in \mathbb{Z}[t]$ for a nonnegative-support integer Laurent polynomial $f \in R_d$. -/
noncomputable def kroneckerPoly (d : ℕ) (f : LaurentPolynomialZ d) (M : ℕ) : Polynomial ℤ :=
  f.coeff.sum fun m c ↦ Polynomial.monomial (kroneckerNat d M m) c

@[simp] lemma kroneckerPoly_zero (d M : ℕ) : kroneckerPoly d 0 M = 0 := by
  simp [kroneckerPoly]

lemma kroneckerPoly_eq (d : ℕ) (f : LaurentPolynomialZ d) (M : ℕ) :
    kroneckerPoly d f M = f.coeff.sum fun m c ↦ Polynomial.monomial (kroneckerNat d M m) c := by
  rfl

/-- The torus embedding $\gamma_M(\theta) = (\theta, M\theta, \dots, M^{d-1}\theta) \in
\mathbb{T}^d$. -/
def kroneckerTorusMap (d M : ℕ) (θ : UnitAddCircle) : UnitAddTorus (Fin d) :=
  fun i ↦ (M ^ i.val : ℕ) • θ

@[fun_prop]
lemma continuous_kroneckerTorusMap (d M : ℕ) : Continuous (kroneckerTorusMap d M) :=
  continuous_pi fun i ↦ continuous_nsmul (M ^ i.val)

lemma kroneckerInt_ne_zero_of_large {d : ℕ} {m : Fin d → ℤ} (hm : m ≠ 0) :
    ∀ᶠ M : ℕ in atTop, kroneckerInt d M m ≠ 0 := by
  let B : ℕ := Finset.univ.sup fun i : Fin d ↦ (m i).natAbs
  refine Filter.eventually_atTop.mpr ⟨2 * B + 1, fun M hM hzero ↦ hm ?_⟩
  have haux : ∀ k : ℕ, k ≤ d → ∀ i : Fin d, i.val < k → m i = 0 := by
    intro k hk
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      have hk_prev := ih (by omega)
      intro i hi
      by_cases hik : i.val < k
      · exact hk_prev i hik
      · have heq : i.val = k := by omega
        have hM_pos : 0 < M := by omega
        have hdiv : ((M : ℤ) ^ (k + 1)) ∣ (m i * (M : ℤ) ^ k) := by
          have hsum_split : kroneckerInt d M m =
              m i * (M : ℤ) ^ k +
                ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.val),
                  m j * (M : ℤ) ^ j.val := by
            rw [kroneckerInt, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), heq]
            congr 1; symm
            refine Finset.sum_subset (fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_erase.mpr ⟨fun h ↦ by omega, Finset.mem_univ j⟩) fun j hj hnot ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            have hjlt : j.val < k := by
              have : j.val ≠ k := fun h ↦ hne (Fin.ext (by omega)); omega
            rw [hk_prev j hjlt, zero_mul]
          rw [hzero] at hsum_split
          have htail_div : ((M : ℤ) ^ (k + 1)) ∣
              ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.val),
                m j * (M : ℤ) ^ j.val :=
            Finset.dvd_sum fun j hj ↦
              dvd_mul_of_dvd_right (pow_dvd_pow (M : ℤ) (Finset.mem_filter.mp hj).2) _
          have hneg : m i * (M : ℤ) ^ k =
              -(∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.val),
                m j * (M : ℤ) ^ j.val) := by linarith
          rw [hneg]; exact dvd_neg.mpr htail_div
        have hM_dvd : (M : ℤ) ∣ m i := by
          obtain ⟨q, hq⟩ := hdiv
          refine ⟨q, ?_⟩
          have hpow_ne : ((M : ℤ) ^ k) ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hM_pos.ne')
          rw [pow_succ, mul_assoc] at hq
          exact (mul_right_cancel₀ hpow_ne (by linarith : (M : ℤ) * q * (M : ℤ) ^ k =
            m i * (M : ℤ) ^ k)).symm
        have hlt_abs : (m i).natAbs < M := by
          have hleB : (m i).natAbs ≤ B :=
            Finset.le_sup (f := fun j : Fin d ↦ (m j).natAbs) (Finset.mem_univ i)
          omega
        exact Int.eq_zero_of_abs_lt_dvd hM_dvd (by
          rw [Int.abs_eq_natAbs]; exact Int.ofNat_lt.mpr hlt_abs)
  exact funext fun i ↦ haux d le_rfl i i.isLt

lemma kroneckerNat_inj_on_box {d M : ℕ} (hM : 0 < M) {m₁ m₂ : Fin d → ℤ}
    (h1 : ∀ i, 0 ≤ m₁ i ∧ (m₁ i).toNat < M) (h2 : ∀ i, 0 ≤ m₂ i ∧ (m₂ i).toNat < M)
    (heq : kroneckerNat d M m₁ = kroneckerNat d M m₂) : m₁ = m₂ := by
  have haux : ∀ k : ℕ, k ≤ d → ∀ i : Fin d, i.val < k → (m₁ i).toNat = (m₂ i).toNat := by
    intro k hk
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      have hk_prev := ih (by omega)
      intro i hi
      by_cases hik : i.val < k
      · exact hk_prev i hik
      · have hi_eq : i.val = k := by omega
        have hsum_eq : ∀ m : Fin d → ℤ,
            kroneckerNat d M m =
              (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < k), (m j).toNat * M ^ j.val) +
              (m i).toNat * M ^ k +
              ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.val),
                (m j).toNat * M ^ j.val := fun m ↦ by
          rw [kroneckerNat]
          have h1s : (Finset.univ : Finset (Fin d)) =
              (Finset.univ.filter (fun j : Fin d ↦ j.val < k)) ∪
                ({i} ∪ Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.val)) := by
            ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              Finset.mem_singleton, true_and, true_iff]
            rcases lt_trichotomy j.val k with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (Fin.ext (by omega)))
            · exact Or.inr (Or.inr (by omega))
          have hd1 : Disjoint (Finset.univ.filter (fun j : Fin d ↦ j.val < k))
              ({i} ∪ Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.val)) := by
            rw [Finset.disjoint_left]; intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton] at hj ⊢
            rintro (rfl | hj2) <;> omega
          have hd2 : Disjoint ({i} : Finset (Fin d))
              (Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.val)) := by
            rw [Finset.disjoint_singleton_left]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
          conv_lhs => rw [h1s]
          rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, hi_eq, add_assoc]
        have hlo_eq :
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < k), (m₁ j).toNat * M ^ j.val =
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < k), (m₂ j).toNat * M ^ j.val :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hk_prev j (Finset.mem_filter.mp hj).2]
        rw [hsum_eq m₁, hsum_eq m₂, hlo_eq] at heq
        have hrem : (m₁ i).toNat * M ^ k +
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.val), (m₁ j).toNat * M ^ j.val =
            (m₂ i).toNat * M ^ k +
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.val), (m₂ j).toNat * M ^ j.val := by
          omega
        have htail_dvd : ∀ m : Fin d → ℤ,
            M ^ (k + 1) ∣ ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.val),
              (m j).toNat * M ^ j.val := fun m ↦
          Finset.dvd_sum fun j hj ↦
            dvd_mul_of_dvd_right (pow_dvd_pow M (Finset.mem_filter.mp hj).2) _
        obtain ⟨q₁, hq₁⟩ := htail_dvd m₁
        obtain ⟨q₂, hq₂⟩ := htail_dvd m₂
        rw [hq₁, hq₂] at hrem
        have hdiv_eq : (m₁ i).toNat + M * q₁ = (m₂ i).toNat + M * q₂ :=
          Nat.eq_of_mul_eq_mul_right (pow_pos hM k) (by
            rw [add_mul, add_mul]
            rw [pow_succ'] at hrem
            linarith)
        have hmod := congrArg (· % M) hdiv_eq
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h1 i).2,
          Nat.mod_eq_of_lt (h2 i).2] at hmod
        exact hmod
  ext i
  have hnat := haux d le_rfl i i.isLt
  have h1i := (h1 i).1; have h2i := (h2 i).1; omega

/-- Equidistribution along the Kronecker curve $\theta \mapsto (\theta, M\theta, \dots,
M^{d-1}\theta)$ for every continuous function on $\mathbb{T}^d$. -/
theorem tendsto_integral_kronecker_of_continuous (d : ℕ) (h : C(UnitAddTorus (Fin d), ℝ)) :
    Tendsto (fun M : ℕ ↦ ∫ θ : UnitAddCircle, h (kroneckerTorusMap d M θ)) atTop
      (𝓝 (∫ ϑ : UnitAddTorus (Fin d), h ϑ)) := by
  suffices hC : ∀ g : C(UnitAddTorus (Fin d), ℂ),
      Tendsto (fun M : ℕ ↦ ∫ θ : UnitAddCircle, g (kroneckerTorusMap d M θ)) atTop
        (𝓝 (∫ ϑ : UnitAddTorus (Fin d), g ϑ)) by
    let g : C(UnitAddTorus (Fin d), ℂ) :=
      ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ h
    have hg := (Complex.continuous_re.tendsto _).comp (hC g)
    have hre1 : ∀ M : ℕ, Complex.re (∫ θ : UnitAddCircle, g (kroneckerTorusMap d M θ)) =
        ∫ θ : UnitAddCircle, h (kroneckerTorusMap d M θ) := fun M ↦ by
      have hgM : Integrable (fun θ : UnitAddCircle ↦ g (kroneckerTorusMap d M θ)) volume :=
        (g.continuous.comp (continuous_kroneckerTorusMap d M)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simpa [g] using (Complex.reCLM.integral_comp_comm hgM).symm
    have hre2 : Complex.re (∫ ϑ : UnitAddTorus (Fin d), g ϑ) =
        ∫ ϑ : UnitAddTorus (Fin d), h ϑ := by
      have hg0 : Integrable (fun ϑ : UnitAddTorus (Fin d) ↦ g ϑ) volume :=
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simpa [g] using (Complex.reCLM.integral_comp_comm hg0).symm
    rw [hre2] at hg
    exact hg.congr hre1
  intro g
  have hchar : ∀ m : Fin d → ℤ,
      Tendsto (fun M : ℕ ↦ ∫ θ : UnitAddCircle, mFourier m (kroneckerTorusMap d M θ)) atTop
        (𝓝 (∫ ϑ : UnitAddTorus (Fin d), mFourier m ϑ)) := fun m ↦ by
    have hcomp : ∀ (M : ℕ) (θ : UnitAddCircle),
        mFourier m (kroneckerTorusMap d M θ) = fourier (kroneckerInt d M m) θ := fun M θ ↦ by
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have harg : kroneckerTorusMap d M (r : UnitAddCircle) =
          fun i ↦ (((M ^ i.val : ℕ) * r : ℝ) : UnitAddCircle) := by
        ext i
        change (M ^ i.val : ℕ) • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) r) =
          QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) ((M ^ i.val : ℕ) * r)
        rw [← map_nsmul, nsmul_eq_mul]
      rw [harg]
      change (∏ i : Fin d, fourier (m i) (((M ^ i.val : ℕ) * r : ℝ) : UnitAddCircle)) = _
      simp_rw [fourier_coe_apply]
      rw [← Complex.exp_sum]
      congr 1
      simp only [kroneckerInt, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        Complex.ofReal_one, div_one, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    simp_rw [hcomp]
    by_cases hm : m = 0
    · subst hm
      have h0 : ∀ M : ℕ, kroneckerInt d M 0 = 0 := fun M ↦ by simp [kroneckerInt]
      simp [h0, mFourier_zero]
    · have hint_torus : ∫ ϑ : UnitAddTorus (Fin d), mFourier m ϑ = 0 := by
        obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, m i ≠ 0 := by
          by_contra hall; push Not at hall; exact hm (funext hall)
        have hpi : ∫ ϑ : UnitAddTorus (Fin d), mFourier m ϑ =
            ∏ i : Fin d, ∫ t : UnitAddCircle, fourier (m i) t := by
          change ∫ ϑ : UnitAddTorus (Fin d), (∏ i : Fin d, fourier (m i) (ϑ i)) = _
          exact MeasureTheory.integral_fintype_prod_volume_eq_prod
            (f := fun (i : Fin d) (t : UnitAddCircle) ↦ fourier (m i) t)
        rw [hpi]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (integral_fourier_eq_zero_of_ne_zero hi₀)
      rw [hint_torus]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [kroneckerInt_ne_zero_of_large hm] with M hM
      exact (integral_fourier_eq_zero_of_ne_zero hM).symm
  have hsub : ∀ p ∈ mFourierSubalgebra (Fin d),
      Tendsto (fun M : ℕ ↦ ∫ θ : UnitAddCircle, p (kroneckerTorusMap d M θ)) atTop
        (𝓝 (∫ ϑ : UnitAddTorus (Fin d), p ϑ)) := fun p hp ↦ by
    have hp' : p ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin d))) := by
      rwa [← UnitAddTorus.mFourierSubalgebra_coe]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp'
    · rintro _ ⟨m, rfl⟩; exact hchar m
    · simp
    · intro x y _ _ ihx ihy
      have h1 : ∀ M : ℕ, ∫ θ : UnitAddCircle, (x + y) (kroneckerTorusMap d M θ) =
          (∫ θ : UnitAddCircle, x (kroneckerTorusMap d M θ)) +
            ∫ θ : UnitAddCircle, y (kroneckerTorusMap d M θ) := fun M ↦
        integral_add
          ((x.continuous.comp (continuous_kroneckerTorusMap d M)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((y.continuous.comp (continuous_kroneckerTorusMap d M)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      have h2 : ∫ ϑ : UnitAddTorus (Fin d), (x + y) ϑ =
          (∫ ϑ : UnitAddTorus (Fin d), x ϑ) + ∫ ϑ : UnitAddTorus (Fin d), y ϑ :=
        integral_add
          (x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      simp_rw [h1, h2]; exact ihx.add ihy
    · intro c x _ ihx
      have h1 : ∀ M : ℕ, ∫ θ : UnitAddCircle, (c • x) (kroneckerTorusMap d M θ) =
          c • ∫ θ : UnitAddCircle, x (kroneckerTorusMap d M θ) := fun M ↦
        integral_smul c (fun θ ↦ x (kroneckerTorusMap d M θ))
      have h2 : ∫ ϑ : UnitAddTorus (Fin d), (c • x) ϑ = c • ∫ ϑ : UnitAddTorus (Fin d), x ϑ :=
        integral_smul c (fun ϑ ↦ x ϑ)
      simp_rw [h1, h2]; exact ihx.const_smul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : g ∈ closure (mFourierSubalgebra (Fin d) : Set C(UnitAddTorus (Fin d), ℂ)) := by
    have : g ∈ (mFourierSubalgebra (Fin d)).topologicalClosure := by
      rw [UnitAddTorus.mFourierSubalgebra_closure_eq_top]; trivial
    exact this
  obtain ⟨p, hp, hgp⟩ := Metric.mem_closure_iff.mp hdense (ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hsub p hp)) (ε / 3) (by linarith)
  refine ⟨N, fun M hM ↦ ?_⟩
  have hnorm_gp : ∀ ϑ : UnitAddTorus (Fin d), ‖g ϑ - p ϑ‖ ≤ ε / 3 := fun ϑ ↦
    (ContinuousMap.norm_coe_le_norm (g - p) ϑ).trans (by rw [← dist_eq_norm]; exact hgp.le)
  have h1 : dist (∫ θ : UnitAddCircle, g (kroneckerTorusMap d M θ))
      (∫ θ : UnitAddCircle, p (kroneckerTorusMap d M θ)) ≤ ε / 3 := by
    have hgM : Integrable (fun θ : UnitAddCircle ↦ g (kroneckerTorusMap d M θ)) volume :=
      (g.continuous.comp (continuous_kroneckerTorusMap d M)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpM : Integrable (fun θ : UnitAddCircle ↦ p (kroneckerTorusMap d M θ)) volume :=
      (p.continuous.comp (continuous_kroneckerTorusMap d M)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [dist_eq_norm, ← integral_sub hgM hpM]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (hgM.sub hpM).norm (integrable_const _)
      (fun θ ↦ hnorm_gp _)).trans_eq (by simp)
  have h2 : dist (∫ θ : UnitAddCircle, p (kroneckerTorusMap d M θ))
      (∫ ϑ : UnitAddTorus (Fin d), p ϑ) < ε / 3 := hN M hM
  have h3 : dist (∫ ϑ : UnitAddTorus (Fin d), p ϑ)
      (∫ ϑ : UnitAddTorus (Fin d), g ϑ) ≤ ε / 3 := by
    have hg0 : Integrable (fun ϑ : UnitAddTorus (Fin d) ↦ g ϑ) volume :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hp0 : Integrable (fun ϑ : UnitAddTorus (Fin d) ↦ p ϑ) volume :=
      p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [dist_comm, dist_eq_norm, ← integral_sub hg0 hp0]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (hg0.sub hp0).norm (integrable_const _) hnorm_gp).trans_eq (by simp)
  linarith [dist_triangle (∫ θ : UnitAddCircle, g (kroneckerTorusMap d M θ))
    (∫ θ : UnitAddCircle, p (kroneckerTorusMap d M θ)) (∫ ϑ : UnitAddTorus (Fin d), g ϑ),
    dist_triangle (∫ θ : UnitAddCircle, p (kroneckerTorusMap d M θ))
    (∫ ϑ : UnitAddTorus (Fin d), p ϑ) (∫ ϑ : UnitAddTorus (Fin d), g ϑ)]

end KroneckerEquidistribution

/-! ### Section 5: Lawton's Limit Theorem for Kronecker Specializations -/

section LawtonTheorem

/-- Evaluation of an integer Laurent polynomial $f \in R_d$ on the additive $d$-torus
`UnitAddTorus (Fin d)` as $\sum_m f_m e^{2\pi i m \cdot \vartheta}$. -/
noncomputable def evalTorus {d : ℕ} (f : LaurentPolynomialZ d)
    (ϑ : UnitAddTorus (Fin d)) : ℂ :=
  f.coeff.sum fun m c ↦ (c : ℂ) * mFourier m ϑ

@[simp] lemma evalTorus_zero {d : ℕ} (ϑ : UnitAddTorus (Fin d)) :
    evalTorus (0 : LaurentPolynomialZ d) ϑ = 0 := by
  simp [evalTorus]

lemma evalTorus_eq {d : ℕ} (f : LaurentPolynomialZ d) (ϑ : UnitAddTorus (Fin d)) :
    evalTorus f ϑ = f.coeff.sum fun m c ↦ (c : ℂ) * mFourier m ϑ := by rfl

@[fun_prop]
lemma continuous_evalTorus {d : ℕ} (f : LaurentPolynomialZ d) :
    Continuous (evalTorus f) := by
  classical
  change Continuous fun ϑ : UnitAddTorus (Fin d) ↦
    ∑ m ∈ f.coeff.support, (f.coeff m : ℂ) * mFourier m ϑ
  fun_prop

lemma measurePreserving_coe_unitCubeMeasure (d : ℕ) :
    MeasurePreserving (fun (θ : Fin d → ℝ) (i : Fin d) ↦ (θ i : UnitAddCircle))
      (LaurentPolynomialZ.unitCubeMeasure d) (volume : Measure (UnitAddTorus (Fin d))) := by
  have h1 : ∀ _ : Fin d, MeasurePreserving (fun x : ℝ ↦ (x : UnitAddCircle))
      ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) (volume : Measure UnitAddCircle) :=
    fun _ ↦ by simpa [zero_add] using UnitAddCircle.measurePreserving_mk 0
  have hpi := measurePreserving_pi
    (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 1))
    (fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) h1
  change MeasurePreserving _ (Measure.pi _) (volume : Measure (UnitAddTorus (Fin d)))
  simpa only [volume_pi] using hpi

lemma evalTorus_coe_eq_evalComplex {d : ℕ} (f : LaurentPolynomialZ d) (θ : Fin d → ℝ) :
    evalTorus f (fun i ↦ (θ i : UnitAddCircle)) =
      LaurentPolynomialZ.evalComplex f (LaurentPolynomialZ.unitTorusParam θ) := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalTorus]
  | add g h ihg ihh =>
    rw [LaurentPolynomialZ.evalComplex_add, ← ihg, ← ihh]
    simp only [evalTorus, AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)
  | single m c =>
    change evalTorus (LaurentPolynomialZ.monomialZ d m c) _ =
      LaurentPolynomialZ.evalComplex (LaurentPolynomialZ.monomialZ d m c) _
    have hcoeff : (LaurentPolynomialZ.monomialZ d m c).coeff = Finsupp.single m c := by
      ext k
      simp [LaurentPolynomialZ.monomialZ_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [evalTorus, hcoeff, Finsupp.sum_single_index (by simp),
      LaurentPolynomialZ.evalComplex_monomialZ]
    change (c : ℂ) * (∏ i : Fin d, fourier (m i) (θ i : UnitAddCircle)) = _
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [fourier_coe_apply]
    have hparam : (LaurentPolynomialZ.unitTorusParam θ i : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * θ i) := rfl
    rw [hparam, ← Complex.exp_int_mul]
    simp only [Complex.ofReal_one, div_one]
    congr 1; ring

private lemma eval_kroneckerPoly_eq_evalTorus {d : ℕ} {f : LaurentPolynomialZ d}
    (hsupp : ∀ m ∈ f.coeff.support, ∀ i : Fin d, 0 ≤ m i) (M : ℕ) (θ : UnitAddCircle) :
    ((kroneckerPoly d f M).map (Int.castRingHom ℂ)).eval (fourier 1 θ) =
      evalTorus f (kroneckerTorusMap d M θ) := by
  classical
  rw [kroneckerPoly, Finsupp.sum, Polynomial.map_sum,
    show ∀ s : Finset (Fin d → ℤ), ∀ g : (Fin d → ℤ) → Polynomial ℂ,
      (∑ m ∈ s, g m).eval (fourier 1 θ) = ∑ m ∈ s, (g m).eval (fourier 1 θ) from
      fun s g ↦ map_sum (Polynomial.evalRingHom (fourier 1 θ)) g s,
    evalTorus, Finsupp.sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Polynomial.map_monomial, Polynomial.eval_monomial, Int.coe_castRingHom]
  congr 1
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have harg : kroneckerTorusMap d M (r : UnitAddCircle) =
      fun i ↦ (((M ^ i.val : ℕ) * r : ℝ) : UnitAddCircle) := by
    ext i
    change (M ^ i.val : ℕ) • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) r) =
      QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) ((M ^ i.val : ℕ) * r)
    rw [← map_nsmul, nsmul_eq_mul]
  rw [harg]
  change (fourier 1 (r : UnitAddCircle)) ^ (kroneckerNat d M m) =
    ∏ i : Fin d, fourier (m i) (((M ^ i.val : ℕ) * r : ℝ) : UnitAddCircle)
  rw [fourier_coe_apply]
  simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one]
  rw [← Complex.exp_nat_mul]
  simp_rw [fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [kroneckerNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Complex.ofReal_one, div_one,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ((m i).toNat : ℂ) = (m i : ℂ) := by
    have := Int.toNat_of_nonneg (hsupp m hm i); exact_mod_cast this
  rw [hi]; push_cast; ring

private lemma log_mahlerMeasure_kroneckerPoly_eq_integral {d : ℕ} {f : LaurentPolynomialZ d}
    (hsupp : ∀ m ∈ f.coeff.support, ∀ i : Fin d, 0 ≤ m i) (M : ℕ) :
    Real.log ((kroneckerPoly d f M).map (Int.castRingHom ℂ)).mahlerMeasure =
      ∫ θ : UnitAddCircle, Real.log ‖evalTorus f (kroneckerTorusMap d M θ)‖ := by
  set p : Polynomial ℂ := (kroneckerPoly d f M).map (Int.castRingHom ℂ)
  rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, Polynomial.logMahlerMeasure_def,
    Real.circleAverage_def]
  have h1 := AddCircle.intervalIntegral_preimage 1 0
    (fun θ : UnitAddCircle ↦ Real.log ‖p.eval (fourier 1 θ)‖)
  have h2 := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ Real.log ‖p.eval (circleMap 0 1 x)‖) Real.two_pi_pos.ne' (a := 0) (b := 1)
  simp only [zero_add, mul_zero, mul_one] at h1 h2
  have hconv : ∀ x : ℝ,
      fourier 1 (x : UnitAddCircle) = circleMap 0 1 (2 * Real.pi * x) := fun x ↦ by
    rw [fourier_coe_apply, circleMap]
    simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one, zero_add, one_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; ring_nf
  have hEq : (2 * Real.pi)⁻¹ • ∫ x in (0 : ℝ)..(2 * Real.pi), Real.log ‖p.eval (circleMap 0 1 x)‖ =
      ∫ θ : UnitAddCircle, Real.log ‖p.eval (fourier 1 θ)‖ := by
    rw [← h2, ← h1]
    congr 1 with x; rw [hconv]
  rw [hEq]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only [p]
  rw [eval_kroneckerPoly_eq_evalTorus hsupp M θ]

lemma log_mahlerMeasure_eq_integral_evalTorus {d : ℕ} {f : LaurentPolynomialZ d}
    (hf : f ≠ 0) :
    Real.log (LaurentPolynomialZ.mahlerMeasure f) =
      ∫ ϑ : UnitAddTorus (Fin d), Real.log ‖evalTorus f ϑ‖ := by
  rw [LaurentPolynomialZ.mahlerMeasure_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hf),
    Real.log_exp]
  have hmp := measurePreserving_coe_unitCubeMeasure d
  simp_rw [← evalTorus_coe_eq_evalComplex f]
  have haesm : AEStronglyMeasurable
      (fun ϑ : UnitAddTorus (Fin d) ↦ Real.log ‖evalTorus f ϑ‖)
      (Measure.map (fun (θ : Fin d → ℝ) (i : Fin d) ↦ (θ i : UnitAddCircle))
        (LaurentPolynomialZ.unitCubeMeasure d)) := by
    rw [hmp.map_eq]
    exact (Real.measurable_log.comp (continuous_evalTorus f).norm.measurable).aestronglyMeasurable
  have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable haesm
  rw [hmp.map_eq] at hmap; exact hmap.symm

lemma kroneckerPoly_ne_zero_of_large {d : ℕ} {f : LaurentPolynomialZ d} (hf : f ≠ 0)
    (hsupp : ∀ m ∈ f.coeff.support, ∀ i : Fin d, 0 ≤ m i)
    {D : ℕ} (hD : ∀ m ∈ f.coeff.support, ∀ i : Fin d, (m i).toNat ≤ D)
    {M : ℕ} (hM : D < M) :
    kroneckerPoly d f M ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr
    fun h0 ↦ hf (AddMonoidAlgebra.coeff_eq_zero.mp h0)
  intro hzero
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff (kroneckerNat d M m₀)) hzero
  rw [Polynomial.coeff_zero, kroneckerPoly, Finsupp.sum,
    show ∀ s : Finset (Fin d → ℤ), ∀ g : (Fin d → ℤ) → Polynomial ℤ,
      (∑ m ∈ s, g m).coeff (kroneckerNat d M m₀) =
        ∑ m ∈ s, (g m).coeff (kroneckerNat d M m₀) from
      fun s g ↦ map_sum (Polynomial.lcoeff ℤ (kroneckerNat d M m₀)) g s] at hc
  simp_rw [Polynomial.coeff_monomial] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · rw [Finsupp.single_eq_same] at hc
    exact Finsupp.mem_support_iff.mp hm₀ hc
  · intro m hm hne
    have hne_nat : kroneckerNat d M m ≠ kroneckerNat d M m₀ := fun heq ↦ hne <|
      kroneckerNat_inj_on_box (by omega)
        (fun i ↦ ⟨hsupp m hm i, lt_of_le_of_lt (hD m hm i) hM⟩)
        (fun i ↦ ⟨hsupp m₀ hm₀ i, lt_of_le_of_lt (hD m₀ hm₀ i) hM⟩) heq
    exact Finsupp.single_eq_of_ne hne_nat.symm
  · intro hnot; exact absurd hm₀ hnot

/-- **Lawton's limit theorem** for Kronecker specializations: for any $d \in \mathbb{N}$ and nonzero
integer Laurent polynomial $f \in R_d$ with nonnegative support,
$$\lim_{M \to \infty} \log M\bigl(f(t, t^M, \dots, t^{M^{d-1}})\bigr) = \log M(f).$$ -/
theorem tendsto_log_mahlerMeasure_kronecker {d : ℕ} {f : LaurentPolynomialZ d} (hf : f ≠ 0)
    (hsupp : ∀ m ∈ f.coeff.support, ∀ i : Fin d, 0 ≤ m i) :
    Tendsto (fun M : ℕ ↦
        Real.log ((kroneckerPoly d f M).map (Int.castRingHom ℂ)).mahlerMeasure)
      atTop (𝓝 (Real.log (LaurentPolynomialZ.mahlerMeasure f))) := by
  classical
  let D : ℕ := f.coeff.support.sup fun m ↦ Finset.univ.sup fun i : Fin d ↦ (m i).toNat
  have hD : ∀ m ∈ f.coeff.support, ∀ i : Fin d, (m i).toNat ≤ D := fun m hm i ↦
    (Finset.le_sup (f := fun j : Fin d ↦ (m j).toNat) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun r ↦ Finset.univ.sup fun j : Fin d ↦ (r j).toNat) hm)
  let k : ℕ := f.coeff.support.card
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr
    (Finsupp.support_nonempty_iff.mpr fun h0 ↦ hf (AddMonoidAlgebra.coeff_eq_zero.mp h0))
  obtain ⟨C, α, hCpos, hαpos, hsparse⟩ := exists_const_volume_sparseTrig_lt k hk_pos
  have hsub_M : ∀ M : ℕ, D < M → ∀ δ : ℝ, 0 < δ →
      ((volume : Measure UnitAddCircle)
        {θ : UnitAddCircle | ‖evalTorus f (kroneckerTorusMap d M θ)‖ < δ}).toReal ≤
        C * δ ^ α := fun M hM δ hδ ↦ by
    let e : Fin k ≃ f.coeff.support := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let n : Fin k → ℤ := fun j ↦ (kroneckerNat d M (e j).1 : ℤ)
    have hn_inj : Function.Injective n := fun j₁ j₂ h ↦ e.injective <| Subtype.ext <|
      kroneckerNat_inj_on_box (by omega)
        (fun i ↦ ⟨hsupp _ (e j₁).2 i, lt_of_le_of_lt (hD _ (e j₁).2 i) hM⟩)
        (fun i ↦ ⟨hsupp _ (e j₂).2 i, lt_of_le_of_lt (hD _ (e j₂).2 i) hM⟩)
        (Int.ofNat.inj h)
    let a : Fin k → ℂ := fun j ↦ (f.coeff (e j).1 : ℂ)
    have hA_ex : ∃ j : Fin k, (1 : ℝ) ≤ ‖a j‖ := by
      refine ⟨⟨0, hk_pos⟩, ?_⟩
      simp only [a, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp (e ⟨0, hk_pos⟩).2)
    have heq_fn : ∀ θ : UnitAddCircle,
        evalTorus f (kroneckerTorusMap d M θ) = ∑ j : Fin k, a j * fourier (n j) θ := fun θ ↦ by
      rw [← eval_kroneckerPoly_eq_evalTorus hsupp M θ, kroneckerPoly, Finsupp.sum,
        Polynomial.map_sum,
        show ∀ s : Finset (Fin d → ℤ), ∀ g : (Fin d → ℤ) → Polynomial ℂ,
          (∑ m ∈ s, g m).eval (fourier 1 θ) = ∑ m ∈ s, (g m).eval (fourier 1 θ) from
          fun s g ↦ map_sum (Polynomial.evalRingHom (fourier 1 θ)) g s,
        ← Finset.sum_coe_sort (s := f.coeff.support), ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_monomial, Polynomial.eval_monomial, Int.coe_castRingHom]
      congr 1
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [fourier_coe_apply, fourier_coe_apply]
      simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one, n, Int.cast_natCast]
      rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [heq_fn]
    simpa [div_one] using hsparse n hn_inj a 1 one_pos hA_ex δ hδ
  have hint_torus :
      Integrable (fun ϑ : UnitAddTorus (Fin d) ↦ Real.log ‖evalTorus f ϑ‖) volume := by
    have hmp := measurePreserving_coe_unitCubeMeasure d
    refine (hmp.integrable_comp (Real.measurable_log.comp
      (continuous_evalTorus f).norm.measurable).aestronglyMeasurable).mp ?_
    refine (LaurentPolynomialZ.integrable_log_norm_evalComplex_unitTorusParam hf).congr
      (Eventually.of_forall fun θ ↦ ?_)
    exact congrArg (fun z ↦ Real.log ‖z‖) (evalTorus_coe_eq_evalComplex f θ).symm
  have hae_ne_zero_torus : ∀ᵐ ϑ ∂(volume : Measure (UnitAddTorus (Fin d))), evalTorus f ϑ ≠ 0 := by
    let P : MvPolynomial (Fin d) ℂ :=
      MvPolynomial.map (Int.castRingHom ℂ)
        (f.coeff.sum fun m c ↦
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) c)
    have hP_eval : ∀ ϑ : UnitAddTorus (Fin d), MvPolynomial.toUnitAddTorus (Fin d) P ϑ =
        evalTorus f ϑ := fun ϑ ↦ by
      rw [MvPolynomial.toUnitAddTorus_apply, evalTorus]
      change MvPolynomial.eval _ (MvPolynomial.map (Int.castRingHom ℂ)
        (∑ m ∈ f.coeff.support, MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) (f.coeff m))) =
        ∑ m ∈ f.coeff.support, (f.coeff m : ℂ) * mFourier m ϑ
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Int.coe_castRingHom]
      change _ = (f.coeff m : ℂ) * ∏ i : Fin d, fourier (m i) (ϑ i)
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hexp : ((Finsupp.equivFunOnFinite.symm fun j ↦ (m j).toNat) i : ℤ) = m i := by
        change ((m i).toNat : ℤ) = m i; exact Int.toNat_of_nonneg (hsupp m hm i)
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (ϑ i)
      rw [← hr, fourier_coe_apply, fourier_coe_apply]
      simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one]
      rw [← Complex.exp_nat_mul]
      congr 1
      have : ((Finsupp.equivFunOnFinite.symm fun j ↦ (m j).toNat) i : ℂ) = (m i : ℂ) := by
        exact_mod_cast hexp
      rw [this]; ring
    have hP_ne : P ≠ 0 := by
      obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr
        fun h0 ↦ hf (AddMonoidAlgebra.coeff_eq_zero.mp h0)
      intro h0
      let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (m₀ i).toNat
      have hc := congrArg (fun Q : MvPolynomial (Fin d) ℂ ↦ Q.coeff α₀) h0
      simp only [P, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_map, Finsupp.sum,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
      rw [Finset.sum_eq_single m₀] at hc
      · simp only [α₀, ↓reduceIte, Int.coe_castRingHom] at hc
        exact Finsupp.mem_support_iff.mp hm₀ (Int.cast_eq_zero.mp hc)
      · intro m hm hne
        have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) ≠ α₀ := fun heq ↦ hne <| by
          ext i
          have h1 := hsupp m hm i; have h2 := hsupp m₀ hm₀ i
          have := congrArg (fun g : Fin d →₀ ℕ ↦ g i) heq
          change (m i).toNat = (m₀ i).toNat at this; omega
        simp [hne']
      · intro hnot; exact absurd hm₀ hnot
    have hnull := MvPolynomial.volume_setOfPred_toUnitAddTorus_eq_zero hP_ne
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ϑ hϑ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hP_eval] at hϑ
    exact hϑ
  have htorus_tail : Tendsto (fun δ : ℝ ↦
      ∫ ϑ : UnitAddTorus (Fin d),
        |Real.log (max ‖evalTorus f ϑ‖ δ) - Real.log ‖evalTorus f ϑ‖|)
      (𝓝[>] 0) (𝓝 0) := by
    have hdom : Tendsto (fun δ : ℝ ↦
        ∫ ϑ : UnitAddTorus (Fin d),
          |Real.log (max ‖evalTorus f ϑ‖ δ) - Real.log ‖evalTorus f ϑ‖|)
        (𝓝[>] 0) (𝓝 (∫ _ : UnitAddTorus (Fin d), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ϑ : UnitAddTorus (Fin d) ↦ |Real.log ‖evalTorus f ϑ‖|) ?_ ?_ hint_torus.norm ?_
      · filter_upwards [self_mem_nhdsWithin] with δ _
        exact ((Real.measurable_log.comp
          ((continuous_evalTorus f).norm.max continuous_const).measurable).sub
          (Real.measurable_log.comp
            (continuous_evalTorus f).norm.measurable)).norm.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ ⟨hδ0, hδ1⟩
        filter_upwards [hae_ne_zero_torus] with ϑ hϑ
        have hpos : 0 < ‖evalTorus f ϑ‖ := norm_pos_iff.mpr hϑ
        rw [Real.norm_eq_abs, abs_abs]
        by_cases hlt : ‖evalTorus f ϑ‖ < δ
        · rw [max_eq_right hlt.le, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hpos hlt.le))]
          have hlog_neg : Real.log ‖evalTorus f ϑ‖ < 0 := Real.log_neg hpos (hlt.trans hδ1)
          have hlogδ_neg : Real.log δ < 0 := Real.log_neg hδ0 hδ1
          rw [abs_of_neg hlog_neg]; linarith
        · push Not at hlt
          rw [max_eq_left hlt, sub_self, abs_zero]; exact abs_nonneg _
      · filter_upwards [hae_ne_zero_torus] with ϑ hϑ
        have hpos : 0 < ‖evalTorus f ϑ‖ := norm_pos_iff.mpr hϑ
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hpos] with δ ⟨_, hδ_lt⟩
        rw [max_eq_left hδ_lt.le, sub_self, abs_zero]
    simpa using hdom
  have hcircle_tail_tendsto : Tendsto (fun δ : ℝ ↦
      C * δ ^ α * (Real.log (δ⁻¹) / (1 - (2 : ℝ) ^ (-α)) +
        Real.log 2 / (1 - (2 : ℝ) ^ (-α)) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hlog_tendsto : Tendsto (fun δ : ℝ ↦ δ ^ α * Real.log (δ⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun δ : ℝ ↦ δ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
      have hpow : Tendsto (fun t : ℝ ↦ Real.log t / t ^ α) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop hαpos).tendsto_div_nhds_zero
      refine (hpow.comp ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp only [Function.comp_apply, Real.inv_rpow hδ.le, div_inv_eq_mul, mul_comm]
    have hrpow0 : Tendsto (fun δ : ℝ ↦ δ ^ α) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hαpos.ne'] using
        (Real.continuousAt_rpow_const 0 α (Or.inr hαpos.le)).tendsto.mono_left nhdsWithin_le_nhds
    have hcomb : Tendsto (fun δ : ℝ ↦
        C * (1 - (2 : ℝ) ^ (-α))⁻¹ * (δ ^ α * Real.log (δ⁻¹)) +
        C * (Real.log 2 / (1 - (2 : ℝ) ^ (-α)) ^ 2) * (δ ^ α)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hlog_tendsto.const_mul (C * (1 - (2 : ℝ) ^ (-α))⁻¹)).add
        (hrpow0.const_mul (C * (Real.log 2 / (1 - (2 : ℝ) ^ (-α)) ^ 2)))
    refine hcomb.congr' (Eventually.of_forall fun δ ↦ by ring)
  rw [log_mahlerMeasure_eq_integral_evalTorus hf, Metric.tendsto_atTop]
  intro ε hε
  have hev_ioo : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioo 0 (1 / 2 : ℝ) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  have hev_δ : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      δ ∈ Set.Ioo 0 (1 / 2 : ℝ) ∧
      (∫ ϑ : UnitAddTorus (Fin d),
        |Real.log (max ‖evalTorus f ϑ‖ δ) - Real.log ‖evalTorus f ϑ‖|) < ε / 3 ∧
      C * δ ^ α * (Real.log (δ⁻¹) / (1 - (2 : ℝ) ^ (-α)) +
        Real.log 2 / (1 - (2 : ℝ) ^ (-α)) ^ 2) < ε / 3 :=
    hev_ioo.and <| (htorus_tail.eventually (gt_mem_nhds (by linarith))).and
      (hcircle_tail_tendsto.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨δ, ⟨hδ0, hδhalf⟩, htorus_lt, hcircle_lt⟩ := hev_δ.exists
  let hδ : C(UnitAddTorus (Fin d), ℝ) :=
    ⟨fun ϑ ↦ Real.log (max ‖evalTorus f ϑ‖ δ),
      Continuous.log ((continuous_evalTorus f).norm.max continuous_const) fun ϑ ↦
        (lt_of_lt_of_le hδ0 (le_max_right _ _)).ne'⟩
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
    (tendsto_integral_kronecker_of_continuous d hδ)) (ε / 3) (by linarith)
  refine ⟨max N₀ (D + 1), fun M hM ↦ ?_⟩
  have hMD : D < M := by omega
  have hMN₀ : N₀ ≤ M := le_trans (le_max_left _ _) hM
  rw [log_mahlerMeasure_kroneckerPoly_eq_integral hsupp M]
  have hint_M : Integrable (fun θ : UnitAddCircle ↦
      Real.log ‖evalTorus f (kroneckerTorusMap d M θ)‖) volume := by
    set p : Polynomial ℂ := (kroneckerPoly d f M).map (Int.castRingHom ℂ)
    simp_rw [show ∀ θ : UnitAddCircle,
      Real.log ‖evalTorus f (kroneckerTorusMap d M θ)‖ = Real.log ‖p.eval (fourier 1 θ)‖ from
      fun θ ↦ by rw [← eval_kroneckerPoly_eq_evalTorus hsupp M θ]]
    refine ⟨(Real.measurable_log.comp
      (p.continuous.comp (fourier 1).continuous).norm.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, ← UnitAddCircle.lintegral_preimage 0, zero_add]
    have hint := p.intervalIntegrable_mahlerMeasure.comp_mul_left (c := 2 * Real.pi)
      eNorm_ne_top eNorm_ne_top
    simp only [zero_div, div_self Real.two_pi_pos.ne',
      intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
    have hconv : ∀ x : ℝ,
        fourier 1 (x : UnitAddCircle) = circleMap 0 1 (2 * Real.pi * x) := fun x ↦ by
      rw [fourier_coe_apply, circleMap]
      simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one, zero_add, one_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 1; ring_nf
    exact lt_of_eq_of_lt (lintegral_congr fun x ↦ by simp only [hconv]) hint.2
  have hae_M_ne : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      evalTorus f (kroneckerTorusMap d M θ) ≠ 0 := by
    have hnull := volume_eq_zero_of_sublevel_pow hαpos (hsub_M M hMD)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ
    exact norm_ne_zero_iff.mp hθ
  have h1 : dist (∫ θ : UnitAddCircle, Real.log ‖evalTorus f (kroneckerTorusMap d M θ)‖)
      (∫ θ : UnitAddCircle, hδ (kroneckerTorusMap d M θ)) < ε / 3 := by
    have hint_hδM : Integrable (fun θ : UnitAddCircle ↦ hδ (kroneckerTorusMap d M θ)) volume :=
      (hδ.continuous.comp (continuous_kroneckerTorusMap d M)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [dist_comm, dist_eq_norm, ← integral_sub hint_hδM hint_M]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    simp_rw [Real.norm_eq_abs]
    have hint_diff : Integrable (fun θ : UnitAddCircle ↦
        |hδ (kroneckerTorusMap d M θ) - Real.log ‖evalTorus f (kroneckerTorusMap d M θ)‖|) volume :=
      (hint_hδM.sub hint_M).norm
    have hle_lint : ENNReal.ofReal (∫ θ : UnitAddCircle,
        |hδ (kroneckerTorusMap d M θ) - Real.log ‖evalTorus f (kroneckerTorusMap d M θ)‖|) ≤
        ∫⁻ θ in {θ : UnitAddCircle | ‖evalTorus f (kroneckerTorusMap d M θ)‖ < δ},
          ENNReal.ofReal |Real.log ‖evalTorus f (kroneckerTorusMap d M θ)‖| := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_diff (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      have hmeas_S : MeasurableSet
          {θ : UnitAddCircle | ‖evalTorus f (kroneckerTorusMap d M θ)‖ < δ} :=
        (isOpen_lt ((continuous_evalTorus f).comp (continuous_kroneckerTorusMap d M)).norm
          continuous_const).measurableSet
      rw [← lintegral_indicator hmeas_S]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_M_ne] with θ hθ
      have hpos : 0 < ‖evalTorus f (kroneckerTorusMap d M θ)‖ := norm_pos_iff.mpr hθ
      by_cases hlt : ‖evalTorus f (kroneckerTorusMap d M θ)‖ < δ
      · have hmem : θ ∈ {θ : UnitAddCircle | ‖evalTorus f (kroneckerTorusMap d M θ)‖ < δ} := hlt
        simp only [Set.indicator_of_mem hmem, hδ, ContinuousMap.coe_mk]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [max_eq_right hlt.le, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hpos hlt.le))]
        have hlog_neg : Real.log ‖evalTorus f (kroneckerTorusMap d M θ)‖ < 0 :=
          Real.log_neg hpos (hlt.trans (by linarith))
        have hlogδ_neg : Real.log δ < 0 := Real.log_neg hδ0 (by linarith)
        rw [abs_of_neg hlog_neg]; linarith
      · push Not at hlt
        simp only [hδ, ContinuousMap.coe_mk, max_eq_left hlt, sub_self, abs_zero,
          ENNReal.ofReal_zero, zero_le]
    have htail_bd := setLIntegral_abs_log_le_of_sublevel_pow
      ((continuous_evalTorus f).comp (continuous_kroneckerTorusMap d M)).norm.measurable
      (fun _ ↦ norm_nonneg _) hCpos.le hαpos (hsub_M M hMD) hδ0 hδhalf.le
    have hnonneg : 0 ≤ C * δ ^ α * (Real.log (δ⁻¹) / (1 - (2 : ℝ) ^ (-α)) +
        Real.log 2 / (1 - (2 : ℝ) ^ (-α)) ^ 2) := by
      have h1' : 0 ≤ Real.log (δ⁻¹) := Real.log_nonneg ((one_le_inv₀ hδ0).mpr (by linarith))
      have h2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h3' : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hαpos))
      positivity
    exact ((ENNReal.ofReal_le_ofReal_iff hnonneg).mp (hle_lint.trans htail_bd)).trans_lt hcircle_lt
  have h2 : dist (∫ θ : UnitAddCircle, hδ (kroneckerTorusMap d M θ))
      (∫ ϑ : UnitAddTorus (Fin d), hδ ϑ) < ε / 3 := hN₀ M hMN₀
  have h3 : dist (∫ ϑ : UnitAddTorus (Fin d), hδ ϑ)
      (∫ ϑ : UnitAddTorus (Fin d), Real.log ‖evalTorus f ϑ‖) < ε / 3 := by
    have hhδ0 : Integrable (fun ϑ : UnitAddTorus (Fin d) ↦ hδ ϑ) volume :=
      hδ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [dist_eq_norm, ← integral_sub hhδ0 hint_torus]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    simpa [hδ, Real.norm_eq_abs] using htorus_lt
  linarith [dist_triangle (∫ θ : UnitAddCircle, Real.log ‖evalTorus f (kroneckerTorusMap d M θ)‖)
    (∫ θ : UnitAddCircle, hδ (kroneckerTorusMap d M θ))
    (∫ ϑ : UnitAddTorus (Fin d), Real.log ‖evalTorus f ϑ‖),
    dist_triangle (∫ θ : UnitAddCircle, hδ (kroneckerTorusMap d M θ))
    (∫ ϑ : UnitAddTorus (Fin d), hδ ϑ)
    (∫ ϑ : UnitAddTorus (Fin d), Real.log ‖evalTorus f ϑ‖)]

end LawtonTheorem

end PaperLib.Dynamics.TopologicalEntropy
