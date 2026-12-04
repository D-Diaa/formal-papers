module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import PaperLib.Probability.StochasticDifferentialEquation.Milstein

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import PaperLib.Probability.StochasticDifferentialEquation.MilsteinIntegrability
import PaperLib.Probability.StochasticDifferentialEquation.MilsteinRepresentation
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Residual Error Decomposition for the Milstein Scheme

Constructs the canonical Itô-integral residual process $\Psi$ for the one-dimensional Milstein
scheme (`PaperLib.ProbabilityTheory.milsteinGrid`) against an autonomous $C_b^2(\mathbb{R})$
Brownian Itô SDE solution (`ProbabilityTheory.IsBrownianItoProcess`), and bounds both the
almost-sure discrete Gronwall recursion and the $L^2 / L^4$ product-measure moments of $\Psi$ and
its quadratic variation under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.exists_milsteinGrid_error_residual`
-/

public section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W Y : ℝ≥0 → Ω → ℝ} {Y₀ : Ω → ℝ}

private lemma brownianIntegrable_sub {H K : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (hK : BrownianIntegrable ℱ P K) : BrownianIntegrable ℱ P (H - K) := by
  convert hH.add (hK.const_mul (-1)) using 1
  ext t ω; simp [sub_eq_add_neg]

private lemma isStronglyPredictable_ite_Ioc_mul {s t : ℝ≥0} {a : Ω → ℝ}
    (ha : StronglyMeasurable[ℱ s] a) {Z : ℝ≥0 → Ω → ℝ} (hZ : IsStronglyPredictable ℱ Z) :
    IsStronglyPredictable ℱ (fun u ω ↦ if u ∈ Ioc s t then a ω * Z u ω else 0) := by
  let τ' : ℕ → ℝ≥0 := fun j ↦ if j = 0 then s else t
  have heq : (fun u ω ↦ if u ∈ Ioc s t then a ω * Z u ω else 0) =
      simpleHolding τ' 1 (fun _ ↦ a) * Z := by
    ext u ω; rw [Pi.mul_apply, Pi.mul_apply, simpleHolding_def, Finset.sum_range_one]
    have hI : Ioc (τ' 0) (τ' (0 + 1)) = Ioc s t := by simp [τ']
    rw [hI]; split_ifs with hu <;> simp [indicator_of_mem, indicator_of_notMem, hu]
  rw [heq]
  exact (isStronglyPredictable_simpleHolding fun j hj ↦ by
    obtain rfl := Nat.lt_one_iff.mp hj; simpa [τ'] using ha).mul hZ

private lemma abs_sub_le_of_deriv_le {f : ℝ → ℝ} {L : ℝ} (hf : Differentiable ℝ f)
    (hL : 0 ≤ L) (hd : ∀ x, |deriv f x| ≤ L) (x y : ℝ) : |f x - f y| ≤ L * |x - y| := by
  let Lnn : ℝ≥0 := ⟨L, hL⟩
  have hlip : LipschitzWith Lnn f := lipschitzWith_of_nnNorm_deriv_le hf fun z ↦
    Subtype.coe_le_coe.mp (by simpa [Lnn, coe_nnNorm, Real.norm_eq_abs] using hd z)
  have hdist := hlip.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at hdist
  exact hdist

private lemma abs_mul_deriv_sub_le {b : ℝ → ℝ} {M : ℝ} (hb : ContDiff ℝ 2 b) (hM : 0 ≤ M)
    (hb0 : ∀ x, |b x| ≤ M) (hb1 : ∀ x, |deriv b x| ≤ M) (hb2 : ∀ x, |deriv (deriv b) x| ≤ M)
    (x y : ℝ) : |b x * deriv b x - b y * deriv b y| ≤ 2 * M ^ 2 * |x - y| := by
  have hd1 := abs_sub_le_of_deriv_le (hb.differentiable (by norm_num)) hM hb1 x y
  have hd2 := abs_sub_le_of_deriv_le ((hb.deriv' (n := 1)).differentiable one_ne_zero) hM hb2 x y
  calc |b x * deriv b x - b y * deriv b y|
      = |(b x - b y) * deriv b x + b y * (deriv b x - deriv b y)| := by ring_nf
    _ ≤ |b x - b y| * |deriv b x| + |b y| * |deriv b x - deriv b y| := by
      simpa only [abs_mul] using
        abs_add_le ((b x - b y) * deriv b x) (b y * (deriv b x - deriv b y))
    _ ≤ (M * |x - y|) * M + M * (M * |x - y|) :=
      add_le_add (mul_le_mul hd1 (hb1 x) (abs_nonneg _) (mul_nonneg hM (abs_nonneg _)))
        (mul_le_mul (hb0 y) hd2 (abs_nonneg _) hM)
    _ = 2 * M ^ 2 * |x - y| := by ring

private lemma sq_sum_five_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d),
    sq_nonneg (c - e), sq_nonneg (d - e)]

private lemma pow_four_sum_five_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 4 ≤ 125 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + e ^ 4) := by
  have h1 := pow_le_pow_left₀ (sq_nonneg _) (sq_sum_five_le a b c d e) 2
  have h2 := sq_sum_five_le (a ^ 2) (b ^ 2) (c ^ 2) (d ^ 2) (e ^ 2)
  linarith [show ((a + b + c + d + e) ^ 2) ^ 2 = (a + b + c + d + e) ^ 4 by ring,
    show (5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2)) ^ 2 =
      25 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) ^ 2 by ring,
    show (a ^ 2) ^ 2 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2 + (d ^ 2) ^ 2 + (e ^ 2) ^ 2 =
      a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + e ^ 4 by ring]

private lemma itoGen_abs_le {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg1 : ∀ x, |deriv g x| ≤ M)
    (hg2 : ∀ x, |deriv (deriv g) x| ≤ M) {u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) (x : ℝ) :
    |deriv g x * u + (1 / 2 : ℝ) * deriv (deriv g) x * v ^ 2| ≤ M ^ 2 * (1 + M) := by
  have h1 : |deriv g x * u| ≤ M ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul (hg1 x) hu (abs_nonneg _) hM
  have hv2 : v ^ 2 ≤ M ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) hv 2
  have h2 : |(1 / 2 : ℝ) * deriv (deriv g) x * v ^ 2| ≤ M ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg v)]
    have := mul_le_mul (hg2 x) hv2 (sq_nonneg v) hM
    nlinarith
  linarith [abs_add_le (deriv g x * u) ((1 / 2 : ℝ) * deriv (deriv g) x * v ^ 2)]

private lemma integrable_pow_four_of_memLp {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ (f ω) ^ 4) P :=
  (hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
    (.of_forall fun _ ↦ by dsimp only; rw [Real.norm_eq_abs, Even.pow_abs (by decide)])

private lemma ofReal_sq_integral_sq_le_lintegral {a b : ℝ≥0} (hab : a ≤ b) {f : ℝ≥0 → ℝ}
    (hf2 : IntegrableOn (fun s ↦ (f s) ^ 2) (Ioc a b) nnvolume) :
    ENNReal.ofReal ((∫ s in Ioc a b, (f s) ^ 2 ∂nnvolume) ^ 2) ≤
      ENNReal.ofReal ((b : ℝ) - a) * ∫⁻ s in Ioc a b, ENNReal.ofReal ((f s) ^ 4) ∂nnvolume := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hL : 0 < (b : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
    let I₂ := ∫ s in Ioc a b, (f s) ^ 2 ∂nnvolume
    have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hI₂_nn with h0 | hpos
    · change ENNReal.ofReal (I₂ ^ 2) ≤ _; rw [← h0]; simp
    · let c := I₂ / ((b : ℝ) - a)
      have hc : 0 < c := div_pos hpos hL
      have hpt (s : ℝ≥0) : ENNReal.ofReal ((f s) ^ 2) ≤
          ENNReal.ofReal (c / 2) + ENNReal.ofReal (1 / (2 * c)) * ENNReal.ofReal ((f s) ^ 4) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show c / 2 + 1 / (2 * c) * (f s) ^ 4 = (c ^ 2 + (f s) ^ 4) / (2 * c) by field_simp,
          le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ((f s) ^ 2 - c)]
      have hlint := (ofReal_integral_eq_lintegral_ofReal hf2
        (.of_forall fun _ ↦ sq_nonneg _)).trans_le (lintegral_mono hpt)
      rw [lintegral_add_left measurable_const, setLIntegral_const, nnvolume_Ioc,
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hab, ← ENNReal.ofReal_mul (by positivity),
        show c / 2 * ((b : ℝ) - a) = I₂ / 2 by dsimp [c]; field_simp,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hlint
      have hsplit : ENNReal.ofReal I₂ = ENNReal.ofReal (I₂ / 2) + ENNReal.ofReal (I₂ / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      rw [hsplit] at hlint
      have hhalf := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hlint
      have hmul := mul_le_mul_right hhalf (ENNReal.ofReal (2 * I₂))
      rw [← ENNReal.ofReal_mul (by positivity), show 2 * I₂ * (I₂ / 2) = I₂ ^ 2 by ring,
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        show 2 * I₂ * (1 / (2 * c)) = (b : ℝ) - a by
          dsimp [c]; have := hpos.ne'; have := hL.ne'; field_simp] at hmul
      exact hmul

private lemma lintegral_Ioc_nsmul_eq (h : ℝ≥0) (m : ℕ) (f : ℝ≥0 → ℝ≥0∞) :
    ∫⁻ s in Ioc 0 (m • h), f s ∂nnvolume =
      ∑ k ∈ Finset.range m, ∫⁻ s in Ioc (k • h) ((k + 1) • h), f s ∂nnvolume := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [← Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ j • h)
      (nsmul_le_nsmul_left zero_le (Nat.le_succ j)),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), ih,
      Finset.sum_range_succ]

private lemma brownian_sub_moments (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0}
    (hst : s ≤ t) :
    (∫ ω, (W t ω - W s ω) ^ 2 ∂P = (t : ℝ) - s) ∧
      (∫ ω, (W t ω - W s ω) ^ 4 ∂P = 3 * ((t : ℝ) - s) ^ 2) := by
  have hl := hW.hasLaw_sub_of_le hst
  have hmean : ∫ x : ℝ, x ∂(gaussianReal 0 (t - s)) = 0 := integral_id_gaussianReal
  have hm1 := centralMoment_id_two_mul_gaussianReal 0 (t - s) 1
  have hm2 := centralMoment_id_two_mul_gaussianReal 0 (t - s) 2
  simp only [centralMoment, id_eq, hmean, NNReal.coe_sub hst] at hm1 hm2
  have h1 : ∫ ω, (W t ω - W s ω) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (t - s)) := by
    rw [← hl.map_eq, integral_map hl.aemeasurable (by fun_prop)]; rfl
  have h2 : ∫ ω, (W t ω - W s ω) ^ 4 ∂P = ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 (t - s)) := by
    rw [← hl.map_eq, integral_map hl.aemeasurable (by fun_prop)]; rfl
  exact ⟨by rw [h1]; simpa using hm1, by rw [h2]; norm_num at hm2; linarith⟩

private lemma brownianIntegrable_of_bdd {H : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hp : IsStronglyPredictable ℱ H) {C : ℝ} (hC : ∀ s ω, |H s ω| ≤ C) :
    BrownianIntegrable ℱ P H :=
  ⟨hp, fun _ ↦ MemLp.of_bound (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable C
    (.of_forall fun q ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hC q.1 q.2)⟩

private lemma itoIntegral_finset_sum_ae {N : ℕ} {Ψ : ℕ → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hΨ : ∀ k < N, BrownianIntegrable ℱ P (Ψ k)) :
    BrownianIntegrable ℱ P (fun s ω ↦ ∑ k ∈ Finset.range N, Ψ k s ω) ∧
      ∀ t : ℝ≥0, hW.itoIntegral (fun s ω ↦ ∑ k ∈ Finset.range N, Ψ k s ω) t =ᵐ[P]
        fun ω ↦ ∑ k ∈ Finset.range N, hW.itoIntegral (Ψ k) t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction N with
  | zero =>
    have h0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
    refine ⟨by simpa using h0, fun t ↦ ?_⟩
    simpa [Pi.zero_def] using (hW.itoIntegral_zero_indist hc).ae_eq_eval t
  | succ m ih =>
    obtain ⟨hbi_m, hae_m⟩ := ih fun k hk ↦ hΨ k (hk.trans (Nat.lt_succ_self m))
    have hbi_last := hΨ m (Nat.lt_succ_self m)
    have hsum_eq : (fun s ω ↦ ∑ k ∈ Finset.range (m + 1), Ψ k s ω) =
        (fun s ω ↦ ∑ k ∈ Finset.range m, Ψ k s ω) + Ψ m := by
      ext s ω; simp [Finset.sum_range_succ]
    refine ⟨hsum_eq ▸ hbi_m.add hbi_last, fun t ↦ ?_⟩
    rw [hsum_eq]
    filter_upwards [(hW.itoIntegral_add_indist hc hbi_m hbi_last).ae_eq_eval t, hae_m t]
      with ω hadd hm
    rw [hadd, Pi.add_apply, Pi.add_apply, hm, Finset.sum_range_succ]

private lemma itoIntegral_eval_of_supp_Ioc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) {a b t : ℝ≥0}
    (hsupp : ∀ s ω, s ∉ Ioc a b → H s ω = 0) :
    (t ≤ a → hW.itoIntegral H t =ᵐ[P] 0) ∧
      (b ≤ t → hW.itoIntegral H t =ᵐ[P] hW.itoIntegral H b) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨fun hta ↦ ?_, fun hbt ↦ ?_⟩
  · filter_upwards [hW.itoIntegral_eq_zero_on_event_ae hc hH t] with ω hω
    exact hω fun s hs ↦ hsupp s ω fun hmem ↦ (hs.2.trans hta).not_gt hmem.1
  · have hite : (fun (s : ℝ≥0) ω ↦
        if (s : WithTop ℝ≥0) ≤ (b : WithTop ℝ≥0) then H s ω else 0) = H := by
      ext s ω; split_ifs with hsb
      · rfl
      · symm; exact hsupp s ω fun hm ↦ hsb (WithTop.coe_le_coe.mpr hm.2)
    have hstop := (hW.itoIntegral_ite_le_indist hc hH (isStoppingTime_const ℱ b)).ae_eq_eval t
    rw [hite] at hstop
    filter_upwards [hstop] with ω hω
    refine hω.trans ?_
    simp only [stoppedProcess, min_eq_right (WithTop.coe_le_coe.mpr hbt)]; rfl

private lemma milstein_Y_inc_moments (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {μ b : ℝ → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    {M : ℝ} (hM : 0 ≤ M) (hμ₀ : ∀ x, |μ x| ≤ M) (hb₀ : ∀ x, |b x| ≤ M)
    {T h : ℝ≥0} (hh_le_T : (h : ℝ) ≤ T) (k : ℕ) (r : ℝ≥0)
    (hkr : k • h ≤ r) (hrk1 : r ≤ (k + 1) • h) :
    let Y' := hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω))
    MemLp (fun ω ↦ Y' r ω - Y' (k • h) ω) 4 P ∧
      (∫ ω, (Y' r ω - Y' (k • h) ω) ^ 2 ∂P ≤ 2 * M ^ 2 * (1 + (T : ℝ)) * (h : ℝ)) ∧
      (∫ ω, (Y' r ω - Y' (k • h) ω) ^ 4 ∂P ≤
        8 * M ^ 4 * ((T : ℝ) ^ 2 + 36) * (h : ℝ) ^ 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Y'
  have hstep_coe : (((k + 1) • h : ℝ≥0) : ℝ) - ((k • h : ℝ≥0) : ℝ) = (h : ℝ) := by
    rw [succ_nsmul, NNReal.coe_add]; ring
  have hr_sub : (r : ℝ) - ((k • h : ℝ≥0) : ℝ) ≤ (h : ℝ) := by
    linarith [NNReal.coe_le_coe.mpr hrk1, hstep_coe]
  have hdr_le (ω : Ω) :
      |(∫ s, μ (Y s ω) ∂(timeMeasure r)) - ∫ s, μ (Y s ω) ∂(timeMeasure (k • h))| ≤
        M * (h : ℝ) := by
    simp only [timeMeasure_def, ← nnvolume_def]
    have hint : IntegrableOn (fun s ↦ μ (Y s ω)) (Ioc 0 r) nnvolume :=
      (integrableOn_const (C := M)
        (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
        (((hY.brownianIntegrable_drift.isStronglyPredictable.mono
          ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hμ₀ _)
    rw [← Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ k • h) hkr,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Ioc_subset_Ioc_right hkr))
        (hint.mono_set (Ioc_subset_Ioc_left zero_le)),
      add_sub_cancel_left, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := M)
      (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) fun _ _ ↦ ?_).trans ?_
    · simpa [Real.norm_eq_abs] using hμ₀ _
    · rw [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hkr]
      exact mul_le_mul_of_nonneg_left hr_sub hM
  obtain ⟨hI_lp4, hdiff2', hdiff4'⟩ := itoIntegral_sub_moments_of_bdd hW hc
    hY.brownianIntegrable_diffusion hkr hM fun _ _ _ ↦ hb₀ _
  have hdiff2 : ∫ ω, (hW.itoIntegral (fun s ω' ↦ b (Y s ω')) r ω -
      hW.itoIntegral (fun s ω' ↦ b (Y s ω')) (k • h) ω) ^ 2 ∂P ≤ M ^ 2 * (h : ℝ) :=
    hdiff2'.trans (mul_le_mul_of_nonneg_left hr_sub (sq_nonneg M))
  have hdiff4 : ∫ ω, (hW.itoIntegral (fun s ω' ↦ b (Y s ω')) r ω -
      hW.itoIntegral (fun s ω' ↦ b (Y s ω')) (k • h) ω) ^ 4 ∂P ≤
      36 * M ^ 4 * (h : ℝ) ^ 2 :=
    hdiff4'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hkr)) hr_sub 2)
      (by positivity))
  have hinc_eq (ω : Ω) : Y' r ω - Y' (k • h) ω =
      ((∫ s, μ (Y s ω) ∂(timeMeasure r)) - ∫ s, μ (Y s ω) ∂(timeMeasure (k • h))) +
        (hW.itoIntegral (fun s ω' ↦ b (Y s ω')) r ω -
          hW.itoIntegral (fun s ω' ↦ b (Y s ω')) (k • h) ω) := by
    dsimp only [Y']; rw [hW.itoProcess_apply, hW.itoProcess_apply]; ring
  have hdr_sm : StronglyMeasurable (fun ω ↦
      (∫ s, μ (Y s ω) ∂(timeMeasure r)) - ∫ s, μ (Y s ω) ∂(timeMeasure (k • h))) := by
    have hc1 (u : ℝ≥0) (ω : Ω) : ∫ s, μ (Y s ω) ∂(timeMeasure u) =
        ∫ s in Ioc 0 u, μ (Y s ω) ∂nnvolume := by rw [timeMeasure_def, ← nnvolume_def]
    simp_rw [hc1]
    exact (((isStronglyPredictable_integral_Ioc
      hY.brownianIntegrable_drift.isStronglyPredictable).stronglyAdapted r).mono (ℱ.le r)).sub
      (((isStronglyPredictable_integral_Ioc
        hY.brownianIntegrable_drift.isStronglyPredictable).stronglyAdapted (k • h)).mono
        (ℱ.le (k • h)))
  have hdr_lp4 : MemLp (fun ω ↦
      (∫ s, μ (Y s ω) ∂(timeMeasure r)) - ∫ s, μ (Y s ω) ∂(timeMeasure (k • h))) 4 P :=
    MemLp.of_bound hdr_sm.aestronglyMeasurable (M * (h : ℝ))
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hdr_le ω)
  have hYr_lp4 : MemLp (fun ω ↦ Y' r ω - Y' (k • h) ω) 4 P :=
    (hdr_lp4.add hI_lp4).ae_eq (.of_forall fun ω ↦ (hinc_eq ω).symm)
  refine ⟨hYr_lp4, ?_, ?_⟩
  · have hpt (ω : Ω) : (Y' r ω - Y' (k • h) ω) ^ 2 ≤ 2 * (M * (h : ℝ)) ^ 2 +
        2 * (hW.itoIntegral (fun s ω' ↦ b (Y s ω')) r ω -
          hW.itoIntegral (fun s ω' ↦ b (Y s ω')) (k • h) ω) ^ 2 := by
      have hd2 : ((∫ s, μ (Y s ω) ∂(timeMeasure r)) -
          ∫ s, μ (Y s ω) ∂(timeMeasure (k • h))) ^ 2 ≤ (M * (h : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdr_le ω) 2
      rw [hinc_eq ω]
      nlinarith [sq_nonneg (((∫ s, μ (Y s ω) ∂(timeMeasure r)) -
        ∫ s, μ (Y s ω) ∂(timeMeasure (k • h))) -
        (hW.itoIntegral (fun s ω' ↦ b (Y s ω')) r ω -
          hW.itoIntegral (fun s ω' ↦ b (Y s ω')) (k • h) ω))]
    have hint_d2 := (hI_lp4.mono_exponent (by norm_num)).integrable_sq
    refine (integral_mono ((hYr_lp4.mono_exponent (by norm_num)).integrable_sq)
      ((integrable_const _).add (hint_d2.const_mul 2)) hpt).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hint_d2.const_mul 2), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have h1 : (M * (h : ℝ)) ^ 2 ≤ M ^ 2 * (T : ℝ) * (h : ℝ) := by
      rw [mul_pow, sq (h : ℝ)]
      have hh2 : (h : ℝ) * (h : ℝ) ≤ (T : ℝ) * (h : ℝ) :=
        mul_le_mul_of_nonneg_right hh_le_T (NNReal.coe_nonneg h)
      exact (mul_le_mul_of_nonneg_left hh2 (sq_nonneg M)).trans_eq (by ring)
    nlinarith [sq_nonneg M, NNReal.coe_nonneg h, NNReal.coe_nonneg T]
  · have hpt (ω : Ω) : (Y' r ω - Y' (k • h) ω) ^ 4 ≤ 8 * (M * (h : ℝ)) ^ 4 +
        8 * (hW.itoIntegral (fun s ω' ↦ b (Y s ω')) r ω -
          hW.itoIntegral (fun s ω' ↦ b (Y s ω')) (k • h) ω) ^ 4 := by
      let a := (∫ s, μ (Y s ω) ∂(timeMeasure r)) - ∫ s, μ (Y s ω) ∂(timeMeasure (k • h))
      let d := hW.itoIntegral (fun s ω' ↦ b (Y s ω')) r ω -
        hW.itoIntegral (fun s ω' ↦ b (Y s ω')) (k • h) ω
      have ha4 : a ^ 4 ≤ (M * (h : ℝ)) ^ 4 := by
        rw [← Even.pow_abs (by decide : Even 4)]
        exact pow_le_pow_left₀ (abs_nonneg a) (hdr_le ω) 4
      have h2 : (a + d) ^ 2 ≤ 2 * (a ^ 2 + d ^ 2) := by nlinarith [sq_nonneg (a - d)]
      have h2' : (a ^ 2 + d ^ 2) ^ 2 ≤ 2 * (a ^ 4 + d ^ 4) := by
        nlinarith [sq_nonneg (a ^ 2 - d ^ 2)]
      have hsq := pow_le_pow_left₀ (sq_nonneg _) h2 2
      rw [hinc_eq ω]; change (a + d) ^ 4 ≤ _
      linarith [show ((a + d) ^ 2) ^ 2 = (a + d) ^ 4 by ring,
        show (2 * (a ^ 2 + d ^ 2)) ^ 2 = 4 * (a ^ 2 + d ^ 2) ^ 2 by ring]
    have hint_d4 := integrable_pow_four_of_memLp hI_lp4
    refine (integral_mono (integrable_pow_four_of_memLp hYr_lp4)
      ((integrable_const _).add (hint_d4.const_mul 8)) hpt).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hint_d4.const_mul 8), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hh2 : (h : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 :=
      pow_le_pow_left₀ (NNReal.coe_nonneg h) hh_le_T 2
    have hMh4 : (M * (h : ℝ)) ^ 4 ≤ M ^ 4 * (T : ℝ) ^ 2 * (h : ℝ) ^ 2 := by
      rw [mul_pow]
      calc M ^ 4 * (h : ℝ) ^ 4 = M ^ 4 * ((h : ℝ) ^ 2 * (h : ℝ) ^ 2) := by ring
        _ ≤ M ^ 4 * ((T : ℝ) ^ 2 * (h : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh2 (sq_nonneg (h : ℝ)))
            (pow_nonneg hM 4)
        _ = M ^ 4 * (T : ℝ) ^ 2 * (h : ℝ) ^ 2 := by ring
    linarith [hMh4, hdiff4]

private lemma milstein_residual_cell_T5_bounds [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {μ b : ℝ → ℝ} (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M) (hμ₀ : ∀ x, |μ x| ≤ M)
    (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M) (hb₂ : ∀ x, |deriv (deriv b) x| ≤ M)
    {T h : ℝ≥0} (hh_le_T : (h : ℝ) ≤ T)
    (hY'_ito : IsItoProcess ℱ W P
      (hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)))
      (fun s ω ↦ μ (hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) s ω))
      (fun s ω ↦ b (hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) s ω)))
    {k : ℕ} {s : ℝ≥0} (hks : k • h ≤ s) (hs2 : s ≤ (k + 1) • h) :
    let Y' := hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω))
    let H_b : ℝ≥0 → Ω → ℝ := fun u ω ↦ deriv b (Y' u ω) * b (Y' u ω)
    have hHb_pred : IsStronglyPredictable ℱ H_b :=
      (((hb.deriv' (n := 1)).continuous.stronglyMeasurable.comp_measurable
        hY'_ito.isStronglyPredictable_X.measurable)).mul hY'_ito.locallyBrownianIntegrable_diff.1
    have hHb_bdd : ∀ u ω, |H_b u ω| ≤ M ^ 2 := fun u ω ↦ by
      dsimp [H_b]; rw [abs_mul, sq]; exact mul_le_mul (hb₁ _) (hb₀ _) (abs_nonneg _) hM
    have hHb_bi : BrownianIntegrable ℱ P H_b := brownianIntegrable_of_bdd (P := P) hHb_pred hHb_bdd
    have h1_bi : BrownianIntegrable ℱ P 1 :=
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
    let J₁ : ℝ≥0 → Ω → ℝ := fun r ω ↦
      (Ioc (k • h) s).indicator (fun _ ↦ H_b (k • h) ω * (1 : ℝ≥0 → Ω → ℝ) r ω) r
    let J₂ : ℝ≥0 → Ω → ℝ :=
      fun r ω ↦ (Ioc (k • h) s).indicator (fun _ ↦ (1 : ℝ) * H_b r ω) r
    let ΔH : ℝ≥0 → Ω → ℝ := J₁ - J₂
    BrownianIntegrable ℱ P J₁ ∧ BrownianIntegrable ℱ P J₂ ∧ BrownianIntegrable ℱ P ΔH ∧
      Integrable (fun ω ↦ (hW.itoIntegral ΔH s ω) ^ 2) P ∧
      (∫ ω, (hW.itoIntegral ΔH s ω) ^ 2 ∂P ≤ 8 * M ^ 6 * (1 + (T : ℝ)) * (h : ℝ) ^ 2) ∧
      Integrable (fun ω ↦ (hW.itoIntegral ΔH s ω) ^ 4) P ∧
      (∫ ω, (hW.itoIntegral ΔH s ω) ^ 4 ∂P ≤
        4608 * M ^ 12 * ((T : ℝ) ^ 2 + 36) * (h : ℝ) ^ 4) := by
  intro Y' H_b hHb_pred hHb_bdd hHb_bi h1_bi J₁ J₂ ΔH
  have hstep_coe (j : ℕ) : (((j + 1) • h : ℝ≥0) : ℝ) - ((j • h : ℝ≥0) : ℝ) = (h : ℝ) := by
    simp; ring
  have hs_sub_le : (s : ℝ) - ((k • h : ℝ≥0) : ℝ) ≤ (h : ℝ) := by
    linarith [NNReal.coe_le_coe.mpr hs2, hstep_coe k]
  have hHb_tk_sm : StronglyMeasurable[ℱ (k • h)] (H_b (k • h)) := hHb_pred.stronglyAdapted (k • h)
  have hJ₁_bi : BrownianIntegrable ℱ P J₁ :=
    brownianIntegrable_indicator_Ioc_mul s hHb_tk_sm (sq_nonneg M) (hHb_bdd (k • h)) h1_bi
  have hJ₂_bi : BrownianIntegrable ℱ P J₂ :=
    brownianIntegrable_indicator_Ioc_mul s stronglyMeasurable_const zero_le_one
      (fun _ ↦ by simp) hHb_bi
  have hΔH_bi : BrownianIntegrable ℱ P ΔH := brownianIntegrable_sub hJ₁_bi hJ₂_bi
  have hΔH_pt (r : ℝ≥0) (ω : Ω) :
      |ΔH r ω| ≤ if r ∈ Ioc (k • h) s then 2 * M ^ 2 * |Y' r ω - Y' (k • h) ω| else 0 := by
    dsimp [ΔH, J₁, J₂]; split_ifs with hr
    · rw [indicator_of_mem hr, indicator_of_mem hr]
      dsimp [H_b]; simp only [mul_one, one_mul]
      rw [show deriv b (Y' (k • h) ω) * b (Y' (k • h) ω) - deriv b (Y' r ω) * b (Y' r ω) =
        -(b (Y' r ω) * deriv b (Y' r ω) - b (Y' (k • h) ω) * deriv b (Y' (k • h) ω)) by ring,
        abs_neg]
      exact abs_mul_deriv_sub_le hb hM hb₀ hb₁ hb₂ (Y' r ω) (Y' (k • h) ω)
    · rw [indicator_of_notMem hr, indicator_of_notMem hr]; simp
  have hΔH_bdd_all (r : ℝ≥0) (ω : Ω) : |ΔH r ω| ≤ 2 * M ^ 2 := by
    dsimp [ΔH, J₁, J₂]; by_cases hr : r ∈ Ioc (k • h) s
    · rw [indicator_of_mem hr, indicator_of_mem hr, mul_one, one_mul]
      linarith [abs_sub (H_b (k • h) ω) (H_b r ω), hHb_bdd (k • h) ω, hHb_bdd r ω]
    · rw [indicator_of_notMem hr, indicator_of_notMem hr]
      simp only [sub_self, abs_zero]; positivity
  have hT₅_2_int : Integrable (fun ω ↦ (hW.itoIntegral ΔH s ω) ^ 2) P :=
    (hW.memLp_itoIntegral hc hΔH_bi s).integrable_sq
  have hT₅_2_le : ∫ ω, (hW.itoIntegral ΔH s ω) ^ 2 ∂P ≤
      8 * M ^ 6 * (1 + (T : ℝ)) * (h : ℝ) ^ 2 := by
    have hint_ΔH2 : Integrable (fun q : ℝ≥0 × Ω ↦ (ΔH q.1 q.2) ^ 2)
        ((timeMeasure s).prod P) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, Function.uncurry_def]
        using (hΔH_bi.memLp s).integrable_sq
    rw [hW.integral_sq_itoIntegral hc hΔH_bi s,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hint_ΔH2.aestronglyMeasurable]
    have hconv_m : ((timeMeasure s).prod P) = (nnvolume.restrict (Ioc 0 s)).prod P := by
      rw [timeMeasure_def, ← nnvolume_def]
    rw [hconv_m,
      lintegral_prod _ (by rw [← hconv_m]; exact hint_ΔH2.aemeasurable.ennreal_ofReal)]
    have hslice (r : ℝ≥0) (_ : r ∈ Ioc 0 s) :
        (∫⁻ ω, ENNReal.ofReal ((ΔH r ω) ^ 2) ∂P) ≤
          if r ∈ Ioc (k • h) s then
            ENNReal.ofReal (8 * M ^ 6 * (1 + (T : ℝ)) * (h : ℝ)) else 0 := by
      split_ifs with hrk
      · obtain ⟨hYr_lp4, hmom2, _⟩ :=
          milstein_Y_inc_moments hW hc hY hM hμ₀ hb₀ hh_le_T k r hrk.1.le (hrk.2.trans hs2)
        have hYr2_int := (hYr_lp4.mono_exponent (by norm_num)).integrable_sq
        refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
          (q := 4 * M ^ 4 * (Y' r ω - Y' (k • h) ω) ^ 2) ?_).trans ?_
        · have hpt := hΔH_pt r ω
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hrk h] at hpt
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hpt 2
          rw [sq_abs, mul_pow, sq_abs] at h1
          linarith [show (2 * M ^ 2) ^ 2 = 4 * M ^ 4 by ring]
        · rw [← ofReal_integral_eq_lintegral_ofReal (hYr2_int.const_mul _)
            (.of_forall fun _ ↦ by positivity), integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [pow_nonneg hM 4])
      · have hz : ∀ ω, ENNReal.ofReal ((ΔH r ω) ^ 2) = 0 := fun ω ↦ by
          have h0 := hΔH_pt r ω; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrk] at h0
          rw [abs_nonpos_iff.mp h0, zero_pow two_ne_zero, ENNReal.ofReal_zero]
        simp [hz]
    have hlint_le := setLIntegral_mono (μ := nnvolume) (s := Ioc 0 s)
      (f := fun r ↦ ∫⁻ ω, ENNReal.ofReal ((ΔH r ω) ^ 2) ∂P)
      (g := fun r ↦ if r ∈ Ioc (k • h) s then
        ENNReal.ofReal (8 * M ^ 6 * (1 + (T : ℝ)) * (h : ℝ)) else 0)
      (measurable_const.ite measurableSet_Ioc measurable_const) hslice
    have hrhs_eq : (∫⁻ r in Ioc 0 s,
        (if r ∈ Ioc (k • h) s then
          ENNReal.ofReal (8 * M ^ 6 * (1 + (T : ℝ)) * (h : ℝ)) else 0) ∂nnvolume) =
        ENNReal.ofReal (8 * M ^ 6 * (1 + (T : ℝ)) * (h : ℝ)) * nnvolume (Ioc (k • h) s) := by
      rw [show (fun r ↦ if r ∈ Ioc (k • h) s then
            ENNReal.ofReal (8 * M ^ 6 * (1 + (T : ℝ)) * (h : ℝ)) else 0) =
          (Ioc (k • h) s).indicator
            (fun _ ↦ ENNReal.ofReal (8 * M ^ 6 * (1 + (T : ℝ)) * (h : ℝ))) by
        ext r; by_cases hr : r ∈ Ioc (k • h) s
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, indicator_of_mem hr]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, indicator_of_notMem hr],
        lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Ioc_subset_Ioc zero_le le_rfl), lintegral_const,
        Measure.restrict_apply_univ]
    rw [hrhs_eq, nnvolume_Ioc, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hks,
      ← ENNReal.ofReal_mul (by positivity)] at hlint_le
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hks)))]
    calc 8 * M ^ 6 * (1 + (T : ℝ)) * (h : ℝ) * ((s : ℝ) - ((k • h : ℝ≥0) : ℝ))
        ≤ 8 * M ^ 6 * (1 + (T : ℝ)) * (h : ℝ) * (h : ℝ) :=
          mul_le_mul_of_nonneg_left hs_sub_le (by positivity)
      _ = 8 * M ^ 6 * (1 + (T : ℝ)) * (h : ℝ) ^ 2 := by ring
  obtain ⟨hΔH_sub4, _, _⟩ := itoIntegral_sub_moments_of_bdd hW hc hΔH_bi
    (zero_le : 0 ≤ s) (by positivity : 0 ≤ 2 * M ^ 2) fun r ω _ ↦ hΔH_bdd_all r ω
  have hT₅_lp4 : MemLp (fun ω ↦ hW.itoIntegral ΔH s ω) 4 P :=
    hΔH_sub4.congr_norm
      (((hW.isStronglyPredictable_itoIntegral hc hΔH_bi).stronglyAdapted s).mono
        (ℱ.le s)).aestronglyMeasurable
      ((hW.itoIntegral_zero_ae_eq hc hΔH_bi).mono fun ω h0 ↦ by
        change ‖hW.itoIntegral ΔH s ω - hW.itoIntegral ΔH 0 ω‖ = ‖hW.itoIntegral ΔH s ω‖
        rw [h0, Pi.zero_apply, sub_zero])
  have hT₅_4_int : Integrable (fun ω ↦ (hW.itoIntegral ΔH s ω) ^ 4) P :=
    integrable_pow_four_of_memLp hT₅_lp4
  have hT₅_4_le : ∫ ω, (hW.itoIntegral ΔH s ω) ^ 4 ∂P ≤
      4608 * M ^ 12 * ((T : ℝ) ^ 2 + 36) * (h : ℝ) ^ 4 := by
    have hQ_pqv := hW.isPredictableQuadVar_itoIntegral hc hΔH_bi
    have hQ2_ΔH : Integrable (fun ω ↦ (itoQuadVar ΔH s ω - itoQuadVar ΔH 0 ω) ^ 2) P := by
      refine (MemLp.of_bound
        ((((hQ_pqv.integrable s).sub (hQ_pqv.integrable 0)).aestronglyMeasurable).pow 2)
        ((4 * M ^ 4 * (s : ℝ)) ^ 2) (.of_forall fun ω ↦ ?_)).integrable le_rfl
      dsimp only [Pi.pow_apply, Pi.sub_apply]
      rw [itoQuadVar_zero_time, sub_zero, Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (itoQuadVar_nonneg _ s ω) ?_ 2
      rw [← Real.norm_of_nonneg (itoQuadVar_nonneg _ s ω), itoQuadVar_apply]
      refine (norm_setIntegral_le_of_norm_le_const (C := 4 * M ^ 4)
        (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) fun r _ ↦ ?_).trans_eq ?_
      · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) (hΔH_bdd_all r ω) 2
        linarith [show (2 * M ^ 2) ^ 2 = 4 * M ^ 4 by ring]
      · rw [Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
    have heq4 : ∫ ω, (hW.itoIntegral ΔH s ω) ^ 4 ∂P =
        ∫ ω, (hW.itoIntegral ΔH s ω - hW.itoIntegral ΔH 0 ω) ^ 4 ∂P :=
      integral_congr_ae ((hW.itoIntegral_zero_ae_eq hc hΔH_bi).mono fun ω h0 ↦ by
        change hW.itoIntegral ΔH s ω ^ 4 = (hW.itoIntegral ΔH s ω - hW.itoIntegral ΔH 0 ω) ^ 4
        rw [h0, Pi.zero_apply, sub_zero])
    rw [heq4]
    refine (hW.integral_pow_four_itoIntegral_sub_le hc hΔH_bi
      (zero_le : 0 ≤ s) hQ2_ΔH).trans ?_
    simp only [itoQuadVar_zero_time, sub_zero] at hQ2_ΔH ⊢
    have hm_ΔH4 : Measurable (fun q : ℝ≥0 × Ω ↦ ENNReal.ofReal ((ΔH q.1 q.2) ^ 4)) :=
      (((hΔH_bi.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable).pow_const
        4).ennreal_ofReal
    have hQ_pt (ω : Ω) : ENNReal.ofReal ((itoQuadVar ΔH s ω) ^ 2) ≤
        ENNReal.ofReal (h : ℝ) *
          ∫⁻ r in Ioc (k • h) s, ENNReal.ofReal ((ΔH r ω) ^ 4) ∂nnvolume := by
      have hint2 : IntegrableOn (fun r ↦ (ΔH r ω) ^ 2) (Ioc 0 s) nnvolume :=
        (integrableOn_const (C := 4 * M ^ 4)
          (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
          ((((hΔH_bi.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable)
          (.of_forall fun r ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            have := pow_le_pow_left₀ (abs_nonneg _) (hΔH_bdd_all r ω) 2
            linarith [show (2 * M ^ 2) ^ 2 = 4 * M ^ 4 by ring])
      have hsupp_0 : itoQuadVar ΔH s ω = ∫ r in Ioc (k • h) s, (ΔH r ω) ^ 2 ∂nnvolume := by
        rw [itoQuadVar_apply, ← Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ k • h) hks,
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hint2.mono_set (Ioc_subset_Ioc_right hks))
            (hint2.mono_set (Ioc_subset_Ioc_left zero_le))]
        have hz : ∫ r in Ioc 0 (k • h), (ΔH r ω) ^ 2 ∂nnvolume = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
            have hnot : r ∉ Ioc (k • h) s := fun hm ↦ hr.2.not_gt hm.1
            have h0 := hΔH_pt r ω; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at h0
            rw [abs_nonpos_iff.mp h0, zero_pow two_ne_zero]
        rw [hz, zero_add]
      rw [hsupp_0]
      refine (ofReal_sq_integral_sq_le_lintegral hks
        (hint2.mono_set (Ioc_subset_Ioc_left zero_le))).trans ?_
      gcongr
    have hQ2_lint : ENNReal.ofReal (∫ ω, (itoQuadVar ΔH s ω) ^ 2 ∂P) ≤
        ENNReal.ofReal (128 * M ^ 12 * ((T : ℝ) ^ 2 + 36) * (h : ℝ) ^ 4) := by
      rw [ofReal_integral_eq_lintegral_ofReal hQ2_ΔH (.of_forall fun _ ↦ sq_nonneg _)]
      refine (lintegral_mono hQ_pt).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hswap : (∫⁻ a, ∫⁻ r in Ioc (k • h) s, ENNReal.ofReal ((ΔH r a) ^ 4) ∂nnvolume ∂P) =
          ∫⁻ r in Ioc (k • h) s, ∫⁻ a, ENNReal.ofReal ((ΔH r a) ^ 4) ∂P ∂nnvolume :=
        lintegral_lintegral_swap (f := fun ω r ↦ ENNReal.ofReal ((ΔH r ω) ^ 4))
          (hm_ΔH4.comp measurable_swap).aemeasurable
      rw [hswap]
      have hslice4 (r : ℝ≥0) (hr : r ∈ Ioc (k • h) s) :
          (∫⁻ ω, ENNReal.ofReal ((ΔH r ω) ^ 4) ∂P) ≤
            ENNReal.ofReal (128 * M ^ 12 * ((T : ℝ) ^ 2 + 36) * (h : ℝ) ^ 2) := by
        obtain ⟨hYr_lp4, _, hmom4⟩ :=
          milstein_Y_inc_moments hW hc hY hM hμ₀ hb₀ hh_le_T k r hr.1.le (hr.2.trans hs2)
        have hYr4_int := integrable_pow_four_of_memLp hYr_lp4
        refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
          (q := 16 * M ^ 8 * (Y' r ω - Y' (k • h) ω) ^ 4) ?_).trans ?_
        · have hpt := hΔH_pt r ω
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h] at hpt
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hpt 4
          rw [Even.pow_abs (by decide : Even 4), mul_pow,
            Even.pow_abs (by decide : Even 4)] at h1
          linarith [show (2 * M ^ 2) ^ 4 = 16 * M ^ 8 by ring]
        · rw [← ofReal_integral_eq_lintegral_ofReal (hYr4_int.const_mul _)
            (.of_forall fun _ ↦ by positivity), integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [pow_nonneg hM 8])
      refine (mul_le_mul_of_nonneg_left (setLIntegral_mono (f := fun r ↦
        ∫⁻ ω, ENNReal.ofReal ((ΔH r ω) ^ 4) ∂P) measurable_const hslice4)
        zero_le).trans ?_
      rw [setLIntegral_const, nnvolume_Ioc, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hks,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (NNReal.coe_nonneg h)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul1 : 128 * M ^ 12 * ((T : ℝ) ^ 2 + 36) * (h : ℝ) ^ 2 *
          ((s : ℝ) - ((k • h : ℝ≥0) : ℝ)) ≤
          128 * M ^ 12 * ((T : ℝ) ^ 2 + 36) * (h : ℝ) ^ 3 :=
        (mul_le_mul_of_nonneg_left hs_sub_le (by positivity)).trans_eq (by ring)
      calc (h : ℝ) * (128 * M ^ 12 * ((T : ℝ) ^ 2 + 36) * (h : ℝ) ^ 2 *
            ((s : ℝ) - ((k • h : ℝ≥0) : ℝ)))
          ≤ (h : ℝ) * (128 * M ^ 12 * ((T : ℝ) ^ 2 + 36) * (h : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hmul1 (NNReal.coe_nonneg h)
        _ = 128 * M ^ 12 * ((T : ℝ) ^ 2 + 36) * (h : ℝ) ^ 4 := by ring
    have hQ2_le :=
      (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mpr hQ2_lint
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (by positivity)] at hQ2_le
    linarith
  exact ⟨hJ₁_bi, hJ₂_bi, hΔH_bi, hT₅_2_int, hT₅_2_le, hT₅_4_int, hT₅_4_le⟩

private lemma milstein_residual_cell_lint (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {μ b : ℝ → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M)
    (hμ₀ : ∀ x, |μ x| ≤ M) (hμ₁ : ∀ x, |deriv μ x| ≤ M)
    (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M) (hb₂ : ∀ x, |deriv (deriv b) x| ≤ M)
    {T h : ℝ≥0} {N : ℕ} (hh_le_T : (h : ℝ) ≤ T)
    (hind : Y ≡ᵐ[P] hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)))
    (hY'_ito : IsItoProcess ℱ W P
      (hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)))
      (fun s ω ↦ μ (hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) s ω))
      (fun s ω ↦ b (hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) s ω)))
    {k : ℕ} (hk : k < N) {s : ℝ≥0} (hs : s ∈ Ioc (k • h) ((k + 1) • h)) :
    let τ : ℕ → ℝ≥0 := fun k ↦ k • h
    let Y' := hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω))
    let Ym := milsteinGrid μ b (deriv b) τ W Y₀
    let e : ℕ → Ω → ℝ := fun n ω ↦ Ym n ω - Y' (τ n) ω
    let H_μ : ℝ≥0 → Ω → ℝ := fun u ω ↦ deriv μ (Y' u ω) * b (Y' u ω)
    let Ψk : ℝ≥0 → Ω → ℝ :=
      (fun s ω ↦ if s ∈ Ioc (τ k) (τ (k + 1)) then
        b (Ym k ω) + b (Ym k ω) * deriv b (Ym k ω) *
          (hW.itoIntegral 1 s ω - hW.itoIntegral 1 (τ k) ω) else 0) -
      (fun s ω ↦ (Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ (1 : ℝ) * b (Y' s ω)) s) -
      fun s ω ↦ (if s ∈ Ioc (τ k) (τ (k + 1)) then (τ (k + 1) : ℝ) - (s : ℝ) else 0) * H_μ s ω
    (∫⁻ ω, ENNReal.ofReal ((Ψk s ω) ^ 2) ∂P ≤
      ENNReal.ofReal (5 * (M ^ 2 + 4 * M ^ 4 * (T : ℝ)) * (∫ ω, (e k ω) ^ 2 ∂P) +
        5 * (M ^ 4 * (1 + M) ^ 2 + M ^ 4 + 8 * M ^ 6 * (1 + (T : ℝ))) * (h : ℝ) ^ 2)) ∧
    (∫⁻ ω, ENNReal.ofReal ((Ψk s ω) ^ 4) ∂P ≤
      ENNReal.ofReal (125 * (M ^ 4 + 48 * M ^ 8 * (T : ℝ) ^ 2) * (∫ ω, (e k ω) ^ 4 ∂P) +
        125 * (M ^ 8 * (1 + M) ^ 4 + M ^ 8 + 4608 * M ^ 12 * ((T : ℝ) ^ 2 + 36)) *
          (h : ℝ) ^ 4)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro τ Y' Ym e H_μ Ψk
  have hτ_mono : MonotoneOn τ (Iic N) := fun _ _ _ _ hij ↦ nsmul_le_nsmul_left zero_le hij
  have hstep_coe (j : ℕ) : (τ (j + 1) : ℝ) - τ j = (h : ℝ) := by
    dsimp [τ]; simp; ring
  have hks : τ k ≤ s := hs.1.le
  have hs_sub_le : (s : ℝ) - τ k ≤ (h : ℝ) := by
    linarith [NNReal.coe_le_coe.mpr hs.2, hstep_coe k]
  let H_b : ℝ≥0 → Ω → ℝ := fun u ω ↦ deriv b (Y' u ω) * b (Y' u ω)
  have hHμ_bdd (u : ℝ≥0) (ω : Ω) : |H_μ u ω| ≤ M ^ 2 := by
    dsimp [H_μ]; rw [abs_mul, sq]; exact mul_le_mul (hμ₁ _) (hb₀ _) (abs_nonneg _) hM
  have hHb_pred : IsStronglyPredictable ℱ H_b :=
    (((hb.deriv' (n := 1)).continuous.stronglyMeasurable.comp_measurable
      hY'_ito.isStronglyPredictable_X.measurable)).mul hY'_ito.locallyBrownianIntegrable_diff.1
  have hHb_bdd (u : ℝ≥0) (ω : Ω) : |H_b u ω| ≤ M ^ 2 := by
    dsimp [H_b]; rw [abs_mul, sq]; exact mul_le_mul (hb₁ _) (hb₀ _) (abs_nonneg _) hM
  have hHb_bi := brownianIntegrable_of_bdd (P := P) hHb_pred hHb_bdd
  let L_b : ℝ≥0 → Ω → ℝ := fun u ω ↦
    deriv b (Y' u ω) * μ (Y' u ω) + (1 / 2 : ℝ) * deriv (deriv b) (Y' u ω) * (b (Y' u ω)) ^ 2
  have hLb_bdd (u : ℝ≥0) (ω : Ω) : |L_b u ω| ≤ M ^ 2 * (1 + M) :=
    itoGen_abs_le hM hb₁ hb₂ (hμ₀ _) (hb₀ _) (Y' u ω)
  have hito_b := hY'_ito.comp_contDiff hb
  have hb_ae := hito_b.eq_indist.and (hW.localItoIntegral_eq_itoIntegral_indist hc hHb_bi)
  have hHb_tk_sm : StronglyMeasurable[ℱ (τ k)] (H_b (τ k)) := hHb_pred.stronglyAdapted (τ k)
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  let J₁ : ℝ≥0 → Ω → ℝ :=
    fun r ω ↦ (Ioc (τ k) s).indicator (fun _ ↦ H_b (τ k) ω * (1 : ℝ≥0 → Ω → ℝ) r ω) r
  let J₂ : ℝ≥0 → Ω → ℝ :=
    fun r ω ↦ (Ioc (τ k) s).indicator (fun _ ↦ (1 : ℝ) * H_b r ω) r
  let ΔH : ℝ≥0 → Ω → ℝ := J₁ - J₂
  obtain ⟨hJ₁_bi, hJ₂_bi, _, hT₅_2_int, hT₅_2_le, hT₅_4_int, hT₅_4_le⟩ :=
    milstein_residual_cell_T5_bounds hW hc hY hb hM hμ₀ hb₀ hb₁ hb₂ hh_le_T hY'_ito hks hs.2
  have hJ₁_ae := hW.itoIntegral_indicator_Ioc_mul_ae_eq hc hks le_rfl hHb_tk_sm
    (sq_nonneg M) (hHb_bdd (τ k)) h1_bi
  have hJ₂_ae := hW.itoIntegral_indicator_Ioc_mul_ae_eq hc hks le_rfl
    (a := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const zero_le_one (fun _ ↦ by simp) hHb_bi
  let T₁ : Ω → ℝ := fun ω ↦ b (Ym k ω) - b (Y' (τ k) ω)
  let T₂ : Ω → ℝ := fun ω ↦
    (b (Ym k ω) * deriv b (Ym k ω) - b (Y' (τ k) ω) * deriv b (Y' (τ k) ω)) *
      (W s ω - W (τ k) ω)
  let T₃ : Ω → ℝ := fun ω ↦ -∫ u in Ioc (τ k) s, L_b u ω ∂nnvolume
  let T₄ : Ω → ℝ := fun ω ↦ -(((τ (k + 1) : ℝ) - s) * H_μ s ω)
  let T₅ : Ω → ℝ := fun ω ↦ hW.itoIntegral ΔH s ω
  have hΨk_decomp : ∀ᵐ ω ∂P, Ψk s ω = T₁ ω + T₂ ω + T₃ ω + T₄ ω + T₅ ω := by
    filter_upwards [hb_ae, hito_b.ae_integrableOn_drift, hW.itoIntegral_one_indist hc,
      hJ₁_ae, hJ₂_ae, (hW.itoIntegral_sub_indist hc hJ₁_bi hJ₂_bi).ae_eq_eval s]
      with ω ⟨hb_eq, hb_loc⟩ hLb_int h1ω hj1 hj2 hsub_j
    have hbs : b (Y' s ω) = b (Y' (τ k) ω) + (∫ u in Ioc (τ k) s, L_b u ω ∂nnvolume) +
        (hW.itoIntegral H_b s ω - hW.itoIntegral H_b (τ k) ω) := by
      have hs1 := hb_eq s; have hs0 := hb_eq (τ k)
      rw [hb_loc s] at hs1; rw [hb_loc (τ k)] at hs0
      have hunion : ∫ u in Ioc 0 s, L_b u ω ∂nnvolume =
          (∫ u in Ioc 0 (τ k), L_b u ω ∂nnvolume) +
            ∫ u in Ioc (τ k) s, L_b u ω ∂nnvolume := by
        rw [← Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ τ k) hks,
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            ((hLb_int s).mono_set (Ioc_subset_Ioc_right hks))
            ((hLb_int s).mono_set (Ioc_subset_Ioc_left zero_le))]
      dsimp [L_b, H_b] at hs1 hs0 hunion ⊢; linarith
    have hT₅_eq : T₅ ω = b (Y' (τ k) ω) * deriv b (Y' (τ k) ω) * (W s ω - W (τ k) ω) -
        (hW.itoIntegral H_b s ω - hW.itoIntegral H_b (τ k) ω) := by
      dsimp only [T₅, ΔH]
      rw [hsub_j, Pi.sub_apply, Pi.sub_apply]
      rw [hj1, hj2, h1ω s, h1ω (τ k), one_mul]
      dsimp [H_b]; ring
    have hW's : hW.itoIntegral 1 s ω - hW.itoIntegral 1 (τ k) ω = W s ω - W (τ k) ω := by
      rw [h1ω s, h1ω (τ k)]
    dsimp only [Ψk, Pi.sub_apply, T₁, T₂, T₃, T₄]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, indicator_of_mem hs,
      ite_eq_left_iff.mpr fun h ↦ absurd hs h, hW's, hbs, hT₅_eq]; ring
  have hek_lp4 : MemLp (e k) 4 P :=
    (memLp_four_milsteinGrid_sub hW hc hY hμ hb hM hμ₀ hb₀ hb₁ h k).ae_eq
      (hind.mono fun ω hω ↦ by dsimp [e, Ym, τ]; rw [hω (k • h)])
  have hek2_int : Integrable (fun ω ↦ (e k ω) ^ 2) P :=
    (hek_lp4.mono_exponent (by norm_num)).integrable_sq
  have hek4_int : Integrable (fun ω ↦ (e k ω) ^ 4) P := integrable_pow_four_of_memLp hek_lp4
  have hYm_sm := stronglyMeasurable_milsteinGrid hμ.continuous.measurable
    hb.continuous.measurable (hb.deriv' (n := 1)).continuous.measurable hτ_mono hW.adapted
    hY.stronglyMeasurable_init hk.le
  have hT₁_abs (ω : Ω) : |T₁ ω| ≤ M * |e k ω| :=
    abs_sub_le_of_deriv_le (hb.differentiable (by norm_num)) hM hb₁ (Ym k ω) (Y' (τ k) ω)
  let Dk : Ω → ℝ := fun ω ↦
    b (Ym k ω) * deriv b (Ym k ω) - b (Y' (τ k) ω) * deriv b (Y' (τ k) ω)
  have hDk_sm : StronglyMeasurable[ℱ (τ k)] Dk :=
    (((hb.continuous.stronglyMeasurable.comp_measurable hYm_sm.measurable).mul
      ((hb.deriv' (n := 1)).continuous.stronglyMeasurable.comp_measurable
        hYm_sm.measurable)).sub
      ((hb.continuous.stronglyMeasurable.comp_measurable
        (hY'_ito.stronglyAdapted_X (τ k)).measurable).mul
        ((hb.deriv' (n := 1)).continuous.stronglyMeasurable.comp_measurable
          (hY'_ito.stronglyAdapted_X (τ k)).measurable)))
  have hDk_abs (ω : Ω) : |Dk ω| ≤ 2 * M ^ 2 * |e k ω| :=
    abs_mul_deriv_sub_le hb hM hb₀ hb₁ hb₂ (Ym k ω) (Y' (τ k) ω)
  obtain ⟨hW2_eq, hW4_eq⟩ := brownian_sub_moments hW hks
  have hΔWs_lp4 : MemLp (W s - W (τ k)) 4 P :=
    (hW.hasLaw_sub_of_le hks).memLp (memLp_id_gaussianReal' 4 (by norm_num))
  have hind_Dk := indepFun_past_sub hW hks hDk_sm
  have hDk2_le_pt (ω : Ω) : (Dk ω) ^ 2 ≤ 4 * M ^ 4 * (e k ω) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hDk_abs ω) 2
    rw [sq_abs, mul_pow, sq_abs] at h1
    linarith [show (2 * M ^ 2) ^ 2 = 4 * M ^ 4 by ring]
  have hDk4_le_pt (ω : Ω) : (Dk ω) ^ 4 ≤ 16 * M ^ 8 * (e k ω) ^ 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hDk_abs ω) 4
    rw [Even.pow_abs (by decide : Even 4), mul_pow,
      Even.pow_abs (by decide : Even 4)] at h1
    linarith [show (2 * M ^ 2) ^ 4 = 16 * M ^ 8 by ring]
  have hDk2_int : Integrable (fun ω ↦ (Dk ω) ^ 2) P :=
    (hek2_int.const_mul (4 * M ^ 4)).mono' ((hDk_sm.mono (ℱ.le _)).pow 2).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hDk2_le_pt ω)
  have hDk4_int : Integrable (fun ω ↦ (Dk ω) ^ 4) P :=
    (hek4_int.const_mul (16 * M ^ 8)).mono' ((hDk_sm.mono (ℱ.le _)).pow 4).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hDk4_le_pt ω)
  have hW2_int : Integrable (fun ω ↦ (W s ω - W (τ k) ω) ^ 2) P :=
    (hΔWs_lp4.mono_exponent (by norm_num)).integrable_sq
  have hW4_int : Integrable (fun ω ↦ (W s ω - W (τ k) ω) ^ 4) P :=
    (integrable_pow_four_of_memLp hΔWs_lp4).congr (.of_forall fun _ ↦ rfl)
  have hT₂_2_int : Integrable (fun ω ↦ (T₂ ω) ^ 2) P :=
    ((hind_Dk.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
      hDk2_int hW2_int).congr (.of_forall fun ω ↦ by dsimp [T₂]; ring)
  have hT₂_2_le : ∫ ω, (T₂ ω) ^ 2 ∂P ≤ 4 * M ^ 4 * (T : ℝ) * ∫ ω, (e k ω) ^ 2 ∂P := by
    have hfac : ∫ ω, (T₂ ω) ^ 2 ∂P =
        (∫ ω, (Dk ω) ^ 2 ∂P) * ∫ ω, (W s ω - W (τ k) ω) ^ 2 ∂P := by
      rw [show (fun ω ↦ (T₂ ω) ^ 2) = fun ω ↦ (Dk ω) ^ 2 * (W s ω - W (τ k) ω) ^ 2 by
        ext ω; dsimp [T₂]; ring]
      exact (hind_Dk.comp (measurable_id.pow_const 2)
        (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
        hDk2_int.aestronglyMeasurable hW2_int.aestronglyMeasurable
    have hDk2_le : ∫ ω, (Dk ω) ^ 2 ∂P ≤ 4 * M ^ 4 * ∫ ω, (e k ω) ^ 2 ∂P := by
      rw [← integral_const_mul]
      exact integral_mono hDk2_int (hek2_int.const_mul _) hDk2_le_pt
    rw [hfac, hW2_eq]
    calc (∫ ω, (Dk ω) ^ 2 ∂P) * ((s : ℝ) - τ k)
        ≤ (4 * M ^ 4 * ∫ ω, (e k ω) ^ 2 ∂P) * T :=
          mul_le_mul hDk2_le (hs_sub_le.trans hh_le_T)
            (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hks))
            (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
      _ = 4 * M ^ 4 * (T : ℝ) * ∫ ω, (e k ω) ^ 2 ∂P := by ring
  have hT₂_4_int : Integrable (fun ω ↦ (T₂ ω) ^ 4) P :=
    ((hind_Dk.comp (measurable_id.pow_const 4) (measurable_id.pow_const 4)).integrable_mul
      hDk4_int hW4_int).congr (.of_forall fun ω ↦ by dsimp [T₂]; ring)
  have hT₂_4_le : ∫ ω, (T₂ ω) ^ 4 ∂P ≤ 48 * M ^ 8 * (T : ℝ) ^ 2 * ∫ ω, (e k ω) ^ 4 ∂P := by
    have hfac : ∫ ω, (T₂ ω) ^ 4 ∂P =
        (∫ ω, (Dk ω) ^ 4 ∂P) * ∫ ω, (W s ω - W (τ k) ω) ^ 4 ∂P := by
      rw [show (fun ω ↦ (T₂ ω) ^ 4) = fun ω ↦ (Dk ω) ^ 4 * (W s ω - W (τ k) ω) ^ 4 by
        ext ω; dsimp [T₂]; ring]
      exact (hind_Dk.comp (measurable_id.pow_const 4)
        (measurable_id.pow_const 4)).integral_fun_mul_eq_mul_integral
        hDk4_int.aestronglyMeasurable hW4_int.aestronglyMeasurable
    have hDk4_le : ∫ ω, (Dk ω) ^ 4 ∂P ≤ 16 * M ^ 8 * ∫ ω, (e k ω) ^ 4 ∂P := by
      rw [← integral_const_mul]
      exact integral_mono hDk4_int (hek4_int.const_mul _) hDk4_le_pt
    rw [hfac, hW4_eq]
    have hsT2 : ((s : ℝ) - τ k) ^ 2 ≤ (T : ℝ) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hks))
        (hs_sub_le.trans hh_le_T) 2
    calc (∫ ω, (Dk ω) ^ 4 ∂P) * (3 * ((s : ℝ) - τ k) ^ 2)
        ≤ (16 * M ^ 8 * ∫ ω, (e k ω) ^ 4 ∂P) * (3 * (T : ℝ) ^ 2) :=
          mul_le_mul hDk4_le (mul_le_mul_of_nonneg_left hsT2 (by positivity))
            (by positivity)
            (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))
      _ = 48 * M ^ 8 * (T : ℝ) ^ 2 * ∫ ω, (e k ω) ^ 4 ∂P := by ring
  have hT₃_abs (ω : Ω) : |T₃ ω| ≤ M ^ 2 * (1 + M) * (h : ℝ) := by
    dsimp [T₃]; rw [abs_neg, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := M ^ 2 * (1 + M))
      (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) fun u _ ↦ ?_).trans ?_
    · simpa [Real.norm_eq_abs] using hLb_bdd u ω
    · rw [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hks]
      exact mul_le_mul_of_nonneg_left hs_sub_le (by positivity)
  have hT₄_abs (ω : Ω) : |T₄ ω| ≤ M ^ 2 * (h : ℝ) := by
    dsimp [T₄]; rw [abs_neg, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
    have h1 : (τ (k + 1) : ℝ) - s ≤ (h : ℝ) := by
      linarith [NNReal.coe_le_coe.mpr hks, hstep_coe k]
    linarith [mul_le_mul h1 (hHμ_bdd s ω) (abs_nonneg _) (NNReal.coe_nonneg h)]
  refine ⟨?_, ?_⟩
  · have hdom2 : Integrable (fun ω ↦ 5 * (M ^ 2 * (e k ω) ^ 2 + (T₂ ω) ^ 2 +
        (M ^ 2 * (1 + M) * (h : ℝ)) ^ 2 + (M ^ 2 * (h : ℝ)) ^ 2 + (T₅ ω) ^ 2)) P :=
      ((((hek2_int.const_mul _).add hT₂_2_int).add (integrable_const _)).add
        (integrable_const _)).add hT₅_2_int |>.const_mul 5
    have hae2 : ∀ᵐ ω ∂P, ENNReal.ofReal ((Ψk s ω) ^ 2) ≤
        ENNReal.ofReal (5 * (M ^ 2 * (e k ω) ^ 2 + (T₂ ω) ^ 2 +
          (M ^ 2 * (1 + M) * (h : ℝ)) ^ 2 + (M ^ 2 * (h : ℝ)) ^ 2 + (T₅ ω) ^ 2)) :=
      hΨk_decomp.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal <| by
        rw [hω]
        have h1 : (T₁ ω) ^ 2 ≤ M ^ 2 * (e k ω) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hT₁_abs ω) 2
          rwa [sq_abs, mul_pow, sq_abs] at this
        have h3 : (T₃ ω) ^ 2 ≤ (M ^ 2 * (1 + M) * (h : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hT₃_abs ω) 2
        have h4 : (T₄ ω) ^ 2 ≤ (M ^ 2 * (h : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hT₄_abs ω) 2
        linarith [sq_sum_five_le (T₁ ω) (T₂ ω) (T₃ ω) (T₄ ω) (T₅ ω)]
    refine (lintegral_mono_ae hae2).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hdom2 (.of_forall fun _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul,
      integral_add (f := fun ω ↦ M ^ 2 * e k ω ^ 2 + T₂ ω ^ 2 +
          (M ^ 2 * (1 + M) * ↑h) ^ 2 + (M ^ 2 * ↑h) ^ 2)
        ((((hek2_int.const_mul _).add hT₂_2_int).add (integrable_const _)).add
          (integrable_const _)) hT₅_2_int,
      integral_add (f := fun ω ↦ M ^ 2 * e k ω ^ 2 + T₂ ω ^ 2 + (M ^ 2 * (1 + M) * ↑h) ^ 2)
        (((hek2_int.const_mul _).add hT₂_2_int).add (integrable_const _))
        (integrable_const _),
      integral_add (f := fun ω ↦ M ^ 2 * e k ω ^ 2 + T₂ ω ^ 2)
        ((hek2_int.const_mul _).add hT₂_2_int) (integrable_const _),
      integral_add (f := fun ω ↦ M ^ 2 * e k ω ^ 2) (hek2_int.const_mul _) hT₂_2_int,
      integral_const_mul, integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul,
      smul_eq_mul, one_mul]
    linarith
  · have hdom4 : Integrable (fun ω ↦ 125 * (M ^ 4 * (e k ω) ^ 4 + (T₂ ω) ^ 4 +
        (M ^ 2 * (1 + M) * (h : ℝ)) ^ 4 + (M ^ 2 * (h : ℝ)) ^ 4 + (T₅ ω) ^ 4)) P :=
      ((((hek4_int.const_mul _).add hT₂_4_int).add (integrable_const _)).add
        (integrable_const _)).add hT₅_4_int |>.const_mul 125
    have hae4 : ∀ᵐ ω ∂P, ENNReal.ofReal ((Ψk s ω) ^ 4) ≤
        ENNReal.ofReal (125 * (M ^ 4 * (e k ω) ^ 4 + (T₂ ω) ^ 4 +
          (M ^ 2 * (1 + M) * (h : ℝ)) ^ 4 + (M ^ 2 * (h : ℝ)) ^ 4 + (T₅ ω) ^ 4)) :=
      hΨk_decomp.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal <| by
        rw [hω]
        have h1 : (T₁ ω) ^ 4 ≤ M ^ 4 * (e k ω) ^ 4 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hT₁_abs ω) 4
          rwa [Even.pow_abs (by decide), mul_pow, Even.pow_abs (by decide)] at this
        have h3 : (T₃ ω) ^ 4 ≤ (M ^ 2 * (1 + M) * (h : ℝ)) ^ 4 := by
          rw [← Even.pow_abs (by decide : Even 4)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hT₃_abs ω) 4
        have h4 : (T₄ ω) ^ 4 ≤ (M ^ 2 * (h : ℝ)) ^ 4 := by
          rw [← Even.pow_abs (by decide : Even 4)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hT₄_abs ω) 4
        linarith [pow_four_sum_five_le (T₁ ω) (T₂ ω) (T₃ ω) (T₄ ω) (T₅ ω)]
    refine (lintegral_mono_ae hae4).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hdom4 (.of_forall fun _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul,
      integral_add (f := fun ω ↦ M ^ 4 * e k ω ^ 4 + T₂ ω ^ 4 +
          (M ^ 2 * (1 + M) * ↑h) ^ 4 + (M ^ 2 * ↑h) ^ 4)
        ((((hek4_int.const_mul _).add hT₂_4_int).add (integrable_const _)).add
          (integrable_const _)) hT₅_4_int,
      integral_add (f := fun ω ↦ M ^ 4 * e k ω ^ 4 + T₂ ω ^ 4 + (M ^ 2 * (1 + M) * ↑h) ^ 4)
        (((hek4_int.const_mul _).add hT₂_4_int).add (integrable_const _))
        (integrable_const _),
      integral_add (f := fun ω ↦ M ^ 4 * e k ω ^ 4 + T₂ ω ^ 4)
        ((hek4_int.const_mul _).add hT₂_4_int) (integrable_const _),
      integral_add (f := fun ω ↦ M ^ 4 * e k ω ^ 4) (hek4_int.const_mul _) hT₂_4_int,
      integral_const_mul, integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul,
      smul_eq_mul, one_mul]
    linarith

/-- **Milstein discretization error decomposition**: for an autonomous $C_b^2$ Brownian Itô SDE
solution, there exists a `BrownianIntegrable` residual integrand `Ψ` controlling the pointwise
almost-sure discrete error recursion along `n ≤ N` together with explicit $L^2$ and $L^4$
product-measure bounds on `Ψ` and its quadratic variation. -/
theorem exists_milsteinGrid_error_residual (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {μ b : ℝ → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M)
    (hμ₀ : ∀ x, |μ x| ≤ M) (hμ₁ : ∀ x, |deriv μ x| ≤ M) (hμ₂ : ∀ x, |deriv (deriv μ) x| ≤ M)
    (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M) (hb₂ : ∀ x, |deriv (deriv b) x| ≤ M)
    {T h : ℝ≥0} {N : ℕ} (hN1 : 1 ≤ N) (hNh : (N : ℝ) * (h : ℝ) ≤ T) :
    let Y' := hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω))
    let e : ℕ → Ω → ℝ := fun n ω ↦
      milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y' (n • h) ω
    ∃ Ψ : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P Ψ ∧
      (∀ᵐ ω ∂P, ∀ n ≤ N, |e n ω| ≤
        M * (h : ℝ) * (∑ k ∈ Finset.range n, |e k ω|) +
          (n : ℝ) * (M ^ 2 * (1 + M)) * (h : ℝ) ^ 2 + |hW.itoIntegral Ψ (n • h) ω|) ∧
      (∀ m ≤ N, ∫ q, (Ψ q.1 q.2) ^ 2 ∂((timeMeasure (m • h)).prod P) ≤
        5 * (M ^ 2 + 4 * M ^ 4 * (T : ℝ)) * (h : ℝ) *
            (∑ k ∈ Finset.range m, ∫ ω, (e k ω) ^ 2 ∂P) +
          5 * (M ^ 4 * (1 + M) ^ 2 + M ^ 4 + 8 * M ^ 6 * (1 + (T : ℝ))) *
            (T : ℝ) * (h : ℝ) ^ 2) ∧
      (∀ m ≤ N, Integrable (fun ω ↦ (itoQuadVar Ψ (m • h) ω) ^ 2) P ∧
        ∫ ω, (itoQuadVar Ψ (m • h) ω) ^ 2 ∂P ≤
          (T : ℝ) * (125 * (M ^ 4 + 48 * M ^ 8 * (T : ℝ) ^ 2) * (h : ℝ) *
              (∑ k ∈ Finset.range m, ∫ ω, (e k ω) ^ 4 ∂P) +
            125 * (M ^ 8 * (1 + M) ^ 4 + M ^ 8 + 4608 * M ^ 12 * ((T : ℝ) ^ 2 + 36)) *
              (T : ℝ) * (h : ℝ) ^ 4)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Y' e
  have hh_le_T : (h : ℝ) ≤ T := by
    have h1 : (1 : ℝ) * (h : ℝ) ≤ (N : ℝ) * (h : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN1) (NNReal.coe_nonneg h)
    linarith
  obtain ⟨hind, hY'_ito⟩ := isItoProcess_canonical_autonomous hW hc hY hμ hb hμ₀ hb₀
  let τ : ℕ → ℝ≥0 := fun k ↦ k • h
  have hτ_mono : MonotoneOn τ (Iic N) := fun _ _ _ _ hij ↦ nsmul_le_nsmul_left zero_le hij
  have hstep_coe (k : ℕ) : (τ (k + 1) : ℝ) - τ k = (h : ℝ) := by
    dsimp [τ]; simp; ring
  let H_μ : ℝ≥0 → Ω → ℝ := fun u ω ↦ deriv μ (Y' u ω) * b (Y' u ω)
  have hHμ_pred : IsStronglyPredictable ℱ H_μ :=
    (((hμ.deriv' (n := 1)).continuous.stronglyMeasurable.comp_measurable
      hY'_ito.isStronglyPredictable_X.measurable)).mul hY'_ito.locallyBrownianIntegrable_diff.1
  have hHμ_bdd (u : ℝ≥0) (ω : Ω) : |H_μ u ω| ≤ M ^ 2 := by
    dsimp [H_μ]; rw [abs_mul, sq]; exact mul_le_mul (hμ₁ _) (hb₀ _) (abs_nonneg _) hM
  have hHμ_bi := brownianIntegrable_of_bdd (P := P) hHμ_pred hHμ_bdd
  let L_μ : ℝ≥0 → Ω → ℝ := fun u ω ↦
    deriv μ (Y' u ω) * μ (Y' u ω) + (1 / 2 : ℝ) * deriv (deriv μ) (Y' u ω) * (b (Y' u ω)) ^ 2
  have hLμ_bdd (u : ℝ≥0) (ω : Ω) : |L_μ u ω| ≤ M ^ 2 * (1 + M) :=
    itoGen_abs_le hM hμ₁ hμ₂ (hμ₀ _) (hb₀ _) (Y' u ω)
  let Ym := milsteinGrid μ b (deriv b) τ W Y₀
  let G (k : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if s ∈ Ioc (τ k) (τ (k + 1)) then
    b (Ym k ω) + b (Ym k ω) * deriv b (Ym k ω) *
      (hW.itoIntegral 1 s ω - hW.itoIntegral 1 (τ k) ω) else 0
  let B (k : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ (1 : ℝ) * b (Y' s ω)) s
  let F (k : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    (if s ∈ Ioc (τ k) (τ (k + 1)) then (τ (k + 1) : ℝ) - (s : ℝ) else 0) * H_μ s ω
  let Ψk (k : ℕ) : ℝ≥0 → Ω → ℝ := G k - B k - F k
  have hbY'_bi : BrownianIntegrable ℱ P (fun s ω ↦ b (Y' s ω)) :=
    brownianIntegrable_of_bdd (P := P) hY'_ito.locallyBrownianIntegrable_diff.1 fun _ _ ↦ hb₀ _
  have hBk_bi (k : ℕ) : BrownianIntegrable ℱ P (B k) :=
    brownianIntegrable_indicator_Ioc_mul (τ (k + 1)) stronglyMeasurable_const zero_le_one
      (fun _ ↦ by simp) hbY'_bi
  have hFk_bi (k : ℕ) : BrownianIntegrable ℱ P (F k) := by
    have ht_pred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ (τ (k + 1) : ℝ) - (s : ℝ)) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const.sub NNReal.continuous_coe)
    have hw_pred : IsStronglyPredictable ℱ
        (fun s (_ : Ω) ↦ if s ∈ Ioc (τ k) (τ (k + 1)) then (τ (k + 1) : ℝ) - (s : ℝ) else 0) := by
      simpa using isStronglyPredictable_ite_Ioc_mul (s := τ k) (t := τ (k + 1))
        (a := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const ht_pred
    have hw_bdd (s : ℝ≥0) (ω : Ω) :
        |if s ∈ Ioc (τ k) (τ (k + 1)) then (τ (k + 1) : ℝ) - (s : ℝ) else 0| ≤ (h : ℝ) := by
      split_ifs with hs
      · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
        linarith [NNReal.coe_le_coe.mpr hs.1.le, hstep_coe k]
      · rw [abs_zero]; exact NNReal.coe_nonneg h
    refine brownianIntegrable_of_bdd (P := P) (C := (h : ℝ) * M ^ 2)
      (hw_pred.mul hHμ_pred) fun s ω ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (hw_bdd s ω) (hHμ_bdd s ω) (abs_nonneg _) (NNReal.coe_nonneg h)
  have hGk_step (k : ℕ) (hk : k < N) :=
    milsteinGrid_sub_ae_eq_itoIntegral_one hW hc hμ.continuous.measurable hb.continuous.measurable
      (hb.deriv' (n := 1)).continuous.measurable hM hb₀ hb₁ hτ_mono hk
      hY.stronglyMeasurable_init (le_rfl : τ (k + 1) ≤ τ (k + 1))
  have hGk_bi (k : ℕ) (hk : k < N) : BrownianIntegrable ℱ P (G k) := (hGk_step k hk).1
  have hΨk_bi (k : ℕ) (hk : k < N) : BrownianIntegrable ℱ P (Ψk k) :=
    brownianIntegrable_sub (brownianIntegrable_sub (hGk_bi k hk) (hBk_bi k)) (hFk_bi k)
  have hsupp_Ψk (k : ℕ) (s : ℝ≥0) (ω : Ω) (hs : s ∉ Ioc (τ k) (τ (k + 1))) :
      Ψk k s ω = 0 := by
    dsimp [Ψk, G, B, F]; simp [hs]
  let Ψ : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∑ k ∈ Finset.range N, Ψk k s ω
  obtain ⟨hΨ_bi, hΨ_sum_ae⟩ := itoIntegral_finset_sum_ae hW hc hΨk_bi
  refine ⟨Ψ, hΨ_bi, ?_, ?_⟩
  · have hito_μ := hY'_ito.comp_contDiff hμ
    have hμ_ae := hito_μ.eq_indist.and (hW.localItoIntegral_eq_itoIntegral_indist hc hHμ_bi)
    have hstep_ae : ∀ k < N, ∀ᵐ ω ∂P,
        e (k + 1) ω - e k ω = (μ (Ym k ω) - μ (Y' (τ k) ω)) * (h : ℝ) -
          (∫ s in Ioc (τ k) (τ (k + 1)), (∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume) ∂nnvolume) +
          hW.itoIntegral (Ψk k) (τ (k + 1)) ω := fun k hk ↦ by
      have hstep : τ k ≤ τ (k + 1) := nsmul_le_nsmul_left zero_le (Nat.le_succ k)
      have hBk_ae := hW.itoIntegral_indicator_Ioc_mul_ae_eq hc hstep le_rfl
        (a := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const zero_le_one (fun _ ↦ by simp) hbY'_bi
      have hFk_ae := hW.integral_Ioc_itoIntegral_sub_ae_eq hc hHμ_bi hstep
      have hcongr_b := hW.itoIntegral_congr_indist hc hY.brownianIntegrable_diffusion
        hbY'_bi.isStronglyPredictable fun _ ↦
          (Measure.quasiMeasurePreserving_snd.ae hind).mono fun ⟨s, _⟩ hω ↦ by
            dsimp only [Function.uncurry]; rw [hω s]
      filter_upwards [hind, hμ_ae, hito_μ.ae_integrableOn_drift, (hGk_step k hk).2, hBk_ae,
        hFk_ae, hcongr_b, hW.ae_continuous_itoIntegral hc hHμ_bi,
        (hW.itoIntegral_sub_indist hc (hGk_bi k hk) (hBk_bi k)).ae_eq_eval (τ (k + 1)),
        (hW.itoIntegral_sub_indist hc
          (brownianIntegrable_sub (hGk_bi k hk) (hBk_bi k)) (hFk_bi k)).ae_eq_eval (τ (k + 1))]
        with ω hYY' ⟨hμ_eq, hμ_loc⟩ hLμ_int hGω hBω hFω hcb hc_Hμ hsub1 hsub2
      have hY'_inc : Y' (τ (k + 1)) ω - Y' (τ k) ω =
          (∫ s in Ioc (τ k) (τ (k + 1)), μ (Y' s ω) ∂nnvolume) +
            hW.itoIntegral (B k) (τ (k + 1)) ω := by
        have h1 : (∫ s, μ (Y s ω) ∂(timeMeasure (τ (k + 1)))) -
            (∫ s, μ (Y s ω) ∂(timeMeasure (τ k))) =
            ∫ s in Ioc (τ k) (τ (k + 1)), μ (Y' s ω) ∂nnvolume := by
          simp only [timeMeasure_def, ← nnvolume_def]
          have hint_Y : IntegrableOn (fun s ↦ μ (Y s ω)) (Ioc 0 (τ (k + 1))) nnvolume := by
            refine ((continuousOn_const (c := M)).integrableOn_compact
              isCompact_Icc).mono_set Ioc_subset_Icc_self |>.mono' ?_
              (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hμ₀ _)
            have hm : Measurable (fun s ↦ μ (Y' s ω)) :=
              hμ.continuous.measurable.comp
                ((hY'_ito.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable.comp
                  (measurable_id.prodMk measurable_const))
            exact hm.aestronglyMeasurable.congr (.of_forall fun s ↦ congrArg μ (hYY' s).symm)
          rw [← Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ τ k) hstep,
            setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hint_Y.mono_set (Ioc_subset_Ioc_right hstep))
              (hint_Y.mono_set (Ioc_subset_Ioc_left zero_le)),
            add_sub_cancel_left]
          exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ congrArg μ (hYY' s)
        have hb_inc : hW.itoIntegral (fun s ω' ↦ b (Y s ω')) (τ (k + 1)) ω -
            hW.itoIntegral (fun s ω' ↦ b (Y s ω')) (τ k) ω =
            hW.itoIntegral (B k) (τ (k + 1)) ω := by
          rw [hcb (τ (k + 1)), hcb (τ k)]
          dsimp [B] at hBω ⊢; linarith
        have hY'1 : Y' (τ (k + 1)) ω = Y₀ ω + (∫ s, μ (Y s ω) ∂(timeMeasure (τ (k + 1)))) +
            hW.itoIntegral (fun s ω' ↦ b (Y s ω')) (τ (k + 1)) ω :=
          hW.itoProcess_apply _ _ _ _ _
        have hY'0 : Y' (τ k) ω = Y₀ ω + (∫ s, μ (Y s ω) ∂(timeMeasure (τ k))) +
            hW.itoIntegral (fun s ω' ↦ b (Y s ω')) (τ k) ω :=
          hW.itoProcess_apply _ _ _ _ _
        linarith
      have hμ_s (s : ℝ≥0) (hs : s ∈ Ioc (τ k) (τ (k + 1))) :
          μ (Y' s ω) = μ (Y' (τ k) ω) + (∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume) +
            (hW.itoIntegral H_μ s ω - hW.itoIntegral H_μ (τ k) ω) := by
        have hs1 := hμ_eq s; have hs0 := hμ_eq (τ k)
        rw [hμ_loc s] at hs1; rw [hμ_loc (τ k)] at hs0
        have hunion : ∫ u in Ioc 0 s, L_μ u ω ∂nnvolume =
            (∫ u in Ioc 0 (τ k), L_μ u ω ∂nnvolume) +
              ∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume := by
          rw [← Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ τ k) hs.1.le,
            setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              ((hLμ_int s).mono_set (Ioc_subset_Ioc_right hs.1.le))
              ((hLμ_int s).mono_set (Ioc_subset_Ioc_left zero_le))]
        dsimp [L_μ, H_μ] at hs1 hs0 hunion ⊢; linarith
      have hint1 : IntegrableOn (fun _ : ℝ≥0 ↦ μ (Y' (τ k) ω))
          (Ioc (τ k) (τ (k + 1))) nnvolume :=
        ((continuousOn_const (c := μ (Y' (τ k) ω))).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hint2 : IntegrableOn (fun s : ℝ≥0 ↦ ∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume)
          (Ioc (τ k) (τ (k + 1))) nnvolume := by
        have hcL : Continuous (fun s : ℝ≥0 ↦ ∫ u in Ioc 0 s, L_μ u ω ∂nnvolume) :=
          continuous_integral_Ioc_of_forall_integrable hLμ_int
        have hsub_c : ContinuousOn
            (fun s : ℝ≥0 ↦ (∫ u in Ioc 0 s, L_μ u ω ∂nnvolume) -
              ∫ u in Ioc 0 (τ k), L_μ u ω ∂nnvolume) (Icc (τ k) (τ (k + 1))) :=
          (hcL.sub continuous_const).continuousOn
        refine (hsub_c.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
          |>.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
        dsimp only
        rw [← Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ τ k) hs.1.le,
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            ((hLμ_int s).mono_set (Ioc_subset_Ioc_right hs.1.le))
            ((hLμ_int s).mono_set (Ioc_subset_Ioc_left zero_le)),
          add_sub_cancel_left]
      have hint3 : IntegrableOn
          (fun s : ℝ≥0 ↦ hW.itoIntegral H_μ s ω - hW.itoIntegral H_μ (τ k) ω)
          (Ioc (τ k) (τ (k + 1))) nnvolume :=
        ((hc_Hμ.sub continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hdr_split : ∫ s in Ioc (τ k) (τ (k + 1)), μ (Y' s ω) ∂nnvolume =
          μ (Y' (τ k) ω) * (h : ℝ) +
            (∫ s in Ioc (τ k) (τ (k + 1)),
              (∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume) ∂nnvolume) +
            hW.itoIntegral (F k) (τ (k + 1)) ω := by
        rw [setIntegral_congr_fun measurableSet_Ioc hμ_s,
          integral_add (f := fun s ↦ μ (Y' (τ k) ω) + ∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume)
            (g := fun s ↦ hW.itoIntegral H_μ s ω - hW.itoIntegral H_μ (τ k) ω)
            (hint1.add hint2) hint3,
          integral_add (f := fun _ ↦ μ (Y' (τ k) ω))
            (g := fun s ↦ ∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume) hint1 hint2,
          setIntegral_const (μ (Y' (τ k) ω)), smul_eq_mul, Measure.real, nnvolume_Ioc,
          ENNReal.coe_toReal, NNReal.coe_sub hstep, hstep_coe k, mul_comm (h : ℝ), hFω]
      have hΨ_eval : hW.itoIntegral (Ψk k) (τ (k + 1)) ω =
          hW.itoIntegral (G k) (τ (k + 1)) ω - hW.itoIntegral (B k) (τ (k + 1)) ω -
            hW.itoIntegral (F k) (τ (k + 1)) ω := by
        dsimp only [Ψk]
        rw [hsub2, Pi.sub_apply, Pi.sub_apply, hsub1, Pi.sub_apply, Pi.sub_apply]
      have hGω' : Ym (k + 1) ω - Ym k ω =
          μ (Ym k ω) * (h : ℝ) + hW.itoIntegral (G k) (τ (k + 1)) ω := by
        simpa only [Ym, G, hstep_coe k] using hGω
      have he_diff : e (k + 1) ω - e k ω =
          (Ym (k + 1) ω - Ym k ω) - (Y' (τ (k + 1)) ω - Y' (τ k) ω) := by
        dsimp only [e, Ym, τ]; ring
      linarith
    have hΨ_eval_grid : ∀ n ≤ N, ∀ᵐ ω ∂P,
        hW.itoIntegral Ψ (τ n) ω =
          ∑ k ∈ Finset.range n, hW.itoIntegral (Ψk k) (τ (k + 1)) ω := fun n hn ↦ by
      have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range N,
          hW.itoIntegral (Ψk k) (τ n) ω =
            if k < n then hW.itoIntegral (Ψk k) (τ (k + 1)) ω else 0 := by
        rw [eventually_all_finset]
        intro k hk
        have hkN := Finset.mem_range.mp hk
        obtain ⟨hle0, hge_eq⟩ := itoIntegral_eval_of_supp_Ioc hW hc (hΨk_bi k hkN) (hsupp_Ψk k)
        by_cases hkn : k < n
        · filter_upwards [hge_eq (nsmul_le_nsmul_left zero_le (Nat.succ_le_of_lt hkn))] with ω hω
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h]; exact hω
        · have hnk : n ≤ k := not_lt.mp hkn
          filter_upwards [hle0 (nsmul_le_nsmul_left zero_le hnk)] with ω hω
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]; exact hω
      filter_upwards [hΨ_sum_ae (τ n), hall] with ω hsum hk_eq
      rw [hsum, Finset.sum_congr rfl hk_eq, ← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (· < n) = Finset.range n := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans_le hn, h⟩⟩
      rw [hfilt]
    have he0_ae : ∀ᵐ ω ∂P, e 0 ω = 0 := by
      filter_upwards [hW.itoIntegral_zero_ae_eq hc hY.brownianIntegrable_diffusion] with ω h0
      dsimp only [e, Y']; rw [zero_smul, milsteinGrid_zero, hW.itoProcess_apply]
      simp [timeMeasure_def, h0]
    have hall_steps : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range N,
        e (k + 1) ω - e k ω = (μ (Ym k ω) - μ (Y' (τ k) ω)) * (h : ℝ) -
          (∫ s in Ioc (τ k) (τ (k + 1)), (∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume) ∂nnvolume) +
          hW.itoIntegral (Ψk k) (τ (k + 1)) ω := by
      rw [eventually_all_finset]; exact fun k hk ↦ hstep_ae k (Finset.mem_range.mp hk)
    have hall_grid : ∀ᵐ ω ∂P, ∀ n ∈ Finset.range (N + 1),
        hW.itoIntegral Ψ (τ n) ω =
          ∑ k ∈ Finset.range n, hW.itoIntegral (Ψk k) (τ (k + 1)) ω := by
      rw [eventually_all_finset]
      exact fun n hn ↦ hΨ_eval_grid n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    filter_upwards [he0_ae, hall_steps, hall_grid] with ω he0 hst hgr n hn
    have htel : e n ω = e 0 ω + ∑ k ∈ Finset.range n, (e (k + 1) ω - e k ω) := by
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih (Nat.le_of_succ_le hn)]; ring
    rw [htel, he0, zero_add, Finset.sum_congr rfl fun k hk ↦
      hst k (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hn))]
    have hsplit_sum : (∑ k ∈ Finset.range n,
        ((μ (Ym k ω) - μ (Y' (τ k) ω)) * (h : ℝ) -
          (∫ s in Ioc (τ k) (τ (k + 1)), (∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume) ∂nnvolume) +
          hW.itoIntegral (Ψk k) (τ (k + 1)) ω)) =
        (∑ k ∈ Finset.range n, (μ (Ym k ω) - μ (Y' (τ k) ω)) * (h : ℝ)) -
          (∑ k ∈ Finset.range n,
            ∫ s in Ioc (τ k) (τ (k + 1)), (∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume) ∂nnvolume) +
          hW.itoIntegral Ψ (τ n) ω := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        hgr n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))]
    rw [hsplit_sum]
    have hb1 : |∑ k ∈ Finset.range n, (μ (Ym k ω) - μ (Y' (τ k) ω)) * (h : ℝ)| ≤
        M * (h : ℝ) * ∑ k ∈ Finset.range n, |e k ω| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg h)]
      have hlip := abs_sub_le_of_deriv_le (hμ.differentiable (by norm_num)) hM hμ₁
        (Ym k ω) (Y' (τ k) ω)
      dsimp [e, Ym, τ] at hlip ⊢; nlinarith [NNReal.coe_nonneg h]
    have hb2_term (k : ℕ) :
        |∫ s in Ioc (τ k) (τ (k + 1)), (∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume) ∂nnvolume| ≤
          (M ^ 2 * (1 + M)) * (h : ℝ) ^ 2 := by
      have hin (s : ℝ≥0) (hs : s ∈ Ioc (τ k) (τ (k + 1))) :
          ‖∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume‖ ≤ (M ^ 2 * (1 + M)) * (h : ℝ) := by
        refine (norm_setIntegral_le_of_norm_le_const (C := M ^ 2 * (1 + M))
          (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) fun u _ ↦ ?_).trans ?_
        · simpa [Real.norm_eq_abs] using hLμ_bdd u ω
        · rw [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hs.1.le]
          have : (s : ℝ) - τ k ≤ (h : ℝ) := by
            linarith [NNReal.coe_le_coe.mpr hs.2, hstep_coe k]
          exact mul_le_mul_of_nonneg_left this (by positivity)
      rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := (M ^ 2 * (1 + M)) * (h : ℝ))
        (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) hin).trans_eq ?_
      rw [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal,
        NNReal.coe_sub (nsmul_le_nsmul_left zero_le (Nat.le_succ k)), hstep_coe k]; ring
    have hb2_sum : |∑ k ∈ Finset.range n,
        ∫ s in Ioc (τ k) (τ (k + 1)), (∫ u in Ioc (τ k) s, L_μ u ω ∂nnvolume) ∂nnvolume| ≤
        (n : ℝ) * (M ^ 2 * (1 + M)) * (h : ℝ) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦ hb2_term k).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    dsimp [τ] at hb1 hb2_sum ⊢
    linarith [abs_add_le
      ((∑ k ∈ Finset.range n, (μ (Ym k ω) - μ (Y' (k • h) ω)) * (h : ℝ)) -
        ∑ k ∈ Finset.range n,
          ∫ s in Ioc (k • h) ((k + 1) • h), (∫ u in Ioc (k • h) s, L_μ u ω ∂nnvolume) ∂nnvolume)
      (hW.itoIntegral Ψ (n • h) ω),
      abs_sub
        (∑ k ∈ Finset.range n, (μ (Ym k ω) - μ (Y' (k • h) ω)) * (h : ℝ))
        (∑ k ∈ Finset.range n,
          ∫ s in Ioc (k • h) ((k + 1) • h), (∫ u in Ioc (k • h) s, L_μ u ω ∂nnvolume) ∂nnvolume)]
  · have hΨ_on_cell (k : ℕ) (hk : k < N) (s : ℝ≥0) (hs : s ∈ Ioc (τ k) (τ (k + 1))) (ω : Ω) :
        Ψ s ω = Ψk k s ω := by
      dsimp only [Ψ]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ hsupp_Ψk j s ω fun hjs ↦ hjk <| by
        rcases lt_trichotomy j k with hlt | rfl | hgt
        · exact absurd (hjs.2.trans_lt
            ((nsmul_le_nsmul_left zero_le (Nat.succ_le_of_lt hlt)).trans_lt hs.1)) (lt_irrefl _)
        · rfl
        · exact absurd (hs.2.trans_lt
            ((nsmul_le_nsmul_left zero_le (Nat.succ_le_of_lt hgt)).trans_lt hjs.1)) (lt_irrefl _))
        (fun hnot ↦ (hnot (Finset.mem_range.mpr hk)).elim)]
    have hcell_lint (k : ℕ) (hk : k < N) (s : ℝ≥0) (hs : s ∈ Ioc (τ k) (τ (k + 1))) :=
      milstein_residual_cell_lint hW hc hY hμ hb hM hμ₀ hμ₁ hb₀ hb₁ hb₂ hh_le_T hind
        hY'_ito hk hs
    let K₂ := 5 * (M ^ 2 + 4 * M ^ 4 * (T : ℝ))
    let R₂ := 5 * (M ^ 4 * (1 + M) ^ 2 + M ^ 4 + 8 * M ^ 6 * (1 + (T : ℝ)))
    let K₄ := 125 * (M ^ 4 + 48 * M ^ 8 * (T : ℝ) ^ 2)
    let R₄ := 125 * (M ^ 8 * (1 + M) ^ 4 + M ^ 8 + 4608 * M ^ 12 * ((T : ℝ) ^ 2 + 36))
    have hek2_nn (k : ℕ) : 0 ≤ ∫ ω, (e k ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hek4_nn (k : ℕ) : 0 ≤ ∫ ω, (e k ω) ^ 4 ∂P := integral_nonneg fun _ ↦ by positivity
    have hmh_le_T (m : ℕ) (hm : m ≤ N) : (m : ℝ) * (h : ℝ) ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (NNReal.coe_nonneg h)).trans hNh
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hint_Ψ2 : Integrable (fun q : ℝ≥0 × Ω ↦ (Ψ q.1 q.2) ^ 2)
          ((timeMeasure (m • h)).prod P) := by
        simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, Function.uncurry_def]
          using (hΨ_bi.memLp (m • h)).integrable_sq
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hint_Ψ2.aestronglyMeasurable]
      have hconv_m : ((timeMeasure (m • h)).prod P) =
          (nnvolume.restrict (Ioc 0 (m • h))).prod P := by
        rw [timeMeasure_def, ← nnvolume_def]
      rw [hconv_m,
        lintegral_prod _ (by rw [← hconv_m]; exact hint_Ψ2.aemeasurable.ennreal_ofReal),
        lintegral_Ioc_nsmul_eq]
      have hsum_le : (∑ k ∈ Finset.range m, ∫⁻ s in Ioc (k • h) ((k + 1) • h),
          (∫⁻ ω, ENNReal.ofReal ((Ψ s ω) ^ 2) ∂P) ∂nnvolume) ≤
          ENNReal.ofReal (K₂ * (h : ℝ) * (∑ k ∈ Finset.range m, ∫ ω, (e k ω) ^ 2 ∂P) +
            R₂ * (T : ℝ) * (h : ℝ) ^ 2) := by
        refine (Finset.sum_le_sum (g := fun k ↦ ENNReal.ofReal
            ((K₂ * (∫ ω, (e k ω) ^ 2 ∂P) + R₂ * (h : ℝ) ^ 2) * (h : ℝ))) fun k hk ↦ ?_).trans ?_
        · have hkN : k < N := (Finset.mem_range.mp hk).trans_le hm
          let c₂ : ℝ≥0∞ := ENNReal.ofReal (K₂ * (∫ ω, (e k ω) ^ 2 ∂P) + R₂ * (h : ℝ) ^ 2)
          refine (setLIntegral_mono (g := fun _ ↦ c₂) measurable_const fun s hs ↦ ?_).trans ?_
          · simp_rw [hΨ_on_cell k hkN s hs]
            exact (hcell_lint k hkN s hs).1
          · rw [setLIntegral_const, nnvolume_Ioc, ← ENNReal.ofReal_coe_nnreal,
              NNReal.coe_sub (nsmul_le_nsmul_left zero_le (Nat.le_succ k)), hstep_coe k]
            dsimp only [c₂]
            rw [← ENNReal.ofReal_mul (add_nonneg (mul_nonneg (by positivity) (hek2_nn k))
              (by positivity))]
        · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
            mul_nonneg (add_nonneg (mul_nonneg (by positivity) (hek2_nn k)) (by positivity))
              (NNReal.coe_nonneg h)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum_eq : (∑ k ∈ Finset.range m,
              (K₂ * (∫ ω, (e k ω) ^ 2 ∂P) + R₂ * (h : ℝ) ^ 2) * (h : ℝ)) =
              K₂ * (h : ℝ) * (∑ k ∈ Finset.range m, ∫ ω, (e k ω) ^ 2 ∂P) +
                R₂ * ((m : ℝ) * (h : ℝ)) * (h : ℝ) ^ 2 := by
            simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          rw [hsum_eq]
          have hRT₂ : R₂ * ((m : ℝ) * (h : ℝ)) * (h : ℝ) ^ 2 ≤ R₂ * (T : ℝ) * (h : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hmh_le_T m hm) (by positivity))
              (sq_nonneg (h : ℝ))
          linarith
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le).trans_eq ?_
      exact ENNReal.toReal_ofReal (add_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hek2_nn k)) (by positivity))
    · have hm_Ψ4 : Measurable (fun q : ℝ≥0 × Ω ↦ ENNReal.ofReal ((Ψ q.1 q.2) ^ 4)) :=
        (((hΨ_bi.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable).pow_const
          4).ennreal_ofReal
      have hQ_pqv := hW.isPredictableQuadVar_itoIntegral hc hΨ_bi
      have hQ2_aesm : AEStronglyMeasurable (fun ω ↦ (itoQuadVar Ψ (m • h) ω) ^ 2) P :=
        ((hQ_pqv.integrable (m • h)).aestronglyMeasurable).pow 2
      have hae_cs : ∀ᵐ ω ∂P, ENNReal.ofReal ((itoQuadVar Ψ (m • h) ω) ^ 2) ≤
          ENNReal.ofReal (T : ℝ) *
            ∫⁻ s in Ioc 0 (m • h), ENNReal.ofReal ((Ψ s ω) ^ 4) ∂nnvolume :=
        hΨ_bi.locallyBrownianIntegrable.ae_integrableOn_sq.mono fun ω hint_sq ↦ by
          rw [itoQuadVar_apply]
          refine (ofReal_sq_integral_sq_le_lintegral (zero_le : 0 ≤ m • h)
            (hint_sq (m • h))).trans ?_
          rw [NNReal.coe_zero, sub_zero, NNReal.coe_nsmul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hmh_le_T m hm)) zero_le
      have hlint_Q2 : (∫⁻ ω, ENNReal.ofReal ((itoQuadVar Ψ (m • h) ω) ^ 2) ∂P) ≤
          ENNReal.ofReal ((T : ℝ) * (K₄ * (h : ℝ) *
              (∑ k ∈ Finset.range m, ∫ ω, (e k ω) ^ 4 ∂P) +
            R₄ * (T : ℝ) * (h : ℝ) ^ 4)) := by
        refine (lintegral_mono_ae hae_cs).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hswap : (∫⁻ a, ∫⁻ s in Ioc 0 (m • h), ENNReal.ofReal ((Ψ s a) ^ 4) ∂nnvolume ∂P) =
            ∫⁻ s in Ioc 0 (m • h), ∫⁻ a, ENNReal.ofReal ((Ψ s a) ^ 4) ∂P ∂nnvolume :=
          lintegral_lintegral_swap (f := fun ω s ↦ ENNReal.ofReal ((Ψ s ω) ^ 4))
            (hm_Ψ4.comp measurable_swap).aemeasurable
        rw [hswap, lintegral_Ioc_nsmul_eq]
        have hsum4_le : (∑ k ∈ Finset.range m, ∫⁻ s in Ioc (k • h) ((k + 1) • h),
            (∫⁻ ω, ENNReal.ofReal ((Ψ s ω) ^ 4) ∂P) ∂nnvolume) ≤
            ENNReal.ofReal (K₄ * (h : ℝ) * (∑ k ∈ Finset.range m, ∫ ω, (e k ω) ^ 4 ∂P) +
              R₄ * (T : ℝ) * (h : ℝ) ^ 4) := by
          refine (Finset.sum_le_sum (g := fun k ↦ ENNReal.ofReal
              ((K₄ * (∫ ω, (e k ω) ^ 4 ∂P) + R₄ * (h : ℝ) ^ 4) * (h : ℝ))) fun k hk ↦ ?_).trans ?_
          · have hkN : k < N := (Finset.mem_range.mp hk).trans_le hm
            let c₄ : ℝ≥0∞ := ENNReal.ofReal (K₄ * (∫ ω, (e k ω) ^ 4 ∂P) + R₄ * (h : ℝ) ^ 4)
            refine (setLIntegral_mono (g := fun _ ↦ c₄) measurable_const fun s hs ↦ ?_).trans ?_
            · simp_rw [hΨ_on_cell k hkN s hs]
              exact (hcell_lint k hkN s hs).2
            · rw [setLIntegral_const, nnvolume_Ioc, ← ENNReal.ofReal_coe_nnreal,
                NNReal.coe_sub (nsmul_le_nsmul_left zero_le (Nat.le_succ k)), hstep_coe k]
              dsimp only [c₄]
              rw [← ENNReal.ofReal_mul (add_nonneg (mul_nonneg (by positivity) (hek4_nn k))
                (by positivity))]
          · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
              mul_nonneg (add_nonneg (mul_nonneg (by positivity) (hek4_nn k)) (by positivity))
                (NNReal.coe_nonneg h)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hsum_eq : (∑ k ∈ Finset.range m,
                (K₄ * (∫ ω, (e k ω) ^ 4 ∂P) + R₄ * (h : ℝ) ^ 4) * (h : ℝ)) =
                K₄ * (h : ℝ) * (∑ k ∈ Finset.range m, ∫ ω, (e k ω) ^ 4 ∂P) +
                  R₄ * ((m : ℝ) * (h : ℝ)) * (h : ℝ) ^ 4 := by
              simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            rw [hsum_eq]
            have hRT₄ : R₄ * ((m : ℝ) * (h : ℝ)) * (h : ℝ) ^ 4 ≤ R₄ * (T : ℝ) * (h : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hmh_le_T m hm) (by positivity))
                (pow_nonneg (NNReal.coe_nonneg h) 4)
            linarith
        refine (mul_le_mul_of_nonneg_left hsum4_le zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg T)]
      have hint_Q2 : Integrable (fun ω ↦ (itoQuadVar Ψ (m • h) ω) ^ 2) P :=
        ⟨hQ2_aesm, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
          (hlint_Q2.trans_lt ENNReal.ofReal_lt_top)⟩
      refine ⟨hint_Q2, ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hQ2_aesm]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_Q2).trans_eq ?_
      exact ENNReal.toReal_ofReal (mul_nonneg (NNReal.coe_nonneg T)
        (add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hek4_nn k))
          (by positivity)))

end ProbabilityTheory

end
