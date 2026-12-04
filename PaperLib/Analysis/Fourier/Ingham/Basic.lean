module

public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Ingham Theorem and Frequency-Gap Foundations

This module defines uniform and asymptotic frequency gaps (`Fourier.freqGap` and
`Fourier.asymptoticFreqGap`) in $\mathbb{R}_{\ge 0}^\infty$, nonharmonic complex exponentials
`Fourier.expIccZeroLp T ξ` in $L^2([0, T], \mathbb{C})$, the half-period cosine-kernel Fourier
identity, uniform Bessel synthesis bounds for $\delta$-separated frequencies, and Ingham's classical
(1936) Riesz-sequence theorem for $T \cdot \gamma(\mu) > 2\pi$.

## Main declarations

- Uniform and asymptotic frequency gaps in $\mathbb{R}_{\ge 0}^\infty$ (`Fourier`):
  `freqGap`, `freqGap_def`, `asymptoticFreqGap`, `asymptoticFreqGap_def`, `freqGap_le_of_ne`,
  `ofReal_le_freqGap_iff`, `freqGap_comp_equiv`, `freqGap_le_comp_of_injective`,
  `freqGap_le_asymptoticFreqGap`, `asymptoticFreqGap_comp_equiv`, `injective_of_freqGap_pos`,
  `lt_asymptoticFreqGap_iff`, `exists_finset_freqGap_gt`,
  `one_le_freqGap_and_asymptoticFreqGap_of_int`, `freqGap_intCast`, `asymptoticFreqGap_intCast`.
- Nonharmonic complex exponentials on $L^2([0, T], \mathbb{C})$ (`Fourier`):
  `norm_exp_neg_I_mul_mul`, `memLp_expIccZero`, `expIccZeroLp`, `expIccZeroLp_def`,
  `coeFn_expIccZeroLp`, `inner_right_expIccZeroLp`, `inner_left_expIccZeroLp`,
  `norm_expIccZeroLp_sq`, `expIccZeroLp_ne_zero`, `norm_lp_iccZero_sq_eq_intervalIntegral`,
  `coeFn_sum_expIccZeroLp`, `norm_sum_expIccZeroLp_sq_eq_intervalIntegral`.
- Cosine-kernel Bessel and classical Ingham Riesz bounds (`Fourier`):
  `norm_sum_expIccZeroLp_sq_le_of_sep`, `isBesselFamily_expIccZeroLp_of_sep`,
  `exists_pos_sep_of_freqGap_pos`, `exists_isBesselFamily_expIccZeroLp_of_freqGap_pos`,
  `exists_isRieszSequence_expIccZeroLp_explicit`, `exists_isRieszSequence_expIccZeroLp_of_freqGap`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Fourier

/-! ### Uniform and asymptotic frequency gaps in `ℝ≥0∞` -/

section FreqGap

/-- Uniform pairwise frequency gap `⨅ i, ⨅ j, ⨅ (_ : i ≠ j), ENNReal.ofReal |μ i - μ j|` of an
indexed real family `μ : ι → ℝ`, valued in `ℝ≥0∞` (attaining `⊤` when `ι` is subsingleton). -/
def freqGap {ι : Type*} (μ : ι → ℝ) : ℝ≥0∞ :=
  ⨅ (i : ι) (j : ι) (_ : i ≠ j), ENNReal.ofReal |μ i - μ j|

/-- Definitional equation for `Fourier.freqGap`. -/
theorem freqGap_def {ι : Type*} (μ : ι → ℝ) :
    freqGap μ = ⨅ (i : ι) (j : ι) (_ : i ≠ j), ENNReal.ofReal |μ i - μ j| := by rfl

/-- Asymptotic frequency gap `⨆ S : Finset ι, freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.1)` of an
indexed real family `μ : ι → ℝ`, valued in `ℝ≥0∞`. -/
def asymptoticFreqGap {ι : Type*} (μ : ι → ℝ) : ℝ≥0∞ :=
  ⨆ (S : Finset ι), freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.1)

/-- Definitional equation for `Fourier.asymptoticFreqGap`. -/
theorem asymptoticFreqGap_def {ι : Type*} (μ : ι → ℝ) :
    asymptoticFreqGap μ = ⨆ (S : Finset ι), freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.1) := by rfl

/-- Pointwise bound `freqGap μ ≤ ENNReal.ofReal |μ i - μ j|` for distinct indices `i ≠ j`. -/
theorem freqGap_le_of_ne {ι : Type*} {μ : ι → ℝ} {i j : ι} (hij : i ≠ j) :
    freqGap μ ≤ ENNReal.ofReal |μ i - μ j| :=
  iInf_le_of_le i (iInf_le_of_le j (iInf_le _ hij))

/-- Lower-bound characterization of `Fourier.freqGap` by `ENNReal.ofReal δ`. -/
theorem ofReal_le_freqGap_iff {ι : Type*} {μ : ι → ℝ} {δ : ℝ} :
    ENNReal.ofReal δ ≤ freqGap μ ↔ ∀ i j : ι, i ≠ j → δ ≤ |μ i - μ j| := by
  rw [freqGap_def]; simp only [le_iInf_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ENNReal.ofReal_le_ofReal (h i j hij)⟩
  rcases le_or_gt δ 0 with hδ | hδ
  · exact hδ.trans (abs_nonneg _)
  · exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp (h i j hij)

/-- Invariance of `Fourier.freqGap` under index reparametrization by `σ : ι' ≃ ι`. -/
@[simp, grind =]
theorem freqGap_comp_equiv {ι ι' : Type*} (μ : ι → ℝ) (σ : ι' ≃ ι) :
    freqGap (μ ∘ σ) = freqGap μ := by
  refine le_antisymm (le_iInf fun i ↦ le_iInf fun j ↦ le_iInf fun hij ↦ ?_)
    (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hij' ↦ freqGap_le_of_ne (σ.injective.ne hij'))
  have hne : σ.symm i ≠ σ.symm j := fun h ↦ hij (by simpa using congrArg σ h)
  simpa [Function.comp_apply] using freqGap_le_of_ne (μ := μ ∘ σ) hne

/-- Anti-monotonicity of `Fourier.freqGap` along an injective index map `f : ι' → ι`. -/
theorem freqGap_le_comp_of_injective {ι ι' : Type*} (μ : ι → ℝ) {f : ι' → ι}
    (hf : Function.Injective f) : freqGap μ ≤ freqGap (μ ∘ f) :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hij' ↦ freqGap_le_of_ne (μ := μ) (hf.ne hij')

/-- The uniform frequency gap does not exceed the asymptotic frequency gap. -/
theorem freqGap_le_asymptoticFreqGap {ι : Type*} (μ : ι → ℝ) :
    freqGap μ ≤ asymptoticFreqGap μ := by
  let e : {k : ι // k ∉ (∅ : Finset ι)} ≃ ι :=
    ⟨Subtype.val, fun k ↦ ⟨k, Finset.notMem_empty k⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (freqGap_comp_equiv μ e) ▸
    le_iSup (fun S : Finset ι ↦ freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.1)) ∅

private lemma asymptoticFreqGap_comp_equiv_le {ι ι' : Type*} (μ : ι → ℝ) (σ : ι' ≃ ι) :
    asymptoticFreqGap (μ ∘ σ) ≤ asymptoticFreqGap μ := by
  classical
  refine iSup_le fun S' ↦ ?_
  let S : Finset ι := S'.map σ.toEmbedding
  let e : {k : ι' // k ∉ S'} ≃ {k : ι // k ∉ S} :=
    ⟨fun x ↦ ⟨σ x.1, by simp [S, x.2]⟩, fun y ↦ ⟨σ.symm y.1, fun h ↦ y.2 (by simp [S, h])⟩,
      fun x ↦ Subtype.ext (σ.symm_apply_apply x.1), fun y ↦ Subtype.ext (σ.apply_symm_apply y.1)⟩
  have hfg : freqGap (fun i : {k : ι' // k ∉ S'} ↦ (μ ∘ σ) i.1) =
      freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.1) := by
    simpa [Function.comp_def, e] using freqGap_comp_equiv (fun i : {k : ι // k ∉ S} ↦ μ i.1) e
  exact hfg.trans_le (le_iSup (fun T : Finset ι ↦ freqGap (fun i : {k : ι // k ∉ T} ↦ μ i.1)) S)

/-- Invariance of `Fourier.asymptoticFreqGap` under index reparametrization by `σ : ι' ≃ ι`. -/
@[simp, grind =]
theorem asymptoticFreqGap_comp_equiv {ι ι' : Type*} (μ : ι → ℝ) (σ : ι' ≃ ι) :
    asymptoticFreqGap (μ ∘ σ) = asymptoticFreqGap μ :=
  le_antisymm (asymptoticFreqGap_comp_equiv_le μ σ)
    (by simpa [Function.comp_def] using asymptoticFreqGap_comp_equiv_le (μ ∘ σ) σ.symm)

/-- A family `μ : ι → ℝ` with strictly positive uniform frequency gap is injective. -/
theorem injective_of_freqGap_pos {ι : Type*} {μ : ι → ℝ} (h : 0 < freqGap μ) :
    Function.Injective μ := fun i j hij ↦ by
  by_contra hne
  have hle := freqGap_le_of_ne (μ := μ) hne
  rw [hij, sub_self, abs_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle
  exact h.ne' hle

/-- Characterization of `c < asymptoticFreqGap μ` via complement of a finite defect set. -/
theorem lt_asymptoticFreqGap_iff {ι : Type*} {μ : ι → ℝ} {c : ℝ≥0∞} :
    c < asymptoticFreqGap μ ↔
      ∃ S : Finset ι, c < freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.1) :=
  lt_iSup_iff

/-- If `c < asymptoticFreqGap μ`, there exists `S : Finset ι` on whose complement the uniform
frequency gap strictly exceeds `c`. -/
theorem exists_finset_freqGap_gt {ι : Type*} {μ : ι → ℝ} {c : ℝ≥0∞}
    (hc : c < asymptoticFreqGap μ) :
    ∃ S : Finset ι, c < freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.1) :=
  lt_asymptoticFreqGap_iff.mp hc

/-- Every injective integer-valued family `μ : ι → ℝ` satisfies `1 ≤ freqGap μ` and
`1 ≤ asymptoticFreqGap μ`. -/
theorem one_le_freqGap_and_asymptoticFreqGap_of_int {ι : Type*} {μ : ι → ℝ}
    (hinj : Function.Injective μ) (hint : ∀ i : ι, ∃ n : ℤ, μ i = n) :
    1 ≤ freqGap μ ∧ 1 ≤ asymptoticFreqGap μ := by
  have h1 : (1 : ℝ≥0∞) ≤ freqGap μ := by
    rw [← ENNReal.ofReal_one, ofReal_le_freqGap_iff]
    intro i j hij
    obtain ⟨m, hm⟩ := hint i; obtain ⟨n, hn⟩ := hint j
    have hmn : m ≠ n := fun h ↦ hij (hinj (by rw [hm, hn, h]))
    rw [hm, hn, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  exact ⟨h1, h1.trans (freqGap_le_asymptoticFreqGap μ)⟩

/-- For the canonical integer cast `(Int.cast : ℤ → ℝ)`, the uniform frequency gap equals `1`. -/
@[simp, grind =]
theorem freqGap_intCast : freqGap (Int.cast : ℤ → ℝ) = 1 := by
  refine le_antisymm ?_
    (one_le_freqGap_and_asymptoticFreqGap_of_int Int.cast_injective (fun n ↦ ⟨n, rfl⟩)).1
  have hle := freqGap_le_of_ne (μ := (Int.cast : ℤ → ℝ)) (i := 1) (j := 0) (by decide)
  simpa using hle

/-- For the canonical integer cast `(Int.cast : ℤ → ℝ)`, the asymptotic frequency gap equals `1`. -/
@[simp, grind =]
theorem asymptoticFreqGap_intCast : asymptoticFreqGap (Int.cast : ℤ → ℝ) = 1 := by
  refine le_antisymm (iSup_le fun S ↦ ?_)
    (one_le_freqGap_and_asymptoticFreqGap_of_int Int.cast_injective (fun n ↦ ⟨n, rfl⟩)).2
  let M : ℤ := 1 + ∑ s ∈ S, |s|
  have hsum_nn : 0 ≤ ∑ s ∈ S, |s| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnot1 : M ∉ S := fun hm ↦ by
    have hle : |M| ≤ ∑ s ∈ S, |s| := Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hm
    linarith [abs_of_pos (show 0 < M by linarith)]
  have hnot2 : M + 1 ∉ S := fun hm ↦ by
    have hle : |M + 1| ≤ ∑ s ∈ S, |s| := Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hm
    linarith [abs_of_pos (show 0 < M + 1 by linarith)]
  have hne : (⟨M + 1, hnot2⟩ : {k : ℤ // k ∉ S}) ≠ ⟨M, hnot1⟩ := fun h ↦ by
    have := congrArg Subtype.val h; linarith
  have hle := freqGap_le_of_ne (μ := fun i : {k : ℤ // k ∉ S} ↦ (i.1 : ℝ)) hne
  simpa [show ((M + 1 : ℤ) : ℝ) - (M : ℝ) = 1 by push_cast; ring] using hle

end FreqGap

/-! ### Complex exponentials on `L²([0, T], ℂ)` -/

section ExpIccZero

private lemma isFiniteMeasure_iccZero (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) := ⟨by simp⟩

/-- Unit modulus `‖exp (-i ξ t)‖ = 1` for real `ξ, t`. -/
theorem norm_exp_neg_I_mul_mul (ξ t : ℝ) :
    ‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show -Complex.I * (ξ : ℂ) * (t : ℂ) = ((-(ξ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Square-integrability of `t ↦ exp (-i ξ t)` on `[0, T]`. -/
theorem memLp_expIccZero (T : ℝ) (ξ : ℝ) :
    MemLp (fun t : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) 2
      (volume.restrict (Set.Icc 0 T)) := by
  have := isFiniteMeasure_iccZero T
  exact MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (Eventually.of_forall fun t ↦ (norm_exp_neg_I_mul_mul ξ t).le)

/-- The complex exponential `t ↦ exp (-i ξ t)` viewed as an element of
`Lp ℂ 2 (volume.restrict (Set.Icc 0 T))`. -/
def expIccZeroLp (T : ℝ) (ξ : ℝ) : Lp ℂ 2 (volume.restrict (Set.Icc 0 T)) :=
  (memLp_expIccZero T ξ).toLp _

/-- Definitional equation for `Fourier.expIccZeroLp`. -/
theorem expIccZeroLp_def (T : ℝ) (ξ : ℝ) :
    expIccZeroLp T ξ =
      (memLp_expIccZero T ξ).toLp
        (fun t : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) := by rfl

/-- Almost-everywhere evaluation of `Fourier.expIccZeroLp` on `[0, T]`. -/
theorem coeFn_expIccZeroLp (T : ℝ) (ξ : ℝ) :
    (expIccZeroLp T ξ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 T)]
      fun t : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) :=
  (memLp_expIccZero T ξ).coeFn_toLp

/-- Interval-integral representation of `⟪q, expIccZeroLp T ξ⟫_ℂ` for `0 ≤ T`. -/
theorem inner_right_expIccZeroLp {T : ℝ} (hT : 0 ≤ T) (ξ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) :
    ⟪q, expIccZeroLp T ξ⟫_ℂ =
      ∫ t in (0 : ℝ)..T,
        starRingEnd ℂ (q t) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expIccZeroLp T ξ] with t ht
  rw [ht, RCLike.inner_apply, mul_comm]

/-- Interval-integral representation of `⟪expIccZeroLp T ξ, q⟫_ℂ` for `0 ≤ T`. -/
theorem inner_left_expIccZeroLp {T : ℝ} (hT : 0 ≤ T) (ξ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) :
    ⟪expIccZeroLp T ξ, q⟫_ℂ =
      ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * q t := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expIccZeroLp T ξ] with t ht
  rw [ht, RCLike.inner_apply, ← Complex.exp_conj,
    show starRingEnd ℂ (-Complex.I * (ξ : ℂ) * (t : ℂ)) = Complex.I * (ξ : ℂ) * (t : ℂ) by simp,
    mul_comm]

/-- Squared `L²([0, T])` norm `‖expIccZeroLp T ξ‖ ^ 2 = T` for `0 ≤ T`. -/
@[simp, grind =]
theorem norm_expIccZeroLp_sq {T : ℝ} (hT : 0 ≤ T) (ξ : ℝ) :
    ‖expIccZeroLp T ξ‖ ^ 2 = T := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (expIccZeroLp T ξ), inner_left_expIccZeroLp hT,
    intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  have hint : (∫ t in Set.Icc 0 T,
      Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * (expIccZeroLp T ξ) t) =
      ∫ _ in Set.Icc 0 T, (1 : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expIccZeroLp T ξ] with t ht
    rw [ht, ← Complex.exp_add,
      show Complex.I * (ξ : ℂ) * (t : ℂ) + -Complex.I * (ξ : ℂ) * (t : ℂ) = 0 by ring,
      Complex.exp_zero]
  rw [hint, setIntegral_const, Complex.real_smul, mul_one, Real.volume_real_Icc_of_le hT, sub_zero]
  simp

/-- For `0 < T`, every complex exponential `expIccZeroLp T ξ` is nonzero in `L²([0, T], ℂ)`. -/
theorem expIccZeroLp_ne_zero {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    expIccZeroLp T ξ ≠ 0 := fun h ↦ by
  have hsq := norm_expIccZeroLp_sq hT.le ξ
  rw [h, norm_zero, zero_pow two_ne_zero] at hsq; linarith

/-- Squared `L²([0, T])` norm of `q` as an interval integral for `0 ≤ T`. -/
theorem norm_lp_iccZero_sq_eq_intervalIntegral {T : ℝ} (hT : 0 ≤ T)
    (q : Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) :
    ‖q‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖q t‖ ^ 2 := by
  have hre := congrArg (RCLike.re (K := ℂ)) (MeasureTheory.L2.inner_def q q)
  rw [← integral_re (MeasureTheory.L2.integrable_inner q q), inner_self_eq_norm_sq] at hre
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, hre]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (q t))

/-- Almost-everywhere evaluation of a finite linear combination of `expIccZeroLp T (μ i)` on
`[0, T]`. -/
theorem coeFn_sum_expIccZeroLp {ι : Type*} (T : ℝ) (μ : ι → ℝ) (F : Finset ι) (c : ι → ℂ) :
    ((∑ i ∈ F, c i • expIccZeroLp T (μ i) : Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Icc 0 T)]
      fun t : ℝ ↦ ∑ i ∈ F, c i * Complex.exp (-Complex.I * (μ i : ℂ) * (t : ℂ)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Icc 0 T))] with t ht; simpa using ht
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • expIccZeroLp T (μ a))
      (∑ i ∈ s, c i • expIccZeroLp T (μ i)), Lp.coeFn_smul (c a) (expIccZeroLp T (μ a)),
      coeFn_expIccZeroLp T (μ a), ih] with t hadd hsmul hexp hih
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hexp, hih]

/-- Interval-integral formula for `‖∑ i ∈ F, c i • expIccZeroLp T (μ i)‖ ^ 2` when `0 ≤ T`. -/
theorem norm_sum_expIccZeroLp_sq_eq_intervalIntegral {ι : Type*} {T : ℝ} (hT : 0 ≤ T)
    (μ : ι → ℝ) (F : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ F, c i • expIccZeroLp T (μ i)‖ ^ 2 =
      ∫ t in (0 : ℝ)..T,
        ‖∑ i ∈ F, c i * Complex.exp (-Complex.I * (μ i : ℂ) * (t : ℂ))‖ ^ 2 := by
  rw [norm_lp_iccZero_sq_eq_intervalIntegral hT, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sum_expIccZeroLp T μ F c] with t ht; rw [ht]

end ExpIccZero

/-! ### Cosine-kernel estimates, separated Bessel bound, and Ingham's theorem -/

section ClassicalIngham

private def inghamCosKernel (ξ : ℝ) : ℂ :=
  ∫ t in -Real.pi..Real.pi, (Real.cos (t / 2) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))

private lemma inghamCosKernel_eq {ξ : ℝ} (hξ : 1 - 4 * ξ ^ 2 ≠ 0) :
    inghamCosKernel ξ = (4 * Real.cos (Real.pi * ξ) : ℂ) / ((1 - 4 * ξ ^ 2 : ℝ) : ℂ) := by
  have hden : ((1 - 4 * ξ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  let G : ℝ → ℂ := fun t ↦ 2 * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
    ((Real.sin (t / 2) : ℂ) + 2 * Complex.I * (ξ : ℂ) * (Real.cos (t / 2) : ℂ)) /
    ((1 - 4 * ξ ^ 2 : ℝ) : ℂ)
  have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt G ((Real.cos (t / 2) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) t :=
    fun t _ ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ)))
          ((Complex.I * (ξ : ℂ)) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) t := by
        simpa [mul_comm] using
          ((hasDerivAt_id' t).ofReal_comp.const_mul (Complex.I * (ξ : ℂ))).cexp
      have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin (s / 2) : ℂ))
          ((Real.cos (t / 2) / 2 : ℝ) : ℂ) t := by
        rw [show Real.cos (t / 2) / 2 = Real.cos (t / 2) * (1 / 2) by ring]
        exact (((hasDerivAt_id' t).div_const 2).sin).ofReal_comp
      have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos (s / 2) : ℂ))
          ((-Real.sin (t / 2) / 2 : ℝ) : ℂ) t := by
        rw [show -Real.sin (t / 2) / 2 = -Real.sin (t / 2) * (1 / 2) by ring]
        exact (((hasDerivAt_id' t).div_const 2).cos).ofReal_comp
      have htrig : HasDerivAt
          (fun s : ℝ ↦ (Real.sin (s / 2) : ℂ) + 2 * Complex.I * (ξ : ℂ) * (Real.cos (s / 2) : ℂ))
          (((Real.cos (t / 2) / 2 : ℝ) : ℂ) +
            2 * Complex.I * (ξ : ℂ) * ((-Real.sin (t / 2) / 2 : ℝ) : ℂ)) t :=
        hsin.add (hcos.const_mul (2 * Complex.I * (ξ : ℂ)))
      have hprod := ((hexp.const_mul 2).mul htrig).div_const ((1 - 4 * ξ ^ 2 : ℝ) : ℂ)
      convert hprod using 1
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      rw [eq_div_iff hden]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_neg]
      linear_combination -4 * (ξ : ℂ) ^ 2 * (Real.cos (t / 2) : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * hI2
  rw [inghamCosKernel, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [G, neg_div, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_neg, Real.cos_neg,
    Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, mul_zero, add_zero]
  have hcos_pi : Complex.exp (Complex.I * (ξ : ℂ) * (Real.pi : ℂ)) +
      Complex.exp (Complex.I * (ξ : ℂ) * -(Real.pi : ℂ)) = 2 * (Real.cos (Real.pi * ξ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos,
      show Complex.I * (ξ : ℂ) * (Real.pi : ℂ) = ((Real.pi * ξ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show Complex.I * (ξ : ℂ) * -(Real.pi : ℂ) = -((Real.pi * ξ : ℝ) : ℂ) * Complex.I by
        push_cast; ring]; ring
  rw [← sub_div, show 2 * Complex.exp (Complex.I * (ξ : ℂ) * (Real.pi : ℂ)) * 1 -
      2 * Complex.exp (Complex.I * (ξ : ℂ) * -(Real.pi : ℂ)) * (-1) =
      2 * (Complex.exp (Complex.I * (ξ : ℂ) * (Real.pi : ℂ)) +
        Complex.exp (Complex.I * (ξ : ℂ) * -(Real.pi : ℂ))) by ring, hcos_pi]
  congr 1; ring

private lemma inghamCosKernel_zero : inghamCosKernel 0 = 4 := by
  rw [inghamCosKernel_eq (by norm_num)]; norm_num

private lemma norm_inghamCosKernel_le {ξ : ℝ} (hξ : 1 / 2 < |ξ|) :
    ‖inghamCosKernel ξ‖ ≤ 4 / (4 * ξ ^ 2 - 1) := by
  have hsq : 1 / 4 < ξ ^ 2 := by
    have h : |(1 / 2 : ℝ)| < |ξ| := by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [sq_lt_sq.mpr h]
  have hpos : 0 < 4 * ξ ^ 2 - 1 := by linarith
  rw [inghamCosKernel_eq (by linarith), norm_div, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    show |1 - 4 * ξ ^ 2| = 4 * ξ ^ 2 - 1 by rw [← abs_neg, neg_sub, abs_of_pos hpos]]
  exact div_le_div_of_nonneg_right (by linarith [Real.abs_cos_le_one (Real.pi * ξ)]) hpos.le

private lemma sum_partial_fraction_odd_le (N : ℕ) :
    (∑ k ∈ Finset.Ico 1 N, (1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ) + 1))) ≤ 1 := by
  have htel : ∀ M : ℕ, (∑ k ∈ Finset.Ico 1 (M + 1),
      (1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ) + 1))) = 1 - 1 / (2 * (M : ℝ) + 1) := fun M ↦ by
    induction M with
    | zero => simp
    | succ r ihr => rw [Finset.sum_Ico_succ_top (by omega), ihr]; push_cast; ring
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; exact zero_le_one
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [htel M]; linarith [show 0 ≤ 1 / (2 * (M : ℝ) + 1) by positivity]

private lemma strictMono_gaps_fin {N : ℕ} {g : Fin N → ℝ} {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁)
    (hstep : ∀ r : Fin N, (hr : r.1 + 1 < N) → γ₁ ≤ g ⟨r.1 + 1, hr⟩ - g r)
    (m n : Fin N) : (|(m.1 : ℤ) - (n.1 : ℤ)| : ℝ) * γ₁ ≤ |g m - g n| := by
  have hle_case : ∀ a b : Fin N, a.1 ≤ b.1 → ((b.1 - a.1 : ℕ) : ℝ) * γ₁ ≤ g b - g a := by
    intro a b hab; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have hab_eq : a = b := Fin.ext (by omega)
      subst hab_eq; simp
    | succ d ih =>
      have hlt_b : a.1 + d < N := by linarith [b.isLt]
      let b' : Fin N := ⟨a.1 + d, hlt_b⟩
      have h1 := ih b' (Nat.le_add_right a.1 d) rfl
      have hlt_b1 : b'.1 + 1 < N := by change a.1 + d + 1 < N; linarith [b.isLt]
      have h2 := hstep b' hlt_b1
      rw [(Fin.ext (by change a.1 + d + 1 = b.1; omega) : (⟨b'.1 + 1, hlt_b1⟩ : Fin N) = b)] at h2
      rw [show b'.1 - a.1 = d from Nat.add_sub_cancel_left a.1 d] at h1
      rw [show b.1 - a.1 = d + 1 by omega]; push_cast; linarith
  rcases le_total n.1 m.1 with hnm | hmn
  · have h1 := hle_case n m hnm
    have hz : |(m.1 : ℤ) - (n.1 : ℤ)| = ((m.1 - n.1 : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by omega), Int.ofNat_sub hnm]
    rw [show (|(m.1 : ℤ) - (n.1 : ℤ)| : ℝ) = ((m.1 - n.1 : ℕ) : ℝ) by exact_mod_cast hz,
      abs_of_nonneg ((mul_nonneg (Nat.cast_nonneg _) hγ₁).trans h1)]; exact h1
  · have h1 := hle_case m n hmn
    have hz : |(m.1 : ℤ) - (n.1 : ℤ)| = ((n.1 - m.1 : ℕ) : ℤ) := by
      rw [← abs_neg, neg_sub, abs_of_nonneg (by omega), Int.ofNat_sub hmn]
    rw [show (|(m.1 : ℤ) - (n.1 : ℤ)| : ℝ) = ((n.1 - m.1 : ℕ) : ℝ) by exact_mod_cast hz,
      ← abs_neg (g m - g n), neg_sub,
      abs_of_nonneg ((mul_nonneg (Nat.cast_nonneg _) hγ₁).trans h1)]; exact h1

private lemma ingham_cos_weighted_bounds {ι : Type*} (F : Finset ι) (d : ι → ℂ) (ν : ι → ℝ)
    {γ₁ : ℝ} (hγ₁ : 1 < γ₁) (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → γ₁ ≤ |ν i - ν j|) :
    4 * (1 - 1 / γ₁ ^ 2) * (∑ i ∈ F, ‖d i‖ ^ 2) ≤
        (∫ t in -Real.pi..Real.pi,
          Real.cos (t / 2) *
            ‖∑ i ∈ F, d i * Complex.exp (-Complex.I * (ν i : ℂ) * (t : ℂ))‖ ^ 2) ∧
      (∫ t in -Real.pi..Real.pi,
        Real.cos (t / 2) *
          ‖∑ i ∈ F, d i * Complex.exp (-Complex.I * (ν i : ℂ) * (t : ℂ))‖ ^ 2) ≤
        4 * (1 + 1 / γ₁ ^ 2) * (∑ i ∈ F, ‖d i‖ ^ 2) := by
  classical
  have hinj : Set.InjOn ν F := fun i hi j hj hij ↦ by
    by_contra hne; have h := hsep i hi j hj hne; rw [hij, sub_self, abs_zero] at h; linarith
  let N := F.card; let A : Finset ℝ := F.image ν
  have hcardA : A.card = N := Finset.card_image_of_injOn hinj
  let emb : Fin N ↪o ℝ := A.orderEmbOfFin hcardA
  have hmemA : ∀ m : Fin N, emb m ∈ A := fun m ↦ A.orderEmbOfFin_mem hcardA m
  let idx : Fin N → ι := fun m ↦ Classical.choose (Finset.mem_image.mp (hmemA m))
  have hidx_mem : ∀ m : Fin N, idx m ∈ F :=
    fun m ↦ (Classical.choose_spec (Finset.mem_image.mp (hmemA m))).1
  have hν_idx : ∀ m : Fin N, ν (idx m) = emb m :=
    fun m ↦ (Classical.choose_spec (Finset.mem_image.mp (hmemA m))).2
  have hidx_inj : Function.Injective idx := fun m n hmn ↦
    emb.injective (by rw [← hν_idx m, ← hν_idx n, hmn])
  have himg_idx : Finset.univ.image idx = F := Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ by obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx; exact hidx_mem m)
    (by rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin])
  have hsum_d : ∑ i ∈ F, ‖d i‖ ^ 2 = ∑ m : Fin N, ‖d (idx m)‖ ^ 2 := by
    rw [← himg_idx, Finset.sum_image fun _ _ _ _ hmn ↦ hidx_inj hmn]
  have hsum_exp : ∀ t : ℝ, (∑ i ∈ F, d i * Complex.exp (-Complex.I * (ν i : ℂ) * (t : ℂ))) =
      ∑ m : Fin N, d (idx m) * Complex.exp (-Complex.I * (emb m : ℂ) * (t : ℂ)) := fun t ↦ by
    rw [← himg_idx, Finset.sum_image fun _ _ _ _ hmn ↦ hidx_inj hmn]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hν_idx m]
  simp_rw [hsum_d, hsum_exp]
  let c : Fin N → ℂ := fun m ↦ d (idx m)
  change 4 * (1 - 1 / γ₁ ^ 2) * (∑ m : Fin N, ‖c m‖ ^ 2) ≤
      (∫ t in -Real.pi..Real.pi, Real.cos (t / 2) *
        ‖∑ m : Fin N, c m * Complex.exp (-Complex.I * (emb m : ℂ) * (t : ℂ))‖ ^ 2) ∧
    (∫ t in -Real.pi..Real.pi, Real.cos (t / 2) *
      ‖∑ m : Fin N, c m * Complex.exp (-Complex.I * (emb m : ℂ) * (t : ℂ))‖ ^ 2) ≤
      4 * (1 + 1 / γ₁ ^ 2) * (∑ m : Fin N, ‖c m‖ ^ 2)
  have hgap_all : ∀ m n : Fin N, (|(m.1 : ℤ) - (n.1 : ℤ)| : ℝ) * γ₁ ≤ |emb m - emb n| :=
    strictMono_gaps_fin (by linarith) fun r hr ↦ by
      let r' : Fin N := ⟨r.1 + 1, hr⟩
      have hlt : emb r < emb r' := emb.strictMono (Nat.lt_succ_self r.1)
      have hs := hsep (idx r') (hidx_mem r') (idx r) (hidx_mem r) fun h ↦ by
        have := congrArg ν h; rw [hν_idx, hν_idx] at this; linarith
      rwa [hν_idx, hν_idx, abs_of_pos (sub_pos.mpr hlt)] at hs
  let S : ℝ := ∑ m : Fin N, ‖c m‖ ^ 2
  let R : ℝ := ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m,
    (starRingEnd ℂ (c m) * c n * inghamCosKernel (emb m - emb n)).re
  have hint_expand : (∫ t in -Real.pi..Real.pi, Real.cos (t / 2) *
      ‖∑ m : Fin N, c m * Complex.exp (-Complex.I * (emb m : ℂ) * (t : ℂ))‖ ^ 2) = 4 * S + R := by
    have hpt : ∀ t : ℝ, Real.cos (t / 2) *
        ‖∑ m : Fin N, c m * Complex.exp (-Complex.I * (emb m : ℂ) * (t : ℂ))‖ ^ 2 =
        ∑ m : Fin N, ∑ n : Fin N, (starRingEnd ℂ (c m) * c n * ((Real.cos (t / 2) : ℂ) *
          Complex.exp (Complex.I * ((emb m - emb n : ℝ) : ℂ) * (t : ℂ)))).re := fun t ↦ by
      have hre := congrArg Complex.re
        (Complex.conj_mul' (∑ m : Fin N, c m * Complex.exp (-Complex.I * (emb m : ℂ) * (t : ℂ))))
      rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
      rw [← hre, ← Complex.re_ofReal_mul, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1; rw [map_mul, ← Complex.exp_conj,
        show starRingEnd ℂ (-Complex.I * (emb m : ℂ) * (t : ℂ)) =
          Complex.I * (emb m : ℂ) * (t : ℂ) by simp]
      calc (Real.cos (t / 2) : ℂ) *
            ((starRingEnd ℂ (c m) * Complex.exp (Complex.I * (emb m : ℂ) * (t : ℂ))) *
              (c n * Complex.exp (-Complex.I * (emb n : ℂ) * (t : ℂ))))
          = starRingEnd ℂ (c m) * c n * ((Real.cos (t / 2) : ℂ) *
              (Complex.exp (Complex.I * (emb m : ℂ) * (t : ℂ)) *
                Complex.exp (-Complex.I * (emb n : ℂ) * (t : ℂ)))) := by ring
        _ = starRingEnd ℂ (c m) * c n * ((Real.cos (t / 2) : ℂ) *
              Complex.exp (Complex.I * ((emb m - emb n : ℝ) : ℂ) * (t : ℂ))) := by
              rw [← Complex.exp_add]; congr 3; push_cast; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    have hinner : ∀ m : Fin N, (∫ t in -Real.pi..Real.pi, ∑ n : Fin N,
        (starRingEnd ℂ (c m) * c n * ((Real.cos (t / 2) : ℂ) *
          Complex.exp (Complex.I * ((emb m - emb n : ℝ) : ℂ) * (t : ℂ)))).re) =
        4 * ‖c m‖ ^ 2 + ∑ n ∈ Finset.univ.erase m,
          (starRingEnd ℂ (c m) * c n * inghamCosKernel (emb m - emb n)).re := fun m ↦ by
      rw [intervalIntegral.integral_finsetSum fun _ _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _]
      have hterm : ∀ n : Fin N, (∫ t in -Real.pi..Real.pi,
          (starRingEnd ℂ (c m) * c n * ((Real.cos (t / 2) : ℂ) *
            Complex.exp (Complex.I * ((emb m - emb n : ℝ) : ℂ) * (t : ℂ)))).re) =
          (starRingEnd ℂ (c m) * c n * inghamCosKernel (emb m - emb n)).re := fun n ↦ by
        have hcont : Continuous (fun t : ℝ ↦ (starRingEnd ℂ (c m) * c n) *
          ((Real.cos (t / 2) : ℂ) *
            Complex.exp (Complex.I * ((emb m - emb n : ℝ) : ℂ) * (t : ℂ)))) := by fun_prop
        have hre_int := Complex.reCLM.intervalIntegral_comp_comm
          (hcont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
        change (∫ t in -Real.pi..Real.pi, ((starRingEnd ℂ (c m) * c n) * ((Real.cos (t / 2) : ℂ) *
          Complex.exp (Complex.I * ((emb m - emb n : ℝ) : ℂ) * (t : ℂ)))).re) =
          (∫ t in -Real.pi..Real.pi, (starRingEnd ℂ (c m) * c n) * ((Real.cos (t / 2) : ℂ) *
            Complex.exp (Complex.I * ((emb m - emb n : ℝ) : ℂ) * (t : ℂ)))).re at hre_int
        rw [hre_int, intervalIntegral.integral_const_mul, inghamCosKernel]
      simp_rw [hterm]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      congr 1; rw [sub_self, inghamCosKernel_zero, Complex.conj_mul' (c m)]; norm_cast; ring
    simp_rw [hinner]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrow : ∀ m : Fin N,
      (∑ n ∈ Finset.univ.erase m, ‖inghamCosKernel (emb m - emb n)‖) ≤ 4 / γ₁ ^ 2 := fun m ↦ by
    let g_pf : ℕ → ℝ := fun k ↦ (2 / γ₁ ^ 2) * (1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ) + 1))
    have hpt_bound : ∀ n ∈ Finset.univ.erase m,
        ‖inghamCosKernel (emb m - emb n)‖ ≤ g_pf (Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ))) :=
      fun n hn ↦ by
        have hne_mn : m ≠ n := (Finset.ne_of_mem_erase hn).symm
        set k : ℕ := Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ))
        have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr fun h ↦
          hne_mn (Fin.ext (by omega)))
        have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        have habs_cast : (|(m.1 : ℤ) - (n.1 : ℤ)| : ℝ) = (k : ℝ) := by
          have hz : |(m.1 : ℤ) - (n.1 : ℤ)| = (k : ℤ) := Int.abs_eq_natAbs _
          exact_mod_cast hz
        have hξ_ge : (k : ℝ) * γ₁ ≤ |emb m - emb n| := by
          have hg := hgap_all m n; rwa [habs_cast] at hg
        have hk_ker := norm_inghamCosKernel_le (by nlinarith : 1 / 2 < |emb m - emb n|)
        have hden_ge : γ₁ ^ 2 * (4 * (k : ℝ) ^ 2 - 1) ≤ 4 * (emb m - emb n) ^ 2 - 1 := by
          have hsq_le : ((k : ℝ) * γ₁) ^ 2 ≤ (emb m - emb n) ^ 2 :=
            sq_abs (emb m - emb n) ▸ pow_le_pow_left₀ (by positivity) hξ_ge 2
          nlinarith
        have hpf : 4 / (γ₁ ^ 2 * (4 * (k : ℝ) ^ 2 - 1)) = g_pf k := by
          dsimp [g_pf]
          have h2k1 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
          have h2k2 : 2 * (k : ℝ) + 1 ≠ 0 := by linarith
          have hγ0 : γ₁ ^ 2 ≠ 0 := by positivity
          rw [show (4 * (k : ℝ) ^ 2 - 1) = (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1) by ring]
          field_simp [h2k1, h2k2, hγ0]; ring
        exact hk_ker.trans ((div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by positivity) (by nlinarith)) hden_ge).trans_eq hpf)
    let S_lt : Finset (Fin N) := (Finset.univ.erase m).filter (fun n ↦ n.1 < m.1)
    let S_gt : Finset (Fin N) := (Finset.univ.erase m).filter (fun n ↦ m.1 < n.1)
    have hunion : Finset.univ.erase m = S_lt ∪ S_gt := by
      ext n; simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true]
      refine ⟨fun hne ↦ ?_, fun h ↦ by rcases h with ⟨hne, _⟩ | ⟨hne, _⟩ <;> exact hne⟩
      rcases lt_trichotomy n.1 m.1 with hlt | heq | hgt
      · exact Or.inl ⟨hne, hlt⟩
      · exact absurd (Fin.ext heq) hne
      · exact Or.inr ⟨hne, hgt⟩
    have hdisj : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2; omega
    have hg_nonneg : ∀ k ∈ Finset.Ico 1 N, 0 ≤ g_pf k := fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith)))
    have hsub_sum : ∀ f_dir : Fin N → ℕ, (S_dir : Finset (Fin N)) →
        (∀ n ∈ S_dir, Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ)) = f_dir n) →
        Set.InjOn f_dir S_dir → S_dir.image f_dir ⊆ Finset.Ico 1 N →
        (∑ n ∈ S_dir, g_pf (Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ)))) ≤ 2 / γ₁ ^ 2 :=
      fun f_dir S_dir hf_eq hinj_dir hsub_dir ↦ by
        rw [Finset.sum_congr rfl fun n hn ↦ by rw [hf_eq n hn], ← Finset.sum_image hinj_dir]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_dir fun k hk _ ↦ hg_nonneg k hk).trans ?_
        dsimp [g_pf]; rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_partial_fraction_odd_le N)
          (by positivity)).trans_eq (mul_one _)
    have hlt_le := hsub_sum (fun n ↦ m.1 - n.1) S_lt
      (fun n hn ↦ by have := (Finset.mem_filter.mp hn).2; omega)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        have := (Finset.mem_filter.mp hn₁).2; have := (Finset.mem_filter.mp hn₂).2
        dsimp only at heq; exact Fin.ext (by omega))
      (fun k hk ↦ by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        have := (Finset.mem_filter.mp hn).2; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hgt_le := hsub_sum (fun n ↦ n.1 - m.1) S_gt
      (fun n hn ↦ by have := (Finset.mem_filter.mp hn).2; omega)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        have := (Finset.mem_filter.mp hn₁).2; have := (Finset.mem_filter.mp hn₂).2
        dsimp only at heq; exact Fin.ext (by omega))
      (fun k hk ↦ by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        have := (Finset.mem_filter.mp hn).2; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    calc ∑ n ∈ Finset.univ.erase m, ‖inghamCosKernel (emb m - emb n)‖
        ≤ ∑ n ∈ Finset.univ.erase m, g_pf (Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ))) :=
          Finset.sum_le_sum hpt_bound
      _ = (∑ n ∈ S_lt, g_pf (Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ)))) +
            (∑ n ∈ S_gt, g_pf (Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ)))) := by
          rw [hunion, Finset.sum_union hdisj]
      _ ≤ 2 / γ₁ ^ 2 + 2 / γ₁ ^ 2 := add_le_add hlt_le hgt_le
      _ = 4 / γ₁ ^ 2 := by ring
  have hsymm : ∀ x : ℝ, ‖inghamCosKernel (-x)‖ = ‖inghamCosKernel x‖ := fun x ↦ by
    by_cases hx : 1 - 4 * x ^ 2 = 0
    · have hsub := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
        (fun t : ℝ ↦ (Real.cos (t / 2) : ℂ) * Complex.exp (Complex.I * ((-x : ℝ) : ℂ) * (t : ℂ)))
      simp only [neg_neg, neg_div, Real.cos_neg] at hsub
      have heq : inghamCosKernel (-x) = inghamCosKernel x := by
        rw [inghamCosKernel, ← hsub, inghamCosKernel]
        exact intervalIntegral.integral_congr fun t _ ↦ by congr 2; push_cast; ring
      rw [heq]
    · rw [inghamCosKernel_eq (by simpa using hx), inghamCosKernel_eq hx, mul_neg, Real.cos_neg,
        neg_sq]
  have habsR : |R| ≤ (4 / γ₁ ^ 2) * S := by
    have herase : ∀ a : Fin N, ∀ g : Fin N → ℝ,
        ∑ b ∈ Finset.univ.erase a, g b = ∑ b : Fin N, if b = a then 0 else g b := fun a g ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ if b = a then 0 else g b) (Finset.mem_univ a)]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun b hb ↦ by simp [Finset.ne_of_mem_erase hb]
    have hswap : (∑ m : Fin N, ∑ n ∈ Finset.univ.erase m,
        ‖c n‖ ^ 2 * ‖inghamCosKernel (emb n - emb m)‖) =
        ∑ n : Fin N, ‖c n‖ ^ 2 * ∑ m ∈ Finset.univ.erase n,
          ‖inghamCosKernel (emb n - emb m)‖ := by
      calc _ = ∑ m : Fin N, ∑ n : Fin N,
              if n = m then 0 else ‖c n‖ ^ 2 * ‖inghamCosKernel (emb n - emb m)‖ :=
            Finset.sum_congr rfl fun m _ ↦ herase m _
        _ = ∑ n : Fin N, ∑ m : Fin N,
              if m = n then 0 else ‖c n‖ ^ 2 * ‖inghamCosKernel (emb n - emb m)‖ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
        _ = ∑ n : Fin N, ‖c n‖ ^ 2 * ∑ m ∈ Finset.univ.erase n,
              ‖inghamCosKernel (emb n - emb m)‖ :=
            Finset.sum_congr rfl fun n _ ↦ by rw [← herase n, Finset.mul_sum]
    calc |R| ≤ ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m,
            ‖c m‖ * ‖c n‖ * ‖inghamCosKernel (emb m - emb n)‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              (Complex.abs_re_le_norm _).trans_eq (by simp)))
      _ ≤ ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m,
            ((1 / 2) * (‖c m‖ ^ 2 * ‖inghamCosKernel (emb m - emb n)‖) +
              (1 / 2) * (‖c n‖ ^ 2 * ‖inghamCosKernel (emb n - emb m)‖)) :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ by
            have hkn : ‖inghamCosKernel (emb n - emb m)‖ = ‖inghamCosKernel (emb m - emb n)‖ := by
              rw [show emb n - emb m = -(emb m - emb n) by ring, hsymm]
            nlinarith [two_mul_le_add_sq ‖c m‖ ‖c n‖, norm_nonneg (inghamCosKernel (emb m - emb n))]
      _ = ∑ m : Fin N, ‖c m‖ ^ 2 * ∑ n ∈ Finset.univ.erase m,
            ‖inghamCosKernel (emb m - emb n)‖ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hswap]; ring
      _ ≤ ∑ m : Fin N, ‖c m‖ ^ 2 * (4 / γ₁ ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hrow m) (sq_nonneg _)
      _ = (4 / γ₁ ^ 2) * S := by rw [← Finset.sum_mul, mul_comm]
  rw [hint_expand]
  obtain ⟨hR1, hR2⟩ := abs_le.mp habsR
  have hS1 : 4 * (1 - 1 / γ₁ ^ 2) * S = 4 * S - (4 / γ₁ ^ 2) * S := by ring
  have hS2 : 4 * (1 + 1 / γ₁ ^ 2) * S = 4 * S + (4 / γ₁ ^ 2) * S := by ring
  exact ⟨by change 4 * (1 - 1 / γ₁ ^ 2) * S ≤ 4 * S + R; linarith,
    by change 4 * S + R ≤ 4 * (1 + 1 / γ₁ ^ 2) * S; linarith⟩

private lemma integral_exp_sum_sq_affine {ι : Type*} {a b s T : ℝ} (hs : s ≠ 0)
    (hsa : s * a + T / 2 = 0) (hsb : s * b + T / 2 = T) (μ : ι → ℝ) (F : Finset ι) (c : ι → ℂ) :
    (∫ t in (0 : ℝ)..T,
      ‖∑ i ∈ F, c i * Complex.exp (-Complex.I * (μ i : ℂ) * (t : ℂ))‖ ^ 2) =
    s * ∫ u in a..b,
      ‖∑ i ∈ F, (c i * Complex.exp (-Complex.I * (μ i : ℂ) * ((T / 2 : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * ((s * μ i : ℝ) : ℂ) * (u : ℂ))‖ ^ 2 := by
  have hcomp := intervalIntegral.integral_comp_mul_add (a := a) (b := b)
    (f := fun t : ℝ ↦ ‖∑ i ∈ F, c i * Complex.exp (-Complex.I * (μ i : ℂ) * (t : ℂ))‖ ^ 2)
    hs (T / 2)
  rw [hsa, hsb, smul_eq_mul] at hcomp
  have hmul : s * (∫ u in a..b,
      ‖∑ i ∈ F, c i * Complex.exp (-Complex.I * (μ i : ℂ) * ((s * u + T / 2 : ℝ) : ℂ))‖ ^ 2) =
      ∫ t in (0 : ℝ)..T,
        ‖∑ i ∈ F, c i * Complex.exp (-Complex.I * (μ i : ℂ) * (t : ℂ))‖ ^ 2 := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [← hmul]; congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc (c i), ← Complex.exp_add]; congr 2; push_cast; ring

/-- Uniform finite-sum upper synthesis bound on `L²([0, T], ℂ)` for any `δ`-separated real
frequency family (`0 < T`, `0 < δ`): with `L = 2 * T + 4 * π / δ`,
`‖∑ i ∈ F, c i • expIccZeroLp T (μ i)‖ ^ 2 ≤ (4 * √2 * L / π) * ∑ i ∈ F, ‖c i‖ ^ 2`. -/
theorem norm_sum_expIccZeroLp_sq_le_of_sep {ι : Type*} {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    {μ : ι → ℝ} (hsep : ∀ i j : ι, i ≠ j → δ ≤ |μ i - μ j|) (F : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ F, c i • expIccZeroLp T (μ i)‖ ^ 2 ≤
      (4 * √2 * (2 * T + 4 * Real.pi / δ) / Real.pi) * ∑ i ∈ F, ‖c i‖ ^ 2 := by
  set L : ℝ := 2 * T + 4 * Real.pi / δ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL_gt_2T : 2 * T < L := by
    dsimp [L]; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hpi) hδ]
  have hL_pos : 0 < L := by linarith
  set s : ℝ := L / (2 * Real.pi)
  have hs_pos : 0 < s := by positivity
  set γ₁ : ℝ := s * δ
  have hγ₁_gt_two : 2 < γ₁ := by
    have hcalc : (2 * T + 4 * Real.pi / δ) / (2 * Real.pi) * δ = T * δ / Real.pi + 2 := by
      field_simp [hpi.ne', hδ.ne']; ring
    dsimp [γ₁, s, L]; rw [hcalc]; linarith [div_pos (mul_pos hT hδ) hpi]
  let a : ℝ := -Real.pi * T / L; let b : ℝ := Real.pi * T / L
  have hab : a ≤ b := div_le_div_of_nonneg_right (by nlinarith) hL_pos.le
  have hb_le : b ≤ Real.pi / 2 := (div_le_div_iff₀ hL_pos two_pos).mpr (by nlinarith)
  have ha_ge : -Real.pi / 2 ≤ a := (div_le_div_iff₀ two_pos hL_pos).mpr (by nlinarith)
  let ν : ι → ℝ := fun i ↦ s * μ i
  let d : ι → ℂ := fun i ↦ c i * Complex.exp (-Complex.I * (μ i : ℂ) * ((T / 2 : ℝ) : ℂ))
  have hd_sum : ∑ i ∈ F, ‖d i‖ ^ 2 = ∑ i ∈ F, ‖c i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp [d]; rw [norm_mul, norm_exp_neg_I_mul_mul, mul_one]
  have hν_sep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → γ₁ ≤ |ν i - ν j| := fun i _ j _ hij ↦ by
    dsimp [ν, γ₁]; rw [← mul_sub, abs_mul, abs_of_pos hs_pos]
    exact mul_le_mul_of_nonneg_left (hsep i j hij) hs_pos.le
  have hchange := integral_exp_sum_sq_affine (a := a) (b := b) (T := T) hs_pos.ne'
    (by dsimp [s, a]; field_simp [hpi.ne', hL_pos.ne']; ring)
    (by dsimp [s, b]; field_simp [hpi.ne', hL_pos.ne']; ring) μ F c
  let P : ℝ → ℝ := fun u ↦ ‖∑ i ∈ F, d i * Complex.exp (-Complex.I * (ν i : ℂ) * (u : ℂ))‖ ^ 2
  have hcos_ge : ∀ u ∈ Set.Icc a b, √2 / 2 ≤ Real.cos (u / 2) := fun u hu ↦ by
    rw [← Real.cos_pi_div_four]
    rcases le_total 0 (u / 2) with h0 | h0
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith [hu.2, hb_le])
    · rw [← Real.cos_neg (u / 2)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
        (by linarith [hu.1, ha_ge])
  have hab_le_cos : (∫ u in a..b, P u) ≤
      √2 * ∫ u in -Real.pi..Real.pi, Real.cos (u / 2) * P u := by
    have h1 : (∫ u in a..b, P u) ≤ √2 * ∫ u in a..b, Real.cos (u / 2) * P u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu ↦ ?_
      have hrt2 : √2 * (√2 / 2) = 1 := by
        rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num), div_self two_ne_zero]
      calc P u = √2 * ((√2 / 2) * P u) := by linear_combination -P u * hrt2
        _ ≤ √2 * (Real.cos (u / 2) * P u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcos_ge u hu) (sq_nonneg _))
            (Real.sqrt_nonneg 2)
    have h2 : (∫ u in a..b, Real.cos (u / 2) * P u) ≤
        ∫ u in -Real.pi..Real.pi, Real.cos (u / 2) * P u := by
      refine intervalIntegral.integral_mono_interval (by linarith [ha_ge]) hab (by linarith [hb_le])
        ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 2))
  have hker_up := (ingham_cos_weighted_bounds F d ν (by linarith) hν_sep).2
  rw [hd_sum] at hker_up
  have h1γ : 1 + 1 / γ₁ ^ 2 ≤ 2 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by nlinarith : 4 ≤ γ₁ ^ 2)]
  rw [norm_sum_expIccZeroLp_sq_eq_intervalIntegral hT.le, hchange]
  calc s * ∫ u in a..b, P u
      ≤ s * (√2 * ∫ u in -Real.pi..Real.pi, Real.cos (u / 2) * P u) :=
        mul_le_mul_of_nonneg_left hab_le_cos hs_pos.le
    _ ≤ s * (√2 * (4 * (1 + 1 / γ₁ ^ 2) * ∑ i ∈ F, ‖c i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hker_up (Real.sqrt_nonneg 2)) hs_pos.le
    _ ≤ s * (√2 * (4 * 2 * ∑ i ∈ F, ‖c i‖ ^ 2)) := by gcongr
    _ = (4 * √2 * L / Real.pi) * ∑ i ∈ F, ‖c i‖ ^ 2 := by dsimp [s]; field_simp [hpi.ne']

/-- Any `δ`-separated real frequency family (`0 < T`, `0 < δ`) generates a
`(4 * √2 * (2 * T + 4 * π / δ) / π)`-Bessel family in `L²([0, T], ℂ)`. -/
theorem isBesselFamily_expIccZeroLp_of_sep {ι : Type*} {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    {μ : ι → ℝ} (hsep : ∀ i j : ι, i ≠ j → δ ≤ |μ i - μ j|) :
    InnerProductSpace.IsBesselFamily ℂ (fun i ↦ expIccZeroLp T (μ i))
      (4 * √2 * (2 * T + 4 * Real.pi / δ) / Real.pi) := by
  set B : ℝ := 4 * √2 * (2 * T + 4 * Real.pi / δ) / Real.pi
  have hB_pos : 0 < B := by have := Real.pi_pos; dsimp [B]; positivity
  rw [← Real.sq_sqrt hB_pos.le]
  refine InnerProductSpace.isBesselFamily_of_finset_synthesis_bound fun F c ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact (Real.sqrt_le_sqrt (norm_sum_expIccZeroLp_sq_le_of_sep hT hδ hsep F c)).trans_eq
    (Real.sqrt_mul hB_pos.le _)

/-- Every frequency family with `0 < freqGap μ` admits a uniform positive separation `δ > 0`. -/
theorem exists_pos_sep_of_freqGap_pos {ι : Type*} {μ : ι → ℝ} (hγ : 0 < freqGap μ) :
    ∃ δ > 0, ∀ i j : ι, i ≠ j → δ ≤ |μ i - μ j| := by
  by_cases htop : freqGap μ = ⊤
  · refine ⟨1, zero_lt_one, ofReal_le_freqGap_iff.mp ?_⟩; rw [htop]; exact le_top
  · exact ⟨(freqGap μ).toReal, ENNReal.toReal_pos hγ.ne' htop,
      ofReal_le_freqGap_iff.mp (ENNReal.ofReal_toReal htop).le⟩

/-- Every frequency family with `0 < freqGap μ` generates a Bessel family on `L²([0, T], ℂ)` for
every `0 < T`. -/
theorem exists_isBesselFamily_expIccZeroLp_of_freqGap_pos {ι : Type*} {T : ℝ} (hT : 0 < T)
    {μ : ι → ℝ} (hγ : 0 < freqGap μ) :
    ∃ B > 0, InnerProductSpace.IsBesselFamily ℂ (fun i ↦ expIccZeroLp T (μ i)) B := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_sep_of_freqGap_pos hγ
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨4 * √2 * (2 * T + 4 * Real.pi / δ) / Real.pi, by positivity,
    isBesselFamily_expIccZeroLp_of_sep hT hδ hsep⟩

/-- **Classical Ingham theorem (explicit constant form)**: if `0 < T`, `2 * π < T * γ₀`, and
`γ₀ ≤ |μ i - μ j|` for all `i ≠ j`, then `fun i ↦ expIccZeroLp T (μ i)` is a Riesz sequence in
`L²([0, T], ℂ)` with explicit lower Riesz constant
`(2 * T / π) * (1 - (2 * π / (T * γ₀)) ^ 2)`. -/
theorem exists_isRieszSequence_expIccZeroLp_explicit {ι : Type*} {T γ₀ : ℝ} (hT : 0 < T)
    {μ : ι → ℝ} (hsep : ∀ i j : ι, i ≠ j → γ₀ ≤ |μ i - μ j|) (hgap : 2 * Real.pi < T * γ₀) :
    ∃ B : ℝ, InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expIccZeroLp T (μ i))
      ((2 * T / Real.pi) * (1 - (2 * Real.pi / (T * γ₀)) ^ 2)) B := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hγ₀_pos : 0 < γ₀ := pos_of_mul_pos_right (by linarith) hT.le
  set γ₁ : ℝ := T * γ₀ / (2 * Real.pi)
  have hγ₁ : 1 < γ₁ := (one_lt_div (by positivity)).mpr hgap
  set A : ℝ := (2 * T / Real.pi) * (1 - (2 * Real.pi / (T * γ₀)) ^ 2)
  set B : ℝ := 4 * √2 * (2 * T + 4 * Real.pi / γ₀) / Real.pi
  have hA_eq : A = (T / (2 * Real.pi)) * (4 * (1 - 1 / γ₁ ^ 2)) := by
    dsimp [A, γ₁]; field_simp [hpi.ne', hT.ne', hγ₀_pos.ne']; ring
  have h1γ_pos : 0 < 1 - 1 / γ₁ ^ 2 :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have hAB : A ≤ B := by
    have hA_le : A ≤ 2 * T / Real.pi :=
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (2 * Real.pi / (T * γ₀))])
        (by positivity)).trans_eq (mul_one _)
    have hrt2_ge : (1 : ℝ) ≤ √2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    exact hA_le.trans (div_le_div_of_nonneg_right
      (by nlinarith [show 0 ≤ 4 * Real.pi / γ₀ by positivity]) hpi.le)
  refine ⟨B, InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA_pos, hAB, fun F c ↦
    ⟨?_, norm_sum_expIccZeroLp_sq_le_of_sep hT hγ₀_pos hsep F c⟩⟩⟩
  set s : ℝ := T / (2 * Real.pi)
  have hs_pos : 0 < s := by positivity
  let ν : ι → ℝ := fun i ↦ s * μ i
  let d : ι → ℂ := fun i ↦ c i * Complex.exp (-Complex.I * (μ i : ℂ) * ((T / 2 : ℝ) : ℂ))
  have hd_sum : ∑ i ∈ F, ‖d i‖ ^ 2 = ∑ i ∈ F, ‖c i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp [d]; rw [norm_mul, norm_exp_neg_I_mul_mul, mul_one]
  have hν_sep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → γ₁ ≤ |ν i - ν j| := fun i _ j _ hij ↦ by
    dsimp [ν, γ₁, s]; rw [← mul_sub, abs_mul, abs_of_pos hs_pos, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hsep i j hij) hs_pos.le
  have hchange := integral_exp_sum_sq_affine (a := -Real.pi) (b := Real.pi) (T := T) hs_pos.ne'
    (by dsimp [s]; field_simp [hpi.ne']; ring) (by dsimp [s]; field_simp [hpi.ne']; ring) μ F c
  let P : ℝ → ℝ := fun u ↦ ‖∑ i ∈ F, d i * Complex.exp (-Complex.I * (ν i : ℂ) * (u : ℂ))‖ ^ 2
  have hcos_le : (∫ u in -Real.pi..Real.pi, Real.cos (u / 2) * P u) ≤
      ∫ u in -Real.pi..Real.pi, P u :=
    intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u _ ↦
        (mul_le_mul_of_nonneg_right (Real.cos_le_one (u / 2)) (sq_nonneg _)).trans_eq (one_mul _)
  have hker_low := (ingham_cos_weighted_bounds F d ν hγ₁ hν_sep).1
  rw [hd_sum] at hker_low
  rw [norm_sum_expIccZeroLp_sq_eq_intervalIntegral hT.le, hchange, hA_eq]
  calc (T / (2 * Real.pi)) * (4 * (1 - 1 / γ₁ ^ 2)) * ∑ i ∈ F, ‖c i‖ ^ 2
      = s * (4 * (1 - 1 / γ₁ ^ 2) * ∑ i ∈ F, ‖c i‖ ^ 2) := by dsimp [s]; ring
    _ ≤ s * ∫ u in -Real.pi..Real.pi, Real.cos (u / 2) * P u :=
        mul_le_mul_of_nonneg_left hker_low hs_pos.le
    _ ≤ s * ∫ u in -Real.pi..Real.pi, P u := mul_le_mul_of_nonneg_left hcos_le hs_pos.le

/-- **Classical Ingham theorem (`ℝ≥0∞` frequency-gap form)**: if `0 < T` and
`ENNReal.ofReal (2 * Real.pi) < freqGap μ * ENNReal.ofReal T`, then
`fun i ↦ expIccZeroLp T (μ i)` is a Riesz sequence in `L²([0, T], ℂ)`. -/
theorem exists_isRieszSequence_expIccZeroLp_of_freqGap {ι : Type*} {T : ℝ} (hT : 0 < T)
    {μ : ι → ℝ} (hgap : ENNReal.ofReal (2 * Real.pi) < freqGap μ * ENNReal.ofReal T) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expIccZeroLp T (μ i)) A B := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases htop : freqGap μ = ⊤
  · obtain ⟨B, hr⟩ := exists_isRieszSequence_expIccZeroLp_explicit (γ₀ := 4 * Real.pi / T) hT
      (ofReal_le_freqGap_iff.mp (by rw [htop]; exact le_top))
      (by rw [mul_div_cancel₀ _ hT.ne']; linarith)
    exact ⟨_, B, hr⟩
  · let γ₀ : ℝ := (freqGap μ).toReal
    have hsep : ∀ i j : ι, i ≠ j → γ₀ ≤ |μ i - μ j| :=
      ofReal_le_freqGap_iff.mp (ENNReal.ofReal_toReal htop).le
    have hprod : freqGap μ * ENNReal.ofReal T = ENNReal.ofReal (T * γ₀) := by
      calc freqGap μ * ENNReal.ofReal T
          = ENNReal.ofReal γ₀ * ENNReal.ofReal T := by dsimp [γ₀]; rw [ENNReal.ofReal_toReal htop]
        _ = ENNReal.ofReal (γ₀ * T) := (ENNReal.ofReal_mul' hT.le).symm
        _ = ENNReal.ofReal (T * γ₀) := by rw [mul_comm]
    rw [hprod] at hgap
    have hTγ_pos : 0 < T * γ₀ := by
      by_contra hle; push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hgap; exact not_lt_bot hgap
    obtain ⟨B, hr⟩ := exists_isRieszSequence_expIccZeroLp_explicit hT hsep
      ((ENNReal.ofReal_lt_ofReal_iff hTγ_pos).mp hgap)
    exact ⟨_, B, hr⟩

end ClassicalIngham

end Fourier
