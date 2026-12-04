module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.Probability.Independence.InfinitePi

/-!
# Discrete Rademacher Malliavin Calculus

Discrete Malliavin calculus on `ℕ → ℝ` equipped with independent `(p_k)_{k ∈ ℕ}`-distributed
`{1, -1}`-valued Rademacher coordinate laws (`rademacherSeqLaw p`), following Privault (2008),
Nourdin–Peccati–Reinert (2010), Krokowski–Reichenbachs–Thäle (2016/2017), and
Eichelsbacher–Rednoß–Thäle–Zheng (2023).

## Main declarations

* `ProbabilityTheory.rademacherCoordMeasure`, `ProbabilityTheory.rademacherSeqLaw`,
  `ProbabilityTheory.rademacherStdCoord`: `{1, -1}` coordinate measure, infinite product sequence
  measure, disintegration `ProbabilityTheory.integral_rademacherSeqMeasure_eq_add_update`, and
  standardized coordinates.
* `ProbabilityTheory.rademacherFlipPos`, `ProbabilityTheory.rademacherFlipNeg`,
  `ProbabilityTheory.rademacherGrad`, `ProbabilityTheory.rademacherGrad2`,
  `ProbabilityTheory.InRademacherSobolev`: discrete flips, first and second discrete gradients,
  `L²` contraction, Lipschitz chain rule, cylinder closure, and Sobolev space `𝔻^{1,2}`.
* `ProbabilityTheory.variance_le_tsum_integral_rademacherGrad_sq`,
  `ProbabilityTheory.HasLaw.variance_comp_le_tsum_integral_rademacherGrad_sq`: discrete
  Poincaré inequality and law transfer.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Rademacher Sequence Measure, Disintegration, and Standardized Coordinates -/

/-- `{1, -1}`-valued Rademacher coordinate measure with mass `p` at `1` and `1 - p` at `-1`. -/
def rademacherCoordMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac (-1)

/-- Definitional expansion of `ProbabilityTheory.rademacherCoordMeasure`. -/
theorem rademacherCoordMeasure_def (p : ℝ) : rademacherCoordMeasure p =
    ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac (-1) := by rfl

/-- Evaluation of `rademacherCoordMeasure p` on any measurable subset of `ℝ`. -/
@[simp, grind =]
theorem rademacherCoordMeasure_apply (p : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    rademacherCoordMeasure p s =
      ENNReal.ofReal p * s.indicator 1 1 + ENNReal.ofReal (1 - p) * s.indicator 1 (-1) := by
  simp [rademacherCoordMeasure, Measure.dirac_apply' _ hs]

/-- For `0 ≤ p` and `p ≤ 1`, `rademacherCoordMeasure p` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_rademacherCoordMeasure {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (rademacherCoordMeasure p) := by
  constructor; rw [rademacherCoordMeasure_apply p MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one, ← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁),
    add_sub_cancel, ENNReal.ofReal_one]

/-- For `p ∈ Set.Icc 0 1`, `rademacherCoordMeasure p` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_rademacherCoordMeasure_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (rademacherCoordMeasure p) :=
  isProbabilityMeasure_rademacherCoordMeasure hp.1 hp.2

/-- For `p ∈ Set.Ioo 0 1`, `rademacherCoordMeasure p` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_rademacherCoordMeasure_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsProbabilityMeasure (rademacherCoordMeasure p) :=
  isProbabilityMeasure_rademacherCoordMeasure hp.1.le hp.2.le

/-- Bochner integral against `rademacherCoordMeasure p` for `p ∈ Set.Icc 0 1`. -/
theorem integral_rademacherCoordMeasure {p : ℝ} (hp : p ∈ Set.Icc 0 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(rademacherCoordMeasure p) = p * f 1 + (1 - p) * f (-1) := by
  have hi1 : Integrable f (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (a := (-1 : ℝ)) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [rademacherCoordMeasure_def, integral_add_measure hi1 hi2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

/-- Infinite product measure on `ℕ → ℝ` with independent `rademacherCoordMeasure (p k)` laws. -/
def rademacherSeqLaw (p : ℕ → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun k ↦ rademacherCoordMeasure (p k))

/-- Definitional expansion of `ProbabilityTheory.rademacherSeqLaw`. -/
theorem rademacherSeqLaw_def (p : ℕ → ℝ) :
    rademacherSeqLaw p = Measure.infinitePi (fun k ↦ rademacherCoordMeasure (p k)) := by rfl

/-- When `∀ k, p k ∈ Set.Icc 0 1`, `rademacherSeqLaw p` is a probability measure on `ℕ → ℝ`. -/
theorem isProbabilityMeasure_rademacherSeqMeasure {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (rademacherSeqLaw p) := by
  have _ := fun k ↦ isProbabilityMeasure_rademacherCoordMeasure_of_mem_Icc (hp k)
  rw [rademacherSeqLaw_def]; infer_instance

/-- When `∀ k, p k ∈ Set.Ioo 0 1`, `rademacherSeqLaw p` is a probability measure on `ℕ → ℝ`. -/
theorem isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) : IsProbabilityMeasure (rademacherSeqLaw p) :=
  isProbabilityMeasure_rademacherSeqMeasure fun k ↦ ⟨(hp k).1.le, (hp k).2.le⟩

private lemma measurable_update_const (k : ℕ) (c : ℝ) :
    Measurable (fun x : ℕ → ℝ ↦ Function.update x k c) :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases h : i = k
    · subst h; simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne h]; exact measurable_pi_apply i

/-- Single-coordinate pushforward decomposition of `rademacherSeqLaw p`. -/
theorem rademacherSeqMeasure_eq_add_map_update {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (k : ℕ) :
    rademacherSeqLaw p =
      ENNReal.ofReal (p k) • (rademacherSeqLaw p).map (fun x ↦ Function.update x k 1) +
        ENNReal.ofReal (1 - p k) •
          (rademacherSeqLaw p).map (fun x ↦ Function.update x k (-1)) := by
  classical
  have _ := fun i ↦ isProbabilityMeasure_rademacherCoordMeasure_of_mem_Icc (hp i)
  symm; rw [rademacherSeqLaw_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hs_meas : MeasurableSet (Set.pi s t) := MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply (measurable_update_const k 1) hs_meas,
    Measure.map_apply (measurable_update_const k (-1)) hs_meas]
  by_cases hk : k ∈ s
  · have hpre (c : ℝ) : (fun x : ℕ → ℝ ↦ Function.update x k c) ⁻¹' Set.pi s t =
        if c ∈ t k then Set.pi (s.erase k) t else ∅ := by
      split_ifs with hc
      · ext x; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_erase, ne_eq]
        refine ⟨fun h i hi ↦ by simpa [hi.1] using h i hi.2, fun h i his ↦ ?_⟩
        by_cases hik : i = k
        · subst hik; simpa using hc
        · simpa [hik] using h i ⟨hik, his⟩
      · ext x; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_empty_iff_false,
          iff_false, not_forall]; exact ⟨k, hk, by simpa using hc⟩
    rw [hpre 1, hpre (-1), ← Finset.mul_prod_erase s _ hk,
      rademacherCoordMeasure_apply (p k) (ht k)]
    have herase : Measure.infinitePi (fun i ↦ rademacherCoordMeasure (p i))
        (Set.pi (s.erase k) t) = ∏ i ∈ s.erase k, rademacherCoordMeasure (p i) (t i) :=
      Measure.infinitePi_pi _ fun i _ ↦ ht i
    by_cases h1 : (1 : ℝ) ∈ t k <;> by_cases hm1 : (-1 : ℝ) ∈ t k <;>
      simp only [h1, hm1, ↓reduceIte, indicator_of_mem, indicator_of_notMem, not_false_eq_true,
        Pi.one_apply, measure_empty, mul_zero, mul_one, add_zero, zero_add, zero_mul, add_mul,
        herase]
  · have hpre (c : ℝ) : (fun x : ℕ → ℝ ↦ Function.update x k c) ⁻¹' Set.pi s t = Set.pi s t := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
      exact forall₂_congr fun i his ↦ by simp [show i ≠ k from fun h ↦ hk (h ▸ his)]
    rw [hpre 1, hpre (-1), ← add_mul,
      ← ENNReal.ofReal_add (hp k).1 (sub_nonneg.mpr (hp k).2), add_sub_cancel, ENNReal.ofReal_one,
      one_mul, Measure.infinitePi_pi _ fun i _ ↦ ht i]

/-- Updating coordinate `k` to `1` or `-1` is quasi-measure-preserving when `p k ∈ (0, 1)`. -/
theorem quasiMeasurePreserving_update_rademacherSeqMeasure {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {k : ℕ} {c : ℝ}
    (hc : (c = 1 ∧ 0 < p k) ∨ (c = -1 ∧ p k < 1)) :
    QuasiMeasurePreserving (fun x : ℕ → ℝ ↦ Function.update x k c)
      (rademacherSeqLaw p) (rademacherSeqLaw p) := by
  refine ⟨(measurable_update_const k c).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ ?_⟩
  have hdec := congrArg (fun ν : Measure (ℕ → ℝ) ↦ ν s)
    (rademacherSeqMeasure_eq_add_map_update hp k)
  rw [hμs, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    eq_comm, add_eq_zero, mul_eq_zero, mul_eq_zero] at hdec
  rcases hc with ⟨rfl, hpos⟩ | ⟨rfl, hlt⟩
  · exact hdec.1.resolve_left (ENNReal.ofReal_pos.mpr hpos).ne'
  · exact hdec.2.resolve_left (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne'

/-- Single-coordinate disintegration of Bochner integrals with respect to
`rademacherSeqLaw p`. -/
theorem integral_rademacherSeqMeasure_eq_add_update {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (k : ℕ) {f : (ℕ → ℝ) → ℝ} (hf : Integrable f (rademacherSeqLaw p)) :
    ∫ x, f x ∂(rademacherSeqLaw p) =
      p k * ∫ x, f (Function.update x k 1) ∂(rademacherSeqLaw p) +
        (1 - p k) * ∫ x, f (Function.update x k (-1)) ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have hμ_eq := rademacherSeqMeasure_eq_add_map_update hp k
  have hf_sum : Integrable f (ENNReal.ofReal (p k) • μ.map (fun x ↦ Function.update x k 1) +
      ENNReal.ofReal (1 - p k) • μ.map (fun x ↦ Function.update x k (-1))) := hμ_eq ▸ hf
  rcases integrable_add_measure.mp hf_sum with ⟨hf1, hf2⟩
  conv_lhs => rw [hμ_eq]
  rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_ofReal (hp k).1, ENNReal.toReal_ofReal (sub_nonneg.mpr (hp k).2)]
  congr 1
  · rcases eq_or_lt_of_le (hp k).1 with hp0 | hp0
    · simp [← hp0]
    · have hfm := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top).mp hf1
      exact congrArg (p k * ·)
        (integral_map (measurable_update_const k 1).aemeasurable hfm.aestronglyMeasurable)
  · rcases eq_or_lt_of_le (hp k).2 with hp1 | hp1
    · simp [hp1]
    · have hfm := (integrable_smul_measure (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)).ne'
        ENNReal.ofReal_ne_top).mp hf2
      exact congrArg ((1 - p k) * ·)
        (integral_map (measurable_update_const k (-1)).aemeasurable hfm.aestronglyMeasurable)

/-- Under `rademacherSeqLaw p`, each coordinate takes values in `{1, -1}` almost everywhere. -/
theorem ae_coord_eq_one_or_neg_one_rademacherSeqMeasure {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (k : ℕ) :
    ∀ᵐ x ∂(rademacherSeqLaw p), x k = 1 ∨ x k = -1 := by
  have _ := fun i ↦ isProbabilityMeasure_rademacherCoordMeasure_of_mem_Icc (hp i)
  have hs : MeasurableSet ({x : ℝ | x = 1 ∨ x = -1}ᶜ) :=
    ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).compl
  rw [ae_iff]
  change (rademacherSeqLaw p) ((fun x : ℕ → ℝ ↦ x k) ⁻¹' {y : ℝ | y = 1 ∨ y = -1}ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply k) hs, rademacherSeqLaw_def,
    Measure.infinitePi_map_eval _ k, rademacherCoordMeasure_apply (p k) hs]; simp

/-- Standardized `k`-th Rademacher coordinate `(x_k - p_k + (1 - p_k)) / (2 √((1 - p_k) p_k))`. -/
def rademacherStdCoord (p : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  (x k - p k + (1 - p k)) / (2 * Real.sqrt ((1 - p k) * p k))

/-- Definitional expansion of `ProbabilityTheory.rademacherStdCoord`. -/
theorem rademacherStdCoord_def (p : ℕ → ℝ) (k : ℕ) : rademacherStdCoord p k =
    fun x : ℕ → ℝ ↦ (x k - p k + (1 - p k)) / (2 * Real.sqrt ((1 - p k) * p k)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rademacherStdCoord`. -/
@[simp, grind =]
theorem rademacherStdCoord_apply (p : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) : rademacherStdCoord p k x =
    (x k - p k + (1 - p k)) / (2 * Real.sqrt ((1 - p k) * p k)) := by rfl

/-- `rademacherStdCoord p k` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_rademacherStdCoord (p : ℕ → ℝ) (k : ℕ) :
    Measurable (rademacherStdCoord p k) := by rw [rademacherStdCoord_def]; fun_prop

/-- Updating a distinct coordinate `j ≠ k` leaves `rademacherStdCoord p k` unchanged. -/
theorem rademacherStdCoord_update_ne (p : ℕ → ℝ) {k j : ℕ} (h : k ≠ j) (x : ℕ → ℝ) (c : ℝ) :
    rademacherStdCoord p k (Function.update x j c) = rademacherStdCoord p k x := by
  simp [rademacherStdCoord_apply, h]

/-- `rademacherStdCoord p k` belongs to `L^q(rademacherSeqLaw p)` for every `q`. -/
theorem memLp_rademacherStdCoord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (k : ℕ) (q : ℝ≥0∞) :
    MemLp (rademacherStdCoord p k) q (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  refine MemLp.of_bound (measurable_rademacherStdCoord p k).aestronglyMeasurable
    ((1 + |p k| + |1 - p k|) / |2 * Real.sqrt ((1 - p k) * p k)|) ?_
  filter_upwards [ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hp k] with x hx
  rw [Real.norm_eq_abs, rademacherStdCoord_apply, abs_div]
  gcongr
  have hx1 : |x k| = 1 := by rcases hx with h | h <;> simp [h]
  calc |x k - p k + (1 - p k)| ≤ |x k - p k| + |1 - p k| := abs_add_le _ _
    _ ≤ |x k| + |p k| + |1 - p k| := by gcongr; exact abs_sub _ _
    _ = 1 + |p k| + |1 - p k| := by rw [hx1]

/-- Under `rademacherSeqLaw p` (`∀ k, p k ∈ Set.Ioo 0 1`), `rademacherStdCoord p k` has mean
zero. -/
theorem integral_rademacherStdCoord_eq_zero {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1) (k : ℕ) :
    ∫ x, rademacherStdCoord p k x ∂(rademacherSeqLaw p) = 0 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k
    ((memLp_rademacherStdCoord hpIcc k 1).integrable le_rfl)]
  simp only [rademacherStdCoord_apply, Function.update_self, integral_const, probReal_univ,
    smul_eq_mul, one_mul]; ring

/-- Under `rademacherSeqLaw p` (`∀ k, p k ∈ Set.Ioo 0 1`), `rademacherStdCoord p k` has unit
second moment. -/
theorem integral_rademacherStdCoord_sq_eq_one {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1) (k : ℕ) :
    ∫ x, (rademacherStdCoord p k x) ^ 2 ∂(rademacherSeqLaw p) = 1 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k
    (memLp_rademacherStdCoord hpIcc k 2).integrable_sq]
  simp only [rademacherStdCoord_apply, Function.update_self, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  have hpos : 0 < (1 - p k) * p k := mul_pos (sub_pos.mpr (hp k).2) (hp k).1
  have hsq : (2 * Real.sqrt ((1 - p k) * p k)) ^ 2 = 4 * ((1 - p k) * p k) := by
    rw [mul_pow, Real.sq_sqrt hpos.le]; ring
  rw [div_pow, div_pow, hsq, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact (div_eq_one_iff_eq (mul_pos (by norm_num) hpos).ne').mpr (by ring)

/-- Under `rademacherSeqLaw p` (`∀ k, p k ∈ Set.Ioo 0 1`), `rademacherStdCoord p k` has unit
variance. -/
theorem variance_rademacherStdCoord_eq_one {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1) (k : ℕ) :
    Var[rademacherStdCoord p k; rademacherSeqLaw p] = 1 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  rw [variance_eq_sub (memLp_rademacherStdCoord hpIcc k 2)]
  change (∫ x, (rademacherStdCoord p k x) ^ 2 ∂(rademacherSeqLaw p)) -
    (∫ x, rademacherStdCoord p k x ∂(rademacherSeqLaw p)) ^ 2 = 1
  rw [integral_rademacherStdCoord_sq_eq_one hp k, integral_rademacherStdCoord_eq_zero hp k]; ring

/-- Standardized Rademacher coordinates at distinct indices `j ≠ k` are orthogonal in `L²`. -/
theorem integral_rademacherStdCoord_mul_eq_zero {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {j k : ℕ} (hjk : j ≠ k) :
    ∫ x, rademacherStdCoord p j x * rademacherStdCoord p k x ∂(rademacherSeqLaw p) = 0 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hint : Integrable (fun x ↦ rademacherStdCoord p j x * rademacherStdCoord p k x)
      (rademacherSeqLaw p) :=
    (memLp_rademacherStdCoord hpIcc j 2).integrable_mul (memLp_rademacherStdCoord hpIcc k 2)
  rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k hint]
  simp only [rademacherStdCoord_update_ne p hjk, rademacherStdCoord_apply p k,
    Function.update_self, integral_mul_const]; ring

/-- Joint independence of `(rademacherStdCoord p k)_{k ∈ ℕ}` under `rademacherSeqLaw p`. -/
theorem iIndepFun_rademacherStdCoord {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Icc 0 1) :
    iIndepFun (rademacherStdCoord p) (rademacherSeqLaw p) := by
  have _ := fun k ↦ isProbabilityMeasure_rademacherCoordMeasure_of_mem_Icc (hp k)
  rw [rademacherSeqLaw_def]
  exact iIndepFun_infinitePi (X := fun k (t : ℝ) ↦
    (t - p k + (1 - p k)) / (2 * Real.sqrt ((1 - p k) * p k))) (fun k ↦ by fun_prop)

/-- Pairwise independence of `rademacherStdCoord p j` and `rademacherStdCoord p k` for `j ≠ k`. -/
theorem indepFun_rademacherStdCoord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {j k : ℕ} (hjk : j ≠ k) :
    IndepFun (rademacherStdCoord p j) (rademacherStdCoord p k) (rademacherSeqLaw p) :=
  (iIndepFun_rademacherStdCoord hp).indepFun hjk

/-! ### 2. Discrete Gradient, Second-Order Gradient, and Sobolev Space `𝔻^{1,2}` -/

/-- Positive coordinate flip `(F⁺_k)(x) = F(update x k 1)`. -/
def rademacherFlipPos (k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ℝ := F (Function.update x k 1)

/-- Definitional expansion of `ProbabilityTheory.rademacherFlipPos`. -/
theorem rademacherFlipPos_def (k : ℕ) (F : (ℕ → ℝ) → ℝ) :
    rademacherFlipPos k F = fun x ↦ F (Function.update x k 1) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rademacherFlipPos`. -/
@[simp, grind =]
theorem rademacherFlipPos_apply (k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherFlipPos k F x = F (Function.update x k 1) := by rfl

/-- Negative coordinate flip `(F⁻_k)(x) = F(update x k (-1))`. -/
def rademacherFlipNeg (k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ℝ := F (Function.update x k (-1))

/-- Definitional expansion of `ProbabilityTheory.rademacherFlipNeg`. -/
theorem rademacherFlipNeg_def (k : ℕ) (F : (ℕ → ℝ) → ℝ) :
    rademacherFlipNeg k F = fun x ↦ F (Function.update x k (-1)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rademacherFlipNeg`. -/
@[simp, grind =]
theorem rademacherFlipNeg_apply (k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherFlipNeg k F x = F (Function.update x k (-1)) := by rfl

/-- Weighted discrete Rademacher gradient `D_k F(x) = √(p_k (1 - p_k)) (F⁺_k(x) - F⁻_k(x))`. -/
def rademacherGrad (p : ℕ → ℝ) (k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ℝ :=
  Real.sqrt (p k * (1 - p k)) * (rademacherFlipPos k F x - rademacherFlipNeg k F x)

/-- Definitional expansion of `ProbabilityTheory.rademacherGrad`. -/
theorem rademacherGrad_def (p : ℕ → ℝ) (k : ℕ) (F : (ℕ → ℝ) → ℝ) : rademacherGrad p k F =
    fun x ↦ Real.sqrt (p k * (1 - p k)) * (rademacherFlipPos k F x - rademacherFlipNeg k F x) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.rademacherGrad`. -/
@[simp, grind =]
theorem rademacherGrad_apply (p : ℕ → ℝ) (k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherGrad p k F x =
      Real.sqrt (p k * (1 - p k)) * (rademacherFlipPos k F x - rademacherFlipNeg k F x) := by
  rfl

/-- Second-order iterated discrete Rademacher gradient `D_l D_k F = D_l (D_k F)`. -/
def rademacherGrad2 (p : ℕ → ℝ) (l k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ℝ :=
  rademacherGrad p l (rademacherGrad p k F) x

/-- Definitional expansion of `ProbabilityTheory.rademacherGrad2`. -/
theorem rademacherGrad2_def (p : ℕ → ℝ) (l k : ℕ) (F : (ℕ → ℝ) → ℝ) :
    rademacherGrad2 p l k F = fun x ↦ rademacherGrad p l (rademacherGrad p k F) x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rademacherGrad2`. -/
@[simp, grind =]
theorem rademacherGrad2_apply (p : ℕ → ℝ) (l k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherGrad2 p l k F x = rademacherGrad p l (rademacherGrad p k F) x := by rfl

/-- The discrete gradient of a constant function vanishes everywhere. -/
theorem rademacherGrad_const (p : ℕ → ℝ) (k : ℕ) (c : ℝ) (x : ℕ → ℝ) :
    rademacherGrad p k (fun _ ↦ c) x = 0 := by simp [rademacherGrad_apply]

/-- Pointwise additivity of `rademacherGrad`. -/
theorem rademacherGrad_add (p : ℕ → ℝ) (k : ℕ) (F G : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherGrad p k (fun y ↦ F y + G y) x =
      rademacherGrad p k F x + rademacherGrad p k G x := by
  simp only [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]; ring

/-- Pointwise subtraction linearity of `rademacherGrad`. -/
theorem rademacherGrad_sub (p : ℕ → ℝ) (k : ℕ) (F G : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherGrad p k (fun y ↦ F y - G y) x =
      rademacherGrad p k F x - rademacherGrad p k G x := by
  simp only [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]; ring

/-- Pointwise negation linearity of `rademacherGrad`. -/
theorem rademacherGrad_neg (p : ℕ → ℝ) (k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherGrad p k (fun y ↦ -F y) x = -rademacherGrad p k F x := by
  simp only [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]; ring

/-- Pointwise scalar multiplication linearity of `rademacherGrad`. -/
theorem rademacherGrad_const_mul (p : ℕ → ℝ) (k : ℕ) (c : ℝ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherGrad p k (fun y ↦ c * F y) x = c * rademacherGrad p k F x := by
  simp only [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]; ring

/-- Discrete product rule for `rademacherGrad`. -/
theorem rademacherGrad_mul (p : ℕ → ℝ) (k : ℕ) (F G : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherGrad p k (fun y ↦ F y * G y) x =
      rademacherFlipPos k F x * rademacherGrad p k G x +
        rademacherGrad p k F x * rademacherFlipNeg k G x := by
  simp only [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]; ring

/-- `rademacherGrad p k F` does not depend on coordinate `k`. -/
theorem rademacherGrad_update_self (p : ℕ → ℝ) (k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (c : ℝ) :
    rademacherGrad p k F (Function.update x k c) = rademacherGrad p k F x := by
  simp [rademacherGrad_apply]

/-- Diagonal vanishing of the second-order discrete gradient: `D_k D_k F = 0`. -/
theorem rademacherGrad_self (p : ℕ → ℝ) (k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherGrad2 p k k F x = 0 := by simp [rademacherGrad2_apply]

/-- Symmetry of the second-order discrete gradient: `D_l D_k F = D_k D_l F`. -/
theorem rademacherGrad2_comm (p : ℕ → ℝ) (l k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherGrad2 p l k F x = rademacherGrad2 p k l F x := by
  by_cases hlk : l = k
  · subst hlk; rfl
  · simp only [rademacherGrad2_apply, rademacherGrad_apply, rademacherFlipPos_apply,
      rademacherFlipNeg_apply, Function.update_comm (Ne.symm hlk)]; ring

/-- Discrete gradient of `rademacherStdCoord p j` when `p j ∈ Set.Ioo 0 1`. -/
theorem rademacherGrad_rademacherStdCoord {p : ℕ → ℝ} {j : ℕ} (hpj : p j ∈ Set.Ioo 0 1)
    (k : ℕ) (x : ℕ → ℝ) :
    rademacherGrad p k (rademacherStdCoord p j) x = if k = j then 1 else 0 := by
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte, rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply,
      rademacherStdCoord_apply, Function.update_self]
    have hpos : 0 < p k * (1 - p k) := mul_pos hpj.1 (sub_pos.mpr hpj.2)
    rw [show (1 - p k) * p k = p k * (1 - p k) from mul_comm _ _]
    have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hkj h).elim), rademacherGrad_apply,
      rademacherFlipPos_apply, rademacherFlipNeg_apply,
      rademacherStdCoord_update_ne p (Ne.symm hkj), rademacherStdCoord_update_ne p (Ne.symm hkj),
      sub_self, mul_zero]

/-- Measurability of `rademacherFlipPos k F`. -/
theorem Measurable.rademacherFlipPos {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) (k : ℕ) :
    Measurable (ProbabilityTheory.rademacherFlipPos k F) := hF.comp (measurable_update_const k 1)

/-- Measurability of `rademacherFlipNeg k F`. -/
theorem Measurable.rademacherFlipNeg {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) (k : ℕ) :
    Measurable (ProbabilityTheory.rademacherFlipNeg k F) := hF.comp (measurable_update_const k (-1))

/-- Measurability of `rademacherGrad p k F`. -/
theorem Measurable.rademacherGrad {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) (p : ℕ → ℝ) (k : ℕ) :
    Measurable (ProbabilityTheory.rademacherGrad p k F) :=
  measurable_const.mul ((hF.rademacherFlipPos k).sub (hF.rademacherFlipNeg k))

/-- Measurability of `rademacherGrad2 p l k F`. -/
theorem Measurable.rademacherGrad2 {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) (p : ℕ → ℝ) (l k : ℕ) :
    Measurable (ProbabilityTheory.rademacherGrad2 p l k F) :=
  (hF.rademacherGrad p k).rademacherGrad p l

/-- Almost-everywhere invariance of `rademacherFlipPos k` when `∀ i, p i ∈ Set.Ioo 0 1`. -/
theorem rademacherFlipPos_ae_eq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    {F G : (ℕ → ℝ) → ℝ} (hFG : F =ᵐ[rademacherSeqLaw p] G) :
    rademacherFlipPos k F =ᵐ[rademacherSeqLaw p] rademacherFlipPos k G :=
  QuasiMeasurePreserving.ae_eq_comp (quasiMeasurePreserving_update_rademacherSeqMeasure
    (fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩) (Or.inl ⟨rfl, (hp k).1⟩)) hFG

/-- Almost-everywhere invariance of `rademacherFlipNeg k` when `∀ i, p i ∈ Set.Ioo 0 1`. -/
theorem rademacherFlipNeg_ae_eq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    {F G : (ℕ → ℝ) → ℝ} (hFG : F =ᵐ[rademacherSeqLaw p] G) :
    rademacherFlipNeg k F =ᵐ[rademacherSeqLaw p] rademacherFlipNeg k G :=
  QuasiMeasurePreserving.ae_eq_comp (quasiMeasurePreserving_update_rademacherSeqMeasure
    (fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩) (Or.inr ⟨rfl, (hp k).2⟩)) hFG

/-- Almost-everywhere invariance of `rademacherGrad p k` when `∀ i, p i ∈ Set.Ioo 0 1`. -/
theorem rademacherGrad_ae_eq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    {F G : (ℕ → ℝ) → ℝ} (hFG : F =ᵐ[rademacherSeqLaw p] G) :
    rademacherGrad p k F =ᵐ[rademacherSeqLaw p] rademacherGrad p k G := by
  filter_upwards [rademacherFlipPos_ae_eq hp k hFG, rademacherFlipNeg_ae_eq hp k hFG] with x h1 h2
  rw [rademacherGrad_apply, rademacherGrad_apply, h1, h2]

private lemma memLp_update_const {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ) {c : ℝ}
    (hc : c = 1 ∨ c = -1) {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    MemLp (fun x ↦ F (Function.update x k c)) 2 (rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hqmp := quasiMeasurePreserving_update_rademacherSeqMeasure hpIcc
    (hc.imp (fun h ↦ ⟨h, (hp k).1⟩) (fun h ↦ ⟨h, (hp k).2⟩))
  have hmeas := hF.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hf_sum : Integrable (fun x ↦ (F x) ^ 2)
      (ENNReal.ofReal (p k) • μ.map (fun x ↦ Function.update x k 1) +
        ENNReal.ofReal (1 - p k) • μ.map (fun x ↦ Function.update x k (-1))) :=
    (rademacherSeqMeasure_eq_add_map_update hpIcc k) ▸ hF.integrable_sq
  have hfc : Integrable (fun x ↦ (F x) ^ 2) (μ.map (fun x ↦ Function.update x k c)) := by
    rcases hc with rfl | rfl
    · exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (hp k).1).ne'
        ENNReal.ofReal_ne_top).mp (integrable_add_measure.mp hf_sum).1
    · exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hp k).2)).ne'
        ENNReal.ofReal_ne_top).mp (integrable_add_measure.mp hf_sum).2
  exact (memLp_two_iff_integrable_sq hmeas).mpr
    ((integrable_map_measure hfc.aestronglyMeasurable (measurable_update_const k c).aemeasurable).mp
      hfc)

/-- `L²` continuity of `rademacherFlipPos k` under `∀ i, p i ∈ Set.Ioo 0 1`. -/
theorem memLp_rademacherFlipPos {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    MemLp (rademacherFlipPos k F) 2 (rademacherSeqLaw p) :=
  memLp_update_const hp k (Or.inl rfl) hF

/-- `L²` continuity of `rademacherFlipNeg k` under `∀ i, p i ∈ Set.Ioo 0 1`. -/
theorem memLp_rademacherFlipNeg {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    MemLp (rademacherFlipNeg k F) 2 (rademacherSeqLaw p) :=
  memLp_update_const hp k (Or.inr rfl) hF

/-- `L²` continuity of `rademacherGrad p k` under `∀ i, p i ∈ Set.Ioo 0 1`. -/
theorem memLp_rademacherGrad {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    MemLp (rademacherGrad p k F) 2 (rademacherSeqLaw p) :=
  ((memLp_rademacherFlipPos hp k hF).sub (memLp_rademacherFlipNeg hp k hF)).const_mul _

/-- Uniform `L²` contraction bound `∫ (D_k F)² ∂μ ≤ ∫ F² ∂μ` for the discrete gradient. -/
theorem integral_rademacherGrad_sq_le_integral_sq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (k : ℕ) {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    ∫ x, (rademacherGrad p k F x) ^ 2 ∂(rademacherSeqLaw p) ≤
      ∫ x, (F x) ^ 2 ∂(rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hpos := memLp_rademacherFlipPos hp k hF; have hneg := memLp_rademacherFlipNeg hp k hF
  rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k hF.integrable_sq]
  change ∫ x, (rademacherGrad p k F x) ^ 2 ∂(rademacherSeqLaw p) ≤
    p k * ∫ x, (rademacherFlipPos k F x) ^ 2 ∂(rademacherSeqLaw p) +
      (1 - p k) * ∫ x, (rademacherFlipNeg k F x) ^ 2 ∂(rademacherSeqLaw p)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hpos.integrable_sq.const_mul _) (hneg.integrable_sq.const_mul _)]
  refine integral_mono (memLp_rademacherGrad hp k hF).integrable_sq
    ((hpos.integrable_sq.const_mul _).add (hneg.integrable_sq.const_mul _)) fun x ↦ ?_
  dsimp only; rw [rademacherGrad_apply, mul_pow,
    Real.sq_sqrt (mul_nonneg (hp k).1.le (sub_nonneg.mpr (hp k).2.le))]
  nlinarith [sq_nonneg (p k * rademacherFlipPos k F x + (1 - p k) * rademacherFlipNeg k F x)]

/-- Membership in the discrete Rademacher Malliavin–Sobolev space `𝔻^{1,2}`. -/
def InRademacherSobolev (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : Prop :=
  MemLp F 2 (rademacherSeqLaw p) ∧
    Summable (fun k : ℕ ↦ ∫ x, (rademacherGrad p k F x) ^ 2 ∂(rademacherSeqLaw p))

/-- Definitional expansion of `ProbabilityTheory.InRademacherSobolev`. -/
theorem InRademacherSobolev_def (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : InRademacherSobolev p F =
    (MemLp F 2 (rademacherSeqLaw p) ∧
      Summable (fun k : ℕ ↦ ∫ x, (rademacherGrad p k F x) ^ 2 ∂(rademacherSeqLaw p))) := by
  rfl

/-- Definitional characterization of `ProbabilityTheory.InRademacherSobolev`. -/
@[simp, grind =]
theorem inRademacherSobolev_iff (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : InRademacherSobolev p F ↔
    MemLp F 2 (rademacherSeqLaw p) ∧
      Summable (fun k : ℕ ↦ ∫ x, (rademacherGrad p k F x) ^ 2 ∂(rademacherSeqLaw p)) :=
  Iff.rfl

/-- Constant functions belong to `InRademacherSobolev p`. -/
theorem InRademacherSobolev.const {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (c : ℝ) :
    InRademacherSobolev p (fun _ ↦ c) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp; exact ⟨memLp_const c, by simp⟩

/-- Closure of `InRademacherSobolev p` under addition. -/
theorem InRademacherSobolev.add {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {F G : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) (hG : InRademacherSobolev p G) :
    InRademacherSobolev p (fun x ↦ F x + G x) := by
  refine ⟨hF.1.add hG.1, Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun k ↦ ?_) ((hF.2.add hG.2).mul_left 2)⟩
  have hDF := memLp_rademacherGrad hp k hF.1; have hDG := memLp_rademacherGrad hp k hG.1
  rw [← integral_add hDF.integrable_sq hDG.integrable_sq, ← integral_const_mul]
  refine integral_mono (memLp_rademacherGrad hp k (hF.1.add hG.1)).integrable_sq
    ((hDF.integrable_sq.add hDG.integrable_sq).const_mul 2) fun x ↦ ?_
  dsimp only; rw [rademacherGrad_add]
  nlinarith [sq_nonneg (rademacherGrad p k F x - rademacherGrad p k G x)]

/-- Closure of `InRademacherSobolev p` under scalar multiplication. -/
theorem InRademacherSobolev.const_mul {p : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ}
    (hF : InRademacherSobolev p F) (c : ℝ) : InRademacherSobolev p (fun x ↦ c * F x) := by
  refine ⟨hF.1.const_mul c, (hF.2.mul_left (c ^ 2)).congr fun k ↦ ?_⟩
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [rademacherGrad_const_mul, mul_pow]

/-- Closure of `InRademacherSobolev p` under negation. -/
theorem InRademacherSobolev.neg {p : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) :
    InRademacherSobolev p (fun x ↦ -F x) := by simpa using hF.const_mul (-1)

/-- Closure of `InRademacherSobolev p` under subtraction. -/
theorem InRademacherSobolev.sub {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {F G : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) (hG : InRademacherSobolev p G) :
    InRademacherSobolev p (fun x ↦ F x - G x) := by
  simpa [sub_eq_add_neg] using hF.add hp hG.neg

/-- Almost-everywhere invariance of `InRademacherSobolev p` when `∀ i, p i ∈ Set.Ioo 0 1`. -/
theorem InRademacherSobolev.congr_ae {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {F G : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) (hFG : F =ᵐ[rademacherSeqLaw p] G) :
    InRademacherSobolev p G := by
  refine ⟨hF.1.ae_eq hFG, hF.2.congr fun k ↦ integral_congr_ae ?_⟩
  filter_upwards [rademacherGrad_ae_eq hp k hFG] with x hx; rw [hx]

/-- Every standardized coordinate `rademacherStdCoord p j` belongs to `InRademacherSobolev p`. -/
theorem inRademacherSobolev_rademacherStdCoord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (j : ℕ) :
    InRademacherSobolev p (rademacherStdCoord p j) := by
  refine ⟨memLp_rademacherStdCoord (fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩) j 2,
    summable_of_ne_finset_zero (s := {j}) fun k hk ↦ ?_⟩
  have hkj : k ≠ j := Finset.notMem_singleton.mp hk
  have hzero : (fun x ↦ (rademacherGrad p k (rademacherStdCoord p j) x) ^ 2) = 0 := by
    ext x; rw [rademacherGrad_rademacherStdCoord (hp j) k x,
      ite_eq_right_iff.mpr (fun h ↦ (hkj h).elim)]; simp
  rw [hzero]; simp

/-- Lipschitz chain-rule stability of `InRademacherSobolev p`. -/
theorem InRademacherSobolev.comp_lipschitz {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) :
    InRademacherSobolev p (fun x ↦ φ (F x)) := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hφ_cont : Continuous φ :=
    (LipschitzWith.of_dist_le_mul (K := (⟨L, hL⟩ : ℝ≥0)) fun a b ↦ by
      rw [Real.dist_eq, Real.dist_eq]; exact hφ a b).continuous
  have hmem : MemLp (fun x ↦ φ (F x)) 2 μ := by
    have hsub : MemLp (fun x ↦ φ (F x) - φ 0) 2 μ := MemLp.of_le_mul hF.1
      ((hφ_cont.comp_aestronglyMeasurable hF.1.aestronglyMeasurable).sub
        aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hφ (F x) 0)
    exact (hsub.add (memLp_const (φ 0))).ae_eq (Filter.Eventually.of_forall fun x ↦ by simp)
  refine ⟨hmem, Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun k ↦ ?_) (hF.2.mul_left (L ^ 2))⟩
  rw [← integral_const_mul]
  refine integral_mono (memLp_rademacherGrad hp k hmem).integrable_sq
    ((memLp_rademacherGrad hp k hF.1).integrable_sq.const_mul (L ^ 2)) fun x ↦ ?_
  dsimp only
  have habs : |rademacherGrad p k (fun y ↦ φ (F y)) x| ≤ |L * rademacherGrad p k F x| := by
    rw [rademacherGrad_apply, rademacherGrad_apply, abs_mul, abs_mul, abs_mul, abs_of_nonneg hL]
    calc |Real.sqrt (p k * (1 - p k))| *
          |φ (rademacherFlipPos k F x) - φ (rademacherFlipNeg k F x)|
        ≤ |Real.sqrt (p k * (1 - p k))| *
          (L * |rademacherFlipPos k F x - rademacherFlipNeg k F x|) := by gcongr; exact hφ _ _
      _ = L * (|Real.sqrt (p k * (1 - p k))| *
          |rademacherFlipPos k F x - rademacherFlipNeg k F x|) := by ring
  simpa [mul_pow] using sq_le_sq.mpr habs

/-- Bounded measurable cylinder observables depending on `S : Finset ℕ` lie in `𝔻^{1,2}`. -/
theorem inRademacherSobolev_of_dependsOn_finset_of_bdd {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {S : Finset ℕ} {F : (ℕ → ℝ) → ℝ} (hmeas : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B)
    (hdep : ∀ x y : ℕ → ℝ, (∀ k ∈ S, x k = y k) → F x = F y) :
    InRademacherSobolev p F := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  refine ⟨MemLp.of_bound hmeas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x),
    summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_⟩
  have hzero : (fun x ↦ (rademacherGrad p k F x) ^ 2) = 0 := by
    ext x
    have heq : F (Function.update x k 1) = F (Function.update x k (-1)) :=
      hdep _ _ fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]
    rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply, heq, sub_self,
      mul_zero, sq, mul_zero]; rfl
  rw [hzero]; simp

/-! ### 3. Discrete Poincaré Inequality and Law Transfer -/

private def coordAvg (p : ℕ → ℝ) (k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ℝ :=
  p k * rademacherFlipPos k F x + (1 - p k) * rademacherFlipNeg k F x

private lemma memLp_coordAvg {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    MemLp (coordAvg p k F) 2 (rademacherSeqLaw p) :=
  ((memLp_rademacherFlipPos hp k hF).const_mul _).add
    ((memLp_rademacherFlipNeg hp k hF).const_mul _)

private lemma integral_coordAvg_eq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    ∫ x, coordAvg p k F x ∂(rademacherSeqLaw p) = ∫ x, F x ∂(rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k (hF.integrable one_le_two)]
  change ∫ x, (p k * rademacherFlipPos k F x + (1 - p k) * rademacherFlipNeg k F x)
      ∂(rademacherSeqLaw p) = _
  rw [integral_add ((memLp_rademacherFlipPos hp k hF).integrable one_le_two |>.const_mul _)
      ((memLp_rademacherFlipNeg hp k hF).integrable one_le_two |>.const_mul _),
    integral_const_mul, integral_const_mul]; rfl

private lemma integral_coordAvg_sq_add_grad_sq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    (∫ x, (coordAvg p k F x) ^ 2 ∂(rademacherSeqLaw p)) +
      (∫ x, (rademacherGrad p k F x) ^ 2 ∂(rademacherSeqLaw p)) =
      ∫ x, (F x) ^ 2 ∂(rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hpos := memLp_rademacherFlipPos hp k hF; have hneg := memLp_rademacherFlipNeg hp k hF
  rw [← integral_add (memLp_coordAvg hp k hF).integrable_sq
      (memLp_rademacherGrad hp k hF).integrable_sq,
    integral_rademacherSeqMeasure_eq_add_update hpIcc k hF.integrable_sq]
  change ∫ x, ((coordAvg p k F x) ^ 2 + (rademacherGrad p k F x) ^ 2) ∂(rademacherSeqLaw p) =
    p k * ∫ x, (rademacherFlipPos k F x) ^ 2 ∂(rademacherSeqLaw p) +
      (1 - p k) * ∫ x, (rademacherFlipNeg k F x) ^ 2 ∂(rademacherSeqLaw p)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hpos.integrable_sq.const_mul _) (hneg.integrable_sq.const_mul _)]
  congr 1; ext x; dsimp only [coordAvg]; rw [rademacherGrad_apply, mul_pow,
    Real.sq_sqrt (mul_nonneg (hp k).1.le (sub_nonneg.mpr (hp k).2.le))]; ring

private lemma variance_le_sum_range_of_dependsOn {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) :
    ∀ (m : ℕ) {G : (ℕ → ℝ) → ℝ}, MemLp G 2 (rademacherSeqLaw p) →
      (∀ x y : ℕ → ℝ, (∀ i < m, x i = y i) → G x = G y) →
      Var[G; rademacherSeqLaw p] ≤
        ∑ k ∈ Finset.range m, ∫ x, (rademacherGrad p k G x) ^ 2 ∂(rademacherSeqLaw p)
  | 0, G, _, hdep => by
    have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
    have hconst : G = fun _ ↦ G 0 := funext fun x ↦ hdep x 0 fun i hi ↦ (Nat.not_lt_zero i hi).elim
    rw [hconst, Finset.range_zero, Finset.sum_empty, variance_eq_sub (memLp_const (G 0))]
    simp [probReal_univ]
  | m + 1, G, hG, hdep => by
    have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
    have hvsplit : Var[G; rademacherSeqLaw p] = Var[coordAvg p m G; rademacherSeqLaw p] +
        ∫ x, (rademacherGrad p m G x) ^ 2 ∂(rademacherSeqLaw p) := by
      rw [variance_eq_sub hG, variance_eq_sub (memLp_coordAvg hp m hG)]
      change (∫ x, (G x) ^ 2 ∂(rademacherSeqLaw p)) - (∫ x, G x ∂(rademacherSeqLaw p)) ^ 2 =
        ((∫ x, (coordAvg p m G x) ^ 2 ∂(rademacherSeqLaw p)) -
          (∫ x, coordAvg p m G x ∂(rademacherSeqLaw p)) ^ 2) +
          ∫ x, (rademacherGrad p m G x) ^ 2 ∂(rademacherSeqLaw p)
      rw [integral_coordAvg_eq hp m hG, ← integral_coordAvg_sq_add_grad_sq hp m hG]; ring
    rw [hvsplit, Finset.sum_range_succ]; gcongr
    have hdep' : ∀ x y : ℕ → ℝ, (∀ i < m, x i = y i) → coordAvg p m G x = coordAvg p m G y := by
      intro x y hxy
      have hup (c : ℝ) : G (Function.update x m c) = G (Function.update y m c) :=
        hdep _ _ fun i hi ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · simp [hlt.ne, hxy i hlt]
          · simp
      simp [coordAvg, rademacherFlipPos_apply, rademacherFlipNeg_apply, hup 1, hup (-1)]
    refine (variance_le_sum_range_of_dependsOn hp m (memLp_coordAvg hp m hG) hdep').trans ?_
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hcomm : rademacherGrad p k (coordAvg p m G) = coordAvg p m (rademacherGrad p k G) := by
      ext x; simp only [coordAvg, rademacherGrad_apply, rademacherFlipPos_apply,
        rademacherFlipNeg_apply, Function.update_comm (Finset.mem_range.mp hk).ne]; ring
    rw [hcomm]; have hle := integral_coordAvg_sq_add_grad_sq hp m (memLp_rademacherGrad hp k hG)
    linarith [integral_nonneg (μ := rademacherSeqLaw p)
      fun x : ℕ → ℝ ↦ sq_nonneg (rademacherGrad p m (rademacherGrad p k G) x)]

private lemma measurable_update_piFinset {s : Finset ℕ} (k : ℕ) (c : ℝ) :
    @Measurable (ℕ → ℝ) (ℕ → ℝ) (Filtration.piFinset s) (Filtration.piFinset s)
      (fun x ↦ Function.update x k c) := by
  let r : (ℕ → ℝ) → (↑(s : Set ℕ) → ℝ) := Set.domRestrict (s : Set ℕ)
  have hm_eq : Filtration.piFinset (X := fun _ : ℕ ↦ ℝ) s =
      MeasurableSpace.comap r MeasurableSpace.pi := Filtration.piFinset_eq_comap_restrict s
  rw [hm_eq, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  refine @Measurable.comap_le (ℕ → ℝ) (↑(s : Set ℕ) → ℝ)
    (MeasurableSpace.comap r MeasurableSpace.pi) MeasurableSpace.pi
    (r ∘ fun x ↦ Function.update x k c) ?_
  refine (@measurable_pi_iff _ _ _ (MeasurableSpace.comap r MeasurableSpace.pi) _).mpr fun i ↦ ?_
  by_cases hik : (i : ℕ) = k
  · rw [show (fun x : ℕ → ℝ ↦ (r ∘ fun x ↦ Function.update x k c) x i) =
      fun _ ↦ c by ext x; simp [r, Set.domRestrict, hik]]
    exact @measurable_const _ _ _ (MeasurableSpace.comap r MeasurableSpace.pi) c
  · rw [show (fun x : ℕ → ℝ ↦ (r ∘ fun x ↦ Function.update x k c) x i) =
      (fun y : ↑(s : Set ℕ) → ℝ ↦ y i) ∘ r by ext x; simp [r, Set.domRestrict, hik]]
    exact (measurable_pi_apply i).comp (comap_measurable r)

private lemma condExp_update_piFinset_ae_eq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {s : Finset ℕ} {k : ℕ} (hk : k ∈ s) {c : ℝ} (hc : c = 1 ∨ c = -1)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    (fun x ↦ (rademacherSeqLaw p)[F | Filtration.piFinset s] (Function.update x k c))
      =ᵐ[rademacherSeqLaw p]
      (rademacherSeqLaw p)[fun x ↦ F (Function.update x k c) | Filtration.piFinset s] := by
  let μ := rademacherSeqLaw p; let m := Filtration.piFinset (X := fun _ : ℕ ↦ ℝ) s
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hm : m ≤ MeasurableSpace.pi := Filtration.piFinset.le s
  let φ : (ℕ → ℝ) → (ℕ → ℝ) := fun x ↦ Function.update x k c
  have hFc : MemLp (F ∘ φ) 2 μ := memLp_update_const hp k hc hF
  have hg_sm : StronglyMeasurable[m] ((μ[F | m]) ∘ φ) :=
    stronglyMeasurable_condExp.comp_measurable (measurable_update_piFinset k c)
  have hg_mem : MemLp ((μ[F | m]) ∘ φ) 2 μ := memLp_update_const hp k hc (hF.condExp one_le_two)
  have hinvar {C : Set (ℕ → ℝ)} (hCm : MeasurableSet[m] C) (hCφ : φ ⁻¹' C = C) :
      ∫ x in C, (μ[F | m]) (φ x) ∂μ = ∫ x in C, F (φ x) ∂μ := by
    have hxk_m : @Measurable (ℕ → ℝ) ℝ m _ (fun x ↦ x k) := by
      let r : (ℕ → ℝ) → (↑(s : Set ℕ) → ℝ) := Set.domRestrict (s : Set ℕ)
      let ki : ↑(s : Set ℕ) := ⟨k, Finset.mem_coe.mpr hk⟩
      have heq : (fun x : ℕ → ℝ ↦ x k) = (fun y : ↑(s : Set ℕ) → ℝ ↦ y ki) ∘ r := rfl
      rw [show m = MeasurableSpace.comap r MeasurableSpace.pi from
        Filtration.piFinset_eq_comap_restrict s, heq]
      exact (measurable_pi_apply ki).comp (comap_measurable r)
    let B : Set (ℕ → ℝ) := C ∩ {x | x k = c}
    have hBm : MeasurableSet[m] B := hCm.inter (hxk_m (measurableSet_singleton c))
    have hB₀ : MeasurableSet[MeasurableSpace.pi] B := hm B hBm
    have hC₀ : MeasurableSet[MeasurableSpace.pi] C := hm C hCm
    have hdis {H : (ℕ → ℝ) → ℝ} (hH : Integrable H μ) :
        ∫ x in B, H x ∂μ = (if c = 1 then p k else 1 - p k) * ∫ x in C, H (φ x) ∂μ := by
      rw [← integral_indicator hB₀, integral_rademacherSeqMeasure_eq_add_update hpIcc k
        (hH.indicator hB₀), ← integral_indicator hC₀]
      have hmatch (b : ℝ) (hb : b = c) :
          ∀ x, B.indicator H (Function.update x k b) = C.indicator (fun y ↦ H (φ y)) x := fun x ↦ by
        have hxC : Function.update x k c ∈ C ↔ x ∈ C := by
          simpa [Set.ext_iff] using congrFun (congrArg Membership.mem hCφ) x
        subst hb; by_cases hx : x ∈ C <;> simp [B, φ, hx, hxC]
      have hmiss (b : ℝ) (hb : b ≠ c) : ∀ x, B.indicator H (Function.update x k b) = 0 := fun x ↦
        indicator_of_notMem (fun h ↦ by
          have h2 := h.2
          simp only [Set.mem_ofPred_eq, Function.update_self] at h2
          exact hb h2) _
      rcases hc with rfl | rfl
      · simp only [hmatch 1 rfl, hmiss (-1) (by norm_num), integral_zero, mul_zero, add_zero,
          ↓reduceIte]; rfl
      · simp only [hmiss 1 (by norm_num), hmatch (-1) rfl, integral_zero, mul_zero, zero_add,
          ite_eq_right_iff.mpr (by norm_num : (-1 : ℝ) = 1 → _)]; rfl
    have hB_eq := setIntegral_condExp hm (hF.integrable one_le_two) hBm
    rw [hdis integrable_condExp, hdis (hF.integrable one_le_two)] at hB_eq
    have hw_ne : (if c = 1 then p k else 1 - p k) ≠ 0 := by
      rcases hc with rfl | rfl
      · simp [(hp k).1.ne']
      · rw [ite_eq_right_iff.mpr (by norm_num)]; exact (sub_pos.mpr (hp k).2).ne'
    exact mul_left_cancel₀ hw_ne hB_eq
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hFc.integrable one_le_two)
    (fun A _ _ ↦ (hg_mem.integrable one_le_two).integrableOn) (fun A hAm _ ↦ ?_)
    hg_sm.aestronglyMeasurable
  have hA₀ : MeasurableSet[MeasurableSpace.pi] A := hm A hAm
  let A₁ := (fun x : ℕ → ℝ ↦ Function.update x k 1) ⁻¹' A
  let A₂ := (fun x : ℕ → ℝ ↦ Function.update x k (-1)) ⁻¹' A
  have hA₁m : MeasurableSet[m] A₁ := measurable_update_piFinset k 1 hAm
  have hA₂m : MeasurableSet[m] A₂ := measurable_update_piFinset k (-1) hAm
  have hsplit {H : (ℕ → ℝ) → ℝ} (hHφ : Integrable (fun x ↦ H (φ x)) μ) : ∫ x in A, H (φ x) ∂μ =
      p k * ∫ x in A₁, H (φ x) ∂μ + (1 - p k) * ∫ x in A₂, H (φ x) ∂μ := by
    rw [← integral_indicator hA₀, integral_rademacherSeqMeasure_eq_add_update hpIcc k
      (hHφ.indicator hA₀), ← integral_indicator (hm A₁ hA₁m), ← integral_indicator (hm A₂ hA₂m)]
    congr 2 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : Function.update x k 1 ∈ A <;> simp [A₁, φ, hx]
    · by_cases hx : Function.update x k (-1) ∈ A <;> simp [A₂, φ, hx]
  rw [hsplit (hg_mem.integrable one_le_two), hsplit (hFc.integrable one_le_two),
    hinvar hA₁m (by ext x; simp [A₁, φ]), hinvar hA₂m (by ext x; simp [A₂, φ])]

/-- Discrete Poincaré / Efron–Stein inequality on `rademacherSeqLaw p`. -/
theorem variance_le_tsum_integral_rademacherGrad_sq {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) :
    Var[F; rademacherSeqLaw p] ≤
      ∑' k : ℕ, ∫ x, (rademacherGrad p k F x) ^ 2 ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  let A : ℕ → MeasurableSpace (ℕ → ℝ) :=
    fun m ↦ Filtration.piFinset (X := fun _ : ℕ ↦ ℝ) (Finset.range m)
  have hA : ∀ m, A m ≤ MeasurableSpace.pi := fun m ↦ Filtration.piFinset.le _
  have hmono : Monotone A := fun _ _ h ↦ Filtration.piFinset.mono (Finset.range_mono h)
  have hsup : ⨆ m, A m = MeasurableSpace.pi := by
    refine le_antisymm (iSup_le hA) (iSup_le fun k ↦ le_iSup_of_le (k + 1) ?_)
    let r : (ℕ → ℝ) → (↑(Finset.range (k + 1) : Set ℕ) → ℝ) :=
      Set.domRestrict (Finset.range (k + 1) : Set ℕ)
    let ki : ↑(Finset.range (k + 1) : Set ℕ) :=
      ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩
    have heq : (fun x : ℕ → ℝ ↦ x k) =
        (fun y : ↑(Finset.range (k + 1) : Set ℕ) → ℝ ↦ y ki) ∘ r := rfl
    rw [show A (k + 1) = MeasurableSpace.comap r MeasurableSpace.pi from
      Filtration.piFinset_eq_comap_restrict _, heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply ki).comap_le
  have hnorm_sq (w : Lp ℝ 2 μ) : ‖w‖ ^ 2 = ∫ x, (w x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  have hstep (m : ℕ) : Var[μ[F | A m]; μ] ≤
      ∑' k : ℕ, ∫ x, (rademacherGrad p k F x) ^ 2 ∂μ := by
    have hdep : ∀ x y : ℕ → ℝ, (∀ i < m, x i = y i) → μ[F | A m] x = μ[F | A m] y := fun x y hxy ↦
      stronglyMeasurable_condExp.dependsOn_of_piFinset fun i hi ↦ hxy i (Finset.mem_range.mp hi)
    refine (variance_le_sum_range_of_dependsOn hp m (hF.1.condExp one_le_two) hdep).trans ?_
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (Summable.sum_le_tsum (Finset.range m) (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hF.2)
    have hgrad_ae : rademacherGrad p k (μ[F | A m]) =ᵐ[μ] μ[rademacherGrad p k F | A m] := by
      have hpos_ae := condExp_update_piFinset_ae_eq hp hk (Or.inl rfl) hF.1
      have hneg_ae := condExp_update_piFinset_ae_eq hp hk (Or.inr rfl) hF.1
      have hsub := condExp_sub ((memLp_rademacherFlipPos hp k hF.1).integrable one_le_two)
        ((memLp_rademacherFlipNeg hp k hF.1).integrable one_le_two) (A m)
      have hsmul := condExp_smul (Real.sqrt (p k * (1 - p k)))
        (fun x ↦ rademacherFlipPos k F x - rademacherFlipNeg k F x) (A m) (μ := μ)
      filter_upwards [hpos_ae, hneg_ae, hsub, hsmul] with x hp1 hn1 hs hm1
      rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply, hp1, hn1]
      exact (hm1.trans (congrArg (Real.sqrt (p k * (1 - p k)) * ·) hs)).symm
    let z : Lp ℝ 2 μ := (memLp_rademacherGrad hp k hF.1).toLp (rademacherGrad p k F)
    have hsq_le : ‖(condExpL2 ℝ ℝ (hA m) z : Lp ℝ 2 μ)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2; rw [Lp.norm_def, Lp.norm_def]
      exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mpr
        (eLpNorm_condExpL2_le (𝕜 := ℝ) (hA m) z)
    rw [hnorm_sq, hnorm_sq] at hsq_le
    have hlhs : ∫ x, (rademacherGrad p k (μ[F | A m]) x) ^ 2 ∂μ =
        ∫ x, ((condExpL2 ℝ ℝ (hA m) z : Lp ℝ 2 μ) x) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae, MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (hA m)
        (memLp_rademacherGrad hp k hF.1)] with x h1 h2; rw [h1, h2]
    have hrhs : ∫ x, (z x) ^ 2 ∂μ = ∫ x, (rademacherGrad p k F x) ^ 2 ∂μ :=
      integral_congr_ae (by
        filter_upwards [MemLp.coeFn_toLp (memLp_rademacherGrad hp k hF.1)] with x hx; rw [hx])
    linarith
  let zF : Lp ℝ 2 μ := hF.1.toLp F
  have htend_proj := tendsto_condExpL2_monotone hA hmono zF
  have hlim_eq : (condExpL2 ℝ ℝ (iSup_le hA) zF : Lp ℝ 2 μ) = zF := by
    ext1
    have hce : μ[F | ⨆ m, A m] =ᵐ[μ] F := by
      rw [hsup]
      exact condExp_of_aestronglyMeasurable' le_rfl hF.1.aestronglyMeasurable
        (hF.1.integrable one_le_two)
    exact (MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (iSup_le hA) hF.1).trans
      (hce.trans (MemLp.coeFn_toLp hF.1).symm)
  rw [hlim_eq] at htend_proj
  have htend_norm : Tendsto (fun m ↦ ‖(condExpL2 ℝ ℝ (hA m) zF : Lp ℝ 2 μ)‖ ^ 2) atTop
      (𝓝 (‖zF‖ ^ 2)) := ((continuous_norm.pow 2).tendsto zF).comp htend_proj
  have htend_var : Tendsto (fun m ↦ Var[μ[F | A m]; μ]) atTop (𝓝 Var[F; μ]) := by
    have hvar_eq (m) : Var[μ[F | A m]; μ] =
        ‖(condExpL2 ℝ ℝ (hA m) zF : Lp ℝ 2 μ)‖ ^ 2 - (∫ x, F x ∂μ) ^ 2 := by
      rw [variance_eq_sub (hF.1.condExp one_le_two), integral_condExp (hA m), hnorm_sq]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (hA m) hF.1] with x hx
      change (μ[F | A m] x) ^ 2 = ((condExpL2 ℝ ℝ (hA m) zF : Lp ℝ 2 μ) x) ^ 2; rw [hx]
    have hvarF : Var[F; μ] = ‖zF‖ ^ 2 - (∫ x, F x ∂μ) ^ 2 := by
      rw [variance_eq_sub hF.1, hnorm_sq]; congr 1
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hF.1] with x hx
      change (F x) ^ 2 = (zF x) ^ 2; rw [hx]
    simp_rw [hvar_eq, hvarF]; exact htend_norm.sub tendsto_const_nhds
  exact le_of_tendsto htend_var (Filter.Eventually.of_forall hstep)

/-- Law-transfer form of the discrete Poincaré inequality for any random sequence `X` with law
`rademacherSeqLaw p`. -/
theorem HasLaw.variance_comp_le_tsum_integral_rademacherGrad_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {X : Ω → ℕ → ℝ} (hX : HasLaw X (rademacherSeqLaw p) P)
    {F : (ℕ → ℝ) → ℝ} (hF : InRademacherSobolev p F) :
    Var[F ∘ X; P] ≤ ∑' k : ℕ, ∫ ω, (rademacherGrad p k F (X ω)) ^ 2 ∂P := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hvar : Var[F ∘ X; P] = Var[F; rademacherSeqLaw p] := by
    have hmem : MemLp (F ∘ X) 2 P := by
      have h1 := hF.1; rw [← hX.map_eq] at h1
      exact (memLp_map_measure_iff h1.aestronglyMeasurable hX.aemeasurable).mp h1
    rw [variance_eq_sub hmem, variance_eq_sub hF.1]
    have h1 := hX.integral_comp hF.1.aestronglyMeasurable
    have h2 := hX.integral_comp (f := fun x ↦ (F x) ^ 2) (hF.1.aestronglyMeasurable.pow 2)
    change (∫ ω, ((fun x ↦ (F x) ^ 2) ∘ X) ω ∂P) - (∫ ω, (F ∘ X) ω ∂P) ^ 2 =
      (∫ x, (F x) ^ 2 ∂(rademacherSeqLaw p)) - (∫ x, F x ∂(rademacherSeqLaw p)) ^ 2
    rw [h1, h2]
  rw [hvar]
  exact (variance_le_tsum_integral_rademacherGrad_sq hp hF).trans_eq <| tsum_congr fun k ↦
    (hX.integral_comp (f := fun x ↦ (rademacherGrad p k F x) ^ 2)
      ((memLp_rademacherGrad hp k hF.1).aestronglyMeasurable.pow 2)).symm

end ProbabilityTheory
