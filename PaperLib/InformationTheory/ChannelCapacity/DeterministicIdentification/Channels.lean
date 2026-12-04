module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Canonical Continuous-Input Memoryless Channel Kernels

Canonical Markov kernel definitions for the standard continuous-input memoryless channels in
deterministic identification:

- `PaperLib.InformationTheory.bernoulliMeasure`,
  `PaperLib.InformationTheory.bernoulliRestrictedKernel`, and
  `PaperLib.InformationTheory.bernoulliKernel`: the Bernoulli channel $B(y \mid x)$ on
  $[a, b] \subseteq [0, 1]$ and on $[0, 1]$ with binary output `Fin 2`, together with the bridge
  `PaperLib.InformationTheory.bernoulliMeasure_eq_probabilityTheory_bernoulliMeasure` to Mathlib's
  `ProbabilityTheory.bernoulliMeasure`.
- `PaperLib.InformationTheory.poissonKernel` and `PaperLib.InformationTheory.poissonPeakKernel`:
  the Poisson channel $P(y \mid x) = \mathrm{Pois}(x)$ on $\mathbb{R}_{\ge 0}$ and under peak
  constraint $x \in [0, A]$.
- `PaperLib.InformationTheory.awgnRealKernel`: the additive white Gaussian noise channel
  $G(y \mid x) = \mathcal{N}(x, v)$ on $\mathbb{R}$ with variance $v \in \mathbb{R}_{\ge 0}$.

## Main declarations

- `PaperLib.InformationTheory.bernoulliMeasure`,
  `PaperLib.InformationTheory.bernoulliMeasure_def`,
  `PaperLib.InformationTheory.isFiniteMeasure_bernoulliMeasure`,
  `PaperLib.InformationTheory.isProbabilityMeasure_bernoulliMeasure`,
  `PaperLib.InformationTheory.bernoulliMeasure_eq_probabilityTheory_bernoulliMeasure`,
  `PaperLib.InformationTheory.bernoulliMeasure_singleton_zero`,
  `PaperLib.InformationTheory.bernoulliMeasure_singleton_one`,
  `PaperLib.InformationTheory.bernoulliMeasure_real_singleton_zero`,
  `PaperLib.InformationTheory.bernoulliMeasure_real_singleton_one`
- `PaperLib.InformationTheory.bernoulliRestrictedKernel`,
  `PaperLib.InformationTheory.bernoulliRestrictedKernel_apply`,
  `PaperLib.InformationTheory.isMarkovKernel_bernoulliRestrictedKernel`,
  `PaperLib.InformationTheory.bernoulliKernel`, `PaperLib.InformationTheory.bernoulliKernel_def`,
  `PaperLib.InformationTheory.bernoulliKernel_apply`,
  `PaperLib.InformationTheory.isMarkovKernel_bernoulliKernel`
- `PaperLib.InformationTheory.poissonKernel`, `PaperLib.InformationTheory.poissonKernel_apply`,
  `PaperLib.InformationTheory.isMarkovKernel_poissonKernel`,
  `PaperLib.InformationTheory.poissonPeakKernel`,
  `PaperLib.InformationTheory.poissonPeakKernel_apply`,
  `PaperLib.InformationTheory.isMarkovKernel_poissonPeakKernel`
- `PaperLib.InformationTheory.awgnRealKernel`, `PaperLib.InformationTheory.awgnRealKernel_apply`,
  `PaperLib.InformationTheory.isMarkovKernel_awgnRealKernel`

## References

- Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI `10.1007/978-3-030-61871-1`.
- Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  ISBN `978-0-471-24195-9`.
- Mohammad J. Salariseddigh, Uzi Pereg, Holger Boche, and Christian Deppe, *Deterministic
  Identification Over Channels With Power Constraints*, IEEE ICC 2021,
  DOI `10.1109/icc42927.2021.9500406`.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace PaperLib.InformationTheory

/-! ### Bernoulli and restricted Bernoulli channels -/

section Bernoulli

/-- Binary Bernoulli distribution on `Fin 2` assigning mass `1 - p` to `0` and `p` to `1`. -/
noncomputable def bernoulliMeasure (p : ℝ) : MeasureTheory.Measure (Fin 2) :=
  ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac 0 +
    ENNReal.ofReal p • MeasureTheory.Measure.dirac 1

/-- Definitional unfolding of `bernoulliMeasure`. -/
theorem bernoulliMeasure_def (p : ℝ) :
    PaperLib.InformationTheory.bernoulliMeasure p =
      ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac 0 +
        ENNReal.ofReal p • MeasureTheory.Measure.dirac 1 := by
  rfl

instance isFiniteMeasure_bernoulliMeasure (p : ℝ) :
    MeasureTheory.IsFiniteMeasure (PaperLib.InformationTheory.bernoulliMeasure p) where
  measure_univ_lt_top := by
    rw [bernoulliMeasure_def, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- For `p ∈ [0, 1]`, `bernoulliMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.IsProbabilityMeasure (PaperLib.InformationTheory.bernoulliMeasure p) where
  measure_univ := by
    rw [bernoulliMeasure_def, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]

/-- For `p ∈ [0, 1]`, `PaperLib.InformationTheory.bernoulliMeasure p` coincides with Mathlib's
`ProbabilityTheory.bernoulliMeasure (1 : Fin 2) (0 : Fin 2) ⟨p, hp⟩`. -/
theorem bernoulliMeasure_eq_probabilityTheory_bernoulliMeasure {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    PaperLib.InformationTheory.bernoulliMeasure p =
      ProbabilityTheory.bernoulliMeasure (1 : Fin 2) (0 : Fin 2) ⟨p, hp⟩ := by
  rw [bernoulliMeasure_def, ProbabilityTheory.bernoulliMeasure_def, add_comm]
  have h1 : ENNReal.ofReal p = (unitInterval.toNNReal ⟨p, hp⟩ : ℝ≥0∞) := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hp.1]
    exact congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) (Subtype.ext rfl)
  have h0 : ENNReal.ofReal (1 - p) =
      (unitInterval.toNNReal (unitInterval.symm ⟨p, hp⟩) : ℝ≥0∞) := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (sub_nonneg.mpr hp.2)]
    exact congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) (Subtype.ext rfl)
  rw [h1, h0]
  rfl

@[simp]
theorem bernoulliMeasure_singleton_zero (p : ℝ) :
    PaperLib.InformationTheory.bernoulliMeasure p {0} = ENNReal.ofReal (1 - p) := by
  simp [bernoulliMeasure_def]

@[simp]
theorem bernoulliMeasure_singleton_one (p : ℝ) :
    PaperLib.InformationTheory.bernoulliMeasure p {1} = ENNReal.ofReal p := by
  simp [bernoulliMeasure_def]

@[simp]
theorem bernoulliMeasure_real_singleton_zero {p : ℝ} (hp : p ≤ 1) :
    (PaperLib.InformationTheory.bernoulliMeasure p).real {0} = 1 - p := by
  rw [MeasureTheory.measureReal_def, bernoulliMeasure_singleton_zero,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp)]

@[simp]
theorem bernoulliMeasure_real_singleton_one {p : ℝ} (hp : 0 ≤ p) :
    (PaperLib.InformationTheory.bernoulliMeasure p).real {1} = p := by
  rw [MeasureTheory.measureReal_def, bernoulliMeasure_singleton_one,
    ENNReal.toReal_ofReal hp]

private lemma measurable_bernoulliMeasure :
    Measurable PaperLib.InformationTheory.bernoulliMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  simp only [bernoulliMeasure_def, add_apply, smul_apply, smul_eq_mul]
  exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul
    measurable_const).add ((ENNReal.measurable_ofReal.comp measurable_id).mul measurable_const)

/-- Restricted Bernoulli Markov kernel $B|_{[a, b]} : [a, b] \to \mathcal{P}(\{0, 1\})$ on
`Set.Icc a b`. -/
noncomputable def bernoulliRestrictedKernel (a b : ℝ) :
    ProbabilityTheory.Kernel (Set.Icc a b) (Fin 2) where
  toFun x := PaperLib.InformationTheory.bernoulliMeasure x.1
  measurable' := by exact measurable_bernoulliMeasure.comp measurable_subtype_coe

/-- Application formula for `bernoulliRestrictedKernel`. -/
@[simp]
theorem bernoulliRestrictedKernel_apply (a b : ℝ) (x : Set.Icc a b) :
    bernoulliRestrictedKernel a b x = PaperLib.InformationTheory.bernoulliMeasure x.1 := by
  rfl

/-- For `0 ≤ a` and `b ≤ 1`, `bernoulliRestrictedKernel a b` is a Markov kernel. -/
theorem isMarkovKernel_bernoulliRestrictedKernel {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ProbabilityTheory.IsMarkovKernel (bernoulliRestrictedKernel a b) where
  isProbabilityMeasure x :=
    isProbabilityMeasure_bernoulliMeasure ⟨ha.trans x.2.1, x.2.2.trans hb⟩

/-- The full Bernoulli Markov kernel $B : [0, 1] \to \mathcal{P}(\{0, 1\})$. -/
noncomputable def bernoulliKernel : ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) 1) (Fin 2) :=
  bernoulliRestrictedKernel 0 1

/-- Definitional unfolding of `bernoulliKernel`. -/
theorem bernoulliKernel_def :
    bernoulliKernel = bernoulliRestrictedKernel 0 1 := by
  rfl

/-- Application formula for `bernoulliKernel`. -/
@[simp]
theorem bernoulliKernel_apply (x : Set.Icc (0 : ℝ) 1) :
    bernoulliKernel x = PaperLib.InformationTheory.bernoulliMeasure x.1 := by
  rfl

instance isMarkovKernel_bernoulliKernel :
    ProbabilityTheory.IsMarkovKernel bernoulliKernel := by
  rw [bernoulliKernel_def]
  exact isMarkovKernel_bernoulliRestrictedKernel le_rfl le_rfl

end Bernoulli

/-! ### Poisson and peak-constrained Poisson channels -/

section Poisson

private lemma measurable_poissonMeasure_nnreal :
    Measurable (fun r : ℝ≥0 ↦ ProbabilityTheory.poissonMeasure r) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hsum : ∀ r : ℝ≥0, ProbabilityTheory.poissonMeasure r s =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) *
        Measure.dirac n s := fun r ↦ by
    rw [ProbabilityTheory.poissonMeasure, Measure.sum_apply _ hs]
    refine tsum_congr fun n ↦ ?_
    rw [smul_apply, smul_eq_mul]
  simp_rw [hsum]
  refine Measurable.tsum fun n ↦ ?_
  have hterm : Measurable fun r : ℝ≥0 ↦
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) := by
    fun_prop
  exact (ENNReal.measurable_ofReal.comp hterm).mul measurable_const

/-- Unconstrained Poisson Markov kernel $r \mapsto \mathrm{Pois}(r)$ on $\mathbb{R}_{\ge 0}$. -/
noncomputable def poissonKernel : ProbabilityTheory.Kernel ℝ≥0 ℕ where
  toFun r := ProbabilityTheory.poissonMeasure r
  measurable' := by exact measurable_poissonMeasure_nnreal

/-- Application formula for `poissonKernel`. -/
@[simp]
theorem poissonKernel_apply (r : ℝ≥0) :
    poissonKernel r = ProbabilityTheory.poissonMeasure r := by
  rfl

instance isMarkovKernel_poissonKernel :
    ProbabilityTheory.IsMarkovKernel poissonKernel where
  isProbabilityMeasure r := by
    rw [poissonKernel_apply]
    infer_instance

/-- Peak-constrained Poisson Markov kernel $P : [0, A] \to \mathcal{P}(\mathbb{N})$ sending
$x \mapsto \mathrm{Pois}(x)$ for `x ∈ [0, A]`. -/
noncomputable def poissonPeakKernel (A : ℝ) :
    ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) A) ℕ where
  toFun x := ProbabilityTheory.poissonMeasure ⟨x.1, x.2.1⟩
  measurable' := by
    have hnn : Measurable (fun x : Set.Icc (0 : ℝ) A ↦ (⟨x.1, x.2.1⟩ : ℝ≥0)) :=
      Measurable.subtype_mk measurable_subtype_coe
    exact measurable_poissonMeasure_nnreal.comp hnn

/-- Application formula for `poissonPeakKernel`. -/
@[simp]
theorem poissonPeakKernel_apply (A : ℝ) (x : Set.Icc (0 : ℝ) A) :
    poissonPeakKernel A x = ProbabilityTheory.poissonMeasure ⟨x.1, x.2.1⟩ := by
  rfl

instance isMarkovKernel_poissonPeakKernel (A : ℝ) :
    ProbabilityTheory.IsMarkovKernel (poissonPeakKernel A) where
  isProbabilityMeasure x := by
    let r : ℝ≥0 := ⟨x.1, x.2.1⟩
    rw [poissonPeakKernel_apply]
    change MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.poissonMeasure r)
    infer_instance

end Poisson

/-! ### Additive white Gaussian noise channel -/

section AWGN

/-- Additive white Gaussian noise (AWGN) Markov kernel $x \mapsto \mathcal{N}(x, v)$ on
$\mathbb{R}$ with variance $v \in \mathbb{R}_{\ge 0}$. -/
noncomputable def awgnRealKernel (v : ℝ≥0) : ProbabilityTheory.Kernel ℝ ℝ where
  toFun x := ProbabilityTheory.gaussianReal x v
  measurable' := by
    exact ProbabilityTheory.measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

/-- Application formula for `awgnRealKernel`. -/
@[simp]
theorem awgnRealKernel_apply (v : ℝ≥0) (x : ℝ) :
    awgnRealKernel v x = ProbabilityTheory.gaussianReal x v := by
  rfl

instance isMarkovKernel_awgnRealKernel (v : ℝ≥0) :
    ProbabilityTheory.IsMarkovKernel (awgnRealKernel v) where
  isProbabilityMeasure x := by
    rw [awgnRealKernel_apply]
    infer_instance

end AWGN

end PaperLib.InformationTheory
