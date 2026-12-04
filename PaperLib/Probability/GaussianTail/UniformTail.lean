module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.LargeDeviations.SequentialSpeed
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Chi.Basic

import PaperLib.Probability.LargeDeviations.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Relations

/-!
# Uniform Gaussian Tails, Euclidean Norm Stability, and Triangular-Array Maxima

Uniform Gaussian tail classes for indexed families of probability measures and random variables,
standard Gaussian and chi-distribution verifications (with sharpness and separation witnesses),
finite-dimensional Euclidean $\ell^2$-norm stability, and the quadratic-rate LDP at speed $\log N$
for maxima of independent triangular arrays with uniform Gaussian tails.

## Main declarations

- Uniform tail classes & closure API: `HasUniformGaussianUpperTailLaw`,
  `HasUniformSubgaussianTailLaw`, `HasUniformGaussianTailLaw` (with
  `hasUniformGaussianTailLaw_iff_log_div_sq`), and random-variable counterparts.
- Gaussian, chi, and sharpness witnesses: `hasUniformGaussianTailLaw_const_gaussianReal`,
  `hasUniformSubgaussianTailLaw_chiMeasure`, `hasUniformGaussianTailLaw_chiMeasure`, and
  `not_hasUniformGaussianTailLaw_chiMeasure_inv_succ`.
- Euclidean $\ell^2$-norm stability: `sqrt_sum_sq_hasUniformSubgaussianTailLaw` and
  `finset_sqrt_sum_sq_hasUniformGaussianTail`.
- Triangular-array maxima LDP at speed $\log N$: `edgeQuadraticRate`, `triangularRowMax`,
  and `hasLDP_triangularRowMax_of_hasUniformGaussianTailLaw`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology
namespace ProbabilityTheory

/-! ### Uniform Gaussian Tail Predicates and Closure Properties -/

section Definitions

variable {ι κ Ω : Type*}

/-- Uniform Gaussian upper tail: `(μ i).real (Ioi x) ≤ exp (-(1 - ε) x ^ 2 / 2)` uniformly. -/
def HasUniformGaussianUpperTailLaw (μ : ι → Measure ℝ) : Prop :=
  (∀ i, IsProbabilityMeasure (μ i)) ∧ ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀,
    (μ i).real (Set.Ioi x) ≤ Real.exp (-(1 - ε) * x ^ 2 / 2)

/-- Definitional unfolding of `HasUniformGaussianUpperTailLaw`. -/
theorem hasUniformGaussianUpperTailLaw_def (μ : ι → Measure ℝ) :
    HasUniformGaussianUpperTailLaw μ ↔ (∀ i, IsProbabilityMeasure (μ i)) ∧
      ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀,
        (μ i).real (Set.Ioi x) ≤ Real.exp (-(1 - ε) * x ^ 2 / 2) := Iff.rfl

/-- Uniform subgaussian tail: `(μ i).real {y | x < |y|} ≤ exp (-(1 - ε) x ^ 2 / 2)` uniformly. -/
def HasUniformSubgaussianTailLaw (μ : ι → Measure ℝ) : Prop :=
  (∀ i, IsProbabilityMeasure (μ i)) ∧ ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀,
    (μ i).real {y | x < |y|} ≤ Real.exp (-(1 - ε) * x ^ 2 / 2)

/-- Definitional unfolding of `HasUniformSubgaussianTailLaw`. -/
theorem hasUniformSubgaussianTailLaw_def (μ : ι → Measure ℝ) :
    HasUniformSubgaussianTailLaw μ ↔ (∀ i, IsProbabilityMeasure (μ i)) ∧
      ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀,
        (μ i).real {y | x < |y|} ≤ Real.exp (-(1 - ε) * x ^ 2 / 2) := Iff.rfl

/-- Uniform Gaussian tail: `exp (-(1 + ε) x ^ 2 / 2) ≤ (μ i).real (Ioi x)` and
`(μ i).real {y | x < |y|} ≤ exp (-(1 - ε) x ^ 2 / 2)` uniformly for large `x`. -/
def HasUniformGaussianTailLaw (μ : ι → Measure ℝ) : Prop :=
  (∀ i, IsProbabilityMeasure (μ i)) ∧ ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀,
    Real.exp (-(1 + ε) * x ^ 2 / 2) ≤ (μ i).real (Set.Ioi x) ∧
      (μ i).real {y | x < |y|} ≤ Real.exp (-(1 - ε) * x ^ 2 / 2)

/-- Definitional unfolding of `HasUniformGaussianTailLaw`. -/
theorem hasUniformGaussianTailLaw_def (μ : ι → Measure ℝ) :
    HasUniformGaussianTailLaw μ ↔ (∀ i, IsProbabilityMeasure (μ i)) ∧
      ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀,
        Real.exp (-(1 + ε) * x ^ 2 / 2) ≤ (μ i).real (Set.Ioi x) ∧
          (μ i).real {y | x < |y|} ≤ Real.exp (-(1 - ε) * x ^ 2 / 2) := Iff.rfl

/-- Equivalence between `HasUniformGaussianTailLaw` and uniform convergence
`-Real.log ((μ i).real ·) / x ^ 2 → 1 / 2` (guarded by `0 < (μ i).real (Ioi x)`). -/
theorem hasUniformGaussianTailLaw_iff_log_div_sq (μ : ι → Measure ℝ) :
    HasUniformGaussianTailLaw μ ↔ (∀ i, IsProbabilityMeasure (μ i)) ∧
      ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀, 0 < (μ i).real (Set.Ioi x) ∧
        |(-Real.log ((μ i).real {y | x < |y|})) / x ^ 2 - 1 / 2| ≤ ε ∧
        |(-Real.log ((μ i).real (Set.Ioi x))) / x ^ 2 - 1 / 2| ≤ ε := by
  constructor <;> rintro ⟨hprob, h⟩
  · refine ⟨hprob, fun ε hε ↦ let ⟨x₀, hx₀, hx⟩ := h (2 * ε) (by positivity);
      ⟨x₀, hx₀, fun i x hx_ge ↦ ?_⟩⟩
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos (hx₀.trans_le hx_ge)
    obtain ⟨hlb, hub⟩ := hx i x hx_ge; let _ := hprob i
    have hmono : (μ i).real (Set.Ioi x) ≤ (μ i).real {y | x < |y|} :=
      measureReal_mono fun y hy ↦ (Set.mem_Ioi.1 hy).trans_le (le_abs_self y)
    have hp1 : 0 < (μ i).real (Set.Ioi x) := (Real.exp_pos _).trans_le hlb
    have := (Real.le_log_iff_exp_le hp1).2 hlb
    have := (Real.log_le_iff_le_exp (hp1.trans_le hmono)).2 hub; have := Real.log_le_log hp1 hmono
    refine ⟨hp1, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
      first | (rw [le_sub_iff_add_le, le_div_iff₀ hx2]; linarith)
            | (rw [sub_le_iff_le_add, div_le_iff₀ hx2]; linarith)
  · refine ⟨hprob, fun ε hε ↦ let ⟨x₀, hx₀, hx⟩ := h (ε / 2) (half_pos hε);
      ⟨x₀, hx₀, fun i x hx_ge ↦ ?_⟩⟩
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos (hx₀.trans_le hx_ge)
    obtain ⟨hp1, h_abs, h_gt⟩ := hx i x hx_ge; let _ := hprob i
    have hmono : (μ i).real (Set.Ioi x) ≤ (μ i).real {y | x < |y|} :=
      measureReal_mono fun y hy ↦ (Set.mem_Ioi.1 hy).trans_le (le_abs_self y)
    have h1 := (div_le_iff₀ hx2).1 (by linarith [(abs_le.1 h_gt).2] :
      (-Real.log ((μ i).real (Set.Ioi x))) / x ^ 2 ≤ (1 + ε) / 2)
    have h2 := (le_div_iff₀ hx2).1 (by linarith [(abs_le.1 h_abs).1] :
      (1 - ε) / 2 ≤ (-Real.log ((μ i).real {y | x < |y|})) / x ^ 2)
    exact ⟨(Real.le_log_iff_exp_le hp1).1 (by linarith),
      (Real.log_le_iff_le_exp (hp1.trans_le hmono)).1 (by linarith)⟩

variable {μ : ι → Measure ℝ} {ν : κ → Measure ℝ}

/-- A uniform subgaussian tail implies a uniform Gaussian upper tail. -/
theorem HasUniformSubgaussianTailLaw.hasUniformGaussianUpperTailLaw
    (h : HasUniformSubgaussianTailLaw μ) : HasUniformGaussianUpperTailLaw μ :=
  ⟨h.1, fun ε hε ↦ let ⟨x₀, hx₀, hx⟩ := h.2 ε hε; ⟨x₀, hx₀, fun i x hx' ↦ let _ := h.1 i
    (measureReal_mono fun y hy ↦ (Set.mem_Ioi.1 hy).trans_le (le_abs_self y)).trans (hx i x hx')⟩⟩

/-- A uniform Gaussian tail implies a uniform subgaussian tail. -/
theorem HasUniformGaussianTailLaw.hasUniformSubgaussianTailLaw
    (h : HasUniformGaussianTailLaw μ) : HasUniformSubgaussianTailLaw μ :=
  ⟨h.1, fun ε hε ↦ let ⟨x₀, hx₀, hx⟩ := h.2 ε hε; ⟨x₀, hx₀, fun i x hx' ↦ (hx i x hx').2⟩⟩

/-- A uniform Gaussian tail implies a uniform Gaussian upper tail. -/
theorem HasUniformGaussianTailLaw.hasUniformGaussianUpperTailLaw
    (h : HasUniformGaussianTailLaw μ) : HasUniformGaussianUpperTailLaw μ :=
  h.hasUniformSubgaussianTailLaw.hasUniformGaussianUpperTailLaw

/-- Reindexing invariance of `HasUniformGaussianUpperTailLaw`. -/
theorem HasUniformGaussianUpperTailLaw.comp (h : HasUniformGaussianUpperTailLaw μ) (f : κ → ι) :
    HasUniformGaussianUpperTailLaw (μ ∘ f) :=
  ⟨fun k ↦ h.1 (f k), fun ε hε ↦ let ⟨x₀, hx₀, hx⟩ := h.2 ε hε; ⟨x₀, hx₀, fun k ↦ hx (f k)⟩⟩

/-- Reindexing invariance of `HasUniformSubgaussianTailLaw`. -/
theorem HasUniformSubgaussianTailLaw.comp (h : HasUniformSubgaussianTailLaw μ) (f : κ → ι) :
    HasUniformSubgaussianTailLaw (μ ∘ f) :=
  ⟨fun k ↦ h.1 (f k), fun ε hε ↦ let ⟨x₀, hx₀, hx⟩ := h.2 ε hε; ⟨x₀, hx₀, fun k ↦ hx (f k)⟩⟩

/-- Reindexing invariance of `HasUniformGaussianTailLaw`. -/
theorem HasUniformGaussianTailLaw.comp (h : HasUniformGaussianTailLaw μ) (f : κ → ι) :
    HasUniformGaussianTailLaw (μ ∘ f) :=
  ⟨fun k ↦ h.1 (f k), fun ε hε ↦ let ⟨x₀, hx₀, hx⟩ := h.2 ε hε; ⟨x₀, hx₀, fun k ↦ hx (f k)⟩⟩

private lemma tail_sumElim_aux (P : Measure ℝ → ℝ → ℝ → Prop)
    (hμ : ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀, P (μ i) ε x)
    (hν : ∀ ε > 0, ∃ x₀ > 0, ∀ k, ∀ x ≥ x₀, P (ν k) ε x) :
    ∀ ε > 0, ∃ x₀ > 0, ∀ s : ι ⊕ κ, ∀ x ≥ x₀, P (Sum.elim μ ν s) ε x := fun ε hε ↦
  let ⟨x₁, hx₁, h₁⟩ := hμ ε hε; let ⟨x₂, _, h₂⟩ := hν ε hε
  ⟨max x₁ x₂, lt_of_lt_of_le hx₁ (le_max_left _ _), fun s x hx ↦
    s.casesOn (fun i ↦ h₁ i x ((le_max_left _ _).trans hx))
      (fun k ↦ h₂ k x ((le_max_right _ _).trans hx))⟩

/-- Disjoint union stability of `HasUniformGaussianUpperTailLaw`. -/
theorem HasUniformGaussianUpperTailLaw.sumElim (hμ : HasUniformGaussianUpperTailLaw μ)
    (hν : HasUniformGaussianUpperTailLaw ν) : HasUniformGaussianUpperTailLaw (Sum.elim μ ν) :=
  ⟨Sum.rec hμ.1 hν.1, tail_sumElim_aux
    (fun m ε x ↦ m.real (Set.Ioi x) ≤ Real.exp (-(1 - ε) * x ^ 2 / 2)) hμ.2 hν.2⟩

/-- Disjoint union stability of `HasUniformSubgaussianTailLaw`. -/
theorem HasUniformSubgaussianTailLaw.sumElim (hμ : HasUniformSubgaussianTailLaw μ)
    (hν : HasUniformSubgaussianTailLaw ν) : HasUniformSubgaussianTailLaw (Sum.elim μ ν) :=
  ⟨Sum.rec hμ.1 hν.1, tail_sumElim_aux
    (fun m ε x ↦ m.real {y | x < |y|} ≤ Real.exp (-(1 - ε) * x ^ 2 / 2)) hμ.2 hν.2⟩

/-- Disjoint union stability of `HasUniformGaussianTailLaw`. -/
theorem HasUniformGaussianTailLaw.sumElim (hμ : HasUniformGaussianTailLaw μ)
    (hν : HasUniformGaussianTailLaw ν) : HasUniformGaussianTailLaw (Sum.elim μ ν) :=
  ⟨Sum.rec hμ.1 hν.1, tail_sumElim_aux (fun m ε x ↦ Real.exp (-(1 + ε) * x ^ 2 / 2) ≤
    m.real (Set.Ioi x) ∧ m.real {y | x < |y|} ≤ Real.exp (-(1 - ε) * x ^ 2 / 2)) hμ.2 hν.2⟩

/-- Scalar contraction by `|c i| ≤ 1` preserves `HasUniformSubgaussianTailLaw`. -/
theorem HasUniformSubgaussianTailLaw.map_const_mul
    (h : HasUniformSubgaussianTailLaw μ) {c : ι → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    HasUniformSubgaussianTailLaw (fun i ↦ (μ i).map (fun y ↦ c i * y)) := by
  have hm : ∀ i, Measurable (fun y : ℝ ↦ c i * y) := fun _ ↦ measurable_const.mul measurable_id
  refine ⟨fun i ↦ (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).2 (h.1 i),
    fun ε hε ↦ let ⟨x₀, hx₀, hx⟩ := h.2 ε hε; ⟨x₀, hx₀, fun i x hx_ge ↦ ?_⟩⟩
  let _ := h.1 i; dsimp only
  rw [map_measureReal_apply (hm i) (measurableSet_lt measurable_const continuous_abs.measurable)]
  exact (measureReal_mono fun y hy ↦ by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul] at hy ⊢
    exact hy.trans_le (mul_le_of_le_one_left (abs_nonneg y) (hc i))).trans (hx i x hx_ge)

/-- Pushforward by negation preserves `HasUniformSubgaussianTailLaw`. -/
theorem HasUniformSubgaussianTailLaw.map_neg (h : HasUniformSubgaussianTailLaw μ) :
    HasUniformSubgaussianTailLaw (fun i ↦ (μ i).map (fun y ↦ -y)) := by
  simpa only [neg_one_mul] using h.map_const_mul (c := fun _ ↦ (-1 : ℝ)) (fun _ ↦ by norm_num)

/-- Pushforward by `abs` preserves `HasUniformSubgaussianTailLaw`. -/
theorem HasUniformSubgaussianTailLaw.map_abs (h : HasUniformSubgaussianTailLaw μ) :
    HasUniformSubgaussianTailLaw (fun i ↦ (μ i).map (fun y ↦ |y|)) := by
  refine ⟨fun i ↦
    (Measure.isProbabilityMeasure_map_iff continuous_abs.measurable.aemeasurable).2 (h.1 i),
    fun ε hε ↦ let ⟨x₀, hx₀, hx⟩ := h.2 ε hε; ⟨x₀, hx₀, fun i x hx_ge ↦ ?_⟩⟩
  rw [map_measureReal_apply continuous_abs.measurable
    (measurableSet_lt measurable_const continuous_abs.measurable)]
  simpa only [Set.preimage_ofPred_eq, abs_abs] using hx i x hx_ge

section RandomVariables

variable [MeasurableSpace Ω]

private lemma map_measureReal_Ioi_eq {P : Measure Ω} {f : Ω → ℝ} (hf : AEMeasurable f P)
    (x : ℝ) : (P.map f).real (Set.Ioi x) = P.real {ω | x < f ω} :=
  map_measureReal_apply_of_aemeasurable hf measurableSet_Ioi

private lemma map_measureReal_abs_gt_eq {P : Measure Ω} {f : Ω → ℝ} (hf : AEMeasurable f P)
    (x : ℝ) : (P.map f).real {y | x < |y|} = P.real {ω | x < |f ω|} :=
  map_measureReal_apply_of_aemeasurable hf
    (measurableSet_lt measurable_const continuous_abs.measurable)

private lemma rv_law_iff_aux {X : ι → Ω → ℝ} {P : Measure Ω} {A B : ι → ℝ → ℝ → Prop}
    (heq : ∀ i, AEMeasurable (X i) P → ∀ ε x, A i ε x ↔ B i ε x) :
    (IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧
      (∀ i, IsProbabilityMeasure (P.map (X i))) ∧ ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀, A i ε x) ↔
    (IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧
      ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀, B i ε x) :=
  ⟨fun ⟨hP, hm, _, h⟩ ↦ ⟨hP, hm, fun ε hε ↦ let ⟨x₀, hx₀, hx⟩ := h ε hε;
      ⟨x₀, hx₀, fun i x hx' ↦ (heq i (hm i) ε x).1 (hx i x hx')⟩⟩,
    fun ⟨hP, hm, h⟩ ↦ ⟨hP, hm, fun i ↦ (Measure.isProbabilityMeasure_map_iff (hm i)).2 hP,
      fun ε hε ↦ let ⟨x₀, hx₀, hx⟩ := h ε hε;
        ⟨x₀, hx₀, fun i x hx' ↦ (heq i (hm i) ε x).2 (hx i x hx')⟩⟩⟩

/-- Random-variable family with a uniform Gaussian upper tail on `(Ω, P)`. -/
def HasUniformGaussianUpperTail (X : ι → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧
    HasUniformGaussianUpperTailLaw (fun i ↦ P.map (X i))

/-- Definitional unfolding of `HasUniformGaussianUpperTail`. -/
theorem hasUniformGaussianUpperTail_def (X : ι → Ω → ℝ) (P : Measure Ω) :
    HasUniformGaussianUpperTail X P ↔ IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧
      HasUniformGaussianUpperTailLaw (fun i ↦ P.map (X i)) := Iff.rfl

/-- Explicit probability-measure formulation of `HasUniformGaussianUpperTail`. -/
theorem hasUniformGaussianUpperTail_iff_real (X : ι → Ω → ℝ) (P : Measure Ω) :
    HasUniformGaussianUpperTail X P ↔ IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧
      ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀, P.real {ω | x < X i ω} ≤ Real.exp (-(1 - ε) * x ^ 2 / 2) :=
  rv_law_iff_aux fun i hm _ x ↦ by rw [map_measureReal_Ioi_eq hm x]

/-- Random-variable family with a uniform subgaussian tail on `(Ω, P)`. -/
def HasUniformSubgaussianTail (X : ι → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧
    HasUniformSubgaussianTailLaw (fun i ↦ P.map (X i))

/-- Definitional unfolding of `HasUniformSubgaussianTail`. -/
theorem hasUniformSubgaussianTail_def (X : ι → Ω → ℝ) (P : Measure Ω) :
    HasUniformSubgaussianTail X P ↔ IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧
      HasUniformSubgaussianTailLaw (fun i ↦ P.map (X i)) := Iff.rfl

/-- Explicit probability-measure formulation of `HasUniformSubgaussianTail`. -/
theorem hasUniformSubgaussianTail_iff_real (X : ι → Ω → ℝ) (P : Measure Ω) :
    HasUniformSubgaussianTail X P ↔ IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧
      ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀,
        P.real {ω | x < |X i ω|} ≤ Real.exp (-(1 - ε) * x ^ 2 / 2) :=
  rv_law_iff_aux fun i hm _ x ↦ by rw [map_measureReal_abs_gt_eq hm x]

/-- Random-variable family with a uniform Gaussian tail on `(Ω, P)`. -/
def HasUniformGaussianTail (X : ι → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧
    HasUniformGaussianTailLaw (fun i ↦ P.map (X i))

/-- Definitional unfolding of `HasUniformGaussianTail`. -/
theorem hasUniformGaussianTail_def (X : ι → Ω → ℝ) (P : Measure Ω) :
    HasUniformGaussianTail X P ↔ IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧
      HasUniformGaussianTailLaw (fun i ↦ P.map (X i)) := Iff.rfl

/-- Explicit probability-measure formulation of `HasUniformGaussianTail`. -/
theorem hasUniformGaussianTail_iff_real (X : ι → Ω → ℝ) (P : Measure Ω) :
    HasUniformGaussianTail X P ↔ IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧
      ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ x ≥ x₀,
        Real.exp (-(1 + ε) * x ^ 2 / 2) ≤ P.real {ω | x < X i ω} ∧
          P.real {ω | x < |X i ω|} ≤ Real.exp (-(1 - ε) * x ^ 2 / 2) :=
  rv_law_iff_aux fun i hm _ x ↦ by rw [map_measureReal_Ioi_eq hm x, map_measureReal_abs_gt_eq hm x]

variable {X : ι → Ω → ℝ} {P : Measure Ω}

/-- Uniform subgaussian tails imply uniform Gaussian upper tails for random variables. -/
theorem HasUniformSubgaussianTail.hasUniformGaussianUpperTail (h : HasUniformSubgaussianTail X P) :
    HasUniformGaussianUpperTail X P := ⟨h.1, h.2.1, h.2.2.hasUniformGaussianUpperTailLaw⟩

/-- Uniform Gaussian tails imply uniform subgaussian tails for random variables. -/
theorem HasUniformGaussianTail.hasUniformSubgaussianTail (h : HasUniformGaussianTail X P) :
    HasUniformSubgaussianTail X P := ⟨h.1, h.2.1, h.2.2.hasUniformSubgaussianTailLaw⟩

/-- Uniform Gaussian tails imply uniform Gaussian upper tails for random variables. -/
theorem HasUniformGaussianTail.hasUniformGaussianUpperTail (h : HasUniformGaussianTail X P) :
    HasUniformGaussianUpperTail X P := h.hasUniformSubgaussianTail.hasUniformGaussianUpperTail

/-- Reindexing invariance of `HasUniformGaussianUpperTail`. -/
theorem HasUniformGaussianUpperTail.comp (h : HasUniformGaussianUpperTail X P) (f : κ → ι) :
    HasUniformGaussianUpperTail (X ∘ f) P := ⟨h.1, fun k ↦ h.2.1 (f k), h.2.2.comp f⟩

/-- Reindexing invariance of `HasUniformSubgaussianTail`. -/
theorem HasUniformSubgaussianTail.comp (h : HasUniformSubgaussianTail X P) (f : κ → ι) :
    HasUniformSubgaussianTail (X ∘ f) P := ⟨h.1, fun k ↦ h.2.1 (f k), h.2.2.comp f⟩

/-- Reindexing invariance of `HasUniformGaussianTail`. -/
theorem HasUniformGaussianTail.comp (h : HasUniformGaussianTail X P) (f : κ → ι) :
    HasUniformGaussianTail (X ∘ f) P := ⟨h.1, fun k ↦ h.2.1 (f k), h.2.2.comp f⟩

/-- Multiplying by scalars `|c i| ≤ 1` preserves `HasUniformSubgaussianTail`. -/
theorem HasUniformSubgaussianTail.const_mul (h : HasUniformSubgaussianTail X P)
    {c : ι → ℝ} (hc : ∀ i, |c i| ≤ 1) : HasUniformSubgaussianTail (fun i ω ↦ c i * X i ω) P :=
  ⟨h.1, fun i ↦ (h.2.1 i).const_mul (c i),
    (funext fun i ↦ (AEMeasurable.map_map_of_aemeasurable
      (measurable_const.mul measurable_id).aemeasurable (h.2.1 i)).symm) ▸ h.2.2.map_const_mul hc⟩

/-- Negating a family preserves `HasUniformSubgaussianTail`. -/
theorem HasUniformSubgaussianTail.neg (h : HasUniformSubgaussianTail X P) :
    HasUniformSubgaussianTail (fun i ω ↦ -X i ω) P := by
  simpa only [neg_one_mul] using h.const_mul (c := fun _ ↦ (-1 : ℝ)) (fun _ ↦ by norm_num)

/-- Taking absolute values preserves `HasUniformSubgaussianTail`. -/
theorem HasUniformSubgaussianTail.abs (h : HasUniformSubgaussianTail X P) :
    HasUniformSubgaussianTail (fun i ω ↦ |X i ω|) P :=
  ⟨h.1, fun i ↦ continuous_abs.measurable.aemeasurable.comp_aemeasurable (h.2.1 i),
    (funext fun i ↦ (AEMeasurable.map_map_of_aemeasurable
      continuous_abs.measurable.aemeasurable (h.2.1 i)).symm) ▸ h.2.2.map_abs⟩

/-- Almost-sure modulus domination transfers `HasUniformSubgaussianTail`. -/
theorem HasUniformSubgaussianTail.of_ae_abs_le {Y : ι → Ω → ℝ}
    (hX : HasUniformSubgaussianTail X P) (hY_meas : ∀ i, AEMeasurable (Y i) P)
    (hle : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ |X i ω|) : HasUniformSubgaussianTail Y P := by
  obtain ⟨hP, _, htail⟩ := (hasUniformSubgaussianTail_iff_real X P).1 hX
  exact (hasUniformSubgaussianTail_iff_real Y P).2 ⟨hP, hY_meas, fun ε hε ↦
    let ⟨x₀, hx₀, hx⟩ := htail ε hε; ⟨x₀, hx₀, fun i x hx' ↦
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
        ((hle i).mono fun _ hω (hy : x < _) ↦ hy.trans_le hω))).trans (hx i x hx')⟩⟩

end RandomVariables

end Definitions

/-! ### Standard Gaussian, Chi Distributions, and Sharpness Counterexamples -/

section Examples

private lemma integral_Ioi_mul_exp_neg_mul_sq {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    ∫ t in Set.Ioi x, t * Real.exp (-a * t ^ 2) = (2 * a)⁻¹ * Real.exp (-a * x ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ -(2 * a)⁻¹ * Real.exp (-a * t ^ 2)
  have hf_deriv : ∀ t ∈ Set.Ici x, HasDerivAt f (t * Real.exp (-a * t ^ 2)) t := fun t _ ↦
    (((hasDerivAt_pow 2 t).const_mul (-a)).exp.const_mul (-(2 * a)⁻¹)).congr_deriv
      (by field_simp [ha.ne']; ring)
  have hf_tendsto : Tendsto f atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -a * t ^ 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (n := 2) two_ne_zero).const_mul_atTop ha)).congr fun t ↦ by
          simp only [Function.comp_apply]; ring
    simpa [f] using (Real.tendsto_exp_atBot.comp hneg).const_mul (-(2 * a)⁻¹)
  simpa [f] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hf_deriv
    (fun t (ht : x < t) ↦ mul_nonneg (hx.trans ht.le) (Real.exp_pos _).le) hf_tendsto

/-- Any constant family of Dirac masses at `0` has a uniform subgaussian tail. -/
theorem hasUniformSubgaussianTailLaw_dirac_zero (ι : Type*) :
    HasUniformSubgaussianTailLaw (fun _ : ι ↦ Measure.dirac (0 : ℝ)) := by
  refine ⟨fun _ ↦ inferInstance, fun _ _ ↦ ⟨1, one_pos, fun _ x hx ↦ ?_⟩⟩
  rw [measureReal_def,
    Measure.dirac_apply' _ (measurableSet_lt measurable_const continuous_abs.measurable)]
  simp [show (0 : ℝ) ∉ {y : ℝ | x < |y|} by simp; linarith, Real.exp_nonneg]

/-- Any constant family of standard Gaussian laws satisfies `HasUniformGaussianTailLaw`. -/
theorem hasUniformGaussianTailLaw_const_gaussianReal (ι : Type*) :
    HasUniformGaussianTailLaw (fun _ : ι ↦ gaussianReal 0 1) := by
  refine ⟨fun _ ↦ inferInstance, fun ε hε ↦ ?_⟩
  let C : ℝ := 2 * Real.sqrt (2 * Real.pi); have hC : 0 < C := by positivity
  refine ⟨max 1 (2 * C / ε), lt_of_lt_of_le one_pos (le_max_left _ _), fun _ x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx; have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hQ_eq : (gaussianReal 0 1).real (Set.Ioi x) = gaussianQ x :=
    (gaussianQ_eq_measureReal_Ioi x).symm
  refine ⟨?_, ?_⟩
  · rw [hQ_eq]
    have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
    have hrat : (2 * x)⁻¹ ≤ x / (x ^ 2 + 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hx1]
    have hQ_lb : (C * x)⁻¹ * Real.exp (-x ^ 2 / 2) ≤ gaussianQ x :=
      (by rw [TauCeti.Probability.gaussianPDFReal_zero_one]; simp only [C]; field_simp :
        (C * x)⁻¹ * Real.exp (-x ^ 2 / 2) = (2 * x)⁻¹ * gaussianPDFReal 0 1 x).trans_le
        ((mul_le_mul_of_nonneg_right hrat hφ.le).trans
          ((lt_div_iff₀ hφ).1 (millsRatio_def x ▸ div_add_one_lt_millsRatio x)).le)
    have hCx_le : C * x ≤ Real.exp (ε * x ^ 2 / 2) :=
      (by nlinarith [(div_le_iff₀ hε).1 ((le_max_right _ _).trans hx), hx0] :
        C * x ≤ ε * x ^ 2 / 2 + 1).trans (Real.add_one_le_exp _)
    exact (by rw [← Real.exp_add]; congr 1; ring :
      Real.exp (-(1 + ε) * x ^ 2 / 2) =
        Real.exp (-(ε * x ^ 2 / 2)) * Real.exp (-x ^ 2 / 2)).trans_le
      ((mul_le_mul_of_nonneg_right
        (Real.exp_neg _ ▸ inv_anti₀ (by positivity) hCx_le) (Real.exp_pos _).le).trans hQ_lb)
  · have hneg : (gaussianReal 0 1).real (Set.Iio (-x)) = gaussianQ x := by
      rw [← hQ_eq, ← show (fun y : ℝ ↦ -y) ⁻¹' Set.Ioi x = Set.Iio (-x) by ext y; simp,
        ← map_measureReal_apply measurable_neg measurableSet_Ioi,
        IsGaussian.map_neg_eq_self _ (by simp [integral_id_gaussianReal])]
    have h_abs_le : (gaussianReal 0 1).real {y : ℝ | x < |y|} ≤ 2 * gaussianQ x :=
      (measureReal_mono (show {y : ℝ | x < |y|} ⊆ Set.Ioi x ∪ Set.Iio (-x) from
        fun y (hy : x < |y|) ↦ (le_total 0 y).imp (fun h ↦ by rwa [abs_of_nonneg h] at hy)
          (fun h ↦ Set.mem_Iio.2 (by rw [abs_of_nonpos h] at hy; linarith)))).trans
        ((measureReal_union_le _ _).trans_eq (by rw [hQ_eq, hneg, two_mul]))
    have := gaussianQ_le_half_mul_exp_neg_sq_div_two hx0
    have := Real.exp_le_exp.2 (show -x ^ 2 / 2 ≤ -(1 - ε) * x ^ 2 / 2 by nlinarith [sq_nonneg x])
    linarith

private theorem chiMeasure_const_bound_of_le (C : ℝ) :
    ∃ M > 0, ∀ k : ℝ, 0 < k → k ≤ C → (2 : ℝ) ^ (1 - k / 2) / Real.Gamma (k / 2) ≤ M := by
  obtain ⟨M₀, hM₀⟩ := Real.exists_abs_inv_Gamma_le 1
  refine ⟨max 1 (max C 0 * max M₀ 0), by positivity, fun k hk hkC ↦ ?_⟩
  have hk2 : 0 < k / 2 := half_pos hk
  have hinv_le : (Real.Gamma (k / 2))⁻¹ ≤ (k / 2) * max M₀ 0 := by
    rw [show (Real.Gamma (k / 2))⁻¹ = (k / 2) * (Real.Gamma (k / 2 + 1))⁻¹ by
      rw [Real.Gamma_add_one hk2.ne']; field_simp [hk2.ne', (Real.Gamma_pos_of_pos hk2).ne']]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((hM₀ (k / 2 + 1) (by linarith)).trans (le_max_left _ _))) hk2.le
  rw [div_eq_mul_inv]
  exact (mul_le_mul ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq
    (Real.rpow_one 2)) hinv_le (inv_nonneg.2 (Real.Gamma_pos_of_pos hk2).le) (by norm_num)).trans
    ((by ring : 2 * ((k / 2) * max M₀ 0) = k * max M₀ 0).trans_le
      ((mul_le_mul_of_nonneg_right (hkC.trans (le_max_left _ _)) (le_max_right _ _)).trans
        (le_max_right _ _)))

private lemma chiMeasure_real_Ioi_eq_integral {k : ℝ} (hk : 0 < k) (x : ℝ) :
    (chiMeasure k 1).real (Set.Ioi x) = ∫ t in Set.Ioi x, chiPDFReal k 1 t ∧
      Integrable (chiPDFReal k 1) := by
  have hdens : chiMeasure k 1 = volume.withDensity fun t ↦ ENNReal.ofReal (chiPDFReal k 1 t) := by
    rw [chiMeasure_eq_withDensity hk]; congr 1; funext t; exact chiPDF_eq_ofReal _ _ _
  have hpdf_int : Integrable (chiPDFReal k 1) :=
    let _ := isProbabilityMeasure_chiMeasure hk.le one_pos
    TauCeti.Probability.integrable_of_eq_withDensity hdens
      (measurable_chiPDFReal _ _).aemeasurable (ae_of_all _ (chiPDFReal_nonneg _ _))
  exact ⟨hdens ▸ TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (chiPDFReal_nonneg _ _)) measurableSet_Ioi
    (measurable_chiPDFReal _ _).aemeasurable, hpdf_int⟩

/-- Any family of unit-scale chi distributions with uniformly bounded degrees `0 ≤ u i ≤ C`
satisfies `HasUniformSubgaussianTailLaw`. -/
theorem hasUniformSubgaussianTailLaw_chiMeasure {ι : Type*} (C : ℝ) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ C) : HasUniformSubgaussianTailLaw (fun i ↦ chiMeasure (u i) 1) := by
  refine ⟨fun i ↦ isProbabilityMeasure_chiMeasure (hu i).1 one_pos, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM, hM_le⟩ := chiMeasure_const_bound_of_le C
  set δ : ℝ := min ε 1 / 2; set c₀ : ℝ := δ / 4; have hc₀_pos : 0 < c₀ := by positivity
  set m : ℕ := Nat.ceil (max (C - 1) 0)
  let B : ℝ := (Nat.factorial m : ℝ) / (c₀ / 2) ^ m * Real.exp c₀; let K : ℝ := M * B * (2 * c₀)⁻¹
  refine ⟨max 1 (Real.sqrt (K / c₀)), lt_of_lt_of_le one_pos (le_max_left _ _), fun i x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx; have hx_pos : 0 < x := one_pos.trans_le hx1
  rcases eq_or_lt_of_le (hu i).1 with hzero | hk_pos
  · dsimp only
    rw [← hzero, chiMeasure_zero one_pos, measureReal_def,
      Measure.dirac_apply' _ (measurableSet_lt measurable_const continuous_abs.measurable)]
    simp [show (0 : ℝ) ∉ {y : ℝ | x < |y|} by simp; linarith, Real.exp_nonneg]
  · obtain ⟨h_meas_int, hpdf_int⟩ := chiMeasure_real_Ioi_eq_integral hk_pos x
    have hint_tail : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-c₀ * t ^ 2)) (Set.Ioi x) :=
      by_contra fun hnot ↦ (by positivity : 0 < (2 * c₀)⁻¹ * Real.exp (-c₀ * x ^ 2)).ne'
        (integral_Ioi_mul_exp_neg_mul_sq hc₀_pos hx_pos.le ▸ integral_undef hnot)
    have hpt : ∀ t ∈ Set.Ioi x, chiPDFReal (u i) 1 t ≤
        M * B * Real.exp (-(1 - δ) * x ^ 2 / 2) * (t * Real.exp (-c₀ * t ^ 2)) := fun t ht ↦ by
      have ht1 : 1 ≤ t := hx1.trans ht.le; have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      rw [chiPDFReal_of_pos hk_pos one_pos ht_pos, div_one, div_one]
      have hpow : t ^ (u i - 1) ≤ (1 + t) ^ m :=
        ((Real.rpow_le_rpow_of_exponent_le ht1
          ((sub_le_sub_right (hu i).2 1).trans (le_max_left _ 0))).trans
          (Real.rpow_natCast t m ▸ Real.rpow_le_rpow_of_exponent_le ht1 (Nat.le_ceil _))).trans
          (pow_le_pow_left₀ ht_pos.le (by linarith) m)
      have hδ_le1 : δ ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right ε 1) (by norm_num)
      have hexp_x : Real.exp (-(1 - δ) * t ^ 2 / 2) ≤ Real.exp (-(1 - δ) * x ^ 2 / 2) :=
        Real.exp_le_exp.2 (by nlinarith [sq_le_sq' (by linarith [Set.mem_Ioi.1 ht] : -t ≤ x) ht.le])
      calc (2 : ℝ) ^ (1 - u i / 2) / Real.Gamma (u i / 2) * t ^ (u i - 1) * Real.exp (-t ^ 2 / 2)
          ≤ M * (1 + t) ^ m * (Real.exp (-(1 - δ) * t ^ 2 / 2) *
              Real.exp (-c₀ * t ^ 2) * Real.exp (-c₀ * t ^ 2)) := by
            rw [← Real.exp_add, ← Real.exp_add, show -(1 - δ) * t ^ 2 / 2 + -c₀ * t ^ 2 +
              -c₀ * t ^ 2 = -t ^ 2 / 2 by simp only [c₀]; ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hM_le (u i) hk_pos (hu i).2) hpow
              (Real.rpow_nonneg ht_pos.le _) hM.le) (Real.exp_pos _).le
        _ = M * Real.exp (-(1 - δ) * t ^ 2 / 2) *
              ((1 + t) ^ m * Real.exp (-c₀ * t ^ 2)) * Real.exp (-c₀ * t ^ 2) := by ring
        _ ≤ M * Real.exp (-(1 - δ) * x ^ 2 / 2) * B * (t * Real.exp (-c₀ * t ^ 2)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hexp_x hM.le)
              (TauCeti.one_add_pow_mul_exp_neg_mul_sq_le hc₀_pos m)
              (by positivity) (by positivity))
              (le_mul_of_one_le_left (Real.exp_pos _).le ht1) (Real.exp_pos _).le (by positivity)
        _ = M * B * Real.exp (-(1 - δ) * x ^ 2 / 2) * (t * Real.exp (-c₀ * t ^ 2)) := by ring
    have hmono := MeasureTheory.setIntegral_mono_on hpdf_int.integrableOn
      (hint_tail.const_mul _) measurableSet_Ioi hpt
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_mul_exp_neg_mul_sq hc₀_pos hx_pos.le] at hmono
    have hK_mul : K * Real.exp (-c₀ * x ^ 2) ≤ 1 := by
      have hsq : K / c₀ ≤ x ^ 2 := Real.sq_sqrt (by positivity : 0 ≤ K / c₀) ▸
        pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hx) 2
      rw [neg_mul, Real.exp_neg]
      exact (mul_le_mul_of_nonneg_right
        ((by linarith [(div_le_iff₀ hc₀_pos).1 hsq] : K ≤ c₀ * x ^ 2 + 1).trans
          (Real.add_one_le_exp _)) (inv_nonneg.2 (Real.exp_pos _).le)).trans_eq
        (mul_inv_cancel₀ (Real.exp_pos _).ne')
    have hδ_le_ε : δ ≤ ε :=
      (div_le_div_of_nonneg_right (min_le_left ε 1) (by norm_num)).trans (half_le_self hε.le)
    exact ((measureReal_congr ((ae_pos_chiMeasure hk_pos).mono fun t ht ↦ by
      simp [abs_of_pos ht])).trans h_meas_int).trans_le <|
      (hmono.trans_eq (show M * B * Real.exp (-(1 - δ) * x ^ 2 / 2) *
          ((2 * c₀)⁻¹ * Real.exp (-c₀ * x ^ 2)) =
          Real.exp (-(1 - δ) * x ^ 2 / 2) * (K * Real.exp (-c₀ * x ^ 2)) by
        simp only [K]; ring)).trans <|
      (mul_le_of_le_one_right (Real.exp_pos _).le hK_mul).trans <|
        Real.exp_le_exp.2 (by nlinarith [sq_nonneg x])

/-- Any family of unit-scale chi distributions with `0 < c ≤ u i ≤ C` satisfies
`HasUniformGaussianTailLaw`. -/
theorem hasUniformGaussianTailLaw_chiMeasure {ι : Type*} {c C : ℝ} (hc : 0 < c) {u : ι → ℝ}
    (hu : ∀ i, c ≤ u i ∧ u i ≤ C) : HasUniformGaussianTailLaw (fun i ↦ chiMeasure (u i) 1) := by
  have hsub := hasUniformSubgaussianTailLaw_chiMeasure C
    (fun i ↦ ⟨(hc.trans_le (hu i).1).le, (hu i).2⟩)
  refine ⟨hsub.1, fun ε hε ↦ ?_⟩
  obtain ⟨x₀_ub, hx₀_ub, hub⟩ := hsub.2 ε hε
  obtain ⟨M₂, hM₂_pos, hM₂_le⟩ :
      ∃ M₂ > 0, ∀ k : ℝ, c ≤ k → k ≤ C → Real.Gamma (k / 2) ≤ M₂ := by
    by_cases hcC : c ≤ C
    · obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image
        (Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun s hs ↦
          Set.mem_Ioi.2 (lt_of_lt_of_le (half_pos hc) hs.1) :
          ContinuousOn Real.Gamma (Set.Icc (c / 2) (C / 2)))
      exact ⟨max M₂ 1, by positivity, fun k hck hkC ↦
        (hM₂ (Set.mem_image_of_mem Real.Gamma ⟨by linarith, by linarith⟩)).trans (le_max_left _ _)⟩
    · exact ⟨1, one_pos, fun k hck hkC ↦ absurd (hck.trans hkC) hcC⟩
  let K₂ : ℝ := M₂ * max ((2 : ℝ) ^ (C / 2 - 1)) 1; have hK₂_pos : 0 < K₂ := by positivity
  refine ⟨max x₀_ub (max 1 ((2 * (2 + 2 * K₂ + 1)) / ε)),
    lt_of_lt_of_le hx₀_ub (le_max_left _ _), fun i x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxA : (2 * (2 + 2 * K₂ + 1)) / ε ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hk_pos : 0 < u i := hc.trans_le (hu i).1
  obtain ⟨h_meas_int, hpdf_int⟩ := chiMeasure_real_Ioi_eq_integral hk_pos x
  have hpref_lb : K₂⁻¹ ≤ (2 : ℝ) ^ (1 - u i / 2) / Real.Gamma (u i / 2) := by
    have h2 : (K₂ / M₂)⁻¹ ≤ (2 : ℝ) ^ (1 - u i / 2) := by
      rw [show (2 : ℝ) ^ (1 - u i / 2) = ((2 : ℝ) ^ (u i / 2 - 1))⁻¹ by
            rw [← Real.rpow_neg two_pos.le]; congr 1; ring,
        show K₂ / M₂ = max ((2 : ℝ) ^ (C / 2 - 1)) 1 by simp only [K₂]; field_simp [hM₂_pos.ne']]
      exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _)
        ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [(hu i).2])).trans
          (le_max_left _ _))
    rw [div_eq_mul_inv]
    exact (show K₂⁻¹ = (K₂ / M₂)⁻¹ * M₂⁻¹ by field_simp [hK₂_pos.ne', hM₂_pos.ne']).trans_le
      (mul_le_mul h2 (inv_anti₀ (Real.Gamma_pos_of_pos (half_pos hk_pos))
        (hM₂_le (u i) (hu i).1 (hu i).2))
        (inv_nonneg.2 hM₂_pos.le) (Real.rpow_nonneg two_pos.le _))
  let L : ℝ := K₂⁻¹ * (x + 1)⁻¹ * Real.exp (-(x + 1) ^ 2 / 2)
  have h_int_lb : L ≤ ∫ t in Set.Ioc x (x + 1), chiPDFReal (u i) 1 t := by
    simpa [Real.volume_real_Ioc_of_le (by linarith : x ≤ x + 1)] using
      MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne
        (show ∀ t ∈ Set.Ioc x (x + 1), L ≤ chiPDFReal (u i) 1 t from fun t ⟨hxt, htx1⟩ ↦ by
          have ht1 : 1 ≤ t := hx1.trans hxt.le; have ht_pos : 0 < t := zero_lt_one.trans_le ht1
          rw [chiPDFReal_of_pos hk_pos one_pos ht_pos, div_one, div_one]
          exact mul_le_mul (mul_le_mul hpref_lb ((inv_anti₀ ht_pos htx1).trans <|
            Real.rpow_neg_one t ▸ Real.rpow_le_rpow_of_exponent_le ht1
              (by linarith : (-1 : ℝ) ≤ u i - 1)) (by positivity) (by positivity))
            (Real.exp_le_exp.2 (by have := ht_pos.le; nlinarith [htx1]))
            (Real.exp_pos _).le (by positivity)) hpdf_int.integrableOn
  have hL_lb : Real.exp (-(1 + ε) * x ^ 2 / 2) ≤ L :=
    (show Real.exp (-(1 + ε) * x ^ 2 / 2) =
        Real.exp (-(ε * x ^ 2 / 2 - x - 1 / 2)) * Real.exp (-(x + 1) ^ 2 / 2) by
      rw [← Real.exp_add]; congr 1; ring).trans_le <|
      (mul_le_mul_of_nonneg_right (Real.exp_neg _ ▸ inv_anti₀ (by positivity)
        ((by nlinarith [(div_le_iff₀ hε).1 hxA, hx1] :
          K₂ * (x + 1) ≤ (ε * x ^ 2 / 2 - x - 1 / 2) + 1).trans (Real.add_one_le_exp _)))
        (Real.exp_pos _).le).trans_eq (by simp only [L, mul_inv])
  exact ⟨hL_lb.trans (h_int_lb.trans
    ((MeasureTheory.setIntegral_mono_set hpdf_int.integrableOn
      (ae_of_all _ (chiPDFReal_nonneg _ _)) Set.Ioc_subset_Ioi_self.eventuallySubset).trans_eq
      h_meas_int.symm)), hub i x ((le_max_left _ _).trans hx)⟩

/-- For `u n = 1 / (n + 1)`, `(chiMeasure (u n) 1).real (Set.Ioi x) → 0` for every `x > 0`. -/
theorem tendsto_measureReal_Ioi_chiMeasure_inv_succ {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ (chiMeasure (1 / ((n : ℝ) + 1)) 1).real (Set.Ioi x)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (x ^ 2)⁻¹)
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
  let u : ℝ := 1 / ((n : ℝ) + 1); have hu : 0 ≤ u := by positivity
  let _ := isProbabilityMeasure_chiMeasure hu one_pos
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := chiMeasure u 1)
    (ae_of_all _ fun t : ℝ ↦ sq_nonneg t) (integrable_pow_chiMeasure u 1 2) (x ^ 2)
  exact (le_inv_mul_iff₀ (sq_pos_of_pos hx)).2 <|
    (mul_le_mul_of_nonneg_left (measureReal_mono fun t ht ↦
      pow_le_pow_left₀ hx.le (Set.mem_Ioi.1 ht).le 2) (sq_nonneg x)).trans
      (hmarkov.trans_eq (by
        rw [integral_sq_chiMeasure hu one_pos, one_pow, one_mul]; simp only [u, one_div]))

/-- **Sharpness counterexample**: `(chiMeasure (1 / (n + 1)) 1)_{n : ℕ}` has uniformly bounded
positive degrees `0 < u n ≤ 1` yet fails `HasUniformGaussianTailLaw`. -/
theorem not_hasUniformGaussianTailLaw_chiMeasure_inv_succ :
    ¬ HasUniformGaussianTailLaw (fun n : ℕ ↦ chiMeasure (1 / ((n : ℝ) + 1)) 1) := by
  intro h; obtain ⟨x₀, _, hx⟩ := h.2 (1 / 2) (by norm_num); set x : ℝ := max x₀ 1
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (tendsto_measureReal_Ioi_chiMeasure_inv_succ
    (lt_of_lt_of_le one_pos (le_max_right x₀ 1)))).2 _
    (Real.exp_pos (-(1 + (1 / 2 : ℝ)) * x ^ 2 / 2))).exists
  exact hn.not_ge (hx n x (le_max_left _ _)).1

/-- Negative witness on `ℝ`: `expMeasure 1` fails `HasUniformGaussianUpperTailLaw`. -/
theorem not_hasUniformGaussianUpperTailLaw_const_expMeasure (ι : Type*) [Nonempty ι] :
    ¬ HasUniformGaussianUpperTailLaw (fun _ : ι ↦ expMeasure 1) := by
  intro h; obtain ⟨x₀, _, hx⟩ := h.2 (1 / 2) (by norm_num); set x : ℝ := max x₀ 5
  have hle := hx (Classical.arbitrary ι) x (le_max_left _ _); dsimp only at hle
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure one_pos,
    ite_eq_left (by linarith [le_max_right x₀ 5]), one_mul, Real.exp_le_exp] at hle
  nlinarith [le_max_right x₀ 5]

/-- Negative witness on `ℝ`: `expMeasure 1` fails `HasUniformSubgaussianTailLaw`. -/
theorem not_hasUniformSubgaussianTailLaw_const_expMeasure (ι : Type*) [Nonempty ι] :
    ¬ HasUniformSubgaussianTailLaw (fun _ : ι ↦ expMeasure 1) :=
  fun h ↦ not_hasUniformGaussianUpperTailLaw_const_expMeasure ι h.hasUniformGaussianUpperTailLaw

/-- Separation witness: `Measure.dirac 0` fails `HasUniformGaussianTailLaw`. -/
theorem not_hasUniformGaussianTailLaw_dirac_zero (ι : Type*) [Nonempty ι] :
    ¬ HasUniformGaussianTailLaw (fun _ : ι ↦ Measure.dirac (0 : ℝ)) := by
  intro h; obtain ⟨x₀, hx₀, hx⟩ := h.2 (1 / 2) (by norm_num)
  have hlb := (hx (Classical.arbitrary ι) x₀ le_rfl).1; dsimp only at hlb
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi,
    Set.indicator_of_notMem (by simp [hx₀.le] : (0 : ℝ) ∉ Set.Ioi x₀), ENNReal.toReal_zero] at hlb
  exact hlb.not_gt (Real.exp_pos _)

/-- Positive random-variable witness: `id` under `gaussianReal 0 1` has a uniform Gaussian tail. -/
theorem hasUniformGaussianTail_const_id_gaussianReal (ι : Type*) :
    HasUniformGaussianTail (fun _ : ι ↦ (id : ℝ → ℝ)) (gaussianReal 0 1) :=
  ⟨inferInstance, fun _ ↦ measurable_id.aemeasurable, by
    simpa only [Measure.map_id] using hasUniformGaussianTailLaw_const_gaussianReal ι⟩

/-- Negative random-variable witness: `id` under `expMeasure 1` fails
`HasUniformGaussianUpperTail`. -/
theorem not_hasUniformGaussianUpperTail_const_id_expMeasure (ι : Type*) [Nonempty ι] :
    ¬ HasUniformGaussianUpperTail (fun _ : ι ↦ (id : ℝ → ℝ)) (expMeasure 1) :=
  fun ⟨_, _, hlaw⟩ ↦ not_hasUniformGaussianUpperTailLaw_const_expMeasure ι <|
    (show (fun _ : ι ↦ (expMeasure 1).map (id : ℝ → ℝ)) = fun _ ↦ expMeasure 1 from
      funext fun _ ↦ Measure.map_id) ▸ hlaw

end Examples

/-! ### Euclidean `ℓ²`-Norm Stability -/

section EuclideanNorm

private lemma two_var_sq_add_sq_union_cover (n : ℕ) (hn : 3 ≤ n) {a b x : ℝ} (hx : 0 < x)
    (hab : x < √(a ^ 2 + b ^ 2)) :
    √(1 - 1 / (n : ℝ)) * x < |a| ∨ √(1 - 1 / (n : ℝ)) * x < |b| ∨
      ∃ k ∈ Finset.Ico 1 (n - 1),
        √((k : ℝ) / n) * x < |a| ∧ √(1 - ((k : ℝ) + 1) / n) * x < |b| := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hx2 : x ^ 2 < a ^ 2 + b ^ 2 :=
    by_contra fun hle ↦ hab.not_ge (Real.sqrt_le_iff.2 ⟨hx.le, not_lt.1 hle⟩)
  by_cases ha : √(1 - 1 / (n : ℝ)) * x < |a|; · exact Or.inl ha
  by_cases hb : √(1 - 1 / (n : ℝ)) * x < |b|; · exact Or.inr (Or.inl hb)
  refine Or.inr (Or.inr ?_)
  have h1n : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    linarith [div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n) hn_pos.le]
  have hsq_le : ∀ {u : ℝ},
      ¬ √(1 - 1 / (n : ℝ)) * x < |u| → u ^ 2 ≤ (1 - 1 / (n : ℝ)) * x ^ 2 := fun {u} hu ↦ by
    have := pow_le_pow_left₀ (abs_nonneg u) (not_lt.1 hu) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt h1n] at this
  have hsq_lt : ∀ {c u : ℝ}, 0 ≤ c → c * x ^ 2 < u ^ 2 → √c * x < |u| := fun {c u} hc hlt ↦ by
    rw [← Real.sqrt_sq (abs_nonneg u), ← Real.sqrt_sq (by positivity : 0 ≤ √c * x), sq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rwa [mul_pow, Real.sq_sqrt hc])
  have ha2 := hsq_le ha; have hb2 := hsq_le hb; have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx
  set r : ℝ := (n : ℝ) * (a ^ 2 / x ^ 2); set m : ℕ := Nat.ceil r
  have hm_ge2 : 2 ≤ m := Nat.lt_ceil.2 (by
    exact_mod_cast (by field_simp [hn_pos.ne'] : (1 : ℝ) = n * (1 / n)).trans_lt
      (mul_lt_mul_of_pos_left ((lt_div_iff₀ hx2_pos).2 (by linarith)) hn_pos))
  have hm_le : m ≤ n - 1 := Nat.ceil_le.2 <| by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hx2_pos).2 ha2) hn_pos.le).trans_eq
      (by field_simp [hn_pos.ne'])
  refine ⟨m - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, hsq_lt (by positivity)
    ((mul_lt_mul_of_pos_right ((div_lt_iff₀ hn_pos).2 (by
      linarith [Nat.lt_ceil.1 (by omega : m - 1 < m), show a ^ 2 / x ^ 2 * n = r by ring]))
      hx2_pos).trans_eq (div_mul_cancel₀ _ hx2_pos.ne')), ?_⟩
  have hk1 : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
  have h1sub : 0 ≤ 1 - (((m - 1 : ℕ) : ℝ) + 1) / n := by
    rw [hk1]
    linarith [div_le_one_of_le₀ (by exact_mod_cast (by omega : m ≤ n) : (m : ℝ) ≤ n) hn_pos.le]
  have ha2_ub : a ^ 2 ≤ (((m - 1 : ℕ) : ℝ) + 1) / n * x ^ 2 := by
    rw [hk1, ← div_mul_cancel₀ (a ^ 2) hx2_pos.ne']
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hn_pos).2
      (by linarith [Nat.le_ceil r, show a ^ 2 / x ^ 2 * n = r by ring])) hx2_pos.le
  exact hsq_lt h1sub (by linarith)

/-- **Two-variable Euclidean norm stability** of uniform subgaussian tails: independent pairs
`(X α, Y α)` with uniformly subgaussian marginals give uniformly subgaussian
`√(X α ^ 2 + Y α ^ 2)`. -/
theorem sqrt_sq_add_sq_hasUniformSubgaussianTailLaw {κ : Type*} {Ω : κ → Type*}
    [∀ α, MeasurableSpace (Ω α)] {P : ∀ α, Measure (Ω α)}
    (hprob : ∀ α, IsProbabilityMeasure (P α)) {X Y : ∀ α, Ω α → ℝ}
    (hX_meas : ∀ α, AEMeasurable (X α) (P α)) (hY_meas : ∀ α, AEMeasurable (Y α) (P α))
    (hindep : ∀ α, IndepFun (X α) (Y α) (P α))
    (hX_tail : HasUniformSubgaussianTailLaw (fun α ↦ (P α).map (X α)))
    (hY_tail : HasUniformSubgaussianTailLaw (fun α ↦ (P α).map (Y α))) :
    HasUniformSubgaussianTailLaw (fun α ↦ (P α).map (fun ω ↦ √(X α ω ^ 2 + Y α ω ^ 2))) := by
  have hZ_meas : ∀ α, AEMeasurable (fun ω ↦ √(X α ω ^ 2 + Y α ω ^ 2)) (P α) :=
    fun α ↦ (((hX_meas α).pow_const 2).add ((hY_meas α).pow_const 2)).sqrt
  refine ⟨fun α ↦ (Measure.isProbabilityMeasure_map_iff (hZ_meas α)).2 (hprob α), fun ε hε ↦ ?_⟩
  set δ : ℝ := min ε 1 / 4; have hδ_pos : 0 < δ := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / δ); set n : ℕ := max 3 n₀
  have hn3 : 3 ≤ n := le_max_left _ _; have hn_pos : (0 : ℝ) < n := by positivity
  have h1n_le_δ : 1 / (n : ℝ) ≤ δ := (div_le_iff₀ hn_pos).2 (by
    rw [mul_comm]; exact ((div_lt_iff₀ hδ_pos).1
      (hn₀.trans_le (by exact_mod_cast le_max_right 3 n₀))).le)
  have h_coeff : 1 - ε / 2 ≤ (1 - δ) * (1 - 1 / (n : ℝ)) := by
    have hδ1 : δ ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_right ε 1) (by norm_num)
    have hδε : δ ≤ ε / 4 := div_le_div_of_nonneg_right (min_le_left ε 1) (by norm_num)
    nlinarith
  obtain ⟨x₁, _, h₁⟩ := hX_tail.2 δ hδ_pos; obtain ⟨x₂, _, h₂⟩ := hY_tail.2 δ hδ_pos
  set x₀ : ℝ := max (Real.sqrt n * max x₁ x₂) (Real.sqrt (4 * Real.log n / ε) + 1)
  refine ⟨x₀, by positivity, fun α x hx ↦ ?_⟩
  let _ := hprob α; dsimp only
  have hx_pos : 0 < x := (by positivity : 0 < x₀).trans_le hx
  have h_sqrtn_x : max x₁ x₂ ≤ √(1 / (n : ℝ)) * x :=
    ((le_div_iff₀' (Real.sqrt_pos.2 hn_pos)).2 ((le_max_left _ _).trans hx)).trans_eq
      (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring)
  rw [map_measureReal_abs_gt_eq (hZ_meas α) x, show {ω | x < |√(X α ω ^ 2 + Y α ω ^ 2)|} =
    {ω | x < √(X α ω ^ 2 + Y α ω ^ 2)} from by ext ω; simp [abs_of_nonneg (Real.sqrt_nonneg _)]]
  have hX_bd : ∀ t ≥ √(1 / (n : ℝ)) * x,
      (P α).real {ω | t < |X α ω|} ≤ Real.exp (-(1 - δ) * t ^ 2 / 2) := fun t ht ↦
    map_measureReal_abs_gt_eq (hX_meas α) t ▸ h₁ α t (((le_max_left _ _).trans h_sqrtn_x).trans ht)
  have hY_bd : ∀ t ≥ √(1 / (n : ℝ)) * x,
      (P α).real {ω | t < |Y α ω|} ≤ Real.exp (-(1 - δ) * t ^ 2 / 2) := fun t ht ↦
    map_measureReal_abs_gt_eq (hY_meas α) t ▸ h₂ α t (((le_max_right _ _).trans h_sqrtn_x).trans ht)
  let A : Set (Ω α) := {ω | √(1 - 1 / (n : ℝ)) * x < |X α ω|}
  let B : Set (Ω α) := {ω | √(1 - 1 / (n : ℝ)) * x < |Y α ω|}
  let E : ℕ → Set (Ω α) := fun k ↦
    {ω | √((k : ℝ) / n) * x < |X α ω|} ∩ {ω | √(1 - ((k : ℝ) + 1) / n) * x < |Y α ω|}
  have hcover : {ω | x < √(X α ω ^ 2 + Y α ω ^ 2)} ⊆
      A ∪ B ∪ ⋃ k ∈ Finset.Ico 1 (n - 1), E k := fun ω hω ↦
    (two_var_sq_add_sq_union_cover n hn3 hx_pos hω).elim (fun hA ↦ Or.inl (Or.inl hA))
      (fun h ↦ h.elim (fun hB ↦ Or.inl (Or.inr hB)) fun ⟨k, hk, hE⟩ ↦
        Or.inr (Set.mem_iUnion₂.2 ⟨k, hk, hE⟩))
  have h_1n_ge : 1 / (n : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    have : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 (by exact_mod_cast (by omega : 2 ≤ n))
    linarith [show 1 / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) by ring]
  have hE_le : ∀ k ∈ Finset.Ico 1 (n - 1),
      (P α).real (E k) ≤ Real.exp (-(1 - δ) * (1 - 1 / (n : ℝ)) * x ^ 2 / 2) := fun k hk ↦ by
    have hk_mem := Finset.mem_Ico.1 hk
    have h1sub_ge : 1 / (n : ℝ) ≤ 1 - ((k : ℝ) + 1) / n := by
      have : ((k : ℝ) + 1 + 1) / n ≤ 1 :=
        (div_le_one hn_pos).2 (by exact_mod_cast (by omega : k + 2 ≤ n))
      linarith [show ((k : ℝ) + 1) / n + 1 / n = ((k : ℝ) + 1 + 1) / n by ring]
    rw [show (P α).real (E k) = (P α).real {ω | √((k : ℝ) / n) * x < |X α ω|} *
        (P α).real {ω | √(1 - ((k : ℝ) + 1) / n) * x < |Y α ω|} from
      (measureReal_def _ _).trans <| (congrArg ENNReal.toReal <|
        ((hindep α).comp continuous_abs.measurable continuous_abs.measurable)
          |>.measure_inter_preimage_eq_mul (Set.Ioi (√((k : ℝ) / n) * x))
            (Set.Ioi (√(1 - ((k : ℝ) + 1) / n) * x)) measurableSet_Ioi measurableSet_Ioi).trans
        ENNReal.toReal_mul]
    refine (mul_le_mul
      (hX_bd _ (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (by exact_mod_cast hk_mem.1) hn_pos.le)) hx_pos.le))
      (hY_bd _ (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1sub_ge) hx_pos.le))
      measureReal_nonneg (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt ((by positivity : (0 : ℝ) ≤ 1 / n).trans h1sub_ge)]; congr 1; ring
  have hsum_le : (P α).real (A ∪ B ∪ ⋃ k ∈ Finset.Ico 1 (n - 1), E k) ≤
      (n : ℝ) * Real.exp (-(1 - δ) * (1 - 1 / (n : ℝ)) * x ^ 2 / 2) := by
    have hthr := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h_1n_ge) hx_pos.le
    have hA_le : (P α).real A ≤ Real.exp (-(1 - δ) * (1 - 1 / (n : ℝ)) * x ^ 2 / 2) :=
      (hX_bd _ hthr).trans_eq (by rw [mul_pow, Real.sq_sqrt (by linarith)]; congr 1; ring)
    have hB_le : (P α).real B ≤ Real.exp (-(1 - δ) * (1 - 1 / (n : ℝ)) * x ^ 2 / 2) :=
      (hY_bd _ hthr).trans_eq (by rw [mul_pow, Real.sq_sqrt (by linarith)]; congr 1; ring)
    have h3 := (measureReal_biUnion_finset_le (μ := P α) (Finset.Ico 1 (n - 1)) E).trans
      ((Finset.sum_le_sum hE_le).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show n - 1 - 1 = n - 2 by omega]))
    rw [show ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num] at h3
    linarith [measureReal_union_le (μ := P α) (A ∪ B) (⋃ k ∈ Finset.Ico 1 (n - 1), E k),
      measureReal_union_le (μ := P α) A B]
  have hn_exp : (n : ℝ) ≤ Real.exp (ε * x ^ 2 / 4) := by
    have hsq : 4 * Real.log n / ε ≤ x ^ 2 :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)))) hε.le) ▸
      pow_le_pow_left₀ (Real.sqrt_nonneg _)
        ((le_add_of_nonneg_right zero_le_one).trans ((le_max_right _ _).trans hx)) 2
    exact Real.exp_log hn_pos ▸ Real.exp_le_exp.2 (by have := (div_le_iff₀ hε).1 hsq; linarith)
  exact (measureReal_mono hcover).trans <| hsum_le.trans <|
    (mul_le_mul hn_exp (Real.exp_le_exp.2 (by nlinarith [sq_nonneg x, h_coeff]))
      (Real.exp_pos _).le (Real.exp_pos _).le).trans <|
      (by rw [← Real.exp_add] :
        Real.exp (ε * x ^ 2 / 4) * Real.exp (-(1 - ε / 2) * x ^ 2 / 2) =
          Real.exp (ε * x ^ 2 / 4 + -(1 - ε / 2) * x ^ 2 / 2)).trans_le <|
        Real.exp_le_exp.2 (by nlinarith [sq_nonneg x, hε])

private lemma hasUniformSubgaussianTailLaw_congr {κ : Type*} {μ ν : κ → Measure ℝ}
    (h : ∀ α, μ α = ν α) (hμ : HasUniformSubgaussianTailLaw μ) :
    HasUniformSubgaussianTailLaw ν := funext h ▸ hμ

/-- **Bounded-dimension Euclidean norm stability** of uniform subgaussian tails: for uniform
bounds `k α ≤ d`, independent rows `X α : Fin (k α) → Ω α → ℝ` with joint uniform subgaussian
tail have Euclidean norms `(√(∑ j, X α j ^ 2))_α` with uniform subgaussian tail. -/
theorem sqrt_sum_sq_hasUniformSubgaussianTailLaw (d : ℕ) {κ : Type*} {Ω : κ → Type*}
    [∀ α, MeasurableSpace (Ω α)] {P : ∀ α, Measure (Ω α)}
    (hprob : ∀ α, IsProbabilityMeasure (P α)) {k : κ → ℕ} (hk : ∀ α, k α ≤ d)
    {X : ∀ α, Fin (k α) → Ω α → ℝ} (hmeas : ∀ α j, AEMeasurable (X α j) (P α))
    (hindep : ∀ α, iIndepFun (X α) (P α))
    (htail : HasUniformSubgaussianTailLaw (fun p : (Σ α, Fin (k α)) ↦ (P p.1).map (X p.1 p.2))) :
    HasUniformSubgaussianTailLaw
      (fun α ↦ (P α).map (fun ω ↦ √(∑ j : Fin (k α), X α j ω ^ 2))) := by
  induction d generalizing κ Ω with
  | zero =>
    refine hasUniformSubgaussianTailLaw_congr (fun α ↦ ?_)
      (hasUniformSubgaussianTailLaw_dirac_zero κ)
    let _ := hprob α
    have hfun : (fun ω : Ω α ↦ √(∑ j : Fin (k α), X α j ω ^ 2)) = fun _ ↦ 0 := funext fun ω ↦ by
      have h0 : ∑ j : Fin (k α), X α j ω ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦
        absurd j.isLt (by have := Nat.eq_zero_of_le_zero (hk α); omega)
      simp [h0]
    rw [hfun, Measure.map_const, measure_univ, one_smul]
  | succ d ih =>
    let κ₁ := {α : κ // k α ≤ d}; let κ₂ := {α : κ // k α = d + 1}
    have h1 := ih (fun α : κ₁ ↦ hprob α.1) (fun α ↦ α.2) (fun α j ↦ hmeas α.1 j)
      (fun α ↦ hindep α.1) (htail.comp fun p : (Σ α : κ₁, Fin (k α.1)) ↦ ⟨p.1.1, p.2⟩)
    let X' : ∀ α : κ₂, Fin (d + 1) → Ω α.1 → ℝ := fun α j ω ↦ X α.1 (j.cast α.2.symm) ω
    let S : ∀ α : κ₂, Ω α.1 → ℝ := fun α ω ↦ √(∑ j : Fin d, X' α (Fin.castSucc j) ω ^ 2)
    have hX'_meas : ∀ α j, AEMeasurable (X' α j) (P α.1) := fun α j ↦ hmeas α.1 (j.cast α.2.symm)
    have hX'_indep : ∀ α, iIndepFun (X' α) (P α.1) :=
      fun α ↦ (hindep α.1).precomp (finCongr α.2.symm).injective
    have hSY_indep : ∀ α, IndepFun (S α) (X' α (Fin.last d)) (P α.1) := fun α ↦ by
      let s : Finset (Fin (d + 1)) := Finset.univ.map Fin.castSuccEmb
      have hdisj : Disjoint s {Fin.last d} := Finset.disjoint_singleton_right.2 (by
        simp only [s, Finset.mem_map, Finset.mem_univ, Fin.castSuccEmb_apply, true_and,
          not_exists]
        exact fun j hj ↦ (Fin.castSucc_lt_last j).ne hj)
      refine (((hX'_indep α).indepFun_finset₀ s {Fin.last d} hdisj (hX'_meas α)).comp
        (Finset.univ.measurable_fun_sum fun (j : s) _ ↦ (measurable_pi_apply j).pow_const 2).sqrt
        (measurable_pi_apply ⟨Fin.last d, Finset.mem_singleton_self _⟩)).congr
        (ae_of_all _ fun ω ↦ by
          dsimp only [Function.comp_def, S]; congr 1
          rw [Finset.sum_coe_sort s (fun j ↦ X' α j ω ^ 2), Finset.sum_map]; rfl)
        (ae_of_all _ fun _ ↦ rfl)
    have h2 : HasUniformSubgaussianTailLaw
        (fun α : κ₂ ↦ (P α.1).map (fun ω ↦ √(∑ j : Fin (k α.1), X α.1 j ω ^ 2))) :=
      hasUniformSubgaussianTailLaw_congr (fun α ↦ by
        congr 1; funext ω; congr 1
        have hsum : ∑ j : Fin (k α.1), X α.1 j ω ^ 2 = ∑ j : Fin (d + 1), X' α j ω ^ 2 :=
          Fintype.sum_equiv (finCongr α.2) _ _ fun j ↦ by simp [X']
        rw [hsum, Fin.sum_univ_castSucc, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
        (sqrt_sq_add_sq_hasUniformSubgaussianTailLaw (fun α : κ₂ ↦ hprob α.1)
          (fun α ↦ (Finset.univ.aemeasurable_fun_sum fun j _ ↦
            (hX'_meas α (Fin.castSucc j)).pow_const 2).sqrt)
          (fun α ↦ hX'_meas α (Fin.last d)) hSY_indep
          (ih (fun α ↦ hprob α.1) (fun _ ↦ le_rfl)
            (fun α j ↦ hX'_meas α (Fin.castSucc j))
            (fun α ↦ (hX'_indep α).precomp (Fin.castSucc_injective (n := d)))
            (htail.comp fun p : (Σ α : κ₂, Fin d) ↦ ⟨p.1.1, (Fin.castSucc p.2).cast p.1.2.symm⟩))
          (htail.comp fun α : κ₂ ↦ ⟨α.1, (Fin.last d).cast α.2.symm⟩))
    refine ⟨fun α ↦ (Measure.isProbabilityMeasure_map_iff
      ((Finset.univ.aemeasurable_fun_sum fun j _ ↦
        (hmeas α j).pow_const 2).sqrt)).2 (hprob α), fun ε hε ↦ ?_⟩
    obtain ⟨x₁, hx₁, hx₁_bd⟩ := h1.2 ε hε; obtain ⟨x₂, _, hx₂_bd⟩ := h2.2 ε hε
    exact ⟨max x₁ x₂, lt_of_lt_of_le hx₁ (le_max_left _ _), fun α x hx ↦
      (Nat.le_or_eq_of_le_succ (hk α)).elim
        (fun hle ↦ hx₁_bd ⟨α, hle⟩ x ((le_max_left _ _).trans hx))
        (fun heq ↦ hx₂_bd ⟨α, heq⟩ x ((le_max_right _ _).trans hx))⟩

/-- **Fixed-dimension Euclidean norm stability** of uniform subgaussian tails. -/
theorem fin_sqrt_sum_sq_hasUniformSubgaussianTailLaw (d : ℕ) {κ : Type*} {Ω : κ → Type*}
    [∀ α, MeasurableSpace (Ω α)] {P : ∀ α, Measure (Ω α)}
    (hprob : ∀ α, IsProbabilityMeasure (P α)) {X : ∀ α, Fin d → Ω α → ℝ}
    (hmeas : ∀ α j, AEMeasurable (X α j) (P α)) (hindep : ∀ α, iIndepFun (X α) (P α))
    (htail : HasUniformSubgaussianTailLaw (fun p : κ × Fin d ↦ (P p.1).map (X p.1 p.2))) :
    HasUniformSubgaussianTailLaw (fun α ↦ (P α).map (fun ω ↦ √(∑ j : Fin d, X α j ω ^ 2))) :=
  sqrt_sum_sq_hasUniformSubgaussianTailLaw d hprob (fun _ ↦ le_rfl) hmeas hindep
    (htail.comp fun p : (Σ _ : κ, Fin d) ↦ (p.1, p.2))

/-- Subset Euclidean `ℓ²`-norm stability under `HasUniformSubgaussianTail`. -/
theorem finset_sqrt_sum_sq_hasUniformSubgaussianTail {ι Ω : Type*} [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} (hindep : iIndepFun X P)
    (htail : HasUniformSubgaussianTail X P) (d : ℕ) :
    HasUniformSubgaussianTail
      (fun I : {I : Finset ι // I.card ≤ d} ↦ fun ω ↦ √(∑ i ∈ I.1, X i ω ^ 2)) P := by
  classical
  let e : ∀ I : {I : Finset ι // I.card ≤ d}, Fin I.1.card ≃ I.1 :=
    fun I ↦ (Finset.equivFin I.1).symm
  refine ⟨htail.1, fun I ↦ (I.1.aemeasurable_fun_sum fun i _ ↦ (htail.2.1 i).pow_const 2).sqrt,
    hasUniformSubgaussianTailLaw_congr (fun I ↦ ?_)
      (sqrt_sum_sq_hasUniformSubgaussianTailLaw d (fun _ ↦ htail.1) (fun I ↦ I.2)
        (fun I j ↦ htail.2.1 (e I j).1)
        (fun I ↦ hindep.precomp (Subtype.coe_injective.comp (e I).injective))
        (htail.2.2.comp
          fun p : (Σ I : {I : Finset ι // I.card ≤ d}, Fin I.1.card) ↦ (e p.1 p.2).1))⟩
  congr 1; funext ω; congr 1
  rw [← Finset.sum_coe_sort I.1]; exact Fintype.sum_equiv (e I) _ _ fun _ ↦ rfl

/-- **Subset Euclidean `ℓ²`-norm stability** for uniform Gaussian tails over nonempty finite
subsets of cardinality at most `d`. -/
theorem finset_sqrt_sum_sq_hasUniformGaussianTail {ι Ω : Type*} [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} (hindep : iIndepFun X P)
    (htail : HasUniformGaussianTail X P) (d : ℕ) :
    HasUniformGaussianTail
      (fun I : {I : Finset ι // I.Nonempty ∧ I.card ≤ d} ↦
        fun ω ↦ √(∑ i ∈ I.1, X i ω ^ 2)) P := by
  obtain ⟨hP, hmeas, hsub_law⟩ := (hasUniformSubgaussianTail_iff_real _ P).1
    ((finset_sqrt_sum_sq_hasUniformSubgaussianTail hindep htail.hasUniformSubgaussianTail d).comp
      (fun I : {I : Finset ι // I.Nonempty ∧ I.card ≤ d} ↦ ⟨I.1, I.2.2⟩))
  obtain ⟨_, _, hX_real⟩ := (hasUniformGaussianTail_iff_real X P).1 htail
  refine (hasUniformGaussianTail_iff_real _ P).2 ⟨hP, hmeas, fun ε hε ↦ ?_⟩
  obtain ⟨x₁, hx₁, h₁⟩ := hX_real ε hε; obtain ⟨x₂, _, h₂⟩ := hsub_law ε hε
  refine ⟨max x₁ x₂, lt_of_lt_of_le hx₁ (le_max_left _ _), fun I x hx ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := I.2.1
  exact ⟨(h₁ i₀ x ((le_max_left _ _).trans hx)).1.trans (measureReal_mono fun ω (hω : x < X i₀ ω) ↦
      hω.trans_le ((le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
        (Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg (X i ω)) hi₀))))),
    h₂ I x ((le_max_right _ _).trans hx)⟩

end EuclideanNorm

/-! ### Quadratic Edge Rate Function and Triangular-Array Maxima LDP -/

section TriangularArrayLDP

/-- Quadratic edge rate function `I₂(x) = x ^ 2 - 1` for `x ≥ 1` and `∞` for `x < 1`. -/
def edgeQuadraticRate (x : ℝ) : ℝ≥0∞ := if 1 ≤ x then ENNReal.ofReal (x ^ 2 - 1) else ∞

/-- Definitional expansion of `edgeQuadraticRate`. -/
theorem edgeQuadraticRate_def (x : ℝ) :
    edgeQuadraticRate x = if 1 ≤ x then ENNReal.ofReal (x ^ 2 - 1) else ∞ := rfl

@[simp, grind =]
theorem edgeQuadraticRate_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    edgeQuadraticRate x = ENNReal.ofReal (x ^ 2 - 1) := ite_eq_left hx

@[simp, grind =]
theorem edgeQuadraticRate_of_lt_one {x : ℝ} (hx : x < 1) :
    edgeQuadraticRate x = ∞ := ite_eq_right (not_le.2 hx)

theorem edgeQuadraticRate_one : edgeQuadraticRate 1 = 0 := by simp

/-- `edgeQuadraticRate x = 0` if and only if `x = 1`. -/
theorem edgeQuadraticRate_eq_zero_iff {x : ℝ} : edgeQuadraticRate x = 0 ↔ x = 1 := by
  rcases lt_or_ge x 1 with hx | hx
  · simp [hx, hx.ne]
  · rw [edgeQuadraticRate_of_one_le hx, ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by subst h; norm_num⟩

/-- Every finite sublevel set of `edgeQuadraticRate` is the compact interval `[1, √(1 + α)]`. -/
theorem edgeQuadraticRate_sublevel_eq {α : ℝ≥0∞} (hα : α ≠ ∞) :
    {x : ℝ | edgeQuadraticRate x ≤ α} = Set.Icc 1 (Real.sqrt (1 + α.toReal)) := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  rcases lt_or_ge x 1 with hx | hx
  · simp [hx, hα, not_le.2 hx]
  · rw [edgeQuadraticRate_of_one_le hx, ENNReal.ofReal_le_iff_le_toReal hα]
    exact ⟨fun h ↦ ⟨hx, Real.sqrt_sq (zero_le_one.trans hx) ▸ Real.sqrt_le_sqrt (by linarith)⟩,
      fun ⟨_, hle⟩ ↦ by
        have := pow_le_pow_left₀ (zero_le_one.trans hx) hle 2
        rw [Real.sq_sqrt (by positivity)] at this; linarith⟩

/-- `edgeQuadraticRate` is a good rate function on `ℝ`. -/
theorem isGoodRateFunction_edgeQuadraticRate : IsGoodRateFunction edgeQuadraticRate :=
  ⟨lowerSemicontinuous_iff_isClosed_preimage.2 fun α ↦ (eq_or_ne α ∞).elim (fun h ↦ by simp [h])
      fun hα ↦ by change IsClosed {x : ℝ | edgeQuadraticRate x ≤ α}
                  rw [edgeQuadraticRate_sublevel_eq hα]; exact isClosed_Icc,
    fun _ hα ↦ edgeQuadraticRate_sublevel_eq hα ▸ isCompact_Icc⟩

/-- Normalized row maximum `max_{i : Fin n} X i ω / √(2 * Real.log N)` (`0` when `n = 0`). -/
def triangularRowMax {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  if h : 0 < n then
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 h
    (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)) / Real.sqrt (2 * Real.log N)
  else 0

/-- Definitional expansion of `triangularRowMax`. -/
theorem triangularRowMax_def {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) (N : ℕ) (ω : Ω) :
    triangularRowMax n X N ω = if h : 0 < n then
      let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 h
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)) / Real.sqrt (2 * Real.log N)
    else 0 := rfl

/-- Evaluation of `triangularRowMax` when `Fin n` is nonempty. -/
theorem triangularRowMax_of_nonempty {Ω : Type*} {n : ℕ} [Nonempty (Fin n)]
    (X : Fin n → Ω → ℝ) (N : ℕ) (ω : Ω) :
    triangularRowMax n X N ω =
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)) / Real.sqrt (2 * Real.log N) :=
  dite_eq_left (Fin.pos_iff_nonempty.2 inferInstance)

private lemma aemeasurable_triangularRowMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (N : ℕ) :
    AEMeasurable (triangularRowMax n X N) P := by
  by_cases hn : 0 < n
  · let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
    exact (show triangularRowMax n X N = fun ω ↦ (⨆ i : Fin n, X i ω) / Real.sqrt (2 * Real.log N)
      from funext fun ω ↦ by rw [triangularRowMax_of_nonempty, Finset.sup'_univ_eq_ciSup]) ▸
      (AEMeasurable.iSup hX).div_const _
  · exact (show triangularRowMax n X N = fun _ ↦ 0 from
      funext fun ω ↦ by rw [triangularRowMax_def, dite_eq_right hn]) ▸ aemeasurable_const

private lemma tendsto_invSpeed_log : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_mul_sqrt_two_log {y : ℝ} (hy : 0 < y) :
    Tendsto (fun N : ℕ ↦ y * Real.sqrt (2 * Real.log N)) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp (tendsto_invSpeed_log.const_mul_atTop two_pos)).const_mul_atTop hy

private lemma eventually_log_pos_and_row_pos {m : ℕ → ℕ}
    (hm : Tendsto (fun N : ℕ ↦ Real.log (m N) / Real.log N) atTop (𝓝 1)) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ 0 < Real.log N ∧ 0 < m N := by
  filter_upwards [eventually_ge_atTop 2, (tendsto_order.1 hm).1 (1 / 2) (by norm_num)] with
    N hN hdiv
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogm : 0 < Real.log (m N) := by linarith [(lt_div_iff₀ hlogN).1 hdiv]
  exact ⟨hN, hlogN, Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hlogm⟩

private lemma ereal_limsup_le_of_forall_gt {u : ℕ → EReal} {a : ℝ}
    (h : ∀ r : ℝ, a < r → limsup u atTop ≤ (r : EReal)) : limsup u atTop ≤ (a : EReal) :=
  by_contra fun hlt ↦ let ⟨r, har, hru⟩ := EReal.exists_between_coe_real (not_le.1 hlt)
    hru.not_ge (h r (EReal.coe_lt_coe_iff.1 har))

private lemma ereal_le_liminf_of_forall_lt {u : ℕ → EReal} {a : ℝ}
    (h : ∀ r : ℝ, r < a → (r : EReal) ≤ liminf u atTop) : (a : EReal) ≤ liminf u atTop :=
  by_contra fun hlt ↦ let ⟨r, hur, hra⟩ := EReal.exists_between_coe_real (not_le.1 hlt)
    hur.not_ge (h r (EReal.coe_lt_coe_iff.1 hra))

private lemma liminf_mul_log_mono {ε : ℕ → ℝ≥0} {μ : ℕ → Measure ℝ} {s t : Set ℝ} (h : s ⊆ t) :
    liminf (fun N ↦ ((ε N : ℝ) : EReal) * ENNReal.log (μ N s)) atTop ≤
      liminf (fun N ↦ ((ε N : ℝ) : EReal) * ENNReal.log (μ N t)) atTop :=
  liminf_le_liminf (f := atTop) (Eventually.of_forall fun N ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono h)) (EReal.coe_nonneg.2 (ε N).2))

private lemma limsup_mul_log_mono {ε : ℕ → ℝ≥0} {μ : ℕ → Measure ℝ} {s t : Set ℝ} (h : s ⊆ t) :
    limsup (fun N ↦ ((ε N : ℝ) : EReal) * ENNReal.log (μ N s)) atTop ≤
      limsup (fun N ↦ ((ε N : ℝ) : EReal) * ENNReal.log (μ N t)) atTop :=
  limsup_le_limsup (f := atTop) (Eventually.of_forall fun N ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono h)) (EReal.coe_nonneg.2 (ε N).2))

private lemma mul_ennrealLog_le_coe_of_le {e : ℝ≥0} (he : 0 < e) {p : ℝ≥0∞} {r : ℝ}
    (hp : p ≤ ENNReal.ofReal (Real.exp (r / (e : ℝ)))) :
    ((e : ℝ) : EReal) * ENNReal.log p ≤ (r : EReal) := by
  have heR : (0 : ℝ) < (e : ℝ) := NNReal.coe_pos.2 he
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [EReal.mul_bot_of_pos (EReal.coe_pos.2 heR)]
  · have hptop : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp
    rw [ENNReal.log_pos_real hp0 hptop, ← EReal.coe_mul, EReal.coe_le_coe_iff,
      ← le_div_iff₀' heR, Real.log_le_iff_le_exp (ENNReal.toReal_pos hp0 hptop)]
    exact (ENNReal.le_ofReal_iff_toReal_le hptop (Real.exp_nonneg _)).1 hp

private lemma coe_le_mul_ennrealLog_of_le {e : ℝ≥0} (he : 0 < e) {p : ℝ≥0∞} {r : ℝ}
    (hp : ENNReal.ofReal (Real.exp (r / (e : ℝ))) ≤ p) :
    (r : EReal) ≤ ((e : ℝ) : EReal) * ENNReal.log p := by
  have heR : (0 : ℝ) < (e : ℝ) := NNReal.coe_pos.2 he
  rcases eq_or_ne p ∞ with rfl | hptop
  · simp [EReal.mul_top_of_pos (EReal.coe_pos.2 heR)]
  · have hp0 : p ≠ 0 := fun h0 ↦ by
      rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hp; exact (Real.exp_pos _).not_ge hp
    rw [ENNReal.log_pos_real hp0 hptop, ← EReal.coe_mul, EReal.coe_le_coe_iff,
      ← div_le_iff₀' heR, Real.le_log_iff_exp_le (ENNReal.toReal_pos hp0 hptop)]
    exact (ENNReal.ofReal_le_iff_le_toReal hptop).1 hp

private lemma scaled_sq_div_two {c y l : ℝ} (hl : 0 ≤ l) :
    -c * (y * Real.sqrt (2 * l)) ^ 2 / 2 = -c * y ^ 2 * l := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

private lemma four_mul_exp_le {a b l : ℝ} (h : Real.log 4 ≤ (b - a) * l) :
    (4 : ℝ) * Real.exp (a * l) ≤ Real.exp (b * l) := by
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

private lemma cdf_prod_row_le_exp_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {t a : ℝ}
    (hlb : ∀ i, a ≤ (P.map (X i)).real (Set.Ioi t)) (hmeas : ∀ i, AEMeasurable (X i) P) :
    ∏ i : Fin n, cdf (P.map (X i)) t ≤ Real.exp (-((n : ℝ) * a)) :=
  (Finset.prod_le_prod₀ (g := fun _ ↦ Real.exp (-a)) (fun _ _ ↦ cdf_nonneg _ _) fun i _ ↦ by
    let _ := (Measure.isProbabilityMeasure_map_iff (hmeas i)).2 inferInstance
    rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
    exact (sub_le_sub_left (hlb i) 1).trans (Real.one_sub_le_exp_neg a)).trans_eq
    (by rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]; congr 1; ring)

private lemma rowMax_Ioi_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N : ℕ} [Nonempty (Fin n)] {X : Fin n → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P)
    {y ε m₂ : ℝ} (hlogN : 0 < Real.log N)
    (hlb : ∀ i, Real.exp (-(1 + ε) * y ^ 2 * Real.log N) ≤
      (P.map (X i)).real (Set.Ioi (y * Real.sqrt (2 * Real.log N))))
    (huN_le1 : (n : ℝ) * Real.exp (-(1 + ε) * y ^ 2 * Real.log N) ≤ 1)
    (huN_ge : Real.exp (m₂ * Real.log N) ≤
      (n : ℝ) * Real.exp (-(1 + ε) * y ^ 2 * Real.log N)) :
    (1 / 2 : ℝ) * Real.exp (m₂ * Real.log N) ≤
      (P.map (triangularRowMax n X N)).real (Set.Ioi y) := by
  have hmeas_row := aemeasurable_triangularRowMax hmeas N
  let _ := (Measure.isProbabilityMeasure_map_iff hmeas_row).2 inferInstance
  let tN : ℝ := y * Real.sqrt (2 * Real.log N)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.log N) := Real.sqrt_pos.2 (by positivity)
  have hIoi_eq : (P.map (triangularRowMax n X N)).real (Set.Ioi y) =
      1 - ∏ i : Fin n, cdf (P.map (X i)) tN := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
      map_measureReal_apply_of_aemeasurable hmeas_row measurableSet_Iic,
      show (triangularRowMax n X N) ⁻¹' Set.Iic y =
        {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ≤ tN} by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
          triangularRowMax_of_nonempty, div_le_iff₀ hsqrt_pos, tN],
      TauCeti.Probability.measureReal_setOf_max_le_indep hindep (fun i ↦ ⟨hmeas i, rfl⟩) tN]
  set uN : ℝ := (n : ℝ) * Real.exp (-(1 + ε) * y ^ 2 * Real.log N)
  have h1_sub_exp : uN / (1 + uN) ≤ 1 - Real.exp (-uN) := by
    rw [Real.exp_neg, div_le_iff₀ (by positivity)]
    have := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp uN)
      (inv_nonneg.2 (Real.exp_pos _).le)).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne')
    linarith
  have hhalf : (1 / 2 : ℝ) * uN ≤ uN / (1 + uN) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [(Real.exp_pos _).trans_le huN_ge, huN_le1]
  rw [hIoi_eq]; linarith [cdf_prod_row_le_exp_neg hlb hmeas,
    mul_le_mul_of_nonneg_left huN_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)]

section RowMaxBounds

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
  {m : ℕ → ℕ} {X : ∀ N, Fin (m N) → Ω N → ℝ}

/-- **Right-tail upper bound without independence**: for `x > 0`,
`limsup_{N → ∞} (log N)⁻¹ * log P_N(M_N ≥ x) ≤ -((x ^ 2 - 1 : ℝ) : EReal)`. -/
theorem limsup_invSpeed_log_measure_rowMax_ge_le
    (hprob : ∀ N, IsProbabilityMeasure (P N))
    (hm : Tendsto (fun N : ℕ ↦ Real.log (m N) / Real.log N) atTop (𝓝 1))
    (hmeas : ∀ N i, AEMeasurable (X N i) (P N))
    (htail : HasUniformGaussianUpperTailLaw (fun p : (Σ N, Fin (m N)) ↦ (P p.1).map (X p.1 p.2)))
    {x : ℝ} (hx : 0 < x) :
    limsup (fun N : ℕ ↦ ((invSpeed (fun N ↦ Real.log N) N : ℝ) : EReal) *
      ENNReal.log ((P N).map (triangularRowMax (m N) (X N) N) (Set.Ici x))) atTop ≤
      -((x ^ 2 - 1 : ℝ) : EReal) := by
  rw [← EReal.coe_neg]; refine ereal_limsup_le_of_forall_gt fun r hr ↦ ?_
  set η : ℝ := r - (1 - x ^ 2); have hη : 0 < η := by linarith
  set ε : ℝ := min (1 / 2) (η / (4 * x ^ 2)); set θ : ℝ := min (1 / 2) (η / (8 * x ^ 2))
  have hε_pos : 0 < ε := by positivity
  have hθ_pos : 0 < θ := by positivity
  set y : ℝ := x * (1 - θ)
  have hy_pos : 0 < y := mul_pos hx (by linarith [min_le_left (1 / 2 : ℝ) (η / (8 * x ^ 2))])
  have hy_lt : y < x := mul_lt_of_lt_one_right hx (by linarith)
  have h_rate : 1 - (1 - ε) * y ^ 2 ≤ r - η / 2 := by
    have hsub : 1 - η / (2 * x ^ 2) ≤ (1 - ε) * (1 - θ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left
        (show 1 - 2 * θ ≤ (1 - θ) ^ 2 by nlinarith [sq_nonneg θ])
        (by linarith [min_le_left (1 / 2 : ℝ) (η / (4 * x ^ 2))] : 0 ≤ 1 - ε)
      have : ε + 2 * θ ≤ η / (2 * x ^ 2) := by
        have := min_le_right (1 / 2 : ℝ) (η / (4 * x ^ 2))
        have := min_le_right (1 / 2 : ℝ) (η / (8 * x ^ 2))
        linarith [show η / (4 * x ^ 2) + 2 * (η / (8 * x ^ 2)) = η / (2 * x ^ 2) by ring]
      nlinarith [hε_pos, hθ_pos]
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    have h2 : x ^ 2 - η / 2 ≤ (1 - ε) * y ^ 2 :=
      (by field_simp [hx2.ne'] : x ^ 2 - η / 2 = (1 - η / (2 * x ^ 2)) * x ^ 2).trans_le <|
        (mul_le_mul_of_nonneg_right hsub hx2.le).trans_eq (by simp only [y]; ring)
    linarith
  obtain ⟨x₀, _, hx₀_bd⟩ := htail.2 ε hε_pos
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_log_pos_and_row_pos hm,
    (tendsto_mul_sqrt_two_log hy_pos).eventually_ge_atTop x₀,
    ((tendsto_order.1 hm).2 (1 + η / 2) (by linarith)).mono fun _ h ↦ h.le] with
    N ⟨_, hlogN, hm_pos⟩ hx₀_N hm_N
  let _ := hprob N; let _ : Nonempty (Fin (m N)) := Fin.pos_iff_nonempty.1 hm_pos
  let tN : ℝ := y * Real.sqrt (2 * Real.log N)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.log N) := Real.sqrt_pos.2 (by positivity)
  have hcover : (triangularRowMax (m N) (X N) N) ⁻¹' Set.Ici x ⊆
      ⋃ i : Fin (m N), {ω | tN < X N i ω} := fun ω (hω : x ≤ _) ↦ by
    rw [triangularRowMax_of_nonempty] at hω
    have hsup := (mul_lt_mul_of_pos_right hy_lt hsqrt_pos).trans_le ((le_div_iff₀ hsqrt_pos).1 hω)
    rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ X N i ω) with ⟨i, _, hi⟩
    exact Set.mem_iUnion.2 ⟨i, show tN < X N i ω by rwa [← hi]⟩
  refine mul_ennrealLog_le_coe_of_le (invSpeed_pos hlogN) ?_
  rw [coe_invSpeed_of_nonneg hlogN.le, div_inv_eq_mul]
  calc (P N).map (triangularRowMax (m N) (X N) N) (Set.Ici x)
      ≤ P N (⋃ i : Fin (m N), {ω | tN < X N i ω}) := by
        rw [Measure.map_apply_of_aemeasurable (aemeasurable_triangularRowMax (hmeas N) N)
          measurableSet_Ici]; exact measure_mono hcover
    _ ≤ ∑ i : Fin (m N), P N {ω | tN < X N i ω} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin (m N), ENNReal.ofReal (Real.exp (-(1 - ε) * tN ^ 2 / 2)) :=
        Finset.sum_le_sum fun i _ ↦ (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
          (Real.exp_nonneg _)).2 (show (P N).real {ω | tN < X N i ω} ≤ _ from
            map_measureReal_Ioi_eq (hmeas N i) tN ▸ hx₀_bd ⟨N, i⟩ tN hx₀_N)
    _ = ENNReal.ofReal ((m N : ℝ) * Real.exp (-(1 - ε) * tN ^ 2 / 2)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast (m N), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (Real.exp (r * Real.log N)) := ENNReal.ofReal_le_ofReal <| by
        rw [← Real.exp_log (by exact_mod_cast hm_pos : (0 : ℝ) < m N), ← Real.exp_add,
          Real.exp_le_exp, scaled_sq_div_two hlogN.le]
        linarith [(div_le_iff₀ hlogN).1 hm_N, mul_le_mul_of_nonneg_right h_rate hlogN.le]

/-- **Left-tail superexponential decay**: for `x < 1`,
`limsup_{N → ∞} (log N)⁻¹ * log P_N(M_N ≤ x) = ⊥`. -/
theorem limsup_invSpeed_log_measure_rowMax_le_eq_bot
    (hprob : ∀ N, IsProbabilityMeasure (P N))
    (hm : Tendsto (fun N : ℕ ↦ Real.log (m N) / Real.log N) atTop (𝓝 1))
    (hmeas : ∀ N i, AEMeasurable (X N i) (P N)) (hindep : ∀ N, iIndepFun (X N) (P N))
    (htail : HasUniformGaussianTailLaw (fun p : (Σ N, Fin (m N)) ↦ (P p.1).map (X p.1 p.2)))
    {x : ℝ} (hx : x < 1) :
    limsup (fun N : ℕ ↦ ((invSpeed (fun N ↦ Real.log N) N : ℝ) : EReal) *
      ENNReal.log ((P N).map (triangularRowMax (m N) (X N) N) (Set.Iic x))) atTop = ⊥ := by
  set y : ℝ := max x (1 / 2)
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hy_lt : y < 1 := max_lt hx (by norm_num)
  have hy_sq_lt : y ^ 2 < 1 := by nlinarith [hy_pos, hy_lt]
  set ε : ℝ := (1 - y ^ 2) / (2 * y ^ 2); set γ : ℝ := (1 - y ^ 2) / 4
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have hγ_pos : 0 < γ := div_pos (by linarith) (by norm_num)
  have h_exp_eq : 1 - γ - (1 + ε) * y ^ 2 = γ := by
    have : y ^ 2 ≠ 0 := (sq_pos_of_pos hy_pos).ne'; simp only [ε, γ]; field_simp; ring
  obtain ⟨x₀, _, hx₀_bd⟩ := htail.2 ε hε_pos
  have h_le_ev : ∀ᶠ N : ℕ in atTop,
      ((invSpeed (fun N ↦ Real.log N) N : ℝ) : EReal) *
        ENNReal.log ((P N).map (triangularRowMax (m N) (X N) N) (Set.Iic x)) ≤
        (-(Real.exp (γ * Real.log N) / Real.log N : ℝ) : EReal) := by
    filter_upwards [eventually_log_pos_and_row_pos hm,
      (tendsto_mul_sqrt_two_log hy_pos).eventually_ge_atTop x₀,
      ((tendsto_order.1 hm).1 (1 - γ) (by linarith)).mono fun _ h ↦ h.le] with
      N ⟨_, hlogN, hm_pos⟩ hx₀_N hm_N
    let _ := hprob N; let _ : Nonempty (Fin (m N)) := Fin.pos_iff_nonempty.1 hm_pos
    let tN : ℝ := y * Real.sqrt (2 * Real.log N)
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.log N) := Real.sqrt_pos.2 (by positivity)
    have h1 : ((P N).map (triangularRowMax (m N) (X N) N) (Set.Iic x)).toReal ≤
        (P N).real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X N i ω) ≤ tN} := by
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_triangularRowMax (hmeas N) N)
        measurableSet_Iic, ← measureReal_def]
      exact measureReal_mono fun ω hω ↦ by
        rw [Set.mem_preimage, Set.mem_Iic, triangularRowMax_of_nonempty] at hω
        exact ((div_le_iff₀ hsqrt_pos).1 hω).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hsqrt_pos.le)
    have h_inner : Real.exp (γ * Real.log N) ≤
        (m N : ℝ) * Real.exp (-(1 + ε) * y ^ 2 * Real.log N) := by
      rw [← Real.exp_log (by exact_mod_cast hm_pos : (0 : ℝ) < m N), ← Real.exp_add,
        Real.exp_le_exp]
      nlinarith [(le_div_iff₀ hlogN).1 hm_N, congrArg (· * Real.log N) h_exp_eq]
    refine mul_ennrealLog_le_coe_of_le (invSpeed_pos hlogN) ?_
    rw [coe_invSpeed_of_nonneg hlogN.le, div_inv_eq_mul, neg_mul, div_mul_cancel₀ _ hlogN.ne']
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_nonneg _)).2 <|
      (h1.trans ((TauCeti.Probability.measureReal_setOf_max_le_indep
        (hindep N) (fun i ↦ ⟨hmeas N i, rfl⟩) tN) ▸ cdf_prod_row_le_exp_neg
        (fun i ↦ scaled_sq_div_two hlogN.le ▸ (hx₀_bd ⟨N, i⟩ tN hx₀_N).1) (hmeas N))).trans
        (Real.exp_le_exp.2 (neg_le_neg h_inner))
  have hbot : Tendsto (fun N : ℕ ↦ (-(Real.exp (γ * Real.log N) / Real.log N : ℝ) : EReal))
      atTop (𝓝 ⊥) := EReal.tendsto_coe_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
    tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_log_pos_and_row_pos hm] with N ⟨_, hlogN, _⟩
      have := Real.quadratic_le_exp_of_nonneg (x := γ * Real.log N) (by positivity)
      rw [le_div_iff₀ hlogN]; nlinarith [sq_nonneg (γ * Real.log N)])
      ((tendsto_invSpeed_log.const_mul_atTop (sq_pos_of_pos hγ_pos)).atTop_div_const two_pos)
  exact eq_bot_iff.2 ((limsup_le_limsup h_le_ev).trans hbot.limsup_eq.le)

/-- **Right-tail open-interval lower bound**: for `x ≥ 1` and `δ > 0`,
`liminf_{N → ∞} (log N)⁻¹ * log P_N(M_N ∈ (x - δ, x + δ)) ≥ -(x ^ 2 - 1)`. -/
theorem liminf_invSpeed_log_measure_rowMax_Ioo_ge
    (hprob : ∀ N, IsProbabilityMeasure (P N))
    (hm : Tendsto (fun N : ℕ ↦ Real.log (m N) / Real.log N) atTop (𝓝 1))
    (hmeas : ∀ N i, AEMeasurable (X N i) (P N)) (hindep : ∀ N, iIndepFun (X N) (P N))
    (htail : HasUniformGaussianTailLaw (fun p : (Σ N, Fin (m N)) ↦ (P p.1).map (X p.1 p.2)))
    {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    -((x ^ 2 - 1 : ℝ) : EReal) ≤
      liminf (fun N : ℕ ↦ ((invSpeed (fun N ↦ Real.log N) N : ℝ) : EReal) *
        ENNReal.log ((P N).map (triangularRowMax (m N) (X N) N) (Set.Ioo (x - δ) (x + δ))))
        atTop := by
  rw [← EReal.coe_neg]; refine ereal_le_liminf_of_forall_lt fun r hr ↦ ?_
  set η : ℝ := min (1 - x ^ 2 - r) ((x + δ) ^ 2 - x ^ 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by nlinarith)
  set d₁ : ℝ := min (δ / 2) (η / (8 * (x + δ))); have hd₁_pos : 0 < d₁ := by positivity
  set y : ℝ := x + d₁; have hy_pos : 0 < y := by linarith
  set ε : ℝ := η / (4 * y ^ 2); have hε_pos : 0 < ε := by positivity
  have hy_rate : r < 1 - (1 + ε) * y ^ 2 ∧ 1 - (x + δ) ^ 2 < 1 - (1 + ε) * y ^ 2 := by
    have hy2 : (1 + ε) * y ^ 2 = y ^ 2 + η / 4 := by simp only [ε]; field_simp [hy_pos.ne']
    have hyx : y ^ 2 - x ^ 2 ≤ η / 4 :=
      (by simp only [y]; ring : y ^ 2 - x ^ 2 = d₁ * (y + x)).trans_le <|
        (mul_le_mul (min_le_right _ _)
          (show y + x ≤ 2 * (x + δ) by linarith [min_le_left (δ / 2) (η / (8 * (x + δ)))])
          (by positivity) (by positivity)).trans_eq
          (by field_simp [(by linarith : (0 : ℝ) < x + δ).ne']; ring)
    rw [hy2]
    exact ⟨by linarith [min_le_left (1 - x ^ 2 - r) ((x + δ) ^ 2 - x ^ 2)],
      by linarith [min_le_right (1 - x ^ 2 - r) ((x + δ) ^ 2 - x ^ 2)]⟩
  let L : ℝ := 1 - (1 + ε) * y ^ 2
  have hL_neg : L < 0 := by nlinarith [hx, hd₁_pos, mul_pos hε_pos (sq_pos_of_pos hy_pos)]
  let m₁ : ℝ := (max r (1 - (x + δ) ^ 2) + L) / 2; let m₂ : ℝ := (m₁ + L) / 2
  have hm₁_gt : r < m₁ ∧ 1 - (x + δ) ^ 2 < m₁ :=
    ⟨by dsimp [m₁]; linarith [le_max_left r (1 - (x + δ) ^ 2), hy_rate.1],
     by dsimp [m₁]; linarith [le_max_right r (1 - (x + δ) ^ 2), hy_rate.2]⟩
  have hm_lt : m₁ < m₂ ∧ m₂ < L :=
    ⟨by dsimp [m₁, m₂]; linarith [max_lt hy_rate.1 hy_rate.2],
     by dsimp [m₁, m₂]; linarith [max_lt hy_rate.1 hy_rate.2]⟩
  have hev_up : ∀ᶠ N : ℕ in atTop,
      ((P N).map (triangularRowMax (m N) (X N) N) (Set.Ici (x + δ))).toReal ≤
        Real.exp (m₁ * Real.log N) := by
    have hup_lt : limsup (fun N : ℕ ↦ ((invSpeed (fun N ↦ Real.log N) N : ℝ) : EReal) *
        ENNReal.log ((P N).map (triangularRowMax (m N) (X N) N) (Set.Ici (x + δ)))) atTop <
        (m₁ : EReal) :=
      (limsup_invSpeed_log_measure_rowMax_ge_le hprob hm hmeas
        htail.hasUniformGaussianUpperTailLaw (x := x + δ) (by linarith)).trans_lt
        (by rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith [hm₁_gt.2])
    filter_upwards [eventually_lt_of_limsup_lt hup_lt, eventually_log_pos_and_row_pos hm] with
      N hN ⟨_, hlogN, _⟩
    let _ := (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_triangularRowMax (hmeas N) N)).2 (hprob N)
    set p := (P N).map (triangularRowMax (m N) (X N) N) (Set.Ici (x + δ))
    rcases eq_or_ne p 0 with hp0 | hp0
    · simp [hp0, Real.exp_nonneg]
    · have hptop : p ≠ ∞ := measure_ne_top _ _
      rw [invSpeed_mul_log_of_pos_ne_top hlogN hp0 hptop, EReal.coe_lt_coe_iff,
        inv_mul_lt_iff₀ hlogN] at hN
      exact (Real.log_le_iff_le_exp (ENNReal.toReal_pos hp0 hptop)).1 (by linarith)
  obtain ⟨x₀, _, hx₀_bd⟩ := htail.2 ε hε_pos
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_log_pos_and_row_pos hm, hev_up,
    (tendsto_mul_sqrt_two_log hy_pos).eventually_ge_atTop x₀,
    ((tendsto_order.1 hm).1 (1 - (L - m₂)) (by linarith [hm_lt.2])).mono fun _ h ↦ h.le,
    ((tendsto_order.1 hm).2 (1 - L / 2) (by linarith)).mono fun _ h ↦ h.le,
    (tendsto_invSpeed_log.const_mul_atTop (by linarith [hm_lt.1] : 0 < m₂ - m₁)).eventually_ge_atTop
      (Real.log 4),
    (tendsto_invSpeed_log.const_mul_atTop
      (by linarith [hm₁_gt.1] : 0 < m₁ - r)).eventually_ge_atTop (Real.log 4)] with
    N ⟨_, hlogN, hm_pos⟩ hup_N hx₀_N hm_lo hm_hi hgap1 hgap2
  let _ := hprob N; let _ : Nonempty (Fin (m N)) := Fin.pos_iff_nonempty.1 hm_pos
  let μN : Measure ℝ := (P N).map (triangularRowMax (m N) (X N) N)
  let _ := (Measure.isProbabilityMeasure_map_iff
    (aemeasurable_triangularRowMax (hmeas N) N)).2 (hprob N)
  have hm_real : (m N : ℝ) = Real.exp (Real.log (m N)) :=
    (Real.exp_log (by exact_mod_cast hm_pos)).symm
  have h_gt_y : (1 / 2 : ℝ) * Real.exp (m₂ * Real.log N) ≤ μN.real (Set.Ioi y) :=
    rowMax_Ioi_lower_bound (hmeas N) (hindep N) hlogN
      (fun i ↦ scaled_sq_div_two hlogN.le ▸ (hx₀_bd ⟨N, i⟩ _ hx₀_N).1)
      (by rw [hm_real, ← Real.exp_add]; exact Real.exp_le_one_iff.2 (by
        have := (div_le_iff₀ hlogN).1 hm_hi; dsimp only [L] at this hL_neg; nlinarith))
      (by rw [hm_real, ← Real.exp_add, Real.exp_le_exp]
          have := (le_div_iff₀ hlogN).1 hm_lo; dsimp only [L] at this; nlinarith)
  have h_union : μN.real (Set.Ioi y) ≤
      μN.real (Set.Ioo (x - δ) (x + δ)) + μN.real (Set.Ici (x + δ)) :=
    (measureReal_mono fun z hz ↦ (lt_or_ge z (x + δ)).imp
      (fun hlt ↦ ⟨by linarith [Set.mem_Ioi.1 hz], hlt⟩) id).trans
      (measureReal_union_le (μ := μN) _ _)
  have hIoo_lb : Real.exp (r * Real.log N) ≤ μN.real (Set.Ioo (x - δ) (x + δ)) := by
    have : μN.real (Set.Ici (x + δ)) ≤ Real.exp (m₁ * Real.log N) := hup_N
    linarith [four_mul_exp_le hgap1, four_mul_exp_le hgap2, Real.exp_pos (r * Real.log N)]
  refine coe_le_mul_ennrealLog_of_le (invSpeed_pos hlogN) ?_
  rw [coe_invSpeed_of_nonneg hlogN.le, div_inv_eq_mul]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 hIoo_lb

/-- **Right-tail open-ray lower bound**: for `x ≥ 1`,
`liminf_{N → ∞} (log N)⁻¹ * log P_N(M_N > x) ≥ -((x ^ 2 - 1 : ℝ) : EReal)`. -/
theorem liminf_invSpeed_log_measure_rowMax_gt_ge
    (hprob : ∀ N, IsProbabilityMeasure (P N))
    (hm : Tendsto (fun N : ℕ ↦ Real.log (m N) / Real.log N) atTop (𝓝 1))
    (hmeas : ∀ N i, AEMeasurable (X N i) (P N)) (hindep : ∀ N, iIndepFun (X N) (P N))
    (htail : HasUniformGaussianTailLaw (fun p : (Σ N, Fin (m N)) ↦ (P p.1).map (X p.1 p.2)))
    {x : ℝ} (hx : 1 ≤ x) :
    -((x ^ 2 - 1 : ℝ) : EReal) ≤
      liminf (fun N : ℕ ↦ ((invSpeed (fun N ↦ Real.log N) N : ℝ) : EReal) *
        ENNReal.log ((P N).map (triangularRowMax (m N) (X N) N) (Set.Ioi x))) atTop := by
  rw [← EReal.coe_neg]; refine ereal_le_liminf_of_forall_lt fun r hr ↦ ?_
  set y : ℝ := Real.sqrt ((x ^ 2 + (1 - r)) / 2)
  have hy_sq : y ^ 2 = (x ^ 2 + (1 - r)) / 2 := Real.sq_sqrt (by linarith [sq_nonneg x])
  have hy_gt_x : x < y := Real.sqrt_sq (zero_le_one.trans hx) ▸
    Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  have hr_le : (r : EReal) ≤ -((y ^ 2 - 1 : ℝ) : EReal) := by
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith [hy_sq]
  exact hr_le.trans <|
    (liminf_invSpeed_log_measure_rowMax_Ioo_ge hprob hm hmeas hindep htail
      (hx.trans hy_gt_x.le) (sub_pos.2 hy_gt_x)).trans <|
    liminf_mul_log_mono fun z hz ↦ by simp only [Set.mem_Ioo, Set.mem_Ioi] at hz ⊢; linarith

/-- **Full large deviation principle** at speed `Real.log N` with rate function
`edgeQuadraticRate` for the normalized row maxima `triangularRowMax (m N) (X N) N`. -/
theorem hasLDP_triangularRowMax_of_hasUniformGaussianTailLaw
    (hprob : ∀ N, IsProbabilityMeasure (P N))
    (hm : Tendsto (fun N : ℕ ↦ Real.log (m N) / Real.log N) atTop (𝓝 1))
    (hmeas : ∀ N i, AEMeasurable (X N i) (P N)) (hindep : ∀ N, iIndepFun (X N) (P N))
    (htail : HasUniformGaussianTailLaw (fun p : (Σ N, Fin (m N)) ↦ (P p.1).map (X p.1 p.2))) :
    HasLDP atTop (invSpeed (fun N ↦ Real.log N))
      (fun N ↦ (P N).map (triangularRowMax (m N) (X N) N)) edgeQuadraticRate := by
  let μ : ℕ → Measure ℝ := fun N ↦ (P N).map (triangularRowMax (m N) (X N) N)
  let ε : ℕ → ℝ≥0 := invSpeed (fun N ↦ Real.log N)
  refine (hasLDP_iff_sInf_image).2
    ⟨isGoodRateFunction_edgeQuadraticRate.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · have hpt : ∀ x ∈ G, -((edgeQuadraticRate x : ℝ≥0∞) : EReal) ≤
        liminf (fun N ↦ ((ε N : ℝ) : EReal) * ENNReal.log (μ N G)) atTop := fun x hxG ↦ by
      rcases lt_or_ge x 1 with hx1 | hx1
      · simp [edgeQuadraticRate_of_lt_one hx1]
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG x hxG
        rw [edgeQuadraticRate_of_one_le hx1, EReal.coe_ennreal_ofReal,
          max_eq_left (by nlinarith : 0 ≤ x ^ 2 - 1)]
        exact (liminf_invSpeed_log_measure_rowMax_Ioo_ge hprob hm hmeas hindep htail hx1 hδ).trans
          (liminf_mul_log_mono ((Real.ball_eq_Ioo x δ).symm ▸ hball))
    by_cases hG_emp : (G ∩ Set.Ici 1).Nonempty
    · obtain ⟨x₀, hx₀G, hx₀1⟩ := hG_emp
      have h_lt_top : sInf (edgeQuadraticRate '' G) < ∞ :=
        (sInf_le (Set.mem_image_of_mem _ hx₀G)).trans_lt
          (by rw [edgeQuadraticRate_of_one_le hx₀1]; exact ENNReal.ofReal_lt_top)
      by_contra hlt; set s : ℝ≥0∞ := sInf (edgeQuadraticRate '' G)
      lift s to ℝ≥0 using h_lt_top.ne with s₀ hs₀
      obtain ⟨r, hlim_r, hr_s⟩ :=
        EReal.exists_between_coe_real (by simpa [← hs₀] using not_le.1 hlt)
      have hr_lt : r < -(s₀ : ℝ) := by rw [← EReal.coe_lt_coe_iff, EReal.coe_neg]; exact hr_s
      have hnr_pos : 0 < -r := by linarith [s₀.coe_nonneg]
      have hs_lt : (s₀ : ℝ≥0∞) < ENNReal.ofReal (-r) :=
        ENNReal.ofReal_coe_nnreal ▸ (ENNReal.ofReal_lt_ofReal_iff hnr_pos).2 (by linarith)
      obtain ⟨_, ⟨x, hxG, rfl⟩, hx_lt⟩ := sInf_lt_iff.1 (hs₀ ▸ hs_lt)
      have hx1 : 1 ≤ x := by_contra fun h1 ↦
        not_top_lt (edgeQuadraticRate_of_lt_one (not_le.1 h1) ▸ hx_lt)
      have h_le_r : (r : EReal) < -((edgeQuadraticRate x : ℝ≥0∞) : EReal) := by
        rw [edgeQuadraticRate_of_one_le hx1, EReal.coe_ennreal_ofReal,
          max_eq_left (by nlinarith : 0 ≤ x ^ 2 - 1), ← EReal.coe_neg, EReal.coe_lt_coe_iff]
        have := (ENNReal.ofReal_lt_ofReal_iff hnr_pos).1 (edgeQuadraticRate_of_one_le hx1 ▸ hx_lt)
        linarith
      exact hlim_r.not_ge (h_le_r.le.trans (hpt x hxG))
    · simp [(sInf_eq_top (s := edgeQuadraticRate '' G)).2 fun _ ⟨x, hxG, h⟩ ↦
        h ▸ edgeQuadraticRate_of_lt_one (not_le.1 fun hx1 ↦ hG_emp ⟨x, hxG, hx1⟩)]
  · by_cases h1F : (1 : ℝ) ∈ F
    · rw [le_antisymm ((sInf_le (Set.mem_image_of_mem _ h1F)).trans_eq edgeQuadraticRate_one)
        bot_le]
      change limsup _ atTop ≤ -(0 : EReal); rw [neg_zero]
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun N ↦ ?_)
      let _ := (Measure.isProbabilityMeasure_map_iff
        (aemeasurable_triangularRowMax (hmeas N) N)).2 (hprob N)
      exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (ε N).2)
        ((ENNReal.log_monotone (prob_le_one (μ := μ N))).trans_eq ENNReal.log_one)
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl 1 h1F
      have hleft := limsup_invSpeed_log_measure_rowMax_le_eq_bot hprob hm hmeas hindep htail
        (by linarith : 1 - δ / 2 < 1)
      have h_avoid : ∀ x ∈ F, x < 1 → x ≤ 1 - δ / 2 := fun x hxF hx1 ↦
        by_contra fun hgt ↦ hball (by
          rw [Real.ball_eq_Ioo]; exact ⟨by linarith [not_le.1 hgt], by linarith⟩) hxF
      by_cases hF_right : (F ∩ Set.Ici 1).Nonempty
      · have hbdd : BddBelow (F ∩ Set.Ici 1) := ⟨1, fun _ hx ↦ hx.2⟩
        set a : ℝ := sInf (F ∩ Set.Ici 1)
        have ha_mem : a ∈ F ∩ Set.Ici 1 := (hF.inter isClosed_Ici).csInf_mem hF_right hbdd
        have ha_gt1 : 1 < a := lt_of_le_of_ne ha_mem.2 fun h ↦ h1F (h ▸ ha_mem.1)
        have hinf_eq : sInf (edgeQuadraticRate '' F) = edgeQuadraticRate a :=
          le_antisymm (sInf_le (Set.mem_image_of_mem _ ha_mem.1)) <| le_sInf fun _ ⟨x, hxF, h⟩ ↦
            h ▸ (lt_or_ge x 1).elim (fun hx1 ↦ by simp [edgeQuadraticRate_of_lt_one hx1])
              fun hx1 ↦ by
                rw [edgeQuadraticRate_of_one_le ha_mem.2, edgeQuadraticRate_of_one_le hx1]
                exact ENNReal.ofReal_le_ofReal (by
                  nlinarith [csInf_le hbdd ⟨hxF, hx1⟩, zero_le_one.trans ha_mem.2])
        have hunion := (limsup_mul_log_mono (ε := ε) (μ := μ)
          (t := Set.Iic (1 - δ / 2) ∪ Set.Ici a) fun x hxF ↦
            (lt_or_ge x 1).imp (h_avoid x hxF) (fun hx1 ↦ csInf_le hbdd ⟨hxF, hx1⟩)).trans_eq
          (limsup_mul_log_measure_union (tendsto_invSpeed_zero tendsto_invSpeed_log) μ _ _)
        rw [hinf_eq, edgeQuadraticRate_of_one_le ha_mem.2, EReal.coe_ennreal_ofReal,
          max_eq_left (by nlinarith : 0 ≤ a ^ 2 - 1)]
        exact hunion.trans (max_le (hleft.trans_le bot_le)
          (limsup_invSpeed_log_measure_rowMax_ge_le hprob hm hmeas
            htail.hasUniformGaussianUpperTailLaw (zero_lt_one.trans ha_gt1)))
      · rw [(sInf_eq_top (s := edgeQuadraticRate '' F)).2 fun _ ⟨x, hxF, h⟩ ↦
          h ▸ edgeQuadraticRate_of_lt_one (not_le.1 fun hx1 ↦ hF_right ⟨x, hxF, hx1⟩)]
        exact ((limsup_mul_log_mono (ε := ε) (μ := μ) fun x hxF ↦
          h_avoid x hxF (not_le.1 fun hx1 ↦ hF_right ⟨x, hxF, hx1⟩)).trans_eq hleft).trans bot_le
end RowMaxBounds

/-- Specialization of `hasLDP_triangularRowMax_of_hasUniformGaussianTailLaw` to `m N = N`. -/
theorem hasLDP_rowMax_fin_of_hasUniformGaussianTailLaw {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    (hprob : ∀ N, IsProbabilityMeasure (P N)) {X : ∀ N, Fin N → Ω N → ℝ}
    (hmeas : ∀ N i, AEMeasurable (X N i) (P N)) (hindep : ∀ N, iIndepFun (X N) (P N))
    (htail : HasUniformGaussianTailLaw (fun p : (Σ N, Fin N) ↦ (P p.1).map (X p.1 p.2))) :
    HasLDP atTop (invSpeed (fun N ↦ Real.log N))
      (fun N ↦ (P N).map (triangularRowMax N (X N) N)) edgeQuadraticRate :=
  hasLDP_triangularRowMax_of_hasUniformGaussianTailLaw hprob
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun N hN ↦
      (div_self (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne').symm))
    hmeas hindep htail
end TriangularArrayLDP
end ProbabilityTheory
end
