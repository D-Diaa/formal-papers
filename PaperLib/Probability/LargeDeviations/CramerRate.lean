module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import TauCeti.Probability.LargeDeviations.Basic

import Mathlib.Probability.Moments.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# The Univariate Cramér Rate Function: Convexity, Semicontinuity, and Closed Forms

Univariate Legendre–Fenchel Cramér rate functions (`cramerRate`, `cramerRatePos`, `cramerRateNeg`),
law invariance, affine transformations, convexity, lower semicontinuity, vanishing and monotonicity
around the expectation, coercivity and good-rate characterization under interior exponential
moments, and explicit Gaussian, Bernoulli, and Cauchy closed forms with separation witnesses.

## Main declarations

- `ProbabilityTheory.cramerRate`, `ProbabilityTheory.cramerRatePos`,
  `ProbabilityTheory.cramerRateNeg`, `ProbabilityTheory.cramerRate_eq_max`,
  `ProbabilityTheory.cramerRate_const`, `ProbabilityTheory.cramerRate_id_map`,
  `ProbabilityTheory.IdentDistrib.cramerRate_eq`, `ProbabilityTheory.cramerRate_neg`,
  `ProbabilityTheory.cramerRate_add_const`.
- `ProbabilityTheory.lowerSemicontinuous_cramerRate`, `ProbabilityTheory.cramerRate_combo_le`,
  `ProbabilityTheory.convexOn_cramerRate`, `ProbabilityTheory.isClosed_epigraph_cramerRate`,
  `ProbabilityTheory.convex_epigraph_cramerRate`,
  `ProbabilityTheory.convex_real_epigraph_cramerRate`, `ProbabilityTheory.monotone_cramerRatePos`,
  `ProbabilityTheory.antitone_cramerRateNeg`, `ProbabilityTheory.mul_integral_le_cgf`,
  `ProbabilityTheory.cramerRate_integral_eq_zero`, `ProbabilityTheory.monotoneOn_cramerRate_Ici`,
  `ProbabilityTheory.antitoneOn_cramerRate_Iic`.
- `ProbabilityTheory.mem_interior_integrableExpSet_zero_iff`,
  `ProbabilityTheory.exists_linear_le_cramerRate`,
  `ProbabilityTheory.isGoodRateFunction_cramerRate`,
  `ProbabilityTheory.cramerRate_pos_of_ne_integral`, `ProbabilityTheory.cramerRate_eq_zero_iff`.
- `ProbabilityTheory.cramerRate_id_gaussianReal`,
  `ProbabilityTheory.cramerRate_id_bernoulliMeasure_zero`,
  `ProbabilityTheory.cramerRate_id_bernoulliMeasure_one`,
  `ProbabilityTheory.cramerRate_id_bernoulliMeasure_mem_Icc`,
  `ProbabilityTheory.cramerRate_id_bernoulliMeasure_of_notMem_Icc`,
  `ProbabilityTheory.cramerRate_id_bernoulliMeasure`,
  `ProbabilityTheory.cramerRate_id_cauchyMeasure_eq_zero`,
  `ProbabilityTheory.not_isGoodRateFunction_cramerRate_cauchyMeasure`,
  `ProbabilityTheory.exists_isGoodRateFunction_and_not_isGoodRateFunction_cramerRate`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal Pointwise ProbabilityTheory

namespace ProbabilityTheory

/-! ### Definition and invariance properties of the Cramér rate function -/

section Defs

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The **Cramér rate function** $I_X(x) = \sup_{t \in \mathcal{D}_X} (t x - \Lambda_X(t))$ of `X`
under `μ`, valued in `ℝ≥0∞`. -/
def cramerRate (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) : ℝ≥0∞ :=
  sSup ((fun t ↦ ENNReal.ofReal (t * x - cgf X μ t)) '' integrableExpSet X μ)

/-- The **right one-sided Cramér rate function** over `integrableExpSet X μ ∩ Ici 0`. -/
def cramerRatePos (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) : ℝ≥0∞ :=
  sSup ((fun t ↦ ENNReal.ofReal (t * x - cgf X μ t)) '' (integrableExpSet X μ ∩ Ici 0))

/-- The **left one-sided Cramér rate function** over `integrableExpSet X μ ∩ Iic 0`. -/
def cramerRateNeg (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) : ℝ≥0∞ :=
  sSup ((fun t ↦ ENNReal.ofReal (t * x - cgf X μ t)) '' (integrableExpSet X μ ∩ Iic 0))

/-- Definitional expansion of `cramerRate`. -/
theorem cramerRate_def (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    cramerRate X μ x =
      sSup ((fun t ↦ ENNReal.ofReal (t * x - cgf X μ t)) '' integrableExpSet X μ) := rfl

/-- Definitional expansion of `cramerRatePos`. -/
theorem cramerRatePos_def (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    cramerRatePos X μ x =
      sSup ((fun t ↦ ENNReal.ofReal (t * x - cgf X μ t)) '' (integrableExpSet X μ ∩ Ici 0)) := rfl

/-- Definitional expansion of `cramerRateNeg`. -/
theorem cramerRateNeg_def (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    cramerRateNeg X μ x =
      sSup ((fun t ↦ ENNReal.ofReal (t * x - cgf X μ t)) '' (integrableExpSet X μ ∩ Iic 0)) := rfl

/-- The right one-sided Cramér rate is bounded above by the two-sided Cramér rate. -/
lemma cramerRatePos_le_cramerRate (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    cramerRatePos X μ x ≤ cramerRate X μ x := sSup_le_sSup (image_mono inter_subset_left)

/-- The left one-sided Cramér rate is bounded above by the two-sided Cramér rate. -/
lemma cramerRateNeg_le_cramerRate (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    cramerRateNeg X μ x ≤ cramerRate X μ x := sSup_le_sSup (image_mono inter_subset_left)

/-- Pointwise Legendre lower bound `ENNReal.ofReal (t * x - cgf X μ t) ≤ cramerRate X μ x`
for every `t ∈ integrableExpSet X μ`. -/
lemma le_cramerRate_of_mem {X : Ω → ℝ} {μ : Measure Ω} {t : ℝ}
    (ht : t ∈ integrableExpSet X μ) (x : ℝ) :
    ENNReal.ofReal (t * x - cgf X μ t) ≤ cramerRate X μ x := le_sSup ⟨t, ht, rfl⟩

/-- Pointwise Legendre lower bound for `cramerRatePos` at every `t ∈ integrableExpSet X μ` with
`0 ≤ t`. -/
lemma le_cramerRatePos_of_mem {X : Ω → ℝ} {μ : Measure Ω} {t : ℝ}
    (ht : t ∈ integrableExpSet X μ) (ht0 : 0 ≤ t) (x : ℝ) :
    ENNReal.ofReal (t * x - cgf X μ t) ≤ cramerRatePos X μ x := le_sSup ⟨t, ⟨ht, ht0⟩, rfl⟩

/-- Pointwise Legendre lower bound for `cramerRateNeg` at every `t ∈ integrableExpSet X μ` with
`t ≤ 0`. -/
lemma le_cramerRateNeg_of_mem {X : Ω → ℝ} {μ : Measure Ω} {t : ℝ}
    (ht : t ∈ integrableExpSet X μ) (ht0 : t ≤ 0) (x : ℝ) :
    ENNReal.ofReal (t * x - cgf X μ t) ≤ cramerRateNeg X μ x := le_sSup ⟨t, ⟨ht, ht0⟩, rfl⟩

/-- The two-sided Cramér rate is the maximum of the right and left one-sided Cramér rates. -/
theorem cramerRate_eq_max (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    cramerRate X μ x = max (cramerRatePos X μ x) (cramerRateNeg X μ x) := by
  have hunion : integrableExpSet X μ =
      (integrableExpSet X μ ∩ Ici 0) ∪ (integrableExpSet X μ ∩ Iic 0) := by
    ext t; simp only [mem_inter_iff, mem_Ici, mem_Iic, mem_union]
    exact ⟨fun ht ↦ (le_total 0 t).imp (⟨ht, ·⟩) (⟨ht, ·⟩), fun h ↦ h.elim And.left And.left⟩
  rw [cramerRate_def, cramerRatePos_def, cramerRateNeg_def]
  conv_lhs => rw [hunion]
  rw [image_union, sSup_union]

/-- For a constant random variable `c` under a probability measure, `cramerRate` is `0` at `c` and
`∞` elsewhere. -/
@[simp]
theorem cramerRate_const {μ : Measure Ω} [IsProbabilityMeasure μ] (c x : ℝ) :
    cramerRate (fun _ ↦ c) μ x = if x = c then 0 else ∞ := by
  have hdom : integrableExpSet (fun _ ↦ c) μ = univ := by ext t; simp [integrableExpSet]
  rw [cramerRate_def, hdom]; split_ifs with hxc
  · subst hxc; refine le_antisymm (sSup_le ?_) bot_le; rintro _ ⟨t, -, rfl⟩; simp
  · refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
    lift b to ℝ≥0 using hb.ne_top
    refine lt_sSup_iff.mpr
      ⟨ENNReal.ofReal ((b : ℝ) + 1), ⟨((b : ℝ) + 1) / (x - c), trivial, ?_⟩, ?_⟩
    · simp only [cgf_const, ← mul_sub, div_mul_cancel₀ _ (sub_ne_zero.mpr hxc)]
    · rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

private lemma integrableExpSet_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    integrableExpSet id (μ.map X) = integrableExpSet X μ := by
  ext t; exact integrable_map_measure ((measurable_const_mul t).exp.aestronglyMeasurable) hX

private lemma cgf_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    cgf id (μ.map X) = cgf X μ := by ext t; simp only [cgf, mgf_id_map hX]

/-- Law invariance of the Cramér rate function under pushforward by `X`. -/
theorem cramerRate_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    cramerRate id (μ.map X) = cramerRate X μ := by
  ext x; rw [cramerRate_def, cramerRate_def, integrableExpSet_id_map hX, cgf_id_map hX]

/-- Law invariance of the right one-sided Cramér rate function. -/
theorem cramerRatePos_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    cramerRatePos id (μ.map X) = cramerRatePos X μ := by
  ext x; rw [cramerRatePos_def, cramerRatePos_def, integrableExpSet_id_map hX, cgf_id_map hX]

/-- Law invariance of the left one-sided Cramér rate function. -/
theorem cramerRateNeg_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    cramerRateNeg id (μ.map X) = cramerRateNeg X μ := by
  ext x; rw [cramerRateNeg_def, cramerRateNeg_def, integrableExpSet_id_map hX, cgf_id_map hX]

/-- Identically distributed random variables have equal Cramér rate functions. -/
theorem IdentDistrib.cramerRate_eq {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω} {μ' : Measure Ω'}
    (h : IdentDistrib X Y μ μ') : cramerRate X μ = cramerRate Y μ' := by
  rw [← cramerRate_id_map h.aemeasurable_fst, ← cramerRate_id_map h.aemeasurable_snd, h.map_eq]

/-- Identically distributed random variables have equal right one-sided Cramér rates. -/
theorem IdentDistrib.cramerRatePos_eq {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω} {μ' : Measure Ω'}
    (h : IdentDistrib X Y μ μ') : cramerRatePos X μ = cramerRatePos Y μ' := by
  rw [← cramerRatePos_id_map h.aemeasurable_fst, ← cramerRatePos_id_map h.aemeasurable_snd,
    h.map_eq]

/-- Identically distributed random variables have equal left one-sided Cramér rates. -/
theorem IdentDistrib.cramerRateNeg_eq {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω} {μ' : Measure Ω'}
    (h : IdentDistrib X Y μ μ') : cramerRateNeg X μ = cramerRateNeg Y μ' := by
  rw [← cramerRateNeg_id_map h.aemeasurable_fst, ← cramerRateNeg_id_map h.aemeasurable_snd,
    h.map_eq]

/-- Negating a random variable negates its exponential-integrability domain. -/
@[simp]
lemma integrableExpSet_neg (X : Ω → ℝ) (μ : Measure Ω) :
    integrableExpSet (-X) μ = -integrableExpSet X μ := by
  ext t; simp only [integrableExpSet, mem_ofPred_eq, Pi.neg_apply, mul_neg, ← neg_mul, Set.mem_neg]

/-- Negating a random variable reflects its Cramér rate function. -/
@[simp, grind =]
theorem cramerRate_neg (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    cramerRate (-X) μ x = cramerRate X μ (-x) := by
  rw [cramerRate_def, cramerRate_def]; congr 1; ext y; constructor <;>
    (rintro ⟨t, ht, rfl⟩; refine ⟨-t, by simpa [integrableExpSet_neg] using ht, ?_⟩;
      simp [cgf_neg, mul_neg, neg_mul])

/-- Right one-sided Cramér rate of `-X` equals the left one-sided Cramér rate of `X` at `-x`. -/
@[simp, grind =]
theorem cramerRatePos_neg (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    cramerRatePos (-X) μ x = cramerRateNeg X μ (-x) := by
  rw [cramerRatePos_def, cramerRateNeg_def]; congr 1; ext y; constructor
  · rintro ⟨t, ⟨ht, ht0⟩, rfl⟩
    exact ⟨-t, ⟨by simpa [integrableExpSet_neg] using ht, neg_nonpos.mpr ht0⟩,
      by simp [cgf_neg, mul_neg, neg_mul]⟩
  · rintro ⟨t, ⟨ht, ht0⟩, rfl⟩
    exact ⟨-t, ⟨by simpa [integrableExpSet_neg] using ht, neg_nonneg.mpr ht0⟩,
      by simp [cgf_neg, mul_neg, neg_mul]⟩

/-- Left one-sided Cramér rate of `-X` equals the right one-sided Cramér rate of `X` at `-x`. -/
@[simp, grind =]
theorem cramerRateNeg_neg (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    cramerRateNeg (-X) μ x = cramerRatePos X μ (-x) := by
  simpa using (cramerRatePos_neg (-X) μ (-x)).symm

private lemma integrableExpSet_add_const (X : Ω → ℝ) (μ : Measure Ω) (c : ℝ) :
    integrableExpSet (fun ω ↦ X ω + c) μ = integrableExpSet X μ := by
  ext t; simp only [integrableExpSet, mem_ofPred_eq, mul_add, exp_add]
  exact ⟨fun h ↦ (h.mul_const (exp (-(t * c)))).congr
      (ae_of_all _ fun _ ↦ by simp [← exp_add]), fun h ↦ h.mul_const (exp (t * c))⟩

/-- Translating a random variable by `c` shifts the argument of its Cramér rate function by `c`. -/
@[simp]
theorem cramerRate_add_const {μ : Measure Ω} [NeZero μ] (X : Ω → ℝ) (c x : ℝ) :
    cramerRate (fun ω ↦ X ω + c) μ x = cramerRate X μ (x - c) := by
  rw [cramerRate_def, cramerRate_def, integrableExpSet_add_const]
  have hcgf (t : ℝ) (ht : t ∈ integrableExpSet X μ) :
      cgf (fun ω ↦ X ω + c) μ t = cgf X μ t + t * c := by
    rw [cgf, mgf_add_const, log_mul (mgf_pos' (NeZero.ne μ) ht).ne' (exp_pos _).ne', log_exp, cgf]
  refine congrArg sSup (Set.ext fun y ↦ ⟨?_, ?_⟩) <;>
    (rintro ⟨t, ht, rfl⟩; refine ⟨t, ht, ?_⟩; dsimp only; rw [hcgf t ht]; congr 1; ring)

end Defs

/-! ### Convexity, semicontinuity, mean zero, monotonicity, and goodness -/

section Properties

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

private lemma lowerSemicontinuous_sSup_affine (S : Set ℝ) (f : ℝ → ℝ) :
    LowerSemicontinuous (fun x : ℝ ↦ sSup ((fun t ↦ ENNReal.ofReal (t * x - f t)) '' S)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro α
  have h_eq : ((fun x : ℝ ↦ sSup ((fun t ↦ ENNReal.ofReal (t * x - f t)) '' S)) ⁻¹' Iic α) =
      ⋂ t ∈ S, (fun x : ℝ ↦ ENNReal.ofReal (t * x - f t)) ⁻¹' Iic α := by ext x; simp [sSup_le_iff]
  rw [h_eq]; refine isClosed_biInter fun t _ ↦ isClosed_Iic.preimage ?_
  exact ENNReal.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub continuous_const)

/-- The Cramér rate function `cramerRate X μ` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_cramerRate (X : Ω → ℝ) (μ : Measure Ω) :
    LowerSemicontinuous (cramerRate X μ) :=
  lowerSemicontinuous_sSup_affine (integrableExpSet X μ) (cgf X μ)

/-- Convexity of `cramerRate` in `ℝ≥0∞` for `a + b = 1`. -/
theorem cramerRate_combo_le (X : Ω → ℝ) (μ : Measure Ω) {x y : ℝ} {a b : ℝ≥0} (hab : a + b = 1) :
    cramerRate X μ ((a : ℝ) * x + (b : ℝ) * y) ≤
      (a : ℝ≥0∞) * cramerRate X μ x + (b : ℝ≥0∞) * cramerRate X μ y := by
  rw [cramerRate_def]; refine sSup_le ?_; rintro _ ⟨t, ht, rfl⟩
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hsplit : t * ((a : ℝ) * x + (b : ℝ) * y) - cgf X μ t =
      (a : ℝ) * (t * x - cgf X μ t) + (b : ℝ) * (t * y - cgf X μ t) := by
    calc t * ((a : ℝ) * x + (b : ℝ) * y) - cgf X μ t
      _ = t * ((a : ℝ) * x + (b : ℝ) * y) - ((a : ℝ) + (b : ℝ)) * cgf X μ t := by rw [habR, one_mul]
      _ = (a : ℝ) * (t * x - cgf X μ t) + (b : ℝ) * (t * y - cgf X μ t) := by ring
  calc ENNReal.ofReal (t * ((a : ℝ) * x + (b : ℝ) * y) - cgf X μ t)
    _ ≤ ENNReal.ofReal ((a : ℝ) * (t * x - cgf X μ t)) +
          ENNReal.ofReal ((b : ℝ) * (t * y - cgf X μ t)) := hsplit ▸ ENNReal.ofReal_add_le
    _ = (a : ℝ≥0∞) * ENNReal.ofReal (t * x - cgf X μ t) +
          (b : ℝ≥0∞) * ENNReal.ofReal (t * y - cgf X μ t) := by
        rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    _ ≤ (a : ℝ≥0∞) * cramerRate X μ x + (b : ℝ≥0∞) * cramerRate X μ y := by
        gcongr <;> exact le_cramerRate_of_mem ht _

/-- `cramerRate X μ` is convex on `ℝ` (`ConvexOn ℝ≥0 univ`). -/
theorem convexOn_cramerRate (X : Ω → ℝ) (μ : Measure Ω) :
    ConvexOn ℝ≥0 univ (cramerRate X μ) := by
  refine ⟨convex_univ, fun _ _ _ _ a b _ _ hab ↦ ?_⟩
  rw [NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  exact cramerRate_combo_le X μ hab

/-- The finite epigraph `{p : ℝ × ℝ≥0 | cramerRate X μ p.1 ≤ p.2}` is closed. -/
theorem isClosed_epigraph_cramerRate (X : Ω → ℝ) (μ : Measure Ω) :
    IsClosed {p : ℝ × ℝ≥0 | cramerRate X μ p.1 ≤ (p.2 : ℝ≥0∞)} :=
  (lowerSemicontinuous_cramerRate X μ).isClosed_epigraph.preimage
    (continuous_fst.prodMk (ENNReal.continuous_coe.comp continuous_snd))

/-- The finite epigraph `{p : ℝ × ℝ≥0 | cramerRate X μ p.1 ≤ p.2}` is convex over `ℝ≥0`. -/
theorem convex_epigraph_cramerRate (X : Ω → ℝ) (μ : Measure Ω) :
    Convex ℝ≥0 {p : ℝ × ℝ≥0 | cramerRate X μ p.1 ≤ (p.2 : ℝ≥0∞)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b _ _ hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, NNReal.smul_def, smul_eq_mul, mem_ofPred_eq] at hx₁ hx₂ ⊢
  calc cramerRate X μ ((a : ℝ) * x₁ + (b : ℝ) * x₂)
    _ ≤ (a : ℝ≥0∞) * cramerRate X μ x₁ + (b : ℝ≥0∞) * cramerRate X μ x₂ :=
        cramerRate_combo_le X μ hab
    _ ≤ (a : ℝ≥0∞) * (r₁ : ℝ≥0∞) + (b : ℝ≥0∞) * (r₂ : ℝ≥0∞) := add_le_add (by gcongr) (by gcongr)
    _ = ((a * r₁ + b * r₂ : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl

/-- Embedded in `ℝ × ℝ`, `{p : ℝ × ℝ | 0 ≤ p.2 ∧ cramerRate X μ p.1 ≤ ENNReal.ofReal p.2}` is
convex over `ℝ`. -/
theorem convex_real_epigraph_cramerRate (X : Ω → ℝ) (μ : Measure Ω) :
    Convex ℝ {p : ℝ × ℝ | 0 ≤ p.2 ∧ cramerRate X μ p.1 ≤ ENNReal.ofReal p.2} := by
  rintro ⟨x₁, r₁⟩ ⟨hr₁, hx₁⟩ ⟨x₂, r₂⟩ ⟨hr₂, hx₂⟩ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hr₁ hx₁ hr₂ hx₂ ⊢
  let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := NNReal.eq hab
  refine ⟨by positivity, (cramerRate_combo_le X μ hab').trans ?_⟩
  calc (a' : ℝ≥0∞) * cramerRate X μ x₁ + (b' : ℝ≥0∞) * cramerRate X μ x₂
    _ ≤ (a' : ℝ≥0∞) * ENNReal.ofReal r₁ + (b' : ℝ≥0∞) * ENNReal.ofReal r₂ :=
        add_le_add (by gcongr) (by gcongr)
    _ = ENNReal.ofReal (a * r₁ + b * r₂) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
        change ENNReal.ofReal a * ENNReal.ofReal r₁ + ENNReal.ofReal b * ENNReal.ofReal r₂ = _
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The right one-sided Cramér rate function `cramerRatePos X μ` is monotone nondecreasing. -/
theorem monotone_cramerRatePos (X : Ω → ℝ) (μ : Measure Ω) : Monotone (cramerRatePos X μ) := by
  intro x y hxy; rw [cramerRatePos_def]; refine sSup_le ?_; rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub_right (mul_le_mul_of_nonneg_left hxy ht0) _)).trans
    (le_cramerRatePos_of_mem ht ht0 y)

/-- The left one-sided Cramér rate function `cramerRateNeg X μ` is monotone nonincreasing. -/
theorem antitone_cramerRateNeg (X : Ω → ℝ) (μ : Measure Ω) : Antitone (cramerRateNeg X μ) := by
  intro x y hxy; rw [cramerRateNeg_def]; refine sSup_le ?_; rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub_right (mul_le_mul_of_nonpos_left hxy ht0) _)).trans
    (le_cramerRateNeg_of_mem ht ht0 x)

/-- **Jensen's inequality for `cgf`**: `t * μ[X] ≤ cgf X μ t` for `t ∈ integrableExpSet X μ`. -/
theorem mul_integral_le_cgf [IsProbabilityMeasure μ] (hX : Integrable X μ) {t : ℝ}
    (ht : t ∈ integrableExpSet X μ) : t * μ[X] ≤ cgf X μ t := by
  have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ trivial) (hX.const_mul t) ht
  rw [integral_const_mul] at hj; rw [cgf, mgf]
  exact (log_exp _).symm.trans_le (log_le_log (exp_pos _) hj)

/-- At the expectation `μ[X]`, the Cramér rate function vanishes. -/
@[simp, grind =]
theorem cramerRate_integral_eq_zero [IsProbabilityMeasure μ] (hX : Integrable X μ) :
    cramerRate X μ (μ[X]) = 0 := by
  rw [cramerRate_def]; refine le_antisymm (sSup_le ?_) bot_le; rintro _ ⟨t, ht, rfl⟩
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]; linarith [mul_integral_le_cgf hX ht]

/-- At the expectation `μ[X]`, the right one-sided Cramér rate vanishes. -/
@[simp, grind =]
theorem cramerRatePos_integral_eq_zero [IsProbabilityMeasure μ] (hX : Integrable X μ) :
    cramerRatePos X μ (μ[X]) = 0 :=
  le_antisymm ((cramerRatePos_le_cramerRate X μ _).trans (cramerRate_integral_eq_zero hX).le) bot_le

/-- At the expectation `μ[X]`, the left one-sided Cramér rate vanishes. -/
@[simp, grind =]
theorem cramerRateNeg_integral_eq_zero [IsProbabilityMeasure μ] (hX : Integrable X μ) :
    cramerRateNeg X μ (μ[X]) = 0 :=
  le_antisymm ((cramerRateNeg_le_cramerRate X μ _).trans (cramerRate_integral_eq_zero hX).le) bot_le

/-- Above `μ[X]`, the left one-sided Cramér rate function vanishes. -/
theorem cramerRateNeg_eq_zero_of_ge [IsProbabilityMeasure μ] (hX : Integrable X μ) {x : ℝ}
    (hx : μ[X] ≤ x) : cramerRateNeg X μ x = 0 :=
  le_antisymm ((antitone_cramerRateNeg X μ hx).trans (cramerRateNeg_integral_eq_zero hX).le) bot_le

/-- Above `μ[X]`, `cramerRate` agrees with `cramerRatePos`. -/
theorem cramerRate_eq_cramerRatePos_of_ge [IsProbabilityMeasure μ] (hX : Integrable X μ) {x : ℝ}
    (hx : μ[X] ≤ x) : cramerRate X μ x = cramerRatePos X μ x := by
  simp [cramerRate_eq_max, cramerRateNeg_eq_zero_of_ge hX hx]

/-- Below `μ[X]`, the right one-sided Cramér rate function vanishes. -/
theorem cramerRatePos_eq_zero_of_le [IsProbabilityMeasure μ] (hX : Integrable X μ) {x : ℝ}
    (hx : x ≤ μ[X]) : cramerRatePos X μ x = 0 :=
  le_antisymm ((monotone_cramerRatePos X μ hx).trans (cramerRatePos_integral_eq_zero hX).le) bot_le

/-- Below `μ[X]`, `cramerRate` agrees with `cramerRateNeg`. -/
theorem cramerRate_eq_cramerRateNeg_of_le [IsProbabilityMeasure μ] (hX : Integrable X μ) {x : ℝ}
    (hx : x ≤ μ[X]) : cramerRate X μ x = cramerRateNeg X μ x := by
  simp [cramerRate_eq_max, cramerRatePos_eq_zero_of_le hX hx]

/-- `cramerRate X μ` is monotone nondecreasing on `[μ[X], ∞)`. -/
theorem monotoneOn_cramerRate_Ici [IsProbabilityMeasure μ] (hX : Integrable X μ) :
    MonotoneOn (cramerRate X μ) (Ici (μ[X])) := fun _ hx _ hy hxy ↦ by
  rw [cramerRate_eq_cramerRatePos_of_ge hX hx, cramerRate_eq_cramerRatePos_of_ge hX hy]
  exact monotone_cramerRatePos X μ hxy

/-- `cramerRate X μ` is monotone nonincreasing on `(-∞, μ[X]]`. -/
theorem antitoneOn_cramerRate_Iic [IsProbabilityMeasure μ] (hX : Integrable X μ) :
    AntitoneOn (cramerRate X μ) (Iic (μ[X])) := fun _ hx _ hy hxy ↦ by
  rw [cramerRate_eq_cramerRateNeg_of_le hX hx, cramerRate_eq_cramerRateNeg_of_le hX hy]
  exact antitone_cramerRateNeg X μ hxy

/-- For a.e.-measurable `X`, `0 ∈ interior (integrableExpSet X μ)` iff `exp (δ * |X|) ∈ L¹(μ)`
for some `δ > 0`. -/
theorem mem_interior_integrableExpSet_zero_iff (hX : AEMeasurable X μ) :
    0 ∈ interior (integrableExpSet X μ) ↔
      ∃ δ > 0, Integrable (fun ω ↦ exp (δ * |X ω|)) μ := by
  constructor
  · intro h0; rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
    obtain ⟨ε, hε, hball⟩ := h0
    refine ⟨ε / 2, half_pos hε, integrable_exp_mul_abs (hball ?_) (hball ?_)⟩ <;>
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        simp only [abs_neg, abs_of_pos (half_pos hε), half_lt_self hε]
  · rintro ⟨δ, hδ, hint⟩; rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ) fun s hs ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    refine hint.mono ((hX.const_mul s).exp.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    exact (le_abs_self _).trans ((abs_mul s (X ω)).trans_le
      (mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)))

/-- **Linear coercivity of `cramerRate`** when `0 ∈ interior (integrableExpSet X μ)`. -/
theorem exists_linear_le_cramerRate
    (h0 : 0 ∈ interior (integrableExpSet X μ)) :
    ∃ a > 0, ∃ b ≥ 0, ∀ x : ℝ, ENNReal.ofReal (a * |x| - b) ≤ cramerRate X μ x := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
  obtain ⟨ε, hε, hball⟩ := h0; let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  have hδ_mem : δ ∈ integrableExpSet X μ := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]; exact half_lt_self hε)
  have hnδ_mem : -δ ∈ integrableExpSet X μ := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ]; exact half_lt_self hε)
  let b : ℝ := max (max (cgf X μ δ) (cgf X μ (-δ))) 0
  refine ⟨δ, hδ, b, le_max_right _ _, fun x ↦ ?_⟩
  rcases le_total 0 x with hx | hx
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_cramerRate_of_mem hδ_mem x)
    rw [abs_of_nonneg hx]; linarith [(le_max_left _ _).trans (le_max_left _ _ : max _ _ ≤ b)]
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_cramerRate_of_mem hnδ_mem x)
    rw [abs_of_nonpos hx]; linarith [(le_max_right _ _).trans (le_max_left _ _ : max _ _ ≤ b)]

/-- When `0 ∈ interior (integrableExpSet X μ)`, `cramerRate X μ` is a good rate function on `ℝ`. -/
theorem isGoodRateFunction_cramerRate
    (h0 : 0 ∈ interior (integrableExpSet X μ)) :
    IsGoodRateFunction (cramerRate X μ) := by
  obtain ⟨a, ha, b, _, hcoerc⟩ := exists_linear_le_cramerRate h0
  refine ⟨lowerSemicontinuous_cramerRate X μ, fun α hα ↦ ?_⟩
  lift α to ℝ≥0 using hα; let R : ℝ := ((α : ℝ) + b) / a
  refine (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
    ((lowerSemicontinuous_cramerRate X μ).isClosed_preimage _) fun x hx ↦ abs_le.mp ?_
  have hle : ENNReal.ofReal (a * |x| - b) ≤ ENNReal.ofReal (α : ℝ) := by
    simpa [ENNReal.ofReal_coe_nnreal] using (hcoerc x).trans hx
  have hreal : a * |x| - b ≤ (α : ℝ) :=
    (le_total (a * |x| - b) 0).elim (·.trans α.coe_nonneg)
      fun _ ↦ (ENNReal.ofReal_le_ofReal_iff α.coe_nonneg).mp hle
  rw [le_div_iff₀ ha]; linarith

/-- Strict positivity of `cramerRate X μ x` for `x ≠ μ[X]` when
`0 ∈ interior (integrableExpSet X μ)`. -/
theorem cramerRate_pos_of_ne_integral [IsProbabilityMeasure μ]
    (h0 : 0 ∈ interior (integrableExpSet X μ)) {x : ℝ} (hx : x ≠ μ[X]) :
    0 < cramerRate X μ x := by
  have hderiv : HasDerivAt (cgf X μ) (μ[X]) 0 := by
    have hd := (analyticAt_cgf h0).differentiableAt.hasDerivAt
    rwa [deriv_cgf_zero h0, probReal_univ, div_one] at hd
  let m : ℝ := μ[X]; let η : ℝ := |x - m| / 2
  have hη : 0 < η := half_pos (abs_pos.mpr (sub_ne_zero.mpr hx))
  have hev : ∀ᶠ t in 𝓝[≠] 0, t ∈ integrableExpSet X μ ∧ |t⁻¹ * cgf X μ t - m| < η := by
    filter_upwards [nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp h0),
      Metric.tendsto_nhds.mp (by simpa [m] using hderiv.tendsto_slope_zero) η hη] with t ht1 ht2
    exact ⟨ht1, by simpa [Real.dist_eq] using ht2⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_spec⟩ := hev
  let s : ℝ := if m < x then δ / 2 else -(δ / 2)
  have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> linarith
  obtain ⟨hs_mem, hs_bound⟩ := hδ_spec (by
    dsimp only [s]; rw [Real.dist_eq, sub_zero]
    split_ifs <;> simp only [abs_neg, abs_of_pos (half_pos hδ), half_lt_self hδ]) hs_ne
  have hs_abs : |cgf X μ s - s * m| < η * |s| := by
    have h1 := mul_lt_mul_of_pos_left hs_bound (abs_pos.mpr hs_ne)
    have h2 : |s| * |s⁻¹ * cgf X μ s - m| = |cgf X μ s - s * m| := by
      rw [← abs_mul]; congr 1; field_simp [hs_ne]
    linarith
  have hs_prod : s * (x - m) = 2 * η * |s| := by
    dsimp only [s, η]; rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [ite_eq_right hlt.not_gt, abs_of_neg (sub_neg.mpr hlt), abs_neg,
        abs_of_pos (half_pos hδ)]; ring
    · rw [ite_eq_left hgt, abs_of_pos (sub_pos.mpr hgt), abs_of_pos (half_pos hδ)]; ring
  have hpos : 0 < s * x - cgf X μ s := by
    have hrew : s * x - cgf X μ s = s * (x - m) - (cgf X μ s - s * m) := by ring
    linarith [le_abs_self (cgf X μ s - s * m), mul_pos hη (abs_pos.mpr hs_ne)]
  exact (ENNReal.ofReal_pos.mpr hpos).trans_le (le_cramerRate_of_mem hs_mem x)

/-- Under `0 ∈ interior (integrableExpSet X μ)`, `cramerRate X μ x = 0 ↔ x = μ[X]`. -/
theorem cramerRate_eq_zero_iff [IsProbabilityMeasure μ]
    (h0 : 0 ∈ interior (integrableExpSet X μ)) {x : ℝ} :
    cramerRate X μ x = 0 ↔ x = μ[X] :=
  ⟨fun h ↦ by_contra fun hx ↦ (cramerRate_pos_of_ne_integral h0 hx).ne' h,
    fun h ↦ h ▸ cramerRate_integral_eq_zero (integrable_of_mem_interior_integrableExpSet h0)⟩

end Properties

/-! ### Explicit Gaussian, Bernoulli, and Cauchy rate functions -/

section Examples

/-- **Gaussian Cramér rate function**: `(x - m)^2 / (2 v)` for `gaussianReal m v` (`v ≠ 0`). -/
@[simp]
theorem cramerRate_id_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cramerRate id (gaussianReal m v) x = ENNReal.ofReal ((x - m) ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal m v) (gaussianReal m v) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  rw [cramerRate_def, integrableExpSet_id_gaussianReal]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨(x - m) / (v : ℝ), trivial, ?_⟩)
  · rintro _ ⟨t, -, rfl⟩; dsimp only; rw [cgf_gaussianReal hlaw t]
    refine ENNReal.ofReal_le_ofReal ?_
    have hid : t * x - (m * t + (v : ℝ) * t ^ 2 / 2) =
        (x - m) ^ 2 / (2 * (v : ℝ)) - (v : ℝ) / 2 * (t - (x - m) / (v : ℝ)) ^ 2 := by
      field_simp [hv_pos.ne']; ring
    linarith [show 0 ≤ (v : ℝ) / 2 * (t - (x - m) / (v : ℝ)) ^ 2 by positivity]
  · dsimp only; rw [cgf_gaussianReal hlaw ((x - m) / (v : ℝ))]
    congr 1; field_simp [hv_pos.ne']; ring

/-- The exponential-integrability domain of `{0, 1}`-valued `bernoulliMeasure 1 0 p` is `univ`. -/
@[simp]
theorem integrableExpSet_id_bernoulliMeasure (p : unitInterval) :
    integrableExpSet id (bernoulliMeasure (1 : ℝ) 0 p) = univ := by
  ext t; simp [integrableExpSet, integrable_bernoulliMeasure]

/-- At `x = 0`, the `{0, 1}`-Bernoulli Cramér rate equals `(-log (1 - p))` via `ENNReal.log`. -/
theorem cramerRate_id_bernoulliMeasure_zero {p : unitInterval} (hp1 : (p : ℝ) < 1) :
    cramerRate id (bernoulliMeasure (1 : ℝ) 0 p) 0 =
      (-ENNReal.log (ENNReal.ofReal (1 - (p : ℝ)))).toENNReal := by
  have hp1_sub : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  rw [ENNReal.log_ofReal_of_pos hp1_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal,
    cramerRate_def, integrableExpSet_id_bernoulliMeasure]
  refine le_antisymm (sSup_le ?_) (le_of_forall_lt fun b hb ↦ ?_)
  · rintro _ ⟨t, -, rfl⟩; dsimp only; rw [cgf_id_bernoulliMeasure, mul_zero, zero_sub]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (log_le_log hp1_sub
      (by linarith [mul_nonneg (unitInterval.nonneg p) (exp_pos t).le])))
  · have hlim : Tendsto (fun t : ℝ ↦ t * 0 - cgf id (bernoulliMeasure (1 : ℝ) 0 p) t)
        atBot (𝓝 (-log (1 - (p : ℝ)))) :=
      (Filter.Tendsto.neg (Filter.Tendsto.log
        (by simpa using (tendsto_exp_atBot.const_mul (p : ℝ)).const_add (1 - (p : ℝ)))
        hp1_sub.ne')).congr fun t ↦ by rw [cgf_id_bernoulliMeasure, mul_zero, zero_sub]
    obtain ⟨t, ht⟩ :=
      ((tendsto_order.mp ((ENNReal.continuous_ofReal.tendsto _).comp hlim)).1 b hb).exists
    exact lt_sSup_iff.mpr ⟨_, mem_image_of_mem _ (mem_univ t), ht⟩

/-- At `x = 1`, the `{0, 1}`-Bernoulli Cramér rate equals `(-log p)` via `ENNReal.log`. -/
theorem cramerRate_id_bernoulliMeasure_one {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    cramerRate id (bernoulliMeasure (1 : ℝ) 0 p) 1 =
      (-ENNReal.log (ENNReal.ofReal (p : ℝ))).toENNReal := by
  have hmap : (bernoulliMeasure (1 : ℝ) 0 p).map (fun u : ℝ ↦ (-id) u + 1) =
      bernoulliMeasure (1 : ℝ) 0 (unitInterval.symm p) := by
    rw [map_bernoulliMeasure' (1 : ℝ) 0 (by fun_prop) p]
    simp [bernoulliMeasure_def, unitInterval.symm, add_comm]
  have h1 : cramerRate id (bernoulliMeasure (1 : ℝ) 0 (unitInterval.symm p)) 0 =
      cramerRate id (bernoulliMeasure (1 : ℝ) 0 p) 1 := by
    rw [← hmap, cramerRate_id_map (by fun_prop), cramerRate_add_const (-id), zero_sub,
      cramerRate_neg, neg_neg]
  rw [← h1, cramerRate_id_bernoulliMeasure_zero (by simp [unitInterval.coe_symm_eq, hp0])]
  simp [unitInterval.coe_symm_eq]

/-- **Bernoulli Cramér rate function on `[0, 1]`**: equals binary Kullback–Leibler divergence
`InformationTheory.klDiv (bernoulliMeasure true false ⟨x, hx⟩) (bernoulliMeasure true false p)`. -/
theorem cramerRate_id_bernoulliMeasure_mem_Icc {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    cramerRate id (bernoulliMeasure (1 : ℝ) 0 p) x =
      InformationTheory.klDiv
        (bernoulliMeasure true false ⟨x, hx⟩) (bernoulliMeasure true false p) := by
  have hp1_sub : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hν : ∀ b : Bool, bernoulliMeasure true false p {b} ≠ 0 := by
    rintro (_ | _)
    · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
      exact ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hp1_sub.ne')
    · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
      exact ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hp0.ne')
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν, Fintype.sum_bool,
    bernoulliMeasure_real_apply_of_mem_of_notMem ⟨x, hx⟩
      (measurableSet_singleton true) rfl (by simp),
    bernoulliMeasure_real_apply_of_notMem_of_mem ⟨x, hx⟩
      (measurableSet_singleton false) (by simp) rfl,
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
    probReal_univ, probReal_univ, show (⟨x, hx⟩ : unitInterval).val *
      log ((⟨x, hx⟩ : unitInterval).val / (p : ℝ)) + (1 - (⟨x, hx⟩ : unitInterval).val) *
      log ((1 - (⟨x, hx⟩ : unitInterval).val) / (1 - (p : ℝ))) =
      x * log (x / (p : ℝ)) + (1 - x) * log ((1 - x) / (1 - (p : ℝ))) from rfl]
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [cramerRate_id_bernoulliMeasure_zero hp1, ENNReal.log_ofReal_of_pos hp1_sub,
      ← EReal.coe_neg, EReal.real_coe_toENNReal]; simp [log_inv]
  rcases hx.2.eq_or_lt with rfl | hx1
  · rw [cramerRate_id_bernoulliMeasure_one hp0, ENNReal.log_ofReal_of_pos hp0,
      ← EReal.coe_neg, EReal.real_coe_toENNReal]; simp [log_inv]
  have hx1_sub : 0 < 1 - x := sub_pos.mpr hx1
  rw [cramerRate_def, integrableExpSet_id_bernoulliMeasure]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨log (x * (1 - (p : ℝ)) / ((p : ℝ) * (1 - x))),
    trivial, ?_⟩)
  · rintro _ ⟨t, -, rfl⟩; dsimp only; rw [cgf_id_bernoulliMeasure, add_comm (1 - (p : ℝ))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgeom := geom_mean_le_arith_mean2_weighted hx0.le hx1_sub.le
      (div_nonneg (mul_nonneg hp0.le (exp_pos t).le) hx0.le)
      (div_nonneg hp1_sub.le hx1_sub.le) (by ring)
    have hlog := log_le_log (mul_pos (rpow_pos_of_pos (div_pos (mul_pos hp0 (exp_pos t)) hx0) _)
      (rpow_pos_of_pos (div_pos hp1_sub hx1_sub) _)) hgeom
    rw [log_mul (rpow_pos_of_pos (div_pos (mul_pos hp0 (exp_pos t)) hx0) _).ne'
        (rpow_pos_of_pos (div_pos hp1_sub hx1_sub) _).ne',
      log_rpow (div_pos (mul_pos hp0 (exp_pos t)) hx0), log_rpow (div_pos hp1_sub hx1_sub),
      mul_div_cancel₀ _ hx0.ne', mul_div_cancel₀ _ hx1_sub.ne',
      mul_div_right_comm, log_mul (div_pos hp0 hx0).ne' (exp_pos t).ne', log_exp,
      show log ((p : ℝ) / x) = -log (x / (p : ℝ)) by rw [← log_inv, inv_div],
      show log ((1 - (p : ℝ)) / (1 - x)) = -log ((1 - x) / (1 - (p : ℝ))) by
        rw [← log_inv, inv_div]] at hlog
    linarith
  · dsimp only; rw [cgf_id_bernoulliMeasure, add_comm (1 - (p : ℝ))]; congr 1
    rw [exp_log (by positivity : 0 < x * (1 - (p : ℝ)) / ((p : ℝ) * (1 - x))),
      show (p : ℝ) * (x * (1 - (p : ℝ)) / ((p : ℝ) * (1 - x))) + (1 - (p : ℝ)) =
        (1 - (p : ℝ)) / (1 - x) by field_simp [hp0.ne', hx1_sub.ne']; ring,
      show log ((1 - (p : ℝ)) / (1 - x)) = -log ((1 - x) / (1 - (p : ℝ))) by
        rw [← log_inv, inv_div],
      show x * (1 - (p : ℝ)) / ((p : ℝ) * (1 - x)) =
        (x / (p : ℝ)) / ((1 - x) / (1 - (p : ℝ))) by field_simp,
      log_div (div_pos hx0 hp0).ne' (div_pos hx1_sub hp1_sub).ne']
    ring

/-- Outside `[0, 1]`, the Cramér rate function of `bernoulliMeasure 1 0 p` is `∞`. -/
theorem cramerRate_id_bernoulliMeasure_of_notMem_Icc (p : unitInterval) {x : ℝ}
    (hx : x ∉ Icc (0 : ℝ) 1) : cramerRate id (bernoulliMeasure (1 : ℝ) 0 p) x = ∞ := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  have hZ_pos (t : ℝ) : 0 < 1 - (p : ℝ) + (p : ℝ) * exp t := by
    rcases (unitInterval.nonneg p).eq_or_lt with hp_eq | hp_pos
    · rw [← hp_eq]; norm_num
    · linarith [mul_pos hp_pos (exp_pos t), sub_nonneg.mpr (unitInterval.le_one p)]
  rw [cramerRate_def, integrableExpSet_id_bernoulliMeasure]
  refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
  lift b to ℝ≥0 using hb.ne_top
  rcases hx with hx0 | hx1
  · let t : ℝ := -(((b : ℝ) + 1) / (-x)); have hnx : 0 < -x := neg_pos.mpr hx0
    have hlog_le : log (1 - (p : ℝ) + (p : ℝ) * exp t) ≤ 0 := log_nonpos (hZ_pos t).le (by
      have hexp_le : exp t ≤ 1 :=
        exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by positivity) hnx.le))
      nlinarith [unitInterval.nonneg p, unitInterval.le_one p])
    have htx : t * x = (b : ℝ) + 1 := by
      dsimp only [t]
      rw [show -(((b : ℝ) + 1) / (-x)) * x = (((b : ℝ) + 1) / (-x)) * (-x) by ring,
        div_mul_cancel₀ _ hnx.ne']
    refine lt_sSup_iff.mpr ⟨_, mem_image_of_mem _ (mem_univ t), ?_⟩
    rw [cgf_id_bernoulliMeasure, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [b.coe_nonneg])).mpr (by linarith)
  · let t : ℝ := ((b : ℝ) + 1) / (x - 1); have hx1' : 0 < x - 1 := sub_pos.mpr hx1
    have hlog_le : log (1 - (p : ℝ) + (p : ℝ) * exp t) ≤ t :=
      (log_le_log (hZ_pos t) (by
        have hexp_ge : 1 ≤ exp t := one_le_exp (div_nonneg (by positivity) hx1'.le)
        nlinarith [unitInterval.nonneg p, unitInterval.le_one p])).trans_eq (log_exp t)
    have htx : t * (x - 1) = (b : ℝ) + 1 := div_mul_cancel₀ _ hx1'.ne'
    refine lt_sSup_iff.mpr ⟨_, mem_image_of_mem _ (mem_univ t), ?_⟩
    rw [cgf_id_bernoulliMeasure, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [b.coe_nonneg])).mpr (by linarith)

/-- Complete closed form of the Cramér rate function of `bernoulliMeasure 1 0 p` (`0 < p < 1`). -/
theorem cramerRate_id_bernoulliMeasure {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (x : ℝ) :
    cramerRate id (bernoulliMeasure (1 : ℝ) 0 p) x =
      if hx : x ∈ Icc (0 : ℝ) 1 then
        InformationTheory.klDiv
          (bernoulliMeasure true false ⟨x, hx⟩) (bernoulliMeasure true false p)
      else ∞ := by
  split_ifs with hx
  · exact cramerRate_id_bernoulliMeasure_mem_Icc hp0 hp1 hx
  · exact cramerRate_id_bernoulliMeasure_of_notMem_Icc p hx

/-- Whenever `integrableExpSet X μ = {0}`, `cramerRate X μ` vanishes identically. -/
theorem cramerRate_eq_zero_of_integrableExpSet_eq_singleton_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hdom : integrableExpSet X μ = {0}) (x : ℝ) : cramerRate X μ x = 0 := by
  rw [cramerRate_def, hdom, image_singleton]; simp

/-- Whenever `integrableExpSet X μ = {0}`, `cramerRate X μ` is not a good rate function on `ℝ`. -/
theorem not_isGoodRateFunction_cramerRate_of_integrableExpSet_eq_singleton_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hdom : integrableExpSet X μ = {0}) : ¬ IsGoodRateFunction (cramerRate X μ) := fun hgood ↦
  noncompact_univ ℝ ((by ext x; simp [cramerRate_eq_zero_of_integrableExpSet_eq_singleton_zero
    hdom x] : {x : ℝ | cramerRate X μ x ≤ 0} = univ) ▸ hgood.isCompact_sublevel 0 (by simp))

/-- For nondegenerate `cauchyMeasure x₀ γ` (`γ ≠ 0`), `cramerRate` is `0`. -/
@[simp]
theorem cramerRate_id_cauchyMeasure_eq_zero (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (x : ℝ) :
    cramerRate id (cauchyMeasure x₀ γ) x = 0 :=
  cramerRate_eq_zero_of_integrableExpSet_eq_singleton_zero
    (TauCeti.Probability.integrableExpSet_id_cauchyMeasure x₀ hγ) x

/-- **Negative separation witness**: `cramerRate id (cauchyMeasure x₀ γ)` (`γ ≠ 0`) is not a good
rate function on `ℝ`. -/
theorem not_isGoodRateFunction_cramerRate_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ¬ IsGoodRateFunction (cramerRate id (cauchyMeasure x₀ γ)) :=
  not_isGoodRateFunction_cramerRate_of_integrableExpSet_eq_singleton_zero
    (TauCeti.Probability.integrableExpSet_id_cauchyMeasure x₀ hγ)

/-- Positive and negative `[Nontrivial]` separation witnesses for `IsGoodRateFunction`. -/
theorem exists_isGoodRateFunction_and_not_isGoodRateFunction_cramerRate :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsGoodRateFunction (cramerRate id μ)) ∧
      (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ¬ IsGoodRateFunction (cramerRate id μ)) :=
  ⟨⟨gaussianReal 0 1, inferInstance, isGoodRateFunction_cramerRate (by simp)⟩,
    ⟨cauchyMeasure 0 1, inferInstance,
      not_isGoodRateFunction_cramerRate_cauchyMeasure 0 one_ne_zero⟩⟩

end Examples

end ProbabilityTheory
