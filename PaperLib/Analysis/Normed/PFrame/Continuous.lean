module

public import PaperLib.Analysis.ContinuousFrame.Defs
public import PaperLib.Analysis.Normed.PFrame.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Continuous Parseval $p$-Frames, Continuous Frame Entropies, and Continuous Kraus Conjecture

Continuous Parseval $p$-frames ($1 \le p < \infty$) for normed spaces `X` and their strong duals
`StrongDual 𝕜 X` over arbitrary measure spaces `(Ω, μ)`, together with nonvanishing loci,
extended-real and real continuous $p$-Shannon entropies, Jensen entropy upper bounds, iterated
1D cross-product and entropy lower bounds, Hilbert-space continuous Parseval frame bridges, the
canonical `PaperLib.NormedSpace.ContinuousKrausConjecture` predicate with unconditional special
cases, and non-degenerate continuous witnesses on `EuclideanSpace ℂ (Fin 2)` and `PiLp 1 (Fin 2)`.

## Main declarations

- `PaperLib.NormedSpace.IsContinuousParsevalPFrame`,
  `PaperLib.NormedSpace.IsDualContinuousParsevalPFrame`: continuous Parseval $p$-frame predicates on
  `X` and `StrongDual 𝕜 X` with `_def`, `_iff`, `.integrable`, `.integral_norm_div_rpow_eq_one`,
  `.measure_univ_pos`, `.nonempty`, and counting-measure bridges
  (`isContinuousParsevalPFrame_count_iff`, `isDualContinuousParsevalPFrame_count_iff`).
- `PaperLib.NormedSpace.continuousPFrameNonzeroSet`,
  `PaperLib.NormedSpace.dualContinuousPFrameNonzeroSet`: nonvanishing loci `X_f` and `X^*_τ` with
  membership and scaling lemmas.
- `PaperLib.NormedSpace.continuousPShannonEntropy`,
  `PaperLib.NormedSpace.continuousPShannonEntropyENNReal`,
  `PaperLib.NormedSpace.dualContinuousPShannonEntropy`,
  `PaperLib.NormedSpace.dualContinuousPShannonEntropyENNReal`: continuous $p$-Shannon entropies with
  nonnegativity, integrability under `[IsFiniteMeasure μ]`, Jensen upper bound
  `continuousPShannonEntropy_le_log_measureReal`, and iterated 1D cross-product / entropy lower
  bounds (`IsContinuousParsevalPFrame.mul_measure_inv_rpow_le_ennreal`,
  `IsContinuousParsevalPFrame.neg_mul_log_le_add_entropy_ennreal`,
  `IsContinuousParsevalPFrame.mul_measureReal_inv_rpow_le`,
  `IsContinuousParsevalPFrame.neg_mul_log_le_add_entropy`).
- `PaperLib.NormedSpace.isContinuousParsevalPFrame_innerSL_iff`,
  `PaperLib.NormedSpace.IsContinuousParsevalPFrame.isParsevalContinuousFrame`,
  `PaperLib.NormedSpace.isContinuousParsevalPFrame_of_isParsevalContinuousFrame`,
  `PaperLib.NormedSpace.exists_inner_ne_zero_of_isContinuousParsevalPFrame`,
  `PaperLib.NormedSpace.ContinuousKrausConjectureFor`,
  `PaperLib.NormedSpace.ContinuousKrausConjecture`,
  `PaperLib.NormedSpace.continuousKrausInequality_of_sup_eq_one`,
  `PaperLib.NormedSpace.continuousKrausConjectureFor_of_finrank_eq_one`: Hilbert-space bridges,
  canonical Continuous Kraus Conjecture predicate, and unconditional special cases.

## References

- S. T. Ali, J.-P. Antoine, and J.-P. Gazeau, *Continuous Frames in Hilbert Space*, Ann. Physics
  222 (1993), 1–37, `doi:10.1006/aphy.1993.1016`.
- O. Christensen and D. T. Stoeva, *$p$-Frames in Separable Banach Spaces*, Adv. Comput. Math.
  18 (2003), no. 2–4, 117–126, `doi:10.1023/a:1021364413257`.
- S. Wehner and A. Winter, *Entropic uncertainty relations—a survey*, New J. Phys. 12 (2010),
  025009, `doi:10.1088/1367-2630/12/2/025009`.
- P. J. Coles, M. Berta, M. Tomamichel, and S. Wehner, *Entropic uncertainty relations and their
  applications*, Rev. Modern Phys. 89 (2017), 015002, `doi:10.1103/revmodphys.89.015002`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal ComplexConjugate

namespace PaperLib.NormedSpace

open _root_.NormedSpace

/-! ### Continuous Parseval $p$-frames on `X` and `X*` -/

section ContinuousParsevalPFrameDefs

variable {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace Ω]

/-- A measurable family `f : Ω → StrongDual 𝕜 X` over a measure space `(Ω, μ)` is a
*continuous Parseval $p$-frame* ($1 \le p < \infty$) for `X` if `1 ≤ p`, `α ↦ f α x` is
measurable for every `x : X`, and `‖x‖ ^ p = ∫ α, ‖f α x‖ ^ p ∂μ` for every `x : X`. -/
def IsContinuousParsevalPFrame (μ : Measure Ω) (p : ℝ) (f : Ω → StrongDual 𝕜 X) : Prop :=
  1 ≤ p ∧ (∀ x : X, Measurable (fun α ↦ f α x)) ∧
    ∀ x : X, ‖x‖ ^ p = ∫ α, ‖f α x‖ ^ p ∂μ

/-- Definitional unfolding of `IsContinuousParsevalPFrame`. -/
lemma isContinuousParsevalPFrame_def (μ : Measure Ω) (p : ℝ) (f : Ω → StrongDual 𝕜 X) :
    IsContinuousParsevalPFrame μ p f =
      (1 ≤ p ∧ (∀ x : X, Measurable (fun α ↦ f α x)) ∧
        ∀ x : X, ‖x‖ ^ p = ∫ α, ‖f α x‖ ^ p ∂μ) := by
  rw [IsContinuousParsevalPFrame]

/-- Characterization of `IsContinuousParsevalPFrame`. -/
lemma isContinuousParsevalPFrame_iff (μ : Measure Ω) (p : ℝ) (f : Ω → StrongDual 𝕜 X) :
    IsContinuousParsevalPFrame μ p f ↔
      1 ≤ p ∧ (∀ x : X, Measurable (fun α ↦ f α x)) ∧
        ∀ x : X, ‖x‖ ^ p = ∫ α, ‖f α x‖ ^ p ∂μ := by
  rw [isContinuousParsevalPFrame_def]

end ContinuousParsevalPFrameDefs

section DualContinuousParsevalPFrameDefs

variable {X Ω : Type*} [NormedAddCommGroup X] [MeasurableSpace Ω]

/-- A measurable family `τ : Ω → X` over a measure space `(Ω, μ)` is a
*continuous Parseval $p$-frame for `StrongDual 𝕜 X`* ($1 \le p < \infty$) if `1 ≤ p`,
`α ↦ f (τ α)` is measurable for every `f : StrongDual 𝕜 X`, and
`‖f‖ ^ p = ∫ α, ‖f (τ α)‖ ^ p ∂μ` for every `f : StrongDual 𝕜 X`. -/
def IsDualContinuousParsevalPFrame (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X]
    (μ : Measure Ω) (p : ℝ) (τ : Ω → X) : Prop :=
  1 ≤ p ∧ (∀ f : StrongDual 𝕜 X, Measurable (fun α ↦ f (τ α))) ∧
    ∀ f : StrongDual 𝕜 X, ‖f‖ ^ p = ∫ α, ‖f (τ α)‖ ^ p ∂μ

/-- Definitional unfolding of `IsDualContinuousParsevalPFrame`. -/
lemma isDualContinuousParsevalPFrame_def (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X]
    (μ : Measure Ω) (p : ℝ) (τ : Ω → X) :
    IsDualContinuousParsevalPFrame 𝕜 μ p τ =
      (1 ≤ p ∧ (∀ f : StrongDual 𝕜 X, Measurable (fun α ↦ f (τ α))) ∧
        ∀ f : StrongDual 𝕜 X, ‖f‖ ^ p = ∫ α, ‖f (τ α)‖ ^ p ∂μ) := by
  rw [IsDualContinuousParsevalPFrame]

/-- Characterization of `IsDualContinuousParsevalPFrame`. -/
lemma isDualContinuousParsevalPFrame_iff (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X]
    (μ : Measure Ω) (p : ℝ) (τ : Ω → X) :
    IsDualContinuousParsevalPFrame 𝕜 μ p τ ↔
      1 ≤ p ∧ (∀ f : StrongDual 𝕜 X, Measurable (fun α ↦ f (τ α))) ∧
        ∀ f : StrongDual 𝕜 X, ‖f‖ ^ p = ∫ α, ‖f (τ α)‖ ^ p ∂μ := by
  rw [isDualContinuousParsevalPFrame_def]

end DualContinuousParsevalPFrameDefs

section ContinuousParsevalPFrameProps

variable {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace Ω]

private lemma norm_unitNormalize_eq_one {x : X} (hx : x ≠ 0) :
    ‖(‖x‖ : 𝕜)⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma nonempty_of_measure_univ_pos {μ : Measure Ω} (hμ : 0 < μ Set.univ) :
    Nonempty Ω := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h0 : μ Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hempty]
  exact hμ.ne' h0

/-- The exponent of a continuous Parseval $p$-frame satisfies `1 ≤ p`. -/
lemma IsContinuousParsevalPFrame.one_le {μ : Measure Ω} {p : ℝ} {f : Ω → StrongDual 𝕜 X}
    (hf : IsContinuousParsevalPFrame μ p f) : 1 ≤ p := hf.1

/-- The exponent of a continuous Parseval $p$-frame is strictly positive. -/
lemma IsContinuousParsevalPFrame.pos {μ : Measure Ω} {p : ℝ} {f : Ω → StrongDual 𝕜 X}
    (hf : IsContinuousParsevalPFrame μ p f) : 0 < p := lt_of_lt_of_le zero_lt_one hf.1

/-- For every `x : X`, the coordinate map `α ↦ f α x` of a continuous Parseval $p$-frame is
measurable. -/
lemma IsContinuousParsevalPFrame.measurable {μ : Measure Ω} {p : ℝ} {f : Ω → StrongDual 𝕜 X}
    (hf : IsContinuousParsevalPFrame μ p f) (x : X) :
    Measurable (fun α ↦ f α x) := hf.2.1 x

/-- Continuous Parseval $p$-frame identity `‖x‖ ^ p = ∫ α, ‖f α x‖ ^ p ∂μ`. -/
lemma IsContinuousParsevalPFrame.norm_rpow_eq_integral {μ : Measure Ω} {p : ℝ}
    {f : Ω → StrongDual 𝕜 X} (hf : IsContinuousParsevalPFrame μ p f) (x : X) :
    ‖x‖ ^ p = ∫ α, ‖f α x‖ ^ p ∂μ := hf.2.2 x

/-- Every continuous Parseval $p$-frame makes `α ↦ ‖f α x‖ ^ p` integrable for every `x : X`. -/
theorem IsContinuousParsevalPFrame.integrable {μ : Measure Ω} {p : ℝ} {f : Ω → StrongDual 𝕜 X}
    (hf : IsContinuousParsevalPFrame μ p f) (x : X) :
    Integrable (fun α ↦ ‖f α x‖ ^ p) μ := by
  by_cases hx : x = 0
  · subst hx
    simp [hf.pos.ne']
  · have hpos : (0 : ℝ) < ‖x‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) p
    refine Integrable.of_integral_ne_zero ?_
    rw [← hf.norm_rpow_eq_integral x]
    exact hpos.ne'

/-- For any nonzero `x : X`, a continuous Parseval $p$-frame normalizes to unit integral on
`(‖x‖ : 𝕜)⁻¹ • x`. -/
theorem IsContinuousParsevalPFrame.integral_norm_div_rpow_eq_one {μ : Measure Ω} {p : ℝ}
    {f : Ω → StrongDual 𝕜 X} (hf : IsContinuousParsevalPFrame μ p f) {x : X} (hx : x ≠ 0) :
    (∫ α, ‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p ∂μ) = 1 := by
  rw [← hf.norm_rpow_eq_integral ((‖x‖ : 𝕜)⁻¹ • x), norm_unitNormalize_eq_one hx, Real.one_rpow]

/-- In `ℝ≥0∞`, the Lebesgue integral of `ENNReal.ofReal (‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p)` equals `1`
for any nonzero `x : X`. -/
lemma IsContinuousParsevalPFrame.lintegral_ofReal_norm_div_rpow_eq_one {μ : Measure Ω} {p : ℝ}
    {f : Ω → StrongDual 𝕜 X} (hf : IsContinuousParsevalPFrame μ p f) {x : X} (hx : x ≠ 0) :
    (∫⁻ α, ENNReal.ofReal (‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p) ∂μ) = 1 := by
  have hnn : 0 ≤ᵐ[μ] fun α ↦ ‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p :=
    .of_forall fun α ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable _) hnn,
    hf.integral_norm_div_rpow_eq_one hx, ENNReal.ofReal_one]

/-- Over a nontrivial normed space `X`, the underlying measure of a continuous Parseval $p$-frame
satisfies `0 < μ Set.univ`. -/
lemma IsContinuousParsevalPFrame.measure_univ_pos [Nontrivial X] {μ : Measure Ω} {p : ℝ}
    {f : Ω → StrongDual 𝕜 X} (hf : IsContinuousParsevalPFrame μ p f) :
    0 < μ Set.univ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero, Measure.measure_univ_eq_zero] at h0
  have h1 := hf.integral_norm_div_rpow_eq_one hx
  simp [h0] at h1

/-- Over a nontrivial normed space `X`, the index space of a continuous Parseval $p$-frame is
nonempty. -/
lemma IsContinuousParsevalPFrame.nonempty [Nontrivial X] {μ : Measure Ω} {p : ℝ}
    {f : Ω → StrongDual 𝕜 X} (hf : IsContinuousParsevalPFrame μ p f) :
    Nonempty Ω :=
  nonempty_of_measure_univ_pos hf.measure_univ_pos

/-- For a `1`-bounded continuous Parseval $p$-frame (`∀ α, ‖f α‖ ≤ 1`) and `x ≠ 0`, every
normalized coordinate weight `‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p` is at most `1`. -/
lemma IsContinuousParsevalPFrame.norm_div_rpow_le_one {μ : Measure Ω} {p : ℝ}
    {f : Ω → StrongDual 𝕜 X} (hf : IsContinuousParsevalPFrame μ p f)
    (hf1 : ∀ α : Ω, ‖f α‖ ≤ 1) {x : X} (hx : x ≠ 0) (α : Ω) :
    ‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p ≤ 1 := by
  have hnorm : ‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ≤ 1 := by
    calc ‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖
        ≤ ‖f α‖ * ‖(‖x‖ : 𝕜)⁻¹ • x‖ := (f α).le_opNorm _
      _ = ‖f α‖ := by rw [norm_unitNormalize_eq_one hx, mul_one]
      _ ≤ 1 := hf1 α
  exact Real.rpow_le_one (norm_nonneg _) hnorm hf.pos.le

/-- The exponent of a dual continuous Parseval $p$-frame satisfies `1 ≤ p`. -/
lemma IsDualContinuousParsevalPFrame.one_le {μ : Measure Ω} {p : ℝ} {τ : Ω → X}
    (hτ : IsDualContinuousParsevalPFrame 𝕜 μ p τ) : 1 ≤ p := hτ.1

/-- The exponent of a dual continuous Parseval $p$-frame is strictly positive. -/
lemma IsDualContinuousParsevalPFrame.pos {μ : Measure Ω} {p : ℝ} {τ : Ω → X}
    (hτ : IsDualContinuousParsevalPFrame 𝕜 μ p τ) : 0 < p := lt_of_lt_of_le zero_lt_one hτ.1

/-- For every `f : StrongDual 𝕜 X`, `α ↦ f (τ α)` is measurable for a dual continuous Parseval
$p$-frame. -/
lemma IsDualContinuousParsevalPFrame.measurable {μ : Measure Ω} {p : ℝ} {τ : Ω → X}
    (hτ : IsDualContinuousParsevalPFrame 𝕜 μ p τ) (f : StrongDual 𝕜 X) :
    Measurable (fun α ↦ f (τ α)) := hτ.2.1 f

/-- Dual continuous Parseval $p$-frame identity `‖f‖ ^ p = ∫ α, ‖f (τ α)‖ ^ p ∂μ`. -/
lemma IsDualContinuousParsevalPFrame.norm_rpow_eq_integral {μ : Measure Ω} {p : ℝ} {τ : Ω → X}
    (hτ : IsDualContinuousParsevalPFrame 𝕜 μ p τ) (f : StrongDual 𝕜 X) :
    ‖f‖ ^ p = ∫ α, ‖f (τ α)‖ ^ p ∂μ := hτ.2.2 f

/-- Canonical double-dual evaluation turns a dual continuous Parseval $p$-frame `τ : Ω → X` into
a continuous Parseval $p$-frame on `StrongDual 𝕜 X`. -/
theorem IsDualContinuousParsevalPFrame.isContinuousParsevalPFrame_eval {μ : Measure Ω} {p : ℝ}
    {τ : Ω → X} (hτ : IsDualContinuousParsevalPFrame 𝕜 μ p τ) :
    IsContinuousParsevalPFrame μ p (fun α ↦ inclusionInDoubleDual 𝕜 X (τ α)) := by
  refine ⟨hτ.1, fun f ↦ ?_, fun f ↦ ?_⟩
  · simpa only [dual_def] using hτ.2.1 f
  · simpa only [dual_def] using hτ.2.2 f

/-- Every dual continuous Parseval $p$-frame makes `α ↦ ‖f (τ α)‖ ^ p` integrable for every
`f : StrongDual 𝕜 X`. -/
theorem IsDualContinuousParsevalPFrame.integrable {μ : Measure Ω} {p : ℝ} {τ : Ω → X}
    (hτ : IsDualContinuousParsevalPFrame 𝕜 μ p τ) (f : StrongDual 𝕜 X) :
    Integrable (fun α ↦ ‖f (τ α)‖ ^ p) μ :=
  hτ.isContinuousParsevalPFrame_eval.integrable f

/-- For any nonzero `f : StrongDual 𝕜 X`, a dual continuous Parseval $p$-frame normalizes to unit
integral on `(‖f‖ : 𝕜)⁻¹ • f`. -/
theorem IsDualContinuousParsevalPFrame.integral_norm_div_rpow_eq_one {μ : Measure Ω} {p : ℝ}
    {τ : Ω → X} (hτ : IsDualContinuousParsevalPFrame 𝕜 μ p τ) {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    (∫ α, (‖f (τ α)‖ / ‖f‖) ^ p ∂μ) = 1 := by
  have h := hτ.isContinuousParsevalPFrame_eval.integral_norm_div_rpow_eq_one hf
  refine (integral_congr_ae (.of_forall fun α ↦ ?_)).trans h
  simp only [dual_def, FunLike.coe_smul, Pi.smul_apply, norm_smul, norm_inv,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg f), div_eq_inv_mul]

/-- Over a nontrivial normed space `X`, the underlying measure of a dual continuous Parseval
$p$-frame satisfies `0 < μ Set.univ`. -/
lemma IsDualContinuousParsevalPFrame.measure_univ_pos [Nontrivial X] {μ : Measure Ω} {p : ℝ}
    {τ : Ω → X} (hτ : IsDualContinuousParsevalPFrame 𝕜 μ p τ) :
    0 < μ Set.univ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨f, hfn, _⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx)
  have hf : f ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hfn; exact zero_ne_one hfn
  have : Nontrivial (StrongDual 𝕜 X) := ⟨⟨f, 0, hf⟩⟩
  exact hτ.isContinuousParsevalPFrame_eval.measure_univ_pos

/-- Over a nontrivial normed space `X`, the index space of a dual continuous Parseval $p$-frame
is nonempty. -/
lemma IsDualContinuousParsevalPFrame.nonempty [Nontrivial X] {μ : Measure Ω} {p : ℝ}
    {τ : Ω → X} (hτ : IsDualContinuousParsevalPFrame 𝕜 μ p τ) :
    Nonempty Ω :=
  nonempty_of_measure_univ_pos hτ.measure_univ_pos

/-- Under the counting measure on a finite type `ι`, continuous Parseval $p$-frames coincide with
finite Parseval $p$-frames. -/
theorem isContinuousParsevalPFrame_count_iff {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ℝ} {f : ι → StrongDual 𝕜 X} :
    IsContinuousParsevalPFrame Measure.count p f ↔ IsParsevalPFrame p f := by
  rw [isContinuousParsevalPFrame_iff, isParsevalPFrame_iff]
  constructor
  · rintro ⟨hp, _, hid⟩
    refine ⟨hp, fun x ↦ ?_⟩
    rw [hid x, integral_count]
  · rintro ⟨hp, hid⟩
    refine ⟨hp, fun x ↦ measurable_of_finite _, fun x ↦ ?_⟩
    rw [hid x, integral_count]

/-- Under the counting measure on a finite type `ι`, dual continuous Parseval $p$-frames coincide
with finite dual Parseval $p$-frames. -/
theorem isDualContinuousParsevalPFrame_count_iff {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ℝ} {τ : ι → X} :
    IsDualContinuousParsevalPFrame 𝕜 Measure.count p τ ↔ IsDualParsevalPFrame 𝕜 p τ := by
  rw [isDualContinuousParsevalPFrame_iff, isDualParsevalPFrame_iff]
  constructor
  · rintro ⟨hp, _, hid⟩
    refine ⟨hp, fun f ↦ ?_⟩
    rw [hid f, integral_count]
  · rintro ⟨hp, hid⟩
    refine ⟨hp, fun f ↦ measurable_of_finite _, fun f ↦ ?_⟩
    rw [hid f, integral_count]

end ContinuousParsevalPFrameProps

/-! ### Nonvanishing loci and continuous $p$-Shannon entropies -/

section ContinuousNonzeroSets

variable {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Nonvanishing locus `X_f = {x : X | ∀ α, f α x ≠ 0}` of a continuous family of functionals. -/
def continuousPFrameNonzeroSet (f : Ω → StrongDual 𝕜 X) : Set X :=
  {x : X | ∀ α : Ω, f α x ≠ 0}

/-- Definitional unfolding of `continuousPFrameNonzeroSet`. -/
lemma continuousPFrameNonzeroSet_def (f : Ω → StrongDual 𝕜 X) :
    continuousPFrameNonzeroSet f = {x : X | ∀ α : Ω, f α x ≠ 0} := by
  rw [continuousPFrameNonzeroSet]

/-- Membership characterization for `continuousPFrameNonzeroSet`. -/
lemma mem_continuousPFrameNonzeroSet_iff (f : Ω → StrongDual 𝕜 X) (x : X) :
    x ∈ continuousPFrameNonzeroSet f ↔ ∀ α : Ω, f α x ≠ 0 := by
  rw [continuousPFrameNonzeroSet_def, Set.mem_ofPred_eq]

/-- Every vector in `continuousPFrameNonzeroSet f` is nonzero whenever `Ω` is nonempty. -/
lemma ne_zero_of_mem_continuousPFrameNonzeroSet [Nonempty Ω] {f : Ω → StrongDual 𝕜 X} {x : X}
    (hx : x ∈ continuousPFrameNonzeroSet f) : x ≠ 0 := by
  intro h0
  obtain ⟨α⟩ := ‹Nonempty Ω›
  exact hx α (by simp [h0])

/-- Nonzero scalar multiplication preserves `continuousPFrameNonzeroSet f`. -/
lemma smul_mem_continuousPFrameNonzeroSet {f : Ω → StrongDual 𝕜 X} {x : X} {c : 𝕜}
    (hc : c ≠ 0) (hx : x ∈ continuousPFrameNonzeroSet f) :
    c • x ∈ continuousPFrameNonzeroSet f := by
  intro α
  rw [map_smul, smul_eq_mul]
  exact mul_ne_zero hc (hx α)

end ContinuousNonzeroSets

section DualContinuousNonzeroSets

variable {X Ω : Type*} [NormedAddCommGroup X]

/-- Dual nonvanishing locus `X^*_τ = {f : StrongDual 𝕜 X | ∀ α, f (τ α) ≠ 0}` of a family
`τ : Ω → X`. -/
def dualContinuousPFrameNonzeroSet (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (τ : Ω → X) :
    Set (StrongDual 𝕜 X) :=
  {f : StrongDual 𝕜 X | ∀ α : Ω, f (τ α) ≠ 0}

/-- Definitional unfolding of `dualContinuousPFrameNonzeroSet`. -/
lemma dualContinuousPFrameNonzeroSet_def (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (τ : Ω → X) :
    dualContinuousPFrameNonzeroSet 𝕜 τ = {f : StrongDual 𝕜 X | ∀ α : Ω, f (τ α) ≠ 0} := by
  rw [dualContinuousPFrameNonzeroSet]

/-- Membership characterization for `dualContinuousPFrameNonzeroSet`. -/
lemma mem_dualContinuousPFrameNonzeroSet_iff (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X]
    (τ : Ω → X) (f : StrongDual 𝕜 X) :
    f ∈ dualContinuousPFrameNonzeroSet 𝕜 τ ↔ ∀ α : Ω, f (τ α) ≠ 0 := by
  rw [dualContinuousPFrameNonzeroSet_def, Set.mem_ofPred_eq]

/-- `dualContinuousPFrameNonzeroSet 𝕜 τ` equals `continuousPFrameNonzeroSet` of the canonical
double-dual evaluation family. -/
lemma dualContinuousPFrameNonzeroSet_eq_continuousPFrameNonzeroSet_eval
    (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (τ : Ω → X) :
    dualContinuousPFrameNonzeroSet 𝕜 τ =
      continuousPFrameNonzeroSet (fun α ↦ inclusionInDoubleDual 𝕜 X (τ α)) := by
  ext f
  simp only [mem_dualContinuousPFrameNonzeroSet_iff, mem_continuousPFrameNonzeroSet_iff,
    dual_def]

/-- Every functional in `dualContinuousPFrameNonzeroSet 𝕜 τ` is nonzero whenever `Ω` is
nonempty. -/
lemma ne_zero_of_mem_dualContinuousPFrameNonzeroSet {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X]
    [Nonempty Ω] {τ : Ω → X} {f : StrongDual 𝕜 X}
    (hf : f ∈ dualContinuousPFrameNonzeroSet 𝕜 τ) : f ≠ 0 := by
  intro h0
  obtain ⟨α⟩ := ‹Nonempty Ω›
  exact hf α (by simp [h0])

/-- Nonzero scalar multiplication preserves `dualContinuousPFrameNonzeroSet 𝕜 τ`. -/
lemma smul_mem_dualContinuousPFrameNonzeroSet {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X]
    {τ : Ω → X} {f : StrongDual 𝕜 X} {c : 𝕜}
    (hc : c ≠ 0) (hf : f ∈ dualContinuousPFrameNonzeroSet 𝕜 τ) :
    c • f ∈ dualContinuousPFrameNonzeroSet 𝕜 τ := by
  intro α
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero hc (hf α)

end DualContinuousNonzeroSets

section ContinuousEntropyDefs

variable {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace Ω]

/-- Real-valued continuous $p$-Shannon entropy
`S_f(x) = - ∫ α, ‖f α (x / ‖x‖)‖ ^ p * log (‖f α (x / ‖x‖)‖ ^ p) ∂μ`. -/
def continuousPShannonEntropy (μ : Measure Ω) (p : ℝ) (f : Ω → StrongDual 𝕜 X) (x : X) : ℝ :=
  -∫ α, ‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p * Real.log (‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p) ∂μ

/-- Definitional unfolding of `continuousPShannonEntropy`. -/
lemma continuousPShannonEntropy_def (μ : Measure Ω) (p : ℝ) (f : Ω → StrongDual 𝕜 X) (x : X) :
    continuousPShannonEntropy μ p f x =
      -∫ α, ‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p * Real.log (‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p) ∂μ := by
  rw [continuousPShannonEntropy]

/-- `continuousPShannonEntropy` expressed as the Bochner integral of `Real.negMulLog`. -/
lemma continuousPShannonEntropy_eq_integral_negMulLog (μ : Measure Ω) (p : ℝ)
    (f : Ω → StrongDual 𝕜 X) (x : X) :
    continuousPShannonEntropy μ p f x =
      ∫ α, Real.negMulLog (‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p) ∂μ := by
  rw [continuousPShannonEntropy_def, ← integral_neg]
  refine integral_congr_ae (.of_forall fun α ↦ ?_)
  rw [Real.negMulLog_def]
  dsimp only
  rw [neg_mul]

/-- Extended-nonnegative continuous $p$-Shannon entropy
`S_f^{enn}(x) = ∫⁻ α, ENNReal.ofReal (Real.negMulLog (‖f α (x / ‖x‖)‖ ^ p)) ∂μ`. -/
def continuousPShannonEntropyENNReal (μ : Measure Ω) (p : ℝ) (f : Ω → StrongDual 𝕜 X)
    (x : X) : ℝ≥0∞ :=
  ∫⁻ α, ENNReal.ofReal (Real.negMulLog (‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p)) ∂μ

/-- Definitional unfolding of `continuousPShannonEntropyENNReal`. -/
lemma continuousPShannonEntropyENNReal_def (μ : Measure Ω) (p : ℝ) (f : Ω → StrongDual 𝕜 X)
    (x : X) :
    continuousPShannonEntropyENNReal μ p f x =
      ∫⁻ α, ENNReal.ofReal (Real.negMulLog (‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p)) ∂μ := by
  rw [continuousPShannonEntropyENNReal]

/-- Real-valued dual continuous $p$-Shannon entropy
`S_τ(f) = - ∫ α, (‖f (τ α)‖ / ‖f‖) ^ p * log ((‖f (τ α)‖ / ‖f‖) ^ p) ∂μ`. -/
def dualContinuousPShannonEntropy (μ : Measure Ω) (p : ℝ) (τ : Ω → X)
    (f : StrongDual 𝕜 X) : ℝ :=
  -∫ α, (‖f (τ α)‖ / ‖f‖) ^ p * Real.log ((‖f (τ α)‖ / ‖f‖) ^ p) ∂μ

/-- Definitional unfolding of `dualContinuousPShannonEntropy`. -/
lemma dualContinuousPShannonEntropy_def (μ : Measure Ω) (p : ℝ) (τ : Ω → X)
    (f : StrongDual 𝕜 X) :
    dualContinuousPShannonEntropy μ p τ f =
      -∫ α, (‖f (τ α)‖ / ‖f‖) ^ p * Real.log ((‖f (τ α)‖ / ‖f‖) ^ p) ∂μ := by
  rw [dualContinuousPShannonEntropy]

/-- `dualContinuousPShannonEntropy` equals `continuousPShannonEntropy` of the canonical
double-dual evaluation family. -/
lemma dualContinuousPShannonEntropy_eq_continuousPShannonEntropy_eval (μ : Measure Ω) (p : ℝ)
    (τ : Ω → X) (f : StrongDual 𝕜 X) :
    dualContinuousPShannonEntropy μ p τ f =
      continuousPShannonEntropy μ p
        (fun α ↦ inclusionInDoubleDual 𝕜 X (τ α)) f := by
  rw [dualContinuousPShannonEntropy_def, continuousPShannonEntropy_def]
  congr 1
  refine integral_congr_ae (.of_forall fun α ↦ ?_)
  simp only [dual_def, FunLike.coe_smul, Pi.smul_apply, norm_smul, norm_inv,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg f), div_eq_inv_mul]

/-- Extended-nonnegative dual continuous $p$-Shannon entropy. -/
def dualContinuousPShannonEntropyENNReal (μ : Measure Ω) (p : ℝ) (τ : Ω → X)
    (f : StrongDual 𝕜 X) : ℝ≥0∞ :=
  ∫⁻ α, ENNReal.ofReal (Real.negMulLog ((‖f (τ α)‖ / ‖f‖) ^ p)) ∂μ

/-- Definitional unfolding of `dualContinuousPShannonEntropyENNReal`. -/
lemma dualContinuousPShannonEntropyENNReal_def (μ : Measure Ω) (p : ℝ) (τ : Ω → X)
    (f : StrongDual 𝕜 X) :
    dualContinuousPShannonEntropyENNReal μ p τ f =
      ∫⁻ α, ENNReal.ofReal (Real.negMulLog ((‖f (τ α)‖ / ‖f‖) ^ p)) ∂μ := by
  rw [dualContinuousPShannonEntropyENNReal]

/-- `dualContinuousPShannonEntropyENNReal` equals `continuousPShannonEntropyENNReal` of the
canonical double-dual evaluation family. -/
lemma dualContinuousPShannonEntropyENNReal_eq_continuousPShannonEntropyENNReal_eval
    (μ : Measure Ω) (p : ℝ) (τ : Ω → X) (f : StrongDual 𝕜 X) :
    dualContinuousPShannonEntropyENNReal μ p τ f =
      continuousPShannonEntropyENNReal μ p
        (fun α ↦ inclusionInDoubleDual 𝕜 X (τ α)) f := by
  rw [dualContinuousPShannonEntropyENNReal_def, continuousPShannonEntropyENNReal_def]
  refine lintegral_congr_ae (.of_forall fun α ↦ ?_)
  simp only [dual_def, FunLike.coe_smul, Pi.smul_apply, norm_smul, norm_inv,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg f), div_eq_inv_mul]

end ContinuousEntropyDefs

/-! ### Continuous entropy bounds and iterated 1D uncertainty inequalities -/

section ContinuousEntropyBounds

variable {𝕜 X Ω Δ : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [MeasurableSpace Ω] [MeasurableSpace Δ]

private lemma negMulLog_le_exp_neg_one {q : ℝ} (hq0 : 0 ≤ q) :
    Real.negMulLog q ≤ Real.exp (-1) := by
  rw [Real.negMulLog_def]
  rcases hq0.eq_or_lt with rfl | hq_pos
  · simpa using (Real.exp_pos (-1)).le
  · have hpos : 0 < (q * Real.exp 1)⁻¹ := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hlog_eq : Real.log ((q * Real.exp 1)⁻¹) = -Real.log q - 1 := by
      rw [Real.log_inv, Real.log_mul hq_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
      ring
    rw [hlog_eq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
    have hcalc : q * ((q * Real.exp 1)⁻¹ - 1) = Real.exp (-1) - q := by
      rw [Real.exp_neg]
      field_simp [hq_pos.ne', (Real.exp_pos 1).ne']
    linarith

private lemma measurable_rpow_norm {μ : Measure Ω} {p : ℝ} {f : Ω → StrongDual 𝕜 X}
    (hf : IsContinuousParsevalPFrame μ p f) (u : X) :
    Measurable (fun α ↦ ‖f α u‖ ^ p) :=
  (hf.measurable u).norm.pow_const p

private lemma measurable_negMulLog_rpow_norm {μ : Measure Ω} {p : ℝ} {f : Ω → StrongDual 𝕜 X}
    (hf : IsContinuousParsevalPFrame μ p f) (u : X) :
    Measurable (fun α ↦ Real.negMulLog (‖f α u‖ ^ p)) :=
  Real.continuous_negMulLog.measurable.comp (measurable_rpow_norm hf u)

/-- For a `1`-bounded continuous Parseval $p$-frame (`∀ α, ‖f α‖ ≤ 1`), `continuousPShannonEntropy`
is nonnegative at every nonzero `x : X`. -/
theorem IsContinuousParsevalPFrame.continuousPShannonEntropy_nonneg {μ : Measure Ω} {p : ℝ}
    {f : Ω → StrongDual 𝕜 X} (hf : IsContinuousParsevalPFrame μ p f)
    (hf1 : ∀ α : Ω, ‖f α‖ ≤ 1) {x : X} (hx : x ≠ 0) :
    0 ≤ continuousPShannonEntropy μ p f x := by
  rw [continuousPShannonEntropy_eq_integral_negMulLog]
  refine integral_nonneg fun α ↦ ?_
  exact Real.negMulLog_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
    (hf.norm_div_rpow_le_one hf1 hx α)

/-- Under `[IsFiniteMeasure μ]` and `1`-boundedness, the entropy integrand
`α ↦ Real.negMulLog (‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p)` is `μ`-integrable for every `x : X`. -/
theorem IsContinuousParsevalPFrame.integrable_negMulLog {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : ℝ} {f : Ω → StrongDual 𝕜 X} (hf : IsContinuousParsevalPFrame μ p f)
    (hf1 : ∀ α : Ω, ‖f α‖ ≤ 1) (x : X) :
    Integrable (fun α ↦ Real.negMulLog (‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p)) μ := by
  refine Integrable.of_bound
    (measurable_negMulLog_rpow_norm hf ((‖x‖ : 𝕜)⁻¹ • x)).aestronglyMeasurable
    (Real.exp (-1)) (.of_forall fun α ↦ ?_)
  have hnn : 0 ≤ Real.negMulLog (‖f α ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p) := by
    by_cases hx : x = 0
    · simp [hx, hf.pos.ne']
    · exact Real.negMulLog_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
        (hf.norm_div_rpow_le_one hf1 hx α)
  rw [Real.norm_of_nonneg hnn]
  exact negMulLog_le_exp_neg_one (Real.rpow_nonneg (norm_nonneg _) p)

/-- Under `[IsFiniteMeasure μ]` and `1`-boundedness, `ENNReal.ofReal` of
`continuousPShannonEntropy` coincides with `continuousPShannonEntropyENNReal`. -/
lemma IsContinuousParsevalPFrame.ofReal_continuousPShannonEntropy {μ : Measure Ω}
    [IsFiniteMeasure μ] {p : ℝ} {f : Ω → StrongDual 𝕜 X} (hf : IsContinuousParsevalPFrame μ p f)
    (hf1 : ∀ α : Ω, ‖f α‖ ≤ 1) {x : X} (hx : x ≠ 0) :
    ENNReal.ofReal (continuousPShannonEntropy μ p f x) =
      continuousPShannonEntropyENNReal μ p f x := by
  rw [continuousPShannonEntropy_eq_integral_negMulLog, continuousPShannonEntropyENNReal_def]
  refine ofReal_integral_eq_lintegral_ofReal (hf.integrable_negMulLog hf1 x) (.of_forall fun α ↦ ?_)
  exact Real.negMulLog_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
    (hf.norm_div_rpow_le_one hf1 hx α)

/-- **Continuous Jensen entropy upper bound**: for a `1`-bounded continuous Parseval $p$-frame
over a finite measure space `(Ω, μ)` and any nonzero `x : X`,
`continuousPShannonEntropy μ p f x ≤ Real.log (μ.real Set.univ)`. -/
theorem IsContinuousParsevalPFrame.continuousPShannonEntropy_le_log_measureReal
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℝ} {f : Ω → StrongDual 𝕜 X}
    (hf : IsContinuousParsevalPFrame μ p f) (hf1 : ∀ α : Ω, ‖f α‖ ≤ 1)
    {x : X} (hx : x ≠ 0) :
    continuousPShannonEntropy μ p f x ≤ Real.log (μ.real Set.univ) := by
  set u : X := (‖x‖ : 𝕜)⁻¹ • x
  let q : Ω → ℝ := fun α ↦ ‖f α u‖ ^ p
  have hq_meas : Measurable q := measurable_rpow_norm hf u
  have hq_nonneg : ∀ α, 0 ≤ q α := fun α ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hq_le_one : ∀ α, q α ≤ 1 := fun α ↦ hf.norm_div_rpow_le_one hf1 hx α
  have hq_int : Integrable q μ := hf.integrable u
  have hq_sum : (∫ α, q α ∂μ) = 1 := hf.integral_norm_div_rpow_eq_one hx
  let ℙ : Measure Ω := μ.withDensity (fun α ↦ ENNReal.ofReal (q α))
  have hℙ_univ : ℙ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hq_int (.of_forall hq_nonneg), hq_sum,
      ENNReal.ofReal_one]
  have hℙ_prob : IsProbabilityMeasure ℙ := ⟨hℙ_univ⟩
  let φ : Ω → ℝ := fun α ↦ (q α)⁻¹
  have hφ_meas : Measurable φ := hq_meas.inv
  have hφ_mem : ∀ᵐ α ∂ℙ, φ α ∈ Set.Ici (1 : ℝ) := by
    rw [ae_withDensity_iff hq_meas.ennreal_ofReal]
    refine .of_forall fun α hq_ne ↦ ?_
    have hpos : 0 < q α := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hq_ne)
    exact (one_le_inv₀ hpos).mpr (hq_le_one α)
  have hφ_int : Integrable φ ℙ := by
    refine ⟨hφ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_withDensity_eq_lintegral_mul _ hq_meas.ennreal_ofReal hφ_meas.eNorm]
    refine (lintegral_mono (μ := μ) (g := fun _ ↦ (1 : ℝ≥0∞)) fun α ↦ ?_).trans_lt ?_
    · change ENNReal.ofReal (q α) * ‖φ α‖ₑ ≤ 1
      rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr (hq_nonneg α)),
        ← ENNReal.ofReal_mul (hq_nonneg α)]
      refine ENNReal.ofReal_le_one.mpr ?_
      rcases (hq_nonneg α).eq_or_lt with h0 | hpos
      · simp [← h0]
      · simp [mul_inv_cancel₀ hpos.ne']
    · rw [lintegral_const]
      simp
  have hlogφ_int : Integrable (Real.log ∘ φ) ℙ := by
    refine ⟨(Real.measurable_log.comp hφ_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_withDensity_eq_lintegral_mul _
      hq_meas.ennreal_ofReal (Real.measurable_log.comp hφ_meas).eNorm]
    refine (lintegral_mono (μ := μ) (g := fun _ ↦ ENNReal.ofReal (Real.exp (-1)))
        fun α ↦ ?_).trans_lt ?_
    · change ENNReal.ofReal (q α) * ‖Real.log (φ α)‖ₑ ≤ ENNReal.ofReal (Real.exp (-1))
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (hq_nonneg α)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases (hq_nonneg α).eq_or_lt with h0 | hpos
      · simp [← h0, (Real.exp_pos (-1)).le]
      · have h1le : 1 ≤ φ α := (one_le_inv₀ hpos).mpr (hq_le_one α)
        have hlog_nn : 0 ≤ Real.log (φ α) := Real.log_nonneg h1le
        rw [Real.norm_of_nonneg hlog_nn, Real.log_inv, mul_neg, ← neg_mul]
        simpa only [Real.negMulLog_def] using negMulLog_le_exp_neg_one hpos.le
    · rw [lintegral_const]
      simpa using ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)
  have hconc : ConcaveOn ℝ (Set.Ici (1 : ℝ)) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ici_subset_Ioi.mpr zero_lt_one)
      (convex_Ici (1 : ℝ))
  have hlog_cont : ContinuousOn Real.log (Set.Ici (1 : ℝ)) :=
    Real.continuousOn_log.mono fun z hz ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hz)
  have hjensen := hconc.le_map_integral hlog_cont
    isClosed_Ici hφ_mem hφ_int hlogφ_int
  have hq_lt_top : ∀ᵐ α ∂μ, ENNReal.ofReal (q α) < ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hlhs : (∫ α, Real.log (φ α) ∂ℙ) = continuousPShannonEntropy μ p f x := by
    rw [integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal hq_lt_top
        (fun α ↦ Real.log (φ α)),
      continuousPShannonEntropy_eq_integral_negMulLog]
    refine integral_congr_ae (.of_forall fun α ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hq_nonneg α), smul_eq_mul, Real.log_inv, mul_neg, ← neg_mul,
      Real.negMulLog_def]
  have hrhs_eq : (∫ α, φ α ∂ℙ) = ∫ α, q α * φ α ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal hq_lt_top φ]
    refine integral_congr_ae (.of_forall fun α ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hq_nonneg α), smul_eq_mul]
  have hint1 : Integrable (fun α ↦ q α * φ α) μ := by
    refine Integrable.of_bound
      ((hq_meas.mul hφ_meas).aestronglyMeasurable) 1 (.of_forall fun α ↦ ?_)
    have hnn : 0 ≤ q α * φ α := mul_nonneg (hq_nonneg α) (inv_nonneg.mpr (hq_nonneg α))
    rw [Real.norm_of_nonneg hnn]
    rcases (hq_nonneg α).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp [φ, mul_inv_cancel₀ hpos.ne']
  have hrhs_le : (∫ α, φ α ∂ℙ) ≤ μ.real Set.univ := by
    rw [hrhs_eq]
    calc (∫ α, q α * φ α ∂μ)
        ≤ ∫ _, (1 : ℝ) ∂μ := by
          refine integral_mono hint1 (integrable_const (1 : ℝ)) fun α ↦ ?_
          rcases (hq_nonneg α).eq_or_lt with h0 | hpos
          · simp [← h0]
          · simp [φ, mul_inv_cancel₀ hpos.ne']
      _ = μ.real Set.univ := by simp
  have hrhs_pos : 0 < ∫ α, φ α ∂ℙ := by
    rw [hrhs_eq]
    have hge1 : (1 : ℝ) ≤ ∫ α, q α * φ α ∂μ := by
      calc (1 : ℝ) = ∫ α, q α ∂μ := hq_sum.symm
        _ ≤ ∫ α, q α * φ α ∂μ := by
            refine integral_mono hq_int hint1 fun α ↦ ?_
            rcases (hq_nonneg α).eq_or_lt with h0 | hpos
            · simp [← h0]
            · simp [φ, mul_inv_cancel₀ hpos.ne', hq_le_one α]
    linarith
  rw [hlhs] at hjensen
  exact hjensen.trans (Real.log_le_log hrhs_pos hrhs_le)

/-- For a `1`-bounded dual continuous Parseval $p$-frame (`∀ α, ‖τ α‖ ≤ 1`),
`dualContinuousPShannonEntropy` is nonnegative at every nonzero functional `f : StrongDual 𝕜 X`. -/
theorem IsDualContinuousParsevalPFrame.dualContinuousPShannonEntropy_nonneg {μ : Measure Ω}
    {p : ℝ} {τ : Ω → X} (hτ : IsDualContinuousParsevalPFrame 𝕜 μ p τ)
    (hτ1 : ∀ α : Ω, ‖τ α‖ ≤ 1) {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    0 ≤ dualContinuousPShannonEntropy μ p τ f := by
  rw [dualContinuousPShannonEntropy_eq_continuousPShannonEntropy_eval]
  refine hτ.isContinuousParsevalPFrame_eval.continuousPShannonEntropy_nonneg (fun α ↦ ?_) hf
  change ‖inclusionInDoubleDualLi 𝕜 (E := X) (τ α)‖ ≤ 1
  rw [LinearIsometry.norm_map]
  exact hτ1 α

/-- Continuous Jensen entropy upper bound for dual continuous Parseval $p$-frames: under
`[IsFiniteMeasure μ]` and `1`-boundedness (`∀ α, ‖τ α‖ ≤ 1`),
`dualContinuousPShannonEntropy μ p τ f ≤ Real.log (μ.real Set.univ)` for any nonzero `f`. -/
theorem IsDualContinuousParsevalPFrame.dualContinuousPShannonEntropy_le_log_measureReal
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℝ} {τ : Ω → X}
    (hτ : IsDualContinuousParsevalPFrame 𝕜 μ p τ) (hτ1 : ∀ α : Ω, ‖τ α‖ ≤ 1)
    {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    dualContinuousPShannonEntropy μ p τ f ≤ Real.log (μ.real Set.univ) := by
  rw [dualContinuousPShannonEntropy_eq_continuousPShannonEntropy_eval]
  refine hτ.isContinuousParsevalPFrame_eval.continuousPShannonEntropy_le_log_measureReal
    (fun α ↦ ?_) hf
  change ‖inclusionInDoubleDualLi 𝕜 (E := X) (τ α)‖ ≤ 1
  rw [LinearIsometry.norm_map]
  exact hτ1 α

/-- **Iterated 1D measure-product lower bound (extended-nonnegative)**: if `f` and `g` are
continuous Parseval $p$-frames on a nontrivial normed space `X` over arbitrary measure spaces
`(Ω, μ)` and `(Δ, ν)`, and `‖f α y * g β y‖ ≤ C` for all unit vectors `y : X` and all `α, β`,
then `((μ Set.univ * ν Set.univ)⁻¹) ^ (1 / p) ≤ ENNReal.ofReal C`. -/
theorem IsContinuousParsevalPFrame.mul_measure_inv_rpow_le_ennreal [Nontrivial X]
    {μ : Measure Ω} {ν : Measure Δ} {p : ℝ}
    {f : Ω → StrongDual 𝕜 X} {g : Δ → StrongDual 𝕜 X}
    (hf : IsContinuousParsevalPFrame μ p f) (hg : IsContinuousParsevalPFrame ν p g)
    {C : ℝ} (hC_nonneg : 0 ≤ C)
    (hbound : ∀ y : X, ‖y‖ = 1 → ∀ (α : Ω) (β : Δ), ‖f α y * g β y‖ ≤ C) :
    ((μ Set.univ * ν Set.univ)⁻¹) ^ (1 / p) ≤ ENNReal.ofReal C := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  set z : X := (‖x‖ : 𝕜)⁻¹ • x
  have hz_norm : ‖z‖ = 1 := norm_unitNormalize_eq_one hx
  have hf_int := hf.lintegral_ofReal_norm_div_rpow_eq_one hx
  have hg_int := hg.lintegral_ofReal_norm_div_rpow_eq_one hx
  have hC_pow_nonneg : 0 ≤ C ^ p := Real.rpow_nonneg hC_nonneg p
  have h1_le_mul :
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C ^ p) * (μ Set.univ * ν Set.univ) := by
    have hstep1 : ∀ α : Ω,
        ENNReal.ofReal (‖f α z‖ ^ p) ≤ ENNReal.ofReal (C ^ p) * ν Set.univ := by
      intro α
      have hsub :
          (∫⁻ β : Δ, ENNReal.ofReal (‖f α z‖ ^ p) * ENNReal.ofReal (‖g β z‖ ^ p) ∂ν) ≤
            ∫⁻ _ : Δ, ENNReal.ofReal (C ^ p) ∂ν := by
        refine lintegral_mono fun β ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) p)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← norm_mul]
        exact Real.rpow_le_rpow (norm_nonneg _) (hbound z hz_norm α β) hf.pos.le
      rw [lintegral_const_mul _ ((measurable_rpow_norm hg z).ennreal_ofReal), hg_int, mul_one,
        lintegral_const] at hsub
      exact hsub
    have hstep2 : (∫⁻ α : Ω, ENNReal.ofReal (‖f α z‖ ^ p) ∂μ) ≤
        ∫⁻ _ : Ω, ENNReal.ofReal (C ^ p) * ν Set.univ ∂μ :=
      lintegral_mono hstep1
    rw [hf_int, lintegral_const] at hstep2
    refine hstep2.trans_eq ?_
    ring
  have hinv_le : (μ Set.univ * ν Set.univ)⁻¹ ≤ ENNReal.ofReal (C ^ p) := by
    rcases eq_or_ne (μ Set.univ * ν Set.univ) ⊤ with htop | hne_top
    · simp [htop]
    · have hprod_ne0 : μ Set.univ * ν Set.univ ≠ 0 :=
        mul_ne_zero hf.measure_univ_pos.ne' hg.measure_univ_pos.ne'
      rw [mul_comm] at h1_le_mul
      exact (ENNReal.inv_le_iff_le_mul (fun _ ↦ hprod_ne0) (fun h ↦ absurd h hne_top)).mpr h1_le_mul
  have hrpow := ENNReal.rpow_le_rpow hinv_le (one_div_nonneg.mpr hf.pos.le)
  have hpow_eq : ENNReal.ofReal (C ^ p) ^ (1 / p) = ENNReal.ofReal C := by
    rw [ENNReal.ofReal_rpow_of_nonneg hC_pow_nonneg (one_div_nonneg.mpr hf.pos.le),
      ← Real.rpow_mul hC_nonneg, mul_one_div_cancel hf.pos.ne', Real.rpow_one]
  exact hrpow.trans_eq hpow_eq

/-- **Iterated 1D entropy lower bound (extended-nonnegative)**: if `f` and `g` are `1`-bounded
continuous Parseval $p$-frames on a nontrivial normed space `X` over arbitrary measure spaces
`(Ω, μ)` and `(Δ, ν)`, and `0 < C ≤ 1` satisfies `‖f α y * g β y‖ ≤ C` for all unit vectors
`y : X` and all `α, β`, then for every
`x ∈ continuousPFrameNonzeroSet f ∩ continuousPFrameNonzeroSet g`,
`ENNReal.ofReal (-p * Real.log C)` is at most
`continuousPShannonEntropyENNReal μ p f x + continuousPShannonEntropyENNReal ν p g x`
and `0 ≤ -p * Real.log C`. -/
theorem IsContinuousParsevalPFrame.neg_mul_log_le_add_entropy_ennreal [Nontrivial X]
    {μ : Measure Ω} {ν : Measure Δ} {p : ℝ}
    {f : Ω → StrongDual 𝕜 X} {g : Δ → StrongDual 𝕜 X}
    (hf : IsContinuousParsevalPFrame μ p f) (hg : IsContinuousParsevalPFrame ν p g)
    (hf1 : ∀ α : Ω, ‖f α‖ ≤ 1) (hg1 : ∀ β : Δ, ‖g β‖ ≤ 1)
    {C : ℝ} (hC_pos : 0 < C) (hC_le_one : C ≤ 1)
    (hbound : ∀ y : X, ‖y‖ = 1 → ∀ (α : Ω) (β : Δ), ‖f α y * g β y‖ ≤ C)
    {x : X} (hx : x ∈ continuousPFrameNonzeroSet f ∩ continuousPFrameNonzeroSet g) :
    ENNReal.ofReal (-p * Real.log C) ≤
      continuousPShannonEntropyENNReal μ p f x + continuousPShannonEntropyENNReal ν p g x ∧
    0 ≤ -p * Real.log C := by
  have hlogC_nonpos : Real.log C ≤ 0 := Real.log_nonpos hC_pos.le hC_le_one
  have htarget_nonneg : 0 ≤ -p * Real.log C := by
    rw [neg_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hf.pos.le hlogC_nonpos)
  refine ⟨?_, htarget_nonneg⟩
  rcases hx with ⟨hxf, hxg⟩
  have hΩ_ne : Nonempty Ω := hf.nonempty
  have hne : x ≠ 0 := ne_zero_of_mem_continuousPFrameNonzeroSet hxf
  set u : X := (‖x‖ : 𝕜)⁻¹ • x
  have hu_norm : ‖u‖ = 1 := norm_unitNormalize_eq_one hne
  let a : Ω → ℝ := fun α ↦ ‖f α u‖ ^ p
  let b : Δ → ℝ := fun β ↦ ‖g β u‖ ^ p
  have ha_pos : ∀ α, 0 < a α := fun α ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (by
    rw [map_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hne)) (hxf α))) p
  have hb_pos : ∀ β, 0 < b β := fun β ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (by
    rw [map_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hne)) (hxg β))) p
  have ha_le : ∀ α, a α ≤ 1 := fun α ↦ hf.norm_div_rpow_le_one hf1 hne α
  have hb_le : ∀ β, b β ≤ 1 := fun β ↦ hg.norm_div_rpow_le_one hg1 hne β
  have ha_int : (∫⁻ α, ENNReal.ofReal (a α) ∂μ) = 1 := hf.lintegral_ofReal_norm_div_rpow_eq_one hne
  have hb_int : (∫⁻ β, ENNReal.ofReal (b β) ∂ν) = 1 := hg.lintegral_ofReal_norm_div_rpow_eq_one hne
  have ha_meas : Measurable (fun α ↦ ENNReal.ofReal (a α)) :=
    (measurable_rpow_norm hf u).ennreal_ofReal
  have hb_meas : Measurable (fun β ↦ ENNReal.ofReal (b β)) :=
    (measurable_rpow_norm hg u).ennreal_ofReal
  have hS_a_meas : Measurable (fun α ↦ ENNReal.ofReal (Real.negMulLog (a α))) :=
    (measurable_negMulLog_rpow_norm hf u).ennreal_ofReal
  have hstep1 : ∀ β : Δ,
      ENNReal.ofReal (-p * Real.log C) ≤
        continuousPShannonEntropyENNReal μ p f x + ENNReal.ofReal (-Real.log (b β)) := by
    intro β
    have hlogb_nn : 0 ≤ -Real.log (b β) :=
      neg_nonneg.mpr (Real.log_nonpos (hb_pos β).le (hb_le β))
    have hpt : ∀ α : Ω,
        ENNReal.ofReal (a α) * ENNReal.ofReal (-p * Real.log C) ≤
          ENNReal.ofReal (Real.negMulLog (a α)) +
            ENNReal.ofReal (a α) * ENNReal.ofReal (-Real.log (b β)) := by
      intro α
      have hmul_le : a α * b β ≤ C ^ p := by
        dsimp only [a, b]
        rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← norm_mul]
        exact Real.rpow_le_rpow (norm_nonneg _) (hbound u hu_norm α β) hf.pos.le
      have hlog_le : Real.log (a α) + Real.log (b β) ≤ p * Real.log C := by
        rw [← Real.log_mul (ha_pos α).ne' (hb_pos β).ne', ← Real.log_rpow hC_pos p]
        exact Real.log_le_log (mul_pos (ha_pos α) (hb_pos β)) hmul_le
      have hreal :
          a α * (-p * Real.log C) ≤ Real.negMulLog (a α) + a α * (-Real.log (b β)) := by
        rw [Real.negMulLog_def]
        nlinarith [(ha_pos α).le]
      rw [← ENNReal.ofReal_mul (ha_pos α).le, ← ENNReal.ofReal_mul (ha_pos α).le,
        ← ENNReal.ofReal_add (Real.negMulLog_nonneg (ha_pos α).le (ha_le α))
          (mul_nonneg (ha_pos α).le hlogb_nn)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hlint := lintegral_mono (μ := μ) hpt
    rw [lintegral_mul_const _ ha_meas, ha_int, one_mul,
      lintegral_add_left hS_a_meas, lintegral_mul_const _ ha_meas, ha_int, one_mul] at hlint
    exact hlint
  have hstep2 :
      (∫⁻ β : Δ, ENNReal.ofReal (b β) * ENNReal.ofReal (-p * Real.log C) ∂ν) ≤
        ∫⁻ β : Δ, ENNReal.ofReal (b β) * continuousPShannonEntropyENNReal μ p f x +
          ENNReal.ofReal (Real.negMulLog (b β)) ∂ν := by
    refine lintegral_mono fun β ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hstep1 β) (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (b β))
    refine hmul.trans_eq ?_
    rw [mul_add, ← ENNReal.ofReal_mul (hb_pos β).le, mul_neg, ← neg_mul, Real.negMulLog_def]
  rw [lintegral_mul_const _ hb_meas, hb_int, one_mul,
    lintegral_add_left (hb_meas.mul_const _), lintegral_mul_const _ hb_meas, hb_int, one_mul]
    at hstep2
  exact hstep2

/-- **Iterated 1D measure-product lower bound (real-valued)**: for any measures `μ` and `ν` on a
nontrivial normed space `X`, `((μ.real Set.univ * ν.real Set.univ)⁻¹) ^ (1 / p) ≤ C`. -/
theorem IsContinuousParsevalPFrame.mul_measureReal_inv_rpow_le [Nontrivial X]
    {μ : Measure Ω} {ν : Measure Δ} {p : ℝ}
    {f : Ω → StrongDual 𝕜 X} {g : Δ → StrongDual 𝕜 X}
    (hf : IsContinuousParsevalPFrame μ p f) (hg : IsContinuousParsevalPFrame ν p g)
    {C : ℝ} (hC_nonneg : 0 ≤ C)
    (hbound : ∀ y : X, ‖y‖ = 1 → ∀ (α : Ω) (β : Δ), ‖f α y * g β y‖ ≤ C) :
    ((μ.real Set.univ * ν.real Set.univ)⁻¹) ^ (1 / p) ≤ C := by
  have henn := hf.mul_measure_inv_rpow_le_ennreal hg hC_nonneg hbound
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
  rw [ENNReal.toReal_ofReal hC_nonneg, ← ENNReal.toReal_rpow, ENNReal.toReal_inv,
    ENNReal.toReal_mul] at htoReal
  exact htoReal

/-- **Iterated 1D entropy lower bound (finite measures, real-valued)**: under
`[IsFiniteMeasure μ]` and `[IsFiniteMeasure ν]` on a nontrivial normed space `X`, if `f` and
`g` are `1`-bounded continuous Parseval $p$-frames and `0 < C ≤ 1` satisfies
`‖f α y * g β y‖ ≤ C` for all unit vectors `y : X` and all `α, β`, then for every
`x ∈ continuousPFrameNonzeroSet f ∩ continuousPFrameNonzeroSet g`,
`continuousPShannonEntropy μ p f x + continuousPShannonEntropy ν p g x ≥ -p * Real.log C` and
`-p * Real.log C ≥ 0`. -/
theorem IsContinuousParsevalPFrame.neg_mul_log_le_add_entropy [Nontrivial X]
    {μ : Measure Ω} {ν : Measure Δ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p : ℝ}
    {f : Ω → StrongDual 𝕜 X} {g : Δ → StrongDual 𝕜 X}
    (hf : IsContinuousParsevalPFrame μ p f) (hg : IsContinuousParsevalPFrame ν p g)
    (hf1 : ∀ α : Ω, ‖f α‖ ≤ 1) (hg1 : ∀ β : Δ, ‖g β‖ ≤ 1)
    {C : ℝ} (hC_pos : 0 < C) (hC_le_one : C ≤ 1)
    (hbound : ∀ y : X, ‖y‖ = 1 → ∀ (α : Ω) (β : Δ), ‖f α y * g β y‖ ≤ C)
    {x : X} (hx : x ∈ continuousPFrameNonzeroSet f ∩ continuousPFrameNonzeroSet g) :
    continuousPShannonEntropy μ p f x + continuousPShannonEntropy ν p g x ≥ -p * Real.log C ∧
    -p * Real.log C ≥ 0 := by
  have hΩ_ne : Nonempty Ω := hf.nonempty
  have hne : x ≠ 0 := ne_zero_of_mem_continuousPFrameNonzeroSet hx.1
  obtain ⟨henn, hnn⟩ :=
    hf.neg_mul_log_le_add_entropy_ennreal hg hf1 hg1 hC_pos hC_le_one hbound hx
  refine ⟨?_, hnn⟩
  have hS1_nn := hf.continuousPShannonEntropy_nonneg hf1 hne
  have hS2_nn := hg.continuousPShannonEntropy_nonneg hg1 hne
  rw [← hf.ofReal_continuousPShannonEntropy hf1 hne,
    ← hg.ofReal_continuousPShannonEntropy hg1 hne,
    ← ENNReal.ofReal_add hS1_nn hS2_nn] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hS1_nn hS2_nn)).mp henn

end ContinuousEntropyBounds

/-! ### Hilbert-space continuous Parseval frame bridges and Continuous Kraus Conjecture -/

section HilbertContinuousBridge

variable {𝕜 H Ω Δ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω] [MeasurableSpace Δ]

/-- A vector family `τ : Ω → H` defines a continuous Parseval $2$-frame `α ↦ innerSL 𝕜 (τ α)` if
and only if `α ↦ ⟪h, τ α⟫_𝕜` is measurable for every `h : H` and
`‖h‖ ^ 2 = ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ` for every `h : H`. -/
theorem isContinuousParsevalPFrame_innerSL_iff {μ : Measure Ω} {τ : Ω → H} :
    IsContinuousParsevalPFrame μ (2 : ℝ) (fun α ↦ innerSL 𝕜 (τ α)) ↔
      (∀ h : H, Measurable (fun α ↦ ⟪h, τ α⟫_𝕜)) ∧
        ∀ h : H, ‖h‖ ^ 2 = ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ := by
  rw [isContinuousParsevalPFrame_iff]
  have h2 : (1 : ℝ) ≤ 2 := by norm_num
  simp only [h2, true_and, innerSL_apply_apply, Real.rpow_two]
  refine and_congr ?_ ?_
  · refine forall_congr' fun h ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · have hconj : (fun α ↦ ⟪h, τ α⟫_𝕜) = fun α ↦ starRingEnd 𝕜 ⟪τ α, h⟫_𝕜 := by
        ext α; exact (inner_conj_symm h (τ α)).symm
      rw [hconj]
      exact (RCLike.continuous_conj.measurable).comp hm
    · have hconj : (fun α ↦ ⟪τ α, h⟫_𝕜) = fun α ↦ starRingEnd 𝕜 ⟪h, τ α⟫_𝕜 := by
        ext α; exact (inner_conj_symm (τ α) h).symm
      rw [hconj]
      exact (RCLike.continuous_conj.measurable).comp hm
  · refine forall_congr' fun h ↦ ?_
    simp_rw [norm_inner_symm h]

/-- Every continuous Parseval $2$-frame `α ↦ innerSL 𝕜 (τ α)` yields an
`InnerProductSpace.IsParsevalContinuousFrame 𝕜 μ τ`. -/
theorem IsContinuousParsevalPFrame.isParsevalContinuousFrame {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousParsevalPFrame μ (2 : ℝ) (fun α ↦ innerSL 𝕜 (τ α))) :
    InnerProductSpace.IsParsevalContinuousFrame 𝕜 μ τ := by
  rw [InnerProductSpace.isParsevalContinuousFrame_iff,
    InnerProductSpace.isContinuousFrameWithBounds_iff]
  refine ⟨zero_lt_one, le_rfl, fun h ↦ ?_⟩
  have hint : Integrable (fun α ↦ ‖⟪τ α, h⟫_𝕜‖ ^ 2) μ := by
    simpa only [innerSL_apply_apply, Real.rpow_two] using hτ.integrable h
  have heq : (∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ) = ‖h‖ ^ 2 := by
    simpa only [innerSL_apply_apply, Real.rpow_two] using (hτ.norm_rpow_eq_integral h).symm
  rw [one_mul]
  exact ⟨hint, heq.ge, heq.le⟩

/-- Conversely, an `InnerProductSpace.IsParsevalContinuousFrame 𝕜 μ τ` with measurable coordinate
functions `α ↦ ⟪h, τ α⟫_𝕜` defines a continuous Parseval $2$-frame `α ↦ innerSL 𝕜 (τ α)`. -/
theorem isContinuousParsevalPFrame_of_isParsevalContinuousFrame
    {μ : Measure Ω} {τ : Ω → H} (hτ : InnerProductSpace.IsParsevalContinuousFrame 𝕜 μ τ)
    (hmeas : ∀ h : H, Measurable (fun α ↦ ⟪h, τ α⟫_𝕜)) :
    IsContinuousParsevalPFrame μ (2 : ℝ) (fun α ↦ innerSL 𝕜 (τ α)) := by
  rw [isContinuousParsevalPFrame_innerSL_iff]
  refine ⟨hmeas, fun h ↦ ?_⟩
  rw [InnerProductSpace.isParsevalContinuousFrame_iff,
    InnerProductSpace.isContinuousFrameWithBounds_iff] at hτ
  obtain ⟨_, _, hbound⟩ := hτ
  obtain ⟨_, hlo, hhi⟩ := hbound h
  have heq : (∫ α, ‖⟪τ α, h⟫_𝕜‖ ^ 2 ∂μ) = ‖h‖ ^ 2 := by linarith
  simp_rw [norm_inner_symm h]
  exact heq.symm

/-- Polarization identity for continuous Parseval frames: if `⟪τ α, y⟫_𝕜 = 0` for all `α`, then
`y = 0` (via `‖y‖ ^ 2 = ∫ α, ‖⟪τ α, y⟫_𝕜‖ ^ 2 ∂μ = 0`), and more generally two continuous Parseval
frames `τ : Ω → H` and `ω : Δ → H` on a nontrivial inner product space `H` cannot be mutually
orthogonal everywhere: there exist `α : Ω` and `β : Δ` with `⟪τ α, ω β⟫_𝕜 ≠ 0`. -/
theorem exists_inner_ne_zero_of_isContinuousParsevalPFrame [Nontrivial H]
    {μ : Measure Ω} {ν : Measure Δ} {τ : Ω → H} {ω : Δ → H}
    (hτ : IsContinuousParsevalPFrame μ (2 : ℝ) (fun α ↦ innerSL 𝕜 (τ α)))
    (hω : IsContinuousParsevalPFrame ν (2 : ℝ) (fun β ↦ innerSL 𝕜 (ω β))) :
    ∃ (α : Ω) (β : Δ), ⟪τ α, ω β⟫_𝕜 ≠ 0 := by
  by_contra horth
  push Not at horth
  have hω_zero : ∀ β : Δ, ω β = 0 := by
    intro β
    have hnorm : ‖ω β‖ ^ 2 = 0 := by
      have hid := hτ.norm_rpow_eq_integral (ω β)
      simp only [innerSL_apply_apply, Real.rpow_two] at hid
      have h0 : (fun α ↦ ‖⟪τ α, ω β⟫_𝕜‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext α; simp [horth α β]
      rw [hid, h0, integral_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hnorm_u : ‖u‖ ^ 2 = 0 := by
    have hid := hω.norm_rpow_eq_integral u
    simp only [innerSL_apply_apply, Real.rpow_two] at hid
    have h0 : (fun β ↦ ‖⟪ω β, u⟫_𝕜‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext β; simp [hω_zero β]
    rw [hid, h0, integral_zero]
  exact hu (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_u))

end HilbertContinuousBridge

section ContinuousKrausConjectureSection

/-- Fixed-space formulation of the **Continuous Kraus Conjecture** (Krishna 2023, extending
Kraus 1987, Maassen--Uffink 1988, and Ricaud--Torrésani 2013): for any two `1`-bounded continuous
Parseval frames `{τ_α}_{α ∈ Ω}` and `{ω_β}_{β ∈ Δ}` in a Hilbert space `H` over `𝕜`
and any `h ∈ H_τ ∩ H_ω`,
`S_τ(h) + S_ω(h) ≥ -2 * log (sup_{α, β} |⟪τ α, ω β⟫_𝕜|) ≥ 0`. -/
def ContinuousKrausConjectureFor (𝕜 H Ω Δ : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace Ω] [MeasurableSpace Δ]
    (μ : Measure Ω) (ν : Measure Δ) : Prop :=
  ∀ (τ : Ω → H) (ω : Δ → H),
    IsContinuousParsevalPFrame μ (2 : ℝ) (fun α ↦ innerSL 𝕜 (τ α)) →
    IsContinuousParsevalPFrame ν (2 : ℝ) (fun β ↦ innerSL 𝕜 (ω β)) →
    (∀ α : Ω, ‖τ α‖ ≤ 1) →
    (∀ β : Δ, ‖ω β‖ ≤ 1) →
    ∀ h : H,
      h ∈ continuousPFrameNonzeroSet (fun α ↦ innerSL 𝕜 (τ α)) →
      h ∈ continuousPFrameNonzeroSet (fun β ↦ innerSL 𝕜 (ω β)) →
        ENNReal.ofReal (-2 * Real.log (sSup {r : ℝ | ∃ α β, r = ‖⟪τ α, ω β⟫_𝕜‖})) ≤
          continuousPShannonEntropyENNReal μ (2 : ℝ) (fun α ↦ innerSL 𝕜 (τ α)) h +
          continuousPShannonEntropyENNReal ν (2 : ℝ) (fun β ↦ innerSL 𝕜 (ω β)) h ∧
        0 ≤ -2 * Real.log (sSup {r : ℝ | ∃ α β, r = ‖⟪τ α, ω β⟫_𝕜‖})

/-- Definitional unfolding of `ContinuousKrausConjectureFor`. -/
lemma continuousKrausConjectureFor_def (𝕜 H Ω Δ : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace Ω] [MeasurableSpace Δ]
    (μ : Measure Ω) (ν : Measure Δ) :
    ContinuousKrausConjectureFor 𝕜 H Ω Δ μ ν =
      (∀ (τ : Ω → H) (ω : Δ → H),
        IsContinuousParsevalPFrame μ (2 : ℝ) (fun α ↦ innerSL 𝕜 (τ α)) →
        IsContinuousParsevalPFrame ν (2 : ℝ) (fun β ↦ innerSL 𝕜 (ω β)) →
        (∀ α : Ω, ‖τ α‖ ≤ 1) →
        (∀ β : Δ, ‖ω β‖ ≤ 1) →
        ∀ h : H,
          h ∈ continuousPFrameNonzeroSet (fun α ↦ innerSL 𝕜 (τ α)) →
          h ∈ continuousPFrameNonzeroSet (fun β ↦ innerSL 𝕜 (ω β)) →
            ENNReal.ofReal (-2 * Real.log (sSup {r : ℝ | ∃ α β, r = ‖⟪τ α, ω β⟫_𝕜‖})) ≤
              continuousPShannonEntropyENNReal μ (2 : ℝ) (fun α ↦ innerSL 𝕜 (τ α)) h +
              continuousPShannonEntropyENNReal ν (2 : ℝ) (fun β ↦ innerSL 𝕜 (ω β)) h ∧
            0 ≤ -2 * Real.log (sSup {r : ℝ | ∃ α β, r = ‖⟪τ α, ω β⟫_𝕜‖})) := by
  rw [ContinuousKrausConjectureFor]

/-- Characterization of `ContinuousKrausConjectureFor`. -/
lemma continuousKrausConjectureFor_iff (𝕜 H Ω Δ : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace Ω] [MeasurableSpace Δ]
    (μ : Measure Ω) (ν : Measure Δ) :
    ContinuousKrausConjectureFor 𝕜 H Ω Δ μ ν ↔
      ∀ (τ : Ω → H) (ω : Δ → H),
        IsContinuousParsevalPFrame μ (2 : ℝ) (fun α ↦ innerSL 𝕜 (τ α)) →
        IsContinuousParsevalPFrame ν (2 : ℝ) (fun β ↦ innerSL 𝕜 (ω β)) →
        (∀ α : Ω, ‖τ α‖ ≤ 1) →
        (∀ β : Δ, ‖ω β‖ ≤ 1) →
        ∀ h : H,
          h ∈ continuousPFrameNonzeroSet (fun α ↦ innerSL 𝕜 (τ α)) →
          h ∈ continuousPFrameNonzeroSet (fun β ↦ innerSL 𝕜 (ω β)) →
            ENNReal.ofReal (-2 * Real.log (sSup {r : ℝ | ∃ α β, r = ‖⟪τ α, ω β⟫_𝕜‖})) ≤
              continuousPShannonEntropyENNReal μ (2 : ℝ) (fun α ↦ innerSL 𝕜 (τ α)) h +
              continuousPShannonEntropyENNReal ν (2 : ℝ) (fun β ↦ innerSL 𝕜 (ω β)) h ∧
            0 ≤ -2 * Real.log (sSup {r : ℝ | ∃ α β, r = ‖⟪τ α, ω β⟫_𝕜‖}) := by
  rw [continuousKrausConjectureFor_def]

universe u v w z in
/-- **Continuous Kraus Conjecture** (open conjecture, Krishna 2023): `ContinuousKrausConjectureFor`
holds for every `RCLike` field `𝕜`, inner product space `H`, and measure spaces `(Ω, μ)`
and `(Δ, ν)`. -/
def ContinuousKrausConjecture : Prop :=
  ∀ {𝕜 : Type u} {H : Type v} {Ω : Type w} {Δ : Type z}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Ω] [MeasurableSpace Δ] (μ : Measure Ω) (ν : Measure Δ),
    ContinuousKrausConjectureFor 𝕜 H Ω Δ μ ν

universe u v w z in
/-- Definitional unfolding of `ContinuousKrausConjecture`. -/
lemma continuousKrausConjecture_def :
    ContinuousKrausConjecture.{u, v, w, z} =
      (∀ {𝕜 : Type u} {H : Type v} {Ω : Type w} {Δ : Type z}
        [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        [MeasurableSpace Ω] [MeasurableSpace Δ] (μ : Measure Ω) (ν : Measure Δ),
        ContinuousKrausConjectureFor 𝕜 H Ω Δ μ ν) := by
  rw [ContinuousKrausConjecture]

universe u v w z in
/-- Characterization of `ContinuousKrausConjecture`. -/
lemma continuousKrausConjecture_iff :
    ContinuousKrausConjecture.{u, v, w, z} ↔
      ∀ {𝕜 : Type u} {H : Type v} {Ω : Type w} {Δ : Type z}
        [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        [MeasurableSpace Ω] [MeasurableSpace Δ] (μ : Measure Ω) (ν : Measure Δ),
        ContinuousKrausConjectureFor 𝕜 H Ω Δ μ ν := by
  rw [continuousKrausConjecture_def]

end ContinuousKrausConjectureSection

section ContinuousKrausSpecialCases

variable {𝕜 H Ω Δ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω] [MeasurableSpace Δ]

/-- **Unconditional special case of the Continuous Kraus Inequality (unit overlap)**: whenever
`sSup {r : ℝ | ∃ α β, r = ‖⟪τ α, ω β⟫_𝕜‖} = 1`, the continuous Kraus entropy lower bound holds
unconditionally. -/
theorem continuousKrausInequality_of_sup_eq_one
    {μ : Measure Ω} {ν : Measure Δ} {τ : Ω → H} {ω : Δ → H}
    (hsup : sSup {r : ℝ | ∃ α β, r = ‖⟪τ α, ω β⟫_𝕜‖} = 1) (h : H) :
    ENNReal.ofReal (-2 * Real.log (sSup {r : ℝ | ∃ α β, r = ‖⟪τ α, ω β⟫_𝕜‖})) ≤
      continuousPShannonEntropyENNReal μ (2 : ℝ) (fun α ↦ innerSL 𝕜 (τ α)) h +
      continuousPShannonEntropyENNReal ν (2 : ℝ) (fun β ↦ innerSL 𝕜 (ω β)) h ∧
    0 ≤ -2 * Real.log (sSup {r : ℝ | ∃ α β, r = ‖⟪τ α, ω β⟫_𝕜‖}) := by
  simp [hsup]

/-- **Unconditional special case of the Continuous Kraus Conjecture (`finrank = 1`)**: in any
`1`-dimensional Hilbert space `H`, `ContinuousKrausConjectureFor 𝕜 H Ω Δ μ ν` holds unconditionally
over arbitrary measure spaces `(Ω, μ)` and `(Δ, ν)`. -/
theorem continuousKrausConjectureFor_of_finrank_eq_one
    (hdim : Module.finrank 𝕜 H = 1) (μ : Measure Ω) (ν : Measure Δ) :
    ContinuousKrausConjectureFor 𝕜 H Ω Δ μ ν := by
  have : Nontrivial H := Module.nontrivial_of_finrank_pos (hdim ▸ zero_lt_one)
  rw [continuousKrausConjectureFor_iff]
  intro τ ω hτ hω hτ1 hω1 h hτh hωh
  obtain ⟨v, hv0, hv_span⟩ := finrank_eq_one_iff'.mp hdim
  set e : H := (‖v‖ : 𝕜)⁻¹ • v
  have he_norm : ‖e‖ = 1 := norm_unitNormalize_eq_one hv0
  have he_span : ∀ w : H, ∃ c : 𝕜, c • e = w := by
    intro w
    obtain ⟨c, rfl⟩ := hv_span w
    refine ⟨c * (‖v‖ : 𝕜), ?_⟩
    have hnv : (‖v‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv0
    dsimp only [e]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnv, mul_one]
  have hunit_mul_norm : ∀ u w : H, ‖u‖ = 1 → ‖⟪u, w⟫_𝕜‖ = ‖w‖ := by
    intro u w hu
    obtain ⟨c, rfl⟩ := he_span u
    obtain ⟨d, rfl⟩ := he_span w
    rw [norm_smul, he_norm, mul_one] at hu
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he_norm, RCLike.ofReal_one,
      one_pow, mul_one, norm_mul, RCLike.norm_conj, hu, one_mul, norm_smul, he_norm, mul_one]
  have hinner_eq : ∀ (α : Ω) (β : Δ), ‖⟪τ α, ω β⟫_𝕜‖ = ‖τ α‖ * ‖ω β‖ := by
    intro α β
    obtain ⟨c, hc⟩ := he_span (τ α)
    obtain ⟨d, hd⟩ := he_span (ω β)
    rw [← hc, ← hd]
    simp only [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he_norm,
      RCLike.ofReal_one, one_pow, mul_one, norm_mul, RCLike.norm_conj, norm_smul, norm_one,
      mul_comm]
  let S : Set ℝ := {r : ℝ | ∃ α β, r = ‖⟪τ α, ω β⟫_𝕜‖}
  have hS_ne : S.Nonempty := by
    obtain ⟨α⟩ := hτ.nonempty
    obtain ⟨β⟩ := hω.nonempty
    exact ⟨‖⟪τ α, ω β⟫_𝕜‖, α, β, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro r ⟨α, β, rfl⟩
    exact (norm_inner_le_norm (τ α) (ω β)).trans
      ((mul_le_mul_of_nonneg_right (hτ1 α) (norm_nonneg _)).trans (by simpa using hω1 β))
  have hM_pos : 0 < sSup S := by
    obtain ⟨α₀, β₀, hne0⟩ := exists_inner_ne_zero_of_isContinuousParsevalPFrame hτ hω
    exact (norm_pos_iff.mpr hne0).trans_le (le_csSup hS_bdd ⟨α₀, β₀, rfl⟩)
  have hM_le_one : sSup S ≤ 1 := by
    refine csSup_le hS_ne fun r ⟨α, β, hr⟩ ↦ ?_
    rw [hr]
    exact (norm_inner_le_norm (τ α) (ω β)).trans
      ((mul_le_mul_of_nonneg_right (hτ1 α) (norm_nonneg _)).trans (by simpa using hω1 β))
  have hbound : ∀ y : H, ‖y‖ = 1 → ∀ (α : Ω) (β : Δ),
      ‖innerSL 𝕜 (τ α) y * innerSL 𝕜 (ω β) y‖ ≤ sSup S := by
    intro y hy α β
    rw [innerSL_apply_apply, innerSL_apply_apply, norm_mul, norm_inner_symm (τ α) y,
      norm_inner_symm (ω β) y, hunit_mul_norm y (τ α) hy, hunit_mul_norm y (ω β) hy,
      ← hinner_eq α β]
    exact le_csSup hS_bdd ⟨α, β, rfl⟩
  have hf1 : ∀ α : Ω, ‖innerSL 𝕜 (τ α)‖ ≤ 1 := fun α ↦ by
    rw [innerSL_apply_norm]; exact hτ1 α
  have hg1 : ∀ β : Δ, ‖innerSL 𝕜 (ω β)‖ ≤ 1 := fun β ↦ by
    rw [innerSL_apply_norm]; exact hω1 β
  have hx_mem : h ∈ continuousPFrameNonzeroSet (fun α ↦ innerSL 𝕜 (τ α)) ∩
      continuousPFrameNonzeroSet (fun β ↦ innerSL 𝕜 (ω β)) := ⟨hτh, hωh⟩
  simpa using hτ.neg_mul_log_le_add_entropy_ennreal hω hf1 hg1 hM_pos hM_le_one hbound hx_mem

end ContinuousKrausSpecialCases

/-! ### Continuous and discrete non-vacuity witnesses -/

section ContinuousWitnesses

private lemma integral_cos_four_pi_Icc :
    (∫ x in Set.Icc (0 : ℝ) 1, Real.cos (4 * Real.pi * x)) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_mul_left Real.cos (by positivity : (4 * Real.pi : ℝ) ≠ 0)
    (a := (0 : ℝ)) (b := 1)
  have hsin : Real.sin (4 * Real.pi) = 0 := by
    simpa [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring] using
      Real.sin_nat_mul_pi 4
  simp only [mul_zero, mul_one, integral_cos, hsin, Real.sin_zero, sub_zero,
    smul_eq_mul, mul_zero] at h
  exact h

private lemma integral_sin_four_pi_Icc :
    (∫ x in Set.Icc (0 : ℝ) 1, Real.sin (4 * Real.pi * x)) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_mul_left Real.sin (by positivity : (4 * Real.pi : ℝ) ≠ 0)
    (a := (0 : ℝ)) (b := 1)
  have hcos : Real.cos (4 * Real.pi) = 1 := by
    rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring]
    exact Real.cos_nat_mul_two_pi 2
  simp only [mul_zero, mul_one, integral_sin, hcos, Real.cos_zero, sub_self,
    smul_eq_mul, mul_zero] at h
  exact h

/-- Continuous complex Fourier-type vector family on `EuclideanSpace ℂ (Fin 2)` over `ℝ`,
`τ α = (1 / √2) • (exp (2πiα) • e₀ + exp (-2πiα) • e₁)`. -/
def continuousFourierFrameTwo (α : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) • EuclideanSpace.basisFun (Fin 2) ℂ 0 +
     Complex.exp ((-(2 * Real.pi * α) : ℝ) * Complex.I) • EuclideanSpace.basisFun (Fin 2) ℂ 1)

/-- Definitional unfolding of `continuousFourierFrameTwo`. -/
lemma continuousFourierFrameTwo_def (α : ℝ) :
    continuousFourierFrameTwo α =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) • EuclideanSpace.basisFun (Fin 2) ℂ 0 +
         Complex.exp ((-(2 * Real.pi * α) : ℝ) * Complex.I) •
           EuclideanSpace.basisFun (Fin 2) ℂ 1) := by
  rw [continuousFourierFrameTwo]

/-- Evaluation of `innerSL ℂ (continuousFourierFrameTwo α)` at `h : EuclideanSpace ℂ (Fin 2)`. -/
@[simp, grind =]
lemma inner_continuousFourierFrameTwo (α : ℝ) (h : EuclideanSpace ℂ (Fin 2)) :
    ⟪continuousFourierFrameTwo α, h⟫_ℂ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (Complex.exp ((-(2 * Real.pi * α) : ℝ) * Complex.I) * h 0 +
         Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) * h 1) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hconj1 : starRingEnd ℂ (Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I)) =
      Complex.exp ((-(2 * Real.pi * α) : ℝ) * Complex.I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hconj2 : starRingEnd ℂ (Complex.exp ((-(2 * Real.pi * α) : ℝ) * Complex.I)) =
      Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [continuousFourierFrameTwo_def, inner_smul_left, inner_add_left, inner_smul_left,
    inner_smul_left, Complex.conj_ofReal, hconj1, hconj2]
  have hb0 : ⟪b 0, h⟫_ℂ = h 0 := EuclideanSpace.basisFun_inner (Fin 2) ℂ h 0
  have hb1 : ⟪b 1, h⟫_ℂ = h 1 := EuclideanSpace.basisFun_inner (Fin 2) ℂ h 1
  rw [hb0, hb1]

/-- Every vector `continuousFourierFrameTwo α` has norm `1`. -/
theorem norm_continuousFourierFrameTwo (α : ℝ) : ‖continuousFourierFrameTwo α‖ = 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have horth : Orthonormal ℂ b := b.orthonormal
  have hnorm_sq : ‖continuousFourierFrameTwo α‖ ^ 2 = 1 := by
    rw [continuousFourierFrameTwo_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by norm_num)]
    have hsum_sq :
        ‖Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) • b 0 +
          Complex.exp ((-(2 * Real.pi * α) : ℝ) * Complex.I) • b 1‖ ^ 2 = 2 := by
      have h01 : ⟪Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) • b 0,
          Complex.exp ((-(2 * Real.pi * α) : ℝ) * Complex.I) • b 1⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, horth.2 (by decide : (0 : Fin 2) ≠ 1),
          mul_zero, mul_zero]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h01]
      simp_rw [← sq]
      rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        horth.1 0, horth.1 1]
      norm_num
    rw [hsum_sq]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnorm_sq)

/-- Over `(ℝ, 2 • volume.restrict (Icc 0 1))`, `continuousFourierFrameTwo` is a `1`-bounded
continuous Parseval frame on `EuclideanSpace ℂ (Fin 2)` with nonempty nonvanishing locus. -/
theorem isContinuousParsevalPFrame_continuousFourierFrameTwo :
    let μ : Measure ℝ := (2 : ℝ≥0∞) • (MeasureTheory.volume : Measure ℝ).restrict (Set.Icc 0 1)
    let f : ℝ → StrongDual ℂ (EuclideanSpace ℂ (Fin 2)) :=
      fun α ↦ innerSL ℂ (continuousFourierFrameTwo α)
    IsContinuousParsevalPFrame μ (2 : ℝ) f ∧
      (∀ α : ℝ, ‖f α‖ ≤ 1) ∧
      ((2 : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ 0 +
        EuclideanSpace.basisFun (Fin 2) ℂ 1) ∈ continuousPFrameNonzeroSet f := by
  intro μ f
  have hcont_inner : ∀ h : EuclideanSpace ℂ (Fin 2),
      Continuous (fun α : ℝ ↦ ⟪continuousFourierFrameTwo α, h⟫_ℂ) := by
    intro h
    simp_rw [inner_continuousFourierFrameTwo]
    fun_prop
  refine ⟨?_, fun α ↦ ?_, fun α ↦ ?_⟩
  · rw [isContinuousParsevalPFrame_iff]
    refine ⟨by norm_num, fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa only [f, innerSL_apply_apply] using (hcont_inner h).measurable
    · simp only [f, innerSL_apply_apply, Real.rpow_two]
      rw [integral_smul_measure, ENNReal.toReal_ofNat]
      let z₀ : ℂ := h 0
      let z₁ : ℂ := h 1
      let w : ℂ := starRingEnd ℂ z₀ * z₁
      have hintegrand : ∀ α : ℝ, ‖⟪continuousFourierFrameTwo α, h⟫_ℂ‖ ^ 2 =
          (1 / 2 : ℝ) * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) +
            (w.re * Real.cos (4 * Real.pi * α) - w.im * Real.sin (4 * Real.pi * α)) := by
        intro α
        rw [inner_continuousFourierFrameTwo, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), mul_pow, one_div, inv_pow,
          Real.sq_sqrt (by norm_num)]
        set θ : ℝ := 2 * Real.pi * α
        set u₀ : ℂ := Complex.exp (((-θ : ℝ)) * Complex.I) * z₀
        set u₁ : ℂ := Complex.exp ((θ : ℝ) * Complex.I) * z₁
        have hu₀ : ‖u₀‖ = ‖z₀‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hu₁ : ‖u₁‖ = ‖z₁‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hexp : starRingEnd ℂ (Complex.exp (((-θ : ℝ)) * Complex.I)) *
            Complex.exp ((θ : ℝ) * Complex.I) =
            Complex.exp (((4 * Real.pi * α : ℝ)) * Complex.I) := by
          rw [← Complex.exp_conj, ← Complex.exp_add]
          congr 1
          simp only [θ, map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast
          ring
        have hprod : ⟪u₀, u₁⟫_ℂ = w * Complex.exp (((4 * Real.pi * α : ℝ)) * Complex.I) := by
          rw [RCLike.inner_apply]
          simp only [u₀, u₁, w, map_mul]
          calc (Complex.exp ((θ : ℝ) * Complex.I) * z₁) *
                (starRingEnd ℂ (Complex.exp (((-θ : ℝ)) * Complex.I)) * starRingEnd ℂ z₀)
              = (starRingEnd ℂ z₀ * z₁) *
                  (starRingEnd ℂ (Complex.exp (((-θ : ℝ)) * Complex.I)) *
                    Complex.exp ((θ : ℝ) * Complex.I)) := by ring
            _ = (starRingEnd ℂ z₀ * z₁) *
                  Complex.exp (((4 * Real.pi * α : ℝ)) * Complex.I) := by rw [hexp]
        have hcross : RCLike.re ⟪u₀, u₁⟫_ℂ =
            w.re * Real.cos (4 * Real.pi * α) - w.im * Real.sin (4 * Real.pi * α) := by
          change (⟪u₀, u₁⟫_ℂ).re = _
          rw [hprod, Complex.exp_ofReal_mul_I]
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        have hadd_sq := norm_add_sq (𝕜 := ℂ) u₀ u₁
        rw [hu₀, hu₁, hcross] at hadd_sq
        rw [hadd_sq]
        ring
      simp_rw [hintegrand]
      set ν0 : Measure ℝ := (MeasureTheory.volume : Measure ℝ).restrict (Set.Icc 0 1)
      have hfin0 : IsFiniteMeasure ν0 :=
        ⟨by simp [ν0]⟩
      have hint1 : Integrable (fun _ : ℝ ↦ (1 / 2 : ℝ) * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2)) ν0 :=
        integrable_const _
      have hint_cos : Integrable (fun α : ℝ ↦ w.re * Real.cos (4 * Real.pi * α)) ν0 :=
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
          |>.continuousOn.integrableOn_Icc
      have hint_sin : Integrable (fun α : ℝ ↦ w.im * Real.sin (4 * Real.pi * α)) ν0 :=
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
          |>.continuousOn.integrableOn_Icc
      have hint_sub : Integrable
          (fun α : ℝ ↦ w.re * Real.cos (4 * Real.pi * α) - w.im * Real.sin (4 * Real.pi * α))
          ν0 := hint_cos.sub hint_sin
      have hint_cos_sub :
          (∫ α : ℝ, w.re * Real.cos (4 * Real.pi * α) - w.im * Real.sin (4 * Real.pi * α) ∂ν0) =
            (∫ α : ℝ, w.re * Real.cos (4 * Real.pi * α) ∂ν0) -
              ∫ α : ℝ, w.im * Real.sin (4 * Real.pi * α) ∂ν0 :=
        integral_sub hint_cos hint_sin
      rw [integral_add hint1 hint_sub, hint_cos_sub,
        integral_const_mul w.re, integral_const_mul w.im,
        integral_cos_four_pi_Icc, integral_sin_four_pi_Icc, mul_zero, mul_zero, sub_zero,
        add_zero, integral_const, Measure.real_def]
      dsimp only [ν0]
      rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one,
        one_smul]
      have hnorm_h : ‖h‖ ^ 2 = ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, z₀, z₁]
      rw [hnorm_h]
      ring
  · rw [innerSL_apply_norm, norm_continuousFourierFrameTwo]
  · simp only [f, innerSL_apply_apply]
    rw [inner_continuousFourierFrameTwo]
    set h₀ : EuclideanSpace ℂ (Fin 2) :=
      (2 : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ 0 + EuclideanSpace.basisFun (Fin 2) ℂ 1
    have hh₀0 : h₀ 0 = 2 := by simp [h₀]
    have hh₀1 : h₀ 1 = 1 := by simp [h₀]
    rw [hh₀0, hh₀1]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) ?_
    intro hsum
    have hu_eq : Complex.exp ((-(2 * Real.pi * α) : ℝ) * Complex.I) * 2 =
        -(Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) * 1) :=
      eq_neg_of_add_eq_zero_left hsum
    have hnorm := congr_arg norm hu_eq
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, one_mul, one_mul] at hnorm
    norm_num at hnorm

/-- Negative non-vacuity witness: the zero family
`fun _ : ℝ ↦ (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))`
is not a continuous Parseval $2$-frame over `(ℝ, volume.restrict (Set.Icc 0 1))`. -/
theorem not_isContinuousParsevalPFrame_zero :
    ¬ IsContinuousParsevalPFrame ((MeasureTheory.volume : Measure ℝ).restrict (Set.Icc 0 1))
        (2 : ℝ) (fun _ : ℝ ↦ (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) := by
  intro h
  have h1 := h.norm_rpow_eq_integral (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  simp at h1

end ContinuousWitnesses

end PaperLib.NormedSpace
