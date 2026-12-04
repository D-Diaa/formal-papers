module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Weighted Sobolev–Airy Form Domain on the Half-Line

Constructs the weighted Sobolev–Airy Hilbert form domain `SAOFormDomain w` on the open positive
half-line `(0, ∞)` for both Robin (`w = (w₀ : ℝ)`) and Dirichlet (`w = ⊤`) boundary conditions,
together with its smooth compactly supported form core `saoFormCore w`, coordinate projections,
and dense `L²((0, ∞))` embedding `denseRange_saoToL2`.

## Main declarations

* `ProbabilityTheory.saoHalfLineMeasure`, `ProbabilityTheory.SAOHalfLineL2`,
  `ProbabilityTheory.airyPotential`: Lebesgue measure on `(0, ∞)`, `L²((0, ∞))`, and `V(x) = x`.
* `ProbabilityTheory.halfLineInner`, `ProbabilityTheory.halfLineL2NormSq`,
  `ProbabilityTheory.halfLineL2Norm`, `ProbabilityTheory.saoStarNormSq`: half-line `L²` inner
  product, `L²` norm, and weighted Sobolev–Airy norm `‖·‖_*²`, with
  `ProbabilityTheory.abs_halfLineInner_le_mul_halfLineL2Norm` and
  `ProbabilityTheory.halfLineL2NormSq_add`.
* `ProbabilityTheory.saoFormCore`: smooth (`C^∞`) compactly supported form core.
* `ProbabilityTheory.StarJetHalfLine`, `ProbabilityTheory.SAOFormDomain`,
  `ProbabilityTheory.saoEmbedCore`, `ProbabilityTheory.saoToL2`, `ProbabilityTheory.saoDerivL2`,
  `ProbabilityTheory.saoSqrtWeightL2`: jet space, form domain, and coordinate projections.
* `ProbabilityTheory.denseRange_saoToL2`: density of `saoToL2 w` in `L²((0, ∞))`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### Half-line Lebesgue measure, `L²`, potential, inner product, and `‖·‖_*` -/

/-- Lebesgue measure restricted to the open positive half-line `(0, ∞)`. -/
abbrev saoHalfLineMeasure : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

/-- The real Hilbert space `L²((0, ∞))` with respect to `saoHalfLineMeasure`. -/
abbrev SAOHalfLineL2 : Type := Lp ℝ 2 saoHalfLineMeasure

/-- The linear Airy confining potential `V(x) = x` on `ℝ`. -/
def airyPotential (x : ℝ) : ℝ := x

/-- Definitional expansion of `ProbabilityTheory.airyPotential`. -/
theorem airyPotential_def (x : ℝ) : airyPotential x = x := by rfl

@[simp, grind =]
theorem airyPotential_apply (x : ℝ) : airyPotential x = x := by rfl

/-- Standard `L²((0, ∞))` inner product `∫ x in (0, ∞), f x * g x` of two real functions. -/
def halfLineInner (f g : ℝ → ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), f x * g x

/-- Definitional expansion of `ProbabilityTheory.halfLineInner`. -/
theorem halfLineInner_def (f g : ℝ → ℝ) :
    halfLineInner f g = ∫ x in Set.Ioi (0 : ℝ), f x * g x := by rfl

/-- Symmetry of `halfLineInner`. -/
theorem halfLineInner_comm (f g : ℝ → ℝ) : halfLineInner f g = halfLineInner g f := by
  simp only [halfLineInner_def, mul_comm]

/-- Squared `L²((0, ∞))` norm `∫ x in (0, ∞), f x ^ 2` of a real function. -/
def halfLineL2NormSq (f : ℝ → ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), f x ^ 2

/-- Definitional expansion of `ProbabilityTheory.halfLineL2NormSq`. -/
theorem halfLineL2NormSq_def (f : ℝ → ℝ) :
    halfLineL2NormSq f = ∫ x in Set.Ioi (0 : ℝ), f x ^ 2 := by rfl

/-- Nonnegativity of `halfLineL2NormSq`. -/
theorem halfLineL2NormSq_nonneg (f : ℝ → ℝ) : 0 ≤ halfLineL2NormSq f :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =]
theorem halfLineInner_self (f : ℝ → ℝ) : halfLineInner f f = halfLineL2NormSq f := by
  simp only [halfLineInner_def, halfLineL2NormSq_def, sq]

/-- `L²((0, ∞))` norm `√(∫ x in (0, ∞), f x ^ 2)` of a real function. -/
def halfLineL2Norm (f : ℝ → ℝ) : ℝ := Real.sqrt (halfLineL2NormSq f)

/-- Definitional expansion of `ProbabilityTheory.halfLineL2Norm`. -/
theorem halfLineL2Norm_def (f : ℝ → ℝ) : halfLineL2Norm f = Real.sqrt (halfLineL2NormSq f) := by rfl

/-- Nonnegativity of `halfLineL2Norm`. -/
theorem halfLineL2Norm_nonneg (f : ℝ → ℝ) : 0 ≤ halfLineL2Norm f := Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_halfLineL2Norm (f : ℝ → ℝ) : halfLineL2Norm f ^ 2 = halfLineL2NormSq f :=
  Real.sq_sqrt (halfLineL2NormSq_nonneg f)

/-- For `f, g ∈ L²((0, ∞))`, `⟪toLp f, toLp g⟫` equals `halfLineInner f g`. -/
theorem inner_toLp_eq_halfLineInner {f g : ℝ → ℝ}
    (hf : MemLp f 2 saoHalfLineMeasure) (hg : MemLp g 2 saoHalfLineMeasure) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = halfLineInner f g := by
  rw [L2.inner_def, halfLineInner_def]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]

/-- For `f ∈ L²((0, ∞))`, `‖toLp f‖ ^ 2 = halfLineL2NormSq f`. -/
theorem norm_toLp_sq_eq_halfLineL2NormSq {f : ℝ → ℝ} (hf : MemLp f 2 saoHalfLineMeasure) :
    ‖hf.toLp f‖ ^ 2 = halfLineL2NormSq f := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_halfLineInner hf hf, halfLineInner_self]

/-- For `f ∈ L²((0, ∞))`, `‖toLp f‖ = halfLineL2Norm f`. -/
theorem norm_toLp_eq_halfLineL2Norm {f : ℝ → ℝ} (hf : MemLp f 2 saoHalfLineMeasure) :
    ‖hf.toLp f‖ = halfLineL2Norm f := by
  rw [halfLineL2Norm_def, ← norm_toLp_sq_eq_halfLineL2NormSq hf, Real.sqrt_sq (norm_nonneg _)]

/-- **Cauchy–Schwarz inequality** for `halfLineInner` on `MemLp · 2 saoHalfLineMeasure`. -/
theorem abs_halfLineInner_le_mul_halfLineL2Norm {f g : ℝ → ℝ}
    (hf : MemLp f 2 saoHalfLineMeasure) (hg : MemLp g 2 saoHalfLineMeasure) :
    |halfLineInner f g| ≤ halfLineL2Norm f * halfLineL2Norm g := by
  rw [← inner_toLp_eq_halfLineInner hf hg, ← norm_toLp_eq_halfLineL2Norm hf,
    ← norm_toLp_eq_halfLineL2Norm hg]; exact abs_real_inner_le_norm _ _

/-- **Parallelogram / binomial expansion** of `halfLineL2NormSq (f + g)`. -/
theorem halfLineL2NormSq_add {f g : ℝ → ℝ}
    (hf : MemLp f 2 saoHalfLineMeasure) (hg : MemLp g 2 saoHalfLineMeasure) :
    halfLineL2NormSq (f + g) =
      halfLineL2NormSq f + 2 * halfLineInner f g + halfLineL2NormSq g := by
  rw [← norm_toLp_sq_eq_halfLineL2NormSq (hf.add hg), MemLp.toLp_add hf hg, norm_add_sq_real,
    norm_toLp_sq_eq_halfLineL2NormSq hf, norm_toLp_sq_eq_halfLineL2NormSq hg,
    inner_toLp_eq_halfLineInner hf hg]

/-- Weighted Sobolev–Airy squared norm `‖f‖_*² = ‖f'‖₂² + ‖√x f‖₂² + ‖f‖₂²` on `(0, ∞)`. -/
def saoStarNormSq (f : ℝ → ℝ) : ℝ :=
  halfLineL2NormSq (deriv f) + halfLineL2NormSq (fun x ↦ Real.sqrt x * f x) + halfLineL2NormSq f

/-- Definitional expansion of `ProbabilityTheory.saoStarNormSq`. -/
theorem saoStarNormSq_def (f : ℝ → ℝ) :
    saoStarNormSq f = halfLineL2NormSq (deriv f) +
      halfLineL2NormSq (fun x ↦ Real.sqrt x * f x) + halfLineL2NormSq f := by rfl

/-- Nonnegativity of `saoStarNormSq`. -/
theorem saoStarNormSq_nonneg (f : ℝ → ℝ) : 0 ≤ saoStarNormSq f :=
  add_nonneg (add_nonneg (halfLineL2NormSq_nonneg _) (halfLineL2NormSq_nonneg _))
    (halfLineL2NormSq_nonneg _)

/-! ### Smooth compactly supported form core `saoFormCore` -/

/-- Smooth (`C^∞`) compactly supported form core `FC_{β, w}` for the Stochastic Airy quadratic
form: `{φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ}` when `w = (w₀ : ℝ)` (Robin boundary
condition) and `{φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ φ 0 = 0}` when `w = ⊤`
(Dirichlet boundary condition). -/
def saoFormCore (w : WithTop ℝ) : Set (ℝ → ℝ) :=
  {φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (w = ⊤ → φ 0 = 0)}

/-- Definitional expansion of `ProbabilityTheory.saoFormCore`. -/
theorem saoFormCore_def (w : WithTop ℝ) :
    saoFormCore w = {φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (w = ⊤ → φ 0 = 0)} := by
  rfl

@[grind =]
theorem mem_saoFormCore_iff {w : WithTop ℝ} {φ : ℝ → ℝ} :
    φ ∈ saoFormCore w ↔ ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (w = ⊤ → φ 0 = 0) := by rfl

@[simp, grind =]
theorem saoFormCore_coe (w₀ : ℝ) :
    saoFormCore (w₀ : WithTop ℝ) = {φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ} := by
  ext φ; simp [saoFormCore_def]

@[simp, grind =]
theorem saoFormCore_top :
    saoFormCore ⊤ = {φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ φ 0 = 0} := by
  ext φ; simp [saoFormCore_def]

/-- The zero function belongs to `saoFormCore w`. -/
theorem zero_mem_saoFormCore (w : WithTop ℝ) : (0 : ℝ → ℝ) ∈ saoFormCore w :=
  ⟨contDiff_const, HasCompactSupport.zero, fun _ ↦ rfl⟩

/-- `saoFormCore w` is closed under addition. -/
theorem add_mem_saoFormCore {w : WithTop ℝ} {φ ψ : ℝ → ℝ}
    (hφ : φ ∈ saoFormCore w) (hψ : ψ ∈ saoFormCore w) : φ + ψ ∈ saoFormCore w :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, fun hw ↦ by simp [hφ.2.2 hw, hψ.2.2 hw]⟩

/-- `saoFormCore w` is closed under negation. -/
theorem neg_mem_saoFormCore {w : WithTop ℝ} {φ : ℝ → ℝ} (hφ : φ ∈ saoFormCore w) :
    -φ ∈ saoFormCore w :=
  ⟨hφ.1.neg, hφ.2.1.neg, fun hw ↦ by simp [hφ.2.2 hw]⟩

/-- `saoFormCore w` is closed under subtraction. -/
theorem sub_mem_saoFormCore {w : WithTop ℝ} {φ ψ : ℝ → ℝ}
    (hφ : φ ∈ saoFormCore w) (hψ : ψ ∈ saoFormCore w) : φ - ψ ∈ saoFormCore w := by
  simpa only [sub_eq_add_neg] using add_mem_saoFormCore hφ (neg_mem_saoFormCore hψ)

/-- `saoFormCore w` is closed under real scalar multiplication. -/
theorem smul_mem_saoFormCore {w : WithTop ℝ} (c : ℝ) {φ : ℝ → ℝ} (hφ : φ ∈ saoFormCore w) :
    c • φ ∈ saoFormCore w :=
  ⟨contDiff_const.smul hφ.1, hφ.2.1.smul_left, fun hw ↦ by simp [hφ.2.2 hw]⟩

private lemma memLp_saoHalfLineMeasure_of_continuous_compactSupport {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    MemLp f 2 saoHalfLineMeasure :=
  (hf_cont.memLp_of_hasCompactSupport hf_supp).mono_measure Measure.restrict_le_self

/-- Every `φ ∈ saoFormCore w` belongs to `L²((0, ∞))`. -/
theorem memLp_of_mem_saoFormCore {w : WithTop ℝ} {φ : ℝ → ℝ} (hφ : φ ∈ saoFormCore w) :
    MemLp φ 2 saoHalfLineMeasure :=
  memLp_saoHalfLineMeasure_of_continuous_compactSupport hφ.1.continuous hφ.2.1

/-- For `φ ∈ saoFormCore w`, `deriv φ` belongs to `L²((0, ∞))`. -/
theorem memLp_deriv_of_mem_saoFormCore {w : WithTop ℝ} {φ : ℝ → ℝ} (hφ : φ ∈ saoFormCore w) :
    MemLp (deriv φ) 2 saoHalfLineMeasure :=
  memLp_saoHalfLineMeasure_of_continuous_compactSupport
    (hφ.1.continuous_deriv (by simp)) hφ.2.1.deriv

/-- For `φ ∈ saoFormCore w`, `x ↦ √x * φ x` belongs to `L²((0, ∞))`. -/
theorem memLp_sqrt_mul_of_mem_saoFormCore {w : WithTop ℝ} {φ : ℝ → ℝ}
    (hφ : φ ∈ saoFormCore w) :
    MemLp (fun x ↦ Real.sqrt x * φ x) 2 saoHalfLineMeasure :=
  memLp_saoHalfLineMeasure_of_continuous_compactSupport
    (Real.continuous_sqrt.mul hφ.1.continuous) hφ.2.1.mul_left

/-! ### Ambient jet Hilbert space `StarJetHalfLine` and form domain `SAOFormDomain` -/

/-- Ambient `L²` 3-jet Hilbert space `(f, (f', √x f))` over `(0, ∞)`. -/
abbrev StarJetHalfLine : Type :=
  WithLp 2 (SAOHalfLineL2 × WithLp 2 (SAOHalfLineL2 × SAOHalfLineL2))

private def saoCoreJet {w : WithTop ℝ} (φ : ℝ → ℝ) (hφ : φ ∈ saoFormCore w) : StarJetHalfLine :=
  WithLp.toLp 2 ((memLp_of_mem_saoFormCore hφ).toLp φ,
    WithLp.toLp 2 ((memLp_deriv_of_mem_saoFormCore hφ).toLp (deriv φ),
      (memLp_sqrt_mul_of_mem_saoFormCore hφ).toLp (fun x ↦ Real.sqrt x * φ x)))

private lemma norm_saoCoreJet_sq {w : WithTop ℝ} (φ : ℝ → ℝ) (hφ : φ ∈ saoFormCore w) :
    ‖saoCoreJet φ hφ‖ ^ 2 = saoStarNormSq φ := by
  rw [saoCoreJet, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    norm_toLp_sq_eq_halfLineL2NormSq, norm_toLp_sq_eq_halfLineL2NormSq,
    norm_toLp_sq_eq_halfLineL2NormSq, saoStarNormSq_def]; ring

private lemma toLp_eq_zero_of_ae_zero {f : ℝ → ℝ} (hf : MemLp f 2 saoHalfLineMeasure)
    (hz : ∀ x, f x = 0) : hf.toLp f = 0 := by
  apply Lp.ext
  filter_upwards [hf.coeFn_toLp, Lp.coeFn_zero ℝ 2 saoHalfLineMeasure] with x h1 h2
  rw [h1, hz x, h2]; rfl

private lemma saoCoreJet_zero (w : WithTop ℝ) : saoCoreJet 0 (zero_mem_saoFormCore w) = 0 := by
  apply WithLp.ofLp_injective 2; ext : 1
  · exact toLp_eq_zero_of_ae_zero (memLp_of_mem_saoFormCore (zero_mem_saoFormCore w)) fun _ ↦ rfl
  · apply WithLp.ofLp_injective 2; ext : 1
    · exact toLp_eq_zero_of_ae_zero (memLp_deriv_of_mem_saoFormCore (zero_mem_saoFormCore w))
        fun _ ↦ by simp
    · exact toLp_eq_zero_of_ae_zero (memLp_sqrt_mul_of_mem_saoFormCore (zero_mem_saoFormCore w))
        fun _ ↦ by simp

private lemma saoCoreJet_add {w : WithTop ℝ} {φ ψ : ℝ → ℝ}
    (hφ : φ ∈ saoFormCore w) (hψ : ψ ∈ saoFormCore w) :
    saoCoreJet (φ + ψ) (add_mem_saoFormCore hφ hψ) = saoCoreJet φ hφ + saoCoreJet ψ hψ := by
  have hdφ : Differentiable ℝ φ := (hφ.1.of_le (by simp)).differentiable one_ne_zero
  have hdψ : Differentiable ℝ ψ := (hψ.1.of_le (by simp)).differentiable one_ne_zero
  apply WithLp.ofLp_injective 2; ext : 1
  · exact MemLp.toLp_add (memLp_of_mem_saoFormCore hφ) (memLp_of_mem_saoFormCore hψ)
  · apply WithLp.ofLp_injective 2; ext : 1
    · simp only [saoCoreJet, WithLp.ofLp_toLp, WithLp.ofLp_add, Prod.snd_add, Prod.fst_add]
      rw [← MemLp.toLp_add (memLp_deriv_of_mem_saoFormCore hφ) (memLp_deriv_of_mem_saoFormCore hψ)]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ deriv_add (hdφ x) (hdψ x))
    · simp only [saoCoreJet, WithLp.ofLp_toLp, WithLp.ofLp_add, Prod.snd_add]
      rw [← MemLp.toLp_add (memLp_sqrt_mul_of_mem_saoFormCore hφ)
        (memLp_sqrt_mul_of_mem_saoFormCore hψ)]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ mul_add (Real.sqrt x) (φ x) (ψ x))

private lemma saoCoreJet_smul {w : WithTop ℝ} (c : ℝ) {φ : ℝ → ℝ} (hφ : φ ∈ saoFormCore w) :
    saoCoreJet (c • φ) (smul_mem_saoFormCore c hφ) = c • saoCoreJet φ hφ := by
  have hdφ : Differentiable ℝ φ := (hφ.1.of_le (by simp)).differentiable one_ne_zero
  apply WithLp.ofLp_injective 2; ext : 1
  · exact MemLp.toLp_const_smul c (memLp_of_mem_saoFormCore hφ)
  · apply WithLp.ofLp_injective 2; ext : 1
    · simp only [saoCoreJet, WithLp.ofLp_toLp, WithLp.ofLp_smul, Prod.smul_snd, Prod.smul_fst]
      rw [← MemLp.toLp_const_smul c (memLp_deriv_of_mem_saoFormCore hφ)]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ deriv_const_smul c (hdφ x))
    · simp only [saoCoreJet, WithLp.ofLp_toLp, WithLp.ofLp_smul, Prod.smul_snd]
      rw [← MemLp.toLp_const_smul c (memLp_sqrt_mul_of_mem_saoFormCore hφ)]
      exact MemLp.toLp_congr _ _
        (Eventually.of_forall fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Linear subspace of `StarJetHalfLine` consisting of 3-jets of `φ ∈ saoFormCore w`. -/
def saoCoreSubmodule (w : WithTop ℝ) : Submodule ℝ StarJetHalfLine where
  carrier := {j | ∃ (φ : ℝ → ℝ) (hφ : φ ∈ saoFormCore w), j = saoCoreJet φ hφ}
  zero_mem' := ⟨0, zero_mem_saoFormCore w, (saoCoreJet_zero w).symm⟩
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact ⟨φ + ψ, add_mem_saoFormCore hφ hψ, (saoCoreJet_add hφ hψ).symm⟩
  smul_mem' := by
    rintro c _ ⟨φ, hφ, rfl⟩; exact ⟨c • φ, smul_mem_saoFormCore c hφ, (saoCoreJet_smul c hφ).symm⟩

/-- Topological closure of `saoCoreSubmodule w` inside `StarJetHalfLine`. -/
def saoFormSubmodule (w : WithTop ℝ) : Submodule ℝ StarJetHalfLine :=
  (saoCoreSubmodule w).topologicalClosure

/-- Definitional expansion of `ProbabilityTheory.saoFormSubmodule`. -/
theorem saoFormSubmodule_def (w : WithTop ℝ) :
    saoFormSubmodule w = (saoCoreSubmodule w).topologicalClosure := by rfl

/-- The weighted Sobolev–Airy Hilbert form domain `D(ℰ_{β, w})` for boundary parameter `w`. -/
abbrev SAOFormDomain (w : WithTop ℝ) : Type := ↥(saoFormSubmodule w)

/-- Completeness of `SAOFormDomain w` as a closed linear subspace of `StarJetHalfLine`. -/
instance instCompleteSpaceSAOFormDomain (w : WithTop ℝ) : CompleteSpace (SAOFormDomain w) :=
  (saoCoreSubmodule w).isClosed_topologicalClosure.completeSpace_coe

/-- Canonical embedding of a core function `φ ∈ saoFormCore w` into `SAOFormDomain w`. -/
def saoEmbedCore (w : WithTop ℝ) (φ : ℝ → ℝ) (hφ : φ ∈ saoFormCore w) : SAOFormDomain w :=
  ⟨saoCoreJet φ hφ, (saoCoreSubmodule w).le_topologicalClosure ⟨φ, hφ, rfl⟩⟩

/-- Squared norm of `saoEmbedCore w φ hφ` equals `saoStarNormSq φ`. -/
@[grind =]
theorem norm_saoEmbedCore_sq (w : WithTop ℝ) (φ : ℝ → ℝ) (hφ : φ ∈ saoFormCore w) :
    ‖saoEmbedCore w φ hφ‖ ^ 2 = saoStarNormSq φ := norm_saoCoreJet_sq φ hφ

theorem saoEmbedCore_zero (w : WithTop ℝ) : saoEmbedCore w 0 (zero_mem_saoFormCore w) = 0 :=
  Subtype.ext (saoCoreJet_zero w)

theorem saoEmbedCore_add {w : WithTop ℝ} {φ ψ : ℝ → ℝ}
    (hφ : φ ∈ saoFormCore w) (hψ : ψ ∈ saoFormCore w) :
    saoEmbedCore w (φ + ψ) (add_mem_saoFormCore hφ hψ) =
      saoEmbedCore w φ hφ + saoEmbedCore w ψ hψ := Subtype.ext (saoCoreJet_add hφ hψ)

theorem saoEmbedCore_smul {w : WithTop ℝ} (c : ℝ) {φ : ℝ → ℝ} (hφ : φ ∈ saoFormCore w) :
    saoEmbedCore w (c • φ) (smul_mem_saoFormCore c hφ) = c • saoEmbedCore w φ hφ :=
  Subtype.ext (saoCoreJet_smul c hφ)

/-- The image of `saoFormCore w` under `saoEmbedCore w` is dense in `SAOFormDomain w`. -/
theorem denseRange_saoEmbedCore (w : WithTop ℝ) :
    DenseRange (fun p : saoFormCore w ↦ saoEmbedCore w p.1 p.2) := by
  intro u; rw [mem_closure_iff]; intro U hU hu
  obtain ⟨V, hV, hUV⟩ := isOpen_induced_iff.mp hU; subst hUV
  obtain ⟨y, hyV, hyS⟩ := mem_closure_iff.mp u.2 V hV hu
  obtain ⟨φ, hφ, rfl⟩ := hyS; exact ⟨_, hyV, ⟨⟨φ, hφ⟩, rfl⟩⟩

/-- Every element `u : SAOFormDomain w` is the norm limit of a sequence `saoEmbedCore w (φ n) _`. -/
theorem exists_seq_saoFormCore_tendsto {w : WithTop ℝ} (u : SAOFormDomain w) :
    ∃ (φ : ℕ → ℝ → ℝ) (hφ : ∀ n, φ n ∈ saoFormCore w),
      Tendsto (fun n ↦ saoEmbedCore w (φ n) (hφ n)) atTop (𝓝 u) := by
  obtain ⟨seq, hmem, htend⟩ := mem_closure_iff_seq_limit.mp (denseRange_saoEmbedCore w u)
  choose p hp using hmem; exact ⟨fun n ↦ (p n).1, fun n ↦ (p n).2, by simpa only [hp] using htend⟩

/-- Continuous linear map `SAOFormDomain w →L[ℝ] SAOHalfLineL2` extracting the `L²` component. -/
def saoToL2 (w : WithTop ℝ) : SAOFormDomain w →L[ℝ] SAOHalfLineL2 :=
  LinearMap.mkContinuous ⟨⟨fun u ↦ u.1.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun u ↦ by
    change ‖u.1.fst‖ ≤ 1 * ‖u‖; rw [one_mul]
    have h : ‖u.1.fst‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      change ‖u.1.fst‖ ^ 2 ≤ ‖u.1‖ ^ 2; rw [WithLp.prod_norm_sq_eq_of_L2]
      linarith [sq_nonneg ‖u.1.snd‖]
    nlinarith [norm_nonneg u.1.fst, norm_nonneg u]

/-- Continuous linear map `SAOFormDomain w →L[ℝ] SAOHalfLineL2` extracting the weak derivative. -/
def saoDerivL2 (w : WithTop ℝ) : SAOFormDomain w →L[ℝ] SAOHalfLineL2 :=
  LinearMap.mkContinuous ⟨⟨fun u ↦ u.1.snd.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun u ↦ by
    change ‖u.1.snd.fst‖ ≤ 1 * ‖u‖; rw [one_mul]
    have h : ‖u.1.snd.fst‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      change ‖u.1.snd.fst‖ ^ 2 ≤ ‖u.1‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      linarith [sq_nonneg ‖u.1.fst‖, sq_nonneg ‖u.1.snd.snd‖]
    nlinarith [norm_nonneg u.1.snd.fst, norm_nonneg u]

/-- Continuous linear map `SAOFormDomain w →L[ℝ] SAOHalfLineL2` extracting `√x u`. -/
def saoSqrtWeightL2 (w : WithTop ℝ) : SAOFormDomain w →L[ℝ] SAOHalfLineL2 :=
  LinearMap.mkContinuous ⟨⟨fun u ↦ u.1.snd.snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun u ↦ by
    change ‖u.1.snd.snd‖ ≤ 1 * ‖u‖; rw [one_mul]
    have h : ‖u.1.snd.snd‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      change ‖u.1.snd.snd‖ ^ 2 ≤ ‖u.1‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      linarith [sq_nonneg ‖u.1.fst‖, sq_nonneg ‖u.1.snd.fst‖]
    nlinarith [norm_nonneg u.1.snd.snd, norm_nonneg u]

/-- Inner product decomposition on `SAOFormDomain w`. -/
theorem inner_saoFormDomain_eq (w : WithTop ℝ) (u v : SAOFormDomain w) :
    ⟪u, v⟫_ℝ = ⟪saoToL2 w u, saoToL2 w v⟫_ℝ + ⟪saoDerivL2 w u, saoDerivL2 w v⟫_ℝ +
      ⟪saoSqrtWeightL2 w u, saoSqrtWeightL2 w v⟫_ℝ := by
  change ⟪u.1, v.1⟫_ℝ = _; rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, add_assoc]; rfl

/-- Squared norm decomposition
`‖u‖ ^ 2 = ‖saoToL2 w u‖ ^ 2 + ‖saoDerivL2 w u‖ ^ 2 + ‖saoSqrtWeightL2 w u‖ ^ 2`. -/
theorem norm_saoFormDomain_sq (w : WithTop ℝ) (u : SAOFormDomain w) :
    ‖u‖ ^ 2 = ‖saoToL2 w u‖ ^ 2 + ‖saoDerivL2 w u‖ ^ 2 + ‖saoSqrtWeightL2 w u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_saoFormDomain_eq]; simp only [real_inner_self_eq_norm_sq]

theorem norm_saoToL2_le (w : WithTop ℝ) (u : SAOFormDomain w) : ‖saoToL2 w u‖ ≤ ‖u‖ := by
  nlinarith [norm_saoFormDomain_sq w u, norm_nonneg (saoToL2 w u), norm_nonneg u,
    sq_nonneg ‖saoDerivL2 w u‖, sq_nonneg ‖saoSqrtWeightL2 w u‖]

theorem norm_saoDerivL2_le (w : WithTop ℝ) (u : SAOFormDomain w) : ‖saoDerivL2 w u‖ ≤ ‖u‖ := by
  nlinarith [norm_saoFormDomain_sq w u, norm_nonneg (saoDerivL2 w u), norm_nonneg u,
    sq_nonneg ‖saoToL2 w u‖, sq_nonneg ‖saoSqrtWeightL2 w u‖]

theorem norm_saoSqrtWeightL2_le (w : WithTop ℝ) (u : SAOFormDomain w) :
    ‖saoSqrtWeightL2 w u‖ ≤ ‖u‖ := by
  nlinarith [norm_saoFormDomain_sq w u, norm_nonneg (saoSqrtWeightL2 w u), norm_nonneg u,
    sq_nonneg ‖saoToL2 w u‖, sq_nonneg ‖saoDerivL2 w u‖]

@[simp, grind =]
theorem saoToL2_saoEmbedCore (w : WithTop ℝ) (φ : ℝ → ℝ) (hφ : φ ∈ saoFormCore w) :
    saoToL2 w (saoEmbedCore w φ hφ) = (memLp_of_mem_saoFormCore hφ).toLp φ := by rfl

@[simp, grind =]
theorem saoDerivL2_saoEmbedCore (w : WithTop ℝ) (φ : ℝ → ℝ) (hφ : φ ∈ saoFormCore w) :
    saoDerivL2 w (saoEmbedCore w φ hφ) = (memLp_deriv_of_mem_saoFormCore hφ).toLp (deriv φ) := by
  rfl

@[simp, grind =]
theorem saoSqrtWeightL2_saoEmbedCore (w : WithTop ℝ) (φ : ℝ → ℝ) (hφ : φ ∈ saoFormCore w) :
    saoSqrtWeightL2 w (saoEmbedCore w φ hφ) =
      (memLp_sqrt_mul_of_mem_saoFormCore hφ).toLp (fun x ↦ Real.sqrt x * φ x) := by rfl

/-- Extensionality on `SAOFormDomain w` via its three `SAOHalfLineL2` coordinates. -/
theorem ext_saoFormDomain {w : WithTop ℝ} {u v : SAOFormDomain w}
    (h1 : saoToL2 w u = saoToL2 w v) (h2 : saoDerivL2 w u = saoDerivL2 w v)
    (h3 : saoSqrtWeightL2 w u = saoSqrtWeightL2 w v) : u = v := by
  apply Subtype.ext; apply WithLp.ofLp_injective 2; ext : 1
  · exact h1
  · apply WithLp.ofLp_injective 2; ext : 1
    · exact h2
    · exact h3

/-- Bounded half-open intervals `(a, b]` have finite `saoHalfLineMeasure`. -/
theorem saoHalfLineMeasure_Ioc_ne_top (a b : ℝ) : saoHalfLineMeasure (Ioc a b) ≠ ∞ := by
  rw [Measure.restrict_apply measurableSet_Ioc]
  exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc]))

/-- Contractive `L²` restriction from `(0, ∞)` to a subset `s ⊆ (0, ∞)`. -/
def saoRestrictMeasCLM {s : Set ℝ} (hs : s ⊆ Ioi (0 : ℝ)) :
    SAOHalfLineL2 →L[ℝ] Lp ℝ 2 (volume.restrict s) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ((Lp.memLp g).mono_measure (Measure.restrict_mono hs le_rfl)).toLp g
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [
          MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_measure (Measure.restrict_mono hs le_rfl)),
          Lp.coeFn_add (((Lp.memLp f).mono_measure (Measure.restrict_mono hs le_rfl)).toLp f)
            (((Lp.memLp g).mono_measure (Measure.restrict_mono hs le_rfl)).toLp g),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_measure (Measure.restrict_mono hs le_rfl)),
          MemLp.coeFn_toLp ((Lp.memLp g).mono_measure (Measure.restrict_mono hs le_rfl)),
          ae_restrict_of_ae_restrict_of_subset hs (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [
          MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_measure (Measure.restrict_mono hs le_rfl)),
          Lp.coeFn_smul c (((Lp.memLp f).mono_measure (Measure.restrict_mono hs le_rfl)).toLp f),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_measure (Measure.restrict_mono hs le_rfl)),
          ae_restrict_of_ae_restrict_of_subset hs (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢; rw [h1, h2, h3, h4] }
    1 fun g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl)

/-- Almost-everywhere agreement of `saoRestrictMeasCLM` with the underlying function on `s`. -/
theorem saoRestrictMeasCLM_coeFn {s : Set ℝ} (hs : s ⊆ Ioi (0 : ℝ)) (g : SAOHalfLineL2) :
    (saoRestrictMeasCLM hs g : ℝ → ℝ) =ᵐ[volume.restrict s] g :=
  MemLp.coeFn_toLp ((Lp.memLp g).mono_measure (Measure.restrict_mono hs le_rfl))

/-- Squared `L²` norm of `saoRestrictMeasCLM` as a set integral over `s`. -/
theorem norm_saoRestrictMeasCLM_sq {s : Set ℝ} (hs : s ⊆ Ioi (0 : ℝ)) (g : SAOHalfLineL2) :
    ‖saoRestrictMeasCLM hs g‖ ^ 2 = ∫ x in s, (g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae ((saoRestrictMeasCLM_coeFn hs g).mono fun _ hx ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, sq])

/-- Contractive norm bound `‖saoRestrictMeasCLM hs g‖ ≤ ‖g‖`. -/
theorem norm_saoRestrictMeasCLM_le {s : Set ℝ} (hs : s ⊆ Ioi (0 : ℝ)) (g : SAOHalfLineL2) :
    ‖saoRestrictMeasCLM hs g‖ ≤ ‖g‖ := by
  have h1 := (saoRestrictMeasCLM hs).le_opNorm g
  have h2 : ‖saoRestrictMeasCLM hs‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  nlinarith [norm_nonneg g]

/-! ### Dense range of `saoToL2` -/

/-- Indicator functions of positive intervals `(a, b]` (`0 < a < b`) span a dense subspace of
`L²((0, ∞))`. -/
theorem dense_span_indicatorConstLp_Ioc_pos :
    (Submodule.span ℝ {g : SAOHalfLineL2 | ∃ a b : ℝ, 0 < a ∧ a < b ∧
      g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
        (saoHalfLineMeasure_Ioc_ne_top a b) 1}).topologicalClosure = ⊤ := by
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, s = Ioc a b}
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom S :=
    le_antisymm (by rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioc ℝ]
                    exact MeasurableSpace.generateFrom_mono fun _ ⟨a, b, _, hs⟩ ↦ ⟨a, b, hs.symm⟩)
      (MeasurableSpace.generateFrom_le fun _ ⟨a, b, hs⟩ ↦ hs ▸ measurableSet_Ioc)
  have hpi : IsPiSystem S := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _; exact ⟨max a c, min b d, Ioc_inter_Ioc⟩
  have hcover : IsCountablySpanning S := ⟨fun n ↦ Ioc (-(n + 1 : ℝ)) (n + 1 : ℝ),
    fun _ ↦ ⟨_, _, rfl⟩, Set.ext fun x ↦ by
      simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by linarith [(abs_lt.mp hn).1], by linarith [(abs_lt.mp hn).2]⟩⟩
  have hfin : ∀ s ∈ S, saoHalfLineMeasure s ≠ ∞ := by
    rintro _ ⟨a, b, rfl⟩; exact saoHalfLineMeasure_Ioc_ne_top a b
  have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    hgen hpi hcover hfin
  let M := (Submodule.span ℝ {g : SAOHalfLineL2 | ∃ a b : ℝ, 0 < a ∧ a < b ∧
    g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
      (saoHalfLineMeasure_Ioc_ne_top a b) 1}).topologicalClosure
  have hClosed : IsClosed (M : Set SAOHalfLineL2) := Submodule.isClosed_topologicalClosure _
  have hzero_mem {b : ℝ} (hb : 0 < b) :
      indicatorConstLp 2 (s := Ioc 0 b) measurableSet_Ioc
        (saoHalfLineMeasure_Ioc_ne_top 0 b) (1 : ℝ) ∈ M := by
    let seq : ℕ → SAOHalfLineL2 := fun n ↦ indicatorConstLp 2 (s := Ioc (b / (n + 2 : ℝ)) b)
      measurableSet_Ioc (saoHalfLineMeasure_Ioc_ne_top _ b) 1
    refine hClosed.mem_of_tendsto (b := atTop) ?_ (Eventually.of_forall fun (n : ℕ) ↦
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b / (n + 2 : ℝ), b, by positivity,
        div_lt_self hb (by linarith [Nat.cast_nonneg (α := ℝ) n]), rfl⟩))
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (b / ε ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
    have ha_pos : 0 < b / (n + 2 : ℝ) := by positivity
    have hab : b / (n + 2 : ℝ) < b := div_lt_self hb (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hdiff_eq : seq n - indicatorConstLp 2 (s := Ioc 0 b) measurableSet_Ioc
        (saoHalfLineMeasure_Ioc_ne_top 0 b) (1 : ℝ) =
        -indicatorConstLp 2 (s := Ioc 0 (b / (n + 2 : ℝ))) measurableSet_Ioc
          (saoHalfLineMeasure_Ioc_ne_top 0 _) (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (seq n) (indicatorConstLp 2 (s := Ioc 0 b) measurableSet_Ioc
          (saoHalfLineMeasure_Ioc_ne_top 0 b) (1 : ℝ)),
        Lp.coeFn_neg (indicatorConstLp (μ := saoHalfLineMeasure) 2 (s := Ioc 0 (b / (n + 2 : ℝ)))
          measurableSet_Ioc (saoHalfLineMeasure_Ioc_ne_top 0 _) (1 : ℝ)),
        indicatorConstLp_coeFn (μ := saoHalfLineMeasure) (p := 2) (s := Ioc (b / (n + 2 : ℝ)) b)
          (hs := measurableSet_Ioc) (hμs := saoHalfLineMeasure_Ioc_ne_top _ b) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (μ := saoHalfLineMeasure) (p := 2) (s := Ioc 0 b)
          (hs := measurableSet_Ioc) (hμs := saoHalfLineMeasure_Ioc_ne_top 0 b) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (μ := saoHalfLineMeasure) (p := 2) (s := Ioc 0 (b / (n + 2 : ℝ)))
          (hs := measurableSet_Ioc) (hμs := saoHalfLineMeasure_Ioc_ne_top 0 _) (c := (1 : ℝ))]
        with x hsub hneg h1 h2 h3
      rw [hsub, hneg, Pi.sub_apply, Pi.neg_apply, h1, h2, h3]
      by_cases hx0 : 0 < x
      · by_cases hxa : x ≤ b / (n + 2 : ℝ)
        · simp [hx0, hxa, hxa.trans hab.le, not_lt.mpr hxa]
        · by_cases hxb : x ≤ b <;> simp [hx0, hxa, lt_of_not_ge hxa, hxb]
      · simp [hx0, show ¬(b / (n + 2 : ℝ) < x) by linarith]
    rw [hdiff_eq, norm_neg, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one,
      one_mul, ENNReal.toReal_ofNat, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (fun _ (hx : _ ∈ Ioc _ _) ↦ hx.1), Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ha_pos.le, ← Real.sqrt_eq_rpow]
    have hlt : b / (n + 2 : ℝ) < ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : b < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN
      have h2 : (N : ℝ) ≤ n + 2 := by exact_mod_cast (hn.trans (by omega))
      nlinarith
    exact (Real.sqrt_lt_sqrt ha_pos.le hlt).trans_eq (Real.sqrt_sq hε.le)
  apply top_unique; rw [← hd]
  refine Submodule.topologicalClosure_minimal _ ?_ hClosed; rw [Submodule.span_le]
  rintro g ⟨s, ⟨a, b, rfl⟩, rfl⟩
  rcases le_or_gt b (max a 0) with hle | hgt
  · have hz : indicatorConstLp (μ := saoHalfLineMeasure) 2 (s := Ioc a b)
        measurableSet_Ioc (hfin (Ioc a b) ⟨a, b, rfl⟩) (1 : ℝ) = 0 := by
      apply norm_eq_zero.mp
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def,
        Measure.restrict_apply measurableSet_Ioc]
      have hemp : Ioc a b ∩ Ioi 0 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
        exact fun ⟨hax, hxb⟩ hx0 ↦
          not_lt.mpr hle (max_lt (lt_of_lt_of_le hax hxb) (lt_of_lt_of_le hx0 hxb))
      simp [hemp]
    rw [hz]; exact M.zero_mem
  · have heq : indicatorConstLp (μ := saoHalfLineMeasure) 2 (s := Ioc a b)
        measurableSet_Ioc (hfin (Ioc a b) ⟨a, b, rfl⟩) (1 : ℝ) =
        indicatorConstLp 2 (s := Ioc (max a 0) b) measurableSet_Ioc
          (saoHalfLineMeasure_Ioc_ne_top (max a 0) b) (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (μ := saoHalfLineMeasure) (p := 2) (s := Ioc a b)
          (hs := measurableSet_Ioc) (hμs := hfin (Ioc a b) ⟨a, b, rfl⟩) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (μ := saoHalfLineMeasure) (p := 2) (s := Ioc (max a 0) b)
          (hs := measurableSet_Ioc) (hμs := saoHalfLineMeasure_Ioc_ne_top _ b) (c := (1 : ℝ)),
        ae_restrict_mem measurableSet_Ioi] with x h1 h2 (hx0 : 0 < x)
      rw [h1, h2]; by_cases hax : a < x <;> by_cases hxb : x ≤ b <;> simp [hax, hx0, hxb]
    rw [heq]; rcases le_or_gt a 0 with ha0 | ha0
    · rw [max_eq_right ha0] at hgt ⊢; exact hzero_mem hgt
    · rw [max_eq_left ha0.le] at hgt ⊢
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, b, ha0, hgt, rfl⟩)

private def saoBumpIoc {a b ε : ℝ} (_hab : a < b) (hε : 0 < ε) (h2ε : 2 * ε < b - a) :
    ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2 - ε, (b - a) / 2, by linarith, by linarith⟩

private lemma saoBumpIoc_mem_saoFormCore (w : WithTop ℝ) {a b ε : ℝ}
    (ha : 0 < a) (hab : a < b) (hε : 0 < ε) (h2ε : 2 * ε < b - a) :
    (saoBumpIoc hab hε h2ε : ℝ → ℝ) ∈ saoFormCore w := by
  let η := saoBumpIoc hab hε h2ε
  refine ⟨η.contDiff (n := (⊤ : ℕ∞)), η.hasCompactSupport, fun _ ↦ η.zero_of_le_dist ?_⟩
  rw [Real.dist_eq, show η.rOut = (b - a) / 2 from rfl,
    abs_of_neg (by linarith : 0 - (a + b) / 2 < 0)]; linarith

private lemma tendsto_saoBumpIoc_indicatorConstLp {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (φ : ℕ → ℝ → ℝ) (hφ : ∀ w n, φ n ∈ saoFormCore w),
      Tendsto (fun n ↦ (memLp_of_mem_saoFormCore (hφ ⊤ n)).toLp (φ n)) atTop
        (𝓝 (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
          (saoHalfLineMeasure_Ioc_ne_top a b) 1)) := by
  let ε : ℕ → ℝ := fun n ↦ (b - a) / (4 * (n + 1 : ℝ))
  have hε (n : ℕ) : 0 < ε n := div_pos (sub_pos.mpr hab) (by positivity)
  have h2ε_eq (n : ℕ) : 2 * ε n = (b - a) / (2 * (n + 1 : ℝ)) := by
    dsimp only [ε]; field_simp; ring
  have h2ε (n : ℕ) : 2 * ε n < b - a := by
    rw [h2ε_eq n]; exact div_lt_self (sub_pos.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let φ : ℕ → ℝ → ℝ := fun n ↦ saoBumpIoc hab (hε n) (h2ε n)
  have hφ (w : WithTop ℝ) (n : ℕ) : φ n ∈ saoFormCore w :=
    saoBumpIoc_mem_saoFormCore w ha hab (hε n) (h2ε n)
  refine ⟨φ, hφ, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (2 * δ ^ 2))
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  let ind : SAOHalfLineL2 := indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
    (saoHalfLineMeasure_Ioc_ne_top a b) 1
  have hsq : ‖(memLp_of_mem_saoFormCore (hφ ⊤ n)).toLp (φ n) - ind‖ ^ 2 ≤ 2 * ε n := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae_diff : (((memLp_of_mem_saoFormCore (hφ ⊤ n)).toLp (φ n) - ind : SAOHalfLineL2) :
        ℝ → ℝ) =ᵐ[saoHalfLineMeasure] fun x ↦ φ n x - (Ioc a b).indicator (fun _ ↦ 1) x := by
      filter_upwards [Lp.coeFn_sub ((memLp_of_mem_saoFormCore (hφ ⊤ n)).toLp (φ n)) ind,
        (memLp_of_mem_saoFormCore (hφ ⊤ n)).coeFn_toLp,
        indicatorConstLp_coeFn (μ := saoHalfLineMeasure) (p := 2) (s := Ioc a b)
          (hs := measurableSet_Ioc) (hμs := saoHalfLineMeasure_Ioc_ne_top a b) (c := (1 : ℝ))]
        with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    let E : Set ℝ := Ioc a (a + ε n) ∪ Ioc (b - ε n) b
    have hEm : MeasurableSet E := measurableSet_Ioc.union measurableSet_Ioc
    have hEfin : saoHalfLineMeasure E ≠ ∞ :=
      ne_of_lt ((measure_mono (show E ⊆ Ioc a b from fun x hx ↦
        hx.elim (fun h ↦ ⟨h.1, by linarith [h.2, h2ε n, hε n]⟩)
          (fun h ↦ ⟨by linarith [h.1, h2ε n, hε n], h.2⟩))).trans_lt
        (lt_top_iff_ne_top.mpr (saoHalfLineMeasure_Ioc_ne_top a b)))
    calc ∫ x, ⟪((memLp_of_mem_saoFormCore (hφ ⊤ n)).toLp (φ n) - ind) x,
          ((memLp_of_mem_saoFormCore (hφ ⊤ n)).toLp (φ n) - ind) x⟫_ℝ ∂saoHalfLineMeasure
        ≤ ∫ x, E.indicator (fun _ : ℝ ↦ (1 : ℝ)) x ∂saoHalfLineMeasure := by
          refine integral_mono_ae (L2.integrable_inner _ _)
            ((integrable_indicator_iff hEm).mpr (integrableOn_const (hs := hEfin))) ?_
          filter_upwards [hae_diff] with x hx
          rw [RCLike.inner_apply, conj_trivial, hx]
          let η := saoBumpIoc hab (hε n) (h2ε n)
          have h01 : 0 ≤ η x ∧ η x ≤ 1 := ⟨η.nonneg, η.le_one⟩
          by_cases hxab : x ∈ Ioc a b
          · rw [Set.indicator_of_mem hxab]; by_cases hmid : x ∈ Icc (a + ε n) (b - ε n)
            · have hone : η x = 1 := η.one_of_mem_closedBall (by
                rw [Metric.mem_closedBall, Real.dist_eq, show η.rIn = (b - a) / 2 - ε n from rfl,
                  abs_le]; exact ⟨by linarith [hmid.1], by linarith [hmid.2]⟩)
              change (η x - 1) * (η x - 1) ≤ _; rw [hone, sub_self, mul_zero]
              exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
            · have hxE : x ∈ E := (lt_or_ge x (a + ε n)).elim (fun hlt ↦ Or.inl ⟨hxab.1, hlt.le⟩)
                fun hge ↦ Or.inr ⟨lt_of_not_ge fun hle ↦ hmid ⟨hge, hle⟩, hxab.2⟩
              rw [Set.indicator_of_mem hxE]
              change (η x - 1) * (η x - 1) ≤ 1; nlinarith [h01.1, h01.2]
          · rw [Set.indicator_of_notMem hxab]
            have hzero : η x = 0 := η.zero_of_le_dist (by
              rw [Real.dist_eq, show η.rOut = (b - a) / 2 from rfl]
              rcases le_or_gt x a with hxa | hxa
              · rw [abs_of_nonpos (by linarith)]; linarith
              · have hbx : b ≤ x := le_of_not_gt fun hxb ↦ hxab ⟨hxa, hxb.le⟩
                rw [abs_of_nonneg (by linarith)]; linarith)
            change (η x - 0) * (η x - 0) ≤ _; rw [hzero, sub_zero, mul_zero]
            exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      _ = saoHalfLineMeasure.real E := by
          rw [integral_indicator_const (1 : ℝ) hEm, smul_eq_mul, mul_one]
      _ ≤ 2 * ε n := by
          refine (measureReal_union_le (Ioc a (a + ε n)) (Ioc (b - ε n) b)).trans ?_
          have hm {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
              saoHalfLineMeasure.real (Ioc c d) = d - c := by
            rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
              inter_eq_left.mpr fun _ (hx : _ ∈ Ioc c d) ↦ lt_of_le_of_lt hc hx.1,
              Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
          linarith [hm ha.le (by linarith [hε n] : a ≤ a + ε n),
            hm (by linarith [h2ε n, hε n] : 0 ≤ b - ε n) (by linarith [hε n] : b - ε n ≤ b)]
  have hlt : 2 * ε n < δ ^ 2 := by
    rw [h2ε_eq n, div_lt_iff₀ (by positivity)]
    have h2 : b - a < (N : ℝ) * (2 * δ ^ 2) := (div_lt_iff₀ (by positivity)).mp hN
    have h3 : (N : ℝ) < n + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
    nlinarith [sq_pos_of_pos hδ]
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact (Real.sqrt_lt_sqrt (sq_nonneg _) (hsq.trans_lt hlt)).trans_eq (Real.sqrt_sq hδ.le)

/-- The canonical inclusion `saoToL2 w : SAOFormDomain w →L[ℝ] SAOHalfLineL2` has dense range. -/
theorem denseRange_saoToL2 (w : WithTop ℝ) : DenseRange (saoToL2 w) := by
  let R : Submodule ℝ SAOHalfLineL2 :=
    LinearMap.range (saoToL2 w : SAOFormDomain w →ₗ[ℝ] SAOHalfLineL2)
  have htop : R.topologicalClosure = ⊤ := by
    apply top_unique; rw [← dense_span_indicatorConstLp_Ioc_pos]
    refine Submodule.topologicalClosure_minimal _ ?_ R.isClosed_topologicalClosure
    rw [Submodule.span_le]; rintro g ⟨a, b, ha, hab, rfl⟩
    obtain ⟨φ, hφ, htend⟩ := tendsto_saoBumpIoc_indicatorConstLp ha hab
    refine R.isClosed_topologicalClosure.mem_of_tendsto htend (Eventually.of_forall fun n ↦
      R.le_topologicalClosure ⟨saoEmbedCore w (φ n) (hφ w n),
        MemLp.toLp_congr (memLp_of_mem_saoFormCore (hφ w n))
          (memLp_of_mem_saoFormCore (hφ ⊤ n)) Filter.EventuallyEq.rfl⟩)
  have hcoe : closure (Set.range (saoToL2 w)) = (R.topologicalClosure : Set SAOHalfLineL2) := by
    rw [Submodule.topologicalClosure_coe]; rfl
  rw [DenseRange, dense_iff_closure_eq, hcoe, htop, Submodule.top_coe]


end ProbabilityTheory
