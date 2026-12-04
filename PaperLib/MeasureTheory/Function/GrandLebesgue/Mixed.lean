module

public import PaperLib.MeasureTheory.Function.MixedLp

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow

/-!
# Anisotropic Mixed-Norm Grand Lebesgue Spaces

Given measure spaces `(α, μ)` and `(β, ν)` and a bivariate generating function
`τ : ℝ → ℝ → ℝ≥0∞` on `[1, ∞) × [1, ∞)`, the anisotropic (mixed-norm) Grand Lebesgue extended
seminorm `PaperLib.MeasureTheory.eMixedGrandLpNorm f τ μ ν` of `f : α × β → ε` is defined by
`⨆ (q ≥ 1) (r ≥ 1), ‖f‖_{q, r; μ × ν} / τ q r`, built directly on the iterated mixed Lebesgue
seminorm `MeasureTheory.eMixedLpNorm`.

Outside an admissible exponent region `s ⊆ [1, ∞) × [1, ∞)`, setting `τ q r = ∞` via
`PaperLib.MeasureTheory.mixedGrandGenOn` makes the quotient `‖f‖_{q, r} / τ q r` vanish
automatically, unifying open rectangles `(a₁, b₁) × (a₂, b₂)` and general domains without subtype
coercions.

## Main declarations

* `PaperLib.MeasureTheory.mixedGrandGenOn`, `PaperLib.MeasureTheory.IsMixedGrandGen`,
  `PaperLib.MeasureTheory.isMixedGrandGen_mixedGrandGenOn`.
* `PaperLib.MeasureTheory.eMixedGrandLpNorm`, `PaperLib.MeasureTheory.MemMixedGrandLp`,
  `PaperLib.MeasureTheory.mixedGrandLpNorm`, `PaperLib.MeasureTheory.mixedGrandLpSubmodule`.
* `PaperLib.MeasureTheory.eMixedGrandLpNorm_swap`,
  `PaperLib.MeasureTheory.memMixedGrandLp_swap_iff`,
  `PaperLib.MeasureTheory.eMixedGrandLpNorm_congr_ae`,
  `PaperLib.MeasureTheory.eMixedGrandLpNorm_add_le`,
  `PaperLib.MeasureTheory.eMixedGrandLpNorm_mono_enorm_ae`,
  `PaperLib.MeasureTheory.eMixedGrandLpNorm_mono_ae`.
* `PaperLib.MeasureTheory.eMixedGrandLpNorm_mixedGrandGenOn`,
  `PaperLib.MeasureTheory.eMixedGrandLpNorm_le_of_forall_le`,
  `PaperLib.MeasureTheory.eMixedLpNorm_le_eMixedGrandLpNorm_mul_of_ne_top`,
  `PaperLib.MeasureTheory.MemMixedGrandLp.memMixedLp_of_ne_top`,
  `PaperLib.MeasureTheory.MemMixedGrandLp.eMixedLpNorm_le`,
  `PaperLib.MeasureTheory.MemMixedGrandLp.mixedLpNorm_le`.
* `PaperLib.MeasureTheory.naturalMixedGrandGen`,
  `PaperLib.MeasureTheory.eMixedGrandLpNorm_naturalMixedGrandGen_le_one`,
  `PaperLib.MeasureTheory.memMixedGrandLp_naturalMixedGrandGen`,
  `PaperLib.MeasureTheory.eMixedGrandLpNorm_naturalMixedGrandGen_eq_one`,
  `PaperLib.MeasureTheory.mixedGrandLpNorm_naturalMixedGrandGen_eq_one`,
  `PaperLib.MeasureTheory.eMixedGrandLpNorm_prod_mul`.
* `PaperLib.MeasureTheory.mixedGrandSeparationWitness`,
  `PaperLib.MeasureTheory.mixedGrandSeparationGen`,
  `PaperLib.MeasureTheory.memMixedGrandLp_separationWitness`,
  `PaperLib.MeasureTheory.not_memMixedLp_two_four_separationWitness`.

## References

* A. Benedek, R. Panzone, *The space $L^p$, with mixed norm*, Duke Math. J. 28 (1961), 301–324,
  DOI: `10.1215/s0012-7094-61-02828-9`.
* T. Iwaniec, C. Sbordone, *On the integrability of the Jacobian under minimal hypotheses*,
  Arch. Rational Mech. Anal. 119 (1992), 129–143, DOI: `10.1007/bf00375119`.
* V. Kokilashvili, A. Meskhi, H. Rafeiro, S. Samko, *Integral Operators in Non-Standard Function
  Spaces*, Springer, 2016, DOI: `10.1007/978-3-319-21015-5`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section GeneratingFunction

/-- Extend a real-valued bivariate generating function `τ : ℝ → ℝ → ℝ` on an exponent region
`s : Set (ℝ × ℝ)` to `ℝ → ℝ → ℝ≥0∞` by setting `mixedGrandGenOn s τ q r = ENNReal.ofReal (τ q r)`
for `(q, r) ∈ s` and `∞` outside `s`. -/
@[expose] def mixedGrandGenOn (s : Set (ℝ × ℝ)) (τ : ℝ → ℝ → ℝ) (q r : ℝ) : ℝ≥0∞ := by
  classical
  exact if (q, r) ∈ s then ENNReal.ofReal (τ q r) else ∞

/-- Definitional unfolding of `PaperLib.MeasureTheory.mixedGrandGenOn`. -/
theorem mixedGrandGenOn_def (s : Set (ℝ × ℝ)) (τ : ℝ → ℝ → ℝ) (q r : ℝ) :
    mixedGrandGenOn s τ q r =
      @ite ℝ≥0∞ ((q, r) ∈ s) (Classical.propDecidable _) (ENNReal.ofReal (τ q r)) ∞ := rfl

@[simp]
theorem mixedGrandGenOn_of_mem {s : Set (ℝ × ℝ)} {τ : ℝ → ℝ → ℝ} {q r : ℝ}
    (h : (q, r) ∈ s) :
    mixedGrandGenOn s τ q r = ENNReal.ofReal (τ q r) := by
  rw [mixedGrandGenOn_def, ite_eq_left h]

@[simp]
theorem mixedGrandGenOn_of_notMem {s : Set (ℝ × ℝ)} {τ : ℝ → ℝ → ℝ} {q r : ℝ}
    (h : (q, r) ∉ s) :
    mixedGrandGenOn s τ q r = ∞ := by
  rw [mixedGrandGenOn_def, ite_eq_right h]

/-- `mixedGrandGenOn s τ q r` is nonzero whenever `τ q r` is strictly positive on `s`. -/
theorem mixedGrandGenOn_ne_zero {s : Set (ℝ × ℝ)} {τ : ℝ → ℝ → ℝ} {q r : ℝ}
    (h : (q, r) ∈ s → 0 < τ q r) :
    mixedGrandGenOn s τ q r ≠ 0 := by
  by_cases hmem : (q, r) ∈ s
  · simp [hmem, (ENNReal.ofReal_pos.2 (h hmem)).ne']
  · simp [hmem]

/-- `mixedGrandGenOn s τ q r` is finite (`≠ ∞`) if and only if `(q, r) ∈ s`. -/
theorem mixedGrandGenOn_ne_top_iff {s : Set (ℝ × ℝ)} {τ : ℝ → ℝ → ℝ} {q r : ℝ} :
    mixedGrandGenOn s τ q r ≠ ∞ ↔ (q, r) ∈ s := by
  by_cases hmem : (q, r) ∈ s <;> simp [hmem]

@[simp]
theorem mixedGrandGenOn_eq_top_iff {s : Set (ℝ × ℝ)} {τ : ℝ → ℝ → ℝ} {q r : ℝ} :
    mixedGrandGenOn s τ q r = ∞ ↔ (q, r) ∉ s := by
  by_cases hmem : (q, r) ∈ s <;> simp [hmem]

/-- Admissibility predicate for a bivariate mixed Grand Lebesgue generating function
`τ : ℝ → ℝ → ℝ≥0∞`: `τ` vanishes nowhere on `[1, ∞) × [1, ∞)` and is finite at least at one
exponent pair `(q, r)` with `1 ≤ q` and `1 ≤ r`. -/
@[expose] def IsMixedGrandGen (τ : ℝ → ℝ → ℝ≥0∞) : Prop :=
  (∀ q : ℝ, 1 ≤ q → ∀ r : ℝ, 1 ≤ r → τ q r ≠ 0) ∧
    ∃ q : ℝ, 1 ≤ q ∧ ∃ r : ℝ, 1 ≤ r ∧ τ q r ≠ ∞

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsMixedGrandGen`. -/
theorem isMixedGrandGen_def (τ : ℝ → ℝ → ℝ≥0∞) :
    IsMixedGrandGen τ ↔
      (∀ q : ℝ, 1 ≤ q → ∀ r : ℝ, 1 ≤ r → τ q r ≠ 0) ∧
        ∃ q : ℝ, 1 ≤ q ∧ ∃ r : ℝ, 1 ≤ r ∧ τ q r ≠ ∞ := Iff.rfl

@[grind =]
theorem isMixedGrandGen_iff {τ : ℝ → ℝ → ℝ≥0∞} :
    IsMixedGrandGen τ ↔
      (∀ q : ℝ, 1 ≤ q → ∀ r : ℝ, 1 ≤ r → τ q r ≠ 0) ∧
        ∃ q : ℝ, 1 ≤ q ∧ ∃ r : ℝ, 1 ≤ r ∧ τ q r ≠ ∞ := Iff.rfl

/-- `mixedGrandGenOn s τ` is an admissible mixed generating function when `s` contains at least
one pair `(q, r)` with `1 ≤ q` and `1 ≤ r` and `τ` is strictly positive on `s ∩ ([1, ∞) × [1, ∞))`.
-/
theorem isMixedGrandGen_mixedGrandGenOn {s : Set (ℝ × ℝ)} {τ : ℝ → ℝ → ℝ}
    (hs : ∃ q : ℝ, 1 ≤ q ∧ ∃ r : ℝ, 1 ≤ r ∧ (q, r) ∈ s)
    (hpos : ∀ q : ℝ, 1 ≤ q → ∀ r : ℝ, 1 ≤ r → (q, r) ∈ s → 0 < τ q r) :
    IsMixedGrandGen (mixedGrandGenOn s τ) := by
  refine ⟨fun q hq r hr ↦ mixedGrandGenOn_ne_zero (hpos q hq r hr), ?_⟩
  obtain ⟨q, hq, r, hr, hmem⟩ := hs
  exact ⟨q, hq, r, hr, mixedGrandGenOn_ne_top_iff.2 hmem⟩

end GeneratingFunction

section Defs

variable {α β ε : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace ε] [ENorm ε]

/-- The **anisotropic (mixed) Grand Lebesgue extended seminorm** `‖f‖_{Gτ; μ × ν} : ℝ≥0∞` of
`f : α × β → ε` with respect to `τ : ℝ → ℝ → ℝ≥0∞`, defined as the supremum over `1 ≤ q` and
`1 ≤ r` of `eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν / τ q r`. -/
@[expose]
def eMixedGrandLpNorm (f : α × β → ε) (τ : ℝ → ℝ → ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    ℝ≥0∞ :=
  ⨆ (q : ℝ) (_ : 1 ≤ q) (r : ℝ) (_ : 1 ≤ r),
    eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν / τ q r

/-- Membership in the **anisotropic (mixed) Grand Lebesgue space** `Gτ(μ × ν)`: `f` is
`μ.prod ν`-almost everywhere strongly measurable and `eMixedGrandLpNorm f τ μ ν < ∞`. -/
@[expose]
def MemMixedGrandLp (f : α × β → ε) (τ : ℝ → ℝ → ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    Prop :=
  AEStronglyMeasurable f (μ.prod ν) ∧ eMixedGrandLpNorm f τ μ ν < ∞

/-- The **real-valued anisotropic (mixed) Grand Lebesgue seminorm**
`(eMixedGrandLpNorm f τ μ ν).toReal`. This equals `0` whenever `eMixedGrandLpNorm f τ μ ν = ∞`. -/
@[expose]
def mixedGrandLpNorm (f : α × β → ε) (τ : ℝ → ℝ → ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    ℝ :=
  (eMixedGrandLpNorm f τ μ ν).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.eMixedGrandLpNorm`. -/
theorem eMixedGrandLpNorm_def (f : α × β → ε) (τ : ℝ → ℝ → ℝ≥0∞)
    (μ : Measure α) (ν : Measure β) :
    eMixedGrandLpNorm f τ μ ν =
      ⨆ (q : ℝ) (_ : 1 ≤ q) (r : ℝ) (_ : 1 ≤ r),
        eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν / τ q r := rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.MemMixedGrandLp`. -/
theorem memMixedGrandLp_def (f : α × β → ε) (τ : ℝ → ℝ → ℝ≥0∞)
    (μ : Measure α) (ν : Measure β) :
    MemMixedGrandLp f τ μ ν ↔
      AEStronglyMeasurable f (μ.prod ν) ∧ eMixedGrandLpNorm f τ μ ν < ∞ := Iff.rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.mixedGrandLpNorm`. -/
theorem mixedGrandLpNorm_def (f : α × β → ε) (τ : ℝ → ℝ → ℝ≥0∞)
    (μ : Measure α) (ν : Measure β) :
    mixedGrandLpNorm f τ μ ν = (eMixedGrandLpNorm f τ μ ν).toReal := rfl

@[simp, grind =]
theorem memMixedGrandLp_iff {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} :
    MemMixedGrandLp f τ μ ν ↔
      AEStronglyMeasurable f (μ.prod ν) ∧ eMixedGrandLpNorm f τ μ ν < ∞ := Iff.rfl

theorem MemMixedGrandLp.aestronglyMeasurable {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} (hf : MemMixedGrandLp f τ μ ν) :
    AEStronglyMeasurable f (μ.prod ν) := hf.1

theorem MemMixedGrandLp.eMixedGrandLpNorm_lt_top {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} (hf : MemMixedGrandLp f τ μ ν) :
    eMixedGrandLpNorm f τ μ ν < ∞ := hf.2

theorem MemMixedGrandLp.eMixedGrandLpNorm_ne_top {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} (hf : MemMixedGrandLp f τ μ ν) :
    eMixedGrandLpNorm f τ μ ν ≠ ∞ := hf.2.ne

/-- Coercion from the real-valued mixed Grand Lebesgue seminorm back to `ℝ≥0∞` under
`MemMixedGrandLp f τ μ ν`. -/
theorem ofReal_mixedGrandLpNorm {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} (hf : MemMixedGrandLp f τ μ ν) :
    ENNReal.ofReal (mixedGrandLpNorm f τ μ ν) = eMixedGrandLpNorm f τ μ ν :=
  ENNReal.ofReal_toReal hf.eMixedGrandLpNorm_ne_top

@[simp]
theorem mixedGrandLpNorm_nonneg (f : α × β → ε) (τ : ℝ → ℝ → ℝ≥0∞)
    (μ : Measure α) (ν : Measure β) :
    0 ≤ mixedGrandLpNorm f τ μ ν :=
  ENNReal.toReal_nonneg

/-- Rewriting `eMixedGrandLpNorm (f ∘ Prod.swap)` directly in terms of section `eLpNorm`s of
`f : β × α → ε`. -/
theorem eMixedGrandLpNorm_swap (f : β × α → ε) (τ : ℝ → ℝ → ℝ≥0∞)
    (μ : Measure α) (ν : Measure β) :
    eMixedGrandLpNorm (f ∘ Prod.swap) τ μ ν =
      ⨆ (q : ℝ) (_ : 1 ≤ q) (r : ℝ) (_ : 1 ≤ r),
        eLpNorm (fun t ↦ eLpNorm (fun x ↦ f (t, x)) (ENNReal.ofReal q) μ)
          (ENNReal.ofReal r) ν / τ q r := by
  simp only [eMixedGrandLpNorm_def, eMixedLpNorm_swap]

/-- Characterizing `MemMixedGrandLp (f ∘ Prod.swap) τ μ ν` via `ν.prod μ`-strong measurability
of `f : β × α → ε`. -/
theorem memMixedGrandLp_swap_iff {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : β × α → ε} {τ : ℝ → ℝ → ℝ≥0∞} :
    MemMixedGrandLp (f ∘ Prod.swap) τ μ ν ↔
      AEStronglyMeasurable f (ν.prod μ) ∧ eMixedGrandLpNorm (f ∘ Prod.swap) τ μ ν < ∞ :=
  ⟨fun ⟨hf, hlt⟩ ↦ ⟨hf.prod_swap, hlt⟩, fun ⟨hf, hlt⟩ ↦ ⟨hf.prod_swap, hlt⟩⟩

/-- Evaluating `eMixedGrandLpNorm` against `mixedGrandGenOn s τ` restricts the supremum to
exponent pairs `(q, r) ∈ s` with `1 ≤ q` and `1 ≤ r`. -/
theorem eMixedGrandLpNorm_mixedGrandGenOn (f : α × β → ε) (s : Set (ℝ × ℝ))
    (τ : ℝ → ℝ → ℝ) (μ : Measure α) (ν : Measure β) :
    eMixedGrandLpNorm f (mixedGrandGenOn s τ) μ ν =
      ⨆ (q : ℝ) (_ : 1 ≤ q) (r : ℝ) (_ : 1 ≤ r) (_ : (q, r) ∈ s),
        eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν / ENNReal.ofReal (τ q r) := by
  rw [eMixedGrandLpNorm_def]
  refine iSup_congr fun q ↦ iSup_congr fun _ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  by_cases hmem : (q, r) ∈ s <;> simp [hmem]

end Defs

section BasicProps

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

section Zero

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]

@[to_fun (attr := simp) eMixedGrandLpNorm_fun_zero]
theorem eMixedGrandLpNorm_zero (τ : ℝ → ℝ → ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    eMixedGrandLpNorm (0 : α × β → ε) τ μ ν = 0 := by
  simp [eMixedGrandLpNorm_def]

@[to_fun (attr := simp) mixedGrandLpNorm_fun_zero]
theorem mixedGrandLpNorm_zero (τ : ℝ → ℝ → ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    mixedGrandLpNorm (0 : α × β → ε) τ μ ν = 0 := by
  simp [mixedGrandLpNorm_def]

/-- The zero function belongs to `MemMixedGrandLp` for every generating function `τ`. -/
theorem MemMixedGrandLp.zero {τ : ℝ → ℝ → ℝ≥0∞} :
    MemMixedGrandLp (0 : α × β → ε) τ μ ν :=
  ⟨aestronglyMeasurable_zero, by simp⟩

/-- Pointwise zero function version of `PaperLib.MeasureTheory.MemMixedGrandLp.zero`. -/
theorem MemMixedGrandLp.zero' {τ : ℝ → ℝ → ℝ≥0∞} :
    MemMixedGrandLp (fun _ : α × β ↦ (0 : ε)) τ μ ν :=
  MemMixedGrandLp.zero

end Zero

section Congruence

variable {ε : Type*} [TopologicalSpace ε] [ENorm ε]

/-- `eMixedGrandLpNorm` is invariant under `μ.prod ν`-almost everywhere equality. -/
theorem eMixedGrandLpNorm_congr_ae [SFinite μ] [SFinite ν] {f g : α × β → ε}
    (hfg : f =ᵐ[μ.prod ν] g) (τ : ℝ → ℝ → ℝ≥0∞) :
    eMixedGrandLpNorm f τ μ ν = eMixedGrandLpNorm g τ μ ν := by
  simp only [eMixedGrandLpNorm_def, eMixedLpNorm_congr_ae hfg]

/-- `mixedGrandLpNorm` is invariant under `μ.prod ν`-almost everywhere equality. -/
theorem mixedGrandLpNorm_congr_ae [SFinite μ] [SFinite ν] {f g : α × β → ε}
    (hfg : f =ᵐ[μ.prod ν] g) (τ : ℝ → ℝ → ℝ≥0∞) :
    mixedGrandLpNorm f τ μ ν = mixedGrandLpNorm g τ μ ν := by
  simp only [mixedGrandLpNorm_def, eMixedGrandLpNorm_congr_ae hfg]

/-- `MemMixedGrandLp` is invariant under `μ.prod ν`-almost everywhere equality. -/
theorem memMixedGrandLp_congr_ae [SFinite μ] [SFinite ν] {f g : α × β → ε}
    (hfg : f =ᵐ[μ.prod ν] g) (τ : ℝ → ℝ → ℝ≥0∞) :
    MemMixedGrandLp f τ μ ν ↔ MemMixedGrandLp g τ μ ν := by
  simp only [memMixedGrandLp_iff, aestronglyMeasurable_congr hfg,
    eMixedGrandLpNorm_congr_ae hfg]

/-- Transfer `MemMixedGrandLp` across `μ.prod ν`-almost everywhere equality. -/
theorem MemMixedGrandLp.congr_ae [SFinite μ] [SFinite ν] {f g : α × β → ε}
    {τ : ℝ → ℝ → ℝ≥0∞} (hf : MemMixedGrandLp f τ μ ν) (hfg : f =ᵐ[μ.prod ν] g) :
    MemMixedGrandLp g τ μ ν :=
  (memMixedGrandLp_congr_ae hfg τ).1 hf

end Congruence

section Neg

variable {E : Type*} [NormedAddCommGroup E]

@[simp]
theorem eMixedGrandLpNorm_neg (f : α × β → E) (τ : ℝ → ℝ → ℝ≥0∞)
    (μ : Measure α) (ν : Measure β) :
    eMixedGrandLpNorm (-f) τ μ ν = eMixedGrandLpNorm f τ μ ν := by
  simp only [eMixedGrandLpNorm_def, eMixedLpNorm_neg]

@[simp]
theorem mixedGrandLpNorm_neg (f : α × β → E) (τ : ℝ → ℝ → ℝ≥0∞)
    (μ : Measure α) (ν : Measure β) :
    mixedGrandLpNorm (-f) τ μ ν = mixedGrandLpNorm f τ μ ν := by
  simp [mixedGrandLpNorm_def]

/-- `MemMixedGrandLp` is closed under negation. -/
theorem MemMixedGrandLp.neg {f : α × β → E} {τ : ℝ → ℝ → ℝ≥0∞}
    (hf : MemMixedGrandLp f τ μ ν) :
    MemMixedGrandLp (-f) τ μ ν :=
  ⟨hf.1.neg, by simpa using hf.2⟩

theorem memMixedGrandLp_neg_iff {f : α × β → E} {τ : ℝ → ℝ → ℝ≥0∞} :
    MemMixedGrandLp (-f) τ μ ν ↔ MemMixedGrandLp f τ μ ν :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, MemMixedGrandLp.neg⟩

end Neg

section SMul

/-- Submultiplicativity of `eMixedGrandLpNorm` under scalar multiplication in a `NormedRing`. -/
theorem eMixedGrandLpNorm_const_smul_le [SFinite μ] [SFinite ν] {𝕜 E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]
    (c : 𝕜) {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) (τ : ℝ → ℝ → ℝ≥0∞) :
    eMixedGrandLpNorm (c • f) τ μ ν ≤ ‖c‖ₑ * eMixedGrandLpNorm f τ μ ν := by
  rw [eMixedGrandLpNorm_def, eMixedGrandLpNorm_def]
  simp_rw [ENNReal.mul_iSup, ← mul_div_assoc]
  refine iSup₂_mono fun q _ ↦ iSup₂_mono fun r _ ↦ ?_
  gcongr
  exact eMixedLpNorm_const_smul_le c hf (ENNReal.ofReal q) (ENNReal.ofReal r)

/-- Homogeneity of `eMixedGrandLpNorm` under scalar multiplication over a `NormedDivisionRing`. -/
theorem eMixedGrandLpNorm_const_smul [SFinite μ] [SFinite ν] {𝕜 E : Type*}
    [NormedDivisionRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) (τ : ℝ → ℝ → ℝ≥0∞) :
    eMixedGrandLpNorm (c • f) τ μ ν = ‖c‖ₑ * eMixedGrandLpNorm f τ μ ν := by
  rw [eMixedGrandLpNorm_def, eMixedGrandLpNorm_def]
  simp_rw [ENNReal.mul_iSup, ← mul_div_assoc, eMixedLpNorm_const_smul c hf]

/-- Homogeneity of `mixedGrandLpNorm` under scalar multiplication over a `NormedDivisionRing`. -/
theorem mixedGrandLpNorm_const_smul [SFinite μ] [SFinite ν] {𝕜 E : Type*}
    [NormedDivisionRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) (τ : ℝ → ℝ → ℝ≥0∞) :
    mixedGrandLpNorm (c • f) τ μ ν = ‖c‖ * mixedGrandLpNorm f τ μ ν := by
  simp only [mixedGrandLpNorm_def, eMixedGrandLpNorm_const_smul c hf τ, ENNReal.toReal_mul,
    toReal_eNorm]

/-- `MemMixedGrandLp` is closed under scalar multiplication. -/
theorem MemMixedGrandLp.const_smul [SFinite μ] [SFinite ν] {𝕜 E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]
    {f : α × β → E} {τ : ℝ → ℝ → ℝ≥0∞} (hf : MemMixedGrandLp f τ μ ν) (c : 𝕜) :
    MemMixedGrandLp (c • f) τ μ ν :=
  ⟨hf.1.const_smul c,
    (eMixedGrandLpNorm_const_smul_le c hf.1 τ).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)⟩

end SMul

section Triangle

/-- Triangle inequality (Minkowski inequality) for `eMixedGrandLpNorm`, assuming `f + g` is
almost-everywhere strongly measurable on `μ.prod ν`. -/
theorem eMixedGrandLpNorm_add_le [SFinite μ] [SFinite ν] {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] [ContinuousAdd ε] {f g : α × β → ε}
    (hfg : AEStronglyMeasurable (f + g) (μ.prod ν)) (τ : ℝ → ℝ → ℝ≥0∞) :
    eMixedGrandLpNorm (f + g) τ μ ν ≤
      eMixedGrandLpNorm f τ μ ν + eMixedGrandLpNorm g τ μ ν := by
  rw [eMixedGrandLpNorm_def]
  refine iSup₂_le fun q hq ↦ iSup₂_le fun r hr ↦ ?_
  calc eMixedLpNorm (f + g) (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν / τ q r
      ≤ (eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν +
          eMixedLpNorm g (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν) / τ q r := by
        gcongr
        exact eMixedLpNorm_add_le (ENNReal.one_le_ofReal.2 hq) (ENNReal.one_le_ofReal.2 hr) hfg
    _ = eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν / τ q r +
          eMixedLpNorm g (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν / τ q r :=
        ENNReal.add_div
    _ ≤ eMixedGrandLpNorm f τ μ ν + eMixedGrandLpNorm g τ μ ν := by
        rw [eMixedGrandLpNorm_def, eMixedGrandLpNorm_def]
        exact add_le_add
          (le_iSup₂_of_le q hq (le_iSup₂_of_le r hr le_rfl))
          (le_iSup₂_of_le q hq (le_iSup₂_of_le r hr le_rfl))

/-- `MemMixedGrandLp` is closed under addition. -/
theorem MemMixedGrandLp.add [SFinite μ] [SFinite ν] {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] [ContinuousAdd ε] {f g : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    (hf : MemMixedGrandLp f τ μ ν) (hg : MemMixedGrandLp g τ μ ν) :
    MemMixedGrandLp (f + g) τ μ ν :=
  ⟨hf.1.add hg.1,
    (eMixedGrandLpNorm_add_le (hf.1.add hg.1) τ).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

/-- `MemMixedGrandLp` is closed under subtraction. -/
theorem MemMixedGrandLp.sub [SFinite μ] [SFinite ν] {E : Type*} [NormedAddCommGroup E]
    {f g : α × β → E} {τ : ℝ → ℝ → ℝ≥0∞}
    (hf : MemMixedGrandLp f τ μ ν) (hg : MemMixedGrandLp g τ μ ν) :
    MemMixedGrandLp (f - g) τ μ ν := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Real-valued triangle inequality for `mixedGrandLpNorm`. -/
theorem mixedGrandLpNorm_add_le [SFinite μ] [SFinite ν] {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] [ContinuousAdd ε] {f g : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    (hf : MemMixedGrandLp f τ μ ν) (hg : MemMixedGrandLp g τ μ ν) :
    mixedGrandLpNorm (f + g) τ μ ν ≤ mixedGrandLpNorm f τ μ ν + mixedGrandLpNorm g τ μ ν := by
  rw [mixedGrandLpNorm_def, mixedGrandLpNorm_def, mixedGrandLpNorm_def,
    ← ENNReal.toReal_add hf.eMixedGrandLpNorm_ne_top hg.eMixedGrandLpNorm_ne_top]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hf.eMixedGrandLpNorm_ne_top, hg.eMixedGrandLpNorm_ne_top⟩)
    (eMixedGrandLpNorm_add_le (hf.1.add hg.1) τ)

/-- Functions in `MemMixedGrandLp · τ μ ν` form a `𝕜`-submodule of `α × β → E`. -/
@[expose]
def mixedGrandLpSubmodule (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (τ : ℝ → ℝ → ℝ≥0∞)
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] : Submodule 𝕜 (α × β → E) where
  carrier := {f | MemMixedGrandLp f τ μ ν}
  zero_mem' := MemMixedGrandLp.zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

end Triangle

section Monotonicity

/-- Pointwise almost-everywhere `enorm` monotonicity of `eMixedGrandLpNorm`. -/
theorem eMixedGrandLpNorm_mono_enorm_ae [SFinite μ] [SFinite ν] {ε ε' : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace ε'] [ENorm ε']
    {f : α × β → ε} {g : α × β → ε'} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hfg : ∀ᵐ z ∂μ.prod ν, ‖f z‖ₑ ≤ ‖g z‖ₑ) (τ : ℝ → ℝ → ℝ≥0∞) :
    eMixedGrandLpNorm f τ μ ν ≤ eMixedGrandLpNorm g τ μ ν := by
  rw [eMixedGrandLpNorm_def, eMixedGrandLpNorm_def]
  refine iSup₂_mono fun q _ ↦ iSup₂_mono fun r _ ↦ ?_
  gcongr
  exact eMixedLpNorm_mono_enorm_ae hf hfg (ENNReal.ofReal q) (ENNReal.ofReal r)

/-- Pointwise almost-everywhere norm monotonicity of `eMixedGrandLpNorm`. -/
theorem eMixedGrandLpNorm_mono_ae [SFinite μ] [SFinite ν] {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : α × β → E} {g : α × β → F}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hfg : ∀ᵐ z ∂μ.prod ν, ‖f z‖ ≤ ‖g z‖)
    (τ : ℝ → ℝ → ℝ≥0∞) :
    eMixedGrandLpNorm f τ μ ν ≤ eMixedGrandLpNorm g τ μ ν :=
  eMixedGrandLpNorm_mono_enorm_ae hf (by simpa only [eNorm_le_iff_norm_le] using hfg) τ

/-- Lattice domination in `MemMixedGrandLp` via extended norms. -/
theorem MemMixedGrandLp.of_le_enorm [SFinite μ] [SFinite ν] {ε ε' : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace ε'] [ENorm ε']
    {f : α × β → ε} {g : α × β → ε'} {τ : ℝ → ℝ → ℝ≥0∞}
    (hg : MemMixedGrandLp g τ μ ν) (hf : AEStronglyMeasurable f (μ.prod ν))
    (hfg : ∀ᵐ z ∂μ.prod ν, ‖f z‖ₑ ≤ ‖g z‖ₑ) :
    MemMixedGrandLp f τ μ ν :=
  ⟨hf, (eMixedGrandLpNorm_mono_enorm_ae hf hfg τ).trans_lt hg.2⟩

/-- Lattice domination in `MemMixedGrandLp` via norms. -/
theorem MemMixedGrandLp.of_le [SFinite μ] [SFinite ν] {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : α × β → E} {g : α × β → F} {τ : ℝ → ℝ → ℝ≥0∞}
    (hg : MemMixedGrandLp g τ μ ν) (hf : AEStronglyMeasurable f (μ.prod ν))
    (hfg : ∀ᵐ z ∂μ.prod ν, ‖f z‖ ≤ ‖g z‖) :
    MemMixedGrandLp f τ μ ν :=
  ⟨hf, (eMixedGrandLpNorm_mono_ae hf hfg τ).trans_lt hg.2⟩

end Monotonicity

section ExtractionBounds

section ENormBounds

variable {ε : Type*} [TopologicalSpace ε] [ENorm ε]

/-- Upper-bound characterization for `eMixedGrandLpNorm`: `eMixedGrandLpNorm f τ μ ν ≤ C` iff
each weighted mixed `L^{q, r}` ratio is at most `C` for `1 ≤ q` and `1 ≤ r`. -/
theorem eMixedGrandLpNorm_le_iff {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {C : ℝ≥0∞} :
    eMixedGrandLpNorm f τ μ ν ≤ C ↔
      ∀ q : ℝ, 1 ≤ q → ∀ r : ℝ, 1 ≤ r →
        eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν / τ q r ≤ C := by
  simp [eMixedGrandLpNorm_def]

private lemma div_le_eMixedGrandLpNorm {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν / τ q r ≤
      eMixedGrandLpNorm f τ μ ν :=
  (eMixedGrandLpNorm_le_iff.1 le_rfl) q hq r hr

/-- Bound `eMixedGrandLpNorm f τ μ ν ≤ C` for `C ≠ ∞` from multiplicative mixed `L^{q, r}` bounds
at all exponent pairs `(q, r)` with `1 ≤ q`, `1 ≤ r`, and `τ q r ≠ ∞`. -/
theorem eMixedGrandLpNorm_le_of_forall_le {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ q : ℝ, 1 ≤ q → ∀ r : ℝ, 1 ≤ r → τ q r ≠ ∞ →
      eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν ≤ C * τ q r) :
    eMixedGrandLpNorm f τ μ ν ≤ C := by
  rw [eMixedGrandLpNorm_le_iff]
  intro q hq r hr
  rcases eq_or_ne (τ q r) ∞ with htop | htop
  · simp [htop]
  · exact (ENNReal.div_le_iff_le_mul (.inr hC) (.inl htop)).2 (h q hq r hr htop)

/-- Extract the mixed `L^{q, r}` bound `‖f‖_{q, r} ≤ ‖f‖_{Gτ} * τ q r` at any exponent pair
`(q, r)` with `1 ≤ q`, `1 ≤ r`, `τ q r ≠ 0`, and `τ q r ≠ ∞`. -/
theorem eMixedLpNorm_le_eMixedGrandLpNorm_mul_of_ne_top {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {q r : ℝ}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (h0 : τ q r ≠ 0) (htop : τ q r ≠ ∞) :
    eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν ≤
      eMixedGrandLpNorm f τ μ ν * τ q r :=
  (ENNReal.div_le_iff_le_mul (.inl h0) (.inl htop)).1 (div_le_eMixedGrandLpNorm hq hr)

private lemma eMixedLpNorm_eq_zero_of_tau_eq_zero {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} (hf : MemMixedGrandLp f τ μ ν)
    {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (h0 : τ q r = 0) :
    eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν = 0 := by
  by_contra hne
  have hle := div_le_eMixedGrandLpNorm (f := f) (τ := τ) (μ := μ) (ν := ν) hq hr
  rw [h0, ENNReal.div_zero hne] at hle
  exact hf.2.not_ge (top_le_iff.2 (top_le_iff.1 hle))

/-- Any `f ∈ Gτ(μ × ν)` belongs to `L^{q, r}(μ × ν)` at every exponent pair `(q, r)` with
`1 ≤ q`, `1 ≤ r`, and `τ q r ≠ ∞`. -/
theorem MemMixedGrandLp.memMixedLp_of_ne_top {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} (hf : MemMixedGrandLp f τ μ ν)
    {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (htop : τ q r ≠ ∞) :
    MemMixedLp f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν := by
  refine ⟨hf.1, ?_⟩
  rcases eq_or_ne (τ q r) 0 with h0 | h0
  · simp [eMixedLpNorm_eq_zero_of_tau_eq_zero hf hq hr h0]
  · exact (eMixedLpNorm_le_eMixedGrandLpNorm_mul_of_ne_top hq hr h0 htop).trans_lt
      (ENNReal.mul_lt_top hf.2 (lt_top_iff_ne_top.2 htop))

/-- Real-valued extraction bound `mixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν ≤
mixedGrandLpNorm f τ μ ν * (τ q r).toReal` for `f ∈ Gτ(μ × ν)`, `1 ≤ q`, `1 ≤ r`, and
`τ q r ≠ ∞`. -/
theorem MemMixedGrandLp.mixedLpNorm_le {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} (hf : MemMixedGrandLp f τ μ ν)
    {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (htop : τ q r ≠ ∞) :
    mixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν ≤
      mixedGrandLpNorm f τ μ ν * (τ q r).toReal := by
  rw [mixedLpNorm_def, mixedGrandLpNorm_def]
  rcases eq_or_ne (τ q r) 0 with h0 | h0
  · simp [eMixedLpNorm_eq_zero_of_tau_eq_zero hf hq hr h0, h0]
  · rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eMixedGrandLpNorm_ne_top htop)
      (eMixedLpNorm_le_eMixedGrandLpNorm_mul_of_ne_top hq hr h0 htop)

end ENormBounds

section ContinuousENormBounds

/-- Unconditional mixed `L^{q, r}` extraction bound `‖f‖_{q, r} ≤ ‖f‖_{Gτ} * τ q r` for
`f ∈ Gτ(μ × ν)` across **all** `1 ≤ q` and `1 ≤ r` (including `τ q r = 0` and `τ q r = ∞`),
provided `τ` is finite at least at one point `(q₀, r₀) ∈ [1, ∞) × [1, ∞)`. -/
theorem MemMixedGrandLp.eMixedLpNorm_le [SFinite μ] [SFinite ν] {ε : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] {f : α × β → ε} {τ : ℝ → ℝ → ℝ≥0∞}
    (hf : MemMixedGrandLp f τ μ ν)
    (hsupp : ∃ q₀ : ℝ, 1 ≤ q₀ ∧ ∃ r₀ : ℝ, 1 ≤ r₀ ∧ τ q₀ r₀ ≠ ∞)
    {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν ≤
      eMixedGrandLpNorm f τ μ ν * τ q r := by
  rcases eq_or_ne (τ q r) 0 with h0 | h0
  · simp [eMixedLpNorm_eq_zero_of_tau_eq_zero hf hq hr h0]
  rcases eq_or_ne (τ q r) ∞ with htop | htop
  · rcases eq_or_ne (eMixedGrandLpNorm f τ μ ν) 0 with hG0 | hG0
    · obtain ⟨q₀, hq₀, r₀, hr₀, htop₀⟩ := hsupp
      have hdiv₀ :
          eMixedLpNorm f (ENNReal.ofReal q₀) (ENNReal.ofReal r₀) μ ν / τ q₀ r₀ = 0 :=
        nonpos_iff_eq_zero.1 ((div_le_eMixedGrandLpNorm hq₀ hr₀).trans hG0.le)
      have hnorm₀ : eMixedLpNorm f (ENNReal.ofReal q₀) (ENNReal.ofReal r₀) μ ν = 0 :=
        (ENNReal.div_eq_zero_iff.1 hdiv₀).resolve_right htop₀
      have hp₀ : ENNReal.ofReal q₀ ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
      have hs₀ : ENNReal.ofReal r₀ ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
      rw [eMixedLpNorm_def] at hnorm₀
      have hsec₀ : (fun t ↦ eLpNorm (fun x ↦ f (x, t)) (ENNReal.ofReal q₀) μ) =ᵐ[ν] 0 :=
        (eLpNorm_eq_zero_iff hs₀).1 hnorm₀
      have hsec : (fun t ↦ eLpNorm (fun x ↦ f (x, t)) (ENNReal.ofReal q) μ) =ᵐ[ν] 0 := by
        filter_upwards [hf.1.prodMk_right, hsec₀] with t ht ht0
        have hen0 : eLpNorm (fun x ↦ ‖f (x, t)‖ₑ) (ENNReal.ofReal q₀) μ = 0 := by
          rwa [eLpNorm_eNorm _ ht]
        have hae0 : (fun x ↦ ‖f (x, t)‖ₑ) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp₀).1 hen0
        refine nonpos_iff_eq_zero.1 ?_
        calc eLpNorm (fun x ↦ f (x, t)) (ENNReal.ofReal q) μ
            ≤ eLpNorm (fun _ : α ↦ (0 : ℝ≥0∞)) (ENNReal.ofReal q) μ := by
              refine eLpNorm_mono_eNorm_ae ht ?_
              filter_upwards [hae0] with x hx
              simp [hx]
          _ = 0 := eLpNorm_zero
      rw [eMixedLpNorm_def, eLpNorm_eq_zero_of_ae_zero hsec]
      exact zero_le
    · rw [htop, ENNReal.mul_top hG0]
      exact le_top
  · exact eMixedLpNorm_le_eMixedGrandLpNorm_mul_of_ne_top hq hr h0 htop

end ContinuousENormBounds

end ExtractionBounds

end BasicProps

section NaturalAndTensor

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

section NaturalGen

variable {ε : Type*} [TopologicalSpace ε] [ENorm ε]

/-- The **natural mixed generating function** of `f : α × β → ε` on an exponent region
`s : Set (ℝ × ℝ)`, equal to `eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν` for
`(q, r) ∈ s` and `∞` outside `s`. -/
@[expose]
def naturalMixedGrandGen (s : Set (ℝ × ℝ)) (f : α × β → ε) (μ : Measure α) (ν : Measure β)
    (q r : ℝ) : ℝ≥0∞ := by
  classical
  exact if (q, r) ∈ s then eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν else ∞

/-- Definitional unfolding of `PaperLib.MeasureTheory.naturalMixedGrandGen`. -/
theorem naturalMixedGrandGen_def (s : Set (ℝ × ℝ)) (f : α × β → ε)
    (μ : Measure α) (ν : Measure β) (q r : ℝ) :
    naturalMixedGrandGen s f μ ν q r =
      @ite ℝ≥0∞ ((q, r) ∈ s) (Classical.propDecidable _)
        (eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν) ∞ := rfl

@[simp]
theorem naturalMixedGrandGen_of_mem {s : Set (ℝ × ℝ)} {f : α × β → ε}
    {μ : Measure α} {ν : Measure β} {q r : ℝ} (h : (q, r) ∈ s) :
    naturalMixedGrandGen s f μ ν q r =
      eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν := by
  rw [naturalMixedGrandGen_def, ite_eq_left h]

@[simp]
theorem naturalMixedGrandGen_of_notMem {s : Set (ℝ × ℝ)} {f : α × β → ε}
    {μ : Measure α} {ν : Measure β} {q r : ℝ} (h : (q, r) ∉ s) :
    naturalMixedGrandGen s f μ ν q r = ∞ := by
  rw [naturalMixedGrandGen_def, ite_eq_right h]

/-- With respect to its natural mixed generating function on any region `s`, the mixed Grand
Lebesgue extended seminorm of `f` is at most `1`. -/
theorem eMixedGrandLpNorm_naturalMixedGrandGen_le_one (s : Set (ℝ × ℝ)) (f : α × β → ε)
    (μ : Measure α) (ν : Measure β) :
    eMixedGrandLpNorm f (naturalMixedGrandGen s f μ ν) μ ν ≤ 1 := by
  rw [eMixedGrandLpNorm_le_iff]
  intro q _ r _
  by_cases hmem : (q, r) ∈ s
  · rw [naturalMixedGrandGen_of_mem hmem]
    exact ENNReal.div_self_le_one
  · simp [hmem]

/-- Every `μ.prod ν`-almost everywhere strongly measurable function belongs to the mixed Grand
Lebesgue space associated with its natural mixed generating function on `s`. -/
theorem memMixedGrandLp_naturalMixedGrandGen (s : Set (ℝ × ℝ)) {f : α × β → ε}
    (hf : AEStronglyMeasurable f (μ.prod ν)) :
    MemMixedGrandLp f (naturalMixedGrandGen s f μ ν) μ ν :=
  ⟨hf, (eMixedGrandLpNorm_naturalMixedGrandGen_le_one s f μ ν).trans_lt ENNReal.one_lt_top⟩

end NaturalGen

section NaturalGenNormed

private lemma eMixedLpNorm_eq_zero_iff_ae_zero [SFinite μ] [SFinite ν] {E : Type*}
    [NormedAddCommGroup E] {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν))
    {q r : ℝ≥0∞} (hq : q ≠ 0) (hr : r ≠ 0) :
    eMixedLpNorm f q r μ ν = 0 ↔ f =ᵐ[μ.prod ν] 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hmk : f =ᵐ[μ.prod ν] hf.mk f := hf.ae_eq_mk
    rw [eMixedLpNorm_congr_ae hmk q r, eMixedLpNorm_def] at h0
    have hsec : (fun t ↦ eLpNorm (fun x ↦ hf.mk f (x, t)) q μ) =ᵐ[ν] 0 :=
      (eLpNorm_eq_zero_iff hr).1 h0
    have hae_ae : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, (hf.mk f ∘ Prod.swap) (t, x) = 0 := by
      filter_upwards [hsec] with t ht
      exact (eLpNorm_eq_zero_iff hq).1 ht
    have hmeas_set : MeasurableSet {z : β × α | (hf.mk f ∘ Prod.swap) z = 0} := by
      have heq : {z : β × α | (hf.mk f ∘ Prod.swap) z = 0} =
          (fun z : β × α ↦ ‖(hf.mk f ∘ Prod.swap) z‖ₑ) ⁻¹' {(0 : ℝ≥0∞)} := by
        ext z; simp
      rw [heq]
      exact (hf.stronglyMeasurable_mk.comp_measurable measurable_swap).eNorm
        (measurableSet_singleton 0)
    have hswap_zero : (hf.mk f ∘ Prod.swap) =ᵐ[ν.prod μ] 0 :=
      (Measure.ae_prod_iff_ae_ae hmeas_set).2 hae_ae
    have hmk_zero : hf.mk f =ᵐ[μ.prod ν] 0 :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap_zero
    exact hmk.trans hmk_zero
  · rw [eMixedLpNorm_congr_ae h0 q r, eMixedLpNorm_zero]

/-- For a non-almost-everywhere-zero function `f : α × β → E` belonging to `L^{q, r}(μ × ν)` on a
nonempty region `s ⊆ [1, ∞) × [1, ∞)`, `naturalMixedGrandGen s f μ ν` is an admissible mixed
generating function. -/
theorem isMixedGrandGen_naturalMixedGrandGen [SFinite μ] [SFinite ν] {E : Type*}
    [NormedAddCommGroup E] {s : Set (ℝ × ℝ)} {f : α × β → E}
    (hs : s.Nonempty) (hge : ∀ z ∈ s, 1 ≤ z.1 ∧ 1 ≤ z.2)
    (hne : ¬ f =ᵐ[μ.prod ν] 0)
    (hmem : ∀ z ∈ s, MemMixedLp f (ENNReal.ofReal z.1) (ENNReal.ofReal z.2) μ ν) :
    IsMixedGrandGen (naturalMixedGrandGen s f μ ν) := by
  obtain ⟨z₀, hz₀⟩ := hs
  have hf : AEStronglyMeasurable f (μ.prod ν) := (hmem z₀ hz₀).aestronglyMeasurable
  refine ⟨fun q hq r hr ↦ ?_, z₀.1, (hge z₀ hz₀).1, z₀.2, (hge z₀ hz₀).2, ?_⟩
  · by_cases hqr : (q, r) ∈ s
    · rw [naturalMixedGrandGen_of_mem hqr]
      have hp : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
      have hp' : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
      exact fun h0 ↦ hne ((eMixedLpNorm_eq_zero_iff_ae_zero hf hp hp').1 h0)
    · simp [hqr]
  · rw [naturalMixedGrandGen_of_mem (Prod.eta z₀ ▸ hz₀)]
    exact (hmem z₀ hz₀).eMixedLpNorm_ne_top

/-- Exact unit-norm normalization `eMixedGrandLpNorm f (naturalMixedGrandGen s f μ ν) μ ν = 1`
when `s ⊆ [1, ∞) × [1, ∞)` is nonempty, `¬ f =ᵐ[μ.prod ν] 0`, and `f ∈ L^{q, r}(μ × ν)` on `s`. -/
theorem eMixedGrandLpNorm_naturalMixedGrandGen_eq_one [SFinite μ] [SFinite ν] {E : Type*}
    [NormedAddCommGroup E] {s : Set (ℝ × ℝ)} {f : α × β → E}
    (hs : s.Nonempty) (hge : ∀ z ∈ s, 1 ≤ z.1 ∧ 1 ≤ z.2)
    (hne : ¬ f =ᵐ[μ.prod ν] 0)
    (hmem : ∀ z ∈ s, MemMixedLp f (ENNReal.ofReal z.1) (ENNReal.ofReal z.2) μ ν) :
    eMixedGrandLpNorm f (naturalMixedGrandGen s f μ ν) μ ν = 1 := by
  refine le_antisymm (eMixedGrandLpNorm_naturalMixedGrandGen_le_one s f μ ν) ?_
  obtain ⟨⟨q, r⟩, hqr⟩ := hs
  obtain ⟨hq, hr⟩ := hge (q, r) hqr
  have hf_qr := hmem (q, r) hqr
  have hp : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hp' : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have h0 : eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν ≠ 0 :=
    fun hz ↦ hne ((eMixedLpNorm_eq_zero_iff_ae_zero hf_qr.1 hp hp').1 hz)
  calc (1 : ℝ≥0∞)
      = eMixedLpNorm f (ENNReal.ofReal q) (ENNReal.ofReal r) μ ν /
          naturalMixedGrandGen s f μ ν q r := by
        rw [naturalMixedGrandGen_of_mem hqr, ENNReal.div_self h0 hf_qr.eMixedLpNorm_ne_top]
    _ ≤ eMixedGrandLpNorm f (naturalMixedGrandGen s f μ ν) μ ν :=
        (eMixedGrandLpNorm_le_iff.1 le_rfl) q hq r hr

/-- Real-valued unit-norm normalization `mixedGrandLpNorm f (naturalMixedGrandGen s f μ ν) μ ν = 1`
when `s ⊆ [1, ∞) × [1, ∞)` is nonempty, `¬ f =ᵐ[μ.prod ν] 0`, and `f ∈ L^{q, r}(μ × ν)` on `s`. -/
theorem mixedGrandLpNorm_naturalMixedGrandGen_eq_one [SFinite μ] [SFinite ν] {E : Type*}
    [NormedAddCommGroup E] {s : Set (ℝ × ℝ)} {f : α × β → E}
    (hs : s.Nonempty) (hge : ∀ z ∈ s, 1 ≤ z.1 ∧ 1 ≤ z.2)
    (hne : ¬ f =ᵐ[μ.prod ν] 0)
    (hmem : ∀ z ∈ s, MemMixedLp f (ENNReal.ofReal z.1) (ENNReal.ofReal z.2) μ ν) :
    mixedGrandLpNorm f (naturalMixedGrandGen s f μ ν) μ ν = 1 := by
  rw [mixedGrandLpNorm_def, eMixedGrandLpNorm_naturalMixedGrandGen_eq_one hs hge hne hmem,
    ENNReal.toReal_one]

end NaturalGenNormed

section TensorProduct

/-- Tensor-product factorization of `eMixedGrandLpNorm` for `(x, t) ↦ v t • u x` against a
product generating function `(q, r) ↦ ψ₁ q * ψ₂ r` with `ψ₁ q ≠ 0` and `ψ₂ r ≠ 0` on `[1, ∞)`. -/
theorem eMixedGrandLpNorm_prod_smul {𝕜 E : Type*} [NormedDivisionRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] {u : α → E} {v : β → 𝕜}
    (hv : AEStronglyMeasurable v ν) {ψ₁ ψ₂ : ℝ → ℝ≥0∞}
    (hψ₁ : ∀ q : ℝ, 1 ≤ q → ψ₁ q ≠ 0) (hψ₂ : ∀ r : ℝ, 1 ≤ r → ψ₂ r ≠ 0) :
    eMixedGrandLpNorm (fun z : α × β ↦ v z.2 • u z.1) (fun q r ↦ ψ₁ q * ψ₂ r) μ ν =
      (⨆ (q : ℝ) (_ : 1 ≤ q), eLpNorm u (ENNReal.ofReal q) μ / ψ₁ q) *
        (⨆ (r : ℝ) (_ : 1 ≤ r), eLpNorm v (ENNReal.ofReal r) ν / ψ₂ r) := by
  rw [eMixedGrandLpNorm_def]
  simp_rw [ENNReal.iSup_mul, ENNReal.mul_iSup]
  refine iSup_congr fun q ↦ iSup_congr fun hq ↦ iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  rw [eMixedLpNorm_prod_smul hv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (.inl (hψ₁ q hq)) (.inr (hψ₂ r hr))]
  ac_rfl

/-- Tensor-product factorization of `eMixedGrandLpNorm` for a scalar product
`z ↦ u z.1 * v z.2` against `(q, r) ↦ ψ₁ q * ψ₂ r` with `ψ₁ q ≠ 0` and `ψ₂ r ≠ 0` on `[1, ∞)`. -/
theorem eMixedGrandLpNorm_prod_mul {𝕜 : Type*} [NormedField 𝕜] {u : α → 𝕜} {v : β → 𝕜}
    (hv : AEStronglyMeasurable v ν) {ψ₁ ψ₂ : ℝ → ℝ≥0∞}
    (hψ₁ : ∀ q : ℝ, 1 ≤ q → ψ₁ q ≠ 0) (hψ₂ : ∀ r : ℝ, 1 ≤ r → ψ₂ r ≠ 0) :
    eMixedGrandLpNorm (fun z : α × β ↦ u z.1 * v z.2) (fun q r ↦ ψ₁ q * ψ₂ r) μ ν =
      (⨆ (q : ℝ) (_ : 1 ≤ q), eLpNorm u (ENNReal.ofReal q) μ / ψ₁ q) *
        (⨆ (r : ℝ) (_ : 1 ≤ r), eLpNorm v (ENNReal.ofReal r) ν / ψ₂ r) := by
  have h := eMixedGrandLpNorm_prod_smul (μ := μ) (u := u) (v := v) hv hψ₁ hψ₂
  simpa only [smul_eq_mul, mul_comm (v _)] using h

end TensorProduct

end NaturalAndTensor

section Witnesses

/-- Anisotropic tensor-power separation witness `f(x, t) = x^{-1/2} t^{-1/4}` on
`(0, 1) × (0, 1)`, belonging to the mixed Grand Lebesgue space on `(1, 2) × (1, 4)` with blowup
weight `(2 - q)^{-1/q} (4 - r)^{-1/r}` while failing to belong to the endpoint space `L^{2, 4}`. -/
@[expose]
def mixedGrandSeparationWitness (z : ℝ × ℝ) : ℝ :=
  z.1 ^ (-1 / 2 : ℝ) * z.2 ^ (-1 / 4 : ℝ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.mixedGrandSeparationWitness`. -/
theorem mixedGrandSeparationWitness_def :
    mixedGrandSeparationWitness = fun z : ℝ × ℝ ↦ z.1 ^ (-1 / 2 : ℝ) * z.2 ^ (-1 / 4 : ℝ) := rfl

@[simp, grind =]
theorem mixedGrandSeparationWitness_apply (z : ℝ × ℝ) :
    mixedGrandSeparationWitness z = z.1 ^ (-1 / 2 : ℝ) * z.2 ^ (-1 / 4 : ℝ) := rfl

/-- Anisotropic Iwaniec–Sbordone generating function on `(1, 2) × (1, 4)` with independent
endpoint blowups `(2 - q)^{-1/q} * (4 - r)^{-1/r}`. -/
@[expose]
def mixedGrandSeparationGen : ℝ → ℝ → ℝ≥0∞ :=
  mixedGrandGenOn (Ioo 1 2 ×ˢ Ioo 1 4)
    (fun q r ↦ (2 - q) ^ (-1 / q) * (4 - r) ^ (-1 / r))

/-- Definitional unfolding of `PaperLib.MeasureTheory.mixedGrandSeparationGen`. -/
theorem mixedGrandSeparationGen_def :
    mixedGrandSeparationGen =
      mixedGrandGenOn (Ioo 1 2 ×ˢ Ioo 1 4)
        (fun q r ↦ (2 - q) ^ (-1 / q) * (4 - r) ^ (-1 / r)) := rfl

/-- `mixedGrandSeparationGen` is an admissible mixed Grand Lebesgue generating function. -/
theorem isMixedGrandGen_mixedGrandSeparationGen :
    IsMixedGrandGen mixedGrandSeparationGen := by
  rw [mixedGrandSeparationGen_def]
  refine isMixedGrandGen_mixedGrandGenOn ⟨3 / 2, by norm_num, 2, by norm_num, by norm_num⟩ ?_
  intro q _ r _ hmem
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.2 hmem.1.2) _)
    (Real.rpow_pos_of_pos (sub_pos.2 hmem.2.2) _)

private lemma eLpNorm_rpow_neg_inv_restrict_Ioo_le {m p : ℝ} (hm : 1 ≤ m)
    (hp : p ∈ Ioo 1 m) :
    eLpNorm (fun x : ℝ ↦ x ^ (-1 / m)) (ENNReal.ofReal p) (volume.restrict (Ioo 0 1)) ≤
      ENNReal.ofReal m * ENNReal.ofReal ((m - p) ^ (-1 / p)) := by
  set μ : Measure ℝ := volume.restrict (Ioo 0 1)
  set u : ℝ → ℝ := fun x ↦ x ^ (-1 / m)
  have hm_pos : 0 < m := by linarith
  have hp_pos : 0 < p := by linarith [hp.1]
  have hsub_pos : 0 < m - p := sub_pos.2 hp.2
  have hap : (1 / m) * (ENNReal.ofReal p).toReal < 1 := by
    rw [ENNReal.toReal_ofReal hp_pos.le, one_div_mul_eq_div, div_lt_one hm_pos]
    exact hp.2
  have hu : MemLp u (ENNReal.ofReal p) μ := by
    simpa [u, μ, neg_div] using TauCeti.memLp_rpow_neg_restrict_Ioo
      (a := 1 / m) (c := 1) (p := ENNReal.ofReal p) one_pos ENNReal.ofReal_ne_top hap
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hlp : lpNorm u (ENNReal.ofReal p) μ = (m / (m - p)) ^ (1 / p) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal h0 ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, ‖u x‖ ^ p = ∫ x in Ioo (0 : ℝ) 1, x ^ (-p / m) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le]
      congr 1
      ring
    have hexp_gt : -1 < -p / m := by
      rw [neg_div, neg_lt_neg_iff, div_lt_one hm_pos]
      exact hp.2
    have hexp_pos : 0 < -p / m + 1 := by linarith
    have hint : ∫ x in Ioo (0 : ℝ) 1, x ^ (-p / m) = m / (m - p) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (.inl hexp_gt), Real.one_rpow, Real.zero_rpow hexp_pos.ne', sub_zero]
      have hden : -p / m + 1 = (m - p) / m := by
        field_simp [hm_pos.ne']
        ring
      rw [hden, div_div_eq_mul_div, one_mul]
    rw [hcongr, hint, one_div]
  have hle_real : lpNorm u (ENNReal.ofReal p) μ ≤ m * (m - p) ^ (-1 / p) := by
    rw [hlp, div_eq_mul_inv, Real.mul_rpow hm_pos.le (inv_nonneg.2 hsub_pos.le),
      Real.inv_rpow hsub_pos.le, ← Real.rpow_neg hsub_pos.le, neg_div]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hsub_pos.le _)
    have hinv_le : 1 / p ≤ 1 := (div_le_one hp_pos).2 hp.1.le
    simpa using Real.rpow_le_rpow_of_exponent_le hm hinv_le
  rw [← ENNReal.ofReal_toReal hu.eLpNorm_ne_top, toReal_eLpNorm, ← ENNReal.ofReal_mul hm_pos.le]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- Positive non-vacuity witness: `mixedGrandSeparationWitness` belongs to the anisotropic Grand
Lebesgue space `G(mixedGrandSeparationGen)` on `(0, 1) × (0, 1)`. -/
theorem memMixedGrandLp_separationWitness :
    MemMixedGrandLp mixedGrandSeparationWitness mixedGrandSeparationGen
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hmeas : AEStronglyMeasurable mixedGrandSeparationWitness (μ.prod μ) :=
    (by fun_prop : Measurable fun z : ℝ × ℝ ↦
      z.1 ^ (-1 / 2 : ℝ) * z.2 ^ (-1 / 4 : ℝ)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hle : eMixedGrandLpNorm mixedGrandSeparationWitness mixedGrandSeparationGen μ μ ≤ 8 := by
    refine eMixedGrandLpNorm_le_of_forall_le (by simp) fun q _ r _ htop ↦ ?_
    rw [mixedGrandSeparationGen_def] at htop ⊢
    have hmem : (q, r) ∈ Ioo (1 : ℝ) 2 ×ˢ Ioo (1 : ℝ) 4 := mixedGrandGenOn_ne_top_iff.1 htop
    rw [mixedGrandGenOn_of_mem hmem]
    set u₁ : ℝ → ℝ := fun x ↦ x ^ (-1 / 2 : ℝ)
    set u₂ : ℝ → ℝ := fun t ↦ t ^ (-1 / 4 : ℝ)
    have hu₂_meas : AEStronglyMeasurable u₂ μ := (by fun_prop : Measurable u₂).aestronglyMeasurable
    rw [mixedGrandSeparationWitness_def,
      eMixedLpNorm_prod_mul (u := u₁) (v := u₂) hu₂_meas]
    have h1 := eLpNorm_rpow_neg_inv_restrict_Ioo_le (m := 2) (by norm_num) hmem.1
    have h2 := eLpNorm_rpow_neg_inv_restrict_Ioo_le (m := 4) (by norm_num) hmem.2
    have hsub1 : 0 ≤ (2 - q) ^ (-1 / q) := Real.rpow_nonneg (sub_pos.2 hmem.1.2).le _
    calc eLpNorm u₁ (ENNReal.ofReal q) μ * eLpNorm u₂ (ENNReal.ofReal r) μ
        ≤ (ENNReal.ofReal 2 * ENNReal.ofReal ((2 - q) ^ (-1 / q))) *
            (ENNReal.ofReal 4 * ENNReal.ofReal ((4 - r) ^ (-1 / r))) := by gcongr
      _ = (ENNReal.ofReal 2 * ENNReal.ofReal 4) *
            (ENNReal.ofReal ((2 - q) ^ (-1 / q)) * ENNReal.ofReal ((4 - r) ^ (-1 / r))) := by
          ac_rfl
      _ = 8 * ENNReal.ofReal ((2 - q) ^ (-1 / q) * (4 - r) ^ (-1 / r)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hsub1]
          norm_num
  exact hle.trans_lt (by simp)

/-- Endpoint sharpness witness: `mixedGrandSeparationWitness` fails to belong to the endpoint
mixed-norm Lebesgue space `L^{2, 4}` on `(0, 1) × (0, 1)`. -/
theorem not_memMixedLp_two_four_separationWitness :
    ¬ MemMixedLp mixedGrandSeparationWitness 2 4
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  set u₁ : ℝ → ℝ := fun x ↦ x ^ (-1 / 2 : ℝ)
  set u₂ : ℝ → ℝ := fun t ↦ t ^ (-1 / 4 : ℝ)
  have hu₁_meas : AEStronglyMeasurable u₁ μ := (by fun_prop : Measurable u₁).aestronglyMeasurable
  have hu₂_meas : AEStronglyMeasurable u₂ μ := (by fun_prop : Measurable u₂).aestronglyMeasurable
  have hu₂_pos : eLpNorm u₂ 4 μ ≠ 0 := by
    intro h0
    have hae := (eLpNorm_eq_zero_iff (by norm_num)).1 h0
    have hnull : μ (Ioo 0 1) = 0 := by
      refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.1 hae)
      have hpos : 0 < u₂ t := Real.rpow_pos_of_pos ht.1 _
      simp [hpos.ne']
    have hvol : μ (Ioo 0 1) = 1 := by simp [μ]
    simp [hvol] at hnull
  have hu₁_top : eLpNorm u₁ 2 μ = ∞ := by
    by_contra hne
    have hmem : MemLp u₁ 2 μ := lt_top_iff_ne_top.2 hne
    have hint : IntegrableOn (fun x : ℝ ↦ ‖u₁ x‖ ^ (2 : ℝ)) (Ioo 0 1) :=
      (integrable_norm_rpow_iff hu₁_meas (by norm_num) ENNReal.ofNat_ne_top).2 hmem
    have hint' : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 1) := by
      refine (integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ioo).1 hint
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le]
      norm_num
    have hiff := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) one_pos).1 hint'
    linarith
  intro hmem
  have hlt := hmem.eMixedLpNorm_lt_top
  rw [mixedGrandSeparationWitness_def,
    eMixedLpNorm_prod_mul (u := u₁) (v := u₂) hu₂_meas 2 4, hu₁_top,
    ENNReal.top_mul hu₂_pos] at hlt
  exact (lt_self_iff_false ∞).1 hlt

end Witnesses

end PaperLib.MeasureTheory
