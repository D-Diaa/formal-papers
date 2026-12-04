/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import PaperLib.MeasureTheory.Integral.PettisLCS

import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Pettis Integration Against Complex Measures

We develop weak measurability, weak integrability, weak integrals in the algebraic bidual
$(E')^*$, whole-space Pettis integrals, and Pettis integrability and vector measures for maps
$f : X \to E$ into a complex locally convex topological vector space $E$ with respect to a complex
measure $\mu$ on $X$, proved under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.IsComplexWeaklyMeasurable`,
  `PaperLib.MeasureTheory.IsComplexWeaklyIntegrable`,
  `PaperLib.MeasureTheory.complexWeakIntegralDual`,
  `PaperLib.MeasureTheory.HasComplexPettisIntegral`,
  `PaperLib.MeasureTheory.complexPettisIntegral`,
  `PaperLib.MeasureTheory.IsComplexPettisIntegrable`,
  `PaperLib.MeasureTheory.complexPettisVectorMeasure`

## Main results

- `PaperLib.MeasureTheory.isComplexWeaklyIntegrable_iff_isLCSWeaklyIntegrable_variation`,
  `PaperLib.MeasureTheory.IsComplexPettisIntegrable.indicator`,
  `PaperLib.MeasureTheory.isComplexPettisIntegrable_const`,
  `PaperLib.MeasureTheory.isComplexPettisIntegrable_dirac`,
  `PaperLib.MeasureTheory.complexPettisIntegral_dirac`,
  `PaperLib.MeasureTheory.complexPettisVectorMeasure_union`

## References

- B. J. Pettis, *On integration in vector spaces*, Trans. Amer. Math. Soc. **44** (1938), 277–304.
- J. Diestel and J. J. Uhl, *Vector Measures*, Mathematical Surveys 15, AMS, 1977.
- G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley, 1999.
-/

public section

open Filter Set

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section ComplexMeasure

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- A map $f : X \to E$ into a complex topological vector space $E$ is weakly measurable with
respect to a complex measure $\mu$ if it is weakly measurable with respect to $|\mu|$. -/
@[expose]
def IsComplexWeaklyMeasurable (f : X → E) (μ : ComplexMeasure X) : Prop :=
  IsLCSWeaklyMeasurable ℂ f μ.variation

/-- Unfolding equivalence for `IsComplexWeaklyMeasurable`. -/
@[grind =] lemma isComplexWeaklyMeasurable_iff {f : X → E} {μ : ComplexMeasure X} :
    IsComplexWeaklyMeasurable f μ ↔ IsLCSWeaklyMeasurable ℂ f μ.variation :=
  Iff.rfl

/-- Every continuous map from a topological space with measurable open sets into a complex
topological vector space $E$ is weakly measurable with respect to any complex measure $\mu$. -/
lemma Continuous.isComplexWeaklyMeasurable [TopologicalSpace X] [OpensMeasurableSpace X]
    {f : X → E} (hf : Continuous f) (μ : ComplexMeasure X) :
    IsComplexWeaklyMeasurable f μ :=
  PaperLib.MeasureTheory.Continuous.isLCSWeaklyMeasurable hf μ.variation

/-- Multiplying a complex weakly measurable map by the indicator of a measurable set preserves
complex weak measurability. -/
lemma IsComplexWeaklyMeasurable.indicator {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyMeasurable f μ) {s : Set X} (hs : MeasurableSet s) :
    IsComplexWeaklyMeasurable (s.indicator f) μ :=
  IsLCSWeaklyMeasurable.indicator hf hs

/-- Complex weak measurability is invariant under $|\mu|$-a.e. equality. -/
lemma IsComplexWeaklyMeasurable.congr_ae {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyMeasurable f μ) (hfg : f =ᵐ[μ.variation] g) :
    IsComplexWeaklyMeasurable g μ :=
  IsLCSWeaklyMeasurable.congr_ae hf hfg

/-- A map $f : X \to E$ into a complex topological vector space $E$ is weakly integrable with
respect to a complex measure $\mu$ if $\varphi \circ f$ is $\mu$-integrable for every
$\varphi \in E'$. -/
@[expose]
def IsComplexWeaklyIntegrable (f : X → E) (μ : ComplexMeasure X) : Prop :=
  ∀ φ : StrongDual ℂ E, μ.Integrable (fun x ↦ φ (f x))

/-- Unfolding equivalence for `IsComplexWeaklyIntegrable`. -/
@[grind =] lemma isComplexWeaklyIntegrable_iff {f : X → E} {μ : ComplexMeasure X} :
    IsComplexWeaklyIntegrable f μ ↔ ∀ φ : StrongDual ℂ E, μ.Integrable (fun x ↦ φ (f x)) :=
  Iff.rfl

/-- Every complex-measure weakly integrable map is complex-measure weakly measurable. -/
lemma IsComplexWeaklyIntegrable.isComplexWeaklyMeasurable {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) : IsComplexWeaklyMeasurable f μ :=
  fun φ ↦ (hf φ).aemeasurable

/-- `IsComplexWeaklyIntegrable f μ` is equivalent to `IsLCSWeaklyIntegrable ℂ f μ.variation`. -/
theorem isComplexWeaklyIntegrable_iff_isLCSWeaklyIntegrable_variation {f : X → E}
    {μ : ComplexMeasure X} :
    IsComplexWeaklyIntegrable f μ ↔ IsLCSWeaklyIntegrable ℂ f μ.variation :=
  Iff.rfl

/-- The sum of two complex-measure weakly integrable maps is complex-measure weakly integrable. -/
lemma IsComplexWeaklyIntegrable.add {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) (hg : IsComplexWeaklyIntegrable g μ) :
    IsComplexWeaklyIntegrable (f + g) μ :=
  IsLCSWeaklyIntegrable.add hf hg

/-- Scaling a complex-measure weakly integrable map by $c \in \mathbb{C}$ preserves weak
integrability. -/
lemma IsComplexWeaklyIntegrable.const_smul {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) (c : ℂ) :
    IsComplexWeaklyIntegrable (fun x ↦ c • f x) μ :=
  IsLCSWeaklyIntegrable.const_smul hf c

/-- Negation preserves complex-measure weak integrability. -/
lemma IsComplexWeaklyIntegrable.neg {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) :
    IsComplexWeaklyIntegrable (-f) μ :=
  IsLCSWeaklyIntegrable.neg hf

/-- The difference of two complex-measure weakly integrable maps is complex-measure weakly
integrable. -/
lemma IsComplexWeaklyIntegrable.sub {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) (hg : IsComplexWeaklyIntegrable g μ) :
    IsComplexWeaklyIntegrable (f - g) μ :=
  IsLCSWeaklyIntegrable.sub hf hg

/-- Every constant map $X \to E$ is weakly integrable with respect to any complex measure $\mu$
(since $\mu.\mathrm{variation}$ is finite). -/
lemma isComplexWeaklyIntegrable_const (v : E) (μ : ComplexMeasure X) :
    IsComplexWeaklyIntegrable (fun _ : X ↦ v) μ :=
  isLCSWeaklyIntegrable_const v

/-- Multiplying a vector $v \in E$ by a $\mu$-integrable scalar function $g : X \to \mathbb{C}$
yields a complex-measure weakly integrable map. -/
lemma isComplexWeaklyIntegrable_smul_const {g : X → ℂ} {μ : ComplexMeasure X}
    (hg : μ.Integrable g) (v : E) :
    IsComplexWeaklyIntegrable (fun x ↦ g x • v) μ :=
  isLCSWeaklyIntegrable_smul_const hg v

/-- Multiplying a complex-measure weakly integrable map by the indicator of a measurable set
preserves weak integrability. -/
lemma IsComplexWeaklyIntegrable.indicator {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) {s : Set X} (hs : MeasurableSet s) :
    IsComplexWeaklyIntegrable (s.indicator f) μ :=
  IsLCSWeaklyIntegrable.indicator hf hs

/-- Composing a complex-measure weakly integrable map with a continuous $\mathbb{C}$-linear map
preserves weak integrability. -/
lemma IsComplexWeaklyIntegrable.comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) (T : E →L[ℂ] F) :
    IsComplexWeaklyIntegrable (fun x ↦ T (f x)) μ :=
  IsLCSWeaklyIntegrable.comp_continuousLinearMap hf T

/-- Complex-measure weak integrability is invariant under $|\mu|$-a.e. equality. -/
lemma IsComplexWeaklyIntegrable.congr_ae {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) (hfg : f =ᵐ[μ.variation] g) :
    IsComplexWeaklyIntegrable g μ :=
  IsLCSWeaklyIntegrable.congr_ae hf hfg

/-- The weak integral functional in $(E')^*$ against a complex measure $\mu$, sending
$\varphi \in E'$ to $\int^{\mathrm{v}}_X \varphi(f(x))\,d\mu(x)$ when
`IsComplexWeaklyIntegrable f μ`, and $0$ otherwise. -/
noncomputable def complexWeakIntegralDual (f : X → E) (μ : ComplexMeasure X) :
    Module.Dual ℂ (StrongDual ℂ E) := by
  classical
  exact if hf : IsComplexWeaklyIntegrable f μ then
    { toFun := fun φ ↦ ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
      map_add' := fun φ ψ ↦ VectorMeasure.integral_fun_add (hf φ) (hf ψ)
      map_smul' := fun c φ ↦ by
        simpa only [smul_apply, smul_eq_mul, RingHom.id_apply] using
          VectorMeasure.integral_const_mul μ c (fun x ↦ φ (f x)) }
  else 0

/-- Evaluating `complexWeakIntegralDual f μ` at $\varphi \in E'$ for a complex-measure weakly
integrable map $f$ gives $\int^{\mathrm{v}}_X \varphi(f(x))\,d\mu(x)$. -/
@[grind =] lemma complexWeakIntegralDual_apply {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) (φ : StrongDual ℂ E) :
    complexWeakIntegralDual f μ φ = ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  simp only [complexWeakIntegralDual, hf, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]

/-- Uniqueness of `complexWeakIntegralDual f μ`. -/
lemma complexWeakIntegralDual_unique {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) {Λ : Module.Dual ℂ (StrongDual ℂ E)}
    (hΛ : ∀ φ : StrongDual ℂ E, Λ φ = ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) :
    Λ = complexWeakIntegralDual f μ :=
  LinearMap.ext fun φ ↦ (hΛ φ).trans (complexWeakIntegralDual_apply hf φ).symm

/-- When $f$ is not complex-measure weakly integrable, `complexWeakIntegralDual f μ` defaults to
$0$. -/
lemma complexWeakIntegralDual_eq_zero_of_not {f : X → E} {μ : ComplexMeasure X}
    (hf : ¬ IsComplexWeaklyIntegrable f μ) :
    complexWeakIntegralDual f μ = 0 := by
  classical
  simp only [complexWeakIntegralDual, hf, ↓reduceDIte]

/-- The complex-measure weak integral functional of the zero map is $0$. -/
@[simp] lemma complexWeakIntegralDual_zero (μ : ComplexMeasure X) :
    complexWeakIntegralDual (0 : X → E) μ = 0 :=
  LinearMap.ext fun φ ↦ by
    have h0 : IsComplexWeaklyIntegrable (0 : X → E) μ := isLCSWeaklyIntegrable_zero μ.variation
    rw [complexWeakIntegralDual_apply h0]
    simp

/-- Additivity of `complexWeakIntegralDual` on complex-measure weakly integrable maps. -/
lemma complexWeakIntegralDual_add {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) (hg : IsComplexWeaklyIntegrable g μ) :
    complexWeakIntegralDual (f + g) μ =
      complexWeakIntegralDual f μ + complexWeakIntegralDual g μ :=
  LinearMap.ext fun φ ↦ by
    rw [complexWeakIntegralDual_apply (hf.add hg), LinearMap.add_apply,
      complexWeakIntegralDual_apply hf, complexWeakIntegralDual_apply hg]
    simpa only [Pi.add_apply, map_add] using VectorMeasure.integral_fun_add (hf φ) (hg φ)

/-- Scalar homogeneity of `complexWeakIntegralDual` on complex-measure weakly integrable maps. -/
lemma complexWeakIntegralDual_const_smul {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) (c : ℂ) :
    complexWeakIntegralDual (fun x ↦ c • f x) μ = c • complexWeakIntegralDual f μ :=
  LinearMap.ext fun φ ↦ by
    rw [complexWeakIntegralDual_apply (hf.const_smul c), LinearMap.smul_apply,
      complexWeakIntegralDual_apply hf]
    simpa only [map_smul, smul_eq_mul] using
      VectorMeasure.integral_const_mul μ c (fun x ↦ φ (f x))

/-- Negation identity for `complexWeakIntegralDual` on complex-measure weakly integrable maps. -/
lemma complexWeakIntegralDual_neg {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) :
    complexWeakIntegralDual (-f) μ = -complexWeakIntegralDual f μ :=
  LinearMap.ext fun φ ↦ by
    rw [complexWeakIntegralDual_apply hf.neg, LinearMap.neg_apply,
      complexWeakIntegralDual_apply hf]
    simpa only [Pi.neg_apply, map_neg] using
      VectorMeasure.integral_fun_neg μ (ContinuousLinearMap.mul ℝ ℂ) (fun x ↦ φ (f x))

/-- Subtraction identity for `complexWeakIntegralDual` on complex-measure weakly integrable maps. -/
lemma complexWeakIntegralDual_sub {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) (hg : IsComplexWeaklyIntegrable g μ) :
    complexWeakIntegralDual (f - g) μ =
      complexWeakIntegralDual f μ - complexWeakIntegralDual g μ :=
  LinearMap.ext fun φ ↦ by
    rw [complexWeakIntegralDual_apply (hf.sub hg), LinearMap.sub_apply,
      complexWeakIntegralDual_apply hf, complexWeakIntegralDual_apply hg]
    simpa only [Pi.sub_apply, map_sub] using VectorMeasure.integral_fun_sub (hf φ) (hg φ)

/-- `complexWeakIntegralDual` is invariant under $|\mu|$-a.e. equality. -/
lemma complexWeakIntegralDual_congr_ae {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) (hfg : f =ᵐ[μ.variation] g) :
    complexWeakIntegralDual f μ = complexWeakIntegralDual g μ :=
  LinearMap.ext fun φ ↦ by
    rw [complexWeakIntegralDual_apply hf, complexWeakIntegralDual_apply (hf.congr_ae hfg)]
    exact VectorMeasure.integral_congr_ae (hfg.mono fun _ hx ↦ congr_arg φ hx)

/-- Composing a complex-measure weakly integrable map with a continuous $\mathbb{C}$-linear map $T$
dualizes `complexWeakIntegralDual` by precomposition with $T$. -/
lemma complexWeakIntegralDual_comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexWeaklyIntegrable f μ) (T : E →L[ℂ] F) (ψ : StrongDual ℂ F) :
    complexWeakIntegralDual (fun x ↦ T (f x)) μ ψ = complexWeakIntegralDual f μ (ψ.comp T) := by
  rw [complexWeakIntegralDual_apply (hf.comp_continuousLinearMap T),
    complexWeakIntegralDual_apply hf]
  rfl

/-- A map $f : X \to E$ has a Pettis integral over $X$ with respect to a complex measure $\mu$ if
it is weakly $\mu$-integrable and `complexWeakIntegralDual f μ` lies in the range of
$\iota_E : E \to (E')^*$. -/
@[expose]
def HasComplexPettisIntegral (f : X → E) (μ : ComplexMeasure X) : Prop :=
  IsComplexWeaklyIntegrable f μ ∧
    complexWeakIntegralDual f μ ∈ LinearMap.range (PaperLib.LocallyConvex.evalInAlgebraicBidual ℂ E)

/-- Unfolding equivalence for `HasComplexPettisIntegral`. -/
@[grind =] lemma hasComplexPettisIntegral_iff {f : X → E} {μ : ComplexMeasure X} :
    HasComplexPettisIntegral f μ ↔
      IsComplexWeaklyIntegrable f μ ∧
        complexWeakIntegralDual f μ ∈
          LinearMap.range (PaperLib.LocallyConvex.evalInAlgebraicBidual ℂ E) :=
  Iff.rfl

/-- Characterization of `HasComplexPettisIntegral f μ` via existence of $y \in E$ satisfying
$\varphi(y) = \int^{\mathrm{v}}_X \varphi(f)\,d\mu$ for every $\varphi \in E'$. -/
theorem hasComplexPettisIntegral_iff_exists {f : X → E} {μ : ComplexMeasure X} :
    HasComplexPettisIntegral f μ ↔
      IsComplexWeaklyIntegrable f μ ∧
        ∃ y : E, ∀ φ : StrongDual ℂ E, φ y = ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  refine and_congr_right fun hf ↦ ?_
  rw [LinearMap.mem_range]
  refine exists_congr fun y ↦ ?_
  rw [LinearMap.ext_iff]
  exact forall_congr' fun φ ↦ by
    rw [PaperLib.LocallyConvex.evalInAlgebraicBidual_apply, complexWeakIntegralDual_apply hf]

/-- Under `SeparatingDual ℂ E`, `HasComplexPettisIntegral f μ` is equivalent to weak
$\mu$-integrability together with existence and uniqueness of $y \in E$ satisfying
$\varphi(y) = \int^{\mathrm{v}}_X \varphi(f)\,d\mu$ for all $\varphi \in E'$. -/
theorem hasComplexPettisIntegral_iff_existsUnique [SeparatingDual ℂ E]
    {f : X → E} {μ : ComplexMeasure X} :
    HasComplexPettisIntegral f μ ↔
      IsComplexWeaklyIntegrable f μ ∧
        ∃! y : E, ∀ φ : StrongDual ℂ E,
          φ y = ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [hasComplexPettisIntegral_iff_exists]
  refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy, fun z hz ↦ ?_⟩, fun ⟨y, hy, _⟩ ↦ ⟨y, hy⟩⟩
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)]
  exact fun φ ↦ (hz φ).trans (hy φ).symm

/-- Every map with a whole-space complex Pettis integral is complex-measure weakly integrable. -/
lemma HasComplexPettisIntegral.isComplexWeaklyIntegrable {f : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) : IsComplexWeaklyIntegrable f μ :=
  hf.1

/-- Every map with a whole-space complex Pettis integral is complex-measure weakly measurable. -/
lemma HasComplexPettisIntegral.isComplexWeaklyMeasurable {f : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) : IsComplexWeaklyMeasurable f μ :=
  hf.1.isComplexWeaklyMeasurable

/-- The Pettis integral of $f : X \to E$ against a complex measure $\mu$: a vector $y \in E$
satisfying $\iota_E(y) = \mathrm{complexWeakIntegralDual}\,f\,\mu$ when
`HasComplexPettisIntegral f μ`, and $0$ otherwise. -/
noncomputable def complexPettisIntegral (f : X → E) (μ : ComplexMeasure X) : E := by
  classical
  exact if hf : HasComplexPettisIntegral f μ then (LinearMap.mem_range.mp hf.2).choose else 0

/-- Under `HasComplexPettisIntegral f μ`, the image of `complexPettisIntegral f μ` in $(E')^*$
equals `complexWeakIntegralDual f μ`. -/
@[grind =] lemma evalInAlgebraicBidual_complexPettisIntegral {f : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) :
    PaperLib.LocallyConvex.evalInAlgebraicBidual ℂ E (complexPettisIntegral f μ) =
      complexWeakIntegralDual f μ := by
  classical
  simp only [complexPettisIntegral, hf, ↓reduceDIte]
  exact (LinearMap.mem_range.mp hf.2).choose_spec

/-- Evaluating $\varphi \in E'$ at `complexPettisIntegral f μ` gives
$\int^{\mathrm{v}}_X \varphi(f(x))\,d\mu(x)$. -/
@[grind =] theorem apply_complexPettisIntegral {f : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) (φ : StrongDual ℂ E) :
    φ (complexPettisIntegral f μ) = ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [← PaperLib.LocallyConvex.evalInAlgebraicBidual_apply ℂ E,
    evalInAlgebraicBidual_complexPettisIntegral hf, complexWeakIntegralDual_apply hf.1]

/-- Uniqueness of `complexPettisIntegral` under `SeparatingDual ℂ E`. -/
theorem eq_complexPettisIntegral_of_forall_apply_eq [SeparatingDual ℂ E]
    {f : X → E} {μ : ComplexMeasure X} (hf : IsComplexWeaklyIntegrable f μ) {y : E}
    (hy : ∀ φ : StrongDual ℂ E, φ y = ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) :
    y = complexPettisIntegral f μ := by
  have hP : HasComplexPettisIntegral f μ := hasComplexPettisIntegral_iff_exists.mpr ⟨hf, y, hy⟩
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)]
  exact fun φ ↦ (hy φ).trans (apply_complexPettisIntegral hP φ).symm

/-- When `HasComplexPettisIntegral f μ` fails, `complexPettisIntegral f μ` defaults to $0$. -/
lemma complexPettisIntegral_eq_zero_of_not {f : X → E} {μ : ComplexMeasure X}
    (hf : ¬ HasComplexPettisIntegral f μ) :
    complexPettisIntegral f μ = 0 := by
  classical
  simp only [complexPettisIntegral, hf, ↓reduceDIte]

/-- The zero map $X \to E$ has a complex Pettis integral against any complex measure $\mu$. -/
lemma hasComplexPettisIntegral_zero (μ : ComplexMeasure X) :
    HasComplexPettisIntegral (0 : X → E) μ :=
  hasComplexPettisIntegral_iff_exists.mpr
    ⟨isLCSWeaklyIntegrable_zero μ.variation, 0, fun _ ↦ by simp⟩

/-- Under `SeparatingDual ℂ E`, the complex-measure Pettis integral of the zero map is $0$. -/
@[simp] lemma complexPettisIntegral_zero [SeparatingDual ℂ E] (μ : ComplexMeasure X) :
    complexPettisIntegral (0 : X → E) μ = 0 :=
  (eq_complexPettisIntegral_of_forall_apply_eq (isLCSWeaklyIntegrable_zero μ.variation)
    fun _ ↦ by simp).symm

/-- Additivity of `HasComplexPettisIntegral`. -/
lemma HasComplexPettisIntegral.add {f g : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) (hg : HasComplexPettisIntegral g μ) :
    HasComplexPettisIntegral (f + g) μ := by
  refine ⟨hf.1.add hg.1, complexPettisIntegral f μ + complexPettisIntegral g μ, ?_⟩
  rw [map_add, evalInAlgebraicBidual_complexPettisIntegral hf,
    evalInAlgebraicBidual_complexPettisIntegral hg, complexWeakIntegralDual_add hf.1 hg.1]

/-- Additivity of `complexPettisIntegral` under `SeparatingDual ℂ E`. -/
lemma complexPettisIntegral_add [SeparatingDual ℂ E] {f g : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) (hg : HasComplexPettisIntegral g μ) :
    complexPettisIntegral (f + g) μ = complexPettisIntegral f μ + complexPettisIntegral g μ :=
  PaperLib.LocallyConvex.evalInAlgebraicBidual_injective ℂ E <| by
    rw [evalInAlgebraicBidual_complexPettisIntegral (hf.add hg), map_add,
      evalInAlgebraicBidual_complexPettisIntegral hf,
      evalInAlgebraicBidual_complexPettisIntegral hg, complexWeakIntegralDual_add hf.1 hg.1]

/-- Scalar homogeneity of `HasComplexPettisIntegral`. -/
lemma HasComplexPettisIntegral.const_smul {f : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) (c : ℂ) :
    HasComplexPettisIntegral (fun x ↦ c • f x) μ := by
  refine ⟨hf.1.const_smul c, c • complexPettisIntegral f μ, ?_⟩
  rw [map_smul, evalInAlgebraicBidual_complexPettisIntegral hf,
    complexWeakIntegralDual_const_smul hf.1 c]

/-- Scalar homogeneity of `complexPettisIntegral` under `SeparatingDual ℂ E`. -/
lemma complexPettisIntegral_const_smul [SeparatingDual ℂ E] {f : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) (c : ℂ) :
    complexPettisIntegral (fun x ↦ c • f x) μ = c • complexPettisIntegral f μ :=
  PaperLib.LocallyConvex.evalInAlgebraicBidual_injective ℂ E <| by
    rw [evalInAlgebraicBidual_complexPettisIntegral (hf.const_smul c), map_smul,
      evalInAlgebraicBidual_complexPettisIntegral hf,
      complexWeakIntegralDual_const_smul hf.1 c]

/-- Negation preserves `HasComplexPettisIntegral`. -/
lemma HasComplexPettisIntegral.neg {f : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) :
    HasComplexPettisIntegral (-f) μ := by
  refine ⟨hf.1.neg, -complexPettisIntegral f μ, ?_⟩
  rw [map_neg, evalInAlgebraicBidual_complexPettisIntegral hf, complexWeakIntegralDual_neg hf.1]

/-- Negation identity for `complexPettisIntegral` under `SeparatingDual ℂ E`. -/
lemma complexPettisIntegral_neg [SeparatingDual ℂ E] {f : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) :
    complexPettisIntegral (-f) μ = -complexPettisIntegral f μ :=
  PaperLib.LocallyConvex.evalInAlgebraicBidual_injective ℂ E <| by
    rw [evalInAlgebraicBidual_complexPettisIntegral hf.neg, map_neg,
      evalInAlgebraicBidual_complexPettisIntegral hf, complexWeakIntegralDual_neg hf.1]

/-- Subtraction preserves `HasComplexPettisIntegral`. -/
lemma HasComplexPettisIntegral.sub {f g : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) (hg : HasComplexPettisIntegral g μ) :
    HasComplexPettisIntegral (f - g) μ := by
  refine ⟨hf.1.sub hg.1, complexPettisIntegral f μ - complexPettisIntegral g μ, ?_⟩
  rw [map_sub, evalInAlgebraicBidual_complexPettisIntegral hf,
    evalInAlgebraicBidual_complexPettisIntegral hg, complexWeakIntegralDual_sub hf.1 hg.1]

/-- Subtraction identity for `complexPettisIntegral` under `SeparatingDual ℂ E`. -/
lemma complexPettisIntegral_sub [SeparatingDual ℂ E] {f g : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) (hg : HasComplexPettisIntegral g μ) :
    complexPettisIntegral (f - g) μ = complexPettisIntegral f μ - complexPettisIntegral g μ :=
  PaperLib.LocallyConvex.evalInAlgebraicBidual_injective ℂ E <| by
    rw [evalInAlgebraicBidual_complexPettisIntegral (hf.sub hg), map_sub,
      evalInAlgebraicBidual_complexPettisIntegral hf,
      evalInAlgebraicBidual_complexPettisIntegral hg, complexWeakIntegralDual_sub hf.1 hg.1]

/-- Every constant map $X \to E$ has a complex Pettis integral against any complex measure $\mu$. -/
lemma hasComplexPettisIntegral_const (v : E) (μ : ComplexMeasure X) :
    HasComplexPettisIntegral (fun _ : X ↦ v) μ :=
  hasComplexPettisIntegral_iff_exists.mpr
    ⟨isComplexWeaklyIntegrable_const v μ, μ Set.univ • v, fun φ ↦ by
      rw [VectorMeasure.integral_const, ContinuousLinearMap.mul_apply', map_smul, smul_eq_mul,
        mul_comm]⟩

/-- Under `SeparatingDual ℂ E`, the Pettis integral of the constant map $v$ against a complex
measure $\mu$ equals $\mu(\mathrm{univ}) \cdot v$. -/
lemma complexPettisIntegral_const [SeparatingDual ℂ E] (v : E) (μ : ComplexMeasure X) :
    complexPettisIntegral (fun _ : X ↦ v) μ = μ Set.univ • v :=
  (eq_complexPettisIntegral_of_forall_apply_eq (isComplexWeaklyIntegrable_const v μ) fun φ ↦ by
    rw [VectorMeasure.integral_const, ContinuousLinearMap.mul_apply', map_smul, smul_eq_mul,
      mul_comm]).symm

/-- Multiplying a vector $v \in E$ by a $\mu$-integrable scalar function $g : X \to \mathbb{C}$
yields a map with a complex Pettis integral against $\mu$. -/
lemma hasComplexPettisIntegral_smul_const {g : X → ℂ} {μ : ComplexMeasure X}
    (hg : μ.Integrable g) (v : E) :
    HasComplexPettisIntegral (fun x ↦ g x • v) μ :=
  hasComplexPettisIntegral_iff_exists.mpr
    ⟨isComplexWeaklyIntegrable_smul_const hg v,
      (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) • v, fun φ ↦ by
      have hcomm : (fun x ↦ φ (g x • v)) = fun x ↦ φ v * g x :=
        funext fun x ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      rw [hcomm, VectorMeasure.integral_const_mul, map_smul, smul_eq_mul, mul_comm]⟩

/-- Under `SeparatingDual ℂ E`, the complex-measure Pettis integral of $x \mapsto g(x) \cdot v$
for $\mu$-integrable $g : X \to \mathbb{C}$ equals $(\int^{\mathrm{v}}_X g\,d\mu) \cdot v$. -/
lemma complexPettisIntegral_smul_const [SeparatingDual ℂ E] {g : X → ℂ} {μ : ComplexMeasure X}
    (hg : μ.Integrable g) (v : E) :
    complexPettisIntegral (fun x ↦ g x • v) μ =
      (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) • v :=
  (eq_complexPettisIntegral_of_forall_apply_eq (isComplexWeaklyIntegrable_smul_const hg v)
    fun φ ↦ by
      have hcomm : (fun x ↦ φ (g x • v)) = fun x ↦ φ v * g x :=
        funext fun x ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      rw [hcomm, VectorMeasure.integral_const_mul, map_smul, smul_eq_mul, mul_comm]).symm

/-- A finite sum of maps with complex Pettis integrals has a complex Pettis integral. -/
lemma hasComplexPettisIntegral_finsetSum {ι : Type*} (s : Finset ι) {f : ι → X → E}
    {μ : ComplexMeasure X} (hf : ∀ i ∈ s, HasComplexPettisIntegral (f i) μ) :
    HasComplexPettisIntegral (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasComplexPettisIntegral_zero (E := E) μ
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact hfa.add hfs

/-- Finite additivity of `complexPettisIntegral` over a `Finset` under `SeparatingDual ℂ E`. -/
lemma complexPettisIntegral_finsetSum [SeparatingDual ℂ E] {ι : Type*} (s : Finset ι)
    {f : ι → X → E} {μ : ComplexMeasure X} (hf : ∀ i ∈ s, HasComplexPettisIntegral (f i) μ) :
    complexPettisIntegral (fun x ↦ ∑ i ∈ s, f i x) μ =
      ∑ i ∈ s, complexPettisIntegral (f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact complexPettisIntegral_zero (E := E) μ
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs_all : ∀ i ∈ s, HasComplexPettisIntegral (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfs := hasComplexPettisIntegral_finsetSum s hfs_all
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum, complexPettisIntegral_add hfa hfs, Finset.sum_insert ha, ih hfs_all]

/-- `HasComplexPettisIntegral` is invariant under $|\mu|$-a.e. equality. -/
lemma HasComplexPettisIntegral.congr_ae {f g : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) (hfg : f =ᵐ[μ.variation] g) :
    HasComplexPettisIntegral g μ :=
  ⟨hf.1.congr_ae hfg, complexWeakIntegralDual_congr_ae hf.1 hfg ▸ hf.2⟩

/-- Under `SeparatingDual ℂ E`, `complexPettisIntegral` is invariant under $|\mu|$-a.e. equality. -/
lemma complexPettisIntegral_congr_ae [SeparatingDual ℂ E] {f g : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) (hfg : f =ᵐ[μ.variation] g) :
    complexPettisIntegral f μ = complexPettisIntegral g μ :=
  PaperLib.LocallyConvex.evalInAlgebraicBidual_injective ℂ E <| by
    rw [evalInAlgebraicBidual_complexPettisIntegral hf,
      evalInAlgebraicBidual_complexPettisIntegral (hf.congr_ae hfg),
      complexWeakIntegralDual_congr_ae hf.1 hfg]

/-- Composing with a continuous $\mathbb{C}$-linear map $T$ preserves `HasComplexPettisIntegral`. -/
lemma HasComplexPettisIntegral.comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] {f : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) (T : E →L[ℂ] F) :
    HasComplexPettisIntegral (fun x ↦ T (f x)) μ :=
  hasComplexPettisIntegral_iff_exists.mpr
    ⟨hf.1.comp_continuousLinearMap T, T (complexPettisIntegral f μ),
      fun ψ ↦ apply_complexPettisIntegral hf (ψ.comp T)⟩

/-- Under `SeparatingDual ℂ F`, a continuous $\mathbb{C}$-linear map $T : E \to_L F$ commutes with
`complexPettisIntegral`. -/
theorem complexPettisIntegral_comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [SeparatingDual ℂ F] {f : X → E} {μ : ComplexMeasure X}
    (hf : HasComplexPettisIntegral f μ) (T : E →L[ℂ] F) :
    complexPettisIntegral (fun x ↦ T (f x)) μ = T (complexPettisIntegral f μ) :=
  (eq_complexPettisIntegral_of_forall_apply_eq (hf.1.comp_continuousLinearMap T)
    fun ψ ↦ apply_complexPettisIntegral hf (ψ.comp T)).symm

/-- On a measurable space with measurable singletons, every map $f : X \to E$ has a complex Pettis
integral against `VectorMeasure.dirac a c`. -/
theorem hasComplexPettisIntegral_dirac [MeasurableSingletonClass X] (f : X → E) (a : X) (c : ℂ) :
    HasComplexPettisIntegral f (VectorMeasure.dirac a c) := by
  refine hasComplexPettisIntegral_iff_exists.mpr ⟨?_, c • f a, fun φ ↦ ?_⟩
  · refine isComplexWeaklyIntegrable_iff.mpr fun φ ↦ ?_
    rw [VectorMeasure.Integrable, VectorMeasure.variation_dirac, eNorm_eq_nnNorm,
      Measure.coe_nnreal_smul]
    exact (integrable_dirac (f := fun x ↦ φ (f x)) (a := a) (by simp)).smul_measure_nnreal
  · rw [VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', map_smul, smul_eq_mul,
      mul_comm]

/-- On a measurable space with measurable singletons and under `SeparatingDual ℂ E`, the Pettis
integral of $f : X \to E$ against `VectorMeasure.dirac a c` equals $c \cdot f(a)$. -/
theorem complexPettisIntegral_dirac [MeasurableSingletonClass X] [SeparatingDual ℂ E]
    (f : X → E) (a : X) (c : ℂ) :
    complexPettisIntegral f (VectorMeasure.dirac a c) = c • f a :=
  (eq_complexPettisIntegral_of_forall_apply_eq
    (hasComplexPettisIntegral_dirac f a c).1 fun φ ↦ by
      rw [VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', map_smul, smul_eq_mul,
        mul_comm]).symm

/-- A map $f : X \to E$ is Pettis integrable with respect to a complex measure $\mu$ if
$\mathbf{1}_s f$ has a complex Pettis integral against $\mu$ for every measurable set
$s \subseteq X$. -/
@[expose]
def IsComplexPettisIntegrable (f : X → E) (μ : ComplexMeasure X) : Prop :=
  ∀ s : Set X, MeasurableSet s → HasComplexPettisIntegral (s.indicator f) μ

/-- Unfolding equivalence for `IsComplexPettisIntegrable`. -/
@[grind =] lemma isComplexPettisIntegrable_iff {f : X → E} {μ : ComplexMeasure X} :
    IsComplexPettisIntegrable f μ ↔
      ∀ s : Set X, MeasurableSet s → HasComplexPettisIntegral (s.indicator f) μ :=
  Iff.rfl

/-- Characterization of `IsComplexPettisIntegrable f μ` via weak $\mu$-integrability and
existence of a set-integral vector in $E$ for every measurable set $s \subseteq X$. -/
theorem isComplexPettisIntegrable_iff_exists {f : X → E} {μ : ComplexMeasure X} :
    IsComplexPettisIntegrable f μ ↔
      IsComplexWeaklyIntegrable f μ ∧
        ∀ s : Set X, MeasurableSet s →
          ∃ y : E, ∀ φ : StrongDual ℂ E,
            φ y = ∫ᵛ x in s, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  constructor
  · intro hf
    have hX : HasComplexPettisIntegral f μ := by
      simpa only [Set.indicator_univ] using hf Set.univ MeasurableSet.univ
    refine ⟨hX.1, fun s hs ↦ ?_⟩
    obtain ⟨_, y, hy⟩ := hasComplexPettisIntegral_iff_exists.mp (hf s hs)
    refine ⟨y, fun φ ↦ ?_⟩
    rw [hy φ, show (fun x ↦ φ (s.indicator f x)) = s.indicator (fun x ↦ φ (f x)) from
      (Set.indicator_comp_of_zero (g := φ) (f := f) (s := s) (map_zero φ)).symm,
      VectorMeasure.integral_indicator hs]
  · rintro ⟨hf, hset⟩ s hs
    refine hasComplexPettisIntegral_iff_exists.mpr ⟨hf.indicator hs, ?_⟩
    obtain ⟨y, hy⟩ := hset s hs
    refine ⟨y, fun φ ↦ ?_⟩
    rw [hy φ, show (fun x ↦ φ (s.indicator f x)) = s.indicator (fun x ↦ φ (f x)) from
      (Set.indicator_comp_of_zero (g := φ) (f := f) (s := s) (map_zero φ)).symm,
      VectorMeasure.integral_indicator hs]

/-- Under `SeparatingDual ℂ E`, `IsComplexPettisIntegrable f μ` is equivalent to weak
$\mu$-integrability together with existence and uniqueness of a set-integral vector in $E$ for
every measurable set $s \subseteq X$. -/
theorem isComplexPettisIntegrable_iff_existsUnique [SeparatingDual ℂ E]
    {f : X → E} {μ : ComplexMeasure X} :
    IsComplexPettisIntegrable f μ ↔
      IsComplexWeaklyIntegrable f μ ∧
        ∀ s : Set X, MeasurableSet s →
          ∃! y : E, ∀ φ : StrongDual ℂ E,
            φ y = ∫ᵛ x in s, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [isComplexPettisIntegrable_iff_exists]
  refine and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy, fun z hz ↦ ?_⟩, fun ⟨y, hy, _⟩ ↦ ⟨y, hy⟩⟩
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)]
  exact fun φ ↦ (hz φ).trans (hy φ).symm

/-- Every complex-measure Pettis integrable map has a whole-space complex Pettis integral. -/
lemma IsComplexPettisIntegrable.hasComplexPettisIntegral {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexPettisIntegrable f μ) : HasComplexPettisIntegral f μ := by
  simpa only [Set.indicator_univ] using hf Set.univ MeasurableSet.univ

/-- Every complex-measure Pettis integrable map is complex-measure weakly integrable. -/
lemma IsComplexPettisIntegrable.isComplexWeaklyIntegrable {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexPettisIntegrable f μ) : IsComplexWeaklyIntegrable f μ :=
  hf.hasComplexPettisIntegral.1

/-- Every complex-measure Pettis integrable map is complex-measure weakly measurable. -/
lemma IsComplexPettisIntegrable.isComplexWeaklyMeasurable {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexPettisIntegrable f μ) : IsComplexWeaklyMeasurable f μ :=
  hf.isComplexWeaklyIntegrable.isComplexWeaklyMeasurable

/-- Multiplying a complex-measure Pettis integrable map by the indicator of a measurable set
preserves complex-measure Pettis integrability. -/
lemma IsComplexPettisIntegrable.indicator {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexPettisIntegrable f μ) {s : Set X} (hs : MeasurableSet s) :
    IsComplexPettisIntegrable (s.indicator f) μ := fun t ht ↦ by
  simpa only [Set.indicator_indicator] using hf (t ∩ s) (ht.inter hs)

/-- The zero map $X \to E$ is Pettis integrable against any complex measure $\mu$. -/
lemma isComplexPettisIntegrable_zero (μ : ComplexMeasure X) :
    IsComplexPettisIntegrable (0 : X → E) μ := fun _ _ ↦ by
  simpa only [Set.indicator_zero'] using hasComplexPettisIntegral_zero (E := E) μ

/-- The sum of two complex-measure Pettis integrable maps is complex-measure Pettis integrable. -/
lemma IsComplexPettisIntegrable.add {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexPettisIntegrable f μ) (hg : IsComplexPettisIntegrable g μ) :
    IsComplexPettisIntegrable (f + g) μ := fun s hs ↦
  Set.indicator_add' s f g ▸ (hf s hs).add (hg s hs)

/-- Scaling a complex-measure Pettis integrable map by $c \in \mathbb{C}$ preserves Pettis
integrability. -/
lemma IsComplexPettisIntegrable.const_smul {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexPettisIntegrable f μ) (c : ℂ) :
    IsComplexPettisIntegrable (fun x ↦ c • f x) μ := fun s hs ↦
  Set.indicator_comp_of_zero (g := fun v : E ↦ c • v) (smul_zero c) ▸ (hf s hs).const_smul c

/-- Negation preserves complex-measure Pettis integrability. -/
lemma IsComplexPettisIntegrable.neg {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexPettisIntegrable f μ) :
    IsComplexPettisIntegrable (-f) μ := fun s hs ↦
  Set.indicator_neg' s f ▸ (hf s hs).neg

/-- The difference of two complex-measure Pettis integrable maps is complex-measure Pettis
integrable. -/
lemma IsComplexPettisIntegrable.sub {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexPettisIntegrable f μ) (hg : IsComplexPettisIntegrable g μ) :
    IsComplexPettisIntegrable (f - g) μ := fun s hs ↦
  Set.indicator_sub' s f g ▸ (hf s hs).sub (hg s hs)

/-- Every constant map $X \to E$ is Pettis integrable against any complex measure $\mu$. -/
lemma isComplexPettisIntegrable_const (v : E) (μ : ComplexMeasure X) :
    IsComplexPettisIntegrable (fun _ : X ↦ v) μ := fun s hs ↦ by
  refine hasComplexPettisIntegral_iff_exists.mpr
    ⟨(isComplexWeaklyIntegrable_const v μ).indicator hs, μ s • v, fun φ ↦ ?_⟩
  have : IsFiniteMeasure (μ.restrict s).variation := by
    rw [VectorMeasure.variation_restrict hs]
    infer_instance
  rw [show (fun x ↦ φ (s.indicator (fun _ ↦ v) x)) = s.indicator (fun _ ↦ φ v) from
    (Set.indicator_comp_of_zero (g := φ) (f := fun _ ↦ v) (s := s) (map_zero φ)).symm,
    VectorMeasure.integral_indicator hs]
  change φ (μ s • v) = ∫ᵛ x, φ v ∂[ContinuousLinearMap.mul ℝ ℂ; μ.restrict s]
  rw [VectorMeasure.integral_const, ContinuousLinearMap.mul_apply',
    VectorMeasure.restrict_apply _ hs MeasurableSet.univ, Set.univ_inter, map_smul, smul_eq_mul,
    mul_comm]

/-- Multiplying a vector $v \in E$ by a $\mu$-integrable scalar function $g : X \to \mathbb{C}$
is Pettis integrable against $\mu$. -/
lemma isComplexPettisIntegrable_smul_const {g : X → ℂ} {μ : ComplexMeasure X}
    (hg : μ.Integrable g) (v : E) :
    IsComplexPettisIntegrable (fun x ↦ g x • v) μ := fun s hs ↦ by
  have hcomp : s.indicator (fun x ↦ g x • v) = fun x ↦ (s.indicator g x) • v :=
    Set.indicator_comp_of_zero (g := fun c : ℂ ↦ c • v) (zero_smul ℂ v)
  rw [hcomp]
  exact hasComplexPettisIntegral_smul_const (hg.indicator hs) v

/-- A finite sum of complex-measure Pettis integrable maps is complex-measure Pettis integrable. -/
lemma isComplexPettisIntegrable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → X → E}
    {μ : ComplexMeasure X} (hf : ∀ i ∈ s, IsComplexPettisIntegrable (f i) μ) :
    IsComplexPettisIntegrable (fun x ↦ ∑ i ∈ s, f i x) μ := fun t ht ↦ by
  have hsum : t.indicator (fun x ↦ ∑ i ∈ s, f i x) = fun x ↦ ∑ i ∈ s, t.indicator (f i) x := by
    ext x
    by_cases hx : x ∈ t <;> simp [hx]
  rw [hsum]
  exact hasComplexPettisIntegral_finsetSum s fun i hi ↦ hf i hi t ht

/-- Complex-measure Pettis integrability is invariant under $|\mu|$-a.e. equality. -/
lemma IsComplexPettisIntegrable.congr_ae {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexPettisIntegrable f μ) (hfg : f =ᵐ[μ.variation] g) :
    IsComplexPettisIntegrable g μ := fun s hs ↦
  (hf s hs).congr_ae (hfg.mono fun x hx ↦ by simp only [Set.indicator, hx])

/-- Composing a complex-measure Pettis integrable map with a continuous $\mathbb{C}$-linear map $T$
preserves Pettis integrability. -/
lemma IsComplexPettisIntegrable.comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexPettisIntegrable f μ) (T : E →L[ℂ] F) :
    IsComplexPettisIntegrable (fun x ↦ T (f x)) μ := fun s hs ↦ by
  rw [show s.indicator (fun x ↦ T (f x)) = fun x ↦ T (s.indicator f x) from
    Set.indicator_comp_of_zero (g := T) (map_zero T)]
  exact (hf s hs).comp_continuousLinearMap T

/-- On a measurable space with measurable singletons, every map $f : X \to E$ is Pettis integrable
against a Dirac complex measure `VectorMeasure.dirac a c`. -/
theorem isComplexPettisIntegrable_dirac [MeasurableSingletonClass X] (f : X → E) (a : X) (c : ℂ) :
    IsComplexPettisIntegrable f (VectorMeasure.dirac a c) := fun s _ ↦
  hasComplexPettisIntegral_dirac (s.indicator f) a c

/-- The induced complex Pettis vector measure $\nu_f^{\mathbb{C}}(s) :=
\int_{\mathrm{P}} \mathbf{1}_s f\,d\mu$. -/
@[expose]
noncomputable def complexPettisVectorMeasure (f : X → E) (μ : ComplexMeasure X) (s : Set X) : E :=
  complexPettisIntegral (s.indicator f) μ

/-- Evaluation of `complexPettisVectorMeasure f μ s`. -/
@[simp, grind =] lemma complexPettisVectorMeasure_apply (f : X → E) (μ : ComplexMeasure X)
    (s : Set X) :
    complexPettisVectorMeasure f μ s = complexPettisIntegral (s.indicator f) μ := rfl

/-- Under `SeparatingDual ℂ E`, `complexPettisVectorMeasure f μ ∅ = 0`. -/
lemma complexPettisVectorMeasure_empty [SeparatingDual ℂ E] (f : X → E) (μ : ComplexMeasure X) :
    complexPettisVectorMeasure f μ ∅ = 0 := by
  rw [complexPettisVectorMeasure_apply, Set.indicator_empty]
  exact complexPettisIntegral_zero μ

/-- On `Set.univ`, `complexPettisVectorMeasure f μ Set.univ = complexPettisIntegral f μ`. -/
lemma complexPettisVectorMeasure_univ (f : X → E) (μ : ComplexMeasure X) :
    complexPettisVectorMeasure f μ Set.univ = complexPettisIntegral f μ := by
  rw [complexPettisVectorMeasure_apply, Set.indicator_univ]

/-- Under `SeparatingDual ℂ E`, the complex Pettis vector measure of the zero map vanishes. -/
lemma complexPettisVectorMeasure_zero [SeparatingDual ℂ E] (μ : ComplexMeasure X) (s : Set X) :
    complexPettisVectorMeasure (0 : X → E) μ s = 0 := by
  rw [complexPettisVectorMeasure_apply, Set.indicator_zero', complexPettisIntegral_zero]

/-- Evaluating $\varphi \in E'$ at `complexPettisVectorMeasure f μ s` gives
$\int^{\mathrm{v}}_s \varphi(f(x))\,d\mu(x)$ for measurable $s$. -/
lemma apply_complexPettisVectorMeasure {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexPettisIntegrable f μ) {s : Set X} (hs : MeasurableSet s)
    (φ : StrongDual ℂ E) :
    φ (complexPettisVectorMeasure f μ s) =
      ∫ᵛ x in s, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [complexPettisVectorMeasure_apply, apply_complexPettisIntegral (hf s hs),
    show (fun x ↦ φ (s.indicator f x)) = s.indicator (fun x ↦ φ (f x)) from
      (Set.indicator_comp_of_zero (g := φ) (f := f) (s := s) (map_zero φ)).symm,
    VectorMeasure.integral_indicator hs]

/-- Finite additivity of `complexPettisVectorMeasure` on disjoint measurable sets under
`SeparatingDual ℂ E`. -/
theorem complexPettisVectorMeasure_union [SeparatingDual ℂ E] {f : X → E} {μ : ComplexMeasure X}
    (hf : IsComplexPettisIntegrable f μ) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hd : Disjoint s t) :
    complexPettisVectorMeasure f μ (s ∪ t) =
      complexPettisVectorMeasure f μ s + complexPettisVectorMeasure f μ t := by
  have hunion : (s ∪ t).indicator f = s.indicator f + t.indicator f :=
    Set.indicator_union_of_disjoint hd f
  rw [complexPettisVectorMeasure_apply, hunion, complexPettisIntegral_add (hf s hs) (hf t ht),
    complexPettisVectorMeasure_apply, complexPettisVectorMeasure_apply]

end ComplexMeasure

end PaperLib.MeasureTheory
