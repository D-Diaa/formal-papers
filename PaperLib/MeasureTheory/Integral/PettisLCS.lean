/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.MeasureTheory.Integral.PettisDunford

import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Pettis Integration in Locally Convex Spaces

We develop weak measurability, weak integrability, weak integrals in the algebraic bidual
$(E')^*$, whole-space Pettis integrals, and Pettis integrability and vector measures for maps
$f : X \to E$ into a locally convex topological vector space $E$ over an `RCLike` field
$\mathbb{K}$ (in particular $\mathbb{R}$ or $\mathbb{C}$) with respect to positive measures $\mu$
on $X$, proved under standard Lean axioms.

Over a Hausdorff locally convex space $E$ over $\mathbb{K}$, the canonical evaluation map
$\iota_E : E \to (E')^*$ is injective by geometric Hahn–Banach separation combined with
`StrongDual.extendRCLike`, ensuring uniqueness of the Pettis integral. For real normed spaces,
the positive-measure API bridges directly to `IsAEWeaklyMeasurable`, `IsDunfordIntegrable`,
`HasPettisExpectation`, `IsPettisIntegrable`, `pettisExpectation`, and `pettisVectorMeasure` from
`PaperLib.MeasureTheory.Integral.PettisDunford`.

## Main definitions

- `PaperLib.LocallyConvex.evalInAlgebraicBidual`
- `PaperLib.MeasureTheory.IsLCSWeaklyMeasurable`, `PaperLib.MeasureTheory.IsLCSWeaklyIntegrable`,
  `PaperLib.MeasureTheory.weakIntegralDual`, `PaperLib.MeasureTheory.HasLCSPettisIntegral`,
  `PaperLib.MeasureTheory.lcsPettisIntegral`, `PaperLib.MeasureTheory.IsLCSPettisIntegrable`,
  `PaperLib.MeasureTheory.lcsPettisVectorMeasure`

## Main results

- `PaperLib.LocallyConvex.evalInAlgebraicBidual_injective_iff`,
  `PaperLib.LocallyConvex.separatingDual_of_locallyConvex`,
  `PaperLib.LocallyConvex.evalInAlgebraicBidual_injective_of_locallyConvex`
- `PaperLib.MeasureTheory.isLCSWeaklyMeasurable_iff_aestronglyMeasurable`,
  `PaperLib.MeasureTheory.IsLCSPettisIntegrable.indicator`,
  `PaperLib.MeasureTheory.lcsPettisVectorMeasure_union`,
  `PaperLib.MeasureTheory.hasSum_apply_lcsPettisVectorMeasure`
- `PaperLib.MeasureTheory.isLCSWeaklyMeasurable_real_iff_isAEWeaklyMeasurable`,
  `PaperLib.MeasureTheory.isLCSWeaklyIntegrable_real_iff_isDunfordIntegrable`,
  `PaperLib.MeasureTheory.hasLCSPettisIntegral_real_iff_hasPettisExpectation`,
  `PaperLib.MeasureTheory.isLCSPettisIntegrable_real_iff_isPettisIntegrable`,
  `PaperLib.MeasureTheory.lcsPettisIntegral_real_eq_pettisExpectation`,
  `PaperLib.MeasureTheory.lcsPettisVectorMeasure_real_eq_pettisVectorMeasure`

## References

- B. J. Pettis, *On integration in vector spaces*, Trans. Amer. Math. Soc. **44** (1938), 277–304.
- J. Diestel and J. J. Uhl, *Vector Measures*, Mathematical Surveys 15, AMS, 1977.
- G. E. F. Thomas, *Integration of functions with values in locally convex Suslin spaces*,
  Trans. Amer. Math. Soc. **212** (1975), 61–81.
- M. Talagrand, *Pettis integral and measure theory*, Mem. Amer. Math. Soc. **51** (1984), no. 307.
- H. H. Schaefer, *Topological Vector Spaces*, Springer, 1971.
-/

public section

open Filter Set

namespace PaperLib.LocallyConvex

section EvalBidual

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The canonical evaluation map $\iota_E : E \to (E')^*$ from a topological vector space $E$
into the algebraic dual of its continuous dual $E' = \mathrm{StrongDual}\,\mathbb{K}\,E$,
sending $x \in E$ to the functional $\varphi \mapsto \varphi(x)$. -/
@[expose]
def evalInAlgebraicBidual : E →ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 E) where
  toFun x :=
    { toFun := fun φ ↦ φ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' x y := LinearMap.ext fun φ ↦ map_add φ x y
  map_smul' c x := LinearMap.ext fun φ ↦ map_smul φ c x

/-- Evaluation of `evalInAlgebraicBidual 𝕜 E x` at $\varphi \in E'$. -/
@[simp, grind =] lemma evalInAlgebraicBidual_apply (x : E) (φ : StrongDual 𝕜 E) :
    evalInAlgebraicBidual 𝕜 E x φ = φ x := rfl

/-- The canonical evaluation map $\iota_E : E \to (E')^*$ is injective if and only if $E'$
separates points of $E$. -/
theorem evalInAlgebraicBidual_injective_iff :
    Function.Injective (evalInAlgebraicBidual 𝕜 E) ↔ SeparatingDual 𝕜 E := by
  rw [separatingDual_iff_injective]
  refine ⟨fun h x y hxy ↦ h (LinearMap.ext fun φ ↦ ?_),
    fun h x y hxy ↦ h (LinearMap.ext fun φ ↦ ?_)⟩
  · exact DFunLike.congr_fun hxy φ
  · exact DFunLike.congr_fun hxy φ

/-- When $E'$ separates points of $E$, the canonical evaluation map $\iota_E : E \to (E')^*$ is
injective. -/
theorem evalInAlgebraicBidual_injective [SeparatingDual 𝕜 E] :
    Function.Injective (evalInAlgebraicBidual 𝕜 E) :=
  (evalInAlgebraicBidual_injective_iff 𝕜 E).mpr inferInstance

end EvalBidual

section LocallyConvexSeparation

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [ContinuousConstSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T1Space E]

/-- A $T_1$ locally convex topological vector space over an `RCLike` field $\mathbb{K}$ has
separating continuous dual $E' = \mathrm{StrongDual}\,\mathbb{K}\,E$. -/
theorem separatingDual_of_locallyConvex : SeparatingDual 𝕜 E := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨f, hfx⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hx
  refine ⟨StrongDual.extendRCLike f, fun hzero ↦ hfx ?_⟩
  have hre : RCLike.re (StrongDual.extendRCLike (𝕜 := 𝕜) f x) = f x :=
    StrongDual.re_extendRCLike_apply f x
  rw [hzero, map_zero] at hre
  exact hre.symm

/-- For a $T_1$ locally convex topological vector space $E$ over an `RCLike` field $\mathbb{K}$,
the canonical evaluation map $\iota_E : E \to (E')^*$ is injective. -/
theorem evalInAlgebraicBidual_injective_of_locallyConvex :
    Function.Injective (evalInAlgebraicBidual 𝕜 E) :=
  (evalInAlgebraicBidual_injective_iff 𝕜 E).mpr separatingDual_of_locallyConvex

end LocallyConvexSeparation

end PaperLib.LocallyConvex

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section PositiveMeasure

variable {X : Type*} [MeasurableSpace X]
variable (𝕜 : Type*) [RCLike 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A map $f : X \to E$ into a topological $\mathbb{K}$-vector space $E$ is weakly
$\mu$-measurable if $\varphi \circ f : X \to \mathbb{K}$ is $\mu$-almost everywhere measurable
for every $\varphi \in E'$. -/
@[expose]
def IsLCSWeaklyMeasurable (f : X → E) (μ : Measure X) : Prop :=
  ∀ φ : StrongDual 𝕜 E, AEMeasurable (fun x ↦ φ (f x)) μ

variable {𝕜}

/-- Unfolding equivalence for `IsLCSWeaklyMeasurable`. -/
@[grind =] lemma isLCSWeaklyMeasurable_iff {f : X → E} {μ : Measure X} :
    IsLCSWeaklyMeasurable 𝕜 f μ ↔ ∀ φ : StrongDual 𝕜 E, AEMeasurable (fun x ↦ φ (f x)) μ :=
  Iff.rfl

/-- Since $\mathbb{K}$ is second-countable and Borel-measurable, `IsLCSWeaklyMeasurable` is
equivalent to $\mu$-a.e. strong measurability of $\varphi \circ f$ for every $\varphi \in E'$. -/
theorem isLCSWeaklyMeasurable_iff_aestronglyMeasurable {f : X → E} {μ : Measure X} :
    IsLCSWeaklyMeasurable 𝕜 f μ ↔
      ∀ φ : StrongDual 𝕜 E, AEStronglyMeasurable (fun x ↦ φ (f x)) μ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  refine forall_congr' fun φ ↦ ⟨fun h ↦ h.aestronglyMeasurable, fun h ↦ h.aemeasurable⟩

/-- Since $\mathbb{K}$ is second-countable and Borel-measurable, `IsLCSWeaklyMeasurable` is
equivalent to $\mu$-null measurability of $\varphi \circ f$ for every $\varphi \in E'$. -/
theorem isLCSWeaklyMeasurable_iff_nullMeasurable {f : X → E} {μ : Measure X} :
    IsLCSWeaklyMeasurable 𝕜 f μ ↔
      ∀ φ : StrongDual 𝕜 E, NullMeasurable (fun x ↦ φ (f x)) μ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  refine forall_congr' fun φ ↦ ⟨fun h ↦ h.nullMeasurable, fun h ↦ h.aemeasurable⟩

/-- Every continuous map from a topological space with measurable open sets into $E$ is weakly
$\mu$-measurable. -/
lemma Continuous.isLCSWeaklyMeasurable [TopologicalSpace X] [OpensMeasurableSpace X]
    {f : X → E} (hf : Continuous f) (μ : Measure X) :
    IsLCSWeaklyMeasurable 𝕜 f μ :=
  fun φ ↦ (φ.continuous.comp hf).measurable.aemeasurable

/-- The zero map $X \to E$ is weakly $\mu$-measurable. -/
lemma isLCSWeaklyMeasurable_zero (μ : Measure X) :
    IsLCSWeaklyMeasurable 𝕜 (0 : X → E) μ :=
  fun φ ↦ by simpa only [Pi.zero_apply, map_zero] using aemeasurable_const

/-- Every constant map $X \to E$ is weakly $\mu$-measurable. -/
lemma isLCSWeaklyMeasurable_const (v : E) (μ : Measure X) :
    IsLCSWeaklyMeasurable 𝕜 (fun _ : X ↦ v) μ :=
  fun _ ↦ aemeasurable_const

/-- The sum of two weakly $\mu$-measurable maps is weakly $\mu$-measurable. -/
lemma IsLCSWeaklyMeasurable.add {f g : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyMeasurable 𝕜 f μ) (hg : IsLCSWeaklyMeasurable 𝕜 g μ) :
    IsLCSWeaklyMeasurable 𝕜 (f + g) μ :=
  fun φ ↦ (funext fun x ↦ map_add φ (f x) (g x)) ▸ (hf φ).add (hg φ)

/-- Scaling a weakly $\mu$-measurable map by a constant $c \in \mathbb{K}$ preserves weak
$\mu$-measurability. -/
lemma IsLCSWeaklyMeasurable.const_smul {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyMeasurable 𝕜 f μ) (c : 𝕜) :
    IsLCSWeaklyMeasurable 𝕜 (fun x ↦ c • f x) μ :=
  fun φ ↦ by simpa only [map_smul, smul_eq_mul] using (hf φ).const_mul c

/-- Multiplying a weakly $\mu$-measurable map by the indicator of a measurable set preserves weak
$\mu$-measurability. -/
lemma IsLCSWeaklyMeasurable.indicator {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyMeasurable 𝕜 f μ) {s : Set X} (hs : MeasurableSet s) :
    IsLCSWeaklyMeasurable 𝕜 (s.indicator f) μ := fun φ ↦ by
  rw [show (fun x ↦ φ (s.indicator f x)) = s.indicator (fun x ↦ φ (f x)) from
    (Set.indicator_comp_of_zero (g := φ) (f := f) (s := s) (map_zero φ)).symm]
  exact (hf φ).indicator hs

/-- Composing a weakly $\mu$-measurable map with a continuous $\mathbb{K}$-linear map preserves
weak $\mu$-measurability. -/
lemma IsLCSWeaklyMeasurable.comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyMeasurable 𝕜 f μ) (T : E →L[𝕜] F) :
    IsLCSWeaklyMeasurable 𝕜 (fun x ↦ T (f x)) μ :=
  fun ψ ↦ hf (ψ.comp T)

/-- Weak $\mu$-measurability is invariant under $\mu$-a.e. equality. -/
lemma IsLCSWeaklyMeasurable.congr_ae {f g : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyMeasurable 𝕜 f μ) (hfg : f =ᵐ[μ] g) :
    IsLCSWeaklyMeasurable 𝕜 g μ :=
  fun φ ↦ (hf φ).congr (hfg.mono fun _ hx ↦ congr_arg φ hx)

variable (𝕜) in
/-- A map $f : X \to E$ into a topological $\mathbb{K}$-vector space $E$ is weakly
$\mu$-integrable if $\varphi \circ f \in L^1(\mu; \mathbb{K})$ for every $\varphi \in E'$. -/
@[expose]
def IsLCSWeaklyIntegrable (f : X → E) (μ : Measure X) : Prop :=
  ∀ φ : StrongDual 𝕜 E, Integrable (fun x ↦ φ (f x)) μ

/-- Unfolding equivalence for `IsLCSWeaklyIntegrable`. -/
@[grind =] lemma isLCSWeaklyIntegrable_iff {f : X → E} {μ : Measure X} :
    IsLCSWeaklyIntegrable 𝕜 f μ ↔ ∀ φ : StrongDual 𝕜 E, Integrable (fun x ↦ φ (f x)) μ :=
  Iff.rfl

/-- Every weakly $\mu$-integrable map is weakly $\mu$-measurable. -/
lemma IsLCSWeaklyIntegrable.isLCSWeaklyMeasurable {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) : IsLCSWeaklyMeasurable 𝕜 f μ :=
  fun φ ↦ (hf φ).aemeasurable

/-- For a weakly $\mu$-integrable map $f$, $\varphi \circ f$ is integrable for every
$\varphi \in E'$. -/
lemma IsLCSWeaklyIntegrable.integrable_apply {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) (φ : StrongDual 𝕜 E) :
    Integrable (fun x ↦ φ (f x)) μ :=
  hf φ

/-- The zero map $X \to E$ is weakly $\mu$-integrable. -/
lemma isLCSWeaklyIntegrable_zero (μ : Measure X) :
    IsLCSWeaklyIntegrable 𝕜 (0 : X → E) μ := fun φ ↦
  (funext fun _ ↦ map_zero φ) ▸ integrable_zero X 𝕜 μ

/-- The sum of two weakly $\mu$-integrable maps is weakly $\mu$-integrable. -/
lemma IsLCSWeaklyIntegrable.add {f g : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) (hg : IsLCSWeaklyIntegrable 𝕜 g μ) :
    IsLCSWeaklyIntegrable 𝕜 (f + g) μ := fun φ ↦
  (funext fun x ↦ map_add φ (f x) (g x)) ▸ (hf φ).add (hg φ)

/-- Negation preserves weak $\mu$-integrability. -/
lemma IsLCSWeaklyIntegrable.neg {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) : IsLCSWeaklyIntegrable 𝕜 (-f) μ := fun φ ↦
  (funext fun x ↦ map_neg φ (f x)) ▸ (hf φ).neg

/-- The difference of two weakly $\mu$-integrable maps is weakly $\mu$-integrable. -/
lemma IsLCSWeaklyIntegrable.sub {f g : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) (hg : IsLCSWeaklyIntegrable 𝕜 g μ) :
    IsLCSWeaklyIntegrable 𝕜 (f - g) μ := fun φ ↦
  (funext fun x ↦ map_sub φ (f x) (g x)) ▸ (hf φ).sub (hg φ)

/-- Scaling a weakly $\mu$-integrable map by $c \in \mathbb{K}$ preserves weak
$\mu$-integrability. -/
lemma IsLCSWeaklyIntegrable.const_smul {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) (c : 𝕜) :
    IsLCSWeaklyIntegrable 𝕜 (fun x ↦ c • f x) μ := fun φ ↦ by
  simpa only [map_smul, smul_eq_mul] using (hf φ).const_mul c

/-- Under a finite measure $\mu$, every constant map $X \to E$ is weakly $\mu$-integrable. -/
lemma isLCSWeaklyIntegrable_const {μ : Measure X} [IsFiniteMeasure μ] (v : E) :
    IsLCSWeaklyIntegrable 𝕜 (fun _ : X ↦ v) μ :=
  fun φ ↦ integrable_const (φ v)

/-- Multiplying a vector $v \in E$ by a $\mu$-integrable scalar function $g : X \to \mathbb{K}$
yields a weakly $\mu$-integrable map. -/
lemma isLCSWeaklyIntegrable_smul_const {g : X → 𝕜} {μ : Measure X}
    (hg : Integrable g μ) (v : E) :
    IsLCSWeaklyIntegrable 𝕜 (fun x ↦ g x • v) μ := fun φ ↦ by
  simpa only [map_smul, smul_eq_mul] using hg.mul_const (φ v)

/-- Multiplying a weakly $\mu$-integrable map by the indicator of a measurable set preserves weak
$\mu$-integrability. -/
lemma IsLCSWeaklyIntegrable.indicator {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) {s : Set X} (hs : MeasurableSet s) :
    IsLCSWeaklyIntegrable 𝕜 (s.indicator f) μ := fun φ ↦ by
  rw [show (fun x ↦ φ (s.indicator f x)) = s.indicator (fun x ↦ φ (f x)) from
    (Set.indicator_comp_of_zero (g := φ) (f := f) (s := s) (map_zero φ)).symm]
  exact (hf φ).indicator hs

/-- Composing a weakly $\mu$-integrable map with a continuous $\mathbb{K}$-linear map preserves
weak $\mu$-integrability. -/
lemma IsLCSWeaklyIntegrable.comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) (T : E →L[𝕜] F) :
    IsLCSWeaklyIntegrable 𝕜 (fun x ↦ T (f x)) μ :=
  fun ψ ↦ hf (ψ.comp T)

/-- Weak $\mu$-integrability is invariant under $\mu$-a.e. equality. -/
lemma IsLCSWeaklyIntegrable.congr_ae {f g : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) (hfg : f =ᵐ[μ] g) :
    IsLCSWeaklyIntegrable 𝕜 g μ := fun φ ↦
  (hf φ).congr (hfg.mono fun _ hx ↦ congr_arg φ hx)

variable (𝕜) in
/-- The weak integral functional in the algebraic bidual $(E')^*$, sending $\varphi \in E'$ to
$\int_X \varphi(f(x))\,d\mu(x)$ when `IsLCSWeaklyIntegrable 𝕜 f μ`, and $0$ otherwise. -/
noncomputable def weakIntegralDual (f : X → E) (μ : Measure X) :
    Module.Dual 𝕜 (StrongDual 𝕜 E) := by
  classical
  exact if hf : IsLCSWeaklyIntegrable 𝕜 f μ then
    { toFun := fun φ ↦ ∫ x, φ (f x) ∂μ
      map_add' := fun φ ψ ↦ integral_add (hf φ) (hf ψ)
      map_smul' := fun c φ ↦ by
        simpa only [smul_apply, smul_eq_mul, RingHom.id_apply] using
          integral_const_mul c (fun x ↦ φ (f x)) }
  else 0

/-- Evaluating `weakIntegralDual 𝕜 f μ` at $\varphi \in E'$ for a weakly $\mu$-integrable map $f$
gives $\int_X \varphi(f(x))\,d\mu(x)$. -/
@[grind =] lemma weakIntegralDual_apply {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) (φ : StrongDual 𝕜 E) :
    weakIntegralDual 𝕜 f μ φ = ∫ x, φ (f x) ∂μ := by
  classical
  simp only [weakIntegralDual, hf, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]

/-- Uniqueness of `weakIntegralDual 𝕜 f μ`. -/
lemma weakIntegralDual_unique {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) {Λ : Module.Dual 𝕜 (StrongDual 𝕜 E)}
    (hΛ : ∀ φ : StrongDual 𝕜 E, Λ φ = ∫ x, φ (f x) ∂μ) :
    Λ = weakIntegralDual 𝕜 f μ :=
  LinearMap.ext fun φ ↦ (hΛ φ).trans (weakIntegralDual_apply hf φ).symm

/-- When $f$ is not weakly $\mu$-integrable, `weakIntegralDual 𝕜 f μ` defaults to $0$. -/
lemma weakIntegralDual_eq_zero_of_not {f : X → E} {μ : Measure X}
    (hf : ¬ IsLCSWeaklyIntegrable 𝕜 f μ) :
    weakIntegralDual 𝕜 f μ = 0 := by
  classical
  simp only [weakIntegralDual, hf, ↓reduceDIte]

/-- The weak integral functional of the zero map is $0$. -/
@[simp] lemma weakIntegralDual_zero (μ : Measure X) :
    weakIntegralDual 𝕜 (0 : X → E) μ = 0 :=
  LinearMap.ext fun φ ↦ by
    rw [weakIntegralDual_apply (isLCSWeaklyIntegrable_zero (𝕜 := 𝕜) (E := E) μ)]
    simp

/-- Additivity of `weakIntegralDual` on weakly $\mu$-integrable maps. -/
lemma weakIntegralDual_add {f g : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) (hg : IsLCSWeaklyIntegrable 𝕜 g μ) :
    weakIntegralDual 𝕜 (f + g) μ = weakIntegralDual 𝕜 f μ + weakIntegralDual 𝕜 g μ :=
  LinearMap.ext fun φ ↦ by
    rw [weakIntegralDual_apply (hf.add hg), LinearMap.add_apply,
      weakIntegralDual_apply hf, weakIntegralDual_apply hg]
    simpa only [Pi.add_apply, map_add] using integral_add (hf φ) (hg φ)

/-- Negation identity for `weakIntegralDual` on weakly $\mu$-integrable maps. -/
lemma weakIntegralDual_neg {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) :
    weakIntegralDual 𝕜 (-f) μ = -weakIntegralDual 𝕜 f μ :=
  LinearMap.ext fun φ ↦ by
    rw [weakIntegralDual_apply hf.neg, LinearMap.neg_apply, weakIntegralDual_apply hf]
    simpa only [Pi.neg_apply, map_neg] using integral_neg (fun x ↦ φ (f x))

/-- Subtraction identity for `weakIntegralDual` on weakly $\mu$-integrable maps. -/
lemma weakIntegralDual_sub {f g : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) (hg : IsLCSWeaklyIntegrable 𝕜 g μ) :
    weakIntegralDual 𝕜 (f - g) μ = weakIntegralDual 𝕜 f μ - weakIntegralDual 𝕜 g μ :=
  LinearMap.ext fun φ ↦ by
    rw [weakIntegralDual_apply (hf.sub hg), LinearMap.sub_apply,
      weakIntegralDual_apply hf, weakIntegralDual_apply hg]
    simpa only [Pi.sub_apply, map_sub] using integral_sub (hf φ) (hg φ)

/-- Scalar homogeneity of `weakIntegralDual` on weakly $\mu$-integrable maps. -/
lemma weakIntegralDual_const_smul {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) (c : 𝕜) :
    weakIntegralDual 𝕜 (fun x ↦ c • f x) μ = c • weakIntegralDual 𝕜 f μ :=
  LinearMap.ext fun φ ↦ by
    rw [weakIntegralDual_apply (hf.const_smul c), LinearMap.smul_apply,
      weakIntegralDual_apply hf]
    simpa only [map_smul, smul_eq_mul] using integral_const_mul c (fun x ↦ φ (f x))

/-- `weakIntegralDual` is invariant under $\mu$-a.e. equality of weakly $\mu$-integrable maps. -/
lemma weakIntegralDual_congr_ae {f g : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) (hfg : f =ᵐ[μ] g) :
    weakIntegralDual 𝕜 f μ = weakIntegralDual 𝕜 g μ :=
  LinearMap.ext fun φ ↦ by
    rw [weakIntegralDual_apply hf, weakIntegralDual_apply (hf.congr_ae hfg)]
    exact integral_congr_ae (hfg.mono fun _ hx ↦ congr_arg φ hx)

/-- Composing a weakly $\mu$-integrable map with a continuous $\mathbb{K}$-linear map $T$
dualizes `weakIntegralDual` by precomposition with $T$. -/
lemma weakIntegralDual_comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) (T : E →L[𝕜] F) (ψ : StrongDual 𝕜 F) :
    weakIntegralDual 𝕜 (fun x ↦ T (f x)) μ ψ = weakIntegralDual 𝕜 f μ (ψ.comp T) := by
  rw [weakIntegralDual_apply (hf.comp_continuousLinearMap T), weakIntegralDual_apply hf]
  rfl

variable (𝕜) in
/-- A map $f : X \to E$ has a Pettis integral over $X$ with respect to $\mu$ if it is weakly
$\mu$-integrable and `weakIntegralDual 𝕜 f μ` lies in the range of the canonical evaluation map
$\iota_E : E \to (E')^*$. -/
@[expose]
def HasLCSPettisIntegral (f : X → E) (μ : Measure X) : Prop :=
  IsLCSWeaklyIntegrable 𝕜 f μ ∧
    weakIntegralDual 𝕜 f μ ∈ LinearMap.range (PaperLib.LocallyConvex.evalInAlgebraicBidual 𝕜 E)

/-- Unfolding equivalence for `HasLCSPettisIntegral`. -/
@[grind =] lemma hasLCSPettisIntegral_iff {f : X → E} {μ : Measure X} :
    HasLCSPettisIntegral 𝕜 f μ ↔
      IsLCSWeaklyIntegrable 𝕜 f μ ∧
        weakIntegralDual 𝕜 f μ ∈
          LinearMap.range (PaperLib.LocallyConvex.evalInAlgebraicBidual 𝕜 E) :=
  Iff.rfl

/-- Characterization of `HasLCSPettisIntegral 𝕜 f μ` via existence of $y \in E$ satisfying
$\varphi(y) = \int_X \varphi(f)\,d\mu$ for every $\varphi \in E'$. -/
theorem hasLCSPettisIntegral_iff_exists {f : X → E} {μ : Measure X} :
    HasLCSPettisIntegral 𝕜 f μ ↔
      IsLCSWeaklyIntegrable 𝕜 f μ ∧ ∃ y : E, ∀ φ : StrongDual 𝕜 E, φ y = ∫ x, φ (f x) ∂μ := by
  refine and_congr_right fun hf ↦ ?_
  rw [LinearMap.mem_range]
  refine exists_congr fun y ↦ ?_
  rw [LinearMap.ext_iff]
  exact forall_congr' fun φ ↦ by
    rw [PaperLib.LocallyConvex.evalInAlgebraicBidual_apply, weakIntegralDual_apply hf]

/-- Under `SeparatingDual 𝕜 E`, `HasLCSPettisIntegral 𝕜 f μ` is equivalent to weak
$\mu$-integrability together with existence and uniqueness of $y \in E$ satisfying
$\varphi(y) = \int_X \varphi(f)\,d\mu$ for all $\varphi \in E'$. -/
theorem hasLCSPettisIntegral_iff_existsUnique [SeparatingDual 𝕜 E]
    {f : X → E} {μ : Measure X} :
    HasLCSPettisIntegral 𝕜 f μ ↔
      IsLCSWeaklyIntegrable 𝕜 f μ ∧ ∃! y : E, ∀ φ : StrongDual 𝕜 E, φ y = ∫ x, φ (f x) ∂μ := by
  rw [hasLCSPettisIntegral_iff_exists]
  refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy, fun z hz ↦ ?_⟩, fun ⟨y, hy, _⟩ ↦ ⟨y, hy⟩⟩
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)]
  exact fun φ ↦ (hz φ).trans (hy φ).symm

/-- Every map with a whole-space Pettis integral is weakly $\mu$-integrable. -/
lemma HasLCSPettisIntegral.isLCSWeaklyIntegrable {f : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) : IsLCSWeaklyIntegrable 𝕜 f μ :=
  hf.1

/-- Every map with a whole-space Pettis integral is weakly $\mu$-measurable. -/
lemma HasLCSPettisIntegral.isLCSWeaklyMeasurable {f : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) : IsLCSWeaklyMeasurable 𝕜 f μ :=
  hf.1.isLCSWeaklyMeasurable

variable (𝕜) in
/-- The Pettis integral of $f : X \to E$ with respect to $\mu$: a vector $y \in E$ satisfying
$\iota_E(y) = \mathrm{weakIntegralDual}\,\mathbb{K}\,f\,\mu$ when `HasLCSPettisIntegral 𝕜 f μ`,
and $0$ otherwise. Under `SeparatingDual 𝕜 E`, this vector is unique. -/
noncomputable def lcsPettisIntegral (f : X → E) (μ : Measure X) : E := by
  classical
  exact if hf : HasLCSPettisIntegral 𝕜 f μ then (LinearMap.mem_range.mp hf.2).choose else 0

/-- Under `HasLCSPettisIntegral 𝕜 f μ`, the image of `lcsPettisIntegral 𝕜 f μ` in $(E')^*$ equals
`weakIntegralDual 𝕜 f μ`. -/
@[grind =] lemma evalInAlgebraicBidual_lcsPettisIntegral {f : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) :
    PaperLib.LocallyConvex.evalInAlgebraicBidual 𝕜 E (lcsPettisIntegral 𝕜 f μ) =
      weakIntegralDual 𝕜 f μ := by
  classical
  simp only [lcsPettisIntegral, hf, ↓reduceDIte]
  exact (LinearMap.mem_range.mp hf.2).choose_spec

/-- Evaluating $\varphi \in E'$ at `lcsPettisIntegral 𝕜 f μ` gives
$\int_X \varphi(f(x))\,d\mu(x)$. -/
@[grind =] theorem apply_lcsPettisIntegral {f : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) (φ : StrongDual 𝕜 E) :
    φ (lcsPettisIntegral 𝕜 f μ) = ∫ x, φ (f x) ∂μ := by
  rw [← PaperLib.LocallyConvex.evalInAlgebraicBidual_apply 𝕜 E,
    evalInAlgebraicBidual_lcsPettisIntegral hf, weakIntegralDual_apply hf.isLCSWeaklyIntegrable]

/-- Uniqueness of the Pettis integral under `SeparatingDual 𝕜 E`. -/
theorem eq_lcsPettisIntegral_of_forall_apply_eq [SeparatingDual 𝕜 E] {f : X → E} {μ : Measure X}
    (hf : IsLCSWeaklyIntegrable 𝕜 f μ) {y : E}
    (hy : ∀ φ : StrongDual 𝕜 E, φ y = ∫ x, φ (f x) ∂μ) :
    y = lcsPettisIntegral 𝕜 f μ := by
  have hP : HasLCSPettisIntegral 𝕜 f μ := hasLCSPettisIntegral_iff_exists.mpr ⟨hf, y, hy⟩
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)]
  exact fun φ ↦ (hy φ).trans (apply_lcsPettisIntegral hP φ).symm

/-- When `HasLCSPettisIntegral 𝕜 f μ` fails, `lcsPettisIntegral 𝕜 f μ` defaults to $0$. -/
lemma lcsPettisIntegral_eq_zero_of_not {f : X → E} {μ : Measure X}
    (hf : ¬ HasLCSPettisIntegral 𝕜 f μ) :
    lcsPettisIntegral 𝕜 f μ = 0 := by
  classical
  simp only [lcsPettisIntegral, hf, ↓reduceDIte]

/-- The zero map $X \to E$ has a Pettis integral over $X$. -/
lemma hasLCSPettisIntegral_zero (μ : Measure X) :
    HasLCSPettisIntegral 𝕜 (0 : X → E) μ :=
  hasLCSPettisIntegral_iff_exists.mpr ⟨isLCSWeaklyIntegrable_zero μ, 0, fun φ ↦ by simp⟩

/-- Under `SeparatingDual 𝕜 E`, the Pettis integral of the zero map is $0$. -/
@[simp] lemma lcsPettisIntegral_zero [SeparatingDual 𝕜 E] (μ : Measure X) :
    lcsPettisIntegral 𝕜 (0 : X → E) μ = 0 :=
  (eq_lcsPettisIntegral_of_forall_apply_eq (isLCSWeaklyIntegrable_zero μ)
    fun φ ↦ by simp).symm

/-- The sum of two maps with Pettis integrals has a Pettis integral. -/
lemma HasLCSPettisIntegral.add {f g : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) (hg : HasLCSPettisIntegral 𝕜 g μ) :
    HasLCSPettisIntegral 𝕜 (f + g) μ := by
  refine ⟨hf.isLCSWeaklyIntegrable.add hg.isLCSWeaklyIntegrable,
    lcsPettisIntegral 𝕜 f μ + lcsPettisIntegral 𝕜 g μ, ?_⟩
  rw [map_add, evalInAlgebraicBidual_lcsPettisIntegral hf,
    evalInAlgebraicBidual_lcsPettisIntegral hg,
    weakIntegralDual_add hf.isLCSWeaklyIntegrable hg.isLCSWeaklyIntegrable]

/-- Additivity of `lcsPettisIntegral` under `SeparatingDual 𝕜 E`. -/
lemma lcsPettisIntegral_add [SeparatingDual 𝕜 E] {f g : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) (hg : HasLCSPettisIntegral 𝕜 g μ) :
    lcsPettisIntegral 𝕜 (f + g) μ = lcsPettisIntegral 𝕜 f μ + lcsPettisIntegral 𝕜 g μ :=
  PaperLib.LocallyConvex.evalInAlgebraicBidual_injective 𝕜 E <| by
    rw [evalInAlgebraicBidual_lcsPettisIntegral (hf.add hg), map_add,
      evalInAlgebraicBidual_lcsPettisIntegral hf, evalInAlgebraicBidual_lcsPettisIntegral hg,
      weakIntegralDual_add hf.isLCSWeaklyIntegrable hg.isLCSWeaklyIntegrable]

/-- Scaling by $c \in \mathbb{K}$ preserves `HasLCSPettisIntegral`. -/
lemma HasLCSPettisIntegral.const_smul {f : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) (c : 𝕜) :
    HasLCSPettisIntegral 𝕜 (fun x ↦ c • f x) μ := by
  refine ⟨hf.isLCSWeaklyIntegrable.const_smul c, c • lcsPettisIntegral 𝕜 f μ, ?_⟩
  rw [map_smul, evalInAlgebraicBidual_lcsPettisIntegral hf,
    weakIntegralDual_const_smul hf.isLCSWeaklyIntegrable c]

/-- Scalar homogeneity of `lcsPettisIntegral` under `SeparatingDual 𝕜 E`. -/
lemma lcsPettisIntegral_const_smul [SeparatingDual 𝕜 E] {f : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) (c : 𝕜) :
    lcsPettisIntegral 𝕜 (fun x ↦ c • f x) μ = c • lcsPettisIntegral 𝕜 f μ :=
  PaperLib.LocallyConvex.evalInAlgebraicBidual_injective 𝕜 E <| by
    rw [evalInAlgebraicBidual_lcsPettisIntegral (hf.const_smul c), map_smul,
      evalInAlgebraicBidual_lcsPettisIntegral hf,
      weakIntegralDual_const_smul hf.isLCSWeaklyIntegrable c]

/-- Negation preserves `HasLCSPettisIntegral`. -/
lemma HasLCSPettisIntegral.neg {f : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) : HasLCSPettisIntegral 𝕜 (-f) μ := by
  refine ⟨hf.isLCSWeaklyIntegrable.neg, -lcsPettisIntegral 𝕜 f μ, ?_⟩
  rw [map_neg, evalInAlgebraicBidual_lcsPettisIntegral hf,
    weakIntegralDual_neg hf.isLCSWeaklyIntegrable]

/-- Negation identity for `lcsPettisIntegral` under `SeparatingDual 𝕜 E`. -/
lemma lcsPettisIntegral_neg [SeparatingDual 𝕜 E] {f : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) :
    lcsPettisIntegral 𝕜 (-f) μ = -lcsPettisIntegral 𝕜 f μ :=
  PaperLib.LocallyConvex.evalInAlgebraicBidual_injective 𝕜 E <| by
    rw [evalInAlgebraicBidual_lcsPettisIntegral hf.neg, map_neg,
      evalInAlgebraicBidual_lcsPettisIntegral hf, weakIntegralDual_neg hf.isLCSWeaklyIntegrable]

/-- Subtraction preserves `HasLCSPettisIntegral`. -/
lemma HasLCSPettisIntegral.sub {f g : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) (hg : HasLCSPettisIntegral 𝕜 g μ) :
    HasLCSPettisIntegral 𝕜 (f - g) μ := by
  refine ⟨hf.isLCSWeaklyIntegrable.sub hg.isLCSWeaklyIntegrable,
    lcsPettisIntegral 𝕜 f μ - lcsPettisIntegral 𝕜 g μ, ?_⟩
  rw [map_sub, evalInAlgebraicBidual_lcsPettisIntegral hf,
    evalInAlgebraicBidual_lcsPettisIntegral hg,
    weakIntegralDual_sub hf.isLCSWeaklyIntegrable hg.isLCSWeaklyIntegrable]

/-- Subtraction identity for `lcsPettisIntegral` under `SeparatingDual 𝕜 E`. -/
lemma lcsPettisIntegral_sub [SeparatingDual 𝕜 E] {f g : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) (hg : HasLCSPettisIntegral 𝕜 g μ) :
    lcsPettisIntegral 𝕜 (f - g) μ = lcsPettisIntegral 𝕜 f μ - lcsPettisIntegral 𝕜 g μ :=
  PaperLib.LocallyConvex.evalInAlgebraicBidual_injective 𝕜 E <| by
    rw [evalInAlgebraicBidual_lcsPettisIntegral (hf.sub hg), map_sub,
      evalInAlgebraicBidual_lcsPettisIntegral hf, evalInAlgebraicBidual_lcsPettisIntegral hg,
      weakIntegralDual_sub hf.isLCSWeaklyIntegrable hg.isLCSWeaklyIntegrable]

/-- Under a finite measure $\mu$, every constant map $X \to E$ has a Pettis integral. -/
lemma hasLCSPettisIntegral_const {μ : Measure X} [IsFiniteMeasure μ] (v : E) :
    HasLCSPettisIntegral 𝕜 (fun _ : X ↦ v) μ :=
  hasLCSPettisIntegral_iff_exists.mpr
    ⟨isLCSWeaklyIntegrable_const v, ((μ.real Set.univ : ℝ) : 𝕜) • v, fun φ ↦ by
      rw [map_smul, integral_const, RCLike.real_smul_eq_coe_smul (K := 𝕜)]⟩

/-- Under a finite measure $\mu$ and `SeparatingDual 𝕜 E`, the Pettis integral of the constant map
$v$ equals $\mu.\mathrm{real}(\mathrm{univ}) \cdot v$. -/
lemma lcsPettisIntegral_const [SeparatingDual 𝕜 E] {μ : Measure X} [IsFiniteMeasure μ] (v : E) :
    lcsPettisIntegral 𝕜 (fun _ : X ↦ v) μ = ((μ.real Set.univ : ℝ) : 𝕜) • v :=
  (eq_lcsPettisIntegral_of_forall_apply_eq (isLCSWeaklyIntegrable_const v) fun φ ↦ by
    rw [map_smul, integral_const, RCLike.real_smul_eq_coe_smul (K := 𝕜)]).symm

/-- Multiplying a vector $v \in E$ by a $\mu$-integrable scalar function $g : X \to \mathbb{K}$
yields a map with a Pettis integral. -/
lemma hasLCSPettisIntegral_smul_const {g : X → 𝕜} {μ : Measure X}
    (hg : Integrable g μ) (v : E) :
    HasLCSPettisIntegral 𝕜 (fun x ↦ g x • v) μ :=
  hasLCSPettisIntegral_iff_exists.mpr
    ⟨isLCSWeaklyIntegrable_smul_const hg v, (∫ x, g x ∂μ) • v, fun φ ↦ by
      simpa only [map_smul, smul_eq_mul] using (integral_mul_const (φ v) g).symm⟩

/-- Under `SeparatingDual 𝕜 E`, the Pettis integral of $x \mapsto g(x) \cdot v$ for integrable
$g : X \to \mathbb{K}$ equals $(\int_X g\,d\mu) \cdot v$. -/
lemma lcsPettisIntegral_smul_const [SeparatingDual 𝕜 E] {g : X → 𝕜} {μ : Measure X}
    (hg : Integrable g μ) (v : E) :
    lcsPettisIntegral 𝕜 (fun x ↦ g x • v) μ = (∫ x, g x ∂μ) • v :=
  (eq_lcsPettisIntegral_of_forall_apply_eq (isLCSWeaklyIntegrable_smul_const hg v) fun φ ↦ by
    simpa only [map_smul, smul_eq_mul] using (integral_mul_const (φ v) g).symm).symm

/-- A finite sum of maps with Pettis integrals has a Pettis integral. -/
lemma hasLCSPettisIntegral_finsetSum {ι : Type*} (s : Finset ι) {f : ι → X → E}
    {μ : Measure X} (hf : ∀ i ∈ s, HasLCSPettisIntegral 𝕜 (f i) μ) :
    HasLCSPettisIntegral 𝕜 (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasLCSPettisIntegral_zero (𝕜 := 𝕜) (E := E) μ
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact hfa.add hfs

/-- Finite additivity of `lcsPettisIntegral` over a `Finset` under `SeparatingDual 𝕜 E`. -/
lemma lcsPettisIntegral_finsetSum [SeparatingDual 𝕜 E] {ι : Type*} (s : Finset ι)
    {f : ι → X → E} {μ : Measure X} (hf : ∀ i ∈ s, HasLCSPettisIntegral 𝕜 (f i) μ) :
    lcsPettisIntegral 𝕜 (fun x ↦ ∑ i ∈ s, f i x) μ =
      ∑ i ∈ s, lcsPettisIntegral 𝕜 (f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact lcsPettisIntegral_zero (𝕜 := 𝕜) (E := E) μ
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs_all : ∀ i ∈ s, HasLCSPettisIntegral 𝕜 (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfs := hasLCSPettisIntegral_finsetSum s hfs_all
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum, lcsPettisIntegral_add hfa hfs, Finset.sum_insert ha, ih hfs_all]

/-- `HasLCSPettisIntegral` is invariant under $\mu$-a.e. equality. -/
lemma HasLCSPettisIntegral.congr_ae {f g : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) (hfg : f =ᵐ[μ] g) :
    HasLCSPettisIntegral 𝕜 g μ :=
  ⟨hf.isLCSWeaklyIntegrable.congr_ae hfg,
    weakIntegralDual_congr_ae hf.isLCSWeaklyIntegrable hfg ▸ hf.2⟩

/-- Under `SeparatingDual 𝕜 E`, `lcsPettisIntegral` is invariant under $\mu$-a.e. equality. -/
lemma lcsPettisIntegral_congr_ae [SeparatingDual 𝕜 E] {f g : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) (hfg : f =ᵐ[μ] g) :
    lcsPettisIntegral 𝕜 f μ = lcsPettisIntegral 𝕜 g μ :=
  PaperLib.LocallyConvex.evalInAlgebraicBidual_injective 𝕜 E <| by
    rw [evalInAlgebraicBidual_lcsPettisIntegral hf,
      evalInAlgebraicBidual_lcsPettisIntegral (hf.congr_ae hfg),
      weakIntegralDual_congr_ae hf.isLCSWeaklyIntegrable hfg]

/-- Composing a map having a Pettis integral with a continuous $\mathbb{K}$-linear map $T$
preserves `HasLCSPettisIntegral`. -/
lemma HasLCSPettisIntegral.comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] {f : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) (T : E →L[𝕜] F) :
    HasLCSPettisIntegral 𝕜 (fun x ↦ T (f x)) μ :=
  hasLCSPettisIntegral_iff_exists.mpr
    ⟨hf.isLCSWeaklyIntegrable.comp_continuousLinearMap T, T (lcsPettisIntegral 𝕜 f μ),
      fun ψ ↦ apply_lcsPettisIntegral hf (ψ.comp T)⟩

/-- Under `SeparatingDual 𝕜 F`, a continuous $\mathbb{K}$-linear map $T : E \to_L F$ commutes with
`lcsPettisIntegral`. -/
theorem lcsPettisIntegral_comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] [SeparatingDual 𝕜 F] {f : X → E} {μ : Measure X}
    (hf : HasLCSPettisIntegral 𝕜 f μ) (T : E →L[𝕜] F) :
    lcsPettisIntegral 𝕜 (fun x ↦ T (f x)) μ = T (lcsPettisIntegral 𝕜 f μ) :=
  (eq_lcsPettisIntegral_of_forall_apply_eq (hf.isLCSWeaklyIntegrable.comp_continuousLinearMap T)
    fun ψ ↦ apply_lcsPettisIntegral hf (ψ.comp T)).symm

variable (𝕜) in
/-- A map $f : X \to E$ is Pettis $\mu$-integrable (in the locally convex sense) if
$\mathbf{1}_s f$ has a Pettis integral in $E$ for every measurable set $s \subseteq X$. -/
@[expose]
def IsLCSPettisIntegrable (f : X → E) (μ : Measure X) : Prop :=
  ∀ s : Set X, MeasurableSet s → HasLCSPettisIntegral 𝕜 (s.indicator f) μ

/-- Unfolding equivalence for `IsLCSPettisIntegrable`. -/
@[grind =] lemma isLCSPettisIntegrable_iff {f : X → E} {μ : Measure X} :
    IsLCSPettisIntegrable 𝕜 f μ ↔
      ∀ s : Set X, MeasurableSet s → HasLCSPettisIntegral 𝕜 (s.indicator f) μ :=
  Iff.rfl

/-- Characterization of `IsLCSPettisIntegrable 𝕜 f μ` via weak integrability and existence of a
set-integral vector $y_s \in E$ for every measurable set $s \subseteq X$. -/
theorem isLCSPettisIntegrable_iff_exists {f : X → E} {μ : Measure X} :
    IsLCSPettisIntegrable 𝕜 f μ ↔
      IsLCSWeaklyIntegrable 𝕜 f μ ∧
        ∀ s : Set X, MeasurableSet s →
          ∃ y : E, ∀ φ : StrongDual 𝕜 E, φ y = ∫ x in s, φ (f x) ∂μ := by
  constructor
  · intro hf
    have hX : HasLCSPettisIntegral 𝕜 f μ := by
      simpa only [Set.indicator_univ] using hf Set.univ MeasurableSet.univ
    refine ⟨hX.isLCSWeaklyIntegrable, fun s hs ↦ ?_⟩
    obtain ⟨_, y, hy⟩ := hasLCSPettisIntegral_iff_exists.mp (hf s hs)
    refine ⟨y, fun φ ↦ ?_⟩
    rw [hy φ, show (fun x ↦ φ (s.indicator f x)) = s.indicator (fun x ↦ φ (f x)) from
      (Set.indicator_comp_of_zero (g := φ) (f := f) (s := s) (map_zero φ)).symm,
      integral_indicator hs]
  · rintro ⟨hf, hset⟩ s hs
    refine hasLCSPettisIntegral_iff_exists.mpr ⟨hf.indicator hs, ?_⟩
    obtain ⟨y, hy⟩ := hset s hs
    refine ⟨y, fun φ ↦ ?_⟩
    rw [hy φ, show (fun x ↦ φ (s.indicator f x)) = s.indicator (fun x ↦ φ (f x)) from
      (Set.indicator_comp_of_zero (g := φ) (f := f) (s := s) (map_zero φ)).symm,
      integral_indicator hs]

/-- Under `SeparatingDual 𝕜 E`, `IsLCSPettisIntegrable 𝕜 f μ` is equivalent to weak
$\mu$-integrability together with existence and uniqueness of a Pettis set-integral vector in $E$
for every measurable set $s \subseteq X$. -/
theorem isLCSPettisIntegrable_iff_existsUnique [SeparatingDual 𝕜 E]
    {f : X → E} {μ : Measure X} :
    IsLCSPettisIntegrable 𝕜 f μ ↔
      IsLCSWeaklyIntegrable 𝕜 f μ ∧
        ∀ s : Set X, MeasurableSet s →
          ∃! y : E, ∀ φ : StrongDual 𝕜 E, φ y = ∫ x in s, φ (f x) ∂μ := by
  rw [isLCSPettisIntegrable_iff_exists]
  refine and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy, fun z hz ↦ ?_⟩, fun ⟨y, hy, _⟩ ↦ ⟨y, hy⟩⟩
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)]
  exact fun φ ↦ (hz φ).trans (hy φ).symm

/-- Every Pettis $\mu$-integrable map has a whole-space Pettis integral. -/
lemma IsLCSPettisIntegrable.hasLCSPettisIntegral {f : X → E} {μ : Measure X}
    (hf : IsLCSPettisIntegrable 𝕜 f μ) : HasLCSPettisIntegral 𝕜 f μ := by
  simpa only [Set.indicator_univ] using hf Set.univ MeasurableSet.univ

/-- Every Pettis $\mu$-integrable map is weakly $\mu$-integrable. -/
lemma IsLCSPettisIntegrable.isLCSWeaklyIntegrable {f : X → E} {μ : Measure X}
    (hf : IsLCSPettisIntegrable 𝕜 f μ) : IsLCSWeaklyIntegrable 𝕜 f μ :=
  hf.hasLCSPettisIntegral.isLCSWeaklyIntegrable

/-- Every Pettis $\mu$-integrable map is weakly $\mu$-measurable. -/
lemma IsLCSPettisIntegrable.isLCSWeaklyMeasurable {f : X → E} {μ : Measure X}
    (hf : IsLCSPettisIntegrable 𝕜 f μ) : IsLCSWeaklyMeasurable 𝕜 f μ :=
  hf.isLCSWeaklyIntegrable.isLCSWeaklyMeasurable

/-- Multiplying a Pettis $\mu$-integrable map by the indicator of a measurable set preserves
Pettis $\mu$-integrability. -/
lemma IsLCSPettisIntegrable.indicator {f : X → E} {μ : Measure X}
    (hf : IsLCSPettisIntegrable 𝕜 f μ) {s : Set X} (hs : MeasurableSet s) :
    IsLCSPettisIntegrable 𝕜 (s.indicator f) μ := fun t ht ↦ by
  simpa only [Set.indicator_indicator] using hf (t ∩ s) (ht.inter hs)

/-- The zero map $X \to E$ is Pettis $\mu$-integrable. -/
lemma isLCSPettisIntegrable_zero (μ : Measure X) :
    IsLCSPettisIntegrable 𝕜 (0 : X → E) μ := fun _ _ ↦ by
  simpa only [Set.indicator_zero'] using hasLCSPettisIntegral_zero (𝕜 := 𝕜) (E := E) μ

/-- The sum of two Pettis $\mu$-integrable maps is Pettis $\mu$-integrable. -/
lemma IsLCSPettisIntegrable.add {f g : X → E} {μ : Measure X}
    (hf : IsLCSPettisIntegrable 𝕜 f μ) (hg : IsLCSPettisIntegrable 𝕜 g μ) :
    IsLCSPettisIntegrable 𝕜 (f + g) μ := fun s hs ↦
  Set.indicator_add' s f g ▸ (hf s hs).add (hg s hs)

/-- Scaling a Pettis $\mu$-integrable map by $c \in \mathbb{K}$ preserves Pettis
$\mu$-integrability. -/
lemma IsLCSPettisIntegrable.const_smul {f : X → E} {μ : Measure X}
    (hf : IsLCSPettisIntegrable 𝕜 f μ) (c : 𝕜) :
    IsLCSPettisIntegrable 𝕜 (fun x ↦ c • f x) μ := fun s hs ↦
  Set.indicator_comp_of_zero (g := fun v : E ↦ c • v) (smul_zero c) ▸ (hf s hs).const_smul c

/-- Negation preserves Pettis $\mu$-integrability. -/
lemma IsLCSPettisIntegrable.neg {f : X → E} {μ : Measure X}
    (hf : IsLCSPettisIntegrable 𝕜 f μ) : IsLCSPettisIntegrable 𝕜 (-f) μ := fun s hs ↦
  Set.indicator_neg' s f ▸ (hf s hs).neg

/-- The difference of two Pettis $\mu$-integrable maps is Pettis $\mu$-integrable. -/
lemma IsLCSPettisIntegrable.sub {f g : X → E} {μ : Measure X}
    (hf : IsLCSPettisIntegrable 𝕜 f μ) (hg : IsLCSPettisIntegrable 𝕜 g μ) :
    IsLCSPettisIntegrable 𝕜 (f - g) μ := fun s hs ↦
  Set.indicator_sub' s f g ▸ (hf s hs).sub (hg s hs)

/-- Under a finite measure $\mu$, every constant map $X \to E$ is Pettis $\mu$-integrable. -/
lemma isLCSPettisIntegrable_const {μ : Measure X} [IsFiniteMeasure μ] (v : E) :
    IsLCSPettisIntegrable 𝕜 (fun _ : X ↦ v) μ := fun s hs ↦ by
  refine hasLCSPettisIntegral_iff_exists.mpr
    ⟨(isLCSWeaklyIntegrable_const v).indicator hs, ((μ.real s : ℝ) : 𝕜) • v, fun φ ↦ ?_⟩
  rw [show (fun x ↦ φ (s.indicator (fun _ ↦ v) x)) = s.indicator (fun _ ↦ φ v) from
    (Set.indicator_comp_of_zero (g := φ) (f := fun _ ↦ v) (s := s) (map_zero φ)).symm,
    integral_indicator hs, setIntegral_const, map_smul,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]

/-- Multiplying a vector $v \in E$ by a $\mu$-integrable scalar function $g : X \to \mathbb{K}$
is Pettis $\mu$-integrable. -/
lemma isLCSPettisIntegrable_smul_const {g : X → 𝕜} {μ : Measure X}
    (hg : Integrable g μ) (v : E) :
    IsLCSPettisIntegrable 𝕜 (fun x ↦ g x • v) μ := fun s hs ↦ by
  have hcomp : s.indicator (fun x ↦ g x • v) = fun x ↦ (s.indicator g x) • v :=
    Set.indicator_comp_of_zero (g := fun c : 𝕜 ↦ c • v) (zero_smul 𝕜 v)
  rw [hcomp]
  exact hasLCSPettisIntegral_smul_const (hg.indicator hs) v

/-- A finite sum of Pettis $\mu$-integrable maps is Pettis $\mu$-integrable. -/
lemma isLCSPettisIntegrable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → X → E}
    {μ : Measure X} (hf : ∀ i ∈ s, IsLCSPettisIntegrable 𝕜 (f i) μ) :
    IsLCSPettisIntegrable 𝕜 (fun x ↦ ∑ i ∈ s, f i x) μ := fun t ht ↦ by
  have hsum : t.indicator (fun x ↦ ∑ i ∈ s, f i x) = fun x ↦ ∑ i ∈ s, t.indicator (f i) x := by
    ext x
    by_cases hx : x ∈ t <;> simp [hx]
  rw [hsum]
  exact hasLCSPettisIntegral_finsetSum s fun i hi ↦ hf i hi t ht

/-- Pettis $\mu$-integrability is invariant under $\mu$-a.e. equality. -/
lemma IsLCSPettisIntegrable.congr_ae {f g : X → E} {μ : Measure X}
    (hf : IsLCSPettisIntegrable 𝕜 f μ) (hfg : f =ᵐ[μ] g) :
    IsLCSPettisIntegrable 𝕜 g μ := fun s hs ↦
  (hf s hs).congr_ae (hfg.mono fun x hx ↦ by simp only [Set.indicator, hx])

/-- Composing a Pettis $\mu$-integrable map with a continuous $\mathbb{K}$-linear map $T$ preserves
Pettis $\mu$-integrability. -/
lemma IsLCSPettisIntegrable.comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] {f : X → E} {μ : Measure X}
    (hf : IsLCSPettisIntegrable 𝕜 f μ) (T : E →L[𝕜] F) :
    IsLCSPettisIntegrable 𝕜 (fun x ↦ T (f x)) μ := fun s hs ↦ by
  rw [show s.indicator (fun x ↦ T (f x)) = fun x ↦ T (s.indicator f x) from
    Set.indicator_comp_of_zero (g := T) (map_zero T)]
  exact (hf s hs).comp_continuousLinearMap T

variable (𝕜) in
/-- The induced Pettis vector measure $\nu_f(s) := \int_{\mathrm{P}} \mathbf{1}_s f\,d\mu$. -/
@[expose]
noncomputable def lcsPettisVectorMeasure (f : X → E) (μ : Measure X) (s : Set X) : E :=
  lcsPettisIntegral 𝕜 (s.indicator f) μ

/-- Evaluation of `lcsPettisVectorMeasure 𝕜 f μ s` as `lcsPettisIntegral 𝕜 (s.indicator f) μ`. -/
@[simp, grind =] lemma lcsPettisVectorMeasure_apply (f : X → E) (μ : Measure X) (s : Set X) :
    lcsPettisVectorMeasure 𝕜 f μ s = lcsPettisIntegral 𝕜 (s.indicator f) μ := rfl

/-- Under `SeparatingDual 𝕜 E`, `lcsPettisVectorMeasure 𝕜 f μ ∅ = 0`. -/
lemma lcsPettisVectorMeasure_empty [SeparatingDual 𝕜 E] (f : X → E) (μ : Measure X) :
    lcsPettisVectorMeasure 𝕜 f μ ∅ = 0 := by
  rw [lcsPettisVectorMeasure_apply, Set.indicator_empty]
  exact lcsPettisIntegral_zero μ

/-- On `Set.univ`, `lcsPettisVectorMeasure 𝕜 f μ Set.univ = lcsPettisIntegral 𝕜 f μ`. -/
lemma lcsPettisVectorMeasure_univ (f : X → E) (μ : Measure X) :
    lcsPettisVectorMeasure 𝕜 f μ Set.univ = lcsPettisIntegral 𝕜 f μ := by
  rw [lcsPettisVectorMeasure_apply, Set.indicator_univ]

/-- Under `SeparatingDual 𝕜 E`, the Pettis vector measure of the zero map vanishes everywhere. -/
lemma lcsPettisVectorMeasure_zero [SeparatingDual 𝕜 E] (μ : Measure X) (s : Set X) :
    lcsPettisVectorMeasure 𝕜 (0 : X → E) μ s = 0 := by
  rw [lcsPettisVectorMeasure_apply, Set.indicator_zero', lcsPettisIntegral_zero]

/-- Evaluating $\varphi \in E'$ at `lcsPettisVectorMeasure 𝕜 f μ s` gives
$\int_s \varphi(f(x))\,d\mu(x)$ for measurable $s$. -/
lemma apply_lcsPettisVectorMeasure {f : X → E} {μ : Measure X} (hf : IsLCSPettisIntegrable 𝕜 f μ)
    {s : Set X} (hs : MeasurableSet s) (φ : StrongDual 𝕜 E) :
    φ (lcsPettisVectorMeasure 𝕜 f μ s) = ∫ x in s, φ (f x) ∂μ := by
  rw [lcsPettisVectorMeasure_apply, apply_lcsPettisIntegral (hf s hs),
    show (fun x ↦ φ (s.indicator f x)) = s.indicator (fun x ↦ φ (f x)) from
      (Set.indicator_comp_of_zero (g := φ) (f := f) (s := s) (map_zero φ)).symm,
    integral_indicator hs]

/-- Finite additivity $\nu_f(s \cup t) = \nu_f(s) + \nu_f(t)$ on disjoint measurable sets under
`SeparatingDual 𝕜 E`. -/
theorem lcsPettisVectorMeasure_union [SeparatingDual 𝕜 E] {f : X → E} {μ : Measure X}
    (hf : IsLCSPettisIntegrable 𝕜 f μ) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hd : Disjoint s t) :
    lcsPettisVectorMeasure 𝕜 f μ (s ∪ t) =
      lcsPettisVectorMeasure 𝕜 f μ s + lcsPettisVectorMeasure 𝕜 f μ t := by
  have hunion : (s ∪ t).indicator f = s.indicator f + t.indicator f :=
    Set.indicator_union_of_disjoint hd f
  rw [lcsPettisVectorMeasure_apply, hunion, lcsPettisIntegral_add (hf s hs) (hf t ht),
    lcsPettisVectorMeasure_apply, lcsPettisVectorMeasure_apply]

/-- Weak countable additivity $\sum_{k=0}^\infty \varphi(\nu_f(A_k)) =
\varphi(\nu_f(\bigcup_k A_k))$ on pairwise disjoint measurable sets. -/
theorem hasSum_apply_lcsPettisVectorMeasure {f : X → E} {μ : Measure X}
    (hf : IsLCSPettisIntegrable 𝕜 f μ) {A : ℕ → Set X} (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise (Function.onFun Disjoint A)) (φ : StrongDual 𝕜 E) :
    HasSum (fun k ↦ φ (lcsPettisVectorMeasure 𝕜 f μ (A k)))
      (φ (lcsPettisVectorMeasure 𝕜 f μ (⋃ k, A k))) := by
  simp_rw [apply_lcsPettisVectorMeasure hf (hA_meas _),
    apply_lcsPettisVectorMeasure hf (MeasurableSet.iUnion hA_meas)]
  exact hasSum_integral_iUnion hA_meas hA_disj
    (hf.isLCSWeaklyIntegrable φ).integrableOn

end PositiveMeasure

section RealNormedBridge

variable {X B : Type*} [MeasurableSpace X] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- For a real normed space $B$, `IsLCSWeaklyMeasurable ℝ f μ` coincides with
`IsAEWeaklyMeasurable f μ`. -/
theorem isLCSWeaklyMeasurable_real_iff_isAEWeaklyMeasurable {f : X → B} {μ : Measure X} :
    IsLCSWeaklyMeasurable ℝ f μ ↔ IsAEWeaklyMeasurable f μ := by
  rw [isLCSWeaklyMeasurable_iff_aestronglyMeasurable, isAEWeaklyMeasurable_iff]

/-- For a real normed space $B$, `IsLCSWeaklyIntegrable ℝ f μ` coincides with
`IsDunfordIntegrable f μ`. -/
theorem isLCSWeaklyIntegrable_real_iff_isDunfordIntegrable {f : X → B} {μ : Measure X} :
    IsLCSWeaklyIntegrable ℝ f μ ↔ IsDunfordIntegrable f μ := by
  rw [isLCSWeaklyIntegrable_iff, isDunfordIntegrable_iff]

/-- For a real normed space $B$, `HasLCSPettisIntegral ℝ f μ` coincides with
`HasPettisExpectation f μ`. -/
theorem hasLCSPettisIntegral_real_iff_hasPettisExpectation {f : X → B} {μ : Measure X} :
    HasLCSPettisIntegral ℝ f μ ↔ HasPettisExpectation f μ := by
  rw [hasLCSPettisIntegral_iff_exists, hasPettisExpectation_iff,
    isLCSWeaklyIntegrable_real_iff_isDunfordIntegrable]

/-- For a real normed space $B$, `IsLCSPettisIntegrable ℝ f μ` coincides with
`MeasureTheory.IsPettisIntegrable f μ`. -/
theorem isLCSPettisIntegrable_real_iff_isPettisIntegrable {f : X → B} {μ : Measure X} :
    IsLCSPettisIntegrable ℝ f μ ↔ _root_.MeasureTheory.IsPettisIntegrable f μ := by
  simp only [isLCSPettisIntegrable_iff, isPettisIntegrable_iff,
    hasLCSPettisIntegral_real_iff_hasPettisExpectation]

/-- For a real normed space $B$, `lcsPettisIntegral ℝ f μ` equals `pettisExpectation f μ`. -/
theorem lcsPettisIntegral_real_eq_pettisExpectation (f : X → B) (μ : Measure X) :
    lcsPettisIntegral ℝ f μ = pettisExpectation f μ := by
  by_cases hf : HasLCSPettisIntegral ℝ f μ
  · have hP : HasPettisExpectation f μ :=
      hasLCSPettisIntegral_real_iff_hasPettisExpectation.mp hf
    exact eq_pettisExpectation_of_forall_apply_eq hP.isDunfordIntegrable
      fun φ ↦ apply_lcsPettisIntegral hf φ
  · have hnotP : ¬ HasPettisExpectation f μ :=
      mt hasLCSPettisIntegral_real_iff_hasPettisExpectation.mpr hf
    rw [lcsPettisIntegral_eq_zero_of_not hf,
      pettisExpectation_eq_zero_of_not_hasPettisExpectation hnotP]

/-- For a real normed space $B$, `lcsPettisVectorMeasure ℝ f μ` equals
`pettisVectorMeasure f μ`. -/
theorem lcsPettisVectorMeasure_real_eq_pettisVectorMeasure (f : X → B) (μ : Measure X)
    (s : Set X) :
    lcsPettisVectorMeasure ℝ f μ s = pettisVectorMeasure f μ s :=
  lcsPettisIntegral_real_eq_pettisExpectation (s.indicator f) μ

end RealNormedBridge

end PaperLib.MeasureTheory
