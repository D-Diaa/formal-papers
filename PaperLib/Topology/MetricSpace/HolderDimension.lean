module

public import PaperLib.Topology.MetricSpace.BoxDimension
public import PaperLib.Dynamics.Semigroup.BoxDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import PaperLib.Topology.MetricSpace.ProductBoxDimension

/-!
# Bi-Hölder Mappings, Admissible Metric Changes, and Hölder Dimension

This module formalizes bi-Hölder mappings (`Metric.BiHolderOnWith`, `Metric.BiHolderWith`,
`Metric.IsBiHolderOn`, `Metric.IsBiHolder`), admissible bi-Hölder metric changes
(`Metric.IsAdmissibleMetric`), and the Hölder dimension `Metric.holderDim` of a metric space,
defined as the infimum of Hausdorff dimensions over all admissible metrics.

We prove the compositional, topological, and induced-metric calculus for bi-Hölder maps and
admissible metric changes, establish invariance of `Metric.holderDim` under admissible metric
changes and bi-Hölder equivalences, prove that admissible metric changes preserve finiteness of
upper box-counting dimension (`Metric.IsAdmissibleMetric.upperBoxDim_lt_top_iff`,
`Metric.IsAdmissibleMetric.hasFiniteUpperBoxDim_iff`), bridge `Metric.upperBoxDim` with
`Metric.eUpperBoxDim` / `coveringNumber` asymptotics, and evaluate `Metric.holderDim` on `[0, 1]`,
`ℝ`, and snowflaked intervals.

## Main declarations

- `Metric.BiHolderOnWith`, `Metric.BiHolderWith`, `Metric.IsBiHolderOn`, `Metric.IsBiHolder`:
  quantitative and existential bi-Hölder predicates on subsets and globally.
- `Metric.IsAdmissibleMetric`, `Metric.holderDim`: bi-Hölder-equivalent metric changes on a fixed
  carrier and the resulting infimal Hausdorff dimension.
- `Metric.IsAdmissibleMetric.refl`, `Metric.IsAdmissibleMetric.symm`,
  `Metric.IsAdmissibleMetric.trans`, `Metric.IsAdmissibleMetric.homeomorph`,
  `Metric.IsAdmissibleMetric.of_biHolder_embedding`: equivalence relation properties, homeomorphic
  equivalence, and induced-metric embeddings.
- `Metric.holderDim_le_dimH`, `Metric.holderDim_eq_of_isAdmissibleMetric`,
  `Metric.holderDim_eq_of_isBiHolder_equiv`: upper bounds and bi-Hölder invariance of
  `Metric.holderDim`.
- `Metric.IsAdmissibleMetric.upperBoxDim_lt_top_iff`,
  `Metric.IsAdmissibleMetric.hasFiniteUpperBoxDim_iff`: admissible metric changes preserve
  finiteness of upper box-counting dimension.
- `Metric.coe_upperBoxDim_eq_limsup_coveringNumber_of_totallyBounded`,
  `Metric.realUpperBoxDim_eq_toReal_upperBoxDim_of_totallyBounded`: logarithmic covering-number
  and real-valued bridge on totally bounded sets.
- `Metric.biHolderWith_toSnowflaking`, `Metric.not_isBiHolder_sq_real`,
  `Metric.holderDim_Icc_zero_one`, `Metric.holderDim_real`,
  `Metric.holderDim_snowflaking_Icc_zero_one`: positive and negative bi-Hölder witnesses and exact
  evaluations.
-/

public section

open Bornology Filter Set Topology
open scoped ENNReal NNReal

namespace Metric

/-! ### Bi-Hölder Mappings -/

section BiHolder

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map $f : X \to Y$ between pseudometric spaces is $(c, C, \alpha, \beta)$-bi-Hölder on a
subset $s \subseteq X$ if $c, C, \alpha, \beta > 0$ and
$c \, d_X(x, y)^\alpha \le d_Y(f(x), f(y)) \le C \, d_X(x, y)^\beta$ for all $x, y \in s$. -/
def BiHolderOnWith (c C α β : ℝ) (f : X → Y) (s : Set X) : Prop :=
  0 < c ∧ 0 < C ∧ 0 < α ∧ 0 < β ∧
    ∀ x ∈ s, ∀ y ∈ s, c * dist x y ^ α ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y ^ β

/-- A map $f : X \to Y$ between pseudometric spaces is globally $(c, C, \alpha, \beta)$-bi-Hölder
if $c, C, \alpha, \beta > 0$ and
$c \, d_X(x, y)^\alpha \le d_Y(f(x), f(y)) \le C \, d_X(x, y)^\beta$ for all $x, y \in X$. -/
def BiHolderWith (c C α β : ℝ) (f : X → Y) : Prop :=
  0 < c ∧ 0 < C ∧ 0 < α ∧ 0 < β ∧
    ∀ x y : X, c * dist x y ^ α ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y ^ β

/-- A map $f : X \to Y$ is bi-Hölder on a subset $s \subseteq X$ if it satisfies
`Metric.BiHolderOnWith c C α β f s` for some positive constants $c, C, \alpha, \beta$. -/
def IsBiHolderOn (f : X → Y) (s : Set X) : Prop :=
  ∃ c C α β, BiHolderOnWith c C α β f s

/-- A map $f : X \to Y$ is globally bi-Hölder if it satisfies `Metric.BiHolderWith c C α β f` for
some positive constants $c, C, \alpha, \beta$. -/
def IsBiHolder (f : X → Y) : Prop :=
  ∃ c C α β, BiHolderWith c C α β f

section BasicAPI

variable {c C α β : ℝ} {f : X → Y} {s t : Set X}

/-- Logical characterization of `Metric.BiHolderOnWith`. -/
@[grind =]
theorem biHolderOnWith_iff :
    BiHolderOnWith c C α β f s ↔
      0 < c ∧ 0 < C ∧ 0 < α ∧ 0 < β ∧
        ∀ x ∈ s, ∀ y ∈ s,
          c * dist x y ^ α ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y ^ β :=
  Iff.rfl

/-- Definitional unfolding of `Metric.BiHolderOnWith`. -/
theorem biHolderOnWith_def :
    BiHolderOnWith c C α β f s =
      (0 < c ∧ 0 < C ∧ 0 < α ∧ 0 < β ∧
        ∀ x ∈ s, ∀ y ∈ s,
          c * dist x y ^ α ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y ^ β) :=
  propext biHolderOnWith_iff

/-- Logical characterization of `Metric.BiHolderWith`. -/
@[grind =]
theorem biHolderWith_iff :
    BiHolderWith c C α β f ↔
      0 < c ∧ 0 < C ∧ 0 < α ∧ 0 < β ∧
        ∀ x y : X, c * dist x y ^ α ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y ^ β :=
  Iff.rfl

/-- Definitional unfolding of `Metric.BiHolderWith`. -/
theorem biHolderWith_def :
    BiHolderWith c C α β f =
      (0 < c ∧ 0 < C ∧ 0 < α ∧ 0 < β ∧
        ∀ x y : X, c * dist x y ^ α ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y ^ β) :=
  propext biHolderWith_iff

/-- Existential characterization of `Metric.IsBiHolderOn`. -/
@[grind =]
theorem isBiHolderOn_iff :
    IsBiHolderOn f s ↔ ∃ c C α β, BiHolderOnWith c C α β f s :=
  Iff.rfl

/-- Definitional unfolding of `Metric.IsBiHolderOn`. -/
theorem isBiHolderOn_def :
    IsBiHolderOn f s = (∃ c C α β, BiHolderOnWith c C α β f s) :=
  propext isBiHolderOn_iff

/-- Existential characterization of `Metric.IsBiHolder`. -/
@[grind =]
theorem isBiHolder_iff :
    IsBiHolder f ↔ ∃ c C α β, BiHolderWith c C α β f :=
  Iff.rfl

/-- Definitional unfolding of `Metric.IsBiHolder`. -/
theorem isBiHolder_def :
    IsBiHolder f = (∃ c C α β, BiHolderWith c C α β f) :=
  propext isBiHolder_iff

/-- A map is $(c, C, \alpha, \beta)$-bi-Hölder on `Set.univ` if and only if it is globally
$(c, C, \alpha, \beta)$-bi-Hölder. -/
@[simp, grind =]
theorem biHolderOnWith_univ :
    BiHolderOnWith c C α β f univ ↔ BiHolderWith c C α β f := by
  simp [biHolderOnWith_iff, biHolderWith_iff]

/-- A map is bi-Hölder on `Set.univ` if and only if it is globally bi-Hölder. -/
@[simp, grind =]
theorem isBiHolderOn_univ : IsBiHolderOn f univ ↔ IsBiHolder f := by
  simp [isBiHolderOn_iff, isBiHolder_iff]

/-- Restricting a globally $(c, C, \alpha, \beta)$-bi-Hölder map to any subset preserves the
constants and exponents. -/
protected theorem BiHolderWith.biHolderOnWith (hf : BiHolderWith c C α β f) :
    BiHolderOnWith c C α β f s :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun x _ y _ ↦ hf.2.2.2.2 x y⟩

/-- Restricting a globally bi-Hölder map to any subset yields a bi-Hölder map on that subset. -/
protected theorem IsBiHolder.isBiHolderOn (hf : IsBiHolder f) : IsBiHolderOn f s :=
  let ⟨c, C, α, β, h⟩ := hf; ⟨c, C, α, β, h.biHolderOnWith⟩

/-- Subset monotonicity of `Metric.BiHolderOnWith`. -/
@[gcongr]
theorem BiHolderOnWith.mono (hf : BiHolderOnWith c C α β f t) (hst : s ⊆ t) :
    BiHolderOnWith c C α β f s :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun x hx y hy ↦ hf.2.2.2.2 x (hst hx) y (hst hy)⟩

/-- Subset monotonicity of `Metric.IsBiHolderOn`. -/
@[gcongr]
theorem IsBiHolderOn.mono (hf : IsBiHolderOn f t) (hst : s ⊆ t) : IsBiHolderOn f s :=
  let ⟨c, C, α, β, h⟩ := hf; ⟨c, C, α, β, h.mono hst⟩

/-- The identity map is globally $(1, 1, 1, 1)$-bi-Hölder. -/
protected theorem BiHolderWith.id : BiHolderWith 1 1 1 1 (id : X → X) :=
  ⟨one_pos, one_pos, one_pos, one_pos, fun x y ↦ by simp⟩

/-- The identity map is globally bi-Hölder. -/
protected theorem IsBiHolder.id : IsBiHolder (id : X → X) :=
  ⟨1, 1, 1, 1, BiHolderWith.id⟩

/-- The identity map is $(1, 1, 1, 1)$-bi-Hölder on every subset. -/
protected theorem BiHolderOnWith.id : BiHolderOnWith 1 1 1 1 (id : X → X) s :=
  BiHolderWith.id.biHolderOnWith

/-- The identity map is bi-Hölder on every subset. -/
protected theorem IsBiHolderOn.id : IsBiHolderOn (id : X → X) s :=
  IsBiHolder.id.isBiHolderOn

end BasicAPI

section ContinuityAndInjectivity

variable {c C α β : ℝ} {f : X → Y} {s : Set X}

private lemma dist_eq_zero_of_mul_rpow_le_zero {x y : X} {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (h : c * dist x y ^ α ≤ 0) : dist x y = 0 := by
  have hpow_le : dist x y ^ α ≤ 0 := nonpos_of_mul_nonpos_right h hc
  have hpow_eq : dist x y ^ α = 0 := le_antisymm hpow_le (Real.rpow_nonneg dist_nonneg α)
  exact (Real.rpow_eq_zero dist_nonneg hα.ne').mp hpow_eq

/-- Any map satisfying `Metric.BiHolderOnWith` on a subset $s$ of a metric space is injective on
$s$. -/
theorem BiHolderOnWith.injOn {Z : Type*} [MetricSpace Z] {f : Z → Y} {s : Set Z}
    (hf : BiHolderOnWith c C α β f s) : s.InjOn f := by
  intro x hx y hy hxy
  have hle : c * dist x y ^ α ≤ 0 := by simpa [hxy] using (hf.2.2.2.2 x hx y hy).1
  exact dist_eq_zero.mp (dist_eq_zero_of_mul_rpow_le_zero hf.1 hf.2.2.1 hle)

/-- Any globally $(c, C, \alpha, \beta)$-bi-Hölder map from a metric space is injective. -/
protected theorem BiHolderWith.injective {Z : Type*} [MetricSpace Z] {f : Z → Y}
    (hf : BiHolderWith c C α β f) : Function.Injective f :=
  fun x y hxy ↦ (biHolderOnWith_univ.mpr hf).injOn (mem_univ x) (mem_univ y) hxy

/-- Any map that is bi-Hölder on a subset $s$ of a metric space is injective on $s$. -/
theorem IsBiHolderOn.injOn {Z : Type*} [MetricSpace Z] {f : Z → Y} {s : Set Z}
    (hf : IsBiHolderOn f s) : s.InjOn f :=
  let ⟨_, _, _, _, h⟩ := hf; h.injOn

/-- Any globally bi-Hölder map from a metric space is injective. -/
protected theorem IsBiHolder.injective {Z : Type*} [MetricSpace Z] {f : Z → Y}
    (hf : IsBiHolder f) : Function.Injective f :=
  let ⟨_, _, _, _, h⟩ := hf; h.injective

/-- Any map satisfying `Metric.BiHolderOnWith c C α β f s` is uniformly continuous on $s$. -/
protected theorem BiHolderOnWith.uniformContinuousOn (hf : BiHolderOnWith c C α β f s) :
    UniformContinuousOn f s := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  let δ : ℝ := (ε / C) ^ β⁻¹
  have hC : 0 < C := hf.2.1
  have hβ : 0 < β := hf.2.2.2.1
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hC) β⁻¹
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  have hpow : dist x y ^ β < δ ^ β :=
    Real.rpow_lt_rpow dist_nonneg hxy hβ
  have hδβ : δ ^ β = ε / C := by
    dsimp [δ]
    rw [← Real.rpow_mul (div_pos hε hC).le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  calc
    dist (f x) (f y) ≤ C * dist x y ^ β := (hf.2.2.2.2 x hx y hy).2
    _ < C * δ ^ β := mul_lt_mul_of_pos_left hpow hC
    _ = ε := by rw [hδβ, mul_div_cancel₀ ε hC.ne']

/-- Any map satisfying `Metric.BiHolderOnWith c C α β f s` is continuous on $s$. -/
protected theorem BiHolderOnWith.continuousOn (hf : BiHolderOnWith c C α β f s) :
    ContinuousOn f s :=
  hf.uniformContinuousOn.continuousOn

/-- Any map that is bi-Hölder on $s$ is continuous on $s$. -/
protected theorem IsBiHolderOn.continuousOn (hf : IsBiHolderOn f s) : ContinuousOn f s :=
  let ⟨_, _, _, _, h⟩ := hf; h.continuousOn

/-- Any globally $(c, C, \alpha, \beta)$-bi-Hölder map is uniformly continuous. -/
protected theorem BiHolderWith.uniformContinuous (hf : BiHolderWith c C α β f) :
    UniformContinuous f :=
  uniformContinuousOn_univ.mp (biHolderOnWith_univ.mpr hf).uniformContinuousOn

/-- Any globally $(c, C, \alpha, \beta)$-bi-Hölder map is continuous. -/
protected theorem BiHolderWith.continuous (hf : BiHolderWith c C α β f) : Continuous f :=
  hf.uniformContinuous.continuous

/-- Any globally bi-Hölder map is continuous. -/
protected theorem IsBiHolder.continuous (hf : IsBiHolder f) : Continuous f :=
  let ⟨_, _, _, _, h⟩ := hf; h.continuous

end ContinuityAndInjectivity

section CompositionAndSymmetry

variable {Z : Type*} [PseudoMetricSpace Z]
variable {c₁ C₁ α₁ β₁ c₂ C₂ α₂ β₂ : ℝ} {f : X → Y} {g : Y → Z} {s : Set X} {u : Set Y}

/-- Composition of subset-localized bi-Hölder maps: if $f$ maps $s$ into $u$, $f$ is
$(c_1, C_1, \alpha_1, \beta_1)$-bi-Hölder on $s$, and $g$ is
$(c_2, C_2, \alpha_2, \beta_2)$-bi-Hölder on $u$, then $g \circ f$ is
$(c_2 c_1^{\alpha_2}, C_2 C_1^{\beta_2}, \alpha_1 \alpha_2, \beta_1 \beta_2)$-bi-Hölder on
$s$. -/
protected theorem BiHolderOnWith.comp (hg : BiHolderOnWith c₂ C₂ α₂ β₂ g u)
    (hf : BiHolderOnWith c₁ C₁ α₁ β₁ f s) (hmaps : MapsTo f s u) :
    BiHolderOnWith (c₂ * c₁ ^ α₂) (C₂ * C₁ ^ β₂) (α₁ * α₂) (β₁ * β₂) (g ∘ f) s := by
  refine ⟨mul_pos hg.1 (Real.rpow_pos_of_pos hf.1 α₂),
    mul_pos hg.2.1 (Real.rpow_pos_of_pos hf.2.1 β₂),
    mul_pos hf.2.2.1 hg.2.2.1, mul_pos hf.2.2.2.1 hg.2.2.2.1, fun x hx y hy ↦ ?_⟩
  obtain ⟨hf_lo, hf_hi⟩ := hf.2.2.2.2 x hx y hy
  obtain ⟨hg_lo, hg_hi⟩ := hg.2.2.2.2 (f x) (hmaps hx) (f y) (hmaps hy)
  constructor
  · calc
      (c₂ * c₁ ^ α₂) * dist x y ^ (α₁ * α₂)
        = c₂ * (c₁ ^ α₂ * (dist x y ^ α₁) ^ α₂) := by
          rw [mul_assoc, Real.rpow_mul dist_nonneg]
      _ = c₂ * (c₁ * dist x y ^ α₁) ^ α₂ := by
          rw [Real.mul_rpow hf.1.le (Real.rpow_nonneg dist_nonneg α₁)]
      _ ≤ c₂ * dist (f x) (f y) ^ α₂ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (mul_nonneg hf.1.le (Real.rpow_nonneg dist_nonneg _))
              hf_lo hg.2.2.1.le) hg.1.le
      _ ≤ dist ((g ∘ f) x) ((g ∘ f) y) := hg_lo
  · calc
      dist ((g ∘ f) x) ((g ∘ f) y)
        ≤ C₂ * dist (f x) (f y) ^ β₂ := hg_hi
      _ ≤ C₂ * (C₁ * dist x y ^ β₁) ^ β₂ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hf_hi hg.2.2.2.1.le) hg.2.1.le
      _ = C₂ * (C₁ ^ β₂ * (dist x y ^ β₁) ^ β₂) := by
          rw [Real.mul_rpow hf.2.1.le (Real.rpow_nonneg dist_nonneg β₁)]
      _ = (C₂ * C₁ ^ β₂) * dist x y ^ (β₁ * β₂) := by
          rw [← mul_assoc, ← Real.rpow_mul dist_nonneg]

/-- Composition of globally bi-Hölder maps: if $f$ is $(c_1, C_1, \alpha_1, \beta_1)$-bi-Hölder
and $g$ is $(c_2, C_2, \alpha_2, \beta_2)$-bi-Hölder, then $g \circ f$ is
$(c_2 c_1^{\alpha_2}, C_2 C_1^{\beta_2}, \alpha_1 \alpha_2, \beta_1 \beta_2)$-bi-Hölder. -/
protected theorem BiHolderWith.comp (hg : BiHolderWith c₂ C₂ α₂ β₂ g)
    (hf : BiHolderWith c₁ C₁ α₁ β₁ f) :
    BiHolderWith (c₂ * c₁ ^ α₂) (C₂ * C₁ ^ β₂) (α₁ * α₂) (β₁ * β₂) (g ∘ f) :=
  biHolderOnWith_univ.mp <|
    (biHolderOnWith_univ.mpr hg).comp (biHolderOnWith_univ.mpr hf) (mapsTo_univ f univ)

/-- Composition of subset-localized bi-Hölder maps preserves `Metric.IsBiHolderOn`. -/
protected theorem IsBiHolderOn.comp (hg : IsBiHolderOn g u) (hf : IsBiHolderOn f s)
    (hmaps : MapsTo f s u) : IsBiHolderOn (g ∘ f) s := by
  rcases hf with ⟨c₁, C₁, α₁, β₁, hf⟩
  rcases hg with ⟨c₂, C₂, α₂, β₂, hg⟩
  exact ⟨_, _, _, _, hg.comp hf hmaps⟩

/-- Composition of globally bi-Hölder maps preserves `Metric.IsBiHolder`. -/
protected theorem IsBiHolder.comp (hg : IsBiHolder g) (hf : IsBiHolder f) :
    IsBiHolder (g ∘ f) := by
  rcases hf with ⟨c₁, C₁, α₁, β₁, hf⟩
  rcases hg with ⟨c₂, C₂, α₂, β₂, hg⟩
  exact ⟨_, _, _, _, hg.comp hf⟩

/-- Inverse symmetry for quantitative bi-Hölder equivalences: if $e : X \simeq Y$ is
$(c, C, \alpha, \beta)$-bi-Hölder, then $e^{-1} : Y \simeq X$ is
$(C^{-\beta^{-1}}, c^{-\alpha^{-1}}, \beta^{-1}, \alpha^{-1})$-bi-Hölder. -/
theorem _root_.Equiv.biHolderWith_symm {c C α β : ℝ} {e : X ≃ Y} (he : BiHolderWith c C α β e) :
    BiHolderWith (C⁻¹ ^ β⁻¹) (c⁻¹ ^ α⁻¹) β⁻¹ α⁻¹ e.symm := by
  have hc : 0 < c := he.1
  have hC : 0 < C := he.2.1
  have hα : 0 < α := he.2.2.1
  have hβ : 0 < β := he.2.2.2.1
  refine ⟨Real.rpow_pos_of_pos (inv_pos.mpr hC) β⁻¹,
    Real.rpow_pos_of_pos (inv_pos.mpr hc) α⁻¹, inv_pos.mpr hβ, inv_pos.mpr hα, fun y₁ y₂ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := he.2.2.2.2 (e.symm y₁) (e.symm y₂)
  rw [e.apply_symm_apply, e.apply_symm_apply] at hlo hhi
  constructor
  · have hmul : C⁻¹ * dist y₁ y₂ ≤ dist (e.symm y₁) (e.symm y₂) ^ β :=
      (inv_mul_le_iff₀ hC).mpr hhi
    calc
      C⁻¹ ^ β⁻¹ * dist y₁ y₂ ^ β⁻¹
        = (C⁻¹ * dist y₁ y₂) ^ β⁻¹ :=
          (Real.mul_rpow (inv_nonneg.mpr hC.le) dist_nonneg).symm
      _ ≤ (dist (e.symm y₁) (e.symm y₂) ^ β) ^ β⁻¹ := by gcongr
      _ = dist (e.symm y₁) (e.symm y₂) :=
          Real.rpow_rpow_inv dist_nonneg hβ.ne'
  · have hmul : dist (e.symm y₁) (e.symm y₂) ^ α ≤ c⁻¹ * dist y₁ y₂ :=
      (le_inv_mul_iff₀ hc).mpr hlo
    calc
      dist (e.symm y₁) (e.symm y₂)
        = (dist (e.symm y₁) (e.symm y₂) ^ α) ^ α⁻¹ :=
          (Real.rpow_rpow_inv dist_nonneg hα.ne').symm
      _ ≤ (c⁻¹ * dist y₁ y₂) ^ α⁻¹ := by gcongr
      _ = c⁻¹ ^ α⁻¹ * dist y₁ y₂ ^ α⁻¹ :=
          Real.mul_rpow (inv_nonneg.mpr hc.le) dist_nonneg

/-- Inverse symmetry for bi-Hölder equivalences: if $e : X \simeq Y$ is bi-Hölder, then
$e^{-1} : Y \simeq X$ is bi-Hölder. -/
theorem _root_.Equiv.isBiHolder_symm {e : X ≃ Y} (he : IsBiHolder e) : IsBiHolder e.symm :=
  let ⟨_, _, _, _, h⟩ := he; ⟨_, _, _, _, e.biHolderWith_symm h⟩

/-- An equivalence $e : X \simeq Y$ has bi-Hölder inverse if and only if $e$ is bi-Hölder. -/
@[simp]
theorem _root_.Equiv.isBiHolder_symm_iff {e : X ≃ Y} :
    IsBiHolder e.symm ↔ IsBiHolder e :=
  ⟨fun h ↦ e.symm_symm ▸ e.symm.isBiHolder_symm h, e.isBiHolder_symm⟩

end CompositionAndSymmetry

end BiHolder

/-! ### Admissible Metric Changes and Hölder Dimension -/

section AdmissibleAndHolderDim

/-- A metric $\rho$ on a metric space $(X, d)$ is *admissible* if the identity map between $(X, d)$
and $(X, \rho)$ is bi-Hölder, i.e., there exist constants $c, C, \alpha, \beta > 0$ such that
$c \, d(x, y)^\alpha \le \rho(x, y) \le C \, d(x, y)^\beta$ for all $x, y \in X$. -/
def IsAdmissibleMetric {X : Type*} [m : MetricSpace X] (ρ : MetricSpace X) : Prop :=
  ∃ c C α β : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧ 0 < β ∧
    ∀ x y : X,
      c * @dist X m.toDist x y ^ α ≤ @dist X ρ.toDist x y ∧
        @dist X ρ.toDist x y ≤ C * @dist X m.toDist x y ^ β

/-- The Hölder dimension $\dim_{\mathrm{H}}^{\mathrm{Hol}}(X) \in [0, \infty]$ of a metric space
$(X, d)$ is the infimum of the Hausdorff dimensions $\dim_{\mathrm{H}}(X, \rho)$ over all
admissible metrics $\rho$ on $X$. -/
noncomputable def holderDim (X : Type*) [m : MetricSpace X] : ℝ≥0∞ :=
  ⨅ (ρ : MetricSpace X) (_ : @IsAdmissibleMetric X m ρ), @dimH X ρ.toEMetricSpace Set.univ

section BasicAPI

variable {X : Type*}

/-- Logical characterization of `Metric.IsAdmissibleMetric`. -/
@[simp, grind =]
theorem isAdmissibleMetric_iff [m : MetricSpace X] {ρ : MetricSpace X} :
    @IsAdmissibleMetric X m ρ ↔
      ∃ c C α β : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧ 0 < β ∧
        ∀ x y : X,
          c * @dist X m.toDist x y ^ α ≤ @dist X ρ.toDist x y ∧
            @dist X ρ.toDist x y ≤ C * @dist X m.toDist x y ^ β :=
  Iff.rfl

/-- Definitional unfolding of `Metric.IsAdmissibleMetric`. -/
theorem isAdmissibleMetric_def [m : MetricSpace X] {ρ : MetricSpace X} :
    @IsAdmissibleMetric X m ρ =
      (∃ c C α β : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧ 0 < β ∧
        ∀ x y : X,
          c * @dist X m.toDist x y ^ α ≤ @dist X ρ.toDist x y ∧
            @dist X ρ.toDist x y ≤ C * @dist X m.toDist x y ^ β) :=
  propext (@isAdmissibleMetric_iff X m ρ)

/-- Definitional unfolding of `Metric.holderDim`. -/
theorem holderDim_def (X : Type*) [m : MetricSpace X] :
    holderDim X =
      ⨅ (ρ : MetricSpace X) (_ : @IsAdmissibleMetric X m ρ), @dimH X ρ.toEMetricSpace Set.univ := by
  unfold holderDim
  rfl

/-- Every metric space is an admissible metric change of itself. -/
theorem IsAdmissibleMetric.refl [m : MetricSpace X] : @IsAdmissibleMetric X m m :=
  ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, fun x y ↦ by simp⟩

/-- Symmetry of admissible metric changes: if $\rho$ is admissible with respect to $m$, then $m$ is
admissible with respect to $\rho$. -/
theorem IsAdmissibleMetric.symm {m ρ : MetricSpace X} (hρ : @IsAdmissibleMetric X m ρ) :
    @IsAdmissibleMetric X ρ m := by
  rcases hρ with ⟨c, C, α, β, hc, hC, hα, hβ, hbound⟩
  have hbi : @BiHolderWith X X m.toPseudoMetricSpace ρ.toPseudoMetricSpace c C α β id :=
    ⟨hc, hC, hα, hβ, fun x y ↦ hbound x y⟩
  have heqv := @Equiv.biHolderWith_symm X X m.toPseudoMetricSpace ρ.toPseudoMetricSpace
    c C α β (Equiv.refl X) hbi
  exact ⟨C⁻¹ ^ β⁻¹, c⁻¹ ^ α⁻¹, β⁻¹, α⁻¹, heqv.1, heqv.2.1, heqv.2.2.1, heqv.2.2.2.1,
    fun x y ↦ heqv.2.2.2.2 x y⟩

/-- Transitivity of admissible metric changes: if $\rho_1$ is admissible with respect to $m$ and
$\rho_2$ is admissible with respect to $\rho_1$, then $\rho_2$ is admissible with respect to
$m$. -/
theorem IsAdmissibleMetric.trans {m ρ₁ ρ₂ : MetricSpace X}
    (h₁ : @IsAdmissibleMetric X m ρ₁) (h₂ : @IsAdmissibleMetric X ρ₁ ρ₂) :
    @IsAdmissibleMetric X m ρ₂ := by
  rcases h₁ with ⟨c₁, C₁, α₁, β₁, hc₁, hC₁, hα₁, hβ₁, hb₁⟩
  rcases h₂ with ⟨c₂, C₂, α₂, β₂, hc₂, hC₂, hα₂, hβ₂, hb₂⟩
  have hbi₁ : @BiHolderWith X X m.toPseudoMetricSpace ρ₁.toPseudoMetricSpace c₁ C₁ α₁ β₁ id :=
    ⟨hc₁, hC₁, hα₁, hβ₁, fun x y ↦ hb₁ x y⟩
  have hbi₂ : @BiHolderWith X X ρ₁.toPseudoMetricSpace ρ₂.toPseudoMetricSpace c₂ C₂ α₂ β₂ id :=
    ⟨hc₂, hC₂, hα₂, hβ₂, fun x y ↦ hb₂ x y⟩
  have hcomp := @BiHolderWith.comp X X m.toPseudoMetricSpace ρ₁.toPseudoMetricSpace
    X ρ₂.toPseudoMetricSpace c₁ C₁ α₁ β₁ c₂ C₂ α₂ β₂ id id hbi₂ hbi₁
  exact ⟨_, _, _, _, hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1,
    fun x y ↦ hcomp.2.2.2.2 x y⟩

/-- Every admissible metric change preserves continuity of the identity map in the forward
direction. -/
theorem IsAdmissibleMetric.continuous_id [m : MetricSpace X] {ρ : MetricSpace X}
    (hρ : @IsAdmissibleMetric X m ρ) :
    @Continuous X X m.toUniformSpace.toTopologicalSpace ρ.toUniformSpace.toTopologicalSpace id := by
  rcases hρ with ⟨c, C, α, β, hc, hC, hα, hβ, hb⟩
  have hbi : @BiHolderWith X X m.toPseudoMetricSpace ρ.toPseudoMetricSpace c C α β id :=
    ⟨hc, hC, hα, hβ, fun x y ↦ hb x y⟩
  exact @BiHolderWith.continuous X X m.toPseudoMetricSpace ρ.toPseudoMetricSpace c C α β id hbi

/-- Every admissible metric change preserves continuity of the identity map in the reverse
direction. -/
theorem IsAdmissibleMetric.continuous_id_symm [m : MetricSpace X] {ρ : MetricSpace X}
    (hρ : @IsAdmissibleMetric X m ρ) :
    @Continuous X X ρ.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace id :=
  @IsAdmissibleMetric.continuous_id X ρ m (@IsAdmissibleMetric.symm X m ρ hρ)

/-- Every admissible metric change $\rho$ on $(X, m)$ induces a canonical homeomorphism
$\mathrm{id} : (X, m) \simeq_{\mathrm{t}} (X, \rho)$. -/
def IsAdmissibleMetric.homeomorph [m : MetricSpace X] {ρ : MetricSpace X}
    (hρ : @IsAdmissibleMetric X m ρ) :
    @Homeomorph X X m.toUniformSpace.toTopologicalSpace ρ.toUniformSpace.toTopologicalSpace :=
  @Homeomorph.mk X X m.toUniformSpace.toTopologicalSpace ρ.toUniformSpace.toTopologicalSpace
    (Equiv.refl X) (@IsAdmissibleMetric.continuous_id X m ρ hρ)
    (@IsAdmissibleMetric.continuous_id_symm X m ρ hρ)

end BasicAPI

section EmbeddingsAndInvariance

/-- Pulling a metric back along a $(c, C, \alpha, \beta)$-bi-Hölder map $f : X \to Y$ yields an
admissible metric on $X$. -/
theorem IsAdmissibleMetric.of_biHolderWith {X Y : Type*} [mX : MetricSpace X] [mY : MetricSpace Y]
    {c C α β : ℝ} {f : X → Y} (hf : BiHolderWith c C α β f) :
    @IsAdmissibleMetric X mX (MetricSpace.induced f hf.injective mY) :=
  ⟨c, C, α, β, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun x y ↦ hf.2.2.2.2 x y⟩

/-- Pulling a metric back along a bi-Hölder map $f : X \to Y$ yields an admissible metric on
$X$. -/
theorem IsAdmissibleMetric.of_isBiHolder {X Y : Type*} [mX : MetricSpace X] [mY : MetricSpace Y]
    {f : X → Y} (hf : IsBiHolder f) :
    @IsAdmissibleMetric X mX (MetricSpace.induced f hf.injective mY) :=
  let ⟨_, _, _, _, h⟩ := hf; IsAdmissibleMetric.of_biHolderWith h

/-- The Hausdorff dimension of $(X, \mathrm{induced}(f))$ equals the Hausdorff dimension of the
range of $f$ in $Y$. -/
theorem dimH_induced_eq_dimH_range {X Y : Type*} [mY : MetricSpace Y] {f : X → Y}
    (hf : Function.Injective f) :
    @dimH X (MetricSpace.induced f hf mY).toEMetricSpace Set.univ = dimH (Set.range f) := by
  have hiso : @Isometry X Y (MetricSpace.induced f hf mY).toPseudoEMetricSpace _ f :=
    @Isometry.of_dist_eq X Y (MetricSpace.induced f hf mY).toPseudoMetricSpace _ f
      fun _ _ ↦ rfl
  simpa only [image_univ] using
    (@Isometry.dimH_image X Y (MetricSpace.induced f hf mY).toEMetricSpace _ f hiso univ).symm

/-- Given a $(c, C, \alpha, \beta)$-bi-Hölder embedding $f : X \to Y$, the induced metric on $X$
is admissible and its Hausdorff dimension equals $\dim_{\mathrm{H}}(\mathrm{range}(f))$. -/
theorem IsAdmissibleMetric.of_biHolder_embedding {X Y : Type*} [mX : MetricSpace X]
    [mY : MetricSpace Y] {c C α β : ℝ} {f : X → Y} (hf : BiHolderWith c C α β f) :
    @IsAdmissibleMetric X mX (MetricSpace.induced f hf.injective mY) ∧
      @dimH X (MetricSpace.induced f hf.injective mY).toEMetricSpace Set.univ =
        dimH (Set.range f) :=
  ⟨IsAdmissibleMetric.of_biHolderWith hf, dimH_induced_eq_dimH_range hf.injective⟩

/-- The Hölder dimension of a metric space $(X, d)$ is bounded above by its Hausdorff dimension
$\dim_{\mathrm{H}}(X)$. -/
theorem holderDim_le_dimH (X : Type*) [m : MetricSpace X] :
    holderDim X ≤ dimH (Set.univ : Set X) := by
  rw [holderDim_def]
  exact iInf₂_le (f := fun (ρ : MetricSpace X) (_ : @IsAdmissibleMetric X m ρ) ↦
    @dimH X ρ.toEMetricSpace Set.univ) m IsAdmissibleMetric.refl

/-- For every admissible metric $\rho$ on $X$,
$\dim_{\mathrm{H}}^{\mathrm{Hol}}(X) \le \dim_{\mathrm{H}}(X, \rho)$. -/
theorem holderDim_le_of_isAdmissibleMetric {X : Type*} [m : MetricSpace X] (ρ : MetricSpace X)
    (hρ : @IsAdmissibleMetric X m ρ) :
    @holderDim X m ≤ @dimH X ρ.toEMetricSpace Set.univ := by
  rw [@holderDim_def X m]
  exact iInf₂_le (f := fun (σ : MetricSpace X) (_ : @IsAdmissibleMetric X m σ) ↦
    @dimH X σ.toEMetricSpace Set.univ) ρ hρ

/-- For any bi-Hölder map $f : X \to Y$,
$\dim_{\mathrm{H}}^{\mathrm{Hol}}(X) \le \dim_{\mathrm{H}}(\mathrm{range}(f))$. -/
theorem BiHolderWith.holderDim_le_dimH_range {X Y : Type*} [mX : MetricSpace X] [mY : MetricSpace Y]
    {c C α β : ℝ} {f : X → Y} (hf : BiHolderWith c C α β f) :
    holderDim X ≤ dimH (Set.range f) := by
  obtain ⟨hadm, hdim⟩ := IsAdmissibleMetric.of_biHolder_embedding hf
  exact (@holderDim_le_of_isAdmissibleMetric X mX (MetricSpace.induced f hf.injective mY)
    hadm).trans_eq hdim

/-- For any bi-Hölder map $f : X \to Y$,
$\dim_{\mathrm{H}}^{\mathrm{Hol}}(X) \le \dim_{\mathrm{H}}(\mathrm{range}(f))$. -/
theorem IsBiHolder.holderDim_le_dimH_range {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : IsBiHolder f) :
    holderDim X ≤ dimH (Set.range f) :=
  let ⟨_, _, _, _, h⟩ := hf; h.holderDim_le_dimH_range

/-- Admissible metric changes leave `Metric.holderDim` invariant: if $\rho$ is admissible on
$(X, m)$, then $\dim_{\mathrm{H}}^{\mathrm{Hol}}(X, m) = \dim_{\mathrm{H}}^{\mathrm{Hol}}(X, \rho)$.
-/
theorem holderDim_eq_of_isAdmissibleMetric {X : Type*} {m ρ : MetricSpace X}
    (hρ : @IsAdmissibleMetric X m ρ) :
    @holderDim X m = @holderDim X ρ := by
  refine le_antisymm ?_ ?_
  · rw [@holderDim_def X ρ]
    exact le_iInf₂ fun σ hσ ↦
      @holderDim_le_of_isAdmissibleMetric X m σ (@IsAdmissibleMetric.trans X m ρ σ hρ hσ)
  · rw [@holderDim_def X m]
    exact le_iInf₂ fun σ hσ ↦
      @holderDim_le_of_isAdmissibleMetric X ρ σ
        (@IsAdmissibleMetric.trans X ρ m σ (@IsAdmissibleMetric.symm X m ρ hρ) hσ)

private lemma holderDim_le_of_isBiHolder_equiv {A B : Type*} [mA : MetricSpace A]
    [mB : MetricSpace B] (φ : A ≃ B) (hφ : IsBiHolder φ) :
    holderDim A ≤ holderDim B := by
  rw [holderDim_def (X := B)]
  refine le_iInf₂ fun ρB hρB ↦ ?_
  rcases hφ with ⟨c₁, C₁, α₁, β₁, hφw⟩
  rcases hρB with ⟨c₂, C₂, α₂, β₂, hc₂, hC₂, hα₂, hβ₂, hb₂⟩
  have hid : @BiHolderWith B B mB.toPseudoMetricSpace ρB.toPseudoMetricSpace
      c₂ C₂ α₂ β₂ id := ⟨hc₂, hC₂, hα₂, hβ₂, fun x y ↦ hb₂ x y⟩
  have hcomp := @BiHolderWith.comp A B mA.toPseudoMetricSpace mB.toPseudoMetricSpace
    B ρB.toPseudoMetricSpace c₁ C₁ α₁ β₁ c₂ C₂ α₂ β₂ φ id hid hφw
  let ρA : MetricSpace A := MetricSpace.induced φ φ.injective ρB
  have hadmA : @IsAdmissibleMetric A mA ρA :=
    ⟨_, _, _, _, hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1,
      fun x y ↦ hcomp.2.2.2.2 x y⟩
  have hiso : @IsometryEquiv A B ρA.toPseudoEMetricSpace ρB.toPseudoEMetricSpace :=
    { toEquiv := φ
      isometry_toFun :=
        @Isometry.of_dist_eq A B ρA.toPseudoMetricSpace ρB.toPseudoMetricSpace φ fun _ _ ↦ rfl }
  have hdim_eq : @dimH A ρA.toEMetricSpace Set.univ =
      @dimH B ρB.toEMetricSpace Set.univ :=
    @IsometryEquiv.dimH_univ A B ρA.toEMetricSpace ρB.toEMetricSpace hiso
  exact (@holderDim_le_of_isAdmissibleMetric A mA ρA hadmA).trans_eq hdim_eq

/-- Bi-Hölder equivalences preserve `Metric.holderDim`: if $e : X \simeq Y$ is bi-Hölder, then
$\dim_{\mathrm{H}}^{\mathrm{Hol}}(X) = \dim_{\mathrm{H}}^{\mathrm{Hol}}(Y)$. -/
theorem holderDim_eq_of_isBiHolder_equiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ Y) (he : IsBiHolder e) :
    holderDim X = holderDim Y :=
  le_antisymm (holderDim_le_of_isBiHolder_equiv e he)
    (holderDim_le_of_isBiHolder_equiv e.symm (e.isBiHolder_symm he))

end EmbeddingsAndInvariance

end AdmissibleAndHolderDim

/-! ### Invariance of Finiteness of Upper Box Dimension -/

section BoxFiniteness

/-- If a pseudometric $\rho$ on $X$ satisfies $\rho(x, y) \le C \, d(x, y)^\beta$ with
$C, \beta > 0$, then $\overline{\dim}_{\mathrm{B}}(X, \rho) \le \beta^{-1}
\overline{\dim}_{\mathrm{B}}(X, d)$. -/
theorem upperBoxDim_univ_le_of_dist_le_mul_rpow {X : Type*} {m : PseudoMetricSpace X}
    (ρ : PseudoMetricSpace X) {C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (hbound : ∀ x y : X, @dist X ρ.toDist x y ≤ C * @dist X m.toDist x y ^ β) :
    @upperBoxDim X ρ Set.univ ≤ ENNReal.ofReal β⁻¹ * @upperBoxDim X m Set.univ := by
  let C' : ℝ≥0 := Real.toNNReal (max C 1)
  have hC'_one : (1 : ℝ≥0) ≤ C' := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
    exact le_max_right C 1
  have hC'_pos : 0 < C' := zero_lt_one.trans_le hC'_one
  have hC_le_C' : C ≤ (C' : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact le_max_left C 1
  have hβ_inv_pos : 0 < β⁻¹ := inv_pos.mpr hβ
  have hcoe_ne_zero : ENNReal.ofReal β⁻¹ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hβ_inv_pos
  conv_rhs => rw [@upperBoxDim_def X m Set.univ]
  rw [ENNReal.mul_iInf_of_ne hcoe_ne_zero ENNReal.ofReal_ne_top]
  refine le_iInf fun s ↦ ?_
  by_cases hs : ∃ K : ℝ≥0, @HasBoxScaling X m K s Set.univ
  · obtain ⟨K, hK⟩ := hs
    rw [iInf_pos ⟨K, hK⟩]
    let s' : ℝ≥0 := Real.toNNReal ((s : ℝ) / β)
    let K' : ℝ≥0 := K * C' ^ ((s : ℝ) / β)
    have hs'_coe : (s' : ℝ) = (s : ℝ) / β :=
      Real.coe_toNNReal _ (div_nonneg s.coe_nonneg hβ.le)
    have hmul_eq : ENNReal.ofReal β⁻¹ * (s : ℝ≥0∞) = (s' : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := s), ← ENNReal.ofReal_coe_nnreal (p := s'),
        ← ENNReal.ofReal_mul hβ_inv_pos.le, hs'_coe, div_eq_inv_mul]
    rw [hmul_eq]
    refine @upperBoxDim_le_of_hasBoxScaling X ρ K' s' Set.univ ⟨?_, fun ε hε0 hε1 ↦ ?_⟩
    · obtain ⟨D, hD⟩ := (@Metric.isBounded_iff X m Set.univ).mp hK.1
      refine (@Metric.isBounded_iff X ρ Set.univ).mpr ⟨C * (max D 0) ^ β, fun x _ y _ ↦ ?_⟩
      exact (hbound x y).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (@dist_nonneg X m x y)
          ((hD (mem_univ x) (mem_univ y)).trans (le_max_left D 0)) hβ.le) hC.le)
    · let δ : ℝ≥0 := (ε / C') ^ β⁻¹
      have hε_div_le : ε / C' ≤ 1 := (div_le_self zero_le hC'_one).trans hε1
      have hδ_pos : 0 < δ := by
        rw [← NNReal.coe_pos, NNReal.coe_rpow]
        exact Real.rpow_pos_of_pos (div_pos hε0 hC'_pos) β⁻¹
      have hδ_le : δ ≤ 1 := by
        simpa only [NNReal.one_rpow] using NNReal.rpow_le_rpow hε_div_le hβ_inv_pos.le
      have hcov_le : @coveringNumber X ρ.toPseudoEMetricSpace ε Set.univ ≤
          @coveringNumber X m.toPseudoEMetricSpace δ Set.univ := by
        refine le_iInf₂ fun D _ ↦ le_iInf fun hD_cov ↦ ?_
        have hD_cov_ρ : @IsCover X ρ.toPseudoEMetricSpace ε Set.univ D := by
          rw [@isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢
          intro x hx
          rcases mem_iUnion₂.mp (hD_cov hx) with ⟨y, hyD, hxy⟩
          refine mem_iUnion₂.mpr ⟨y, hyD, ?_⟩
          rw [@mem_closedBall] at hxy ⊢
          have hpow : @dist X m.toDist x y ^ β ≤ (δ : ℝ) ^ β :=
            Real.rpow_le_rpow (@dist_nonneg X m x y) hxy hβ.le
          have hδβ : (δ : ℝ) ^ β = (ε : ℝ) / (C' : ℝ) := by
            simp only [δ, NNReal.coe_rpow, NNReal.coe_div]
            rw [← Real.rpow_mul (div_nonneg ε.coe_nonneg C'.coe_nonneg),
              inv_mul_cancel₀ hβ.ne', Real.rpow_one]
          calc
            @dist X ρ.toDist x y ≤ C * @dist X m.toDist x y ^ β := hbound x y
            _ ≤ (C' : ℝ) * (δ : ℝ) ^ β :=
                mul_le_mul hC_le_C' hpow (Real.rpow_nonneg (@dist_nonneg X m x y) β)
                  C'.coe_nonneg
            _ = (ε : ℝ) := by rw [hδβ, mul_div_cancel₀ _ (NNReal.coe_pos.mpr hC'_pos).ne']
        exact hD_cov_ρ.coveringNumber_le_encard (subset_univ D)
      have hpow_eq : K * δ⁻¹ ^ (s : ℝ) = K' * ε⁻¹ ^ (s' : ℝ) := by
        dsimp [K', δ]
        rw [hs'_coe, ← NNReal.inv_rpow, inv_div, div_eq_mul_inv, NNReal.mul_rpow,
          NNReal.mul_rpow, ← NNReal.rpow_mul, ← NNReal.rpow_mul, mul_comm β⁻¹ (s : ℝ),
          ← div_eq_mul_inv, mul_assoc]
      exact (ENat.toENNReal_mono hcov_le).trans
        ((hK.2 hδ_pos hδ_le).trans_eq (congrArg ENNReal.ofNNReal hpow_eq))
  · rw [iInf_neg hs, ENNReal.mul_top hcoe_ne_zero]
    exact le_top

private lemma upperBoxDim_lt_top_of_isAdmissible {X : Type*} {m₁ m₂ : MetricSpace X}
    (h₁₂ : @IsAdmissibleMetric X m₁ m₂)
    (hfin : @upperBoxDim X m₁.toPseudoMetricSpace Set.univ < ⊤) :
    @upperBoxDim X m₂.toPseudoMetricSpace Set.univ < ⊤ := by
  rcases h₁₂ with ⟨_, C, _, β, _, hC, _, hβ, hb⟩
  have hle := @upperBoxDim_univ_le_of_dist_le_mul_rpow X m₁.toPseudoMetricSpace
    m₂.toPseudoMetricSpace C β hC hβ (fun x y ↦ (hb x y).2)
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- Admissible metric changes preserve finiteness of the upper box-counting dimension of the
ambient space. -/
theorem IsAdmissibleMetric.upperBoxDim_lt_top_iff {X : Type*} [m : MetricSpace X]
    {ρ : MetricSpace X} (hρ : @IsAdmissibleMetric X m ρ) :
    @upperBoxDim X ρ.toPseudoMetricSpace Set.univ < ⊤ ↔
      @upperBoxDim X m.toPseudoMetricSpace Set.univ < ⊤ :=
  ⟨fun h ↦ upperBoxDim_lt_top_of_isAdmissible (@IsAdmissibleMetric.symm X m ρ hρ) h,
    fun h ↦ upperBoxDim_lt_top_of_isAdmissible hρ h⟩

/-- Admissible metric changes preserve `Metric.HasFiniteUpperBoxDim` for the ambient space. -/
theorem IsAdmissibleMetric.hasFiniteUpperBoxDim_iff {X : Type*} [m : MetricSpace X]
    {ρ : MetricSpace X} (hρ : @IsAdmissibleMetric X m ρ) :
    @HasFiniteUpperBoxDim X ρ.toPseudoMetricSpace Set.univ ↔
      @HasFiniteUpperBoxDim X m.toPseudoMetricSpace Set.univ := by
  rw [@hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top X ρ.toPseudoMetricSpace,
    @hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top X m.toPseudoMetricSpace]
  exact @IsAdmissibleMetric.upperBoxDim_lt_top_iff X m ρ hρ

end BoxFiniteness

/-! ### Bridge between `Metric.upperBoxDim` and `Metric.eUpperBoxDim` -/

section BoxDimBridge

variable {X : Type*} [PseudoMetricSpace X]

/-- On every totally bounded subset $A \subseteq X$, `(Metric.upperBoxDim A : EReal)` equals the
upper limit as $r \to 0^+$ of $\log N_r(A) / (-\log r)$ using Mathlib's `Metric.coveringNumber`.
-/
theorem coe_upperBoxDim_eq_limsup_coveringNumber_of_totallyBounded {A : Set X}
    (hA : TotallyBounded A) :
    (upperBoxDim A : EReal) =
      Filter.limsup (boxDimScaleRatio (fun r ↦ (coveringNumber r.toNNReal A).toNat)) (𝓝[>] 0) :=
  (eUpperBoxDim_eq_coe_upperBoxDim hA).symm.trans (eUpperBoxDim_eq_limsup_coveringNumber hA)

/-- On every totally bounded subset $A \subseteq X$, `Metric.realUpperBoxDim A` equals
`(Metric.upperBoxDim A).toReal`. -/
theorem realUpperBoxDim_eq_toReal_upperBoxDim_of_totallyBounded {A : Set X}
    (hA : TotallyBounded A) :
    realUpperBoxDim A = (upperBoxDim A).toReal := by
  rw [realUpperBoxDim_def, eUpperBoxDim_eq_coe_upperBoxDim hA]
  cases h : upperBoxDim A with
  | top => simp
  | coe x => simp [EReal.coe_nnreal_eq_coe_real]

end BoxDimBridge

/-! ### Non-degenerate Witnesses and Exact Evaluations -/

section Witnesses

/-- The canonical snowflaking map `Metric.Snowflaking.toSnowflaking` is globally
$(1, 1, \alpha, \alpha)$-bi-Hölder. -/
theorem biHolderWith_toSnowflaking {X : Type*} [PseudoMetricSpace X] (α : ℝ)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    BiHolderWith 1 1 α α (Snowflaking.toSnowflaking : X → Snowflaking X α hα₀ hα₁) := by
  refine ⟨one_pos, one_pos, hα₀, hα₀, fun x y ↦ ?_⟩
  simp [Snowflaking.dist_toSnowflaking_toSnowflaking]

/-- The canonical snowflaking map `Metric.Snowflaking.toSnowflaking` is globally bi-Hölder. -/
theorem isBiHolder_toSnowflaking {X : Type*} [PseudoMetricSpace X] (α : ℝ)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsBiHolder (Snowflaking.toSnowflaking : X → Snowflaking X α hα₀ hα₁) :=
  ⟨1, 1, α, α, biHolderWith_toSnowflaking α hα₀ hα₁⟩

/-- Negative witness on $\mathbb{R}$: the squaring map $x \mapsto x^2$ is not globally
bi-Hölder. -/
theorem not_isBiHolder_sq_real : ¬ IsBiHolder (fun x : ℝ ↦ x ^ 2) := fun h ↦ by
  have heq : (-1 : ℝ) = 1 := h.injective (by norm_num)
  norm_num at heq

private lemma one_le_dimH_of_continuous_path {X : Type*} [m : MetricSpace X]
    {a b : X} (hab : a ≠ b) (γ : ℝ → X)
    (hγ_cont : @ContinuousOn ℝ X _ m.toUniformSpace.toTopologicalSpace γ (Icc (0 : ℝ) 1))
    (hγ₀ : γ 0 = a) (hγ₁ : γ 1 = b) :
    1 ≤ @dimH X m.toEMetricSpace Set.univ := by
  let f : X → ℝ := fun x ↦ @dist X m.toDist a x
  have hflip : @LipschitzWith X ℝ m.toPseudoEMetricSpace _ 1 f := by
    refine @LipschitzWith.of_dist_le_mul X ℝ m.toPseudoMetricSpace _ 1 f fun x y ↦ ?_
    simpa only [f, Real.dist_eq, NNReal.coe_one, one_mul, dist_comm x a, dist_comm y a] using
      @abs_dist_sub_le X m.toPseudoMetricSpace x y a
  have hf_lip_cont : @Continuous X ℝ m.toUniformSpace.toTopologicalSpace _ f :=
    @LipschitzWith.continuous X ℝ m.toPseudoEMetricSpace _ 1 f hflip
  have hfγ_cont : ContinuousOn (f ∘ γ) (Icc (0 : ℝ) 1) :=
    hf_lip_cont.continuousOn.comp hγ_cont (mapsTo_univ γ _)
  have hf0 : (f ∘ γ) 0 = 0 := by
    dsimp [f]
    rw [hγ₀, @dist_self X m.toPseudoMetricSpace]
  have hf1_pos : 0 < (f ∘ γ) 1 := by
    dsimp [f]
    rw [hγ₁]
    exact @dist_pos X m a b |>.mpr hab
  have hiv : Icc (0 : ℝ) ((f ∘ γ) 1) ⊆ (f ∘ γ) '' Icc (0 : ℝ) 1 := by
    conv_lhs => rw [← hf0]
    exact intermediate_value_Icc zero_le_one hfγ_cont
  have himg_sub : (f ∘ γ) '' Icc (0 : ℝ) 1 ⊆ f '' Set.univ := by
    intro y ⟨t, _, ht⟩
    exact ⟨γ t, mem_univ _, ht⟩
  have hne_int : (interior (Icc (0 : ℝ) ((f ∘ γ) 1))).Nonempty := by
    rw [interior_Icc]
    exact ⟨(f ∘ γ) 1 / 2, half_pos hf1_pos, half_lt_self hf1_pos⟩
  have hdim_Icc : dimH (Icc (0 : ℝ) ((f ∘ γ) 1)) = 1 := by
    rw [Real.dimH_of_nonempty_interior hne_int, Module.finrank_self, Nat.cast_one]
  calc
    (1 : ℝ≥0∞) = dimH (Icc (0 : ℝ) ((f ∘ γ) 1)) := hdim_Icc.symm
    _ ≤ dimH (f '' Set.univ) := dimH_mono (hiv.trans himg_sub)
    _ ≤ @dimH X m.toEMetricSpace Set.univ :=
        @LipschitzWith.dimH_image_le X ℝ m.toEMetricSpace _ 1 f hflip Set.univ

/-- The Hölder dimension of $[0, 1] \subseteq \mathbb{R}$ is $1$. -/
theorem holderDim_Icc_zero_one : holderDim (Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm ?_ ?_
  · have hdim_le : dimH (Set.univ : Set (Icc (0 : ℝ) 1)) ≤ 1 := by
      have himg : dimH (Subtype.val '' (Set.univ : Set (Icc (0 : ℝ) 1))) =
          dimH (Set.univ : Set (Icc (0 : ℝ) 1)) :=
        isometry_subtype_coe.dimH_image Set.univ
      rw [← himg]
      exact (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
    exact (holderDim_le_dimH _).trans hdim_le
  · rw [holderDim_def]
    refine le_iInf₂ fun ρ hρ ↦ ?_
    let a : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let b : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    have hab : a ≠ b := by intro h; exact zero_ne_one (congrArg Subtype.val h)
    let γ : ℝ → Icc (0 : ℝ) 1 := fun t ↦ projIcc 0 1 zero_le_one t
    have hγ_lip : @LipschitzWith ℝ (Icc (0 : ℝ) 1) _
        Subtype.metricSpace.toPseudoEMetricSpace 1 γ := by
      refine @LipschitzWith.of_dist_le_mul ℝ (Icc (0 : ℝ) 1) _
        Subtype.metricSpace.toPseudoMetricSpace 1 γ fun t₁ t₂ ↦ ?_
      rw [NNReal.coe_one, one_mul]
      simp only [γ, projIcc, Subtype.dist_eq, Real.dist_eq]
      rw [max_comm 0 (min 1 t₁), max_comm 0 (min 1 t₂)]
      refine (abs_max_sub_max_le_abs _ _ 0).trans (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
      · rw [sub_le_iff_le_add, add_min]
        exact min_le_min (le_add_of_nonneg_left (abs_nonneg _))
          (by linarith [le_abs_self (t₁ - t₂)])
      · rw [sub_le_iff_le_add, add_min]
        exact min_le_min (le_add_of_nonneg_left (abs_nonneg _))
          (by linarith [neg_le_abs (t₁ - t₂)])
    have hγ_std : @Continuous ℝ (Icc (0 : ℝ) 1) _
        Subtype.metricSpace.toUniformSpace.toTopologicalSpace γ :=
      @LipschitzWith.continuous ℝ (Icc (0 : ℝ) 1) _
        Subtype.metricSpace.toPseudoEMetricSpace 1 γ hγ_lip
    have hid_cont : @Continuous (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)
        Subtype.metricSpace.toUniformSpace.toTopologicalSpace
        ρ.toUniformSpace.toTopologicalSpace id :=
      @IsAdmissibleMetric.continuous_id (Icc (0 : ℝ) 1) Subtype.metricSpace ρ hρ
    have hγ_ρ : @Continuous ℝ (Icc (0 : ℝ) 1) _ ρ.toUniformSpace.toTopologicalSpace γ :=
      @Continuous.comp ℝ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) _
        Subtype.metricSpace.toUniformSpace.toTopologicalSpace
        ρ.toUniformSpace.toTopologicalSpace _ _ hid_cont hγ_std
    exact one_le_dimH_of_continuous_path hab γ
      (@Continuous.continuousOn ℝ (Icc (0 : ℝ) 1) _ ρ.toUniformSpace.toTopologicalSpace γ
        (Icc (0 : ℝ) 1) hγ_ρ)
      (by simp [γ, a, projIcc_left]) (by simp [γ, b, projIcc_right])

/-- The Hölder dimension of $\mathbb{R}$ is $1$. -/
theorem holderDim_real : holderDim ℝ = 1 := by
  refine le_antisymm ?_ ?_
  · exact (holderDim_le_dimH ℝ).trans_eq Real.dimH_univ
  · rw [holderDim_def]
    refine le_iInf₂ fun ρ hρ ↦ ?_
    have hid_cont : @Continuous ℝ ℝ _ ρ.toUniformSpace.toTopologicalSpace id :=
      @IsAdmissibleMetric.continuous_id ℝ Real.metricSpace ρ hρ
    exact one_le_dimH_of_continuous_path (zero_ne_one (α := ℝ)) id
      (@Continuous.continuousOn ℝ ℝ _ ρ.toUniformSpace.toTopologicalSpace id (Icc (0 : ℝ) 1)
        hid_cont)
      rfl rfl

/-- The Hölder dimension of any $\alpha$-snowflaked interval `Snowflaking (Icc 0 1) α` is $1$. -/
theorem holderDim_snowflaking_Icc_zero_one (α : ℝ) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    holderDim (Snowflaking (Icc (0 : ℝ) 1) α hα₀ hα₁) = 1 :=
  (holderDim_eq_of_isBiHolder_equiv Snowflaking.toSnowflaking
    (isBiHolder_toSnowflaking α hα₀ hα₁)).symm.trans holderDim_Icc_zero_one

end Witnesses

end Metric
