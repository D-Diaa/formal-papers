/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Restricted
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.RingTheory.PowerSeries.Taylor

import PaperLib.NumberTheory.LocalField.BoundedDegree
import PaperLib.NumberTheory.Padics.DegenerateExp
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.Restricted
import TauCeti.RingTheory.PowerSeries.Restricted.Taylor
import TauCeti.RingTheory.PowerSeries.TateAlgebra

/-!
# Residue Discs and Analytic Function Spaces over Finite Extensions of $\mathbb{Q}_p$

For a prime $p$ and a finite intermediate extension $K / \mathbb{Q}_p$ inside `PadicAlgCl p`
with ring of integers $\mathcal{O}_K$, element $\pi \in \mathcal{O}_K$, and level
$N \in \mathbb{N}$, this module develops:

1. **Canonical embedding and residue discs**: the isometric ring embedding
   `LocalField.intermediateFieldToPadicComplex : K →+* ℂ_[p]`, the residue discs
   `LocalField.ResidueDisc p K π a N` $= a + \pi^N \mathcal{O}_K$, the parametrization
   `LocalField.residueDiscMap p K π a N`, coset equality `LocalField.residueDisc_eq_of_mem`, and
   finite open-compact covers `LocalField.exists_finset_cover_residueDisc` when $(\pi : K) \ne 0$.
2. **Analytic functions on a residue disc**: the space `LocalField.AnalyticOnDisc p K π a N`
   ($A(a + \pi^N \mathcal{O}_K, \mathbb{C}_p)$) of functions represented by convergent
   $\mathbb{C}_p$-power series with coefficients tending to $0$, unique Taylor series
   extraction `LocalField.AnalyticOnDisc.taylorSeries` via the $p$-adic identity theorem,
   the supremum coefficient norm with attained maximum
   `LocalField.AnalyticOnDisc.exists_norm_coeff_taylorSeries_eq_norm`, and complete
   ultrametric $\mathbb{C}_p$-Banach space instances.

## Main declarations

* `LocalField.intermediateFieldToPadicComplex`,
  `LocalField.norm_intermediateFieldToPadicComplex`,
  `LocalField.intermediateFieldToPadicComplex_injective`,
  `LocalField.norm_intermediateFieldToPadicComplex_coe_le_one`: canonical embedding
  $K \hookrightarrow \mathbb{C}_p$.
* `LocalField.ResidueDisc`, `LocalField.residueDiscMap`, `LocalField.bijective_residueDiscMap`,
  `LocalField.residueDisc_eq_of_mem`, `LocalField.residueDisc_disjoint_of_not_mem`,
  `LocalField.exists_finset_cover_residueDisc`: residue disc decomposition and finite cover of
  $\mathcal{O}_K$.
* `LocalField.IsAnalyticOnDisc`, `LocalField.AnalyticOnDisc`,
  `LocalField.AnalyticOnDisc.taylorSeries`,
  `LocalField.AnalyticOnDisc.exists_norm_coeff_taylorSeries_eq_norm`,
  `LocalField.AnalyticOnDisc.norm_coeff_taylorSeries_le`,
  `LocalField.AnalyticOnDisc.norm_le_iff`, `LocalField.AnalyticOnDisc.norm_apply_le`:
  disc-analytic functions and their ultrametric $\mathbb{C}_p$-Banach structure.
-/

public section

open Filter Topology ValuativeRel
open scoped Topology

namespace LocalField

/-- Local valuative relation on a finite intermediate field of `PadicAlgCl p / ℚ_[p]`. -/
@[reducible]
noncomputable local instance instValuativeRelFiniteIntermediateField
    (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [Module.Finite ℚ_[p] K] : ValuativeRel K :=
  TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (PadicAlgCl p) K

/-! ### 1. Canonical Embedding and Residue Discs -/

section EmbeddingAndDiscs

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The canonical isometric ring embedding of an intermediate field
`K : IntermediateField ℚ_[p] (PadicAlgCl p)` into `ℂ_[p]`. -/
@[expose]
noncomputable def intermediateFieldToPadicComplex : K →+* ℂ_[p] :=
  (UniformSpace.Completion.coeRingHom : PadicAlgCl p →+* ℂ_[p]).comp K.val.toRingHom

/-- Definitional formula for `intermediateFieldToPadicComplex`. -/
theorem intermediateFieldToPadicComplex_def :
    intermediateFieldToPadicComplex p K =
      (UniformSpace.Completion.coeRingHom : PadicAlgCl p →+* ℂ_[p]).comp K.val.toRingHom :=
  rfl

/-- Applying `intermediateFieldToPadicComplex` coerces `x : K` to `PadicAlgCl p` and then to
`ℂ_[p]`. -/
@[simp, grind =]
theorem intermediateFieldToPadicComplex_apply (x : K) :
    intermediateFieldToPadicComplex p K x = ((x : PadicAlgCl p) : ℂ_[p]) :=
  rfl

/-- `intermediateFieldToPadicComplex` preserves the spectral norm. -/
theorem norm_intermediateFieldToPadicComplex (x : K) :
    ‖intermediateFieldToPadicComplex p K x‖ = ‖(x : PadicAlgCl p)‖ :=
  PadicComplex.norm_extends p (x : PadicAlgCl p)

/-- `intermediateFieldToPadicComplex` is injective. -/
theorem intermediateFieldToPadicComplex_injective :
    Function.Injective (intermediateFieldToPadicComplex p K) :=
  RingHom.injective _

variable {p K}

/-- Elements of `𝒪[K]` map into the closed unit ball of `ℂ_[p]` under
`intermediateFieldToPadicComplex`. -/
theorem norm_intermediateFieldToPadicComplex_coe_le_one [Module.Finite ℚ_[p] K] (x : 𝒪[K]) :
    ‖intermediateFieldToPadicComplex p K (x : K)‖ ≤ 1 := by
  rw [norm_intermediateFieldToPadicComplex]
  exact (TauCeti.coe_mem_integerRing_iff_norm_le_one K (x : K)).mp x.2

variable (p K) [Module.Finite ℚ_[p] K]

/-- The residue disc $a + \pi^N \mathcal{O}_K$ of level `N` around `a : 𝒪[K]`. -/
@[expose]
def ResidueDisc (π a : 𝒪[K]) (N : ℕ) : Set 𝒪[K] :=
  { y : 𝒪[K] | ∃ x : 𝒪[K], y = a + π ^ N * x }

/-- Definitional characterization of `ResidueDisc`. -/
theorem residueDisc_def (π a : 𝒪[K]) (N : ℕ) :
    ResidueDisc p K π a N = { y : 𝒪[K] | ∃ x : 𝒪[K], y = a + π ^ N * x } :=
  rfl

variable {p K}

/-- Membership in `ResidueDisc p K π a N`. -/
@[simp, grind =]
theorem mem_residueDisc_iff {π a y : 𝒪[K]} {N : ℕ} :
    y ∈ ResidueDisc p K π a N ↔ ∃ x : 𝒪[K], y = a + π ^ N * x :=
  Iff.rfl

/-- Every center `a : 𝒪[K]` belongs to its own residue disc `ResidueDisc p K π a N`. -/
theorem self_mem_residueDisc (π a : 𝒪[K]) (N : ℕ) : a ∈ ResidueDisc p K π a N :=
  ⟨0, by simp⟩

variable (p K)

/-- The canonical parametrization `x ↦ a + π ^ N * x` of `ResidueDisc p K π a N` by `𝒪[K]`. -/
@[expose]
noncomputable def residueDiscMap (π a : 𝒪[K]) (N : ℕ) (x : 𝒪[K]) : ResidueDisc p K π a N :=
  ⟨a + π ^ N * x, ⟨x, rfl⟩⟩

/-- Definitional formula for `residueDiscMap`. -/
theorem residueDiscMap_def (π a : 𝒪[K]) (N : ℕ) (x : 𝒪[K]) :
    residueDiscMap p K π a N x = ⟨a + π ^ N * x, ⟨x, rfl⟩⟩ :=
  rfl

variable {p K}

/-- The coercion of `residueDiscMap p K π a N x` to `𝒪[K]` is `a + π ^ N * x`. -/
@[simp, grind =]
theorem coe_residueDiscMap (π a : 𝒪[K]) (N : ℕ) (x : 𝒪[K]) :
    (residueDiscMap p K π a N x : 𝒪[K]) = a + π ^ N * x :=
  rfl

/-- `residueDiscMap p K π a N` is always surjective onto `ResidueDisc p K π a N`. -/
theorem residueDiscMap_surjective (π a : 𝒪[K]) (N : ℕ) :
    Function.Surjective (residueDiscMap p K π a N) :=
  fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩

/-- When `(π : K) ≠ 0`, `residueDiscMap p K π a N : 𝒪[K] → ResidueDisc p K π a N` is
bijective. -/
theorem bijective_residueDiscMap {π : 𝒪[K]} (hπ : (π : K) ≠ 0) (a : 𝒪[K]) (N : ℕ) :
    Function.Bijective (residueDiscMap p K π a N) := by
  refine ⟨fun x₁ x₂ h ↦ ?_, residueDiscMap_surjective π a N⟩
  have hπ0 : π ≠ 0 := fun h0 ↦ hπ (by simp [h0])
  exact mul_left_cancel₀ (pow_ne_zero N hπ0) (add_left_cancel (congrArg Subtype.val h))

/-- Two residue discs of level `N` that intersect coincide: if `b ∈ ResidueDisc p K π a N`,
then `ResidueDisc p K π b N = ResidueDisc p K π a N`. -/
theorem residueDisc_eq_of_mem {π a b : 𝒪[K]} {N : ℕ} (hb : b ∈ ResidueDisc p K π a N) :
    ResidueDisc p K π b N = ResidueDisc p K π a N := by
  obtain ⟨x₀, rfl⟩ := hb
  ext y
  simp only [mem_residueDisc_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x₀ + x, by rw [hx, mul_add, add_assoc]⟩,
    fun ⟨x, hx⟩ ↦ ⟨x - x₀, by rw [hx, mul_sub, add_add_sub_cancel]⟩⟩

/-- Residue discs of level `N` with `b ∉ ResidueDisc p K π a N` are disjoint. -/
theorem residueDisc_disjoint_of_not_mem {π a b : 𝒪[K]} {N : ℕ}
    (hb : b ∉ ResidueDisc p K π a N) :
    Disjoint (ResidueDisc p K π a N) (ResidueDisc p K π b N) := by
  rw [Set.disjoint_left]
  intro y hya hyb
  exact hb (((residueDisc_eq_of_mem hyb).symm.trans (residueDisc_eq_of_mem hya)) ▸
    self_mem_residueDisc π b N)

/-- When `(π : K) ≠ 0`, `𝒪[K]` is covered by finitely many residue discs of level `N`. -/
theorem exists_finset_cover_residueDisc {π : 𝒪[K]} (hπ : (π : K) ≠ 0) (N : ℕ) :
    ∃ s : Finset 𝒪[K], ∀ x : 𝒪[K], ∃ a ∈ s, x ∈ ResidueDisc p K π a N := by
  let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (PadicAlgCl p) K
  have hcomp : IsCompact (@SetLike.coe (Subring K) K _ 𝒪[K]) :=
    TauCeti.isCompact_integerRing_finiteIntermediateField ℚ_[p] (PadicAlgCl p) K
  have : CompactSpace 𝒪[K] := isCompact_iff_compactSpace.mp hcomp
  have hopen : ∀ a : 𝒪[K], IsOpen (ResidueDisc p K π a N) := by
    intro a
    set r : ℝ := ‖((π : K) : PadicAlgCl p)‖ ^ N
    have hr : r ≠ 0 := pow_ne_zero N (norm_ne_zero_iff.mpr (by simpa using hπ))
    have hball : IsOpen (Metric.closedBall ((a : K) : PadicAlgCl p) r) :=
      IsUltrametricDist.isOpen_closedBall _ hr
    have hcont : Continuous (fun y : 𝒪[K] ↦ ((y : K) : PadicAlgCl p)) := by
      have h2 : @Continuous K (PadicAlgCl p)
          (TauCeti.finiteIntermediateFieldTopology ℚ_[p] (PadicAlgCl p) K) inferInstance
          ((↑) : K → PadicAlgCl p) := by
        rw [TauCeti.finiteIntermediateFieldTopology_padicAlgCl_eq K]
        exact continuous_subtype_val
      exact h2.comp continuous_subtype_val
    have hpre : ResidueDisc p K π a N =
        (fun y : 𝒪[K] ↦ ((y : K) : PadicAlgCl p)) ⁻¹'
          Metric.closedBall ((a : K) : PadicAlgCl p) r := by
      ext y
      simp only [mem_residueDisc_iff, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, rfl⟩
        have hsub : (((a + π ^ N * x : 𝒪[K]) : K) : PadicAlgCl p) - ((a : K) : PadicAlgCl p) =
            ((π : K) : PadicAlgCl p) ^ N * ((x : K) : PadicAlgCl p) := by
          push_cast; ring
        rw [hsub, norm_mul, norm_pow]
        exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) N)
          ((TauCeti.coe_mem_integerRing_iff_norm_le_one K (x : K)).mp x.2)
      · have hzmem : ((y : K) - (a : K)) / (π : K) ^ N ∈ 𝒪[K] := by
          refine (TauCeti.coe_mem_integerRing_iff_norm_le_one K _).mpr ?_
          have hdiv : ((((y : K) - (a : K)) / (π : K) ^ N : K) : PadicAlgCl p) =
              (((y : K) : PadicAlgCl p) - ((a : K) : PadicAlgCl p)) /
                ((π : K) : PadicAlgCl p) ^ N := by
            push_cast; rfl
          rw [hdiv, norm_div, norm_pow]
          exact div_le_one_of_le₀ hy (pow_nonneg (norm_nonneg _) N)
        refine ⟨⟨((y : K) - (a : K)) / (π : K) ^ N, hzmem⟩, Subtype.ext ?_⟩
        have hπK : (π : K) ^ N ≠ 0 := pow_ne_zero N hπ
        change (y : K) = (a : K) + (π : K) ^ N * (((y : K) - (a : K)) / (π : K) ^ N)
        field_simp [hπK]; ring
    exact hpre ▸ hball.preimage hcont
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun a : 𝒪[K] ↦ ResidueDisc p K π a N) hopen
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, self_mem_residueDisc π x N⟩)
  exact ⟨s, fun x ↦ by simpa using hs (Set.mem_univ x)⟩

end EmbeddingAndDiscs

/-! ### 2. Analytic Functions on a Residue Disc -/

section AnalyticOnDisc

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [Module.Finite ℚ_[p] K] (π a : 𝒪[K]) (N : ℕ)

/-- A function `f : ResidueDisc p K π a N → ℂ_[p]` is analytic on the residue disc if its
pullback along `residueDiscMap p K π a N` is given by a power series over `ℂ_[p]` whose
coefficients tend to `0`. -/
@[expose]
def IsAnalyticOnDisc (f : ResidueDisc p K π a N → ℂ_[p]) : Prop :=
  ∃ g : PowerSeries ℂ_[p],
    Filter.Tendsto (fun n ↦ PowerSeries.coeff n g) Filter.atTop (nhds 0) ∧
    ∀ x : 𝒪[K], f (residueDiscMap p K π a N x) =
      ∑' n : ℕ, PowerSeries.coeff n g * (intermediateFieldToPadicComplex p K (x : K)) ^ n

/-- Definitional characterization of `IsAnalyticOnDisc`. -/
theorem isAnalyticOnDisc_def (f : ResidueDisc p K π a N → ℂ_[p]) :
    IsAnalyticOnDisc p K π a N f ↔
      ∃ g : PowerSeries ℂ_[p],
        Filter.Tendsto (fun n ↦ PowerSeries.coeff n g) Filter.atTop (nhds 0) ∧
        ∀ x : 𝒪[K], f (residueDiscMap p K π a N x) =
          ∑' n : ℕ, PowerSeries.coeff n g * (intermediateFieldToPadicComplex p K (x : K)) ^ n :=
  Iff.rfl

/-- Unfolding equivalence for `IsAnalyticOnDisc`. -/
@[simp, grind =]
theorem isAnalyticOnDisc_iff (f : ResidueDisc p K π a N → ℂ_[p]) :
    IsAnalyticOnDisc p K π a N f ↔
      ∃ g : PowerSeries ℂ_[p],
        Filter.Tendsto (fun n ↦ PowerSeries.coeff n g) Filter.atTop (nhds 0) ∧
        ∀ x : 𝒪[K], f (residueDiscMap p K π a N x) =
          ∑' n : ℕ, PowerSeries.coeff n g * (intermediateFieldToPadicComplex p K (x : K)) ^ n :=
  Iff.rfl

private lemma tendsto_coeff_zero_iff_isRestricted (g : PowerSeries ℂ_[p]) :
    Filter.Tendsto (fun n ↦ PowerSeries.coeff n g) Filter.atTop (nhds 0) ↔
      PowerSeries.IsRestricted (1 : ℝ) g := by
  rw [PowerSeries.isRestricted_iff', tendsto_zero_iff_norm_tendsto_zero]
  simp only [one_pow, mul_one]

private lemma summable_of_tendsto_coeff_zero {g : PowerSeries ℂ_[p]}
    (hg : Filter.Tendsto (fun n ↦ PowerSeries.coeff n g) Filter.atTop (nhds 0)) (x : 𝒪[K]) :
    Summable (fun n : ℕ ↦
      PowerSeries.coeff n g * (intermediateFieldToPadicComplex p K (x : K)) ^ n) := by
  have hres : PowerSeries.IsRestricted (1 : ℝ) g :=
    (tendsto_coeff_zero_iff_isRestricted p g).mp hg
  simpa only [smul_eq_mul] using
    (hres.hasSum_evalAt (norm_intermediateFieldToPadicComplex_coe_le_one x)).summable

/-- The `ℂ_[p]`-vector space `AnalyticOnDisc p K π a N` ($A(a + \pi^N \mathcal{O}_K, \mathbb{C}_p)$)
of analytic functions on `ResidueDisc p K π a N`. -/
@[expose]
def AnalyticOnDisc : Type _ :=
  { f : ResidueDisc p K π a N → ℂ_[p] // IsAnalyticOnDisc p K π a N f }

variable {p K π a N}

/-- `DFunLike` instance on `AnalyticOnDisc p K π a N`. -/
instance instDFunLikeAnalyticOnDisc :
    DFunLike (AnalyticOnDisc p K π a N) (ResidueDisc p K π a N) (fun _ ↦ ℂ_[p]) where
  coe f := f.1
  coe_injective := Subtype.coe_injective

/-- Extensionality for `AnalyticOnDisc p K π a N`. -/
@[ext]
theorem AnalyticOnDisc.ext {f g : AnalyticOnDisc p K π a N} (h : ∀ y, f y = g y) : f = g :=
  DFunLike.ext f g h

/-- Extensionality on `residueDiscMap p K π a N` for `AnalyticOnDisc`. -/
theorem AnalyticOnDisc.ext_on_discMap {f g : AnalyticOnDisc p K π a N}
    (h : ∀ x : 𝒪[K], f (residueDiscMap p K π a N x) = g (residueDiscMap p K π a N x)) :
    f = g := by
  ext y
  obtain ⟨x, rfl⟩ := residueDiscMap_surjective π a N y
  exact h x

/-- The zero function on a residue disc is analytic. -/
theorem isAnalyticOnDisc_zero :
    IsAnalyticOnDisc p K π a N (0 : ResidueDisc p K π a N → ℂ_[p]) :=
  ⟨0, by simp, fun _ ↦ by simp⟩

/-- The sum of two analytic functions on a residue disc is analytic. -/
theorem isAnalyticOnDisc_add {f₁ f₂ : ResidueDisc p K π a N → ℂ_[p]}
    (h₁ : IsAnalyticOnDisc p K π a N f₁) (h₂ : IsAnalyticOnDisc p K π a N f₂) :
    IsAnalyticOnDisc p K π a N (f₁ + f₂) := by
  obtain ⟨g₁, hg₁, hf₁⟩ := h₁
  obtain ⟨g₂, hg₂, hf₂⟩ := h₂
  refine ⟨g₁ + g₂, by simpa only [map_add, add_zero] using hg₁.add hg₂, fun x ↦ ?_⟩
  simp only [Pi.add_apply, hf₁ x, hf₂ x, map_add, add_mul]
  exact ((summable_of_tendsto_coeff_zero p K hg₁ x).tsum_add
    (summable_of_tendsto_coeff_zero p K hg₂ x)).symm

/-- The negation of an analytic function on a residue disc is analytic. -/
theorem isAnalyticOnDisc_neg {f : ResidueDisc p K π a N → ℂ_[p]}
    (h : IsAnalyticOnDisc p K π a N f) :
    IsAnalyticOnDisc p K π a N (-f) := by
  obtain ⟨g, hg, hf⟩ := h
  refine ⟨-g, by simpa only [map_neg, neg_zero] using hg.neg, fun x ↦ ?_⟩
  simp only [Pi.neg_apply, hf x, map_neg, neg_mul, tsum_neg]

/-- The difference of two analytic functions on a residue disc is analytic. -/
theorem isAnalyticOnDisc_sub {f₁ f₂ : ResidueDisc p K π a N → ℂ_[p]}
    (h₁ : IsAnalyticOnDisc p K π a N f₁) (h₂ : IsAnalyticOnDisc p K π a N f₂) :
    IsAnalyticOnDisc p K π a N (f₁ - f₂) := by
  rw [sub_eq_add_neg]
  exact isAnalyticOnDisc_add h₁ (isAnalyticOnDisc_neg h₂)

/-- A scalar multiple of an analytic function on a residue disc is analytic. -/
theorem isAnalyticOnDisc_smul (c : ℂ_[p]) {f : ResidueDisc p K π a N → ℂ_[p]}
    (h : IsAnalyticOnDisc p K π a N f) :
    IsAnalyticOnDisc p K π a N (c • f) := by
  obtain ⟨g, hg, hf⟩ := h
  refine ⟨c • g, ?_, fun x ↦ ?_⟩
  · simpa only [PowerSeries.coeff_smul, smul_eq_mul, mul_zero] using hg.const_mul c
  · simp only [Pi.smul_apply, smul_eq_mul, hf x, PowerSeries.coeff_smul, mul_assoc, tsum_mul_left]

/-- The `ℂ_[p]`-submodule of functions on `ResidueDisc p K π a N` that are analytic on the
disc. -/
@[expose]
noncomputable def analyticOnDiscSubmodule :
    Submodule ℂ_[p] (ResidueDisc p K π a N → ℂ_[p]) where
  carrier := { f | IsAnalyticOnDisc p K π a N f }
  zero_mem' := isAnalyticOnDisc_zero
  add_mem' := isAnalyticOnDisc_add
  smul_mem' := isAnalyticOnDisc_smul

/-- Additive commutative group structure on `AnalyticOnDisc p K π a N`. -/
noncomputable instance instAddCommGroupAnalyticOnDisc : AddCommGroup (AnalyticOnDisc p K π a N) :=
  inferInstanceAs (AddCommGroup (analyticOnDiscSubmodule (p := p) (K := K) (π := π)
    (a := a) (N := N)))

/-- `ℂ_[p]`-module structure on `AnalyticOnDisc p K π a N`. -/
noncomputable instance instModuleAnalyticOnDisc : Module ℂ_[p] (AnalyticOnDisc p K π a N) :=
  inferInstanceAs (Module ℂ_[p] (analyticOnDiscSubmodule (p := p) (K := K) (π := π)
    (a := a) (N := N)))

namespace AnalyticOnDisc

theorem coe_zero : ((0 : AnalyticOnDisc p K π a N) : ResidueDisc p K π a N → ℂ_[p]) = 0 := rfl

@[simp, grind =]
theorem zero_apply (y : ResidueDisc p K π a N) : (0 : AnalyticOnDisc p K π a N) y = 0 := rfl

@[simp, grind =]
theorem coe_add (f g : AnalyticOnDisc p K π a N) :
    ((f + g : AnalyticOnDisc p K π a N) : ResidueDisc p K π a N → ℂ_[p]) = f + g := rfl

@[simp, grind =]
theorem add_apply (f g : AnalyticOnDisc p K π a N) (y : ResidueDisc p K π a N) :
    (f + g) y = f y + g y := rfl

@[simp, grind =]
theorem coe_neg (f : AnalyticOnDisc p K π a N) :
    ((-f : AnalyticOnDisc p K π a N) : ResidueDisc p K π a N → ℂ_[p]) = -f := rfl

@[simp, grind =]
theorem neg_apply (f : AnalyticOnDisc p K π a N) (y : ResidueDisc p K π a N) :
    (-f) y = -f y := rfl

@[simp, grind =]
theorem coe_sub (f g : AnalyticOnDisc p K π a N) :
    ((f - g : AnalyticOnDisc p K π a N) : ResidueDisc p K π a N → ℂ_[p]) = f - g := rfl

@[simp, grind =]
theorem sub_apply (f g : AnalyticOnDisc p K π a N) (y : ResidueDisc p K π a N) :
    (f - g) y = f y - g y := rfl

@[simp, grind =]
theorem coe_smul (c : ℂ_[p]) (f : AnalyticOnDisc p K π a N) :
    ((c • f : AnalyticOnDisc p K π a N) : ResidueDisc p K π a N → ℂ_[p]) = c • ⇑f := rfl

@[simp, grind =]
theorem smul_apply (c : ℂ_[p]) (f : AnalyticOnDisc p K π a N) (y : ResidueDisc p K π a N) :
    (c • f) y = c * f y := rfl

private lemma eq_of_tendsto_zero_of_tsum_eq {g₁ g₂ : PowerSeries ℂ_[p]}
    (hg₁ : Filter.Tendsto (fun n ↦ PowerSeries.coeff n g₁) Filter.atTop (nhds 0))
    (hg₂ : Filter.Tendsto (fun n ↦ PowerSeries.coeff n g₂) Filter.atTop (nhds 0))
    (heq : ∀ x : 𝒪[K],
      (∑' n : ℕ, PowerSeries.coeff n g₁ * (intermediateFieldToPadicComplex p K (x : K)) ^ n) =
      (∑' n : ℕ, PowerSeries.coeff n g₂ * (intermediateFieldToPadicComplex p K (x : K)) ^ n)) :
    g₁ = g₂ := by
  have hb₁ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖PowerSeries.coeff n g₁‖ * (1 : ℝ) ^ n ≤ C := by
    simpa only [abs_one] using
      ((tendsto_coeff_zero_iff_isRestricted p g₁).mp hg₁).exists_nonneg_norm_coeff_mul_pow_le
  have hb₂ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖PowerSeries.coeff n g₂‖ * (1 : ℝ) ^ n ≤ C := by
    simpa only [abs_one] using
      ((tendsto_coeff_zero_iff_isRestricted p g₂).mp hg₂).exists_nonneg_norm_coeff_mul_pow_le
  let s : ℕ → ℂ_[p] := fun m ↦ intermediateFieldToPadicComplex p K (((p : 𝒪[K]) ^ m : 𝒪[K]) : K)
  have hs_eq : ∀ m : ℕ, s m = (p : ℂ_[p]) ^ m := fun m ↦ by
    change intermediateFieldToPadicComplex p K (((p : 𝒪[K]) ^ m : 𝒪[K]) : K) = (p : ℂ_[p]) ^ m
    rw [SubmonoidClass.coe_pow, Subring.coe_natCast, map_pow, map_natCast]
  have hs0 : Filter.Tendsto s Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicComplex.norm_p_lt_one p)).congr
      (fun m ↦ (hs_eq m).symm)
  have hs_ne : ∀ m : ℕ, s m ≠ 0 := fun m ↦ by
    rw [hs_eq]
    exact pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  ext n
  exact PowerSeries.coeff_eq_of_tsum_eq_eventually zero_lt_one hb₁ hb₂ hs0 hs_ne
    (Filter.Eventually.of_forall fun m ↦ heq ((p : 𝒪[K]) ^ m)) n

/-- The unique Taylor power series in `ℂ_[p]⟦X⟧` representing `f : AnalyticOnDisc p K π a N` on
`ResidueDisc p K π a N`. -/
@[expose]
noncomputable def taylorSeries (f : AnalyticOnDisc p K π a N) : PowerSeries ℂ_[p] :=
  f.2.choose

/-- Definitional formula for `AnalyticOnDisc.taylorSeries`. -/
theorem taylorSeries_def (f : AnalyticOnDisc p K π a N) :
    f.taylorSeries = f.2.choose :=
  rfl

/-- The coefficients of `f.taylorSeries` tend to `0` in `ℂ_[p]`. -/
theorem tendsto_coeff_taylorSeries (f : AnalyticOnDisc p K π a N) :
    Filter.Tendsto (fun n ↦ PowerSeries.coeff n f.taylorSeries) Filter.atTop (nhds 0) :=
  f.2.choose_spec.1

/-- `f.taylorSeries` is a restricted power series of radius `1` over `ℂ_[p]`. -/
theorem isRestricted_taylorSeries (f : AnalyticOnDisc p K π a N) :
    PowerSeries.IsRestricted (1 : ℝ) f.taylorSeries :=
  (tendsto_coeff_zero_iff_isRestricted p f.taylorSeries).mp f.tendsto_coeff_taylorSeries

/-- The Taylor series of `f` is summable at every `x : 𝒪[K]`. -/
theorem summable_taylorSeries (f : AnalyticOnDisc p K π a N) (x : 𝒪[K]) :
    Summable (fun n : ℕ ↦
      PowerSeries.coeff n f.taylorSeries * (intermediateFieldToPadicComplex p K (x : K)) ^ n) :=
  summable_of_tendsto_coeff_zero p K f.tendsto_coeff_taylorSeries x

/-- The Taylor series of `f` has sum `f (residueDiscMap p K π a N x)` at every `x : 𝒪[K]`. -/
theorem hasSum_taylorSeries (f : AnalyticOnDisc p K π a N) (x : 𝒪[K]) :
    HasSum (fun n : ℕ ↦
      PowerSeries.coeff n f.taylorSeries * (intermediateFieldToPadicComplex p K (x : K)) ^ n)
      (f (residueDiscMap p K π a N x)) := by
  have h := f.2.choose_spec.2 x
  change f (residueDiscMap p K π a N x) = _ at h
  exact h ▸ (f.summable_taylorSeries x).hasSum

/-- Evaluation of `f.taylorSeries` at `x : 𝒪[K]` equals `f (residueDiscMap p K π a N x)`. -/
theorem tsum_taylorSeries (f : AnalyticOnDisc p K π a N) (x : 𝒪[K]) :
    (∑' n : ℕ, PowerSeries.coeff n f.taylorSeries *
      (intermediateFieldToPadicComplex p K (x : K)) ^ n) = f (residueDiscMap p K π a N x) :=
  (f.2.choose_spec.2 x).symm

/-- Uniqueness of `f.taylorSeries`: any power series over `ℂ_[p]` with coefficients tending to
`0` that agrees with `f` on `residueDiscMap p K π a N` equals `f.taylorSeries`. -/
theorem taylorSeries_eq_of_tsum_eq {f : AnalyticOnDisc p K π a N} {g : PowerSeries ℂ_[p]}
    (hg0 : Filter.Tendsto (fun n ↦ PowerSeries.coeff n g) Filter.atTop (nhds 0))
    (hfg : ∀ x : 𝒪[K], f (residueDiscMap p K π a N x) =
      ∑' n : ℕ, PowerSeries.coeff n g * (intermediateFieldToPadicComplex p K (x : K)) ^ n) :
    f.taylorSeries = g :=
  eq_of_tendsto_zero_of_tsum_eq f.tendsto_coeff_taylorSeries hg0 fun x ↦
    (f.tsum_taylorSeries x).trans (hfg x)

@[simp]
theorem taylorSeries_zero : (0 : AnalyticOnDisc p K π a N).taylorSeries = 0 :=
  taylorSeries_eq_of_tsum_eq (by simp) (fun _ ↦ by simp)

@[simp]
theorem taylorSeries_add (f g : AnalyticOnDisc p K π a N) :
    (f + g).taylorSeries = f.taylorSeries + g.taylorSeries := by
  refine taylorSeries_eq_of_tsum_eq
    (by simpa only [map_add, add_zero] using
      f.tendsto_coeff_taylorSeries.add g.tendsto_coeff_taylorSeries) fun x ↦ ?_
  simp only [add_apply, ← f.tsum_taylorSeries x, ← g.tsum_taylorSeries x, map_add, add_mul]
  exact ((f.summable_taylorSeries x).tsum_add (g.summable_taylorSeries x)).symm

@[simp]
theorem taylorSeries_neg (f : AnalyticOnDisc p K π a N) :
    (-f).taylorSeries = -f.taylorSeries := by
  refine taylorSeries_eq_of_tsum_eq
    (by simpa only [map_neg, neg_zero] using f.tendsto_coeff_taylorSeries.neg) fun x ↦ ?_
  simp only [neg_apply, ← f.tsum_taylorSeries x, map_neg, neg_mul, tsum_neg]

@[simp]
theorem taylorSeries_sub (f g : AnalyticOnDisc p K π a N) :
    (f - g).taylorSeries = f.taylorSeries - g.taylorSeries := by
  rw [sub_eq_add_neg f g, taylorSeries_add, taylorSeries_neg, ← sub_eq_add_neg]

@[simp]
theorem taylorSeries_smul (c : ℂ_[p]) (f : AnalyticOnDisc p K π a N) :
    (c • f).taylorSeries = c • f.taylorSeries := by
  refine taylorSeries_eq_of_tsum_eq
    (by simpa only [PowerSeries.coeff_smul, smul_eq_mul, mul_zero] using
      f.tendsto_coeff_taylorSeries.const_mul c) fun x ↦ ?_
  simp only [smul_apply, ← f.tsum_taylorSeries x, PowerSeries.coeff_smul, smul_eq_mul,
    mul_assoc, tsum_mul_left]

/-- `AnalyticOnDisc.taylorSeries` is injective. -/
theorem taylorSeries_injective :
    Function.Injective (taylorSeries (p := p) (K := K) (π := π) (a := a) (N := N)) := by
  intro f g hfg
  refine ext_on_discMap fun x ↦ ?_
  rw [← f.tsum_taylorSeries x, ← g.tsum_taylorSeries x, hfg]

/-- Supremum coefficient norm on `AnalyticOnDisc p K π a N`. -/
noncomputable instance instNormAnalyticOnDisc : Norm (AnalyticOnDisc p K π a N) where
  norm f := ⨆ n : ℕ, ‖PowerSeries.coeff n f.taylorSeries‖

/-- Definitional formula for the supremum norm on `AnalyticOnDisc p K π a N`. -/
theorem norm_def (f : AnalyticOnDisc p K π a N) :
    ‖f‖ = ⨆ n : ℕ, ‖PowerSeries.coeff n f.taylorSeries‖ :=
  rfl

/-- The norm on `AnalyticOnDisc p K π a N` equals the Gauss norm at radius `1` of
`f.taylorSeries`. -/
theorem norm_eq_gaussNorm (f : AnalyticOnDisc p K π a N) :
    ‖f‖ = PowerSeries.gaussNorm norm 1 f.taylorSeries := by
  rw [norm_def, PowerSeries.gaussNorm_eq]; simp only [one_pow, mul_one]

/-- The supremum norm on `AnalyticOnDisc p K π a N` is attained at some Taylor coefficient. -/
theorem exists_norm_coeff_taylorSeries_eq_norm (f : AnalyticOnDisc p K π a N) :
    ∃ n : ℕ, ‖PowerSeries.coeff n f.taylorSeries‖ = ‖f‖ := by
  by_cases hf : f.taylorSeries = 0
  · exact ⟨0, by simp [norm_def, hf]⟩
  · obtain ⟨s, hs⟩ := TauCeti.PowerSeries.exists_isDistinguished zero_lt_one
      f.isRestricted_taylorSeries hf
    refine ⟨s, ?_⟩
    rw [norm_eq_gaussNorm]
    simpa only [one_pow, mul_one] using hs.norm_coeff_mul_pow_eq

/-- Every Taylor coefficient of `f : AnalyticOnDisc p K π a N` has norm at most `‖f‖`. -/
theorem norm_coeff_taylorSeries_le (f : AnalyticOnDisc p K π a N) (n : ℕ) :
    ‖PowerSeries.coeff n f.taylorSeries‖ ≤ ‖f‖ := by
  obtain ⟨C, hC⟩ := f.isRestricted_taylorSeries.hasGaussNorm
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ ‖PowerSeries.coeff m f.taylorSeries‖) :=
    ⟨C, fun y ⟨m, hy⟩ ↦ hy ▸ by simpa using hC ⟨Finsupp.single () m, rfl⟩⟩
  rw [norm_def]
  exact le_ciSup hbdd n

/-- Characterization of `‖f‖ ≤ r` on `AnalyticOnDisc p K π a N` by coefficient bounds. -/
theorem norm_le_iff (f : AnalyticOnDisc p K π a N) {r : ℝ} :
    ‖f‖ ≤ r ↔ ∀ n : ℕ, ‖PowerSeries.coeff n f.taylorSeries‖ ≤ r := by
  refine ⟨fun h n ↦ (f.norm_coeff_taylorSeries_le n).trans h, fun h ↦ ?_⟩
  obtain ⟨s, hs⟩ := f.exists_norm_coeff_taylorSeries_eq_norm
  exact hs ▸ h s

/-- Pointwise values of `f : AnalyticOnDisc p K π a N` are bounded in norm by `‖f‖`. -/
theorem norm_apply_le (f : AnalyticOnDisc p K π a N) (y : ResidueDisc p K π a N) :
    ‖f y‖ ≤ ‖f‖ := by
  obtain ⟨x, rfl⟩ := residueDiscMap_surjective π a N y
  rw [← f.tsum_taylorSeries x]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    ((norm_nonneg _).trans (f.norm_coeff_taylorSeries_le 0)) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (norm_intermediateFieldToPadicComplex_coe_le_one x))).trans
    (f.norm_coeff_taylorSeries_le n)

/-- Scalar homogeneity of the norm on `AnalyticOnDisc p K π a N`. -/
theorem norm_smul_eq (c : ℂ_[p]) (f : AnalyticOnDisc p K π a N) :
    ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rw [norm_def]
  simp only [taylorSeries_smul, PowerSeries.coeff_smul, smul_eq_mul, norm_mul]
  exact (Real.mul_iSup_of_nonneg (norm_nonneg c)
    (fun n ↦ ‖PowerSeries.coeff n f.taylorSeries‖)).symm

private lemma analyticOnDisc_norm_add_le_max (f g : AnalyticOnDisc p K π a N) :
    ‖f + g‖ ≤ max ‖f‖ ‖g‖ := by
  rw [norm_le_iff]; intro n; rw [taylorSeries_add, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (f.norm_coeff_taylorSeries_le n) (g.norm_coeff_taylorSeries_le n))

private lemma analyticOnDisc_norm_add_le (f g : AnalyticOnDisc p K π a N) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ :=
  (analyticOnDisc_norm_add_le_max f g).trans (max_le_add_of_nonneg
    ((norm_nonneg _).trans (f.norm_coeff_taylorSeries_le 0))
    ((norm_nonneg _).trans (g.norm_coeff_taylorSeries_le 0)))

private lemma analyticOnDisc_norm_neg (f : AnalyticOnDisc p K π a N) : ‖-f‖ = ‖f‖ := by
  simp [norm_def]

/-- Norm zero characterization on `AnalyticOnDisc p K π a N`. -/
theorem norm_eq_zero_iff (f : AnalyticOnDisc p K π a N) :
    ‖f‖ = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ taylorSeries_injective ?_, fun h ↦ by subst h; simp [norm_def]⟩
  ext n; simpa [h] using f.norm_coeff_taylorSeries_le n

/-- Normed additive commutative group structure on `AnalyticOnDisc p K π a N`. -/
noncomputable instance instNormedAddCommGroupAnalyticOnDisc :
    NormedAddCommGroup (AnalyticOnDisc p K π a N) where
  dist f g := ‖-f + g‖
  dist_self f := by rw [neg_add_cancel]; exact (norm_eq_zero_iff 0).mpr rfl
  dist_comm f g := by rw [← analyticOnDisc_norm_neg (-f + g), neg_add_rev, neg_neg, add_comm]
  dist_triangle f g h := by
    have hsplit : -f + h = (-f + g) + (-g + h) := by abel
    exact hsplit ▸ analyticOnDisc_norm_add_le (-f + g) (-g + h)
  eq_of_dist_eq_zero {f g} h := neg_add_eq_zero.mp ((norm_eq_zero_iff (-f + g)).mp h)
  dist_eq _ _ := rfl

/-- Normed `ℂ_[p]`-vector space structure on `AnalyticOnDisc p K π a N`. -/
noncomputable instance instNormedSpaceAnalyticOnDisc :
    NormedSpace ℂ_[p] (AnalyticOnDisc p K π a N) where
  norm_smul_le c f := (norm_smul_eq c f).le

/-- Ultrametric distance property for `AnalyticOnDisc p K π a N`. -/
instance instIsUltrametricDistAnalyticOnDisc : IsUltrametricDist (AnalyticOnDisc p K π a N) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    analyticOnDisc_norm_add_le_max

private noncomputable def toRestrictedSubring (f : AnalyticOnDisc p K π a N) :
    PowerSeries.IsRestricted.subring (R := ℂ_[p]) 1 :=
  ⟨f.taylorSeries, f.isRestricted_taylorSeries⟩

private lemma norm_toRestrictedSubring (f : AnalyticOnDisc p K π a N) :
    ‖toRestrictedSubring f‖ = ‖f‖ := by
  rw [TauCeti.PowerSeries.norm_eq_gaussNorm, norm_eq_gaussNorm]; rfl

/-- Completeness of `AnalyticOnDisc p K π a N`. -/
instance instCompleteSpaceAnalyticOnDisc : CompleteSpace (AnalyticOnDisc p K π a N) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_res : CauchySeq (fun k ↦ toRestrictedSubring (u k)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨K₀, hK₀⟩ := hu ε hε; refine ⟨K₀, fun k hk m hm ↦ ?_⟩
    have hsub : toRestrictedSubring (u k) - toRestrictedSubring (u m) =
        toRestrictedSubring (u k - u m) := Subtype.ext (taylorSeries_sub (u k) (u m)).symm
    rw [dist_eq_norm, hsub, norm_toRestrictedSubring, ← dist_eq_norm]; exact hK₀ k hk m hm
  obtain ⟨g_res, hg_res⟩ := cauchySeq_tendsto_of_complete hu_res
  let f₀ : ResidueDisc p K π a N → ℂ_[p] := fun y ↦
    ∑' n : ℕ, PowerSeries.coeff n (g_res : PowerSeries ℂ_[p]) *
      (intermediateFieldToPadicComplex p K (y.2.choose : K)) ^ n
  have hf₀_eval : ∀ x : 𝒪[K], f₀ (residueDiscMap p K π a N x) =
      ∑' n : ℕ, PowerSeries.coeff n (g_res : PowerSeries ℂ_[p]) *
        (intermediateFieldToPadicComplex p K (x : K)) ^ n := by
    intro x; set y := residueDiscMap p K π a N x; set x' := y.2.choose
    have hyx : residueDiscMap p K π a N x' = y := Subtype.ext y.2.choose_spec.symm
    have heval_tendsto : ∀ z : 𝒪[K], Filter.Tendsto
        (fun k ↦ ∑' n : ℕ, PowerSeries.coeff n (u k).taylorSeries *
          (intermediateFieldToPadicComplex p K (z : K)) ^ n)
        Filter.atTop (nhds (∑' n : ℕ, PowerSeries.coeff n (g_res : PowerSeries ℂ_[p]) *
          (intermediateFieldToPadicComplex p K (z : K)) ^ n)) := by
      intro z; rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hg_res ε hε; refine ⟨K₀, fun k hk ↦ ?_⟩
      have hsub : (∑' n : ℕ, PowerSeries.coeff n (u k).taylorSeries *
            (intermediateFieldToPadicComplex p K (z : K)) ^ n) -
          (∑' n : ℕ, PowerSeries.coeff n (g_res : PowerSeries ℂ_[p]) *
            (intermediateFieldToPadicComplex p K (z : K)) ^ n) =
          ((toRestrictedSubring (u k) - g_res : PowerSeries.IsRestricted.subring (R := ℂ_[p]) 1) :
            PowerSeries ℂ_[p]).evalAt (intermediateFieldToPadicComplex p K (z : K)) := by
        rw [PowerSeries.evalAt_def]
        simp only [AddSubgroupClass.coe_sub, map_sub, sub_mul, smul_eq_mul, toRestrictedSubring]
        exact ((u k).summable_taylorSeries z).tsum_sub
          (summable_of_tendsto_coeff_zero p K
            ((tendsto_coeff_zero_iff_isRestricted p _).mpr g_res.2) z) |>.symm
      rw [dist_eq_norm, hsub]
      refine (PowerSeries.norm_evalAt_le_gaussNorm
        (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted (toRestrictedSubring (u k) - g_res).2)
        (norm_intermediateFieldToPadicComplex_coe_le_one z)).trans_lt ?_
      simpa [TauCeti.PowerSeries.norm_eq_gaussNorm, dist_eq_norm] using hK₀ k hk
    have hconst : ∀ k : ℕ,
        (∑' n : ℕ, PowerSeries.coeff n (u k).taylorSeries *
          (intermediateFieldToPadicComplex p K (x' : K)) ^ n) =
        (∑' n : ℕ, PowerSeries.coeff n (u k).taylorSeries *
          (intermediateFieldToPadicComplex p K (x : K)) ^ n) := fun k ↦ by
      rw [(u k).tsum_taylorSeries x', (u k).tsum_taylorSeries x, hyx]
    exact tendsto_nhds_unique ((heval_tendsto x').congr hconst) (heval_tendsto x)
  have hg₀ : Filter.Tendsto (fun n ↦ PowerSeries.coeff n (g_res : PowerSeries ℂ_[p]))
      Filter.atTop (nhds 0) := (tendsto_coeff_zero_iff_isRestricted p _).mpr g_res.2
  let f_lim : AnalyticOnDisc p K π a N := ⟨f₀, ⟨(g_res : PowerSeries ℂ_[p]), hg₀, hf₀_eval⟩⟩
  refine ⟨f_lim, ?_⟩
  have htay : f_lim.taylorSeries = (g_res : PowerSeries ℂ_[p]) :=
    taylorSeries_eq_of_tsum_eq hg₀ hf₀_eval
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hg_res ε hε; refine ⟨K₀, fun k hk ↦ ?_⟩
  have hsub : toRestrictedSubring (u k) - g_res = toRestrictedSubring (u k - f_lim) := by
    ext1; change (u k).taylorSeries - (g_res : PowerSeries ℂ_[p]) = (u k - f_lim).taylorSeries
    rw [taylorSeries_sub, htay]
  rw [dist_eq_norm, ← norm_toRestrictedSubring, ← hsub, ← dist_eq_norm]; exact hK₀ k hk

end AnalyticOnDisc

end AnalyticOnDisc

end LocalField
