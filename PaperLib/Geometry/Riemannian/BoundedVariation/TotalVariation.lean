/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Section

/-!
# Distributional Total Variation and Perimeter on Riemannian Manifolds

Let `(M, g)` be a smooth (`C^∞`) finite-dimensional Hausdorff second-countable Riemannian
manifold without boundary, with Borel `σ`-algebra and `TauCeti.riemannianVolume I M`. This
module defines `RiemannianBV.totalVariation`, `RiemannianBV.MemBV`, `RiemannianBV.perimeter`,
and `RiemannianBV.HasFinitePerimeter`, proving duality bounds, a.e. invariance, seminorm and
constant laws, lower semicontinuity, the `C¹` gradient formula `∫ ‖∇f‖ dV` on compact manifolds,
and round-sphere witnesses.

## Main declarations

* `RiemannianBV.totalVariation`, `RiemannianBV.MemBV`, `RiemannianBV.perimeter`,
  `RiemannianBV.HasFinitePerimeter`: total variation, `BV(M)`, perimeter, finite perimeter.
* `RiemannianBV.ofReal_integral_le_totalVariation`, `RiemannianBV.totalVariation_le_iff`,
  `RiemannianBV.totalVariation_congr_ae`: duality bounds and a.e. invariance.
* `RiemannianBV.totalVariation_add_le`, `RiemannianBV.totalVariation_smul`,
  `RiemannianBV.totalVariation_add_const`, `RiemannianBV.perimeter_compl`: seminorm & constants.
* `RiemannianBV.totalVariation_le_liminf_of_tendsto_L1`, `RiemannianBV.perimeter_le_liminf`:
  lower semicontinuity under distributional, `L¹`, and measure convergence.
* `RiemannianBV.totalVariation_eq_lintegral_mgradient_of_contMDiff`,
  `RiemannianBV.memBV_of_contMDiff`: `C¹` gradient formula on compact manifolds.
* `RiemannianBV.memBV_height_sphere_two`, `RiemannianBV.zero_lt_totalVariation_height_sphere_two`:
  round-sphere witnesses.
-/

public section
noncomputable section
open Bundle Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal symmDiff Topology

namespace RiemannianBV

section Core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instRiemBVContinuousBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- The **distributional total variation** of `f : M → ℝ` on `(M, g)`: the extended supremum of
`∫ f div X dV` over compactly supported `C^∞` vector fields `X` with `‖X x‖ ≤ 1` on `M`. -/
def totalVariation (f : M → ℝ) : ℝ≥0∞ :=
  ⨆ (X : (x : M) → TangentSpace I x)
    (_ : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (_ : HasCompactSupport (β := E) X) (_ : ∀ x, ‖X x‖ ≤ 1),
    ENNReal.ofReal (∫ x, f x * divergence I X x ∂riemannianVolume I M)

/-- A function `f : M → ℝ` has **bounded variation** on `(M, g)` if it is volume-integrable
and has finite distributional total variation. -/
def MemBV (f : M → ℝ) : Prop := Integrable f (riemannianVolume I M) ∧ totalVariation I M f < ⊤

/-- The **variational perimeter** of `s : Set M`, defined as `V[s.indicator 1]`. -/
def perimeter (s : Set M) : ℝ≥0∞ := totalVariation I M (s.indicator 1)

/-- A subset `s : Set M` has **finite perimeter** on `(M, g)` if `MemBV I M (s.indicator 1)`. -/
def HasFinitePerimeter (s : Set M) : Prop := MemBV I M (s.indicator 1)

variable {I M}

theorem totalVariation_def (f : M → ℝ) :
    totalVariation I M f =
      ⨆ (X : (x : M) → TangentSpace I x)
        (_ : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
        (_ : HasCompactSupport (β := E) X) (_ : ∀ x, ‖X x‖ ≤ 1),
        ENNReal.ofReal (∫ x, f x * divergence I X x ∂riemannianVolume I M) := by
  rw [totalVariation]

theorem memBV_iff {f : M → ℝ} :
    MemBV I M f ↔ Integrable f (riemannianVolume I M) ∧ totalVariation I M f < ⊤ := by rw [MemBV]

theorem perimeter_def (s : Set M) :
    perimeter I M s = totalVariation I M (s.indicator 1) := by rw [perimeter]

theorem hasFinitePerimeter_iff {s : Set M} :
    HasFinitePerimeter I M s ↔ MemBV I M (s.indicator 1) := by rw [HasFinitePerimeter]

theorem MemBV.integrable {f : M → ℝ} (hf : MemBV I M f) :
    Integrable f (riemannianVolume I M) := (memBV_iff.mp hf).1

theorem MemBV.totalVariation_lt_top {f : M → ℝ} (hf : MemBV I M f) :
    totalVariation I M f < ⊤ := (memBV_iff.mp hf).2

theorem HasFinitePerimeter.integrable_indicator {s : Set M} (hs : HasFinitePerimeter I M s) :
    Integrable (s.indicator (1 : M → ℝ)) (riemannianVolume I M) :=
  (hasFinitePerimeter_iff.mp hs).1

theorem HasFinitePerimeter.perimeter_lt_top {s : Set M} (hs : HasFinitePerimeter I M s) :
    perimeter I M s < ⊤ := by rw [perimeter_def]; exact (hasFinitePerimeter_iff.mp hs).2

/-! ### Duality Bounds and Almost-Everywhere Invariance -/

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
private lemma divergence_neg_field {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (x : M) :
    divergence I (-X) x = -divergence I X x := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [show (-X) = (-1 : ℝ) • X from funext fun _ ↦ by simp,
    divergence_smul I (-1) X x ((hX x).mdifferentiableAt (by simp)), neg_one_mul]

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
private lemma continuous_divergence_of_contMDiff {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    Continuous (divergence I X) := by
  have : IsManifold I (0 + 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I (0 + 1) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact (contMDiff_divergence (I := I) (n := 0) (m := 2) (k := 1) (by simp) (by simp)
    (by simpa using hX.of_le (by simp))).continuous

private lemma integrable_mul_divergence_of_locallyIntegrable [T2Space M] {f : M → ℝ}
    (hf : LocallyIntegrable f (riemannianVolume I M)) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hc : HasCompactSupport (β := E) X) :
    Integrable (fun x ↦ f x * divergence I X x) (riemannianVolume I M) := by
  simpa only [smul_eq_mul, mul_comm] using hf.integrable_smul_left_of_hasCompactSupport
    (continuous_divergence_of_contMDiff hX) (hc.divergence I)

/-- An admissible smooth compactly supported unit vector field bounds `totalVariation` below. -/
theorem ofReal_integral_le_totalVariation {f : M → ℝ} (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hc : HasCompactSupport (β := E) X) (hX1 : ∀ x, ‖X x‖ ≤ 1) :
    ENNReal.ofReal (∫ x, f x * divergence I X x ∂riemannianVolume I M) ≤
      totalVariation I M f := by
  rw [totalVariation_def]; exact le_iSup₂_of_le X hX (le_iSup₂_of_le hc hX1 le_rfl)

/-- Characterization of upper bounds on `RiemannianBV.totalVariation`. -/
theorem totalVariation_le_iff {f : M → ℝ} {c : ℝ≥0∞} :
    totalVariation I M f ≤ c ↔
      ∀ (X : (x : M) → TangentSpace I x),
        ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X → (∀ x, ‖X x‖ ≤ 1) →
        ENNReal.ofReal (∫ x, f x * divergence I X x ∂riemannianVolume I M) ≤ c := by
  simp only [totalVariation_def, iSup_le_iff]

/-- Every admissible test pairing is bounded in absolute value by the total variation. -/
theorem ofReal_abs_integral_le_totalVariation {f : M → ℝ} (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hc : HasCompactSupport (β := E) X) (hX1 : ∀ x, ‖X x‖ ≤ 1) :
    ENNReal.ofReal |∫ x, f x * divergence I X x ∂riemannianVolume I M| ≤
      totalVariation I M f := by
  rcases le_total 0 (∫ x, f x * divergence I X x ∂riemannianVolume I M) with h | h
  · rw [abs_of_nonneg h]; exact ofReal_integral_le_totalVariation X hX hc hX1
  · rw [abs_of_nonpos h, show -∫ x, f x * divergence I X x ∂riemannianVolume I M =
        ∫ x, f x * divergence I (-X) x ∂riemannianVolume I M by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [divergence_neg_field hX x, mul_neg])]
    exact ofReal_integral_le_totalVariation (-X) hX.neg_section hc.neg
      fun x ↦ by simpa using hX1 x

/-- A smooth compactly supported test field bounded by `c` pairs to `≤ ofReal c * V[f]`. -/
theorem ofReal_abs_integral_le_ofReal_mul_totalVariation {f : M → ℝ}
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hc : HasCompactSupport (β := E) X) {c : ℝ} (hXc : ∀ x, ‖X x‖ ≤ c) :
    ENNReal.ofReal |∫ x, f x * divergence I X x ∂riemannianVolume I M| ≤
      ENNReal.ofReal c * totalVariation I M f := by
  rcases le_or_gt c 0 with hc0 | hc0
  · have hX0 : X = 0 := funext fun x ↦ norm_le_zero_iff.mp ((hXc x).trans hc0); subst hX0; simp
  · let Y : (x : M) → TangentSpace I x := c⁻¹ • X
    have hY1 (x : M) : ‖Y x‖ ≤ 1 := by
      simpa [Y, norm_smul, abs_of_pos hc0, inv_mul_le_iff₀ hc0] using hXc x
    rw [show ∫ x, f x * divergence I X x ∂riemannianVolume I M =
        c * ∫ x, f x * divergence I Y x ∂riemannianVolume I M by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [divergence_smul I c⁻¹ X x ((hX x).mdifferentiableAt (by simp))]
      field_simp [hc0.ne'], abs_mul, abs_of_pos hc0, ENNReal.ofReal_mul hc0.le]
    exact mul_le_mul_of_nonneg_left (ofReal_abs_integral_le_totalVariation
      Y hX.const_smul_section hc.smul_left hY1) bot_le

/-- Total variation depends only on the `riemannianVolume`-almost everywhere equivalence class. -/
theorem totalVariation_congr_ae {f g : M → ℝ} (h : f =ᵐ[riemannianVolume I M] g) :
    totalVariation I M f = totalVariation I M g := by
  simp_rw [totalVariation_def]
  refine iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  congr 1; exact integral_congr_ae (h.mono fun x hx ↦ by simp [hx])

/-- Membership in `BV(M)` is invariant under almost-everywhere agreement. -/
theorem memBV_congr_ae {f g : M → ℝ} (h : f =ᵐ[riemannianVolume I M] g) :
    MemBV I M f ↔ MemBV I M g := by
  rw [memBV_iff, memBV_iff, totalVariation_congr_ae h]
  exact and_congr (integrable_congr h) Iff.rfl

/-- Variational perimeter is invariant under modification by a Riemannian-null set. -/
theorem perimeter_congr_ae {s t : Set M} (h : s =ᵐ[riemannianVolume I M] t) :
    perimeter I M s = perimeter I M t := totalVariation_congr_ae (indicator_ae_eq_of_ae_eq_set h)

theorem hasFinitePerimeter_congr_ae {s t : Set M} (h : s =ᵐ[riemannianVolume I M] t) :
    HasFinitePerimeter I M s ↔ HasFinitePerimeter I M t :=
  memBV_congr_ae (indicator_ae_eq_of_ae_eq_set h)

/-! ### Seminorm Properties and Constant Invariance -/

/-- The zero function has total variation zero. -/
@[simp] theorem totalVariation_zero : totalVariation I M 0 = 0 := by simp [totalVariation_def]

@[simp] theorem memBV_zero : MemBV I M 0 := memBV_iff.mpr ⟨integrable_zero _ _ _, by simp⟩

/-- Negation preserves total variation. -/
@[simp]
theorem totalVariation_neg (f : M → ℝ) : totalVariation I M (-f) = totalVariation I M f := by
  have key (w : M → ℝ) : totalVariation I M (-w) ≤ totalVariation I M w :=
    totalVariation_le_iff.mpr fun X hX hc hX1 ↦ by
      rw [show ∫ x, (-w) x * divergence I X x ∂riemannianVolume I M =
          ∫ x, w x * divergence I (-X) x ∂riemannianVolume I M from integral_congr_ae
        (.of_forall fun x ↦ by
          dsimp only; rw [Pi.neg_apply, divergence_neg_field hX x, neg_mul, mul_neg])]
      exact ofReal_integral_le_totalVariation (-X) hX.neg_section hc.neg
        fun x ↦ by simpa using hX1 x
  exact le_antisymm (key f) (by simpa using key (-f))

theorem MemBV.neg {f : M → ℝ} (hf : MemBV I M f) : MemBV I M (-f) :=
  memBV_iff.mpr ⟨hf.integrable.neg, by simpa using hf.totalVariation_lt_top⟩

@[simp] theorem memBV_neg_iff {f : M → ℝ} : MemBV I M (-f) ↔ MemBV I M f :=
  ⟨fun h ↦ by simpa using h.neg, MemBV.neg⟩

/-- Positive homogeneity of total variation. -/
theorem totalVariation_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (f : M → ℝ) :
    totalVariation I M (c • f) = ENNReal.ofReal c * totalVariation I M f := by
  simp_rw [totalVariation_def, ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  rw [← ENNReal.ofReal_mul hc, ← integral_const_mul]
  congr 2 with x; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Absolute homogeneity of total variation: `V[c • f] = ‖c‖ₑ * V[f]`. -/
theorem totalVariation_smul (c : ℝ) (f : M → ℝ) :
    totalVariation I M (c • f) = ‖c‖ₑ * totalVariation I M f := by
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, totalVariation_smul_of_nonneg hc]
  · rw [abs_of_nonpos hc, ← totalVariation_smul_of_nonneg (neg_nonneg.mpr hc), neg_smul,
      totalVariation_neg]

theorem MemBV.smul {f : M → ℝ} (hf : MemBV I M f) (c : ℝ) : MemBV I M (c • f) := by
  refine memBV_iff.mpr ⟨hf.integrable.smul c, ?_⟩
  rw [totalVariation_smul]; exact ENNReal.mul_lt_top (by finiteness) hf.totalVariation_lt_top

/-- Subadditivity of total variation for locally integrable functions. -/
theorem totalVariation_add_le_of_locallyIntegrable [T2Space M] {f : M → ℝ}
    (hf : LocallyIntegrable f (riemannianVolume I M)) (g : M → ℝ) :
    totalVariation I M (f + g) ≤ totalVariation I M f + totalVariation I M g := by
  refine totalVariation_le_iff.mpr fun X hX hc hX1 ↦ ?_
  have hif := integrable_mul_divergence_of_locallyIntegrable hf hX hc
  by_cases hig : Integrable (fun x ↦ g x * divergence I X x) (riemannianVolume I M)
  · rw [show ∫ x, (f + g) x * divergence I X x ∂riemannianVolume I M =
        ∫ x, f x * divergence I X x ∂riemannianVolume I M +
          ∫ x, g x * divergence I X x ∂riemannianVolume I M by
      simp_rw [Pi.add_apply, add_mul]; exact integral_add hif hig]
    exact ENNReal.ofReal_add_le.trans (add_le_add
      (ofReal_integral_le_totalVariation X hX hc hX1)
      (ofReal_integral_le_totalVariation X hX hc hX1))
  · rw [integral_undef fun h ↦ hig ((h.sub hif).congr (.of_forall fun x ↦ by simp [add_mul]))]
    simp

/-- Subadditivity of total variation for integrable functions: `V[f + g] ≤ V[f] + V[g]`. -/
theorem totalVariation_add_le [T2Space M] {f : M → ℝ}
    (hf : Integrable f (riemannianVolume I M)) (g : M → ℝ) :
    totalVariation I M (f + g) ≤ totalVariation I M f + totalVariation I M g :=
  totalVariation_add_le_of_locallyIntegrable hf.locallyIntegrable g

/-- Subadditivity for differences: `V[f - g] ≤ V[f] + V[g]`. -/
theorem totalVariation_sub_le [T2Space M] {f : M → ℝ}
    (hf : Integrable f (riemannianVolume I M)) (g : M → ℝ) :
    totalVariation I M (f - g) ≤ totalVariation I M f + totalVariation I M g := by
  simpa only [sub_eq_add_neg, totalVariation_neg] using totalVariation_add_le hf (-g)

theorem MemBV.add [T2Space M] {f g : M → ℝ} (hf : MemBV I M f) (hg : MemBV I M g) :
    MemBV I M (f + g) :=
  memBV_iff.mpr ⟨hf.integrable.add hg.integrable, (totalVariation_add_le hf.integrable g).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hf.totalVariation_lt_top, hg.totalVariation_lt_top⟩)⟩

theorem MemBV.sub [T2Space M] {f g : M → ℝ} (hf : MemBV I M f) (hg : MemBV I M g) :
    MemBV I M (f - g) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The empty set has perimeter zero. -/
@[simp] theorem perimeter_empty : perimeter I M ∅ = 0 := by
  rw [perimeter_def, indicator_empty]; exact totalVariation_zero

@[simp] theorem hasFinitePerimeter_empty : HasFinitePerimeter I M ∅ := by
  rw [hasFinitePerimeter_iff, indicator_empty]; exact memBV_zero

section BoundarylessConst

variable [I.Boundaryless] [T2Space M]

/-- Adding a constant leaves the total variation unchanged. -/
@[simp] theorem totalVariation_add_const (f : M → ℝ) (c : ℝ) :
    totalVariation I M (fun x ↦ f x + c) = totalVariation I M f := by
  have := I.locallyCompactSpace; have := ChartedSpace.locallyCompactSpace H M
  simp_rw [totalVariation_def]
  refine iSup_congr fun X ↦ iSup_congr fun hX ↦ iSup_congr fun hc ↦ iSup_congr fun _ ↦ ?_
  congr 1
  have hintc : Integrable (fun x ↦ c * divergence I X x) (riemannianVolume I M) :=
    ((continuous_divergence_of_contMDiff hX).integrable_of_hasCompactSupport
      (hc.divergence I)).const_mul c
  have hc0 : ∫ x, c * divergence I X x ∂riemannianVolume I M = 0 := by
    rw [integral_const_mul,
      integral_divergence_eq_zero (I := I) (M := M) (hX.of_le (by simp)) hc, mul_zero]
  simp_rw [add_mul]
  by_cases hif : Integrable (fun x ↦ f x * divergence I X x) (riemannianVolume I M)
  · rw [integral_add hif hintc, hc0, add_zero]
  · rw [integral_undef hif, integral_undef fun h ↦ hif <| by
      simpa only [Pi.sub_def, add_sub_cancel_right] using h.sub hintc]

/-- Subtracting `f` from a constant leaves the total variation unchanged. -/
@[simp] theorem totalVariation_const_sub (c : ℝ) (f : M → ℝ) :
    totalVariation I M (fun x ↦ c - f x) = totalVariation I M f := by
  rw [← totalVariation_neg f, ← totalVariation_add_const (-f) c]
  simp only [Pi.neg_apply, neg_add_eq_sub]

/-- Every constant function on a boundaryless Riemannian manifold has total variation zero. -/
@[simp] theorem totalVariation_const (c : ℝ) : totalVariation I M (fun _ : M ↦ c) = 0 := by
  simpa using totalVariation_add_const (I := I) (M := M) (0 : M → ℝ) c

theorem memBV_const [CompactSpace M] (c : ℝ) : MemBV I M (fun _ : M ↦ c) :=
  memBV_iff.mpr ⟨integrable_const c, by simp⟩

theorem MemBV.add_const [CompactSpace M] {f : M → ℝ} (hf : MemBV I M f) (c : ℝ) :
    MemBV I M (fun x ↦ f x + c) := by simpa only [Pi.add_def] using hf.add (memBV_const c)

/-- Complements have equal perimeter on a boundaryless Riemannian manifold. -/
@[simp] theorem perimeter_compl (s : Set M) : perimeter I M sᶜ = perimeter I M s := by
  have h : sᶜ.indicator (1 : M → ℝ) = fun x ↦ (-s.indicator 1) x + 1 := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [perimeter_def, perimeter_def, h, totalVariation_add_const, totalVariation_neg]

/-- The whole manifold has perimeter zero. -/
@[simp] theorem perimeter_univ : perimeter I M univ = 0 := by
  rw [← compl_empty, perimeter_compl, perimeter_empty]

@[simp] theorem hasFinitePerimeter_univ [CompactSpace M] : HasFinitePerimeter I M univ := by
  rw [hasFinitePerimeter_iff, indicator_univ]; exact memBV_const 1

@[simp] theorem hasFinitePerimeter_compl_iff [CompactSpace M] {s : Set M} :
    HasFinitePerimeter I M sᶜ ↔ HasFinitePerimeter I M s := by
  have h : sᶜ.indicator (1 : M → ℝ) = fun x ↦ 1 - s.indicator 1 x := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [hasFinitePerimeter_iff, hasFinitePerimeter_iff, memBV_iff, memBV_iff, h,
    totalVariation_const_sub]
  exact and_congr
    ⟨fun hc ↦ ((integrable_const (1 : ℝ)).sub hc).congr (.of_forall fun x ↦ by simp),
     fun hs ↦ (integrable_const (1 : ℝ)).sub hs⟩ Iff.rfl

end BoundarylessConst

theorem hasFinitePerimeter_iff_perimeter_lt_top [CompactSpace M] {s : Set M}
    (hs : NullMeasurableSet s (riemannianVolume I M)) :
    HasFinitePerimeter I M s ↔ perimeter I M s < ⊤ := by
  rw [hasFinitePerimeter_iff, memBV_iff, perimeter_def]
  exact and_iff_right ((integrable_const (1 : ℝ)).indicator₀ hs)

/-! ### Lower Semicontinuity -/

/-- **Lower semicontinuity under distributional convergence**: if test integrals against every
admissible smooth compactly supported field converge along `l`, then `V[f₀] ≤ liminf V[f k]`. -/
theorem totalVariation_le_liminf_of_tendsto_integral {ι : Type*} {l : Filter ι}
    {f : ι → M → ℝ} {f₀ : M → ℝ}
    (h : ∀ (X : (x : M) → TangentSpace I x),
      ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) →
      HasCompactSupport (β := E) X → (∀ x, ‖X x‖ ≤ 1) →
      Tendsto (fun k ↦ ∫ x, f k x * divergence I X x ∂riemannianVolume I M) l
        (𝓝 (∫ x, f₀ x * divergence I X x ∂riemannianVolume I M))) :
    totalVariation I M f₀ ≤ liminf (fun k ↦ totalVariation I M (f k)) l := by
  obtain rfl | hl := l.eq_or_neBot; · simp
  refine totalVariation_le_iff.mpr fun X hX hc hX1 ↦ ?_
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp (h X hX hc hX1)).liminf_eq]
  exact liminf_le_liminf (.of_forall fun k ↦ ofReal_integral_le_totalVariation X hX hc hX1)

/-- **Lower semicontinuity under local `L¹` convergence**: if `f k → f₀` in `L¹(K)` for every
compact `K ⊆ M`, then `V[f₀] ≤ liminf V[f k]`. -/
theorem totalVariation_le_liminf_of_tendsto_lintegral_compact [T2Space M]
    {ι : Type*} {l : Filter ι} {f : ι → M → ℝ} {f₀ : M → ℝ}
    (hf : ∀ᶠ k in l, LocallyIntegrable (f k) (riemannianVolume I M))
    (hf₀ : LocallyIntegrable f₀ (riemannianVolume I M))
    (h : ∀ K : Set M, IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖f k x - f₀ x‖ₑ ∂riemannianVolume I M) l (𝓝 0)) :
    totalVariation I M f₀ ≤ liminf (fun k ↦ totalVariation I M (f k)) l := by
  refine totalVariation_le_liminf_of_tendsto_integral fun X hX hc _ ↦ ?_
  have hdiv_cs := hc.divergence I
  obtain ⟨C, hC⟩ :=
    (continuous_divergence_of_contMDiff hX).bounded_above_of_compact_support hdiv_cs
  have hbound (w : M → ℝ) : ‖∫ x, w x * divergence I X x ∂riemannianVolume I M‖ₑ ≤
      ‖C‖ₑ * ∫⁻ x in tsupport (divergence I X), ‖w x‖ₑ ∂riemannianVolume I M := by
    rw [← lintegral_const_mul' _ _ eNorm_ne_top,
      ← lintegral_indicator (isClosed_tsupport _).measurableSet]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    by_cases hx : x ∈ tsupport (divergence I X)
    · rw [Set.indicator_of_mem hx, eNorm_mul]
      exact (mul_le_mul_of_nonneg_left (eNorm_le_iff_norm_le.mpr
        ((hC x).trans (Real.le_norm_self C))) (by positivity)).trans_eq (mul_comm _ _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hlim : Tendsto (fun k ↦ ‖C‖ₑ * ∫⁻ x in tsupport (divergence I X),
      ‖f k x - f₀ x‖ₑ ∂riemannianVolume I M) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (h _ hdiv_cs.isCompact) (Or.inr eNorm_ne_top)
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) (hf.mono fun k hk ↦ ?_)
  rw [eDist_eq_eNorm_sub, ← integral_sub (integrable_mul_divergence_of_locallyIntegrable hk hX hc)
    (integrable_mul_divergence_of_locallyIntegrable hf₀ hX hc)]
  simpa only [sub_mul] using hbound fun x ↦ f k x - f₀ x

/-- **Lower semicontinuity under `L¹` convergence** (measured in `ℝ≥0∞`): if `f k → f₀` in
`L¹(M, vol_g)`, then `V[f₀] ≤ liminf V[f k]`. -/
theorem totalVariation_le_liminf_of_tendsto_L1 [T2Space M] {ι : Type*} {l : Filter ι}
    {f : ι → M → ℝ} {f₀ : M → ℝ}
    (hf : ∀ᶠ k in l, Integrable (f k) (riemannianVolume I M))
    (hf₀ : Integrable f₀ (riemannianVolume I M))
    (h : Tendsto (fun k ↦ ∫⁻ x, ‖f k x - f₀ x‖ₑ ∂riemannianVolume I M) l (𝓝 0)) :
    totalVariation I M f₀ ≤ liminf (fun k ↦ totalVariation I M (f k)) l :=
  totalVariation_le_liminf_of_tendsto_lintegral_compact
    (hf.mono fun _ hk ↦ hk.locallyIntegrable) hf₀.locallyIntegrable fun _ _ ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
        fun _ ↦ setLIntegral_le_lintegral _ _

/-- **Lower semicontinuity under `L¹` convergence** (measured by the Bochner integral of
`|f k - f₀|`): if `∫ |f k - f₀| dV → 0`, then `V[f₀] ≤ liminf V[f k]`. -/
theorem totalVariation_le_liminf_of_tendsto_integral_abs [T2Space M] {ι : Type*} {l : Filter ι}
    {f : ι → M → ℝ} {f₀ : M → ℝ}
    (hf : ∀ᶠ k in l, Integrable (f k) (riemannianVolume I M))
    (hf₀ : Integrable f₀ (riemannianVolume I M))
    (h : Tendsto (fun k ↦ ∫ x, |f k x - f₀ x| ∂riemannianVolume I M) l (𝓝 0)) :
    totalVariation I M f₀ ≤ liminf (fun k ↦ totalVariation I M (f k)) l := by
  refine totalVariation_le_liminf_of_tendsto_L1 hf hf₀
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h)
      (.of_forall fun _ ↦ zero_le) (hf.mono fun k hk ↦ ?_))
  have hint : Integrable (fun x ↦ |f k x - f₀ x|) (riemannianVolume I M) := (hk.sub hf₀).norm
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)]
  simp only [Real.eNorm_eq_ofReal_abs, le_rfl]

/-- **Lower semicontinuity of variational perimeter**: if null-measurable sets `s k` converge
in measure to `s₀`, then `P(s₀) ≤ liminf P(s k)`. -/
theorem perimeter_le_liminf [T2Space M] {ι : Type*} {l : Filter ι} {s : ι → Set M} {s₀ : Set M}
    (hs : ∀ᶠ k in l, NullMeasurableSet (s k) (riemannianVolume I M))
    (hs₀ : NullMeasurableSet s₀ (riemannianVolume I M))
    (h : Tendsto (fun k ↦ riemannianVolume I M (s k ∆ s₀)) l (𝓝 0)) :
    perimeter I M s₀ ≤ liminf (fun k ↦ perimeter I M (s k)) l := by
  have hli {t : Set M} (ht : NullMeasurableSet t (riemannianVolume I M)) :
      LocallyIntegrable (t.indicator (1 : M → ℝ)) (riemannianVolume I M) := fun x ↦ by
    rcases (locallyIntegrable_const (1 : ℝ) (μ := riemannianVolume I M)) x with ⟨U, hU, h'U⟩
    exact ⟨U, hU, h'U.indicator₀ (ht.mono_ac Measure.restrict_le_self.absolutelyContinuous)⟩
  refine totalVariation_le_liminf_of_tendsto_lintegral_compact
    (hs.mono fun _ hk ↦ hli hk) (hli hs₀) fun _ _ ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) fun k ↦ ?_
  have hpt (x : M) : ‖(s k).indicator (1 : M → ℝ) x - s₀.indicator 1 x‖ₑ =
      (s k ∆ s₀).indicator 1 x := by
    by_cases h₁ : x ∈ s k <;> by_cases h₂ : x ∈ s₀ <;> simp [mem_symmDiff, h₁, h₂]
  simp_rw [hpt]; exact (setLIntegral_le_lintegral _ _).trans (lintegral_indicator_one_le _)

/-! ### Total Variation of `C¹` Functions -/

section C1Gradient
variable [I.Boundaryless] [T2Space M]

/-- Upper bound `V[f] ≤ ∫⁻ ‖∇f‖ₑ dV` for any `C¹` function without compactness. -/
theorem totalVariation_le_lintegral_mgradient_of_contMDiff {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    totalVariation I M f ≤ ∫⁻ x, ‖mgradient I f x‖ₑ ∂riemannianVolume I M := by
  have := I.locallyCompactSpace; have := ChartedSpace.locallyCompactSpace H M
  refine totalVariation_le_iff.mpr fun X hX hc hX1 ↦ ?_
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [integral_mul_divergence_of_hasCompactSupport_right hf (hX.of_le (by simp)) hc]
  have hpt (x : M) : ‖-mvfderiv I f x (X x)‖ₑ ≤ ‖mgradient I f x‖ₑ := by
    rw [eNorm_neg, ← inner_mgradient, eNorm_le_iff_norm_le, Real.norm_eq_abs]
    simpa only [mul_one] using (abs_real_inner_le_norm (mgradient I f x) (X x)).trans
      (mul_le_mul_of_nonneg_left (hX1 x) (norm_nonneg _))
  refine (by rw [integral_neg]; exact ENNReal.ofReal_le_ofReal (le_abs_self _) :
    _ ≤ ENNReal.ofReal |∫ x, -mvfderiv I f x (X x) ∂riemannianVolume I M|).trans ?_
  rw [← Real.eNorm_eq_ofReal_abs]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono hpt)

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_smooth_vectorField_norm_sub_lt
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (V : (x : M) → TangentSpace I x)
    (hV : Continuous (fun y ↦ (⟨y, V y⟩ : TangentBundle I M))) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, W y⟩ : TangentBundle I M)) ∧
      ∀ x, ‖W x - V x‖ < ε := by
  have := I.locallyCompactSpace; have := ChartedSpace.locallyCompactSpace H M
  have hloc (x₀ : M) : ∃ U ∈ 𝓝 x₀, ∃ sLoc : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent (⊤ : ℕ∞) (fun y ↦ (⟨y, sLoc y⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, sLoc y ∈ Metric.ball (V y) ε := by
    let e := trivializationAt E (TangentSpace I) x₀
    let sLoc : (y : M) → TangentSpace I y := fun y ↦ e.symm y (e ⟨x₀, V x₀⟩).2
    have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hs_sm : ContMDiffOn I I.tangent (⊤ : ℕ∞)
        (fun y ↦ (⟨y, sLoc y⟩ : TangentBundle I M)) e.baseSet := contMDiffOn_symm_baseSet _
    have hdiff : ContinuousAt (fun y ↦ (⟨y, sLoc y - V y⟩ : TangentBundle I M)) x₀ := by
      have hnegV := (continuousAt_const (x := x₀) (y := (-1 : ℝ))).smul_section hV.continuousAt
      simpa only [sub_eq_add_neg, neg_one_smul] using
        (hs_sm.continuousOn.continuousAt (e.open_baseSet.mem_nhds hx₀)).add_section ℝ hnegV
    have hnorm : ContinuousAt (fun y ↦ ‖sLoc y - V y‖) x₀ :=
      (continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).continuousAt.comp hdiff
    have hx₀_lt : ‖sLoc x₀ - V x₀‖ < ε := by
      dsimp only [sLoc]; rw [e.symm_apply_apply_mk hx₀ (V x₀), sub_self, norm_zero]; exact hε
    exact ⟨e.baseSet ∩ {y : M | ‖sLoc y - V y‖ < ε},
      inter_mem (e.open_baseSet.mem_nhds hx₀) (hnorm.eventually (gt_mem_nhds hx₀_lt)),
      sLoc, hs_sm.mono inter_subset_left,
      fun y hy ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hy.2⟩
  obtain ⟨W, hW⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (F_fiber := E)
    (TangentSpace I) (n := (⊤ : ℕ∞)) (fun x ↦ Metric.ball (V x) ε)
    (fun x ↦ convex_ball (V x) ε) hloc
  exact ⟨W, W.contMDiff, fun x ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hW x⟩

private lemma sub_le_sq_div_sqrt_add_sq {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    a - δ ≤ a ^ 2 / Real.sqrt (a ^ 2 + δ ^ 2) := by
  rcases lt_or_ge a δ with hlt | hle
  · exact (sub_neg.mpr hlt).le.trans (by positivity)
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hs : Real.sqrt (a ^ 2 + δ ^ 2) ≤ a + δ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc (a - δ) * Real.sqrt (a ^ 2 + δ ^ 2) ≤ (a - δ) * (a + δ) :=
          mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hle)
      _ ≤ a ^ 2 := by nlinarith

/-- **Exact gradient representation of total variation for `C¹` functions on compact manifolds**:
for `M` compact and `f ∈ C¹(M)`, `totalVariation I M f = ∫⁻ x, ‖∇f x‖ₑ ∂vol_g`. -/
theorem totalVariation_eq_lintegral_mgradient_of_contMDiff [CompactSpace M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    totalVariation I M f = ∫⁻ x, ‖mgradient I f x‖ₑ ∂riemannianVolume I M := by
  refine le_antisymm (totalVariation_le_lintegral_mgradient_of_contMDiff hf) ?_
  set vol := riemannianVolume I M
  have hgnorm_cont : Continuous (fun x ↦ ‖mgradient I f x‖) := continuous_norm_mgradient hf
  have hgnorm_int : Integrable (fun x ↦ ‖mgradient I f x‖) vol :=
    hgnorm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show ∫⁻ x, ‖mgradient I f x‖ₑ ∂vol = ENNReal.ofReal (∫ x, ‖mgradient I f x‖ ∂vol) by
    simp_rw [← ofReal_norm]
    exact (ofReal_integral_eq_lintegral_ofReal hgnorm_int
      (ae_of_all _ fun _ ↦ norm_nonneg _)).symm]
  set I₀ : ℝ := ∫ x, ‖mgradient I f x‖ ∂vol
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ENNReal.le_of_forall_pos_le_add fun ε_nn hε_pos _ ↦ ?_
  set ε : ℝ := (ε_nn : ℝ); set V₀ : ℝ := vol.real univ
  set δ : ℝ := ε / (4 * (V₀ + 1)); set η : ℝ := ε / (4 * (2 * I₀ + 1))
  have hε : 0 < ε := NNReal.coe_pos.mpr hε_pos; have hV₀ : 0 ≤ V₀ := measureReal_nonneg
  have hδ : 0 < δ := by positivity
  have hη : 0 < η := by positivity
  let c : M → ℝ := fun x ↦ -(Real.sqrt (‖mgradient I f x‖ ^ 2 + δ ^ 2))⁻¹
  have hs_pos (x : M) : 0 < Real.sqrt (‖mgradient I f x‖ ^ 2 + δ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hc_cont : Continuous c :=
    (((hgnorm_cont.pow 2).add continuous_const).sqrt.inv₀ fun x ↦ (hs_pos x).ne').neg
  let V : (x : M) → TangentSpace I x := fun x ↦ c x • mgradient I f x
  have hgrad_cont : Continuous (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) := by
    have : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact (contMDiff_mgradient (I := I) (n := 0) (by rwa [zero_add])).continuous
  obtain ⟨W, hW, hWV⟩ := exists_smooth_vectorField_norm_sub_lt V
    (continuous_iff_continuousAt.mpr fun x ↦
      hc_cont.continuousAt.smul_section hgrad_cont.continuousAt) hη
  let X : (x : M) → TangentSpace I x := (1 + η)⁻¹ • W
  have hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    hW.const_smul_section
  have hXc : HasCompactSupport (β := E) X := HasCompactSupport.of_compactSpace _
  have hX1 (x : M) : ‖X x‖ ≤ 1 := by
    have hV1 : ‖V x‖ ≤ 1 := by
      rw [show V x = c x • mgradient I f x from rfl, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_inv, abs_of_pos (hs_pos x), inv_mul_le_iff₀ (hs_pos x), mul_one]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg δ))
    rw [show X x = (1 + η)⁻¹ • W x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (1 + η)⁻¹), inv_mul_le_iff₀ (by positivity : 0 < 1 + η),
      mul_one]
    exact (norm_add_le (W x - V x) (V x)).trans' (by rw [sub_add_cancel]) |>.trans
      ((add_le_add (hWV x).le hV1).trans_eq (add_comm η 1))
  have hpt (x : M) : (1 + η)⁻¹ * ((1 - η) * ‖mgradient I f x‖ - δ) ≤ -mvfderiv I f x (X x) := by
    rw [← inner_mgradient, show X x = (1 + η)⁻¹ • W x from rfl, inner_smul_right, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmain : ‖mgradient I f x‖ - δ ≤ -inner ℝ (mgradient I f x) (V x) := by
      rw [show V x = c x • mgradient I f x from rfl, inner_smul_right,
        real_inner_self_eq_norm_sq, show c x = -(Real.sqrt (‖mgradient I f x‖ ^ 2 + δ ^ 2))⁻¹
          from rfl, neg_mul, neg_neg, inv_mul_eq_div]
      exact sub_le_sq_div_sqrt_add_sq (norm_nonneg _) hδ
    have herr : inner ℝ (mgradient I f x) (W x - V x) ≤ η * ‖mgradient I f x‖ :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hWV x).le (norm_nonneg _)).trans_eq (mul_comm _ _))
    have : -inner ℝ (mgradient I f x) (W x) =
        -inner ℝ (mgradient I f x) (V x) - inner ℝ (mgradient I f x) (W x - V x) := by
      rw [inner_sub_right]; ring
    linarith
  have hval : I₀ - ε ≤ ∫ x, f x * divergence I X x ∂vol := by
    have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    rw [integral_mul_divergence_of_hasCompactSupport_right hf (hX.of_le (by simp)) hXc,
      ← integral_neg]
    have hint_lhs : Integrable (fun x ↦ (1 + η)⁻¹ * ((1 - η) * ‖mgradient I f x‖ - δ)) vol :=
      ((hgnorm_int.const_mul (1 - η)).sub (integrable_const δ)).const_mul (1 + η)⁻¹
    have hint_rhs : Integrable (fun x ↦ -mvfderiv I f x (X x)) vol := by
      rw [show (fun x ↦ -mvfderiv I f x (X x)) = -(fun x ↦ inner ℝ (mgradient I f x) (X x)) from
        funext fun x ↦ by dsimp only [Pi.neg_apply]; rw [inner_mgradient]]
      exact (hgrad_cont.inner_bundle hX.continuous).neg.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_eq_lhs : ∫ x, (1 + η)⁻¹ * ((1 - η) * ‖mgradient I f x‖ - δ) ∂vol =
        (1 + η)⁻¹ * (I₀ - δ * V₀ - η * I₀) := by
      rw [integral_const_mul, integral_sub (hgnorm_int.const_mul (1 - η)) (integrable_const δ),
        integral_const_mul, integral_const, smul_eq_mul]
      change (1 + η)⁻¹ * ((1 - η) * I₀ - V₀ * δ) = (1 + η)⁻¹ * (I₀ - δ * V₀ - η * I₀); ring
    have hδV₀ : δ * V₀ ≤ ε / 4 := by
      rw [show δ = ε / (4 * (V₀ + 1)) from rfl, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hηI₀ : 2 * η * I₀ ≤ ε / 4 := by
      rw [show η = ε / (4 * (2 * I₀ + 1)) from rfl,
        show 2 * (ε / (4 * (2 * I₀ + 1))) * I₀ = ε * (2 * I₀) / (4 * (2 * I₀ + 1)) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have halg : I₀ - ε ≤ (1 + η)⁻¹ * (I₀ - δ * V₀ - η * I₀) := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 1 + η)]; nlinarith [mul_pos hη hε]
    exact halg.trans (hint_eq_lhs ▸ integral_mono hint_lhs hint_rhs hpt)
  calc ENNReal.ofReal I₀ = ENNReal.ofReal ((I₀ - ε) + ε) := by ring_nf
    _ ≤ ENNReal.ofReal (I₀ - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal (∫ x, f x * divergence I X x ∂vol) + (ε_nn : ℝ≥0∞) := by
      rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add (ENNReal.ofReal_le_ofReal hval) le_rfl
    _ ≤ totalVariation I M f + (ε_nn : ℝ≥0∞) :=
      add_le_add (ofReal_integral_le_totalVariation X hX hXc hX1) le_rfl

/-- Integral formula in `ℝ` for the total variation of a `C¹` function on a compact Riemannian
manifold. -/
theorem totalVariation_eq_ofReal_integral_mgradient_of_contMDiff [CompactSpace M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    totalVariation I M f = ENNReal.ofReal (∫ x, ‖mgradient I f x‖ ∂riemannianVolume I M) := by
  have hint : Integrable (fun x ↦ ‖mgradient I f x‖) (riemannianVolume I M) :=
    (continuous_norm_mgradient hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [totalVariation_eq_lintegral_mgradient_of_contMDiff hf]
  simp_rw [← ofReal_norm]
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _)).symm

/-- Every `C¹` function on a compact Riemannian manifold has bounded variation. -/
theorem memBV_of_contMDiff [CompactSpace M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    MemBV I M f := by
  refine memBV_iff.mpr ⟨hf.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  rw [totalVariation_eq_ofReal_integral_mgradient_of_contMDiff hf]; exact ENNReal.ofReal_lt_top

end C1Gradient

private lemma pos_measure_of_isOpen_nonempty [I.Boundaryless] {U : Set M}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < riemannianVolume I M U := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨x₀, hx₀⟩ := hne
  let V : Set M := U ∩ (extChartAt I x₀).source
  have hV_sub : V ⊆ (extChartAt I x₀).source := inter_subset_right
  have him_eq : (extChartAt I x₀) '' V =
      (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' V := by
    ext z; refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨_, h2, (extChartAt I x₀).right_inv h1⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨(extChartAt I x₀).map_source (hV_sub hx),
      by simpa only [mem_preimage, (extChartAt I x₀).left_inv (hV_sub hx)] using hx⟩
  have him_open : IsOpen ((extChartAt I x₀) '' V) := him_eq ▸
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) (hU.inter (isOpen_extChartAt_source x₀))
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE (E := E)
  have _ : BorelSpace E := extChartAtBorelSpaceE (E := E)
  have hhaar : (Module.finBasis ℝ E).addHaar ((extChartAt I x₀) '' V) ≠ 0 :=
    (him_open.measure_pos (Module.finBasis ℝ E).addHaar
      ⟨_, x₀, ⟨hx₀, mem_extChartAt_source x₀⟩, rfl⟩).ne'
  exact (pos_iff_ne_zero.mpr fun h0 ↦ hhaar ((riemannianVolume_eq_zero_iff_image_of_subset
    (I := I) hV_sub (Module.finBasis ℝ E).addHaar).mp h0)).trans_le
      (measure_mono inter_subset_left)

end Core

/-! ### Concrete Non-Degenerate Witnesses on Round Spheres -/

section SphereWitness
open scoped EuclideanSpace

/-- Every constant function on the round unit sphere has total variation zero. -/
theorem totalVariation_sphere_const {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace (sphere (0 : F) 1)] [BorelSpace (sphere (0 : F) 1)]
    {n : ℕ} [Fact (Module.finrank ℝ F = n + 1)] (c : ℝ) :
    totalVariation (𝓡 n) (sphere (0 : F) 1) (fun _ ↦ c) = 0 := totalVariation_const c

/-- Every linear height function `q ↦ ⟪a, q⟫` on the round unit sphere has bounded variation. -/
theorem memBV_inner_coe_sphere {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace (sphere (0 : F) 1)] [BorelSpace (sphere (0 : F) 1)]
    {n : ℕ} [Fact (Module.finrank ℝ F = n + 1)] (a : F) :
    MemBV (𝓡 n) (sphere (0 : F) 1) (fun q : sphere (0 : F) 1 ↦ inner ℝ a (q : F)) :=
  memBV_of_contMDiff ((innerSL ℝ a).contMDiff.comp (contMDiff_coe_sphere (E := F) (n := n)))

/-- A nonzero height function on `Sⁿ` (`n ≥ 1`) has strictly positive total variation. -/
theorem zero_lt_totalVariation_inner_coe_sphere {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace (sphere (0 : F) 1)]
    [BorelSpace (sphere (0 : F) 1)] {n : ℕ} [Fact (Module.finrank ℝ F = n + 1)] (hn : 1 ≤ n)
    {a : F} (ha : a ≠ 0) :
    0 < totalVariation (𝓡 n) (sphere (0 : F) 1)
      (fun q : sphere (0 : F) 1 ↦ inner ℝ a (q : F)) := by
  let g : sphere (0 : F) 1 → ℝ := fun q ↦ inner ℝ a (q : F)
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g :=
    (innerSL ℝ a).contMDiff.comp (contMDiff_coe_sphere (E := F) (n := n))
  have hrank : 2 ≤ Module.finrank ℝ F := by rw [Fact.out (p := Module.finrank ℝ F = n + 1)]; omega
  obtain ⟨v, hv_perp, hv0⟩ : ∃ v : F, v ∈ (Submodule.span ℝ {a})ᗮ ∧ v ≠ 0 := by
    by_contra! h
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {a})
    have hle : Module.finrank ℝ (Submodule.span ℝ {a}) ≤ 1 :=
      (finrank_span_le_card ({a} : Set F)).trans (by simp)
    rw [(Submodule.eq_bot_iff _).mpr h, finrank_bot, add_zero] at hsum; omega
  let p : sphere (0 : F) 1 := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩
  have hp_norm : ‖mgradient (𝓡 n) g p‖ = ‖a‖ := by
    have hp_in : inner ℝ a (p : F) = 0 := by
      have hp_m : (p : F) ∈ (Submodule.span ℝ {a})ᗮ := Submodule.smul_mem _ _ hv_perp
      rwa [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm] at hp_m
    have hsq := norm_mgradient_inner_coe_sphere_sq (E := F) (n := n) a p
    rw [hp_in, sq (0 : ℝ), mul_zero, sub_zero] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa [sq] using hsq)
  let U : Set (sphere (0 : F) 1) := {q | ‖a‖ / 2 < ‖mgradient (𝓡 n) g q‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_norm_mgradient hf)
  have hU_pos : 0 < riemannianVolume (𝓡 n) (sphere (0 : F) 1) U :=
    pos_measure_of_isOpen_nonempty (I := 𝓡 n) (M := sphere (0 : F) 1) hU_open ⟨p, by
      change ‖a‖ / 2 < ‖mgradient (𝓡 n) g p‖; rw [hp_norm]; linarith [norm_pos_iff.mpr ha]⟩
  rw [totalVariation_eq_lintegral_mgradient_of_contMDiff hf]
  have hlow : ENNReal.ofReal (‖a‖ / 2) * riemannianVolume (𝓡 n) (sphere (0 : F) 1) U ≤
      ∫⁻ q, ‖mgradient (𝓡 n) g q‖ₑ ∂riemannianVolume (𝓡 n) (sphere (0 : F) 1) := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' hU_open.measurableSet fun q hq ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hq.le
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity [norm_pos_iff.mpr ha])).ne'
    hU_pos.ne').trans_le hlow

/-- The first-coordinate height function on `S²` has bounded variation. -/
theorem memBV_height_sphere_two :
    MemBV (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin 3))) :=
  memBV_inner_coe_sphere (F := EuclideanSpace ℝ (Fin 3)) (n := 2) _

/-- The first-coordinate height function on `S²` has strictly positive total variation. -/
theorem zero_lt_totalVariation_height_sphere_two :
    0 < totalVariation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin 3))) := by
  let a : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have ha : a ≠ 0 := fun h ↦ by have : a 0 = 0 := congrArg (· 0) h; simp [a] at this
  exact zero_lt_totalVariation_inner_coe_sphere (F := EuclideanSpace ℝ (Fin 3)) (n := 2)
    (by norm_num) ha
end SphereWitness
end RiemannianBV
