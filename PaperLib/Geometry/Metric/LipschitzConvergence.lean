module

public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Logarithmic Metric Distortion, Lipschitz Convergence, and Closed Global Geodesics

This module develops symmetric logarithmic metric distortion for maps (`Metric.HasLogDistortionLe`)
and metrics on a fixed carrier (`Metric.HasMetricLogDistortionLe`), Lipschitz convergence of metric
structures (`Metric.TendstoLipschitz`), metric circle rescalings (`Metric.addCircleScale`), closed
global geodesics (`Metric.IsClosedGlobalGeodesic`) and closed $\varepsilon$-quasi-geodesics
(`Metric.IsClosedQuasiGeodesic`) modeled on `AddCircle l`, the Hodgson--Rivin geodesic convergence
theorem (`Metric.exists_subseq_isClosedGlobalGeodesic_of_tendstoLipschitz`), and attainment, lower
semicontinuity, and sequential openness of `Metric.minClosedGeodesicLength`.

## Main declarations

- `Metric.HasLogDistortionLe`: calculus (`mono`, `of_subsingleton`, `hasLogDistortionLe_id`,
  `Isometry.hasLogDistortionLe`, `hasLogDistortionLe_zero_iff_isometry`, `comp`,
  `Equiv.hasLogDistortionLe_symm`, `nonneg_of_nontrivial`), regularity (`lipschitzWith`,
  `antilipschitzWith`, `biLipschitzWith`, `uniformContinuous`, `continuous`, `injective`,
  `isEmbedding`), and bridges (`hasLogDistortionLe_iff_abs_log_div_le`, `isBiLipschitzDistortion`).
- `Metric.HasMetricLogDistortionLe`, `Metric.scaleMetricSpace`, `Metric.TendstoLipschitz`:
  `toUniformSpace_eq`, `toTopologicalSpace_eq`, `comp_tendsto`, `comp_subseq`, `tendsto_dist`,
  `tendstoUniformlyOn_dist`, and `tendstoUniformly_dist_of_compactSpace`.
- `Metric.addCircleScale`, `Metric.IsClosedGlobalGeodesic`, `Metric.IsClosedQuasiGeodesic`,
  `Metric.exists_subseq_isClosedGlobalGeodesic_of_tendstoLipschitz`.
- `Metric.closedGeodesicLengths`, `Metric.minClosedGeodesicLength`,
  `Metric.exists_isClosedGlobalGeodesic_minLength`,
  `Metric.minClosedGeodesicLength_le_liminf_of_tendstoLipschitz`,
  `Metric.pos_liminf_minClosedGeodesicLength_of_not_const`,
  `Metric.eventually_lt_minClosedGeodesicLength_of_pos_liminf`,
  `Metric.eventually_lt_minClosedGeodesicLength_of_tendstoLipschitz`.
- `Metric.hasLogDistortionLe_log_two_mul_two_real`,
  `Metric.not_hasLogDistortionLe_mul_two_real_of_lt_log_two`,
  `Metric.not_hasLogDistortionLe_sq_real`, `Metric.isClosedGlobalGeodesic_id_two_pi`,
  `Metric.tendstoLipschitz_scaleMetricSpace_inv_succ`,
  `Metric.minClosedGeodesicLength_antipodal_two_pi`.
-/

@[expose] public section

open Filter Function Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Metric

/-! ### Logarithmic Distortion of Maps -/

section MapLogDistortion

private lemma exp_neg_mul_le_iff {ε a b : ℝ} : Real.exp (-ε) * a ≤ b ↔ a ≤ Real.exp ε * b := by
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos ε)]

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map `f : X → Y` between pseudometric spaces has *logarithmic distortion at most `ε`* (`ε : ℝ`)
if `Real.exp (-ε) * dist x y ≤ dist (f x) (f y) ≤ Real.exp ε * dist x y` for all `x, y : X`. -/
def HasLogDistortionLe (ε : ℝ) (f : X → Y) : Prop :=
  ∀ x y : X, Real.exp (-ε) * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ Real.exp ε * dist x y

theorem hasLogDistortionLe_def (ε : ℝ) (f : X → Y) : HasLogDistortionLe ε f =
    (∀ x y : X, Real.exp (-ε) * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ Real.exp ε * dist x y) := rfl

theorem hasLogDistortionLe_iff {ε : ℝ} {f : X → Y} :
    HasLogDistortionLe ε f ↔ ∀ x y : X, Real.exp (-ε) * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ Real.exp ε * dist x y := Iff.rfl

/-- Pointwise lower distance bound from `Metric.HasLogDistortionLe`. -/
theorem HasLogDistortionLe.le_dist {ε : ℝ} {f : X → Y} (hf : HasLogDistortionLe ε f) (x y : X) :
    Real.exp (-ε) * dist x y ≤ dist (f x) (f y) := (hf x y).1

/-- Pointwise upper distance bound from `Metric.HasLogDistortionLe`. -/
theorem HasLogDistortionLe.dist_le {ε : ℝ} {f : X → Y} (hf : HasLogDistortionLe ε f) (x y : X) :
    dist (f x) (f y) ≤ Real.exp ε * dist x y := (hf x y).2

/-- Monotonicity of `Metric.HasLogDistortionLe` in the logarithmic distortion bound `ε`. -/
theorem HasLogDistortionLe.mono {ε₁ ε₂ : ℝ} {f : X → Y} (hf : HasLogDistortionLe ε₁ f)
    (hε : ε₁ ≤ ε₂) : HasLogDistortionLe ε₂ f := fun x y ↦
  ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hε)) dist_nonneg).trans (hf x y).1,
    (hf x y).2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε) dist_nonneg)⟩

/-- Every map out of a subsingleton pseudometric space has logarithmic distortion at most `ε`. -/
theorem HasLogDistortionLe.of_subsingleton [Subsingleton X] (ε : ℝ) (f : X → Y) :
    HasLogDistortionLe ε f := fun x y ↦ by simp [Subsingleton.elim x y]

/-- The identity map on any pseudometric space has logarithmic distortion at most `0`. -/
theorem hasLogDistortionLe_id : HasLogDistortionLe 0 (id : X → X) := fun _ _ ↦ by simp

/-- Every isometry between pseudometric spaces has logarithmic distortion at most `0`. -/
theorem _root_.Isometry.hasLogDistortionLe {f : X → Y} (hf : Isometry f) :
    HasLogDistortionLe 0 f := fun x y ↦ by simp [hf.dist_eq]

/-- A map between pseudometric spaces has logarithmic distortion `0` iff it is an isometry. -/
theorem hasLogDistortionLe_zero_iff_isometry {f : X → Y} :
    HasLogDistortionLe 0 f ↔ Isometry f := by
  rw [hasLogDistortionLe_iff, isometry_iff_dist_eq]
  refine forall₂_congr fun x y ↦ ?_
  simp only [neg_zero, Real.exp_zero, one_mul]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Composition of maps with logarithmic distortions `ε₁` and `ε₂` has distortion `ε₁ + ε₂`. -/
theorem HasLogDistortionLe.comp {Z : Type*} [PseudoMetricSpace Z] {ε₁ ε₂ : ℝ} {f : X → Y}
    {g : Y → Z} (hg : HasLogDistortionLe ε₂ g) (hf : HasLogDistortionLe ε₁ f) :
    HasLogDistortionLe (ε₁ + ε₂) (g ∘ f) := fun x y ↦
  ⟨calc Real.exp (-(ε₁ + ε₂)) * dist x y
        = Real.exp (-ε₂) * (Real.exp (-ε₁) * dist x y) := by
          rw [neg_add_rev, Real.exp_add, mul_assoc]
      _ ≤ Real.exp (-ε₂) * dist (f x) (f y) :=
          mul_le_mul_of_nonneg_left (hf x y).1 (Real.exp_pos _).le
      _ ≤ dist (g (f x)) (g (f y)) := (hg (f x) (f y)).1,
    calc dist (g (f x)) (g (f y)) ≤ Real.exp ε₂ * dist (f x) (f y) := (hg (f x) (f y)).2
      _ ≤ Real.exp ε₂ * (Real.exp ε₁ * dist x y) :=
          mul_le_mul_of_nonneg_left (hf x y).2 (Real.exp_pos _).le
      _ = Real.exp (ε₁ + ε₂) * dist x y := by rw [add_comm ε₁ ε₂, Real.exp_add, mul_assoc]⟩

/-- Inverse symmetry of `Metric.HasLogDistortionLe` for bijections. -/
theorem _root_.Equiv.hasLogDistortionLe_symm {ε : ℝ} {e : X ≃ Y} (he : HasLogDistortionLe ε e) :
    HasLogDistortionLe ε e.symm := fun y₁ y₂ ↦ by
  obtain ⟨hlo, hhi⟩ := he (e.symm y₁) (e.symm y₂)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hlo hhi
  exact ⟨exp_neg_mul_le_iff.mpr hhi, exp_neg_mul_le_iff.mp hlo⟩

/-- A bijection `e : X ≃ Y` has inverse with logarithmic distortion `ε` iff `e` does. -/
theorem _root_.Equiv.hasLogDistortionLe_symm_iff {ε : ℝ} {e : X ≃ Y} :
    HasLogDistortionLe ε e.symm ↔ HasLogDistortionLe ε e :=
  ⟨fun h ↦ e.symm_symm ▸ e.symm.hasLogDistortionLe_symm h, e.hasLogDistortionLe_symm⟩

/-- Every map with logarithmic distortion at most `ε` is `(Real.exp ε).toNNReal`-Lipschitz. -/
theorem HasLogDistortionLe.lipschitzWith {ε : ℝ} {f : X → Y} (hf : HasLogDistortionLe ε f) :
    LipschitzWith (Real.exp ε).toNNReal f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (Real.exp_pos ε).le]; exact (hf x y).2

/-- Every map with logarithmic distortion at most `ε` is `(Real.exp ε).toNNReal`-antilipschitz. -/
theorem HasLogDistortionLe.antilipschitzWith {ε : ℝ} {f : X → Y} (hf : HasLogDistortionLe ε f) :
    AntilipschitzWith (Real.exp ε).toNNReal f :=
  AntilipschitzWith.of_le_mul_dist fun x y ↦ by
    rw [Real.coe_toNNReal _ (Real.exp_pos ε).le]; exact exp_neg_mul_le_iff.mp (hf x y).1

/-- Every map with logarithmic distortion `ε` is symmetrically `(Real.exp ε).toNNReal`
bi-Lipschitz. -/
theorem HasLogDistortionLe.biLipschitzWith {ε : ℝ} {f : X → Y} (hf : HasLogDistortionLe ε f) :
    BiLipschitzWith (Real.exp ε).toNNReal (Real.exp ε).toNNReal f :=
  ⟨hf.antilipschitzWith, hf.lipschitzWith⟩

/-- Every map with logarithmic distortion at most `ε` is uniformly continuous. -/
theorem HasLogDistortionLe.uniformContinuous {ε : ℝ} {f : X → Y} (hf : HasLogDistortionLe ε f) :
    UniformContinuous f := hf.lipschitzWith.uniformContinuous

/-- Every map with logarithmic distortion at most `ε` is continuous. -/
theorem HasLogDistortionLe.continuous {ε : ℝ} {f : X → Y} (hf : HasLogDistortionLe ε f) :
    Continuous f := hf.uniformContinuous.continuous

/-- Bridge from `Metric.HasLogDistortionLe ε f` to
`Metric.IsBiLipschitzDistortion (Real.exp (2 * ε)) f`. -/
theorem HasLogDistortionLe.isBiLipschitzDistortion {ε : ℝ} {f : X → Y}
    (hf : HasLogDistortionLe ε f) : IsBiLipschitzDistortion (Real.exp (2 * ε)) f := by
  refine ⟨Real.exp (-ε), Real.exp_pos (-ε), fun x y ↦ ⟨(hf x y).1, ?_⟩⟩
  have hexp : Real.exp (2 * ε) * Real.exp (-ε) = Real.exp ε := by rw [← Real.exp_add]; ring_nf
  exact hexp ▸ (hf x y).2

end MapLogDistortion

section MetricDomainMapLogDistortion

variable {M Y : Type*} [MetricSpace M] [PseudoMetricSpace Y]

/-- On a nontrivial metric space, `Metric.HasLogDistortionLe ε f` forces `0 ≤ ε`. -/
theorem HasLogDistortionLe.nonneg_of_nontrivial [Nontrivial M] {ε : ℝ} {f : M → Y}
    (hf : HasLogDistortionLe ε f) : 0 ≤ ε := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  linarith [Real.exp_le_exp.mp
    (le_of_mul_le_mul_right ((hf x y).1.trans (hf x y).2) (dist_pos.mpr hxy))]

/-- Every map with logarithmic distortion at most `ε` out of a metric space is injective. -/
theorem HasLogDistortionLe.injective {ε : ℝ} {f : M → Y} (hf : HasLogDistortionLe ε f) :
    Injective f := hf.antilipschitzWith.injective

/-- Every map with logarithmic distortion `ε` out of a metric space is a topological embedding. -/
theorem HasLogDistortionLe.isEmbedding {ε : ℝ} {f : M → Y} (hf : HasLogDistortionLe ε f) :
    Topology.IsEmbedding f := hf.biLipschitzWith.isEmbedding

end MetricDomainMapLogDistortion

section MetricLogRatioBridge

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Exact logarithmic distance-ratio characterization of `Metric.HasLogDistortionLe` on metric
spaces: `f : X → Y` has logarithmic distortion at most `ε` iff `f` is injective and
`|Real.log (dist (f x) (f y) / dist x y)| ≤ ε` for all `x ≠ y`. -/
theorem hasLogDistortionLe_iff_abs_log_div_le {ε : ℝ} {f : X → Y} :
    HasLogDistortionLe ε f ↔
      Injective f ∧ ∀ x y : X, x ≠ y → |Real.log (dist (f x) (f y) / dist x y)| ≤ ε := by
  constructor
  · intro hf
    refine ⟨hf.injective, fun x y hxy ↦ abs_le.mpr ?_⟩
    have hdX : 0 < dist x y := dist_pos.mpr hxy
    have hr : 0 < dist (f x) (f y) / dist x y := div_pos (dist_pos.mpr (hf.injective.ne hxy)) hdX
    exact ⟨(Real.log_exp (-ε)).symm.trans_le
        (Real.log_le_log (Real.exp_pos (-ε)) ((le_div_iff₀ hdX).mpr (hf x y).1)),
      (Real.log_le_log hr ((div_le_iff₀ hdX).mpr (hf x y).2)).trans_eq (Real.log_exp ε)⟩
  · rintro ⟨hinj, hlog⟩ x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · have hdX : 0 < dist x y := dist_pos.mpr hxy
      have hr : 0 < dist (f x) (f y) / dist x y := div_pos (dist_pos.mpr (hinj.ne hxy)) hdX
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hlog x y hxy)
      exact ⟨(le_div_iff₀ hdX).mp ((Real.exp_le_exp.mpr hlo).trans_eq (Real.exp_log hr)),
        (div_le_iff₀ hdX).mp ((Real.exp_log hr).symm.trans_le (Real.exp_le_exp.mpr hhi))⟩

/-- Logarithmic distance-ratio characterization of `HasLogDistortionLe` for an injective map. -/
theorem _root_.Function.Injective.hasLogDistortionLe_iff_abs_log_div_le {ε : ℝ} {f : X → Y}
    (hf : Injective f) : HasLogDistortionLe ε f ↔
      ∀ x y : X, x ≠ y → |Real.log (dist (f x) (f y) / dist x y)| ≤ ε := by
  rw [Metric.hasLogDistortionLe_iff_abs_log_div_le, and_iff_right hf]

end MetricLogRatioBridge

/-! ### Metric Logarithmic Distortion and Lipschitz Convergence of Metrics -/

section MetricSpaceConvergence

variable {X : Type*}

/-- Two metrics `d₁` and `d₂` on `X` have *metric logarithmic distortion at most `ε`* (`ε : ℝ`) if
`Real.exp (-ε) * d₁(x, y) ≤ d₂(x, y) ≤ Real.exp ε * d₁(x, y)` for all `x, y : X`. -/
def HasMetricLogDistortionLe (d₁ d₂ : MetricSpace X) (ε : ℝ) : Prop :=
  ∀ x y : X, Real.exp (-ε) * @dist X d₁.toDist x y ≤ @dist X d₂.toDist x y ∧
    @dist X d₂.toDist x y ≤ Real.exp ε * @dist X d₁.toDist x y

theorem hasMetricLogDistortionLe_def (d₁ d₂ : MetricSpace X) (ε : ℝ) :
    HasMetricLogDistortionLe d₁ d₂ ε = (∀ x y : X,
      Real.exp (-ε) * @dist X d₁.toDist x y ≤ @dist X d₂.toDist x y ∧
        @dist X d₂.toDist x y ≤ Real.exp ε * @dist X d₁.toDist x y) := rfl

theorem hasMetricLogDistortionLe_iff {d₁ d₂ : MetricSpace X} {ε : ℝ} :
    HasMetricLogDistortionLe d₁ d₂ ε ↔ ∀ x y : X,
      Real.exp (-ε) * @dist X d₁.toDist x y ≤ @dist X d₂.toDist x y ∧
        @dist X d₂.toDist x y ≤ Real.exp ε * @dist X d₁.toDist x y := Iff.rfl

/-- Equivalence of `Metric.HasMetricLogDistortionLe d₁ d₂ ε` with `HasLogDistortionLe` for `id`. -/
theorem hasMetricLogDistortionLe_iff_hasLogDistortionLe_id (d₁ d₂ : MetricSpace X) (ε : ℝ) :
    HasMetricLogDistortionLe d₁ d₂ ε ↔
      @HasLogDistortionLe X X d₁.toPseudoMetricSpace d₂.toPseudoMetricSpace ε id := Iff.rfl

/-- Monotonicity of `Metric.HasMetricLogDistortionLe` in `ε`. -/
theorem HasMetricLogDistortionLe.mono {d₁ d₂ : MetricSpace X} {ε₁ ε₂ : ℝ}
    (h : HasMetricLogDistortionLe d₁ d₂ ε₁) (hε : ε₁ ≤ ε₂) : HasMetricLogDistortionLe d₁ d₂ ε₂ :=
  @HasLogDistortionLe.mono X X d₁.toPseudoMetricSpace d₂.toPseudoMetricSpace ε₁ ε₂ id h hε

/-- Reflexivity of `Metric.HasMetricLogDistortionLe` at distortion `0`. -/
theorem HasMetricLogDistortionLe.refl (d : MetricSpace X) : HasMetricLogDistortionLe d d 0 :=
  @hasLogDistortionLe_id X d.toPseudoMetricSpace

/-- Two metrics on `X` have metric logarithmic distortion at most `0` iff they are equal. -/
theorem hasMetricLogDistortionLe_zero_iff {d₁ d₂ : MetricSpace X} :
    HasMetricLogDistortionLe d₁ d₂ 0 ↔ d₁ = d₂ := by
  refine ⟨fun h ↦ MetricSpace.ext (Dist.ext (funext₂ fun x y ↦ ?_)), fun h ↦ h ▸ .refl d₁⟩
  obtain ⟨hlo, hhi⟩ := h x y; simp only [neg_zero, Real.exp_zero, one_mul] at hlo hhi
  exact le_antisymm hlo hhi

/-- Symmetry of `Metric.HasMetricLogDistortionLe` in the two metrics. -/
theorem HasMetricLogDistortionLe.symm {d₁ d₂ : MetricSpace X} {ε : ℝ}
    (h : HasMetricLogDistortionLe d₁ d₂ ε) : HasMetricLogDistortionLe d₂ d₁ ε :=
  @Equiv.hasLogDistortionLe_symm X X d₁.toPseudoMetricSpace d₂.toPseudoMetricSpace ε (.refl X) h

/-- Symmetric commutativity of `Metric.HasMetricLogDistortionLe`. -/
theorem hasMetricLogDistortionLe_comm {d₁ d₂ : MetricSpace X} {ε : ℝ} :
    HasMetricLogDistortionLe d₁ d₂ ε ↔ HasMetricLogDistortionLe d₂ d₁ ε := ⟨.symm, .symm⟩

/-- Triangle additivity of `Metric.HasMetricLogDistortionLe` across three metrics. -/
theorem HasMetricLogDistortionLe.trans {d₁ d₂ d₃ : MetricSpace X} {ε₁ ε₂ : ℝ}
    (h₁₂ : HasMetricLogDistortionLe d₁ d₂ ε₁) (h₂₃ : HasMetricLogDistortionLe d₂ d₃ ε₂) :
    HasMetricLogDistortionLe d₁ d₃ (ε₁ + ε₂) :=
  @HasLogDistortionLe.comp X X d₁.toPseudoMetricSpace d₂.toPseudoMetricSpace X
    d₃.toPseudoMetricSpace ε₁ ε₂ id id h₂₃ h₁₂

/-- On a nontrivial carrier, `Metric.HasMetricLogDistortionLe d₁ d₂ ε` implies `0 ≤ ε`. -/
theorem HasMetricLogDistortionLe.nonneg_of_nontrivial [Nontrivial X] {d₁ d₂ : MetricSpace X}
    {ε : ℝ} (h : HasMetricLogDistortionLe d₁ d₂ ε) : 0 ≤ ε :=
  @HasLogDistortionLe.nonneg_of_nontrivial X X d₁ d₂.toPseudoMetricSpace ‹Nontrivial X› ε id h

/-- Exact logarithmic distance-ratio characterization of `Metric.HasMetricLogDistortionLe`. -/
theorem hasMetricLogDistortionLe_iff_abs_log_div_le {d₁ d₂ : MetricSpace X} {ε : ℝ} :
    HasMetricLogDistortionLe d₁ d₂ ε ↔
      ∀ x y : X, x ≠ y → |Real.log (@dist X d₂.toDist x y / @dist X d₁.toDist x y)| ≤ ε :=
  @Function.Injective.hasLogDistortionLe_iff_abs_log_div_le X X d₁ d₂ ε id injective_id

/-- Metrics with finite logarithmic distortion induce the exact same `UniformSpace` structure. -/
theorem HasMetricLogDistortionLe.toUniformSpace_eq {d₁ d₂ : MetricSpace X} {ε : ℝ}
    (h : HasMetricLogDistortionLe d₁ d₂ ε) : d₁.toUniformSpace = d₂.toUniformSpace := by
  have h₁₂ : @UniformContinuous X X d₁.toUniformSpace d₂.toUniformSpace id :=
    @HasLogDistortionLe.uniformContinuous X X d₁.toPseudoMetricSpace d₂.toPseudoMetricSpace ε id h
  have h₂₁ : @UniformContinuous X X d₂.toUniformSpace d₁.toUniformSpace id :=
    @HasLogDistortionLe.uniformContinuous X X d₂.toPseudoMetricSpace d₁.toPseudoMetricSpace ε id
      h.symm
  exact UniformSpace.ext (Filter.ext fun r ↦
    ⟨fun hr ↦ (@uniformContinuous_def X X d₂.toUniformSpace d₁.toUniformSpace id).mp h₂₁ r hr,
      fun hr ↦ (@uniformContinuous_def X X d₁.toUniformSpace d₂.toUniformSpace id).mp h₁₂ r hr⟩)

/-- Metrics with finite logarithmic distortion induce the exact same `TopologicalSpace`. -/
theorem HasMetricLogDistortionLe.toTopologicalSpace_eq {d₁ d₂ : MetricSpace X} {ε : ℝ}
    (h : HasMetricLogDistortionLe d₁ d₂ ε) :
    d₁.toUniformSpace.toTopologicalSpace = d₂.toUniformSpace.toTopologicalSpace :=
  congrArg (@UniformSpace.toTopologicalSpace X) h.toUniformSpace_eq

/-- Pointwise distance difference bound `|d₁(x, y) - d₂(x, y)| ≤ (Real.exp |ε| - 1) * d₂(x, y)`. -/
theorem HasMetricLogDistortionLe.abs_dist_sub_le {d₁ d₂ : MetricSpace X} {ε : ℝ}
    (h : HasMetricLogDistortionLe d₁ d₂ ε) (x y : X) :
    |@dist X d₁.toDist x y - @dist X d₂.toDist x y| ≤
      (Real.exp |ε| - 1) * @dist X d₂.toDist x y := by
  obtain ⟨hlo, hhi⟩ := h.symm.mono (le_abs_self ε) x y
  have hr : 0 ≤ @dist X d₂.toDist x y := @dist_nonneg X d₂.toPseudoMetricSpace x y
  rw [abs_sub_le_iff]; refine ⟨by linarith, ?_⟩
  have hprod : Real.exp (-|ε|) * Real.exp |ε| = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_sq : 1 - Real.exp (-|ε|) ≤ Real.exp |ε| - 1 := by
    nlinarith [mul_nonneg (Real.exp_pos (-|ε|)).le (sq_nonneg (Real.exp |ε| - 1))]
  linarith [mul_le_mul_of_nonneg_right hexp_sq hr]

/-- Rescaling a `MetricSpace X` by `c > 0` yields a `MetricSpace X` with distance `c * d(x, y)`. -/
@[instance_reducible]
noncomputable def scaleMetricSpace (d : MetricSpace X) (c : ℝ) (hc : 0 < c) : MetricSpace X :=
  let _ := d
  { dist := fun x y ↦ c * dist x y
    dist_self := fun x ↦ by simp
    dist_comm := fun x y ↦ by rw [dist_comm]
    dist_triangle := fun x y z ↦ by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle x y z) hc.le
    eq_of_dist_eq_zero := fun hxy ↦ eq_of_dist_eq_zero ((mul_eq_zero.mp hxy).resolve_left hc.ne') }

/-- Distance in `scaleMetricSpace d c hc` equals `c` times the distance in `d`. -/
theorem dist_scaleMetricSpace (d : MetricSpace X) (c : ℝ) (hc : 0 < c) (x y : X) :
    @dist X (scaleMetricSpace d c hc).toDist x y = c * @dist X d.toDist x y := rfl

/-- `scaleMetricSpace d c hc` has metric logarithmic distortion at most `|Real.log c|` from `d`. -/
theorem hasMetricLogDistortionLe_scaleMetricSpace (d : MetricSpace X) (c : ℝ) (hc : 0 < c) :
    HasMetricLogDistortionLe (scaleMetricSpace d c hc) d |Real.log c| := fun x y ↦ by
  rw [dist_scaleMetricSpace]
  have hd : 0 ≤ @dist X d.toDist x y := @dist_nonneg X d.toPseudoMetricSpace x y
  have hle : Real.exp (-|Real.log c|) * c ≤ 1 := by
    nth_rw 2 [← Real.exp_log hc]
    rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith [le_abs_self (Real.log c)])
  have hge : 1 ≤ Real.exp |Real.log c| * c := by
    nth_rw 2 [← Real.exp_log hc]
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [neg_le_abs (Real.log c)])
  exact ⟨by simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hle hd,
    by simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hge hd⟩

/-- A sequence of metrics `d : ℕ → MetricSpace X` *converges in the Lipschitz sense* to
`d₀ : MetricSpace X` if `HasMetricLogDistortionLe (d n) d₀ (ε n)` for some `ε n → 0`. -/
def TendstoLipschitz (d : ℕ → MetricSpace X) (d₀ : MetricSpace X) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ n, HasMetricLogDistortionLe (d n) d₀ (ε n)

theorem tendstoLipschitz_def (d : ℕ → MetricSpace X) (d₀ : MetricSpace X) :
    TendstoLipschitz d d₀ =
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ n, HasMetricLogDistortionLe (d n) d₀ (ε n)) := rfl

theorem tendstoLipschitz_iff {d : ℕ → MetricSpace X} {d₀ : MetricSpace X} :
    TendstoLipschitz d d₀ ↔
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ n, HasMetricLogDistortionLe (d n) d₀ (ε n) :=
  Iff.rfl

/-- Every constant metric sequence converges to itself in the Lipschitz sense. -/
theorem tendstoLipschitz_const (d₀ : MetricSpace X) : TendstoLipschitz (fun _ ↦ d₀) d₀ :=
  ⟨fun _ ↦ 0, tendsto_const_nhds, fun _ ↦ HasMetricLogDistortionLe.refl d₀⟩

/-- Stability of `Metric.TendstoLipschitz` along any `φ : ℕ → ℕ` tending to `atTop`. -/
theorem TendstoLipschitz.comp_tendsto {d : ℕ → MetricSpace X} {d₀ : MetricSpace X}
    (hd : TendstoLipschitz d d₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoLipschitz (d ∘ φ) d₀ := by
  obtain ⟨ε, hε, hdε⟩ := hd; exact ⟨ε ∘ φ, hε.comp hφ, fun k ↦ hdε (φ k)⟩

/-- Stability of `Metric.TendstoLipschitz` along any strictly increasing subsequence `φ : ℕ → ℕ`. -/
theorem TendstoLipschitz.comp_subseq {d : ℕ → MetricSpace X} {d₀ : MetricSpace X}
    (hd : TendstoLipschitz d d₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoLipschitz (d ∘ φ) d₀ := hd.comp_tendsto hφ.tendsto_atTop

/-- Along a Lipschitz-convergent sequence, every `d n` has the same `UniformSpace` as `d₀`. -/
theorem TendstoLipschitz.toUniformSpace_eq {d : ℕ → MetricSpace X} {d₀ : MetricSpace X}
    (hd : TendstoLipschitz d d₀) (n : ℕ) : (d n).toUniformSpace = d₀.toUniformSpace := by
  obtain ⟨_, _, hdε⟩ := hd; exact (hdε n).toUniformSpace_eq

/-- Along a Lipschitz-convergent sequence, every `d n` has the same `TopologicalSpace` as `d₀`. -/
theorem TendstoLipschitz.toTopologicalSpace_eq {d : ℕ → MetricSpace X} {d₀ : MetricSpace X}
    (hd : TendstoLipschitz d d₀) (n : ℕ) :
    (d n).toUniformSpace.toTopologicalSpace = d₀.toUniformSpace.toTopologicalSpace := by
  obtain ⟨_, _, hdε⟩ := hd; exact (hdε n).toTopologicalSpace_eq

private lemma tendsto_exp_abs_sub_one {ε : ℕ → ℝ} (hε : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun n ↦ Real.exp |ε n| - 1) atTop (nhds 0) := by
  have h1 : Tendsto (fun n ↦ |ε n|) atTop (nhds 0) :=
    continuous_abs.tendsto' 0 0 abs_zero |>.comp hε
  simpa only [Function.comp_def, sub_self] using
    (Real.continuous_exp.tendsto' 0 1 Real.exp_zero |>.comp h1).sub
      (tendsto_const_nhds (x := (1 : ℝ)))

/-- Pointwise convergence of distances along a Lipschitz-convergent sequence of metrics. -/
theorem TendstoLipschitz.tendsto_dist {d : ℕ → MetricSpace X} {d₀ : MetricSpace X}
    (hd : TendstoLipschitz d d₀) (x y : X) :
    Tendsto (fun n ↦ @dist X (d n).toDist x y) atTop (nhds (@dist X d₀.toDist x y)) := by
  obtain ⟨ε, hε, hdε⟩ := hd; rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ Real.norm_eq_abs _ ▸ (hdε n).abs_dist_sub_le x y)
    (by simpa only [zero_mul] using (tendsto_exp_abs_sub_one hε).mul_const (@dist X d₀.toDist x y))

/-- Uniform convergence of distances on `s ×ˢ s` for any `d₀`-bounded subset `s`. -/
theorem TendstoLipschitz.tendstoUniformlyOn_dist {d : ℕ → MetricSpace X} {d₀ : MetricSpace X}
    (hd : TendstoLipschitz d d₀) {s : Set X} (hs : @Bornology.IsBounded X d₀.toBornology s) :
    TendstoUniformlyOn (fun n (p : X × X) ↦ @dist X (d n).toDist p.1 p.2)
      (fun p ↦ @dist X d₀.toDist p.1 p.2) atTop (s ×ˢ s) := by
  obtain ⟨ε, hε, hdε⟩ := hd
  obtain ⟨C, hC1, hC⟩ := (@isBounded_iff_exists_ge X d₀.toPseudoMetricSpace s 1).mp hs
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
  refine ((Metric.tendsto_nhds.mp (tendsto_exp_abs_sub_one hε)) (δ / C) (div_pos hδ hCpos)).mono
    fun n hn p hp ↦ ?_
  have hexp_nonneg : 0 ≤ Real.exp |ε n| - 1 := by linarith [Real.one_le_exp (abs_nonneg (ε n))]
  have hexp_lt : Real.exp |ε n| - 1 < δ / C := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hexp_nonneg] using hn
  rw [Real.dist_eq, abs_sub_comm]
  calc |@dist X (d n).toDist p.1 p.2 - @dist X d₀.toDist p.1 p.2|
      ≤ (Real.exp |ε n| - 1) * @dist X d₀.toDist p.1 p.2 := (hdε n).abs_dist_sub_le p.1 p.2
    _ ≤ (Real.exp |ε n| - 1) * C := mul_le_mul_of_nonneg_left (hC hp.1 hp.2) hexp_nonneg
    _ < δ / C * C := mul_lt_mul_of_pos_right hexp_lt hCpos
    _ = δ := div_mul_cancel₀ δ hCpos.ne'

/-- Uniform convergence of distances on `X × X` along `TendstoLipschitz` when `(X, d₀)` is
compact. -/
theorem TendstoLipschitz.tendstoUniformly_dist_of_compactSpace [d₀ : MetricSpace X]
    [CompactSpace X] {d : ℕ → MetricSpace X} (hd : TendstoLipschitz d d₀) :
    TendstoUniformly (fun n (p : X × X) ↦ @dist X (d n).toDist p.1 p.2)
      (fun p ↦ dist p.1 p.2) atTop := by
  rw [← tendstoUniformlyOn_univ, ← univ_prod_univ]
  exact hd.tendstoUniformlyOn_dist isCompact_univ.isBounded

end MetricSpaceConvergence

/-! ### Metric Circles, Rescaling, Closed Global Geodesics, and Closed Quasi-Geodesics -/

section ClosedGeodesics

/-- Explicit rescaling `AddCircle (1 : ℝ) → AddCircle l` induced by `t ↦ l * t` on `ℝ`. -/
noncomputable def addCircleScale (l : ℝ) : AddCircle (1 : ℝ) → AddCircle l :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℝ)) (AddSubgroup.zmultiples l)
    (AddMonoidHom.mulLeft l) fun x hx ↦ by
      rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨k, rfl⟩
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp [zsmul_eq_mul, mul_comm]⟩

theorem addCircleScale_def (l : ℝ) : addCircleScale l =
    ⇑(QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℝ)) (AddSubgroup.zmultiples l)
      (AddMonoidHom.mulLeft l) fun x hx ↦ by
        rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨k, rfl⟩
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp [zsmul_eq_mul, mul_comm]⟩) := rfl

@[simp, grind =] theorem addCircleScale_coe (l t : ℝ) :
    addCircleScale l (t : AddCircle (1 : ℝ)) = ((l * t : ℝ) : AddCircle l) := rfl

@[simp] theorem addCircleScale_zero (l : ℝ) : addCircleScale l 0 = 0 := by
  change addCircleScale l ((0 : ℝ) : AddCircle (1 : ℝ)) = 0
  rw [addCircleScale_coe, mul_zero, AddCircle.coe_zero]

@[simp] theorem addCircleScale_add (l : ℝ) (s t : AddCircle (1 : ℝ)) :
    addCircleScale l (s + t) = addCircleScale l s + addCircleScale l t := by
  induction s using QuotientAddGroup.induction_on
  induction t using QuotientAddGroup.induction_on
  change (((l * (_ + _)) : ℝ) : AddCircle l) = _; rw [mul_add, AddCircle.coe_add]; rfl

@[simp] theorem addCircleScale_neg (l : ℝ) (s : AddCircle (1 : ℝ)) :
    addCircleScale l (-s) = -addCircleScale l s := by
  induction s using QuotientAddGroup.induction_on
  change (((l * -_) : ℝ) : AddCircle l) = _; rw [mul_neg, AddCircle.coe_neg]; rfl

@[simp] theorem addCircleScale_sub (l : ℝ) (s t : AddCircle (1 : ℝ)) :
    addCircleScale l (s - t) = addCircleScale l s - addCircleScale l t := by
  rw [sub_eq_add_neg, addCircleScale_add, addCircleScale_neg, ← sub_eq_add_neg]

@[simp] theorem addCircleScale_one (t : AddCircle (1 : ℝ)) : addCircleScale 1 t = t := by
  induction t using QuotientAddGroup.induction_on with | H x =>
  change (((1 * x) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)); rw [one_mul]

private noncomputable def addCircleUnscale (l : ℝ) : AddCircle l → AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples l) (AddSubgroup.zmultiples (1 : ℝ))
    (AddMonoidHom.mulLeft l⁻¹) fun x hx ↦ by
      rw [AddSubgroup.mem_comap]
      rcases eq_or_ne l 0 with rfl | hl
      · simp
      · rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨k, rfl⟩
        refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
        change (k : ℤ) • (1 : ℝ) = l⁻¹ * ((k : ℤ) • l)
        simp only [zsmul_eq_mul, mul_one]; field_simp

private theorem addCircleUnscale_addCircleScale {l : ℝ} (hl : l ≠ 0) (t : AddCircle (1 : ℝ)) :
    addCircleUnscale l (addCircleScale l t) = t := by
  induction t using QuotientAddGroup.induction_on with | H x =>
  change (((l⁻¹ * (l * x)) : ℝ) : AddCircle (1 : ℝ)) = _; rw [inv_mul_cancel_left₀ hl]

private theorem addCircleScale_addCircleUnscale {l : ℝ} (hl : l ≠ 0) (u : AddCircle l) :
    addCircleScale l (addCircleUnscale l u) = u := by
  induction u using QuotientAddGroup.induction_on with | H x =>
  change (((l * (l⁻¹ * x)) : ℝ) : AddCircle l) = _; rw [mul_inv_cancel_left₀ hl]

/-- Norm scaling formula for `Metric.addCircleScale`: `‖addCircleScale l t‖ = |l| * ‖t‖`. -/
theorem norm_addCircleScale_abs (l : ℝ) (t : AddCircle (1 : ℝ)) :
    ‖addCircleScale l t‖ = |l| * ‖t‖ := by
  induction t using QuotientAddGroup.induction_on with | H x =>
  have h := AddCircle.norm_coe_mul (1 : ℝ) x l; rwa [mul_one] at h

/-- Exact distance scaling `dist (addCircleScale l s) (addCircleScale l t) = |l| * dist s t`. -/
theorem dist_addCircleScale_abs (l : ℝ) (s t : AddCircle (1 : ℝ)) :
    dist (addCircleScale l s) (addCircleScale l t) = |l| * dist s t := by
  rw [dist_eq_norm, ← addCircleScale_sub, norm_addCircleScale_abs, dist_eq_norm]

/-- Exact distance scaling `dist (addCircleScale l s) (addCircleScale l t) = l * dist s t` for
`0 < l`. -/
theorem dist_addCircleScale {l : ℝ} (hl : 0 < l) (s t : AddCircle (1 : ℝ)) :
    dist (addCircleScale l s) (addCircleScale l t) = l * dist s t := by
  rw [dist_addCircleScale_abs, abs_of_pos hl]

/-- `Metric.addCircleScale l` is `|l|.toNNReal`-Lipschitz for every `l : ℝ`. -/
theorem lipschitzWith_addCircleScale (l : ℝ) : LipschitzWith |l|.toNNReal (addCircleScale l) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [Real.coe_toNNReal _ (abs_nonneg l)]; exact (dist_addCircleScale_abs l s t).le

/-- `Metric.addCircleScale l` is continuous for every `l : ℝ`. -/
@[continuity, fun_prop] theorem continuous_addCircleScale (l : ℝ) :
    Continuous (addCircleScale l) := (lipschitzWith_addCircleScale l).continuous

/-- For `l ≠ 0`, `Metric.addCircleScale l` is a bijection `AddCircle (1 : ℝ) → AddCircle l`. -/
theorem bijective_addCircleScale {l : ℝ} (hl : l ≠ 0) : Bijective (addCircleScale l) :=
  ⟨LeftInverse.injective (addCircleUnscale_addCircleScale hl),
    RightInverse.surjective (addCircleScale_addCircleUnscale hl)⟩

variable {X : Type*}

/-- A map `γ : AddCircle l → X` is a *closed global geodesic* in `(X, d)` if it is an isometry
from `AddCircle l` into `(X, d)`. -/
def IsClosedGlobalGeodesic (d : MetricSpace X) {l : ℝ} (γ : AddCircle l → X) : Prop :=
  @Isometry (AddCircle l) X _ d.toPseudoMetricSpace.toPseudoEMetricSpace γ

theorem isClosedGlobalGeodesic_def (d : MetricSpace X) {l : ℝ} (γ : AddCircle l → X) :
    IsClosedGlobalGeodesic d γ =
      @Isometry (AddCircle l) X _ d.toPseudoMetricSpace.toPseudoEMetricSpace γ := rfl

@[simp, grind =] theorem isClosedGlobalGeodesic_iff {d : MetricSpace X} {l : ℝ}
    {γ : AddCircle l → X} :
    IsClosedGlobalGeodesic d γ ↔ ∀ u v : AddCircle l, @dist X d.toDist (γ u) (γ v) = dist u v :=
  @isometry_iff_dist_eq (AddCircle l) X _ d.toPseudoMetricSpace γ

/-- Equivalence of `Metric.IsClosedGlobalGeodesic d γ` with `Isometry γ` when `d` is ambient. -/
theorem isClosedGlobalGeodesic_iff_isometry [d : MetricSpace X] {l : ℝ} {γ : AddCircle l → X} :
    IsClosedGlobalGeodesic d γ ↔ Isometry γ := Iff.rfl

/-- A map `γ : AddCircle l → X` is a *closed `ε`-quasi-geodesic* in `(X, d)` if it has logarithmic
distortion at most `ε` from `AddCircle l` into `(X, d)`. -/
def IsClosedQuasiGeodesic (d : MetricSpace X) {l : ℝ} (ε : ℝ) (γ : AddCircle l → X) : Prop :=
  @HasLogDistortionLe (AddCircle l) X _ d.toPseudoMetricSpace ε γ

theorem isClosedQuasiGeodesic_def (d : MetricSpace X) {l : ℝ} (ε : ℝ) (γ : AddCircle l → X) :
    IsClosedQuasiGeodesic d ε γ =
      @HasLogDistortionLe (AddCircle l) X _ d.toPseudoMetricSpace ε γ := rfl

theorem isClosedQuasiGeodesic_iff {d : MetricSpace X} {l ε : ℝ}
    {γ : AddCircle l → X} : IsClosedQuasiGeodesic d ε γ ↔ ∀ u v : AddCircle l,
      Real.exp (-ε) * dist u v ≤ @dist X d.toDist (γ u) (γ v) ∧
        @dist X d.toDist (γ u) (γ v) ≤ Real.exp ε * dist u v := Iff.rfl

/-- Equivalence of `IsClosedQuasiGeodesic d ε γ` with `HasLogDistortionLe ε γ` for ambient `d`. -/
theorem isClosedQuasiGeodesic_iff_hasLogDistortionLe [d : MetricSpace X] {l ε : ℝ}
    {γ : AddCircle l → X} : IsClosedQuasiGeodesic d ε γ ↔ HasLogDistortionLe ε γ := Iff.rfl

/-- A map `γ : AddCircle l → X` is a closed `0`-quasi-geodesic iff it is a closed global
geodesic. -/
theorem isClosedQuasiGeodesic_zero_iff {d : MetricSpace X} {l : ℝ} {γ : AddCircle l → X} :
    IsClosedQuasiGeodesic d 0 γ ↔ IsClosedGlobalGeodesic d γ :=
  @hasLogDistortionLe_zero_iff_isometry (AddCircle l) X _ d.toPseudoMetricSpace γ

/-- Every closed global geodesic in `(X, d)` is a closed `0`-quasi-geodesic in `(X, d)`. -/
theorem IsClosedGlobalGeodesic.isClosedQuasiGeodesic_zero {d : MetricSpace X} {l : ℝ}
    {γ : AddCircle l → X} (hγ : IsClosedGlobalGeodesic d γ) : IsClosedQuasiGeodesic d 0 γ :=
  isClosedQuasiGeodesic_zero_iff.mpr hγ

/-- Monotonicity of `Metric.IsClosedQuasiGeodesic` in `ε`. -/
theorem IsClosedQuasiGeodesic.mono {d : MetricSpace X} {l ε₁ ε₂ : ℝ} {γ : AddCircle l → X}
    (hγ : IsClosedQuasiGeodesic d ε₁ γ) (hε : ε₁ ≤ ε₂) : IsClosedQuasiGeodesic d ε₂ γ :=
  @HasLogDistortionLe.mono (AddCircle l) X _ d.toPseudoMetricSpace ε₁ ε₂ γ hγ hε

/-- Transfer of `IsClosedQuasiGeodesic` across `HasMetricLogDistortionLe` with bound `ε + δ`. -/
theorem IsClosedQuasiGeodesic.of_hasMetricLogDistortionLe {d₁ d₂ : MetricSpace X} {l ε δ : ℝ}
    {γ : AddCircle l → X} (hγ : IsClosedQuasiGeodesic d₁ ε γ)
    (hd : HasMetricLogDistortionLe d₁ d₂ δ) : IsClosedQuasiGeodesic d₂ (ε + δ) γ :=
  @HasLogDistortionLe.comp (AddCircle l) X _ d₁.toPseudoMetricSpace X d₂.toPseudoMetricSpace
    ε δ γ id hd hγ

end ClosedGeodesics

/-! ### Hodgson--Rivin Geodesic Convergence Theorem -/

section HodgsonRivin

private lemma exists_pos_upper_bound_of_tendsto {K : ℕ → ℝ} {L : ℝ}
    (hK : Tendsto K atTop (nhds L)) : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, K n ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hK 1 zero_lt_one
  refine ⟨max (|L| + 1) (1 + ∑ i ∈ Finset.range N, |K i|),
    lt_of_lt_of_le (by positivity : (0 : ℝ) < |L| + 1) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · have hlt : |K n - L| < 1 := by simpa only [Real.dist_eq] using hN n hn
    exact (by linarith [abs_lt.mp hlt, le_abs_self L] : K n ≤ |L| + 1).trans (le_max_left _ _)
  · push Not at hn
    have hsum : |K n| ≤ ∑ i ∈ Finset.range N, |K i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (K i)) (Finset.mem_range.mpr hn)
    exact (by linarith [le_abs_self (K n)] : K n ≤ 1 + _).trans (le_max_right _ _)

private lemma tendsto_apply_of_tendsto_continuousMap {α X : Type*} [TopologicalSpace α]
    [CompactSpace α] [PseudoMetricSpace X] {F : ℕ → C(α, X)} {f₀ : C(α, X)}
    (hF : Tendsto F atTop (nhds f₀)) (t : α) : Tendsto (fun k ↦ F k t) atTop (nhds (f₀ t)) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hF ε hε).mono fun _ hk ↦
    (ContinuousMap.dist_apply_le_dist t).trans_lt hk

private lemma exists_subseq_tendsto_continuousMap_of_lipschitz {X : Type*} [MetricSpace X]
    [CompactSpace X] (g : ℕ → C(AddCircle (1 : ℝ), X)) {M : ℝ} (hM : 0 < M)
    (hlip : ∀ n : ℕ, ∀ s t : AddCircle (1 : ℝ), dist (g n s) (g n t) ≤ M * dist s t) :
    ∃ (φ : ℕ → ℕ) (f₀ : C(AddCircle (1 : ℝ), X)),
      StrictMono φ ∧ Tendsto (fun k ↦ g (φ k)) atTop (nhds f₀) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact (AddCircle (1 : ℝ)) X
  let b : ℕ → AddCircle (1 : ℝ) →ᵇ X := fun n ↦ e (g n)
  let A : Set (AddCircle (1 : ℝ) →ᵇ X) := Set.range b
  have hEqui : Equicontinuous (fun f : A ↦ ⇑f.1) := fun t₀ ↦
    Metric.equicontinuousAt_iff_right.mpr fun ε hε ↦
      Filter.mem_of_superset (Metric.ball_mem_nhds t₀ (div_pos hε hM)) fun t ht ⟨f, ⟨n, hn⟩⟩ ↦ by
        subst hn
        calc dist (b n t₀) (b n t) = dist (g n t) (g n t₀) := dist_comm _ _
          _ ≤ M * dist t t₀ := hlip n t t₀
          _ < M * (ε / M) := mul_lt_mul_of_pos_left (Metric.mem_ball.mp ht) hM
          _ = ε := mul_div_cancel₀ ε hM.ne'
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli Set.univ isCompact_univ A (fun _ _ _ ↦ Set.mem_univ _)
      hEqui
  obtain ⟨b₀, -, φ, hφ, hconv⟩ :=
    hcomp.tendsto_subseq fun n ↦ subset_closure (Set.mem_range_self n)
  exact ⟨φ, e.symm b₀, hφ, by
    simpa only [Function.comp_def, b, IsometryEquiv.symm_apply_apply] using
      (e.symm.continuous.tendsto b₀).comp hconv⟩

private lemma exists_subseq_reparam_of_tendstoLipschitz {X : Type*} [d₀ : MetricSpace X]
    [CompactSpace X] {d : ℕ → MetricSpace X} (hd : TendstoLipschitz d d₀) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (nhds 0)) {l : ℕ → ℝ} (hl_pos : ∀ n, 0 < l n) {l₀ : ℝ}
    (hl : Tendsto l atTop (nhds l₀)) {γ : ∀ n, AddCircle (l n) → X}
    (hγ : ∀ n, IsClosedQuasiGeodesic (d n) (ε n) (γ n)) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → C(AddCircle (1 : ℝ), X)) (f₀ : C(AddCircle (1 : ℝ), X)),
      StrictMono φ ∧ (∀ k t, F k t = γ (φ k) (addCircleScale (l (φ k)) t)) ∧
        Tendsto F atTop (nhds f₀) ∧ ∀ s t, dist (f₀ s) (f₀ t) = l₀ * dist s t := by
  obtain ⟨δ, hδ, hdδ⟩ := hd
  let η : ℕ → ℝ := fun n ↦ ε n + δ n
  have hη : Tendsto η atTop (nhds 0) := by simpa only [η, add_zero] using hε.add hδ
  have hγ₀ : ∀ n, HasLogDistortionLe (η n) (γ n) := fun n ↦
    isClosedQuasiGeodesic_iff_hasLogDistortionLe.mp ((hγ n).of_hasMetricLogDistortionLe (hdδ n))
  let g : ℕ → C(AddCircle (1 : ℝ), X) := fun n ↦
    ⟨fun t ↦ γ n (addCircleScale (l n) t),
      (hγ₀ n).continuous.comp (continuous_addCircleScale (l n))⟩
  obtain ⟨M, hM, hKM⟩ := exists_pos_upper_bound_of_tendsto
    (((Real.continuous_exp.tendsto' 0 1 Real.exp_zero).comp hη).mul hl)
  have hlip : ∀ n : ℕ, ∀ s t : AddCircle (1 : ℝ), dist (g n s) (g n t) ≤ M * dist s t := by
    intro n s t
    calc dist (g n s) (g n t)
        ≤ Real.exp (η n) * dist (addCircleScale (l n) s) (addCircleScale (l n) t) :=
          (hγ₀ n).dist_le _ _
      _ = (Real.exp (η n) * l n) * dist s t := by rw [dist_addCircleScale (hl_pos n), mul_assoc]
      _ ≤ M * dist s t := mul_le_mul_of_nonneg_right (hKM n) dist_nonneg
  obtain ⟨φ, f₀, hφ, hf₀_conv⟩ := exists_subseq_tendsto_continuousMap_of_lipschitz g hM hlip
  refine ⟨φ, fun k ↦ g (φ k), f₀, hφ, fun _ _ ↦ rfl, hf₀_conv, fun s t ↦ ?_⟩
  have hdist_conv := (tendsto_apply_of_tendsto_continuousMap hf₀_conv s).dist
    (tendsto_apply_of_tendsto_continuousMap hf₀_conv t)
  have hη_sub : Tendsto (fun k ↦ η (φ k)) atTop (nhds 0) := hη.comp hφ.tendsto_atTop
  have hl_sub : Tendsto (fun k ↦ l (φ k)) atTop (nhds l₀) := hl.comp hφ.tendsto_atTop
  have hlo_conv : Tendsto (fun k ↦ Real.exp (-η (φ k)) * (l (φ k) * dist s t)) atTop
      (nhds (l₀ * dist s t)) := by
    simpa only [Function.comp_def, one_mul] using
      ((Real.continuous_exp.comp continuous_neg).tendsto' 0 1 (by simp) |>.comp hη_sub).mul
        (hl_sub.mul_const (dist s t))
  have hhi_conv : Tendsto (fun k ↦ Real.exp (η (φ k)) * (l (φ k) * dist s t)) atTop
      (nhds (l₀ * dist s t)) := by
    simpa only [Function.comp_def, one_mul] using
      (Real.continuous_exp.tendsto' 0 1 Real.exp_zero |>.comp hη_sub).mul
        (hl_sub.mul_const (dist s t))
  have hlo_k : ∀ k, Real.exp (-η (φ k)) * (l (φ k) * dist s t) ≤ dist (g (φ k) s) (g (φ k) t) :=
    fun k ↦ by rw [← dist_addCircleScale (hl_pos (φ k))]; exact (hγ₀ (φ k)).le_dist _ _
  have hhi_k : ∀ k, dist (g (φ k) s) (g (φ k) t) ≤ Real.exp (η (φ k)) * (l (φ k) * dist s t) :=
    fun k ↦ by rw [← dist_addCircleScale (hl_pos (φ k))]; exact (hγ₀ (φ k)).dist_le _ _
  exact tendsto_nhds_unique hdist_conv
    (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_conv hhi_conv hlo_k hhi_k)

/-- **Hodgson--Rivin Geodesic Convergence Theorem**: on a compact metric space `(X, d₀)`, if a
sequence of metrics `d : ℕ → MetricSpace X` converges to `d₀` in the Lipschitz sense,
`ε : ℕ → ℝ` tends to `0`, `l : ℕ → ℝ` satisfies `0 < l n` and tends to `l₀ > 0`, and each
`γ n : AddCircle (l n) → X` is a closed `ε n`-quasi-geodesic with respect to `d n`, then there
exist a strictly increasing subsequence `φ : ℕ → ℕ` and a closed global geodesic
`γ₀ : AddCircle l₀ → X` with respect to `d₀` such that the unit-circle reparameterizations
`t ↦ γ (φ k) (addCircleScale (l (φ k)) t)` converge uniformly in `C(AddCircle 1, X)` to
`t ↦ γ₀ (addCircleScale l₀ t)`. -/
theorem exists_subseq_isClosedGlobalGeodesic_of_tendstoLipschitz {X : Type*} [d₀ : MetricSpace X]
    [CompactSpace X] {d : ℕ → MetricSpace X} (hd : TendstoLipschitz d d₀) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (nhds 0)) {l : ℕ → ℝ} (hl_pos : ∀ n, 0 < l n) {l₀ : ℝ} (hl₀ : 0 < l₀)
    (hl : Tendsto l atTop (nhds l₀)) {γ : ∀ n, AddCircle (l n) → X}
    (hγ : ∀ n, IsClosedQuasiGeodesic (d n) (ε n) (γ n)) :
    ∃ (φ : ℕ → ℕ) (γ₀ : AddCircle l₀ → X) (F : ℕ → C(AddCircle (1 : ℝ), X))
      (F₀ : C(AddCircle (1 : ℝ), X)),
      StrictMono φ ∧ IsClosedGlobalGeodesic d₀ γ₀ ∧
        (∀ k t, F k t = γ (φ k) (addCircleScale (l (φ k)) t)) ∧
        (∀ t, F₀ t = γ₀ (addCircleScale l₀ t)) ∧ Tendsto F atTop (nhds F₀) := by
  obtain ⟨φ, F, f₀, hφ, hF, hf₀_conv, hf₀_dist⟩ :=
    exists_subseq_reparam_of_tendstoLipschitz hd hε hl_pos hl hγ
  let γ₀ : AddCircle l₀ → X := fun u ↦ f₀ (addCircleUnscale l₀ u)
  have hγ₀_iso : IsClosedGlobalGeodesic d₀ γ₀ := isClosedGlobalGeodesic_iff.mpr fun u v ↦
    calc dist (γ₀ u) (γ₀ v)
        = l₀ * dist (addCircleUnscale l₀ u) (addCircleUnscale l₀ v) := hf₀_dist _ _
      _ = dist (addCircleScale l₀ (addCircleUnscale l₀ u))
            (addCircleScale l₀ (addCircleUnscale l₀ v)) := (dist_addCircleScale hl₀ _ _).symm
      _ = dist u v := by
          rw [addCircleScale_addCircleUnscale hl₀.ne', addCircleScale_addCircleUnscale hl₀.ne']
  refine ⟨φ, γ₀, F, f₀, hφ, hγ₀_iso, hF, fun t ↦ ?_, hf₀_conv⟩
  simp only [γ₀, addCircleUnscale_addCircleScale hl₀.ne']

end HodgsonRivin

/-! ### Minimal Closed Global Geodesic Length and Lower Semicontinuity -/

section MinClosedGeodesicLength

/-- The set of lengths `ENNReal.ofReal l` (`0 < l`) of closed global geodesics
`γ : AddCircle l → X` with respect to `d` whose unit-circle reparameterization is continuous and
lies in the loop class `P : C(AddCircle (1 : ℝ), X) → Prop`. -/
def closedGeodesicLengths {X : Type*} [TopologicalSpace X] (d : MetricSpace X)
    (P : C(AddCircle (1 : ℝ), X) → Prop) : Set ℝ≥0∞ :=
  {L : ℝ≥0∞ | ∃ l : ℝ, 0 < l ∧ L = ENNReal.ofReal l ∧
    ∃ (γ : AddCircle l → X) (f : C(AddCircle (1 : ℝ), X)),
      IsClosedGlobalGeodesic d γ ∧ P f ∧ ∀ t, f t = γ (addCircleScale l t)}

theorem closedGeodesicLengths_def {X : Type*} [TopologicalSpace X] (d : MetricSpace X)
    (P : C(AddCircle (1 : ℝ), X) → Prop) : closedGeodesicLengths d P =
      {L : ℝ≥0∞ | ∃ l : ℝ, 0 < l ∧ L = ENNReal.ofReal l ∧
        ∃ (γ : AddCircle l → X) (f : C(AddCircle (1 : ℝ), X)),
          IsClosedGlobalGeodesic d γ ∧ P f ∧ ∀ t, f t = γ (addCircleScale l t)} := rfl

@[simp, grind =] theorem mem_closedGeodesicLengths_iff {X : Type*} [TopologicalSpace X]
    {d : MetricSpace X} {P : C(AddCircle (1 : ℝ), X) → Prop} {L : ℝ≥0∞} :
    L ∈ closedGeodesicLengths d P ↔ ∃ l : ℝ, 0 < l ∧ L = ENNReal.ofReal l ∧
      ∃ (γ : AddCircle l → X) (f : C(AddCircle (1 : ℝ), X)),
        IsClosedGlobalGeodesic d γ ∧ P f ∧ ∀ t, f t = γ (addCircleScale l t) := Iff.rfl

/-- The minimal closed global geodesic length in `ℝ≥0∞` within a loop class
`P : C(AddCircle (1 : ℝ), X) → Prop` with respect to `d` (equal to `⊤` when empty). -/
noncomputable def minClosedGeodesicLength {X : Type*} [TopologicalSpace X] (d : MetricSpace X)
    (P : C(AddCircle (1 : ℝ), X) → Prop) : ℝ≥0∞ := sInf (closedGeodesicLengths d P)

theorem minClosedGeodesicLength_def {X : Type*} [TopologicalSpace X] (d : MetricSpace X)
    (P : C(AddCircle (1 : ℝ), X) → Prop) :
    minClosedGeodesicLength d P = sInf (closedGeodesicLengths d P) := rfl

@[simp] theorem minClosedGeodesicLength_false {X : Type*} [TopologicalSpace X] (d : MetricSpace X) :
    minClosedGeodesicLength d (fun _ ↦ False) = ⊤ := by
  simp [minClosedGeodesicLength_def, closedGeodesicLengths_def]

/-- Antitonicity of `Metric.minClosedGeodesicLength` under weakening the loop predicate `P`. -/
theorem minClosedGeodesicLength_anti {X : Type*} [TopologicalSpace X] (d : MetricSpace X)
    {P₁ P₂ : C(AddCircle (1 : ℝ), X) → Prop} (hP : ∀ f, P₁ f → P₂ f) :
    minClosedGeodesicLength d P₂ ≤ minClosedGeodesicLength d P₁ := by
  refine sInf_le_sInf ?_; rintro L ⟨l, hl, rfl, γ, f, hγ, hf, hft⟩
  exact ⟨l, hl, rfl, γ, f, hγ, hP f hf, hft⟩

/-- Upper bound on `Metric.minClosedGeodesicLength` from an explicit closed global geodesic. -/
theorem minClosedGeodesicLength_le_of_isClosedGlobalGeodesic {X : Type*} [TopologicalSpace X]
    {d : MetricSpace X} {P : C(AddCircle (1 : ℝ), X) → Prop} {l : ℝ} (hl : 0 < l)
    {γ : AddCircle l → X} {f : C(AddCircle (1 : ℝ), X)} (hγ : IsClosedGlobalGeodesic d γ)
    (hf : P f) (hft : ∀ t, f t = γ (addCircleScale l t)) :
    minClosedGeodesicLength d P ≤ ENNReal.ofReal l :=
  sInf_le ⟨l, hl, rfl, γ, f, hγ, hf, hft⟩

private lemma exists_closedGlobalGeodesic_of_minLength_lt {X : Type*} [TopologicalSpace X]
    {d : MetricSpace X} {P : C(AddCircle (1 : ℝ), X) → Prop} {B : ℝ} (hB : 0 < B)
    (hlt : minClosedGeodesicLength d P < ENNReal.ofReal B) :
    ∃ l : ℝ, 0 < l ∧ minClosedGeodesicLength d P ≤ ENNReal.ofReal l ∧ l < B ∧
      ∃ (γ : AddCircle l → X) (f : C(AddCircle (1 : ℝ), X)),
        IsClosedGlobalGeodesic d γ ∧ P f ∧ ∀ t, f t = γ (addCircleScale l t) := by
  obtain ⟨Lk, hLk_mem, hLk_lt⟩ := sInf_lt_iff.mp hlt
  have hle : minClosedGeodesicLength d P ≤ Lk := sInf_le hLk_mem
  rcases hLk_mem with ⟨l, hl_pos, rfl, γ, f, hγ, hf, hft⟩
  exact ⟨l, hl_pos, hle, (ENNReal.ofReal_lt_ofReal_iff hB).mp hLk_lt, γ, f, hγ, hf, hft⟩

private lemma exists_strictMono_of_forall_frequently {Q : ℕ → ℕ → Prop}
    (hQ : ∀ k : ℕ, ∃ᶠ n in atTop, Q k n) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k : ℕ, Q k (ψ k) := by
  classical
  choose next hnext_ge hnext_Q using fun k M : ℕ ↦ Filter.frequently_atTop.mp (hQ k) M
  let ψ : ℕ → ℕ := fun k ↦ Nat.rec (next 0 0) (fun i prev ↦ next (i + 1) (prev + 1)) k
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ hnext_ge (k + 1) (ψ k + 1), fun k ↦ ?_⟩
  cases k with | zero => exact hnext_Q 0 0 | succ i => exact hnext_Q (i + 1) (ψ i + 1)

private lemma exists_closedGlobalGeodesic_of_geodesic_seq {X : Type*} [d₀ : MetricSpace X]
    [CompactSpace X] {P : C(AddCircle (1 : ℝ), X) → Prop}
    (hP : IsClosed {f : C(AddCircle (1 : ℝ), X) | P f}) {d : ℕ → MetricSpace X}
    (hd : TendstoLipschitz d d₀) {l : ℕ → ℝ} (hl_pos : ∀ k, 0 < l k) {l₀ : ℝ} (hl₀ : 0 < l₀)
    (hl : Tendsto l atTop (nhds l₀)) {γ : ∀ k, AddCircle (l k) → X}
    {f : ℕ → C(AddCircle (1 : ℝ), X)} (hγ : ∀ k, IsClosedGlobalGeodesic (d k) (γ k))
    (hf : ∀ k, P (f k)) (hft : ∀ k t, f k t = γ k (addCircleScale (l k) t)) :
    ∃ (γ₀ : AddCircle l₀ → X) (f₀ : C(AddCircle (1 : ℝ), X)),
      IsClosedGlobalGeodesic d₀ γ₀ ∧ P f₀ ∧ ∀ t, f₀ t = γ₀ (addCircleScale l₀ t) := by
  obtain ⟨φ, γ₀, F, f₀, -, hγ₀, hF, hf₀_eq, hF_conv⟩ :=
    exists_subseq_isClosedGlobalGeodesic_of_tendstoLipschitz hd tendsto_const_nhds hl_pos hl₀ hl
      fun k ↦ (hγ k).isClosedQuasiGeodesic_zero
  have hF_eq : F = fun m ↦ f (φ m) := by ext m t; rw [hF m t, hft (φ m) t]
  rw [hF_eq] at hF_conv
  exact ⟨γ₀, f₀, hγ₀, hP.mem_of_tendsto hF_conv (Eventually.of_forall fun m ↦ hf (φ m)), hf₀_eq⟩

/-- **Attainment of minimal closed global geodesic length**: on a compact metric space `(X, d₀)`,
if `{f : C(AddCircle 1, X) | P f}` is closed and `minClosedGeodesicLength d₀ P = L` with `0 < L`
and `L ≠ ⊤`, then `L` is realized by a closed global geodesic `γ₀ : AddCircle L.toReal → X` in
`P`. -/
theorem exists_isClosedGlobalGeodesic_minLength {X : Type*} [d₀ : MetricSpace X] [CompactSpace X]
    {P : C(AddCircle (1 : ℝ), X) → Prop} (hP : IsClosed {f : C(AddCircle (1 : ℝ), X) | P f})
    {L : ℝ≥0∞} (hL_pos : 0 < L) (hL_top : L ≠ ⊤) (hmin : minClosedGeodesicLength d₀ P = L) :
    ∃ (γ₀ : AddCircle L.toReal → X) (f₀ : C(AddCircle (1 : ℝ), X)),
      IsClosedGlobalGeodesic d₀ γ₀ ∧ P f₀ ∧ ∀ t, f₀ t = γ₀ (addCircleScale L.toReal t) := by
  classical
  set l₀ : ℝ := L.toReal
  have hl₀ : 0 < l₀ := ENNReal.toReal_pos hL_pos.ne' hL_top
  have hofReal_l₀ : ENNReal.ofReal l₀ = L := ENNReal.ofReal_toReal hL_top
  have hex : ∀ n : ℕ, ∃ l : ℝ, 0 < l ∧ l₀ ≤ l ∧ l ≤ l₀ + 1 / ((n : ℝ) + 1) ∧
      ∃ (γ : AddCircle l → X) (f : C(AddCircle (1 : ℝ), X)),
        IsClosedGlobalGeodesic d₀ γ ∧ P f ∧ ∀ t, f t = γ (addCircleScale l t) := fun n ↦ by
    have hstep_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : minClosedGeodesicLength d₀ P < ENNReal.ofReal (l₀ + 1 / ((n : ℝ) + 1)) := by
      rw [hmin, ENNReal.ofReal_add hl₀.le hstep_pos.le, hofReal_l₀]
      exact ENNReal.lt_add_right hL_top (ENNReal.ofReal_pos.mpr hstep_pos).ne'
    obtain ⟨l, hl_pos, hle, hl_lt, γ, f, hγ, hf, hft⟩ :=
      exists_closedGlobalGeodesic_of_minLength_lt (by positivity) hlt
    exact ⟨l, hl_pos, (ENNReal.ofReal_le_ofReal_iff hl_pos.le).mp (hofReal_l₀.symm ▸ hmin ▸ hle),
      hl_lt.le, γ, f, hγ, hf, hft⟩
  choose l hl_pos hl_lo hl_hi γ f hγ hf hft using hex
  have hl_tendsto : Tendsto l atTop (nhds l₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) hl_lo hl_hi
  exact exists_closedGlobalGeodesic_of_geodesic_seq hP (tendstoLipschitz_const d₀) hl_pos hl₀
    hl_tendsto hγ hf hft

/-- **Lower semicontinuity of minimal closed global geodesic length**: on a compact metric space
`(X, d₀)`, if `{f : C(AddCircle 1, X) | P f}` is closed, `TendstoLipschitz d d₀`, and
`0 < Filter.liminf (fun n ↦ minClosedGeodesicLength (d n) P) Filter.atTop`, then
`minClosedGeodesicLength d₀ P ≤ Filter.liminf (fun n ↦ minClosedGeodesicLength (d n) P)
Filter.atTop`. -/
theorem minClosedGeodesicLength_le_liminf_of_tendstoLipschitz {X : Type*} [d₀ : MetricSpace X]
    [CompactSpace X] {P : C(AddCircle (1 : ℝ), X) → Prop}
    (hP : IsClosed {f : C(AddCircle (1 : ℝ), X) | P f}) {d : ℕ → MetricSpace X}
    (hd : TendstoLipschitz d d₀)
    (hpos : 0 < Filter.liminf (fun n ↦ minClosedGeodesicLength (d n) P) atTop) :
    minClosedGeodesicLength d₀ P ≤
      Filter.liminf (fun n ↦ minClosedGeodesicLength (d n) P) atTop := by
  classical
  set u : ℕ → ℝ≥0∞ := fun n ↦ minClosedGeodesicLength (d n) P
  set L : ℝ≥0∞ := Filter.liminf u atTop
  rcases eq_or_ne L ⊤ with htop | hL_top
  · exact htop ▸ le_top
  · set l₀ : ℝ := L.toReal
    have hl₀ : 0 < l₀ := ENNReal.toReal_pos hpos.ne' hL_top
    have hofReal_l₀ : ENNReal.ofReal l₀ = L := ENNReal.ofReal_toReal hL_top
    let δ : ℕ → ℝ := fun k ↦ min (l₀ / 2) (1 / ((k : ℝ) + 1))
    have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ lt_min (half_pos hl₀) (by positivity)
    have hQ : ∀ k : ℕ, ∃ᶠ n in atTop,
        ENNReal.ofReal (l₀ - δ k) < u n ∧ u n < ENNReal.ofReal (l₀ + δ k) := fun k ↦ by
      have hlo_lt : ENNReal.ofReal (l₀ - δ k) < L :=
        hofReal_l₀ ▸ (ENNReal.ofReal_lt_ofReal_iff hl₀).mpr (by linarith [hδ_pos k])
      have hhi_gt : L < ENNReal.ofReal (l₀ + δ k) :=
        hofReal_l₀ ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith [hδ_pos k])).mpr
          (by linarith [hδ_pos k])
      exact (Filter.frequently_lt_of_liminf_lt (h := hhi_gt)).and_eventually
        (Filter.eventually_lt_of_lt_liminf hlo_lt) |>.mono fun _ hn ↦ ⟨hn.2, hn.1⟩
    obtain ⟨ψ, hψ, hψ_bounds⟩ := exists_strictMono_of_forall_frequently hQ
    have hex : ∀ k : ℕ, ∃ l : ℝ, 0 < l ∧ l₀ - δ k < l ∧ l < l₀ + δ k ∧
        ∃ (γ : AddCircle l → X) (f : C(AddCircle (1 : ℝ), X)),
          IsClosedGlobalGeodesic (d (ψ k)) γ ∧ P f ∧ ∀ t, f t = γ (addCircleScale l t) := fun k ↦ by
      obtain ⟨hlo_k, hhi_k⟩ := hψ_bounds k
      obtain ⟨l, hl_pos, hu_le, hl_hi, γ, f, hγ, hf, hft⟩ :=
        exists_closedGlobalGeodesic_of_minLength_lt (by linarith [hδ_pos k]) hhi_k
      exact ⟨l, hl_pos, (ENNReal.ofReal_lt_ofReal_iff hl_pos).mp (hlo_k.trans_le hu_le), hl_hi,
        γ, f, hγ, hf, hft⟩
    choose l hl_pos hl_lo hl_hi γ f hγ hf hft using hex
    have hδ_tendsto : Tendsto δ atTop (nhds 0) :=
      squeeze_zero (fun k ↦ (hδ_pos k).le) (fun _ ↦ min_le_right _ _)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hl_tendsto : Tendsto l atTop (nhds l₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using tendsto_const_nhds.sub hδ_tendsto)
        (by simpa only [add_zero] using tendsto_const_nhds.add hδ_tendsto)
        (fun k ↦ (hl_lo k).le) (fun k ↦ (hl_hi k).le)
    obtain ⟨γ₀, f₀, hγ₀, hf₀, hf₀_eq⟩ :=
      exists_closedGlobalGeodesic_of_geodesic_seq hP (hd.comp_subseq hψ) hl_pos hl₀ hl_tendsto
        hγ hf hft
    exact hofReal_l₀ ▸ minClosedGeodesicLength_le_of_isClosedGlobalGeodesic hl₀ hγ₀ hf₀ hf₀_eq

/-- If a closed loop class `P` on a compact metric space `(X, d₀)` contains no constant loops, then
along any Lipschitz-convergent sequence `TendstoLipschitz d d₀`, the lower limit of
`minClosedGeodesicLength (d n) P` is strictly positive. -/
theorem pos_liminf_minClosedGeodesicLength_of_not_const {X : Type*} [d₀ : MetricSpace X]
    [CompactSpace X] {P : C(AddCircle (1 : ℝ), X) → Prop}
    (hP : IsClosed {f : C(AddCircle (1 : ℝ), X) | P f})
    (hP_const : ∀ x : X, ¬ P (ContinuousMap.const (AddCircle (1 : ℝ)) x))
    {d : ℕ → MetricSpace X} (hd : TendstoLipschitz d d₀) :
    0 < Filter.liminf (fun n ↦ minClosedGeodesicLength (d n) P) atTop := by
  classical
  by_contra! hle
  have hlim0 : Filter.liminf (fun n ↦ minClosedGeodesicLength (d n) P) atTop = 0 :=
    le_bot_iff.mp hle
  have hQ : ∀ k : ℕ, ∃ᶠ n in atTop,
      minClosedGeodesicLength (d n) P < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k ↦
    Filter.frequently_lt_of_liminf_lt
      (h := hlim0 ▸ ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
  obtain ⟨ψ, hψ, hψ_lt⟩ := exists_strictMono_of_forall_frequently hQ
  have hex : ∀ k : ℕ, ∃ l : ℝ, 0 < l ∧ l < 1 / ((k : ℝ) + 1) ∧
      ∃ (γ : AddCircle l → X) (f : C(AddCircle (1 : ℝ), X)),
        IsClosedGlobalGeodesic (d (ψ k)) γ ∧ P f ∧ ∀ t, f t = γ (addCircleScale l t) := fun k ↦ by
    obtain ⟨l, hl_pos, -, hl_hi, γ, f, hγ, hf, hft⟩ :=
      exists_closedGlobalGeodesic_of_minLength_lt (by positivity) (hψ_lt k)
    exact ⟨l, hl_pos, hl_hi, γ, f, hγ, hf, hft⟩
  choose l hl_pos hl_hi γ f hγ hf hft using hex
  have hl_tendsto : Tendsto l atTop (nhds 0) :=
    squeeze_zero (fun k ↦ (hl_pos k).le) (fun k ↦ (hl_hi k).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨φ, F, f₀, -, hF, hf₀_conv, hf₀_dist⟩ :=
    exists_subseq_reparam_of_tendstoLipschitz (hd.comp_subseq hψ) tendsto_const_nhds hl_pos
      hl_tendsto fun k ↦ (hγ k).isClosedQuasiGeodesic_zero
  have hF_eq : F = fun m ↦ f (φ m) := by ext m t; rw [hF m t, hft (φ m) t]
  rw [hF_eq] at hf₀_conv
  have hf₀_P : P f₀ := hP.mem_of_tendsto hf₀_conv (Eventually.of_forall fun m ↦ hf (φ m))
  have hf₀_const : f₀ = ContinuousMap.const (AddCircle (1 : ℝ)) (f₀ 0) := by
    ext t; exact dist_eq_zero.mp (by simpa using hf₀_dist t 0)
  exact hP_const (f₀ 0) (hf₀_const ▸ hf₀_P)

/-- Sequential openness of `{d | L < minClosedGeodesicLength d P}` along Lipschitz-convergent
sequences with positive lower limit of minimal closed geodesic lengths. -/
theorem eventually_lt_minClosedGeodesicLength_of_pos_liminf {X : Type*} [d₀ : MetricSpace X]
    [CompactSpace X] {P : C(AddCircle (1 : ℝ), X) → Prop}
    (hP : IsClosed {f : C(AddCircle (1 : ℝ), X) | P f}) {d : ℕ → MetricSpace X}
    (hd : TendstoLipschitz d d₀)
    (hpos : 0 < Filter.liminf (fun n ↦ minClosedGeodesicLength (d n) P) atTop) {L : ℝ≥0∞}
    (hL : L < minClosedGeodesicLength d₀ P) :
    ∀ᶠ n in atTop, L < minClosedGeodesicLength (d n) P :=
  Filter.eventually_lt_of_lt_liminf
    (hL.trans_le (minClosedGeodesicLength_le_liminf_of_tendstoLipschitz hP hd hpos))

/-- **Sequential openness of `{d | L < minClosedGeodesicLength d P}`** along Lipschitz-convergent
sequences for any closed loop class `P` containing no constant loops. -/
theorem eventually_lt_minClosedGeodesicLength_of_tendstoLipschitz {X : Type*} [d₀ : MetricSpace X]
    [CompactSpace X] {P : C(AddCircle (1 : ℝ), X) → Prop}
    (hP : IsClosed {f : C(AddCircle (1 : ℝ), X) | P f})
    (hP_const : ∀ x : X, ¬ P (ContinuousMap.const (AddCircle (1 : ℝ)) x))
    {d : ℕ → MetricSpace X} (hd : TendstoLipschitz d d₀) {L : ℝ≥0∞}
    (hL : L < minClosedGeodesicLength d₀ P) :
    ∀ᶠ n in atTop, L < minClosedGeodesicLength (d n) P :=
  eventually_lt_minClosedGeodesicLength_of_pos_liminf hP hd
    (pos_liminf_minClosedGeodesicLength_of_not_const hP hP_const hd) hL

end MinClosedGeodesicLength

/-! ### Explicit Positive, Sharp, and Negative Witnesses -/

section Witnesses

/-- Positive witness: `x ↦ 2 * x` on `ℝ` has logarithmic distortion at most `Real.log 2`. -/
theorem hasLogDistortionLe_log_two_mul_two_real :
    HasLogDistortionLe (Real.log 2) (fun x : ℝ ↦ 2 * x) := fun x y ↦ by
  have hdist : dist (2 * x) (2 * y) = 2 * dist x y := by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; norm_num
  rw [hdist, Real.exp_neg, Real.exp_log two_pos]
  exact ⟨mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg, le_rfl⟩

/-- Sharpness witness: `x ↦ 2 * x` on `ℝ` does not have logarithmic distortion `ε < Real.log 2`. -/
theorem not_hasLogDistortionLe_mul_two_real_of_lt_log_two {ε : ℝ} (hε : ε < Real.log 2) :
    ¬ HasLogDistortionLe ε (fun x : ℝ ↦ 2 * x) := fun hf ↦ by
  have hhi := (hf 1 0).2
  have hd10 : dist (1 : ℝ) 0 = 1 := by simp
  have hd20 : dist (2 * (1 : ℝ)) (2 * 0) = 2 := by norm_num [Real.dist_eq]
  rw [hd10, hd20, mul_one] at hhi
  linarith [(Real.exp_lt_exp.mpr hε).trans_eq (Real.exp_log two_pos)]

/-- Negative witness: `x ↦ x ^ 2` on `ℝ` has no finite logarithmic distortion `ε : ℝ`. -/
theorem not_hasLogDistortionLe_sq_real (ε : ℝ) :
    ¬ HasLogDistortionLe ε (fun x : ℝ ↦ x ^ 2) := fun hf ↦ by
  have h1 : (-1 : ℝ) = 1 := hf.injective (by norm_num : ((-1 : ℝ) ^ 2) = ((1 : ℝ) ^ 2))
  norm_num at h1

/-- On `AddCircle (2 * Real.pi)`, the identity map is a closed global geodesic. -/
theorem isClosedGlobalGeodesic_id_two_pi :
    IsClosedGlobalGeodesic (inferInstance : MetricSpace (AddCircle (2 * Real.pi)))
      (id : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  isClosedGlobalGeodesic_iff_isometry.mpr isometry_id

/-- On any metric space `(X, d₀)`, `(1 + 1 / (n + 1)) • d₀` converges to `d₀` in the Lipschitz
sense. -/
theorem tendstoLipschitz_scaleMetricSpace_inv_succ {X : Type*} (d₀ : MetricSpace X) :
    TendstoLipschitz
      (fun n : ℕ ↦ scaleMetricSpace d₀ (1 + 1 / ((n : ℝ) + 1)) (by positivity)) d₀ := by
  refine ⟨fun n : ℕ ↦ |Real.log (1 + 1 / ((n : ℝ) + 1))|, ?_, fun n ↦
    hasMetricLogDistortionLe_scaleMetricSpace d₀ _ _⟩
  have hc : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (nhds 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (1 + 1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hc
  exact (continuous_abs.tendsto' 0 0 abs_zero).comp hlog

/-- On `AddCircle (2 * Real.pi)`, the minimal closed global geodesic length for continuous loops
mapping `0` to `0` and `1/2` to `π` is `ENNReal.ofReal (2 * Real.pi)`. -/
theorem minClosedGeodesicLength_antipodal_two_pi :
    minClosedGeodesicLength (inferInstance : MetricSpace (AddCircle (2 * Real.pi)))
      (fun f : C(AddCircle (1 : ℝ), AddCircle (2 * Real.pi)) ↦
        f 0 = 0 ∧ f ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = (Real.pi : AddCircle (2 * Real.pi))) =
      ENNReal.ofReal (2 * Real.pi) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  apply le_antisymm
  · let f₀ : C(AddCircle (1 : ℝ), AddCircle (2 * Real.pi)) :=
      ⟨addCircleScale (2 * Real.pi), continuous_addCircleScale (2 * Real.pi)⟩
    have hf₀ : f₀ 0 = 0 ∧
        f₀ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = (Real.pi : AddCircle (2 * Real.pi)) := by
      refine ⟨addCircleScale_zero (2 * Real.pi), ?_⟩
      change addCircleScale (2 * Real.pi) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = _
      rw [addCircleScale_coe]; congr 1; ring
    exact minClosedGeodesicLength_le_of_isClosedGlobalGeodesic h2pi_pos
      isClosedGlobalGeodesic_id_two_pi hf₀ (fun _ ↦ rfl)
  · refine le_sInf fun L ⟨l, hl_pos, hL, γ, f, hγ, ⟨hf0, hfhalf⟩, hft⟩ ↦ ?_
    have hhalf_dist (p : ℝ) (hp : 0 < p) : dist ((p / 2 : ℝ) : AddCircle p) 0 = p / 2 := by
      rw [dist_zero_right, AddCircle.norm_half_period_eq, abs_of_pos hp]
    have hd_target : dist ((Real.pi : AddCircle (2 * Real.pi))) 0 = Real.pi := by
      simpa only [mul_div_cancel_left₀ Real.pi two_ne_zero] using hhalf_dist (2 * Real.pi) h2pi_pos
    have hcalc : Real.pi = l * (1 / 2) :=
      calc Real.pi = dist (f ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) (f 0) := by
            rw [hfhalf, hf0, hd_target]
        _ = dist (γ (addCircleScale l ((1 / 2 : ℝ) : AddCircle (1 : ℝ))))
              (γ (addCircleScale l 0)) := by rw [hft, hft]
        _ = dist (addCircleScale l ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) (addCircleScale l 0) :=
            isClosedGlobalGeodesic_iff.mp hγ _ _
        _ = l * (1 / 2) := by rw [dist_addCircleScale hl_pos, hhalf_dist 1 zero_lt_one]
    rw [hL, show l = 2 * Real.pi by linarith]

end Witnesses

end Metric
