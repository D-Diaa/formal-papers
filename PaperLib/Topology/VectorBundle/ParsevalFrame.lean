module

public import PaperLib.AlgebraicTopology.Duality.ZeroSection
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Topology.Dimension.CoveringDimension
public import PaperLib.Topology.Grassmannian.EqualNorm
public import PaperLib.Topology.Grassmannian.OrientedFlag
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Basic
public import TauCeti.Topology.VectorBundle.Complement
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.MetricChange.Between

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.LocalDimension
import PaperLib.Topology.Dimension.SphereExtension
import PaperLib.Topology.Dimension.TotallyNormal
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Orientation
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.VectorBundle.HomotopyInvariance
import TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv
import TauCeti.Topology.VectorBundle.TrivialEmbedding

/-!
# Parseval Frame Fields, Classifying Maps, Shortening, and Existence

Continuous finite frame fields, Parseval frame fields, equal-norm Parseval frame fields, and
shortenings on real Riemannian vector bundles `E → B`, classifying maps into
`finiteOrientedGrassmannian`, the shortening classifying-map equivalence, unit-complement-section
shortening, unconditional existence for `n ≥ d + k` over compact `k`-dimensional bases, and
`[Nontrivial]` witnesses over `Circle`.

## Main declarations

* `Bundle.IsFrameField`, `Bundle.IsParsevalFrameField`, `Bundle.IsEqualNormParsevalFrameField`,
  `Bundle.IsShortenableParsevalFrameField`
* `Bundle.parsevalAnalysisCLM`, `Bundle.parsevalComplementProjection`,
  `Bundle.parsevalClassifyingMap`, `Bundle.parsevalPullbackEquiv`,
  `Bundle.tautologicalParsevalFrame`,
  `Bundle.parsevalClassifyingMap_mem_orientedEqualNormLocus_iff`,
  `Bundle.exists_equalNormParsevalFrameField_of_homotopic`
* `Bundle.isShortenableParsevalFrameField_iff_exists_homotopic_ambientStabilization`
* `Bundle.isShortenableParsevalFrameField_of_hasNowhereVanishingSection`,
  `Topology.hasCoveringDimLE_of_chartedSpace`, `Bundle.exists_parsevalFrameField_of_le`
-/

@[expose] public section

noncomputable section

open Bundle Filter InnerProductSpace Module Metric Set Topology
open scoped Bundle InnerProductSpace
universe w

/-! ### 1. Frame fields, Parseval frame fields, equal-norm frames, and shortenings -/

namespace Bundle
section FrameFields
variable {B : Type*} [TopologicalSpace B] (F : Type*) {E : B → Type*} [TopologicalSpace (TotalSpace
  F E)] [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]

/-- `σ` is a **frame field** on `E` if each section is continuous and `{σ i b}` is a frame. -/
def IsFrameField {n : ℕ} (σ : Fin n → ∀ b, E b) : Prop := (∀ i, Continuous fun b ↦ TotalSpace.mk' F
  b (σ i b)) ∧ ∀ b, FiniteFrame.IsFrame ℝ (σ · b)

theorem isFrameField_def {n : ℕ} (σ : Fin n → ∀ b, E b) : IsFrameField F σ = ((∀ i, Continuous fun
  b ↦ TotalSpace.mk' F b (σ i b)) ∧
      ∀ b, FiniteFrame.IsFrame ℝ (σ · b)) := rfl

@[simp, grind =] theorem isFrameField_iff {n : ℕ} {σ : Fin n → ∀ b, E b} : IsFrameField F σ ↔ (∀ i,
  Continuous fun b ↦ TotalSpace.mk' F b (σ i b)) ∧
      ∀ b, FiniteFrame.IsFrame ℝ (σ · b) := Iff.rfl

/-- `σ` is a **Parseval frame field** on `E` if continuous and fiberwise Parseval. -/
def IsParsevalFrameField {n : ℕ} (σ : Fin n → ∀ b, E b) : Prop := (∀ i, Continuous fun b ↦
  TotalSpace.mk' F b (σ i b)) ∧ ∀ b, FiniteFrame.IsParseval ℝ (σ · b)

theorem isParsevalFrameField_def {n : ℕ} (σ : Fin n → ∀ b, E b) : IsParsevalFrameField F σ = ((∀ i,
  Continuous fun b ↦ TotalSpace.mk' F b (σ i b)) ∧
      ∀ b, FiniteFrame.IsParseval ℝ (σ · b)) := rfl

@[simp, grind =] theorem isParsevalFrameField_iff {n : ℕ} {σ : Fin n → ∀ b, E b} :
  IsParsevalFrameField F σ ↔ (∀ i, Continuous fun b ↦ TotalSpace.mk' F b (σ i b)) ∧
      ∀ b, FiniteFrame.IsParseval ℝ (σ · b) := Iff.rfl

variable {F} in
/-- Every Parseval frame field is a frame field. -/
theorem IsParsevalFrameField.isFrameField {n : ℕ} {σ : Fin n → ∀ b, E b}
    (h : IsParsevalFrameField F σ) : IsFrameField F σ := ⟨h.1, fun b ↦ (h.2 b).isFrame⟩

/-- A Parseval frame field `σ` is **equal-norm** if all `σ i b` share a norm in each fiber. -/
def IsEqualNormParsevalFrameField {n : ℕ} (σ : Fin n → ∀ b, E b) : Prop := IsParsevalFrameField F σ
  ∧ ∀ b (i j : Fin n), ‖σ i b‖ = ‖σ j b‖

theorem isEqualNormParsevalFrameField_def {n : ℕ} (σ : Fin n → ∀ b, E b) :
  IsEqualNormParsevalFrameField F σ =
      (IsParsevalFrameField F σ ∧ ∀ b (i j : Fin n), ‖σ i b‖ = ‖σ j b‖) := rfl

@[simp, grind =] theorem isEqualNormParsevalFrameField_iff {n : ℕ} {σ : Fin n → ∀ b, E b} :
  IsEqualNormParsevalFrameField F σ ↔
      IsParsevalFrameField F σ ∧ ∀ b (i j : Fin n), ‖σ i b‖ = ‖σ j b‖ := Iff.rfl

variable {F} in
/-- Every equal-norm Parseval frame field is a Parseval frame field. -/
theorem IsEqualNormParsevalFrameField.isParsevalFrameField {n : ℕ} {σ : Fin n → ∀ b, E b}
    (h : IsEqualNormParsevalFrameField F σ) : IsParsevalFrameField F σ := h.1

variable {F} in
/-- Every equal-norm Parseval frame field is a frame field. -/
theorem IsEqualNormParsevalFrameField.isFrameField {n : ℕ} {σ : Fin n → ∀ b, E b}
    (h : IsEqualNormParsevalFrameField F σ) : IsFrameField F σ := h.1.isFrameField

/-- `σ` of size `n + 1` is **shortenable** if an `I`-homotopy of Parseval frames kills `σ n`. -/
def IsShortenableParsevalFrameField {n : ℕ} (σ : Fin (n + 1) → ∀ b, E b) : Prop := ∃ σt : Fin (n +
  1) → ∀ p : B × unitInterval, E p.1, (∀ i, Continuous fun p : B × unitInterval ↦ TotalSpace.mk' F
  p.1 (σt i p)) ∧ (∀ p : B × unitInterval, FiniteFrame.IsParseval ℝ (σt · p)) ∧ (∀ i b, σt i (b, 0)
  = σ i b) ∧ (∀ b, σt (Fin.last n) (b, 1) = 0)

theorem isShortenableParsevalFrameField_def {n : ℕ} (σ : Fin (n + 1) → ∀ b, E b) :
  IsShortenableParsevalFrameField F σ = (∃ σt : Fin (n + 1) → ∀ p : B × unitInterval, E p.1, (∀ i,
  Continuous fun p : B × unitInterval ↦ TotalSpace.mk' F p.1 (σt i p)) ∧ (∀ p : B × unitInterval,
  FiniteFrame.IsParseval ℝ (σt · p)) ∧
      (∀ i b, σt i (b, 0) = σ i b) ∧ (∀ b, σt (Fin.last n) (b, 1) = 0)) := rfl

@[simp, grind =] theorem isShortenableParsevalFrameField_iff {n : ℕ}
    {σ : Fin (n + 1) → ∀ b, E b} : IsShortenableParsevalFrameField F σ ↔ ∃ σt : Fin (n + 1) → ∀ p :
      B × unitInterval, E p.1, (∀ i, Continuous fun p : B × unitInterval ↦ TotalSpace.mk' F p.1 (σt
      i p)) ∧ (∀ p : B × unitInterval, FiniteFrame.IsParseval ℝ (σt · p)) ∧
        (∀ i b, σt i (b, 0) = σ i b) ∧ (∀ b, σt (Fin.last n) (b, 1) = 0) := Iff.rfl

variable {F} in
/-- Dropping the vanishing last section at `t = 1` gives a Parseval frame field of size `n`. -/
theorem IsShortenableParsevalFrameField.exists_parsevalFrameField_pred {n : ℕ}
    {σ : Fin (n + 1) → ∀ b, E b} (hσ : IsShortenableParsevalFrameField F σ) :
    ∃ τ : Fin n → ∀ b, E b, IsParsevalFrameField F τ := by
  obtain ⟨σt, hcont, hp, _, hlast⟩ := hσ
  refine ⟨fun i b ↦ σt i.castSucc (b, 1), fun i ↦ (hcont i.castSucc).comp (continuous_id.prodMk
    continuous_const), fun b v ↦ ?_⟩
  simpa [Fin.sum_univ_castSucc, hlast b] using (FiniteFrame.isParseval_iff.mp (hp (b, 1))) v

variable {F} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]

/-- In positive rank, every section of a nonempty equal-norm Parseval frame field is nonzero. -/
theorem IsEqualNormParsevalFrameField.apply_ne_zero {n : ℕ}
    {σ : Fin n → ∀ b, E b} (hσ : IsEqualNormParsevalFrameField F σ)
    (hpos : 0 < Module.finrank ℝ F) (i : Fin n) (b : B) : σ i b ≠ 0 := by
  have : Nontrivial (E b) := Module.nontrivial_of_finrank_pos
    (by rwa [(VectorBundle.continuousLinearEquivAt ℝ F E b).finrank_eq])
  obtain ⟨v, hv⟩ := exists_ne (0 : E b); intro hzero
  have hnz (j : Fin n) : σ j b = 0 := norm_eq_zero.mp (by rw [hσ.2 b j i, hzero, norm_zero])
  have hp := (FiniteFrame.isParseval_iff.mp (hσ.1.2 b)) v
  simp only [hnz, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at hp
  exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp hp.symm))

/-- In positive rank, an equal-norm Parseval frame field yields a nowhere-vanishing section. -/
theorem IsEqualNormParsevalFrameField.hasNowhereVanishingSection {n : ℕ} [NeZero n]
    {σ : Fin n → ∀ b, E b} (hσ : IsEqualNormParsevalFrameField F σ)
    (hpos : 0 < Module.finrank ℝ F) : HasNowhereVanishingSection F E :=
  ⟨σ 0, hσ.1.1 0, hσ.apply_ne_zero hpos 0⟩
end FrameFields

/-- An oriented positive-rank bundle with a nonempty equal-norm Parseval frame field has
`eulerClass = 0`. -/
theorem IsEqualNormParsevalFrameField.eulerClass_eq_zero {B : Type w} [TopologicalSpace B]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type w}
    [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {m n : ℕ} [NeZero n] (o : TauCeti.VectorBundleOrientation F E (Fin (m + 1)))
    (hF : Module.finrank ℝ F = m + 1) {σ : Fin n → ∀ b, E b}
    (hσ : IsEqualNormParsevalFrameField F σ) : o.eulerClass hF = 0 :=
  have := FiniteDimensional.of_finrank_eq_succ hF
  TauCeti.VectorBundleOrientation.eulerClass_eq_zero_of_hasNowhereVanishingSection o hF
    (hσ.hasNowhereVanishingSection (by rw [hF]; positivity))
/-! ### 2. Analysis embedding, complementary bundle, and classifying maps -/

section AnalysisClassifying
open TauCeti
open finiteOrientedGrassmannian (Tautological TautologicalOrthogonal orientedEqualNormLocus
  ambientStabilization continuous_ambientStabilization isClosedEmbedding_ambientStabilization
  mem_range_ambientStabilization_iff orientedFrameSpan proj_orientedFrameSpan
  continuous_orientedFrameSpan isEmbedding_totalSpace_tautological
  isEmbedding_totalSpace_tautologicalOrthogonal)

section AnalysisEmbedding
section Fiberwise
variable {B : Type*} {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E
  b)]

/-- The fiberwise continuous linear analysis map `v ↦ (⟪σ i b, v⟫_ℝ)_i` associated to `σ`. -/
def parsevalAnalysisCLM {n : ℕ} (σ : Fin n → ∀ b, E b) (b : B) : E b →L[ℝ] EuclideanSpace ℝ (Fin n)
  := (TauCeti.analysisMap ℝ (σ · b)).mkContinuous (√(∑ i, ‖σ i b‖ ^ 2)) fun v ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), TauCeti.norm_analysisMap_sq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, ← mul_pow, ← sq_abs ⟪σ i b, v⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (σ i b) v) 2

@[simp, grind =] theorem parsevalAnalysisCLM_apply {n : ℕ} (σ : Fin n → ∀ b, E b) (b : B) (v : E b)
  (i : Fin n) : parsevalAnalysisCLM σ b v i = ⟪σ i b, v⟫_ℝ :=
  TauCeti.analysisMap_apply (𝕜 := ℝ) (σ · b) v i

variable {F : Type*} [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)]

/-- For a Parseval frame field `σ`, the fiberwise analysis map is an isometry. -/
theorem norm_parsevalAnalysisCLM {n : ℕ} {σ : Fin n → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField F
  σ) (b : B) (v : E b) :
    ‖parsevalAnalysisCLM σ b v‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  change ‖TauCeti.analysisMap ℝ (σ · b) v‖ ^ 2 = ‖v‖ ^ 2
  rw [TauCeti.norm_analysisMap_sq]; exact (FiniteFrame.isParseval_iff.mp (hσ.2 b)) v

/-- For a Parseval frame field `σ`, the fiberwise analysis map preserves inner products. -/
theorem inner_parsevalAnalysisCLM {n : ℕ} {σ : Fin n → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField
  F σ) (b : B) (v w : E b) :
    ⟪parsevalAnalysisCLM σ b v, parsevalAnalysisCLM σ b w⟫_ℝ = ⟪v, w⟫_ℝ := by
  have h := congrArg (· ^ 2) (norm_parsevalAnalysisCLM hσ b (v + w))
  simp only [map_add, norm_add_sq_real, norm_parsevalAnalysisCLM hσ b] at h; linarith

/-- For a Parseval frame field `σ`, the fiberwise analysis map is injective on every fiber. -/
theorem injective_parsevalAnalysisCLM {n : ℕ} {σ : Fin n → ∀ b, E b} (hσ :
  Bundle.IsParsevalFrameField F σ) (b : B) :
    Function.Injective (parsevalAnalysisCLM σ b) := (injective_iff_map_eq_zero _).2 fun v hv ↦
  norm_eq_zero.mp (by rw [← norm_parsevalAnalysisCLM hσ b v, hv, norm_zero])
end Fiberwise

variable {B : Type*} [TopologicalSpace B] {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b,
  InnerProductSpace ℝ (E b)]

/-- The orthogonal complement projection on `B × EuclideanSpace ℝ (Fin n)` associated to `σ`. -/
def parsevalComplementProjection (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F
  E] {n : ℕ} (σ : Fin n → ∀ b, E b) (b : B) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin
  n) :=
  bundleComplementProjection (F := F) (parsevalAnalysisCLM σ) b

theorem parsevalComplementProjection_def (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F
  E] {n : ℕ} (σ : Fin n → ∀ b, E b) (b : B) : parsevalComplementProjection F σ b =
      bundleComplementProjection (F := F) (parsevalAnalysisCLM σ) b := rfl

section ContinuousBundle
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Continuity of the fiberwise analysis operator on `TotalSpace F E`. -/
theorem continuous_parsevalAnalysisCLM [IsContinuousRiemannianBundle F E] {n : ℕ}
    {σ : Fin n → ∀ b, E b} (hσ : ∀ i, Continuous fun b ↦ TotalSpace.mk' F b (σ i b)) :
    Continuous fun p : TotalSpace F E ↦ parsevalAnalysisCLM σ p.proj p.2 :=
  ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ ((hσ i).comp
    (FiberBundle.continuous_proj F E)).inner_bundle (continuous_id.congr fun p ↦ (TotalSpace.eta
    p).symm)).congr fun p ↦ by
    ext i; exact (parsevalAnalysisCLM_apply σ p.proj p.2 i).symm

variable [FiniteDimensional ℝ F] [IsContinuousRiemannianBundle F E]

/-- The orthogonal complement projection of a Parseval frame field varies continuously with `b`. -/
theorem continuous_parsevalComplementProjection {n : ℕ} {σ : Fin n → ∀ b, E b} (hσ :
  Bundle.IsParsevalFrameField F σ) : Continuous (parsevalComplementProjection F σ) :=
  continuous_bundleComplementProjection (F := F) (parsevalAnalysisCLM σ)
    (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)

/-- For a Parseval frame field `σ`, `E ⊕ E_σ^⊥` is homeomorphic to `B × ℝ^n`. -/
def parsevalComplementHomeomorph {n : ℕ} {σ : Fin n → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField F
  σ) :
    let _ := bundleComplementFiberBundle (F := F) (parsevalAnalysisCLM σ)
      (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
    let _ := bundleComplementVectorBundle (F := F) (parsevalAnalysisCLM σ)
      (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
    TotalSpace (F × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ))
      (E ×ᵇ fun b ↦ (parsevalComplementProjection F σ b).range) ≃ₜ B × EuclideanSpace ℝ (Fin n) :=
  bundleComplementHomeomorph (F := F) (parsevalAnalysisCLM σ) (continuous_parsevalAnalysisCLM hσ.1)
    (injective_parsevalAnalysisCLM hσ)

theorem parsevalComplementHomeomorph_apply {n : ℕ} {σ : Fin n → ∀ b, E b} (hσ :
  Bundle.IsParsevalFrameField F σ) :
    let _ := bundleComplementFiberBundle (F := F) (parsevalAnalysisCLM σ)
      (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
    let _ := bundleComplementVectorBundle (F := F) (parsevalAnalysisCLM σ)
      (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
    ∀ p : TotalSpace (F × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) →
      ℝ)) (E ×ᵇ fun b ↦ (parsevalComplementProjection F σ b).range), parsevalComplementHomeomorph
      hσ p = (p.proj, parsevalAnalysisCLM σ p.proj p.2.1 + p.2.2) :=
  bundleComplementHomeomorph_apply (F := F) (parsevalAnalysisCLM σ) (continuous_parsevalAnalysisCLM
    hσ.1) (injective_parsevalAnalysisCLM hσ)
end ContinuousBundle
end AnalysisEmbedding

section ClassifyingMap
section BasisFrames
variable {B : Type*} {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E
  b)]

/-- Full-rank `d`-frame in `ℝ^n` obtained by applying an injective map `j` to a basis of `E b`. -/
def injectiveBasisFrame {d : ℕ+} {n : ℕ} {b : B} (j : E b →L[ℝ] EuclideanSpace ℝ (Fin n)) (hinj :
  Function.Injective j) (γ : Module.Basis (Fin d) ℝ (E b)) : finiteFullRankFrame ℝ d n := ⟨fun i ↦
  WithLp.ofLp (j (γ i)), (γ.linearIndependent.map' j.toLinearMap (LinearMap.ker_eq_bot.mpr
  hinj)).map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap (WithLp.linearEquiv 2 ℝ (Fin n →
  ℝ)).ker⟩

private theorem toEuclidean_frameSpan_injectiveBasisFrame {d : ℕ+} {n : ℕ} {b : B} (j : E b →L[ℝ]
  EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective j) (γ : Module.Basis (Fin d) ℝ (E b)) :
    (finiteGrassmannian.frameSpan (injectiveBasisFrame j hinj γ)).toEuclidean = j.range := by
  rw [finiteGrassmannian.toEuclidean_frameSpan]
  change Submodule.span ℝ (Set.range (j.toLinearMap ∘ γ)) = j.toLinearMap.range
  rw [Set.range_comp, ← Submodule.map_span, γ.span_eq, Submodule.map_top]

private theorem orientedFrameSpan_injectiveBasisFrame_eq {d : ℕ+} {n : ℕ} {b : B} (j : E b →L[ℝ]
  EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective j)
    {o_b : Orientation ℝ (E b) (Fin d)} {γ₁ γ₂ : Module.Basis (Fin d) ℝ (E b)}
    (hγ₁ : γ₁.orientation = o_b) (hγ₂ : γ₂.orientation = o_b) :
    orientedFrameSpan (injectiveBasisFrame j hinj γ₁) =
      orientedFrameSpan (injectiveBasisFrame j hinj γ₂) := by
  have hspan : finiteGrassmannian.frameSpan (injectiveBasisFrame j hinj γ₁) =
    finiteGrassmannian.frameSpan (injectiveBasisFrame j hinj γ₂) :=
    finiteGrassmannian.toEuclidean_injective <| by
      rw [toEuclidean_frameSpan_injectiveBasisFrame, toEuclidean_frameSpan_injectiveBasisFrame]
  rw [finiteOrientedGrassmannian.orientedFrameSpan_eq_mk _ rfl,
    finiteOrientedGrassmannian.orientedFrameSpan_eq_mk _ hspan.symm,
    VectorBundleOrientationCover.mk_eq_mk_iff]
  let A₁ : E b ≃ₗ[ℝ] finiteGrassmannian.Tautological ℝ d n (finiteGrassmannian.frameSpan
    (injectiveBasisFrame j hinj γ₁)) := (LinearEquiv.ofInjective j.toLinearMap hinj).trans
    (LinearEquiv.ofEq _ _ <| by
      rw [Submodule.range_starProjection, toEuclidean_frameSpan_injectiveBasisFrame])
  have hmap {γ : Module.Basis (Fin d) ℝ (E b)} (hs) :
      γ.map A₁ = finiteGrassmannian.frameBasis (injectiveBasisFrame j hinj γ) hs := by
    ext i : 1; exact Subtype.ext (by
      rw [Module.Basis.map_apply, finiteGrassmannian.coe_frameBasis_apply]; rfl)
  rw [← hmap rfl, ← hmap hspan.symm, Module.Basis.orientation_map, Module.Basis.orientation_map,
    hγ₁, hγ₂]
end BasisFrames

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

private def paramClassifyingMapFun {P : Type*} {d : ℕ+} {n : ℕ} (o : VectorBundleOrientation F E
  (Fin d)) (hF : Module.finrank ℝ F = d) (j : ∀ b : B, P → E b →L[ℝ] EuclideanSpace ℝ (Fin n))
  (hinj : ∀ b t, Function.Injective (j b t)) (q : B × P) : finiteOrientedGrassmannian d n :=
  let hb := (VectorBundle.continuousLinearEquivAt ℝ F E q.1).finrank_eq.trans hF
  orientedFrameSpan (injectiveBasisFrame (j q.1 q.2) (hinj q.1 q.2) ((o q.1).finOrthonormalBasis
    d.pos hb).toBasis)

private theorem continuous_paramClassifyingMapFun [FiniteDimensional ℝ F] {P : Type*}
  [TopologicalSpace P] {d : ℕ+} {n : ℕ} (o : VectorBundleOrientation F E (Fin d)) (hF :
  Module.finrank ℝ F = d) (j : ∀ b : B, P → E b →L[ℝ] EuclideanSpace ℝ (Fin n)) (hj : Continuous
  fun p : TotalSpace F E × P ↦ j p.1.proj p.2 p.1.2) (hinj : ∀ b t, Function.Injective (j b t)) :
    Continuous (paramClassifyingMapFun o hF j hinj) := by
  classical
  refine continuous_iff_continuousAt.2 fun ⟨b₀, t₀⟩ ↦ ?_
  let e := trivializationAt F E b₀
  have hb₀ : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
  let ω := e.mapOrientation (Fin d) hb₀ (o b₀)
  let γ₀ := (Module.finBasisOfFinrankEq ℝ F hF).adjustToOrientation ω
  let U : Set B := {x ∈ e.baseSet | ∃ hx : x ∈ e.baseSet, e.mapOrientation (Fin d) hx (o x) = ω}
  have hU : U ∈ 𝓝 b₀ := by
    filter_upwards [e.open_baseSet.mem_nhds hb₀, o.eventually_mapOrientation_eq' b₀] with x hx hxo
    exact ⟨hx, hx, hxo hx⟩
  let frameU : e.baseSet × P → finiteFullRankFrame ℝ d n := fun q ↦ injectiveBasisFrame (j q.1.1
    q.2) (hinj q.1.1 q.2) (γ₀.map (e.linearEquivAt ℝ q.1.1 q.1.2).symm)
  have hframeU : Continuous frameU := Continuous.subtype_mk (continuous_pi fun i ↦ by
    have hsec : Continuous fun q : e.baseSet × P ↦ TotalSpace.mk' F q.1.1 ((e.linearEquivAt ℝ q.1.1
      q.1.2).symm (γ₀ i)) :=
      ((e.continuousOn_mk_symmL (𝕜 := ℝ) (γ₀ i)).comp_continuous (continuous_subtype_val.comp
        continuous_fst) fun q ↦ q.1.2).congr fun q ↦
          TotalSpace.ext rfl (heq_of_eq ((e.symmL_apply (R := ℝ) q.1.2 (γ₀ i)).trans
            (e.linearEquivAt_symm_apply (R := ℝ) q.1.1 q.1.2 (γ₀ i)).symm))
    exact (PiLp.continuous_ofLp 2 _).comp (hj.comp (hsec.prodMk continuous_snd))) _
  have hOn : ContinuousOn (fun q : B × P ↦ if hq : q.1 ∈ e.baseSet then orientedFrameSpan (frameU
    (⟨q.1, hq⟩, q.2)) else orientedFrameSpan (frameU (⟨b₀, hb₀⟩, t₀))) (e.baseSet ×ˢ (univ : Set
    P)) := continuousOn_iff_continuous_domRestrict.2 <| ((continuous_orientedFrameSpan.comp
    hframeU).comp (((continuous_fst.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.1).prodMk
    (continuous_snd.comp continuous_subtype_val))).congr fun q ↦ by
      dsimp; rw [dite_eq_left q.2.1]
  refine (hOn.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hb₀, mem_univ _⟩))
    |>.congr_of_eventuallyEq ?_
  have hprod : U ×ˢ (univ : Set P) ∈ 𝓝 (b₀, t₀) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU univ_mem
  filter_upwards [hprod] with q hq; rw [dite_eq_left hq.1.1]
  exact orientedFrameSpan_injectiveBasisFrame_eq _ (hinj q.1 q.2)
    (Orientation.finOrthonormalBasis_orientation _ _ _) ((e.mapOrientation_eq_orientation_iff
    hq.1.1 γ₀ (o q.1)).1 (hq.1.2.2.trans (Module.Basis.orientation_adjustToOrientation _
    ω).symm)).symm

/-- Full-rank `d`-frame in `ℝ^n` obtained by applying `Bundle.parsevalAnalysisCLM` to a basis. -/
def parsevalBasisFrame {d : ℕ+} {n : ℕ} {σ : Fin n → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField F
  σ) (b : B) (γ : Module.Basis (Fin d) ℝ (E b)) : finiteFullRankFrame ℝ d n := injectiveBasisFrame
  (parsevalAnalysisCLM σ b) (injective_parsevalAnalysisCLM hσ b) γ

/-- Underlying function of the classifying map induced by a Parseval frame field `σ`. -/
def parsevalClassifyingMapFun {d : ℕ+} {n : ℕ} (o : VectorBundleOrientation F E (Fin d)) (hF :
  Module.finrank ℝ F = d) {σ : Fin n → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField F σ) (b : B) :
  finiteOrientedGrassmannian d n :=
  let hb := (VectorBundle.continuousLinearEquivAt ℝ F E b).finrank_eq.trans hF
  orientedFrameSpan (parsevalBasisFrame hσ b ((o b).finOrthonormalBasis d.pos hb).toBasis)

/-- Any positive basis `γ` of `E b` computes `Bundle.parsevalClassifyingMapFun` at `b`. -/
theorem parsevalClassifyingMapFun_eq_orientedFrameSpan {d : ℕ+} {n : ℕ} (o :
  VectorBundleOrientation F E (Fin d)) (hF : Module.finrank ℝ F = d)
    {σ : Fin n → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField F σ) {b : B}
    (γ : Module.Basis (Fin d) ℝ (E b)) (hγ : γ.orientation = o b) :
    parsevalClassifyingMapFun o hF hσ b = orientedFrameSpan (parsevalBasisFrame hσ b γ) :=
  orientedFrameSpan_injectiveBasisFrame_eq _ (injective_parsevalAnalysisCLM hσ b)
    (Orientation.finOrthonormalBasis_orientation _ _ _) hγ

private theorem toEuclidean_proj_parsevalClassifyingMapFun {d : ℕ+} {n : ℕ} (o :
  VectorBundleOrientation F E (Fin d)) (hF : Module.finrank ℝ F = d)
    {σ : Fin n → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField F σ) (b : B) :
    (parsevalClassifyingMapFun o hF hσ b).proj.toEuclidean = (parsevalAnalysisCLM σ b).range := by
  have hb := (VectorBundle.continuousLinearEquivAt ℝ F E b).finrank_eq.trans hF
  simpa [parsevalClassifyingMapFun, parsevalBasisFrame, proj_orientedFrameSpan] using
    toEuclidean_frameSpan_injectiveBasisFrame (parsevalAnalysisCLM σ b)
    (injective_parsevalAnalysisCLM hσ b) ((o b).finOrthonormalBasis d.pos hb).toBasis

section ContinuousRiemannian
variable [FiniteDimensional ℝ F] [IsContinuousRiemannianBundle F E] {d : ℕ+} {n : ℕ} (o :
  VectorBundleOrientation F E (Fin d)) (hF : Module.finrank ℝ F = d)
  {σ : Fin n → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField F σ)

/-- Continuity of the classifying map induced by a Parseval frame field. -/
theorem continuous_parsevalClassifyingMapFun : Continuous (parsevalClassifyingMapFun o hF hσ) :=
  (continuous_paramClassifyingMapFun o hF (fun b (_ : Unit) ↦ parsevalAnalysisCLM σ b)
  ((continuous_parsevalAnalysisCLM hσ.1).comp continuous_fst) (fun b _ ↦
  injective_parsevalAnalysisCLM hσ b)).comp
    (continuous_id.prodMk (continuous_const (y := ())))

/-- The **classifying map** `B → G̃_{d, n}` induced by `σ` on `(E, o)`. -/
def parsevalClassifyingMap : C(B, finiteOrientedGrassmannian d n) := ⟨parsevalClassifyingMapFun o
  hF hσ, continuous_parsevalClassifyingMapFun o hF hσ⟩

@[simp, grind =] theorem parsevalClassifyingMap_apply (b : B) :
    parsevalClassifyingMap o hF hσ b = parsevalClassifyingMapFun o hF hσ b := rfl

/-- The fiberwise isometric linear equivalence `E b ≃L[ℝ] (f_σ *ᵖ τ_{d, n}) b`. -/
def parsevalPullbackEquiv (b : B) : E b ≃L[ℝ] (⇑(parsevalClassifyingMap o hF hσ) *ᵖ (Tautological d
  n)) b :=
  have : ∀ b, FiniteDimensional ℝ (E b) := fun b ↦ VectorBundle.finiteDimensional ℝ F E b
  ((LinearEquiv.ofInjective (parsevalAnalysisCLM σ b).toLinearMap (injective_parsevalAnalysisCLM hσ
    b)).trans (LinearEquiv.ofEq _ _ <| by
      rw [Submodule.range_starProjection]
      exact (toEuclidean_proj_parsevalClassifyingMapFun o hF hσ b).symm)).toContinuousLinearEquiv

@[simp, grind =] theorem parsevalPullbackEquiv_apply (b : B) (v : E b) :
    Subtype.val (parsevalPullbackEquiv o hF hσ b v) = parsevalAnalysisCLM σ b v := rfl

/-- `Bundle.parsevalPullbackEquiv` is an isometry on every fiber. -/
theorem norm_parsevalPullbackEquiv (b : B) (v : E b) :
    ‖parsevalPullbackEquiv o hF hσ b v‖ = ‖v‖ := by
  change ‖Subtype.val (parsevalPullbackEquiv o hF hσ b v)‖ = ‖v‖
  rw [parsevalPullbackEquiv_apply, norm_parsevalAnalysisCLM hσ b v]

/-- `Bundle.parsevalPullbackEquiv` defines a continuous map on total spaces. -/
theorem continuous_parsevalPullbackEquiv : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' (Fin
  d → ℝ)
      (E := ⇑(parsevalClassifyingMap o hF hσ) *ᵖ (Tautological d n))
      p.proj (parsevalPullbackEquiv o hF hσ p.proj p.2) :=
  Bundle.Pullback.continuous_iff.2 ⟨FiberBundle.continuous_proj F E,
    isEmbedding_totalSpace_tautological.continuous_iff.2 <| ((parsevalClassifyingMap o hF hσ)
      |>.continuous.comp (FiberBundle.continuous_proj F E)).prodMk
      (continuous_parsevalAnalysisCLM hσ.1)⟩

/-- The inverse of `Bundle.parsevalPullbackEquiv` is continuous on total spaces. -/
theorem continuous_parsevalPullbackEquiv_symm : Continuous fun p : TotalSpace (Fin d → ℝ)
  (⇑(parsevalClassifyingMap o hF hσ) *ᵖ (Tautological d n)) ↦ TotalSpace.mk' F p.proj
  ((parsevalPullbackEquiv o hF hσ p.proj).symm p.2) := continuous_bundle_symm _
  (continuous_parsevalPullbackEquiv o hF hσ)

/-- `Bundle.parsevalPullbackEquiv` preserves orientations into the tautological bundle. -/
theorem orientation_map_parsevalPullbackEquiv (b : B) : Orientation.map (Fin d)
  (parsevalPullbackEquiv o hF hσ b).toLinearEquiv (o b) =
  (VectorBundleOrientationCover.tautologicalOrientation.pullback
        (parsevalClassifyingMap o hF hσ)) b := by
  have hb := (VectorBundle.continuousLinearEquivAt ℝ F E b).finrank_eq.trans hF
  let β := ((o b).finOrthonormalBasis d.pos hb).toBasis
  have hproj : finiteGrassmannian.frameSpan (parsevalBasisFrame hσ b β) =
      (parsevalClassifyingMap o hF hσ b).proj := (proj_orientedFrameSpan _).symm
  have hmap : β.map (parsevalPullbackEquiv o hF hσ b).toLinearEquiv =
      finiteGrassmannian.frameBasis (parsevalBasisFrame hσ b β) hproj := by
    ext i : 1; apply Subtype.ext
    change Subtype.val ((parsevalPullbackEquiv o hF hσ b) (β i)) = Subtype.val
      ((finiteGrassmannian.frameBasis (parsevalBasisFrame hσ b β) hproj) i)
    rw [parsevalPullbackEquiv_apply, finiteGrassmannian.coe_frameBasis_apply]; rfl
  rw [VectorBundleOrientation.pullback_apply,
    VectorBundleOrientationCover.tautologicalOrientation_apply, ←
    Orientation.finOrthonormalBasis_orientation d.pos hb (o b), ← Module.Basis.orientation_map,
    hmap]
  exact (VectorBundleOrientationCover.mk_eq_mk_iff.1
    (finiteOrientedGrassmannian.orientedFrameSpan_eq_mk _ hproj)).symm

/-- The fiberwise isometric linear equivalence identifying `E_σ^⊥` with `f_σ *ᵖ τ_{d, n}^⊥`. -/
def parsevalComplementPullbackEquiv (b : B) : (parsevalComplementProjection F σ b).range ≃L[ℝ]
  (⇑(parsevalClassifyingMap o hF hσ) *ᵖ (TautologicalOrthogonal d n)) b where
  toLinearEquiv := LinearEquiv.ofEq _ _ <| by
    rw [parsevalComplementProjection_def, range_bundleComplementProjection, ←
      toEuclidean_proj_parsevalClassifyingMapFun o hF hσ b]
    exact (finiteGrassmannian.range_one_sub_starProjection_toEuclidean _).symm
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
  continuous_invFun := continuous_induced_rng.2 continuous_subtype_val

@[simp, grind =] theorem parsevalComplementPullbackEquiv_apply (b : B) (v :
  (parsevalComplementProjection F σ b).range) :
    Subtype.val (parsevalComplementPullbackEquiv o hF hσ b v) = v.1 := rfl

/-- `Bundle.parsevalComplementPullbackEquiv` defines a continuous map on total spaces. -/
theorem continuous_parsevalComplementPullbackEquiv :
    let _ := bundleComplementFiberBundle (F := F) (parsevalAnalysisCLM σ)
      (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
    let _ := bundleComplementVectorBundle (F := F) (parsevalAnalysisCLM σ)
      (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
    Continuous fun p : TotalSpace (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
      Module.finrank ℝ F) → ℝ) (fun b ↦ (parsevalComplementProjection F σ b).range) ↦
      TotalSpace.mk' (Fin (n - d) → ℝ)
        (E := ⇑(parsevalClassifyingMap o hF hσ) *ᵖ (TautologicalOrthogonal d n))
        p.proj (parsevalComplementPullbackEquiv o hF hσ p.proj p.2) := by
  let _ := bundleComplementFiberBundle (F := F) (parsevalAnalysisCLM σ)
    (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
  let _ := bundleComplementVectorBundle (F := F) (parsevalAnalysisCLM σ)
    (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
  have hEmb := isEmbedding_totalSpace_range (𝕜 := ℝ) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin
    n)) - Module.finrank ℝ F) → ℝ) (parsevalComplementProjection F σ)
  exact Bundle.Pullback.continuous_iff.2 ⟨hEmb.continuous.fst,
    isEmbedding_totalSpace_tautologicalOrthogonal.continuous_iff.2 <| ((parsevalClassifyingMap o hF
    hσ).continuous.comp hEmb.continuous.fst).prodMk hEmb.continuous.snd⟩

/-- The inverse of `Bundle.parsevalComplementPullbackEquiv` is continuous on total spaces. -/
theorem continuous_parsevalComplementPullbackEquiv_symm :
    let _ := bundleComplementFiberBundle (F := F) (parsevalAnalysisCLM σ)
      (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
    let _ := bundleComplementVectorBundle (F := F) (parsevalAnalysisCLM σ)
      (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
    Continuous fun p : TotalSpace (Fin (n - d) → ℝ) (⇑(parsevalClassifyingMap o hF hσ) *ᵖ
      (TautologicalOrthogonal d n)) ↦ TotalSpace.mk' (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin
      n)) - Module.finrank ℝ F) → ℝ)
        (E := fun b ↦ (parsevalComplementProjection F σ b).range)
        p.proj ((parsevalComplementPullbackEquiv o hF hσ p.proj).symm p.2) := by
  let _ := bundleComplementFiberBundle (F := F) (parsevalAnalysisCLM σ)
    (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
  let _ := bundleComplementVectorBundle (F := F) (parsevalAnalysisCLM σ)
    (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
  exact (isEmbedding_totalSpace_range (𝕜 := ℝ) _ (parsevalComplementProjection F
    σ)).continuous_iff.2 <| (_root_.Pullback.continuous_proj _ _ _).prodMk
    (isEmbedding_totalSpace_tautologicalOrthogonal.continuous.comp (_root_.Pullback.continuous_lift
    (Fin (n - d) → ℝ) (TautologicalOrthogonal d n) ⇑(parsevalClassifyingMap o hF hσ))).snd
end ContinuousRiemannian
end ClassifyingMap

section TautologicalAndConverse
/-- The **tautological Parseval frame field** on `τ_{d, n} → G̃_{d, n}`. -/
def tautologicalParsevalFrame (d : ℕ+) (n : ℕ) : Fin n → ∀ P : finiteOrientedGrassmannian d n,
  Tautological d n P := fun i P ↦ P.proj.toEuclidean.starProjection.rangeRestrict
  (EuclideanSpace.single i 1)

@[simp, grind =] theorem tautologicalParsevalFrame_apply (d : ℕ+) (n : ℕ) (i : Fin n) (P :
  finiteOrientedGrassmannian d n) : Subtype.val (tautologicalParsevalFrame d n i P) =
      P.proj.toEuclidean.starProjection (EuclideanSpace.single i 1) := rfl

/-- Each section of `Bundle.tautologicalParsevalFrame` is continuous into `τ_{d, n}`. -/
theorem continuous_tautologicalParsevalFrame (d : ℕ+) (n : ℕ) (i : Fin n) : Continuous fun P :
  finiteOrientedGrassmannian d n ↦ TotalSpace.mk' (Fin d → ℝ) P (tautologicalParsevalFrame d n i P)
  := isEmbedding_totalSpace_tautological.continuous_iff.2 <| continuous_id.prodMk <|
  (finiteGrassmannian.continuous_starProjection_toEuclidean.comp
  finiteOrientedGrassmannian.forget.continuous).clm_apply continuous_const

/-- The canonical projected basis sections form a Parseval frame field on `τ_{d, n}`. -/
theorem isParsevalFrameField_tautologicalParsevalFrame (d : ℕ+) (n : ℕ) :
    Bundle.IsParsevalFrameField (Fin d → ℝ) (tautologicalParsevalFrame d n) := by
  refine ⟨continuous_tautologicalParsevalFrame d n, fun P v ↦ ?_⟩
  let vE : EuclideanSpace ℝ (Fin n) := Subtype.val v
  have hv : vE ∈ P.proj.toEuclidean := Submodule.range_starProjection P.proj.toEuclidean ▸ v.2
  have hinner (i : Fin n) : ⟪tautologicalParsevalFrame d n i P, v⟫_ℝ = vE i := by
    change ⟪P.proj.toEuclidean.starProjection (EuclideanSpace.single i 1), vE⟫_ℝ = _
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hv,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  simp only [hinner]; exact (PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n ↦ ℝ) vE).symm

/-- Equal-normness of `tautologicalParsevalFrame` at `P` iff `P ∈ orientedEqualNormLocus`. -/
theorem tautologicalParsevalFrame_equalNorm_iff_mem_orientedEqualNormLocus (d : ℕ+) (n : ℕ) (P :
  finiteOrientedGrassmannian d n) : (∀ i j : Fin n, ‖tautologicalParsevalFrame d n i P‖ =
  ‖tautologicalParsevalFrame d n j P‖) ↔
      P ∈ orientedEqualNormLocus d n := by
  rw [finiteOrientedGrassmannian.mem_orientedEqualNormLocus_iff,
    finiteGrassmannian.mem_equalNormLocus_iff, FiniteFrame.isEqualNorm_iff]; rfl

section PullbackCorrespondence
variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b,
  NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

/-- Pulling back `tautologicalParsevalFrame` along `(parsevalPullbackEquiv o hF hσ b).symm`
recovers `σ i b`. -/
theorem parsevalPullbackEquiv_symm_tautologicalParsevalFrame {d : ℕ+} {n : ℕ} (o :
  VectorBundleOrientation F E (Fin d)) (hF : Module.finrank ℝ F = d)
    {σ : Fin n → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField F σ) (b : B) (i : Fin n) :
    (parsevalPullbackEquiv o hF hσ b).symm
        (tautologicalParsevalFrame d n i (parsevalClassifyingMap o hF hσ b)) = σ i b := by
  let U := parsevalPullbackEquiv o hF hσ b
  let t_i : (⇑(parsevalClassifyingMap o hF hσ) *ᵖ (Tautological d n)) b :=
    tautologicalParsevalFrame d n i (parsevalClassifyingMap o hF hσ b)
  apply ext_inner_right ℝ; intro v
  rw [← inner_parsevalAnalysisCLM hσ b (U.symm t_i) v, ← parsevalPullbackEquiv_apply o hF hσ b
    (U.symm t_i), U.apply_symm_apply t_i]
  change ⟪(parsevalClassifyingMap o hF hσ b).proj.toEuclidean.starProjection (EuclideanSpace.single
    i 1), parsevalAnalysisCLM σ b v⟫_ℝ = _
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr (by
      rw [parsevalClassifyingMap_apply, toEuclidean_proj_parsevalClassifyingMapFun]
      exact LinearMap.mem_range_self _ _),
    EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, parsevalAnalysisCLM_apply]

/-- A Parseval frame field `σ` is equal-norm iff `f_σ` lands in `orientedEqualNormLocus d n`. -/
theorem parsevalClassifyingMap_mem_orientedEqualNormLocus_iff {d : ℕ+} {n : ℕ} (o :
  VectorBundleOrientation F E (Fin d)) (hF : Module.finrank ℝ F = d)
    {σ : Fin n → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField F σ) :
    Bundle.IsEqualNormParsevalFrameField F σ ↔
      ∀ b, parsevalClassifyingMap o hF hσ b ∈ orientedEqualNormLocus d n := by
  have hnorm (b : B) (i : Fin n) :
      ‖tautologicalParsevalFrame d n i (parsevalClassifyingMap o hF hσ b)‖ = ‖σ i b‖ := by
    let t_i : (⇑(parsevalClassifyingMap o hF hσ) *ᵖ (Tautological d n)) b :=
      tautologicalParsevalFrame d n i (parsevalClassifyingMap o hF hσ b)
    change ‖t_i‖ = ‖σ i b‖
    rw [← (parsevalPullbackEquiv o hF hσ b).apply_symm_apply t_i,
      parsevalPullbackEquiv_symm_tautologicalParsevalFrame o hF hσ b i, norm_parsevalPullbackEquiv]
  refine ⟨fun h b ↦ (tautologicalParsevalFrame_equalNorm_iff_mem_orientedEqualNormLocus d n _).mp
      fun i j ↦ by rw [hnorm, hnorm, h.2 b i j], fun h ↦ ⟨hσ, fun b i j ↦ ?_⟩⟩
  rw [← hnorm b i, ← hnorm b j]
  exact (tautologicalParsevalFrame_equalNorm_iff_mem_orientedEqualNormLocus d n _).mpr (h b) i j
end PullbackCorrespondence

section PolarAndPullback
variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b,
  NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Pullback of the Euclidean inner product along `T : ∀ b, E b ≃L[ℝ] (f *ᵖ τ_{d, n}) b`. -/
def pullbackRiemannianMetric {d : ℕ+} {n : ℕ} {f : C(B, finiteOrientedGrassmannian d n)} (T : ∀ b,
  E b ≃L[ℝ] (⇑f *ᵖ (Tautological d n)) b) (hT : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk'
  (Fin d → ℝ)
      (E := ⇑f *ᵖ (Tautological d n)) p.proj (T p.proj p.2)) :
    Bundle.ContinuousRiemannianMetric F E where
  inner b := (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] _).bilinearComp ((Submodule.subtypeL
    _).comp (T b).toContinuousLinearMap) ((Submodule.subtypeL _).comp (T b).toContinuousLinearMap)
  symm _ _ _ := by
    simp only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
    exact real_inner_comm _ _
  pos b v hv := by
    simp only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
    exact real_inner_self_pos.mpr fun h0 ↦ hv ((map_eq_zero_iff (T b) (T b).injective).mp
      (Subtype.ext h0))
  isVonNBounded b := by
    have : FiniteDimensional ℝ (E b) := VectorBundle.finiteDimensional ℝ F E b
    let L := (Submodule.subtypeL _).comp (T b).toContinuousLinearMap
    have hinj : Function.Injective L := Subtype.val_injective.comp (T b).injective
    let eL := (LinearEquiv.ofInjective L.toLinearMap hinj).symm.toContinuousLinearMap
    refine (NormedSpace.isVonNBounded_ball ℝ (E b) (‖eL‖ + 1)).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq] at hv
    have hv1 : ‖L v‖ < 1 := by change ‖L v‖ ^ 2 < 1 at hv; nlinarith [norm_nonneg (L v)]
    have hve : v = eL ⟨L v, LinearMap.mem_range_self _ v⟩ := ((LinearEquiv.ofInjective
      L.toLinearMap hinj).symm_apply_apply v).symm; rw [Metric.mem_ball, dist_zero_right, hve]
    exact lt_of_le_of_lt ((eL.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv1.le (norm_nonneg eL))) (by linarith)
  continuous := by
    rw [continuous_iff_continuousAt]; intro b₀; rw [continuousAt_hom_bundle]
    refine ⟨continuousAt_id, continuousAt_clm_apply.2 fun v ↦ continuousAt_clm_apply.2 fun w ↦ ?_⟩
    let e := trivializationAt F E b₀
    have hb₀ : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
    have hEuc (s : F) : ContinuousAt (fun b ↦ Subtype.val (T b (e.symmL ℝ b s))) b₀ :=
      continuous_snd.continuousAt.comp (isEmbedding_totalSpace_tautological.continuous.continuousAt
        |>.comp ((_root_.Pullback.continuous_lift _ _ _).continuousAt.comp <| hT.continuousAt.comp
          <| (e.continuousOn_mk_symmL (𝕜 := ℝ) s).continuousAt (e.open_baseSet.mem_nhds hb₀)))
    refine ((hEuc v).inner (hEuc w)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hb₀] with b hb
    rw [inCoordinates_apply_eq₂ hb hb (Set.mem_univ _)]
    simp [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, e.symmL_apply hb]; rfl

section FixedPullbackEquiv
variable {d : ℕ+} {n : ℕ} {f : C(B, finiteOrientedGrassmannian d n)}
  {T : ∀ b, E b ≃L[ℝ] (⇑f *ᵖ (Tautological d n)) b}
  (hT : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' (Fin d → ℝ)
    (E := ⇑f *ᵖ (Tautological d n)) p.proj (T p.proj p.2))

/-- Polar decomposition turning `T : E ≃ f *ᵖ τ_{d, n}` into a fiberwise isometry. -/
def polarEquivOfPullbackEquiv (b : B) : E b ≃L[ℝ] (⇑f *ᵖ (Tautological d n)) b :=
  have : ∀ b, FiniteDimensional ℝ (E b) := fun b ↦ VectorBundle.finiteDimensional ℝ F E b
  let h := pullbackRiemannianMetric T hT
  ((h.inner b).metricChangeEquiv (h.isStrictlyPositive_continuousLinearMapOfBilin_inner b)).trans
    (T b)

/-- Polar decomposition produces a fiberwise isometry into the tautological bundle. -/
theorem polarEquivOfPullbackEquiv_norm (b : B) (v : E b) :
    ‖polarEquivOfPullbackEquiv hT b v‖ = ‖v‖ := by
  have : ∀ b, FiniteDimensional ℝ (E b) := fun b ↦ VectorBundle.finiteDimensional ℝ F E b
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [polarEquivOfPullbackEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearMap.metricChangeEquiv_apply]
  have hid := (pullbackRiemannianMetric T hT).inner_metricChangeTransport_metricChangeTransport b v
    v
  change ‖Subtype.val ((T b) (((pullbackRiemannianMetric T hT).inner b).metricChangeTransport v))‖
    ^ 2 = ‖v‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; exact hid

/-- If `T` is orientation-preserving, then so is its polar decomposition. -/
theorem orientation_map_polarEquivOfPullbackEquiv (o : VectorBundleOrientation F E (Fin d)) (hF :
  Module.finrank ℝ F = d) (ho : ∀ b, Orientation.map (Fin d) (T b).toLinearEquiv (o b) =
  (VectorBundleOrientationCover.tautologicalOrientation.pullback f) b) (b : B) : Orientation.map
  (Fin d) (polarEquivOfPullbackEquiv hT b).toLinearEquiv (o b) =
      (VectorBundleOrientationCover.tautologicalOrientation.pullback f) b := by
  have : ∀ b, FiniteDimensional ℝ (E b) := fun b ↦ VectorBundle.finiteDimensional ℝ F E b
  let h := pullbackRiemannianMetric T hT
  have hb : Fintype.card (Fin d) = Module.finrank ℝ (E b) := by
    rw [Fintype.card_fin, (VectorBundle.continuousLinearEquivAt ℝ F E b).finrank_eq, hF]
  rw [polarEquivOfPullbackEquiv, ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.map_trans,
    Orientation.map_metricChangeEquiv (o b) (h.inner b)
    (h.isStrictlyPositive_continuousLinearMapOfBilin_inner b) hb, ho b]

section ContinuousRiemannian
variable [IsContinuousRiemannianBundle F E]

/-- The polar-decomposed equivalence is continuous on total spaces. -/
theorem continuous_polarEquivOfPullbackEquiv : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk'
  (Fin d → ℝ)
      (E := ⇑f *ᵖ (Tautological d n)) p.proj (polarEquivOfPullbackEquiv hT p.proj p.2) := by
  have : ∀ b, FiniteDimensional ℝ (E b) := fun b ↦ VectorBundle.finiteDimensional ℝ F E b
  exact (hT.comp (pullbackRiemannianMetric T hT).continuous_metricChangeTransport).congr
    fun p ↦ by simp [polarEquivOfPullbackEquiv]

/-- The inverse of the polar-decomposed equivalence is continuous on total spaces. -/
theorem continuous_polarEquivOfPullbackEquiv_symm : Continuous fun p : TotalSpace (Fin d → ℝ) (⇑f
  *ᵖ (Tautological d n)) ↦ TotalSpace.mk' F p.proj ((polarEquivOfPullbackEquiv hT p.proj).symm p.2)
  := continuous_bundle_symm _ (continuous_polarEquivOfPullbackEquiv hT)

/-- The Parseval frame field `C_f` on `E` pulled back along `Bundle.polarEquivOfPullbackEquiv`. -/
def parsevalFrameOfPullbackEquiv : Fin n → ∀ b, E b := fun i b ↦ (polarEquivOfPullbackEquiv hT
  b).symm (tautologicalParsevalFrame d n i (f b))

/-- Pulling back `tautologicalParsevalFrame` along `polarEquivOfPullbackEquiv` gives a Parseval
frame field. -/
theorem isParsevalFrameField_parsevalFrameOfPullbackEquiv :
    Bundle.IsParsevalFrameField F (parsevalFrameOfPullbackEquiv hT) := by
  refine ⟨fun i ↦ ?_, fun b v ↦ ?_⟩
  · have hsec : Continuous fun b ↦ TotalSpace.mk' (Fin d → ℝ)
        (E := ⇑f *ᵖ (Tautological d n)) b (tautologicalParsevalFrame d n i (f b)) :=
      Bundle.Pullback.continuous_iff.2 ⟨continuous_id, (continuous_tautologicalParsevalFrame d n
        i).comp f.continuous⟩
    exact (continuous_polarEquivOfPullbackEquiv_symm hT).comp hsec
  · let U := polarEquivOfPullbackEquiv hT b
    have hU : ∀ w, ‖U w‖ = ‖w‖ := polarEquivOfPullbackEquiv_norm hT b
    have hinner_eq (x y : E b) : ⟪U x, U y⟫_ℝ = ⟪x, y⟫_ℝ := by
      have hadd := congrArg (fun r : ℝ ↦ r ^ 2) (hU (x + y))
      simp only [map_add, norm_add_sq_real, hU x, hU y] at hadd; linarith
    have t_eq (i : Fin n) : ⟪parsevalFrameOfPullbackEquiv hT i b, v⟫_ℝ =
        ⟪tautologicalParsevalFrame d n i (f b), U v⟫_ℝ := by
      let t_i : (⇑f *ᵖ (Tautological d n)) b := tautologicalParsevalFrame d n i (f b)
      change ⟪U.symm t_i, v⟫_ℝ = ⟪t_i, U v⟫_ℝ
      rw [← hinner_eq (U.symm t_i) v]; exact congrArg (fun x ↦ ⟪x, U v⟫_ℝ) (U.apply_symm_apply t_i)
    simp_rw [t_eq]
    have hp : ∑ i, ‖⟪tautologicalParsevalFrame d n i (f b), U v⟫_ℝ‖ ^ 2 = ‖(U v : Tautological d n
      (f b))‖ ^ 2 := (FiniteFrame.isParseval_iff.mp
      ((isParsevalFrameField_tautologicalParsevalFrame d n).2 (f b))) (U v)
    rw [hp]; exact congrArg (· ^ 2) (hU v)

/-- `C_f` is equal-norm if and only if `f` maps into `orientedEqualNormLocus d n`. -/
theorem isEqualNormParsevalFrameField_parsevalFrameOfPullbackEquiv_iff :
  Bundle.IsEqualNormParsevalFrameField F (parsevalFrameOfPullbackEquiv hT) ↔
      ∀ b, f b ∈ orientedEqualNormLocus d n := by
  have hnorm (b : B) (i : Fin n) :
      ‖parsevalFrameOfPullbackEquiv hT i b‖ = ‖tautologicalParsevalFrame d n i (f b)‖ := by
    let t_i : (⇑f *ᵖ (Tautological d n)) b := tautologicalParsevalFrame d n i (f b)
    change ‖(polarEquivOfPullbackEquiv hT b).symm t_i‖ = ‖t_i‖
    rw [← polarEquivOfPullbackEquiv_norm hT b, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨fun h b ↦ (tautologicalParsevalFrame_equalNorm_iff_mem_orientedEqualNormLocus d n _).mp
    fun i j ↦ ?_, fun h ↦ ⟨isParsevalFrameField_parsevalFrameOfPullbackEquiv hT, fun b i j ↦ ?_⟩⟩
  · rw [← hnorm b i, ← hnorm b j]; exact h.2 b i j
  · rw [hnorm b i, hnorm b j]
    exact (tautologicalParsevalFrame_equalNorm_iff_mem_orientedEqualNormLocus d n _).mpr (h b) i j
end ContinuousRiemannian
end FixedPullbackEquiv

/-- **Homotopy invariance bridge for equal-norm Parseval frame fields**: over paracompact `R₁`
`B`, if `f₀` is homotopic to `f₁` landing in `orientedEqualNormLocus d n`, `E` admits an
equal-norm Parseval frame field of size `n`. -/
theorem exists_equalNormParsevalFrameField_of_homotopic [IsContinuousRiemannianBundle F E] [R1Space
  B] [ParacompactSpace B] {d : ℕ+} {n : ℕ}
    {f₀ f₁ : C(B, finiteOrientedGrassmannian d n)}
    (T : ∀ b, E b ≃L[ℝ] (⇑f₀ *ᵖ (Tautological d n)) b)
    (hT : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' (Fin d → ℝ)
      (E := ⇑f₀ *ᵖ (Tautological d n)) p.proj (T p.proj p.2))
    (hhom : f₀.Homotopic f₁) (hf₁ : ∀ b, f₁ b ∈ orientedEqualNormLocus d n) :
    ∃ σ : Fin n → ∀ b, E b, Bundle.IsEqualNormParsevalFrameField F σ := by
  obtain ⟨Φ, hΦ₁, -⟩ := ContinuousMap.Homotopic.exists_continuousLinearEquiv_pullback
    (𝕜 := ℝ) (F := Fin d → ℝ) (E := Tautological d n) hhom
  let T₁ (b : B) : E b ≃L[ℝ] (⇑f₁ *ᵖ (Tautological d n)) b := (T b).trans (Φ b)
  have hT₁ : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' (Fin d → ℝ)
      (E := ⇑f₁ *ᵖ (Tautological d n)) p.proj (T₁ p.proj p.2) := hΦ₁.comp hT
  exact ⟨parsevalFrameOfPullbackEquiv hT₁,
    (isEqualNormParsevalFrameField_parsevalFrameOfPullbackEquiv_iff hT₁).2 hf₁⟩
end PolarAndPullback
end TautologicalAndConverse

/-! ### 3. Parameterized polar frame extraction and shortening classifying-map equivalence -/

section ShorteningClassifyingMap
private theorem exists_parsevalFrameField_param
    {B P : Type*} [TopologicalSpace B] [TopologicalSpace P]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] {d : ℕ+} (hF : Module.finrank ℝ F = d)
    {N : ℕ} (j : ∀ b : B, P → E b →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hj : Continuous fun p : TotalSpace F E × P ↦ j p.1.proj p.2 p.1.2)
    (hinj : ∀ b t, Function.Injective (j b t)) :
    ∃ σ : Fin N → ∀ (b : B) (_ : P), E b, (∀ i, Continuous fun q : B × P ↦ TotalSpace.mk' F q.1 (σ
      i q.1 q.2)) ∧ (∀ b t, FiniteFrame.IsParseval ℝ (fun i ↦ σ i b t)) ∧ (∀ b t, (∀ v w, ⟪j b t v,
      j b t w⟫_ℝ = ⟪v, w⟫_ℝ) → ∀ i, σ i b t =
        let _ := VectorBundle.finiteDimensional ℝ F E b
        (j b t).adjoint (EuclideanSpace.single i 1)) ∧
      (∀ b t i, EuclideanSpace.single i (1 : ℝ) ∈ (j b t).rangeᗮ → σ i b t = 0) := by
  let g (b : B) (t : P) := (innerSL ℝ).bilinearComp (j b t) (j b t)
  have hpos (b : B) (t : P) : let _ := VectorBundle.finiteDimensional ℝ F E b
      IsStrictlyPositive (continuousLinearMapOfBilin (𝕜 := ℝ) (g b t)) := by
    let _ := VectorBundle.finiteDimensional ℝ F E b
    exact isStrictlyPositive_continuousLinearMapOfBilin_iff.2 ⟨fun _ _ ↦ by
      simp only [g, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, real_inner_comm],
      fun _ hv ↦ real_inner_self_pos.mpr fun h0 ↦ hv (hinj b t (h0.trans (j b t).map_zero.symm))⟩
  let U (b : B) (t : P) : E b →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    let _ := VectorBundle.finiteDimensional ℝ F E b
    (j b t).comp ((g b t).metricChangeEquiv (hpos b t)).toContinuousLinearMap
  have hU_norm (b : B) (t : P) (v : E b) : ‖U b t v‖ = ‖v‖ := by
    let _ := VectorBundle.finiteDimensional ℝ F E b
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    dsimp [U]; rw [ContinuousLinearMap.metricChangeEquiv_apply, ← real_inner_self_eq_norm_sq, ←
      real_inner_self_eq_norm_sq]
    exact ContinuousLinearMap.apply_metricChangeTransport_metricChangeTransport (hpos b t) v v
  let σ : Fin N → ∀ (b : B) (_ : P), E b := fun i b t ↦
    let _ := VectorBundle.finiteDimensional ℝ F E b
    (U b t).adjoint (EuclideanSpace.single i 1)
  refine ⟨σ, fun i ↦ continuous_iff_continuousAt.2 fun ⟨b₀, t₀⟩ ↦ ?_, fun b t v ↦ ?_, fun b t hiso
    i ↦ ?_, fun b t i horth ↦ ?_⟩
  · let e := trivializationAt F E b₀
    have hb₀ : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
    let loc := e.orthonormalFrame (Module.finBasisOfFinrankEq ℝ F hF) (EuclideanSpace.basisFun (Fin
      d) ℝ)
    have hframe := e.continuous_orthonormalFrame (Module.finBasisOfFinrankEq ℝ F hF)
      (EuclideanSpace.basisFun (Fin d) ℝ)
    have hloc (w : e.baseSet × P → EuclideanSpace ℝ (Fin d)) (hw : Continuous w) : Continuous fun q
      : e.baseSet × P ↦ TotalSpace.mk' F q.1.1 (loc q.1 (w q)) :=
      (OrthonormalFrameBundle.continuous_totalSpaceMk_frame_apply.comp ((hframe.comp
      continuous_fst).prodMk hw)).congr fun _ ↦ rfl
    let gLoc (q : e.baseSet × P) := (g q.1.1 q.2).bilinearComp (loc q.1 : EuclideanSpace ℝ (Fin d)
      →L[ℝ] E q.1.1) (loc q.1 : EuclideanSpace ℝ (Fin d) →L[ℝ] E q.1.1)
    have htr : Continuous fun q : e.baseSet × P ↦ (gLoc q).metricChangeTransport :=
      ContinuousLinearMap.continuousOn_metricChangeTransport.comp_continuous
      (continuous_clm_apply.2 fun _ ↦ continuous_clm_apply.2 fun _ ↦ (hj.comp ((hloc _
      continuous_const).prodMk continuous_snd)).inner (hj.comp ((hloc _ continuous_const).prodMk
      continuous_snd))) fun q ↦ isStrictlyPositive_continuousLinearMapOfBilin_iff.2 ⟨fun _ _ ↦ by
          simp only [gLoc, g, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
            real_inner_comm], fun _ hw ↦ real_inner_self_pos.mpr fun h0 ↦ hw <| (loc q.1).injective
          ((hinj q.1.1 q.2 (h0.trans (j q.1.1 q.2).map_zero.symm)).trans (loc q.1).map_zero.symm)⟩
    have hUloc (r : Fin d) : Continuous fun q : e.baseSet × P ↦
        U q.1.1 q.2 (loc q.1 (EuclideanSpace.single r 1)) := by
      refine (hj.comp ((hloc (fun q ↦ (gLoc q).metricChangeTransport (EuclideanSpace.single r 1))
        (htr.clm_apply continuous_const)).prodMk continuous_snd)).congr fun q ↦ ?_
      let _ := VectorBundle.finiteDimensional ℝ F E q.1.1; dsimp [U]
      rw [ContinuousLinearMap.metricChangeEquiv_apply]
      change j q.1.1 q.2 (loc q.1 ((gLoc q).metricChangeTransport _)) = j q.1.1 q.2 ((g q.1.1
        q.2).metricChangeTransport _)
      rw [ContinuousLinearMap.metricChangeTransport_bilinearComp (loc q.1) (hpos q.1.1 q.2),
        LinearIsometryEquiv.apply_symm_apply]
    have hloc_cont : Continuous fun q : e.baseSet × P ↦ TotalSpace.mk' F q.1.1 (σ i q.1.1 q.2) := by
      let w (q : e.baseSet × P) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun r : Fin d ↦ (U
        q.1.1 q.2 (loc q.1 (EuclideanSpace.single r 1))) i
      refine (hloc w ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ (PiLp.continuous_apply
        2 _ i).comp (hUloc r)))).congr fun q ↦ TotalSpace.ext rfl (heq_of_eq ?_)
      let _ := VectorBundle.finiteDimensional ℝ F E q.1.1
      apply ext_inner_left ℝ; intro v; obtain ⟨y, rfl⟩ := (loc q.1).surjective v
      have hy : y = ∑ r : Fin d, y r • EuclideanSpace.single r 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [(loc q.1).inner_map_map, PiLp.inner_apply]
      simp only [w, RCLike.inner_apply, conj_trivial]
      conv_rhs =>
        rw [show σ i q.1.1 q.2 = (U q.1.1 q.2).adjoint (EuclideanSpace.single i 1) from rfl,
          ContinuousLinearMap.adjoint_inner_right, hy]
      simp only [map_sum, map_smul, RCLike.conj_to_real, EuclideanSpace.inner_single_right,
        WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul,
        mul_comm]
    exact (continuousOn_iff_continuous_domRestrict.2 (hloc_cont.comp (((continuous_fst.comp
      continuous_subtype_val).subtype_mk fun q ↦ q.2.1).prodMk (continuous_snd.comp
      continuous_subtype_val))) : ContinuousOn (fun q : B × P ↦ TotalSpace.mk' F q.1 (σ i q.1 q.2))
      (e.baseSet ×ˢ (univ : Set P))).continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hb₀,
      mem_univ _⟩)
  · let _ := VectorBundle.finiteDimensional ℝ F E b
    have heq (i : Fin N) : ‖⟪σ i b t, v⟫_ℝ‖ ^ 2 = ‖U b t v i‖ ^ 2 := by
      dsimp [σ]; rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left,
        RCLike.conj_to_real, one_mul]
    simp_rw [heq]; rw [← PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ ℝ), hU_norm b t v]
  · let _ := VectorBundle.finiteDimensional ℝ F E b
    have hg : g b t = innerSL ℝ := by ext u v; exact hiso u v
    have hsp : continuousLinearMapOfBilin (𝕜 := ℝ) (g b t) = 1 := by
      ext u; apply ext_inner_right ℝ; intro v; rw [continuousLinearMapOfBilin_apply, hg]; rfl
    have htr : (g b t).metricChangeTransport = ContinuousLinearMap.id ℝ (E b) := by
      rw [ContinuousLinearMap.metricChangeTransport_def, hsp, CFC.one_rpow]; rfl
    have hUeq : U b t = j b t := by
      ext v; dsimp [U]; rw [ContinuousLinearMap.metricChangeEquiv_apply, htr]; rfl
    simp [σ, hUeq]
  · let _ := VectorBundle.finiteDimensional ℝ F E b; rw [← inner_self_eq_zero (𝕜 := ℝ)]
    change ⟪(U b t).adjoint (EuclideanSpace.single i 1), σ i b t⟫_ℝ = 0
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp horth (U b t (σ i b t)) (LinearMap.mem_range_self _ _)

private lemma homotopic_ambientStabilization_of_map {B : Type*} [TopologicalSpace B]
    {d : ℕ+} {n : ℕ} {f₀ : C(B, finiteOrientedGrassmannian d (n + 1))}
    (F_map : C(B × unitInterval, finiteOrientedGrassmannian d (n + 1)))
    (h0 : ∀ b, F_map (b, 0) = f₀ b)
    (h1 : ∀ b, EuclideanSpace.single (Fin.last n) (1 : ℝ) ∈ (F_map (b, 1)).proj.toEuclideanᗮ) :
    ∃ g : C(B, finiteOrientedGrassmannian d n), f₀.Homotopic ((⟨ambientStabilization,
      continuous_ambientStabilization⟩ :
        C(finiteOrientedGrassmannian d n, finiteOrientedGrassmannian d (n + 1))).comp g) := by
  have hmem (b : B) : F_map (b, 1) ∈ Set.range (ambientStabilization (r := d) (N := n)) :=
    (mem_range_ambientStabilization_iff _).2 (h1 b)
  choose gFun hgFun using hmem
  exact ⟨⟨gFun, isClosedEmbedding_ambientStabilization.isEmbedding.continuous_iff.2
    ((F_map.continuous.comp (continuous_id.prodMk continuous_const)).congr fun b ↦ (hgFun
    b).symm)⟩, ⟨⟨F_map.comp .prodSwap, h0, fun b ↦ (hgFun b).symm⟩⟩⟩

/-- **Shortening classifying-map equivalence**: over paracompact `R₁` `B`, `σ` of size `n + 1`
is shortenable iff `f_σ` is homotopic to `ambientStabilization ∘ g` for some `g`. -/
theorem isShortenableParsevalFrameField_iff_exists_homotopic_ambientStabilization
    {B : Type*} [TopologicalSpace B] [R1Space B] [ParacompactSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] {d : ℕ+} {n : ℕ}
    (o : VectorBundleOrientation F E (Fin d)) (hF : Module.finrank ℝ F = d)
    {σ : Fin (n + 1) → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField F σ) :
    Bundle.IsShortenableParsevalFrameField F σ ↔ ∃ g : C(B, finiteOrientedGrassmannian d n),
      (parsevalClassifyingMap o hF hσ).Homotopic ((⟨ambientStabilization,
      continuous_ambientStabilization⟩ :
          C(finiteOrientedGrassmannian d n, finiteOrientedGrassmannian d (n + 1))).comp g) := by
  constructor
  · rintro ⟨σt, hcont, hp, h0, h1⟩
    let j (b : B) (t : unitInterval) : E b →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      parsevalAnalysisCLM (fun i x ↦ σt i (x, t)) b
    have hinj (b : B) (t : unitInterval) : Function.Injective (j b t) := (injective_iff_map_eq_zero
      _).2 fun v hv ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
        rw [← (FiniteFrame.isParseval_iff.mp (hp (b, t))) v, ← TauCeti.norm_analysisMap_sq]
        change ‖j b t v‖ ^ 2 = 0; rw [hv, norm_zero, zero_pow two_ne_zero]
    have hj : Continuous fun p : TotalSpace F E × unitInterval ↦ j p.1.proj p.2 p.1.2 :=
      ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ ((hcont i).comp
      ((FiberBundle.continuous_proj F E).comp continuous_fst |>.prodMk
      continuous_snd)).inner_bundle ((continuous_id.congr fun p ↦ (TotalSpace.eta p).symm).comp
      continuous_fst)).congr
        fun p ↦ by ext i; exact (parsevalAnalysisCLM_apply (fun i x ↦ σt i (x, p.2))
          p.1.proj p.1.2 i).symm
    let F_map : C(B × unitInterval, finiteOrientedGrassmannian d (n + 1)) :=
      ⟨paramClassifyingMapFun o hF j hinj, continuous_paramClassifyingMapFun o hF j hj hinj⟩
    refine homotopic_ambientStabilization_of_map F_map (fun b ↦ ?_) fun b ↦ ?_
    · dsimp [F_map, paramClassifyingMapFun, parsevalClassifyingMap, parsevalClassifyingMapFun,
        parsevalBasisFrame]; congr 2; ext i k; simp [j, h0]
    · have hspan : (F_map (b, 1)).proj.toEuclidean = (j b 1).range := by
        dsimp [F_map, paramClassifyingMapFun]
        rw [proj_orientedFrameSpan, toEuclidean_frameSpan_injectiveBasisFrame]
      rw [hspan, Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
      rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      exact (parsevalAnalysisCLM_apply (fun i x ↦ σt i (x, 1)) b v (Fin.last n)).trans <| by
        rw [h1 b, inner_zero_left]
  · rintro ⟨g, ⟨H⟩⟩
    let H' := H.toContinuousMap.comp .prodSwap
    let HE := ⇑H' *ᵖ (Tautological d (n + 1))
    obtain ⟨Φ, hΦ_cont, -, hΦ0⟩ :=
      exists_continuousLinearEquiv_cylinder (𝕜 := ℝ) (F := Fin d → ℝ) (E := HE)
    let eq0 (b : B) : (⇑(parsevalClassifyingMap o hF hσ) *ᵖ (Tautological d (n + 1))) b ≃L[ℝ] HE
      (b, 0) :=
      { toLinearEquiv := LinearEquiv.ofEq _ _ <| congrArg
          (fun P : finiteOrientedGrassmannian d (n + 1) ↦ (P.proj.toEuclidean.starProjection).range)
          (H.apply_zero b).symm
        continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
        continuous_invFun := continuous_induced_rng.2 continuous_subtype_val }
    let T (b : B) (t : unitInterval) : E b ≃L[ℝ] HE (b, t) := (parsevalPullbackEquiv o hF hσ
      b).trans ((eq0 b).trans (Φ (b, t)))
    let j (b : B) (t : unitInterval) : E b →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      (Submodule.subtypeL _).comp (T b t).toContinuousLinearMap
    have hj : Continuous fun p : TotalSpace F E × unitInterval ↦ j p.1.proj p.2 p.1.2 := by
      have h0 : Continuous fun p : TotalSpace F E × unitInterval ↦ TotalSpace.mk' (Fin d → ℝ)
          (E := HE) (p.1.proj, 0)
          (eq0 p.1.proj (parsevalPullbackEquiv o hF hσ p.1.proj p.1.2)) :=
        Bundle.Pullback.continuous_iff.2 ⟨((FiberBundle.continuous_proj F E).comp
          continuous_fst).prodMk continuous_const,
          isEmbedding_totalSpace_tautological.continuous_iff.2 ((H'.continuous.comp
          (((FiberBundle.continuous_proj F E).comp continuous_fst).prodMk continuous_const)).prodMk
          ((continuous_parsevalAnalysisCLM hσ.1).comp continuous_fst))⟩
      have h1 : Continuous fun p : TotalSpace F E × unitInterval ↦ TotalSpace.mk' (Fin d → ℝ)
          (E := (fun q : B × unitInterval ↦ (q.1, (0 : unitInterval))) *ᵖ HE)
          (p.1.proj, p.2) (eq0 p.1.proj (parsevalPullbackEquiv o hF hσ p.1.proj p.1.2)) :=
        Bundle.Pullback.continuous_iff.2 ⟨(FiberBundle.continuous_proj F E).comp continuous_fst
          |>.prodMk continuous_snd, h0⟩
      exact continuous_snd.comp (isEmbedding_totalSpace_tautological.continuous.comp
        ((_root_.Pullback.continuous_lift (Fin d → ℝ) (Tautological d (n + 1)) ⇑H').comp
        (hΦ_cont.comp h1)))
    obtain ⟨σt, hcont, hp, hiso, horth⟩ := exists_parsevalFrameField_param hF j hj (fun b t ↦
      Subtype.val_injective.comp (T b t).injective)
    refine ⟨fun i p ↦ σt i p.1 p.2, hcont, fun p ↦ hp p.1 p.2, fun i b ↦ ?_, fun b ↦ ?_⟩
    · have hT0 (u : E b) : j b 0 u = parsevalAnalysisCLM σ b u := by simp [j, T, hΦ0 b, eq0]; rfl
      change σt i b 0 = σ i b
      rw [hiso b 0 (fun v w ↦ by rw [hT0 v, hT0 w, inner_parsevalAnalysisCLM hσ b v w]) i]
      let _ := VectorBundle.finiteDimensional ℝ F E b
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left,
        ContinuousLinearMap.adjoint_inner_left, hT0 _, EuclideanSpace.inner_single_left,
        RCLike.conj_to_real, one_mul, parsevalAnalysisCLM_apply, sub_self]
    · refine horth b 1 (Fin.last n) ?_; rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
      have h1mem : EuclideanSpace.single (Fin.last n) (1 : ℝ) ∈ (H' (b, 1)).proj.toEuclideanᗮ :=
        (mem_range_ambientStabilization_iff _).1 ⟨g b, (H.apply_one b).symm⟩
      exact (Submodule.mem_orthogonal _ _).mp h1mem (j b 1 v) (Submodule.range_starProjection (H'
        (b, 1)).proj.toEuclidean ▸ (T b 1 v).2)
end ShorteningClassifyingMap
end AnalysisClassifying
end Bundle

/-! ### 4. Sphere-section shortening and unconditional existence of Parseval frame fields -/

namespace Topology
/-- Any Hausdorff second-countable manifold modeled on `EuclideanSpace ℝ (Fin k)` has
`HasCoveringDimLE M k`. -/
theorem hasCoveringDimLE_of_chartedSpace {M : Type*} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] (k : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] :
    HasCoveringDimLE M k := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin k)) M
  change HasCoveringDimLT M (k + 1)
  rw [← hasLocalCoveringDimLT_iff_hasCoveringDimLT_of_paracompact, hasLocalCoveringDimLT_iff]
  intro x; let φ := chartAt (EuclideanSpace ℝ (Fin k)) x
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) (mem_chart_target _ x)
  let K : Set (EuclideanSpace ℝ (Fin k)) := closedBall (φ x) (r / 2)
  have hK_sub : K ⊆ φ.target := (closedBall_subset_ball (half_lt_self hr)).trans hr_sub
  let V : Set M := φ.symm '' K
  have hV_eq : V = φ.source ∩ φ ⁻¹' K := by
    ext y; refine ⟨?_, fun ⟨hys, hyK⟩ ↦ ⟨φ y, hyK, φ.left_inv hys⟩⟩
    rintro ⟨z, hzK, rfl⟩; exact ⟨φ.map_target (hK_sub hzK),
      mem_preimage.mpr (by rw [φ.right_inv (hK_sub hzK)]; exact hzK)⟩
  let e : V ≃ₜ K :=
    { toFun := fun y ↦ ⟨φ y.1, (hV_eq.subset y.2).2⟩
      invFun := fun z ↦ ⟨φ.symm z.1, ⟨z.1, z.2, rfl⟩⟩
      left_inv := fun y ↦ Subtype.ext (φ.left_inv (hV_eq.subset y.2).1)
      right_inv := fun z ↦ Subtype.ext (φ.right_inv (hK_sub z.2))
      continuous_toFun := (φ.continuousOn.mono fun _ hy ↦ (hV_eq.subset hy).1).mapsToRestrict
        (t := K) fun _ hy ↦ (hV_eq.subset hy).2
      continuous_invFun := (φ.continuousOn_symm.mono hK_sub).mapsToRestrict (t := V) fun z hz ↦ ⟨z,
        hz, rfl⟩ }
  exact ⟨V, mem_nhds_iff.mpr ⟨φ.source ∩ φ ⁻¹' ball (φ x) (r / 2), fun _ hy ↦ ⟨φ _,
    mem_closedBall.mpr (mem_ball.mp hy.2).le, φ.left_inv hy.1⟩, φ.isOpen_inter_preimage
    isOpen_ball, ⟨mem_chart_source _ x, mem_ball_self (half_pos hr)⟩⟩, ((isCompact_closedBall (φ x)
    (r / 2)).image_of_continuousOn (φ.continuousOn_symm.mono hK_sub)).isClosed, (e.hasCoveringDimLE
    k).mpr (isClosed_closedBall.hasCoveringDimLE (hasCoveringDimLE_euclideanSpace k))⟩
end Topology

namespace Bundle
section ShorteningAndExistence
section CompactBase
open TauCeti
open finiteOrientedGrassmannian (Tautological TautologicalOrthogonal orientedEqualNormLocus
  ambientStabilization continuous_ambientStabilization isClosedEmbedding_ambientStabilization
  mem_range_ambientStabilization_iff orientedFrameSpan proj_orientedFrameSpan
  continuous_orientedFrameSpan isEmbedding_totalSpace_tautological
  isEmbedding_totalSpace_tautologicalOrthogonal)
variable {B : Type*} [PseudoMetricSpace B] [CompactSpace B] {k : ℕ} (hB : HasCoveringDimLE B k)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
include hB
/-- **Unit-complement-section shortening**: over compact pseudometric `B` with `dim B ≤ k < m`,
if `E_σ^⊥` has a nowhere-vanishing section, then `σ` of size `m + 1` is shortenable. -/
theorem isShortenableParsevalFrameField_of_hasNowhereVanishingSection {d : ℕ+} {m : ℕ} (o :
  VectorBundleOrientation F E (Fin d)) (hF : Module.finrank ℝ F = d)
    {σ : Fin (m + 1) → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField F σ) (hkm : k < m)
    (hsec : Bundle.HasNowhereVanishingSection (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m +
      1))) - Module.finrank ℝ F) → ℝ) (fun b ↦ (parsevalComplementProjection F σ b).range)) :
    Bundle.IsShortenableParsevalFrameField F σ := by
  obtain ⟨s, hs_cont, hs_ne⟩ := hsec
  let G := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - Module.finrank ℝ F) → ℝ
  have hs_vec : Continuous fun b ↦ (s b : EuclideanSpace ℝ (Fin (m + 1))) := continuous_snd.comp
    ((isEmbedding_totalSpace_range (𝕜 := ℝ) G (parsevalComplementProjection F σ)).continuous.comp
      hs_cont)
  have hs_vec_ne (b : B) : (s b : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := fun h0 ↦ hs_ne b
    (Subtype.ext h0)
  let τ₀ : C(B, sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := ⟨fun b ↦ ⟨‖(s b : EuclideanSpace
    ℝ (Fin (m + 1)))‖⁻¹ • (s b : EuclideanSpace ℝ (Fin (m + 1))),
        mem_sphere_zero_iff_norm.mpr (by
          simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hs_vec_ne b))])⟩,
      ((hs_vec.norm.inv₀ fun b ↦ norm_ne_zero_iff.mpr (hs_vec_ne b)).smul hs_vec).subtype_mk _⟩
  obtain ⟨c, ⟨H₀⟩⟩ := hB.nullhomotopic_sphere (Nat.succ_lt_succ hkm) τ₀
  have _ : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp <| isPathConnected_sphere
      (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast; omega) 0 zero_le_one
  let eLast : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨EuclideanSpace.single (Fin.last m) 1, by simp⟩
  let γ := PathConnectedSpace.somePath c eLast
  obtain ⟨H⟩ := (ContinuousMap.Homotopic.trans ⟨H₀⟩ ⟨⟨⟨fun p ↦ γ p.1, γ.continuous.comp
    continuous_fst⟩, fun _ ↦ γ.source, fun _ ↦ γ.target⟩⟩ : τ₀.Homotopic (.const B eLast))
  let τ : B × unitInterval → EuclideanSpace ℝ (Fin (m + 1)) := fun q ↦ (H (q.2, q.1)).1
  have hτ_cont : Continuous τ := continuous_subtype_val.comp (H.continuous.comp continuous_swap)
  have hτ_norm (q) : ‖τ q‖ = 1 := norm_eq_of_mem_sphere (H (q.2, q.1))
  have hτ_ne (q) : τ q ≠ 0 := fun h0 ↦ by have := hτ_norm q; simp [h0] at this
  let p (q : B × unitInterval) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m +
    1)) := ContinuousLinearMap.id ℝ _ - (innerSL ℝ (τ q)).smulRight (τ q)
  have hp_cont : Continuous p := continuous_const.sub <| ((ContinuousLinearMap.smulRightL ℝ
    (EuclideanSpace ℝ (Fin (m + 1))) (EuclideanSpace ℝ (Fin (m + 1)))).flip.continuous.comp
    hτ_cont).clm_apply ((innerSL ℝ).continuous.comp hτ_cont)
  have h1 (q) : ⟪τ q, τ q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hτ_norm q, one_pow]
  have hp_range (q) : (p q).range = (ℝ ∙ τ q)ᗮ := by
    ext y; rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    refine ⟨?_, fun hy ↦ ⟨y, by change y - ⟪τ q, y⟫_ℝ • τ q = y; rw [hy, zero_smul, sub_zero]⟩⟩
    rintro ⟨x, rfl⟩; change ⟪τ q, x - ⟪τ q, x⟫_ℝ • τ q⟫_ℝ = 0
    rw [inner_sub_right, inner_smul_right, h1 q, mul_one, sub_self]
  have hp_idem (q) : IsIdempotentElem (p q) := ContinuousLinearMap.ext fun v ↦ by
    change (v - ⟪τ q, v⟫_ℝ • τ q) - ⟪τ q, v - ⟪τ q, v⟫_ℝ • τ q⟫_ℝ • τ q = v - ⟪τ q, v⟫_ℝ • τ q
    rw [inner_sub_right, inner_smul_right, h1 q, mul_one, sub_self, zero_smul, sub_zero]
  have hp_finrank (q) : Nonempty ((Fin m → ℝ) ≃L[ℝ] (p q).range) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq <| by
      have hsum := (ℝ ∙ τ q).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton (hτ_ne q), finrank_euclideanSpace_fin] at hsum
      rw [Module.finrank_fin_fun, hp_range]; omega
  let _ := rangeFiberBundle hp_cont hp_idem hp_finrank
  let _ := rangeVectorBundle hp_cont hp_idem hp_finrank
  obtain ⟨Φ, hΦ_cont, -, hΦ0⟩ := exists_continuousLinearEquiv_cylinder (𝕜 := ℝ)
    (F := Fin m → ℝ) (E := fun q : B × unitInterval ↦ (p q).range)
  have hs_orth (b : B) : τ (b, 0) ∈ (parsevalAnalysisCLM σ b).rangeᗮ := by
    rw [show τ (b, 0) = (τ₀ b).1 from congrArg Subtype.val (H.apply_zero b)]
    exact Submodule.smul_mem _ _ <| by
      rw [← range_bundleComplementProjection (F := F) (parsevalAnalysisCLM σ) b, ←
        parsevalComplementProjection_def]; exact (s b).2
  let ι₀ (b : B) : E b →L[ℝ] (p (b, 0)).range := (parsevalAnalysisCLM σ b).codRestrict (p (b,
    0)).range fun v ↦ by
      rw [hp_range]; exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        ((Submodule.mem_orthogonal _ _).mp (hs_orth b) _ (LinearMap.mem_range_self _ v))
  let Ψ (b : B) (t : unitInterval) : E b →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := ((p (b,
    t)).range).subtypeL.comp ((Φ (b, t)).toContinuousLinearMap.comp (ι₀ b))
  have hΨ_inj (b : B) (t : unitInterval) : Function.Injective (Ψ b t) := Subtype.val_injective.comp
    ((Φ (b, t)).injective.comp fun _ _ hvw ↦ injective_parsevalAnalysisCLM hσ b (congrArg
    Subtype.val hvw))
  have hΨ_cont : Continuous fun v : TotalSpace F E × unitInterval ↦ Ψ v.1.proj v.2 v.1.2 := by
    have h1 : Continuous fun v : TotalSpace F E × unitInterval ↦ TotalSpace.mk' (Fin m → ℝ)
        (E := (fun q : B × unitInterval ↦ (q.1, (0 : unitInterval))) *ᵖ fun q ↦ (p q).range)
        (v.1.proj, v.2) (ι₀ v.1.proj v.1.2) :=
      Bundle.Pullback.continuous_iff.2 ⟨(FiberBundle.continuous_proj F E).comp continuous_fst
        |>.prodMk continuous_snd, (isEmbedding_totalSpace_range (Fin m → ℝ) p).continuous_iff.2 <|
        (((FiberBundle.continuous_proj F E).comp continuous_fst).prodMk continuous_const).prodMk
          ((continuous_parsevalAnalysisCLM hσ.1).comp continuous_fst)⟩
    exact continuous_snd.comp ((isEmbedding_totalSpace_range (Fin m → ℝ) p).continuous.comp
      (hΦ_cont.comp h1))
  let G_map : C(B × unitInterval, finiteOrientedGrassmannian d (m + 1)) := ⟨paramClassifyingMapFun
    o hF Ψ hΨ_inj, continuous_paramClassifyingMapFun o hF Ψ hΨ_cont hΨ_inj⟩
  refine (isShortenableParsevalFrameField_iff_exists_homotopic_ambientStabilization o hF hσ).2 <|
    homotopic_ambientStabilization_of_map G_map (fun b ↦ ?_) fun b ↦ ?_
  · have hb := (VectorBundle.continuousLinearEquivAt ℝ F E b).finrank_eq.trans hF
    let β := ((o b).finOrthonormalBasis d.pos hb).toBasis
    change orientedFrameSpan (injectiveBasisFrame (Ψ b 0) _ β) = parsevalClassifyingMapFun o hF hσ
      b
    rw [parsevalClassifyingMapFun_eq_orientedFrameSpan o hF hσ β
      (Orientation.finOrthonormalBasis_orientation _ _ _)]
    congr 1; ext i j; simp [parsevalBasisFrame, injectiveBasisFrame, Ψ, hΦ0 b, ι₀]
  · have hspan : (G_map (b, 1)).proj.toEuclidean = (Ψ b 1).range := by
      dsimp [G_map, paramClassifyingMapFun]
      rw [proj_orientedFrameSpan, toEuclidean_frameSpan_injectiveBasisFrame]
    rw [hspan, Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    have hmem : Ψ b 1 v ∈ (p (b, 1)).range := Submodule.coe_mem _
    have h1 : τ (b, 1) = EuclideanSpace.single (Fin.last m) 1 :=
      congrArg Subtype.val (H.apply_one b)
    rwa [hp_range (b, 1), h1, Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem

private theorem exists_nowhereVanishingSection_complement_of_coveringDimLE {d : ℕ+} {m : ℕ} (hF :
  Module.finrank ℝ F = d) {σ : Fin (m + 1) → ∀ b, E b} (hσ : Bundle.IsParsevalFrameField F σ) (hdk
  : d + k ≤ m) : Bundle.HasNowhereVanishingSection (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m
  + 1))) - Module.finrank ℝ F) → ℝ)
      (fun b ↦ (parsevalComplementProjection F σ b).range) := by
  let q := Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - Module.finrank ℝ F
  let F' := Fin q → ℝ
  let E' : B → Type _ :=
    fun b ↦ (bundleComplementProjection (F := F) (parsevalAnalysisCLM σ) b).range
  let _ := bundleComplementFiberBundle (F := F) (parsevalAnalysisCLM σ)
    (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
  let _ := bundleComplementVectorBundle (F := F) (parsevalAnalysisCLM σ)
    (continuous_parsevalAnalysisCLM hσ.1) (injective_parsevalAnalysisCLM hσ)
  have hkq : k + 1 ≤ q := by dsimp [q]; rw [finrank_euclideanSpace_fin, hF]; omega
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b : B ↦ (trivializationAt F' E'
    b).baseSet) (fun b ↦ (trivializationAt F' E' b).open_baseSet) fun b _ ↦ mem_iUnion.2 ⟨b,
    mem_baseSet_trivializationAt F' E' b⟩
  let r := t.card; let et := t.equivFin
  let e (j : Fin r) : Trivialization F' (π F' E') := trivializationAt F' E' (et.symm j).1
  obtain ⟨W, -, -, hW_cov, -, hW_cl⟩ := exists_pointFinite_open_closure_subset (fun j ↦ (e
    j).open_baseSet) (pointFinite_of_finite _) (eq_univ_of_forall fun b ↦ by
      obtain ⟨c, hct, hbc⟩ := mem_iUnion₂.mp (ht (mem_univ b))
      exact mem_iUnion.mpr ⟨et ⟨c, hct⟩, by simpa [e] using hbc⟩)
  let K (j : Fin r) : Set B := closure (W j)
  have hK_cov : (⋃ j, K j) = univ := eq_univ_of_forall fun b ↦
    let ⟨j, hj⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ b); mem_iUnion.mpr ⟨j, subset_closure hj⟩
  have hEmb := isEmbedding_totalSpace_range (𝕜 := ℝ) F'
    (bundleComplementProjection (F := F) (parsevalAnalysisCLM σ))
  let S (j : ℕ) : Set B := ⋃ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < j), K i
  have hS_closed (j : ℕ) : IsClosed (S j) := isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
  have hS_step : ∀ j ≤ r, ∃ s : S j → EuclideanSpace ℝ (Fin (m + 1)), Continuous s ∧
      ∀ x : S j, s x ∈ (bundleComplementProjection (F := F) (parsevalAnalysisCLM σ) x.1).range ∧
        ‖s x‖ = 1 := by
    intro j hj; induction j with
    | zero => exact ⟨fun x ↦ False.elim (by simpa [S] using x.2),
        continuous_iff_continuousAt.2 fun x ↦ False.elim (by simpa [S] using x.2),
        fun x ↦ False.elim (by simpa [S] using x.2)⟩
    | succ j ih =>
      obtain ⟨s_prev, hs_cont, hs_mem⟩ := ih (Nat.le_of_succ_le hj)
      let i₀ : Fin r := ⟨j, hj⟩; let A : Set (K i₀) := Subtype.val ⁻¹' S j
      let f_vec (x : A) : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 ((e i₀).continuousLinearEquivAt
        ℝ x.1.1 (hW_cl i₀ x.1.2) ⟨s_prev ⟨x.1.1, x.2⟩, (hs_mem ⟨x.1.1, x.2⟩).1⟩)
      have hf_ne (x : A) : f_vec x ≠ 0 := fun h0 ↦ by
        have hval : s_prev ⟨x.1.1, x.2⟩ = 0 := congrArg Subtype.val <| ((e
          i₀).continuousLinearEquivAt ℝ x.1.1 (hW_cl i₀ x.1.2)).injective ((congrArg WithLp.ofLp
          h0).trans (map_zero _).symm)
        have hn := (hs_mem ⟨x.1.1, x.2⟩).2; rw [hval, norm_zero] at hn; norm_num at hn
      have hf_cont : Continuous f_vec := (PiLp.continuous_toLp 2 _).comp <| continuous_snd.comp <|
        ((e i₀).continuousOn.comp_continuous (hEmb.continuous_iff.2 ((continuous_subtype_val.comp
        continuous_subtype_val).prodMk (hs_cont.comp ((continuous_subtype_val.comp
        continuous_subtype_val).subtype_mk fun x ↦ x.2)))) fun x ↦ (e i₀).mem_source.2 (hW_cl i₀
        x.1.2)).congr fun _ ↦ rfl
      have hKi₀_dim : HasCoveringDimLT (K i₀) q := HasCoveringDimLT.mono hkq
        (isClosed_closure.hasCoveringDimLE hB)
      obtain ⟨G_sph, hG_cont, hG_eq⟩ := hKi₀_dim.exists_continuous_sphere_extension ((hS_closed
        j).preimage continuous_subtype_val) (((hf_cont.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr
        (hf_ne x)).smul hf_cont).subtype_mk
          fun x ↦ mem_sphere_zero_iff_norm.mpr (by
            simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf_ne x))]))
      let u_raw (x : K i₀) : E' x.1 := (e i₀).symmL ℝ x.1 (WithLp.ofLp (G_sph x).1)
      have hu_raw_tot : Continuous fun x : K i₀ ↦ TotalSpace.mk' F' x.1 (u_raw x) := ((e
        i₀).continuousOn_symm.comp_continuous (continuous_subtype_val.prodMk ((PiLp.continuous_ofLp
        2 _).comp (continuous_subtype_val.comp hG_cont))) fun x ↦ ⟨hW_cl i₀ x.2, mem_univ _⟩).congr
        fun x ↦
            TotalSpace.ext rfl (heq_of_eq ((e i₀).symmL_apply (R := ℝ) (hW_cl i₀ x.2) _).symm)
      have hu_raw_cont : Continuous fun x : K i₀ ↦ (u_raw x : EuclideanSpace ℝ (Fin (m + 1))) :=
        continuous_snd.comp (hEmb.continuous.comp hu_raw_tot)
      have hu_raw_ne (x : K i₀) : (u_raw x : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := fun h0 ↦ by
        have hux : u_raw x = 0 := Subtype.ext (h0.trans (ZeroMemClass.coe_zero _).symm)
        have hsymm : (e i₀).continuousLinearEquivAt ℝ x.1 (hW_cl i₀ x.2) (u_raw x) = 0 := by
          rw [hux, map_zero]
        have hsymm' : (e i₀).continuousLinearEquivAt ℝ x.1 (hW_cl i₀ x.2) (((e
          i₀).continuousLinearEquivAt ℝ x.1 (hW_cl i₀ x.2)).symm
              (WithLp.ofLp (G_sph x).1)) = 0 := by
          rwa [(e i₀).symm_continuousLinearEquivAt_eq (hW_cl i₀ x.2)]
        rw [ContinuousLinearEquiv.apply_symm_apply] at hsymm'
        have hGn := norm_eq_of_mem_sphere (G_sph x)
        have hG0 : (G_sph x : EuclideanSpace ℝ (Fin q)) = 0 := by ext r; exact congrFun hsymm' r
        rw [hG0, norm_zero] at hGn; norm_num at hGn
      let u_norm (x : K i₀) : EuclideanSpace ℝ (Fin (m + 1)) := ‖(u_raw x : EuclideanSpace ℝ (Fin
        (m + 1)))‖⁻¹ • (u_raw x : EuclideanSpace ℝ (Fin (m + 1)))
      have hu_norm_cont : Continuous u_norm := (hu_raw_cont.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr
        (hu_raw_ne x)).smul hu_raw_cont
      have h_agree (b : B) (hbS : b ∈ S j) (hbK : b ∈ K i₀) :
          u_norm ⟨b, hbK⟩ = s_prev ⟨b, hbS⟩ := by
        have h1 : u_raw ⟨b, hbK⟩ =
            ‖f_vec ⟨⟨b, hbK⟩, hbS⟩‖⁻¹ • ⟨s_prev ⟨b, hbS⟩, (hs_mem ⟨b, hbS⟩).1⟩ := by
          dsimp [u_raw]; rw [congrArg Subtype.val (hG_eq ⟨⟨b, hbK⟩, hbS⟩)]
          change (e i₀).symmL ℝ b (‖f_vec ⟨⟨b, hbK⟩, hbS⟩‖⁻¹ • (e i₀).continuousLinearEquivAt ℝ b
            (hW_cl i₀ hbK) _) = _
          rw [map_smul, ← (e i₀).symm_continuousLinearEquivAt_eq (hW_cl i₀ hbK),
            ContinuousLinearEquiv.symm_apply_apply]
        have hu_eq : (u_raw ⟨b, hbK⟩ : EuclideanSpace ℝ (Fin (m + 1))) =
            ‖f_vec ⟨⟨b, hbK⟩, hbS⟩‖⁻¹ • s_prev ⟨b, hbS⟩ := congrArg Subtype.val h1
        dsimp [u_norm]; rw [hu_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          (hs_mem ⟨b, hbS⟩).2, mul_one, smul_smul, inv_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr
          (hf_ne ⟨⟨b, hbK⟩, hbS⟩)), one_smul]
      classical
      let s_ext (b : B) := if hb : b ∈ S j then s_prev ⟨b, hb⟩ else if hb' : b ∈ K i₀ then u_norm
        ⟨b, hb'⟩ else 0
      have hS_succ : S (j + 1) = S j ∪ K i₀ := by
        ext b; simp only [S, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
          mem_union]; refine ⟨?_, ?_⟩
        · rintro ⟨i, hi, h⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | heq
          · exact Or.inl ⟨i, hl, h⟩
          · exact Or.inr ((Fin.ext heq : i = i₀) ▸ h)
        · rintro (⟨i, hi, h⟩ | h)
          · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
          · exact ⟨i₀, Nat.lt_succ_self j, h⟩
      have hOn_union : ContinuousOn s_ext (S (j + 1)) := hS_succ ▸ ContinuousOn.union_of_isClosed
        (continuousOn_iff_continuous_domRestrict.2 (hs_cont.congr fun b ↦ by
          simp only [domRestrict_apply, s_ext, dite_eq_left b.2]))
        (continuousOn_iff_continuous_domRestrict.2 (hu_norm_cont.congr fun b ↦ by
          by_cases hbS : b.1 ∈ S j
          · simp [domRestrict_apply, s_ext, hbS, h_agree b.1 hbS b.2]
          · simp [domRestrict_apply, s_ext, hbS, b.2])) (hS_closed j) isClosed_closure
      refine ⟨(S (j + 1)).domRestrict s_ext, continuousOn_iff_continuous_domRestrict.mp hOn_union,
        fun x ↦ ?_⟩
      by_cases hxS : x.1 ∈ S j
      · simpa [domRestrict_apply, s_ext, hxS] using hs_mem ⟨x.1, hxS⟩
      · have hxK : x.1 ∈ K i₀ := (hS_succ.subset x.2).resolve_left hxS
        simp only [domRestrict_apply, s_ext, hxS, ↓reduceDIte, hxK, u_norm]
        exact ⟨Submodule.smul_mem _ _ (u_raw ⟨x.1, hxK⟩).2, by
          simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_raw_ne ⟨x.1, hxK⟩))]⟩
  obtain ⟨s_all, hs_cont, hs_mem⟩ := hS_step r le_rfl
  have hSr : S r = univ := eq_univ_of_forall fun b ↦
    let ⟨i, hi⟩ := mem_iUnion.mp (hK_cov ▸ mem_univ b)
    mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, hi⟩
  refine ⟨fun b ↦ ⟨s_all ⟨b, hSr ▸ mem_univ b⟩, (hs_mem ⟨b, hSr ▸ mem_univ b⟩).1⟩,
    hEmb.continuous_iff.2 (continuous_id.prodMk (hs_cont.comp (continuous_id.subtype_mk _))), fun b
    h0 ↦ ?_⟩
  have h0' : s_all ⟨b, hSr ▸ mem_univ b⟩ = 0 := congrArg Subtype.val h0
  have hn := (hs_mem ⟨b, hSr ▸ mem_univ b⟩).2; rw [h0', norm_zero] at hn; norm_num at hn

/-- **Unconditional existence of Parseval frame fields (`thm:parseval_frames_exist`)**: over a
compact pseudometric space `B` with `HasCoveringDimLE B k`, every oriented rank-`d` (`d : ℕ+`)
Riemannian vector bundle `E → B` admits a Parseval frame field of size `n` for every `n ≥ d + k`. -/
theorem exists_parsevalFrameField_of_le {d : ℕ+} (o : VectorBundleOrientation F E (Fin d)) (hF :
  Module.finrank ℝ F = d) {n : ℕ} (hn : d + k ≤ n) :
    ∃ σ : Fin n → ∀ b, E b, Bundle.IsParsevalFrameField F σ := by
  obtain ⟨N₀, j₀, hj₀_cont, hj₀_inj⟩ :=
    exists_continuous_injective_fin_of_compactSpace (𝕜 := ℝ) (F := F) (E := E)
  let N := max N₀ n
  let extCLM : (Fin N₀ → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) := (WithLp.linearEquiv 2 ℝ (Fin N →
    ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Function.ExtendByZero.continuousLinearMap ℝ ℝ (Fin.castLE (le_max_left N₀ n)))
  have hext_inj : Function.Injective extCLM := fun x y h ↦ by
    ext i; simpa [extCLM, Function.ExtendByZero.continuousLinearMap_apply, (Fin.castLE_injective
      (le_max_left N₀ n)).extend_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v (Fin.castLE (le_max_left N₀ n) i)) h
  obtain ⟨σ₀, hσ₀_cont, hσ₀_p, -, -⟩ := exists_parsevalFrameField_param (P := Unit) hF (fun b _ ↦
    extCLM.comp (j₀ b)) ((extCLM.continuous.comp hj₀_cont).comp continuous_fst) (fun b _ ↦
    hext_inj.comp (hj₀_inj b))
  have hσN : Bundle.IsParsevalFrameField F (fun i b ↦ σ₀ i b ()) := ⟨fun i ↦ (hσ₀_cont i).comp
    (continuous_id.prodMk continuous_const), fun b ↦ hσ₀_p b ()⟩
  have castFrame {a b : ℕ} (hab : a = b) {σ : Fin a → ∀ x, E x} (hσ : Bundle.IsParsevalFrameField F
    σ) : Bundle.IsParsevalFrameField F (fun i : Fin b ↦ σ (i.cast hab.symm)) := ⟨fun _ ↦ hσ.1 _,
    fun x v ↦ (Fintype.sum_equiv (finCongr hab.symm) (fun i : Fin b ↦ ‖⟪σ (i.cast hab.symm) x,
    v⟫_ℝ‖ ^ 2) (fun i : Fin a ↦ ‖⟪σ i x, v⟫_ℝ‖ ^ 2) fun _ ↦ rfl).trans
    ((FiniteFrame.isParseval_iff.mp (hσ.2 x)) v)⟩
  have hstep : ∀ t : ℕ, n + t ≤ N →
      ∃ σ : Fin (N - t) → ∀ b, E b, Bundle.IsParsevalFrameField F σ := by
    intro t; induction t with
    | zero => exact fun _ ↦ ⟨_, castFrame (Nat.sub_zero N).symm hσN⟩
    | succ t ih =>
      intro hNt; obtain ⟨σ', hσ'⟩ := ih (by omega)
      have hσ'' := castFrame (Nat.sub_add_cancel (by omega : 1 ≤ N - t)).symm hσ'
      obtain ⟨τ, hτ⟩ := (isShortenableParsevalFrameField_of_hasNowhereVanishingSection hB o hF hσ''
        (lt_of_lt_of_le (Nat.lt_add_of_pos_left d.pos) (by omega))
        (exists_nowhereVanishingSection_complement_of_coveringDimLE hB hF hσ''
          (by omega))).exists_parsevalFrameField_pred
      exact ⟨_, castFrame (by omega) hτ⟩
  obtain ⟨τ, hτ⟩ := hstep (N - n) (by omega)
  exact ⟨_, castFrame (Nat.sub_sub_self (le_max_right N₀ n)) hτ⟩
end CompactBase
end ShorteningAndExistence

/-! ### 5. Concrete `[Nontrivial]` witnesses over `Circle` -/

section CircleWitnesses
private lemma continuous_circleTrivial_const (v : EuclideanSpace ℝ (Fin 1)) : Continuous fun b :
  Circle ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) b v := (Bundle.Trivial.homeomorphProd Circle
  (EuclideanSpace ℝ (Fin 1))).symm.continuous.comp (continuous_id.prodMk continuous_const)

/-- Constant unit Parseval frame field of size `1` on `Bundle.Trivial Circle ℝ^1`. -/
def circleConstParsevalFrame : Fin 1 → ∀ x : Circle, Bundle.Trivial Circle (EuclideanSpace ℝ (Fin
  1)) x := fun _ _ ↦ EuclideanSpace.single 0 1

/-- `Bundle.circleConstParsevalFrame` is an equal-norm Parseval frame field over `Circle`. -/
theorem isEqualNormParsevalFrameField_circleConst : IsEqualNormParsevalFrameField (EuclideanSpace ℝ
  (Fin 1)) circleConstParsevalFrame := ⟨⟨fun _ ↦ continuous_circleTrivial_const _, fun _ v ↦ by
    simp [circleConstParsevalFrame, EuclideanSpace.inner_single_left, PiLp.norm_sq_eq_of_L2]⟩,
    fun _ i j ↦ by simp [Subsingleton.elim i j]⟩

/-- Scaled constant frame field of size `1` (with norm `2`) on `Bundle.Trivial Circle ℝ^1`. -/
def circleScaledFrame : Fin 1 → ∀ x : Circle, Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 1)) x :=
  fun _ _ ↦ (2 : ℝ) • EuclideanSpace.single 0 1

/-- `Bundle.circleScaledFrame` is a continuous frame field with frame bounds `(4, 4)`. -/
theorem isFrameField_circleScaled : IsFrameField (EuclideanSpace ℝ (Fin 1)) circleScaledFrame := by
  refine ⟨fun _ ↦ continuous_circleTrivial_const _, fun _ ↦ ⟨4, 4, by norm_num, le_rfl, fun v ↦ ?_⟩⟩
  rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 1 ↦ ℝ) v]
  simp [circleScaledFrame, inner_smul_left, EuclideanSpace.inner_single_left, mul_pow]; norm_num

/-- `Bundle.circleScaledFrame` is not a Parseval frame field. -/
theorem not_isParsevalFrameField_circleScaled :
    ¬ IsParsevalFrameField (EuclideanSpace ℝ (Fin 1)) circleScaledFrame := by
  intro h; have hp := (FiniteFrame.isParseval_iff.mp (h.2 1)) (EuclideanSpace.single 0 1)
  simp [circleScaledFrame, inner_smul_left] at hp; norm_num at hp

/-- Zero frame field of size `1` on `Bundle.Trivial Circle ℝ^1`. -/
def circleZeroFrame :
    Fin 1 → ∀ x : Circle, Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 1)) x := fun _ _ ↦ 0

/-- `Bundle.circleZeroFrame` is not a frame field. -/
theorem not_isFrameField_circleZero :
    ¬ IsFrameField (EuclideanSpace ℝ (Fin 1)) circleZeroFrame := by
  rintro ⟨_, h⟩; obtain ⟨A, _, hA, _, hb⟩ := h 1
  have h0 := (hb (EuclideanSpace.single 0 1)).1; simp [circleZeroFrame] at h0; linarith

/-- Unequal-norm Parseval frame field `(e₀, 0)` of size `2` on `Bundle.Trivial Circle ℝ^1`. -/
def circleUnequalParsevalFrame : Fin 2 → ∀ x : Circle, Bundle.Trivial Circle (EuclideanSpace ℝ (Fin
  1)) x := fun i _ ↦ if i = 0 then EuclideanSpace.single 0 1 else 0

/-- `Bundle.circleUnequalParsevalFrame` is a Parseval frame field over `Circle`. -/
theorem isParsevalFrameField_circleUnequal : IsParsevalFrameField (EuclideanSpace ℝ (Fin 1))
  circleUnequalParsevalFrame := ⟨fun i ↦ continuous_circleTrivial_const (if i = 0 then
  EuclideanSpace.single 0 1 else 0),
    fun _ v ↦ by simp [circleUnequalParsevalFrame, Fin.sum_univ_two,
      EuclideanSpace.inner_single_left, PiLp.norm_sq_eq_of_L2]⟩

/-- `Bundle.circleUnequalParsevalFrame` is not equal-norm. -/
theorem not_isEqualNormParsevalFrameField_circleUnequal :
    ¬ IsEqualNormParsevalFrameField (EuclideanSpace ℝ (Fin 1)) circleUnequalParsevalFrame := by
  intro h; have heq := h.2 1 0 1; simp [circleUnequalParsevalFrame] at heq

/-- `Bundle.circleUnequalParsevalFrame` already has vanishing last section, hence is shortenable. -/
theorem isShortenableParsevalFrameField_circleUnequal : IsShortenableParsevalFrameField
  (EuclideanSpace ℝ (Fin 1)) circleUnequalParsevalFrame := ⟨fun i p ↦ circleUnequalParsevalFrame i
  p.1, fun i ↦ (isParsevalFrameField_circleUnequal.1 i).comp continuous_fst, fun p ↦
  isParsevalFrameField_circleUnequal.2 p.1, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Bundle.circleConstParsevalFrame` of size `1` on `Circle` cannot be shortened to size `0`. -/
theorem not_isShortenableParsevalFrameField_circleConst :
    ¬ IsShortenableParsevalFrameField (EuclideanSpace ℝ (Fin 1)) circleConstParsevalFrame := by
  intro h; obtain ⟨τ, hτ⟩ := h.exists_parsevalFrameField_pred
  have hp := (FiniteFrame.isParseval_iff.mp (hτ.2 1)) (EuclideanSpace.single 0 1); simp at hp
end CircleWitnesses
end Bundle
