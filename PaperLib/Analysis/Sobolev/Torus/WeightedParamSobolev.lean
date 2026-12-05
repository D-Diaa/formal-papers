module

public import PaperLib.Analysis.Sobolev.Torus.FrequencyProjectors
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Parameter-Weighted Banach-Scale Spaces on Torus Sobolev Scales

This module extends `PaperLib.Analysis.Sobolev.Torus.FrequencyProjectors` with generic
parameter-weighted Banach-scale spaces $W^{q, \infty, \gamma}(\mathcal{O}, E_s)$ over contractive
real normed scales:

1. The typeclass `WeightedSobolev.NormedScale E` for contractive real normed scales
   `(E s)_{s ∈ ℝ}` with coherent embeddings `incl : s₁ ≤ s₂ → E s₂ →L[ℝ] E s₁`, instantiated
   for `UnitAddTorus.RealFracSobolev ι` and `UnitAddTorus.FracSobolev ι`.
2. Parameter-weighted regularity `WeightedSobolev.IsParamWeighted`, component norms
   `WeightedSobolev.paramWeightedTermNorm`, total norm `WeightedSobolev.paramWeightedNorm`, and the
   bundled seminormed space `WeightedSobolev.ParamWeightedSpace` with contractive inclusion
   `ParamWeightedSpace.toLower`.
3. General scale-morphism transfer theorems (`comp_scaleIsometry`, `comp_scaleCLM`,
   `comp_scaleCLM_sub`) and quantitative parameter-weighted bounds for torus translation
   (`paramWeightedNorm_phaseTranslate`), isotropic smoothing/remainder projectors
   (`paramWeightedNorm_freqBallProjSmooth_le`, `paramWeightedNorm_freqBallProjComplRem_le`), and
   product-slice projectors (`paramWeightedNorm_sliceProjN_le`,
   `paramWeightedNorm_sliceProjNComplRem_le`, `paramWeightedNorm_sliceProjNSmoothOfEmpty_le`).
4. Constant and linear families, positivity, and unboundedness results on `ParamWeightedSpace`.

## Main declarations

* `WeightedSobolev.NormedScale`, `WeightedSobolev.instNormedScaleRealFracSobolev`,
  `WeightedSobolev.instNormedScaleFracSobolev`, `WeightedSobolev.scaleSlice`.
* `WeightedSobolev.IsParamWeighted`, `WeightedSobolev.paramWeightedTermNorm`,
  `WeightedSobolev.paramWeightedNorm`, `WeightedSobolev.ParamWeightedSpace`,
  `WeightedSobolev.ParamWeightedSpace.toLower`.
* `WeightedSobolev.paramWeightedNorm_add_le`, `WeightedSobolev.paramWeightedNorm_smul`,
  `WeightedSobolev.paramWeightedNorm_mono_order`,
  `WeightedSobolev.paramWeightedNorm_mono_subset`,
  `WeightedSobolev.paramWeightedNorm_mono_gamma`,
  `WeightedSobolev.norm_apply_le_paramWeightedNorm`,
  `WeightedSobolev.eqOn_zero_of_paramWeightedNorm_eq_zero`.
* `WeightedSobolev.IsParamWeighted.comp_scaleIsometry`,
  `WeightedSobolev.paramWeightedNorm_comp_scaleIsometry`,
  `WeightedSobolev.paramWeightedNorm_comp_scaleCLM_le`,
  `WeightedSobolev.paramWeightedNorm_comp_scaleCLM_sub_le`.
* `WeightedSobolev.paramWeightedNorm_phaseTranslate`,
  `WeightedSobolev.paramWeightedNorm_freqBallProjSmooth_le`,
  `WeightedSobolev.paramWeightedNorm_freqBallProjComplRem_le`,
  `WeightedSobolev.paramWeightedNorm_sliceProjN_le`,
  `WeightedSobolev.paramWeightedNorm_sliceProjNComplRem_le`,
  `WeightedSobolev.paramWeightedNorm_sliceProjNSmoothOfEmpty_le`.
* `WeightedSobolev.isParamWeighted_const`, `WeightedSobolev.paramWeightedNorm_const`,
  `WeightedSobolev.isParamWeighted_linearSmul`,
  `WeightedSobolev.exists_pos_norm_paramWeightedSpace`,
  `WeightedSobolev.exists_nontrivial_paramWeightedSpace`,
  `WeightedSobolev.not_isParamWeighted_of_unbounded`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Pointwise Real

namespace WeightedSobolev

/-! ### 1. Contractive Real Normed Scales -/

section ScaleClass

/-- **Contractive real normed scale** `(E s)_{s ∈ ℝ}` equipped with coherent continuous linear
inclusions `incl : s₁ ≤ s₂ → E s₂ →L[ℝ] E s₁`. -/
class NormedScale (E : ℝ → Type*)
    [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)] where
  /-- Continuous contractive embedding `E s₂ →L[ℝ] E s₁` for `s₁ ≤ s₂`. -/
  incl : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → E s₂ →L[ℝ] E s₁
  /-- Contractivity of `incl`. -/
  norm_incl_le : ∀ {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : E s₂), ‖incl h u‖ ≤ ‖u‖
  /-- Identity law at equal regularity orders. -/
  incl_refl : ∀ {s : ℝ} (u : E s), incl le_rfl u = u
  /-- Transitivity across ordered regularity levels. -/
  incl_trans : ∀ {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃) (u : E s₃),
    incl h₁ (incl h₂ u) = incl (h₁.trans h₂) u

private lemma norm_incl_of_eq {E : ℝ → Type*} [∀ s, NormedAddCommGroup (E s)]
    [∀ s, NormedSpace ℝ (E s)] [NormedScale E] {s₁ s₂ : ℝ} (heq : s₁ = s₂) (h : s₁ ≤ s₂)
    (u : E s₂) : ‖NormedScale.incl h u‖ = ‖u‖ := by
  have hle : ‖NormedScale.incl h u‖ ≤ ‖u‖ := NormedScale.norm_incl_le h u
  have hge : ‖u‖ ≤ ‖NormedScale.incl h u‖ := by
    have hback := NormedScale.norm_incl_le (le_of_eq heq.symm) (NormedScale.incl h u)
    rw [NormedScale.incl_trans, NormedScale.incl_refl] at hback; exact hback
  exact le_antisymm hle hge

/-- `UnitAddTorus.RealFracSobolev ι` forms a `NormedScale` via `toLower`. -/
instance instNormedScaleRealFracSobolev (ι : Type*) [Fintype ι] :
    NormedScale (UnitAddTorus.RealFracSobolev ι) where
  incl h := UnitAddTorus.RealFracSobolev.toLower h
  norm_incl_le h u := UnitAddTorus.RealFracSobolev.norm_toLower_le h u
  incl_refl u := UnitAddTorus.RealFracSobolev.toLower_refl u
  incl_trans h₁ h₂ u := UnitAddTorus.RealFracSobolev.toLower_toLower h₁ h₂ u

/-- `UnitAddTorus.FracSobolev ι` forms a `NormedScale` via `toLower` restricted to `ℝ`. -/
instance instNormedScaleFracSobolev (ι : Type*) [Fintype ι] :
    NormedScale (UnitAddTorus.FracSobolev ι) where
  incl h := (UnitAddTorus.FracSobolev.toLower h).restrictScalars ℝ
  norm_incl_le h u := UnitAddTorus.FracSobolev.norm_toLower_le h u
  incl_refl u := UnitAddTorus.FracSobolev.toLower_refl u
  incl_trans h₁ h₂ u := UnitAddTorus.FracSobolev.toLower_toLower h₁ h₂ u

variable {P : Type*} {E : ℝ → Type*}
  [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)] [NormedScale E]

/-- Composition of `f : P → E s` with the scale inclusion into `E (s - k)`. -/
def scaleSlice {s : ℝ} (f : P → E s) (k : ℕ) (μ : P) : E (s - k) :=
  NormedScale.incl (sub_le_self s (Nat.cast_nonneg k)) (f μ)

/-- Definitional unfolding of `scaleSlice`. -/
theorem scaleSlice_def {s : ℝ} (f : P → E s) (k : ℕ) :
    scaleSlice f k = fun μ ↦ NormedScale.incl (sub_le_self s (Nat.cast_nonneg k)) (f μ) := by rfl

/-- Evaluation formula for `scaleSlice`. -/
@[simp, grind =]
theorem scaleSlice_apply {s : ℝ} (f : P → E s) (k : ℕ) (μ : P) :
    scaleSlice f k μ = NormedScale.incl (sub_le_self s (Nat.cast_nonneg k)) (f μ) := by rfl

@[simp] theorem scaleSlice_zero {s : ℝ} (k : ℕ) : scaleSlice (0 : P → E s) k = 0 := by
  ext μ; simp only [scaleSlice_apply, Pi.zero_apply, map_zero]

@[simp] theorem scaleSlice_add {s : ℝ} (f g : P → E s) (k : ℕ) :
    scaleSlice (f + g) k = scaleSlice f k + scaleSlice g k := by
  ext μ; simp only [scaleSlice_apply, Pi.add_apply, map_add]

@[simp] theorem scaleSlice_neg {s : ℝ} (f : P → E s) (k : ℕ) :
    scaleSlice (-f) k = -scaleSlice f k := by
  ext μ; simp only [scaleSlice_apply, Pi.neg_apply, map_neg]

@[simp] theorem scaleSlice_sub {s : ℝ} (f g : P → E s) (k : ℕ) :
    scaleSlice (f - g) k = scaleSlice f k - scaleSlice g k := by
  ext μ; simp only [scaleSlice_apply, Pi.sub_apply, map_sub]

@[simp] theorem scaleSlice_smul {s : ℝ} (c : ℝ) (f : P → E s) (k : ℕ) :
    scaleSlice (c • f) k = c • scaleSlice f k := by
  ext μ; simp only [scaleSlice_apply, Pi.smul_apply, map_smul]

end ScaleClass

/-! ### 2. Parameter-Weighted Regularity and Norm Properties -/

section ParamNorm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : ℝ → Type*} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)] [NormedScale E]

/-- **Parameter-weighted Sobolev membership predicate** `W^{q, ∞, γ}(O, E_s)`. -/
def IsParamWeighted (q : ℕ) (s γ : ℝ) (O : Set P) (f : P → E s) : Prop :=
  (∀ k ≤ q, ContDiffOn ℝ k (scaleSlice f k) O) ∧
    ∀ k ≤ q, BddAbove ((fun μ ↦ γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice f k) μ‖) '' O)

/-- Definitional unfolding of `IsParamWeighted`. -/
theorem isParamWeighted_def (q : ℕ) (s γ : ℝ) (O : Set P) (f : P → E s) :
    IsParamWeighted q s γ O f ↔
      (∀ k ≤ q, ContDiffOn ℝ k (scaleSlice f k) O) ∧
        ∀ k ≤ q, BddAbove ((fun μ ↦ γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice f k) μ‖) '' O) := by
  rfl

/-- Characterization of `IsParamWeighted`. -/
theorem isParamWeighted_iff (q : ℕ) (s γ : ℝ) (O : Set P) (f : P → E s) :
    IsParamWeighted q s γ O f ↔
      (∀ k ≤ q, ContDiffOn ℝ k (scaleSlice f k) O) ∧
        ∀ k ≤ q, BddAbove ((fun μ ↦ γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice f k) μ‖) '' O) := by
  rfl

/-- Order-`k` component of the `W^{q, ∞, γ}(O, E_s)` norm. -/
def paramWeightedTermNorm (s γ : ℝ) (O : Set P) (f : P → E s) (k : ℕ) : ℝ :=
  sSup ((fun μ ↦ γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice f k) μ‖) '' O)

/-- Definitional unfolding of `paramWeightedTermNorm`. -/
theorem paramWeightedTermNorm_def (s γ : ℝ) (O : Set P) (f : P → E s) (k : ℕ) :
    paramWeightedTermNorm s γ O f k =
      sSup ((fun μ ↦ γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice f k) μ‖) '' O) := by rfl

/-- Evaluation formula for `paramWeightedTermNorm`. -/
theorem paramWeightedTermNorm_apply (s γ : ℝ) (O : Set P) (f : P → E s) (k : ℕ) :
    paramWeightedTermNorm s γ O f k =
      sSup ((fun μ ↦ γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice f k) μ‖) '' O) := by rfl

/-- **Parameter-weighted norm** on `W^{q, ∞, γ}(O, E_s)`. -/
def paramWeightedNorm (q : ℕ) (s γ : ℝ) (O : Set P) (f : P → E s) : ℝ :=
  ∑ k ∈ Finset.range (q + 1), paramWeightedTermNorm s γ O f k

/-- Definitional unfolding of `paramWeightedNorm`. -/
theorem paramWeightedNorm_def (q : ℕ) (s γ : ℝ) (O : Set P) (f : P → E s) :
    paramWeightedNorm q s γ O f =
      ∑ k ∈ Finset.range (q + 1), paramWeightedTermNorm s γ O f k := by rfl

/-- Evaluation formula for `paramWeightedNorm`. -/
theorem paramWeightedNorm_apply (q : ℕ) (s γ : ℝ) (O : Set P) (f : P → E s) :
    paramWeightedNorm q s γ O f =
      ∑ k ∈ Finset.range (q + 1), paramWeightedTermNorm s γ O f k := by rfl

private lemma paramWeightedTermNorm_nonneg {s γ : ℝ} (hγ : 0 ≤ γ) (O : Set P) (f : P → E s)
    (k : ℕ) : 0 ≤ paramWeightedTermNorm s γ O f k := by
  rw [paramWeightedTermNorm_def]
  exact Real.sSup_nonneg <| by
    rintro _ ⟨μ, _, rfl⟩; exact mul_nonneg (pow_nonneg hγ k) (norm_nonneg _)

/-- Nonnegativity of `paramWeightedNorm` when `0 ≤ γ`. -/
theorem paramWeightedNorm_nonneg (q : ℕ) (s : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (O : Set P) (f : P → E s) :
    0 ≤ paramWeightedNorm q s γ O f :=
  Finset.sum_nonneg fun k _ ↦ paramWeightedTermNorm_nonneg hγ O f k

private lemma term_le_sSup_zero {s γ : ℝ} (O : Set P) (f : P → E s) (k : ℕ)
    (hzero : ∀ μ ∈ O, γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice f k) μ‖ = 0) :
    paramWeightedTermNorm s γ O f k = 0 := by
  rw [paramWeightedTermNorm_def]
  rcases Set.eq_empty_or_nonempty O with rfl | ⟨μ₀, hμ₀⟩
  · simp
  · refine le_antisymm (csSup_le (Set.image_nonempty.2 ⟨μ₀, hμ₀⟩) ?_) ?_
    · rintro _ ⟨μ, hμ, rfl⟩; exact (hzero μ hμ).le
    · exact le_csSup ⟨0, by rintro _ ⟨μ, hμ, rfl⟩; exact (hzero μ hμ).le⟩
        ⟨μ₀, hμ₀, hzero μ₀ hμ₀⟩

theorem isParamWeighted_zero (q : ℕ) (s γ : ℝ) (O : Set P) :
    IsParamWeighted q s γ O (0 : P → E s) := by
  refine ⟨fun k _ ↦ ?_, fun k _ ↦ ⟨0, by
    rintro _ ⟨μ, _, rfl⟩; simp [scaleSlice_zero, iteratedFDeriv_zero]⟩⟩
  rw [scaleSlice_zero]; exact contDiffOn_const

theorem paramWeightedNorm_zero (q : ℕ) (s γ : ℝ) (O : Set P) :
    paramWeightedNorm q s γ O (0 : P → E s) = 0 := by
  rw [paramWeightedNorm_def]
  exact Finset.sum_eq_zero fun k _ ↦ term_le_sSup_zero O 0 k fun μ _ ↦ by
    simp [scaleSlice_zero, iteratedFDeriv_zero]

theorem IsParamWeighted.neg {q : ℕ} {s γ : ℝ} {O : Set P} {f : P → E s}
    (hf : IsParamWeighted q s γ O f) : IsParamWeighted q s γ O (-f) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [scaleSlice_neg]; exact (hf.1 k hk).neg
  · obtain ⟨B, hB⟩ := hf.2 k hk
    refine ⟨B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    dsimp only
    rw [scaleSlice_neg, iteratedFDeriv_neg_apply, norm_neg]
    exact hB ⟨μ, hμ, rfl⟩

theorem paramWeightedNorm_neg (q : ℕ) (s γ : ℝ) (O : Set P) (f : P → E s) :
    paramWeightedNorm q s γ O (-f) = paramWeightedNorm q s γ O f := by
  rw [paramWeightedNorm_def, paramWeightedNorm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [paramWeightedTermNorm_def, paramWeightedTermNorm_def]
  congr 1; ext x; simp only [Set.mem_image, scaleSlice_neg, iteratedFDeriv_neg_apply, norm_neg]

private lemma term_add_le {q : ℕ} {s γ : ℝ} {O : Set P} (hO : IsOpen O) (hγ : 0 ≤ γ)
    {f g : P → E s} (hf : IsParamWeighted q s γ O f) (hg : IsParamWeighted q s γ O g)
    {k : ℕ} (hk : k ≤ q) {μ : P} (hμ : μ ∈ O) :
    γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice (f + g) k) μ‖ ≤
      γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice f k) μ‖ +
        γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice g k) μ‖ := by
  have hcf := (hf.1 k hk).contDiffAt (hO.mem_nhds hμ)
  have hcg := (hg.1 k hk).contDiffAt (hO.mem_nhds hμ)
  rw [scaleSlice_add, iteratedFDeriv_add_apply hcf hcg, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hγ k)

theorem IsParamWeighted.add {q : ℕ} {s γ : ℝ} {O : Set P} (hO : IsOpen O) (hγ : 0 ≤ γ)
    {f g : P → E s} (hf : IsParamWeighted q s γ O f) (hg : IsParamWeighted q s γ O g) :
    IsParamWeighted q s γ O (f + g) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [scaleSlice_add]; exact (hf.1 k hk).add (hg.1 k hk)
  · obtain ⟨Bf, hBf⟩ := hf.2 k hk; obtain ⟨Bg, hBg⟩ := hg.2 k hk
    refine ⟨Bf + Bg, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact (term_add_le hO hγ hf hg hk hμ).trans
      (add_le_add (hBf ⟨μ, hμ, rfl⟩) (hBg ⟨μ, hμ, rfl⟩))

theorem IsParamWeighted.sub {q : ℕ} {s γ : ℝ} {O : Set P} (hO : IsOpen O) (hγ : 0 ≤ γ)
    {f g : P → E s} (hf : IsParamWeighted q s γ O f) (hg : IsParamWeighted q s γ O g) :
    IsParamWeighted q s γ O (f - g) := by rw [sub_eq_add_neg]; exact hf.add hO hγ hg.neg

/-- Triangle inequality for `paramWeightedNorm` on open sets `O` when `0 ≤ γ`. -/
theorem paramWeightedNorm_add_le {q : ℕ} {s γ : ℝ} {O : Set P} (hO : IsOpen O) (hγ : 0 ≤ γ)
    {f g : P → E s} (hf : IsParamWeighted q s γ O f) (hg : IsParamWeighted q s γ O g) :
    paramWeightedNorm q s γ O (f + g) ≤
      paramWeightedNorm q s γ O f + paramWeightedNorm q s γ O g := by
  rw [paramWeightedNorm_def, paramWeightedNorm_def, paramWeightedNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' : k ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rcases Set.eq_empty_or_nonempty O with rfl | ⟨μ₀, hμ₀⟩
  · simp [paramWeightedTermNorm_def]
  · rw [paramWeightedTermNorm_def]
    refine csSup_le (Set.image_nonempty.2 ⟨μ₀, hμ₀⟩) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact (term_add_le hO hγ hf hg hk' hμ).trans
      (add_le_add (le_csSup (hf.2 k hk') ⟨μ, hμ, rfl⟩) (le_csSup (hg.2 k hk') ⟨μ, hμ, rfl⟩))

theorem IsParamWeighted.smul {q : ℕ} {s γ : ℝ} {O : Set P} (hO : IsOpen O) (c : ℝ)
    {f : P → E s} (hf : IsParamWeighted q s γ O f) : IsParamWeighted q s γ O (c • f) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [scaleSlice_smul]; exact (hf.1 k hk).const_smul c
  · obtain ⟨B, hB⟩ := hf.2 k hk
    refine ⟨|c| * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    dsimp only
    rw [scaleSlice_smul,
      iteratedFDeriv_const_smul_apply ((hf.1 k hk).contDiffAt (hO.mem_nhds hμ)), norm_smul,
      Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) (abs_nonneg c)

/-- Homogeneity of `paramWeightedNorm` on open sets `O`. -/
theorem paramWeightedNorm_smul {q : ℕ} {s γ : ℝ} {O : Set P} (hO : IsOpen O) (c : ℝ)
    {f : P → E s} (hf : IsParamWeighted q s γ O f) :
    paramWeightedNorm q s γ O (c • f) = |c| * paramWeightedNorm q s γ O f := by
  rw [paramWeightedNorm_def, paramWeightedNorm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [paramWeightedTermNorm_def, paramWeightedTermNorm_def]
  have him : (fun μ ↦ γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice (c • f) k) μ‖) '' O =
      (|c| • ((fun μ ↦ γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice f k) μ‖) '' O)) := by
    ext x; constructor
    · rintro ⟨μ, hμ, rfl⟩
      refine ⟨γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice f k) μ‖, ⟨μ, hμ, rfl⟩, ?_⟩
      dsimp only
      rw [scaleSlice_smul,
        iteratedFDeriv_const_smul_apply ((hf.1 k hk').contDiffAt (hO.mem_nhds hμ)),
        norm_smul, Real.norm_eq_abs, smul_eq_mul, mul_left_comm]
    · rintro ⟨y, ⟨μ, hμ, rfl⟩, rfl⟩; refine ⟨μ, hμ, ?_⟩; dsimp only
      rw [scaleSlice_smul,
        iteratedFDeriv_const_smul_apply ((hf.1 k hk').contDiffAt (hO.mem_nhds hμ)),
        norm_smul, Real.norm_eq_abs, smul_eq_mul, mul_left_comm]
  rw [him, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

private lemma isParamWeighted_of_comp_slice {q : ℕ} {s₁ s₂ γ C : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) (hC : 0 ≤ C) {E₁ E₂ : ℝ → Type*}
    [∀ s, NormedAddCommGroup (E₁ s)] [∀ s, NormedSpace ℝ (E₁ s)] [NormedScale E₁]
    [∀ s, NormedAddCommGroup (E₂ s)] [∀ s, NormedSpace ℝ (E₂ s)] [NormedScale E₂]
    {f : P → E₁ s₁} {g : P → E₂ s₂} (hf : IsParamWeighted q s₁ γ O f)
    (L : ∀ k : ℕ, E₁ (s₁ - k) →L[ℝ] E₂ (s₂ - k)) (hLnorm : ∀ k ≤ q, ‖L k‖ ≤ C)
    (hLslice : ∀ k ≤ q, scaleSlice g k = L k ∘ scaleSlice f k) : IsParamWeighted q s₂ γ O g := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hLslice k hk]; exact (hf.1 k hk).continuousLinearMap_comp (L k)
  · obtain ⟨B, hB⟩ := hf.2 k hk; refine ⟨C * B, ?_⟩; rintro _ ⟨μ, hμ, rfl⟩
    dsimp only; rw [hLslice k hk]
    have hnd := ((L k).norm_iteratedFDeriv_comp_left ((hf.1 k hk).contDiffAt (hO.mem_nhds hμ))
      le_rfl).trans (mul_le_mul_of_nonneg_right (hLnorm k hk) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hnd (pow_nonneg hγ k)).trans (by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) hC)

private lemma paramWeightedNorm_le_of_comp_slice {q : ℕ} {s₁ s₂ γ C : ℝ} {O : Set P}
    (hO : IsOpen O) (hγ : 0 ≤ γ) (hC : 0 ≤ C) {E₁ E₂ : ℝ → Type*}
    [∀ s, NormedAddCommGroup (E₁ s)] [∀ s, NormedSpace ℝ (E₁ s)] [NormedScale E₁]
    [∀ s, NormedAddCommGroup (E₂ s)] [∀ s, NormedSpace ℝ (E₂ s)] [NormedScale E₂]
    {f : P → E₁ s₁} {g : P → E₂ s₂} (hf : IsParamWeighted q s₁ γ O f)
    (L : ∀ k : ℕ, E₁ (s₁ - k) →L[ℝ] E₂ (s₂ - k)) (hLnorm : ∀ k ≤ q, ‖L k‖ ≤ C)
    (hLslice : ∀ k ≤ q, scaleSlice g k = L k ∘ scaleSlice f k) :
    paramWeightedNorm q s₂ γ O g ≤ C * paramWeightedNorm q s₁ γ O f := by
  rw [paramWeightedNorm_def, paramWeightedNorm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' : k ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rcases Set.eq_empty_or_nonempty O with rfl | ⟨μ₀, hμ₀⟩
  · simp [paramWeightedTermNorm_def]
  · rw [paramWeightedTermNorm_def, paramWeightedTermNorm_def]
    refine csSup_le (Set.image_nonempty.2 ⟨μ₀, hμ₀⟩) ?_
    rintro _ ⟨μ, hμ, rfl⟩; dsimp only; rw [hLslice k hk']
    have hnd := ((L k).norm_iteratedFDeriv_comp_left ((hf.1 k hk').contDiffAt (hO.mem_nhds hμ))
      le_rfl).trans (mul_le_mul_of_nonneg_right (hLnorm k hk') (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hnd (pow_nonneg hγ k)).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (le_csSup (hf.2 k hk') ⟨μ, hμ, rfl⟩) hC)

private lemma opNorm_incl_le_one {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    ‖(NormedScale.incl h : E s₂ →L[ℝ] E s₁)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact NormedScale.norm_incl_le h u

theorem IsParamWeighted.mono_order {q : ℕ} {s₁ s₂ γ : ℝ} (h : s₁ ≤ s₂) {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) {f : P → E s₂} (hf : IsParamWeighted q s₂ γ O f) :
    IsParamWeighted q s₁ γ O (fun μ ↦ NormedScale.incl h (f μ)) :=
  isParamWeighted_of_comp_slice hO hγ zero_le_one hf
    (fun k ↦ NormedScale.incl (by gcongr : s₁ - (k : ℝ) ≤ s₂ - k))
    (fun _ _ ↦ opNorm_incl_le_one _)
    (fun _ _ ↦ funext fun μ ↦ by
      simp only [Function.comp_apply, scaleSlice_apply]; rw [NormedScale.incl_trans,
        NormedScale.incl_trans])

theorem paramWeightedNorm_mono_order {q : ℕ} {s₁ s₂ γ : ℝ} (h : s₁ ≤ s₂) {O : Set P}
    (hO : IsOpen O) (hγ : 0 ≤ γ) {f : P → E s₂} (hf : IsParamWeighted q s₂ γ O f) :
    paramWeightedNorm q s₁ γ O (fun μ ↦ NormedScale.incl h (f μ)) ≤
      paramWeightedNorm q s₂ γ O f := by
  simpa only [one_mul] using paramWeightedNorm_le_of_comp_slice hO hγ zero_le_one hf
    (fun k ↦ NormedScale.incl (by gcongr : s₁ - (k : ℝ) ≤ s₂ - k))
    (fun _ _ ↦ opNorm_incl_le_one _)
    (fun _ _ ↦ funext fun μ ↦ by
      simp only [Function.comp_apply, scaleSlice_apply]; rw [NormedScale.incl_trans,
        NormedScale.incl_trans])

theorem IsParamWeighted.mono_subset {q : ℕ} {s γ : ℝ} {O₁ O₂ : Set P} (h : O₁ ⊆ O₂)
    {f : P → E s} (hf : IsParamWeighted q s γ O₂ f) : IsParamWeighted q s γ O₁ f :=
  ⟨fun k hk ↦ (hf.1 k hk).mono h, fun k hk ↦ (hf.2 k hk).mono (Set.image_mono h)⟩

theorem paramWeightedNorm_mono_subset {q : ℕ} {s γ : ℝ} {O₁ O₂ : Set P} (h : O₁ ⊆ O₂)
    (hγ : 0 ≤ γ) {f : P → E s} (hf : IsParamWeighted q s γ O₂ f) :
    paramWeightedNorm q s γ O₁ f ≤ paramWeightedNorm q s γ O₂ f := by
  rw [paramWeightedNorm_def, paramWeightedNorm_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' : k ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rcases Set.eq_empty_or_nonempty O₁ with rfl | ⟨μ₀, hμ₀⟩
  · simpa [paramWeightedTermNorm_def] using paramWeightedTermNorm_nonneg hγ O₂ f k
  · rw [paramWeightedTermNorm_def, paramWeightedTermNorm_def]
    exact csSup_le_csSup (hf.2 k hk') (Set.image_nonempty.2 ⟨μ₀, hμ₀⟩) (Set.image_mono h)

theorem IsParamWeighted.mono_gamma {q : ℕ} {s γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (h : γ₁ ≤ γ₂)
    {O : Set P} {f : P → E s} (hf : IsParamWeighted q s γ₂ O f) : IsParamWeighted q s γ₁ O f := by
  refine ⟨hf.1, fun k hk ↦ ?_⟩; obtain ⟨B, hB⟩ := hf.2 k hk
  exact ⟨B, by rintro _ ⟨μ, hμ, rfl⟩; exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hγ₁ h k) (norm_nonneg _)).trans (hB ⟨μ, hμ, rfl⟩)⟩

theorem paramWeightedNorm_mono_gamma {q : ℕ} {s γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (h : γ₁ ≤ γ₂)
    {O : Set P} {f : P → E s} (hf : IsParamWeighted q s γ₂ O f) :
    paramWeightedNorm q s γ₁ O f ≤ paramWeightedNorm q s γ₂ O f := by
  rw [paramWeightedNorm_def, paramWeightedNorm_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' : k ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rcases Set.eq_empty_or_nonempty O with rfl | ⟨μ₀, hμ₀⟩
  · simp [paramWeightedTermNorm_def]
  · rw [paramWeightedTermNorm_def, paramWeightedTermNorm_def]
    refine csSup_le (Set.image_nonempty.2 ⟨μ₀, hμ₀⟩) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ₁ h k) (norm_nonneg _)).trans
      (le_csSup (hf.2 k hk') ⟨μ, hμ, rfl⟩)

theorem norm_iteratedFDeriv_le_paramWeightedNorm {q : ℕ} {s γ : ℝ} (hγ : 0 ≤ γ) {O : Set P}
    {f : P → E s} (hf : IsParamWeighted q s γ O f) {k : ℕ} (hk : k ≤ q) {μ : P} (hμ : μ ∈ O) :
    γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice f k) μ‖ ≤ paramWeightedNorm q s γ O f := by
  have h1 : γ ^ k * ‖iteratedFDeriv ℝ k (scaleSlice f k) μ‖ ≤ paramWeightedTermNorm s γ O f k :=
    le_csSup (hf.2 k hk) ⟨μ, hμ, rfl⟩
  exact h1.trans (Finset.single_le_sum (fun j _ ↦ paramWeightedTermNorm_nonneg hγ O f j)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))

theorem norm_apply_le_paramWeightedNorm {q : ℕ} {s γ : ℝ} (hγ : 0 ≤ γ) {O : Set P}
    {f : P → E s} (hf : IsParamWeighted q s γ O f) {μ : P} (hμ : μ ∈ O) :
    ‖f μ‖ ≤ paramWeightedNorm q s γ O f := by
  have h := norm_iteratedFDeriv_le_paramWeightedNorm hγ hf (Nat.zero_le q) hμ
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, scaleSlice_apply,
    norm_incl_of_eq (by simp : s - ((0 : ℕ) : ℝ) = s)] at h
  exact h

theorem eqOn_zero_of_paramWeightedNorm_eq_zero {q : ℕ} {s γ : ℝ} (hγ : 0 ≤ γ) {O : Set P}
    {f : P → E s} (hf : IsParamWeighted q s γ O f)
    (h0 : paramWeightedNorm q s γ O f = 0) : Set.EqOn f 0 O := fun μ hμ ↦ by
  have hle := norm_apply_le_paramWeightedNorm hγ hf hμ; rw [h0] at hle
  exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))

end ParamNorm

/-! ### 3. Scale Morphisms and Bundled `ParamWeightedSpace` -/

section ScaleMorphisms

variable {E₁ E₂ : ℝ → Type*}
  [∀ s, NormedAddCommGroup (E₁ s)] [∀ s, NormedSpace ℝ (E₁ s)] [NormedScale E₁]
  [∀ s, NormedAddCommGroup (E₂ s)] [∀ s, NormedSpace ℝ (E₂ s)] [NormedScale E₂]

private lemma scaleSlice_comp_shift {P : Type*} {s δ : ℝ} (T : ∀ r : ℝ, E₁ r →L[ℝ] E₂ (r + δ))
    (hcomm : ∀ {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (u : E₁ r₂),
      NormedScale.incl (by gcongr : r₁ + δ ≤ r₂ + δ) (T r₂ u) = T r₁ (NormedScale.incl h u))
    (f : P → E₁ s) (k : ℕ) :
    scaleSlice (fun μ ↦ T s (f μ)) k =
      ((NormedScale.incl (le_of_eq (by ring : (s + δ) - (k : ℝ) = (s - (k : ℝ)) + δ))).comp
        (T (s - k))) ∘ scaleSlice f k := by
  ext μ; simp only [Function.comp_apply, ContinuousLinearMap.coe_comp, scaleSlice_apply]
  have h1 : (s + δ) - (k : ℝ) ≤ (s - (k : ℝ)) + δ := le_of_eq (by ring)
  have h2 : (s - (k : ℝ)) + δ ≤ s + δ := by linarith [sub_le_self s (Nat.cast_nonneg k)]
  rw [show NormedScale.incl (sub_le_self (s + δ) (Nat.cast_nonneg k)) (T s (f μ)) =
      NormedScale.incl (h1.trans h2) (T s (f μ)) from rfl,
    ← NormedScale.incl_trans h1 h2, hcomm (sub_le_self s (Nat.cast_nonneg k)) (f μ)]

private lemma scaleSlice_comp_sub {P : Type*} {s t : ℝ} (T : ∀ r : ℝ, E₁ (r + t) →L[ℝ] E₂ r)
    (hcomm : ∀ {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (u : E₁ (r₂ + t)),
      NormedScale.incl h (T r₂ u) = T r₁ (NormedScale.incl (by gcongr : r₁ + t ≤ r₂ + t) u))
    (f : P → E₁ (s + t)) (k : ℕ) :
    scaleSlice (fun μ ↦ T s (f μ)) k =
      ((T (s - k)).comp (NormedScale.incl (le_of_eq
        (by ring : (s - (k : ℝ)) + t = (s + t) - (k : ℝ))))) ∘ scaleSlice f k := by
  ext μ; simp only [Function.comp_apply, ContinuousLinearMap.coe_comp, scaleSlice_apply]
  rw [hcomm (sub_le_self s (Nat.cast_nonneg k)) (f μ), NormedScale.incl_trans]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Isometric scale-morphism transfer**: a coherent family of linear isometries
`T r : E₁ r →ₗᵢ[ℝ] E₂ r` preserves `IsParamWeighted`. -/
theorem IsParamWeighted.comp_scaleIsometry {q : ℕ} {s γ : ℝ} (hγ : 0 ≤ γ) {O : Set P}
    (hO : IsOpen O) (T : ∀ r : ℝ, E₁ r →ₗᵢ[ℝ] E₂ r)
    (hcomm : ∀ {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (u : E₁ r₂),
      NormedScale.incl h (T r₂ u) = T r₁ (NormedScale.incl h u))
    {f : P → E₁ s} (hf : IsParamWeighted q s γ O f) :
    IsParamWeighted q s γ O (fun μ ↦ T s (f μ)) :=
  isParamWeighted_of_comp_slice hO hγ zero_le_one hf (fun k ↦ (T (s - k)).toContinuousLinearMap)
    (fun k _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp)
    (fun k _ ↦ funext fun μ ↦ by
      simp only [Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap, scaleSlice_apply]
      exact hcomm _ (f μ))

/-- **Isometric scale-morphism norm invariance**: a coherent family of linear isometries
`T r : E₁ r →ₗᵢ[ℝ] E₂ r` leaves `paramWeightedNorm` invariant. -/
theorem paramWeightedNorm_comp_scaleIsometry {q : ℕ} {s γ : ℝ} {O : Set P} (hO : IsOpen O)
    (T : ∀ r : ℝ, E₁ r →ₗᵢ[ℝ] E₂ r)
    (hcomm : ∀ {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (u : E₁ r₂),
      NormedScale.incl h (T r₂ u) = T r₁ (NormedScale.incl h u))
    {f : P → E₁ s} (hf : IsParamWeighted q s γ O f) :
    paramWeightedNorm q s γ O (fun μ ↦ T s (f μ)) = paramWeightedNorm q s γ O f := by
  rw [paramWeightedNorm_def, paramWeightedNorm_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [paramWeightedTermNorm_def, paramWeightedTermNorm_def]
  congr 1; ext x; simp only [Set.mem_image]
  have hslice : scaleSlice (fun μ ↦ T s (f μ)) k =
      (T (s - k)).toContinuousLinearMap ∘ scaleSlice f k := funext fun ν ↦ by
    simp only [Function.comp_apply, scaleSlice_apply, LinearIsometry.coe_toContinuousLinearMap]
    exact hcomm (sub_le_self s (Nat.cast_nonneg k)) (f ν)
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    have hcf := (hf.1 k hk').contDiffAt (hO.mem_nhds hμ)
    refine ⟨μ, hμ, ?_⟩
    rw [hslice, LinearIsometry.coe_toContinuousLinearMap,
      (T (s - k)).norm_iteratedFDeriv_comp_left hcf le_rfl]
  · rintro ⟨μ, hμ, rfl⟩
    have hcf := (hf.1 k hk').contDiffAt (hO.mem_nhds hμ)
    refine ⟨μ, hμ, ?_⟩
    rw [hslice, LinearIsometry.coe_toContinuousLinearMap,
      (T (s - k)).norm_iteratedFDeriv_comp_left hcf le_rfl]

theorem IsParamWeighted.comp_scaleCLM {q : ℕ} {s δ γ C : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) (hC : 0 ≤ C) (T : ∀ r : ℝ, E₁ r →L[ℝ] E₂ (r + δ)) (hnorm : ∀ r : ℝ, ‖T r‖ ≤ C)
    (hcomm : ∀ {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (u : E₁ r₂),
      NormedScale.incl (by gcongr : r₁ + δ ≤ r₂ + δ) (T r₂ u) = T r₁ (NormedScale.incl h u))
    {f : P → E₁ s} (hf : IsParamWeighted q s γ O f) :
    IsParamWeighted q (s + δ) γ O (fun μ ↦ T s (f μ)) :=
  isParamWeighted_of_comp_slice hO hγ hC hf
    (fun k ↦ (NormedScale.incl (le_of_eq (by ring : (s + δ) - (k : ℝ) = (s - (k : ℝ)) + δ))).comp
      (T (s - k)))
    (fun k _ ↦ ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_incl_le_one _) (norm_nonneg _))).trans
      (by simpa only [one_mul] using hnorm (s - k)))
    (fun k _ ↦ scaleSlice_comp_shift T hcomm f k)

theorem paramWeightedNorm_comp_scaleCLM_le {q : ℕ} {s δ γ C : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) (hC : 0 ≤ C) (T : ∀ r : ℝ, E₁ r →L[ℝ] E₂ (r + δ)) (hnorm : ∀ r : ℝ, ‖T r‖ ≤ C)
    (hcomm : ∀ {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (u : E₁ r₂),
      NormedScale.incl (by gcongr : r₁ + δ ≤ r₂ + δ) (T r₂ u) = T r₁ (NormedScale.incl h u))
    {f : P → E₁ s} (hf : IsParamWeighted q s γ O f) :
    paramWeightedNorm q (s + δ) γ O (fun μ ↦ T s (f μ)) ≤ C * paramWeightedNorm q s γ O f :=
  paramWeightedNorm_le_of_comp_slice hO hγ hC hf
    (fun k ↦ (NormedScale.incl (le_of_eq (by ring : (s + δ) - (k : ℝ) = (s - (k : ℝ)) + δ))).comp
      (T (s - k)))
    (fun k _ ↦ ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_incl_le_one _) (norm_nonneg _))).trans
      (by simpa only [one_mul] using hnorm (s - k)))
    (fun k _ ↦ scaleSlice_comp_shift T hcomm f k)

theorem IsParamWeighted.comp_scaleCLM_sub {q : ℕ} {s t γ C : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) (hC : 0 ≤ C) (T : ∀ r : ℝ, E₁ (r + t) →L[ℝ] E₂ r) (hnorm : ∀ r : ℝ, ‖T r‖ ≤ C)
    (hcomm : ∀ {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (u : E₁ (r₂ + t)),
      NormedScale.incl h (T r₂ u) = T r₁ (NormedScale.incl (by gcongr : r₁ + t ≤ r₂ + t) u))
    {f : P → E₁ (s + t)} (hf : IsParamWeighted q (s + t) γ O f) :
    IsParamWeighted q s γ O (fun μ ↦ T s (f μ)) :=
  isParamWeighted_of_comp_slice hO hγ hC hf
    (fun k ↦ (T (s - k)).comp (NormedScale.incl (le_of_eq
      (by ring : (s - (k : ℝ)) + t = (s + t) - (k : ℝ)))))
    (fun k _ ↦ ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (opNorm_incl_le_one _) (norm_nonneg _))).trans
      (by simpa only [mul_one] using hnorm (s - k)))
    (fun k _ ↦ scaleSlice_comp_sub T hcomm f k)

theorem paramWeightedNorm_comp_scaleCLM_sub_le {q : ℕ} {s t γ C : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) (hC : 0 ≤ C) (T : ∀ r : ℝ, E₁ (r + t) →L[ℝ] E₂ r) (hnorm : ∀ r : ℝ, ‖T r‖ ≤ C)
    (hcomm : ∀ {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (u : E₁ (r₂ + t)),
      NormedScale.incl h (T r₂ u) = T r₁ (NormedScale.incl (by gcongr : r₁ + t ≤ r₂ + t) u))
    {f : P → E₁ (s + t)} (hf : IsParamWeighted q (s + t) γ O f) :
    paramWeightedNorm q s γ O (fun μ ↦ T s (f μ)) ≤ C * paramWeightedNorm q (s + t) γ O f :=
  paramWeightedNorm_le_of_comp_slice hO hγ hC hf
    (fun k ↦ (T (s - k)).comp (NormedScale.incl (le_of_eq
      (by ring : (s - (k : ℝ)) + t = (s + t) - (k : ℝ)))))
    (fun k _ ↦ ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (opNorm_incl_le_one _) (norm_nonneg _))).trans
      (by simpa only [mul_one] using hnorm (s - k)))
    (fun k _ ↦ scaleSlice_comp_sub T hcomm f k)

end ScaleMorphisms

/-- **Parameter-weighted Banach-scale space** $W^{q, \infty, \gamma}(\mathcal{O}, E_s)$. -/
@[ext]
structure ParamWeightedSpace (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (E : ℝ → Type*) [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)]
    [NormedScale E] (q : ℕ) (s : ℝ) (γ : ℝ≥0) (O : TopologicalSpace.Opens P) where
  /-- Underlying family of elements in `E s`. -/
  toFun : P → E s
  /-- Smoothness and weighted uniform boundedness on `O`. -/
  mem : IsParamWeighted q s γ O toFun

namespace ParamWeightedSpace

section Instances

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : ℝ → Type*} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)] [NormedScale E]
  {q : ℕ} {s : ℝ} {γ : ℝ≥0} {O : TopologicalSpace.Opens P}

instance instCoeFun : CoeFun (ParamWeightedSpace P E q s γ O) (fun _ ↦ P → E s) :=
  ⟨ParamWeightedSpace.toFun⟩

instance instZero : Zero (ParamWeightedSpace P E q s γ O) :=
  ⟨⟨0, isParamWeighted_zero q s γ (O : Set P)⟩⟩

instance instNeg : Neg (ParamWeightedSpace P E q s γ O) := ⟨fun f ↦ ⟨-f.toFun, f.mem.neg⟩⟩

@[simp] theorem coe_zero : ((0 : ParamWeightedSpace P E q s γ O) : P → E s) = 0 := by rfl

@[simp] theorem coe_neg (f : ParamWeightedSpace P E q s γ O) :
    ((-f : ParamWeightedSpace P E q s γ O) : P → E s) = -f := by rfl

/-- Injectivity of `ParamWeightedSpace.toFun`. -/
theorem toFun_injective :
    Function.Injective (ParamWeightedSpace.toFun : ParamWeightedSpace P E q s γ O → P → E s) :=
  fun _ _ h ↦ ParamWeightedSpace.ext h

instance instNorm : Norm (ParamWeightedSpace P E q s γ O) :=
  ⟨fun f ↦ paramWeightedNorm q s γ O f.toFun⟩

theorem norm_def (f : ParamWeightedSpace P E q s γ O) :
    ‖f‖ = paramWeightedNorm q s γ O f.toFun := by rfl

instance instSMulReal : SMul ℝ (ParamWeightedSpace P E q s γ O) :=
  ⟨fun c f ↦ ⟨c • f.toFun, f.mem.smul O.isOpen c⟩⟩

instance instSMulNat : SMul ℕ (ParamWeightedSpace P E q s γ O) := ⟨fun n f ↦ (n : ℝ) • f⟩

instance instSMulInt : SMul ℤ (ParamWeightedSpace P E q s γ O) := ⟨fun n f ↦ (n : ℝ) • f⟩

@[simp] theorem coe_smul (c : ℝ) (f : ParamWeightedSpace P E q s γ O) :
    ((c • f : ParamWeightedSpace P E q s γ O) : P → E s) = c • f := by rfl

instance instAdd : Add (ParamWeightedSpace P E q s γ O) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, f.mem.add O.isOpen γ.coe_nonneg g.mem⟩⟩

instance instSub : Sub (ParamWeightedSpace P E q s γ O) :=
  ⟨fun f g ↦ ⟨f.toFun - g.toFun, f.mem.sub O.isOpen γ.coe_nonneg g.mem⟩⟩

@[simp] theorem coe_add (f g : ParamWeightedSpace P E q s γ O) :
    ((f + g : ParamWeightedSpace P E q s γ O) : P → E s) = f + g := by rfl

@[simp] theorem coe_sub (f g : ParamWeightedSpace P E q s γ O) :
    ((f - g : ParamWeightedSpace P E q s γ O) : P → E s) = f - g := by rfl

instance instAddCommGroup : AddCommGroup (ParamWeightedSpace P E q s γ O) :=
  toFun_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun f n ↦ by
      change (n : ℝ) • f.toFun = n • f.toFun; exact Nat.cast_smul_eq_nsmul ℝ n _)
    (fun f n ↦ by
      change (n : ℝ) • f.toFun = n • f.toFun; exact Int.cast_smul_eq_zsmul ℝ n _)

instance instModuleReal : Module ℝ (ParamWeightedSpace P E q s γ O) :=
  toFun_injective.module ℝ ⟨⟨toFun, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

instance instSeminormedAddCommGroup : SeminormedAddCommGroup (ParamWeightedSpace P E q s γ O) :=
  SeminormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun f ↦ paramWeightedNorm_nonneg q s γ.coe_nonneg O f.toFun
      norm_smul := fun (c : ℝ) f ↦ by
        rw [norm_def, norm_def, Real.norm_eq_abs]
        exact paramWeightedNorm_smul O.isOpen c f.mem
      norm_triangle := fun f g ↦ by
        rw [norm_def, norm_def, norm_def]
        exact paramWeightedNorm_add_le O.isOpen γ.coe_nonneg f.mem g.mem }

instance instNormedSpace : NormedSpace ℝ (ParamWeightedSpace P E q s γ O) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, Real.norm_eq_abs]
    exact (paramWeightedNorm_smul O.isOpen c f.mem).le

/-- Continuous contractive inclusion `ParamWeightedSpace P E q s₂ γ O →L[ℝ]
ParamWeightedSpace P E q s₁ γ O` for `s₁ ≤ s₂`. -/
def toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    ParamWeightedSpace P E q s₂ γ O →L[ℝ] ParamWeightedSpace P E q s₁ γ O :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun μ ↦ NormedScale.incl h (f μ), f.mem.mono_order h O.isOpen γ.coe_nonneg⟩
      map_add' := fun f g ↦ ParamWeightedSpace.ext (funext fun μ ↦ by
        change NormedScale.incl h ((f + g).toFun μ) =
          NormedScale.incl h (f.toFun μ) + NormedScale.incl h (g.toFun μ)
        rw [coe_add, Pi.add_apply, map_add])
      map_smul' := fun c f ↦ ParamWeightedSpace.ext (funext fun μ ↦ by
        change NormedScale.incl h ((c • f).toFun μ) = c • NormedScale.incl h (f.toFun μ)
        rw [coe_smul, Pi.smul_apply, map_smul]) }
    1 fun f ↦ by
      rw [one_mul, norm_def, norm_def]
      exact paramWeightedNorm_mono_order h O.isOpen γ.coe_nonneg f.mem

theorem toLower_def {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (f : ParamWeightedSpace P E q s₂ γ O) :
    (toLower h f : P → E s₁) = fun μ ↦ NormedScale.incl h (f μ) := by
  ext μ; dsimp only [toLower]; rw [LinearMap.mkContinuous_apply]; rfl

@[simp] theorem toLower_apply {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (f : ParamWeightedSpace P E q s₂ γ O)
    (μ : P) : (toLower h f : P → E s₁) μ = NormedScale.incl h (f μ) := by
  dsimp only [toLower]; rw [LinearMap.mkContinuous_apply]; rfl

end Instances

end ParamWeightedSpace

/-! ### 4. Torus Projector and Translation Estimates in `ParamWeightedSpace` -/

section TorusParamEstimates

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type*} [Fintype ι]

theorem isParamWeighted_phaseTranslate {q : ℕ} {s γ : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) (v : UnitAddTorus ι) {f : P → UnitAddTorus.RealFracSobolev ι s}
    (hf : IsParamWeighted q s γ O f) :
    IsParamWeighted q s γ O (fun μ ↦ UnitAddTorus.RealFracSobolev.phaseTranslate v (f μ)) :=
  hf.comp_scaleIsometry hγ hO (fun _ ↦ UnitAddTorus.RealFracSobolev.phaseTranslate v)
    (fun h' u ↦ UnitAddTorus.RealFracSobolev.toLower_phaseTranslate h' v u)

theorem paramWeightedNorm_phaseTranslate {q : ℕ} {s γ : ℝ} {O : Set P} (hO : IsOpen O)
    (v : UnitAddTorus ι) {f : P → UnitAddTorus.RealFracSobolev ι s}
    (hf : IsParamWeighted q s γ O f) :
    paramWeightedNorm q s γ O (fun μ ↦ UnitAddTorus.RealFracSobolev.phaseTranslate v (f μ)) =
      paramWeightedNorm q s γ O f :=
  paramWeightedNorm_comp_scaleIsometry hO (fun _ ↦ UnitAddTorus.RealFracSobolev.phaseTranslate v)
    (fun h' u ↦ UnitAddTorus.RealFracSobolev.toLower_phaseTranslate h' v u) hf

theorem isParamWeighted_freqBallProjSmooth {q : ℕ} {s t γ N : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) (hN : 1 ≤ N) (ht : 0 ≤ t) {f : P → UnitAddTorus.RealFracSobolev ι s}
    (hf : IsParamWeighted q s γ O f) :
    IsParamWeighted q (s + t) γ O
      (fun μ ↦ UnitAddTorus.RealFracSobolev.freqBallProjSmooth N hN ht (f μ)) :=
  hf.comp_scaleCLM hO hγ (by positivity)
    (fun _ ↦ UnitAddTorus.RealFracSobolev.freqBallProjSmooth N hN ht)
    (fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (UnitAddTorus.RealFracSobolev.norm_freqBallProjSmooth_le N hN ht))
    (fun h' u ↦ UnitAddTorus.RealFracSobolev.toLower_freqBallProjSmooth h' hN ht u)

theorem paramWeightedNorm_freqBallProjSmooth_le {q : ℕ} {s t γ N : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) (hN : 1 ≤ N) (ht : 0 ≤ t) {f : P → UnitAddTorus.RealFracSobolev ι s}
    (hf : IsParamWeighted q s γ O f) :
    paramWeightedNorm q (s + t) γ O
        (fun μ ↦ UnitAddTorus.RealFracSobolev.freqBallProjSmooth N hN ht (f μ)) ≤
      (2 : ℝ) ^ (t / 2) * N ^ t * paramWeightedNorm q s γ O f :=
  paramWeightedNorm_comp_scaleCLM_le hO hγ (by positivity)
    (fun _ ↦ UnitAddTorus.RealFracSobolev.freqBallProjSmooth N hN ht)
    (fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (UnitAddTorus.RealFracSobolev.norm_freqBallProjSmooth_le N hN ht))
    (fun h' u ↦ UnitAddTorus.RealFracSobolev.toLower_freqBallProjSmooth h' hN ht u) hf

theorem isParamWeighted_freqBallProjComplRem {q : ℕ} {s t γ N : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) (hN : 1 ≤ N) (ht : 0 ≤ t) {f : P → UnitAddTorus.RealFracSobolev ι (s + t)}
    (hf : IsParamWeighted q (s + t) γ O f) :
    IsParamWeighted q s γ O
      (fun μ ↦ UnitAddTorus.RealFracSobolev.freqBallProjComplRem N hN ht (f μ)) :=
  hf.comp_scaleCLM_sub hO hγ (by positivity)
    (fun _ ↦ UnitAddTorus.RealFracSobolev.freqBallProjComplRem N hN ht)
    (fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (UnitAddTorus.RealFracSobolev.norm_freqBallProjComplRem_le N hN ht))
    (fun h' u ↦ UnitAddTorus.RealFracSobolev.toLower_freqBallProjComplRem h' hN ht u)

theorem paramWeightedNorm_freqBallProjComplRem_le {q : ℕ} {s t γ N : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) (hN : 1 ≤ N) (ht : 0 ≤ t)
    {f : P → UnitAddTorus.RealFracSobolev ι (s + t)} (hf : IsParamWeighted q (s + t) γ O f) :
    paramWeightedNorm q s γ O
        (fun μ ↦ UnitAddTorus.RealFracSobolev.freqBallProjComplRem N hN ht (f μ)) ≤
      ((Fintype.card ι : ℝ) + 1) ^ (t / 2) * N ^ (-t) * paramWeightedNorm q (s + t) γ O f :=
  paramWeightedNorm_comp_scaleCLM_sub_le hO hγ (by positivity)
    (fun _ ↦ UnitAddTorus.RealFracSobolev.freqBallProjComplRem N hN ht)
    (fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (UnitAddTorus.RealFracSobolev.norm_freqBallProjComplRem_le N hN ht))
    (fun h' u ↦ UnitAddTorus.RealFracSobolev.toLower_freqBallProjComplRem h' hN ht u) hf

section SliceParam

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

theorem isParamWeighted_sliceProjN {q : ℕ} {s γ N : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) {f : P → UnitAddTorus.RealFracSobolev (ι₁ ⊕ ι₂) s}
    (hf : IsParamWeighted q s γ O f) :
    IsParamWeighted q s γ O (fun μ ↦ UnitAddTorus.RealFracSobolev.sliceProjN N (f μ)) :=
  isParamWeighted_of_comp_slice hO hγ zero_le_one hf
    (fun _ ↦ UnitAddTorus.RealFracSobolev.sliceProjN N)
    (fun _ _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]; exact UnitAddTorus.RealFracSobolev.norm_sliceProjN_le N u)
    (fun _ _ ↦ funext fun μ ↦ by
      simp only [Function.comp_apply, scaleSlice_apply]
      exact UnitAddTorus.RealFracSobolev.toLower_sliceProjN _ (f μ))

theorem paramWeightedNorm_sliceProjN_le {q : ℕ} {s γ N : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) {f : P → UnitAddTorus.RealFracSobolev (ι₁ ⊕ ι₂) s}
    (hf : IsParamWeighted q s γ O f) :
    paramWeightedNorm q s γ O (fun μ ↦ UnitAddTorus.RealFracSobolev.sliceProjN N (f μ)) ≤
      paramWeightedNorm q s γ O f := by
  simpa only [one_mul] using paramWeightedNorm_le_of_comp_slice hO hγ zero_le_one hf
    (fun _ ↦ UnitAddTorus.RealFracSobolev.sliceProjN N)
    (fun _ _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]; exact UnitAddTorus.RealFracSobolev.norm_sliceProjN_le N u)
    (fun _ _ ↦ funext fun μ ↦ by
      simp only [Function.comp_apply, scaleSlice_apply]
      exact UnitAddTorus.RealFracSobolev.toLower_sliceProjN _ (f μ))

theorem isParamWeighted_sliceProjNComplRem {q : ℕ} {s t γ N : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) (hN : 1 ≤ N) (ht : 0 ≤ t)
    {f : P → UnitAddTorus.RealFracSobolev (ι₁ ⊕ ι₂) (s + t)}
    (hf : IsParamWeighted q (s + t) γ O f) :
    IsParamWeighted q s γ O
      (fun μ ↦ UnitAddTorus.RealFracSobolev.sliceProjNComplRem N hN ht (f μ)) :=
  hf.comp_scaleCLM_sub hO hγ (by positivity)
    (fun _ ↦ UnitAddTorus.RealFracSobolev.sliceProjNComplRem N hN ht)
    (fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (UnitAddTorus.RealFracSobolev.norm_sliceProjNComplRem_le N hN ht))
    (fun h' u ↦ UnitAddTorus.RealFracSobolev.toLower_sliceProjNComplRem h' hN ht u)

theorem paramWeightedNorm_sliceProjNComplRem_le {q : ℕ} {s t γ N : ℝ} {O : Set P} (hO : IsOpen O)
    (hγ : 0 ≤ γ) (hN : 1 ≤ N) (ht : 0 ≤ t)
    {f : P → UnitAddTorus.RealFracSobolev (ι₁ ⊕ ι₂) (s + t)}
    (hf : IsParamWeighted q (s + t) γ O f) :
    paramWeightedNorm q s γ O
        (fun μ ↦ UnitAddTorus.RealFracSobolev.sliceProjNComplRem N hN ht (f μ)) ≤
      ((Fintype.card ι₂ : ℝ) + 1) ^ (t / 2) * N ^ (-t) * paramWeightedNorm q (s + t) γ O f :=
  paramWeightedNorm_comp_scaleCLM_sub_le hO hγ (by positivity)
    (fun _ ↦ UnitAddTorus.RealFracSobolev.sliceProjNComplRem N hN ht)
    (fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (UnitAddTorus.RealFracSobolev.norm_sliceProjNComplRem_le N hN ht))
    (fun h' u ↦ UnitAddTorus.RealFracSobolev.toLower_sliceProjNComplRem h' hN ht u) hf

theorem paramWeightedNorm_sliceProjNSmoothOfEmpty_le [IsEmpty ι₁] {q : ℕ} {s t γ N : ℝ}
    {O : Set P} (hO : IsOpen O) (hγ : 0 ≤ γ) (hN : 1 ≤ N) (ht : 0 ≤ t)
    {f : P → UnitAddTorus.RealFracSobolev (ι₁ ⊕ ι₂) s} (hf : IsParamWeighted q s γ O f) :
    paramWeightedNorm q (s + t) γ O
        (fun μ ↦ UnitAddTorus.RealFracSobolev.sliceProjNSmoothOfEmpty (ι₁ := ι₁) N hN ht (f μ)) ≤
      (2 : ℝ) ^ (t / 2) * N ^ t * paramWeightedNorm q s γ O f := by
  simp only [UnitAddTorus.RealFracSobolev.sliceProjNSmoothOfEmpty_def]
  exact paramWeightedNorm_freqBallProjSmooth_le hO hγ hN ht hf

end SliceParam

end TorusParamEstimates

/-! ### 5. Constant Families, Positivity, and Unboundedness -/

section Witnesses

/-- Constant families belong to `IsParamWeighted`. -/
theorem isParamWeighted_const {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {E : ℝ → Type*} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)] [NormedScale E]
    (q : ℕ) (s γ : ℝ) (O : Set P) (u : E s) : IsParamWeighted q s γ O (fun _ : P ↦ u) := by
  refine ⟨fun k _ ↦ contDiffOn_const, fun k _ ↦ ?_⟩
  cases k with
  | zero =>
    refine ⟨‖u‖, ?_⟩
    rintro _ ⟨μ, _, rfl⟩
    dsimp only
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, scaleSlice_apply,
      norm_incl_of_eq (by simp : s - ((0 : ℕ) : ℝ) = s)]
  | succ k =>
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, _, rfl⟩
    dsimp only
    change γ ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) (fun _ : P ↦
      NormedScale.incl (sub_le_self s (Nat.cast_nonneg (k + 1))) u) μ‖ ≤ 0
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    simp only [Pi.zero_apply, norm_zero, mul_zero, le_rfl]

/-- Exact norm of a constant family on a nonempty parameter domain `O`. -/
theorem paramWeightedNorm_const {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {E : ℝ → Type*} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)] [NormedScale E]
    (q : ℕ) (s γ : ℝ) {O : Set P} (hO : O.Nonempty) (u : E s) :
    paramWeightedNorm q s γ O (fun _ : P ↦ u) = ‖u‖ := by
  rw [paramWeightedNorm_def, Finset.sum_range_succ']
  have hzero : ∑ k ∈ Finset.range q, paramWeightedTermNorm s γ O (fun _ : P ↦ u) (k + 1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ term_le_sSup_zero O (fun _ : P ↦ u) (k + 1) fun μ _ ↦ by
      change γ ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) (fun _ : P ↦
        NormedScale.incl (sub_le_self s (Nat.cast_nonneg (k + 1))) u) μ‖ = 0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      simp only [Pi.zero_apply, norm_zero, mul_zero]
  rw [hzero, zero_add, paramWeightedTermNorm_def]
  have him : ((fun μ ↦ γ ^ 0 * ‖iteratedFDeriv ℝ 0 (scaleSlice (fun _ : P ↦ u) 0) μ‖) '' O) =
      {‖u‖} := by
    ext x; simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨μ, _, rfl⟩
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, scaleSlice_apply,
        norm_incl_of_eq (by simp : s - ((0 : ℕ) : ℝ) = s)]
    · rintro rfl
      exact ⟨hO.some, hO.some_mem, by
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, scaleSlice_apply,
          norm_incl_of_eq (by simp : s - ((0 : ℕ) : ℝ) = s)]⟩
  rw [him, csSup_singleton]

/-- Linear scalar family `μ ↦ μ • u` on `Set.Ioo a b ⊆ ℝ` satisfies `IsParamWeighted`
for `q = 1`. -/
theorem isParamWeighted_linearSmul {E : ℝ → Type*}
    [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)] [NormedScale E]
    (s γ a b : ℝ) (u : E s) : IsParamWeighted 1 s γ (Set.Ioo a b) (fun μ : ℝ ↦ μ • u) := by
  refine ⟨fun k _ ↦ ?_, fun k hk ↦ ?_⟩
  · exact (contDiffOn_id.smul contDiffOn_const).continuousLinearMap_comp
      (NormedScale.incl (sub_le_self s (Nat.cast_nonneg k)))
  · interval_cases k
    · refine ⟨max |a| |b| * ‖u‖, ?_⟩
      rintro _ ⟨μ, ⟨hμa, hμb⟩, rfl⟩; dsimp only
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, scaleSlice_apply,
        norm_incl_of_eq (by simp : s - ((0 : ℕ) : ℝ) = s), norm_smul, Real.norm_eq_abs]
      have habs : |μ| ≤ max |a| |b| :=
        abs_le.2 ⟨by linarith [neg_le_abs a, le_max_left |a| |b|],
          by linarith [le_abs_self b, le_max_right |a| |b|]⟩
      exact mul_le_mul_of_nonneg_right habs (norm_nonneg u)
    · let u₁ : E (s - (1 : ℕ)) := NormedScale.incl (sub_le_self s (Nat.cast_nonneg 1)) u
      let L : ℝ →L[ℝ] E (s - (1 : ℕ)) := (ContinuousLinearMap.id ℝ ℝ).smulRight u₁
      have heq : scaleSlice (fun μ : ℝ ↦ μ • u) 1 = L := funext fun μ ↦ by
        simp only [scaleSlice_apply, map_smul, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, L, u₁]
      refine ⟨|γ| * ‖L‖, ?_⟩
      rintro _ ⟨μ, _, rfl⟩; dsimp only
      rw [heq, pow_one, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
      exact mul_le_mul_of_nonneg_right (le_abs_self γ) (norm_nonneg L)

/-- Any nonempty open parameter domain over a nontrivial scale level admits an element of
`ParamWeightedSpace` with strictly positive norm. -/
theorem exists_pos_norm_paramWeightedSpace {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {E : ℝ → Type*} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)] [NormedScale E]
    (q : ℕ) (s : ℝ) (γ : ℝ≥0) (O : TopologicalSpace.Opens P) (hO : (O : Set P).Nonempty)
    [Nontrivial (E s)] :
    ∃ f : ParamWeightedSpace P E q s γ O, f ≠ 0 ∧ 0 < ‖f‖ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E s)
  let f : ParamWeightedSpace P E q s γ O :=
    ⟨fun _ ↦ u, isParamWeighted_const q s γ (O : Set P) u⟩
  have hnorm : ‖f‖ = ‖u‖ := paramWeightedNorm_const q s γ hO u
  refine ⟨f, fun h0 ↦ hu ?_, by rw [hnorm]; exact norm_pos_iff.2 hu⟩
  have hpt : f hO.some = (0 : E s) := by
    have := congrArg (fun g : ParamWeightedSpace P E q s γ O ↦ (g : P → E s) hO.some) h0
    simpa only [ParamWeightedSpace.coe_zero, Pi.zero_apply] using this
  exact hpt

/-- Existence of a positive-norm element in `ParamWeightedSpace` on `𝕋²` over `(1, 2)`. -/
theorem exists_nontrivial_paramWeightedSpace (s : ℝ) (γ : ℝ≥0) :
    ∃ f : ParamWeightedSpace ℝ (UnitAddTorus.RealFracSobolev (Fin 2))
        1 s γ ⟨Set.Ioo 1 2, isOpen_Ioo⟩,
      f ≠ 0 ∧ 0 < ‖f‖ := by
  obtain ⟨u, hu, _⟩ := UnitAddTorus.RealFracSobolev.exists_nonzero_finTwo s
  have : Nontrivial (UnitAddTorus.RealFracSobolev (Fin 2) s) := ⟨⟨u, 0, hu⟩⟩
  exact exists_pos_norm_paramWeightedSpace 1 s γ ⟨Set.Ioo 1 2, isOpen_Ioo⟩
    ⟨(3 / 2 : ℝ), by norm_num, by norm_num⟩

/-- An unbounded family `f` on `O` fails `IsParamWeighted q s γ O f` even when `0 ≤ γ`. -/
theorem not_isParamWeighted_of_unbounded {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {E : ℝ → Type*} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)] [NormedScale E]
    (q : ℕ) (s γ : ℝ) (O : Set P) (f : P → E s)
    (hunb : ¬ BddAbove ((fun μ ↦ ‖f μ‖) '' O)) :
    ¬ IsParamWeighted q s γ O f := by
  intro hf
  have hbdd := hf.2 0 (Nat.zero_le q)
  refine hunb ?_
  rcases hbdd with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have h0 := hB ⟨μ, hμ, rfl⟩
  dsimp only at h0
  rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero, scaleSlice_apply,
    norm_incl_of_eq (by simp : s - ((0 : ℕ) : ℝ) = s)] at h0

end Witnesses

end WeightedSobolev

end
end
