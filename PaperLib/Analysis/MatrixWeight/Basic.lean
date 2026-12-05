module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Weights, Unit-Interval Dyadic Lattice, Matrix-Weighted $L^2_W$, and Convex-Body Averages

Layer 3 infrastructure for matrix-weighted harmonic analysis on $\mathbb{R}$ and $[0, 1)$,
reusing `Matrix.weightedNorm` (`PaperLib.Analysis.Matrix.WeightedNorm`) and
`PaperLib.MeasureTheory.dyadicInterval1D` (`PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic`).
-/

@[expose] public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  RealInnerProductSpace

/-! ### Section 1: Matrix-Weighted Euclidean Norm and Matrix Integrals -/

namespace Matrix
section WeightedNormExtra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp, grind =] theorem weightedNorm_zero_matrix (v : EuclideanSpace ℝ ι) :
    weightedNorm (0 : Matrix ι ι ℝ) v = 0 := by simp [weightedNorm_def]

/-- For `A.PosSemidef`, `weightedNorm A v = ‖(CFC.sqrt A).toEuclideanLin v‖`. -/
theorem weightedNorm_eq_norm_sqrt {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ ι) : weightedNorm A v = ‖(CFC.sqrt A).toEuclideanLin v‖ := by
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq]
  exact weightedNorm_eq_norm_toEuclideanLin (by rw [htr, CFC.sqrt_mul_sqrt_self A hA.nonneg]) v

/-- Monotonicity of `weightedNorm` in the Loewner order on real matrices. -/
theorem weightedNorm_mono {A B : Matrix ι ι ℝ} (hAB : A ≤ B) (v : EuclideanSpace ℝ ι) :
    weightedNorm A v ≤ weightedNorm B v := by
  rw [weightedNorm_def, weightedNorm_def]; refine Real.sqrt_le_sqrt ?_
  have hdot := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg v.ofLp
  have hsub : 0 ≤ ⟪v, (B - A).toEuclideanLin v⟫_ℝ := by
    simpa only [toEuclideanCLM_apply, star_trivial] using
      (inner_toEuclideanCLM (B - A) v v).symm ▸ hdot
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hsub; linarith

/-- Nonnegative scalar scaling of `weightedNorm` in the matrix argument. -/
theorem weightedNorm_smul_matrix {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : weightedNorm (c • A) v = Real.sqrt c * weightedNorm A v := by
  rw [weightedNorm_def, weightedNorm_def, map_smul, LinearMap.smul_apply, inner_smul_right,
    Real.sqrt_mul hc]

theorem weightedNorm_sq_smul_matrix {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : weightedNorm (c • A) v ^ 2 = c * weightedNorm A v ^ 2 := by
  rw [weightedNorm_smul_matrix hc, mul_pow, Real.sq_sqrt hc]

/-- Congruence identity `weightedNorm (Bᴴ * A * B) v = weightedNorm A (B.toEuclideanLin v)`. -/
theorem weightedNorm_conjTranspose_mul_mul (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    weightedNorm (Bᴴ * A * B) v = weightedNorm A (B.toEuclideanLin v) := by
  rw [weightedNorm_def, weightedNorm_def, ← inner_toEuclideanLin_toEuclideanLin]

theorem weightedNorm_mul_mul_of_isHermitian {A B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (v : EuclideanSpace ℝ ι) :
    weightedNorm (B * A * B) v = weightedNorm A (B.toEuclideanLin v) := by
  simpa only [hB.eq] using weightedNorm_conjTranspose_mul_mul A B v

theorem weightedNorm_sq_mul_mul_of_isHermitian {A B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (v : EuclideanSpace ℝ ι) :
    weightedNorm (B * A * B) v ^ 2 = weightedNorm A (B.toEuclideanLin v) ^ 2 := by
  rw [weightedNorm_mul_mul_of_isHermitian hB]

/-- Cancellation congruence identity for positive-definite `W`. -/
theorem weightedNorm_mul_mul_inv {W A : Matrix ι ι ℝ} (hW : W.PosDef) (v : EuclideanSpace ℝ ι) :
    weightedNorm (W * A * W) (W⁻¹.toEuclideanLin v) = weightedNorm A v := by
  rw [weightedNorm_mul_mul_of_isHermitian hW.isHermitian, ← toEuclideanCLM_apply,
    ← toEuclideanCLM_apply, toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hW.det_pos.ne']

theorem weightedNorm_sq_mul_mul_inv {W A : Matrix ι ι ℝ} (hW : W.PosDef) (v : EuclideanSpace ℝ ι) :
    weightedNorm (W * A * W) (W⁻¹.toEuclideanLin v) ^ 2 = weightedNorm A v ^ 2 := by
  rw [weightedNorm_mul_mul_inv hW]

/-- Joint measurability of `x ↦ weightedNorm (W x) (f x)`. -/
@[fun_prop] theorem measurable_weightedNorm {α : Type*} [MeasurableSpace α] {W : α → Matrix ι ι ℝ}
    {f : α → EuclideanSpace ℝ ι} (hW : Measurable W) (hf : Measurable f) :
    Measurable fun x ↦ weightedNorm (W x) (f x) := by
  have hcont : Continuous fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
      Real.sqrt ⟪p.2, toEuclideanCLM (𝕜 := ℝ) p.1 p.2⟫_ℝ :=
    Real.continuous_sqrt.comp (continuous_snd.inner continuous_uncurry_toEuclideanCLM)
  simpa only [weightedNorm_def, toEuclideanCLM_apply, Function.comp_def] using
    hcont.measurable.comp (hW.prodMk hf)

end WeightedNormExtra

section MatrixIntegral

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι] [DecidableEq ι]

private noncomputable def evalEuclideanCLM (v : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A.toEuclideanLin v, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }

private lemma evalEuclideanCLM_apply (v : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    evalEuclideanCLM v A = A.toEuclideanLin v := rfl

private lemma dotProduct_mulVec_eq_inner (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    star v ⬝ᵥ A *ᵥ v = ⟪WithLp.toLp 2 v, A.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ := by
  rw [← toEuclideanCLM_apply, inner_toEuclideanCLM, star_trivial]

private lemma ae_restrict_of_forall_mem_pred {β : Type*} [MeasurableSpace β]
    [NormedAddCommGroup β] [BorelSpace β] {W : α → β} {s : Set α}
    (hmeas : AEStronglyMeasurable W (μ.restrict s)) {P : Set β}
    (hP_meas : MeasurableSet P) (hP : ∀ x ∈ s, W x ∈ P) : ∀ᵐ x ∂(μ.restrict s), W x ∈ P := by
  set W' := hmeas.mk W; have hEq : W =ᵐ[μ.restrict s] W' := hmeas.ae_eq_mk
  obtain ⟨T, hET, hT_meas, hT_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hEq)
  rw [Measure.restrict_apply hT_meas] at hT_null
  have hzero : (μ.restrict s) (W' ⁻¹' P)ᶜ = 0 := by
    rw [Measure.restrict_apply (hmeas.stronglyMeasurable_mk.measurable hP_meas).compl]
    exact measure_mono_null (s := (W' ⁻¹' P)ᶜ ∩ s) (t := T ∩ s) (fun x ⟨hxA, hxs⟩ ↦
      ⟨hET fun hW ↦ hxA (show W' x ∈ P by rw [← hW]; exact hP x hxs), hxs⟩) hT_null
  exact hEq.symm.mp ((ae_iff.mpr hzero).mono fun _ hx hEqx ↦ hEqx ▸ hx)

/-- Evaluating a matrix set integral on a vector commutes with integration. -/
theorem setIntegral_toEuclideanLin {W : α → Matrix ι ι ℝ} {s : Set α}
    (hW : IntegrableOn W s μ) (v : EuclideanSpace ℝ ι) :
    (∫ x in s, W x ∂μ).toEuclideanLin v = ∫ x in s, (W x).toEuclideanLin v ∂μ := by
  simpa only [evalEuclideanCLM_apply] using ((evalEuclideanCLM v).integral_comp_comm hW).symm

/-- Bilinear form of a matrix set integral equals the set integral of pointwise bilinear forms. -/
theorem inner_setIntegral_toEuclideanLin {W : α → Matrix ι ι ℝ} {s : Set α}
    (hW : IntegrableOn W s μ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, (∫ x in s, W x ∂μ).toEuclideanLin v⟫_ℝ = ∫ x in s, ⟪u, (W x).toEuclideanLin v⟫_ℝ ∂μ := by
  rw [setIntegral_toEuclideanLin hW v]; simp_rw [← evalEuclideanCLM_apply]
  exact ((innerSL ℝ u).integral_comp_comm ((evalEuclideanCLM v).integrable_comp hW)).symm

/-- Evaluating a matrix set average on a vector commutes with averaging. -/
theorem setAverage_toEuclideanLin {W : α → Matrix ι ι ℝ} {s : Set α}
    (hW : IntegrableOn W s μ) (v : EuclideanSpace ℝ ι) :
    (⨍ x in s, W x ∂μ).toEuclideanLin v = ⨍ x in s, (W x).toEuclideanLin v ∂μ := by
  simp only [setAverage_eq, map_smul, LinearMap.smul_apply, setIntegral_toEuclideanLin hW v]

/-- Bilinear form of a matrix set average equals the set average of pointwise bilinear forms. -/
theorem inner_setAverage_toEuclideanLin {W : α → Matrix ι ι ℝ} {s : Set α}
    (hW : IntegrableOn W s μ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, (⨍ x in s, W x ∂μ).toEuclideanLin v⟫_ℝ = ⨍ x in s, ⟪u, (W x).toEuclideanLin v⟫_ℝ ∂μ := by
  simp only [setAverage_eq, inner_smul_right, map_smul, LinearMap.smul_apply,
    inner_setIntegral_toEuclideanLin hW u v, smul_eq_mul]

private lemma isHermitian_integral_aux {W : α → Matrix ι ι ℝ} (hW : Integrable W μ)
    (hH : ∀ᵐ x ∂μ, (W x).IsHermitian) : (∫ x, W x ∂μ).IsHermitian := by
  let L : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Aᴴ, map_add' := conjTranspose_add, map_smul' := fun _ _ ↦ by simp }
  change L (∫ x, W x ∂μ) = ∫ x, W x ∂μ
  rw [← L.integral_comp_comm hW]; exact integral_congr_ae (hH.mono fun _ hx ↦ hx.eq)

/-- Set integral of a pointwise positive-semidefinite integrable matrix field is PSD. -/
theorem posSemidef_setIntegral {W : α → Matrix ι ι ℝ} {s : Set α} (hW : IntegrableOn W s μ)
    (hP : ∀ x ∈ s, (W x).PosSemidef) : (∫ x in s, W x ∂μ).PosSemidef := by
  have hP_ae := ae_restrict_of_forall_mem_pred hW.aestronglyMeasurable
    isClosed_setOfPred_posSemidef.measurableSet hP
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_integral_aux hW (hP_ae.mono fun _ hx ↦ hx.isHermitian)) fun v ↦ ?_
  rw [dotProduct_mulVec_eq_inner, inner_setIntegral_toEuclideanLin hW]
  exact integral_nonneg_of_ae (hP_ae.mono fun x hx ↦ show 0 ≤ ⟪WithLp.toLp 2 v,
    (W x).toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ by
      rw [← dotProduct_mulVec_eq_inner]; exact hx.dotProduct_mulVec_nonneg v)

/-- Set average of a pointwise positive-semidefinite integrable matrix field is PSD. -/
theorem posSemidef_setAverage {W : α → Matrix ι ι ℝ} {s : Set α} (hW : IntegrableOn W s μ)
    (hP : ∀ x ∈ s, (W x).PosSemidef) : (⨍ x in s, W x ∂μ).PosSemidef := by
  rw [setAverage_eq]; exact (posSemidef_setIntegral hW hP).smul (inv_nonneg.mpr measureReal_nonneg)

/-- Set integral of a pointwise PD integrable matrix field over a positive-measure set is PD. -/
theorem posDef_setIntegral {W : α → Matrix ι ι ℝ} {s : Set α} (hW : IntegrableOn W s μ)
    (hs : 0 < μ s) (hP : ∀ x ∈ s, (W x).PosDef) : (∫ x in s, W x ∂μ).PosDef := by
  have hP_ae := ae_restrict_of_forall_mem_pred hW.aestronglyMeasurable
    TauCeti.measurableSet_setOfPred_posDef hP
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_integral_aux hW (hP_ae.mono fun _ hx ↦ hx.isHermitian)) fun v hv ↦ ?_
  rw [dotProduct_mulVec_eq_inner, inner_setIntegral_toEuclideanLin hW]
  let v' : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  let g : α → ℝ := fun x ↦ ⟪v', (W x).toEuclideanLin v'⟫_ℝ
  have hg_pos : ∀ᵐ x ∂(μ.restrict s), 0 < g x := hP_ae.mono fun x hx ↦
    show 0 < ⟪v', (W x).toEuclideanLin v'⟫_ℝ by
      rw [← dotProduct_mulVec_eq_inner]; exact hx.dotProduct_mulVec_pos hv
  rw [integral_pos_iff_support_of_nonneg_ae (hg_pos.mono fun _ hx ↦ hx.le)
    ((innerSL ℝ v').integrable_comp ((evalEuclideanCLM v').integrable_comp hW))]
  have hcompl : (μ.restrict s) (Function.support g)ᶜ = 0 :=
    ae_iff.mp (hg_pos.mono fun _ hx ↦ hx.ne')
  have hle := measure_union_le (μ := μ.restrict s) (Function.support g) (Function.support g)ᶜ
  rw [Set.union_compl_self, hcompl, add_zero, Measure.restrict_apply_univ] at hle
  exact hs.trans_le hle

/-- Set average of a pointwise PD integrable matrix field over a positive finite set is PD. -/
theorem posDef_setAverage {W : α → Matrix ι ι ℝ} {s : Set α} (hW : IntegrableOn W s μ)
    (hs0 : 0 < μ s) (hsTop : μ s ≠ ⊤) (hP : ∀ x ∈ s, (W x).PosDef) :
    (⨍ x in s, W x ∂μ).PosDef := by
  rw [setAverage_eq]; exact (posDef_setIntegral hW hs0 hP).smul
    (inv_pos.mpr (by rw [measureReal_def]; exact ENNReal.toReal_pos hs0.ne' hsTop))
end MatrixIntegral

end Matrix

/-! ### Section 2: Unit-Interval Dyadic Lattice -/

namespace MeasureTheory

/-- Canonical combinatorial index for a half-open dyadic subinterval
`[idx · 2^{-level}, (idx + 1) · 2^{-level}) ⊆ [0, 1)`. -/
@[ext] structure UnitDyadic where
  /-- Dyadic generation (level) `n ∈ ℕ`. -/
  level : ℕ
  /-- Position index `0 ≤ k < 2 ^ level`. -/
  idx : ℕ
  /-- Upper bound ensuring the interval lies inside `[0, 1)`. -/
  idx_lt : idx < 2 ^ level
  deriving DecidableEq

namespace UnitDyadic

/-- `UnitDyadic` is countable via `(level, idx)`. -/
instance instCountable : Countable UnitDyadic :=
  Function.Injective.countable (f := fun I : UnitDyadic ↦ (I.level, I.idx)) fun _ _ h ↦
    UnitDyadic.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The root dyadic interval `[0, 1)` at level `0` and index `0`. -/
def root : UnitDyadic := ⟨0, 0, by norm_num⟩

@[simp, grind =] theorem root_level : root.level = 0 := rfl

@[simp, grind =] theorem root_idx : root.idx = 0 := rfl

/-- The dyadic length `2 ^ (-level)` of a unit-interval dyadic interval. -/
noncomputable def length (I : UnitDyadic) : ℝ := (2 : ℝ) ^ (-(I.level : ℤ))

theorem length_def (I : UnitDyadic) : I.length = (2 : ℝ) ^ (-(I.level : ℤ)) := rfl

@[simp, grind =] theorem length_root : root.length = 1 := by simp [length_def]

theorem length_pos (I : UnitDyadic) : 0 < I.length := zpow_pos two_pos _

/-- The left endpoint `idx · 2^{-level}` of `I`. -/
noncomputable def leftEndpoint (I : UnitDyadic) : ℝ := (I.idx : ℝ) * I.length

theorem leftEndpoint_def (I : UnitDyadic) : I.leftEndpoint = (I.idx : ℝ) * I.length := rfl

/-- The right endpoint `(idx + 1) · 2^{-level}` of `I`. -/
noncomputable def rightEndpoint (I : UnitDyadic) : ℝ := ((I.idx : ℝ) + 1) * I.length

theorem rightEndpoint_def (I : UnitDyadic) : I.rightEndpoint = ((I.idx : ℝ) + 1) * I.length := rfl

theorem leftEndpoint_lt_rightEndpoint (I : UnitDyadic) : I.leftEndpoint < I.rightEndpoint := by
  rw [leftEndpoint_def, rightEndpoint_def]; linarith [I.length_pos]

/-- The underlying half-open subinterval of `[0, 1)` realized via `dyadicInterval1D`. -/
noncomputable def toSet (I : UnitDyadic) : Set ℝ := dyadicInterval1D (I.level : ℤ) (I.idx : ℤ)

theorem toSet_def (I : UnitDyadic) : I.toSet = dyadicInterval1D (I.level : ℤ) (I.idx : ℤ) := rfl

theorem toSet_eq_Ico (I : UnitDyadic) : I.toSet = Set.Ico I.leftEndpoint I.rightEndpoint := by
  simp [toSet_def, dyadicInterval1D_def, leftEndpoint_def, rightEndpoint_def, length_def]

@[simp, grind =] theorem mem_toSet {I : UnitDyadic} {x : ℝ} :
    x ∈ I.toSet ↔ I.leftEndpoint ≤ x ∧ x < I.rightEndpoint := by rw [toSet_eq_Ico, Set.mem_Ico]

theorem toSet_root : root.toSet = Set.Ico (0 : ℝ) 1 := by
  simp [toSet_eq_Ico, leftEndpoint_def, rightEndpoint_def]

theorem toSet_subset_Ico (I : UnitDyadic) : I.toSet ⊆ Set.Ico (0 : ℝ) 1 :=
  dyadicInterval1D_subset_Ico (Int.natCast_nonneg _) (by exact_mod_cast I.idx_lt)

@[measurability] theorem measurableSet_toSet (I : UnitDyadic) : MeasurableSet I.toSet :=
  measurableSet_dyadicInterval1D _ _

theorem volume_toSet (I : UnitDyadic) : volume I.toSet = ENNReal.ofReal I.length :=
  volume_dyadicInterval1D _ _

theorem volume_real_toSet (I : UnitDyadic) : volume.real I.toSet = I.length :=
  volume_real_dyadicInterval1D _ _

theorem volume_toSet_pos (I : UnitDyadic) : 0 < volume I.toSet :=
  volume_toSet I ▸ ENNReal.ofReal_pos.mpr I.length_pos

theorem volume_toSet_ne_top (I : UnitDyadic) : volume I.toSet ≠ ⊤ :=
  volume_toSet I ▸ ENNReal.ofReal_ne_top

theorem nonempty_toSet (I : UnitDyadic) : I.toSet.Nonempty :=
  ⟨I.leftEndpoint, mem_toSet.mpr ⟨le_rfl, I.leftEndpoint_lt_rightEndpoint⟩⟩

theorem toSet_injective : Function.Injective UnitDyadic.toSet := fun I J hEq ↦ by
  have hlen : I.length = J.length := by rw [← volume_real_toSet, ← volume_real_toSet, hEq]
  have hlev : I.level = J.level := by
    have := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hlen; omega
  have hleft : I.leftEndpoint = J.leftEndpoint := le_antisymm
    (mem_toSet.mp (hEq.symm ▸ mem_toSet.mpr ⟨le_rfl, J.leftEndpoint_lt_rightEndpoint⟩)).1
    (mem_toSet.mp (hEq ▸ mem_toSet.mpr ⟨le_rfl, I.leftEndpoint_lt_rightEndpoint⟩)).1
  rw [leftEndpoint_def, leftEndpoint_def, hlen] at hleft
  exact UnitDyadic.ext hlev (by exact_mod_cast mul_right_cancel₀ J.length_pos.ne' hleft)

/-- Left dyadic child `[2k · 2^{-(n+1)}, (2k+1) · 2^{-(n+1)})`. -/
def leftChild (I : UnitDyadic) : UnitDyadic :=
  ⟨I.level + 1, 2 * I.idx, by rw [pow_succ']; have := I.idx_lt; omega⟩

/-- Right dyadic child `[(2k+1) · 2^{-(n+1)}, (2k+2) · 2^{-(n+1)})`. -/
def rightChild (I : UnitDyadic) : UnitDyadic :=
  ⟨I.level + 1, 2 * I.idx + 1, by rw [pow_succ']; have := I.idx_lt; omega⟩

@[simp, grind =] theorem leftChild_level (I : UnitDyadic) : I.leftChild.level = I.level + 1 := rfl

@[simp, grind =] theorem leftChild_idx (I : UnitDyadic) : I.leftChild.idx = 2 * I.idx := rfl

@[simp, grind =] theorem rightChild_level (I : UnitDyadic) : I.rightChild.level = I.level + 1 := rfl

@[simp, grind =] theorem rightChild_idx (I : UnitDyadic) : I.rightChild.idx = 2 * I.idx + 1 := rfl

/-- `UnitDyadic` is nontrivial (`root ≠ root.leftChild`). -/
instance instNontrivial : Nontrivial UnitDyadic :=
  ⟨⟨root, root.leftChild, fun h ↦ by have := congrArg level h; simp at this⟩⟩

theorem length_leftChild (I : UnitDyadic) : I.leftChild.length = I.length / 2 := by
  rw [length_def, length_def, leftChild_level, Nat.cast_add, Nat.cast_one, neg_add,
    zpow_add₀ two_ne_zero]; norm_num; ring

theorem length_rightChild (I : UnitDyadic) : I.rightChild.length = I.length / 2 := by
  rw [length_def, length_def, rightChild_level, Nat.cast_add, Nat.cast_one, neg_add,
    zpow_add₀ two_ne_zero]; norm_num; ring

theorem toSet_eq_leftChild_union_rightChild (I : UnitDyadic) :
    I.toSet = I.leftChild.toSet ∪ I.rightChild.toSet := by
  simpa [toSet_def, dyadicInterval1DEven_def, dyadicInterval1DOdd_def] using
    dyadicInterval1D_eq_even_union_odd (I.level : ℤ) (I.idx : ℤ)

theorem disjoint_leftChild_rightChild (I : UnitDyadic) :
    Disjoint I.leftChild.toSet I.rightChild.toSet := by
  simpa [toSet_def, dyadicInterval1DEven_def, dyadicInterval1DOdd_def] using
    disjoint_dyadicInterval1DEven_odd (I.level : ℤ) (I.idx : ℤ)

theorem leftChild_toSet_subset (I : UnitDyadic) : I.leftChild.toSet ⊆ I.toSet :=
  I.toSet_eq_leftChild_union_rightChild ▸ Set.subset_union_left

theorem rightChild_toSet_subset (I : UnitDyadic) : I.rightChild.toSet ⊆ I.toSet :=
  I.toSet_eq_leftChild_union_rightChild ▸ Set.subset_union_right

/-- Predicate stating that `I` is a right dyadic child (`Odd I.idx`). -/
def isRightChild (I : UnitDyadic) : Prop := Odd I.idx

@[simp, grind =] theorem isRightChild_iff {I : UnitDyadic} : I.isRightChild ↔ Odd I.idx := Iff.rfl

/-- Predicate stating that `I` is a left dyadic child (`0 < I.level ∧ Even I.idx`). -/
def isLeftChild (I : UnitDyadic) : Prop := 0 < I.level ∧ Even I.idx

@[simp, grind =] theorem isLeftChild_iff {I : UnitDyadic} :
    I.isLeftChild ↔ 0 < I.level ∧ Even I.idx := Iff.rfl

theorem isRightChild_rightChild (I : UnitDyadic) : I.rightChild.isRightChild := ⟨I.idx, rfl⟩

theorem not_isRightChild_leftChild (I : UnitDyadic) : ¬ I.leftChild.isRightChild := by
  rw [isRightChild_iff, leftChild_idx, Nat.not_odd_iff_even]; exact ⟨I.idx, by ring⟩

theorem not_isRightChild_root : ¬ root.isRightChild := by
  rw [isRightChild_iff, root_idx]; exact Nat.not_odd_zero

theorem isLeftChild_leftChild (I : UnitDyadic) : I.leftChild.isLeftChild :=
  ⟨Nat.succ_pos _, ⟨I.idx, by simp [two_mul]⟩⟩

theorem not_isLeftChild_rightChild (I : UnitDyadic) : ¬ I.rightChild.isLeftChild := by
  rintro ⟨_, he⟩; rw [rightChild_idx, ← Nat.not_odd_iff_even] at he; exact he ⟨I.idx, rfl⟩

theorem not_isLeftChild_root : ¬ root.isLeftChild := by simp

theorem child_predicates_witness :
    Nontrivial UnitDyadic ∧ root.leftChild.isLeftChild ∧ ¬ root.leftChild.isRightChild ∧
      root.rightChild.isRightChild ∧ ¬ root.rightChild.isLeftChild ∧
      ¬ root.isLeftChild ∧ ¬ root.isRightChild :=
  ⟨inferInstance, by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- Dyadic parent of `I` (with `root.parent = root`). -/
def parent (I : UnitDyadic) : UnitDyadic :=
  ⟨I.level - 1, I.idx / 2, by
    cases h : I.level with
    | zero => have hi := I.idx_lt; rw [h, pow_zero] at hi; simp [show I.idx = 0 by omega]
    | succ n => have hi := I.idx_lt; rw [h, pow_succ'] at hi; simp only [Nat.add_sub_cancel]; omega⟩

@[simp, grind =] theorem parent_level (I : UnitDyadic) : I.parent.level = I.level - 1 := rfl

@[simp, grind =] theorem parent_idx (I : UnitDyadic) : I.parent.idx = I.idx / 2 := rfl

@[simp, grind =] theorem parent_leftChild (I : UnitDyadic) : I.leftChild.parent = I := by
  ext <;> simp

@[simp, grind =] theorem parent_rightChild (I : UnitDyadic) : I.rightChild.parent = I := by
  ext <;> simp; omega

theorem leftChild_parent_of_isLeftChild {I : UnitDyadic} (h : I.isLeftChild) :
    I.parent.leftChild = I := by obtain ⟨_, ⟨k, hk⟩⟩ := h; ext <;> [simp; simp [hk]] <;> omega

theorem rightChild_parent_of_isRightChild {I : UnitDyadic} (h : I.isRightChild) :
    I.parent.rightChild = I := by
  obtain ⟨k, hk⟩ := h
  have hpos : 0 < I.level := by
    by_contra h0; have := I.idx_lt; rw [show I.level = 0 by omega, pow_zero] at this; omega
  ext <;> [simp; simp [hk]] <;> omega

theorem toSet_subset_parent (I : UnitDyadic) : I.toSet ⊆ I.parent.toSet := by
  by_cases h0 : I.level = 0
  · have hi := I.idx_lt; rw [h0, pow_zero] at hi
    rw [show I = root from UnitDyadic.ext h0 (by simp; omega)]; exact subset_rfl
  · rcases Nat.even_or_odd I.idx with he | ho
    · conv_lhs => rw [← leftChild_parent_of_isLeftChild ⟨by omega, he⟩]
      exact I.parent.leftChild_toSet_subset
    · conv_lhs => rw [← rightChild_parent_of_isRightChild ho]
      exact I.parent.rightChild_toSet_subset

/-- Distinct `UnitDyadic` intervals of the same level are disjoint. -/
theorem disjoint_of_level_eq_ne {I J : UnitDyadic} (hlev : I.level = J.level) (hne : I ≠ J) :
    Disjoint I.toSet J.toSet := by
  rw [toSet_def, toSet_def, hlev]
  exact disjoint_dyadicInterval1D_of_ne fun h ↦ hne (UnitDyadic.ext hlev (by exact_mod_cast h))

/-- Dyadic nesting: any two `UnitDyadic` intervals satisfy `I ⊆ J`, `J ⊆ I`, or `Disjoint I J`. -/
theorem subset_or_disjoint (I J : UnitDyadic) :
    I.toSet ⊆ J.toSet ∨ J.toSet ⊆ I.toSet ∨ Disjoint I.toSet J.toSet := by
  wlog h : J.level ≤ I.level generalizing I J
  · rcases this J I (by omega) with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3.symm)
  rcases dyadicInterval1D_subset_or_disjoint (ℓ := (J.level : ℤ)) (ℓ' := (I.level : ℤ))
    (a := (J.idx : ℤ)) (a' := (I.idx : ℤ)) (by exact_mod_cast h) with hsub | hdisj
  · exact Or.inl hsub
  · exact Or.inr (Or.inr hdisj)

/-- The unique level-`n` dyadic interval containing `x ∈ [0, 1)`. -/
noncomputable def containing (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) : UnitDyadic :=
  ⟨n, ⌊x * (2 : ℝ) ^ n⌋₊, by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [Nat.floor_lt (mul_nonneg hx.1 h2.le)]; simpa using mul_lt_mul_of_pos_right hx.2 h2⟩

@[simp, grind =] theorem containing_level (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (containing n x hx).level = n := rfl

theorem mem_containing (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    x ∈ (containing n x hx).toSet := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [mem_toSet, leftEndpoint_def, rightEndpoint_def, length_def, containing_level, zpow_neg,
    zpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ h2, lt_div_iff₀ h2]
  exact ⟨Nat.floor_le (mul_nonneg hx.1 h2.le), Nat.lt_floor_add_one _⟩

theorem existsUnique_level_mem (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃! I : UnitDyadic, I.level = n ∧ x ∈ I.toSet :=
  ⟨containing n x hx, ⟨rfl, mem_containing n hx⟩, fun _ ⟨hl, hm⟩ ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_of_level_eq_ne hl hne) hm (mem_containing n hx)⟩

/-- The finite set of all `UnitDyadic` intervals at level `n`. -/
def levelFinset (n : ℕ) : Finset UnitDyadic :=
  (Finset.range (2 ^ n)).attach.map
    ⟨fun k ↦ ⟨n, k.1, Finset.mem_range.mp k.2⟩, fun _ _ h ↦ Subtype.ext (congrArg idx h)⟩

@[simp, grind =] theorem mem_levelFinset {n : ℕ} {I : UnitDyadic} :
    I ∈ levelFinset n ↔ I.level = n := by
  simp only [levelFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  exact ⟨fun ⟨_, _, h⟩ ↦ by cases h; rfl,
    fun h ↦ ⟨I.idx, h ▸ I.idx_lt, UnitDyadic.ext h.symm rfl⟩⟩

theorem card_levelFinset (n : ℕ) : (levelFinset n).card = 2 ^ n := by simp [levelFinset]

theorem sum_length_levelFinset (n : ℕ) : ∑ I ∈ levelFinset n, I.length = 1 := by
  rw [Finset.sum_congr rfl fun I hI ↦ by rw [length_def, mem_levelFinset.mp hI], Finset.sum_const,
    card_levelFinset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast,
    mul_inv_cancel₀ (by positivity)]

theorem biUnion_levelFinset (n : ℕ) : ⋃ I ∈ levelFinset n, I.toSet = Set.Ico (0 : ℝ) 1 := by
  ext x; simp only [Set.mem_iUnion, mem_levelFinset, exists_prop]
  exact ⟨fun ⟨I, _, hxI⟩ ↦ I.toSet_subset_Ico hxI,
    fun hx ↦ ⟨containing n x hx, rfl, mem_containing n hx⟩⟩

theorem pairwiseDisjoint_levelFinset (n : ℕ) :
    Set.PairwiseDisjoint (levelFinset n : Set UnitDyadic) UnitDyadic.toSet :=
  fun _ hI _ hJ hne ↦ disjoint_of_level_eq_ne ((mem_levelFinset.mp (Finset.mem_coe.mp hI)).trans
    (mem_levelFinset.mp (Finset.mem_coe.mp hJ)).symm) hne

/-- The finite set of all `UnitDyadic` intervals of level at most `n`. -/
def leLevelFinset (n : ℕ) : Finset UnitDyadic := (Finset.range (n + 1)).biUnion levelFinset

@[simp, grind =] theorem mem_leLevelFinset {n : ℕ} {I : UnitDyadic} :
    I ∈ leLevelFinset n ↔ I.level ≤ n := by
  simp only [leLevelFinset, Finset.mem_biUnion, Finset.mem_range, mem_levelFinset]
  exact ⟨fun ⟨_, hm, h⟩ ↦ by omega, fun h ↦ ⟨I.level, by omega, rfl⟩⟩

/-- The finite set of all right-child `UnitDyadic` intervals at level `n`. -/
def rightLevelFinset : ℕ → Finset UnitDyadic
  | 0 => ∅
  | m + 1 => (levelFinset m).image rightChild

@[simp, grind =] theorem rightLevelFinset_zero : rightLevelFinset 0 = ∅ := rfl

@[simp, grind =] theorem mem_rightLevelFinset {n : ℕ} {I : UnitDyadic} :
    I ∈ rightLevelFinset n ↔ I.level = n ∧ I.isRightChild := by
  cases n with
  | zero =>
    simp only [rightLevelFinset_zero, Finset.notMem_empty, false_iff, not_and]
    intro h0 ⟨k, hk⟩; have hi := I.idx_lt; rw [h0, pow_zero] at hi; omega
  | succ m =>
    simp only [rightLevelFinset, Finset.mem_image, mem_levelFinset]
    exact ⟨fun ⟨J, hJ, hEq⟩ ↦ hEq ▸ ⟨by simp [hJ], isRightChild_rightChild J⟩,
      fun ⟨hl, hr⟩ ↦ ⟨I.parent, by simp [hl], rightChild_parent_of_isRightChild hr⟩⟩

theorem card_rightLevelFinset_succ (m : ℕ) : (rightLevelFinset (m + 1)).card = 2 ^ m := by
  rw [rightLevelFinset, Finset.card_image_of_injective _ (fun _ _ h ↦ by
    simpa using congrArg parent h), card_levelFinset]

theorem sum_length_rightLevelFinset {n : ℕ} (hn : 1 ≤ n) :
    ∑ I ∈ rightLevelFinset n, I.length = 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_congr rfl fun I hI ↦ by rw [length_def, (mem_rightLevelFinset.mp hI).1],
    Finset.sum_const, card_rightLevelFinset_succ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    zpow_neg, zpow_natCast, pow_succ]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h2m]

/-- The finite set of all right-child `UnitDyadic` intervals of level at most `n`. -/
def rightLeLevelFinset (n : ℕ) : Finset UnitDyadic :=
  (Finset.range (n + 1)).biUnion rightLevelFinset

@[simp, grind =] theorem mem_rightLeLevelFinset {n : ℕ} {I : UnitDyadic} :
    I ∈ rightLeLevelFinset n ↔ I.level ≤ n ∧ I.isRightChild := by
  simp only [rightLeLevelFinset, Finset.mem_biUnion, Finset.mem_range, mem_rightLevelFinset]
  exact ⟨fun ⟨_, hm, hl, hr⟩ ↦ ⟨by omega, hr⟩, fun ⟨hl, hr⟩ ↦ ⟨I.level, by omega, rfl, hr⟩⟩

/-- The finite set of level-`n` dyadic subintervals of `K` (empty if `n < K.level`). -/
def subLevelFinset (K : UnitDyadic) (n : ℕ) : Finset UnitDyadic :=
  if h : K.level ≤ n then
    (Finset.range (2 ^ (n - K.level))).attach.map
      ⟨fun j ↦ ⟨n, K.idx * 2 ^ (n - K.level) + j.1, by
        have hj := Finset.mem_range.mp j.2
        have h1 : (K.idx + 1) * 2 ^ (n - K.level) ≤ 2 ^ K.level * 2 ^ (n - K.level) :=
          Nat.mul_le_mul_right _ K.idx_lt
        rw [Nat.add_mul, Nat.one_mul, ← pow_add, Nat.add_sub_of_le h] at h1; omega⟩,
        fun _ _ hEq ↦ Subtype.ext (by have := congrArg idx hEq; dsimp only at this; omega)⟩
  else ∅

theorem mem_subLevelFinset {K I : UnitDyadic} {n : ℕ} (hKn : K.level ≤ n) :
    I ∈ subLevelFinset K n ↔ I.level = n ∧ I.toSet ⊆ K.toSet := by
  have h2m : (2 : ℝ) ^ (n - K.level) * (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(K.level : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  have h2n : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos two_pos _
  have hsub_iff (J : UnitDyadic) (hlev : J.level = n) :
      J.toSet ⊆ K.toSet ↔ K.idx * 2 ^ (n - K.level) ≤ J.idx ∧
        J.idx + 1 ≤ (K.idx + 1) * 2 ^ (n - K.level) := by
    rw [toSet_eq_Ico, toSet_eq_Ico, Set.Ico_subset_Ico_iff J.leftEndpoint_lt_rightEndpoint,
      leftEndpoint_def, leftEndpoint_def, rightEndpoint_def, rightEndpoint_def,
      length_def, length_def, hlev, ← h2m, ← mul_assoc, ← mul_assoc,
      mul_le_mul_iff_left₀ h2n, mul_le_mul_iff_left₀ h2n]
    exact_mod_cast Iff.rfl
  simp only [subLevelFinset, hKn, ↓reduceDIte, Finset.mem_map, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨rfl, (hsub_iff _ rfl).mpr ⟨Nat.le_add_right _ _, ?_⟩⟩
    rw [Nat.add_mul, Nat.one_mul]; change K.idx * 2 ^ (n - K.level) + j + 1 ≤ _; omega
  · rintro ⟨hl, hsub⟩
    obtain ⟨hlo, hhi⟩ := (hsub_iff I hl).mp hsub
    rw [Nat.add_mul, Nat.one_mul] at hhi
    refine ⟨I.idx - K.idx * 2 ^ (n - K.level), by omega, UnitDyadic.ext hl.symm ?_⟩
    change K.idx * 2 ^ (n - K.level) + (I.idx - K.idx * 2 ^ (n - K.level)) = I.idx; omega

theorem card_subLevelFinset {K : UnitDyadic} {n : ℕ} (hKn : K.level ≤ n) :
    (subLevelFinset K n).card = 2 ^ (n - K.level) := by simp [subLevelFinset, hKn]

theorem sum_length_subLevelFinset {K : UnitDyadic} {n : ℕ} (hKn : K.level ≤ n) :
    ∑ I ∈ subLevelFinset K n, I.length = K.length := by
  rw [Finset.sum_congr rfl fun I hI ↦ by rw [length_def, ((mem_subLevelFinset hKn).mp hI).1],
    Finset.sum_const, card_subLevelFinset hKn, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast, ← zpow_add₀ two_ne_zero, length_def]; congr 1; omega

theorem pairwiseDisjoint_subLevelFinset (K : UnitDyadic) (n : ℕ) :
    Set.PairwiseDisjoint (subLevelFinset K n : Set UnitDyadic) UnitDyadic.toSet := by
  by_cases hKn : K.level ≤ n
  · exact fun _ hI _ hJ hne ↦ disjoint_of_level_eq_ne
      (((mem_subLevelFinset hKn).mp (Finset.mem_coe.mp hI)).1.trans
        ((mem_subLevelFinset hKn).mp (Finset.mem_coe.mp hJ)).1.symm) hne
  · simp [subLevelFinset, hKn]

theorem biUnion_subLevelFinset {K : UnitDyadic} {n : ℕ} (hKn : K.level ≤ n) :
    ⋃ I ∈ subLevelFinset K n, I.toSet = K.toSet := by
  ext x; simp only [Set.mem_iUnion, exists_prop, mem_subLevelFinset hKn]
  refine ⟨fun ⟨_, ⟨_, hsub⟩, hxI⟩ ↦ hsub hxI, fun hxK ↦ ?_⟩
  let I := containing n x (K.toSet_subset_Ico hxK)
  have hxI : x ∈ I.toSet := mem_containing n (K.toSet_subset_Ico hxK)
  rcases dyadicInterval1D_subset_or_disjoint (ℓ := (K.level : ℤ)) (ℓ' := (n : ℤ))
      (a := (K.idx : ℤ)) (a' := (I.idx : ℤ)) (by exact_mod_cast hKn) with h | hdisj
  · exact ⟨I, ⟨rfl, h⟩, hxI⟩
  · exact (Set.disjoint_left.mp hdisj hxI hxK).elim

section IntegralAndAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem setIntegral_eq_add_children (I : UnitDyadic) {f : ℝ → E}
    (hf : IntegrableOn f I.toSet volume) :
    ∫ x in I.toSet, f x = (∫ x in I.leftChild.toSet, f x) + ∫ x in I.rightChild.toSet, f x := by
  rw [I.toSet_eq_leftChild_union_rightChild]
  exact setIntegral_union I.disjoint_leftChild_rightChild I.rightChild.measurableSet_toSet
    (hf.mono_set I.leftChild_toSet_subset) (hf.mono_set I.rightChild_toSet_subset)

theorem setAverage_eq_half_add_children (I : UnitDyadic) {f : ℝ → E}
    (hf : IntegrableOn f I.toSet volume) :
    ⨍ x in I.toSet, f x =
      (2 : ℝ)⁻¹ • ((⨍ x in I.leftChild.toSet, f x) + ⨍ x in I.rightChild.toSet, f x) := by
  simp only [setAverage_eq, volume_real_toSet, length_leftChild, length_rightChild,
    div_eq_inv_mul, smul_add, smul_smul]
  rw [I.setIntegral_eq_add_children hf, smul_add, mul_inv, inv_inv,
    show (2 : ℝ)⁻¹ * (2 * I.length⁻¹) = I.length⁻¹ by ring]

theorem setIntegral_eq_sum_subLevelFinset {K : UnitDyadic} {n : ℕ} (hKn : K.level ≤ n)
    {f : ℝ → E} (hf : IntegrableOn f K.toSet volume) :
    ∫ x in K.toSet, f x = ∑ I ∈ subLevelFinset K n, ∫ x in I.toSet, f x := by
  conv_lhs => rw [← biUnion_subLevelFinset hKn]
  exact integral_biUnion_finset (subLevelFinset K n) (fun I _ ↦ I.measurableSet_toSet)
    (pairwiseDisjoint_subLevelFinset K n)
    (fun I hI ↦ hf.mono_set ((mem_subLevelFinset hKn).mp hI).2)

theorem setAverage_eq_sum_subLevelFinset {K : UnitDyadic} {n : ℕ} (hKn : K.level ≤ n)
    {f : ℝ → E} (hf : IntegrableOn f K.toSet volume) :
    ⨍ x in K.toSet, f x =
      ((2 : ℝ) ^ (n - K.level))⁻¹ • ∑ I ∈ subLevelFinset K n, ⨍ x in I.toSet, f x := by
  rw [setAverage_eq, setIntegral_eq_sum_subLevelFinset hKn hf, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [setAverage_eq, smul_smul, volume_real_toSet, volume_real_toSet, length_def, length_def,
    ((mem_subLevelFinset hKn).mp hI).1, zpow_neg, zpow_neg, inv_inv, inv_inv, zpow_natCast,
    zpow_natCast, show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - K.level) * (2 : ℝ) ^ K.level by
      rw [← pow_add, Nat.sub_add_cancel hKn], ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end IntegralAndAverage

/-- The `k`-th dyadic shell interval `[2^{-(k+1)}, 2^{-k}) ⊆ (0, 1)`. -/
def shellInterval (k : ℕ) : UnitDyadic :=
  ⟨k + 1, 1, by
    rw [pow_succ']; exact Nat.one_lt_two.trans_le (Nat.le_mul_of_pos_right 2 (by positivity))⟩

@[simp, grind =] theorem shellInterval_level (k : ℕ) : (shellInterval k).level = k + 1 := rfl

@[simp, grind =] theorem shellInterval_idx (k : ℕ) : (shellInterval k).idx = 1 := rfl

theorem toSet_shellInterval (k : ℕ) :
    (shellInterval k).toSet = Set.Ico ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ((2 : ℝ) ^ (-(k : ℤ))) := by
  rw [toSet_eq_Ico, leftEndpoint_def, rightEndpoint_def, length_def, shellInterval_level,
    shellInterval_idx]; congr 1
  · simp
  · rw [Nat.cast_one, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ two_ne_zero]; norm_num; ring

theorem pairwise_disjoint_shellInterval :
    Pairwise fun k₁ k₂ ↦ Disjoint (shellInterval k₁).toSet (shellInterval k₂).toSet := by
  intro k₁ k₂ hne; wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact (this hne.symm (by omega)).symm
  rw [toSet_shellInterval, toSet_shellInterval, Set.disjoint_left]; intro _ hx₁ hx₂
  have := zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two (by omega : -(k₂ : ℤ) ≤ -((k₁ + 1 : ℕ) : ℤ))
  linarith [hx₁.1, hx₂.2]

theorem iUnion_shellInterval : ⋃ k : ℕ, (shellInterval k).toSet = Set.Ioo (0 : ℝ) 1 := by
  ext x; simp only [Set.mem_iUnion, toSet_shellInterval, Set.mem_Ico, Set.mem_Ioo]
  refine ⟨fun ⟨k, hlo, hhi⟩ ↦ ⟨lt_of_lt_of_le (zpow_pos two_pos _) hlo,
      lt_of_lt_of_le hhi (zpow_le_one_of_nonpos₀ one_le_two (by omega))⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  classical
  have hex : ∃ m : ℕ, (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) ≤ x := by
    obtain ⟨m, hm⟩ := exists_nat_gt x⁻¹
    have h2m : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast
      (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self m))).le
    refine ⟨m, ?_⟩; rw [zpow_neg, zpow_natCast]
    exact (inv_le_comm₀ (by positivity) hx0).mpr (hm.le.trans h2m)
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hk0 : Nat.find hex with
  | zero => simpa using hx1
  | succ m => exact not_le.mp (Nat.find_min hex (by omega : m < Nat.find hex))

/-- Affine transplant of a unit-interval dyadic interval `I` into the `k`-th shell interval. -/
def transplant (k : ℕ) (I : UnitDyadic) : UnitDyadic :=
  ⟨I.level + k + 1, 2 ^ I.level + I.idx, by
    have h1 : 2 ^ I.level + I.idx < 2 ^ (I.level + 1) := by rw [pow_succ]; have := I.idx_lt; omega
    exact h1.trans_le (Nat.pow_le_pow_right two_pos (by omega))⟩

@[simp, grind =] theorem transplant_level (k : ℕ) (I : UnitDyadic) :
    (transplant k I).level = I.level + k + 1 := rfl

@[simp, grind =] theorem transplant_idx (k : ℕ) (I : UnitDyadic) :
    (transplant k I).idx = 2 ^ I.level + I.idx := rfl

theorem transplant_root (k : ℕ) : transplant k root = shellInterval k := by ext <;> simp

theorem length_transplant (k : ℕ) (I : UnitDyadic) :
    (transplant k I).length = I.length * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
  rw [length_def, length_def, transplant_level, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring

theorem toSet_transplant (k : ℕ) (I : UnitDyadic) :
    (transplant k I).toSet =
      (fun t : ℝ ↦ (t + 1) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) '' I.toSet := by
  set c : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)); have hc : 0 < c := zpow_pos two_pos _
  have h2l : (2 : ℝ) ^ I.level * I.length = 1 := by
    rw [length_def, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  have hL : (transplant k I).leftEndpoint = (I.leftEndpoint + 1) * c := by
    rw [leftEndpoint_def, leftEndpoint_def, transplant_idx, length_transplant, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat]; linear_combination h2l * c
  have hR : (transplant k I).rightEndpoint = (I.rightEndpoint + 1) * c := by
    rw [rightEndpoint_def, rightEndpoint_def, transplant_idx, length_transplant, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat]; linear_combination h2l * c
  ext x; rw [mem_toSet, hL, hR, Set.mem_image]
  exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨x / c - 1, mem_toSet.mpr
      ⟨le_sub_iff_add_le.mpr ((le_div_iff₀ hc).mpr hlo),
        sub_lt_iff_lt_add.mpr ((div_lt_iff₀ hc).mpr hhi)⟩,
      by rw [sub_add_cancel, div_mul_cancel₀ _ hc.ne']⟩,
    fun ⟨t, ht, hEq⟩ ↦ hEq ▸ ⟨mul_le_mul_of_nonneg_right (by linarith [(mem_toSet.mp ht).1]) hc.le,
      mul_lt_mul_of_pos_right (by linarith [(mem_toSet.mp ht).2]) hc⟩⟩

theorem toSet_transplant_subset_shellInterval (k : ℕ) (I : UnitDyadic) :
    (transplant k I).toSet ⊆ (shellInterval k).toSet := by
  rw [← transplant_root k, toSet_transplant, toSet_transplant]
  exact Set.image_mono (toSet_root ▸ I.toSet_subset_Ico)

theorem transplant_injective (k : ℕ) : Function.Injective (transplant k) := fun I J h ↦ by
  have hl : I.level = J.level := by have := congrArg level h; simp at this; omega
  have hi : I.idx = J.idx := by have := congrArg idx h; simp [hl] at this; omega
  exact UnitDyadic.ext hl hi

end UnitDyadic

/-! ### Section 3: Matrix Weights and Matrix-Weighted $L^2_W$ -/

section MatrixWeight

variable {d : ℕ}

/-- A matrix weight on `s ⊆ ℝ`: measurable, `s`-integrable, and positive definite on `s`. -/
def IsMatrixWeightOn (s : Set ℝ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Measurable W ∧ IntegrableOn W s volume ∧ ∀ x ∈ s, (W x).PosDef

@[simp, grind =] theorem isMatrixWeightOn_iff {s : Set ℝ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ} :
    IsMatrixWeightOn s W ↔ Measurable W ∧ IntegrableOn W s volume ∧ ∀ x ∈ s, (W x).PosDef := Iff.rfl

theorem IsMatrixWeightOn.mono {s t : Set ℝ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeightOn s W) (hts : t ⊆ s) : IsMatrixWeightOn t W :=
  ⟨hW.1, hW.2.1.mono_set hts, fun _ hx ↦ hW.2.2 _ (hts hx)⟩

/-- A global matrix weight on `ℝ`: measurable, locally integrable, and positive definite. -/
def IsMatrixWeight (W : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Measurable W ∧ LocallyIntegrable W volume ∧ ∀ x, (W x).PosDef

@[simp, grind =] theorem isMatrixWeight_iff {W : ℝ → Matrix (Fin d) (Fin d) ℝ} :
    IsMatrixWeight W ↔ Measurable W ∧ LocallyIntegrable W volume ∧ ∀ x, (W x).PosDef := Iff.rfl

theorem IsMatrixWeight.isMatrixWeightOn_Ico {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeight W) (a b : ℝ) : IsMatrixWeightOn (Set.Ico a b) W :=
  ⟨hW.1, (hW.2.1.integrableOn_isCompact isCompact_Icc).mono_set Set.Ico_subset_Icc_self,
    fun x _ ↦ hW.2.2 x⟩

theorem IsMatrixWeight.isMatrixWeightOn_unitDyadic {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeight W) (I : UnitDyadic) : IsMatrixWeightOn I.toSet W :=
  I.toSet_eq_Ico ▸ hW.isMatrixWeightOn_Ico _ _

theorem isMatrixWeight_const_one (d : ℕ) :
    IsMatrixWeight (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  ⟨measurable_const, locallyIntegrable_const _, fun _ ↦ Matrix.PosDef.one⟩

theorem not_isMatrixWeight_const_zero :
    ¬ IsMatrixWeight (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) := fun h ↦ by
  have hpos := (h.2.2 0).diag_pos (i := (0 : Fin 2)); simp at hpos

theorem not_isMatrixWeightOn_Ico_const_zero :
    ¬ IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  fun h ↦ by have hpos := (h.2.2 0 ⟨le_rfl, zero_lt_one⟩).diag_pos (i := (0 : Fin 2)); simp at hpos

/-- Extended nonnegative squared $L^2_W(s)$ norm $\int_s \|W(x)^{1/2} f(x)\|^2 \, dx$. -/
noncomputable def matrixWeightedL2ENormSqOn (s : Set ℝ)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ x in s, ENNReal.ofReal (Matrix.weightedNorm (W x) (f x) ^ 2) ∂volume

theorem matrixWeightedL2ENormSqOn_def (s : Set ℝ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixWeightedL2ENormSqOn s W f =
      ∫⁻ x in s, ENNReal.ofReal (Matrix.weightedNorm (W x) (f x) ^ 2) ∂volume := rfl

/-- Global extended nonnegative squared $L^2_W(\mathbb{R})$ norm. -/
noncomputable def matrixWeightedL2ENormSq (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := matrixWeightedL2ENormSqOn Set.univ W f

theorem matrixWeightedL2ENormSq_def (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixWeightedL2ENormSq W f = matrixWeightedL2ENormSqOn Set.univ W f := rfl

/-- Membership in the matrix-weighted space $L^2_W(s)$. -/
def MemMatrixWeightedL2On (s : Set ℝ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Measurable f ∧ matrixWeightedL2ENormSqOn s W f < ⊤

@[simp, grind =] theorem memMatrixWeightedL2On_iff {s : Set ℝ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} :
    MemMatrixWeightedL2On s W f ↔ Measurable f ∧ matrixWeightedL2ENormSqOn s W f < ⊤ := Iff.rfl

/-- Membership in the global matrix-weighted space $L^2_W(\mathbb{R})$. -/
def MemMatrixWeightedL2 (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Measurable f ∧ matrixWeightedL2ENormSq W f < ⊤

@[simp, grind =] theorem memMatrixWeightedL2_iff {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} :
    MemMatrixWeightedL2 W f ↔ Measurable f ∧ matrixWeightedL2ENormSq W f < ⊤ := Iff.rfl

@[simp, grind =] theorem matrixWeightedL2ENormSqOn_zero_fun (s : Set ℝ)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) : matrixWeightedL2ENormSqOn s W 0 = 0 := by
  simp [matrixWeightedL2ENormSqOn_def]

@[simp, grind =] theorem matrixWeightedL2ENormSqOn_empty (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) : matrixWeightedL2ENormSqOn ∅ W f = 0 := by
  simp [matrixWeightedL2ENormSqOn_def]

/-- Constant-vector identity for `matrixWeightedL2ENormSqOn` with a matrix weight on `s`. -/
theorem matrixWeightedL2ENormSqOn_const_vec {s : Set ℝ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeightOn s W) (v : EuclideanSpace ℝ (Fin d)) :
    matrixWeightedL2ENormSqOn s W (fun _ ↦ v) =
      ENNReal.ofReal ⟪v, (∫ x in s, W x).toEuclideanLin v⟫_ℝ := by
  rw [matrixWeightedL2ENormSqOn_def, Matrix.inner_setIntegral_toEuclideanLin hW.2.1]
  have hP_ae : ∀ᵐ x ∂(volume.restrict s), (W x).PosDef := by
    rw [ae_iff]; change (volume.restrict s) (W ⁻¹' {M : Matrix (Fin d) (Fin d) ℝ | M.PosDef})ᶜ = 0
    rw [Measure.restrict_apply (hW.1 TauCeti.measurableSet_setOfPred_posDef).compl]
    exact measure_mono_null (fun x ⟨hxP, hxs⟩ ↦ (hxP (hW.2.2 x hxs)).elim) measure_empty
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ⟪v, A.toEuclideanLin v⟫_ℝ,
      map_add' := fun _ _ ↦ by simp [inner_add_right],
      map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
  have hg_int : IntegrableOn (fun x ↦ ⟪v, (W x).toEuclideanLin v⟫_ℝ) s volume :=
    L.integrable_comp hW.2.1
  rw [lintegral_congr_ae (hP_ae.mono fun x hx ↦ congrArg ENNReal.ofReal
      (Matrix.weightedNorm_sq_of_posSemidef hx.posSemidef v)),
    ← ofReal_integral_eq_lintegral_ofReal hg_int (hP_ae.mono fun x hx ↦
      show 0 ≤ ⟪v, (W x).toEuclideanLin v⟫_ℝ by
        rw [← Matrix.weightedNorm_sq_of_posSemidef hx.posSemidef]; exact sq_nonneg _)]

theorem matrixWeightedL2ENormSqOn_indicator (s : Set ℝ) {t : Set ℝ} (ht : MeasurableSet t)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixWeightedL2ENormSqOn s W (t.indicator f) = matrixWeightedL2ENormSqOn (s ∩ t) W f := by
  have hind : (fun x ↦ ENNReal.ofReal (Matrix.weightedNorm (W x) (t.indicator f x) ^ 2)) =
      t.indicator (fun x ↦ ENNReal.ofReal (Matrix.weightedNorm (W x) (f x) ^ 2)) := by
    ext x; by_cases hx : x ∈ t <;> simp [hx]
  rw [matrixWeightedL2ENormSqOn_def, matrixWeightedL2ENormSqOn_def, hind, lintegral_indicator ht,
    Measure.restrict_restrict ht, Set.inter_comm]

theorem matrixWeightedL2ENormSqOn_smul_weight (s : Set ℝ) {c : ℝ} (hc : 0 ≤ c)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixWeightedL2ENormSqOn s (fun x ↦ c • W x) f =
      ENNReal.ofReal c * matrixWeightedL2ENormSqOn s W f := by
  simp only [matrixWeightedL2ENormSqOn_def, Matrix.weightedNorm_sq_smul_matrix hc,
    ENNReal.ofReal_mul hc]
  exact lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top

theorem matrixWeightedL2ENormSqOn_smul_fun (s : Set ℝ) (c : ℝ)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixWeightedL2ENormSqOn s W (fun x ↦ c • f x) =
      ENNReal.ofReal (c ^ 2) * matrixWeightedL2ENormSqOn s W f := by
  simp only [matrixWeightedL2ENormSqOn_def, Matrix.weightedNorm_smul, mul_pow, sq_abs,
    ENNReal.ofReal_mul (sq_nonneg c)]
  exact lintegral_const_mul' (ENNReal.ofReal (c ^ 2)) _ ENNReal.ofReal_ne_top

theorem matrixWeightedL2ENormSqOn_iUnion {t : ℕ → Set ℝ} (ht : ∀ k, MeasurableSet (t k))
    (hd : Pairwise fun i j ↦ Disjoint (t i) (t j)) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixWeightedL2ENormSqOn (⋃ k, t k) W f = ∑' k, matrixWeightedL2ENormSqOn (t k) W f :=
  lintegral_iUnion ht hd _

theorem MemMatrixWeightedL2On.mono_set {s t : Set ℝ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : MemMatrixWeightedL2On s W f) (hts : t ⊆ s) :
    MemMatrixWeightedL2On t W f :=
  ⟨hf.1, lt_of_le_of_lt (lintegral_mono_set hts) hf.2⟩

/-- Positive and negative witnesses for `MemMatrixWeightedL2On` and `MemMatrixWeightedL2`. -/
theorem memMatrixWeightedL2_fin_two_witness :
    let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    Nontrivial (Fin 2) ∧ MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) W (fun _ ↦ e₀) ∧
      ¬ MemMatrixWeightedL2On (Set.Ici (0 : ℝ)) W (fun _ ↦ e₀) ∧
      MemMatrixWeightedL2 W ((Set.Ico (0 : ℝ) 1).indicator fun _ ↦ e₀) ∧
      ¬ MemMatrixWeightedL2 W (fun _ ↦ e₀) := by
  dsimp only
  have h1 : matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1)
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ EuclideanSpace.single 0 1) = 1 := by
    simp [matrixWeightedL2ENormSqOn_def, PiLp.norm_single, Real.volume_Ico]
  refine ⟨inferInstance, ⟨measurable_const, by rw [h1]; exact ENNReal.one_lt_top⟩,
    fun ⟨_, h⟩ ↦ h.ne (by simp [matrixWeightedL2ENormSqOn_def, PiLp.norm_single, Real.volume_Ici]),
    ⟨measurable_const.indicator measurableSet_Ico, by
      rw [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_indicator _ measurableSet_Ico,
        Set.univ_inter, h1]; exact ENNReal.one_lt_top⟩,
    fun ⟨_, h⟩ ↦ h.ne (by simp [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_def,
      PiLp.norm_single])⟩

end MatrixWeight

/-! ### Section 4: Convex-Body Averages and Equation `(sim)` -/

section ConvexBodyAvg

variable {d : ℕ}

private noncomputable def coordCLM (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma coordCLM_apply (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) : coordCLM i v = v i := rfl

/-- The convex-body average $\langle\langle f \rangle\rangle_I = \{ \fint_I \varphi(x) f(x) \, dx :
\varphi \text{ measurable}, \, \varphi(x) \in [-1, 1] \}$ of a vector field `f` over `I`. -/
noncomputable def convexBodyAvg (f : ℝ → EuclideanSpace ℝ (Fin d)) (I : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Set.Icc (-1 : ℝ) 1) ∧
    v = ⨍ x in I, φ x • f x ∂volume}

@[simp, grind =] theorem mem_convexBodyAvg_iff {f : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ convexBodyAvg f I ↔
      ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Set.Icc (-1 : ℝ) 1) ∧
        v = ⨍ x in I, φ x • f x ∂volume := Iff.rfl

theorem zero_mem_convexBodyAvg (f : ℝ → EuclideanSpace ℝ (Fin d)) (I : Set ℝ) :
    0 ∈ convexBodyAvg f I := ⟨0, measurable_const, fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp⟩

theorem neg_mem_convexBodyAvg {f : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ convexBodyAvg f I) : -v ∈ convexBodyAvg f I := by
  obtain ⟨φ, hφm, hφb, rfl⟩ := hv
  refine ⟨fun x ↦ -φ x, hφm.neg, fun x ↦ ⟨by linarith [(hφb x).2], by linarith [(hφb x).1]⟩, ?_⟩
  simp only [neg_smul, setAverage_eq, integral_neg, smul_neg]

private lemma integrableOn_smul_of_mem_Icc {f : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hf : IntegrableOn f I volume) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφb : ∀ x, φ x ∈ Set.Icc (-1 : ℝ) 1) : IntegrableOn (fun x ↦ φ x • f x) I volume := by
  refine hf.norm.mono' (hφm.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_le.mpr (hφb x)) (norm_nonneg (f x))

/-- For an integrable vector field `f` on `I`, `convexBodyAvg f I` is convex. -/
theorem convex_convexBodyAvg {f : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hf : IntegrableOn f I volume) : Convex ℝ (convexBodyAvg f I) := by
  rintro v₁ ⟨φ₁, hφ₁m, hφ₁b, rfl⟩ v₂ ⟨φ₂, hφ₂m, hφ₂b, rfl⟩ a b ha hb hab
  refine ⟨fun x ↦ a * φ₁ x + b * φ₂ x, (hφ₁m.const_mul a).add (hφ₂m.const_mul b),
    fun x ↦ ⟨by nlinarith [(hφ₁b x).1, (hφ₂b x).1], by nlinarith [(hφ₁b x).2, (hφ₂b x).2]⟩, ?_⟩
  have h1 : IntegrableOn (fun x ↦ a • (φ₁ x • f x)) I volume :=
    (integrableOn_smul_of_mem_Icc hf hφ₁m hφ₁b).smul a
  have h2 : IntegrableOn (fun x ↦ b • (φ₂ x • f x)) I volume :=
    (integrableOn_smul_of_mem_Icc hf hφ₂m hφ₂b).smul b
  have hadd : (fun x ↦ (a * φ₁ x + b * φ₂ x) • f x) =
      fun x ↦ a • (φ₁ x • f x) + b • (φ₂ x • f x) := by ext x i; simp [add_smul, mul_smul]
  rw [hadd, setAverage_eq, setAverage_eq, setAverage_eq, integral_add h1 h2, integral_smul,
    integral_smul, smul_add, smul_comm _ a, smul_comm _ b]

/-- The matrix-weighted set norm `sSup (Matrix.weightedNorm A '' Ω)` of a subset `Ω ⊆ ℝ^d`. -/
noncomputable def weightedSetNorm (A : Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : ℝ := sSup (Matrix.weightedNorm A '' Ω)

theorem weightedSetNorm_def (A : Matrix (Fin d) (Fin d) ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    weightedSetNorm A Ω = sSup (Matrix.weightedNorm A '' Ω) := rfl

theorem weightedSetNorm_nonneg (A : Matrix (Fin d) (Fin d) ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ weightedSetNorm A Ω :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ Matrix.weightedNorm_nonneg A _

private lemma weightedNorm_le_setAverage_of_mem_convexBodyAvg {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {f : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hf : IntegrableOn f I volume) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ convexBodyAvg f I) :
    Matrix.weightedNorm A v ≤ ⨍ x in I, Matrix.weightedNorm A (f x) ∂volume := by
  obtain ⟨φ, hφm, hφb, rfl⟩ := hv
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A)
  have hwn (w : EuclideanSpace ℝ (Fin d)) : Matrix.weightedNorm A w = ‖L w‖ := by
    rw [Matrix.weightedNorm_eq_norm_sqrt hA, Matrix.toEuclideanCLM_apply]
  have hφf := integrableOn_smul_of_mem_Icc hf hφm hφb
  rw [hwn, setAverage_eq, setAverage_eq, map_smul, ← L.integral_comp_comm hφf, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg), smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
    (inv_nonneg.mpr measureReal_nonneg)
  simp_rw [hwn]
  refine integral_mono (L.integrable_comp hφf).norm (L.integrable_comp hf).norm fun x ↦ ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_le.mpr (hφb x)) (norm_nonneg _)

theorem bddAbove_image_weightedNorm_convexBodyAvg {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {f : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hf : IntegrableOn f I volume) : BddAbove (Matrix.weightedNorm A '' convexBodyAvg f I) :=
  ⟨⨍ x in I, Matrix.weightedNorm A (f x) ∂volume, fun _ ⟨_, hv, hEq⟩ ↦
    hEq ▸ weightedNorm_le_setAverage_of_mem_convexBodyAvg hA hf hv⟩

/-- Upper comparison for convex-body averages:
`weightedSetNorm A (convexBodyAvg f I) ≤ ⨍ x in I, Matrix.weightedNorm A (f x) ∂volume`. -/
theorem weightedSetNorm_convexBodyAvg_le {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} (hf : IntegrableOn f I volume) :
    weightedSetNorm A (convexBodyAvg f I) ≤ ⨍ x in I, Matrix.weightedNorm A (f x) ∂volume :=
  csSup_le ⟨0, 0, zero_mem_convexBodyAvg f I, Matrix.weightedNorm_zero A⟩ fun _ ⟨_, hv, hEq⟩ ↦
    hEq ▸ weightedNorm_le_setAverage_of_mem_convexBodyAvg hA hf hv

/-- Lower comparison for convex-body averages:
`(d : ℝ)⁻¹ * (⨍ x in I, Matrix.weightedNorm A (f x) ∂volume) ≤
weightedSetNorm A (convexBodyAvg f I)`. -/
theorem div_dim_le_weightedSetNorm_convexBodyAvg {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} (hf : IntegrableOn f I volume) :
    (d : ℝ)⁻¹ * (⨍ x in I, Matrix.weightedNorm A (f x) ∂volume) ≤
      weightedSetNorm A (convexBodyAvg f I) := by
  by_cases hd : d = 0
  · subst hd
    simpa only [Nat.cast_zero, inv_zero, zero_mul] using
      weightedSetNorm_nonneg A (convexBodyAvg f I)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A)
  have hwn (w : EuclideanSpace ℝ (Fin d)) : Matrix.weightedNorm A w = ‖L w‖ := by
    rw [Matrix.weightedNorm_eq_norm_sqrt hA, Matrix.toEuclideanCLM_apply]
  have hnorm_le_sum (u : EuclideanSpace ℝ (Fin d)) : ‖u‖ ≤ ∑ i : Fin d, |u i| := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    rw [sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [Real.norm_eq_abs, sq]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j : Fin d ↦ |u j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume.restrict I] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hcoord_int (i : Fin d) : IntegrableOn (fun x ↦ |(L (f x)) i|) I volume :=
    ((coordCLM i).integrable_comp (L.integrable_comp hf)).norm
  have hcoord_bound (i : Fin d) :
      ⨍ x in I, |(L (f x)) i| ∂volume ≤ weightedSetNorm A (convexBodyAvg f I) := by
    let φ : ℝ → ℝ := fun x ↦ if 0 ≤ (L (g x)) i then 1 else -1
    have hφm : Measurable φ := Measurable.ite (measurableSet_le measurable_const
      (((coordCLM i).continuous.comp L.continuous).measurable.comp hg_meas))
      measurable_const measurable_const
    have hφb : ∀ x, φ x ∈ Set.Icc (-1 : ℝ) 1 := fun x ↦ by
      dsimp only [φ]; split_ifs <;> constructor <;> norm_num
    let v : EuclideanSpace ℝ (Fin d) := ⨍ x in I, φ x • f x ∂volume
    have hφf := integrableOn_smul_of_mem_Icc hf hφm hφb
    have hproj_v : (L v) i = ⨍ x in I, |(L (f x)) i| ∂volume := by
      have hcomp := ((coordCLM i).comp L).integral_comp_comm hφf
      simp_rw [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul, coordCLM_apply] at hcomp
      rw [show (L v) i = ⨍ x in I, φ x * (L (f x)) i ∂volume by
          dsimp only [v]; rw [setAverage_eq, setAverage_eq, map_smul, PiLp.smul_apply, ← hcomp],
        setAverage_eq, setAverage_eq]; congr 1
      refine integral_congr_ae (hfg.mono fun x hx ↦ ?_)
      dsimp only; rw [hx]; dsimp only [φ]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have habs_le : ⨍ x in I, |(L (f x)) i| ∂volume ≤ Matrix.weightedNorm A v := by
      rw [← hproj_v, hwn v]; exact (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (L v) i)
    exact habs_le.trans
      (le_csSup (bddAbove_image_weightedNorm_convexBodyAvg hA hf) ⟨v, ⟨φ, hφm, hφb, rfl⟩, rfl⟩)
  refine (inv_mul_le_iff₀ hd_pos).mpr ?_
  calc ⨍ x in I, Matrix.weightedNorm A (f x) ∂volume
      = ⨍ x in I, ‖L (f x)‖ ∂volume := by simp_rw [hwn]
    _ ≤ ⨍ x in I, ∑ i : Fin d, |(L (f x)) i| ∂volume := by
        rw [setAverage_eq, setAverage_eq]; exact mul_le_mul_of_nonneg_left
          (integral_mono (L.integrable_comp hf).norm (integrable_finsetSum _ fun i _ ↦ hcoord_int i)
            fun x ↦ hnorm_le_sum (L (f x))) (inv_nonneg.mpr measureReal_nonneg)
    _ = ∑ i : Fin d, ⨍ x in I, |(L (f x)) i| ∂volume := by
        simp only [setAverage_eq, smul_eq_mul]
        rw [integral_finsetSum _ fun i _ ↦ hcoord_int i, Finset.mul_sum]
    _ ≤ ∑ _i : Fin d, weightedSetNorm A (convexBodyAvg f I) :=
        Finset.sum_le_sum fun i _ ↦ hcoord_bound i
    _ = (d : ℝ) * weightedSetNorm A (convexBodyAvg f I) := by simp

private lemma convexBodyAvg_eq_singleton_zero_of_measureReal_eq_zero
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {I : Set ℝ} (hI : volume.real I = 0) :
    convexBodyAvg f I = {0} := by
  ext v
  simp only [mem_convexBodyAvg_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, _, hv⟩ ↦ by simpa [setAverage_eq, hI] using hv,
    by rintro rfl; exact ⟨0, measurable_const, fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp⟩⟩

private noncomputable def lpMulCLM (ν : Measure ℝ) (φ : ℝ → ℝ)
    (hφm : Measurable φ) (hφb : ∀ x, φ x ∈ Set.Icc (-1 : ℝ) 1) : Lp ℝ 1 ν →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x, φ x * u x ∂ν
      map_add' := fun u₁ u₂ ↦ by
        have h1 : Integrable (fun x ↦ φ x * u₁ x) ν :=
          (L1.integrable_coeFn u₁).mono (hφm.aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable u₁)) (Filter.Eventually.of_forall fun x ↦ by
              simpa [Real.norm_eq_abs, abs_mul, one_mul] using
                mul_le_mul_of_nonneg_right (abs_le.mpr (hφb x)) (abs_nonneg _))
        have h2 : Integrable (fun x ↦ φ x * u₂ x) ν :=
          (L1.integrable_coeFn u₂).mono (hφm.aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable u₂)) (Filter.Eventually.of_forall fun x ↦ by
              simpa [Real.norm_eq_abs, abs_mul, one_mul] using
                mul_le_mul_of_nonneg_right (abs_le.mpr (hφb x)) (abs_nonneg _))
        rw [← integral_add h1 h2]
        refine integral_congr_ae ((Lp.coeFn_add u₁ u₂).mono fun x hx ↦ ?_)
        simp only [hx, Pi.add_apply, mul_add]
      map_smul' := fun r u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ((Lp.coeFn_smul r u).mono fun x hx ↦ ?_)
        simp only [hx, Pi.smul_apply, smul_eq_mul]; ring }
    1 fun u ↦ by
      rw [one_mul, L1.norm_eq_integral_norm, Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ?_
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (L1.integrable_coeFn u).norm (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [abs_mul, Real.norm_eq_abs]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_le.mpr (hφb x)) (abs_nonneg _)

private lemma lpMulCLM_apply (ν : Measure ℝ) (φ : ℝ → ℝ)
    (hφm : Measurable φ) (hφb : ∀ x, φ x ∈ Set.Icc (-1 : ℝ) 1) (u : Lp ℝ 1 ν) :
    lpMulCLM ν φ hφm hφb u = ∫ x, φ x * u x ∂ν := rfl

private lemma strongDual_eq_lpMulCLM {ν : Measure ℝ} [IsFiniteMeasure ν]
    (L : StrongDual ℝ (Lp ℝ 1 ν)) (hL : ‖L‖ ≤ 1) :
    ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ u : Lp ℝ 1 ν, L u = ∫ x, φ x * u x ∂ν := by
  classical
  let χ : (s : Set ℝ) → MeasurableSet s → Lp ℝ 1 ν := fun s hs ↦
    indicatorConstLp 1 hs (measure_ne_top ν s) (1 : ℝ)
  have hχ_norm (s : Set ℝ) (hs : MeasurableSet s) : ‖χ s hs‖ = ν.real s := by
    simp only [χ, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, Real.norm_eq_abs,
      abs_one, ENNReal.toReal_one, div_one, Real.rpow_one, one_mul]
  have hLχ_abs (s : Set ℝ) (hs : MeasurableSet s) : |L (χ s hs)| ≤ ν.real s := by
    have h1 := L.le_opNorm (χ s hs)
    rw [Real.norm_eq_abs, hχ_norm s hs] at h1
    exact h1.trans (mul_le_of_le_one_left measureReal_nonneg hL)
  let m : (s : Set ℝ) → MeasurableSet s → ℝ≥0∞ := fun s hs ↦
    ENNReal.ofReal ((L (χ s hs) + ν.real s) / 2)
  have hm0 : m ∅ MeasurableSet.empty = 0 := by
    have hχ0 : χ ∅ MeasurableSet.empty = 0 := indicatorConstLp_empty
    simp [m, hχ0]
  have hmU : ∀ ⦃f : ℕ → Set ℝ⦄ (hf : ∀ i, MeasurableSet (f i)),
      Pairwise (Function.onFun Disjoint f) →
      m (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, m (f i) (hf i) := by
    intro f hf hdisj
    let U := ⋃ i, f i
    have hU : MeasurableSet U := MeasurableSet.iUnion hf
    let S : ℕ → Set ℝ := fun N ↦ ⋃ i ∈ Finset.range N, f i
    have hS (N : ℕ) : MeasurableSet (S N) :=
      Finset.measurableSet_biUnion (Finset.range N) fun i _ ↦ hf i
    have hS_sub (N : ℕ) : S N ⊆ U :=
      Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i
    have hχ_sum (N : ℕ) :
        χ U hU - ∑ i ∈ Finset.range N, χ (f i) (hf i) =
          χ (U \ S N) (hU.diff (hS N)) := by
      ext1
      have h_fin : (⇑(∑ i ∈ Finset.range N, χ (f i) (hf i)) : ℝ → ℝ) =ᵐ[ν]
          fun x ↦ ∑ i ∈ Finset.range N, (f i).indicator (fun _ ↦ (1 : ℝ)) x := by
        induction N with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact Lp.coeFn_zero ℝ 1 ν
        | succ N ih =>
            rw [Finset.sum_range_succ]
            filter_upwards [Lp.coeFn_add (∑ i ∈ Finset.range N, χ (f i) (hf i))
              (χ (f N) (hf N)), ih, (indicatorConstLp_coeFn :
                ⇑(χ (f N) (hf N)) =ᵐ[ν] (f N).indicator fun _ ↦ 1)] with x hadd hih hlast
            simp only [Pi.add_apply] at hadd
            rw [hadd, Finset.sum_range_succ, hih, hlast]
      filter_upwards [Lp.coeFn_sub (χ U hU) (∑ i ∈ Finset.range N, χ (f i) (hf i)),
        (indicatorConstLp_coeFn : ⇑(χ U hU) =ᵐ[ν] U.indicator fun _ ↦ 1),
        (indicatorConstLp_coeFn : ⇑(χ (U \ S N) (hU.diff (hS N))) =ᵐ[ν]
          (U \ S N).indicator fun _ ↦ 1), h_fin] with x hsub hUc hSc hfc
      rw [hsub, Pi.sub_apply, hUc, hSc, hfc]
      by_cases hxS : x ∈ S N
      · obtain ⟨i, hiN, hxi⟩ := Set.mem_iUnion₂.mp hxS
        have huniq : ∑ j ∈ Finset.range N, (f j).indicator (fun _ ↦ (1 : ℝ)) x = 1 := by
          rw [Finset.sum_eq_single_of_mem i hiN]
          · simp [hxi]
          · intro j _ hji
            exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hji.symm) hxi) _
        simp [hS_sub N hxS, huniq, hxS]
      · have hzero : ∑ j ∈ Finset.range N, (f j).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
          Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem
            (fun hxj ↦ hxS (Set.mem_iUnion₂.mpr ⟨j, hj, hxj⟩)) _
        rw [hzero, sub_zero]
        by_cases hxU : x ∈ U <;> simp [hxU, hxS]
    have hS_mono : Monotone S := fun m n hmn x hx ↦ by
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hmn),
        hxi⟩
    have hS_iUnion : ⋃ N : ℕ, S N = U := by
      ext x; simp only [Set.mem_iUnion, exists_prop, S, U, Finset.mem_range]
      exact ⟨fun ⟨_, i, _, hxi⟩ ↦ ⟨i, hxi⟩, fun ⟨i, hxi⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hxi⟩⟩
    have hν_tend : Filter.Tendsto (fun N ↦ ν (S N)) Filter.atTop (nhds (ν U)) := by
      simpa only [Function.comp_def, hS_iUnion] using tendsto_measure_iUnion_atTop hS_mono
    have hν_diff : Filter.Tendsto (fun N ↦ ν.real (U \ S N)) Filter.atTop (nhds 0) := by
      have hsub_tend : Filter.Tendsto (fun N ↦ (ν U).toReal - (ν (S N)).toReal)
          Filter.atTop (nhds ((ν U).toReal - (ν U).toReal)) :=
        tendsto_const_nhds.sub ((ENNReal.continuousAt_toReal (measure_ne_top ν U)).tendsto.comp
          hν_tend)
      rw [sub_self] at hsub_tend
      refine hsub_tend.congr fun N ↦ ?_
      rw [measureReal_def, measure_sdiff (hS_sub N) (hS N).nullMeasurableSet
        (measure_ne_top ν (S N)), ENNReal.toReal_sub_of_le (measure_mono (hS_sub N))
        (measure_ne_top ν U)]
    have hLp_tend : Filter.Tendsto (fun N ↦ ∑ i ∈ Finset.range N, χ (f i) (hf i))
        Filter.atTop (nhds (χ U hU)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine hν_diff.congr fun N ↦ ?_
      rw [norm_sub_rev, hχ_sum N, hχ_norm]
    have hL_tend : Filter.Tendsto (fun N ↦ ∑ i ∈ Finset.range N, L (χ (f i) (hf i)))
        Filter.atTop (nhds (L (χ U hU))) := by
      simpa only [Function.comp_def, map_sum] using L.continuous.tendsto (χ U hU) |>.comp hLp_tend
    have hνR_tend : Filter.Tendsto (fun N ↦ ∑ i ∈ Finset.range N, ν.real (f i))
        Filter.atTop (nhds (ν.real U)) := by
      have hreal_tend : Filter.Tendsto (fun N ↦ ν.real (S N)) Filter.atTop (nhds (ν.real U)) :=
        (ENNReal.continuousAt_toReal (measure_ne_top ν U)).tendsto.comp hν_tend
      refine hreal_tend.congr fun N ↦ ?_
      rw [measureReal_def, measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
        (fun i _ ↦ hf i), ENNReal.toReal_sum fun i _ ↦ measure_ne_top ν (f i)]
      rfl
    have ha_nn (i : ℕ) : 0 ≤ (L (χ (f i) (hf i)) + ν.real (f i)) / 2 := by
      linarith [(abs_le.mp (hLχ_abs (f i) (hf i))).1]
    have ha_tend : Filter.Tendsto (fun N ↦ ∑ i ∈ Finset.range N,
          (L (χ (f i) (hf i)) + ν.real (f i)) / 2)
        Filter.atTop (nhds ((L (χ U hU) + ν.real U) / 2)) := by
      simpa only [← Finset.sum_add_distrib, ← Finset.sum_div] using
        (hL_tend.add hνR_tend).div_const 2
    have hsum := (hasSum_iff_tendsto_nat_of_nonneg ha_nn _).mpr ha_tend
    dsimp only [m]
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg ha_nn hsum.summable]
  let μ : Measure ℝ := Measure.ofMeasurable m hm0 hmU
  have hμ_apply (s : Set ℝ) (hs : MeasurableSet s) :
      μ s = ENNReal.ofReal ((L (χ s hs) + ν.real s) / 2) :=
    Measure.ofMeasurable_apply s hs
  have hμ_le : μ ≤ ν := Measure.le_iff.mpr fun s hs ↦ by
    rw [hμ_apply s hs, ← ENNReal.ofReal_toReal (measure_ne_top ν s), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hLχ_abs s hs)).2])
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hμ_le
  have hμ_ac : μ ≪ ν := Measure.absolutelyContinuous_of_le hμ_le
  have hrn_le : μ.rnDeriv ν ≤ᵐ[ν] 1 := Measure.rnDeriv_le_one_of_le hμ_le
  let φ : ℝ → ℝ := fun x ↦ max (-1 : ℝ) (min 1 (2 * (μ.rnDeriv ν x).toReal - 1))
  have hφm : Measurable φ :=
    measurable_const.max (measurable_const.min
      (((measurable_const.mul (Measure.measurable_rnDeriv μ ν).ennreal_toReal)).sub
        measurable_const))
  have hφb : ∀ x, φ x ∈ Set.Icc (-1 : ℝ) 1 := fun x ↦ ⟨le_max_left _ _, by
    refine max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨φ, hφm, hφb, ?_⟩
  let Lφ := lpMulCLM ν φ hφm hφb
  have h_ae : φ =ᵐ[ν] fun x ↦ 2 * (μ.rnDeriv ν x).toReal - 1 := by
    filter_upwards [hrn_le] with x hx
    have h1 : (μ.rnDeriv ν x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hx
    have h0 : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
    dsimp only [φ]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have h_eq_χ (s : Set ℝ) (hs : MeasurableSet s) : Lφ (χ s hs) = L (χ s hs) := by
    rw [lpMulCLM_apply]
    have h1 : (fun x ↦ φ x * χ s hs x) =ᵐ[ν]
        s.indicator (fun x ↦ 2 * (μ.rnDeriv ν x).toReal - 1) := by
      filter_upwards [h_ae, (indicatorConstLp_coeFn :
        ⇑(χ s hs) =ᵐ[ν] s.indicator fun _ ↦ 1)] with x hxφ hxχ
      rw [hxχ, hxφ]
      by_cases hxs : x ∈ s <;> simp [hxs]
    have hint_rn : IntegrableOn (fun x ↦ (μ.rnDeriv ν x).toReal) s ν := by
      refine (integrableOn_univ.mpr ?_).mono_set (Set.subset_univ s)
      refine Integrable.of_bound
        ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.aestronglyMeasurable)
        1 (hrn_le.mono fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hx
    rw [integral_congr_ae h1, integral_indicator hs,
      integral_sub (hint_rn.const_mul 2)
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top ν s)),
      integral_const_mul 2, Measure.setIntegral_toReal_rnDeriv hμ_ac s,
      setIntegral_const, smul_eq_mul, mul_one]
    have hμ_real : μ.real s = (L (χ s hs) + ν.real s) / 2 := by
      rw [measureReal_def, hμ_apply s hs, ENNReal.toReal_ofReal (by
        linarith [(abs_le.mp (hLχ_abs s hs)).1])]
    rw [hμ_real]; ring
  suffices ∀ u : Lp ℝ 1 ν, Lφ u = L u from fun u ↦ (this u).symm
  intro u
  induction u using Lp.induction (hp_ne_top := ENNReal.one_ne_top) with
  | @indicatorConst c s hs hμs =>
      have h_eq : (Lp.simpleFunc.indicatorConst 1 hs hμs.ne c : Lp ℝ 1 ν) = c • χ s hs := by
        ext1
        rw [Lp.simpleFunc.coe_indicatorConst]
        filter_upwards [(indicatorConstLp_coeFn :
            ⇑(indicatorConstLp 1 hs hμs.ne c) =ᵐ[ν] s.indicator fun _ ↦ c),
          Lp.coeFn_smul c (χ s hs), (indicatorConstLp_coeFn :
            ⇑(χ s hs) =ᵐ[ν] s.indicator fun _ ↦ 1)] with x hL hsml hR
        rw [hL, hsml, Pi.smul_apply, hR, smul_eq_mul]
        by_cases hxs : x ∈ s <;> simp [hxs]
      rw [h_eq, map_smul, map_smul, h_eq_χ s hs]
  | @add f g hf hg _ hf_eq hg_eq =>
      rw [map_add, map_add, hf_eq, hg_eq]
  | isClosed => exact isClosed_eq Lφ.continuous L.continuous

/-- For an integrable vector field `f` on `I`, the convex-body average `convexBodyAvg f I` is
compact. -/
theorem isCompact_convexBodyAvg {f : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hf : IntegrableOn f I volume) : IsCompact (convexBodyAvg f I) := by
  by_cases hI : volume.real I = 0
  · rw [convexBodyAvg_eq_singleton_zero_of_measureReal_eq_zero f hI]
    exact isCompact_singleton
  let g := hf.aestronglyMeasurable.mk f
  have hg_ae : f =ᵐ[volume.restrict I] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let ν : Measure ℝ := (volume.restrict I).withDensity fun x ↦ ENNReal.ofReal ‖g x‖
  have hν_univ : ν Set.univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcongr : ∫⁻ x, ENNReal.ofReal ‖g x‖ ∂(volume.restrict I) =
        ∫⁻ x, ‖f x‖ₑ ∂(volume.restrict I) := by
      refine lintegral_congr_ae (hg_ae.symm.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, ofReal_norm]
    rw [hcongr]
    exact hf.hasFiniteIntegral
  have : IsFiniteMeasure ν := ⟨hν_univ⟩
  let c : ℝ := (volume.real I)⁻¹
  let wVec (i : Fin d) (x : ℝ) : ℝ := if g x = 0 then 0 else c * ((g x i) / ‖g x‖)
  have hw_meas (i : Fin d) : Measurable (wVec i) := by
    have hi : Measurable fun x ↦ g x i := ((coordCLM i).continuous.measurable.comp hg_meas)
    exact Measurable.ite (measurableSet_eq_fun hg_meas measurable_const) measurable_const
      (measurable_const.mul (hi.div hg_meas.norm))
  have hw_memLp (i : Fin d) : MemLp (wVec i) 1 ν := by
    refine MemLp.of_bound (hw_meas i).aestronglyMeasurable c
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [wVec]; split_ifs with h0
    · rw [norm_zero]; positivity
    · have hnorm_pos : 0 < ‖g x‖ := norm_pos_iff.mpr h0
      have hcoord : |g x i| ≤ ‖g x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (g x) i
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg), abs_div,
        abs_of_pos hnorm_pos]
      exact mul_le_of_le_one_right (inv_nonneg.mpr measureReal_nonneg)
        ((div_le_one hnorm_pos).mpr hcoord)
  let wLp (i : Fin d) : Lp ℝ 1 ν := (hw_memLp i).toLp (wVec i)
  have h_pair (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ x, φ x ∈ Set.Icc (-1 : ℝ) 1)
      (i : Fin d) :
      ∫ x, φ x * wLp i x ∂ν = (⨍ x in I, φ x • f x ∂volume) i := by
    have hw_ae : wLp i =ᵐ[ν] wVec i := MemLp.coeFn_toLp (hw_memLp i)
    have h_ae1 : (fun x ↦ φ x * wLp i x) =ᵐ[ν] fun x ↦ φ x * wVec i x :=
      hw_ae.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae h_ae1]
    dsimp only [ν]
    have hdens : Measurable fun x ↦ ENNReal.ofReal ‖g x‖ :=
      ENNReal.measurable_ofReal.comp hg_meas.norm
    rw [integral_withDensity_eq_integral_toReal_smul hdens
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt (x : ℝ) : (ENNReal.ofReal ‖g x‖).toReal • (φ x * wVec i x) =
        c * (φ x * (g x) i) := by
      rw [ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]
      dsimp only [wVec]; split_ifs with h0
      · simp [h0]
      · have hn : ‖g x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        field_simp [hn]
    simp_rw [hpt]
    have h_ae2 : (fun x ↦ c * (φ x * (g x) i)) =ᵐ[volume.restrict I]
        fun x ↦ c * (φ x * (f x) i) := hg_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx]
    have hcomm := ((coordCLM i).integral_comp_comm
      (integrableOn_smul_of_mem_Icc hf hφm hφb)).symm
    simp only [coordCLM_apply, PiLp.smul_apply, smul_eq_mul] at hcomm
    rw [integral_congr_ae h_ae2, integral_const_mul, ← hcomm, setAverage_eq,
      PiLp.smul_apply, smul_eq_mul]
  let K : Set (WeakDual ℝ (Lp ℝ 1 ν)) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  let evalVec : WeakDual ℝ (Lp ℝ 1 ν) → EuclideanSpace ℝ (Fin d) := fun Λ ↦
    WithLp.toLp 2 fun i ↦ Λ (wLp i)
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 1
  have heval : Continuous evalVec :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun i ↦ WeakDual.eval_continuous (wLp i))
  suffices evalVec '' K = convexBodyAvg f I from this ▸ hK.image heval
  ext v; refine ⟨?_, ?_⟩
  · rintro ⟨Λ, hΛ, rfl⟩
    have hL : ‖WeakDual.toStrongDual (𝕜 := ℝ) (E := Lp ℝ 1 ν) Λ‖ ≤ 1 := by
      simpa only [K, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hΛ
    obtain ⟨φ, hφm, hφb, hrepr⟩ := strongDual_eq_lpMulCLM (WeakDual.toStrongDual Λ) hL
    refine ⟨φ, hφm, hφb, ?_⟩
    ext i
    change Λ (wLp i) = (⨍ x in I, φ x • f x ∂volume) i
    rw [← WeakDual.toStrongDual_apply, hrepr (wLp i), h_pair φ hφm hφb i]
  · rintro ⟨φ, hφm, hφb, rfl⟩
    let Lφ := lpMulCLM ν φ hφm hφb
    refine ⟨(WeakDual.toStrongDual (𝕜 := ℝ) (E := Lp ℝ 1 ν)).symm Lφ, ?_, ?_⟩
    · simp only [K, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
        LinearEquiv.apply_symm_apply]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    · ext i
      change ((WeakDual.toStrongDual (𝕜 := ℝ) (E := Lp ℝ 1 ν)).symm Lφ) (wLp i) =
        (⨍ x in I, φ x • f x ∂volume) i
      rw [← WeakDual.toStrongDual_apply, LinearEquiv.apply_symm_apply, lpMulCLM_apply,
        h_pair φ hφm hφb i]

/-- In dimension `d = 1`, `convexBodyAvg f I` is the symmetric interval
`[-⨍ x in I, ‖f x‖, ⨍ x in I, ‖f x‖]` embedded along the `0`-th coordinate axis. -/
theorem convexBodyAvg_fin_one {f : ℝ → EuclideanSpace ℝ (Fin 1)} {I : Set ℝ}
    (hf : IntegrableOn f I volume) :
    convexBodyAvg f I = (fun t : ℝ ↦ EuclideanSpace.single 0 t) ''
      Set.Icc (-⨍ x in I, ‖f x‖ ∂volume) (⨍ x in I, ‖f x‖ ∂volume) := by
  let M : ℝ := ⨍ x in I, ‖f x‖ ∂volume
  have hM_nn : 0 ≤ M := by
    dsimp only [M]; rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun _ ↦ norm_nonneg _)
  have hnorm_1 (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ = |w 0| := by
    have hw : w = EuclideanSpace.single 0 (w 0) := by
      ext i; fin_cases i; simp [EuclideanSpace.single]
    conv_lhs => rw [hw]
    rw [PiLp.norm_single, Real.norm_eq_abs]
  ext v; refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφm, hφb, rfl⟩
    refine ⟨(⨍ x in I, φ x • f x ∂volume) 0, ?_, by
      ext i; fin_cases i; simp [EuclideanSpace.single]⟩
    have hle : |((⨍ x in I, φ x • f x ∂volume) 0)| ≤ M := by
      rw [← hnorm_1, setAverage_eq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg),
        show M = (volume.real I)⁻¹ * ∫ x in I, ‖f x‖ ∂volume by
          dsimp only [M]; rw [setAverage_eq, smul_eq_mul]]
      calc (volume.real I)⁻¹ * ‖∫ x in I, φ x • f x ∂volume‖
          ≤ (volume.real I)⁻¹ * ∫ x in I, ‖φ x • f x‖ ∂volume :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (inv_nonneg.mpr measureReal_nonneg)
        _ ≤ (volume.real I)⁻¹ * ∫ x in I, ‖f x‖ ∂volume := by
            refine mul_le_mul_of_nonneg_left (integral_mono
              (integrableOn_smul_of_mem_Icc hf hφm hφb).norm hf.norm fun x ↦ ?_)
              (inv_nonneg.mpr measureReal_nonneg)
            rw [norm_smul, Real.norm_eq_abs]
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (abs_le.mpr (hφb x)) (norm_nonneg _)
    exact abs_le.mp hle
  · rintro ⟨t, ht, rfl⟩
    let s : ℝ := if M = 0 then 0 else t / M
    have hs_abs : |s| ≤ 1 := by
      dsimp only [s]; split_ifs with hM0
      · simp
      · have hMp : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
        rw [abs_div, abs_of_pos hMp]
        exact (div_le_one hMp).mpr (abs_le.mpr ht)
    have hsM : s * M = t := by
      dsimp only [s]; split_ifs with hM0
      · have h0 : t = 0 := by linarith [ht.1, ht.2]
        simp [hM0, h0]
      · exact div_mul_cancel₀ t hM0
    let g := hf.aestronglyMeasurable.mk f
    have hg_ae : f =ᵐ[volume.restrict I] g := hf.aestronglyMeasurable.ae_eq_mk
    have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    let φ : ℝ → ℝ := fun x ↦ if 0 ≤ g x 0 then s else -s
    have hφm : Measurable φ := Measurable.ite
      (measurableSet_le measurable_const ((coordCLM 0).continuous.measurable.comp hg_meas))
      measurable_const measurable_const
    have hφb : ∀ x, φ x ∈ Set.Icc (-1 : ℝ) 1 := fun x ↦ by
      dsimp only [φ]; split_ifs <;> refine abs_le.mp ?_ <;> simpa using hs_abs
    refine ⟨φ, hφm, hφb, ?_⟩
    ext i; fin_cases i
    change (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1)) 0 =
      (⨍ x in I, φ x • f x ∂volume) 0
    have hlhs : (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1)) 0 = t := by simp
    have hhint := integrableOn_smul_of_mem_Icc hf hφm hφb
    have hcomm := ((coordCLM 0).integral_comp_comm hhint).symm
    simp only [coordCLM_apply, PiLp.smul_apply, smul_eq_mul] at hcomm
    have hcongr : (fun x ↦ φ x * f x 0) =ᵐ[volume.restrict I] fun x ↦ s * ‖f x‖ := by
      refine hg_ae.mono fun x hx ↦ ?_
      dsimp only; rw [hnorm_1 (f x), hx]
      dsimp only [φ]; split_ifs with h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg (not_le.mp h0)]; ring
    rw [hlhs, setAverage_eq, PiLp.smul_apply, smul_eq_mul, hcomm, integral_congr_ae hcongr,
      integral_const_mul, mul_left_comm, ← smul_eq_mul (volume.real I)⁻¹, ← setAverage_eq, hsM]

/-- Positive and negative membership witnesses for `convexBodyAvg` on `Fin 2`. -/
theorem convexBodyAvg_fin_two_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    Nontrivial (Fin 2) ∧ e₀ ∈ convexBodyAvg (fun _ ↦ e₀) (Set.Ico (0 : ℝ) 1) ∧
      e₁ ∉ convexBodyAvg (fun _ ↦ e₀) (Set.Ico (0 : ℝ) 1) := by
  dsimp only; let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨inferInstance, ⟨fun _ ↦ 1, measurable_const, fun _ ↦ ⟨by norm_num, le_rfl⟩, by
      simp [setAverage_eq]⟩, fun ⟨φ, hφm, hφb, hEq⟩ ↦ ?_⟩
  have hint := integrableOn_smul_of_mem_Icc (integrableOn_const (C := e₀) (s := Set.Ico (0 : ℝ) 1)
    (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)) hφm hφb
  have hzero : (⨍ x in Set.Ico (0 : ℝ) 1, φ x • e₀ ∂volume) 1 = 0 := by
    rw [setAverage_eq, ← coordCLM_apply, map_smul, ← (coordCLM (1 : Fin 2)).integral_comp_comm hint]
    simp [coordCLM_apply, e₀]
  have h1 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp
  linarith [congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hEq]
end ConvexBodyAvg
end MeasureTheory
