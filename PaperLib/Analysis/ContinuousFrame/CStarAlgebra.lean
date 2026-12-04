module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Module.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Continuous Frames in Ordered Star Algebras, Block-Matrix C*-Algebras, and Hilbert Modules

Foundations of continuous Bessel families, continuous frames, continuous tight frames, and
continuous Parseval frames in ordered star algebras, finite-dimensional block-matrix
`C*`-algebras `∏ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) 𝕜`, and Hilbert `C*`-modules over
`RCLike` scalar fields `𝕜`.

In a unital star-ordered Banach `ℝ`-algebra `𝒜`, continuous `(A, B)`-frames are characterized
via two-sided order bounds `algebraMap ℝ 𝒜 A ≤ ∫ x, star (φ x) * φ x ∂μ ≤ algebraMap ℝ 𝒜 B`.
In finite-dimensional block-matrix `C*`-algebras `BlockMatrixAlgebra 𝕜 r n`, continuous frames
and tight frames are characterized via Bochner integrability of `x ↦ star (φ x) * φ x`,
invertibility of the block frame integral `blockFrameIntegral μ φ`, blockwise strict positivity
of `RCLike.re (blockFrameIntegral μ φ j).det`, and scalar-identity block frame integrals.

## Main declarations

- Ordered star algebras (`CStarAlgebra`):
  `CStarAlgebra.IsContinuousBesselFamily`, `CStarAlgebra.IsContinuousFrame`,
  `CStarAlgebra.IsContinuousTightFrame`, `CStarAlgebra.IsContinuousParsevalFrame`,
  `CStarAlgebra.IsContinuousFrame.isContinuousBesselFamily`,
  `CStarAlgebra.IsContinuousFrame.smul`,
  `CStarAlgebra.isContinuousFrame_iff_integral_star_mul`.
- Finite-dimensional block-matrix `C*`-algebras (`CStarAlgebra`):
  `CStarAlgebra.BlockMatrixAlgebra`, `CStarAlgebra.blockFrameIntegral`,
  `CStarAlgebra.memLp_blockMatrix_iff_integrable_star_mul`,
  `CStarAlgebra.integrable_star_mul_of_memLp`,
  `CStarAlgebra.blockMatrixContinuousFrame_iff_isUnit_integral`,
  `CStarAlgebra.blockMatrixContinuousFrame_iff_det_pos`,
  `CStarAlgebra.blockMatrixContinuousTightFrame_iff_integral_eq`.
- Hilbert `C*`-modules (`CStarModule`):
  `CStarModule.IsContinuousHilbertModuleBessel`,
  `CStarModule.IsContinuousHilbertModuleFrame`,
  `CStarModule.IsContinuousHilbertModuleFrame.isContinuousHilbertModuleBessel`,
  `CStarModule.IsContinuousHilbertModuleFrame.smul`.
- Concrete witnesses (`CStarAlgebra`):
  `CStarAlgebra.blockMatrixUnitWitness`,
  `CStarAlgebra.isContinuousParsevalFrame_blockMatrixUnitWitness`,
  `CStarAlgebra.not_isContinuousFrame_blockMatrixZeroWitness`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate ComplexOrder Matrix MatrixOrder
  Matrix.Norms.L2Operator

namespace Matrix.Norms.L2Operator

section L2OpRealAlgebra

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Real `NormedSpace` structure on `Matrix m m 𝕜` with the `L²`-operator norm. -/
@[instance_reducible]
noncomputable def instL2OpNormedSpaceReal : NormedSpace ℝ (Matrix m m 𝕜) where
  norm_smul_le r M := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]

scoped[Matrix.Norms.L2Operator] attribute [instance] instL2OpNormedSpaceReal

/-- Real `NormedAlgebra` structure on `Matrix m m 𝕜` with the `L²`-operator norm. -/
@[instance_reducible]
noncomputable def instL2OpNormedAlgebraReal : NormedAlgebra ℝ (Matrix m m 𝕜) where
  norm_smul_le r M := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]

scoped[Matrix.Norms.L2Operator] attribute [instance] instL2OpNormedAlgebraReal

end L2OpRealAlgebra

end Matrix.Norms.L2Operator

namespace CStarAlgebra

section OrderedAlgebra

variable {X 𝒜 : Type*} [MeasurableSpace X] [NormedRing 𝒜] [StarRing 𝒜]
  [PartialOrder 𝒜] [NormedAlgebra ℝ 𝒜]

/-- A family `φ : X → 𝒜` in an ordered star algebra `𝒜` is a continuous `B`-Bessel family with
respect to `μ` if `0 ≤ B` and for every `v : 𝒜`, `x ↦ v * star (φ x) * φ x * star v` is Bochner
integrable with integral at most `algebraMap ℝ 𝒜 B * (v * star v)`. -/
def IsContinuousBesselFamily (μ : Measure X) (φ : X → 𝒜) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : 𝒜, Integrable (fun x ↦ v * star (φ x) * φ x * star v) μ ∧
    (∫ x, v * star (φ x) * φ x * star v ∂μ) ≤ algebraMap ℝ 𝒜 B * (v * star v)

/-- Definitional equation for `CStarAlgebra.IsContinuousBesselFamily`. -/
theorem isContinuousBesselFamily_def (μ : Measure X) (φ : X → 𝒜) (B : ℝ) :
    IsContinuousBesselFamily μ φ B =
      (0 ≤ B ∧ ∀ v : 𝒜, Integrable (fun x ↦ v * star (φ x) * φ x * star v) μ ∧
        (∫ x, v * star (φ x) * φ x * star v ∂μ) ≤ algebraMap ℝ 𝒜 B * (v * star v)) := rfl

/-- Characterization of `CStarAlgebra.IsContinuousBesselFamily`. -/
@[simp, grind =]
theorem isContinuousBesselFamily_iff {μ : Measure X} {φ : X → 𝒜} {B : ℝ} :
    IsContinuousBesselFamily μ φ B ↔
      0 ≤ B ∧ ∀ v : 𝒜, Integrable (fun x ↦ v * star (φ x) * φ x * star v) μ ∧
        (∫ x, v * star (φ x) * φ x * star v ∂μ) ≤ algebraMap ℝ 𝒜 B * (v * star v) := Iff.rfl

/-- Nonnegativity of the upper bound `B` for a continuous Bessel family in `𝒜`. -/
theorem IsContinuousBesselFamily.nonneg {μ : Measure X} {φ : X → 𝒜} {B : ℝ}
    (hb : IsContinuousBesselFamily μ φ B) : 0 ≤ B := hb.1

/-- Integrability of `x ↦ v * star (φ x) * φ x * star v` for a continuous Bessel family in `𝒜`. -/
theorem IsContinuousBesselFamily.integrable {μ : Measure X} {φ : X → 𝒜} {B : ℝ}
    (hb : IsContinuousBesselFamily μ φ B) (v : 𝒜) :
    Integrable (fun x ↦ v * star (φ x) * φ x * star v) μ := (hb.2 v).1

/-- Upper integral bound
`(∫ x, v * star (φ x) * φ x * star v ∂μ) ≤ algebraMap ℝ 𝒜 B * (v * star v)`. -/
theorem IsContinuousBesselFamily.integral_le {μ : Measure X} {φ : X → 𝒜} {B : ℝ}
    (hb : IsContinuousBesselFamily μ φ B) (v : 𝒜) :
    (∫ x, v * star (φ x) * φ x * star v ∂μ) ≤ algebraMap ℝ 𝒜 B * (v * star v) := (hb.2 v).2

/-- A family `φ : X → 𝒜` in an ordered star algebra `𝒜` is a continuous `(A, B)`-frame with
respect to `μ` if `0 < A ≤ B` and for every `v : 𝒜`, `x ↦ v * star (φ x) * φ x * star v` is Bochner
integrable with integral bounded between `algebraMap ℝ 𝒜 A * (v * star v)` and
`algebraMap ℝ 𝒜 B * (v * star v)`. -/
def IsContinuousFrame (μ : Measure X) (φ : X → 𝒜) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ v : 𝒜, Integrable (fun x ↦ v * star (φ x) * φ x * star v) μ ∧
    algebraMap ℝ 𝒜 A * (v * star v) ≤ (∫ x, v * star (φ x) * φ x * star v ∂μ) ∧
    (∫ x, v * star (φ x) * φ x * star v ∂μ) ≤ algebraMap ℝ 𝒜 B * (v * star v)

/-- Definitional equation for `CStarAlgebra.IsContinuousFrame`. -/
theorem isContinuousFrame_def (μ : Measure X) (φ : X → 𝒜) (A B : ℝ) :
    IsContinuousFrame μ φ A B =
      (0 < A ∧ A ≤ B ∧ ∀ v : 𝒜, Integrable (fun x ↦ v * star (φ x) * φ x * star v) μ ∧
        algebraMap ℝ 𝒜 A * (v * star v) ≤ (∫ x, v * star (φ x) * φ x * star v ∂μ) ∧
        (∫ x, v * star (φ x) * φ x * star v ∂μ) ≤ algebraMap ℝ 𝒜 B * (v * star v)) := rfl

/-- Characterization of `CStarAlgebra.IsContinuousFrame`. -/
@[simp, grind =]
theorem isContinuousFrame_iff {μ : Measure X} {φ : X → 𝒜} {A B : ℝ} :
    IsContinuousFrame μ φ A B ↔
      0 < A ∧ A ≤ B ∧ ∀ v : 𝒜, Integrable (fun x ↦ v * star (φ x) * φ x * star v) μ ∧
        algebraMap ℝ 𝒜 A * (v * star v) ≤ (∫ x, v * star (φ x) * φ x * star v ∂μ) ∧
        (∫ x, v * star (φ x) * φ x * star v ∂μ) ≤ algebraMap ℝ 𝒜 B * (v * star v) := Iff.rfl

/-- Strict positivity of the lower frame bound `A`. -/
theorem IsContinuousFrame.lower_pos {μ : Measure X} {φ : X → 𝒜} {A B : ℝ}
    (hf : IsContinuousFrame μ φ A B) : 0 < A := hf.1

/-- Ordering `A ≤ B` between the lower and upper frame bounds. -/
theorem IsContinuousFrame.lower_le_upper {μ : Measure X} {φ : X → 𝒜} {A B : ℝ}
    (hf : IsContinuousFrame μ φ A B) : A ≤ B := hf.2.1

/-- Integrability of `x ↦ v * star (φ x) * φ x * star v` for a continuous frame in `𝒜`. -/
theorem IsContinuousFrame.integrable {μ : Measure X} {φ : X → 𝒜} {A B : ℝ}
    (hf : IsContinuousFrame μ φ A B) (v : 𝒜) :
    Integrable (fun x ↦ v * star (φ x) * φ x * star v) μ := (hf.2.2 v).1

/-- Lower integral bound
`algebraMap ℝ 𝒜 A * (v * star v) ≤ ∫ x, v * star (φ x) * φ x * star v ∂μ`. -/
theorem IsContinuousFrame.le_integral {μ : Measure X} {φ : X → 𝒜} {A B : ℝ}
    (hf : IsContinuousFrame μ φ A B) (v : 𝒜) :
    algebraMap ℝ 𝒜 A * (v * star v) ≤ (∫ x, v * star (φ x) * φ x * star v ∂μ) := (hf.2.2 v).2.1

/-- Upper integral bound
`(∫ x, v * star (φ x) * φ x * star v ∂μ) ≤ algebraMap ℝ 𝒜 B * (v * star v)`. -/
theorem IsContinuousFrame.integral_le {μ : Measure X} {φ : X → 𝒜} {A B : ℝ}
    (hf : IsContinuousFrame μ φ A B) (v : 𝒜) :
    (∫ x, v * star (φ x) * φ x * star v ∂μ) ≤ algebraMap ℝ 𝒜 B * (v * star v) := (hf.2.2 v).2.2

/-- Every continuous `(A, B)`-frame in `𝒜` is a continuous `B`-Bessel family. -/
theorem IsContinuousFrame.isContinuousBesselFamily {μ : Measure X} {φ : X → 𝒜} {A B : ℝ}
    (hf : IsContinuousFrame μ φ A B) : IsContinuousBesselFamily μ φ B :=
  ⟨(hf.lower_pos.trans_le hf.lower_le_upper).le, fun v ↦ ⟨hf.integrable v, hf.integral_le v⟩⟩

/-- Scaling a continuous `(A, B)`-frame in `𝒜` by a nonzero scalar `c : ℝ` yields a continuous
`(c ^ 2 * A, c ^ 2 * B)`-frame. -/
theorem IsContinuousFrame.smul [StarModule ℝ 𝒜] [PosSMulMono ℝ 𝒜]
    {μ : Measure X} {φ : X → 𝒜} {A B : ℝ}
    (hf : IsContinuousFrame μ φ A B) {c : ℝ} (hc : c ≠ 0) :
    IsContinuousFrame μ (fun x ↦ c • φ x) (c ^ 2 * A) (c ^ 2 * B) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  refine ⟨mul_pos hc2 hf.lower_pos, mul_le_mul_of_nonneg_left hf.lower_le_upper hc2.le, fun v ↦ ?_⟩
  have hfn : (fun x ↦ v * star (c • φ x) * (c • φ x) * star v) =
      fun x ↦ c ^ 2 • (v * star (φ x) * φ x * star v) := by
    ext x
    rw [star_smul, star_trivial, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, smul_smul, sq]
  rw [hfn, integral_smul]
  refine ⟨(hf.integrable v).smul (c ^ 2), ?_, ?_⟩
  · have hmul : algebraMap ℝ 𝒜 (c ^ 2 * A) * (v * star v) =
        c ^ 2 • (algebraMap ℝ 𝒜 A * (v * star v)) := by
      rw [map_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]
    rw [hmul]
    exact smul_le_smul_of_nonneg_left (hf.le_integral v) hc2.le
  · have hmul : algebraMap ℝ 𝒜 (c ^ 2 * B) * (v * star v) =
        c ^ 2 • (algebraMap ℝ 𝒜 B * (v * star v)) := by
      rw [map_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]
    rw [hmul]
    exact smul_le_smul_of_nonneg_left (hf.integral_le v) hc2.le

/-- A continuous `a`-tight frame in `𝒜` is a continuous `(a, a)`-frame. -/
def IsContinuousTightFrame (μ : Measure X) (φ : X → 𝒜) (a : ℝ) : Prop :=
  IsContinuousFrame μ φ a a

/-- Definitional equation for `CStarAlgebra.IsContinuousTightFrame`. -/
theorem isContinuousTightFrame_def (μ : Measure X) (φ : X → 𝒜) (a : ℝ) :
    IsContinuousTightFrame μ φ a = IsContinuousFrame μ φ a a := rfl

/-- Characterization of `CStarAlgebra.IsContinuousTightFrame`. -/
@[simp, grind =]
theorem isContinuousTightFrame_iff {μ : Measure X} {φ : X → 𝒜} {a : ℝ} :
    IsContinuousTightFrame μ φ a ↔ IsContinuousFrame μ φ a a := Iff.rfl

/-- A continuous Parseval frame in `𝒜` is a continuous `(1, 1)`-frame. -/
def IsContinuousParsevalFrame (μ : Measure X) (φ : X → 𝒜) : Prop :=
  IsContinuousFrame μ φ 1 1

/-- Definitional equation for `CStarAlgebra.IsContinuousParsevalFrame`. -/
theorem isContinuousParsevalFrame_def (μ : Measure X) (φ : X → 𝒜) :
    IsContinuousParsevalFrame μ φ = IsContinuousFrame μ φ 1 1 := rfl

/-- Characterization of `CStarAlgebra.IsContinuousParsevalFrame`. -/
@[simp, grind =]
theorem isContinuousParsevalFrame_iff {μ : Measure X} {φ : X → 𝒜} :
    IsContinuousParsevalFrame μ φ ↔ IsContinuousFrame μ φ 1 1 := Iff.rfl

/-- In a unital star-ordered Banach `ℝ`-algebra `𝒜`, `IsContinuousFrame μ φ A B` is equivalent to
`0 < A ≤ B`, integrability of `x ↦ star (φ x) * φ x`, and
`algebraMap ℝ 𝒜 A ≤ ∫ x, star (φ x) * φ x ∂μ ≤ algebraMap ℝ 𝒜 B`. -/
theorem isContinuousFrame_iff_integral_star_mul [CompleteSpace 𝒜] [StarOrderedRing 𝒜]
    {μ : Measure X} {φ : X → 𝒜} {A B : ℝ} :
    IsContinuousFrame μ φ A B ↔
      0 < A ∧ A ≤ B ∧ Integrable (fun x ↦ star (φ x) * φ x) μ ∧
        algebraMap ℝ 𝒜 A ≤ (∫ x, star (φ x) * φ x ∂μ) ∧
        (∫ x, star (φ x) * φ x ∂μ) ≤ algebraMap ℝ 𝒜 B := by
  constructor
  · intro hf
    obtain ⟨hint1, hlo1, hhi1⟩ := hf.2.2 1
    simp only [one_mul, star_one, mul_one] at hint1 hlo1 hhi1
    exact ⟨hf.lower_pos, hf.lower_le_upper, hint1, hlo1, hhi1⟩
  · rintro ⟨hA, hAB, hint, hlo, hhi⟩
    refine ⟨hA, hAB, fun v ↦ ?_⟩
    let Tv : 𝒜 →L[ℝ] 𝒜 :=
      ((ContinuousLinearMap.mul ℝ 𝒜).flip (star v)).comp (ContinuousLinearMap.mul ℝ 𝒜 v)
    have hTv : ∀ a : 𝒜, Tv a = v * a * star v := fun a ↦ rfl
    have hfn : (fun x ↦ v * star (φ x) * φ x * star v) = fun x ↦ Tv (star (φ x) * φ x) := by
      ext x; simp only [hTv, mul_assoc]
    have hint_v : Integrable (fun x ↦ v * star (φ x) * φ x * star v) μ := by
      rw [hfn]; exact Tv.integrable_comp hint
    have hint_eq : (∫ x, v * star (φ x) * φ x * star v ∂μ) =
        v * (∫ x, star (φ x) * φ x ∂μ) * star v := by
      have hcomm := Tv.integral_comp_comm hint
      dsimp only [Tv] at hcomm
      simpa only [hfn, mul_assoc, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using hcomm
    have hconj_scale : ∀ c : ℝ,
        v * algebraMap ℝ 𝒜 c * star v = algebraMap ℝ 𝒜 c * (v * star v) := by
      intro c
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc,
        one_mul]
    refine ⟨hint_v, ?_, ?_⟩
    · rw [hint_eq, ← hconj_scale A]
      exact star_right_conjugate_le_conjugate hlo v
    · rw [hint_eq, ← hconj_scale B]
      exact star_right_conjugate_le_conjugate hhi v

end OrderedAlgebra

section BlockMatrix

/-- Finite-dimensional block-matrix `C*`-algebra `∏ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) 𝕜`. -/
abbrev BlockMatrixAlgebra (𝕜 : Type*) (r : ℕ) (n : Fin r → ℕ) :=
  ∀ j : Fin r, Matrix (Fin (n j)) (Fin (n j)) 𝕜

variable {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {r : ℕ} {n : Fin r → ℕ}

variable (μ) in
/-- The frame integral `∫ x, star (φ x) * φ x ∂μ` in `BlockMatrixAlgebra 𝕜 r n`. -/
noncomputable def blockFrameIntegral (φ : X → BlockMatrixAlgebra 𝕜 r n) :
    BlockMatrixAlgebra 𝕜 r n :=
  ∫ x, star (φ x) * φ x ∂μ

/-- Definitional equation for `CStarAlgebra.blockFrameIntegral`. -/
theorem blockFrameIntegral_def (μ : Measure X) (φ : X → BlockMatrixAlgebra 𝕜 r n) :
    blockFrameIntegral μ φ = ∫ x, star (φ x) * φ x ∂μ := rfl

private lemma blockFrameIntegral_apply {μ : Measure X} {φ : X → BlockMatrixAlgebra 𝕜 r n}
    (hint : Integrable (fun x ↦ star (φ x) * φ x) μ) (j : Fin r) :
    blockFrameIntegral μ φ j = ∫ x, (φ x j)ᴴ * φ x j ∂μ := by
  rw [blockFrameIntegral_def]
  exact ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm hint).symm

private noncomputable def toEuclideanOp {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) :
    EuclideanSpace 𝕜 (Fin m) →L[𝕜] EuclideanSpace 𝕜 (Fin m) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

private lemma norm_toEuclideanOp {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) :
    ‖toEuclideanOp M‖ = ‖M‖ := by
  have heq : toEuclideanOp M =
      (Matrix.toEuclideanCLM : Matrix (Fin m) (Fin m) 𝕜 ≃⋆ₐ[𝕜] _) M := by
    ext v i; rfl
  rw [heq]; rfl

private lemma toEuclideanOp_apply_single {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) (a b : Fin m) :
    ⟪EuclideanSpace.single a (1 : 𝕜), toEuclideanOp M (EuclideanSpace.single b (1 : 𝕜))⟫_𝕜 =
      M a b := by
  simp [toEuclideanOp, PiLp.inner_apply, PiLp.single_apply, RCLike.inner_apply,
    Matrix.toLpLin_apply]

private lemma toEuclideanOp_inner_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) (w : Fin m → 𝕜) :
    ⟪WithLp.toLp 2 w, toEuclideanOp M (WithLp.toLp 2 w)⟫_𝕜 = star w ⬝ᵥ M *ᵥ w := by
  simp only [toEuclideanOp, LinearMap.coe_toContinuousLinearMap',
    PiLp.inner_apply, RCLike.inner_apply, dotProduct, Matrix.toLpLin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← RCLike.star_def, Pi.star_apply, mul_comm]

private lemma norm_entry_le_l2OpNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) (a b : Fin m) :
    ‖M a b‖ ≤ ‖M‖ := by
  rw [← norm_toEuclideanOp M, ← toEuclideanOp_apply_single M a b]
  have hcs := norm_inner_le_norm (𝕜 := 𝕜) (EuclideanSpace.single a (1 : 𝕜))
    (toEuclideanOp M (EuclideanSpace.single b (1 : 𝕜)))
  have hop := (toEuclideanOp M).le_opNorm (EuclideanSpace.single b (1 : 𝕜))
  have hb : ‖(EuclideanSpace.single b (1 : 𝕜) : EuclideanSpace 𝕜 (Fin m))‖ = 1 := by
    simp [PiLp.norm_single]
  have ha : ‖(EuclideanSpace.single a (1 : 𝕜) : EuclideanSpace 𝕜 (Fin m))‖ = 1 := by
    simp [PiLp.norm_single]
  rw [hb, mul_one] at hop
  rw [ha, one_mul] at hcs
  exact hcs.trans hop

/-- A family `φ : X → BlockMatrixAlgebra 𝕜 r n` belongs to `L²(μ)` if and only if it is a.e.
strongly measurable and `x ↦ star (φ x) * φ x` is Bochner integrable. -/
theorem memLp_blockMatrix_iff_integrable_star_mul {φ : X → BlockMatrixAlgebra 𝕜 r n} :
    MemLp φ 2 μ ↔
      AEStronglyMeasurable φ μ ∧ Integrable (fun x ↦ star (φ x) * φ x) μ := by
  constructor
  · intro hφ
    refine ⟨hφ.aestronglyMeasurable, ?_⟩
    have hsq : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).mp hφ
    have hmeas : AEStronglyMeasurable (fun x ↦ star (φ x) * φ x) μ :=
      (continuous_star.mul continuous_id).comp_aestronglyMeasurable hφ.aestronglyMeasurable
    refine hsq.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    calc ‖star (φ x) * φ x‖ ≤ ‖star (φ x)‖ * ‖φ x‖ := norm_mul_le _ _
      _ = ‖φ x‖ ^ 2 := by rw [norm_star, sq]
  · rintro ⟨hmeas, hint⟩
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    have hint_j : ∀ j : Fin r, Integrable (fun x ↦ (φ x j)ᴴ * φ x j) μ := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) j).integrable_comp hint
    have hentry_sq : ∀ (j : Fin r) (a b : Fin (n j)),
        Integrable (fun x ↦ ‖φ x j a b‖ ^ 2) μ := by
      intro j a b
      let Lbb : Matrix (Fin (n j)) (Fin (n j)) 𝕜 →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun M ↦ RCLike.re (M b b)
            map_add' := fun _ _ ↦ by simp
            map_smul' := fun c M ↦ by simp [RCLike.real_smul_eq_coe_mul] }
          1
          (fun A ↦ by
            change |RCLike.re (A b b)| ≤ 1 * ‖A‖
            rw [one_mul]
            exact (RCLike.abs_re_le_norm _).trans (norm_entry_le_l2OpNorm A b b))
      have hdiag : Integrable (fun x ↦ RCLike.re (((φ x j)ᴴ * φ x j) b b)) μ :=
        Lbb.integrable_comp (hint_j j)
      have hae_meas : AEStronglyMeasurable (fun x ↦ ‖φ x j a b‖ ^ 2) μ := by
        have hcomp : Continuous fun A : BlockMatrixAlgebra 𝕜 r n ↦ ‖A j a b‖ ^ 2 :=
          (continuous_norm.comp
            (continuous_pi_iff.mp (continuous_pi_iff.mp (continuous_apply j) a) b)).pow 2
        exact hcomp.comp_aestronglyMeasurable hmeas
      refine hdiag.mono' hae_meas (Eventually.of_forall fun x ↦ ?_)
      have hterm : ∀ k : Fin (n j), 0 ≤ RCLike.re ((φ x j)ᴴ b k * φ x j k b) := fun k ↦ by
        rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
          RCLike.ofReal_re]
        exact sq_nonneg _
      have hle := Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_univ a)
      have ha_eq : RCLike.re ((φ x j)ᴴ b a * φ x j a b) = ‖φ x j a b‖ ^ 2 := by
        rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
          RCLike.ofReal_re]
      have hdiag_eq : RCLike.re (((φ x j)ᴴ * φ x j) b b) = ∑ k : Fin (n j), ‖φ x j k b‖ ^ 2 := by
        rw [Matrix.mul_apply, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
          RCLike.ofReal_re]
      rw [Real.norm_of_nonneg (sq_nonneg _), hdiag_eq, ← ha_eq]
      exact hle.trans_eq (Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
          RCLike.ofReal_re])
    have hnorm_le : ∀ x : X, ‖φ x‖ ^ 2 ≤
        (r : ℝ) * ∑ j : Fin r, ∑ a : Fin (n j), ∑ b : Fin (n j), ‖φ x j a b‖ ^ 2 := by
      intro x
      have hpi : ‖φ x‖ ≤ ∑ j : Fin r, ‖φ x j‖ := by
        rw [Pi.norm_def]
        have hle : Finset.univ.sup (fun j : Fin r ↦ ‖φ x j‖₊) ≤ ∑ j : Fin r, ‖φ x j‖₊ :=
          Finset.sup_le fun j _ ↦
            Finset.single_le_sum (f := fun i : Fin r ↦ ‖φ x i‖₊)
              (fun _ _ ↦ bot_le) (Finset.mem_univ j)
        exact (NNReal.coe_le_coe.mpr hle).trans_eq (NNReal.coe_sum _ _)
      have hblock : ∀ j : Fin r, ‖φ x j‖ ^ 2 ≤
          ∑ a : Fin (n j), ∑ b : Fin (n j), ‖φ x j a b‖ ^ 2 := by
        intro j
        rw [← norm_toEuclideanOp (φ x j)]
        have hop_le : ‖toEuclideanOp (φ x j)‖ ≤
            √(∑ a : Fin (n j), ∑ b : Fin (n j), ‖φ x j a b‖ ^ 2) := by
          refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
          rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
          refine Real.sqrt_le_sqrt ?_
          rw [mul_pow, Real.sq_sqrt
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          simp only [toEuclideanOp, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
            EuclideanSpace.norm_sq_eq]
          have hrow : ∀ a : Fin (n j),
              ‖∑ b : Fin (n j), φ x j a b * v b‖ ^ 2 ≤
                (∑ b : Fin (n j), ‖φ x j a b‖ ^ 2) * ∑ b : Fin (n j), ‖v b‖ ^ 2 := by
            intro a
            calc ‖∑ b : Fin (n j), φ x j a b * v b‖ ^ 2
                ≤ (∑ b : Fin (n j), ‖φ x j a b * v b‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
              _ = (∑ b : Fin (n j), ‖φ x j a b‖ * ‖v b‖) ^ 2 := by simp [norm_mul]
              _ ≤ (∑ b : Fin (n j), ‖φ x j a b‖ ^ 2) * ∑ b : Fin (n j), ‖v b‖ ^ 2 :=
                  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          calc ∑ a : Fin (n j), ‖∑ b : Fin (n j), φ x j a b * v b‖ ^ 2
              ≤ ∑ a : Fin (n j),
                  (∑ b : Fin (n j), ‖φ x j a b‖ ^ 2) * ∑ b : Fin (n j), ‖v b‖ ^ 2 :=
                Finset.sum_le_sum fun a _ ↦ hrow a
            _ = (∑ a : Fin (n j), ∑ b : Fin (n j), ‖φ x j a b‖ ^ 2) *
                  ∑ b : Fin (n j), ‖v b‖ ^ 2 := by rw [← Finset.sum_mul]
        calc ‖toEuclideanOp (φ x j)‖ ^ 2
            ≤ (√(∑ a : Fin (n j), ∑ b : Fin (n j), ‖φ x j a b‖ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hop_le 2
          _ = ∑ a : Fin (n j), ∑ b : Fin (n j), ‖φ x j a b‖ ^ 2 :=
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hcs_r : (∑ j : Fin r, ‖φ x j‖) ^ 2 ≤ (r : ℝ) * ∑ j : Fin r, ‖φ x j‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r ↦ (1 : ℝ))
          (fun j ↦ ‖φ x j‖)
        simpa [one_mul, mul_comm] using h
      calc ‖φ x‖ ^ 2 ≤ (∑ j : Fin r, ‖φ x j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hpi 2
        _ ≤ (r : ℝ) * ∑ j : Fin r, ‖φ x j‖ ^ 2 := hcs_r
        _ ≤ (r : ℝ) * ∑ j : Fin r, ∑ a : Fin (n j), ∑ b : Fin (n j), ‖φ x j a b‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hblock j) (Nat.cast_nonneg r)
    have hsum_int : Integrable (fun x ↦
        (r : ℝ) * ∑ j : Fin r, ∑ a : Fin (n j), ∑ b : Fin (n j), ‖φ x j a b‖ ^ 2) μ :=
      (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun a _ ↦
        integrable_finsetSum _ fun b _ ↦ hentry_sq j a b).const_mul (r : ℝ)
    refine hsum_int.mono' (hmeas.norm.pow 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hnorm_le x

/-- If `U, V : X → BlockMatrixAlgebra 𝕜 r n` belong to `L²(μ)`, then `x ↦ star (U x) * V x` is
Bochner integrable. -/
theorem integrable_star_mul_of_memLp {U V : X → BlockMatrixAlgebra 𝕜 r n}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    Integrable (fun x ↦ star (U x) * V x) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ star (U x) * V x) μ :=
    (continuous_star.comp_aestronglyMeasurable hU.aestronglyMeasurable).mul
      hV.aestronglyMeasurable
  have hprod : Integrable (fun x ↦ ‖U x‖ * ‖V x‖) μ := hU.norm.integrable_mul hV.norm
  refine hprod.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_star (U x)).le (norm_nonneg _))

/-- Each diagonal block `blockFrameIntegral μ φ j` of the block-matrix frame integral is
positive semidefinite whenever `x ↦ star (φ x) * φ x` is Bochner integrable. -/
theorem posSemidef_blockFrameIntegral {μ : Measure X} {φ : X → BlockMatrixAlgebra 𝕜 r n}
    (hint : Integrable (fun x ↦ star (φ x) * φ x) μ) (j : Fin r) :
    (blockFrameIntegral μ φ j).PosSemidef := by
  rw [blockFrameIntegral_apply hint j]
  have hint_j : Integrable (fun x ↦ (φ x j)ᴴ * φ x j) μ :=
    (ContinuousLinearMap.proj (R := ℝ) j).integrable_comp hint
  refine ⟨?_, fun w ↦ ?_⟩
  · ext a b
    let Lab : Matrix (Fin (n j)) (Fin (n j)) 𝕜 →L[ℝ] 𝕜 :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M a b
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun c M ↦ by simp [RCLike.real_smul_eq_coe_mul] }
        1
        (fun A ↦ by
          change ‖A a b‖ ≤ 1 * ‖A‖
          rw [one_mul]
          exact norm_entry_le_l2OpNorm A a b)
    let Lba : Matrix (Fin (n j)) (Fin (n j)) 𝕜 →L[ℝ] 𝕜 :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ star (M b a)
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun c M ↦ by simp [RCLike.real_smul_eq_coe_mul] }
        1
        (fun A ↦ by
          change ‖star (A b a)‖ ≤ 1 * ‖A‖
          rw [one_mul, norm_star]
          exact norm_entry_le_l2OpNorm A b a)
    have hLba := Lba.integral_comp_comm hint_j
    have hLab := Lab.integral_comp_comm hint_j
    rw [Matrix.conjTranspose_apply]
    change Lba (∫ x, (φ x j)ᴴ * φ x j ∂μ) = Lab (∫ x, (φ x j)ᴴ * φ x j ∂μ)
    rw [← hLba, ← hLab]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact (Matrix.posSemidef_conjTranspose_mul_self (φ x j)).1.apply a b
  · let vw : EuclideanSpace 𝕜 (Fin (n j)) := WithLp.toLp 2 w
    let Qw : Matrix (Fin (n j)) (Fin (n j)) 𝕜 →L[ℝ] 𝕜 :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ ∑ i : Fin (n j), ∑ k : Fin (n j), star (w i) * M i k * w k
          map_add' := fun M N ↦ by
            simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c M ↦ by
            simp only [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            ring }
        (‖vw‖ ^ 2)
        (fun M ↦ by
          change ‖∑ i : Fin (n j), ∑ k : Fin (n j), star (w i) * M i k * w k‖ ≤ ‖vw‖ ^ 2 * ‖M‖
          have hsum_eq : (∑ i : Fin (n j), ∑ k : Fin (n j), star (w i) * M i k * w k) =
              star (w : Fin (n j) → 𝕜) ⬝ᵥ M *ᵥ (w : Fin (n j) → 𝕜) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            ring
          rw [hsum_eq, ← toEuclideanOp_inner_eq M w]
          calc ‖⟪vw, toEuclideanOp M vw⟫_𝕜‖
              ≤ ‖vw‖ * ‖toEuclideanOp M vw‖ := norm_inner_le_norm _ _
            _ ≤ ‖vw‖ * (‖toEuclideanOp M‖ * ‖vw‖) :=
                mul_le_mul_of_nonneg_left ((toEuclideanOp M).le_opNorm vw) (norm_nonneg _)
            _ = ‖vw‖ ^ 2 * ‖M‖ := by rw [norm_toEuclideanOp]; ring)
    have hQw := Qw.integral_comp_comm hint_j
    rw [Finsupp.sum_of_support_subset w (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
    simp only [Finsupp.sum_fintype, mul_zero, implies_true]
    change 0 ≤ Qw (∫ x, (φ x j)ᴴ * φ x j ∂μ)
    rw [← hQw]
    dsimp only [Qw, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hreal : (∫ x, ∑ i : Fin (n j), ∑ k : Fin (n j),
          star (w i) * ((φ x j)ᴴ * φ x j) i k * w k ∂μ) =
        ((∫ x, RCLike.re (∑ i : Fin (n j), ∑ k : Fin (n j),
          star (w i) * ((φ x j)ᴴ * φ x j) i k * w k) ∂μ : ℝ) : 𝕜) := by
      have hpt : (fun x ↦ ∑ i : Fin (n j), ∑ k : Fin (n j),
            star (w i) * ((φ x j)ᴴ * φ x j) i k * w k) =
          fun x ↦ ((RCLike.re (∑ i : Fin (n j), ∑ k : Fin (n j),
            star (w i) * ((φ x j)ᴴ * φ x j) i k * w k) : ℝ) : 𝕜) := by
        ext x
        have hnonneg := (Matrix.posSemidef_conjTranspose_mul_self (φ x j)).2 w
        rw [Finsupp.sum_of_support_subset w (Finset.subset_univ _) _ (fun _ _ ↦ by simp)] at hnonneg
        simp only [Finsupp.sum_fintype, mul_zero, implies_true] at hnonneg
        exact (RCLike.conj_eq_iff_re.mp
          (RCLike.conj_eq_iff_im.mpr (RCLike.nonneg_iff.mp hnonneg).2)).symm
      rw [hpt, integral_ofReal]
    rw [hreal, RCLike.ofReal_nonneg]
    refine integral_nonneg fun x ↦ ?_
    have hnonneg := (Matrix.posSemidef_conjTranspose_mul_self (φ x j)).2 w
    rw [Finsupp.sum_of_support_subset w (Finset.subset_univ _) _ (fun _ _ ↦ by simp)] at hnonneg
    simp only [Finsupp.sum_fintype, mul_zero, implies_true] at hnonneg
    exact (RCLike.nonneg_iff.mp hnonneg).1

private lemma real_smul_one_eq_coe_smul {m : ℕ} (c : ℝ) :
    (c : ℝ) • (1 : Matrix (Fin m) (Fin m) 𝕜) = (c : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜) := by
  ext a b
  simp [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]

private lemma scalar_smul_one_isHermitian {m : ℕ} (c : ℝ) :
    ((c : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma dotProduct_scalar_smul_one_mulVec {m : ℕ} (c : ℝ) (w : Fin m → 𝕜) :
    star w ⬝ᵥ ((c : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) *ᵥ w =
      ((c * (∑ i : Fin m, ‖w i‖ ^ 2) : ℝ) : 𝕜) := by
  simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, RCLike.ofReal_mul, RCLike.ofReal_sum, RCLike.ofReal_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (c : 𝕜), ← mul_assoc, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, mul_comm]

private lemma star_dotProduct_mulVec_eq_re {m : ℕ} {S : Matrix (Fin m) (Fin m) 𝕜}
    (hH : S.IsHermitian) (w : Fin m → 𝕜) :
    star w ⬝ᵥ S *ᵥ w = ((RCLike.re (star w ⬝ᵥ S *ᵥ w) : ℝ) : 𝕜) := by
  refine (RCLike.conj_eq_iff_re.mp ?_).symm
  have h1 : star (star w ⬝ᵥ S *ᵥ w) = star w ⬝ᵥ Sᴴ *ᵥ w := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [← RCLike.star_def, h1, hH.eq]

private lemma matrix_le_scalar_of_re_le {m : ℕ} {S : Matrix (Fin m) (Fin m) 𝕜}
    (hH : S.IsHermitian) {B : ℝ}
    (hB : ∀ w : Fin m → 𝕜, RCLike.re (star w ⬝ᵥ S *ᵥ w) ≤ B * (∑ i : Fin m, ‖w i‖ ^ 2)) :
    S ≤ (B : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜) := by
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(scalar_smul_one_isHermitian B).sub hH, fun w ↦ ?_⟩
  have hre : star w ⬝ᵥ S *ᵥ w = ((RCLike.re (star w ⬝ᵥ S *ᵥ w) : ℝ) : 𝕜) :=
    star_dotProduct_mulVec_eq_re hH w
  have hreal : star w ⬝ᵥ (((B : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) - S) *ᵥ w =
      ((B * (∑ i : Fin m, ‖w i‖ ^ 2) - RCLike.re (star w ⬝ᵥ S *ᵥ w) : ℝ) : 𝕜) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_scalar_smul_one_mulVec]
    nth_rw 1 [hre]
    rw [RCLike.ofReal_sub]
  rw [hreal, RCLike.ofReal_nonneg]
  linarith [hB w]

private lemma scalar_le_matrix_of_le_re {m : ℕ} {S : Matrix (Fin m) (Fin m) 𝕜}
    (hH : S.IsHermitian) {A : ℝ}
    (hA : ∀ w : Fin m → 𝕜, A * (∑ i : Fin m, ‖w i‖ ^ 2) ≤ RCLike.re (star w ⬝ᵥ S *ᵥ w)) :
    (A : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜) ≤ S := by
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH.sub (scalar_smul_one_isHermitian A), fun w ↦ ?_⟩
  have hre : star w ⬝ᵥ S *ᵥ w = ((RCLike.re (star w ⬝ᵥ S *ᵥ w) : ℝ) : 𝕜) :=
    star_dotProduct_mulVec_eq_re hH w
  have hreal : star w ⬝ᵥ (S - ((A : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜))) *ᵥ w =
      ((RCLike.re (star w ⬝ᵥ S *ᵥ w) - A * (∑ i : Fin m, ‖w i‖ ^ 2) : ℝ) : 𝕜) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    nth_rw 1 [hre]
    rw [dotProduct_scalar_smul_one_mulVec, RCLike.ofReal_sub]
  rw [hreal, RCLike.ofReal_nonneg]
  linarith [hA w]

private lemma exists_upper_bound_blockMatrix (S : BlockMatrixAlgebra 𝕜 r n)
    (hS : ∀ j : Fin r, (S j).PosSemidef) :
    ∃ B > 0, S ≤ algebraMap ℝ (BlockMatrixAlgebra 𝕜 r n) B := by
  let B : ℝ := 1 + ∑ j : Fin r, ‖toEuclideanOp (S j)‖
  have hB : 0 < B := by
    have : 0 ≤ ∑ j : Fin r, ‖toEuclideanOp (S j)‖ :=
      Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    linarith
  refine ⟨B, hB, fun j ↦ ?_⟩
  have hnorm_le : ‖toEuclideanOp (S j)‖ ≤ B := by
    have hle : ‖toEuclideanOp (S j)‖ ≤ ∑ i : Fin r, ‖toEuclideanOp (S i)‖ :=
      Finset.single_le_sum (f := fun i ↦ ‖toEuclideanOp (S i)‖)
        (fun i _ ↦ norm_nonneg _) (Finset.mem_univ j)
    linarith
  have hmap : (algebraMap ℝ (BlockMatrixAlgebra 𝕜 r n) B) j =
      (B : 𝕜) • (1 : Matrix (Fin (n j)) (Fin (n j)) 𝕜) := by
    rw [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, real_smul_one_eq_coe_smul]
  rw [hmap]
  refine matrix_le_scalar_of_re_le (hS j).1 fun w ↦ ?_
  let vw : EuclideanSpace 𝕜 (Fin (n j)) := WithLp.toLp 2 w
  rw [← toEuclideanOp_inner_eq (S j) w]
  have hcs : RCLike.re ⟪vw, toEuclideanOp (S j) vw⟫_𝕜 ≤
      ‖toEuclideanOp (S j)‖ * ‖vw‖ ^ 2 := by
    calc RCLike.re ⟪vw, toEuclideanOp (S j) vw⟫_𝕜
        ≤ ‖⟪vw, toEuclideanOp (S j) vw⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖vw‖ * ‖toEuclideanOp (S j) vw‖ := norm_inner_le_norm _ _
      _ ≤ ‖vw‖ * (‖toEuclideanOp (S j)‖ * ‖vw‖) :=
          mul_le_mul_of_nonneg_left ((toEuclideanOp (S j)).le_opNorm vw) (norm_nonneg _)
      _ = ‖toEuclideanOp (S j)‖ * ‖vw‖ ^ 2 := by ring
  have hvw_sq : ‖vw‖ ^ 2 = ∑ i : Fin (n j), ‖w i‖ ^ 2 := by
    simp [vw, EuclideanSpace.norm_sq_eq]
  rw [hvw_sq] at hcs
  exact hcs.trans
    (mul_le_mul_of_nonneg_right hnorm_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma exists_lower_bound_of_posDef_block {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜)
    (hM : M.PosDef) :
    ∃ A : ℝ, 0 < A ∧ (A : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜) ≤ M := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_lt_one, scalar_le_matrix_of_le_re hM.1 fun w ↦ by simp⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let S : Set (EuclideanSpace 𝕜 (Fin m)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hm_pos⟩ (1 : 𝕜), by simp [S]⟩
    let q : EuclideanSpace 𝕜 (Fin m) → ℝ := fun v ↦ RCLike.re ⟪v, toEuclideanOp M v⟫_𝕜
    have hq_cont : Continuous q :=
      RCLike.continuous_re.comp (continuous_id.inner (toEuclideanOp M).continuous)
    obtain ⟨v₀, hv₀S, hv₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace 𝕜 (Fin m)) 1).exists_isMinOn
      hS_ne hq_cont.continuousOn
    have hv₀_ne : WithLp.ofLp v₀ ≠ 0 := by
      intro h0
      have hv0 : v₀ = 0 := WithLp.ofLp_injective (p := 2) h0
      simp [hv0] at hv₀S
    have hA_pos : 0 < q v₀ := by
      have hquad : ⟪v₀, toEuclideanOp M v₀⟫_𝕜 =
          star (WithLp.ofLp v₀) ⬝ᵥ M *ᵥ (WithLp.ofLp v₀) :=
        toEuclideanOp_inner_eq M (WithLp.ofLp v₀)
      rw [show q v₀ = RCLike.re (star (WithLp.ofLp v₀) ⬝ᵥ M *ᵥ (WithLp.ofLp v₀)) by
        simp [q, hquad]]
      exact (RCLike.pos_iff.mp (hM.dotProduct_mulVec_pos hv₀_ne)).1
    refine ⟨q v₀, hA_pos, scalar_le_matrix_of_le_re hM.1 fun w ↦ ?_⟩
    let vw : EuclideanSpace 𝕜 (Fin m) := WithLp.toLp 2 w
    rw [← toEuclideanOp_inner_eq M w]
    change q v₀ * (∑ i : Fin m, ‖w i‖ ^ 2) ≤ q vw
    by_cases hw : vw = 0
    · have hw0 : ∀ i, w i = 0 := fun i ↦ congrFun (congrArg WithLp.ofLp hw) i
      rw [hw]
      simp [q, hw0]
    · have hnw : 0 < ‖vw‖ := norm_pos_iff.mpr hw
      let u : EuclideanSpace 𝕜 (Fin m) := ‖vw‖⁻¹ • vw
      have huS : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hnw.ne']
      have hscale : q vw = ‖vw‖ ^ 2 * q u := by
        have hvw_eq : vw = ‖vw‖ • u := by
          simp [u, smul_smul, mul_inv_cancel₀ hnw.ne']
        conv_lhs => rw [hvw_eq]
        dsimp only [q]
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, inner_smul_left, inner_smul_right,
          RCLike.conj_ofReal, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
        ring
      have hvw_sq : ‖vw‖ ^ 2 = ∑ i : Fin m, ‖w i‖ ^ 2 := by
        simp [vw, EuclideanSpace.norm_sq_eq]
      rw [← hvw_sq, hscale, mul_comm]
      exact mul_le_mul_of_nonneg_left (hv₀_min huS) (sq_nonneg _)

/-- A family `φ : X → BlockMatrixAlgebra 𝕜 r n` admits continuous frame bounds if and only if
`x ↦ star (φ x) * φ x` is Bochner integrable and `blockFrameIntegral μ φ` is a unit. -/
theorem blockMatrixContinuousFrame_iff_isUnit_integral
    {φ : X → BlockMatrixAlgebra 𝕜 r n} :
    (∃ A B, IsContinuousFrame μ φ A B) ↔
      Integrable (fun x ↦ star (φ x) * φ x) μ ∧ IsUnit (blockFrameIntegral μ φ) := by
  simp_rw [isContinuousFrame_iff_integral_star_mul]
  constructor
  · rintro ⟨A, B, hA, hAB, hint, hlo, hhi⟩
    refine ⟨hint, Pi.isUnit_iff.mpr fun j ↦ ?_⟩
    have hpsd := posSemidef_blockFrameIntegral hint j
    refine (hpsd.posDef_iff_isUnit).mp (.of_dotProduct_mulVec_pos hpsd.1 fun w hw ↦ ?_)
    have hlow_j : (A : 𝕜) • (1 : Matrix (Fin (n j)) (Fin (n j)) 𝕜) ≤ blockFrameIntegral μ φ j := by
      have h1 : algebraMap ℝ (Matrix (Fin (n j)) (Fin (n j)) 𝕜) A ≤ blockFrameIntegral μ φ j :=
        hlo j
      rwa [Algebra.algebraMap_eq_smul_one, real_smul_one_eq_coe_smul] at h1
    rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
      at hlow_j
    have hsub := hlow_j.2 w
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_scalar_smul_one_mulVec, sub_nonneg] at hsub
    have hsum_pos : 0 < ∑ i : Fin (n j), ‖w i‖ ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    have hpos : (0 : 𝕜) < ((A * (∑ i : Fin (n j), ‖w i‖ ^ 2) : ℝ) : 𝕜) :=
      RCLike.ofReal_pos.mpr (mul_pos hA hsum_pos)
    exact hpos.trans_le hsub
  · rintro ⟨hint, hunit⟩
    have hpsd : ∀ j : Fin r, (blockFrameIntegral μ φ j).PosSemidef :=
      posSemidef_blockFrameIntegral hint
    obtain ⟨B₀, hB₀_pos, hB₀_le⟩ := exists_upper_bound_blockMatrix (blockFrameIntegral μ φ) hpsd
    have hunit_j := Pi.isUnit_iff.mp hunit
    have hposDef_j : ∀ j : Fin r, (blockFrameIntegral μ φ j).PosDef := fun j ↦
      (hpsd j).posDef_iff_isUnit.mpr (hunit_j j)
    choose Aj hAj_pos hAj_le using fun j : Fin r ↦
      exists_lower_bound_of_posDef_block (blockFrameIntegral μ φ j) (hposDef_j j)
    by_cases hr : r = 0
    · subst hr
      refine ⟨1, max 1 B₀, zero_lt_one, le_max_left _ _, hint,
        fun j ↦ Fin.elim0 j, hB₀_le.trans (fun j ↦ Fin.elim0 j)⟩
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
      have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
      let A : ℝ := Finset.univ.inf' huniv_ne Aj
      have hA_pos : 0 < A := (Finset.lt_inf'_iff huniv_ne).mpr fun j _ ↦ hAj_pos j
      have hA_le : algebraMap ℝ (BlockMatrixAlgebra 𝕜 r n) A ≤ blockFrameIntegral μ φ := by
        intro j
        rw [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, real_smul_one_eq_coe_smul]
        have hAj_bound : A ≤ Aj j := Finset.inf'_le Aj (Finset.mem_univ j)
        refine (scalar_le_matrix_of_le_re (scalar_smul_one_isHermitian (Aj j)) fun w ↦ ?_).trans
          (hAj_le j)
        rw [dotProduct_scalar_smul_one_mulVec, RCLike.ofReal_re]
        exact mul_le_mul_of_nonneg_right hAj_bound (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hB_le : blockFrameIntegral μ φ ≤
          algebraMap ℝ (BlockMatrixAlgebra 𝕜 r n) (max A B₀) := by
        refine hB₀_le.trans fun j ↦ ?_
        rw [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, real_smul_one_eq_coe_smul,
          Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, real_smul_one_eq_coe_smul]
        refine matrix_le_scalar_of_re_le (scalar_smul_one_isHermitian B₀) fun w ↦ ?_
        rw [dotProduct_scalar_smul_one_mulVec, RCLike.ofReal_re]
        exact mul_le_mul_of_nonneg_right (le_max_right A B₀)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact ⟨A, max A B₀, hA_pos, le_max_left _ _, hint, hA_le, hB_le⟩

/-- A family `φ : X → BlockMatrixAlgebra 𝕜 r n` admits continuous frame bounds if and only if
`x ↦ star (φ x) * φ x` is Bochner integrable and every diagonal block of
`blockFrameIntegral μ φ` has determinant with strictly positive real part. -/
theorem blockMatrixContinuousFrame_iff_det_pos
    {φ : X → BlockMatrixAlgebra 𝕜 r n} :
    (∃ A B, IsContinuousFrame μ φ A B) ↔
      Integrable (fun x ↦ star (φ x) * φ x) μ ∧
        ∀ j : Fin r, 0 < RCLike.re (blockFrameIntegral μ φ j).det := by
  rw [blockMatrixContinuousFrame_iff_isUnit_integral]
  refine and_congr_right fun hint ↦ ?_
  rw [Pi.isUnit_iff]
  refine forall_congr' fun j ↦ ?_
  have hpsd := posSemidef_blockFrameIntegral hint j
  rw [← hpsd.posDef_iff_isUnit]
  refine ⟨fun hpd ↦ (RCLike.pos_iff.mp hpd.det_pos).1, fun hre ↦ ?_⟩
  have hdet_ne : (blockFrameIntegral μ φ j).det ≠ 0 := by
    intro h0; rw [h0, map_zero] at hre; exact lt_irrefl 0 hre
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet_ne

/-- Characterization of continuous `a`-tight frames (`0 < a`) in `BlockMatrixAlgebra 𝕜 r n` via
`blockFrameIntegral μ φ = algebraMap ℝ (BlockMatrixAlgebra 𝕜 r n) a`. -/
theorem blockMatrixContinuousTightFrame_iff_integral_eq
    {φ : X → BlockMatrixAlgebra 𝕜 r n} {a : ℝ} (ha : 0 < a) :
    IsContinuousFrame μ φ a a ↔
      Integrable (fun x ↦ star (φ x) * φ x) μ ∧
        blockFrameIntegral μ φ = algebraMap ℝ (BlockMatrixAlgebra 𝕜 r n) a := by
  rw [isContinuousFrame_iff_integral_star_mul, blockFrameIntegral_def]
  exact ⟨fun ⟨_, _, hint, hlo, hhi⟩ ↦ ⟨hint, le_antisymm hhi hlo⟩,
    fun ⟨hint, heq⟩ ↦ ⟨ha, le_rfl, hint, heq.ge, heq.le⟩⟩

end BlockMatrix

end CStarAlgebra

namespace CStarModule

section HilbertModuleFrames

variable {X 𝒜 ℋ : Type*} [MeasurableSpace X] [NormedRing 𝒜] [StarRing 𝒜]
  [PartialOrder 𝒜] [NormedAlgebra ℝ 𝒜] [Module ℂ 𝒜] [AddCommGroup ℋ] [Module ℂ ℋ]
  [SMul 𝒜 ℋ] [Norm ℋ] [CStarModule 𝒜 ℋ]

variable (𝒜) in
/-- A family `φ : X → ℋ` in a Hilbert `C*`-module `ℋ` over `𝒜` is a continuous `B`-Bessel
family with respect to `μ` if `0 ≤ B` and for every `v : ℋ`,
`x ↦ ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜` is Bochner integrable with integral at most `B • ⟪v, v⟫_𝒜`. -/
def IsContinuousHilbertModuleBessel (μ : Measure X) (φ : X → ℋ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : ℋ, Integrable (fun x ↦ ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜) μ ∧
    (∫ x, ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜 ∂μ) ≤ B • ⟪v, v⟫_𝒜

variable (𝒜) in
/-- Definitional equation for `CStarModule.IsContinuousHilbertModuleBessel`. -/
theorem isContinuousHilbertModuleBessel_def (μ : Measure X) (φ : X → ℋ) (B : ℝ) :
    IsContinuousHilbertModuleBessel 𝒜 μ φ B =
      (0 ≤ B ∧ ∀ v : ℋ, Integrable (fun x ↦ ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜) μ ∧
        (∫ x, ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜 ∂μ) ≤ B • ⟪v, v⟫_𝒜) := rfl

variable (𝒜) in
/-- Characterization of `CStarModule.IsContinuousHilbertModuleBessel`. -/
@[simp, grind =]
theorem isContinuousHilbertModuleBessel_iff {μ : Measure X} {φ : X → ℋ} {B : ℝ} :
    IsContinuousHilbertModuleBessel 𝒜 μ φ B ↔
      0 ≤ B ∧ ∀ v : ℋ, Integrable (fun x ↦ ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜) μ ∧
        (∫ x, ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜 ∂μ) ≤ B • ⟪v, v⟫_𝒜 := Iff.rfl

variable (𝒜) in
/-- A family `φ : X → ℋ` in a Hilbert `C*`-module `ℋ` over `𝒜` is a continuous `(A, B)`-frame
with respect to `μ` if `0 < A ≤ B` and for every `v : ℋ`, `x ↦ ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜` is
Bochner integrable with integral bounded between `A • ⟪v, v⟫_𝒜` and `B • ⟪v, v⟫_𝒜`. -/
def IsContinuousHilbertModuleFrame (μ : Measure X) (φ : X → ℋ) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ v : ℋ, Integrable (fun x ↦ ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜) μ ∧
    A • ⟪v, v⟫_𝒜 ≤ (∫ x, ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜 ∂μ) ∧
    (∫ x, ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜 ∂μ) ≤ B • ⟪v, v⟫_𝒜

variable (𝒜) in
/-- Definitional equation for `CStarModule.IsContinuousHilbertModuleFrame`. -/
theorem isContinuousHilbertModuleFrame_def (μ : Measure X) (φ : X → ℋ) (A B : ℝ) :
    IsContinuousHilbertModuleFrame 𝒜 μ φ A B =
      (0 < A ∧ A ≤ B ∧ ∀ v : ℋ, Integrable (fun x ↦ ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜) μ ∧
        A • ⟪v, v⟫_𝒜 ≤ (∫ x, ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜 ∂μ) ∧
        (∫ x, ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜 ∂μ) ≤ B • ⟪v, v⟫_𝒜) := rfl

variable (𝒜) in
/-- Characterization of `CStarModule.IsContinuousHilbertModuleFrame`. -/
@[simp, grind =]
theorem isContinuousHilbertModuleFrame_iff {μ : Measure X} {φ : X → ℋ} {A B : ℝ} :
    IsContinuousHilbertModuleFrame 𝒜 μ φ A B ↔
      0 < A ∧ A ≤ B ∧ ∀ v : ℋ, Integrable (fun x ↦ ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜) μ ∧
        A • ⟪v, v⟫_𝒜 ≤ (∫ x, ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜 ∂μ) ∧
        (∫ x, ⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜 ∂μ) ≤ B • ⟪v, v⟫_𝒜 := Iff.rfl

variable (𝒜) in
/-- Every continuous `(A, B)`-frame in `ℋ` is a continuous `B`-Bessel family. -/
theorem IsContinuousHilbertModuleFrame.isContinuousHilbertModuleBessel
    {μ : Measure X} {φ : X → ℋ} {A B : ℝ}
    (hf : IsContinuousHilbertModuleFrame 𝒜 μ φ A B) :
    IsContinuousHilbertModuleBessel 𝒜 μ φ B :=
  ⟨(hf.1.trans_le hf.2.1).le, fun v ↦ ⟨(hf.2.2 v).1, (hf.2.2 v).2.2⟩⟩

variable (𝒜) in
/-- Scaling a continuous `(A, B)`-frame in `ℋ` by a nonzero complex scalar `c : ℂ` yields a
continuous `(‖c‖ ^ 2 * A, ‖c‖ ^ 2 * B)`-frame. -/
theorem IsContinuousHilbertModuleFrame.smul [StarModule ℂ 𝒜]
    [IsScalarTower ℂ 𝒜 𝒜] [SMulCommClass ℂ 𝒜 𝒜] [IsScalarTower ℝ ℂ 𝒜] [PosSMulMono ℝ 𝒜]
    {μ : Measure X} {φ : X → ℋ} {A B : ℝ}
    (hf : IsContinuousHilbertModuleFrame 𝒜 μ φ A B) {c : ℂ} (hc : c ≠ 0) :
    IsContinuousHilbertModuleFrame 𝒜 μ (fun x ↦ c • φ x)
      (‖c‖ ^ 2 * A) (‖c‖ ^ 2 * B) := by
  have hc2 : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  refine ⟨mul_pos hc2 hf.1, mul_le_mul_of_nonneg_left hf.2.1 hc2.le, fun v ↦ ?_⟩
  have hfn : (fun x ↦ ⟪c • φ x, v⟫_𝒜 * ⟪v, c • φ x⟫_𝒜) =
      fun x ↦ (‖c‖ ^ 2) • (⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜) := by
    ext x
    rw [inner_smul_left_complex, inner_smul_right_complex, smul_mul_smul_comm,
      RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact IsScalarTower.algebraMap_smul ℂ (‖c‖ ^ 2) (⟪φ x, v⟫_𝒜 * ⟪v, φ x⟫_𝒜)
  rw [hfn, integral_smul]
  refine ⟨(hf.2.2 v).1.smul (‖c‖ ^ 2), ?_, ?_⟩
  · rw [mul_smul]
    exact smul_le_smul_of_nonneg_left (hf.2.2 v).2.1 hc2.le
  · rw [mul_smul]
    exact smul_le_smul_of_nonneg_left (hf.2.2 v).2.2 hc2.le

end HilbertModuleFrames

end CStarModule

namespace CStarAlgebra

section Witnesses

/-- Constant identity family `x ↦ 1` on `Unit` in `BlockMatrixAlgebra ℂ 2 ![1, 2]`. -/
noncomputable def blockMatrixUnitWitness : Unit → BlockMatrixAlgebra ℂ 2 ![1, 2] :=
  fun _ ↦ 1

/-- Non-vacuity witness: `blockMatrixUnitWitness` is a continuous Parseval frame on
`(Unit, Measure.count)` in `BlockMatrixAlgebra ℂ 2 ![1, 2]`. -/
theorem isContinuousParsevalFrame_blockMatrixUnitWitness :
    IsContinuousParsevalFrame (Measure.count : Measure Unit) blockMatrixUnitWitness := by
  rw [isContinuousParsevalFrame_iff, isContinuousFrame_iff_integral_star_mul]
  refine ⟨zero_lt_one, le_rfl, integrable_count_iff.mpr Summable.of_finite, ?_, ?_⟩
  all_goals
    rw [MeasureTheory.integral_count]
    simp [blockMatrixUnitWitness]

/-- Sharpness witness: the zero family `x ↦ 0` in `BlockMatrixAlgebra ℂ 2 ![1, 2]` fails to be a
continuous frame for any `0 < A ≤ B`. -/
theorem not_isContinuousFrame_blockMatrixZeroWitness :
    ¬ ∃ A B, IsContinuousFrame (Measure.count : Measure Unit)
      (fun _ : Unit ↦ (0 : BlockMatrixAlgebra ℂ 2 ![1, 2])) A B := by
  rintro ⟨A, B, hf⟩
  obtain ⟨_, hlo, _⟩ := hf.2.2 1
  simp only [star_zero, mul_zero, integral_zero, star_one, mul_one] at hlo
  have h0 := hlo 0
  rw [Pi.algebraMap_apply, Pi.zero_apply, Algebra.algebraMap_eq_smul_one,
    real_smul_one_eq_coe_smul, ← neg_nonneg, Matrix.nonneg_iff_posSemidef,
    Matrix.posSemidef_iff_dotProduct_mulVec] at h0
  have hquad := h0.2 (fun _ ↦ (1 : ℂ))
  simp only [Matrix.neg_mulVec, dotProduct_neg, dotProduct_scalar_smul_one_mulVec,
    norm_one, one_pow, Left.nonneg_neg_iff] at hquad
  have hA_le : A ≤ 0 := by
    have hre := (Complex.nonpos_iff.mp hquad).1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hre
    change A * ((Finset.univ : Finset (Fin 1)).card : ℝ) ≤ 0 at hre
    have hcard : (0 : ℝ) < (Finset.univ : Finset (Fin 1)).card :=
      Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
    nlinarith [hf.lower_pos]
  linarith [hf.lower_pos]

end Witnesses

end CStarAlgebra
