module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Generalized Frames: Definitions and Basic Bridges

Definitions and foundational operator-theoretic bridges for generalized frames (g-frames),
g-Bessel sequences, tight and Parseval g-frames, g-complete families, g-Riesz sequences,
g-Riesz bases, g-orthonormal bases, and g-biorthonormal pairs over an `RCLike` scalar field `𝕜`
with arbitrary index type `ι` and dependent Hilbert-space fibers `K : ι → Type*`.

## Main declarations

- Basic g-frame predicates (`InnerProductSpace`): `IsGBesselWithBound`, `IsGBessel`,
  `IsGFrameWithBounds`, `IsGFrame`, `IsTightGFrameWithBound`, `IsTightGFrame`,
  `IsParsevalGFrame`, `IsGComplete`, `isGComplete_iff_setOf_eq_singleton`.
- Adjoint-based predicates (`InnerProductSpace`): `IsGFinitelyLinearIndependent`,
  `IsGRieszSequenceWithBounds`, `IsGRieszSequence`, `IsGRieszBasisWithBounds`, `IsGRieszBasis`,
  `isGRieszBasis_iff_exists_bounds`, `IsGOrthonormalBasis`, `isGOrthonormalBasis_iff_const_ite`,
  `nontrivial_of_isGOrthonormalBasis`, `IsGBiorthonormal`, `isGBiorthonormal_iff_const_ite`.
- Transfers (`InnerProductSpace`): `isGBesselWithBound_comp_equiv_iff`,
  `isGBessel_comp_equiv_iff`, `isGFrameWithBounds_comp_equiv_iff`, `isGFrame_comp_equiv_iff`,
  `isGComplete_comp_equiv_iff`, `isGRieszBasis_const_continuousLinearEquiv`,
  `isGRieszBasis_const_unit`.
- Direct sum embedding (`InnerProductSpace`): `lpFiberInclusion`, `directSumGFamily`,
  `isGBesselWithBound_directSumGFamily_iff`, `isGFrameWithBounds_directSumGFamily_iff`,
  `isGFrame_directSumGFamily_iff`.
- Scalar g-family and frame bridges (`InnerProductSpace`): `scalarGFamily`,
  `adjoint_scalarGFamily_one`, `eq_scalarGFamily_adjoint_one`,
  `isGBesselWithBound_scalarGFamily_iff`, `isGFrameWithBounds_scalarGFamily_iff`,
  `isGFrame_scalarGFamily_iff`, `isTightGFrameWithBound_scalarGFamily_iff`,
  `isParsevalGFrame_scalarGFamily_iff`, `isGRieszSequenceWithBounds_scalarGFamily_iff`,
  `isGRieszBasisWithBounds_scalarGFamily_iff`, `isGRieszBasis_scalarGFamily_iff`,
  `isGOrthonormalBasis_scalarGFamily_iff`.
- Nontrivial witnesses (`InnerProductSpace`): `isGOrthonormalBasis_scalarGFamily_basisFun_finTwo`,
  `isTightGFrameWithBound_const_id_finTwo`, `not_isGRieszSequence_const_id_finTwo`,
  `not_isGComplete_zero_finTwo`, `not_isGBessel_const_id_nat`.
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Basic g-Bessel, g-frame, tight, Parseval, and g-complete predicates -/

section BasicDefs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable {Λ : ∀ i : ι, H →L[𝕜] K i} {A B A' B' : ℝ}

/-- A fiberwise operator family `Λ : ∀ i : ι, H →L[𝕜] K i` is a `B`-g-Bessel family if `0 ≤ B`
and, for every `f : H`, `i ↦ ‖Λ i f‖ ^ 2` is summable with sum at most `B * ‖f‖ ^ 2`. -/
def IsGBesselWithBound (Λ : ∀ i : ι, H →L[𝕜] K i) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ f : H, Summable (fun i ↦ ‖Λ i f‖ ^ 2) ∧ (∑' i, ‖Λ i f‖ ^ 2) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `InnerProductSpace.IsGBesselWithBound`. -/
theorem isGBesselWithBound_def (Λ : ∀ i : ι, H →L[𝕜] K i) (B : ℝ) : IsGBesselWithBound Λ B =
    (0 ≤ B ∧ ∀ f : H, Summable (fun i ↦ ‖Λ i f‖ ^ 2) ∧ (∑' i, ‖Λ i f‖ ^ 2) ≤ B * ‖f‖ ^ 2) := by rfl

/-- Characterization of `InnerProductSpace.IsGBesselWithBound`. -/
@[simp, grind =] theorem isGBesselWithBound_iff : IsGBesselWithBound Λ B ↔
    0 ≤ B ∧ ∀ f : H, Summable (fun i ↦ ‖Λ i f‖ ^ 2) ∧ (∑' i, ‖Λ i f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by rfl

/-- Nonnegativity of the upper bound `B` for a `B`-g-Bessel family. -/
theorem IsGBesselWithBound.nonneg (hΛ : IsGBesselWithBound Λ B) : 0 ≤ B := hΛ.1

/-- Summability of `i ↦ ‖Λ i f‖ ^ 2` for a `B`-g-Bessel family. -/
theorem IsGBesselWithBound.summable (hΛ : IsGBesselWithBound Λ B) (f : H) :
    Summable (fun i ↦ ‖Λ i f‖ ^ 2) := (hΛ.2 f).1

/-- Upper Bessel inequality `(∑' i, ‖Λ i f‖ ^ 2) ≤ B * ‖f‖ ^ 2`. -/
theorem IsGBesselWithBound.tsum_le (hΛ : IsGBesselWithBound Λ B) (f : H) :
    (∑' i, ‖Λ i f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := (hΛ.2 f).2

/-- Membership of `fun i ↦ Λ i f` in the fiberwise `ℓ²`-sum `lp K 2`. -/
theorem IsGBesselWithBound.memℓp (hΛ : IsGBesselWithBound Λ B) (f : H) :
    Memℓp (fun i ↦ Λ i f) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  exact memℓp_gen (by simpa [h2, Real.rpow_two] using hΛ.summable f)

/-- Monotonicity of the g-Bessel bound `B`. -/
theorem IsGBesselWithBound.mono (hΛ : IsGBesselWithBound Λ B) (hBB' : B ≤ B') :
    IsGBesselWithBound Λ B' :=
  ⟨hΛ.nonneg.trans hBB', fun f ↦
    ⟨hΛ.summable f, (hΛ.tsum_le f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

/-- Fiberwise squared-norm bound `‖Λ i f‖ ^ 2 ≤ B * ‖f‖ ^ 2` for a `B`-g-Bessel family. -/
theorem IsGBesselWithBound.norm_apply_sq_le (hΛ : IsGBesselWithBound Λ B) (i : ι) (f : H) :
    ‖Λ i f‖ ^ 2 ≤ B * ‖f‖ ^ 2 :=
  ((hΛ.summable f).le_tsum i (fun _ _ ↦ sq_nonneg _)).trans (hΛ.tsum_le f)

/-- Uniform operator-norm bound `‖Λ i‖ ≤ √B` for every fiber of a `B`-g-Bessel family. -/
theorem IsGBesselWithBound.opNorm_le (hΛ : IsGBesselWithBound Λ B) (i : ι) :
    ‖Λ i‖ ≤ Real.sqrt B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B) fun f ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (Λ i f)),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg f))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt hΛ.nonneg]
  exact hΛ.norm_apply_sq_le i f

/-- A fiberwise operator family `Λ : ∀ i : ι, H →L[𝕜] K i` is a g-Bessel family if it admits some
g-Bessel bound `B`. -/
def IsGBessel (Λ : ∀ i : ι, H →L[𝕜] K i) : Prop := ∃ B, IsGBesselWithBound Λ B

/-- Definitional equation for `InnerProductSpace.IsGBessel`. -/
theorem isGBessel_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    IsGBessel Λ = ∃ B, IsGBesselWithBound Λ B := by rfl

/-- Characterization of `InnerProductSpace.IsGBessel`. -/
@[simp, grind =] theorem isGBessel_iff : IsGBessel Λ ↔ ∃ B, IsGBesselWithBound Λ B := by rfl

/-- Any `B`-g-Bessel family is a g-Bessel family. -/
theorem IsGBesselWithBound.isGBessel (hΛ : IsGBesselWithBound Λ B) : IsGBessel Λ := ⟨B, hΛ⟩

/-- Summability of `i ↦ ‖Λ i f‖ ^ 2` for any g-Bessel family. -/
theorem IsGBessel.summable (hΛ : IsGBessel Λ) (f : H) : Summable (fun i ↦ ‖Λ i f‖ ^ 2) :=
  let ⟨_, hB⟩ := hΛ; hB.summable f

/-- A fiberwise operator family `Λ : ∀ i : ι, H →L[𝕜] K i` is an `(A, B)`-g-frame if `0 < A ≤ B`
and, for every `f : H`, `i ↦ ‖Λ i f‖ ^ 2` is summable with sum in `[A * ‖f‖ ^ 2, B * ‖f‖ ^ 2]`. -/
def IsGFrameWithBounds (Λ : ∀ i : ι, H →L[𝕜] K i) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ f : H, Summable (fun i ↦ ‖Λ i f‖ ^ 2) ∧
    A * ‖f‖ ^ 2 ≤ (∑' i, ‖Λ i f‖ ^ 2) ∧ (∑' i, ‖Λ i f‖ ^ 2) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `InnerProductSpace.IsGFrameWithBounds`. -/
theorem isGFrameWithBounds_def (Λ : ∀ i : ι, H →L[𝕜] K i) (A B : ℝ) :
    IsGFrameWithBounds Λ A B = (0 < A ∧ A ≤ B ∧ ∀ f : H, Summable (fun i ↦ ‖Λ i f‖ ^ 2) ∧
      A * ‖f‖ ^ 2 ≤ (∑' i, ‖Λ i f‖ ^ 2) ∧ (∑' i, ‖Λ i f‖ ^ 2) ≤ B * ‖f‖ ^ 2) := by rfl

/-- Characterization of `InnerProductSpace.IsGFrameWithBounds`. -/
@[simp, grind =] theorem isGFrameWithBounds_iff :
    IsGFrameWithBounds Λ A B ↔ 0 < A ∧ A ≤ B ∧ ∀ f : H, Summable (fun i ↦ ‖Λ i f‖ ^ 2) ∧
      A * ‖f‖ ^ 2 ≤ (∑' i, ‖Λ i f‖ ^ 2) ∧ (∑' i, ‖Λ i f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by rfl

/-- Positivity of the lower g-frame bound `A`. -/
theorem IsGFrameWithBounds.lower_pos (hΛ : IsGFrameWithBounds Λ A B) : 0 < A := hΛ.1

/-- Ordering `A ≤ B` between the lower and upper g-frame bounds. -/
theorem IsGFrameWithBounds.le (hΛ : IsGFrameWithBounds Λ A B) : A ≤ B := hΛ.2.1

/-- Positivity of the upper g-frame bound `B`. -/
theorem IsGFrameWithBounds.upper_pos (hΛ : IsGFrameWithBounds Λ A B) : 0 < B :=
  hΛ.1.trans_le hΛ.2.1

/-- Summability of `i ↦ ‖Λ i f‖ ^ 2` for an `(A, B)`-g-frame. -/
theorem IsGFrameWithBounds.summable (hΛ : IsGFrameWithBounds Λ A B) (f : H) :
    Summable (fun i ↦ ‖Λ i f‖ ^ 2) := (hΛ.2.2 f).1

/-- Lower g-frame inequality `A * ‖f‖ ^ 2 ≤ ∑' i, ‖Λ i f‖ ^ 2`. -/
theorem IsGFrameWithBounds.lower_le (hΛ : IsGFrameWithBounds Λ A B) (f : H) :
    A * ‖f‖ ^ 2 ≤ ∑' i, ‖Λ i f‖ ^ 2 := (hΛ.2.2 f).2.1

/-- Upper g-frame inequality `(∑' i, ‖Λ i f‖ ^ 2) ≤ B * ‖f‖ ^ 2`. -/
theorem IsGFrameWithBounds.le_upper (hΛ : IsGFrameWithBounds Λ A B) (f : H) :
    (∑' i, ‖Λ i f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := (hΛ.2.2 f).2.2

/-- Every `(A, B)`-g-frame is a `B`-g-Bessel family. -/
theorem IsGFrameWithBounds.isGBesselWithBound (hΛ : IsGFrameWithBounds Λ A B) :
    IsGBesselWithBound Λ B := ⟨hΛ.upper_pos.le, fun f ↦ ⟨hΛ.summable f, hΛ.le_upper f⟩⟩

/-- Every `(A, B)`-g-frame is a g-Bessel family. -/
theorem IsGFrameWithBounds.isGBessel (hΛ : IsGFrameWithBounds Λ A B) : IsGBessel Λ :=
  hΛ.isGBesselWithBound.isGBessel

/-- Widening the bounds of an `(A, B)`-g-frame to `0 < A' ≤ A` and `B ≤ B'`. -/
theorem IsGFrameWithBounds.mono (hΛ : IsGFrameWithBounds Λ A B) (hA' : 0 < A') (hAA' : A' ≤ A)
    (hBB' : B ≤ B') : IsGFrameWithBounds Λ A' B' :=
  ⟨hA', hAA'.trans (hΛ.le.trans hBB'), fun f ↦
    ⟨hΛ.summable f,
      (mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖f‖)).trans (hΛ.lower_le f),
      (hΛ.le_upper f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

/-- A fiberwise operator family `Λ : ∀ i : ι, H →L[𝕜] K i` is a g-frame if it admits positive
lower and upper g-frame bounds `0 < A ≤ B`. -/
def IsGFrame (Λ : ∀ i : ι, H →L[𝕜] K i) : Prop := ∃ A B, IsGFrameWithBounds Λ A B

/-- Definitional equation for `InnerProductSpace.IsGFrame`. -/
theorem isGFrame_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    IsGFrame Λ = ∃ A B, IsGFrameWithBounds Λ A B := by rfl

/-- Characterization of `InnerProductSpace.IsGFrame`. -/
@[simp, grind =] theorem isGFrame_iff : IsGFrame Λ ↔ ∃ A B, IsGFrameWithBounds Λ A B := by rfl

/-- Any `(A, B)`-g-frame is a g-frame. -/
theorem IsGFrameWithBounds.isGFrame (hΛ : IsGFrameWithBounds Λ A B) : IsGFrame Λ := ⟨A, B, hΛ⟩

/-- Every g-frame is a g-Bessel family. -/
theorem IsGFrame.isGBessel (hΛ : IsGFrame Λ) : IsGBessel Λ := let ⟨_, _, hAB⟩ := hΛ; hAB.isGBessel

/-- An `A`-tight g-frame is an `(A, A)`-g-frame. -/
def IsTightGFrameWithBound (Λ : ∀ i : ι, H →L[𝕜] K i) (A : ℝ) : Prop := IsGFrameWithBounds Λ A A

/-- Definitional equation for `InnerProductSpace.IsTightGFrameWithBound`. -/
theorem isTightGFrameWithBound_def (Λ : ∀ i : ι, H →L[𝕜] K i) (A : ℝ) :
    IsTightGFrameWithBound Λ A = IsGFrameWithBounds Λ A A := by rfl

/-- Characterization of `InnerProductSpace.IsTightGFrameWithBound`. -/
@[simp, grind =] theorem isTightGFrameWithBound_iff :
    IsTightGFrameWithBound Λ A ↔ IsGFrameWithBounds Λ A A := by rfl

/-- Exact energy identity `(∑' i, ‖Λ i f‖ ^ 2) = A * ‖f‖ ^ 2` for an `A`-tight g-frame. -/
theorem IsTightGFrameWithBound.tsum_eq (hΛ : IsTightGFrameWithBound Λ A) (f : H) :
    (∑' i, ‖Λ i f‖ ^ 2) = A * ‖f‖ ^ 2 := le_antisymm (hΛ.le_upper f) (hΛ.lower_le f)

/-- Every `A`-tight g-frame is a g-frame. -/
theorem IsTightGFrameWithBound.isGFrame (hΛ : IsTightGFrameWithBound Λ A) : IsGFrame Λ :=
  IsGFrameWithBounds.isGFrame hΛ

/-- A fiberwise operator family `Λ` is a tight g-frame if it is an `A`-tight g-frame for some
`A > 0`. -/
def IsTightGFrame (Λ : ∀ i : ι, H →L[𝕜] K i) : Prop := ∃ A, IsTightGFrameWithBound Λ A

/-- Definitional equation for `InnerProductSpace.IsTightGFrame`. -/
theorem isTightGFrame_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    IsTightGFrame Λ = ∃ A, IsTightGFrameWithBound Λ A := by rfl

/-- Characterization of `InnerProductSpace.IsTightGFrame`. -/
@[simp, grind =] theorem isTightGFrame_iff : IsTightGFrame Λ ↔ ∃ A, IsTightGFrameWithBound Λ A := by
  rfl

/-- Every `A`-tight g-frame is a tight g-frame. -/
theorem IsTightGFrameWithBound.isTightGFrame (hΛ : IsTightGFrameWithBound Λ A) : IsTightGFrame Λ :=
  ⟨A, hΛ⟩

/-- Every tight g-frame is a g-frame. -/
theorem IsTightGFrame.isGFrame (hΛ : IsTightGFrame Λ) : IsGFrame Λ :=
  let ⟨_, hA⟩ := hΛ; hA.isGFrame

/-- A Parseval g-frame is a `(1, 1)`-g-frame. -/
def IsParsevalGFrame (Λ : ∀ i : ι, H →L[𝕜] K i) : Prop := IsGFrameWithBounds Λ 1 1

/-- Definitional equation for `InnerProductSpace.IsParsevalGFrame`. -/
theorem isParsevalGFrame_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    IsParsevalGFrame Λ = IsGFrameWithBounds Λ 1 1 := by rfl

/-- Characterization of `InnerProductSpace.IsParsevalGFrame`. -/
@[simp, grind =] theorem isParsevalGFrame_iff :
    IsParsevalGFrame Λ ↔ IsGFrameWithBounds Λ 1 1 := by rfl

/-- Parseval energy identity `(∑' i, ‖Λ i f‖ ^ 2) = ‖f‖ ^ 2` for a Parseval g-frame. -/
theorem IsParsevalGFrame.tsum_eq (hΛ : IsParsevalGFrame Λ) (f : H) :
    (∑' i, ‖Λ i f‖ ^ 2) = ‖f‖ ^ 2 := by simpa using IsTightGFrameWithBound.tsum_eq hΛ f

/-- Every Parseval g-frame is a `1`-tight g-frame. -/
theorem IsParsevalGFrame.isTightGFrameWithBound (hΛ : IsParsevalGFrame Λ) :
    IsTightGFrameWithBound Λ 1 := hΛ

/-- Every Parseval g-frame is a tight g-frame. -/
theorem IsParsevalGFrame.isTightGFrame (hΛ : IsParsevalGFrame Λ) : IsTightGFrame Λ := ⟨1, hΛ⟩

/-- Every Parseval g-frame is a g-frame. -/
theorem IsParsevalGFrame.isGFrame (hΛ : IsParsevalGFrame Λ) : IsGFrame Λ :=
  IsGFrameWithBounds.isGFrame hΛ

/-- A fiberwise operator family `Λ : ∀ i : ι, H →L[𝕜] K i` is g-complete if the joint kernel
`{f : H | ∀ i, Λ i f = 0}` is trivial. -/
def IsGComplete (Λ : ∀ i : ι, H →L[𝕜] K i) : Prop := ∀ f : H, (∀ i, Λ i f = 0) → f = 0

/-- Definitional equation for `InnerProductSpace.IsGComplete`. -/
theorem isGComplete_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    IsGComplete Λ = ∀ f : H, (∀ i, Λ i f = 0) → f = 0 := by rfl

/-- Characterization of `InnerProductSpace.IsGComplete`. -/
@[simp, grind =] theorem isGComplete_iff :
    IsGComplete Λ ↔ ∀ f : H, (∀ i, Λ i f = 0) → f = 0 := by rfl

/-- A family `Λ` is g-complete if and only if its joint kernel equals `{0}`. -/
theorem isGComplete_iff_setOf_eq_singleton :
    IsGComplete Λ ↔ {f : H | ∀ i, Λ i f = 0} = {0} := by
  simp only [isGComplete_iff, Set.ext_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h f ↦ ⟨h f, fun hf i ↦ by simp [hf]⟩, fun h f hf ↦ (h f).mp hf⟩

/-- Every `(A, B)`-g-frame is g-complete. -/
theorem IsGFrameWithBounds.isGComplete (hΛ : IsGFrameWithBounds Λ A B) : IsGComplete Λ := by
  intro f hf
  have hle := hΛ.lower_le f
  simp only [hf, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero] at hle
  exact norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hΛ.lower_pos) (sq_nonneg _)))

/-- Every g-frame is g-complete. -/
theorem IsGFrame.isGComplete (hΛ : IsGFrame Λ) : IsGComplete Λ :=
  let ⟨_, _, hAB⟩ := hΛ; hAB.isGComplete

end BasicDefs

/-! ### Adjoint-based g-Riesz, g-orthonormal, and g-biorthonormal predicates -/

section AdjointDefs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]
variable {Λ Θ : ∀ i : ι, H →L[𝕜] K i} {A B : ℝ}

/-- A fiberwise operator family `Λ : ∀ i : ι, H →L[𝕜] K i` between Hilbert spaces is g-finitely
linearly independent if every finite sum `∑ i ∈ s, (Λ i).adjoint (g i) = 0` forces `g i = 0` for
all `i ∈ s`. -/
def IsGFinitelyLinearIndependent (Λ : ∀ i : ι, H →L[𝕜] K i) : Prop :=
  ∀ (s : Finset ι) (g : ∀ i, K i), (∑ i ∈ s, (Λ i).adjoint (g i)) = 0 → ∀ i ∈ s, g i = 0

/-- Definitional equation for `InnerProductSpace.IsGFinitelyLinearIndependent`. -/
theorem isGFinitelyLinearIndependent_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    IsGFinitelyLinearIndependent Λ =
      ∀ (s : Finset ι) (g : ∀ i, K i), (∑ i ∈ s, (Λ i).adjoint (g i)) = 0 → ∀ i ∈ s, g i = 0 := by
  rfl

/-- Characterization of `InnerProductSpace.IsGFinitelyLinearIndependent`. -/
@[simp, grind =] theorem isGFinitelyLinearIndependent_iff :
    IsGFinitelyLinearIndependent Λ ↔
      ∀ (s : Finset ι) (g : ∀ i, K i), (∑ i ∈ s, (Λ i).adjoint (g i)) = 0 → ∀ i ∈ s, g i = 0 := by
  rfl

/-- A fiberwise operator family `Λ : ∀ i : ι, H →L[𝕜] K i` between Hilbert spaces is an
`(A, B)`-g-Riesz sequence if `0 < A ≤ B` and every finite adjoint synthesis sum satisfies
`A * ∑ i ∈ s, ‖g i‖ ^ 2 ≤ ‖∑ i ∈ s, (Λ i).adjoint (g i)‖ ^ 2 ≤ B * ∑ i ∈ s, ‖g i‖ ^ 2`. -/
def IsGRieszSequenceWithBounds (Λ : ∀ i : ι, H →L[𝕜] K i) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ (s : Finset ι) (g : ∀ i, K i),
    A * (∑ i ∈ s, ‖g i‖ ^ 2) ≤ ‖∑ i ∈ s, (Λ i).adjoint (g i)‖ ^ 2 ∧
      ‖∑ i ∈ s, (Λ i).adjoint (g i)‖ ^ 2 ≤ B * (∑ i ∈ s, ‖g i‖ ^ 2)

/-- Definitional equation for `InnerProductSpace.IsGRieszSequenceWithBounds`. -/
theorem isGRieszSequenceWithBounds_def (Λ : ∀ i : ι, H →L[𝕜] K i) (A B : ℝ) :
    IsGRieszSequenceWithBounds Λ A B = (0 < A ∧ A ≤ B ∧ ∀ (s : Finset ι) (g : ∀ i, K i),
      A * (∑ i ∈ s, ‖g i‖ ^ 2) ≤ ‖∑ i ∈ s, (Λ i).adjoint (g i)‖ ^ 2 ∧
        ‖∑ i ∈ s, (Λ i).adjoint (g i)‖ ^ 2 ≤ B * (∑ i ∈ s, ‖g i‖ ^ 2)) := by rfl

/-- Characterization of `InnerProductSpace.IsGRieszSequenceWithBounds`. -/
@[simp, grind =] theorem isGRieszSequenceWithBounds_iff :
    IsGRieszSequenceWithBounds Λ A B ↔ 0 < A ∧ A ≤ B ∧ ∀ (s : Finset ι) (g : ∀ i, K i),
      A * (∑ i ∈ s, ‖g i‖ ^ 2) ≤ ‖∑ i ∈ s, (Λ i).adjoint (g i)‖ ^ 2 ∧
        ‖∑ i ∈ s, (Λ i).adjoint (g i)‖ ^ 2 ≤ B * (∑ i ∈ s, ‖g i‖ ^ 2) := by rfl

/-- Positivity of the lower g-Riesz sequence bound `A`. -/
theorem IsGRieszSequenceWithBounds.lower_pos (hΛ : IsGRieszSequenceWithBounds Λ A B) : 0 < A := hΛ.1

/-- Ordering `A ≤ B` between the lower and upper g-Riesz sequence bounds. -/
theorem IsGRieszSequenceWithBounds.le (hΛ : IsGRieszSequenceWithBounds Λ A B) : A ≤ B := hΛ.2.1

/-- Positivity of the upper g-Riesz sequence bound `B`. -/
theorem IsGRieszSequenceWithBounds.upper_pos (hΛ : IsGRieszSequenceWithBounds Λ A B) : 0 < B :=
  hΛ.1.trans_le hΛ.2.1

/-- Lower finite adjoint synthesis bound for an `(A, B)`-g-Riesz sequence. -/
theorem IsGRieszSequenceWithBounds.lower_le (hΛ : IsGRieszSequenceWithBounds Λ A B) (s : Finset ι)
    (g : ∀ i, K i) : A * (∑ i ∈ s, ‖g i‖ ^ 2) ≤ ‖∑ i ∈ s, (Λ i).adjoint (g i)‖ ^ 2 := (hΛ.2.2 s g).1

/-- Upper finite adjoint synthesis bound for an `(A, B)`-g-Riesz sequence. -/
theorem IsGRieszSequenceWithBounds.le_upper (hΛ : IsGRieszSequenceWithBounds Λ A B) (s : Finset ι)
    (g : ∀ i, K i) : ‖∑ i ∈ s, (Λ i).adjoint (g i)‖ ^ 2 ≤ B * (∑ i ∈ s, ‖g i‖ ^ 2) := (hΛ.2.2 s g).2

/-- A fiberwise operator family `Λ` is a g-Riesz sequence if it admits g-Riesz sequence bounds
`0 < A ≤ B`. -/
def IsGRieszSequence (Λ : ∀ i : ι, H →L[𝕜] K i) : Prop := ∃ A B, IsGRieszSequenceWithBounds Λ A B

/-- Definitional equation for `InnerProductSpace.IsGRieszSequence`. -/
theorem isGRieszSequence_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    IsGRieszSequence Λ = ∃ A B, IsGRieszSequenceWithBounds Λ A B := by rfl

/-- Characterization of `InnerProductSpace.IsGRieszSequence`. -/
@[simp, grind =] theorem isGRieszSequence_iff :
    IsGRieszSequence Λ ↔ ∃ A B, IsGRieszSequenceWithBounds Λ A B := by rfl

/-- Every `(A, B)`-g-Riesz sequence is a g-Riesz sequence. -/
theorem IsGRieszSequenceWithBounds.isGRieszSequence (hΛ : IsGRieszSequenceWithBounds Λ A B) :
    IsGRieszSequence Λ := ⟨A, B, hΛ⟩

/-- Every `(A, B)`-g-Riesz sequence is g-finitely linearly independent. -/
theorem IsGRieszSequenceWithBounds.isGFinitelyLinearIndependent
    (hΛ : IsGRieszSequenceWithBounds Λ A B) : IsGFinitelyLinearIndependent Λ := by
  intro s g hsum i hi
  have hle := hΛ.lower_le s g
  rw [hsum, norm_zero, zero_pow two_ne_zero] at hle
  have hsum_zero : ∑ j ∈ s, ‖g j‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hΛ.lower_pos)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hgi : ‖g i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hgi)

/-- Every `(A, B)`-g-Riesz sequence is a `B`-g-Bessel family, proved via Cauchy–Schwarz on finite
adjoint synthesis sums. -/
theorem IsGRieszSequenceWithBounds.isGBesselWithBound (hΛ : IsGRieszSequenceWithBounds Λ A B) :
    IsGBesselWithBound Λ B := by
  refine ⟨hΛ.upper_pos.le, fun f ↦ ?_⟩
  have hbound : ∀ s : Finset ι, ∑ i ∈ s, ‖Λ i f‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
    intro s
    set S : ℝ := ∑ i ∈ s, ‖Λ i f‖ ^ 2
    set w : H := ∑ i ∈ s, (Λ i).adjoint (Λ i f)
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS_eq : S = RCLike.re ⟪w, f⟫_𝕜 := by
      simp only [S, w, sum_inner, map_sum, ContinuousLinearMap.adjoint_inner_left,
        inner_self_eq_norm_sq]
    have hCS : S ≤ ‖w‖ * ‖f‖ :=
      hS_eq ▸ (RCLike.re_le_norm ⟪w, f⟫_𝕜).trans (norm_inner_le_norm w f)
    have hsq : S ^ 2 ≤ ‖w‖ ^ 2 * ‖f‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS_nonneg hCS 2
    have hw : ‖w‖ ^ 2 ≤ B * S := hΛ.le_upper s (fun i ↦ Λ i f)
    have hSsq : S * S ≤ S * (B * ‖f‖ ^ 2) := by
      calc S * S = S ^ 2 := (sq S).symm
        _ ≤ ‖w‖ ^ 2 * ‖f‖ ^ 2 := hsq
        _ ≤ (B * S) * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖f‖)
        _ = S * (B * ‖f‖ ^ 2) := by ring
    by_cases hS0 : S = 0
    · rw [hS0]; exact mul_nonneg hΛ.upper_pos.le (sq_nonneg ‖f‖)
    · exact le_of_mul_le_mul_left hSsq (lt_of_le_of_ne hS_nonneg (Ne.symm hS0))
  have hsum : Summable (fun i ↦ ‖Λ i f‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩

/-- Every `(A, B)`-g-Riesz sequence is a g-Bessel family. -/
theorem IsGRieszSequenceWithBounds.isGBessel (hΛ : IsGRieszSequenceWithBounds Λ A B) :
    IsGBessel Λ := hΛ.isGBesselWithBound.isGBessel

/-- Every g-Riesz sequence is a g-Bessel family. -/
theorem IsGRieszSequence.isGBessel (hΛ : IsGRieszSequence Λ) : IsGBessel Λ :=
  let ⟨_, _, hAB⟩ := hΛ; hAB.isGBessel

/-- Every g-Riesz sequence is g-finitely linearly independent. -/
theorem IsGRieszSequence.isGFinitelyLinearIndependent (hΛ : IsGRieszSequence Λ) :
    IsGFinitelyLinearIndependent Λ := let ⟨_, _, hAB⟩ := hΛ; hAB.isGFinitelyLinearIndependent

/-- An `(A, B)`-g-Riesz basis is a g-complete `(A, B)`-g-Riesz sequence. -/
def IsGRieszBasisWithBounds (Λ : ∀ i : ι, H →L[𝕜] K i) (A B : ℝ) : Prop :=
  IsGComplete Λ ∧ IsGRieszSequenceWithBounds Λ A B

/-- Definitional equation for `InnerProductSpace.IsGRieszBasisWithBounds`. -/
theorem isGRieszBasisWithBounds_def (Λ : ∀ i : ι, H →L[𝕜] K i) (A B : ℝ) :
    IsGRieszBasisWithBounds Λ A B = (IsGComplete Λ ∧ IsGRieszSequenceWithBounds Λ A B) := by rfl

/-- Characterization of `InnerProductSpace.IsGRieszBasisWithBounds`. -/
@[simp, grind =] theorem isGRieszBasisWithBounds_iff :
    IsGRieszBasisWithBounds Λ A B ↔ IsGComplete Λ ∧ IsGRieszSequenceWithBounds Λ A B := by rfl

/-- A g-Riesz basis is a g-complete g-Riesz sequence. -/
def IsGRieszBasis (Λ : ∀ i : ι, H →L[𝕜] K i) : Prop := IsGComplete Λ ∧ IsGRieszSequence Λ

/-- Definitional equation for `InnerProductSpace.IsGRieszBasis`. -/
theorem isGRieszBasis_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    IsGRieszBasis Λ = (IsGComplete Λ ∧ IsGRieszSequence Λ) := by rfl

/-- Characterization of `InnerProductSpace.IsGRieszBasis`. -/
@[simp, grind =] theorem isGRieszBasis_iff :
    IsGRieszBasis Λ ↔ IsGComplete Λ ∧ IsGRieszSequence Λ := by rfl

/-- Characterization of `IsGRieszBasis` by existence of g-Riesz basis bounds `A, B`. -/
theorem isGRieszBasis_iff_exists_bounds :
    IsGRieszBasis Λ ↔ ∃ A B, IsGRieszBasisWithBounds Λ A B := by
  simp only [isGRieszBasis_iff, isGRieszSequence_iff, isGRieszBasisWithBounds_iff]
  exact ⟨fun ⟨hc, A, B, hr⟩ ↦ ⟨A, B, hc, hr⟩, fun ⟨A, B, hc, hr⟩ ↦ ⟨hc, A, B, hr⟩⟩

/-- Every `(A, B)`-g-Riesz basis is g-complete. -/
theorem IsGRieszBasisWithBounds.isGComplete (hΛ : IsGRieszBasisWithBounds Λ A B) :
    IsGComplete Λ := hΛ.1

/-- Every `(A, B)`-g-Riesz basis is an `(A, B)`-g-Riesz sequence. -/
theorem IsGRieszBasisWithBounds.isGRieszSequenceWithBounds (hΛ : IsGRieszBasisWithBounds Λ A B) :
    IsGRieszSequenceWithBounds Λ A B := hΛ.2

/-- Every `(A, B)`-g-Riesz basis is a g-Riesz basis. -/
theorem IsGRieszBasisWithBounds.isGRieszBasis (hΛ : IsGRieszBasisWithBounds Λ A B) :
    IsGRieszBasis Λ := ⟨hΛ.1, hΛ.2.isGRieszSequence⟩

/-- Every g-Riesz basis is g-complete. -/
theorem IsGRieszBasis.isGComplete (hΛ : IsGRieszBasis Λ) : IsGComplete Λ := hΛ.1

/-- Every g-Riesz basis is a g-Riesz sequence. -/
theorem IsGRieszBasis.isGRieszSequence (hΛ : IsGRieszBasis Λ) : IsGRieszSequence Λ := hΛ.2

/-- A fiberwise operator family `Λ : ∀ i : ι, H →L[𝕜] K i` between Hilbert spaces is a
g-orthonormal basis if the adjoints `(Λ i).adjoint` are pairwise orthogonal isometric embeddings
and Parseval's identity `HasSum (fun i ↦ ‖Λ i f‖ ^ 2) (‖f‖ ^ 2)` holds for every `f : H`. -/
def IsGOrthonormalBasis (Λ : ∀ i : ι, H →L[𝕜] K i) : Prop :=
  (∀ (i : ι) (x y : K i), ⟪(Λ i).adjoint x, (Λ i).adjoint y⟫_𝕜 = ⟪x, y⟫_𝕜) ∧
    (∀ (i j : ι), i ≠ j → ∀ (x : K i) (y : K j), ⟪(Λ i).adjoint x, (Λ j).adjoint y⟫_𝕜 = 0) ∧
    ∀ f : H, HasSum (fun i ↦ ‖Λ i f‖ ^ 2) (‖f‖ ^ 2)

/-- Definitional equation for `InnerProductSpace.IsGOrthonormalBasis`. -/
theorem isGOrthonormalBasis_def (Λ : ∀ i : ι, H →L[𝕜] K i) : IsGOrthonormalBasis Λ =
    ((∀ (i : ι) (x y : K i), ⟪(Λ i).adjoint x, (Λ i).adjoint y⟫_𝕜 = ⟪x, y⟫_𝕜) ∧
      (∀ (i j : ι), i ≠ j → ∀ (x : K i) (y : K j), ⟪(Λ i).adjoint x, (Λ j).adjoint y⟫_𝕜 = 0) ∧
      ∀ f : H, HasSum (fun i ↦ ‖Λ i f‖ ^ 2) (‖f‖ ^ 2)) := by rfl

/-- Characterization of `InnerProductSpace.IsGOrthonormalBasis`. -/
@[simp, grind =] theorem isGOrthonormalBasis_iff : IsGOrthonormalBasis Λ ↔
    (∀ (i : ι) (x y : K i), ⟪(Λ i).adjoint x, (Λ i).adjoint y⟫_𝕜 = ⟪x, y⟫_𝕜) ∧
      (∀ (i j : ι), i ≠ j → ∀ (x : K i) (y : K j), ⟪(Λ i).adjoint x, (Λ j).adjoint y⟫_𝕜 = 0) ∧
      ∀ f : H, HasSum (fun i ↦ ‖Λ i f‖ ^ 2) (‖f‖ ^ 2) := by rfl

/-- Kronecker-delta characterization of `IsGOrthonormalBasis` for a constant target Hilbert space
`K₀`. -/
theorem isGOrthonormalBasis_iff_const_ite {K₀ : Type*} [NormedAddCommGroup K₀]
    [InnerProductSpace 𝕜 K₀] [CompleteSpace K₀] [DecidableEq ι] {Λ₀ : ι → (H →L[𝕜] K₀)} :
    IsGOrthonormalBasis Λ₀ ↔
      (∀ (i j : ι) (x y : K₀),
        ⟪(Λ₀ i).adjoint x, (Λ₀ j).adjoint y⟫_𝕜 = if i = j then ⟪x, y⟫_𝕜 else 0) ∧
      ∀ f : H, HasSum (fun i ↦ ‖Λ₀ i f‖ ^ 2) (‖f‖ ^ 2) := by
  refine ⟨fun ⟨hsame, hne, hparseval⟩ ↦ ⟨fun i j x y ↦ ?_, hparseval⟩,
    fun ⟨horth, hparseval⟩ ↦ ⟨fun i x y ↦ by simpa using horth i i x y,
      fun i j hij x y ↦ by simpa [hij] using horth i j x y, hparseval⟩⟩
  split_ifs with hij
  · subst hij; exact hsame i x y
  · exact hne i j hij x y

/-- Every g-orthonormal basis is a Parseval g-frame. -/
theorem IsGOrthonormalBasis.isParsevalGFrame (hΛ : IsGOrthonormalBasis Λ) : IsParsevalGFrame Λ := by
  refine ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩
  have hsum := hΛ.2.2 f
  exact ⟨hsum.summable, by simp [hsum.tsum_eq], by simp [hsum.tsum_eq]⟩

/-- Every g-orthonormal basis is a g-frame. -/
theorem IsGOrthonormalBasis.isGFrame (hΛ : IsGOrthonormalBasis Λ) : IsGFrame Λ :=
  hΛ.isParsevalGFrame.isGFrame

/-- Every g-orthonormal basis is g-complete. -/
theorem IsGOrthonormalBasis.isGComplete (hΛ : IsGOrthonormalBasis Λ) : IsGComplete Λ :=
  hΛ.isGFrame.isGComplete

/-- Every g-orthonormal basis is a `(1, 1)`-g-Riesz sequence. -/
theorem IsGOrthonormalBasis.isGRieszSequenceWithBounds (hΛ : IsGOrthonormalBasis Λ) :
    IsGRieszSequenceWithBounds Λ 1 1 := by
  refine ⟨zero_lt_one, le_rfl, fun s g ↦ ?_⟩
  have hpyth : ‖∑ i ∈ s, (Λ i).adjoint (g i)‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
    simp_rw [inner_sum]
    have hdiag : ∀ i ∈ s,
        ∑ j ∈ s, ⟪(Λ i).adjoint (g i), (Λ j).adjoint (g j)⟫_𝕜 = ⟪g i, g i⟫_𝕜 := by
      intro i hi
      rw [Finset.sum_eq_single i]
      · exact hΛ.1 i (g i) (g i)
      · intro j _ hji; exact hΛ.2.1 i j hji.symm (g i) (g j)
      · intro hni; exact (hni hi).elim
    rw [Finset.sum_congr rfl hdiag, map_sum]
    simp_rw [inner_self_eq_norm_sq]
  simp [hpyth]

/-- Every g-orthonormal basis is a `(1, 1)`-g-Riesz basis. -/
theorem IsGOrthonormalBasis.isGRieszBasisWithBounds (hΛ : IsGOrthonormalBasis Λ) :
    IsGRieszBasisWithBounds Λ 1 1 := ⟨hΛ.isGComplete, hΛ.isGRieszSequenceWithBounds⟩

/-- Every g-orthonormal basis is a g-Riesz basis. -/
theorem IsGOrthonormalBasis.isGRieszBasis (hΛ : IsGOrthonormalBasis Λ) : IsGRieszBasis Λ :=
  hΛ.isGRieszBasisWithBounds.isGRieszBasis

/-- If `Λ` is a g-orthonormal basis and some fiber `K i₀` is nontrivial, then `H` is nontrivial. -/
theorem nontrivial_of_isGOrthonormalBasis (hΛ : IsGOrthonormalBasis Λ) (i₀ : ι)
    [Nontrivial (K i₀)] : Nontrivial H := by
  obtain ⟨x, hx⟩ := exists_ne (0 : K i₀)
  refine ⟨⟨(Λ i₀).adjoint x, 0, fun h0 ↦ hx ?_⟩⟩
  have hnorm : ‖x‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← hΛ.1 i₀ x x, h0, inner_zero_left, map_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- Two fiberwise operator families `Λ, Θ : ∀ i : ι, H →L[𝕜] K i` between Hilbert spaces are
g-biorthonormal if `⟪(Λ i).adjoint x, (Θ j).adjoint y⟫_𝕜` equals `⟪x, y⟫_𝕜` for `i = j` and `0`
for `i ≠ j`. -/
def IsGBiorthonormal (Λ Θ : ∀ i : ι, H →L[𝕜] K i) : Prop :=
  (∀ (i : ι) (x y : K i), ⟪(Λ i).adjoint x, (Θ i).adjoint y⟫_𝕜 = ⟪x, y⟫_𝕜) ∧
    ∀ (i j : ι), i ≠ j → ∀ (x : K i) (y : K j), ⟪(Λ i).adjoint x, (Θ j).adjoint y⟫_𝕜 = 0

/-- Definitional equation for `InnerProductSpace.IsGBiorthonormal`. -/
theorem isGBiorthonormal_def (Λ Θ : ∀ i : ι, H →L[𝕜] K i) : IsGBiorthonormal Λ Θ =
    ((∀ (i : ι) (x y : K i), ⟪(Λ i).adjoint x, (Θ i).adjoint y⟫_𝕜 = ⟪x, y⟫_𝕜) ∧
      ∀ (i j : ι), i ≠ j → ∀ (x : K i) (y : K j), ⟪(Λ i).adjoint x, (Θ j).adjoint y⟫_𝕜 = 0) := by
  rfl

/-- Characterization of `InnerProductSpace.IsGBiorthonormal`. -/
@[simp, grind =] theorem isGBiorthonormal_iff : IsGBiorthonormal Λ Θ ↔
    (∀ (i : ι) (x y : K i), ⟪(Λ i).adjoint x, (Θ i).adjoint y⟫_𝕜 = ⟪x, y⟫_𝕜) ∧
      ∀ (i j : ι), i ≠ j → ∀ (x : K i) (y : K j), ⟪(Λ i).adjoint x, (Θ j).adjoint y⟫_𝕜 = 0 := by
  rfl

/-- Symmetry of g-biorthonormality. -/
theorem IsGBiorthonormal.symm (h : IsGBiorthonormal Λ Θ) : IsGBiorthonormal Θ Λ := by
  refine ⟨fun i x y ↦ ?_, fun i j hij x y ↦ ?_⟩
  · rw [← inner_conj_symm, h.1 i y x, inner_conj_symm]
  · rw [← inner_conj_symm, h.2 j i hij.symm y x, map_zero]

/-- Kronecker-delta characterization of `IsGBiorthonormal` for a constant target Hilbert space
`K₀`. -/
theorem isGBiorthonormal_iff_const_ite {K₀ : Type*} [NormedAddCommGroup K₀]
    [InnerProductSpace 𝕜 K₀] [CompleteSpace K₀] [DecidableEq ι] {Λ₀ Θ₀ : ι → (H →L[𝕜] K₀)} :
    IsGBiorthonormal Λ₀ Θ₀ ↔
      ∀ (i j : ι) (x y : K₀),
        ⟪(Λ₀ i).adjoint x, (Θ₀ j).adjoint y⟫_𝕜 = if i = j then ⟪x, y⟫_𝕜 else 0 := by
  refine ⟨fun ⟨hsame, hne⟩ i j x y ↦ ?_,
    fun horth ↦ ⟨fun i x y ↦ by simpa using horth i i x y,
      fun i j hij x y ↦ by simpa [hij] using horth i j x y⟩⟩
  split_ifs with hij
  · subst hij; exact hsame i x y
  · exact hne i j hij x y

end AdjointDefs

/-! ### Index reparametrization and singleton transfers -/

section EquivTransfers

variable {𝕜 H ι ι' : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable {Λ : ∀ i : ι, H →L[𝕜] K i} {A B : ℝ}

/-- Invariance of `IsGBesselWithBound` under index reparametrization `σ : ι' ≃ ι`. -/
theorem isGBesselWithBound_comp_equiv_iff (σ : ι' ≃ ι) :
    IsGBesselWithBound (fun j ↦ Λ (σ j)) B ↔ IsGBesselWithBound Λ B := by
  refine and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  have hs := σ.summable_iff (f := fun i ↦ ‖Λ i f‖ ^ 2)
  dsimp only [Function.comp_def] at hs ⊢
  rw [hs, σ.tsum_eq (fun i ↦ ‖Λ i f‖ ^ 2)]

/-- Invariance of `IsGBessel` under index reparametrization `σ : ι' ≃ ι`. -/
theorem isGBessel_comp_equiv_iff (σ : ι' ≃ ι) :
    IsGBessel (fun j ↦ Λ (σ j)) ↔ IsGBessel Λ :=
  exists_congr fun _ ↦ isGBesselWithBound_comp_equiv_iff σ

/-- Invariance of `IsGFrameWithBounds` under index reparametrization `σ : ι' ≃ ι`. -/
theorem isGFrameWithBounds_comp_equiv_iff (σ : ι' ≃ ι) :
    IsGFrameWithBounds (fun j ↦ Λ (σ j)) A B ↔ IsGFrameWithBounds Λ A B := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  have hs := σ.summable_iff (f := fun i ↦ ‖Λ i f‖ ^ 2)
  dsimp only [Function.comp_def] at hs ⊢
  rw [hs, σ.tsum_eq (fun i ↦ ‖Λ i f‖ ^ 2)]

/-- Invariance of `IsGFrame` under index reparametrization `σ : ι' ≃ ι`. -/
theorem isGFrame_comp_equiv_iff (σ : ι' ≃ ι) :
    IsGFrame (fun j ↦ Λ (σ j)) ↔ IsGFrame Λ :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ isGFrameWithBounds_comp_equiv_iff σ

/-- Invariance of `IsGComplete` under index reparametrization `σ : ι' ≃ ι`. -/
theorem isGComplete_comp_equiv_iff (σ : ι' ≃ ι) :
    IsGComplete (fun j ↦ Λ (σ j)) ↔ IsGComplete Λ :=
  forall_congr' fun _ ↦ imp_congr_left
    ⟨fun h i ↦ by obtain ⟨j, rfl⟩ := σ.surjective i; exact h j, fun h j ↦ h (σ j)⟩

end EquivTransfers

section UniqueTransfers

variable {𝕜 H K₀ ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [CompleteSpace H] [NormedAddCommGroup K₀] [InnerProductSpace 𝕜 K₀] [CompleteSpace K₀]
variable [Unique ι]

/-- Over a `Unique` index type, a continuous linear equivalence `e : H ≃L[𝕜] K₀` defines a
g-Riesz basis. -/
theorem isGRieszBasis_const_continuousLinearEquiv (e : H ≃L[𝕜] K₀) :
    IsGRieszBasis (fun _ : ι ↦ (e : H →L[𝕜] K₀)) := by
  refine ⟨fun f hf ↦ e.injective (by simpa using hf default), ?_⟩
  let c₁ : ℝ := max ‖(e.symm : K₀ →L[𝕜] H)‖ 1
  let c₂ : ℝ := max ‖(e : H →L[𝕜] K₀)‖ 1
  have hc₁_ge : 1 ≤ c₁ := le_max_right _ _
  have hc₂_ge : 1 ≤ c₂ := le_max_right _ _
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one hc₁_ge
  have hA_pos : 0 < (c₁ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hc₁_pos)
  have hA_le_B : (c₁ ^ 2)⁻¹ ≤ c₂ ^ 2 :=
    (inv_le_one_of_one_le₀ (by nlinarith)).trans (by nlinarith)
  refine ⟨(c₁ ^ 2)⁻¹, c₂ ^ 2, hA_pos, hA_le_B, fun s g ↦ ?_⟩
  rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
  · simp
  · have hs : s = {default} := by
      ext j
      simp only [Finset.mem_singleton, Subsingleton.elim j default, iff_true]
      rwa [Subsingleton.elim i default] at hi
    rw [hs, Finset.sum_singleton, Finset.sum_singleton]
    set y : K₀ := g default
    have hcomp : (e.symm : K₀ →L[𝕜] H).adjoint ((e : H →L[𝕜] K₀).adjoint y) = y := by
      have h1 : (e : H →L[𝕜] K₀) ∘L (e.symm : K₀ →L[𝕜] H) = ContinuousLinearMap.id 𝕜 K₀ := by
        ext z; simp
      have h2 := congr_arg ContinuousLinearMap.adjoint h1
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at h2
      exact congr_arg (fun T : K₀ →L[𝕜] K₀ ↦ T y) h2
    have hlow_norm : ‖y‖ ≤ c₁ * ‖(e : H →L[𝕜] K₀).adjoint y‖ := by
      calc ‖y‖ = ‖(e.symm : K₀ →L[𝕜] H).adjoint ((e : H →L[𝕜] K₀).adjoint y)‖ := by rw [hcomp]
        _ ≤ ‖(e.symm : K₀ →L[𝕜] H).adjoint‖ * ‖(e : H →L[𝕜] K₀).adjoint y‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = ‖(e.symm : K₀ →L[𝕜] H)‖ * ‖(e : H →L[𝕜] K₀).adjoint y‖ := by
          rw [LinearIsometryEquiv.norm_map]
        _ ≤ c₁ * ‖(e : H →L[𝕜] K₀).adjoint y‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hlow_sq : (c₁ ^ 2)⁻¹ * ‖y‖ ^ 2 ≤ ‖(e : H →L[𝕜] K₀).adjoint y‖ ^ 2 := by
      rw [inv_mul_le_iff₀ (sq_pos_of_pos hc₁_pos), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg y) hlow_norm 2
    have hupp_norm : ‖(e : H →L[𝕜] K₀).adjoint y‖ ≤ c₂ * ‖y‖ := by
      calc ‖(e : H →L[𝕜] K₀).adjoint y‖
          ≤ ‖(e : H →L[𝕜] K₀).adjoint‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖(e : H →L[𝕜] K₀)‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ c₂ * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hupp_sq : ‖(e : H →L[𝕜] K₀).adjoint y‖ ^ 2 ≤ c₂ ^ 2 * ‖y‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hupp_norm 2
    exact ⟨hlow_sq, hupp_sq⟩

/-- Over a `Unique` index type, a unit `u : (H →L[𝕜] H)ˣ` defines a g-Riesz basis. -/
theorem isGRieszBasis_const_unit (u : (H →L[𝕜] H)ˣ) :
    IsGRieszBasis (fun _ : ι ↦ (u : H →L[𝕜] H)) := by
  let e : H ≃L[𝕜] H :=
    { toLinearMap := (u : H →L[𝕜] H).toLinearMap
      invFun := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
      left_inv := fun x ↦ by
        have h : ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) ∘L (u : H →L[𝕜] H) =
            ContinuousLinearMap.id 𝕜 H := u.inv_mul
        exact congr_arg (fun T : H →L[𝕜] H ↦ T x) h
      right_inv := fun x ↦ by
        have h : (u : H →L[𝕜] H) ∘L ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) =
            ContinuousLinearMap.id 𝕜 H := u.mul_inv
        exact congr_arg (fun T : H →L[𝕜] H ↦ T x) h
      continuous_toFun := (u : H →L[𝕜] H).continuous
      continuous_invFun := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H).continuous }
  exact isGRieszBasis_const_continuousLinearEquiv (ι := ι) e

end UniqueTransfers

/-! ### Direct sum fiber embedding into `lp K 2` -/

section DirectSum

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable {Λ : ∀ i : ι, H →L[𝕜] K i} {A B : ℝ}

variable (𝕜 K) in
/-- Canonical isometric inclusion of the `i`-th fiber `K i` into the Hilbert direct sum
`lp K 2`. -/
noncomputable def lpFiberInclusion (i : ι) : K i →ₗᵢ[𝕜] lp K 2 := by
  classical
  exact
    { toLinearMap := lp.lsingle (𝕜 := 𝕜) (E := K) 2 i
      norm_map' := fun x ↦ lp.norm_single (by norm_num) i x }

/-- Evaluation of `lpFiberInclusion` as `lp.single 2 i` when `[DecidableEq ι]` is available. -/
@[simp, grind =] theorem lpFiberInclusion_apply [DecidableEq ι] (i : ι) (x : K i) :
    lpFiberInclusion 𝕜 K i x = lp.single 2 i x := by
  ext j
  change @Pi.single ι K _ (Classical.decEq ι) i x j = Pi.single i x j
  by_cases h : j = i
  · subst h; simp
  · rw [@Pi.single_eq_of_ne _ K _ (Classical.decEq ι) _ _ h, Pi.single_eq_of_ne h]

/-- Coordinate of `lpFiberInclusion 𝕜 K i x` at the index `i` itself. -/
theorem lpFiberInclusion_apply_self (i : ι) (x : K i) : (lpFiberInclusion 𝕜 K i x) i = x := by
  classical
  simp

/-- Coordinate of `lpFiberInclusion 𝕜 K i x` at any index `j ≠ i` vanishes. -/
theorem lpFiberInclusion_apply_ne (i : ι) (x : K i) {j : ι} (hji : j ≠ i) :
    (lpFiberInclusion 𝕜 K i x) j = 0 := by
  classical
  simp [Pi.single_eq_of_ne hji]

/-- Embedding a dependent family `Λ : ∀ i : ι, H →L[𝕜] K i` into a common-codomain family into
the Hilbert direct sum `lp K 2` by composing each fiber operator with `lpFiberInclusion`. -/
noncomputable def directSumGFamily (Λ : ∀ i : ι, H →L[𝕜] K i) (i : ι) : H →L[𝕜] lp K 2 :=
  (lpFiberInclusion 𝕜 K i).toContinuousLinearMap.comp (Λ i)

/-- Definitional equation for `InnerProductSpace.directSumGFamily`. -/
theorem directSumGFamily_def (Λ : ∀ i : ι, H →L[𝕜] K i) (i : ι) :
    directSumGFamily Λ i = (lpFiberInclusion 𝕜 K i).toContinuousLinearMap.comp (Λ i) := by rfl

/-- Pointwise evaluation of `directSumGFamily`. -/
@[simp, grind =] theorem directSumGFamily_apply (Λ : ∀ i : ι, H →L[𝕜] K i) (i : ι) (f : H) :
    directSumGFamily Λ i f = lpFiberInclusion 𝕜 K i (Λ i f) := by rfl

/-- Norm preservation `‖directSumGFamily Λ i f‖ = ‖Λ i f‖`. -/
theorem norm_directSumGFamily_apply (Λ : ∀ i : ι, H →L[𝕜] K i) (i : ι) (f : H) :
    ‖directSumGFamily Λ i f‖ = ‖Λ i f‖ := (lpFiberInclusion 𝕜 K i).norm_map (Λ i f)

/-- `directSumGFamily Λ` is `B`-g-Bessel if and only if `Λ` is `B`-g-Bessel. -/
theorem isGBesselWithBound_directSumGFamily_iff :
    IsGBesselWithBound (directSumGFamily Λ) B ↔ IsGBesselWithBound Λ B := by
  simp only [isGBesselWithBound_iff, norm_directSumGFamily_apply]

/-- `directSumGFamily Λ` is an `(A, B)`-g-frame if and only if `Λ` is an `(A, B)`-g-frame. -/
theorem isGFrameWithBounds_directSumGFamily_iff :
    IsGFrameWithBounds (directSumGFamily Λ) A B ↔ IsGFrameWithBounds Λ A B := by
  simp only [isGFrameWithBounds_iff, norm_directSumGFamily_apply]

/-- `directSumGFamily Λ` is a g-frame if and only if `Λ` is a g-frame. -/
theorem isGFrame_directSumGFamily_iff : IsGFrame (directSumGFamily Λ) ↔ IsGFrame Λ :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ isGFrameWithBounds_directSumGFamily_iff

end DirectSum

/-! ### Scalar g-family and bridges to classical Hilbert frames -/

section ScalarBasic

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {f : ι → H} {A B : ℝ}

variable (𝕜) in
/-- Scalar-valued g-family `i ↦ innerSL 𝕜 (f i)` associated with a vector family `f : ι → H`. -/
noncomputable def scalarGFamily (f : ι → H) (i : ι) : H →L[𝕜] 𝕜 := innerSL 𝕜 (f i)

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.scalarGFamily`. -/
theorem scalarGFamily_def (f : ι → H) (i : ι) : scalarGFamily 𝕜 f i = innerSL 𝕜 (f i) := by rfl

/-- Pointwise evaluation `scalarGFamily 𝕜 f i x = ⟪f i, x⟫_𝕜`. -/
@[simp, grind =] theorem scalarGFamily_apply (f : ι → H) (i : ι) (x : H) :
    scalarGFamily 𝕜 f i x = ⟪f i, x⟫_𝕜 := by rfl

/-- Norm identity `‖scalarGFamily 𝕜 f i x‖ = ‖⟪f i, x⟫_𝕜‖`. -/
theorem norm_scalarGFamily_apply (f : ι → H) (i : ι) (x : H) :
    ‖scalarGFamily 𝕜 f i x‖ = ‖⟪f i, x⟫_𝕜‖ := by rfl

/-- Bridge between `IsGBesselWithBound` for `scalarGFamily` and `IsBesselFamily`. -/
theorem isGBesselWithBound_scalarGFamily_iff :
    IsGBesselWithBound (scalarGFamily 𝕜 f) B ↔ IsBesselFamily 𝕜 f B := by
  simp only [isGBesselWithBound_iff, isBesselFamily_iff, scalarGFamily_apply]

/-- Bridge between `IsGFrameWithBounds` for `scalarGFamily` and `IsHilbertFrame`. -/
theorem isGFrameWithBounds_scalarGFamily_iff :
    IsGFrameWithBounds (scalarGFamily 𝕜 f) A B ↔ IsHilbertFrame 𝕜 f A B := by
  simp only [isGFrameWithBounds_iff, isHilbertFrame_iff, scalarGFamily_apply]

/-- Bridge between `IsGFrame` for `scalarGFamily` and existence of `IsHilbertFrame` bounds. -/
theorem isGFrame_scalarGFamily_iff :
    IsGFrame (scalarGFamily 𝕜 f) ↔ ∃ A B, IsHilbertFrame 𝕜 f A B := by
  simp only [isGFrame_iff, isGFrameWithBounds_scalarGFamily_iff]

/-- Bridge between `IsTightGFrameWithBound` for `scalarGFamily` and `IsTightFrame`. -/
theorem isTightGFrameWithBound_scalarGFamily_iff :
    IsTightGFrameWithBound (scalarGFamily 𝕜 f) A ↔ IsTightFrame 𝕜 f A := by
  simp only [isTightGFrameWithBound_iff, isTightFrame_iff, isGFrameWithBounds_scalarGFamily_iff]

/-- Bridge between `IsParsevalGFrame` for `scalarGFamily` and `IsParsevalFrame`. -/
theorem isParsevalGFrame_scalarGFamily_iff :
    IsParsevalGFrame (scalarGFamily 𝕜 f) ↔ IsParsevalFrame 𝕜 f := by
  simp only [isParsevalGFrame_iff, isParsevalFrame_iff, isGFrameWithBounds_scalarGFamily_iff]

end ScalarBasic

section ScalarComplete

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [CompleteSpace H] {f : ι → H} {A B : ℝ}

/-- Adjoint action `(scalarGFamily 𝕜 f i).adjoint c = c • f i`. -/
@[simp, grind =] theorem adjoint_scalarGFamily_apply (f : ι → H) (i : ι) (c : 𝕜) :
    (scalarGFamily 𝕜 f i).adjoint c = c • f i := by
  rw [scalarGFamily_def, ContinuousLinearMap.adjoint_innerSL_apply,
    ContinuousLinearMap.toSpanSingleton_apply]

/-- Adjoint at `1` recovers the generating vector `(scalarGFamily 𝕜 f i).adjoint 1 = f i`. -/
theorem adjoint_scalarGFamily_one (f : ι → H) (i : ι) :
    (scalarGFamily 𝕜 f i).adjoint 1 = f i := by simp

/-- Every scalar-valued g-family `Λ : ι → (H →L[𝕜] 𝕜)` on a Hilbert space arises from the vector
family `i ↦ (Λ i).adjoint 1` via `scalarGFamily`. -/
theorem eq_scalarGFamily_adjoint_one (Λ : ι → (H →L[𝕜] 𝕜)) :
    Λ = scalarGFamily 𝕜 (fun i ↦ (Λ i).adjoint 1) := by
  ext i x; simp [ContinuousLinearMap.adjoint_inner_left]

/-- On a Hilbert space, `scalarGFamily 𝕜 f` is g-complete if and only if the linear span of
`Set.range f` is dense in `H`. -/
theorem isGComplete_scalarGFamily_iff_dense_span :
    IsGComplete (scalarGFamily 𝕜 f) ↔ Dense (Submodule.span 𝕜 (Set.range f) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.orthogonal_eq_top_iff, Submodule.eq_bot_iff]
  refine ⟨fun h x hx ↦ h x fun i ↦ hx (f i) (Submodule.subset_span ⟨i, rfl⟩), fun h x hx ↦ h x ?_⟩
  intro y hy
  refine Submodule.span_induction (fun z ⟨i, hi⟩ ↦ hi ▸ hx i) (by simp)
    (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
    (fun c u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hy

/-- Bridge between `IsGRieszSequenceWithBounds` for `scalarGFamily` and `IsRieszSequence`. -/
theorem isGRieszSequenceWithBounds_scalarGFamily_iff :
    IsGRieszSequenceWithBounds (scalarGFamily 𝕜 f) A B ↔ IsRieszSequence 𝕜 f A B := by
  rw [isGRieszSequenceWithBounds_iff, isRieszSequence_iff_finset]
  simp only [adjoint_scalarGFamily_apply]

/-- Bridge between `IsGRieszBasisWithBounds` for `scalarGFamily` and `IsRieszBasis`. -/
theorem isGRieszBasisWithBounds_scalarGFamily_iff :
    IsGRieszBasisWithBounds (scalarGFamily 𝕜 f) A B ↔ IsRieszBasis 𝕜 f A B := by
  rw [isGRieszBasisWithBounds_iff, isRieszBasis_iff, isGComplete_scalarGFamily_iff_dense_span,
    isGRieszSequenceWithBounds_scalarGFamily_iff, and_comm]

/-- Bridge between `IsGRieszBasis` for `scalarGFamily` and existence of `IsRieszBasis` bounds. -/
theorem isGRieszBasis_scalarGFamily_iff :
    IsGRieszBasis (scalarGFamily 𝕜 f) ↔ ∃ A B, IsRieszBasis 𝕜 f A B := by
  rw [isGRieszBasis_iff_exists_bounds]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ isGRieszBasisWithBounds_scalarGFamily_iff

/-- Every `HilbertBasis` induces a g-orthonormal basis via `scalarGFamily`. -/
theorem _root_.HilbertBasis.isGOrthonormalBasis_scalarGFamily (b : HilbertBasis ι 𝕜 H) :
    IsGOrthonormalBasis (scalarGFamily 𝕜 b) := by
  refine ⟨fun i x y ↦ ?_, fun i j hij x y ↦ ?_, fun x ↦ ?_⟩
  · simp [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i,
      RCLike.inner_apply, mul_comm]
  · simp [inner_smul_left, inner_smul_right, b.orthonormal.2 hij]
  · have hp : IsParsevalGFrame (scalarGFamily 𝕜 b) :=
      isParsevalGFrame_scalarGFamily_iff.mpr b.isParsevalFrame
    have hsum := (hp.summable x).hasSum
    rw [hp.tsum_eq x] at hsum
    exact hsum

/-- On a Hilbert space, `scalarGFamily 𝕜 f` is a g-orthonormal basis if and only if `f` is
orthonormal with dense linear span. -/
theorem isGOrthonormalBasis_scalarGFamily_iff :
    IsGOrthonormalBasis (scalarGFamily 𝕜 f) ↔
      Orthonormal 𝕜 f ∧ Dense (Submodule.span 𝕜 (Set.range f) : Set H) := by
  refine ⟨fun h ↦ ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩,
      isGComplete_scalarGFamily_iff_dense_span.mp h.isGComplete⟩,
    fun ⟨horth, hdense⟩ ↦ ?_⟩
  · have h1 := h.1 i 1 1
    simp only [adjoint_scalarGFamily_apply, one_smul, RCLike.inner_apply, map_one, mul_one] at h1
    have hsq : ‖f i‖ ^ 2 = 1 := by
      simpa [inner_self_eq_norm_sq] using congr_arg RCLike.re h1
    nlinarith [norm_nonneg (f i)]
  · simpa using h.2.1 i j hij 1 1
  · let b : HilbertBasis ι 𝕜 H :=
      HilbertBasis.mk horth (Submodule.dense_iff_topologicalClosure_eq_top.mp hdense).ge
    have hcoe : ⇑b = f := HilbertBasis.coe_mk horth _
    simpa [hcoe] using b.isGOrthonormalBasis_scalarGFamily

/-- On a Hilbert space, `scalarGFamily 𝕜 f` is a g-orthonormal basis if and only if `f` is the
underlying vector family of some `HilbertBasis ι 𝕜 H`. -/
theorem isGOrthonormalBasis_scalarGFamily_iff_exists_hilbertBasis :
    IsGOrthonormalBasis (scalarGFamily 𝕜 f) ↔ ∃ b : HilbertBasis ι 𝕜 H, ⇑b = f := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ b.isGOrthonormalBasis_scalarGFamily⟩
  obtain ⟨horth, hdense⟩ := isGOrthonormalBasis_scalarGFamily_iff.mp h
  exact ⟨HilbertBasis.mk horth (Submodule.dense_iff_topologicalClosure_eq_top.mp hdense).ge,
    HilbertBasis.coe_mk horth _⟩

end ScalarComplete

/-! ### Domain-authentic nontrivial positive and negative witnesses -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma basisFun_finTwo_zero_ne_zero :
    (EuclideanSpace.basisFun (Fin 2) 𝕜 0 : EuclideanSpace 𝕜 (Fin 2)) ≠ 0 := by
  have hnorm : ‖EuclideanSpace.basisFun (Fin 2) 𝕜 0‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 2) 𝕜).orthonormal.1 0
  exact fun h ↦ zero_ne_one (by rwa [h, norm_zero] at hnorm)

/-- The standard orthonormal basis of `EuclideanSpace 𝕜 (Fin 2)` yields a g-orthonormal basis via
`scalarGFamily`. -/
theorem isGOrthonormalBasis_scalarGFamily_basisFun_finTwo :
    IsGOrthonormalBasis
      (scalarGFamily 𝕜 (EuclideanSpace.basisFun (Fin 2) 𝕜 : Fin 2 → EuclideanSpace 𝕜 (Fin 2))) := by
  simpa using (EuclideanSpace.basisFun (Fin 2) 𝕜).toHilbertBasis.isGOrthonormalBasis_scalarGFamily

/-- Two copies of the identity operator on `EuclideanSpace 𝕜 (Fin 2)` form a `2`-tight g-frame. -/
theorem isTightGFrameWithBound_const_id_finTwo :
    IsTightGFrameWithBound
      (fun _ : Fin 2 ↦ ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))) 2 :=
  ⟨by norm_num, le_rfl, fun f ↦ by
    have hsum : (∑' _ : Fin 2, ‖ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2)) f‖ ^ 2) =
        2 * ‖f‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_two]; simp only [ContinuousLinearMap.id_apply]; ring
    exact ⟨Summable.of_finite, hsum.ge, hsum.le⟩⟩

/-- Two copies of the identity operator on `EuclideanSpace 𝕜 (Fin 2)` are not g-finitely linearly
independent, hence not a g-Riesz sequence. -/
theorem not_isGRieszSequence_const_id_finTwo :
    ¬ IsGRieszSequence (fun _ : Fin 2 ↦ ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))) := by
  intro hr
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.basisFun (Fin 2) 𝕜 0
  let g : Fin 2 → EuclideanSpace 𝕜 (Fin 2) := ![e₀, -e₀]
  have hsum : ∑ i : Fin 2, (ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))).adjoint (g i) =
      0 := by rw [Fin.sum_univ_two, ContinuousLinearMap.adjoint_id]; simp [g]
  exact basisFun_finTwo_zero_ne_zero (hr.isGFinitelyLinearIndependent Finset.univ g hsum 0
    (Finset.mem_univ 0))

/-- The zero operator family indexed by `Fin 2` on `EuclideanSpace 𝕜 (Fin 2)` is not g-complete. -/
theorem not_isGComplete_zero_finTwo :
    ¬ IsGComplete (fun _ : Fin 2 ↦ (0 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))) :=
  fun hc ↦ basisFun_finTwo_zero_ne_zero (hc _ fun _ ↦ rfl)

/-- The constant identity family indexed by `ℕ` on `EuclideanSpace 𝕜 (Fin 2)` is not a g-Bessel
family. -/
theorem not_isGBessel_const_id_nat :
    ¬ IsGBessel (fun _ : ℕ ↦ ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))) := by
  intro hb
  have hnorm : ‖EuclideanSpace.basisFun (Fin 2) 𝕜 0‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 2) 𝕜).orthonormal.1 0
  have hsum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa [hnorm] using hb.summable (EuclideanSpace.basisFun (Fin 2) 𝕜 0)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- Non-vacuity and separation witnesses on the nontrivial Hilbert space `EuclideanSpace 𝕜 (Fin 2)`:
a g-orthonormal basis (hence Parseval g-frame and g-Riesz basis), a redundant tight g-frame that is
not a g-Riesz sequence, a non-g-complete zero family, and a non-g-Bessel family. -/
theorem exists_gframe_witnesses_euclideanFinTwo :
    (∃ Λ : Fin 2 → (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜),
      IsGOrthonormalBasis Λ ∧ IsGBiorthonormal Λ Λ) ∧
    (∃ Λ : Fin 2 → (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)),
      IsTightGFrame Λ ∧ ¬ IsGRieszSequence Λ) ∧
    (∃ Λ : Fin 2 → (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)),
      IsGBessel Λ ∧ ¬ IsGComplete Λ ∧ ¬ IsGFrame Λ) ∧
    (∃ Λ : ℕ → (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)), ¬ IsGBessel Λ) :=
  ⟨⟨scalarGFamily 𝕜 (EuclideanSpace.basisFun (Fin 2) 𝕜),
      isGOrthonormalBasis_scalarGFamily_basisFun_finTwo,
      ⟨isGOrthonormalBasis_scalarGFamily_basisFun_finTwo.1,
        isGOrthonormalBasis_scalarGFamily_basisFun_finTwo.2.1⟩⟩,
    ⟨fun _ ↦ ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2)),
      isTightGFrameWithBound_const_id_finTwo.isTightGFrame,
      not_isGRieszSequence_const_id_finTwo⟩,
    ⟨fun _ ↦ 0,
      ⟨0, le_rfl, fun _ ↦ ⟨Summable.of_finite, by simp⟩⟩,
      not_isGComplete_zero_finTwo,
      fun hf ↦ not_isGComplete_zero_finTwo hf.isGComplete⟩,
    ⟨fun _ ↦ ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2)),
      not_isGBessel_const_id_nat⟩⟩

end Witnesses

end InnerProductSpace
