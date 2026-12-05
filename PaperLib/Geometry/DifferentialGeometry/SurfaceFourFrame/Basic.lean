module
public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import PaperLib.Geometry.DifferentialGeometry.SurfaceFourFrame.CrossFour
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Parametrized Surfaces in Euclidean 4-Space and the Geometric Frame `{x, y, b, l}`

Extrinsic differential geometry of $C^2$ surfaces
$z : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^4$, bridging `PlanarPartial` (`partialFst`,
`partialSnd`) and `SurfaceFourFrame.CrossFour` (`det4`, `cross4`) to
`TauCeti.secondFundamentalForm` and `TauCeti.meanCurvatureVector`:

- **First fundamental form & regularity**: `tangFst`, `tangSnd`, `firstFundE`, `firstFundF`,
  `firstFundG`, `areaFactorSq`, `IsRegularAt`, `isRegularAt_iff_injective_fderiv`.
- **Second fundamental form & Weingarten invariants**: `secondDerivFstFst/FstSnd/SndSnd`,
  `sff11/12/22`, `meanCurvatureVec4`, `IsOrthonormalNormalPair`, `sffL/M/N`, `weingartenK`,
  `normalCurv`, `normalCurv_sq_sub_weingartenK_nonneg`, and minimal/principal characterizations.
- **Geometric frame & witnesses**: `IsPrincipalAt`, `IsNowhereMinimalAt`, `geomX/Y/B/L`,
  `geomFrame_orthonormal_and_det4`, `contDiffOn_geomFrame`, `chenSurface`, `planarSurface4`,
  `minimalSaddle4`, `paraboloid3In4`, `singularSurface4`.
-/

@[expose] public section

open Function Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace DifferentialGeometry.SurfaceFour

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-! ### 1. First Fundamental Form and Regularity -/

section FirstFundamentalForm

/-- First-order coordinate tangent vector `z_u = ∂_u z` of a surface `z : ℝ × ℝ → ℝ⁴`. -/
def tangFst (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ := partialFst z p

/-- Second-order coordinate tangent vector `z_v = ∂_v z` of a surface `z : ℝ × ℝ → ℝ⁴`. -/
def tangSnd (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ := partialSnd z p

theorem tangFst_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : tangFst z p = partialFst z p := rfl

theorem tangSnd_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : tangSnd z p = partialSnd z p := rfl

theorem fderiv_apply_one_zero {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hz : DifferentiableAt ℝ z p) :
    fderiv ℝ z p (1, 0) = tangFst z p := hz.hasFDerivAt.partialFst_eq.symm

theorem fderiv_apply_zero_one {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hz : DifferentiableAt ℝ z p) :
    fderiv ℝ z p (0, 1) = tangSnd z p := hz.hasFDerivAt.partialSnd_eq.symm

theorem fderiv_apply_eq_tang {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hz : DifferentiableAt ℝ z p)
    (a b : ℝ) : fderiv ℝ z p (a, b) = a • tangFst z p + b • tangSnd z p := by
  have hab : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hab, map_add, map_smul, map_smul, fderiv_apply_one_zero hz, fderiv_apply_zero_one hz]

theorem mem_range_fderiv_iff {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hz : DifferentiableAt ℝ z p)
    (w : ℝ⁴) : w ∈ (fderiv ℝ z p).range ↔ ∃ a b : ℝ, w = a • tangFst z p + b • tangSnd z p :=
  ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, b, h ▸ fderiv_apply_eq_tang hz a b⟩,
    fun ⟨a, b, h⟩ ↦ ⟨(a, b), (fderiv_apply_eq_tang hz a b).trans h.symm⟩⟩

theorem mem_orthogonal_range_fderiv_iff {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ}
    (hz : DifferentiableAt ℝ z p) (n : ℝ⁴) :
    n ∈ (fderiv ℝ z p).rangeᗮ ↔ ⟪n, tangFst z p⟫ = 0 ∧ ⟪n, tangSnd z p⟫ = 0 := by
  rw [Submodule.mem_orthogonal']
  refine ⟨fun h ↦ ⟨fderiv_apply_one_zero hz ▸ h _ ⟨(1, 0), rfl⟩,
    fderiv_apply_zero_one hz ▸ h _ ⟨(0, 1), rfl⟩⟩, fun ⟨h1, h2⟩ w hw ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := (mem_range_fderiv_iff hz w).mp hw
  simp [inner_add_right, real_inner_smul_right, h1, h2]

/-- First fundamental form coefficient `E = ⟪z_u, z_u⟫`. -/
def firstFundE (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ := ⟪tangFst z p, tangFst z p⟫

/-- First fundamental form coefficient `F = ⟪z_u, z_v⟫`. -/
def firstFundF (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ := ⟪tangFst z p, tangSnd z p⟫

/-- First fundamental form coefficient `G = ⟪z_v, z_v⟫`. -/
def firstFundG (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ := ⟪tangSnd z p, tangSnd z p⟫

/-- Area element discriminant `E * G - F ^ 2` of the first fundamental form. -/
def areaFactorSq (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ :=
  firstFundE z p * firstFundG z p - firstFundF z p ^ 2

theorem firstFundE_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    firstFundE z p = ⟪tangFst z p, tangFst z p⟫ := rfl

theorem firstFundF_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    firstFundF z p = ⟪tangFst z p, tangSnd z p⟫ := rfl

theorem firstFundG_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    firstFundG z p = ⟪tangSnd z p, tangSnd z p⟫ := rfl

theorem areaFactorSq_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    areaFactorSq z p = firstFundE z p * firstFundG z p - firstFundF z p ^ 2 := rfl

theorem firstFundE_eq_norm_sq (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    firstFundE z p = ‖tangFst z p‖ ^ 2 := real_inner_self_eq_norm_sq _

theorem firstFundG_eq_norm_sq (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    firstFundG z p = ‖tangSnd z p‖ ^ 2 := real_inner_self_eq_norm_sq _

theorem firstFundE_nonneg (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : 0 ≤ firstFundE z p := by
  rw [firstFundE_eq_norm_sq]; positivity

theorem firstFundG_nonneg (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : 0 ≤ firstFundG z p := by
  rw [firstFundG_eq_norm_sq]; positivity

theorem areaFactorSq_nonneg (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : 0 ≤ areaFactorSq z p := by
  rw [areaFactorSq_def, firstFundE_eq_norm_sq, firstFundG_eq_norm_sq, firstFundF_def]
  have hsq : ⟪tangFst z p, tangSnd z p⟫ ^ 2 ≤ (‖tangFst z p‖ * ‖tangSnd z p‖) ^ 2 := by
    rw [← sq_abs ⟪tangFst z p, tangSnd z p⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  nlinarith

theorem areaFactorSq_eq_mul_of_firstFundF_eq_zero {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ}
    (hF : firstFundF z p = 0) : areaFactorSq z p = firstFundE z p * firstFundG z p := by
  simp [areaFactorSq_def, hF]

theorem firstFundE_pos_of_areaFactorSq_pos {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ}
    (hD : 0 < areaFactorSq z p) : 0 < firstFundE z p := by
  have hEG : 0 < firstFundE z p * firstFundG z p := by
    have h0 : 0 ≤ firstFundF z p ^ 2 := sq_nonneg _; linarith [areaFactorSq_def z p]
  exact lt_of_le_of_ne (firstFundE_nonneg z p) fun h0 ↦ by simp [← h0] at hEG

theorem firstFundG_pos_of_areaFactorSq_pos {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ}
    (hD : 0 < areaFactorSq z p) : 0 < firstFundG z p := by
  have hEG : 0 < firstFundE z p * firstFundG z p := by
    have h0 : 0 ≤ firstFundF z p ^ 2 := sq_nonneg _; linarith [areaFactorSq_def z p]
  exact lt_of_le_of_ne (firstFundG_nonneg z p) fun h0 ↦ by simp [← h0] at hEG

/-- Regularity (immersion condition) of `z : ℝ × ℝ → ℝ⁴` at `p`: differentiability at `p`
together with strict positivity `0 < E * G - F ^ 2`. -/
def IsRegularAt (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ z p ∧ 0 < areaFactorSq z p

theorem isRegularAt_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    IsRegularAt z p ↔ DifferentiableAt ℝ z p ∧ 0 < areaFactorSq z p := Iff.rfl

@[simp, grind =] theorem isRegularAt_iff (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    IsRegularAt z p ↔ DifferentiableAt ℝ z p ∧ 0 < areaFactorSq z p := Iff.rfl

theorem IsRegularAt.firstFundE_pos {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (h : IsRegularAt z p) :
    0 < firstFundE z p := firstFundE_pos_of_areaFactorSq_pos h.2

theorem IsRegularAt.firstFundG_pos {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (h : IsRegularAt z p) :
    0 < firstFundG z p := firstFundG_pos_of_areaFactorSq_pos h.2

/-- **Regularity equals immersion**: `IsRegularAt z p ↔ Function.Injective (fderiv ℝ z p)`. -/
theorem isRegularAt_iff_injective_fderiv {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} :
    IsRegularAt z p ↔ Injective (fderiv ℝ z p) := by
  refine ⟨fun ⟨hz, hD⟩ ↦ ?_, fun hinj ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; rintro ⟨a, b⟩ hv
    change fderiv ℝ z p (a, b) = 0 at hv; rw [fderiv_apply_eq_tang hz] at hv
    have h1 : a * firstFundE z p + b * firstFundF z p = 0 := by
      have hh := congrArg (⟪·, tangFst z p⟫) hv
      rw [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        show ⟪tangSnd z p, tangFst z p⟫ = firstFundF z p from real_inner_comm _ _] at hh
      exact hh
    have h2 : a * firstFundF z p + b * firstFundG z p = 0 := by
      have hh := congrArg (⟪·, tangSnd z p⟫) hv
      rwa [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hh
    have hDa : areaFactorSq z p * a = 0 := by
      rw [areaFactorSq_def]; linear_combination firstFundG z p * h1 - firstFundF z p * h2
    have hDb : areaFactorSq z p * b = 0 := by
      rw [areaFactorSq_def]; linear_combination firstFundE z p * h2 - firstFundF z p * h1
    ext <;> simp [(mul_eq_zero.mp hDa).resolve_left hD.ne',
      (mul_eq_zero.mp hDb).resolve_left hD.ne']
  · have hz : DifferentiableAt ℝ z p := by
      by_contra hnot
      have heq : fderiv ℝ z p (1, 0) = fderiv ℝ z p (0, 0) := by
        simp [fderiv_zero_of_not_differentiableAt hnot]
      exact one_ne_zero (congrArg Prod.fst (hinj heq))
    have h00 : fderiv ℝ z p (0, 0) = 0 := map_zero (fderiv ℝ z p)
    refine ⟨hz, lt_of_le_of_ne (areaFactorSq_nonneg z p) (Ne.symm fun hD0 ↦ ?_)⟩
    by_cases hE0 : firstFundE z p = 0
    · have ht0 : tangFst z p = 0 := by
        rwa [firstFundE_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hE0
      exact one_ne_zero (congrArg Prod.fst
        (hinj ((fderiv_apply_one_zero hz).trans (ht0.trans h00.symm))))
    · have hnorm0 : ‖(-firstFundF z p) • tangFst z p + firstFundE z p • tangSnd z p‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right,
          show ⟪tangSnd z p, tangFst z p⟫ = firstFundF z p from real_inner_comm _ _,
          show ⟪tangFst z p, tangFst z p⟫ = firstFundE z p from rfl,
          show ⟪tangFst z p, tangSnd z p⟫ = firstFundF z p from rfl,
          show ⟪tangSnd z p, tangSnd z p⟫ = firstFundG z p from rfl]
        rw [areaFactorSq_def] at hD0; linear_combination firstFundE z p * hD0
      exact hE0 (congrArg Prod.snd (hinj ((fderiv_apply_eq_tang hz _ _).trans
        ((norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)).trans h00.symm))))

private lemma contDiffOn_partial_sub {m : ℕ∞} (hm : 1 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    (hf : ContDiffOn ℝ (m : WithTop ℕ∞) f Ω) :
    ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (partialFst f) Ω ∧
      ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (partialSnd f) Ω := by
  cases m with | top => exact ⟨hf.partialFst hΩ, hf.partialSnd hΩ⟩ | coe k =>
    rcases k with _ | k
    · simp at hm
    · have hc : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f Ω := by
        simpa [Nat.cast_add, Nat.cast_one] using hf
      exact ⟨by simpa [Nat.cast_add, Nat.cast_one] using hc.partialFst hΩ,
        by simpa [Nat.cast_add, Nat.cast_one] using hc.partialSnd hΩ⟩

theorem contDiffOn_tangFst {m : ℕ∞} (hm : 1 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) :
    ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (tangFst z) Ω := (contDiffOn_partial_sub hm hΩ hz).1

theorem contDiffOn_tangSnd {m : ℕ∞} (hm : 1 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) :
    ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (tangSnd z) Ω := (contDiffOn_partial_sub hm hΩ hz).2

theorem contDiffOn_firstFundE {m : ℕ∞} (hm : 1 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) :
    ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (firstFundE z) Ω :=
  (contDiffOn_tangFst hm hΩ hz).inner ℝ (contDiffOn_tangFst hm hΩ hz)

theorem contDiffOn_firstFundF {m : ℕ∞} (hm : 1 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) :
    ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (firstFundF z) Ω :=
  (contDiffOn_tangFst hm hΩ hz).inner ℝ (contDiffOn_tangSnd hm hΩ hz)

theorem contDiffOn_firstFundG {m : ℕ∞} (hm : 1 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) :
    ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (firstFundG z) Ω :=
  (contDiffOn_tangSnd hm hΩ hz).inner ℝ (contDiffOn_tangSnd hm hΩ hz)

theorem contDiffOn_areaFactorSq {m : ℕ∞} (hm : 1 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) :
    ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (areaFactorSq z) Ω :=
  ((contDiffOn_firstFundE hm hΩ hz).mul (contDiffOn_firstFundG hm hΩ hz)).sub
    ((contDiffOn_firstFundF hm hΩ hz).pow 2)

end FirstFundamentalForm

/-! ### 2. Second Fundamental Form, Weingarten Invariants, and Mean Curvature Bridge -/

section SecondFundamentalFormAndWeingarten

/-- Second partial derivative `z_{uu} = ∂_u ∂_u z` of a surface `z : ℝ × ℝ → ℝ⁴`. -/
def secondDerivFstFst (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ := partialFst (partialFst z) p

/-- Mixed second partial derivative `z_{uv} = ∂_u ∂_v z` of a surface `z : ℝ × ℝ → ℝ⁴`. -/
def secondDerivFstSnd (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ := partialFst (partialSnd z) p

/-- Second partial derivative `z_{vv} = ∂_v ∂_v z` of a surface `z : ℝ × ℝ → ℝ⁴`. -/
def secondDerivSndSnd (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ := partialSnd (partialSnd z) p

theorem secondDerivFstFst_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    secondDerivFstFst z p = partialFst (partialFst z) p := rfl

theorem secondDerivFstSnd_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    secondDerivFstSnd z p = partialFst (partialSnd z) p := rfl

theorem secondDerivSndSnd_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    secondDerivSndSnd z p = partialSnd (partialSnd z) p := rfl

private lemma eventually_diff_two {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hz : ContDiffAt ℝ 2 z p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ z q :=
  ((hz.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hq ↦
    hq.differentiableAt one_ne_zero

theorem secondDerivFstFst_eq_fderiv {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hz : ContDiffAt ℝ 2 z p) :
    secondDerivFstFst z p = fderiv ℝ (fderiv ℝ z) p (1, 0) (1, 0) := by
  have hev : (fun x ↦ partialFst z (x, p.2)) =ᶠ[𝓝 p.1] fun x ↦ fderiv ℝ z (x, p.2) (1, 0) :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      (eventually_diff_two hz)).mono fun _ hx ↦ hx.hasFDerivAt.partialFst_eq
  rw [secondDerivFstFst_def, partialFst_def, hev.deriv_eq, (by
    simpa [Function.comp_def] using (hz.hasFDerivAt_fderiv_apply le_rfl (1, 0)).comp_hasDerivAt
      p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) : HasDerivAt _ _ _).deriv]

theorem secondDerivFstSnd_eq_fderiv {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hz : ContDiffAt ℝ 2 z p) :
    secondDerivFstSnd z p = fderiv ℝ (fderiv ℝ z) p (1, 0) (0, 1) := by
  have hev : (fun x ↦ partialSnd z (x, p.2)) =ᶠ[𝓝 p.1] fun x ↦ fderiv ℝ z (x, p.2) (0, 1) :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      (eventually_diff_two hz)).mono fun _ hx ↦ hx.hasFDerivAt.partialSnd_eq
  rw [secondDerivFstSnd_def, partialFst_def, hev.deriv_eq, (by
    simpa [Function.comp_def] using (hz.hasFDerivAt_fderiv_apply le_rfl (0, 1)).comp_hasDerivAt
      p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) : HasDerivAt _ _ _).deriv]

theorem secondDerivSndSnd_eq_fderiv {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hz : ContDiffAt ℝ 2 z p) :
    secondDerivSndSnd z p = fderiv ℝ (fderiv ℝ z) p (0, 1) (0, 1) := by
  have hev : (fun y ↦ partialSnd z (p.1, y)) =ᶠ[𝓝 p.2] fun y ↦ fderiv ℝ z (p.1, y) (0, 1) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually
      (eventually_diff_two hz)).mono fun _ hy ↦ hy.hasFDerivAt.partialSnd_eq
  rw [secondDerivSndSnd_def, partialSnd_def, hev.deriv_eq, (by
    simpa [Function.comp_def] using (hz.hasFDerivAt_fderiv_apply le_rfl (0, 1)).comp_hasDerivAt
      p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) : HasDerivAt _ _ _).deriv]

private lemma one_le_sub_one {m : ℕ∞} (hm : 2 ≤ m) : 1 ≤ m - 1 := by
  cases m with | top => simp | coe k =>
    rcases k with _ | _ | k <;> [simp at hm; exact absurd hm (by decide); simp]

private lemma sub_one_sub_one {m : ℕ∞} : m - 1 - 1 = m - 2 := by
  cases m with | top => simp | coe k =>
    simp only [← ENat.natCast_one, ← ENat.natCast_sub]; norm_cast

theorem contDiffOn_secondDerivFstFst {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) :
    ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞) (secondDerivFstFst z) Ω := by
  rw [← sub_one_sub_one]; exact (contDiffOn_partial_sub (one_le_sub_one hm) hΩ
    (contDiffOn_partial_sub (le_trans (by decide) hm) hΩ hz).1).1

theorem contDiffOn_secondDerivFstSnd {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) :
    ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞) (secondDerivFstSnd z) Ω := by
  rw [← sub_one_sub_one]; exact (contDiffOn_partial_sub (one_le_sub_one hm) hΩ
    (contDiffOn_partial_sub (le_trans (by decide) hm) hΩ hz).2).1

theorem contDiffOn_secondDerivSndSnd {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) :
    ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞) (secondDerivSndSnd z) Ω := by
  rw [← sub_one_sub_one]; exact (contDiffOn_partial_sub (one_le_sub_one hm) hΩ
    (contDiffOn_partial_sub (le_trans (by decide) hm) hΩ hz).2).2

/-- Second fundamental form component `σ(z_u, z_u)` in the normal bundle. -/
def sff11 (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ := TauCeti.secondFundamentalForm ℝ z p (1, 0) (1, 0)

/-- Second fundamental form component `σ(z_u, z_v)` in the normal bundle. -/
def sff12 (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ := TauCeti.secondFundamentalForm ℝ z p (1, 0) (0, 1)

/-- Second fundamental form component `σ(z_v, z_v)` in the normal bundle. -/
def sff22 (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ := TauCeti.secondFundamentalForm ℝ z p (0, 1) (0, 1)

theorem sff11_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    sff11 z p = TauCeti.secondFundamentalForm ℝ z p (1, 0) (1, 0) := rfl

theorem sff12_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    sff12 z p = TauCeti.secondFundamentalForm ℝ z p (1, 0) (0, 1) := rfl

theorem sff22_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    sff22 z p = TauCeti.secondFundamentalForm ℝ z p (0, 1) (0, 1) := rfl

@[simp] theorem sff11_mem_orthogonal (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    sff11 z p ∈ (fderiv ℝ z p).rangeᗮ :=
  TauCeti.secondFundamentalForm_apply_mem_orthogonal z p (1, 0) (1, 0)

@[simp] theorem sff12_mem_orthogonal (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    sff12 z p ∈ (fderiv ℝ z p).rangeᗮ :=
  TauCeti.secondFundamentalForm_apply_mem_orthogonal z p (1, 0) (0, 1)

@[simp] theorem sff22_mem_orthogonal (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    sff22 z p ∈ (fderiv ℝ z p).rangeᗮ :=
  TauCeti.secondFundamentalForm_apply_mem_orthogonal z p (0, 1) (0, 1)

theorem inner_sff11_eq {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} {n : ℝ⁴}
    (hz : ContDiffAt ℝ 2 z p) (hn : n ∈ (fderiv ℝ z p).rangeᗮ) :
    ⟪n, sff11 z p⟫ = ⟪n, secondDerivFstFst z p⟫ := by
  rw [sff11_def, TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hn,
    secondDerivFstFst_eq_fderiv hz]

theorem inner_sff12_eq {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} {n : ℝ⁴}
    (hz : ContDiffAt ℝ 2 z p) (hn : n ∈ (fderiv ℝ z p).rangeᗮ) :
    ⟪n, sff12 z p⟫ = ⟪n, secondDerivFstSnd z p⟫ := by
  rw [sff12_def, TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hn,
    secondDerivFstSnd_eq_fderiv hz]

theorem inner_sff22_eq {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} {n : ℝ⁴}
    (hz : ContDiffAt ℝ 2 z p) (hn : n ∈ (fderiv ℝ z p).rangeᗮ) :
    ⟪n, sff22 z p⟫ = ⟪n, secondDerivSndSnd z p⟫ := by
  rw [sff22_def, TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hn,
    secondDerivSndSnd_eq_fderiv hz]

private lemma starProjection_orth_eq {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ}
    (hreg : IsRegularAt z p) (w : ℝ⁴) :
    (fderiv ℝ z p).rangeᗮ.starProjection w =
      w - ((firstFundG z p * ⟪w, tangFst z p⟫ - firstFundF z p * ⟪w, tangSnd z p⟫) /
          areaFactorSq z p) • tangFst z p -
        ((firstFundE z p * ⟪w, tangSnd z p⟫ - firstFundF z p * ⟪w, tangFst z p⟫) /
          areaFactorSq z p) • tangSnd z p := by
  have hz := hreg.1; have hD := hreg.2.ne'
  set α := (firstFundG z p * ⟪w, tangFst z p⟫ - firstFundF z p * ⟪w, tangSnd z p⟫) /
    areaFactorSq z p
  set β := (firstFundE z p * ⟪w, tangSnd z p⟫ - firstFundF z p * ⟪w, tangFst z p⟫) /
    areaFactorSq z p
  set q := w - α • tangFst z p - β • tangSnd z p
  have hq : q ∈ (fderiv ℝ z p).rangeᗮ := by
    rw [mem_orthogonal_range_fderiv_iff hz]; rw [areaFactorSq_def] at hD
    have hD' : firstFundG z p * firstFundE z p - firstFundF z p ^ 2 ≠ 0 := by rwa [mul_comm]
    constructor <;> {
      simp only [q, inner_sub_left, real_inner_smul_left,
        show ⟪tangFst z p, tangFst z p⟫ = firstFundE z p from rfl,
        show ⟪tangSnd z p, tangFst z p⟫ = firstFundF z p from real_inner_comm _ _,
        show ⟪tangFst z p, tangSnd z p⟫ = firstFundF z p from rfl,
        show ⟪tangSnd z p, tangSnd z p⟫ = firstFundG z p from rfl]
      dsimp only [α, β]; rw [areaFactorSq_def]; field_simp [hD, hD']; ring }
  conv_lhs => rw [show w = q + (α • tangFst z p + β • tangSnd z p) by
    simp [q, sub_eq_add_neg]; abel]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hq,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (Submodule.le_orthogonal_orthogonal _ ((mem_range_fderiv_iff hz _).mpr ⟨α, β, rfl⟩)),
    add_zero]

private lemma sff_orth_aux {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} {v₁ v₂ : ℝ × ℝ}
    (hz : ContDiffAt ℝ 2 z p) (hF : firstFundF z p = 0)
    (hE : 0 < firstFundE z p) (hG : 0 < firstFundG z p) {w : ℝ⁴}
    (hw : fderiv ℝ (fderiv ℝ z) p v₁ v₂ = w) :
    TauCeti.secondFundamentalForm ℝ z p v₁ v₂ =
      w - (⟪w, tangFst z p⟫ / firstFundE z p) • tangFst z p -
        (⟪w, tangSnd z p⟫ / firstFundG z p) • tangSnd z p := by
  rw [TauCeti.secondFundamentalForm_apply, hw, starProjection_orth_eq ⟨hz.differentiableAt
    (by norm_num), by rw [areaFactorSq_eq_mul_of_firstFundF_eq_zero hF]; exact mul_pos hE hG⟩,
    hF, areaFactorSq_eq_mul_of_firstFundF_eq_zero hF,
    show (firstFundG z p * ⟪w, tangFst z p⟫ - 0 * ⟪w, tangSnd z p⟫) /
      (firstFundE z p * firstFundG z p) = ⟪w, tangFst z p⟫ / firstFundE z p by
      field_simp [hE.ne', hG.ne']; ring,
    show (firstFundE z p * ⟪w, tangSnd z p⟫ - 0 * ⟪w, tangFst z p⟫) /
      (firstFundE z p * firstFundG z p) = ⟪w, tangSnd z p⟫ / firstFundG z p by
      field_simp [hE.ne', hG.ne']; ring]

theorem sff11_eq_of_orthogonal {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hz : ContDiffAt ℝ 2 z p)
    (hF : firstFundF z p = 0) (hE : 0 < firstFundE z p) (hG : 0 < firstFundG z p) :
    sff11 z p = secondDerivFstFst z p -
      (⟪secondDerivFstFst z p, tangFst z p⟫ / firstFundE z p) • tangFst z p -
      (⟪secondDerivFstFst z p, tangSnd z p⟫ / firstFundG z p) • tangSnd z p :=
  sff_orth_aux hz hF hE hG (secondDerivFstFst_eq_fderiv hz).symm

theorem sff12_eq_of_orthogonal {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hz : ContDiffAt ℝ 2 z p)
    (hF : firstFundF z p = 0) (hE : 0 < firstFundE z p) (hG : 0 < firstFundG z p) :
    sff12 z p = secondDerivFstSnd z p -
      (⟪secondDerivFstSnd z p, tangFst z p⟫ / firstFundE z p) • tangFst z p -
      (⟪secondDerivFstSnd z p, tangSnd z p⟫ / firstFundG z p) • tangSnd z p :=
  sff_orth_aux hz hF hE hG (secondDerivFstSnd_eq_fderiv hz).symm

theorem sff22_eq_of_orthogonal {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hz : ContDiffAt ℝ 2 z p)
    (hF : firstFundF z p = 0) (hE : 0 < firstFundE z p) (hG : 0 < firstFundG z p) :
    sff22 z p = secondDerivSndSnd z p -
      (⟪secondDerivSndSnd z p, tangFst z p⟫ / firstFundE z p) • tangFst z p -
      (⟪secondDerivSndSnd z p, tangSnd z p⟫ / firstFundG z p) • tangSnd z p :=
  sff_orth_aux hz hF hE hG (secondDerivSndSnd_eq_fderiv hz).symm

/-- Normalized mean curvature vector `H = (1 / 2) • TauCeti.meanCurvatureVector z p` of a
surface `z : ℝ × ℝ → ℝ⁴`. -/
def meanCurvatureVec4 (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ :=
  (1 / 2 : ℝ) • TauCeti.meanCurvatureVector z p

theorem meanCurvatureVec4_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    meanCurvatureVec4 z p = (1 / 2 : ℝ) • TauCeti.meanCurvatureVector z p := rfl

@[simp] theorem meanCurvatureVec4_mem_orthogonal (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    meanCurvatureVec4 z p ∈ (fderiv ℝ z p).rangeᗮ :=
  Submodule.smul_mem _ _ (TauCeti.meanCurvatureVector_mem_orthogonal z p)

/-- General coordinate formula for `meanCurvatureVec4` at a regular `C²` point `p`. -/
theorem meanCurvatureVec4_eq {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ}
    (hreg : IsRegularAt z p) (hz : ContDiffAt ℝ 2 z p) :
    meanCurvatureVec4 z p = (1 / (2 * areaFactorSq z p)) •
      (firstFundG z p • sff11 z p - (2 * firstFundF z p) • sff12 z p +
        firstFundE z p • sff22 z p) := by
  have hinj := isRegularAt_iff_injective_fderiv.mp hreg
  have hE := hreg.firstFundE_pos; have hD := hreg.2
  let E := firstFundE z p; let F := firstFundF z p; let G := firstFundG z p
  let D := areaFactorSq z p; let a0 := (Real.sqrt E)⁻¹; let a1 := Real.sqrt (E / D)
  have hE0 : E ≠ 0 := hE.ne'; have hD0 : D ≠ 0 := hD.ne'
  have hD_def : D = E * G - F ^ 2 := rfl; have hD0' : E * G - F ^ 2 ≠ 0 := by rwa [← hD_def]
  let e : Fin 2 → ℝ × ℝ := ![a0 • (1, 0), a1 • (-F / E, 1)]
  have ha0_sq : a0 ^ 2 = E⁻¹ := by dsimp [a0]; rw [inv_pow, Real.sq_sqrt hE.le]
  have ha1_sq : a1 ^ 2 = E / D := Real.sq_sqrt (div_nonneg hE.le hD.le)
  have h_img0 : fderiv ℝ z p (e 0) = a0 • tangFst z p := by
    rw [show e 0 = a0 • ((1 : ℝ), (0 : ℝ)) from rfl, map_smul, fderiv_apply_one_zero hreg.1]
  have h_img1 : fderiv ℝ z p (e 1) = a1 • (tangSnd z p - (F / E) • tangFst z p) := by
    rw [show e 1 = a1 • ((-F / E) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))) by simp [e],
      map_smul, map_add, map_smul, fderiv_apply_one_zero hreg.1, fderiv_apply_zero_one hreg.1,
      sub_eq_add_neg, add_comm (tangSnd z p), neg_div, neg_smul]
  let u : Fin 2 → (fderiv ℝ z p).range :=
    ![⟨fderiv ℝ z p (e 0), ⟨e 0, rfl⟩⟩, ⟨fderiv ℝ z p (e 1), ⟨e 1, rfl⟩⟩]
  have h01 : ⟪fderiv ℝ z p (e 0), fderiv ℝ z p (e 1)⟫ = 0 := by
    rw [h_img0, h_img1, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, show ⟪tangFst z p, tangSnd z p⟫ = F from rfl,
      show ⟪tangFst z p, tangFst z p⟫ = E from rfl]; field_simp [hE0]; ring
  have h00_sq : ‖fderiv ℝ z p (e 0)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, h_img0, real_inner_smul_left, real_inner_smul_right,
      show ⟪tangFst z p, tangFst z p⟫ = E from rfl, ← mul_assoc, ← sq, ha0_sq]
    field_simp [hE0]
  have h11_sq : ‖fderiv ℝ z p (e 1)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, h_img1, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← sq, ha1_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      show ⟪tangSnd z p, tangSnd z p⟫ = G from rfl,
      show ⟪tangSnd z p, tangFst z p⟫ = F from real_inner_comm _ _,
      show ⟪tangFst z p, tangSnd z p⟫ = F from rfl,
      show ⟪tangFst z p, tangFst z p⟫ = E from rfl]
    change (E / D) * (G - F / E * F - (F / E * F - F / E * (F / E * E))) = 1
    rw [hD_def]; field_simp [hE0, hD0']; ring
  have hu_on : Orthonormal ℝ u := ⟨fun i ↦ by
    fin_cases i
    · exact (sq_eq_one_iff.mp h00_sq).resolve_right
        (by linarith [norm_nonneg (fderiv ℝ z p (e 0))])
    · exact (sq_eq_one_iff.mp h11_sq).resolve_right
        (by linarith [norm_nonneg (fderiv ℝ z p (e 1))]),
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> dsimp [u] <;>
      first | exact absurd rfl hij | exact h01 | (rw [real_inner_comm]; exact h01)⟩
  let b : OrthonormalBasis (Fin 2) ℝ (fderiv ℝ z p).range :=
    (basisOfOrthonormalOfCardEqFinrank hu_on (by
      rw [Fintype.card_fin, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
        Module.finrank_self])).toOrthonormalBasis (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  rw [meanCurvatureVec4_def, TauCeti.meanCurvatureVector_eq_sum hinj b (fun k ↦ by
    dsimp [b]; rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    fin_cases k <;> rfl), Fin.sum_univ_two]
  let B := TauCeti.secondFundamentalForm ℝ z p
  have hB0 : B (e 0) (e 0) = E⁻¹ • sff11 z p := by
    change B (a0 • (1, 0)) (a0 • (1, 0)) = E⁻¹ • sff11 z p
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul, ← sq, ha0_sq]; rfl
  have hB1 : B (e 1) (e 1) = (E / D) • ((F ^ 2 / E ^ 2) • sff11 z p -
      (2 * F / E) • sff12 z p + sff22 z p) := by
    have hsymm : B (0, 1) (1, 0) = sff12 z p := by
      simpa [sff12_def] using hz.secondFundamentalForm_apply_comm (0, 1) (1, 0)
    rw [show e 1 = a1 • ((-F / E) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))) by simp [e]]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul, ← sq, ha1_sq]; congr 1
    simp only [map_add, map_smul, FunLike.coe_smul, add_apply, Pi.smul_apply]
    change (-F / E) • ((-F / E) • sff11 z p + B (0, 1) (1, 0)) +
      ((-F / E) • sff12 z p + sff22 z p) = _
    rw [hsymm]; ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hE0]; ring
  change (1 / 2 : ℝ) • (B (e 0) (e 0) + B (e 1) (e 1)) = _; rw [hB0, hB1]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * (E⁻¹ * sff11 z p i + E / D * (F ^ 2 / E ^ 2 * sff11 z p i -
    2 * F / E * sff12 z p i + sff22 z p i)) = 1 / (2 * D) * (G * sff11 z p i -
      2 * F * sff12 z p i + E * sff22 z p i)
  rw [hD_def]; field_simp [hE0, hD0']; ring

theorem meanCurvatureVec4_eq_of_orthogonal {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ}
    (hz : ContDiffAt ℝ 2 z p) (hF : firstFundF z p = 0)
    (hE : 0 < firstFundE z p) (hG : 0 < firstFundG z p) :
    meanCurvatureVec4 z p =
      (1 / 2 : ℝ) • ((firstFundE z p)⁻¹ • sff11 z p + (firstFundG z p)⁻¹ • sff22 z p) := by
  have hreg : IsRegularAt z p := ⟨hz.differentiableAt (by norm_num),
    by rw [areaFactorSq_eq_mul_of_firstFundF_eq_zero hF]; exact mul_pos hE hG⟩
  rw [meanCurvatureVec4_eq hreg hz, hF, areaFactorSq_eq_mul_of_firstFundF_eq_zero hF]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hE.ne', hG.ne']; ring

private lemma contDiffOn_sff_apply {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) (hreg : ∀ p ∈ Ω, IsRegularAt z p)
    {v₁ v₂ : ℝ × ℝ} {w : ℝ × ℝ → ℝ⁴}
    (hw : ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞) w Ω)
    (heq : ∀ p ∈ Ω, ContDiffAt ℝ 2 z p → w p = fderiv ℝ (fderiv ℝ z) p v₁ v₂) :
    ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞)
      (fun p ↦ TauCeti.secondFundamentalForm ℝ z p v₁ v₂) Ω := by
  have hm1 : 1 ≤ m := le_trans (by decide) hm
  have hle : ((m - 2 : ℕ∞) : WithTop ℕ∞) ≤ ((m - 1 : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (show m - 2 ≤ m - 1 by rw [← sub_one_sub_one]; exact tsub_le_self)
  have ht1 := (contDiffOn_tangFst hm1 hΩ hz).of_le hle
  have ht2 := (contDiffOn_tangSnd hm1 hΩ hz).of_le hle
  have hD := (contDiffOn_areaFactorSq hm1 hΩ hz).of_le hle
  have hD0 : ∀ p ∈ Ω, areaFactorSq z p ≠ 0 := fun p hp ↦ (hreg p hp).2.ne'
  refine ((hw.sub ((((((contDiffOn_firstFundG hm1 hΩ hz).of_le hle).mul (hw.inner ℝ ht1)).sub
    (((contDiffOn_firstFundF hm1 hΩ hz).of_le hle).mul (hw.inner ℝ ht2))).div
    hD hD0).smul ht1)).sub ((((((contDiffOn_firstFundE hm1 hΩ hz).of_le hle).mul
    (hw.inner ℝ ht2)).sub (((contDiffOn_firstFundF hm1 hΩ hz).of_le hle).mul
    (hw.inner ℝ ht1))).div hD hD0).smul ht2)).congr fun p hp ↦ ?_
  have hc2 : ContDiffAt ℝ 2 z p :=
    (hz.contDiffAt (hΩ.mem_nhds hp)).of_le (WithTop.coe_le_coe.mpr hm)
  rw [TauCeti.secondFundamentalForm_apply, ← heq p hp hc2, starProjection_orth_eq (hreg p hp)]; rfl

theorem contDiffOn_sff11 {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) (hreg : ∀ p ∈ Ω, IsRegularAt z p) :
    ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞) (sff11 z) Ω :=
  contDiffOn_sff_apply hm hΩ hz hreg (contDiffOn_secondDerivFstFst hm hΩ hz)
    fun _ _ hc ↦ secondDerivFstFst_eq_fderiv hc

theorem contDiffOn_sff12 {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) (hreg : ∀ p ∈ Ω, IsRegularAt z p) :
    ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞) (sff12 z) Ω :=
  contDiffOn_sff_apply hm hΩ hz hreg (contDiffOn_secondDerivFstSnd hm hΩ hz)
    fun _ _ hc ↦ secondDerivFstSnd_eq_fderiv hc

theorem contDiffOn_sff22 {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) (hreg : ∀ p ∈ Ω, IsRegularAt z p) :
    ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞) (sff22 z) Ω :=
  contDiffOn_sff_apply hm hΩ hz hreg (contDiffOn_secondDerivSndSnd hm hΩ hz)
    fun _ _ hc ↦ secondDerivSndSnd_eq_fderiv hc

theorem contDiffOn_meanCurvatureVec4 {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) (hreg : ∀ p ∈ Ω, IsRegularAt z p) :
    ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞) (meanCurvatureVec4 z) Ω := by
  have hm1 : 1 ≤ m := le_trans (by decide) hm
  have hle : ((m - 2 : ℕ∞) : WithTop ℕ∞) ≤ ((m - 1 : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (show m - 2 ≤ m - 1 by rw [← sub_one_sub_one]; exact tsub_le_self)
  have hcoef := (contDiffOn_const (c := (1 : ℝ))).div ((contDiffOn_const (c := (2 : ℝ))).mul
    ((contDiffOn_areaFactorSq hm1 hΩ hz).of_le hle)) fun p hp ↦
    mul_ne_zero two_ne_zero (hreg p hp).2.ne'
  have hvec := (((contDiffOn_firstFundG hm1 hΩ hz).of_le hle).smul
    (contDiffOn_sff11 hm hΩ hz hreg)).sub (((contDiffOn_const (c := (2 : ℝ))).mul
    ((contDiffOn_firstFundF hm1 hΩ hz).of_le hle)).smul (contDiffOn_sff12 hm hΩ hz hreg)) |>.add
    (((contDiffOn_firstFundE hm1 hΩ hz).of_le hle).smul (contDiffOn_sff22 hm hΩ hz hreg))
  exact (hcoef.smul hvec).congr fun p hp ↦ by
    rw [meanCurvatureVec4_eq (hreg p hp)
      ((hz.contDiffAt (hΩ.mem_nhds hp)).of_le (WithTop.coe_le_coe.mpr hm))]; rfl

/-- Predicate asserting that `(n₁, n₂)` is an orthonormal pair in the normal space
`(fderiv ℝ z p).rangeᗮ` of `z` at `p`. -/
def IsOrthonormalNormalPair (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) : Prop :=
  n₁ ∈ (fderiv ℝ z p).rangeᗮ ∧ n₂ ∈ (fderiv ℝ z p).rangeᗮ ∧
    ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧ ⟪n₁, n₂⟫ = 0

theorem isOrthonormalNormalPair_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) :
    IsOrthonormalNormalPair z p n₁ n₂ ↔ n₁ ∈ (fderiv ℝ z p).rangeᗮ ∧
      n₂ ∈ (fderiv ℝ z p).rangeᗮ ∧ ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧ ⟪n₁, n₂⟫ = 0 := Iff.rfl

@[simp, grind =] theorem isOrthonormalNormalPair_iff (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) :
    IsOrthonormalNormalPair z p n₁ n₂ ↔ n₁ ∈ (fderiv ℝ z p).rangeᗮ ∧
      n₂ ∈ (fderiv ℝ z p).rangeᗮ ∧ ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧ ⟪n₁, n₂⟫ = 0 := Iff.rfl

theorem IsOrthonormalNormalPair.repr_eq {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} {n₁ n₂ : ℝ⁴}
    (hreg : IsRegularAt z p) (hn : IsOrthonormalNormalPair z p n₁ n₂)
    {w : ℝ⁴} (hw : w ∈ (fderiv ℝ z p).rangeᗮ) : w = ⟪n₁, w⟫ • n₁ + ⟪n₂, w⟫ • n₂ := by
  have hran : Module.finrank ℝ (fderiv ℝ z p).range = 2 := by
    rw [LinearMap.finrank_range_of_inj (isRegularAt_iff_injective_fderiv.mp hreg),
      Module.finrank_prod, Module.finrank_self]
  have h4 : Module.finrank ℝ ℝ⁴ = 4 := finrank_euclideanSpace_fin
  have horth : Module.finrank ℝ (fderiv ℝ z p).rangeᗮ = 2 := by
    have hsum := (fderiv ℝ z p).range.finrank_add_finrank_orthogonal; omega
  let u : Fin 2 → (fderiv ℝ z p).rangeᗮ := ![⟨n₁, hn.1⟩, ⟨n₂, hn.2.1⟩]
  have hu : Orthonormal ℝ u := ⟨fun i ↦ by fin_cases i <;> [exact hn.2.2.1; exact hn.2.2.2.1],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> dsimp [u] <;>
      first | exact absurd rfl hij | exact hn.2.2.2.2 | (rw [real_inner_comm]; exact hn.2.2.2.2)⟩
  let B : OrthonormalBasis (Fin 2) ℝ (fderiv ℝ z p).rangeᗮ :=
    (basisOfOrthonormalOfCardEqFinrank hu (by simp [horth])).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hrep := congrArg Subtype.val (B.sum_repr' ⟨w, hw⟩).symm
  rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, Submodule.coe_inner, Submodule.coe_inner,
    show (B 0 : ℝ⁴) = (u 0 : ℝ⁴) from by
      dsimp [B]; rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank],
    show (B 1 : ℝ⁴) = (u 1 : ℝ⁴) from by
      dsimp [B]; rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]]
    at hrep
  exact hrep

/-- Second fundamental form coefficient `L` of a surface in `ℝ⁴` with respect to `(n₁, n₂)`. -/
def sffL (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) : ℝ :=
  (2 / Real.sqrt (areaFactorSq z p)) *
    (⟪sff11 z p, n₁⟫ * ⟪sff12 z p, n₂⟫ - ⟪sff11 z p, n₂⟫ * ⟪sff12 z p, n₁⟫)

/-- Second fundamental form coefficient `M` of a surface in `ℝ⁴` with respect to `(n₁, n₂)`. -/
def sffM (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) : ℝ :=
  (1 / Real.sqrt (areaFactorSq z p)) *
    (⟪sff11 z p, n₁⟫ * ⟪sff22 z p, n₂⟫ - ⟪sff11 z p, n₂⟫ * ⟪sff22 z p, n₁⟫)

/-- Second fundamental form coefficient `N` of a surface in `ℝ⁴` with respect to `(n₁, n₂)`. -/
def sffN (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) : ℝ :=
  (2 / Real.sqrt (areaFactorSq z p)) *
    (⟪sff12 z p, n₁⟫ * ⟪sff22 z p, n₂⟫ - ⟪sff12 z p, n₂⟫ * ⟪sff22 z p, n₁⟫)

/-- Weingarten determinant invariant `k = (L * N - M ^ 2) / (E * G - F ^ 2)`. -/
def weingartenK (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) : ℝ :=
  (sffL z p n₁ n₂ * sffN z p n₁ n₂ - sffM z p n₁ n₂ ^ 2) / areaFactorSq z p

/-- Normal curvature invariant `ϰ = (E * N - 2 * F * M + G * L) / (2 * (E * G - F ^ 2))`. -/
def normalCurv (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) : ℝ :=
  (firstFundE z p * sffN z p n₁ n₂ - 2 * firstFundF z p * sffM z p n₁ n₂ +
    firstFundG z p * sffL z p n₁ n₂) / (2 * areaFactorSq z p)

theorem sffL_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) :
    sffL z p n₁ n₂ = (2 / Real.sqrt (areaFactorSq z p)) *
      (⟪sff11 z p, n₁⟫ * ⟪sff12 z p, n₂⟫ - ⟪sff11 z p, n₂⟫ * ⟪sff12 z p, n₁⟫) := rfl

theorem sffM_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) :
    sffM z p n₁ n₂ = (1 / Real.sqrt (areaFactorSq z p)) *
      (⟪sff11 z p, n₁⟫ * ⟪sff22 z p, n₂⟫ - ⟪sff11 z p, n₂⟫ * ⟪sff22 z p, n₁⟫) := rfl

theorem sffN_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) :
    sffN z p n₁ n₂ = (2 / Real.sqrt (areaFactorSq z p)) *
      (⟪sff12 z p, n₁⟫ * ⟪sff22 z p, n₂⟫ - ⟪sff12 z p, n₂⟫ * ⟪sff22 z p, n₁⟫) := rfl

theorem weingartenK_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) :
    weingartenK z p n₁ n₂ =
      (sffL z p n₁ n₂ * sffN z p n₁ n₂ - sffM z p n₁ n₂ ^ 2) / areaFactorSq z p := rfl

theorem normalCurv_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) (n₁ n₂ : ℝ⁴) :
    normalCurv z p n₁ n₂ =
      (firstFundE z p * sffN z p n₁ n₂ - 2 * firstFundF z p * sffM z p n₁ n₂ +
        firstFundG z p * sffL z p n₁ n₂) / (2 * areaFactorSq z p) := rfl

theorem normalCurv_sq_sub_weingartenK_eq {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (n₁ n₂ : ℝ⁴)
    (hD : 0 < areaFactorSq z p) :
    4 * firstFundE z p * firstFundG z p * areaFactorSq z p ^ 2 *
        (normalCurv z p n₁ n₂ ^ 2 - weingartenK z p n₁ n₂) =
      (2 * firstFundE z p * firstFundG z p * sffM z p n₁ n₂ - firstFundF z p *
          (firstFundE z p * sffN z p n₁ n₂ + firstFundG z p * sffL z p n₁ n₂)) ^ 2 +
        areaFactorSq z p * (firstFundE z p * sffN z p n₁ n₂ -
          firstFundG z p * sffL z p n₁ n₂) ^ 2 := by
  rw [normalCurv_def, weingartenK_def, areaFactorSq_def]
  rw [areaFactorSq_def] at hD; field_simp [hD.ne']; ring

theorem normalCurv_sq_sub_weingartenK_nonneg {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (n₁ n₂ : ℝ⁴)
    (hD : 0 < areaFactorSq z p) : 0 ≤ normalCurv z p n₁ n₂ ^ 2 - weingartenK z p n₁ n₂ := by
  have hE := firstFundE_pos_of_areaFactorSq_pos hD
  have hG := firstFundG_pos_of_areaFactorSq_pos hD
  have hrhs : 0 ≤ (2 * firstFundE z p * firstFundG z p * sffM z p n₁ n₂ - firstFundF z p *
      (firstFundE z p * sffN z p n₁ n₂ + firstFundG z p * sffL z p n₁ n₂)) ^ 2 +
      areaFactorSq z p * (firstFundE z p * sffN z p n₁ n₂ -
        firstFundG z p * sffL z p n₁ n₂) ^ 2 := by positivity
  rw [← normalCurv_sq_sub_weingartenK_eq n₁ n₂ hD] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs (by positivity)

theorem sffM_eq_zero_iff_exists_linear_comb {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} {n₁ n₂ : ℝ⁴}
    (hreg : IsRegularAt z p) (hn : IsOrthonormalNormalPair z p n₁ n₂) :
    sffM z p n₁ n₂ = 0 ↔
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • sff11 z p + b • sff22 z p = 0 := by
  let u1 := ⟪sff11 z p, n₁⟫; let u2 := ⟪sff11 z p, n₂⟫
  let v1 := ⟪sff22 z p, n₁⟫; let v2 := ⟪sff22 z p, n₂⟫
  have hs11 : sff11 z p = u1 • n₁ + u2 • n₂ := by
    simpa only [u1, u2, real_inner_comm] using hn.repr_eq hreg (sff11_mem_orthogonal z p)
  have hs22 : sff22 z p = v1 • n₁ + v2 • n₂ := by
    simpa only [v1, v2, real_inner_comm] using hn.repr_eq hreg (sff22_mem_orthogonal z p)
  rw [sffM_def, mul_eq_zero]; simp only [one_div, inv_eq_zero, (Real.sqrt_pos.mpr hreg.2).ne',
    false_or]
  refine ⟨fun hdet ↦ ?_, fun ⟨a, b, hab, hlin⟩ ↦ ?_⟩
  · change u1 * v2 - u2 * v1 = 0 at hdet
    by_cases h0 : sff11 z p = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0]⟩
    · have hu : u1 ≠ 0 ∨ u2 ≠ 0 := by
        by_contra h; push Not at h; apply h0; rw [hs11, h.1, h.2, zero_smul, zero_smul, add_zero]
      rcases hu with hu1 | hu2
      · refine ⟨v1, -u1, Or.inr (neg_ne_zero.mpr hu1), ?_⟩
        rw [hs11, hs22]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply]; change v1 * (u1 * n₁ i + u2 * n₂ i) + -u1 * (v1 * n₁ i + v2 * n₂ i) = 0
        linear_combination -(n₂ i) * hdet
      · refine ⟨v2, -u2, Or.inr (neg_ne_zero.mpr hu2), ?_⟩
        rw [hs11, hs22]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply]; change v2 * (u1 * n₁ i + u2 * n₂ i) + -u2 * (v1 * n₁ i + v2 * n₂ i) = 0
        linear_combination (n₁ i) * hdet
  · have hn1 : a * u1 + b * v1 = 0 := by
      simpa [inner_add_left, real_inner_smul_left, u1, v1] using congrArg (⟪·, n₁⟫) hlin
    have hn2 : a * u2 + b * v2 = 0 := by
      simpa [inner_add_left, real_inner_smul_left, u2, v2] using congrArg (⟪·, n₂⟫) hlin
    rcases hab with ha | hb
    · exact (mul_eq_zero.mp (show a * (u1 * v2 - u2 * v1) = 0 by
        linear_combination v2 * hn1 - v1 * hn2)).resolve_left ha
    · exact (mul_eq_zero.mp (show b * (u1 * v2 - u2 * v1) = 0 by
        linear_combination -u2 * hn1 + u1 * hn2)).resolve_left hb

theorem normalCurv_sq_sub_weingartenK_eq_zero_of_meanCurvatureVec4_eq_zero
    {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} {n₁ n₂ : ℝ⁴}
    (hreg : IsRegularAt z p) (hz : ContDiffAt ℝ 2 z p) (hH : meanCurvatureVec4 z p = 0) :
    normalCurv z p n₁ n₂ ^ 2 - weingartenK z p n₁ n₂ = 0 := by
  have hD := hreg.2; have hE := hreg.firstFundE_pos; have hG := hreg.firstFundG_pos
  have hcomb : firstFundG z p • sff11 z p - (2 * firstFundF z p) • sff12 z p +
      firstFundE z p • sff22 z p = 0 :=
    (smul_eq_zero.mp (hH ▸ meanCurvatureVec4_eq hreg hz).symm).resolve_left
      (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hD.ne'))
  have hpair : ∀ k : ℝ⁴, firstFundG z p * ⟪sff11 z p, k⟫ -
      2 * firstFundF z p * ⟪sff12 z p, k⟫ + firstFundE z p * ⟪sff22 z p, k⟫ = 0 := fun k ↦ by
    simpa [inner_add_left, inner_sub_left, real_inner_smul_left, mul_assoc] using
      congrArg (⟪·, k⟫) hcomb
  have hp1 := hpair n₁; have hp2 := hpair n₂
  have hsqrt : Real.sqrt (areaFactorSq z p) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hEN_GL : firstFundE z p * sffN z p n₁ n₂ - firstFundG z p * sffL z p n₁ n₂ = 0 := by
    rw [sffN_def, sffL_def]; field_simp [hsqrt]
    linear_combination 2 * ⟪sff12 z p, n₁⟫ * hp2 - 2 * ⟪sff12 z p, n₂⟫ * hp1
  have hM_rel : 2 * firstFundE z p * firstFundG z p * sffM z p n₁ n₂ -
      firstFundF z p * (firstFundE z p * sffN z p n₁ n₂ +
        firstFundG z p * sffL z p n₁ n₂) = 0 := by
    rw [sffM_def, sffN_def, sffL_def]; field_simp [hsqrt]
    linear_combination -(firstFundE z p * ⟪sff22 z p, n₁⟫ -
      firstFundG z p * ⟪sff11 z p, n₁⟫) * hp2 +
      (firstFundE z p * ⟪sff22 z p, n₂⟫ - firstFundG z p * ⟪sff11 z p, n₂⟫) * hp1
  have heq := normalCurv_sq_sub_weingartenK_eq n₁ n₂ hD; rw [hM_rel, hEN_GL] at heq; norm_num at heq
  rcases heq with ((hE0 | hG0) | hD0) | hres
  · exact absurd hE0 hE.ne'
  · exact absurd hG0 hG.ne'
  · exact absurd hD0 hD.ne'
  · exact hres

private lemma plucker_span2 (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (n₁ n₂ : ℝ⁴) :
    (a₁ * b₂ - a₂ * b₁) • (c₁ • n₁ + c₂ • n₂) - (a₁ * c₂ - a₂ * c₁) • (b₁ • n₁ + b₂ • n₂) +
      (b₁ * c₂ - b₂ * c₁) • (a₁ • n₁ + a₂ • n₂) = 0 := by
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply]; ring

theorem normalCurv_sq_sub_weingartenK_eq_zero_iff {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} {n₁ n₂ : ℝ⁴}
    (hreg : IsRegularAt z p) (hz : ContDiffAt ℝ 2 z p)
    (hn : IsOrthonormalNormalPair z p n₁ n₂) :
    normalCurv z p n₁ n₂ ^ 2 - weingartenK z p n₁ n₂ = 0 ↔
      meanCurvatureVec4 z p = 0 ∨
        (sffL z p n₁ n₂ = 0 ∧ sffM z p n₁ n₂ = 0 ∧ sffN z p n₁ n₂ = 0) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hD := hreg.2; have hE := hreg.firstFundE_pos; have hG := hreg.firstFundG_pos
    have heq := normalCurv_sq_sub_weingartenK_eq n₁ n₂ hD; rw [h0, mul_zero] at heq
    have hsq1 : (2 * firstFundE z p * firstFundG z p * sffM z p n₁ n₂ -
        firstFundF z p * (firstFundE z p * sffN z p n₁ n₂ +
          firstFundG z p * sffL z p n₁ n₂)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (firstFundE z p * sffN z p n₁ n₂ - firstFundG z p * sffL z p n₁ n₂)]
    have hsq2 : areaFactorSq z p * (firstFundE z p * sffN z p n₁ n₂ -
        firstFundG z p * sffL z p n₁ n₂) ^ 2 = 0 := by linarith
    have hEN_GL : firstFundE z p * sffN z p n₁ n₂ = firstFundG z p * sffL z p n₁ n₂ := by
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq2).resolve_left hD.ne')]
    have hEM_FL : firstFundE z p * sffM z p n₁ n₂ = firstFundF z p * sffL z p n₁ n₂ := by
      have hm := sq_eq_zero_iff.mp hsq1
      have h2EG : 2 * firstFundE z p * firstFundG z p * sffM z p n₁ n₂ =
          2 * firstFundF z p * firstFundG z p * sffL z p n₁ n₂ := by
        linear_combination hm + firstFundF z p * hEN_GL
      have h2G := mul_eq_zero.mp (show 2 * firstFundG z p *
        (firstFundE z p * sffM z p n₁ n₂ - firstFundF z p * sffL z p n₁ n₂) = 0 by linarith)
      linarith [h2G.resolve_left (mul_ne_zero two_ne_zero hG.ne')]
    by_cases hL0 : sffL z p n₁ n₂ = 0
    · exact Or.inr ⟨hL0, (mul_eq_zero.mp (by rwa [hL0, mul_zero] at hEM_FL)).resolve_left hE.ne',
        (mul_eq_zero.mp (by rwa [hL0, mul_zero] at hEN_GL)).resolve_left hE.ne'⟩
    · left
      have hplucker := plucker_span2 ⟪n₁, sff11 z p⟫ ⟪n₂, sff11 z p⟫ ⟪n₁, sff12 z p⟫
        ⟪n₂, sff12 z p⟫ ⟪n₁, sff22 z p⟫ ⟪n₂, sff22 z p⟫ n₁ n₂
      rw [← hn.repr_eq hreg (sff11_mem_orthogonal z p),
        ← hn.repr_eq hreg (sff12_mem_orthogonal z p),
        ← hn.repr_eq hreg (sff22_mem_orthogonal z p)] at hplucker
      have hLcomb : sffL z p n₁ n₂ • (firstFundG z p • sff11 z p -
          (2 * firstFundF z p) • sff12 z p + firstFundE z p • sff22 z p) = 0 := by
        have hsc := congrArg ((2 * firstFundE z p / Real.sqrt (areaFactorSq z p)) • ·) hplucker
        rw [smul_zero] at hsc; rw [← hsc]; ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        simp only [sffL_def, sffM_def, sffN_def] at hEN_GL hEM_FL ⊢
        simp only [real_inner_comm n₁, real_inner_comm n₂] at hEN_GL hEM_FL ⊢
        linear_combination -(sff11 z p i) * hEN_GL + (2 * sff12 z p i) * hEM_FL
      rw [meanCurvatureVec4_eq hreg hz, (smul_eq_zero.mp hLcomb).resolve_left hL0, smul_zero]
  · rintro (hH | ⟨hL, hM, hN⟩)
    · exact normalCurv_sq_sub_weingartenK_eq_zero_of_meanCurvatureVec4_eq_zero hreg hz hH
    · simp [normalCurv_def, weingartenK_def, hL, hM, hN]

end SecondFundamentalFormAndWeingarten

/-! ### 3. Principal Parameters and Geometric Frame `{x, y, b, l}` -/

section PrincipalAndGeometricFrame

/-- Predicate asserting that `z` is parametrized by principal lines at `p`: `z` is regular,
`F = 0`, and `σ(z_u, z_u)` and `σ(z_v, z_v)` are linearly dependent. -/
def IsPrincipalAt (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : Prop :=
  IsRegularAt z p ∧ firstFundF z p = 0 ∧
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • sff11 z p + b • sff22 z p = 0

theorem isPrincipalAt_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    IsPrincipalAt z p ↔ IsRegularAt z p ∧ firstFundF z p = 0 ∧
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • sff11 z p + b • sff22 z p = 0 := Iff.rfl

@[simp, grind =] theorem isPrincipalAt_iff (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    IsPrincipalAt z p ↔ IsRegularAt z p ∧ firstFundF z p = 0 ∧
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • sff11 z p + b • sff22 z p = 0 := Iff.rfl

theorem isPrincipalAt_iff_sffM_eq_zero {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} {n₁ n₂ : ℝ⁴}
    (hreg : IsRegularAt z p) (hn : IsOrthonormalNormalPair z p n₁ n₂) :
    IsPrincipalAt z p ↔ firstFundF z p = 0 ∧ sffM z p n₁ n₂ = 0 := by
  rw [isPrincipalAt_iff, and_iff_right hreg, sffM_eq_zero_iff_exists_linear_comb hreg hn]

theorem normalCurv_sq_sub_weingartenK_eq_zero_iff_of_principal
    {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} {n₁ n₂ : ℝ⁴}
    (hp : IsPrincipalAt z p) (hz : ContDiffAt ℝ 2 z p) (hn : IsOrthonormalNormalPair z p n₁ n₂)
    (hLN : sffL z p n₁ n₂ ≠ 0 ∨ sffN z p n₁ n₂ ≠ 0) :
    normalCurv z p n₁ n₂ ^ 2 - weingartenK z p n₁ n₂ = 0 ↔ meanCurvatureVec4 z p = 0 := by
  rw [normalCurv_sq_sub_weingartenK_eq_zero_iff hp.1 hz hn]
  exact ⟨fun h ↦ h.resolve_right fun ⟨hL, _, hN⟩ ↦ hLN.elim (· hL) (· hN), Or.inl⟩

/-- Predicate asserting that `z` is regular and has nonvanishing mean curvature vector at `p`. -/
def IsNowhereMinimalAt (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : Prop :=
  IsRegularAt z p ∧ meanCurvatureVec4 z p ≠ 0

theorem isNowhereMinimalAt_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    IsNowhereMinimalAt z p ↔ IsRegularAt z p ∧ meanCurvatureVec4 z p ≠ 0 := Iff.rfl

@[simp, grind =] theorem isNowhereMinimalAt_iff (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    IsNowhereMinimalAt z p ↔ IsRegularAt z p ∧ meanCurvatureVec4 z p ≠ 0 := Iff.rfl

theorem isNowhereMinimalAt_of_weingarten_pos {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} {n₁ n₂ : ℝ⁴}
    (hreg : IsRegularAt z p) (hz : ContDiffAt ℝ 2 z p)
    (hpos : 0 < normalCurv z p n₁ n₂ ^ 2 - weingartenK z p n₁ n₂) : IsNowhereMinimalAt z p :=
  ⟨hreg, fun hH ↦ by
    rw [normalCurv_sq_sub_weingartenK_eq_zero_of_meanCurvatureVec4_eq_zero hreg hz hH] at hpos
    exact lt_irrefl 0 hpos⟩

/-- First unit tangent vector `x = z_u / √E` of the geometric frame. -/
def geomX (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ := (Real.sqrt (firstFundE z p))⁻¹ • tangFst z p

/-- Second unit tangent vector `y = z_v / √G` of the geometric frame. -/
def geomY (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ := (Real.sqrt (firstFundG z p))⁻¹ • tangSnd z p

/-- First unit normal vector `b = H / ‖H‖` of the geometric frame. -/
def geomB (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ :=
  ‖meanCurvatureVec4 z p‖⁻¹ • meanCurvatureVec4 z p

/-- Second unit normal vector `l = cross4 x y b` completing `{x, y, b, l}` to a positively
oriented orthonormal frame. -/
def geomL (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) : ℝ⁴ := cross4 (geomX z p) (geomY z p) (geomB z p)

theorem geomX_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    geomX z p = (Real.sqrt (firstFundE z p))⁻¹ • tangFst z p := rfl

theorem geomY_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    geomY z p = (Real.sqrt (firstFundG z p))⁻¹ • tangSnd z p := rfl

theorem geomB_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    geomB z p = ‖meanCurvatureVec4 z p‖⁻¹ • meanCurvatureVec4 z p := rfl

theorem geomL_def (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    geomL z p = cross4 (geomX z p) (geomY z p) (geomB z p) := rfl

theorem norm_geomX {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hE : 0 < firstFundE z p) : ‖geomX z p‖ = 1 := by
  rw [geomX_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    ← Real.sqrt_sq (norm_nonneg (tangFst z p)), ← firstFundE_eq_norm_sq,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hE).ne']

theorem norm_geomY {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hG : 0 < firstFundG z p) : ‖geomY z p‖ = 1 := by
  rw [geomY_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    ← Real.sqrt_sq (norm_nonneg (tangSnd z p)), ← firstFundG_eq_norm_sq,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hG).ne']

theorem norm_geomB {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hH : meanCurvatureVec4 z p ≠ 0) :
    ‖geomB z p‖ = 1 := norm_smul_inv_norm hH

theorem inner_geomX_geomY {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hF : firstFundF z p = 0) :
    ⟪geomX z p, geomY z p⟫ = 0 := by
  rw [geomX_def, geomY_def, real_inner_smul_left, real_inner_smul_right,
    show ⟪tangFst z p, tangSnd z p⟫ = firstFundF z p from rfl, hF, mul_zero, mul_zero]

theorem inner_geomX_geomB {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hd : DifferentiableAt ℝ z p) :
    ⟪geomX z p, geomB z p⟫ = 0 := by
  have hmem := (mem_orthogonal_range_fderiv_iff hd _).mp (meanCurvatureVec4_mem_orthogonal z p)
  rw [geomX_def, geomB_def, real_inner_smul_left, real_inner_smul_right, real_inner_comm, hmem.1]
  simp

theorem inner_geomY_geomB {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} (hd : DifferentiableAt ℝ z p) :
    ⟪geomY z p, geomB z p⟫ = 0 := by
  have hmem := (mem_orthogonal_range_fderiv_iff hd _).mp (meanCurvatureVec4_mem_orthogonal z p)
  rw [geomY_def, geomB_def, real_inner_smul_left, real_inner_smul_right, real_inner_comm, hmem.2]
  simp

@[simp] theorem inner_geomX_geomL (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    ⟪geomX z p, geomL z p⟫ = 0 := inner_zero_cross4 _ _ _

@[simp] theorem inner_geomY_geomL (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    ⟪geomY z p, geomL z p⟫ = 0 := inner_one_cross4 _ _ _

@[simp] theorem inner_geomB_geomL (z : ℝ × ℝ → ℝ⁴) (p : ℝ × ℝ) :
    ⟪geomB z p, geomL z p⟫ = 0 := inner_two_cross4 _ _ _

/-- When `z` is nowhere minimal at `p` and `F = 0`, `{geomX, geomY, geomB, geomL}` is a
positively oriented orthonormal frame (`det4 x y b l = 1`). -/
theorem geomFrame_orthonormal_and_det4 {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ}
    (hnm : IsNowhereMinimalAt z p) (hF : firstFundF z p = 0) :
    Orthonormal ℝ ![geomX z p, geomY z p, geomB z p, geomL z p] ∧
      det4 (geomX z p) (geomY z p) (geomB z p) (geomL z p) = 1 := by
  have hxy := inner_geomX_geomY hF
  have hxb := inner_geomX_geomB hnm.1.1; have hyb := inner_geomY_geomB hnm.1.1
  have h3 : Orthonormal ℝ ![geomX z p, geomY z p, geomB z p] := ⟨fun i ↦ by
    fin_cases i <;> [exact norm_geomX hnm.1.firstFundE_pos;
      exact norm_geomY hnm.1.firstFundG_pos; exact norm_geomB hnm.2],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> dsimp <;> first
      | exact absurd rfl hij | exact hxy | exact hxb | exact hyb
      | (rw [real_inner_comm]; exact hxy) | (rw [real_inner_comm]; exact hxb)
      | (rw [real_inner_comm]; exact hyb)⟩
  exact ⟨orthonormal_cross4 h3, det4_cross4_eq_one h3⟩

theorem isOrthonormalNormalPair_geomB_geomL {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ}
    (hnm : IsNowhereMinimalAt z p) (hF : firstFundF z p = 0) :
    IsOrthonormalNormalPair z p (geomB z p) (geomL z p) := by
  refine ⟨Submodule.smul_mem _ _ (meanCurvatureVec4_mem_orthogonal z p), ?_,
    norm_geomB hnm.2, (geomFrame_orthonormal_and_det4 hnm hF).1.1 3, inner_geomB_geomL z p⟩
  rw [mem_orthogonal_range_fderiv_iff hnm.1.1]
  refine ⟨?_, ?_⟩
  · rw [show tangFst z p = Real.sqrt (firstFundE z p) • geomX z p by
      rw [geomX_def, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hnm.1.firstFundE_pos).ne',
        one_smul], real_inner_smul_right, real_inner_comm, inner_geomX_geomL, mul_zero]
  · rw [show tangSnd z p = Real.sqrt (firstFundG z p) • geomY z p by
      rw [geomY_def, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hnm.1.firstFundG_pos).ne',
        one_smul], real_inner_smul_right, real_inner_comm, inner_geomY_geomL, mul_zero]

theorem contDiffOn_geomX {m : ℕ∞} (hm : 1 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) (hreg : ∀ p ∈ Ω, IsRegularAt z p) :
    ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (geomX z) Ω :=
  (((contDiffOn_firstFundE hm hΩ hz).sqrt fun p hp ↦ (hreg p hp).firstFundE_pos.ne').inv
    fun p hp ↦ (Real.sqrt_pos.mpr (hreg p hp).firstFundE_pos).ne').smul
    (contDiffOn_tangFst hm hΩ hz)

theorem contDiffOn_geomY {m : ℕ∞} (hm : 1 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω) (hreg : ∀ p ∈ Ω, IsRegularAt z p) :
    ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (geomY z) Ω :=
  (((contDiffOn_firstFundG hm hΩ hz).sqrt fun p hp ↦ (hreg p hp).firstFundG_pos.ne').inv
    fun p hp ↦ (Real.sqrt_pos.mpr (hreg p hp).firstFundG_pos).ne').smul
    (contDiffOn_tangSnd hm hΩ hz)

theorem contDiffOn_geomB {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω)
    (hnm : ∀ p ∈ Ω, IsNowhereMinimalAt z p) :
    ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞) (geomB z) Ω :=
  (((contDiffOn_meanCurvatureVec4 hm hΩ hz fun p hp ↦ (hnm p hp).1).norm ℝ
    fun p hp ↦ (hnm p hp).2).inv fun p hp ↦ norm_ne_zero_iff.mpr (hnm p hp).2).smul
    (contDiffOn_meanCurvatureVec4 hm hΩ hz fun p hp ↦ (hnm p hp).1)

theorem contDiffOn_geomL {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω)
    (hnm : ∀ p ∈ Ω, IsNowhereMinimalAt z p) :
    ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞) (geomL z) Ω := by
  have hm1 : 1 ≤ m := le_trans (by decide) hm
  have hle : ((m - 2 : ℕ∞) : WithTop ℕ∞) ≤ ((m - 1 : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (show m - 2 ≤ m - 1 by rw [← sub_one_sub_one]; exact tsub_le_self)
  exact contDiffOn_cross4 ((contDiffOn_geomX hm1 hΩ hz fun p hp ↦ (hnm p hp).1).of_le hle)
    ((contDiffOn_geomY hm1 hΩ hz fun p hp ↦ (hnm p hp).1).of_le hle) (contDiffOn_geomB hm hΩ hz hnm)

theorem contDiffOn_geomFrame {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z Ω)
    (hnm : ∀ p ∈ Ω, IsNowhereMinimalAt z p) :
    ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (geomX z) Ω ∧
      ContDiffOn ℝ ((m - 1 : ℕ∞) : WithTop ℕ∞) (geomY z) Ω ∧
      ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞) (geomB z) Ω ∧
      ContDiffOn ℝ ((m - 2 : ℕ∞) : WithTop ℕ∞) (geomL z) Ω :=
  ⟨contDiffOn_geomX (le_trans (by decide) hm) hΩ hz fun p hp ↦ (hnm p hp).1,
    contDiffOn_geomY (le_trans (by decide) hm) hΩ hz fun p hp ↦ (hnm p hp).1,
    contDiffOn_geomB hm hΩ hz hnm, contDiffOn_geomL hm hΩ hz hnm⟩

theorem contDiffOn_geomFrame_infty {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {z : ℝ × ℝ → ℝ⁴} (hz : ContDiffOn ℝ ∞ z Ω) (hnm : ∀ p ∈ Ω, IsNowhereMinimalAt z p) :
    ContDiffOn ℝ ∞ (geomX z) Ω ∧ ContDiffOn ℝ ∞ (geomY z) Ω ∧
      ContDiffOn ℝ ∞ (geomB z) Ω ∧ ContDiffOn ℝ ∞ (geomL z) Ω := by
  simpa using contDiffOn_geomFrame (m := ⊤) le_top hΩ hz hnm

end PrincipalAndGeometricFrame

/-! ### 4. Concrete Positive and Negative Witnesses on `ℝ × ℝ → ℝ⁴` -/

section Witnesses

private lemma contDiff_toLp4 {n : WithTop ℕ∞} {f₀ f₁ f₂ f₃ : ℝ × ℝ → ℝ}
    (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁)
    (h₂ : ContDiff ℝ n f₂) (h₃ : ContDiff ℝ n f₃) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ toLp 2 ![f₀ p, f₁ p, f₂ p, f₃ p]) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun j ↦ by fin_cases j <;> [exact h₀; exact h₁; exact h₂; exact h₃])

private lemma deriv_toLp4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {a₀ a₁ a₂ a₃ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t)
    (h₂ : HasDerivAt f₂ a₂ t) (h₃ : HasDerivAt f₃ a₃ t) :
    deriv (fun x ↦ toLp 2 ![f₀ x, f₁ x, f₂ x, f₃ x]) t = toLp 2 ![a₀, a₁, a₂, a₃] := by
  let e0 : ℝ⁴ := EuclideanSpace.single 0 1; let e1 : ℝ⁴ := EuclideanSpace.single 1 1
  let e2 : ℝ⁴ := EuclideanSpace.single 2 1; let e3 : ℝ⁴ := EuclideanSpace.single 3 1
  rw [show (fun x ↦ toLp 2 ![f₀ x, f₁ x, f₂ x, f₃ x]) =
      fun x ↦ f₀ x • e0 + f₁ x • e1 + f₂ x • e2 + f₃ x • e3 by
    funext x; ext k; fin_cases k <;> simp [e0, e1, e2, e3],
    show toLp 2 ![a₀, a₁, a₂, a₃] = a₀ • e0 + a₁ • e1 + a₂ • e2 + a₃ • e3 by
    ext k; fin_cases k <;> simp [e0, e1, e2, e3]]
  exact (((h₀.smul_const e0).add (h₁.smul_const e1)).add (h₂.smul_const e2)).add
    (h₃.smul_const e3) |>.deriv

private lemma inner_toLp4 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    ⟪toLp 2 ![a₀, a₁, a₂, a₃], toLp 2 ![b₀, b₁, b₂, b₃]⟫ =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]; ring

private lemma sff_eq_self_of_orth {z : ℝ × ℝ → ℝ⁴} {p : ℝ × ℝ} {v s : ℝ⁴}
    (hvs : v = s - (⟪s, tangFst z p⟫ / firstFundE z p) • tangFst z p -
      (⟪s, tangSnd z p⟫ / firstFundG z p) • tangSnd z p)
    (h1 : ⟪s, tangFst z p⟫ = 0) (h2 : ⟪s, tangSnd z p⟫ = 0) : v = s := by simp [hvs, h1, h2]

/-- Rotational Chen surface `(u, v) ↦ (sin u cos v, cos u sin v, 1 - cos u cos v, sin u sin v)`
in `ℝ⁴`. -/
def chenSurface (p : ℝ × ℝ) : ℝ⁴ :=
  toLp 2 ![Real.sin p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2,
    1 - Real.cos p.1 * Real.cos p.2, Real.sin p.1 * Real.sin p.2]

theorem contDiff_chenSurface {n : WithTop ℕ∞} : ContDiff ℝ n chenSurface :=
  contDiff_toLp4 (contDiff_fst.sin.mul contDiff_snd.cos) (contDiff_fst.cos.mul contDiff_snd.sin)
    (contDiff_const.sub (contDiff_fst.cos.mul contDiff_snd.cos))
    (contDiff_fst.sin.mul contDiff_snd.sin)

theorem tangFst_chenSurface (p : ℝ × ℝ) : tangFst chenSurface p =
    toLp 2 ![Real.cos p.1 * Real.cos p.2, -Real.sin p.1 * Real.sin p.2,
      Real.sin p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2] := by
  rw [tangFst_def, partialFst_def]; simpa [chenSurface, neg_mul] using deriv_toLp4
    ((Real.hasDerivAt_sin p.1).mul_const (Real.cos p.2))
    ((Real.hasDerivAt_cos p.1).mul_const (Real.sin p.2))
    ((hasDerivAt_const p.1 1).sub ((Real.hasDerivAt_cos p.1).mul_const (Real.cos p.2)))
    ((Real.hasDerivAt_sin p.1).mul_const (Real.sin p.2))

theorem tangSnd_chenSurface (p : ℝ × ℝ) : tangSnd chenSurface p =
    toLp 2 ![-Real.sin p.1 * Real.sin p.2, Real.cos p.1 * Real.cos p.2,
      Real.cos p.1 * Real.sin p.2, Real.sin p.1 * Real.cos p.2] := by
  rw [tangSnd_def, partialSnd_def]; simpa [chenSurface, mul_neg, neg_mul] using deriv_toLp4
    ((Real.hasDerivAt_cos p.2).const_mul (Real.sin p.1))
    ((Real.hasDerivAt_sin p.2).const_mul (Real.cos p.1))
    ((hasDerivAt_const p.2 1).sub ((Real.hasDerivAt_cos p.2).const_mul (Real.cos p.1)))
    ((Real.hasDerivAt_sin p.2).const_mul (Real.sin p.1))

theorem firstFundE_chenSurface (p : ℝ × ℝ) : firstFundE chenSurface p = 1 := by
  rw [firstFundE_def, tangFst_chenSurface, inner_toLp4]
  nlinarith [Real.sin_sq_add_cos_sq p.1, Real.sin_sq_add_cos_sq p.2]

theorem firstFundF_chenSurface (p : ℝ × ℝ) : firstFundF chenSurface p = 0 := by
  rw [firstFundF_def, tangFst_chenSurface, tangSnd_chenSurface, inner_toLp4]; ring

theorem firstFundG_chenSurface (p : ℝ × ℝ) : firstFundG chenSurface p = 1 := by
  rw [firstFundG_def, tangSnd_chenSurface, inner_toLp4]
  nlinarith [Real.sin_sq_add_cos_sq p.1, Real.sin_sq_add_cos_sq p.2]

private lemma sff_chenSurface (p : ℝ × ℝ) :
    secondDerivFstFst chenSurface p = toLp 2 ![-Real.sin p.1 * Real.cos p.2,
      -Real.cos p.1 * Real.sin p.2, Real.cos p.1 * Real.cos p.2, -Real.sin p.1 * Real.sin p.2] ∧
    sff11 chenSurface p = secondDerivFstFst chenSurface p ∧
    sff22 chenSurface p = secondDerivFstFst chenSurface p := by
  have h11 : secondDerivFstFst chenSurface p = toLp 2 ![-Real.sin p.1 * Real.cos p.2,
      -Real.cos p.1 * Real.sin p.2, Real.cos p.1 * Real.cos p.2,
      -Real.sin p.1 * Real.sin p.2] := by
    rw [secondDerivFstFst_def, partialFst_def, show (fun x ↦ partialFst chenSurface (x, p.2)) = _
      from funext fun x ↦ tangFst_chenSurface (x, p.2)]
    simpa [neg_mul] using deriv_toLp4 ((Real.hasDerivAt_cos p.1).mul_const (Real.cos p.2))
      (((Real.hasDerivAt_sin p.1).neg).mul_const (Real.sin p.2))
      ((Real.hasDerivAt_sin p.1).mul_const (Real.cos p.2))
      ((Real.hasDerivAt_cos p.1).mul_const (Real.sin p.2))
  have h22 : secondDerivSndSnd chenSurface p = secondDerivFstFst chenSurface p := by
    rw [secondDerivSndSnd_def, partialSnd_def, h11, show (fun y ↦ partialSnd chenSurface (p.1, y)) =
      _ from funext fun y ↦ tangSnd_chenSurface (p.1, y),
      deriv_toLp4 ((Real.hasDerivAt_sin p.2).const_mul (-Real.sin p.1))
        ((Real.hasDerivAt_cos p.2).const_mul (Real.cos p.1))
        ((Real.hasDerivAt_sin p.2).const_mul (Real.cos p.1))
        ((Real.hasDerivAt_cos p.2).const_mul (Real.sin p.1))]
    ext k; fin_cases k <;> simp [mul_comm, neg_mul]
  have hE : 0 < firstFundE chenSurface p := by rw [firstFundE_chenSurface]; exact zero_lt_one
  have hG : 0 < firstFundG chenSurface p := by rw [firstFundG_chenSurface]; exact zero_lt_one
  exact ⟨h11, sff_eq_self_of_orth (sff11_eq_of_orthogonal contDiff_chenSurface.contDiffAt
    (firstFundF_chenSurface p) hE hG) (by rw [h11, tangFst_chenSurface, inner_toLp4]; ring)
    (by rw [h11, tangSnd_chenSurface, inner_toLp4]; ring),
    (sff_eq_self_of_orth (sff22_eq_of_orthogonal contDiff_chenSurface.contDiffAt
      (firstFundF_chenSurface p) hE hG) (by rw [h22, h11, tangFst_chenSurface, inner_toLp4]; ring)
      (by rw [h22, h11, tangSnd_chenSurface, inner_toLp4]; ring)).trans h22⟩

theorem meanCurvatureVec4_chenSurface (p : ℝ × ℝ) :
    meanCurvatureVec4 chenSurface p = secondDerivFstFst chenSurface p := by
  rw [meanCurvatureVec4_eq_of_orthogonal contDiff_chenSurface.contDiffAt (firstFundF_chenSurface p)
    (by rw [firstFundE_chenSurface]; exact zero_lt_one)
    (by rw [firstFundG_chenSurface]; exact zero_lt_one), firstFundE_chenSurface,
    firstFundG_chenSurface, (sff_chenSurface p).2.1, (sff_chenSurface p).2.2, inv_one, one_smul,
    ← two_smul ℝ, smul_smul]; norm_num

theorem isRegularAt_isPrincipalAt_isNowhereMinimalAt_chenSurface (p : ℝ × ℝ) :
    IsRegularAt chenSurface p ∧ IsPrincipalAt chenSurface p ∧ IsNowhereMinimalAt chenSurface p ∧
      Orthonormal ℝ ![geomX chenSurface p, geomY chenSurface p,
        geomB chenSurface p, geomL chenSurface p] ∧
      det4 (geomX chenSurface p) (geomY chenSurface p)
        (geomB chenSurface p) (geomL chenSurface p) = 1 := by
  have hreg : IsRegularAt chenSurface p :=
    ⟨(contDiff_chenSurface (n := 2)).differentiable (by norm_num) p,
      by rw [areaFactorSq_def, firstFundE_chenSurface, firstFundF_chenSurface,
        firstFundG_chenSurface]; norm_num⟩
  have hnorm_sq : ‖meanCurvatureVec4 chenSurface p‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, meanCurvatureVec4_chenSurface, (sff_chenSurface p).1,
      inner_toLp4]; nlinarith [Real.sin_sq_add_cos_sq p.1, Real.sin_sq_add_cos_sq p.2]
  have hnm : IsNowhereMinimalAt chenSurface p := ⟨hreg, fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq; norm_num at hnorm_sq⟩
  exact ⟨hreg, ⟨hreg, firstFundF_chenSurface p, 1, -1, Or.inl one_ne_zero, by
    rw [(sff_chenSurface p).2.1, (sff_chenSurface p).2.2, one_smul, neg_one_smul, add_neg_cancel]⟩,
    hnm, geomFrame_orthonormal_and_det4 hnm (firstFundF_chenSurface p)⟩

theorem weingarten_chenSurface_zero :
    weingartenK chenSurface (0, 0) (geomB chenSurface (0, 0)) (geomL chenSurface (0, 0)) = -4 ∧
      normalCurv chenSurface (0, 0) (geomB chenSurface (0, 0)) (geomL chenSurface (0, 0)) = 0 := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hH0 : meanCurvatureVec4 chenSurface (0, 0) = e 2 := by
    rw [meanCurvatureVec4_chenSurface, (sff_chenSurface (0, 0)).1]
    ext k; fin_cases k <;> simp [e, EuclideanSpace.basisFun_apply]
  have hb : geomB chenSurface (0, 0) = e 2 := by
    rw [geomB_def, hH0, e.orthonormal.1 2, inv_one, one_smul]
  have hl : geomL chenSurface (0, 0) = e 3 := by
    rw [geomL_def, show geomX chenSurface (0, 0) = e 0 by
      rw [geomX_def, firstFundE_chenSurface, tangFst_chenSurface]
      ext k; fin_cases k <;> simp [e, EuclideanSpace.basisFun_apply],
      show geomY chenSurface (0, 0) = e 1 by
        rw [geomY_def, firstFundG_chenSurface, tangSnd_chenSurface]
        ext k; fin_cases k <;> simp [e, EuclideanSpace.basisFun_apply], hb, cross4_basisFun]
  have h12_0 : secondDerivFstSnd chenSurface (0, 0) = e 3 := by
    rw [secondDerivFstSnd_def, partialFst_def,
      show (fun x ↦ partialSnd chenSurface (x, (0 : ℝ))) = fun x ↦ toLp 2 ![0, Real.cos x, 0,
        Real.sin x] from funext fun x ↦ by rw [← tangSnd_def, tangSnd_chenSurface]; simp,
      deriv_toLp4 (hasDerivAt_const (0 : ℝ) 0) (Real.hasDerivAt_cos 0)
        (hasDerivAt_const (0 : ℝ) 0) (Real.hasDerivAt_sin 0)]
    ext k; fin_cases k <;> simp [e, EuclideanSpace.basisFun_apply]
  have hs12 : sff12 chenSurface (0, 0) = e 3 := by
    rw [sff_eq_self_of_orth (sff12_eq_of_orthogonal contDiff_chenSurface.contDiffAt
      (firstFundF_chenSurface _) (by rw [firstFundE_chenSurface]; exact zero_lt_one)
      (by rw [firstFundG_chenSurface]; exact zero_lt_one))
      (by rw [h12_0, tangFst_chenSurface, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, Fin.sum_univ_four]; simp [e, EuclideanSpace.basisFun_apply])
      (by rw [h12_0, tangSnd_chenSurface, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, Fin.sum_univ_four]; simp [e, EuclideanSpace.basisFun_apply]), h12_0]
  rw [weingartenK_def, normalCurv_def, sffL_def, sffM_def, sffN_def, hb, hl,
    (sff_chenSurface (0, 0)).2.1, (sff_chenSurface (0, 0)).2.2, ← meanCurvatureVec4_chenSurface,
    hH0, hs12, areaFactorSq_def, firstFundE_chenSurface, firstFundF_chenSurface,
    firstFundG_chenSurface, real_inner_self_eq_norm_sq, e.orthonormal.1 2,
    real_inner_self_eq_norm_sq, e.orthonormal.1 3, e.orthonormal.2 (by decide),
    e.orthonormal.2 (by decide)]; norm_num

private def quadSurf4 (a b c : ℝ) (p : ℝ × ℝ) : ℝ⁴ :=
  toLp 2 ![p.1, p.2, a * p.1 ^ 2 + b * p.2 ^ 2, c * p.1 * p.2]

private lemma quadSurf4_invariants (a b c : ℝ) :
    IsRegularAt (quadSurf4 a b c) (0, 0) ∧ firstFundF (quadSurf4 a b c) (0, 0) = 0 ∧
    sff11 (quadSurf4 a b c) (0, 0) = toLp 2 ![0, 0, 2 * a, 0] ∧
    sff12 (quadSurf4 a b c) (0, 0) = toLp 2 ![0, 0, 0, c] ∧
    sff22 (quadSurf4 a b c) (0, 0) = toLp 2 ![0, 0, 2 * b, 0] ∧
    meanCurvatureVec4 (quadSurf4 a b c) (0, 0) = toLp 2 ![0, 0, a + b, 0] := by
  have hcd : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n (quadSurf4 a b c) :=
    contDiff_toLp4 contDiff_fst contDiff_snd
      ((contDiff_const.mul (contDiff_fst.pow 2)).add (contDiff_const.mul (contDiff_snd.pow 2)))
      ((contDiff_const.mul contDiff_fst).mul contDiff_snd)
  have htf : ∀ q, tangFst (quadSurf4 a b c) q = toLp 2 ![1, 0, 2 * a * q.1, c * q.2] := fun q ↦ by
    rw [tangFst_def, partialFst_def]; simpa [quadSurf4, mul_comm, mul_assoc, mul_left_comm] using
      deriv_toLp4 (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2)
        (((hasDerivAt_pow 2 q.1).const_mul a).add (hasDerivAt_const q.1 (b * q.2 ^ 2)))
        (((hasDerivAt_id q.1).const_mul c).mul_const q.2)
  have hts : ∀ q, tangSnd (quadSurf4 a b c) q = toLp 2 ![0, 1, 2 * b * q.2, c * q.1] := fun q ↦ by
    rw [tangSnd_def, partialSnd_def]; simpa [quadSurf4, mul_comm, mul_assoc, mul_left_comm] using
      deriv_toLp4 (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2)
        ((hasDerivAt_const q.2 (a * q.1 ^ 2)).add ((hasDerivAt_pow 2 q.2).const_mul b))
        ((hasDerivAt_id q.2).const_mul (c * q.1))
  have hE : firstFundE (quadSurf4 a b c) (0, 0) = 1 := by
    rw [firstFundE_def, htf, inner_toLp4]; norm_num
  have hF : firstFundF (quadSurf4 a b c) (0, 0) = 0 := by
    rw [firstFundF_def, htf, hts, inner_toLp4]; norm_num
  have hG : firstFundG (quadSurf4 a b c) (0, 0) = 1 := by
    rw [firstFundG_def, hts, inner_toLp4]; norm_num
  have hE1 : 0 < firstFundE (quadSurf4 a b c) (0, 0) := by rw [hE]; exact zero_lt_one
  have hG1 : 0 < firstFundG (quadSurf4 a b c) (0, 0) := by rw [hG]; exact zero_lt_one
  have hs11 : sff11 (quadSurf4 a b c) (0, 0) = toLp 2 ![0, 0, 2 * a, 0] := by
    have h11 : secondDerivFstFst (quadSurf4 a b c) (0, 0) = toLp 2 ![0, 0, 2 * a, 0] := by
      rw [secondDerivFstFst_def, partialFst_def, show (fun x ↦ partialFst (quadSurf4 a b c) (x, 0))
        = fun x ↦ toLp 2 ![1, 0, 2 * a * x, 0] from funext fun x ↦ by
          rw [← tangFst_def]; simpa using htf (x, 0)]
      simpa using deriv_toLp4 (hasDerivAt_const (0 : ℝ) 1) (hasDerivAt_const (0 : ℝ) 0)
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * a)) (hasDerivAt_const (0 : ℝ) 0)
    rw [sff_eq_self_of_orth (sff11_eq_of_orthogonal hcd.contDiffAt hF hE1 hG1)
      (by rw [h11, htf, inner_toLp4]; norm_num) (by rw [h11, hts, inner_toLp4]; norm_num), h11]
  have hs12 : sff12 (quadSurf4 a b c) (0, 0) = toLp 2 ![0, 0, 0, c] := by
    have h12 : secondDerivFstSnd (quadSurf4 a b c) (0, 0) = toLp 2 ![0, 0, 0, c] := by
      rw [secondDerivFstSnd_def, partialFst_def, show (fun x ↦ partialSnd (quadSurf4 a b c) (x, 0))
        = fun x ↦ toLp 2 ![0, 1, 0, c * x] from funext fun x ↦ by
          rw [← tangSnd_def]; simpa using hts (x, 0)]
      simpa using deriv_toLp4 (hasDerivAt_const (0 : ℝ) 0) (hasDerivAt_const (0 : ℝ) 1)
        (hasDerivAt_const (0 : ℝ) 0) ((hasDerivAt_id (0 : ℝ)).const_mul c)
    rw [sff_eq_self_of_orth (sff12_eq_of_orthogonal hcd.contDiffAt hF hE1 hG1)
      (by rw [h12, htf, inner_toLp4]; norm_num) (by rw [h12, hts, inner_toLp4]; norm_num), h12]
  have hs22 : sff22 (quadSurf4 a b c) (0, 0) = toLp 2 ![0, 0, 2 * b, 0] := by
    have h22 : secondDerivSndSnd (quadSurf4 a b c) (0, 0) = toLp 2 ![0, 0, 2 * b, 0] := by
      rw [secondDerivSndSnd_def, partialSnd_def, show (fun y ↦ partialSnd (quadSurf4 a b c) (0, y))
        = fun y ↦ toLp 2 ![0, 1, 2 * b * y, 0] from funext fun y ↦ by
          rw [← tangSnd_def]; simpa using hts (0, y)]
      simpa using deriv_toLp4 (hasDerivAt_const (0 : ℝ) 0) (hasDerivAt_const (0 : ℝ) 1)
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * b)) (hasDerivAt_const (0 : ℝ) 0)
    rw [sff_eq_self_of_orth (sff22_eq_of_orthogonal hcd.contDiffAt hF hE1 hG1)
      (by rw [h22, htf, inner_toLp4]; norm_num) (by rw [h22, hts, inner_toLp4]; norm_num), h22]
  have hH : meanCurvatureVec4 (quadSurf4 a b c) (0, 0) = toLp 2 ![0, 0, a + b, 0] := by
    rw [meanCurvatureVec4_eq_of_orthogonal hcd.contDiffAt hF hE1 hG1, hE, hG, hs11, hs22, inv_one,
      one_smul]; ext k; fin_cases k <;> simp
  exact ⟨⟨(hcd (n := 2)).differentiable (by norm_num) (0, 0),
    by rw [areaFactorSq_def, hE, hF, hG]; norm_num⟩, hF, hs11, hs12, hs22, hH⟩

/-- Coordinate plane `(u, v) ↦ (u, v, 0, 0)` in `ℝ⁴`. -/
def planarSurface4 (p : ℝ × ℝ) : ℝ⁴ := toLp 2 ![p.1, p.2, 0, 0]

theorem planarSurface4_witness_zero :
    IsRegularAt planarSurface4 (0, 0) ∧ IsPrincipalAt planarSurface4 (0, 0) ∧
      meanCurvatureVec4 planarSurface4 (0, 0) = 0 ∧ ¬ IsNowhereMinimalAt planarSurface4 (0, 0) := by
  have heq : planarSurface4 = quadSurf4 0 0 0 := by funext p; simp [planarSurface4, quadSurf4]
  obtain ⟨hreg, hF, hs11, _, _, hH⟩ := quadSurf4_invariants 0 0 0; rw [← heq] at hreg hF hs11 hH
  have hH0 : meanCurvatureVec4 planarSurface4 (0, 0) = 0 := by rw [hH]; ext k; fin_cases k <;> simp
  exact ⟨hreg, ⟨hreg, hF, 1, 0, Or.inl one_ne_zero, by simp [hs11]⟩, hH0, fun hnm ↦ hnm.2 hH0⟩

/-- Minimal saddle surface `(u, v) ↦ (u, v, u^2 - v^2, 2 u v)` in `ℝ⁴`. -/
def minimalSaddle4 (p : ℝ × ℝ) : ℝ⁴ := toLp 2 ![p.1, p.2, p.1 ^ 2 - p.2 ^ 2, 2 * p.1 * p.2]

theorem minimalSaddle4_witness_zero :
    IsRegularAt minimalSaddle4 (0, 0) ∧ sff11 minimalSaddle4 (0, 0) ≠ 0 ∧
      meanCurvatureVec4 minimalSaddle4 (0, 0) = 0 ∧ ¬ IsNowhereMinimalAt minimalSaddle4 (0, 0) := by
  have heq : minimalSaddle4 = quadSurf4 1 (-1) 2 := by
    funext p; simp [minimalSaddle4, quadSurf4, sub_eq_add_neg, mul_assoc]
  obtain ⟨hreg, _, hs11, _, _, hH⟩ := quadSurf4_invariants 1 (-1) 2; rw [← heq] at hreg hs11 hH
  have hH0 : meanCurvatureVec4 minimalSaddle4 (0, 0) = 0 := by rw [hH]; ext k; fin_cases k <;> simp
  exact ⟨hreg, fun h0 ↦ by have h2 := congrArg (fun v : ℝ⁴ ↦ v 2) (h0 ▸ hs11); norm_num at h2,
    hH0, fun hnm ↦ hnm.2 hH0⟩

/-- Three-space paraboloid `(u, v) ↦ (u, v, u^2 + v^2, 0)` embedded in `ℝ⁴`. -/
def paraboloid3In4 (p : ℝ × ℝ) : ℝ⁴ := toLp 2 ![p.1, p.2, p.1 ^ 2 + p.2 ^ 2, 0]

theorem paraboloid3In4_witness_zero :
    IsPrincipalAt paraboloid3In4 (0, 0) ∧ IsNowhereMinimalAt paraboloid3In4 (0, 0) ∧
      normalCurv paraboloid3In4 (0, 0) (geomB paraboloid3In4 (0, 0))
          (geomL paraboloid3In4 (0, 0)) ^ 2 -
        weingartenK paraboloid3In4 (0, 0) (geomB paraboloid3In4 (0, 0))
          (geomL paraboloid3In4 (0, 0)) = 0 := by
  have heq : paraboloid3In4 = quadSurf4 1 1 0 := by funext p; simp [paraboloid3In4, quadSurf4]
  obtain ⟨hreg, hF, hs11, hs12, hs22, hH⟩ := quadSurf4_invariants 1 1 0
  rw [← heq] at hreg hF hs11 hs12 hs22 hH
  have hH0 : meanCurvatureVec4 paraboloid3In4 (0, 0) ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun v : ℝ⁴ ↦ v 2) (h0 ▸ hH); norm_num at h2
  have hs12' : sff12 paraboloid3In4 (0, 0) = 0 := by rw [hs12]; ext k; fin_cases k <;> simp
  refine ⟨⟨hreg, hF, 1, -1, Or.inl one_ne_zero,
    by rw [hs11, hs22, one_smul, neg_one_smul, add_neg_cancel]⟩, ⟨hreg, hH0⟩, ?_⟩
  simp [normalCurv_def, weingartenK_def, sffL_def, sffM_def, sffN_def, hs12', hs11, hs22,
    mul_comm]

/-- Degenerate surface `(u, v) ↦ (u^2, v, 0, 0)` failing regularity at `(0, 0)`. -/
def singularSurface4 (p : ℝ × ℝ) : ℝ⁴ := toLp 2 ![p.1 ^ 2, p.2, 0, 0]

theorem not_isRegularAt_singularSurface4_zero : ¬ IsRegularAt singularSurface4 (0, 0) := by
  intro ⟨_, hD⟩
  have htf : tangFst singularSurface4 (0, 0) = 0 := by
    rw [tangFst_def, partialFst_def]; dsimp [singularSurface4]
    rw [deriv_toLp4 (hasDerivAt_pow 2 (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))]
    ext k; fin_cases k <;> simp
  have hD_le : areaFactorSq singularSurface4 (0, 0) ≤ 0 := by
    rw [areaFactorSq_def, firstFundE_def, htf, inner_zero_left, zero_mul, zero_sub]
    exact neg_nonpos.mpr (sq_nonneg _)
  linarith
end Witnesses

end DifferentialGeometry.SurfaceFour

end
