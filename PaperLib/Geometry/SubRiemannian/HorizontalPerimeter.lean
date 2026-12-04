module

public import PaperLib.Geometry.SubRiemannian.HeisenbergCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Horizontal Total Variation and Horizontal Perimeter in `ℍ¹`

Horizontal bounded variation and horizontal perimeter (Capogna--Danielli--Pauls--Tyson, Chapter 5;
Franchi--Serapioni--Serra Cassano) on the symmetric-coordinate first Heisenberg group `ℝ × ℝ × ℝ`:

1. **Horizontal total variation and horizontal perimeter**:
   `Heisenberg.horizVar f Ω` and `Heisenberg.horizPerim E Ω` defined as extended suprema over
   compactly supported `C¹` horizontal test vector fields `φ : ℝ × ℝ × ℝ → ℝ × ℝ` with support in
   `Ω` and pointwise Euclidean norm `horizNorm (φ p) ≤ 1`, where `horizNorm (a, b) = √(a² + b²)`.
2. **Basic properties and lower semicontinuity**:
   - null-modification invariance (`horizVar_congr_ae`, `horizPerim_congr_ae`),
   - empty/univ/complement symmetry (`horizPerim_empty`, `horizPerim_univ`, `horizPerim_compl`),
   - monotonicity and additivity on disjoint open sets (`horizPerim_mono_open`,
     `horizPerim_union_of_disjoint`),
   - lower semicontinuity under `L¹_loc` convergence (`horizVar_le_liminf`, `horizPerim_le_liminf`).
3. **Invariance and parabolic scaling**:
   - left-translation invariance (`horizVar_comp_symmLeftMul`, `horizPerim_image_symmLeftMul`,
     `horizPerim_image_symmLeftMul_univ`),
   - `SO(2)` vertical-axis rotation invariance (`horizVar_comp_symmRot`,
     `horizPerim_image_symmRot`),
   - degree-3 homogeneity under parabolic dilations (`horizVar_image_symmDilation`,
     `horizPerim_image_symmDilation`, `horizPerim_image_symmDilation_univ`).
4. **`C¹` integration by parts and non-vacuity witnesses**:
   - integration by parts (`integral_mul_horizDiv_eq_neg_integral_horizGrad`) and gradient bound
     (`horizVar_le_lintegral_horizGrad`),
   - positive-perimeter witness (`horizPerim_halfSpace_pos`: the vertical half-space `{x < 0}` has
     strictly positive horizontal perimeter).

## Main declarations

- `Heisenberg.horizNorm`, `Heisenberg.IsHorizTestField`, `Heisenberg.horizVar`,
  `Heisenberg.horizPerim`, `Heisenberg.HasFiniteHorizPerim`, `Heisenberg.IsCaccioppoliSet`.
- `Heisenberg.horizVar_congr_ae`, `Heisenberg.horizPerim_congr_ae`,
  `Heisenberg.horizPerim_empty`, `Heisenberg.horizPerim_univ`, `Heisenberg.horizPerim_compl`,
  `Heisenberg.horizPerim_mono_open`, `Heisenberg.horizPerim_union_of_disjoint`,
  `Heisenberg.horizPerim_le_liminf`.
- `Heisenberg.horizVar_comp_symmLeftMul`, `Heisenberg.horizPerim_image_symmLeftMul`,
  `Heisenberg.horizVar_comp_symmRot`, `Heisenberg.horizPerim_image_symmRot`,
  `Heisenberg.horizVar_image_symmDilation`, `Heisenberg.horizPerim_image_symmDilation`.
- `Heisenberg.integral_mul_horizDiv_eq_neg_integral_horizGrad`,
  `Heisenberg.horizVar_le_lintegral_horizGrad`, `Heisenberg.horizPerim_halfSpace_pos`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal symmDiff

noncomputable section

namespace Heisenberg

/-! ### 1. Horizontal Euclidean Norm and Admissible Horizontal Test Fields -/

section TestFields

/-- Euclidean norm `√(v.1² + v.2²)` of a horizontal vector `v ∈ ℝ × ℝ`. -/
def horizNorm (v : ℝ × ℝ) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)

lemma horizNorm_def (v : ℝ × ℝ) : horizNorm v = √(v.1 ^ 2 + v.2 ^ 2) := rfl

@[simp, grind =] lemma horizNorm_zero : horizNorm (0 : ℝ × ℝ) = 0 := by simp [horizNorm]

lemma horizNorm_nonneg (v : ℝ × ℝ) : 0 ≤ horizNorm v := Real.sqrt_nonneg _

lemma horizNorm_sq (v : ℝ × ℝ) : horizNorm v ^ 2 = v.1 ^ 2 + v.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma horizNorm_le_one_iff {v : ℝ × ℝ} : horizNorm v ≤ 1 ↔ v.1 ^ 2 + v.2 ^ 2 ≤ 1 := by
  rw [horizNorm_def]
  exact ⟨fun h ↦ by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (by positivity), one_pow] at this,
    fun h ↦ (Real.sqrt_le_sqrt h).trans_eq Real.sqrt_one⟩

lemma horizNorm_neg (v : ℝ × ℝ) : horizNorm (-v) = horizNorm v := by simp [horizNorm]

lemma horizNorm_smul (c : ℝ) (v : ℝ × ℝ) : horizNorm (c • v) = |c| * horizNorm v := by
  rw [horizNorm_def, horizNorm_def]
  change √((c * v.1) ^ 2 + (c * v.2) ^ 2) = |c| * √(v.1 ^ 2 + v.2 ^ 2)
  rw [show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma horizNorm_add_le (u v : ℝ × ℝ) : horizNorm (u + v) ≤ horizNorm u + horizNorm v := by
  have h1 : 0 ≤ horizNorm u + horizNorm v := add_nonneg (horizNorm_nonneg u) (horizNorm_nonneg v)
  rw [horizNorm_def]
  refine (Real.sqrt_le_iff).mpr ⟨h1, ?_⟩
  have hcs : u.1 * v.1 + u.2 * v.2 ≤ horizNorm u * horizNorm v := by
    have hsq : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ (horizNorm u * horizNorm v) ^ 2 := by
      rw [mul_pow, horizNorm_sq, horizNorm_sq]
      nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
    exact le_of_sq_le_sq hsq (mul_nonneg (horizNorm_nonneg u) (horizNorm_nonneg v))
  change (u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2 ≤ (horizNorm u + horizNorm v) ^ 2
  nlinarith [horizNorm_sq u, horizNorm_sq v]

lemma abs_inner_le_horizNorm (u v : ℝ × ℝ) :
    |u.1 * v.1 + u.2 * v.2| ≤ horizNorm u * horizNorm v := by
  have hsq : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ (horizNorm u * horizNorm v) ^ 2 := by
    rw [mul_pow, horizNorm_sq, horizNorm_sq]
    nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (horizNorm_nonneg u) (horizNorm_nonneg v))

lemma horizNorm_rot (θ : ℝ) (v : ℝ × ℝ) :
    horizNorm (Real.cos θ * v.1 - Real.sin θ * v.2,
      Real.sin θ * v.1 + Real.cos θ * v.2) = horizNorm v := by
  rw [horizNorm_def, horizNorm_def]; congr 1
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg v.1, sq_nonneg v.2]

lemma continuous_horizNorm : Continuous horizNorm :=
  Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

/-- A compactly supported `C¹` horizontal test vector field `φ : ℝ³ → ℝ²` supported in `Ω`
with pointwise Euclidean length `horizNorm (φ p) ≤ 1`. -/
def IsHorizTestField (Ω : Set (ℝ × ℝ × ℝ)) (φ : ℝ × ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ p, horizNorm (φ p) ≤ 1

lemma isHorizTestField_iff (Ω : Set (ℝ × ℝ × ℝ)) (φ : ℝ × ℝ × ℝ → ℝ × ℝ) :
    IsHorizTestField Ω φ ↔
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ p, horizNorm (φ p) ≤ 1 :=
  Iff.rfl

lemma isHorizTestField_zero (Ω : Set (ℝ × ℝ × ℝ)) : IsHorizTestField Ω (fun _ ↦ 0) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp, fun _ ↦ by simp⟩

lemma IsHorizTestField.neg {Ω : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : IsHorizTestField Ω φ) : IsHorizTestField Ω (fun p ↦ -φ p) :=
  ⟨hφ.1.neg, hφ.2.1.neg, (tsupport_neg (f := φ)).le.trans hφ.2.2.1,
    fun p ↦ by rw [horizNorm_neg]; exact hφ.2.2.2 p⟩

lemma IsHorizTestField.mono {Ω Ω' : Set (ℝ × ℝ × ℝ)} (hsub : Ω ⊆ Ω') {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : IsHorizTestField Ω φ) : IsHorizTestField Ω' φ :=
  ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans hsub, hφ.2.2.2⟩

private lemma continuous_vecX : Continuous vecX := by
  have : vecX = fun p : ℝ × ℝ × ℝ ↦ (1, 0, -p.2.1 / 2) := funext vecX_def
  rw [this]; fun_prop

private lemma continuous_vecY : Continuous vecY := by
  have : vecY = fun p : ℝ × ℝ × ℝ ↦ (0, 1, p.1 / 2) := funext vecY_def
  rw [this]; fun_prop

lemma continuous_horizDiv_of_contDiff {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (horizDiv φ) := by
  have h1 : ContDiff ℝ 1 (fun p ↦ (φ p).1) := contDiff_fst.comp hφ
  have h2 : ContDiff ℝ 1 (fun p ↦ (φ p).2) := contDiff_snd.comp hφ
  exact ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_vecX).add
    ((h2.continuous_fderiv one_ne_zero).clm_apply continuous_vecY)

lemma tsupport_horizDiv_subset {φ : ℝ × ℝ × ℝ → ℝ × ℝ} :
    tsupport (horizDiv φ) ⊆ tsupport φ := by
  refine closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport φ)
  by_contra hnot
  have hev : φ =ᶠ[𝓝 p] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
  have hev1 : (fun q ↦ (φ q).1) =ᶠ[𝓝 p] (0 : ℝ × ℝ × ℝ → ℝ) :=
    hev.mono fun q hq ↦ by simp [hq]
  have hev2 : (fun q ↦ (φ q).2) =ᶠ[𝓝 p] (0 : ℝ × ℝ × ℝ → ℝ) :=
    hev.mono fun q hq ↦ by simp [hq]
  have hd1 : fderiv ℝ (fun q ↦ (φ q).1) p = 0 := by
    rw [hev1.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  have hd2 : fderiv ℝ (fun q ↦ (φ q).2) p = 0 := by
    rw [hev2.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  exact hp (by rw [horizDiv_def, derivX_def, derivY_def, hd1, hd2]; simp)

lemma IsHorizTestField.continuous_horizDiv {Ω : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : IsHorizTestField Ω φ) : Continuous (horizDiv φ) :=
  continuous_horizDiv_of_contDiff hφ.1

lemma IsHorizTestField.hasCompactSupport_horizDiv {Ω : Set (ℝ × ℝ × ℝ)}
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : IsHorizTestField Ω φ) : HasCompactSupport (horizDiv φ) :=
  HasCompactSupport.of_support_subset_isCompact hφ.2.1
    (subset_closure.trans tsupport_horizDiv_subset)

lemma IsHorizTestField.integrable_horizDiv {Ω : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : IsHorizTestField Ω φ) : Integrable (horizDiv φ) volume :=
  hφ.continuous_horizDiv.integrable_of_hasCompactSupport hφ.hasCompactSupport_horizDiv

lemma IsHorizTestField.integrable_indicator_mul_horizDiv {Ω : Set (ℝ × ℝ × ℝ)}
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : IsHorizTestField Ω φ) {E : Set (ℝ × ℝ × ℝ)}
    (hE : NullMeasurableSet E volume) :
    Integrable (E.indicator (horizDiv φ)) volume :=
  hφ.integrable_horizDiv.indicator₀ hE

lemma IsHorizTestField.integral_horizDiv_eq_zero {Ω : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : IsHorizTestField Ω φ) : ∫ p, horizDiv φ p ∂volume = 0 :=
  Heisenberg.integral_horizDiv_eq_zero hφ.1 hφ.2.1

lemma IsHorizTestField.horizDiv_eq_zero_of_notMem {Ω : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : IsHorizTestField Ω φ) {p : ℝ × ℝ × ℝ} (hp : p ∉ Ω) : horizDiv φ p = 0 := by
  by_contra hne
  exact hp (hφ.2.2.1 (tsupport_horizDiv_subset (subset_closure hne)))

lemma horizDiv_neg (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    horizDiv (fun q ↦ -φ q) p = -horizDiv φ p := by
  rw [horizDiv_def, horizDiv_def, derivX_def, derivX_def, derivY_def, derivY_def]
  have h1 : (fun q ↦ (-φ q).1) = -(fun q ↦ (φ q).1) := funext fun _ ↦ rfl
  have h2 : (fun q ↦ (-φ q).2) = -(fun q ↦ (φ q).2) := funext fun _ ↦ rfl
  rw [h1, h2, fderiv_neg, fderiv_neg]; simp; ring

lemma horizDiv_add {φ ψ : ℝ × ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) :
    horizDiv (fun q ↦ φ q + ψ q) p = horizDiv φ p + horizDiv ψ p := by
  rw [horizDiv_def, horizDiv_def, horizDiv_def, derivX_def, derivX_def, derivX_def,
    derivY_def, derivY_def, derivY_def]
  have h1 := (differentiableAt_fst.comp p hφ).hasFDerivAt.add
    (differentiableAt_fst.comp p hψ).hasFDerivAt
  have h2 := (differentiableAt_snd.comp p hφ).hasFDerivAt.add
    (differentiableAt_snd.comp p hψ).hasFDerivAt
  have h1' : fderiv ℝ (fun q ↦ (φ q + ψ q).1) p =
      fderiv ℝ (fun q ↦ (φ q).1) p + fderiv ℝ (fun q ↦ (ψ q).1) p := h1.fderiv
  have h2' : fderiv ℝ (fun q ↦ (φ q + ψ q).2) p =
      fderiv ℝ (fun q ↦ (φ q).2) p + fderiv ℝ (fun q ↦ (ψ q).2) p := h2.fderiv
  rw [h1', h2']; simp; ring

lemma horizDiv_const_smul (c : ℝ) (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    horizDiv (fun q ↦ c • φ q) p = c * horizDiv φ p := by
  rw [horizDiv_def, horizDiv_def, derivX_def, derivX_def, derivY_def, derivY_def]
  have h1 : (fun q ↦ (c • φ q).1) = c • (fun q ↦ (φ q).1) := funext fun _ ↦ rfl
  have h2 : (fun q ↦ (c • φ q).2) = c • (fun q ↦ (φ q).2) := funext fun _ ↦ rfl
  rw [h1, h2, fderiv_const_smul_field, fderiv_const_smul_field]; simp; ring

end TestFields

/-! ### 2. Horizontal Total Variation, Horizontal Perimeter, and Basic Properties -/

section BasicProperties

/-- Horizontal total variation of `f : ℝ³ → ℝ` in `Ω ⊆ ℝ³`:
`Var_ℍ(f; Ω) = sup { ∫ f(p) div_ℍ φ(p) dp | φ ∈ C¹_c(Ω, ℝ²), ‖φ‖ ≤ 1 }`. -/
def horizVar (f : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) : ℝ≥0∞ :=
  ⨆ (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (_ : IsHorizTestField Ω φ),
    ENNReal.ofReal (∫ p, f p * horizDiv φ p ∂volume)

lemma horizVar_def (f : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) :
    horizVar f Ω = ⨆ (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (_ : IsHorizTestField Ω φ),
      ENNReal.ofReal (∫ p, f p * horizDiv φ p ∂volume) := rfl

/-- Horizontal perimeter of `E ⊆ ℝ³` in `Ω ⊆ ℝ³`:
`P_ℍ(E; Ω) = Var_ℍ(χ_E; Ω) = sup { ∫_E div_ℍ φ(p) dp | φ ∈ C¹_c(Ω, ℝ²), ‖φ‖ ≤ 1 }`. -/
def horizPerim (E Ω : Set (ℝ × ℝ × ℝ)) : ℝ≥0∞ :=
  horizVar (E.indicator (fun _ ↦ (1 : ℝ))) Ω

lemma horizPerim_def (E Ω : Set (ℝ × ℝ × ℝ)) :
    horizPerim E Ω = horizVar (E.indicator (fun _ ↦ (1 : ℝ))) Ω := rfl

lemma horizPerim_eq_iSup {E : Set (ℝ × ℝ × ℝ)} (hE : NullMeasurableSet E volume)
    (Ω : Set (ℝ × ℝ × ℝ)) :
    horizPerim E Ω = ⨆ (φ : ℝ × ℝ × ℝ → ℝ × ℝ) (_ : IsHorizTestField Ω φ),
      ENNReal.ofReal (∫ p in E, horizDiv φ p ∂volume) := by
  rw [horizPerim_def, horizVar_def]
  congr 1; ext φ; congr 1; ext hφ; congr 1
  have hmul : (fun p ↦ E.indicator (fun _ ↦ (1 : ℝ)) p * horizDiv φ p) =
      E.indicator (horizDiv φ) := by
    ext p; by_cases hp : p ∈ E <;> simp [hp]
  rw [hmul, MeasureTheory.integral_indicator₀ hE]

/-- Predicate that a measurable set `E` has finite global horizontal perimeter. -/
def HasFiniteHorizPerim (E : Set (ℝ × ℝ × ℝ)) : Prop :=
  NullMeasurableSet E volume ∧ horizPerim E univ < ⊤

lemma hasFiniteHorizPerim_iff (E : Set (ℝ × ℝ × ℝ)) :
    HasFiniteHorizPerim E ↔ NullMeasurableSet E volume ∧ horizPerim E univ < ⊤ := Iff.rfl

/-- An `ℍ`-Caccioppoli set (`E ∈ 𝒫`): measurable set with finite volume and finite global
horizontal perimeter. -/
def IsCaccioppoliSet (E : Set (ℝ × ℝ × ℝ)) : Prop :=
  NullMeasurableSet E volume ∧ volume E < ⊤ ∧ horizPerim E univ < ⊤

lemma isCaccioppoliSet_iff (E : Set (ℝ × ℝ × ℝ)) :
    IsCaccioppoliSet E ↔ NullMeasurableSet E volume ∧ volume E < ⊤ ∧ horizPerim E univ < ⊤ :=
  Iff.rfl

lemma IsCaccioppoliSet.hasFiniteHorizPerim {E : Set (ℝ × ℝ × ℝ)} (hE : IsCaccioppoliSet E) :
    HasFiniteHorizPerim E := ⟨hE.1, hE.2.2⟩

lemma ofReal_integral_le_horizVar {f : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : IsHorizTestField Ω φ) :
    ENNReal.ofReal (∫ p, f p * horizDiv φ p ∂volume) ≤ horizVar f Ω :=
  le_iSup₂_of_le φ hφ le_rfl

lemma ofReal_abs_integral_le_horizVar {f : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : IsHorizTestField Ω φ) :
    ENNReal.ofReal |∫ p, f p * horizDiv φ p ∂volume| ≤ horizVar f Ω := by
  rcases le_total 0 (∫ p, f p * horizDiv φ p ∂volume) with h | h
  · rw [abs_of_nonneg h]; exact ofReal_integral_le_horizVar hφ
  · rw [abs_of_nonpos h]
    have hneg : -(∫ p, f p * horizDiv φ p ∂volume) =
        ∫ p, f p * horizDiv (fun q ↦ -φ q) p ∂volume := by
      rw [← integral_neg]; congr 1; ext p; rw [horizDiv_neg]; ring
    rw [hneg]; exact ofReal_integral_le_horizVar hφ.neg

lemma ofReal_setIntegral_le_horizPerim {E Ω : Set (ℝ × ℝ × ℝ)}
    (hE : NullMeasurableSet E volume) {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hφ : IsHorizTestField Ω φ) :
    ENNReal.ofReal (∫ p in E, horizDiv φ p ∂volume) ≤ horizPerim E Ω := by
  rw [horizPerim_eq_iSup hE]; exact le_iSup₂_of_le φ hφ le_rfl

lemma horizVar_le_iff {f : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {c : ℝ≥0∞} :
    horizVar f Ω ≤ c ↔
      ∀ φ, IsHorizTestField Ω φ → ENNReal.ofReal (∫ p, f p * horizDiv φ p ∂volume) ≤ c := by
  rw [horizVar_def]; simp [iSup_le_iff]

lemma horizVar_mono_open {f : ℝ × ℝ × ℝ → ℝ} {Ω Ω' : Set (ℝ × ℝ × ℝ)} (hsub : Ω ⊆ Ω') :
    horizVar f Ω ≤ horizVar f Ω' :=
  horizVar_le_iff.mpr fun _ hφ ↦ ofReal_integral_le_horizVar (hφ.mono hsub)

lemma horizPerim_mono_open {E Ω Ω' : Set (ℝ × ℝ × ℝ)} (hsub : Ω ⊆ Ω') :
    horizPerim E Ω ≤ horizPerim E Ω' :=
  horizVar_mono_open hsub

lemma horizVar_congr_ae {f g : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hΩ : MeasurableSet Ω) (hfg : f =ᵐ[volume.restrict Ω] g) : horizVar f Ω = horizVar g Ω := by
  rw [horizVar_def, horizVar_def]
  congr 1; ext φ; congr 1; ext hφ; congr 1
  have hfg' : ∀ᵐ p ∂volume, p ∈ Ω → f p = g p := (ae_restrict_iff' hΩ).mp hfg
  refine integral_congr_ae ?_
  filter_upwards [hfg'] with p hp
  by_cases hpΩ : p ∈ Ω
  · rw [hp hpΩ]
  · rw [hφ.horizDiv_eq_zero_of_notMem hpΩ, mul_zero, mul_zero]

/-- Horizontal perimeter is invariant under null modifications inside `Ω`. -/
theorem horizPerim_congr_ae {E F Ω : Set (ℝ × ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (hEF : volume ((E ∆ F) ∩ Ω) = 0) : horizPerim E Ω = horizPerim F Ω := by
  refine horizVar_congr_ae hΩ ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ, ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hEF
  simp only [mem_ofPred_eq, not_imp] at hp
  refine ⟨?_, hp.1⟩
  by_contra hnot
  have hiff : p ∈ E ↔ p ∈ F := by
    simp only [Set.mem_symmDiff, not_or, not_and, not_not] at hnot
    exact ⟨hnot.1, hnot.2⟩
  by_cases hE : p ∈ E
  · exact hp.2 (by simp [hE, hiff.mp hE])
  · exact hp.2 (by simp [hE, mt hiff.mpr hE])

@[simp] theorem horizVar_const (c : ℝ) (Ω : Set (ℝ × ℝ × ℝ)) :
    horizVar (fun _ ↦ c) Ω = 0 := by
  refine le_antisymm (horizVar_le_iff.mpr fun φ hφ ↦ ?_) (bot_le)
  rw [integral_const_mul, hφ.integral_horizDiv_eq_zero, mul_zero, ENNReal.ofReal_zero]

@[simp] theorem horizPerim_empty (Ω : Set (ℝ × ℝ × ℝ)) : horizPerim ∅ Ω = 0 := by
  simp [horizPerim_def]

@[simp] theorem horizPerim_univ (Ω : Set (ℝ × ℝ × ℝ)) : horizPerim univ Ω = 0 := by
  simp [horizPerim_def]

/-- Complement symmetry `P_ℍ(Eᶜ; Ω) = P_ℍ(E; Ω)` for every null-measurable set `E`. -/
theorem horizPerim_compl {E : Set (ℝ × ℝ × ℝ)} (hE : NullMeasurableSet E volume)
    (Ω : Set (ℝ × ℝ × ℝ)) : horizPerim Eᶜ Ω = horizPerim E Ω := by
  have hstep : ∀ {A : Set (ℝ × ℝ × ℝ)}, NullMeasurableSet A volume →
      horizPerim Aᶜ Ω ≤ horizPerim A Ω := fun {A} hA ↦ by
    refine horizVar_le_iff.mpr fun φ hφ ↦ ?_
    have heq : (fun p ↦ Aᶜ.indicator (fun _ ↦ (1 : ℝ)) p * horizDiv φ p) =
        fun p ↦ horizDiv φ p - A.indicator (fun _ ↦ (1 : ℝ)) p * horizDiv φ p := by
      ext p; by_cases hp : p ∈ A <;> simp [hp]
    have hmulA : (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p * horizDiv φ p) =
        A.indicator (horizDiv φ) := by
      ext p; by_cases hp : p ∈ A <;> simp [hp]
    have hint : Integrable (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p * horizDiv φ p) volume := by
      rw [hmulA]; exact hφ.integrable_indicator_mul_horizDiv hA
    rw [heq, integral_sub hφ.integrable_horizDiv hint, hφ.integral_horizDiv_eq_zero, zero_sub]
    have hneg : -(∫ p, A.indicator (fun _ ↦ (1 : ℝ)) p * horizDiv φ p ∂volume) =
        ∫ p, A.indicator (fun _ ↦ (1 : ℝ)) p * horizDiv (fun q ↦ -φ q) p ∂volume := by
      rw [← integral_neg]; congr 1; ext p; rw [horizDiv_neg]; ring
    rw [hneg]; exact ofReal_integral_le_horizVar hφ.neg
  exact le_antisymm (hstep hE) (by simpa [compl_compl] using hstep hE.compl)

/-- Additivity of horizontal total variation on disjoint open sets. -/
theorem horizVar_union_of_disjoint (f : ℝ × ℝ × ℝ → ℝ) {Ω₁ Ω₂ : Set (ℝ × ℝ × ℝ)}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    horizVar f (Ω₁ ∪ Ω₂) = horizVar f Ω₁ + horizVar f Ω₂ := by
  classical
  refine le_antisymm ?_ ?_
  · refine horizVar_le_iff.mpr fun φ hφ ↦ ?_
    let K := tsupport φ
    let K₁ := K ∩ Ω₁
    let K₂ := K ∩ Ω₂
    have hK₁_eq : K₁ = K \ Ω₂ := by
      ext p; simp only [K₁, mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨hK, h1⟩ ↦ ⟨hK, Set.disjoint_left.mp hdisj h1⟩,
        fun ⟨hK, h2⟩ ↦ ⟨hK, (hφ.2.2.1 hK).resolve_right h2⟩⟩
    have hK₂_eq : K₂ = K \ Ω₁ := by
      ext p; simp only [K₂, mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨hK, h2⟩ ↦ ⟨hK, Set.disjoint_right.mp hdisj h2⟩,
        fun ⟨hK, h1⟩ ↦ ⟨hK, (hφ.2.2.1 hK).resolve_left h1⟩⟩
    have hK₁_comp : IsCompact K₁ := hK₁_eq ▸ hφ.2.1.diff hΩ₂
    have hK₂_comp : IsCompact K₂ := hK₂_eq ▸ hφ.2.1.diff hΩ₁
    let φ₁ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ if p ∈ Ω₁ then φ p else 0
    let φ₂ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ if p ∈ Ω₂ then φ p else 0
    have hφ₁_eq_nhds : ∀ p, (p ∈ Ω₁ → φ₁ =ᶠ[𝓝 p] φ) ∧ (p ∉ K₁ → φ₁ =ᶠ[𝓝 p] 0) := fun p ↦ by
      refine ⟨fun hp ↦ by
        filter_upwards [hΩ₁.mem_nhds hp] with q hq; simp [φ₁, hq],
        fun hp ↦ by
        filter_upwards [hK₁_comp.isClosed.isOpen_compl.mem_nhds hp] with q hq
        simp only [φ₁, Pi.zero_apply]
        by_cases hq1 : q ∈ Ω₁
        · simp only [hq1, ↓reduceIte]
          exact image_eq_zero_of_notMem_tsupport fun hK ↦ hq ⟨hK, hq1⟩
        · simp [hq1]⟩
    have hφ₂_eq_nhds : ∀ p, (p ∈ Ω₂ → φ₂ =ᶠ[𝓝 p] φ) ∧ (p ∉ K₂ → φ₂ =ᶠ[𝓝 p] 0) := fun p ↦ by
      refine ⟨fun hp ↦ by
        filter_upwards [hΩ₂.mem_nhds hp] with q hq; simp [φ₂, hq],
        fun hp ↦ by
        filter_upwards [hK₂_comp.isClosed.isOpen_compl.mem_nhds hp] with q hq
        simp only [φ₂, Pi.zero_apply]
        by_cases hq2 : q ∈ Ω₂
        · simp only [hq2, ↓reduceIte]
          exact image_eq_zero_of_notMem_tsupport fun hK ↦ hq ⟨hK, hq2⟩
        · simp [hq2]⟩
    have hφ₁_cd : ContDiff ℝ 1 φ₁ := contDiff_iff_contDiffAt.mpr fun p ↦ by
      by_cases hp : p ∈ Ω₁
      · exact hφ.1.contDiffAt.congr_of_eventuallyEq ((hφ₁_eq_nhds p).1 hp)
      · exact contDiffAt_const.congr_of_eventuallyEq ((hφ₁_eq_nhds p).2 fun h ↦ hp h.2)
    have hφ₂_cd : ContDiff ℝ 1 φ₂ := contDiff_iff_contDiffAt.mpr fun p ↦ by
      by_cases hp : p ∈ Ω₂
      · exact hφ.1.contDiffAt.congr_of_eventuallyEq ((hφ₂_eq_nhds p).1 hp)
      · exact contDiffAt_const.congr_of_eventuallyEq ((hφ₂_eq_nhds p).2 fun h ↦ hp h.2)
    have hts1 : tsupport φ₁ ⊆ K₁ := closure_minimal (fun p hp ↦ by
      by_contra hnot; exact hp ((hφ₁_eq_nhds p).2 hnot).self_of_nhds) hK₁_comp.isClosed
    have hts2 : tsupport φ₂ ⊆ K₂ := closure_minimal (fun p hp ↦ by
      by_contra hnot; exact hp ((hφ₂_eq_nhds p).2 hnot).self_of_nhds) hK₂_comp.isClosed
    have hT₁ : IsHorizTestField Ω₁ φ₁ := ⟨hφ₁_cd,
      HasCompactSupport.of_support_subset_isCompact hK₁_comp (subset_closure.trans hts1),
      hts1.trans inter_subset_right, fun p ↦ by
        by_cases hp : p ∈ Ω₁
        · simp only [φ₁, hp, ↓reduceIte]; exact hφ.2.2.2 p
        · simp [φ₁, hp]⟩
    have hT₂ : IsHorizTestField Ω₂ φ₂ := ⟨hφ₂_cd,
      HasCompactSupport.of_support_subset_isCompact hK₂_comp (subset_closure.trans hts2),
      hts2.trans inter_subset_right, fun p ↦ by
        by_cases hp : p ∈ Ω₂
        · simp only [φ₂, hp, ↓reduceIte]; exact hφ.2.2.2 p
        · simp [φ₂, hp]⟩
    have hsum_φ : ∀ p, φ p = φ₁ p + φ₂ p := fun p ↦ by
      by_cases h1 : p ∈ Ω₁
      · have h2 : p ∉ Ω₂ := Set.disjoint_left.mp hdisj h1
        simp [φ₁, φ₂, h1, h2]
      · by_cases h2 : p ∈ Ω₂
        · simp [φ₁, φ₂, h1, h2]
        · have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport fun hK ↦
            (hφ.2.2.1 hK).elim h1 h2
          simp [φ₁, φ₂, h1, h2, h0]
    have hdiv_sum : ∀ p, horizDiv φ p = horizDiv φ₁ p + horizDiv φ₂ p := fun p ↦ by
      rw [show φ = fun q ↦ φ₁ q + φ₂ q from funext hsum_φ]
      exact horizDiv_add (hT₁.1.differentiable one_ne_zero p) (hT₂.1.differentiable one_ne_zero p)
    by_cases hint1 : Integrable (fun p ↦ f p * horizDiv φ₁ p) volume
    · by_cases hint2 : Integrable (fun p ↦ f p * horizDiv φ₂ p) volume
      · have heq : ∫ p, f p * horizDiv φ p ∂volume =
            (∫ p, f p * horizDiv φ₁ p ∂volume) + ∫ p, f p * horizDiv φ₂ p ∂volume := by
          rw [← integral_add hint1 hint2]; congr 1; ext p; rw [hdiv_sum]; ring
        rw [heq]
        exact ENNReal.ofReal_add_le.trans
          (add_le_add (ofReal_integral_le_horizVar hT₁) (ofReal_integral_le_horizVar hT₂))
      · have hnot : ¬ Integrable (fun p ↦ f p * horizDiv φ p) volume := by
          intro hint
          have hsub : (fun p ↦ f p * horizDiv φ₂ p) =
              fun p ↦ f p * horizDiv φ p - f p * horizDiv φ₁ p := by
            ext p; rw [hdiv_sum]; ring
          exact hint2 (hsub ▸ hint.sub hint1)
        rw [integral_undef hnot, ENNReal.ofReal_zero]; exact bot_le
    · by_cases hint2 : Integrable (fun p ↦ f p * horizDiv φ₂ p) volume
      · have hnot : ¬ Integrable (fun p ↦ f p * horizDiv φ p) volume := by
          intro hint
          have hsub : (fun p ↦ f p * horizDiv φ₁ p) =
              fun p ↦ f p * horizDiv φ p - f p * horizDiv φ₂ p := by
            ext p; rw [hdiv_sum]; ring
          exact hint1 (hsub ▸ hint.sub hint2)
        rw [integral_undef hnot, ENNReal.ofReal_zero]; exact bot_le
      · have hnot : ¬ Integrable (fun p ↦ f p * horizDiv φ p) volume := by
          intro hint
          have h1eq : (fun p ↦ f p * horizDiv φ₁ p) =
              Ω₁.indicator (fun p ↦ f p * horizDiv φ p) := by
            ext p; by_cases hp : p ∈ Ω₁
            · have h2 : p ∉ Ω₂ := Set.disjoint_left.mp hdisj hp
              simp [hp, hdiv_sum, hT₂.horizDiv_eq_zero_of_notMem h2]
            · simp [hp, hT₁.horizDiv_eq_zero_of_notMem hp]
          exact hint1 (h1eq ▸ hint.indicator hΩ₁.measurableSet)
        rw [integral_undef hnot, ENNReal.ofReal_zero]; exact bot_le
  · rw [horizVar_def, horizVar_def]
    have hstep : ∀ φ₁, IsHorizTestField Ω₁ φ₁ → ∀ φ₂, IsHorizTestField Ω₂ φ₂ →
        ENNReal.ofReal (∫ p, f p * horizDiv φ₁ p ∂volume) +
          ENNReal.ofReal (∫ p, f p * horizDiv φ₂ p ∂volume) ≤ horizVar f (Ω₁ ∪ Ω₂) := by
      intro φ₁ hφ₁ φ₂ hφ₂
      let φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ φ₁ p + φ₂ p
      have hdisj_ts : Disjoint (tsupport φ₁) (tsupport φ₂) :=
        hdisj.mono hφ₁.2.2.1 hφ₂.2.2.1
      have hT : IsHorizTestField (Ω₁ ∪ Ω₂) φ := by
        refine ⟨hφ₁.1.add hφ₂.1, hφ₁.2.1.add hφ₂.2.1,
          (tsupport_add (f := φ₁) (g := φ₂)).trans (union_subset_union hφ₁.2.2.1 hφ₂.2.2.1),
          fun p ↦ ?_⟩
        by_cases h1 : p ∈ tsupport φ₁
        · have h2 : p ∉ tsupport φ₂ := Set.disjoint_left.mp hdisj_ts h1
          have hz : φ₂ p = 0 := image_eq_zero_of_notMem_tsupport h2
          simpa [φ, hz] using hφ₁.2.2.2 p
        · have hz : φ₁ p = 0 := image_eq_zero_of_notMem_tsupport h1
          simpa [φ, hz] using hφ₂.2.2.2 p
      by_cases h1 : 0 < ∫ p, f p * horizDiv φ₁ p ∂volume
      · by_cases h2 : 0 < ∫ p, f p * horizDiv φ₂ p ∂volume
        · have hint1 : Integrable (fun p ↦ f p * horizDiv φ₁ p) volume :=
            by_contra fun hn ↦ by rw [integral_undef hn] at h1; exact h1.false
          have hint2 : Integrable (fun p ↦ f p * horizDiv φ₂ p) volume :=
            by_contra fun hn ↦ by rw [integral_undef hn] at h2; exact h2.false
          have heq : (∫ p, f p * horizDiv φ₁ p ∂volume) + ∫ p, f p * horizDiv φ₂ p ∂volume =
              ∫ p, f p * horizDiv φ p ∂volume := by
            rw [← integral_add hint1 hint2]; congr 1; ext p
            rw [horizDiv_add (hφ₁.1.differentiable one_ne_zero p)
              (hφ₂.1.differentiable one_ne_zero p)]
            ring
          rw [← ENNReal.ofReal_add h1.le h2.le, heq]
          exact ofReal_integral_le_horizVar hT
        · push Not at h2
          rw [ENNReal.ofReal_of_nonpos h2, add_zero]
          exact ofReal_integral_le_horizVar (hφ₁.mono subset_union_left)
      · push Not at h1
        rw [ENNReal.ofReal_of_nonpos h1, zero_add]
        exact ofReal_integral_le_horizVar (hφ₂.mono subset_union_right)
    have : Nonempty {φ // IsHorizTestField Ω₁ φ} := ⟨⟨fun _ ↦ 0, isHorizTestField_zero Ω₁⟩⟩
    have : Nonempty {φ // IsHorizTestField Ω₂ φ} := ⟨⟨fun _ ↦ 0, isHorizTestField_zero Ω₂⟩⟩
    rw [iSup_subtype', iSup_subtype', ENNReal.iSup_add, iSup_le_iff]
    rintro ⟨φ₁, hφ₁⟩
    rw [ENNReal.add_iSup, iSup_le_iff]
    rintro ⟨φ₂, hφ₂⟩
    exact hstep φ₁ hφ₁ φ₂ hφ₂

/-- Additivity of horizontal perimeter on disjoint open sets. -/
theorem horizPerim_union_of_disjoint (E : Set (ℝ × ℝ × ℝ)) {Ω₁ Ω₂ : Set (ℝ × ℝ × ℝ)}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    horizPerim E (Ω₁ ∪ Ω₂) = horizPerim E Ω₁ + horizPerim E Ω₂ :=
  horizVar_union_of_disjoint _ hΩ₁ hΩ₂ hdisj

/-- Lower semicontinuity of `horizVar` under local `L¹` convergence. -/
theorem horizVar_le_liminf {f : ℕ → ℝ × ℝ × ℝ → ℝ} {g : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hloc : ∀ K : Set (ℝ × ℝ × ℝ), IsCompact K → K ⊆ Ω →
      Tendsto (fun n ↦ ∫⁻ p in K, ENNReal.ofReal |f n p - g p| ∂volume) atTop (𝓝 0))
    (hf : ∀ n, LocallyIntegrableOn (f n) Ω volume) (hg : LocallyIntegrableOn g Ω volume) :
    horizVar g Ω ≤ atTop.liminf (fun n ↦ horizVar (f n) Ω) := by
  refine horizVar_le_iff.mpr fun φ hφ ↦ ?_
  let K := tsupport φ
  have hKc : IsCompact K := hφ.2.1
  have hKΩ : K ⊆ Ω := hφ.2.2.1
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hφ.continuous_horizDiv.continuousOn
  have hM' : ∀ p, |horizDiv φ p| ≤ max M 0 := fun p ↦ by
    by_cases hp : p ∈ K
    · exact (Real.norm_eq_abs _ ▸ hM p hp).trans (le_max_left M 0)
    · have hz : horizDiv φ p = 0 := by
        by_contra hne; exact hp (tsupport_horizDiv_subset (subset_closure hne))
      rw [hz, abs_zero]; exact le_max_right M 0
  have hint_on : ∀ {h : ℝ × ℝ × ℝ → ℝ}, LocallyIntegrableOn h Ω volume →
      Integrable (fun p ↦ h p * horizDiv φ p) volume := fun {h} hh ↦ by
    have hKint : IntegrableOn h K volume := (hh.mono_set hKΩ).integrableOn_isCompact hKc
    have h1 : IntegrableOn (fun p ↦ horizDiv φ p * h p) K volume :=
      hKint.bdd_mul hφ.continuous_horizDiv.aestronglyMeasurable.restrict
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hM' p)
    have hmul : Integrable (K.indicator (fun p ↦ h p * horizDiv φ p)) volume :=
      (integrable_indicator_iff hKc.measurableSet).mpr (by simpa [mul_comm] using h1)
    refine hmul.congr (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ K
    · simp [hp]
    · have hz : horizDiv φ p = 0 := by
        by_contra hne; exact hp (tsupport_horizDiv_subset (subset_closure hne))
      simp [hp, hz]
  have hint_g := hint_on hg
  have hint_f : ∀ n, Integrable (fun p ↦ f n p * horizDiv φ p) volume := fun n ↦ hint_on (hf n)
  have htend : Tendsto (fun n ↦ ∫ p, f n p * horizDiv φ p ∂volume) atTop
      (𝓝 (∫ p, g p * horizDiv φ p ∂volume)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := max M 0 + 1
    have hCpos : 0 < C := by positivity
    have hlim := ENNReal.tendsto_nhds_zero.mp (hloc K hKc hKΩ) (ENNReal.ofReal (ε / (2 * C)))
      (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlim
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, ← integral_sub (hint_f n) hint_g]
    have hKfn : IntegrableOn (f n) K volume := ((hf n).mono_set hKΩ).integrableOn_isCompact hKc
    have hKg : IntegrableOn g K volume := (hg.mono_set hKΩ).integrableOn_isCompact hKc
    have hint_abs : IntegrableOn (fun p ↦ |f n p - g p|) K volume := (hKfn.sub hKg).abs
    have hle : |∫ p, (f n p * horizDiv φ p - g p * horizDiv φ p) ∂volume| ≤
        C * ∫ p in K, |f n p - g p| ∂volume := by
      have hsub_eq : ∫ p, (f n p * horizDiv φ p - g p * horizDiv φ p) ∂volume =
          ∫ p in K, (f n p - g p) * horizDiv φ p ∂volume := by
        rw [← integral_indicator hKc.measurableSet]
        congr 1; ext p; by_cases hp : p ∈ K
        · simp [hp]; ring
        · have hz : horizDiv φ p = 0 := by
            by_contra hne; exact hp (tsupport_horizDiv_subset (subset_closure hne))
          simp [hp, hz]
      rw [hsub_eq, ← integral_const_mul]
      calc |∫ p in K, (f n p - g p) * horizDiv φ p ∂volume|
          ≤ ∫ p in K, |(f n p - g p) * horizDiv φ p| ∂volume := abs_integral_le_integral_abs
        _ ≤ ∫ p in K, C * |f n p - g p| ∂volume := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (hint_abs.const_mul C) ?_
            filter_upwards with p
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hM' p).trans (by dsimp [C]; linarith))
              (abs_nonneg _)
    have hI_le : ∫ p in K, |f n p - g p| ∂volume ≤ ε / (2 * C) := by
      have h1 := hN n hn
      rw [← ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _)] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hmul_le : C * ∫ p in K, |f n p - g p| ∂volume ≤ ε / 2 := by
      calc C * ∫ p in K, |f n p - g p| ∂volume
          ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hI_le hCpos.le
        _ = ε / 2 := by field_simp [hCpos.ne']
    linarith
  have hof : Tendsto (fun n ↦ ENNReal.ofReal (∫ p, f n p * horizDiv φ p ∂volume)) atTop
      (𝓝 (ENNReal.ofReal (∫ p, g p * horizDiv φ p ∂volume))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend
  calc ENNReal.ofReal (∫ p, g p * horizDiv φ p ∂volume)
      = atTop.liminf (fun n ↦ ENNReal.ofReal (∫ p, f n p * horizDiv φ p ∂volume)) :=
        hof.liminf_eq.symm
    _ ≤ atTop.liminf (fun n ↦ horizVar (f n) Ω) :=
        liminf_le_liminf (Eventually.of_forall fun n ↦ ofReal_integral_le_horizVar hφ)

private lemma locallyIntegrableOn_indicator_one {A Ω : Set (ℝ × ℝ × ℝ)}
    (hA : NullMeasurableSet A volume) :
    LocallyIntegrableOn (A.indicator (fun _ ↦ (1 : ℝ))) Ω volume := by
  intro p _
  obtain ⟨s, hcomp, hs⟩ := exists_compact_mem_nhds p
  refine ⟨s ∩ Ω, ?_, ?_⟩
  · rw [inter_comm]
    exact inter_mem_nhdsWithin Ω hs
  · have hfin : volume (s ∩ Ω) ≠ ⊤ :=
      ne_top_of_le_ne_top hcomp.measure_lt_top.ne (measure_mono inter_subset_left)
    exact (integrableOn_const hfin).indicator₀
      (hA.mono_ac Measure.restrict_le_self.absolutelyContinuous)

/-- Lower semicontinuity of horizontal perimeter under local `L¹` convergence of sets. -/
theorem horizPerim_le_liminf {E : ℕ → Set (ℝ × ℝ × ℝ)} {F Ω : Set (ℝ × ℝ × ℝ)}
    (hE : ∀ n, NullMeasurableSet (E n) volume) (hF : NullMeasurableSet F volume)
    (hloc : ∀ K : Set (ℝ × ℝ × ℝ), IsCompact K → K ⊆ Ω →
      Tendsto (fun n ↦ volume ((E n ∆ F) ∩ K)) atTop (𝓝 0)) :
    horizPerim F Ω ≤ atTop.liminf (fun n ↦ horizPerim (E n) Ω) := by
  refine horizVar_le_liminf (fun K hKc hKΩ ↦ ?_)
    (fun n ↦ locallyIntegrableOn_indicator_one (hE n))
    (locallyIntegrableOn_indicator_one hF)
  have heq : ∀ n, ∫⁻ p in K, ENNReal.ofReal
      |(E n).indicator (fun _ ↦ (1 : ℝ)) p - F.indicator (fun _ ↦ (1 : ℝ)) p| ∂volume =
      volume ((E n ∆ F) ∩ K) := fun n ↦ by
    have hfn : (fun p ↦ ENNReal.ofReal
        |(E n).indicator (fun _ ↦ (1 : ℝ)) p - F.indicator (fun _ ↦ (1 : ℝ)) p|) =
        (E n ∆ F).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext p; by_cases hp1 : p ∈ E n <;> by_cases hp2 : p ∈ F <;>
        simp [Set.mem_symmDiff, hp1, hp2]
    have hnm : NullMeasurableSet (E n ∆ F) (volume.restrict K) :=
      ((hE n).symmDiff hF).mono_ac Measure.restrict_le_self.absolutelyContinuous
    rw [hfn, lintegral_indicator₀ hnm, setLIntegral_const,
      Measure.restrict_apply₀ hnm, one_mul]
  simpa [heq] using hloc K hKc hKΩ

end BasicProperties

/-! ### 3. Invariance and Parabolic Scaling -/

section Invariance

private lemma tsupport_comp_homeomorph {f : ℝ × ℝ × ℝ → ℝ × ℝ}
    (e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)) :
    tsupport (f ∘ e) = e ⁻¹' tsupport f := by
  rw [tsupport, tsupport, e.preimage_closure]
  rfl

private lemma hasCompactSupport_comp_homeomorph {f : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hf : HasCompactSupport f) (e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)) :
    HasCompactSupport (f ∘ e) := by
  rw [HasCompactSupport, tsupport_comp_homeomorph]
  exact e.isClosedEmbedding.isCompact_preimage hf

private def symmLeftMulHomeomorph (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun := symmLeftMul p
  invFun := symmLeftMul (symmInv p)
  left_inv q := by rw [symmLeftMul_def, symmLeftMul_def, ← symmMul_assoc, symmInv_mul_self,
    zero_symmMul]
  right_inv q := by rw [symmLeftMul_def, symmLeftMul_def, ← symmMul_assoc, symmMul_inv_self,
    zero_symmMul]
  continuous_toFun := (contDiff_symmLeftMul (n := 1) p).continuous
  continuous_invFun := (contDiff_symmLeftMul (n := 1) (symmInv p)).continuous

private def symmRotHomeomorph (θ : ℝ) : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun := symmRot θ
  invFun := symmRot (-θ)
  left_inv q := symmRot_neg_symmRot θ q
  right_inv q := symmRot_symmRot_neg θ q
  continuous_toFun := by
    have : symmRot θ = fun q : ℝ × ℝ × ℝ ↦
        (Real.cos θ * q.1 - Real.sin θ * q.2.1, Real.sin θ * q.1 + Real.cos θ * q.2.1, q.2.2) :=
      funext (symmRot_def θ)
    rw [this]; fun_prop
  continuous_invFun := by
    have : symmRot (-θ) = fun q : ℝ × ℝ × ℝ ↦
        (Real.cos (-θ) * q.1 - Real.sin (-θ) * q.2.1,
         Real.sin (-θ) * q.1 + Real.cos (-θ) * q.2.1, q.2.2) :=
      funext (symmRot_def (-θ))
    rw [this]; fun_prop

private def symmDilationHomeomorph {r : ℝ} (hr : r ≠ 0) : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun := symmDilation r
  invFun := symmDilation r⁻¹
  left_inv q := by rw [symmDilation_symmDilation, inv_mul_cancel₀ hr, symmDilation_one]
  right_inv q := by rw [symmDilation_symmDilation, mul_inv_cancel₀ hr, symmDilation_one]
  continuous_toFun := by
    have : symmDilation r = fun q : ℝ × ℝ × ℝ ↦ (r * q.1, r * q.2.1, r ^ 2 * q.2.2) :=
      funext (symmDilation_def r)
    rw [this]; fun_prop
  continuous_invFun := by
    have : symmDilation r⁻¹ = fun q : ℝ × ℝ × ℝ ↦ (r⁻¹ * q.1, r⁻¹ * q.2.1, r⁻¹ ^ 2 * q.2.2) :=
      funext (symmDilation_def r⁻¹)
    rw [this]; fun_prop

private lemma contDiff_symmRot (θ : ℝ) : ContDiff ℝ 1 (symmRot θ) := by
  have : symmRot θ = fun q : ℝ × ℝ × ℝ ↦
      (Real.cos θ * q.1 - Real.sin θ * q.2.1, Real.sin θ * q.1 + Real.cos θ * q.2.1, q.2.2) :=
    funext (symmRot_def θ)
  rw [this]; fun_prop

private lemma contDiff_symmDilation (r : ℝ) : ContDiff ℝ 1 (symmDilation r) := by
  have : symmDilation r = fun q : ℝ × ℝ × ℝ ↦ (r * q.1, r * q.2.1, r ^ 2 * q.2.2) :=
    funext (symmDilation_def r)
  rw [this]; fun_prop

/-- Left-translation invariance of horizontal total variation:
`Var_ℍ(f ∘ L_p; Ω) = Var_ℍ(f; L_p '' Ω)`. -/
theorem horizVar_comp_symmLeftMul (p : ℝ × ℝ × ℝ) (f : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) :
    horizVar (f ∘ symmLeftMul p) Ω = horizVar f (symmLeftMul p '' Ω) := by
  refine le_antisymm ?_ ?_
  · refine horizVar_le_iff.mpr fun φ hφ ↦ ?_
    let ψ : ℝ × ℝ × ℝ → ℝ × ℝ := φ ∘ symmLeftMul (symmInv p)
    have hψ : IsHorizTestField (symmLeftMul p '' Ω) ψ := by
      refine ⟨hφ.1.comp (contDiff_symmLeftMul (symmInv p)),
        hasCompactSupport_comp_homeomorph hφ.2.1 (symmLeftMulHomeomorph (symmInv p)), ?_,
        fun q ↦ hφ.2.2.2 _⟩
      change tsupport (φ ∘ symmLeftMulHomeomorph (symmInv p)) ⊆ symmLeftMul p '' Ω
      rw [tsupport_comp_homeomorph (symmLeftMulHomeomorph (symmInv p))]
      intro q hq
      exact ⟨symmLeftMul (symmInv p) q, hφ.2.2.1 hq, by
        rw [symmLeftMul_def, symmLeftMul_def, ← symmMul_assoc, symmMul_inv_self, zero_symmMul]⟩
    have hdiv : ∀ q, horizDiv ψ (symmLeftMul p q) = horizDiv φ q := fun q ↦ by
      have hψeq : ψ ∘ symmLeftMul p = φ := by
        ext x <;> simp [ψ, symmLeftMul_def, ← symmMul_assoc]
      have h1 := horizDiv_comp_symmLeftMul p q (φ := ψ) (hψ.1.differentiable one_ne_zero _)
      simpa [Function.comp, hψeq] using h1.symm
    have hint : ∫ q, (f ∘ symmLeftMul p) q * horizDiv φ q ∂volume =
        ∫ q, f q * horizDiv ψ q ∂volume := by
      let e := (symmLeftMulHomeomorph p).toMeasurableEquiv
      have hmp : MeasurePreserving e volume volume := measurePreserving_symmLeftMul p
      have heq : (fun q ↦ (f ∘ symmLeftMul p) q * horizDiv φ q) =
          fun q ↦ (fun r ↦ f r * horizDiv ψ r) (e q) := by
        ext q; simp [hdiv q, e, symmLeftMulHomeomorph]
      rw [heq]
      exact hmp.integral_comp' (fun r ↦ f r * horizDiv ψ r)
    rw [hint]
    exact ofReal_integral_le_horizVar hψ
  · refine horizVar_le_iff.mpr fun ψ hψ ↦ ?_
    let φ : ℝ × ℝ × ℝ → ℝ × ℝ := ψ ∘ symmLeftMul p
    have hφ : IsHorizTestField Ω φ := by
      refine ⟨hψ.1.comp (contDiff_symmLeftMul p),
        hasCompactSupport_comp_homeomorph hψ.2.1 (symmLeftMulHomeomorph p), ?_,
        fun q ↦ hψ.2.2.2 _⟩
      change tsupport (ψ ∘ symmLeftMulHomeomorph p) ⊆ Ω
      rw [tsupport_comp_homeomorph (symmLeftMulHomeomorph p)]
      intro q hq
      obtain ⟨x, hx, hxq⟩ := hψ.2.2.1 hq
      have hxq' : x = q := by
        have h1 := congrArg (symmLeftMul (symmInv p)) hxq
        change symmLeftMul (symmInv p) (symmLeftMul p x) =
            symmLeftMul (symmInv p) (symmLeftMul p q) at h1
        simpa [symmLeftMul_inv_cancel] using h1
      exact hxq' ▸ hx
    have hdiv : ∀ q, horizDiv φ q = horizDiv ψ (symmLeftMul p q) := fun q ↦
      horizDiv_comp_symmLeftMul p q (hψ.1.differentiable one_ne_zero _)
    have hint : ∫ q, f q * horizDiv ψ q ∂volume =
        ∫ q, (f ∘ symmLeftMul p) q * horizDiv φ q ∂volume := by
      let e := (symmLeftMulHomeomorph p).toMeasurableEquiv
      have hmp : MeasurePreserving e volume volume := measurePreserving_symmLeftMul p
      have heq : (fun q ↦ (f ∘ symmLeftMul p) q * horizDiv φ q) =
          fun q ↦ (fun r ↦ f r * horizDiv ψ r) (e q) := by
        ext q; simp [hdiv q, e, symmLeftMulHomeomorph]
      rw [heq]
      exact (hmp.integral_comp' (fun r ↦ f r * horizDiv ψ r)).symm
    rw [hint]
    exact ofReal_integral_le_horizVar hφ

/-- Left-translation invariance of horizontal perimeter:
`P_ℍ(L_p '' E; L_p '' Ω) = P_ℍ(E; Ω)`. -/
theorem horizPerim_image_symmLeftMul (p : ℝ × ℝ × ℝ) (E Ω : Set (ℝ × ℝ × ℝ)) :
    horizPerim (symmLeftMul p '' E) (symmLeftMul p '' Ω) = horizPerim E Ω := by
  rw [horizPerim_def, horizPerim_def, ← horizVar_comp_symmLeftMul p]
  congr 1; ext q
  have hmem : symmLeftMul p q ∈ symmLeftMul p '' E ↔ q ∈ E := by
    constructor
    · rintro ⟨x, hx, hxq⟩
      have hxq' : x = q := by
        have := congrArg (symmLeftMul (symmInv p)) hxq
        simpa [symmLeftMul_def, ← symmMul_assoc] using this
      exact hxq' ▸ hx
    · exact fun hq ↦ ⟨q, hq, rfl⟩
  by_cases hq : q ∈ E <;> simp [hmem, hq]

/-- Left-translation invariance of global horizontal perimeter. -/
theorem horizPerim_image_symmLeftMul_univ (p : ℝ × ℝ × ℝ) (E : Set (ℝ × ℝ × ℝ)) :
    horizPerim (symmLeftMul p '' E) univ = horizPerim E univ := by
  have huniv : symmLeftMul p '' (univ : Set (ℝ × ℝ × ℝ)) = univ := by
    ext q; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨symmLeftMul (symmInv p) q, trivial,
      symmLeftMul_cancel_inv p q⟩⟩
  simpa [huniv] using horizPerim_image_symmLeftMul p E univ

/-- Rotation invariance of horizontal total variation around the vertical axis:
`Var_ℍ(f ∘ R_θ; Ω) = Var_ℍ(f; R_θ '' Ω)`. -/
theorem horizVar_comp_symmRot (θ : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) :
    horizVar (f ∘ symmRot θ) Ω = horizVar f (symmRot θ '' Ω) := by
  let rotVec : ℝ → ℝ × ℝ → ℝ × ℝ := fun α v ↦
    (Real.cos α * v.1 - Real.sin α * v.2, Real.sin α * v.1 + Real.cos α * v.2)
  have hrot_cd : ∀ α, ContDiff ℝ 1 (rotVec α) := fun α ↦ by dsimp [rotVec]; fun_prop
  refine le_antisymm ?_ ?_
  · refine horizVar_le_iff.mpr fun φ hφ ↦ ?_
    let ψ : ℝ × ℝ × ℝ → ℝ × ℝ := fun q ↦ rotVec θ (φ (symmRot (-θ) q))
    have hψ : IsHorizTestField (symmRot θ '' Ω) ψ := by
      refine ⟨(hrot_cd θ).comp (hφ.1.comp (contDiff_symmRot (-θ))), ?_, ?_, fun q ↦ by
        dsimp [ψ, rotVec]; rw [horizNorm_rot]; exact hφ.2.2.2 _⟩
      · refine HasCompactSupport.of_support_subset_isCompact
          (hasCompactSupport_comp_homeomorph hφ.2.1 (symmRotHomeomorph (-θ))) ?_
        intro q hq
        refine subset_closure ?_
        intro hzero
        apply hq
        have hzero' : φ (symmRot (-θ) q) = 0 := hzero
        change rotVec θ (φ (symmRot (-θ) q)) = 0
        rw [hzero']; simp [rotVec]
      · refine (closure_minimal (fun q hq ↦ ?_)
          ((symmRotHomeomorph (-θ)).isClosedEmbedding.isClosed_preimage (tsupport φ)
            (isClosed_tsupport φ))).trans ?_
        · refine subset_closure ?_
          intro hzero
          apply hq
          have hzero' : φ (symmRot (-θ) q) = 0 := hzero
          change rotVec θ (φ (symmRot (-θ) q)) = 0
          rw [hzero']; simp [rotVec]
        · intro q hq
          exact ⟨symmRot (-θ) q, hφ.2.2.1 hq, symmRot_symmRot_neg θ q⟩
    have hdiv : ∀ q, horizDiv φ q = horizDiv ψ (symmRot θ q) := fun q ↦ by
      have hφeq : (fun x ↦ (Real.cos θ * (ψ (symmRot θ x)).1 + Real.sin θ * (ψ (symmRot θ x)).2,
          -Real.sin θ * (ψ (symmRot θ x)).1 + Real.cos θ * (ψ (symmRot θ x)).2)) = φ := by
        ext x <;> dsimp [ψ, rotVec] <;> rw [symmRot_neg_symmRot]
        · linear_combination (φ x).1 * (Real.cos_sq_add_sin_sq θ)
        · linear_combination (φ x).2 * (Real.cos_sq_add_sin_sq θ)
      have h1 := horizDiv_rot θ q (φ := ψ) (hψ.1.differentiable one_ne_zero _)
      simpa only [hφeq] using h1
    have hint : ∫ q, (f ∘ symmRot θ) q * horizDiv φ q ∂volume =
        ∫ q, f q * horizDiv ψ q ∂volume := by
      let e := (symmRotHomeomorph θ).toMeasurableEquiv
      have hmp : MeasurePreserving e volume volume := measurePreserving_symmRot θ
      have heq : (fun q ↦ (f ∘ symmRot θ) q * horizDiv φ q) =
          fun q ↦ (fun r ↦ f r * horizDiv ψ r) (e q) := by
        ext q; simp [hdiv q, e, symmRotHomeomorph]
      rw [heq]
      exact hmp.integral_comp' (fun r ↦ f r * horizDiv ψ r)
    rw [hint]
    exact ofReal_integral_le_horizVar hψ
  · refine horizVar_le_iff.mpr fun ψ hψ ↦ ?_
    let φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun q ↦ rotVec (-θ) (ψ (symmRot θ q))
    have hφ : IsHorizTestField Ω φ := by
      refine ⟨(hrot_cd (-θ)).comp (hψ.1.comp (contDiff_symmRot θ)), ?_, ?_, fun q ↦ by
        dsimp [φ, rotVec]; rw [horizNorm_rot]; exact hψ.2.2.2 _⟩
      · refine HasCompactSupport.of_support_subset_isCompact
          (hasCompactSupport_comp_homeomorph hψ.2.1 (symmRotHomeomorph θ)) ?_
        intro q hq
        refine subset_closure ?_
        intro hzero
        apply hq
        have hzero' : ψ (symmRot θ q) = 0 := hzero
        change rotVec (-θ) (ψ (symmRot θ q)) = 0
        rw [hzero']; simp [rotVec]
      · refine (closure_minimal (fun q hq ↦ ?_)
          ((symmRotHomeomorph θ).isClosedEmbedding.isClosed_preimage (tsupport ψ)
            (isClosed_tsupport ψ))).trans ?_
        · refine subset_closure ?_
          intro hzero
          apply hq
          have hzero' : ψ (symmRot θ q) = 0 := hzero
          change rotVec (-θ) (ψ (symmRot θ q)) = 0
          rw [hzero']; simp [rotVec]
        · intro q hq
          obtain ⟨x, hx, hxq⟩ := hψ.2.2.1 hq
          have hxq' : x = q := by
            have h1 := congrArg (symmRot (-θ)) hxq
            change symmRot (-θ) (symmRot θ x) = symmRot (-θ) (symmRot θ q) at h1
            simpa [symmRot_neg_symmRot] using h1
          exact hxq' ▸ hx
    have hdiv : ∀ q, horizDiv φ q = horizDiv ψ (symmRot θ q) := fun q ↦ by
      have hφeq : φ = fun x ↦
          (Real.cos θ * (ψ (symmRot θ x)).1 + Real.sin θ * (ψ (symmRot θ x)).2,
          -Real.sin θ * (ψ (symmRot θ x)).1 + Real.cos θ * (ψ (symmRot θ x)).2) := by
        ext x <;> simp [φ, rotVec, Real.cos_neg, Real.sin_neg]
      rw [hφeq]
      exact horizDiv_rot θ q (hψ.1.differentiable one_ne_zero _)
    have hint : ∫ q, f q * horizDiv ψ q ∂volume =
        ∫ q, (f ∘ symmRot θ) q * horizDiv φ q ∂volume := by
      let e := (symmRotHomeomorph θ).toMeasurableEquiv
      have hmp : MeasurePreserving e volume volume := measurePreserving_symmRot θ
      have heq : (fun q ↦ (f ∘ symmRot θ) q * horizDiv φ q) =
          fun q ↦ (fun r ↦ f r * horizDiv ψ r) (e q) := by
        ext q; simp [hdiv q, e, symmRotHomeomorph]
      rw [heq]
      exact (hmp.integral_comp' (fun r ↦ f r * horizDiv ψ r)).symm
    rw [hint]
    exact ofReal_integral_le_horizVar hφ

/-- Rotation invariance of horizontal perimeter:
`P_ℍ(R_θ '' E; R_θ '' Ω) = P_ℍ(E; Ω)`. -/
theorem horizPerim_image_symmRot (θ : ℝ) (E Ω : Set (ℝ × ℝ × ℝ)) :
    horizPerim (symmRot θ '' E) (symmRot θ '' Ω) = horizPerim E Ω := by
  rw [horizPerim_def, horizPerim_def, ← horizVar_comp_symmRot θ]
  congr 1; ext q
  have hmem : symmRot θ q ∈ symmRot θ '' E ↔ q ∈ E := by
    constructor
    · rintro ⟨x, hx, hxq⟩
      have hxq' : x = q := by
        have := congrArg (symmRot (-θ)) hxq
        simpa [symmRot_neg_symmRot] using this
      exact hxq' ▸ hx
    · exact fun hq ↦ ⟨q, hq, rfl⟩
  by_cases hq : q ∈ E <;> simp [hmem, hq]

/-- Degree-3 homogeneity of horizontal total variation under parabolic dilations:
`Var_ℍ(f; δ_r '' Ω) = |r|^3 * Var_ℍ(f ∘ δ_r; Ω)` for `r ≠ 0`. -/
theorem horizVar_image_symmDilation {r : ℝ} (hr : r ≠ 0) (f : ℝ × ℝ × ℝ → ℝ)
    (Ω : Set (ℝ × ℝ × ℝ)) :
    horizVar f (symmDilation r '' Ω) =
      ENNReal.ofReal (|r| ^ 3) * horizVar (f ∘ symmDilation r) Ω := by
  have hrpos : 0 < |r| := abs_pos.mpr hr
  have hpow3_pos : 0 < |r| ^ 3 := pow_pos hrpos 3
  have hpow4 : (|r| ^ 4 : ℝ) = |r| * |r| ^ 3 := by ring
  refine le_antisymm ?_ ?_
  · refine horizVar_le_iff.mpr fun ψ hψ ↦ ?_
    let sgn : ℝ := if 0 < r then 1 else -1
    have hsgn_abs : |sgn| = 1 := by by_cases h : 0 < r <;> simp [sgn, h]
    have hsgn_mul : sgn * r = |r| := by
      by_cases h : 0 < r
      · simp [sgn, h, abs_of_pos h]
      · simp [sgn, h, abs_of_nonpos (le_of_not_gt h)]
    let φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun q ↦ sgn • ψ (symmDilation r q)
    have hφ : IsHorizTestField Ω φ := by
      refine ⟨(contDiff_const (c := sgn)).smul (hψ.1.comp (contDiff_symmDilation r)), ?_, ?_,
        fun q ↦ by dsimp [φ]; rw [horizNorm_smul, hsgn_abs, one_mul]; exact hψ.2.2.2 _⟩
      · refine HasCompactSupport.of_support_subset_isCompact
          (hasCompactSupport_comp_homeomorph hψ.2.1 (symmDilationHomeomorph hr)) ?_
        intro q hq; refine subset_closure ?_
        intro hzero; apply hq
        have hzero' : ψ (symmDilation r q) = 0 := hzero
        change sgn • ψ (symmDilation r q) = 0; rw [hzero', smul_zero]
      · refine (closure_minimal (fun q hq ↦ ?_)
          ((symmDilationHomeomorph hr).isClosedEmbedding.isClosed_preimage (tsupport ψ)
            (isClosed_tsupport ψ))).trans ?_
        · refine subset_closure ?_
          intro hzero; apply hq
          have hzero' : ψ (symmDilation r q) = 0 := hzero
          change sgn • ψ (symmDilation r q) = 0; rw [hzero', smul_zero]
        · intro q hq
          obtain ⟨x, hx, hxq⟩ := hψ.2.2.1 hq
          have hxq' : x = q := by
            have h1 := congrArg (symmDilation r⁻¹) hxq
            change symmDilation r⁻¹ (symmDilation r x) =
                symmDilation r⁻¹ (symmDilation r q) at h1
            simpa [symmDilation_symmDilation, inv_mul_cancel₀ hr] using h1
          exact hxq' ▸ hx
    have hdiv : ∀ q, horizDiv φ q = |r| * horizDiv ψ (symmDilation r q) := fun q ↦ by
      have h1 : φ = fun q ↦ sgn • (ψ ∘ symmDilation r) q := rfl
      rw [h1, horizDiv_const_smul,
        horizDiv_comp_symmDilation r q (hψ.1.differentiable one_ne_zero _),
        ← mul_assoc, hsgn_mul]
    have hint : ∫ q, f q * horizDiv ψ q ∂volume =
        |r| ^ 3 * ∫ q, (f ∘ symmDilation r) q * horizDiv φ q ∂volume := by
      have hchg := integral_comp_symmDilation hr (fun q ↦ f q * horizDiv ψ q)
      have hintegrand : ∀ q, (f ∘ symmDilation r) q * horizDiv φ q =
          |r| * (f (symmDilation r q) * horizDiv ψ (symmDilation r q)) := fun q ↦ by
        simp [hdiv q]; ring
      simp_rw [hintegrand, integral_const_mul]
      rw [← mul_assoc, mul_comm (|r| ^ 3) |r|, ← hpow4]
      have hneq : |r| ^ 4 ≠ 0 := pow_ne_zero 4 hrpos.ne'
      have := congrArg (fun t ↦ |r| ^ 4 * t) hchg
      simpa [← mul_assoc, mul_inv_cancel₀ hneq] using this.symm
    rw [hint, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (ofReal_integral_le_horizVar hφ) _
  · have hpos_e : ENNReal.ofReal (|r| ^ 3) ≠ 0 := (ENNReal.ofReal_pos.mpr hpow3_pos).ne'
    have htop_e : ENNReal.ofReal (|r| ^ 3) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hpos_e) (Or.inl htop_e)]
    refine horizVar_le_iff.mpr fun φ hφ ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos_e) (Or.inl htop_e)]
    let sgn : ℝ := if 0 < r then 1 else -1
    have hsgn_abs : |sgn| = 1 := by by_cases h : 0 < r <;> simp [sgn, h]
    have hsgn_mul : sgn * r⁻¹ = |r|⁻¹ := by
      by_cases h : 0 < r
      · simp [sgn, h, abs_of_pos h]
      · simp [sgn, h, abs_of_nonpos (le_of_not_gt h), inv_neg]
    let ψ : ℝ × ℝ × ℝ → ℝ × ℝ := fun q ↦ sgn • φ (symmDilation r⁻¹ q)
    have hψ : IsHorizTestField (symmDilation r '' Ω) ψ := by
      refine ⟨(contDiff_const (c := sgn)).smul (hφ.1.comp (contDiff_symmDilation r⁻¹)), ?_, ?_,
        fun q ↦ by dsimp [ψ]; rw [horizNorm_smul, hsgn_abs, one_mul]; exact hφ.2.2.2 _⟩
      · refine HasCompactSupport.of_support_subset_isCompact
          (hasCompactSupport_comp_homeomorph hφ.2.1 (symmDilationHomeomorph (inv_ne_zero hr))) ?_
        intro q hq; refine subset_closure ?_
        intro hzero; apply hq
        have hzero' : φ (symmDilation r⁻¹ q) = 0 := hzero
        change sgn • φ (symmDilation r⁻¹ q) = 0; rw [hzero', smul_zero]
      · refine (closure_minimal (fun q hq ↦ ?_)
          ((symmDilationHomeomorph (inv_ne_zero hr)).isClosedEmbedding.isClosed_preimage
            (tsupport φ) (isClosed_tsupport φ))).trans ?_
        · refine subset_closure ?_
          intro hzero; apply hq
          have hzero' : φ (symmDilation r⁻¹ q) = 0 := hzero
          change sgn • φ (symmDilation r⁻¹ q) = 0; rw [hzero', smul_zero]
        · intro q hq
          exact ⟨symmDilation r⁻¹ q, hφ.2.2.1 hq, by
            rw [symmDilation_symmDilation, mul_inv_cancel₀ hr, symmDilation_one]⟩
    have hdiv : ∀ q, horizDiv ψ (symmDilation r q) = |r|⁻¹ * horizDiv φ q := fun q ↦ by
      have h1 : ψ = fun q ↦ sgn • (φ ∘ symmDilation r⁻¹) q := rfl
      rw [h1, horizDiv_const_smul,
        horizDiv_comp_symmDilation r⁻¹ (symmDilation r q) (hφ.1.differentiable one_ne_zero _),
        symmDilation_symmDilation, inv_mul_cancel₀ hr, symmDilation_one, ← mul_assoc, hsgn_mul]
    have hint : |r| ^ 3 * ∫ q, (f ∘ symmDilation r) q * horizDiv φ q ∂volume =
        ∫ q, f q * horizDiv ψ q ∂volume := by
      have hchg := integral_comp_symmDilation hr (fun q ↦ f q * horizDiv ψ q)
      have hintegrand : ∀ q, f (symmDilation r q) * horizDiv ψ (symmDilation r q) =
          |r|⁻¹ * ((f ∘ symmDilation r) q * horizDiv φ q) := fun q ↦ by
        simp [hdiv q]; ring
      simp_rw [hintegrand, integral_const_mul] at hchg
      have h1 := congrArg (fun t ↦ |r| ^ 4 * t) hchg
      dsimp at h1
      rw [← mul_assoc] at h1
      have hpow_lhs : |r| ^ 4 * |r|⁻¹ = |r| ^ 3 := by field_simp [hrpos.ne']
      have hpow_rhs : |r| ^ 4 * |r|⁻¹ ^ 4 = 1 := by field_simp [hrpos.ne']
      rw [hpow_lhs, ← mul_assoc, hpow_rhs, one_mul] at h1
      exact h1
    rw [mul_comm, ← ENNReal.ofReal_mul (by positivity), hint]
    exact ofReal_integral_le_horizVar hψ

/-- Degree-3 homogeneity of horizontal perimeter under parabolic dilations:
`P_ℍ(δ_r '' E; δ_r '' Ω) = |r|^3 * P_ℍ(E; Ω)` for `r ≠ 0`. -/
theorem horizPerim_image_symmDilation {r : ℝ} (hr : r ≠ 0) (E Ω : Set (ℝ × ℝ × ℝ)) :
    horizPerim (symmDilation r '' E) (symmDilation r '' Ω) =
      ENNReal.ofReal (|r| ^ 3) * horizPerim E Ω := by
  rw [horizPerim_def, horizPerim_def, horizVar_image_symmDilation hr]
  congr 2; ext q
  have hmem : symmDilation r q ∈ symmDilation r '' E ↔ q ∈ E := by
    constructor
    · rintro ⟨x, hx, hxq⟩
      have hxq' : x = q := by
        have := congrArg (symmDilation r⁻¹) hxq
        simpa [symmDilation_symmDilation, inv_mul_cancel₀ hr] using this
      exact hxq' ▸ hx
    · exact fun hq ↦ ⟨q, hq, rfl⟩
  by_cases hq : q ∈ E <;> simp [hmem, hq]

/-- Degree-3 homogeneity of global horizontal perimeter under parabolic dilations (`r ≠ 0`). -/
theorem horizPerim_image_symmDilation_univ {r : ℝ} (hr : r ≠ 0) (E : Set (ℝ × ℝ × ℝ)) :
    horizPerim (symmDilation r '' E) univ = ENNReal.ofReal (|r| ^ 3) * horizPerim E univ := by
  have huniv : symmDilation r '' (univ : Set (ℝ × ℝ × ℝ)) = univ := by
    ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨symmDilation r⁻¹ p, trivial, by
      rw [symmDilation_symmDilation, mul_inv_cancel₀ hr, symmDilation_one]⟩⟩
  simpa [huniv] using horizPerim_image_symmDilation hr E univ

end Invariance

/-! ### 4. Integration by Parts, Horizontal Gradient Bound, and Non-Vacuity Witness -/

section SmoothIBP

/-- Integration by parts for a `C¹` function `f` against a compactly supported `C¹` horizontal
vector field `φ`: `∫ f · div_ℍ φ = -∫ ⟨∇_ℍ f, φ⟩`. -/
theorem integral_mul_horizDiv_eq_neg_integral_horizGrad {f : ℝ × ℝ × ℝ → ℝ}
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    ∫ p, f p * horizDiv φ p ∂volume =
      -∫ p, ((horizGrad f p).1 * (φ p).1 + (horizGrad f p).2 * (φ p).2) ∂volume := by
  have hsmul_cd : ContDiff ℝ 1 (fun p ↦ f p • φ p) := hf.smul hφ
  have hsmul_supp : HasCompactSupport (fun p ↦ f p • φ p) :=
    HasCompactSupport.smul_left (f := f) hsupp
  have hzero : ∫ p, horizDiv (fun q ↦ f q • φ q) p ∂volume = 0 :=
    Heisenberg.integral_horizDiv_eq_zero hsmul_cd hsmul_supp
  have hpt : ∀ p, horizDiv (fun q ↦ f q • φ q) p =
      f p * horizDiv φ p + ((horizGrad f p).1 * (φ p).1 + (horizGrad f p).2 * (φ p).2) :=
    fun p ↦ by
      rw [horizDiv_smul (hf.differentiable one_ne_zero p) (hφ.differentiable one_ne_zero p),
        horizGrad_def]
      ring
  have hint1 : Integrable (fun p ↦ f p * horizDiv φ p) volume :=
    (hf.continuous.mul (continuous_horizDiv_of_contDiff hφ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦
        tsupport_horizDiv_subset (subset_closure fun h0 ↦ hp (by simp [h0])))
  have hgrad_cont : Continuous (horizGrad f) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_vecX).prodMk
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_vecY)
  have hint2 : Integrable (fun p ↦ (horizGrad f p).1 * (φ p).1 + (horizGrad f p).2 * (φ p).2)
      volume := by
    have hcont : Continuous (fun p ↦ (horizGrad f p).1 * (φ p).1 + (horizGrad f p).2 * (φ p).2) :=
      ((continuous_fst.comp hgrad_cont).mul (continuous_fst.comp hφ.continuous)).add
        ((continuous_snd.comp hgrad_cont).mul (continuous_snd.comp hφ.continuous))
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦ subset_closure fun h0 ↦
        hp (by simp [h0]))
  simp_rw [hpt] at hzero
  rw [integral_add hint1 hint2] at hzero
  linarith

/-- For a `C¹` function `f`, its horizontal total variation on `Ω` is bounded above by the
integral of the Euclidean norm of its horizontal gradient over `Ω`:
`Var_ℍ(f; Ω) ≤ ∫⁻ p in Ω, ENNReal.ofReal (horizNorm (horizGrad f p))`. -/
theorem horizVar_le_lintegral_horizGrad {f : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hf : ContDiff ℝ 1 f) :
    horizVar f Ω ≤ ∫⁻ p in Ω, ENNReal.ofReal (horizNorm (horizGrad f p)) ∂volume := by
  refine horizVar_le_iff.mpr fun φ hφ ↦ ?_
  rw [integral_mul_horizDiv_eq_neg_integral_horizGrad hf hφ.1 hφ.2.1]
  have hgrad_cont : Continuous (horizGrad f) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_vecX).prodMk
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_vecY)
  have hle_abs : -∫ p, ((horizGrad f p).1 * (φ p).1 + (horizGrad f p).2 * (φ p).2) ∂volume ≤
      ∫ p, |(horizGrad f p).1 * (φ p).1 + (horizGrad f p).2 * (φ p).2| ∂volume :=
    (neg_le_abs _).trans (abs_integral_le_integral_abs)
  have hint_abs : Integrable
      (fun p ↦ |(horizGrad f p).1 * (φ p).1 + (horizGrad f p).2 * (φ p).2|) volume := by
    have hcont : Continuous (fun p ↦
        |(horizGrad f p).1 * (φ p).1 + (horizGrad f p).2 * (φ p).2|) :=
      (((continuous_fst.comp hgrad_cont).mul (continuous_fst.comp hφ.1.continuous)).add
        ((continuous_snd.comp hgrad_cont).mul (continuous_snd.comp hφ.1.continuous))).abs
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hφ.2.1 fun p hp ↦ subset_closure fun h0 ↦
        hp (by simp [h0]))
  refine (ENNReal.ofReal_le_ofReal hle_abs).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
  have hbound : ∀ p, ENNReal.ofReal |(horizGrad f p).1 * (φ p).1 + (horizGrad f p).2 * (φ p).2| ≤
      Ω.indicator (fun q ↦ ENNReal.ofReal (horizNorm (horizGrad f q))) p := fun p ↦ by
    by_cases hp : p ∈ Ω
    · rw [indicator_of_mem hp]
      exact ENNReal.ofReal_le_ofReal <|
        (abs_inner_le_horizNorm _ _).trans
          (mul_le_of_le_one_right (horizNorm_nonneg _) (hφ.2.2.2 p))
    · have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hp (hφ.2.2.1 hmem)
      simp [hp, h0]
  exact (lintegral_mono hbound).trans (lintegral_indicator_le _ _)

/-- Non-vacuity witness: the vertical half-space `{p : ℝ × ℝ × ℝ | p.1 < 0}` has strictly positive
horizontal perimeter in `ℝ³`. -/
theorem horizPerim_halfSpace_pos :
    0 < horizPerim {p : ℝ × ℝ × ℝ | p.1 < 0} univ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ (b p.1 * b p.2.1 * b p.2.2, 0)
  have hb_cd : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  have hb_nonneg : ∀ t, 0 ≤ b t := fun _ ↦ b.nonneg
  have hb_le_one : ∀ t, b t ≤ 1 := fun _ ↦ b.le_one
  have hb_supp : ∀ t, 2 ≤ |t| → b t = 0 := fun t ht ↦ by
    refine b.zero_of_le_dist ?_
    simpa [Real.dist_eq, b] using ht
  have hφ : IsHorizTestField univ φ := by
    refine ⟨((hb_cd.comp contDiff_fst).mul (hb_cd.comp (contDiff_fst.comp contDiff_snd))).mul
        (hb_cd.comp (contDiff_snd.comp contDiff_snd)) |>.prodMk contDiff_const, ?_, subset_univ _,
      fun p ↦ ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (-2 : ℝ)) (b := 2) |>.prod
          ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2))))
        fun p hp ↦ ?_
      have hne : b p.1 * b p.2.1 * b p.2.2 ≠ 0 := by
        intro h0; apply hp; change (b p.1 * b p.2.1 * b p.2.2, (0 : ℝ)) = 0; simp [h0]
      have h1 : b p.1 ≠ 0 := fun h ↦ hne (by simp [h])
      have h2 : b p.2.1 ≠ 0 := fun h ↦ hne (by simp [h])
      have h3 : b p.2.2 ≠ 0 := fun h ↦ hne (by simp [h])
      exact ⟨abs_le.mp (le_of_not_ge fun hge ↦ h1 (hb_supp _ hge)),
        abs_le.mp (le_of_not_ge fun hge ↦ h2 (hb_supp _ hge)),
        abs_le.mp (le_of_not_ge fun hge ↦ h3 (hb_supp _ hge))⟩
    · rw [horizNorm_def]
      change √((b p.1 * b p.2.1 * b p.2.2) ^ 2 + 0 ^ 2) ≤ 1
      have hnn : 0 ≤ b p.1 * b p.2.1 * b p.2.2 :=
        mul_nonneg (mul_nonneg (hb_nonneg _) (hb_nonneg _)) (hb_nonneg _)
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hnn]
      calc b p.1 * b p.2.1 * b p.2.2
          ≤ (1 * 1) * 1 := by
            refine mul_le_mul (mul_le_mul (hb_le_one _) (hb_le_one _) (hb_nonneg _) zero_le_one)
              (hb_le_one _) (hb_nonneg _) (by norm_num)
        _ = 1 := by norm_num
  have hdiv : ∀ p : ℝ × ℝ × ℝ, horizDiv φ p =
      deriv b p.1 * b p.2.1 * b p.2.2 - (p.2.1 / 2) * b p.1 * b p.2.1 * deriv b p.2.2 := by
    intro p
    rw [horizDiv_def, derivX_def, derivY_def]
    have hsnd_zero : fderiv ℝ (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) p = 0 := fderiv_const_apply (0 : ℝ)
    change fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ b q.1 * b q.2.1 * b q.2.2) p (vecX p) +
        fderiv ℝ (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) p (vecY p) = _
    rw [hsnd_zero, zero_apply, add_zero]
    have hd1 := (hb_cd.differentiable one_ne_zero p.1).hasDerivAt.hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
    have hd2 := (hb_cd.differentiable one_ne_zero p.2.1).hasDerivAt.hasFDerivAt.comp p
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have hd3 := (hb_cd.differentiable one_ne_zero p.2.2).hasDerivAt.hasFDerivAt.comp p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have hprod := (hd1.mul hd2).mul hd3
    have hfn :
        (((b ∘ Prod.fst) *
          (b ∘ ⇑((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) *
          (b ∘ ⇑((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) =
        fun q : ℝ × ℝ × ℝ ↦ b q.1 * b q.2.1 * b q.2.2 := funext fun _ ↦ rfl
    rw [← hfn, hprod.fderiv]
    simp [vecX_def]; ring
  have hb_int : Integrable (b : ℝ → ℝ) volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hdb_cont : Continuous (deriv b) := hb_cd.continuous_deriv le_rfl
  have hdb_supp : HasCompactSupport (deriv b) :=
    HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport
      (subset_closure.trans (tsupport_deriv_subset (𝕜 := ℝ)))
  have hdb_int : Integrable (deriv b) volume :=
    hdb_cont.integrable_of_hasCompactSupport hdb_supp
  have hdb_int_zero : ∫ z, deriv b z ∂volume = 0 := by
    have heq : ∫ z, deriv b z ∂volume = ∫ z in (-2 : ℝ)..2, deriv b z := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
        ← integral_Icc_eq_integral_Ioc]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
      have hgt : 2 < |z| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hz
        rcases hz with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : (b : ℝ → ℝ) =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hgt] with w hw
        exact hb_supp w hw.le
      rw [hev.deriv_eq, deriv_const]
    rw [heq, intervalIntegral.integral_deriv_eq_sub
      (fun z _ ↦ hb_cd.differentiable one_ne_zero z)
      (hdb_cont.intervalIntegrable _ _)]
    rw [hb_supp 2 (by norm_num), hb_supp (-2) (by norm_num), sub_self]
  have hdb_int_neg : ∫ x, (Iio (0 : ℝ)).indicator (deriv b) x ∂volume = 1 := by
    have heq : ∫ x, (Iio (0 : ℝ)).indicator (deriv b) x ∂volume =
        ∫ x in (-2 : ℝ)..0, deriv b x := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 0),
        ← integral_Ico_eq_integral_Ioc, ← integral_indicator measurableSet_Ico]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx0 : x < 0
      · by_cases hx2 : -2 ≤ x
        · simp [mem_Ico, hx0, hx2]
        · push Not at hx2
          have hgt : 2 < |x| := by rw [abs_of_neg hx0]; linarith
          have hev : (b : ℝ → ℝ) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
            filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hgt] with w hw
            exact hb_supp w hw.le
          have h0 : deriv b x = 0 := by rw [hev.deriv_eq, deriv_const]
          simp [mem_Ico, hx0, not_le.mpr hx2, h0]
      · simp [mem_Ico, hx0]
    rw [heq, intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ hb_cd.differentiable one_ne_zero x)
      (hdb_cont.intervalIntegrable _ _)]
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    rw [hb0, hb_supp (-2) (by norm_num), sub_zero]
  have hb_int_pos : 0 < ∫ t, b t ∂volume := by
    have hcont_pos : ∀ t ∈ Icc (-1 : ℝ) 1, (1 : ℝ) ≤ b t := fun t ht ↦ by
      have : b t = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact abs_le.mpr ht)
      exact this.ge
    have hvol : (0 : ℝ) < (volume (Icc (-1 : ℝ) 1)).toReal := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have hle : (volume (Icc (-1 : ℝ) 1)).toReal * 1 ≤ ∫ t in Icc (-1 : ℝ) 1, b t ∂volume := by
      have h1 : ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) ∂volume = (volume (Icc (-1 : ℝ) 1)).toReal * 1 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
      rw [← h1]
      exact setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hb_int.integrableOn measurableSet_Icc hcont_pos
    have hle2 : ∫ t in Icc (-1 : ℝ) 1, b t ∂volume ≤ ∫ t, b t ∂volume :=
      setIntegral_le_integral hb_int (ae_of_all _ hb_nonneg)
    linarith
  have hmain_int : ∫ p, {p : ℝ × ℝ × ℝ | p.1 < 0}.indicator (fun _ ↦ (1 : ℝ)) p * horizDiv φ p
      ∂volume = (∫ t, b t ∂volume) ^ 2 := by
    have hsplit : ∀ p : ℝ × ℝ × ℝ,
        {p : ℝ × ℝ × ℝ | p.1 < 0}.indicator (fun _ ↦ (1 : ℝ)) p * horizDiv φ p =
        ((Iio (0 : ℝ)).indicator (deriv b) p.1 * (b p.2.1 * b p.2.2)) -
        ((Iio (0 : ℝ)).indicator (b : ℝ → ℝ) p.1 * ((p.2.1 / 2 * b p.2.1) * deriv b p.2.2)) := by
      intro p
      rw [hdiv p]
      by_cases hp : p.1 < 0 <;> simp [Set.mem_ofPred_eq, hp]; ring
    simp_rw [hsplit]
    have hI1 : Integrable (fun p : ℝ × ℝ × ℝ ↦
        (Iio (0 : ℝ)).indicator (deriv b) p.1 * (b p.2.1 * b p.2.2)) volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact (hdb_int.indicator measurableSet_Iio).mul_prod (hb_int.mul_prod hb_int)
    have hyb_int : Integrable (fun y : ℝ ↦ y / 2 * b y) volume :=
      ((continuous_id.div_const 2).mul b.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left b.hasCompactSupport)
    have hI2 : Integrable (fun p : ℝ × ℝ × ℝ ↦
        (Iio (0 : ℝ)).indicator (b : ℝ → ℝ) p.1 * ((p.2.1 / 2 * b p.2.1) * deriv b p.2.2))
        volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact (hb_int.indicator measurableSet_Iio).mul_prod (hyb_int.mul_prod hdb_int)
    rw [integral_sub hI1 hI2]
    have hterm1 : ∫ p : ℝ × ℝ × ℝ,
        (Iio (0 : ℝ)).indicator (deriv b) p.1 * (b p.2.1 * b p.2.2) ∂volume =
        (∫ t, b t ∂volume) ^ 2 := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      rw [integral_prod_mul (f := (Iio (0 : ℝ)).indicator (deriv b))
        (g := fun yz : ℝ × ℝ ↦ b yz.1 * b yz.2)]
      rw [integral_prod_mul (f := (b : ℝ → ℝ)) (g := (b : ℝ → ℝ)), hdb_int_neg, one_mul, sq]
    have hterm2 : ∫ p : ℝ × ℝ × ℝ,
        (Iio (0 : ℝ)).indicator (b : ℝ → ℝ) p.1 * ((p.2.1 / 2 * b p.2.1) * deriv b p.2.2)
        ∂volume = 0 := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      rw [integral_prod_mul (f := (Iio (0 : ℝ)).indicator (b : ℝ → ℝ))
        (g := fun yz : ℝ × ℝ ↦ (yz.1 / 2 * b yz.1) * deriv b yz.2)]
      rw [integral_prod_mul (f := fun y : ℝ ↦ y / 2 * b y) (g := deriv b),
        hdb_int_zero, mul_zero, mul_zero]
    rw [hterm1, hterm2, sub_zero]
  have hle := ofReal_integral_le_horizVar
    (f := {p : ℝ × ℝ × ℝ | p.1 < 0}.indicator (fun _ ↦ (1 : ℝ))) hφ
  rw [hmain_int, ← horizPerim_def] at hle
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hb_int_pos)) hle

end SmoothIBP

end Heisenberg
