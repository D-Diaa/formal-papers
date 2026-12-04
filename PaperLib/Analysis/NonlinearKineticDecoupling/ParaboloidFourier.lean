module

public import PaperLib.Analysis.NonlinearKineticDecoupling.LpDecoupling
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Paraboloid Fourier Support, Rescaling, and Enlarged-Cap Decoupling

Core definitions for the `d`-dimensional paraboloid caps and Fourier-supported function spaces,
exact `p = 2` Plancherel orthogonality and trivial bounds, bounded-support Fourier inversion and
reproducing convolution, exact parabolic affine rescaling invariance, monotonicity in scale `N`,
and enlarged-cap decoupling via residue-class decomposition.

## Main declarations

* `MeasureTheory.paraboloidCriticalExponent`, `MeasureTheory.paraboloidCap`,
  `MeasureTheory.flatCap`, `MeasureTheory.fourierSupportedIn`, `MeasureTheory.paraboloidCapTol`.
* `MeasureTheory.diagCLE`, `MeasureTheory.anisoScaleCLE`, `MeasureTheory.parabolicShearCLE`,
  `MeasureTheory.parabolicScaleCLE`, `MeasureTheory.parabolicRescaleCLE`,
  `MeasureTheory.paraboloidLift`, `MeasureTheory.paraboloidFreqMap`.
* `MeasureTheory.ae_eq_fourierInv_fourier_of_bounded`,
  `MeasureTheory.memLp_of_fourierSupportedIn_bounded`,
  `MeasureTheory.ae_eq_convolution_of_fourier_eq_one`,
  `MeasureTheory.mul_fourierInv_mem_fourierSupportedIn`.
* `MeasureTheory.hasLpDecoupling_paraboloidCap_mono`,
  `MeasureTheory.hasLpDecoupling_paraboloidCapTol`.
-/

@[expose] public section

open Set Function Finset Filter
open scoped BigOperators ENNReal NNReal FourierTransform InnerProductSpace Convolution

namespace MeasureTheory

/-! ### Core paraboloid cap and Fourier-support definitions -/

section Defs

/-- Critical Bourgain–Demeter `ℓ^2` decoupling exponent `2(d + 2) / d` for the `d`-dimensional
paraboloid in `ℝ^{d + 1}` (equals `6` for the parabola `d = 1` and `4` for `d = 2`). -/
noncomputable def paraboloidCriticalExponent (d : ℕ) : ℝ≥0∞ :=
  ((2 * (d + 2) : ℕ) : ℝ≥0∞) / (d : ℝ≥0∞)

/-- Definitional unfolding of `paraboloidCriticalExponent`. -/
lemma paraboloidCriticalExponent_def (d : ℕ) :
    paraboloidCriticalExponent d = ((2 * (d + 2) : ℕ) : ℝ≥0∞) / (d : ℝ≥0∞) := rfl

/-- For the parabola `d = 1`, the critical decoupling exponent equals `6`. -/
@[simp] lemma paraboloidCriticalExponent_one : paraboloidCriticalExponent 1 = 6 := by
  simp [paraboloidCriticalExponent]

/-- For the paraboloid `d = 2`, the critical decoupling exponent equals `4`. -/
@[simp] lemma paraboloidCriticalExponent_two : paraboloidCriticalExponent 2 = 4 := by
  rw [paraboloidCriticalExponent]; norm_num
  rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num,
    ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

/-- For `1 ≤ d`, the critical paraboloid decoupling exponent is finite. -/
lemma paraboloidCriticalExponent_ne_top {d : ℕ} (hd : 1 ≤ d) :
    paraboloidCriticalExponent d ≠ ∞ :=
  ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.2 (by omega))

/-- Real value of `paraboloidCriticalExponent d` (equals `2(d + 2) / d` in `ℝ`). -/
lemma paraboloidCriticalExponent_toReal (d : ℕ) :
    (paraboloidCriticalExponent d).toReal = (2 * (d + 2) : ℝ) / d := by
  rw [paraboloidCriticalExponent, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]; push_cast; rfl

/-- For `1 ≤ d`, `2 < paraboloidCriticalExponent d`. -/
lemma two_lt_paraboloidCriticalExponent {d : ℕ} (hd : 1 ≤ d) :
    2 < paraboloidCriticalExponent d := by
  rw [← ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top (paraboloidCriticalExponent_ne_top hd),
    paraboloidCriticalExponent_toReal, show (2 : ℝ≥0∞).toReal = 2 by simp,
    lt_div_iff₀ (Nat.cast_pos.2 hd)]; linarith

/-- The `N⁻²`-neighborhood paraboloid cap in `ℝ^{d + 1}` above `∏ i, [k i / N, (k i + 1) / N)`. -/
def paraboloidCap (d N : ℕ) (k : Fin d → Fin N) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {ξ | (∀ i : Fin d, ((k i : ℕ) : ℝ) / N ≤ ξ (Fin.castSucc i) ∧
      ξ (Fin.castSucc i) < (((k i : ℕ) + 1 : ℕ) : ℝ) / N) ∧
    |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2| ≤ ((N : ℝ)⁻¹) ^ 2}

/-- Definitional unfolding of `paraboloidCap`. -/
lemma paraboloidCap_def (d N : ℕ) (k : Fin d → Fin N) :
    paraboloidCap d N k =
      {ξ | (∀ i : Fin d, ((k i : ℕ) : ℝ) / N ≤ ξ (Fin.castSucc i) ∧
          ξ (Fin.castSucc i) < (((k i : ℕ) + 1 : ℕ) : ℝ) / N) ∧
        |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2| ≤ ((N : ℝ)⁻¹) ^ 2} := rfl

/-- Membership criterion for `paraboloidCap d N k`. -/
@[simp, grind =] lemma mem_paraboloidCap_iff {d N : ℕ} {k : Fin d → Fin N}
    {ξ : EuclideanSpace ℝ (Fin (d + 1))} :
    ξ ∈ paraboloidCap d N k ↔
      (∀ i : Fin d, ((k i : ℕ) : ℝ) / N ≤ ξ (Fin.castSucc i) ∧
          ξ (Fin.castSucc i) < (((k i : ℕ) + 1 : ℕ) : ℝ) / N) ∧
        |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2| ≤ ((N : ℝ)⁻¹) ^ 2 := Iff.rfl

/-- Enlarged paraboloid cap with horizontal tolerance `a / N` and vertical thickness `b / N²`. -/
def paraboloidCapTol (d N : ℕ) (a b : ℝ) (k : Fin d → Fin N) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {ξ | (∀ i : Fin d, ((k i : ℕ) : ℝ) / N - a / N ≤ ξ (Fin.castSucc i) ∧
      ξ (Fin.castSucc i) ≤ (((k i : ℕ) + 1 : ℕ) : ℝ) / N + a / N) ∧
    |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2| ≤ b * ((N : ℝ)⁻¹) ^ 2}

/-- Membership criterion for `paraboloidCapTol d N a b k`. -/
@[simp, grind =] lemma mem_paraboloidCapTol_iff {d N : ℕ} {a b : ℝ} {k : Fin d → Fin N}
    {ξ : EuclideanSpace ℝ (Fin (d + 1))} :
    ξ ∈ paraboloidCapTol d N a b k ↔
      (∀ i : Fin d, ((k i : ℕ) : ℝ) / N - a / N ≤ ξ (Fin.castSucc i) ∧
          ξ (Fin.castSucc i) ≤ (((k i : ℕ) + 1 : ℕ) : ℝ) / N + a / N) ∧
        |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2| ≤ b * ((N : ℝ)⁻¹) ^ 2 := Iff.rfl

/-- Every standard paraboloid cap sits inside `paraboloidCapTol d N a b k` for `0 ≤ a`, `1 ≤ b`. -/
lemma paraboloidCap_subset_paraboloidCapTol {d N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (k : Fin d → Fin N) :
    paraboloidCap d N k ⊆ paraboloidCapTol d N a b k := by
  intro ξ hξ
  rw [mem_paraboloidCap_iff] at hξ
  rw [mem_paraboloidCapTol_iff]
  refine ⟨fun i ↦ ?_, hξ.2.trans ?_⟩
  · have haN : 0 ≤ a / (N : ℝ) := div_nonneg ha (Nat.cast_nonneg N)
    exact ⟨by linarith [(hξ.1 i).1], by linarith [(hξ.1 i).2]⟩
  · nlinarith [sq_nonneg ((N : ℝ)⁻¹)]

/-- The flat hyperplane `N⁻²`-neighborhood cap in `ℝ^{d + 1}` above
`∏ i, [k i / N, (k i + 1) / N)`. -/
def flatCap (d N : ℕ) (k : Fin d → Fin N) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {ξ | (∀ i : Fin d, ((k i : ℕ) : ℝ) / N ≤ ξ (Fin.castSucc i) ∧
      ξ (Fin.castSucc i) < (((k i : ℕ) + 1 : ℕ) : ℝ) / N) ∧
    |ξ (Fin.last d)| ≤ ((N : ℝ)⁻¹) ^ 2}

/-- Definitional unfolding of `flatCap`. -/
lemma flatCap_def (d N : ℕ) (k : Fin d → Fin N) :
    flatCap d N k =
      {ξ | (∀ i : Fin d, ((k i : ℕ) : ℝ) / N ≤ ξ (Fin.castSucc i) ∧
          ξ (Fin.castSucc i) < (((k i : ℕ) + 1 : ℕ) : ℝ) / N) ∧
        |ξ (Fin.last d)| ≤ ((N : ℝ)⁻¹) ^ 2} := rfl

/-- Membership criterion for `flatCap d N k`. -/
@[simp, grind =] lemma mem_flatCap_iff {d N : ℕ} {k : Fin d → Fin N}
    {ξ : EuclideanSpace ℝ (Fin (d + 1))} :
    ξ ∈ flatCap d N k ↔
      (∀ i : Fin d, ((k i : ℕ) : ℝ) / N ≤ ξ (Fin.castSucc i) ∧
          ξ (Fin.castSucc i) < (((k i : ℕ) + 1 : ℕ) : ℝ) / N) ∧
        |ξ (Fin.last d)| ≤ ((N : ℝ)⁻¹) ^ 2 := Iff.rfl

private lemma disjoint_grid_slab {d N : ℕ} {k₁ k₂ : Fin d → Fin N} (h : k₁ ≠ k₂)
    {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (h₁ : ∀ i : Fin d, ((k₁ i : ℕ) : ℝ) / N ≤ ξ (Fin.castSucc i) ∧
      ξ (Fin.castSucc i) < (((k₁ i : ℕ) + 1 : ℕ) : ℝ) / N)
    (h₂ : ∀ i : Fin d, ((k₂ i : ℕ) : ℝ) / N ≤ ξ (Fin.castSucc i) ∧
      ξ (Fin.castSucc i) < (((k₂ i : ℕ) + 1 : ℕ) : ℝ) / N) : False := by
  have hex : ∃ i : Fin d, k₁ i ≠ k₂ i := by by_contra! hall; exact h (funext hall)
  rcases hex with ⟨i, hi⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Fin.pos (k₁ i)).ne')
  rcases Nat.lt_or_gt_of_ne (fun heq ↦ hi (Fin.ext heq)) with hlt | hgt
  · have hle : ((((k₁ i : ℕ) + 1 : ℕ) : ℝ)) / N ≤ ((k₂ i : ℕ) : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hN_pos.le
    linarith [(h₁ i).2, (h₂ i).1]
  · have hle : ((((k₂ i : ℕ) + 1 : ℕ) : ℝ)) / N ≤ ((k₁ i : ℕ) : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hN_pos.le
    linarith [(h₂ i).2, (h₁ i).1]

/-- Distinct grid indices produce pairwise disjoint paraboloid caps. -/
lemma disjoint_paraboloidCap {d N : ℕ} {k₁ k₂ : Fin d → Fin N} (h : k₁ ≠ k₂) :
    Disjoint (paraboloidCap d N k₁) (paraboloidCap d N k₂) :=
  Set.disjoint_left.2 fun _ h₁ h₂ ↦ disjoint_grid_slab h h₁.1 h₂.1

/-- Distinct grid indices produce pairwise disjoint flat hyperplane caps. -/
lemma disjoint_flatCap {d N : ℕ} {k₁ k₂ : Fin d → Fin N} (h : k₁ ≠ k₂) :
    Disjoint (flatCap d N k₁) (flatCap d N k₂) :=
  Set.disjoint_left.2 fun _ h₁ h₂ ↦ disjoint_grid_slab h h₁.1 h₂.1

/-- Complex-valued integrable functions on a finite-dimensional real inner product space `E`
whose Fourier transform vanishes outside `S`. -/
def fourierSupportedIn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (S : Set E) : Set (E → ℂ) :=
  {g | Integrable g volume ∧ ∀ ξ, ξ ∉ S → 𝓕 g ξ = 0}

section FourierSupportAPI
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Definitional unfolding of `fourierSupportedIn`. -/
lemma fourierSupportedIn_def (S : Set E) :
    fourierSupportedIn S = {g : E → ℂ | Integrable g volume ∧ ∀ ξ, ξ ∉ S → 𝓕 g ξ = 0} := rfl

/-- Membership criterion for `fourierSupportedIn S`. -/
@[simp, grind =] lemma mem_fourierSupportedIn_iff {S : Set E} {g : E → ℂ} :
    g ∈ fourierSupportedIn S ↔ Integrable g volume ∧ ∀ ξ, ξ ∉ S → 𝓕 g ξ = 0 := Iff.rfl

/-- The zero function belongs to `fourierSupportedIn S`. -/
lemma zero_mem_fourierSupportedIn (S : Set E) : (0 : E → ℂ) ∈ fourierSupportedIn S :=
  ⟨integrable_zero _ _ _, fun _ _ ↦ by simp [Real.fourier_eq]⟩

/-- `fourierSupportedIn S` is closed under pointwise addition. -/
lemma add_mem_fourierSupportedIn {S : Set E} {f g : E → ℂ}
    (hf : f ∈ fourierSupportedIn S) (hg : g ∈ fourierSupportedIn S) :
    f + g ∈ fourierSupportedIn S := by
  refine ⟨hf.1.add hg.1, fun ξ hξ ↦ ?_⟩
  rw [show 𝓕 (f + g) ξ = 𝓕 f ξ + 𝓕 g ξ by
    simp only [Real.fourier_eq, Pi.add_apply, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hf.1)
      ((Real.fourierIntegral_convergent_iff ξ).2 hg.1), hf.2 ξ hξ, hg.2 ξ hξ, add_zero]

/-- `fourierSupportedIn S` is closed under complex scalar multiplication. -/
lemma smul_mem_fourierSupportedIn {S : Set E} (c : ℂ) {f : E → ℂ}
    (hf : f ∈ fourierSupportedIn S) : c • f ∈ fourierSupportedIn S := by
  refine ⟨hf.1.smul c, fun ξ hξ ↦ ?_⟩
  rw [show 𝓕 (c • f) ξ = c • 𝓕 f ξ by
    simp only [Real.fourier_eq, Pi.smul_apply, smul_comm (𝐞 (-⟪_, ξ⟫_ℝ)) c]
    exact integral_smul c _, hf.2 ξ hξ, smul_zero]

/-- `fourierSupportedIn S` is closed under finite sums. -/
lemma sum_mem_fourierSupportedIn {ι : Type*} {s : Finset ι} {S : Set E} {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, f i ∈ fourierSupportedIn S) :
    (∑ i ∈ s, f i) ∈ fourierSupportedIn S := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero_mem_fourierSupportedIn S
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_fourierSupportedIn (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `fourierSupportedIn` is monotone in the frequency support set. -/
lemma fourierSupportedIn_mono {S₁ S₂ : Set E} (h : S₁ ⊆ S₂) :
    fourierSupportedIn S₁ ⊆ fourierSupportedIn S₂ :=
  fun _ hg ↦ ⟨hg.1, fun ξ hξ ↦ hg.2 ξ fun h1 ↦ hξ (h h1)⟩

end FourierSupportAPI

end Defs

/-! ### Exact `p = 2` Plancherel orthogonality and trivial bounds -/

section BaseCases

/-- **Exact `p = 2` Plancherel orthogonality decoupling**: for any pairwise disjoint family of
frequency sets `S : ι → Set E` on a finite-dimensional real inner product space `E`, packets
`f i ∈ L^2(E) ∩ fourierSupportedIn (S i)` satisfy exact `ℓ^2(L^2)` equality with constant `1`. -/
theorem eLpNorm_sum_eq_finsetLpMixedNorm_two_of_disjoint_fourierSupport
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Finset ι} {S : ι → Set E} {f : ι → E → ℂ}
    (hf₂ : ∀ i ∈ s, MemLp (f i) 2 volume) (hfS : ∀ i ∈ s, f i ∈ fourierSupportedIn (S i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j)) :
    eLpNorm (∑ i ∈ s, f i) 2 volume = finsetLpMixedNorm s 2 2 f volume := by
  refine eLpNorm_sum_eq_finsetLpMixedNorm_two_of_inner_eq_zero (𝕜 := ℂ) hf₂ fun i hi j hj hij ↦ ?_
  let gi : Lp ℂ 2 (volume : Measure E) := (hf₂ i hi).toLp (f i)
  let gj : Lp ℂ 2 (volume : Measure E) := (hf₂ j hj).toLp (f j)
  have h1 : ∫ x, ⟪f i x, f j x⟫_ℂ ∂volume = ⟪gi, gj⟫_ℂ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hf₂ i hi).coeFn_toLp, (hf₂ j hj).coeFn_toLp] with x hxi hxj; rw [hxi, hxj]
  have h3 : ⟪𝓕 gi, 𝓕 gj⟫_ℂ = ∫ ξ, ⟪𝓕 (f i) ξ, 𝓕 (f j) ξ⟫_ℂ ∂volume := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hfS i hi).1.coeFn_fourier_toLp (hf₂ i hi),
      (hfS j hj).1.coeFn_fourier_toLp (hf₂ j hj)] with ξ hξi hξj; rw [hξi, hξj]
  rw [h1, (Lp.inner_fourier_eq gi gj).symm, h3]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hmem : ξ ∈ S i
  · rw [(hfS j hj).2 ξ (Set.disjoint_left.1 (hdisj i hi j hj hij) hmem), inner_zero_right]
  · rw [(hfS i hi).2 ξ hmem, inner_zero_left]

/-- Exact `p = 2` paraboloid decoupling with constant `1` and zero `ε`-loss. -/
theorem hasLpDecoupling_paraboloidCap_two (d N : ℕ) :
    HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) 2 2 1 volume :=
  fun _ hf hV ↦ by
    rw [one_mul]
    exact (eLpNorm_sum_eq_finsetLpMixedNorm_two_of_disjoint_fourierSupport hf hV
      fun _ _ _ _ h ↦ disjoint_paraboloidCap h).le

/-- Exact `p = 2` flat hyperplane decoupling with constant `1`. -/
theorem hasLpDecoupling_flatCap_two (d N : ℕ) :
    HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (flatCap d N k)) 2 2 1 volume :=
  fun _ hf hV ↦ by
    rw [one_mul]
    exact (eLpNorm_sum_eq_finsetLpMixedNorm_two_of_disjoint_fourierSupport hf hV
      fun _ _ _ _ h ↦ disjoint_flatCap h).le

/-- Trivial single-cap (`N = 1`) paraboloid decoupling holds with constant `1` for every `p`. -/
theorem hasLpDecoupling_paraboloidCap_one (d : ℕ) (p : ℝ≥0∞) :
    HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin 1 ↦ fourierSupportedIn (paraboloidCap d 1 k)) 2 p 1 volume := by
  rw [show (Finset.univ : Finset (Fin d → Fin 1)) = {default} by
    ext k; simp [Subsingleton.elim k default]]
  exact hasLpDecoupling_singleton default _ two_ne_zero p volume

/-- Universal Hölder `(ℓ^2, L^p)` paraboloid decoupling bound with constant `N^{d / 2}` for all
`1 ≤ p ≤ ∞`. -/
theorem hasLpDecoupling_paraboloidCap_trivial (d N : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
      2 p ((N : ℝ≥0∞) ^ ((d : ℝ) / 2)) volume := by
  intro f _ _
  refine (eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm Finset.univ hp one_le_two
    ENNReal.ofNat_ne_top f volume).trans_eq ?_
  congr 1
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    show (2 : ℝ≥0∞).toReal = 2 by simp]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    mul_one_div]

end BaseCases

/-! ### Diagonal, parabolic shear, and parabolic rescaling automorphisms -/

section ParabolicAutomorphisms

/-- Diagonal continuous linear automorphism of `ℝ^{d + 1}` with nonzero entries `w`. -/
noncomputable def diagCLE {d : ℕ} (w : Fin (d + 1) → ℝ) (hw : ∀ j, w j ≠ 0) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ w j * x j)
      invFun := fun x ↦ WithLp.toLp 2 (fun j ↦ (w j)⁻¹ * x j)
      map_add' := fun x y ↦ by ext j; simp [mul_add]
      map_smul' := fun r x ↦ by ext j; simp [mul_left_comm]
      left_inv := fun x ↦ by ext j; simp [← mul_assoc, inv_mul_cancel₀ (hw j)]
      right_inv := fun x ↦ by ext j; simp [← mul_assoc, mul_inv_cancel₀ (hw j)] }

/-- Coordinate evaluation of `diagCLE w hw`. -/
@[simp] lemma diagCLE_apply {d : ℕ} (w : Fin (d + 1) → ℝ) (hw : ∀ j, w j ≠ 0)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin (d + 1)) :
    diagCLE w hw x j = w j * x j := rfl

/-- Coordinate evaluation of `(diagCLE w hw).symm`. -/
@[simp] lemma diagCLE_symm_apply {d : ℕ} (w : Fin (d + 1) → ℝ) (hw : ∀ j, w j ≠ 0)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin (d + 1)) :
    (diagCLE w hw).symm x j = (w j)⁻¹ * x j := rfl

/-- Determinant of `diagCLE w hw` equals the product of its diagonal entries. -/
lemma diagCLE_det {d : ℕ} (w : Fin (d + 1) → ℝ) (hw : ∀ j, w j ≠ 0) :
    (diagCLE w hw).toLinearEquiv.toLinearMap.det = ∏ j : Fin (d + 1), w j := by
  let b := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, show LinearMap.toMatrix b b
      (diagCLE w hw).toLinearEquiv.toLinearMap = Matrix.diagonal w by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.diagonal_apply, b,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change w i * EuclideanSpace.single j (1 : ℝ) i = _
    by_cases hij : i = j <;> simp [PiLp.single_apply, hij], Matrix.det_diagonal]

/-- The inverse diagonal map `(diagCLE w hw).symm` is self-adjoint. -/
lemma diagCLE_symm_adjoint {d : ℕ} (w : Fin (d + 1) → ℝ) (hw : ∀ j, w j ≠ 0) :
    ContinuousLinearMap.adjoint ((diagCLE w hw).symm.toContinuousLinearMap) =
      (diagCLE w hw).symm.toContinuousLinearMap := by
  ext x : 1; refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    ContinuousLinearEquiv.coe_coe]
  exact Finset.sum_congr rfl fun j _ ↦ by
    change (w j)⁻¹ * y j * x j = y j * ((w j)⁻¹ * x j); ring

/-- Parabolic anisotropic dilation `(x', x_d) ↦ (σ x', σ² x_d)`. -/
noncomputable def parabolicScaleCLE (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  diagCLE (fun j : Fin (d + 1) ↦ if j = Fin.last d then σ ^ 2 else σ) fun j ↦ by
    split_ifs
    · exact pow_ne_zero 2 hσ
    · exact hσ

/-- First `d` coordinates of `parabolicScaleCLE d hσ x` scale by `σ`. -/
@[simp] lemma parabolicScaleCLE_castSucc (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    parabolicScaleCLE d hσ x (Fin.castSucc i) = σ * x (Fin.castSucc i) := by
  simp [parabolicScaleCLE, Fin.castSucc_ne_last]

/-- Last coordinate of `parabolicScaleCLE d hσ x` scales by `σ²`. -/
@[simp] lemma parabolicScaleCLE_last (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    parabolicScaleCLE d hσ x (Fin.last d) = σ ^ 2 * x (Fin.last d) := by
  simp [parabolicScaleCLE]

/-- First `d` coordinates of `(parabolicScaleCLE d hσ).symm x` scale by `σ⁻¹`. -/
@[simp] lemma parabolicScaleCLE_symm_castSucc (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    (parabolicScaleCLE d hσ).symm x (Fin.castSucc i) = σ⁻¹ * x (Fin.castSucc i) := by
  simp [parabolicScaleCLE, Fin.castSucc_ne_last]

/-- Last coordinate of `(parabolicScaleCLE d hσ).symm x` scales by `(σ²)⁻¹`. -/
@[simp] lemma parabolicScaleCLE_symm_last (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (parabolicScaleCLE d hσ).symm x (Fin.last d) = (σ ^ 2)⁻¹ * x (Fin.last d) := by
  simp [parabolicScaleCLE]

/-- Determinant of `parabolicScaleCLE d hσ` equals `σ^{d + 2}`. -/
lemma parabolicScaleCLE_det (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    (parabolicScaleCLE d hσ).toLinearEquiv.toLinearMap.det = σ ^ (d + 2) := by
  rw [parabolicScaleCLE, diagCLE_det, Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ↓reduceIte, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]; ring

/-- Scale-`N⁻¹` anisotropic dilation `(x', x_d) ↦ (N⁻¹ x', N⁻² x_d)`. -/
noncomputable def anisoScaleCLE (d : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  diagCLE (fun j : Fin (d + 1) ↦ if j = Fin.last d then ((N : ℝ)⁻¹) ^ 2 else (N : ℝ)⁻¹)
    fun j ↦ by have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega); split_ifs <;> positivity

/-- Determinant of `anisoScaleCLE d hN` equals `(N⁻¹)^{d + 2}`. -/
lemma anisoScaleCLE_det (d : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (anisoScaleCLE d hN).toLinearEquiv.toLinearMap.det = ((N : ℝ)⁻¹) ^ (d + 2) := by
  rw [anisoScaleCLE, diagCLE_det, Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ↓reduceIte, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]; ring

/-- Parabolic shear `(x', x_d) ↦ (x' + 2 x_d c, x_d)` dual to the frequency shear
`(ξ', τ) ↦ (ξ', τ - 2 ⟪c, ξ'⟫)`. -/
noncomputable def parabolicShearCLE {d : ℕ} (c : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 (Fin.lastCases (x (Fin.last d))
        fun i ↦ x (Fin.castSucc i) + 2 * c i * x (Fin.last d))
      invFun := fun x ↦ WithLp.toLp 2 (Fin.lastCases (x (Fin.last d))
        fun i ↦ x (Fin.castSucc i) - 2 * c i * x (Fin.last d))
      map_add' := fun x y ↦ by ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp; ring) j
      map_smul' := fun r x ↦ by ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp; ring) j
      left_inv := fun x ↦ by ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j
      right_inv := fun x ↦ by ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j }

/-- First `d` coordinates of `parabolicShearCLE c x`. -/
@[simp] lemma parabolicShearCLE_castSucc {d : ℕ} (c : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    parabolicShearCLE c x (Fin.castSucc i) = x (Fin.castSucc i) + 2 * c i * x (Fin.last d) := by
  simp [parabolicShearCLE]

/-- `parabolicShearCLE c` preserves the last coordinate. -/
@[simp] lemma parabolicShearCLE_last {d : ℕ} (c : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    parabolicShearCLE c x (Fin.last d) = x (Fin.last d) := by
  simp [parabolicShearCLE]

/-- First `d` coordinates of `(parabolicShearCLE c).symm x`. -/
@[simp] lemma parabolicShearCLE_symm_castSucc {d : ℕ} (c : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    (parabolicShearCLE c).symm x (Fin.castSucc i) =
      x (Fin.castSucc i) - 2 * c i * x (Fin.last d) := by
  simp [parabolicShearCLE]

/-- `(parabolicShearCLE c).symm` preserves the last coordinate. -/
@[simp] lemma parabolicShearCLE_symm_last {d : ℕ} (c : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (parabolicShearCLE c).symm x (Fin.last d) = x (Fin.last d) := by
  simp [parabolicShearCLE]

/-- `parabolicShearCLE c` is volume-preserving with determinant `1`. -/
lemma parabolicShearCLE_det {d : ℕ} (c : Fin d → ℝ) :
    (parabolicShearCLE c).toLinearEquiv.toLinearMap.det = 1 := by
  let b := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  set M := LinearMap.toMatrix b b (parabolicShearCLE c).toLinearEquiv.toLinearMap
  have htri : M.IsUpperTriangular := by
    intro i j hij
    simp only [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    refine Fin.lastCases (fun hlt ↦ ?_) (fun i' hi' ↦ ?_) i hij
    · have hne : Fin.last d ≠ j := hlt.ne'
      change (parabolicShearCLE c (EuclideanSpace.single j (1 : ℝ))) (Fin.last d) = 0
      simp [parabolicShearCLE, PiLp.single_apply, hne]
    · have hj_ne_last : Fin.last d ≠ j := fun h ↦ by
        subst h; exact (Fin.castSucc_lt_last i').not_gt hi'
      have hne : Fin.castSucc i' ≠ j := hi'.ne'
      change (parabolicShearCLE c (EuclideanSpace.single j (1 : ℝ))) (Fin.castSucc i') = 0
      simp [parabolicShearCLE, PiLp.single_apply, hne, hj_ne_last]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp only [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · change (parabolicShearCLE c (EuclideanSpace.single (Fin.last d) (1 : ℝ))) (Fin.last d) = 1
    simp [parabolicShearCLE]
  · change (parabolicShearCLE c (EuclideanSpace.single (Fin.castSucc i') (1 : ℝ)))
      (Fin.castSucc i') = 1
    simp [parabolicShearCLE, PiLp.single_apply, (Fin.castSucc_ne_last i').symm]

/-- Explicit action of the adjoint of `(parabolicShearCLE c).symm`. -/
lemma parabolicShearCLE_symm_adjoint_apply {d : ℕ} (c : Fin d → ℝ)
    (η : EuclideanSpace ℝ (Fin (d + 1))) :
    ContinuousLinearMap.adjoint ((parabolicShearCLE c).symm.toContinuousLinearMap) η =
      WithLp.toLp 2 (Fin.lastCases
        (η (Fin.last d) - 2 * ∑ i : Fin d, c i * η (Fin.castSucc i))
        fun i ↦ η (Fin.castSucc i)) := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_castSucc, ContinuousLinearEquiv.coe_coe,
    parabolicShearCLE_symm_castSucc, parabolicShearCLE_symm_last,
    Fin.lastCases_castSucc, Fin.lastCases_last]
  have hL : ∑ i : Fin d, (y (Fin.castSucc i) - 2 * c i * y (Fin.last d)) * η (Fin.castSucc i) =
      ∑ i : Fin d, y (Fin.castSucc i) * η (Fin.castSucc i) -
        y (Fin.last d) * (2 * ∑ i : Fin d, c i * η (Fin.castSucc i)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  change (∑ i : Fin d, (y (Fin.castSucc i) - 2 * c i * y (Fin.last d)) * η (Fin.castSucc i)) +
      y (Fin.last d) * η (Fin.last d) =
    (∑ i : Fin d, y (Fin.castSucc i) * η (Fin.castSucc i)) +
      y (Fin.last d) * (η (Fin.last d) - 2 * ∑ i : Fin d, c i * η (Fin.castSucc i))
  rw [hL]; ring

/-- Composition of parabolic shear at `c` with parabolic scaling by `σ`. -/
noncomputable def parabolicRescaleCLE {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (parabolicShearCLE c).trans (parabolicScaleCLE d hσ)

/-- First `d` coordinates of `parabolicRescaleCLE c hσ x`. -/
@[simp] lemma parabolicRescaleCLE_castSucc {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    parabolicRescaleCLE c hσ x (Fin.castSucc i) =
      σ * (x (Fin.castSucc i) + 2 * c i * x (Fin.last d)) := by
  simp [parabolicRescaleCLE]

/-- Last coordinate of `parabolicRescaleCLE c hσ x`. -/
@[simp] lemma parabolicRescaleCLE_last {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    parabolicRescaleCLE c hσ x (Fin.last d) = σ ^ 2 * x (Fin.last d) := by
  simp [parabolicRescaleCLE]

/-- Last coordinate of `(parabolicRescaleCLE c hσ).symm y`. -/
@[simp] lemma parabolicRescaleCLE_symm_last {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    (parabolicRescaleCLE c hσ).symm y (Fin.last d) = (σ ^ 2)⁻¹ * y (Fin.last d) := by
  simp [parabolicRescaleCLE]

/-- First `d` coordinates of `(parabolicRescaleCLE c hσ).symm y`. -/
@[simp] lemma parabolicRescaleCLE_symm_castSucc {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (y : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    (parabolicRescaleCLE c hσ).symm y (Fin.castSucc i) =
      σ⁻¹ * y (Fin.castSucc i) - 2 * c i * ((σ ^ 2)⁻¹ * y (Fin.last d)) := by
  simp [parabolicRescaleCLE]

/-- Determinant of `parabolicRescaleCLE c hσ` equals `σ^{d + 2}`. -/
lemma parabolicRescaleCLE_det {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (parabolicRescaleCLE c hσ).toLinearEquiv.toLinearMap.det = σ ^ (d + 2) := by
  change ((parabolicScaleCLE d hσ).toLinearEquiv.toLinearMap.comp
    (parabolicShearCLE c).toLinearEquiv.toLinearMap).det = _
  rw [LinearMap.det_comp, parabolicScaleCLE_det, parabolicShearCLE_det, mul_one]

/-- Scale-`N⁻¹` packet automorphism `(parabolicShearCLE c).trans (anisoScaleCLE d hN)`. -/
noncomputable def packetCLE {d N : ℕ} (hN : 1 ≤ N) (c : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (parabolicShearCLE c).trans (anisoScaleCLE d hN)

/-- Determinant of `packetCLE hN c` equals `(N⁻¹)^{d + 2}`. -/
lemma packetCLE_det {d N : ℕ} (hN : 1 ≤ N) (c : Fin d → ℝ) :
    (packetCLE hN c).toLinearEquiv.toLinearMap.det = ((N : ℝ)⁻¹) ^ (d + 2) := by
  change ((anisoScaleCLE d hN).toLinearEquiv.toLinearMap.comp
    (parabolicShearCLE c).toLinearEquiv.toLinearMap).det = _
  rw [LinearMap.det_comp, anisoScaleCLE_det, parabolicShearCLE_det, mul_one]

/-- Pushforward of Lebesgue measure along a linear automorphism scales by `|det B|⁻¹`. -/
lemma map_cle_volume {d : ℕ}
    (B : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    Measure.map B.toHomeomorph.toMeasurableEquiv (volume : Measure _) =
      ENNReal.ofReal |B.toLinearEquiv.toLinearMap.det|⁻¹ • volume := by
  simpa using Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure _)
    B.toLinearEquiv.isUnit_det'.ne_zero

/-- Lift `c : Fin d → ℝ` to the paraboloid point `(c, ∑ i, (c i)^2) ∈ ℝ^{d + 1}`. -/
noncomputable def paraboloidLift {d : ℕ} (c : Fin d → ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.lastCases (∑ i : Fin d, (c i) ^ 2) c)

/-- First `d` coordinates of `paraboloidLift c` recover `c`. -/
@[simp] lemma paraboloidLift_castSucc {d : ℕ} (c : Fin d → ℝ) (i : Fin d) :
    paraboloidLift c (Fin.castSucc i) = c i := by simp [paraboloidLift]

/-- Last coordinate of `paraboloidLift c` equals `∑ i, (c i)²`. -/
@[simp] lemma paraboloidLift_last {d : ℕ} (c : Fin d → ℝ) :
    paraboloidLift c (Fin.last d) = ∑ i : Fin d, (c i) ^ 2 := by simp [paraboloidLift]

/-- Frequency-space parabolic affine rescaling
`(ξ', τ) ↦ ((ξ' - c) / σ, (τ - 2 ⟪c, ξ'⟫ + |c|²) / σ²)`. -/
noncomputable def paraboloidFreqMap {d : ℕ} (c : Fin d → ℝ) (σ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.lastCases
    ((σ ^ 2)⁻¹ * (ξ (Fin.last d) - 2 * ∑ i : Fin d, c i * ξ (Fin.castSucc i) +
      ∑ i : Fin d, (c i) ^ 2))
    fun i ↦ σ⁻¹ * (ξ (Fin.castSucc i) - c i))

/-- First `d` coordinates of `paraboloidFreqMap c σ ξ`. -/
@[simp] lemma paraboloidFreqMap_castSucc {d : ℕ} (c : Fin d → ℝ) (σ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    paraboloidFreqMap c σ ξ (Fin.castSucc i) = σ⁻¹ * (ξ (Fin.castSucc i) - c i) := by
  simp [paraboloidFreqMap]

/-- Last coordinate of `paraboloidFreqMap c σ ξ`. -/
@[simp] lemma paraboloidFreqMap_last {d : ℕ} (c : Fin d → ℝ) (σ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    paraboloidFreqMap c σ ξ (Fin.last d) =
      (σ ^ 2)⁻¹ * (ξ (Fin.last d) - 2 * ∑ i : Fin d, c i * ξ (Fin.castSucc i) +
        ∑ i : Fin d, (c i) ^ 2) := by
  simp [paraboloidFreqMap]

/-- Exact parabolic height identity: `paraboloidFreqMap c σ` divides `τ - |ξ'|²` by `σ²`. -/
lemma paraboloidFreqMap_height {d : ℕ} (c : Fin d → ℝ) (σ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    paraboloidFreqMap c σ ξ (Fin.last d) -
        ∑ i : Fin d, (paraboloidFreqMap c σ ξ (Fin.castSucc i)) ^ 2 =
      (σ ^ 2)⁻¹ * (ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2) := by
  simp only [paraboloidFreqMap_last, paraboloidFreqMap_castSucc, mul_pow, ← Finset.mul_sum]
  have hsq : ∑ i : Fin d, (ξ (Fin.castSucc i) - c i) ^ 2 =
      ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 -
        2 * ∑ i : Fin d, c i * ξ (Fin.castSucc i) + ∑ i : Fin d, (c i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [inv_pow, hsq]; ring

/-- Connection between `parabolicRescaleCLE` and `paraboloidFreqMap` on Fourier transforms. -/
lemma parabolicRescaleCLE_symm_adjoint_sub {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    ContinuousLinearMap.adjoint ((parabolicRescaleCLE c hσ).symm.toContinuousLinearMap)
        (ξ - paraboloidLift c) =
      paraboloidFreqMap c σ ξ := by
  have hclm : ((parabolicRescaleCLE c hσ).symm.toContinuousLinearMap) =
      ((parabolicShearCLE c).symm.toContinuousLinearMap).comp
        ((parabolicScaleCLE d hσ).symm.toContinuousLinearMap) := by ext x; rfl
  rw [hclm, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    parabolicShearCLE_symm_adjoint_apply, parabolicScaleCLE, diagCLE_symm_adjoint]
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [ContinuousLinearEquiv.coe_coe, diagCLE_symm_apply, ↓reduceIte,
      Fin.lastCases_last, PiLp.sub_apply, paraboloidLift_last, paraboloidLift_castSucc,
      paraboloidFreqMap_last]
    congr 1
    have hsum : ∑ i : Fin d, c i * (ξ (Fin.castSucc i) - c i) =
        ∑ i : Fin d, c i * ξ (Fin.castSucc i) - ∑ i : Fin d, (c i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring
  · simp [Fin.castSucc_ne_last]

/-- Spatial modulation-and-rescaling map corresponding to `paraboloidFreqMap c σ`. -/
noncomputable def parabolicPullback {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
  fun x ↦ 𝐞 ⟪x, paraboloidLift c⟫_ℝ • f (parabolicRescaleCLE c hσ x)

/-- Inverse of `parabolicPullback c hσ`. -/
noncomputable def parabolicPushforward {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
  fun y ↦ 𝐞 (-⟪(parabolicRescaleCLE c hσ).symm y, paraboloidLift c⟫_ℝ) •
    g ((parabolicRescaleCLE c hσ).symm y)

/-- `parabolicPullback c hσ` is a left inverse of `parabolicPushforward c hσ`. -/
@[simp] lemma parabolicPullback_pushforward {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) :
    parabolicPullback c hσ (parabolicPushforward c hσ g) = g := by
  ext x
  simp only [parabolicPullback, parabolicPushforward, ContinuousLinearEquiv.symm_apply_apply,
    smul_smul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_smul]

/-- `parabolicPushforward c hσ` is a left inverse of `parabolicPullback c hσ`. -/
@[simp] lemma parabolicPushforward_pullback {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) :
    parabolicPushforward c hσ (parabolicPullback c hσ f) = f := by
  ext y
  simp only [parabolicPullback, parabolicPushforward, ContinuousLinearEquiv.apply_symm_apply,
    smul_smul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_smul]

/-- Pointwise `enorm` of `parabolicPullback c hσ f` cancels the modulation factor. -/
@[simp] lemma enorm_parabolicPullback {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖parabolicPullback c hσ f x‖ₑ = ‖f (parabolicRescaleCLE c hσ x)‖ₑ := by
  simp [parabolicPullback, Circle.eNorm_smul]

/-- Pointwise norm of `parabolicPullback c hσ f` cancels the modulation factor. -/
@[simp] lemma norm_parabolicPullback {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖parabolicPullback c hσ f x‖ = ‖f (parabolicRescaleCLE c hσ x)‖ := by
  simp [parabolicPullback]

/-- Pointwise `enorm` of `parabolicPushforward c hσ g` cancels the modulation factor. -/
@[simp] lemma enorm_parabolicPushforward {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖parabolicPushforward c hσ g y‖ₑ = ‖g ((parabolicRescaleCLE c hσ).symm y)‖ₑ := by
  simp [parabolicPushforward, Circle.eNorm_smul]

/-- Pointwise norm of `parabolicPushforward c hσ g` cancels the modulation factor. -/
@[simp] lemma norm_parabolicPushforward {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖parabolicPushforward c hσ g y‖ = ‖g ((parabolicRescaleCLE c hσ).symm y)‖ := by
  simp [parabolicPushforward]

/-- `parabolicPullback c hσ` preserves continuity. -/
lemma continuous_parabolicPullback {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hf : Continuous f) :
    Continuous (parabolicPullback c hσ f) :=
  (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    (hf.comp (parabolicRescaleCLE c hσ).continuous)

/-- `parabolicPullback c hσ` commutes with finite sums. -/
lemma parabolicPullback_sum {d : ℕ} {ι : Type*} (s : Finset ι) (c : Fin d → ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) (f : ι → EuclideanSpace ℝ (Fin (d + 1)) → ℂ) :
    parabolicPullback c hσ (∑ i ∈ s, f i) = ∑ i ∈ s, parabolicPullback c hσ (f i) := by
  ext x; simp [parabolicPullback, Finset.smul_sum]

/-- `parabolicPushforward c hσ` commutes with finite sums. -/
lemma parabolicPushforward_sum {d : ℕ} {ι : Type*} (s : Finset ι) (c : Fin d → ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) (g : ι → EuclideanSpace ℝ (Fin (d + 1)) → ℂ) :
    parabolicPushforward c hσ (∑ i ∈ s, g i) = ∑ i ∈ s, parabolicPushforward c hσ (g i) := by
  ext y; simp [parabolicPushforward, Finset.smul_sum]

/-- Fourier transform formula for `parabolicPullback c hσ f` in terms of `paraboloidFreqMap`. -/
lemma fourier_parabolicPullback {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    𝓕 (parabolicPullback c hσ f) ξ =
      |σ ^ (d + 2)|⁻¹ • 𝓕 f (paraboloidFreqMap c σ ξ) := by
  change 𝓕 (fun x ↦ 𝐞 ⟪x, paraboloidLift c⟫_ℝ • (f ∘ parabolicRescaleCLE c hσ) x) ξ = _
  rw [TauCeti.fourier_fourierChar_smul, (parabolicRescaleCLE c hσ).fourier_comp,
    parabolicRescaleCLE_det, parabolicRescaleCLE_symm_adjoint_sub]

/-- `parabolicPullback c hσ` preserves `MemLp _ p volume`. -/
lemma memLp_parabolicPullback_iff {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (p : ℝ≥0∞) :
    MemLp (parabolicPullback c hσ f) p volume ↔ MemLp f p volume := by
  set B := parabolicRescaleCLE c hσ
  have hdet : B.toLinearEquiv.toLinearMap.det ≠ 0 := B.toLinearEquiv.isUnit_det'.ne_zero
  have hc0 : ENNReal.ofReal |B.toLinearEquiv.toLinearMap.det|⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (inv_pos.2 (abs_pos.2 hdet))).ne'
  have hchar : Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ 𝐞 ⟪x, paraboloidLift c⟫_ℝ) :=
    Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
  have hchar_inv :
      Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ 𝐞 (-⟪x, paraboloidLift c⟫_ℝ)) :=
    Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
  conv_rhs =>
    rw [← memLp_comp_measurableEquiv_iff_of_map_eq_smul B.toHomeomorph.toMeasurableEquiv hc0
      ENNReal.ofReal_ne_top (map_cle_volume B)]
  constructor
  · intro h
    have hcomp : f ∘ ⇑B.toHomeomorph.toMeasurableEquiv = fun x ↦ 𝐞 (-⟪x, paraboloidLift c⟫_ℝ) •
        parabolicPullback c hσ f x := by
      ext x; simp [B, parabolicPullback, smul_smul, ← AddChar.map_add_eq_mul]
    rw [hcomp]
    exact h.mono (hchar_inv.aestronglyMeasurable.smul h.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simp [Circle.norm_smul])
  · intro h
    have hcomp : parabolicPullback c hσ f = fun x ↦ 𝐞 ⟪x, paraboloidLift c⟫_ℝ •
        (f ∘ ⇑B.toHomeomorph.toMeasurableEquiv) x := by ext x; rfl
    rw [hcomp]
    exact h.mono (hchar.aestronglyMeasurable.smul h.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simp [Circle.norm_smul])

/-- Scaling identity for `eLpNorm` under `parabolicPullback c hσ`. -/
lemma eLpNorm_parabolicPullback {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (p : ℝ≥0∞) :
    eLpNorm (parabolicPullback c hσ f) p volume =
      ENNReal.ofReal |σ ^ (d + 2)|⁻¹ ^ (1 / p.toReal) * eLpNorm f p volume := by
  set B := parabolicRescaleCLE c hσ
  have hdet : B.toLinearEquiv.toLinearMap.det ≠ 0 := B.toLinearEquiv.isUnit_det'.ne_zero
  have hc0 : ENNReal.ofReal |B.toLinearEquiv.toLinearMap.det|⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (inv_pos.2 (abs_pos.2 hdet))).ne'
  have hnorm : ∀ x, ‖parabolicPullback c hσ f x‖ₑ = ‖f (B x)‖ₑ := fun x ↦ by
    simp [B, parabolicPullback, Circle.eNorm_smul]
  calc eLpNorm (parabolicPullback c hσ f) p volume
      = eLpNorm (fun x ↦ f (B x)) p volume := by
          by_cases hm : AEStronglyMeasurable (fun x ↦ f (B x)) volume
          · have hchar :
                Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ 𝐞 ⟪x, paraboloidLift c⟫_ℝ) :=
              Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
            exact eLpNorm_congr_eNorm_ae (hchar.aestronglyMeasurable.smul hm) hm
              (Eventually.of_forall hnorm)
          · have hm' : ¬ AEStronglyMeasurable (parabolicPullback c hσ f) volume := fun h ↦ by
              apply hm
              have hchar_inv :
                  Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
                    𝐞 (-⟪x, paraboloidLift c⟫_ℝ)) :=
                Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
              have hcomp : (fun x ↦ f (B x)) = fun x ↦ 𝐞 (-⟪x, paraboloidLift c⟫_ℝ) •
                  parabolicPullback c hσ f x := by
                ext x; simp [B, parabolicPullback, smul_smul, ← AddChar.map_add_eq_mul]
              rw [hcomp]; exact hchar_inv.aestronglyMeasurable.smul h
            rw [eLpNorm_of_not_aestronglyMeasurable hm', eLpNorm_of_not_aestronglyMeasurable hm]
    _ = ENNReal.ofReal |B.toLinearEquiv.toLinearMap.det|⁻¹ ^ (1 / p.toReal) *
          eLpNorm f p volume :=
        eLpNorm_comp_measurableEquiv_of_map_eq_smul B.toHomeomorph.toMeasurableEquiv hc0
          ENNReal.ofReal_ne_top (map_cle_volume B) p f
    _ = ENNReal.ofReal |σ ^ (d + 2)|⁻¹ ^ (1 / p.toReal) * eLpNorm f p volume := by
        rw [parabolicRescaleCLE_det]

/-- `parabolicPushforward c hσ` transports Fourier support along `paraboloidFreqMap c σ`. -/
lemma parabolicPushforward_mem_fourierSupportedIn {d : ℕ} (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {S T : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hmap : ∀ ξ ∈ S, paraboloidFreqMap c σ ξ ∈ T)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hg : g ∈ fourierSupportedIn S) :
    parabolicPushforward c hσ g ∈ fourierSupportedIn T := by
  have hint : Integrable (parabolicPushforward c hσ g) volume := by
    rw [← memLp_one_iff_integrable]
    exact (memLp_parabolicPullback_iff c hσ _ 1).1
      (by simpa [parabolicPullback_pushforward] using memLp_one_iff_integrable.2 hg.1)
  refine ⟨hint, fun η hη ↦ ?_⟩
  -- Find `ξ` with `paraboloidFreqMap c σ ξ = η`
  let ξ := paraboloidLift c +
    ContinuousLinearMap.adjoint
      ((parabolicRescaleCLE c hσ).toContinuousLinearMap) η
  have hξ_map : paraboloidFreqMap c σ ξ = η := by
    rw [← parabolicRescaleCLE_symm_adjoint_sub c hσ ξ]
    simp only [ξ, add_sub_cancel_left]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp]
    have hcomp : ((parabolicRescaleCLE c hσ).toContinuousLinearMap).comp
        ((parabolicRescaleCLE c hσ).symm.toContinuousLinearMap) =
        ContinuousLinearMap.id ℝ _ := by ext x; simp
    rw [hcomp, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  have hξ_not : ξ ∉ S := fun hS ↦ hη (hξ_map ▸ hmap ξ hS)
  have h0 : 𝓕 g ξ = 0 := hg.2 ξ hξ_not
  have hf := fourier_parabolicPullback c hσ (parabolicPushforward c hσ g) ξ
  rw [parabolicPullback_pushforward, hξ_map, h0] at hf
  have hsc : |σ ^ (d + 2)|⁻¹ ≠ (0 : ℝ) := inv_ne_zero (abs_ne_zero.2 (pow_ne_zero (d + 2) hσ))
  exact (smul_eq_zero.1 hf.symm).resolve_left hsc

/-- **Exact parabolic rescaling invariance for `HasLpDecoupling`**: if `paraboloidFreqMap c σ`
maps each cap `S i` into `T (e i)` with `e` injective on `s`, then `(ℓ^q, L^p)` decoupling for
`T` transfers to `S` with the exact same constant `D`. -/
theorem hasLpDecoupling_of_paraboloidFreqMap {d : ℕ} {ι₁ ι₂ : Type*}
    {s₁ : Finset ι₁} {s₂ : Finset ι₂}
    {S : ι₁ → Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {T : ι₂ → Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (c : Fin d → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (e : ι₁ → ι₂) (he_inj : Set.InjOn e s₁) (he_mem : ∀ i ∈ s₁, e i ∈ s₂)
    (hmap : ∀ i ∈ s₁, ∀ ξ ∈ S i, paraboloidFreqMap c σ ξ ∈ T (e i))
    {q p D : ℝ≥0∞} (hq0 : q ≠ 0)
    (hdec : HasLpDecoupling s₂ (fun j ↦ fourierSupportedIn (T j)) q p D volume) :
    HasLpDecoupling s₁ (fun i ↦ fourierSupportedIn (S i)) q p D volume := by
  classical
  intro g hgLp hgS
  let f : ι₂ → EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun j ↦
    if h : ∃ i ∈ s₁, e i = j then parabolicPushforward c hσ (g h.choose) else 0
  have hf_eq : ∀ i ∈ s₁, f (e i) = parabolicPushforward c hσ (g i) := fun i hi ↦ by
    have hex : ∃ i' ∈ s₁, e i' = e i := ⟨i, hi, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    rw [he_inj hex.choose_spec.1 hi hex.choose_spec.2]
  have hf_zero : ∀ j ∈ s₂, j ∉ s₁.image e → f j = 0 := fun j _ hj ↦ by
    have hnot : ¬ ∃ i ∈ s₁, e i = j := fun ⟨i, hi, hij⟩ ↦ hj (Finset.mem_image.2 ⟨i, hi, hij⟩)
    simp [f, hnot]
  have hfLp : ∀ j ∈ s₂, MemLp (f j) p volume := fun j _ ↦ by
    by_cases hex : ∃ i ∈ s₁, e i = j
    · simp only [f, hex, ↓reduceDIte]
      exact (memLp_parabolicPullback_iff c hσ _ p).1
        (by simpa [parabolicPullback_pushforward] using hgLp hex.choose hex.choose_spec.1)
    · simp [f, hex, MemLp.zero]
  have hfT : ∀ j ∈ s₂, f j ∈ fourierSupportedIn (T j) := fun j _ ↦ by
    by_cases hex : ∃ i ∈ s₁, e i = j
    · obtain ⟨i, hi, rfl⟩ := hex
      rw [hf_eq i hi]
      exact parabolicPushforward_mem_fourierSupportedIn c hσ (hmap i hi) (hgS i hi)
    · simp only [f, hex, ↓reduceDIte]
      exact zero_mem_fourierSupportedIn (T j)
  have hsum_eq : ∑ j ∈ s₂, f j = parabolicPushforward c hσ (∑ i ∈ s₁, g i) := by
    rw [← Finset.sum_subset (Finset.image_subset_iff.2 he_mem) (fun j hj hnot ↦ hf_zero j hj hnot),
      Finset.sum_image (fun a ha b hb hab ↦ he_inj ha hb hab), parabolicPushforward_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hf_eq i hi
  set α : ℝ≥0∞ := ENNReal.ofReal |σ ^ (d + 2)|⁻¹ ^ (1 / p.toReal)
  have hsum_norm : eLpNorm (∑ i ∈ s₁, g i) p volume = α * eLpNorm (∑ j ∈ s₂, f j) p volume := by
    rw [hsum_eq, ← eLpNorm_parabolicPullback c hσ, parabolicPullback_pushforward]
  have hterm_norm : ∀ i ∈ s₁, eLpNorm (g i) p volume = α * eLpNorm (f (e i)) p volume :=
    fun i hi ↦ by rw [hf_eq i hi, ← eLpNorm_parabolicPullback c hσ, parabolicPullback_pushforward]
  have hmix_eq : finsetLpMixedNorm s₁ q p g volume = α * finsetLpMixedNorm s₂ q p f volume := by
    have hsub_mix : finsetLpMixedNorm s₂ q p f volume =
        finsetLpMixedNorm (s₁.image e) q p f volume := by
      rcases eq_or_ne q ∞ with rfl | hqtop
      · simp only [finsetLpMixedNorm_top_left]
        refine le_antisymm (Finset.sup_le fun j hj ↦ ?_)
          (Finset.sup_mono (Finset.image_subset_iff.2 he_mem))
        by_cases hmem : j ∈ s₁.image e
        · exact Finset.le_sup (f := fun j ↦ eLpNorm (f j) p volume) hmem
        · rw [hf_zero j hj hmem, eLpNorm_zero]; exact bot_le
      · rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hqtop,
          finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hqtop]
        congr 1
        refine (Finset.sum_subset (Finset.image_subset_iff.2 he_mem) fun j hj hnot ↦ ?_).symm
        rw [hf_zero j hj hnot, eLpNorm_zero,
          ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq0 hqtop)]
    rw [hsub_mix]
    rcases eq_or_ne q ∞ with rfl | hqtop
    · simp only [finsetLpMixedNorm_top_left]
      rw [Finset.sup_image]
      calc s₁.sup (fun i ↦ eLpNorm (g i) p volume)
          = s₁.sup (fun i ↦ α * eLpNorm (f (e i)) p volume) := Finset.sup_congr rfl hterm_norm
        _ = α * s₁.sup (fun i ↦ eLpNorm (f (e i)) p volume) :=
            (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x ↦ α * x)
              (fun _ _ hxy ↦ mul_le_mul_right hxy α) (by simp)).symm
    · have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hqtop,
        finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hqtop,
        Finset.sum_image (fun a ha b hb hab ↦ he_inj ha hb hab)]
      have hsum_f : ∑ i ∈ s₁, eLpNorm (g i) p volume ^ q.toReal =
          α ^ q.toReal * ∑ i ∈ s₁, eLpNorm (f (e i)) p volume ^ q.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hterm_norm i hi, ENNReal.mul_rpow_of_nonneg _ _ hqpos.le]
      rw [hsum_f, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hqpos).le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hqpos.ne', ENNReal.rpow_one]
  rw [hsum_norm, hmix_eq, ← mul_assoc, mul_comm D α, mul_assoc]
  exact mul_le_mul_right (hdec f hfLp hfT) α

/-- **Exact monotonicity of paraboloid decoupling in the scale `N`**: for `1 ≤ N ≤ M`, any
`(ℓ^q, L^p)` decoupling bound at scale `M` holds at scale `N` with the exact same constant `D`. -/
theorem hasLpDecoupling_paraboloidCap_mono {d N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    {q p D : ℝ≥0∞} (hq0 : q ≠ 0)
    (hdec : HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin M ↦ fourierSupportedIn (paraboloidCap d M k)) q p D volume) :
    HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) q p D volume := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (hN.trans hNM)
  let σ : ℝ := (M : ℝ) / (N : ℝ)
  have hσ_pos : 0 < σ := div_pos hMpos hNpos
  let e : (Fin d → Fin N) → (Fin d → Fin M) := fun k i ↦ Fin.castLE hNM (k i)
  have he_inj : Set.InjOn e (Finset.univ : Finset (Fin d → Fin N)) := fun k₁ _ k₂ _ heq ↦ by
    ext i
    have hi := congrFun heq i
    simpa [e, Fin.ext_iff] using hi
  refine hasLpDecoupling_of_paraboloidFreqMap (0 : Fin d → ℝ) hσ_pos.ne' e he_inj
    (fun _ _ ↦ Finset.mem_univ _) (fun k _ ξ hξ ↦ ?_) hq0 hdec
  rw [mem_paraboloidCap_iff] at hξ ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [paraboloidFreqMap_castSucc, Pi.zero_apply, sub_zero, e, Fin.val_castLE]
    have h1 := (hξ.1 i).1
    have h2 := (hξ.1 i).2
    have hmul2 : σ⁻¹ * ((((k i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ)) =
        (((k i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ) := by
      simp only [σ]; field_simp
    constructor
    · calc ((k i : ℕ) : ℝ) / (M : ℝ) = σ⁻¹ * (((k i : ℕ) : ℝ) / (N : ℝ)) := by
              simp only [σ]; field_simp
        _ ≤ σ⁻¹ * ξ (Fin.castSucc i) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hσ_pos.le)
    · calc σ⁻¹ * ξ (Fin.castSucc i) < σ⁻¹ * ((((k i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ)) :=
              mul_lt_mul_of_pos_left h2 (inv_pos.2 hσ_pos)
        _ = (((k i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ) := hmul2
  · rw [paraboloidFreqMap_height (0 : Fin d → ℝ) σ ξ, abs_mul,
      abs_of_pos (inv_pos.2 (pow_pos hσ_pos 2))]
    calc (σ ^ 2)⁻¹ * |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2|
        ≤ (σ ^ 2)⁻¹ * ((N : ℝ)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hξ.2 (inv_nonneg.2 (pow_pos hσ_pos 2).le)
      _ = ((M : ℝ)⁻¹) ^ 2 := by simp only [σ]; field_simp

/-- **Enlarged-cap paraboloid decoupling** via `L^d` residue classes (no partitions of unity):
decoupling for `paraboloidCap d N` implies decoupling for `paraboloidCapTol d N a b` with an
extra factor `L^{d/2}` where `L = ⌈2a + 2⌉₊ + ⌈√b⌉₊ + 2`. -/
theorem hasLpDecoupling_paraboloidCapTol {d N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 1 ≤ b) {p D : ℝ≥0∞} (hp : 1 ≤ p)
    (hdec : HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) 2 p D volume) :
    HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCapTol d N a b k)) 2 p
      (((Nat.ceil (2 * a + 2) + Nat.ceil (Real.sqrt b) + 2 : ℕ) : ℝ≥0∞) ^ ((d : ℝ) / 2) * D)
      volume := by
  classical
  set L : ℕ := Nat.ceil (2 * a + 2) + Nat.ceil (Real.sqrt b) + 2
  have hL_pos : 0 < L := by omega
  have hL_a : 1 + 2 * a < (L : ℝ) := by
    have h1 : 2 * a + 2 ≤ (Nat.ceil (2 * a + 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * a + 2) : ℝ) < (L : ℝ) := by
      exact_mod_cast (show Nat.ceil (2 * a + 2) < L by omega)
    linarith
  have hL_b : b ≤ (L : ℝ) ^ 2 := by
    have h1 : Real.sqrt b ≤ (Nat.ceil (Real.sqrt b) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.sqrt b) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (show Nat.ceil (Real.sqrt b) ≤ L by omega)
    have h3 : Real.sqrt b ≤ (L : ℝ) := h1.trans h2
    calc b = (Real.sqrt b) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ (L : ℝ) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg b]) h3
  set M : ℕ := (N - 1) / L + 1
  have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_le : M ≤ N := by
    have hdiv : (N - 1) / L ≤ N - 1 := Nat.div_le_self _ _
    omega
  have hdecM : HasLpDecoupling Finset.univ
      (fun q : Fin d → Fin M ↦ fourierSupportedIn (paraboloidCap d M q)) 2 p D volume :=
    hasLpDecoupling_paraboloidCap_mono hM_ge1 hM_le two_ne_zero hdec
  -- Partition `Fin d → Fin N` by residue classes mod `L`
  let res : (Fin d → Fin N) → (Fin d → Fin L) := fun k i ↦ ⟨(k i : ℕ) % L, Nat.mod_lt _ hL_pos⟩
  let Sclass : (Fin d → Fin L) → Finset (Fin d → Fin N) :=
    fun r ↦ Finset.univ.filter (fun k ↦ res k = r)
  have hclass_dec : ∀ r : Fin d → Fin L,
      HasLpDecoupling (Sclass r)
        (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCapTol d N a b k)) 2 p D volume := by
    intro r
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hLposR : (0 : ℝ) < L := Nat.cast_pos.2 hL_pos
    have hMposR : (0 : ℝ) < M := Nat.cast_pos.2 hM_ge1
    let c : Fin d → ℝ := fun i ↦ (((r i : ℕ) : ℝ) - a) / (N : ℝ)
    let σ : ℝ := ((L : ℝ) * (M : ℝ)) / (N : ℝ)
    have hσ_pos : 0 < σ := by positivity
    let e : (Fin d → Fin N) → (Fin d → Fin M) := fun k i ↦
      ⟨(k i : ℕ) / L, by
        have hlt : (k i : ℕ) ≤ N - 1 := Nat.le_sub_one_of_lt (k i).isLt
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt)⟩
    have he_inj : Set.InjOn e (Sclass r) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have hr₁ : res k₁ = r := (Finset.mem_filter.1 hk₁).2
      have hr₂ : res k₂ = r := (Finset.mem_filter.1 hk₂).2
      ext i
      have hdiv : (k₁ i : ℕ) / L = (k₂ i : ℕ) / L := by
        have := congrFun heq i; simpa [e, Fin.ext_iff] using this
      have hmod : (k₁ i : ℕ) % L = (k₂ i : ℕ) % L := by
        have h1 := congrFun hr₁ i; have h2 := congrFun hr₂ i
        simp only [res, Fin.ext_iff] at h1 h2; omega
      have hmul : L * ((k₁ i : ℕ) / L) = L * ((k₂ i : ℕ) / L) := congrArg (L * ·) hdiv
      have h1 := Nat.div_add_mod (k₁ i : ℕ) L
      have h2 := Nat.div_add_mod (k₂ i : ℕ) L
      omega
    refine hasLpDecoupling_of_paraboloidFreqMap c hσ_pos.ne' e he_inj
      (fun _ _ ↦ Finset.mem_univ _) (fun k hk ξ hξ ↦ ?_) two_ne_zero hdecM
    have hrk : res k = r := (Finset.mem_filter.1 hk).2
    rw [mem_paraboloidCapTol_iff] at hξ
    rw [mem_paraboloidCap_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [paraboloidFreqMap_castSucc]
      have hmod : (k i : ℕ) % L = (r i : ℕ) := by
        have := congrFun hrk i; simpa [res, Fin.ext_iff] using this
      have hdeq : ((k i : ℕ) : ℝ) = (L : ℝ) * (((e k i : ℕ) : ℝ)) + ((r i : ℕ) : ℝ) := by
        have hnat : (k i : ℕ) = L * ((k i : ℕ) / L) + (k i : ℕ) % L :=
          (Nat.div_add_mod (k i : ℕ) L).symm
        rw [hmod] at hnat
        exact_mod_cast hnat
      have h1 := (hξ.1 i).1
      have h2 := (hξ.1 i).2
      constructor
      · have hlow : (L : ℝ) * ((e k i : ℕ) : ℝ) / (N : ℝ) ≤ ξ (Fin.castSucc i) - c i := by
          simp only [c]; rw [hdeq] at h1
          have hring : ((L : ℝ) * ((e k i : ℕ) : ℝ) + ((r i : ℕ) : ℝ)) / (N : ℝ) - a / (N : ℝ) -
              (((r i : ℕ) : ℝ) - a) / (N : ℝ) = (L : ℝ) * ((e k i : ℕ) : ℝ) / (N : ℝ) := by ring
          linarith
        calc ((e k i : ℕ) : ℝ) / (M : ℝ)
            = σ⁻¹ * ((L : ℝ) * ((e k i : ℕ) : ℝ) / (N : ℝ)) := by simp only [σ]; field_simp
          _ ≤ σ⁻¹ * (ξ (Fin.castSucc i) - c i) :=
              mul_le_mul_of_nonneg_left hlow (inv_nonneg.2 hσ_pos.le)
      · have hhi : ξ (Fin.castSucc i) - c i <
            (L : ℝ) * ((((e k i : ℕ) + 1 : ℕ) : ℝ)) / (N : ℝ) := by
          have hsub : ξ (Fin.castSucc i) - c i ≤
              ((L : ℝ) * ((e k i : ℕ) : ℝ) + (1 + 2 * a)) / (N : ℝ) := by
            simp only [c]; push_cast at h2; rw [hdeq] at h2
            have : (((L : ℝ) * ((e k i : ℕ) : ℝ) + ((r i : ℕ) : ℝ) + 1) / (N : ℝ) + a / (N : ℝ)) -
                (((r i : ℕ) : ℝ) - a) / (N : ℝ) =
                ((L : ℝ) * ((e k i : ℕ) : ℝ) + (1 + 2 * a)) / (N : ℝ) := by ring
            linarith
          refine hsub.trans_lt (div_lt_div_of_pos_right ?_ hNpos)
          push_cast; nlinarith
        calc σ⁻¹ * (ξ (Fin.castSucc i) - c i)
            < σ⁻¹ * ((L : ℝ) * ((((e k i : ℕ) + 1 : ℕ) : ℝ)) / (N : ℝ)) :=
              mul_lt_mul_of_pos_left hhi (inv_pos.2 hσ_pos)
          _ = ((((e k i : ℕ) + 1 : ℕ) : ℝ)) / (M : ℝ) := by simp only [σ]; field_simp
    · rw [paraboloidFreqMap_height c σ ξ, abs_mul,
        abs_of_pos (inv_pos.2 (pow_pos hσ_pos 2))]
      calc (σ ^ 2)⁻¹ * |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2|
          ≤ (σ ^ 2)⁻¹ * (b * ((N : ℝ)⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left hξ.2 (inv_nonneg.2 (pow_pos hσ_pos 2).le)
        _ = (b / (L : ℝ) ^ 2) * ((M : ℝ)⁻¹) ^ 2 := by simp only [σ]; field_simp
        _ ≤ 1 * ((M : ℝ)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_right ((div_le_one (pow_pos hLposR 2)).2 hL_b) (sq_nonneg _)
        _ = ((M : ℝ)⁻¹) ^ 2 := one_mul _
  -- Combine the `L ^ d` residue classes via triangle + Cauchy–Schwarz
  intro f hfLp hfS
  have hsum_part : ∑ k : Fin d → Fin N, f k = ∑ r : Fin d → Fin L, ∑ k ∈ Sclass r, f k := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext k; simp [Sclass]
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.2 fun k hk₁ hk₂ ↦ hne ?_
      rw [← (Finset.mem_filter.1 hk₁).2, (Finset.mem_filter.1 hk₂).2]
  have hF_le : ∀ r : Fin d → Fin L,
      eLpNorm (∑ k ∈ Sclass r, f k) p volume ≤ D * finsetLpMixedNorm (Sclass r) 2 p f volume :=
    fun r ↦ hclass_dec r f (fun k _ ↦ hfLp k (Finset.mem_univ k))
      (fun k _ ↦ hfS k (Finset.mem_univ k))
  let F : (Fin d → Fin L) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun r ↦ ∑ k ∈ Sclass r, f k
  have htr := eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm
    (s := (Finset.univ : Finset (Fin d → Fin L))) hp one_le_two ENNReal.ofNat_ne_top F volume
  rw [show (∑ r : Fin d → Fin L, F r) = ∑ k : Fin d → Fin N, f k from hsum_part.symm] at htr
  have hcard : ((Finset.univ : Finset (Fin d → Fin L)).card : ℝ≥0∞) ^ (1 - 1 / (2 : ℝ≥0∞).toReal) =
      (L : ℝ≥0∞) ^ ((d : ℝ) / 2) := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      show (2 : ℝ≥0∞).toReal = 2 by simp]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      mul_one_div]
  have hmix_F : finsetLpMixedNorm Finset.univ 2 p F volume ≤
      D * finsetLpMixedNorm Finset.univ 2 p f volume := by
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
      finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
    simp only [show (2 : ℝ≥0∞).toReal = 2 by simp]
    have hbi : ∑ r : Fin d → Fin L, ∑ k ∈ Sclass r, eLpNorm (f k) p volume ^ (2 : ℝ) =
        ∑ k : Fin d → Fin N, eLpNorm (f k) p volume ^ (2 : ℝ) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext k; simp [Sclass]
      · intro r₁ _ r₂ _ hne
        refine Finset.disjoint_left.2 fun k hk₁ hk₂ ↦ hne ?_
        rw [← (Finset.mem_filter.1 hk₁).2, (Finset.mem_filter.1 hk₂).2]
    calc (∑ r : Fin d → Fin L, eLpNorm (F r) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (∑ r : Fin d → Fin L,
            (D * finsetLpMixedNorm (Sclass r) 2 p f volume) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          gcongr with r _; exact hF_le r
      _ = (D ^ (2 : ℝ) * ∑ r : Fin d → Fin L,
            ∑ k ∈ Sclass r, eLpNorm (f k) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
            show (2 : ℝ≥0∞).toReal = 2 by simp, ← ENNReal.rpow_mul,
            one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]
      _ = D * (∑ k : Fin d → Fin N, eLpNorm (f k) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [hbi, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ← ENNReal.rpow_mul, mul_one_div_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]
  rw [hcard] at htr
  calc eLpNorm (∑ k : Fin d → Fin N, f k) p volume
      ≤ (L : ℝ≥0∞) ^ ((d : ℝ) / 2) * finsetLpMixedNorm Finset.univ 2 p F volume := htr
    _ ≤ (L : ℝ≥0∞) ^ ((d : ℝ) / 2) * (D * finsetLpMixedNorm Finset.univ 2 p f volume) :=
        mul_le_mul_right hmix_F _
    _ = ((L : ℝ≥0∞) ^ ((d : ℝ) / 2) * D) * finsetLpMixedNorm Finset.univ 2 p f volume := by
        rw [mul_assoc]

end ParabolicAutomorphisms

/-! ### Bounded Fourier support: inversion, `L^p` regularity, and reproducing convolution -/

section BoundedFourierSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any function in `fourierSupportedIn S` for a bounded set `S` has compactly supported continuous
(hence integrable) Fourier transform. -/
lemma integrable_fourier_of_fourierSupportedIn_bounded {S : Set E} (hS : Bornology.IsBounded S)
    {f : E → ℂ} (hf : f ∈ fourierSupportedIn S) : Integrable (𝓕 f) volume := by
  have hcont : Continuous (𝓕 f) := hf.1.continuous_fourier
  have hsupp : HasCompactSupport (𝓕 f) := by
    obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : E)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) ?_
    intro ξ hξ
    apply hR
    by_contra hnot
    exact hξ (hf.2 ξ hnot)
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- **Almost-everywhere Fourier inversion for integrable functions with integrable Fourier
transform**: if `f ∈ L¹` and `𝓕 f ∈ L¹`, then `f =ᵐ[volume] 𝓕⁻ (𝓕 f)`. -/
theorem ae_eq_fourierInv_fourier_of_integrable {f : E → ℂ} (hf : Integrable f volume)
    (hFf : Integrable (𝓕 f) volume) : f =ᵐ[volume] 𝓕⁻ (𝓕 f) := by
  let u : Lp ℂ 1 (volume : Measure E) := (memLp_one_iff_integrable.2 hf).toLp f
  let v : Lp ℂ 1 (volume : Measure E) := (memLp_one_iff_integrable.2 hFf).toLp (𝓕 f)
  have hu : (u : E → ℂ) =ᵐ[volume] f := (memLp_one_iff_integrable.2 hf).coeFn_toLp
  have hv : (v : E → ℂ) =ᵐ[volume] 𝓕 f := (memLp_one_iff_integrable.2 hFf).coeFn_toLp
  have hF_eq : 𝓕 (u : TemperedDistribution E ℂ) = (v : TemperedDistribution E ℂ) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hf hu φ, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hv.symm.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hinv : (u : E → ℂ) =ᵐ[volume] 𝓕⁻ (v : E → ℂ) :=
    Lp.ae_eq_fourierInv_of_fourier_eq hF_eq
  have hFv_eq : 𝓕⁻ (v : E → ℂ) = 𝓕⁻ (𝓕 f) := by
    ext x
    simp only [Real.fourierInv_eq]
    exact integral_congr_ae (hv.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  exact hu.symm.trans (hinv.trans (by rw [hFv_eq]))

/-- Any function in `fourierSupportedIn S` with `S` bounded agrees a.e. with the continuous bounded
function `𝓕⁻ (𝓕 f)`. -/
theorem ae_eq_fourierInv_fourier_of_bounded {S : Set E} (hS : Bornology.IsBounded S)
    {f : E → ℂ} (hf : f ∈ fourierSupportedIn S) : f =ᵐ[volume] 𝓕⁻ (𝓕 f) :=
  ae_eq_fourierInv_fourier_of_integrable hf.1
    (integrable_fourier_of_fourierSupportedIn_bounded hS hf)

/-- Every function in `fourierSupportedIn S` (`S` bounded) lies in `L^∞` and hence in `L^q` for
every `1 ≤ q ≤ ∞`. -/
theorem memLp_of_fourierSupportedIn_bounded {S : Set E} (hS : Bornology.IsBounded S)
    {f : E → ℂ} (hf : f ∈ fourierSupportedIn S) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    MemLp f q volume := by
  have hFf : Integrable (𝓕 f) volume := integrable_fourier_of_fourierSupportedIn_bounded hS hf
  have hinv : f =ᵐ[volume] 𝓕⁻ (𝓕 f) := ae_eq_fourierInv_fourier_of_integrable hf.1 hFf
  have hbd : ∀ x, ‖𝓕⁻ (𝓕 f) x‖ ≤ ∫ ξ, ‖𝓕 f ξ‖ := fun x ↦
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have htop : MemLp f ∞ volume :=
    (memLp_top_of_bound hFf.continuous_fourierInv.aestronglyMeasurable
      (∫ ξ, ‖𝓕 f ξ‖) (Eventually.of_forall hbd)).ae_eq hinv.symm
  rcases eq_or_ne q ∞ with rfl | hqtop
  · exact htop
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
  have hqpos : 0 < q.toReal := zero_lt_one.trans_le hq1
  set M : ℝ≥0∞ := ENNReal.ofReal (∫ ξ, ‖𝓕 f ξ‖)
  have hM_ne : M ≠ ∞ := ENNReal.ofReal_ne_top
  rw [MemLp, eLpNorm_eq_eLpNorm' hq0 hqtop hf.1.aestronglyMeasurable, eLpNorm', one_div]
  refine ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hqpos.le) (ne_of_lt ?_)
  have hle : ∀ᵐ x ∂(volume : Measure E), ‖f x‖ₑ ^ q.toReal ≤ M ^ (q.toReal - 1) * ‖f x‖ₑ := by
    filter_upwards [hinv] with x hx
    have hfx : ‖f x‖ₑ ≤ M := by
      rw [hx, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbd x)
    calc ‖f x‖ₑ ^ q.toReal
        = ‖f x‖ₑ ^ ((q.toReal - 1) + 1) := by ring_nf
      _ = ‖f x‖ₑ ^ (q.toReal - 1) * ‖f x‖ₑ := by
          rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hq1) zero_le_one, ENNReal.rpow_one]
      _ ≤ M ^ (q.toReal - 1) * ‖f x‖ₑ :=
          mul_le_mul_left (ENNReal.rpow_le_rpow hfx (sub_nonneg.2 hq1)) _
  calc ∫⁻ x, ‖f x‖ₑ ^ q.toReal
      ≤ ∫⁻ x, M ^ (q.toReal - 1) * ‖f x‖ₑ := lintegral_mono_ae hle
    _ = M ^ (q.toReal - 1) * ∫⁻ x, ‖f x‖ₑ :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hq1) hM_ne)
    _ < ∞ := ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hq1) hM_ne) hf.1.2

/-- **Reproducing convolution formula**: if `f ∈ fourierSupportedIn S` (`S` bounded) and `ψ` is
Schwartz with `𝓕 ψ = 1` on `S`, then `𝓕⁻ (𝓕 f) = f ⋆ ψ` everywhere and `f =ᵐ[volume] f ⋆ ψ`. -/
theorem fourierInv_fourier_eq_convolution {S : Set E} (hS : Bornology.IsBounded S)
    {f : E → ℂ} (hf : f ∈ fourierSupportedIn S) (ψ : SchwartzMap E ℂ)
    (hψ : ∀ ξ ∈ S, 𝓕 (ψ : E → ℂ) ξ = 1) :
    𝓕⁻ (𝓕 f) = f ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψ : E → ℂ) := by
  have hFf : Integrable (𝓕 f) volume := integrable_fourier_of_fourierSupportedIn_bounded hS hf
  have hconv_int : Integrable (f ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψ : E → ℂ)) volume :=
    hf.1.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) (ψ.integrable (μ := volume))
  have hFconv : 𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψ : E → ℂ)) = 𝓕 f := by
    ext ξ
    rw [Real.fourier_mul_convolution_eq hf.1 (ψ.integrable (μ := volume))]
    by_cases hξ : ξ ∈ S
    · rw [hψ ξ hξ, mul_one]
    · rw [hf.2 ξ hξ, zero_mul]
  have hcont_conv : Continuous (f ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψ : E → ℂ)) := by
    have hbdd : BddAbove (Set.range fun x : E ↦ ‖(ψ : E → ℂ) x‖) := by
      obtain ⟨C, hC⟩ := ψ.decay' 0 0
      exact ⟨C, by rintro _ ⟨x, rfl⟩; change ‖ψ.toFun x‖ ≤ C; simpa using hC x⟩
    exact hbdd.continuous_convolution_right_of_integrable
      (L := ContinuousLinearMap.mul ℂ ℂ) hf.1 ψ.continuous
  have hinv_conv := hcont_conv.fourierInv_fourier_eq hconv_int (hFconv ▸ hFf)
  rw [← hinv_conv, hFconv]

/-- Almost-everywhere reproducing identity `f =ᵐ[volume] f ⋆ ψ` when `𝓕 ψ = 1` on `S`. -/
theorem ae_eq_convolution_of_fourier_eq_one {S : Set E} (hS : Bornology.IsBounded S)
    {f : E → ℂ} (hf : f ∈ fourierSupportedIn S) (ψ : SchwartzMap E ℂ)
    (hψ : ∀ ξ ∈ S, 𝓕 (ψ : E → ℂ) ξ = 1) :
    f =ᵐ[volume] f ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψ : E → ℂ) := by
  rw [← fourierInv_fourier_eq_convolution hS hf ψ hψ]
  exact ae_eq_fourierInv_fourier_of_bounded hS hf

/-- **Frequency-support shift under multiplication by a band-limited Schwartz envelope**:
if `f ∈ fourierSupportedIn S` (`S` bounded) and `Φ : E → ℂ` is smooth with `tsupport Φ ⊆ B(0, r)`,
then `x ↦ f x * 𝓕⁻ Φ x` belongs to `fourierSupportedIn (S + Metric.ball 0 r)`. -/
theorem mul_fourierInv_mem_fourierSupportedIn {S : Set E} (hS : Bornology.IsBounded S)
    {f : E → ℂ} (hf : f ∈ fourierSupportedIn S)
    {Φ : E → ℂ} (hΦ_supp : HasCompactSupport Φ) (hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ)
    {r : ℝ} (hr : tsupport Φ ⊆ Metric.ball 0 r) :
    (fun x ↦ f x * 𝓕⁻ Φ x) ∈ fourierSupportedIn {ξ | ∃ τ ∈ S, ξ - τ ∈ Metric.ball 0 r} := by
  have hΦ_int : Integrable Φ volume := hΦ_sm.continuous.integrable_of_hasCompactSupport hΦ_supp
  have hFf : Integrable (𝓕 f) volume := integrable_fourier_of_fourierSupportedIn_bounded hS hf
  have hη_bdd : ∃ C, ∀ x, ‖𝓕⁻ Φ x‖ ≤ C :=
    ⟨∫ ξ, ‖Φ ξ‖, fun x ↦ VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
  have hprod_int : Integrable (fun x ↦ f x * 𝓕⁻ Φ x) volume := by
    obtain ⟨C, hC⟩ := hη_bdd
    refine (hf.1.norm.const_mul C).mono'
      (hf.1.aestronglyMeasurable.mul hΦ_int.continuous_fourierInv.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have hinv_f : f =ᵐ[volume] 𝓕⁻ (𝓕 f) := ae_eq_fourierInv_fourier_of_integrable hf.1 hFf
  have hconv_int : Integrable (𝓕 f ⋆[ContinuousLinearMap.mul ℂ ℂ] Φ) volume :=
    hFf.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hΦ_int
  have hconv_cont : Continuous (𝓕 f ⋆[ContinuousLinearMap.mul ℂ ℂ] Φ) :=
    hΦ_supp.continuous_convolution_right (L := ContinuousLinearMap.mul ℂ ℂ)
      hFf.locallyIntegrable hΦ_sm.continuous
  have hinv_conv : 𝓕⁻ (𝓕 f ⋆[ContinuousLinearMap.mul ℂ ℂ] Φ) =
      fun x ↦ 𝓕⁻ (𝓕 f) x * 𝓕⁻ Φ x := by
    ext x; exact Real.fourierInv_mul_convolution_eq hFf hΦ_int x
  have hprod_ae : (fun x ↦ f x * 𝓕⁻ Φ x) =ᵐ[volume] 𝓕⁻ (𝓕 f ⋆[ContinuousLinearMap.mul ℂ ℂ] Φ) := by
    rw [hinv_conv]
    exact hinv_f.mono fun x hx ↦ by dsimp only; rw [hx]
  have hFconv_int : Integrable (𝓕 (𝓕 f ⋆[ContinuousLinearMap.mul ℂ ℂ] Φ)) volume := by
    have hneg : 𝓕 (𝓕 f ⋆[ContinuousLinearMap.mul ℂ ℂ] Φ) =
        fun x ↦ 𝓕⁻ (𝓕 f ⋆[ContinuousLinearMap.mul ℂ ℂ] Φ) (-x) := by
      ext x
      simp only [Real.fourier_eq, Real.fourierInv_eq, inner_neg_right]
    rw [hneg]
    exact (hprod_int.congr hprod_ae).comp_neg
  have hF_eq : 𝓕 (fun x ↦ f x * 𝓕⁻ Φ x) = 𝓕 f ⋆[ContinuousLinearMap.mul ℂ ℂ] Φ := by
    have hF1 : 𝓕 (fun x ↦ f x * 𝓕⁻ Φ x) = 𝓕 (𝓕⁻ (𝓕 f ⋆[ContinuousLinearMap.mul ℂ ℂ] Φ)) := by
      ext ξ
      simp only [Real.fourier_eq]
      exact integral_congr_ae (hprod_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [hF1]
    exact hconv_cont.fourier_fourierInv_eq hconv_int hFconv_int
  refine ⟨hprod_int, fun ξ hξ ↦ ?_⟩
  rw [hF_eq, convolution_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun τ ↦ ?_)
  simp only [ContinuousLinearMap.mul_apply', Pi.zero_apply]
  by_cases hτ : τ ∈ S
  · have hnot : ξ - τ ∉ Metric.ball (0 : E) r := fun hb ↦ hξ ⟨τ, hτ, hb⟩
    have h0 : Φ (ξ - τ) = 0 := by
      by_contra hne
      exact hnot (hr (subset_tsupport Φ hne))
    rw [h0, mul_zero]
  · rw [hf.2 τ hτ, zero_mul]

/-- Every `paraboloidCapTol d N a b k` (`1 ≤ N`) is bounded. -/
lemma isBounded_paraboloidCapTol {d N : ℕ} (hN : 1 ≤ N) (a b : ℝ) (k : Fin d → Fin N) :
    Bornology.IsBounded (paraboloidCapTol d N a b k) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let M : ℝ := 1 + |a| + 1
  have hM_nn : 0 ≤ M := by positivity
  let B : ℝ := M + (d : ℝ) * M ^ 2 + |b| + 1
  have hB_nn : 0 ≤ B := by positivity
  let R : ℝ := ((d : ℝ) + 1) * B
  refine (Metric.isBounded_closedBall
    (x := (0 : EuclideanSpace ℝ (Fin (d + 1)))) (r := R)).subset ?_
  intro ξ hξ
  rw [mem_paraboloidCapTol_iff] at hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord : ∀ i : Fin d, |ξ (Fin.castSucc i)| ≤ M := fun i ↦ by
    have hk_le : ((k i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (k i).isLt
    have h1 := (hξ.1 i).1
    have h2 := (hξ.1 i).2
    have haN : |a| / (N : ℝ) ≤ |a| := div_le_self (abs_nonneg a) (by exact_mod_cast hN)
    have hkn : (((k i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]; push_cast; linarith
    have hk0 : 0 ≤ ((k i : ℕ) : ℝ) / (N : ℝ) := by positivity
    rw [abs_le]
    have ha1 : -|a| ≤ a := neg_abs_le a
    have ha2 : a ≤ |a| := le_abs_self a
    have haN1 : -|a| ≤ a / (N : ℝ) := by
      calc -|a| ≤ -(|a| / (N : ℝ)) := by linarith
        _ = (-|a|) / (N : ℝ) := by ring
        _ ≤ a / (N : ℝ) := div_le_div_of_nonneg_right ha1 hNpos.le
    have haN2 : a / (N : ℝ) ≤ |a| :=
      (div_le_div_of_nonneg_right ha2 hNpos.le).trans haN
    simp only [M]; constructor <;> linarith
  have hlast : |ξ (Fin.last d)| ≤ (d : ℝ) * M ^ 2 + |b| := by
    have hinv : ((N : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
      nlinarith [inv_nonneg.2 hNpos.le]
    have hsum : ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 ≤ (d : ℝ) * M ^ 2 := by
      calc ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2
          ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (ξ (Fin.castSucc i))]) (hcoord i)
        _ = (d : ℝ) * M ^ 2 := by simp
    have hdiff := hξ.2
    have hbn : b * ((N : ℝ)⁻¹) ^ 2 ≤ |b| := by
      calc b * ((N : ℝ)⁻¹) ^ 2 ≤ |b| * ((N : ℝ)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg _)
        _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left hinv (abs_nonneg b)
        _ = |b| := mul_one _
    have hsum_nn : 0 ≤ ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [abs_le] at hdiff ⊢
    constructor <;> linarith
  have hall : ∀ j : Fin (d + 1), ‖ξ j‖ ≤ B := fun j ↦ by
    rw [Real.norm_eq_abs]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [B]; linarith
    · have : 0 ≤ (d : ℝ) * M ^ 2 := by positivity
      simp only [B]; linarith [hcoord i, abs_nonneg b]
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  calc ∑ j : Fin (d + 1), ‖ξ j‖ ^ 2
      ≤ ∑ _j : Fin (d + 1), B ^ 2 := Finset.sum_le_sum fun j _ ↦
          sq_le_sq' (by linarith [norm_nonneg (ξ j)]) (hall j)
    _ = ((d : ℝ) + 1) * B ^ 2 := by simp
    _ ≤ ((d : ℝ) + 1) ^ 2 * B ^ 2 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        have hd2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg B)
    _ = R ^ 2 := by simp only [R]; ring

/-- Every standard `paraboloidCap d N k` (`1 ≤ N`) is bounded. -/
lemma isBounded_paraboloidCap {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N) :
    Bornology.IsBounded (paraboloidCap d N k) :=
  (isBounded_paraboloidCapTol hN 0 1 k).subset
    (paraboloidCap_subset_paraboloidCapTol le_rfl le_rfl k)

/-- Adding a ball of radius `r / N²` (`0 ≤ r`, `1 ≤ N`) to `paraboloidCap d N k` lands inside
`paraboloidCapTol d N r (1 + (2 * d + 1) * r + d * r ^ 2) k`. -/
lemma paraboloidCap_add_ball_subset_tol {d N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 ≤ r)
    (k : Fin d → Fin N) :
    {ξ | ∃ τ ∈ paraboloidCap d N k, ξ - τ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1)))
      (r * ((N : ℝ)⁻¹) ^ 2)} ⊆
      paraboloidCapTol d N r (1 + (2 * (d : ℝ) + 1) * r + (d : ℝ) * r ^ 2) k := by
  rintro ξ ⟨τ, hτ, hball⟩
  rw [mem_paraboloidCap_iff] at hτ
  rw [Metric.mem_ball, dist_zero_right] at hball
  rw [mem_paraboloidCapTol_iff]
  set η := ξ - τ
  have hη : ‖η‖ ≤ r * ((N : ℝ)⁻¹) ^ 2 := hball.le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hη_coord : ∀ j : Fin (d + 1), |η j| ≤ r * ((N : ℝ)⁻¹) ^ 2 := fun j ↦
    (PiLp.norm_apply_le η j).trans hη
  have hinv_le : ((N : ℝ)⁻¹) ^ 2 ≤ (N : ℝ)⁻¹ := by
    have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNge1
    nlinarith [inv_nonneg.2 hNpos.le]
  have hξ_eq : ∀ j, ξ j = τ j + η j := fun j ↦ by simp [η]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have h1 := (hτ.1 i).1
    have h2 := (hτ.1 i).2
    have hi := abs_le.1 (hη_coord (Fin.castSucc i))
    have hrN : r * ((N : ℝ)⁻¹) ^ 2 ≤ r / (N : ℝ) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_le hr
    rw [hξ_eq]
    exact ⟨by linarith, by linarith⟩
  · have hdecomp : ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 =
        (τ (Fin.last d) - ∑ i : Fin d, (τ (Fin.castSucc i)) ^ 2) +
          η (Fin.last d) - 2 * ∑ i : Fin d, τ (Fin.castSucc i) * η (Fin.castSucc i) -
          ∑ i : Fin d, (η (Fin.castSucc i)) ^ 2 := by
      have hsq : ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 =
          ∑ i : Fin d, (τ (Fin.castSucc i)) ^ 2 +
            2 * ∑ i : Fin d, τ (Fin.castSucc i) * η (Fin.castSucc i) +
            ∑ i : Fin d, (η (Fin.castSucc i)) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hξ_eq]; ring
      rw [hξ_eq, hsq]; ring
    rw [hdecomp]
    have hτ_le1 : ∀ i : Fin d, |τ (Fin.castSucc i)| ≤ 1 := fun i ↦ by
      have hk_le : ((k i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (k i).isLt
      have h0 : 0 ≤ τ (Fin.castSucc i) := le_trans (by positivity) (hτ.1 i).1
      have h1 : τ (Fin.castSucc i) ≤ 1 := (hτ.1 i).2.le.trans <| by
        rw [div_le_one hNpos]; push_cast; linarith
      rw [abs_of_nonneg h0]; exact h1
    have hcross : |∑ i : Fin d, τ (Fin.castSucc i) * η (Fin.castSucc i)| ≤
        (d : ℝ) * (r * ((N : ℝ)⁻¹) ^ 2) := by
      calc |∑ i : Fin d, τ (Fin.castSucc i) * η (Fin.castSucc i)|
          ≤ ∑ i : Fin d, |τ (Fin.castSucc i) * η (Fin.castSucc i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, r * ((N : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            calc |τ (Fin.castSucc i)| * |η (Fin.castSucc i)|
                ≤ 1 * (r * ((N : ℝ)⁻¹) ^ 2) :=
                  mul_le_mul (hτ_le1 i) (hη_coord (Fin.castSucc i)) (abs_nonneg _) zero_le_one
              _ = r * ((N : ℝ)⁻¹) ^ 2 := one_mul _
        _ = (d : ℝ) * (r * ((N : ℝ)⁻¹) ^ 2) := by simp
    have hsq_η : |∑ i : Fin d, (η (Fin.castSucc i)) ^ 2| ≤
        (d : ℝ) * r ^ 2 * ((N : ℝ)⁻¹) ^ 2 := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      calc ∑ i : Fin d, (η (Fin.castSucc i)) ^ 2
          ≤ ∑ _i : Fin d, (r * ((N : ℝ)⁻¹) ^ 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (η (Fin.castSucc i)),
              show 0 ≤ r * ((N : ℝ)⁻¹) ^ 2 by positivity]) (hη_coord (Fin.castSucc i))
        _ = (d : ℝ) * (r ^ 2 * ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ)⁻¹) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (d : ℝ) * (r ^ 2 * ((N : ℝ)⁻¹) ^ 2 * 1) := by
            gcongr; exact hinv_le.trans (inv_le_one_of_one_le₀ hNge1)
        _ = (d : ℝ) * r ^ 2 * ((N : ℝ)⁻¹) ^ 2 := by ring
    have h1 := hτ.2
    have h2 := hη_coord (Fin.last d)
    have htri : |(τ (Fin.last d) - ∑ i : Fin d, (τ (Fin.castSucc i)) ^ 2) +
          η (Fin.last d) - 2 * ∑ i : Fin d, τ (Fin.castSucc i) * η (Fin.castSucc i) -
          ∑ i : Fin d, (η (Fin.castSucc i)) ^ 2| ≤
        |τ (Fin.last d) - ∑ i : Fin d, (τ (Fin.castSucc i)) ^ 2| + |η (Fin.last d)| +
          2 * |∑ i : Fin d, τ (Fin.castSucc i) * η (Fin.castSucc i)| +
          |∑ i : Fin d, (η (Fin.castSucc i)) ^ 2| := by
      have ha1 := abs_sub ((τ (Fin.last d) - ∑ i : Fin d, (τ (Fin.castSucc i)) ^ 2) +
          η (Fin.last d) - 2 * ∑ i : Fin d, τ (Fin.castSucc i) * η (Fin.castSucc i))
          (∑ i : Fin d, (η (Fin.castSucc i)) ^ 2)
      have ha2 := abs_sub ((τ (Fin.last d) - ∑ i : Fin d, (τ (Fin.castSucc i)) ^ 2) +
          η (Fin.last d)) (2 * ∑ i : Fin d, τ (Fin.castSucc i) * η (Fin.castSucc i))
      have ha3 := abs_add_le (τ (Fin.last d) - ∑ i : Fin d, (τ (Fin.castSucc i)) ^ 2)
          (η (Fin.last d))
      have h2abs : |2 * ∑ i : Fin d, τ (Fin.castSucc i) * η (Fin.castSucc i)| =
          2 * |∑ i : Fin d, τ (Fin.castSucc i) * η (Fin.castSucc i)| := by
        rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      linarith
    linarith

end BoundedFourierSupport

end MeasureTheory
