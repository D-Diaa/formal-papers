module

public import PaperLib.Analysis.Sobolev.Torus.RealFracSobolev

import TauCeti.Analysis.Fourier.Monomial

/-!
# Frequency Truncation Projectors and Spatial Translation Isometries on Torus Sobolev Spaces

This module extends `PaperLib.Analysis.Sobolev.Torus.RealFracSobolev` with Fourier frequency
truncation projectors and spatial translation isometries on both complex `FracSobolev ι s` and
real-valued `RealFracSobolev ι s`:

1. Isotropic $\ell^1$ frequency balls `UnitAddTorus.freqBallSet` and product-slice frequency balls
   `UnitAddTorus.sliceBallSet` on `ι₁ ⊕ ι₂`.
2. General frequency-subset projectors `subsetProj`, isotropic ball projectors `freqBallProj`,
   `freqBallProjCompl`, smoothing projectors `freqBallProjSmooth`, and remainder projectors
   `freqBallProjComplRem` with quantitative operator-norm estimates and commutation with `toLower`.
3. Product-slice projectors `sliceProjN`, `sliceProjNCompl`, `sliceProjNComplRem`, and the
   degenerate smoothing case `sliceProjNSmoothOfEmpty` when `IsEmpty ι₁`.
4. Torus spatial translation isometries `phaseTranslate` (and `phaseTranslateCLM` /
   `phaseTranslateL`) with group homomorphism laws, pointwise shift formula on `sobolevRep`, and
   real-subspace restriction.

## Main declarations

* `UnitAddTorus.freqBallSet`, `UnitAddTorus.sliceBallSet`.
* `UnitAddTorus.FracSobolev.norm_fracMultiplierCLMOfBounded_le`,
  `UnitAddTorus.FracSobolev.subsetProj`, `UnitAddTorus.FracSobolev.freqBallProj`,
  `UnitAddTorus.FracSobolev.freqBallProjCompl`, `UnitAddTorus.FracSobolev.freqBallProjSmooth`,
  `UnitAddTorus.FracSobolev.norm_freqBallProjSmooth_le`,
  `UnitAddTorus.FracSobolev.freqBallProjComplRem`,
  `UnitAddTorus.FracSobolev.norm_freqBallProjComplRem_le`,
  `UnitAddTorus.FracSobolev.sliceProjN`, `UnitAddTorus.FracSobolev.sliceProjNCompl`,
  `UnitAddTorus.FracSobolev.sliceProjNComplRem`,
  `UnitAddTorus.FracSobolev.norm_sliceProjNComplRem_le`,
  `UnitAddTorus.FracSobolev.sliceProjNSmoothOfEmpty`,
  `UnitAddTorus.FracSobolev.phaseTranslateCLM`, `UnitAddTorus.FracSobolev.phaseTranslate`,
  `UnitAddTorus.FracSobolev.sobolevRep_phaseTranslate`.
* `UnitAddTorus.RealFracSobolev.subsetProj`, `UnitAddTorus.RealFracSobolev.freqBallProj`,
  `UnitAddTorus.RealFracSobolev.freqBallProjCompl`,
  `UnitAddTorus.RealFracSobolev.freqBallProjSmooth`,
  `UnitAddTorus.RealFracSobolev.freqBallProjComplRem`,
  `UnitAddTorus.RealFracSobolev.sliceProjN`, `UnitAddTorus.RealFracSobolev.sliceProjNCompl`,
  `UnitAddTorus.RealFracSobolev.sliceProjNComplRem`,
  `UnitAddTorus.RealFracSobolev.sliceProjNSmoothOfEmpty`,
  `UnitAddTorus.RealFracSobolev.phaseTranslate`, `UnitAddTorus.RealFracSobolev.phaseTranslateL`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise Real

namespace UnitAddTorus

/-! ### 1. Isotropic and Product-Slice Frequency Balls -/

section FrequencySets

/-- Isotropic $\ell^1$ frequency ball `{k : ι → ℤ | ∑ i, |k i| ≤ N}`. -/
def freqBallSet (ι : Type*) [Fintype ι] (N : ℝ) : Set (ι → ℤ) :=
  {k | ∑ i : ι, |(k i : ℝ)| ≤ N}

variable {ι : Type*} [Fintype ι]

/-- Definitional unfolding of `freqBallSet`. -/
theorem freqBallSet_def (N : ℝ) :
    freqBallSet ι N = {k : ι → ℤ | ∑ i : ι, |(k i : ℝ)| ≤ N} := by rfl

/-- Membership characterization for `freqBallSet`. -/
@[simp, grind =]
theorem mem_freqBallSet_iff (N : ℝ) (k : ι → ℤ) :
    k ∈ freqBallSet ι N ↔ ∑ i : ι, |(k i : ℝ)| ≤ N := by rfl

/-- Symmetry of `freqBallSet` under wavevector negation. -/
theorem mem_freqBallSet_neg (N : ℝ) (k : ι → ℤ) :
    -k ∈ freqBallSet ι N ↔ k ∈ freqBallSet ι N := by
  simp only [mem_freqBallSet_iff, Pi.neg_apply, Int.cast_neg, abs_neg]

/-- Product-slice $\ell^1$ frequency ball on `ι₁ ⊕ ι₂` truncating only the `ι₂`-modes. -/
def sliceBallSet (ι₁ ι₂ : Type*) [Fintype ι₂] (N : ℝ) : Set (ι₁ ⊕ ι₂ → ℤ) :=
  {k | ∑ j : ι₂, |(k (.inr j) : ℝ)| ≤ N}

/-- Definitional unfolding of `sliceBallSet`. -/
theorem sliceBallSet_def (ι₁ ι₂ : Type*) [Fintype ι₂] (N : ℝ) :
    sliceBallSet ι₁ ι₂ N = {k : ι₁ ⊕ ι₂ → ℤ | ∑ j : ι₂, |(k (.inr j) : ℝ)| ≤ N} := by rfl

/-- Membership characterization for `sliceBallSet`. -/
@[simp, grind =]
theorem mem_sliceBallSet_iff {ι₁ ι₂ : Type*} [Fintype ι₂] (N : ℝ) (k : ι₁ ⊕ ι₂ → ℤ) :
    k ∈ sliceBallSet ι₁ ι₂ N ↔ ∑ j : ι₂, |(k (.inr j) : ℝ)| ≤ N := by rfl

/-- Symmetry of `sliceBallSet` under wavevector negation. -/
theorem mem_sliceBallSet_neg {ι₁ ι₂ : Type*} [Fintype ι₂] (N : ℝ) (k : ι₁ ⊕ ι₂ → ℤ) :
    -k ∈ sliceBallSet ι₁ ι₂ N ↔ k ∈ sliceBallSet ι₁ ι₂ N := by
  simp only [mem_sliceBallSet_iff, Pi.neg_apply, Int.cast_neg, abs_neg]

private lemma sum_sq_le_sq_sum_abs_aux (k : ι → ℤ) :
    ∑ i : ι, (k i : ℝ) ^ 2 ≤ (∑ i : ι, |(k i : ℝ)|) ^ 2 := by
  have hterm (i : ι) : (k i : ℝ) ^ 2 = |(k i : ℝ)| ^ 2 := (sq_abs _).symm
  simp_rw [hterm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)

private lemma mFourierCoeff_lp_add_aux (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus ι)))
    (k : ι → ℤ) : mFourierCoeff (f + g) k = mFourierCoeff f k + mFourierCoeff g k := by
  have hc := (FracSobolev.mFourierCoeffCLM (d := ι) (s := 0) k).map_add
    ⟨f, memFracSobolev_zero_order f⟩ ⟨g, memFracSobolev_zero_order g⟩
  simpa only [FracSobolev.mFourierCoeffCLM_apply, FracSobolev.val_add] using hc

private def indicatorCoeff {α : Type*} (S : Set α) (k : α) : ℂ := by
  classical exact if k ∈ S then 1 else 0

private lemma indicatorCoeff_of_mem {α : Type*} {S : Set α} {k : α} (hk : k ∈ S) :
    indicatorCoeff S k = 1 := by classical dsimp only [indicatorCoeff]; simp [hk]

private lemma indicatorCoeff_of_notMem {α : Type*} {S : Set α} {k : α} (hk : k ∉ S) :
    indicatorCoeff S k = 0 := by classical dsimp only [indicatorCoeff]; simp [hk]

private lemma norm_indicatorCoeff_le_one {α : Type*} (S : Set α) (k : α) :
    ‖indicatorCoeff S k‖ ≤ 1 := by
  classical dsimp only [indicatorCoeff]; split_ifs <;> norm_num

private lemma indicatorCoeff_bdd {α : Type*} (S : Set α) :
    ∃ B : ℝ, ∀ k : α, ‖indicatorCoeff S k‖ ≤ B := ⟨1, norm_indicatorCoeff_le_one S⟩

end FrequencySets

/-! ### 2. Complex Torus Sobolev Projectors and Translation Isometries -/

namespace FracSobolev

section IsotropicProjectors

variable {ι : Type*} [Fintype ι]

/-- Operator-norm bound for `FracSobolev.fracMultiplierCLMOfBounded`. -/
theorem norm_fracMultiplierCLMOfBounded_le {s₁ s₂ : ℝ} (σ : (ι → ℤ) → ℂ)
    (hm : ∃ B, ∀ k, ‖σ k‖ ≤ B) {C : ℝ} (hC : 0 ≤ C)
    (hσ : ∀ k : ι → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)) :
    ‖fracMultiplierCLMOfBounded σ hm hσ‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  have hsq : ‖fracMultiplierCLMOfBounded σ hm hσ u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq _) ((hasSum_norm_sq u).mul_left (C ^ 2))
    rw [mFourierCoeff_fracMultiplierCLMOfBounded, norm_mul, mul_pow]
    have hsym : ‖σ k‖ ^ 2 ≤ C ^ 2 * torusBracketSq k ^ (s₁ - s₂) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hσ k) 2
      rwa [mul_pow, ← Real.rpow_two (torusBracketSq k ^ _),
        ← Real.rpow_mul (torusBracketSq_pos k).le,
        div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h1
    calc torusBracketSq k ^ s₂ * (‖σ k‖ ^ 2 * ‖mFourierCoeff u.val k‖ ^ 2)
        ≤ torusBracketSq k ^ s₂ *
            (C ^ 2 * torusBracketSq k ^ (s₁ - s₂) * ‖mFourierCoeff u.val k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsym (sq_nonneg _))
            (torusBracketSq_rpow_nonneg s₂ k)
      _ = C ^ 2 * (torusBracketSq k ^ s₁ * ‖mFourierCoeff u.val k‖ ^ 2) := by
          have hexp : torusBracketSq k ^ s₂ * torusBracketSq k ^ (s₁ - s₂) =
              torusBracketSq k ^ s₁ := by
            rw [← torusBracketSq_rpow_add, add_sub_cancel]
          calc torusBracketSq k ^ s₂ *
                (C ^ 2 * torusBracketSq k ^ (s₁ - s₂) * ‖mFourierCoeff u.val k‖ ^ 2)
              = C ^ 2 * ((torusBracketSq k ^ s₂ * torusBracketSq k ^ (s₁ - s₂)) *
                  ‖mFourierCoeff u.val k‖ ^ 2) := by ring
            _ = C ^ 2 * (torusBracketSq k ^ s₁ * ‖mFourierCoeff u.val k‖ ^ 2) := by rw [hexp]
  nlinarith [norm_nonneg (fracMultiplierCLMOfBounded σ hm hσ u), mul_nonneg hC (norm_nonneg u)]

private lemma toLower_fracMultiplierCLMOfBounded {s₁ s₂ t₁ t₂ : ℝ} (h₁ : t₁ ≤ s₁) (h₂ : t₂ ≤ s₂)
    (σ : (ι → ℤ) → ℂ) (hm : ∃ B, ∀ k, ‖σ k‖ ≤ B) {C₁ C₂ : ℝ}
    (hσ₁ : ∀ k : ι → ℤ, ‖σ k‖ ≤ C₁ * torusBracketSq k ^ ((s₁ - s₂) / 2))
    (hσ₂ : ∀ k : ι → ℤ, ‖σ k‖ ≤ C₂ * torusBracketSq k ^ ((t₁ - t₂) / 2))
    (u : FracSobolev ι s₁) :
    toLower h₂ (fracMultiplierCLMOfBounded σ hm hσ₁ u) =
      fracMultiplierCLMOfBounded σ hm hσ₂ (toLower h₁ u) := by
  apply eq_of_mFourierCoeff_eq; intro k; simp [val_toLower]

private lemma subsetProj_bound {s t : ℝ} (h : t ≤ s) (S : Set (ι → ℤ)) :
    ∀ k : ι → ℤ, ‖indicatorCoeff S k‖ ≤ 1 * torusBracketSq k ^ ((s - t) / 2) := fun k ↦ by
  rw [one_mul]
  exact (norm_indicatorCoeff_le_one S k).trans (one_le_torusBracketSq_rpow (by linarith) k)

/-- **Frequency-subset Fourier projector** `FracSobolev ι s →L[ℂ] FracSobolev ι t` for `t ≤ s`. -/
def subsetProj {s t : ℝ} (h : t ≤ s) (S : Set (ι → ℤ)) :
    FracSobolev ι s →L[ℂ] FracSobolev ι t :=
  fracMultiplierCLMOfBounded (indicatorCoeff S) (indicatorCoeff_bdd S) (subsetProj_bound h S)

theorem mFourierCoeff_subsetProj_of_mem {s t : ℝ} (h : t ≤ s) (S : Set (ι → ℤ))
    (u : FracSobolev ι s) {k : ι → ℤ} (hk : k ∈ S) :
    mFourierCoeff (subsetProj h S u).val k = mFourierCoeff u.val k := by
  dsimp only [subsetProj]
  rw [mFourierCoeff_fracMultiplierCLMOfBounded, indicatorCoeff_of_mem hk, one_mul]

theorem mFourierCoeff_subsetProj_of_notMem {s t : ℝ} (h : t ≤ s) (S : Set (ι → ℤ))
    (u : FracSobolev ι s) {k : ι → ℤ} (hk : k ∉ S) :
    mFourierCoeff (subsetProj h S u).val k = 0 := by
  dsimp only [subsetProj]
  rw [mFourierCoeff_fracMultiplierCLMOfBounded, indicatorCoeff_of_notMem hk, zero_mul]

/-- Contraction bound `‖subsetProj h S u‖ ≤ ‖u‖`. -/
theorem norm_subsetProj_le {s t : ℝ} (h : t ≤ s) (S : Set (ι → ℤ)) (u : FracSobolev ι s) :
    ‖subsetProj h S u‖ ≤ ‖u‖ := by
  have hop : ‖subsetProj (ι := ι) h S‖ ≤ 1 := norm_fracMultiplierCLMOfBounded_le _ _ zero_le_one _
  exact ((subsetProj h S).le_opNorm u).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hop (norm_nonneg u))

private lemma subsetProj_add_compl {s : ℝ} (S : Set (ι → ℤ)) (u : FracSobolev ι s) :
    subsetProj le_rfl S u + subsetProj le_rfl Sᶜ u = u := by
  apply eq_of_mFourierCoeff_eq; intro k; rw [val_add, mFourierCoeff_lp_add_aux]
  by_cases hk : k ∈ S
  · rw [mFourierCoeff_subsetProj_of_mem le_rfl S u hk,
      mFourierCoeff_subsetProj_of_notMem le_rfl Sᶜ u (fun h ↦ h hk), add_zero]
  · rw [mFourierCoeff_subsetProj_of_notMem le_rfl S u hk,
      mFourierCoeff_subsetProj_of_mem le_rfl Sᶜ u hk, zero_add]

/-- Isotropic frequency-ball truncation `freqBallProj N` on `FracSobolev ι s`. -/
def freqBallProj (N : ℝ) {s : ℝ} : FracSobolev ι s →L[ℂ] FracSobolev ι s :=
  subsetProj le_rfl (freqBallSet ι N)

/-- Definitional unfolding of `freqBallProj`. -/
theorem freqBallProj_def (N : ℝ) {s : ℝ} :
    freqBallProj (ι := ι) (s := s) N = subsetProj le_rfl (freqBallSet ι N) := by rfl

/-- Isotropic frequency-ball complement projector `freqBallProjCompl N` on `FracSobolev ι s`. -/
def freqBallProjCompl (N : ℝ) {s : ℝ} : FracSobolev ι s →L[ℂ] FracSobolev ι s :=
  subsetProj le_rfl (freqBallSet ι N)ᶜ

/-- Definitional unfolding of `freqBallProjCompl`. -/
theorem freqBallProjCompl_def (N : ℝ) {s : ℝ} :
    freqBallProjCompl (ι := ι) (s := s) N = subsetProj le_rfl (freqBallSet ι N)ᶜ := by rfl

theorem mFourierCoeff_freqBallProj_of_mem {N s : ℝ} (u : FracSobolev ι s) {k : ι → ℤ}
    (hk : k ∈ freqBallSet ι N) : mFourierCoeff (freqBallProj N u).val k = mFourierCoeff u.val k :=
  mFourierCoeff_subsetProj_of_mem le_rfl (freqBallSet ι N) u hk

theorem mFourierCoeff_freqBallProj_of_notMem {N s : ℝ} (u : FracSobolev ι s) {k : ι → ℤ}
    (hk : k ∉ freqBallSet ι N) : mFourierCoeff (freqBallProj N u).val k = 0 :=
  mFourierCoeff_subsetProj_of_notMem le_rfl (freqBallSet ι N) u hk

theorem mFourierCoeff_freqBallProjCompl_of_mem {N s : ℝ} (u : FracSobolev ι s) {k : ι → ℤ}
    (hk : k ∈ freqBallSet ι N) : mFourierCoeff (freqBallProjCompl N u).val k = 0 :=
  mFourierCoeff_subsetProj_of_notMem le_rfl (freqBallSet ι N)ᶜ u (fun h ↦ h hk)

theorem mFourierCoeff_freqBallProjCompl_of_notMem {N s : ℝ} (u : FracSobolev ι s) {k : ι → ℤ}
    (hk : k ∉ freqBallSet ι N) :
    mFourierCoeff (freqBallProjCompl N u).val k = mFourierCoeff u.val k :=
  mFourierCoeff_subsetProj_of_mem le_rfl (freqBallSet ι N)ᶜ u hk

@[simp] theorem freqBallProj_add_compl (N : ℝ) {s : ℝ} (u : FracSobolev ι s) :
    freqBallProj N u + freqBallProjCompl N u = u := subsetProj_add_compl _ u

theorem norm_freqBallProj_le (N : ℝ) {s : ℝ} (u : FracSobolev ι s) : ‖freqBallProj N u‖ ≤ ‖u‖ :=
  norm_subsetProj_le le_rfl (freqBallSet ι N) u

theorem norm_freqBallProjCompl_le (N : ℝ) {s : ℝ} (u : FracSobolev ι s) :
    ‖freqBallProjCompl N u‖ ≤ ‖u‖ := norm_subsetProj_le le_rfl (freqBallSet ι N)ᶜ u

private lemma freqBall_smoothing_symbol_bound {N s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    ∀ k : ι → ℤ, ‖indicatorCoeff (freqBallSet ι N) k‖ ≤
      ((2 : ℝ) ^ (t / 2) * N ^ t) * torusBracketSq k ^ ((s - (s + t)) / 2) := fun k ↦ by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  by_cases hk : k ∈ freqBallSet ι N
  · rw [indicatorCoeff_of_mem hk, norm_one]; rw [mem_freqBallSet_iff] at hk
    have hbr_le : torusBracketSq k ≤ 2 * N ^ 2 := by
      have h1 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
      have h2 : ∑ i : ι, (k i : ℝ) ^ 2 ≤ N ^ 2 :=
        (sum_sq_le_sq_sum_abs_aux k).trans (pow_le_pow_left₀
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hk 2)
      rw [torusBracketSq_apply]; linarith
    have hrpow_le : torusBracketSq k ^ (t / 2) ≤ (2 : ℝ) ^ (t / 2) * N ^ t := by
      have h0 := Real.rpow_le_rpow (torusBracketSq_pos k).le hbr_le (by positivity : 0 ≤ t / 2)
      rw [Real.mul_rpow zero_le_two (sq_nonneg N), ← Real.rpow_natCast N 2,
        ← Real.rpow_mul hNpos.le] at h0
      simpa only [Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h0
    rw [show (s - (s + t)) / 2 = -(t / 2) by ring, torusBracketSq_rpow_neg]
    exact (le_mul_inv_iff₀ (torusBracketSq_rpow_pos (t / 2) k)).2 (by simpa using hrpow_le)
  · rw [indicatorCoeff_of_notMem hk, norm_zero]
    exact mul_nonneg (by positivity) (torusBracketSq_rpow_nonneg _ k)

/-- **Smoothing frequency-ball projector** `FracSobolev ι s →L[ℂ] FracSobolev ι (s + t)`. -/
def freqBallProjSmooth (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    FracSobolev ι s →L[ℂ] FracSobolev ι (s + t) :=
  fracMultiplierCLMOfBounded (indicatorCoeff (freqBallSet ι N))
    (indicatorCoeff_bdd (freqBallSet ι N)) (freqBall_smoothing_symbol_bound hN ht)

theorem mFourierCoeff_freqBallProjSmooth_of_mem {N s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev ι s) {k : ι → ℤ} (hk : k ∈ freqBallSet ι N) :
    mFourierCoeff (freqBallProjSmooth N hN ht u).val k = mFourierCoeff u.val k := by
  dsimp only [freqBallProjSmooth]
  rw [mFourierCoeff_fracMultiplierCLMOfBounded, indicatorCoeff_of_mem hk, one_mul]

theorem mFourierCoeff_freqBallProjSmooth_of_notMem {N s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev ι s) {k : ι → ℤ} (hk : k ∉ freqBallSet ι N) :
    mFourierCoeff (freqBallProjSmooth N hN ht u).val k = 0 := by
  dsimp only [freqBallProjSmooth]
  rw [mFourierCoeff_fracMultiplierCLMOfBounded, indicatorCoeff_of_notMem hk, zero_mul]

/-- **Smoothing estimate**: `‖freqBallProjSmooth N hN ht u‖ ≤ 2 ^ (t / 2) * N ^ t * ‖u‖`. -/
theorem norm_freqBallProjSmooth_le (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev ι s) :
    ‖freqBallProjSmooth N hN ht u‖ ≤ (2 : ℝ) ^ (t / 2) * N ^ t * ‖u‖ :=
  ((freqBallProjSmooth N hN ht).le_opNorm u).trans (mul_le_mul_of_nonneg_right
    (norm_fracMultiplierCLMOfBounded_le _ _ (by positivity) _) (norm_nonneg u))

private lemma rem_rpow_symbol_step {N c br t : ℝ} (hN : 0 < N) (hc : 0 ≤ c) (hbr : 0 < br)
    (ht : 0 ≤ t) (hsq : N ^ 2 ≤ c * br) :
    1 ≤ (c ^ (t / 2) * N ^ (-t)) * br ^ (t / 2) := by
  have h0 := Real.rpow_le_rpow (sq_nonneg N) hsq (by positivity : 0 ≤ t / 2)
  rw [Real.mul_rpow hc hbr.le, ← Real.rpow_natCast N 2, ← Real.rpow_mul hN.le] at h0
  simp only [Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h0
  rw [Real.rpow_neg hN.le, mul_assoc, mul_comm (N ^ t)⁻¹, ← mul_assoc]
  exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hN t)).2 (by simpa [one_mul] using h0)

private lemma freqBall_rem_symbol_bound {N s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    ∀ k : ι → ℤ, ‖indicatorCoeff (freqBallSet ι N)ᶜ k‖ ≤
      (((Fintype.card ι : ℝ) + 1) ^ (t / 2) * N ^ (-t)) *
        torusBracketSq k ^ (((s + t) - s) / 2) := fun k ↦ by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  by_cases hk : k ∈ freqBallSet ι N
  · rw [indicatorCoeff_of_notMem (S := (freqBallSet ι N)ᶜ) (by simp [hk]), norm_zero]
    exact mul_nonneg (by positivity) (torusBracketSq_rpow_nonneg _ k)
  · rw [indicatorCoeff_of_mem (show k ∈ (freqBallSet ι N)ᶜ from hk), norm_one,
      show ((s + t) - s) / 2 = t / 2 by ring]
    rw [mem_freqBallSet_iff, not_le] at hk
    have hmb := hk.le.trans
      ((sum_abs_le_maxBracket k).trans (maxBracket_le_mul_sqrt_torusBracketSq k))
    have hsq : N ^ 2 ≤ ((Fintype.card ι : ℝ) + 1) * torusBracketSq k := by
      have h1 := pow_le_pow_left₀ hNpos.le hmb 2
      rwa [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (torusBracketSq_pos k).le] at h1
    exact rem_rpow_symbol_step hNpos (by positivity) (torusBracketSq_pos k) ht hsq

/-- **Remainder frequency-ball projector** `FracSobolev ι (s + t) →L[ℂ] FracSobolev ι s`. -/
def freqBallProjComplRem (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    FracSobolev ι (s + t) →L[ℂ] FracSobolev ι s :=
  fracMultiplierCLMOfBounded (indicatorCoeff (freqBallSet ι N)ᶜ)
    (indicatorCoeff_bdd (freqBallSet ι N)ᶜ) (freqBall_rem_symbol_bound hN ht)

theorem mFourierCoeff_freqBallProjComplRem_of_mem {N s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev ι (s + t)) {k : ι → ℤ} (hk : k ∈ freqBallSet ι N) :
    mFourierCoeff (freqBallProjComplRem N hN ht u).val k = 0 := by
  dsimp only [freqBallProjComplRem]
  rw [mFourierCoeff_fracMultiplierCLMOfBounded,
    indicatorCoeff_of_notMem (S := (freqBallSet ι N)ᶜ) (by simp [hk]), zero_mul]

theorem mFourierCoeff_freqBallProjComplRem_of_notMem {N s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev ι (s + t)) {k : ι → ℤ} (hk : k ∉ freqBallSet ι N) :
    mFourierCoeff (freqBallProjComplRem N hN ht u).val k = mFourierCoeff u.val k := by
  dsimp only [freqBallProjComplRem]
  rw [mFourierCoeff_fracMultiplierCLMOfBounded, indicatorCoeff_of_mem hk, one_mul]

/-- **Remainder estimate**:
`‖freqBallProjComplRem N hN ht u‖ ≤ (card ι + 1) ^ (t / 2) * N ^ (-t) * ‖u‖`. -/
theorem norm_freqBallProjComplRem_le (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev ι (s + t)) :
    ‖freqBallProjComplRem N hN ht u‖ ≤ ((Fintype.card ι : ℝ) + 1) ^ (t / 2) * N ^ (-t) * ‖u‖ :=
  ((freqBallProjComplRem N hN ht).le_opNorm u).trans (mul_le_mul_of_nonneg_right
    (norm_fracMultiplierCLMOfBounded_le _ _ (by positivity) _) (norm_nonneg u))

theorem toLower_freqBallProjSmooth {N s₁ s₂ t : ℝ} (h : s₁ ≤ s₂) (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev ι s₂) :
    toLower (by gcongr : s₁ + t ≤ s₂ + t) (freqBallProjSmooth N hN ht u) =
      freqBallProjSmooth N hN ht (toLower h u) :=
  toLower_fracMultiplierCLMOfBounded h (by gcongr : s₁ + t ≤ s₂ + t) _ _ _ _ u

theorem toLower_freqBallProjComplRem {N s₁ s₂ t : ℝ} (h : s₁ ≤ s₂) (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev ι (s₂ + t)) :
    toLower h (freqBallProjComplRem N hN ht u) =
      freqBallProjComplRem N hN ht (toLower (by gcongr : s₁ + t ≤ s₂ + t) u) :=
  toLower_fracMultiplierCLMOfBounded (by gcongr : s₁ + t ≤ s₂ + t) h _ _ _ _ u

end IsotropicProjectors

section SliceProjector

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Product-slice frequency projector `sliceProjN N` on `FracSobolev (ι₁ ⊕ ι₂) s`. -/
def sliceProjN (N : ℝ) {s : ℝ} : FracSobolev (ι₁ ⊕ ι₂) s →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) s :=
  subsetProj le_rfl (sliceBallSet ι₁ ι₂ N)

/-- Definitional unfolding of `sliceProjN`. -/
theorem sliceProjN_def (N : ℝ) {s : ℝ} :
    sliceProjN (ι₁ := ι₁) (ι₂ := ι₂) (s := s) N = subsetProj le_rfl (sliceBallSet ι₁ ι₂ N) := by
  rfl

/-- Product-slice complement projector `sliceProjNCompl N` on `FracSobolev (ι₁ ⊕ ι₂) s`. -/
def sliceProjNCompl (N : ℝ) {s : ℝ} : FracSobolev (ι₁ ⊕ ι₂) s →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) s :=
  subsetProj le_rfl (sliceBallSet ι₁ ι₂ N)ᶜ

/-- Definitional unfolding of `sliceProjNCompl`. -/
theorem sliceProjNCompl_def (N : ℝ) {s : ℝ} :
    sliceProjNCompl (ι₁ := ι₁) (ι₂ := ι₂) (s := s) N =
      subsetProj le_rfl (sliceBallSet ι₁ ι₂ N)ᶜ := by rfl

theorem mFourierCoeff_sliceProjN_of_mem {N s : ℝ} (u : FracSobolev (ι₁ ⊕ ι₂) s)
    {k : ι₁ ⊕ ι₂ → ℤ} (hk : k ∈ sliceBallSet ι₁ ι₂ N) :
    mFourierCoeff (sliceProjN N u).val k = mFourierCoeff u.val k :=
  mFourierCoeff_subsetProj_of_mem le_rfl (sliceBallSet ι₁ ι₂ N) u hk

theorem mFourierCoeff_sliceProjN_of_notMem {N s : ℝ} (u : FracSobolev (ι₁ ⊕ ι₂) s)
    {k : ι₁ ⊕ ι₂ → ℤ} (hk : k ∉ sliceBallSet ι₁ ι₂ N) :
    mFourierCoeff (sliceProjN N u).val k = 0 :=
  mFourierCoeff_subsetProj_of_notMem le_rfl (sliceBallSet ι₁ ι₂ N) u hk

theorem mFourierCoeff_sliceProjNCompl_of_mem {N s : ℝ} (u : FracSobolev (ι₁ ⊕ ι₂) s)
    {k : ι₁ ⊕ ι₂ → ℤ} (hk : k ∈ sliceBallSet ι₁ ι₂ N) :
    mFourierCoeff (sliceProjNCompl N u).val k = 0 :=
  mFourierCoeff_subsetProj_of_notMem le_rfl (sliceBallSet ι₁ ι₂ N)ᶜ u (fun h ↦ h hk)

theorem mFourierCoeff_sliceProjNCompl_of_notMem {N s : ℝ} (u : FracSobolev (ι₁ ⊕ ι₂) s)
    {k : ι₁ ⊕ ι₂ → ℤ} (hk : k ∉ sliceBallSet ι₁ ι₂ N) :
    mFourierCoeff (sliceProjNCompl N u).val k = mFourierCoeff u.val k :=
  mFourierCoeff_subsetProj_of_mem le_rfl (sliceBallSet ι₁ ι₂ N)ᶜ u hk

@[simp] theorem sliceProjN_add_compl (N : ℝ) {s : ℝ} (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    sliceProjN N u + sliceProjNCompl N u = u := subsetProj_add_compl _ u

theorem norm_sliceProjN_le (N : ℝ) {s : ℝ} (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    ‖sliceProjN N u‖ ≤ ‖u‖ := norm_subsetProj_le le_rfl (sliceBallSet ι₁ ι₂ N) u

theorem norm_sliceProjNCompl_le (N : ℝ) {s : ℝ} (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    ‖sliceProjNCompl N u‖ ≤ ‖u‖ := norm_subsetProj_le le_rfl (sliceBallSet ι₁ ι₂ N)ᶜ u

private lemma sliceBall_rem_symbol_bound {N s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    ∀ k : ι₁ ⊕ ι₂ → ℤ, ‖indicatorCoeff (sliceBallSet ι₁ ι₂ N)ᶜ k‖ ≤
      (((Fintype.card ι₂ : ℝ) + 1) ^ (t / 2) * N ^ (-t)) *
        torusBracketSq k ^ (((s + t) - s) / 2) := fun k ↦ by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  by_cases hk : k ∈ sliceBallSet ι₁ ι₂ N
  · rw [indicatorCoeff_of_notMem (S := (sliceBallSet ι₁ ι₂ N)ᶜ) (by simp [hk]), norm_zero]
    exact mul_nonneg (by positivity) (torusBracketSq_rpow_nonneg _ k)
  · rw [indicatorCoeff_of_mem (show k ∈ (sliceBallSet ι₁ ι₂ N)ᶜ from hk), norm_one,
      show ((s + t) - s) / 2 = t / 2 by ring]
    rw [mem_sliceBallSet_iff, not_le] at hk
    let k₂ : ι₂ → ℤ := fun j ↦ k (.inr j)
    have hmb := hk.le.trans ((sum_abs_le_maxBracket k₂).trans
      (maxBracket_le_mul_sqrt_torusBracketSq k₂))
    have hbr_le : torusBracketSq k₂ ≤ torusBracketSq k := by
      rw [torusBracketSq_apply, torusBracketSq_apply, add_le_add_iff_left, Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq : N ^ 2 ≤ ((Fintype.card ι₂ : ℝ) + 1) * torusBracketSq k := by
      have h1 := pow_le_pow_left₀ hNpos.le hmb 2
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (torusBracketSq_pos k₂).le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hbr_le (by positivity))
    exact rem_rpow_symbol_step hNpos (by positivity) (torusBracketSq_pos k) ht hsq

/-- **Slice remainder projector** `FracSobolev (ι₁ ⊕ ι₂) (s + t) →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) s`. -/
def sliceProjNComplRem (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    FracSobolev (ι₁ ⊕ ι₂) (s + t) →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) s :=
  fracMultiplierCLMOfBounded (indicatorCoeff (sliceBallSet ι₁ ι₂ N)ᶜ)
    (indicatorCoeff_bdd (sliceBallSet ι₁ ι₂ N)ᶜ) (sliceBall_rem_symbol_bound hN ht)

theorem mFourierCoeff_sliceProjNComplRem_of_mem {N s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev (ι₁ ⊕ ι₂) (s + t)) {k : ι₁ ⊕ ι₂ → ℤ} (hk : k ∈ sliceBallSet ι₁ ι₂ N) :
    mFourierCoeff (sliceProjNComplRem N hN ht u).val k = 0 := by
  dsimp only [sliceProjNComplRem]
  rw [mFourierCoeff_fracMultiplierCLMOfBounded,
    indicatorCoeff_of_notMem (S := (sliceBallSet ι₁ ι₂ N)ᶜ) (by simp [hk]), zero_mul]

theorem mFourierCoeff_sliceProjNComplRem_of_notMem {N s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev (ι₁ ⊕ ι₂) (s + t)) {k : ι₁ ⊕ ι₂ → ℤ} (hk : k ∉ sliceBallSet ι₁ ι₂ N) :
    mFourierCoeff (sliceProjNComplRem N hN ht u).val k = mFourierCoeff u.val k := by
  dsimp only [sliceProjNComplRem]
  rw [mFourierCoeff_fracMultiplierCLMOfBounded, indicatorCoeff_of_mem hk, one_mul]

/-- **Slice remainder estimate**:
`‖sliceProjNComplRem N hN ht u‖ ≤ (card ι₂ + 1) ^ (t / 2) * N ^ (-t) * ‖u‖`. -/
theorem norm_sliceProjNComplRem_le (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev (ι₁ ⊕ ι₂) (s + t)) :
    ‖sliceProjNComplRem N hN ht u‖ ≤ ((Fintype.card ι₂ : ℝ) + 1) ^ (t / 2) * N ^ (-t) * ‖u‖ :=
  ((sliceProjNComplRem N hN ht).le_opNorm u).trans (mul_le_mul_of_nonneg_right
    (norm_fracMultiplierCLMOfBounded_le _ _ (by positivity) _) (norm_nonneg u))

private lemma sliceBallSet_eq_freqBallSet_of_isEmpty [IsEmpty ι₁] (N : ℝ) :
    sliceBallSet ι₁ ι₂ N = freqBallSet (ι₁ ⊕ ι₂) N := by
  ext k
  simp [sliceBallSet, freqBallSet, Fintype.sum_sum_type]

/-- When `IsEmpty ι₁`, `sliceBallSet ι₁ ι₂ N = freqBallSet (ι₁ ⊕ ι₂) N`. -/
def sliceProjNSmoothOfEmpty [IsEmpty ι₁] (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    FracSobolev (ι₁ ⊕ ι₂) s →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) (s + t) :=
  fracMultiplierCLMOfBounded (indicatorCoeff (sliceBallSet ι₁ ι₂ N))
    (indicatorCoeff_bdd (sliceBallSet ι₁ ι₂ N))
    (by
      rw [sliceBallSet_eq_freqBallSet_of_isEmpty]
      exact freqBall_smoothing_symbol_bound hN ht)

/-- Definitional unfolding of `sliceProjNSmoothOfEmpty`. -/
theorem sliceProjNSmoothOfEmpty_def [IsEmpty ι₁] (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    sliceProjNSmoothOfEmpty (ι₁ := ι₁) (ι₂ := ι₂) (s := s) N hN ht =
      freqBallProjSmooth N hN ht := by
  refine ContinuousLinearMap.ext fun u ↦ eq_of_mFourierCoeff_eq fun k ↦ ?_
  dsimp only [sliceProjNSmoothOfEmpty, freqBallProjSmooth]
  rw [mFourierCoeff_fracMultiplierCLMOfBounded, mFourierCoeff_fracMultiplierCLMOfBounded,
    sliceBallSet_eq_freqBallSet_of_isEmpty]

theorem norm_sliceProjNSmoothOfEmpty_le [IsEmpty ι₁] (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    ‖sliceProjNSmoothOfEmpty (ι₁ := ι₁) N hN ht u‖ ≤ (2 : ℝ) ^ (t / 2) * N ^ t * ‖u‖ := by
  rw [sliceProjNSmoothOfEmpty_def]
  exact norm_freqBallProjSmooth_le N hN ht u

theorem toLower_sliceProjN {N s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : FracSobolev (ι₁ ⊕ ι₂) s₂) :
    toLower h (sliceProjN N u) = sliceProjN N (toLower h u) :=
  toLower_fracMultiplierCLMOfBounded h h _ _ _ _ u

theorem toLower_sliceProjNComplRem {N s₁ s₂ t : ℝ} (h : s₁ ≤ s₂) (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : FracSobolev (ι₁ ⊕ ι₂) (s₂ + t)) :
    toLower h (sliceProjNComplRem N hN ht u) =
      sliceProjNComplRem N hN ht (toLower (by gcongr : s₁ + t ≤ s₂ + t) u) :=
  toLower_fracMultiplierCLMOfBounded (by gcongr : s₁ + t ≤ s₂ + t) h _ _ _ _ u

end SliceProjector

section Translation

variable {ι : Type*} [Fintype ι]

private lemma phaseTranslate_bdd (v : UnitAddTorus ι) :
    ∃ B : ℝ, ∀ k : ι → ℤ, ‖star (mFourier k v)‖ ≤ B :=
  ⟨1, fun k ↦ by rw [norm_star, norm_mFourier_apply]⟩

private lemma phaseTranslate_bound (v : UnitAddTorus ι) (s : ℝ) :
    ∀ k : ι → ℤ, ‖star (mFourier k v)‖ ≤ 1 * torusBracketSq k ^ ((s - s) / 2) := fun k ↦ by
  rw [sub_self, zero_div, Real.rpow_zero, mul_one, norm_star, norm_mFourier_apply]

/-- Spatial translation by `v : UnitAddTorus ι` on `FracSobolev ι s`. -/
def phaseTranslateCLM (v : UnitAddTorus ι) {s : ℝ} : FracSobolev ι s →L[ℂ] FracSobolev ι s :=
  fracMultiplierCLMOfBounded (fun k ↦ star (mFourier k v))
    (phaseTranslate_bdd v) (phaseTranslate_bound v s)

@[simp] theorem mFourierCoeff_phaseTranslateCLM (v : UnitAddTorus ι) {s : ℝ}
    (u : FracSobolev ι s) (k : ι → ℤ) :
    mFourierCoeff (phaseTranslateCLM v u).val k = star (mFourier k v) * mFourierCoeff u.val k :=
  mFourierCoeff_fracMultiplierCLMOfBounded _ _ _ u k

/-- **Torus translation isometry** `phaseTranslate v : FracSobolev ι s →ₗᵢ[ℂ] FracSobolev ι s`. -/
def phaseTranslate (v : UnitAddTorus ι) {s : ℝ} : FracSobolev ι s →ₗᵢ[ℂ] FracSobolev ι s where
  toLinearMap := (phaseTranslateCLM v).toLinearMap
  norm_map' u := by
    change ‖phaseTranslateCLM v u‖ = ‖u‖
    have hsq : ‖phaseTranslateCLM v u‖ ^ 2 = ‖u‖ ^ 2 := by
      have h1 := hasSum_norm_sq (phaseTranslateCLM v u)
      have heq : (fun k : ι → ℤ ↦ torusBracketSq k ^ s *
          ‖mFourierCoeff (phaseTranslateCLM v u).val k‖ ^ 2) =
          fun k ↦ torusBracketSq k ^ s * ‖mFourierCoeff u.val k‖ ^ 2 := funext fun k ↦ by
        rw [mFourierCoeff_phaseTranslateCLM, norm_mul, norm_star, norm_mFourier_apply, one_mul]
      rw [heq] at h1; exact h1.unique (hasSum_norm_sq u)
    nlinarith [norm_nonneg (phaseTranslateCLM v u), norm_nonneg u]

@[simp] theorem mFourierCoeff_phaseTranslate (v : UnitAddTorus ι) {s : ℝ} (u : FracSobolev ι s)
    (k : ι → ℤ) :
    mFourierCoeff (phaseTranslate v u).val k = star (mFourier k v) * mFourierCoeff u.val k := by
  change mFourierCoeff (phaseTranslateCLM v u).val k =
    _; exact mFourierCoeff_phaseTranslateCLM v u k

theorem norm_phaseTranslate (v : UnitAddTorus ι) {s : ℝ} (u : FracSobolev ι s) :
    ‖phaseTranslate v u‖ = ‖u‖ := (phaseTranslate v).norm_map u

@[simp] theorem phaseTranslate_zero {s : ℝ} (u : FracSobolev ι s) : phaseTranslate 0 u = u := by
  apply eq_of_mFourierCoeff_eq; intro k
  have hz : mFourier k (0 : UnitAddTorus ι) = 1 := by
    have : (0 : UnitAddTorus ι) = fun _ ↦ ((0 : ℝ) : UnitAddCircle) := rfl
    rw [this, TauCeti.UnitAddTorus.mFourier_coe_apply]; simp
  rw [mFourierCoeff_phaseTranslate, hz, star_one, one_mul]

theorem phaseTranslate_add (v₁ v₂ : UnitAddTorus ι) {s : ℝ} (u : FracSobolev ι s) :
    phaseTranslate (v₁ + v₂) u = phaseTranslate v₁ (phaseTranslate v₂ u) := by
  apply eq_of_mFourierCoeff_eq; intro k
  rw [mFourierCoeff_phaseTranslate, mFourierCoeff_phaseTranslate, mFourierCoeff_phaseTranslate,
    mFourier_apply_add, star_mul, mul_comm (star (mFourier k v₂)), mul_assoc]

theorem toLower_phaseTranslate {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (v : UnitAddTorus ι)
    (u : FracSobolev ι s₂) : toLower h (phaseTranslate v u) = phaseTranslate v (toLower h u) :=
  toLower_fracMultiplierCLMOfBounded h h _ _ _ _ u

private lemma mFourier_neg_arg (k : ι → ℤ) (v : UnitAddTorus ι) :
    mFourier k (-v) = star (mFourier k v) := by
  have hz : mFourier k (0 : UnitAddTorus ι) = 1 := by
    have : (0 : UnitAddTorus ι) = fun _ ↦ ((0 : ℝ) : UnitAddCircle) := rfl
    rw [this, TauCeti.UnitAddTorus.mFourier_coe_apply]; simp
  have h1 : mFourier k v * mFourier k (-v) = 1 := by
    rw [← mFourier_apply_add, add_neg_cancel, hz]
  have h2 : mFourier k v * star (mFourier k v) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mFourier_apply,
      one_pow, Complex.ofReal_one]
  exact mul_left_cancel₀ (by rw [← norm_ne_zero_iff, norm_mFourier_apply]; exact one_ne_zero)
    (h1.trans h2.symm)

/-- Pointwise shift formula `sobolevRep (phaseTranslate v u).val z = sobolevRep u.val (z - v)`. -/
theorem sobolevRep_phaseTranslate {s : ℝ} (v : UnitAddTorus ι) (u : FracSobolev ι s)
    (z : UnitAddTorus ι) :
    sobolevRep (phaseTranslate v u).val z = sobolevRep u.val (z - v) := by
  rw [sobolevRep_apply, sobolevRep_apply]
  refine tsum_congr fun k ↦ ?_
  rw [mFourierCoeff_phaseTranslate, sub_eq_add_neg, mFourier_apply_add, mFourier_neg_arg]; ring

end Translation

end FracSobolev

/-! ### 3. Real Torus Sobolev Projectors and Translation Isometries -/

namespace RealFracSobolev

section RealProjectors

variable {ι : Type*} [Fintype ι]

private def liftFracCLM {s₁ s₂ : ℝ} (T : FracSobolev ι s₁ →L[ℂ] FracSobolev ι s₂) :
    RealFracSobolev ι s₁ →L[ℝ] RealFracSobolev ι s₂ :=
  (ofComplex.comp (T.restrictScalars ℝ)).comp toFracSobolev

private theorem toFracSobolev_liftFracCLM {s₁ s₂ : ℝ}
    (T : FracSobolev ι s₁ →L[ℂ] FracSobolev ι s₂)
    (hreal : ∀ u : RealFracSobolev ι s₁, IsRealFourierCoeff (T u.toFracSobolev))
    (u : RealFracSobolev ι s₁) :
    (liftFracCLM T u).toFracSobolev = T u.toFracSobolev := by
  dsimp only [liftFracCLM]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars']
  exact toFracSobolev_ofComplex_of_isReal (hreal u)

private lemma isReal_indicator_of_symm {s₁ s₂ : ℝ} (S : Set (ι → ℤ))
    (hS : ∀ k : ι → ℤ, k ∈ S → -k ∈ S) (T : FracSobolev ι s₁ →L[ℂ] FracSobolev ι s₂)
    (hmem : ∀ (u : FracSobolev ι s₁) {k}, k ∈ S →
      UnitAddTorus.mFourierCoeff (T u).val k = UnitAddTorus.mFourierCoeff u.val k)
    (hnot : ∀ (u : FracSobolev ι s₁) {k}, k ∉ S → UnitAddTorus.mFourierCoeff (T u).val k = 0)
    (u : RealFracSobolev ι s₁) : IsRealFourierCoeff (T u.toFracSobolev) := by
  rw [isRealFourierCoeff_iff]
  intro k
  by_cases hk : k ∈ S
  · rw [hmem u.toFracSobolev (hS k hk), hmem u.toFracSobolev hk]
    exact (isRealFourierCoeff_iff _).mp u.isReal k
  · have hnk : -k ∉ S := fun hm ↦ hk (neg_neg k ▸ hS (-k) hm)
    rw [hnot u.toFracSobolev hnk, hnot u.toFracSobolev hk, star_zero]

/-- Frequency-subset projector `RealFracSobolev ι s →L[ℝ] RealFracSobolev ι t`. -/
def subsetProj {s t : ℝ} (h : t ≤ s) (S : Set (ι → ℤ)) :
    RealFracSobolev ι s →L[ℝ] RealFracSobolev ι t :=
  liftFracCLM (FracSobolev.subsetProj h S)

/-- Definitional unfolding of `RealFracSobolev.subsetProj` on symmetric frequency sets `S`. -/
theorem subsetProj_def {s t : ℝ} (h : t ≤ s) (S : Set (ι → ℤ))
    (hS : ∀ k : ι → ℤ, k ∈ S → -k ∈ S) (u : RealFracSobolev ι s) :
    (subsetProj h S u).toFracSobolev = FracSobolev.subsetProj h S u.toFracSobolev :=
  toFracSobolev_liftFracCLM (FracSobolev.subsetProj h S)
    (isReal_indicator_of_symm S hS _
      (fun w _ hk ↦ FracSobolev.mFourierCoeff_subsetProj_of_mem h S w hk)
      (fun w _ hk ↦ FracSobolev.mFourierCoeff_subsetProj_of_notMem h S w hk)) u

@[simp] theorem toFracSobolev_subsetProj {s t : ℝ} (h : t ≤ s) (S : Set (ι → ℤ))
    (hS : ∀ k : ι → ℤ, k ∈ S → -k ∈ S) (u : RealFracSobolev ι s) :
    (subsetProj h S u).toFracSobolev = FracSobolev.subsetProj h S u.toFracSobolev :=
  subsetProj_def h S hS u

theorem norm_subsetProj_le {s t : ℝ} (h : t ≤ s) (S : Set (ι → ℤ))
    (u : RealFracSobolev ι s) : ‖subsetProj h S u‖ ≤ ‖u‖ := by
  change ‖ofComplex (FracSobolev.subsetProj h S u.toFracSobolev)‖ ≤ ‖u‖
  calc
    ‖ofComplex (FracSobolev.subsetProj h S u.toFracSobolev)‖
      ≤ ‖FracSobolev.subsetProj h S u.toFracSobolev‖ := norm_ofComplex_le _
    _ ≤ ‖u.toFracSobolev‖ := FracSobolev.norm_subsetProj_le h S u.toFracSobolev
    _ = ‖u‖ := norm_toFracSobolev u

/-- Isotropic frequency-ball truncation on `RealFracSobolev ι s`. -/
def freqBallProj (N : ℝ) {s : ℝ} : RealFracSobolev ι s →L[ℝ] RealFracSobolev ι s :=
  subsetProj le_rfl (freqBallSet ι N)

/-- Definitional unfolding of `RealFracSobolev.freqBallProj`. -/
theorem freqBallProj_def (N : ℝ) {s : ℝ} :
    freqBallProj (ι := ι) (s := s) N = subsetProj le_rfl (freqBallSet ι N) := by rfl

/-- Isotropic frequency-ball complement projector on `RealFracSobolev ι s`. -/
def freqBallProjCompl (N : ℝ) {s : ℝ} : RealFracSobolev ι s →L[ℝ] RealFracSobolev ι s :=
  subsetProj le_rfl (freqBallSet ι N)ᶜ

/-- Definitional unfolding of `RealFracSobolev.freqBallProjCompl`. -/
theorem freqBallProjCompl_def (N : ℝ) {s : ℝ} :
    freqBallProjCompl (ι := ι) (s := s) N = subsetProj le_rfl (freqBallSet ι N)ᶜ := by rfl

@[simp] theorem toFracSobolev_freqBallProj (N : ℝ) {s : ℝ} (u : RealFracSobolev ι s) :
    (freqBallProj N u).toFracSobolev = FracSobolev.freqBallProj N u.toFracSobolev :=
  toFracSobolev_subsetProj le_rfl (freqBallSet ι N) (fun k hk ↦ (mem_freqBallSet_neg N k).2 hk) u

@[simp] theorem toFracSobolev_freqBallProjCompl (N : ℝ) {s : ℝ} (u : RealFracSobolev ι s) :
    (freqBallProjCompl N u).toFracSobolev = FracSobolev.freqBallProjCompl N u.toFracSobolev :=
  toFracSobolev_subsetProj le_rfl (freqBallSet ι N)ᶜ
    (fun k hk hneg ↦ hk ((mem_freqBallSet_neg N k).1 hneg)) u

@[simp] theorem freqBallProj_add_compl (N : ℝ) {s : ℝ} (u : RealFracSobolev ι s) :
    freqBallProj N u + freqBallProjCompl N u = u :=
  toFracSobolev_injective (by
    rw [map_add, toFracSobolev_freqBallProj, toFracSobolev_freqBallProjCompl,
      FracSobolev.freqBallProj_add_compl])

/-- Smoothing isotropic frequency-ball projector
`RealFracSobolev ι s →L[ℝ] RealFracSobolev ι (s + t)`. -/
def freqBallProjSmooth (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    RealFracSobolev ι s →L[ℝ] RealFracSobolev ι (s + t) :=
  liftFracCLM (FracSobolev.freqBallProjSmooth N hN ht)

/-- Definitional unfolding of `RealFracSobolev.freqBallProjSmooth`. -/
theorem freqBallProjSmooth_def (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev ι s) :
    (freqBallProjSmooth N hN ht u).toFracSobolev =
      FracSobolev.freqBallProjSmooth N hN ht u.toFracSobolev :=
  toFracSobolev_liftFracCLM (FracSobolev.freqBallProjSmooth N hN ht)
    (isReal_indicator_of_symm (freqBallSet ι N) (fun k hk ↦ (mem_freqBallSet_neg N k).2 hk) _
      (fun w _ hk ↦ FracSobolev.mFourierCoeff_freqBallProjSmooth_of_mem hN ht w hk)
      (fun w _ hk ↦ FracSobolev.mFourierCoeff_freqBallProjSmooth_of_notMem hN ht w hk)) u

@[simp] theorem toFracSobolev_freqBallProjSmooth (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev ι s) :
    (freqBallProjSmooth N hN ht u).toFracSobolev =
      FracSobolev.freqBallProjSmooth N hN ht u.toFracSobolev :=
  freqBallProjSmooth_def N hN ht u

theorem norm_freqBallProjSmooth_le (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev ι s) :
    ‖freqBallProjSmooth N hN ht u‖ ≤ (2 : ℝ) ^ (t / 2) * N ^ t * ‖u‖ := by
  rw [← norm_toFracSobolev, toFracSobolev_freqBallProjSmooth, ← norm_toFracSobolev u]
  exact FracSobolev.norm_freqBallProjSmooth_le N hN ht u.toFracSobolev

theorem toLower_freqBallProjSmooth {N s₁ s₂ t : ℝ} (h : s₁ ≤ s₂) (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev ι s₂) :
    toLower (by gcongr : s₁ + t ≤ s₂ + t) (freqBallProjSmooth N hN ht u) =
      freqBallProjSmooth N hN ht (toLower h u) :=
  toFracSobolev_injective (by
    rw [toFracSobolev_toLower, toFracSobolev_freqBallProjSmooth, toFracSobolev_freqBallProjSmooth,
      toFracSobolev_toLower, FracSobolev.toLower_freqBallProjSmooth h hN ht])

/-- Remainder isotropic frequency-ball projector
`RealFracSobolev ι (s + t) →L[ℝ] RealFracSobolev ι s`. -/
def freqBallProjComplRem (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    RealFracSobolev ι (s + t) →L[ℝ] RealFracSobolev ι s :=
  liftFracCLM (FracSobolev.freqBallProjComplRem N hN ht)

/-- Definitional unfolding of `RealFracSobolev.freqBallProjComplRem`. -/
theorem freqBallProjComplRem_def (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev ι (s + t)) :
    (freqBallProjComplRem N hN ht u).toFracSobolev =
      FracSobolev.freqBallProjComplRem N hN ht u.toFracSobolev :=
  toFracSobolev_liftFracCLM (FracSobolev.freqBallProjComplRem N hN ht)
    (isReal_indicator_of_symm (freqBallSet ι N)ᶜ
      (fun k hk hn ↦ hk ((mem_freqBallSet_neg N k).1 hn)) _
      (fun w _ hk ↦ FracSobolev.mFourierCoeff_freqBallProjComplRem_of_notMem hN ht w hk)
      (fun w _ hk ↦ FracSobolev.mFourierCoeff_freqBallProjComplRem_of_mem hN ht w
        (not_notMem.1 hk))) u

@[simp] theorem toFracSobolev_freqBallProjComplRem (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev ι (s + t)) :
    (freqBallProjComplRem N hN ht u).toFracSobolev =
      FracSobolev.freqBallProjComplRem N hN ht u.toFracSobolev :=
  freqBallProjComplRem_def N hN ht u

theorem norm_freqBallProjComplRem_le (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev ι (s + t)) :
    ‖freqBallProjComplRem N hN ht u‖ ≤ ((Fintype.card ι : ℝ) + 1) ^ (t / 2) * N ^ (-t) * ‖u‖ := by
  rw [← norm_toFracSobolev, toFracSobolev_freqBallProjComplRem, ← norm_toFracSobolev u]
  exact FracSobolev.norm_freqBallProjComplRem_le N hN ht u.toFracSobolev

theorem toLower_freqBallProjComplRem {N s₁ s₂ t : ℝ} (h : s₁ ≤ s₂) (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev ι (s₂ + t)) :
    toLower h (freqBallProjComplRem N hN ht u) =
      freqBallProjComplRem N hN ht (toLower (by gcongr : s₁ + t ≤ s₂ + t) u) :=
  toFracSobolev_injective (by
    rw [toFracSobolev_toLower, toFracSobolev_freqBallProjComplRem,
      toFracSobolev_freqBallProjComplRem, toFracSobolev_toLower,
      FracSobolev.toLower_freqBallProjComplRem h hN ht])

end RealProjectors

section RealSlice

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Product-slice frequency projector `sliceProjN N` on `RealFracSobolev (ι₁ ⊕ ι₂) s`. -/
def sliceProjN (N : ℝ) {s : ℝ} :
    RealFracSobolev (ι₁ ⊕ ι₂) s →L[ℝ] RealFracSobolev (ι₁ ⊕ ι₂) s :=
  subsetProj le_rfl (sliceBallSet ι₁ ι₂ N)

/-- Definitional unfolding of `RealFracSobolev.sliceProjN`. -/
theorem sliceProjN_def (N : ℝ) {s : ℝ} :
    sliceProjN (ι₁ := ι₁) (ι₂ := ι₂) (s := s) N =
      subsetProj le_rfl (sliceBallSet ι₁ ι₂ N) := by rfl

/-- Product-slice complement projector `sliceProjNCompl N` on `RealFracSobolev (ι₁ ⊕ ι₂) s`. -/
def sliceProjNCompl (N : ℝ) {s : ℝ} :
    RealFracSobolev (ι₁ ⊕ ι₂) s →L[ℝ] RealFracSobolev (ι₁ ⊕ ι₂) s :=
  subsetProj le_rfl (sliceBallSet ι₁ ι₂ N)ᶜ

/-- Definitional unfolding of `RealFracSobolev.sliceProjNCompl`. -/
theorem sliceProjNCompl_def (N : ℝ) {s : ℝ} :
    sliceProjNCompl (ι₁ := ι₁) (ι₂ := ι₂) (s := s) N =
      subsetProj le_rfl (sliceBallSet ι₁ ι₂ N)ᶜ := by rfl

@[simp] theorem toFracSobolev_sliceProjN (N : ℝ) {s : ℝ} (u : RealFracSobolev (ι₁ ⊕ ι₂) s) :
    (sliceProjN N u).toFracSobolev = FracSobolev.sliceProjN N u.toFracSobolev :=
  toFracSobolev_subsetProj le_rfl (sliceBallSet ι₁ ι₂ N)
    (fun k hk ↦ (mem_sliceBallSet_neg N k).2 hk) u

@[simp] theorem toFracSobolev_sliceProjNCompl (N : ℝ) {s : ℝ} (u : RealFracSobolev (ι₁ ⊕ ι₂) s) :
    (sliceProjNCompl N u).toFracSobolev = FracSobolev.sliceProjNCompl N u.toFracSobolev :=
  toFracSobolev_subsetProj le_rfl (sliceBallSet ι₁ ι₂ N)ᶜ
    (fun k hk hneg ↦ hk ((mem_sliceBallSet_neg N k).1 hneg)) u

@[simp] theorem sliceProjN_add_compl (N : ℝ) {s : ℝ} (u : RealFracSobolev (ι₁ ⊕ ι₂) s) :
    sliceProjN N u + sliceProjNCompl N u = u :=
  toFracSobolev_injective (by
    rw [map_add, toFracSobolev_sliceProjN, toFracSobolev_sliceProjNCompl,
      FracSobolev.sliceProjN_add_compl])

theorem norm_sliceProjN_le (N : ℝ) {s : ℝ} (u : RealFracSobolev (ι₁ ⊕ ι₂) s) :
    ‖sliceProjN N u‖ ≤ ‖u‖ := by
  rw [← norm_toFracSobolev, toFracSobolev_sliceProjN, ← norm_toFracSobolev u]
  exact FracSobolev.norm_sliceProjN_le N u.toFracSobolev

theorem norm_sliceProjNCompl_le (N : ℝ) {s : ℝ} (u : RealFracSobolev (ι₁ ⊕ ι₂) s) :
    ‖sliceProjNCompl N u‖ ≤ ‖u‖ := by
  rw [← norm_toFracSobolev, toFracSobolev_sliceProjNCompl, ← norm_toFracSobolev u]
  exact FracSobolev.norm_sliceProjNCompl_le N u.toFracSobolev

theorem toLower_sliceProjN {N s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : RealFracSobolev (ι₁ ⊕ ι₂) s₂) :
    toLower h (sliceProjN N u) = sliceProjN N (toLower h u) :=
  toFracSobolev_injective (by
    rw [toFracSobolev_toLower, toFracSobolev_sliceProjN, toFracSobolev_sliceProjN,
      toFracSobolev_toLower, FracSobolev.toLower_sliceProjN h])

/-- Remainder product-slice projector
`RealFracSobolev (ι₁ ⊕ ι₂) (s + t) →L[ℝ] RealFracSobolev (ι₁ ⊕ ι₂) s`. -/
def sliceProjNComplRem (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    RealFracSobolev (ι₁ ⊕ ι₂) (s + t) →L[ℝ] RealFracSobolev (ι₁ ⊕ ι₂) s :=
  liftFracCLM (FracSobolev.sliceProjNComplRem N hN ht)

/-- Definitional unfolding of `RealFracSobolev.sliceProjNComplRem`. -/
theorem sliceProjNComplRem_def (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev (ι₁ ⊕ ι₂) (s + t)) :
    (sliceProjNComplRem N hN ht u).toFracSobolev =
      FracSobolev.sliceProjNComplRem N hN ht u.toFracSobolev :=
  toFracSobolev_liftFracCLM (FracSobolev.sliceProjNComplRem N hN ht)
    (isReal_indicator_of_symm (sliceBallSet ι₁ ι₂ N)ᶜ
      (fun k hk hn ↦ hk ((mem_sliceBallSet_neg N k).1 hn)) _
      (fun w _ hk ↦ FracSobolev.mFourierCoeff_sliceProjNComplRem_of_notMem hN ht w hk)
      (fun w _ hk ↦ FracSobolev.mFourierCoeff_sliceProjNComplRem_of_mem hN ht w
        (not_notMem.1 hk))) u

@[simp] theorem toFracSobolev_sliceProjNComplRem (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev (ι₁ ⊕ ι₂) (s + t)) :
    (sliceProjNComplRem N hN ht u).toFracSobolev =
      FracSobolev.sliceProjNComplRem N hN ht u.toFracSobolev :=
  sliceProjNComplRem_def N hN ht u

theorem norm_sliceProjNComplRem_le (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev (ι₁ ⊕ ι₂) (s + t)) :
    ‖sliceProjNComplRem N hN ht u‖ ≤ ((Fintype.card ι₂ : ℝ) + 1) ^ (t / 2) * N ^ (-t) * ‖u‖ := by
  rw [← norm_toFracSobolev, toFracSobolev_sliceProjNComplRem, ← norm_toFracSobolev u]
  exact FracSobolev.norm_sliceProjNComplRem_le N hN ht u.toFracSobolev

theorem toLower_sliceProjNComplRem {N s₁ s₂ t : ℝ} (h : s₁ ≤ s₂) (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev (ι₁ ⊕ ι₂) (s₂ + t)) :
    toLower h (sliceProjNComplRem N hN ht u) =
      sliceProjNComplRem N hN ht (toLower (by gcongr : s₁ + t ≤ s₂ + t) u) :=
  toFracSobolev_injective (by
    rw [toFracSobolev_toLower, toFracSobolev_sliceProjNComplRem, toFracSobolev_sliceProjNComplRem,
      toFracSobolev_toLower, FracSobolev.toLower_sliceProjNComplRem h hN ht])

/-- When `IsEmpty ι₁`, `sliceProjN` promotes to a smoothing operator on `RealFracSobolev`. -/
def sliceProjNSmoothOfEmpty [IsEmpty ι₁] (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    RealFracSobolev (ι₁ ⊕ ι₂) s →L[ℝ] RealFracSobolev (ι₁ ⊕ ι₂) (s + t) :=
  liftFracCLM (FracSobolev.sliceProjNSmoothOfEmpty N hN ht)

/-- Definitional unfolding of `RealFracSobolev.sliceProjNSmoothOfEmpty`. -/
theorem sliceProjNSmoothOfEmpty_def [IsEmpty ι₁] (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    sliceProjNSmoothOfEmpty (ι₁ := ι₁) (ι₂ := ι₂) (s := s) N hN ht =
      freqBallProjSmooth N hN ht := by
  refine ContinuousLinearMap.ext fun u ↦ toFracSobolev_injective ?_
  have hreal1 : ∀ w : RealFracSobolev (ι₁ ⊕ ι₂) s,
      IsRealFourierCoeff (FracSobolev.sliceProjNSmoothOfEmpty N hN ht w.toFracSobolev) :=
    isReal_indicator_of_symm (sliceBallSet ι₁ ι₂ N)
      (fun k hk ↦ (mem_sliceBallSet_neg N k).2 hk) _
      (fun w _ hk ↦ by
        rw [FracSobolev.sliceProjNSmoothOfEmpty_def]
        exact FracSobolev.mFourierCoeff_freqBallProjSmooth_of_mem hN ht w
          (by rwa [← FracSobolev.sliceBallSet_eq_freqBallSet_of_isEmpty]))
      (fun w _ hk ↦ by
        rw [FracSobolev.sliceProjNSmoothOfEmpty_def]
        exact FracSobolev.mFourierCoeff_freqBallProjSmooth_of_notMem hN ht w
          (by rwa [← FracSobolev.sliceBallSet_eq_freqBallSet_of_isEmpty]))
  dsimp only [sliceProjNSmoothOfEmpty, freqBallProjSmooth]
  rw [toFracSobolev_liftFracCLM _ hreal1, toFracSobolev_liftFracCLM _ (fun w ↦ by
    have h := toFracSobolev_freqBallProjSmooth N hN ht w
    dsimp only [freqBallProjSmooth] at h
    exact isReal_indicator_of_symm (freqBallSet (ι₁ ⊕ ι₂) N)
      (fun k hk ↦ (mem_freqBallSet_neg N k).2 hk) _
      (fun w' _ hk ↦ FracSobolev.mFourierCoeff_freqBallProjSmooth_of_mem hN ht w' hk)
      (fun w' _ hk ↦ FracSobolev.mFourierCoeff_freqBallProjSmooth_of_notMem hN ht w' hk) w),
    FracSobolev.sliceProjNSmoothOfEmpty_def]

theorem norm_sliceProjNSmoothOfEmpty_le [IsEmpty ι₁] (N : ℝ) {s t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (u : RealFracSobolev (ι₁ ⊕ ι₂) s) :
    ‖sliceProjNSmoothOfEmpty (ι₁ := ι₁) N hN ht u‖ ≤ (2 : ℝ) ^ (t / 2) * N ^ t * ‖u‖ := by
  rw [sliceProjNSmoothOfEmpty_def]
  exact norm_freqBallProjSmooth_le N hN ht u

end RealSlice

section RealTranslation

variable {ι : Type*} [Fintype ι]

private lemma isReal_phaseTranslate (v : UnitAddTorus ι) {s : ℝ} (u : RealFracSobolev ι s) :
    IsRealFourierCoeff (FracSobolev.phaseTranslateCLM v u.toFracSobolev) := by
  rw [isRealFourierCoeff_iff]
  intro k
  rw [FracSobolev.mFourierCoeff_phaseTranslateCLM, FracSobolev.mFourierCoeff_phaseTranslateCLM,
    mFourier_neg, ← Complex.star_def, star_mul, star_star, (isRealFourierCoeff_iff _).mp u.isReal k,
    mul_comm]

/-- **Real torus translation isometry**
`RealFracSobolev.phaseTranslate v : RealFracSobolev ι s →ₗᵢ[ℝ] RealFracSobolev ι s`. -/
def phaseTranslate (v : UnitAddTorus ι) {s : ℝ} :
    RealFracSobolev ι s →ₗᵢ[ℝ] RealFracSobolev ι s where
  toLinearMap := (liftFracCLM (FracSobolev.phaseTranslateCLM v)).toLinearMap
  norm_map' u := by
    change ‖liftFracCLM (FracSobolev.phaseTranslateCLM v) u‖ = ‖u‖
    rw [← norm_toFracSobolev,
      toFracSobolev_liftFracCLM (FracSobolev.phaseTranslateCLM v) (isReal_phaseTranslate v) u]
    change ‖FracSobolev.phaseTranslate v u.toFracSobolev‖ = _
    rw [FracSobolev.norm_phaseTranslate, norm_toFracSobolev]

/-- Continuous real-linear translation operator `RealFracSobolev ι s →L[ℝ] RealFracSobolev ι s`. -/
def phaseTranslateL (v : UnitAddTorus ι) {s : ℝ} :
    RealFracSobolev ι s →L[ℝ] RealFracSobolev ι s := (phaseTranslate v).toContinuousLinearMap

/-- Definitional unfolding of `RealFracSobolev.phaseTranslateL`. -/
theorem phaseTranslateL_def (v : UnitAddTorus ι) {s : ℝ} :
    phaseTranslateL (ι := ι) (s := s) v = (phaseTranslate v).toContinuousLinearMap := by rfl

@[simp] theorem toFracSobolev_phaseTranslate (v : UnitAddTorus ι) {s : ℝ}
    (u : RealFracSobolev ι s) :
    (phaseTranslate v u).toFracSobolev = FracSobolev.phaseTranslate v u.toFracSobolev := by
  change (liftFracCLM (FracSobolev.phaseTranslateCLM v) u).toFracSobolev = _
  rw [toFracSobolev_liftFracCLM (FracSobolev.phaseTranslateCLM v) (isReal_phaseTranslate v) u]
  dsimp only [FracSobolev.phaseTranslate]; rfl

/-- Definitional unfolding of `RealFracSobolev.phaseTranslate`. -/
theorem phaseTranslate_def (v : UnitAddTorus ι) {s : ℝ} (u : RealFracSobolev ι s) :
    (phaseTranslate v u).toFracSobolev = FracSobolev.phaseTranslate v u.toFracSobolev :=
  toFracSobolev_phaseTranslate v u

@[simp] theorem phaseTranslateL_apply (v : UnitAddTorus ι) {s : ℝ} (u : RealFracSobolev ι s) :
    phaseTranslateL v u = phaseTranslate v u := by rfl

theorem mFourierCoeff_phaseTranslate (v : UnitAddTorus ι) {s : ℝ} (u : RealFracSobolev ι s)
    (k : ι → ℤ) :
    mFourierCoeff (phaseTranslate v u) k = star (mFourier k v) * mFourierCoeff u k := by
  rw [mFourierCoeff_apply, mFourierCoeff_apply, toFracSobolev_phaseTranslate]
  exact FracSobolev.mFourierCoeff_phaseTranslate v u.toFracSobolev k

theorem norm_phaseTranslate (v : UnitAddTorus ι) {s : ℝ} (u : RealFracSobolev ι s) :
    ‖phaseTranslate v u‖ = ‖u‖ := (phaseTranslate v).norm_map u

@[simp] theorem phaseTranslate_zero {s : ℝ} (u : RealFracSobolev ι s) : phaseTranslate 0 u = u :=
  toFracSobolev_injective (by
    rw [toFracSobolev_phaseTranslate, FracSobolev.phaseTranslate_zero])

theorem phaseTranslate_add (v₁ v₂ : UnitAddTorus ι) {s : ℝ} (u : RealFracSobolev ι s) :
    phaseTranslate (v₁ + v₂) u = phaseTranslate v₁ (phaseTranslate v₂ u) :=
  toFracSobolev_injective (by
    simp only [toFracSobolev_phaseTranslate, FracSobolev.phaseTranslate_add])

theorem toLower_phaseTranslate {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (v : UnitAddTorus ι)
    (u : RealFracSobolev ι s₂) :
    toLower h (phaseTranslate v u) = phaseTranslate v (toLower h u) :=
  toFracSobolev_injective (by
    simp only [toFracSobolev_toLower, toFracSobolev_phaseTranslate,
      FracSobolev.toLower_phaseTranslate])

end RealTranslation

end RealFracSobolev

end UnitAddTorus

end
end
