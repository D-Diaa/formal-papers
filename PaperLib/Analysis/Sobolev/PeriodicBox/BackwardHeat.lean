module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Gevrey
public import PaperLib.Analysis.Sobolev.PeriodicBox.Volterra

/-!
# Backward Regularized Semilinear Heat Equations on Periodic Boxes

This module develops real-Hilbert-space lifts of the periodic-box Sobolev operators together with
global well-posedness, conditional stability, and quantitative Gevrey spectral convergence for
spectrally regularized backward semilinear heat equations on `PeriodicBoxSobolev`:

1. **Real-valued Hilbert subspace operators**: `ℝ`-linear continuous lifts `inclusionReal`,
   `heatSemigroupReal`, `heatSmoothReal`, `spectralCutProjReal`, `spectralCutLiftReal`,
   `backwardHeatCutReal`, `backwardHeatCutLiftReal`, and `negLaplacianReal` on `realSubmodule`,
   together with real `L²` composition `realComposeReal`.
2. **Backward regularized semilinear heat equations**: `IsForwardHeatMild` and
   `IsBackwardHeatCutMild`, global backward regularized well-posedness
   `exists_unique_backwardHeatCut_mild`, conditional `L²` and `Hˢ` stability
   (`norm_spectralCutProjReal_sub_backwardHeatCut_le_L2`, `norm_backwardHeatCut_sub_le`),
   quantitative Gevrey spectral convergence `norm_sub_backwardHeatCut_le`, and a concrete
   cosine-mode witness `cosineForwardHeatWitness`.

## Main declarations

* Real operators: `PeriodicBox.inclusionReal`, `PeriodicBox.heatSemigroupReal`,
  `PeriodicBox.heatSmoothReal`, `PeriodicBox.spectralCutProjReal`,
  `PeriodicBox.spectralCutLiftReal`, `PeriodicBox.backwardHeatCutReal`,
  `PeriodicBox.backwardHeatCutLiftReal`, `PeriodicBox.negLaplacianReal`,
  `PeriodicBox.realComposeReal`.
* Backward regularized heat equations: `PeriodicBox.IsForwardHeatMild`,
  `PeriodicBox.IsBackwardHeatCutMild`, `PeriodicBox.exists_unique_backwardHeatCut_mild`,
  `PeriodicBox.spectralCutProjReal_eq_self_of_isBackwardHeatCutMild`,
  `PeriodicBox.norm_spectralCutProjReal_sub_backwardHeatCut_le_L2`,
  `PeriodicBox.norm_backwardHeatCut_sub_le`, `PeriodicBox.norm_sub_backwardHeatCut_le`,
  `PeriodicBox.cosineForwardHeatWitness`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PeriodicBox

/-! ### 1. Real-Valued Hilbert Subspace Operators -/

section RealOperators

variable {d : ℕ} {L : Fin d → ℝ} {r s t C : ℝ}

/-- `backwardHeatCutLift` commutes with Fourier conjugation. -/
theorem backwardHeatCutLift_conj (L : Fin d → ℝ) (r s t C : ℝ) (u : PeriodicBoxSobolev L r) :
    backwardHeatCutLift L r s t C (conj u) = conj (backwardHeatCutLift L r s t C u) := by
  ext k; simp only [backwardHeatCutLift_coeff, conj_coeff, freqSq_neg]
  split_ifs <;> simp only [_root_.map_mul, Complex.conj_ofReal, map_zero]

/-- `negLaplacian` commutes with Fourier conjugation. -/
theorem negLaplacian_conj (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 2)) :
    negLaplacian L s (conj u) = conj (negLaplacian L s u) := by
  ext k; simp only [negLaplacian_coeff, conj_coeff, freqSq_neg, _root_.map_mul, Complex.conj_ofReal]

/-- Factorization `backwardHeatCutLift L r s t C u = backwardHeatCut L s t C
(spectralCutLift L r s C u)`. -/
theorem backwardHeatCutLift_eq_backwardHeatCut_comp_spectralCutLift (L : Fin d → ℝ)
    (r s t C : ℝ) (u : PeriodicBoxSobolev L r) :
    backwardHeatCutLift L r s t C u =
      backwardHeatCut L s t C (spectralCutLift L r s C u) := by
  ext k; simp only [backwardHeatCutLift_coeff, backwardHeatCut_coeff, spectralCutLift_coeff]
  split_ifs <;> simp

/-- Strong continuity of `t ↦ backwardHeatCutLift L r s t C u` on `ℝ`. -/
theorem continuous_backwardHeatCutLift_apply (L : Fin d → ℝ) (r s C : ℝ)
    (u : PeriodicBoxSobolev L r) :
    Continuous fun t : ℝ ↦ backwardHeatCutLift L r s t C u := by
  simpa only [backwardHeatCutLift_eq_backwardHeatCut_comp_spectralCutLift] using
    continuous_backwardHeatCut_apply L s C (spectralCutLift L r s C u)

/-- Forward-backward semigroup cancellation across Sobolev inclusions:
`backwardHeatCutLift L q s t C (heatSemigroup L q t (inclusion hqs u)) = spectralCutProj L s C u`
for `q ≤ s` and `t ≥ 0`. -/
theorem backwardHeatCutLift_comp_heatSemigroup {q : ℝ} (hqs : q ≤ s) (ht : 0 ≤ t) (C : ℝ)
    (u : PeriodicBoxSobolev L s) :
    backwardHeatCutLift L q s t C (heatSemigroup L q t (inclusion hqs u)) =
      spectralCutProj L s C u := by
  ext k
  simp only [backwardHeatCutLift_coeff, heatSemigroup_coeff ht, inclusion_coeff,
    spectralCutProj_coeff]
  split_ifs <;> [ (rw [← _root_.mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp); rfl ]

/-- Exponential shift identity across Sobolev regularity `q`:
`backwardHeatCutLift L q s t₁ C (heatSemigroup L q t₂ u) = backwardHeatCutLift L q s (t₁ - t₂) C u`
whenever `0 ≤ t₂`. -/
theorem backwardHeatCutLift_comp_heatSemigroup_sub {q : ℝ} {t₁ t₂ : ℝ} (ht₂ : 0 ≤ t₂) (C : ℝ)
    (u : PeriodicBoxSobolev L q) :
    backwardHeatCutLift L q s t₁ C (heatSemigroup L q t₂ u) =
      backwardHeatCutLift L q s (t₁ - t₂) C u := by
  ext k
  simp only [backwardHeatCutLift_coeff, heatSemigroup_coeff ht₂]
  split_ifs
  · rw [← _root_.mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3; ring
  · rfl

private def restrictRealCLM {r s : ℝ} (T : PeriodicBoxSobolev L r →L[ℂ] PeriodicBoxSobolev L s)
    (hT : ∀ u, T (conj u) = conj (T u)) :
    realSubmodule L r →L[ℝ] realSubmodule L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨T u.1, by rw [mem_realSubmodule, ← hT, mem_realSubmodule.1 u.2]⟩
      map_add' := fun u v ↦ Subtype.ext (T.map_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext <| by
        change T (c • u.1) = c • T u.1
        rw [← Complex.coe_smul, ← Complex.coe_smul, T.map_smul] }
    ‖T‖ fun u ↦ T.le_opNorm u.1

/-- Canonical Sobolev inclusion `realSubmodule L s →L[ℝ] realSubmodule L r` for `r ≤ s`. -/
def inclusionReal (L : Fin d → ℝ) {r s : ℝ} (hrs : r ≤ s) :
    realSubmodule L s →L[ℝ] realSubmodule L r :=
  restrictRealCLM (inclusion hrs) (inclusion_conj hrs)

@[simp] theorem coe_inclusionReal (hrs : r ≤ s) (u : realSubmodule L s) :
    ((inclusionReal L hrs u : realSubmodule L r) : PeriodicBoxSobolev L r) =
      inclusion hrs (u : PeriodicBoxSobolev L s) := by rfl

/-- Contraction bound `‖inclusionReal L hrs u‖ ≤ ‖u‖`. -/
theorem norm_inclusionReal_le (hrs : r ≤ s) (u : realSubmodule L s) :
    ‖inclusionReal L hrs u‖ ≤ ‖u‖ :=
  norm_inclusion_le hrs (u : PeriodicBoxSobolev L s)

/-- Injectivity of `inclusionReal L hrs`. -/
theorem inclusionReal_injective (hrs : r ≤ s) :
    Function.Injective (inclusionReal L hrs) := fun _ _ h ↦ Subtype.ext <|
  inclusion_injective hrs (by simpa only [coe_inclusionReal] using congrArg Subtype.val h)

@[simp] theorem inclusionReal_refl (u : realSubmodule L s) :
    inclusionReal L le_rfl u = u := by
  apply Subtype.ext; simp

@[simp] theorem inclusionReal_comp {q : ℝ} (hqr : q ≤ r) (hrs : r ≤ s)
    (u : realSubmodule L s) :
    inclusionReal L hqr (inclusionReal L hrs u) = inclusionReal L (hqr.trans hrs) u := by
  apply Subtype.ext; simp

/-- Shifted heat semigroup restricted to `realSubmodule L s`. -/
def heatSemigroupReal (L : Fin d → ℝ) (s t : ℝ) :
    realSubmodule L s →L[ℝ] realSubmodule L s :=
  restrictRealCLM (heatSemigroup L s t) fun u ↦ by
    rcases le_total 0 t with ht | ht
    · exact heatSemigroup_conj ht u
    · ext k; simp [heatSemigroup_def, max_eq_right ht]

@[simp] theorem coe_heatSemigroupReal (s t : ℝ) (u : realSubmodule L s) :
    ((heatSemigroupReal L s t u : realSubmodule L s) : PeriodicBoxSobolev L s) =
      heatSemigroup L s t (u : PeriodicBoxSobolev L s) := by rfl

/-- Exponential decay `‖heatSemigroupReal L s t u‖ ≤ exp(-t) * ‖u‖` for `t ≥ 0`. -/
theorem norm_heatSemigroupReal_le (ht : 0 ≤ t) (u : realSubmodule L s) :
    ‖heatSemigroupReal L s t u‖ ≤ Real.exp (-t) * ‖u‖ :=
  norm_heatSemigroup_le ht (u : PeriodicBoxSobolev L s)

/-- Contraction bound `‖heatSemigroupReal L s t u‖ ≤ ‖u‖` for `t ≥ 0`. -/
theorem norm_heatSemigroupReal_le_self (ht : 0 ≤ t) (u : realSubmodule L s) :
    ‖heatSemigroupReal L s t u‖ ≤ ‖u‖ :=
  norm_heatSemigroup_le_self ht (u : PeriodicBoxSobolev L s)

@[simp] theorem heatSemigroupReal_zero (u : realSubmodule L s) :
    heatSemigroupReal L s 0 u = u := by
  apply Subtype.ext; simp

/-- Semigroup law for `heatSemigroupReal`. -/
theorem heatSemigroupReal_add {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (u : realSubmodule L s) :
    heatSemigroupReal L s (t₁ + t₂) u =
      heatSemigroupReal L s t₁ (heatSemigroupReal L s t₂ u) := by
  apply Subtype.ext; simp [heatSemigroup_add ht₁ ht₂]

/-- Compatibility of `heatSemigroupReal` with `inclusionReal`. -/
theorem heatSemigroupReal_comm_inclusionReal (hrs : r ≤ s) (t : ℝ) (u : realSubmodule L s) :
    inclusionReal L hrs (heatSemigroupReal L s t u) =
      heatSemigroupReal L r t (inclusionReal L hrs u) := by
  apply Subtype.ext; simp [heatSemigroup_comm_inclusion]

/-- Strong continuity of `t ↦ heatSemigroupReal L s t u`. -/
theorem continuous_heatSemigroupReal_apply (L : Fin d → ℝ) (s : ℝ) (u : realSubmodule L s) :
    Continuous fun t : ℝ ↦ heatSemigroupReal L s t u :=
  (continuous_heatSemigroup_apply L s (u : PeriodicBoxSobolev L s)).subtype_mk _

/-- Parabolic smoothing operator `e^{-t(I - Δ)}` restricted to `realSubmodule`. -/
def heatSmoothReal (L : Fin d → ℝ) (r s t : ℝ) (ht : 0 < t) (hrs : r ≤ s) :
    realSubmodule L r →L[ℝ] realSubmodule L s :=
  restrictRealCLM (heatSmooth L r s t ht hrs) (heatSmooth_conj ht hrs)

@[simp] theorem coe_heatSmoothReal (ht : 0 < t) (hrs : r ≤ s) (u : realSubmodule L r) :
    ((heatSmoothReal L r s t ht hrs u : realSubmodule L s) : PeriodicBoxSobolev L s) =
      heatSmooth L r s t ht hrs (u : PeriodicBoxSobolev L r) := by rfl

/-- Sharp parabolic smoothing bound for `heatSmoothReal`. -/
theorem norm_heatSmoothReal_le (ht : 0 < t) (hrs : r ≤ s) (u : realSubmodule L r) :
    ‖heatSmoothReal L r s t ht hrs u‖ ≤
      ((s - r) / (2 * Real.exp 1 * t)) ^ ((s - r) / 2) * ‖u‖ :=
  norm_heatSmooth_le ht hrs (u : PeriodicBoxSobolev L r)

/-- Spectral cutoff projection `Π_C` on `realSubmodule L s`. -/
def spectralCutProjReal (L : Fin d → ℝ) (s C : ℝ) :
    realSubmodule L s →L[ℝ] realSubmodule L s :=
  restrictRealCLM (spectralCutProj L s C) (spectralCutProj_conj L s C)

@[simp] theorem coe_spectralCutProjReal (s C : ℝ) (u : realSubmodule L s) :
    ((spectralCutProjReal L s C u : realSubmodule L s) : PeriodicBoxSobolev L s) =
      spectralCutProj L s C (u : PeriodicBoxSobolev L s) := by rfl

@[simp] theorem spectralCutProjReal_idem (s C : ℝ) (u : realSubmodule L s) :
    spectralCutProjReal L s C (spectralCutProjReal L s C u) = spectralCutProjReal L s C u := by
  apply Subtype.ext; simp

/-- `spectralCutProjReal` is symmetric on the real Hilbert space `realSubmodule L s`. -/
theorem inner_spectralCutProjReal_left (L : Fin d → ℝ) (s C : ℝ) (u v : realSubmodule L s) :
    ⟪spectralCutProjReal L s C u, v⟫_ℝ = ⟪u, spectralCutProjReal L s C v⟫_ℝ := by
  simp only [real_inner_eq_re, coe_spectralCutProjReal, inner_spectralCutProj_left]

/-- Non-expansiveness of `spectralCutProjReal`. -/
theorem norm_spectralCutProjReal_le (L : Fin d → ℝ) (s C : ℝ) (u : realSubmodule L s) :
    ‖spectralCutProjReal L s C u‖ ≤ ‖u‖ :=
  norm_spectralCutProj_le L s C (u : PeriodicBoxSobolev L s)

/-- Tail contraction `‖u - spectralCutProjReal L s C u‖ ≤ ‖u‖`. -/
theorem norm_sub_spectralCutProjReal_le (L : Fin d → ℝ) (s C : ℝ) (u : realSubmodule L s) :
    ‖u - spectralCutProjReal L s C u‖ ≤ ‖u‖ :=
  norm_sub_spectralCutProj_le L s C (u : PeriodicBoxSobolev L s)

/-- Compatibility of `spectralCutProjReal` with `inclusionReal`. -/
theorem spectralCutProjReal_comm_inclusionReal (hrs : r ≤ s) (C : ℝ) (u : realSubmodule L s) :
    inclusionReal L hrs (spectralCutProjReal L s C u) =
      spectralCutProjReal L r C (inclusionReal L hrs u) := by
  apply Subtype.ext; simp [spectralCutProj_comm_inclusion]

/-- Spectral tail decay `(C₁)` on `realSubmodule L s` for `MemGevrey`. -/
theorem norm_sub_spectralCutProjReal_le_of_memGevrey {σ θ : ℝ} {u : realSubmodule L s}
    (hu : MemGevrey L s σ θ (u : PeriodicBoxSobolev L s)) (hσ : 0 ≤ σ) (hθ : 0 < θ)
    (hC : 1 ≤ C) :
    ‖u - spectralCutProjReal L s C u‖ ≤
      Real.exp (-σ * C ^ θ) * gevreyNorm L s σ θ (u : PeriodicBoxSobolev L s) :=
  norm_sub_spectralCutProj_le_of_memGevrey hu hσ hθ hC

/-- Inverse spectral tail bound across `inclusionReal`: if `r ≤ s`, `1 ≤ C`, and
`spectralCutProjReal L s C u = 0`, then `‖inclusionReal L hrs u‖ ≤ C ^ (-(s - r) / 2) * ‖u‖`. -/
theorem norm_inclusionReal_le_of_spectralCutProjReal_eq_zero {hrs : r ≤ s} (hC : 1 ≤ C)
    {u : realSubmodule L s} (hu : spectralCutProjReal L s C u = 0) :
    ‖inclusionReal L hrs u‖ ≤ C ^ (-(s - r) / 2) * ‖u‖ := by
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have hcoeff : ∀ k, (u : PeriodicBoxSobolev L s).coeff k ≠ 0 → ¬ 1 + freqSq L k ≤ C := by
    intro k hk hle
    have hz : (spectralCutProj L s C (u : PeriodicBoxSobolev L s)).coeff k = 0 := by
      have := congrArg (fun w : realSubmodule L s ↦ (w : PeriodicBoxSobolev L s).coeff k) hu
      simpa using this
    rw [spectralCutProj_coeff] at hz
    split_ifs at hz
    exact hk hz
  have hsq : ‖inclusionReal L hrs u‖ ^ 2 ≤ (C ^ (-(s - r) / 2) * ‖u‖) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (C ^ _) 2, ← Real.rpow_mul hC_pos.le]
    have hpow2 : -(s - r) / 2 * ((2 : ℕ) : ℝ) = -(s - r) := by norm_num
    rw [hpow2, Real.rpow_neg hC_pos.le]
    change ‖inclusion hrs u.1‖ ^ 2 ≤ (C ^ (s - r))⁻¹ * ‖u.1‖ ^ 2
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (inclusion hrs u.1))
      ((hasSum_norm_sq u.1).mul_left ((C ^ (s - r))⁻¹))
    by_cases hk0 : u.1.coeff k = 0
    · simp [hk0]
    · have hkC : C < 1 + freqSq L k := lt_of_not_ge (hcoeff k hk0)
      have hsr : C ^ (s - r) ≤ (1 + freqSq L k) ^ (s - r) :=
        Real.rpow_le_rpow hC_pos.le hkC.le (sub_nonneg.2 hrs)
      have hfk_pos : 0 < 1 + freqSq L k := hC_pos.trans hkC
      have hmul : (1 + freqSq L k) ^ r * C ^ (s - r) ≤ (1 + freqSq L k) ^ s := by
        calc
          (1 + freqSq L k) ^ r * C ^ (s - r) ≤ (1 + freqSq L k) ^ r * (1 + freqSq L k) ^ (s - r) :=
            mul_le_mul_of_nonneg_left hsr (Real.rpow_nonneg hfk_pos.le r)
          _ = (1 + freqSq L k) ^ s := by rw [← Real.rpow_add hfk_pos]; ring_nf
      have hrw : (1 + freqSq L k) ^ r ≤ (C ^ (s - r))⁻¹ * (1 + freqSq L k) ^ s := by
        rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hC_pos _)]
        exact hmul
      rw [inclusion_coeff]
      calc
        boxVol L * (1 + freqSq L k) ^ r * ‖u.1.coeff k‖ ^ 2 ≤
            boxVol L * ((C ^ (s - r))⁻¹ * (1 + freqSq L k) ^ s) * ‖u.1.coeff k‖ ^ 2 := by
          have := (boxVol_pos L).le; gcongr
        _ = (C ^ (s - r))⁻¹ * (boxVol L * (1 + freqSq L k) ^ s * ‖u.1.coeff k‖ ^ 2) := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Spectral cutoff regularity lift `realSubmodule L r →L[ℝ] realSubmodule L s`. -/
def spectralCutLiftReal (L : Fin d → ℝ) (r s C : ℝ) :
    realSubmodule L r →L[ℝ] realSubmodule L s :=
  restrictRealCLM (spectralCutLift L r s C) (spectralCutLift_conj L r s C)

@[simp] theorem coe_spectralCutLiftReal (r s C : ℝ) (u : realSubmodule L r) :
    ((spectralCutLiftReal L r s C u : realSubmodule L s) : PeriodicBoxSobolev L s) =
      spectralCutLift L r s C (u : PeriodicBoxSobolev L r) := by rfl

/-- Regularity lift bound `‖spectralCutLiftReal L r s C u‖ ≤ C ^ ((s - r) / 2) * ‖u‖`. -/
theorem norm_spectralCutLiftReal_le (hrs : r ≤ s) (hC : 1 ≤ C) (u : realSubmodule L r) :
    ‖spectralCutLiftReal L r s C u‖ ≤ C ^ ((s - r) / 2) * ‖u‖ :=
  norm_spectralCutLift_le hrs hC (u : PeriodicBoxSobolev L r)

/-- Compatibility of `spectralCutLiftReal` with `inclusionReal`. -/
theorem inclusionReal_spectralCutLiftReal (hrs : r ≤ s) (C : ℝ) (u : realSubmodule L r) :
    inclusionReal L hrs (spectralCutLiftReal L r s C u) = spectralCutProjReal L r C u := by
  apply Subtype.ext; simp [inclusion_spectralCutLift]

/-- Negative periodic Laplacian `-Δ` restricted to `realSubmodule`. -/
def negLaplacianReal (L : Fin d → ℝ) (s : ℝ) :
    realSubmodule L (s + 2) →L[ℝ] realSubmodule L s :=
  restrictRealCLM (negLaplacian L s) (negLaplacian_conj L s)

@[simp] theorem coe_negLaplacianReal (s : ℝ) (u : realSubmodule L (s + 2)) :
    ((negLaplacianReal L s u : realSubmodule L s) : PeriodicBoxSobolev L s) =
      negLaplacian L s (u : PeriodicBoxSobolev L (s + 2)) := by rfl

/-- Backward regularized heat propagator `e^{t(I - Δ)} Π_C` on `realSubmodule L s`. -/
def backwardHeatCutReal (L : Fin d → ℝ) (s t C : ℝ) :
    realSubmodule L s →L[ℝ] realSubmodule L s :=
  restrictRealCLM (backwardHeatCut L s t C) (backwardHeatCut_conj L s t C)

@[simp] theorem coe_backwardHeatCutReal (s t C : ℝ) (u : realSubmodule L s) :
    ((backwardHeatCutReal L s t C u : realSubmodule L s) : PeriodicBoxSobolev L s) =
      backwardHeatCut L s t C (u : PeriodicBoxSobolev L s) := by rfl

@[simp] theorem backwardHeatCutReal_zero (s C : ℝ) (u : realSubmodule L s) :
    backwardHeatCutReal L s 0 C u = spectralCutProjReal L s C u := by
  apply Subtype.ext; simp

/-- Forward-backward cancellation on `realSubmodule L s`. -/
theorem backwardHeatCutReal_comp_heatSemigroupReal (ht : 0 ≤ t) (C : ℝ)
    (u : realSubmodule L s) :
    backwardHeatCutReal L s t C (heatSemigroupReal L s t u) = spectralCutProjReal L s C u := by
  apply Subtype.ext; simp [backwardHeatCut_comp_heatSemigroup ht]

/-- Norm bound `‖backwardHeatCutReal L s t C u‖ ≤ exp(t * C) * ‖u‖` for `t ≥ 0`. -/
theorem norm_backwardHeatCutReal_le (ht : 0 ≤ t) (C : ℝ) (u : realSubmodule L s) :
    ‖backwardHeatCutReal L s t C u‖ ≤ Real.exp (t * C) * ‖u‖ :=
  norm_backwardHeatCut_le ht C (u : PeriodicBoxSobolev L s)

/-- Backward regularized heat lift `realSubmodule L r →L[ℝ] realSubmodule L s`. -/
def backwardHeatCutLiftReal (L : Fin d → ℝ) (r s t C : ℝ) :
    realSubmodule L r →L[ℝ] realSubmodule L s :=
  restrictRealCLM (backwardHeatCutLift L r s t C) (backwardHeatCutLift_conj L r s t C)

@[simp] theorem coe_backwardHeatCutLiftReal (r s t C : ℝ) (u : realSubmodule L r) :
    ((backwardHeatCutLiftReal L r s t C u : realSubmodule L s) : PeriodicBoxSobolev L s) =
      backwardHeatCutLift L r s t C (u : PeriodicBoxSobolev L r) := by rfl

@[simp] theorem spectralCutProjReal_backwardHeatCutLiftReal (r s t C : ℝ)
    (u : realSubmodule L r) :
    spectralCutProjReal L s C (backwardHeatCutLiftReal L r s t C u) =
      backwardHeatCutLiftReal L r s t C u := by
  apply Subtype.ext; ext k
  simp only [coe_spectralCutProjReal, coe_backwardHeatCutLiftReal, spectralCutProj_coeff,
    backwardHeatCutLift_coeff]
  split_ifs <;> rfl

/-- Compatibility of `backwardHeatCutLiftReal` with `inclusionReal`. -/
theorem inclusionReal_backwardHeatCutLiftReal (hrs : r ≤ s) (t C : ℝ) (u : realSubmodule L r) :
    inclusionReal L hrs (backwardHeatCutLiftReal L r s t C u) =
      backwardHeatCutReal L r t C u := by
  apply Subtype.ext; simp [inclusion_backwardHeatCutLift]

/-- Forward-backward cancellation across inclusions on `realSubmodule`. -/
theorem backwardHeatCutLiftReal_comp_heatSemigroupReal {q : ℝ} (hqs : q ≤ s) (ht : 0 ≤ t)
    (C : ℝ) (u : realSubmodule L s) :
    backwardHeatCutLiftReal L q s t C (heatSemigroupReal L q t (inclusionReal L hqs u)) =
      spectralCutProjReal L s C u := by
  apply Subtype.ext
  simpa using backwardHeatCutLift_comp_heatSemigroup hqs ht C (u : PeriodicBoxSobolev L s)

/-- Exponential shift identity across regularity `q` on `realSubmodule`. -/
theorem backwardHeatCutLiftReal_comp_heatSemigroupReal_sub {q : ℝ} {t₁ t₂ : ℝ} (ht₂ : 0 ≤ t₂)
    (C : ℝ) (u : realSubmodule L q) :
    backwardHeatCutLiftReal L q s t₁ C (heatSemigroupReal L q t₂ u) =
      backwardHeatCutLiftReal L q s (t₁ - t₂) C u := by
  apply Subtype.ext
  simpa using backwardHeatCutLift_comp_heatSemigroup_sub ht₂ C (u : PeriodicBoxSobolev L q)

/-- Norm bound `‖backwardHeatCutLiftReal L r s t C u‖ ≤ C^((s-r)/2) * exp(t*C) * ‖u‖`. -/
theorem norm_backwardHeatCutLiftReal_le (ht : 0 ≤ t) (hC : 1 ≤ C) (hrs : r ≤ s)
    (u : realSubmodule L r) :
    ‖backwardHeatCutLiftReal L r s t C u‖ ≤ C ^ ((s - r) / 2) * Real.exp (t * C) * ‖u‖ :=
  norm_backwardHeatCutLift_le ht hC hrs (u : PeriodicBoxSobolev L r)

/-- General operator norm bound for `backwardHeatCutLiftReal L r s t C` valid for all `t, C : ℝ`
and `r ≤ s`. -/
theorem norm_backwardHeatCutLiftReal_le_general (hrs : r ≤ s) (t C : ℝ)
    (u : realSubmodule L r) :
    ‖backwardHeatCutLiftReal L r s t C u‖ ≤
      max C 1 ^ ((s - r) / 2) * Real.exp (max t 0 * max C 0) * ‖u‖ := by
  by_cases hC : 1 ≤ C
  · have hC1 : max C 1 = C := max_eq_left hC
    have hC0 : max C 0 = C := max_eq_left (zero_le_one.trans hC)
    rw [hC1, hC0]
    rcases le_total 0 t with ht | ht
    · simpa only [max_eq_left ht] using norm_backwardHeatCutLiftReal_le ht hC hrs u
    · rw [max_eq_right ht, MulZeroClass.zero_mul, Real.exp_zero, mul_one]
      have heq : (backwardHeatCutLiftReal L r s t C u : PeriodicBoxSobolev L s) =
          spectralCutLift L r s C (heatSemigroup L r (-t) u.1) := by
        ext k
        simp only [coe_backwardHeatCutLiftReal, backwardHeatCutLift_coeff, spectralCutLift_coeff,
          heatSemigroup_coeff (neg_nonneg.2 ht)]
        split_ifs <;> simp
      change ‖(backwardHeatCutLiftReal L r s t C u : PeriodicBoxSobolev L s)‖ ≤ _
      rw [heq]
      exact (norm_spectralCutLift_le hrs hC _).trans
        (mul_le_mul_of_nonneg_left (norm_heatSemigroup_le_self (neg_nonneg.2 ht) u.1)
          (Real.rpow_nonneg (zero_le_one.trans hC) _))
  · have hClt : C < 1 := lt_of_not_ge hC
    have hz : (backwardHeatCutLiftReal L r s t C u : PeriodicBoxSobolev L s) = 0 := by
      rw [coe_backwardHeatCutLiftReal,
        backwardHeatCutLift_eq_backwardHeatCut_comp_spectralCutLift,
        spectralCutLift_eq_zero_of_lt_one hClt]
      simp
    change ‖(backwardHeatCutLiftReal L r s t C u : PeriodicBoxSobolev L s)‖ ≤ _
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)
      (norm_nonneg _)

/-- General norm bound `‖backwardHeatCutReal L s t C u‖ ≤ exp(max t 0 * max C 0) * ‖u‖` for
all `t, C : ℝ`. -/
theorem norm_backwardHeatCutReal_le_general (t C : ℝ) (u : realSubmodule L s) :
    ‖backwardHeatCutReal L s t C u‖ ≤ Real.exp (max t 0 * max C 0) * ‖u‖ := by
  have h := norm_backwardHeatCutLiftReal_le_general (L := L) (le_rfl : s ≤ s) t C u
  have heq : backwardHeatCutReal L s t C u = backwardHeatCutLiftReal L s s t C u := by
    apply Subtype.ext; ext k; simp
  rw [sub_self, zero_div, Real.rpow_zero, one_mul] at h
  rwa [heq]

/-- Strong continuity of `t ↦ backwardHeatCutLiftReal L r s t C u` on `ℝ`. -/
theorem continuous_backwardHeatCutLiftReal_apply (L : Fin d → ℝ) (r s C : ℝ)
    (u : realSubmodule L r) :
    Continuous fun t : ℝ ↦ backwardHeatCutLiftReal L r s t C u :=
  (continuous_backwardHeatCutLift_apply L r s C u.1).subtype_mk _

/-- Lifting an element `w ∈ ran(spectralCutProjReal L s C)` from `L²` (`H^r`) back to `Hˢ` obeys
`‖w‖ ≤ C ^ ((s - r) / 2) * ‖inclusionReal L hrs w‖` when `r ≤ s` and `1 ≤ C`. -/
theorem norm_le_rpow_mul_inclusionReal_of_spectralCutProjReal {hrs : r ≤ s} (hC : 1 ≤ C)
    {w : realSubmodule L s} (hw : spectralCutProjReal L s C w = w) :
    ‖w‖ ≤ C ^ ((s - r) / 2) * ‖inclusionReal L hrs w‖ := by
  have hlift : spectralCutLiftReal L r s C (inclusionReal L hrs w) = w := by
    apply Subtype.ext
    ext k
    have hk := congrArg (fun z : realSubmodule L s ↦ (z : PeriodicBoxSobolev L s).coeff k) hw
    simp only [coe_spectralCutLiftReal, coe_inclusionReal, spectralCutLift_coeff,
      inclusion_coeff, coe_spectralCutProjReal, spectralCutProj_coeff] at hk ⊢
    exact hk
  conv_lhs => rw [← hlift]
  exact norm_spectralCutLiftReal_le hrs hC (inclusionReal L hrs w)

/-- Real `L²` nonlinear composition `realCompose` valued in `realSubmodule (b - a) 0`. -/
def realComposeReal (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (F : ℝ → ℝ) (hFc : Continuous F) (u : realSubmodule (fun j ↦ b j - a j) s) :
    realSubmodule (fun j ↦ b j - a j) 0 :=
  ⟨realCompose a b hab hs F hFc u.1, realCompose_mem_realSubmodule a b hab hs F hFc u.1⟩

@[simp] theorem coe_realComposeReal (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F)
    (u : realSubmodule (fun j ↦ b j - a j) s) :
    ((realComposeReal a b hab hs F hFc u : realSubmodule (fun j ↦ b j - a j) 0) :
        PeriodicBoxSobolev (fun j ↦ b j - a j) 0) =
      realCompose a b hab hs F hFc (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) := by rfl

/-- `L²` linear-growth bound for `realComposeReal`. -/
theorem norm_realComposeReal_le (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F)
    (u : realSubmodule (fun j ↦ b j - a j) s) {M B : ℝ} (hF : ∀ t, |F t| ≤ M * |t| + B) :
    ‖realComposeReal a b hab hs F hFc u‖ ≤
      M * ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) u‖ +
        Real.sqrt (boxVol fun j ↦ b j - a j) * B :=
  norm_realCompose_le a b hab hs F hFc u.1 hF

/-- Global `L²` Lipschitz bound for `realComposeReal` when `F` is `L_F`-Lipschitz. -/
theorem norm_realComposeReal_sub_le (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F)
    (u v : realSubmodule (fun j ↦ b j - a j) s) {L_F : ℝ} (hLF : 0 ≤ L_F)
    (hF : ∀ t₁ t₂, |F t₁ - F t₂| ≤ L_F * |t₁ - t₂|) :
    ‖realComposeReal a b hab hs F hFc u - realComposeReal a b hab hs F hFc v‖ ≤
      L_F * ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u - v)‖ :=
  norm_realCompose_sub_le a b hab hs F hFc u.1 v.1 hLF hF

end RealOperators

/-! ### 2. Backward Regularized Semilinear Heat Equations -/

section BackwardHeatRegularization

variable {d : ℕ}

private lemma norm_L2_le_of_ae_bound {a b : Fin d → ℝ} {hab : ∀ j, a j < b j}
    {u v : PeriodicBoxSobolev (fun j ↦ b j - a j) 0} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ᵐ x ∂volume.restrict (boxDomain a b),
      ‖(toL2 a b hab u) x‖ ≤ M * ‖(toL2 a b hab v) x‖) : ‖u‖ ≤ M * ‖v‖ := by
  let μ := volume.restrict (boxDomain a b)
  have he : eLpNorm (toL2 a b hab u) 2 μ ≤ ENNReal.ofReal M * eLpNorm (toL2 a b hab v) 2 μ := by
    have h1 := eLpNorm_mono_ae (p := 2) (g := M • (toL2 a b hab v : (Fin d → ℝ) → ℂ))
      (Lp.aestronglyMeasurable _) <| hle.mono fun x hx ↦ by
        rwa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM]
    rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM] at h1
  rw [← norm_toL2 a b hab u, ← norm_toL2 a b hab v, Lp.norm_def, Lp.norm_def]
  refine (ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) he).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

/-- Forward mild semilinear reaction-diffusion solution on `[t₀, T]` in
`realSubmodule (fun j ↦ b j - a j) s` (`s > d / 2`): `u` is continuous on `[t₀, T]` in `Hˢ` and
obeys the `L²` (`H⁰`) Duhamel formula on every subinterval `[t₁, t₂] ⊆ [t₀, T]`. -/
def IsForwardHeatMild (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F) (t₀ T : ℝ)
    (u : ℝ → realSubmodule (fun j ↦ b j - a j) s) : Prop :=
  ContinuousOn u (Icc t₀ T) ∧
    ∀ t₁ t₂ : ℝ, t₁ ∈ Icc t₀ T → t₂ ∈ Icc t₀ T → t₁ ≤ t₂ →
      inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u t₂) =
        heatSemigroupReal (fun j ↦ b j - a j) 0 (t₂ - t₁)
          (inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u t₁)) +
        ∫ τ in t₁..t₂, heatSemigroupReal (fun j ↦ b j - a j) 0 (t₂ - τ)
          (realComposeReal a b hab hs F hFc (u τ))

theorem isForwardHeatMild_def (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F) (t₀ T : ℝ)
    (u : ℝ → realSubmodule (fun j ↦ b j - a j) s) :
    IsForwardHeatMild a b hab hs F hFc t₀ T u ↔
      ContinuousOn u (Icc t₀ T) ∧
        ∀ t₁ t₂ : ℝ, t₁ ∈ Icc t₀ T → t₂ ∈ Icc t₀ T → t₁ ≤ t₂ →
          inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u t₂) =
            heatSemigroupReal (fun j ↦ b j - a j) 0 (t₂ - t₁)
              (inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u t₁)) +
            ∫ τ in t₁..t₂, heatSemigroupReal (fun j ↦ b j - a j) 0 (t₂ - τ)
              (realComposeReal a b hab hs F hFc (u τ)) := Iff.rfl

/-- Backward spectrally regularized mild solution of `(B_ε)` on `[t₀, T]` with cutoff parameter
`C`, terminal `L²` data `gTε`, and nonlinearity `Fε`. -/
def IsBackwardHeatCutMild (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (Fε : ℝ → ℝ) (hFεc : Continuous Fε) (t₀ T C : ℝ)
    (gTε : realSubmodule (fun j ↦ b j - a j) 0)
    (uε : ℝ → realSubmodule (fun j ↦ b j - a j) s) : Prop :=
  ContinuousOn uε (Icc t₀ T) ∧
    ∀ t ∈ Icc t₀ T,
      uε t = backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 s (T - t) C gTε -
        ∫ τ in t..T, backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 s (τ - t) C
          (realComposeReal a b hab hs Fε hFεc (uε τ))

theorem isBackwardHeatCutMild_def (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (Fε : ℝ → ℝ) (hFεc : Continuous Fε) (t₀ T C : ℝ)
    (gTε : realSubmodule (fun j ↦ b j - a j) 0)
    (uε : ℝ → realSubmodule (fun j ↦ b j - a j) s) :
    IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C gTε uε ↔
      ContinuousOn uε (Icc t₀ T) ∧
        ∀ t ∈ Icc t₀ T,
          uε t = backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 s (T - t) C gTε -
            ∫ τ in t..T, backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 s (τ - t) C
              (realComposeReal a b hab hs Fε hFεc (uε τ)) := Iff.rfl

/-- Continuity of `τ ↦ realComposeReal a b hab hs F hFc (u τ)` on `[t₁, t₂]` when `F` is
continuous and `u` is continuous on `[t₁, t₂]`. -/
theorem continuousOn_realComposeReal {a b : Fin d → ℝ} {hab : ∀ j, a j < b j} {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {F : ℝ → ℝ} (hFc : Continuous F) {t₁ t₂ : ℝ}
    {u : ℝ → realSubmodule (fun j ↦ b j - a j) s} (hu : ContinuousOn u (Icc t₁ t₂)) :
    ContinuousOn (fun τ ↦ realComposeReal a b hab hs F hFc (u τ)) (Icc t₁ t₂) := by
  intro τ₀ hτ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  let R : ℝ := embeddingConst (fun j ↦ b j - a j) s * max M₀ 0 + 1
  obtain ⟨δF, hδF, hFunif⟩ := Metric.uniformContinuousOn_iff.1
    (IsCompact.uniformContinuousOn_of_continuous (isCompact_Icc (a := -R) (b := R))
      hFc.continuousOn)
    (ε / (Real.sqrt (boxVol fun j ↦ b j - a j) + 1)) (by positivity)
  let cEmb : ℝ := embeddingConst (fun j ↦ b j - a j) s + 1
  have hcEmb : 0 < cEmb := by linarith [embeddingConst_nonneg (fun j ↦ b j - a j) s]
  obtain ⟨δu, hδu, huCont⟩ := Metric.continuousWithinAt_iff.1 (hu τ₀ hτ₀)
    (min (δF / cEmb) 1) (lt_min (div_pos hδF hcEmb) one_pos)
  refine ⟨δu, hδu, fun τ hτ hdist ↦ ?_⟩
  have hdu : ‖u τ - u τ₀‖ < δF / cEmb := by
    rw [← dist_eq_norm]; exact (huCont hτ hdist).trans_le (min_le_left _ _)
  have hbd_eval (w : realSubmodule (fun j ↦ b j - a j) s) (hw : ‖w‖ ≤ M₀) (x : Fin d → ℝ) :
      realEval a b w x ∈ Icc (-R) R := by
    refine abs_le.1 ((abs_realEval_le a b hs w x).trans ?_)
    have hnn := embeddingConst_nonneg (fun j ↦ b j - a j) s
    nlinarith [le_max_left M₀ 0]
  have hL2 : ‖realComposeReal a b hab hs F hFc (u τ) -
      realComposeReal a b hab hs F hFc (u τ₀)‖ ≤
      (Real.sqrt (boxVol fun j ↦ b j - a j) *
        (ε / (Real.sqrt (boxVol fun j ↦ b j - a j) + 1))) := by
    let gconst := single (fun j ↦ b j - a j) 0 0 1
    have hbound : ∀ᵐ x ∂volume.restrict (boxDomain a b),
        ‖toL2 a b hab (realCompose a b hab hs F hFc (u τ).1 -
          realCompose a b hab hs F hFc (u τ₀).1) x‖ ≤
          (ε / (Real.sqrt (boxVol fun j ↦ b j - a j) + 1)) * ‖toL2 a b hab gconst x‖ := by
      filter_upwards [Lp.coeFn_sub (toL2 a b hab (realCompose a b hab hs F hFc (u τ).1))
          (toL2 a b hab (realCompose a b hab hs F hFc (u τ₀).1)),
        toL2_realCompose_ae_eq a b hab hs F hFc (u τ).1,
        toL2_realCompose_ae_eq a b hab hs F hFc (u τ₀).1,
        toL2_single a b hab (0 : Fin d → ℤ) (1 : ℂ)] with x hsub hu1 hu2 hg
      rw [map_sub, hsub, Pi.sub_apply, hu1, hu2, hg, boxChar_zero, mul_one, norm_one, mul_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← realEval_def a b (u τ), ← realEval_def a b (u τ₀)]
      refine (hFunif (realEval a b (u τ) x) (hbd_eval (u τ) (hM₀ τ hτ) x)
        (realEval a b (u τ₀) x) (hbd_eval (u τ₀) (hM₀ τ₀ hτ₀) x) ?_).le
      rw [Real.dist_eq]
      have hdiff_eval : |realEval a b (u τ) x - realEval a b (u τ₀) x| ≤
          embeddingConst (fun j ↦ b j - a j) s * ‖u τ - u τ₀‖ := by
        simpa only [realEval_def, Submodule.coe_sub, eval_sub a b hs, Complex.sub_re] using
          abs_realEval_le a b hs (u τ - u τ₀) x
      calc
        |realEval a b (u τ) x - realEval a b (u τ₀) x|
          ≤ embeddingConst (fun j ↦ b j - a j) s * ‖u τ - u τ₀‖ := hdiff_eval
        _ ≤ cEmb * ‖u τ - u τ₀‖ := by gcongr; exact le_add_of_nonneg_right zero_le_one
        _ < cEmb * (δF / cEmb) := by gcongr
        _ = δF := mul_div_cancel₀ _ hcEmb.ne'
    have hnorm := norm_L2_le_of_ae_bound (hab := hab) (by positivity) hbound
    have hgn : ‖gconst‖ = Real.sqrt (boxVol fun j ↦ b j - a j) := by
      simp [gconst, normWeight_def, sobolevWeight_def]
    have hval : ((realComposeReal a b hab hs F hFc (u τ) -
        realComposeReal a b hab hs F hFc (u τ₀) :
          realSubmodule (fun j ↦ b j - a j) 0) :
        PeriodicBoxSobolev (fun j ↦ b j - a j) 0) =
        realCompose a b hab hs F hFc (u τ).1 - realCompose a b hab hs F hFc (u τ₀).1 := by
      rw [Submodule.coe_sub, coe_realComposeReal, coe_realComposeReal]
    rw [hgn] at hnorm
    calc
      ‖realComposeReal a b hab hs F hFc (u τ) -
          realComposeReal a b hab hs F hFc (u τ₀)‖
        = ‖realCompose a b hab hs F hFc (u τ).1 -
            realCompose a b hab hs F hFc (u τ₀).1‖ :=
          (Submodule.norm_coe _).symm.trans (congrArg norm hval)
      _ ≤ (ε / (Real.sqrt (boxVol fun j ↦ b j - a j) + 1)) *
            Real.sqrt (boxVol fun j ↦ b j - a j) := hnorm
      _ = _ := _root_.mul_comm _ _
  rw [dist_eq_norm]
  refine hL2.trans_lt ?_
  have hsq : Real.sqrt (boxVol fun j ↦ b j - a j) < Real.sqrt (boxVol fun j ↦ b j - a j) + 1 :=
    lt_add_one _
  calc
    Real.sqrt (boxVol fun j ↦ b j - a j) * (ε / (Real.sqrt (boxVol fun j ↦ b j - a j) + 1))
      < (Real.sqrt (boxVol fun j ↦ b j - a j) + 1) *
          (ε / (Real.sqrt (boxVol fun j ↦ b j - a j) + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Interval integrability of the regularized backward heat Duhamel integrand on `[t, T]`. -/
theorem intervalIntegrable_backwardHeatCutLiftReal_realCompose {a b : Fin d → ℝ}
    {hab : ∀ j, a j < b j} {s : ℝ} (hs : (d : ℝ) / 2 < s) {F : ℝ → ℝ} (hFc : Continuous F)
    {t₀ T C t : ℝ} (ht : t ∈ Icc t₀ T) {u : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : ContinuousOn u (Icc t₀ T)) :
    IntervalIntegrable (fun τ ↦ backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 s (τ - t) C
      (realComposeReal a b hab hs F hFc (u τ))) volume t T := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  let M : ℝ := max C 1 ^ ((s - 0) / 2) * Real.exp (max (T - t) 0 * max C 0)
  have hS_joint : ContinuousOn
      (fun p : ℝ × realSubmodule L 0 ↦ backwardHeatCutLiftReal L 0 s p.1 C p.2)
      (Icc 0 (T - t) ×ˢ univ) := by
    refine continuousOn_uncurry_of_stronglyContinuous_bdd (K_S := M)
      (fun y ↦ (continuous_backwardHeatCutLiftReal_apply L 0 s C y).continuousOn)
      fun τ hτ y ↦ ?_
    refine (norm_backwardHeatCutLiftReal_le_general hs0 τ C y).trans ?_
    dsimp only [M]
    gcongr
    exact hτ.2
  refine (hS_joint.comp ((continuousOn_id.sub continuousOn_const).prodMk
    ((continuousOn_realComposeReal hs hFc hu).mono ?_)) ?_).intervalIntegrable
  · rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1
  · intro τ hτ
    rw [uIcc_of_le ht.2] at hτ
    exact ⟨⟨sub_nonneg.2 hτ.1, sub_le_sub_right hτ.2 t⟩, mem_univ _⟩

/-- Interval integrability of the forward heat Duhamel integrand on `[t₁, t₂] ⊆ [t₀, T]`. -/
theorem intervalIntegrable_heatSemigroupReal_realCompose {a b : Fin d → ℝ}
    {hab : ∀ j, a j < b j} {s : ℝ} (hs : (d : ℝ) / 2 < s) {F : ℝ → ℝ} (hFc : Continuous F)
    {t₀ T t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) (ht₂ : t₂ ∈ Icc t₀ T) (ht₁₂ : t₁ ≤ t₂)
    {u : ℝ → realSubmodule (fun j ↦ b j - a j) s} (hu : ContinuousOn u (Icc t₀ T)) :
    IntervalIntegrable (fun τ ↦ heatSemigroupReal (fun j ↦ b j - a j) 0 (t₂ - τ)
      (realComposeReal a b hab hs F hFc (u τ))) volume t₁ t₂ := by
  let L := fun j ↦ b j - a j
  have hS_joint : ContinuousOn
      (fun p : ℝ × realSubmodule L 0 ↦ heatSemigroupReal L 0 p.1 p.2)
      (Icc 0 (t₂ - t₁) ×ˢ univ) := by
    refine continuousOn_uncurry_of_stronglyContinuous_bdd (K_S := 1)
      (fun y ↦ (continuous_heatSemigroupReal_apply L 0 y).continuousOn) fun τ hτ y ↦ ?_
    simpa only [one_mul] using norm_heatSemigroupReal_le_self hτ.1 y
  refine (hS_joint.comp ((continuousOn_const.sub continuousOn_id).prodMk
    ((continuousOn_realComposeReal hs hFc hu).mono ?_)) ?_).intervalIntegrable
  · rw [uIcc_of_le ht₁₂]; exact Icc_subset_Icc ht₁.1 ht₂.2
  · intro τ hτ
    rw [uIcc_of_le ht₁₂] at hτ
    exact ⟨⟨sub_nonneg.2 hτ.2, sub_le_sub_left hτ.1 t₂⟩, mem_univ _⟩

/-- Every forward mild solution `u` satisfies the exact Duhamel representation for its spectral
cutoff `spectralCutProjReal _ s C (u t)`. -/
theorem backwardHeatCutLiftReal_of_isForwardHeatMild {a b : Fin d → ℝ} {hab : ∀ j, a j < b j}
    {s : ℝ} {hs : (d : ℝ) / 2 < s} {F : ℝ → ℝ} {hFc : Continuous F} {t₀ T : ℝ}
    {u : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc t₀ T u) (C : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    spectralCutProjReal (fun j ↦ b j - a j) s C (u t) =
      backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 s (T - t) C
        (inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T)) -
        ∫ τ in t..T, backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 s (τ - t) C
          (realComposeReal a b hab hs F hFc (u τ)) := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  have hTmem : T ∈ Icc t₀ T := ⟨ht.1.trans ht.2, le_rfl⟩
  have hduh := hu.2 t T ht hTmem ht.2
  let Φ : realSubmodule L 0 →L[ℝ] realSubmodule L s :=
    backwardHeatCutLiftReal L 0 s (T - t) C
  have hint := intervalIntegrable_heatSemigroupReal_realCompose (hab := hab) hs hFc ht hTmem
    ht.2 hu.1
  have hmap := congrArg Φ hduh
  rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm Φ hint] at hmap
  have hleft : Φ (heatSemigroupReal L 0 (T - t) (inclusionReal L hs0 (u t))) =
      spectralCutProjReal L s C (u t) :=
    backwardHeatCutLiftReal_comp_heatSemigroupReal hs0 (sub_nonneg.2 ht.2) C (u t)
  have hint_eq : (∫ τ in t..T,
      Φ (heatSemigroupReal L 0 (T - τ) (realComposeReal a b hab hs F hFc (u τ)))) =
      ∫ τ in t..T, backwardHeatCutLiftReal L 0 s (τ - t) C
        (realComposeReal a b hab hs F hFc (u τ)) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.2] at hτ
    have hshift := backwardHeatCutLiftReal_comp_heatSemigroupReal_sub (L := L) (s := s)
      (t₁ := T - t) (sub_nonneg.2 hτ.2) C (realComposeReal a b hab hs F hFc (u τ))
    simpa only [show (T - t) - (T - τ) = τ - t by ring] using hshift
  rw [hleft, hint_eq] at hmap
  exact eq_sub_of_add_eq hmap.symm

/-- **Global well-posedness of the regularized backward semilinear heat problem `(B_ε)`** on
`[t₀, T]` in `realSubmodule (b - a) s` for any globally Lipschitz nonlinearity `Fε` and `C : ℝ`. -/
theorem exists_unique_backwardHeatCut_mild {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (Fε : ℝ → ℝ) (hFεc : Continuous Fε) {L_F : ℝ} (hLF : 0 ≤ L_F)
    (hFε_lip : ∀ ξ₁ ξ₂, |Fε ξ₁ - Fε ξ₂| ≤ L_F * |ξ₁ - ξ₂|) {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (C : ℝ) (gTε : realSubmodule (fun j ↦ b j - a j) 0) :
    ∃ uε : ℝ → realSubmodule (fun j ↦ b j - a j) s,
      IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C gTε uε ∧
      ∀ w : ℝ → realSubmodule (fun j ↦ b j - a j) s,
        IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C gTε w →
        ∀ t ∈ Icc t₀ T, w t = uε t := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  let K_S : ℝ := max C 1 ^ ((s - 0) / 2) * Real.exp (max (T - t₀) 0 * max C 0)
  have hKS : 0 ≤ K_S := by positivity
  let S (τ : ℝ) : realSubmodule L 0 →L[ℝ] realSubmodule L s :=
    backwardHeatCutLiftReal L 0 s τ C
  have hS_cont : ∀ y, ContinuousOn (fun τ ↦ S τ y) (Icc 0 (T - t₀)) := fun y ↦
    (continuous_backwardHeatCutLiftReal_apply L 0 s C y).continuousOn
  have hS_norm : ∀ τ ∈ Icc 0 (T - t₀), ∀ y, ‖S τ y‖ ≤ K_S * ‖y‖ := fun τ hτ y ↦
    (norm_backwardHeatCutLiftReal_le_general hs0 τ C y).trans (by
      dsimp only [K_S]; gcongr; exact hτ.2)
  let B (_ : ℝ) (w : realSubmodule L s) : realSubmodule L 0 :=
    realComposeReal a b hab hs Fε hFεc w
  have hB_cont : ∀ w, ContinuousOn (fun _ : ℝ ↦ B 0 w) (Icc t₀ T) := fun _ ↦
    continuousOn_const
  have hB_lip : ∀ τ ∈ Icc t₀ T, ∀ w₁ w₂, ‖B τ w₁ - B τ w₂‖ ≤ L_F * ‖w₁ - w₂‖ :=
    fun _ _ w₁ w₂ ↦ (norm_realComposeReal_sub_le a b hab hs Fε hFεc w₁ w₂ hLF hFε_lip).trans
      (mul_le_mul_of_nonneg_left (norm_inclusionReal_le hs0 _) hLF)
  let f (t : ℝ) : realSubmodule L s := backwardHeatCutLiftReal L 0 s (T - t) C gTε
  have hf : ContinuousOn f (Icc t₀ T) :=
    ((continuous_backwardHeatCutLiftReal_apply L 0 s C gTε).comp
      (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨uε, huε_cont, huε_eq, huε_uniq⟩ := exists_unique_backward_volterra ht₀T hKS hLF
    hS_cont hS_norm hB_cont hB_lip hf
  exact ⟨uε, ⟨huε_cont, huε_eq⟩, fun w hw t ht ↦ huε_uniq w hw.1 hw.2 t ht⟩

/-- Every solution of `IsBackwardHeatCutMild` lies pointwise in `ran(spectralCutProjReal L s C)`. -/
theorem spectralCutProjReal_eq_self_of_isBackwardHeatCutMild {a b : Fin d → ℝ}
    {hab : ∀ j, a j < b j} {s : ℝ} {hs : (d : ℝ) / 2 < s} {Fε : ℝ → ℝ}
    {hFεc : Continuous Fε} {t₀ T C : ℝ} {gTε : realSubmodule (fun j ↦ b j - a j) 0}
    {uε : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (huε : IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C gTε uε)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    spectralCutProjReal (fun j ↦ b j - a j) s C (uε t) = uε t := by
  let L := fun j ↦ b j - a j
  let Φ := spectralCutProjReal L s C
  have hint := intervalIntegrable_backwardHeatCutLiftReal_realCompose (hab := hab) (C := C) hs
    hFεc ht huε.1
  conv_lhs => rw [huε.2 t ht]
  rw [map_sub, spectralCutProjReal_backwardHeatCutLiftReal,
    ← ContinuousLinearMap.intervalIntegral_comp_comm Φ hint]
  have hint_eq : (∫ τ in t..T, Φ (backwardHeatCutLiftReal L 0 s (τ - t) C
      (realComposeReal a b hab hs Fε hFεc (uε τ)))) =
      ∫ τ in t..T, backwardHeatCutLiftReal L 0 s (τ - t) C
        (realComposeReal a b hab hs Fε hFεc (uε τ)) :=
    intervalIntegral.integral_congr fun τ _ ↦ spectralCutProjReal_backwardHeatCutLiftReal _ _ _ _ _
  rw [hint_eq, ← huε.2 t ht]

/-- **Conditional `L²` backward stability estimate** comparing the spectral cutoff of a forward
mild solution `u` with the regularized backward solution `uε`, with single-exponential amplification
`exp((T - t) * max C 0)` and exact exponential cancellation in `hsrc`. -/
theorem norm_spectralCutProjReal_sub_backwardHeatCut_le_L2 {a b : Fin d → ℝ}
    {hab : ∀ j, a j < b j} {s : ℝ} {hs : (d : ℝ) / 2 < s} {F Fε : ℝ → ℝ}
    {hFc : Continuous F} {hFεc : Continuous Fε} {t₀ T C : ℝ}
    {gTε : realSubmodule (fun j ↦ b j - a j) 0}
    {u uε : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc t₀ T u)
    (huε : IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C gTε uε)
    {L_F δ η : ℝ} (hLF : 0 ≤ L_F) (hFε_lip : ∀ ξ₁ ξ₂, |Fε ξ₁ - Fε ξ₂| ≤ L_F * |ξ₁ - ξ₂|)
    (hT_bd : ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T) - gTε‖ ≤ δ)
    (hsrc : ∀ τ ∈ Icc t₀ T,
      Real.exp (τ * max C 0) *
        (‖realComposeReal a b hab hs F hFc (u τ) - realComposeReal a b hab hs Fε hFεc (u τ)‖ +
          L_F * ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs)
            (u τ - spectralCutProjReal (fun j ↦ b j - a j) s C (u τ))‖) ≤ η)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs)
        (spectralCutProjReal (fun j ↦ b j - a j) s C (u t) - uε t)‖ ≤
      (Real.exp ((T - t) * max C 0) * δ + (T - t₀) * η * Real.exp (-t * max C 0)) *
        Real.exp (L_F * (T - t)) := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  have ht₀T : t₀ ≤ T := ht.1.trans ht.2
  have hη : 0 ≤ η := (mul_nonneg (Real.exp_pos _).le (add_nonneg (norm_nonneg _)
    (mul_nonneg hLF (norm_nonneg _)))).trans (hsrc t₀ ⟨le_rfl, ht₀T⟩)
  let ι := inclusionReal L hs0
  let φ : ℝ → ℝ := fun r ↦
    Real.exp (r * max C 0) * ‖ι (spectralCutProjReal L s C (u r) - uε r)‖
  have hφ_cont : ContinuousOn φ (Icc t₀ T) :=
    ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (r * max C 0)).continuousOn).mul
      (ι.continuous.comp_continuousOn
        (((spectralCutProjReal L s C).continuous.comp_continuousOn hu.1).sub huε.1)).norm
  have hineq : ∀ r ∈ Icc t₀ T,
      φ r ≤ (Real.exp (T * max C 0) * δ + (T - t₀) * η) + L_F * ∫ τ in r..T, φ τ := by
    intro r hr
    have hi1 := intervalIntegrable_backwardHeatCutLiftReal_realCompose (hab := hab) (C := C) hs hFc
      hr hu.1
    have hi2 := intervalIntegrable_backwardHeatCutLiftReal_realCompose (hab := hab) (C := C) hs hFεc
      hr huε.1
    have hi1' : IntervalIntegrable (fun τ ↦ backwardHeatCutReal L 0 (τ - r) C
        (realComposeReal a b hab hs F hFc (u τ))) volume r T := by
      have heq1 : (fun τ ↦ ι (backwardHeatCutLiftReal L 0 s (τ - r) C
          (realComposeReal a b hab hs F hFc (u τ)))) =
          fun τ ↦ backwardHeatCutReal L 0 (τ - r) C
            (realComposeReal a b hab hs F hFc (u τ)) :=
        funext fun τ ↦ inclusionReal_backwardHeatCutLiftReal hs0 _ _ _
      exact ⟨heq1 ▸ ι.integrable_comp hi1.1, heq1 ▸ ι.integrable_comp hi1.2⟩
    have hi2' : IntervalIntegrable (fun τ ↦ backwardHeatCutReal L 0 (τ - r) C
        (realComposeReal a b hab hs Fε hFεc (uε τ))) volume r T := by
      have heq2 : (fun τ ↦ ι (backwardHeatCutLiftReal L 0 s (τ - r) C
          (realComposeReal a b hab hs Fε hFεc (uε τ)))) =
          fun τ ↦ backwardHeatCutReal L 0 (τ - r) C
            (realComposeReal a b hab hs Fε hFεc (uε τ)) :=
        funext fun τ ↦ inclusionReal_backwardHeatCutLiftReal hs0 _ _ _
      exact ⟨heq2 ▸ ι.integrable_comp hi2.1, heq2 ▸ ι.integrable_comp hi2.2⟩
    have hsub_u := backwardHeatCutLiftReal_of_isForwardHeatMild hu C hr
    have hsub_uε := huε.2 r hr
    have hdiff : ι (spectralCutProjReal L s C (u r) - uε r) =
        backwardHeatCutReal L 0 (T - r) C (ι (u T) - gTε) -
          ∫ τ in r..T, backwardHeatCutReal L 0 (τ - r) C
            (realComposeReal a b hab hs F hFc (u τ) -
              realComposeReal a b hab hs Fε hFεc (uε τ)) := by
      rw [map_sub, hsub_u, hsub_uε, map_sub, map_sub,
        ← ContinuousLinearMap.intervalIntegral_comp_comm ι hi1,
        ← ContinuousLinearMap.intervalIntegral_comp_comm ι hi2,
        inclusionReal_backwardHeatCutLiftReal, inclusionReal_backwardHeatCutLiftReal]
      have hcongr1 : (∫ τ in r..T, ι (backwardHeatCutLiftReal L 0 s (τ - r) C
          (realComposeReal a b hab hs F hFc (u τ)))) =
          ∫ τ in r..T, backwardHeatCutReal L 0 (τ - r) C
            (realComposeReal a b hab hs F hFc (u τ)) :=
        intervalIntegral.integral_congr fun τ _ ↦ inclusionReal_backwardHeatCutLiftReal _ _ _ _
      have hcongr2 : (∫ τ in r..T, ι (backwardHeatCutLiftReal L 0 s (τ - r) C
          (realComposeReal a b hab hs Fε hFεc (uε τ)))) =
          ∫ τ in r..T, backwardHeatCutReal L 0 (τ - r) C
            (realComposeReal a b hab hs Fε hFεc (uε τ)) :=
        intervalIntegral.integral_congr fun τ _ ↦ inclusionReal_backwardHeatCutLiftReal _ _ _ _
      rw [hcongr1, hcongr2, sub_sub_sub_comm, ← map_sub, ← intervalIntegral.integral_sub hi1' hi2']
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_; rw [← map_sub]
    have h1 : Real.exp (r * max C 0) * ‖backwardHeatCutReal L 0 (T - r) C (ι (u T) - gTε)‖ ≤
        Real.exp (T * max C 0) * δ := by
      have hb := norm_backwardHeatCutReal_le_general (T - r) C (ι (u T) - gTε)
      rw [max_eq_left (sub_nonneg.2 hr.2)] at hb
      calc
        Real.exp (r * max C 0) * ‖backwardHeatCutReal L 0 (T - r) C (ι (u T) - gTε)‖
          ≤ Real.exp (r * max C 0) * (Real.exp ((T - r) * max C 0) * δ) :=
            mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hT_bd
              (Real.exp_pos _).le)) (Real.exp_pos _).le
        _ = (Real.exp (r * max C 0) * Real.exp ((T - r) * max C 0)) * δ := by ring
        _ = Real.exp (T * max C 0) * δ := by
            rw [← Real.exp_add]; congr 2; ring
    have hint_norm : Real.exp (r * max C 0) *
        ‖∫ τ in r..T, backwardHeatCutReal L 0 (τ - r) C
          (realComposeReal a b hab hs F hFc (u τ) -
            realComposeReal a b hab hs Fε hFεc (uε τ))‖ ≤
        (T - t₀) * η + L_F * ∫ τ in r..T, φ τ := by
      have hi12 : IntervalIntegrable (fun τ ↦ backwardHeatCutReal L 0 (τ - r) C
          (realComposeReal a b hab hs F hFc (u τ) -
            realComposeReal a b hab hs Fε hFεc (uε τ))) volume r T := by
        simpa only [map_sub] using hi1'.sub hi2'
      have hsub_I : uIcc r T ⊆ Icc t₀ T := by
        rw [uIcc_of_le hr.2]; exact Icc_subset_Icc_left hr.1
      have hi_rhs : IntervalIntegrable (fun τ ↦ η + L_F * φ τ) volume r T :=
        intervalIntegrable_const.add ((hφ_cont.mono hsub_I).const_mul L_F).intervalIntegrable
      have hle_int : Real.exp (r * max C 0) *
          ‖∫ τ in r..T, backwardHeatCutReal L 0 (τ - r) C
            (realComposeReal a b hab hs F hFc (u τ) -
              realComposeReal a b hab hs Fε hFεc (uε τ))‖ ≤
          ∫ τ in r..T, Real.exp (r * max C 0) *
            ‖backwardHeatCutReal L 0 (τ - r) C
              (realComposeReal a b hab hs F hFc (u τ) -
                realComposeReal a b hab hs Fε hFεc (uε τ))‖ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm hr.2) (Real.exp_pos _).le
      refine hle_int.trans ((intervalIntegral.integral_mono_on hr.2
        (hi12.norm.const_mul _) hi_rhs fun τ hτ ↦ ?_).trans ?_)
      · have hτT : τ ∈ Icc t₀ T := ⟨hr.1.trans hτ.1, hτ.2⟩
        have hb := norm_backwardHeatCutReal_le_general (τ - r) C
          (realComposeReal a b hab hs F hFc (u τ) -
            realComposeReal a b hab hs Fε hFεc (uε τ))
        rw [max_eq_left (sub_nonneg.2 hτ.1)] at hb
        have hF_bd : ‖realComposeReal a b hab hs F hFc (u τ) -
            realComposeReal a b hab hs Fε hFεc (uε τ)‖ ≤
            ‖realComposeReal a b hab hs F hFc (u τ) -
                realComposeReal a b hab hs Fε hFεc (u τ)‖ +
              L_F * ‖ι (u τ - spectralCutProjReal L s C (u τ))‖ +
              L_F * ‖ι (spectralCutProjReal L s C (u τ) - uε τ)‖ := by
          have htri := norm_sub_le_norm_sub_add_norm_sub
            (realComposeReal a b hab hs F hFc (u τ))
            (realComposeReal a b hab hs Fε hFεc (u τ))
            (realComposeReal a b hab hs Fε hFεc (uε τ))
          have hlip := norm_realComposeReal_sub_le a b hab hs Fε hFεc (u τ) (uε τ) hLF hFε_lip
          have hsplit : ‖ι (u τ - uε τ)‖ ≤
              ‖ι (u τ - spectralCutProjReal L s C (u τ))‖ +
              ‖ι (spectralCutProjReal L s C (u τ) - uε τ)‖ := by
            rw [show u τ - uε τ = (u τ - spectralCutProjReal L s C (u τ)) +
              (spectralCutProjReal L s C (u τ) - uε τ) by abel, map_add]
            exact norm_add_le _ _
          nlinarith
        calc
          Real.exp (r * max C 0) * ‖backwardHeatCutReal L 0 (τ - r) C _‖
            ≤ Real.exp (r * max C 0) * (Real.exp ((τ - r) * max C 0) *
                ‖realComposeReal a b hab hs F hFc (u τ) -
                  realComposeReal a b hab hs Fε hFεc (uε τ)‖) :=
              mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
          _ = Real.exp (τ * max C 0) *
                ‖realComposeReal a b hab hs F hFc (u τ) -
                  realComposeReal a b hab hs Fε hFεc (uε τ)‖ := by
              rw [← _root_.mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp (τ * max C 0) *
                (‖realComposeReal a b hab hs F hFc (u τ) -
                    realComposeReal a b hab hs Fε hFεc (u τ)‖ +
                  L_F * ‖ι (u τ - spectralCutProjReal L s C (u τ))‖ +
                  L_F * ‖ι (spectralCutProjReal L s C (u τ) - uε τ)‖) :=
              mul_le_mul_of_nonneg_left hF_bd (Real.exp_pos _).le
          _ = Real.exp (τ * max C 0) *
                (‖realComposeReal a b hab hs F hFc (u τ) -
                    realComposeReal a b hab hs Fε hFεc (u τ)‖ +
                  L_F * ‖ι (u τ - spectralCutProjReal L s C (u τ))‖) +
                L_F * φ τ := by dsimp only [φ]; ring
          _ ≤ η + L_F * φ τ := add_le_add (hsrc τ hτT) le_rfl
      · rw [intervalIntegral.integral_add intervalIntegrable_const
          ((hφ_cont.mono hsub_I).const_mul L_F).intervalIntegrable,
          intervalIntegral.integral_const, smul_eq_mul,
          intervalIntegral.integral_const_mul]
        gcongr
        linarith [hr.1]
    dsimp only [φ]
    rw [hdiff]
    calc
      Real.exp (r * max C 0) * ‖_ - _‖
        ≤ Real.exp (r * max C 0) * (‖backwardHeatCutReal L 0 (T - r) C (ι (u T) - gTε)‖ +
            ‖∫ τ in r..T, backwardHeatCutReal L 0 (τ - r) C
              (realComposeReal a b hab hs F hFc (u τ) -
                realComposeReal a b hab hs Fε hFεc (uε τ))‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
      _ = Real.exp (r * max C 0) * ‖backwardHeatCutReal L 0 (T - r) C (ι (u T) - gTε)‖ +
            Real.exp (r * max C 0) * ‖∫ τ in r..T, backwardHeatCutReal L 0 (τ - r) C _‖ := by ring
      _ ≤ _ := add_le_add h1 hint_norm
      _ = _ := by ring
  have hgron := norm_le_exp_of_backward_volterra_ineq hLF hφ_cont hineq ht
  have hdiv := mul_le_mul_of_nonneg_left hgron (Real.exp_pos (-t * max C 0)).le
  rw [← _root_.mul_assoc, ← Real.exp_add, show -t * max C 0 + t * max C 0 = 0 by ring,
    Real.exp_zero, one_mul] at hdiv
  refine hdiv.trans_eq ?_
  have hexp_split : Real.exp (-t * max C 0) * Real.exp (T * max C 0) =
      Real.exp ((T - t) * max C 0) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-t * max C 0) *
        ((Real.exp (T * max C 0) * δ + (T - t₀) * η) * Real.exp (L_F * (T - t))) =
        ((Real.exp (-t * max C 0) * Real.exp (T * max C 0)) * δ +
          (T - t₀) * η * Real.exp (-t * max C 0)) * Real.exp (L_F * (T - t)) := by ring
    _ = _ := by rw [hexp_split]

/-- **Conditional `Hˢ` backward stability estimate** comparing `spectralCutProjReal _ s C (u t)`
with `uε t` for `1 ≤ C`. -/
theorem norm_backwardHeatCut_sub_le {a b : Fin d → ℝ} {hab : ∀ j, a j < b j} {s : ℝ}
    {hs : (d : ℝ) / 2 < s} {F Fε : ℝ → ℝ} {hFc : Continuous F} {hFεc : Continuous Fε}
    {t₀ T C : ℝ} (hC : 1 ≤ C) {gTε : realSubmodule (fun j ↦ b j - a j) 0}
    {u uε : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc t₀ T u)
    (huε : IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C gTε uε)
    {L_F δ η : ℝ} (hLF : 0 ≤ L_F) (hFε_lip : ∀ ξ₁ ξ₂, |Fε ξ₁ - Fε ξ₂| ≤ L_F * |ξ₁ - ξ₂|)
    (hT_bd : ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T) - gTε‖ ≤ δ)
    (hsrc : ∀ τ ∈ Icc t₀ T,
      Real.exp (τ * C) *
        (‖realComposeReal a b hab hs F hFc (u τ) - realComposeReal a b hab hs Fε hFεc (u τ)‖ +
          L_F * ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs)
            (u τ - spectralCutProjReal (fun j ↦ b j - a j) s C (u τ))‖) ≤ η)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ‖spectralCutProjReal (fun j ↦ b j - a j) s C (u t) - uε t‖ ≤
      C ^ (s / 2) *
        ((Real.exp ((T - t) * C) * δ + (T - t₀) * η * Real.exp (-t * C)) *
          Real.exp (L_F * (T - t))) := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  have hC0 : max C 0 = C := max_eq_left (zero_le_one.trans hC)
  have hproj : spectralCutProjReal L s C (spectralCutProjReal L s C (u t) - uε t) =
      spectralCutProjReal L s C (u t) - uε t := by
    rw [map_sub, spectralCutProjReal_idem,
      spectralCutProjReal_eq_self_of_isBackwardHeatCutMild huε ht]
  have hlift := norm_le_rpow_mul_inclusionReal_of_spectralCutProjReal (hrs := hs0) hC hproj
  rw [sub_zero] at hlift
  refine hlift.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (zero_le_one.trans hC) _))
  simpa only [hC0] using
    norm_spectralCutProjReal_sub_backwardHeatCut_le_L2 hu huε hLF hFε_lip hT_bd
      (by simpa only [hC0] using hsrc) ht

/-- **Quantitative Gevrey spectral convergence theorem**: if `u` is a forward mild solution
on `[t₀, T]` (`0 ≤ t₀`) satisfying `MemGevrey L s τ 1 (u τ)` with uniform Gevrey bound `M_G`,
and `uε` solves `(B_ε)` with cutoff `C ≥ 1`, then for all `t ∈ [t₀, T]`, `‖u t - uε t‖` obeys an
explicit single-exponential error bound with zero `C^{s/2}` loss on the Gevrey tail. -/
theorem norm_sub_backwardHeatCut_le {a b : Fin d → ℝ} {hab : ∀ j, a j < b j} {s : ℝ}
    {hs : (d : ℝ) / 2 < s} {F Fε : ℝ → ℝ} {hFc : Continuous F} {hFεc : Continuous Fε}
    {t₀ T C : ℝ} (ht₀ : 0 ≤ t₀) (hC : 1 ≤ C)
    {gTε : realSubmodule (fun j ↦ b j - a j) 0}
    {u uε : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc t₀ T u)
    (huε : IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C gTε uε)
    {L_F δ η₀ M_G : ℝ} (hLF : 0 ≤ L_F) (hη₀ : 0 ≤ η₀)
    (hFε_lip : ∀ ξ₁ ξ₂, |Fε ξ₁ - Fε ξ₂| ≤ L_F * |ξ₁ - ξ₂|)
    (hT_bd : ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T) - gTε‖ ≤ δ)
    (hF_diff : ∀ τ ∈ Icc t₀ T,
      ‖realComposeReal a b hab hs F hFc (u τ) - realComposeReal a b hab hs Fε hFεc (u τ)‖ ≤ η₀)
    (hu_gev : ∀ τ ∈ Icc t₀ T,
      MemGevrey (fun j ↦ b j - a j) s τ 1 (u τ).1 ∧
        gevreyNorm (fun j ↦ b j - a j) s τ 1 (u τ).1 ≤ M_G)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ‖u t - uε t‖ ≤
      Real.exp (-t * C) * M_G +
        (C ^ (s / 2) * Real.exp ((T - t) * C) * δ +
          (T - t₀) * (C ^ (s / 2) * Real.exp (T * C) * η₀ + L_F * M_G) * Real.exp (-t * C)) *
          Real.exp (L_F * (T - t)) := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let η : ℝ := Real.exp (T * C) * η₀ + C ^ (-s / 2) * L_F * M_G
  have hsrc : ∀ τ ∈ Icc t₀ T,
      Real.exp (τ * C) *
        (‖realComposeReal a b hab hs F hFc (u τ) - realComposeReal a b hab hs Fε hFεc (u τ)‖ +
          L_F * ‖inclusionReal L hs0 (u τ - spectralCutProjReal L s C (u τ))‖) ≤ η := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := ht₀.trans hτ.1
    have hker : spectralCutProjReal L s C (u τ - spectralCutProjReal L s C (u τ)) = 0 := by
      rw [map_sub, spectralCutProjReal_idem, sub_self]
    have htail_L2 : ‖inclusionReal L hs0 (u τ - spectralCutProjReal L s C (u τ))‖ ≤
        C ^ (-s / 2) * (Real.exp (-τ * C) * M_G) := by
      have h1 := norm_inclusionReal_le_of_spectralCutProjReal_eq_zero (hrs := hs0) hC hker
      rw [sub_zero] at h1
      have h2 := norm_sub_spectralCutProjReal_le_of_memGevrey (hu_gev τ hτ).1 hτ0 one_pos hC
      rw [Real.rpow_one] at h2
      have h2' := h2.trans (mul_le_mul_of_nonneg_left (hu_gev τ hτ).2 (Real.exp_pos _).le)
      exact h1.trans (mul_le_mul_of_nonneg_left h2' (Real.rpow_nonneg hCpos.le _))
    have hexp1 : Real.exp (τ * C) * Real.exp (-τ * C) = 1 := by
      rw [← Real.exp_add, show τ * C + -τ * C = 0 by ring, Real.exp_zero]
    have hexp2 : Real.exp (τ * C) ≤ Real.exp (T * C) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hτ.2 hCpos.le)
    calc
      Real.exp (τ * C) *
          (‖realComposeReal a b hab hs F hFc (u τ) - realComposeReal a b hab hs Fε hFεc (u τ)‖ +
            L_F * ‖inclusionReal L hs0 (u τ - spectralCutProjReal L s C (u τ))‖)
        ≤ Real.exp (τ * C) * (η₀ + L_F * (C ^ (-s / 2) * (Real.exp (-τ * C) * M_G))) := by
            gcongr; exact hF_diff τ hτ
      _ = Real.exp (τ * C) * η₀ +
            (C ^ (-s / 2) * L_F * M_G) * (Real.exp (τ * C) * Real.exp (-τ * C)) := by ring
      _ ≤ Real.exp (T * C) * η₀ + (C ^ (-s / 2) * L_F * M_G) * 1 := by
            rw [hexp1]; gcongr
      _ = η := by simp only [η, mul_one]
  have hbd_proj := norm_backwardHeatCut_sub_le hC hu huε hLF hFε_lip hT_bd hsrc ht
  have htail : ‖u t - spectralCutProjReal L s C (u t)‖ ≤ Real.exp (-t * C) * M_G := by
    have h1 := norm_sub_spectralCutProjReal_le_of_memGevrey (hu_gev t ht).1 (ht₀.trans ht.1)
      one_pos hC
    rw [Real.rpow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hu_gev t ht).2 (Real.exp_pos _).le)
  have hCpow : C ^ (s / 2) * C ^ (-s / 2) = 1 := by
    rw [← Real.rpow_add hCpos, show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
  have hrhs : C ^ (s / 2) *
      ((Real.exp ((T - t) * C) * δ + (T - t₀) * η * Real.exp (-t * C)) *
        Real.exp (L_F * (T - t))) =
      (C ^ (s / 2) * Real.exp ((T - t) * C) * δ +
        (T - t₀) * (C ^ (s / 2) * Real.exp (T * C) * η₀ + L_F * M_G) * Real.exp (-t * C)) *
        Real.exp (L_F * (T - t)) := by
    calc
      C ^ (s / 2) *
          ((Real.exp ((T - t) * C) * δ +
              (T - t₀) * (Real.exp (T * C) * η₀ + C ^ (-s / 2) * L_F * M_G) *
                Real.exp (-t * C)) * Real.exp (L_F * (T - t)))
        = (C ^ (s / 2) * Real.exp ((T - t) * C) * δ +
            (T - t₀) * (C ^ (s / 2) * Real.exp (T * C) * η₀ +
              (C ^ (s / 2) * C ^ (-s / 2)) * L_F * M_G) * Real.exp (-t * C)) *
            Real.exp (L_F * (T - t)) := by ring
      _ = _ := by rw [hCpow, one_mul]
  rw [show u t - uε t = (u t - spectralCutProjReal L s C (u t)) +
    (spectralCutProjReal L s C (u t) - uε t) by abel]
  exact (norm_add_le _ _).trans (add_le_add htail (hbd_proj.trans_eq hrhs))

/-- **Concrete forward-backward cosine witness**: on `(0, 2π)` (`d = 1`), the exact damped
cosine mode `t ↦ exp(-2 t) • realCosineMode s` is nonzero, satisfies `IsForwardHeatMild` for
`F = 0`, and belongs to `MemGevrey _ s t 1` for every `t ≥ 0` with constant Gevrey norm
`2 * √π * 2 ^ (s / 2)`. -/
theorem cosineForwardHeatWitness {s : ℝ} (hs : ((1 : ℕ) : ℝ) / 2 < s) {T : ℝ} :
    let L : Fin 1 → ℝ := fun j ↦ ![2 * Real.pi] j - ![0] j
    ∃ u : ℝ → realSubmodule L s,
      (∀ t, u t ≠ 0 ∧
        (u t).1.coeff = ((Real.exp (-2 * t) : ℝ) • realCosineMode s).coeff) ∧
      IsForwardHeatMild ![0] ![2 * Real.pi] (fun j ↦ by fin_cases j; simp [Real.pi_pos])
        hs (fun _ ↦ 0) continuous_const 0 T u ∧
      ∀ t ≥ 0,
        MemGevrey ![2 * Real.pi] s t 1 ((Real.exp (-2 * t) : ℝ) • realCosineMode s) ∧
        gevreyNorm ![2 * Real.pi] s t 1 ((Real.exp (-2 * t) : ℝ) • realCosineMode s) =
          2 * Real.sqrt Real.pi * (2 : ℝ) ^ (s / 2) := by
  have hab : ∀ j : Fin 1, ![0] j < ![2 * Real.pi] j := fun j ↦ by
    fin_cases j; simp [Real.pi_pos]
  have hL : (fun j : Fin 1 ↦ ![2 * Real.pi] j - ![0] j) = ![2 * Real.pi] := by
    ext j; fin_cases j; simp
  let v₀ : realSubmodule (fun j ↦ ![2 * Real.pi] j - ![0] j) s :=
    ⟨⟨(realCosineMode s).coeff, by rw [hL]; exact (realCosineMode s).memℓp⟩, by
      rw [mem_realSubmodule]
      ext k
      rw [conj_coeff]
      have hc := congrArg (fun z : PeriodicBoxSobolev ![2 * Real.pi] s ↦ z.coeff k)
        (mem_realSubmodule.1 (realCosineMode_mem_realSubmodule s))
      rwa [conj_coeff] at hc⟩
  let u : ℝ → realSubmodule (fun j ↦ ![2 * Real.pi] j - ![0] j) s := fun t ↦
    Real.exp (-2 * t) • v₀
  have hv₀_val : ∀ k, v₀.1.coeff k = (realCosineMode s).coeff k := fun _ ↦ rfl
  have hu_coeff : ∀ t,
      (u t).1.coeff = ((Real.exp (-2 * t) : ℝ) • realCosineMode s).coeff := fun t ↦ by
    ext k
    simp [u, real_smul_coeff, hv₀_val k]
  refine ⟨u, fun t ↦ ⟨fun ht ↦ ?_, hu_coeff t⟩, ⟨?_, fun t₁ t₂ _ _ ht₁₂ ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have hsm : v₀ = 0 := smul_eq_zero.mp ht |>.resolve_left (Real.exp_pos _).ne'
    apply realCosineMode_ne_zero s
    ext k; exact congrArg (fun z : realSubmodule _ s ↦ z.1.coeff k) hsm
  · exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-2 * t)).continuousOn).smul
      continuousOn_const
  · have hzero : ∀ t, realComposeReal ![0] ![2 * Real.pi] hab hs (fun _ ↦ 0) continuous_const
        (u t) = 0 := fun t ↦ by
      apply Subtype.ext; apply (toL2 ![0] ![2 * Real.pi] hab).injective
      apply Lp.ext
      filter_upwards [toL2_realCompose_ae_eq ![0] ![2 * Real.pi] hab hs (fun _ ↦ 0)
        continuous_const (u t).1,
        Lp.coeFn_zero (ℂ) 2 (volume.restrict (boxDomain ![0] ![2 * Real.pi]))] with x hx hz
      rw [coe_realComposeReal, Submodule.coe_zero, map_zero, hx, hz, Pi.zero_apply,
        Complex.ofReal_zero]
    have hint : (∫ τ in t₁..t₂, heatSemigroupReal (fun j ↦ ![2 * Real.pi] j - ![0] j) 0 (t₂ - τ)
        (realComposeReal ![0] ![2 * Real.pi] hab hs (fun _ ↦ 0) continuous_const (u τ))) = 0 := by
      rw [intervalIntegral.integral_congr fun τ _ ↦ by rw [hzero τ, map_zero]]
      exact intervalIntegral.integral_zero
    rw [hint, add_zero]
    apply Subtype.ext; ext k
    rw [coe_inclusionReal, coe_heatSemigroupReal, coe_inclusionReal, inclusion_coeff,
      heatSemigroup_coeff (sub_nonneg.2 ht₁₂), inclusion_coeff, hu_coeff t₂, hu_coeff t₁,
      real_smul_coeff, real_smul_coeff]
    have hfreq : ∀ a : ℤ, (a : ℝ) ^ 2 = 1 →
        freqSq (![2 * Real.pi] : Fin 1 → ℝ) (fun _ ↦ a) = 1 := fun a ha ↦ by
      rw [freqSq_def, Fin.sum_univ_one, freq_of_pos (mul_pos two_pos Real.pi_pos)]
      simp only [Matrix.cons_val_zero]
      rw [mul_div_cancel_left₀ _ (mul_pos two_pos Real.pi_pos).ne', ha]
    have hmode : k = (fun _ ↦ 1) ∨ k = (fun _ ↦ -1) ∨
        (k ≠ (fun _ ↦ 1) ∧ k ≠ (fun _ ↦ -1)) := by
      by_cases h1 : k = (fun _ ↦ 1)
      · exact Or.inl h1
      · by_cases h2 : k = (fun _ ↦ -1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
    rcases hmode with rfl | rfl | ⟨h1, h2⟩
    · have hf1 : freqSq (fun j ↦ ![2 * Real.pi] j - ![0] j) (fun _ ↦ 1) = 1 := by
        rw [hL]; exact hfreq 1 (by norm_num)
      rw [hf1, show (1 + (1 : ℝ)) = 2 by norm_num, ← _root_.mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add]
      congr 3; ring
    · have hf2 : freqSq (fun j ↦ ![2 * Real.pi] j - ![0] j) (fun _ ↦ -1) = 1 := by
        rw [hL]; exact hfreq (-1) (by norm_num)
      rw [hf2, show (1 + (1 : ℝ)) = 2 by norm_num, ← _root_.mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add]
      congr 3; ring
    · simp [realCosineMode_def, h1, h2]
  · refine ⟨?_, ?_⟩
    · rw [← Complex.coe_smul]; exact memGevrey_smul _ (memGevrey_realCosineMode s t)
    · rw [← Complex.coe_smul, gevreyNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, gevreyNorm_realCosineMode]
      have hexp : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
        rw [← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero]
      calc
        Real.exp (-2 * t) * (2 * Real.sqrt Real.pi * (2 : ℝ) ^ (s / 2) * Real.exp (2 * t)) =
            (2 * Real.sqrt Real.pi * (2 : ℝ) ^ (s / 2)) *
              (Real.exp (-2 * t) * Real.exp (2 * t)) :=
          by ring
        _ = 2 * Real.sqrt Real.pi * (2 : ℝ) ^ (s / 2) := by rw [hexp, mul_one]

end BackwardHeatRegularization

end PeriodicBox

