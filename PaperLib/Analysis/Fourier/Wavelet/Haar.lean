/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.Wavelet.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# The Haar Orthonormal Wavelet Basis on `ℝ`

Constructs the Haar scaling function `PaperLib.MeasureTheory.haarPhi = \mathbf{1}_{[0, 1)}` and
mother wavelet `PaperLib.MeasureTheory.haarPsi = \mathbf{1}_{[0, 1/2)} - \mathbf{1}_{[1/2, 1)}` on
$\mathbb{R}$, proves that `(haarPhi, haarPsi)` forms an orthonormal wavelet basis of
$L^2(\mathbb{R})$, and proves that it is not $r$-smooth for any $r \in \mathbb{N}$ (separating
`IsOrthonormalWaveletBasis` from `IsSmoothWaveletBasis`).

## Main declarations

* `PaperLib.MeasureTheory.haarPhi`, `PaperLib.MeasureTheory.haarPsi`: the Haar scaling function and
  mother wavelet.
* `PaperLib.MeasureTheory.isOrthonormalWaveletBasis_haar`: `(haarPhi, haarPsi)` is an orthonormal
  wavelet basis of $L^2(\mathbb{R})$.
* `PaperLib.MeasureTheory.not_isSmoothWaveletBasis_haar`: `(haarPhi, haarPsi)` fails to be
  $r$-smooth for every $r \in \mathbb{N}$.

* `\label{ex:wavelet-haar-witness}`: `PaperLib.MeasureTheory.haarPhi`,
  `PaperLib.MeasureTheory.haarPsi`, `PaperLib.MeasureTheory.isOrthonormalWaveletBasis_haar`,
  `PaperLib.MeasureTheory.not_isSmoothWaveletBasis_haar`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace PaperLib.MeasureTheory

noncomputable section

/-- The Haar scaling function $\varphi^{\mathrm{H}} = \mathbf{1}_{[0, 1)}$ on $\mathbb{R}$. -/
@[expose] def haarPhi (x : ℝ) : ℝ := Set.indicator (Set.Ico (0 : ℝ) 1) 1 x

theorem haarPhi_def : haarPhi = Set.indicator (Set.Ico (0 : ℝ) 1) 1 := rfl

@[simp, grind =] theorem haarPhi_apply (x : ℝ) :
    haarPhi x = Set.indicator (Set.Ico (0 : ℝ) 1) 1 x := rfl

/-- The Haar mother wavelet
$\psi^{\mathrm{H}} = \mathbf{1}_{[0, 1/2)} - \mathbf{1}_{[1/2, 1)}$ on $\mathbb{R}$. -/
@[expose] def haarPsi (x : ℝ) : ℝ :=
  Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) 1 x - Set.indicator (Set.Ico (1 / 2 : ℝ) 1) 1 x

theorem haarPsi_def :
    haarPsi = fun x ↦
      Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) 1 x -
        Set.indicator (Set.Ico (1 / 2 : ℝ) 1) 1 x := rfl

@[simp, grind =] theorem haarPsi_apply (x : ℝ) :
    haarPsi x =
      Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) 1 x -
        Set.indicator (Set.Ico (1 / 2 : ℝ) 1) 1 x := rfl

private lemma memLp_haarPhi : MemLp haarPhi 2 (volume : Measure ℝ) := by
  have h1 : MemLp (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 2
      (volume : Measure ℝ) :=
    memLp_indicator_const 2
      (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) 1)).nullMeasurableSet
      (1 : ℝ) (by simp [Real.volume_Ico])
  convert h1 using 1
  ext x; simp [haarPhi_apply, Set.indicator_apply]

private lemma memLp_haarPsi : MemLp haarPsi 2 (volume : Measure ℝ) := by
  have h1 : MemLp (Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ))) 2
      (volume : Measure ℝ) :=
    memLp_indicator_const 2
      (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) (1 / 2))).nullMeasurableSet
      (1 : ℝ) (by simp [Real.volume_Ico])
  have h2 : MemLp (Set.indicator (Set.Ico (1 / 2 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 2
      (volume : Measure ℝ) :=
    memLp_indicator_const 2
      (measurableSet_Ico : MeasurableSet (Set.Ico (1 / 2 : ℝ) 1)).nullMeasurableSet
      (1 : ℝ) (by simp [Real.volume_Ico])
  convert h1.sub h2 using 1
  ext x; simp [haarPsi_apply, Set.indicator_apply]

private def haarIco (j : ℕ) (k : ℤ) : Set ℝ :=
  Set.Ico ((k : ℝ) / (2 : ℝ) ^ j) (((k : ℝ) + 1) / (2 : ℝ) ^ j)

private lemma mem_haarIco_iff {j : ℕ} {k : ℤ} {x : ℝ} :
    x ∈ haarIco j k ↔ (k : ℝ) ≤ (2 : ℝ) ^ j * x ∧ (2 : ℝ) ^ j * x < (k : ℝ) + 1 := by
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
  simp only [haarIco, Set.mem_Ico, div_le_iff₀' h2j, lt_div_iff₀' h2j]

private lemma mem_haarIco_iff_floor {j : ℕ} {k : ℤ} {x : ℝ} :
    x ∈ haarIco j k ↔ ⌊(2 : ℝ) ^ j * x⌋ = k := by
  rw [mem_haarIco_iff, Int.floor_eq_iff]

private lemma haarIco_volume (j : ℕ) (k : ℤ) :
    volume (haarIco j k) = ENNReal.ofReal ((2 : ℝ) ^ j)⁻¹ := by
  have _h2j : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
  rw [haarIco, Real.volume_Ico]
  congr 1; field_simp; ring

private lemma memLp_haarIco_indicator (j : ℕ) (k : ℤ) :
    MemLp ((haarIco j k).indicator (fun _ ↦ (1 : ℝ))) 2 (volume : Measure ℝ) :=
  memLp_indicator_const 2 (by simp [haarIco] : MeasurableSet (haarIco j k)).nullMeasurableSet
    (1 : ℝ) (by simp [haarIco_volume])

private lemma disjoint_haarIco_same {j : ℕ} {k₁ k₂ : ℤ} (h : k₁ ≠ k₂) :
    Disjoint (haarIco j k₁) (haarIco j k₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_haarIco_iff_floor] at hx1 hx2
  exact h (hx1.symm.trans hx2)

private lemma haarIco_split (j : ℕ) (k : ℤ) :
    haarIco j k = haarIco (j + 1) (2 * k) ∪ haarIco (j + 1) (2 * k + 1) := by
  ext x
  have _h2j : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
  simp only [Set.mem_union, mem_haarIco_iff, pow_succ]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_gt (2 * (k : ℝ) + 1) ((2 : ℝ) ^ j * 2 * x) with hmid | hmid
    · right; refine ⟨hmid, by linarith⟩
    · left; refine ⟨by linarith, hmid⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith

private lemma disjoint_haarIco_children (j : ℕ) (k : ℤ) :
    Disjoint (haarIco (j + 1) (2 * k)) (haarIco (j + 1) (2 * k + 1)) :=
  disjoint_haarIco_same (by omega)

private lemma haarIco_subset_or_disjoint {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (k₁ k₂ : ℤ) :
    haarIco j₂ k₂ ⊆ haarIco j₁ k₁ ∨ Disjoint (haarIco j₂ k₂) (haarIco j₁ k₁) := by
  by_cases hne : ∃ x₀, x₀ ∈ haarIco j₂ k₂ ∧ x₀ ∈ haarIco j₁ k₁
  · left
    obtain ⟨x₀, hx2, hx1⟩ := hne
    rw [mem_haarIco_iff_floor] at hx1
    intro x hx
    rw [mem_haarIco_iff_floor, ← hx1]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hpow : ∀ y : ℝ, (2 : ℝ) ^ (j₁ + d) * y = ((2 ^ d : ℤ) : ℝ) * ((2 : ℝ) ^ j₁ * y) :=
      fun y ↦ by push_cast; rw [pow_add]; ring
    have h2d : (0 : ℤ) < 2 ^ d := pow_pos (by norm_num) d
    have h2dR : (0 : ℝ) < ((2 ^ d : ℤ) : ℝ) := by exact_mod_cast h2d
    have hlo : (k₂ / (2 ^ d : ℤ)) * (2 ^ d : ℤ) ≤ k₂ := by
      have := Int.emod_nonneg k₂ h2d.ne'
      have := Int.ediv_mul_add_emod k₂ (2 ^ d)
      linarith
    have hhi : k₂ + 1 ≤ (k₂ / (2 ^ d : ℤ) + 1) * (2 ^ d : ℤ) := by
      have := Int.emod_lt_of_pos k₂ h2d
      have := Int.ediv_mul_add_emod k₂ (2 ^ d)
      linarith
    have hloR : ((k₂ / (2 ^ d : ℤ) : ℤ) : ℝ) * ((2 ^ d : ℤ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlo
    have hhiR : (k₂ : ℝ) + 1 ≤ (((k₂ / (2 ^ d : ℤ) : ℤ) : ℝ) + 1) * ((2 ^ d : ℤ) : ℝ) := by
      have h := (show ((k₂ : ℤ) + 1 : ℤ) ≤ ((k₂ / (2 ^ d : ℤ) + 1 : ℤ) * (2 ^ d : ℤ)) from hhi)
      exact_mod_cast h
    have hf : ∀ y : ℝ, y ∈ haarIco (j₁ + d) k₂ → ⌊(2 : ℝ) ^ j₁ * y⌋ = k₂ / (2 ^ d : ℤ) := by
      intro y hy
      rw [mem_haarIco_iff, hpow y] at hy
      rw [Int.floor_eq_iff]
      constructor
      · nlinarith
      · nlinarith
    rw [hf x hx, hf x₀ hx2]
  · right
    push Not at hne
    rw [Set.disjoint_left]
    exact hne

private lemma waveletPhi_haar_eq (k : ℤ) :
    waveletPhi haarPhi k = (haarIco 0 k).indicator (fun _ ↦ (1 : ℝ)) := by
  ext x
  simp only [waveletPhi_apply, haarPhi_apply, haarIco, pow_zero, div_one, Set.indicator_apply,
    Set.mem_Ico]
  congr 1; apply propext; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma waveletPsi_haar_eq (j : ℕ) (k : ℤ) :
    waveletPsi haarPsi j k =
      (2 : ℝ) ^ ((j : ℝ) / 2) •
        ((haarIco (j + 1) (2 * k)).indicator (fun _ ↦ (1 : ℝ)) -
          (haarIco (j + 1) (2 * k + 1)).indicator (fun _ ↦ (1 : ℝ))) := by
  ext x
  have _h2j : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
  simp only [waveletPsi_apply, haarPsi_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  have heL : (2 : ℝ) ^ j * x - k ∈ Set.Ico (0 : ℝ) (1 / 2) ↔
      x ∈ haarIco (j + 1) (2 * k) := by
    rw [Set.mem_Ico, mem_haarIco_iff, pow_succ]; push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have heR : (2 : ℝ) ^ j * x - k ∈ Set.Ico (1 / 2 : ℝ) 1 ↔
      x ∈ haarIco (j + 1) (2 * k + 1) := by
    rw [Set.mem_Ico, mem_haarIco_iff, pow_succ]; push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases h1 : x ∈ haarIco (j + 1) (2 * k)
  · have h2 : x ∉ haarIco (j + 1) (2 * k + 1) :=
      Set.disjoint_left.mp (disjoint_haarIco_children j k) h1
    rw [Set.indicator_of_mem (heL.mpr h1), Set.indicator_of_notMem (fun hc ↦ h2 (heR.mp hc)),
      Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; simp
  · by_cases h2 : x ∈ haarIco (j + 1) (2 * k + 1)
    · rw [Set.indicator_of_notMem (fun hc ↦ h1 (heL.mp hc)), Set.indicator_of_mem (heR.mpr h2),
        Set.indicator_of_notMem h1, Set.indicator_of_mem h2]; simp
    · rw [Set.indicator_of_notMem (fun hc ↦ h1 (heL.mp hc)),
        Set.indicator_of_notMem (fun hc ↦ h2 (heR.mp hc)),
        Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

private lemma inner_haarIco_self (j : ℕ) (k : ℤ) :
    ⟪(memLp_haarIco_indicator j k).toLp ((haarIco j k).indicator (fun _ ↦ (1 : ℝ))),
      (memLp_haarIco_indicator j k).toLp ((haarIco j k).indicator (fun _ ↦ (1 : ℝ)))⟫_ℝ =
      ((2 : ℝ) ^ j)⁻¹ := by
  rw [L2.inner_def]
  have h_ae : (fun x : ℝ ↦
        ⟪((memLp_haarIco_indicator j k).toLp
            ((haarIco j k).indicator (fun _ ↦ (1 : ℝ)))) x,
          ((memLp_haarIco_indicator j k).toLp
            ((haarIco j k).indicator (fun _ ↦ (1 : ℝ)))) x⟫_ℝ) =ᵐ[volume]
      (haarIco j k).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [(memLp_haarIco_indicator j k).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
    by_cases h : x ∈ haarIco j k <;> simp [h]
  rw [integral_congr_ae h_ae, integral_indicator (by simp [haarIco]),
    setIntegral_const, Measure.real_def, haarIco_volume,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg zero_le_two j)), smul_eq_mul, mul_one]

private lemma inner_haarIco_disjoint {j₁ j₂ : ℕ} {k₁ k₂ : ℤ}
    (hd : Disjoint (haarIco j₁ k₁) (haarIco j₂ k₂)) :
    ⟪(memLp_haarIco_indicator j₁ k₁).toLp ((haarIco j₁ k₁).indicator (fun _ ↦ (1 : ℝ))),
      (memLp_haarIco_indicator j₂ k₂).toLp
        ((haarIco j₂ k₂).indicator (fun _ ↦ (1 : ℝ)))⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have h_ae : (fun x : ℝ ↦
        ⟪((memLp_haarIco_indicator j₁ k₁).toLp ((haarIco j₁ k₁).indicator (fun _ ↦ (1 : ℝ)))) x,
          ((memLp_haarIco_indicator j₂ k₂).toLp
            ((haarIco j₂ k₂).indicator (fun _ ↦ (1 : ℝ)))) x⟫_ℝ) =ᵐ[volume] 0 := by
    filter_upwards [(memLp_haarIco_indicator j₁ k₁).coeFn_toLp,
      (memLp_haarIco_indicator j₂ k₂).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, Pi.zero_apply]
    by_cases h1 : x ∈ haarIco j₁ k₁
    · have h2 : x ∉ haarIco j₂ k₂ := Set.disjoint_left.mp hd h1
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    · simp [Set.indicator_of_notMem h1]
  rw [integral_congr_ae h_ae]; simp

private lemma inner_haarIco_subset {j₁ j₂ : ℕ} {k₁ k₂ : ℤ}
    (hsub : haarIco j₂ k₂ ⊆ haarIco j₁ k₁) :
    ⟪(memLp_haarIco_indicator j₁ k₁).toLp ((haarIco j₁ k₁).indicator (fun _ ↦ (1 : ℝ))),
      (memLp_haarIco_indicator j₂ k₂).toLp ((haarIco j₂ k₂).indicator (fun _ ↦ (1 : ℝ)))⟫_ℝ =
      ((2 : ℝ) ^ j₂)⁻¹ := by
  rw [L2.inner_def]
  have h_ae : (fun x : ℝ ↦
        ⟪((memLp_haarIco_indicator j₁ k₁).toLp
            ((haarIco j₁ k₁).indicator (fun _ ↦ (1 : ℝ)))) x,
          ((memLp_haarIco_indicator j₂ k₂).toLp
            ((haarIco j₂ k₂).indicator (fun _ ↦ (1 : ℝ)))) x⟫_ℝ) =ᵐ[volume]
      (haarIco j₂ k₂).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [(memLp_haarIco_indicator j₁ k₁).coeFn_toLp,
      (memLp_haarIco_indicator j₂ k₂).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
    by_cases h2 : x ∈ haarIco j₂ k₂
    · simp [Set.indicator_of_mem (hsub h2), Set.indicator_of_mem h2]
    · simp [Set.indicator_of_notMem h2]
  rw [integral_congr_ae h_ae, integral_indicator (by simp [haarIco]),
    setIntegral_const, Measure.real_def, haarIco_volume,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg zero_le_two j₂)), smul_eq_mul, mul_one]

private lemma inner_haarIco_waveletPsi_of_le {J j : ℕ} (hJj : J ≤ j) (q k : ℤ) :
    ⟪(memLp_haarIco_indicator J q).toLp ((haarIco J q).indicator (fun _ ↦ (1 : ℝ))),
      (memLp_waveletPsi_iff (j := j) (k := k) |>.mpr memLp_haarPsi).toLp
        (waveletPsi haarPsi j k)⟫_ℝ = 0 := by
  have hL := memLp_haarIco_indicator (j + 1) (2 * k)
  have hR := memLp_haarIco_indicator (j + 1) (2 * k + 1)
  have hψ := memLp_waveletPsi_iff (j := j) (k := k) |>.mpr memLp_haarPsi
  have hdecomp : hψ.toLp (waveletPsi haarPsi j k) =
      (2 : ℝ) ^ ((j : ℝ) / 2) •
        (hL.toLp ((haarIco (j + 1) (2 * k)).indicator (fun _ ↦ (1 : ℝ))) -
          hR.toLp ((haarIco (j + 1) (2 * k + 1)).indicator (fun _ ↦ (1 : ℝ)))) := by
    refine Lp.ext ?_
    filter_upwards [hψ.coeFn_toLp,
      Lp.coeFn_smul ((2 : ℝ) ^ ((j : ℝ) / 2)) (hL.toLp _ - hR.toLp _),
      Lp.coeFn_sub (hL.toLp _) (hR.toLp _), hL.coeFn_toLp, hR.coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, waveletPsi_haar_eq,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [hdecomp, inner_smul_right, inner_sub_right]
  rcases haarIco_subset_or_disjoint hJj q k with hsub | hdisj
  · have hsubL : haarIco (j + 1) (2 * k) ⊆ haarIco J q := fun x hx ↦
      hsub (by rw [haarIco_split]; exact Or.inl hx)
    have hsubR : haarIco (j + 1) (2 * k + 1) ⊆ haarIco J q := fun x hx ↦
      hsub (by rw [haarIco_split]; exact Or.inr hx)
    rw [inner_haarIco_subset hsubL, inner_haarIco_subset hsubR, sub_self, mul_zero]
  · have hdisjL : Disjoint (haarIco J q) (haarIco (j + 1) (2 * k)) :=
      Disjoint.symm (hdisj.mono_left fun x hx ↦ by rw [haarIco_split]; exact Or.inl hx)
    have hdisjR : Disjoint (haarIco J q) (haarIco (j + 1) (2 * k + 1)) :=
      Disjoint.symm (hdisj.mono_left fun x hx ↦ by rw [haarIco_split]; exact Or.inr hx)
    rw [inner_haarIco_disjoint hdisjL, inner_haarIco_disjoint hdisjR, sub_self, mul_zero]

private lemma haar_span_indicator_mem (hφ : ∀ k : ℤ, MemLp (waveletPhi haarPhi k) 2 volume)
    (hψ : ∀ (j : ℕ) (k : ℤ), MemLp (waveletPsi haarPsi j k) 2 volume) (J : ℕ) (k : ℤ) :
    (memLp_haarIco_indicator J k).toLp ((haarIco J k).indicator (fun _ ↦ (1 : ℝ))) ∈
      Submodule.span ℝ (Set.range (waveletFamilyLp haarPhi haarPsi hφ hψ)) := by
  let S := Submodule.span ℝ (Set.range (waveletFamilyLp haarPhi haarPsi hφ hψ))
  change _ ∈ S
  induction J generalizing k with
  | zero =>
    have heq : (memLp_haarIco_indicator 0 k).toLp ((haarIco 0 k).indicator (fun _ ↦ (1 : ℝ))) =
        (hφ k).toLp (waveletPhi haarPhi k) := by
      refine Lp.ext ?_
      filter_upwards [(memLp_haarIco_indicator 0 k).coeFn_toLp, (hφ k).coeFn_toLp] with x h1 h2
      rw [h1, h2, waveletPhi_haar_eq]
    rw [heq, ← waveletFamilyLp_inl haarPhi haarPsi hφ hψ k]
    exact Submodule.subset_span ⟨Sum.inl k, rfl⟩
  | succ J ih =>
    let q : ℤ := k / 2
    have hpsi_mem : (hψ J q).toLp (waveletPsi haarPsi J q) ∈ S := by
      rw [← waveletFamilyLp_inr haarPhi haarPsi hφ hψ J q]
      exact Submodule.subset_span ⟨Sum.inr (J, q), rfl⟩
    have hpow_half : (2 : ℝ) ^ (-(J : ℝ) / 2) * (2 : ℝ) ^ ((J : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add zero_lt_two, neg_div, neg_add_cancel, Real.rpow_zero]
    have hparent : ∀ x : ℝ, (haarIco J q).indicator (fun _ ↦ (1 : ℝ)) x =
        (haarIco (J + 1) (2 * q)).indicator (fun _ ↦ (1 : ℝ)) x +
          (haarIco (J + 1) (2 * q + 1)).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hl : x ∈ haarIco (J + 1) (2 * q)
      · have hr : x ∉ haarIco (J + 1) (2 * q + 1) :=
          Set.disjoint_left.mp (disjoint_haarIco_children J q) hl
        have hp : x ∈ haarIco J q := by rw [haarIco_split]; exact Or.inl hl
        simp [Set.indicator_of_mem hp, Set.indicator_of_mem hl, Set.indicator_of_notMem hr]
      · by_cases hr : x ∈ haarIco (J + 1) (2 * q + 1)
        · have hp : x ∈ haarIco J q := by rw [haarIco_split]; exact Or.inr hr
          simp [Set.indicator_of_mem hp, Set.indicator_of_notMem hl, Set.indicator_of_mem hr]
        · have hp : x ∉ haarIco J q := by
            rw [haarIco_split, Set.mem_union, not_or]; exact ⟨hl, hr⟩
          simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hl, Set.indicator_of_notMem hr]
    have hcomb : ∀ (σ : ℝ) (r : ℤ),
        (∀ x : ℝ, (haarIco (J + 1) r).indicator (fun _ ↦ (1 : ℝ)) x =
          (1 / 2 : ℝ) * ((haarIco J q).indicator (fun _ ↦ (1 : ℝ)) x +
            σ * ((2 : ℝ) ^ (-(J : ℝ) / 2) * waveletPsi haarPsi J q x))) →
        (memLp_haarIco_indicator (J + 1) r).toLp
            ((haarIco (J + 1) r).indicator (fun _ ↦ (1 : ℝ))) =
          (1 / 2 : ℝ) • ((memLp_haarIco_indicator J q).toLp
              ((haarIco J q).indicator (fun _ ↦ (1 : ℝ))) +
            (σ * (2 : ℝ) ^ (-(J : ℝ) / 2)) • (hψ J q).toLp (waveletPsi haarPsi J q)) := by
      intro σ r hpt
      refine Lp.ext ?_
      filter_upwards [(memLp_haarIco_indicator (J + 1) r).coeFn_toLp,
        Lp.coeFn_smul (1 / 2 : ℝ) ((memLp_haarIco_indicator J q).toLp _ +
          (σ * (2 : ℝ) ^ (-(J : ℝ) / 2)) • (hψ J q).toLp (waveletPsi haarPsi J q)),
        Lp.coeFn_add ((memLp_haarIco_indicator J q).toLp _)
          ((σ * (2 : ℝ) ^ (-(J : ℝ) / 2)) • (hψ J q).toLp (waveletPsi haarPsi J q)),
        (memLp_haarIco_indicator J q).coeFn_toLp,
        Lp.coeFn_smul (σ * (2 : ℝ) ^ (-(J : ℝ) / 2)) ((hψ J q).toLp (waveletPsi haarPsi J q)),
        (hψ J q).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.add_apply, h4, h5, Pi.smul_apply,
        smul_eq_mul, h6, hpt x]
      ring
    rcases Int.emod_two_eq_zero_or_one k with hr | hr
    · have hk : k = 2 * q := by omega
      rw [hk, hcomb 1 (2 * q) fun x ↦ by
        rw [waveletPsi_haar_eq, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hparent x]
        have h1 : (2 : ℝ) ^ (-(J : ℝ) / 2) * ((2 : ℝ) ^ ((J : ℝ) / 2) *
            ((haarIco (J + 1) (2 * q)).indicator (fun _ ↦ (1 : ℝ)) x -
              (haarIco (J + 1) (2 * q + 1)).indicator (fun _ ↦ (1 : ℝ)) x)) =
            (haarIco (J + 1) (2 * q)).indicator (fun _ ↦ (1 : ℝ)) x -
              (haarIco (J + 1) (2 * q + 1)).indicator (fun _ ↦ (1 : ℝ)) x := by
          rw [← mul_assoc, hpow_half, one_mul]
        rw [one_mul, h1]; ring]
      exact S.smul_mem _ (S.add_mem (ih q) (S.smul_mem _ hpsi_mem))
    · have hk : k = 2 * q + 1 := by omega
      rw [hk, hcomb (-1) (2 * q + 1) fun x ↦ by
        rw [waveletPsi_haar_eq, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hparent x]
        have h1 : (2 : ℝ) ^ (-(J : ℝ) / 2) * ((2 : ℝ) ^ ((J : ℝ) / 2) *
            ((haarIco (J + 1) (2 * q)).indicator (fun _ ↦ (1 : ℝ)) x -
              (haarIco (J + 1) (2 * q + 1)).indicator (fun _ ↦ (1 : ℝ)) x)) =
            (haarIco (J + 1) (2 * q)).indicator (fun _ ↦ (1 : ℝ)) x -
              (haarIco (J + 1) (2 * q + 1)).indicator (fun _ ↦ (1 : ℝ)) x := by
          rw [← mul_assoc, hpow_half, one_mul]
        rw [h1]; ring]
      exact S.smul_mem _ (S.add_mem (ih q) (S.smul_mem _ hpsi_mem))

/-- **Haar orthonormal wavelet basis**: the pair `(haarPhi, haarPsi)` forms an orthonormal
wavelet basis of $L^2(\mathbb{R})$. -/
theorem isOrthonormalWaveletBasis_haar : IsOrthonormalWaveletBasis haarPhi haarPsi := by
  have hφ : ∀ k : ℤ, MemLp (waveletPhi haarPhi k) 2 volume :=
    fun k ↦ memLp_waveletPhi_iff.mpr memLp_haarPhi
  have hψ : ∀ (j : ℕ) (k : ℤ), MemLp (waveletPsi haarPsi j k) 2 volume :=
    fun j k ↦ memLp_waveletPsi_iff.mpr memLp_haarPsi
  refine ⟨hφ, hψ, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    rintro (k₁ | ⟨j₁, k₁⟩) (k₂ | ⟨j₂, k₂⟩)
    · simp only [waveletFamilyLp_inl, Sum.inl.injEq]
      have h_eq (k : ℤ) : (hφ k).toLp (waveletPhi haarPhi k) =
          (memLp_haarIco_indicator 0 k).toLp ((haarIco 0 k).indicator (fun _ ↦ (1 : ℝ))) := by
        refine Lp.ext ?_
        filter_upwards [(hφ k).coeFn_toLp, (memLp_haarIco_indicator 0 k).coeFn_toLp] with x h1 h2
        rw [h1, h2, waveletPhi_haar_eq]
      rw [h_eq k₁, h_eq k₂]
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [↓reduceIte]
        rw [inner_haarIco_self, pow_zero, inv_one]
      · simp only [hk, ↓reduceIte]
        exact inner_haarIco_disjoint (disjoint_haarIco_same hk)
    · simp only [waveletFamilyLp_inl, waveletFamilyLp_inr, reduceCtorEq, ↓reduceIte]
      have h_eq : (hφ k₁).toLp (waveletPhi haarPhi k₁) =
          (memLp_haarIco_indicator 0 k₁).toLp ((haarIco 0 k₁).indicator (fun _ ↦ (1 : ℝ))) := by
        refine Lp.ext ?_
        filter_upwards [(hφ k₁).coeFn_toLp, (memLp_haarIco_indicator 0 k₁).coeFn_toLp] with x h1 h2
        rw [h1, h2, waveletPhi_haar_eq]
      rw [h_eq]
      exact inner_haarIco_waveletPsi_of_le (Nat.zero_le j₂) k₁ k₂
    · simp only [waveletFamilyLp_inr, waveletFamilyLp_inl, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]
      have h_eq : (hφ k₂).toLp (waveletPhi haarPhi k₂) =
          (memLp_haarIco_indicator 0 k₂).toLp ((haarIco 0 k₂).indicator (fun _ ↦ (1 : ℝ))) := by
        refine Lp.ext ?_
        filter_upwards [(hφ k₂).coeFn_toLp, (memLp_haarIco_indicator 0 k₂).coeFn_toLp] with x h1 h2
        rw [h1, h2, waveletPhi_haar_eq]
      rw [h_eq]
      exact inner_haarIco_waveletPsi_of_le (Nat.zero_le j₁) k₂ k₁
    · simp only [waveletFamilyLp_inr, Sum.inr.injEq, Prod.mk.injEq]
      have hpsi_eq (j : ℕ) (k : ℤ) :
          ⟪(hψ j k).toLp (waveletPsi haarPsi j k),
            (hψ j k).toLp (waveletPsi haarPsi j k)⟫_ℝ = 1 := by
        rw [L2.inner_def]
        have hsq : (2 : ℝ) ^ ((j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2) = (2 : ℝ) ^ j := by
          rw [← Real.rpow_add zero_lt_two, add_halves, Real.rpow_natCast]
        have h_ae : (fun x : ℝ ↦
              ⟪((hψ j k).toLp (waveletPsi haarPsi j k)) x,
                ((hψ j k).toLp (waveletPsi haarPsi j k)) x⟫_ℝ) =ᵐ[volume]
            (haarIco j k).indicator (fun _ ↦ (2 : ℝ) ^ j) := by
          filter_upwards [(hψ j k).coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial, waveletPsi_haar_eq, Pi.smul_apply,
            smul_eq_mul, Pi.sub_apply]
          by_cases hL : x ∈ haarIco (j + 1) (2 * k)
          · have hR : x ∉ haarIco (j + 1) (2 * k + 1) :=
              Set.disjoint_left.mp (disjoint_haarIco_children j k) hL
            have hp : x ∈ haarIco j k := by rw [haarIco_split]; exact Or.inl hL
            rw [Set.indicator_of_mem hL, Set.indicator_of_notMem hR, Set.indicator_of_mem hp,
              sub_zero, mul_one, ← sq, show ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ 2 =
                (2 : ℝ) ^ ((j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2) from sq _, hsq]
          · by_cases hR : x ∈ haarIco (j + 1) (2 * k + 1)
            · have hp : x ∈ haarIco j k := by rw [haarIco_split]; exact Or.inr hR
              rw [Set.indicator_of_notMem hL, Set.indicator_of_mem hR, Set.indicator_of_mem hp,
                zero_sub, mul_neg_one, neg_mul_neg, ← sq,
                show ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ 2 =
                  (2 : ℝ) ^ ((j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2) from sq _, hsq]
            · have hp : x ∉ haarIco j k := by
                rw [haarIco_split, Set.mem_union, not_or]; exact ⟨hL, hR⟩
              rw [Set.indicator_of_notMem hL, Set.indicator_of_notMem hR,
                Set.indicator_of_notMem hp, sub_self, mul_zero, mul_zero]
        rw [integral_congr_ae h_ae, integral_indicator (by simp [haarIco]),
          setIntegral_const, Measure.real_def, haarIco_volume,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg zero_le_two j)), smul_eq_mul,
          inv_mul_cancel₀ (pow_ne_zero j two_ne_zero)]
      have hpsi_lt {j₁ j₂ : ℕ} (hj : j₁ < j₂) (k₁ k₂ : ℤ) :
          ⟪(hψ j₁ k₁).toLp (waveletPsi haarPsi j₁ k₁),
            (hψ j₂ k₂).toLp (waveletPsi haarPsi j₂ k₂)⟫_ℝ = 0 := by
        have hL := memLp_haarIco_indicator (j₁ + 1) (2 * k₁)
        have hR := memLp_haarIco_indicator (j₁ + 1) (2 * k₁ + 1)
        have hdecomp : (hψ j₁ k₁).toLp (waveletPsi haarPsi j₁ k₁) =
            (2 : ℝ) ^ ((j₁ : ℝ) / 2) •
              (hL.toLp ((haarIco (j₁ + 1) (2 * k₁)).indicator (fun _ ↦ (1 : ℝ))) -
                hR.toLp ((haarIco (j₁ + 1) (2 * k₁ + 1)).indicator (fun _ ↦ (1 : ℝ)))) := by
          refine Lp.ext ?_
          filter_upwards [(hψ j₁ k₁).coeFn_toLp,
            Lp.coeFn_smul ((2 : ℝ) ^ ((j₁ : ℝ) / 2)) (hL.toLp _ - hR.toLp _),
            Lp.coeFn_sub (hL.toLp _) (hR.toLp _), hL.coeFn_toLp, hR.coeFn_toLp] with
            x h1 h2 h3 h4 h5
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, waveletPsi_haar_eq,
            Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [hdecomp, inner_smul_left, inner_sub_left,
          inner_haarIco_waveletPsi_of_le (Nat.succ_le_of_lt hj) (2 * k₁) k₂,
          inner_haarIco_waveletPsi_of_le (Nat.succ_le_of_lt hj) (2 * k₁ + 1) k₂,
          sub_self, mul_zero]
      rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
      · simp [show j₁ ≠ j₂ by omega, hpsi_lt hj]
      · by_cases hk : k₁ = k₂
        · subst hk; simp only [and_self, ↓reduceIte]; exact hpsi_eq j₁ k₁
        · simp only [hk, and_false, ↓reduceIte]
          rw [L2.inner_def]
          have h_ae : (fun x : ℝ ↦
                ⟪((hψ j₁ k₁).toLp (waveletPsi haarPsi j₁ k₁)) x,
                  ((hψ j₁ k₂).toLp (waveletPsi haarPsi j₁ k₂)) x⟫_ℝ) =ᵐ[volume] 0 := by
            filter_upwards [(hψ j₁ k₁).coeFn_toLp, (hψ j₁ k₂).coeFn_toLp] with x h1 h2
            rw [h1, h2, RCLike.inner_apply, conj_trivial, waveletPsi_haar_eq, waveletPsi_haar_eq,
              Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
              Pi.zero_apply]
            have hdisj := disjoint_haarIco_same (j := j₁) hk
            by_cases hx1 : x ∈ haarIco j₁ k₁
            · have hx2 : x ∉ haarIco j₁ k₂ := Set.disjoint_left.mp hdisj hx1
              have hL2 : x ∉ haarIco (j₁ + 1) (2 * k₂) := fun h ↦
                hx2 (by rw [haarIco_split]; exact Or.inl h)
              have hR2 : x ∉ haarIco (j₁ + 1) (2 * k₂ + 1) := fun h ↦
                hx2 (by rw [haarIco_split]; exact Or.inr h)
              simp [Set.indicator_of_notMem hL2, Set.indicator_of_notMem hR2]
            · have hL1 : x ∉ haarIco (j₁ + 1) (2 * k₁) := fun h ↦
                hx1 (by rw [haarIco_split]; exact Or.inl h)
              have hR1 : x ∉ haarIco (j₁ + 1) (2 * k₁ + 1) := fun h ↦
                hx1 (by rw [haarIco_split]; exact Or.inr h)
              simp [Set.indicator_of_notMem hL1, Set.indicator_of_notMem hR1]
          rw [integral_congr_ae h_ae]; simp
      · have hne : ¬ (j₁ = j₂ ∧ k₁ = k₂) := fun ⟨_h, _⟩ ↦ by omega
        simp only [hne, ↓reduceIte]
        rw [real_inner_comm]
        exact hpsi_lt hj k₂ k₁
  · rw [eq_top_iff]
    intro f _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨g, hg_supp, hfg, hg_cont, hg_mem⟩ :=
      (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_pos.mpr hε3).ne'
    obtain ⟨R₀, hR₀⟩ := hg_supp.isBounded.subset_closedBall 0
    obtain ⟨R, hR_gt⟩ := exists_nat_gt (max R₀ 1)
    have hR_pos : (0 : ℝ) < R :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R₀ 1) hR_gt.le)
    have hg_out : ∀ x ∉ Set.Ico (-(R : ℝ)) (R : ℝ), g x = 0 := fun x hx ↦ by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hx_cb := hR₀ hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx_cb
      have h1 : -(R : ℝ) ≤ x := by linarith [le_trans (le_max_left R₀ 1) hR_gt.le]
      have h2 : x < R := by linarith [le_max_left R₀ 1]
      exact hx ⟨h1, h2⟩
    have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
    have hη_val : 0 < (ε / 3) / Real.sqrt (2 * (R : ℝ)) := by positivity
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp hg_uc _ hη_val
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt η⁻¹ (by norm_num : (1 : ℝ) < 2)
    have h2J_pos : (0 : ℝ) < (2 : ℝ) ^ J := pow_pos zero_lt_two J
    let K : Finset ℤ := Finset.Ico (-(R : ℤ) * 2 ^ J) ((R : ℤ) * 2 ^ J)
    let s : ℝ → ℝ := fun x ↦
      ∑ k ∈ K, g ((k : ℝ) / (2 : ℝ) ^ J) * (haarIco J k).indicator (fun _ ↦ (1 : ℝ)) x
    have hs_mem : MemLp s 2 volume := by
      have hs' := memLp_finsetSum' K fun k _ ↦ (memLp_haarIco_indicator J k).const_smul
        (g ((k : ℝ) / (2 : ℝ) ^ J))
      convert hs' using 1
      ext x; simp [s, Finset.sum_apply, smul_eq_mul]
    have hs_in : hs_mem.toLp s ∈
        Submodule.span ℝ (Set.range (waveletFamilyLp haarPhi haarPsi hφ hψ)) := by
      have heq : hs_mem.toLp s = ∑ k ∈ K, g ((k : ℝ) / (2 : ℝ) ^ J) •
          (memLp_haarIco_indicator J k).toLp ((haarIco J k).indicator (fun _ ↦ (1 : ℝ))) := by
        refine Lp.ext ?_
        have hk_ae : ∀ᵐ x ∂volume, ∀ k ∈ K,
            (g ((k : ℝ) / (2 : ℝ) ^ J) •
              (memLp_haarIco_indicator J k).toLp ((haarIco J k).indicator (fun _ ↦ (1 : ℝ)))) x =
            g ((k : ℝ) / (2 : ℝ) ^ J) * (haarIco J k).indicator (fun _ ↦ (1 : ℝ)) x := by
          rw [ae_all_iff]
          intro k
          filter_upwards [Lp.coeFn_smul (g ((k : ℝ) / (2 : ℝ) ^ J))
            ((memLp_haarIco_indicator J k).toLp ((haarIco J k).indicator (fun _ ↦ (1 : ℝ)))),
            (memLp_haarIco_indicator J k).coeFn_toLp] with x h1 h2
          intro _
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
        filter_upwards [Lp.coeFn_finsetSum K (fun k ↦ g ((k : ℝ) / (2 : ℝ) ^ J) •
          (memLp_haarIco_indicator J k).toLp ((haarIco J k).indicator (fun _ ↦ (1 : ℝ)))),
          hs_mem.coeFn_toLp, hk_ae] with x hsum hcoe hk
        rw [hcoe, hsum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun k hkm ↦ (hk k hkm).symm
      rw [heq]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (haar_span_indicator_mem hφ hψ J k)
    have hgs_pt : ∀ x : ℝ, ‖g x - s x‖ ≤
        ‖(Set.Ico (-(R : ℝ)) (R : ℝ)).indicator
          (fun _ ↦ (ε / 3) / Real.sqrt (2 * (R : ℝ))) x‖ := fun x ↦ by
      by_cases hx : x ∈ Set.Ico (-(R : ℝ)) (R : ℝ)
      · rw [Set.indicator_of_mem hx]
        let k₀ : ℤ := ⌊(2 : ℝ) ^ J * x⌋
        have hk₀_mem : k₀ ∈ K := by
          rw [Finset.mem_Ico]
          have hfl : (k₀ : ℝ) ≤ (2 : ℝ) ^ J * x ∧ (2 : ℝ) ^ J * x < (k₀ : ℝ) + 1 :=
            Int.floor_eq_iff.mp rfl
          have hlo : (-(R : ℤ) * 2 ^ J : ℤ) ≤ k₀ := by
            rw [← Int.lt_add_one_iff]
            have h1 : ((-(R : ℤ) * 2 ^ J : ℤ) : ℝ) < (k₀ : ℝ) + 1 := by
              push_cast
              nlinarith [hx.1]
            exact_mod_cast h1
          have hhi : k₀ < ((R : ℤ) * 2 ^ J : ℤ) := by
            have h2 : (k₀ : ℝ) < ((R : ℤ) * 2 ^ J : ℤ) := by
              push_cast
              nlinarith [hx.2]
            exact_mod_cast h2
          exact ⟨hlo, hhi⟩
        have hs_x : s x = g ((k₀ : ℝ) / (2 : ℝ) ^ J) := by
          dsimp only [s]
          rw [Finset.sum_eq_single k₀]
          · have hx_mem : x ∈ haarIco J k₀ := mem_haarIco_iff_floor.mpr rfl
            simp [Set.indicator_of_mem hx_mem]
          · intro k _ hne
            have hx_not : x ∉ haarIco J k := fun h ↦
              hne (mem_haarIco_iff_floor.mp h).symm
            simp [Set.indicator_of_notMem hx_not]
          · intro hnot; exact absurd hk₀_mem hnot
        have hdist : dist x ((k₀ : ℝ) / (2 : ℝ) ^ J) < η := by
          have hfl : x ∈ haarIco J k₀ := mem_haarIco_iff_floor.mpr rfl
          rw [haarIco, Set.mem_Ico] at hfl
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hfl.1)]
          have hlt : x - (k₀ : ℝ) / (2 : ℝ) ^ J < ((2 : ℝ) ^ J)⁻¹ := by
            have : ((k₀ : ℝ) + 1) / (2 : ℝ) ^ J - (k₀ : ℝ) / (2 : ℝ) ^ J = ((2 : ℝ) ^ J)⁻¹ := by
              ring
            linarith [hfl.2]
          exact lt_trans hlt (inv_lt_of_inv_lt₀ hη_pos hJ)
        have hlt := hη hdist
        rw [Real.dist_eq] at hlt
        rw [hs_x, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη_val]
        exact hlt.le
      · rw [Set.indicator_of_notMem hx, hg_out x hx]
        have hs_zero : s x = 0 := by
          dsimp only [s]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hnot : x ∉ haarIco J k := by
            intro hx_mem
            rw [mem_haarIco_iff] at hx_mem
            apply hx
            constructor
            · have : (-(R : ℤ) * 2 ^ J : ℤ) ≤ k := hk.1
              have h1 : (-(R : ℝ)) * (2 : ℝ) ^ J ≤ (k : ℝ) := by exact_mod_cast this
              nlinarith
            · have : k + 1 ≤ ((R : ℤ) * 2 ^ J : ℤ) := hk.2
              have h2 : (k : ℝ) + 1 ≤ (R : ℝ) * (2 : ℝ) ^ J := by exact_mod_cast this
              nlinarith
          simp [Set.indicator_of_notMem hnot]
        rw [hs_zero, sub_self, norm_zero]
    have hgs_norm : eLpNorm (g - ⇑(hs_mem.toLp s)) 2 volume ≤ ENNReal.ofReal (ε / 3) := by
      have h_ae : (fun x : ℝ ↦ ‖g x - (hs_mem.toLp s) x‖) ≤ᵐ[volume] fun x ↦
          ‖(Set.Ico (-(R : ℝ)) (R : ℝ)).indicator
            (fun _ ↦ (ε / 3) / Real.sqrt (2 * (R : ℝ))) x‖ := by
        filter_upwards [hs_mem.coeFn_toLp] with x hx
        rw [hx]
        exact hgs_pt x
      have h1 : eLpNorm (g - ⇑(hs_mem.toLp s)) 2 volume ≤
          eLpNorm ((Set.Ico (-(R : ℝ)) (R : ℝ)).indicator
            (fun _ ↦ (ε / 3) / Real.sqrt (2 * (R : ℝ)))) 2 volume :=
        eLpNorm_mono_ae
          (hg_mem.aestronglyMeasurable.sub (Lp.memLp (hs_mem.toLp s)).aestronglyMeasurable) h_ae
      have hr : (ENNReal.ofReal (2 * (R : ℝ))) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal (Real.sqrt (2 * (R : ℝ))) := by
        rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      have h2 : eLpNorm ((Set.Ico (-(R : ℝ)) (R : ℝ)).indicator
            (fun _ ↦ (ε / 3) / Real.sqrt (2 * (R : ℝ)))) (2 : ℝ≥0∞) volume =
          ENNReal.ofReal (ε / 3) := by
        rw [eLpNorm_indicator_const measurableSet_Ico.nullMeasurableSet (by norm_num) (by norm_num),
          Real.volume_Ico, show (R : ℝ) - (-(R : ℝ)) = 2 * (R : ℝ) by ring,
          ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hη_val.le,
          hr, ← ENNReal.ofReal_mul hη_val.le]
        congr 1; field_simp
      exact h1.trans_eq h2
    refine ⟨hs_mem.toLp s, hs_in, ?_⟩
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub f (hs_mem.toLp s))]
    have htri : eLpNorm (⇑f - ⇑(hs_mem.toLp s)) 2 volume ≤
        eLpNorm (⇑f - g) 2 volume + eLpNorm (g - ⇑(hs_mem.toLp s)) 2 volume := by
      have h_eq : (⇑f - ⇑(hs_mem.toLp s) : ℝ → ℝ) = (⇑f - g) + (g - ⇑(hs_mem.toLp s)) := by
        ext x; simp
      rw [h_eq]
      exact eLpNorm_add_le (one_le_two : (1 : ℝ≥0∞) ≤ 2)
    have hle : eLpNorm (⇑f - ⇑(hs_mem.toLp s)) 2 volume ≤
        ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
      htri.trans (add_le_add hfg hgs_norm)
    have hlt_eps : (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)).toReal < ε := by
      rw [← ENNReal.ofReal_add hε3.le hε3.le, ENNReal.toReal_ofReal (by positivity)]
      linarith
    exact (ENNReal.toReal_mono (by simp) hle).trans_lt hlt_eps

private lemma not_continuous_haarPhi : ¬ Continuous haarPhi := by
  intro hcont
  have htend_seq : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [neg_zero] using hinv.neg
  have htend : Tendsto (fun n : ℕ ↦ haarPhi (-(((n : ℝ) + 1)⁻¹))) atTop (𝓝 (haarPhi 0)) :=
    (hcont.tendsto 0).comp htend_seq
  have hzero : ∀ n : ℕ, haarPhi (-(((n : ℝ) + 1)⁻¹)) = 0 := fun n ↦ by
    have hneg : -(((n : ℝ) + 1)⁻¹) < 0 := neg_lt_zero.mpr (by positivity)
    simp [haarPhi_apply, Set.indicator_of_notMem, not_le.mpr hneg]
  have h01 : haarPhi 0 = 0 := tendsto_nhds_unique htend
    (tendsto_const_nhds.congr fun n ↦ (hzero n).symm)
  simp [haarPhi_apply] at h01

/-- Negative separation witness: the Haar pair `(haarPhi, haarPsi)` is not $r$-smooth for any
`r : ℕ`, because `haarPhi` fails to be continuous at `0`. -/
theorem not_isSmoothWaveletBasis_haar (r : ℕ) : ¬ IsSmoothWaveletBasis haarPhi haarPsi r :=
  fun h ↦ not_continuous_haarPhi h.isRapidDecay_phi.continuous

end
end PaperLib.MeasureTheory
