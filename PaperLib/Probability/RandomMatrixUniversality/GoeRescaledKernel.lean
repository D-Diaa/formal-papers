module

public import PaperLib.Probability.RandomMatrixUniversality.GoeSineKernel

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Uniform Bulk Convergence of Rescaled Finite-`N` GOE Matrix Kernels

This module establishes the locally uniform bulk convergence (uniformly over compact bulk
centers `u ∈ Icc a₀ b₀ ⊂ (-2, 2)` and spectral arguments `s, t ∈ Icc (-R) R`) of the
rescaled finite-`N` GOE `2 × 2` matrix kernel entries `(S_N, D_N, I_N^{\text{smooth}})` (for both
even and odd `N ≥ 1`) to Dyson's limiting GOE sine kernel `(goeSineS, goeSineD, goeSineISmooth)`:
1. `goeKernelS`, `goeKernelD`, `goeKernelISmooth`, `goeKernelI`: parity-unified finite-`N` GOE
   matrix kernel entries.
2. `rescaledGoeS`, `rescaledGoeD`, `rescaledGoeISmooth`, `rescaledGoeI`: bulk-rescaled entries.
3. `tendstoUniformlyOn_rescaledGueBulkKernelDerivSnd`: uniform bulk convergence of the
   second-argument derivative kernel `-(α_N(u))⁻² ∂_y K_N(x_s, x_t)` to `goeSineD s t`,
   via the Hermite second-order ODE, Cauchy--Schwarz bounds, and Landau--Kolmogorov MVT.
4. `tendstoUniformlyOn_rescaledGoeS`, `tendstoUniformlyOn_rescaledGoeD`,
   `tendstoUniformlyOn_rescaledGoeISmooth`, and uniform bulk bounds for all `N ≥ 1`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Matrix

namespace ProbabilityTheory

/-! ### Part 1: Parity-unified and bulk-rescaled finite-`N` GOE matrix kernels -/

/-- Parity-unified `(1, 1)` entry `S_N(x, y)` of the finite-`N` GOE matrix kernel. -/
def goeKernelS (N : ℕ) (x y : ℝ) : ℝ :=
  if Even N then goeHermiteS (N / 2) x y else goeOddS (N / 2) x y

/-- Parity-unified `(1, 2)` entry `D_N(x, y)` of the finite-`N` GOE matrix kernel. -/
def goeKernelD (N : ℕ) (x y : ℝ) : ℝ :=
  if Even N then goeHermiteD (N / 2) x y else goeOddD (N / 2) x y

/-- Parity-unified smooth `(2, 1)` entry `I_N^{\text{smooth}}(x, y)` of the finite-`N` GOE
matrix kernel. -/
def goeKernelISmooth (N : ℕ) (x y : ℝ) : ℝ :=
  if Even N then goeHermiteISmooth (N / 2) x y else goeOddISmooth (N / 2) x y

/-- Parity-unified full `(2, 1)` entry `I_N(x, y) = I_N^{\text{smooth}}(x, y) - skewSign (x - y)`
of the finite-`N` GOE matrix kernel. -/
def goeKernelI (N : ℕ) (x y : ℝ) : ℝ :=
  goeKernelISmooth N x y - skewSign (x - y)

/-- Definitional expansion of `goeKernelS` for even `N = 2 * (m + 1)`. -/
theorem goeKernelS_even (m : ℕ) (x y : ℝ) :
    goeKernelS (2 * (m + 1)) x y = goeHermiteS (m + 1) x y := by
  simp [goeKernelS]

/-- Definitional expansion of `goeKernelS` for odd `N = 2 * m + 1`. -/
theorem goeKernelS_odd (m : ℕ) (x y : ℝ) :
    goeKernelS (2 * m + 1) x y = goeOddS m x y := by
  have hodd : ¬ Even (2 * m + 1) := by simp
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [goeKernelS, hodd, hdiv]

/-- Definitional expansion of `goeKernelD` for even `N = 2 * (m + 1)`. -/
theorem goeKernelD_even (m : ℕ) (x y : ℝ) :
    goeKernelD (2 * (m + 1)) x y = goeHermiteD (m + 1) x y := by
  simp [goeKernelD]

/-- Definitional expansion of `goeKernelD` for odd `N = 2 * m + 1`. -/
theorem goeKernelD_odd (m : ℕ) (x y : ℝ) :
    goeKernelD (2 * m + 1) x y = goeOddD m x y := by
  have hodd : ¬ Even (2 * m + 1) := by simp
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [goeKernelD, hodd, hdiv]

/-- Definitional expansion of `goeKernelISmooth` for even `N = 2 * (m + 1)`. -/
theorem goeKernelISmooth_even (m : ℕ) (x y : ℝ) :
    goeKernelISmooth (2 * (m + 1)) x y = goeHermiteISmooth (m + 1) x y := by
  simp [goeKernelISmooth]

/-- Definitional expansion of `goeKernelISmooth` for odd `N = 2 * m + 1`. -/
theorem goeKernelISmooth_odd (m : ℕ) (x y : ℝ) :
    goeKernelISmooth (2 * m + 1) x y = goeOddISmooth m x y := by
  have hodd : ¬ Even (2 * m + 1) := by simp
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [goeKernelISmooth, hodd, hdiv]

/-- Definitional expansion of `goeKernelI` for even `N = 2 * (m + 1)`. -/
theorem goeKernelI_even (m : ℕ) (x y : ℝ) :
    goeKernelI (2 * (m + 1)) x y = goeHermiteI (m + 1) x y := by
  simp [goeKernelI, goeKernelISmooth_even, goeHermiteI_def]

/-- Definitional expansion of `goeKernelI` for odd `N = 2 * m + 1`. -/
theorem goeKernelI_odd (m : ℕ) (x y : ℝ) :
    goeKernelI (2 * m + 1) x y = goeOddI m x y := by
  simp [goeKernelI, goeKernelISmooth_odd, goeOddI_def]

private lemma continuous_deriv_hermiteFunction (k : ℕ) :
    Continuous (deriv (TauCeti.hermiteFunction k)) := by
  have hfun : deriv (TauCeti.hermiteFunction k) = fun t : ℝ ↦
      Real.sqrt ((k : ℝ) / 2) * TauCeti.hermiteFunction (k - 1) t -
        Real.sqrt (((k : ℝ) + 1) / 2) * TauCeti.hermiteFunction (k + 1) t :=
    funext fun t ↦ TauCeti.deriv_hermiteFunction k t
  rw [hfun]
  exact (continuous_const.mul (TauCeti.continuous_hermiteFunction (k - 1))).sub
    (continuous_const.mul (TauCeti.continuous_hermiteFunction (k + 1)))

private lemma continuous_hermiteEps (k : ℕ) : Continuous (hermiteEps k) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_hermiteEps k y).continuousAt

/-- Continuity of `x ↦ goeKernelS N x y`. -/
theorem continuous_goeKernelS_left (N : ℕ) (y : ℝ) :
    Continuous (fun x ↦ goeKernelS N x y) := by
  by_cases hE : Even N
  · obtain ⟨k, rfl⟩ := hE
    simp only [goeKernelS, show Even (k + k) from ⟨k, rfl⟩, ↓reduceIte,
      show (k + k) / 2 = k by omega]
    have hfun : (fun x ↦ goeHermiteS k x y) = fun x ↦ ∑ j ∈ Finset.range k,
        (TauCeti.hermiteFunction (2 * j) x * TauCeti.hermiteFunction (2 * j) y -
          deriv (TauCeti.hermiteFunction (2 * j)) x * hermiteEps (2 * j) y) :=
      funext fun x ↦ goeHermiteS_def k x y
    rw [hfun]
    exact continuous_finsetSum _ fun j _ ↦
      ((TauCeti.continuous_hermiteFunction (2 * j)).mul continuous_const).sub
        ((continuous_deriv_hermiteFunction (2 * j)).mul continuous_const)
  · simp only [goeKernelS, ite_eq_right hE]
    exact continuous_goeOddS_left (N / 2) y

/-- Exact interval-integral representation of `goeKernelISmooth` for all `N : ℕ`. -/
theorem goeKernelISmooth_eq_intervalIntegral (N : ℕ) (x y : ℝ) :
    goeKernelISmooth N x y = ∫ t in y..x, goeKernelS N t y := by
  by_cases hE : Even N
  · obtain ⟨k, rfl⟩ := hE
    simp only [goeKernelISmooth, goeKernelS, show Even (k + k) from ⟨k, rfl⟩, ↓reduceIte,
      show (k + k) / 2 = k by omega]
    exact goeHermiteISmooth_eq_intervalIntegral k x y
  · simp only [goeKernelISmooth, goeKernelS, ite_eq_right hE]
    exact goeOddISmooth_def (N / 2) x y

/-- Joint continuity of `(x, y) ↦ goeKernelS N x y`. -/
theorem continuous_goeKernelS (N : ℕ) :
    Continuous (Function.uncurry (goeKernelS N)) := by
  by_cases hE : Even N
  · obtain ⟨k, rfl⟩ := hE
    have heq : Function.uncurry (goeKernelS (k + k)) = fun p : ℝ × ℝ ↦
        ∑ j ∈ Finset.range k,
          (TauCeti.hermiteFunction (2 * j) p.1 * TauCeti.hermiteFunction (2 * j) p.2 -
            deriv (TauCeti.hermiteFunction (2 * j)) p.1 * hermiteEps (2 * j) p.2) := by
      ext ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, goeKernelS, show Even (k + k) from ⟨k, rfl⟩,
        ↓reduceIte, show (k + k) / 2 = k by omega, goeHermiteS_def]
    rw [heq]
    exact continuous_finsetSum _ fun j _ ↦
      (((TauCeti.continuous_hermiteFunction (2 * j)).comp continuous_fst).mul
        ((TauCeti.continuous_hermiteFunction (2 * j)).comp continuous_snd)).sub
        (((continuous_deriv_hermiteFunction (2 * j)).comp continuous_fst).mul
          ((continuous_hermiteEps (2 * j)).comp continuous_snd))
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hE
    subst hm
    have heq : Function.uncurry (goeKernelS (2 * m + 1)) = fun p : ℝ × ℝ ↦
        (∑ j ∈ Finset.range (2 * m + 1),
          TauCeti.hermiteFunction j p.1 * TauCeti.hermiteFunction j p.2) +
        Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
          TauCeti.hermiteFunction (2 * m) p.1 * hermiteEps (2 * m + 1) p.2 +
        (hermitePsiTotal (2 * m))⁻¹ * TauCeti.hermiteFunction (2 * m) p.1 := by
      ext ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, goeKernelS_odd, goeOddS_def, gueHermiteKernel_def]
    rw [heq]
    refine ((continuous_finsetSum _ fun j _ ↦
      ((TauCeti.continuous_hermiteFunction j).comp continuous_fst).mul
        ((TauCeti.continuous_hermiteFunction j).comp continuous_snd)).add
      ((continuous_const.mul ((TauCeti.continuous_hermiteFunction (2 * m)).comp
        continuous_fst)).mul ((continuous_hermiteEps (2 * m + 1)).comp continuous_snd))).add
      (continuous_const.mul ((TauCeti.continuous_hermiteFunction (2 * m)).comp continuous_fst))

/-- Joint continuity of `(x, y) ↦ goeKernelD N x y`. -/
theorem continuous_goeKernelD (N : ℕ) :
    Continuous (Function.uncurry (goeKernelD N)) := by
  by_cases hE : Even N
  · obtain ⟨k, rfl⟩ := hE
    have heq : Function.uncurry (goeKernelD (k + k)) = fun p : ℝ × ℝ ↦
        ∑ j ∈ Finset.range k,
          (deriv (TauCeti.hermiteFunction (2 * j)) p.1 * TauCeti.hermiteFunction (2 * j) p.2 -
            TauCeti.hermiteFunction (2 * j) p.1 *
              deriv (TauCeti.hermiteFunction (2 * j)) p.2) := by
      ext ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, goeKernelD, show Even (k + k) from ⟨k, rfl⟩,
        ↓reduceIte, show (k + k) / 2 = k by omega, goeHermiteD_def]
    rw [heq]
    exact continuous_finsetSum _ fun j _ ↦
      (((continuous_deriv_hermiteFunction (2 * j)).comp continuous_fst).mul
        ((TauCeti.continuous_hermiteFunction (2 * j)).comp continuous_snd)).sub
        (((TauCeti.continuous_hermiteFunction (2 * j)).comp continuous_fst).mul
          ((continuous_deriv_hermiteFunction (2 * j)).comp continuous_snd))
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hE
    subst hm
    have heq : Function.uncurry (goeKernelD (2 * m + 1)) = fun p : ℝ × ℝ ↦
        -(∑ j ∈ Finset.range (2 * m + 1),
          TauCeti.hermiteFunction j p.1 * deriv (TauCeti.hermiteFunction j) p.2) -
        Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
          TauCeti.hermiteFunction (2 * m) p.1 * TauCeti.hermiteFunction (2 * m + 1) p.2 := by
      ext ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, goeKernelD_odd, goeOddD_def]
    rw [heq]
    refine (continuous_finsetSum _ fun j _ ↦
      ((TauCeti.continuous_hermiteFunction j).comp continuous_fst).mul
        ((continuous_deriv_hermiteFunction j).comp continuous_snd)).neg.sub
      ((continuous_const.mul ((TauCeti.continuous_hermiteFunction (2 * m)).comp
        continuous_fst)).mul ((TauCeti.continuous_hermiteFunction (2 * m + 1)).comp
          continuous_snd))

/-- Joint continuity of `(x, y) ↦ goeKernelISmooth N x y`. -/
theorem continuous_goeKernelISmooth (N : ℕ) :
    Continuous (Function.uncurry (goeKernelISmooth N)) := by
  by_cases hE : Even N
  · obtain ⟨k, rfl⟩ := hE
    have heq : Function.uncurry (goeKernelISmooth (k + k)) = fun p : ℝ × ℝ ↦
        ∑ j ∈ Finset.range k,
          (hermiteEps (2 * j) p.1 * TauCeti.hermiteFunction (2 * j) p.2 -
            TauCeti.hermiteFunction (2 * j) p.1 * hermiteEps (2 * j) p.2) := by
      ext ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, goeKernelISmooth, show Even (k + k) from ⟨k, rfl⟩,
        ↓reduceIte, show (k + k) / 2 = k by omega, goeHermiteISmooth_def]
    rw [heq]
    exact continuous_finsetSum _ fun j _ ↦
      (((continuous_hermiteEps (2 * j)).comp continuous_fst).mul
        ((TauCeti.continuous_hermiteFunction (2 * j)).comp continuous_snd)).sub
        (((TauCeti.continuous_hermiteFunction (2 * j)).comp continuous_fst).mul
          ((continuous_hermiteEps (2 * j)).comp continuous_snd))
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hE
    subst hm
    let F : ℝ → ℝ → ℝ := fun y t ↦
      (∑ j ∈ Finset.range (2 * m + 1),
        hermiteEps j t * TauCeti.hermiteFunction j y) +
      (Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * hermiteEps (2 * m + 1) y +
        (hermitePsiTotal (2 * m))⁻¹) * hermiteEps (2 * m) t
    have hF_deriv : ∀ y t : ℝ, HasDerivAt (F y) (goeOddS m t y) t := fun y t ↦ by
      have hs : HasDerivAt (fun u ↦ ∑ j ∈ Finset.range (2 * m + 1),
          hermiteEps j u * TauCeti.hermiteFunction j y)
          (∑ j ∈ Finset.range (2 * m + 1),
            TauCeti.hermiteFunction j t * TauCeti.hermiteFunction j y) t :=
        HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_hermiteEps j t).mul_const _
      have hr : HasDerivAt (fun u ↦
          (Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * hermiteEps (2 * m + 1) y +
            (hermitePsiTotal (2 * m))⁻¹) * hermiteEps (2 * m) u)
          ((Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * hermiteEps (2 * m + 1) y +
            (hermitePsiTotal (2 * m))⁻¹) * TauCeti.hermiteFunction (2 * m) t) t :=
        (hasDerivAt_hermiteEps (2 * m) t).const_mul _
      refine (hs.fun_add hr).congr_deriv ?_
      simp only [goeOddS_def, gueHermiteKernel_def]; ring
    have heq : Function.uncurry (goeKernelISmooth (2 * m + 1)) = fun p : ℝ × ℝ ↦
        (∑ j ∈ Finset.range (2 * m + 1),
          (hermiteEps j p.1 - hermiteEps j p.2) * TauCeti.hermiteFunction j p.2) +
        (Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * hermiteEps (2 * m + 1) p.2 +
          (hermitePsiTotal (2 * m))⁻¹) *
          (hermiteEps (2 * m) p.1 - hermiteEps (2 * m) p.2) := by
      ext ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, goeKernelISmooth_odd, goeOddISmooth_def]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hF_deriv y t) ((continuous_goeOddS_left m y).intervalIntegrable y x)
      rw [hftc]
      simp only [F]
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← mul_sub]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq]
    refine (continuous_finsetSum _ fun j _ ↦
      (((continuous_hermiteEps j).comp continuous_fst).sub
        ((continuous_hermiteEps j).comp continuous_snd)).mul
        ((TauCeti.continuous_hermiteFunction j).comp continuous_snd)).add ?_
    exact (((continuous_const.mul ((continuous_hermiteEps (2 * m + 1)).comp continuous_snd)).add
      continuous_const).mul (((continuous_hermiteEps (2 * m)).comp continuous_fst).sub
        ((continuous_hermiteEps (2 * m)).comp continuous_snd)))

/-- Bulk-rescaled `(1, 1)` GOE kernel entry. -/
def rescaledGoeS (N : ℕ) (u s t : ℝ) : ℝ :=
  (goeBulkAlpha N u)⁻¹ * goeKernelS N (goeBulkCoord N u s) (goeBulkCoord N u t)

/-- Bulk-rescaled `(1, 2)` GOE kernel entry. -/
def rescaledGoeD (N : ℕ) (u s t : ℝ) : ℝ :=
  (goeBulkAlpha N u)⁻¹ ^ 2 * goeKernelD N (goeBulkCoord N u s) (goeBulkCoord N u t)

/-- Bulk-rescaled smooth `(2, 1)` GOE kernel entry. -/
def rescaledGoeISmooth (N : ℕ) (u s t : ℝ) : ℝ :=
  goeKernelISmooth N (goeBulkCoord N u s) (goeBulkCoord N u t)

/-- Bulk-rescaled full `(2, 1)` GOE kernel entry. -/
def rescaledGoeI (N : ℕ) (u s t : ℝ) : ℝ :=
  goeKernelI N (goeBulkCoord N u s) (goeBulkCoord N u t)

/-- Bulk-rescaled `-∂_t K_N` GUE derivative kernel. -/
def rescaledGueBulkKernelDerivSnd (N : ℕ) (u s t : ℝ) : ℝ :=
  -(goeBulkAlpha N u)⁻¹ ^ 2 *
    hermiteKernelDerivSnd N (goeBulkCoord N u s) (goeBulkCoord N u t)

theorem rescaledGoeS_def (N : ℕ) (u s t : ℝ) :
    rescaledGoeS N u s t =
      (goeBulkAlpha N u)⁻¹ * goeKernelS N (goeBulkCoord N u s) (goeBulkCoord N u t) := rfl

theorem rescaledGoeD_def (N : ℕ) (u s t : ℝ) :
    rescaledGoeD N u s t =
      (goeBulkAlpha N u)⁻¹ ^ 2 * goeKernelD N (goeBulkCoord N u s) (goeBulkCoord N u t) := rfl

theorem rescaledGoeISmooth_def (N : ℕ) (u s t : ℝ) :
    rescaledGoeISmooth N u s t =
      goeKernelISmooth N (goeBulkCoord N u s) (goeBulkCoord N u t) := rfl

theorem rescaledGoeI_def (N : ℕ) (u s t : ℝ) :
    rescaledGoeI N u s t =
      goeKernelI N (goeBulkCoord N u s) (goeBulkCoord N u t) := rfl

@[simp] theorem rescaledGoeS_zero_N (u s t : ℝ) : rescaledGoeS 0 u s t = 0 := by
  simp [rescaledGoeS_def]

@[simp] theorem rescaledGoeISmooth_self (N : ℕ) (u s : ℝ) :
    rescaledGoeISmooth N u s s = 0 := by
  simp [rescaledGoeISmooth_def, goeKernelISmooth_eq_intervalIntegral]

@[simp] theorem rescaledGoeI_self (N : ℕ) (u s : ℝ) :
    rescaledGoeI N u s s = 0 := by
  simp [rescaledGoeI_def, goeKernelI, goeKernelISmooth_eq_intervalIntegral, skewSign_def]

private lemma tendstoUniformlyOn_cube_of_le {a₀ b₀ R : ℝ}
    {F : ℕ → ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (h : a₀ ≤ b₀ → TendstoUniformlyOn
      (fun n (q : ℝ × ℝ × ℝ) ↦ F n q.1 q.2.1 q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦ G q.2.1 q.2.2)
      atTop (Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R))) :
    TendstoUniformlyOn
      (fun n (q : ℝ × ℝ × ℝ) ↦ F n q.1 q.2.1 q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦ G q.2.1 q.2.2)
      atTop (Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) := by
  by_cases hab : a₀ ≤ b₀
  · exact h hab
  · have hemp : Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R) = ∅ := by ext q; simp [hab]
    rw [hemp]; exact tendstoUniformlyOn_empty

/-- When `goeBulkAlpha N u > 0`, `rescaledGoeI` splits cleanly into
`rescaledGoeISmooth - skewSign`. -/
theorem rescaledGoeI_eq_sub_skewSign {N : ℕ} {u : ℝ} (hα : 0 < goeBulkAlpha N u) (s t : ℝ) :
    rescaledGoeI N u s t = rescaledGoeISmooth N u s t - skewSign (s - t) := by
  rw [rescaledGoeI_def, goeKernelI, rescaledGoeISmooth_def]
  congr 1
  have hdiff : goeBulkCoord N u s - goeBulkCoord N u t = (s - t) / goeBulkAlpha N u := by
    simp only [goeBulkCoord_def]; ring
  rw [hdiff]
  simp only [skewSign_def, div_pos_iff_of_pos_right hα, div_lt_iff₀ hα, zero_mul]

/-- Integral representation of `rescaledGoeISmooth` on `[t, s]`. -/
theorem rescaledGoeISmooth_eq_intervalIntegral {N : ℕ} {u : ℝ} (hα : 0 < goeBulkAlpha N u)
    (s t : ℝ) :
    rescaledGoeISmooth N u s t = ∫ r in t..s, rescaledGoeS N u r t := by
  rw [rescaledGoeISmooth_def, goeKernelISmooth_eq_intervalIntegral]
  have hsub :
      ∫ r in t..s,
        goeKernelS N ((goeBulkAlpha N u)⁻¹ * r + Real.sqrt ((N : ℝ) / 2) * u)
          (goeBulkCoord N u t) =
      (goeBulkAlpha N u)⁻¹⁻¹ •
        ∫ z in (goeBulkAlpha N u)⁻¹ * t + Real.sqrt ((N : ℝ) / 2) * u..
          (goeBulkAlpha N u)⁻¹ * s + Real.sqrt ((N : ℝ) / 2) * u,
          goeKernelS N z (goeBulkCoord N u t) :=
    intervalIntegral.integral_comp_mul_add
      (fun z ↦ goeKernelS N z (goeBulkCoord N u t))
      (inv_ne_zero hα.ne') (Real.sqrt ((N : ℝ) / 2) * u)
  have hL : (fun r ↦ goeKernelS N ((goeBulkAlpha N u)⁻¹ * r + Real.sqrt ((N : ℝ) / 2) * u)
      (goeBulkCoord N u t)) = fun r ↦ goeKernelS N (goeBulkCoord N u r) (goeBulkCoord N u t) :=
    funext fun r ↦ by congr 1; simp only [goeBulkCoord_def]; ring
  rw [hL] at hsub
  have hpt : (fun r ↦ rescaledGoeS N u r t) = fun r ↦
      (goeBulkAlpha N u)⁻¹ * goeKernelS N (goeBulkCoord N u r) (goeBulkCoord N u t) := rfl
  rw [hpt, intervalIntegral.integral_const_mul, hsub, inv_inv, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  congr 1 <;> simp only [goeBulkCoord_def, div_eq_inv_mul, add_comm]

/-! ### Part 2: `goeSineD` Lipschitz bound and GUE derivative kernel convergence -/

private lemma goeSineD_eq_integral (s t : ℝ) :
    goeSineD s t = -∫ r in (-1 / 2 : ℝ)..(1 / 2),
      (2 * Real.pi * r) * Real.sin (2 * Real.pi * (s - t) * r) := by
  by_cases hst : s = t
  · subst hst; simp [goeSineD_self]
  · set w : ℝ := s - t
    have hw : w ≠ 0 := sub_ne_zero.mpr hst
    set c : ℝ := 2 * Real.pi * w
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hw
    let F : ℝ → ℝ := fun r ↦
      -(r / w) * Real.cos (c * r) + Real.sin (c * r) / (2 * Real.pi * w ^ 2)
    have hderiv : ∀ r ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt F ((2 * Real.pi * r) * Real.sin (c * r)) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x / w)) (-(1 / w)) r :=
        ((hasDerivAt_id r).div_const w).fun_neg.congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos (c * x)) (-Real.sin (c * r) * c) r := by
        have hx : HasDerivAt (fun x : ℝ ↦ c * x) c r := by
          simpa using (hasDerivAt_id r).const_mul c
        exact (Real.hasDerivAt_cos (c * r)).comp r hx
      have h3 : HasDerivAt (fun x : ℝ ↦ Real.sin (c * x) / (2 * Real.pi * w ^ 2))
          (Real.cos (c * r) * c / (2 * Real.pi * w ^ 2)) r := by
        have hx : HasDerivAt (fun x : ℝ ↦ c * x) c r := by
          simpa using (hasDerivAt_id r).const_mul c
        exact ((Real.hasDerivAt_sin (c * r)).comp r hx).div_const _
      refine ((h1.mul h2).add h3).congr_deriv ?_
      simp only [c]
      field_simp [Real.pi_ne_zero, hw]
      ring
    have hint : IntervalIntegrable (fun r : ℝ ↦ (2 * Real.pi * r) * Real.sin (c * r))
        volume (-1 / 2 : ℝ) (1 / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hftc, goeSineD_of_ne hst]
    have h1 : c * (1 / 2 : ℝ) = Real.pi * (s - t) := by simp only [c, w]; ring
    have h2 : c * (-1 / 2 : ℝ) = -(Real.pi * (s - t)) := by simp only [c, w]; ring
    dsimp only [F]
    rw [h1, h2, Real.cos_neg, Real.sin_neg]
    dsimp only [w]
    field_simp [Real.pi_ne_zero, hw]
    ring

/-- Global Lipschitz bound `|goeSineD s t₁ - goeSineD s t₂| ≤ π^2 * |t₁ - t₂|`. -/
theorem abs_goeSineD_sub_le (s t₁ t₂ : ℝ) :
    |goeSineD s t₁ - goeSineD s t₂| ≤ Real.pi ^ 2 * |t₁ - t₂| := by
  rw [goeSineD_eq_integral s t₁, goeSineD_eq_integral s t₂, neg_sub_neg]
  have hcont1 :
      Continuous (fun r : ℝ ↦ (2 * Real.pi * r) * Real.sin (2 * Real.pi * (s - t₁) * r)) := by
    fun_prop
  have hcont2 :
      Continuous (fun r : ℝ ↦ (2 * Real.pi * r) * Real.sin (2 * Real.pi * (s - t₂) * r)) := by
    fun_prop
  rw [← intervalIntegral.integral_sub
    (hcont2.intervalIntegrable _ _) (hcont1.intervalIntegrable _ _)]
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-1 / 2 : ℝ)) (b := (1 / 2))
    (f := fun r ↦ (2 * Real.pi * r) * Real.sin (2 * Real.pi * (s - t₂) * r) -
      (2 * Real.pi * r) * Real.sin (2 * Real.pi * (s - t₁) * r))
    (C := Real.pi ^ 2 * |t₁ - t₂|) fun r hr ↦ by
    rw [Set.uIoc_of_le hle] at hr
    have hrabs : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hsin :=
      Real.abs_sin_sub_sin_le (2 * Real.pi * (s - t₂) * r) (2 * Real.pi * (s - t₁) * r)
    have harg : |2 * Real.pi * (s - t₂) * r - 2 * Real.pi * (s - t₁) * r| =
        2 * Real.pi * |t₁ - t₂| * |r| := by
      rw [show 2 * Real.pi * (s - t₂) * r - 2 * Real.pi * (s - t₁) * r =
        2 * Real.pi * (t₁ - t₂) * r by ring, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [harg] at hsin
    calc 2 * Real.pi * |r| * |Real.sin (2 * Real.pi * (s - t₂) * r) -
            Real.sin (2 * Real.pi * (s - t₁) * r)|
        ≤ 2 * Real.pi * |r| * (2 * Real.pi * |t₁ - t₂| * |r|) := by gcongr
      _ = 4 * Real.pi ^ 2 * |t₁ - t₂| * (|r| * |r|) := by ring
      _ ≤ 4 * Real.pi ^ 2 * |t₁ - t₂| * ((1 / 2 : ℝ) * (1 / 2)) := by gcongr
      _ = Real.pi ^ 2 * |t₁ - t₂| := by ring
  rw [Real.norm_eq_abs] at hnorm
  rwa [show |(1 / 2 : ℝ) - -1 / 2| = 1 by norm_num, mul_one] at hnorm

private lemma hasDerivAt_rescaledGueBulkKernel_snd (N : ℕ) (u s y : ℝ) :
    HasDerivAt (rescaledGueBulkKernel N u s) (-rescaledGueBulkKernelDerivSnd N u s y) y := by
  have hc : HasDerivAt (goeBulkCoord N u) (goeBulkAlpha N u)⁻¹ y := by
    rw [show goeBulkCoord N u = fun z : ℝ ↦
        Real.sqrt ((N : ℝ) / 2) * u + z * (goeBulkAlpha N u)⁻¹ from
      funext fun z ↦ by rw [goeBulkCoord_def, div_eq_mul_inv z]]
    simpa using ((hasDerivAt_id' y).mul_const (goeBulkAlpha N u)⁻¹).const_add
      (Real.sqrt ((N : ℝ) / 2) * u)
  have hmul := ((hasDerivAt_hermiteKernel_snd_exact N
    (goeBulkCoord N u s) (goeBulkCoord N u y)).comp y hc).const_mul (goeBulkAlpha N u)⁻¹
  have heq : rescaledGueBulkKernel N u s =
      fun z : ℝ ↦ (goeBulkAlpha N u)⁻¹ *
        ((fun w ↦ hermiteKernel N (goeBulkCoord N u s) w) ∘ goeBulkCoord N u) z :=
    funext fun z ↦ rescaledGueBulkKernel_eq_inv_alpha_mul N u s z
  rw [heq]
  refine hmul.congr_deriv ?_
  simp only [rescaledGueBulkKernelDerivSnd]; ring

private lemma abs_deriv_rescaledGueBulkKernelDerivSnd_le {N : ℕ} {u s y M_diag : ℝ}
    (_hN : 1 ≤ N) (hρ_pos : 0 < stdSemicircleDensity u)
    (_hx_abs : |goeBulkCoord N u s / Real.sqrt (2 * (N : ℝ))| ≤ 1)
    (hy_abs : |goeBulkCoord N u y / Real.sqrt (2 * (N : ℝ))| ≤ 1)
    (hKx : hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u s) ≤
      M_diag * Real.sqrt (N : ℝ))
    (hKy : hermiteKernel N (goeBulkCoord N u y) (goeBulkCoord N u y) ≤
      M_diag * Real.sqrt (N : ℝ)) :
    HasDerivAt (rescaledGueBulkKernelDerivSnd N u s)
      (-(goeBulkAlpha N u)⁻¹ ^ 3 *
        ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j (goeBulkCoord N u s) *
          ((goeBulkCoord N u y ^ 2 - (2 * (j : ℝ) + 1)) *
            TauCeti.hermiteFunction j (goeBulkCoord N u y))) y ∧
    |-(goeBulkAlpha N u)⁻¹ ^ 3 *
        ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j (goeBulkCoord N u s) *
          ((goeBulkCoord N u y ^ 2 - (2 * (j : ℝ) + 1)) *
            TauCeti.hermiteFunction j (goeBulkCoord N u y))| ≤
      M_diag / (Real.sqrt 2 * stdSemicircleDensity u ^ 3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsq2N_pos : 0 < Real.sqrt (2 * (N : ℝ)) := by positivity
  have hα_pos : 0 < goeBulkAlpha N u := by simp only [goeBulkAlpha_def]; positivity
  have hc : HasDerivAt (goeBulkCoord N u) (goeBulkAlpha N u)⁻¹ y := by
    rw [show goeBulkCoord N u = fun z : ℝ ↦
        Real.sqrt ((N : ℝ) / 2) * u + z * (goeBulkAlpha N u)⁻¹ from
      funext fun z ↦ by rw [goeBulkCoord_def, div_eq_mul_inv z]]
    simpa using ((hasDerivAt_id' y).mul_const (goeBulkAlpha N u)⁻¹).const_add
      (Real.sqrt ((N : ℝ) / 2) * u)
  have hsum_d : HasDerivAt (fun z : ℝ ↦ hermiteKernelDerivSnd N (goeBulkCoord N u s) z)
      (∑ j ∈ Finset.range N, TauCeti.hermiteFunction j (goeBulkCoord N u s) *
        ((goeBulkCoord N u y ^ 2 - (2 * (j : ℝ) + 1)) *
          TauCeti.hermiteFunction j (goeBulkCoord N u y))) (goeBulkCoord N u y) := by
    have hfun : (fun z : ℝ ↦ hermiteKernelDerivSnd N (goeBulkCoord N u s) z) =
        fun z : ℝ ↦ ∑ j ∈ Finset.range N,
          TauCeti.hermiteFunction j (goeBulkCoord N u s) *
            deriv (TauCeti.hermiteFunction j) z :=
      funext fun z ↦ rfl
    rw [hfun]
    exact HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_deriv_hermiteFunction_eq_ode j (goeBulkCoord N u y)).const_mul _
  have hcomp := (hsum_d.comp y hc).const_mul (-(goeBulkAlpha N u)⁻¹ ^ 2)
  have heq : rescaledGueBulkKernelDerivSnd N u s = fun z : ℝ ↦
      -(goeBulkAlpha N u)⁻¹ ^ 2 *
        ((fun w ↦ hermiteKernelDerivSnd N (goeBulkCoord N u s) w) ∘ goeBulkCoord N u) z :=
    funext fun z ↦ rfl
  rw [heq]
  refine ⟨hcomp.congr_deriv (by ring), ?_⟩
  have hKnn : ∀ z : ℝ, 0 ≤ hermiteKernel N z z := fun z ↦ by
    rw [hermiteKernel_def]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hMnn : 0 ≤ M_diag := by
    have h1 := hKnn (goeBulkCoord N u s)
    have h2 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    nlinarith
  have hy2_le : goeBulkCoord N u y ^ 2 ≤ 2 * (N : ℝ) := by
    have h1 : |goeBulkCoord N u y| ≤ Real.sqrt (2 * (N : ℝ)) := by
      rw [abs_div, abs_of_pos hsq2N_pos] at hy_abs
      exact (div_le_one hsq2N_pos).mp hy_abs
    calc goeBulkCoord N u y ^ 2 = |goeBulkCoord N u y| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (2 * (N : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 2 * (N : ℝ) := Real.sq_sqrt (by positivity)
  have hweight_le : ∀ j ∈ Finset.range N,
      |goeBulkCoord N u y ^ 2 - (2 * (j : ℝ) + 1)| ≤ 2 * (N : ℝ) := fun j hj ↦ by
    have hjN : (j : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (goeBulkCoord N u y), Nat.cast_nonneg (α := ℝ) j]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun j ↦ |TauCeti.hermiteFunction j (goeBulkCoord N u s)|)
    (fun j ↦ (2 * (N : ℝ)) * |TauCeti.hermiteFunction j (goeBulkCoord N u y)|)
  have hsum_abs : |∑ j ∈ Finset.range N, TauCeti.hermiteFunction j (goeBulkCoord N u s) *
        ((goeBulkCoord N u y ^ 2 - (2 * (j : ℝ) + 1)) *
          TauCeti.hermiteFunction j (goeBulkCoord N u y))| ≤
      ∑ j ∈ Finset.range N, |TauCeti.hermiteFunction j (goeBulkCoord N u s)| *
        ((2 * (N : ℝ)) * |TauCeti.hermiteFunction j (goeBulkCoord N u y)|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hweight_le j hj) (abs_nonneg _)) (abs_nonneg _)
  have hfx : ∑ j ∈ Finset.range N, |TauCeti.hermiteFunction j (goeBulkCoord N u s)| ^ 2 =
      hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u s) := by
    rw [hermiteKernel_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq_abs, sq]
  have hfy : ∑ j ∈ Finset.range N,
        ((2 * (N : ℝ)) * |TauCeti.hermiteFunction j (goeBulkCoord N u y)|) ^ 2 =
      (2 * (N : ℝ)) ^ 2 * hermiteKernel N (goeBulkCoord N u y) (goeBulkCoord N u y) := by
    rw [hermiteKernel_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, sq_abs]; ring
  rw [hfx, hfy] at hcs
  have hsq : |∑ j ∈ Finset.range N, TauCeti.hermiteFunction j (goeBulkCoord N u s) *
        ((goeBulkCoord N u y ^ 2 - (2 * (j : ℝ) + 1)) *
          TauCeti.hermiteFunction j (goeBulkCoord N u y))| ^ 2 ≤
      (2 * (N : ℝ) * M_diag * Real.sqrt (N : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
    have h2 : hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u s) *
        ((2 * (N : ℝ)) ^ 2 * hermiteKernel N (goeBulkCoord N u y) (goeBulkCoord N u y)) ≤
        (M_diag * Real.sqrt (N : ℝ)) * ((2 * (N : ℝ)) ^ 2 * (M_diag * Real.sqrt (N : ℝ))) :=
      mul_le_mul hKx (mul_le_mul_of_nonneg_left hKy (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (hKnn _)) (by positivity)
    have h3 : (M_diag * Real.sqrt (N : ℝ)) *
        ((2 * (N : ℝ)) ^ 2 * (M_diag * Real.sqrt (N : ℝ))) =
        (2 * (N : ℝ) * M_diag * Real.sqrt (N : ℝ)) ^ 2 := by ring
    exact (h1.trans hcs).trans (h2.trans_eq h3)
  have hsum_bd := le_of_sq_le_sq hsq (by positivity)
  rw [abs_mul, abs_neg, abs_pow, abs_inv, abs_of_pos hα_pos]
  calc (goeBulkAlpha N u)⁻¹ ^ 3 *
        |∑ j ∈ Finset.range N, TauCeti.hermiteFunction j (goeBulkCoord N u s) *
          ((goeBulkCoord N u y ^ 2 - (2 * (j : ℝ) + 1)) *
            TauCeti.hermiteFunction j (goeBulkCoord N u y))|
      ≤ (goeBulkAlpha N u)⁻¹ ^ 3 * (2 * (N : ℝ) * M_diag * Real.sqrt (N : ℝ)) := by gcongr
    _ = M_diag / (Real.sqrt 2 * stdSemicircleDensity u ^ 3) := by
        rw [goeBulkAlpha_def]
        have hsq2N : Real.sqrt (2 * (N : ℝ)) ^ 3 =
            2 * (N : ℝ) * Real.sqrt 2 * Real.sqrt (N : ℝ) := by
          rw [pow_succ, Real.sq_sqrt (by positivity), Real.sqrt_mul two_pos.le]; ring
        have hsq2N_ne : Real.sqrt (2 * (N : ℝ)) ≠ 0 := hsq2N_pos.ne'
        have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
        rw [inv_pow, mul_pow, hsq2N]
        field_simp [hρ_pos.ne', hsq2_ne, hsqN_ne, hNpos.ne']

/-- Uniform bulk convergence of `rescaledGueBulkKernelDerivSnd (n + 1) u s t` to `goeSineD s t`
jointly over `u ∈ Icc a₀ b₀ ⊂ (-2, 2)` and `s, t ∈ Icc (-R) R`. -/
theorem tendstoUniformlyOn_rescaledGueBulkKernelDerivSnd {a₀ b₀ R : ℝ}
    (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hR : 0 < R) :
    TendstoUniformlyOn
      (fun n (q : ℝ × ℝ × ℝ) ↦ rescaledGueBulkKernelDerivSnd (n + 1) q.1 q.2.1 q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦ goeSineD q.2.1 q.2.2)
      atTop (Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) := by
  refine tendstoUniformlyOn_cube_of_le fun hab ↦ ?_
  set R' : ℝ := R + 1
  have hR' : 0 < R' := by linarith
  set M₀ : ℝ := max |a₀| |b₀|
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg a₀) (le_max_left _ _)
  have hM₀_lt : M₀ < 2 :=
    max_lt (abs_lt.mpr ⟨ha₀, by linarith⟩) (abs_lt.mpr ⟨by linarith, hb₀⟩)
  have hu_abs : ∀ u ∈ Icc a₀ b₀, |u| ≤ M₀ := fun u hu ↦
    abs_le.mpr ⟨by linarith [(abs_le.mp (le_max_left |a₀| |b₀|)).1, hu.1],
      by linarith [(abs_le.mp (le_max_right |a₀| |b₀|)).2, hu.2]⟩
  have hρ_min_pos : 0 < stdSemicircleDensity M₀ :=
    stdSemicircleDensity_pos_iff.mpr ⟨by linarith, hM₀_lt⟩
  set ρ_min : ℝ := stdSemicircleDensity M₀
  have hρ_ge : ∀ u ∈ Icc a₀ b₀, ρ_min ≤ stdSemicircleDensity u := fun u hu ↦ by
    dsimp only [ρ_min]
    rw [stdSemicircleDensity_def, stdSemicircleDensity_def]
    have hsq : u ^ 2 ≤ M₀ ^ 2 := by
      rw [← sq_abs u, ← sq_abs M₀, abs_of_nonneg hM₀_nn]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu_abs u hu) 2
    gcongr
  set δx : ℝ := (1 - M₀ / 2) / 2
  have hδx0 : 0 < δx := by simp only [δx]; linarith
  have hδx1 : δx < 1 := by simp only [δx]; linarith
  obtain ⟨Cd, hCd, Nd, _, hdiag⟩ := exists_abs_hermiteKernel_diag_sub_semicircle_le hδx0 hδx1
  set M_diag : ℝ := 2 / Real.pi + Cd
  have hM_diag_pos : 0 < M_diag := by positivity
  set M₂ : ℝ := M_diag / (Real.sqrt 2 * ρ_min ^ 3) + Real.pi ^ 2
  have hM₂_pos : 0 < M₂ := by positivity
  have hunif_S := tendstoUniformlyOn_rescaledGueBulkKernel_uniform ha₀ hb₀ hR'
  rw [Metric.tendstoUniformlyOn_iff] at hunif_S ⊢
  intro ε hε
  set h : ℝ := min 1 (ε / (4 * M₂))
  have hh_pos : 0 < h := lt_min one_pos (by positivity)
  have hh_le1 : h ≤ 1 := min_le_left _ _
  have hh_M2 : M₂ * h ≤ ε / 4 := by
    calc M₂ * h ≤ M₂ * (ε / (4 * M₂)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hM₂_pos.le
      _ = ε / 4 := by field_simp [hM₂_pos.ne']
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * R' / (ρ_min * δx))
  have hS_ev := hunif_S (ε * h / 4) (by positivity)
  rw [Filter.eventually_atTop] at hS_ev
  obtain ⟨Ns, hNs⟩ := hS_ev
  refine Filter.eventually_atTop.mpr ⟨max (max Nd N₁) Ns, fun n hn ⟨u, s, t⟩ ⟨hu, hs, ht⟩ ↦ ?_⟩
  let N : ℕ := n + 1
  have hN_ge_Nd : Nd ≤ N := by
    have : Nd ≤ n := le_trans ((le_max_left Nd N₁).trans (le_max_left _ _)) hn; omega
  have hN_ge_N1 : N₁ ≤ N := by
    have : N₁ ≤ n := le_trans ((le_max_right Nd N₁).trans (le_max_left _ _)) hn; omega
  have hn_ge_Ns : Ns ≤ n := le_trans (le_max_right _ _) hn
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hρ_pos : 0 < stdSemicircleDensity u := lt_of_lt_of_le hρ_min_pos (hρ_ge u hu)
  have hρ_lb : ρ_min ≤ stdSemicircleDensity u := hρ_ge u hu
  have hratio_eq : ∀ z : ℝ, goeBulkCoord N u z / Real.sqrt (2 * (N : ℝ)) =
      u / 2 + z / (2 * (N : ℝ) * stdSemicircleDensity u) := fun z ↦ by
    simp only [goeBulkCoord_def, goeBulkAlpha_def, add_div]
    congr 1
    · rw [Real.sqrt_div hNpos.le, Real.sqrt_mul two_pos.le]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      calc Real.sqrt (N : ℝ) / Real.sqrt 2 * u / (Real.sqrt 2 * Real.sqrt (N : ℝ))
          = u / (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt (N : ℝ) / Real.sqrt (N : ℝ)) := by
            field_simp [hs2_ne, hsN_ne]
        _ = u / 2 := by rw [hs2, div_self hsN_ne, mul_one]
    · rw [div_div, show Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u *
        Real.sqrt (2 * (N : ℝ)) =
        (Real.sqrt (2 * (N : ℝ))) ^ 2 * stdSemicircleDensity u by ring,
        Real.sq_sqrt (by positivity)]
  have hbulk_mem : ∀ z ∈ Icc (-R') R',
      |goeBulkCoord N u z / Real.sqrt (2 * (N : ℝ))| ≤ 1 - δx := fun z hz ↦ by
    have hN_gt : 2 * R' / (ρ_min * δx) < (N : ℝ) :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast hN_ge_N1)
    have h1 : 2 * R' < (N : ℝ) * (ρ_min * δx) := (div_lt_iff₀ (by positivity)).mp hN_gt
    have hz' : |z| ≤ R' := abs_le.mpr hz
    have h1' : 2 * R' < (N : ℝ) * (stdSemicircleDensity u * δx) :=
      lt_of_lt_of_le h1 (by gcongr)
    have hshift : |z / (2 * (N : ℝ) * stdSemicircleDensity u)| ≤ δx / 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) * stdSemicircleDensity u),
        div_le_iff₀ (by positivity)]
      nlinarith
    have hu_half : |u / 2| ≤ M₀ / 2 := by
      rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right (hu_abs u hu) (by norm_num)
    rw [hratio_eq z]
    calc _ ≤ |u / 2| + |z / (2 * (N : ℝ) * stdSemicircleDensity u)| := abs_add_le _ _
      _ ≤ M₀ / 2 + δx / 2 := add_le_add hu_half hshift
      _ ≤ M₀ / 2 + δx := by linarith
      _ = 1 - δx := by simp only [δx]; ring
  have hKdiag_le : ∀ z ∈ Icc (-R') R',
      hermiteKernel N (goeBulkCoord N u z) (goeBulkCoord N u z) ≤ M_diag * Real.sqrt (N : ℝ) :=
    fun z hz ↦ by
      have hN1 : 1 ≤ N := by omega
      have hbd := hdiag N hN_ge_Nd (goeBulkCoord N u z) (hbulk_mem z hz)
      have hsem_le : stdSemicircleDensity (goeBulkCoord N u z / Real.sqrt ((N : ℝ) / 2)) ≤
          1 / Real.pi := by
        simpa [one_div] using stdSemicircleDensity_le_inv_pi _
      have hmain : Real.sqrt (2 * (N : ℝ)) *
          stdSemicircleDensity (goeBulkCoord N u z / Real.sqrt ((N : ℝ) / 2)) ≤
          (2 / Real.pi) * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_mul two_pos.le]
        have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        calc Real.sqrt 2 * Real.sqrt (N : ℝ) *
              stdSemicircleDensity (goeBulkCoord N u z / Real.sqrt ((N : ℝ) / 2))
            ≤ 2 * Real.sqrt (N : ℝ) * (1 / Real.pi) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)) hsem_le
                (stdSemicircleDensity_nonneg _) (by positivity)
          _ = (2 / Real.pi) * Real.sqrt (N : ℝ) := by ring
      have herr : Cd / Real.sqrt (N : ℝ) ≤ Cd * Real.sqrt (N : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hNpos), mul_assoc, Real.mul_self_sqrt hNpos.le]
        exact le_mul_of_one_le_right hCd.le (by exact_mod_cast hN1)
      have hab' := (abs_le.mp hbd).2
      have hM : M_diag * Real.sqrt (N : ℝ) =
          (2 / Real.pi) * Real.sqrt (N : ℝ) + Cd * Real.sqrt (N : ℝ) := by
        simp only [M_diag]; ring
      linarith
  have hs' : s ∈ Icc (-R') R' := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht' : t ∈ Icc (-R') R' := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hth' : t + h ∈ Icc (-R') R' := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let g : ℝ → ℝ := fun y ↦ rescaledGueBulkKernel N u s y - goeSineS s y
  let g' : ℝ → ℝ := fun y ↦ -rescaledGueBulkKernelDerivSnd N u s y + goeSineD s y
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (g' y) y := fun y ↦
    ((hasDerivAt_rescaledGueBulkKernel_snd N u s y).fun_sub
      (hasDerivAt_goeSineS_right s y)).congr_deriv (by simp [g'])
  have hg_cont : ContinuousOn g (Icc t (t + h)) := fun y _ ↦
    (hg_deriv y).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g'
    (by linarith : t < t + h) hg_cont (fun y _ ↦ hg_deriv y)
  have hξ_in : ξ ∈ Icc (-R') R' :=
    ⟨by linarith [ht.1, hξ_mem.1], by linarith [ht.2, hξ_mem.2]⟩
  have hS_t := hNs n hn_ge_Ns (u, s, t) ⟨hu, hs', ht'⟩
  have hS_th := hNs n hn_ge_Ns (u, s, t + h) ⟨hu, hs', hth'⟩
  rw [Real.dist_eq, goeSineS_def] at hS_t hS_th
  dsimp only at hS_t hS_th
  rw [abs_sub_comm] at hS_t hS_th
  have hg_t : |g t| < ε * h / 4 := hS_t
  have hg_th : |g (t + h)| < ε * h / 4 := hS_th
  have hslope_bd : |g' ξ| < ε / 2 := by
    rw [hξ_eq, show t + h - t = h by ring, abs_div, abs_of_pos hh_pos]
    calc |g (t + h) - g t| / h ≤ (|g (t + h)| + |g t|) / h :=
          div_le_div_of_nonneg_right (abs_sub _ _) hh_pos.le
      _ < (ε * h / 4 + ε * h / 4) / h := by gcongr
      _ = ε / 2 := by field_simp [hh_pos.ne']; ring
  have hderiv_K_lip :
      |rescaledGueBulkKernelDerivSnd N u s t - rescaledGueBulkKernelDerivSnd N u s ξ| ≤
        (M_diag / (Real.sqrt 2 * ρ_min ^ 3)) * |t - ξ| := by
    have hbound : ∀ y ∈ Set.uIcc t ξ,
        ‖-(goeBulkAlpha N u)⁻¹ ^ 3 *
            ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j (goeBulkCoord N u s) *
              ((goeBulkCoord N u y ^ 2 - (2 * (j : ℝ) + 1)) *
                TauCeti.hermiteFunction j (goeBulkCoord N u y))‖ ≤
          M_diag / (Real.sqrt 2 * ρ_min ^ 3) := fun y hy ↦ by
      have hy_in : y ∈ Icc (-R') R' := (Set.uIcc_subset_Icc ht' hξ_in) hy
      have hx_1 : |goeBulkCoord N u s / Real.sqrt (2 * (N : ℝ))| ≤ 1 :=
        (hbulk_mem s hs').trans (by linarith)
      have hy_1 : |goeBulkCoord N u y / Real.sqrt (2 * (N : ℝ))| ≤ 1 :=
        (hbulk_mem y hy_in).trans (by linarith)
      have hode := (abs_deriv_rescaledGueBulkKernelDerivSnd_le (by omega : 1 ≤ N) hρ_pos
        hx_1 hy_1 (hKdiag_le s hs') (hKdiag_le y hy_in)).2
      rw [Real.norm_eq_abs]
      exact hode.trans (by gcongr)
    have hhas : ∀ y ∈ Set.uIcc t ξ,
        HasDerivWithinAt (rescaledGueBulkKernelDerivSnd N u s)
          (-(goeBulkAlpha N u)⁻¹ ^ 3 *
            ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j (goeBulkCoord N u s) *
              ((goeBulkCoord N u y ^ 2 - (2 * (j : ℝ) + 1)) *
                TauCeti.hermiteFunction j (goeBulkCoord N u y)))
          (Set.uIcc t ξ) y := fun y hy ↦ by
      have hy_in : y ∈ Icc (-R') R' := (Set.uIcc_subset_Icc ht' hξ_in) hy
      have hx_1 : |goeBulkCoord N u s / Real.sqrt (2 * (N : ℝ))| ≤ 1 :=
        (hbulk_mem s hs').trans (by linarith)
      have hy_1 : |goeBulkCoord N u y / Real.sqrt (2 * (N : ℝ))| ≤ 1 :=
        (hbulk_mem y hy_in).trans (by linarith)
      exact ((abs_deriv_rescaledGueBulkKernelDerivSnd_le (by omega : 1 ≤ N) hρ_pos
        hx_1 hy_1 (hKdiag_le s hs') (hKdiag_le y hy_in)).1).hasDerivWithinAt
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hhas hbound
      (convex_uIcc t ξ) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_sub_comm (rescaledGueBulkKernelDerivSnd N u s ξ), abs_sub_comm ξ t] at hmvt
    exact hmvt
  have hgt_ξ : |g' t - g' ξ| ≤ M₂ * |t - ξ| := by
    have heq : g' t - g' ξ =
        -(rescaledGueBulkKernelDerivSnd N u s t - rescaledGueBulkKernelDerivSnd N u s ξ) +
          (goeSineD s t - goeSineD s ξ) := by simp only [g']; ring
    rw [heq]
    calc |-(rescaledGueBulkKernelDerivSnd N u s t - rescaledGueBulkKernelDerivSnd N u s ξ) +
            (goeSineD s t - goeSineD s ξ)|
        ≤ |rescaledGueBulkKernelDerivSnd N u s t - rescaledGueBulkKernelDerivSnd N u s ξ| +
            |goeSineD s t - goeSineD s ξ| :=
          (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ (M_diag / (Real.sqrt 2 * ρ_min ^ 3)) * |t - ξ| + Real.pi ^ 2 * |t - ξ| :=
          add_le_add hderiv_K_lip (abs_goeSineD_sub_le s t ξ)
      _ = M₂ * |t - ξ| := by simp only [M₂]; ring
  have htξ : |t - ξ| ≤ h := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ_mem.1.le)]
    linarith [hξ_mem.2]
  have hg'_t_bd : |g' t| < ε := by
    calc |g' t| ≤ |g' t - g' ξ| + |g' ξ| := by
          simpa [sub_add_cancel] using abs_add_le (g' t - g' ξ) (g' ξ)
      _ < M₂ * h + ε / 2 := add_lt_add_of_le_of_lt (hgt_ξ.trans (mul_le_mul_of_nonneg_left htξ
          hM₂_pos.le)) hslope_bd
      _ ≤ ε / 4 + ε / 2 := add_le_add hh_M2 le_rfl
      _ < ε := by linarith
  rw [Real.dist_eq]
  simpa [g', neg_add_eq_sub, abs_sub_comm] using hg'_t_bd

/-! ### Part 3: Uniform bulk convergence of rescaled GOE `S_N`, `D_N`, `I_N^{\text{smooth}}` -/

private lemma goeBulkAlpha_lb_of_mem {a₀ b₀ : ℝ} (ha₀ : -2 < a₀) (hb₀ : b₀ < 2)
    (hab : a₀ ≤ b₀) :
    ∃ ρ_min > 0, ∀ u ∈ Icc a₀ b₀, ρ_min ≤ stdSemicircleDensity u := by
  set M₀ : ℝ := max |a₀| |b₀|
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg a₀) (le_max_left _ _)
  have hM₀_lt : M₀ < 2 :=
    max_lt (abs_lt.mpr ⟨ha₀, by linarith⟩) (abs_lt.mpr ⟨by linarith, hb₀⟩)
  refine ⟨stdSemicircleDensity M₀, stdSemicircleDensity_pos_iff.mpr ⟨by linarith, hM₀_lt⟩,
    fun u hu ↦ ?_⟩
  rw [stdSemicircleDensity_def, stdSemicircleDensity_def]
  have hu_abs : |u| ≤ M₀ :=
    abs_le.mpr ⟨by linarith [(abs_le.mp (le_max_left |a₀| |b₀|)).1, hu.1],
      by linarith [(abs_le.mp (le_max_right |a₀| |b₀|)).2, hu.2]⟩
  have hsq : u ^ 2 ≤ M₀ ^ 2 := by
    rw [← sq_abs u, ← sq_abs M₀, abs_of_nonneg hM₀_nn]
    exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
  gcongr

private lemma goeBulkCoord_mem_bulk {a₀ b₀ R : ℝ} (ha₀ : -2 < a₀) (hb₀ : b₀ < 2)
    (hab : a₀ ≤ b₀) (hR : 0 < R) :
    ∃ δx : ℝ, 0 < δx ∧ δx < 1 ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ u ∈ Icc a₀ b₀, ∀ z ∈ Icc (-R) R,
        |goeBulkCoord N u z / Real.sqrt (2 * (N : ℝ))| ≤ 1 - δx := by
  set M₀ : ℝ := max |a₀| |b₀|
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg a₀) (le_max_left _ _)
  have hM₀_lt : M₀ < 2 :=
    max_lt (abs_lt.mpr ⟨ha₀, by linarith⟩) (abs_lt.mpr ⟨by linarith, hb₀⟩)
  set δx : ℝ := (1 - M₀ / 2) / 2
  obtain ⟨ρ_min, hρ_min_pos, hρ_ge⟩ := goeBulkAlpha_lb_of_mem ha₀ hb₀ hab
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * R / (ρ_min * δx))
  refine ⟨δx, by simp only [δx]; linarith, by simp only [δx]; linarith,
    max N₀ 1, le_max_right N₀ 1, fun N hN u hu z hz ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN_gt : 2 * R / (ρ_min * δx) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left N₀ 1) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hρ_lb : ρ_min ≤ stdSemicircleDensity u := hρ_ge u hu
  have hρ_pos : 0 < stdSemicircleDensity u := lt_of_lt_of_le hρ_min_pos hρ_lb
  have hratio : goeBulkCoord N u z / Real.sqrt (2 * (N : ℝ)) =
      u / 2 + z / (2 * (N : ℝ) * stdSemicircleDensity u) := by
    simp only [goeBulkCoord_def, goeBulkAlpha_def, add_div]
    congr 1
    · rw [Real.sqrt_div hNpos.le, Real.sqrt_mul two_pos.le]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      calc Real.sqrt (N : ℝ) / Real.sqrt 2 * u / (Real.sqrt 2 * Real.sqrt (N : ℝ))
          = u / (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt (N : ℝ) / Real.sqrt (N : ℝ)) := by
            field_simp [hs2_ne, hsN_ne]
        _ = u / 2 := by rw [hs2, div_self hsN_ne, mul_one]
    · rw [div_div, show Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity u *
        Real.sqrt (2 * (N : ℝ)) =
        (Real.sqrt (2 * (N : ℝ))) ^ 2 * stdSemicircleDensity u by ring,
        Real.sq_sqrt (by positivity)]
  have hδx_nn : 0 ≤ δx := by simp only [δx]; linarith
  have h1 : 2 * R < (N : ℝ) * (stdSemicircleDensity u * δx) :=
    lt_of_lt_of_le ((div_lt_iff₀ (mul_pos hρ_min_pos (by simp only [δx]; linarith))).mp hN_gt)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ_lb hδx_nn) hNpos.le)
  have hz' : |z| ≤ R := abs_le.mpr hz
  have hshift : |z / (2 * (N : ℝ) * stdSemicircleDensity u)| ≤ δx / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) * stdSemicircleDensity u),
      div_le_iff₀ (by positivity)]
    nlinarith
  have hu_half : |u / 2| ≤ M₀ / 2 := by
    rw [abs_div, abs_two]
    have hu_abs : |u| ≤ M₀ :=
      abs_le.mpr ⟨by linarith [(abs_le.mp (le_max_left |a₀| |b₀|)).1, hu.1],
        by linarith [(abs_le.mp (le_max_right |a₀| |b₀|)).2, hu.2]⟩
    exact div_le_div_of_nonneg_right hu_abs (by norm_num)
  rw [hratio]
  calc _ ≤ |u / 2| + |z / (2 * (N : ℝ) * stdSemicircleDensity u)| := abs_add_le _ _
    _ ≤ M₀ / 2 + δx / 2 := add_le_add hu_half hshift
    _ ≤ M₀ / 2 + δx := by linarith
    _ = 1 - δx := by simp only [δx]; ring

private lemma div_sqrt_le_of_le_nat {x : ℝ} {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |x / Real.sqrt (2 * (N : ℝ))| ≤ |x / Real.sqrt (2 * (M : ℝ))| := by
  have hMpos : 0 < Real.sqrt (2 * (M : ℝ)) := by positivity
  have hNpos : 0 < Real.sqrt (2 * (N : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos two_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hM hMN)))
  rw [abs_div, abs_of_pos hNpos, abs_div, abs_of_pos hMpos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hMpos
    (Real.sqrt_le_sqrt (by gcongr))

/-- Uniform bulk convergence of `rescaledGoeS (n + 1) u s t` to `goeSineS s t`
jointly over `u ∈ Icc a₀ b₀ ⊂ (-2, 2)` and `s, t ∈ Icc (-R) R`. -/
theorem tendstoUniformlyOn_rescaledGoeS {a₀ b₀ R : ℝ}
    (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hR : 0 < R) :
    TendstoUniformlyOn
      (fun n (q : ℝ × ℝ × ℝ) ↦ rescaledGoeS (n + 1) q.1 q.2.1 q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦ goeSineS q.2.1 q.2.2)
      atTop (Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) := by
  refine tendstoUniformlyOn_cube_of_le fun hab ↦ ?_
  obtain ⟨ρ_min, hρ_min_pos, hρ_ge⟩ := goeBulkAlpha_lb_of_mem ha₀ hb₀ hab
  obtain ⟨δx, hδx0, hδx1, N_bulk, _, hbulk⟩ := goeBulkCoord_mem_bulk ha₀ hb₀ hab hR
  obtain ⟨Cψ, hCψ, Nψ, hNψ, hψ_bd⟩ := exists_abs_hermiteFunction_bulk_le hδx0 hδx1 1
  obtain ⟨Ce, hCe, me, _, he_bd⟩ := exists_abs_hermiteEps_even_bulk_le hδx0 hδx1
  obtain ⟨Co, hCo, mo, _, ho_bd⟩ := exists_abs_hermiteEps_odd_bulk_le hδx0 hδx1
  obtain ⟨Cinv, hCinv, hinv_bd⟩ := exists_inv_hermitePsiTotal_even_le
  set K_rem : ℝ := (Cψ * Ce + 2 * Cψ * Co + Cinv * Cψ + 1) / (Real.sqrt 2 * ρ_min)
  have hK_pos : 0 < K_rem := by positivity
  have hunif_gue := tendstoUniformlyOn_rescaledGueBulkKernel_uniform ha₀ hb₀ hR
  rw [Metric.tendstoUniformlyOn_iff] at hunif_gue ⊢
  intro ε hε
  obtain ⟨N_gue, hN_gue⟩ := Filter.eventually_atTop.mp (hunif_gue (ε / 2) (half_pos hε))
  obtain ⟨N_rem, hN_rem⟩ := exists_nat_gt ((K_rem / (ε / 2)) ^ 2)
  set N₀ : ℕ := max (max N_bulk Nψ) (max (max (2 * me + 2) (2 * mo + 1)) (max N_rem 4))
  refine Filter.eventually_atTop.mpr ⟨max N_gue N₀, fun n hn ⟨u, s, t⟩ ⟨hu, hs, ht⟩ ↦ ?_⟩
  let N : ℕ := n + 1
  have hN_ge_N0 : N₀ ≤ N := by
    have : N₀ ≤ n := le_trans (le_max_right _ _) hn; omega
  have hn_ge_gue : N_gue ≤ n := le_trans (le_max_left _ _) hn
  have hN_bulk : N_bulk ≤ N :=
    le_trans ((le_max_left _ _).trans (le_max_left _ _)) hN_ge_N0
  have hN_ψ : Nψ ≤ N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hN_ge_N0
  have hN_me : 2 * me + 2 ≤ N :=
    le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hN_ge_N0
  have hN_mo : 2 * mo + 1 ≤ N :=
    le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hN_ge_N0
  have hN_rem' : N_rem ≤ N :=
    le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hN_ge_N0
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hρ_lb : ρ_min ≤ stdSemicircleDensity u := hρ_ge u hu
  have hρ_pos : 0 < stdSemicircleDensity u := lt_of_lt_of_le hρ_min_pos hρ_lb
  have hα_pos : 0 < goeBulkAlpha N u := by simp only [goeBulkAlpha_def]; positivity
  have hα_lb : Real.sqrt 2 * ρ_min * Real.sqrt (N : ℝ) ≤ goeBulkAlpha N u := by
    rw [goeBulkAlpha_def, Real.sqrt_mul two_pos.le, mul_right_comm]
    gcongr
  have hx_s : |goeBulkCoord N u s / Real.sqrt (2 * (N : ℝ))| ≤ 1 - δx :=
    hbulk N hN_bulk u hu s hs
  have hx_t : |goeBulkCoord N u t / Real.sqrt (2 * (N : ℝ))| ≤ 1 - δx :=
    hbulk N hN_bulk u hu t ht
  have hψ_s : |TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)| ≤
      Cψ * (N : ℝ) ^ (-(1 : ℝ) / 4) := hψ_bd N hN_ψ (goeBulkCoord N u s) hx_s
  have hrem_bd : |rescaledGoeS N u s t - rescaledGueBulkKernel N u s t| ≤
      K_rem / Real.sqrt (N : ℝ) := by
    rw [rescaledGoeS_def, rescaledGueBulkKernel_eq_inv_alpha_mul, ← mul_sub, abs_mul, abs_inv,
      abs_of_pos hα_pos]
    have hinv_α : (goeBulkAlpha N u)⁻¹ ≤ (Real.sqrt 2 * ρ_min * Real.sqrt (N : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hα_lb
    by_cases hE : Even N
    · obtain ⟨k, hk⟩ := hE
      have hk1 : 1 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hN_eq : N = 2 * (m + 1) := by omega
      have hm_ge : me ≤ m + 1 := by omega
      rw [hN_eq, goeKernelS_even, goeHermiteS_eq_gue_add_rankOne (Nat.succ_pos m),
        show 2 * m.succ = N by omega, show (m.succ : ℕ) = m + 1 by rfl]
      have hgue_eq : gueHermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u t) =
          hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u t) := by
        rw [gueHermiteKernel_def, hermiteKernel_def]
      rw [hgue_eq, add_sub_cancel_left, abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have he_t : |hermiteEps N (goeBulkCoord N u t)| ≤
          Ce * ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) := by
        simpa [← hN_eq] using he_bd (m + 1) hm_ge (goeBulkCoord N u t)
          (by simpa [hN_eq] using hx_t)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hN_pow : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos hm1_pos (by exact_mod_cast (by omega : m + 1 ≤ N))
          (by norm_num)
      have hrpow_mul : ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) *
          ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← Real.rpow_add hm1_pos, show -(1 : ℝ) / 4 + -(3 : ℝ) / 4 = -1 by norm_num,
          Real.rpow_neg_one]
      have hsq_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        calc Real.sqrt ((m + 1 : ℕ) : ℝ)
            = 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos m)) (Real.sqrt_nonneg _)
          _ = ((m + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hm1_pos.le
      have hdiff_le : Real.sqrt ((m + 1 : ℕ) : ℝ) *
          |TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)| *
          |hermiteEps N (goeBulkCoord N u t)| ≤ Cψ * Ce := by
        calc Real.sqrt ((m + 1 : ℕ) : ℝ) *
              |TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)| *
              |hermiteEps N (goeBulkCoord N u t)|
            ≤ ((m + 1 : ℕ) : ℝ) * (Cψ * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) *
                (Ce * ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) := by
              gcongr; exact hψ_s.trans (mul_le_mul_of_nonneg_left hN_pow hCψ.le)
          _ = Cψ * Ce * (((m + 1 : ℕ) : ℝ) *
                (((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) *
                  ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4))) := by ring
          _ = Cψ * Ce := by rw [hrpow_mul, mul_inv_cancel₀ hm1_pos.ne', mul_one]
      calc (goeBulkAlpha N u)⁻¹ * (Real.sqrt ((m + 1 : ℕ) : ℝ) *
              |TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)| *
              |hermiteEps N (goeBulkCoord N u t)|)
          ≤ (Real.sqrt 2 * ρ_min * Real.sqrt (N : ℝ))⁻¹ * (Cψ * Ce) := by gcongr
        _ ≤ (Real.sqrt 2 * ρ_min * Real.sqrt (N : ℝ))⁻¹ *
              (Cψ * Ce + 2 * Cψ * Co + Cinv * Cψ + 1) := by
            gcongr; linarith [mul_nonneg hCo.le hCψ.le, mul_nonneg hCinv.le hCψ.le]
        _ = K_rem / Real.sqrt (N : ℝ) := by simp only [K_rem]; ring
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hE
      have hm_ge : mo ≤ m := by omega
      have hN_eq : N = 2 * m + 1 := hm
      rw [hN_eq, goeKernelS_odd, goeOddS_def, ← hN_eq, show 2 * m = N - 1 by omega]
      have hgue_eq : gueHermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u t) =
          hermiteKernel N (goeBulkCoord N u s) (goeBulkCoord N u t) := by
        rw [gueHermiteKernel_def, hermiteKernel_def]
      rw [hgue_eq, add_assoc, add_sub_cancel_left]
      have ho_t : |hermiteEps N (goeBulkCoord N u t)| ≤
          Co * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by
        simpa [hN_eq] using ho_bd m hm_ge (goeBulkCoord N u t) (by simpa [hN_eq] using hx_t)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hN_ge_m1 : m + 1 ≤ N := by omega
      have hN_le_2m1 : (N : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
        rw [hN_eq]; push_cast; linarith
      have hpow_m1 : ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ≤
          (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hNpos hN_le_2m1 (by norm_num : -(1 : ℝ) / 4 ≤ 0)
        rw [Real.mul_rpow (by norm_num) hm1_pos.le] at h1
        have hinv2 : (2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) = 1 := by
          rw [← Real.rpow_add two_pos]; norm_num
        calc ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)
            = (2 : ℝ) ^ ((1 : ℝ) / 4) *
                ((2 : ℝ) ^ (-(1 : ℝ) / 4) * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)) := by
              rw [← mul_assoc, mul_comm ((2 : ℝ) ^ ((1 : ℝ) / 4)), hinv2, one_mul]
          _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by gcongr
      have h2_le_2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one 2)
      have hN_pow_prod : (N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 4) =
          (Real.sqrt (N : ℝ))⁻¹ := by
        rw [← Real.rpow_add hNpos, show (-(1 : ℝ) / 4 + -(1 : ℝ) / 4) = -(1 / 2) by norm_num,
          Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
      have hsq_half : Real.sqrt ((N : ℝ) / 2) * (Real.sqrt (N : ℝ))⁻¹ ≤ 1 := by
        rw [Real.sqrt_div hNpos.le, div_mul_eq_mul_div,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hNpos).ne', div_le_one (Real.sqrt_pos.mpr two_pos)]
        exact Real.one_le_sqrt.mpr (by norm_num)
      have hm1_pow_le_N : ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow hm1_pos.le (by exact_mod_cast hN_ge_m1) (by norm_num)
      have hcancel_N : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hNpos, show (1 : ℝ) / 4 + -(1 : ℝ) / 4 = 0 by norm_num,
          Real.rpow_zero]
      have hterm1 : |Real.sqrt ((N : ℝ) / 2) *
            TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s) *
            hermiteEps N (goeBulkCoord N u t)| ≤ 2 * Cψ * Co := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt ((N : ℝ) / 2) *
              |TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)| *
              |hermiteEps N (goeBulkCoord N u t)|
            ≤ Real.sqrt ((N : ℝ) / 2) * (Cψ * (N : ℝ) ^ (-(1 : ℝ) / 4)) *
                (Co * ((2 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4))) := by
              gcongr
              exact ho_t.trans (mul_le_mul_of_nonneg_left (hpow_m1.trans (by gcongr)) hCo.le)
          _ = 2 * Cψ * Co * (Real.sqrt ((N : ℝ) / 2) *
                ((N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 4))) := by ring
          _ ≤ 2 * Cψ * Co * 1 := by rw [hN_pow_prod]; gcongr
          _ = 2 * Cψ * Co := mul_one _
      have hterm2 : |(hermitePsiTotal (N - 1))⁻¹ *
            TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)| ≤ Cinv * Cψ := by
        have hpos_I : 0 < hermitePsiTotal (2 * m) := hermitePsiTotal_even_pos m
        rw [abs_mul, show N - 1 = 2 * m by omega, abs_of_pos (inv_pos.mpr hpos_I)]
        calc (hermitePsiTotal (2 * m))⁻¹ *
              |TauCeti.hermiteFunction (2 * m) (goeBulkCoord N u s)|
            ≤ (Cinv * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) *
                (Cψ * (N : ℝ) ^ (-(1 : ℝ) / 4)) := by
              gcongr
              · exact hinv_bd m
              · simpa [show N - 1 = 2 * m by omega] using hψ_s
          _ ≤ (Cinv * (N : ℝ) ^ ((1 : ℝ) / 4)) *
                (Cψ * (N : ℝ) ^ (-(1 : ℝ) / 4)) := by gcongr
          _ = Cinv * Cψ * ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
          _ = Cinv * Cψ := by rw [hcancel_N, mul_one]
      have htot_le : |Real.sqrt ((N : ℝ) / 2) *
              TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s) *
              hermiteEps N (goeBulkCoord N u t) +
            (hermitePsiTotal (N - 1))⁻¹ *
              TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)| ≤
          2 * Cψ * Co + Cinv * Cψ := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      calc (goeBulkAlpha N u)⁻¹ *
            |Real.sqrt ((N : ℝ) / 2) * TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s) *
                hermiteEps N (goeBulkCoord N u t) +
              (hermitePsiTotal (N - 1))⁻¹ *
                TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)|
          ≤ (Real.sqrt 2 * ρ_min * Real.sqrt (N : ℝ))⁻¹ * (2 * Cψ * Co + Cinv * Cψ) := by
            gcongr
        _ ≤ (Real.sqrt 2 * ρ_min * Real.sqrt (N : ℝ))⁻¹ *
              (Cψ * Ce + 2 * Cψ * Co + Cinv * Cψ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hCψ.le hCe.le]) (by positivity)
        _ = K_rem / Real.sqrt (N : ℝ) := by simp only [K_rem]; ring
  have hK_lt : K_rem / Real.sqrt (N : ℝ) < ε / 2 := by
    have h1 : (K_rem / (ε / 2)) ^ 2 < (N : ℝ) :=
      lt_of_lt_of_le hN_rem (by exact_mod_cast hN_rem')
    have h2 : K_rem / (ε / 2) < Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ K_rem / (ε / 2))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hNpos)]
    linarith [(div_lt_iff₀ (by positivity : 0 < ε / 2)).mp h2]
  have hgue_lt : |rescaledGueBulkKernel N u s t - goeSineS s t| < ε / 2 := by
    simpa [Real.dist_eq, goeSineS_def, abs_sub_comm] using
      hN_gue n hn_ge_gue (u, s, t) ⟨hu, hs, ht⟩
  rw [Real.dist_eq, abs_sub_comm]
  have htri : |rescaledGoeS N u s t - goeSineS s t| ≤
      |rescaledGoeS N u s t - rescaledGueBulkKernel N u s t| +
      |rescaledGueBulkKernel N u s t - goeSineS s t| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (rescaledGoeS N u s t - rescaledGueBulkKernel N u s t)
      (rescaledGueBulkKernel N u s t - goeSineS s t)
  exact lt_of_le_of_lt (htri.trans (add_le_add hrem_bd hgue_lt.le)) (by linarith)

private lemma goeKernelD_even_eq_sub_rankOne (m : ℕ) (x y : ℝ) :
    goeHermiteD (m + 1) x y =
      -hermiteKernelDerivSnd (2 * (m + 1)) x y -
        Real.sqrt ((m + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction (2 * (m + 1) - 1) x *
          TauCeti.hermiteFunction (2 * (m + 1)) y := by
  have hd1 := hasDerivAt_goeHermiteS_right (m + 1) x y
  have hfun : goeHermiteS (m + 1) x = fun t ↦
      hermiteKernel (2 * (m + 1)) x t +
        Real.sqrt ((m + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction (2 * (m + 1) - 1) x *
          hermiteEps (2 * (m + 1)) t :=
    funext fun t ↦ by
      rw [goeHermiteS_eq_gue_add_rankOne (Nat.succ_pos m) x t,
        gueHermiteKernel_def, ← hermiteKernel_def]
  have hd2 : HasDerivAt (goeHermiteS (m + 1) x)
      (hermiteKernelDerivSnd (2 * (m + 1)) x y +
        Real.sqrt ((m + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction (2 * (m + 1) - 1) x *
          TauCeti.hermiteFunction (2 * (m + 1)) y) y := by
    rw [hfun]
    exact (hasDerivAt_hermiteKernel_snd_exact (2 * (m + 1)) x y).fun_add
      ((hasDerivAt_hermiteEps (2 * (m + 1)) y).const_mul _)
  linarith [hd1.unique hd2]

private lemma goeKernelD_odd_eq_sub_rankOne (m : ℕ) (x y : ℝ) :
    goeOddD m x y =
      -hermiteKernelDerivSnd (2 * m + 1) x y -
        Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * m) x *
          TauCeti.hermiteFunction (2 * m + 1) y := by
  have hd1 := hasDerivAt_goeOddS_right m x y
  have hfun : goeOddS m x = fun t ↦
      hermiteKernel (2 * m + 1) x t +
        Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * m) x *
          hermiteEps (2 * m + 1) t +
        (hermitePsiTotal (2 * m))⁻¹ * TauCeti.hermiteFunction (2 * m) x :=
    funext fun t ↦ by rw [goeOddS_def m x t, gueHermiteKernel_def, ← hermiteKernel_def]
  have hd2 : HasDerivAt (goeOddS m x)
      (hermiteKernelDerivSnd (2 * m + 1) x y +
        Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * m) x *
          TauCeti.hermiteFunction (2 * m + 1) y) y := by
    rw [hfun]
    exact (((hasDerivAt_hermiteKernel_snd_exact (2 * m + 1) x y).fun_add
      ((hasDerivAt_hermiteEps (2 * m + 1) y).const_mul _)).fun_add
      (hasDerivAt_const y _)).congr_deriv (by ring)
  linarith [hd1.unique hd2]

/-- Uniform bulk convergence of `rescaledGoeD (n + 1) u s t` to `goeSineD s t`
jointly over `u ∈ Icc a₀ b₀ ⊂ (-2, 2)` and `s, t ∈ Icc (-R) R`. -/
theorem tendstoUniformlyOn_rescaledGoeD {a₀ b₀ R : ℝ}
    (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hR : 0 < R) :
    TendstoUniformlyOn
      (fun n (q : ℝ × ℝ × ℝ) ↦ rescaledGoeD (n + 1) q.1 q.2.1 q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦ goeSineD q.2.1 q.2.2)
      atTop (Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) := by
  refine tendstoUniformlyOn_cube_of_le fun hab ↦ ?_
  obtain ⟨ρ_min, hρ_min_pos, hρ_ge⟩ := goeBulkAlpha_lb_of_mem ha₀ hb₀ hab
  obtain ⟨δx, hδx0, hδx1, N_bulk, _, hbulk⟩ := goeBulkCoord_mem_bulk ha₀ hb₀ hab hR
  obtain ⟨Cψ0, hCψ0, Nψ0, _, hψ0_bd⟩ := exists_abs_hermiteFunction_bulk_le hδx0 hδx1 0
  obtain ⟨Cψ1, hCψ1, Nψ1, _, hψ1_bd⟩ := exists_abs_hermiteFunction_bulk_le hδx0 hδx1 1
  set K_d : ℝ := (Cψ0 * Cψ1 + 1) / (2 * ρ_min ^ 2)
  have hKd_pos : 0 < K_d := by positivity
  have hunif_gue := tendstoUniformlyOn_rescaledGueBulkKernelDerivSnd ha₀ hb₀ hR
  rw [Metric.tendstoUniformlyOn_iff] at hunif_gue ⊢
  intro ε hε
  obtain ⟨N_gue, hN_gue⟩ := Filter.eventually_atTop.mp (hunif_gue (ε / 2) (half_pos hε))
  obtain ⟨N_kd, hN_kd⟩ := exists_nat_gt (K_d / (ε / 2))
  set N₀ : ℕ := max (max N_bulk (max Nψ0 Nψ1)) (max N_kd 2)
  refine Filter.eventually_atTop.mpr ⟨max N_gue N₀, fun n hn ⟨u, s, t⟩ ⟨hu, hs, ht⟩ ↦ ?_⟩
  let N : ℕ := n + 1
  have hN_ge_N0 : N₀ ≤ N := by
    have : N₀ ≤ n := le_trans (le_max_right _ _) hn; omega
  have hn_ge_gue : N_gue ≤ n := le_trans (le_max_left _ _) hn
  have hN_bulk : N_bulk ≤ N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hN_ge_N0
  have hN_ψ0 : Nψ0 ≤ N :=
    le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hN_ge_N0
  have hN_ψ1 : Nψ1 ≤ N :=
    le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hN_ge_N0
  have hN_kd' : N_kd ≤ N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hN_ge_N0
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hρ_lb : ρ_min ≤ stdSemicircleDensity u := hρ_ge u hu
  have hρ_pos : 0 < stdSemicircleDensity u := lt_of_lt_of_le hρ_min_pos hρ_lb
  have hα_pos : 0 < goeBulkAlpha N u := by simp only [goeBulkAlpha_def]; positivity
  have hα2_lb : 2 * ρ_min ^ 2 * (N : ℝ) ≤ goeBulkAlpha N u ^ 2 := by
    rw [goeBulkAlpha_def, mul_pow, Real.sq_sqrt (by positivity)]
    have : 2 * (N : ℝ) * ρ_min ^ 2 ≤ 2 * (N : ℝ) * stdSemicircleDensity u ^ 2 := by gcongr
    linarith
  have hx_s : |goeBulkCoord N u s / Real.sqrt (2 * (N : ℝ))| ≤ 1 - δx :=
    hbulk N hN_bulk u hu s hs
  have hx_t : |goeBulkCoord N u t / Real.sqrt (2 * (N : ℝ))| ≤ 1 - δx :=
    hbulk N hN_bulk u hu t ht
  have hψ1_s : |TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)| ≤
      Cψ1 * (N : ℝ) ^ (-(1 : ℝ) / 4) := hψ1_bd N hN_ψ1 (goeBulkCoord N u s) hx_s
  have hψ0_t : |TauCeti.hermiteFunction N (goeBulkCoord N u t)| ≤
      Cψ0 * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    simpa [Nat.sub_zero] using hψ0_bd N hN_ψ0 (goeBulkCoord N u t) hx_t
  have hN_pow_prod : (N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 4) =
      (Real.sqrt (N : ℝ))⁻¹ := by
    rw [← Real.rpow_add hNpos, show (-(1 : ℝ) / 4 + -(1 : ℝ) / 4) = -(1 / 2) by norm_num,
      Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
  have hrem_bd :
      |rescaledGoeD N u s t - rescaledGueBulkKernelDerivSnd N u s t| ≤ K_d / (N : ℝ) := by
    rw [rescaledGoeD_def, rescaledGueBulkKernelDerivSnd,
      show (goeBulkAlpha N u)⁻¹ ^ 2 * goeKernelD N (goeBulkCoord N u s) (goeBulkCoord N u t) -
          -(goeBulkAlpha N u)⁻¹ ^ 2 *
            hermiteKernelDerivSnd N (goeBulkCoord N u s) (goeBulkCoord N u t) =
        (goeBulkAlpha N u)⁻¹ ^ 2 * (goeKernelD N (goeBulkCoord N u s) (goeBulkCoord N u t) +
          hermiteKernelDerivSnd N (goeBulkCoord N u s) (goeBulkCoord N u t)) by ring,
      abs_mul, abs_pow, abs_inv, abs_of_pos hα_pos, inv_pow (goeBulkAlpha N u) 2]
    have hinv2 : (goeBulkAlpha N u ^ 2)⁻¹ ≤ (2 * ρ_min ^ 2 * (N : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hα2_lb
    by_cases hE : Even N
    · obtain ⟨k, hk⟩ := hE
      have hk1 : 1 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hN_eq : N = 2 * (m + 1) := by omega
      rw [hN_eq, goeKernelD_even, goeKernelD_even_eq_sub_rankOne, ← hN_eq]
      rw [show (-hermiteKernelDerivSnd N (goeBulkCoord N u s) (goeBulkCoord N u t) -
          Real.sqrt ((m + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s) *
            TauCeti.hermiteFunction N (goeBulkCoord N u t)) +
          hermiteKernelDerivSnd N (goeBulkCoord N u s) (goeBulkCoord N u t) =
          -(Real.sqrt ((m + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s) *
            TauCeti.hermiteFunction N (goeBulkCoord N u t)) by ring,
        abs_neg, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m + 1 ≤ N))
      have hprod_le : Real.sqrt ((m + 1 : ℕ) : ℝ) *
          |TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)| *
          |TauCeti.hermiteFunction N (goeBulkCoord N u t)| ≤ Cψ0 * Cψ1 := by
        calc _ ≤ Real.sqrt (N : ℝ) * (Cψ1 * (N : ℝ) ^ (-(1 : ℝ) / 4)) *
                (Cψ0 * (N : ℝ) ^ (-(1 : ℝ) / 4)) := by gcongr
          _ = Cψ0 * Cψ1 * (Real.sqrt (N : ℝ) *
                ((N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 4))) := by ring
          _ = Cψ0 * Cψ1 := by
              rw [hN_pow_prod, mul_inv_cancel₀ (Real.sqrt_pos.mpr hNpos).ne', mul_one]
      calc (goeBulkAlpha N u ^ 2)⁻¹ * (Real.sqrt ((m + 1 : ℕ) : ℝ) *
              |TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)| *
              |TauCeti.hermiteFunction N (goeBulkCoord N u t)|)
          ≤ (2 * ρ_min ^ 2 * (N : ℝ))⁻¹ * (Cψ0 * Cψ1) := by gcongr
        _ ≤ (2 * ρ_min ^ 2 * (N : ℝ))⁻¹ * (Cψ0 * Cψ1 + 1) := by gcongr; linarith
        _ = K_d / (N : ℝ) := by simp only [K_d]; ring
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hE
      have hN_eq : N = 2 * m + 1 := hm
      rw [hN_eq, goeKernelD_odd, goeKernelD_odd_eq_sub_rankOne, ← hN_eq,
        show 2 * m = N - 1 by omega]
      rw [show (-hermiteKernelDerivSnd N (goeBulkCoord N u s) (goeBulkCoord N u t) -
          Real.sqrt ((N : ℝ) / 2) * TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s) *
            TauCeti.hermiteFunction N (goeBulkCoord N u t)) +
          hermiteKernelDerivSnd N (goeBulkCoord N u s) (goeBulkCoord N u t) =
          -(Real.sqrt ((N : ℝ) / 2) * TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s) *
            TauCeti.hermiteFunction N (goeBulkCoord N u t)) by ring,
        abs_neg, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq_le : Real.sqrt ((N : ℝ) / 2) ≤ Real.sqrt (N : ℝ) :=
        Real.sqrt_le_sqrt (by linarith)
      have hprod_le : Real.sqrt ((N : ℝ) / 2) *
          |TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)| *
          |TauCeti.hermiteFunction N (goeBulkCoord N u t)| ≤ Cψ0 * Cψ1 := by
        calc _ ≤ Real.sqrt (N : ℝ) * (Cψ1 * (N : ℝ) ^ (-(1 : ℝ) / 4)) *
                (Cψ0 * (N : ℝ) ^ (-(1 : ℝ) / 4)) := by gcongr
          _ = Cψ0 * Cψ1 * (Real.sqrt (N : ℝ) *
                ((N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 4))) := by ring
          _ = Cψ0 * Cψ1 := by
              rw [hN_pow_prod, mul_inv_cancel₀ (Real.sqrt_pos.mpr hNpos).ne', mul_one]
      calc (goeBulkAlpha N u ^ 2)⁻¹ * (Real.sqrt ((N : ℝ) / 2) *
              |TauCeti.hermiteFunction (N - 1) (goeBulkCoord N u s)| *
              |TauCeti.hermiteFunction N (goeBulkCoord N u t)|)
          ≤ (2 * ρ_min ^ 2 * (N : ℝ))⁻¹ * (Cψ0 * Cψ1) := by gcongr
        _ ≤ (2 * ρ_min ^ 2 * (N : ℝ))⁻¹ * (Cψ0 * Cψ1 + 1) := by gcongr; linarith
        _ = K_d / (N : ℝ) := by simp only [K_d]; ring
  have hKd_lt : K_d / (N : ℝ) < ε / 2 := by
    have h1 : K_d / (ε / 2) < (N : ℝ) := lt_of_lt_of_le hN_kd (by exact_mod_cast hN_kd')
    rw [div_lt_iff₀ hNpos]
    linarith [(div_lt_iff₀ (half_pos hε)).mp h1]
  have hgue_lt : |rescaledGueBulkKernelDerivSnd N u s t - goeSineD s t| < ε / 2 := by
    simpa [Real.dist_eq, abs_sub_comm] using hN_gue n hn_ge_gue (u, s, t) ⟨hu, hs, ht⟩
  rw [Real.dist_eq, abs_sub_comm]
  have htri : |rescaledGoeD N u s t - goeSineD s t| ≤
      |rescaledGoeD N u s t - rescaledGueBulkKernelDerivSnd N u s t| +
      |rescaledGueBulkKernelDerivSnd N u s t - goeSineD s t| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (rescaledGoeD N u s t - rescaledGueBulkKernelDerivSnd N u s t)
      (rescaledGueBulkKernelDerivSnd N u s t - goeSineD s t)
  exact lt_of_le_of_lt (htri.trans (add_le_add hrem_bd hgue_lt.le)) (by linarith)

/-- Uniform bulk convergence of `rescaledGoeISmooth (n + 1) u s t` to `goeSineISmooth s t`
jointly over `u ∈ Icc a₀ b₀ ⊂ (-2, 2)` and `s, t ∈ Icc (-R) R`. -/
theorem tendstoUniformlyOn_rescaledGoeISmooth {a₀ b₀ R : ℝ}
    (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hR : 0 < R) :
    TendstoUniformlyOn
      (fun n (q : ℝ × ℝ × ℝ) ↦ rescaledGoeISmooth (n + 1) q.1 q.2.1 q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦ goeSineISmooth q.2.1 q.2.2)
      atTop (Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) := by
  refine tendstoUniformlyOn_cube_of_le fun hab ↦ ?_
  have hunif_S := tendstoUniformlyOn_rescaledGoeS ha₀ hb₀ hR
  rw [Metric.tendstoUniformlyOn_iff] at hunif_S ⊢
  intro ε hε
  set δ : ℝ := ε / (2 * R + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hunif_S δ hδ)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ⟨u, s, t⟩ ⟨hu, hs, ht⟩ ↦ ?_⟩
  let N : ℕ := n + 1
  have hu_Ioo : u ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ha₀, hu.1], by linarith [hb₀, hu.2]⟩
  have hρ_pos : 0 < stdSemicircleDensity u := stdSemicircleDensity_pos_iff.mpr hu_Ioo
  have hα_pos : 0 < goeBulkAlpha N u := by simp only [goeBulkAlpha_def]; positivity
  rw [Real.dist_eq, abs_sub_comm, rescaledGoeISmooth_eq_intervalIntegral hα_pos,
    goeSineISmooth_def]
  have hcont_S : Continuous (fun r : ℝ ↦ rescaledGoeS N u r t) := by
    have heq : (fun r : ℝ ↦ rescaledGoeS N u r t) =
        fun r ↦ (goeBulkAlpha N u)⁻¹ *
          goeKernelS N (goeBulkCoord N u r) (goeBulkCoord N u t) := rfl
    rw [heq]
    refine continuous_const.mul ((continuous_goeKernelS_left N _).comp ?_)
    have hcoord : goeBulkCoord N u =
        fun r ↦ Real.sqrt ((N : ℝ) / 2) * u + r / goeBulkAlpha N u :=
      funext fun r ↦ goeBulkCoord_def N u r
    rw [hcoord]; fun_prop
  have hcont_sin : Continuous (fun r : ℝ ↦ goeSineS r t) := by
    simpa [goeSineS_def, Function.comp_def] using
      continuous_sineKernel.comp (continuous_id.prodMk continuous_const)
  rw [← intervalIntegral.integral_sub (hcont_S.intervalIntegrable t s)
    (hcont_sin.intervalIntegrable t s)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s)
    (f := fun r : ℝ ↦ rescaledGoeS N u r t - goeSineS r t) (C := δ) fun r hr ↦ by
    have hr_in : r ∈ Icc (-R) R :=
      (Set.uIcc_subset_Icc ht hs) (Set.uIoc_subset_uIcc hr)
    have hbd := hN₀ n hn (u, r, t) ⟨hu, hr_in, ht⟩
    rw [Real.dist_eq, abs_sub_comm] at hbd
    simpa [Real.norm_eq_abs] using hbd.le
  rw [Real.norm_eq_abs] at hnorm
  have hst : |s - t| ≤ 2 * R := by
    rw [abs_sub_le_iff]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  calc |∫ r in t..s, (rescaledGoeS N u r t - goeSineS r t)|
      ≤ δ * |s - t| := hnorm
    _ ≤ δ * (2 * R) := mul_le_mul_of_nonneg_left hst hδ.le
    _ = ε * (2 * R / (2 * R + 1)) := by simp only [δ]; ring
    _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one (by positivity)]; linarith
    _ = ε := mul_one ε

/-! ### Part 4: Uniform bulk boundedness for all `N ≥ 1` -/

private lemma exists_uniform_bulk_bound_of_tendstoUniformlyOn {a₀ b₀ R : ℝ} (_hR : 0 < R)
    {f : ℕ → ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hf_cont : ∀ N : ℕ, 1 ≤ N →
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f N q.1 q.2.1 q.2.2)
        (Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)))
    (hg_cont : Continuous (Function.uncurry g))
    (htend : TendstoUniformlyOn
      (fun n (q : ℝ × ℝ × ℝ) ↦ f (n + 1) q.1 q.2.1 q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦ g q.2.1 q.2.2)
      atTop (Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R))) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ∀ u ∈ Icc a₀ b₀, ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R,
        |f N u s t| ≤ C := by
  let Q : Set (ℝ × ℝ × ℝ) := Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)
  have hQ_cpct : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  by_cases hQ_empty : Q = ∅
  · refine ⟨1, one_pos, fun N _ u hu s hs t ht ↦ ?_⟩
    have hmem : (u, s, t) ∈ Q := ⟨hu, hs, ht⟩
    rw [hQ_empty] at hmem
    exact False.elim (Set.notMem_empty _ hmem)
  · rw [Metric.tendstoUniformlyOn_iff] at htend
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend 1 one_pos)
    have hg_cont' : Continuous (fun q : ℝ × ℝ × ℝ ↦ |g q.2.1 q.2.2|) :=
      continuous_abs.comp (hg_cont.comp (continuous_snd.fst.prodMk continuous_snd.snd))
    obtain ⟨Cg, hCg_pos, hCg_bd⟩ : ∃ Cg > 0, ∀ q ∈ Q, |g q.2.1 q.2.2| ≤ Cg := by
      choose C₀ hC₀ using hQ_cpct.exists_bound_of_continuousOn hg_cont'.continuousOn
      refine ⟨max C₀ 1, by positivity, fun q hq ↦ ?_⟩
      have hbd : |g q.2.1 q.2.2| ≤ C₀ := by simpa [Real.norm_eq_abs] using hC₀ q hq
      exact hbd.trans (le_max_left C₀ 1)
    have hfin_bd : ∀ k : ℕ, ∃ Ck ≥ 0,
        ∀ q ∈ Q, |f (k + 1) q.1 q.2.1 q.2.2| ≤ Ck := fun k ↦ by
      have hc : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ |f (k + 1) q.1 q.2.1 q.2.2|) Q :=
        continuous_abs.comp_continuousOn (hf_cont (k + 1) (by omega))
      obtain ⟨C₀, hC₀⟩ := hQ_cpct.exists_bound_of_continuousOn hc
      refine ⟨max C₀ 0, le_max_right _ _, fun q hq ↦ ?_⟩
      have hbd : |f (k + 1) q.1 q.2.1 q.2.2| ≤ C₀ := by
        simpa [Real.norm_eq_abs] using hC₀ q hq
      exact hbd.trans (le_max_left C₀ 0)
    choose Cf hCf_nn hCf_bd using hfin_bd
    let Cfin : ℝ :=
      (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩ Cf
    refine ⟨max (Cg + 1) Cfin, lt_of_lt_of_le (by positivity) (le_max_left _ _),
      fun N hN u hu s hs t ht ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hmem : (u, s, t) ∈ Q := ⟨hu, hs, ht⟩
    by_cases hn : N₀ ≤ n
    · have hd := hN₀ n hn (u, s, t) hmem
      rw [Real.dist_eq] at hd
      dsimp only at hd
      rw [abs_sub_comm] at hd
      have htri : |f (n + 1) u s t| ≤ |g s t| + |f (n + 1) u s t - g s t| := by
        simpa [add_sub_cancel] using abs_add_le (g s t) (f (n + 1) u s t - g s t)
      have h1 : |f (n + 1) u s t| ≤ Cg + 1 := by linarith [hCg_bd (u, s, t) hmem]
      exact h1.trans (le_max_left _ _)
    · push Not at hn
      have hmem_fin : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      exact (hCf_bd n (u, s, t) hmem).trans
        ((Finset.le_sup' Cf hmem_fin).trans (le_max_right _ _))

private lemma goeBulkAlpha_pos_of_mem {N : ℕ} (hN : 1 ≤ N) {a₀ b₀ u : ℝ}
    (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hu : u ∈ Icc a₀ b₀) : 0 < goeBulkAlpha N u := by
  have hu_Ioo : u ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ha₀, hu.1], by linarith [hb₀, hu.2]⟩
  have hρ := stdSemicircleDensity_pos_iff.mpr hu_Ioo
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [goeBulkAlpha_def]; positivity

private lemma continuousOn_goeBulkCoord {N : ℕ} (hN : 1 ≤ N) {a₀ b₀ R : ℝ}
    (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ goeBulkCoord N q.1 q.2.1)
      (Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ goeBulkCoord N q.1 q.2.2)
      (Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ goeBulkAlpha N q.1)
      (Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) := by
  have hρ_cont : Continuous stdSemicircleDensity := by
    have heq : stdSemicircleDensity = fun u : ℝ ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - u ^ 2) :=
      funext stdSemicircleDensity_def
    rw [heq]; fun_prop
  have hα_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ goeBulkAlpha N q.1) := by
    have heq : (fun q : ℝ × ℝ × ℝ ↦ goeBulkAlpha N q.1) =
        fun q ↦ Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity q.1 := rfl
    rw [heq]
    exact continuous_const.mul (hρ_cont.comp continuous_fst)
  have hα_ne :
      ∀ q ∈ Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R), goeBulkAlpha N q.1 ≠ 0 :=
    fun _ hq ↦ (goeBulkAlpha_pos_of_mem hN ha₀ hb₀ hq.1).ne'
  refine ⟨ContinuousOn.add (by fun_prop)
      (ContinuousOn.div (by fun_prop) hα_cont.continuousOn hα_ne),
    ContinuousOn.add (by fun_prop)
      (ContinuousOn.div (by fun_prop) hα_cont.continuousOn hα_ne),
    hα_cont.continuousOn⟩

/-- Uniform bulk boundedness of `rescaledGoeS`, `rescaledGoeD`, `rescaledGoeISmooth`, and
`rescaledGoeI` across all `N ≥ 1` and
`(u, s, t) ∈ Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)`. -/
theorem exists_uniform_bulk_bound_rescaledGoe {a₀ b₀ R : ℝ}
    (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hR : 0 < R) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ∀ u ∈ Icc a₀ b₀, ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R,
        |rescaledGoeS N u s t| ≤ C ∧
        |rescaledGoeD N u s t| ≤ C ∧
        |rescaledGoeISmooth N u s t| ≤ C ∧
        |rescaledGoeI N u s t| ≤ C := by
  have hα_ne : ∀ N : ℕ, 1 ≤ N →
      ∀ q ∈ Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R), goeBulkAlpha N q.1 ≠ 0 :=
    fun _ hN _ hq ↦ (goeBulkAlpha_pos_of_mem hN ha₀ hb₀ hq.1).ne'
  obtain ⟨CS, _, hCS⟩ := exists_uniform_bulk_bound_of_tendstoUniformlyOn hR
    (f := rescaledGoeS) (fun N hN ↦ by
      obtain ⟨hc1, hc2, hcα⟩ := continuousOn_goeBulkCoord hN ha₀ hb₀ (R := R)
      exact (hcα.inv₀ (hα_ne N hN)).mul
        ((continuous_goeKernelS N).comp_continuousOn (hc1.prodMk hc2)))
    continuous_sineKernel (tendstoUniformlyOn_rescaledGoeS ha₀ hb₀ hR)
  obtain ⟨CD, _, hCD⟩ := exists_uniform_bulk_bound_of_tendstoUniformlyOn hR (f := rescaledGoeD)
    (fun N hN ↦ by
      obtain ⟨hc1, hc2, hcα⟩ := continuousOn_goeBulkCoord hN ha₀ hb₀ (R := R)
      exact ((hcα.inv₀ (hα_ne N hN)).pow 2).mul
        ((continuous_goeKernelD N).comp_continuousOn (hc1.prodMk hc2)))
    continuous_goeSineD (tendstoUniformlyOn_rescaledGoeD ha₀ hb₀ hR)
  obtain ⟨CIS, _, hCIS⟩ := exists_uniform_bulk_bound_of_tendstoUniformlyOn hR
    (f := rescaledGoeISmooth)
    (fun N hN ↦ by
      obtain ⟨hc1, hc2, _⟩ := continuousOn_goeBulkCoord hN ha₀ hb₀ (R := R)
      exact (continuous_goeKernelISmooth N).comp_continuousOn (hc1.prodMk hc2))
    continuous_goeSineISmooth (tendstoUniformlyOn_rescaledGoeISmooth ha₀ hb₀ hR)
  refine ⟨max (max CS CD) (CIS + 1), lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun N hN u hu s hs t ht ↦ ?_⟩
  have hskew : |skewSign (s - t)| ≤ 1 / 2 := by rw [skewSign_def]; split_ifs <;> norm_num
  have h4 : |rescaledGoeI N u s t| ≤ CIS + 1 := by
    rw [rescaledGoeI_eq_sub_skewSign (goeBulkAlpha_pos_of_mem hN ha₀ hb₀ hu) s t]
    exact ((abs_sub _ _).trans (add_le_add (hCIS N hN u hu s hs t ht) hskew)).trans (by linarith)
  exact ⟨(hCS N hN u hu s hs t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hCD N hN u hu s hs t ht).trans ((le_max_right _ _).trans (le_max_left _ _)),
    (hCIS N hN u hu s hs t ht).trans ((by linarith : CIS ≤ CIS + 1).trans (le_max_right _ _)),
    h4.trans (le_max_right _ _)⟩

end ProbabilityTheory

end
