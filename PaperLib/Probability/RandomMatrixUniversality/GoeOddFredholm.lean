module

public import PaperLib.Probability.RandomMatrixUniversality.GoeBulkFredholm
public import PaperLib.Probability.RandomMatrixUniversality.GoeOddPfaffian

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Odd-`N` Finite-Interval `2 × 2` Block GOE Fredholm Determinant Identity

This module establishes the odd-`N = 2 * m + 1` finite-interval `(Ioc a b) × Fin 2` `2 × 2` block
Fredholm determinant identity for the squared GOE expectation of `∏ i, (1 - h (x_i))` on rescaled
eigenvalues `x_i = √(N / 2) μ_i`, for any bounded continuous `h` supported on `Ioc a b`:
1. `goeOddS`, `goeOddD`, `goeOddISmooth`, `goeOddI`: the exact odd-`N` matrix kernel entries.
2. `goeOddD_swap`, `hasDerivAt_goeOddS_right`, `hasDerivAt_goeOddISmooth_left`,
   `goeOddISmooth_swap`, `goeOddI_swap`: derivative and antisymmetry relations.
3. `integral_goe_one_sub_sq_odd_eq_fredholmDet`:
   `(E[∏ i, (1 - h(x_i))])^2 = measureFredholmDet (twBlockMeasIoc a b)
     (fun p q ↦ h q.1 * blockKernel2 (goeOddS m) (goeOddD m) (goeOddI m) p q)`.
-/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix

namespace ProbabilityTheory

/-! ### Part 1: Odd-`N` GOE `2 × 2` matrix kernel `(goeOddS, goeOddD, goeOddI)` -/

/-- The `(1, 1)` entry `S_{2m+1}(x, y)` of the odd-`N = 2m + 1` finite-`N` GOE matrix kernel. -/
def goeOddS (m : ℕ) (x y : ℝ) : ℝ :=
  gueHermiteKernel (2 * m + 1) x y +
    Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
      TauCeti.hermiteFunction (2 * m) x * hermiteEps (2 * m + 1) y +
    (hermitePsiTotal (2 * m))⁻¹ * TauCeti.hermiteFunction (2 * m) x

/-- Definitional expansion of `ProbabilityTheory.goeOddS`. -/
theorem goeOddS_def (m : ℕ) (x y : ℝ) :
    goeOddS m x y =
      gueHermiteKernel (2 * m + 1) x y +
        Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
          TauCeti.hermiteFunction (2 * m) x * hermiteEps (2 * m + 1) y +
        (hermitePsiTotal (2 * m))⁻¹ * TauCeti.hermiteFunction (2 * m) x := rfl

/-- The `(1, 2)` entry `D_{2m+1}(x, y) = -∂_y S_{2m+1}(x, y)` of the odd-`N` GOE kernel. -/
def goeOddD (m : ℕ) (x y : ℝ) : ℝ :=
  -(∑ k ∈ Finset.range (2 * m + 1),
      TauCeti.hermiteFunction k x * deriv (TauCeti.hermiteFunction k) y) -
    Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
      TauCeti.hermiteFunction (2 * m) x * TauCeti.hermiteFunction (2 * m + 1) y

/-- Definitional expansion of `ProbabilityTheory.goeOddD`. -/
theorem goeOddD_def (m : ℕ) (x y : ℝ) :
    goeOddD m x y =
      -(∑ k ∈ Finset.range (2 * m + 1),
          TauCeti.hermiteFunction k x * deriv (TauCeti.hermiteFunction k) y) -
        Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
          TauCeti.hermiteFunction (2 * m) x * TauCeti.hermiteFunction (2 * m + 1) y := rfl

private lemma goeOddD_eq_antisymm_sum (n : ℕ) (x y : ℝ) :
    (∑ k ∈ Finset.range (n + 1),
        TauCeti.hermiteFunction k x * deriv (TauCeti.hermiteFunction k) y) +
      Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) *
        TauCeti.hermiteFunction n x * TauCeti.hermiteFunction (n + 1) y =
      ∑ j ∈ Finset.range n,
        Real.sqrt (((j + 1 : ℕ) : ℝ) / 2) *
          (TauCeti.hermiteFunction (j + 1) x * TauCeti.hermiteFunction j y -
            TauCeti.hermiteFunction j x * TauCeti.hermiteFunction (j + 1) y) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, TauCeti.deriv_hermiteFunction 0 y, Nat.cast_zero, zero_div,
      Real.sqrt_zero, zero_mul, zero_sub, Nat.cast_one]
    ring
  | succ n ih =>
    have hlhs : ∑ k ∈ Finset.range (n + 1 + 1),
        TauCeti.hermiteFunction k x * deriv (TauCeti.hermiteFunction k) y =
      (∑ k ∈ Finset.range (n + 1),
        TauCeti.hermiteFunction k x * deriv (TauCeti.hermiteFunction k) y) +
      TauCeti.hermiteFunction (n + 1) x * deriv (TauCeti.hermiteFunction (n + 1)) y :=
      Finset.sum_range_succ _ _
    have hrhs : ∑ j ∈ Finset.range (n + 1),
        Real.sqrt (((j + 1 : ℕ) : ℝ) / 2) *
          (TauCeti.hermiteFunction (j + 1) x * TauCeti.hermiteFunction j y -
            TauCeti.hermiteFunction j x * TauCeti.hermiteFunction (j + 1) y) =
      (∑ j ∈ Finset.range n,
        Real.sqrt (((j + 1 : ℕ) : ℝ) / 2) *
          (TauCeti.hermiteFunction (j + 1) x * TauCeti.hermiteFunction j y -
            TauCeti.hermiteFunction j x * TauCeti.hermiteFunction (j + 1) y)) +
      Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) *
        (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction n y -
          TauCeti.hermiteFunction n x * TauCeti.hermiteFunction (n + 1) y) :=
      Finset.sum_range_succ _ _
    rw [hlhs, hrhs, ← ih]
    have hd := TauCeti.deriv_hermiteFunction (n + 1) y
    simp only [Nat.add_sub_cancel] at hd
    rw [hd]
    push_cast
    ring

/-- Antisymmetry of `goeOddD`: `D_{2m+1}(y, x) = -D_{2m+1}(x, y)`. -/
theorem goeOddD_swap (m : ℕ) (x y : ℝ) :
    goeOddD m y x = -goeOddD m x y := by
  have h : ∀ u v : ℝ, goeOddD m u v =
      -(∑ j ∈ Finset.range (2 * m),
          Real.sqrt (((j + 1 : ℕ) : ℝ) / 2) *
            (TauCeti.hermiteFunction (j + 1) u * TauCeti.hermiteFunction j v -
              TauCeti.hermiteFunction j u * TauCeti.hermiteFunction (j + 1) v)) := fun u v ↦ by
    rw [goeOddD_def, ← goeOddD_eq_antisymm_sum (2 * m) u v]; ring
  rw [h y x, h x y, neg_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Continuity of `x ↦ goeOddS m x y`. -/
theorem continuous_goeOddS_left (m : ℕ) (y : ℝ) :
    Continuous (fun x ↦ goeOddS m x y) := by
  have hfun : (fun x ↦ goeOddS m x y) = fun x ↦
      (∑ k ∈ Finset.range (2 * m + 1),
        TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k y) +
      Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
        TauCeti.hermiteFunction (2 * m) x * hermiteEps (2 * m + 1) y +
      (hermitePsiTotal (2 * m))⁻¹ * TauCeti.hermiteFunction (2 * m) x :=
    funext fun x ↦ by simp only [goeOddS_def, gueHermiteKernel_def]
  rw [hfun]
  exact ((continuous_finsetSum _ fun k _ ↦
      (TauCeti.continuous_hermiteFunction k).mul continuous_const).add
    (((continuous_const.mul (TauCeti.continuous_hermiteFunction (2 * m))).mul
      continuous_const))).add
    (continuous_const.mul (TauCeti.continuous_hermiteFunction (2 * m)))

/-- Right partial derivative of `goeOddS`: `∂_y S_{2m+1}(x, y) = -D_{2m+1}(x, y)`. -/
theorem hasDerivAt_goeOddS_right (m : ℕ) (x y : ℝ) :
    HasDerivAt (goeOddS m x) (-goeOddD m x y) y := by
  have hfun : goeOddS m x = fun t ↦
      (∑ k ∈ Finset.range (2 * m + 1),
        TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k t) +
      Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
        TauCeti.hermiteFunction (2 * m) x * hermiteEps (2 * m + 1) t +
      (hermitePsiTotal (2 * m))⁻¹ * TauCeti.hermiteFunction (2 * m) x :=
    funext fun t ↦ by simp only [goeOddS_def, gueHermiteKernel_def]
  rw [hfun]
  have h1 : HasDerivAt
      (fun t ↦ ∑ k ∈ Finset.range (2 * m + 1),
        TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k t)
      (∑ k ∈ Finset.range (2 * m + 1),
        TauCeti.hermiteFunction k x * deriv (TauCeti.hermiteFunction k) y) y :=
    HasDerivAt.fun_sum (u := Finset.range (2 * m + 1)) fun k _ ↦
      ((TauCeti.hasDerivAt_hermiteFunction k y).differentiableAt.hasDerivAt).const_mul _
  have h2 : HasDerivAt
      (fun t ↦ Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
        TauCeti.hermiteFunction (2 * m) x * hermiteEps (2 * m + 1) t)
      (Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
        TauCeti.hermiteFunction (2 * m) x * TauCeti.hermiteFunction (2 * m + 1) y) y :=
    (hasDerivAt_hermiteEps (2 * m + 1) y).const_mul _
  have h3 : HasDerivAt
      (fun _ : ℝ ↦ (hermitePsiTotal (2 * m))⁻¹ * TauCeti.hermiteFunction (2 * m) x) 0 y :=
    hasDerivAt_const y _
  refine ((h1.add h2).add h3).congr_deriv ?_
  rw [goeOddD_def]; ring

/-- The smooth part `I_{2m+1}^{\text{smooth}}(x, y) = ∫_{y}^{x} S_{2m+1}(t, y) dt` of the
`(2, 1)` entry of the odd-`N` GOE matrix kernel. -/
def goeOddISmooth (m : ℕ) (x y : ℝ) : ℝ :=
  ∫ t in y..x, goeOddS m t y

/-- Definitional expansion of `ProbabilityTheory.goeOddISmooth`. -/
theorem goeOddISmooth_def (m : ℕ) (x y : ℝ) :
    goeOddISmooth m x y = ∫ t in y..x, goeOddS m t y := rfl

/-- Left partial derivative of `goeOddISmooth`:
`∂_x I_{2m+1}^{\text{smooth}}(x, y) = S_{2m+1}(x, y)`. -/
theorem hasDerivAt_goeOddISmooth_left (m : ℕ) (x y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ goeOddISmooth m u y) (goeOddS m x y) x := by
  have hfun : (fun u : ℝ ↦ goeOddISmooth m u y) = fun u ↦ ∫ t in y..u, goeOddS m t y :=
    funext fun u ↦ goeOddISmooth_def m u y
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_goeOddS_left m y).intervalIntegrable y x)
    ((continuous_goeOddS_left m y).stronglyMeasurableAtFilter volume (𝓝 x))
    (continuous_goeOddS_left m y).continuousAt

/-- The full `(2, 1)` entry `I_{2m+1}(x, y) = I_{2m+1}^{\text{smooth}}(x, y) - skewSign (x - y)`
of the odd-`N` GOE matrix kernel. -/
def goeOddI (m : ℕ) (x y : ℝ) : ℝ :=
  goeOddISmooth m x y - skewSign (x - y)

/-- Definitional expansion of `ProbabilityTheory.goeOddI`. -/
theorem goeOddI_def (m : ℕ) (x y : ℝ) :
    goeOddI m x y = goeOddISmooth m x y - skewSign (x - y) := rfl

@[simp] theorem goeOddD_self (m : ℕ) (x : ℝ) : goeOddD m x x = 0 := by
  have h := goeOddD_swap m x x
  linarith

@[simp] theorem goeOddISmooth_self (m : ℕ) (x : ℝ) : goeOddISmooth m x x = 0 := by
  simp [goeOddISmooth_def]

@[simp] theorem goeOddI_self (m : ℕ) (x : ℝ) : goeOddI m x x = 0 := by
  simp [goeOddI_def, skewSign_def]

/-! ### Part 2: Bordered dual helpers and odd-`N` Fredholm determinant identity -/

private lemma fin2_cases_odd (c : Fin 2) : c = 0 ∨ c = 1 := by omega

private def goeOddPsi (m : ℕ) (k : Fin (2 * m + 1)) (t : ℝ) : ℝ :=
  TauCeti.hermiteFunction k.val t

private def goeOddPsiStar (m : ℕ) (i : Fin (2 * m + 2)) (t : ℝ) : ℝ :=
  ∑ k : Fin (2 * m + 1), hermiteBorderedInv m i k.castSucc * goeOddPsi m k t

private lemma tridiag_mul_hermiteFunction_last_odd (m : ℕ) (y : ℝ) :
    let N := 2 * m + 1
    (hermiteTridiagInv N).mulVec
        (fun k : Fin N ↦ TauCeti.hermiteFunction k.val y) ⟨N - 1, by omega⟩ =
      deriv (TauCeti.hermiteFunction (N - 1)) y +
        Real.sqrt ((N : ℝ) / 2) * TauCeti.hermiteFunction N y := by
  intro N
  have hnot : ¬ ((⟨N - 1, by omega⟩ : Fin N).val + 1 < N) := by dsimp; omega
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · dsimp [N]
    rw [hermiteTridiagInv_mulVec_apply]
    simp [TauCeti.deriv_hermiteFunction 0 y]
  · have hpos : 0 < (⟨N - 1, by omega⟩ : Fin N).val := by dsimp [N]; omega
    rw [hermiteTridiagInv_mulVec_apply, dite_eq_left hpos, dite_eq_right hnot,
      TauCeti.deriv_hermiteFunction (N - 1) y, Nat.sub_add_cancel (by omega : 1 ≤ N)]
    have h1 : (((N - 1 : ℕ) : ℝ) / 2) = ((N - 1 : ℕ) : ℝ) * (1 / 2) := by ring
    have h2 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
    dsimp only; rw [h1, h2]; ring

private lemma goeOdd_psiStar_eval (m : ℕ) (i : Fin (2 * m + 1)) (y : ℝ) :
    let N := 2 * m + 1
    let J := hermiteBorderedInv m
    (∑ k : Fin N, J i.castSucc k.castSucc * TauCeti.hermiteFunction k.val y) =
      if i.val + 1 < N then deriv (TauCeti.hermiteFunction i.val) y
      else deriv (TauCeti.hermiteFunction (2 * m)) y +
        Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * m + 1) y := by
  intro N J
  have hrow : (∑ k : Fin N, J i.castSucc k.castSucc * TauCeti.hermiteFunction k.val y) =
      (hermiteTridiagInv N).mulVec (fun k : Fin N ↦ TauCeti.hermiteFunction k.val y) i := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [J]
    rw [hermiteBorderedInv_def, Matrix.of_apply,
      dite_eq_left (show i.castSucc.val < N from i.isLt),
      dite_eq_left (show k.castSucc.val < N from k.isLt)]
    rfl
  rw [hrow]
  by_cases hi : i.val + 1 < N
  · rw [ite_eq_left hi]; exact tridiag_mul_hermiteFunction_lt N i hi y
  · rw [ite_eq_right hi]
    have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp [N]; omega)
    rw [hi_eq]; exact tridiag_mul_hermiteFunction_last_odd m y

private lemma goeOdd_S_eq_dual (m : ℕ) (x y : ℝ) :
    (∑ i : Fin (2 * m + 1), goeOddPsi m i x *
        (skewEps (goeOddPsiStar m i.castSucc) y -
          hermiteBorderedInv m i.castSucc ⟨2 * m + 1, by omega⟩)) =
      goeOddS m x y := by
  let N := 2 * m + 1
  let M := 2 * m + 2
  let J := hermiteBorderedInv m
  let last : Fin M := ⟨N, by omega⟩
  have hterm : ∀ i : Fin N,
      goeOddPsi m i x * (skewEps (goeOddPsiStar m i.castSucc) y - J i.castSucc last) =
        goeOddPsi m i x * goeOddPsi m i y +
          (if i.val + 1 = N then
            Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * goeOddPsi m i x * hermiteEps N y +
              (hermitePsiTotal (2 * m))⁻¹ * goeOddPsi m i x else 0) := fun i ↦ by
    have hfun : goeOddPsiStar m i.castSucc = fun t ↦
        if i.val + 1 < N then deriv (TauCeti.hermiteFunction i.val) t
        else deriv (TauCeti.hermiteFunction (2 * m)) t +
          Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * m + 1) t :=
      funext fun t ↦ goeOdd_psiStar_eval m i t
    by_cases hi : i.val + 1 < N
    · have hne : i.val + 1 ≠ N := hi.ne
      have hψs : goeOddPsiStar m i.castSucc = deriv (TauCeti.hermiteFunction i.val) :=
        funext fun t ↦ by rw [hfun]; dsimp only; rw [ite_eq_left hi]
      have hJ : J i.castSucc last = 0 := by
        dsimp only [J]
        rw [hermiteBorderedInv_def, Matrix.of_apply,
          dite_eq_left (show i.castSucc.val < N from i.isLt),
          dite_eq_right (show ¬ last.val < N by simp [last])]
        rw [ite_eq_right (by dsimp [N] at hi ⊢; omega)]
      rw [hψs, skewEps_deriv_hermiteFunction, hJ, sub_zero, ite_eq_right hne, add_zero]
      rfl
    · have heq : i.val + 1 = N := by have := i.isLt; omega
      have hψs : goeOddPsiStar m i.castSucc = fun t ↦
          deriv (TauCeti.hermiteFunction (2 * m)) t +
          Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * m + 1) t :=
        funext fun t ↦ by rw [hfun]; dsimp only; rw [ite_eq_right hi]
      have hint1 := integrable_deriv_hermiteFunction (2 * m)
      have hint2 := (TauCeti.integrable_hermiteFunction (2 * m + 1)).const_mul
        (Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2))
      have heps_add : skewEps (goeOddPsiStar m i.castSucc) y =
          TauCeti.hermiteFunction (2 * m) y +
            Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * hermiteEps (2 * m + 1) y := by
        rw [hψs, show (fun t ↦ deriv (TauCeti.hermiteFunction (2 * m)) t +
              Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * m + 1) t) =
            (deriv (TauCeti.hermiteFunction (2 * m)) +
              fun t ↦ Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
                TauCeti.hermiteFunction (2 * m + 1) t) from rfl,
          skewEps_eq_integral_skewSign (hint1.add hint2)]
        have hpt : (fun t ↦ skewSign (y - t) * (deriv (TauCeti.hermiteFunction (2 * m)) +
              fun z ↦ Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
                TauCeti.hermiteFunction (2 * m + 1) z) t) =
            fun t ↦ skewSign (y - t) * deriv (TauCeti.hermiteFunction (2 * m)) t +
              Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
                (skewSign (y - t) * TauCeti.hermiteFunction (2 * m + 1) t) :=
          funext fun t ↦ by dsimp only [Pi.add_apply]; ring
        have hm : Measurable (fun t ↦ skewSign (y - t)) :=
          measurable_skewSign_bulk.comp (measurable_const.sub measurable_id)
        have hI1 : Integrable (fun t ↦ skewSign (y - t) *
            deriv (TauCeti.hermiteFunction (2 * m)) t) :=
          (hint1.norm.const_mul (1 / 2)).mono'
            (hm.aestronglyMeasurable.mul hint1.aestronglyMeasurable)
            (Eventually.of_forall fun t ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              rw [skewSign_def]; split_ifs <;> norm_num)
        have hI2 : Integrable (fun t ↦ Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) *
            (skewSign (y - t) * TauCeti.hermiteFunction (2 * m + 1) t)) :=
          (((TauCeti.integrable_hermiteFunction (2 * m + 1)).norm.const_mul (1 / 2)).mono'
            (hm.aestronglyMeasurable.mul
              (TauCeti.continuous_hermiteFunction (2 * m + 1)).aestronglyMeasurable)
            (Eventually.of_forall fun t ↦ by
              rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Real.norm_eq_abs]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              rw [skewSign_def]; split_ifs <;> norm_num)).const_mul _
        rw [hpt, integral_add hI1 hI2, integral_const_mul,
          ← skewEps_eq_integral_skewSign hint1, skewEps_deriv_hermiteFunction,
          ← skewEps_eq_integral_skewSign (TauCeti.integrable_hermiteFunction (2 * m + 1)),
          hermiteEps_def]
      have hJ : J i.castSucc last = -(hermitePsiTotal (2 * m))⁻¹ := by
        dsimp only [J]
        rw [hermiteBorderedInv_def, Matrix.of_apply,
          dite_eq_left (show i.castSucc.val < N from i.isLt),
          dite_eq_right (show ¬ last.val < N by simp [last])]
        rw [ite_eq_left (by dsimp [N] at heq ⊢; omega)]
      have hval : i.val = 2 * m := by dsimp [N] at heq; omega
      rw [heps_add, hJ, ite_eq_left heq]; dsimp only [goeOddPsi]; rw [hval]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
  have hgue : ∑ i : Fin N, goeOddPsi m i x * goeOddPsi m i y =
      gueHermiteKernel (2 * m + 1) x y := by
    rw [gueHermiteKernel_def, ← Fin.sum_univ_eq_sum_range]; rfl
  have hrank : ∑ i : Fin N, (if i.val + 1 = N then
        Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * goeOddPsi m i x * hermiteEps N y +
          (hermitePsiTotal (2 * m))⁻¹ * goeOddPsi m i x else 0) =
      Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * m) x *
        hermiteEps (2 * m + 1) y +
      (hermitePsiTotal (2 * m))⁻¹ * TauCeti.hermiteFunction (2 * m) x := by
    rw [Finset.sum_eq_single ⟨2 * m, by dsimp [N]; omega⟩
      (fun i _ hi ↦ ite_eq_right fun h ↦ hi (Fin.ext (by dsimp [N] at h ⊢; omega)))
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    exact ite_eq_left (by dsimp [N])
  rw [hgue, hrank, goeOddS_def]; ring

private lemma goeOdd_D_eq_dual (m : ℕ) (x y : ℝ) :
    -(∑ i : Fin (2 * m + 1), goeOddPsi m i x * goeOddPsiStar m i.castSucc y) =
      goeOddD m x y := by
  let N := 2 * m + 1
  let J := hermiteBorderedInv m
  let c : Fin N → Fin N → ℝ := fun i k ↦ J i.castSucc k.castSucc
  have hder1 : HasDerivAt (fun t ↦ ∑ i : Fin N, goeOddPsi m i x *
        (skewEps (goeOddPsiStar m i.castSucc) t - J i.castSucc ⟨N, by omega⟩))
      (∑ i : Fin N, goeOddPsi m i x * goeOddPsiStar m i.castSucc y) y :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((hasDerivAt_skewEps (hermiteDual_continuous (Matrix.of c) i)
        (hermiteDual_integrable (Matrix.of c) i) y).sub_const _).const_mul (goeOddPsi m i x)
  have hfun : (fun t ↦ ∑ i : Fin N, goeOddPsi m i x *
        (skewEps (goeOddPsiStar m i.castSucc) t - J i.castSucc ⟨N, by omega⟩)) =
      goeOddS m x :=
    funext (goeOdd_S_eq_dual m x)
  rw [hfun] at hder1
  have h2 := hasDerivAt_goeOddS_right m x y
  linarith [hder1.unique h2]

private lemma goeOdd_dual_antisym (m : ℕ) (u v : ℝ) :
    let F : ℝ → ℝ → ℝ := fun a b ↦
      (∑ i : Fin (2 * m + 1), skewEps (goeOddPsi m i) a *
        (skewEps (goeOddPsiStar m i.castSucc) b -
          hermiteBorderedInv m i.castSucc ⟨2 * m + 1, by omega⟩)) -
      skewEps (goeOddPsiStar m ⟨2 * m + 1, by omega⟩) b
    F u v = -F v u := by
  intro F
  let N := 2 * m + 1
  let M := 2 * m + 2
  let J := hermiteBorderedInv m
  let last : Fin M := ⟨N, by omega⟩
  have hsplit : ∀ a b : ℝ, F a b =
      (∑ i : Fin N, ∑ k : Fin N, J i.castSucc k.castSucc *
        (skewEps (goeOddPsi m i) a * skewEps (goeOddPsi m k) b)) -
      (∑ i : Fin N, skewEps (goeOddPsi m i) a * J i.castSucc last) -
      skewEps (goeOddPsiStar m last) b := fun a b ↦ by
    dsimp only [F]
    have heps : ∀ i : Fin N, skewEps (goeOddPsiStar m i.castSucc) b =
        ∑ k : Fin N, J i.castSucc k.castSucc * skewEps (goeOddPsi m k) b := fun i ↦
      skewEps_linear_comb (fun k ↦ J i.castSucc k.castSucc) (goeOddPsi m)
        (fun k ↦ TauCeti.integrable_hermiteFunction k.val) b
    simp_rw [mul_sub, Finset.sum_sub_distrib, heps, Finset.mul_sum]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hlast_skew : ∀ a : ℝ,
      (∑ i : Fin N, skewEps (goeOddPsi m i) a * J i.castSucc last) =
        -skewEps (goeOddPsiStar m last) a := fun a ↦ by
    have heps : skewEps (goeOddPsiStar m last) a =
        ∑ i : Fin N, J last i.castSucc * skewEps (goeOddPsi m i) a :=
      skewEps_linear_comb (fun i ↦ J last i.castSucc) (goeOddPsi m)
        (fun i ↦ TauCeti.integrable_hermiteFunction i.val) a
    rw [heps, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hJt := congrFun (congrFun (hermiteBorderedInv_transpose m) last) i.castSucc
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hJt
    have hij : J i.castSucc last = -J last i.castSucc := by dsimp only [J] at *; exact hJt
    rw [hij]; ring
  have hquad : (∑ i : Fin N, ∑ k : Fin N, J i.castSucc k.castSucc *
        (skewEps (goeOddPsi m i) u * skewEps (goeOddPsi m k) v)) =
      -(∑ i : Fin N, ∑ k : Fin N, J i.castSucc k.castSucc *
        (skewEps (goeOddPsi m i) v * skewEps (goeOddPsi m k) u)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hJt := congrFun (congrFun (hermiteBorderedInv_transpose m) i.castSucc) k.castSucc
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hJt
    have hik : J k.castSucc i.castSucc = -J i.castSucc k.castSucc := by
      dsimp only [J] at *; exact hJt
    rw [hik]; ring
  rw [hsplit u v, hsplit v u, hquad, hlast_skew u, hlast_skew v]; ring

private lemma goeOdd_ISmooth_eq_dual (m : ℕ) (x y : ℝ) :
    (∑ i : Fin (2 * m + 1), skewEps (goeOddPsi m i) x *
        (skewEps (goeOddPsiStar m i.castSucc) y -
          hermiteBorderedInv m i.castSucc ⟨2 * m + 1, by omega⟩)) -
      skewEps (goeOddPsiStar m ⟨2 * m + 1, by omega⟩) y =
      goeOddISmooth m x y := by
  let N := 2 * m + 1
  let F : ℝ → ℝ → ℝ := fun u v ↦
    (∑ i : Fin N, skewEps (goeOddPsi m i) u *
        (skewEps (goeOddPsiStar m i.castSucc) v -
          hermiteBorderedInv m i.castSucc ⟨N, by omega⟩)) -
      skewEps (goeOddPsiStar m ⟨N, by omega⟩) v
  have hder : ∀ u : ℝ, HasDerivAt (fun t ↦ F t y) (goeOddS m u y) u := fun u ↦ by
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction i.val)
        (TauCeti.integrable_hermiteFunction i.val) u).mul_const _).sub_const _).congr_deriv ?_
    exact goeOdd_S_eq_dual m u y
  have hdiag : F y y = 0 := by have h := goeOdd_dual_antisym m y y; linarith
  have hdiff : ∀ u : ℝ, HasDerivAt (fun t ↦ F t y - goeOddISmooth m t y) 0 u := fun u ↦
    ((hder u).sub (hasDerivAt_goeOddISmooth_left m u y)).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hdiff u).differentiableAt)
    (fun u ↦ (hdiff u).deriv) x y
  have hdiag_I : goeOddISmooth m y y = 0 := by
    rw [goeOddISmooth_def, intervalIntegral.integral_same]
  linarith [hconst]

/-- Antisymmetry of `goeOddISmooth`:
`I_{2m+1}^{\text{smooth}}(y, x) = -I_{2m+1}^{\text{smooth}}(x, y)`. -/
theorem goeOddISmooth_swap (m : ℕ) (x y : ℝ) :
    goeOddISmooth m y x = -goeOddISmooth m x y := by
  rw [← goeOdd_ISmooth_eq_dual m y x, ← goeOdd_ISmooth_eq_dual m x y]
  exact goeOdd_dual_antisym m y x

/-- Antisymmetry of `goeOddI`: `I_{2m+1}(y, x) = -I_{2m+1}(x, y)`. -/
theorem goeOddI_swap (m : ℕ) (x y : ℝ) :
    goeOddI m y x = -goeOddI m x y := by
  rw [goeOddI_def, goeOddI_def, goeOddISmooth_swap,
    show y - x = -(x - y) by ring, skewSign_neg]; ring

private lemma goeOdd_St_eq_dual (m : ℕ) (x y : ℝ) :
    -(∑ i : Fin (2 * m + 1), skewEps (goeOddPsi m i) x * goeOddPsiStar m i.castSucc y) +
        goeOddPsiStar m ⟨2 * m + 1, by omega⟩ y =
      goeOddS m y x := by
  let N := 2 * m + 1
  let M := 2 * m + 2
  let J := hermiteBorderedInv m
  let last : Fin M := ⟨N, by omega⟩
  have hpsi_cont : ∀ i : Fin M, Continuous (goeOddPsiStar m i) := fun i ↦
    continuous_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
      continuous_const.mul (TauCeti.continuous_hermiteFunction k.val)
  have hpsi_int : ∀ i : Fin M, Integrable (goeOddPsiStar m i) volume := fun i ↦
    integrable_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
      (TauCeti.integrable_hermiteFunction k.val).const_mul _
  have hder1 : HasDerivAt
      (fun t ↦ (∑ i : Fin N, skewEps (goeOddPsi m i) x *
          (skewEps (goeOddPsiStar m i.castSucc) t - J i.castSucc last)) -
        skewEps (goeOddPsiStar m last) t)
      ((∑ i : Fin N, skewEps (goeOddPsi m i) x * goeOddPsiStar m i.castSucc y) -
        goeOddPsiStar m last y) y :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((hasDerivAt_skewEps (hpsi_cont i.castSucc) (hpsi_int i.castSucc) y).sub_const _).const_mul
        (skewEps (goeOddPsi m i) x)).sub
      (hasDerivAt_skewEps (hpsi_cont last) (hpsi_int last) y)
  have hfun :
      (fun t ↦ (∑ i : Fin N, skewEps (goeOddPsi m i) x *
          (skewEps (goeOddPsiStar m i.castSucc) t - J i.castSucc last)) -
        skewEps (goeOddPsiStar m last) t) =
        fun t ↦ -goeOddISmooth m t x := funext fun t ↦ by
    rw [goeOdd_ISmooth_eq_dual m x t, goeOddISmooth_swap]
  rw [hfun] at hder1
  have h2 := (hasDerivAt_goeOddISmooth_left m y x).neg
  linarith [hder1.unique h2]

/-- **Odd-`N` finite-interval `2 × 2` block GOE Fredholm determinant identity**: for `N = 2m + 1`
and any bounded continuous `h` supported on `Ioc a b` (`a < b`), the squared GOE expectation of
`∏ i, (1 - h (x_i))` on `x_i = √(N / 2) μ_i` equals
`measureFredholmDet (twBlockMeasIoc a b) (fun p q ↦ h q.1 * blockKernel2 S D I p q)`. -/
theorem integral_goe_one_sub_sq_odd_eq_fredholmDet (m : ℕ) {a b : ℝ} (hab : a < b)
    {h : ℝ → ℝ} (hh_cont : Continuous h) {Ch : ℝ} (hh_bd : ∀ x, |h x| ≤ Ch)
    (hh_supp : ∀ x, x ∉ Ioc a b → h x = 0) :
    let N := 2 * m + 1
    (∫ g, (∏ i : Fin N, (1 - h (Real.sqrt ((N : ℝ) / 2) *
        (TauCeti.Probability.isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)))) ∂(gaussianMatrixMeasure N)) ^ 2 =
      measureFredholmDet (twBlockMeasIoc a b)
        (fun p q ↦ h q.1 * blockKernel2 (goeOddS m) (goeOddD m) (goeOddI m) p q) := by
  intro N
  let M : ℕ := 2 * m + 2
  have hh_meas : Measurable h := hh_cont.measurable
  have h1mh_meas : Measurable (fun x ↦ 1 - h x) := measurable_const.sub hh_meas
  have h1mh_bd : ∃ C, ∀ x, |1 - h x| ≤ C := ⟨1 + Ch, fun x ↦
    (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (hh_bd x) 1)⟩
  rw [integral_goe_rescaled_prod_odd_sq_eq_det m h1mh_meas h1mh_bd]
  let ψ : Fin N → ℝ → ℝ := fun k x ↦ TauCeti.hermiteFunction k.val x
  let J : Matrix (Fin M) (Fin M) ℝ := hermiteBorderedInv m
  let last : Fin M := ⟨N, by dsimp [M, N]; omega⟩
  let ψstar : Fin M → ℝ → ℝ := fun i y ↦ ∑ k : Fin N, J i k.castSucc * ψ k y
  let α : Fin M → ℝ := fun i ↦ J i last
  let B_inf : Matrix (Fin M) (Fin M) ℝ := borderedSkewGram Set.univ ψ
  let B_w : Matrix (Fin M) (Fin M) ℝ := borderedSkewGram Set.univ (fun k x ↦ (1 - h x) * ψ k x)
  obtain ⟨_, hJB⟩ := borderedSkewGram_hermiteFunction_univ_mul_inv m
  have hJB' : J * B_inf = 1 := hJB
  let f : Fin M → (ℝ × Fin 2) → ℝ := fun j p ↦
    if hj : j.val < N then
      if p.2 = 0 then ψ ⟨j.val, hj⟩ p.1
      else skewEps (ψ ⟨j.val, hj⟩) p.1 -
        ∫ z in Ioc a b, skewSign (p.1 - z) * h z * ψ ⟨j.val, hj⟩ z
    else if p.2 = 0 then 0 else -1
  let g : Fin M → (ℝ × Fin 2) → ℝ := fun i q ↦
    if q.2 = 0 then h q.1 * (skewEps (ψstar i) q.1 - α i) else -h q.1 * ψstar i q.1
  let R : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦ ∑ i : Fin M, f i p * g i q
  let L : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦
    if p.2 = 1 ∧ q.2 = 0 then -h q.1 * skewSign (p.1 - q.1) else 0
  have hψ_bd : ∀ k : Fin N, ∃ B ≥ 0, ∀ x, |ψ k x| ≤ B := fun k ↦
    bounded_hermiteFunction_bulk k.val
  have heps_bd : ∀ k : Fin N, ∃ B ≥ 0, ∀ x, |skewEps (ψ k) x| ≤ B := fun k ↦ by
    simpa [hermiteEps_def] using bounded_hermiteEps_bulk k.val
  have hf_int_z : ∀ j : Fin N, ∀ x : ℝ,
      Integrable (fun z ↦ skewSign (x - z) * h z * ψ j z) (volume.restrict (Ioc a b)) := by
    intro j x
    obtain ⟨Bj, _, hBj⟩ := hψ_bd j
    refine IntegrableOn.integrable (IntegrableOn.of_bound (by simp) ?_ ((1 / 2 : ℝ) * Ch * Bj) ?_)
    · exact (((measurable_skewSign_bulk.comp (measurable_const.sub measurable_id)).mul hh_meas).mul
        (TauCeti.continuous_hermiteFunction j.val).measurable).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hs : |skewSign (x - z)| ≤ 1 / 2 := by rw [skewSign_def]; split_ifs <;> norm_num
      exact mul_le_mul (mul_le_mul hs (hh_bd z) (abs_nonneg _) (by norm_num))
        (hBj z) (abs_nonneg _) (by
          have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hh_bd 0)
          positivity)
  have hf_bd :
      ∀ j : Fin M, ∃ Bf ≥ 0, ∀ p : ℝ × Fin 2, p.1 ∈ Ioc a b → |f j p| ≤ Bf := by
    intro j
    by_cases hj : j.val < N
    · let j' : Fin N := ⟨j.val, hj⟩
      obtain ⟨B1, hB1, hbd1⟩ := hψ_bd j'
      obtain ⟨B2, hB2, hbd2⟩ := heps_bd j'
      have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hh_bd 0)
      let len := max (b - a) 0
      refine ⟨B1 + B2 + ((1 / 2 : ℝ) * Ch * B1) * len, by positivity, fun ⟨x, c⟩ _ ↦ ?_⟩
      dsimp only [f]; rw [dite_eq_left hj]
      rcases fin2_cases_odd c with rfl | rfl
      · simp only [↓reduceIte]
        have hnn : 0 ≤ ((1 / 2 : ℝ) * Ch * B1) * len :=
          mul_nonneg (by positivity) (le_max_right _ _)
        exact (hbd1 x).trans (by linarith)
      · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
        refine (abs_sub _ _).trans (add_le_add ((hbd2 x).trans (by linarith)) ?_)
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle : ∫ z in Ioc a b, ‖skewSign (x - z) * h z * ψ j' z‖ ≤
            ∫ _ in Ioc a b, ((1 / 2 : ℝ) * Ch * B1) := by
          refine setIntegral_mono_on (hf_int_z j' x).norm
            (integrableOn_const (hs := by simp)) measurableSet_Ioc fun z _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hs : |skewSign (x - z)| ≤ 1 / 2 := by rw [skewSign_def]; split_ifs <;> norm_num
          exact mul_le_mul (mul_le_mul hs (hh_bd z) (abs_nonneg _) (by norm_num))
            (hbd1 z) (abs_nonneg _) (by positivity)
        refine hle.trans ?_
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (by dsimp only [len]; exact le_max_left _ _) (by positivity)
    · refine ⟨1, zero_le_one, fun ⟨_, c⟩ _ ↦ ?_⟩
      dsimp only [f]; rw [dite_eq_right hj]
      rcases fin2_cases_odd c with rfl | rfl <;> simp
  have hg_bd :
      ∀ i : Fin M, ∃ Bg ≥ 0, ∀ q : ℝ × Fin 2, q.1 ∈ Ioc a b → |g i q| ≤ Bg := by
    intro i
    have hψs_bd : ∃ B ≥ 0, ∀ x, |ψstar i x| ≤ B := by
      choose B hB hbd using hψ_bd
      refine ⟨∑ k : Fin N, |J i k.castSucc| * B k,
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hB k), fun x ↦ ?_⟩
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd k x) (abs_nonneg _)
    obtain ⟨B1, hB1, hbd1⟩ := hψs_bd
    have heps_s_bd : ∃ B ≥ 0, ∀ x, |skewEps (ψstar i) x| ≤ B := by
      choose Bk hBk hbk using heps_bd
      refine ⟨∑ k : Fin N, |J i k.castSucc| * Bk k,
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hBk k), fun x ↦ ?_⟩
      have heq : skewEps (ψstar i) x = ∑ k : Fin N, J i k.castSucc * skewEps (ψ k) x :=
        skewEps_linear_comb (fun k ↦ J i k.castSucc) ψ
          (fun k ↦ TauCeti.integrable_hermiteFunction k.val) x
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbk k x) (abs_nonneg _)
    obtain ⟨B3, hB3, hbd3⟩ := heps_s_bd
    have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hh_bd 0)
    refine ⟨Ch * (B1 + B3 + |α i|), by positivity, fun ⟨x, c⟩ _ ↦ ?_⟩
    rcases fin2_cases_odd c with rfl | rfl
    · simp only [g, ↓reduceIte, abs_mul]
      refine mul_le_mul (hh_bd x) ?_ (abs_nonneg _) hCh
      exact (abs_sub _ _).trans (by linarith [hbd3 x])
    · simp only [g, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, abs_mul, abs_neg]
      exact mul_le_mul (hh_bd x) ((hbd1 x).trans (by linarith [abs_nonneg (α i)]))
        (abs_nonneg _) hCh
  have hf_meas : ∀ j : Fin M, ∀ c : Fin 2, Measurable (fun x ↦ f j (x, c)) := by
    intro j c
    by_cases hj : j.val < N
    · let j' : Fin N := ⟨j.val, hj⟩
      have hf_eq : (fun x ↦ f j (x, c)) = fun x ↦
          if c = 0 then ψ j' x
          else skewEps (ψ j') x - ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j' z := by
        ext x; dsimp only [f]; rw [dite_eq_left hj]
      rw [hf_eq]
      rcases fin2_cases_odd c with rfl | rfl
      · simp only [↓reduceIte]; exact (TauCeti.continuous_hermiteFunction j'.val).measurable
      · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
        have hceps : Continuous (skewEps (ψ j')) := continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction j'.val)
            (TauCeti.integrable_hermiteFunction j'.val) x).continuousAt
        have hint_m : Measurable (fun x ↦ ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j' z) :=
          MeasureTheory.StronglyMeasurable.measurable
            (MeasureTheory.StronglyMeasurable.integral_prod_left
              ((((measurable_skewSign_bulk.comp (measurable_snd.sub measurable_fst)).mul
                (hh_meas.comp measurable_fst)).mul
                ((TauCeti.continuous_hermiteFunction j'.val).measurable.comp
                  measurable_fst)).stronglyMeasurable))
        exact hceps.measurable.sub hint_m
    · have hf_eq : (fun x ↦ f j (x, c)) = fun _ ↦ if c = 0 then (0 : ℝ) else -1 := by
        ext x; dsimp only [f]; rw [dite_eq_right hj]
      rw [hf_eq]; exact measurable_const
  have hg_meas : ∀ i : Fin M, ∀ c : Fin 2, Measurable (fun x ↦ g i (x, c)) := by
    intro i c
    let ci : Matrix (Fin M) (Fin N) ℝ := Matrix.of fun p k ↦ J p k.castSucc
    rcases fin2_cases_odd c with rfl | rfl
    · simp only [g, ↓reduceIte]
      have hceps : Continuous (skewEps (ψstar i)) := continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_skewEps (continuous_finsetSum _ fun k _ ↦
            continuous_const.mul (TauCeti.continuous_hermiteFunction k.val))
          (integrable_finsetSum Finset.univ fun k _ ↦
            (TauCeti.integrable_hermiteFunction k.val).const_mul _) x).continuousAt
      exact hh_meas.mul (hceps.measurable.sub measurable_const)
    · simp only [g, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      exact hh_meas.neg.mul (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (TauCeti.continuous_hermiteFunction k.val)).measurable
  have hgf_slice : ∀ (i j : Fin M) (c : Fin 2),
      Integrable (fun x ↦ g i (x, c) * f j (x, c)) (volume.restrict (Ioc a b)) := by
    intro i j c
    obtain ⟨Bg, _, hbg⟩ := hg_bd i; obtain ⟨Bf, _, hbf⟩ := hf_bd j
    refine IntegrableOn.integrable (IntegrableOn.of_bound (by simp)
      ((hg_meas i c).mul (hf_meas j c)).aestronglyMeasurable (Bg * Bf) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbg (x, c) hx) (hbf (x, c) hx) (abs_nonneg _) (by positivity)
  have hgf_int : ∀ i j : Fin M, Integrable (fun p ↦ g i p * f j p) (twBlockMeasIoc a b) := by
    intro i j
    obtain ⟨Bg, _, hbg⟩ := hg_bd i; obtain ⟨Bf, _, hbf⟩ := hf_bd j
    have haesm : AEStronglyMeasurable (fun p : ℝ × Fin 2 ↦ g i p * f j p)
        (twBlockMeasIoc a b) := by
      have hm : ∀ c : Fin 2, AEStronglyMeasurable
          (fun p : ℝ × Fin 2 ↦ if p.2 = c then g i (p.1, c) * f j (p.1, c) else 0)
          (twBlockMeasIoc a b) := fun c ↦ by
        rw [twBlockMeasIoc_def]
        refine (((hg_meas i c).mul (hf_meas j c)).aestronglyMeasurable.comp_fst.indicator
          (measurable_snd (measurableSet_singleton c))).congr
          (Eventually.of_forall fun p ↦ by simp [Set.indicator])
      refine ((hm 0).add (hm 1)).congr (Eventually.of_forall fun ⟨x, c⟩ ↦ ?_)
      rcases fin2_cases_odd c with rfl | rfl <;> simp
    have hdom : Integrable (fun _ : ℝ × Fin 2 ↦ Bg * Bf) (twBlockMeasIoc a b) := by
      rw [twBlockMeasIoc_def]
      have h1 : Integrable (fun _ : ℝ ↦ Bg * Bf) (volume.restrict (Ioc a b)) :=
        integrableOn_const (hs := by simp)
      exact (h1.mul_prod (integrable_const (1 : ℝ))).congr
        (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    refine hdom.mono' haesm ?_
    filter_upwards [ae_mem_Ioc_twBlockMeasIoc a b] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbg p hp) (hbf p hp) (abs_nonneg _) (by positivity)
  have hgram : ∀ i j : Fin M, (J * B_w) i j =
      (1 - Matrix.of fun p q : Fin M ↦ ∫ x, g p x * f q x ∂twBlockMeasIoc a b) i j := by
    intro i j
    have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hh_bd 0)
    have hh_psi_int : ∀ k : Fin N, Integrable (fun x ↦ h x * ψ k x) volume := fun k ↦
      ((TauCeti.integrable_hermiteFunction k.val).norm.const_mul Ch).mono'
        (hh_meas.aestronglyMeasurable.mul
          (TauCeti.continuous_hermiteFunction k.val).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          dsimp only [ψ]; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hh_bd x) (abs_nonneg _))
    have hh_psi_ioc : ∀ k : Fin N,
        ∫ x : ℝ, h x * ψ k x ∂volume = ∫ x in Ioc a b, h x * ψ k x := fun k ↦ by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Ioc a b
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; dsimp only; rw [hh_supp x hx, zero_mul]
    by_cases hj : j.val < N
    · let j' : Fin N := ⟨j.val, hj⟩
      have hInt : ∫ p, g i p * f j p ∂twBlockMeasIoc a b =
          (∫ x in Ioc a b, h x * (skewEps (ψstar i) x - α i) * ψ j' x) -
            (∫ x in Ioc a b, h x * ψstar i x * skewEps (ψ j') x) +
            ∫ x in Ioc a b, ∫ z in Ioc a b,
              h x * ψstar i x * (h z * ψ j' z) * skewSign (x - z) := by
        rw [integral_twBlockMeasIoc_eq_add (hgf_slice i j 0) (hgf_slice i j 1)]
        have hc0 : ∫ x in Ioc a b, g i (x, 0) * f j (x, 0) =
            ∫ x in Ioc a b, h x * (skewEps (ψstar i) x - α i) * ψ j' x :=
          setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
            dsimp only [g, f]; rw [dite_eq_left hj]; simp only [↓reduceIte]; rfl
        have hc1 : ∫ x in Ioc a b, g i (x, 1) * f j (x, 1) =
            -(∫ x in Ioc a b, h x * ψstar i x * skewEps (ψ j') x) +
              ∫ x in Ioc a b, ∫ z in Ioc a b,
                h x * ψstar i x * (h z * ψ j' z) * skewSign (x - z) := by
          have h1 : Integrable (fun x ↦ -(h x * ψstar i x * skewEps (ψ j') x))
              (volume.restrict (Ioc a b)) := by
            obtain ⟨B1, _, hbd1⟩ := bounded_hermiteEps_bulk j'.val
            obtain ⟨Bg, _, hbg⟩ := hg_bd i
            refine IntegrableOn.integrable (IntegrableOn.of_bound (by simp) ?_ (Bg * B1) ?_)
            · exact (((hh_meas.mul (continuous_finsetSum _ fun k _ ↦
                  continuous_const.mul (TauCeti.continuous_hermiteFunction k.val)).measurable).mul
                (continuous_iff_continuousAt.mpr fun x ↦
                  (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction j'.val)
                    (TauCeti.integrable_hermiteFunction j'.val) x).continuousAt).measurable).neg
                ).aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
              rw [Real.norm_eq_abs, abs_neg, abs_mul]
              have h1' : |h x * ψstar i x| = |g i (x, 1)| := by simp [g]
              rw [h1']
              exact mul_le_mul (hbg (x, 1) hx) (by simpa [hermiteEps_def] using hbd1 x)
                (abs_nonneg _) (by positivity)
          have h2 : Integrable (fun x ↦ h x * ψstar i x *
                ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j' z)
              (volume.restrict (Ioc a b)) := by
            obtain ⟨Bg, _, hbg⟩ := hg_bd i
            have hsub : (fun x ↦ h x * ψstar i x *
                  ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j' z) =
                fun x ↦ -(g i (x, 1) * (skewEps (ψ j') x - f j (x, 1))) := funext fun x ↦ by
              dsimp only [g, f]; rw [dite_eq_left hj]
              simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]; ring
            rw [hsub]
            obtain ⟨B1, _, hbd1⟩ := heps_bd j'
            have hgeps : Integrable (fun x ↦ g i (x, 1) * skewEps (ψ j') x)
                (volume.restrict (Ioc a b)) := by
              refine IntegrableOn.integrable (IntegrableOn.of_bound (by simp) ?_ (Bg * B1) ?_)
              · exact ((hg_meas i 1).mul (continuous_iff_continuousAt.mpr fun x ↦
                  (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction j'.val)
                    (TauCeti.integrable_hermiteFunction j'.val) x).continuousAt).measurable
                  ).aestronglyMeasurable
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (hbg (x, 1) hx) (hbd1 x) (abs_nonneg _) (by positivity)
            exact (hgeps.sub (hgf_slice i j 1)).neg.congr
              (Eventually.of_forall fun x ↦ by dsimp only [Pi.neg_apply, Pi.sub_apply]; ring)
          have hpt : ∫ x in Ioc a b, g i (x, 1) * f j (x, 1) =
              ∫ x in Ioc a b, (-(h x * ψstar i x * skewEps (ψ j') x) +
                h x * ψstar i x * ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j' z) :=
            setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
              dsimp only [g, f]; rw [dite_eq_left hj]
              simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]; ring
          rw [hpt, integral_add h1 h2, integral_neg]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by ring
        rw [hc0, hc1]; ring
      have hJB_ij : (J * B_w) i j =
          (J * B_inf) i j +
            (∫ x in Ioc a b, h x * ψstar i x * skewEps (ψ j') x) -
            (∫ y in Ioc a b, h y * (skewEps (ψstar i) y - α i) * ψ j' y) -
            ∫ x in Ioc a b, ∫ y in Ioc a b,
              h x * ψstar i x * (h y * ψ j' y) * skewSign (x - y) := by
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc (n := N)]
        have hlast_term : J i (Fin.last N) * B_w (Fin.last N) j =
            J i (Fin.last N) * B_inf (Fin.last N) j + α i * ∫ x in Ioc a b, h x * ψ j' x := by
          have hl_eq : Fin.last N = last := Fin.ext rfl
          rw [hl_eq]
          have hBw_last : B_w last j =
              B_inf last j + ∫ x in Ioc a b, h x * ψ j' x := by
            dsimp only [B_w, B_inf]
            simp only [borderedSkewGram_def,
              dite_eq_right (show ¬ last.val < 2 * m + 1 by dsimp [last, N]; omega),
              dite_eq_left (show j.val < 2 * m + 1 from hj),
              MeasureTheory.setIntegral_univ]
            have hpt : (fun x ↦ (1 - h x) * ψ ⟨j.val, hj⟩ x) =
                fun x ↦ ψ j' x - h x * ψ j' x := funext fun x ↦ by dsimp only [ψ, j']; ring
            rw [hpt, integral_sub (TauCeti.integrable_hermiteFunction j'.val) (hh_psi_int j'),
              hh_psi_ioc j']
            dsimp only [ψ, j']; ring
          rw [hBw_last]; dsimp only [α]; ring
        have hterm : ∀ k : Fin N, J i k.castSucc * B_w k.castSucc j =
            J i k.castSucc * B_inf k.castSucc j +
              (∫ x in Ioc a b, J i k.castSucc * (h x * ψ k x * skewEps (ψ j') x)) -
              (∫ y in Ioc a b, J i k.castSucc * (h y * skewEps (ψ k) y * ψ j' y)) -
              ∫ x in Ioc a b, ∫ z in Ioc a b,
                J i k.castSucc * (h x * ψ k x * (h z * ψ j' z) * skewSign (x - z)) := fun k ↦ by
          have hk : B_w k.castSucc j =
              B_inf k.castSucc j +
                (∫ x in Ioc a b, h x * ψ k x * skewEps (ψ j') x) -
                (∫ y in Ioc a b, h y * skewEps (ψ k) y * ψ j' y) -
                ∫ x in Ioc a b, ∫ z in Ioc a b,
                  h x * ψ k x * (h z * ψ j' z) * skewSign (x - z) := by
            dsimp only [B_w, B_inf]
            simp only [borderedSkewGram_def,
              dite_eq_left (show k.castSucc.val < 2 * m + 1 from k.isLt),
              dite_eq_left (show j.val < 2 * m + 1 from hj),
              skewGram_def, MeasureTheory.setIntegral_univ]
            exact skewGram_one_sub_expand (TauCeti.integrable_hermiteFunction k.val)
              (TauCeti.integrable_hermiteFunction j'.val) hh_meas hh_bd hh_supp
          have hi1 : J i k.castSucc * ∫ x in Ioc a b, h x * ψ k x * skewEps (ψ j') x =
              ∫ x in Ioc a b, J i k.castSucc * (h x * ψ k x * skewEps (ψ j') x) :=
            (integral_const_mul _ _).symm
          have hi2 : J i k.castSucc * ∫ y in Ioc a b, h y * skewEps (ψ k) y * ψ j' y =
              ∫ y in Ioc a b, J i k.castSucc * (h y * skewEps (ψ k) y * ψ j' y) :=
            (integral_const_mul _ _).symm
          have hi3 : J i k.castSucc * ∫ x in Ioc a b, ∫ z in Ioc a b,
                h x * ψ k x * (h z * ψ j' z) * skewSign (x - z) =
              ∫ x in Ioc a b, ∫ z in Ioc a b,
                J i k.castSucc * (h x * ψ k x * (h z * ψ j' z) * skewSign (x - z)) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
            rw [← integral_const_mul]
          rw [hk]; linarith
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hJinf : (∑ k : Fin N, J i k.castSucc * B_inf k.castSucc j) +
            J i (Fin.last N) * B_inf (Fin.last N) j = (J * B_inf) i j := by
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc (n := N)]
        rw [hlast_term]
        have hs1 : ∑ k : Fin N,
              ∫ x in Ioc a b, J i k.castSucc * (h x * ψ k x * skewEps (ψ j') x) =
            ∫ x in Ioc a b, h x * ψstar i x * skewEps (ψ j') x := by
          rw [← integral_finsetSum Finset.univ fun k _ ↦ ?_]
          · refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
            dsimp only [ψstar]; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          · obtain ⟨Bk, _, hbk⟩ := hψ_bd k
            obtain ⟨Be, _, hbe⟩ := heps_bd j'
            refine (IntegrableOn.of_bound (by simp) ?_
                (|J i k.castSucc| * Ch * Bk * Be) ?_).integrable
            · exact (((hh_meas.mul (TauCeti.continuous_hermiteFunction k.val).measurable).mul
                (continuous_iff_continuousAt.mpr fun x ↦
                  (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction j'.val)
                    (TauCeti.integrable_hermiteFunction j'.val) x).continuousAt).measurable
                ).const_mul (J i k.castSucc)).aestronglyMeasurable
            · filter_upwards with x
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
              calc |J i k.castSucc| * (|h x| * |ψ k x| * |skewEps (ψ j') x|)
                  ≤ |J i k.castSucc| * (Ch * Bk * Be) := mul_le_mul_of_nonneg_left
                      (mul_le_mul (mul_le_mul (hh_bd x) (hbk x) (abs_nonneg _) hCh)
                        (hbe x) (abs_nonneg _) (by positivity)) (abs_nonneg _)
                _ = |J i k.castSucc| * Ch * Bk * Be := by ring
        have hs2 : ∑ k : Fin N,
              ∫ y in Ioc a b, J i k.castSucc * (h y * skewEps (ψ k) y * ψ j' y) =
            ∫ y in Ioc a b, h y * skewEps (ψstar i) y * ψ j' y := by
          rw [← integral_finsetSum Finset.univ fun k _ ↦ ?_]
          · refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
            rw [skewEps_linear_comb (fun k ↦ J i k.castSucc) ψ
                (fun k ↦ TauCeti.integrable_hermiteFunction k.val) y,
              Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          · obtain ⟨Be, _, hbe⟩ := heps_bd k
            obtain ⟨Bj, _, hbj⟩ := hψ_bd j'
            refine (IntegrableOn.of_bound (by simp) ?_
                (|J i k.castSucc| * Ch * Be * Bj) ?_).integrable
            · exact (((hh_meas.mul (continuous_iff_continuousAt.mpr fun y ↦
                (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction k.val)
                  (TauCeti.integrable_hermiteFunction k.val) y).continuousAt).measurable).mul
                (TauCeti.continuous_hermiteFunction j'.val).measurable).const_mul
                (J i k.castSucc)).aestronglyMeasurable
            · filter_upwards with y
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
              calc |J i k.castSucc| * (|h y| * |skewEps (ψ k) y| * |ψ j' y|)
                  ≤ |J i k.castSucc| * (Ch * Be * Bj) := mul_le_mul_of_nonneg_left
                      (mul_le_mul (mul_le_mul (hh_bd y) (hbe y) (abs_nonneg _) hCh)
                        (hbj y) (abs_nonneg _) (by positivity)) (abs_nonneg _)
                _ = |J i k.castSucc| * Ch * Be * Bj := by ring
        have hs3 : ∑ k : Fin N, ∫ x in Ioc a b, ∫ z in Ioc a b,
              J i k.castSucc * (h x * ψ k x * (h z * ψ j' z) * skewSign (x - z)) =
            ∫ x in Ioc a b, ∫ z in Ioc a b,
              h x * ψstar i x * (h z * ψ j' z) * skewSign (x - z) := by
          have hcon : ∀ k : Fin N, ∫ x in Ioc a b, ∫ z in Ioc a b,
                J i k.castSucc * (h x * ψ k x * (h z * ψ j' z) * skewSign (x - z)) =
              ∫ x in Ioc a b, h x * (J i k.castSucc * ψ k x) *
                ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j' z := fun k ↦
            setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
              rw [← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by ring
          simp_rw [hcon]
          rw [← integral_finsetSum Finset.univ fun k _ ↦ ?_]
          · refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            dsimp only [ψstar]; rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by ring
          · obtain ⟨Bk, _, hbk⟩ := hψ_bd k
            obtain ⟨Bj, _, hbj⟩ := hψ_bd j'
            let len := max (b - a) 0
            have hint_m :
                Measurable (fun x ↦ ∫ z in Ioc a b, skewSign (x - z) * h z * ψ j' z) :=
              MeasureTheory.StronglyMeasurable.measurable
                (MeasureTheory.StronglyMeasurable.integral_prod_right
                  ((((measurable_skewSign_bulk.comp (measurable_fst.sub measurable_snd)).mul
                    (hh_meas.comp measurable_snd)).mul
                    ((TauCeti.continuous_hermiteFunction j'.val).measurable.comp
                      measurable_snd)).stronglyMeasurable))
            refine (IntegrableOn.of_bound (by simp)
              (((hh_meas.mul ((TauCeti.continuous_hermiteFunction k.val).measurable.const_mul
                (J i k.castSucc))).mul hint_m).aestronglyMeasurable)
              ((Ch * (|J i k.castSucc| * Bk)) * (((1 / 2 : ℝ) * Ch * Bj) * len)) ?_).integrable
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
            dsimp only [Pi.mul_apply]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
            have hi_le : |∫ z in Ioc a b, skewSign (x - z) * h z * ψ j' z| ≤
                ((1 / 2 : ℝ) * Ch * Bj) * len := by
              rw [← Real.norm_eq_abs]
              refine (norm_integral_le_integral_norm _).trans ?_
              have hm : ∫ z in Ioc a b, ‖skewSign (x - z) * h z * ψ j' z‖ ≤
                  ∫ _ in Ioc a b, ((1 / 2 : ℝ) * Ch * Bj) :=
                setIntegral_mono_on (hf_int_z j' x).norm (integrableOn_const (hs := by simp))
                  measurableSet_Ioc fun z _ ↦ by
                    rw [Real.norm_eq_abs, abs_mul, abs_mul]
                    have hs : |skewSign (x - z)| ≤ 1 / 2 := by
                      rw [skewSign_def]; split_ifs <;> norm_num
                    exact mul_le_mul (mul_le_mul hs (hh_bd z) (abs_nonneg _) (by norm_num))
                      (hbj z) (abs_nonneg _) (by positivity)
              refine hm.trans ?_
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left
                (by dsimp only [len]; exact le_max_left _ _) (by positivity)
            exact mul_le_mul
              (mul_le_mul (hh_bd x) (mul_le_mul_of_nonneg_left (hbk x) (abs_nonneg _))
                (by positivity) hCh)
              hi_le (by positivity) (by positivity)
        have hsub_alpha :
            (∫ y in Ioc a b, h y * (skewEps (ψstar i) y - α i) * ψ j' y) =
              (∫ y in Ioc a b, h y * skewEps (ψstar i) y * ψ j' y) -
                α i * ∫ y in Ioc a b, h y * ψ j' y := by
          have h1 : Integrable (fun y ↦ h y * skewEps (ψstar i) y * ψ j' y)
              (volume.restrict (Ioc a b)) := by
            obtain ⟨Bj, _, hbj⟩ := hψ_bd j'
            obtain ⟨Bg, _, hbg⟩ := hg_bd i
            refine (IntegrableOn.of_bound (by simp) ?_ ((Bg + Ch * |α i|) * Bj) ?_).integrable
            · exact ((hh_meas.mul (continuous_iff_continuousAt.mpr fun y ↦
                (hasDerivAt_skewEps
                  (continuous_finsetSum _ fun k _ ↦
                    continuous_const.mul (TauCeti.continuous_hermiteFunction k.val))
                  (integrable_finsetSum Finset.univ fun k _ ↦
                    (TauCeti.integrable_hermiteFunction k.val).const_mul _) y).continuousAt
                  ).measurable).mul
                (TauCeti.continuous_hermiteFunction j'.val).measurable).aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
              rw [Real.norm_eq_abs, abs_mul]
              have hle : |h y * skewEps (ψstar i) y| ≤ Bg + Ch * |α i| := by
                have hpt : h y * skewEps (ψstar i) y = g i (y, 0) + h y * α i := by
                  simp only [g, ↓reduceIte]; ring
                rw [hpt]
                exact (abs_add_le _ _).trans (add_le_add (hbg (y, 0) hy) (by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hh_bd y) (abs_nonneg _)))
              exact mul_le_mul hle (hbj y) (abs_nonneg _) (by positivity)
          have h2 : Integrable (fun y ↦ α i * (h y * ψ j' y))
              (volume.restrict (Ioc a b)) := (hh_psi_int j').integrableOn.const_mul _
          have hpt : (fun y ↦ h y * (skewEps (ψstar i) y - α i) * ψ j' y) =
              fun y ↦ h y * skewEps (ψstar i) y * ψ j' y - α i * (h y * ψ j' y) :=
            funext fun y ↦ by ring
          rw [hpt, integral_sub h1 h2, integral_const_mul]
        rw [hs1, hs2, hs3, hsub_alpha]
        linarith
      rw [hJB_ij, hJB', Matrix.sub_apply, Matrix.of_apply, hInt]
      ring
    · have hj_eq : j = last := Fin.ext (by dsimp [last, M] at hj ⊢; omega)
      subst hj_eq
      have hInt : ∫ p, g i p * f last p ∂twBlockMeasIoc a b =
          ∫ x in Ioc a b, h x * ψstar i x := by
        rw [integral_twBlockMeasIoc_eq_add (hgf_slice i last 0) (hgf_slice i last 1)]
        have hc0 : ∫ x in Ioc a b, g i (x, 0) * f last (x, 0) = 0 := by
          have : (fun x ↦ g i (x, 0) * f last (x, 0)) = fun _ ↦ 0 := funext fun x ↦ by
            dsimp only [f]; rw [dite_eq_right (show ¬ last.val < N by simp [last])]; simp
          rw [this, integral_zero]
        have hc1 : ∫ x in Ioc a b, g i (x, 1) * f last (x, 1) =
            ∫ x in Ioc a b, h x * ψstar i x :=
          setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
            dsimp only [g, f]; rw [dite_eq_right (show ¬ last.val < N by simp [last])]; simp
        rw [hc0, hc1, zero_add]
      have hJB_il : (J * B_w) i last =
          (J * B_inf) i last - ∫ x in Ioc a b, h x * ψstar i x := by
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc (n := N)]
        have hlast_z : B_w (Fin.last N) last = 0 ∧ B_inf (Fin.last N) last = 0 := by
          have hl : Fin.last N = last := Fin.ext rfl
          rw [hl]; dsimp only [B_w, B_inf]
          simp only [borderedSkewGram_def,
            dite_eq_right (show ¬ last.val < 2 * m + 1 by dsimp [last, N]; omega)]
          exact ⟨by simp, by simp⟩
        have hterm : ∀ k : Fin N, J i k.castSucc * B_w k.castSucc last =
            J i k.castSucc * B_inf k.castSucc last -
              ∫ x in Ioc a b, J i k.castSucc * (h x * ψ k x) := fun k ↦ by
          have hk : B_w k.castSucc last =
              B_inf k.castSucc last - ∫ x in Ioc a b, h x * ψ k x := by
            dsimp only [B_w, B_inf]
            simp only [borderedSkewGram_def,
              dite_eq_left (show k.castSucc.val < 2 * m + 1 from k.isLt),
              dite_eq_right (show ¬ last.val < 2 * m + 1 by dsimp [last, N]; omega),
              MeasureTheory.setIntegral_univ]
            have hpt : (fun x ↦ (1 - h x) * ψ ⟨k.castSucc.val, k.isLt⟩ x) =
                fun x ↦ ψ k x - h x * ψ k x := funext fun x ↦ by
              dsimp only [ψ]; simp only [Fin.val_castSucc]; ring
            rw [hpt, integral_sub (TauCeti.integrable_hermiteFunction k.val) (hh_psi_int k),
              hh_psi_ioc k]
            dsimp only [ψ]; rfl
          rw [hk, mul_sub, integral_const_mul]
        simp_rw [hterm, Finset.sum_sub_distrib, hlast_z.1, mul_zero, add_zero]
        have hsum_int : ∑ k : Fin N, ∫ x in Ioc a b, J i k.castSucc * (h x * ψ k x) =
            ∫ x in Ioc a b, h x * ψstar i x := by
          rw [← integral_finsetSum Finset.univ fun k _ ↦
            (hh_psi_int k).integrableOn.const_mul (J i k.castSucc)]
          refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
          dsimp only [ψstar]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hJinf : (∑ k : Fin N, J i k.castSucc * B_inf k.castSucc last) =
            (J * B_inf) i last := by
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc (n := N), hlast_z.2, mul_zero, add_zero]
        rw [hJinf, hsum_int]
      rw [hJB_il, hJB', Matrix.sub_apply, Matrix.of_apply, hInt]
  have hdet_eq : J.det * B_w.det = measureFredholmDet (twBlockMeasIoc a b) R := by
    rw [← Matrix.det_mul, measureFredholmDet_finRank f g hgf_int]
    congr 1; ext i j; exact hgram i j
  let K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦
    h q.1 * blockKernel2 (goeOddS m) (goeOddD m) (goeOddI m) p q
  have hcomp_eq : ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc a b → q.1 ∈ Ioc a b →
      kernelCompSub (twBlockMeasIoc a b) L R p q = K p q := fun ⟨x, c⟩ ⟨y, d⟩ _ _ ↦ by
    rw [kernelCompSub_def, kernelMul_def]
    rcases fin2_cases_odd c with rfl | rfl
    · have hL0 : ∀ r, L (x, 0) r = 0 := fun _ ↦ by simp [L]
      simp_rw [hL0, zero_mul, integral_zero, zero_add, sub_zero]
      have hR_sum : R (x, 0) (y, d) = ∑ i : Fin N, ψ i x * g i.castSucc (y, d) := by
        dsimp only [R]; rw [Fin.sum_univ_castSucc (n := N)]
        have hfl : f (Fin.last N) (x, 0) = 0 := by
          dsimp only [f]; rw [dite_eq_right (by simp [N])]; simp
        rw [hfl, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfi : f i.castSucc (x, 0) = ψ i x := by
          dsimp only [f]; rw [dite_eq_left (show i.castSucc.val < N from i.isLt)]; simp
        rw [hfi]
      rw [hR_sum]
      rcases fin2_cases_odd d with rfl | rfl
      · simp only [K, blockKernel2_zero_zero, g, ↓reduceIte]
        have : ∑ i : Fin N, ψ i x * (h y * (skewEps (ψstar i.castSucc) y - α i.castSucc)) =
            h y * ∑ i : Fin N, ψ i x * (skewEps (ψstar i.castSucc) y - α i.castSucc) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [this]; congr 1; exact goeOdd_S_eq_dual m x y
      · simp only [K, blockKernel2_zero_one, g, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          ↓reduceIte]
        have : ∑ i : Fin N, ψ i x * (-h y * ψstar i.castSucc y) =
            h y * -(∑ i : Fin N, ψ i x * ψstar i.castSucc y) := by
          rw [← Finset.sum_neg_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [this]; congr 1; exact goeOdd_D_eq_dual m x y
    · have h0_int : Integrable (fun z ↦ L (x, 1) (z, 0) * R (z, 0) (y, d))
          (volume.restrict (Ioc a b)) := by
        have hR0 : ∀ z, L (x, 1) (z, 0) * R (z, 0) (y, d) =
            ∑ i : Fin N, -(skewSign (x - z) * h z * ψ i z * g i.castSucc (y, d)) := fun z ↦ by
          dsimp only [L, R]; simp only [↓reduceIte, and_self]
          rw [Fin.sum_univ_castSucc (n := N)]
          have hfl : f (Fin.last N) (z, 0) = 0 := by
            dsimp only [f]; rw [dite_eq_right (by simp [N])]; simp
          rw [hfl, zero_mul, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfi : f i.castSucc (z, 0) = ψ i z := by
            dsimp only [f]; rw [dite_eq_left (show i.castSucc.val < N from i.isLt)]; simp
          rw [hfi]; ring
        simp_rw [hR0]
        exact integrable_finsetSum Finset.univ fun i _ ↦
          ((hf_int_z i x).mul_const (g i.castSucc (y, d))).neg.congr
            (Eventually.of_forall fun z ↦ by dsimp only [Pi.neg_apply])
      have h1_zero : (fun z ↦ L (x, 1) (z, 1) * R (z, 1) (y, d)) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [L]
      rw [integral_twBlockMeasIoc_eq_add h0_int (by rw [h1_zero]; exact integrable_zero _ _ _),
        h1_zero, integral_zero, add_zero]
      have hLR : ∫ z in Ioc a b, L (x, 1) (z, 0) * R (z, 0) (y, d) =
          -∑ i : Fin N, (∫ z in Ioc a b, skewSign (x - z) * h z * ψ i z) *
            g i.castSucc (y, d) := by
        have hpt : (fun z ↦ L (x, 1) (z, 0) * R (z, 0) (y, d)) =
            fun z ↦ -∑ i : Fin N,
              (skewSign (x - z) * h z * ψ i z) * g i.castSucc (y, d) := funext fun z ↦ by
          dsimp only [L, R]; simp only [↓reduceIte, and_self]
          rw [Fin.sum_univ_castSucc (n := N)]
          have hfl : f (Fin.last N) (z, 0) = 0 := by
            dsimp only [f]; rw [dite_eq_right (by simp [N])]; simp
          rw [hfl, zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfi : f i.castSucc (z, 0) = ψ i z := by
            dsimp only [f]; rw [dite_eq_left (show i.castSucc.val < N from i.isLt)]; simp
          rw [hfi]; ring
        rw [hpt, integral_neg, integral_finsetSum Finset.univ fun i _ ↦
          (hf_int_z i x).mul_const (g i.castSucc (y, d))]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _
      rw [hLR]
      have hR1 : R (x, 1) (y, d) =
          ((∑ i : Fin N, skewEps (ψ i) x * g i.castSucc (y, d)) - g last (y, d)) -
          ∑ i : Fin N, (∫ z in Ioc a b, skewSign (x - z) * h z * ψ i z) *
            g i.castSucc (y, d) := by
        dsimp only [R]; rw [Fin.sum_univ_castSucc (n := N)]
        have hfl : f (Fin.last N) (x, 1) = -1 := by
          dsimp only [f]; rw [dite_eq_right (by simp [N])]
          simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
        have hlast_eq : Fin.last N = last := Fin.ext rfl
        have hsub : ∀ i : Fin N, f i.castSucc (x, 1) * g i.castSucc (y, d) =
            skewEps (ψ i) x * g i.castSucc (y, d) -
              (∫ z in Ioc a b, skewSign (x - z) * h z * ψ i z) *
                g i.castSucc (y, d) := fun i ↦ by
          dsimp only [f]; rw [dite_eq_left (show i.castSucc.val < N from i.isLt)]
          simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
          change (skewEps (ψ i) x - ∫ z in Ioc a b, skewSign (x - z) * h z * ψ i z) *
              g i.castSucc (y, d) = _
          ring
        simp_rw [hsub, Finset.sum_sub_distrib, hfl, hlast_eq]; ring
      rw [hR1]
      rcases fin2_cases_odd d with rfl | rfl
      · simp only [K, blockKernel2_one_zero, goeOddI_def, L, ↓reduceIte, and_self]
        have hsm : (∑ i : Fin N, skewEps (ψ i) x * g i.castSucc (y, 0)) - g last (y, 0) =
            h y * goeOddISmooth m x y := by
          simp only [g, ↓reduceIte]
          have hαlast : α last = 0 := by
            dsimp only [α, J]
            rw [hermiteBorderedInv_def, Matrix.of_apply,
              dite_eq_right (show ¬ last.val < 2 * m + 1 by dsimp [last, N]; omega)]
            rw [ite_eq_right (by dsimp [last, N]; omega)]
          rw [hαlast, sub_zero]
          have : (∑ i : Fin N, skewEps (ψ i) x *
                (h y * (skewEps (ψstar i.castSucc) y - α i.castSucc))) -
                h y * skewEps (ψstar last) y =
              h y * ((∑ i : Fin N, skewEps (ψ i) x *
                (skewEps (ψstar i.castSucc) y - α i.castSucc)) - skewEps (ψstar last) y) := by
            rw [mul_sub, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this]; congr 1; exact goeOdd_ISmooth_eq_dual m x y
        rw [hsm]; ring
      · simp only [K, blockKernel2_one_one, L, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          and_false, ↓reduceIte]
        have hst : (∑ i : Fin N, skewEps (ψ i) x * g i.castSucc (y, 1)) - g last (y, 1) =
            h y * goeOddS m y x := by
          simp only [g, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
          have h1 : ∑ i : Fin N, skewEps (ψ i) x * (-h y * ψstar i.castSucc y) =
              -(h y * ∑ i : Fin N, skewEps (ψ i) x * ψstar i.castSucc y) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have : (∑ i : Fin N, skewEps (ψ i) x * (-h y * ψstar i.castSucc y)) -
                -h y * ψstar last y =
              h y * (-(∑ i : Fin N, skewEps (ψ i) x * ψstar i.castSucc y) +
                ψstar last y) := by
            rw [h1]; ring
          rw [this]; congr 1; exact goeOdd_St_eq_dual m x y
        rw [hst]; ring
  choose Bf hBf hbf using hf_bd
  choose Bg hBg hbg using hg_bd
  let CR : ℝ := ∑ i : Fin M, Bf i * Bg i
  let Ctot : ℝ := max CR ((1 / 2 : ℝ) * Ch)
  have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hh_bd 0)
  have hCtot : 0 ≤ Ctot := le_max_of_le_right (by positivity)
  have hL_bd : ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc a b → q.1 ∈ Ioc a b → |L p q| ≤ Ctot :=
    fun ⟨x, c⟩ ⟨y, d⟩ _ _ ↦ by
      dsimp only [L]; split_ifs
      · rw [abs_mul, abs_neg]
        have hs : |skewSign (x - y)| ≤ 1 / 2 := by rw [skewSign_def]; split_ifs <;> norm_num
        exact (mul_le_mul (hh_bd y) hs (abs_nonneg _) hCh).trans
          (by rw [mul_comm]; exact le_max_right _ _)
      · rw [abs_zero]; exact hCtot
  have hR_bd : ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc a b → q.1 ∈ Ioc a b → |R p q| ≤ Ctot :=
    fun p q hp hq ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
        (le_max_left CR _))
      rw [abs_mul]; exact mul_le_mul (hbf i p hp) (hbg i q hq) (abs_nonneg _) (hBf i)
  have hL_lim : ∀ c d : Fin 2, ∀ x ∈ Ioc a b, ∀ y ∈ Ioc a b,
      Tendsto (fun n ↦ L (dyadicRightIoc a b n x, c) (dyadicRightIoc a b n y, d))
        atTop (𝓝 (L (x, c) (y, d))) := fun c d x hx y hy ↦ by
    dsimp only [L]
    by_cases hcd : c = 1 ∧ d = 0
    · simp only [hcd, and_self, ↓reduceIte]
      exact ((hh_cont.continuousAt.tendsto.comp (tendsto_dyadicRightIoc hab hy)).neg).mul
        (tendsto_skewSign_dyadicRightIoc hab hx hy)
    · simp only [hcd, ↓reduceIte]; exact tendsto_const_nhds
  have hf_lim : ∀ (i : Fin M) (c : Fin 2), ∀ x ∈ Ioc a b,
      Tendsto (fun n ↦ f i (dyadicRightIoc a b n x, c)) atTop (𝓝 (f i (x, c))) := by
    intro i c x hx
    by_cases hi : i.val < N
    · let i' : Fin N := ⟨i.val, hi⟩
      have hfeq : ∀ u, f i (u, c) =
          if c = 0 then ψ i' u
          else skewEps (ψ i') u -
            ∫ z in Ioc a b, skewSign (u - z) * h z * ψ i' z := fun u ↦ by
        dsimp only [f]; rw [dite_eq_left hi]
      simp_rw [hfeq]
      rcases fin2_cases_odd c with rfl | rfl
      · simp only [↓reduceIte]
        exact (TauCeti.continuous_hermiteFunction i'.val).continuousAt.tendsto.comp
          (tendsto_dyadicRightIoc hab hx)
      · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
        have hceps : Tendsto (fun n ↦ skewEps (ψ i') (dyadicRightIoc a b n x))
            atTop (𝓝 (skewEps (ψ i') x)) :=
          (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction i'.val)
            (TauCeti.integrable_hermiteFunction i'.val) x).continuousAt.tendsto.comp
            (tendsto_dyadicRightIoc hab hx)
        obtain ⟨Bi, _, hBi⟩ := hψ_bd i'
        have hint_lim : Tendsto
            (fun n ↦ ∫ z in Ioc a b, skewSign (dyadicRightIoc a b n x - z) * h z * ψ i' z)
            atTop (𝓝 (∫ z in Ioc a b, skewSign (x - z) * h z * ψ i' z)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 / 2 : ℝ) * Ch * Bi)
            (fun n ↦ (hf_int_z i' _).aestronglyMeasurable) (integrableOn_const (hs := by simp))
            (fun n ↦ ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              have hs : |skewSign (dyadicRightIoc a b n x - z)| ≤ 1 / 2 := by
                rw [skewSign_def]; split_ifs <;> norm_num
              exact mul_le_mul (mul_le_mul hs (hh_bd z) (abs_nonneg _) (by norm_num))
                (hBi z) (abs_nonneg _) (by positivity)) ?_
          have hne : ∀ᵐ z ∂(volume.restrict (Ioc a b)), z ≠ x := by
            rw [ae_iff]
            have hsub : {z : ℝ | ¬ z ≠ x} ⊆ ({x} : Set ℝ) := fun z hz ↦ by simpa using hz
            exact measure_mono_null hsub
              (le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans (by simp)))
          filter_upwards [hne] with z hzx
          have hsk : Tendsto (fun n ↦ skewSign (dyadicRightIoc a b n x - z))
              atTop (𝓝 (skewSign (x - z))) := by
            rcases lt_or_gt_of_ne hzx with hzx_lt | hxz_lt
            · have hev : ∀ᶠ n in atTop, z < dyadicRightIoc a b n x :=
                (tendsto_const_nhds).eventually_lt (tendsto_dyadicRightIoc hab hx) hzx_lt
              exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by
                dsimp only
                rw [skewSign_def, skewSign_def, ite_eq_left (sub_pos.mpr hzx_lt),
                  ite_eq_left (sub_pos.mpr hn)])
            · have hev : ∀ᶠ n in atTop, dyadicRightIoc a b n x < z :=
                (tendsto_dyadicRightIoc hab hx).eventually_lt tendsto_const_nhds hxz_lt
              exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by
                dsimp only
                rw [skewSign_def, skewSign_def,
                  ite_eq_right (not_lt.mpr (sub_lt_zero.mpr hxz_lt).le),
                  ite_eq_left (sub_lt_zero.mpr hxz_lt),
                  ite_eq_right (not_lt.mpr (sub_lt_zero.mpr hn).le),
                  ite_eq_left (sub_lt_zero.mpr hn)])
          exact (hsk.mul_const (h z)).mul_const (ψ i' z)
        exact hceps.sub hint_lim
    · have hfeq : ∀ u, f i (u, c) = if c = 0 then 0 else -1 := fun u ↦ by
        dsimp only [f]; rw [dite_eq_right hi]
      simp_rw [hfeq]; exact tendsto_const_nhds
  have hg_lim : ∀ (i : Fin M) (d : Fin 2), ∀ y ∈ Ioc a b,
      Tendsto (fun n ↦ g i (dyadicRightIoc a b n y, d)) atTop (𝓝 (g i (y, d))) := by
    intro i d y hy
    have hcont_psi : Continuous (ψstar i) :=
      continuous_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
        continuous_const.mul (TauCeti.continuous_hermiteFunction k.val)
    have hint_psi : Integrable (ψstar i) :=
      integrable_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
        (TauCeti.integrable_hermiteFunction k.val).const_mul _
    rcases fin2_cases_odd d with rfl | rfl
    · simp only [g, ↓reduceIte]
      have h1 := hh_cont.continuousAt.tendsto.comp (tendsto_dyadicRightIoc hab hy)
      have h2 := ((hasDerivAt_skewEps hcont_psi hint_psi y).continuousAt.tendsto.comp
        (tendsto_dyadicRightIoc hab hy)).sub_const (α i)
      exact h1.mul h2
    · simp only [g, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      have h1 := (hh_cont.continuousAt.tendsto.comp (tendsto_dyadicRightIoc hab hy)).neg
      have h2 := hcont_psi.continuousAt.tendsto.comp (tendsto_dyadicRightIoc hab hy)
      exact h1.mul h2
  have hR_lim : ∀ c d : Fin 2, ∀ x ∈ Ioc a b, ∀ y ∈ Ioc a b,
      Tendsto (fun n ↦ R (dyadicRightIoc a b n x, c) (dyadicRightIoc a b n y, d))
        atTop (𝓝 (R (x, c) (y, d))) := by
    intro c d x hx y hy
    have hsum : ∀ s : Finset (Fin M),
        Tendsto (fun n ↦ ∑ i ∈ s, f i (dyadicRightIoc a b n x, c) *
          g i (dyadicRightIoc a b n y, d)) atTop
          (𝓝 (∑ i ∈ s, f i (x, c) * g i (y, d))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert i s hi ih =>
        simpa only [Finset.sum_insert hi] using
          ((hf_lim i c x hx).mul (hg_lim i d y hy)).add ih
    exact hsum Finset.univ
  have hcomp_det :
      measureFredholmDet (twBlockMeasIoc a b) (kernelCompSub (twBlockMeasIoc a b) L R) =
      measureFredholmDet (twBlockMeasIoc a b) K :=
    measureFredholmDet_congr_Ioc hcomp_eq
  have hL_det : measureFredholmDet (twBlockMeasIoc a b) L = 1 :=
    measureFredholmDet_strictLower_Ioc fun p q hpq ↦ by
      dsimp only [L]; rw [ite_eq_right]; rintro ⟨h1, h0⟩; rcases hpq with h | h <;> simp_all
  calc J.det * B_w.det
      = measureFredholmDet (twBlockMeasIoc a b) R := hdet_eq
    _ = 1 * measureFredholmDet (twBlockMeasIoc a b) R := (one_mul _).symm
    _ = measureFredholmDet (twBlockMeasIoc a b) L * measureFredholmDet (twBlockMeasIoc a b) R := by
        rw [hL_det]
    _ = measureFredholmDet (twBlockMeasIoc a b) (kernelCompSub (twBlockMeasIoc a b) L R) :=
        (measureFredholmDet_kernelCompSub_Ioc hab hCtot hL_bd hR_bd hL_lim hR_lim).symm
    _ = measureFredholmDet (twBlockMeasIoc a b) K := hcomp_det

end ProbabilityTheory
