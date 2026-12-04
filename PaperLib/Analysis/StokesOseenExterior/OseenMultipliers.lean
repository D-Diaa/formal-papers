module

public import PaperLib.Analysis.StokesOseenExterior.BinaryDerivCalculus
public import PaperLib.Analysis.StokesOseenExterior.TorusMultiplier

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Three- and Four-Dimensional Oseen Fourier Multiplier Symbol Bounds

This module proves (under standard Lean axioms) Marcinkiewicz symbol bounds
(`SatisfiesLizorkinSymbolBound`) for the
3D Riesz transforms, 3D stationary Oseen resolvent symbols, and 4D oscillatory Oseen resolvent
symbols needed for Kyed's time-periodic Oseen maximal regularity theorem:

1. **3D Riesz and stationary Oseen multipliers**: $\lambda$-independent Marcinkiewicz bounds and
   `IsEuclideanLpMultiplier 3 q q C` bounds for `rieszSymbol3D`, `stationaryOseenHessSymbol`, and
   `stationaryOseenDriftSymbol`.
2. **4D oscillatory Oseen multipliers**: smooth frequency cutoff `oscCutoff` vanishing near $0$
   and equal to $1$ on $\mathbb{Z} \setminus \{0\}$, yielding globally smooth bounded 4D symbols
   `oscOseenTimeSymbol`, `oscOseenHessSymbol`, and `oscOseenDriftSymbol` satisfying
   `SatisfiesLizorkinSymbolBound 4 0 (B₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi)))`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal SchwartzMap Topology ComplexInnerProductSpace

/-! ### Section 2: Three-Dimensional Riesz and Stationary Oseen Multipliers -/

section ThreeDimOseenMultipliers

/-- Three-dimensional Riesz symbol $\xi_a \xi_b / \|\xi\|^2$ ($a, b \in \mathrm{Fin}\,3$). -/
def rieszSymbol3D (a b : Fin 3) (ξ : Euclid3) : ℂ :=
  ((ξ a : ℂ) * (ξ b : ℂ)) * (∑ k : Fin 3, (ξ k : ℂ) ^ 2)⁻¹

/-- Definitional unfolding of `rieszSymbol3D`. -/
lemma rieszSymbol3D_def (a b : Fin 3) (ξ : Euclid3) :
    rieszSymbol3D a b ξ = ((ξ a : ℂ) * (ξ b : ℂ)) * (∑ k : Fin 3, (ξ k : ℂ) ^ 2)⁻¹ := by rfl

/-- Equivalent norm-squared form of `rieszSymbol3D`. -/
lemma rieszSymbol3D_eq_div_norm_sq (a b : Fin 3) (ξ : Euclid3) :
    rieszSymbol3D a b ξ = ((ξ a * ξ b : ℝ) : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [rieszSymbol3D_def, div_eq_mul_inv, Complex.ofReal_mul, EuclideanSpace.norm_sq_eq]
  congr 2
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]

/-- Pointwise bound $\|m_{a,b}^{\mathrm{Riesz}}(\xi)\| \le 1$ on all of $\mathbb{R}^3$. -/
lemma norm_rieszSymbol3D_le_one (a b : Fin 3) (ξ : Euclid3) :
    ‖rieszSymbol3D a b ξ‖ ≤ 1 := by
  rw [rieszSymbol3D_eq_div_norm_sq, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ξ‖)]
  by_cases hξ : ‖ξ‖ = 0
  · simp [hξ]
  · rw [div_le_one (sq_pos_of_ne_zero hξ), abs_mul]
    have ha : |ξ a| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ a
    have hb : |ξ b| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ b
    nlinarith [abs_nonneg (ξ a), abs_nonneg (ξ b)]

private def coordPairFactor {d : ℕ} (a b : Fin d) (k : Fin d) (t : ℝ) : ℂ :=
  if k = a then (if k = b then (t : ℂ) ^ 2 else (t : ℂ))
  else (if k = b then (t : ℂ) else 1)

private def coordPairFactorDeriv {d : ℕ} (a b : Fin d) (k : Fin d) (t : ℝ) : ℂ :=
  if k = a then (if k = b then 2 * (t : ℂ) else 1)
  else (if k = b then 1 else 0)

private lemma prod_coordPairFactor {d : ℕ} (a b : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    (∏ k : Fin d, coordPairFactor a b k (x k)) = (x a : ℂ) * (x b : ℂ) := by
  by_cases hab : a = b
  · subst hab
    rw [Finset.prod_eq_single a]
    · simp [coordPairFactor, sq]
    · intro k _ hka; simp [coordPairFactor, hka]
    · intro h; exact absurd (Finset.mem_univ a) h
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) _
        (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ b⟩)]
    have hrest : (∏ k ∈ (Finset.univ.erase a).erase b, coordPairFactor a b k (x k)) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hkb : k ≠ b := Finset.ne_of_mem_erase hk
        have hka : k ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [coordPairFactor, hka, hkb]
    rw [hrest, mul_one]
    simp [coordPairFactor, hab, Ne.symm hab]

private lemma hasDerivAt_ofReal_id (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
  Complex.ofRealCLM.hasDerivAt

private lemma hasDerivAt_ofReal_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
  have h : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (s : ℂ)) (1 * (t : ℂ) + (t : ℂ) * 1) t :=
    (hasDerivAt_ofReal_id t).mul (hasDerivAt_ofReal_id t)
  have heq : (fun s : ℝ ↦ (s : ℂ) * (s : ℂ)) = fun s : ℝ ↦ (s : ℂ) ^ 2 :=
    funext fun s ↦ (sq (s : ℂ)).symm
  rw [heq] at h
  convert h using 1; ring

private lemma contDiff_coordPairFactor {d : ℕ} (a b k : Fin d) :
    ContDiff ℝ ∞ (coordPairFactor a b k) := by
  by_cases hka : k = a
  · subst hka
    by_cases hkb : k = b
    · subst hkb
      have heq : coordPairFactor k k k = fun t : ℝ ↦ (t : ℂ) * (t : ℂ) :=
        funext fun t ↦ by simp [coordPairFactor, sq]
      rw [heq]; exact Complex.ofRealCLM.contDiff.mul Complex.ofRealCLM.contDiff
    · have heq : coordPairFactor k b k = fun t : ℝ ↦ (t : ℂ) :=
        funext fun t ↦ by simp [coordPairFactor, hkb]
      rw [heq]; exact Complex.ofRealCLM.contDiff
  · by_cases hkb : k = b
    · subst hkb
      have heq : coordPairFactor a k k = fun t : ℝ ↦ (t : ℂ) :=
        funext fun t ↦ by simp [coordPairFactor, hka]
      rw [heq]; exact Complex.ofRealCLM.contDiff
    · have heq : coordPairFactor a b k = fun _ : ℝ ↦ (1 : ℂ) :=
        funext fun t ↦ by simp [coordPairFactor, hka, hkb]
      rw [heq]; exact contDiff_const

private lemma hasDerivAt_coordPairFactor {d : ℕ} (a b k : Fin d) (t : ℝ) :
    HasDerivAt (coordPairFactor a b k) (coordPairFactorDeriv a b k t) t := by
  by_cases hka : k = a
  · subst hka
    by_cases hkb : k = b
    · subst hkb
      have heq : coordPairFactor k k k = fun s : ℝ ↦ (s : ℂ) ^ 2 :=
        funext fun s ↦ by simp [coordPairFactor]
      rw [heq]; simpa [coordPairFactorDeriv] using hasDerivAt_ofReal_sq t
    · have heq : coordPairFactor k b k = fun s : ℝ ↦ (s : ℂ) :=
        funext fun s ↦ by simp [coordPairFactor, hkb]
      rw [heq]; simpa [coordPairFactorDeriv, hkb] using hasDerivAt_ofReal_id t
  · by_cases hkb : k = b
    · subst hkb
      have heq : coordPairFactor a k k = fun s : ℝ ↦ (s : ℂ) :=
        funext fun s ↦ by simp [coordPairFactor, hka]
      rw [heq]; simpa [coordPairFactorDeriv, hka] using hasDerivAt_ofReal_id t
    · have heq : coordPairFactor a b k = fun _ : ℝ ↦ (1 : ℂ) :=
        funext fun s ↦ by simp [coordPairFactor, hka, hkb]
      rw [heq]; simpa [coordPairFactorDeriv, hka, hkb] using hasDerivAt_const t (1 : ℂ)

private lemma prod_weighted_coordPairFactor_le {d : ℕ} (a b : Fin d) (T : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (∏ k : Fin d, if k ∈ T then |x k| * ‖coordPairFactorDeriv a b k (x k)‖
        else ‖coordPairFactor a b k (x k)‖) ≤
      2 * (|x a| * |x b|) := by
  have hle : ∀ k : Fin d,
      (if k ∈ T then |x k| * ‖coordPairFactorDeriv a b k (x k)‖
        else ‖coordPairFactor a b k (x k)‖) ≤
      (if k = a ∧ k = b then 2 else 1) * ‖coordPairFactor a b k (x k)‖ := by
    intro k
    by_cases hka : k = a
    · subst hka
      by_cases hkb : k = b
      · subst hkb
        by_cases hkT : k ∈ T
        · simp only [coordPairFactor, coordPairFactorDeriv, hkT, and_self, ↓reduceIte,
            norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [sq_nonneg |x k|]
        · simp only [coordPairFactor, hkT, and_self, ↓reduceIte, norm_pow,
            Complex.norm_real, Real.norm_eq_abs]
          nlinarith [sq_nonneg |x k|]
      · by_cases hkT : k ∈ T <;>
          simp [coordPairFactor, coordPairFactorDeriv, hkb, hkT]
    · by_cases hkb : k = b
      · subst hkb
        by_cases hkT : k ∈ T <;>
          simp [coordPairFactor, coordPairFactorDeriv, hka, hkT]
      · by_cases hkT : k ∈ T <;>
          simp [coordPairFactor, coordPairFactorDeriv, hka, hkb, hkT]
  calc (∏ k : Fin d, if k ∈ T then |x k| * ‖coordPairFactorDeriv a b k (x k)‖
          else ‖coordPairFactor a b k (x k)‖)
      ≤ ∏ k : Fin d, ((if k = a ∧ k = b then (2 : ℝ) else 1) *
          ‖coordPairFactor a b k (x k)‖) :=
        prod_le_prod_real Finset.univ (fun k _ ↦ by split_ifs <;> positivity) (fun k _ ↦ hle k)
    _ = (∏ k : Fin d, if k = a ∧ k = b then (2 : ℝ) else 1) *
          ‖∏ k : Fin d, coordPairFactor a b k (x k)‖ := by
        rw [Finset.prod_mul_distrib, norm_prod]
    _ ≤ 2 * (|x a| * |x b|) := by
        rw [prod_coordPairFactor, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have h2 : (∏ k : Fin d, if k = a ∧ k = b then (2 : ℝ) else 1) ≤ 2 := by
          by_cases hab : a = b
          · subst hab
            rw [Finset.prod_eq_single a]
            · simp
            · intro k _ hka; simp [hka]
            · intro h; exact absurd (Finset.mem_univ a) h
          · have h1 : (∏ k : Fin d, if k = a ∧ k = b then (2 : ℝ) else 1) = 1 :=
              Finset.prod_eq_one fun k _ ↦ by
                have : ¬ (k = a ∧ k = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
                simp [this]
            rw [h1]; norm_num
        exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Marcinkiewicz symbol bound for the 3D Riesz transform symbol `rieszSymbol3D a b`. -/
theorem satisfiesLizorkinSymbolBound_rieszSymbol3D (a b : Fin 3) :
    SatisfiesLizorkinSymbolBound 3 0 768 (rieszSymbol3D a b) := by
  let g : Fin 3 → ℝ → ℂ := fun _ t ↦ (t : ℂ) ^ 2
  let g' : Fin 3 → ℝ → ℂ := fun _ t ↦ 2 * (t : ℂ)
  have hD_eq : ∀ ξ : Euclid3, ∑ k : Fin 3, g k (ξ k) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := fun ξ ↦ by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [g]; rw [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
  have hD_ne : ∀ ξ ∈ nonZeroCoordSet 3, (∑ k : Fin 3, g k (ξ k)) ≠ 0 := by
    intro ξ hξ
    rw [hD_eq, Complex.ofReal_ne_zero]
    have h0 : ξ 0 ≠ 0 := mem_nonZeroCoordSet.1 hξ 0
    have hle : |ξ 0| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
    have hpos : 0 < ‖ξ‖ := (abs_pos.2 h0).trans_le hle
    exact (sq_pos_of_pos hpos).ne'
  have hm_eq : rieszSymbol3D a b =
      fun ξ ↦ (∏ k : Fin 3, coordPairFactor a b k (ξ k)) * (∑ k : Fin 3, g k (ξ k))⁻¹ := by
    ext ξ; rw [rieszSymbol3D_def, prod_coordPairFactor]
  have hg_cd : ∀ k : Fin 3, ContDiff ℝ ∞ (g k) := fun _ ↦
    (Complex.ofRealCLM.contDiff).pow 2
  have hcd : ContDiffOn ℝ ∞ (rieszSymbol3D a b) (nonZeroCoordSet 3) := by
    rw [hm_eq]
    refine (contDiff_prod fun k _ ↦
      (contDiff_coordPairFactor a b k).comp
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffOn.mul ?_
    exact (ContDiff.sum fun k _ ↦
      (hg_cd k).comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffOn.inv hD_ne
  have hmeas : AEStronglyMeasurable (rieszSymbol3D a b) volume := by
    have hcont : Continuous fun ξ : Euclid3 ↦ (ξ a : ℂ) * (ξ b : ℂ) :=
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ a)).mul
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ b))
    have hden : Measurable fun ξ : Euclid3 ↦ (∑ k : Fin 3, (ξ k : ℂ) ^ 2)⁻¹ :=
      (continuous_finsetSum _ fun k _ ↦
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ k)).pow 2).measurable.inv
    exact (hcont.measurable.mul hden).aestronglyMeasurable
  refine satisfiesLizorkinSymbolBound_zero_of_binIdx (by norm_num) hmeas hcd
    (Eventually.of_forall fun ξ ↦ (norm_rieszSymbol3D_le_one a b ξ).trans (by norm_num)) ?_
  intro S ξ hξ
  rw [hm_eq]
  have hbound := norm_prod_abs_complexMultiIndexPartialDeriv_binIdx_separable_le
    (isOpen_nonZeroCoordSet 3) (fun k ↦ contDiff_coordPairFactor a b k)
    (fun k t ↦ hasDerivAt_coordPairFactor a b k t)
    (g := g) (g' := g') hg_cd (fun _ t ↦ hasDerivAt_ofReal_sq t)
    hD_ne (A := 2) (by norm_num) (B := fun _ ↦ 2) (fun _ ↦ by norm_num)
    (fun T y hy ↦ by
      rw [hD_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y‖)]
      have ha : |y a| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y a
      have hb : |y b| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y b
      exact (prod_weighted_coordPairFactor_le a b T y).trans
        (by nlinarith [abs_nonneg (y a), abs_nonneg (y b)]))
    (fun k y _ ↦ by
      rw [hD_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y‖)]
      dsimp only [g']
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      have hk : |y k| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y k
      nlinarith [abs_nonneg (y k)])
    S hξ
  exact hbound.trans (by norm_num [Nat.factorial])

/-- Stationary 3D Oseen dispersion denominator $D_\lambda(\xi) = 4\pi^2 \|\xi\|^2 - 2\pi i \lambda
\xi_0$. -/
def stationaryOseenDisp3D (lam : ℝ) (ξ : Euclid3) : ℂ :=
  ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) - Complex.I * ((2 * Real.pi * lam * ξ 0 : ℝ) : ℂ)

/-- Definitional unfolding of `stationaryOseenDisp3D`. -/
lemma stationaryOseenDisp3D_def (lam : ℝ) (ξ : Euclid3) :
    stationaryOseenDisp3D lam ξ =
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) - Complex.I * ((2 * Real.pi * lam * ξ 0 : ℝ) : ℂ) :=
  by rfl

private def stDispCoord (lam : ℝ) (k : Fin 3) (t : ℝ) : ℂ :=
  if k = 0 then ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 -
      Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ) * (t : ℂ)
  else ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2

private def stDispCoordDeriv (lam : ℝ) (k : Fin 3) (t : ℝ) : ℂ :=
  if k = 0 then ((8 * Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) -
      Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)
  else ((8 * Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ)

private lemma sum_stDispCoord (lam : ℝ) (ξ : Euclid3) :
    (∑ k : Fin 3, stDispCoord lam k (ξ k)) = stationaryOseenDisp3D lam ξ := by
  rw [stationaryOseenDisp3D_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [stDispCoord, ↓reduceIte, Fin.one_eq_zero_iff, Fin.reduceEq,
    Real.norm_eq_abs, sq_abs]
  push_cast
  ring

private lemma contDiff_stDispCoord (lam : ℝ) (k : Fin 3) :
    ContDiff ℝ ∞ (stDispCoord lam k) := by
  by_cases hk0 : k = 0
  · have heq : stDispCoord lam k = fun s : ℝ ↦
        ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 -
          Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ) * (s : ℂ) :=
      funext fun s ↦ by simp [stDispCoord, hk0]
    rw [heq]
    exact (contDiff_const.mul ((Complex.ofRealCLM.contDiff).pow 2)).sub
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
  · have heq : stDispCoord lam k = fun s : ℝ ↦ ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 :=
      funext fun s ↦ by simp [stDispCoord, hk0]
    rw [heq]
    exact contDiff_const.mul ((Complex.ofRealCLM.contDiff).pow 2)

private lemma hasDerivAt_stDispCoord (lam : ℝ) (k : Fin 3) (t : ℝ) :
    HasDerivAt (stDispCoord lam k) (stDispCoordDeriv lam k t) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2)
      (((8 * Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ)) t := by
    have h1 := (hasDerivAt_ofReal_sq t).const_mul ((4 * Real.pi ^ 2 : ℝ) : ℂ)
    convert h1 using 1; push_cast; ring
  by_cases hk0 : k = 0
  · have heq : stDispCoord lam k = fun s : ℝ ↦
        ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 -
          Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ) * (s : ℂ) :=
      funext fun s ↦ by simp [stDispCoord, hk0]
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ) * (s : ℂ))
        (Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)) t := by
      simpa using (hasDerivAt_ofReal_id t).const_mul (Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ))
    rw [heq]
    simpa [stDispCoordDeriv, hk0] using hsq.fun_sub hlin
  · have heq : stDispCoord lam k = fun s : ℝ ↦ ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 :=
      funext fun s ↦ by simp [stDispCoord, hk0]
    rw [heq]
    simpa [stDispCoordDeriv, hk0] using hsq

/-- Lower bounds on $\|D_\lambda(\xi)\|$ by its real and imaginary parts. -/
lemma stationaryOseenDisp3D_bounds (lam : ℝ) (ξ : Euclid3) :
    4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 ≤ ‖stationaryOseenDisp3D lam ξ‖ ∧
      |2 * Real.pi * lam * ξ 0| ≤ ‖stationaryOseenDisp3D lam ξ‖ := by
  have hre : (stationaryOseenDisp3D lam ξ).re = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
    simp only [stationaryOseenDisp3D_def, Complex.sub_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (stationaryOseenDisp3D lam ξ).im = -(2 * Real.pi * lam * ξ 0) := by
    simp only [stationaryOseenDisp3D_def, Complex.sub_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine ⟨?_, ?_⟩
  · calc 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 = (stationaryOseenDisp3D lam ξ).re := hre.symm
      _ ≤ |(stationaryOseenDisp3D lam ξ).re| := le_abs_self _
      _ ≤ ‖stationaryOseenDisp3D lam ξ‖ := Complex.abs_re_le_norm _
  · calc |2 * Real.pi * lam * ξ 0| = |(stationaryOseenDisp3D lam ξ).im| := by rw [him, abs_neg]
      _ ≤ ‖stationaryOseenDisp3D lam ξ‖ := Complex.abs_im_le_norm _

/-- Nonvanishing of `stationaryOseenDisp3D lam ξ` for every $\xi \ne 0$. -/
lemma stationaryOseenDisp3D_ne_zero (lam : ℝ) {ξ : Euclid3} (hξ : ξ ≠ 0) :
    stationaryOseenDisp3D lam ξ ≠ 0 := by
  intro h0
  have hle := (stationaryOseenDisp3D_bounds lam ξ).1
  rw [h0, norm_zero] at hle
  have hpos : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
    have : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    positivity
  linarith

private lemma stDispCoordDeriv_weighted_le {lam : ℝ} (hlam : 0 < lam) (k : Fin 3) (ξ : Euclid3) :
    |ξ k| * ‖stDispCoordDeriv lam k (ξ k)‖ ≤
      (if k = 0 then (3 : ℝ) else 2) * ‖stationaryOseenDisp3D lam ξ‖ := by
  have ⟨hre, him⟩ := stationaryOseenDisp3D_bounds lam ξ
  have hk_le : |ξ k| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ k
  have hk_sq : ξ k ^ 2 ≤ ‖ξ‖ ^ 2 := by
    have h1 : |ξ k| ^ 2 ≤ ‖ξ‖ ^ 2 := sq_le_sq' (by linarith [abs_nonneg (ξ k)]) hk_le
    simpa [sq_abs] using h1
  dsimp only [stDispCoordDeriv]
  split_ifs with h0
  · subst h0
    have htri : ‖((8 * Real.pi ^ 2 : ℝ) : ℂ) * (ξ 0 : ℂ) -
        Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)‖ ≤
        8 * Real.pi ^ 2 * |ξ 0| + 2 * Real.pi * lam := by
      calc _ ≤ ‖((8 * Real.pi ^ 2 : ℝ) : ℂ) * (ξ 0 : ℂ)‖ +
              ‖Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = 8 * Real.pi ^ 2 * |ξ 0| + 2 * Real.pi * lam := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * Real.pi ^ 2),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * lam)]
    have him' : 2 * Real.pi * lam * |ξ 0| ≤ ‖stationaryOseenDisp3D lam ξ‖ := by
      rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * lam)] at him
    have h1 : |ξ 0| * (8 * Real.pi ^ 2 * |ξ 0| + 2 * Real.pi * lam) =
        8 * Real.pi ^ 2 * ξ 0 ^ 2 + 2 * Real.pi * lam * |ξ 0| := by
      have : |ξ 0| * |ξ 0| = ξ 0 ^ 2 := by rw [← sq, sq_abs]
      nlinarith
    calc |ξ 0| * ‖((8 * Real.pi ^ 2 : ℝ) : ℂ) * (ξ 0 : ℂ) -
            Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)‖
        ≤ |ξ 0| * (8 * Real.pi ^ 2 * |ξ 0| + 2 * Real.pi * lam) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = 8 * Real.pi ^ 2 * ξ 0 ^ 2 + 2 * Real.pi * lam * |ξ 0| := h1
      _ ≤ 2 * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) + ‖stationaryOseenDisp3D lam ξ‖ := by
          nlinarith [sq_nonneg Real.pi]
      _ ≤ 3 * ‖stationaryOseenDisp3D lam ξ‖ := by linarith
  · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * Real.pi ^ 2)]
    have h1 : |ξ k| * (8 * Real.pi ^ 2 * |ξ k|) = 8 * Real.pi ^ 2 * ξ k ^ 2 := by
      have : |ξ k| * |ξ k| = ξ k ^ 2 := by rw [← sq, sq_abs]
      nlinarith
    rw [h1]
    nlinarith [sq_nonneg Real.pi]

/-- Stationary 3D Oseen Hessian symbol $-4\pi^2 \xi_a \xi_b / D_\lambda(\xi)$. -/
def stationaryOseenHessSymbol (lam : ℝ) (a b : Fin 3) (ξ : Euclid3) : ℂ :=
  ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) * ((ξ a : ℂ) * (ξ b : ℂ)) * (stationaryOseenDisp3D lam ξ)⁻¹

/-- Definitional unfolding of `stationaryOseenHessSymbol`. -/
lemma stationaryOseenHessSymbol_def (lam : ℝ) (a b : Fin 3) (ξ : Euclid3) :
    stationaryOseenHessSymbol lam a b ξ =
      ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) * ((ξ a : ℂ) * (ξ b : ℂ)) *
        (stationaryOseenDisp3D lam ξ)⁻¹ := by rfl

/-- Pointwise bound $\|m_{a,b}^{\mathrm{st}}(\xi)\| \le 1$ uniformly in $\lambda > 0$. -/
lemma norm_stationaryOseenHessSymbol_le_one (lam : ℝ) (a b : Fin 3) (ξ : Euclid3) :
    ‖stationaryOseenHessSymbol lam a b ξ‖ ≤ 1 := by
  rw [stationaryOseenHessSymbol_def, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2)]
  by_cases hξ : ξ = 0
  · simp [hξ]
  · have hDpos : 0 < ‖stationaryOseenDisp3D lam ξ‖ :=
      norm_pos_iff.2 (stationaryOseenDisp3D_ne_zero lam hξ)
    rw [← div_eq_mul_inv, div_le_one hDpos]
    have ha : |ξ a| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ a
    have hb : |ξ b| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ b
    have hre := (stationaryOseenDisp3D_bounds lam ξ).1
    have hab : |ξ a| * |ξ b| ≤ ‖ξ‖ ^ 2 := by nlinarith [abs_nonneg (ξ a), abs_nonneg (ξ b)]
    nlinarith [sq_nonneg Real.pi]

/-- Uniform ($\lambda$-independent) Marcinkiewicz symbol bound for `stationaryOseenHessSymbol`. -/
theorem satisfiesLizorkinSymbolBound_stationaryOseenHessSymbol {lam : ℝ} (hlam : 0 < lam)
    (a b : Fin 3) :
    SatisfiesLizorkinSymbolBound 3 0 1152 (stationaryOseenHessSymbol lam a b) := by
  let c : ℂ := ((-(4 * Real.pi ^ 2) : ℝ) : ℂ)
  let h : Fin 3 → ℝ → ℂ := fun k t ↦ (if k = 0 then c else 1) * coordPairFactor a b k t
  let h' : Fin 3 → ℝ → ℂ := fun k t ↦ (if k = 0 then c else 1) * coordPairFactorDeriv a b k t
  have hprod : ∀ ξ : Euclid3, (∏ k : Fin 3, h k (ξ k)) = c * ((ξ a : ℂ) * (ξ b : ℂ)) := fun ξ ↦ by
    dsimp only [h]
    rw [Finset.prod_mul_distrib, prod_coordPairFactor, Fin.prod_univ_three]
    simp
  have hm_eq : stationaryOseenHessSymbol lam a b =
      fun ξ ↦ (∏ k : Fin 3, h k (ξ k)) * (∑ k : Fin 3, stDispCoord lam k (ξ k))⁻¹ := by
    ext ξ; rw [stationaryOseenHessSymbol_def, hprod, sum_stDispCoord]
  have hD_ne : ∀ ξ ∈ nonZeroCoordSet 3, (∑ k : Fin 3, stDispCoord lam k (ξ k)) ≠ 0 := by
    intro ξ hξ
    rw [sum_stDispCoord]
    exact stationaryOseenDisp3D_ne_zero lam fun h0 ↦ (mem_nonZeroCoordSet.1 hξ 0) (by simp [h0])
  have hcd : ContDiffOn ℝ ∞ (stationaryOseenHessSymbol lam a b) (nonZeroCoordSet 3) := by
    rw [hm_eq]
    refine (contDiff_prod fun k _ ↦
      (contDiff_const.mul (contDiff_coordPairFactor a b k)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffOn.mul ?_
    exact (ContDiff.sum fun k _ ↦
      (contDiff_stDispCoord lam k).comp
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffOn.inv hD_ne
  have hmeas : AEStronglyMeasurable (stationaryOseenHessSymbol lam a b) volume := by
    have hnum : Continuous fun ξ : Euclid3 ↦ c * ((ξ a : ℂ) * (ξ b : ℂ)) :=
      continuous_const.mul
        ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ a)).mul
          (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ b)))
    have hden : Measurable fun ξ : Euclid3 ↦ (stationaryOseenDisp3D lam ξ)⁻¹ := by
      have hcden : Continuous (stationaryOseenDisp3D lam) := by
        have heq : stationaryOseenDisp3D lam = fun ξ ↦ ∑ k : Fin 3, stDispCoord lam k (ξ k) :=
          funext fun ξ ↦ (sum_stDispCoord lam ξ).symm
        rw [heq]
        exact continuous_finsetSum _ fun k _ ↦
          (contDiff_stDispCoord lam k).continuous.comp (PiLp.continuous_apply 2 _ k)
      exact hcden.measurable.inv
    exact (hnum.measurable.mul hden).aestronglyMeasurable
  refine satisfiesLizorkinSymbolBound_zero_of_binIdx (by norm_num) hmeas hcd
    (Eventually.of_forall fun ξ ↦
      (norm_stationaryOseenHessSymbol_le_one lam a b ξ).trans (by norm_num)) ?_
  intro S ξ hξ
  rw [hm_eq]
  have hBprod : (∏ k : Fin 3, if k = (0 : Fin 3) then (3 : ℝ) else 2) = 12 := by
    rw [Fin.prod_univ_three]; norm_num
  have hbound := norm_prod_abs_complexMultiIndexPartialDeriv_binIdx_separable_le
    (isOpen_nonZeroCoordSet 3)
    (fun k ↦ contDiff_const.mul (contDiff_coordPairFactor a b k))
    (fun k t ↦ (hasDerivAt_coordPairFactor a b k t).const_mul _)
    (fun k ↦ contDiff_stDispCoord lam k)
    (fun k t ↦ hasDerivAt_stDispCoord lam k t)
    hD_ne (A := 2) (by norm_num) (B := fun k ↦ if k = 0 then 3 else 2)
    (fun k ↦ by split_ifs <;> norm_num)
    (fun T y _ ↦ by
      rw [sum_stDispCoord]
      have hnorm_c : ‖c‖ = 4 * Real.pi ^ 2 := by
        dsimp only [c]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2)]
      have hfac : (∏ k : Fin 3, if k ∈ T then |y k| * ‖h' k (y k)‖ else ‖h k (y k)‖) =
          (4 * Real.pi ^ 2) *
            (∏ k : Fin 3, if k ∈ T then |y k| * ‖coordPairFactorDeriv a b k (y k)‖
              else ‖coordPairFactor a b k (y k)‖) := by
        have hpt : ∀ k : Fin 3,
            (if k ∈ T then |y k| * ‖h' k (y k)‖ else ‖h k (y k)‖) =
            (if k = 0 then 4 * Real.pi ^ 2 else 1) *
              (if k ∈ T then |y k| * ‖coordPairFactorDeriv a b k (y k)‖
                else ‖coordPairFactor a b k (y k)‖) := by
          intro k
          dsimp only [h, h']
          by_cases hk0 : k = 0
          · subst hk0
            by_cases hkT : (0 : Fin 3) ∈ T
            · simp only [hkT, ↓reduceIte, norm_mul, hnorm_c]; ring
            · simp only [hkT, ↓reduceIte, norm_mul, hnorm_c]
          · by_cases hkT : k ∈ T
            · simp only [hk0, hkT, ↓reduceIte, one_mul]
            · simp only [hk0, hkT, ↓reduceIte, one_mul]
        simp_rw [hpt]
        rw [Finset.prod_mul_distrib, Fin.prod_univ_three]
        simp
      rw [hfac]
      have ha : |y a| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y a
      have hb : |y b| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y b
      have hre := (stationaryOseenDisp3D_bounds lam y).1
      calc (4 * Real.pi ^ 2) *
              (∏ k : Fin 3, if k ∈ T then |y k| * ‖coordPairFactorDeriv a b k (y k)‖
                else ‖coordPairFactor a b k (y k)‖)
          ≤ (4 * Real.pi ^ 2) * (2 * (|y a| * |y b|)) :=
            mul_le_mul_of_nonneg_left (prod_weighted_coordPairFactor_le a b T y) (by positivity)
        _ ≤ 2 * (4 * Real.pi ^ 2 * ‖y‖ ^ 2) := by
            have hab : |y a| * |y b| ≤ ‖y‖ ^ 2 := by nlinarith [abs_nonneg (y a), abs_nonneg (y b)]
            nlinarith [sq_nonneg Real.pi]
        _ ≤ 2 * ‖stationaryOseenDisp3D lam y‖ := by linarith)
    (fun k y _ ↦ by
      rw [sum_stDispCoord]
      exact stDispCoordDeriv_weighted_le hlam k y)
    S hξ
  rw [hBprod] at hbound
  exact hbound.trans (by norm_num [Nat.factorial])

/-- Stationary 3D Oseen drift symbol $2\pi i \lambda \xi_0 / D_\lambda(\xi)$. -/
def stationaryOseenDriftSymbol (lam : ℝ) (ξ : Euclid3) : ℂ :=
  (Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ) * (ξ 0 : ℂ)) * (stationaryOseenDisp3D lam ξ)⁻¹

/-- Definitional unfolding of `stationaryOseenDriftSymbol`. -/
lemma stationaryOseenDriftSymbol_def (lam : ℝ) (ξ : Euclid3) :
    stationaryOseenDriftSymbol lam ξ =
      (Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ) * (ξ 0 : ℂ)) *
        (stationaryOseenDisp3D lam ξ)⁻¹ := by rfl

/-- Pointwise bound $\|m_{\mathrm{dr}}^{\mathrm{st}}(\xi)\| \le 1$ uniformly in $\lambda > 0$. -/
lemma norm_stationaryOseenDriftSymbol_le_one (lam : ℝ) (ξ : Euclid3) :
    ‖stationaryOseenDriftSymbol lam ξ‖ ≤ 1 := by
  rw [stationaryOseenDriftSymbol_def, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_I,
    one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hξ : ξ = 0
  · simp [hξ]
  · have hDpos : 0 < ‖stationaryOseenDisp3D lam ξ‖ :=
      norm_pos_iff.2 (stationaryOseenDisp3D_ne_zero lam hξ)
    rw [← div_eq_mul_inv, div_le_one hDpos, ← abs_mul]
    exact (stationaryOseenDisp3D_bounds lam ξ).2

/-- Uniform ($\lambda$-independent) Marcinkiewicz symbol bound for `stationaryOseenDriftSymbol`. -/
theorem satisfiesLizorkinSymbolBound_stationaryOseenDriftSymbol {lam : ℝ} (hlam : 0 < lam) :
    SatisfiesLizorkinSymbolBound 3 0 576 (stationaryOseenDriftSymbol lam) := by
  let c : ℂ := Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)
  let h : Fin 3 → ℝ → ℂ := fun k t ↦ if k = 0 then c * (t : ℂ) else 1
  let h' : Fin 3 → ℝ → ℂ := fun k _ ↦ if k = 0 then c else 0
  have hprod : ∀ ξ : Euclid3, (∏ k : Fin 3, h k (ξ k)) = c * (ξ 0 : ℂ) := fun ξ ↦ by
    rw [Fin.prod_univ_three]; simp [h]
  have hm_eq : stationaryOseenDriftSymbol lam =
      fun ξ ↦ (∏ k : Fin 3, h k (ξ k)) * (∑ k : Fin 3, stDispCoord lam k (ξ k))⁻¹ := by
    ext ξ; rw [stationaryOseenDriftSymbol_def, hprod, sum_stDispCoord]
  have hD_ne : ∀ ξ ∈ nonZeroCoordSet 3, (∑ k : Fin 3, stDispCoord lam k (ξ k)) ≠ 0 := by
    intro ξ hξ
    rw [sum_stDispCoord]
    exact stationaryOseenDisp3D_ne_zero lam fun h0 ↦ (mem_nonZeroCoordSet.1 hξ 0) (by simp [h0])
  have hh_cd : ∀ k : Fin 3, ContDiff ℝ ∞ (h k) := fun k ↦ by
    by_cases hk0 : k = 0
    · have heq : h k = fun s : ℝ ↦ c * (s : ℂ) := funext fun s ↦ by simp [h, hk0]
      rw [heq]; exact contDiff_const.mul Complex.ofRealCLM.contDiff
    · have heq : h k = fun _ : ℝ ↦ (1 : ℂ) := funext fun s ↦ by simp [h, hk0]
      rw [heq]; exact contDiff_const
  have hh_deriv : ∀ k t, HasDerivAt (h k) (h' k t) t := fun k t ↦ by
    by_cases hk0 : k = 0
    · have heq : h k = fun s : ℝ ↦ c * (s : ℂ) := funext fun s ↦ by simp [h, hk0]
      rw [heq]; simpa [h', hk0] using (hasDerivAt_ofReal_id t).const_mul c
    · have heq : h k = fun _ : ℝ ↦ (1 : ℂ) := funext fun s ↦ by simp [h, hk0]
      rw [heq]; simpa [h', hk0] using hasDerivAt_const t (1 : ℂ)
  have hcd : ContDiffOn ℝ ∞ (stationaryOseenDriftSymbol lam) (nonZeroCoordSet 3) := by
    rw [hm_eq]
    refine (contDiff_prod fun k _ ↦
      (hh_cd k).comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffOn.mul ?_
    exact (ContDiff.sum fun k _ ↦
      (contDiff_stDispCoord lam k).comp
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffOn.inv hD_ne
  have hmeas : AEStronglyMeasurable (stationaryOseenDriftSymbol lam) volume := by
    have hnum : Continuous fun ξ : Euclid3 ↦ c * (ξ 0 : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0))
    have hden : Measurable fun ξ : Euclid3 ↦ (stationaryOseenDisp3D lam ξ)⁻¹ := by
      have hcden : Continuous (stationaryOseenDisp3D lam) := by
        have heq : stationaryOseenDisp3D lam = fun ξ ↦ ∑ k : Fin 3, stDispCoord lam k (ξ k) :=
          funext fun ξ ↦ (sum_stDispCoord lam ξ).symm
        rw [heq]
        exact continuous_finsetSum _ fun k _ ↦
          (contDiff_stDispCoord lam k).continuous.comp (PiLp.continuous_apply 2 _ k)
      exact hcden.measurable.inv
    exact (hnum.measurable.mul hden).aestronglyMeasurable
  refine satisfiesLizorkinSymbolBound_zero_of_binIdx (by norm_num) hmeas hcd
    (Eventually.of_forall fun ξ ↦
      (norm_stationaryOseenDriftSymbol_le_one lam ξ).trans (by norm_num)) ?_
  intro S ξ hξ
  rw [hm_eq]
  have hBprod : (∏ k : Fin 3, if k = (0 : Fin 3) then (3 : ℝ) else 2) = 12 := by
    rw [Fin.prod_univ_three]; norm_num
  have hbound := norm_prod_abs_complexMultiIndexPartialDeriv_binIdx_separable_le
    (isOpen_nonZeroCoordSet 3) hh_cd hh_deriv
    (fun k ↦ contDiff_stDispCoord lam k)
    (fun k t ↦ hasDerivAt_stDispCoord lam k t)
    hD_ne (A := 1) (by norm_num) (B := fun k ↦ if k = 0 then 3 else 2)
    (fun k ↦ by split_ifs <;> norm_num)
    (fun T y _ ↦ by
      rw [sum_stDispCoord, one_mul, Fin.prod_univ_three]
      have hnorm_c : ‖c‖ = |2 * Real.pi * lam| := by
        dsimp only [c]
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h0 : (if (0 : Fin 3) ∈ T then |y 0| * ‖h' 0 (y 0)‖ else ‖h 0 (y 0)‖) =
          |2 * Real.pi * lam * y 0| := by
        by_cases h0T : (0 : Fin 3) ∈ T
        · simp only [h0T, ↓reduceIte, h', hnorm_c]
          rw [mul_comm, ← abs_mul]
        · simp only [h0T, ↓reduceIte, h, norm_mul, hnorm_c, Complex.norm_real, Real.norm_eq_abs,
            ← abs_mul]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h1 : (if (1 : Fin 3) ∈ T then |y 1| * ‖h' 1 (y 1)‖ else ‖h 1 (y 1)‖) ≤ 1 := by
        by_cases h1T : (1 : Fin 3) ∈ T <;> simp [h1T, h, h', h10]
      have h2 : (if (2 : Fin 3) ∈ T then |y 2| * ‖h' 2 (y 2)‖ else ‖h 2 (y 2)‖) ≤ 1 := by
        by_cases h2T : (2 : Fin 3) ∈ T <;> simp [h2T, h, h', h20]
      have h12 : (if (1 : Fin 3) ∈ T then |y 1| * ‖h' 1 (y 1)‖ else ‖h 1 (y 1)‖) *
          (if (2 : Fin 3) ∈ T then |y 2| * ‖h' 2 (y 2)‖ else ‖h 2 (y 2)‖) ≤ 1 := by
        have h1_0 : 0 ≤ if (1 : Fin 3) ∈ T then |y 1| * ‖h' 1 (y 1)‖ else ‖h 1 (y 1)‖ := by
          split_ifs <;> positivity
        have h2_0 : 0 ≤ if (2 : Fin 3) ∈ T then |y 2| * ‖h' 2 (y 2)‖ else ‖h 2 (y 2)‖ := by
          split_ifs <;> positivity
        nlinarith
      rw [h0, mul_assoc]
      calc |2 * Real.pi * lam * y 0| *
              ((if (1 : Fin 3) ∈ T then |y 1| * ‖h' 1 (y 1)‖ else ‖h 1 (y 1)‖) *
                (if (2 : Fin 3) ∈ T then |y 2| * ‖h' 2 (y 2)‖ else ‖h 2 (y 2)‖))
          ≤ |2 * Real.pi * lam * y 0| * 1 :=
            mul_le_mul_of_nonneg_left h12 (abs_nonneg _)
        _ = |2 * Real.pi * lam * y 0| := mul_one _
        _ ≤ ‖stationaryOseenDisp3D lam y‖ := (stationaryOseenDisp3D_bounds lam y).2)
    (fun k y _ ↦ by
      rw [sum_stDispCoord]
      exact stDispCoordDeriv_weighted_le hlam k y)
    S hξ
  rw [hBprod] at hbound
  exact hbound.trans (by norm_num [Nat.factorial])

/-- Uniform $L^q(\mathbb{R}^3)$ multiplier bounds for the 3D Riesz and stationary Oseen symbols. -/
theorem exists_isEuclideanLpMultiplier_3D_oseen {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧
      (∀ a b : Fin 3, IsEuclideanLpMultiplier 3 q q C (rieszSymbol3D a b)) ∧
      (∀ lam : ℝ, 0 < lam →
        (∀ a b : Fin 3, IsEuclideanLpMultiplier 3 q q C (stationaryOseenHessSymbol lam a b)) ∧
        IsEuclideanLpMultiplier 3 q q C (stationaryOseenDriftSymbol lam)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := marcinkiewicz_fourier_multiplier_pure 3 hq
  refine ⟨C₀ * 1152, by positivity, fun a b ↦ ?_, fun lam hlam ↦ ⟨fun a b ↦ ?_, ?_⟩⟩
  · exact (hC₀ 768 _ (satisfiesLizorkinSymbolBound_rieszSymbol3D a b)).mono_const
      (by nlinarith)
  · exact hC₀ 1152 _ (satisfiesLizorkinSymbolBound_stationaryOseenHessSymbol hlam a b)
  · exact (hC₀ 576 _ (satisfiesLizorkinSymbolBound_stationaryOseenDriftSymbol hlam)).mono_const
      (by nlinarith)

end ThreeDimOseenMultipliers

/-! ### Section 3: Four-Dimensional Oscillatory Oseen Multipliers -/

section FourDimOscillatoryOseenMultipliers

/-- Smooth 1D bump function equal to $1$ on $[-1/4, 1/4]$ and supported in $(-3/4, 3/4)$. -/
def oscBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

/-- Smooth frequency cutoff $\chi(t) = 1 - \text{oscBump}(t)$ vanishing on $[-1/4, 1/4]$ and equal
to $1$ for $|t| \ge 3/4$ (in particular on $\mathbb{Z} \setminus \{0\}$). -/
def oscCutoff (t : ℝ) : ℝ := 1 - oscBump t

/-- Definitional unfolding of `oscCutoff`. -/
lemma oscCutoff_def (t : ℝ) : oscCutoff t = 1 - oscBump t := by rfl

/-- Global smoothness of `oscCutoff`. -/
lemma contDiff_oscCutoff : ContDiff ℝ ∞ oscCutoff :=
  contDiff_const.sub oscBump.contDiff

/-- Range bound $0 \le \chi(t) \le 1$ for all $t \in \mathbb{R}$. -/
lemma oscCutoff_mem_Icc (t : ℝ) : 0 ≤ oscCutoff t ∧ oscCutoff t ≤ 1 := by
  rw [oscCutoff_def]
  exact ⟨sub_nonneg.2 oscBump.le_one, sub_le_self 1 oscBump.nonneg⟩

/-- Vanishing of `oscCutoff` on $[-1/4, 1/4]$. -/
lemma oscCutoff_eq_zero_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 4) : oscCutoff t = 0 := by
  rw [oscCutoff_def]
  have hmem : t ∈ Metric.closedBall (0 : ℝ) oscBump.rIn := by
    simpa [oscBump, Metric.mem_closedBall, Real.dist_eq] using ht
  rw [oscBump.one_of_mem_closedBall hmem, sub_self]

/-- At $t = 0$, `oscCutoff` vanishes. -/
@[simp]
lemma oscCutoff_zero : oscCutoff 0 = 0 :=
  oscCutoff_eq_zero_of_abs_le (by norm_num)

/-- Unit value of `oscCutoff` for $|t| \ge 3/4$. -/
lemma oscCutoff_eq_one_of_abs_ge {t : ℝ} (ht : 3 / 4 ≤ |t|) : oscCutoff t = 1 := by
  rw [oscCutoff_def]
  have hnot : t ∉ Function.support oscBump := by
    rw [oscBump.support_eq]
    simp only [oscBump, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
    exact ht
  rw [Function.notMem_support.1 hnot, sub_zero]

/-- On every nonzero integer $k \in \mathbb{Z} \setminus \{0\}$, `oscCutoff k = 1`. -/
lemma oscCutoff_int_eq_one {k : ℤ} (hk : k ≠ 0) : oscCutoff (k : ℝ) = 1 := by
  refine oscCutoff_eq_one_of_abs_ge ?_
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    exact_mod_cast hk1
  linarith

private lemma deriv_oscCutoff_eq_zero_of_abs_gt {t : ℝ} (ht : 3 / 4 < |t|) :
    deriv oscCutoff t = 0 := by
  have hU : IsOpen {s : ℝ | 3 / 4 < |s|} :=
    isOpen_lt continuous_const continuous_abs
  have hev : oscCutoff =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_iff_exists_mem.2
      ⟨{s : ℝ | 3 / 4 < |s|}, hU.mem_nhds ht, fun s hs ↦ oscCutoff_eq_one_of_abs_ge hs.le⟩
  rw [hev.deriv_eq, deriv_const]

private lemma exists_oscCutoff_weighted_deriv_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, |t| * |deriv oscCutoff t| ≤ C := by
  have hcont : Continuous fun t : ℝ ↦ |t| * |deriv oscCutoff t| :=
    continuous_abs.mul
      (continuous_abs.comp (contDiff_infty_iff_deriv.1 contDiff_oscCutoff).2.continuous)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (3 / 4)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 1 M, le_max_left 1 M, fun t ↦ ?_⟩
  by_cases ht : |t| ≤ 3 / 4
  · have hmem : t ∈ Metric.closedBall (0 : ℝ) (3 / 4) := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using ht
    have hle := hM t hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hle
    exact hle.trans (le_max_right 1 M)
  · push Not at ht
    rw [deriv_oscCutoff_eq_zero_of_abs_gt ht, abs_zero, mul_zero]
    exact zero_le_one.trans (le_max_left 1 M)

/-- Four-dimensional space-time Oseen dispersion denominator
$D_\lambda(z) = 2\pi i z_0 + 4\pi^2 (z_1^2 + z_2^2 + z_3^2) - 2\pi i \lambda z_1$. -/
def oscOseenDisp4D (lam : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  Complex.I * ((2 * Real.pi * z 0 : ℝ) : ℂ) +
    ((4 * Real.pi ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) : ℝ) : ℂ) -
    Complex.I * ((2 * Real.pi * lam * z 1 : ℝ) : ℂ)

/-- Definitional unfolding of `oscOseenDisp4D`. -/
lemma oscOseenDisp4D_def (lam : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    oscOseenDisp4D lam z =
      Complex.I * ((2 * Real.pi * z 0 : ℝ) : ℂ) +
        ((4 * Real.pi ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) : ℝ) : ℂ) -
        Complex.I * ((2 * Real.pi * lam * z 1 : ℝ) : ℂ) := by rfl

/-- Evaluation of `oscOseenDisp4D` along the space-time frequency embedding. -/
lemma oscOseenDisp4D_spaceTimeToEuclid4 (lam η : ℝ) (ξ : Euclid3) :
    oscOseenDisp4D lam (spaceTimeToEuclid4 η ξ) =
      Complex.I * ((2 * Real.pi * η : ℝ) : ℂ) + stationaryOseenDisp3D lam ξ := by
  rw [oscOseenDisp4D_def, stationaryOseenDisp3D_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [spaceTimeToEuclid4_zero, spaceTimeToEuclid4_one, spaceTimeToEuclid4_two,
    spaceTimeToEuclid4_three, Real.norm_eq_abs, sq_abs]
  ring

private def oscDispCoord (lam : ℝ) (k : Fin 4) (t : ℝ) : ℂ :=
  match k with
  | ⟨0, _⟩ => Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (t : ℂ)
  | ⟨1, _⟩ => ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 -
      Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ) * (t : ℂ)
  | ⟨2, _⟩ => ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2
  | ⟨3, _⟩ => ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2

private def oscDispCoordDeriv (lam : ℝ) (k : Fin 4) (t : ℝ) : ℂ :=
  match k with
  | ⟨0, _⟩ => Complex.I * ((2 * Real.pi : ℝ) : ℂ)
  | ⟨1, _⟩ => ((8 * Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) -
      Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)
  | ⟨2, _⟩ => ((8 * Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ)
  | ⟨3, _⟩ => ((8 * Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ)

private lemma sum_oscDispCoord (lam : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    (∑ k : Fin 4, oscDispCoord lam k (z k)) = oscOseenDisp4D lam z := by
  rw [oscOseenDisp4D_def, Fin.sum_univ_four]
  simp only [oscDispCoord]
  push_cast
  ring

private lemma contDiff_oscDispCoord (lam : ℝ) (k : Fin 4) :
    ContDiff ℝ ∞ (oscDispCoord lam k) := by
  fin_cases k
  · exact contDiff_const.mul Complex.ofRealCLM.contDiff
  · exact (contDiff_const.mul ((Complex.ofRealCLM.contDiff).pow 2)).sub
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
  · exact contDiff_const.mul ((Complex.ofRealCLM.contDiff).pow 2)
  · exact contDiff_const.mul ((Complex.ofRealCLM.contDiff).pow 2)

private lemma hasDerivAt_oscDispCoord (lam : ℝ) (k : Fin 4) (t : ℝ) :
    HasDerivAt (oscDispCoord lam k) (oscDispCoordDeriv lam k t) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2)
      (((8 * Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ)) t := by
    have h1 := (hasDerivAt_ofReal_sq t).const_mul ((4 * Real.pi ^ 2 : ℝ) : ℂ)
    convert h1 using 1; push_cast; ring
  fin_cases k
  · dsimp only
    have heq : oscDispCoord lam 0 =
        fun s : ℝ ↦ Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (s : ℂ) := rfl
    change HasDerivAt (oscDispCoord lam 0) (oscDispCoordDeriv lam 0 t) t
    rw [heq]
    simpa [oscDispCoordDeriv] using
      (hasDerivAt_ofReal_id t).const_mul (Complex.I * ((2 * Real.pi : ℝ) : ℂ))
  · dsimp only
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ) * (s : ℂ))
        (Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)) t := by
      simpa using (hasDerivAt_ofReal_id t).const_mul (Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ))
    exact hsq.fun_sub hlin
  · exact hsq
  · exact hsq

/-- Nonvanishing of `oscOseenDisp4D lam z` whenever $z_0 \ne 0$. -/
lemma oscOseenDisp4D_ne_zero_of_ne_zero (lam : ℝ) {z : EuclideanSpace ℝ (Fin 4)} (hz0 : z 0 ≠ 0) :
    oscOseenDisp4D lam z ≠ 0 := by
  intro h0
  have hre : (oscOseenDisp4D lam z).re = 0 := by rw [h0]; rfl
  have him : (oscOseenDisp4D lam z).im = 0 := by rw [h0]; rfl
  simp only [oscOseenDisp4D_def, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_add,
    sub_self] at hre
  simp only [oscOseenDisp4D_def, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, add_zero] at him
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq0 : z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 0 := by nlinarith [sq_pos_of_pos hpi]
  have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
  simp only [hz1, mul_zero, zero_add, sub_zero] at him
  exact hz0 (by nlinarith)

private lemma oscOseenDisp4D_bounds_on {lam : ℝ} (hlam : 0 < lam)
    {z : EuclideanSpace ℝ (Fin 4)} (hz0 : 1 / 8 < |z 0|) :
    let θ : ℝ := lam ^ 2 / (2 * Real.pi)
    4 * Real.pi ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) ≤ ‖oscOseenDisp4D lam z‖ ∧
      |2 * Real.pi * z 0| ≤ 32 * (1 + θ) * ‖oscOseenDisp4D lam z‖ ∧
      |2 * Real.pi * lam * z 1| ≤ 33 * (1 + θ) * ‖oscOseenDisp4D lam z‖ := by
  intro θ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ : 0 ≤ θ := by positivity
  have hre_eq : (oscOseenDisp4D lam z).re = 4 * Real.pi ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) := by
    simp only [oscOseenDisp4D_def, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him_eq : (oscOseenDisp4D lam z).im = 2 * Real.pi * z 0 - 2 * Real.pi * lam * z 1 := by
    simp only [oscOseenDisp4D_def, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre : 4 * Real.pi ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) ≤ ‖oscOseenDisp4D lam z‖ := by
    calc _ = (oscOseenDisp4D lam z).re := hre_eq.symm
      _ ≤ |(oscOseenDisp4D lam z).re| := le_abs_self _
      _ ≤ ‖oscOseenDisp4D lam z‖ := Complex.abs_re_le_norm _
  have him : |2 * Real.pi * z 0 - 2 * Real.pi * lam * z 1| ≤ ‖oscOseenDisp4D lam z‖ := by
    calc _ = |(oscOseenDisp4D lam z).im| := by rw [him_eq]
      _ ≤ ‖oscOseenDisp4D lam z‖ := Complex.abs_im_le_norm _
  have hz0_le : |2 * Real.pi * z 0| ≤ 32 * (1 + θ) * ‖oscOseenDisp4D lam z‖ := by
    by_cases hcase : |2 * Real.pi * z 0| ≤ 2 * ‖oscOseenDisp4D lam z‖
    · nlinarith [norm_nonneg (oscOseenDisp4D lam z)]
    · push Not at hcase
      have htri : |2 * Real.pi * z 0| - |2 * Real.pi * lam * z 1| ≤
          |2 * Real.pi * z 0 - 2 * Real.pi * lam * z 1| := abs_sub_abs_le_abs_sub _ _
      have hz1_ge : |2 * Real.pi * z 0| / 2 ≤ |2 * Real.pi * lam * z 1| := by linarith
      have hneg_le : -|2 * Real.pi * lam * z 1| ≤ |2 * Real.pi * z 0| / 2 := by
        linarith [abs_nonneg (2 * Real.pi * z 0), abs_nonneg (2 * Real.pi * lam * z 1)]
      have hsq1 : (|2 * Real.pi * z 0| / 2) ^ 2 ≤ |2 * Real.pi * lam * z 1| ^ 2 :=
        sq_le_sq' hneg_le hz1_ge
      have hsq_id : |2 * Real.pi * lam * z 1| ^ 2 = lam ^ 2 * (4 * Real.pi ^ 2 * z 1 ^ 2) := by
        rw [sq_abs]; ring
      have hre1 : 4 * Real.pi ^ 2 * z 1 ^ 2 ≤ ‖oscOseenDisp4D lam z‖ := by
        nlinarith [sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg Real.pi]
      have hlam_D : (|2 * Real.pi * z 0| / 2) ^ 2 ≤ lam ^ 2 * ‖oscOseenDisp4D lam z‖ := by
        rw [hsq_id] at hsq1
        exact hsq1.trans (mul_le_mul_of_nonneg_left hre1 (sq_nonneg lam))
      have h2pi_z0 : |2 * Real.pi * z 0| = 2 * Real.pi * |z 0| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have hsq_lhs : (Real.pi / 16) * |2 * Real.pi * z 0| ≤ (|2 * Real.pi * z 0| / 2) ^ 2 := by
        rw [h2pi_z0]
        have : (2 * Real.pi * |z 0| / 2) ^ 2 = Real.pi ^ 2 * |z 0| ^ 2 := by ring
        rw [this]
        nlinarith [sq_nonneg Real.pi, abs_nonneg (z 0)]
      have h32 : 32 * θ = 16 * lam ^ 2 / Real.pi := by
        dsimp only [θ]; field_simp [hpi.ne']; ring
      have hbound_θ : |2 * Real.pi * z 0| ≤ 32 * θ * ‖oscOseenDisp4D lam z‖ := by
        rw [h32]
        have hcomb : (Real.pi / 16) * |2 * Real.pi * z 0| ≤ lam ^ 2 * ‖oscOseenDisp4D lam z‖ :=
          hsq_lhs.trans hlam_D
        have : |2 * Real.pi * z 0| ≤ (16 * lam ^ 2 / Real.pi) * ‖oscOseenDisp4D lam z‖ := by
          rw [show (16 * lam ^ 2 / Real.pi) * ‖oscOseenDisp4D lam z‖ =
            (16 * (lam ^ 2 * ‖oscOseenDisp4D lam z‖)) / Real.pi by ring, le_div_iff₀ hpi]
          linarith
        exact this
      nlinarith [norm_nonneg (oscOseenDisp4D lam z)]
  have hz1_le : |2 * Real.pi * lam * z 1| ≤ 33 * (1 + θ) * ‖oscOseenDisp4D lam z‖ := by
    have htri : |2 * Real.pi * lam * z 1| ≤
        |2 * Real.pi * z 0| + |2 * Real.pi * z 0 - 2 * Real.pi * lam * z 1| := by
      calc |2 * Real.pi * lam * z 1|
          = |2 * Real.pi * z 0 - (2 * Real.pi * z 0 - 2 * Real.pi * lam * z 1)| :=
              congrArg abs (by ring)
        _ ≤ |2 * Real.pi * z 0| + |2 * Real.pi * z 0 - 2 * Real.pi * lam * z 1| :=
            abs_sub _ _
    nlinarith [norm_nonneg (oscOseenDisp4D lam z)]
  exact ⟨hre, hz0_le, hz1_le⟩

private def oscDispWeight (θ : ℝ) (k : Fin 4) : ℝ :=
  match k with
  | ⟨0, _⟩ => 32 * (1 + θ)
  | ⟨1, _⟩ => 35 * (1 + θ)
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 2

private lemma oscDispCoordDeriv_weighted_le {lam : ℝ} (hlam : 0 < lam)
    {z : EuclideanSpace ℝ (Fin 4)} (hz0 : 1 / 8 < |z 0|) (k : Fin 4) :
    |z k| * ‖oscDispCoordDeriv lam k (z k)‖ ≤
      oscDispWeight (lam ^ 2 / (2 * Real.pi)) k * ‖oscOseenDisp4D lam z‖ := by
  set θ : ℝ := lam ^ 2 / (2 * Real.pi)
  have hθ : 0 ≤ θ := by positivity
  obtain ⟨hre, hz0_le, hz1_le⟩ := oscOseenDisp4D_bounds_on hlam hz0
  fin_cases k
  · simp only [oscDispCoordDeriv, oscDispWeight, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have : |z 0| * (|2| * |Real.pi|) = |2 * Real.pi * z 0| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      ring
    change |z 0| * (|2| * |Real.pi|) ≤ 32 * (1 + θ) * ‖oscOseenDisp4D lam z‖
    rw [this]; exact hz0_le
  · simp only [oscDispCoordDeriv, oscDispWeight]
    have htri : ‖((8 * Real.pi ^ 2 : ℝ) : ℂ) * (z 1 : ℂ) -
        Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)‖ ≤
        8 * Real.pi ^ 2 * |z 1| + 2 * Real.pi * lam := by
      calc _ ≤ ‖((8 * Real.pi ^ 2 : ℝ) : ℂ) * (z 1 : ℂ)‖ +
              ‖Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = 8 * Real.pi ^ 2 * |z 1| + 2 * Real.pi * lam := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * Real.pi ^ 2),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * lam)]
    have hz1_le' : 2 * Real.pi * lam * |z 1| ≤ 33 * (1 + θ) * ‖oscOseenDisp4D lam z‖ := by
      rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * lam)] at hz1_le
    have h1 : |z 1| * (8 * Real.pi ^ 2 * |z 1| + 2 * Real.pi * lam) =
        8 * Real.pi ^ 2 * z 1 ^ 2 + 2 * Real.pi * lam * |z 1| := by
      have : |z 1| * |z 1| = z 1 ^ 2 := by rw [← sq, sq_abs]
      nlinarith
    have hre1 : 4 * Real.pi ^ 2 * z 1 ^ 2 ≤ ‖oscOseenDisp4D lam z‖ := by
      nlinarith [sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg Real.pi]
    calc |z 1| * ‖((8 * Real.pi ^ 2 : ℝ) : ℂ) * (z 1 : ℂ) -
            Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)‖
        ≤ |z 1| * (8 * Real.pi ^ 2 * |z 1| + 2 * Real.pi * lam) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = 8 * Real.pi ^ 2 * z 1 ^ 2 + 2 * Real.pi * lam * |z 1| := h1
      _ ≤ 2 * ‖oscOseenDisp4D lam z‖ + 33 * (1 + θ) * ‖oscOseenDisp4D lam z‖ := by linarith
      _ ≤ 35 * (1 + θ) * ‖oscOseenDisp4D lam z‖ := by
          nlinarith [norm_nonneg (oscOseenDisp4D lam z)]
  · simp only [oscDispCoordDeriv, oscDispWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    change |z 2| * (|8| * |Real.pi ^ 2| * |z 2|) ≤ 2 * ‖oscOseenDisp4D lam z‖
    rw [abs_of_pos (by positivity : (0 : ℝ) < 8), abs_of_nonneg (sq_nonneg Real.pi)]
    have hsq : |z 2| * |z 2| = z 2 ^ 2 := by rw [← sq, sq_abs]
    nlinarith [sq_nonneg (z 1), sq_nonneg (z 3), sq_nonneg Real.pi]
  · simp only [oscDispCoordDeriv, oscDispWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    change |z 3| * (|8| * |Real.pi ^ 2| * |z 3|) ≤ 2 * ‖oscOseenDisp4D lam z‖
    rw [abs_of_pos (by positivity : (0 : ℝ) < 8), abs_of_nonneg (sq_nonneg Real.pi)]
    have hsq : |z 3| * |z 3| = z 3 ^ 2 := by rw [← sq, sq_abs]
    nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg Real.pi]

private lemma oscSeparable_properties {lam : ℝ} (hlam : 0 < lam)
    {h h' : Fin 4 → ℝ → ℂ} (hh : ∀ k, ContDiff ℝ ∞ (h k))
    (hh' : ∀ k t, HasDerivAt (h k) (h' k t) t)
    (hzero : ∀ t : ℝ, |t| < 1 / 4 → h 0 t = 0)
    {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hN : ∀ T : Finset (Fin 4), ∀ z : EuclideanSpace ℝ (Fin 4), 1 / 8 < |z 0| →
      (∏ k : Fin 4, if k ∈ T then |z k| * ‖h' k (z k)‖ else ‖h k (z k)‖) ≤
        A₀ * (1 + lam ^ 2 / (2 * Real.pi)) * ‖oscOseenDisp4D lam z‖) :
    let m : EuclideanSpace ℝ (Fin 4) → ℂ :=
      fun z ↦ (∏ k : Fin 4, h k (z k)) * (oscOseenDisp4D lam z)⁻¹
    let B : ℝ := (1720320 * A₀) * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))
    Continuous m ∧ (∀ z : EuclideanSpace ℝ (Fin 4), ‖m z‖ ≤ B) ∧
      SatisfiesLizorkinSymbolBound 4 0 B m := by
  intro m B
  set θ : ℝ := lam ^ 2 / (2 * Real.pi)
  have hθ : 0 ≤ θ := by positivity
  let Uzero : Set (EuclideanSpace ℝ (Fin 4)) := {z | |z 0| < 1 / 4}
  let Upos : Set (EuclideanSpace ℝ (Fin 4)) := {z | 1 / 8 < |z 0|}
  have hUzero_open : IsOpen Uzero :=
    isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const
  have hUpos_open : IsOpen Upos :=
    isOpen_lt continuous_const (continuous_abs.comp (PiLp.continuous_apply 2 _ 0))
  have hm_zero_on : EqOn m 0 Uzero := by
    intro z hz
    dsimp only [m, Pi.zero_apply]
    have h0 : h 0 (z 0) = 0 := hzero (z 0) hz
    have hp0 : (∏ k : Fin 4, h k (z k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) h0
    rw [hp0, zero_mul]
  have hD_ne_pos : ∀ z ∈ Upos, (∑ k : Fin 4, oscDispCoord lam k (z k)) ≠ 0 := by
    intro z hz
    rw [sum_oscDispCoord]
    refine oscOseenDisp4D_ne_zero_of_ne_zero lam fun h0 ↦ ?_
    have : (1 / 8 : ℝ) < |z 0| := hz
    rw [h0, abs_zero] at this
    linarith
  have hm_eq : m = fun z ↦ (∏ k : Fin 4, h k (z k)) * (∑ k : Fin 4, oscDispCoord lam k (z k))⁻¹ :=
    funext fun z ↦ by dsimp only [m]; rw [sum_oscDispCoord]
  have hcd_pos : ContDiffOn ℝ ∞ m Upos := by
    rw [hm_eq]
    refine (contDiff_prod fun k _ ↦
      (hh k).comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffOn.mul ?_
    exact (ContDiff.sum fun k _ ↦
      (contDiff_oscDispCoord lam k).comp
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffOn.inv hD_ne_pos
  have hcd_zero : ContDiffOn ℝ ∞ m Uzero :=
    (contDiffOn_const (c := (0 : ℂ))).congr hm_zero_on
  have hcd_all : ContDiff ℝ ∞ m := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : |z 0| < 1 / 4
    · exact hcd_zero.contDiffAt (hUzero_open.mem_nhds hz)
    · have hgt : 1 / 8 < |z 0| := by linarith
      exact hcd_pos.contDiffAt (hUpos_open.mem_nhds hgt)
  have hB_nonneg : 0 ≤ B := mul_nonneg (by positivity) (oseenThetaPoly_pos hθ).le
  have hBprod : (∏ k : Fin 4, oscDispWeight θ k) = 4480 * (1 + θ) ^ 2 := by
    rw [Fin.prod_univ_four]
    dsimp only [oscDispWeight]
    ring
  have hbin : ∀ S : Finset (Fin 4), ∀ z : EuclideanSpace ℝ (Fin 4),
      (∏ k : Fin 4, |z k| ^ ((0 : ℝ) + (binIdx S k : ℝ))) *
        ‖complexMultiIndexPartialDeriv (binIdx S) m z‖ ≤ B := by
    intro S z
    by_cases hz : |z 0| < 1 / 4
    · have heq := complexMultiIndexPartialDeriv_binIdx_congr_on hUzero_open S hm_zero_on hz
      have h0 : complexMultiIndexPartialDeriv (binIdx S) (0 : EuclideanSpace ℝ (Fin 4) → ℂ) z = 0 :=
        by
          by_cases hS : binIdx S = 0
          · rw [hS, complexMultiIndexPartialDeriv_zero]; rfl
          · exact complexMultiIndexPartialDeriv_const_of_ne_zero hS 0 z
      rw [heq, h0, norm_zero, mul_zero]
      exact hB_nonneg
    · have hgt : 1 / 8 < |z 0| := by linarith
      rw [hm_eq]
      have hbound := norm_prod_abs_complexMultiIndexPartialDeriv_binIdx_separable_le
        hUpos_open hh hh' (fun k ↦ contDiff_oscDispCoord lam k)
        (fun k t ↦ hasDerivAt_oscDispCoord lam k t) hD_ne_pos
        (A := A₀ * (1 + θ)) (by positivity) (B := oscDispWeight θ)
        (fun k ↦ by fin_cases k <;> dsimp only [oscDispWeight] <;> nlinarith)
        (fun T y hy ↦ by rw [sum_oscDispCoord]; exact hN T y hy)
        (fun k y hy ↦ by rw [sum_oscDispCoord]; exact oscDispCoordDeriv_weighted_le hlam hy k)
        S hgt
      rw [hBprod] at hbound
      refine hbound.trans (le_of_eq ?_)
      dsimp only [B]
      rw [oseenThetaPoly_def]
      norm_num [Nat.factorial]
      ring
  have hbdd : ∀ z : EuclideanSpace ℝ (Fin 4), ‖m z‖ ≤ B := fun z ↦ by
    have h0 := hbin ∅ z
    simpa [binIdx_empty, complexMultiIndexPartialDeriv_zero] using h0
  refine ⟨hcd_all.continuous, hbdd, ?_⟩
  exact satisfiesLizorkinSymbolBound_zero_of_binIdx hB_nonneg
    hcd_all.continuous.aestronglyMeasurable hcd_all.contDiffOn
    (Eventually.of_forall hbdd) (fun S z _ ↦ hbin S z)

/-- Four-dimensional oscillatory Oseen time-derivative symbol
$\chi(z_0) \cdot 2\pi i z_0 / D_\lambda(z)$. -/
def oscOseenTimeSymbol (lam : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ((oscCutoff (z 0) : ℂ) * (Complex.I * ((2 * Real.pi * z 0 : ℝ) : ℂ))) * (oscOseenDisp4D lam z)⁻¹

/-- Definitional unfolding of `oscOseenTimeSymbol`. -/
lemma oscOseenTimeSymbol_def (lam : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    oscOseenTimeSymbol lam z =
      ((oscCutoff (z 0) : ℂ) * (Complex.I * ((2 * Real.pi * z 0 : ℝ) : ℂ))) *
        (oscOseenDisp4D lam z)⁻¹ := by rfl

/-- Four-dimensional oscillatory Oseen Hessian symbol
$\chi(z_0) \cdot (-4\pi^2 z_{a+1} z_{b+1}) / D_\lambda(z)$. -/
def oscOseenHessSymbol (lam : ℝ) (a b : Fin 3) (z : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ((oscCutoff (z 0) : ℂ) * ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) *
    ((z a.succ : ℂ) * (z b.succ : ℂ))) * (oscOseenDisp4D lam z)⁻¹

/-- Definitional unfolding of `oscOseenHessSymbol`. -/
lemma oscOseenHessSymbol_def (lam : ℝ) (a b : Fin 3) (z : EuclideanSpace ℝ (Fin 4)) :
    oscOseenHessSymbol lam a b z =
      ((oscCutoff (z 0) : ℂ) * ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) *
        ((z a.succ : ℂ) * (z b.succ : ℂ))) * (oscOseenDisp4D lam z)⁻¹ := by rfl

/-- Four-dimensional oscillatory Oseen drift symbol
$\chi(z_0) \cdot (2\pi i \lambda z_1) / D_\lambda(z)$. -/
def oscOseenDriftSymbol (lam : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ((oscCutoff (z 0) : ℂ) * (Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ) * (z 1 : ℂ))) *
    (oscOseenDisp4D lam z)⁻¹

/-- Definitional unfolding of `oscOseenDriftSymbol`. -/
lemma oscOseenDriftSymbol_def (lam : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    oscOseenDriftSymbol lam z =
      ((oscCutoff (z 0) : ℂ) * (Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ) * (z 1 : ℂ))) *
        (oscOseenDisp4D lam z)⁻¹ := by rfl

/-- Simultaneous smoothness, uniform bound, and Marcinkiewicz symbol bound with constant
$B_0 \cdot P(\lambda^2 / (2\pi))$ for all three four-dimensional oscillatory Oseen symbols. -/
theorem exists_oscOseenSymbols_bound :
    ∃ B₀ : ℝ, 0 < B₀ ∧
      ∀ lam : ℝ, 0 < lam →
        let B : ℝ := B₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))
        (Continuous (oscOseenTimeSymbol lam) ∧
          (∀ z, ‖oscOseenTimeSymbol lam z‖ ≤ B) ∧
          SatisfiesLizorkinSymbolBound 4 0 B (oscOseenTimeSymbol lam)) ∧
        (∀ a b : Fin 3, Continuous (oscOseenHessSymbol lam a b) ∧
          (∀ z, ‖oscOseenHessSymbol lam a b z‖ ≤ B) ∧
          SatisfiesLizorkinSymbolBound 4 0 B (oscOseenHessSymbol lam a b)) ∧
        (Continuous (oscOseenDriftSymbol lam) ∧
          (∀ z, ‖oscOseenDriftSymbol lam z‖ ≤ B) ∧
          SatisfiesLizorkinSymbolBound 4 0 B (oscOseenDriftSymbol lam)) := by
  obtain ⟨Cχ, hCχ1, hCχ⟩ := exists_oscCutoff_weighted_deriv_bound
  refine ⟨1720320 * (64 * Cχ), by positivity, fun lam hlam ↦ ?_⟩
  intro B
  set θ : ℝ := lam ^ 2 / (2 * Real.pi)
  have hθ : 0 ≤ θ := by positivity
  have hχ_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ (oscCutoff t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_oscCutoff
  have hχ_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (oscCutoff s : ℂ))
      ((deriv oscCutoff t : ℝ) : ℂ) t := fun t ↦
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (contDiff_oscCutoff.differentiable (by simp) t).hasDerivAt
  have hCχ0 : 0 ≤ Cχ := zero_le_one.trans hCχ1
  refine ⟨?_, fun a b ↦ ?_, ?_⟩
  · -- Time symbol
    let h : Fin 4 → ℝ → ℂ := fun k t ↦
      if k = 0 then (oscCutoff t : ℂ) * (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (t : ℂ)) else 1
    let h' : Fin 4 → ℝ → ℂ := fun k t ↦
      if k = 0 then ((deriv oscCutoff t : ℝ) : ℂ) *
          (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (t : ℂ)) +
          (oscCutoff t : ℂ) * (Complex.I * ((2 * Real.pi : ℝ) : ℂ))
      else 0
    have hm_eq : oscOseenTimeSymbol lam =
        fun z ↦ (∏ k : Fin 4, h k (z k)) * (oscOseenDisp4D lam z)⁻¹ := by
      ext z
      rw [oscOseenTimeSymbol_def, Fin.prod_univ_four]
      simp only [h, ↓reduceIte, Fin.one_eq_zero_iff, Fin.reduceEq, mul_one]
      push_cast; ring
    rw [hm_eq]
    refine oscSeparable_properties hlam (h' := h')
      (fun k ↦ by
        by_cases hk0 : k = 0
        · have heq : h k = fun t : ℝ ↦
              (oscCutoff t : ℂ) * (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (t : ℂ)) :=
            funext fun t ↦ by simp [h, hk0]
          rw [heq]; exact hχ_cd.mul (contDiff_const.mul Complex.ofRealCLM.contDiff)
        · have heq : h k = fun _ : ℝ ↦ (1 : ℂ) := funext fun t ↦ by simp [h, hk0]
          rw [heq]; exact contDiff_const)
      (fun k t ↦ by
        by_cases hk0 : k = 0
        · have heq : h k = (fun s : ℝ ↦ (oscCutoff s : ℂ)) *
              (fun s : ℝ ↦ Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (s : ℂ)) :=
            funext fun s ↦ by simp [h, hk0]
          have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (s : ℂ))
              (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) t := by
            simpa using (hasDerivAt_ofReal_id t).const_mul (Complex.I * ((2 * Real.pi : ℝ) : ℂ))
          rw [heq]; simpa [h', hk0] using (hχ_deriv t).mul hlin
        · have heq : h k = fun _ : ℝ ↦ (1 : ℂ) := funext fun s ↦ by simp [h, hk0]
          rw [heq]; simpa [h', hk0] using hasDerivAt_const t (1 : ℂ))
      (fun t ht ↦ by simp [h, oscCutoff_eq_zero_of_abs_le ht.le])
      (A₀ := 64 * Cχ) (by positivity)
      (fun T z hz ↦ ?_)
    have h123 : ∀ k : Fin 4, k ≠ 0 →
        (if k ∈ T then |z k| * ‖h' k (z k)‖ else ‖h k (z k)‖) ≤ 1 := fun k hk ↦ by
      by_cases hkT : k ∈ T <;> simp [h, h', hk, hkT]
    have h0_le : (if (0 : Fin 4) ∈ T then |z 0| * ‖h' 0 (z 0)‖ else ‖h 0 (z 0)‖) ≤
        2 * Cχ * |2 * Real.pi * z 0| := by
      have h2pi_z0 : |2 * Real.pi * z 0| = 2 * Real.pi * |z 0| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      by_cases h0T : (0 : Fin 4) ∈ T
      · simp only [h0T, ↓reduceIte, h']
        have htri : ‖((deriv oscCutoff (z 0) : ℝ) : ℂ) *
            (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (z 0 : ℂ)) +
            (oscCutoff (z 0) : ℂ) * (Complex.I * ((2 * Real.pi : ℝ) : ℂ))‖ ≤
            |deriv oscCutoff (z 0)| * (2 * Real.pi * |z 0|) +
            |oscCutoff (z 0)| * (2 * Real.pi) := by
          calc _ ≤ ‖((deriv oscCutoff (z 0) : ℝ) : ℂ) *
                  (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (z 0 : ℂ))‖ +
                  ‖(oscCutoff (z 0) : ℂ) * (Complex.I * ((2 * Real.pi : ℝ) : ℂ))‖ :=
                norm_add_le _ _
            _ = _ := by
                simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
        have hosc : |oscCutoff (z 0)| ≤ Cχ := by
          rw [abs_of_nonneg (oscCutoff_mem_Icc _).1]
          exact (oscCutoff_mem_Icc _).2.trans hCχ1
        calc |z 0| * ‖_‖
            ≤ |z 0| * (|deriv oscCutoff (z 0)| * (2 * Real.pi * |z 0|) +
                |oscCutoff (z 0)| * (2 * Real.pi)) :=
              mul_le_mul_of_nonneg_left htri (abs_nonneg _)
          _ = (|z 0| * |deriv oscCutoff (z 0)|) * (2 * Real.pi * |z 0|) +
                |oscCutoff (z 0)| * (2 * Real.pi * |z 0|) := by ring
          _ ≤ Cχ * (2 * Real.pi * |z 0|) + Cχ * (2 * Real.pi * |z 0|) := by
              have hpos : 0 ≤ 2 * Real.pi * |z 0| := by positivity
              nlinarith [hCχ (z 0)]
          _ = 2 * Cχ * |2 * Real.pi * z 0| := by rw [h2pi_z0]; ring
      · simp only [h0T, ↓reduceIte, h]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (oscCutoff_mem_Icc _).1,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), h2pi_z0]
        have hle1 : oscCutoff (z 0) ≤ 2 * Cχ := by linarith [(oscCutoff_mem_Icc (z 0)).2]
        exact mul_le_mul_of_nonneg_right hle1 (by positivity)
    have hz0_bd := (oscOseenDisp4D_bounds_on hlam hz).2.1
    rw [Fin.prod_univ_four]
    have hp1 : 0 ≤ if (1 : Fin 4) ∈ T then |z 1| * ‖h' 1 (z 1)‖ else ‖h 1 (z 1)‖ := by
      split_ifs <;> positivity
    have hp2 : 0 ≤ if (2 : Fin 4) ∈ T then |z 2| * ‖h' 2 (z 2)‖ else ‖h 2 (z 2)‖ := by
      split_ifs <;> positivity
    have hp3 : 0 ≤ if (3 : Fin 4) ∈ T then |z 3| * ‖h' 3 (z 3)‖ else ‖h 3 (z 3)‖ := by
      split_ifs <;> positivity
    have hrest : (if (1 : Fin 4) ∈ T then |z 1| * ‖h' 1 (z 1)‖ else ‖h 1 (z 1)‖) *
        ((if (2 : Fin 4) ∈ T then |z 2| * ‖h' 2 (z 2)‖ else ‖h 2 (z 2)‖) *
          (if (3 : Fin 4) ∈ T then |z 3| * ‖h' 3 (z 3)‖ else ‖h 3 (z 3)‖)) ≤ 1 := by
      have hb1 := h123 1 (by decide)
      have hb2 := h123 2 (by decide)
      have hb3 := h123 3 (by decide)
      have h23 : (if (2 : Fin 4) ∈ T then |z 2| * ‖h' 2 (z 2)‖ else ‖h 2 (z 2)‖) *
          (if (3 : Fin 4) ∈ T then |z 3| * ‖h' 3 (z 3)‖ else ‖h 3 (z 3)‖) ≤ 1 := by nlinarith
      nlinarith
    have hp0 : 0 ≤ if (0 : Fin 4) ∈ T then |z 0| * ‖h' 0 (z 0)‖ else ‖h 0 (z 0)‖ := by
      split_ifs <;> positivity
    calc _ = (if (0 : Fin 4) ∈ T then |z 0| * ‖h' 0 (z 0)‖ else ‖h 0 (z 0)‖) *
              ((if (1 : Fin 4) ∈ T then |z 1| * ‖h' 1 (z 1)‖ else ‖h 1 (z 1)‖) *
                ((if (2 : Fin 4) ∈ T then |z 2| * ‖h' 2 (z 2)‖ else ‖h 2 (z 2)‖) *
                  (if (3 : Fin 4) ∈ T then |z 3| * ‖h' 3 (z 3)‖ else ‖h 3 (z 3)‖))) := by ring
      _ ≤ (if (0 : Fin 4) ∈ T then |z 0| * ‖h' 0 (z 0)‖ else ‖h 0 (z 0)‖) * 1 :=
            mul_le_mul_of_nonneg_left hrest hp0
      _ = if (0 : Fin 4) ∈ T then |z 0| * ‖h' 0 (z 0)‖ else ‖h 0 (z 0)‖ := mul_one _
      _ ≤ 2 * Cχ * |2 * Real.pi * z 0| := h0_le
      _ ≤ 2 * Cχ * (32 * (1 + θ) * ‖oscOseenDisp4D lam z‖) :=
          mul_le_mul_of_nonneg_left hz0_bd (by positivity)
      _ = 64 * Cχ * (1 + θ) * ‖oscOseenDisp4D lam z‖ := by ring
  · -- Hessian symbols
    let c : ℂ := ((-(4 * Real.pi ^ 2) : ℝ) : ℂ)
    let h : Fin 4 → ℝ → ℂ := fun k t ↦
      if k = 0 then (oscCutoff t : ℂ) * c else coordPairFactor a.succ b.succ k t
    let h' : Fin 4 → ℝ → ℂ := fun k t ↦
      if k = 0 then ((deriv oscCutoff t : ℝ) : ℂ) * c else coordPairFactorDeriv a.succ b.succ k t
    have hm_eq : oscOseenHessSymbol lam a b =
        fun z ↦ (∏ k : Fin 4, h k (z k)) * (oscOseenDisp4D lam z)⁻¹ := by
      ext z
      rw [oscOseenHessSymbol_def]
      have h0ne_a : (0 : Fin 4) ≠ a.succ := (Fin.succ_ne_zero a).symm
      have h0ne_b : (0 : Fin 4) ≠ b.succ := (Fin.succ_ne_zero b).symm
      have hcp0 : coordPairFactor a.succ b.succ 0 (z 0) = 1 := by
        simp [coordPairFactor, h0ne_a, h0ne_b]
      have hprod : (∏ k : Fin 4, h k (z k)) =
          ((oscCutoff (z 0) : ℂ) * c) * ((z a.succ : ℂ) * (z b.succ : ℂ)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4))]
        have heq_er : (∏ k ∈ Finset.univ.erase (0 : Fin 4), h k (z k)) =
            ∏ k ∈ Finset.univ.erase (0 : Fin 4), coordPairFactor a.succ b.succ k (z k) :=
          Finset.prod_congr rfl fun k hk ↦ by simp [h, Finset.ne_of_mem_erase hk]
        have hfull_cp : (∏ k ∈ Finset.univ.erase (0 : Fin 4),
            coordPairFactor a.succ b.succ k (z k)) = (z a.succ : ℂ) * (z b.succ : ℂ) := by
          have := Finset.mul_prod_erase Finset.univ
            (fun k : Fin 4 ↦ coordPairFactor a.succ b.succ k (z k)) (Finset.mem_univ (0 : Fin 4))
          rw [hcp0, one_mul, prod_coordPairFactor] at this
          exact this
        rw [heq_er, hfull_cp]
        simp [h]
      rw [hprod]
    rw [hm_eq]
    refine oscSeparable_properties hlam (h' := h')
      (fun k ↦ by
        by_cases hk0 : k = 0
        · have heq : h k = fun t : ℝ ↦ (oscCutoff t : ℂ) * c := funext fun t ↦ by simp [h, hk0]
          rw [heq]; exact hχ_cd.mul contDiff_const
        · have heq : h k = coordPairFactor a.succ b.succ k := funext fun t ↦ by simp [h, hk0]
          rw [heq]; exact contDiff_coordPairFactor a.succ b.succ k)
      (fun k t ↦ by
        by_cases hk0 : k = 0
        · have heq : h k = fun s : ℝ ↦ (oscCutoff s : ℂ) * c := funext fun s ↦ by simp [h, hk0]
          rw [heq]; simpa [h', hk0] using (hχ_deriv t).mul_const c
        · have heq : h k = coordPairFactor a.succ b.succ k := funext fun s ↦ by simp [h, hk0]
          rw [heq]; simpa [h', hk0] using hasDerivAt_coordPairFactor a.succ b.succ k t)
      (fun t ht ↦ by simp [h, oscCutoff_eq_zero_of_abs_le ht.le])
      (A₀ := 64 * Cχ) (by positivity)
      (fun T z hz ↦ ?_)
    have h0ne_a : (0 : Fin 4) ≠ a.succ := (Fin.succ_ne_zero a).symm
    have h0ne_b : (0 : Fin 4) ≠ b.succ := (Fin.succ_ne_zero b).symm
    have hcp0 : coordPairFactor a.succ b.succ 0 (z 0) = 1 := by
      simp [coordPairFactor, h0ne_a, h0ne_b]
    have h0_le : (if (0 : Fin 4) ∈ T then |z 0| * ‖h' 0 (z 0)‖ else ‖h 0 (z 0)‖) ≤
        Cχ * (4 * Real.pi ^ 2) := by
      have hnc : ‖c‖ = 4 * Real.pi ^ 2 := by
        dsimp only [c]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2)]
      by_cases h0T : (0 : Fin 4) ∈ T
      · simp only [h0T, ↓reduceIte, h']
        rw [norm_mul, hnc, ← mul_assoc, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hCχ (z 0)) (by positivity)
      · simp only [h0T, ↓reduceIte, h]
        rw [norm_mul, hnc, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (oscCutoff_mem_Icc _).1]
        exact mul_le_mul_of_nonneg_right ((oscCutoff_mem_Icc _).2.trans hCχ1) (by positivity)
    have hrest_le : (∏ k ∈ Finset.univ.erase (0 : Fin 4),
          if k ∈ T then |z k| * ‖h' k (z k)‖ else ‖h k (z k)‖) ≤
        2 * (|z a.succ| * |z b.succ|) := by
      have heq_er : (∏ k ∈ Finset.univ.erase (0 : Fin 4),
            if k ∈ T then |z k| * ‖h' k (z k)‖ else ‖h k (z k)‖) =
          ∏ k ∈ Finset.univ.erase (0 : Fin 4),
            if k ∈ T.erase 0 then |z k| * ‖coordPairFactorDeriv a.succ b.succ k (z k)‖
            else ‖coordPairFactor a.succ b.succ k (z k)‖ :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hne : k ≠ 0 := Finset.ne_of_mem_erase hk
          simp [h, h', hne, Finset.mem_erase]
      rw [heq_er]
      have hfull := prod_weighted_coordPairFactor_le a.succ b.succ (T.erase 0) z
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4)),
        hcp0, norm_one] at hfull
      simp only [Finset.notMem_erase, ↓reduceIte, one_mul] at hfull
      exact hfull
    have hsq_ab : |z a.succ| * |z b.succ| ≤ z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
      have ha : z a.succ ^ 2 ≤ z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
        fin_cases a <;> simp <;> nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
      have hb : z b.succ ^ 2 ≤ z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
        fin_cases b <;> simp <;> nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
      have hab : 2 * (|z a.succ| * |z b.succ|) ≤ z a.succ ^ 2 + z b.succ ^ 2 := by
        have := sq_nonneg (|z a.succ| - |z b.succ|)
        rw [sub_sq, sq_abs, sq_abs] at this
        linarith
      linarith
    have hre := (oscOseenDisp4D_bounds_on hlam hz).1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4))]
    have hrest0 : 0 ≤ ∏ k ∈ Finset.univ.erase (0 : Fin 4),
        if k ∈ T then |z k| * ‖h' k (z k)‖ else ‖h k (z k)‖ :=
      Finset.prod_nonneg fun k _ ↦ by split_ifs <;> positivity
    have hD0 : 0 ≤ ‖oscOseenDisp4D lam z‖ := norm_nonneg _
    calc _ ≤ (Cχ * (4 * Real.pi ^ 2)) * (2 * (|z a.succ| * |z b.succ|)) :=
            mul_le_mul h0_le hrest_le hrest0 (by positivity)
      _ = 2 * Cχ * (4 * Real.pi ^ 2 * (|z a.succ| * |z b.succ|)) := by ring
      _ ≤ 2 * Cχ * (4 * Real.pi ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)) := by
            have : 4 * Real.pi ^ 2 * (|z a.succ| * |z b.succ|) ≤
                4 * Real.pi ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_ab (by positivity)
            nlinarith
      _ ≤ 2 * Cχ * ‖oscOseenDisp4D lam z‖ := mul_le_mul_of_nonneg_left hre (by positivity)
      _ ≤ 64 * Cχ * (1 + θ) * ‖oscOseenDisp4D lam z‖ := by
            nlinarith [mul_nonneg hCχ0 hD0, mul_nonneg (mul_nonneg hCχ0 hθ) hD0]
  · -- Drift symbol
    let c : ℂ := Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)
    let h : Fin 4 → ℝ → ℂ := fun k t ↦
      match k with
      | ⟨0, _⟩ => (oscCutoff t : ℂ)
      | ⟨1, _⟩ => c * (t : ℂ)
      | ⟨2, _⟩ => 1
      | ⟨3, _⟩ => 1
    let h' : Fin 4 → ℝ → ℂ := fun k t ↦
      match k with
      | ⟨0, _⟩ => ((deriv oscCutoff t : ℝ) : ℂ)
      | ⟨1, _⟩ => c
      | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => 0
    have hm_eq : oscOseenDriftSymbol lam =
        fun z ↦ (∏ k : Fin 4, h k (z k)) * (oscOseenDisp4D lam z)⁻¹ := by
      ext z
      rw [oscOseenDriftSymbol_def, Fin.prod_univ_four]
      simp [h, c]
    rw [hm_eq]
    refine oscSeparable_properties hlam (h' := h')
      (fun k ↦ by
        fin_cases k
        · exact hχ_cd
        · exact contDiff_const.mul Complex.ofRealCLM.contDiff
        · exact contDiff_const
        · exact contDiff_const)
      (fun k t ↦ by
        fin_cases k
        · exact hχ_deriv t
        · simpa [h, h'] using (hasDerivAt_ofReal_id t).const_mul c
        · exact hasDerivAt_const t (1 : ℂ)
        · exact hasDerivAt_const t (1 : ℂ))
      (fun t ht ↦ by simp [h, oscCutoff_eq_zero_of_abs_le ht.le])
      (A₀ := 64 * Cχ) (by positivity)
      (fun T z hz ↦ ?_)
    rw [Fin.prod_univ_four]
    have h0_le : (if (0 : Fin 4) ∈ T then |z 0| * ‖h' 0 (z 0)‖ else ‖h 0 (z 0)‖) ≤ Cχ := by
      dsimp only [h, h']
      split_ifs
      · simpa [Complex.norm_real, Real.norm_eq_abs] using hCχ (z 0)
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (oscCutoff_mem_Icc _).1]
        exact (oscCutoff_mem_Icc _).2.trans hCχ1
    have h1_eq : (if (1 : Fin 4) ∈ T then |z 1| * ‖h' 1 (z 1)‖ else ‖h 1 (z 1)‖) =
        |2 * Real.pi * lam * z 1| := by
      have hnc : ‖c‖ = |2 * Real.pi * lam| := by
        dsimp only [c]
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases h1T : (1 : Fin 4) ∈ T
      · simp only [h1T, ↓reduceIte, h', hnc]
        rw [mul_comm, ← abs_mul]
      · simp only [h1T, ↓reduceIte, h, norm_mul, hnc, Complex.norm_real, Real.norm_eq_abs,
          ← abs_mul]
    have h2_le : (if (2 : Fin 4) ∈ T then |z 2| * ‖h' 2 (z 2)‖ else ‖h 2 (z 2)‖) ≤ 1 := by
      dsimp only [h, h']; split_ifs <;> simp
    have h3_le : (if (3 : Fin 4) ∈ T then |z 3| * ‖h' 3 (z 3)‖ else ‖h 3 (z 3)‖) ≤ 1 := by
      dsimp only [h, h']; split_ifs <;> simp
    have h2_0 : 0 ≤ if (2 : Fin 4) ∈ T then |z 2| * ‖h' 2 (z 2)‖ else ‖h 2 (z 2)‖ := by
      split_ifs <;> positivity
    have h3_0 : 0 ≤ if (3 : Fin 4) ∈ T then |z 3| * ‖h' 3 (z 3)‖ else ‖h 3 (z 3)‖ := by
      split_ifs <;> positivity
    have h23 : (if (2 : Fin 4) ∈ T then |z 2| * ‖h' 2 (z 2)‖ else ‖h 2 (z 2)‖) *
        (if (3 : Fin 4) ∈ T then |z 3| * ‖h' 3 (z 3)‖ else ‖h 3 (z 3)‖) ≤ 1 := by nlinarith
    have hz1_bd := (oscOseenDisp4D_bounds_on hlam hz).2.2
    have hD0 : 0 ≤ ‖oscOseenDisp4D lam z‖ := norm_nonneg _
    rw [h1_eq]
    calc _ = ((if (0 : Fin 4) ∈ T then |z 0| * ‖h' 0 (z 0)‖ else ‖h 0 (z 0)‖) *
              |2 * Real.pi * lam * z 1|) *
              ((if (2 : Fin 4) ∈ T then |z 2| * ‖h' 2 (z 2)‖ else ‖h 2 (z 2)‖) *
                (if (3 : Fin 4) ∈ T then |z 3| * ‖h' 3 (z 3)‖ else ‖h 3 (z 3)‖)) := by ring
      _ ≤ (Cχ * |2 * Real.pi * lam * z 1|) * 1 := by
            have h01 : (if (0 : Fin 4) ∈ T then |z 0| * ‖h' 0 (z 0)‖ else ‖h 0 (z 0)‖) *
                |2 * Real.pi * lam * z 1| ≤ Cχ * |2 * Real.pi * lam * z 1| :=
              mul_le_mul_of_nonneg_right h0_le (abs_nonneg _)
            exact mul_le_mul h01 h23 (mul_nonneg h2_0 h3_0) (by positivity)
      _ = Cχ * |2 * Real.pi * lam * z 1| := mul_one _
      _ ≤ Cχ * (33 * (1 + θ) * ‖oscOseenDisp4D lam z‖) :=
            mul_le_mul_of_nonneg_left hz1_bd (by positivity)
      _ ≤ 64 * Cχ * (1 + θ) * ‖oscOseenDisp4D lam z‖ := by
            nlinarith [mul_nonneg hCχ0 hD0, mul_nonneg (mul_nonneg hCχ0 hθ) hD0]

end FourDimOscillatoryOseenMultipliers

end TauCeti.PDE
