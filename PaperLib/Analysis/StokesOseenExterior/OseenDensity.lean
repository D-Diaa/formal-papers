/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.AnnulusCutoff
public import PaperLib.Analysis.StokesOseenExterior.FastCauchyLp
public import PaperLib.Analysis.StokesOseenExterior.TorusTrigPoly

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Density of Annulus-Localized Trigonometric-Schwartz Fields in $L^q$

This module defines frequency-annulus-localized finite trigonometric-Schwartz vector fields
`AnnulusTrigPoly` on $\mathbb{T}_1 \times \mathbb{R}^3$ and proves their density in
$L^q(\mathbb{T}_1 \times \mathbb{R}^3; \mathbb{C}^3)$ for every $1 < q < \infty$:

1. Compactly supported continuous approximation on $\mathbb{T}_1 \times \mathbb{R}^3$.
2. Uniform Fejér-kernel approximation in $t \in \mathbb{T}_1$ by finite trigonometric polynomials
   with compactly supported continuous spatial coefficients.
3. Smooth compactly supported approximation of each spatial coefficient into
   $\mathcal{S}(\mathbb{R}^3, \mathbb{C})$, followed by `exists_annulus_cutoff_approx`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.StokesOseenExterior
open MeasureTheory Filter Topology Real
open scoped ENNReal FourierTransform ContDiff BigOperators ComplexConjugate SchwartzMap

/-! ### Section 1: Annulus-Localized Trigonometric-Schwartz Vector Fields -/

section AnnulusTrigPolyDef

/-- A finite trigonometric-Schwartz vector field on $\mathbb{T}_1 \times \mathbb{R}^3$ whose
spatial Fourier transforms are all supported inside a compact frequency annulus
$0 < r \le \|\xi\| \le R$. -/
structure AnnulusTrigPoly where
  /-- Active integer time-frequency modes. -/
  I : Finset ℤ
  /-- Spatial Schwartz profile for mode $k \in \mathbb{Z}$ and component $j \in \mathrm{Fin}\,3$. -/
  φ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)
  /-- Inner Fourier annulus radius ($r > 0$). -/
  r : ℝ
  /-- Outer Fourier annulus radius ($R > r$). -/
  R : ℝ
  /-- Positivity of the inner radius. -/
  hr : 0 < r
  /-- Strict ordering $r < R$. -/
  hR : r < R
  /-- Uniform Fourier-annulus support bound on all active modes and components. -/
  hsupp : ∀ k ∈ I, ∀ j : Fin 3, ∀ ξ : Euclid3,
    𝓕 (φ k j : Euclid3 → ℂ) ξ ≠ 0 → r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R

/-- Pointwise evaluation of an `AnnulusTrigPoly` as a vector field
$\mathbb{T}_1 \times \mathbb{R}^3 \to \mathbb{C}^3$. -/
def AnnulusTrigPoly.eval (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ trigPolyEval 1 F.I (fun k ↦ F.φ k j) z

/-- Definitional unfolding of `AnnulusTrigPoly.eval`. -/
lemma AnnulusTrigPoly.eval_def (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    F.eval z = WithLp.toLp 2 fun j : Fin 3 ↦ trigPolyEval 1 F.I (fun k ↦ F.φ k j) z := by rfl

/-- Coordinate evaluation of `AnnulusTrigPoly.eval`. -/
lemma AnnulusTrigPoly.eval_apply (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3)
    (j : Fin 3) : F.eval z j = trigPolyEval 1 F.I (fun k ↦ F.φ k j) z := by rfl

/-- Zero `AnnulusTrigPoly`. -/
def AnnulusTrigPoly.zero : AnnulusTrigPoly where
  I := ∅
  φ _ _ := 0
  r := 1
  R := 2
  hr := zero_lt_one
  hR := one_lt_two
  hsupp _ hk := (Finset.notMem_empty _ hk).elim

private lemma fourier_schwartz_neg (ψ : 𝓢(Euclid3, ℂ)) (ξ : Euclid3) :
    𝓕 ((-ψ : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ = -𝓕 (ψ : Euclid3 → ℂ) ξ := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [neg_apply, smul_neg]

private lemma fourier_schwartz_add (ψ₁ ψ₂ : 𝓢(Euclid3, ℂ)) (ξ : Euclid3) :
    𝓕 ((ψ₁ + ψ₂ : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ =
      𝓕 (ψ₁ : Euclid3 → ℂ) ξ + 𝓕 (ψ₂ : Euclid3 → ℂ) ξ := by
  have hchar_cont : Continuous (fun x : Euclid3 ↦
      Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
  have hi : ∀ ψ : 𝓢(Euclid3, ℂ), Integrable (fun x : Euclid3 ↦
      Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) • ψ x) volume :=
    fun ψ ↦
    ψ.integrable.norm.mono' (hchar_cont.smul ψ.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq', ← integral_add (hi ψ₁) (hi ψ₂)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [add_apply, smul_add]

private lemma vec3C_norm_le_sum (v : Vec3C) : ‖v‖ ≤ ∑ j : Fin 3, ‖v j‖ := by
  rw [PiLp.norm_eq_of_L2]
  have hnn : 0 ≤ ∑ j : Fin 3, ‖v j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine (Real.sqrt_le_iff.2 ⟨hnn, ?_⟩)
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  nlinarith [norm_nonneg (v 0), norm_nonneg (v 1), norm_nonneg (v 2)]

/-- Negation of an `AnnulusTrigPoly`. -/
def AnnulusTrigPoly.neg (F : AnnulusTrigPoly) : AnnulusTrigPoly where
  I := F.I
  φ k j := -F.φ k j
  r := F.r
  R := F.R
  hr := F.hr
  hR := F.hR
  hsupp k hk j ξ hne := by
    apply F.hsupp k hk j ξ
    intro h0
    apply hne
    rw [fourier_schwartz_neg, h0, neg_zero]

/-- Sum of two `AnnulusTrigPoly` fields, masking inactive modes to preserve the annulus bound. -/
def AnnulusTrigPoly.add (F G : AnnulusTrigPoly) : AnnulusTrigPoly where
  I := F.I ∪ G.I
  φ k j := (if k ∈ F.I then F.φ k j else 0) + (if k ∈ G.I then G.φ k j else 0)
  r := min F.r G.r
  R := max F.R G.R
  hr := lt_min F.hr G.hr
  hR := lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le F.hR (le_max_left _ _))
  hsupp k _ j ξ hne := by
    rw [fourier_schwartz_add] at hne
    by_cases hF :
        𝓕 ((if k ∈ F.I then F.φ k j else 0 : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ ≠ 0
    · have hkF : k ∈ F.I := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hF
        exact hF (by simp [Real.fourier_eq])
      simp only [hkF, ↓reduceIte] at hF
      obtain ⟨hlo, hhi⟩ := F.hsupp k hkF j ξ hF
      exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_left _ _)⟩
    · push Not at hF
      rw [hF, zero_add] at hne
      have hkG : k ∈ G.I := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hne
        exact hne (by simp [Real.fourier_eq])
      simp only [hkG, ↓reduceIte] at hne
      obtain ⟨hlo, hhi⟩ := G.hsupp k hkG j ξ hne
      exact ⟨(min_le_right _ _).trans hlo, hhi.trans (le_max_right _ _)⟩

/-- Difference of two `AnnulusTrigPoly` fields. -/
def AnnulusTrigPoly.sub (F G : AnnulusTrigPoly) : AnnulusTrigPoly :=
  F.add G.neg

/-- Frequency index set of `AnnulusTrigPoly.sub`. -/
@[simp]
lemma AnnulusTrigPoly.sub_I (F G : AnnulusTrigPoly) : (F.sub G).I = F.I ∪ G.I := by rfl

/-- Mode formula of `AnnulusTrigPoly.sub`. -/
@[simp]
lemma AnnulusTrigPoly.sub_φ (F G : AnnulusTrigPoly) (k : ℤ) (j : Fin 3) :
    (F.sub G).φ k j = (if k ∈ F.I then F.φ k j else 0) - (if k ∈ G.I then G.φ k j else 0) := by
  change (if k ∈ F.I then F.φ k j else 0) + (if k ∈ G.I then -G.φ k j else 0) = _
  split_ifs <;> simp [sub_eq_add_neg]

/-- Evaluation of `AnnulusTrigPoly.zero` vanishes identically. -/
@[simp]
lemma AnnulusTrigPoly.eval_zero (z : AddCircle (1 : ℝ) × Euclid3) :
    AnnulusTrigPoly.zero.eval z = 0 := by
  ext j
  simp [AnnulusTrigPoly.eval_apply, AnnulusTrigPoly.zero, trigPolyEval_def]

/-- Evaluation commutes with `AnnulusTrigPoly.neg`. -/
@[simp]
lemma AnnulusTrigPoly.eval_neg (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    F.neg.eval z = -F.eval z := by
  ext j
  simp only [AnnulusTrigPoly.eval_apply, AnnulusTrigPoly.neg, trigPolyEval_def,
    PiLp.neg_apply, neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Evaluation commutes with `AnnulusTrigPoly.add`. -/
@[simp]
lemma AnnulusTrigPoly.eval_add (F G : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    (F.add G).eval z = F.eval z + G.eval z := by
  ext j
  simp only [AnnulusTrigPoly.eval_apply, AnnulusTrigPoly.add, trigPolyEval_def,
    PiLp.add_apply, add_apply, mul_add, Finset.sum_add_distrib]
  have hF : ∑ k ∈ F.I ∪ G.I,
      fourier k z.1 * (if k ∈ F.I then F.φ k j else 0) z.2 =
      ∑ k ∈ F.I, fourier k z.1 * F.φ k j z.2 := by
    rw [← Finset.sum_subset Finset.subset_union_left]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [hk, ↓reduceIte]
    · intro k _ hk
      simp only [hk, ↓reduceIte, zero_apply, mul_zero]
  have hG : ∑ k ∈ F.I ∪ G.I,
      fourier k z.1 * (if k ∈ G.I then G.φ k j else 0) z.2 =
      ∑ k ∈ G.I, fourier k z.1 * G.φ k j z.2 := by
    rw [← Finset.sum_subset Finset.subset_union_right]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [hk, ↓reduceIte]
    · intro k _ hk
      simp only [hk, ↓reduceIte, zero_apply, mul_zero]
  rw [hF, hG]

/-- Evaluation commutes with `AnnulusTrigPoly.sub`. -/
@[simp]
lemma AnnulusTrigPoly.eval_sub (F G : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    (F.sub G).eval z = F.eval z - G.eval z := by
  rw [AnnulusTrigPoly.sub, AnnulusTrigPoly.eval_add, AnnulusTrigPoly.eval_neg, sub_eq_add_neg]

/-- Every `AnnulusTrigPoly` belongs to $L^q(\mathbb{T}_1 \times \mathbb{R}^3; \mathbb{C}^3)$ for
$1 \le q$. -/
lemma AnnulusTrigPoly.memLp_eval {q : ℝ} (hq : 1 ≤ q) (F : AnnulusTrigPoly) :
    MemLp F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
  have hcoord : ∀ j : Fin 3,
      MemLp (fun z ↦ F.eval z j) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
    fun j ↦ memLp_trigPolyEval 1 hq F.I (fun k ↦ F.φ k j)
  have hcont : Continuous F.eval := by
    have hfn : F.eval = fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        ∑ k ∈ F.I, (fourier (T := (1 : ℝ)) k z.1 : ℂ) * F.φ k j z.2 := by
      ext z j
      rw [AnnulusTrigPoly.eval_apply, trigPolyEval_def]
    rw [hfn]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp
      (continuous_pi fun j ↦ continuous_finsetSum F.I fun k _ ↦
        ((fourier (T := (1 : ℝ)) k).continuous.comp continuous_fst).mul
          ((F.φ k j).continuous.comp continuous_snd))
  have hsum_mem : MemLp (fun z ↦ ∑ j : Fin 3, ‖F.eval z j‖)
      (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    have h3 : (fun z ↦ ∑ j : Fin 3, ‖F.eval z j‖) =
        (fun z ↦ ‖F.eval z 0‖) + (fun z ↦ ‖F.eval z 1‖) +
          (fun z ↦ ‖F.eval z 2‖) := by
      ext z
      simp [Fin.sum_univ_three]
    rw [h3]
    exact ((hcoord 0).norm.add (hcoord 1).norm).add (hcoord 2).norm
  have hle : eLpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      eLpNorm (fun z ↦ ∑ j : Fin 3, ‖F.eval z j‖)
        (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    refine eLpNorm_mono hcont.aestronglyMeasurable fun z ↦ ?_
    have hnn : 0 ≤ ∑ j : Fin 3, ‖F.eval z j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact vec3C_norm_le_sum (F.eval z)
  exact memLp_iff.2 (hle.trans_lt hsum_mem.eLpNorm_lt_top)

end AnnulusTrigPolyDef

/-! ### Section 2: Fejér Kernel Uniform Approximation on $\mathbb{T}_1 \times \mathbb{R}^3$ -/

section FejerApprox

private def fejerKernel (N : ℕ) (t : AddCircle (1 : ℝ)) : ℝ :=
  (1 / (N + 1 : ℝ)) *
    ‖∑ m ∈ Finset.range (N + 1), (fourier (T := (1 : ℝ)) (m : ℤ) t : ℂ)‖ ^ 2

private lemma fejerKernel_nonneg (N : ℕ) (t : AddCircle (1 : ℝ)) : 0 ≤ fejerKernel N t := by
  unfold fejerKernel
  positivity

private lemma continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel N) := by
  unfold fejerKernel
  have hsum : Continuous (fun t : AddCircle (1 : ℝ) ↦
      ∑ m ∈ Finset.range (N + 1), (fourier (T := (1 : ℝ)) (m : ℤ) t : ℂ)) :=
    continuous_finsetSum (Finset.range (N + 1)) fun (m : ℕ) _ ↦
      (fourier (T := (1 : ℝ)) (m : ℤ)).continuous
  exact continuous_const.mul (hsum.norm.pow 2)

private lemma fejerKernel_ofReal_eq (N : ℕ) (t : AddCircle (1 : ℝ)) :
    (fejerKernel N t : ℂ) = ((1 / (N + 1 : ℝ) : ℝ) : ℂ) *
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        (fourier (T := (1 : ℝ)) ((m : ℤ) - n) t : ℂ) := by
  unfold fejerKernel
  push_cast
  congr 1
  set S : ℂ := ∑ m ∈ Finset.range (N + 1), (fourier (T := (1 : ℝ)) (m : ℤ) t : ℂ)
  have hsq : ((‖S‖ : ℂ) ^ 2) = S * conj S := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hsq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]

private lemma integral_fourier_eq_ite (k : ℤ) :
    ∫ t : AddCircle (1 : ℝ), (fourier (T := (1 : ℝ)) k t : ℂ)
        ∂(@AddCircle.haarAddCircle 1 _) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := @AddCircle.haarAddCircle 1 _)
      (fourier_add_half_inv_index hk zero_lt_one)

private lemma fourier_sub_arg (k : ℤ) (t u : AddCircle (1 : ℝ)) :
    (fourier (T := (1 : ℝ)) k (t - u) : ℂ) =
      (fourier (T := (1 : ℝ)) k t : ℂ) * (fourier (T := (1 : ℝ)) (-k) u : ℂ) := by
  rw [sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, smul_neg, ← neg_smul]

private lemma integral_fejerKernel_sub (N : ℕ) (t : AddCircle (1 : ℝ)) :
    ∫ u : AddCircle (1 : ℝ), fejerKernel N (t - u) ∂(@AddCircle.haarAddCircle 1 _) = 1 := by
  apply Complex.ofReal_injective
  have hofR : ((∫ u : AddCircle (1 : ℝ), fejerKernel N (t - u)
        ∂(@AddCircle.haarAddCircle 1 _) : ℝ) : ℂ) =
      ∫ u : AddCircle (1 : ℝ), (fejerKernel N (t - u) : ℂ)
        ∂(@AddCircle.haarAddCircle 1 _) :=
    (integral_ofReal (μ := @AddCircle.haarAddCircle 1 _)).symm
  rw [hofR, Complex.ofReal_one]
  simp_rw [fejerKernel_ofReal_eq, fourier_sub_arg]
  rw [integral_const_mul]
  have hint_m : ∀ m ∈ Finset.range (N + 1),
      Integrable (fun u : AddCircle (1 : ℝ) ↦
        ∑ n ∈ Finset.range (N + 1),
          (fourier (T := (1 : ℝ)) ((m : ℤ) - n) t : ℂ) *
            (fourier (T := (1 : ℝ)) (-((m : ℤ) - n)) u : ℂ))
        (@AddCircle.haarAddCircle 1 _) := fun m _ ↦
    (continuous_finsetSum _ fun n _ ↦
      continuous_const.mul (fourier (T := (1 : ℝ)) _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ hint_m]
  have hterm : ∀ m ∈ Finset.range (N + 1),
      ∫ u : AddCircle (1 : ℝ),
        (∑ n ∈ Finset.range (N + 1),
          (fourier (T := (1 : ℝ)) ((m : ℤ) - n) t : ℂ) *
            (fourier (T := (1 : ℝ)) (-((m : ℤ) - n)) u : ℂ))
        ∂(@AddCircle.haarAddCircle 1 _) = 1 := fun m hm ↦ by
    have hint_n : ∀ n ∈ Finset.range (N + 1),
        Integrable (fun u : AddCircle (1 : ℝ) ↦
          (fourier (T := (1 : ℝ)) ((m : ℤ) - n) t : ℂ) *
            (fourier (T := (1 : ℝ)) (-((m : ℤ) - n)) u : ℂ))
          (@AddCircle.haarAddCircle 1 _) := fun n _ ↦
      (continuous_const.mul (fourier (T := (1 : ℝ)) _).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ hint_n]
    have hinner : ∀ n ∈ Finset.range (N + 1),
        ∫ u : AddCircle (1 : ℝ),
          (fourier (T := (1 : ℝ)) ((m : ℤ) - n) t : ℂ) *
            (fourier (T := (1 : ℝ)) (-((m : ℤ) - n)) u : ℂ)
          ∂(@AddCircle.haarAddCircle 1 _) = if n = m then 1 else 0 := fun n _ ↦ by
      rw [integral_const_mul, integral_fourier_eq_ite]
      split_ifs with h1 h2 h2
      · have hmn : (m : ℤ) - n = 0 := by omega
        rw [hmn, fourier_zero, mul_one]
      · omega
      · omega
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (N + 1)) m]
    simp only [hm, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  have hN : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  field_simp [hN]

private lemma fourier_nat_eq_pow (m : ℕ) (t : AddCircle (1 : ℝ)) :
    (fourier (T := (1 : ℝ)) (m : ℤ) t : ℂ) =
      (fourier (T := (1 : ℝ)) (1 : ℤ) t : ℂ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [fourier_add, ih, pow_succ]

private lemma fejerKernel_le_of_norm_sub_ge (N : ℕ) (t : AddCircle (1 : ℝ)) {δ : ℝ}
    (hδ : 0 < δ) (hge : δ ≤ ‖(fourier (T := (1 : ℝ)) (1 : ℤ) t : ℂ) - 1‖) :
    fejerKernel N t ≤ 4 / ((N + 1 : ℝ) * δ ^ 2) := by
  set z : ℂ := fourier (T := (1 : ℝ)) (1 : ℤ) t
  set S : ℂ := ∑ m ∈ Finset.range (N + 1), (fourier (T := (1 : ℝ)) (m : ℤ) t : ℂ)
  have hz_norm : ‖z‖ = 1 := Circle.norm_coe _
  have hsum : S * (z - 1) = z ^ (N + 1) - 1 := by
    dsimp only [S]
    simp_rw [fourier_nat_eq_pow]
    exact geom_sum_mul z (N + 1)
  have hbound_S : ‖S‖ ≤ 2 / δ := by
    have h1 : ‖S * (z - 1)‖ = ‖z ^ (N + 1) - 1‖ := congrArg norm hsum
    rw [norm_mul] at h1
    have h2 : ‖z ^ (N + 1) - 1‖ ≤ 2 := by
      calc ‖z ^ (N + 1) - 1‖ ≤ ‖z ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 ^ (N + 1) + 1 := by rw [norm_pow, hz_norm, norm_one]
        _ = 2 := by norm_num
    have h3 : ‖S‖ * δ ≤ 2 := by
      calc ‖S‖ * δ ≤ ‖S‖ * ‖z - 1‖ := mul_le_mul_of_nonneg_left hge (norm_nonneg _)
        _ = ‖z ^ (N + 1) - 1‖ := h1
        _ ≤ 2 := h2
    exact (le_div_iff₀ hδ).2 h3
  unfold fejerKernel
  have hN_pos : (0 : ℝ) < N + 1 := by positivity
  calc (1 / (N + 1 : ℝ)) * ‖S‖ ^ 2
      ≤ (1 / (N + 1 : ℝ)) * (2 / δ) ^ 2 := by gcongr
    _ = 4 / ((N + 1 : ℝ) * δ ^ 2) := by
        field_simp [hN_pos.ne', hδ.ne']
        norm_num

private lemma exists_fejer_trig_approx_of_continuous_hasCompactSupport
    {g : AddCircle (1 : ℝ) × Euclid3 → ℂ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ℤ) (h : ℤ → Euclid3 → ℂ),
      (∀ k, Continuous (h k)) ∧
      ∀ t x, ‖g (t, x) -
        ∑ k ∈ I, (fourier (T := (1 : ℝ)) k t : ℂ) * h k x‖ ≤ ε := by
  obtain ⟨R₀, hR₀⟩ :=
    (hg_supp.image continuous_snd).isBounded.subset_ball (0 : Euclid3)
  set R : ℝ := max 1 R₀
  have hg_van : ∀ t x, R ≤ ‖x‖ → g (t, x) = 0 := by
    intro t x hx
    by_contra hne
    have hmem : x ∈ Prod.snd '' tsupport g := ⟨(t, x), subset_tsupport g hne, rfl⟩
    have hlt : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hR₀ hmem
    linarith [le_max_right (1 : ℝ) R₀]
  have hcomp_prod : IsCompact ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ
      Metric.closedBall (0 : Euclid3) R) :=
    isCompact_univ.prod (isCompact_closedBall (0 : Euclid3) R)
  obtain ⟨M₀, hM₀⟩ := hcomp_prod.exists_bound_of_continuousOn hg_cont.continuousOn
  set M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_all : ∀ t x, ‖g (t, x)‖ ≤ M := fun t x ↦ by
    by_cases hx : ‖x‖ ≤ R
    · have hmem : (t, x) ∈ (Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ
          Metric.closedBall (0 : Euclid3) R :=
        ⟨trivial, by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩
      exact (hM₀ (t, x) hmem).trans (le_max_right _ _)
    · rw [hg_van t x (le_of_not_ge hx), norm_zero]
      exact hM_pos.le
  set K : Set ((AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) × Euclid3) :=
    ((Set.univ ×ˢ Set.univ) ×ˢ Metric.closedBall (0 : Euclid3) R) ∩
      {p | ε / 2 ≤ ‖g (p.1.1, p.2) - g (p.1.2, p.2)‖}
  have hK_comp : IsCompact K := by
    refine ((isCompact_univ.prod isCompact_univ).prod (isCompact_closedBall 0 R)).inter_right ?_
    exact isClosed_le continuous_const
      ((hg_cont.comp (continuous_fst.fst.prodMk continuous_snd)).sub
        (hg_cont.comp (continuous_fst.snd.prodMk continuous_snd))).norm
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ t u x,
      ‖(fourier (T := (1 : ℝ)) (1 : ℤ) (t - u) : ℂ) - 1‖ < δ →
        ‖g (t, x) - g (u, x)‖ ≤ ε / 2 := by
    by_cases hK_ne : K.Nonempty
    · have hcont_d :
          Continuous (fun p : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) × Euclid3 ↦
            ‖(fourier (T := (1 : ℝ)) (1 : ℤ) (p.1.1 - p.1.2) : ℂ) - 1‖) :=
        (((fourier (T := (1 : ℝ)) (1 : ℤ)).continuous.comp
          (continuous_fst.fst.sub continuous_fst.snd)).sub continuous_const).norm
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hcont_d.continuousOn
      set δ : ℝ := ‖(fourier (T := (1 : ℝ)) (1 : ℤ) (p₀.1.1 - p₀.1.2) : ℂ) - 1‖
      have hδ_pos : 0 < δ := by
        refine norm_pos_iff.2 fun h0 ↦ ?_
        have h1 : (fourier (T := (1 : ℝ)) (1 : ℤ) (p₀.1.1 - p₀.1.2) : ℂ) = 1 :=
          sub_eq_zero.1 h0
        rw [fourier_one] at h1
        have h2 : AddCircle.toCircle (p₀.1.1 - p₀.1.2) =
            AddCircle.toCircle (0 : AddCircle (1 : ℝ)) := by
          apply Subtype.ext
          simpa [AddCircle.toCircle_zero] using h1
        have h3 : p₀.1.1 - p₀.1.2 = 0 := AddCircle.injective_toCircle one_ne_zero h2
        have h4 : p₀.1.1 = p₀.1.2 := sub_eq_zero.1 h3
        have hge : ε / 2 ≤ ‖g (p₀.1.1, p₀.2) - g (p₀.1.2, p₀.2)‖ := hp₀_mem.2
        rw [h4, sub_self, norm_zero] at hge
        linarith
      refine ⟨δ, hδ_pos, fun t u x hlt ↦ ?_⟩
      by_cases hx : ‖x‖ ≤ R
      · by_contra hgt
        push Not at hgt
        have hx_cb : x ∈ Metric.closedBall (0 : Euclid3) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        have hmem : ((t, u), x) ∈ K := ⟨⟨⟨trivial, trivial⟩, hx_cb⟩, hgt.le⟩
        have hle :
            δ ≤ ‖(fourier (T := (1 : ℝ)) (1 : ℤ) (t - u) : ℂ) - 1‖ := hp₀_min hmem
        linarith
      · rw [hg_van t x (le_of_not_ge hx), hg_van u x (le_of_not_ge hx), sub_self, norm_zero]
        linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      refine ⟨1, zero_lt_one, fun t u x _ ↦ ?_⟩
      by_cases hx : ‖x‖ ≤ R
      · by_contra hgt
        push Not at hgt
        have hx_cb : x ∈ Metric.closedBall (0 : Euclid3) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        have hmem : ((t, u), x) ∈ K := ⟨⟨⟨trivial, trivial⟩, hx_cb⟩, hgt.le⟩
        rw [hK_ne] at hmem
        exact hmem
      · rw [hg_van t x (le_of_not_ge hx), hg_van u x (le_of_not_ge hx), sub_self, norm_zero]
        linarith
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hδ_ex
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * M / (ε * δ ^ 2))
  have hN_bound : 8 * M / ((N + 1 : ℝ) * δ ^ 2) ≤ ε / 2 := by
    have h1 : 16 * M / (ε * δ ^ 2) < (N + 1 : ℝ) := lt_trans hN (by linarith)
    have hεd : 0 < ε * δ ^ 2 := by positivity
    have h2 : 16 * M < (N + 1 : ℝ) * (ε * δ ^ 2) := (div_lt_iff₀ hεd).1 h1
    have hden : 0 < (N + 1 : ℝ) * δ ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    linarith
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let c : ℤ → ℝ := fun k ↦
    (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k).card : ℝ) / (N + 1 : ℝ)
  let h : ℤ → Euclid3 → ℂ := fun k x ↦
    (c k : ℂ) * ∫ u : AddCircle (1 : ℝ),
      (fourier (T := (1 : ℝ)) (-k) u : ℂ) * g (u, x) ∂(@AddCircle.haarAddCircle 1 _)
  have hfejer_id : ∀ t x,
      ∫ u : AddCircle (1 : ℝ), (fejerKernel N (t - u) : ℂ) * g (u, x)
          ∂(@AddCircle.haarAddCircle 1 _) =
        ∑ k ∈ I, (fourier (T := (1 : ℝ)) k t : ℂ) * h k x := fun t x ↦ by
    have hker : ∀ u : AddCircle (1 : ℝ),
        (fejerKernel N (t - u) : ℂ) * g (u, x) =
          ∑ k ∈ I, (c k : ℂ) * (fourier (T := (1 : ℝ)) k t : ℂ) *
            ((fourier (T := (1 : ℝ)) (-k) u : ℂ) * g (u, x)) := fun u ↦ by
      rw [fejerKernel_ofReal_eq]
      have hfib :
          ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
            (fourier (T := (1 : ℝ)) ((m : ℤ) - n) (t - u) : ℂ) =
          ∑ k ∈ I,
            ((((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
              fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k).card : ℂ) *
              (fourier (T := (1 : ℝ)) k (t - u) : ℂ)) := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ)) (t := I) (fun p hp ↦ by
            simp only [Finset.mem_product, Finset.mem_range] at hp
            simp only [I, Finset.mem_Icc]
            omega)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hconst : ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
            (fourier (T := (1 : ℝ)) ((p.1 : ℤ) - (p.2 : ℤ)) (t - u) : ℂ) =
            ∑ _ ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
              (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
              (fourier (T := (1 : ℝ)) k (t - u) : ℂ) :=
          Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hfib, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fourier_sub_arg]
      dsimp only [c]
      push_cast
      ring
    simp_rw [hker]
    have hint_k : ∀ k ∈ I,
        Integrable (fun u : AddCircle (1 : ℝ) ↦
          (c k : ℂ) * (fourier (T := (1 : ℝ)) k t : ℂ) *
            ((fourier (T := (1 : ℝ)) (-k) u : ℂ) * g (u, x)))
          (@AddCircle.haarAddCircle 1 _) := fun k _ ↦
      (continuous_const.mul
        ((fourier (T := (1 : ℝ)) (-k)).continuous.mul
          (hg_cont.comp (continuous_id.prodMk continuous_const)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum I hint_k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    dsimp only [h]
    ring
  have hh_cont : ∀ k, Continuous (h k) := fun k ↦ by
    refine continuous_const.mul ?_
    refine continuous_of_dominated (bound := fun _ ↦ M)
      (fun x ↦ ((fourier (T := (1 : ℝ)) (-k)).continuous.mul
        (hg_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun u ↦ by
        rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]; exact hM_all u x)
      (integrable_const M)
      (Eventually.of_forall fun u ↦
        continuous_const.mul (hg_cont.comp (continuous_const.prodMk continuous_id)))
  refine ⟨I, h, hh_cont, fun t x ↦ ?_⟩
  rw [← hfejer_id t x]
  have h1 : g (t, x) = ∫ u : AddCircle (1 : ℝ), (fejerKernel N (t - u) : ℂ) * g (t, x)
      ∂(@AddCircle.haarAddCircle 1 _) := by
    have hofR : (∫ u : AddCircle (1 : ℝ), (fejerKernel N (t - u) : ℂ)
          ∂(@AddCircle.haarAddCircle 1 _)) =
        ((∫ u : AddCircle (1 : ℝ), fejerKernel N (t - u)
          ∂(@AddCircle.haarAddCircle 1 _) : ℝ) : ℂ) :=
      integral_ofReal (μ := @AddCircle.haarAddCircle 1 _)
    rw [integral_mul_const, hofR, integral_fejerKernel_sub, Complex.ofReal_one, one_mul]
  have hi1 : Integrable (fun u : AddCircle (1 : ℝ) ↦ (fejerKernel N (t - u) : ℂ) * g (t, x))
      (@AddCircle.haarAddCircle 1 _) :=
    ((Complex.continuous_ofReal.comp ((continuous_fejerKernel N).comp
      (continuous_const.sub continuous_id))).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun u : AddCircle (1 : ℝ) ↦ (fejerKernel N (t - u) : ℂ) * g (u, x))
      (@AddCircle.haarAddCircle 1 _) :=
    ((Complex.continuous_ofReal.comp ((continuous_fejerKernel N).comp
      (continuous_const.sub continuous_id))).mul
      (hg_cont.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  conv_lhs => rw [h1]
  rw [← integral_sub hi1 hi2]
  have hpw : ∀ u : AddCircle (1 : ℝ),
      ‖(fejerKernel N (t - u) : ℂ) * g (t, x) - (fejerKernel N (t - u) : ℂ) * g (u, x)‖ ≤
        fejerKernel N (t - u) * (ε / 2) + 8 * M / ((N + 1 : ℝ) * δ ^ 2) := fun u ↦ by
    rw [← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (fejerKernel_nonneg N (t - u))]
    by_cases hlt : ‖(fourier (T := (1 : ℝ)) (1 : ℤ) (t - u) : ℂ) - 1‖ < δ
    · have hle := hδ_bound t u x hlt
      have hterm : fejerKernel N (t - u) * ‖g (t, x) - g (u, x)‖ ≤
          fejerKernel N (t - u) * (ε / 2) :=
        mul_le_mul_of_nonneg_left hle (fejerKernel_nonneg N (t - u))
      have hnn : 0 ≤ 8 * M / ((N + 1 : ℝ) * δ ^ 2) := by positivity
      linarith
    · push Not at hlt
      have hk_le := fejerKernel_le_of_norm_sub_ge N (t - u) hδ_pos hlt
      have hg_le : ‖g (t, x) - g (u, x)‖ ≤ 2 * M := by
        calc ‖g (t, x) - g (u, x)‖ ≤ ‖g (t, x)‖ + ‖g (u, x)‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM_all t x) (hM_all u x)
          _ = 2 * M := by ring
      have hterm : fejerKernel N (t - u) * ‖g (t, x) - g (u, x)‖ ≤
          8 * M / ((N + 1 : ℝ) * δ ^ 2) := by
        calc fejerKernel N (t - u) * ‖g (t, x) - g (u, x)‖
            ≤ (4 / ((N + 1 : ℝ) * δ ^ 2)) * (2 * M) :=
              mul_le_mul hk_le hg_le (norm_nonneg _) (by positivity)
          _ = 8 * M / ((N + 1 : ℝ) * δ ^ 2) := by ring
      have hnn : 0 ≤ fejerKernel N (t - u) * (ε / 2) :=
        mul_nonneg (fejerKernel_nonneg N (t - u)) (by positivity)
      linarith
  have hi_rhs : Integrable (fun u : AddCircle (1 : ℝ) ↦
      fejerKernel N (t - u) * (ε / 2) + 8 * M / ((N + 1 : ℝ) * δ ^ 2))
      (@AddCircle.haarAddCircle 1 _) :=
    ((((continuous_fejerKernel N).comp (continuous_const.sub continuous_id)).mul
      continuous_const).add continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_lhs1 : Integrable (fun u : AddCircle (1 : ℝ) ↦ fejerKernel N (t - u) * (ε / 2))
      (@AddCircle.haarAddCircle 1 _) :=
    (((continuous_fejerKernel N).comp (continuous_const.sub continuous_id)).mul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ‖∫ u : AddCircle (1 : ℝ),
          ((fejerKernel N (t - u) : ℂ) * g (t, x) - (fejerKernel N (t - u) : ℂ) * g (u, x))
          ∂(@AddCircle.haarAddCircle 1 _)‖
      ≤ ∫ u : AddCircle (1 : ℝ),
          ‖(fejerKernel N (t - u) : ℂ) * g (t, x) - (fejerKernel N (t - u) : ℂ) * g (u, x)‖
          ∂(@AddCircle.haarAddCircle 1 _) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : AddCircle (1 : ℝ),
          (fejerKernel N (t - u) * (ε / 2) + 8 * M / ((N + 1 : ℝ) * δ ^ 2))
          ∂(@AddCircle.haarAddCircle 1 _) :=
        integral_mono (hi1.sub hi2).norm hi_rhs hpw
    _ = (∫ u : AddCircle (1 : ℝ), fejerKernel N (t - u) ∂(@AddCircle.haarAddCircle 1 _)) *
          (ε / 2) + 8 * M / ((N + 1 : ℝ) * δ ^ 2) := by
        rw [integral_add hi_lhs1 (integrable_const _), integral_mul_const, integral_const]
        simp
    _ = ε / 2 + 8 * M / ((N + 1 : ℝ) * δ ^ 2) := by rw [integral_fejerKernel_sub, one_mul]
    _ ≤ ε := by linarith

end FejerApprox

/-! ### Section 3: Density of `AnnulusTrigPoly` in $L^q(\mathbb{T}_1 \times \mathbb{R}^3)$ -/

section DensityTheorem

private lemma lpNorm_torusSpace_const_fourier_mul {q : ℝ} (hq : 1 ≤ q) (k : ℤ)
    {h : Euclid3 → ℂ} (hh : AEStronglyMeasurable h volume) :
    lpNorm (fun z : AddCircle (1 : ℝ) × Euclid3 ↦
        (fourier (T := (1 : ℝ)) k z.1 : ℂ) * h z.2)
      (ENNReal.ofReal q) (torusSpaceMeasure 1) =
      lpNorm h (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  have hmeas : AEStronglyMeasurable
      (fun z : AddCircle (1 : ℝ) × Euclid3 ↦ (fourier (T := (1 : ℝ)) k z.1 : ℂ) * h z.2)
      (torusSpaceMeasure 1) :=
    ((fourier (T := (1 : ℝ)) k).continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      (hh.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  dsimp only [lpNorm]
  congr 1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hh,
    ENNReal.toReal_ofReal hq0.le, torusSpaceMeasure_def,
    lintegral_prod _ (hmeas.eNorm.pow_const q)]
  have hinner : ∀ t : AddCircle (1 : ℝ),
      (∫⁻ x : Euclid3, ‖(fourier (T := (1 : ℝ)) k t : ℂ) * h x‖ₑ ^ q) =
        ∫⁻ x : Euclid3, ‖h x‖ₑ ^ q := fun t ↦ by
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_mul, fourier_apply, ← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one, one_mul]
  simp_rw [hinner, lintegral_const, measure_univ, mul_one]

private lemma exists_scalar_annulus_trigPoly_approx {q : ℝ} (hq : 1 < q)
    {f : AddCircle (1 : ℝ) × Euclid3 → ℂ}
    (hf : MemLp f (ENNReal.ofReal q) (torusSpaceMeasure 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ)) (r R : ℝ), 0 < r ∧ r < R ∧
      (∀ k ∈ I, ∀ ξ : Euclid3,
        𝓕 (φ k : Euclid3 → ℂ) ξ ≠ 0 → r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R) ∧
      lpNorm (f - trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1) < ε := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hε4 : ENNReal.ofReal (ε / 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨g, hg_supp, hfg_eLp, hg_cont, hg_mem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top hε4
  have hfg_lp : lpNorm (f - g) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤ ε / 4 := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfg_eLp
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  obtain ⟨R₀, hR₀_ball⟩ :=
    (hg_supp.image continuous_snd).isBounded.subset_ball (0 : Euclid3)
  set R₁ : ℝ := max 1 R₀
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_van1 : ∀ t x, R₁ ≤ ‖x‖ → g (t, x) = 0 := by
    intro t x hx
    by_contra hne
    have hmem : x ∈ Prod.snd '' tsupport g := ⟨(t, x), subset_tsupport g hne, rfl⟩
    have hlt : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hR₀_ball hmem
    linarith [le_max_right (1 : ℝ) R₀]
  let b₁ : ContDiffBump (0 : Euclid3) := ⟨R₁, R₁ + 1, hR₁_pos, by linarith⟩
  have hvol2_lt : volume (Metric.ball (0 : Euclid3) (R₁ + 1)) < ⊤ := measure_ball_lt_top
  set V2 : ℝ := (volume (Metric.ball (0 : Euclid3) (R₁ + 1))).toReal
  have hV2_nn : 0 ≤ V2 := ENNReal.toReal_nonneg
  set δ2 : ℝ := ε / (4 * (V2 ^ (1 / q) + 1))
  have hδ2_pos : 0 < δ2 := by positivity
  obtain ⟨I, h, hh_cont, hfejer⟩ :=
    exists_fejer_trig_approx_of_continuous_hasCompactSupport hg_cont hg_supp hδ2_pos
  let hb : ℤ → Euclid3 → ℂ := fun k x ↦ (b₁ x : ℂ) * h k x
  let g_trig : AddCircle (1 : ℝ) × Euclid3 → ℂ :=
    fun z ↦ ∑ k ∈ I, (fourier (T := (1 : ℝ)) k z.1 : ℂ) * hb k z.2
  have hg_trig_cont : Continuous g_trig :=
    continuous_finsetSum I fun k _ ↦
      ((fourier (T := (1 : ℝ)) k).continuous.comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp b₁.continuous |>.mul (hh_cont k)).comp continuous_snd)
  have hgg_bound : ∀ z : AddCircle (1 : ℝ) × Euclid3,
      ‖g z - g_trig z‖ ≤
        (Set.univ ×ˢ Metric.ball (0 : Euclid3) (R₁ + 1)).indicator (fun _ ↦ δ2) z := by
    intro ⟨t, x⟩
    have hfactor : g_trig (t, x) =
        (b₁ x : ℂ) * ∑ k ∈ I, (fourier (T := (1 : ℝ)) k t : ℂ) * h k x := by
      dsimp only [g_trig, hb]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    by_cases hx2 : ‖x‖ < R₁ + 1
    · have hmem2 : (t, x) ∈ Set.univ ×ˢ Metric.ball (0 : Euclid3) (R₁ + 1) :=
        ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hx2⟩
      rw [Set.indicator_of_mem hmem2]
      by_cases hx1 : ‖x‖ ≤ R₁
      · have hb1 : b₁ x = 1 := b₁.one_of_mem_closedBall (by
          simpa [b₁, Metric.mem_closedBall, dist_zero_right] using hx1)
        rw [hfactor, hb1, Complex.ofReal_one, one_mul]
        exact hfejer t x
      · push Not at hx1
        have hg0 : g (t, x) = 0 := hg_van1 t x hx1.le
        rw [hfactor, hg0, zero_sub, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg b₁.nonneg]
        have hsum_le : ‖∑ k ∈ I, (fourier (T := (1 : ℝ)) k t : ℂ) * h k x‖ ≤ δ2 := by
          have := hfejer t x
          rwa [hg0, zero_sub, norm_neg] at this
        calc b₁ x * ‖∑ k ∈ I, (fourier (T := (1 : ℝ)) k t : ℂ) * h k x‖
            ≤ 1 * δ2 := mul_le_mul b₁.le_one hsum_le (norm_nonneg _) zero_le_one
          _ = δ2 := one_mul _
    · push Not at hx2
      have hnot : (t, x) ∉ Set.univ ×ˢ Metric.ball (0 : Euclid3) (R₁ + 1) := by
        simp [Metric.mem_ball, dist_zero_right, not_lt.2 hx2]
      rw [Set.indicator_of_notMem hnot]
      have hb0 : b₁ x = 0 := b₁.zero_of_le_dist (by simpa [b₁, dist_zero_right] using hx2)
      have hg0 : g (t, x) = 0 := hg_van1 t x (by linarith)
      rw [hfactor, hb0, hg0]
      simp
  have hgg_eLp : eLpNorm (g - g_trig) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      ENNReal.ofReal (ε / 4) := by
    have hmeas : AEStronglyMeasurable (g - g_trig) (torusSpaceMeasure 1) :=
      (hg_cont.sub hg_trig_cont).aestronglyMeasurable
    have h1 := eLpNorm_mono (p := ENNReal.ofReal q) hmeas fun z ↦ by
      rw [Real.norm_eq_abs]
      exact (hgg_bound z).trans (le_abs_self _)
    have h2 : eLpNorm ((Set.univ ×ˢ Metric.ball (0 : Euclid3) (R₁ + 1)).indicator
        (fun _ : AddCircle (1 : ℝ) × Euclid3 ↦ δ2))
        (ENNReal.ofReal q) (torusSpaceMeasure 1) =
        ENNReal.ofReal δ2 * ENNReal.ofReal (V2 ^ (1 / q)) := by
      rw [eLpNorm_indicator_const (MeasurableSet.univ.prod measurableSet_ball).nullMeasurableSet
          (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hq0.le, Real.eNorm_of_nonneg hδ2_pos.le,
        torusSpaceMeasure_def, Measure.prod_prod, measure_univ, one_mul,
        ← ENNReal.ofReal_toReal hvol2_lt.ne, ENNReal.ofReal_rpow_of_nonneg hV2_nn (by positivity)]
    refine h1.trans (h2.trans_le ?_)
    rw [← ENNReal.ofReal_mul hδ2_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [δ2]
    have hden : 0 < V2 ^ (1 / q) + 1 := by positivity
    calc ε / (4 * (V2 ^ (1 / q) + 1)) * V2 ^ (1 / q)
        ≤ ε / (4 * (V2 ^ (1 / q) + 1)) * (V2 ^ (1 / q) + 1) := by gcongr; linarith
      _ = ε / 4 := by field_simp [hden.ne']
  have hgg_lp : lpNorm (g - g_trig) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤ ε / 4 := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgg_eLp
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  have hg_trig_mem : MemLp g_trig (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    have hsub_mem : MemLp (g - g_trig) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
      memLp_iff.2 (hgg_eLp.trans_lt ENNReal.ofReal_lt_top)
    have heq : g_trig = g - (g - g_trig) := by ext z; simp
    rw [heq]
    exact hg_mem.sub hsub_mem
  set ε_k : ℝ := ε / (4 * (I.card + 1 : ℝ))
  have hε_k_pos : 0 < ε_k := by positivity
  have hmode_approx : ∀ k : ℤ,
      ∃ (rk Rk : ℝ) (φk : 𝓢(Euclid3, ℂ)), 0 < rk ∧ rk < Rk ∧
        (∀ ξ : Euclid3, 𝓕 (φk : Euclid3 → ℂ) ξ ≠ 0 →
          rk ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Rk) ∧
        lpNorm (hb k - (φk : Euclid3 → ℂ)) (ENNReal.ofReal q) volume < ε_k := fun k ↦ by
    have hhb_cont : Continuous (hb k) :=
      (Complex.continuous_ofReal.comp b₁.continuous).mul (hh_cont k)
    have hhb_supp : HasCompactSupport (hb k) :=
      (b₁.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
    obtain ⟨sk, hsk_supp, hsk_cd, hsk_eLp⟩ :=
      hhb_supp.exist_eLpNorm_sub_le_of_continuous volume (p := ENNReal.ofReal q)
        (by positivity : 0 < ε_k / 2) hhb_cont
    let ψk : 𝓢(Euclid3, ℂ) := hsk_supp.toSchwartzMap hsk_cd
    obtain ⟨rk, Rk, φk, hrk, hRk, hsupp_k, hψφ⟩ :=
      exists_annulus_cutoff_approx hq ψk (by positivity : 0 < ε_k / 2)
    refine ⟨rk, Rk, φk, hrk, hRk, hsupp_k, ?_⟩
    have h1 : lpNorm (hb k - (ψk : Euclid3 → ℂ)) (ENNReal.ofReal q) volume ≤ ε_k / 2 := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsk_eLp
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    have hmem1 : MemLp (hb k - (ψk : Euclid3 → ℂ)) (ENNReal.ofReal q) volume :=
      (hhb_cont.memLp_of_hasCompactSupport hhb_supp).sub (ψk.memLp _ _)
    have hmem2 : MemLp (fun x : Euclid3 ↦ ψk x - φk x) (ENNReal.ofReal q) volume :=
      (ψk.memLp _ _).sub (φk.memLp _ _)
    have hsplit : hb k - (φk : Euclid3 → ℂ) =
        (hb k - (ψk : Euclid3 → ℂ)) + (fun x : Euclid3 ↦ ψk x - φk x) := by
      ext x
      simp [Pi.sub_apply, Pi.add_apply]
    rw [hsplit]
    calc lpNorm ((hb k - (ψk : Euclid3 → ℂ)) + (fun x : Euclid3 ↦ ψk x - φk x))
            (ENNReal.ofReal q) volume
        ≤ lpNorm (hb k - (ψk : Euclid3 → ℂ)) (ENNReal.ofReal q) volume +
            lpNorm (fun x : Euclid3 ↦ ψk x - φk x) (ENNReal.ofReal q) volume :=
          lpNorm_add_le_of_one_le hq.le hmem1 hmem2
      _ < ε_k / 2 + ε_k / 2 := add_lt_add_of_le_of_lt h1 hψφ
      _ = ε_k := add_halves ε_k
  choose rk Rk φ hrk hRk hsupp_k herr_k using hmode_approx
  have hrad_ex : ∃ (r R : ℝ), 0 < r ∧ r < R ∧
      ∀ k ∈ I, r ≤ rk k ∧ Rk k ≤ R := by
    by_cases hI : I.Nonempty
    · refine ⟨I.inf' hI rk, I.sup' hI Rk, ?_, ?_, fun k hk ↦ ⟨Finset.inf'_le rk hk,
          Finset.le_sup' Rk hk⟩⟩
      · rw [Finset.lt_inf'_iff]
        exact fun k _ ↦ hrk k
      · obtain ⟨k₀, hk₀⟩ := hI
        exact lt_of_le_of_lt (Finset.inf'_le rk hk₀)
          (lt_of_lt_of_le (hRk k₀) (Finset.le_sup' Rk hk₀))
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      subst hI
      exact ⟨1, 2, zero_lt_one, one_lt_two, fun _ hk ↦ (Finset.notMem_empty _ hk).elim⟩
  obtain ⟨r, R, hr_pos, hR_gt, hrad⟩ := hrad_ex
  refine ⟨I, φ, r, R, hr_pos, hR_gt, fun k hk ξ hne ↦ ?_, ?_⟩
  · obtain ⟨hlo, hhi⟩ := hsupp_k k ξ hne
    exact ⟨(hrad k hk).1.trans hlo, hhi.trans (hrad k hk).2⟩
  · have hterm_mem : ∀ k : ℤ,
        MemLp (fun z : AddCircle (1 : ℝ) × Euclid3 ↦
          (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (hb k z.2 - φ k z.2))
          (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun k ↦ by
      have hhb_cont : Continuous (hb k) :=
        (Complex.continuous_ofReal.comp b₁.continuous).mul (hh_cont k)
      have hhb_supp : HasCompactSupport (hb k) :=
        (b₁.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
      have hdiff_mem : MemLp (hb k - (φ k : Euclid3 → ℂ)) (ENNReal.ofReal q) volume :=
        (hhb_cont.memLp_of_hasCompactSupport hhb_supp).sub ((φ k).memLp _ _)
      have hmeas : AEStronglyMeasurable
          (fun z : AddCircle (1 : ℝ) × Euclid3 ↦
            (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (hb k z.2 - φ k z.2))
          (torusSpaceMeasure 1) :=
        ((fourier (T := (1 : ℝ)) k).continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
          (hdiff_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
          ENNReal.ofReal_ne_top hmeas,
        ENNReal.toReal_ofReal hq0.le, torusSpaceMeasure_def,
        lintegral_prod _ (hmeas.eNorm.pow_const q)]
      have hinner : ∀ t : AddCircle (1 : ℝ),
          (∫⁻ x : Euclid3,
            ‖(fourier (T := (1 : ℝ)) k t : ℂ) * (hb k x - φ k x)‖ₑ ^ q) =
            ∫⁻ x : Euclid3, ‖hb k x - φ k x‖ₑ ^ q := fun t ↦
        lintegral_congr fun x ↦ by
          rw [eNorm_mul, fourier_apply, ← ofReal_norm, Circle.norm_coe,
            ENNReal.ofReal_one, one_mul]
      simp_rw [hinner, lintegral_const, measure_univ, mul_one]
      have hlt := hdiff_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
          ENNReal.ofReal_ne_top hdiff_mem.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le] at hlt
      exact hlt
    have htrig_diff : g_trig - trigPolyEval 1 I φ =
        fun z ↦ ∑ k ∈ I, (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (hb k z.2 - φ k z.2) := by
      ext z
      simp only [Pi.sub_apply, g_trig, trigPolyEval_def, ← Finset.sum_sub_distrib, ← mul_sub]
    have htrig_lp : lpNorm (g_trig - trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1) <
        ε / 4 := by
      rw [htrig_diff]
      have hsum_le : lpNorm (fun z ↦ ∑ k ∈ I,
            (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (hb k z.2 - φ k z.2))
            (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
          ∑ k ∈ I,
            lpNorm (fun z ↦ (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (hb k z.2 - φ k z.2))
              (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
        have hsum_eLp : eLpNorm (fun z ↦ ∑ k ∈ I,
              (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (hb k z.2 - φ k z.2))
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
            ∑ k ∈ I,
              eLpNorm (fun z ↦ (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (hb k z.2 - φ k z.2))
                (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
          have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
          have hsum_fn : (fun z : AddCircle (1 : ℝ) × Euclid3 ↦ ∑ k ∈ I,
              (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (hb k z.2 - φ k z.2)) =
              ∑ k ∈ I, fun z : AddCircle (1 : ℝ) × Euclid3 ↦
                (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (hb k z.2 - φ k z.2) := by
            ext z
            exact (Finset.sum_apply z I (fun k (p : AddCircle (1 : ℝ) × Euclid3) ↦
              (fourier (T := (1 : ℝ)) k p.1 : ℂ) * (hb k p.2 - φ k p.2))).symm
          rw [hsum_fn]
          exact eLpNorm_sum_le h1
        have hfin : ∑ k ∈ I,
            eLpNorm (fun z ↦ (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (hb k z.2 - φ k z.2))
              (ENNReal.ofReal q) (torusSpaceMeasure 1) ≠ ⊤ :=
          ENNReal.sum_ne_top.2 fun k _ ↦ (hterm_mem k).eLpNorm_lt_top.ne
        have htr := ENNReal.toReal_mono hfin hsum_eLp
        rwa [ENNReal.toReal_sum fun k _ ↦ (hterm_mem k).eLpNorm_lt_top.ne] at htr
      calc lpNorm (fun z ↦ ∑ k ∈ I,
              (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (hb k z.2 - φ k z.2))
              (ENNReal.ofReal q) (torusSpaceMeasure 1)
          ≤ ∑ k ∈ I,
              lpNorm (fun z ↦ (fourier (T := (1 : ℝ)) k z.1 : ℂ) * (hb k z.2 - φ k z.2))
                (ENNReal.ofReal q) (torusSpaceMeasure 1) := hsum_le
        _ = ∑ k ∈ I, lpNorm (hb k - (φ k : Euclid3 → ℂ)) (ENNReal.ofReal q) volume := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hhb_cont : Continuous (hb k) :=
              (Complex.continuous_ofReal.comp b₁.continuous).mul (hh_cont k)
            exact lpNorm_torusSpace_const_fourier_mul hq.le k
              (hhb_cont.sub (φ k).continuous).aestronglyMeasurable
        _ ≤ ∑ _ ∈ I, ε_k := Finset.sum_le_sum fun k _ ↦ (herr_k k).le
        _ = (I.card : ℝ) * ε_k := by simp
        _ < (I.card + 1 : ℝ) * ε_k := by
            have : (I.card : ℝ) < I.card + 1 := by linarith
            exact mul_lt_mul_of_pos_right this hε_k_pos
        _ = ε / 4 := by
            dsimp only [ε_k]
            have hden : (I.card + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hden]
    have hsplit : f - trigPolyEval 1 I φ =
        (f - g) + ((g - g_trig) + (g_trig - trigPolyEval 1 I φ)) := by
      ext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [hsplit]
    have hm1 : MemLp (f - g) (ENNReal.ofReal q) (torusSpaceMeasure 1) := hf.sub hg_mem
    have hm2 : MemLp (g - g_trig) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
      hg_mem.sub hg_trig_mem
    have hm3 : MemLp (g_trig - trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
      hg_trig_mem.sub (memLp_trigPolyEval 1 hq.le I φ)
    calc lpNorm ((f - g) + ((g - g_trig) + (g_trig - trigPolyEval 1 I φ)))
            (ENNReal.ofReal q) (torusSpaceMeasure 1)
        ≤ lpNorm (f - g) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
            lpNorm ((g - g_trig) + (g_trig - trigPolyEval 1 I φ))
              (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          lpNorm_add_le_of_one_le hq.le hm1 (hm2.add hm3)
      _ ≤ lpNorm (f - g) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
            (lpNorm (g - g_trig) (ENNReal.ofReal q) (torusSpaceMeasure 1) +
              lpNorm (g_trig - trigPolyEval 1 I φ) (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by
          linarith [lpNorm_add_le_of_one_le hq.le hm2 hm3]
      _ < ε / 4 + (ε / 4 + ε / 4) := by linarith
      _ < ε := by linarith

/-- **Density of `AnnulusTrigPoly` in $L^q(\mathbb{T}_1 \times \mathbb{R}^3; \mathbb{C}^3)$**:
for every $1 < q$, $f \in L^q(\mathbb{T}_1 \times \mathbb{R}^3; \mathbb{C}^3)$, and
$\varepsilon > 0$, there exists $F \in \mathrm{AnnulusTrigPoly}$ with
$\|f - F\|_{L^q} < \varepsilon$. -/
theorem exists_annulusTrigPoly_lpNorm_sub_lt {q : ℝ} (hq : 1 < q)
    {f : AddCircle (1 : ℝ) × Euclid3 → Vec3C}
    (hf : MemLp f (ENNReal.ofReal q) (torusSpaceMeasure 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : AnnulusTrigPoly,
      lpNorm (f - F.eval) (ENNReal.ofReal q) (torusSpaceMeasure 1) < ε := by
  have hcoord_mem : ∀ j : Fin 3,
      MemLp (fun z ↦ f z j) (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun j ↦
    hf.norm.mono'
      ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ PiLp.norm_apply_le (f z) j)
  have hcomp_approx : ∀ j : Fin 3,
      ∃ (Ij : Finset ℤ) (φj : ℤ → 𝓢(Euclid3, ℂ)) (rj Rj : ℝ), 0 < rj ∧ rj < Rj ∧
        (∀ k ∈ Ij, ∀ ξ : Euclid3,
          𝓕 (φj k : Euclid3 → ℂ) ξ ≠ 0 → rj ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Rj) ∧
        lpNorm ((fun z ↦ f z j) - trigPolyEval 1 Ij φj)
          (ENNReal.ofReal q) (torusSpaceMeasure 1) < ε / 3 := fun j ↦
    exists_scalar_annulus_trigPoly_approx hq (hcoord_mem j) (by positivity)
  choose Ij φj rj Rj hrj hRj hsupp_j herr_j using hcomp_approx
  let I : Finset ℤ := Finset.univ.biUnion Ij
  let φ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ) := fun k j ↦ if k ∈ Ij j then φj j k else 0
  let r : ℝ := min (rj 0) (min (rj 1) (rj 2))
  let R : ℝ := max (Rj 0) (max (Rj 1) (Rj 2))
  have hr_le : ∀ j : Fin 3, r ≤ rj j := fun j ↦ by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hR_ge : ∀ j : Fin 3, Rj j ≤ R := fun j ↦ by
    fin_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let F : AnnulusTrigPoly :=
    { I := I
      φ := φ
      r := r
      R := R
      hr := lt_min (hrj 0) (lt_min (hrj 1) (hrj 2))
      hR := lt_of_le_of_lt (hr_le 0) (lt_of_lt_of_le (hRj 0) (hR_ge 0))
      hsupp := fun k _ j ξ hne ↦ by
        have hk : k ∈ Ij j := by
          by_contra hnot
          apply hne
          dsimp only [φ]
          simp only [hnot, ↓reduceIte]
          simp [Real.fourier_eq]
        dsimp only [φ] at hne
        simp only [hk, ↓reduceIte] at hne
        obtain ⟨hlo, hhi⟩ := hsupp_j j k hk ξ hne
        exact ⟨(hr_le j).trans hlo, hhi.trans (hR_ge j)⟩ }
  refine ⟨F, ?_⟩
  have heval_eq : ∀ j : Fin 3,
      (fun z ↦ F.eval z j) = trigPolyEval 1 (Ij j) (φj j) := fun j ↦ by
    ext z
    simp only [F, AnnulusTrigPoly.eval_apply, trigPolyEval_def]
    rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem Ij (Finset.mem_univ j))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [φ]
      simp only [hk, ↓reduceIte]
    · intro k _ hk
      dsimp only [φ]
      simp only [hk, ↓reduceIte, zero_apply, mul_zero]
  have hdiff_mem : ∀ j : Fin 3,
      MemLp (fun z ↦ ‖(f - F.eval) z j‖)
        (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun j ↦ by
    have hmem := (hcoord_mem j).sub (memLp_trigPolyEval 1 hq.le (Ij j) (φj j))
    have heq : (fun z ↦ ‖(f - F.eval) z j‖) =
        fun z ↦ ‖((fun z ↦ f z j) - trigPolyEval 1 (Ij j) (φj j)) z‖ := by
      ext z
      simp only [Pi.sub_apply, PiLp.sub_apply]
      rw [← congrFun (heval_eq j) z]
    rw [heq]
    exact hmem.norm
  have hpw : ∀ z : AddCircle (1 : ℝ) × Euclid3,
      ‖(f - F.eval) z‖ ≤ ∑ j : Fin 3, ‖(f - F.eval) z j‖ :=
    fun z ↦ vec3C_norm_le_sum ((f - F.eval) z)
  have hdiff_vec_mem : MemLp (f - F.eval) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
    hf.sub (F.memLp_eval hq.le)
  have h1 : eLpNorm (f - F.eval) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
      ∑ j : Fin 3, eLpNorm (fun z ↦ ‖(f - F.eval) z j‖)
        (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    have hle1 : eLpNorm (f - F.eval) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        eLpNorm (fun z ↦ ∑ j : Fin 3, ‖(f - F.eval) z j‖)
          (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
      eLpNorm_mono hdiff_vec_mem.aestronglyMeasurable fun z ↦ by
        rw [Real.norm_eq_abs]
        exact (hpw z).trans (le_abs_self _)
    have hq1_e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
    have hsum_fn : (fun z ↦ ∑ j : Fin 3, ‖(f - F.eval) z j‖) =
        ∑ j : Fin 3, fun z ↦ ‖(f - F.eval) z j‖ := by
      ext z
      exact (Finset.sum_apply z Finset.univ
        (fun (j : Fin 3) (p : AddCircle (1 : ℝ) × Euclid3) ↦ ‖(f - F.eval) p j‖)).symm
    refine hle1.trans ?_
    rw [hsum_fn]
    exact eLpNorm_sum_le hq1_e
  have hfin : ∑ j : Fin 3,
      eLpNorm (fun z ↦ ‖(f - F.eval) z j‖) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ ↦ (hdiff_mem j).eLpNorm_lt_top.ne
  have htr := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_sum fun j _ ↦ (hdiff_mem j).eLpNorm_lt_top.ne] at htr
  have hcoord_eq : ∀ j : Fin 3,
      (eLpNorm (fun z ↦ ‖(f - F.eval) z j‖) (ENNReal.ofReal q) (torusSpaceMeasure 1)).toReal =
        lpNorm ((fun z ↦ f z j) - trigPolyEval 1 (Ij j) (φj j))
          (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun j ↦ by
    have hmem_j := (hcoord_mem j).sub (memLp_trigPolyEval 1 hq.le (Ij j) (φj j))
    have heq : (fun z ↦ ‖(f - F.eval) z j‖) =
        fun z ↦ ‖((fun z ↦ f z j) - trigPolyEval 1 (Ij j) (φj j)) z‖ := by
      ext z
      simp only [Pi.sub_apply, PiLp.sub_apply]
      rw [← congrFun (heval_eq j) z]
    rw [heq, eLpNorm_norm _ hmem_j.aestronglyMeasurable]
    rfl
  calc lpNorm (f - F.eval) (ENNReal.ofReal q) (torusSpaceMeasure 1)
      ≤ ∑ j : Fin 3, lpNorm ((fun z ↦ f z j) - trigPolyEval 1 (Ij j) (φj j))
          (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
        dsimp only [lpNorm]
        exact htr.trans_eq (Finset.sum_congr rfl fun j _ ↦ hcoord_eq j)
    _ < ∑ _ : Fin 3, (ε / 3) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ herr_j j
    _ = ε := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        norm_num
        ring

end DensityTheorem

end TauCeti.PDE
