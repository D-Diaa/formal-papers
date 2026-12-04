/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HighDimensional.SparseMaximalCovering
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import PaperLib.Probability.EmpiricalProcess.Generalization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Sym.Card

/-!
# Maurey's Empirical Method for Covering Numbers of $\ell_1$-Balls in $\ell_\infty$ Seminorms

This module develops Maurey's empirical sparsification method in $\ell_\infty$ for real and complex
convex hulls and sharp internal and external covering-number bounds for real, weighted real, and
complex $\ell_1$-balls (and their subsets, including $s$-sparse unit balls) under matrix
$\ell_\infty$ seminorms $\|x\|_B = \|B x\|_\infty$ (Rudelson--Vershynin 2008, Lemmas 3.8--3.9;
Carl 1985; Foucart--Rauhut 2013, Ch. 12, Lemmas 12.26--12.29).

## Main definitions

- `PaperLib.Statistics.HighDimensional.BoundedRiesz.realL1Ball`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.weightedRealL1Ball`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.complexL1Ball`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.realRowMaxSeminorm`:
  real, weighted real, and complex $\ell_1$-balls and the real matrix $\ell_\infty$ seminorm.
- `PaperLib.Statistics.HighDimensional.BoundedRiesz.RealRowMaxSpace`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.toRealRowMaxSpace`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.ComplexRowMaxSpace`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.toComplexRowMaxSpace`:
  pseudometric space wrappers for matrix $\ell_\infty$ seminorms.

## Main results

- `maurey_linf_approx_real`, `maurey_linf_approx_complex` (in
  `PaperLib.Statistics.HighDimensional.BoundedRiesz`):
  Maurey's empirical $\ell_\infty$ approximation lemma for real and complex convex hulls.
- `exists_maurey_cover_realL1Ball`, `log_coveringNumber_realL1Ball_le`,
  `log_coveringNumber_weightedRealL1Ball_le`, `log_coveringNumber_subset_weightedRealL1Ball_le`,
  `exists_maurey_cover_complexL1Ball`, `log_externalCoveringNumber_complexL1Ball_le`,
  `log_coveringNumber_subset_complexL1Ball_le`:
  Maurey covering-number bounds for real, weighted, and complex $\ell_1$-balls and subsets.

## References

- M. Rudelson and R. Vershynin, *On sparse reconstruction from Fourier and Gaussian measurements*,
  Comm. Pure Appl. Math. 61 (2008), no. 8, 1025–1045. DOI: 10.1002/cpa.20227.
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Chapter 12, Lemmas 12.26–12.29. DOI: 10.1007/978-0-8176-4948-7.
- B. Carl, *Inequalities of Bernstein–Jackson-type and the degree of compactness of operators in
  Banach spaces*, Ann. Inst. Fourier (Grenoble) 35 (1985), no. 3, 79–118.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace PaperLib.Statistics.HighDimensional.BoundedRiesz

/-! ### 1. $\ell_1$-Balls, Matrix $\ell_\infty$ Seminorms, and Pseudometric Wrappers -/

section L1BallsAndSeminorms

variable {m_idx I : Type*}

/-- The real $\ell_1$-ball $B_1^{\mathbb{R}}(R) = \{x \in \mathbb{R}^I : \sum_j |x_j| \le R\}$. -/
def realL1Ball (I : Type*) [Fintype I] (R : ℝ) : Set (I → ℝ) :=
  {x : I → ℝ | (∑ j : I, |x j|) ≤ R}

/-- Definitional expansion of `realL1Ball`. -/
lemma realL1Ball_def (I : Type*) [Fintype I] (R : ℝ) :
    realL1Ball I R = {x : I → ℝ | (∑ j : I, |x j|) ≤ R} := by rfl

@[simp, grind =]
lemma mem_realL1Ball_iff [Fintype I] {R : ℝ} {x : I → ℝ} :
    x ∈ realL1Ball I R ↔ (∑ j : I, |x j|) ≤ R := Iff.rfl

/-- The weighted real $\ell_1$-ball
$B_{1, w}^{\mathbb{R}}(R) = \{x \in \mathbb{R}^I : \sum_j w_j |x_j| \le R\}$. -/
def weightedRealL1Ball [Fintype I] (w : I → ℝ) (R : ℝ) : Set (I → ℝ) :=
  {x : I → ℝ | (∑ j : I, w j * |x j|) ≤ R}

/-- Definitional expansion of `weightedRealL1Ball`. -/
lemma weightedRealL1Ball_def [Fintype I] (w : I → ℝ) (R : ℝ) :
    weightedRealL1Ball w R = {x : I → ℝ | (∑ j : I, w j * |x j|) ≤ R} := by rfl

@[simp, grind =]
lemma mem_weightedRealL1Ball_iff [Fintype I] {w : I → ℝ} {R : ℝ} {x : I → ℝ} :
    x ∈ weightedRealL1Ball w R ↔ (∑ j : I, w j * |x j|) ≤ R := Iff.rfl

/-- The complex $\ell_1$-ball
$B_1^{\mathbb{C}}(R) = \{x \in \mathbb{C}^I : \sum_j \|x_j\| \le R\}$. -/
def complexL1Ball (I : Type*) [Fintype I] (R : ℝ) : Set (I → ℂ) :=
  {x : I → ℂ | (∑ j : I, ‖x j‖) ≤ R}

/-- Definitional expansion of `complexL1Ball`. -/
lemma complexL1Ball_def (I : Type*) [Fintype I] (R : ℝ) :
    complexL1Ball I R = {x : I → ℂ | (∑ j : I, ‖x j‖) ≤ R} := by rfl

@[simp, grind =]
lemma mem_complexL1Ball_iff [Fintype I] {R : ℝ} {x : I → ℂ} :
    x ∈ complexL1Ball I R ↔ (∑ j : I, ‖x j‖) ≤ R := Iff.rfl

/-- Cauchy–Schwarz inclusion: every real $s$-sparse unit vector belongs to
`realL1Ball I (Real.sqrt s)`. -/
theorem realSparseUnitBall_subset_realL1Ball [Fintype I] (s : ℕ) :
    {x : I → ℝ | Matrix.IsSparseVec s x ∧ Matrix.vecL2Norm x ≤ 1} ⊆
      realL1Ball I (Real.sqrt s) := by
  intro x ⟨⟨S, hScard, hSsupp⟩, hx2⟩
  rw [mem_realL1Ball_iff]
  have hsum : ∑ j : I, |x j| = ∑ j ∈ S, |x j| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
    simp [hSsupp j hj]
  rw [hsum]
  have hcs := Matrix.vecL1NormOn_le_sqrt_card_mul_vecL2Norm S x
  have hcard : Real.sqrt S.card ≤ Real.sqrt s := Real.sqrt_le_sqrt (Nat.cast_le.mpr hScard)
  calc ∑ j ∈ S, |x j| ≤ Real.sqrt S.card * Matrix.vecL2Norm x := hcs
    _ ≤ Real.sqrt s * 1 :=
      mul_le_mul hcard hx2 (Matrix.vecL2Norm_nonneg x) (Real.sqrt_nonneg _)
    _ = Real.sqrt s := mul_one _

/-- Cauchy–Schwarz inclusion: every complex $s$-sparse unit vector belongs to
`complexL1Ball I (Real.sqrt s)`. -/
theorem complexSparseUnitBall_subset_complexL1Ball [Fintype I] (s : ℕ) :
    Matrix.complexSparseUnitBall s I ⊆ complexL1Ball I (Real.sqrt s) := by
  intro x ⟨hsp, hx2⟩
  rw [mem_complexL1Ball_iff]
  set S := Matrix.complexSparseSupport x
  have hsum : ∑ j : I, ‖x j‖ = ∑ j ∈ S, ‖x j‖ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
    have : x j = 0 := by
      by_contra hne
      exact hj (Matrix.mem_complexSparseSupport_iff.mpr hne)
    simp [this]
  have hsq : (∑ j ∈ S, ‖x j‖) ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, ‖x j‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖x j‖)
    simpa using hcs
  have hL2 : ∑ j ∈ S, ‖x j‖ ^ 2 ≤ 1 := by
    have h1 : ∑ j ∈ S, ‖x j‖ ^ 2 ≤ ∑ j : I, ‖x j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
    have h2 : ∑ j : I, ‖x j‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
      simpa using (PiLp.norm_sq_eq_of_L2 (fun _ : I ↦ ℂ) (WithLp.toLp 2 x)).symm
    exact h1.trans (h2.le.trans (by nlinarith [hx2, norm_nonneg (WithLp.toLp 2 x)]))
  have hS : (S.card : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hsp
  have hbound : (∑ j ∈ S, ‖x j‖) ^ 2 ≤ (s : ℝ) := by
    calc (∑ j ∈ S, ‖x j‖) ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, ‖x j‖ ^ 2 := hsq
      _ ≤ (s : ℝ) * 1 :=
        mul_le_mul hS hL2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg s)
      _ = (s : ℝ) := mul_one _
  rw [hsum]
  calc ∑ j ∈ S, ‖x j‖ = Real.sqrt ((∑ j ∈ S, ‖x j‖) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm
    _ ≤ Real.sqrt s := Real.sqrt_le_sqrt hbound

/-- Real matrix row-maximum seminorm $\|x\|_B = \|B x\|_\infty = \sup_k |(B x)_k|$. -/
def realRowMaxSeminorm [Fintype m_idx] [Fintype I] (B : Matrix m_idx I ℝ) (x : I → ℝ) : ℝ :=
  ‖B.mulVec x‖

/-- Definitional expansion of `realRowMaxSeminorm`. -/
lemma realRowMaxSeminorm_def [Fintype m_idx] [Fintype I] (B : Matrix m_idx I ℝ) (x : I → ℝ) :
    realRowMaxSeminorm B x = ‖B.mulVec x‖ := by rfl

lemma realRowMaxSeminorm_nonneg [Fintype m_idx] [Fintype I] (B : Matrix m_idx I ℝ) (x : I → ℝ) :
    0 ≤ realRowMaxSeminorm B x := norm_nonneg _

@[simp, grind =]
lemma realRowMaxSeminorm_zero [Fintype m_idx] [Fintype I] (B : Matrix m_idx I ℝ) :
    realRowMaxSeminorm B 0 = 0 := by
  simp [realRowMaxSeminorm_def]

@[simp, grind =]
lemma realRowMaxSeminorm_neg [Fintype m_idx] [Fintype I] (B : Matrix m_idx I ℝ) (x : I → ℝ) :
    realRowMaxSeminorm B (-x) = realRowMaxSeminorm B x := by
  rw [realRowMaxSeminorm_def, realRowMaxSeminorm_def, Matrix.mulVec_neg, norm_neg]

lemma realRowMaxSeminorm_add_le [Fintype m_idx] [Fintype I] (B : Matrix m_idx I ℝ)
    (x y : I → ℝ) :
    realRowMaxSeminorm B (x + y) ≤ realRowMaxSeminorm B x + realRowMaxSeminorm B y := by
  rw [realRowMaxSeminorm_def, Matrix.mulVec_add]; exact norm_add_le _ _

lemma realRowMaxSeminorm_sub_comm [Fintype m_idx] [Fintype I] (B : Matrix m_idx I ℝ)
    (x y : I → ℝ) :
    realRowMaxSeminorm B (x - y) = realRowMaxSeminorm B (y - x) := by
  rw [← neg_sub y x, realRowMaxSeminorm_neg]

/-- Type wrapper equipping `I → ℝ` with the pseudometric $d(x, y) = \|B (x - y)\|_\infty$. -/
@[ext]
structure RealRowMaxSpace {m_idx I : Type*} (B : Matrix m_idx I ℝ) where
  /-- Underlying real coordinate vector. -/
  val : I → ℝ

/-- Canonical equivalence between `I → ℝ` and `RealRowMaxSpace B`. -/
def toRealRowMaxSpace {m_idx I : Type*} (B : Matrix m_idx I ℝ) :
    (I → ℝ) ≃ RealRowMaxSpace B where
  toFun x := ⟨x⟩
  invFun u := u.val
  left_inv _ := rfl
  right_inv _ := rfl

instance instPseudoMetricSpaceRealRowMaxSpace [Fintype m_idx] [Fintype I]
    (B : Matrix m_idx I ℝ) : PseudoMetricSpace (RealRowMaxSpace B) where
  dist u v := realRowMaxSeminorm B (u.val - v.val)
  dist_self u := by simp
  dist_comm u v := realRowMaxSeminorm_sub_comm B u.val v.val
  dist_triangle u v w := by
    have : u.val - w.val = (u.val - v.val) + (v.val - w.val) := by abel
    rw [this]
    exact realRowMaxSeminorm_add_le B _ _

@[simp, grind =]
lemma dist_toRealRowMaxSpace [Fintype m_idx] [Fintype I] (B : Matrix m_idx I ℝ) (x y : I → ℝ) :
    dist (toRealRowMaxSpace B x) (toRealRowMaxSpace B y) = realRowMaxSeminorm B (x - y) := by rfl

/-- Type wrapper equipping `I → ℂ` with the pseudometric $d(x, y) = \|B (x - y)\|_\infty$. -/
@[ext]
structure ComplexRowMaxSpace {m_idx I : Type*} (B : Matrix m_idx I ℂ) where
  /-- Underlying complex coordinate vector. -/
  val : I → ℂ

/-- Canonical equivalence between `I → ℂ` and `ComplexRowMaxSpace B`. -/
def toComplexRowMaxSpace {m_idx I : Type*} (B : Matrix m_idx I ℂ) :
    (I → ℂ) ≃ ComplexRowMaxSpace B where
  toFun x := ⟨x⟩
  invFun u := u.val
  left_inv _ := rfl
  right_inv _ := rfl

instance instPseudoMetricSpaceComplexRowMaxSpace [Fintype m_idx] [Fintype I]
    (B : Matrix m_idx I ℂ) : PseudoMetricSpace (ComplexRowMaxSpace B) where
  dist u v := Matrix.rowMaxSeminorm B (u.val - v.val)
  dist_self u := by simp
  dist_comm u v := Matrix.rowMaxSeminorm_sub_comm B u.val v.val
  dist_triangle u v w := by
    have : u.val - w.val = (u.val - v.val) + (v.val - w.val) := by abel
    rw [this]
    exact Matrix.rowMaxSeminorm_add_le B _ _

@[simp, grind =]
lemma dist_toComplexRowMaxSpace [Fintype m_idx] [Fintype I] (B : Matrix m_idx I ℂ) (x y : I → ℂ) :
    dist (toComplexRowMaxSpace B x) (toComplexRowMaxSpace B y) =
      Matrix.rowMaxSeminorm B (x - y) := by rfl

end L1BallsAndSeminorms

/-! ### 2. Maurey's Empirical Sparsification Lemma in $\ell_\infty$ -/

section MaureyApprox

private lemma exists_le_of_strict_tail {α : Type*} [Finite α] [Nonempty α]
    (f : α → ℝ) (t₀ : ℝ) (h : ∀ t > t₀, ∃ a : α, f a ≤ t) :
    ∃ a : α, f a ≤ t₀ := by
  have := Fintype.ofFinite α
  by_contra hnot
  push Not at hnot
  obtain ⟨a₀, _, ha₀_min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hgt : t₀ < f a₀ := hnot a₀
  obtain ⟨a₁, ha₁⟩ := h ((t₀ + f a₀) / 2) (by linarith)
  have hmin : f a₀ ≤ f a₁ := ha₀_min a₁ (Finset.mem_univ a₁)
  linarith

/-- **Maurey's empirical approximation lemma in $\ell_\infty^\kappa$ (real case)**:
for finite nonempty $J$ and $\kappa$, atoms $v : J \to \kappa \to \mathbb{R}$ with $|v_j(i)| \le B$
($B > 0$), any convex combination $x = \sum_j p_j v_j$, and any $L \ge 1$, there exists
$\sigma : \mathrm{Fin}\, L \to J$ with
$\max_{i \in \kappa} |x(i) - L^{-1} \sum_{r=1}^L v_{\sigma(r)}(i)|
  \le B \sqrt{2 \log(2 |\kappa|) / L}$. -/
theorem maurey_linf_approx_real {J κ : Type*} [Fintype J] [Nonempty J] [Fintype κ] [Nonempty κ]
    {B : ℝ} (hB : 0 < B) {L : ℕ} (hL : 1 ≤ L) (v : J → κ → ℝ) (hv : ∀ j i, |v j i| ≤ B)
    (p : J → ℝ) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j : J, p j = 1)
    (x : κ → ℝ) (hx : ∀ i, x i = ∑ j : J, p j * v j i) :
    ∃ σ : Fin L → J, ∀ i : κ,
      |x i - (L : ℝ)⁻¹ * ∑ r : Fin L, v (σ r) i| ≤
        B * Real.sqrt (2 * Real.log (2 * (Fintype.card κ : ℝ)) / (L : ℝ)) := by
  classical
  let t₀ : ℝ := B * Real.sqrt (2 * Real.log (2 * (Fintype.card κ : ℝ)) / (L : ℝ))
  let err : (Fin L → J) → ℝ :=
    fun σ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : κ ↦
      |x i - (L : ℝ)⁻¹ * ∑ r : Fin L, v (σ r) i|
  suffices ∃ σ : Fin L → J, err σ ≤ t₀ by
    obtain ⟨σ, hσ⟩ := this
    exact ⟨σ, fun i ↦ (Finset.le_sup' (f := fun i : κ ↦
      |x i - (L : ℝ)⁻¹ * ∑ r : Fin L, v (σ r) i|) (Finset.mem_univ i)).trans hσ⟩
  refine exists_le_of_strict_tail err t₀ fun t ht ↦ ?_
  have h2κ_pos : 0 < 2 * (Fintype.card κ : ℝ) := by
    have : 0 < Fintype.card κ := Fintype.card_pos; positivity
  have h2κ_ge : (2 : ℝ) ≤ 2 * (Fintype.card κ : ℝ) := by
    have : (1 : ℝ) ≤ Fintype.card κ := Nat.one_le_cast.mpr Fintype.card_pos; linarith
  have ht₀_nn : 0 ≤ t₀ := by positivity
  have ht_pos : 0 < t := lt_of_le_of_lt ht₀_nn ht
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let _ : MeasurableSpace J := ⊤
  have : DiscreteMeasurableSpace J := ⟨fun _ ↦ trivial⟩
  let μ : Measure J := ∑ j : J, ENNReal.ofReal (p j) • Measure.dirac j
  have hprob : IsProbabilityMeasure μ := ⟨by
    suffices ∑ j : J, ENNReal.ofReal (p j) = 1 by simpa [μ]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp₀ j), hp₁, ENNReal.ofReal_one]⟩
  have hint_μ : ∀ f : J → ℝ, ∫ j, f j ∂μ = ∑ j : J, p j * f j := fun f ↦ by
    rw [integral_finsetSum_measure (fun j _ ↦
      (integrable_dirac (by simp [eNorm_lt_top])).smul_measure ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hp₀ j)]
  let P_pi : Measure (Fin L → J) := Measure.pi (fun _ : Fin L ↦ μ)
  have hcoord : ∀ i : κ,
      P_pi.real {σ : Fin L → J | t ≤ |((L : ℝ)⁻¹ * ∑ r, v (σ r) i) - x i|} ≤
        2 * Real.exp (-(L : ℝ) * t ^ 2 / (2 * B ^ 2)) := by
    intro i
    let Z : Fin L → (Fin L → J) → ℝ := fun r σ ↦ v (σ r) i
    have hindep : iIndepFun Z P_pi :=
      (iIndepFun_pi (μ := fun _ : Fin L ↦ μ) (fun _ ↦ aemeasurable_id)).comp
        (fun _ j ↦ v j i) (fun _ ↦ measurable_of_countable _)
    have hmeas : ∀ r : Fin L, Measurable (Z r) := fun r ↦
      (measurable_of_countable (fun j ↦ v j i)).comp (measurable_pi_apply r)
    have hbdd : ∀ r : Fin L, ∀ᵐ σ ∂P_pi, Z r σ ∈ Icc (-B) B := fun r ↦
      ae_of_all P_pi fun σ ↦ abs_le.mp (hv (σ r) i)
    have hsum_eq : ∑ _r : Fin L, (B - (-B)) ^ 2 = 4 * (L : ℝ) * B ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum_pos : 0 < ∑ _r : Fin L, (B - (-B)) ^ 2 := by rw [hsum_eq]; positivity
    have hZ_int : ∀ r : Fin L, ∫ σ', Z r σ' ∂P_pi = x i := fun r ↦ by
      have hmap : Measure.map (Function.eval r) P_pi = μ :=
        (measurePreserving_eval (fun _ : Fin L ↦ μ) r).map_eq
      have heval : ∫ σ', Z r σ' ∂P_pi = ∫ j, v j i ∂μ := by
        symm
        rw [← hmap, integral_map (measurable_pi_apply r).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
      rw [heval, hint_μ, hx i]
    have hhoef := measureReal_abs_mean_sub_mean_integral_ge_le_hoeffding hL hindep hmeas
      hbdd hsum_pos ht_pos.le
    have hmean : (L : ℝ)⁻¹ * ∑ r : Fin L, ∫ σ', Z r σ' ∂P_pi = x i := by
      simp_rw [hZ_int]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hL_pos.ne']
    rw [hmean] at hhoef
    refine hhoef.trans_eq ?_
    congr 2
    have hB_ne : B ≠ 0 := hB.ne'
    rw [hsum_eq]; field_simp; ring
  let bad : Set (Fin L → J) :=
    ⋃ i ∈ (Finset.univ : Finset κ), {σ | t ≤ |((L : ℝ)⁻¹ * ∑ r, v (σ r) i) - x i|}
  have hbad_le : P_pi.real bad ≤
      2 * (Fintype.card κ : ℝ) * Real.exp (-(L : ℝ) * t ^ 2 / (2 * B ^ 2)) := by
    calc P_pi.real bad
        ≤ ∑ i : κ, P_pi.real {σ | t ≤ |((L : ℝ)⁻¹ * ∑ r, v (σ r) i) - x i|} :=
          measureReal_biUnion_finset_le Finset.univ _
      _ ≤ ∑ _i : κ, 2 * Real.exp (-(L : ℝ) * t ^ 2 / (2 * B ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = 2 * (Fintype.card κ : ℝ) * Real.exp (-(L : ℝ) * t ^ 2 / (2 * B ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hexp_lt : 2 * (Fintype.card κ : ℝ) * Real.exp (-(L : ℝ) * t ^ 2 / (2 * B ^ 2)) < 1 := by
    have ht0_sq : t₀ ^ 2 = 2 * B ^ 2 * Real.log (2 * (Fintype.card κ : ℝ)) / (L : ℝ) := by
      dsimp only [t₀]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two
        (Real.log_nonneg (by linarith))) hL_pos.le)]
      ring
    have ht_sq : t₀ ^ 2 < t ^ 2 := by nlinarith [ht, ht₀_nn]
    rw [ht0_sq] at ht_sq
    have hlog_lt : Real.log (2 * (Fintype.card κ : ℝ)) < (L : ℝ) * t ^ 2 / (2 * B ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have hmul := (div_lt_iff₀ hL_pos).mp ht_sq
      linarith
    have harg : -(L : ℝ) * t ^ 2 / (2 * B ^ 2) < -Real.log (2 * (Fintype.card κ : ℝ)) := by
      rw [neg_mul, neg_div]; exact neg_lt_neg hlog_lt
    calc 2 * (Fintype.card κ : ℝ) * Real.exp (-(L : ℝ) * t ^ 2 / (2 * B ^ 2))
        < 2 * (Fintype.card κ : ℝ) * Real.exp (-Real.log (2 * (Fintype.card κ : ℝ))) :=
          mul_lt_mul_of_pos_left (Real.exp_strictMono harg) h2κ_pos
      _ = 2 * (Fintype.card κ : ℝ) * (2 * (Fintype.card κ : ℝ))⁻¹ := by
          rw [Real.exp_neg, Real.exp_log h2κ_pos]
      _ = 1 := mul_inv_cancel₀ h2κ_pos.ne'
  have hbad_lt : P_pi.real bad < 1 := hbad_le.trans_lt hexp_lt
  have hex : ∃ σ : Fin L → J, σ ∉ bad := by
    by_contra hall; push Not at hall
    have h1 : P_pi.real Set.univ < 1 := Set.eq_univ_iff_forall.mpr hall ▸ hbad_lt
    rw [probReal_univ] at h1; exact lt_irrefl 1 h1
  obtain ⟨σ, hσ⟩ := hex
  refine ⟨σ, Finset.sup'_le _ _ fun i _ ↦ ?_⟩
  rw [abs_sub_comm]
  exact (lt_of_not_ge fun hle ↦ hσ (Set.mem_biUnion (Finset.mem_univ i) hle)).le

/-- **Maurey's empirical approximation lemma in $\ell_\infty^\kappa$ (complex case)**:
reduces to the real case on $\kappa \times \mathrm{Bool}$, yielding error at most
$2 B \sqrt{\log(4 |\kappa|) / L}$. -/
theorem maurey_linf_approx_complex {J κ : Type*} [Fintype J] [Nonempty J] [Fintype κ] [Nonempty κ]
    {B : ℝ} (hB : 0 < B) {L : ℕ} (hL : 1 ≤ L) (v : J → κ → ℂ) (hv : ∀ j i, ‖v j i‖ ≤ B)
    (p : J → ℝ) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j : J, p j = 1)
    (x : κ → ℂ) (hx : ∀ i, x i = ∑ j : J, (p j : ℂ) * v j i) :
    ∃ σ : Fin L → J, ∀ i : κ,
      ‖x i - ((L : ℝ)⁻¹ : ℂ) * ∑ r : Fin L, v (σ r) i‖ ≤
        2 * B * Real.sqrt (Real.log (4 * (Fintype.card κ : ℝ)) / (L : ℝ)) := by
  let vR : J → κ × Bool → ℝ := fun j q ↦ if q.2 then (v j q.1).im else (v j q.1).re
  let xR : κ × Bool → ℝ := fun q ↦ if q.2 then (x q.1).im else (x q.1).re
  have hvR : ∀ j q, |vR j q| ≤ B := fun j ⟨i, b⟩ ↦ by
    cases b
    · exact (Complex.abs_re_le_norm (v j i)).trans (hv j i)
    · exact (Complex.abs_im_le_norm (v j i)).trans (hv j i)
  have hxR : ∀ q, xR q = ∑ j : J, p j * vR j q := fun ⟨i, b⟩ ↦ by
    cases b
    · simp only [xR, vR, Bool.false_eq_true, ↓reduceIte, hx i, Complex.re_sum,
        Complex.re_ofReal_mul]
    · simp only [xR, vR, ↓reduceIte, hx i, Complex.im_sum, Complex.im_ofReal_mul]
  obtain ⟨σ, hσ⟩ := maurey_linf_approx_real hB hL vR hvR p hp₀ hp₁ xR hxR
  refine ⟨σ, fun i ↦ ?_⟩
  set z : ℂ := x i - ((L : ℝ)⁻¹ : ℂ) * ∑ r : Fin L, v (σ r) i
  have hre : |z.re| ≤ B * Real.sqrt (2 * Real.log (4 * (Fintype.card κ : ℝ)) / (L : ℝ)) := by
    have h0 := hσ (i, false)
    have hcard : 2 * (Fintype.card (κ × Bool) : ℝ) = 4 * (Fintype.card κ : ℝ) := by
      simp [Fintype.card_prod]; ring
    rw [hcard] at h0
    simpa [z, xR, vR, Complex.re_sum, Complex.re_ofReal_mul] using h0
  have him : |z.im| ≤ B * Real.sqrt (2 * Real.log (4 * (Fintype.card κ : ℝ)) / (L : ℝ)) := by
    have h0 := hσ (i, true)
    have hcard : 2 * (Fintype.card (κ × Bool) : ℝ) = 4 * (Fintype.card κ : ℝ) := by
      simp [Fintype.card_prod]; ring
    rw [hcard] at h0
    simpa [z, xR, vR, Complex.im_sum, Complex.im_ofReal_mul] using h0
  set M : ℝ := B * Real.sqrt (2 * Real.log (4 * (Fintype.card κ : ℝ)) / (L : ℝ))
  have hM_nn : 0 ≤ M := by positivity
  have hnorm_sq : ‖z‖ ^ 2 ≤ (Real.sqrt 2 * M) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt zero_le_two]
    have h1 : z.re * z.re ≤ M ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 : z.im * z.im ≤ M ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    linarith
  have hle : ‖z‖ ≤ Real.sqrt 2 * M := by
    calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.sqrt 2 * M) ^ 2) := Real.sqrt_le_sqrt hnorm_sq
      _ = Real.sqrt 2 * M := Real.sqrt_sq (by positivity)
  refine hle.trans_eq ?_
  dsimp only [M]
  have h4_ge : (1 : ℝ) ≤ 4 * (Fintype.card κ : ℝ) := by
    have : (1 : ℝ) ≤ Fintype.card κ := Nat.one_le_cast.mpr Fintype.card_pos; linarith
  have hlog_nn : 0 ≤ Real.log (4 * (Fintype.card κ : ℝ)) / (L : ℝ) :=
    div_nonneg (Real.log_nonneg h4_ge) (Nat.cast_nonneg L)
  rw [show 2 * Real.log (4 * (Fintype.card κ : ℝ)) / (L : ℝ) =
      2 * (Real.log (4 * (Fintype.card κ : ℝ)) / (L : ℝ)) by ring,
    Real.sqrt_mul zero_le_two]
  calc Real.sqrt 2 * (B * (Real.sqrt 2 * Real.sqrt (Real.log (4 * (Fintype.card κ : ℝ)) / L)))
      = (Real.sqrt 2 * Real.sqrt 2) * B *
          Real.sqrt (Real.log (4 * (Fintype.card κ : ℝ)) / (L : ℝ)) := by ring
    _ = 2 * B * Real.sqrt (Real.log (4 * (Fintype.card κ : ℝ)) / (L : ℝ)) := by
        rw [Real.mul_self_sqrt zero_le_two]

end MaureyApprox

/-! ### 3. Maurey Covering Bounds for $\ell_1$-Balls in $\ell_\infty$ Seminorms -/

section MaureyL1Covering

private lemma maureySymNet_card_le {J E : Type*} [Fintype J] [DecidableEq E] [AddCommMonoid E]
    [Module ℝ E] (a : J → E) (L : ℕ) :
    let F : Finset E :=
      (Finset.univ : Finset (Fin L → J)).image fun σ ↦ (L : ℝ)⁻¹ • ∑ r : Fin L, a (σ r)
    F.card ≤ Nat.choose (Fintype.card J + L - 1) L ∧ F.card ≤ (Fintype.card J) ^ L := by
  classical
  let F : Finset E :=
    (Finset.univ : Finset (Fin L → J)).image fun σ ↦ (L : ℝ)⁻¹ • ∑ r : Fin L, a (σ r)
  constructor
  · let g : Sym J L → E := fun s ↦ (L : ℝ)⁻¹ • (s.1.map a).sum
    have hsub : F ⊆ (Finset.univ : Finset (Sym J L)).image g := by
      intro y hy
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hy
      let s : Sym J L := ⟨Multiset.ofList (List.ofFn σ), by simp⟩
      refine Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ?_⟩
      dsimp only [g, s]
      congr 1
      have hmap : (Multiset.ofList (List.ofFn σ)).map a = (List.ofFn (a ∘ σ) : Multiset E) := by
        rw [Multiset.map_coe, List.map_ofFn]
      rw [hmap, Multiset.sum_coe, List.sum_ofFn]
      rfl
    calc F.card ≤ ((Finset.univ : Finset (Sym J L)).image g).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Sym J L)).card := Finset.card_image_le
      _ = Nat.choose (Fintype.card J + L - 1) L := by
          rw [Finset.card_univ, Sym.card_sym_eq_choose]
  · calc F.card ≤ (Finset.univ : Finset (Fin L → J)).card := Finset.card_image_le
      _ = (Fintype.card J) ^ L := by simp

private lemma real_l1_convex_repr {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {R : ℝ} (hR : 0 < R) {x : I → ℝ} (hx : x ∈ realL1Ball I R) :
    ∃ p : Bool × I → ℝ, (∀ q, 0 ≤ p q) ∧ (∑ q : Bool × I, p q = 1) ∧
      x = ∑ q : Bool × I, p q • (if q.1 then -(Pi.single q.2 R) else Pi.single q.2 R) := by
  obtain ⟨j₀⟩ := ‹Nonempty I›
  set r : ℝ := R - ∑ j : I, |x j|
  have hr : 0 ≤ r := sub_nonneg.mpr hx
  let p : Bool × I → ℝ := fun q ↦
    (if q.1 then max (-x q.2) 0 else max (x q.2) 0) / R +
      if q.2 = j₀ then r / (2 * R) else 0
  refine ⟨p, ?_, ?_, ?_⟩
  · intro ⟨b, j⟩
    cases b <;> dsimp only [p] <;> split_ifs <;> positivity
  · rw [Fintype.sum_prod_type]
    have hsum_b : ∀ j : I, p (false, j) + p (true, j) =
        |x j| / R + (if j = j₀ then r / R else 0) := fun j ↦ by
      dsimp only [p]
      have habs : max (x j) 0 + max (-x j) 0 = |x j| := by
        rcases le_total 0 (x j) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
        · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
      rcases eq_or_ne j j₀ with rfl | hij
      · simp only [↓reduceIte, Bool.false_eq_true]; field_simp [hR.ne']; linarith
      · simp only [hij, ↓reduceIte, Bool.false_eq_true]; field_simp [hR.ne']; linarith
    have h1 : ∑ b : Bool, ∑ j : I, p (b, j) = ∑ j : I, (p (false, j) + p (true, j)) := by
      rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ add_comm _ _
    rw [h1]
    simp_rw [hsum_b]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq' Finset.univ j₀]
    simp only [Finset.mem_univ, ↓reduceIte]
    dsimp only [r]
    field_simp [hR.ne']
    ring
  · ext i
    rw [Finset.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    have hf : ∑ j : I, (p (false, j) • Pi.single j R) i = p (false, i) * R := by
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have ht : ∑ j : I, (p (true, j) • -(Pi.single j R)) i = -(p (true, i) * R) := by
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [Bool.false_eq_true, ↓reduceIte, hf, ht]
    have hdiff : max (x i) 0 - max (-x i) 0 = x i := by
      rcases le_total 0 (x i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    dsimp only [p]
    rcases eq_or_ne i j₀ with rfl | hij
    · simp only [↓reduceIte, Bool.false_eq_true]; field_simp [hR.ne']; linarith
    · simp only [hij, ↓reduceIte, Bool.false_eq_true]; field_simp [hR.ne']; linarith

/-- **Maurey internal covering bound for the real $\ell_1$-ball** (Rudelson--Vershynin, Lemma 3.9;
Foucart--Rauhut, Lemma 12.28): constructs an internal $u$-cover $F \subseteq B_1^{\mathbb{R}}(R)$
under `realRowMaxSeminorm B` with both unordered multiset bound
$|F| \le \binom{2 |I| + L - 1}{L}$ and $|F| \le (2 |I|)^L$ where
$L = \lceil 2 K^2 R^2 \log(2 |m_{\mathrm{idx}}|) / u^2 \rceil$. -/
theorem exists_maurey_cover_realL1Ball {m_idx I : Type*} [Fintype m_idx] [Nonempty m_idx]
    [Fintype I] [Nonempty I] (B : Matrix m_idx I ℝ) {K R u : ℝ} (hK : 0 < K)
    (hB : ∀ k j, |B k j| ≤ K) (hR : 0 < R) (hu : 0 < u) :
    let L : ℕ := Nat.ceil (2 * K ^ 2 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / u ^ 2)
    ∃ F : Finset (I → ℝ), (F : Set (I → ℝ)) ⊆ realL1Ball I R ∧
      F.card ≤ Nat.choose (2 * Fintype.card I + L - 1) L ∧
      F.card ≤ (2 * Fintype.card I) ^ L ∧
      ∀ x ∈ realL1Ball I R, ∃ y ∈ F, realRowMaxSeminorm B (x - y) ≤ u := by
  classical
  set L : ℕ := Nat.ceil (2 * K ^ 2 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / u ^ 2)
  have h2m_ge : (2 : ℝ) ≤ 2 * (Fintype.card m_idx : ℝ) := by
    have : (1 : ℝ) ≤ Fintype.card m_idx := Nat.one_le_cast.mpr Fintype.card_pos; linarith
  have hlog_pos : 0 < Real.log (2 * (Fintype.card m_idx : ℝ)) := Real.log_pos (by linarith)
  have hval_pos : 0 < 2 * K ^ 2 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / u ^ 2 := by
    positivity
  have hL_ge : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hval_pos).ne'
  let atom : Bool × I → (I → ℝ) := fun q ↦ if q.1 then -(Pi.single q.2 R) else Pi.single q.2 R
  let F : Finset (I → ℝ) :=
    (Finset.univ : Finset (Fin L → Bool × I)).image fun σ ↦ (L : ℝ)⁻¹ • ∑ r : Fin L, atom (σ r)
  have hcard := maureySymNet_card_le atom L
  have hcard_J : Fintype.card (Bool × I) = 2 * Fintype.card I := by simp
  rw [hcard_J] at hcard
  refine ⟨F, ?_, hcard.1, hcard.2, ?_⟩
  · intro y hy
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_realL1Ball_iff]
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_ge
    have hatom_l1 : ∀ q : Bool × I, ∑ j : I, |atom q j| = R := fun ⟨b, j₀⟩ ↦ by
      rw [Finset.sum_eq_single j₀]
      · cases b <;> simp [atom, Pi.single_eq_same, abs_of_pos hR]
      · intro j _ hj; cases b <;> simp [atom, Pi.single_eq_of_ne hj]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    calc ∑ j : I, |((L : ℝ)⁻¹ • ∑ r : Fin L, atom (σ r)) j|
        = (L : ℝ)⁻¹ * ∑ j : I, |∑ r : Fin L, atom (σ r) j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hL_pos),
            Finset.sum_apply]
      _ ≤ (L : ℝ)⁻¹ * ∑ j : I, ∑ r : Fin L, |atom (σ r) j| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr hL_pos.le)
      _ = (L : ℝ)⁻¹ * ∑ r : Fin L, ∑ j : I, |atom (σ r) j| := by rw [Finset.sum_comm]
      _ = (L : ℝ)⁻¹ * ((L : ℝ) * R) := by
          simp_rw [hatom_l1]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = R := inv_mul_cancel_left₀ hL_pos.ne' R
  · intro x hx
    obtain ⟨p, hp₀, hp₁, hxeq⟩ := real_l1_convex_repr hR hx
    let v : Bool × I → m_idx → ℝ := fun q k ↦ (B.mulVec (atom q)) k
    have hv : ∀ q k, |v q k| ≤ K * R := fun ⟨b, j₀⟩ k ↦ by
      dsimp only [v, atom]
      have hmul : (B.mulVec (if b then -(Pi.single j₀ R) else Pi.single j₀ R)) k =
          if b then -(B k j₀ * R) else B k j₀ * R := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single j₀]
          · simp [Pi.single_eq_same]
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro hj; exact absurd (Finset.mem_univ j₀) hj
        · simp only [↓reduceIte, Pi.neg_apply, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single j₀]
          · simp [Pi.single_eq_same]
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro hj; exact absurd (Finset.mem_univ j₀) hj
      rw [hmul]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_pos hR]
        exact mul_le_mul_of_nonneg_right (hB k j₀) hR.le
      · simp only [↓reduceIte, abs_neg, abs_mul, abs_of_pos hR]
        exact mul_le_mul_of_nonneg_right (hB k j₀) hR.le
    have hBx : ∀ k : m_idx, (B.mulVec x) k = ∑ q : Bool × I, p q * v q k := fun k ↦ by
      conv_lhs => rw [hxeq]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    obtain ⟨σ, hσ⟩ := maurey_linf_approx_real (mul_pos hK hR) hL_ge v hv p hp₀ hp₁ (B.mulVec x) hBx
    let y : I → ℝ := (L : ℝ)⁻¹ • ∑ r : Fin L, atom (σ r)
    refine ⟨y, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [realRowMaxSeminorm_def, pi_norm_le_iff_of_nonneg hu.le]
    intro k
    have hdiff : (B.mulVec (x - y)) k =
        (B.mulVec x) k - (L : ℝ)⁻¹ * ∑ r : Fin L, v (σ r) k := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      congr 1
      dsimp only [y, v]
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
    rw [Real.norm_eq_abs, hdiff]
    refine (hσ k).trans ?_
    have hL_le : 2 * K ^ 2 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / u ^ 2 ≤ (L : ℝ) :=
      Nat.le_ceil _
    have hsq : (K * R * Real.sqrt (2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / (L : ℝ))) ^ 2 ≤
        u ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_ge
      rw [mul_div_assoc', div_le_iff₀ hL_pos]
      have h1 := (div_le_iff₀ (sq_pos_of_pos hu)).mp hL_le
      nlinarith
    calc K * R * Real.sqrt (2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / (L : ℝ))
        = Real.sqrt ((K * R *
            Real.sqrt (2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / (L : ℝ))) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hsq
      _ = u := Real.sqrt_sq hu.le

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h : Real.exp (1 / 2) < 2 := by
    have h1 := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    rw [abs_le] at h1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  simpa using Real.log_lt_log (Real.exp_pos (1 / 2)) h

private lemma coveringNumber_le_of_finset_cover {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {F : Finset X} (hFA : (F : Set X) ⊆ A) {u : ℝ} (hu : 0 ≤ u)
    (hcov : ∀ x ∈ A, ∃ y ∈ F, dist x y ≤ u) :
    (Metric.coveringNumber (Real.toNNReal u) A).toNat ≤ F.card := by
  have hnet : Metric.IsCover (Real.toNNReal u) A (F : Set X) := by
    intro x hx
    obtain ⟨y, hyF, hdist⟩ := hcov x hx
    refine ⟨y, hyF, ?_⟩
    change edist x y ≤ _
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.coe_toNNReal u hu] using hdist)
  exact ENat.toNat_le_of_le_natCast
    ((hnet.coveringNumber_le_encard hFA).trans (by rw [Set.encard_coe_eq_coe_finsetCard]))

private lemma externalCoveringNumber_le_of_finset_cover {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {F : Finset X} {u : ℝ} (hu : 0 ≤ u)
    (hcov : ∀ x ∈ A, ∃ y ∈ F, dist x y ≤ u) :
    (Metric.externalCoveringNumber (Real.toNNReal u) A).toNat ≤ F.card := by
  have hnet : Metric.IsCover (Real.toNNReal u) A (F : Set X) := by
    intro x hx
    obtain ⟨y, hyF, hdist⟩ := hcov x hx
    refine ⟨y, hyF, ?_⟩
    change edist x y ≤ _
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.coe_toNNReal u hu] using hdist)
  exact ENat.toNat_le_of_le_natCast
    ((hnet.externalCoveringNumber_le_encard).trans
      (by rw [Set.encard_coe_eq_coe_finsetCard]))

private lemma exists_internal_cover_of_external_half_real {m_idx I : Type*} [Fintype m_idx]
    [Fintype I] (B : Matrix m_idx I ℝ) {A : Set (I → ℝ)} {C : Finset (I → ℝ)} {u : ℝ}
    (hc : ∀ x ∈ A, ∃ z ∈ C, realRowMaxSeminorm B (x - z) ≤ u / 2) :
    ∃ F : Finset (I → ℝ), (F : Set (I → ℝ)) ⊆ A ∧ F.card ≤ C.card ∧
      ∀ x ∈ A, ∃ y ∈ F, realRowMaxSeminorm B (x - y) ≤ u := by
  classical
  let hit : Finset (I → ℝ) := C.filter fun z ↦ ∃ x ∈ A, realRowMaxSeminorm B (x - z) ≤ u / 2
  let rep : (I → ℝ) → (I → ℝ) := fun z ↦
    if h : ∃ x ∈ A, realRowMaxSeminorm B (x - z) ≤ u / 2 then Classical.choose h else 0
  refine ⟨hit.image rep, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hzh : ∃ x ∈ A, realRowMaxSeminorm B (x - z) ≤ u / 2 := (Finset.mem_filter.mp hz).2
    simpa [rep, hzh] using (Classical.choose_spec hzh).1
  · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  · intro x hx
    obtain ⟨z, hzC, hxz⟩ := hc x hx
    have hzh : ∃ x' ∈ A, realRowMaxSeminorm B (x' - z) ≤ u / 2 := ⟨x, hx, hxz⟩
    have hz_hit : z ∈ hit := Finset.mem_filter.mpr ⟨hzC, hzh⟩
    refine ⟨rep z, Finset.mem_image.mpr ⟨z, hz_hit, rfl⟩, ?_⟩
    have hrep : realRowMaxSeminorm B (rep z - z) ≤ u / 2 := by
      simpa [rep, hzh] using (Classical.choose_spec hzh).2
    have hsplit : x - rep z = (x - z) + (z - rep z) := by abel
    rw [hsplit]
    calc realRowMaxSeminorm B ((x - z) + (z - rep z))
        ≤ realRowMaxSeminorm B (x - z) + realRowMaxSeminorm B (z - rep z) :=
          realRowMaxSeminorm_add_le B _ _
      _ = realRowMaxSeminorm B (x - z) + realRowMaxSeminorm B (rep z - z) := by
          rw [realRowMaxSeminorm_sub_comm B z (rep z)]
      _ ≤ u / 2 + u / 2 := add_le_add hxz hrep
      _ = u := add_halves u

private lemma log_nat_le_maurey_real {m_idx I : Type*} [Fintype m_idx] [Nonempty m_idx]
    [Fintype I] [Nonempty I] {M v : ℝ} (hM : 0 < M) (hv0 : 0 < v) (hv : v ≤ M) {N : ℕ}
    (hN : N ≤ (2 * Fintype.card I) ^
      Nat.ceil (2 * M ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / v ^ 2)) :
    Real.log (N : ℝ) ≤
      4 * M ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) *
        Real.log (2 * (Fintype.card I : ℝ)) / v ^ 2 := by
  set L : ℕ := Nat.ceil (2 * M ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / v ^ 2)
  have h2m_ge : (2 : ℝ) ≤ 2 * (Fintype.card m_idx : ℝ) := by
    have : (1 : ℝ) ≤ Fintype.card m_idx := Nat.one_le_cast.mpr Fintype.card_pos; linarith
  have h2I_ge : (2 : ℝ) ≤ 2 * (Fintype.card I : ℝ) := by
    have : (1 : ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos; linarith
  have hlog2m : (1 / 2 : ℝ) < Real.log (2 * (Fintype.card m_idx : ℝ)) :=
    half_lt_log_two.trans_le (Real.log_le_log zero_lt_two h2m_ge)
  have hlog2I_nn : 0 ≤ Real.log (2 * (Fintype.card I : ℝ)) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · rw [Nat.cast_zero, Real.log_zero]
    have : 0 ≤ Real.log (2 * (Fintype.card m_idx : ℝ)) := by linarith
    positivity
  · have hN_real : (N : ℝ) ≤ ((2 * (Fintype.card I : ℝ)) ^ L) := by exact_mod_cast hN
    have hlog_N : Real.log (N : ℝ) ≤ (L : ℝ) * Real.log (2 * (Fintype.card I : ℝ)) := by
      calc Real.log (N : ℝ) ≤ Real.log ((2 * (Fintype.card I : ℝ)) ^ L) :=
            Real.log_le_log (Nat.cast_pos.mpr hNpos) hN_real
        _ = (L : ℝ) * Real.log (2 * (Fintype.card I : ℝ)) := Real.log_pow _ _
    have hratio : 1 ≤ M ^ 2 / v ^ 2 :=
      (one_le_div (sq_pos_of_pos hv0)).mpr (pow_le_pow_left₀ hv0.le hv 2)
    have hone_le : 1 ≤ 2 * M ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / v ^ 2 := by
      have h1 : 1 ≤ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) := by linarith
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ (M ^ 2 / v ^ 2) * (2 * Real.log (2 * (Fintype.card m_idx : ℝ))) :=
            mul_le_mul hratio h1 zero_le_one (by positivity)
        _ = 2 * M ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / v ^ 2 := by ring
    have hL_le : (L : ℝ) ≤ 4 * M ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / v ^ 2 := by
      have hceil : (L : ℝ) <
          2 * M ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / v ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hadd : 2 * M ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / v ^ 2 +
          2 * M ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / v ^ 2 =
          4 * M ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / v ^ 2 := by ring
      linarith
    refine hlog_N.trans ?_
    calc (L : ℝ) * Real.log (2 * (Fintype.card I : ℝ))
        ≤ (4 * M ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / v ^ 2) *
            Real.log (2 * (Fintype.card I : ℝ)) := mul_le_mul_of_nonneg_right hL_le hlog2I_nn
      _ = 4 * M ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) *
            Real.log (2 * (Fintype.card I : ℝ)) / v ^ 2 := by ring

/-- Logarithmic internal covering-number bound for the real $\ell_1$-ball $B_1^{\mathbb{R}}(R)$
under `realRowMaxSeminorm B` at scale $0 < u \le K R$. -/
theorem log_coveringNumber_realL1Ball_le {m_idx I : Type*} [Fintype m_idx] [Nonempty m_idx]
    [Fintype I] [Nonempty I] (B : Matrix m_idx I ℝ) {K R u : ℝ} (hK : 0 < K)
    (hB : ∀ k j, |B k j| ≤ K) (hR : 0 < R) (hu0 : 0 < u) (hu : u ≤ K * R) :
    Real.log ((Metric.coveringNumber (Real.toNNReal u)
        (toRealRowMaxSpace B '' realL1Ball I R)).toNat : ℝ) ≤
      4 * K ^ 2 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) *
        Real.log (2 * (Fintype.card I : ℝ)) / u ^ 2 := by
  classical
  obtain ⟨F, hFA, _, hFpow, hFcov⟩ := exists_maurey_cover_realL1Ball B hK hB hR hu0
  let F' : Finset (RealRowMaxSpace B) := F.image (toRealRowMaxSpace B)
  have hF'A : (F' : Set (RealRowMaxSpace B)) ⊆ toRealRowMaxSpace B '' realL1Ball I R := by
    intro y hy
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact ⟨x, hFA hxF, rfl⟩
  have hF'cov : ∀ y ∈ toRealRowMaxSpace B '' realL1Ball I R, ∃ z ∈ F', dist y z ≤ u := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hwF, hdist⟩ := hFcov x hx
    exact ⟨toRealRowMaxSpace B w, Finset.mem_image.mpr ⟨w, hwF, rfl⟩, hdist⟩
  have hcov_le : (Metric.coveringNumber (Real.toNNReal u)
      (toRealRowMaxSpace B '' realL1Ball I R)).toNat ≤
      (2 * Fintype.card I) ^
        Nat.ceil (2 * (K * R) ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / u ^ 2) := by
    have heq : 2 * K ^ 2 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / u ^ 2 =
        2 * (K * R) ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / u ^ 2 := by ring
    rw [← heq]
    exact (coveringNumber_le_of_finset_cover hF'A hu0.le hF'cov).trans
      (Finset.card_image_le.trans hFpow)
  have hbound := log_nat_le_maurey_real (m_idx := m_idx) (I := I) (mul_pos hK hR) hu0 hu hcov_le
  refine hbound.trans_eq ?_; ring

/-- Logarithmic internal covering-number bound for the weighted real $\ell_1$-ball
$B_{1, w}^{\mathbb{R}}(R)$ when $|B_{k, j}| \le w_j$ and $0 < u \le R$. -/
theorem log_coveringNumber_weightedRealL1Ball_le {m_idx I : Type*} [Fintype m_idx]
    [Nonempty m_idx] [Fintype I] [Nonempty I] (B : Matrix m_idx I ℝ) {w : I → ℝ}
    (hw : ∀ j, 0 < w j) (hB : ∀ k j, |B k j| ≤ w j) {R u : ℝ} (hR : 0 < R) (hu0 : 0 < u)
    (hu : u ≤ R) :
    Real.log ((Metric.coveringNumber (Real.toNNReal u)
        (toRealRowMaxSpace B '' weightedRealL1Ball w R)).toNat : ℝ) ≤
      4 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) *
        Real.log (2 * (Fintype.card I : ℝ)) / u ^ 2 := by
  classical
  let Btilde : Matrix m_idx I ℝ := Matrix.of fun k j ↦ B k j / w j
  have hBtilde : ∀ k j, |Btilde k j| ≤ 1 := fun k j ↦ by
    simp only [Btilde, Matrix.of_apply, abs_div, abs_of_pos (hw j)]
    exact (div_le_one (hw j)).mpr (hB k j)
  obtain ⟨F, hFA, _, hFpow, hFcov⟩ :=
    exists_maurey_cover_realL1Ball Btilde zero_lt_one hBtilde hR hu0
  let unscale : (I → ℝ) → (I → ℝ) := fun y j ↦ y j / w j
  let Fw : Finset (RealRowMaxSpace B) := F.image (fun y ↦ toRealRowMaxSpace B (unscale y))
  have hFw_sub : (Fw : Set (RealRowMaxSpace B)) ⊆
      toRealRowMaxSpace B '' weightedRealL1Ball w R := by
    intro z hz
    obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    refine ⟨unscale y, ?_, rfl⟩
    rw [mem_weightedRealL1Ball_iff]
    have hy := hFA hyF
    rw [mem_realL1Ball_iff] at hy
    refine (le_of_eq ?_).trans hy
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [unscale, abs_div, abs_of_pos (hw j), mul_div_cancel₀ _ (hw j).ne']
  have hFw_cov : ∀ z ∈ toRealRowMaxSpace B '' weightedRealL1Ball w R,
      ∃ q ∈ Fw, dist z q ≤ u := by
    rintro _ ⟨x, hx, rfl⟩
    let y : I → ℝ := fun j ↦ w j * x j
    have hy : y ∈ realL1Ball I R := by
      rw [mem_realL1Ball_iff]
      rw [mem_weightedRealL1Ball_iff] at hx
      refine (le_of_eq ?_).trans hx
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [y, abs_mul, abs_of_pos (hw j)]
    obtain ⟨y₀, hy₀F, hdist⟩ := hFcov y hy
    refine ⟨toRealRowMaxSpace B (unscale y₀),
      Finset.mem_image.mpr ⟨y₀, hy₀F, rfl⟩, ?_⟩
    rw [dist_toRealRowMaxSpace]
    have hmul_eq : B.mulVec (x - unscale y₀) = Btilde.mulVec (y - y₀) := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Btilde, Matrix.of_apply, y, unscale]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [(hw j).ne']
    rw [realRowMaxSeminorm_def, hmul_eq]
    exact hdist
  have hcov_le : (Metric.coveringNumber (Real.toNNReal u)
      (toRealRowMaxSpace B '' weightedRealL1Ball w R)).toNat ≤
      (2 * Fintype.card I) ^
        Nat.ceil (2 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / u ^ 2) := by
    have heq : 2 * 1 ^ 2 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / u ^ 2 =
        2 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / u ^ 2 := by ring
    rw [← heq]
    exact (coveringNumber_le_of_finset_cover hFw_sub hu0.le hFw_cov).trans
      (Finset.card_image_le.trans hFpow)
  exact log_nat_le_maurey_real (m_idx := m_idx) (I := I) hR hu0 hu hcov_le

/-- Internal covering-number bound for any subset $T \subseteq B_{1, w}^{\mathbb{R}}(R)$
(such as a weighted $\ell_1$--$\ell_2$ ball) at scale $0 < u \le 2 R$. -/
theorem log_coveringNumber_subset_weightedRealL1Ball_le {m_idx I : Type*} [Fintype m_idx]
    [Nonempty m_idx] [Fintype I] [Nonempty I] (B : Matrix m_idx I ℝ) {w : I → ℝ}
    (hw : ∀ j, 0 < w j) (hB : ∀ k j, |B k j| ≤ w j) {R u : ℝ} (hR : 0 < R) (hu0 : 0 < u)
    (hu : u ≤ 2 * R) {T : Set (I → ℝ)} (hT : T ⊆ weightedRealL1Ball w R) :
    Real.log ((Metric.coveringNumber (Real.toNNReal u)
        (toRealRowMaxSpace B '' T)).toNat : ℝ) ≤
      16 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) *
        Real.log (2 * (Fintype.card I : ℝ)) / u ^ 2 := by
  classical
  let Btilde : Matrix m_idx I ℝ := Matrix.of fun k j ↦ B k j / w j
  have hBtilde : ∀ k j, |Btilde k j| ≤ 1 := fun k j ↦ by
    simp only [Btilde, Matrix.of_apply, abs_div, abs_of_pos (hw j)]
    exact (div_le_one (hw j)).mpr (hB k j)
  obtain ⟨F0, _, _, hF0pow, hF0cov⟩ :=
    exists_maurey_cover_realL1Ball Btilde zero_lt_one hBtilde hR (half_pos hu0)
  let unscale : (I → ℝ) → (I → ℝ) := fun y j ↦ y j / w j
  let C : Finset (I → ℝ) := F0.image unscale
  have hCcov : ∀ x ∈ T, ∃ z ∈ C, realRowMaxSeminorm B (x - z) ≤ u / 2 := by
    intro x hxT
    have hx := hT hxT
    let y : I → ℝ := fun j ↦ w j * x j
    have hy : y ∈ realL1Ball I R := by
      rw [mem_realL1Ball_iff]
      rw [mem_weightedRealL1Ball_iff] at hx
      refine (le_of_eq ?_).trans hx
      exact Finset.sum_congr rfl fun j _ ↦ by simp [y, abs_mul, abs_of_pos (hw j)]
    obtain ⟨y₀, hy₀, hdist⟩ := hF0cov y hy
    refine ⟨unscale y₀, Finset.mem_image.mpr ⟨y₀, hy₀, rfl⟩, ?_⟩
    have hmul_eq : B.mulVec (x - unscale y₀) = Btilde.mulVec (y - y₀) := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Btilde, Matrix.of_apply, y, unscale]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [(hw j).ne']
    rw [realRowMaxSeminorm_def, hmul_eq]; exact hdist
  obtain ⟨F, hFT, hFC, hFcov⟩ := exists_internal_cover_of_external_half_real B hCcov
  let F' : Finset (RealRowMaxSpace B) := F.image (toRealRowMaxSpace B)
  have hF'T : (F' : Set (RealRowMaxSpace B)) ⊆ toRealRowMaxSpace B '' T := by
    intro z hz
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact ⟨x, hFT hxF, rfl⟩
  have hF'cov : ∀ z ∈ toRealRowMaxSpace B '' T, ∃ q ∈ F', dist z q ≤ u := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hyF, hdist⟩ := hFcov x hx
    exact ⟨toRealRowMaxSpace B y, Finset.mem_image.mpr ⟨y, hyF, rfl⟩, hdist⟩
  have hcov_le : (Metric.coveringNumber (Real.toNNReal u)
      (toRealRowMaxSpace B '' T)).toNat ≤
      (2 * Fintype.card I) ^
        Nat.ceil (2 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / (u / 2) ^ 2) := by
    have heq : 2 * 1 ^ 2 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / (u / 2) ^ 2 =
        2 * R ^ 2 * Real.log (2 * (Fintype.card m_idx : ℝ)) / (u / 2) ^ 2 := by ring
    rw [← heq]
    exact (coveringNumber_le_of_finset_cover hF'T hu0.le hF'cov).trans
      (Finset.card_image_le.trans (hFC.trans (Finset.card_image_le.trans hF0pow)))
  have hbound := log_nat_le_maurey_real (m_idx := m_idx) (I := I) hR (half_pos hu0)
    (by linarith) hcov_le
  refine hbound.trans_eq ?_; ring

private def complexMaureyAtom {I : Type*} [DecidableEq I] (M : ℝ) (q : Fin 4 × I) : I → ℂ :=
  match q.1 with
  | ⟨0, _⟩ => Pi.single q.2 (M : ℂ)
  | ⟨1, _⟩ => Pi.single q.2 (-(M : ℂ))
  | ⟨2, _⟩ => Pi.single q.2 ((M : ℂ) * Complex.I)
  | ⟨3, _⟩ => Pi.single q.2 (-((M : ℂ) * Complex.I))

private lemma complex_l1_convex_repr {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {R : ℝ} (hR : 0 < R) {x : I → ℂ} (hx : x ∈ complexL1Ball I R) :
    let M : ℝ := Real.sqrt 2 * R
    ∃ p : Fin 4 × I → ℝ, (∀ q, 0 ≤ p q) ∧ (∑ q : Fin 4 × I, p q = 1) ∧
      x = ∑ q : Fin 4 × I, (p q : ℂ) • complexMaureyAtom M q := by
  obtain ⟨j₀⟩ := ‹Nonempty I›
  set M : ℝ := Real.sqrt 2 * R
  have hM : 0 < M := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hR
  have hL1 : ∑ j : I, (|(x j).re| + |(x j).im|) ≤ M := by
    have hpt : ∀ j : I, |(x j).re| + |(x j).im| ≤ Real.sqrt 2 * ‖x j‖ := fun j ↦ by
      have hsq : (|(x j).re| + |(x j).im|) ^ 2 ≤ (Real.sqrt 2 * ‖x j‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two, Complex.sq_norm, Complex.normSq_apply]
        have h1 : |(x j).re| ^ 2 = (x j).re * (x j).re := by rw [sq_abs, sq]
        have h2 : |(x j).im| ^ 2 = (x j).im * (x j).im := by rw [sq_abs, sq]
        nlinarith [sq_nonneg (|(x j).re| - |(x j).im|)]
      calc |(x j).re| + |(x j).im|
          = Real.sqrt ((|(x j).re| + |(x j).im|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((Real.sqrt 2 * ‖x j‖) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * ‖x j‖ := Real.sqrt_sq (by positivity)
    calc ∑ j : I, (|(x j).re| + |(x j).im|)
        ≤ ∑ j : I, Real.sqrt 2 * ‖x j‖ := Finset.sum_le_sum fun j _ ↦ hpt j
      _ = Real.sqrt 2 * ∑ j : I, ‖x j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt 2 * R := mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
  set r : ℝ := M - ∑ j : I, (|(x j).re| + |(x j).im|)
  have hr : 0 ≤ r := sub_nonneg.mpr hL1
  let p : Fin 4 × I → ℝ := fun q ↦
    match q.1 with
    | ⟨0, _⟩ => max (x q.2).re 0 / M + if q.2 = j₀ then r / (2 * M) else 0
    | ⟨1, _⟩ => max (-(x q.2).re) 0 / M + if q.2 = j₀ then r / (2 * M) else 0
    | ⟨2, _⟩ => max (x q.2).im 0 / M
    | ⟨3, _⟩ => max (-(x q.2).im) 0 / M
  refine ⟨p, ?_, ?_, ?_⟩
  · intro ⟨k, j⟩
    fin_cases k <;> dsimp only [p]
    · split_ifs <;> positivity
    · split_ifs <;> positivity
    · exact div_nonneg (le_max_right _ _) hM.le
    · exact div_nonneg (le_max_right _ _) hM.le
  · rw [Fintype.sum_prod_type]
    have h4 : ∑ k : Fin 4, ∑ j : I, p (k, j) =
        ∑ j : I, (p (0, j) + p (1, j) + p (2, j) + p (3, j)) := by
      rw [Fin.sum_univ_four]
      simp only [← Finset.sum_add_distrib]
    rw [h4]
    have hcoord : ∀ j : I, p (0, j) + p (1, j) + p (2, j) + p (3, j) =
        (|(x j).re| + |(x j).im|) / M + if j = j₀ then r / M else 0 := fun j ↦ by
      dsimp only [p]
      have hre : max (x j).re 0 + max (-(x j).re) 0 = |(x j).re| := by
        rcases le_total 0 (x j).re with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
        · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
      have him : max (x j).im 0 + max (-(x j).im) 0 = |(x j).im| := by
        rcases le_total 0 (x j).im with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
        · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
      rcases eq_or_ne j j₀ with rfl | hij
      · simp only [↓reduceIte]; field_simp [hM.ne']; linarith
      · simp only [hij, ↓reduceIte]; field_simp [hM.ne']; linarith
    simp_rw [hcoord]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq' Finset.univ j₀]
    simp only [Finset.mem_univ, ↓reduceIte]
    dsimp only [r]
    field_simp [hM.ne']; ring
  · ext i
    rw [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
    have hs : ∀ (k : Fin 4) (c : ℂ),
        (∀ j : I, complexMaureyAtom M (k, j) = Pi.single j c) →
        ∑ j : I, ((p (k, j) : ℂ) • complexMaureyAtom M (k, j)) i = (p (k, i) : ℂ) * c := by
      intro k c hc
      simp_rw [hc]
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hs 0 (M : ℂ) (fun _ ↦ rfl), hs 1 (-(M : ℂ)) (fun _ ↦ rfl),
      hs 2 ((M : ℂ) * Complex.I) (fun _ ↦ rfl), hs 3 (-((M : ℂ) * Complex.I)) (fun _ ↦ rfl)]
    have hre : max (x i).re 0 - max (-(x i).re) 0 = (x i).re := by
      rcases le_total 0 (x i).re with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    have him : max (x i).im 0 - max (-(x i).im) 0 = (x i).im := by
      rcases le_total 0 (x i).im with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    apply Complex.ext
    · rcases eq_or_ne i j₀ with rfl | hij
      · simp [p, Complex.mul_re, Complex.mul_im]; field_simp [hM.ne']; linarith
      · simp [p, hij, Complex.mul_re, Complex.mul_im]; field_simp [hM.ne']; linarith
    · rcases eq_or_ne i j₀ with rfl | hij
      · simp [p, Complex.mul_re, Complex.mul_im]; field_simp [hM.ne']; linarith
      · simp [p, hij, Complex.mul_re, Complex.mul_im]; field_simp [hM.ne']; linarith

/-- **Maurey external covering bound for the complex $\ell_1$-ball** (Rudelson--Vershynin,
Lemma 3.9; Foucart--Rauhut, Lemma 12.28): constructs an external $u$-cover $F$ of
$B_1^{\mathbb{C}}(R)$ under `Matrix.rowMaxSeminorm B` with both unordered multiset bound
$|F| \le \binom{4 |I| + L - 1}{L}$ and $|F| \le (4 |I|)^L$ where
$L = \lceil 8 K^2 R^2 \log(4 |m_{\mathrm{idx}}|) / u^2 \rceil$. -/
theorem exists_maurey_cover_complexL1Ball {m_idx I : Type*} [Fintype m_idx] [Nonempty m_idx]
    [Fintype I] [Nonempty I] (B : Matrix m_idx I ℂ) {K R u : ℝ} (hK : 0 < K)
    (hB : ∀ k j, ‖B k j‖ ≤ K) (hR : 0 < R) (hu : 0 < u) :
    let L : ℕ := Nat.ceil (8 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2)
    ∃ F : Finset (I → ℂ),
      F.card ≤ Nat.choose (4 * Fintype.card I + L - 1) L ∧
      F.card ≤ (4 * Fintype.card I) ^ L ∧
      ∀ x ∈ complexL1Ball I R, ∃ y ∈ F, Matrix.rowMaxSeminorm B (x - y) ≤ u := by
  classical
  set L : ℕ := Nat.ceil (8 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2)
  have h4m_ge : (4 : ℝ) ≤ 4 * (Fintype.card m_idx : ℝ) := by
    have : (1 : ℝ) ≤ Fintype.card m_idx := Nat.one_le_cast.mpr Fintype.card_pos; linarith
  have hlog_pos : 0 < Real.log (4 * (Fintype.card m_idx : ℝ)) := Real.log_pos (by linarith)
  have hL_ge : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  set M : ℝ := Real.sqrt 2 * R
  have hM : 0 < M := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hR
  let atom : Fin 4 × I → (I → ℂ) := complexMaureyAtom M
  let F : Finset (I → ℂ) :=
    (Finset.univ : Finset (Fin L → Fin 4 × I)).image fun σ ↦ (L : ℝ)⁻¹ • ∑ r : Fin L, atom (σ r)
  have hcard := maureySymNet_card_le atom L
  have hcard_J : Fintype.card (Fin 4 × I) = 4 * Fintype.card I := by simp
  rw [hcard_J] at hcard
  refine ⟨F, hcard.1, hcard.2, ?_⟩
  intro x hx
  obtain ⟨p, hp₀, hp₁, hxeq⟩ := complex_l1_convex_repr hR hx
  let v : Fin 4 × I → m_idx → ℂ := fun q k ↦ (B.mulVec (atom q)) k
  have hv : ∀ q k, ‖v q k‖ ≤ K * M := fun ⟨c, j₀⟩ k ↦ by
    dsimp only [v, atom, complexMaureyAtom]
    have hmul : ∀ z : ℂ, (B.mulVec (Pi.single j₀ z)) k = B k j₀ * z := fun z ↦ by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j₀]
      · simp [Pi.single_eq_same]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    fin_cases c <;> simp only [hmul, norm_mul, norm_neg, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg hM.le]
    all_goals exact mul_le_mul_of_nonneg_right (hB k j₀) hM.le
  have hBx : ∀ k : m_idx, (B.mulVec x) k = ∑ q : Fin 4 × I, (p q : ℂ) * v q k := fun k ↦ by
    conv_lhs => rw [hxeq]
    have hlin : B.mulVec (∑ q : Fin 4 × I, (p q : ℂ) • atom q) =
        ∑ q : Fin 4 × I, (p q : ℂ) • B.mulVec (atom q) := by
      ext k'
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin, Finset.sum_apply]
    simp [v]
  obtain ⟨σ, hσ⟩ := maurey_linf_approx_complex (mul_pos hK hM) hL_ge v hv p hp₀ hp₁ (B.mulVec x) hBx
  let y : I → ℂ := (L : ℝ)⁻¹ • ∑ r : Fin L, atom (σ r)
  refine ⟨y, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩, ?_⟩
  rw [Matrix.rowMaxSeminorm_def, pi_norm_le_iff_of_nonneg hu.le]
  intro k
  have hdiff : (B.mulVec (x - y)) k =
      (B.mulVec x) k - ((L : ℝ)⁻¹ : ℂ) * ∑ r : Fin L, v (σ r) k := by
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    congr 1
    have hsmul : y = ((L : ℝ)⁻¹ : ℂ) • ∑ r : Fin L, atom (σ r) := by
      ext j; simp [y, Complex.real_smul]
    rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, v]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hdiff]
  refine (hσ k).trans ?_
  have hL_le : 8 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 ≤ (L : ℝ) :=
    Nat.le_ceil _
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_ge
  have hsq : (2 * (K * M) * Real.sqrt (Real.log (4 * (Fintype.card m_idx : ℝ)) / (L : ℝ))) ^ 2 ≤
      u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hM2 : M ^ 2 = 2 * R ^ 2 := by
      dsimp only [M]; rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [mul_pow, mul_pow, hM2, mul_div_assoc', div_le_iff₀ hL_pos]
    have h1 := (div_le_iff₀ (sq_pos_of_pos hu)).mp hL_le
    nlinarith
  calc 2 * (K * M) * Real.sqrt (Real.log (4 * (Fintype.card m_idx : ℝ)) / (L : ℝ))
      = Real.sqrt ((2 * (K * M) *
          Real.sqrt (Real.log (4 * (Fintype.card m_idx : ℝ)) / (L : ℝ))) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hsq
    _ = u := Real.sqrt_sq hu.le

/-- Logarithmic external covering-number bound for the complex $\ell_1$-ball
$B_1^{\mathbb{C}}(R)$ under `Matrix.rowMaxSeminorm B` at scale $0 < u \le K R$. -/
theorem log_externalCoveringNumber_complexL1Ball_le {m_idx I : Type*} [Fintype m_idx]
    [Nonempty m_idx] [Fintype I] [Nonempty I] (B : Matrix m_idx I ℂ) {K R u : ℝ} (hK : 0 < K)
    (hB : ∀ k j, ‖B k j‖ ≤ K) (hR : 0 < R) (hu0 : 0 < u) (hu : u ≤ K * R) :
    Real.log ((Metric.externalCoveringNumber (Real.toNNReal u)
        (toComplexRowMaxSpace B '' complexL1Ball I R)).toNat : ℝ) ≤
      9 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) *
        Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 := by
  classical
  obtain ⟨F, _, hFpow, hFcov⟩ := exists_maurey_cover_complexL1Ball B hK hB hR hu0
  set L : ℕ := Nat.ceil (8 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2)
  let F' : Finset (ComplexRowMaxSpace B) := F.image (toComplexRowMaxSpace B)
  have hF'cov : ∀ y ∈ toComplexRowMaxSpace B '' complexL1Ball I R, ∃ z ∈ F', dist y z ≤ u := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hwF, hdist⟩ := hFcov x hx
    exact ⟨toComplexRowMaxSpace B w, Finset.mem_image.mpr ⟨w, hwF, rfl⟩, hdist⟩
  have hcov_le : (Metric.externalCoveringNumber (Real.toNNReal u)
      (toComplexRowMaxSpace B '' complexL1Ball I R)).toNat ≤ (4 * Fintype.card I) ^ L :=
    (externalCoveringNumber_le_of_finset_cover hu0.le hF'cov).trans
      (Finset.card_image_le.trans hFpow)
  set N : ℕ := (Metric.externalCoveringNumber (Real.toNNReal u)
    (toComplexRowMaxSpace B '' complexL1Ball I R)).toNat
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · rw [hN0, Nat.cast_zero, Real.log_zero]
    have h4m : (1 : ℝ) ≤ 4 * (Fintype.card m_idx : ℝ) := by
      have : (1 : ℝ) ≤ Fintype.card m_idx := Nat.one_le_cast.mpr Fintype.card_pos; linarith
    have h4I : (1 : ℝ) ≤ 4 * (Fintype.card I : ℝ) := by
      have : (1 : ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos; linarith
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg h4m))
      (Real.log_nonneg h4I)) (sq_nonneg u)
  · have hN_real : (N : ℝ) ≤ ((4 * (Fintype.card I : ℝ)) ^ L) := by exact_mod_cast hcov_le
    have hlog_N : Real.log (N : ℝ) ≤ (L : ℝ) * Real.log (4 * (Fintype.card I : ℝ)) := by
      calc Real.log (N : ℝ) ≤ Real.log ((4 * (Fintype.card I : ℝ)) ^ L) :=
            Real.log_le_log (Nat.cast_pos.mpr hNpos) hN_real
        _ = (L : ℝ) * Real.log (4 * (Fintype.card I : ℝ)) := Real.log_pow _ _
    have h4m_ge : (4 : ℝ) ≤ 4 * (Fintype.card m_idx : ℝ) := by
      have : (1 : ℝ) ≤ Fintype.card m_idx := Nat.one_le_cast.mpr Fintype.card_pos; linarith
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [half_lt_log_two]
    have hlog4m : (1 : ℝ) < Real.log (4 * (Fintype.card m_idx : ℝ)) :=
      hlog4.trans_le (Real.log_le_log (by norm_num) h4m_ge)
    have hratio : 1 ≤ K ^ 2 * R ^ 2 / u ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hu0)]
      have : u ^ 2 ≤ (K * R) ^ 2 := pow_le_pow_left₀ hu0.le hu 2
      linarith [show (K * R) ^ 2 = K ^ 2 * R ^ 2 by ring]
    have hone_le : 1 ≤ K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ (K ^ 2 * R ^ 2 / u ^ 2) * Real.log (4 * (Fintype.card m_idx : ℝ)) :=
            mul_le_mul hratio hlog4m.le zero_le_one (by positivity)
        _ = K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 := by ring
    have hL_le : (L : ℝ) ≤
        9 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 := by
      have hceil : (L : ℝ) <
          8 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hadd : 8 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 +
          K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 =
          9 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 := by ring
      linarith
    have hlog4I_nn : 0 ≤ Real.log (4 * (Fintype.card I : ℝ)) := by
      have : (1 : ℝ) ≤ 4 * (Fintype.card I : ℝ) := by
        have : (1 : ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos; linarith
      exact Real.log_nonneg this
    refine hlog_N.trans ?_
    calc (L : ℝ) * Real.log (4 * (Fintype.card I : ℝ))
        ≤ (9 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2) *
            Real.log (4 * (Fintype.card I : ℝ)) := mul_le_mul_of_nonneg_right hL_le hlog4I_nn
      _ = 9 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) *
            Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 := by ring

/-- Logarithmic internal covering-number bound for any subset $T \subseteq B_1^{\mathbb{C}}(R)$
(in particular $D_{s, I}$ with $R = \sqrt{s}$) at scale $0 < u \le 2 K R$. -/
theorem log_coveringNumber_subset_complexL1Ball_le {m_idx I : Type*} [Fintype m_idx]
    [Nonempty m_idx] [Fintype I] [Nonempty I] (B : Matrix m_idx I ℂ) {K R u : ℝ} (hK : 0 < K)
    (hB : ∀ k j, ‖B k j‖ ≤ K) (hR : 0 < R) (hu0 : 0 < u) (hu : u ≤ 2 * K * R)
    {T : Set (I → ℂ)} (hT : T ⊆ complexL1Ball I R) :
    Real.log ((Metric.coveringNumber (Real.toNNReal u)
        (toComplexRowMaxSpace B '' T)).toNat : ℝ) ≤
      36 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) *
        Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 := by
  classical
  obtain ⟨C, _, hCpow, hCcov⟩ := exists_maurey_cover_complexL1Ball B hK hB hR (half_pos hu0)
  set L : ℕ :=
    Nat.ceil (8 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / (u / 2) ^ 2)
  obtain ⟨F, hFT, hFC, hFcov⟩ :=
    Matrix.exists_internal_cover_of_external_half B hu0.le fun x hx ↦ hCcov x (hT hx)
  let F' : Finset (ComplexRowMaxSpace B) := F.image (toComplexRowMaxSpace B)
  have hF'T : (F' : Set (ComplexRowMaxSpace B)) ⊆ toComplexRowMaxSpace B '' T := by
    intro z hz
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact ⟨x, hFT hxF, rfl⟩
  have hF'cov : ∀ z ∈ toComplexRowMaxSpace B '' T, ∃ q ∈ F', dist z q ≤ u := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hyF, hdist⟩ := hFcov x hx
    exact ⟨toComplexRowMaxSpace B y, Finset.mem_image.mpr ⟨y, hyF, rfl⟩, hdist⟩
  have hcov_le : (Metric.coveringNumber (Real.toNNReal u)
      (toComplexRowMaxSpace B '' T)).toNat ≤ (4 * Fintype.card I) ^ L :=
    (coveringNumber_le_of_finset_cover hF'T hu0.le hF'cov).trans
      (Finset.card_image_le.trans (hFC.trans hCpow))
  set N : ℕ := (Metric.coveringNumber (Real.toNNReal u) (toComplexRowMaxSpace B '' T)).toNat
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · rw [hN0, Nat.cast_zero, Real.log_zero]
    have h4m : (1 : ℝ) ≤ 4 * (Fintype.card m_idx : ℝ) := by
      have : (1 : ℝ) ≤ Fintype.card m_idx := Nat.one_le_cast.mpr Fintype.card_pos; linarith
    have h4I : (1 : ℝ) ≤ 4 * (Fintype.card I : ℝ) := by
      have : (1 : ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos; linarith
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg h4m))
      (Real.log_nonneg h4I)) (sq_nonneg u)
  · have hN_real : (N : ℝ) ≤ ((4 * (Fintype.card I : ℝ)) ^ L) := by exact_mod_cast hcov_le
    have hlog_N : Real.log (N : ℝ) ≤ (L : ℝ) * Real.log (4 * (Fintype.card I : ℝ)) := by
      calc Real.log (N : ℝ) ≤ Real.log ((4 * (Fintype.card I : ℝ)) ^ L) :=
            Real.log_le_log (Nat.cast_pos.mpr hNpos) hN_real
        _ = (L : ℝ) * Real.log (4 * (Fintype.card I : ℝ)) := Real.log_pow _ _
    have h4m_ge : (4 : ℝ) ≤ 4 * (Fintype.card m_idx : ℝ) := by
      have : (1 : ℝ) ≤ Fintype.card m_idx := Nat.one_le_cast.mpr Fintype.card_pos; linarith
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [half_lt_log_two]
    have hlog4m : (1 : ℝ) < Real.log (4 * (Fintype.card m_idx : ℝ)) :=
      hlog4.trans_le (Real.log_le_log (by norm_num) h4m_ge)
    have hratio : 1 ≤ 4 * K ^ 2 * R ^ 2 / u ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hu0)]
      have : u ^ 2 ≤ (2 * K * R) ^ 2 := pow_le_pow_left₀ hu0.le hu 2
      linarith [show (2 * K * R) ^ 2 = 4 * K ^ 2 * R ^ 2 by ring]
    have hone_le : 1 ≤ 4 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ (4 * K ^ 2 * R ^ 2 / u ^ 2) * Real.log (4 * (Fintype.card m_idx : ℝ)) :=
            mul_le_mul hratio hlog4m.le zero_le_one (by positivity)
        _ = 4 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 := by ring
    have hL_le : (L : ℝ) ≤
        36 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 := by
      have hceil : (L : ℝ) <
          8 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / (u / 2) ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have heq : 8 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / (u / 2) ^ 2 =
          32 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 := by ring
      have hadd : 32 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 +
          4 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 =
          36 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2 := by ring
      linarith
    have hlog4I_nn : 0 ≤ Real.log (4 * (Fintype.card I : ℝ)) := by
      have : (1 : ℝ) ≤ 4 * (Fintype.card I : ℝ) := by
        have : (1 : ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos; linarith
      exact Real.log_nonneg this
    refine hlog_N.trans ?_
    calc (L : ℝ) * Real.log (4 * (Fintype.card I : ℝ))
        ≤ (36 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2) *
            Real.log (4 * (Fintype.card I : ℝ)) := mul_le_mul_of_nonneg_right hL_le hlog4I_nn
      _ = 36 * K ^ 2 * R ^ 2 * Real.log (4 * (Fintype.card m_idx : ℝ)) *
            Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 := by ring

end MaureyL1Covering

/-! ### 4. Non-Vacuity Check (Private) -/

section Checks

private example :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k j, |B k j| ≤ 1) ∧
      Real.log ((Metric.coveringNumber (Real.toNNReal (1 / 2))
        (toRealRowMaxSpace B '' realL1Ball (Fin 2) 1)).toNat : ℝ) ≤
        4 * 1 ^ 2 * 1 ^ 2 * Real.log (2 * (Fintype.card (Fin 2) : ℝ)) *
          Real.log (2 * (Fintype.card (Fin 2) : ℝ)) / (1 / 2) ^ 2 := by
  refine ⟨1, fun k j ↦ by fin_cases k <;> fin_cases j <;> simp, ?_⟩
  exact log_coveringNumber_realL1Ball_le (1 : Matrix (Fin 2) (Fin 2) ℝ) zero_lt_one
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp) zero_lt_one (by norm_num) (by norm_num)

end Checks

end PaperLib.Statistics.HighDimensional.BoundedRiesz

