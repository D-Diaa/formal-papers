/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

/-!
# Möbius Curvature Invariants and Structure Equations

This module develops (under standard Lean axioms) the algebraic and differential theory of Möbius
curvature invariants for umbilic-free hypersurfaces in $\mathbb{S}^{n+1}$ (or conformally
immersed in $\mathbb{R}^{n+1}$), including the Möbius factor $\rho$, Möbius principal curvatures
$b_i$, Lorentzian Möbius position vectors $Y$, Möbius form coefficients $C_i$, explicit
invariants for cones and logarithmic spiral cylinders, and the algebraic structure-equation
vanishing theorems.

## Main declarations

* `PaperLib.Geometry.Mobius.meanCurvature`, `PaperLib.Geometry.Mobius.tracelessCurvatureSq`,
  `PaperLib.Geometry.Mobius.mobiusFactor`, `PaperLib.Geometry.Mobius.mobiusPrincipalCurvature`,
  `PaperLib.Geometry.Mobius.mobiusPositionVec`,
  `PaperLib.Geometry.Mobius.mobiusPositionVecEuclidean`:
  mean curvature, traceless second fundamental form norm squared, Möbius factor $\rho$, normalized
  Möbius principal curvatures $b_i$ (scale- and shift-invariant, sum zero, sum of squares
  $(n-1)/n$), and light-cone position vectors in $\mathbb{R} \times V$ and
  $\mathbb{R} \times L^2(\mathbb{R} \times F)$.
* `PaperLib.Geometry.Mobius.mobiusFormCoeff`,
  `PaperLib.Geometry.Mobius.conePrincipalCurvatures`,
  `PaperLib.Geometry.Mobius.conePrincipalCurvatures_mobiusPrincipalCurvature`,
  `PaperLib.Geometry.Mobius.cone_mobiusFormCoeff_radial_eq_zero`,
  `PaperLib.Geometry.Mobius.logSpiralCurvature`,
  `PaperLib.Geometry.Mobius.logSpiralPrincipalCurvatures`,
  `PaperLib.Geometry.Mobius.logSpiral_curvature_unit_deriv`,
  `PaperLib.Geometry.Mobius.logSpiral_mobiusFormCoeff_tangent`,
  `PaperLib.Geometry.Mobius.logSpiral_mobiusFormCoeff_cylinder`:
  the Möbius form formula $C_i$, scaling invariance and radial vanishing of $C_i$ for cones, and
  explicit Möbius invariants for logarithmic spiral cylinders (exhibiting $C_0 = c \ne 0$ in the
  $r = 2$ case).
* `PaperLib.Geometry.Mobius.mobiusForm_eq_zero_of_multiplicity_ge_two`,
  `PaperLib.Geometry.Mobius.mobiusForm_eq_zero_of_all_multiple`,
  `PaperLib.Geometry.Mobius.covDeriv_principal_diag_eq_mobiusForm`,
  `PaperLib.Geometry.Mobius.blaschke_offdiag_formula`,
  `PaperLib.Geometry.Mobius.sectionalCurvature_formula`,
  `PaperLib.Geometry.Mobius.gauss_sectionalCurvature_diag`,
  `PaperLib.Geometry.Mobius.two_mul_b1_eq_add_of_diag_blaschke`,
  `PaperLib.Geometry.Mobius.mobiusForm_eq_zero_of_diag_blaschke_three_distinct`,
  `PaperLib.Geometry.Mobius.ricci_diff_cancellation_identity`:
  vanishing of $C_j$ for principal curvatures of multiplicity $\ge 2$, covariant derivative and
  Blaschke/sectional-curvature formulas, the $r \ge 3$ diagonal-Blaschke vanishing theorem, and the
  exact Ricci-difference algebraic cancellation identity.

## References

* Changping Wang, "Moebius geometry of submanifolds in Sn", Manuscripta Math. 96 (1998), no. 4,
  517–534, DOI: 10.1007/s002290050080.
* Udo Hertrich-Jeromin, *Introduction to Möbius Differential Geometry*, Cambridge University Press,
  2003, DOI: 10.1017/cbo9780511546693.
* Thomas E. Cecil, *Lie Sphere Geometry*, Springer, 1992, DOI: 10.1007/978-1-4757-4096-7.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace PaperLib.Geometry.Mobius

/-! ### Section 1: Möbius Factor, Principal Curvatures, and Position Vector -/

section Invariants

/-- The **mean curvature** $H = \frac{1}{n} \sum_{i=1}^n k_i$ of a tuple of principal curvatures
`k : Fin n → ℝ`. Returns `0` when `n = 0`. -/
def meanCurvature {n : ℕ} (k : Fin n → ℝ) : ℝ :=
  (∑ i, k i) / n

/-- Definitional unfolding of `PaperLib.Geometry.Mobius.meanCurvature`. -/
lemma meanCurvature_def {n : ℕ} (k : Fin n → ℝ) : meanCurvature k = (∑ i, k i) / n := by rfl

/-- Mean curvature of a constant curvature tuple on a nonempty index set. -/
lemma meanCurvature_const {n : ℕ} (hn : n ≠ 0) (c : ℝ) :
    meanCurvature (fun _ : Fin n ↦ c) = c := by
  rw [meanCurvature_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn]

/-- Mean curvature scales linearly under scalar multiplication of principal curvatures. -/
lemma meanCurvature_smul {n : ℕ} (c : ℝ) (k : Fin n → ℝ) :
    meanCurvature (fun i ↦ c * k i) = c * meanCurvature k := by
  simp only [meanCurvature_def, ← Finset.mul_sum]; ring

/-- Mean curvature shifts additively under a constant shift when `n ≠ 0`. -/
lemma meanCurvature_add_const {n : ℕ} (hn : n ≠ 0) (k : Fin n → ℝ) (c : ℝ) :
    meanCurvature (fun i ↦ k i + c) = meanCurvature k + c := by
  rw [meanCurvature_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    meanCurvature_def]
  field_simp [Nat.cast_ne_zero.mpr hn]

/-- The **traceless curvature norm squared** $\sum_{i=1}^n (k_i - H)^2$. -/
def tracelessCurvatureSq {n : ℕ} (k : Fin n → ℝ) : ℝ :=
  ∑ i, (k i - meanCurvature k) ^ 2

/-- Definitional unfolding of `PaperLib.Geometry.Mobius.tracelessCurvatureSq`. -/
lemma tracelessCurvatureSq_def {n : ℕ} (k : Fin n → ℝ) :
    tracelessCurvatureSq k = ∑ i, (k i - meanCurvature k) ^ 2 := by rfl

/-- The traceless curvature norm squared is always nonnegative. -/
lemma tracelessCurvatureSq_nonneg {n : ℕ} (k : Fin n → ℝ) : 0 ≤ tracelessCurvatureSq k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_eq_nat_mul_meanCurvature {n : ℕ} (k : Fin n → ℝ) :
    ∑ i, k i = (n : ℝ) * meanCurvature k := by
  by_cases hn : n = 0
  · subst hn; simp [meanCurvature_def]
  · rw [meanCurvature_def]; field_simp [Nat.cast_ne_zero.mpr hn]

/-- Expansion $\sum_{i=1}^n (k_i - H)^2 = \sum_{i=1}^n k_i^2 - n H^2$. -/
lemma tracelessCurvatureSq_eq_sum_sq_sub {n : ℕ} (k : Fin n → ℝ) :
    tracelessCurvatureSq k = (∑ i, k i ^ 2) - n * meanCurvature k ^ 2 := by
  rw [tracelessCurvatureSq_def]
  have h1 : ∑ i : Fin n, (k i - meanCurvature k) ^ 2 =
      ∑ i : Fin n, (k i ^ 2 - 2 * meanCurvature k * k i + meanCurvature k ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_eq_nat_mul_meanCurvature k, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- The traceless curvature norm squared vanishes if and only if all principal curvatures are
equal (umbilic). -/
lemma tracelessCurvatureSq_eq_zero_iff {n : ℕ} (k : Fin n → ℝ) :
    tracelessCurvatureSq k = 0 ↔ ∀ i j : Fin n, k i = k j := by
  rw [tracelessCurvatureSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h i j
    have hi : k i - meanCurvature k = 0 := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    have hj : k j - meanCurvature k = 0 := sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
    linarith
  · intro h i _
    have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp i.pos
    have hconst : k = fun _ ↦ k i := funext fun j ↦ h j i
    have hH : meanCurvature k = k i := by rw [hconst]; exact meanCurvature_const hn (k i)
    rw [hH, sub_self, sq_eq_zero_iff]

/-- Scaling law $\mathrm{tracelessCurvatureSq}(c k) = c^2 \mathrm{tracelessCurvatureSq}(k)$. -/
lemma tracelessCurvatureSq_smul {n : ℕ} (c : ℝ) (k : Fin n → ℝ) :
    tracelessCurvatureSq (fun i ↦ c * k i) = c ^ 2 * tracelessCurvatureSq k := by
  simp only [tracelessCurvatureSq_def, meanCurvature_smul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Translation invariance of the traceless curvature norm squared. -/
lemma tracelessCurvatureSq_add_const {n : ℕ} (k : Fin n → ℝ) (c : ℝ) :
    tracelessCurvatureSq (fun i ↦ k i + c) = tracelessCurvatureSq k := by
  by_cases hn : n = 0
  · subst hn; simp [tracelessCurvatureSq_def]
  · simp only [tracelessCurvatureSq_def, meanCurvature_add_const hn]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The **Möbius factor** $\rho = \sqrt{\frac{n}{n-1} \sum_{i=1}^n (k_i - H)^2}$ for a tuple of
principal curvatures `k : Fin n → ℝ`. -/
def mobiusFactor {n : ℕ} (k : Fin n → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) / ((n : ℝ) - 1) * tracelessCurvatureSq k)

/-- Definitional unfolding of `PaperLib.Geometry.Mobius.mobiusFactor`. -/
lemma mobiusFactor_def {n : ℕ} (k : Fin n → ℝ) :
    mobiusFactor k = Real.sqrt ((n : ℝ) / ((n : ℝ) - 1) * tracelessCurvatureSq k) := by rfl

/-- The Möbius factor is always nonnegative. -/
lemma mobiusFactor_nonneg {n : ℕ} (k : Fin n → ℝ) : 0 ≤ mobiusFactor k := Real.sqrt_nonneg _

private lemma nat_div_sub_one_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) / ((n : ℝ) - 1) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  exact div_pos (by linarith) (by linarith)

/-- Exact square $\rho^2 = \frac{n}{n-1} \sum_{i=1}^n (k_i - H)^2$ when `2 ≤ n`. -/
lemma mobiusFactor_sq {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℝ) :
    mobiusFactor k ^ 2 = (n : ℝ) / ((n : ℝ) - 1) * tracelessCurvatureSq k := by
  rw [mobiusFactor_def, Real.sq_sqrt]
  exact mul_nonneg (nat_div_sub_one_pos hn).le (tracelessCurvatureSq_nonneg k)

/-- For `2 ≤ n`, the Möbius factor is positive if and only if `k` is non-umbilic
(`∃ i j, k i ≠ k j`). -/
lemma mobiusFactor_pos_iff {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℝ) :
    0 < mobiusFactor k ↔ ∃ i j : Fin n, k i ≠ k j := by
  rw [mobiusFactor_def, Real.sqrt_pos]
  have hpos := nat_div_sub_one_pos hn
  constructor
  · intro h
    have htr : 0 < tracelessCurvatureSq k := (mul_pos_iff_of_pos_left hpos).mp h
    by_contra hnot; push Not at hnot
    linarith [(tracelessCurvatureSq_eq_zero_iff k).mpr hnot]
  · intro ⟨i, j, hij⟩
    have hne : tracelessCurvatureSq k ≠ 0 :=
      fun h0 ↦ hij ((tracelessCurvatureSq_eq_zero_iff k).mp h0 i j)
    exact mul_pos hpos (lt_of_le_of_ne (tracelessCurvatureSq_nonneg k) hne.symm)

/-- Homogeneous scaling law $\rho(c k) = |c| \rho(k)$. -/
lemma mobiusFactor_smul {n : ℕ} (c : ℝ) (k : Fin n → ℝ) :
    mobiusFactor (fun i ↦ c * k i) = |c| * mobiusFactor k := by
  rw [mobiusFactor_def, tracelessCurvatureSq_smul, mobiusFactor_def,
    show (n : ℝ) / ((n : ℝ) - 1) * (c ^ 2 * tracelessCurvatureSq k) =
      c ^ 2 * ((n : ℝ) / ((n : ℝ) - 1) * tracelessCurvatureSq k) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Shift invariance $\rho(k + c) = \rho(k)$. -/
lemma mobiusFactor_add_const {n : ℕ} (k : Fin n → ℝ) (c : ℝ) :
    mobiusFactor (fun i ↦ k i + c) = mobiusFactor k := by
  rw [mobiusFactor_def, tracelessCurvatureSq_add_const, mobiusFactor_def]

/-- The `i`-th **Möbius principal curvature** $b_i = (k_i - H) / \rho$. -/
def mobiusPrincipalCurvature {n : ℕ} (k : Fin n → ℝ) (i : Fin n) : ℝ :=
  (k i - meanCurvature k) / mobiusFactor k

/-- Definitional unfolding of `PaperLib.Geometry.Mobius.mobiusPrincipalCurvature`. -/
lemma mobiusPrincipalCurvature_def {n : ℕ} (k : Fin n → ℝ) (i : Fin n) :
    mobiusPrincipalCurvature k i = (k i - meanCurvature k) / mobiusFactor k := by rfl

/-- The Möbius principal curvatures have trace zero: $\sum_{i=1}^n b_i = 0$. -/
lemma sum_mobiusPrincipalCurvature_eq_zero {n : ℕ} (k : Fin n → ℝ) :
    ∑ i, mobiusPrincipalCurvature k i = 0 := by
  simp only [mobiusPrincipalCurvature_def, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sum_eq_nat_mul_meanCurvature, sub_self,
    zero_div]

/-- For `2 ≤ n` and non-umbilic `k`, the squared norm satisfies
$\sum_{i=1}^n b_i^2 = \frac{n-1}{n}$. -/
lemma sum_sq_mobiusPrincipalCurvature {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℝ}
    (hk : ∃ i j : Fin n, k i ≠ k j) :
    ∑ i, mobiusPrincipalCurvature k i ^ 2 = ((n : ℝ) - 1) / (n : ℝ) := by
  simp only [mobiusPrincipalCurvature_def, div_pow, ← Finset.sum_div]
  rw [← tracelessCurvatureSq_def, mobiusFactor_sq hn k]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  obtain ⟨i, j, hij⟩ := hk
  have htr : tracelessCurvatureSq k ≠ 0 :=
    fun h0 ↦ hij ((tracelessCurvatureSq_eq_zero_iff k).mp h0 i j)
  field_simp [hn0, hn1, htr]

/-- Positive scaling invariance of Möbius principal curvatures. -/
lemma mobiusPrincipalCurvature_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (k : Fin n → ℝ)
    (i : Fin n) :
    mobiusPrincipalCurvature (fun j ↦ c * k j) i = mobiusPrincipalCurvature k i := by
  rw [mobiusPrincipalCurvature_def, meanCurvature_smul, mobiusFactor_smul, abs_of_pos hc,
    mobiusPrincipalCurvature_def]
  by_cases hρ : mobiusFactor k = 0
  · simp [hρ]
  · field_simp [hc.ne', hρ]

/-- Shift invariance of Möbius principal curvatures. -/
lemma mobiusPrincipalCurvature_add_const {n : ℕ} (k : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    mobiusPrincipalCurvature (fun j ↦ k j + c) i = mobiusPrincipalCurvature k i := by
  by_cases hn : n = 0
  · exact Fin.elim0 (hn ▸ i)
  · rw [mobiusPrincipalCurvature_def, meanCurvature_add_const hn, mobiusFactor_add_const,
      mobiusPrincipalCurvature_def]
    ring_nf

/-- For `2 ≤ n` and non-umbilic `k`, `b_i = b_j ↔ k_i = k_j`. -/
lemma mobiusPrincipalCurvature_eq_iff {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℝ}
    (hk : ∃ l m : Fin n, k l ≠ k m) (i j : Fin n) :
    mobiusPrincipalCurvature k i = mobiusPrincipalCurvature k j ↔ k i = k j := by
  have hρ : mobiusFactor k ≠ 0 := ((mobiusFactor_pos_iff hn k).mpr hk).ne'
  simp only [mobiusPrincipalCurvature_def]
  exact ⟨fun h ↦ by have h' := congrArg (· * mobiusFactor k) h; simp [hρ] at h'; linarith,
    fun h ↦ by rw [h]⟩

/-- The **Möbius position vector** $Y = \rho(1, x) \in \mathbb{R} \times V$ of a hypersurface point
$x \in \mathbb{S}^{n+1} \subset V$ with Möbius factor $\rho$. -/
def mobiusPositionVec {V : Type*} [SMul ℝ V] (ρ : ℝ) (x : V) : ℝ × V := (ρ, ρ • x)

/-- Definitional unfolding of `PaperLib.Geometry.Mobius.mobiusPositionVec`. -/
lemma mobiusPositionVec_def {V : Type*} [SMul ℝ V] (ρ : ℝ) (x : V) :
    mobiusPositionVec ρ x = (ρ, ρ • x) := by rfl

/-- Time coordinate `(mobiusPositionVec ρ x).1 = ρ`. -/
@[simp]
lemma mobiusPositionVec_fst {V : Type*} [SMul ℝ V] (ρ : ℝ) (x : V) :
    (mobiusPositionVec ρ x).1 = ρ := by rfl

/-- Spatial coordinate `(mobiusPositionVec ρ x).2 = ρ • x`. -/
@[simp]
lemma mobiusPositionVec_snd {V : Type*} [SMul ℝ V] (ρ : ℝ) (x : V) :
    (mobiusPositionVec ρ x).2 = ρ • x := by rfl

/-- On the unit sphere `‖x‖ = 1`, `mobiusPositionVec ρ x` is null for `TauCeti.lorentzForm`. -/
lemma mobiusPositionVec_lorentzForm_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ} {x : E} (hx : ‖x‖ = 1) :
    TauCeti.lorentzForm (mobiusPositionVec ρ x) (mobiusPositionVec ρ x) = 0 := by
  simp only [TauCeti.lorentzForm_apply, mobiusPositionVec_fst, mobiusPositionVec_snd,
    inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, hx, one_pow,
    mul_one]
  ring

/-- The **Euclidean Möbius position vector**
$Y(x) = \rho \left(\frac{1 + \|x\|^2}{2}, \frac{1 - \|x\|^2}{2}, x\right) \in
\mathbb{R} \times L^2(\mathbb{R} \times F)$ for an immersion into Euclidean space $F$. -/
def mobiusPositionVecEuclidean {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ρ : ℝ) (x : F) : ℝ × WithLp 2 (ℝ × F) :=
  (ρ * (1 + ‖x‖ ^ 2) / 2, WithLp.toLp 2 (ρ * (1 - ‖x‖ ^ 2) / 2, ρ • x))

/-- Definitional unfolding of `PaperLib.Geometry.Mobius.mobiusPositionVecEuclidean`. -/
lemma mobiusPositionVecEuclidean_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ρ : ℝ) (x : F) :
    mobiusPositionVecEuclidean ρ x =
      (ρ * (1 + ‖x‖ ^ 2) / 2, WithLp.toLp 2 (ρ * (1 - ‖x‖ ^ 2) / 2, ρ • x)) := by rfl

/-- Time coordinate `(mobiusPositionVecEuclidean ρ x).1 = ρ * (1 + ‖x‖ ^ 2) / 2`. -/
@[simp]
lemma mobiusPositionVecEuclidean_fst {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ρ : ℝ) (x : F) :
    (mobiusPositionVecEuclidean ρ x).1 = ρ * (1 + ‖x‖ ^ 2) / 2 := by rfl

/-- Spatial coordinate `(mobiusPositionVecEuclidean ρ x).2`. -/
@[simp]
lemma mobiusPositionVecEuclidean_snd {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ρ : ℝ) (x : F) :
    (mobiusPositionVecEuclidean ρ x).2 =
      WithLp.toLp 2 (ρ * (1 - ‖x‖ ^ 2) / 2, ρ • x) := by rfl

/-- Every Euclidean Möbius position vector lies on the null cone of `TauCeti.lorentzForm`. -/
lemma mobiusPositionVecEuclidean_lorentzForm_self {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (ρ : ℝ) (x : F) :
    TauCeti.lorentzForm (mobiusPositionVecEuclidean ρ x)
      (mobiusPositionVecEuclidean ρ x) = 0 := by
  simp only [TauCeti.lorentzForm_apply, mobiusPositionVecEuclidean_fst,
    mobiusPositionVecEuclidean_snd, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, sq_abs, norm_smul, mul_pow]
  ring

/-- When `0 < ρ`, the time coordinate of `mobiusPositionVecEuclidean ρ x` is positive, so it
belongs to the positive light cone. -/
lemma mobiusPositionVecEuclidean_fst_pos {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {ρ : ℝ} (hρ : 0 < ρ) (x : F) :
    0 < (mobiusPositionVecEuclidean ρ x).1 := by
  rw [mobiusPositionVecEuclidean_fst]
  positivity

end Invariants

/-! ### Section 2: Möbius Form Formula, Cone and Logarithmic Spiral Cylinder Invariants -/

section ConeAndSpiral

/-- The **Möbius form coefficient** $C_i = -\rho^{-2}\bigl(e_i(H) + (k_i - H) e_i(\ln \rho)\bigr)
= -\rho^{-2}\bigl(dH + (k - H) d\rho / \rho\bigr)$. -/
def mobiusFormCoeff (ρ H k dH dρ : ℝ) : ℝ := -ρ⁻¹ ^ 2 * (dH + (k - H) * dρ / ρ)

/-- Definitional unfolding of `PaperLib.Geometry.Mobius.mobiusFormCoeff`. -/
lemma mobiusFormCoeff_def (ρ H k dH dρ : ℝ) :
    mobiusFormCoeff ρ H k dH dρ = -ρ⁻¹ ^ 2 * (dH + (k - H) * dρ / ρ) := by rfl

/-- `mobiusFormCoeff` vanishes when both `dH` and `dρ` are zero. -/
@[simp]
lemma mobiusFormCoeff_zero_zero (ρ H k : ℝ) : mobiusFormCoeff ρ H k 0 0 = 0 := by
  simp [mobiusFormCoeff_def]

/-- Totalized value of `mobiusFormCoeff` at `ρ = 0`. -/
@[simp]
lemma mobiusFormCoeff_zero_left (H k dH dρ : ℝ) : mobiusFormCoeff 0 H k dH dρ = 0 := by
  simp [mobiusFormCoeff_def]

/-- Linearity of `mobiusFormCoeff` under negating `(dH, dρ)`. -/
@[simp]
lemma mobiusFormCoeff_neg_derivs (ρ H k dH dρ : ℝ) :
    mobiusFormCoeff ρ H k (-dH) (-dρ) = -mobiusFormCoeff ρ H k dH dρ := by
  simp only [mobiusFormCoeff_def]; ring

/-- When both $H$ and $\rho$ have zero derivative along a principal direction, `mobiusFormCoeff`
vanishes. -/
lemma mobiusFormCoeff_eq_zero_of_const {ρ H k dH dρ : ℝ} (hdH : dH = 0) (hdρ : dρ = 0) :
    mobiusFormCoeff ρ H k dH dρ = 0 := by
  subst hdH; subst hdρ; exact mobiusFormCoeff_zero_zero ρ H k

/-- Radial cone vanishing identity: when $k = 0$, $dH = c H$, and $d\rho = c \rho$ with
$\rho \ne 0$, the Möbius form coefficient vanishes. -/
lemma mobiusFormCoeff_eq_zero_of_proportional {ρ H k dH dρ c : ℝ}
    (hdH : dH = c * H) (hdρ : dρ = c * ρ) (hk : k = 0) (hρ : ρ ≠ 0) :
    mobiusFormCoeff ρ H k dH dρ = 0 := by
  rw [mobiusFormCoeff_def, hdH, hdρ, hk]; field_simp [hρ]; ring

/-- Principal curvatures $(k_1/t, \dots, k_m/t, 0, \dots, 0)$ of a cone over an $m$-dimensional
hypersurface in $\mathbb{S}^{m+1}$ inside $\mathbb{R}^{n+1}$ at radial parameter $t$. -/
def conePrincipalCurvatures {n m : ℕ} (t : ℝ) (ktilde : Fin m → ℝ) :
    Fin n → ℝ :=
  fun i ↦ if h : i.1 < m then ktilde ⟨i.1, h⟩ / t else 0

/-- Definitional unfolding of `PaperLib.Geometry.Mobius.conePrincipalCurvatures`. -/
lemma conePrincipalCurvatures_def {n m : ℕ} (t : ℝ) (ktilde : Fin m → ℝ) :
    conePrincipalCurvatures (n := n) t ktilde =
      fun i ↦ if h : i.1 < m then ktilde ⟨i.1, h⟩ / t else 0 := by rfl

/-- Pointwise evaluation of `conePrincipalCurvatures`. -/
@[simp]
lemma conePrincipalCurvatures_apply {n m : ℕ} (t : ℝ) (ktilde : Fin m → ℝ)
    (i : Fin n) :
    conePrincipalCurvatures t ktilde i =
      if h : i.1 < m then ktilde ⟨i.1, h⟩ / t else 0 := by rfl

private lemma conePrincipalCurvatures_eq_smul {n m : ℕ} (t : ℝ)
    (ktilde : Fin m → ℝ) :
    conePrincipalCurvatures (n := n) t ktilde =
      fun i ↦ t⁻¹ * conePrincipalCurvatures (n := n) 1 ktilde i := by
  ext i; by_cases h : i.1 < m <;> simp [h, div_eq_inv_mul]

/-- Mean curvature of a cone scales as $t^{-1}$. -/
lemma conePrincipalCurvatures_meanCurvature {n m : ℕ} (t : ℝ)
    (ktilde : Fin m → ℝ) :
    meanCurvature (conePrincipalCurvatures (n := n) t ktilde) =
      t⁻¹ * meanCurvature (conePrincipalCurvatures (n := n) 1 ktilde) := by
  rw [conePrincipalCurvatures_eq_smul]; exact meanCurvature_smul t⁻¹ _

/-- Möbius factor of a cone scales as $t^{-1}$ for $t > 0$. -/
lemma conePrincipalCurvatures_mobiusFactor {n m : ℕ} {t : ℝ} (ht : 0 < t)
    (ktilde : Fin m → ℝ) :
    mobiusFactor (conePrincipalCurvatures (n := n) t ktilde) =
      t⁻¹ * mobiusFactor (conePrincipalCurvatures (n := n) 1 ktilde) := by
  rw [conePrincipalCurvatures_eq_smul, mobiusFactor_smul, abs_of_pos (inv_pos.mpr ht)]

/-- Möbius principal curvatures of a cone are independent of the radial parameter $t > 0$. -/
lemma conePrincipalCurvatures_mobiusPrincipalCurvature {n m : ℕ} {t : ℝ}
    (ht : 0 < t) (ktilde : Fin m → ℝ) (i : Fin n) :
    mobiusPrincipalCurvature (conePrincipalCurvatures t ktilde) i =
      mobiusPrincipalCurvature (conePrincipalCurvatures 1 ktilde) i := by
  rw [conePrincipalCurvatures_eq_smul]; exact mobiusPrincipalCurvature_smul_pos (inv_pos.mpr ht) _ i

/-- Along the radial direction of a cone ($k = 0$, $dH = -H/t$, $d\rho = -\rho/t$), the Möbius
form vanishes identically. -/
lemma cone_mobiusFormCoeff_radial_eq_zero {ρ H t : ℝ} (hρ : ρ ≠ 0) :
    mobiusFormCoeff ρ H 0 (-H / t) (-ρ / t) = 0 :=
  mobiusFormCoeff_eq_zero_of_proportional (c := -t⁻¹) (by ring) (by ring) rfl hρ

/-- Principal curvature $\kappa(s) = \bigl(\sqrt{c^2 + 1} \, e^{cs}\bigr)^{-1}$ of the planar
logarithmic spiral $\gamma(s) = (e^{cs} \cos s, e^{cs} \sin s)$. -/
def logSpiralCurvature (c s : ℝ) : ℝ := (Real.sqrt (c ^ 2 + 1) * Real.exp (c * s))⁻¹

/-- Definitional unfolding of `PaperLib.Geometry.Mobius.logSpiralCurvature`. -/
lemma logSpiralCurvature_def (c s : ℝ) :
    logSpiralCurvature c s = (Real.sqrt (c ^ 2 + 1) * Real.exp (c * s))⁻¹ := by rfl

/-- The curvature of a logarithmic spiral is strictly positive everywhere. -/
lemma logSpiralCurvature_pos (c s : ℝ) : 0 < logSpiralCurvature c s := by
  rw [logSpiralCurvature_def]
  positivity

/-- Principal curvature tuple $(\kappa, 0, \dots, 0)$ of a logarithmic spiral cylinder in
$\mathbb{R}^{n+1}$. -/
def logSpiralPrincipalCurvatures {n : ℕ} (κ : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.1 = 0 then κ else 0

/-- Definitional unfolding of `PaperLib.Geometry.Mobius.logSpiralPrincipalCurvatures`. -/
lemma logSpiralPrincipalCurvatures_def {n : ℕ} (κ : ℝ) :
    logSpiralPrincipalCurvatures (n := n) κ = fun i ↦ if i.1 = 0 then κ else 0 := by rfl

/-- Index `0` curvature of `logSpiralPrincipalCurvatures κ` equals `κ`. -/
@[simp]
lemma logSpiralPrincipalCurvatures_zero {n : ℕ} (hn : 0 < n) (κ : ℝ) :
    logSpiralPrincipalCurvatures κ ⟨0, hn⟩ = κ := by simp [logSpiralPrincipalCurvatures_def]

/-- Nonzero cylinder directions (`0 < i.1`) have zero principal curvature. -/
@[simp]
lemma logSpiralPrincipalCurvatures_of_pos {n : ℕ} (κ : ℝ) {i : Fin n}
    (hi : 0 < i.1) :
    logSpiralPrincipalCurvatures κ i = 0 := by simp [logSpiralPrincipalCurvatures_def, hi.ne']

/-- Mean curvature of a logarithmic spiral cylinder equals $\kappa / n$. -/
lemma logSpiral_meanCurvature {n : ℕ} (hn : 0 < n) (κ : ℝ) :
    meanCurvature (logSpiralPrincipalCurvatures (n := n) κ) = κ / n := by
  rw [meanCurvature_def]
  have hsum : ∑ i : Fin n, logSpiralPrincipalCurvatures κ i = κ := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · exact logSpiralPrincipalCurvatures_zero hn κ
    · intro i _ hi
      simp [logSpiralPrincipalCurvatures_def, show i.1 ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]
    · intro hmem; exact (hmem (Finset.mem_univ (⟨0, hn⟩ : Fin n))).elim
  rw [hsum]

/-- Traceless curvature norm squared of a logarithmic spiral cylinder equals
$\frac{n - 1}{n} \kappa^2$. -/
lemma logSpiral_tracelessCurvatureSq {n : ℕ} (hn : 0 < n) (κ : ℝ) :
    tracelessCurvatureSq (logSpiralPrincipalCurvatures (n := n) κ) =
      ((n : ℝ) - 1) / (n : ℝ) * κ ^ 2 := by
  rw [tracelessCurvatureSq_eq_sum_sq_sub, logSpiral_meanCurvature hn]
  have hsum : ∑ i : Fin n, logSpiralPrincipalCurvatures κ i ^ 2 = κ ^ 2 := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro i _ hi
      simp [logSpiralPrincipalCurvatures_def, show i.1 ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]
    · intro hmem; exact (hmem (Finset.mem_univ (⟨0, hn⟩ : Fin n))).elim
  rw [hsum]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- For `2 ≤ n` and `0 ≤ κ`, the Möbius factor of a logarithmic spiral cylinder equals `κ`.
-/
lemma logSpiral_mobiusFactor {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ) :
    mobiusFactor (logSpiralPrincipalCurvatures (n := n) κ) = κ := by
  rw [mobiusFactor_def, logSpiral_tracelessCurvatureSq (by omega : 0 < n)]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  rw [show (n : ℝ) / ((n : ℝ) - 1) * (((n : ℝ) - 1) / (n : ℝ) * κ ^ 2) = κ ^ 2 by
    field_simp [hn0, hn1], Real.sqrt_sq hκ]

/-- The unique simple Möbius principal curvature of a logarithmic spiral cylinder is $(n-1)/n$. -/
lemma logSpiral_mobiusPrincipalCurvature_zero {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ) :
    mobiusPrincipalCurvature (logSpiralPrincipalCurvatures (n := n) κ)
      ⟨0, by omega⟩ = ((n : ℝ) - 1) / (n : ℝ) := by
  rw [mobiusPrincipalCurvature_def, logSpiralPrincipalCurvatures_zero,
    logSpiral_meanCurvature (by omega : 0 < n), logSpiral_mobiusFactor hn hκ.le]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0, hκ.ne']

/-- The multiple Möbius principal curvatures of a logarithmic spiral cylinder all equal
$-1/n$. -/
lemma logSpiral_mobiusPrincipalCurvature_pos {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    {i : Fin n} (hi : 0 < i.1) :
    mobiusPrincipalCurvature (logSpiralPrincipalCurvatures κ) i =
      -1 / (n : ℝ) := by
  rw [mobiusPrincipalCurvature_def, logSpiralPrincipalCurvatures_of_pos κ hi,
    logSpiral_meanCurvature (by omega : 0 < n), logSpiral_mobiusFactor hn hκ.le]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0, hκ.ne']; ring

private lemma logSpiral_hasDerivAt_curvature (c s : ℝ) :
    HasDerivAt (logSpiralCurvature c) (-c * logSpiralCurvature c s) s := by
  have hfun :
      logSpiralCurvature c = fun t ↦ (Real.sqrt (c ^ 2 + 1))⁻¹ * Real.exp (-c * t) := by
    ext t; rw [logSpiralCurvature_def, mul_inv, ← Real.exp_neg, neg_mul]
  have hexp : HasDerivAt (fun t ↦ Real.exp (-c * t)) (Real.exp (-c * s) * (-c)) s :=
    (by simpa using (hasDerivAt_id s).const_mul (-c) : HasDerivAt (fun t ↦ -c * t) (-c) s).exp
  rw [hfun]
  exact (hexp.const_mul (Real.sqrt (c ^ 2 + 1))⁻¹).congr_deriv (by dsimp only; ring)

/-- Unit-speed derivative formula along the spiral curve: dividing $d\kappa / ds$ by the
arc-length element $\sqrt{c^2 + 1} e^{cs}$ gives $-c \kappa(s)^2$. -/
lemma logSpiral_curvature_unit_deriv (c s : ℝ) :
    deriv (logSpiralCurvature c) s / (Real.sqrt (c ^ 2 + 1) * Real.exp (c * s)) =
      -c * logSpiralCurvature c s ^ 2 := by
  rw [(logSpiral_hasDerivAt_curvature c s).deriv, logSpiralCurvature_def]
  have hsqrt : Real.sqrt (c ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt, Real.exp_ne_zero (c * s)]

/-- Along the spiral tangent direction of a logarithmic spiral cylinder, the Möbius form
coefficient equals the spiral constant `c`. -/
lemma logSpiral_mobiusFormCoeff_tangent {n : ℕ} {κ c : ℝ} (hκ : κ ≠ 0)
    (hn : (n : ℝ) ≠ 0) :
    mobiusFormCoeff κ (κ / n) κ (-c * κ ^ 2 / n) (-c * κ ^ 2) = c := by
  rw [mobiusFormCoeff_def]; field_simp [hκ, hn]; ring

/-- Along the flat Euclidean cylinder directions of a logarithmic spiral cylinder, the Möbius form
coefficient vanishes. -/
lemma logSpiral_mobiusFormCoeff_cylinder (n : ℕ) (κ : ℝ) :
    mobiusFormCoeff κ (κ / n) 0 0 0 = 0 := mobiusFormCoeff_zero_zero κ (κ / n) 0

end ConeAndSpiral

/-! ### Section 3: Möbius Structure Equations and Algebraic Vanishing Theorems -/

section StructureEquations

/-- If a principal curvature has multiplicity at least `2` (`i ≠ j` with `b i = b j`), then the
Codazzi-type symmetry and block vanishing force the Möbius form component `C j` to vanish. -/
theorem mobiusForm_eq_zero_of_multiplicity_ge_two {n : ℕ}
    (b C : Fin n → ℝ) (B : Fin n → Fin n → Fin n → ℝ)
    (hcod : ∀ i j k, B i j k - B i k j = (if i = j then C k else 0) - (if i = k then C j else 0))
    (hblock : ∀ i j k, b i = b j → B i j k = 0)
    {i j : Fin n} (hij : i ≠ j) (hb : b i = b j) :
    C j = 0 := by
  have h1 := hcod i i j
  have h2 := hblock i i j rfl
  have h3 := hblock i j i hb
  simp only [↓reduceIte, hij, sub_zero] at h1
  linarith

/-- If every Möbius principal curvature has multiplicity at least `2`, then the entire Möbius form
vanishes (`∀ i, C i = 0`). -/
theorem mobiusForm_eq_zero_of_all_multiple {n : ℕ}
    (b C : Fin n → ℝ) (B : Fin n → Fin n → Fin n → ℝ)
    (hcod : ∀ i j k, B i j k - B i k j = (if i = j then C k else 0) - (if i = k then C j else 0))
    (hblock : ∀ i j k, b i = b j → B i j k = 0)
    (hmult : ∀ i, ∃ j, j ≠ i ∧ b j = b i) :
    ∀ i, C i = 0 := by
  intro i; obtain ⟨j, hji, hbj⟩ := hmult i
  exact mobiusForm_eq_zero_of_multiplicity_ge_two b C B hcod hblock hji hbj

/-- When `b i ≠ b j`, the covariant derivative entry `B j i j` equals `-C i`. -/
theorem covDeriv_principal_diag_eq_mobiusForm {n : ℕ}
    (b C : Fin n → ℝ) (B : Fin n → Fin n → Fin n → ℝ)
    (hcod : ∀ i j k, B i j k - B i k j = (if i = j then C k else 0) - (if i = k then C j else 0))
    (hblock : ∀ i j k, b i = b j → B i j k = 0)
    {i j : Fin n} (hb : b i ≠ b j) :
    B j i j = -C i := by
  have hne : j ≠ i := fun h ↦ hb (h ▸ rfl)
  have h1 := hcod j j i
  have h2 := hblock j j i rfl
  simp only [↓reduceIte, hne, sub_zero] at h1
  linarith

private lemma filter_ne_eq_union_eq {n : ℕ} (b : Fin n → ℝ) (i j : Fin n) :
    Finset.univ.filter (fun k ↦ b k ≠ b i) =
      Finset.univ.filter (fun k ↦ b k ≠ b i ∧ b k ≠ b j) ∪
        Finset.univ.filter (fun k ↦ b k ≠ b i ∧ b k = b j) := by
  ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private lemma disjoint_filter_ne_eq {n : ℕ} (b : Fin n → ℝ) (i j : Fin n) :
    Disjoint (Finset.univ.filter (fun k ↦ b k ≠ b i ∧ b k ≠ b j))
      (Finset.univ.filter (fun k ↦ b k ≠ b i ∧ b k = b j)) := by
  rw [Finset.disjoint_filter]; intro k _ h1 h2; exact h1.2 h2.2

/-- Off-diagonal Blaschke tensor formula for `b i ≠ b j`, derived from the integrability condition
for `C_{i,j} - C_{j,i}` together with the Codazzi symmetry and block vanishing of `B`. -/
theorem blaschke_offdiag_formula {n : ℕ}
    (b C : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (B : Fin n → Fin n → Fin n → ℝ)
    (hAsymm : ∀ i j, A i j = A j i)
    (hcod : ∀ i j k, B i j k - B i k j = (if i = j then C k else 0) - (if i = k then C j else 0))
    (hblock : ∀ i j k, b i = b j → B i j k = 0)
    (hequa2 : ∀ i j,
      (∑ k ∈ Finset.univ.filter (fun k ↦ b k ≠ b i), C k * B k i j / (b k - b i)) -
      (∑ k ∈ Finset.univ.filter (fun k ↦ b k ≠ b j), C k * B k j i / (b k - b j)) =
        b i * A i j - b j * A j i)
    {i j : Fin n} (hb : b i ≠ b j) :
    A i j =
      (∑ k ∈ Finset.univ.filter (fun k ↦ b k ≠ b i ∧ b k ≠ b j),
        C k * B k i j / ((b k - b i) * (b k - b j))) +
        2 * C i * C j / (b i - b j) ^ 2 := by
  set s := Finset.univ.filter (fun k ↦ b k ≠ b i ∧ b k ≠ b j)
  have hne : b i - b j ≠ 0 := sub_ne_zero.mpr hb
  have hne' : b j - b i ≠ 0 := sub_ne_zero.mpr hb.symm
  have hBji := covDeriv_principal_diag_eq_mobiusForm b C B hcod hblock hb
  have hBij := covDeriv_principal_diag_eq_mobiusForm b C B hcod hblock hb.symm
  have hsum1 : ∑ k ∈ Finset.univ.filter (fun k ↦ b k ≠ b i), C k * B k i j / (b k - b i) =
      (∑ k ∈ s, C k * B k i j / (b k - b i)) + C i * C j / (b i - b j) := by
    rw [filter_ne_eq_union_eq b i j, Finset.sum_union (disjoint_filter_ne_eq b i j)]
    congr 1; rw [Finset.sum_eq_single j]
    · rw [hBji]; field_simp [hne, hne']; ring
    · intro k hk hkj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [mobiusForm_eq_zero_of_multiplicity_ge_two b C B hcod hblock hkj.symm hk.2.symm]
    · intro hjmem; exfalso; apply hjmem; simp [hb.symm]
  have hs_symm : s = Finset.univ.filter (fun k ↦ b k ≠ b j ∧ b k ≠ b i) := by
    ext k; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hsum2 : ∑ k ∈ Finset.univ.filter (fun k ↦ b k ≠ b j), C k * B k j i / (b k - b j) =
      (∑ k ∈ s, C k * B k i j / (b k - b j)) - C i * C j / (b i - b j) := by
    rw [filter_ne_eq_union_eq b j i, Finset.sum_union (disjoint_filter_ne_eq b j i), ← hs_symm]
    have hcongr :
        ∑ k ∈ s, C k * B k j i / (b k - b j) = ∑ k ∈ s, C k * B k i j / (b k - b j) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hBk := hcod k i j
      simp only [show k ≠ i from fun h ↦ hk.1 (h ▸ rfl),
        show k ≠ j from fun h ↦ hk.2 (h ▸ rfl), ↓reduceIte, sub_zero] at hBk
      rw [show B k j i = B k i j by linarith]
    rw [hcongr]; congr 1; rw [Finset.sum_eq_single i]
    · rw [hBij]; field_simp [hne]
    · intro k hk hki; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [mobiusForm_eq_zero_of_multiplicity_ge_two b C B hcod hblock hki.symm hk.2.symm]
    · intro himem; exfalso; apply himem; simp [hb]
  have hdiff := hequa2 i j
  rw [hsum1, hsum2, hAsymm j i] at hdiff
  have hsum_diff :
      (∑ k ∈ s, C k * B k i j / (b k - b i)) - (∑ k ∈ s, C k * B k i j / (b k - b j)) =
      (b i - b j) * ∑ k ∈ s, C k * B k i j / ((b k - b i) * (b k - b j)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    field_simp [sub_ne_zero.mpr hk.1, sub_ne_zero.mpr hk.2]; ring
  have heq : (b i - b j) * A i j =
      (b i - b j) * ((∑ k ∈ s, C k * B k i j / ((b k - b i) * (b k - b j))) +
        2 * C i * C j / (b i - b j) ^ 2) := by
    calc
      (b i - b j) * A i j = b i * A i j - b j * A i j := by ring
      _ = ((∑ k ∈ s, C k * B k i j / (b k - b i)) -
            (∑ k ∈ s, C k * B k i j / (b k - b j))) +
            2 * (C i * C j / (b i - b j)) := by linarith
      _ = (b i - b j) * ((∑ k ∈ s, C k * B k i j / ((b k - b i) * (b k - b j))) +
            2 * C i * C j / (b i - b j) ^ 2) := by
            rw [hsum_diff]; field_simp [hne]
  exact mul_left_cancel₀ hne heq

/-- Sectional curvature formula $R_{ijij}$ for `b i ≠ b j`, derived from the Ricci identity
$(b_i - b_j) R_{ijij} = B_{ij,ij} - B_{ij,ji}$. -/
theorem sectionalCurvature_formula {n : ℕ}
    (b C : Fin n → ℝ) (B : Fin n → Fin n → Fin n → ℝ) {i j : Fin n} (Rijij : ℝ)
    (hb : b i ≠ b j)
    (hricci : (b i - b j) * Rijij =
      ((∑ m ∈ Finset.univ.filter (fun m ↦ b m ≠ b i ∧ b m ≠ b j),
        2 * B i j m ^ 2 / (b m - b i)) +
       (∑ m ∈ Finset.univ.filter (fun m ↦ b m ≠ b i ∧ b m ≠ b j),
        C m ^ 2 / (b m - b j)) + C i ^ 2 / (b j - b i)) -
      ((∑ m ∈ Finset.univ.filter (fun m ↦ b m ≠ b i ∧ b m ≠ b j),
        2 * B i j m ^ 2 / (b m - b j)) +
       (∑ m ∈ Finset.univ.filter (fun m ↦ b m ≠ b i ∧ b m ≠ b j),
        C m ^ 2 / (b m - b i)) + C j ^ 2 / (b i - b j))) :
    Rijij =
      (∑ m ∈ Finset.univ.filter (fun m ↦ b m ≠ b i ∧ b m ≠ b j),
        (2 * B i j m ^ 2 - C m ^ 2) / ((b m - b i) * (b m - b j))) -
        (C i ^ 2 + C j ^ 2) / (b i - b j) ^ 2 := by
  set s := Finset.univ.filter (fun m ↦ b m ≠ b i ∧ b m ≠ b j)
  have hne : b i - b j ≠ 0 := sub_ne_zero.mpr hb
  have hne' : b j - b i ≠ 0 := sub_ne_zero.mpr hb.symm
  have hsum_diff :
      ((∑ m ∈ s, 2 * B i j m ^ 2 / (b m - b i)) -
        (∑ m ∈ s, 2 * B i j m ^ 2 / (b m - b j))) +
      ((∑ m ∈ s, C m ^ 2 / (b m - b j)) - (∑ m ∈ s, C m ^ 2 / (b m - b i))) =
      (b i - b j) * ∑ m ∈ s, (2 * B i j m ^ 2 - C m ^ 2) / ((b m - b i) * (b m - b j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    field_simp [sub_ne_zero.mpr hm.1, sub_ne_zero.mpr hm.2]; ring
  have htail : C i ^ 2 / (b j - b i) - C j ^ 2 / (b i - b j) =
      (b i - b j) * (-((C i ^ 2 + C j ^ 2) / (b i - b j) ^ 2)) := by
    field_simp [hne, hne']; ring
  have heq : (b i - b j) * Rijij =
      (b i - b j) * ((∑ m ∈ s, (2 * B i j m ^ 2 - C m ^ 2) / ((b m - b i) * (b m - b j))) -
        (C i ^ 2 + C j ^ 2) / (b i - b j) ^ 2) := by
    have hricci' : (b i - b j) * Rijij =
        (((∑ m ∈ s, 2 * B i j m ^ 2 / (b m - b i)) -
          (∑ m ∈ s, 2 * B i j m ^ 2 / (b m - b j))) +
         ((∑ m ∈ s, C m ^ 2 / (b m - b j)) - (∑ m ∈ s, C m ^ 2 / (b m - b i)))) +
        (C i ^ 2 / (b j - b i) - C j ^ 2 / (b i - b j)) := by linarith [hricci]
    rw [hricci', hsum_diff, htail]; ring
  exact mul_left_cancel₀ hne heq

/-- Evaluation of the Gauss equation for diagonal Möbius second fundamental form
$B_{ij} = b_i \delta_{ij}$: for `i ≠ j`, $R_{ijij} = b_i b_j + A_{ii} + A_{jj}$. -/
lemma gauss_sectionalCurvature_diag {n : ℕ} (b : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    ((if i = i then b i else 0) * (if j = j then b j else 0) -
      (if i = j then b i else 0) * (if j = i then b j else 0) +
      (if i = i then A j j else 0) + (if j = j then A i i else 0) -
      (if i = j then A j i else 0) - (if j = i then A i j else 0)) =
      b i * b j + A i i + A j j := by
  simp only [↓reduceIte, hij, hij.symm]; ring

private lemma sub_eq_mul_of_div_mul_eq {a₁ a_i b₁ b_i C₁ : ℝ}
    (hbi1 : b_i - b₁ ≠ 0) (hC : C₁ ≠ 0)
    (hA : (a₁ - a_i) * C₁ / (b_i - b₁) = b_i * C₁) :
    a₁ - a_i = (b_i - b₁) * b_i := by
  have h := congrArg (· * (b_i - b₁) / C₁) hA
  field_simp [hbi1, hC] at h ⊢; linarith

/-- Intermediate step in the $r \ge 3$ diagonal-Blaschke vanishing argument: if $C_1 \ne 0$ and
three distinct Möbius principal curvatures $b_1, b_i, b_j$ satisfy the Codazzi and Gauss-Ricci
equations, then $2 b_1 = b_i + b_j$. -/
theorem two_mul_b1_eq_add_of_diag_blaschke
    {b₁ b_i b_j a₁ a_i a_j C₁ : ℝ}
    (hb1i : b₁ ≠ b_i) (hb1j : b₁ ≠ b_j) (hbij : b_i ≠ b_j) (hC : C₁ ≠ 0)
    (hAi : (a₁ - a_i) * C₁ / (b_i - b₁) = b_i * C₁)
    (hAj : (a₁ - a_j) * C₁ / (b_j - b₁) = b_j * C₁)
    (hR1i : b₁ * b_i + a₁ + a_i = -C₁ ^ 2 / (b₁ - b_i) ^ 2)
    (hR1j : b₁ * b_j + a₁ + a_j = -C₁ ^ 2 / (b₁ - b_j) ^ 2) :
    2 * b₁ = b_i + b_j := by
  have h1i : b₁ - b_i ≠ 0 := sub_ne_zero.mpr hb1i
  have h1j : b₁ - b_j ≠ 0 := sub_ne_zero.mpr hb1j
  have hji : b_j - b_i ≠ 0 := sub_ne_zero.mpr hbij.symm
  have ha1i := sub_eq_mul_of_div_mul_eq (sub_ne_zero.mpr hb1i.symm) hC hAi
  have ha1j := sub_eq_mul_of_div_mul_eq (sub_ne_zero.mpr hb1j.symm) hC hAj
  have hlhs : (b₁ * b_j + a₁ + a_j) - (b₁ * b_i + a₁ + a_i) =
      (b_j - b_i) * (2 * b₁ - b_i - b_j) := by
    have haji : a_j - a_i = (b_j - b_i) * (b₁ - b_j - b_i) := by linarith [ha1i, ha1j]
    calc
      (b₁ * b_j + a₁ + a_j) - (b₁ * b_i + a₁ + a_i)
          = b₁ * (b_j - b_i) + (a_j - a_i) := by ring
      _ = b₁ * (b_j - b_i) + (b_j - b_i) * (b₁ - b_j - b_i) := by rw [haji]
      _ = (b_j - b_i) * (2 * b₁ - b_i - b_j) := by ring
  have hrhs : -C₁ ^ 2 / (b₁ - b_j) ^ 2 - -C₁ ^ 2 / (b₁ - b_i) ^ 2 =
      -((b_j - b_i) * (2 * b₁ - b_i - b_j)) *
        (C₁ ^ 2 / ((b₁ - b_i) ^ 2 * (b₁ - b_j) ^ 2)) := by field_simp [h1i, h1j]; ring
  have hdiff : (b_j - b_i) * (2 * b₁ - b_i - b_j) =
      -((b_j - b_i) * (2 * b₁ - b_i - b_j)) *
        (C₁ ^ 2 / ((b₁ - b_i) ^ 2 * (b₁ - b_j) ^ 2)) := by
    calc
      (b_j - b_i) * (2 * b₁ - b_i - b_j)
          = (b₁ * b_j + a₁ + a_j) - (b₁ * b_i + a₁ + a_i) := hlhs.symm
      _ = -C₁ ^ 2 / (b₁ - b_j) ^ 2 - -C₁ ^ 2 / (b₁ - b_i) ^ 2 := by rw [hR1i, hR1j]
      _ = -((b_j - b_i) * (2 * b₁ - b_i - b_j)) *
            (C₁ ^ 2 / ((b₁ - b_i) ^ 2 * (b₁ - b_j) ^ 2)) := hrhs
  have hfact : (b_j - b_i) * (2 * b₁ - b_i - b_j) *
      (1 + C₁ ^ 2 / ((b₁ - b_i) ^ 2 * (b₁ - b_j) ^ 2)) = 0 := by linarith [hdiff]
  have hpos : 0 < 1 + C₁ ^ 2 / ((b₁ - b_i) ^ 2 * (b₁ - b_j) ^ 2) := by positivity
  have hlin : 2 * b₁ - b_i - b_j = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hpos.ne')).resolve_left hji
  linarith

/-- Vanishing of the Möbius form for `r ≥ 3` distinct principal curvatures with diagonal
Blaschke tensor: any solution `(b₁, b_i, b_j, a₁, a_i, a_j, C₁)` with pairwise distinct
`b₁, b_i, b_j` forces `C₁ = 0`. -/
theorem mobiusForm_eq_zero_of_diag_blaschke_three_distinct
    {b₁ b_i b_j a₁ a_i a_j C₁ : ℝ}
    (hb1i : b₁ ≠ b_i) (hb1j : b₁ ≠ b_j) (hbij : b_i ≠ b_j)
    (hAi : (a₁ - a_i) * C₁ / (b_i - b₁) = b_i * C₁)
    (hAj : (a₁ - a_j) * C₁ / (b_j - b₁) = b_j * C₁)
    (hR1i : b₁ * b_i + a₁ + a_i = -C₁ ^ 2 / (b₁ - b_i) ^ 2)
    (hR1j : b₁ * b_j + a₁ + a_j = -C₁ ^ 2 / (b₁ - b_j) ^ 2)
    (hRij : b_i * b_j + a_i + a_j = -C₁ ^ 2 / ((b₁ - b_i) * (b₁ - b_j))) :
    C₁ = 0 := by
  by_contra hC
  have hmid := two_mul_b1_eq_add_of_diag_blaschke hb1i hb1j hbij hC hAi hAj hR1i hR1j
  have h1j : b₁ - b_j ≠ 0 := sub_ne_zero.mpr hb1j
  have ha1i := sub_eq_mul_of_div_mul_eq (sub_ne_zero.mpr hb1i.symm) hC hAi
  have hsub : b₁ - b_i = -(b₁ - b_j) := by linarith
  have hlhs : (b_i * b_j + a_i + a_j) - (b₁ * b_j + a₁ + a_j) = -2 * (b₁ - b_j) ^ 2 := by
    calc
      (b_i * b_j + a_i + a_j) - (b₁ * b_j + a₁ + a_j)
          = (b_i - b₁) * b_j - (a₁ - a_i) := by ring
      _ = (b_i - b₁) * (b_j - b_i) := by rw [ha1i]; ring
      _ = (b₁ - b_j) * (-2 * (b₁ - b_j)) := by
            rw [show b_i - b₁ = b₁ - b_j by linarith,
              show b_j - b_i = -2 * (b₁ - b_j) by linarith]
      _ = -2 * (b₁ - b_j) ^ 2 := by ring
  have hrhs : -C₁ ^ 2 / ((b₁ - b_i) * (b₁ - b_j)) - -C₁ ^ 2 / (b₁ - b_j) ^ 2 =
      2 * C₁ ^ 2 / (b₁ - b_j) ^ 2 := by rw [hsub]; field_simp [h1j]; ring
  have hdiff : -2 * (b₁ - b_j) ^ 2 = 2 * C₁ ^ 2 / (b₁ - b_j) ^ 2 := by
    rw [← hlhs, hRij, hR1j, hrhs]
  have hneg : -2 * (b₁ - b_j) ^ 2 < 0 := by nlinarith [sq_pos_of_ne_zero h1j]
  have hpos : 0 < 2 * C₁ ^ 2 / (b₁ - b_j) ^ 2 := by positivity
  linarith [hdiff]

/-- Exact algebraic cancellation identity for the Ricci-difference equation: when
$A_{\alpha\beta} = \frac{C_1 B_{1\alpha,\beta}}{(b_1 - b_\alpha)(b_1 - b_\beta)}$ holds,
subtracting the `(1, α, 1, β)` and `(1, β, 1, α)` Ricci equations (with coefficient `1` on
$C_1 B_{1\alpha,\beta} / (b_1 - b_\alpha)$ rather than `2`) reduces identically to `LHS = RHS`
and does not force $A_{\alpha\beta} = 0$. -/
theorem ricci_diff_cancellation_identity
    {b₁ bα bβ C₁ B₁αβ Aαβ S : ℝ}
    (hb1α : b₁ ≠ bα) (hb1β : b₁ ≠ bβ)
    (ha1 : Aαβ = C₁ * B₁αβ / ((b₁ - bα) * (b₁ - bβ))) :
    (b₁ - bα) * Aαβ - (b₁ - bβ) * Aαβ =
      (S + 2 * C₁ * B₁αβ / (b₁ - bβ) + C₁ * B₁αβ / (b₁ - bα)) -
      (S + 2 * C₁ * B₁αβ / (b₁ - bα) + C₁ * B₁αβ / (b₁ - bβ)) := by
  rw [ha1]; field_simp [sub_ne_zero.mpr hb1α, sub_ne_zero.mpr hb1β]; ring

end StructureEquations

/-! ### Section 4: Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 3` principal-curvature witness $k = (0, 1, 2)$ confirming `mobiusFactor > 0`,
zero sum, and squared norm $2/3$ for Möbius principal curvatures, together with nullity of the
associated `mobiusPositionVec`. -/
private theorem fin3_mobius_invariants_witness :
    let k : Fin 3 → ℝ := fun i ↦ (i : ℝ)
    meanCurvature k = 1 ∧ tracelessCurvatureSq k = 2 ∧ mobiusFactor k = Real.sqrt 3 ∧
    0 < mobiusFactor k ∧ ∑ i, mobiusPrincipalCurvature k i = 0 ∧
    ∑ i, mobiusPrincipalCurvature k i ^ 2 = 2 / 3 ∧
    TauCeti.lorentzForm
      (mobiusPositionVec (mobiusFactor k) (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)))
      (mobiusPositionVec (mobiusFactor k) (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))) = 0 := by
  intro k
  have hk_ne : ∃ i j : Fin 3, k i ≠ k j := ⟨0, 1, by norm_num [k]⟩
  have hmean : meanCurvature k = 1 := by rw [meanCurvature_def, Fin.sum_univ_three]; norm_num [k]
  have htr : tracelessCurvatureSq k = 2 := by
    rw [tracelessCurvatureSq_def, Fin.sum_univ_three, hmean]; norm_num [k]
  have hρ : mobiusFactor k = Real.sqrt 3 := by rw [mobiusFactor_def, htr]; norm_num
  have hx : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hsq : ∑ i, mobiusPrincipalCurvature k i ^ 2 = 2 / 3 := by
    have h := sum_sq_mobiusPrincipalCurvature (by norm_num : 2 ≤ 3) hk_ne
    norm_num at h; exact h
  exact ⟨hmean, htr, hρ, (mobiusFactor_pos_iff (by norm_num) k).mpr hk_ne,
    sum_mobiusPrincipalCurvature_eq_zero k, hsq, mobiusPositionVec_lorentzForm_self hx⟩

/-- Concrete `Fin 2` logarithmic spiral witness (`c = 1`, `s = 0`) showing a nonvanishing Möbius
form `mobiusFormCoeff = 1 ≠ 0` in the `r = 2` case. -/
private theorem fin2_logSpiral_witness :
    let κ := logSpiralCurvature 1 0
    mobiusFactor (logSpiralPrincipalCurvatures (n := 2) κ) = κ ∧
    mobiusPrincipalCurvature (logSpiralPrincipalCurvatures (n := 2) κ) 0 = 1 / 2 ∧
    mobiusPrincipalCurvature (logSpiralPrincipalCurvatures (n := 2) κ) 1 = -1 / 2 ∧
    mobiusFormCoeff κ (κ / 2) κ (-1 * κ ^ 2 / 2) (-1 * κ ^ 2) = 1 := by
  intro κ
  have hκ : 0 < κ := logSpiralCurvature_pos 1 0
  have h0 : mobiusPrincipalCurvature
      (logSpiralPrincipalCurvatures (n := 2) κ) 0 = 1 / 2 := by
    have h := logSpiral_mobiusPrincipalCurvature_zero (n := 2) (by norm_num) hκ
    norm_num at h; exact h
  have h1 : mobiusPrincipalCurvature
      (logSpiralPrincipalCurvatures (n := 2) κ) 1 = -1 / 2 := by
    have h := logSpiral_mobiusPrincipalCurvature_pos (n := 2) (by norm_num) hκ
      (i := ⟨1, by norm_num⟩) (by norm_num)
    norm_num at h; linarith
  have hC : mobiusFormCoeff κ (κ / 2) κ (-1 * κ ^ 2 / 2) (-1 * κ ^ 2) = 1 := by
    simpa using logSpiral_mobiusFormCoeff_tangent (n := 2) (c := 1) hκ.ne' (by norm_num)
  exact ⟨logSpiral_mobiusFactor (by norm_num) hκ.le, h0, h1, hC⟩

/-- Concrete `Fin 3` multiplicity-`≥ 2` witness (`b = (0, 1, 1)`) showing the hypotheses of
`mobiusForm_eq_zero_of_multiplicity_ge_two` are non-vacuously satisfied. -/
private theorem fin3_multiplicity_ge_two_witness :
    let b : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let C : Fin 3 → ℝ := fun _ ↦ 0
    let B : Fin 3 → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 0
    (∀ i j k, B i j k - B i k j = (if i = j then C k else 0) - (if i = k then C j else 0)) ∧
    (∀ i j k, b i = b j → B i j k = 0) ∧ (1 : Fin 3) ≠ 2 ∧ b 1 = b 2 ∧ C 2 = 0 := by
  refine ⟨fun i j k ↦ by simp, fun i j k _ ↦ rfl, by decide, ?_, rfl⟩; simp

/-- Non-vacuity witness confirming the hypotheses of
`mobiusForm_eq_zero_of_diag_blaschke_three_distinct` are satisfiable at
`b₁ = 0, b_i = 1, b_j = 2, a₁ = 1, a_i = -1, a_j = -1, C₁ = 0`. -/
private theorem three_distinct_diag_blaschke_witness :
    ∃ b₁ b_i b_j a₁ a_i a_j C₁ : ℝ,
      b₁ ≠ b_i ∧ b₁ ≠ b_j ∧ b_i ≠ b_j ∧
      (a₁ - a_i) * C₁ / (b_i - b₁) = b_i * C₁ ∧
      (a₁ - a_j) * C₁ / (b_j - b₁) = b_j * C₁ ∧
      b₁ * b_i + a₁ + a_i = -C₁ ^ 2 / (b₁ - b_i) ^ 2 ∧
      b₁ * b_j + a₁ + a_j = -C₁ ^ 2 / (b₁ - b_j) ^ 2 ∧
      b_i * b_j + a_i + a_j = -C₁ ^ 2 / ((b₁ - b_i) * (b₁ - b_j)) :=
  ⟨0, 1, 2, 1, -1, -1, 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Non-zero witness for `ricci_diff_cancellation_identity`, confirming that the off-diagonal
Blaschke formula is compatible with `Aαβ ≠ 0` under the Ricci-difference identity. -/
private theorem ricci_diff_identity_nonvanishing_witness :
    let b₁ : ℝ := 0; let bα : ℝ := 1; let bβ : ℝ := 2
    let C₁ : ℝ := 1; let B₁αβ : ℝ := 1; let Aαβ : ℝ := 1 / 2; let S : ℝ := 0
    Aαβ = C₁ * B₁αβ / ((b₁ - bα) * (b₁ - bβ)) ∧ Aαβ ≠ 0 ∧
    (b₁ - bα) * Aαβ - (b₁ - bβ) * Aαβ =
      (S + 2 * C₁ * B₁αβ / (b₁ - bβ) + C₁ * B₁αβ / (b₁ - bα)) -
      (S + 2 * C₁ * B₁αβ / (b₁ - bα) + C₁ * B₁αβ / (b₁ - bβ)) :=
  ⟨by norm_num, by norm_num, ricci_diff_cancellation_identity (by norm_num) (by norm_num)
    (by norm_num)⟩

end Witnesses

end PaperLib.Geometry.Mobius

end
