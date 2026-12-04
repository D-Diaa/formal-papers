module

public import PaperLib.Geometry.Discrete.MassPartition.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.Lipschitz

import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bounded Lipschitz Calculus, Clamped Gram--Schmidt, and Slab Moment Estimates

Reusable Lipschitz analysis, clamped Gram--Schmidt orthonormal frame charts, rational orthonormal
approximation, and slab measure estimates in `EuclideanSpace ℝ (Fin d)`:

1. **Bounded Lipschitz calculus and Cramer matrix inversion (`PaperLib.LipschitzOnWith`,
   `PaperLib.Matrix`)**: real-valued sum, difference, scalar multiple, bounded product, bounded
   reciprocal, finite product maps, determinant `PaperLib.Matrix.lipschitzOnWith_det`, and
   nonsingular matrix inverse entries `PaperLib.Matrix.lipschitzOnWith_inv_entry`.
2. **Low-dimensional Lipschitz images (`PaperLib.MeasureTheory`)**:
   `PaperLib.MeasureTheory.volume_image_eq_zero_of_lipschitzOnWith` shows that a Lipschitz image of
   a finite-volume subset of `ι₁ → ℝ` in `ι₂ → ℝ` has Lebesgue measure zero whenever
   `Fintype.card ι₁ < Fintype.card ι₂`.
3. **Clamped Gram--Schmidt charts and rational orthonormal bases (`PaperLib.EuclideanSpace`)**:
   upper-triangular Stiefel chart parameters `PaperLib.EuclideanSpace.StiefelParam` and box
   `PaperLib.EuclideanSpace.stiefelBox`, globally Lipschitz clamped normalization
   `PaperLib.EuclideanSpace.clampNormalize`, clamped Gram--Schmidt frame map
   `PaperLib.EuclideanSpace.clampedGramSchmidt` (with boundedness, Lipschitz continuity, and local
   surjectivity onto nearby orthonormal frames), and dense countable rational orthonormal bases
   `PaperLib.EuclideanSpace.ratOrthoBasis`.
4. **Slab measure bound and Walsh moment Lipschitz continuity (`PaperLib.MeasureTheory`)**:
   `PaperLib.MeasureTheory.volume_inter_closedBall_slab_le` and
   `PaperLib.MeasureTheory.lipschitzOnWith_walshMoment_volume_restrict`.

## Main declarations

- `PaperLib.LipschitzOnWith.add_real`, `PaperLib.LipschitzOnWith.sub_real`,
  `PaperLib.LipschitzOnWith.const_mul_real`, `PaperLib.LipschitzOnWith.finset_sum_real`,
  `PaperLib.LipschitzOnWith.mul_real`, `PaperLib.LipschitzOnWith.finset_prod_real`,
  `PaperLib.LipschitzOnWith.inv_real`, `PaperLib.LipschitzOnWith.pi_of_forall`.
- `PaperLib.Matrix.lipschitzOnWith_det`, `PaperLib.Matrix.lipschitzOnWith_inv_entry`.
- `PaperLib.MeasureTheory.volume_image_eq_zero_of_lipschitzOnWith`.
- `PaperLib.EuclideanSpace.StiefelParam`, `PaperLib.EuclideanSpace.card_stiefelParam`,
  `PaperLib.EuclideanSpace.stiefelBox`, `PaperLib.EuclideanSpace.stiefelBox_def`,
  `PaperLib.EuclideanSpace.mem_stiefelBox_iff`, `PaperLib.EuclideanSpace.clampNormalize`,
  `PaperLib.EuclideanSpace.clampNormalize_def`, `PaperLib.EuclideanSpace.clampNormalize_apply`,
  `PaperLib.EuclideanSpace.stiefelRawVec`, `PaperLib.EuclideanSpace.stiefelRawVec_def`,
  `PaperLib.EuclideanSpace.stiefelRawVec_apply`, `PaperLib.EuclideanSpace.clampedGramSchmidt`,
  `PaperLib.EuclideanSpace.clampedGramSchmidt_def`,
  `PaperLib.EuclideanSpace.clampedGramSchmidt_apply`,
  `PaperLib.EuclideanSpace.norm_clampedGramSchmidt_le_one`,
  `PaperLib.EuclideanSpace.lipschitzOnWith_clampedGramSchmidt`,
  `PaperLib.EuclideanSpace.clampedGramSchmidt_surjective_of_near`,
  `PaperLib.EuclideanSpace.ratOrthoBasis`, `PaperLib.EuclideanSpace.ratOrthoBasis_def`,
  `PaperLib.EuclideanSpace.orthonormal_ratOrthoBasis_of_linearIndependent`,
  `PaperLib.EuclideanSpace.exists_ratOrthoBasis_near`.
- `PaperLib.MeasureTheory.volume_inter_closedBall_slab_le`,
  `PaperLib.MeasureTheory.lipschitzOnWith_walshMoment_volume_restrict`.

## Formalization Notes

None.
-/

public section

open scoped MeasureTheory RealInnerProductSpace Topology ENNReal NNReal
open MeasureTheory

namespace PaperLib

/-! ### 1. Bounded Lipschitz Calculus and Cramer Matrix Inversion -/

/-- Sum of two real-valued functions that are Lipschitz on `s` is Lipschitz on `s`. -/
theorem LipschitzOnWith.add_real {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f g : α → ℝ} {Kf Kg : ℝ≥0} (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s) :
    LipschitzOnWith (Kf + Kg) (fun x ↦ f x + g x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by ring]
  calc
    |(f x - f y) + (g x - g y)| ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
    _ ≤ Kf * dist x y + Kg * dist x y :=
      add_le_add (by simpa [Real.dist_eq] using hf.dist_le_mul x hx y hy)
        (by simpa [Real.dist_eq] using hg.dist_le_mul x hx y hy)
    _ = ((Kf + Kg : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- Difference of two real-valued functions that are Lipschitz on `s` is Lipschitz on `s`. -/
theorem LipschitzOnWith.sub_real {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f g : α → ℝ} {Kf Kg : ℝ≥0} (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s) :
    LipschitzOnWith (Kf + Kg) (fun x ↦ f x - g x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, show f x - g x - (f y - g y) = (f x - f y) - (g x - g y) by ring]
  calc
    |(f x - f y) - (g x - g y)| ≤ |f x - f y| + |g x - g y| := abs_sub _ _
    _ ≤ Kf * dist x y + Kg * dist x y :=
      add_le_add (by simpa [Real.dist_eq] using hf.dist_le_mul x hx y hy)
        (by simpa [Real.dist_eq] using hg.dist_le_mul x hx y hy)
    _ = ((Kf + Kg : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- Constant real multiple of a function Lipschitz on `s` is Lipschitz on `s`. -/
theorem LipschitzOnWith.const_mul_real {α : Type*} [PseudoMetricSpace α] {s : Set α}
    (c : ℝ) {f : α → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f s) :
    LipschitzOnWith (‖c‖₊ * K) (fun x ↦ c * f x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hf.dist_le_mul x hx y hy)
    (abs_nonneg c)

/-- Finite sum of real-valued functions that are Lipschitz on `s` is Lipschitz on `s`. -/
theorem LipschitzOnWith.finset_sum_real {α ι : Type*} [PseudoMetricSpace α] {s : Set α}
    (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, ∃ K : ℝ≥0, LipschitzOnWith K (f i) s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨Ka, hKa⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨Kt, hKt⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨Ka + Kt, ?_⟩
    simpa only [Finset.sum_insert ha] using add_real hKa hKt

/-- Product of two bounded real-valued functions that are Lipschitz on `s` is Lipschitz on `s`. -/
theorem LipschitzOnWith.mul_real {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f g : α → ℝ} {Mf Mg : ℝ} {Kf Kg : ℝ≥0}
    (hMf : ∀ x ∈ s, |f x| ≤ Mf) (hMg : ∀ x ∈ s, |g x| ≤ Mg)
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s) :
    LipschitzOnWith (Real.toNNReal Mf * Kg + Real.toNNReal Mg * Kf) (fun x ↦ f x * g x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
  have h1 : |f x * (g x - g y)| ≤ Real.toNNReal Mf * (Kg * dist x y) := by
    rw [abs_mul]
    exact mul_le_mul ((hMf x hx).trans (Real.le_coe_toNNReal Mf))
      (by simpa [Real.dist_eq] using hg.dist_le_mul x hx y hy) (abs_nonneg _)
      (by positivity)
  have h2 : |(f x - f y) * g y| ≤ (Kf * dist x y) * Real.toNNReal Mg := by
    rw [abs_mul]
    exact mul_le_mul (by simpa [Real.dist_eq] using hf.dist_le_mul x hx y hy)
      ((hMg y hy).trans (Real.le_coe_toNNReal Mg)) (abs_nonneg _) (by positivity)
  calc
    |f x * (g x - g y) + (f x - f y) * g y|
      ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ ≤ Real.toNNReal Mf * (Kg * dist x y) + (Kf * dist x y) * Real.toNNReal Mg := add_le_add h1 h2
    _ = ((Real.toNNReal Mf * Kg + Real.toNNReal Mg * Kf : ℝ≥0) : ℝ) * dist x y := by
      push_cast; ring

/-- Finite product of bounded real-valued functions Lipschitz on `s` is bounded and Lipschitz
on `s`. -/
theorem LipschitzOnWith.finset_prod_real {α ι : Type*} [PseudoMetricSpace α]
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, ∃ M : ℝ, ∃ K : ℝ≥0, (∀ x ∈ s, |f i x| ≤ M) ∧ LipschitzOnWith K (f i) s) :
    ∃ M : ℝ, ∃ K : ℝ≥0, (∀ x ∈ s, |∏ i ∈ t, f i x| ≤ M) ∧
      LipschitzOnWith K (fun x ↦ ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨1, 0, fun _ _ ↦ by simp, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨Ma, Ka, hMa, hKa⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨Mt, Kt, hMt, hKt⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨max Ma 0 * max Mt 0,
      Real.toNNReal (max Ma 0) * Kt + Real.toNNReal (max Mt 0) * Ka,
      fun x hx ↦ ?_, ?_⟩
    · rw [Finset.prod_insert ha, abs_mul]
      exact mul_le_mul ((hMa x hx).trans (le_max_left _ _)) ((hMt x hx).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    · simp_rw [Finset.prod_insert ha]
      exact mul_real (fun x hx ↦ (hMa x hx).trans (le_max_left _ _))
        (fun x hx ↦ (hMt x hx).trans (le_max_left _ _)) hKa hKt

/-- Reciprocal of a real-valued function bounded away from zero and Lipschitz on `s` is bounded
and Lipschitz on `s`. -/
theorem LipschitzOnWith.inv_real {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f : α → ℝ} {ε : ℝ} {K : ℝ≥0} (hε : 0 < ε) (hbd : ∀ x ∈ s, ε ≤ |f x|)
    (hf : LipschitzOnWith K f s) :
    ∃ M : ℝ, ∃ K' : ℝ≥0, (∀ x ∈ s, |(f x)⁻¹| ≤ M) ∧ LipschitzOnWith K' (fun x ↦ (f x)⁻¹) s := by
  refine ⟨ε⁻¹, Real.toNNReal (ε⁻¹ ^ 2) * K, fun x hx ↦ ?_, ?_⟩
  · rw [abs_inv]
    exact inv_anti₀ hε (hbd x hx)
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hx0 : f x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hε (hbd x hx))
    have hy0 : f y ≠ 0 := abs_pos.mp (lt_of_lt_of_le hε (hbd y hy))
    rw [Real.dist_eq, inv_sub_inv hx0 hy0, abs_div, abs_mul]
    have hden : ε ^ 2 ≤ |f x| * |f y| := by
      rw [sq]
      exact mul_le_mul (hbd x hx) (hbd y hy) hε.le (abs_nonneg _)
    calc
      |f y - f x| / (|f x| * |f y|)
        ≤ (K * dist x y) / ε ^ 2 := by
          refine div_le_div₀ (by positivity) ?_ (sq_pos_of_pos hε) hden
          simpa [Real.dist_eq, abs_sub_comm] using hf.dist_le_mul x hx y hy
      _ = (ε⁻¹ ^ 2 * K) * dist x y := by rw [div_eq_mul_inv, inv_pow]; ring
      _ ≤ ((Real.toNNReal (ε⁻¹ ^ 2) * K : ℝ≥0) : ℝ) * dist x y := by
          push_cast
          gcongr
          exact Real.le_coe_toNNReal _

/-- A function into a finite product type is Lipschitz on `s` whenever each coordinate is
Lipschitz on `s`. -/
theorem LipschitzOnWith.pi_of_forall {α ι β : Type*} [PseudoMetricSpace α]
    [Fintype ι] [PseudoMetricSpace β] {s : Set α} {f : α → ι → β}
    (hf : ∀ i : ι, ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ f x i) s) :
    ∃ K : ℝ≥0, LipschitzOnWith K f s := by
  classical
  choose K hK using hf
  refine ⟨Finset.univ.sup K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro i
  calc
    dist (f x i) (f y i) ≤ (K i : ℝ) * dist x y := (hK i).dist_le_mul x hx y hy
    _ ≤ ((Finset.univ.sup K : ℝ≥0) : ℝ) * dist x y := by
      gcongr
      exact Finset.le_sup (Finset.mem_univ i)

private lemma units_int_smul_real (u : ℤˣ) (r : ℝ) : u • r = ((u : ℤ) : ℝ) * r := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma abs_units_int_real (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Determinant of a matrix-valued map with bounded Lipschitz entries on `s` is bounded and
Lipschitz on `s`. -/
theorem Matrix.lipschitzOnWith_det {α ι : Type*} [PseudoMetricSpace α]
    [Fintype ι] [DecidableEq ι] {s : Set α} {A : α → Matrix ι ι ℝ}
    (hA : ∀ i j, ∃ M : ℝ, ∃ K : ℝ≥0,
      (∀ x ∈ s, |A x i j| ≤ M) ∧ LipschitzOnWith K (fun x ↦ A x i j) s) :
    ∃ M : ℝ, ∃ K : ℝ≥0, (∀ x ∈ s, |(A x).det| ≤ M) ∧
      LipschitzOnWith K (fun x ↦ (A x).det) s := by
  classical
  have hterm : ∀ σ : Equiv.Perm ι, ∃ M : ℝ, ∃ K : ℝ≥0,
      (∀ x ∈ s, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, A x (σ i) i| ≤ M) ∧
      LipschitzOnWith K (fun x ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, A x (σ i) i) s :=
    fun σ ↦ by
      obtain ⟨M, K, hM, hK⟩ := LipschitzOnWith.finset_prod_real Finset.univ
        fun i _ ↦ hA (σ i) i
      refine ⟨max M 0, ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖₊ * K, fun x hx ↦ ?_, ?_⟩
      · rw [abs_mul, abs_units_int_real, one_mul]
        exact (hM x hx).trans (le_max_left _ _)
      · exact LipschitzOnWith.const_mul_real _ hK
  choose Mterm Kterm hMterm hKterm using hterm
  obtain ⟨Ksum, hKsum⟩ := LipschitzOnWith.finset_sum_real Finset.univ
    (f := fun (σ : Equiv.Perm ι) (x : α) ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, A x (σ i) i)
    fun σ _ ↦ ⟨Kterm σ, hKterm σ⟩
  have hdet_eq : ∀ x : α, (A x).det =
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, A x (σ i) i := fun x ↦ by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    exact units_int_smul_real _ _
  refine ⟨∑ σ : Equiv.Perm ι, Mterm σ, Ksum, fun x hx ↦ ?_, ?_⟩
  · rw [hdet_eq x]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ hMterm σ x hx)
  · simpa only [← hdet_eq] using hKsum

/-- Every entry of the matrix inverse `(A x)⁻¹` is bounded and Lipschitz on `s` whenever `A x`
has bounded Lipschitz entries and determinant bounded away from zero by `ε > 0` on `s`. -/
theorem Matrix.lipschitzOnWith_inv_entry {α ι : Type*} [PseudoMetricSpace α]
    [Fintype ι] [DecidableEq ι] {s : Set α} {A : α → Matrix ι ι ℝ} {ε : ℝ} (hε : 0 < ε)
    (hdet : ∀ x ∈ s, ε ≤ |(A x).det|)
    (hA : ∀ i j, ∃ M : ℝ, ∃ K : ℝ≥0,
      (∀ x ∈ s, |A x i j| ≤ M) ∧ LipschitzOnWith K (fun x ↦ A x i j) s) :
    ∀ i j, ∃ M : ℝ, ∃ K : ℝ≥0,
      (∀ x ∈ s, |(A x)⁻¹ i j| ≤ M) ∧ LipschitzOnWith K (fun x ↦ (A x)⁻¹ i j) s := by
  intro i j
  obtain ⟨_, _, _, hKdet⟩ := Matrix.lipschitzOnWith_det hA
  obtain ⟨Minv, Kinv, hMinv, hKinv⟩ := LipschitzOnWith.inv_real hε hdet hKdet
  let b : ι → ℝ := Pi.single i (1 : ℝ)
  have hadj : ∃ Madj : ℝ, ∃ Kadj : ℝ≥0,
      (∀ x ∈ s, |(A x).adjugate i j| ≤ Madj) ∧
      LipschitzOnWith Kadj (fun x ↦ (A x).adjugate i j) s := by
    have hupd : ∀ r c : ι, ∃ M : ℝ, ∃ K : ℝ≥0,
        (∀ x ∈ s, |((A x).updateRow j b) r c| ≤ M) ∧
        LipschitzOnWith K (fun x ↦ ((A x).updateRow j b) r c) s := by
      intro r c
      by_cases hr : r = j
      · subst hr
        simp only [Matrix.updateRow_self]
        exact ⟨|b c|, 0, fun _ _ ↦ le_rfl, (LipschitzWith.const (b c)).lipschitzOnWith⟩
      · simp only [Matrix.updateRow_ne hr]
        exact hA r c
    obtain ⟨Madj, Kadj, hMadj, hKadj⟩ := Matrix.lipschitzOnWith_det hupd
    refine ⟨Madj, Kadj, fun x hx ↦ ?_, ?_⟩
    · simpa only [Matrix.adjugate_apply, b] using hMadj x hx
    · simpa only [Matrix.adjugate_apply, b] using hKadj
  obtain ⟨Madj, Kadj, hMadj, hKadj⟩ := hadj
  have hinv_eq : ∀ x : α, (A x)⁻¹ i j = ((A x).det)⁻¹ * (A x).adjugate i j := fun x ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  simp_rw [hinv_eq]
  refine ⟨max Minv 0 * max Madj 0,
    Real.toNNReal (max Minv 0) * Kadj + Real.toNNReal (max Madj 0) * Kinv,
    fun x hx ↦ ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul ((hMinv x hx).trans (le_max_left _ _)) ((hMadj x hx).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  · exact LipschitzOnWith.mul_real (fun x hx ↦ (hMinv x hx).trans (le_max_left _ _))
      (fun x hx ↦ (hMadj x hx).trans (le_max_left _ _)) hKinv hKadj

private lemma lipschitzOnWith_add_vec {α E : Type*} [PseudoMetricSpace α] [SeminormedAddCommGroup E]
    {s : Set α} {f g : α → E} {Kf Kg : ℝ≥0}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s) :
    LipschitzOnWith (Kf + Kg) (fun x ↦ f x + g x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by abel]
  calc
    ‖(f x - f y) + (g x - g y)‖ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
    _ ≤ Kf * dist x y + Kg * dist x y :=
      add_le_add (by simpa [dist_eq_norm] using hf.dist_le_mul x hx y hy)
        (by simpa [dist_eq_norm] using hg.dist_le_mul x hx y hy)
    _ = ((Kf + Kg : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

private lemma lipschitzOnWith_sub_vec {α E : Type*} [PseudoMetricSpace α] [SeminormedAddCommGroup E]
    {s : Set α} {f g : α → E} {Kf Kg : ℝ≥0}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s) :
    LipschitzOnWith (Kf + Kg) (fun x ↦ f x - g x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, show f x - g x - (f y - g y) = (f x - f y) - (g x - g y) by abel]
  calc
    ‖(f x - f y) - (g x - g y)‖ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_sub_le _ _
    _ ≤ Kf * dist x y + Kg * dist x y :=
      add_le_add (by simpa [dist_eq_norm] using hf.dist_le_mul x hx y hy)
        (by simpa [dist_eq_norm] using hg.dist_le_mul x hx y hy)
    _ = ((Kf + Kg : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

private lemma lipschitzOnWith_finset_sum_vec {α ι E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] {s : Set α} (t : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ t, ∃ K : ℝ≥0, LipschitzOnWith K (f i) s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨Ka, hKa⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨Kt, hKt⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨Ka + Kt, ?_⟩
    simpa only [Finset.sum_insert ha] using lipschitzOnWith_add_vec hKa hKt

private lemma lipschitzOnWith_smul_vec {α E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set α}
    {a : α → ℝ} {v : α → E} {Ma Mv : ℝ} {Ka Kv : ℝ≥0}
    (ha_bd : ∀ x ∈ s, |a x| ≤ Ma) (hv_bd : ∀ x ∈ s, ‖v x‖ ≤ Mv)
    (ha : LipschitzOnWith Ka a s) (hv : LipschitzOnWith Kv v s) :
    LipschitzOnWith (Real.toNNReal Ma * Kv + Real.toNNReal Mv * Ka)
      (fun x ↦ a x • v x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm,
    show a x • v x - a y • v y = a x • (v x - v y) + (a x - a y) • v y by
      rw [smul_sub, sub_smul]; abel]
  have h1 : ‖a x • (v x - v y)‖ ≤ Real.toNNReal Ma * (Kv * dist x y) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((ha_bd x hx).trans (Real.le_coe_toNNReal Ma))
      (by simpa [dist_eq_norm] using hv.dist_le_mul x hx y hy) (norm_nonneg _) (by positivity)
  have h2 : ‖(a x - a y) • v y‖ ≤ (Ka * dist x y) * Real.toNNReal Mv := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (by simpa [Real.dist_eq] using ha.dist_le_mul x hx y hy)
      ((hv_bd y hy).trans (Real.le_coe_toNNReal Mv)) (norm_nonneg _) (by positivity)
  calc
    ‖a x • (v x - v y) + (a x - a y) • v y‖
      ≤ ‖a x • (v x - v y)‖ + ‖(a x - a y) • v y‖ := norm_add_le _ _
    _ ≤ Real.toNNReal Ma * (Kv * dist x y) + (Ka * dist x y) * Real.toNNReal Mv := add_le_add h1 h2
    _ = ((Real.toNNReal Ma * Kv + Real.toNNReal Mv * Ka : ℝ≥0) : ℝ) * dist x y := by
      push_cast; ring

private lemma lipschitzOnWith_inner_vec {α E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set α}
    {u v : α → E} {Mu Mv : ℝ} {Ku Kv : ℝ≥0}
    (hu_bd : ∀ x ∈ s, ‖u x‖ ≤ Mu) (hv_bd : ∀ x ∈ s, ‖v x‖ ≤ Mv)
    (hu : LipschitzOnWith Ku u s) (hv : LipschitzOnWith Kv v s) :
    LipschitzOnWith (Real.toNNReal Mu * Kv + Real.toNNReal Mv * Ku)
      (fun x ↦ inner ℝ (u x) (v x)) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq,
    show inner ℝ (u x) (v x) - inner ℝ (u y) (v y) =
      inner ℝ (u x) (v x - v y) + inner ℝ (u x - u y) (v y) by
      rw [inner_sub_right, inner_sub_left]; ring]
  have h1 : |inner ℝ (u x) (v x - v y)| ≤ Real.toNNReal Mu * (Kv * dist x y) :=
    (abs_real_inner_le_norm (u x) (v x - v y)).trans
      (mul_le_mul ((hu_bd x hx).trans (Real.le_coe_toNNReal Mu))
        (by simpa [dist_eq_norm] using hv.dist_le_mul x hx y hy) (norm_nonneg _) (by positivity))
  have h2 : |inner ℝ (u x - u y) (v y)| ≤ (Ku * dist x y) * Real.toNNReal Mv :=
    (abs_real_inner_le_norm (u x - u y) (v y)).trans
      (mul_le_mul (by simpa [dist_eq_norm] using hu.dist_le_mul x hx y hy)
        ((hv_bd y hy).trans (Real.le_coe_toNNReal Mv)) (norm_nonneg _) (by positivity))
  calc
    |inner ℝ (u x) (v x - v y) + inner ℝ (u x - u y) (v y)|
      ≤ |inner ℝ (u x) (v x - v y)| + |inner ℝ (u x - u y) (v y)| := abs_add_le _ _
    _ ≤ Real.toNNReal Mu * (Kv * dist x y) + (Ku * dist x y) * Real.toNNReal Mv := add_le_add h1 h2
    _ = ((Real.toNNReal Mu * Kv + Real.toNNReal Mv * Ku : ℝ≥0) : ℝ) * dist x y := by
      push_cast; ring

/-! ### 2. Low-Dimensional Lipschitz Images Have Measure Zero -/

/-- A Lipschitz image of a finite-volume subset of `ι₁ → ℝ` in `ι₂ → ℝ` has Lebesgue measure zero
whenever `Fintype.card ι₁ < Fintype.card ι₂`. -/
theorem MeasureTheory.volume_image_eq_zero_of_lipschitzOnWith {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (hlt : Fintype.card ι₁ < Fintype.card ι₂)
    {f : (ι₁ → ℝ) → (ι₂ → ℝ)} {s : Set (ι₁ → ℝ)} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hs : volume s ≠ ⊤) :
    volume (f '' s) = 0 := by
  have hcard_lt : ((Fintype.card ι₁ : ℕ) : ℝ) < ((Fintype.card ι₂ : ℕ) : ℝ) := by
    exact_mod_cast hlt
  have hsH : (μH[(Fintype.card ι₁ : ℝ)] : Measure (ι₁ → ℝ)) s ≠ ⊤ := by
    rwa [hausdorffMeasure_pi_real]
  have himg_lt : (μH[(Fintype.card ι₁ : ℝ)] : Measure (ι₂ → ℝ)) (f '' s) < ⊤ := by
    calc
      (μH[(Fintype.card ι₁ : ℝ)] : Measure (ι₂ → ℝ)) (f '' s)
        ≤ (K : ℝ≥0∞) ^ (Fintype.card ι₁ : ℝ) *
            (μH[(Fintype.card ι₁ : ℝ)] : Measure (ι₁ → ℝ)) s :=
          hf.hausdorffMeasure_image_le (Nat.cast_nonneg _)
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _)
          ENNReal.coe_ne_top) (lt_top_iff_ne_top.mpr hsH)
  rcases Measure.hausdorffMeasure_zero_or_top hcard_lt (f '' s) with h0 | htop
  · rwa [← hausdorffMeasure_pi_real]
  · exact absurd htop himg_lt.ne

/-! ### 3. Clamped Gram--Schmidt Charts and Countable Rational Orthonormal Bases -/

/-- Index set of strictly upper-triangular coordinates `(row, col)` with `row < col` parameterizing
orthogonal frames near a reference orthonormal basis of `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure EuclideanSpace.StiefelParam (d k : ℕ) : Type where
  /-- Row index in `Fin k`. -/
  row : Fin k
  /-- Column index in `Fin d`. -/
  col : Fin d
  /-- Strict upper-triangularity condition `row.1 < col.1`. -/
  lt : row.1 < col.1
  deriving DecidableEq

/-- `Fintype` instance for `PaperLib.EuclideanSpace.StiefelParam d k`. -/
instance EuclideanSpace.instFintypeStiefelParam (d k : ℕ) :
    Fintype (EuclideanSpace.StiefelParam d k) :=
  Fintype.ofEquiv {p : Fin k × Fin d // p.1.1 < p.2.1}
    { toFun := fun ⟨⟨row, col⟩, lt⟩ ↦ ⟨row, col, lt⟩
      invFun := fun ⟨row, col, lt⟩ ↦ ⟨(row, col), lt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private lemma two_mul_div_two_mul_succ (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show (t + t) * (t + t + 1) = 2 * (t * (t + t + 1)) by ring,
      Nat.mul_div_right _ zero_lt_two]
  · rw [show (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) by ring,
      Nat.mul_div_right _ zero_lt_two]

private lemma sum_sub_succ_fin {d : ℕ} (k : ℕ) (hkd : k ≤ d) :
    (∑ i : Fin k, (d - (i.1 + 1))) = k * d - k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hkd)]
    have h1 := two_mul_div_two_mul_succ k
    have h2 := two_mul_div_two_mul_succ (k + 1)
    have hkd_mul : (k + 1) * d = k * d + d := by ring
    have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    have hle1 : k * (k + 1) ≤ 2 * (k * d) := by
      have : k + 1 ≤ 2 * d := by omega
      calc
        k * (k + 1) ≤ k * (2 * d) := Nat.mul_le_mul_left k this
        _ = 2 * (k * d) := by ring
    have hle2 : (k + 1) * (k + 2) ≤ 2 * ((k + 1) * d) := by
      have : k + 2 ≤ 2 * d := by omega
      calc
        (k + 1) * (k + 2) ≤ (k + 1) * (2 * d) := Nat.mul_le_mul_left (k + 1) this
        _ = 2 * ((k + 1) * d) := by ring
    omega

/-- Cardinality of `PaperLib.EuclideanSpace.StiefelParam d k` when `k ≤ d` is
`k * d - k * (k + 1) / 2`. -/
theorem EuclideanSpace.card_stiefelParam {d k : ℕ} (hkd : k ≤ d) :
    Fintype.card (StiefelParam d k) = k * d - k * (k + 1) / 2 := by
  let e : StiefelParam d k ≃ Σ i : Fin k, Fin (d - (i.1 + 1)) :=
    { toFun := fun ⟨i, j, hij⟩ ↦
        ⟨i, ⟨j.1 - (i.1 + 1), by have hj := j.2; have hij' : i.1 < j.1 := hij; omega⟩⟩
      invFun := fun ⟨i, r⟩ ↦
        ⟨i, ⟨i.1 + 1 + r.1, by have hr := r.2; omega⟩, by dsimp; omega⟩
      left_inv := fun ⟨i, j, hij⟩ ↦
        StiefelParam.ext rfl (Fin.ext (Nat.add_sub_cancel' (Nat.succ_le_of_lt hij)))
      right_inv := fun ⟨i, r⟩ ↦
        Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_sub_cancel_left _ _))) }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_sub_succ_fin k hkd

/-- Closed coordinate box `[-2k, 2k]^{StiefelParam d k}` for clamped Gram--Schmidt charts. -/
def EuclideanSpace.stiefelBox (d k : ℕ) : Set (StiefelParam d k → ℝ) :=
  {t | ∀ p, |t p| ≤ 2 * (k : ℝ)}

/-- Definitional unfolding of `PaperLib.EuclideanSpace.stiefelBox`. -/
theorem EuclideanSpace.stiefelBox_def (d k : ℕ) :
    stiefelBox d k = {t | ∀ p, |t p| ≤ 2 * (k : ℝ)} :=
  (rfl)

/-- Membership characterization for `PaperLib.EuclideanSpace.stiefelBox`. -/
@[grind =]
theorem EuclideanSpace.mem_stiefelBox_iff {d k : ℕ} {t : StiefelParam d k → ℝ} :
    t ∈ stiefelBox d k ↔ ∀ p, |t p| ≤ 2 * (k : ℝ) :=
  Iff.rfl

/-- Clamped unit normalization `(max ‖x‖ (1 / 2))⁻¹ • x` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def EuclideanSpace.clampNormalize {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (max ‖x‖ (1 / 2 : ℝ))⁻¹ • x

/-- Definitional unfolding of `PaperLib.EuclideanSpace.clampNormalize`. -/
theorem EuclideanSpace.clampNormalize_def {d : ℕ} :
    (clampNormalize : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun x ↦ (max ‖x‖ (1 / 2 : ℝ))⁻¹ • x :=
  (rfl)

/-- Evaluation formula for `PaperLib.EuclideanSpace.clampNormalize`. -/
@[simp, grind =]
theorem EuclideanSpace.clampNormalize_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    clampNormalize x = (max ‖x‖ (1 / 2 : ℝ))⁻¹ • x :=
  (rfl)

private lemma norm_clampNormalize_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖EuclideanSpace.clampNormalize x‖ ≤ 1 := by
  rw [EuclideanSpace.clampNormalize_apply]
  have hpos : (0 : ℝ) < max ‖x‖ (1 / 2 : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_le_one₀ hpos]
  exact le_max_left _ _

private lemma clampNormalize_eq_inv_smul {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : (1 / 2 : ℝ) ≤ ‖x‖) :
    EuclideanSpace.clampNormalize x = ‖x‖⁻¹ • x := by
  rw [EuclideanSpace.clampNormalize_apply, max_eq_left hx]

private lemma lipschitzWith_clampNormalize {d : ℕ} :
    LipschitzWith 4
      (EuclideanSpace.clampNormalize :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm]
  set rx : ℝ := max ‖x‖ (1 / 2 : ℝ)
  set ry : ℝ := max ‖y‖ (1 / 2 : ℝ)
  have hrx_ge : (1 / 2 : ℝ) ≤ rx := le_max_right _ _
  have hry_ge : (1 / 2 : ℝ) ≤ ry := le_max_right _ _
  have hrx_pos : 0 < rx := lt_of_lt_of_le (by norm_num) hrx_ge
  have hry_pos : 0 < ry := lt_of_lt_of_le (by norm_num) hry_ge
  have hrx_inv : rx⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hrx_pos (by norm_num)]; linarith
  have hdiff : EuclideanSpace.clampNormalize x - EuclideanSpace.clampNormalize y =
      rx⁻¹ • (x - y) + ((ry - rx) * rx⁻¹ * ry⁻¹) • y := by
    simp only [EuclideanSpace.clampNormalize_apply]
    have hcoeff : rx⁻¹ - ry⁻¹ = (ry - rx) * rx⁻¹ * ry⁻¹ := by
      field_simp [hrx_pos.ne', hry_pos.ne']
    rw [smul_sub, ← hcoeff, sub_smul]
    abel
  have h1 : ‖rx⁻¹ • (x - y)‖ ≤ 2 * dist x y := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrx_pos), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hrx_inv dist_nonneg
  have hr_lip : |ry - rx| ≤ dist x y := by
    have hmax : |ry - rx| ≤ |‖y‖ - ‖x‖| := by
      simpa [ry, rx, Real.dist_eq] using
        lipschitzWith_max.dist_le_mul (‖y‖, (1 / 2 : ℝ)) (‖x‖, (1 / 2 : ℝ))
    have htri : |‖y‖ - ‖x‖| ≤ dist x y := by
      rw [abs_sub_comm, dist_eq_norm]
      exact abs_norm_sub_norm_le x y
    exact hmax.trans htri
  have hy_div : ‖y‖ * ry⁻¹ ≤ 1 :=
    (mul_inv_le_iff₀ hry_pos).mpr (by simpa only [one_mul] using le_max_left ‖y‖ (1 / 2 : ℝ))
  have h2 : ‖((ry - rx) * rx⁻¹ * ry⁻¹) • y‖ ≤ 2 * dist x y := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hrx_pos),
      abs_of_pos (inv_pos.mpr hry_pos)]
    calc
      |ry - rx| * rx⁻¹ * ry⁻¹ * ‖y‖ = |ry - rx| * rx⁻¹ * (‖y‖ * ry⁻¹) := by ring
      _ ≤ dist x y * 2 * 1 := by
        refine mul_le_mul (mul_le_mul hr_lip hrx_inv (inv_pos.mpr hrx_pos).le dist_nonneg)
          hy_div (by positivity) (by positivity)
      _ = 2 * dist x y := by ring
  calc
    ‖EuclideanSpace.clampNormalize x - EuclideanSpace.clampNormalize y‖
      ≤ ‖rx⁻¹ • (x - y)‖ + ‖((ry - rx) * rx⁻¹ * ry⁻¹) • y‖ := hdiff ▸ norm_add_le _ _
    _ ≤ 2 * dist x y + 2 * dist x y := add_le_add h1 h2
    _ = ((4 : ℝ≥0) : ℝ) * dist x y := by norm_num; ring

/-- Raw upper-triangular perturbation `e i + ∑_{j > i} t(i, j) e j` before Gram--Schmidt
orthogonalization and clamped normalization. -/
noncomputable def EuclideanSpace.stiefelRawVec {d k : ℕ}
    (e : Fin d → EuclideanSpace ℝ (Fin d)) (t : StiefelParam d k → ℝ) (i : Fin k) :
    EuclideanSpace ℝ (Fin d) :=
  (if h : i.1 < d then e ⟨i.1, h⟩ else 0) +
    ∑ j : Fin d, if h : i.1 < j.1 then t ⟨i, j, h⟩ • e j else 0

/-- Definitional unfolding of `PaperLib.EuclideanSpace.stiefelRawVec`. -/
theorem EuclideanSpace.stiefelRawVec_def {d k : ℕ}
    (e : Fin d → EuclideanSpace ℝ (Fin d)) (t : StiefelParam d k → ℝ) :
    stiefelRawVec e t = fun i ↦
      (if h : i.1 < d then e ⟨i.1, h⟩ else 0) +
        ∑ j : Fin d, if h : i.1 < j.1 then t ⟨i, j, h⟩ • e j else 0 :=
  (rfl)

/-- Evaluation formula for `PaperLib.EuclideanSpace.stiefelRawVec`. -/
@[simp, grind =]
theorem EuclideanSpace.stiefelRawVec_apply {d k : ℕ}
    (e : Fin d → EuclideanSpace ℝ (Fin d)) (t : StiefelParam d k → ℝ) (i : Fin k) :
    stiefelRawVec e t i =
      (if h : i.1 < d then e ⟨i.1, h⟩ else 0) +
        ∑ j : Fin d, if h : i.1 < j.1 then t ⟨i, j, h⟩ • e j else 0 :=
  (rfl)

/-- Clamped Gram--Schmidt orthonormalization of `PaperLib.EuclideanSpace.stiefelRawVec e t`. -/
noncomputable def EuclideanSpace.clampedGramSchmidt {d k : ℕ}
    (e : Fin d → EuclideanSpace ℝ (Fin d)) (t : StiefelParam d k → ℝ) :
    Fin k → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ Nat.lt_wfRel.wf.fix
    (fun (a : ℕ) (rec : ∀ b, Nat.lt_wfRel.rel b a → b < k → EuclideanSpace ℝ (Fin d))
      (ha : a < k) ↦
      let v := stiefelRawVec e t ⟨a, ha⟩
      clampNormalize (v - ∑ l : Fin a,
        inner ℝ (rec l.1 l.2 (lt_trans l.2 ha)) v • rec l.1 l.2 (lt_trans l.2 ha)))
    i.1 i.2

/-- Definitional unfolding of `PaperLib.EuclideanSpace.clampedGramSchmidt`. -/
theorem EuclideanSpace.clampedGramSchmidt_def {d k : ℕ}
    (e : Fin d → EuclideanSpace ℝ (Fin d)) (t : StiefelParam d k → ℝ) :
    clampedGramSchmidt e t = fun i ↦ Nat.lt_wfRel.wf.fix
      (fun (a : ℕ) (rec : ∀ b, Nat.lt_wfRel.rel b a → b < k → EuclideanSpace ℝ (Fin d))
        (ha : a < k) ↦
        let v := stiefelRawVec e t ⟨a, ha⟩
        clampNormalize (v - ∑ l : Fin a,
          inner ℝ (rec l.1 l.2 (lt_trans l.2 ha)) v • rec l.1 l.2 (lt_trans l.2 ha)))
      i.1 i.2 :=
  (rfl)

/-- Recursive Gram--Schmidt identity for `PaperLib.EuclideanSpace.clampedGramSchmidt`. -/
theorem EuclideanSpace.clampedGramSchmidt_apply {d k : ℕ}
    (e : Fin d → EuclideanSpace ℝ (Fin d)) (t : StiefelParam d k → ℝ) (i : Fin k) :
    clampedGramSchmidt e t i =
      clampNormalize (stiefelRawVec e t i - ∑ l : Fin i.1,
        inner ℝ (clampedGramSchmidt e t ⟨l.1, lt_trans l.2 i.2⟩) (stiefelRawVec e t i) •
          clampedGramSchmidt e t ⟨l.1, lt_trans l.2 i.2⟩) := by
  rw [clampedGramSchmidt_def]
  dsimp only
  rw [WellFounded.fix_eq]

/-- Every output vector of `PaperLib.EuclideanSpace.clampedGramSchmidt` has norm at most `1`. -/
theorem EuclideanSpace.norm_clampedGramSchmidt_le_one {d k : ℕ}
    (e : Fin d → EuclideanSpace ℝ (Fin d)) (t : StiefelParam d k → ℝ) (i : Fin k) :
    ‖clampedGramSchmidt e t i‖ ≤ 1 := by
  rw [clampedGramSchmidt_apply]
  exact norm_clampNormalize_le_one _

private lemma stiefelRawVec_bounded_lipschitz {d k : ℕ}
    (e : Fin d → EuclideanSpace ℝ (Fin d)) (i : Fin k) :
    ∃ M : ℝ, ∃ K : ℝ≥0, (∀ t ∈ EuclideanSpace.stiefelBox d k,
      ‖EuclideanSpace.stiefelRawVec e t i‖ ≤ M) ∧
      LipschitzOnWith K (fun t ↦ EuclideanSpace.stiefelRawVec e t i)
        (EuclideanSpace.stiefelBox d k) := by
  have he_sum : ∃ M : ℝ, ∀ t ∈ EuclideanSpace.stiefelBox d k,
      ‖∑ j : Fin d, if h : i.1 < j.1 then t ⟨i, j, h⟩ • e j else 0‖ ≤ M := by
    refine ⟨∑ j : Fin d, (2 * (k : ℝ)) * ‖e j‖, fun t ht ↦ ?_⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs with h
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ht _) (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg _)
  obtain ⟨Ms, hMs⟩ := he_sum
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)), ∃ K : ℝ≥0,
      LipschitzOnWith K
        (fun t : EuclideanSpace.StiefelParam d k → ℝ ↦
          if h : i.1 < j.1 then t ⟨i, j, h⟩ • e j else 0)
        (EuclideanSpace.stiefelBox d k) := fun j _ ↦ by
    by_cases h : i.1 < j.1
    · simp only [h, ↓reduceDIte]
      refine ⟨‖e j‖₊, LipschitzOnWith.of_dist_le_mul fun t₁ _ t₂ _ ↦ ?_⟩
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have hcoord : |t₁ ⟨i, j, h⟩ - t₂ ⟨i, j, h⟩| ≤ dist t₁ t₂ := by
        simpa [Real.dist_eq] using dist_le_pi_dist t₁ t₂ ⟨i, j, h⟩
      calc
        |t₁ ⟨i, j, h⟩ - t₂ ⟨i, j, h⟩| * ‖e j‖
          ≤ dist t₁ t₂ * ‖e j‖ := mul_le_mul_of_nonneg_right hcoord (norm_nonneg (e j))
        _ = (‖e j‖₊ : ℝ) * dist t₁ t₂ := by rw [coe_nnNorm, mul_comm]
    · simp only [h, ↓reduceDIte]
      exact ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩
  obtain ⟨Ks, hKs⟩ := lipschitzOnWith_finset_sum_vec Finset.univ hterm
  refine ⟨(if h : i.1 < d then ‖e ⟨i.1, h⟩‖ else 0) + Ms, Ks, fun t ht ↦ ?_, ?_⟩
  · rw [EuclideanSpace.stiefelRawVec_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hMs t ht))
    split_ifs <;> simp
  · simp_rw [EuclideanSpace.stiefelRawVec_apply]
    simpa only [zero_add] using
      lipschitzOnWith_add_vec (LipschitzWith.const _).lipschitzOnWith hKs

private lemma clampedGramSchmidt_bounded_lipschitz_nat {d k : ℕ}
    (e : Fin d → EuclideanSpace ℝ (Fin d)) :
    ∀ i : ℕ, ∀ hi : i < k, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun t ↦ EuclideanSpace.clampedGramSchmidt e t ⟨i, hi⟩)
        (EuclideanSpace.stiefelBox d k) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    obtain ⟨Mv, Kv, hMv, hKv⟩ := stiefelRawVec_bounded_lipschitz e ⟨i, hi⟩
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin i)), ∃ K : ℝ≥0,
        LipschitzOnWith K (fun t ↦
          inner ℝ (EuclideanSpace.clampedGramSchmidt e t ⟨l.1, lt_trans l.2 hi⟩)
            (EuclideanSpace.stiefelRawVec e t ⟨i, hi⟩) •
            EuclideanSpace.clampedGramSchmidt e t ⟨l.1, lt_trans l.2 hi⟩)
          (EuclideanSpace.stiefelBox d k) := fun l _ ↦ by
      obtain ⟨Kl, hKl⟩ := ih l.1 l.2 (lt_trans l.2 hi)
      have hl_bd : ∀ t ∈ EuclideanSpace.stiefelBox d k,
          ‖EuclideanSpace.clampedGramSchmidt e t ⟨l.1, lt_trans l.2 hi⟩‖ ≤ 1 :=
        fun t _ ↦ EuclideanSpace.norm_clampedGramSchmidt_le_one e t _
      have hin_bd : ∀ t ∈ EuclideanSpace.stiefelBox d k,
          |inner ℝ (EuclideanSpace.clampedGramSchmidt e t ⟨l.1, lt_trans l.2 hi⟩)
            (EuclideanSpace.stiefelRawVec e t ⟨i, hi⟩)| ≤ 1 * max Mv 0 := fun t ht ↦
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hl_bd t ht) ((hMv t ht).trans (le_max_left _ _))
            (norm_nonneg _) zero_le_one)
      have hin_lip := lipschitzOnWith_inner_vec hl_bd hMv hKl hKv
      exact ⟨_, lipschitzOnWith_smul_vec hin_bd hl_bd hin_lip hKl⟩
    obtain ⟨Ksum, hKsum⟩ := lipschitzOnWith_finset_sum_vec Finset.univ hterm
    refine ⟨4 * (Kv + Ksum), ?_⟩
    have hsub := lipschitzOnWith_sub_vec hKv hKsum
    have hcomp := lipschitzWith_clampNormalize.comp_lipschitzOnWith hsub
    intro t₁ ht₁ t₂ ht₂
    dsimp only
    rw [EuclideanSpace.clampedGramSchmidt_apply, EuclideanSpace.clampedGramSchmidt_apply]
    exact hcomp ht₁ ht₂

/-- On `PaperLib.EuclideanSpace.stiefelBox d k`, the clamped Gram--Schmidt map
`PaperLib.EuclideanSpace.clampedGramSchmidt e` is Lipschitz. -/
theorem EuclideanSpace.lipschitzOnWith_clampedGramSchmidt {d k : ℕ}
    (e : Fin d → EuclideanSpace ℝ (Fin d)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (clampedGramSchmidt e) (stiefelBox d k) :=
  LipschitzOnWith.pi_of_forall fun i ↦ clampedGramSchmidt_bounded_lipschitz_nat e i.1 i.2

/-- Local surjectivity of `PaperLib.EuclideanSpace.clampedGramSchmidt e` on
`PaperLib.EuclideanSpace.stiefelBox`: every orthonormal `k`-frame `u` within `< 1 / (4 * k)` of the
first `k` vectors of an orthonormal basis `e` is of the form `clampedGramSchmidt e t` for some
`t ∈ stiefelBox d k`. -/
theorem EuclideanSpace.clampedGramSchmidt_surjective_of_near {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {e : Fin d → EuclideanSpace ℝ (Fin d)} (he : Orthonormal ℝ e)
    {u : Fin k → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u)
    (hclose : ∀ i : Fin k, ‖u i - e (Fin.castLE hkd i)‖ < 1 / (4 * (k : ℝ))) :
    ∃ t ∈ stiefelBox d k, clampedGramSchmidt e t = u := by
  have horth_basis : ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)), ⇑b = e := by
    have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range e)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_span_eq_card he.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin]
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range e) := (Submodule.eq_top_of_finrank_eq hfr).ge
    exact ⟨OrthonormalBasis.mk he hsp, OrthonormalBasis.coe_mk he hsp⟩
  obtain ⟨b, hb⟩ := horth_basis
  have hrep : ∀ x : EuclideanSpace ℝ (Fin d), ∑ j : Fin d, inner ℝ (e j) x • e j = x := by
    intro x
    simpa [hb] using b.sum_repr' x
  have hlam : ∀ i : Fin k, ∃ lam : Fin (i.1 + 1) → ℝ,
      ‖lam‖ ≤ 4 / 3 ∧ (2 / 3 : ℝ) ≤ lam ⟨i.1, Nat.lt_succ_self i.1⟩ ∧
      ∀ m : Fin (i.1 + 1),
        inner ℝ (e (Fin.castLE (by omega) m))
          (∑ l : Fin (i.1 + 1), lam l • u ⟨l.1, by omega⟩) =
          if m.1 = i.1 then 1 else 0 := by
    intro i
    let A : Matrix (Fin (i.1 + 1)) (Fin (i.1 + 1)) ℝ :=
      fun m l ↦ inner ℝ (e (Fin.castLE (by omega) m)) (u ⟨l.1, by omega⟩)
    have hdiff_bound : ∀ x : Fin (i.1 + 1) → ℝ,
        ‖A.mulVec x - x‖ ≤ (1 / 4 : ℝ) * ‖x‖ := fun x ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro m
      have hcoord : (A.mulVec x - x) m =
          ∑ l : Fin (i.1 + 1),
            inner ℝ (e (Fin.castLE (by omega) m))
              (u ⟨l.1, by omega⟩ - e (Fin.castLE (by omega) l)) * x l := by
        rw [Pi.sub_apply, Matrix.mulVec, dotProduct]
        have h1 : (∑ l : Fin (i.1 + 1),
            inner ℝ (e (Fin.castLE (by omega) m)) (e (Fin.castLE (by omega) l)) * x l) =
            x m := by
          rw [Finset.sum_eq_single m]
          · have hself : inner ℝ (e (Fin.castLE (by omega) m))
                (e (Fin.castLE (by omega) m)) = 1 := by
              rw [real_inner_self_eq_norm_sq, he.1, one_pow]
            rw [hself, one_mul]
          · intro l _ hl
            have hne : (Fin.castLE (by omega) m : Fin d) ≠ Fin.castLE (by omega) l :=
              fun hEq ↦ hl (Fin.ext (congrArg Fin.val hEq).symm)
            rw [he.2 hne, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        rw [← h1]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [A]
        rw [inner_sub_right, sub_mul]
      rw [Real.norm_eq_abs, hcoord]
      calc
        |∑ l : Fin (i.1 + 1),
            inner ℝ (e (Fin.castLE (by omega) m))
              (u ⟨l.1, by omega⟩ - e (Fin.castLE (by omega) l)) * x l|
          ≤ ∑ l : Fin (i.1 + 1),
              |inner ℝ (e (Fin.castLE (by omega) m))
                (u ⟨l.1, by omega⟩ - e (Fin.castLE (by omega) l)) * x l| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin (i.1 + 1), (1 / (4 * (k : ℝ))) * ‖x‖ := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul ?_ (norm_le_pi_norm x l) (abs_nonneg _) (by positivity)
          have hcs := abs_real_inner_le_norm (e (Fin.castLE (by omega) m))
            (u ⟨l.1, by omega⟩ - e (Fin.castLE (by omega) l))
          rw [he.1, one_mul] at hcs
          exact hcs.trans (hclose ⟨l.1, by omega⟩).le
        _ = ((i.1 + 1 : ℕ) : ℝ) * (1 / (4 * (k : ℝ))) * ‖x‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (k : ℝ) * (1 / (4 * (k : ℝ))) * ‖x‖ := by
          gcongr
          exact_mod_cast (by omega : i.1 + 1 ≤ k)
        _ = (1 / 4 : ℝ) * ‖x‖ := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          field_simp [hk0]
    have hinj : Function.Injective A.mulVec := by
      intro x y hxy
      rw [← sub_eq_zero]
      have h0 : A.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      have hbd := hdiff_bound (x - y)
      rw [h0, zero_sub, norm_neg] at hbd
      have hnorm0 : ‖x - y‖ = 0 := by linarith [norm_nonneg (x - y)]
      exact norm_eq_zero.mp hnorm0
    have hunit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hinj
    have hsurj : Function.Surjective A.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr hunit
    let rhs : Fin (i.1 + 1) → ℝ := fun m ↦ if m.1 = i.1 then 1 else 0
    obtain ⟨lam, hlam_eq⟩ := hsurj rhs
    have hlam_diff := hdiff_bound lam
    rw [hlam_eq] at hlam_diff
    have hrhs_norm : ‖rhs‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun m ↦ ?_) ?_
      · dsimp only [rhs]; split_ifs <;> norm_num
      · simpa [rhs] using norm_le_pi_norm rhs ⟨i.1, Nat.lt_succ_self i.1⟩
    have hlam_norm : ‖lam‖ ≤ 4 / 3 := by
      have htri : ‖lam‖ - ‖rhs‖ ≤ ‖rhs - lam‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le lam rhs
      rw [hrhs_norm] at htri
      linarith
    have hlam_last : (2 / 3 : ℝ) ≤ lam ⟨i.1, Nat.lt_succ_self i.1⟩ := by
      have hcoord := norm_le_pi_norm (rhs - lam) ⟨i.1, Nat.lt_succ_self i.1⟩
      rw [Real.norm_eq_abs, Pi.sub_apply] at hcoord
      have hr : rhs ⟨i.1, Nat.lt_succ_self i.1⟩ = 1 := by simp only [rhs, ↓reduceIte]
      rw [hr] at hcoord
      have h1 : |1 - lam ⟨i.1, Nat.lt_succ_self i.1⟩| ≤ 1 / 3 := by linarith
      linarith [(abs_le.mp h1).2]
    refine ⟨lam, hlam_norm, hlam_last, fun m ↦ ?_⟩
    have hm_eq := congr_fun hlam_eq m
    dsimp only [rhs] at hm_eq
    rw [← hm_eq, Matrix.mulVec, dotProduct, inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_right, mul_comm]
  choose lam hlam_norm hlam_last hlam_inner using hlam
  let wVec : Fin k → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ ∑ l : Fin (i.1 + 1), lam i l • u ⟨l.1, by omega⟩
  have hwVec_norm : ∀ i : Fin k, ‖wVec i‖ ≤ 2 * (k : ℝ) := fun i ↦ by
    have hsq : ‖wVec i‖ ^ 2 = ∑ l : Fin (i.1 + 1), lam i l ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [wVec]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single l]
      · rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hu.1, one_pow,
          mul_one, sq]
      · intro r _ hr
        have hne : (⟨r.1, by omega⟩ : Fin k) ≠ ⟨l.1, by omega⟩ :=
          fun hEq ↦ hr (Fin.ext (by simpa using congrArg Fin.val hEq))
        rw [real_inner_smul_left, inner_smul_right, hu.2 hne.symm, mul_zero, mul_zero]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    have hsq_le : ‖wVec i‖ ^ 2 ≤ (2 * (k : ℝ)) ^ 2 := by
      rw [hsq]
      calc
        ∑ l : Fin (i.1 + 1), lam i l ^ 2
          ≤ ∑ _l : Fin (i.1 + 1), (4 / 3 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have hl : |lam i l| ≤ 4 / 3 :=
              (norm_le_pi_norm (lam i) l).trans (hlam_norm i)
            rw [← sq_abs (lam i l)]
            nlinarith [abs_nonneg (lam i l)]
        _ = ((i.1 + 1 : ℕ) : ℝ) * (4 / 3 : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (k : ℝ) * 4 := by
          refine mul_le_mul (by exact_mod_cast (by omega : i.1 + 1 ≤ k)) (by norm_num)
            (by positivity) (by positivity)
        _ ≤ (2 * (k : ℝ)) ^ 2 := by
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith
    have h2k : 0 ≤ 2 * (k : ℝ) := by positivity
    nlinarith [norm_nonneg (wVec i)]
  let t : StiefelParam d k → ℝ := fun p ↦ inner ℝ (e p.col) (wVec p.row)
  have ht_mem : t ∈ stiefelBox d k := fun p ↦ by
    have hcs := abs_real_inner_le_norm (e p.col) (wVec p.row)
    rw [he.1, one_mul] at hcs
    exact hcs.trans (hwVec_norm p.row)
  have hraw : ∀ i : Fin k, stiefelRawVec e t i = wVec i := fun i ↦ by
    have h1 := (hrep (wVec i)).symm
    have hdi : i.1 < d := lt_of_lt_of_le i.2 hkd
    have hSplit :
        (∑ j : Fin d, inner ℝ (e j) (wVec i) • e j) =
          e ⟨i.1, hdi⟩ + ∑ j : Fin d, if h : i.1 < j.1 then t ⟨i, j, h⟩ • e j else 0 := by
      have hsub_le : ∀ j : Fin d, j.1 ≤ i.1 →
          inner ℝ (e j) (wVec i) • e j = if j.1 = i.1 then e ⟨i.1, hdi⟩ else 0 := fun j hj ↦ by
        have hval := hlam_inner i ⟨j.1, by omega⟩
        change inner ℝ (e ⟨j.1, j.2⟩) (wVec i) = if j.1 = i.1 then 1 else 0 at hval
        rw [Fin.eta] at hval
        rw [hval]
        split_ifs with heq
        · have hjeq : j = ⟨i.1, hdi⟩ := Fin.ext heq
          subst hjeq
          simp
        · simp
      rw [← Finset.sum_add_sum_compl (Finset.univ.filter fun j : Fin d ↦ j.1 ≤ i.1)]
      have hleft :
          (∑ j ∈ Finset.univ.filter fun j : Fin d ↦ j.1 ≤ i.1,
            inner ℝ (e j) (wVec i) • e j) = e ⟨i.1, hdi⟩ := by
        rw [Finset.sum_congr rfl fun j hj ↦ hsub_le j (Finset.mem_filter.mp hj).2]
        rw [Finset.sum_eq_single ⟨i.1, hdi⟩]
        · simp
        · intro j _ hjne
          have hjne' : j.1 ≠ i.1 := fun hEq ↦ hjne (Fin.ext hEq)
          simp [hjne']
        · intro hi_not
          exfalso
          exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
      have hright :
          (∑ j ∈ (Finset.univ.filter fun j : Fin d ↦ j.1 ≤ i.1)ᶜ,
            inner ℝ (e j) (wVec i) • e j) =
            ∑ j : Fin d, if h : i.1 < j.1 then t ⟨i, j, h⟩ • e j else 0 := by
        have hcompl : (Finset.univ.filter fun j : Fin d ↦ j.1 ≤ i.1)ᶜ =
            Finset.univ.filter fun j : Fin d ↦ i.1 < j.1 := by
          ext j; simp
        have hite_eq : (∑ j : Fin d, if h : i.1 < j.1 then t ⟨i, j, h⟩ • e j else 0) =
            ∑ j : Fin d, if i.1 < j.1 then inner ℝ (e j) (wVec i) • e j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> rfl
        rw [hcompl, hite_eq, ← Finset.sum_filter]
      rw [hleft, hright]
    rw [h1, hSplit, stiefelRawVec_apply]
    simp only [hdi, ↓reduceDIte]
  have hclamped : ∀ i : ℕ, ∀ hi : i < k, clampedGramSchmidt e t ⟨i, hi⟩ = u ⟨i, hi⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      rw [clampedGramSchmidt_apply, hraw ⟨i, hi⟩]
      have hsub_eq :
          wVec ⟨i, hi⟩ -
            ∑ l : Fin i,
              inner ℝ (clampedGramSchmidt e t ⟨l.1, lt_trans l.2 hi⟩) (wVec ⟨i, hi⟩) •
                clampedGramSchmidt e t ⟨l.1, lt_trans l.2 hi⟩ =
            lam ⟨i, hi⟩ ⟨i, Nat.lt_succ_self i⟩ • u ⟨i, hi⟩ := by
        have ih_sum :
            (∑ l : Fin i,
              inner ℝ (clampedGramSchmidt e t ⟨l.1, lt_trans l.2 hi⟩) (wVec ⟨i, hi⟩) •
                clampedGramSchmidt e t ⟨l.1, lt_trans l.2 hi⟩) =
              ∑ l : Fin i, lam ⟨i, hi⟩ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ •
                u ⟨l.1, lt_trans l.2 hi⟩ := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [ih l.1 l.2 (lt_trans l.2 hi)]
          have hin : inner ℝ (u ⟨l.1, lt_trans l.2 hi⟩) (wVec ⟨i, hi⟩) =
              lam ⟨i, hi⟩ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ := by
            dsimp only [wVec]
            rw [inner_sum, Finset.sum_eq_single ⟨l.1, Nat.lt_succ_of_lt l.2⟩]
            · rw [inner_smul_right, real_inner_self_eq_norm_sq, hu.1, one_pow, mul_one]
            · intro r _ hr
              have hne : (⟨l.1, lt_trans l.2 hi⟩ : Fin k) ≠ ⟨r.1, by omega⟩ :=
                fun hEq ↦ hr (Fin.ext (by simpa using congrArg Fin.val hEq)).symm
              rw [inner_smul_right, hu.2 hne, mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hin]
        rw [ih_sum]
        dsimp only [wVec]
        rw [Fin.sum_univ_castSucc]
        have hcast :
            (∑ x : Fin i, lam ⟨i, hi⟩ x.castSucc • u ⟨x.castSucc.1, by omega⟩) =
              ∑ l : Fin i, lam ⟨i, hi⟩ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ •
                u ⟨l.1, lt_trans l.2 hi⟩ :=
          Finset.sum_congr rfl fun l _ ↦ rfl
        rw [hcast, add_sub_cancel_left]
        rfl
      rw [hsub_eq]
      have hlam_pos : 0 < lam ⟨i, hi⟩ ⟨i, Nat.lt_succ_self i⟩ := by
        linarith [hlam_last ⟨i, hi⟩]
      have hnorm : (1 / 2 : ℝ) ≤ ‖lam ⟨i, hi⟩ ⟨i, Nat.lt_succ_self i⟩ • u ⟨i, hi⟩‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos, hu.1, mul_one]
        linarith [hlam_last ⟨i, hi⟩]
      rw [clampNormalize_eq_inv_smul hnorm, norm_smul, Real.norm_eq_abs,
        abs_of_pos hlam_pos, hu.1, mul_one, inv_smul_smul₀ hlam_pos.ne']
  exact ⟨t, ht_mem, funext fun i ↦ hclamped i.1 i.2⟩

/-- Orthonormal basis of `EuclideanSpace ℝ (Fin d)` produced by applying Gram--Schmidt
orthonormalization to a rational `d`-tuple `q : Fin d → (Fin d → ℚ)`. -/
noncomputable def EuclideanSpace.ratOrthoBasis {d : ℕ} (q : Fin d → (Fin d → ℚ)) :
    Fin d → EuclideanSpace ℝ (Fin d) :=
  InnerProductSpace.gramSchmidtNormed ℝ fun i ↦ WithLp.toLp 2 fun j ↦ (q i j : ℝ)

/-- Definitional unfolding of `PaperLib.EuclideanSpace.ratOrthoBasis`. -/
theorem EuclideanSpace.ratOrthoBasis_def {d : ℕ} (q : Fin d → (Fin d → ℚ)) :
    ratOrthoBasis q =
      InnerProductSpace.gramSchmidtNormed ℝ fun i ↦ WithLp.toLp 2 fun j ↦ (q i j : ℝ) :=
  (rfl)

/-- If the real lift of a rational `d`-tuple `q` is linearly independent, then
`PaperLib.EuclideanSpace.ratOrthoBasis q` is an orthonormal `d`-frame. -/
theorem EuclideanSpace.orthonormal_ratOrthoBasis_of_linearIndependent {d : ℕ}
    {q : Fin d → (Fin d → ℚ)}
    (hli : LinearIndependent ℝ fun i ↦ (WithLp.toLp 2 fun j ↦ (q i j : ℝ) :
      EuclideanSpace ℝ (Fin d))) :
    Orthonormal ℝ (ratOrthoBasis q) := by
  rw [ratOrthoBasis_def]
  exact InnerProductSpace.gramSchmidtNormed_orthonormal hli

private lemma linearIndependent_of_near_orthonormal {d : ℕ}
    {b v : Fin d → EuclideanSpace ℝ (Fin d)} (hb : Orthonormal ℝ b)
    (hclose : ∀ i : Fin d, ‖v i - b i‖ < 1 / ((d : ℝ) + 1)) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hci
  let cMax : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ |c j|
  have hcMax_pos : 0 < cMax :=
    lt_of_lt_of_le (abs_pos.mpr hci) (Finset.le_sup' (fun j ↦ |c j|) (Finset.mem_univ i))
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ |c j|
  have hsum : inner ℝ (b j₀) (∑ j : Fin d, c j • v j) = 0 := by rw [hc, inner_zero_right]
  rw [inner_sum] at hsum
  have hcoord : c j₀ = -∑ j : Fin d, c j * inner ℝ (b j₀) (v j - b j) := by
    have h1 : (∑ j : Fin d, c j * inner ℝ (b j₀) (b j)) = c j₀ := by
      rw [Finset.sum_eq_single j₀]
      · rw [real_inner_self_eq_norm_sq, hb.1, one_pow, mul_one]
      · intro j _ hj; rw [hb.2 hj.symm, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    have h2 : (∑ j : Fin d, inner ℝ (b j₀) (c j • v j)) =
        ∑ j : Fin d, c j * inner ℝ (b j₀) (v j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right]
    rw [h2] at hsum
    have h3 : (∑ j : Fin d, c j * inner ℝ (b j₀) (v j - b j)) =
        (∑ j : Fin d, c j * inner ℝ (b j₀) (v j)) - c j₀ := by
      rw [← h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sub_right, mul_sub]
    linarith
  have hlt : |c j₀| < cMax := by
    rw [hcoord, abs_neg]
    calc
      |∑ j : Fin d, c j * inner ℝ (b j₀) (v j - b j)|
        ≤ ∑ j : Fin d, |c j * inner ℝ (b j₀) (v j - b j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, cMax * ‖v j - b j‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul (Finset.le_sup' (fun r ↦ |c r|) (Finset.mem_univ j)) ?_
          (abs_nonneg _) (by positivity)
        simpa [hb.1] using abs_real_inner_le_norm (b j₀) (v j - b j)
      _ < ∑ _j : Fin d, cMax * (1 / ((d : ℝ) + 1)) := by
        have hd_pos : 0 < d := Fin.pos j₀
        refine Finset.sum_lt_sum (fun j _ ↦
          mul_le_mul_of_nonneg_left (hclose j).le hcMax_pos.le) ?_
        exact ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hclose j₀) hcMax_pos⟩
      _ = cMax * ((d : ℝ) / ((d : ℝ) + 1)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < cMax * 1 := by
        gcongr
        rw [div_lt_one (by positivity)]
        linarith
      _ = cMax := mul_one _
  linarith

/-- Every orthonormal `k`-frame `u` in `EuclideanSpace ℝ (Fin d)` (`1 ≤ k ≤ d`) lies within
`< 1 / (4 * k)` of the first `k` vectors of some rational Gram--Schmidt orthonormal basis
`PaperLib.EuclideanSpace.ratOrthoBasis q`. -/
theorem EuclideanSpace.exists_ratOrthoBasis_near {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {u : Fin k → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u) :
    ∃ q : Fin d → (Fin d → ℚ),
      Orthonormal ℝ (ratOrthoBasis q) ∧
      ∀ i : Fin k, ‖u i - ratOrthoBasis q (Fin.castLE hkd i)‖ < 1 / (4 * (k : ℝ)) := by
  let v0 : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ if h : j.1 < k then u ⟨j.1, h⟩ else 0
  let s0 : Set (Fin d) := {j | j.1 < k}
  have hv0 : Orthonormal ℝ (s0.domRestrict v0) := by
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · have hi : i.1.1 < k := i.2
      simp [v0, hi, hu.1]
    · have hi : i.1.1 < k := i.2
      have hj : j.1.1 < k := j.2
      have hij' : (⟨i.1.1, hi⟩ : Fin k) ≠ ⟨j.1.1, hj⟩ :=
        fun hEq ↦ hij (Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hEq)))
      simp [v0, hi, hj, hu.2 hij']
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv0.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb_eq : ∀ i : Fin k, b (Fin.castLE hkd i) = u i := fun i ↦ by
    have hmem : Fin.castLE hkd i ∈ s0 := i.2
    have := hb (Fin.castLE hkd i) hmem
    simpa [v0, i.2] using this
  have hcont : ContinuousAt
      (fun y : Fin d → EuclideanSpace ℝ (Fin d) ↦
        InnerProductSpace.gramSchmidtNormed ℝ y) ⇑b := by
    rw [continuousAt_pi]
    intro j
    exact ContinuousAt.gramSchmidtNormed
      (E := EuclideanSpace ℝ (Fin d)) (X := Fin d → EuclideanSpace ℝ (Fin d))
      (v := fun i y ↦ y i) j (fun i _ ↦ (continuous_apply i).continuousAt)
      (b.orthonormal.linearIndependent.linearIndepOn _)
  have hgs_self : InnerProductSpace.gramSchmidtNormed ℝ (⇑b) = ⇑b := by
    funext j
    exact InnerProductSpace.gramSchmidtNormed_eq_self_of_inner_eq_zero
      (fun i hij ↦ b.orthonormal.2 hij.ne) (b.orthonormal.1 j)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hε_pos : (0 : ℝ) < 1 / (4 * (k : ℝ)) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (1 / (4 * (k : ℝ))) hε_pos
  let δ' : ℝ := min δ (1 / ((d : ℝ) + 1))
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by positivity)
  have hrat : ∀ i j : Fin d, ∃ qij : ℚ,
      |((qij : ℝ) - b i j)| < δ' / ((d : ℝ) + 1) := fun i j ↦ by
    obtain ⟨qij, hq1, hq2⟩ := exists_rat_btwn
      (by linarith [div_pos hδ'_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1)] :
        b i j - δ' / ((d : ℝ) + 1) < b i j + δ' / ((d : ℝ) + 1))
    exact ⟨qij, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat
  let liftq : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ WithLp.toLp 2 fun j ↦ (q i j : ℝ)
  have hq_norm : ∀ i : Fin d, ‖liftq i - b i‖ < δ' := fun i ↦ by
    have hsq : ‖liftq i - b i‖ ^ 2 < δ' ^ 2 := by
      have heq : ‖liftq i - b i‖ ^ 2 = ∑ j : Fin d, ((q i j : ℝ) - b i j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        rfl
      rw [heq]
      calc
        ∑ j : Fin d, ((q i j : ℝ) - b i j) ^ 2
          ≤ ∑ _j : Fin d, (δ' / ((d : ℝ) + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← sq_abs]
            nlinarith [abs_nonneg ((q i j : ℝ) - b i j), hq i j]
        _ = (d : ℝ) * (δ' / ((d : ℝ) + 1)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ < ((d : ℝ) + 1) ^ 2 * (δ' / ((d : ℝ) + 1)) ^ 2 := by
          have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          have hlt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith
          have hpos_sq : 0 < (δ' / ((d : ℝ) + 1)) ^ 2 := by positivity
          exact mul_lt_mul_of_pos_right hlt hpos_sq
        _ = δ' ^ 2 := by
          have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hd1]
    nlinarith [norm_nonneg (liftq i - b i)]
  have hli : LinearIndependent ℝ liftq :=
    linearIndependent_of_near_orthonormal b.orthonormal fun i ↦
      (hq_norm i).trans_le (min_le_right _ _)
  have hdist : dist liftq ⇑b < δ := by
    rw [dist_pi_lt_iff hδ_pos]
    intro i
    rw [dist_eq_norm]
    exact (hq_norm i).trans_le (min_le_left _ _)
  have hgs_dist := hδ hdist
  rw [hgs_self] at hgs_dist
  refine ⟨q, orthonormal_ratOrthoBasis_of_linearIndependent hli, fun i ↦ ?_⟩
  rw [← hb_eq i, ← dist_eq_norm, dist_comm]
  exact (dist_le_pi_dist (ratOrthoBasis q) ⇑b (Fin.castLE hkd i)).trans_lt hgs_dist

/-! ### 4. Slab Measure Bound and Walsh Moment Lipschitz Continuity -/

/-- Upper bound on the Lebesgue measure of the intersection of a closed ball `closedBall 0 R₀` with
a hyperplane slab `{x | |inner ℝ u x - c| ≤ η}` for any unit vector `u` (`1 ≤ d`). -/
theorem MeasureTheory.volume_inter_closedBall_slab_le {d : ℕ} (hd : 1 ≤ d)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (c : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    volume {x : EuclideanSpace ℝ (Fin d) |
      x ∈ Metric.closedBall 0 R₀ ∧ |inner ℝ u x - c| ≤ η} ≤
      ENNReal.ofReal (2 * η * (2 * R₀) ^ (d - 1)) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let s₀ : Set (Fin d) := {i₀}
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun _ ↦ u
  have hv : Orthonormal ℝ (s₀.domRestrict v) := by
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · simpa [v] using hu
    · exfalso
      have hi : i.1 = i₀ := i.2
      have hj : j.1 = i₀ := j.2
      exact hij (Subtype.ext (hi.trans hj.symm))
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b i₀ = u := by
    simpa [v] using hb i₀ (Set.mem_singleton i₀)
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).comp
      b.measurePreserving_measurableEquiv
  let box : Set (Fin d → ℝ) :=
    Set.univ.pi fun j : Fin d ↦ if j = i₀ then Set.Icc (c - η) (c + η) else Set.Icc (-R₀) R₀
  have hbox_meas : MeasurableSet box := by
    refine MeasurableSet.univ_pi fun j ↦ ?_
    split_ifs <;> exact measurableSet_Icc
  have hsub : {x : EuclideanSpace ℝ (Fin d) |
      x ∈ Metric.closedBall 0 R₀ ∧ |inner ℝ u x - c| ≤ η} ⊆ e ⁻¹' box := by
    intro x ⟨hxR, hxη⟩
    rw [Set.mem_preimage, Set.mem_pi]
    intro j _
    have he_apply : e x j = inner ℝ (b j) x := by
      change (b.repr x) j = inner ℝ (b j) x
      exact b.repr_apply_apply x j
    rw [he_apply]
    split_ifs with hj
    · subst hj
      rw [hb0, Set.mem_Icc]
      have hle := abs_sub_le_iff.mp hxη
      exact ⟨by linarith, by linarith⟩
    · rw [Set.mem_Icc]
      have hxnorm : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hxR
      have hcs : |inner ℝ (b j) x| ≤ R₀ := by
        calc
          |inner ℝ (b j) x| ≤ ‖b j‖ * ‖x‖ := abs_real_inner_le_norm (b j) x
          _ = 1 * ‖x‖ := by rw [b.orthonormal.1 j]
          _ ≤ R₀ := by linarith
      exact abs_le.mp hcs
  calc
    volume {x : EuclideanSpace ℝ (Fin d) |
        x ∈ Metric.closedBall 0 R₀ ∧ |inner ℝ u x - c| ≤ η}
      ≤ volume (e ⁻¹' box) := measure_mono hsub
    _ = volume box := he.measure_preimage hbox_meas.nullMeasurableSet
    _ = ∏ j : Fin d,
          volume (if j = i₀ then Set.Icc (c - η) (c + η) else Set.Icc (-R₀) R₀) :=
        volume_pi_pi _
    _ = volume (Set.Icc (c - η) (c + η)) *
          ∏ _j ∈ Finset.univ.erase i₀, volume (Set.Icc (-R₀) R₀) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
    _ = ENNReal.ofReal (2 * η) * (ENNReal.ofReal (2 * R₀)) ^ (d - 1) := by
        rw [Real.volume_Icc, Real.volume_Icc, Finset.prod_const, Finset.card_erase_of_mem
          (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        congr 1
        · congr 1; ring
        · congr 2; ring
    _ = ENNReal.ofReal (2 * η * (2 * R₀) ^ (d - 1)) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]

private noncomputable def coordSignLocal (c t : ℝ) : ℝ :=
  if c < t then 1 else if t < c then -1 else 0

private lemma norm_prod_coordSignLocal_le_one {d k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ) (I : Finset (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) :
    |∏ i ∈ I, coordSignLocal (c i) (inner ℝ (u i) x)| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  dsimp only [coordSignLocal]
  split_ifs <;> norm_num

private lemma integrable_walshIntegrandLocal {d k : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ]
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (c : Fin k → ℝ) (I : Finset (Fin k)) :
    Integrable (fun x ↦ ∏ i ∈ I, coordSignLocal (c i) (inner ℝ (u i) x)) μ := by
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      ∏ i ∈ I, coordSignLocal (c i) (inner ℝ (u i) x) := by
    refine Finset.measurable_prod I fun i _ ↦ ?_
    dsimp only [coordSignLocal]
    have hin : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ (u i) x := by fun_prop
    exact Measurable.ite (isOpen_lt continuous_const hin).measurableSet measurable_const
      (Measurable.ite (isOpen_lt hin continuous_const).measurableSet measurable_const
        measurable_const)
  refine ⟨hmeas.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := (1 : ℝ))
      (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  simpa only [Real.norm_eq_abs] using norm_prod_coordSignLocal_le_one u c I x

private lemma abs_sub_le_of_coordSignLocal_ne {c₁ t₁ c₂ t₂ : ℝ}
    (h : coordSignLocal c₁ t₁ ≠ coordSignLocal c₂ t₂) :
    |t₁ - c₁| ≤ |(t₁ - c₁) - (t₂ - c₂)| := by
  dsimp only [coordSignLocal] at h
  rcases lt_trichotomy c₁ t₁ with h1 | rfl | h1 <;>
    rcases lt_trichotomy c₂ t₂ with h2 | rfl | h2
  · exact absurd (by simp [h1, h2]) h
  · rw [abs_of_pos (sub_pos.mpr h1), sub_self, sub_zero, abs_of_pos (sub_pos.mpr h1)]
  · have hlt : t₂ - c₂ < 0 := sub_neg.mpr h2
    rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (by linarith)]
    linarith
  · rw [sub_self, abs_zero]
    exact abs_nonneg _
  · exact absurd (by simp) h
  · rw [sub_self, abs_zero]
    exact abs_nonneg _
  · have h1' : t₁ < c₁ := h1
    have hlt1 : ¬ c₁ < t₁ := not_lt.mpr h1'.le
    have hneg : t₁ - c₁ < 0 := sub_neg.mpr h1'
    have hpos : 0 < t₂ - c₂ := sub_pos.mpr h2
    rw [abs_of_neg hneg, abs_of_neg (by linarith)]
    linarith
  · have h1' : t₁ < c₁ := h1
    have hneg : t₁ - c₁ < 0 := sub_neg.mpr h1'
    rw [abs_of_neg hneg, sub_self, sub_zero, abs_of_neg hneg]
  · have h1' : ¬ c₁ < t₁ := not_lt.mpr h1.le
    have h2' : ¬ c₂ < t₂ := not_lt.mpr h2.le
    have h1'' : t₁ < c₁ := h1
    have h2'' : t₂ < c₂ := h2
    exact absurd (by simp [h1', h2', h1'', h2'']) h

/-- For a measurable subset `B` contained in `Metric.closedBall 0 R₀` (`1 ≤ d`), the signed Walsh
moment `(u, c) ↦ walshMoment (volume.restrict B) u c I` is Lipschitz on any set `s` whose normal
vectors satisfy `‖u i‖ = 1` for all `i ∈ I`. -/
theorem MeasureTheory.lipschitzOnWith_walshMoment_volume_restrict {d k : ℕ}
    (hd : 1 ≤ d) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBm : MeasurableSet B)
    (hB : B ⊆ Metric.closedBall 0 R₀) (I : Finset (Fin k))
    {s : Set ((Fin k → EuclideanSpace ℝ (Fin d)) × (Fin k → ℝ))}
    (hs : ∀ p ∈ s, ∀ i ∈ I, ‖p.1 i‖ = 1) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun p : (Fin k → EuclideanSpace ℝ (Fin d)) × (Fin k → ℝ) ↦
        walshMoment (volume.restrict B) p.1 p.2 I) s := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict B
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hB).trans_lt measure_closedBall_lt_top
  refine ⟨Real.toNNReal (4 * (I.card : ℝ) * (2 * R₀) ^ (d - 1) * (R₀ + 1)),
    LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  let u₁ := p₁.1
  let c₁ := p₁.2
  let u₂ := p₂.1
  let c₂ := p₂.2
  let η : ℝ := (R₀ + 1) * dist p₁ p₂
  have hη : 0 ≤ η := by positivity
  let S : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i ∈ I, {x | |inner ℝ (u₁ i) x - c₁ i| ≤ η}
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.biUnion I.countable_toSet fun i _ ↦ ?_
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ |inner ℝ (u₁ i) x - c₁ i| := by
      fun_prop
    exact (isClosed_le hc continuous_const).measurableSet
  let f : (Fin k → EuclideanSpace ℝ (Fin d)) × (Fin k → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p x ↦ ∏ i ∈ I, coordSignLocal (p.2 i) (inner ℝ (p.1 i) x)
  have hmatch : ∀ x ∈ B, x ∉ S → f p₁ x = f p₂ x := fun x hxB hxS ↦ by
    by_contra hne
    have hnot : ¬ ∀ i ∈ I, coordSignLocal (c₁ i) (inner ℝ (u₁ i) x) =
        coordSignLocal (c₂ i) (inner ℝ (u₂ i) x) :=
      fun hall ↦ hne (Finset.prod_congr rfl hall)
    push Not at hnot
    obtain ⟨i, hiI, hi_ne⟩ := hnot
    have hxR : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hB hxB
    have hdiff_le : |(inner ℝ (u₁ i) x - c₁ i) - (inner ℝ (u₂ i) x - c₂ i)| ≤ η := by
      calc
        |(inner ℝ (u₁ i) x - c₁ i) - (inner ℝ (u₂ i) x - c₂ i)|
          = |inner ℝ (u₁ i - u₂ i) x - (c₁ i - c₂ i)| := by rw [inner_sub_left]; ring_nf
        _ ≤ |inner ℝ (u₁ i - u₂ i) x| + |c₁ i - c₂ i| := abs_sub _ _
        _ ≤ ‖u₁ i - u₂ i‖ * ‖x‖ + |c₁ i - c₂ i| :=
          add_le_add (abs_real_inner_le_norm _ _) le_rfl
        _ ≤ dist u₁ u₂ * R₀ + dist c₁ c₂ := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul ((dist_le_pi_dist u₁ u₂ i).trans_eq' (dist_eq_norm _ _)) hxR
              (norm_nonneg _) dist_nonneg
          · simpa [Real.dist_eq] using dist_le_pi_dist c₁ c₂ i
        _ ≤ dist p₁ p₂ * R₀ + dist p₁ p₂ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hR₀) (le_max_right _ _)
        _ = η := by dsimp only [η]; ring
    have hslab : |inner ℝ (u₁ i) x - c₁ i| ≤ η :=
      (abs_sub_le_of_coordSignLocal_ne hi_ne).trans hdiff_le
    exact hxS (Set.mem_biUnion hiI hslab)
  have hbound : ∀ᵐ x ∂μ, |f p₁ x - f p₂ x| ≤ S.indicator (fun _ ↦ (2 : ℝ)) x := by
    filter_upwards [ae_restrict_mem hBm] with x hxB
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
      exact (abs_sub _ _).trans (by
        linarith [norm_prod_coordSignLocal_le_one u₁ c₁ I x,
          norm_prod_coordSignLocal_le_one u₂ c₂ I x])
    · rw [Set.indicator_of_notMem hxS, hmatch x hxB hxS, sub_self, abs_zero]
  have hint1 : Integrable (f p₁) μ := integrable_walshIntegrandLocal μ p₁.1 p₁.2 I
  have hint2 : Integrable (f p₂) μ := integrable_walshIntegrandLocal μ p₂.1 p₂.2 I
  have hwalsh_eq : ∀ p : (Fin k → EuclideanSpace ℝ (Fin d)) × (Fin k → ℝ),
      walshMoment μ p.1 p.2 I = ∫ x, f p x ∂μ := fun p ↦ by
    rw [walshMoment_def]; rfl
  have hS_real : μ.real S ≤ (I.card : ℝ) * (2 * η * (2 * R₀) ^ (d - 1)) := by
    have hle_enn : μ S ≤ ∑ i ∈ I, μ {x | |inner ℝ (u₁ i) x - c₁ i| ≤ η} :=
      measure_biUnion_finset_le _ _
    have hle_each : ∀ i ∈ I, μ.real {x | |inner ℝ (u₁ i) x - c₁ i| ≤ η} ≤
        2 * η * (2 * R₀) ^ (d - 1) := fun i hi ↦ by
      have hmi : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | |inner ℝ (u₁ i) x - c₁ i| ≤ η} :=
        (isClosed_le (by fun_prop : Continuous fun x ↦ |inner ℝ (u₁ i) x - c₁ i|)
          continuous_const).measurableSet
      have hμ_le : μ {x | |inner ℝ (u₁ i) x - c₁ i| ≤ η} ≤
          ENNReal.ofReal (2 * η * (2 * R₀) ^ (d - 1)) := by
        calc
          μ {x | |inner ℝ (u₁ i) x - c₁ i| ≤ η}
            = volume ({x | |inner ℝ (u₁ i) x - c₁ i| ≤ η} ∩ B) :=
              Measure.restrict_apply hmi
          _ ≤ volume {x : EuclideanSpace ℝ (Fin d) |
                x ∈ Metric.closedBall 0 R₀ ∧ |inner ℝ (u₁ i) x - c₁ i| ≤ η} :=
              measure_mono fun x ⟨hx1, hx2⟩ ↦ ⟨hB hx2, hx1⟩
          _ ≤ ENNReal.ofReal (2 * η * (2 * R₀) ^ (d - 1)) :=
              volume_inter_closedBall_slab_le hd hR₀ (hs p₁ hp₁ i hi) (c₁ i) hη
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal
    calc
      μ.real S
        ≤ (∑ i ∈ I, μ {x | |inner ℝ (u₁ i) x - c₁ i| ≤ η}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _) hle_enn
      _ = ∑ i ∈ I, μ.real {x | |inner ℝ (u₁ i) x - c₁ i| ≤ η} :=
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _
      _ ≤ ∑ _i ∈ I, (2 * η * (2 * R₀) ^ (d - 1)) :=
          Finset.sum_le_sum hle_each
      _ = (I.card : ℝ) * (2 * η * (2 * R₀) ^ (d - 1)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Real.dist_eq, hwalsh_eq p₁, hwalsh_eq p₂, ← integral_sub hint1 hint2]
  calc
    |∫ x, (f p₁ x - f p₂ x) ∂μ|
      ≤ ∫ x, |f p₁ x - f p₂ x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, S.indicator (fun _ ↦ (2 : ℝ)) x ∂μ :=
        integral_mono_ae (hint1.sub hint2).abs
          (Integrable.indicator (integrable_const (2 : ℝ)) hS_meas) hbound
    _ = 2 * μ.real S := by
        rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm]
    _ ≤ 2 * ((I.card : ℝ) * (2 * η * (2 * R₀) ^ (d - 1))) :=
        mul_le_mul_of_nonneg_left hS_real zero_le_two
    _ = (4 * (I.card : ℝ) * (2 * R₀) ^ (d - 1) * (R₀ + 1)) * dist p₁ p₂ := by
        dsimp only [η]; ring
    _ ≤ ((Real.toNNReal (4 * (I.card : ℝ) * (2 * R₀) ^ (d - 1) * (R₀ + 1)) : ℝ≥0) : ℝ) *
          dist p₁ p₂ :=
        mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg

end PaperLib
