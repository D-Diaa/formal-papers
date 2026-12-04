module

public import PaperLib.Optimization.SteepestDescent.DualNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Product Seminorms and Dual Block Norms

Block-product seminorm constructions on finite $L^2$-product inner product spaces `PiLp 2 E`
together with dual block norm aggregates, active maximizing block sets, and exact dual-seminorm
identities:

1. **Block-Product Seminorms (`Optimization`)**:
   - `Optimization.blockSumSeminorm` ($\|x\|_{\mathrm{sum}} = \sum_i p_i(x_i)$),
     `Optimization.blockMaxSeminorm` ($\|x\|_{\max} = \bigsqcup_i p_i(x_i)$), and
     `Optimization.blockL2Seminorm` ($\|x\|_{2,\mathrm{block}} = (\sum_i p_i(x_i)^2)^{1/2}$),
     with evaluation lemmas and preservation of `Seminorm.IsDefinite`.
2. **Dual Block Aggregates & Dual Norm Identities (`Optimization`)**:
   - `Optimization.blockMaxDualNorm`, `Optimization.blockSumDualNorm`,
     `Optimization.blockL2DualNorm`, and the active maximizing block set
     `Optimization.activeBlockSet` ($J(g) = \{i : p_{i,*}(g_i) = \|g\|_{\max,*}\}$).
   - Exact dual seminorm formulas `Optimization.dualNorm_blockSumSeminorm`,
     `Optimization.dualNorm_blockMaxSeminorm`, and `Optimization.dualNorm_blockL2Seminorm`.

## Main declarations

- **Block-product seminorms**:
  `Optimization.blockSumSeminorm`, `Optimization.blockSumSeminorm_def`,
  `Optimization.blockSumSeminorm_apply`, `Optimization.isDefinite_blockSumSeminorm`,
  `Optimization.blockMaxSeminorm`, `Optimization.blockMaxSeminorm_def`,
  `Optimization.blockMaxSeminorm_apply`, `Optimization.blockMaxSeminorm_eq_sup'`,
  `Optimization.le_blockMaxSeminorm`, `Optimization.blockMaxSeminorm_le`,
  `Optimization.blockMaxSeminorm_le_of_nonempty`, `Optimization.isDefinite_blockMaxSeminorm`,
  `Optimization.blockL2Seminorm`, `Optimization.blockL2Seminorm_def`,
  `Optimization.blockL2Seminorm_apply`, `Optimization.blockL2Seminorm_sq`,
  `Optimization.isDefinite_blockL2Seminorm`.
- **Dual block aggregates & dual norm formulas**:
  `Optimization.blockMaxDualNorm`, `Optimization.blockMaxDualNorm_def`,
  `Optimization.blockMaxDualNorm_eq_sup'`, `Optimization.le_blockMaxDualNorm`,
  `Optimization.blockMaxDualNorm_nonneg`, `Optimization.blockMaxDualNorm_le`,
  `Optimization.blockMaxDualNorm_zero`, `Optimization.blockSumDualNorm`,
  `Optimization.blockSumDualNorm_def`, `Optimization.blockSumDualNorm_nonneg`,
  `Optimization.blockSumDualNorm_zero`, `Optimization.blockL2DualNorm`,
  `Optimization.blockL2DualNorm_def`, `Optimization.blockL2DualNorm_sq`,
  `Optimization.blockL2DualNorm_nonneg`, `Optimization.blockL2DualNorm_zero`,
  `Optimization.activeBlockSet`, `Optimization.activeBlockSet_def`,
  `Optimization.mem_activeBlockSet_iff`, `Optimization.activeBlockSet_nonempty`,
  `Optimization.blockMaxDualNorm_pos_of_ne_zero`, `Optimization.dualNorm_blockSumSeminorm`,
  `Optimization.dualNorm_blockMaxSeminorm`, `Optimization.dualNorm_blockL2Seminorm`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Pointwise

namespace Optimization

section BlockSeminorms

variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

private lemma sum_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq [Fintype ι] (a b : ι → ℝ) :
    ∑ i, a i * b i ≤ Real.sqrt (∑ i, (a i) ^ 2) * Real.sqrt (∑ i, (b i) ^ 2) := by
  let va : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  let vb : EuclideanSpace ℝ ι := WithLp.toLp 2 b
  have hcs : ⟪va, vb⟫_ℝ ≤ ‖va‖ * ‖vb‖ := real_inner_le_norm va vb
  have hinner : ⟪va, vb⟫_ℝ = ∑ i, a i * b i := by
    simp [va, vb, PiLp.inner_apply, mul_comm]
  have hna : ‖va‖ = Real.sqrt (∑ i, (a i) ^ 2) := by
    simp [va, EuclideanSpace.norm_eq]
  have hnb : ‖vb‖ = Real.sqrt (∑ i, (b i) ^ 2) := by
    simp [vb, EuclideanSpace.norm_eq]
  simpa only [hinner, hna, hnb] using hcs

/-- The **block-sum seminorm** `x ↦ ∑ i, p i (x i)` on `PiLp 2 E`. -/
noncomputable def blockSumSeminorm [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) :
    Seminorm ℝ (PiLp 2 E) :=
  Seminorm.of (fun x : PiLp 2 E ↦ ∑ i, p i (x i))
    (fun x y ↦ by
      simp only [PiLp.add_apply]
      exact (Finset.sum_le_sum fun i _ ↦ map_add_le_add (p i) (x i) (y i)).trans_eq
        Finset.sum_add_distrib)
    (fun c x ↦ by
      simp only [PiLp.smul_apply, map_smul_eq_mul, Real.norm_eq_abs, Finset.mul_sum])

/-- Definitional unfolding of `Optimization.blockSumSeminorm`. -/
theorem blockSumSeminorm_def [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) (x : PiLp 2 E) :
    blockSumSeminorm p x = ∑ i, p i (x i) := rfl

/-- Evaluation of `Optimization.blockSumSeminorm` at `x : PiLp 2 E`. -/
@[simp, grind =]
theorem blockSumSeminorm_apply [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) (x : PiLp 2 E) :
    blockSumSeminorm p x = ∑ i, p i (x i) := rfl

/-- The block-sum seminorm is definite whenever every factor seminorm `p i` is definite. -/
theorem isDefinite_blockSumSeminorm [Fintype ι] {p : ∀ i, Seminorm ℝ (E i)}
    (hp : ∀ i, (p i).IsDefinite) : (blockSumSeminorm p).IsDefinite := by
  intro x hx
  rw [blockSumSeminorm_apply] at hx
  have h0 : ∀ i ∈ Finset.univ, p i (x i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ apply_nonneg (p i) (x i)).mp hx
  ext i
  exact hp i (x i) (h0 i (Finset.mem_univ i))

/-- The **block-maximum seminorm** `x ↦ ⨆ i, p i (x i)` on `PiLp 2 E` (equal to `0` when `ι` is
empty and `Finset.univ.sup' Finset.univ_nonempty (fun i ↦ p i (x i))` when `ι` is nonempty). -/
noncomputable def blockMaxSeminorm [Finite ι] (p : ∀ i, Seminorm ℝ (E i)) :
    Seminorm ℝ (PiLp 2 E) :=
  Seminorm.of (fun x : PiLp 2 E ↦ ⨆ i, p i (x i))
    (fun x y ↦ by
      rcases isEmpty_or_nonempty ι with hemp | hne
      · simp
      · refine ciSup_le fun i ↦ ?_
        rw [PiLp.add_apply]
        exact (map_add_le_add (p i) (x i) (y i)).trans
          (add_le_add (le_ciSup (Set.finite_range (fun j ↦ p j (x j))).bddAbove i)
            (le_ciSup (Set.finite_range (fun j ↦ p j (y j))).bddAbove i)))
    (fun c x ↦ by
      rw [Real.norm_eq_abs]
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · have habs : 0 < |c| := abs_pos.mpr hc
        have h1 : (⨆ i, p i ((c • x) i)) ≤ |c| * ⨆ i, p i (x i) := by
          rcases isEmpty_or_nonempty ι with hemp | hne
          · simp
          · refine ciSup_le fun i ↦ ?_
            rw [PiLp.smul_apply, map_smul_eq_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              (le_ciSup (Set.finite_range (fun j ↦ p j (x j))).bddAbove i) habs.le
        have h2 : (⨆ i, p i (x i)) ≤ |c⁻¹| * ⨆ i, p i ((c • x) i) := by
          rcases isEmpty_or_nonempty ι with hemp | hne
          · simp
          · refine ciSup_le fun i ↦ ?_
            have hinv : x i = c⁻¹ • (c • x) i := by rw [PiLp.smul_apply, inv_smul_smul₀ hc]
            rw [hinv, map_smul_eq_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              (le_ciSup (Set.finite_range (fun j ↦ p j ((c • x) j))).bddAbove i) (abs_nonneg _)
        refine le_antisymm h1 ?_
        rw [abs_inv] at h2
        exact (le_inv_mul_iff₀ habs).mp h2)

/-- Definitional unfolding of `Optimization.blockMaxSeminorm`. -/
theorem blockMaxSeminorm_def [Finite ι] (p : ∀ i, Seminorm ℝ (E i)) (x : PiLp 2 E) :
    blockMaxSeminorm p x = ⨆ i, p i (x i) := rfl

/-- Evaluation of `Optimization.blockMaxSeminorm` at `x : PiLp 2 E`. -/
@[simp, grind =]
theorem blockMaxSeminorm_apply [Finite ι] (p : ∀ i, Seminorm ℝ (E i)) (x : PiLp 2 E) :
    blockMaxSeminorm p x = ⨆ i, p i (x i) := rfl

/-- On a nonempty finite index type, `blockMaxSeminorm p x` equals `Finset.univ.sup'`. -/
theorem blockMaxSeminorm_eq_sup' [Fintype ι] [Nonempty ι] (p : ∀ i, Seminorm ℝ (E i))
    (x : PiLp 2 E) :
    blockMaxSeminorm p x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ p i (x i)) := by
  rw [blockMaxSeminorm_apply]
  refine le_antisymm (ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ p j (x j)) (Finset.mem_univ i)) ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ p j (x j))
  rw [hi]
  exact le_ciSup (Set.finite_range (fun j ↦ p j (x j))).bddAbove i

/-- Each block seminorm is bounded above by `blockMaxSeminorm p x`. -/
theorem le_blockMaxSeminorm [Finite ι] (p : ∀ i, Seminorm ℝ (E i)) (x : PiLp 2 E) (i : ι) :
    p i (x i) ≤ blockMaxSeminorm p x := by
  rw [blockMaxSeminorm_apply]
  exact le_ciSup (Set.finite_range (fun j ↦ p j (x j))).bddAbove i

/-- Upper bound for `blockMaxSeminorm p x` from a uniform nonnegative block bound. -/
theorem blockMaxSeminorm_le [Finite ι] (p : ∀ i, Seminorm ℝ (E i)) (x : PiLp 2 E) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, p i (x i) ≤ C) : blockMaxSeminorm p x ≤ C := by
  rw [blockMaxSeminorm_apply]
  rcases isEmpty_or_nonempty ι with hemp | hne
  · rw [iSup, Set.range_eq_empty, Real.sSup_empty]
    exact hC
  · exact ciSup_le h

/-- Upper bound for `blockMaxSeminorm p x` on a nonempty index type. -/
theorem blockMaxSeminorm_le_of_nonempty [Finite ι] [Nonempty ι] (p : ∀ i, Seminorm ℝ (E i))
    (x : PiLp 2 E) {C : ℝ} (h : ∀ i, p i (x i) ≤ C) : blockMaxSeminorm p x ≤ C := by
  rw [blockMaxSeminorm_apply]
  exact ciSup_le h

/-- The block-maximum seminorm is definite whenever every factor seminorm `p i` is definite. -/
theorem isDefinite_blockMaxSeminorm [Finite ι] {p : ∀ i, Seminorm ℝ (E i)}
    (hp : ∀ i, (p i).IsDefinite) : (blockMaxSeminorm p).IsDefinite := by
  intro x hx
  ext i
  have hi : p i (x i) = 0 :=
    le_antisymm ((le_blockMaxSeminorm p x i).trans_eq hx) (apply_nonneg (p i) (x i))
  exact hp i (x i) hi

/-- The **block-$\ell_2$ seminorm** `x ↦ Real.sqrt (∑ i, (p i (x i)) ^ 2)` on `PiLp 2 E`. -/
noncomputable def blockL2Seminorm [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) :
    Seminorm ℝ (PiLp 2 E) :=
  Seminorm.of (fun x : PiLp 2 E ↦ Real.sqrt (∑ i, (p i (x i)) ^ 2))
    (fun x y ↦ by
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ i, (p i ((x + y) i)) ^ 2
          ≤ ∑ i, (p i (x i) + p i (y i)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (apply_nonneg (p i) _)
              (by rw [PiLp.add_apply]; exact map_add_le_add (p i) (x i) (y i)) 2
        _ = ∑ i, (p i (x i)) ^ 2 + 2 * (∑ i, p i (x i) * p i (y i)) + ∑ i, (p i (y i)) ^ 2 := by
            simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ ∑ i, (p i (x i)) ^ 2 +
              2 * (Real.sqrt (∑ i, (p i (x i)) ^ 2) * Real.sqrt (∑ i, (p i (y i)) ^ 2)) +
              ∑ i, (p i (y i)) ^ 2 := by
            gcongr
            exact sum_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq _ _
        _ = (Real.sqrt (∑ i, (p i (x i)) ^ 2) + Real.sqrt (∑ i, (p i (y i)) ^ 2)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
            ring)
    (fun c x ↦ by
      rw [Real.norm_eq_abs]
      calc Real.sqrt (∑ i, (p i ((c • x) i)) ^ 2)
          = Real.sqrt (∑ i, |c| ^ 2 * (p i (x i)) ^ 2) := by
            congr 2
            ext i
            rw [PiLp.smul_apply, map_smul_eq_mul, Real.norm_eq_abs, mul_pow]
        _ = Real.sqrt (|c| ^ 2 * ∑ i, (p i (x i)) ^ 2) := by rw [← Finset.mul_sum]
        _ = Real.sqrt (|c| ^ 2) * Real.sqrt (∑ i, (p i (x i)) ^ 2) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = |c| * Real.sqrt (∑ i, (p i (x i)) ^ 2) := by rw [Real.sqrt_sq (abs_nonneg c)])

/-- Definitional unfolding of `Optimization.blockL2Seminorm`. -/
theorem blockL2Seminorm_def [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) (x : PiLp 2 E) :
    blockL2Seminorm p x = Real.sqrt (∑ i, (p i (x i)) ^ 2) := rfl

/-- Evaluation of `Optimization.blockL2Seminorm` at `x : PiLp 2 E`. -/
@[simp, grind =]
theorem blockL2Seminorm_apply [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) (x : PiLp 2 E) :
    blockL2Seminorm p x = Real.sqrt (∑ i, (p i (x i)) ^ 2) := rfl

/-- Squared evaluation formula `(blockL2Seminorm p x) ^ 2 = ∑ i, (p i (x i)) ^ 2`. -/
theorem blockL2Seminorm_sq [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) (x : PiLp 2 E) :
    (blockL2Seminorm p x) ^ 2 = ∑ i, (p i (x i)) ^ 2 := by
  rw [blockL2Seminorm_apply, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]

/-- The block-$\ell_2$ seminorm is definite whenever every factor seminorm `p i` is definite. -/
theorem isDefinite_blockL2Seminorm [Fintype ι] {p : ∀ i, Seminorm ℝ (E i)}
    (hp : ∀ i, (p i).IsDefinite) : (blockL2Seminorm p).IsDefinite := by
  intro x hx
  have hsq : ∑ i, (p i (x i)) ^ 2 = 0 := by
    rw [← blockL2Seminorm_sq p x, hx]
    ring
  have h0 : ∀ i ∈ Finset.univ, (p i (x i)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsq
  ext i
  exact hp i (x i) (sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i)))

end BlockSeminorms

section BlockDualNorms

variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- The **block-maximum dual aggregate** `g ↦ ⨆ i, dualNorm (p i) (g i)` on `PiLp 2 E`. -/
noncomputable def blockMaxDualNorm (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) : ℝ :=
  ⨆ i, dualNorm (p i) (g i)

/-- Definitional unfolding of `Optimization.blockMaxDualNorm`. -/
theorem blockMaxDualNorm_def (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) :
    blockMaxDualNorm p g = ⨆ i, dualNorm (p i) (g i) := rfl

/-- On a nonempty finite index type, `blockMaxDualNorm p g` equals `Finset.univ.sup'`. -/
theorem blockMaxDualNorm_eq_sup' [Fintype ι] [Nonempty ι] (p : ∀ i, Seminorm ℝ (E i))
    (g : PiLp 2 E) :
    blockMaxDualNorm p g =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ dualNorm (p i) (g i)) := by
  rw [blockMaxDualNorm_def]
  refine le_antisymm
    (ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ dualNorm (p j) (g j)) (Finset.mem_univ i)) ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ dualNorm (p j) (g j))
  rw [hi]
  exact le_ciSup (Set.finite_range (fun j ↦ dualNorm (p j) (g j))).bddAbove i

/-- Each block dual norm is bounded above by `blockMaxDualNorm p g`. -/
theorem le_blockMaxDualNorm [Finite ι] (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) (i : ι) :
    dualNorm (p i) (g i) ≤ blockMaxDualNorm p g := by
  rw [blockMaxDualNorm_def]
  exact le_ciSup (Set.finite_range (fun j ↦ dualNorm (p j) (g j))).bddAbove i

/-- Nonnegativity of `blockMaxDualNorm p g`. -/
theorem blockMaxDualNorm_nonneg [Finite ι] (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) :
    0 ≤ blockMaxDualNorm p g := by
  rcases isEmpty_or_nonempty ι with hemp | ⟨⟨i₀⟩⟩
  · simp [blockMaxDualNorm_def]
  · exact (dualNorm_nonneg (p i₀) (g i₀)).trans (le_blockMaxDualNorm p g i₀)

/-- Upper bound for `blockMaxDualNorm p g` from a uniform nonnegative block bound. -/
theorem blockMaxDualNorm_le (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, dualNorm (p i) (g i) ≤ C) : blockMaxDualNorm p g ≤ C := by
  rw [blockMaxDualNorm_def]
  rcases isEmpty_or_nonempty ι with hemp | hne
  · rw [iSup, Set.range_eq_empty, Real.sSup_empty]
    exact hC
  · exact ciSup_le h

/-- `blockMaxDualNorm` vanishes at `0`. -/
@[simp]
theorem blockMaxDualNorm_zero [Finite ι] (p : ∀ i, Seminorm ℝ (E i)) :
    blockMaxDualNorm p 0 = 0 :=
  le_antisymm (blockMaxDualNorm_le p 0 le_rfl fun i ↦ by simp) (blockMaxDualNorm_nonneg p 0)

/-- The **block-sum dual aggregate** `g ↦ ∑ i, dualNorm (p i) (g i)` on `PiLp 2 E`. -/
noncomputable def blockSumDualNorm [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) : ℝ :=
  ∑ i, dualNorm (p i) (g i)

/-- Definitional unfolding of `Optimization.blockSumDualNorm`. -/
theorem blockSumDualNorm_def [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) :
    blockSumDualNorm p g = ∑ i, dualNorm (p i) (g i) := rfl

/-- Nonnegativity of `blockSumDualNorm p g`. -/
theorem blockSumDualNorm_nonneg [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) :
    0 ≤ blockSumDualNorm p g :=
  Finset.sum_nonneg fun i _ ↦ dualNorm_nonneg (p i) (g i)

/-- `blockSumDualNorm` vanishes at `0`. -/
@[simp]
theorem blockSumDualNorm_zero [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) :
    blockSumDualNorm p 0 = 0 := by
  simp [blockSumDualNorm_def]

/-- The **block-$\ell_2$ dual aggregate** `g ↦ Real.sqrt (∑ i, (dualNorm (p i) (g i)) ^ 2)`. -/
noncomputable def blockL2DualNorm [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) : ℝ :=
  Real.sqrt (∑ i, (dualNorm (p i) (g i)) ^ 2)

/-- Definitional unfolding of `Optimization.blockL2DualNorm`. -/
theorem blockL2DualNorm_def [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) :
    blockL2DualNorm p g = Real.sqrt (∑ i, (dualNorm (p i) (g i)) ^ 2) := rfl

/-- Squared evaluation formula `(blockL2DualNorm p g) ^ 2 = ∑ i, (dualNorm (p i) (g i)) ^ 2`. -/
theorem blockL2DualNorm_sq [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) :
    (blockL2DualNorm p g) ^ 2 = ∑ i, (dualNorm (p i) (g i)) ^ 2 := by
  rw [blockL2DualNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]

/-- Nonnegativity of `blockL2DualNorm p g`. -/
theorem blockL2DualNorm_nonneg [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) :
    0 ≤ blockL2DualNorm p g :=
  Real.sqrt_nonneg _

/-- `blockL2DualNorm` vanishes at `0`. -/
@[simp]
theorem blockL2DualNorm_zero [Fintype ι] (p : ∀ i, Seminorm ℝ (E i)) :
    blockL2DualNorm p 0 = 0 := by
  simp [blockL2DualNorm_def]

/-- The **active maximizing block set** `{i : ι | dualNorm (p i) (g i) = blockMaxDualNorm p g}`
of indices achieving the maximum block dual norm. -/
def activeBlockSet (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) : Set ι :=
  {i : ι | dualNorm (p i) (g i) = blockMaxDualNorm p g}

/-- Definitional unfolding of `Optimization.activeBlockSet`. -/
theorem activeBlockSet_def (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) :
    activeBlockSet p g = {i : ι | dualNorm (p i) (g i) = blockMaxDualNorm p g} := rfl

/-- Membership characterization for `Optimization.activeBlockSet`. -/
@[simp, grind =]
theorem mem_activeBlockSet_iff (p : ∀ i, Seminorm ℝ (E i)) (g : PiLp 2 E) (i : ι) :
    i ∈ activeBlockSet p g ↔ dualNorm (p i) (g i) = blockMaxDualNorm p g := Iff.rfl

/-- On a nonempty finite index type, `activeBlockSet p g` is always nonempty. -/
theorem activeBlockSet_nonempty [Finite ι] [Nonempty ι] (p : ∀ i, Seminorm ℝ (E i))
    (g : PiLp 2 E) : (activeBlockSet p g).Nonempty := by
  let instFin := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := @Finset.univ ι instFin)
    (@Finset.univ_nonempty ι instFin _) (fun j ↦ dualNorm (p j) (g j))
  refine ⟨i, hi.symm.trans ?_⟩
  rw [blockMaxDualNorm_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (s := @Finset.univ ι instFin)
      (@Finset.univ_nonempty ι instFin _) (fun j ↦ dualNorm (p j) (g j))
    rw [hk]
    exact le_ciSup (Set.finite_range (fun j ↦ dualNorm (p j) (g j))).bddAbove k
  · exact ciSup_le fun j ↦
      Finset.le_sup' (s := @Finset.univ ι instFin) (fun k ↦ dualNorm (p k) (g k))
        (@Finset.mem_univ ι instFin j)

/-- For any nonzero block vector `g ≠ 0` under definite finite-dimensional factor seminorms,
`blockMaxDualNorm p g` is strictly positive. -/
theorem blockMaxDualNorm_pos_of_ne_zero [Finite ι] [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) {g : PiLp 2 E} (hg : g ≠ 0) :
    0 < blockMaxDualNorm p g := by
  have hex : ∃ i : ι, g i ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (PiLp.ext h)
  obtain ⟨i₀, hi₀⟩ := hex
  exact ((isDefinite_dualSeminorm (p i₀) (hp i₀)).pos_of_ne_zero hi₀).trans_le
    (le_blockMaxDualNorm p g i₀)

/-- The dual norm of the block-sum seminorm `blockSumSeminorm p` equals the block-maximum dual
aggregate `blockMaxDualNorm p`. -/
theorem dualNorm_blockSumSeminorm [Fintype ι] [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) (g : PiLp 2 E) :
    dualNorm (blockSumSeminorm p) g = blockMaxDualNorm p g := by
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine Real.sSup_le ?_ (blockMaxDualNorm_nonneg p g)
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [PiLp.inner_apply]
    calc ∑ i, ⟪g i, v i⟫_ℝ
        ≤ ∑ i, dualNorm (p i) (g i) * p i (v i) :=
          Finset.sum_le_sum fun i _ ↦ inner_le_dualNorm_mul (hp i) (g i) (v i)
      _ ≤ ∑ i, blockMaxDualNorm p g * p i (v i) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (le_blockMaxDualNorm p g i) (apply_nonneg (p i) (v i))
      _ = blockMaxDualNorm p g * blockSumSeminorm p v := by
          rw [blockSumSeminorm_apply, Finset.mul_sum]
      _ = blockMaxDualNorm p g := by rw [hv, mul_one]
  · rcases eq_or_ne g 0 with rfl | hg
    · simp
    · classical
      have hne_i : Nonempty ι := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        exact hg (PiLp.ext fun i ↦ IsEmpty.elim hemp i)
      obtain ⟨i₀, hi₀⟩ := activeBlockSet_nonempty p g
      have hpos : 0 < dualNorm (p i₀) (g i₀) :=
        (blockMaxDualNorm_pos_of_ne_zero hp hg).trans_eq hi₀.symm
      have hgi₀ : g i₀ ≠ 0 := by
        intro h0
        rw [h0, dualNorm_zero] at hpos
        exact lt_irrefl 0 hpos
      have : Nontrivial (E i₀) := ⟨g i₀, 0, hgi₀⟩
      obtain ⟨v₀, hv₀⟩ := exists_isDualGrad (hp i₀) (g i₀)
      let u : PiLp 2 E := WithLp.toLp 2 (Pi.single i₀ v₀)
      have hu_norm : blockSumSeminorm p u = 1 := by
        rw [blockSumSeminorm_apply]
        refine (Finset.sum_eq_single i₀ ?_ ?_).trans ?_
        · intro j _ hj
          simp [u, Pi.single_eq_of_ne hj]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
        · simp [u, Pi.single_eq_same, hv₀.1]
      have hu_inner : ⟪g, u⟫_ℝ = blockMaxDualNorm p g := by
        rw [PiLp.inner_apply]
        refine (Finset.sum_eq_single i₀ ?_ ?_).trans ?_
        · intro j _ hj
          simp [u, Pi.single_eq_of_ne hj]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
        · simp [u, Pi.single_eq_same, hv₀.2, (mem_activeBlockSet_iff p g i₀).mp hi₀]
      exact hu_inner.symm.trans_le
        (le_csSup (bddAbove_inner_sphere_one (isDefinite_blockSumSeminorm hp) g) ⟨u, hu_norm, rfl⟩)

/-- The dual norm of the block-maximum seminorm `blockMaxSeminorm p` equals the block-sum dual
aggregate `blockSumDualNorm p`. -/
theorem dualNorm_blockMaxSeminorm [Fintype ι] [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) (g : PiLp 2 E) :
    dualNorm (blockMaxSeminorm p) g = blockSumDualNorm p g := by
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine Real.sSup_le ?_ (blockSumDualNorm_nonneg p g)
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [PiLp.inner_apply, blockSumDualNorm_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ⟪g i, v i⟫_ℝ
        ≤ dualNorm (p i) (g i) * p i (v i) := inner_le_dualNorm_mul (hp i) (g i) (v i)
      _ ≤ dualNorm (p i) (g i) * 1 :=
          mul_le_mul_of_nonneg_left ((le_blockMaxSeminorm p v i).trans_eq hv)
            (dualNorm_nonneg (p i) (g i))
      _ = dualNorm (p i) (g i) := mul_one _
  · rcases eq_or_ne g 0 with rfl | hg
    · simp
    · have hex : ∃ i₀ : ι, g i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hg (PiLp.ext h)
      obtain ⟨i₀, hgi₀⟩ := hex
      choose u_ball hu_ball using fun i ↦ exists_isBallDualGrad (hp i) (g i)
      let u : PiLp 2 E := WithLp.toLp 2 u_ball
      have hu_le : blockMaxSeminorm p u ≤ 1 :=
        blockMaxSeminorm_le p u zero_le_one fun i ↦ (hu_ball i).1
      have hu_i₀ : p i₀ (u i₀) = 1 :=
        ((isBallDualGrad_iff_isDualGrad_of_ne_zero (hp i₀) hgi₀ (u_ball i₀)).mp (hu_ball i₀)).1
      have hu_norm : blockMaxSeminorm p u = 1 :=
        le_antisymm hu_le (hu_i₀.symm.trans_le (le_blockMaxSeminorm p u i₀))
      have hu_inner : ⟪g, u⟫_ℝ = blockSumDualNorm p g := by
        rw [PiLp.inner_apply, blockSumDualNorm_def]
        exact Finset.sum_congr rfl fun i _ ↦ (hu_ball i).2
      exact hu_inner.symm.trans_le
        (le_csSup (bddAbove_inner_sphere_one (isDefinite_blockMaxSeminorm hp) g) ⟨u, hu_norm, rfl⟩)

/-- The dual norm of the block-$\ell_2$ seminorm `blockL2Seminorm p` equals the block-$\ell_2$
dual aggregate `blockL2DualNorm p`. -/
theorem dualNorm_blockL2Seminorm [Fintype ι] [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) (g : PiLp 2 E) :
    dualNorm (blockL2Seminorm p) g = blockL2DualNorm p g := by
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine Real.sSup_le ?_ (blockL2DualNorm_nonneg p g)
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [PiLp.inner_apply]
    calc ∑ i, ⟪g i, v i⟫_ℝ
        ≤ ∑ i, dualNorm (p i) (g i) * p i (v i) :=
          Finset.sum_le_sum fun i _ ↦ inner_le_dualNorm_mul (hp i) (g i) (v i)
      _ ≤ Real.sqrt (∑ i, (dualNorm (p i) (g i)) ^ 2) * Real.sqrt (∑ i, (p i (v i)) ^ 2) :=
          sum_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq _ _
      _ = blockL2DualNorm p g * blockL2Seminorm p v := rfl
      _ = blockL2DualNorm p g := by rw [hv, mul_one]
  · set R : ℝ := blockL2DualNorm p g
    rcases (blockL2DualNorm_nonneg p g).eq_or_lt with hR0 | hRpos
    · have hR_eq : R = 0 := hR0.symm
      rw [hR_eq]
      exact dualNorm_nonneg _ _
    · choose v hv using fun i ↦ exists_isBallDualGrad (hp i) (g i)
      let w : PiLp 2 E := WithLp.toLp 2 (fun i ↦ (R⁻¹ * dualNorm (p i) (g i)) • v i)
      have hw_block : ∀ i : ι, p i (w i) = R⁻¹ * dualNorm (p i) (g i) := fun i ↦ by
        rcases eq_or_ne (g i) 0 with hgi | hgi
        · simp [w, hgi]
        · have hvi : p i (v i) = 1 :=
            ((isBallDualGrad_iff_isDualGrad_of_ne_zero (hp i) hgi (v i)).mp (hv i)).1
          have hc : 0 ≤ R⁻¹ * dualNorm (p i) (g i) :=
            mul_nonneg (inv_nonneg.mpr hRpos.le) (dualNorm_nonneg (p i) (g i))
          have hsmul : p i (w i) = |R⁻¹ * dualNorm (p i) (g i)| * p i (v i) := by
            simp only [w, map_smul_eq_mul, Real.norm_eq_abs]
          rw [hsmul, abs_of_nonneg hc, hvi, mul_one]
      have hw_norm : blockL2Seminorm p w = 1 := by
        rw [blockL2Seminorm_apply]
        have hsum : ∑ i, (p i (w i)) ^ 2 = 1 := by
          calc ∑ i, (p i (w i)) ^ 2
              = ∑ i, R⁻¹ ^ 2 * (dualNorm (p i) (g i)) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hw_block i, mul_pow]
            _ = R⁻¹ ^ 2 * ∑ i, (dualNorm (p i) (g i)) ^ 2 := by rw [← Finset.mul_sum]
            _ = R⁻¹ ^ 2 * R ^ 2 := by rw [← blockL2DualNorm_sq p g]
            _ = 1 := by
              rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hRpos.ne')]
        rw [hsum, Real.sqrt_one]
      have hw_inner : ⟪g, w⟫_ℝ = R := by
        rw [PiLp.inner_apply]
        calc ∑ i, ⟪g i, w i⟫_ℝ
            = ∑ i, R⁻¹ * (dualNorm (p i) (g i)) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [w, inner_smul_right, (hv i).2]
              ring
          _ = R⁻¹ * ∑ i, (dualNorm (p i) (g i)) ^ 2 := by rw [← Finset.mul_sum]
          _ = R⁻¹ * R ^ 2 := by rw [← blockL2DualNorm_sq p g]
          _ = R := by
            rw [sq, ← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul]
      exact hw_inner.symm.trans_le
        (le_csSup (bddAbove_inner_sphere_one (isDefinite_blockL2Seminorm hp) g) ⟨w, hw_norm, rfl⟩)

end BlockDualNorms

end Optimization
