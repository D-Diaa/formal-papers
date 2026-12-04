module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Dynamics.BirkhoffSum.NormedSpace
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Measure.Count

import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
import PaperLib.Analysis.Normed.BanachLattice.WeakCompactness
import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Order
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Banach-Space Yosida–Kakutani Mean Ergodic Theorem and $L^1$ Specialization

This module formalizes the Banach-space Yosida–Kakutani mean ergodic theorem for power-bounded
continuous linear operators and its specialization to order intervals in `MeasureTheory.Lp ℝ 1 μ`:

1. **Birkhoff average coboundary and operator-norm helpers**
   (`namespace PaperLib.ContinuousLinearMap`):
   - `PaperLib.ContinuousLinearMap.id_sub_apply_birkhoffSum`,
     `PaperLib.ContinuousLinearMap.id_sub_apply_birkhoffAverage`,
     `PaperLib.ContinuousLinearMap.birkhoffAverage_id_sub_apply`: telescoping identities relating
     `ContinuousLinearMap.id ℝ E - T` and `birkhoffAverage ℝ T _root_.id n x`.
   - `PaperLib.ContinuousLinearMap.sub_birkhoffAverage_mem_range_id_sub`: for `n ≠ 0`,
     `x - birkhoffAverage ℝ T _root_.id n x` lies in
     `LinearMap.range (ContinuousLinearMap.id ℝ E - T).toLinearMap`.
   - `PaperLib.ContinuousLinearMap.norm_birkhoffAverage_le_of_norm_pow_le` and
     `PaperLib.ContinuousLinearMap.tendsto_birkhoffAverage_zero_of_mem_closure_range_id_sub`:
     uniform boundedness of Cesàro averages and norm convergence to `0` on
     `closure (LinearMap.range (ContinuousLinearMap.id ℝ E - T).toLinearMap : Set E)`.
2. **Banach-space Yosida–Kakutani mean ergodic theorem**
   (`namespace PaperLib.ContinuousLinearMap`):
   - `PaperLib.ContinuousLinearMap.isFixedPt_and_tendsto_birkhoffAverage_of_subseq_weakTendsto`:
     if `T` is power-bounded on a real normed space (completeness not required) and a subsequence
     of `birkhoffAverage ℝ T _root_.id n x` converges weakly to `x₀`, then `T x₀ = x₀` and the
     full sequence `birkhoffAverage ℝ T _root_.id n x` converges to `x₀` in norm (via Mazur's
     lemma).
   - `PaperLib.ContinuousLinearMap.exists_fixedPt_tendsto_birkhoffAverage_of_seq_weaklyPrecompact`,
     `PaperLib.ContinuousLinearMap.exists_fixedPt_tendsto_birkhoffAverage_of_mem_weakCompact`,
     and
     `PaperLib.ContinuousLinearMap.exists_fixedPt_tendsto_birkhoffAverage_of_isCompact_closure_weak`
     give existential and weakly-compact-closure forms via weak sequential compactness.
3. **$L^1$ order-interval specialization** (`namespace PaperLib.MeasureTheory.Lp`):
   - `PaperLib.MeasureTheory.Lp.exists_fixedPt_tendsto_birkhoffAverage_of_mem_Icc`: if the orbit
     `((T^[n]) f)` of a power-bounded operator `T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ` lies in `[0, u₀]`,
     then `birkhoffAverage ℝ T _root_.id n f` converges in `L¹` norm to a fixed point
     `fStar ∈ Set.Icc 0 u₀`.
   - `PaperLib.MeasureTheory.Lp.exists_fixedPt_tendsto_birkhoffAverage_of_nonneg_le_const`:
     finite-measure specialization to `[0, M • 1]` (`0 ≤ᵐ[μ] (T^[n]) f ≤ᵐ[μ] fun _ ↦ M`).
4. **Examples and counterexamples**:
   - `PaperLib.MeasureTheory.Lp.exists_bool_swap_fixedPt_tendsto_birkhoffAverage`: on `Bool` with
     counting measure, the coordinate-swap isometry has non-convergent iterates yet order-interval
     Birkhoff averages converging in `L¹` norm to the constant invariant density `1 / 2`.
   - `PaperLib.ContinuousLinearMap.exists_two_smul_id_not_tendsto_birkhoffAverage`: `2 • id`
     on `ℝ` fails power-boundedness and has divergent Birkhoff averages at `1`.
   - `PaperLib.ContinuousLinearMap.exists_rightShift_lp_one_not_tendsto_birkhoffAverage`: the
     right shift on `ℓ¹` is a linear isometry (`‖T ^ n‖ ≤ 1`), yet at `lp.single 1 0 1` the
     Birkhoff averages have no weakly convergent subsequence and no norm limit.

## Main results

- `PaperLib.ContinuousLinearMap.id_sub_apply_birkhoffSum`
- `PaperLib.ContinuousLinearMap.id_sub_apply_birkhoffAverage`
- `PaperLib.ContinuousLinearMap.birkhoffAverage_id_sub_apply`
- `PaperLib.ContinuousLinearMap.sub_birkhoffAverage_mem_range_id_sub`
- `PaperLib.ContinuousLinearMap.norm_birkhoffAverage_le_of_norm_pow_le`
- `PaperLib.ContinuousLinearMap.tendsto_birkhoffAverage_zero_of_mem_closure_range_id_sub`
- `PaperLib.ContinuousLinearMap.isFixedPt_and_tendsto_birkhoffAverage_of_subseq_weakTendsto`
- `PaperLib.ContinuousLinearMap.exists_fixedPt_tendsto_birkhoffAverage_of_seq_weaklyPrecompact`
- `PaperLib.ContinuousLinearMap.exists_fixedPt_tendsto_birkhoffAverage_of_mem_weakCompact`
- `PaperLib.ContinuousLinearMap.exists_fixedPt_tendsto_birkhoffAverage_of_isCompact_closure_weak`
- `PaperLib.MeasureTheory.Lp.exists_fixedPt_tendsto_birkhoffAverage_of_mem_Icc`
- `PaperLib.MeasureTheory.Lp.exists_fixedPt_tendsto_birkhoffAverage_of_nonneg_le_const`
- `PaperLib.MeasureTheory.Lp.exists_bool_swap_fixedPt_tendsto_birkhoffAverage`
- `PaperLib.ContinuousLinearMap.exists_two_smul_id_not_tendsto_birkhoffAverage`
- `PaperLib.ContinuousLinearMap.exists_rightShift_lp_one_not_tendsto_birkhoffAverage`

## References

* K. Yosida and S. Kakutani, *Operator-theoretical treatment of Markoff's process and mean ergodic
  theorem*, Ann. of Math. (2) 42 (1941), no. 1, 188–228, DOI `10.2307/1968993`.
* A. Lasota and M. C. Mackey, *Chaos, Fractals, and Noise*, 2nd ed., Applied Mathematical
  Sciences 97, Springer-Verlag, New York, 1994, DOI `10.1007/978-1-4612-4286-4`.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79,
  Springer-Verlag, New York, 1982, DOI `10.1007/978-1-4612-5775-2`.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, New York, 1987,
  ISBN `0-07-100276-6`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace PaperLib

namespace ContinuousLinearMap

section BanachMeanErgodic

open _root_.ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma birkhoffSum_add_vec (T : E →L[ℝ] E) (n : ℕ) (x y : E) :
    birkhoffSum T _root_.id n (x + y) =
      birkhoffSum T _root_.id n x + birkhoffSum T _root_.id n y := by
  simp only [birkhoffSum, _root_.id_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← pow_apply_eq_iterate, map_add]

private lemma birkhoffAverage_add_vec (T : E →L[ℝ] E) (n : ℕ) (x y : E) :
    birkhoffAverage ℝ T _root_.id n (x + y) =
      birkhoffAverage ℝ T _root_.id n x + birkhoffAverage ℝ T _root_.id n y := by
  simp only [birkhoffAverage, birkhoffSum_add_vec, smul_add]

private lemma birkhoffAverage_sub_vec (T : E →L[ℝ] E) (n : ℕ) (x y : E) :
    birkhoffAverage ℝ T _root_.id n (x - y) =
      birkhoffAverage ℝ T _root_.id n x - birkhoffAverage ℝ T _root_.id n y := by
  have h := birkhoffAverage_add_vec T n (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Applying `ContinuousLinearMap.id ℝ E - T` to the `n`-th Birkhoff sum telescopes to
`x - (T^[n]) x`. -/
theorem id_sub_apply_birkhoffSum (T : E →L[ℝ] E) (n : ℕ) (x : E) :
    (ContinuousLinearMap.id ℝ E - T) (birkhoffSum T _root_.id n x) = x - (T^[n]) x := by
  rw [sub_apply, id_apply, map_birkhoffSum T T _root_.id n x,
    show (⇑T ∘ _root_.id) = (_root_.id ∘ ⇑T) from rfl, birkhoffSum_comp_apply]
  have hsub := birkhoffSum_apply_sub_birkhoffSum T _root_.id n x
  simp only [_root_.id_eq] at hsub
  rw [← neg_sub (birkhoffSum T _root_.id n (T x)), hsub, neg_sub]

/-- Applying `ContinuousLinearMap.id ℝ E - T` to `birkhoffAverage ℝ T _root_.id n x` equals
`(n : ℝ)⁻¹ • (x - (T^[n]) x)`. -/
theorem id_sub_apply_birkhoffAverage (T : E →L[ℝ] E) (n : ℕ) (x : E) :
    (ContinuousLinearMap.id ℝ E - T) (birkhoffAverage ℝ T _root_.id n x) =
      (n : ℝ)⁻¹ • (x - (T^[n]) x) := by
  rw [birkhoffAverage, map_smul, id_sub_apply_birkhoffSum]

/-- Evaluating the `n`-th Birkhoff average on `(ContinuousLinearMap.id ℝ E - T) x` equals
`(n : ℝ)⁻¹ • (x - (T^[n]) x)`. -/
theorem birkhoffAverage_id_sub_apply (T : E →L[ℝ] E) (n : ℕ) (x : E) :
    birkhoffAverage ℝ T _root_.id n ((ContinuousLinearMap.id ℝ E - T) x) =
      (n : ℝ)⁻¹ • (x - (T^[n]) x) := by
  have hsum : birkhoffSum T _root_.id n ((ContinuousLinearMap.id ℝ E - T) x) =
      (ContinuousLinearMap.id ℝ E - T) (birkhoffSum T _root_.id n x) := by
    simp only [birkhoffSum, _root_.id_eq, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_apply_eq_iterate, ← pow_apply_eq_iterate]
    simp only [sub_apply, id_apply, map_sub]
    rw [← comp_apply (f := T ^ k) (g := T), ← mul_def, ← pow_succ', pow_succ, mul_def,
      comp_apply]
  rw [birkhoffAverage, hsum, id_sub_apply_birkhoffSum]

/-- For every `n ≠ 0`, `x - birkhoffAverage ℝ T _root_.id n x` belongs to
`LinearMap.range (ContinuousLinearMap.id ℝ E - T).toLinearMap`. -/
theorem sub_birkhoffAverage_mem_range_id_sub (T : E →L[ℝ] E) {n : ℕ} (hn : n ≠ 0) (x : E) :
    x - birkhoffAverage ℝ T _root_.id n x ∈
      LinearMap.range (ContinuousLinearMap.id ℝ E - T).toLinearMap := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, birkhoffSum T _root_.id k x, ?_⟩
  change (ContinuousLinearMap.id ℝ E - T)
      ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, birkhoffSum T _root_.id k x) =
    x - birkhoffAverage ℝ T _root_.id n x
  rw [map_smul, map_sum]
  simp_rw [id_sub_apply_birkhoffSum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  have hsum_id : ∑ k ∈ Finset.range n, (T^[k]) x = birkhoffSum T _root_.id n x := rfl
  rw [hsum_id, smul_sub, inv_smul_smul₀ hn', ← birkhoffAverage]

/-- Uniform norm bound on Birkhoff averages of a power-bounded operator: if `∀ n, ‖T ^ n‖ ≤ C`,
then `‖birkhoffAverage ℝ T _root_.id n x‖ ≤ C * ‖x‖` for all `n` and `x`. -/
theorem norm_birkhoffAverage_le_of_norm_pow_le {T : E →L[ℝ] E} {C : ℝ}
    (hpow : ∀ n : ℕ, ‖T ^ n‖ ≤ C) (n : ℕ) (x : E) :
    ‖birkhoffAverage ℝ T _root_.id n x‖ ≤ C * ‖x‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg (T ^ 0)).trans (hpow 0)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [birkhoffAverage_zero_apply, norm_zero]
    exact mul_nonneg hC0 (norm_nonneg x)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [birkhoffAverage, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * ‖birkhoffSum T _root_.id n x‖
      ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖(T^[k]) x‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, C * ‖x‖ := by
        gcongr with k
        rw [← pow_apply_eq_iterate]
        exact (T ^ k).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg x))
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * (C * ‖x‖)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = C * ‖x‖ := inv_mul_cancel_left₀ hn_pos.ne' (C * ‖x‖)

/-- For a power-bounded operator `T : E →L[ℝ] E`, the Birkhoff averages
`birkhoffAverage ℝ T _root_.id n w` converge to `0` in norm for every
`w ∈ closure (LinearMap.range (ContinuousLinearMap.id ℝ E - T).toLinearMap : Set E)`. -/
theorem tendsto_birkhoffAverage_zero_of_mem_closure_range_id_sub {T : E →L[ℝ] E} {C : ℝ}
    (hpow : ∀ n : ℕ, ‖T ^ n‖ ≤ C) {w : E}
    (hw : w ∈ closure (LinearMap.range (ContinuousLinearMap.id ℝ E - T).toLinearMap : Set E)) :
    Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n w) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (norm_nonneg (T ^ 0)).trans (hpow 0)
  have hC1 : 0 < C + 1 := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy_range, hy_dist⟩ := Metric.mem_closure_iff.mp hw (ε / (2 * (C + 1))) (by positivity)
  obtain ⟨z, rfl⟩ := hy_range
  change dist w ((ContinuousLinearMap.id ℝ E - T) z) < ε / (2 * (C + 1)) at hy_dist
  rw [dist_eq_norm] at hy_dist
  have hcob_norm : ∀ n : ℕ, ‖birkhoffAverage ℝ T _root_.id n ((ContinuousLinearMap.id ℝ E - T) z)‖ ≤
      (n : ℝ)⁻¹ * ((1 + C) * ‖z‖) := fun n ↦ by
    rw [birkhoffAverage_id_sub_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    calc ‖z - (T^[n]) z‖
        ≤ ‖z‖ + ‖(T^[n]) z‖ := norm_sub_le _ _
      _ = ‖z‖ + ‖(T ^ n) z‖ := by rw [← pow_apply_eq_iterate]
      _ ≤ ‖z‖ + C * ‖z‖ :=
          add_le_add le_rfl ((T ^ n).le_opNorm z |>.trans
            (mul_le_mul_of_nonneg_right (hpow n) (norm_nonneg z)))
      _ = (1 + C) * ‖z‖ := by ring
  have hcob_lim : Tendsto (fun n ↦
      birkhoffAverage ℝ T _root_.id n ((ContinuousLinearMap.id ℝ E - T) z)) atTop (𝓝 0) := by
    refine squeeze_zero_norm hcob_norm ?_
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const ((1 + C) * ‖z‖)
  have hcob_ev : ∀ᶠ n in atTop,
      ‖birkhoffAverage ℝ T _root_.id n ((ContinuousLinearMap.id ℝ E - T) z)‖ < ε / 2 := by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hcob_lim) (ε / 2) (half_pos hε)
  filter_upwards [hcob_ev] with n hn
  rw [dist_zero_right]
  have hsplit : birkhoffAverage ℝ T _root_.id n w =
      birkhoffAverage ℝ T _root_.id n (w - (ContinuousLinearMap.id ℝ E - T) z) +
        birkhoffAverage ℝ T _root_.id n ((ContinuousLinearMap.id ℝ E - T) z) := by
    rw [birkhoffAverage_sub_vec, sub_add_cancel]
  have hmain : ‖birkhoffAverage ℝ T _root_.id n (w - (ContinuousLinearMap.id ℝ E - T) z)‖ <
      ε / 2 := by
    calc ‖birkhoffAverage ℝ T _root_.id n (w - (ContinuousLinearMap.id ℝ E - T) z)‖
        ≤ C * ‖w - (ContinuousLinearMap.id ℝ E - T) z‖ :=
          norm_birkhoffAverage_le_of_norm_pow_le hpow n _
      _ ≤ (C + 1) * ‖w - (ContinuousLinearMap.id ℝ E - T) z‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hy_dist hC1
      _ = ε / 2 := by field_simp [hC1.ne']
  calc ‖birkhoffAverage ℝ T _root_.id n w‖
      ≤ ‖birkhoffAverage ℝ T _root_.id n (w - (ContinuousLinearMap.id ℝ E - T) z)‖ +
          ‖birkhoffAverage ℝ T _root_.id n ((ContinuousLinearMap.id ℝ E - T) z)‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hmain hn
    _ = ε := add_halves ε

/-- **Banach-space Yosida–Kakutani Mean Ergodic Theorem (fixed weak cluster limit)**: if `T` is
power-bounded and a subsequence of `birkhoffAverage ℝ T _root_.id n x` converges weakly to `x₀`,
then `T x₀ = x₀` and `birkhoffAverage ℝ T _root_.id n x` converges to `x₀` in norm. -/
theorem isFixedPt_and_tendsto_birkhoffAverage_of_subseq_weakTendsto
    {T : E →L[ℝ] E} {C : ℝ} (hpow : ∀ n : ℕ, ‖T ^ n‖ ≤ C)
    {x x₀ : E} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ E (birkhoffAverage ℝ T _root_.id (φ k) x))
      atTop (𝓝 (toWeakSpace ℝ E x₀))) :
    T x₀ = x₀ ∧ Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n x) atTop (𝓝 x₀) := by
  let D : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - T
  have hDx_bound : ∀ k : ℕ, ‖D (birkhoffAverage ℝ T _root_.id (φ k) x)‖ ≤
      (φ k : ℝ)⁻¹ * ((1 + C) * ‖x‖) := fun k ↦ by
    dsimp [D]
    rw [id_sub_apply_birkhoffAverage, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (φ k)))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (φ k)))
    calc ‖x - (T^[φ k]) x‖
        ≤ ‖x‖ + ‖(T^[φ k]) x‖ := norm_sub_le _ _
      _ = ‖x‖ + ‖(T ^ φ k) x‖ := by rw [← pow_apply_eq_iterate]
      _ ≤ ‖x‖ + C * ‖x‖ :=
          add_le_add le_rfl ((T ^ φ k).le_opNorm x |>.trans
            (mul_le_mul_of_nonneg_right (hpow (φ k)) (norm_nonneg x)))
      _ = (1 + C) * ‖x‖ := by ring
  have hDx_lim : Tendsto (fun k ↦ D (birkhoffAverage ℝ T _root_.id (φ k) x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm hDx_bound ?_
    have hinv : Tendsto (fun k ↦ (φ k : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
    simpa using hinv.mul_const ((1 + C) * ‖x‖)
  have hDx₀_dual : ∀ f : StrongDual ℝ E, f (D x₀) = 0 := fun f ↦ by
    have h1 : Tendsto (fun k ↦ (f.comp D) (birkhoffAverage ℝ T _root_.id (φ k) x))
        atTop (𝓝 ((f.comp D) x₀)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak (f.comp D)
    have h2 : Tendsto (fun k ↦ f (D (birkhoffAverage ℝ T _root_.id (φ k) x)))
        atTop (𝓝 (f 0)) :=
      (f.continuous.tendsto 0).comp hDx_lim
    rw [map_zero] at h2
    exact tendsto_nhds_unique h1 h2
  have hDx₀ : D x₀ = 0 := by
    by_contra hne
    obtain ⟨f, -, hfx⟩ := exists_dual_vector ℝ (D x₀) (norm_ne_zero_iff.mpr hne)
    rw [hDx₀_dual f] at hfx
    exact hne (norm_eq_zero.mp hfx.symm)
  have hfix : T x₀ = x₀ := by
    have hsub : x₀ - T x₀ = 0 := by simpa [D] using hDx₀
    exact (sub_eq_zero.mp hsub).symm
  let M : Set E := closure (LinearMap.range D.toLinearMap : Set E)
  have hM_conv : Convex ℝ M := (LinearMap.range D.toLinearMap).convex.closure
  have hM_closed : IsClosed M := isClosed_closure
  have hu_mem : ∀ k : ℕ, x - birkhoffAverage ℝ T _root_.id (φ (k + 1)) x ∈ M := fun k ↦ by
    have hpos : 0 < φ (k + 1) := lt_of_le_of_lt (Nat.zero_le (φ 0)) (hφ (Nat.succ_pos k))
    exact subset_closure (sub_birkhoffAverage_mem_range_id_sub T hpos.ne' x)
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (x - birkhoffAverage ℝ T _root_.id (φ (k + 1)) x))
      atTop (𝓝 (toWeakSpace ℝ E (x - x₀))) := by
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ ?_
    have hsub := hweak.comp (tendsto_add_atTop_nat 1)
    have hf := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hsub f
    simpa only [map_sub] using tendsto_const_nhds.sub hf
  have hx_mem : x - x₀ ∈ M := hM_conv.mem_of_tendsto_weak hM_closed hu_mem hu_weak
  have hdiff_lim : Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n (x - x₀)) atTop (𝓝 0) :=
    tendsto_birkhoffAverage_zero_of_mem_closure_range_id_sub hpow hx_mem
  have hfix_lim : Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n x₀) atTop (𝓝 x₀) :=
    (show Function.IsFixedPt (⇑T) x₀ from hfix).tendsto_birkhoffAverage ℝ _root_.id
  have hfull : Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n x) atTop (𝓝 (0 + x₀)) := by
    refine (hdiff_lim.add hfix_lim).congr fun n ↦ ?_
    rw [← birkhoffAverage_add_vec, sub_add_cancel]
  rw [zero_add] at hfull
  exact ⟨hfix, hfull⟩

/-- **Banach-space Yosida–Kakutani Mean Ergodic Theorem (sequential weak precompactness)**:
if `T : E →L[ℝ] E` is power-bounded and `(birkhoffAverage ℝ T _root_.id n x)` admits a weakly
convergent subsequence, then it converges in norm to a fixed point of `T`. -/
theorem exists_fixedPt_tendsto_birkhoffAverage_of_seq_weaklyPrecompact
    {T : E →L[ℝ] E} {C : ℝ} (hpow : ∀ n : ℕ, ‖T ^ n‖ ≤ C) {x : E}
    (hweak : ∃ x₀ : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (birkhoffAverage ℝ T _root_.id (φ k) x))
        atTop (𝓝 (toWeakSpace ℝ E x₀))) :
    ∃ x₀ : E, T x₀ = x₀ ∧ Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n x) atTop (𝓝 x₀) := by
  obtain ⟨x₀, φ, hφ, hlim⟩ := hweak
  exact ⟨x₀, isFixedPt_and_tendsto_birkhoffAverage_of_subseq_weakTendsto hpow hφ hlim⟩

/-- **Banach-space Yosida–Kakutani Mean Ergodic Theorem (relatively weakly compact set)**: if
`T : E →L[ℝ] E` is power-bounded and the averages `birkhoffAverage ℝ T _root_.id n x` eventually
lie in a relatively weakly compact set `K`, then they converge in norm to a fixed point of `T`. -/
theorem exists_fixedPt_tendsto_birkhoffAverage_of_mem_weakCompact
    {T : E →L[ℝ] E} {C : ℝ} (hpow : ∀ n : ℕ, ‖T ^ n‖ ≤ C) {x : E} {K : Set E}
    (hK : IsCompact (closure (toWeakSpace ℝ E '' K)))
    (hxK : ∀ᶠ n in atTop, birkhoffAverage ℝ T _root_.id n x ∈ K) :
    ∃ x₀ : E, T x₀ = x₀ ∧ Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n x) atTop (𝓝 x₀) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hxK
  obtain ⟨x₀, φ, hφ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK
    (u := fun n ↦ birkhoffAverage ℝ T _root_.id (n + N) x) fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hφ' : StrictMono (fun k ↦ φ k + N) := fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N
  exact exists_fixedPt_tendsto_birkhoffAverage_of_seq_weaklyPrecompact hpow ⟨x₀, _, hφ', hlim⟩

/-- **Banach-space Yosida–Kakutani Mean Ergodic Theorem (weakly compact closure of averages)**:
if `T : E →L[ℝ] E` is power-bounded and the weak closure of
`{birkhoffAverage ℝ T _root_.id n x | n ≥ 1}` is weakly compact, then
`birkhoffAverage ℝ T _root_.id n x` converges in norm to a fixed point of `T`. -/
theorem exists_fixedPt_tendsto_birkhoffAverage_of_isCompact_closure_weak
    {T : E →L[ℝ] E} {C : ℝ} (hpow : ∀ n : ℕ, ‖T ^ n‖ ≤ C) {x : E}
    (hK : IsCompact (closure (toWeakSpace ℝ E ''
      Set.range (fun n : ℕ ↦ birkhoffAverage ℝ T _root_.id (n + 1) x)))) :
    ∃ x₀ : E, T x₀ = x₀ ∧ Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n x) atTop (𝓝 x₀) :=
  exists_fixedPt_tendsto_birkhoffAverage_of_mem_weakCompact hpow hK <| by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ⟨n - 1, ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hn]

end BanachMeanErgodic

end ContinuousLinearMap

namespace MeasureTheory.Lp

section L1OrderInterval

open _root_.MeasureTheory.Lp

/-- **$L^1$ Order-Interval Mean Ergodic Corollary**: if `T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ` is
power-bounded and the orbit `(T^[n]) f` remains in the order interval `Set.Icc 0 u₀`, then
`birkhoffAverage ℝ T _root_.id n f` converges in `L¹` norm to a fixed point `fStar` of `T` with
`0 ≤ fStar ≤ u₀`. -/
theorem exists_fixedPt_tendsto_birkhoffAverage_of_mem_Icc
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ} {C : ℝ} (hpow : ∀ n : ℕ, ‖T ^ n‖ ≤ C)
    {f u₀ : Lp ℝ 1 μ} (hf : ∀ n : ℕ, 0 ≤ (T^[n]) f ∧ (T^[n]) f ≤ u₀) :
    ∃ fStar : Lp ℝ 1 μ, T fStar = fStar ∧ 0 ≤ fStar ∧ fStar ≤ u₀ ∧
      Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n f) atTop (𝓝 fStar) := by
  have : HasOrderContinuousNorm (Lp ℝ 1 μ) :=
    _root_.MeasureTheory.Lp.hasOrderContinuousNorm (α := X) (μ := μ) (p := 1) ENNReal.one_ne_top
  let avg : ℕ → Lp ℝ 1 μ := fun n ↦ birkhoffAverage ℝ T _root_.id (n + 1) f
  have havg_mem : ∀ n : ℕ, avg n ∈ Set.Icc 0 u₀ := fun n ↦
    ⟨le_birkhoffAverage_of_forall_le (Nat.succ_pos n) fun k _ ↦ (hf k).1,
     birkhoffAverage_le_of_forall_le (Nat.succ_pos n) fun k _ ↦ (hf k).2⟩
  obtain ⟨fStar, hfStar_mem, φ, hφ, hweak⟩ :=
    exists_subseq_weakTendsto_of_mem_Icc_of_hasOrderContinuousNorm havg_mem
  have hφ' : StrictMono (fun k ↦ φ k + 1) := fun a b hab ↦ Nat.add_lt_add_right (hφ hab) 1
  obtain ⟨hfix, hlim⟩ :=
    ContinuousLinearMap.isFixedPt_and_tendsto_birkhoffAverage_of_subseq_weakTendsto
      hpow hφ' hweak
  exact ⟨fStar, hfix, hfStar_mem.1, hfStar_mem.2, hlim⟩

/-- **$L^1$ Constant-Bound Mean Ergodic Corollary**: on a finite measure space, if
`T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ` is power-bounded and `0 ≤ᵐ[μ] (T^[n]) f ≤ᵐ[μ] M` for all `n`,
then `birkhoffAverage ℝ T _root_.id n f` converges in `L¹` norm to a fixed point `fStar` of `T`
satisfying `0 ≤ fStar` and `(fStar : X → ℝ) ≤ᵐ[μ] fun _ ↦ M`. -/
theorem exists_fixedPt_tendsto_birkhoffAverage_of_nonneg_le_const
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ} {C : ℝ} (hpow : ∀ n : ℕ, ‖T ^ n‖ ≤ C)
    {f : Lp ℝ 1 μ} {M : ℝ}
    (h0 : ∀ n : ℕ, 0 ≤ᵐ[μ] ((T^[n]) f : X → ℝ))
    (hM : ∀ n : ℕ, ((T^[n]) f : X → ℝ) ≤ᵐ[μ] (fun _ ↦ M)) :
    ∃ fStar : Lp ℝ 1 μ, T fStar = fStar ∧ 0 ≤ fStar ∧
      ((fStar : X → ℝ) ≤ᵐ[μ] (fun _ ↦ M)) ∧
      Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n f) atTop (𝓝 fStar) := by
  let u₀ : Lp ℝ 1 μ := Lp.const 1 μ M
  have hf_mem : ∀ n : ℕ, 0 ≤ (T^[n]) f ∧ (T^[n]) f ≤ u₀ := fun n ↦
    ⟨(coeFn_nonneg _).mp (h0 n),
     (coeFn_le _ _).mp ((hM n).trans_eq (coeFn_const 1 μ M).symm)⟩
  obtain ⟨fStar, hfix, hfStar0, hfStar_le, hlim⟩ :=
    exists_fixedPt_tendsto_birkhoffAverage_of_mem_Icc hpow hf_mem
  have hfStar_ae : (fStar : X → ℝ) ≤ᵐ[μ] (fun _ ↦ M) :=
    ((coeFn_le _ _).mpr hfStar_le).trans_eq (coeFn_const 1 μ M)
  exact ⟨fStar, hfix, hfStar0, hfStar_ae, hlim⟩

end L1OrderInterval

end MeasureTheory.Lp

section Examples

namespace MeasureTheory.Lp

open _root_.MeasureTheory.Lp

/-- Example on `Bool` with counting measure: the coordinate-swap isometry `T` (`Bool.not`) is
power-bounded (`‖T ^ n‖ ≤ 1`), preserves `[0, 1]`, and has non-convergent iterates `(T^[n]) f` at
`f = 1_{true}`, yet `birkhoffAverage ℝ T _root_.id n f` converges in `L¹` norm to the invariant
constant density `1 / 2`. -/
theorem exists_bool_swap_fixedPt_tendsto_birkhoffAverage :
    ∃ (T : Lp ℝ 1 (Measure.count : Measure Bool) →L[ℝ]
        Lp ℝ 1 (Measure.count : Measure Bool))
      (f : Lp ℝ 1 (Measure.count : Measure Bool)),
      (∀ n : ℕ, ‖T ^ n‖ ≤ 1) ∧
      (∀ n : ℕ, 0 ≤ᵐ[Measure.count] ((T^[n]) f : Bool → ℝ)) ∧
      (∀ n : ℕ, ((T^[n]) f : Bool → ℝ) ≤ᵐ[Measure.count] (fun _ ↦ (1 : ℝ))) ∧
      (¬ ∃ g : Lp ℝ 1 (Measure.count : Measure Bool),
        Tendsto (fun n ↦ (T^[n]) f) atTop (𝓝 g)) ∧
      ∃ fStar : Lp ℝ 1 (Measure.count : Measure Bool),
        T fStar = fStar ∧ 0 ≤ fStar ∧
        ((fStar : Bool → ℝ) ≤ᵐ[Measure.count] (fun _ ↦ (1 : ℝ))) ∧
        (∀ b : Bool, (fStar : Bool → ℝ) b = (1 / 2 : ℝ)) ∧
        Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n f) atTop (𝓝 fStar) := by
  let notEquiv : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  have hmp : MeasurePreserving Bool.not (Measure.count : Measure Bool) Measure.count :=
    ⟨measurable_of_countable Bool.not, by
      refine Measure.ext fun s _ ↦ ?_
      rw [Measure.map_apply (measurable_of_countable Bool.not) .of_discrete,
        Measure.count_apply .of_discrete, Measure.count_apply .of_discrete]
      have hpre : Bool.not ⁻¹' s = notEquiv '' s := by
        ext b
        simp [notEquiv]
      rw [hpre, notEquiv.injective.encard_image]⟩
  let T : Lp ℝ 1 (Measure.count : Measure Bool) →L[ℝ]
      Lp ℝ 1 (Measure.count : Measure Bool) :=
    (compMeasurePreservingₗᵢ ℝ Bool.not hmp).toContinuousLinearMap
  let f : Lp ℝ 1 (Measure.count : Measure Bool) :=
    indicatorConstLp 1 (measurableSet_singleton true) (by simp) (1 : ℝ)
  have hT_pow : ∀ n : ℕ, ‖T ^ n‖ ≤ 1 := fun n ↦ by
    have hT_norm : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
      rw [one_mul]
      exact (norm_compMeasurePreserving g hmp).le
    induction n with
    | zero =>
      rw [pow_zero, ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ']
      calc ‖T * T ^ n‖ ≤ ‖T‖ * ‖T ^ n‖ := ContinuousLinearMap.opNorm_comp_le T (T ^ n)
        _ ≤ 1 * 1 := mul_le_mul hT_norm ih (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hT_coe : ∀ (g : Lp ℝ 1 (Measure.count : Measure Bool)) (b : Bool),
      (T g : Bool → ℝ) b = (g : Bool → ℝ) (Bool.not b) := fun g b ↦
    Measure.ae_count_iff.mp (coeFn_compMeasurePreserving g hmp) b
  have hT_invol : ∀ g : Lp ℝ 1 (Measure.count : Measure Bool), T (T g) = g := fun g ↦ by
    ext1
    refine Measure.ae_count_iff.mpr fun b ↦ ?_
    rw [hT_coe (T g) b, hT_coe g (Bool.not b), Bool.not_not]
  have hiter_even : ∀ m : ℕ, (T^[2 * m]) f = f := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hT_invol]
  have hiter_odd : ∀ m : ℕ, (T^[2 * m + 1]) f = T f := fun m ↦ by
    rw [Function.iterate_succ_apply', hiter_even m]
  have hf_coe : ∀ b : Bool, (f : Bool → ℝ) b = if b then 1 else 0 := fun b ↦ by
    have h1 := Measure.ae_count_iff.mp
      (indicatorConstLp_coeFn (p := 1) (hs := measurableSet_singleton true)
        (hμs := by simp) (c := (1 : ℝ))) b
    rw [h1]
    cases b <;> simp
  have hTf_coe : ∀ b : Bool, (T f : Bool → ℝ) b = if b then 0 else 1 := fun b ↦ by
    rw [hT_coe, hf_coe]
    cases b <;> rfl
  have h0 : ∀ n : ℕ, 0 ≤ᵐ[Measure.count] ((T^[n]) f : Bool → ℝ) := fun n ↦
    Measure.ae_count_iff.mpr fun b ↦ by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [hiter_even m, hf_coe]; split_ifs <;> norm_num
      · rw [hiter_odd m, hTf_coe]; split_ifs <;> norm_num
  have h1 : ∀ n : ℕ, ((T^[n]) f : Bool → ℝ) ≤ᵐ[Measure.count] (fun _ ↦ (1 : ℝ)) := fun n ↦
    Measure.ae_count_iff.mpr fun b ↦ by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [hiter_even m, hf_coe]; split_ifs <;> norm_num
      · rw [hiter_odd m, hTf_coe]; split_ifs <;> norm_num
  have hnot_conv : ¬ ∃ g : Lp ℝ 1 (Measure.count : Measure Bool),
      Tendsto (fun n ↦ (T^[n]) f) atTop (𝓝 g) := by
    rintro ⟨g, hg⟩
    have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
    have h2m1 : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
    have hgf : g = f :=
      tendsto_nhds_unique (hg.comp h2m) (tendsto_const_nhds.congr fun m ↦ (hiter_even m).symm)
    have hgTf : g = T f :=
      tendsto_nhds_unique (hg.comp h2m1) (tendsto_const_nhds.congr fun m ↦ (hiter_odd m).symm)
    have hTf_eq : T f = f := hgTf.symm.trans hgf
    have htrue : (T f : Bool → ℝ) true = (f : Bool → ℝ) true := by rw [hTf_eq]
    rw [hTf_coe, hf_coe] at htrue
    norm_num at htrue
  obtain ⟨fStar, hfix, hfStar0, hfStar_le, hlim⟩ :=
    exists_fixedPt_tendsto_birkhoffAverage_of_nonneg_le_const hT_pow h0 h1
  have hsum_pair : f + T f = Lp.const 1 (Measure.count : Measure Bool) (1 : ℝ) := by
    ext1
    refine Measure.ae_count_iff.mpr fun b ↦ ?_
    rw [Measure.ae_count_iff.mp (coeFn_add f (T f)) b, Pi.add_apply, hf_coe, hTf_coe,
      Measure.ae_count_iff.mp (coeFn_const 1 (Measure.count : Measure Bool) (1 : ℝ)) b]
    cases b <;> norm_num
  have hsum_even : ∀ m : ℕ, birkhoffSum T _root_.id (2 * m) f =
      m • Lp.const 1 (Measure.count : Measure Bool) (1 : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, birkhoffSum_succ_apply, birkhoffSum_succ_apply, ih, _root_.id_eq,
        _root_.id_eq, hiter_even m, hiter_odd m, add_assoc, hsum_pair, add_nsmul, one_nsmul]
  have havg_even : ∀ m : ℕ,
      birkhoffAverage ℝ T _root_.id (2 * (m + 1)) f =
        Lp.const 1 (Measure.count : Measure Bool) (1 / 2 : ℝ) := fun m ↦ by
    rw [birkhoffAverage, hsum_even (m + 1), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    ext1
    refine Measure.ae_count_iff.mpr fun b ↦ ?_
    have h1 := Measure.ae_count_iff.mp
      (coeFn_smul (((2 * (m + 1) : ℕ) : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ))
        (Lp.const 1 (Measure.count : Measure Bool) (1 : ℝ))) b
    have h2 := Measure.ae_count_iff.mp (coeFn_const 1 (Measure.count : Measure Bool) (1 : ℝ)) b
    have h3 := Measure.ae_count_iff.mp
      (coeFn_const 1 (Measure.count : Measure Bool) (1 / 2 : ℝ)) b
    rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul, Function.const_apply, Function.const_apply]
    push_cast
    field_simp
  have hfStar_eq : fStar = Lp.const 1 (Measure.count : Measure Bool) (1 / 2 : ℝ) := by
    have hsub : Tendsto (fun m : ℕ ↦ birkhoffAverage ℝ T _root_.id (2 * (m + 1)) f) atTop
        (𝓝 fStar) :=
      hlim.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
    exact tendsto_nhds_unique hsub (tendsto_const_nhds.congr fun m ↦ (havg_even m).symm)
  have hfStar_val : ∀ b : Bool, (fStar : Bool → ℝ) b = (1 / 2 : ℝ) := fun b ↦ by
    rw [hfStar_eq]
    exact Measure.ae_count_iff.mp (coeFn_const 1 (Measure.count : Measure Bool) (1 / 2 : ℝ)) b
  exact ⟨T, f, hT_pow, h0, h1, hnot_conv, fStar, hfix, hfStar0, hfStar_le, hfStar_val, hlim⟩

end MeasureTheory.Lp

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

/-- Sharpness of power-boundedness: `2 • ContinuousLinearMap.id ℝ ℝ` fails uniform power
boundedness (`∀ C, ∃ n, C < ‖T ^ n‖`), and its Birkhoff averages at `x = 1` diverge in `ℝ`. -/
theorem exists_two_smul_id_not_tendsto_birkhoffAverage :
    ∃ (T : ℝ →L[ℝ] ℝ) (x : ℝ),
      (∀ C : ℝ, ∃ n : ℕ, C < ‖T ^ n‖) ∧
      ¬ ∃ x₀ : ℝ, Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n x) atTop (𝓝 x₀) := by
  let T : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  refine ⟨T, 1, fun C ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    have hpow : ∀ k : ℕ, T ^ k = ((2 : ℝ) ^ k) • ContinuousLinearMap.id ℝ ℝ := fun k ↦ by
      induction k with
      | zero =>
        rw [pow_zero, pow_zero, one_smul, one_def]
      | succ k ih =>
        rw [pow_succ, ih, mul_def]
        exact ContinuousLinearMap.ext fun y ↦ by
          simp only [comp_apply, smul_apply, id_apply, smul_eq_mul, T, pow_succ]
          ring
    rw [hpow n, norm_smul, norm_id, mul_one, Real.norm_of_nonneg (by positivity)]
    exact hn
  · rintro ⟨x₀, hx₀⟩
    have hform : ∀ n : ℕ, 1 ≤ n →
        birkhoffAverage ℝ T _root_.id n 1 = ((2 : ℝ) ^ n - 1) / (n : ℝ) := fun n _ ↦ by
      have hiter : ∀ k : ℕ, (T^[k]) 1 = (2 : ℝ) ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          simp [T, pow_succ']
      rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul]
      congr 1
      simp_rw [_root_.id_eq, hiter]
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      ring
    have hge : ∀ n : ℕ, 4 ≤ n → (n : ℝ) - 1 ≤ birkhoffAverage ℝ T _root_.id n 1 := fun n hn ↦ by
      have hn1 : 1 ≤ n := by omega
      rw [hform n hn1]
      have hpow_ge : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
        have hnat : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := fun m hm ↦ by
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            have h1 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
            calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := h1
              _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
              _ = 2 ^ (m + 1) := by ring
        exact_mod_cast hnat n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [le_div_iff₀ hn_pos]
      nlinarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hx₀) 1 one_pos)
    obtain ⟨M, hM⟩ := exists_nat_gt (max (|x₀| + 2) 4)
    have hM4 : 4 ≤ M := by
      have : (4 : ℝ) < (M : ℝ) := (le_max_right _ _).trans_lt hM
      exact_mod_cast this.le
    have hMx : (x₀ + 1 : ℝ) < birkhoffAverage ℝ T _root_.id (max N M) 1 := by
      have hmax4 : 4 ≤ max N M := hM4.trans (le_max_right N M)
      have h1 := hge (max N M) hmax4
      have h2 : (|x₀| + 2 : ℝ) < ((max N M : ℕ) : ℝ) :=
        ((le_max_left _ _).trans_lt hM).trans_le (by exact_mod_cast le_max_right N M)
      linarith [le_abs_self x₀]
    have hdist := hN (max N M) (le_max_left N M)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith

private def lpRightShiftFn (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else f (n - 1)

private lemma memℓp_lpRightShiftFn (y : lp (fun _ : ℕ ↦ ℝ) 1) :
    Memℓp (lpRightShiftFn y) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]
  have hs : Summable (fun k : ℕ ↦ ‖(y : ℕ → ℝ) k‖) := (lp.hasSum_norm_one y).summable
  refine (summable_nat_add_iff 1).mp ?_
  simpa [lpRightShiftFn] using hs

private noncomputable def lpRightShiftLM :
    lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 where
  toFun y := ⟨lpRightShiftFn y, memℓp_lpRightShiftFn y⟩
  map_add' y z := by
    ext n
    change lpRightShiftFn (⇑(y + z)) n = lpRightShiftFn (⇑y) n + lpRightShiftFn (⇑z) n
    dsimp [lpRightShiftFn]
    rcases n with _ | n <;> simp
  map_smul' c y := by
    ext n
    dsimp [lpRightShiftFn]
    rcases n with _ | n <;> simp

private lemma norm_lpRightShiftLM (y : lp (fun _ : ℕ ↦ ℝ) 1) : ‖lpRightShiftLM y‖ = ‖y‖ := by
  have hsum : HasSum (fun n ↦ ‖lpRightShiftLM y n‖) ‖y‖ := by
    have h1 := lp.hasSum_norm_one y
    rw [← hasSum_nat_add_iff' 1]
    simpa [lpRightShiftLM, lpRightShiftFn] using h1
  exact (lp.hasSum_norm_one (lpRightShiftLM y)).unique hsum

private noncomputable def lpRightShift :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  lpRightShiftLM.mkContinuous 1 fun y ↦ by rw [one_mul, norm_lpRightShiftLM y]

private lemma norm_lpRightShift_pow_le (n : ℕ) : ‖lpRightShift ^ n‖ ≤ 1 := by
  induction n with
  | zero =>
    rw [pow_zero, one_def]
    exact norm_id_le
  | succ n ih =>
    rw [pow_succ']
    calc ‖lpRightShift * lpRightShift ^ n‖
        ≤ ‖lpRightShift‖ * ‖lpRightShift ^ n‖ := opNorm_comp_le _ _
      _ ≤ 1 * 1 := by
        gcongr
        exact LinearMap.mkContinuous_norm_le lpRightShiftLM zero_le_one _
      _ = 1 := one_mul 1

private lemma lpRightShift_iterate_single_zero (k j : ℕ) :
    ((lpRightShift^[k]) (lp.single 1 0 1)) j = if j = k then 1 else 0 := by
  induction k generalizing j with
  | zero => simp [lp.single_apply, Pi.single_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases j with
    | zero => simp [lpRightShift, lpRightShiftLM, lpRightShiftFn]
    | succ j =>
      change ((lpRightShift^[k]) (lp.single 1 0 1)) j = if j + 1 = k + 1 then 1 else 0
      rw [ih j]
      simp

private lemma birkhoffAverage_lpRightShift_single_apply (n j : ℕ) :
    (birkhoffAverage ℝ lpRightShift _root_.id n (lp.single 1 0 1)) j =
      if j < n then (n : ℝ)⁻¹ else 0 := by
  rw [birkhoffAverage, birkhoffSum, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum,
    Finset.sum_apply]
  simp_rw [_root_.id_eq, lpRightShift_iterate_single_zero, eq_comm (a := j)]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases hj : j < n <;> simp [hj]

private lemma hasSum_birkhoffAverage_lpRightShift {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun j : ℕ ↦ (birkhoffAverage ℝ lpRightShift _root_.id m (lp.single 1 0 1)) j) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfin : ∑ j ∈ Finset.range m,
      (birkhoffAverage ℝ lpRightShift _root_.id m (lp.single 1 0 1)) j = 1 := by
    calc ∑ j ∈ Finset.range m, (birkhoffAverage ℝ lpRightShift _root_.id m (lp.single 1 0 1)) j
        = ∑ _j ∈ Finset.range m, (m : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hlt : j < m := Finset.mem_range.mp hj
          rw [birkhoffAverage_lpRightShift_single_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      _ = (m : ℝ) * (m : ℝ)⁻¹ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hm_pos.ne'
  have hs := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ)
    (f := fun j : ℕ ↦ (birkhoffAverage ℝ lpRightShift _root_.id m (lp.single 1 0 1)) j)
    (s := Finset.range m) fun j hj ↦
      (birkhoffAverage_lpRightShift_single_apply m j).trans
        (ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hj)
  rwa [hfin] at hs

private lemma norm_birkhoffAverage_lpRightShift {n : ℕ} (hn : 1 ≤ n) :
    ‖birkhoffAverage ℝ lpRightShift _root_.id n (lp.single 1 0 1)‖ = 1 := by
  have hsum : HasSum
      (fun j : ℕ ↦ ‖(birkhoffAverage ℝ lpRightShift _root_.id n (lp.single 1 0 1)) j‖) 1 := by
    refine (hasSum_birkhoffAverage_lpRightShift hn).congr_fun fun j ↦ ?_
    rw [birkhoffAverage_lpRightShift_single_apply]
    split_ifs <;> simp
  exact (lp.hasSum_norm_one _).unique hsum

/-- Sharpness of weak precompactness: on `ℓ¹ = lp (fun _ : ℕ ↦ ℝ) 1`, the right shift `T`
is a linear isometry (`‖T ^ n‖ ≤ 1`), yet at `x = lp.single 1 0 1` the Birkhoff averages
`(birkhoffAverage ℝ T _root_.id n x)` have no weakly convergent subsequence and no norm limit. -/
theorem exists_rightShift_lp_one_not_tendsto_birkhoffAverage :
    ∃ (T : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)
      (x : lp (fun _ : ℕ ↦ ℝ) 1),
      (∀ n : ℕ, ‖T ^ n‖ ≤ 1) ∧
      (∀ n : ℕ, 1 ≤ n → ‖birkhoffAverage ℝ T _root_.id n x‖ = 1) ∧
      (¬ ∃ (x₀ : lp (fun _ : ℕ ↦ ℝ) 1) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ _ (birkhoffAverage ℝ T _root_.id (φ k) x))
          atTop (𝓝 (toWeakSpace ℝ _ x₀))) ∧
      ¬ ∃ x₀ : lp (fun _ : ℕ ↦ ℝ) 1,
        Tendsto (fun n ↦ birkhoffAverage ℝ T _root_.id n x) atTop (𝓝 x₀) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 1
  refine ⟨lpRightShift, e₀, norm_lpRightShift_pow_le,
    fun _ hn ↦ norm_birkhoffAverage_lpRightShift hn, ?_, ?_⟩
  · rintro ⟨x₀, φ, hφ, hweak⟩
    have hx₀_zero : x₀ = 0 := by
      ext j
      have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 j)
      have hcoord_lim : Tendsto (fun k ↦ (birkhoffAverage ℝ lpRightShift _root_.id (φ k) e₀) j)
          atTop (𝓝 0) := by
        have h_ev : (fun k ↦ (birkhoffAverage ℝ lpRightShift _root_.id (φ k) e₀) j) =ᶠ[atTop]
            fun k ↦ ((φ k : ℝ)⁻¹) := by
          filter_upwards [Filter.eventually_ge_atTop (j + 1)] with k hk
          have hlt : j < φ k := lt_of_lt_of_le (Nat.lt_succ_self j) (hk.trans (hφ.id_le k))
          rw [birkhoffAverage_lpRightShift_single_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        rw [tendsto_congr' h_ev]
        exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
      exact tendsto_nhds_unique heval hcoord_lim
    let Φlin : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ ∑' j : ℕ, y j
        map_add' := fun y z ↦
          (lp.hasSum_norm_one y).summable.of_norm.tsum_add
            (lp.hasSum_norm_one z).summable.of_norm
        map_smul' := fun c y ↦ by
          simpa [smul_eq_mul] using tsum_mul_left (f := fun j : ℕ ↦ y j) (a := c) }
    let Φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
      Φlin.mkContinuous 1 fun y ↦ by
        rw [one_mul]
        exact (norm_tsum_le_tsum_norm (lp.hasSum_norm_one y).summable).trans_eq
          (lp.hasSum_norm_one y).tsum_eq
    have hΦ_weak := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak Φ
    rw [hx₀_zero, map_zero] at hΦ_weak
    have hΦ_one : Tendsto (fun k ↦ Φ (birkhoffAverage ℝ lpRightShift _root_.id (φ k) e₀))
        atTop (𝓝 1) := by
      have h_ev : (fun k ↦ Φ (birkhoffAverage ℝ lpRightShift _root_.id (φ k) e₀)) =ᶠ[atTop]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        exact (hasSum_birkhoffAverage_lpRightShift (hk.trans (hφ.id_le k))).tsum_eq
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hΦ_weak hΦ_one
    norm_num at h01
  · rintro ⟨x₀, hx₀⟩
    have hx₀_zero : x₀ = 0 := by
      ext j
      have heval := ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 j).continuous.tendsto x₀).comp hx₀
      have hcoord_lim : Tendsto (fun n ↦ (birkhoffAverage ℝ lpRightShift _root_.id n e₀) j)
          atTop (𝓝 0) := by
        have h_ev : (fun n ↦ (birkhoffAverage ℝ lpRightShift _root_.id n e₀) j) =ᶠ[atTop]
            fun n ↦ (n : ℝ)⁻¹ := by
          filter_upwards [Filter.eventually_ge_atTop (j + 1)] with n hn
          rw [birkhoffAverage_lpRightShift_single_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_of_succ_le hn) h]
        rw [tendsto_congr' h_ev]
        exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      exact tendsto_nhds_unique heval hcoord_lim
    rw [hx₀_zero] at hx₀
    have hnorm_lim : Tendsto (fun n ↦ ‖birkhoffAverage ℝ lpRightShift _root_.id n e₀‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero] using hx₀.norm
    have hnorm_one : Tendsto (fun n ↦ ‖birkhoffAverage ℝ lpRightShift _root_.id n e₀‖)
        atTop (𝓝 1) :=
      tendsto_const_nhds.congr' <|
        (Filter.eventually_ge_atTop 1).mono fun n hn ↦ (norm_birkhoffAverage_lpRightShift hn).symm
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hnorm_lim hnorm_one
    norm_num at h01

end ContinuousLinearMap

end Examples

end PaperLib
