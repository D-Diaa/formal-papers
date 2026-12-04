module

public import PaperLib.Dynamics.Ergodic.FrobeniusPerron.HellyL1
public import PaperLib.Dynamics.Ergodic.FrobeniusPerron.Operator
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Sequences

/-!
# Ulam Projections, Ulam Operators, and Finite Markov Uniqueness

This module develops Ulam's piecewise-constant partition projections on $L^1([0, 1], \lambda)$,
the associated finite-dimensional Ulam transition matrices and Markov operators approximating
`PaperLib.MeasureTheory.frobeniusPerron`, and the root-reachable finite-state Markov
stationary-distribution uniqueness theorem.

## Main definitions

- `PaperLib.MeasureTheory.ulamInterval`: uniform partition cell `[(i : ℝ) / k, (i + 1) / k)`.
- `PaperLib.MeasureTheory.ulamSubspace`, `PaperLib.MeasureTheory.ulamStepFun`,
  `PaperLib.MeasureTheory.ulamStepLp`: $k$-dimensional Ulam step subspace and step functions.
- `PaperLib.MeasureTheory.ulamProjFun`, `PaperLib.MeasureTheory.ulamProj`: pointwise and $L^1$
  Ulam conditional-expectation projections.
- `PaperLib.Matrix.IsRowStochastic`, `PaperLib.Matrix.Reaches`: row-stochasticity and
  positive-entry reachability predicates for finite real matrices.
- `PaperLib.MeasureTheory.ulamMatrix`, `PaperLib.MeasureTheory.ulamOp`: Ulam transition matrix
  and finite-dimensional Ulam operator.

## Main results

- `PaperLib.MeasureTheory.ulamInterval_def`, `PaperLib.MeasureTheory.measurableSet_ulamInterval`,
  `PaperLib.MeasureTheory.ulamInterval_nonempty`, `PaperLib.MeasureTheory.ulamInterval_subset_Ico`,
  `PaperLib.MeasureTheory.ulamInterval_subset_Icc`,
  `PaperLib.MeasureTheory.pairwise_disjoint_ulamInterval`,
  `PaperLib.MeasureTheory.biUnion_ulamInterval_eq_Ico`,
  `PaperLib.MeasureTheory.lebesgueUnitIcc_ulamInterval`,
  `PaperLib.MeasureTheory.lebesgueUnitIcc_real_ulamInterval`,
  `PaperLib.MeasureTheory.ulamSubspace_def`, `PaperLib.MeasureTheory.ulamStepFun_def`,
  `PaperLib.MeasureTheory.ulamStepFun_apply`, `PaperLib.MeasureTheory.ulamStepLp_def`,
  `PaperLib.MeasureTheory.mem_ulamSubspace_iff_exists_eq_ulamStepLp`,
  `PaperLib.MeasureTheory.ulamStepLp_nonneg_iff`, `PaperLib.MeasureTheory.ulamStepLp_inj`,
  `PaperLib.MeasureTheory.norm_ulamStepLp`, `PaperLib.MeasureTheory.integral_ulamStepLp`,
  `PaperLib.MeasureTheory.ulamProj_coeFn`, `PaperLib.MeasureTheory.ulamProj_nonneg`,
  `PaperLib.MeasureTheory.ulamProj_mono`, `PaperLib.MeasureTheory.norm_ulamProj_le`,
  `PaperLib.MeasureTheory.opNorm_ulamProj_le_one`, `PaperLib.MeasureTheory.eLpNorm_top_ulamProj_le`,
  `PaperLib.MeasureTheory.integral_ulamProj`, `PaperLib.MeasureTheory.ulamProj_mem_ulamSubspace`,
  `PaperLib.MeasureTheory.ulamProj_ulamStepLp`, `PaperLib.MeasureTheory.ulamProj_idempotent`,
  `PaperLib.MeasureTheory.integral_mul_ulamProj`, `PaperLib.MeasureTheory.ulamProj_self_adjoint`,
  `PaperLib.MeasureTheory.antitoneOn_ulamProjFun_Ico`,
  `PaperLib.MeasureTheory.antitoneOn_ulamProjFun_of_Ioo`,
  `PaperLib.MeasureTheory.antitoneOn_ulamProjFun`,
  `PaperLib.MeasureTheory.tendsto_ulamProj_continuousOn`,
  `PaperLib.MeasureTheory.tendsto_ulamProj_of_continuousOn`,
  `PaperLib.MeasureTheory.tendsto_ulamProj`, `PaperLib.Matrix.reaches_iff_exists_pow_pos`,
  `PaperLib.Matrix.exists_pow_pos_of_root_reachable`,
  `PaperLib.Matrix.exists_probVec_mulVec_transpose_of_isRowStochastic`,
  `PaperLib.Matrix.existsUnique_probVec_mulVec_transpose_of_root_reachable`,
  `PaperLib.MeasureTheory.ulamMatrix_nonneg`, `PaperLib.MeasureTheory.ulamMatrix_row_sum_eq_one`,
  `PaperLib.MeasureTheory.ulamMatrix_isRowStochastic`, `PaperLib.MeasureTheory.ulamOp_def`,
  `PaperLib.MeasureTheory.ulamOp_comp_ulamProj`,
  `PaperLib.MeasureTheory.ulamOp_eq_frobeniusPerron_on_ulamSubspace`,
  `PaperLib.MeasureTheory.ulamOp_ulamStepLp`, `PaperLib.MeasureTheory.ulamOp_nonneg`,
  `PaperLib.MeasureTheory.norm_ulamOp_le`, `PaperLib.MeasureTheory.opNorm_ulamOp_le_one`,
  `PaperLib.MeasureTheory.integral_ulamOp`,
  `PaperLib.MeasureTheory.existsUnique_ulamOp_fixedPt_of_root_reachable`.

## References

- T.-Y. Li, *Finite approximation for the Frobenius-Perron operator. A solution to Ulam's
  conjecture*, J. Approx. Theory 17 (1976), no. 2, 177–186, DOI `10.1016/0021-9045(76)90037-x`.
- J. Ding and A. Zhou, *Finite approximations of Frobenius-Perron operators. A solution of Ulam's
  conjecture to multi-dimensional transformations*, Phys. D 92 (1996), 61–68,
  DOI `10.1016/0167-2789(95)00292-8`.
- A. Lasota and M. C. Mackey, *Chaos, Fractals, and Noise*, 2nd ed., Applied Mathematical
  Sciences 97, Springer-Verlag, New York, 1994, DOI `10.1007/978-1-4612-4286-4`.
- A. Boyarsky and P. Góra, *Laws of Chaos*, Birkhäuser, Boston, MA, 1997,
  DOI `10.1007/978-1-4612-2024-4`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix

namespace PaperLib
namespace MeasureTheory

/-! ### 1. Ulam Partition Intervals and Step-Function Subspace -/
section UlamPartition

/-- The `i`-th cell `[(i : ℝ) / k, ((i : ℝ) + 1) / k)` of the uniform `k`-partition of
`[0, 1)`. -/
noncomputable def ulamInterval (k : ℕ) (i : Fin k) : Set ℝ :=
  Set.Ico ((i : ℝ) / k) (((i : ℝ) + 1) / k)

/-- Definitional unfolding of `PaperLib.MeasureTheory.ulamInterval`. -/
theorem ulamInterval_def (k : ℕ) (i : Fin k) :
    ulamInterval k i = Set.Ico ((i : ℝ) / k) (((i : ℝ) + 1) / k) := by rfl

/-- Every `ulamInterval k i` is Borel measurable. -/
theorem measurableSet_ulamInterval (k : ℕ) (i : Fin k) : MeasurableSet (ulamInterval k i) :=
  measurableSet_Ico

/-- Every `ulamInterval k i` is nonempty. -/
theorem ulamInterval_nonempty (k : ℕ) (i : Fin k) : (ulamInterval k i).Nonempty := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  exact Set.nonempty_Ico.mpr (div_lt_div_of_pos_right (lt_add_one (i : ℝ)) hk_pos)

/-- Every `ulamInterval k i` is contained in `[0, 1)`. -/
theorem ulamInterval_subset_Ico (k : ℕ) (i : Fin k) : ulamInterval k i ⊆ Set.Ico (0 : ℝ) 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  intro x hx
  have hi_le : (i : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hk_pos.le) hx.1,
    hx.2.trans_le ((div_le_one hk_pos).mpr hi_le)⟩

/-- Every `ulamInterval k i` is contained in `[0, 1]`. -/
theorem ulamInterval_subset_Icc (k : ℕ) (i : Fin k) : ulamInterval k i ⊆ Set.Icc (0 : ℝ) 1 :=
  (ulamInterval_subset_Ico k i).trans Set.Ico_subset_Icc_self

private lemma disjoint_ulamInterval_of_lt {k : ℕ} {i j : Fin k} (hij : i < j) :
    Disjoint (ulamInterval k i) (ulamInterval k j) := by
  have hij_le : ((i : ℝ) + 1) / k ≤ (j : ℝ) / k :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) (Nat.cast_nonneg k)
  exact Set.disjoint_left.mpr fun _ hxi hxj ↦ by linarith [hxi.2, hxj.1]

/-- The uniform partition cells `(ulamInterval k i)_{i : Fin k}` are pairwise disjoint. -/
theorem pairwise_disjoint_ulamInterval (k : ℕ) :
    Pairwise (Function.onFun Disjoint (ulamInterval k)) := fun i j hij ↦ by
  rcases lt_or_gt_of_ne hij with h | h
  · exact disjoint_ulamInterval_of_lt h
  · exact (disjoint_ulamInterval_of_lt h).symm

/-- For `0 < k`, the cells `ulamInterval k i` cover `[0, 1)`. -/
theorem biUnion_ulamInterval_eq_Ico {k : ℕ} (hk : 0 < k) :
    (⋃ i : Fin k, ulamInterval k i) = Set.Ico (0 : ℝ) 1 := by
  ext x
  refine ⟨fun hx ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hx; ulamInterval_subset_Ico k i hi,
    fun hx ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hxk_nn : 0 ≤ x * k := mul_nonneg hx.1 hk_pos.le
  refine Set.mem_iUnion.mpr ⟨⟨⌊x * k⌋₊, (Nat.floor_lt hxk_nn).mpr
    ((mul_lt_iff_lt_one_left hk_pos).mpr hx.2)⟩, ?_⟩
  exact ⟨(div_le_iff₀ hk_pos).mpr (Nat.floor_le hxk_nn),
    (lt_div_iff₀ hk_pos).mpr (Nat.lt_floor_add_one (x * k))⟩

/-- Lebesgue measure of `ulamInterval k i` is `ENNReal.ofReal (1 / k)`. -/
theorem volume_ulamInterval (k : ℕ) (i : Fin k) :
    volume (ulamInterval k i) = ENNReal.ofReal (1 / (k : ℝ)) := by
  rw [ulamInterval_def, Real.volume_Ico]; congr 1; ring

/-- `lebesgueUnitIcc` of `ulamInterval k i` is `ENNReal.ofReal (1 / k)`. -/
theorem lebesgueUnitIcc_ulamInterval (k : ℕ) (i : Fin k) :
    lebesgueUnitIcc (ulamInterval k i) = ENNReal.ofReal (1 / (k : ℝ)) := by
  rw [lebesgueUnitIcc_def, Measure.restrict_apply (measurableSet_ulamInterval k i),
    Set.inter_eq_left.mpr (ulamInterval_subset_Icc k i), volume_ulamInterval]

/-- Real-valued `lebesgueUnitIcc` of `ulamInterval k i` is `(k : ℝ)⁻¹`. -/
theorem lebesgueUnitIcc_real_ulamInterval (k : ℕ) (i : Fin k) :
    lebesgueUnitIcc.real (ulamInterval k i) = (k : ℝ)⁻¹ := by
  rw [measureReal_def, lebesgueUnitIcc_ulamInterval, ENNReal.toReal_ofReal (by positivity), one_div]

/-- Restricting `lebesgueUnitIcc` to `ulamInterval k i` agrees with restricting Lebesgue measure
to `ulamInterval k i`. -/
theorem lebesgueUnitIcc_restrict_ulamInterval (k : ℕ) (i : Fin k) :
    lebesgueUnitIcc.restrict (ulamInterval k i) = volume.restrict (ulamInterval k i) := by
  rw [lebesgueUnitIcc_def, Measure.restrict_restrict (measurableSet_ulamInterval k i),
    Set.inter_eq_left.mpr (ulamInterval_subset_Icc k i)]

/-- Set integral over `ulamInterval k i` agrees under `lebesgueUnitIcc` and Lebesgue measure. -/
theorem setIntegral_ulamInterval_lebesgueUnitIcc (k : ℕ) (i : Fin k) (f : ℝ → ℝ) :
    ∫ t in ulamInterval k i, f t ∂lebesgueUnitIcc = ∫ t in ulamInterval k i, f t := by
  rw [lebesgueUnitIcc_restrict_ulamInterval]

/-- For `0 < k`, the total integral over `lebesgueUnitIcc` splits into the sum of cell integrals
over `ulamInterval k i`. -/
theorem integral_lebesgueUnitIcc_eq_sum_ulamInterval {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ}
    (hf : Integrable f lebesgueUnitIcc) :
    ∫ x, f x ∂lebesgueUnitIcc = ∑ i : Fin k, ∫ x in ulamInterval k i, f x := by
  rw [lebesgueUnitIcc_eq_restrict_Ico, ← biUnion_ulamInterval_eq_Ico hk]
  exact integral_iUnion_fintype (measurableSet_ulamInterval k) (pairwise_disjoint_ulamInterval k)
    fun i ↦ by rw [IntegrableOn, ← lebesgueUnitIcc_restrict_ulamInterval]; exact hf.integrableOn

end UlamPartition

section UlamSubspace

/-- The `k`-dimensional Ulam subspace `L^{(k)} ⊆ Lp ℝ 1 lebesgueUnitIcc` spanned by the
indicator functions of the partition cells `ulamInterval k i`. -/
noncomputable def ulamSubspace (k : ℕ) : Submodule ℝ (Lp ℝ 1 lebesgueUnitIcc) :=
  Submodule.span ℝ (Set.range fun i : Fin k ↦
    indicatorConstLp 1 (measurableSet_ulamInterval k i) (measure_ne_top lebesgueUnitIcc _) (1 : ℝ))

/-- Definitional unfolding of `PaperLib.MeasureTheory.ulamSubspace`. -/
theorem ulamSubspace_def (k : ℕ) :
    ulamSubspace k = Submodule.span ℝ (Set.range fun i : Fin k ↦
      indicatorConstLp 1 (measurableSet_ulamInterval k i)
        (measure_ne_top lebesgueUnitIcc _) (1 : ℝ)) := by rfl

/-- Piecewise-constant function on `[0, 1)` taking value `v i` on `ulamInterval k i` and `0`
elsewhere. -/
noncomputable def ulamStepFun (k : ℕ) (v : Fin k → ℝ) : ℝ → ℝ :=
  ∑ i : Fin k, (ulamInterval k i).indicator (fun _ ↦ v i)

/-- Definitional unfolding of `PaperLib.MeasureTheory.ulamStepFun`. -/
theorem ulamStepFun_def (k : ℕ) (v : Fin k → ℝ) :
    ulamStepFun k v = ∑ i : Fin k, (ulamInterval k i).indicator (fun _ ↦ v i) := by rfl

/-- Pointwise evaluation of `PaperLib.MeasureTheory.ulamStepFun`. -/
theorem ulamStepFun_apply (k : ℕ) (v : Fin k → ℝ) (x : ℝ) :
    ulamStepFun k v x = ∑ i : Fin k, (ulamInterval k i).indicator (fun _ ↦ v i) x := by
  simp [ulamStepFun_def]

/-- On `ulamInterval k i`, `ulamStepFun k v` evaluates to `v i`. -/
theorem ulamStepFun_eq_of_mem {k : ℕ} (v : Fin k → ℝ) {i : Fin k} {x : ℝ}
    (hx : x ∈ ulamInterval k i) : ulamStepFun k v x = v i := by
  rw [ulamStepFun_apply, Finset.sum_eq_single i (fun j _ hji ↦ Set.indicator_of_notMem
      (fun hxj ↦ Set.disjoint_left.mp (pairwise_disjoint_ulamInterval k hji) hxj hx) _)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Set.indicator_of_mem hx]

/-- Outside `[0, 1)`, `ulamStepFun k v` vanishes identically. -/
theorem ulamStepFun_eq_zero_of_notMem {k : ℕ} (v : Fin k → ℝ) {x : ℝ}
    (hx : x ∉ Set.Ico (0 : ℝ) 1) : ulamStepFun k v x = 0 := by
  rw [ulamStepFun_apply]
  exact Finset.sum_eq_zero fun i _ ↦
    Set.indicator_of_notMem (fun hxi ↦ hx (ulamInterval_subset_Ico k i hxi)) _

/-- `ulamStepFun` vanishes at `0`. -/
@[simp] theorem ulamStepFun_zero (k : ℕ) : ulamStepFun k 0 = 0 := by ext x; simp [ulamStepFun_apply]

/-- Every `ulamStepFun k v` is Borel measurable. -/
theorem measurable_ulamStepFun (k : ℕ) (v : Fin k → ℝ) : Measurable (ulamStepFun k v) := by
  rw [show ulamStepFun k v = fun x ↦ ∑ i : Fin k, (ulamInterval k i).indicator (fun _ ↦ v i) x
    by ext x; simp [ulamStepFun_apply]]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.indicator (measurableSet_ulamInterval k i)

/-- Every `ulamStepFun k v` belongs to `MemLp` for any exponent `p : ℝ≥0∞` under
`lebesgueUnitIcc`. -/
theorem memLp_ulamStepFun (k : ℕ) (p : ℝ≥0∞) (v : Fin k → ℝ) :
    MemLp (ulamStepFun k v) p lebesgueUnitIcc := by
  have hsum : ∀ s : Finset (Fin k),
      MemLp (∑ i ∈ s, (ulamInterval k i).indicator (fun _ ↦ v i)) p lebesgueUnitIcc := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (memLp_indicator_const p (measurableSet_ulamInterval k a).nullMeasurableSet
        (v a) (Or.inr (measure_ne_top lebesgueUnitIcc _))).add ih
  exact ulamStepFun_def k v ▸ hsum Finset.univ

/-- Every `ulamStepFun k v` is `lebesgueUnitIcc`-integrable. -/
theorem integrable_ulamStepFun (k : ℕ) (v : Fin k → ℝ) :
    Integrable (ulamStepFun k v) lebesgueUnitIcc :=
  (memLp_one_iff_integrable).mp (memLp_ulamStepFun k 1 v)

/-- The element of `Lp ℝ 1 lebesgueUnitIcc` represented by `ulamStepFun k v`. -/
noncomputable def ulamStepLp (k : ℕ) (v : Fin k → ℝ) : Lp ℝ 1 lebesgueUnitIcc :=
  ∑ i : Fin k, indicatorConstLp 1 (measurableSet_ulamInterval k i)
    (measure_ne_top lebesgueUnitIcc _) (v i)

/-- Definitional unfolding of `PaperLib.MeasureTheory.ulamStepLp`. -/
theorem ulamStepLp_def (k : ℕ) (v : Fin k → ℝ) :
    ulamStepLp k v = ∑ i : Fin k, indicatorConstLp 1 (measurableSet_ulamInterval k i)
      (measure_ne_top lebesgueUnitIcc _) (v i) := by rfl

private lemma smul_indicatorConstLp_one (k : ℕ) (i : Fin k) (c : ℝ) :
    c • indicatorConstLp 1 (measurableSet_ulamInterval k i)
      (measure_ne_top lebesgueUnitIcc _) (1 : ℝ) =
      indicatorConstLp 1 (measurableSet_ulamInterval k i)
        (measure_ne_top lebesgueUnitIcc _) c := by
  ext1
  filter_upwards [Lp.coeFn_smul c (indicatorConstLp 1 (measurableSet_ulamInterval k i)
    (measure_ne_top lebesgueUnitIcc _) (1 : ℝ)),
    indicatorConstLp_coeFn (p := 1) (hs := measurableSet_ulamInterval k i)
      (hμs := measure_ne_top lebesgueUnitIcc _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := 1) (hs := measurableSet_ulamInterval k i)
      (hμs := measure_ne_top lebesgueUnitIcc _) (c := c)] with x hx1 hx2 hx3
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, hx3]
  by_cases hx : x ∈ ulamInterval k i <;> simp [hx]

/-- Almost-everywhere representative of `ulamStepLp k v` is `ulamStepFun k v`. -/
theorem ulamStepLp_coeFn (k : ℕ) (v : Fin k → ℝ) :
    (ulamStepLp k v : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] ulamStepFun k v := by
  have hsum : ∀ s : Finset (Fin k),
      (⇑(∑ i ∈ s, indicatorConstLp 1 (measurableSet_ulamInterval k i)
        (measure_ne_top lebesgueUnitIcc _) (v i)) : ℝ → ℝ) =ᵐ[lebesgueUnitIcc]
      ∑ i ∈ s, (ulamInterval k i).indicator (fun _ ↦ v i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Lp.coeFn_zero ℝ 1 lebesgueUnitIcc
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (Lp.coeFn_add _ _).trans ?_
      filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := measurableSet_ulamInterval k a)
        (hμs := measure_ne_top lebesgueUnitIcc _) (c := v a), ih] with x hx1 hx2
      rw [Pi.add_apply, hx1, hx2, Pi.add_apply]
  exact hsum Finset.univ

/-- `ulamStepLp` vanishes at `0`. -/
@[simp] theorem ulamStepLp_zero (k : ℕ) : ulamStepLp k 0 = 0 := by
  ext1
  exact (ulamStepLp_coeFn k 0).trans ((by simp : ulamStepFun k 0 = 0) ▸
    (Lp.coeFn_zero ℝ 1 lebesgueUnitIcc).symm)

/-- `ulamStepLp` is additive. -/
theorem ulamStepLp_add (k : ℕ) (u v : Fin k → ℝ) :
    ulamStepLp k (u + v) = ulamStepLp k u + ulamStepLp k v := by
  rw [ulamStepLp_def, ulamStepLp_def, ulamStepLp_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (indicatorConstLp_add).symm

/-- `ulamStepLp` commutes with scalar multiplication. -/
theorem ulamStepLp_smul (k : ℕ) (c : ℝ) (v : Fin k → ℝ) :
    ulamStepLp k (c • v) = c • ulamStepLp k v := by
  rw [ulamStepLp_def, ulamStepLp_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_indicatorConstLp_one k i ((c • v) i), Pi.smul_apply,
    ← smul_indicatorConstLp_one k i (v i), smul_smul, smul_eq_mul]

/-- `ulamStepLp` commutes with subtraction. -/
theorem ulamStepLp_sub (k : ℕ) (u v : Fin k → ℝ) :
    ulamStepLp k (u - v) = ulamStepLp k u - ulamStepLp k v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, ulamStepLp_add, ulamStepLp_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- Every `ulamStepLp k v` lies in `ulamSubspace k`. -/
theorem ulamStepLp_mem_ulamSubspace (k : ℕ) (v : Fin k → ℝ) :
    ulamStepLp k v ∈ ulamSubspace k := by
  rw [ulamStepLp_def, ulamSubspace_def]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← smul_indicatorConstLp_one k i (v i)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Characterization of `ulamSubspace k`: elements of `ulamSubspace k` are precisely
`ulamStepLp k v` for `v : Fin k → ℝ`. -/
theorem mem_ulamSubspace_iff_exists_eq_ulamStepLp (k : ℕ) (f : Lp ℝ 1 lebesgueUnitIcc) :
    f ∈ ulamSubspace k ↔ ∃ v : Fin k → ℝ, f = ulamStepLp k v := by
  refine ⟨fun hf ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ ulamStepLp_mem_ulamSubspace k v⟩
  rw [ulamSubspace_def] at hf
  refine Submodule.span_induction ?_ ⟨0, (ulamStepLp_zero k).symm⟩
    (fun _ _ _ _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by rw [hu, hv, ulamStepLp_add]⟩)
    (fun c _ _ ⟨v, hv⟩ ↦ ⟨c • v, by rw [hv, ulamStepLp_smul]⟩) hf
  classical
  rintro _ ⟨i, rfl⟩
  refine ⟨Pi.single i (1 : ℝ), ?_⟩
  rw [ulamStepLp_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [Pi.single_eq_of_ne hji, ← smul_indicatorConstLp_one, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma lebesgueUnitIcc_ulamInterval_pos (k : ℕ) (i : Fin k) :
    0 < lebesgueUnitIcc (ulamInterval k i) := by
  rw [lebesgueUnitIcc_ulamInterval, ENNReal.ofReal_pos, one_div, inv_pos]
  exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)

/-- Injectivity of `ulamStepLp k`. -/
theorem ulamStepLp_inj (k : ℕ) {v₁ v₂ : Fin k → ℝ} :
    ulamStepLp k v₁ = ulamStepLp k v₂ ↔ v₁ = v₂ := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ congrArg (ulamStepLp k) h⟩
  have hae : ulamStepFun k v₁ =ᵐ[lebesgueUnitIcc] ulamStepFun k v₂ :=
    (ulamStepLp_coeFn k v₁).symm.trans (h ▸ ulamStepLp_coeFn k v₂)
  by_contra hne
  have hsub : ulamInterval k i ⊆ {x | ulamStepFun k v₁ x ≠ ulamStepFun k v₂ x} := fun x hx ↦ by
    rw [Set.mem_ofPred, ulamStepFun_eq_of_mem v₁ hx, ulamStepFun_eq_of_mem v₂ hx]; exact hne
  exact absurd (measure_mono_null hsub (ae_iff.mp hae))
    (lebesgueUnitIcc_ulamInterval_pos k i).ne'

/-- Non-negativity characterization of `ulamStepLp k v`. -/
theorem ulamStepLp_nonneg_iff (k : ℕ) {v : Fin k → ℝ} :
    0 ≤ ulamStepLp k v ↔ ∀ i, 0 ≤ v i := by
  rw [← Lp.coeFn_nonneg]
  refine ⟨fun h i ↦ ?_, fun hv ↦ ?_⟩
  · have hae : ∀ᵐ x ∂lebesgueUnitIcc, 0 ≤ ulamStepFun k v x := by
      filter_upwards [h, ulamStepLp_coeFn k v] with x hx1 hx2; exact hx2 ▸ hx1
    by_contra hlt
    have hsub : ulamInterval k i ⊆ {x | ¬ 0 ≤ ulamStepFun k v x} := fun x hx ↦ by
      rw [Set.mem_ofPred, ulamStepFun_eq_of_mem v hx]; exact hlt
    exact absurd (measure_mono_null hsub (ae_iff.mp hae))
      (lebesgueUnitIcc_ulamInterval_pos k i).ne'
  · filter_upwards [ulamStepLp_coeFn k v] with x hx
    rw [hx, ulamStepFun_apply]
    exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hv i) _

/-- Order characterization of `ulamStepLp k`. -/
theorem ulamStepLp_le_iff (k : ℕ) {v₁ v₂ : Fin k → ℝ} :
    ulamStepLp k v₁ ≤ ulamStepLp k v₂ ↔ ∀ i, v₁ i ≤ v₂ i := by
  rw [← sub_nonneg, ← ulamStepLp_sub, ulamStepLp_nonneg_iff]; simp only [Pi.sub_apply, sub_nonneg]

/-- Set integral of `ulamStepFun k v` over a partition cell `ulamInterval k i`. -/
theorem setIntegral_ulamInterval_ulamStepFun (k : ℕ) (v : Fin k → ℝ) (i : Fin k) :
    ∫ t in ulamInterval k i, ulamStepFun k v t = (k : ℝ)⁻¹ * v i := by
  have hcongr : ∫ t in ulamInterval k i, ulamStepFun k v t = ∫ _ in ulamInterval k i, v i :=
    setIntegral_congr_fun (measurableSet_ulamInterval k i) fun _ ht ↦
      ulamStepFun_eq_of_mem v ht
  rw [hcongr, setIntegral_const, smul_eq_mul, measureReal_def, volume_ulamInterval,
    ENNReal.toReal_ofReal (by positivity), one_div]

/-- Total integral of `ulamStepLp k v` over `lebesgueUnitIcc`. -/
theorem integral_ulamStepLp (k : ℕ) (v : Fin k → ℝ) :
    ∫ x, (ulamStepLp k v : ℝ → ℝ) x ∂lebesgueUnitIcc = (k : ℝ)⁻¹ * ∑ i : Fin k, v i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Subsingleton.elim v 0, ulamStepLp_zero]; simp
  · rw [integral_congr_ae (ulamStepLp_coeFn k v),
      integral_lebesgueUnitIcc_eq_sum_ulamInterval hk (integrable_ulamStepFun k v)]
    simp_rw [setIntegral_ulamInterval_ulamStepFun, Finset.mul_sum]

/-- $L^1$ norm of `ulamStepLp k v`. -/
theorem norm_ulamStepLp (k : ℕ) (v : Fin k → ℝ) :
    ‖ulamStepLp k v‖ = (k : ℝ)⁻¹ * ∑ i : Fin k, |v i| := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Subsingleton.elim v 0, ulamStepLp_zero, norm_zero]; simp
  · rw [L1.norm_eq_integral_norm]
    have hae : (fun x ↦ ‖(ulamStepLp k v : ℝ → ℝ) x‖) =ᵐ[lebesgueUnitIcc]
        ulamStepFun k (fun i ↦ |v i|) := by
      filter_upwards [ulamStepLp_coeFn k v] with x hx
      rw [Real.norm_eq_abs, hx]
      by_cases hxIco : x ∈ Set.Ico (0 : ℝ) 1
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((biUnion_ulamInterval_eq_Ico hk).symm ▸ hxIco)
        rw [ulamStepFun_eq_of_mem v hi, ulamStepFun_eq_of_mem (fun j ↦ |v j|) hi]
      · rw [ulamStepFun_eq_zero_of_notMem v hxIco,
          ulamStepFun_eq_zero_of_notMem (fun j ↦ |v j|) hxIco, abs_zero]
    rw [integral_congr_ae hae,
      integral_lebesgueUnitIcc_eq_sum_ulamInterval hk (integrable_ulamStepFun k (fun i ↦ |v i|))]
    simp_rw [setIntegral_ulamInterval_ulamStepFun, Finset.mul_sum]

end UlamSubspace

/-! ### 2. Ulam Projections and Convergence -/

section UlamProjection

/-- Pointwise Ulam projection `Q^{(k)} f` averaging `f` over each cell `ulamInterval k i`.
Evaluates to `0` when `k = 0`. -/
noncomputable def ulamProjFun (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin k, (ulamInterval k i).indicator (fun _ ↦ (k : ℝ) * ∫ t in ulamInterval k i, f t) x

/-- Definitional unfolding of `PaperLib.MeasureTheory.ulamProjFun`. -/
theorem ulamProjFun_def (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    ulamProjFun k f x =
      ∑ i : Fin k,
        (ulamInterval k i).indicator (fun _ ↦ (k : ℝ) * ∫ t in ulamInterval k i, f t) x := by rfl

/-- `ulamProjFun k f` is `ulamStepFun k` evaluated at the cell averages. -/
theorem ulamProjFun_eq_ulamStepFun (k : ℕ) (f : ℝ → ℝ) :
    ulamProjFun k f = ulamStepFun k (fun i ↦ (k : ℝ) * ∫ t in ulamInterval k i, f t) := by
  ext x; simp [ulamProjFun_def, ulamStepFun_apply]

/-- On `ulamInterval k i`, `ulamProjFun k f` equals the cell average
`(k : ℝ) * ∫ t in ulamInterval k i, f t`. -/
theorem ulamProjFun_eq_of_mem {k : ℕ} (f : ℝ → ℝ) {i : Fin k} {x : ℝ}
    (hx : x ∈ ulamInterval k i) :
    ulamProjFun k f x = (k : ℝ) * ∫ t in ulamInterval k i, f t := by
  rw [ulamProjFun_eq_ulamStepFun, ulamStepFun_eq_of_mem _ hx]

/-- At `x = 1`, `ulamProjFun k f 1 = 0`. -/
@[simp]
theorem ulamProjFun_one_eq_zero (k : ℕ) (f : ℝ → ℝ) : ulamProjFun k f 1 = 0 := by
  rw [ulamProjFun_eq_ulamStepFun]
  exact ulamStepFun_eq_zero_of_notMem _ (fun h ↦ lt_irrefl (1 : ℝ) h.2)

/-- If `0 ≤ f` a.e. on `[0, 1]`, then `ulamProjFun k f` is everywhere non-negative. -/
theorem ulamProjFun_nonneg {k : ℕ} {f : ℝ → ℝ} (hf : 0 ≤ᵐ[lebesgueUnitIcc] f) (x : ℝ) :
    0 ≤ ulamProjFun k f x := by
  rw [ulamProjFun_def]
  refine Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ ?_) x
  rw [← setIntegral_ulamInterval_lebesgueUnitIcc]
  exact mul_nonneg (Nat.cast_nonneg k) (setIntegral_nonneg_of_ae hf)

private lemma cellAvg_abs_le_of_ae_bound {k : ℕ} {g : ℝ → ℝ} (hg_int : Integrable g lebesgueUnitIcc)
    {C : ℝ} (hM : ∀ᵐ t ∂lebesgueUnitIcc, |g t| ≤ C) (i : Fin k) :
    |(k : ℝ) * ∫ t in ulamInterval k i, g t| ≤ C := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hconst : ∫ _ in ulamInterval k i, C ∂lebesgueUnitIcc = (k : ℝ)⁻¹ * C := by
    rw [setIntegral_const, smul_eq_mul, lebesgueUnitIcc_real_ulamInterval]
  have hint_le : ∫ t in ulamInterval k i, |g t| ≤ (k : ℝ)⁻¹ * C := by
    rw [← setIntegral_ulamInterval_lebesgueUnitIcc, ← hconst]
    exact setIntegral_mono_ae hg_int.norm.integrableOn
      (integrableOn_const (hs := measure_ne_top _ _)) hM
  calc
    |(k : ℝ) * ∫ t in ulamInterval k i, g t|
        = (k : ℝ) * |∫ t in ulamInterval k i, g t| := by rw [abs_mul, abs_of_pos hk_pos]
    _ ≤ (k : ℝ) * ∫ t in ulamInterval k i, |g t| := mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict (ulamInterval k i)) g) hk_pos.le
    _ ≤ (k : ℝ) * ((k : ℝ)⁻¹ * C) := mul_le_mul_of_nonneg_left hint_le hk_pos.le
    _ = C := by rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]

/-- The **Ulam projection** $Q^{(k)} : L^1([0, 1], \lambda) \to L^1([0, 1], \lambda)$
averaging densities over the $k$ uniform partition cells (returning `0` for `k = 0`). -/
noncomputable def ulamProj (k : ℕ) : Lp ℝ 1 lebesgueUnitIcc →L[ℝ] Lp ℝ 1 lebesgueUnitIcc :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ulamStepLp k fun i ↦ (k : ℝ) * ∫ t in ulamInterval k i, (f : ℝ → ℝ) t
      map_add' := fun f g ↦ by
        rw [← ulamStepLp_add]
        congr 1; ext i
        rw [Pi.add_apply, ← mul_add]; congr 1
        rw [← setIntegral_ulamInterval_lebesgueUnitIcc,
          setIntegral_congr_ae (measurableSet_ulamInterval k i)
            ((Lp.coeFn_add f g).mono fun _ hx _ ↦ hx)]
        simp_rw [Pi.add_apply]
        rw [integral_add (L1.integrable_coeFn f).integrableOn
            (L1.integrable_coeFn g).integrableOn,
          setIntegral_ulamInterval_lebesgueUnitIcc, setIntegral_ulamInterval_lebesgueUnitIcc]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← ulamStepLp_smul]
        congr 1; ext i
        rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]; congr 1
        rw [← setIntegral_ulamInterval_lebesgueUnitIcc,
          setIntegral_congr_ae (measurableSet_ulamInterval k i)
            ((Lp.coeFn_smul c f).mono fun _ hx _ ↦ hx)]
        simp_rw [Pi.smul_apply, smul_eq_mul]
        rw [integral_const_mul, setIntegral_ulamInterval_lebesgueUnitIcc] }
    1
    (fun f ↦ by
      rw [one_mul]
      change ‖ulamStepLp k fun i ↦ (k : ℝ) * ∫ t in ulamInterval k i, (f : ℝ → ℝ) t‖ ≤ ‖f‖
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [Subsingleton.elim (fun i : Fin 0 ↦
            ((0 : ℕ) : ℝ) * ∫ t in ulamInterval 0 i, (f : ℝ → ℝ) t) 0,
          ulamStepLp_zero, norm_zero]
        exact norm_nonneg _
      · rw [norm_ulamStepLp]
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hnorm : ‖f‖ = ∑ i : Fin k, ∫ t in ulamInterval k i, |(f : ℝ → ℝ) t| := by
          rw [L1.norm_eq_integral_norm]; simp_rw [Real.norm_eq_abs]
          exact integral_lebesgueUnitIcc_eq_sum_ulamInterval hk (L1.integrable_coeFn f).norm
        calc
          (k : ℝ)⁻¹ * ∑ i : Fin k, |(k : ℝ) * ∫ t in ulamInterval k i, (f : ℝ → ℝ) t|
              = ∑ i : Fin k, ((k : ℝ)⁻¹ * (k : ℝ)) *
                  |∫ t in ulamInterval k i, (f : ℝ → ℝ) t| := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_pos hk_pos, mul_assoc]
          _ = ∑ i : Fin k, |∫ t in ulamInterval k i, (f : ℝ → ℝ) t| := by
                simp [inv_mul_cancel₀ hk_pos.ne']
          _ ≤ ∑ i : Fin k, ∫ t in ulamInterval k i, |(f : ℝ → ℝ) t| :=
                Finset.sum_le_sum fun i _ ↦ by
                  simpa only [Real.norm_eq_abs] using
                    norm_integral_le_integral_norm (μ := volume.restrict (ulamInterval k i))
                      (f : ℝ → ℝ)
          _ = ‖f‖ := hnorm.symm)

/-- Evaluation of `ulamProj k f` as an `ulamStepLp`. -/
theorem ulamProj_eq_ulamStepLp (k : ℕ) (f : Lp ℝ 1 lebesgueUnitIcc) :
    ulamProj k f = ulamStepLp k fun i ↦ (k : ℝ) * ∫ t in ulamInterval k i, (f : ℝ → ℝ) t := by
  rfl

/-- `lebesgueUnitIcc`-a.e. representative of `ulamProj k f` is `ulamProjFun k (f : ℝ → ℝ)`. -/
theorem ulamProj_coeFn (k : ℕ) (f : Lp ℝ 1 lebesgueUnitIcc) :
    (ulamProj k f : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] ulamProjFun k (f : ℝ → ℝ) := by
  rw [ulamProj_eq_ulamStepLp, ulamProjFun_eq_ulamStepFun]
  exact ulamStepLp_coeFn k _

/-- Positivity of `ulamProj k`: `0 ≤ f → 0 ≤ ulamProj k f`. -/
theorem ulamProj_nonneg {k : ℕ} {f : Lp ℝ 1 lebesgueUnitIcc} (hf : 0 ≤ f) :
    0 ≤ ulamProj k f := by
  rw [ulamProj_eq_ulamStepLp, ulamStepLp_nonneg_iff]
  intro i
  rw [← setIntegral_ulamInterval_lebesgueUnitIcc]
  exact mul_nonneg (Nat.cast_nonneg k) (setIntegral_nonneg_of_ae ((Lp.coeFn_nonneg f).mpr hf))

/-- Monotonicity of `ulamProj k`: `f ≤ g → ulamProj k f ≤ ulamProj k g`. -/
theorem ulamProj_mono {k : ℕ} {f g : Lp ℝ 1 lebesgueUnitIcc} (hfg : f ≤ g) :
    ulamProj k f ≤ ulamProj k g := by
  rw [← sub_nonneg, ← map_sub]
  exact ulamProj_nonneg (sub_nonneg.mpr hfg)

/-- Operator norm bound `‖ulamProj k‖ ≤ 1`. -/
theorem opNorm_ulamProj_le_one (k : ℕ) : ‖ulamProj k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- $L^1$-contraction property of `ulamProj k`: `‖ulamProj k f‖ ≤ ‖f‖`. -/
theorem norm_ulamProj_le (k : ℕ) (f : Lp ℝ 1 lebesgueUnitIcc) :
    ‖ulamProj k f‖ ≤ ‖f‖ :=
  ((ulamProj k).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (opNorm_ulamProj_le_one k))

/-- $L^\infty$-contraction property of `ulamProj k`:
`eLpNorm (ulamProj k f : ℝ → ℝ) ⊤ lebesgueUnitIcc ≤ eLpNorm (f : ℝ → ℝ) ⊤ lebesgueUnitIcc`. -/
theorem eLpNorm_top_ulamProj_le (k : ℕ) (f : Lp ℝ 1 lebesgueUnitIcc) :
    eLpNorm (ulamProj k f : ℝ → ℝ) ⊤ lebesgueUnitIcc ≤ eLpNorm (f : ℝ → ℝ) ⊤ lebesgueUnitIcc := by
  rw [eLpNorm_congr_ae (ulamProj_coeFn k f)]
  rcases eq_or_ne (eLpNorm (f : ℝ → ℝ) ⊤ lebesgueUnitIcc) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [show ulamProjFun 0 (f : ℝ → ℝ) = 0 by ext x; simp [ulamProjFun_def], eLpNorm_zero]
      exact bot_le
    · let C : ℝ := (eLpNorm (f : ℝ → ℝ) ⊤ lebesgueUnitIcc).toReal
      have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
      have hC_eq : ENNReal.ofReal C = eLpNorm (f : ℝ → ℝ) ⊤ lebesgueUnitIcc :=
        ENNReal.ofReal_toReal hfin
      have hae_f : ∀ᵐ t ∂lebesgueUnitIcc, |(f : ℝ → ℝ) t| ≤ C := by
        filter_upwards [eNorm_ae_le_eLpNormEssSup (f : ℝ → ℝ) lebesgueUnitIcc] with t ht
        have ht' : ENNReal.ofReal |(f : ℝ → ℝ) t| ≤ ENNReal.ofReal C := by
          rw [← Real.eNorm_eq_ofReal_abs, hC_eq]; exact ht.trans eLpNormEssSup_le_eLpNorm_top
        exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp ht'
      rw [eLpNorm_exponent_top
        ((measurable_ulamStepFun k _).aestronglyMeasurable.congr
          (EventuallyEq.of_eq (ulamProjFun_eq_ulamStepFun k (f : ℝ → ℝ)).symm))]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      have hIco_ae : ∀ᵐ x ∂lebesgueUnitIcc, x ∈ Set.Ico (0 : ℝ) 1 := by
        rw [lebesgueUnitIcc_eq_restrict_Ico]; exact ae_restrict_mem measurableSet_Ico
      filter_upwards [hIco_ae] with x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((biUnion_ulamInterval_eq_Ico hk).symm ▸ hx)
      rw [Real.eNorm_eq_ofReal_abs, ← hC_eq, ulamProjFun_eq_of_mem _ hi]
      exact ENNReal.ofReal_le_ofReal
        (cellAvg_abs_le_of_ae_bound (L1.integrable_coeFn f) hae_f i)

/-- For `0 < k`, `ulamProj k` preserves total integrals over `lebesgueUnitIcc`. -/
theorem integral_ulamProj {k : ℕ} (hk : 0 < k) (f : Lp ℝ 1 lebesgueUnitIcc) :
    ∫ x, (ulamProj k f : ℝ → ℝ) x ∂lebesgueUnitIcc = ∫ x, (f : ℝ → ℝ) x ∂lebesgueUnitIcc := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [ulamProj_eq_ulamStepLp, integral_ulamStepLp,
    integral_lebesgueUnitIcc_eq_sum_ulamInterval hk (L1.integrable_coeFn f), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]

/-- The image of `ulamProj k` lies in `ulamSubspace k`. -/
theorem ulamProj_mem_ulamSubspace (k : ℕ) (f : Lp ℝ 1 lebesgueUnitIcc) :
    ulamProj k f ∈ ulamSubspace k := by
  rw [ulamProj_eq_ulamStepLp]; exact ulamStepLp_mem_ulamSubspace k _

/-- `ulamProj k` fixes every `ulamStepLp k v`. -/
@[simp]
theorem ulamProj_ulamStepLp (k : ℕ) (v : Fin k → ℝ) :
    ulamProj k (ulamStepLp k v) = ulamStepLp k v := by
  rw [ulamProj_eq_ulamStepLp]
  congr 1; ext i
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [← setIntegral_ulamInterval_lebesgueUnitIcc,
    setIntegral_congr_ae (measurableSet_ulamInterval k i)
      ((ulamStepLp_coeFn k v).mono fun _ hx _ ↦ hx),
    setIntegral_ulamInterval_lebesgueUnitIcc, setIntegral_ulamInterval_ulamStepFun,
    ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]

/-- `ulamProj k` acts as the identity on `ulamSubspace k`. -/
theorem ulamProj_eq_self_of_mem_ulamSubspace {k : ℕ} {f : Lp ℝ 1 lebesgueUnitIcc}
    (hf : f ∈ ulamSubspace k) : ulamProj k f = f := by
  obtain ⟨v, rfl⟩ := (mem_ulamSubspace_iff_exists_eq_ulamStepLp k f).mp hf
  exact ulamProj_ulamStepLp k v

/-- Idempotence of `ulamProj k`: `ulamProj k (ulamProj k f) = ulamProj k f`. -/
@[simp]
theorem ulamProj_idempotent (k : ℕ) (f : Lp ℝ 1 lebesgueUnitIcc) :
    ulamProj k (ulamProj k f) = ulamProj k f :=
  ulamProj_eq_self_of_mem_ulamSubspace (ulamProj_mem_ulamSubspace k f)

private lemma integral_mul_ulamProj_of_ae_bound (k : ℕ) (f : Lp ℝ 1 lebesgueUnitIcc)
    {g : ℝ → ℝ} (hgm : AEStronglyMeasurable g lebesgueUnitIcc)
    (hbdd : ∃ M : ℝ, ∀ᵐ x ∂lebesgueUnitIcc, |g x| ≤ M) :
    ∫ x, g x * (ulamProj k f : ℝ → ℝ) x ∂lebesgueUnitIcc =
      ∫ x, ulamProjFun k g x * (f : ℝ → ℝ) x ∂lebesgueUnitIcc := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hlhs : (fun x ↦ g x * (ulamProj 0 f : ℝ → ℝ) x) =ᵐ[lebesgueUnitIcc]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [ulamProj_coeFn 0 f] with x hx
      simp [hx, ulamProjFun_def]
    have hrhs : (fun x ↦ ulamProjFun 0 g x * (f : ℝ → ℝ) x) =ᵐ[lebesgueUnitIcc]
        fun _ ↦ (0 : ℝ) :=
      Eventually.of_forall fun x ↦ by simp [ulamProjFun_def]
    rw [integral_congr_ae hlhs, integral_congr_ae hrhs]
  · obtain ⟨M, hM⟩ := hbdd
    have hM' : ∀ᵐ x ∂lebesgueUnitIcc, ‖g x‖ ≤ M := by simpa only [Real.norm_eq_abs] using hM
    have hg_int : Integrable g lebesgueUnitIcc := Integrable.of_bound hgm M hM'
    have hM_proj : ∀ᵐ x ∂lebesgueUnitIcc, ‖ulamProjFun k g x‖ ≤ max M 0 := by
      have hIco : ∀ᵐ x ∂lebesgueUnitIcc, x ∈ Set.Ico (0 : ℝ) 1 := by
        rw [lebesgueUnitIcc_eq_restrict_Ico]; exact ae_restrict_mem measurableSet_Ico
      filter_upwards [hIco] with x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((biUnion_ulamInterval_eq_Ico hk).symm ▸ hx)
      rw [Real.norm_eq_abs, ulamProjFun_eq_of_mem g hi]
      exact cellAvg_abs_le_of_ae_bound hg_int
        (hM.mono fun _ ht ↦ ht.trans (le_max_left _ _)) i
    have hlhs_int : Integrable (fun x ↦ g x * (ulamProj k f : ℝ → ℝ) x) lebesgueUnitIcc :=
      Integrable.bdd_mul (L1.integrable_coeFn _) hgm hM'
    have hrhs_int : Integrable (fun x ↦ ulamProjFun k g x * (f : ℝ → ℝ) x) lebesgueUnitIcc :=
      Integrable.bdd_mul (L1.integrable_coeFn _)
        ((measurable_ulamStepFun k _).aestronglyMeasurable.congr
          (EventuallyEq.of_eq (ulamProjFun_eq_ulamStepFun k g).symm)) hM_proj
    have hcongr_l : (fun x ↦ g x * (ulamProj k f : ℝ → ℝ) x) =ᵐ[lebesgueUnitIcc]
        fun x ↦ g x * ulamProjFun k (f : ℝ → ℝ) x :=
      (ulamProj_coeFn k f).mono fun _ hx ↦ by simp only; rw [hx]
    rw [integral_congr_ae hcongr_l,
      integral_lebesgueUnitIcc_eq_sum_ulamInterval hk (hlhs_int.congr hcongr_l),
      integral_lebesgueUnitIcc_eq_sum_ulamInterval hk hrhs_int]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hl_i : ∫ x in ulamInterval k i, g x * ulamProjFun k (f : ℝ → ℝ) x =
        ∫ x in ulamInterval k i, g x * ((k : ℝ) * ∫ t in ulamInterval k i, (f : ℝ → ℝ) t) :=
      setIntegral_congr_fun (measurableSet_ulamInterval k i) fun _ hx ↦ by
        rw [ulamProjFun_eq_of_mem _ hx]
    have hr_i : ∫ x in ulamInterval k i, ulamProjFun k g x * (f : ℝ → ℝ) x =
        ∫ x in ulamInterval k i, ((k : ℝ) * ∫ t in ulamInterval k i, g t) * (f : ℝ → ℝ) x :=
      setIntegral_congr_fun (measurableSet_ulamInterval k i) fun _ hx ↦ by
        rw [ulamProjFun_eq_of_mem g hx]
    rw [hl_i, hr_i, integral_mul_const, integral_const_mul]
    ring

/-- **Self-adjointness of `ulamProj`** for bounded measurable observables:
`∫ x, g x * (ulamProj k f : ℝ → ℝ) x ∂lebesgueUnitIcc =
∫ x, ulamProjFun k g x * (f : ℝ → ℝ) x ∂lebesgueUnitIcc`. -/
theorem integral_mul_ulamProj (k : ℕ) (f : Lp ℝ 1 lebesgueUnitIcc) {g : ℝ → ℝ}
    (hg : Measurable g) (hbdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) :
    ∫ x, g x * (ulamProj k f : ℝ → ℝ) x ∂lebesgueUnitIcc =
      ∫ x, ulamProjFun k g x * (f : ℝ → ℝ) x ∂lebesgueUnitIcc :=
  integral_mul_ulamProj_of_ae_bound k f hg.aestronglyMeasurable
    (hbdd.imp fun _ hM ↦ Eventually.of_forall hM)

/-- **Symmetric $L^1 \times L^\infty$ self-adjointness of `ulamProj`**:
if `g : Lp ℝ 1 lebesgueUnitIcc` is essentially bounded, then
`∫ x, (g : ℝ → ℝ) x * (ulamProj k f : ℝ → ℝ) x ∂lebesgueUnitIcc =
∫ x, (ulamProj k g : ℝ → ℝ) x * (f : ℝ → ℝ) x ∂lebesgueUnitIcc`. -/
theorem ulamProj_self_adjoint (k : ℕ) (f g : Lp ℝ 1 lebesgueUnitIcc)
    (hbdd : ∃ M : ℝ, ∀ᵐ x ∂lebesgueUnitIcc, |(g : ℝ → ℝ) x| ≤ M) :
    ∫ x, (g : ℝ → ℝ) x * (ulamProj k f : ℝ → ℝ) x ∂lebesgueUnitIcc =
      ∫ x, (ulamProj k g : ℝ → ℝ) x * (f : ℝ → ℝ) x ∂lebesgueUnitIcc := by
  rw [integral_mul_ulamProj_of_ae_bound k f (Lp.aestronglyMeasurable g) hbdd]
  refine integral_congr_ae ((ulamProj_coeFn k g).mono fun _ hx ↦ by dsimp only; rw [hx])

/-- **$L^1 \times L^\infty$ self-adjointness of `ulamProj`**:
for `f : Lp ℝ 1 lebesgueUnitIcc` and `g : Lp ℝ ∞ lebesgueUnitIcc`,
`∫ x, (g : ℝ → ℝ) x * (ulamProj k f : ℝ → ℝ) x ∂lebesgueUnitIcc =
∫ x, ulamProjFun k (g : ℝ → ℝ) x * (f : ℝ → ℝ) x ∂lebesgueUnitIcc`. -/
theorem integral_lp_mul_ulamProj (k : ℕ) (f : Lp ℝ 1 lebesgueUnitIcc)
    (g : Lp ℝ ∞ lebesgueUnitIcc) :
    ∫ x, (g : ℝ → ℝ) x * (ulamProj k f : ℝ → ℝ) x ∂lebesgueUnitIcc =
      ∫ x, ulamProjFun k (g : ℝ → ℝ) x * (f : ℝ → ℝ) x ∂lebesgueUnitIcc := by
  refine integral_mul_ulamProj_of_ae_bound k f (Lp.aestronglyMeasurable g) ⟨‖g‖, ?_⟩
  have hle : ∀ᵐ x ∂lebesgueUnitIcc, ‖(g : ℝ → ℝ) x‖ₑ ≤ ‖g‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
    exact ae_le_eLpNormEssSup
  filter_upwards [hle] with x hx
  have hx' : ENNReal.ofReal |(g : ℝ → ℝ) x| ≤ ENNReal.ofReal ‖g‖ := by
    simpa [Real.eNorm_eq_ofReal_abs, ofReal_norm] using hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg g)).mp hx'

private lemma cellIntegral_antitone_fin {k : ℕ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1))
    (hf_anti : AntitoneOn f (Set.Ioo (0 : ℝ) 1)) {i j : Fin k} (hij : i ≤ j) :
    ∫ t in ulamInterval k j, f t ≤ ∫ t in ulamInterval k i, f t := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rfl
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
    let aᵢ : ℝ := (i : ℝ) / k; let bᵢ : ℝ := ((i : ℝ) + 1) / k
    let aⱼ : ℝ := (j : ℝ) / k; let bⱼ : ℝ := ((j : ℝ) + 1) / k
    let d : ℝ := ((j : ℝ) - (i : ℝ)) / k
    have hd_nn : 0 ≤ d := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le)) hk_pos.le
    have hab_i : aᵢ ≤ bᵢ :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hk_pos.le
    have hab_j : aⱼ ≤ bⱼ :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hk_pos.le
    have haⱼ : aᵢ + d = aⱼ := by dsimp [aᵢ, aⱼ, d]; ring
    have hbⱼ : bᵢ + d = bⱼ := by dsimp [bᵢ, bⱼ, d]; ring
    have hj_eq : ∫ t in ulamInterval k j, f t = ∫ t in Set.Ioo aᵢ bᵢ, f (t + d) := by
      rw [ulamInterval_def, ← setIntegral_congr_set Ioo_ae_eq_Ico,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab_j,
        ← haⱼ, ← hbⱼ, ← intervalIntegral.integral_comp_add_right f d,
        intervalIntegral.integral_of_le hab_i, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hi_eq : ∫ t in ulamInterval k i, f t = ∫ t in Set.Ioo aᵢ bᵢ, f t := by
      rw [ulamInterval_def, ← setIntegral_congr_set Ioo_ae_eq_Ico]
    have hint_i : IntegrableOn f (Set.Ioo aᵢ bᵢ) :=
      hf_int.mono_set (Ioo_subset_Ico_self.trans (ulamInterval_subset_Icc k i))
    have hint_shift : IntegrableOn (fun t ↦ f (t + d)) (Set.Ioo aᵢ bᵢ) := by
      have hint_j : IntegrableOn f (Set.Ioc aⱼ bⱼ) := by
        rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact hf_int.mono_set (Ioo_subset_Ico_self.trans (ulamInterval_subset_Icc k j))
      have hint_j' : IntervalIntegrable (fun t ↦ f (t + d)) volume aᵢ bᵢ := by
        have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab_j).mpr hint_j).comp_add_right
          d
        rwa [← haⱼ, ← hbⱼ, add_sub_cancel_right, add_sub_cancel_right] at h1
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab_i).mp hint_j'
    rw [hj_eq, hi_eq]
    refine setIntegral_mono_on hint_shift hint_i measurableSet_Ioo fun t ht ↦ ?_
    have hti := ulamInterval_subset_Ico k i (Ioo_subset_Ico_self ht)
    have htd_i : t + d ∈ Set.Ico aⱼ bⱼ :=
      ⟨haⱼ ▸ (add_lt_add_left ht.1 d).le, hbⱼ ▸ add_lt_add_left ht.2 d⟩
    have htj := ulamInterval_subset_Ico k j htd_i
    have htd_pos : 0 < t + d := (div_nonneg (Nat.cast_nonneg _) hk_pos.le).trans_lt
      (haⱼ ▸ add_lt_add_left ht.1 d)
    exact hf_anti ⟨(div_nonneg (Nat.cast_nonneg _) hk_pos.le).trans_lt ht.1, hti.2⟩
      ⟨htd_pos, htj.2⟩ (le_add_of_nonneg_right hd_nn)

/-- `ulamProjFun k` preserves antitonicity on `[0, 1)` for integrable functions antitone on
`(0, 1)`. -/
theorem antitoneOn_ulamProjFun_Ico {k : ℕ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1))
    (hf_anti : AntitoneOn f (Set.Ioo (0 : ℝ) 1)) :
    AntitoneOn (ulamProjFun k f) (Set.Ico (0 : ℝ) 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro x _ y _ _; simp [ulamProjFun_def]
  · intro x hx y hy _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((biUnion_ulamInterval_eq_Ico hk).symm ▸ hx)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((biUnion_ulamInterval_eq_Ico hk).symm ▸ hy)
    rw [ulamProjFun_eq_of_mem f hi, ulamProjFun_eq_of_mem f hj]
    have hij : i ≤ j := by
      by_contra hlt
      have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hlt)
      have hij_le := div_le_div_of_nonneg_right h' (Nat.cast_nonneg k)
      linarith [hj.2, hi.1]
    exact mul_le_mul_of_nonneg_left (cellIntegral_antitone_fin hf_int hf_anti hij)
      (Nat.cast_nonneg k)

/-- `ulamProjFun k` preserves non-negative antitone functions from `(0, 1)` to `[0, 1]`. -/
theorem antitoneOn_ulamProjFun_of_Ioo {k : ℕ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1))
    (hf_anti : AntitoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_nn : 0 ≤ᵐ[lebesgueUnitIcc] f) :
    AntitoneOn (ulamProjFun k f) (Set.Icc (0 : ℝ) 1) := by
  have hIco := antitoneOn_ulamProjFun_Ico (k := k) hf_int hf_anti
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
  · rw [ulamProjFun_one_eq_zero]; exact ulamProjFun_nonneg hf_nn x
  · exact hIco ⟨hx.1, hxy.trans_lt hy_lt⟩ ⟨hy.1, hy_lt⟩ hxy

/-- `ulamProjFun k` preserves non-negative antitone functions on `[0, 1]`. -/
theorem antitoneOn_ulamProjFun {k : ℕ} {f : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Set.Icc (0 : ℝ) 1))
    (hf_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) :
    AntitoneOn (ulamProjFun k f) (Set.Icc (0 : ℝ) 1) :=
  antitoneOn_ulamProjFun_of_Ioo (hf_anti.integrableOn_isCompact isCompact_Icc)
    (hf_anti.mono Set.Ioo_subset_Icc_self) (by
      rw [lebesgueUnitIcc_def]; exact ae_restrict_of_forall_mem measurableSet_Icc hf_nn)

/-- $L^1$ convergence of `ulamProjFun k g` to `g` for every `g` continuous on `[0, 1]`. -/
theorem tendsto_ulamProj_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun k ↦ ∫ x in Set.Icc (0 : ℝ) 1, |ulamProjFun k g x - g x|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  refine ⟨max K 1, fun k hk ↦ ?_⟩
  have hk_nat : 0 < k := lt_of_lt_of_le Nat.one_pos ((le_max_right K 1).trans hk)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_nat
  have hinv_lt : (k : ℝ)⁻¹ < δ := inv_lt_of_inv_lt₀ hδ_pos <| by
    simpa [one_div] using hK.trans_le (by exact_mod_cast (le_max_left K 1).trans hk)
  have hint_diff : IntegrableOn (fun x ↦ |ulamProjFun k g x - g x|) (Set.Ico (0 : ℝ) 1) := by
    have hg_int : Integrable g lebesgueUnitIcc := by
      rw [lebesgueUnitIcc_def]; exact hg.integrableOn_Icc
    have h_Icc : IntegrableOn (fun x ↦ |ulamProjFun k g x - g x|) (Set.Icc (0 : ℝ) 1) := by
      rw [ulamProjFun_eq_ulamStepFun, IntegrableOn, ← lebesgueUnitIcc_def]
      exact ((integrable_ulamStepFun k _).sub hg_int).norm
    exact h_Icc.mono_set Set.Ico_subset_Icc_self
  have hpt : ∀ x ∈ Set.Ico (0 : ℝ) 1, |ulamProjFun k g x - g x| ≤ ε / 2 := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((biUnion_ulamInterval_eq_Ico hk_nat).symm ▸ hx)
    have hvol : volume.real (ulamInterval k i) = (k : ℝ)⁻¹ := by
      rw [measureReal_def, volume_ulamInterval, ENNReal.toReal_ofReal (by positivity), one_div]
    have hfin : volume (ulamInterval k i) ≠ ⊤ := by
      rw [volume_ulamInterval]; exact ENNReal.ofReal_lt_top.ne
    have hconst : (k : ℝ) * ∫ _ in ulamInterval k i, g x = g x := by
      rw [setIntegral_const, smul_eq_mul, hvol, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
    have hint_g : IntegrableOn g (ulamInterval k i) :=
      hg.integrableOn_Icc.mono_set (ulamInterval_subset_Icc k i)
    have hint_c : IntegrableOn (fun _ : ℝ ↦ g x) (ulamInterval k i) :=
      integrableOn_const (hs := hfin)
    have hdiff_eq : ulamProjFun k g x - g x = (k : ℝ) * ∫ t in ulamInterval k i, (g t - g x) := by
      rw [ulamProjFun_eq_of_mem g hi]
      conv_lhs => rw [← hconst]
      rw [← mul_sub, ← integral_sub hint_g hint_c]
    have hbd_int : ∫ t in ulamInterval k i, |g t - g x| ≤ (k : ℝ)⁻¹ * (ε / 2) := by
      rw [← show ∫ _ in ulamInterval k i, (ε / 2) = (k : ℝ)⁻¹ * (ε / 2) by
        rw [setIntegral_const, smul_eq_mul, hvol]]
      refine setIntegral_mono_on (hint_g.sub hint_c).abs (integrableOn_const (hs := hfin))
        (measurableSet_ulamInterval k i) fun t ht ↦ ?_
      have htx : dist t x < δ := by
        rw [Real.dist_eq, abs_lt]
        have hlen : ((i : ℝ) + 1) / k - (i : ℝ) / k = (k : ℝ)⁻¹ := by ring
        constructor <;> linarith [ht.1, ht.2, hi.1, hi.2, hlen]
      exact (hδ t (ulamInterval_subset_Icc k i ht) x (Set.Ico_subset_Icc_self hx) htx).le
    calc
      |ulamProjFun k g x - g x|
          = (k : ℝ) * |∫ t in ulamInterval k i, (g t - g x)| := by
            rw [hdiff_eq, abs_mul, abs_of_pos hk_pos]
      _ ≤ (k : ℝ) * ∫ t in ulamInterval k i, |g t - g x| := mul_le_mul_of_nonneg_left (by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (ulamInterval k i))
              (fun t ↦ g t - g x)) hk_pos.le
      _ ≤ (k : ℝ) * ((k : ℝ)⁻¹ * (ε / 2)) := mul_le_mul_of_nonneg_left hbd_int hk_pos.le
      _ = ε / 2 := by rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
  have hint_le : ∫ x in Set.Icc (0 : ℝ) 1, |ulamProjFun k g x - g x| ≤ ε / 2 := by
    rw [← setIntegral_congr_set Ico_ae_eq_Icc,
      ← show ∫ _ in Set.Ico (0 : ℝ) 1, (ε / 2) = ε / 2 by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico, sub_zero,
          ENNReal.toReal_ofReal zero_le_one, one_mul]]
    exact setIntegral_mono_on hint_diff (integrableOn_const (hs := measure_Ico_lt_top.ne))
      measurableSet_Ico hpt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc
    fun _ _ ↦ abs_nonneg _)]
  linarith

/-- $L^1$ convergence `ulamProj k G → G` when `G` is represented by a function continuous on
`[0, 1]`. -/
theorem tendsto_ulamProj_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    {G : Lp ℝ 1 lebesgueUnitIcc} (hG : (G : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g) :
    Tendsto (fun k ↦ ulamProj k G) atTop (𝓝 G) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_ulamProj_continuousOn hg).congr fun k ↦ ?_
  rw [L1.norm_eq_integral_norm, ← lebesgueUnitIcc_def]
  refine integral_congr_ae ?_
  have hcell : ∀ i : Fin k, ∫ t in ulamInterval k i, (G : ℝ → ℝ) t =
      ∫ t in ulamInterval k i, g t := fun i ↦ by
    rw [← setIntegral_ulamInterval_lebesgueUnitIcc,
      setIntegral_congr_ae (measurableSet_ulamInterval k i) (hG.mono fun _ hx _ ↦ hx),
      setIntegral_ulamInterval_lebesgueUnitIcc]
  have hfun : ulamProjFun k (G : ℝ → ℝ) = ulamProjFun k g := by
    ext x; simp only [ulamProjFun_def, hcell]
  filter_upwards [Lp.coeFn_sub (ulamProj k G) G, ulamProj_coeFn k G, hG] with x hsub hproj hxG
  rw [hsub, Pi.sub_apply, Real.norm_eq_abs, hproj, hfun, hxG, abs_sub_comm]

/-- Global strong $L^1$ convergence `ulamProj k f → f` for every `f : Lp ℝ 1 lebesgueUnitIcc`. -/
theorem tendsto_ulamProj (f : Lp ℝ 1 lebesgueUnitIcc) :
    Tendsto (fun k ↦ ulamProj k f) atTop (𝓝 f) := by
  have hreg : lebesgueUnitIcc.WeaklyRegular := by
    rw [lebesgueUnitIcc_def]
    exact Measure.WeaklyRegular.restrict_of_measure_ne_top
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg_err, hg_int⟩ :=
    (L1.integrable_coeFn f).exists_boundedContinuous_integral_sub_le (ε := ε / 3) (by positivity)
  let G : Lp ℝ 1 lebesgueUnitIcc := (memLp_one_iff_integrable.mpr hg_int).toLp g
  have hG_ae : (G : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g := MemLp.coeFn_toLp _
  have hfG_norm : ‖f - G‖ ≤ ε / 3 := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun x ↦ ‖(f - G : Lp ℝ 1 lebesgueUnitIcc) x‖) =ᵐ[lebesgueUnitIcc]
        fun x ↦ ‖(f : ℝ → ℝ) x - g x‖ := by
      filter_upwards [Lp.coeFn_sub f G, hG_ae] with x hsub hxG; rw [hsub, Pi.sub_apply, hxG]
    rw [integral_congr_ae hae]; exact hg_err
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (tendsto_ulamProj_of_continuousOn g.continuous.continuousOn hG_ae) (ε / 3) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have h1 : ‖ulamProj k f - ulamProj k G‖ ≤ ‖f - G‖ := by rw [← map_sub]; exact norm_ulamProj_le k _
  have h2 : ‖ulamProj k G - G‖ < ε / 3 := by simpa only [dist_eq_norm] using hK k hk
  have hsplit :
      ulamProj k f - f = (ulamProj k f - ulamProj k G) + (ulamProj k G - G) + (G - f) := by abel
  have hle1 := norm_add_le ((ulamProj k f - ulamProj k G) + (ulamProj k G - G)) (G - f)
  have hle2 := norm_add_le (ulamProj k f - ulamProj k G) (ulamProj k G - G)
  rw [← hsplit, norm_sub_rev G f] at hle1; rw [dist_eq_norm]; linarith
end UlamProjection
end MeasureTheory

/-! ### 3. Root-Reachable Finite Markov Uniqueness (`namespace PaperLib.Matrix`) -/
namespace Matrix
open _root_.Matrix
section FiniteMarkov

/-- A square real matrix `M` is **row-stochastic** if all its entries are non-negative and every
row sums to `1`. -/
@[expose]
def IsRowStochastic {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = 1

/-- Definitional unfolding of `PaperLib.Matrix.IsRowStochastic`. -/
theorem isRowStochastic_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    IsRowStochastic M = ((∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = 1) := rfl

/-- Logical characterization of `PaperLib.Matrix.IsRowStochastic`. -/
@[grind =]
theorem isRowStochastic_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} :
    IsRowStochastic M ↔ (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = 1 := Iff.rfl

/-- Every entry of a row-stochastic matrix is non-negative. -/
theorem IsRowStochastic.nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsRowStochastic M) (i j : ι) : 0 ≤ M i j := hM.1 i j

/-- Every row of a row-stochastic matrix sums to `1`. -/
theorem IsRowStochastic.row_sum_eq_one {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsRowStochastic M) (i : ι) : ∑ j, M i j = 1 := hM.2 i

/-- State `r` is **reachable** from state `i` under `M` if there is a finite directed path of
strictly positive entries from `i` to `r`. -/
@[expose]
def Reaches {ι : Type*} (M : Matrix ι ι ℝ) (i r : ι) : Prop :=
  Relation.ReflTransGen (fun u v ↦ 0 < M u v) i r

/-- Definitional unfolding of `PaperLib.Matrix.Reaches`. -/
theorem reaches_def {ι : Type*} (M : Matrix ι ι ℝ) (i r : ι) :
    Reaches M i r = Relation.ReflTransGen (fun u v ↦ 0 < M u v) i r := rfl

/-- Logical characterization of `PaperLib.Matrix.Reaches`. -/
@[grind =]
theorem reaches_iff {ι : Type*} {M : Matrix ι ι ℝ} {i r : ι} :
    Reaches M i r ↔ Relation.ReflTransGen (fun u v ↦ 0 < M u v) i r := Iff.rfl

private lemma pow_apply_nonneg_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (m : ℕ) (i j : ι) : 0 ≤ (M ^ m) i j := by
  induction m generalizing i j with
  | zero => rw [pow_zero]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (hM k j)

private lemma mul_pow_pos_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {m : ℕ} {i l j : ι}
    (hl : 0 < (M ^ m) i l) (hlj : 0 < M l j) : 0 < (M ^ (m + 1)) i j := by
  rw [pow_succ, Matrix.mul_apply]
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (pow_apply_nonneg_of_nonneg hM m i k) (hM k j))
    ⟨l, Finset.mem_univ l, mul_pos hl hlj⟩

/-- For a non-negative matrix `M`, `Reaches M i r` holds if and only if some matrix power
`(M ^ m) i r` is strictly positive. -/
theorem reaches_iff_exists_pow_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (i r : ι) :
    Reaches M i r ↔ ∃ m : ℕ, 0 < (M ^ m) i r := by
  rw [reaches_iff]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | tail _ hbc ih => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, mul_pow_pos_step hM hm hbc⟩
  · rintro ⟨m, hm⟩
    induction m generalizing i r with
    | zero =>
      by_cases hir : i = r
      · subst hir; exact .refl
      · simp [hir] at hm
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply] at hm
      obtain ⟨l, _, hl⟩ := (Finset.sum_pos_iff_of_nonneg fun k _ ↦
        mul_nonneg (pow_apply_nonneg_of_nonneg hM m i k) (hM k r)).mp hm
      exact (ih i l (lt_of_le_of_ne (pow_apply_nonneg_of_nonneg hM m i l)
        fun h0 ↦ by simp [← h0] at hl)).tail
        (lt_of_le_of_ne (hM l r) fun h0 ↦ by simp [← h0] at hl)

/-- If `M` is non-negative and `r` has a positive self-loop `0 < M r r` reachable from every
state `i`, then there exists a uniform positive step `m` with `0 < (M ^ m) i r` for all `i`. -/
theorem exists_pow_pos_of_root_reachable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {r : ι} (hrr : 0 < M r r)
    (hreach : ∀ i : ι, Reaches M i r) :
    ∃ m : ℕ, 0 < m ∧ ∀ i : ι, 0 < (M ^ m) i r := by
  choose step hstep using fun i ↦ (reaches_iff_exists_pow_pos hM i r).mp (hreach i)
  let m : ℕ := max 1 (Finset.univ.sup step)
  have hrr_pow : ∀ d : ℕ, 0 < (M ^ d) r r := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih => exact mul_pow_pos_step hM ih hrr
  refine ⟨m, lt_of_lt_of_le Nat.one_pos (le_max_left 1 _), fun i ↦ ?_⟩
  have hi_le : step i ≤ m := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right 1 _)
  rw [show m = step i + (m - step i) by omega, pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun k _ ↦ mul_nonneg (pow_apply_nonneg_of_nonneg hM _ i k)
      (pow_apply_nonneg_of_nonneg hM _ k r))
    ⟨r, Finset.mem_univ r, mul_pos (hstep i) (hrr_pow (m - step i))⟩

private lemma sum_mulVec_transpose_eq {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsRowStochastic M) (u : ι → ℝ) :
    ∑ j, (Mᵀ *ᵥ u) j = ∑ i, u i := by
  simp only [mulVec, dotProduct, transpose_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hM.row_sum_eq_one, one_mul]

private lemma sum_pow_transpose_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsRowStochastic M) (m : ℕ) (u : ι → ℝ) :
    ∑ j, ((Mᵀ ^ m) *ᵥ u) j = ∑ i, u i := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ← mulVec_mulVec, sum_mulVec_transpose_eq hM, ih]

private lemma nonneg_pow_transpose_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (m : ℕ) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (j : ι) : 0 ≤ ((Mᵀ ^ m) *ᵥ u) j := by
  rw [← transpose_pow, mulVec, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (by rw [transpose_apply]; exact pow_apply_nonneg_of_nonneg hM m i j) (hu i)

/-- Every row-stochastic matrix on a nonempty finite state space admits at least one stationary
probability vector `v` satisfying `Mᵀ *ᵥ v = v`. -/
theorem exists_probVec_mulVec_transpose_of_isRowStochastic {ι : Type*} [Fintype ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : IsRowStochastic M) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧ Mᵀ *ᵥ v = v := by
  classical
  let S : Set (ι → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}
  have hS_sub : S ⊆ Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1) := fun v hv i _ ↦
    ⟨hv.1 i, (Finset.single_le_sum (fun j _ ↦ hv.1 j) (Finset.mem_univ i)).trans_eq hv.2⟩
  have hS_closed : IsClosed S := by
    have hS_eq : S = (⋂ i : ι, {v : ι → ℝ | 0 ≤ v i}) ∩ {v : ι → ℝ | ∑ i, v i = 1} := by
      ext v; simp [S]
    rw [hS_eq]
    exact IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (f := fun v : ι → ℝ ↦ ∑ i, v i) (by fun_prop) continuous_const)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  obtain ⟨r⟩ := ‹Nonempty ι›
  let v₀ : ι → ℝ := Pi.single r (1 : ℝ)
  have hv₀_nn : ∀ i, 0 ≤ v₀ i := fun i ↦ by by_cases h : i = r <;> simp [v₀, h]
  have hv₀_sum : ∑ i, v₀ i = 1 := by simp [v₀]
  let a : ℕ → ι → ℝ := fun n ↦ ((n + 1 : ℝ)⁻¹) • ∑ j ∈ Finset.range (n + 1), (Mᵀ ^ j) *ᵥ v₀
  have ha_mem : ∀ n, a n ∈ S := fun n ↦ by
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [a, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun j _ ↦ nonneg_pow_transpose_mulVec hM.nonneg j hv₀_nn i)
    · simp only [a, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [sum_pow_transpose_mulVec_eq hM _ v₀, hv₀_sum]
      simp [hn_pos.ne']
  obtain ⟨v, hv_mem, φ, hφ, hlim⟩ := hS_compact.tendsto_subseq ha_mem
  refine ⟨v, hv_mem.1, hv_mem.2, ?_⟩
  have hmul_cont : Continuous (fun w : ι → ℝ ↦ Mᵀ *ᵥ w) := by fun_prop
  have hlim_diff : Tendsto (fun k ↦ Mᵀ *ᵥ a (φ k) - a (φ k)) atTop (𝓝 (Mᵀ *ᵥ v - v)) :=
    ((hmul_cont.tendsto v).comp hlim).sub hlim
  have hdiff_eq : ∀ n : ℕ, Mᵀ *ᵥ a n - a n = ((n + 1 : ℝ)⁻¹) • ((Mᵀ ^ (n + 1)) *ᵥ v₀ - v₀) := by
    intro n; dsimp only [a]
    rw [mulVec_smul, ← smul_sub, Matrix.mulVec_sum]
    congr 1
    have hshift : ∑ j ∈ Finset.range (n + 1), Mᵀ *ᵥ ((Mᵀ ^ j) *ᵥ v₀) =
        ∑ j ∈ Finset.range (n + 1), (Mᵀ ^ (j + 1)) *ᵥ v₀ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mulVec_mulVec, ← pow_succ']
    rw [hshift, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun j ↦ (Mᵀ ^ j) *ᵥ v₀) (n + 1), pow_zero, one_mulVec]
  have hzero_lim : Tendsto (fun k ↦ Mᵀ *ᵥ a (φ k) - a (φ k)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    refine squeeze_zero_norm (a := fun k ↦ ((φ k : ℝ) + 1)⁻¹) (fun k ↦ ?_)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
        |>.atTop_add tendsto_const_nhds))
    rw [hdiff_eq (φ k), Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity)]
    have hnn := nonneg_pow_transpose_mulVec hM.nonneg (φ k + 1) hv₀_nn
    have h1_le : ((Mᵀ ^ (φ k + 1)) *ᵥ v₀) i ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans_eq
        ((sum_pow_transpose_mulVec_eq hM _ v₀).trans hv₀_sum)
    have h2_le : v₀ i ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ hv₀_nn j) (Finset.mem_univ i)).trans_eq hv₀_sum
    have habs : |((Mᵀ ^ (φ k + 1)) *ᵥ v₀) i - v₀ i| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [h1_le, hv₀_nn i], by linarith [hnn i, h2_le]⟩
    exact (mul_le_of_le_one_right (by positivity) habs).trans_eq (by ring)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim_diff hzero_lim)

private lemma mulVec_transpose_abs_eq_of_eq {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsRowStochastic M) {u : ι → ℝ} (hu : Mᵀ *ᵥ u = u) :
    Mᵀ *ᵥ (fun i ↦ |u i|) = fun i ↦ |u i| := by
  have hle : ∀ j, |u j| ≤ (Mᵀ *ᵥ (fun i ↦ |u i|)) j := fun j ↦ calc
    |u j| = |(Mᵀ *ᵥ u) j| := by rw [hu]
    _ = |∑ i, M i j * u i| := by simp [mulVec, dotProduct]
    _ ≤ ∑ i, |M i j * u i| := Finset.abs_sum_le_sum_abs _ _
    _ = (Mᵀ *ᵥ (fun i ↦ |u i|)) j := by
        simp [mulVec, dotProduct, abs_mul, abs_of_nonneg (hM.nonneg _ _)]
  ext j
  by_contra hne
  exact (Finset.sum_lt_sum (fun i _ ↦ hle i)
    ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) (Ne.symm hne)⟩).ne
    (sum_mulVec_transpose_eq hM _).symm

/-- **Root-reachable finite Markov uniqueness**:
every row-stochastic matrix `M : Matrix ι ι ℝ` admitting a root state `r` with `0 < M r r`
reachable from every state admits a unique stationary probability vector `v` satisfying
`Mᵀ *ᵥ v = v`. -/
theorem existsUnique_probVec_mulVec_transpose_of_root_reachable {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsRowStochastic M)
    (hroot : ∃ r : ι, 0 < M r r ∧ ∀ i : ι, Reaches M i r) :
    ∃! v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧ Mᵀ *ᵥ v = v := by
  classical
  obtain ⟨r, hrr, hreach⟩ := hroot
  have : Nonempty ι := ⟨r⟩
  obtain ⟨v, hv_nn, hv_sum, hv_fix⟩ := exists_probVec_mulVec_transpose_of_isRowStochastic hM
  refine ⟨v, ⟨hv_nn, hv_sum, hv_fix⟩, fun v' ⟨_hv'_nn, hv'_sum, hv'_fix⟩ ↦ ?_⟩
  obtain ⟨m, _, hm_pos⟩ := exists_pow_pos_of_root_reachable hM.nonneg hrr hreach
  let u : ι → ℝ := v' - v
  have hu_fix : Mᵀ *ᵥ u = u := by simp only [u, mulVec_sub, hv'_fix, hv_fix]
  have hu_abs_fix : Mᵀ *ᵥ (fun i ↦ |u i|) = fun i ↦ |u i| :=
    mulVec_transpose_abs_eq_of_eq hM hu_fix
  let uPos : ι → ℝ := fun i ↦ max (u i) 0
  let uNeg : ι → ℝ := fun i ↦ max (-u i) 0
  have huPos_fix : Mᵀ *ᵥ uPos = uPos := by
    have heq : uPos = (1 / 2 : ℝ) • ((fun i ↦ |u i|) + u) := by
      ext i; simp only [uPos, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rcases le_total (u i) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h]; ring
      · rw [abs_of_nonneg h, max_eq_left h]; ring
    rw [heq, mulVec_smul, mulVec_add, hu_abs_fix, hu_fix]
  have huNeg_fix : Mᵀ *ᵥ uNeg = uNeg := by
    have heq : uNeg = (1 / 2 : ℝ) • ((fun i ↦ |u i|) - u) := by
      ext i; simp only [uNeg, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rcases le_total (u i) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]; ring
    rw [heq, mulVec_smul, mulVec_sub, hu_abs_fix, hu_fix]
  have hpow_fix : ∀ (d : ℕ) {w : ι → ℝ}, Mᵀ *ᵥ w = w → (Mᵀ ^ d) *ᵥ w = w := fun d {w} hw ↦ by
    induction d with | zero => simp | succ d ih => rw [pow_succ', ← mulVec_mulVec, ih, hw]
  have hzero_of_root : ∀ {w : ι → ℝ}, (∀ i, 0 ≤ w i) → (Mᵀ ^ m) *ᵥ w = w → w r = 0 →
      ∀ i, w i = 0 := fun {w} hw_nn hw_pow hwr i ↦ by
    by_contra hwi
    have hsum_pos : 0 < ((M ^ m)ᵀ *ᵥ w) r := by
      rw [mulVec, dotProduct]
      exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (by
          rw [transpose_apply]; exact pow_apply_nonneg_of_nonneg hM.nonneg m j r) (hw_nn j))
        ⟨i, Finset.mem_univ i, by
          simpa only [transpose_apply] using
            mul_pos (hm_pos i) (lt_of_le_of_ne (hw_nn i) (Ne.symm hwi))⟩
    rw [transpose_pow, hw_pow] at hsum_pos; exact hsum_pos.ne' hwr
  have hu_split_sum : ∑ i, uPos i = ∑ i, uNeg i := by
    have hu_sum : ∑ i, u i = 0 := by
      simp only [u, Pi.sub_apply, Finset.sum_sub_distrib, hv'_sum, hv_sum, sub_self]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hu_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rcases le_total (u i) 0 with h | h <;> simp [uPos, uNeg, h]
  have hboth_zero : ∀ {w₁ w₂ : ι → ℝ}, (∀ i, 0 ≤ w₁ i) → (∀ i, 0 ≤ w₂ i) →
      (Mᵀ ^ m) *ᵥ w₁ = w₁ → ∑ i, w₁ i = ∑ i, w₂ i → w₁ r = 0 →
      ∀ i, w₁ i = 0 ∧ w₂ i = 0 := fun {w₁ w₂} hw₁ hw₂ hw₁_pow hsum hw₁r ↦ by
    have h1 : ∀ i, w₁ i = 0 := hzero_of_root hw₁ hw₁_pow hw₁r
    have h2sum : ∑ i, w₂ i = 0 := by rw [← hsum]; exact Finset.sum_eq_zero fun i _ ↦ h1 i
    exact fun i ↦ ⟨h1 i, (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw₂ j).mp h2sum i
      (Finset.mem_univ i)⟩
  have hu_zero : ∀ i, uPos i = 0 ∧ uNeg i = 0 := by
    rcases le_total (u r) 0 with hr | hr
    · exact hboth_zero (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
        (hpow_fix m huPos_fix) hu_split_sum (max_eq_right hr)
    · exact fun i ↦ (hboth_zero (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
        (hpow_fix m huNeg_fix) hu_split_sum.symm (max_eq_right (neg_nonpos.mpr hr)) i).symm
  exact funext fun i ↦ sub_eq_zero.mp <| by
    have hdiff : uPos i - uNeg i = u i := by
      rcases le_total (u i) 0 with h | h <;> simp [uPos, uNeg, h]
    change u i = 0; rw [← hdiff, (hu_zero i).1, (hu_zero i).2, sub_zero]
end FiniteMarkov
end Matrix

/-! ### 4. Ulam Transition Matrix and Ulam Operator -/
namespace MeasureTheory
section UlamOperator

/-- The **Ulam transition matrix** $M_\tau^{(k)}$ with entries
$(M_\tau^{(k)})_{i, j} = k \, \lambda(\tau^{-1}(J_j) \cap J_i)$. -/
noncomputable def ulamMatrix (τ : ℝ → ℝ) (k : ℕ) : _root_.Matrix (Fin k) (Fin k) ℝ :=
  _root_.Matrix.of fun i j ↦
    (k : ℝ) * (lebesgueUnitIcc (τ ⁻¹' ulamInterval k j ∩ ulamInterval k i)).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.ulamMatrix`. -/
theorem ulamMatrix_def (τ : ℝ → ℝ) (k : ℕ) :
    ulamMatrix τ k = _root_.Matrix.of fun i j ↦
      (k : ℝ) * (lebesgueUnitIcc (τ ⁻¹' ulamInterval k j ∩ ulamInterval k i)).toReal := by rfl

/-- Entry formula for `PaperLib.MeasureTheory.ulamMatrix`. -/
@[grind =]
theorem ulamMatrix_apply (τ : ℝ → ℝ) (k : ℕ) (i j : Fin k) :
    ulamMatrix τ k i j =
      (k : ℝ) * (lebesgueUnitIcc (τ ⁻¹' ulamInterval k j ∩ ulamInterval k i)).toReal := by rfl

/-- Non-negativity of all entries of `ulamMatrix τ k`. -/
theorem ulamMatrix_nonneg (τ : ℝ → ℝ) (k : ℕ) (i j : Fin k) :
    0 ≤ ulamMatrix τ k i j :=
  mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg

private lemma ulamMatrix_row_sum_eq_one_of_aemeasurable {τ : ℝ → ℝ}
    (hτm : AEMeasurable τ lebesgueUnitIcc)
    (hmaps : ∀ᵐ x ∂lebesgueUnitIcc, τ x ∈ Set.Ico (0 : ℝ) 1) {k : ℕ} (i : Fin k) :
    ∑ j : Fin k, ulamMatrix τ k i j = 1 := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmeas : ∀ j : Fin k, NullMeasurableSet (τ ⁻¹' ulamInterval k j ∩ ulamInterval k i)
      lebesgueUnitIcc := fun j ↦
    (hτm.nullMeasurableSet_preimage (measurableSet_ulamInterval k j)).inter
      (measurableSet_ulamInterval k i).nullMeasurableSet
  have hdisj : Pairwise (Function.onFun Disjoint
      fun j : Fin k ↦ τ ⁻¹' ulamInterval k j ∩ ulamInterval k i) := fun _ _ hab ↦
    ((pairwise_disjoint_ulamInterval k hab).preimage τ).inter_left _ |>.inter_right _
  have hunion : (⋃ j : Fin k, (τ ⁻¹' ulamInterval k j ∩ ulamInterval k i)) =
      τ ⁻¹' Set.Ico (0 : ℝ) 1 ∩ ulamInterval k i := by
    rw [← Set.iUnion_inter, ← Set.preimage_iUnion, biUnion_ulamInterval_eq_Ico hk]
  have hae_eq : (τ ⁻¹' Set.Ico (0 : ℝ) 1 ∩ ulamInterval k i : Set ℝ) =ᵐ[lebesgueUnitIcc]
      ulamInterval k i := by
    refine ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr Set.inter_subset_right], ?_⟩
    have hsub : ulamInterval k i \ (τ ⁻¹' Set.Ico (0 : ℝ) 1 ∩ ulamInterval k i) ⊆
        {x | τ x ∉ Set.Ico (0 : ℝ) 1} := fun _ hx hmem ↦ hx.2 ⟨hmem, hx.1⟩
    exact measure_mono_null hsub (ae_iff.mp hmaps)
  have hsum_meas : ∑ j : Fin k, lebesgueUnitIcc (τ ⁻¹' ulamInterval k j ∩ ulamInterval k i) =
      lebesgueUnitIcc (ulamInterval k i) := by
    rw [← measure_biUnion_finset₀ (fun _ _ _ _ hab ↦ (hdisj hab).aedisjoint) (fun j _ ↦ hmeas j),
      show (⋃ j ∈ (Finset.univ : Finset (Fin k)), τ ⁻¹' ulamInterval k j ∩ ulamInterval k i) =
        ⋃ j : Fin k, (τ ⁻¹' ulamInterval k j ∩ ulamInterval k i) by ext x; simp,
      hunion, measure_congr hae_eq]
  have htoReal : ∑ j : Fin k, (lebesgueUnitIcc (τ ⁻¹' ulamInterval k j ∩ ulamInterval k i)).toReal =
      (k : ℝ)⁻¹ := by
    rw [← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top lebesgueUnitIcc _), hsum_meas,
      ← measureReal_def, lebesgueUnitIcc_real_ulamInterval]
  simp_rw [ulamMatrix_apply, ← Finset.mul_sum, htoReal]
  exact mul_inv_cancel₀ hk_pos.ne'

/-- Row sums of `ulamMatrix τ k` equal `1` whenever `τ` is measurable and maps `[0, 1)` into
`[0, 1)` `lebesgueUnitIcc`-a.e. -/
theorem ulamMatrix_row_sum_eq_one_of_ae {τ : ℝ → ℝ} (hτm : Measurable τ)
    (hmaps : ∀ᵐ x ∂lebesgueUnitIcc, τ x ∈ Set.Ico (0 : ℝ) 1) {k : ℕ} (i : Fin k) :
    ∑ j : Fin k, ulamMatrix τ k i j = 1 :=
  ulamMatrix_row_sum_eq_one_of_aemeasurable hτm.aemeasurable hmaps i

/-- Row sums of `ulamMatrix τ k` equal `1` when `τ` is measurable and maps `[0, 1)` into
`[0, 1)`. -/
theorem ulamMatrix_row_sum_eq_one_of_mapsTo {τ : ℝ → ℝ} (hτm : Measurable τ)
    (hmaps : Set.MapsTo τ (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1)) {k : ℕ} (i : Fin k) :
    ∑ j : Fin k, ulamMatrix τ k i j = 1 := by
  refine ulamMatrix_row_sum_eq_one_of_ae hτm ?_ i
  rw [lebesgueUnitIcc_eq_restrict_Ico]
  exact ae_restrict_of_forall_mem measurableSet_Ico fun _ hx ↦ hmaps hx

/-- Row sums of `ulamMatrix τ k` equal `1` when `τ` is quasi-measure-preserving for
`lebesgueUnitIcc`. -/
theorem ulamMatrix_row_sum_eq_one {τ : ℝ → ℝ}
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) {k : ℕ} (i : Fin k) :
    ∑ j : Fin k, ulamMatrix τ k i j = 1 := by
  refine ulamMatrix_row_sum_eq_one_of_aemeasurable hτ.aemeasurable ?_ i
  have hnull : lebesgueUnitIcc (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [lebesgueUnitIcc_eq_restrict_Ico, Measure.restrict_apply measurableSet_Ico.compl,
      Set.compl_inter_self, measure_empty]
  have h_ae : (τ ⁻¹' Set.Ico (0 : ℝ) 1)ᶜᶜ ∈ ae lebesgueUnitIcc :=
    compl_mem_ae_iff.mpr (by simpa only [Set.preimage_compl] using hτ.preimage_null hnull)
  rwa [compl_compl] at h_ae

/-- `ulamMatrix τ k` is row-stochastic whenever `τ` is quasi-measure-preserving for
`lebesgueUnitIcc`. -/
theorem ulamMatrix_isRowStochastic {τ : ℝ → ℝ}
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) (k : ℕ) :
    Matrix.IsRowStochastic (ulamMatrix τ k) :=
  ⟨ulamMatrix_nonneg τ k, fun i ↦ ulamMatrix_row_sum_eq_one hτ i⟩

/-- The **Ulam operator** $P_\tau^{(k)} := Q^{(k)} \circ P_\tau \circ Q^{(k)}$ on
$L^1([0, 1], \lambda)$. -/
noncomputable def ulamOp (τ : ℝ → ℝ)
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) (k : ℕ) :
    Lp ℝ 1 lebesgueUnitIcc →L[ℝ] Lp ℝ 1 lebesgueUnitIcc :=
  (ulamProj k).comp ((frobeniusPerron τ hτ).comp (ulamProj k))

/-- Definitional unfolding of `PaperLib.MeasureTheory.ulamOp`. -/
theorem ulamOp_def (τ : ℝ → ℝ)
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) (k : ℕ) :
    ulamOp τ hτ k = (ulamProj k).comp ((frobeniusPerron τ hτ).comp (ulamProj k)) := by rfl

/-- Evaluation of `PaperLib.MeasureTheory.ulamOp`. -/
theorem ulamOp_apply (τ : ℝ → ℝ)
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) (k : ℕ)
    (f : Lp ℝ 1 lebesgueUnitIcc) :
    ulamOp τ hτ k f = ulamProj k (frobeniusPerron τ hτ (ulamProj k f)) := by rfl

/-- Composition of `ulamOp τ hτ k` with `ulamProj k` collapses the inner projection. -/
theorem ulamOp_comp_ulamProj (τ : ℝ → ℝ)
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) (k : ℕ)
    (f : Lp ℝ 1 lebesgueUnitIcc) :
    ulamOp τ hτ k (ulamProj k f) = ulamProj k (frobeniusPerron τ hτ (ulamProj k f)) := by
  rw [ulamOp_apply, ulamProj_idempotent]

/-- On `ulamSubspace k`, `ulamOp τ hτ k` simplifies to `ulamProj k ∘ frobeniusPerron τ hτ`. -/
theorem ulamOp_eq_frobeniusPerron_on_ulamSubspace {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc} {k : ℕ}
    {f : Lp ℝ 1 lebesgueUnitIcc} (hf : f ∈ ulamSubspace k) :
    ulamOp τ hτ k f = ulamProj k (frobeniusPerron τ hτ f) := by
  rw [ulamOp_apply, ulamProj_eq_self_of_mem_ulamSubspace hf]

/-- The image of `ulamOp τ hτ k` always lies in `ulamSubspace k`. -/
theorem ulamOp_mem_ulamSubspace (τ : ℝ → ℝ)
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) (k : ℕ)
    (f : Lp ℝ 1 lebesgueUnitIcc) : ulamOp τ hτ k f ∈ ulamSubspace k :=
  ulamProj_mem_ulamSubspace k _

/-- Positivity of `ulamOp`: `0 ≤ f → 0 ≤ ulamOp τ hτ k f`. -/
theorem ulamOp_nonneg {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc} {k : ℕ}
    {f : Lp ℝ 1 lebesgueUnitIcc} (hf : 0 ≤ f) : 0 ≤ ulamOp τ hτ k f :=
  ulamProj_nonneg (frobeniusPerron_nonneg (ulamProj_nonneg hf))

/-- Monotonicity of `ulamOp`: `f ≤ g → ulamOp τ hτ k f ≤ ulamOp τ hτ k g`. -/
theorem ulamOp_mono {τ : ℝ → ℝ}
    {hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc} {k : ℕ}
    {f g : Lp ℝ 1 lebesgueUnitIcc} (hfg : f ≤ g) :
    ulamOp τ hτ k f ≤ ulamOp τ hτ k g :=
  ulamProj_mono (frobeniusPerron_mono (ulamProj_mono hfg))

/-- $L^1$-contraction property of `ulamOp`. -/
theorem norm_ulamOp_le (τ : ℝ → ℝ)
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) (k : ℕ)
    (f : Lp ℝ 1 lebesgueUnitIcc) : ‖ulamOp τ hτ k f‖ ≤ ‖f‖ :=
  (norm_ulamProj_le k _).trans ((norm_frobeniusPerron_le _).trans (norm_ulamProj_le k f))

/-- Operator norm bound `‖ulamOp τ hτ k‖ ≤ 1`. -/
theorem opNorm_ulamOp_le_one (τ : ℝ → ℝ)
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) (k : ℕ) :
    ‖ulamOp τ hτ k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (one_mul ‖f‖).symm ▸ norm_ulamOp_le τ hτ k f

/-- For `0 < k`, `ulamOp τ hτ k` preserves total integrals over `lebesgueUnitIcc`. -/
theorem integral_ulamOp {τ : ℝ → ℝ}
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) {k : ℕ} (hk : 0 < k)
    (f : Lp ℝ 1 lebesgueUnitIcc) :
    ∫ x, (ulamOp τ hτ k f : ℝ → ℝ) x ∂lebesgueUnitIcc = ∫ x, (f : ℝ → ℝ) x ∂lebesgueUnitIcc := by
  rw [ulamOp_apply, integral_ulamProj hk, integral_frobeniusPerron, integral_ulamProj hk]

/-- **Exact matrix correspondence for `ulamOp`**: on `ulamSubspace k`, `ulamOp τ hτ k` acts on
coefficient vectors `v : Fin k → ℝ` via left multiplication by `ulamMatrix τ k` (equivalently
`(ulamMatrix τ k)ᵀ *ᵥ v`). -/
theorem ulamOp_ulamStepLp (τ : ℝ → ℝ)
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) (k : ℕ) (v : Fin k → ℝ) :
    ulamOp τ hτ k (ulamStepLp k v) = ulamStepLp k ((ulamMatrix τ k)ᵀ *ᵥ v) := by
  rw [ulamOp_eq_frobeniusPerron_on_ulamSubspace (ulamStepLp_mem_ulamSubspace k v),
    ulamProj_eq_ulamStepLp]
  congr 1; ext j
  rw [← setIntegral_ulamInterval_lebesgueUnitIcc,
    setIntegral_frobeniusPerron _ (measurableSet_ulamInterval k j),
    setIntegral_congr_ae₀ (hτ.aemeasurable.nullMeasurableSet_preimage
      (measurableSet_ulamInterval k j)) ((ulamStepLp_coeFn k v).mono fun _ hx _ ↦ hx)]
  simp_rw [ulamStepFun_def, Finset.sum_apply]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      IntegrableOn ((ulamInterval k i).indicator (fun _ ↦ v i))
        (τ ⁻¹' ulamInterval k j) lebesgueUnitIcc := fun i _ ↦
    ((integrable_const (v i)).indicator (measurableSet_ulamInterval k i)).integrableOn
  rw [integral_finsetSum _ hint, Finset.mul_sum]
  simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.transpose_apply, ulamMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_indicator (measurableSet_ulamInterval k i), setIntegral_const, smul_eq_mul,
    measureReal_def]; ring

/-- Iterate correspondence for `ulamOp`: `(ulamOp τ hτ k)^[n]` acts on `ulamStepLp k v` via
`((ulamMatrix τ k)ᵀ ^ n) *ᵥ v`. -/
theorem ulamOp_iterate_ulamStepLp (τ : ℝ → ℝ)
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) (k n : ℕ) (v : Fin k → ℝ) :
    ((ulamOp τ hτ k)^[n]) (ulamStepLp k v) = ulamStepLp k (((ulamMatrix τ k)ᵀ ^ n) *ᵥ v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ulamOp_ulamStepLp, _root_.Matrix.mulVec_mulVec,
      ← pow_succ']

/-- **Uniqueness of the Ulam invariant density**: if `ulamMatrix τ k` admits a positive-loop
root state `r` reachable from every state, then `ulamOp τ hτ k` admits a unique invariant
probability density `f ∈ Lp ℝ 1 lebesgueUnitIcc` (and it belongs to `ulamSubspace k`). -/
theorem existsUnique_ulamOp_fixedPt_of_root_reachable {τ : ℝ → ℝ}
    (hτ : QuasiMeasurePreserving τ lebesgueUnitIcc lebesgueUnitIcc) (k : ℕ)
    (hroot : ∃ r : Fin k,
      0 < ulamMatrix τ k r r ∧ ∀ i : Fin k, Matrix.Reaches (ulamMatrix τ k) i r) :
    ∃! f : Lp ℝ 1 lebesgueUnitIcc,
      0 ≤ f ∧ ∫ x, (f : ℝ → ℝ) x ∂lebesgueUnitIcc = 1 ∧ ulamOp τ hτ k f = f := by
  obtain ⟨r, hr_diag, hr_reach⟩ := hroot
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt r.isLt)
  obtain ⟨p, ⟨hp_nn, hp_sum, hp_fix⟩, hp_uniq⟩ :=
    Matrix.existsUnique_probVec_mulVec_transpose_of_root_reachable
      (ulamMatrix_isRowStochastic hτ k) ⟨r, hr_diag, hr_reach⟩
  let f₀ : Lp ℝ 1 lebesgueUnitIcc := ulamStepLp k ((k : ℝ) • p)
  have hf₀_nn : 0 ≤ f₀ := (ulamStepLp_nonneg_iff k).mpr fun i ↦ mul_nonneg hk_pos.le (hp_nn i)
  have hf₀_int : ∫ x, (f₀ : ℝ → ℝ) x ∂lebesgueUnitIcc = 1 := by
    rw [integral_ulamStepLp]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hp_sum, mul_one]
    exact inv_mul_cancel₀ hk_pos.ne'
  have hf₀_fix : ulamOp τ hτ k f₀ = f₀ := by
    rw [ulamOp_ulamStepLp, _root_.Matrix.mulVec_smul, hp_fix]
  refine ⟨f₀, ⟨hf₀_nn, hf₀_int, hf₀_fix⟩, fun f ⟨hf_nn, hf_int, hf_fix⟩ ↦ ?_⟩
  have hf_mem : f ∈ ulamSubspace k := by rw [← hf_fix]; exact ulamOp_mem_ulamSubspace τ hτ k f
  obtain ⟨v, rfl⟩ := (mem_ulamSubspace_iff_exists_eq_ulamStepLp k f).mp hf_mem
  have hv_sum : (k : ℝ)⁻¹ * ∑ i, v i = 1 := by rwa [integral_ulamStepLp] at hf_int
  have hv_fix : (ulamMatrix τ k)ᵀ *ᵥ v = v := by
    rwa [ulamOp_ulamStepLp, ulamStepLp_inj] at hf_fix
  let q : Fin k → ℝ := (k : ℝ)⁻¹ • v
  have hqp : q = p := hp_uniq q ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hk_pos.le)
      ((ulamStepLp_nonneg_iff k).mp hf_nn i),
    by simp only [q, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv_sum],
    by rw [_root_.Matrix.mulVec_smul, hv_fix]⟩
  have hv_eq : v = (k : ℝ) • p := by
    ext i; have hi := congrFun hqp i
    simp only [q, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [← hi, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
  rw [hv_eq]
end UlamOperator
end MeasureTheory

namespace Matrix

open _root_.Matrix

/-- Non-irreducible `Fin 2` witness `[[1/2, 1/2], [0, 1]]` satisfying root-reachable uniqueness
at `r = 1` with unique stationary probability vector `(0, 1)`. -/
private theorem finTwoReducibleStochastic_unique :
    let M : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
      _root_.Matrix.of fun i j ↦ if i = 0 then (1 / 2 : ℝ) else if j = 1 then 1 else 0
    let target : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    IsRowStochastic M ∧ 0 < M 1 1 ∧ (∀ i : Fin 2, Reaches M i 1) ∧
      ∀ v : Fin 2 → ℝ,
        ((∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧ Mᵀ *ᵥ v = v) ↔ v = target := by
  intro M target
  have hM : IsRowStochastic M :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [M],
     fun i ↦ by fin_cases i <;> norm_num [M, Fin.sum_univ_two]⟩
  have hrr : 0 < M 1 1 := by norm_num [M]
  have hreach : ∀ i : Fin 2, Reaches M i 1 := fun i ↦ by
    fin_cases i; exacts [.single (by norm_num [M]), .refl]
  obtain ⟨v, _hv, hv_uniq⟩ :=
    existsUnique_probVec_mulVec_transpose_of_root_reachable hM ⟨1, hrr, hreach⟩
  have htarget : (∀ i, 0 ≤ target i) ∧ (∑ i, target i = 1) ∧ Mᵀ *ᵥ target = target :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [target], by norm_num [target, Fin.sum_univ_two],
     by ext i; fin_cases i <;> norm_num [M, target, mulVec, dotProduct, Fin.sum_univ_two]⟩
  refine ⟨hM, hrr, hreach, fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ htarget⟩⟩
  exact (hv_uniq w hw).trans (hv_uniq target htarget).symm

end Matrix

end PaperLib
