module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

import PaperLib.MeasureTheory.OptimalTransport.DyadicMultiscale
import PaperLib.Probability.Concentration.EmpiricalL1
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.OptimalTransport.Cost.Partition
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Empirical Wasserstein Concentration on Bounded Domains

This module proves finite-sample exponential concentration inequalities and high-probability
two-regime quantile radius bounds for the empirical `1`-Wasserstein distance
`TauCeti.wassersteinEDist 1 (MeasureTheory.uniformProbMeasure ...) μ` of probability measures
supported on closed balls `Metric.closedBall 0 R` of finite-dimensional real normed spaces `E` of
dimension `Module.finrank ℝ E ≥ 3` (Fournier and Guillin, 2015):

1. **Multiscale dyadic concentration on the Euclidean unit cube**: partitioning `[0, 1]^q` into
   `2 ^ (q * k)` nested dyadic cells of `L²` diameter `√q * 2 ^ (-k)`, applying
   `MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition` at `p = 1`, and summing
   `ProbabilityTheory.weissman_l1_tail_le` across dyadic scales for `q ≥ 3` yields sub-exponential
   `exp(-c * N * ε ^ q)` tail decay uniformly over `0 < ε ≤ 1`.
2. **Norm-equivalence pushforward and bounded-ball concentration**: pushing forward between
   `Metric.closedBall (0 : E) R` and `[0, 1]^q` via `ContinuousLinearEquiv.ofFinrankEq` and
   combining with the almost-sure diameter cutoff `W_1 ≤ 2 * R` yields explicit constants
   `MeasureTheory.fournierGuillinConstOne > 1` and
   `MeasureTheory.fournierGuillinConstTwo E R a > 0` depending only on `(E, R, a)` (independent of
   `μ`, `N`, and `ε`) governing both the piecewise `(ε ^ q, ε ^ a)` and `min (ε ^ q) (ε ^ a)`
   exponential tail bounds for all `ε > 0`.
3. **Two-regime high-probability quantile radius** (`MeasureTheory.fournierGuillinRadius`):
   inverting the piecewise exponential tail gives `1 - β` finite-sample coverage for both general
   independent identically distributed sequences and product measures `Measure.pi`, together with
   strict positivity and convergence to `0` as `N → ∞`.
4. **Non-vacuity and sharpness**: concrete joint instantiation on `EuclideanSpace ℝ (Fin 3)` for a
   non-Dirac two-point measure (`R = 1, a = 1, N = 10, β = 1 / 10`), heavy-tailed failure
   `W_1 = ⊤` when bounded support is dropped without moment assumptions, and threshold sharpness
   at `β = c₁`.

## Main declarations

- `MeasureTheory.fournierGuillinConstOne`, `MeasureTheory.fournierGuillinConstOne_def`,
  `MeasureTheory.one_lt_fournierGuillinConstOne`.
- `MeasureTheory.fournierGuillinConstTwo`, `MeasureTheory.fournierGuillinConstTwo_pos`.
- `MeasureTheory.fournierGuillinRadius`, `MeasureTheory.fournierGuillinRadius_def`,
  `MeasureTheory.fournierGuillinRadius_of_le`, `MeasureTheory.fournierGuillinRadius_of_gt`,
  `MeasureTheory.fournierGuillinRadius_pos`, `MeasureTheory.tendsto_fournierGuillinRadius_zero`,
  `MeasureTheory.fournierGuillinRadius_eq_zero_of_le`.
- `MeasureTheory.wassersteinEDist_emp_le_two_mul_of_mem_closedBall`,
  `MeasureTheory.wassersteinEDist_emp_piecewise_tail_le_of_closedBall`,
  `MeasureTheory.wassersteinEDist_emp_tail_le_of_support_subset_closedBall`,
  `MeasureTheory.wassersteinEDist_emp_pow_tail_le_of_support_subset_closedBall`,
  `MeasureTheory.exists_wassersteinEDist_emp_tail_of_support_subset_closedBall`.
- `MeasureTheory.measureReal_le_fournierGuillinRadius_ge_of_piecewise_tail`,
  `MeasureTheory.measureReal_wassersteinEDist_emp_le_fournierGuillinRadius_ge`,
  `MeasureTheory.measure_wassersteinEDist_emp_le_fournierGuillinRadius_ge`.
- `MeasureTheory.exists_euclidean_finThree_fournierGuillinRadius_witness`,
  `MeasureTheory.exists_probabilityMeasure_finThree_wassersteinEDist_emp_eq_top`.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Dyadic multiscale partition and `W_1` concentration on the unit cube -/

section UnitCubeInternal

private abbrev UnitCube (q : ℕ) : Type :=
  {x : EuclideanSpace ℝ (Fin q) // ∀ j : Fin q, x.ofLp j ∈ Set.Icc (0 : ℝ) 1}

private abbrev cubeIdx (q k : ℕ) : Type := Fin q → Fin (2 ^ k)

private def cell1D (k : ℕ) (m : Fin (2 ^ k)) : Set ℝ :=
  if m.val + 1 < 2 ^ k then
    Set.Ico ((m.val : ℝ) / (2 : ℝ) ^ k) (((m.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)
  else
    Set.Icc ((m.val : ℝ) / (2 : ℝ) ^ k) 1

private def cubeCell (q k : ℕ) (α : cubeIdx q k) : Set (UnitCube q) :=
  {x : UnitCube q | ∀ j : Fin q, x.1.ofLp j ∈ cell1D k (α j)}

private def cubeRadius (q k : ℕ) : ℝ := Real.sqrt (q : ℝ) * (1 / 2 : ℝ) ^ k

private def idx1D (k : ℕ) (t : ℝ) : Fin (2 ^ k) :=
  ⟨min (2 ^ k - 1) ⌊t * (2 : ℝ) ^ k⌋₊,
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos k) zero_lt_one)⟩

private def idxCube (q k : ℕ) (x : UnitCube q) : cubeIdx q k :=
  fun j ↦ idx1D k (x.1.ofLp j)

private lemma measurableSet_cell1D (k : ℕ) (m : Fin (2 ^ k)) : MeasurableSet (cell1D k m) := by
  dsimp only [cell1D]; split_ifs; exacts [measurableSet_Ico, measurableSet_Icc]

private lemma measurableSet_cubeCell (q k : ℕ) (α : cubeIdx q k) :
    MeasurableSet (cubeCell q k α) := by
  have heq : cubeCell q k α =
      ⋂ j : Fin q, (fun x : UnitCube q ↦ x.1.ofLp j) ⁻¹' cell1D k (α j) := by ext x; simp [cubeCell]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) j).comp continuous_subtype_val).measurable
      (measurableSet_cell1D k (α j))

private lemma cell1D_subset_Icc_step (k : ℕ) (m : Fin (2 ^ k)) :
    cell1D k m ⊆ Set.Icc ((m.val : ℝ) / (2 : ℝ) ^ k) (((m.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
  intro t ht; dsimp only [cell1D] at ht; split_ifs at ht with hlt
  · exact ⟨ht.1, ht.2.le⟩
  · have hm : m.val + 1 = 2 ^ k := by have := m.isLt; omega
    have hone : (((m.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) = 1 := by
      rw [hm, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    exact ⟨ht.1, by linarith [ht.2]⟩

private lemma mem_cell1D_iff_idx1D_eq {k : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (m : Fin (2 ^ k)) : t ∈ cell1D k m ↔ idx1D k t = m := by
  have hM_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hM_nat : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by simp
  rcases ht.2.eq_or_lt with rfl | ht1
  · have hfloor : ⌊(1 : ℝ) * (2 : ℝ) ^ k⌋₊ = 2 ^ k := by rw [one_mul, ← hM_nat, Nat.floor_natCast]
    have hidx : (idx1D k 1).val = 2 ^ k - 1 := by
      dsimp only [idx1D]; rw [hfloor]; exact min_eq_left (Nat.sub_le _ _)
    dsimp only [cell1D]; split_ifs with hlt
    · refine ⟨fun hmem ↦ ?_, fun heq ↦ ?_⟩
      · have hlt1 : (((m.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) < 1 := by
          rw [div_lt_one hM_pos, ← hM_nat]; exact_mod_cast hlt
        linarith [hmem.2]
      · subst heq; rw [hidx] at hlt; have := Nat.two_pow_pos k; omega
    · have hm : m.val = 2 ^ k - 1 := by have := m.isLt; omega
      refine ⟨fun _ ↦ Fin.ext (hidx.trans hm.symm), fun _ ↦ ⟨?_, le_rfl⟩⟩
      rw [div_le_one hM_pos, ← hM_nat]; exact_mod_cast m.isLt.le
  · have htM_lt : t * (2 : ℝ) ^ k < ((2 ^ k : ℕ) : ℝ) := by rw [hM_nat]; nlinarith
    have hfloor_lt : ⌊t * (2 : ℝ) ^ k⌋₊ < 2 ^ k :=
      (Nat.floor_lt (mul_nonneg ht.1 hM_pos.le)).2 htM_lt
    have hidx : (idx1D k t).val = ⌊t * (2 : ℝ) ^ k⌋₊ := by
      dsimp only [idx1D]; exact min_eq_right (by omega)
    have hmem_iff : t ∈ cell1D k m ↔
        (m.val : ℝ) ≤ t * (2 : ℝ) ^ k ∧ t * (2 : ℝ) ^ k < (m.val : ℝ) + 1 := by
      dsimp only [cell1D]; split_ifs with hlt
      · rw [Set.mem_Ico, div_le_iff₀ hM_pos, lt_div_iff₀ hM_pos, Nat.cast_add, Nat.cast_one]
      · have hm : m.val + 1 = 2 ^ k := by have := m.isLt; omega
        rw [Set.mem_Icc, div_le_iff₀ hM_pos]
        have hrhs : (m.val : ℝ) + 1 = (2 : ℝ) ^ k := by
          have : ((m.val + 1 : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) := by rw [hm]
          simpa [Nat.cast_add] using this
        rw [hrhs]
        exact ⟨fun h ↦ ⟨h.1, by nlinarith⟩, fun h ↦ ⟨h.1, ht1.le⟩⟩
    rw [hmem_iff, ← Nat.floor_eq_iff (mul_nonneg ht.1 hM_pos.le), Fin.ext_iff, hidx]

private lemma mem_cubeCell_iff_idxCube_eq {q k : ℕ} (x : UnitCube q) (α : cubeIdx q k) :
    x ∈ cubeCell q k α ↔ idxCube q k x = α := by
  simp only [cubeCell, Set.mem_ofPred_eq, idxCube, funext_iff]
  exact forall_congr' fun j ↦ mem_cell1D_iff_idx1D_eq (x.2 j) (α j)

private lemma measurable_idxCube (q k : ℕ) : Measurable (idxCube q k) := by
  intro s _
  have hpre : idxCube q k ⁻¹' s = ⋃ α ∈ s, cubeCell q k α := by
    ext x; simp [mem_cubeCell_iff_idxCube_eq, eq_comm]
  rw [hpre]
  exact s.toFinite.measurableSet_biUnion fun α _ ↦ measurableSet_cubeCell q k α

private lemma div2_lt_two_pow {k : ℕ} (m : Fin (2 ^ (k + 1))) : m.val / 2 < 2 ^ k := by
  have hm : m.val < 2 * 2 ^ k := by simpa [pow_succ'] using m.isLt
  omega

private lemma cell1D_succ_subset_div2 (k : ℕ) (m : Fin (2 ^ (k + 1))) :
    cell1D (k + 1) m ⊆ cell1D k ⟨m.val / 2, div2_lt_two_pow m⟩ := by
  intro t ht
  have hM_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hM1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  let m0 : ℕ := m.val
  let p : ℕ := m0 / 2
  have hp_le : 2 * p ≤ m0 := Nat.mul_div_le m0 2
  have hm_le : m0 + 1 ≤ 2 * (p + 1) := by omega
  have hpow1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' 2 k
  have hleft : (p : ℝ) / (2 : ℝ) ^ k ≤ (m0 : ℝ) / (2 : ℝ) ^ (k + 1) := by
    rw [div_le_div_iff₀ hM_pos hM1_pos, hpow1]
    have : (2 * p : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hp_le
    nlinarith
  have hright : (((m0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) ≤ (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
    rw [div_le_div_iff₀ hM1_pos hM_pos, hpow1]
    have : ((m0 + 1 : ℕ) : ℝ) ≤ 2 * ((p + 1 : ℕ) : ℝ) := by exact_mod_cast hm_le
    nlinarith
  dsimp only [cell1D] at ht ⊢
  split_ifs at ht with hlt1 <;> split_ifs with hlt0
  · exact ⟨hleft.trans ht.1, ht.2.trans_le hright⟩
  · have hp_eq : p + 1 = 2 ^ k := by have := div2_lt_two_pow m; omega
    have hr1 : (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) = 1 := by
      rw [hp_eq, Nat.cast_pow, Nat.cast_ofNat, div_self hM_pos.ne']
    exact ⟨hleft.trans ht.1, ((ht.2.trans_le hright).trans_eq hr1).le⟩
  · exfalso
    have hm_lt : m0 < 2 * 2 ^ k := by simpa [pow_succ'] using m.isLt
    have hm_ge : ¬ m0 + 1 < 2 * 2 ^ k := by dsimp [m0]; simpa [pow_succ'] using hlt1
    omega
  · exact ⟨hleft.trans ht.1, ht.2⟩

private lemma ediam_cubeCell_le (q k : ℕ) (α : cubeIdx q k) :
    Metric.ediam (cubeCell q k α) ≤ ENNReal.ofReal (cubeRadius q k) := by
  refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
  have hrad_nn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hcoord : ∀ j : Fin q, ‖(x.1 - y.1).ofLp j‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := fun j ↦ by
    have hx_j := cell1D_subset_Icc_step k (α j) (hx j)
    have hy_j := cell1D_subset_Icc_step k (α j) (hy j)
    have hwidth : (((α j).val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k -
        ((α j).val : ℝ) / (2 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
      rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_div_pow, one_div]
    have habs : |(x.1 - y.1).ofLp j| ≤ (1 / 2 : ℝ) ^ k := by
      have hsub_j : (x.1 - y.1).ofLp j = x.1.ofLp j - y.1.ofLp j := rfl
      rw [hsub_j, abs_le]; exact ⟨by linarith [hx_j.1, hy_j.2], by linarith [hx_j.2, hy_j.1]⟩
    rwa [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hrad_nn]
  rw [Subtype.dist_eq x y, dist_eq_norm, EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ j : Fin q, ‖(x.1 - y.1).ofLp j‖ ^ 2)
        ≤ Real.sqrt (∑ _j : Fin q, ((1 / 2 : ℝ) ^ k) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ hcoord j)
    _ = cubeRadius q k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cubeRadius]
          rw [Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_sq hrad_nn]

private lemma isMultiscalePartition_unitCube (q kStar : ℕ) :
    IsMultiscalePartition kStar (cubeIdx q) (cubeCell q) (cubeRadius q) where
  measurable_cell k _ α := measurableSet_cubeCell q k α
  pairwise_disjoint k _ α β hne := Set.disjoint_left.2 fun x hxα hxβ ↦
    hne (((mem_cubeCell_iff_idxCube_eq x α).1 hxα).symm.trans
      ((mem_cubeCell_iff_idxCube_eq x β).1 hxβ))
  iUnion_eq_univ k _ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨idxCube q k x, (mem_cubeCell_iff_idxCube_eq x _).2 rfl⟩
  level_zero_unique := ⟨{
    default := fun _ ↦ ⟨0, Nat.one_pos⟩
    uniq := fun f ↦ funext fun j ↦ Fin.ext (Nat.lt_one_iff.1 (f j).isLt) }⟩
  r_nonneg k _ := by dsimp [cubeRadius]; positivity
  diam_le k _ α := ediam_cubeCell_le q k α
  nested k _ α β := by
    let parent : cubeIdx q k := fun j ↦ ⟨(α j).val / 2, div2_lt_two_pow (α j)⟩
    have hsub : cubeCell q (k + 1) α ⊆ cubeCell q k parent := fun x hx j ↦
      cell1D_succ_subset_div2 k (α j) (hx j)
    by_cases hβ : parent = β
    · exact Or.inl (hβ ▸ hsub)
    · refine Or.inr (Disjoint.mono_left hsub (Set.disjoint_left.2 fun x hxp hxβ ↦ hβ ?_))
      exact ((mem_cubeCell_iff_idxCube_eq x parent).1 hxp).symm.trans
        ((mem_cubeCell_iff_idxCube_eq x β).1 hxβ)

private lemma uniformProbMeasure_cubeCell_toReal {N q k : ℕ} {Ω : Type*}
    (Y : Fin N → Ω → UnitCube q) (ω : Ω) (α : cubeIdx q k) :
    ((uniformProbMeasure fun i ↦ Y i ω) (cubeCell q k α)).toReal =
      empiricalFreq (fun i ω' ↦ idxCube q k (Y i ω')) ω α := by
  rw [uniformProbMeasure_def, finiteProbMeasure_apply _ _ (measurableSet_cubeCell q k α),
    empiricalFreq_def, Fintype.card_fin]
  have hnn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by by_cases h : Y i ω ∈ cubeCell q k α <;> simp [h])]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, ← Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hmem : Y i ω ∈ cubeCell q k α
  · simp [hmem, (mem_cubeCell_iff_idxCube_eq _ _).1 hmem]
  · have hidx : idxCube q k (Y i ω) ≠ α := fun h ↦ hmem ((mem_cubeCell_iff_idxCube_eq _ _).2 h)
    simp [hmem, hidx]

private lemma wassersteinDist_unitCube_le_sum_empiricalL1Dist {N q kStar : ℕ} (hN : 0 < N)
    {Ω : Type*} (Y : Fin N → Ω → UnitCube q) (μ₀ : Measure (UnitCube q))
    [IsProbabilityMeasure μ₀] (ω : Ω) :
    (TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ Y i ω) μ₀).toReal ≤
      cubeRadius q kStar +
        ∑ k ∈ Finset.Icc 1 kStar, cubeRadius q k *
          empiricalL1Dist (fun i ω' ↦ idxCube q k (Y i ω'))
            (fun α ↦ (μ₀ (cubeCell q k α)).toReal) ω := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hemp_prob : IsProbabilityMeasure (uniformProbMeasure fun i ↦ Y i ω) :=
    isProbabilityMeasure_uniformProbMeasure (fun i ↦ Y i ω)
  have hmass : (uniformProbMeasure fun i ↦ Y i ω) Set.univ = μ₀ Set.univ := by simp
  have hd : Measurable fun z : UnitCube q × UnitCube q ↦ edist z.1 z.2 :=
    continuous_edist.measurable
  have hbound := wassersteinDist_rpow_le_of_isMultiscalePartition hd zero_lt_one hmass
    (isMultiscalePartition_unitCube q kStar)
  simp only [ENNReal.ofReal_one, Real.rpow_one, measure_univ, ENNReal.toReal_one, mul_one] at hbound
  refine hbound.trans_eq ?_
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
  have hrad : (2 : ℝ)⁻¹ * cubeRadius q (k - 1) = cubeRadius q k := by
    dsimp only [cubeRadius]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one, pow_succ]; ring
  rw [← mul_assoc, hrad, empiricalL1Dist_def]
  congr 1; exact Finset.sum_congr rfl fun α _ ↦ by rw [uniformProbMeasure_cubeCell_toReal]

private lemma sum_three_quarters_pow_sub_le_four (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (3 / 4 : ℝ) ^ (n - k) ≤ 4 := by
  suffices h : ∑ k ∈ Finset.Icc 1 n, (3 / 4 : ℝ) ^ (n - k) = 4 * (1 - (3 / 4 : ℝ) ^ n) by
    linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n by positivity]
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), Nat.sub_self, pow_zero]
      have hsub : ∑ k ∈ Finset.Icc 1 m, (3 / 4 : ℝ) ^ (m + 1 - k) =
          (3 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 m, (3 / 4 : ℝ) ^ (m - k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
        rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ']
      rw [hsub, ih, pow_succ]; ring

private lemma sum_pow_Icc_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, r ^ k ≤ 2 * r := by
  suffices h : ∑ k ∈ Finset.Icc 1 n, r ^ k ≤ 2 * r - 2 * r ^ (n + 1) by
    linarith [show 0 ≤ 2 * r ^ (n + 1) by positivity]
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
      have hstep : 2 * r ^ (m + 2) ≤ r ^ (m + 1) := by
        calc
          2 * r ^ (m + 2) = (2 * r) * r ^ (m + 1) := by rw [pow_succ']; ring
          _ ≤ 1 * r ^ (m + 1) := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr0 _)
          _ = r ^ (m + 1) := one_mul _
      linarith

private lemma measureReal_biUnion_finset_le' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (A : ι → Set Ω) :
    P.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.real (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      linarith [measureReal_union_le (μ := P) (A a) (⋃ i ∈ t, A i)]

private def cubeRateConst (q : ℕ) : ℝ :=
  1 / (256 * (q : ℝ) * (4 * Real.sqrt (q : ℝ)) ^ (q - 2))

private lemma cubeRateConst_pos {q : ℕ} (hq : 3 ≤ q) : 0 < cubeRateConst q := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hq_pos
  dsimp [cubeRateConst]; positivity

private lemma unitCube_scale_choice {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ kStar : ℕ, 1 ≤ kStar ∧
      cubeRadius q kStar ≤ ε / 2 ∧
      (2 : ℝ) ^ kStar ≤ 4 * Real.sqrt (q : ℝ) / ε := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hsqrt1 : 1 ≤ Real.sqrt (q : ℝ) := by simpa using Real.sqrt_le_sqrt hq1
  let M : ℝ := 2 * Real.sqrt (q : ℝ) / ε
  have hM2 : 2 ≤ M := by dsimp [M]; rw [le_div_iff₀ hε0]; nlinarith
  let m : ℕ := ⌊M⌋₊
  have hm_pos : 0 < m := Nat.floor_pos.2 (by linarith)
  let kStar : ℕ := Nat.log 2 m + 1
  refine ⟨kStar, Nat.succ_pos _, ?_, ?_⟩
  · have hm_lt : m < 2 ^ kStar := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    have hM_lt : M ≤ (2 : ℝ) ^ kStar := by
      calc
        M ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one M).le
        _ = ((m + 1 : ℕ) : ℝ) := by simp
        _ ≤ ((2 ^ kStar : ℕ) : ℝ) := by exact_mod_cast hm_lt
        _ = (2 : ℝ) ^ kStar := by simp
    dsimp [cubeRadius, M] at hM_lt ⊢
    rw [one_div_pow]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ kStar := by positivity
    rw [div_le_iff₀ hε0] at hM_lt
    calc
      Real.sqrt (q : ℝ) * (1 / (2 : ℝ) ^ kStar)
          = (2 * Real.sqrt (q : ℝ)) / (2 * (2 : ℝ) ^ kStar) := by field_simp
      _ ≤ ((2 : ℝ) ^ kStar * ε) / (2 * (2 : ℝ) ^ kStar) :=
            div_le_div_of_nonneg_right hM_lt (by positivity)
      _ = ε / 2 := by field_simp
  · have hlog_le : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
    have hm_le : (m : ℝ) ≤ M := Nat.floor_le (by positivity)
    have hk_le : (2 : ℝ) ^ kStar ≤ 2 * (m : ℝ) := by
      have hnat : 2 ^ kStar ≤ 2 * m := by dsimp [kStar]; rw [pow_succ']; omega
      exact_mod_cast hnat
    have h2M : 2 * M = 4 * Real.sqrt (q : ℝ) / ε := by dsimp [M]; ring
    linarith

private lemma unitCube_threshold_sq_bound {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε0 : 0 < ε)
    {kStar k : ℕ} (hk_le : k ≤ kStar)
    (hkStar_ub : (2 : ℝ) ^ kStar ≤ 4 * Real.sqrt (q : ℝ) / ε) (N : ℕ) :
    let t : ℝ := (1 / (8 * Real.sqrt (q : ℝ))) * ε * (2 : ℝ) ^ k * (3 / 4 : ℝ) ^ (kStar - k)
    2 * cubeRateConst q * (N : ℝ) * ε ^ q * (2 : ℝ) ^ (q * k) ≤ (N : ℝ) * t ^ 2 / 2 := by
  intro t
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hq_pos
  have hsq_q : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  have hε_mul : ε * (2 : ℝ) ^ kStar ≤ 4 * Real.sqrt (q : ℝ) := by
    linarith [(le_div_iff₀ hε0).1 hkStar_ub]
  have hpow_q2 : ε ^ (q - 2) * ((2 : ℝ) ^ kStar) ^ (q - 2) ≤
      (4 * Real.sqrt (q : ℝ)) ^ (q - 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hε_mul (q - 2)
  have hε_q : ε ^ 2 * ε ^ (q - 2) = ε ^ q := by rw [← pow_add, show 2 + (q - 2) = q by omega]
  have hε2_lb : ε ^ q * ((2 : ℝ) ^ kStar) ^ (q - 2) / (4 * Real.sqrt (q : ℝ)) ^ (q - 2) ≤
      ε ^ 2 := by rw [div_le_iff₀ (by positivity), ← hε_q]; nlinarith [sq_nonneg ε]
  let d : ℕ := kStar - k
  have hkStar_eq : kStar = k + d := by omega
  have hbase_ge_one : 1 ≤ ((2 : ℝ) ^ (q - 2) * (9 / 16 : ℝ)) ^ d := by
    refine one_le_pow₀ ?_
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (q - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have hpow_comb : (2 : ℝ) ^ (q * k) ≤
      ((2 : ℝ) ^ kStar) ^ (q - 2) * ((2 : ℝ) ^ k) ^ 2 * ((3 / 4 : ℝ) ^ d) ^ 2 := by
    have h916 : ((3 / 4 : ℝ) ^ d) ^ 2 = (9 / 16 : ℝ) ^ d := by
      rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
    have hexp_nat : k * (q - 2) + k * 2 = q * k := by zify [show 2 ≤ q by omega]; ring
    have hrew : ((2 : ℝ) ^ (k + d)) ^ (q - 2) * ((2 : ℝ) ^ k) ^ 2 * ((3 / 4 : ℝ) ^ d) ^ 2 =
        (2 : ℝ) ^ (q * k) * ((2 : ℝ) ^ (q - 2) * (9 / 16 : ℝ)) ^ d := by
      rw [h916, pow_add (2 : ℝ) k d, mul_pow, mul_pow ((2 : ℝ) ^ (q - 2)) (9 / 16 : ℝ) d,
        ← pow_mul (2 : ℝ) k (q - 2), ← pow_mul (2 : ℝ) d (q - 2),
        ← pow_mul (2 : ℝ) k 2, ← pow_mul (2 : ℝ) (q - 2) d, mul_comm d (q - 2)]
      calc
        (2 : ℝ) ^ (k * (q - 2)) * (2 : ℝ) ^ ((q - 2) * d) * (2 : ℝ) ^ (k * 2) * (9 / 16 : ℝ) ^ d
            = ((2 : ℝ) ^ (k * (q - 2)) * (2 : ℝ) ^ (k * 2)) *
                ((2 : ℝ) ^ ((q - 2) * d) * (9 / 16 : ℝ) ^ d) := by ring
        _ = (2 : ℝ) ^ (q * k) * ((2 : ℝ) ^ ((q - 2) * d) * (9 / 16 : ℝ) ^ d) := by
              rw [← pow_add, hexp_nat]
    rw [hkStar_eq, hrew]
    exact le_mul_of_one_le_right (by positivity) hbase_ge_one
  have ht_sq : t ^ 2 = (1 / (64 * (q : ℝ))) * ε ^ 2 * ((2 : ℝ) ^ k) ^ 2 *
      ((3 / 4 : ℝ) ^ d) ^ 2 := by
    dsimp only [t, d]
    calc
      (1 / (8 * Real.sqrt (q : ℝ)) * ε * (2 : ℝ) ^ k * (3 / 4 : ℝ) ^ (kStar - k)) ^ 2
          = (1 / (64 * Real.sqrt (q : ℝ) ^ 2)) * ε ^ 2 * ((2 : ℝ) ^ k) ^ 2 *
              ((3 / 4 : ℝ) ^ (kStar - k)) ^ 2 := by ring
      _ = (1 / (64 * (q : ℝ))) * ε ^ 2 * ((2 : ℝ) ^ k) ^ 2 *
            ((3 / 4 : ℝ) ^ (kStar - k)) ^ 2 := by rw [hsq_q]
  rw [ht_sq]; dsimp only [cubeRateConst]
  have h1 : ε ^ q * (2 : ℝ) ^ (q * k) / (4 * Real.sqrt (q : ℝ)) ^ (q - 2) ≤
      ε ^ 2 * ((2 : ℝ) ^ k) ^ 2 * ((3 / 4 : ℝ) ^ d) ^ 2 := by
    calc
      ε ^ q * (2 : ℝ) ^ (q * k) / (4 * Real.sqrt (q : ℝ)) ^ (q - 2)
          ≤ ε ^ q * (((2 : ℝ) ^ kStar) ^ (q - 2) * ((2 : ℝ) ^ k) ^ 2 * ((3 / 4 : ℝ) ^ d) ^ 2) /
              (4 * Real.sqrt (q : ℝ)) ^ (q - 2) := by gcongr
      _ = (ε ^ q * ((2 : ℝ) ^ kStar) ^ (q - 2) / (4 * Real.sqrt (q : ℝ)) ^ (q - 2)) *
            (((2 : ℝ) ^ k) ^ 2 * ((3 / 4 : ℝ) ^ d) ^ 2) := by ring
      _ ≤ ε ^ 2 * (((2 : ℝ) ^ k) ^ 2 * ((3 / 4 : ℝ) ^ d) ^ 2) :=
            mul_le_mul_of_nonneg_right hε2_lb (by positivity)
      _ = ε ^ 2 * ((2 : ℝ) ^ k) ^ 2 * ((3 / 4 : ℝ) ^ d) ^ 2 := by ring
  have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (N : ℝ) / (128 * (q : ℝ)) by positivity)
  linarith [show (N : ℝ) / (128 * (q : ℝ)) *
      (ε ^ q * (2 : ℝ) ^ (q * k) / (4 * Real.sqrt (q : ℝ)) ^ (q - 2)) =
      2 * (1 / (256 * (q : ℝ) * (4 * Real.sqrt (q : ℝ)) ^ (q - 2))) *
        (N : ℝ) * ε ^ q * (2 : ℝ) ^ (q * k) by ring,
    show (N : ℝ) / (128 * (q : ℝ)) * (ε ^ 2 * ((2 : ℝ) ^ k) ^ 2 * ((3 / 4 : ℝ) ^ d) ^ 2) =
      (N : ℝ) * (1 / (64 * (q : ℝ)) * ε ^ 2 * ((2 : ℝ) ^ k) ^ 2 *
        ((3 / 4 : ℝ) ^ d) ^ 2) / 2 by ring]

private lemma wassersteinEDist_unitCube_tail_le {N q : ℕ} (hN : 0 < N) (hq : 3 ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Fin N → Ω → UnitCube q} (hY : ∀ i, AEMeasurable (Y i) P)
    (h_indep : iIndepFun Y P) {μ₀ : Measure (UnitCube q)} [IsProbabilityMeasure μ₀]
    (hlaw : ∀ i, Measure.map (Y i) P = μ₀) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    P.real {ω | ENNReal.ofReal ε ≤
        TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ Y i ω) μ₀} ≤
      4 * Real.exp (-cubeRateConst q * (N : ℝ) * ε ^ q) := by
  by_cases hsmall : cubeRateConst q * (N : ℝ) * ε ^ q < Real.log 2
  · have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-cubeRateConst q * (N : ℝ) * ε ^ q) := by
      calc
        (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log zero_lt_two]; ring
        _ ≤ Real.exp (-cubeRateConst q * (N : ℝ) * ε ^ q) := Real.exp_le_exp.2 (by linarith)
    have hprob_le_one : P.real {ω | ENNReal.ofReal ε ≤
        TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ Y i ω) μ₀} ≤ 1 :=
      measureReal_le_one
    linarith
  · push Not at hsmall
    obtain ⟨kStar, hkStar1, hrad_le, hkStar_ub⟩ := unitCube_scale_choice hq hε0 hε1
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hq_pos
    let t : ℕ → ℝ := fun k ↦
      (1 / (8 * Real.sqrt (q : ℝ))) * ε * (2 : ℝ) ^ k * (3 / 4 : ℝ) ^ (kStar - k)
    let Z : ∀ k, Fin N → Ω → cubeIdx q k := fun k i ω ↦ idxCube q k (Y i ω)
    let p₀ : ∀ k, cubeIdx q k → ℝ := fun k α ↦ (μ₀ (cubeCell q k α)).toReal
    have hne_fin : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hd : Measurable fun z : UnitCube q × UnitCube q ↦ edist z.1 z.2 :=
      continuous_edist.measurable
    have hevent_sub :
        {ω | ENNReal.ofReal ε ≤
          TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ Y i ω) μ₀} ⊆
          ⋃ k ∈ Finset.Icc 1 kStar, {ω | t k ≤ empiricalL1Dist (Z k) (p₀ k) ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      have hemp_prob : IsProbabilityMeasure (uniformProbMeasure fun i ↦ Y i ω) :=
        isProbabilityMeasure_uniformProbMeasure (fun i ↦ Y i ω)
      have hfin : TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ Y i ω) μ₀ ≠ ⊤ :=
        wassersteinEDist_ne_top_of_isMultiscalePartition hd one_ne_zero ENNReal.one_ne_top
          (by simp) (isMultiscalePartition_unitCube q kStar)
      have hε_le : ε ≤ (TauCeti.wassersteinEDist 1
          (uniformProbMeasure fun i ↦ Y i ω) μ₀).toReal := by
        simpa [ENNReal.toReal_ofReal hε0.le] using ENNReal.toReal_mono hfin hω
      have hw_le := wassersteinDist_unitCube_le_sum_empiricalL1Dist (kStar := kStar) hN Y μ₀ ω
      by_contra hnot
      simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      have hsum_lt : ∑ k ∈ Finset.Icc 1 kStar, cubeRadius q k *
          empiricalL1Dist (Z k) (p₀ k) ω <
          ∑ k ∈ Finset.Icc 1 kStar, cubeRadius q k * t k :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.2 hkStar1) fun k hk ↦
          mul_lt_mul_of_pos_left (hnot k (Finset.mem_Icc.1 hk))
            (by dsimp [cubeRadius]; positivity)
      have hsum_t_le : ∑ k ∈ Finset.Icc 1 kStar, cubeRadius q k * t k ≤ ε / 2 := by
        have hterm : ∀ k ∈ Finset.Icc 1 kStar,
            cubeRadius q k * t k = (ε / 8) * (3 / 4 : ℝ) ^ (kStar - k) := fun k _ ↦ by
          dsimp only [cubeRadius, t]
          have h2 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
          calc
            Real.sqrt (q : ℝ) * (1 / 2 : ℝ) ^ k *
                (1 / (8 * Real.sqrt (q : ℝ)) * ε * (2 : ℝ) ^ k * (3 / 4 : ℝ) ^ (kStar - k))
                = (Real.sqrt (q : ℝ) / (8 * Real.sqrt (q : ℝ))) *
                    ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) * ε * (3 / 4 : ℝ) ^ (kStar - k) := by ring
            _ = (ε / 8) * (3 / 4 : ℝ) ^ (kStar - k) := by rw [h2]; field_simp [hsqrt_pos.ne']
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        nlinarith [sum_three_quarters_pow_sub_le_four kStar]
      linarith
    let u : ℝ := cubeRateConst q * (N : ℝ) * ε ^ q
    have hr_le_half : Real.exp (-u) ≤ 1 / 2 := by
      calc
        Real.exp (-u) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log zero_lt_two]; ring
    have hlevel_tail : ∀ k ∈ Finset.Icc 1 kStar,
        P.real {ω | t k ≤ empiricalL1Dist (Z k) (p₀ k) ω} ≤ (Real.exp (-u)) ^ k := by
      intro k hk
      obtain ⟨_, hk_le⟩ := Finset.mem_Icc.1 hk
      have hZk_meas : ∀ i, AEMeasurable (Z k i) P := fun i ↦
        (measurable_idxCube q k).comp_aemeasurable (hY i)
      have hZk_indep : iIndepFun (Z k) P :=
        h_indep.comp (fun _ ↦ idxCube q k) (fun _ ↦ measurable_idxCube q k)
      have hZk_law : ∀ i α, P.real {ω | Z k i ω = α} = p₀ k α := fun i α ↦ by
        have hset : {ω | Z k i ω = α} = Y i ⁻¹' cubeCell q k α := by
          ext ω; simp [Z, mem_cubeCell_iff_idxCube_eq]
        rw [hset, Measure.real, ← Measure.map_apply_of_aemeasurable (hY i)
          (measurableSet_cubeCell q k α), hlaw i]
      have hw := weissman_l1_tail_le (ε := t k) hN hZk_meas hZk_indep hZk_law
        (by dsimp only [t]; positivity)
      have hcard : (Fintype.card (cubeIdx q k) : ℝ) = (2 : ℝ) ^ (q * k) := by
        have hc : Fintype.card (Fin q → Fin (2 ^ k)) = 2 ^ (q * k) := by
          simp [← pow_mul, mul_comm k q]
        exact_mod_cast hc
      have hsq_bd := unitCube_threshold_sq_bound hq hε0 hk_le hkStar_ub N
      have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ (q * k) := by
        have hnat : k ≤ 2 ^ (q * k) :=
          Nat.lt_two_pow_self.le.trans
            (Nat.pow_le_pow_right zero_lt_two (Nat.le_mul_of_pos_left k (by omega)))
        exact_mod_cast hnat
      rw [← Real.exp_nat_mul, mul_comm (k : ℝ) (-u)]
      refine hw.trans (Real.exp_le_exp.2 ?_)
      rw [hcard]
      have hexp1 : -(N : ℝ) * (t k) ^ 2 / 2 + (2 : ℝ) ^ (q * k) * Real.log 2 ≤
          -(2 * u - Real.log 2) * (2 : ℝ) ^ (q * k) := by dsimp only [u]; linarith
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.log_pos one_lt_two) hsmall
      calc
        -(N : ℝ) * (t k) ^ 2 / 2 + (2 : ℝ) ^ (q * k) * Real.log 2
            ≤ -(2 * u - Real.log 2) * (2 : ℝ) ^ (q * k) := hexp1
        _ ≤ -u * (2 : ℝ) ^ (q * k) := by
              nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (q * k) by positivity]
        _ ≤ -u * (k : ℝ) := by nlinarith
    have huneg : -u = -cubeRateConst q * (N : ℝ) * ε ^ q := by dsimp [u]; ring
    calc
      P.real {ω | ENNReal.ofReal ε ≤
          TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ Y i ω) μ₀}
          ≤ P.real (⋃ k ∈ Finset.Icc 1 kStar,
              {ω | t k ≤ empiricalL1Dist (Z k) (p₀ k) ω}) :=
            measureReal_mono hevent_sub (measure_ne_top P _)
      _ ≤ ∑ k ∈ Finset.Icc 1 kStar, P.real {ω | t k ≤ empiricalL1Dist (Z k) (p₀ k) ω} :=
            measureReal_biUnion_finset_le' (Finset.Icc 1 kStar) _
      _ ≤ ∑ k ∈ Finset.Icc 1 kStar, (Real.exp (-u)) ^ k := Finset.sum_le_sum hlevel_tail
      _ ≤ 2 * Real.exp (-u) := sum_pow_Icc_le_two_mul (Real.exp_pos _).le hr_le_half kStar
      _ ≤ 4 * Real.exp (-cubeRateConst q * (N : ℝ) * ε ^ q) := by
            rw [← huneg]; linarith [Real.exp_pos (-u)]

end UnitCubeInternal

/-! ### 2. Norm-equivalence pushforward and bounded-ball exponential tail bounds -/

section BoundedBallTail

/-- Universal prefactor `4 > 1` in the Fournier–Guillin empirical `1`-Wasserstein concentration
inequality on bounded subsets of finite-dimensional normed spaces. -/
def fournierGuillinConstOne : ℝ := 4

/-- Definitional equation for `MeasureTheory.fournierGuillinConstOne`. -/
theorem fournierGuillinConstOne_def : fournierGuillinConstOne = 4 := by
  rw [fournierGuillinConstOne]

/-- `MeasureTheory.fournierGuillinConstOne` is strictly greater than `1`. -/
@[simp]
theorem one_lt_fournierGuillinConstOne : 1 < fournierGuillinConstOne := by
  norm_num [fournierGuillinConstOne]

private def ballRescaleFactor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (R : ℝ) : ℝ :=
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let B : ℝ := max 1 (‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖ * R)
  max (2 * B * ‖(e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖) (2 * R + 1)

private lemma one_le_ballRescaleFactor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R : ℝ} (hR : 0 ≤ R) : 1 ≤ ballRescaleFactor E R := by
  dsimp only [ballRescaleFactor]; exact (by linarith : (1 : ℝ) ≤ 2 * R + 1).trans (le_max_right _ _)

/-- Exponential rate constant `c₂ > 0` depending only on `(E, R, a)` (independent of `μ`, `N`,
and `ε`) in the Fournier–Guillin empirical `1`-Wasserstein tail bound on
`Metric.closedBall (0 : E) R`. -/
def fournierGuillinConstTwo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (R a : ℝ) : ℝ :=
  cubeRateConst (Module.finrank ℝ E) /
    (ballRescaleFactor E R ^ Module.finrank ℝ E * (2 * R + 1) ^ a)

/-- Strict positivity of `MeasureTheory.fournierGuillinConstTwo E R a` for `Module.finrank ℝ E ≥ 3`
and `R ≥ 0`. -/
theorem fournierGuillinConstTwo_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hq : 3 ≤ Module.finrank ℝ E) {R a : ℝ} (hR : 0 ≤ R) :
    0 < fournierGuillinConstTwo E R a := by
  rw [fournierGuillinConstTwo]
  have hM : 0 < ballRescaleFactor E R := zero_lt_one.trans_le (one_le_ballRescaleFactor E hR)
  exact div_pos (cubeRateConst_pos hq)
    (mul_pos (pow_pos hM _) (Real.rpow_pos_of_pos (by linarith) a))

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

private lemma clamp01_eq_self {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  dsimp [clamp01]; rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- **Deterministic closed-ball `1`-Wasserstein bound.** If `μ` is a probability measure supported
on `Metric.closedBall (0 : E) R` (`R ≥ 0`) and every sample point `x i` (`i : ι`, `[Nonempty ι]`)
lies in `Metric.closedBall (0 : E) R`, then `W_1(uniformProbMeasure x, μ) ≤ ENNReal.ofReal (2 * R)`.
-/
theorem wassersteinEDist_emp_le_two_mul_of_mem_closedBall {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [BorelSpace E] {R : ℝ} {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.closedBall (0 : E) R)ᶜ = 0) {x : ι → E}
    (hx : ∀ i, x i ∈ Metric.closedBall (0 : E) R) :
    TauCeti.wassersteinEDist 1 (uniformProbMeasure x) μ ≤ ENNReal.ofReal (2 * R) := by
  have hd : Measurable fun z : E × E ↦ edist z.1 z.2 := continuous_edist.measurable
  have hemp_prob : IsProbabilityMeasure (uniformProbMeasure x) :=
    isProbabilityMeasure_uniformProbMeasure x
  have hclosed : MeasurableSet (Metric.closedBall (0 : E) R) :=
    Metric.isClosed_closedBall.measurableSet
  have hemp_supp : (uniformProbMeasure x) (Metric.closedBall (0 : E) R)ᶜ = 0 := by
    rw [uniformProbMeasure_def, finiteProbMeasure_apply _ _ hclosed.compl]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : x i ∉ (Metric.closedBall (0 : E) R)ᶜ := fun h ↦ h (hx i)
    rw [Set.indicator_of_notMem hnot, mul_zero]
  have hcost : ∀ u ∈ Metric.closedBall (0 : E) R, ∀ v ∈ Metric.closedBall (0 : E) R,
      edist u v ^ (1 : ℝ≥0∞).toReal ≤ ENNReal.ofReal (2 * R) := fun u hu v hv ↦ by
    rw [ENNReal.toReal_one, ENNReal.rpow_one, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := dist_triangle u 0 v
    rw [dist_comm 0 v] at h1
    linarith [Metric.mem_closedBall.1 hu, Metric.mem_closedBall.1 hv]
  have hw := TauCeti.wassersteinEDist_rpow_eq_transportCost hd one_ne_zero ENNReal.one_ne_top
    (uniformProbMeasure x) μ
  rw [ENNReal.toReal_one, ENNReal.rpow_one] at hw; rw [hw]
  refine (TauCeti.transportCost_le_mul_of_ae_mem hclosed hclosed hcost
    (ae_iff.2 hemp_supp) (ae_iff.2 hμ) (by simp)).trans_eq (by simp)

private lemma measureReal_eq_inter_of_compl_null {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (A G : Set Ω) (hG : P Gᶜ = 0) :
    P.real A = P.real (A ∩ G) := by
  have hle1 : P (A ∩ G) ≤ P A := measure_mono Set.inter_subset_left
  have hle2 : P A ≤ P (A ∩ G) := by
    calc
      P A ≤ P ((A ∩ G) ∪ Gᶜ) :=
        measure_mono fun ω hω ↦ by by_cases h : ω ∈ G; exacts [Or.inl ⟨hω, h⟩, Or.inr h]
      _ ≤ P (A ∩ G) + P Gᶜ := measure_union_le _ _
      _ = P (A ∩ G) := by rw [hG, add_zero]
  simp [Measure.real, le_antisymm hle2 hle1]

private lemma measureReal_tail_eq_zero_of_two_mul_lt {E : Type*}
    [SeminormedAddCommGroup E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [BorelSpace E] {R : ℝ} {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.closedBall (0 : E) R)ᶜ = 0) {N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin N → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) P) (hlaw : ∀ i, Measure.map (X i) P = μ)
    {ε : ℝ} (hε : 0 < ε) (h2R : 2 * R < ε) :
    P.real {ω | ENNReal.ofReal ε ≤
      TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ X i ω) μ} = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let G : Set Ω := {ω | ∀ i : Fin N, X i ω ∈ Metric.closedBall (0 : E) R}
  have hG_null : P Gᶜ = 0 := by
    have hcompl : Gᶜ = ⋃ i : Fin N, X i ⁻¹' (Metric.closedBall (0 : E) R)ᶜ := by ext ω; simp [G]
    rw [hcompl, measure_iUnion_null_iff]; intro i
    rw [← Measure.map_apply_of_aemeasurable (hX i)
      Metric.isClosed_closedBall.measurableSet.compl, hlaw i, hμ]
  have hinter_empty : {ω | ENNReal.ofReal ε ≤
      TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ X i ω) μ} ∩ G = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hω hωG
    exact not_lt_of_ge (hω.trans (wassersteinEDist_emp_le_two_mul_of_mem_closedBall hμ hωG))
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 h2R)
  rw [measureReal_eq_inter_of_compl_null _ G hG_null, hinter_empty, measureReal_empty]

private lemma closedBall_pure_pow_tail_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hq : 3 ≤ Module.finrank ℝ E) {R : ℝ} (hR : 0 ≤ R)
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ (Metric.closedBall (0 : E) R)ᶜ = 0)
    {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin N → Ω → E} (hX : ∀ i, AEMeasurable (X i) P) (h_indep : iIndepFun X P)
    (hlaw : ∀ i, Measure.map (X i) P = μ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ENNReal.ofReal ε ≤
        TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ X i ω) μ} ≤
      fournierGuillinConstOne *
        Real.exp (-(cubeRateConst (Module.finrank ℝ E) /
          ballRescaleFactor E R ^ Module.finrank ℝ E) * (N : ℝ) * ε ^ Module.finrank ℝ E) := by
  by_cases hε_gt : 2 * R < ε
  · rw [measureReal_tail_eq_zero_of_two_mul_lt hμ hN hX hlaw hε hε_gt, fournierGuillinConstOne_def]
    positivity
  · push Not at hε_gt
    let q : ℕ := Module.finrank ℝ E
    let M : ℝ := ballRescaleFactor E R
    have hM_pos : 0 < M := zero_lt_one.trans_le (one_le_ballRescaleFactor E hR)
    have hεM_le : ε ≤ M := (by linarith : ε ≤ 2 * R + 1).trans (le_max_right _ _)
    have hne_fin : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let G : Set Ω := {ω | ∀ i : Fin N, X i ω ∈ Metric.closedBall (0 : E) R}
    have hG_null : P Gᶜ = 0 := by
      have hcompl : Gᶜ = ⋃ i : Fin N, X i ⁻¹' (Metric.closedBall (0 : E) R)ᶜ := by ext ω; simp [G]
      rw [hcompl, measure_iUnion_null_iff]; intro i
      rw [← Measure.map_apply_of_aemeasurable (hX i)
        Metric.isClosed_closedBall.measurableSet.compl, hlaw i, hμ]
    let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin q) :=
      ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
    let B : ℝ := max 1 (‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin q))‖ * R)
    have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left 1 _)
    let center : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun _ : Fin q ↦ (1 / 2 : ℝ))
    let Φ : E → UnitCube q := fun x ↦
      ⟨WithLp.toLp 2 (fun j : Fin q ↦ clamp01 ((2 * B)⁻¹ * (e x).ofLp j + 1 / 2)),
        fun j ↦ clamp01_mem_Icc _⟩
    let Ψ : UnitCube q → E := fun u ↦ e.symm ((2 * B) • (u.1 - center))
    have hΦ_cont : Continuous Φ := by
      refine Continuous.subtype_mk (PiLp.continuous_toLp 2 _ |>.comp (continuous_pi fun j ↦ ?_)) _
      exact continuous_clamp01.comp
        ((continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp e.continuous)).add
          continuous_const)
    have hΨ_cont : Continuous Ψ := by
      change Continuous (fun u : UnitCube q ↦ e.symm ((2 * B) • (u.1 - center)))
      fun_prop
    have hΨΦ_ball : ∀ x ∈ Metric.closedBall (0 : E) R, Ψ (Φ x) = x := by
      intro x hx
      have hx_norm : ‖x‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.1 hx
      have hex_norm : ‖e x‖ ≤ B :=
        ((e : E →L[ℝ] EuclideanSpace ℝ (Fin q)).le_opNorm x).trans
          ((mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)).trans (le_max_right 1 _))
      have hcoord : (2 * B) • ((Φ x).1 - center) = e x := by
        ext j
        have hj_abs : |(e x).ofLp j| ≤ B := by
          rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (e x) j).trans hex_norm
        have hj_mem : (2 * B)⁻¹ * (e x).ofLp j + 1 / 2 ∈ Set.Icc (0 : ℝ) 1 := by
          rw [abs_le] at hj_abs
          refine ⟨?_, ?_⟩
          · have : -(1 / 2 : ℝ) ≤ (2 * B)⁻¹ * (e x).ofLp j := by
              rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
            linarith
          · have : (2 * B)⁻¹ * (e x).ofLp j ≤ 1 / 2 := by
              rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
            linarith
        simp only [Φ, center, PiLp.smul_apply, PiLp.sub_apply,
          clamp01_eq_self hj_mem, smul_eq_mul]
        field_simp [hB_pos.ne']; ring
      dsimp only [Ψ]; rw [hcoord, e.symm_apply_apply]
    have hΨ_lip : LipschitzWith M.toNNReal Ψ := by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      rw [Real.coe_toNNReal M hM_pos.le, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      have hsub : Ψ u - Ψ v = e.symm ((2 * B) • (u.1 - v.1)) := by
        dsimp only [Ψ]; rw [← map_sub, ← smul_sub, sub_sub_sub_cancel_right]
      rw [hsub]
      calc
        ‖e.symm ((2 * B) • (u.1 - v.1))‖
            ≤ ‖(e.symm : EuclideanSpace ℝ (Fin q) →L[ℝ] E)‖ * ‖(2 * B) • (u.1 - v.1)‖ :=
              (e.symm : EuclideanSpace ℝ (Fin q) →L[ℝ] E).le_opNorm _
        _ = (2 * B * ‖(e.symm : EuclideanSpace ℝ (Fin q) →L[ℝ] E)‖) * ‖u.1 - v.1‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
        _ ≤ M * ‖u.1 - v.1‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    let μ₀ : Measure (UnitCube q) := μ.map Φ
    have hμ₀_prob : IsProbabilityMeasure μ₀ :=
      ⟨by rw [Measure.map_apply hΦ_cont.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have hμ₀_map : μ₀.map Ψ = μ := by
      dsimp [μ₀]; rw [Measure.map_map hΨ_cont.measurable hΦ_cont.measurable]
      have hae : (Ψ ∘ Φ) =ᵐ[μ] id := (ae_iff.2 hμ).mono fun x hx ↦ hΨΦ_ball x hx
      rw [Measure.map_congr hae, Measure.map_id]
    let Y : Fin N → Ω → UnitCube q := fun i ω ↦ Φ (X i ω)
    have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦
      hΦ_cont.measurable.comp_aemeasurable (hX i)
    have hY_indep : iIndepFun Y P := h_indep.comp (fun _ ↦ Φ) (fun _ ↦ hΦ_cont.measurable)
    have hY_law : ∀ i, Measure.map (Y i) P = μ₀ := fun i ↦ by
      change Measure.map (Φ ∘ X i) P = μ.map Φ
      rw [← AEMeasurable.map_map_of_aemeasurable hΦ_cont.measurable.aemeasurable (hX i), hlaw i]
    let ε₀ : ℝ := ε / M
    have hinter_sub :
        {ω | ENNReal.ofReal ε ≤
          TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ X i ω) μ} ∩ G ⊆
        {ω | ENNReal.ofReal ε₀ ≤
          TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ Y i ω) μ₀} := by
      rintro ω ⟨hω, hωG⟩
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hemp_map : (uniformProbMeasure fun i ↦ Y i ω).map Ψ =
          uniformProbMeasure fun i ↦ X i ω := by
        rw [map_uniformProbMeasure _ hΨ_cont.measurable]
        congr 1; ext i; exact hΨΦ_ball (X i ω) (hωG i)
      have hempY_prob : IsProbabilityMeasure (uniformProbMeasure fun i ↦ Y i ω) :=
        isProbabilityMeasure_uniformProbMeasure _
      have hpush := TauCeti.wassersteinEDist_map_le_mul (p := 1) continuous_edist.measurable
        hΨ_cont.measurable hΨ_lip (uniformProbMeasure fun i ↦ Y i ω) μ₀
      rw [hemp_map, hμ₀_map, show (M.toNNReal : ℝ≥0∞) = ENNReal.ofReal M by
        rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hM_pos.le]] at hpush
      have hmul_le : ENNReal.ofReal M * ENNReal.ofReal ε₀ ≤
          ENNReal.ofReal M * TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ Y i ω) μ₀ := by
        calc
          ENNReal.ofReal M * ENNReal.ofReal ε₀ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_mul hM_pos.le, mul_div_cancel₀ ε hM_pos.ne']
          _ ≤ TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ X i ω) μ := hω
          _ ≤ ENNReal.ofReal M *
                TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ Y i ω) μ₀ := hpush
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hM_pos).ne'
        ENNReal.ofReal_ne_top).1 hmul_le
    have hcube := wassersteinEDist_unitCube_tail_le (by omega) hq hY_meas hY_indep hY_law
      (div_pos hε hM_pos) ((div_le_one hM_pos).2 hεM_le)
    rw [measureReal_eq_inter_of_compl_null _ G hG_null, fournierGuillinConstOne_def]
    refine (measureReal_mono hinter_sub).trans (hcube.trans_eq ?_)
    congr 2; dsimp [ε₀, q, M]; rw [div_pow]; ring

/-- **Piecewise Fournier–Guillin empirical `1`-Wasserstein tail bound on closed balls (`q ≥ 3`).**
For any real normed space `E` of dimension `Module.finrank ℝ E ≥ 3`, `R ≥ 0`, `a > 0`, Borel
probability measure `μ` supported on `Metric.closedBall (0 : E) R`, `N ≥ 1`, i.i.d. sample
`X : Fin N → Ω → E` with law `μ`, and `ε > 0`, the tail probability of `W_1(emp(ω), μ) ≥ ε` is at
most `c₁ * exp(-c₂ * N * (if ε ≤ 1 then ε ^ finrank ℝ E else ε ^ a))` with constants `(c₁, c₂)`
depending only on `(E, R, a)`. -/
theorem wassersteinEDist_emp_piecewise_tail_le_of_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hq : 3 ≤ Module.finrank ℝ E) {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a)
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ (Metric.closedBall (0 : E) R)ᶜ = 0)
    {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin N → Ω → E} (hX : ∀ i, AEMeasurable (X i) P) (h_indep : iIndepFun X P)
    (hlaw : ∀ i, Measure.map (X i) P = μ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ENNReal.ofReal ε ≤
        TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ X i ω) μ} ≤
      fournierGuillinConstOne *
        Real.exp (-fournierGuillinConstTwo E R a * (N : ℝ) *
          (if ε ≤ 1 then ε ^ (Module.finrank ℝ E : ℝ) else ε ^ a)) := by
  by_cases hε_gt : 2 * R + 1 < ε
  · rw [measureReal_tail_eq_zero_of_two_mul_lt hμ hN hX hlaw hε (by linarith),
      fournierGuillinConstOne_def]
    positivity
  · push Not at hε_gt
    let q : ℕ := Module.finrank ℝ E
    let cpure : ℝ := cubeRateConst q / ballRescaleFactor E R ^ q
    have hcpure_pos : 0 < cpure := div_pos (cubeRateConst_pos hq)
      (pow_pos (zero_lt_one.trans_le (one_le_ballRescaleFactor E hR)) q)
    have hc2_eq : fournierGuillinConstTwo E R a = cpure / (2 * R + 1) ^ a := by
      rw [fournierGuillinConstTwo]; dsimp [cpure, q]; rw [div_div]
    refine (closedBall_pure_pow_tail_le hq hR hμ hN hX h_indep hlaw hε).trans ?_
    rw [fournierGuillinConstOne_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [hc2_eq]
    have hkey : (cpure / (2 * R + 1) ^ a) *
        (if ε ≤ 1 then ε ^ (q : ℝ) else ε ^ a) ≤ cpure * ε ^ q := by
      split_ifs with hε1
      · rw [Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right
          (div_le_self hcpure_pos.le (Real.one_le_rpow (by linarith) ha.le)) (pow_nonneg hε.le q)
      · push Not at hε1
        have hdiv_le : ε ^ a / (2 * R + 1) ^ a ≤ 1 :=
          (div_le_one (Real.rpow_pos_of_pos (by linarith) a)).2
            (Real.rpow_le_rpow hε.le hε_gt ha.le)
        calc
          (cpure / (2 * R + 1) ^ a) * ε ^ a = cpure * (ε ^ a / (2 * R + 1) ^ a) := by ring
          _ ≤ cpure * 1 := mul_le_mul_of_nonneg_left hdiv_le hcpure_pos.le
          _ ≤ cpure * ε ^ q := mul_le_mul_of_nonneg_left (one_le_pow₀ hε1.le) hcpure_pos.le
    have hmul := mul_le_mul_of_nonneg_right hkey (Nat.cast_nonneg N)
    dsimp only [cpure, q] at hmul ⊢; linarith

/-- **Fournier–Guillin empirical `1`-Wasserstein `min (ε ^ q) (ε ^ a)` tail bound on closed balls
(`q ≥ 3`).** Under bounded support `μ (Metric.closedBall 0 R)ᶜ = 0`, for all `N ≥ 1` and `ε > 0`,
`P.real {ω | ofReal ε ≤ W_1(emp(ω), μ)} ≤ c₁ * exp(-c₂ * N * min (ε ^ finrank ℝ E) (ε ^ a))`. -/
theorem wassersteinEDist_emp_tail_le_of_support_subset_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hq : 3 ≤ Module.finrank ℝ E) {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a)
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ (Metric.closedBall (0 : E) R)ᶜ = 0)
    {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin N → Ω → E} (hX : ∀ i, AEMeasurable (X i) P) (h_indep : iIndepFun X P)
    (hlaw : ∀ i, Measure.map (X i) P = μ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ENNReal.ofReal ε ≤
        TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ X i ω) μ} ≤
      fournierGuillinConstOne *
        Real.exp (-fournierGuillinConstTwo E R a * (N : ℝ) *
          min (ε ^ Module.finrank ℝ E) (ε ^ a)) := by
  refine (wassersteinEDist_emp_piecewise_tail_le_of_closedBall hq hR ha hμ hN hX h_indep hlaw
    hε).trans ?_
  rw [fournierGuillinConstOne_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have hc2_nn : 0 ≤ fournierGuillinConstTwo E R a * (N : ℝ) :=
    mul_nonneg (fournierGuillinConstTwo_pos E hq hR).le (Nat.cast_nonneg N)
  have hmin_le : min (ε ^ Module.finrank ℝ E) (ε ^ a) ≤
      if ε ≤ 1 then ε ^ (Module.finrank ℝ E : ℝ) else ε ^ a := by
    split_ifs
    · rw [Real.rpow_natCast]; exact min_le_left _ _
    · exact min_le_right _ _
  nlinarith

/-- **Pure `ε ^ finrank ℝ E` empirical `1`-Wasserstein tail bound on closed balls (`q ≥ 3`).**
Because `W_1(emp(ω), μ) ≤ 2 * R` almost surely when `μ` is supported on `Metric.closedBall 0 R`,
the single-regime `exp(-c₂ * N * ε ^ finrank ℝ E)` bound holds simultaneously for all `ε > 0`. -/
theorem wassersteinEDist_emp_pow_tail_le_of_support_subset_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hq : 3 ≤ Module.finrank ℝ E) {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a)
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ (Metric.closedBall (0 : E) R)ᶜ = 0)
    {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin N → Ω → E} (hX : ∀ i, AEMeasurable (X i) P) (h_indep : iIndepFun X P)
    (hlaw : ∀ i, Measure.map (X i) P = μ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ENNReal.ofReal ε ≤
        TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ X i ω) μ} ≤
      fournierGuillinConstOne *
        Real.exp (-fournierGuillinConstTwo E R a * (N : ℝ) * ε ^ Module.finrank ℝ E) := by
  refine (closedBall_pure_pow_tail_le hq hR hμ hN hX h_indep hlaw hε).trans ?_
  rw [fournierGuillinConstOne_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  let cpure : ℝ := cubeRateConst (Module.finrank ℝ E) / ballRescaleFactor E R ^ Module.finrank ℝ E
  have hcpure_nn : 0 ≤ cpure := div_nonneg (cubeRateConst_pos hq).le
    (pow_nonneg (zero_lt_one.trans_le (one_le_ballRescaleFactor E hR)).le _)
  have hc2_le : fournierGuillinConstTwo E R a ≤ cpure := by
    rw [fournierGuillinConstTwo, show cubeRateConst (Module.finrank ℝ E) /
      (ballRescaleFactor E R ^ Module.finrank ℝ E * (2 * R + 1) ^ a) = cpure / (2 * R + 1) ^ a by
      dsimp [cpure]; rw [div_div]]
    exact div_le_self hcpure_nn (Real.one_le_rpow (by linarith) ha.le)
  have hmul := mul_le_mul_of_nonneg_right hc2_le
    (show 0 ≤ (N : ℝ) * ε ^ Module.finrank ℝ E by positivity)
  dsimp only [cpure] at hmul; linarith

end BoundedBallTail

/-! ### 3. Two-regime quantile radius and high-probability coverage -/

section QuantileRadius

/-- **Fournier–Guillin two-regime high-probability quantile radius**: equals
`(log(c₁ / β) / (c₂ * N)) ^ (1 / q)` when `log(c₁ / β) / c₂ ≤ N` (large-sample `N ^ (-1 / q)`
regime) and `(log(c₁ / β) / (c₂ * N)) ^ (1 / a)` otherwise (small-sample regime). -/
def fournierGuillinRadius (q : ℕ) (a c₁ c₂ : ℝ) (N : ℕ) (β : ℝ) : ℝ :=
  if Real.log (c₁ / β) / c₂ ≤ (N : ℝ) then
    (Real.log (c₁ / β) / (c₂ * (N : ℝ))) ^ ((q : ℝ)⁻¹)
  else
    (Real.log (c₁ / β) / (c₂ * (N : ℝ))) ^ (a⁻¹)

/-- Definitional equation for `MeasureTheory.fournierGuillinRadius`. -/
theorem fournierGuillinRadius_def (q : ℕ) (a c₁ c₂ : ℝ) (N : ℕ) (β : ℝ) :
    fournierGuillinRadius q a c₁ c₂ N β =
      if Real.log (c₁ / β) / c₂ ≤ (N : ℝ) then
        (Real.log (c₁ / β) / (c₂ * (N : ℝ))) ^ ((q : ℝ)⁻¹)
      else
        (Real.log (c₁ / β) / (c₂ * (N : ℝ))) ^ (a⁻¹) := by
  rw [fournierGuillinRadius]

/-- Large-sample (`log(c₁ / β) / c₂ ≤ N`) branch of `MeasureTheory.fournierGuillinRadius`. -/
@[simp]
theorem fournierGuillinRadius_of_le {q : ℕ} {a c₁ c₂ : ℝ} {N : ℕ} {β : ℝ}
    (h : Real.log (c₁ / β) / c₂ ≤ (N : ℝ)) :
    fournierGuillinRadius q a c₁ c₂ N β =
      (Real.log (c₁ / β) / (c₂ * (N : ℝ))) ^ ((q : ℝ)⁻¹) := by
  simp [fournierGuillinRadius_def, h]

/-- Small-sample (`N < log(c₁ / β) / c₂`) branch of `MeasureTheory.fournierGuillinRadius`. -/
@[simp]
theorem fournierGuillinRadius_of_gt {q : ℕ} {a c₁ c₂ : ℝ} {N : ℕ} {β : ℝ}
    (h : (N : ℝ) < Real.log (c₁ / β) / c₂) :
    fournierGuillinRadius q a c₁ c₂ N β =
      (Real.log (c₁ / β) / (c₂ * (N : ℝ))) ^ (a⁻¹) := by
  simp [fournierGuillinRadius_def, not_le.2 h]

/-- Strict positivity of `MeasureTheory.fournierGuillinRadius` for `c₁ > 1`, `c₂ > 0`, `N ≥ 1`,
and `β ∈ Set.Ioo 0 1`. -/
theorem fournierGuillinRadius_pos {q : ℕ} {a c₁ c₂ : ℝ} {N : ℕ} {β : ℝ}
    (hc₁ : 1 < c₁) (hc₂ : 0 < c₂) (hN : 1 ≤ N) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    0 < fournierGuillinRadius q a c₁ c₂ N β := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hbase_pos : 0 < Real.log (c₁ / β) / (c₂ * (N : ℝ)) :=
    div_pos (Real.log_pos ((one_lt_div hβ.1).2 (hβ.2.trans hc₁))) (mul_pos hc₂ hN_pos)
  rw [fournierGuillinRadius_def]
  split_ifs <;> exact Real.rpow_pos_of_pos hbase_pos _

/-- As `N → ∞`, `MeasureTheory.fournierGuillinRadius q a c₁ c₂ N β` converges to `0` whenever
`q ≥ 1`, `c₁ > 1`, `c₂ > 0`, and `β ∈ Set.Ioo 0 1`. -/
theorem tendsto_fournierGuillinRadius_zero {q : ℕ} (hq : 1 ≤ q) {a c₁ c₂ β : ℝ}
    (hc₁ : 1 < c₁) (hc₂ : 0 < c₂) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ fournierGuillinRadius q a c₁ c₂ N β) atTop (𝓝 0) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hinv_pos : 0 < (q : ℝ)⁻¹ := inv_pos.2 hq_pos
  have hbase_tendsto :
      Tendsto (fun N : ℕ ↦ Real.log (c₁ / β) / (c₂ * (N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop hc₂ tendsto_natCast_atTop_atTop)
  have hrpow_tendsto :
      Tendsto (fun N : ℕ ↦ (Real.log (c₁ / β) / (c₂ * (N : ℝ))) ^ ((q : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hcomp := ((Real.continuous_rpow_const hinv_pos.le).tendsto 0).comp hbase_tendsto
    rwa [Real.zero_rpow hinv_pos.ne'] at hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (fournierGuillinRadius_pos hc₁ hc₂ hN hβ).le
  · filter_upwards [eventually_ge_atTop ⌈Real.log (c₁ / β) / c₂⌉₊] with N hN
    exact (fournierGuillinRadius_of_le ((Nat.le_ceil _).trans (by exact_mod_cast hN))).le

/-- Sharpness of `β < c₁`: at `β = c₁ > 0` (`q ≥ 1`), `log(c₁ / β) = 0`, collapsing
`fournierGuillinRadius q a c₁ c₂ N c₁` to `0`. -/
theorem fournierGuillinRadius_eq_zero_of_le {q : ℕ} (hq : 1 ≤ q) {a c₁ c₂ : ℝ}
    (hc₁_pos : 0 < c₁) (N : ℕ) :
    fournierGuillinRadius q a c₁ c₂ N c₁ = 0 := by
  have hq_ne : ((q : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by omega))
  have hle : Real.log (c₁ / c₁) / c₂ ≤ (N : ℝ) := by
    rw [div_self hc₁_pos.ne', Real.log_one, zero_div]; exact Nat.cast_nonneg N
  rw [fournierGuillinRadius_of_le hle, div_self hc₁_pos.ne', Real.log_one, zero_div,
    Real.zero_rpow hq_ne]

/-- **General quantile inversion from piecewise `(ε ^ q, ε ^ a)` exponential tail bounds.** -/
theorem measureReal_le_fournierGuillinRadius_ge_of_piecewise_tail {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ≥0∞}
    {q : ℕ} (hq : 1 ≤ q) {a c₁ c₂ : ℝ} (ha : 0 < a) (hc₁ : 1 < c₁) (hc₂ : 0 < c₂)
    {N : ℕ} (hN : 1 ≤ N) (htail : ∀ ε > 0, P.real {ω | ENNReal.ofReal ε ≤ W ω} ≤
      c₁ * Real.exp (-c₂ * (N : ℝ) * (if ε ≤ 1 then ε ^ (q : ℝ) else ε ^ a)))
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    1 - β ≤ P.real {ω | W ω ≤ ENNReal.ofReal (fournierGuillinRadius q a c₁ c₂ N β)} := by
  let r : ℝ := fournierGuillinRadius q a c₁ c₂ N β
  have hr_pos : 0 < r := fournierGuillinRadius_pos hc₁ hc₂ hN hβ
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hdiv_pos : 0 < c₁ / β := div_pos (zero_lt_one.trans hc₁) hβ.1
  have hdiv_gt : 1 < c₁ / β := (one_lt_div hβ.1).2 (hβ.2.trans hc₁)
  let θ : ℝ := Real.log (c₁ / β) / (c₂ * (N : ℝ))
  have hθ_pos : 0 < θ := div_pos (Real.log_pos hdiv_gt) (mul_pos hc₂ hN_pos)
  have hpiece : (if r ≤ 1 then r ^ (q : ℝ) else r ^ a) = θ := by
    by_cases hcond : Real.log (c₁ / β) / c₂ ≤ (N : ℝ)
    · have hr_eq : r = θ ^ ((q : ℝ)⁻¹) := fournierGuillinRadius_of_le hcond
      have hθ_le1 : θ ≤ 1 := by
        dsimp [θ]; rw [div_le_one (mul_pos hc₂ hN_pos)]; exact (div_le_iff₀' hc₂).1 hcond
      have hr_le1 : r ≤ 1 := hr_eq ▸ Real.rpow_le_one hθ_pos.le hθ_le1 (inv_nonneg.2 hq_pos.le)
      have hite : (if r ≤ 1 then r ^ (q : ℝ) else r ^ a) = r ^ (q : ℝ) := by simp [hr_le1]
      rw [hite, hr_eq, ← Real.rpow_mul hθ_pos.le, inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
    · push Not at hcond
      have hr_eq : r = θ ^ (a⁻¹) := fournierGuillinRadius_of_gt hcond
      have hθ_gt1 : 1 < θ := by
        dsimp [θ]; rw [one_lt_div (mul_pos hc₂ hN_pos)]; exact (lt_div_iff₀' hc₂).1 hcond
      have hr_gt1 : 1 < r := hr_eq ▸ Real.one_lt_rpow hθ_gt1 (inv_pos.2 ha)
      have hite : (if r ≤ 1 then r ^ (q : ℝ) else r ^ a) = r ^ a := by simp [not_le.2 hr_gt1]
      rw [hite, hr_eq, ← Real.rpow_mul hθ_pos.le, inv_mul_cancel₀ ha.ne', Real.rpow_one]
  have hbad_le : P.real {ω | ENNReal.ofReal r ≤ W ω} ≤ β := by
    refine (htail r hr_pos).trans_eq ?_
    rw [hpiece]; dsimp [θ]
    have hmul : -c₂ * (N : ℝ) * (Real.log (c₁ / β) / (c₂ * (N : ℝ))) = -Real.log (c₁ / β) := by
      field_simp [hc₂.ne', hN_pos.ne']
    rw [hmul, Real.exp_neg, Real.exp_log hdiv_pos]
    field_simp [(zero_lt_one.trans hc₁).ne', hβ.1.ne']
  let G : Set Ω := {ω | W ω ≤ ENNReal.ofReal r}
  have hsub : Gᶜ ⊆ {ω | ENNReal.ofReal r ≤ W ω} := fun ω hω ↦ by
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢; exact hω.le
  have huniv : (1 : ℝ) ≤ P.real G + P.real Gᶜ := by
    rw [← probReal_univ (μ := P), ← Set.union_compl_self G]; exact measureReal_union_le G Gᶜ
  linarith [(measureReal_mono hsub).trans hbad_le]

/-- **High-probability empirical `1`-Wasserstein bound via `fournierGuillinRadius` (i.i.d. form).**
For any real normed space `E` of dimension `Module.finrank ℝ E ≥ 3`, `R ≥ 0`, `a > 0`, Borel
probability measure `μ` supported on `Metric.closedBall (0 : E) R`, `N ≥ 1`, `β ∈ (0, 1)`, and
i.i.d. sample `X : Fin N → Ω → E` with law `μ`, the event
`W_1(uniformProbMeasure (fun i ↦ X i ω), μ) ≤ ofReal (fournierGuillinRadius ...)` has probability
at least `1 - β`. -/
theorem measureReal_wassersteinEDist_emp_le_fournierGuillinRadius_ge {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hq : 3 ≤ Module.finrank ℝ E) {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a)
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ (Metric.closedBall (0 : E) R)ᶜ = 0)
    {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin N → Ω → E} (hX : ∀ i, AEMeasurable (X i) P) (h_indep : iIndepFun X P)
    (hlaw : ∀ i, Measure.map (X i) P = μ) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    1 - β ≤ P.real {ω |
      TauCeti.wassersteinEDist 1 (uniformProbMeasure fun i ↦ X i ω) μ ≤
        ENNReal.ofReal (fournierGuillinRadius (Module.finrank ℝ E) a
          fournierGuillinConstOne (fournierGuillinConstTwo E R a) N β)} :=
  measureReal_le_fournierGuillinRadius_ge_of_piecewise_tail (by omega) ha
    one_lt_fournierGuillinConstOne (fournierGuillinConstTwo_pos E hq hR) hN
    (fun _ hε ↦ wassersteinEDist_emp_piecewise_tail_le_of_closedBall hq hR ha hμ hN hX h_indep
      hlaw hε) hβ

/-- **High-probability empirical `1`-Wasserstein bound via `fournierGuillinRadius` (`Measure.pi`
form).** Product-measure specialization of
`MeasureTheory.measureReal_wassersteinEDist_emp_le_fournierGuillinRadius_ge` on
`Measure.pi (fun _ : Fin N ↦ μ)`. -/
theorem measure_wassersteinEDist_emp_le_fournierGuillinRadius_ge {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hq : 3 ≤ Module.finrank ℝ E) {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a)
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ (Metric.closedBall (0 : E) R)ᶜ = 0)
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - β) ≤
      (Measure.pi fun _ : Fin N ↦ μ) {x : Fin N → E |
        TauCeti.wassersteinEDist 1 (uniformProbMeasure x) μ ≤
          ENNReal.ofReal (fournierGuillinRadius (Module.finrank ℝ E) a
            fournierGuillinConstOne (fournierGuillinConstTwo E R a) N β)} := by
  let P : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ μ
  have hreal := measureReal_wassersteinEDist_emp_le_fournierGuillinRadius_ge hq hR ha hμ hN
    (P := P) (X := fun i x ↦ x i) (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq) hβ
  have hle := ENNReal.ofReal_le_ofReal hreal
  rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)] at hle

/-- **Existential Fournier–Guillin concentration and quantile-radius theorem on closed balls.**
For any `q`-dimensional real normed space `E` (`q ≥ 3`), `R ≥ 0`, and `a > 0`, there exist
constants `c₁ > 1` and `c₂ > 0` depending only on `(E, R, a)` such that for every Borel
probability measure `μ` supported on `Metric.closedBall (0 : E) R` and every `N ≥ 1`, both the
`min (ε ^ q) (ε ^ a)` exponential tail bound and the `1 - β` `fournierGuillinRadius` coverage
bound hold on `Measure.pi (fun _ : Fin N ↦ μ)`. -/
theorem exists_wassersteinEDist_emp_tail_of_support_subset_closedBall (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {q : ℕ} (hq_eq : Module.finrank ℝ E = q) (hq : 3 ≤ q)
    {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) :
    ∃ c₁ > (1 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ (μ : Measure E) [IsProbabilityMeasure μ],
        μ (Metric.closedBall (0 : E) R)ᶜ = 0 →
        ∀ N ≥ 1,
          (∀ ε > 0,
            (Measure.pi fun _ : Fin N ↦ μ).real {x : Fin N → E |
              ENNReal.ofReal ε ≤ TauCeti.wassersteinEDist 1 (uniformProbMeasure x) μ} ≤
              c₁ * Real.exp (-c₂ * (N : ℝ) * min (ε ^ q) (ε ^ a))) ∧
          (∀ β ∈ Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (1 - β) ≤
              (Measure.pi fun _ : Fin N ↦ μ) {x : Fin N → E |
                TauCeti.wassersteinEDist 1 (uniformProbMeasure x) μ ≤
                  ENNReal.ofReal (fournierGuillinRadius q a c₁ c₂ N β)}) := by
  have hq' : 3 ≤ Module.finrank ℝ E := hq_eq ▸ hq
  refine ⟨fournierGuillinConstOne, one_lt_fournierGuillinConstOne,
    fournierGuillinConstTwo E R a, fournierGuillinConstTwo_pos E hq' hR, ?_⟩
  intro μ _ hμ N hN
  refine ⟨fun ε hε ↦ ?_, fun β hβ ↦ ?_⟩
  · subst hq_eq
    exact wassersteinEDist_emp_tail_le_of_support_subset_closedBall hq' hR ha hμ hN
      (fun i ↦ (measurable_pi_apply i).aemeasurable) (iIndepFun_pi fun _ ↦ aemeasurable_id)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq) hε
  · subst hq_eq
    exact measure_wassersteinEDist_emp_le_fournierGuillinRadius_ge hq' hR ha hμ hN hβ

end QuantileRadius

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Concrete Euclidean `ℝ³` non-vacuity witness (`R = 1, a = 1, N = 10, β = 1 / 10`).**
On `EuclideanSpace ℝ (Fin 3)` (`finrank = 3`), the non-Dirac balanced two-point measure
`μ = (1/2) δ_0 + (1/2) δ_{e_0}` supported on `Metric.closedBall 0 1` satisfies all hypotheses of
`MeasureTheory.measure_wassersteinEDist_emp_le_fournierGuillinRadius_ge` with strictly positive
radius and at least `9 / 10` product-measure coverage at `N = 10`. -/
theorem exists_euclidean_finThree_fournierGuillinRadius_witness :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 3)),
      IsProbabilityMeasure μ ∧
      μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ = 0 ∧
      μ ≠ Measure.dirac 0 ∧
      0 < fournierGuillinRadius 3 1 fournierGuillinConstOne
        (fournierGuillinConstTwo (EuclideanSpace ℝ (Fin 3)) 1 1) 10 (1 / 10) ∧
      ENNReal.ofReal (9 / 10) ≤
        (Measure.pi fun _ : Fin 10 ↦ μ) {x : Fin 10 → EuclideanSpace ℝ (Fin 3) |
          TauCeti.wassersteinEDist 1 (uniformProbMeasure x) μ ≤
            ENNReal.ofReal (fournierGuillinRadius 3 1 fournierGuillinConstOne
              (fournierGuillinConstTwo (EuclideanSpace ℝ (Fin 3)) 1 1) 10 (1 / 10))} := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let pts : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, e₀]
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := uniformProbMeasure pts
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformProbMeasure pts
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hsupp : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ = 0 := by
    dsimp [μ]
    rw [uniformProbMeasure_def,
      finiteProbMeasure_apply _ _ Metric.isClosed_closedBall.measurableSet.compl]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    fin_cases i
    · simp [pts]
    · have hmem : e₀ ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ := by
        simp [Metric.mem_closedBall, dist_zero_right, he₀_norm]
      simp [pts, Set.indicator_of_notMem hmem]
  have hne_dirac : μ ≠ Measure.dirac 0 := by
    intro heq
    have hval := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 3)) ↦ ν {0}) heq
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
    dsimp [μ] at hval
    rw [uniformProbMeasure_def, finiteProbMeasure_apply _ _ (measurableSet_singleton 0),
      Measure.dirac_apply' 0 (measurableSet_singleton 0)] at hval
    have hind0 : ({0} : Set (EuclideanSpace ℝ (Fin 3))).indicator
        (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) 0 = 1 :=
      Set.indicator_of_mem rfl _
    have hind1 : ({0} : Set (EuclideanSpace ℝ (Fin 3))).indicator
        (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) e₀ = 0 :=
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 he₀_ne) _
    rw [Fin.sum_univ_two] at hval
    simp only [Fintype.card_fin, pts, Matrix.cons_val_zero, Matrix.cons_val_one, hind0, hind1,
      mul_one, mul_zero, add_zero] at hval
    have hlt : ENNReal.ofReal (2 : ℝ)⁻¹ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
    exact hlt.ne hval
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hq3 : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by rw [hdim]
  have hβ : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hr_pos : 0 < fournierGuillinRadius 3 1 fournierGuillinConstOne
      (fournierGuillinConstTwo (EuclideanSpace ℝ (Fin 3)) 1 1) 10 (1 / 10) :=
    fournierGuillinRadius_pos one_lt_fournierGuillinConstOne
      (fournierGuillinConstTwo_pos _ hq3 zero_le_one) (by decide) hβ
  have hcov := measure_wassersteinEDist_emp_le_fournierGuillinRadius_ge hq3
    (R := 1) (a := 1) zero_le_one zero_lt_one hsupp (N := 10) (by decide) hβ
  rw [hdim, show (1 : ℝ) - 1 / 10 = 9 / 10 by ring] at hcov
  exact ⟨μ, hprob, hsupp, hne_dirac, hr_pos, hcov⟩

/-- **Sharpness of bounded-support / moment assumptions on `EuclideanSpace ℝ (Fin 3)`.**
Without bounded support or moment bounds, there exists a Borel probability measure `μ` on
`EuclideanSpace ℝ (Fin 3)` whose `1`-Wasserstein distance to `uniformProbMeasure x` equals `⊤` for
every `N ≥ 1` and every sample `x : Fin N → EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_probabilityMeasure_finThree_wassersteinEDist_emp_eq_top :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 3)),
      IsProbabilityMeasure μ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3),
        TauCeti.wassersteinEDist 1 (uniformProbMeasure x) μ = ⊤ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let atom : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦ ((2 : ℝ) ^ (n + 1)) • e₀
  let w : ℕ → ℝ≥0∞ := fun n ↦ ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.sum fun n : ℕ ↦ w n • Measure.dirac (atom n)
  have hw_sum : ∑' n : ℕ, w n = 1 := by
    dsimp [w]
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by norm_num)]
    rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hprob : IsProbabilityMeasure μ :=
    ⟨by simp [μ, Measure.sum_apply _ MeasurableSet.univ, hw_sum]⟩
  refine ⟨μ, hprob, fun N _ x ↦ ?_⟩
  rw [TauCeti.wassersteinEDist_eq_top_iff]
  intro π hπ
  rw [eLpNorm_one_eq_lintegral_eNorm continuous_edist.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  let M : ℝ := ∑ i : Fin N, ‖x i‖
  have hemp_supp : (uniformProbMeasure x) (Metric.closedBall 0 M)ᶜ = 0 := by
    rw [uniformProbMeasure_def,
      finiteProbMeasure_apply _ _ Metric.isClosed_closedBall.measurableSet.compl]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmem : x i ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) M)ᶜ := by
      simp only [Set.mem_compl_iff, not_not, Metric.mem_closedBall, dist_zero_right]
      exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)
    rw [Set.indicator_of_notMem hmem, mul_zero]
  have hπ_fst_ball : ∀ᵐ z ∂π, z.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) M := by
    rw [ae_iff]
    have hpre : {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        z.1 ∉ Metric.closedBall 0 M} = Prod.fst ⁻¹' (Metric.closedBall 0 M)ᶜ := rfl
    rw [hpre, ← Measure.fst_apply Metric.isClosed_closedBall.measurableSet.compl, hπ.fst_eq,
      hemp_supp]
  have hlower_ae : (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (‖z.2‖ - M)) ≤ᵐ[π] fun z ↦ edist z.1 z.2 := by
    filter_upwards [hπ_fst_ball] with z hz
    rw [edist_dist, dist_eq_norm]; refine ENNReal.ofReal_le_ofReal ?_
    have hz1 : ‖z.1‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have htri : ‖z.2‖ - ‖z.1‖ ≤ ‖z.1 - z.2‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le z.2 z.1
    linarith
  have hf_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal (‖u‖ - M)) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.sub_const M)
  have hlint_snd : ∫⁻ z, ENNReal.ofReal (‖z.2‖ - M) ∂π =
      ∫⁻ u, ENNReal.ofReal (‖u‖ - M) ∂μ := by
    have : μ = π.map Prod.snd := hπ.snd_eq.symm
    rw [this, lintegral_map hf_meas measurable_snd]
  have hlint_μ_top : ∫⁻ u, ENNReal.ofReal (‖u‖ - M) ∂μ = ⊤ := by
    dsimp [μ]; rw [lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac' _ hf_meas, smul_eq_mul]
    let n₀ : ℕ := ⌊M⌋₊ + 1
    have hM_le_pow : M ≤ (2 : ℝ) ^ n₀ :=
      (Nat.lt_floor_add_one M).le.trans
        ((by simp [n₀] : (⌊M⌋₊ : ℝ) + 1 = (n₀ : ℝ)).trans_le
          (by exact_mod_cast (Nat.lt_two_pow_self (n := n₀)).le))
    have hterm_ge_half : ∀ n ≥ n₀,
        (2 : ℝ≥0∞)⁻¹ ≤ w n * ENNReal.ofReal (‖atom n‖ - M) := fun n hn ↦ by
      have hatom_norm : ‖atom n‖ = (2 : ℝ) ^ (n + 1) := by
        dsimp [atom]; rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      have hpow_ge : (2 : ℝ) ^ n₀ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      have hdiff_ge : (2 : ℝ) ^ n ≤ ‖atom n‖ - M := by rw [hatom_norm, pow_succ]; linarith
      calc
        (2 : ℝ≥0∞)⁻¹ = w n * ENNReal.ofReal ((2 : ℝ) ^ n) := by
          dsimp [w]
          rw [pow_succ', ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_assoc,
            ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_pow, mul_one]
        _ ≤ w n * ENNReal.ofReal (‖atom n‖ - M) := by
          gcongr
    refine ENNReal.eq_top_of_forall_nnreal_le fun K ↦ ?_
    let m : ℕ := ⌈(K : ℝ)⌉₊ * 2 + 2
    have hsum_le := sum_le_tsum (Finset.Ico n₀ (n₀ + m))
      (f := fun n ↦ w n * ENNReal.ofReal (‖atom n‖ - M))
    have hsum_ge : ((⌈(K : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0∞) ≤
        ∑ n ∈ Finset.Ico n₀ (n₀ + m), w n * ENNReal.ofReal (‖atom n‖ - M) := by
      calc
        ((⌈(K : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0∞) = (m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
          dsimp [m]; push_cast
          rw [show ((⌈(K : ℝ)⌉₊ : ℝ≥0∞) * 2 + 2) = ((⌈(K : ℝ)⌉₊ : ℝ≥0∞) + 1) * 2 by ring,
            mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by norm_num), mul_one]
        _ = ∑ _n ∈ Finset.Ico n₀ (n₀ + m), (2 : ℝ≥0∞)⁻¹ := by simp
        _ ≤ ∑ n ∈ Finset.Ico n₀ (n₀ + m), w n * ENNReal.ofReal (‖atom n‖ - M) :=
          Finset.sum_le_sum fun n hn ↦ hterm_ge_half n (Finset.mem_Ico.1 hn).1
    have hK_le : (K : ℝ≥0∞) ≤ ((⌈(K : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0∞) := by
      have h2 : (K : ℝ≥0) ≤ (⌈(K : ℝ)⌉₊ : ℝ≥0) := by exact_mod_cast Nat.le_ceil (K : ℝ)
      exact (ENNReal.coe_le_coe.2 h2).trans (by norm_cast; omega)
    exact hK_le.trans (hsum_ge.trans hsum_le)
  exact top_unique (hlint_μ_top ▸ hlint_snd ▸ lintegral_mono_ae hlower_ae)

end Witnesses

end MeasureTheory
