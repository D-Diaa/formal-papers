module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Convex Partition Potentials, Mean-Entropy Density, and Jensen Defect Inequalities

This module develops the convex and entropic partition-potential calculus for finite simple graphs,
providing an $L^1 \log L^1$ counterpart to Szemerédi's $L^2$ partition energy under standard Lean
axioms.

## Main definitions

- `PaperLib.SimpleGraph.setPairConvexPotential`, `PaperLib.SimpleGraph.pairConvexPotential`,
  `PaperLib.SimpleGraph.partitionConvexPotential`: convex partition potentials `f_G(A, B)`,
  `f_G(PA, PB)`, and `f_G(P)`.
- `PaperLib.SimpleGraph.setPairEntropyPotential`, `PaperLib.SimpleGraph.pairEntropyPotential`,
  `PaperLib.SimpleGraph.partitionEntropyPotential`: mean-entropy potentials specialized to
  `x ↦ x * log x` (`≤ 0` unconditionally).
- `PaperLib.SimpleGraph.IsPairShattering`, `PaperLib.SimpleGraph.IsShatteredPair`: bipartite
  $(\alpha, c, t)$-shattering predicates for vertex subsets.
- `PaperLib.Finpartition.chunkFinpartition`: quotient-bucket partition of a finset into parts of
  size at most `r` with at most one remainder part of size `< r`.

## Main results

- `PaperLib.ConvexOn.sum_mul_ge_add_weighted`: two-group weighted Jensen coarsening across a
  subset `I ⊆ s` of weight `c ∈ (0, 1)`.
- `PaperLib.Real.mul_log_add_one_sub_antiOn`: antitonicity of `x ↦ x * log x + 1 - x` on `[0, 1]`.
- `PaperLib.Real.sum_mul_mul_log_ge_add_defect`,
  `PaperLib.Real.three_fifths_le_one_sub_tenth_add_mul_log`: quantitative $x \log x$ Jensen defect
  inequality and explicit `3 / 5` constant at `β = 1 / 10`.
- `PaperLib.SimpleGraph.setPairConvexPotential_le_pairConvexPotential`,
  `PaperLib.SimpleGraph.map_edgeDensity_univ_le_partitionConvexPotential`,
  `PaperLib.SimpleGraph.partitionConvexPotential_mono_of_le`,
  `PaperLib.SimpleGraph.partitionConvexPotential_bind_sub_eq`: subpartition monotonicity, global
  density lower bound, refinement monotonicity, and blockwise telescope identity.
- `PaperLib.SimpleGraph.pairEntropyPotential_ge_add_three_fifths_of_isPairShattering`,
  `PaperLib.SimpleGraph.pairEntropyPotential_ge_add_half_of_isPairShattering`: quantitative
  mean-entropy increment under $(\alpha, c, t)$-shattering.
- `PaperLib.Finpartition.exists_refinement_card_le_and_small_le`: nearly-uniform `Finpartition`
  chunking lemma.

## References

- L. Lovász, *Large Networks and Graph Limits*, Colloquium Publications, Vol. 60, American
  Mathematical Society, 2012, DOI `10.1090/coll/060`.
- Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023,
  DOI `10.1017/9781009310956`.
- L. Lovász and B. Szegedy, *Szemerédi's Lemma for the Analyst*, Geom. Funct. Anal. 17 (2007),
  252–270, DOI `10.1007/s00039-007-0599-6`.
- N. Alon, E. Fischer, M. Krivelevich, and M. Szegedy, *Efficient Testing of Large Graphs*,
  Combinatorica 20 (2000), 451–476, DOI `10.1007/s004930070001`.
-/

public section

noncomputable section

namespace PaperLib

open Finset

/-! ### Two-group Jensen coarsening and quantitative $x \log x$ defect inequalities -/

section JensenDefect

/-- **Two-group weighted Jensen coarsening**: for any function `f : ℝ → ℝ` convex on `[0, ∞)`,
nonnegative weights `w` summing to `1` on `s : Finset ι`, nonnegative points `x`, and subset
`I ⊆ s` with `c = ∑ i ∈ I, w i ∈ (0, 1)`, the weighted average of `f ∘ x` dominates
`c * f u + (1 - c) * f v`, where `u` and `v` are the conditional averages on `I` and `s \ I`. -/
theorem ConvexOn.sum_mul_ge_add_weighted {ι : Type*} [DecidableEq ι] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) f) {s I : Finset ι} (hIs : I ⊆ s)
    {w x : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hw_sum : ∑ i ∈ s, w i = 1) (hc_pos : 0 < ∑ i ∈ I, w i)
    (hc_lt : ∑ i ∈ I, w i < 1) :
    let c := ∑ i ∈ I, w i
    let u := (∑ i ∈ I, w i * x i) / c
    let v := (∑ i ∈ s \ I, w i * x i) / (1 - c)
    c * f u + (1 - c) * f v ≤ ∑ i ∈ s, w i * f (x i) := by
  intro c u v
  have hc1_pos : 0 < 1 - c := sub_pos.mpr hc_lt
  have hsplit_w : ∑ i ∈ s \ I, w i + c = 1 := by
    dsimp only [c]
    rw [Finset.sum_sdiff hIs, hw_sum]
  have hcomp_sum : ∑ i ∈ s \ I, w i = 1 - c := eq_sub_of_add_eq hsplit_w
  have hjI : f u ≤ ∑ i ∈ I, (w i / c) * f (x i) := by
    have hsum1 : ∑ i ∈ I, w i / c = 1 := by
      rw [← Finset.sum_div]
      exact div_self hc_pos.ne'
    have hu_eq : ∑ i ∈ I, (w i / c) • x i = u := by
      dsimp only [u]
      simp_rw [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← hu_eq]
    simpa [smul_eq_mul] using hf.map_sum_le
      (fun i hi ↦ div_nonneg (hw i (hIs hi)) hc_pos.le) hsum1
      (fun i hi ↦ Set.mem_Ici.mpr (hx i (hIs hi)))
  have hjC : f v ≤ ∑ i ∈ s \ I, (w i / (1 - c)) * f (x i) := by
    have hsum1 : ∑ i ∈ s \ I, w i / (1 - c) = 1 := by
      rw [← Finset.sum_div, hcomp_sum, div_self hc1_pos.ne']
    have hv_eq : ∑ i ∈ s \ I, (w i / (1 - c)) • x i = v := by
      dsimp only [v]
      simp_rw [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← hv_eq]
    simpa [smul_eq_mul] using hf.map_sum_le
      (fun i hi ↦ div_nonneg (hw i (Finset.sdiff_subset hi)) hc1_pos.le) hsum1
      (fun i hi ↦ Set.mem_Ici.mpr (hx i (Finset.sdiff_subset hi)))
  have hmulI : c * f u ≤ ∑ i ∈ I, w i * f (x i) := by
    calc
      c * f u ≤ c * ∑ i ∈ I, (w i / c) * f (x i) :=
        mul_le_mul_of_nonneg_left hjI hc_pos.le
      _ = ∑ i ∈ I, c * ((w i / c) * f (x i)) := Finset.mul_sum _ _ _
      _ = ∑ i ∈ I, w i * f (x i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, mul_div_cancel₀ _ hc_pos.ne']
  have hmulC : (1 - c) * f v ≤ ∑ i ∈ s \ I, w i * f (x i) := by
    calc
      (1 - c) * f v ≤ (1 - c) * ∑ i ∈ s \ I, (w i / (1 - c)) * f (x i) :=
        mul_le_mul_of_nonneg_left hjC hc1_pos.le
      _ = ∑ i ∈ s \ I, (1 - c) * ((w i / (1 - c)) * f (x i)) := Finset.mul_sum _ _ _
      _ = ∑ i ∈ s \ I, w i * f (x i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, mul_div_cancel₀ _ hc1_pos.ne']
  rw [← Finset.sum_sdiff hIs]
  linarith

namespace Real

/-- The relative-entropy divergence profile `x ↦ x * log x + 1 - x` is antitone on `[0, 1]`. -/
theorem mul_log_add_one_sub_antiOn :
    AntitoneOn (fun x : ℝ ↦ x * _root_.Real.log x + 1 - x) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · have hy_log : y * _root_.Real.log y ≤ 0 := _root_.Real.mul_log_nonpos hy.1 hy.2
    simp only [zero_mul, zero_add, sub_zero]
    linarith [hy.1]
  · have hy_pos : 0 < y := hx_pos.trans_le hxy
    set r : ℝ := x / y
    have hr_pos : 0 < r := div_pos hx_pos hy_pos
    have hr_le : r ≤ 1 := (div_le_one hy_pos).mpr hxy
    have hx_eq : x = r * y := (div_mul_cancel₀ x hy_pos.ne').symm
    have hlog_mul : _root_.Real.log (r * y) = _root_.Real.log r + _root_.Real.log y :=
      _root_.Real.log_mul hr_pos.ne' hy_pos.ne'
    have hr_def : r - 1 ≤ r * _root_.Real.log r := _root_.Real.self_sub_one_le_mul_log hr_pos.le
    have hy_log_nonpos : _root_.Real.log y ≤ 0 := _root_.Real.log_nonpos hy_pos.le hy.2
    have hprod_nonneg : 0 ≤ y * (1 - r) * (-_root_.Real.log y) :=
      mul_nonneg (mul_nonneg hy_pos.le (sub_nonneg.mpr hr_le)) (neg_nonneg.mpr hy_log_nonpos)
    have hterm1_nonneg : 0 ≤ y * (r * _root_.Real.log r + 1 - r) :=
      mul_nonneg hy_pos.le (by linarith)
    have hid : (x * _root_.Real.log x + 1 - x) - (y * _root_.Real.log y + 1 - y) =
        y * (r * _root_.Real.log r + 1 - r) + y * (1 - r) * (-_root_.Real.log y) := by
      rw [hx_eq, hlog_mul]
      ring
    linarith

/-- **Quantitative $x \log x$ Jensen defect inequality**: if nonnegative weights `w` sum to `1` on
`s`, `x` is nonnegative on `s` with mean `a = ∑ i ∈ s, w i * x i`, `β < 1`, and `x i ≤ β * a` on
`I ⊆ s` of total weight `c = ∑ i ∈ I, w i`, then
`a * log a + (1 - β + β * log β) * c * a ≤ ∑ i ∈ s, w i * (x i * log (x i))`. -/
theorem sum_mul_mul_log_ge_add_defect {ι : Type*} {s I : Finset ι} (hIs : I ⊆ s)
    {w x : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hw_sum : ∑ i ∈ s, w i = 1) {β : ℝ} (hβ : β < 1)
    (hI_le : ∀ i ∈ I, x i ≤ β * ∑ j ∈ s, w j * x j) :
    let a := ∑ i ∈ s, w i * x i
    let c := ∑ i ∈ I, w i
    a * _root_.Real.log a + (1 - β + β * _root_.Real.log β) * c * a ≤
      ∑ i ∈ s, w i * (x i * _root_.Real.log (x i)) := by
  classical
  intro a c
  have ha_nonneg : 0 ≤ a := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hx i hi)
  have hc_nonneg : 0 ≤ c := Finset.sum_nonneg fun i hi ↦ hw i (hIs hi)
  have hjensen : a * _root_.Real.log a ≤ ∑ i ∈ s, w i * (x i * _root_.Real.log (x i)) := by
    have ha_smul : ∑ i ∈ s, w i • x i = a := by simp [a, smul_eq_mul]
    rw [← ha_smul]
    simpa [smul_eq_mul] using _root_.Real.convexOn_mul_log.map_sum_le hw hw_sum
      (fun i hi ↦ Set.mem_Ici.mpr (hx i hi))
  rcases ha_nonneg.eq_or_lt with ha0 | ha_pos
  · simpa [← ha0] using hjensen
  rcases hc_nonneg.eq_or_lt with hc0 | hc_pos
  · rw [← hc0]
    simpa using hjensen
  have hβ_nonneg : 0 ≤ β := by
    have hex : ∃ i ∈ I, 0 < w i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i ∈ I, w i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi) (hw i (hIs hi))
      exact hc_pos.ne' h0
    obtain ⟨i, hiI, _⟩ := hex
    have hxi_nonneg : 0 ≤ x i := hx i (hIs hiI)
    have hxi_le : x i ≤ β * a := hI_le i hiI
    exact nonneg_of_mul_nonneg_left (hxi_nonneg.trans hxi_le) ha_pos
  have hc_lt : c < 1 := by
    have hc_le : c ≤ 1 := by
      have hsplit : ∑ i ∈ s \ I, w i + c = 1 := by
        dsimp only [c]
        rw [Finset.sum_sdiff hIs, hw_sum]
      have hrem : 0 ≤ ∑ i ∈ s \ I, w i :=
        Finset.sum_nonneg fun i hi ↦ hw i (Finset.sdiff_subset hi)
      linarith
    rcases hc_le.eq_or_lt with hc1 | hlt
    · exfalso
      have hrem0 : ∑ i ∈ s \ I, w i = 0 := by
        have hsplit : ∑ i ∈ s \ I, w i + c = 1 := by
          dsimp only [c]
          rw [Finset.sum_sdiff hIs, hw_sum]
        linarith
      have hw0 : ∀ i ∈ s \ I, w i = 0 := fun i hi ↦
        le_antisymm
          ((Finset.single_le_sum (fun j hj ↦ hw j (Finset.sdiff_subset hj)) hi).trans_eq hrem0)
          (hw i (Finset.sdiff_subset hi))
      have ha_eq_I : a = ∑ i ∈ I, w i * x i := by
        dsimp only [a]
        rw [← Finset.sum_sdiff hIs]
        have hs0 : ∑ i ∈ s \ I, w i * x i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
        linarith
      have ha_le_βa : a ≤ β * a := by
        calc
          a = ∑ i ∈ I, w i * x i := ha_eq_I
          _ ≤ ∑ i ∈ I, w i * (β * a) :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hI_le i hi) (hw i (hIs hi))
          _ = c * (β * a) := (Finset.sum_mul _ _ _).symm
          _ = β * a := by rw [hc1, one_mul]
      nlinarith
    · exact hlt
  have h2grp := PaperLib.ConvexOn.sum_mul_ge_add_weighted _root_.Real.convexOn_mul_log
    hIs hw hx hw_sum hc_pos hc_lt
  set u : ℝ := (∑ i ∈ I, w i * x i) / c
  set v : ℝ := (∑ i ∈ s \ I, w i * x i) / (1 - c)
  have hc1_pos : 0 < 1 - c := sub_pos.mpr hc_lt
  have hu_nonneg : 0 ≤ u :=
    div_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i (hIs hi)) (hx i (hIs hi))) hc_pos.le
  have hv_nonneg : 0 ≤ v :=
    div_nonneg
      (Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hw i (Finset.sdiff_subset hi)) (hx i (Finset.sdiff_subset hi)))
      hc1_pos.le
  have hcu_add : c * u + (1 - c) * v = a := by
    have hcu : c * u = ∑ i ∈ I, w i * x i := mul_div_cancel₀ _ hc_pos.ne'
    have hcv : (1 - c) * v = ∑ i ∈ s \ I, w i * x i := mul_div_cancel₀ _ hc1_pos.ne'
    dsimp only [a]
    rw [← Finset.sum_sdiff hIs]
    linarith
  set δ : ℝ := u / a
  set δ' : ℝ := v / a
  have hδ_nonneg : 0 ≤ δ := div_nonneg hu_nonneg ha_pos.le
  have hδ'_nonneg : 0 ≤ δ' := div_nonneg hv_nonneg ha_pos.le
  have hu_eq : u = a * δ := by dsimp only [δ]; rw [mul_div_cancel₀ _ ha_pos.ne']
  have hv_eq : v = a * δ' := by dsimp only [δ']; rw [mul_div_cancel₀ _ ha_pos.ne']
  have hδ_le_β : δ ≤ β := by
    rw [div_le_iff₀ ha_pos]
    have hcu_le : c * u ≤ c * (β * a) := by
      calc
        c * u = ∑ i ∈ I, w i * x i := mul_div_cancel₀ _ hc_pos.ne'
        _ ≤ ∑ i ∈ I, w i * (β * a) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hI_le i hi) (hw i (hIs hi))
        _ = c * (β * a) := (Finset.sum_mul I w (β * a)).symm
    exact le_of_mul_le_mul_left (by simpa [mul_comm β a] using hcu_le) hc_pos
  have hscale_log : ∀ y : ℝ, 0 ≤ y →
      (a * y) * _root_.Real.log (a * y) =
        a * y * _root_.Real.log a + a * (y * _root_.Real.log y) := by
    intro y hy
    rcases hy.eq_or_lt with rfl | hy_pos
    · simp
    · rw [_root_.Real.log_mul ha_pos.ne' hy_pos.ne']
      ring
  have hcomb_eq : c * (u * _root_.Real.log u) + (1 - c) * (v * _root_.Real.log v) =
      a * _root_.Real.log a + c * a * (δ * _root_.Real.log δ) +
        a * (1 - c) * (δ' * _root_.Real.log δ') := by
    have hc_sum : c * δ + (1 - c) * δ' = 1 := by
      have h1 : a * (c * δ + (1 - c) * δ') = a * 1 := by
        calc
          a * (c * δ + (1 - c) * δ') = c * (a * δ) + (1 - c) * (a * δ') := by ring
          _ = c * u + (1 - c) * v := by rw [← hu_eq, ← hv_eq]
          _ = a * 1 := by rw [hcu_add, mul_one]
      exact mul_left_cancel₀ ha_pos.ne' h1
    rw [hu_eq, hv_eq, hscale_log δ hδ_nonneg, hscale_log δ' hδ'_nonneg]
    calc
      c * (a * δ * _root_.Real.log a + a * (δ * _root_.Real.log δ)) +
          (1 - c) * (a * δ' * _root_.Real.log a + a * (δ' * _root_.Real.log δ'))
          = (c * δ + (1 - c) * δ') * (a * _root_.Real.log a) +
              c * a * (δ * _root_.Real.log δ) + a * (1 - c) * (δ' * _root_.Real.log δ') := by ring
      _ = a * _root_.Real.log a + c * a * (δ * _root_.Real.log δ) +
            a * (1 - c) * (δ' * _root_.Real.log δ') := by
        rw [hc_sum, one_mul]
  have hδ'_sub : (1 - c) * (δ' - 1) = (1 - δ) * c := by
    have h1 : a * ((1 - c) * (δ' - 1)) = a * ((1 - δ) * c) := by
      calc
        a * ((1 - c) * (δ' - 1)) = (1 - c) * (a * δ') - (1 - c) * a := by ring
        _ = (1 - c) * v - (1 - c) * a := by rw [← hv_eq]
        _ = (a - c * u) - (1 - c) * a := by linarith [hcu_add]
        _ = (a - c * (a * δ)) - (1 - c) * a := by rw [← hu_eq]
        _ = a * ((1 - δ) * c) := by ring
    exact mul_left_cancel₀ ha_pos.ne' h1
  have hδ'_log : (1 - δ) * c ≤ (1 - c) * (δ' * _root_.Real.log δ') := by
    rw [← hδ'_sub]
    exact mul_le_mul_of_nonneg_left (_root_.Real.self_sub_one_le_mul_log hδ'_nonneg) hc1_pos.le
  have hanti := mul_log_add_one_sub_antiOn ⟨hδ_nonneg, hδ_le_β.trans hβ.le⟩
    ⟨hβ_nonneg, hβ.le⟩ hδ_le_β
  have hstep1 : a * _root_.Real.log a + (δ * _root_.Real.log δ + 1 - δ) * c * a ≤
      c * (u * _root_.Real.log u) + (1 - c) * (v * _root_.Real.log v) := by
    rw [hcomb_eq]
    have hmul_a := mul_le_mul_of_nonneg_left hδ'_log ha_pos.le
    nlinarith
  have hstep2 : (1 - β + β * _root_.Real.log β) * c * a ≤
      (δ * _root_.Real.log δ + 1 - δ) * c * a := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hc_pos.le) ha_pos.le
    linarith
  linarith

/-- Explicit numerical lower bound `3 / 5 ≤ 1 - 1 / 10 + (1 / 10) * log (1 / 10)`. -/
theorem three_fifths_le_one_sub_tenth_add_mul_log :
    (3 : ℝ) / 5 ≤ 1 - (1 / 10 : ℝ) + (1 / 10 : ℝ) * _root_.Real.log (1 / 10 : ℝ) := by
  have hexp1 : (5 : ℝ) / 2 ≤ _root_.Real.exp 1 := by
    have hsum := _root_.Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ] at hsum
    exact hsum
  have h10_lt : (10 : ℝ) < _root_.Real.exp 3 := by
    have hpow : ((5 : ℝ) / 2) ^ 3 ≤ _root_.Real.exp 1 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hexp1 3
    have hexp3 : _root_.Real.exp 1 ^ 3 = _root_.Real.exp 3 := by
      rw [← _root_.Real.exp_nat_mul]
      norm_num
    linarith [show (10 : ℝ) < ((5 : ℝ) / 2) ^ 3 by norm_num]
  have hlog10 : _root_.Real.log 10 ≤ 3 :=
    (_root_.Real.log_le_iff_le_exp (by norm_num)).mpr h10_lt.le
  have hlog_inv : _root_.Real.log (1 / 10 : ℝ) = -_root_.Real.log 10 := by
    rw [one_div, _root_.Real.log_inv]
  rw [hlog_inv]
  linarith

end Real

end JensenDefect

/-! ### Graph convex potentials, mean-entropy potentials, and bipartite shattering -/

namespace SimpleGraph

section SetPotentials

variable {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- Convex pair potential `(|A| * |B| / |V|^2) * f (G.edgeDensity A B)` of two vertex sets
`A, B`. -/
def setPairConvexPotential (f : ℝ → ℝ) (A B : Finset V) : ℝ :=
  ((#A * #B : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 * f (G.edgeDensity A B : ℝ)

/-- Definitional unfolding of `setPairConvexPotential`. -/
theorem setPairConvexPotential_def (f : ℝ → ℝ) (A B : Finset V) :
    setPairConvexPotential G f A B =
      ((#A * #B : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 * f (G.edgeDensity A B : ℝ) := by
  unfold setPairConvexPotential; rfl

/-- Mean-entropy pair term `(|A| * |B| / |V|^2) * d(A, B) * log d(A, B)` for `f(x) = x * log x`. -/
def setPairEntropyPotential (A B : Finset V) : ℝ :=
  setPairConvexPotential G (fun x ↦ x * _root_.Real.log x) A B

/-- Definitional unfolding of `setPairEntropyPotential`. -/
theorem setPairEntropyPotential_def (A B : Finset V) :
    setPairEntropyPotential G A B =
      setPairConvexPotential G (fun x ↦ x * _root_.Real.log x) A B := by
  unfold setPairEntropyPotential; rfl

/-- Symmetry of `setPairConvexPotential` in `(A, B)`. -/
theorem setPairConvexPotential_comm (f : ℝ → ℝ) (A B : Finset V) :
    setPairConvexPotential G f A B = setPairConvexPotential G f B A := by
  simp only [setPairConvexPotential_def, mul_comm #A #B, G.edgeDensity_comm A B]

/-- Every pair term `setPairEntropyPotential G A B` is nonpositive since `0 ≤ d(A, B) ≤ 1`. -/
theorem setPairEntropyPotential_nonpos (A B : Finset V) :
    setPairEntropyPotential G A B ≤ 0 := by
  rw [setPairEntropyPotential_def, setPairConvexPotential_def]
  have hd0 : (0 : ℝ) ≤ (G.edgeDensity A B : ℝ) := by exact_mod_cast G.edgeDensity_nonneg A B
  have hd1 : (G.edgeDensity A B : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one A B
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (_root_.Real.mul_log_nonpos hd0 hd1)

/-- The pair convex potential vanishes when the left vertex set is empty. -/
@[simp] theorem setPairConvexPotential_empty_left (f : ℝ → ℝ) (B : Finset V) :
    setPairConvexPotential G f ∅ B = 0 := by
  simp [setPairConvexPotential_def]

/-- The pair convex potential vanishes when the right vertex set is empty. -/
@[simp] theorem setPairConvexPotential_empty_right (f : ℝ → ℝ) (A : Finset V) :
    setPairConvexPotential G f A ∅ = 0 := by
  simp [setPairConvexPotential_def]

/-- The pair entropy potential vanishes when the left vertex set is empty. -/
@[simp] theorem setPairEntropyPotential_empty_left (B : Finset V) :
    setPairEntropyPotential G ∅ B = 0 := by
  simp [setPairEntropyPotential_def]

/-- The pair entropy potential vanishes when the right vertex set is empty. -/
@[simp] theorem setPairEntropyPotential_empty_right (A : Finset V) :
    setPairEntropyPotential G A ∅ = 0 := by
  simp [setPairEntropyPotential_def]

/-- Global self-interedge count `#(G.interedges univ univ) = 2 * #G.edgeFinset`. -/
theorem card_interedges_univ_univ :
    #(G.interedges Finset.univ Finset.univ) = 2 * #G.edgeFinset := by
  classical
  have hbij : #(Finset.univ : Finset G.Dart) = #(G.interedges Finset.univ Finset.univ) :=
    Finset.card_bij (fun (d : G.Dart) _ ↦ d.toProd)
      (fun d _ ↦ by
        rw [G.interedges_def, Finset.mem_filter]
        exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, d.adj⟩)
      (fun d₁ _ d₂ _ h ↦ _root_.SimpleGraph.Dart.ext d₁ d₂ h)
      (fun ⟨u, v⟩ h ↦ by
        rw [G.interedges_def, Finset.mem_filter] at h
        exact ⟨⟨(u, v), h.2⟩, Finset.mem_univ _, rfl⟩)
  rw [← hbij, Finset.card_univ, G.dart_card_eq_twice_card_edges]

end SetPotentials

section Shattering

variable {V : Type*} [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- Subpartitions `PA` of `A` and `PB` of `B` form an `$(\alpha, c, t)$-shattering` of `(A, B)` in
`G` if `#PA.parts ≤ t`, `#PB.parts ≤ t`, and the pairs `(A', B')` with `d(A', B') < α` cover at
least a `c`-fraction of `|A| * |B|`. -/
def IsPairShattering (α c : ℝ) (t : ℕ) {A B : Finset V}
    (PA : Finpartition A) (PB : Finpartition B) : Prop :=
  #PA.parts ≤ t ∧
    #PB.parts ≤ t ∧
    c * ((#A * #B : ℕ) : ℝ) ≤
      ∑ p ∈ (PA.parts ×ˢ PB.parts).filter (fun p ↦ (G.edgeDensity p.1 p.2 : ℝ) < α),
        ((#p.1 * #p.2 : ℕ) : ℝ)

/-- Definitional unfolding of `IsPairShattering`. -/
theorem isPairShattering_def (α c : ℝ) (t : ℕ) {A B : Finset V}
    (PA : Finpartition A) (PB : Finpartition B) :
    IsPairShattering G α c t PA PB =
      (#PA.parts ≤ t ∧
        #PB.parts ≤ t ∧
        c * ((#A * #B : ℕ) : ℝ) ≤
          ∑ p ∈ (PA.parts ×ˢ PB.parts).filter (fun p ↦ (G.edgeDensity p.1 p.2 : ℝ) < α),
            ((#p.1 * #p.2 : ℕ) : ℝ)) := by
  unfold IsPairShattering; rfl

/-- A pair `(A, B)` of vertex subsets is `$(\alpha, c, t)$-shattered` if there exist partitions
`PA : Finpartition A` and `PB : Finpartition B` forming an `IsPairShattering`. -/
def IsShatteredPair (α c : ℝ) (t : ℕ) (A B : Finset V) : Prop :=
  ∃ (PA : Finpartition A) (PB : Finpartition B), IsPairShattering G α c t PA PB

/-- Definitional unfolding of `IsShatteredPair`. -/
theorem isShatteredPair_def (α c : ℝ) (t : ℕ) (A B : Finset V) :
    IsShatteredPair G α c t A B =
      ∃ (PA : Finpartition A) (PB : Finpartition B), IsPairShattering G α c t PA PB := by
  unfold IsShatteredPair; rfl

/-- Symmetry of `IsPairShattering`. -/
theorem IsPairShattering.symm {α c : ℝ} {t : ℕ} {A B : Finset V}
    {PA : Finpartition A} {PB : Finpartition B}
    (h : IsPairShattering G α c t PA PB) :
    IsPairShattering G α c t PB PA := by
  rcases h with ⟨hA, hB, hsum⟩
  refine ⟨hB, hA, ?_⟩
  rw [mul_comm #B #A]
  refine hsum.trans_eq ?_
  refine Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun q hq ↦ ⟨q.swap, ?_, Prod.swap_swap q⟩)
    (fun _ _ ↦ by simp [mul_comm])
  · rcases Finset.mem_filter.mp hp with ⟨hp_prod, hd⟩
    rcases Finset.mem_product.mp hp_prod with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩,
      by simpa [G.edgeDensity_comm p.2 p.1] using hd⟩
  · rcases Finset.mem_filter.mp hq with ⟨hq_prod, hd⟩
    rcases Finset.mem_product.mp hq_prod with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩,
      by simpa [G.edgeDensity_comm q.2 q.1] using hd⟩

/-- Symmetry of `IsShatteredPair`. -/
theorem IsShatteredPair.symm {α c : ℝ} {t : ℕ} {A B : Finset V}
    (h : IsShatteredPair G α c t A B) :
    IsShatteredPair G α c t B A := by
  rcases h with ⟨PA, PB, hP⟩
  exact ⟨PB, PA, IsPairShattering.symm G hP⟩

/-- Parameter monotonicity of `IsPairShattering`. -/
theorem IsPairShattering.mono {α₁ α₂ c₁ c₂ : ℝ} {t₁ t₂ : ℕ} {A B : Finset V}
    {PA : Finpartition A} {PB : Finpartition B}
    (hα : α₁ ≤ α₂) (hc : c₂ ≤ c₁) (ht : t₁ ≤ t₂)
    (h : IsPairShattering G α₁ c₁ t₁ PA PB) :
    IsPairShattering G α₂ c₂ t₂ PA PB := by
  rcases h with ⟨hA, hB, hsum⟩
  refine ⟨hA.trans ht, hB.trans ht, ?_⟩
  have hle1 : c₂ * ((#A * #B : ℕ) : ℝ) ≤ c₁ * ((#A * #B : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  refine hle1.trans
    (hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity))
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp_prod, hd⟩
  exact Finset.mem_filter.mpr ⟨hp_prod, hd.trans_le hα⟩

/-- Parameter monotonicity of `IsShatteredPair`. -/
theorem IsShatteredPair.mono {α₁ α₂ c₁ c₂ : ℝ} {t₁ t₂ : ℕ} {A B : Finset V}
    (hα : α₁ ≤ α₂) (hc : c₂ ≤ c₁) (ht : t₁ ≤ t₂)
    (h : IsShatteredPair G α₁ c₁ t₁ A B) :
    IsShatteredPair G α₂ c₂ t₂ A B := by
  rcases h with ⟨PA, PB, hP⟩
  exact ⟨PA, PB, IsPairShattering.mono G hα hc ht hP⟩

private theorem subpartition_weights_sum_and_mean {A B : Finset V}
    (PA : Finpartition A) (PB : Finpartition B) (hAB : #A * #B ≠ 0) :
    let s := PA.parts ×ˢ PB.parts
    let w (p : Finset V × Finset V) : ℝ := ((#p.1 * #p.2 : ℕ) : ℝ) / ((#A * #B : ℕ) : ℝ)
    (∑ p ∈ s, w p = 1) ∧
      (∑ p ∈ s, w p * (G.edgeDensity p.1 p.2 : ℝ) = (G.edgeDensity A B : ℝ)) := by
  intro s w
  have hAB_pos : (0 : ℝ) < ((#A * #B : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hAB
  have hsum_card : ∑ p ∈ s, #p.1 * #p.2 = #A * #B := by
    calc
      ∑ p ∈ s, #p.1 * #p.2 = ∑ a ∈ PA.parts, ∑ b ∈ PB.parts, #a * #b :=
        Finset.sum_product PA.parts PB.parts _
      _ = ∑ a ∈ PA.parts, #a * ∑ b ∈ PB.parts, #b :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum PB.parts _ #a).symm
      _ = (∑ a ∈ PA.parts, #a) * ∑ b ∈ PB.parts, #b :=
        (Finset.sum_mul PA.parts _ _).symm
      _ = #A * #B := by rw [PA.sum_card_parts, PB.sum_card_parts]
  refine ⟨?_, ?_⟩
  · dsimp only [w]
    rw [← Finset.sum_div]
    have hcast : (∑ p ∈ s, ((#p.1 * #p.2 : ℕ) : ℝ)) = ((#A * #B : ℕ) : ℝ) := by
      exact_mod_cast hsum_card
    rw [hcast, div_self hAB_pos.ne']
  · have hinter := Rel.card_interedges_finpartition G.Adj PA PB
    have hterm : ∀ p ∈ s,
        w p * (G.edgeDensity p.1 p.2 : ℝ) =
          (#(G.interedges p.1 p.2) : ℝ) / ((#A * #B : ℕ) : ℝ) := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hc1 : #p.1 ≠ 0 := Finset.card_ne_zero.mpr (PA.nonempty_of_mem_parts hp1)
      have hc2 : #p.2 ≠ 0 := Finset.card_ne_zero.mpr (PB.nonempty_of_mem_parts hp2)
      have hprod_ne : (#p.1 : ℝ) * (#p.2 : ℝ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hc1) (Nat.cast_ne_zero.mpr hc2)
      dsimp only [w]
      simp only [_root_.SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
        Nat.cast_mul]
      exact div_mul_div_cancel₀' hprod_ne _ _
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    simp only [_root_.SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
      Nat.cast_mul]
    congr 1
    exact_mod_cast hinter.symm

end Shattering

section PartitionPotentials

variable {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- Convex pair potential `∑_{A' ∈ PA} ∑_{B' ∈ PB} f(A', B')` across two subpartitions. -/
def pairConvexPotential (f : ℝ → ℝ) {A B : Finset V}
    (PA : Finpartition A) (PB : Finpartition B) : ℝ :=
  ∑ A' ∈ PA.parts, ∑ B' ∈ PB.parts, setPairConvexPotential G f A' B'

/-- Definitional unfolding of `pairConvexPotential`. -/
theorem pairConvexPotential_def (f : ℝ → ℝ) {A B : Finset V}
    (PA : Finpartition A) (PB : Finpartition B) :
    pairConvexPotential G f PA PB =
      ∑ A' ∈ PA.parts, ∑ B' ∈ PB.parts, setPairConvexPotential G f A' B' := by
  unfold pairConvexPotential; rfl

/-- Convex partition potential `f(P) = f(P, P)` of a vertex partition `P` of `V`. -/
def partitionConvexPotential (f : ℝ → ℝ) (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  pairConvexPotential G f P P

/-- Definitional unfolding of `partitionConvexPotential`. -/
theorem partitionConvexPotential_def (f : ℝ → ℝ) (P : Finpartition (Finset.univ : Finset V)) :
    partitionConvexPotential G f P = pairConvexPotential G f P P := by
  unfold partitionConvexPotential; rfl

/-- Mean-entropy pair potential across subpartitions `PA` of `A` and `PB` of `B`. -/
def pairEntropyPotential {A B : Finset V} (PA : Finpartition A) (PB : Finpartition B) : ℝ :=
  pairConvexPotential G (fun x ↦ x * _root_.Real.log x) PA PB

/-- Definitional unfolding of `pairEntropyPotential`. -/
theorem pairEntropyPotential_def {A B : Finset V} (PA : Finpartition A) (PB : Finpartition B) :
    pairEntropyPotential G PA PB =
      pairConvexPotential G (fun x ↦ x * _root_.Real.log x) PA PB := by
  unfold pairEntropyPotential; rfl

/-- Mean-entropy potential `f(P)` of a vertex partition `P` of `V` for `f(x) = x * log x`. -/
def partitionEntropyPotential (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  partitionConvexPotential G (fun x ↦ x * _root_.Real.log x) P

/-- Definitional unfolding of `partitionEntropyPotential`. -/
theorem partitionEntropyPotential_def (P : Finpartition (Finset.univ : Finset V)) :
    partitionEntropyPotential G P =
      partitionConvexPotential G (fun x ↦ x * _root_.Real.log x) P := by
  unfold partitionEntropyPotential; rfl

/-- Symmetry of `pairConvexPotential` in `(PA, PB)`. -/
theorem pairConvexPotential_comm (f : ℝ → ℝ) {A B : Finset V}
    (PA : Finpartition A) (PB : Finpartition B) :
    pairConvexPotential G f PA PB = pairConvexPotential G f PB PA := by
  rw [pairConvexPotential_def, pairConvexPotential_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun B' _ ↦ Finset.sum_congr rfl fun A' _ ↦
    setPairConvexPotential_comm G f A' B'

/-- For every graph `G` and every partition `P` of `V`, the mean-entropy potential
`partitionEntropyPotential G P` is nonpositive. -/
theorem partitionEntropyPotential_nonpos (P : Finpartition (Finset.univ : Finset V)) :
    partitionEntropyPotential G P ≤ 0 := by
  rw [partitionEntropyPotential_def, partitionConvexPotential_def, pairConvexPotential_def]
  exact Finset.sum_nonpos fun A' _ ↦ Finset.sum_nonpos fun B' _ ↦
    setPairEntropyPotential_nonpos G A' B'

/-- The pair convex potential vanishes on a partition of the empty set on the left. -/
@[simp] theorem pairConvexPotential_empty_left (f : ℝ → ℝ) {B : Finset V}
    (PA : Finpartition (∅ : Finset V)) (PB : Finpartition B) :
    pairConvexPotential G f PA PB = 0 := by
  have hp : PA.parts = ∅ := PA.parts_eq_empty_iff.mpr rfl
  simp [pairConvexPotential_def, hp]

/-- The pair convex potential vanishes on a partition of the empty set on the right. -/
@[simp] theorem pairConvexPotential_empty_right (f : ℝ → ℝ) {A : Finset V}
    (PA : Finpartition A) (PB : Finpartition (∅ : Finset V)) :
    pairConvexPotential G f PA PB = 0 := by
  have hp : PB.parts = ∅ := PB.parts_eq_empty_iff.mpr rfl
  simp [pairConvexPotential_def, hp]

/-- The pair entropy potential vanishes on a partition of the empty set on the left. -/
@[simp] theorem pairEntropyPotential_empty_left {B : Finset V}
    (PA : Finpartition (∅ : Finset V)) (PB : Finpartition B) :
    pairEntropyPotential G PA PB = 0 := by
  simp [pairEntropyPotential_def]

/-- The pair entropy potential vanishes on a partition of the empty set on the right. -/
@[simp] theorem pairEntropyPotential_empty_right {A : Finset V}
    (PA : Finpartition A) (PB : Finpartition (∅ : Finset V)) :
    pairEntropyPotential G PA PB = 0 := by
  simp [pairEntropyPotential_def]

/-- **Subpartition Jensen monotonicity (`f(A, B) ≤ f(PA, PB)`)**: for any function `f` convex on
`[0, ∞)` and any subpartitions `PA` of `A` and `PB` of `B`,
`setPairConvexPotential G f A B ≤ pairConvexPotential G f PA PB`. -/
theorem setPairConvexPotential_le_pairConvexPotential {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) f) {A B : Finset V}
    (PA : Finpartition A) (PB : Finpartition B) :
    setPairConvexPotential G f A B ≤ pairConvexPotential G f PA PB := by
  by_cases hAB : #A * #B = 0
  · rcases Nat.mul_eq_zero.mp hAB with hA0 | hB0
    · have hA_emp : A = ∅ := Finset.card_eq_zero.mp hA0
      subst hA_emp
      simp
    · have hB_emp : B = ∅ := Finset.card_eq_zero.mp hB0
      subst hB_emp
      simp
  · have hAB_pos : (0 : ℝ) < ((#A * #B : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hAB
    obtain ⟨hw_sum, hw_mean⟩ := subpartition_weights_sum_and_mean G PA PB hAB
    let s := PA.parts ×ˢ PB.parts
    let w (p : Finset V × Finset V) : ℝ := ((#p.1 * #p.2 : ℕ) : ℝ) / ((#A * #B : ℕ) : ℝ)
    let x (p : Finset V × Finset V) : ℝ := (G.edgeDensity p.1 p.2 : ℝ)
    have hj := hf.map_sum_le (t := s) (w := w) (p := x)
      (fun _ _ ↦ by positivity) hw_sum
      (fun p _ ↦ Set.mem_Ici.mpr (Rat.cast_nonneg.mpr (G.edgeDensity_nonneg p.1 p.2)))
    have hsmul : ∑ p ∈ s, w p • x p = (G.edgeDensity A B : ℝ) := by
      simpa only [smul_eq_mul] using hw_mean
    rw [hsmul] at hj
    have hscale := mul_le_mul_of_nonneg_left hj
      (show (0 : ℝ) ≤ ((#A * #B : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 by positivity)
    rw [setPairConvexPotential_def, pairConvexPotential_def, ← Finset.sum_product']
    refine hscale.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [s, w, x, setPairConvexPotential]
    rw [smul_eq_mul]
    calc
      ((#A * #B : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 *
          (((#p.1 * #p.2 : ℕ) : ℝ) / ((#A * #B : ℕ) : ℝ) * f (G.edgeDensity p.1 p.2 : ℝ))
          = (((#A * #B : ℕ) : ℝ) / ((#A * #B : ℕ) : ℝ)) *
              (((#p.1 * #p.2 : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 *
                f (G.edgeDensity p.1 p.2 : ℝ)) := by ring
      _ = ((#p.1 * #p.2 : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 *
            f (G.edgeDensity p.1 p.2 : ℝ) := by rw [div_self hAB_pos.ne', one_mul]

/-- **Global partition lower bound (`f(d) ≤ f(P)`)**: on any nonempty vertex type `V`, for every
function `f` convex on `[0, ∞)` and every partition `P` of `V`,
`f (G.edgeDensity univ univ) ≤ partitionConvexPotential G f P`. -/
theorem map_edgeDensity_univ_le_partitionConvexPotential [Nonempty V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) f) (P : Finpartition (Finset.univ : Finset V)) :
    f (G.edgeDensity Finset.univ Finset.univ : ℝ) ≤ partitionConvexPotential G f P := by
  have hle := setPairConvexPotential_le_pairConvexPotential G hf P P
  rw [partitionConvexPotential_def]
  refine (le_of_eq ?_).trans hle
  rw [setPairConvexPotential_def, Finset.card_univ]
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq : (((Fintype.card V * Fintype.card V : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2) = 1 := by
    push_cast
    rw [← sq, div_self (pow_ne_zero 2 hne)]
  rw [hsq, one_mul]

/-- Sharpness of `[Nonempty V]` in `map_edgeDensity_univ_le_partitionConvexPotential`: on
`Fin 0` with the constant convex function `f = const ℝ 1`, `partitionConvexPotential G f ⊥ = 0`
while `f (G.edgeDensity univ univ) = 1`. -/
theorem exists_empty_partitionConvexPotential_lt :
    let G : _root_.SimpleGraph (Fin 0) := ⊥
    let f : ℝ → ℝ := Function.const ℝ 1
    ConvexOn ℝ (Set.Ici (0 : ℝ)) f ∧
      partitionConvexPotential G f ⊥ < f (G.edgeDensity Finset.univ Finset.univ : ℝ) := by
  refine ⟨convexOn_const 1 (convex_Ici 0), ?_⟩
  have hemp : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).parts = ∅ :=
    Finpartition.parts_eq_empty_iff.mpr Finset.univ_eq_empty
  simp [partitionConvexPotential_def, pairConvexPotential_def, hemp]

/-- Exact blockwise telescope identity for `partitionConvexPotential G f (P.bind QA) -
partitionConvexPotential G f P`. -/
theorem partitionConvexPotential_bind_sub_eq (f : ℝ → ℝ)
    (P : Finpartition (Finset.univ : Finset V))
    (QA : ∀ A ∈ P.parts, Finpartition A) :
    partitionConvexPotential G f (P.bind QA) - partitionConvexPotential G f P =
      ∑ A ∈ P.parts.attach, ∑ B ∈ P.parts.attach,
        (pairConvexPotential G f (QA A.1 A.2) (QA B.1 B.2) -
          setPairConvexPotential G f A.1 B.1) := by
  have hbind : partitionConvexPotential G f (P.bind QA) =
      ∑ A ∈ P.parts.attach, ∑ B ∈ P.parts.attach,
        pairConvexPotential G f (QA A.1 A.2) (QA B.1 B.2) := by
    rw [partitionConvexPotential_def, pairConvexPotential_def, Finpartition.bind_parts]
    have hdisj : ∀ x ∈ P.parts.attach, ∀ y ∈ P.parts.attach, x ≠ y →
        Disjoint (QA x.1 x.2).parts (QA y.1 y.2).parts := by
      intro x _ y _ hxy
      rw [Finset.disjoint_left]
      intro u hux huy
      have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      exact (QA x.1 x.2).ne_bot hux
        (disjoint_self.mp
          ((P.disjoint x.2 y.2 hne).mono ((QA x.1 x.2).le hux) ((QA y.1 y.2).le huy)))
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hinner : ∀ A' ∈ (QA A.1 A.2).parts,
        (∑ B' ∈ P.parts.attach.biUnion (fun B ↦ (QA B.1 B.2).parts),
          setPairConvexPotential G f A' B') =
        ∑ B ∈ P.parts.attach, ∑ B' ∈ (QA B.1 B.2).parts,
          setPairConvexPotential G f A' B' := fun _ _ ↦ Finset.sum_biUnion hdisj
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    rfl
  have hbase : partitionConvexPotential G f P =
      ∑ A ∈ P.parts.attach, ∑ B ∈ P.parts.attach, setPairConvexPotential G f A.1 B.1 := by
    rw [partitionConvexPotential_def, pairConvexPotential_def, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.sum_attach]
  rw [hbind, hbase, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_sub_distrib]

/-- **Refinement monotonicity (`P' ≤ P → f(P) ≤ f(P')`)**: refining a vertex partition `P` never
decreases `partitionConvexPotential G f` for any convex function `f` on `[0, ∞)`. -/
theorem partitionConvexPotential_mono_of_le {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) f)
    {P P' : Finpartition (Finset.univ : Finset V)} (h : P' ≤ P) :
    partitionConvexPotential G f P ≤ partitionConvexPotential G f P' := by
  let QA (A : Finset V) (hA : A ∈ P.parts) : Finpartition A := P'.restrict (P.le hA)
  have hbind_eq : P.bind QA = P' := by
    refine le_antisymm ?_ ?_
    · intro b hb
      rcases Finpartition.mem_bind.mp hb with ⟨A, hA, hbA⟩
      dsimp only [QA] at hbA
      rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hbA
      rcases hbA with ⟨_, c, hcP', rfl⟩
      exact ⟨c, hcP', inf_le_left⟩
    · intro c hcP'
      obtain ⟨A, hA, hcA⟩ := h hcP'
      refine ⟨c, Finpartition.mem_bind.mpr ⟨A, hA, ?_⟩, le_rfl⟩
      dsimp only [QA]
      rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
      exact ⟨P'.ne_bot hcP', c, hcP', inf_eq_left.mpr hcA⟩
  rw [← hbind_eq]
  have hdiff := partitionConvexPotential_bind_sub_eq G f P QA
  have hnonneg : 0 ≤ ∑ A ∈ P.parts.attach, ∑ B ∈ P.parts.attach,
      (pairConvexPotential G f (QA A.1 A.2) (QA B.1 B.2) -
        setPairConvexPotential G f A.1 B.1) :=
    Finset.sum_nonneg fun A _ ↦ Finset.sum_nonneg fun B _ ↦
      sub_nonneg.mpr (setPairConvexPotential_le_pairConvexPotential G hf _ _)
  linarith

/-- **Quantitative shattering mean-entropy increment (`3 / 5` constant)**: if
`10 * α ≤ G.edgeDensity A B` and `(PA, PB)` is an `$(\alpha, c, t)$-shattering` of `(A, B)`, then
`setPairEntropyPotential G A B + (3 * c / 5) * #(G.interedges A B) / |V|^2 ≤
pairEntropyPotential G PA PB`. -/
theorem pairEntropyPotential_ge_add_three_fifths_of_isPairShattering {α c : ℝ} {t : ℕ}
    {A B : Finset V} {PA : Finpartition A} {PB : Finpartition B}
    (hd : 10 * α ≤ (G.edgeDensity A B : ℝ))
    (hshat : IsPairShattering G α c t PA PB) :
    setPairEntropyPotential G A B +
        (3 * c / 5) * (#(G.interedges A B) : ℝ) / (Fintype.card V : ℝ) ^ 2 ≤
      pairEntropyPotential G PA PB := by
  by_cases hAB : #A * #B = 0
  · have hinter0 : #(G.interedges A B) = 0 :=
      Nat.eq_zero_of_le_zero ((G.card_interedges_le_mul A B).trans_eq hAB)
    have hbase := setPairConvexPotential_le_pairConvexPotential G _root_.Real.convexOn_mul_log PA PB
    rw [setPairEntropyPotential_def, pairEntropyPotential_def, hinter0]
    simpa using hbase
  rcases le_or_gt c 0 with hc_nonpos | hc_pos
  · have hbase := setPairConvexPotential_le_pairConvexPotential G _root_.Real.convexOn_mul_log PA PB
    have hterm_nonpos :
        (3 * c / 5) * (#(G.interedges A B) : ℝ) / (Fintype.card V : ℝ) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)) (sq_nonneg _)
    rw [setPairEntropyPotential_def, pairEntropyPotential_def]
    linarith
  by_cases hα_pos : 0 < α
  · have hAB_pos : (0 : ℝ) < ((#A * #B : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hAB
    obtain ⟨hw_sum, ha_eq⟩ := subpartition_weights_sum_and_mean G PA PB hAB
    let s := PA.parts ×ˢ PB.parts
    let I := s.filter fun p ↦ (G.edgeDensity p.1 p.2 : ℝ) < α
    let w (p : Finset V × Finset V) : ℝ := ((#p.1 * #p.2 : ℕ) : ℝ) / ((#A * #B : ℕ) : ℝ)
    let x (p : Finset V × Finset V) : ℝ := (G.edgeDensity p.1 p.2 : ℝ)
    have hI_le : ∀ p ∈ I, x p ≤ (1 / 10 : ℝ) * ∑ q ∈ s, w q * x q := by
      intro p hp
      have hlt : x p < α := (Finset.mem_filter.mp hp).2
      rw [ha_eq]
      linarith
    have hdef := PaperLib.Real.sum_mul_mul_log_ge_add_defect (Finset.filter_subset _ s)
      (fun _ _ ↦ by positivity)
      (fun p _ ↦ Rat.cast_nonneg.mpr (G.edgeDensity_nonneg p.1 p.2))
      hw_sum (by norm_num : (1 / 10 : ℝ) < 1) hI_le
    rw [show ∑ i ∈ s, w i * x i = (G.edgeDensity A B : ℝ) from ha_eq] at hdef
    have hc_le_w : c ≤ ∑ p ∈ I, w p := by
      dsimp only [w]
      rw [← Finset.sum_div, le_div_iff₀ hAB_pos]
      exact hshat.2.2
    have hd_nonneg : (0 : ℝ) ≤ (G.edgeDensity A B : ℝ) := by
      exact_mod_cast G.edgeDensity_nonneg A B
    have h10 := PaperLib.Real.three_fifths_le_one_sub_tenth_add_mul_log
    have hstep : (G.edgeDensity A B : ℝ) * _root_.Real.log (G.edgeDensity A B : ℝ) +
        (3 / 5 : ℝ) * c * (G.edgeDensity A B : ℝ) ≤
        ∑ p ∈ s, w p * (x p * _root_.Real.log (x p)) := by
      have h1 : (3 / 5 : ℝ) * c ≤
          (1 - (1 / 10 : ℝ) + (1 / 10 : ℝ) * _root_.Real.log (1 / 10 : ℝ)) * ∑ p ∈ I, w p :=
        mul_le_mul h10 hc_le_w hc_pos.le (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 hd_nonneg
      linarith
    have hscale := mul_le_mul_of_nonneg_left hstep
      (show (0 : ℝ) ≤ ((#A * #B : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 by positivity)
    have hprod_d : ((#A * #B : ℕ) : ℝ) * (G.edgeDensity A B : ℝ) =
        (#(G.interedges A B) : ℝ) := by
      have hAB_ne : (#A : ℝ) * (#B : ℝ) ≠ 0 := by exact_mod_cast hAB
      simp only [_root_.SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
        Nat.cast_mul]
      exact mul_div_cancel₀ _ hAB_ne
    have hlhs : ((#A * #B : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 *
        ((G.edgeDensity A B : ℝ) * _root_.Real.log (G.edgeDensity A B : ℝ) +
          (3 / 5 : ℝ) * c * (G.edgeDensity A B : ℝ)) =
        setPairEntropyPotential G A B +
          (3 * c / 5) * (#(G.interedges A B) : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
      rw [setPairEntropyPotential_def, setPairConvexPotential_def]
      calc
        ((#A * #B : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 *
            ((G.edgeDensity A B : ℝ) * _root_.Real.log (G.edgeDensity A B : ℝ) +
              (3 / 5 : ℝ) * c * (G.edgeDensity A B : ℝ))
            = ((#A * #B : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 *
                ((G.edgeDensity A B : ℝ) * _root_.Real.log (G.edgeDensity A B : ℝ)) +
              (3 * c / 5) * (((#A * #B : ℕ) : ℝ) * (G.edgeDensity A B : ℝ)) /
                (Fintype.card V : ℝ) ^ 2 := by ring
        _ = ((#A * #B : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 *
                ((G.edgeDensity A B : ℝ) * _root_.Real.log (G.edgeDensity A B : ℝ)) +
              (3 * c / 5) * (#(G.interedges A B) : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
          rw [hprod_d]
    have hrhs : ((#A * #B : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 *
        (∑ p ∈ s, w p * (x p * _root_.Real.log (x p))) = pairEntropyPotential G PA PB := by
      rw [pairEntropyPotential_def, pairConvexPotential_def, ← Finset.sum_product', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [s, w, x, setPairConvexPotential]
      calc
        ((#A * #B : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 *
            (((#p.1 * #p.2 : ℕ) : ℝ) / ((#A * #B : ℕ) : ℝ) *
              ((G.edgeDensity p.1 p.2 : ℝ) * _root_.Real.log (G.edgeDensity p.1 p.2 : ℝ)))
            = (((#A * #B : ℕ) : ℝ) / ((#A * #B : ℕ) : ℝ)) *
                (((#p.1 * #p.2 : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 *
                  ((G.edgeDensity p.1 p.2 : ℝ) * _root_.Real.log (G.edgeDensity p.1 p.2 : ℝ))) :=
          by ring
        _ = ((#p.1 * #p.2 : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ 2 *
              ((G.edgeDensity p.1 p.2 : ℝ) * _root_.Real.log (G.edgeDensity p.1 p.2 : ℝ)) := by
          rw [div_self hAB_pos.ne', one_mul]
    linarith
  · exfalso
    have hemp : (PA.parts ×ˢ PB.parts).filter
        (fun p ↦ (G.edgeDensity p.1 p.2 : ℝ) < α) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _
      have hd0 : (0 : ℝ) ≤ (G.edgeDensity p.1 p.2 : ℝ) := by
        exact_mod_cast G.edgeDensity_nonneg p.1 p.2
      linarith
    have hsum0 : c * ((#A * #B : ℕ) : ℝ) ≤ 0 := by
      have h3 := hshat.2.2
      rw [hemp, Finset.sum_empty] at h3
      exact h3
    have hAB_pos : (0 : ℝ) < ((#A * #B : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hAB
    have hpos : 0 < c * ((#A * #B : ℕ) : ℝ) := mul_pos hc_pos hAB_pos
    linarith

/-- **Quantitative shattering mean-entropy increment (`1 / 2` constant)**: weaker `(c / 2)`
corollary of `pairEntropyPotential_ge_add_three_fifths_of_isPairShattering`. -/
theorem pairEntropyPotential_ge_add_half_of_isPairShattering {α c : ℝ} {t : ℕ}
    {A B : Finset V} {PA : Finpartition A} {PB : Finpartition B}
    (hc : 0 ≤ c)
    (hd : 10 * α ≤ (G.edgeDensity A B : ℝ))
    (hshat : IsPairShattering G α c t PA PB) :
    setPairEntropyPotential G A B +
        (c / 2) * (#(G.interedges A B) : ℝ) / (Fintype.card V : ℝ) ^ 2 ≤
      pairEntropyPotential G PA PB := by
  have h35 := pairEntropyPotential_ge_add_three_fifths_of_isPairShattering G hd hshat
  have hle : (c / 2) * (#(G.interedges A B) : ℝ) / (Fintype.card V : ℝ) ^ 2 ≤
      (3 * c / 5) * (#(G.interedges A B) : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  linarith

end PartitionPotentials

end SimpleGraph

/-! ### Nearly-uniform `Finpartition` chunking -/

namespace Finpartition

section Chunking

variable {α : Type*} [DecidableEq α]

/-- Quotient-bucket partition of `A : Finset α` into pieces of size `r` (`1 ≤ r`) plus at most one
remainder piece of size `< r`. -/
@[expose] noncomputable def chunkFinpartition (A : Finset α) (r : ℕ) : _root_.Finpartition A :=
  let e : A ≃ Fin #A := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let idx (x : α) : ℕ := if hx : x ∈ A then (e ⟨x, hx⟩).1 / r else 0
  @_root_.Finpartition.ofSetSetoid α _ (Setoid.ker idx) A
    (fun x y ↦ inferInstanceAs (Decidable (idx x = idx y)))

/-- Structural properties of `chunkFinpartition A r`: every part has size `≤ r`, there are at most
`#A / r + 1` parts, and the total number of elements in parts of size `< r` is at most `#A % r < r`.
-/
theorem chunkFinpartition_spec (A : Finset α) {r : ℕ} (hr : 1 ≤ r) :
    (∀ B ∈ (chunkFinpartition A r).parts, #B ≤ r) ∧
      #(chunkFinpartition A r).parts ≤ #A / r + 1 ∧
      (∑ B ∈ (chunkFinpartition A r).parts.filter (fun B ↦ #B < r), #B) ≤ #A % r := by
  let e : A ≃ Fin #A := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let idx (x : α) : ℕ := if hx : x ∈ A then (e ⟨x, hx⟩).1 / r else 0
  let fib (q : ℕ) : Finset α := {b ∈ A | idx b = q}
  have hparts_eq : (chunkFinpartition A r).parts = A.image fun a ↦ fib (idx a) := by
    unfold chunkFinpartition
    rw [_root_.Finpartition.ofSetSetoid_parts]
    refine Finset.image_congr fun a _ ↦ ?_
    ext b
    simp only [fib, Finset.mem_filter]
    exact and_congr_right fun _ ↦ eq_comm
  have hfib_le : ∀ q : ℕ, #(fib q) ≤ r := by
    intro q
    let rem (b : fib q) : Fin r := ⟨(e ⟨b.1, (Finset.mem_filter.mp b.2).1⟩).1 % r,
      Nat.mod_lt _ hr⟩
    have hrem_inj : Function.Injective rem := by
      intro b₁ b₂ h
      have hm : (e ⟨b₁.1, (Finset.mem_filter.mp b₁.2).1⟩).1 % r =
          (e ⟨b₂.1, (Finset.mem_filter.mp b₂.2).1⟩).1 % r := Fin.mk.inj h
      have hq₁ : idx b₁.1 = q := (Finset.mem_filter.mp b₁.2).2
      have hq₂ : idx b₂.1 = q := (Finset.mem_filter.mp b₂.2).2
      simp only [idx, (Finset.mem_filter.mp b₁.2).1, (Finset.mem_filter.mp b₂.2).1,
        ↓reduceDIte] at hq₁ hq₂
      have heq_val : (e ⟨b₁.1, (Finset.mem_filter.mp b₁.2).1⟩).1 =
          (e ⟨b₂.1, (Finset.mem_filter.mp b₂.2).1⟩).1 := by
        rw [← Nat.div_add_mod (e ⟨b₁.1, _⟩).1 r, ← Nat.div_add_mod (e ⟨b₂.1, _⟩).1 r,
          hq₁, hq₂, hm]
      have hsub := e.injective (Fin.ext heq_val)
      exact Subtype.ext (Subtype.mk.inj hsub)
    simpa using Fintype.card_le_of_injective rem hrem_inj
  have hfib_full : ∀ q < #A / r, #(fib q) = r := by
    intro q hq
    refine le_antisymm (hfib_le q) ?_
    have hmul : (q + 1) * r ≤ #A :=
      (Nat.mul_le_mul_right r (Nat.succ_le_of_lt hq)).trans (Nat.div_mul_le_self #A r)
    have hqr : q * r + r ≤ #A := by simpa [Nat.succ_mul] using hmul
    let emb (m : Fin r) : α := (e.symm ⟨q * r + m.1, by omega⟩).1
    have hemb_inj : Function.Injective emb := by
      intro m₁ m₂ h
      have hs := e.symm.injective (Subtype.ext h)
      have hv := Fin.mk.inj hs
      ext
      omega
    have hemb_sub : Finset.univ.image emb ⊆ fib q := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨m, _, rfl⟩
      have hbA : emb m ∈ A := (e.symm ⟨q * r + m.1, by omega⟩).2
      refine Finset.mem_filter.mpr ⟨hbA, ?_⟩
      simp only [idx, hbA, ↓reduceDIte]
      have hsymm : e ⟨emb m, hbA⟩ = ⟨q * r + m.1, by omega⟩ :=
        e.apply_symm_apply ⟨q * r + m.1, by omega⟩
      rw [hsymm]
      dsimp only
      rw [mul_comm q r, Nat.mul_add_div hr, Nat.div_eq_of_lt m.2, add_zero]
    exact (by simp : r = #(Finset.univ : Finset (Fin r))).trans_le
      ((Finset.card_image_of_injective _ hemb_inj).symm.le.trans (Finset.card_le_card hemb_sub))
  have hsub_range : (chunkFinpartition A r).parts ⊆
      (Finset.range (#A / r + 1)).image fib := by
    rw [hparts_eq]
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨a, haA, rfl⟩
    refine Finset.mem_image.mpr ⟨idx a, Finset.mem_range.mpr ?_, rfl⟩
    simp only [idx, haA, ↓reduceDIte]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (e ⟨a, haA⟩).2.le)
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_image.mp (hsub_range hB) with ⟨q, _, rfl⟩
    exact hfib_le q
  · exact (Finset.card_le_card hsub_range).trans
      (Finset.card_image_le.trans (by simp))
  · have hsmall_sub : (chunkFinpartition A r).parts.filter (fun B ↦ #B < r) ⊆
        {fib (#A / r)} := by
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBp, hBlt⟩
      rcases Finset.mem_image.mp (hsub_range hBp) with ⟨q, hq_range, rfl⟩
      have hq_le : q ≤ #A / r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_range)
      rcases hq_le.eq_or_lt with rfl | hq_lt
      · exact Finset.mem_singleton_self _
      · exact absurd (hfib_full q hq_lt) hBlt.ne
    have hfib_rem : #(fib (#A / r)) = #A % r := by
      let emb (m : Fin (#A % r)) : α :=
        (e.symm ⟨(#A / r) * r + m.1, by
          have hdiv := Nat.div_add_mod #A r
          rw [mul_comm] at hdiv
          omega⟩).1
      have heq_set : fib (#A / r) = Finset.univ.image emb := by
        ext b
        simp only [fib, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hbA, hqb⟩
          simp only [idx, hbA, ↓reduceDIte] at hqb
          have hltA : (e ⟨b, hbA⟩).1 < #A := (e ⟨b, hbA⟩).2
          have hrem_lt : (e ⟨b, hbA⟩).1 % r < #A % r := by
            have hdiv := Nat.div_add_mod (e ⟨b, hbA⟩).1 r
            have hdivA := Nat.div_add_mod #A r
            rw [hqb] at hdiv
            omega
          refine ⟨⟨(e ⟨b, hbA⟩).1 % r, hrem_lt⟩, ?_⟩
          dsimp only [emb]
          have hval : (#A / r) * r + (e ⟨b, hbA⟩).1 % r = (e ⟨b, hbA⟩).1 := by
            have hdiv := Nat.div_add_mod (e ⟨b, hbA⟩).1 r
            rw [hqb, mul_comm] at hdiv
            exact hdiv
          have hlt_lhs : (#A / r) * r + (e ⟨b, hbA⟩).1 % r < #A := hval.trans_lt hltA
          have hfin : (⟨(#A / r) * r + (e ⟨b, hbA⟩).1 % r, hlt_lhs⟩ : Fin #A) =
              e ⟨b, hbA⟩ := Fin.ext hval
          rw [hfin, e.symm_apply_apply]
        · rintro ⟨m, rfl⟩
          have hbA : emb m ∈ A := (e.symm _).2
          refine ⟨hbA, ?_⟩
          simp only [idx, hbA, ↓reduceDIte, emb]
          rw [e.apply_symm_apply]
          dsimp only
          have hm_lt : m.1 < r := m.2.trans_le (Nat.mod_lt #A hr).le
          rw [mul_comm (#A / r) r, Nat.mul_add_div hr, Nat.div_eq_of_lt hm_lt, add_zero]
      have hemb_inj : Function.Injective emb := by
        intro m₁ m₂ h
        have hs := e.symm.injective (Subtype.ext h)
        have hv := Fin.mk.inj hs
        ext
        omega
      rw [heq_set, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
    exact (Finset.sum_le_sum_of_subset hsmall_sub).trans_eq (by simp [hfib_rem])

/-- **Nearly-uniform `Finpartition` chunking**: given a partition `Q : Finpartition S` into at most
`k` parts and `0 < υ`, there exist a refinement `Q' ≤ Q` and `r : ℕ` (`1 ≤ r`) such that
`#Q'.parts ≤ (2 * υ⁻¹ + 1) * k`, every part of `Q'` has size `≤ r`, and at most `υ * #S` elements
of `S` lie in parts of `Q'` of size `< r`. -/
theorem exists_refinement_card_le_and_small_le {S : Finset α} (Q : _root_.Finpartition S)
    {k : ℕ} (hk : #Q.parts ≤ k) {υ : ℝ} (hυ : 0 < υ) :
    ∃ (Q' : _root_.Finpartition S) (r : ℕ),
      1 ≤ r ∧
      Q' ≤ Q ∧
      (#Q'.parts : ℝ) ≤ (2 * υ⁻¹ + 1) * (k : ℝ) ∧
      (∀ P ∈ Q'.parts, #P ≤ r) ∧
      ((∑ P ∈ Q'.parts.filter (fun P ↦ #P < r), #P : ℕ) : ℝ) ≤ υ * (#S : ℝ) := by
  by_cases hS : S = ∅
  · subst hS
    have hp : Q.parts = ∅ := Q.parts_eq_empty_iff.mpr rfl
    refine ⟨Q, 1, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · simp only [hp, Finset.card_empty, Nat.cast_zero]
      positivity
    · intro P hP
      rw [hp] at hP
      exact absurd hP (Finset.notMem_empty P)
    · simp [hp]
  have hk_pos : 1 ≤ k := (Finset.one_le_card.mpr (Q.parts_nonempty hS)).trans hk
  by_cases hcase : υ * (#S : ℝ) < (k : ℝ)
  · refine ⟨⊥, 1, le_rfl, bot_le, ?_, ?_, ?_⟩
    · have hbot_card : #(⊥ : _root_.Finpartition S).parts = #S := by
        have hsum := (⊥ : _root_.Finpartition S).sum_card_parts
        have h1 : ∀ P ∈ (⊥ : _root_.Finpartition S).parts, #P = 1 := by
          intro P hP
          rcases _root_.Finpartition.mem_bot_iff.mp hP with ⟨x, _, rfl⟩
          exact Finset.card_singleton x
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one] at hsum
        exact hsum
      rw [hbot_card]
      have hS_lt : (#S : ℝ) < υ⁻¹ * (k : ℝ) := by
        rw [inv_mul_eq_div, lt_div_iff₀' hυ]
        exact hcase
      have hpos_inv : 0 ≤ υ⁻¹ * (k : ℝ) := by positivity
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith [hpos_inv, hk_nonneg]
    · intro P hP
      rcases _root_.Finpartition.mem_bot_iff.mp hP with ⟨x, _, rfl⟩
      exact (Finset.card_singleton x).le
    · have hemp : (⊥ : _root_.Finpartition S).parts.filter (fun P ↦ #P < 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro P hP
        rcases _root_.Finpartition.mem_bot_iff.mp hP with ⟨x, _, rfl⟩
        simp
      rw [hemp, Finset.sum_empty, Nat.cast_zero]
      positivity
  · push Not at hcase
    let r : ℕ := ⌊υ * (#S : ℝ) / (k : ℝ)⌋₊
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hdiv_ge1 : (1 : ℝ) ≤ υ * (#S : ℝ) / (k : ℝ) := (one_le_div hk_pos_r).mpr hcase
    have hr1 : 1 ≤ r := Nat.le_floor (by exact_mod_cast hdiv_ge1)
    let Q' : _root_.Finpartition S := Q.bind fun A _ ↦ chunkFinpartition A r
    have hQ'_le : Q' ≤ Q := by
      intro B hB
      rcases _root_.Finpartition.mem_bind.mp hB with ⟨A, hA, hBA⟩
      exact ⟨A, hA, (chunkFinpartition A r).le hBA⟩
    have hr_gt_half : υ * (#S : ℝ) / (2 * (k : ℝ)) < (r : ℝ) := by
      set z : ℝ := υ * (#S : ℝ) / (k : ℝ)
      rcases lt_or_ge z 2 with hz2 | hz2
      · have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hhalf : z / 2 < 1 := by linarith
        have hz_eq : υ * (#S : ℝ) / (2 * (k : ℝ)) = z / 2 := by dsimp only [z]; ring
        linarith [hhalf]
      · have hsub1 : z - 1 < (r : ℝ) := Nat.sub_one_lt_floor z
        have hz_eq : υ * (#S : ℝ) / (2 * (k : ℝ)) = z / 2 := by dsimp only [z]; ring
        linarith
    have hparts_nat : #Q'.parts ≤ #S / r + #Q.parts := by
      rw [_root_.Finpartition.card_bind]
      calc
        ∑ A ∈ Q.parts.attach, #(chunkFinpartition A.1 r).parts
            ≤ ∑ A ∈ Q.parts.attach, (#A.1 / r + 1) :=
          Finset.sum_le_sum fun A _ ↦ (chunkFinpartition_spec A.1 hr1).2.1
        _ = (∑ A ∈ Q.parts, #A / r) + #Q.parts := by
          rw [Finset.sum_add_distrib, Finset.sum_attach Q.parts (fun A ↦ #A / r),
            Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one]
        _ ≤ (#S / r) + #Q.parts := by
          refine Nat.add_le_add_right ?_ _
          have hmul_le : (∑ A ∈ Q.parts, #A / r) * r ≤ #S := by
            rw [Finset.sum_mul, ← Q.sum_card_parts]
            exact Finset.sum_le_sum fun A _ ↦ Nat.div_mul_le_self #A r
          exact (Nat.le_div_iff_mul_le hr1).mpr hmul_le
    have hparts_real : (#Q'.parts : ℝ) ≤ (2 * υ⁻¹ + 1) * (k : ℝ) := by
      have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have hdiv_r : (#S : ℝ) / (r : ℝ) ≤ 2 * υ⁻¹ * (k : ℝ) := by
        rw [div_le_iff₀ hr_pos_r]
        have hmul := mul_lt_mul_of_pos_left hr_gt_half (by positivity : (0 : ℝ) < 2 * υ⁻¹ * k)
        have hlhs : 2 * υ⁻¹ * (k : ℝ) * (υ * (#S : ℝ) / (2 * (k : ℝ))) = (#S : ℝ) := by
          field_simp
        linarith
      have hnat_div : ((#S / r : ℕ) : ℝ) ≤ (#S : ℝ) / (r : ℝ) := Nat.cast_div_le
      have hk_r : (#Q.parts : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hp_r : (#Q'.parts : ℝ) ≤ ((#S / r : ℕ) : ℝ) + (#Q.parts : ℝ) := by
        exact_mod_cast hparts_nat
      linarith
    have hmax_r : ∀ P ∈ Q'.parts, #P ≤ r := by
      intro P hP
      rcases _root_.Finpartition.mem_bind.mp hP with ⟨A, _, hPA⟩
      exact (chunkFinpartition_spec A hr1).1 P hPA
    have hsmall_nat : (∑ P ∈ Q'.parts.filter (fun P ↦ #P < r), #P) ≤ k * r := by
      have hdisj : ∀ x ∈ Q.parts.attach, ∀ y ∈ Q.parts.attach, x ≠ y →
          Disjoint ((chunkFinpartition x.1 r).parts.filter fun P ↦ #P < r)
            ((chunkFinpartition y.1 r).parts.filter fun P ↦ #P < r) := by
        intro x _ y _ hxy
        rw [Finset.disjoint_left]
        intro P hPx hPy
        have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
        have h1 := (chunkFinpartition x.1 r).le (Finset.mem_filter.mp hPx).1
        have h2 := (chunkFinpartition y.1 r).le (Finset.mem_filter.mp hPy).1
        exact (chunkFinpartition x.1 r).ne_bot (Finset.mem_filter.mp hPx).1
          (disjoint_self.mp ((Q.disjoint x.2 y.2 hne).mono h1 h2))
      have hfilt_eq : Q'.parts.filter (fun P ↦ #P < r) =
          Q.parts.attach.biUnion
            (fun A ↦ (chunkFinpartition A.1 r).parts.filter fun P ↦ #P < r) := by
        ext P
        simp only [Q', _root_.Finpartition.bind_parts, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨⟨A, hA, hPA⟩, hlt⟩ ↦ ⟨A, hA, hPA, hlt⟩,
          fun ⟨A, hA, hPA, hlt⟩ ↦ ⟨⟨A, hA, hPA⟩, hlt⟩⟩
      rw [hfilt_eq, Finset.sum_biUnion hdisj]
      calc
        ∑ A ∈ Q.parts.attach,
            ∑ P ∈ (chunkFinpartition A.1 r).parts.filter (fun P ↦ #P < r), #P
            ≤ ∑ A ∈ Q.parts.attach, (#A.1 % r) :=
          Finset.sum_le_sum fun A _ ↦ (chunkFinpartition_spec A.1 hr1).2.2
        _ ≤ ∑ _ ∈ Q.parts.attach, r :=
          Finset.sum_le_sum fun A _ ↦ (Nat.mod_lt #A.1 hr1).le
        _ = #Q.parts * r := by simp
        _ ≤ k * r := Nat.mul_le_mul_right r hk
    have hsmall_real :
        ((∑ P ∈ Q'.parts.filter (fun P ↦ #P < r), #P : ℕ) : ℝ) ≤ υ * (#S : ℝ) := by
      have hkr_le : (k : ℝ) * (r : ℝ) ≤ υ * (#S : ℝ) := by
        have hr_le : (r : ℝ) ≤ υ * (#S : ℝ) / (k : ℝ) := Nat.floor_le (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hr_le hk_pos_r.le
        rwa [mul_div_cancel₀ _ hk_pos_r.ne'] at hmul
      have hcast : ((∑ P ∈ Q'.parts.filter (fun P ↦ #P < r), #P : ℕ) : ℝ) ≤ (k : ℝ) * (r : ℝ) := by
        exact_mod_cast hsmall_nat
      exact hcast.trans hkr_le
    exact ⟨Q', r, hr1, hQ'_le, hparts_real, hmax_r, hsmall_real⟩

end Chunking

end Finpartition

end PaperLib

end
