/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.MeasureTheory.OptimalTransport.SupremalTransport
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.Convex.Birkhoff

/-!
# Discrete Supremal Optimal Transport, Finite Attainment, and Birkhoff Matching

This module develops the discrete theory of supremal ($L^\infty$) optimal transport in both the
Kantorovich and Monge formulations, connecting `MeasureTheory.supTransportCost` and
`MeasureTheory.mongeSupTransportCost` over `MeasureTheory.finiteProbMeasure` and
`MeasureTheory.uniformProbMeasure` to finite optimization over discrete coupling matrices and
permutations. All results are proved under standard Lean axioms.

1. **Monge supremal transport cost (`MeasureTheory.mongeSupTransportCost`)**: the infimum of
   `essSup (fun x ↦ c (x, T x)) μ` over transport maps `T` with `ProbabilityTheory.HasLaw T ν μ`,
   the Monge-to-Kantorovich relaxation `MeasureTheory.supTransportCost_le_mongeSupTransportCost`,
   Dirac evaluations, and a concrete counterexample showing non-convexity of `γ ↦ essSup c γ` on
   the coupling polytope (`MeasureTheory.exists_not_convex_essSup_coupling`).
2. **Discrete supremal matrix cost (`MeasureTheory.discreteSupCost`)**: maximum cost over strictly
   positive entries of a matrix `W`, `essSup` evaluation on `MeasureTheory.discreteCouplingMeasure`,
   lower semicontinuity and attainment on `{W | MeasureTheory.IsDiscreteCoupling w v W}`, and the
   exact discrete Kantorovich bridge `MeasureTheory.supTransportCost_finiteProbMeasure_eq`.
3. **Discrete Monge problem and Birkhoff–von Neumann equivalence**: `MeasureTheory.mongeSupCost`,
   `MeasureTheory.minMongeSupCost`, the uniform Monge bridge
   `MeasureTheory.mongeSupTransportCost_uniformProbMeasure_eq` (under injective source points),
   extreme points of uniform discrete couplings, and equality of the uniform Kantorovich and Monge
   supremal values via Birkhoff's theorem.

## Main definitions

- `MeasureTheory.mongeSupTransportCost`: Monge supremal optimal transport cost.
- `MeasureTheory.discreteSupCost`: maximum entry of a cost matrix over strictly positive weights.
- `MeasureTheory.mongeSupCost`: Monge supremal cost of a permutation.
- `MeasureTheory.minMongeSupCost`: minimum permutation supremal cost.

## Main results

- `MeasureTheory.supTransportCost_le_mongeSupTransportCost`: Monge-to-Kantorovich relaxation.
- `MeasureTheory.exists_not_convex_essSup_coupling`: non-convexity of `γ ↦ essSup c γ`.
- `MeasureTheory.discreteSupCost_lowerSemicontinuousOn`,
  `MeasureTheory.exists_isDiscreteCoupling_discreteSupCost_isMin`: lower semicontinuity and
  attainment of the discrete Kantorovich supremal cost.
- `MeasureTheory.essSup_discreteCouplingMeasure`,
  `MeasureTheory.supTransportCost_finiteProbMeasure_eq`,
  `MeasureTheory.exists_isDiscreteCoupling_supTransportCost_eq`,
  `MeasureTheory.supTransportCost_finiteProbMeasure_ofReal_eq`: exact discrete Kantorovich bridge.
- `MeasureTheory.mongeSupTransportCost_uniformProbMeasure_eq`,
  `MeasureTheory.mongeSupTransportCost_uniformProbMeasure_ofReal_eq`: uniform Monge bridge.
- `MeasureTheory.isDiscreteCoupling_uniform_iff_mem_doublyStochastic`,
  `MeasureTheory.extremePoints_setOf_isDiscreteCoupling_uniform`,
  `MeasureTheory.minMongeSupCost_le_discreteSupCost`,
  `MeasureTheory.sInf_discreteSupCost_uniform_eq_minMongeSupCost`,
  `MeasureTheory.supTransportCost_uniformProbMeasure_eq_mongeSupTransportCost`: Birkhoff–von Neumann
  extreme-point characterization and uniform Monge–Kantorovich equality.

## References

- T. Champion, L. De Pascale, and P. Juutinen, *The $\infty$-Wasserstein Distance: Local
  Solutions and Existence of Optimal Transport Maps*, SIAM J. Math. Anal. **40** (2008), no. 1,
  1–20, doi:10.1137/07069938x.
- C. R. Givens and R. M. Shortt, *A class of Wasserstein metrics for probability distributions*,
  Michigan Math. J. **31** (1984), no. 2, 231–240, doi:10.1307/mmj/1029003026.
- G. Peyré and M. Cuturi, *Computational Optimal Transport*, Foundations and Trends in Machine
  Learning, now Publishers Inc, 2019, doi:10.1561/9781680835519.
- F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs,
  and Modeling*, Birkhäuser, 2015, doi:10.1007/978-3-319-20828-2.
-/

public section

noncomputable section

open Filter ProbabilityTheory Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Monge supremal transport cost and non-convexity of `essSup` -/

section MongeSupTransportCost

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {c c' : X × Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y} {T : X → Y} {a : ℝ≥0∞}

/-- The Monge formulation of the supremal ($\infty$-)optimal transport cost between `μ` and `ν`
for cost `c`: the infimum of `essSup (fun x ↦ c (x, T x)) μ` over transport maps `T` pushing `μ`
forward to `ν` (`ProbabilityTheory.HasLaw T ν μ`). -/
@[expose] def mongeSupTransportCost (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    ℝ≥0∞ :=
  ⨅ (T : X → Y) (_ : HasLaw T ν μ), essSup (fun x ↦ c (x, T x)) μ

/-- Definitional equation for `MeasureTheory.mongeSupTransportCost`. -/
theorem mongeSupTransportCost_def (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    mongeSupTransportCost c μ ν =
      ⨅ (T : X → Y) (_ : HasLaw T ν μ), essSup (fun x ↦ c (x, T x)) μ :=
  rfl

/-- Every transport map `T` with `HasLaw T ν μ` bounds `mongeSupTransportCost` from above. -/
theorem mongeSupTransportCost_le_essSup (hT : HasLaw T ν μ) (c : X × Y → ℝ≥0∞) :
    mongeSupTransportCost c μ ν ≤ essSup (fun x ↦ c (x, T x)) μ :=
  iInf₂_le T hT

/-- A lower bound on `essSup (fun x ↦ c (x, T x)) μ` over all transport maps bounds
`mongeSupTransportCost` from below. -/
theorem le_mongeSupTransportCost
    (h : ∀ T, HasLaw T ν μ → a ≤ essSup (fun x ↦ c (x, T x)) μ) :
    a ≤ mongeSupTransportCost c μ ν :=
  le_iInf₂ h

theorem mongeSupTransportCost_lt_iff :
    mongeSupTransportCost c μ ν < a ↔
      ∃ T, HasLaw T ν μ ∧ essSup (fun x ↦ c (x, T x)) μ < a := by
  simp only [mongeSupTransportCost, iInf_lt_iff, exists_prop]

/-- `MeasureTheory.mongeSupTransportCost` is monotone in the cost function. -/
@[gcongr]
theorem mongeSupTransportCost_mono (h : c ≤ c') :
    mongeSupTransportCost c μ ν ≤ mongeSupTransportCost c' μ ν :=
  iInf₂_mono fun _ _ ↦ essSup_mono_ae (ae_of_all _ fun x ↦ h (x, _))

/-- **Monge-to-Kantorovich relaxation for supremal transport.** For any measurable cost `c` and
measures `μ`, `ν`, `supTransportCost c μ ν ≤ mongeSupTransportCost c μ ν`. -/
theorem supTransportCost_le_mongeSupTransportCost {c : X × Y → ℝ≥0∞} (hc : Measurable c)
    (μ : Measure X) (ν : Measure Y) :
    supTransportCost c μ ν ≤ mongeSupTransportCost c μ ν := by
  refine le_mongeSupTransportCost fun T hT ↦ ?_
  have hpair : AEMeasurable (fun x ↦ (x, T x)) μ :=
    measurable_id.aemeasurable.prodMk hT.aemeasurable
  have hgraph : TauCeti.IsCoupling (μ.map fun x ↦ (x, T x)) μ ν := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, measurable_fst.aemeasurable.map_map_of_aemeasurable hpair]
      exact Measure.map_id
    · rw [Measure.snd, measurable_snd.aemeasurable.map_map_of_aemeasurable hpair]
      exact hT.map_eq
  exact (supTransportCost_le_essSup hgraph c).trans_eq
    (essSup_map_measure_of_measurable hc hpair)

private lemma le_essSup_of_singleton_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ≥0∞} {x : α} (hx : 0 < μ {x}) :
    f x ≤ essSup f μ := by
  by_contra hlt
  push Not at hlt
  have h0 : μ {x} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.2 (not_le.2 hlt))
      (ae_iff.1 (ENNReal.ae_le_essSup f (μ := μ)))
  exact hx.ne' h0

/-- Between two Dirac measures, `supTransportCost` equals the point cost `c (x, y)`. -/
@[simp]
theorem supTransportCost_dirac_dirac [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (c : X × Y → ℝ≥0∞) (x : X) (y : Y) :
    supTransportCost c (Measure.dirac x) (Measure.dirac y) = c (x, y) := by
  refine le_antisymm ?_ (le_supTransportCost fun π hπ ↦ ?_)
  · have hprod : TauCeti.IsCoupling (Measure.dirac (x, y)) (Measure.dirac x) (Measure.dirac y) :=
      ⟨by simp [Measure.fst], by simp [Measure.snd]⟩
    exact (supTransportCost_le_essSup hprod c).trans_eq (essSup_dirac (x, y))
  · have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hxy : π {(x, y)} = 1 := by
      have h1 : π ({x} ×ˢ Set.univ) = 1 := by
        rw [hπ.measure_prod_univ (measurableSet_singleton x), Measure.dirac_apply_of_mem rfl]
      have h2 : π (Set.univ ×ˢ {y}) = 1 := by
        rw [hπ.measure_univ_prod (measurableSet_singleton y), Measure.dirac_apply_of_mem rfl]
      have hinter : ({x} ×ˢ Set.univ) ∩ (Set.univ ×ˢ {y}) = ({(x, y)} : Set (X × Y)) := by
        ext ⟨a, b⟩; simp
      have hadd := measure_union_add_inter (μ := π) ({x} ×ˢ Set.univ)
        (MeasurableSet.univ.prod (measurableSet_singleton y))
      rw [hinter, h1, h2] at hadd
      have hle : π (({x} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {y})) ≤ 1 := prob_le_one
      have hge : 1 + 1 ≤ 1 + π {(x, y)} := hadd.symm ▸ add_le_add_left hle _
      have h1le : 1 ≤ π {(x, y)} := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 hge
      exact le_antisymm prob_le_one h1le
    exact le_essSup_of_singleton_pos (hxy ▸ zero_lt_one)

/-- Between two Dirac measures, `mongeSupTransportCost` equals the point cost `c (x, y)`. -/
@[simp]
theorem mongeSupTransportCost_dirac_dirac [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (c : X × Y → ℝ≥0∞) (x : X) (y : Y) :
    mongeSupTransportCost c (Measure.dirac x) (Measure.dirac y) = c (x, y) := by
  refine le_antisymm ?_ (le_mongeSupTransportCost fun T hT ↦ ?_)
  · have hlaw : HasLaw (fun _ : X ↦ y) (Measure.dirac y) (Measure.dirac x) :=
      ⟨aemeasurable_const, by simp⟩
    exact (mongeSupTransportCost_le_essSup hlaw c).trans_eq (essSup_dirac x)
  · have hmeas : (Measure.dirac x).map T {y} = Measure.dirac y {y} := by rw [hT.map_eq]
    rw [Measure.map_apply_of_aemeasurable hT.aemeasurable (measurableSet_singleton y),
      Measure.dirac_apply_of_mem (Set.mem_singleton y)] at hmeas
    have hTx : T x = y := by
      by_contra hne
      have h0 : Measure.dirac x (T ⁻¹' {y}) = 0 := by
        simp [Measure.dirac_apply, hne]
      rw [h0] at hmeas
      exact zero_ne_one hmeas
    rw [essSup_dirac x, hTx]

private lemma sum_measure_apply_le {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A ≤ ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply]
      exact add_le_add_right ih _

private lemma single_le_sum_measure_apply {ι α : Type*} [MeasurableSpace α] {s : Finset ι}
    (μ : ι → Measure α) {i : ι} (hi : i ∈ s) (A : Set α) : μ i A ≤ (∑ j ∈ s, μ j) A := by
  classical
  have heq : (∑ j ∈ s, μ j) = μ i + ∑ j ∈ s.erase i, μ j :=
    (Finset.add_sum_erase s μ hi).symm
  rw [heq, add_apply]
  exact le_self_add

/-- **Non-convexity of `γ ↦ essSup c γ` on the coupling polytope.** Taking `μ = ν = ½ δ₀ + ½ δ₁`
on `ℝ`, cost `c (x, y) = edist x y`, the diagonal coupling `γ₁ = ½ δ_{(0,0)} + ½ δ_{(1,1)}` and
anti-diagonal coupling `γ₂ = ½ δ_{(0,1)} + ½ δ_{(1,0)}`, we have
`essSup c (½ • γ₁ + ½ • γ₂) > ½ * essSup c γ₁ + ½ * essSup c γ₂`. -/
theorem exists_not_convex_essSup_coupling :
    ∃ (μ ν : Measure ℝ) (c : ℝ × ℝ → ℝ≥0∞) (γ₁ γ₂ : Measure (ℝ × ℝ)),
      TauCeti.IsCoupling γ₁ μ ν ∧ TauCeti.IsCoupling γ₂ μ ν ∧
        (1 / 2 : ℝ≥0∞) * essSup c γ₁ + (1 / 2 : ℝ≥0∞) * essSup c γ₂ <
          essSup c ((1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂) := by
  let x : Fin 2 → ℝ := ![0, 1]
  let w : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let μ : Measure ℝ := finiteProbMeasure x w
  let c : ℝ × ℝ → ℝ≥0∞ := fun p ↦ edist p.1 p.2
  let W₁ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then (2 : ℝ)⁻¹ else 0
  let W₂ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i ≠ j then (2 : ℝ)⁻¹ else 0
  have hW₁ : IsDiscreteCoupling w w W₁ := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W₁],
      fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, W₁, w],
      fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, W₁, w]⟩
  have hW₂ : IsDiscreteCoupling w w W₂ := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W₂],
      fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, W₂, w],
      fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, W₂, w]⟩
  let γ₁ : Measure (ℝ × ℝ) := discreteCouplingMeasure x x W₁
  let γ₂ : Measure (ℝ × ℝ) := discreteCouplingMeasure x x W₂
  have hγ₁ : TauCeti.IsCoupling γ₁ μ μ := isCoupling_discreteCouplingMeasure x x hW₁
  have hγ₂ : TauCeti.IsCoupling γ₂ μ μ := isCoupling_discreteCouplingMeasure x x hW₂
  have he₁ : essSup c γ₁ = 0 := by
    refine le_antisymm (essSup_le_of_ae_le 0 (ae_iff.2 (nonpos_iff_eq_zero.1 ?_))) zero_le
    change discreteCouplingMeasure x x W₁ {a | ¬c a ≤ 0} ≤ 0
    rw [discreteCouplingMeasure_def]
    refine (sum_measure_apply_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ sum_measure_apply_le _ _ _).trans_eq ?_
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hij : i = j
    · subst hij; simp [c]
    · simp [W₁, hij]
  have he₂ : essSup c γ₂ ≤ 1 := by
    refine essSup_le_of_ae_le 1 (ae_iff.2 (nonpos_iff_eq_zero.1 ?_))
    change discreteCouplingMeasure x x W₂ {a | ¬c a ≤ 1} ≤ 0
    rw [discreteCouplingMeasure_def]
    refine (sum_measure_apply_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ sum_measure_apply_le _ _ _).trans_eq ?_
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [W₂, c, x, edist_dist]
  have hmid : (1 : ℝ≥0∞) ≤ essSup c ((1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂) := by
    have hγ₂_pos : 0 < γ₂ {(x 0, x 1)} := by
      change 0 < discreteCouplingMeasure x x W₂ {(x 0, x 1)}
      rw [discreteCouplingMeasure_def]
      have hterm : 0 < ENNReal.ofReal (W₂ 0 1) * Measure.dirac (x 0, x 1) {(x 0, x 1)} := by
        simp [W₂]
      have hrow : (ENNReal.ofReal (W₂ 0 1) • Measure.dirac (x 0, x 1)) {(x 0, x 1)} ≤
          (∑ j : Fin 2, ENNReal.ofReal (W₂ 0 j) • Measure.dirac (x 0, x j)) {(x 0, x 1)} :=
        single_le_sum_measure_apply (fun j ↦ ENNReal.ofReal (W₂ 0 j) • Measure.dirac (x 0, x j))
          (Finset.mem_univ (1 : Fin 2)) _
      have htot : (∑ j : Fin 2, ENNReal.ofReal (W₂ 0 j) • Measure.dirac (x 0, x j)) {(x 0, x 1)} ≤
          (∑ i : Fin 2, ∑ j : Fin 2, ENNReal.ofReal (W₂ i j) • Measure.dirac (x i, x j))
            {(x 0, x 1)} :=
        single_le_sum_measure_apply
          (fun i ↦ ∑ j : Fin 2, ENNReal.ofReal (W₂ i j) • Measure.dirac (x i, x j))
          (Finset.mem_univ (0 : Fin 2)) _
      exact hterm.trans_le ((le_of_eq (by simp)).trans (hrow.trans htot))
    have hpos : (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂) {(x 0, x 1)} :=
      (ENNReal.mul_pos (a := (1 / 2 : ℝ≥0∞)) (by simp) hγ₂_pos.ne').trans_le (by simp)
    simpa [c, x, edist_dist] using le_essSup_of_singleton_pos (f := c) hpos
  refine ⟨μ, μ, c, γ₁, γ₂, hγ₁, hγ₂, ?_⟩
  calc
    (1 / 2 : ℝ≥0∞) * essSup c γ₁ + (1 / 2 : ℝ≥0∞) * essSup c γ₂
        ≤ (1 / 2 : ℝ≥0∞) * 0 + (1 / 2 : ℝ≥0∞) * 1 := by
          gcongr
          exact he₁.le
    _ = (1 / 2 : ℝ≥0∞) := by simp
    _ < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
    _ ≤ essSup c ((1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂) := hmid

end MongeSupTransportCost

/-! ### 2. Discrete supremal matrix cost and exact Kantorovich bridge -/

section DiscreteSupCost

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The discrete supremal objective $\max_{(i,j) : W_{i,j} > 0} C_{i,j}$ of a matrix `W` with
respect to a cost matrix `C`, defaulting to `0` when `W` has no strictly positive entries. -/
@[expose] def discreteSupCost (C : ι → κ → ℝ) (W : ι → κ → ℝ) : ℝ :=
  if h : (Finset.univ.filter fun p : ι × κ ↦ 0 < W p.1 p.2).Nonempty then
    (Finset.univ.filter fun p : ι × κ ↦ 0 < W p.1 p.2).sup' h (fun p ↦ C p.1 p.2)
  else 0

/-- Definitional equation for `MeasureTheory.discreteSupCost`. -/
theorem discreteSupCost_def (C : ι → κ → ℝ) (W : ι → κ → ℝ) :
    discreteSupCost C W =
      if h : (Finset.univ.filter fun p : ι × κ ↦ 0 < W p.1 p.2).Nonempty then
        (Finset.univ.filter fun p : ι × κ ↦ 0 < W p.1 p.2).sup' h (fun p ↦ C p.1 p.2)
      else 0 :=
  rfl

/-- Evaluation of `MeasureTheory.discreteSupCost` when `W` has a strictly positive entry. -/
theorem discreteSupCost_eq_sup' (C : ι → κ → ℝ) {W : ι → κ → ℝ}
    (h : (Finset.univ.filter fun p : ι × κ ↦ 0 < W p.1 p.2).Nonempty) :
    discreteSupCost C W =
      (Finset.univ.filter fun p : ι × κ ↦ 0 < W p.1 p.2).sup' h (fun p ↦ C p.1 p.2) := by
  rw [discreteSupCost_def]
  split_ifs
  rfl

/-- When `W` has a strictly positive entry, `discreteSupCost C W ≤ r` iff every positive entry
`(i, j)` of `W` satisfies `C i j ≤ r`. -/
theorem discreteSupCost_le_iff {C W : ι → κ → ℝ} (h : ∃ i j, 0 < W i j) {r : ℝ} :
    discreteSupCost C W ≤ r ↔ ∀ i j, 0 < W i j → C i j ≤ r := by
  obtain ⟨i₀, j₀, h₀⟩ := h
  have hne : (Finset.univ.filter fun p : ι × κ ↦ 0 < W p.1 p.2).Nonempty :=
    ⟨(i₀, j₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀⟩⟩
  rw [discreteSupCost_eq_sup' C hne, Finset.sup'_le_iff]
  refine ⟨fun hle i j hij ↦ hle (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩), ?_⟩
  rintro hle ⟨i, j⟩ hp
  exact hle i j (Finset.mem_filter.1 hp).2

/-- Every strictly positive entry `(i, j)` of `W` bounds `discreteSupCost C W` from below. -/
theorem le_discreteSupCost (C : ι → κ → ℝ) {W : ι → κ → ℝ} {i : ι} {j : κ} (hij : 0 < W i j) :
    C i j ≤ discreteSupCost C W :=
  (discreteSupCost_le_iff ⟨i, j, hij⟩).1 le_rfl i j hij

/-- When `W` has a strictly positive entry, `discreteSupCost C W` is attained at some positive entry
`(i, j)`. -/
theorem exists_pos_discreteSupCost_eq (C : ι → κ → ℝ) {W : ι → κ → ℝ} (h : ∃ i j, 0 < W i j) :
    ∃ i j, 0 < W i j ∧ C i j = discreteSupCost C W := by
  obtain ⟨i₀, j₀, h₀⟩ := h
  have hne : (Finset.univ.filter fun p : ι × κ ↦ 0 < W p.1 p.2).Nonempty :=
    ⟨(i₀, j₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨⟨i, j⟩, hp, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun p : ι × κ ↦ C p.1 p.2)
  rw [discreteSupCost_eq_sup' C hne]
  exact ⟨i, j, (Finset.mem_filter.1 hp).2, hmax.symm⟩

/-- For a nonnegative cost matrix `C`, `discreteSupCost C W` is nonnegative. -/
theorem discreteSupCost_nonneg_of_nonneg {C : ι → κ → ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (W : ι → κ → ℝ) : 0 ≤ discreteSupCost C W := by
  by_cases h : ∃ i j, 0 < W i j
  · obtain ⟨i, j, hij⟩ := h
    exact (hC i j).trans (le_discreteSupCost C hij)
  · have hne : ¬ (Finset.univ.filter fun p : ι × κ ↦ 0 < W p.1 p.2).Nonempty := by
      rintro ⟨⟨i, j⟩, hp⟩
      exact h ⟨i, j, (Finset.mem_filter.1 hp).2⟩
    rw [discreteSupCost_def, dite_eq_right hne]

/-- Every discrete coupling between weight vectors has a strictly positive entry. -/
theorem IsDiscreteCoupling.exists_pos {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : IsDiscreteCoupling w v W) (hw : IsWeightVec w) : ∃ i j, 0 < W i j := by
  by_contra h
  push Not at h
  have h0 : ∑ i, ∑ j, W i j = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      le_antisymm (h i j) (hW.nonneg i j)
  linarith [hW.sum_sum_eq_one hw]

/-- `discreteSupCost C` is lower semicontinuous on matrices with nonnegative entries and at least
one strictly positive entry. -/
theorem discreteSupCost_lowerSemicontinuousOn (C : ι → κ → ℝ) :
    LowerSemicontinuousOn (discreteSupCost C)
      {W : ι → κ → ℝ | (∀ i j, 0 ≤ W i j) ∧ ∃ i j, 0 < W i j} := by
  intro W₀ hW₀ r hr
  obtain ⟨i, j, hij, heq⟩ := exists_pos_discreteSupCost_eq C hW₀.2
  have hCij : r < C i j := heq ▸ hr
  have hopen : IsOpen {W : ι → κ → ℝ | 0 < W i j} :=
    isOpen_lt continuous_const ((continuous_apply j).comp (continuous_apply i))
  have hnhds : {W : ι → κ → ℝ | 0 < W i j} ∈ 𝓝 W₀ := hopen.mem_nhds hij
  filter_upwards [nhdsWithin_le_nhds hnhds] with W hW
  exact hCij.trans_le (le_discreteSupCost C hW)

/-- **Attainment of the discrete Kantorovich supremal cost.** For any cost matrix `C` and any two
weight vectors `w` and `v`, `discreteSupCost C` attains its minimum over
`{W | IsDiscreteCoupling w v W}`. -/
theorem exists_isDiscreteCoupling_discreteSupCost_isMin (C : ι → κ → ℝ) {w : ι → ℝ} {v : κ → ℝ}
    (hw : IsWeightVec w) (hv : IsWeightVec v) :
    ∃ W₀ : ι → κ → ℝ, IsDiscreteCoupling w v W₀ ∧
      ∀ W : ι → κ → ℝ, IsDiscreteCoupling w v W →
        discreteSupCost C W₀ ≤ discreteSupCost C W := by
  let S : Set (ι → κ → ℝ) := {W | IsDiscreteCoupling w v W}
  have hsub : S ⊆ {W : ι → κ → ℝ | (∀ i j, 0 ≤ W i j) ∧ ∃ i j, 0 < W i j} :=
    fun W hW ↦ ⟨hW.nonneg, hW.exists_pos hw⟩
  have hlsc : LowerSemicontinuousOn (discreteSupCost C) S :=
    (discreteSupCost_lowerSemicontinuousOn C).mono hsub
  have hne : S.Nonempty := ⟨fun i j ↦ w i * v j, isDiscreteCoupling_mul hw hv⟩
  obtain ⟨W₀, hW₀, hmin⟩ := hlsc.exists_isMinOn hne (isCompact_setOf_isDiscreteCoupling w v)
  exact ⟨W₀, hW₀, fun W hW ↦ isMinOn_iff.1 hmin W hW⟩

end DiscreteSupCost

section EssSupDiscreteCoupling

variable {ι κ X Y : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Exact evaluation of `essSup c (discreteCouplingMeasure x y W)` as the supremum of
`c (x i, y j)` over indices `(i, j)` with `0 < W i j`. -/
theorem essSup_discreteCouplingMeasure (x : ι → X) (y : κ → Y) (W : ι → κ → ℝ)
    (c : X × Y → ℝ≥0∞) :
    essSup c (discreteCouplingMeasure x y W) =
      ⨆ (p : ι × κ) (_ : 0 < W p.1 p.2), c (x p.1, y p.2) := by
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le _ (ae_iff.2 (nonpos_iff_eq_zero.1 ?_))
    rw [discreteCouplingMeasure_def]
    refine (sum_measure_apply_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ sum_measure_apply_le _ _ _).trans_eq ?_
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hij : 0 < W i j
    · have hle : c (x i, y j) ≤ ⨆ (p : ι × κ) (_ : 0 < W p.1 p.2), c (x p.1, y p.2) :=
        le_iSup₂ (f := fun (p : ι × κ) (_ : 0 < W p.1 p.2) ↦ c (x p.1, y p.2)) (i, j) hij
      simp [hle]
    · simp [ENNReal.ofReal_eq_zero.2 (not_lt.1 hij)]
  · refine iSup₂_le fun ⟨i, j⟩ hij ↦ le_essSup_of_singleton_pos ?_
    rw [discreteCouplingMeasure_def]
    have hterm : 0 < ENNReal.ofReal (W i j) * Measure.dirac (x i, y j) {(x i, y j)} := by
      simp [ENNReal.ofReal_pos.2 hij]
    have hrow : (ENNReal.ofReal (W i j) • Measure.dirac (x i, y j)) {(x i, y j)} ≤
        (∑ j' : κ, ENNReal.ofReal (W i j') • Measure.dirac (x i, y j')) {(x i, y j)} :=
      single_le_sum_measure_apply (fun j' ↦ ENNReal.ofReal (W i j') • Measure.dirac (x i, y j'))
        (Finset.mem_univ j) _
    have htot : (∑ j' : κ, ENNReal.ofReal (W i j') • Measure.dirac (x i, y j')) {(x i, y j)} ≤
        (∑ i' : ι, ∑ j' : κ, ENNReal.ofReal (W i' j') • Measure.dirac (x i', y j'))
          {(x i, y j)} :=
      single_le_sum_measure_apply
        (fun i' ↦ ∑ j' : κ, ENNReal.ofReal (W i' j') • Measure.dirac (x i', y j'))
        (Finset.mem_univ i) _
    exact hterm.trans_le ((le_of_eq (by simp)).trans (hrow.trans htot))

/-- Real-valued `essSup` evaluation on `discreteCouplingMeasure x y W` when `W` has a strictly
positive entry. -/
theorem essSup_discreteCouplingMeasure_ofReal (x : ι → X) (y : κ → Y) {W : ι → κ → ℝ}
    (hW : ∃ i j, 0 < W i j) (c : X × Y → ℝ) :
    essSup (fun z ↦ ENNReal.ofReal (c z)) (discreteCouplingMeasure x y W) =
      ENNReal.ofReal (discreteSupCost (fun i j ↦ c (x i, y j)) W) := by
  rw [essSup_discreteCouplingMeasure]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun ⟨i, j⟩ hij ↦ ENNReal.ofReal_le_ofReal ?_
    exact le_discreteSupCost (fun a b ↦ c (x a, y b)) hij
  · obtain ⟨i, j, hij, heq⟩ := exists_pos_discreteSupCost_eq (fun i j ↦ c (x i, y j)) hW
    rw [← heq]
    exact le_iSup₂ (f := fun (p : ι × κ) (_ : 0 < W p.1 p.2) ↦ ENNReal.ofReal (c (x p.1, y p.2)))
      (i, j) hij

/-- **Exact discrete Kantorovich supremal transport formula.** For weight vectors `w` and `v`,
`supTransportCost c (finiteProbMeasure x w) (finiteProbMeasure y v)` equals the infimum of
`⨆ (p : ι × κ) (_ : 0 < W p.1 p.2), c (x p.1, y p.2)` over `IsDiscreteCoupling w v W`. -/
theorem supTransportCost_finiteProbMeasure_eq (x : ι → X) (y : κ → Y) {w : ι → ℝ} {v : κ → ℝ}
    (hw : IsWeightVec w) (hv : IsWeightVec v) (c : X × Y → ℝ≥0∞) :
    supTransportCost c (finiteProbMeasure x w) (finiteProbMeasure y v) =
      ⨅ (W : ι → κ → ℝ) (_ : IsDiscreteCoupling w v W),
        ⨆ (p : ι × κ) (_ : 0 < W p.1 p.2), c (x p.1, y p.2) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun W hW ↦ ?_
    exact (supTransportCost_le_essSup (isCoupling_discreteCouplingMeasure x y hW) c).trans_eq
      (essSup_discreteCouplingMeasure x y W c)
  · refine le_supTransportCost fun π hπ ↦ ?_
    obtain ⟨W, hW, rfl⟩ := exists_isDiscreteCoupling_discreteCouplingMeasure_eq x y hw hv hπ
    rw [essSup_discreteCouplingMeasure]
    exact iInf₂_le W hW

/-- **Discrete attainment of `supTransportCost` for finitely supported probability measures.** -/
theorem exists_isDiscreteCoupling_supTransportCost_eq (x : ι → X) (y : κ → Y) {w : ι → ℝ}
    {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v) (c : X × Y → ℝ) :
    ∃ W₀ : ι → κ → ℝ, IsDiscreteCoupling w v W₀ ∧
      supTransportCost (fun z ↦ ENNReal.ofReal (c z))
          (finiteProbMeasure x w) (finiteProbMeasure y v) =
        ENNReal.ofReal (discreteSupCost (fun i j ↦ c (x i, y j)) W₀) ∧
      ∀ W : ι → κ → ℝ, IsDiscreteCoupling w v W →
        discreteSupCost (fun i j ↦ c (x i, y j)) W₀ ≤
          discreteSupCost (fun i j ↦ c (x i, y j)) W := by
  obtain ⟨W₀, hW₀, hmin⟩ :=
    exists_isDiscreteCoupling_discreteSupCost_isMin (fun i j ↦ c (x i, y j)) hw hv
  refine ⟨W₀, hW₀, ?_, hmin⟩
  rw [supTransportCost_finiteProbMeasure_eq x y hw hv]
  refine le_antisymm ?_ ?_
  · refine (iInf₂_le W₀ hW₀).trans_eq ?_
    rw [← essSup_discreteCouplingMeasure x y W₀ (fun z ↦ ENNReal.ofReal (c z))]
    exact essSup_discreteCouplingMeasure_ofReal x y (hW₀.exists_pos hw) c
  · refine le_iInf₂ fun W hW ↦ ?_
    rw [← essSup_discreteCouplingMeasure x y W (fun z ↦ ENNReal.ofReal (c z)),
      essSup_discreteCouplingMeasure_ofReal x y (hW.exists_pos hw) c]
    exact ENNReal.ofReal_le_ofReal (hmin W hW)

/-- Exact real `sInf` characterization of `supTransportCost` between two `finiteProbMeasure`s. -/
theorem supTransportCost_finiteProbMeasure_ofReal_eq (x : ι → X) (y : κ → Y) {w : ι → ℝ}
    {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v) {c : X × Y → ℝ}
    (hc : ∀ i j, 0 ≤ c (x i, y j)) :
    supTransportCost (fun z ↦ ENNReal.ofReal (c z))
        (finiteProbMeasure x w) (finiteProbMeasure y v) =
      ENNReal.ofReal (sInf ((discreteSupCost (fun i j ↦ c (x i, y j))) ''
        {W : ι → κ → ℝ | IsDiscreteCoupling w v W})) := by
  obtain ⟨W₀, hW₀, heq, hmin⟩ :=
    exists_isDiscreteCoupling_supTransportCost_eq x y hw hv c
  rw [heq]
  congr 1
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨_, W₀, hW₀, rfl⟩ (by rintro _ ⟨W, hW, rfl⟩; exact hmin W hW)
  · exact csInf_le ⟨0, by rintro _ ⟨W, _, rfl⟩; exact discreteSupCost_nonneg_of_nonneg hc W⟩
      ⟨W₀, hW₀, rfl⟩

end EssSupDiscreteCoupling

/-! ### 3. Discrete Monge problem and Birkhoff–von Neumann equivalence -/

section MongeDiscrete

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The Monge $\infty$-OT objective of a permutation `σ` for a cost matrix `C : ι → ι → ℝ`:
$\max_{i \in \iota} C_{i, \sigma(i)}$. -/
@[expose] def mongeSupCost (C : ι → ι → ℝ) (σ : Equiv.Perm ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ C i (σ i))

/-- Definitional equation for `MeasureTheory.mongeSupCost`. -/
theorem mongeSupCost_def (C : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    mongeSupCost C σ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ C i (σ i)) :=
  rfl

/-- Every index `i` bounds `mongeSupCost C σ` from below. -/
theorem le_mongeSupCost (C : ι → ι → ℝ) (σ : Equiv.Perm ι) (i : ι) :
    C i (σ i) ≤ mongeSupCost C σ :=
  Finset.le_sup' (fun j ↦ C j (σ j)) (Finset.mem_univ i)

/-- Characterization of `mongeSupCost C σ ≤ r`. -/
theorem mongeSupCost_le_iff {C : ι → ι → ℝ} {σ : Equiv.Perm ι} {r : ℝ} :
    mongeSupCost C σ ≤ r ↔ ∀ i, C i (σ i) ≤ r := by
  rw [mongeSupCost_def, Finset.sup'_le_iff]
  simp

/-- Some index `i` attains `mongeSupCost C σ`. -/
theorem exists_mongeSupCost_eq (C : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    ∃ i : ι, C i (σ i) = mongeSupCost C σ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ C j (σ j))
  exact ⟨i, hi.symm⟩

/-- The optimal discrete Monge $\infty$-OT value $\min_{\sigma \in \mathcal{S}_\iota}
\max_{i \in \iota} C_{i, \sigma(i)}$. -/
@[expose] def minMongeSupCost (C : ι → ι → ℝ) : ℝ :=
  sInf (Set.range (mongeSupCost C))

/-- Definitional equation for `MeasureTheory.minMongeSupCost`. -/
theorem minMongeSupCost_def (C : ι → ι → ℝ) :
    minMongeSupCost C = sInf (Set.range (mongeSupCost C)) :=
  rfl

/-- Every permutation `σ` bounds `minMongeSupCost C` from above. -/
theorem minMongeSupCost_le (C : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    minMongeSupCost C ≤ mongeSupCost C σ :=
  csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨σ, rfl⟩

/-- A uniform lower bound over all permutations bounds `minMongeSupCost C` from below. -/
theorem le_minMongeSupCost {C : ι → ι → ℝ} {r : ℝ} (h : ∀ σ : Equiv.Perm ι, r ≤ mongeSupCost C σ) :
    r ≤ minMongeSupCost C :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨σ, rfl⟩; exact h σ)

/-- Some permutation `σ` attains `minMongeSupCost C`. -/
theorem exists_perm_mongeSupCost_eq_minMongeSupCost (C : ι → ι → ℝ) :
    ∃ σ : Equiv.Perm ι, mongeSupCost C σ = minMongeSupCost C := by
  classical
  obtain ⟨σ, _, hσ⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun τ : Equiv.Perm ι ↦ mongeSupCost C τ)
  refine ⟨σ, le_antisymm ?_ (minMongeSupCost_le C σ)⟩
  exact le_minMongeSupCost fun τ ↦ hσ.symm ▸ Finset.inf'_le (fun ρ ↦ mongeSupCost C ρ)
    (Finset.mem_univ τ)

end MongeDiscrete

section MongeUniformBridge

variable {ι X Y : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Exact evaluation of `essSup f (uniformProbMeasure x)` as `⨆ i, f (x i)`. -/
theorem essSup_uniformProbMeasure (x : ι → X) (f : X → ℝ≥0∞) :
    essSup f (uniformProbMeasure x) = ⨆ i : ι, f (x i) := by
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le _ (ae_iff.2 (nonpos_iff_eq_zero.1 ?_))
    rw [uniformProbMeasure_def, finiteProbMeasure_def]
    refine (sum_measure_apply_le _ _ _).trans_eq ?_
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply]
    have hle : f (x i) ≤ ⨆ j : ι, f (x j) := le_iSup (fun j ↦ f (x j)) i
    simp [hle]
  · refine iSup_le fun i ↦ le_essSup_of_singleton_pos ?_
    rw [uniformProbMeasure_def, finiteProbMeasure_def]
    have hterm : 0 < ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) * Measure.dirac (x i) {x i} := by
      have hc : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
        inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
      simp [ENNReal.ofReal_pos.2 hc]
    have hle : (ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) • Measure.dirac (x i)) {x i} ≤
        (∑ j : ι, ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) • Measure.dirac (x j)) {x i} :=
      single_le_sum_measure_apply
        (fun j ↦ ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) • Measure.dirac (x j))
        (Finset.mem_univ i) _
    exact hterm.trans_le ((le_of_eq (by simp)).trans hle)

/-- **Exact discrete Monge supremal transport formula.** When `x : ι → X` is injective,
`mongeSupTransportCost c (uniformProbMeasure x) (uniformProbMeasure y)` equals
`⨅ σ : Equiv.Perm ι, ⨆ i : ι, c (x i, y (σ i))`. -/
theorem mongeSupTransportCost_uniformProbMeasure_eq {x : ι → X} (hx : Function.Injective x)
    (y : ι → Y) (c : X × Y → ℝ≥0∞) :
    mongeSupTransportCost c (uniformProbMeasure x) (uniformProbMeasure y) =
      ⨅ σ : Equiv.Perm ι, ⨆ i : ι, c (x i, y (σ i)) := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_iInf fun σ ↦ ?_
    let T : X → Y := fun a ↦
      if h : ∃ i : ι, x i = a then y (σ h.choose) else y (Classical.arbitrary ι)
    have hTx : ∀ i : ι, T (x i) = y (σ i) := fun i ↦ by
      have hex : ∃ j : ι, x j = x i := ⟨i, rfl⟩
      dsimp only [T]
      rw [dite_eq_left hex]
      exact congrArg (fun k ↦ y (σ k)) (hx hex.choose_spec)
    have hT_meas : Measurable T := by
      intro s _
      by_cases hmem : y (Classical.arbitrary ι) ∈ s
      · have heq : T ⁻¹' s =
            ((Finset.univ.image x : Finset X) : Set X)ᶜ ∪
              ((Finset.univ.filter fun i ↦ y (σ i) ∈ s).image x : Set X) := by
          ext a
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, Finset.mem_coe,
            Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases ha : ∃ i, x i = a
          · obtain ⟨i, rfl⟩ := ha
            rw [hTx i]
            constructor
            · intro hi; exact Or.inr ⟨i, hi, rfl⟩
            · rintro (hnot | ⟨j, hj, hjx⟩)
              · exact absurd ⟨i, rfl⟩ hnot
              · exact (hx hjx) ▸ hj
          · have hTa : T a = y (Classical.arbitrary ι) := by
              dsimp only [T]
              exact dite_eq_right ha
            rw [hTa]
            exact ⟨fun _ ↦ Or.inl ha, fun _ ↦ hmem⟩
        rw [heq]
        exact (Finset.measurableSet _).compl.union (Finset.measurableSet _)
      · have heq : T ⁻¹' s = ((Finset.univ.filter fun i ↦ y (σ i) ∈ s).image x : Set X) := by
          ext a
          simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          by_cases ha : ∃ i, x i = a
          · obtain ⟨i, rfl⟩ := ha
            rw [hTx i]
            exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨j, hj, hjx⟩ ↦ (hx hjx) ▸ hj⟩
          · have hTa : T a = y (Classical.arbitrary ι) := by
              dsimp only [T]
              exact dite_eq_right ha
            rw [hTa]
            exact ⟨fun hs ↦ absurd hs hmem, fun ⟨i, _, hxi⟩ ↦ absurd ⟨i, hxi⟩ ha⟩
        rw [heq]
        exact Finset.measurableSet _
    have hmap : (uniformProbMeasure x).map T = uniformProbMeasure y := by
      rw [map_uniformProbMeasure x hT_meas, uniformProbMeasure_def, uniformProbMeasure_def,
        finiteProbMeasure_def, finiteProbMeasure_def]
      have hcomp : (T ∘ x) = y ∘ σ := funext hTx
      rw [hcomp]
      exact Equiv.sum_comp σ (fun j ↦ ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) • Measure.dirac (y j))
    have hlaw : HasLaw T (uniformProbMeasure y) (uniformProbMeasure x) :=
      ⟨hT_meas.aemeasurable, hmap⟩
    refine (mongeSupTransportCost_le_essSup hlaw c).trans_eq ?_
    rw [essSup_uniformProbMeasure]
    exact iSup_congr fun i ↦ by rw [hTx i]
  · refine le_mongeSupTransportCost fun T hT ↦ ?_
    have hcard_eq : ∀ b : Y,
        (Finset.univ.filter fun i : ι ↦ T (x i) = b).card =
          (Finset.univ.filter fun j : ι ↦ y j = b).card := fun b ↦ by
      have hmeas_b : (uniformProbMeasure x).map T {b} = uniformProbMeasure y {b} := by
        rw [hT.map_eq]
      rw [Measure.map_apply_of_aemeasurable hT.aemeasurable (measurableSet_singleton b),
        uniformProbMeasure_def, uniformProbMeasure_def,
        finiteProbMeasure_apply_of_measurableSingletonClass,
        finiteProbMeasure_apply_of_measurableSingletonClass] at hmeas_b
      simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply,
        mul_ite, mul_one, mul_zero] at hmeas_b
      have hl : (∑ i : ι, if T (x i) = b then ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) else 0) =
          ((Finset.univ.filter fun i : ι ↦ T (x i) = b).card : ℝ≥0∞) *
            ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hr : (∑ j : ι, if y j = b then ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) else 0) =
          ((Finset.univ.filter fun j : ι ↦ y j = b).card : ℝ≥0∞) *
            ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hl, hr] at hmeas_b
      have hpos : ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))).ne'
      have hnat := (ENNReal.mul_left_strictMono hpos ENNReal.ofReal_ne_top).injective hmeas_b
      exact Nat.cast_injective hnat
    let e_fib : ∀ b : Y,
        {i : ι // T (x i) = b} ≃ {j : ι // y j = b} := fun b ↦
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact hcard_eq b)
    let f : ι → ι := fun i ↦ (e_fib (T (x i)) ⟨i, rfl⟩).1
    have hf_prop : ∀ i : ι, y (f i) = T (x i) := fun i ↦ (e_fib (T (x i)) ⟨i, rfl⟩).2
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      have hb : T (x i₁) = T (x i₂) := by rw [← hf_prop i₁, ← hf_prop i₂, heq]
      have haux : ∀ b₁ b₂ : Y, b₁ = b₂ → ∀ (h₁ : T (x i₁) = b₁) (h₂ : T (x i₂) = b₂),
          (e_fib b₁ ⟨i₁, h₁⟩).1 = (e_fib b₂ ⟨i₂, h₂⟩).1 → i₁ = i₂ := by
        rintro b₁ _ rfl h₁ h₂ h12
        exact congrArg Subtype.val ((e_fib b₁).injective (Subtype.ext h12))
      exact haux (T (x i₁)) (T (x i₂)) hb rfl rfl heq
    let σ : Equiv.Perm ι := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
    have hσ_eq : ∀ i : ι, y (σ i) = T (x i) := fun i ↦ hf_prop i
    refine (iInf_le _ σ).trans ?_
    rw [essSup_uniformProbMeasure x (fun z ↦ c (z, T z))]
    exact iSup_le fun i ↦ by rw [hσ_eq i]; exact le_iSup (fun j ↦ c (x j, T (x j))) i

/-- Real-valued discrete Monge supremal transport formula. -/
theorem mongeSupTransportCost_uniformProbMeasure_ofReal_eq {x : ι → X}
    (hx : Function.Injective x) (y : ι → Y) (c : X × Y → ℝ) :
    mongeSupTransportCost (fun z ↦ ENNReal.ofReal (c z))
        (uniformProbMeasure x) (uniformProbMeasure y) =
      ENNReal.ofReal (minMongeSupCost fun i j ↦ c (x i, y j)) := by
  rw [mongeSupTransportCost_uniformProbMeasure_eq hx y]
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_mongeSupCost_eq_minMongeSupCost fun i j ↦ c (x i, y j)
  refine le_antisymm ?_ ?_
  · refine (iInf_le _ σ₀).trans ?_
    refine iSup_le fun i ↦ ENNReal.ofReal_le_ofReal ?_
    rw [← hσ₀]
    exact le_mongeSupCost (fun a b ↦ c (x a, y b)) σ₀ i
  · refine le_iInf fun σ ↦ ?_
    obtain ⟨i, hi⟩ := exists_mongeSupCost_eq (fun i j ↦ c (x i, y j)) σ
    have hle : minMongeSupCost (fun i j ↦ c (x i, y j)) ≤ c (x i, y (σ i)) := by
      rw [hi]
      exact minMongeSupCost_le _ σ
    exact (ENNReal.ofReal_le_ofReal hle).trans
      (le_iSup (fun j ↦ ENNReal.ofReal (c (x j, y (σ j)))) i)

end MongeUniformBridge

section BirkhoffEquivalence

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A matrix `W : ι → ι → ℝ` is a discrete coupling of uniform weights `(Fintype.card ι)⁻¹` iff
`(Fintype.card ι : ℝ) • Matrix.of W` belongs to Mathlib's `doublyStochastic ℝ ι`. -/
theorem isDiscreteCoupling_uniform_iff_mem_doublyStochastic [DecidableEq ι] (W : ι → ι → ℝ) :
    IsDiscreteCoupling (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
        (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) W ↔
      ((Fintype.card ι : ℝ) • Matrix.of W) ∈ doublyStochastic ℝ ι := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [isDiscreteCoupling_iff, mem_doublyStochastic_iff_sum]
  refine ⟨fun ⟨hnonneg, hrow, hcol⟩ ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩,
      fun ⟨hnonneg, hrow, hcol⟩ ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · simpa using mul_nonneg hn.le (hnonneg i j)
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum, hrow i]
    exact mul_inv_cancel₀ hn.ne'
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum, hcol j]
    exact mul_inv_cancel₀ hn.ne'
  · have h := hnonneg i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h hn
  · have h := hrow i
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum] at h
    exact (eq_inv_mul_iff_mul_eq₀ hn.ne').2 h |>.trans (mul_one _)
  · have h := hcol j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum] at h
    exact (eq_inv_mul_iff_mul_eq₀ hn.ne').2 h |>.trans (mul_one _)

/-- **Extreme points of the uniform transportation polytope.** The extreme points of the set of
discrete couplings between uniform weights `(Fintype.card ι)⁻¹` are precisely the scaled
permutation matrices `fun i j ↦ (Fintype.card ι : ℝ)⁻¹ * (Equiv.Perm.permMatrix ℝ σ i j)`. -/
theorem extremePoints_setOf_isDiscreteCoupling_uniform [DecidableEq ι] :
    Set.extremePoints ℝ
        {W : ι → ι → ℝ |
          IsDiscreteCoupling (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
            (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) W} =
      {fun i j ↦ (Fintype.card ι : ℝ)⁻¹ * (Equiv.Perm.permMatrix ℝ σ i j) |
        σ : Equiv.Perm ι} := by
  let n : ℝ := Fintype.card ι
  have hn : n ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  let S : Set (ι → ι → ℝ) :=
    {W : ι → ι → ℝ | IsDiscreteCoupling (fun _ : ι ↦ n⁻¹) (fun _ : ι ↦ n⁻¹) W}
  let e : (ι → ι → ℝ) ≃ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun W ↦ n • Matrix.of W
      invFun := fun M i j ↦ n⁻¹ * M i j
      left_inv := fun W ↦ by ext i j; simp [hn]
      right_inv := fun M ↦ by ext i j; simp [hn]
      map_add' := fun W₁ W₂ ↦ by ext i j; simp [mul_add]
      map_smul' := fun r W ↦ by ext i j; simp; ring }
  have he_map : e '' S = (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
    ext M
    simp only [Set.mem_image, S, SetLike.mem_coe]
    constructor
    · rintro ⟨W, hW, rfl⟩
      exact (isDiscreteCoupling_uniform_iff_mem_doublyStochastic W).1 hW
    · intro hM
      refine ⟨e.symm M, ?_, e.apply_symm_apply M⟩
      change IsDiscreteCoupling (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
        (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) (e.symm M)
      rw [isDiscreteCoupling_uniform_iff_mem_doublyStochastic]
      have hcomp : (Fintype.card ι : ℝ) • Matrix.of (e.symm M) = M := e.apply_symm_apply M
      simpa [hcomp] using hM
  have himg := image_extremePoints e S
  rw [he_map, extremePoints_doublyStochastic] at himg
  ext W
  constructor
  · intro hW
    have hm : e W ∈ {σ.permMatrix ℝ | σ : Equiv.Perm ι} := himg ▸ Set.mem_image_of_mem e hW
    obtain ⟨σ, hσ⟩ := hm
    exact ⟨σ, ((e.symm_apply_apply W).symm.trans (congrArg e.symm hσ.symm)).symm⟩
  · rintro ⟨σ, rfl⟩
    have hm : e (fun i j ↦ n⁻¹ * σ.permMatrix ℝ i j) ∈ e '' Set.extremePoints ℝ S := by
      rw [himg]
      refine ⟨σ, ?_⟩
      ext i j
      simp [e, hn]
    obtain ⟨W', hW', hWeq⟩ := hm
    have heq := e.injective hWeq
    rwa [← heq]

/-- **Uniform Monge lower bound for discrete couplings.** For any discrete coupling `W` of uniform
weights `(Fintype.card ι)⁻¹`, `minMongeSupCost C ≤ discreteSupCost C W` (by Birkhoff–von Neumann
decomposition). -/
theorem minMongeSupCost_le_discreteSupCost (C : ι → ι → ℝ) {W : ι → ι → ℝ}
    (hW : IsDiscreteCoupling (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
      (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) W) :
    minMongeSupCost C ≤ discreteSupCost C W := by
  classical
  have hmem : ((Fintype.card ι : ℝ) • Matrix.of W) ∈ doublyStochastic ℝ ι :=
    (isDiscreteCoupling_uniform_iff_mem_doublyStochastic W).1 hW
  obtain ⟨α, hα0, hαsum, hαeq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hmem
  have hpos_perm : ∃ σ : Equiv.Perm ι, 0 < α σ := by
    by_contra h
    push Not at h
    have h0 : ∑ σ : Equiv.Perm ι, α σ = 0 :=
      Finset.sum_eq_zero fun σ _ ↦ le_antisymm (h σ) (hα0 σ)
    linarith
  obtain ⟨σ, hσpos⟩ := hpos_perm
  have hW_pos : ∀ i : ι, 0 < W i (σ i) := fun i ↦ by
    have hterm : α σ ≤ ((Fintype.card ι : ℝ) • Matrix.of W) i (σ i) := by
      have hsingle : (α σ • σ.permMatrix ℝ) i (σ i) = α σ := by
        simp [Equiv.toPEquiv_apply]
      have hsum : (α σ • σ.permMatrix ℝ) i (σ i) ≤
          ∑ τ : Equiv.Perm ι, (α τ • τ.permMatrix ℝ) i (σ i) := by
        refine Finset.single_le_sum (f := fun τ : Equiv.Perm ι ↦ (α τ • τ.permMatrix ℝ) i (σ i))
          (fun τ _ ↦ ?_) (Finset.mem_univ σ)
        exact mul_nonneg (hα0 τ) (by simp [Equiv.toPEquiv_apply]; split_ifs <;> norm_num)
      have hmat : (∑ τ : Equiv.Perm ι, (α τ • τ.permMatrix ℝ) i (σ i)) =
          ((Fintype.card ι : ℝ) • Matrix.of W) i (σ i) := by
        have hsum_mat : (∑ τ : Equiv.Perm ι, α τ • τ.permMatrix ℝ) i (σ i) =
            ∑ τ : Equiv.Perm ι, (α τ • τ.permMatrix ℝ) i (σ i) := by
          simp [Matrix.sum_apply]
        rw [← hsum_mat, hαeq]
      exact (hsingle.symm.trans_le hsum).trans_eq hmat
    have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    have hmul : 0 < (Fintype.card ι : ℝ) * W i (σ i) := by
      simpa using hσpos.trans_le hterm
    exact pos_of_mul_pos_right hmul hn.le
  refine (minMongeSupCost_le C σ).trans ?_
  rw [mongeSupCost_le_iff]
  exact fun i ↦ le_discreteSupCost C (hW_pos i)

/-- **Uniform Birkhoff–von Neumann equality for discrete supremal OT.** The infimum of
`discreteSupCost C W` over uniform discrete couplings `W` equals `minMongeSupCost C`. -/
theorem sInf_discreteSupCost_uniform_eq_minMongeSupCost (C : ι → ι → ℝ) :
    sInf ((discreteSupCost C) ''
        {W : ι → ι → ℝ |
          IsDiscreteCoupling (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
            (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) W}) =
      minMongeSupCost C := by
  classical
  let S : Set (ι → ι → ℝ) :=
    {W : ι → ι → ℝ |
      IsDiscreteCoupling (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
        (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) W}
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_mongeSupCost_eq_minMongeSupCost C
  let W₀ : ι → ι → ℝ := fun i j ↦ (Fintype.card ι : ℝ)⁻¹ * (σ₀.permMatrix ℝ i j)
  have hW₀_mem : W₀ ∈ S := by
    change IsDiscreteCoupling _ _ W₀
    rw [isDiscreteCoupling_uniform_iff_mem_doublyStochastic]
    have hcomp : (Fintype.card ι : ℝ) • Matrix.of W₀ = σ₀.permMatrix ℝ := by
      ext i j
      have hn : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
      simp [W₀, hn]
    rw [hcomp]
    exact permMatrix_mem_doublyStochastic
  have hW₀_cost : discreteSupCost C W₀ = minMongeSupCost C := by
    rw [← hσ₀]
    have hpos_mem : ∃ i j, 0 < W₀ i j := by
      refine ⟨Classical.arbitrary ι, σ₀ (Classical.arbitrary ι), ?_⟩
      have hn : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
        inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
      simpa [W₀, Equiv.toPEquiv_apply] using hn
    refine le_antisymm ?_ (hσ₀ ▸ minMongeSupCost_le_discreteSupCost C hW₀_mem)
    rw [discreteSupCost_le_iff hpos_mem]
    intro i j hij
    have heq : j = σ₀ i := by
      by_contra hne
      have h0 : W₀ i j = 0 := by
        simp [W₀, Equiv.toPEquiv_apply, Ne.symm hne]
      exact hij.ne' h0
    subst heq
    exact le_mongeSupCost C σ₀ i
  refine le_antisymm ?_ ?_
  · refine csInf_le ?_ ⟨W₀, hW₀_mem, hW₀_cost⟩
    refine ⟨minMongeSupCost C, ?_⟩
    rintro _ ⟨W, hW, rfl⟩
    exact minMongeSupCost_le_discreteSupCost C hW
  · refine le_csInf ⟨_, W₀, hW₀_mem, rfl⟩ ?_
    rintro _ ⟨W, hW, rfl⟩
    exact minMongeSupCost_le_discreteSupCost C hW

/-- **Uniform Monge = Kantorovich equality for supremal transport.** When `x : ι → X` is injective
and `c` is nonnegative on `x i, y j`, `supTransportCost` and `mongeSupTransportCost` agree on the
uniform probability measures `uniformProbMeasure x` and `uniformProbMeasure y`. -/
theorem supTransportCost_uniformProbMeasure_eq_mongeSupTransportCost
    {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {x : ι → X} (hx : Function.Injective x) (y : ι → Y) {c : X × Y → ℝ}
    (hc : ∀ i j, 0 ≤ c (x i, y j)) :
    supTransportCost (fun z ↦ ENNReal.ofReal (c z))
        (uniformProbMeasure x) (uniformProbMeasure y) =
      mongeSupTransportCost (fun z ↦ ENNReal.ofReal (c z))
        (uniformProbMeasure x) (uniformProbMeasure y) := by
  rw [uniformProbMeasure_def, uniformProbMeasure_def,
    supTransportCost_finiteProbMeasure_ofReal_eq x y isWeightVec_uniform isWeightVec_uniform hc,
    ← uniformProbMeasure_def, ← uniformProbMeasure_def,
    mongeSupTransportCost_uniformProbMeasure_ofReal_eq hx y c,
    sInf_discreteSupCost_uniform_eq_minMongeSupCost]

end BirkhoffEquivalence

end MeasureTheory
