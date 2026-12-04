module

public import PaperLib.Combinatorics.FractionalColoring.Duality
public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Fractional-Chromatic Hoeffding and Chernoff Inequalities for Dependency Graphs

This module proves Janson's exponential concentration inequalities for sums of bounded random
variables admitting a finite strong dependency graph `G`, governed by the fractional chromatic
number `G.fractionalChromaticNumber`, together with proper-coloring specializations.

## Main declarations

- `ProbabilityTheory.IsStrongDependencyGraph.mgf_sum_sub_integral_le`,
  `ProbabilityTheory.IsStrongDependencyGraph.hasSubgaussianMGF_sum_sub_integral`:
  sub-Gaussian moment-generating-function bound for centered sums of bounded random variables
  with strong dependency graph `G`, with variance proxy `χ_f(G) * (∑ v, (b v - a v) ^ 2) / 4`.
- `ProbabilityTheory.janson_dependency_hoeffding_upper_tail`,
  `ProbabilityTheory.janson_dependency_hoeffding_lower_tail`,
  `ProbabilityTheory.janson_dependency_hoeffding_abs_le`,
  `ProbabilityTheory.IsStrongDependencyGraph.fractionalChromaticNumber_chernoff_le`:
  one-sided and two-sided exponential tail bounds under `G.fractionalChromaticNumber`.
- `ProbabilityTheory.janson_coloring_hoeffding_upper_tail`,
  `ProbabilityTheory.janson_coloring_hoeffding_lower_tail`,
  `ProbabilityTheory.janson_coloring_hoeffding_abs_le`:
  specializations replacing `G.fractionalChromaticNumber` by `Fintype.card α` for any proper
  coloring `c : G.Coloring α`.
- `ProbabilityTheory.exists_movingConjField_janson_hoeffding_witness`,
  `ProbabilityTheory.exists_k2_janson_hoeffding_sharpness_witness`:
  non-vacuity witness on the two-block moving conjunction field over `Fin 4` and sharpness
  witness on `K_2` violating the independent (`χ_f = 1`) bound while obeying `χ_f(K_2) = 2`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

section FractionalColoringNormalization

variable {V : Type*} [Fintype V]

private noncomputable def trimAt [DecidableEq V] (G : SimpleGraph V) (v : V)
    (γ : Finset V → ℝ) (S : Finset V) : ℝ :=
  let w := G.vertexWeight γ v
  if v ∈ S then (1 / w) * γ S
  else if insert v S ∈ G.indepSets then γ S + ((w - 1) / w) * γ (insert v S)
  else γ S

private lemma trimAt_nonneg [DecidableEq V] {G : SimpleGraph V} {v : V} {γ : Finset V → ℝ}
    (hγ : G.IsFractionalColoring γ) (hw : 1 < G.vertexWeight γ v)
    {S : Finset V} (hS : S ∈ G.indepSets) : 0 ≤ trimAt G v γ S := by
  have hw0 : 0 < G.vertexWeight γ v := lt_trans zero_lt_one hw
  dsimp only [trimAt]
  split_ifs with hv hins
  · exact mul_nonneg (div_nonneg zero_le_one hw0.le) (hγ.nonneg hS)
  · exact add_nonneg (hγ.nonneg hS)
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hw.le) hw0.le) (hγ.nonneg hins))
  · exact hγ.nonneg hS

private lemma trimAt_vertexWeight_self [DecidableEq V] {G : SimpleGraph V} {v : V}
    {γ : Finset V → ℝ} (hw : 1 < G.vertexWeight γ v) :
    G.vertexWeight (trimAt G v γ) v = 1 := by
  have hw_ne : G.vertexWeight γ v ≠ 0 := (lt_trans zero_lt_one hw).ne'
  rw [SimpleGraph.vertexWeight_def]
  calc
    ∑ S ∈ (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset,
        trimAt G v γ S
      = ∑ S ∈ (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset,
          (1 / G.vertexWeight γ v) * γ S := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [Set.Finite.mem_toFinset] at hS
          simp [trimAt, hS.2]
    _ = (1 / G.vertexWeight γ v) * G.vertexWeight γ v := by
          rw [← Finset.mul_sum, ← SimpleGraph.vertexWeight_def]
    _ = 1 := by field_simp [hw_ne]

private lemma sum_filter_trimAt_eq [DecidableEq V] {G : SimpleGraph V} {v : V}
    {γ : Finset V → ℝ} (hw : 1 < G.vertexWeight γ v)
    (P : Finset V → Prop) [DecidablePred P]
    (hP_ins : ∀ S ∈ G.indepSets, v ∉ S → P S → P (insert v S))
    (hP_erase : ∀ T ∈ G.indepSets, v ∈ T → P T → P (T.erase v)) :
    ∑ S ∈ G.indepSets.filter P, trimAt G v γ S = ∑ S ∈ G.indepSets.filter P, γ S := by
  let w := G.vertexWeight γ v
  have hw_ne : w ≠ 0 := (lt_trans zero_lt_one hw).ne'
  let F := G.indepSets.filter P
  let A := F.filter (fun S ↦ v ∈ S)
  let B := F.filter (fun S ↦ v ∉ S)
  let B' := B.filter (fun S ↦ insert v S ∈ G.indepSets)
  have hsplit_trim :
      ∑ S ∈ F, trimAt G v γ S = ∑ T ∈ A, trimAt G v γ T + ∑ S ∈ B, trimAt G v γ S :=
    (Finset.sum_filter_add_sum_filter_not F (fun S ↦ v ∈ S) (trimAt G v γ)).symm
  have hsplit_orig : ∑ S ∈ F, γ S = ∑ T ∈ A, γ T + ∑ S ∈ B, γ S :=
    (Finset.sum_filter_add_sum_filter_not F (fun S ↦ v ∈ S) γ).symm
  have hA_sum : ∑ T ∈ A, trimAt G v γ T = ∑ T ∈ A, (1 / w) * γ T := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    simp [trimAt, w, (Finset.mem_filter.mp hT).2]
  have hB_sum : ∑ S ∈ B, trimAt G v γ S =
      ∑ S ∈ B, γ S + ∑ S ∈ B', ((w - 1) / w) * γ (insert v S) := by
    have h1 : ∑ S ∈ B, trimAt G v γ S = ∑ S ∈ B,
        (γ S + if insert v S ∈ G.indepSets then ((w - 1) / w) * γ (insert v S) else 0) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hvS : v ∉ S := (Finset.mem_filter.mp hS).2
      dsimp only [trimAt, w]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hvS h)]
      split_ifs <;> ring
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hbij : ∑ S ∈ B', ((w - 1) / w) * γ (insert v S) = ∑ T ∈ A, ((w - 1) / w) * γ T := by
    refine Finset.sum_nbij' (fun S ↦ insert v S) (fun T ↦ T.erase v) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      have hSB := (Finset.mem_filter.mp hS).1
      have hvS : v ∉ S := (Finset.mem_filter.mp hSB).2
      obtain ⟨hS_ind, hPS⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hSB).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).2, hP_ins S hS_ind hvS hPS⟩,
          Finset.mem_insert_self v S⟩
    · intro T hT
      obtain ⟨hTF, hvT⟩ := Finset.mem_filter.mp hT
      obtain ⟨hT_ind, hPT⟩ := Finset.mem_filter.mp hTF
      have her_ind : T.erase v ∈ G.indepSets :=
        SimpleGraph.mem_indepSets_of_subset (Finset.erase_subset v T) hT_ind
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨her_ind, hP_erase T hT_ind hvT hPT⟩,
          Finset.notMem_erase v T⟩, ?_⟩
      rwa [Finset.insert_erase hvT]
    · intro S hS
      exact Finset.erase_insert (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
    · intro T hT
      exact Finset.insert_erase (Finset.mem_filter.mp hT).2
    · intro _ _; rfl
  have hcombine : ∑ T ∈ A, (1 / w) * γ T + ∑ T ∈ A, ((w - 1) / w) * γ T = ∑ T ∈ A, γ T := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    field_simp [hw_ne]
    ring
  rw [hsplit_trim, hA_sum, hB_sum, hbij, hsplit_orig]
  linarith [hcombine]

private lemma trimAt_totalWeight [DecidableEq V] {G : SimpleGraph V} {v : V} {γ : Finset V → ℝ}
    (hw : 1 < G.vertexWeight γ v) : G.totalWeight (trimAt G v γ) = G.totalWeight γ := by
  have h := sum_filter_trimAt_eq hw (fun _ ↦ True) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
  simpa [SimpleGraph.totalWeight_def] using h

private lemma trimAt_vertexWeight_of_ne [DecidableEq V] {G : SimpleGraph V} {v u : V}
    {γ : Finset V → ℝ} (hw : 1 < G.vertexWeight γ v) (huv : u ≠ v) :
    G.vertexWeight (trimAt G v γ) u = G.vertexWeight γ u := by
  have h := sum_filter_trimAt_eq hw (fun S ↦ u ∈ S)
    (fun _ _ _ hu ↦ Finset.mem_insert_of_mem hu)
    (fun _ _ _ hu ↦ Finset.mem_erase.mpr ⟨huv, hu⟩)
  have hfilt (δ : Finset V → ℝ) :
      G.vertexWeight δ u = ∑ S ∈ G.indepSets.filter (fun S ↦ u ∈ S), δ S := by
    rw [SimpleGraph.vertexWeight_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S; simp [SimpleGraph.mem_indepSets_iff]
  rw [hfilt, hfilt, h]

private lemma exists_unit_vertexWeight_fractionalColoring (G : SimpleGraph V) :
    ∃ γ : Finset V → ℝ,
      (∀ S ∈ G.indepSets, 0 ≤ γ S) ∧ γ ∅ = 0 ∧
      (∀ v : V, G.vertexWeight γ v = 1) ∧ G.totalWeight γ ≤ G.fractionalChromaticNumber := by
  classical
  obtain ⟨γ₀, hγ₀, hγ₀_tot⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
  have hind : ∀ s : Finset V, ∃ γ : Finset V → ℝ,
      G.IsFractionalColoring γ ∧ G.totalWeight γ = G.totalWeight γ₀ ∧
      ∀ v ∈ s, G.vertexWeight γ v = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨γ₀, hγ₀, rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert v s hvs ih =>
      obtain ⟨γ₁, hγ₁, hγ₁_tot, hγ₁_vw⟩ := ih
      rcases le_or_gt (G.vertexWeight γ₁ v) 1 with hv_le | hv_gt
      · refine ⟨γ₁, hγ₁, hγ₁_tot, fun u hu ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hus
        · exact le_antisymm hv_le (hγ₁.one_le_vertexWeight u)
        · exact hγ₁_vw u hus
      · refine ⟨trimAt G v γ₁, ⟨fun S hS ↦ trimAt_nonneg hγ₁ hv_gt hS, fun u ↦ ?_⟩, ?_, ?_⟩
        · by_cases huv : u = v
          · subst huv; exact (trimAt_vertexWeight_self hv_gt).ge
          · rw [trimAt_vertexWeight_of_ne hv_gt huv]; exact hγ₁.one_le_vertexWeight u
        · rw [trimAt_totalWeight hv_gt, hγ₁_tot]
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hus
          · exact trimAt_vertexWeight_self hv_gt
          · rw [trimAt_vertexWeight_of_ne hv_gt fun h ↦ hvs (h ▸ hus)]
            exact hγ₁_vw u hus
  obtain ⟨γ₁, hγ₁, hγ₁_tot, hγ₁_vw⟩ := hind Finset.univ
  let γ : Finset V → ℝ := fun S ↦ if S = ∅ then 0 else γ₁ S
  have hvw_eq : ∀ v : V, G.vertexWeight γ v = G.vertexWeight γ₁ v := fun v ↦ by
    rw [SimpleGraph.vertexWeight_def, SimpleGraph.vertexWeight_def]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Set.Finite.mem_toFinset] at hS
    simp [γ, Finset.ne_empty_of_mem hS.2]
  have htot_le : G.totalWeight γ ≤ G.totalWeight γ₁ := by
    rw [SimpleGraph.totalWeight_def, SimpleGraph.totalWeight_def]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    dsimp only [γ]; split_ifs
    · exact hγ₁.nonneg hS
    · exact le_rfl
  refine ⟨γ, fun S hS ↦ ?_, by simp [γ], fun v ↦ (hvw_eq v).trans (hγ₁_vw v (Finset.mem_univ v)),
    htot_le.trans (hγ₁_tot.trans hγ₀_tot).le⟩
  dsimp only [γ]; split_ifs
  · exact le_rfl
  · exact hγ₁.nonneg hS

private lemma sum_indepSets_mul_sum {G : SimpleGraph V} (γ : Finset V → ℝ) (f : V → ℝ) :
    ∑ S ∈ G.indepSets, γ S * ∑ v ∈ S, f v = ∑ v : V, G.vertexWeight γ v * f v := by
  classical
  calc
    ∑ S ∈ G.indepSets, γ S * ∑ v ∈ S, f v
      = ∑ S ∈ G.indepSets, ∑ v : V, if v ∈ S then γ S * f v else 0 :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext v; simp
    _ = ∑ v : V, ∑ S ∈ G.indepSets, if v ∈ S then γ S * f v else 0 := Finset.sum_comm
    _ = ∑ v : V, G.vertexWeight γ v * f v :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [SimpleGraph.vertexWeight_def, Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext S; simp [SimpleGraph.mem_indepSets_iff]

end FractionalColoringNormalization

section MainTheorems

variable {V Ω : Type*} [MeasurableSpace Ω]

private lemma ae_le_of_mem_Icc {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : V → Ω → ℝ} {a b : V → ℝ}
    (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v)) (v : V) : a v ≤ b v := by
  obtain ⟨_, ha, hle⟩ := (hb v).exists
  exact ha.trans hle

private lemma integrable_coord_of_mem_Icc {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : V → Ω → ℝ} (hmeas : ∀ v, Measurable (X v)) {a b : V → ℝ}
    (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v)) (v : V) : Integrable (X v) μ :=
  Integrable.of_mem_Icc (a v) (b v) (hmeas v).aemeasurable (hb v)

variable [Fintype V]

private lemma hasSubgaussianMGF_sum_sub_zero_range {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : V → Ω → ℝ} (hmeas : ∀ v, Measurable (X v)) {a b : V → ℝ}
    (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v))
    (hW0 : ∑ v : V, (b v - a v) ^ 2 = 0) :
    HasSubgaussianMGF (fun ω ↦ (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω]) 0 μ := by
  have hInt : ∀ v : V, Integrable (X v) μ := integrable_coord_of_mem_Icc hmeas hb
  have hW_eq : ∀ v : V, b v = a v := fun v ↦ by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ sq_nonneg (b w - a w)).mp hW0
      v (Finset.mem_univ v)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hX_ae : ∀ v : V, ∀ᵐ ω ∂μ, X v ω = a v := fun v ↦ by
    filter_upwards [hb v] with ω hω
    exact le_antisymm ((hW_eq v) ▸ hω.2) hω.1
  have hmean : ∀ v : V, μ[X v] = a v := fun v ↦ by
    rw [integral_congr_ae (hX_ae v), integral_const]; simp
  have hZ_ae : ∀ v : V, ∀ᵐ ω ∂μ, X v ω - μ[X v] = 0 := fun v ↦ by
    filter_upwards [hX_ae v] with ω hω
    rw [hω, hmean v, sub_self]
  have hsum_ae : ∀ᵐ ω ∂μ, (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω] = 0 := by
    have hall := (Filter.eventually_all_finset Finset.univ).mpr fun v _ ↦ hZ_ae v
    filter_upwards [hall] with ω hω
    rw [integral_finsetSum Finset.univ fun v _ ↦ hInt v, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun v hv ↦ hω v hv
  have hsum_ae' : (fun _ : Ω ↦ (0 : ℝ)) =ᵐ[μ]
      fun ω ↦ (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω] := by
    filter_upwards [hsum_ae] with ω hω
    exact hω.symm
  exact HasSubgaussianMGF.fun_zero.congr hsum_ae'

private lemma mgf_sum_sub_integral_le_of_pos_range
    {G : SimpleGraph V} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : V → Ω → ℝ} (hX : IsStrongDependencyGraph G X μ)
    {a b : V → ℝ} (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v))
    (hW_pos : 0 < ∑ v : V, (b v - a v) ^ 2) (s : ℝ) :
    mgf (fun ω ↦ (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω]) μ s ≤
      Real.exp (s ^ 2 * G.fractionalChromaticNumber * (∑ v : V, (b v - a v) ^ 2) / 8) := by
  classical
  have hmeas : ∀ v : V, Measurable (X v) := hX.measurable
  have hInt : ∀ v : V, Integrable (X v) μ := integrable_coord_of_mem_Icc hmeas hb
  have hab : ∀ v : V, a v ≤ b v := ae_le_of_mem_Icc hb
  let Z : V → Ω → ℝ := fun v ω ↦ X v ω - μ[X v]
  let W : V → ℝ := fun v ↦ (b v - a v) ^ 2
  let WS : Finset V → ℝ := fun S ↦ ∑ v ∈ S, W v
  obtain ⟨γ, hγ_nn, _, hγ_vw, hγ_tot⟩ := exists_unit_vertexWeight_fractionalColoring G
  let ℐ : Finset (Finset V) := G.indepSets.filter (fun S ↦ 0 < γ S ∧ 0 < WS S)
  let B : ℝ := ∑ S ∈ ℐ, γ S * Real.sqrt (WS S)
  have hB_pos : 0 < B := by
    have hex_v : ∃ v₀ ∈ (Finset.univ : Finset V), 0 < W v₀ := by
      by_contra hnone; push Not at hnone
      exact hW_pos.not_ge (Finset.sum_nonpos fun v hv ↦ hnone v hv)
    obtain ⟨v₀, _, hv₀_pos⟩ := hex_v
    have hvw1 : 0 < G.vertexWeight γ v₀ := by rw [hγ_vw v₀]; exact zero_lt_one
    have hex_S : ∃ S₀ ∈ (Set.toFinite
        {S : Finset V | G.IsIndepSet (S : Set V) ∧ v₀ ∈ S}).toFinset, 0 < γ S₀ := by
      by_contra hnone; push Not at hnone
      rw [SimpleGraph.vertexWeight_def] at hvw1
      exact hvw1.not_ge (Finset.sum_nonpos fun S hS ↦ hnone S hS)
    obtain ⟨S₀, hS₀_mem, hγS₀⟩ := hex_S
    rw [Set.Finite.mem_toFinset] at hS₀_mem
    have hWS₀ : 0 < WS S₀ := lt_of_lt_of_le hv₀_pos <|
      Finset.single_le_sum (fun v _ ↦ sq_nonneg (b v - a v)) hS₀_mem.2
    have hS₀_I : S₀ ∈ ℐ :=
      Finset.mem_filter.mpr ⟨SimpleGraph.mem_indepSets_iff.mpr hS₀_mem.1, hγS₀, hWS₀⟩
    exact lt_of_lt_of_le (mul_pos hγS₀ (Real.sqrt_pos.mpr hWS₀)) <|
      Finset.single_le_sum (fun S hS ↦ mul_nonneg
        (Finset.mem_filter.mp hS).2.1.le (Real.sqrt_nonneg _)) hS₀_I
  let q : Finset V → ℝ := fun S ↦ γ S * Real.sqrt (WS S) / B
  have hq_nn : ∀ S ∈ ℐ, 0 ≤ q S := fun S hS ↦
    div_nonneg (mul_nonneg (Finset.mem_filter.mp hS).2.1.le (Real.sqrt_nonneg _)) hB_pos.le
  have hq_sum : ∑ S ∈ ℐ, q S = 1 := by rw [← Finset.sum_div]; exact div_self hB_pos.ne'
  have hZ_zero_of_W0 : ∀ v : V, W v = 0 → ∀ᵐ ω ∂μ, Z v ω = 0 := fun v hv ↦ by
    have hba : b v = a v := sub_eq_zero.mp (sq_eq_zero_iff.mp hv)
    have hX_ae : ∀ᵐ ω ∂μ, X v ω = a v := by
      filter_upwards [hb v] with ω hω
      exact le_antisymm (hba ▸ hω.2) hω.1
    have hmean : μ[X v] = a v := by
      rw [integral_congr_ae hX_ae, integral_const]; simp
    filter_upwards [hX_ae] with ω hω
    simp [Z, hω, hmean]
  have hZ_all0 : ∀ᵐ ω ∂μ, ∀ v : V, W v = 0 → Z v ω = 0 := by
    have hall : ∀ᵐ ω ∂μ, ∀ v ∈ (Finset.univ : Finset V), W v = 0 → Z v ω = 0 :=
      (Filter.eventually_all_finset (Finset.univ : Finset V)).mpr fun v _ ↦ by
        by_cases hv : W v = 0
        · exact Filter.Eventually.mono (hZ_zero_of_W0 v hv) fun _ h _ ↦ h
        · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hv h)
    filter_upwards [hall] with ω hω v hv
    exact hω v (Finset.mem_univ v) hv
  have hsum_eq : ∀ᵐ ω ∂μ, (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω] =
      ∑ S ∈ ℐ, q S * ((B / Real.sqrt (WS S)) * ∑ v ∈ S, Z v ω) := by
    filter_upwards [hZ_all0] with ω hω
    have hZ_sum : (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω] = ∑ v : V, Z v ω := by
      rw [integral_finsetSum Finset.univ fun v _ ↦ hInt v, ← Finset.sum_sub_distrib]
    have hdecomp : ∑ v : V, Z v ω = ∑ S ∈ G.indepSets, γ S * ∑ v ∈ S, Z v ω := by
      simpa [hγ_vw] using (sum_indepSets_mul_sum (G := G) γ (fun v ↦ Z v ω)).symm
    have hzero_off : ∀ S ∈ G.indepSets, S ∉ ℐ → γ S * ∑ v ∈ S, Z v ω = 0 := by
      intro S hS hnot
      have hcases : ¬ (0 < γ S ∧ 0 < WS S) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hS, h⟩)
      rcases (hγ_nn S hS).eq_or_lt with hγ0 | hγ_pos
      · simp [← hγ0]
      · have hWS0 : WS S = 0 := le_antisymm
          (le_of_not_gt fun hgt ↦ hcases ⟨hγ_pos, hgt⟩)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hW_v0 : ∀ v ∈ S, W v = 0 := fun v hv ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ sq_nonneg (b w - a w)).mp hWS0 v hv
        simp [Finset.sum_eq_zero fun v hv ↦ hω v (hW_v0 v hv)]
    have hℐ_eq : ∑ S ∈ G.indepSets, γ S * ∑ v ∈ S, Z v ω = ∑ S ∈ ℐ, γ S * ∑ v ∈ S, Z v ω :=
      (Finset.sum_subset (Finset.filter_subset _ _) hzero_off).symm
    rw [hZ_sum, hdecomp, hℐ_eq]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hsqrt_ne : Real.sqrt (WS S) ≠ 0 := (Real.sqrt_pos.mpr (Finset.mem_filter.mp hS).2.2).ne'
    dsimp only [q]; field_simp [hB_pos.ne', hsqrt_ne]
  have hSub_S : ∀ S ∈ ℐ, HasSubgaussianMGF (fun ω ↦ ∑ v ∈ S, Z v ω)
      (∑ v : S, (‖b v.1 - a v.1‖₊ / 2) ^ 2) μ := by
    intro S hS
    have hS_ind : G.IsIndepSet (S : Set V) :=
      SimpleGraph.mem_indepSets_iff.mp (Finset.mem_filter.mp hS).1
    let φ : S → ℝ → ℝ := fun v x ↦ x - μ[X v.1]
    have hInd_S : iIndepFun (fun v : S ↦ φ v ∘ X v.1) μ :=
      (hX.iIndepFun_indepSet hS_ind).comp φ fun _ ↦ measurable_id.sub_const _
    have hSub_v : ∀ v ∈ (Finset.univ : Finset S),
        HasSubgaussianMGF (φ v ∘ X v.1) ((‖b v.1 - a v.1‖₊ / 2) ^ 2) μ :=
      fun v _ ↦ hasSubgaussianMGF_of_mem_Icc (hmeas v.1).aemeasurable (hb v.1)
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hInd_S hSub_v
    have hfn : (fun ω ↦ ∑ v : S, (φ v ∘ X v.1) ω) = fun ω ↦ ∑ v ∈ S, Z v ω := by
      ext ω; exact Finset.sum_coe_sort S fun v ↦ Z v ω
    rwa [hfn] at hsum
  have hMGF_S : ∀ S ∈ ℐ,
      Integrable (fun ω ↦ Real.exp (s * B / Real.sqrt (WS S) * ∑ v ∈ S, Z v ω)) μ ∧
      ∫ ω, Real.exp (s * B / Real.sqrt (WS S) * ∑ v ∈ S, Z v ω) ∂μ ≤
        Real.exp (s ^ 2 * B ^ 2 / 8) := by
    intro S hS
    have hWS_pos : 0 < WS S := (Finset.mem_filter.mp hS).2.2
    let tS : ℝ := s * B / Real.sqrt (WS S)
    have hsub := hSub_S S hS
    refine ⟨hsub.integrable_exp_mul tS, ?_⟩
    have hle := hsub.mgf_le tS
    have hparam : ((∑ v : S, (‖b v.1 - a v.1‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = WS S / 4 := by
      push_cast
      rw [Finset.sum_coe_sort S fun v ↦ (‖b v - a v‖ / 2) ^ 2, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hab v))]
      dsimp only [W]; ring
    have hexp_eq : ((∑ v : S, (‖b v.1 - a v.1‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * tS ^ 2 / 2 =
        s ^ 2 * B ^ 2 / 8 := by
      rw [hparam]; dsimp only [tS]
      rw [div_pow, Real.sq_sqrt hWS_pos.le]
      field_simp [hWS_pos.ne']; ring
    rwa [hexp_eq] at hle
  have hJensen : ∀ᵐ ω ∂μ,
      Real.exp (s * ((∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω])) ≤
        ∑ S ∈ ℐ, q S * Real.exp (s * B / Real.sqrt (WS S) * ∑ v ∈ S, Z v ω) := by
    filter_upwards [hsum_eq] with ω hω
    rw [hω, Finset.mul_sum]
    have hmul : (∑ S ∈ ℐ, s * (q S * ((B / Real.sqrt (WS S)) * ∑ v ∈ S, Z v ω))) =
        ∑ S ∈ ℐ, q S • ((s * B / Real.sqrt (WS S)) * ∑ v ∈ S, Z v ω) := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [smul_eq_mul]; ring
    rw [hmul]
    refine (convexOn_exp.map_sum_le hq_nn hq_sum fun _ _ ↦ Set.mem_univ _).trans_eq ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]
  have hInt_L : Integrable
      (fun ω ↦ Real.exp (s * ((∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω]))) μ := by
    have hbd : ∀ᵐ ω ∂μ,
        (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω] ∈
          Set.Icc ((∑ v : V, a v) - μ[fun ω ↦ ∑ v : V, X v ω])
            ((∑ v : V, b v) - μ[fun ω ↦ ∑ v : V, X v ω]) := by
      have hall := (Filter.eventually_all_finset (Finset.univ : Finset V)).mpr fun v _ ↦ hb v
      filter_upwards [hall] with ω hω
      exact ⟨sub_le_sub_right (Finset.sum_le_sum fun v hv ↦ (hω v hv).1) _,
        sub_le_sub_right (Finset.sum_le_sum fun v hv ↦ (hω v hv).2) _⟩
    have hmeas_sum : Measurable (fun ω ↦ (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω]) :=
      (Finset.measurable_fun_sum Finset.univ fun v _ ↦ hmeas v).sub_const _
    exact integrable_exp_mul_of_mem_Icc hmeas_sum.aemeasurable hbd
  have hInt_R : Integrable
      (fun ω ↦ ∑ S ∈ ℐ, q S * Real.exp (s * B / Real.sqrt (WS S) * ∑ v ∈ S, Z v ω)) μ :=
    integrable_finsetSum ℐ fun S hS ↦ (hMGF_S S hS).1.const_mul (q S)
  have hMGF_B : mgf (fun ω ↦ (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω]) μ s ≤
      Real.exp (s ^ 2 * B ^ 2 / 8) := by
    calc
      mgf (fun ω ↦ (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω]) μ s
        ≤ ∫ ω, ∑ S ∈ ℐ, q S * Real.exp (s * B / Real.sqrt (WS S) * ∑ v ∈ S, Z v ω) ∂μ :=
            integral_mono_ae hInt_L hInt_R hJensen
      _ = ∑ S ∈ ℐ, q S * ∫ ω, Real.exp (s * B / Real.sqrt (WS S) * ∑ v ∈ S, Z v ω) ∂μ := by
            rw [integral_finsetSum ℐ fun S hS ↦ (hMGF_S S hS).1.const_mul (q S)]
            exact Finset.sum_congr rfl fun S _ ↦ integral_const_mul _ _
      _ ≤ ∑ S ∈ ℐ, q S * Real.exp (s ^ 2 * B ^ 2 / 8) :=
            Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (hMGF_S S hS).2 (hq_nn S hS)
      _ = Real.exp (s ^ 2 * B ^ 2 / 8) := by rw [← Finset.sum_mul, hq_sum, one_mul]
  have hCS : B ^ 2 ≤ G.fractionalChromaticNumber * ∑ v : V, W v := by
    have hB_eq : B = ∑ S ∈ ℐ, Real.sqrt (γ S) * Real.sqrt (γ S * WS S) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hγS_pos : 0 < γ S := (Finset.mem_filter.mp hS).2.1
      rw [Real.sqrt_mul hγS_pos.le, ← mul_assoc, Real.mul_self_sqrt hγS_pos.le]
    have h1 : ∑ S ∈ ℐ, Real.sqrt (γ S) ^ 2 ≤ G.fractionalChromaticNumber := by
      calc
        ∑ S ∈ ℐ, Real.sqrt (γ S) ^ 2 = ∑ S ∈ ℐ, γ S :=
          Finset.sum_congr rfl fun S hS ↦ Real.sq_sqrt (Finset.mem_filter.mp hS).2.1.le
        _ ≤ ∑ S ∈ G.indepSets, γ S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun S hS _ ↦ hγ_nn S hS
        _ ≤ G.fractionalChromaticNumber := hγ_tot
    have h2 : ∑ S ∈ ℐ, Real.sqrt (γ S * WS S) ^ 2 ≤ ∑ v : V, W v := by
      calc
        ∑ S ∈ ℐ, Real.sqrt (γ S * WS S) ^ 2 = ∑ S ∈ ℐ, γ S * WS S :=
          Finset.sum_congr rfl fun S hS ↦ Real.sq_sqrt
            (mul_nonneg (Finset.mem_filter.mp hS).2.1.le (Finset.mem_filter.mp hS).2.2.le)
        _ ≤ ∑ S ∈ G.indepSets, γ S * WS S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun S hS _ ↦ mul_nonneg (hγ_nn S hS) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = ∑ v : V, G.vertexWeight γ v * W v := sum_indepSets_mul_sum γ W
        _ = ∑ v : V, W v := Finset.sum_congr rfl fun v _ ↦ by rw [hγ_vw v, one_mul]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq ℐ (fun S ↦ Real.sqrt (γ S))
      (fun S ↦ Real.sqrt (γ S * WS S))
    rw [← hB_eq] at hsq
    exact hsq.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      G.fractionalChromaticNumber_nonneg)
  refine hMGF_B.trans (Real.exp_le_exp.mpr ?_)
  dsimp only [W] at hCS
  rw [mul_assoc (s ^ 2) G.fractionalChromaticNumber]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCS (sq_nonneg s)) (by norm_num)

/-- **Janson's dependency-graph sub-Gaussian MGF bound**: if `X : V → Ω → ℝ` has strong
dependency graph `G` under a probability measure `μ` and each coordinate satisfies
`X v ∈ [a v, b v]` almost everywhere, then the centered sum `∑ v, X v - μ[∑ v, X v]` has a
sub-Gaussian moment-generating function with variance proxy
`G.fractionalChromaticNumber * (∑ v, (b v - a v) ^ 2) / 4`. -/
theorem IsStrongDependencyGraph.hasSubgaussianMGF_sum_sub_integral
    {G : SimpleGraph V} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : V → Ω → ℝ} (hX : IsStrongDependencyGraph G X μ)
    {a b : V → ℝ} (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v)) :
    HasSubgaussianMGF (fun ω ↦ (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω])
      (Real.toNNReal (G.fractionalChromaticNumber * (∑ v : V, (b v - a v) ^ 2) / 4)) μ := by
  have hW_nn : 0 ≤ ∑ v : V, (b v - a v) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hW_nn.eq_or_lt with hW0 | hW_pos
  · have hc0 :
        Real.toNNReal (G.fractionalChromaticNumber * (∑ v : V, (b v - a v) ^ 2) / 4) = 0 := by
      rw [← hW0]; simp
    rw [hc0]
    exact hasSubgaussianMGF_sum_sub_zero_range hX.measurable hb hW0.symm
  · have hmeas : ∀ v : V, Measurable (X v) := hX.measurable
    have hbd : ∀ᵐ ω ∂μ,
        (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω] ∈
          Set.Icc ((∑ v : V, a v) - μ[fun ω ↦ ∑ v : V, X v ω])
            ((∑ v : V, b v) - μ[fun ω ↦ ∑ v : V, X v ω]) := by
      have hall := (Filter.eventually_all_finset (Finset.univ : Finset V)).mpr fun v _ ↦ hb v
      filter_upwards [hall] with ω hω
      exact ⟨sub_le_sub_right (Finset.sum_le_sum fun v hv ↦ (hω v hv).1) _,
        sub_le_sub_right (Finset.sum_le_sum fun v hv ↦ (hω v hv).2) _⟩
    have hmeas_sum : Measurable (fun ω ↦ (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω]) :=
      (Finset.measurable_fun_sum Finset.univ fun v _ ↦ hmeas v).sub_const _
    refine ⟨fun s ↦ integrable_exp_mul_of_mem_Icc hmeas_sum.aemeasurable hbd, fun s ↦ ?_⟩
    have hc_nn : 0 ≤ G.fractionalChromaticNumber * (∑ v : V, (b v - a v) ^ 2) / 4 :=
      div_nonneg (mul_nonneg G.fractionalChromaticNumber_nonneg hW_pos.le) (by norm_num)
    rw [Real.coe_toNNReal _ hc_nn]
    refine (mgf_sum_sub_integral_le_of_pos_range hX hb hW_pos s).trans_eq ?_
    congr 1; ring

/-- Moment-generating-function form of Janson's dependency-graph Hoeffding inequality. -/
theorem IsStrongDependencyGraph.mgf_sum_sub_integral_le
    {G : SimpleGraph V} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : V → Ω → ℝ} (hX : IsStrongDependencyGraph G X μ)
    {a b : V → ℝ} (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v)) (s : ℝ) :
    mgf (fun ω ↦ (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω]) μ s ≤
      Real.exp (s ^ 2 * G.fractionalChromaticNumber * (∑ v : V, (b v - a v) ^ 2) / 8) := by
  have hW_nn : 0 ≤ ∑ v : V, (b v - a v) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc_nn : 0 ≤ G.fractionalChromaticNumber * (∑ v : V, (b v - a v) ^ 2) / 4 :=
    div_nonneg (mul_nonneg G.fractionalChromaticNumber_nonneg hW_nn) (by norm_num)
  have hmgf := (hX.hasSubgaussianMGF_sum_sub_integral hb).mgf_le s
  rw [Real.coe_toNNReal _ hc_nn] at hmgf
  refine hmgf.trans_eq ?_
  congr 1; ring

private lemma measureReal_ge_le_exp_of_subgaussian {μ : Measure Ω} {Y : Ω → ℝ} {C δ : ℝ}
    (hC_nn : 0 ≤ C) (hY : HasSubgaussianMGF Y (Real.toNNReal (C / 4)) μ) (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ Y ω} ≤ Real.exp (-(2 * δ ^ 2) / C) := by
  have htail := hY.measure_ge_le hδ
  rw [Real.coe_toNNReal _ (div_nonneg hC_nn (by norm_num))] at htail
  refine htail.trans_eq ?_
  congr 1
  by_cases hC : C = 0
  · simp [hC]
  · field_simp [hC]; ring

/-- **Janson's dependency-graph Hoeffding upper-tail inequality**: for a random field
`X : V → Ω → ℝ` with strong dependency graph `G` under a probability measure `μ` and coordinate
bounds `X v ∈ [a v, b v]` almost everywhere, for every `δ ≥ 0`,
`μ.real {ω | μ[∑ v, X v] + δ ≤ ∑ v, X v} ≤
  exp (-(2 * δ ^ 2) / (G.fractionalChromaticNumber * ∑ v, (b v - a v) ^ 2))`. -/
theorem janson_dependency_hoeffding_upper_tail
    (G : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : V → Ω → ℝ) (hX : IsStrongDependencyGraph G X μ)
    {a b : V → ℝ} (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | μ[fun ω ↦ ∑ v : V, X v ω] + δ ≤ ∑ v : V, X v ω} ≤
      Real.exp (-(2 * δ ^ 2) / (G.fractionalChromaticNumber * ∑ v : V, (b v - a v) ^ 2)) := by
  have hC_nn : 0 ≤ G.fractionalChromaticNumber * ∑ v : V, (b v - a v) ^ 2 :=
    mul_nonneg G.fractionalChromaticNumber_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hset : {ω | μ[fun ω ↦ ∑ v : V, X v ω] + δ ≤ ∑ v : V, X v ω} =
      {ω | δ ≤ (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω]} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  exact measureReal_ge_le_exp_of_subgaussian hC_nn (hX.hasSubgaussianMGF_sum_sub_integral hb) hδ

/-- **Janson's dependency-graph Hoeffding lower-tail inequality**: for a random field
`X : V → Ω → ℝ` with strong dependency graph `G` under a probability measure `μ` and coordinate
bounds `X v ∈ [a v, b v]` almost everywhere, for every `δ ≥ 0`,
`μ.real {ω | ∑ v, X v ≤ μ[∑ v, X v] - δ} ≤
  exp (-(2 * δ ^ 2) / (G.fractionalChromaticNumber * ∑ v, (b v - a v) ^ 2))`. -/
theorem janson_dependency_hoeffding_lower_tail
    (G : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : V → Ω → ℝ) (hX : IsStrongDependencyGraph G X μ)
    {a b : V → ℝ} (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | ∑ v : V, X v ω ≤ μ[fun ω ↦ ∑ v : V, X v ω] - δ} ≤
      Real.exp (-(2 * δ ^ 2) / (G.fractionalChromaticNumber * ∑ v : V, (b v - a v) ^ 2)) := by
  have hC_nn : 0 ≤ G.fractionalChromaticNumber * ∑ v : V, (b v - a v) ^ 2 :=
    mul_nonneg G.fractionalChromaticNumber_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hset : {ω | ∑ v : V, X v ω ≤ μ[fun ω ↦ ∑ v : V, X v ω] - δ} =
      {ω | δ ≤ -((∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω])} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  exact measureReal_ge_le_exp_of_subgaussian hC_nn
    (hX.hasSubgaussianMGF_sum_sub_integral hb).neg hδ

/-- **Two-sided Janson dependency-graph Hoeffding/Chernoff inequality** (dot-notation form):
`μ.real {ω | δ ≤ |∑ v, X v - μ[∑ v, X v]|} ≤
  2 * exp (-(2 * δ ^ 2) / (G.fractionalChromaticNumber * ∑ v, (b v - a v) ^ 2))`. -/
theorem IsStrongDependencyGraph.fractionalChromaticNumber_chernoff_le
    {G : SimpleGraph V} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : V → Ω → ℝ} (hX : IsStrongDependencyGraph G X μ)
    {a b : V → ℝ} (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ |∑ v : V, X v ω - μ[fun ω ↦ ∑ v : V, X v ω]|} ≤
      2 * Real.exp (-(2 * δ ^ 2) / (G.fractionalChromaticNumber * ∑ v : V, (b v - a v) ^ 2)) := by
  have hup := janson_dependency_hoeffding_upper_tail G μ X hX hb hδ
  have hlo := janson_dependency_hoeffding_lower_tail G μ X hX hb hδ
  have hset1 : {ω | δ ≤ (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω]} =
      {ω | μ[fun ω ↦ ∑ v : V, X v ω] + δ ≤ ∑ v : V, X v ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hset2 : {ω | δ ≤ -((∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω])} =
      {ω | ∑ v : V, X v ω ≤ μ[fun ω ↦ ∑ v : V, X v ω] - δ} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  calc
    μ.real {ω | δ ≤ |∑ v : V, X v ω - μ[fun ω ↦ ∑ v : V, X v ω]|}
      ≤ μ.real {ω | δ ≤ (∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω]} +
          μ.real {ω | δ ≤ -((∑ v : V, X v ω) - μ[fun ω ↦ ∑ v : V, X v ω])} :=
          TauCeti.measureReal_le_abs_le_add
    _ = μ.real {ω | μ[fun ω ↦ ∑ v : V, X v ω] + δ ≤ ∑ v : V, X v ω} +
          μ.real {ω | ∑ v : V, X v ω ≤ μ[fun ω ↦ ∑ v : V, X v ω] - δ} := by
          rw [hset1, hset2]
    _ ≤ _ := (add_le_add hup hlo).trans_eq (by ring)

/-- **Two-sided Janson dependency-graph Hoeffding/Chernoff inequality**: for a random field
`X : V → Ω → ℝ` with strong dependency graph `G` under a probability measure `μ` and coordinate
bounds `X v ∈ [a v, b v]` almost everywhere, for every `δ ≥ 0`,
`μ.real {ω | δ ≤ |∑ v, X v - μ[∑ v, X v]|} ≤
  2 * exp (-(2 * δ ^ 2) / (G.fractionalChromaticNumber * ∑ v, (b v - a v) ^ 2))`. -/
theorem janson_dependency_hoeffding_abs_le
    (G : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : V → Ω → ℝ) (hX : IsStrongDependencyGraph G X μ)
    {a b : V → ℝ} (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ |∑ v : V, X v ω - μ[fun ω ↦ ∑ v : V, X v ω]|} ≤
      2 * Real.exp (-(2 * δ ^ 2) / (G.fractionalChromaticNumber * ∑ v : V, (b v - a v) ^ 2)) :=
  hX.fractionalChromaticNumber_chernoff_le hb hδ

private lemma exp_neg_fractionalChromaticNumber_le_card {α : Type*} [Fintype α]
    {G : SimpleGraph V} (c : G.Coloring α) {a b : V → ℝ} (δ : ℝ) :
    Real.exp (-(2 * δ ^ 2) / (G.fractionalChromaticNumber * ∑ v : V, (b v - a v) ^ 2)) ≤
      Real.exp (-(2 * δ ^ 2) / ((Fintype.card α : ℝ) * ∑ v : V, (b v - a v) ^ 2)) := by
  let Wtot : ℝ := ∑ v : V, (b v - a v) ^ 2
  have hW_nn : 0 ≤ Wtot := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hW_nn.eq_or_lt with hW0 | hW_pos
  · change Real.exp (-(2 * δ ^ 2) / (G.fractionalChromaticNumber * Wtot)) ≤
        Real.exp (-(2 * δ ^ 2) / ((Fintype.card α : ℝ) * Wtot))
    rw [← hW0]; simp
  · have hex_v : Nonempty V := by
      by_contra hnone
      have : IsEmpty V := not_nonempty_iff.mp hnone
      simp [Wtot] at hW_pos
    obtain ⟨v₀⟩ := hex_v
    obtain ⟨γ, hγ, hγ_tot⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
    have hχ_ge1 : 1 ≤ G.fractionalChromaticNumber := by
      rw [← hγ_tot]
      exact (hγ.one_le_vertexWeight v₀).trans (SimpleGraph.vertexWeight_le_totalWeight hγ.1 v₀)
    have hden_pos : 0 < G.fractionalChromaticNumber * Wtot :=
      mul_pos (lt_of_lt_of_le zero_lt_one hχ_ge1) hW_pos
    have hden_le : G.fractionalChromaticNumber * Wtot ≤ (Fintype.card α : ℝ) * Wtot :=
      mul_le_mul_of_nonneg_right c.fractionalChromaticNumber_le hW_pos.le
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * δ ^ 2) hden_pos hden_le
    refine Real.exp_le_exp.mpr ?_
    simpa [neg_div] using neg_le_neg hdiv

/-- Proper-coloring upper-tail specialization of Janson's dependency-graph Hoeffding inequality,
bounding `χ_f(G)` above by `Fintype.card α` for any `c : G.Coloring α`. -/
theorem janson_coloring_hoeffding_upper_tail
    (G : SimpleGraph V) {α : Type*} [Fintype α] (c : G.Coloring α)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : V → Ω → ℝ) (hX : IsStrongDependencyGraph G X μ)
    {a b : V → ℝ} (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | μ[fun ω ↦ ∑ v : V, X v ω] + δ ≤ ∑ v : V, X v ω} ≤
      Real.exp (-(2 * δ ^ 2) / ((Fintype.card α : ℝ) * ∑ v : V, (b v - a v) ^ 2)) :=
  (janson_dependency_hoeffding_upper_tail G μ X hX hb hδ).trans
    (exp_neg_fractionalChromaticNumber_le_card c δ)

/-- Proper-coloring lower-tail specialization of Janson's dependency-graph Hoeffding inequality,
bounding `χ_f(G)` above by `Fintype.card α` for any `c : G.Coloring α`. -/
theorem janson_coloring_hoeffding_lower_tail
    (G : SimpleGraph V) {α : Type*} [Fintype α] (c : G.Coloring α)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : V → Ω → ℝ) (hX : IsStrongDependencyGraph G X μ)
    {a b : V → ℝ} (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | ∑ v : V, X v ω ≤ μ[fun ω ↦ ∑ v : V, X v ω] - δ} ≤
      Real.exp (-(2 * δ ^ 2) / ((Fintype.card α : ℝ) * ∑ v : V, (b v - a v) ^ 2)) :=
  (janson_dependency_hoeffding_lower_tail G μ X hX hb hδ).trans
    (exp_neg_fractionalChromaticNumber_le_card c δ)

/-- Proper-coloring two-sided specialization of Janson's dependency-graph Hoeffding inequality,
bounding `χ_f(G)` above by `Fintype.card α` for any `c : G.Coloring α`. -/
theorem janson_coloring_hoeffding_abs_le
    (G : SimpleGraph V) {α : Type*} [Fintype α] (c : G.Coloring α)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : V → Ω → ℝ) (hX : IsStrongDependencyGraph G X μ)
    {a b : V → ℝ} (hb : ∀ v, ∀ᵐ ω ∂μ, X v ω ∈ Set.Icc (a v) (b v))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ |∑ v : V, X v ω - μ[fun ω ↦ ∑ v : V, X v ω]|} ≤
      2 * Real.exp (-(2 * δ ^ 2) / ((Fintype.card α : ℝ) * ∑ v : V, (b v - a v) ^ 2)) :=
  (janson_dependency_hoeffding_abs_le G μ X hX hb hδ).trans
    (mul_le_mul_of_nonneg_left (exp_neg_fractionalChromaticNumber_le_card c δ) zero_le_two)

end MainTheorems

section Witnesses

open unitInterval

/-- Positive non-vacuity witness on the two-block moving conjunction field over `Fin 4` and the
induced nearest-neighbor path graph `SimpleGraph.natLineGraph.comap Fin.val`, showing genuine
dependence (`¬ IsStrongDependencyGraph ⊥ X μ`), exact fractional chromatic number `2`, strictly
positive tail probability `≥ 1 / 32`, and nontrivial exponential concentration `< 1`. -/
theorem exists_movingConjField_janson_hoeffding_witness :
    let p : I := ⟨1 / 2, by norm_num⟩
    let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p
    let G : SimpleGraph (Fin 4) := SimpleGraph.natLineGraph.comap Fin.val
    let X : Fin 4 → (ℕ → Bool) → ℝ := fun i ω ↦ if movingConjField i.val ω then 1 else 0
    IsProbabilityMeasure μ ∧
      IsStrongDependencyGraph G X μ ∧
      ¬ IsStrongDependencyGraph (⊥ : SimpleGraph (Fin 4)) X μ ∧
      G.fractionalChromaticNumber = 2 ∧
      μ[fun ω ↦ ∑ i : Fin 4, X i ω] = 1 ∧
      0 < μ.real {ω | μ[fun ω ↦ ∑ i : Fin 4, X i ω] + 3 ≤ ∑ i : Fin 4, X i ω} ∧
      μ.real {ω | μ[fun ω ↦ ∑ i : Fin 4, X i ω] + 3 ≤ ∑ i : Fin 4, X i ω} ≤
        Real.exp (-(2 * (3 : ℝ) ^ 2) /
          (G.fractionalChromaticNumber * ∑ _i : Fin 4, (1 - 0 : ℝ) ^ 2)) ∧
      Real.exp (-(2 * (3 : ℝ) ^ 2) /
        (G.fractionalChromaticNumber * ∑ _i : Fin 4, (1 - 0 : ℝ) ^ 2)) < 1 := by
  let p : I := ⟨1 / 2, by norm_num⟩
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p
  let G : SimpleGraph (Fin 4) := SimpleGraph.natLineGraph.comap Fin.val
  let X : Fin 4 → (ℕ → Bool) → ℝ := fun i ω ↦ if movingConjField i.val ω then 1 else 0
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hdep : IsStrongDependencyGraph G X μ :=
    ((isStrongDependencyGraph_natLineGraph_movingConjField p).comap Fin.val_injective).comp
      (φ := fun (_ : Fin 4) (b : Bool) ↦ if b then (1 : ℝ) else 0)
      fun _ ↦ measurable_of_countable _
  have hnot_bot : ¬ IsStrongDependencyGraph (⊥ : SimpleGraph (Fin 4)) X μ := by
    intro hbot
    have h01 := hbot.indepFun (by simp) (by decide : (0 : Fin 4) ≠ 1)
    have hmul := h01.measure_inter_preimage_eq_mul {1} {1}
      (measurableSet_singleton 1) (measurableSet_singleton 1)
    have hpre0 : X 0 ⁻¹' {1} = movingConjField 0 ⁻¹' {true} := by ext ω; simp [X]
    have hpre1 : X 1 ⁻¹' {1} = movingConjField 1 ⁻¹' {true} := by ext ω; simp [X]
    rw [hpre0, hpre1, measure_movingConjField_zero_inter_one_true_half,
      measure_movingConjField_zero_true_half, measure_movingConjField_one_true_half] at hmul
    have hreal := congrArg ENNReal.toReal hmul
    simp only [ENNReal.toReal_mul] at hreal
    norm_num at hreal
  have hcol : G.Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} huv hEq ↦ by
      have hadj : |(u.val : ℤ) - v.val| = 1 := SimpleGraph.natLineGraph_adj.mp huv
      have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val hEq
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hadj
      omega
  have hχ_le : G.fractionalChromaticNumber ≤ 2 := by simpa using hcol.fractionalChromaticNumber_le
  have hχ_ge : 2 ≤ G.fractionalChromaticNumber := by
    let ν : Fin 4 → ℝ := fun i ↦ if i = 0 ∨ i = 1 then 1 else 0
    have hν : G.IsFractionalClique ν := by
      refine ⟨fun i ↦ by dsimp [ν]; split_ifs <;> norm_num, fun S hS ↦ ?_⟩
      rw [SimpleGraph.mem_indepSets_iff] at hS
      have hnot_both : ¬ ((0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S) := fun ⟨h0, h1⟩ ↦
        hS h0 h1 (by decide) (by norm_num [G, SimpleGraph.natLineGraph_adj])
      let S01 := S.filter (fun i : Fin 4 ↦ i = 0 ∨ i = 1)
      have hsub : S01 ⊆ {0, 1} := fun i hi ↦ by
        rcases (Finset.mem_filter.mp hi).2 with rfl | rfl <;> simp
      have hsum_eq : ∑ i ∈ S, ν i = (S01.card : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not S (fun i : Fin 4 ↦ i = 0 ∨ i = 1) ν]
        have h1 : ∑ i ∈ S01, ν i = (S01.card : ℝ) := by
          trans ∑ _i ∈ S01, (1 : ℝ)
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [ν, (Finset.mem_filter.mp hi).2]
          · simp
        have h2 : ∑ i ∈ S.filter (fun i : Fin 4 ↦ ¬ (i = 0 ∨ i = 1)), ν i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [ν, (Finset.mem_filter.mp hi).2]
        linarith
      have hcard : S01.card ≤ 1 := by
        by_contra hgt
        have heq := Finset.eq_of_subset_of_card_le hsub (by simpa using show 2 ≤ S01.card by omega)
        have hm0 : (0 : Fin 4) ∈ S01 := by rw [heq]; simp
        have hm1 : (1 : Fin 4) ∈ S01 := by rw [heq]; simp
        exact hnot_both ⟨(Finset.mem_filter.mp hm0).1, (Finset.mem_filter.mp hm1).1⟩
      rw [hsum_eq]; exact_mod_cast hcard
    have hsum_ν : ∑ i : Fin 4, ν i = 2 := by rw [Fin.sum_univ_four]; norm_num [ν]
    rw [← G.fractionalCliqueNumber_eq_fractionalChromaticNumber, ← hsum_ν]
    exact SimpleGraph.le_fractionalCliqueNumber_of_isFractionalClique hν
  have hχ : G.fractionalChromaticNumber = 2 := le_antisymm hχ_le hχ_ge
  have hmean_i : ∀ i : Fin 4, μ[X i] = 1 / 4 := fun i ↦ by
    have hind : X i = (movingConjField i.val ⁻¹' {true}).indicator (1 : (ℕ → Bool) → ℝ) := by
      ext ω; simp [X, Set.indicator]
    have hmeas_pre : MeasurableSet (movingConjField i.val ⁻¹' ({true} : Set Bool)) :=
      measurable_movingConjField i.val (measurableSet_singleton true)
    rw [hind, integral_indicator_one hmeas_pre, Measure.real,
      measure_movingConjField_true_half i.val]
    norm_num
  have hInt : ∀ i : Fin 4, Integrable (X i) μ := fun i ↦
    Integrable.of_mem_Icc 0 1 (hdep.measurable i).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ by dsimp [X]; split_ifs <;> norm_num)
  have hmean : μ[fun ω ↦ ∑ i : Fin 4, X i ω] = 1 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hInt i]
    simp_rw [hmean_i]; norm_num
  have hb : ∀ i : Fin 4, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    Filter.Eventually.of_forall fun ω ↦ by dsimp [X]; split_ifs <;> norm_num
  have htail_pos : 0 < μ.real {ω | μ[fun ω ↦ ∑ i : Fin 4, X i ω] + 3 ≤ ∑ i : Fin 4, X i ω} := by
    let E : Set (ℕ → Bool) :=
      (({0, 1, 2, 3, 4} : Finset ℕ) : Set ℕ).pi fun _ ↦ ({true} : Set Bool)
    have hE_sub : E ⊆ {ω | μ[fun ω ↦ ∑ i : Fin 4, X i ω] + 3 ≤ ∑ i : Fin 4, X i ω} := by
      intro ω hω; rw [hmean]
      have hω_at : ∀ k ∈ ({0, 1, 2, 3, 4} : Finset ℕ), ω k = true := fun k hk ↦
        Set.mem_singleton_iff.mp (hω k (Finset.mem_coe.mpr hk))
      have hM : ∀ i : Fin 4, movingConjField i.val ω = true := fun i ↦ by
        fin_cases i <;>
          simp [movingConjField_apply, hω_at 0 (by simp), hω_at 1 (by simp),
            hω_at 2 (by simp), hω_at 3 (by simp), hω_at 4 (by simp)]
      simp only [Set.mem_ofPred_eq, X, hM, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      norm_num
    have hE_meas : μ E = (1 / 32 : ENNReal) := by
      dsimp only [E, μ]
      rw [Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true]
      have hber : bernoulliMeasure true false p {true} = 1 / 2 := by
        rw [bernoulliMeasure_apply_of_mem_of_notMem p
          (measurableSet_singleton true) rfl (by decide)]
        have hnn : toNNReal p = (2 : NNReal)⁻¹ := by ext; norm_num [p, coe_toNNReal]
        rw [hnn, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, one_div]
      simp_rw [hber]
      have hcard : ({0, 1, 2, 3, 4} : Finset ℕ).card = 5 := by decide
      rw [Finset.prod_const, hcard, one_div, ← ENNReal.inv_pow]; norm_num
    have hE_real : 0 < μ.real E := by rw [Measure.real, hE_meas]; norm_num
    exact lt_of_lt_of_le hE_real (measureReal_mono hE_sub)
  have hupper := janson_dependency_hoeffding_upper_tail G μ X hdep hb (by norm_num : (0 : ℝ) ≤ 3)
  have hexp_lt : Real.exp (-(2 * (3 : ℝ) ^ 2) /
      (G.fractionalChromaticNumber * ∑ _i : Fin 4, (1 - 0 : ℝ) ^ 2)) < 1 := by
    rw [hχ]; norm_num [Real.exp_lt_one_iff]
  exact ⟨hprob, hdep, hnot_bot, hχ, hmean, htail_pos, hupper, hexp_lt⟩

/-- Sharpness witness on `K_2 = (⊤ : SimpleGraph (Fin 2))`: identical fair Bernoulli variables
violate the independent (`χ_f = 1`) Hoeffding bound (`e^{-1} < 1/2`) while satisfying
`IsStrongDependencyGraph ⊤ X μ` and the true `χ_f(K_2) = 2` Janson bound (`1/2 ≤ e^{-1/2}`). -/
theorem exists_k2_janson_hoeffding_sharpness_witness :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let X : Fin 2 → Bool → ℝ := fun _ b ↦ if b then 1 else 0
    IsProbabilityMeasure μ ∧
      IsStrongDependencyGraph (⊤ : SimpleGraph (Fin 2)) X μ ∧
      (∀ v : Fin 2, ∀ᵐ b ∂μ, X v b ∈ Set.Icc (0 : ℝ) 1) ∧
      μ[fun b ↦ ∑ v : Fin 2, X v b] = 1 ∧
      μ.real {b | μ[fun b ↦ ∑ v : Fin 2, X v b] + 1 ≤ ∑ v : Fin 2, X v b} = 1 / 2 ∧
      Real.exp (-(2 * (1 : ℝ) ^ 2) / ((⊥ : SimpleGraph (Fin 2)).fractionalChromaticNumber *
        ∑ _v : Fin 2, (1 - 0 : ℝ) ^ 2)) <
        μ.real {b | μ[fun b ↦ ∑ v : Fin 2, X v b] + 1 ≤ ∑ v : Fin 2, X v b} ∧
      μ.real {b | μ[fun b ↦ ∑ v : Fin 2, X v b] + 1 ≤ ∑ v : Fin 2, X v b} ≤
        Real.exp (-(2 * (1 : ℝ) ^ 2) / ((⊤ : SimpleGraph (Fin 2)).fractionalChromaticNumber *
          ∑ _v : Fin 2, (1 - 0 : ℝ) ^ 2)) := by
  let p : I := ⟨1 / 2, by norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  let X : Fin 2 → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hdep : IsStrongDependencyGraph (⊤ : SimpleGraph (Fin 2)) X μ := by
    rw [isStrongDependencyGraph_iff]
    refine ⟨fun _ ↦ measurable_of_countable _, fun A B hAB hadj ↦ ?_⟩
    have hAB_empty : A = ∅ ∨ B = ∅ := by
      by_contra hne; push Not at hne
      obtain ⟨a, ha⟩ := hne.1; obtain ⟨b, hb⟩ := hne.2
      exact hadj a ha b hb fun h ↦ Finset.disjoint_left.mp hAB ha (h ▸ hb)
    let c₀ : (∅ : Finset (Fin 2)) → ℝ := fun a ↦ False.elim (Finset.notMem_empty a.1 a.2)
    rcases hAB_empty with rfl | rfl
    · have hfun : (fun (b : Bool) (a : (∅ : Finset (Fin 2))) ↦ X a.1 b) = fun _ ↦ c₀ :=
        funext₂ fun _ a ↦ False.elim (Finset.notMem_empty a.1 a.2)
      rw [hfun]; exact indepFun_const_left c₀ _
    · have hfun : (fun (b : Bool) (a : (∅ : Finset (Fin 2))) ↦ X a.1 b) = fun _ ↦ c₀ :=
        funext₂ fun _ a ↦ False.elim (Finset.notMem_empty a.1 a.2)
      rw [hfun]; exact indepFun_const_right _ c₀
  have hb : ∀ v : Fin 2, ∀ᵐ b ∂μ, X v b ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦
    Filter.Eventually.of_forall fun b ↦ by dsimp [X]; cases b <;> norm_num
  have hmean : μ[fun b ↦ ∑ v : Fin 2, X v b] = 1 := by
    rw [integral_bernoulliMeasure]; norm_num [p, X, Fin.sum_univ_two]
  have htail : μ.real {b | μ[fun b ↦ ∑ v : Fin 2, X v b] + 1 ≤ ∑ v : Fin 2, X v b} = 1 / 2 := by
    have hset : {b : Bool | μ[fun b ↦ ∑ v : Fin 2, X v b] + 1 ≤ ∑ v : Fin 2, X v b} = {true} := by
      ext b; rw [hmean]; cases b <;> simp [X]; norm_num
    rw [hset, bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
      rfl (by decide)]
  have hexp_lt : Real.exp (-(2 * (1 : ℝ) ^ 2) /
      ((⊥ : SimpleGraph (Fin 2)).fractionalChromaticNumber * ∑ _v : Fin 2, (1 - 0 : ℝ) ^ 2)) <
      μ.real {b | μ[fun b ↦ ∑ v : Fin 2, X v b] + 1 ≤ ∑ v : Fin 2, X v b} := by
    rw [htail, SimpleGraph.fractionalChromaticNumber_bot_fin_two]
    have hexp_half : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hexp_one : (2 : ℝ) < Real.exp 1 := by
      have hsq : (3 / 2 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]; linarith
    simpa [Fin.sum_univ_two] using hinv
  have hupper := janson_dependency_hoeffding_upper_tail (⊤ : SimpleGraph (Fin 2)) μ X hdep hb
    (by norm_num : (0 : ℝ) ≤ 1)
  exact ⟨hprob, hdep, hb, hmean, htail, hexp_lt, hupper⟩

end Witnesses

end ProbabilityTheory
