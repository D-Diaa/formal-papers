module

public import PaperLib.Combinatorics.SpectralGraph.MedianEigenvalues.Basic
public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Mathlib.Combinatorics.SimpleGraph.Matching

import PaperLib.Combinatorics.SpectralGraph.MedianEigenvalues.MomentsIntegrality
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Average Energy, McClelland Rigidity, and the Li–Li–Shi–Gutman Bound

This module develops the average energy (energy per vertex) `PaperLib.SimpleGraph.averageEnergy` of
a finite simple graph, its zero-trace positive- and negative-part spectral representations,
half-energy subset sum bounds, the Li–Li–Shi–Gutman inequality bounding both median eigenvalues in
absolute value by `PaperLib.SimpleGraph.averageEnergy`, McClelland's `√d` upper bound under
`G.averageDegree ≤ d` together with complete equality rigidity (edgeless graphs at `d = 0` and
spanning matchings / `1`-regular graphs at `d = 1`, hence strict inequality `< √d` for all `1 < d`),
average-degree median eigenvalue corollaries, and concrete evaluations on
`⊤ : SimpleGraph (Fin 2)` ($K_2$) and `⊤ : SimpleGraph (Fin 3)` ($K_3$).

## Main declarations

- **Average energy and zero-trace spectral representations**:
  `PaperLib.SimpleGraph.averageEnergy`, `PaperLib.SimpleGraph.averageEnergy_def`,
  `PaperLib.SimpleGraph.averageEnergy_congr_decidable`,
  `PaperLib.SimpleGraph.averageEnergy_eq_sum_abs_div`,
  `PaperLib.SimpleGraph.averageEnergy_mul_card_eq_energy`,
  `PaperLib.SimpleGraph.averageEnergy_nonneg`, `PaperLib.SimpleGraph.averageEnergy_bot`,
  `PaperLib.SimpleGraph.averageEnergy_eq_zero_of_isEmpty`,
  `PaperLib.SimpleGraph.averageEnergy_eq_zero_iff_eq_bot`,
  `PaperLib.SimpleGraph.Iso.averageEnergy_eq`,
  `PaperLib.SimpleGraph.energy_eq_two_mul_sum_filter_pos`,
  `PaperLib.SimpleGraph.energy_eq_two_mul_sum_filter_nonneg`,
  `PaperLib.SimpleGraph.energy_eq_neg_two_mul_sum_filter_neg`,
  `PaperLib.SimpleGraph.energy_eq_neg_two_mul_sum_filter_nonpos`,
  `PaperLib.SimpleGraph.averageEnergy_eq_two_div_card_mul_sum_filter_nonneg`,
  `PaperLib.SimpleGraph.averageEnergy_eq_neg_two_div_card_mul_sum_filter_nonpos`,
  `PaperLib.SimpleGraph.abs_sum_adjEigenvalues_le_half_energy`,
  `PaperLib.SimpleGraph.abs_sum_adjEigenvalues_le_half_averageEnergy_mul_card`.
- **Li–Li–Shi–Gutman median-eigenvalue bound**:
  `PaperLib.SimpleGraph.upperMedianEigenvalue_le_averageEnergy`,
  `PaperLib.SimpleGraph.neg_averageEnergy_le_lowerMedianEigenvalue`,
  `PaperLib.SimpleGraph.abs_upperMedianEigenvalue_le_averageEnergy`,
  `PaperLib.SimpleGraph.abs_lowerMedianEigenvalue_le_averageEnergy`.
- **McClelland bound, equality rigidity, and median-eigenvalue corollaries**:
  `PaperLib.SimpleGraph.top_isMatching_iff_isRegularOfDegree_one`,
  `PaperLib.SimpleGraph.top_isPerfectMatching_iff_isRegularOfDegree_one`,
  `PaperLib.SimpleGraph.averageEnergy_le_sqrt_averageDegree`,
  `PaperLib.SimpleGraph.averageEnergy_le_sqrt_of_averageDegree_le`,
  `PaperLib.SimpleGraph.averageEnergy_eq_sqrt_iff_isRegularOfDegree_one_of_averageDegree_le`,
  `PaperLib.SimpleGraph.averageEnergy_eq_sqrt_iff_of_averageDegree_le`,
  `PaperLib.SimpleGraph.averageEnergy_eq_sqrt_averageDegree_iff`,
  `PaperLib.SimpleGraph.averageEnergy_lt_sqrt_of_averageDegree_le`,
  `PaperLib.SimpleGraph.abs_upperMedianEigenvalue_le_sqrt_averageDegree`,
  `PaperLib.SimpleGraph.abs_lowerMedianEigenvalue_le_sqrt_averageDegree`,
  `PaperLib.SimpleGraph.abs_upperMedianEigenvalue_le_sqrt_of_averageDegree_le`,
  `PaperLib.SimpleGraph.abs_lowerMedianEigenvalue_le_sqrt_of_averageDegree_le`.
- **Concrete benchmark witnesses**:
  `PaperLib.SimpleGraph.averageEnergy_top_fin_two`,
  `PaperLib.SimpleGraph.energy_top_fin_three`,
  `PaperLib.SimpleGraph.averageEnergy_top_fin_three`,
  `PaperLib.SimpleGraph.averageEnergy_top_fin_three_lt_sqrt_two`.

## References

- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
- X. Li, Y. Shi, and I. Gutman, *Graph Energy*, Springer, 2012,
  `doi:10.1007/978-1-4614-4220-2`.
- B. J. McClelland, "Properties of the latent roots of a matrix: The estimation of π-electron
  energies," *J. Chem. Phys.* 54 (1971), 640–643, `doi:10.1063/1.1674889`.
- B. Mohar, "Median eigenvalues and the HOMO–LUMO index of graphs," *J. Combin. Theory Ser. B*
  112 (2015), 78–92, `doi:10.1016/j.jctb.2014.12.001`.
- D. Ye, Y. Yang, B. Mandal, and D. J. Klein, "Graph invertibility and median eigenvalues," *Linear
  Algebra Appl.* 513 (2017), 304–323, `doi:10.1016/j.laa.2016.10.020`.
-/

public section

open scoped Finset Matrix
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Average Energy and Zero-Trace Spectral Sum Identities -/

section AverageEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **average energy** (or *energy per vertex*) `ε(G) = E(G) / |V|` of a finite simple graph
`G`, defaulting to `0` on an empty vertex type via real division by `0`. -/
noncomputable def averageEnergy (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.energy / (Fintype.card V : ℝ)

/-- Definitional expansion of `PaperLib.SimpleGraph.averageEnergy`. -/
theorem averageEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    averageEnergy G = G.energy / (Fintype.card V : ℝ) := by
  rfl

/-- `PaperLib.SimpleGraph.averageEnergy` is independent of the `DecidableRel G.Adj` instance. -/
theorem averageEnergy_congr_decidable (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @averageEnergy V _ _ G d₁ = @averageEnergy V _ _ G d₂ := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- Expansion of `PaperLib.SimpleGraph.averageEnergy` as `(∑ i, |G.adjEigenvalues i|) / |V|`. -/
theorem averageEnergy_eq_sum_abs_div (G : SimpleGraph V) [DecidableRel G.Adj] :
    averageEnergy G =
      (∑ i : Fin (Fintype.card V), |G.adjEigenvalues i|) / (Fintype.card V : ℝ) := by
  rw [averageEnergy_def, G.energy_def]

/-- On a nonempty finite vertex type, multiplying `averageEnergy G` by `|V|` recovers `G.energy`. -/
theorem averageEnergy_mul_card_eq_energy [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    averageEnergy G * (Fintype.card V : ℝ) = G.energy := by
  rw [averageEnergy_def]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The average energy of any finite simple graph is nonnegative. -/
theorem averageEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ averageEnergy G := by
  rw [averageEnergy_def]
  exact div_nonneg G.energy_nonneg (Nat.cast_nonneg _)

/-- The edgeless graph `⊥` has zero average energy. -/
@[simp, grind =]
theorem averageEnergy_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    averageEnergy (⊥ : SimpleGraph V) = 0 := by
  rw [averageEnergy_def, energy_bot, zero_div]

/-- On an empty vertex type, the average energy of any simple graph is `0`. -/
@[simp]
theorem averageEnergy_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    averageEnergy G = 0 := by
  rw [averageEnergy_def, Fintype.card_eq_zero, Nat.cast_zero, div_zero]

/-- On a nonempty finite vertex type, `averageEnergy G = 0` if and only if `G = ⊥`. -/
@[simp, grind =]
theorem averageEnergy_eq_zero_iff_eq_bot [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    averageEnergy G = 0 ↔ G = ⊥ := by
  rw [averageEnergy_def, div_eq_zero_iff, G.energy_eq_zero_iff_eq_bot]
  exact or_iff_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Isomorphic finite simple graphs have equal average energy. -/
theorem Iso.averageEnergy_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    averageEnergy G = averageEnergy H := by
  rw [averageEnergy_def, averageEnergy_def, e.energy_eq, Fintype.card_congr e.toEquiv]

/-- Zero-trace positive-part formula for graph energy: `E(G) = 2 * ∑_{λᵢ ≥ 0} λᵢ`. -/
theorem energy_eq_two_mul_sum_filter_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy =
      2 * ∑ i ∈ Finset.univ.filter (fun i ↦ 0 ≤ G.adjEigenvalues i), G.adjEigenvalues i := by
  let P : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ 0 ≤ G.adjEigenvalues i
  have hzero : ∑ i ∈ P, G.adjEigenvalues i + ∑ i ∈ Pᶜ, G.adjEigenvalues i = 0 := by
    rw [Finset.sum_add_sum_compl]
    exact G.sum_adjEigenvalues_eq_zero
  have habs_pos : ∑ i ∈ P, |G.adjEigenvalues i| = ∑ i ∈ P, G.adjEigenvalues i := by
    refine Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg ?_
    exact (Finset.mem_filter.mp hi).2
  have habs_neg : ∑ i ∈ Pᶜ, |G.adjEigenvalues i| = -∑ i ∈ Pᶜ, G.adjEigenvalues i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : G.adjEigenvalues i < 0 := by
      simpa [P] using hi
    exact abs_of_neg hlt
  have htot :
      G.energy = ∑ i ∈ P, |G.adjEigenvalues i| + ∑ i ∈ Pᶜ, |G.adjEigenvalues i| := by
    rw [G.energy_def, ← Finset.sum_add_sum_compl P]
  linarith

/-- Zero-trace strict-positive-part formula for graph energy: `E(G) = 2 * ∑_{λᵢ > 0} λᵢ`. -/
theorem energy_eq_two_mul_sum_filter_pos (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy =
      2 * ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < G.adjEigenvalues i), G.adjEigenvalues i := by
  rw [energy_eq_two_mul_sum_filter_nonneg G]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (G.adjEigenvalues i) 0 with hlt | heq | hgt
  · simp [hlt.not_ge, hlt.not_gt]
  · simp [heq]
  · simp [hgt.le, hgt]

/-- Zero-trace nonpositive-part formula for graph energy: `E(G) = -2 * ∑_{λᵢ ≤ 0} λᵢ`. -/
theorem energy_eq_neg_two_mul_sum_filter_nonpos (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy =
      -2 * ∑ i ∈ Finset.univ.filter (fun i ↦ G.adjEigenvalues i ≤ 0), G.adjEigenvalues i := by
  let N : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ G.adjEigenvalues i ≤ 0
  have hzero : ∑ i ∈ N, G.adjEigenvalues i + ∑ i ∈ Nᶜ, G.adjEigenvalues i = 0 := by
    rw [Finset.sum_add_sum_compl]
    exact G.sum_adjEigenvalues_eq_zero
  have hcompl : Nᶜ = Finset.univ.filter (fun i ↦ 0 < G.adjEigenvalues i) := by
    ext i
    simp [N]
  have hpos := energy_eq_two_mul_sum_filter_pos G
  rw [← hcompl] at hpos
  linarith

/-- Zero-trace strict-negative-part formula for graph energy: `E(G) = -2 * ∑_{λᵢ < 0} λᵢ`. -/
theorem energy_eq_neg_two_mul_sum_filter_neg (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy =
      -2 * ∑ i ∈ Finset.univ.filter (fun i ↦ G.adjEigenvalues i < 0), G.adjEigenvalues i := by
  rw [energy_eq_neg_two_mul_sum_filter_nonpos G]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (G.adjEigenvalues i) 0 with hlt | heq | hgt
  · simp [hlt.le, hlt]
  · simp [heq]
  · simp [hgt.not_ge, hgt.not_gt]

/-- Positive spectral-sum identity for `PaperLib.SimpleGraph.averageEnergy`:
`ε(G) = (2 / |V|) * ∑_{λᵢ ≥ 0} λᵢ`. -/
theorem averageEnergy_eq_two_div_card_mul_sum_filter_nonneg (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    averageEnergy G =
      2 / (Fintype.card V : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i ↦ 0 ≤ G.adjEigenvalues i), G.adjEigenvalues i := by
  rw [averageEnergy_def, energy_eq_two_mul_sum_filter_nonneg G]
  ring

/-- Nonpositive spectral-sum identity for `PaperLib.SimpleGraph.averageEnergy`:
`ε(G) = -(2 / |V|) * ∑_{λᵢ ≤ 0} λᵢ`. -/
theorem averageEnergy_eq_neg_two_div_card_mul_sum_filter_nonpos (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    averageEnergy G =
      -(2 / (Fintype.card V : ℝ)) *
        ∑ i ∈ Finset.univ.filter (fun i ↦ G.adjEigenvalues i ≤ 0), G.adjEigenvalues i := by
  rw [averageEnergy_def, energy_eq_neg_two_mul_sum_filter_nonpos G]
  ring

/-- Half-energy subset bound: for every index subset `S : Finset (Fin (Fintype.card V))`,
`|∑ i ∈ S, G.adjEigenvalues i| ≤ G.energy / 2`. -/
theorem abs_sum_adjEigenvalues_le_half_energy (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Fin (Fintype.card V))) :
    |∑ i ∈ S, G.adjEigenvalues i| ≤ G.energy / 2 := by
  have hzero : ∑ i ∈ S, G.adjEigenvalues i + ∑ i ∈ Sᶜ, G.adjEigenvalues i = 0 := by
    rw [Finset.sum_add_sum_compl]
    exact G.sum_adjEigenvalues_eq_zero
  have hneg : ∑ i ∈ Sᶜ, G.adjEigenvalues i = -∑ i ∈ S, G.adjEigenvalues i := by
    linarith
  have habs_eq : |∑ i ∈ Sᶜ, G.adjEigenvalues i| = |∑ i ∈ S, G.adjEigenvalues i| := by
    rw [hneg, abs_neg]
  have hS : |∑ i ∈ S, G.adjEigenvalues i| ≤ ∑ i ∈ S, |G.adjEigenvalues i| :=
    Finset.abs_sum_le_sum_abs _ _
  have hSc : |∑ i ∈ Sᶜ, G.adjEigenvalues i| ≤ ∑ i ∈ Sᶜ, |G.adjEigenvalues i| :=
    Finset.abs_sum_le_sum_abs _ _
  have htot :
      ∑ i ∈ S, |G.adjEigenvalues i| + ∑ i ∈ Sᶜ, |G.adjEigenvalues i| = G.energy := by
    rw [Finset.sum_add_sum_compl, G.energy_def]
  linarith

/-- Average-energy form of the half-energy subset bound on a nonempty vertex type: for every
`S : Finset (Fin (Fintype.card V))`,
`|∑ i ∈ S, G.adjEigenvalues i| ≤ averageEnergy G * |V| / 2`. -/
theorem abs_sum_adjEigenvalues_le_half_averageEnergy_mul_card [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset (Fin (Fintype.card V))) :
    |∑ i ∈ S, G.adjEigenvalues i| ≤ averageEnergy G * (Fintype.card V : ℝ) / 2 := by
  rw [averageEnergy_mul_card_eq_energy G]
  exact abs_sum_adjEigenvalues_le_half_energy G S

end AverageEnergy

/-! ### 2. Li–Li–Shi–Gutman Median Eigenvalue Bound -/

section LiLiShiGutmanBound

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **Li–Li–Shi–Gutman upper median-eigenvalue bound** (2013): for every nonempty finite simple
graph `G`, `upperMedianEigenvalue G ≤ averageEnergy G`. -/
theorem upperMedianEigenvalue_le_averageEnergy (G : SimpleGraph V) [DecidableRel G.Adj] :
    upperMedianEigenvalue G ≤ averageEnergy G := by
  by_cases hhi : 0 ≤ upperMedianEigenvalue G
  · let S : Finset (Fin (Fintype.card V)) := Finset.Iic (upperMedianIndex V)
    let P : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ 0 ≤ G.adjEigenvalues i
    have hsub : S ⊆ P := by
      intro i hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i,
        hhi.trans (upperMedianEigenvalue_le_adjEigenvalues G (Finset.mem_Iic.mp hi))⟩
    have hcard_S : (#S : ℝ) = ((upperMedianIndex V).1 + 1 : ℕ) := by
      simp [S, Fin.card_Iic]
    have hsum_S :
        (((upperMedianIndex V).1 + 1 : ℕ) : ℝ) * upperMedianEigenvalue G ≤
          ∑ i ∈ P, G.adjEigenvalues i := by
      calc
        (((upperMedianIndex V).1 + 1 : ℕ) : ℝ) * upperMedianEigenvalue G
            = ∑ _i ∈ S, upperMedianEigenvalue G := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard_S]
        _ ≤ ∑ i ∈ S, G.adjEigenvalues i :=
              Finset.sum_le_sum fun i hi ↦
                upperMedianEigenvalue_le_adjEigenvalues G (Finset.mem_Iic.mp hi)
        _ ≤ ∑ i ∈ P, G.adjEigenvalues i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ (Finset.mem_filter.mp hi).2
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hhalf :
        (Fintype.card V : ℝ) ≤ 2 * (((upperMedianIndex V).1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast card_le_two_mul_val_upperMedianIndex_add_one V
    have hratio :
        1 ≤ 2 / (Fintype.card V : ℝ) * (((upperMedianIndex V).1 + 1 : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, one_le_div hcard_pos]
      exact hhalf
    rw [averageEnergy_eq_two_div_card_mul_sum_filter_nonneg G]
    calc
      upperMedianEigenvalue G
          = 1 * upperMedianEigenvalue G := (one_mul _).symm
      _ ≤ (2 / (Fintype.card V : ℝ) * (((upperMedianIndex V).1 + 1 : ℕ) : ℝ)) *
            upperMedianEigenvalue G :=
            mul_le_mul_of_nonneg_right hratio hhi
      _ = 2 / (Fintype.card V : ℝ) *
            ((((upperMedianIndex V).1 + 1 : ℕ) : ℝ) * upperMedianEigenvalue G) :=
            mul_assoc _ _ _
      _ ≤ 2 / (Fintype.card V : ℝ) * ∑ i ∈ P, G.adjEigenvalues i :=
            mul_le_mul_of_nonneg_left hsum_S (by positivity)
  · exact (lt_of_not_ge hhi).le.trans (averageEnergy_nonneg G)

/-- **Li–Li–Shi–Gutman lower median-eigenvalue bound** (2013): for every nonempty finite simple
graph `G`, `-averageEnergy G ≤ lowerMedianEigenvalue G`. -/
theorem neg_averageEnergy_le_lowerMedianEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] :
    -averageEnergy G ≤ lowerMedianEigenvalue G := by
  rw [neg_le]
  by_cases hlo : lowerMedianEigenvalue G ≤ 0
  · let T : Finset (Fin (Fintype.card V)) := Finset.Ici (lowerMedianIndex V)
    let N : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ G.adjEigenvalues i ≤ 0
    have hsub : T ⊆ N := by
      intro i hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i,
        (adjEigenvalues_le_lowerMedianEigenvalue G (Finset.mem_Ici.mp hi)).trans hlo⟩
    have hcard_T : (#T : ℝ) = ((Fintype.card V - (lowerMedianIndex V).1 : ℕ) : ℝ) := by
      simp [T, Fin.card_Ici]
    have hsum_T :
        ((Fintype.card V - (lowerMedianIndex V).1 : ℕ) : ℝ) * (-lowerMedianEigenvalue G) ≤
          -∑ i ∈ N, G.adjEigenvalues i := by
      rw [← Finset.sum_neg_distrib]
      calc
        ((Fintype.card V - (lowerMedianIndex V).1 : ℕ) : ℝ) * (-lowerMedianEigenvalue G)
            = ∑ _i ∈ T, (-lowerMedianEigenvalue G) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard_T]
        _ ≤ ∑ i ∈ T, (-G.adjEigenvalues i) :=
              Finset.sum_le_sum fun i hi ↦
                neg_le_neg (adjEigenvalues_le_lowerMedianEigenvalue G (Finset.mem_Ici.mp hi))
        _ ≤ ∑ i ∈ N, (-G.adjEigenvalues i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
                neg_nonneg.mpr (Finset.mem_filter.mp hi).2
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hhalf :
        (Fintype.card V : ℝ) ≤ 2 * ((Fintype.card V - (lowerMedianIndex V).1 : ℕ) : ℝ) := by
      exact_mod_cast card_le_two_mul_sub_val_lowerMedianIndex V
    have hratio :
        1 ≤ 2 / (Fintype.card V : ℝ) * ((Fintype.card V - (lowerMedianIndex V).1 : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, one_le_div hcard_pos]
      exact hhalf
    have hrew :
        averageEnergy G = 2 / (Fintype.card V : ℝ) * (-∑ i ∈ N, G.adjEigenvalues i) := by
      rw [averageEnergy_eq_neg_two_div_card_mul_sum_filter_nonpos G]
      ring
    rw [hrew]
    calc
      -lowerMedianEigenvalue G
          = 1 * (-lowerMedianEigenvalue G) := (one_mul _).symm
      _ ≤ (2 / (Fintype.card V : ℝ) * ((Fintype.card V - (lowerMedianIndex V).1 : ℕ) : ℝ)) *
            (-lowerMedianEigenvalue G) :=
            mul_le_mul_of_nonneg_right hratio (neg_nonneg.mpr hlo)
      _ = 2 / (Fintype.card V : ℝ) *
            (((Fintype.card V - (lowerMedianIndex V).1 : ℕ) : ℝ) * (-lowerMedianEigenvalue G)) :=
            mul_assoc _ _ _
      _ ≤ 2 / (Fintype.card V : ℝ) * (-∑ i ∈ N, G.adjEigenvalues i) :=
            mul_le_mul_of_nonneg_left hsum_T (by positivity)
  · linarith [averageEnergy_nonneg G, lt_of_not_ge hlo]

/-- **Li–Li–Shi–Gutman bound for the upper median eigenvalue** (2013):
`|upperMedianEigenvalue G| ≤ averageEnergy G`. -/
theorem abs_upperMedianEigenvalue_le_averageEnergy (G : SimpleGraph V) [DecidableRel G.Adj] :
    |upperMedianEigenvalue G| ≤ averageEnergy G :=
  abs_le.mpr
    ⟨(neg_averageEnergy_le_lowerMedianEigenvalue G).trans
        (lowerMedianEigenvalue_le_upperMedianEigenvalue G),
      upperMedianEigenvalue_le_averageEnergy G⟩

/-- **Li–Li–Shi–Gutman bound for the lower median eigenvalue** (2013):
`|lowerMedianEigenvalue G| ≤ averageEnergy G`. -/
theorem abs_lowerMedianEigenvalue_le_averageEnergy (G : SimpleGraph V) [DecidableRel G.Adj] :
    |lowerMedianEigenvalue G| ≤ averageEnergy G :=
  abs_le.mpr
    ⟨neg_averageEnergy_le_lowerMedianEigenvalue G,
      (lowerMedianEigenvalue_le_upperMedianEigenvalue G).trans
        (upperMedianEigenvalue_le_averageEnergy G)⟩

end LiLiShiGutmanBound

/-! ### 3. McClelland Average-Degree Bound and Equality Rigidity -/

section MatchingCharacterization

variable {V : Type*} [Fintype V]

/-- For a finite simple graph `G`, the full subgraph `(⊤ : G.Subgraph)` is a matching if and only if
`G` is `1`-regular. -/
theorem top_isMatching_iff_isRegularOfDegree_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    (⊤ : G.Subgraph).IsMatching ↔ G.IsRegularOfDegree 1 := by
  constructor
  · intro hM v
    obtain ⟨w, hvw, huniq⟩ := hM (Set.mem_univ v)
    rw [Subgraph.top_adj] at hvw
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one]
    refine ⟨w, Finset.ext fun u ↦ ?_⟩
    rw [G.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun huv ↦ huniq u (Subgraph.top_adj.mpr huv), fun huw ↦ huw ▸ hvw⟩
  · intro hreg v _
    have hcard : #(G.neighborFinset v) = 1 := by
      rw [G.card_neighborFinset_eq_degree, hreg v]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    refine ⟨w, ?_, fun u huv ↦ ?_⟩
    · dsimp only
      rw [Subgraph.top_adj, ← G.mem_neighborFinset, hw]
      exact Finset.mem_singleton_self w
    · dsimp only at huv
      rw [Subgraph.top_adj, ← G.mem_neighborFinset, hw, Finset.mem_singleton] at huv
      exact huv

/-- For a finite simple graph `G`, the full subgraph `(⊤ : G.Subgraph)` is a perfect matching if and
only if `G` is `1`-regular. -/
theorem top_isPerfectMatching_iff_isRegularOfDegree_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    (⊤ : G.Subgraph).IsPerfectMatching ↔ G.IsRegularOfDegree 1 := by
  have hspan : (⊤ : G.Subgraph).IsSpanning := fun _ ↦ Set.mem_univ _
  rw [Subgraph.IsPerfectMatching, and_iff_left hspan,
    top_isMatching_iff_isRegularOfDegree_one G]

end MatchingCharacterization

section McClellandRigidity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **McClelland's average-energy bound** (1971): for every finite simple graph `G`,
`averageEnergy G ≤ √(G.averageDegree)`. -/
theorem averageEnergy_le_sqrt_averageDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    averageEnergy G ≤ Real.sqrt G.averageDegree := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcs :
        G.energy ^ 2 ≤
          (Fintype.card V : ℝ) * ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 := by
      rw [G.energy_def]
      simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (Fintype.card V))))
          (f := fun i ↦ |G.adjEigenvalues i|))
    rw [sum_adjEigenvalues_sq_eq_averageDegree_mul_card G] at hcs
    refine Real.le_sqrt_of_sq_le ?_
    rw [averageEnergy_def, div_pow]
    rw [div_le_iff₀ (sq_pos_of_pos hcard_pos)]
    linarith

/-- If `G.averageDegree ≤ d`, then `averageEnergy G ≤ √d`. -/
theorem averageEnergy_le_sqrt_of_averageDegree_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℝ} (hd : G.averageDegree ≤ d) :
    averageEnergy G ≤ Real.sqrt d :=
  (averageEnergy_le_sqrt_averageDegree G).trans (Real.sqrt_le_sqrt hd)

private lemma adjMatrix_sq_eq_one_of_isRegularOfDegree_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 1) :
    (G.adjMatrix ℝ) ^ 2 = 1 := by
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [sq, G.adjMatrix_mul_self_apply_self, hreg u, Nat.cast_one, Matrix.one_apply_eq]
  · rw [sq, G.adjMatrix_mul_apply, Matrix.one_apply_ne huv]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have hnadj : ¬ G.Adj w v := by
      intro hwv
      have hle1 : #(G.neighborFinset w) ≤ 1 := by
        rw [G.card_neighborFinset_eq_degree, hreg w]
      have hu_mem : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr huw.symm
      have hv_mem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hwv
      exact huv (Finset.card_le_one.mp hle1 u hu_mem v hv_mem)
    simp [adjMatrix_apply, hnadj]

private lemma adjMatrix_sq_eq_smul_one_of_adjEigenvalues_sq_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℝ} (heig : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = d) :
    (G.adjMatrix ℝ) ^ 2 = d • (1 : Matrix V V ℝ) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hev_sq : ∀ v : V, G.isHermitian_adjMatrix_real.eigenvalues v ^ 2 = d := fun v ↦ by
    have hval : G.isHermitian_adjMatrix_real.eigenvalues v = G.adjEigenvalues (e.symm v) := by
      rw [G.adjEigenvalues_def, ← G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq,
        Equiv.apply_symm_apply]
    rw [hval]
    exact heig (e.symm v)
  let U : Matrix V V ℝ := (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ)
  let D : Matrix V V ℝ := Matrix.diagonal (RCLike.ofReal ∘ G.isHermitian_adjMatrix_real.eigenvalues)
  have hspec : G.adjMatrix ℝ = U * D * star U := G.isHermitian_adjMatrix_real.spectral_theorem
  have hstarU : star U * U = 1 :=
    Unitary.coe_star_mul_self G.isHermitian_adjMatrix_real.eigenvectorUnitary
  have hUstar : U * star U = 1 :=
    Unitary.coe_mul_star_self G.isHermitian_adjMatrix_real.eigenvectorUnitary
  have hD2 : D * D = d • (1 : Matrix V V ℝ) := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [D, ← sq, hev_sq u]
    · simp [D, huv]
  calc
    (G.adjMatrix ℝ) ^ 2
        = (U * D * star U) * (U * D * star U) := by rw [sq, hspec]
    _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * star U := by rw [hstarU, Matrix.mul_one, Matrix.mul_assoc U D D]
    _ = U * (d • (1 : Matrix V V ℝ)) * star U := by rw [hD2]
    _ = d • (U * star U) := by simp
    _ = d • (1 : Matrix V V ℝ) := by rw [hUstar]

/-- **McClelland equality rigidity (`IsRegularOfDegree 1` form)**: on a nonempty finite vertex type
`V`, if `G.averageDegree ≤ d`, then `averageEnergy G = √d` holds if and only if either `G = ⊥` and
`d = 0`, or `G` is `1`-regular and `d = 1`. -/
theorem averageEnergy_eq_sqrt_iff_isRegularOfDegree_one_of_averageDegree_le [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℝ} (hd : G.averageDegree ≤ d) :
    averageEnergy G = Real.sqrt d ↔
      (G = ⊥ ∧ d = 0) ∨ (G.IsRegularOfDegree 1 ∧ d = 1) := by
  constructor
  · intro heq
    have hd_nonneg : 0 ≤ d := G.averageDegree_nonneg.trans hd
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hE : ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i| =
        Real.sqrt d * (Fintype.card V : ℝ) := by
      rw [← G.energy_def, ← averageEnergy_mul_card_eq_energy G, heq]
    have hsum_sq_diff :
        ∑ i : Fin (Fintype.card V), (|G.adjEigenvalues i| - Real.sqrt d) ^ 2 =
          (G.averageDegree - d) * (Fintype.card V : ℝ) := by
      have hexp :
          ∑ i : Fin (Fintype.card V), (|G.adjEigenvalues i| - Real.sqrt d) ^ 2 =
            (∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2) -
              2 * Real.sqrt d * (∑ i : Fin (Fintype.card V), |G.adjEigenvalues i|) +
              (Fintype.card V : ℝ) * Real.sqrt d ^ 2 := by
        calc
          ∑ i : Fin (Fintype.card V), (|G.adjEigenvalues i| - Real.sqrt d) ^ 2
              = ∑ i : Fin (Fintype.card V),
                  ((G.adjEigenvalues i ^ 2 - 2 * Real.sqrt d * |G.adjEigenvalues i|) +
                    Real.sqrt d ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  have habs : |G.adjEigenvalues i| ^ 2 = G.adjEigenvalues i ^ 2 := sq_abs _
                  linarith [sq_abs (G.adjEigenvalues i),
                    show (|G.adjEigenvalues i| - Real.sqrt d) ^ 2 =
                      |G.adjEigenvalues i| ^ 2 - 2 * Real.sqrt d * |G.adjEigenvalues i| +
                        Real.sqrt d ^ 2 by ring]
          _ = (∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 -
                ∑ i : Fin (Fintype.card V), 2 * Real.sqrt d * |G.adjEigenvalues i|) +
              ∑ _i : Fin (Fintype.card V), Real.sqrt d ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2) -
                2 * Real.sqrt d * (∑ i : Fin (Fintype.card V), |G.adjEigenvalues i|) +
                (Fintype.card V : ℝ) * Real.sqrt d ^ 2 := by
                rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
      rw [hexp, sum_adjEigenvalues_sq_eq_averageDegree_mul_card G, hE, Real.sq_sqrt hd_nonneg]
      have hmul_sqrt : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_nonneg
      calc
        G.averageDegree * (Fintype.card V : ℝ) -
            2 * Real.sqrt d * (Real.sqrt d * (Fintype.card V : ℝ)) +
            (Fintype.card V : ℝ) * d
            = G.averageDegree * (Fintype.card V : ℝ) -
                2 * (Real.sqrt d * Real.sqrt d) * (Fintype.card V : ℝ) +
                (Fintype.card V : ℝ) * d := by ring
        _ = (G.averageDegree - d) * (Fintype.card V : ℝ) := by rw [hmul_sqrt]; ring
    have hnonpos : (G.averageDegree - d) * (Fintype.card V : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) hcard_pos.le
    have hnonneg :
        0 ≤ ∑ i : Fin (Fintype.card V), (|G.adjEigenvalues i| - Real.sqrt d) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hzero_sum :
        ∑ i : Fin (Fintype.card V), (|G.adjEigenvalues i| - Real.sqrt d) ^ 2 = 0 :=
      le_antisymm (hsum_sq_diff.trans_le hnonpos) hnonneg
    have heig_sq : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = d := fun i ↦ by
      have hi0 : (|G.adjEigenvalues i| - Real.sqrt d) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero_sum i (Finset.mem_univ i)
      have habs_eq : |G.adjEigenvalues i| = Real.sqrt d :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)
      rw [← sq_abs, habs_eq, Real.sq_sqrt hd_nonneg]
    have hA2 : (G.adjMatrix ℝ) ^ 2 = d • (1 : Matrix V V ℝ) :=
      adjMatrix_sq_eq_smul_one_of_adjEigenvalues_sq_eq heig_sq
    have hdeg_eq_d : ∀ v : V, (G.degree v : ℝ) = d := fun v ↦ by
      have hv := congrArg (fun M : Matrix V V ℝ ↦ M v v) hA2
      simpa [sq, G.adjMatrix_mul_self_apply_self] using hv
    obtain ⟨v₀⟩ := ‹Nonempty V›
    set k : ℕ := G.degree v₀
    have hdk : d = (k : ℝ) := (hdeg_eq_d v₀).symm
    have hreg_k : G.IsRegularOfDegree k := fun v ↦
      Nat.cast_injective (R := ℝ) ((hdeg_eq_d v).trans hdk)
    rcases k with _ | _ | m
    · left
      refine ⟨?_, by simp [hdk]⟩
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      have hpos : 0 < G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      have h0 : G.degree u = 0 := hreg_k u
      omega
    · right
      exact ⟨hreg_k, by simp [hdk]⟩
    · exfalso
      have hcard_nb0 : #(G.neighborFinset v₀) = m + 2 := by
        rw [G.card_neighborFinset_eq_degree]
        exact hreg_k v₀
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset v₀))
      have hv₀w : G.Adj v₀ w := (G.mem_neighborFinset v₀ w).mp hw
      have hcard_nbw : #(G.neighborFinset w) = m + 2 := by
        rw [G.card_neighborFinset_eq_degree]
        exact hreg_k w
      have hcard_sdiff : 0 < #(G.neighborFinset w \ {v₀}) := by
        have hle : #(G.neighborFinset w) ≤ #(G.neighborFinset w \ {v₀}) + #({v₀} : Finset V) :=
          Finset.card_le_card_sdiff_add_card
        rw [Finset.card_singleton, hcard_nbw] at hle
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_sdiff
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hu
      have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp hu.1
      have hv₀u_ne : v₀ ≠ u := Ne.symm hu.2
      have hoff0 : ((G.adjMatrix ℝ) ^ 2) v₀ u = 0 := by
        rw [hA2]
        simp [hv₀u_ne]
      have hoff_ge : (1 : ℝ) ≤ ((G.adjMatrix ℝ) ^ 2) v₀ u := by
        rw [sq, G.adjMatrix_mul_apply]
        have hterm : G.adjMatrix ℝ w u = 1 := by simp [adjMatrix_apply, hwu]
        rw [← hterm]
        refine Finset.single_le_sum (f := fun x ↦ G.adjMatrix ℝ x u) (fun x _ ↦ ?_)
          ((G.mem_neighborFinset v₀ w).mpr hv₀w)
        by_cases hx : G.Adj x u <;> simp [adjMatrix_apply, hx]
      linarith
  · rintro (⟨rfl, rfl⟩ | ⟨hreg, rfl⟩)
    · simp
    · have hA2 : (G.adjMatrix ℝ) ^ 2 = 1 := adjMatrix_sq_eq_one_of_isRegularOfDegree_one hreg
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      have habs_one : ∀ i : Fin (Fintype.card V), |G.adjEigenvalues i| = 1 := fun i ↦ by
        set x : V → ℝ := ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis (e i))
        have hx_ne : x ≠ 0 :=
          (WithLp.ofLp_eq_zero 2).ne.mpr
            (G.isHermitian_adjMatrix_real.eigenvectorBasis.orthonormal.ne_zero (e i))
        have hmul : G.adjMatrix ℝ *ᵥ x = G.adjEigenvalues i • x := by
          have h := G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)
          rwa [G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq,
            ← G.adjEigenvalues_def] at h
        have hmul2 : (G.adjMatrix ℝ ^ 2) *ᵥ x = (G.adjEigenvalues i ^ 2) • x := by
          rw [sq, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, hmul, smul_smul, sq]
        rw [hA2, Matrix.one_mulVec] at hmul2
        obtain ⟨u, hu⟩ := Function.ne_iff.mp hx_ne
        have hu_eq : x u = G.adjEigenvalues i ^ 2 * x u := by
          simpa [Pi.smul_apply, smul_eq_mul] using congrFun hmul2 u
        have hsq1 : G.adjEigenvalues i ^ 2 = 1 := by
          apply mul_right_cancel₀ hu
          linarith
        exact sq_eq_one_iff.mp (by rw [sq_abs, hsq1]) |>.resolve_right (by
          intro hneg
          linarith [abs_nonneg (G.adjEigenvalues i)])
      rw [averageEnergy_eq_sum_abs_div G, Real.sqrt_one]
      have hsum : ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i| = (Fintype.card V : ℝ) := by
        simp [habs_one]
      rw [hsum, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **McClelland equality rigidity (`IsMatching` form)**: on a nonempty finite vertex type `V`, if
`G.averageDegree ≤ d`, then `averageEnergy G = √d` holds if and only if either `G = ⊥` and `d = 0`,
or `(⊤ : G.Subgraph).IsMatching` and `d = 1`. -/
theorem averageEnergy_eq_sqrt_iff_of_averageDegree_le [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℝ} (hd : G.averageDegree ≤ d) :
    averageEnergy G = Real.sqrt d ↔
      (G = ⊥ ∧ d = 0) ∨ ((⊤ : G.Subgraph).IsMatching ∧ d = 1) := by
  rw [averageEnergy_eq_sqrt_iff_isRegularOfDegree_one_of_averageDegree_le G hd,
    top_isMatching_iff_isRegularOfDegree_one G]

/-- Equality characterization in `PaperLib.SimpleGraph.averageEnergy_le_sqrt_averageDegree` on a
nonempty finite vertex type: `averageEnergy G = √(G.averageDegree)` holds if and only if `G = ⊥`
or `G` is `1`-regular. -/
theorem averageEnergy_eq_sqrt_averageDegree_iff [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    averageEnergy G = Real.sqrt G.averageDegree ↔ G = ⊥ ∨ G.IsRegularOfDegree 1 := by
  rw [averageEnergy_eq_sqrt_iff_isRegularOfDegree_one_of_averageDegree_le G le_rfl]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (hbot | hreg)
    · refine Or.inl ⟨hbot, ?_⟩
      rw [G.averageDegree_eq_sum_degrees_div]
      have hdeg0 : ∀ v : V, G.degree v = 0 := fun v ↦ by
        rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
        simp [hbot]
      simp [hdeg0]
    · refine Or.inr ⟨hreg, ?_⟩
      simpa only [Nat.cast_one] using hreg.averageDegree_eq

/-- **Strict McClelland inequality above degree `1`**: for every real `1 < d` and every nonempty
finite simple graph `G` with `G.averageDegree ≤ d`, `averageEnergy G < √d`. -/
theorem averageEnergy_lt_sqrt_of_averageDegree_le [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℝ} (hd_gt : 1 < d) (hd : G.averageDegree ≤ d) :
    averageEnergy G < Real.sqrt d := by
  refine lt_of_le_of_ne (averageEnergy_le_sqrt_of_averageDegree_le G hd) fun heq ↦ ?_
  rcases (averageEnergy_eq_sqrt_iff_of_averageDegree_le G hd).mp heq with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    linarith

/-- Average-degree upper bound on `|upperMedianEigenvalue G|`:
`|upperMedianEigenvalue G| ≤ √(G.averageDegree)`. -/
theorem abs_upperMedianEigenvalue_le_sqrt_averageDegree [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    |upperMedianEigenvalue G| ≤ Real.sqrt G.averageDegree :=
  (abs_upperMedianEigenvalue_le_averageEnergy G).trans (averageEnergy_le_sqrt_averageDegree G)

/-- Average-degree upper bound on `|lowerMedianEigenvalue G|`:
`|lowerMedianEigenvalue G| ≤ √(G.averageDegree)`. -/
theorem abs_lowerMedianEigenvalue_le_sqrt_averageDegree [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    |lowerMedianEigenvalue G| ≤ Real.sqrt G.averageDegree :=
  (abs_lowerMedianEigenvalue_le_averageEnergy G).trans (averageEnergy_le_sqrt_averageDegree G)

/-- If `G.averageDegree ≤ d`, then `|upperMedianEigenvalue G| ≤ √d`. -/
theorem abs_upperMedianEigenvalue_le_sqrt_of_averageDegree_le [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℝ} (hd : G.averageDegree ≤ d) :
    |upperMedianEigenvalue G| ≤ Real.sqrt d :=
  (abs_upperMedianEigenvalue_le_averageEnergy G).trans
    (averageEnergy_le_sqrt_of_averageDegree_le G hd)

/-- If `G.averageDegree ≤ d`, then `|lowerMedianEigenvalue G| ≤ √d`. -/
theorem abs_lowerMedianEigenvalue_le_sqrt_of_averageDegree_le [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℝ} (hd : G.averageDegree ≤ d) :
    |lowerMedianEigenvalue G| ≤ Real.sqrt d :=
  (abs_lowerMedianEigenvalue_le_averageEnergy G).trans
    (averageEnergy_le_sqrt_of_averageDegree_le G hd)

end McClellandRigidity

/-! ### 4. Concrete Benchmark Witnesses (`K₂` and `K₃`) -/

section BenchmarkWitnesses

/-- On `Fin 2`, the complete graph `⊤` ($K_2$) has average energy `1`, attaining equality in
McClelland's bound at `d = 1`. -/
@[simp, grind =]
theorem averageEnergy_top_fin_two :
    averageEnergy (⊤ : SimpleGraph (Fin 2)) = 1 := by
  rw [averageEnergy_def, energy_top_fin_two, Fintype.card_fin]
  norm_num

/-- On `Fin 3`, the complete graph `⊤` ($K_3$) has graph energy `4`. -/
@[simp, grind =]
theorem energy_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).energy = 4 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have h0 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = 2 := by
    rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact adjSpectralRadius_completeGraph_fin_three
  have h1 : G.adjEigenvalues ⟨1, by decide⟩ = -1 := by
    have hmed : upperMedianIndex (Fin 3) = ⟨1, by decide⟩ := by
      ext
      simp
    simpa [G, upperMedianEigenvalue_def, hmed] using upperMedianEigenvalue_top_fin_three
  have hsum : G.adjEigenvalues ⟨0, by decide⟩ + G.adjEigenvalues ⟨1, by decide⟩ +
      G.adjEigenvalues ⟨2, by decide⟩ = 0 := by
    let c := finCongr (Fintype.card_fin 3)
    have hs := G.sum_adjEigenvalues_eq_zero
    rw [Fintype.sum_equiv c _ (fun k : Fin 3 ↦ G.adjEigenvalues (c.symm k))
      (fun x ↦ by simp [c]), Fin.sum_univ_three] at hs
    exact hs
  have h2 : G.adjEigenvalues ⟨2, by decide⟩ = -1 := by
    linarith [h0, h1, hsum]
  let c := finCongr (Fintype.card_fin 3)
  rw [energy_def, Fintype.sum_equiv c _ (fun k : Fin 3 ↦ |G.adjEigenvalues (c.symm k)|)
    (fun x ↦ by simp [G, c]), Fin.sum_univ_three]
  change |G.adjEigenvalues ⟨0, by decide⟩| + |G.adjEigenvalues ⟨1, by decide⟩| +
      |G.adjEigenvalues ⟨2, by decide⟩| = 4
  rw [h0, h1, h2]
  norm_num

/-- On `Fin 3`, the complete graph `⊤` ($K_3$) has average energy `4 / 3`. -/
@[simp, grind =]
theorem averageEnergy_top_fin_three :
    averageEnergy (⊤ : SimpleGraph (Fin 3)) = 4 / 3 := by
  rw [averageEnergy_def, energy_top_fin_three, Fintype.card_fin]
  norm_num

/-- Strict McClelland inequality witness on `⊤ : SimpleGraph (Fin 3)` ($K_3$): its average degree is
`2`, and its average energy `4 / 3` satisfies `4 / 3 < √2`. -/
theorem averageEnergy_top_fin_three_lt_sqrt_two :
    averageEnergy (⊤ : SimpleGraph (Fin 3)) < Real.sqrt 2 := by
  have havg : (⊤ : SimpleGraph (Fin 3)).averageDegree = 2 := by
    rw [averageDegree_top, Fintype.card_fin]
    norm_num
  exact averageEnergy_lt_sqrt_of_averageDegree_le (⊤ : SimpleGraph (Fin 3)) (by norm_num) havg.le

end BenchmarkWitnesses

end PaperLib.SimpleGraph
