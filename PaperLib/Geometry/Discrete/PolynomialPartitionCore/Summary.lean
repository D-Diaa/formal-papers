module

public import PaperLib.Geometry.Euclidean.DistanceSet.Energy
public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.PachSharir
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Isometry

import PaperLib.Geometry.Discrete.PolynomialPartitionCore.LineIncidence3D
import PaperLib.Geometry.Discrete.PolynomialPartitionCore.CurveIncidenceReductions
import PaperLib.Geometry.Discrete.PolynomialPartitionCore.ShefferSzaboZahl

/-!
# Polynomial Partitioning Core Summary and Joint Witness

Synthesizes the unconditional foundational theorems proved under standard Lean axioms across the
`PolynomialPartitionCore` modules: the Guth–Katz planar distinct-distances lower bound (including
isometric invariance and nonempty full-distance-set variants) and the simultaneous real Pach–Sharir
and complex Sheffer–Szabó–Zahl algebraic curve-incidence dichotomy.

## Main definitions

None.

## Main results

- `PaperLib.PlanarIncidence.PolynomialPartitionCore.guth_katz_distinctDistances_real_plane_core`:
  Guth–Katz `Ω(|P| / log |P|)` distinct-distances bound in `EuclideanSpace ℝ (Fin 2)`.
- `PaperLib.PlanarIncidence.PolynomialPartitionCore.guth_katz_distinctDistances_of_isometry_core`:
  isometric invariance of the Guth–Katz distinct-distances lower bound.
- `PaperLib.PlanarIncidence.PolynomialPartitionCore.guth_katz_distSet_nonempty_core`:
  nonempty full-distance-set variant `{0} ∪ Δ(P)` with denominator `log (max 2 |P|)`.
- `PaperLib.PlanarIncidence.PolynomialPartitionCore.pach_sharir_and_sheffer_szabo_zahl_core`:
  simultaneous constant bound for real Pach–Sharir and complex Sheffer–Szabó–Zahl `K_{2, M}`-free
  plane-curve incidences.

## References

- L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*, Ann. of Math.
  **181** (2015), 155–190.
- J. Pach and M. Sharir, *On the number of incidences between points and curves*, Combin. Probab.
  Comput. **7** (1998), 121–127.
- A. Sheffer, E. Szabó, and J. Zahl, *Point-curve incidences in the complex plane*, Combinatorica
  **38** (2018), 487–499.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

/-! ### 1. Distinct Distances via Isometric Embeddings and Full Distance Sets -/

section DistinctDistancesSummary

/-- **Guth–Katz planar distinct-distances theorem.** There exists an absolute constant `c > 0`
such that every finite set `P` of at least `2` points in `ℝ²` determines at least
`c * |P| / log |P|` distinct pairwise distances. -/
theorem guth_katz_distinctDistances_real_plane_core :
    ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
        c * (P.card : ℝ) / Real.log (P.card : ℝ) ≤ (P.distinctDistances.card : ℝ) :=
  guth_katz_distinctDistances_core

/-- **Isometric invariance of the Guth–Katz distinct-distances bound.** Every finite subset of
a metric space admitting an isometric embedding into the Euclidean plane satisfies the same
`Ω(|P| / log |P|)` distinct-distances lower bound. -/
theorem guth_katz_distinctDistances_of_isometry_core :
    ∃ c : ℝ, 0 < c ∧
      ∀ {α : Type*} [MetricSpace α] {f : α → EuclideanSpace ℝ (Fin 2)},
        Isometry f → ∀ P : Finset α, 2 ≤ P.card →
          c * (P.card : ℝ) / Real.log (P.card : ℝ) ≤ (P.distinctDistances.card : ℝ) := by
  obtain ⟨c, hc, hgk⟩ := guth_katz_distinctDistances_core
  refine ⟨c, hc, fun {α} _ f hf P hP ↦ ?_⟩
  let fEmb : α ↪ EuclideanSpace ℝ (Fin 2) := ⟨f, hf.injective⟩
  have hcard_map : (P.map fEmb).card = P.card := Finset.card_map fEmb
  have hdist_map : (P.map fEmb).distinctDistances = P.distinctDistances :=
    Finset.distinctDistances_map_isometry hf
  have hbound := hgk (P.map fEmb) (by omega)
  rwa [hcard_map, hdist_map] at hbound

/-- **Full-distance-set bound for nonempty planar configurations.** Including `0` among the
pairwise distances extends the Guth–Katz bound to every nonempty
`P : Finset (EuclideanSpace ℝ (Fin 2))` with denominator `Real.log (max 2 |P|)`. -/
theorem guth_katz_distSet_nonempty_core :
    ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty →
        c * (P.card : ℝ) / Real.log (max 2 (P.card : ℝ)) ≤
          ((insert (0 : ℝ) P.distinctDistances).card : ℝ) := by
  obtain ⟨c, hc, hgk⟩ := guth_katz_distinctDistances_core
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min c (Real.log 2), lt_min hc hlog2_pos, fun P hP ↦ ?_⟩
  by_cases hP2 : 2 ≤ P.card
  · have hP2_real : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP2
    have hmax : max 2 (P.card : ℝ) = (P.card : ℝ) := max_eq_right hP2_real
    have hlog_pos : 0 < Real.log (P.card : ℝ) := Real.log_pos (by linarith)
    have hcard_le : (P.distinctDistances.card : ℝ) ≤
        ((insert (0 : ℝ) P.distinctDistances).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.subset_insert (0 : ℝ) P.distinctDistances)
    have hmin_le : min c (Real.log 2) * (P.card : ℝ) / Real.log (max 2 (P.card : ℝ)) ≤
        c * (P.card : ℝ) / Real.log (P.card : ℝ) := by
      rw [hmax]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) hlog_pos.le
    exact hmin_le.trans ((hgk P hP2).trans hcard_le)
  · have hcard1 : P.card = 1 := by
      have := hP.card_pos
      omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
    simp only [Finset.distinctDistances_singleton, Finset.card_singleton, Nat.cast_one]
    rw [show (insert (0 : ℝ) ∅ : Finset ℝ) = {0} from rfl, Finset.card_singleton, Nat.cast_one,
      show max (2 : ℝ) 1 = 2 by norm_num]
    have hnum : min c (Real.log 2) * 1 ≤ Real.log 2 := (mul_one _).trans_le (min_le_right _ _)
    exact (div_le_div_of_nonneg_right hnum hlog2_pos.le).trans_eq (div_self hlog2_pos.ne')

end DistinctDistancesSummary

/-! ### 2. Unified Real and Complex Curve-Incidence Dichotomy -/

section CurveIncidenceSummary

/-- **Simultaneous Pach–Sharir and Sheffer–Szabó–Zahl algebraic curve-incidence theorem.**
For every degree bound `d`, multiplicity bound `M`, and `ε > 0`, there exists a common constant
`C > 0` bounding both real and complex `K_{2, M}`-free algebraic plane curve incidences. -/
theorem pach_sharir_and_sheffer_szabo_zahl_core (d M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (P : Finset (Fin 2 → ℝ)) (𝒞 : Finset (Set (Fin 2 → ℝ))),
        (∀ γ ∈ 𝒞, IsAlgebraicPlaneCurve ℝ d γ) →
        ¬ HasBipartiteSubgraph P 𝒞 2 M →
        (curvePointIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ))) ∧
      (∀ (P : Finset (Fin 2 → ℂ)) (𝒞 : Finset (Set (Fin 2 → ℂ))),
        (∀ γ ∈ 𝒞, IsAlgebraicPlaneCurve ℂ d γ) →
        ¬ HasBipartiteSubgraph P 𝒞 2 M →
        (curvePointIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ))) := by
  obtain ⟨C₁, hC₁, hPS⟩ := pach_sharir_real_curve_incidences_core d M
  obtain ⟨C₂, hC₂, hSSZ⟩ := sheffer_szabo_zahl_complex_curve_incidences_core d M hε
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun P 𝒞 h𝒞 hfree ↦ ?_, fun P 𝒞 h𝒞 hfree ↦ ?_⟩
  · have hnn : 0 ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
        (P.card : ℝ) + (𝒞.card : ℝ) := by positivity
    exact (hPS P 𝒞 h𝒞 hfree).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  · have hnn : 0 ≤ (P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
        (P.card : ℝ) + (𝒞.card : ℝ) := by positivity
    exact (hSSZ P 𝒞 h𝒞 hfree).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)

example :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
        c * (P.card : ℝ) / Real.log (P.card : ℝ) ≤ (P.distinctDistances.card : ℝ)) ∧
      (∀ (P : Finset (Fin 2 → ℝ)) (𝒞 : Finset (Set (Fin 2 → ℝ))),
        (∀ γ ∈ 𝒞, IsAlgebraicPlaneCurve ℝ 1 γ) →
        ¬ HasBipartiteSubgraph P 𝒞 2 2 →
        (curvePointIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ))) := by
  obtain ⟨c, hc, hgk⟩ := guth_katz_distinctDistances_real_plane_core
  obtain ⟨C, hC, hps, _⟩ := pach_sharir_and_sheffer_szabo_zahl_core 1 2 one_pos
  exact ⟨c, C, hc, hC, hgk, hps⟩

end CurveIncidenceSummary

end PaperLib.PlanarIncidence.PolynomialPartitionCore
