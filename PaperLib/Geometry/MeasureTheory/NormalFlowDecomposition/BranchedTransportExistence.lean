module

public import PaperLib.Geometry.MeasureTheory.DivergenceMeasureField

import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.PolyhedralFlowReduction
import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.VectorWeakStar
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Existence and Support Localization for Relaxed Branched Transport

Proves under standard Lean axioms the Brancolini–Wirth existence and support-localization theorem
for minimizers of relaxed branched transport costs on compact convex subsets of $\mathbb{R}^n$
(Brancolini–Wirth 2018, *Calc. Var. PDE* **57**:82, Lemma 2.4 and Theorem 2.10): for every
nondecreasing concave cost $\tau : [0, \infty) \to \mathbb{R}$ with $\tau(0) = 0$, every compact
convex set $K \subseteq \mathbb{R}^n$, and Borel probability measures $\mu_+, \mu_-$ supported on
$K$, whenever the global infimum of $\mathcal{J}^{\tau, \mu_+, \mu_-}$ over admissible fluxes is
finite, it is attained by a flux supported on $K$.

## Main results

- `MeasureTheory.brancolini_wirth_exists_minimizer`

## References

- A. Brancolini and B. Wirth, *General transport problems with branched minimizers as functionals
  of 1-currents with prescribed boundary*, Calc. Var. Partial Differential Equations **57** (2018),
  no. 3, Art. 82, Lemma 2.4 and Theorem 2.10.
-/

public section

open Set Filter Topology PaperLib.Geometry.MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-- **Brancolini–Wirth Existence and Support-Localization Theorem** (Brancolini–Wirth 2018,
*Calc. Var. PDE* 57:82, Lemma 2.4 and Theorem 2.10): for a nondecreasing concave cost
$\tau : [0, \infty) \to \mathbb{R}$ with $\tau(0) = 0$, a compact convex set
$K \subseteq \mathbb{R}^n$, and probability measures $\mu_+, \mu_-$ supported on $K$, whenever
the global infimum of $\mathcal{J}^{\tau, \mu_+, \mu_-}$ over admissible fluxes is finite, it is
attained by a flux supported on $K$. -/
theorem brancolini_wirth_exists_minimizer {n : ℕ}
    {τ : ℝ → ℝ} (hτ0 : τ 0 = 0) (hτ_mono : MonotoneOn τ (Set.Ici 0))
    (hτ_conc : ConcaveOn ℝ (Set.Ici 0) τ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (hμp : μp Kᶜ = 0) (hμm : μm Kᶜ = 0)
    (hlt : (⨅ (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (_ : HasDistDiv F μp μm), branchedTransportCost τ μp μm F) < ⊤) :
    ∃ F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      HasDistDiv F μp μm ∧ F.variation Kᶜ = 0 ∧
      branchedTransportCost τ μp μm F =
        ⨅ (G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
          (_ : HasDistDiv G μp μm), branchedTransportCost τ μp μm G := by
  set I : ℝ≥0∞ :=
    ⨅ (G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      (_ : HasDistDiv G μp μm), branchedTransportCost τ μp μm G
  have hI_ne_top : I ≠ ⊤ := hlt.ne
  have hK_ne : K.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.compl_empty, measure_univ] at hμp
    exact one_ne_zero hμp
  have hτ1_nonneg : 0 ≤ τ 1 := concaveOn_Ici_nonneg hτ0 hτ_mono zero_le_one
  rcases eq_or_lt_of_le hτ1_nonneg with hτ1_zero | hτ1_pos
  · have hτ_all : ∀ m : ℝ, 0 ≤ m → τ m = 0 :=
      fun _ hm ↦ concaveOn_Ici_eq_zero_of_one_eq_zero hτ0 hτ_mono hτ_conc hτ1_zero.symm hm
    obtain ⟨F, hdiv, hFK, hcost⟩ :=
      exists_supported_zero_cost_flux hτ_all hK_comp hK_conv hμp hμm
    have hI_le : I ≤ branchedTransportCost τ μp μm F := iInf₂_le F hdiv
    refine ⟨F, hdiv, hFK, le_antisymm ?_ hI_le⟩
    rw [hcost]
    exact bot_le
  · obtain ⟨Φ, hΦ_prop, hΦ_test⟩ := exists_countable_test_measureWeakStarTendsto n
    have hdiag : ∀ j : ℕ,
        ∃ (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
          (νp νm : Measure (EuclideanSpace ℝ (Fin n))),
          (∀ e ∈ edges, 0 ≤ e.1) ∧
          IsProbabilityMeasure νp ∧
          IsProbabilityMeasure νm ∧
          HasDistDiv (polyhedralFlux edges) νp νm ∧
          polyhedralBranchedCost τ edges ≤ I + ((j : ℝ≥0∞) + 1)⁻¹ ∧
          (∀ m ≤ j, |∫ x, Φ m x ∂νp - ∫ x, Φ m x ∂μp| < 1 / ((j : ℝ) + 1)) ∧
          (∀ m ≤ j, |∫ x, Φ m x ∂νm - ∫ x, Φ m x ∂μm| < 1 / ((j : ℝ) + 1)) := by
      intro j
      have hstep_pos : (0 : ℝ≥0∞) < ((j : ℝ≥0∞) + 1)⁻¹ :=
        ENNReal.inv_pos.mpr (by finiteness)
      have hI_lt : I < I + ((j : ℝ≥0∞) + 1)⁻¹ :=
        ENNReal.lt_add_right hI_ne_top hstep_pos.ne'
      obtain ⟨G, hG⟩ := iInf_lt_iff.mp hI_lt
      obtain ⟨_, hG_cost⟩ := iInf_lt_iff.mp hG
      rw [branchedTransportCost_def] at hG_cost
      obtain ⟨Fk, h⟩ := iInf_lt_iff.mp hG_cost
      obtain ⟨μpk, h⟩ := iInf_lt_iff.mp h
      obtain ⟨μmk, h⟩ := iInf_lt_iff.mp h
      obtain ⟨edgesk, h⟩ := iInf_lt_iff.mp h
      obtain ⟨hseq, hliminf⟩ := iInf_lt_iff.mp h
      rcases (isApproxGraphSeq_def _ _ _ _ _ _ _).mp hseq with ⟨hstep, _, hμpk_ws, hμmk_ws⟩
      have hμpk_def := (measureWeakStarTendsto_def _ _).mp hμpk_ws
      have hμmk_def := (measureWeakStarTendsto_def _ _).mp hμmk_ws
      have hfreq : ∃ᶠ k in atTop, polyhedralBranchedCost τ (edgesk k) < I + ((j : ℝ≥0∞) + 1)⁻¹ :=
        frequently_lt_of_liminf_lt (by isBoundedDefault) hliminf
      have hε_pos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      have hev_p : ∀ᶠ k in atTop,
          ∀ m ≤ j, |∫ x, Φ m x ∂μpk k - ∫ x, Φ m x ∂μp| < 1 / ((j : ℝ) + 1) := by
        have hfin : ∀ m ∈ Finset.range (j + 1), ∀ᶠ k in atTop,
            |∫ x, Φ m x ∂μpk k - ∫ x, Φ m x ∂μp| < 1 / ((j : ℝ) + 1) := by
          intro m _
          have hlim := hμpk_def.2.2 (Φ m) (hΦ_prop m).1 (hΦ_prop m).2
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / ((j : ℝ) + 1)) hε_pos
          exact Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
        exact ((Finset.eventually_all (Finset.range (j + 1))).mpr hfin).mono fun k hk m hm ↦
          hk m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      have hev_m : ∀ᶠ k in atTop,
          ∀ m ≤ j, |∫ x, Φ m x ∂μmk k - ∫ x, Φ m x ∂μm| < 1 / ((j : ℝ) + 1) := by
        have hfin : ∀ m ∈ Finset.range (j + 1), ∀ᶠ k in atTop,
            |∫ x, Φ m x ∂μmk k - ∫ x, Φ m x ∂μm| < 1 / ((j : ℝ) + 1) := by
          intro m _
          have hlim := hμmk_def.2.2 (Φ m) (hΦ_prop m).1 (hΦ_prop m).2
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / ((j : ℝ) + 1)) hε_pos
          exact Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
        exact ((Finset.eventually_all (Finset.range (j + 1))).mpr hfin).mono fun k hk m hm ↦
          hk m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      obtain ⟨k, hk_cost, hk_p, hk_m⟩ := (hfreq.and_eventually (hev_p.and hev_m)).exists
      have hFk_eq := (hstep k).2.1
      have hdiv_k : HasDistDiv (polyhedralFlux (edgesk k)) (μpk k) (μmk k) :=
        hFk_eq ▸ (hstep k).2.2
      exact ⟨edgesk k, μpk k, μmk k, (hstep k).1, hμpk_def.1 k, hμmk_def.1 k, hdiv_k,
        hk_cost.le, hk_p, hk_m⟩
    choose edges νp νm hedges hνp_prob hνm_prob hdiv_seq hcost_seq htest_p htest_m using hdiag
    have hνp_ws : MeasureWeakStarTendsto νp μp := by
      refine hΦ_test νp μp hνp_prob inferInstance fun m ↦ ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨max m N, fun j hj ↦ ?_⟩
      rw [Real.dist_eq]
      refine (htest_p j m (le_trans (le_max_left m N) hj)).trans ?_
      have hNj : (N : ℝ) + 1 ≤ (j : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (le_trans (le_max_right m N) hj) 1
      exact (one_div_le_one_div_of_le (by positivity) hNj).trans_lt hN
    have hνm_ws : MeasureWeakStarTendsto νm μm := by
      refine hΦ_test νm μm hνm_prob inferInstance fun m ↦ ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨max m N, fun j hj ↦ ?_⟩
      rw [Real.dist_eq]
      refine (htest_m j m (le_trans (le_max_left m N) hj)).trans ?_
      have hNj : (N : ℝ) + 1 ≤ (j : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (le_trans (le_max_right m N) hj) 1
      exact (one_div_le_one_div_of_le (by positivity) hNj).trans_lt hN
    have hred : ∀ j : ℕ,
        ∃ edges' : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
          (∀ e ∈ edges', 0 ≤ e.1 ∧ e.1 ≤ 1 ∧ e.2.1 ∈ K ∧ e.2.2 ∈ K) ∧
          HasDistDiv (polyhedralFlux edges')
            ((νp j).map (Optimization.metricProj K))
            ((νm j).map (Optimization.metricProj K)) ∧
          (polyhedralFlux edges').variation Kᶜ = 0 ∧
          polyhedralBranchedCost τ edges' ≤ polyhedralBranchedCost τ (edges j) ∧
          (polyhedralFlux edges').variation Set.univ ≤
            polyhedralBranchedCost τ (edges j) / ENNReal.ofReal (τ 1) := by
      intro j
      have := hνp_prob j
      have := hνm_prob j
      obtain ⟨edges', he', hdiv', hsupp', hcost', hvar'⟩ :=
        exists_acyclic_projected_polyhedral_reduction hτ0 hτ_mono hτ_conc hK_comp hK_conv hK_ne
          (hedges j) (hdiv_seq j)
      exact ⟨edges', he', hdiv', hsupp', hcost', hvar' hτ1_pos⟩
    choose edges' hedges' hdiv' hsupp' hcost' hvar' using hred
    let νp' : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
      fun j ↦ (νp j).map (Optimization.metricProj K)
    let νm' : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
      fun j ↦ (νm j).map (Optimization.metricProj K)
    have hνp'_ws : MeasureWeakStarTendsto νp' μp :=
      measureWeakStarTendsto_map_metricProj hK_comp hK_conv hνp_ws hμp
    have hνm'_ws : MeasureWeakStarTendsto νm' μm :=
      measureWeakStarTendsto_map_metricProj hK_comp hK_conv hνm_ws hμm
    set C : ℝ≥0∞ := (I + 1) / ENNReal.ofReal (τ 1)
    have hC_ne_top : C ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hI_ne_top, ENNReal.one_ne_top⟩)
        (ENNReal.ofReal_pos.mpr hτ1_pos).ne'
    have hvar_C : ∀ j, (polyhedralFlux (edges' j)).variation Set.univ ≤ C := fun j ↦ by
      refine (hvar' j).trans (ENNReal.div_le_div_right ?_ _)
      refine (hcost_seq j).trans ?_
      have hinv1 : ((j : ℝ≥0∞) + 1)⁻¹ ≤ 1 :=
        ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.le_add_left 1 j)
      gcongr
    obtain ⟨F, φ, _, hFK, hφ_mono, hF_ws⟩ :=
      exists_subseq_vectorMeasureWeakStarTendsto_of_isCompact_support
        hK_comp hC_ne_top hsupp' hvar_C
    have hνp'_def := (measureWeakStarTendsto_def _ _).mp hνp'_ws
    have hνm'_def := (measureWeakStarTendsto_def _ _).mp hνm'_ws
    have hνp'_sub : MeasureWeakStarTendsto (fun r ↦ νp' (φ r)) μp :=
      (measureWeakStarTendsto_def _ _).mpr
        ⟨fun r ↦ hνp'_def.1 (φ r), hνp'_def.2.1,
          fun ψ hψ hcs ↦ (hνp'_def.2.2 ψ hψ hcs).comp hφ_mono.tendsto_atTop⟩
    have hνm'_sub : MeasureWeakStarTendsto (fun r ↦ νm' (φ r)) μm :=
      (measureWeakStarTendsto_def _ _).mpr
        ⟨fun r ↦ hνm'_def.1 (φ r), hνm'_def.2.1,
          fun ψ hψ hcs ↦ (hνm'_def.2.2 ψ hψ hcs).comp hφ_mono.tendsto_atTop⟩
    have hseq_F : IsApproxGraphSeq (fun r ↦ polyhedralFlux (edges' (φ r)))
        (fun r ↦ νp' (φ r)) (fun r ↦ νm' (φ r)) (fun r ↦ edges' (φ r)) F μp μm :=
      (isApproxGraphSeq_def _ _ _ _ _ _ _).mpr
        ⟨fun r ↦ ⟨fun e he ↦ (hedges' (φ r) e he).1, rfl, hdiv' (φ r)⟩,
          hF_ws, hνp'_sub, hνm'_sub⟩
    have hcost_F_le : branchedTransportCost τ μp μm F ≤ I := by
      rw [branchedTransportCost_def]
      refine (iInf_le _ (fun r ↦ polyhedralFlux (edges' (φ r)))).trans ?_
      refine (iInf_le _ (fun r ↦ νp' (φ r))).trans ?_
      refine (iInf_le _ (fun r ↦ νm' (φ r))).trans ?_
      refine (iInf_le _ (fun r ↦ edges' (φ r))).trans ?_
      refine (iInf_le _ hseq_F).trans ?_
      have hbound : ∀ r, polyhedralBranchedCost τ (edges' (φ r)) ≤
          I + ((φ r : ℝ≥0∞) + 1)⁻¹ :=
        fun r ↦ (hcost' (φ r)).trans (hcost_seq (φ r))
      have hlim_rhs : Tendsto (fun r ↦ I + ((φ r : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 I) := by
        have hinv0 : Tendsto (fun j : ℕ ↦ ((j : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
          have hreal : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
            simpa [Function.comp_def, ENNReal.ofReal_zero] using
              (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
          refine hreal.congr fun j ↦ ?_
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
            ENNReal.ofReal_add (Nat.cast_nonneg j) zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        have hsub0 := hinv0.comp hφ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.add hsub0
      calc
        liminf (fun r ↦ polyhedralBranchedCost τ (edges' (φ r))) atTop
            ≤ liminf (fun r ↦ I + ((φ r : ℝ≥0∞) + 1)⁻¹) atTop :=
              liminf_le_liminf (Eventually.of_forall hbound)
                (by isBoundedDefault) (by isBoundedDefault)
        _ = I := hlim_rhs.liminf_eq
    have hdiv_F : HasDistDiv F μp μm :=
      hasDistDiv_of_branchedTransportCost_lt_top (lt_of_le_of_lt hcost_F_le hlt)
    exact ⟨F, hdiv_F, hFK, le_antisymm hcost_F_le (iInf₂_le F hdiv_F)⟩

end MeasureTheory
