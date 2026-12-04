module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeBridge
public import PaperLib.Probability.RandomMatrixUniversality.EdgeStrongLaw

/-!
# Complete Proof of Tracy--Widom `TW₂` Edge Universality (under standard Lean axioms)

Connects the strong edge local semicircle law (`strong_edge_local_law`) and upper edge rigidity
(`edge_upper_rigidity`) from `EdgeStrongLaw` into the end-to-end edge universality bridge
`tracy_widom_gue_edge_universality_of_local_law` from `EdgeBridge`, yielding
`tracy_widom_gue_edge_universality_airy`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped BigOperators NNReal ENNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

noncomputable section

private lemma measure_pi_ne_top_proof {N : ℕ} {ν : Fin N × Fin N → Measure ℝ}
    (hν : ∀ p, IsProbabilityMeasure (ν p)) (S : Set (Fin N × Fin N → ℝ)) :
    Measure.pi ν S ≠ ⊤ := by
  have hpi : IsProbabilityMeasure (Measure.pi ν) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ hν
  exact ne_top_of_le_ne_top (by rw [@measure_univ _ _ _ hpi]; exact ENNReal.one_ne_top)
    (measure_mono (Set.subset_univ S))

private lemma strong_edge_local_law_bridge
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ δ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε)
    (hC_B : 0 < C_B) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hC_4 : 0 < C_4)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
      ∃ Ω : Set (Fin N × Fin N → ℝ),
        MeasurableSet Ω ∧
        (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) ∧
        ∀ g ∈ Ω,
          (∀ p ∉ blockCoords E.T, |g p| ≤ 2 * stage2Cutoff N ε p) ∧
          (∀ z : ℂ, 3 / 2 ≤ z.re → z.re ≤ 4 →
            (N : ℝ) ^ (-1 + γ) ≤ z.im → z.im ≤ 2 →
            (∀ i j : Fin N, twoStepAdj E.T i j →
              ‖E.res g z i j - blockResolvent E.B z i j‖ ≤
                (N : ℝ) ^ δ * edgeControl N ε z) ∧
            (∀ i j : Fin N, ¬ twoStepAdj E.T i j →
              ‖E.res g z i j - blockResolvent E.B z i j‖ ≤
                (N : ℝ) ^ δ * edgeControl N ε z +
                  16 * ∑ a ∈ comp E.T i, ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖)) := by
  obtain ⟨N₀, hN₀⟩ := strong_edge_local_law hc₁ hc₁₂ hc₃ hε hC_B hC_M hC_v hC_4 hγ hγ1 hδ hD
  refine ⟨N₀, fun N hN E ↦ ?_⟩
  obtain ⟨Ω, hΩm, hΩp, hΩl⟩ := hN₀ N hN E
  refine ⟨Ω ∩ supportEvent E, hΩm.inter (measurableSet_supportEvent E), ?_, fun g hg ↦ ?_⟩
  · rw [Set.compl_inter]
    have h1 := measure_pi_ne_top_proof E.hν_prob Ωᶜ
    have h2 := measure_pi_ne_top_proof E.hν_prob (supportEvent E)ᶜ
    have hunion : (Measure.pi E.ν).real (Ωᶜ ∪ (supportEvent E)ᶜ) ≤
        (Measure.pi E.ν).real Ωᶜ + (Measure.pi E.ν).real (supportEvent E)ᶜ := by
      rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_add h1 h2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (measure_union_le _ _)
    calc (Measure.pi E.ν).real (Ωᶜ ∪ (supportEvent E)ᶜ)
        ≤ (Measure.pi E.ν).real Ωᶜ + (Measure.pi E.ν).real (supportEvent E)ᶜ := hunion
      _ ≤ (N : ℝ) ^ (-D) := by rw [prob_compl_supportEvent E, add_zero]; exact hΩp
  · refine ⟨fun p _ ↦ abs_coord_le_of_supportEvent hg.2 p, fun z hre1 hre4 him1 him2 ↦ ?_⟩
    have hbt : E.blockTotal g = E.B := blockTotal_eq_B_of_support hg.2
    have hz_pos : 0 < z.im :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr E.hN) _) him1
    have hz := hΩl g hg.1 z hre1 hre4 him1 him2
    refine ⟨fun i j h2 ↦ by simpa only [hbt] using hz.1 i j h2, fun i j h2 ↦ ?_⟩
    have hbr0 : blockResolvent E.B z i j = 0 :=
      blockResolvent_apply_eq_zero_of_not_rel (equivalence_twoStepAdj_of_goodGraph E.hT)
        E.hB_herm (fun _ _ hxy ↦ E.b_eq_zero_of_not_twoStepAdj hxy) hz_pos h2
    rw [hbr0, sub_zero]
    have hcoef : 16 / z.re ^ 2 ≤ 16 := div_le_self (by norm_num) (by nlinarith)
    have hsum_nn : 0 ≤ ∑ a ∈ comp E.T i, ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    exact (hz.2.1 i j h2).trans (add_le_add_right (mul_le_mul_of_nonneg_right hcoef hsum_nn) _)

private lemma edge_upper_rigidity_bridge
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε)
    (hC_B : 0 < C_B) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hC_4 : 0 < C_4)
    (hγ : 0 < γ) (_ : γ < stage2Delta ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
      (Measure.pi E.ν).real {g | 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) <
        (E.isHermitian_mat g).eigenvalues₀ ⟨0, by simpa using E.hN⟩} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀⟩ := edge_upper_rigidity hc₁ hc₁₂ hc₃ hε hC_B hC_M hC_v hC_4 hγ hD
  refine ⟨N₀, fun N hN E ↦ ?_⟩
  obtain ⟨Ω, _, hΩp, hΩb⟩ := hN₀ N hN E
  have hsub : {g | 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) <
        (E.isHermitian_mat g).eigenvalues₀ ⟨0, by simpa using E.hN⟩} ⊆ Ωᶜ := fun g hg hgΩ ↦
    not_le_of_gt hg ((eigenvalues₀_zero_le_iff E.hN (E.isHermitian_mat g) _).mpr (hΩb g hgΩ))
  exact (measureReal_mono (μ := Measure.pi E.ν) hsub (measure_pi_ne_top_proof E.hν_prob _)).trans
    hΩp

/-- **Tracy--Widom `TW₂` edge universality** (with limit expressed as `airyFredholmSeries s`)
for complex Hermitian asymptotic generalized Wigner ensembles under uniform `(4 + ε)`-moment
bounds (`ε > 0`, `M > 0`). -/
theorem tracy_widom_gue_edge_universality_airy
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hsym : ∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N))
    (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N))
    (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M) (s : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      Filter.atTop (nhds (airyFredholmSeries s)) :=
  tracy_widom_gue_edge_universality_of_local_law
    (fun hc₁ hc₁₂ hc₃ hε hC_B hC_M hC_v hC_4 hγ hγ1 hδ hD ↦
      strong_edge_local_law_bridge hc₁ hc₁₂ hc₃ hε hC_B hC_M hC_v hC_4 hγ hγ1 hδ hD)
    (fun hc₁ hc₁₂ hc₃ hε hC_B hC_M hC_v hC_4 hγ hγs hD ↦
      edge_upper_rigidity_bridge hc₁ hc₁₂ hc₃ hε hC_B hC_M hC_v hC_4 hγ hγs hD)
    P H hε hM hW hsym hmem hmom s

end

end

end ProbabilityTheory
