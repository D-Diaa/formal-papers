module

public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleRigidity
public import PaperLib.Probability.RandomMatrixUniversality.EdgeResolventTail

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Edge Local Semicircle Consequences for Truncated Wigner and GUE Ensembles

Under standard Lean axioms, edge sandwich good-event convergence and interpolated edge resolvent
good-event tail
bounds bridging `LocalSemicircleRigidity`, `EdgeResolventTail`, and `EdgeWindowAsymptotics` to
`SmoothedEdgeComparisonHyp` and `EdgeGreenComparison`.

## Main theorems
* `ProbabilityTheory.tendsto_edgeSandwichGoodEvent_compl_trunc`
* `ProbabilityTheory.tendsto_edgeSandwichGoodEvent_compl_gue`
* `ProbabilityTheory.eventually_prob_not_mem_edgeResolventGood_interp`
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

section Helpers

private lemma interpWignerGue_eq_real_smul_lse {Ω : Type*} {N : ℕ}
    (A : Ω → Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) (p : Ω × (Fin N × Fin N → ℝ)) :
    interpWignerGue A θ p =
      Real.cos θ • A p.1 + Real.sin θ • gaussianEnsemble 2 N p.2 := by
  ext i j
  simp [interpWignerGue_def, Complex.real_smul]

private lemma truncWigner_package
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N))
    (hmom : HasUniformMoments H P μ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ 0 ≤ c₂ ∧ (∀ r, 0 ≤ truncMomentSeq μ r) ∧
      (∀ N, N₀ ≤ N →
        IsNormalizedTruncWigner (truncWignerMatrix (H N) (P N) (1 / 200)) (P N) c₂ (1 / 200)) ∧
      (∀ N, N₀ ≤ N → ∀ r (q : Fin N × Fin N),
        ∫ ω, |Real.sqrt N * wignerRealCoord (truncWignerMatrix (H N) (P N) (1 / 200) ω) q| ^ r
          ∂(P N) ≤ truncMomentSeq μ r) ∧
      (∀ N, N₀ ≤ N → ∀ θ : ℝ,
        IsInterpolatedWigner ((P N).prod (gaussianMatrixMeasure N))
          (fun p ↦ truncWignerMatrix (H N) (P N) (1 / 200) p.1)
          (fun p ↦ gaussianEnsemble 2 N p.2)
          θ c₂ (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200)) (truncMomentSeq μ)) := by
  obtain ⟨N₀, hN₀1, hnorm, hcm, _⟩ :=
    exists_isNormalizedTruncWigner hW hsym hmom (by norm_num : (0 : ℝ) < 1 / 200)
  have hc₂ : 0 ≤ c₂ := by
    have h0 := (hnorm N₀ le_rfl).integral_sq_diag_le ⟨0, hN₀1⟩
    have hnn : 0 ≤ ∫ ω, wignerRealCoord
        (truncWignerMatrix (H N₀) (P N₀) (1 / 200) ω) (⟨0, hN₀1⟩, ⟨0, hN₀1⟩) ^ 2 ∂(P N₀) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hN₀pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀1
    exact (div_nonneg_iff.mp (hnn.trans h0)).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have hμ1 : 0 < μ 1 := ((hasUniformMoments_def H P μ).mp hmom 1 le_rfl).1
  have hμ_nn : ∀ r, 0 ≤ truncMomentSeq μ r := by
    intro r; cases r with
    | zero => simp
    | succ m =>
      rw [truncMomentSeq_succ]
      have hm := ((hasUniformMoments_def H P μ).mp hmom (m + 1) (Nat.succ_pos m)).1
      positivity
  have hAmom : ∀ N, N₀ ≤ N → ∀ r (q : Fin N × Fin N),
      ∫ ω, |Real.sqrt N * wignerRealCoord (truncWignerMatrix (H N) (P N) (1 / 200) ω) q| ^ r
        ∂(P N) ≤ truncMomentSeq μ r := by
    intro N hN r q
    cases r with
    | zero => simp [probReal_univ]
    | succ m =>
      rw [truncMomentSeq_succ]
      exact hcm (m + 1) (Nat.succ_pos m) N hN q
  refine ⟨N₀, hN₀1, hc₂, hμ_nn, hnorm, hAmom, fun N hN θ ↦
    (hnorm N hN).isInterpolatedWigner (hN₀1.trans hN) hμ_nn (hAmom N hN) θ⟩

private lemma edgeWindow_abs_sub_two_le {k : ℕ} (t : Fin k → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let C_E : ℝ := 1 + ∑ r : Fin k, |t r|
    (∀ r : Fin k,
      |(2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * t r) - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200)) ∧
    |edgeWindowCutoff N - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := by
  intro C_E
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum_nn : 0 ≤ ∑ r : Fin k, |t r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCE1 : 1 ≤ C_E := by dsimp only [C_E]; linarith
  refine ⟨fun r ↦ ?_, ?_⟩
  · have htr : |t r| ≤ C_E := by
      have h1 : |t r| ≤ ∑ q : Fin k, |t q| :=
        Finset.single_le_sum (fun q _ ↦ abs_nonneg (t q)) (Finset.mem_univ r)
      dsimp only [C_E]; linarith
    have hrpow_le : (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
    calc (N : ℝ) ^ (-(2 : ℝ) / 3) * |t r|
        ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) * C_E :=
          mul_le_mul hrpow_le htr (abs_nonneg _) (Real.rpow_nonneg hNpos.le _)
      _ = C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := mul_comm _ _
  · rw [edgeWindowCutoff_def, add_sub_cancel_left, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hNpos.le _) hCE1

private lemma tendsto_edgeSandwichGoodEvent_compl_of_bounds
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (Q : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (Q N)] (M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    (hM : ∀ N, 1 ≤ N → ∀ ω, (M N ω).IsHermitian)
    {k : ℕ} (t : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hrig : ∀ᶠ n : ℕ in atTop,
      (Q (n + 1)).real {ω | rigidityCutoff (n + 1) <
        (hM (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨0, by simp⟩} ≤
        ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ))
    (hIm : ∀ᶠ n : ℕ in atTop,
      ∀ E : ℝ, |E - 2| ≤ (1 + ∑ r : Fin k, |t r|) * ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) →
        (Q (n + 1)).real {ω | 10 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) <
          (normTrace (M (n + 1) ω)
            ((E : ℂ) + Complex.I * (edgeUpperEta (n + 1) : ℂ))).im} ≤
          ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) :
    Tendsto (fun n ↦ (Q (n + 1)).real
      {ω | EdgeSandwichGoodEvent
        (M (n + 1) ω) (hM (n + 1) (Nat.succ_pos n) ω) (Nat.succ_pos n)
        (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
        (edgeWindowCutoff (n + 1)) (edgeCmpEta (n + 1))
        ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      (Q (n + 1)).real {ω | EdgeSandwichGoodEvent
        (M (n + 1) ω) (hM (n + 1) (Nat.succ_pos n) ω) (Nat.succ_pos n)
        (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
        (edgeWindowCutoff (n + 1)) (edgeCmpEta (n + 1))
        ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ ≤
        ((k + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
    filter_upwards [hrig, hIm, eventually_edgeSandwichParams t hδ,
      eventually_edgeSandwich_htail t hδ] with n hrig_n hIm_n hpar_n htail_n
    set N := n + 1
    have hN1 : 1 ≤ N := Nat.succ_pos n
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hcast : (n + 1 : ℝ) = (N : ℝ) := by dsimp only [N]; push_cast; ring
    set l : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3) * δ
    set I₀ : ℝ := 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240)
    have hl_pos : 0 < l := mul_pos (Real.rpow_pos_of_pos hNpos _) hδ
    have hI₀_nn : 0 ≤ I₀ := by positivity
    obtain ⟨⟨hηc_pos, _⟩, hl_le, _, hrig_le, _, _, _⟩ := hpar_n
    obtain ⟨hE1_win, hE2_win⟩ := edgeWindow_abs_sub_two_le t hN1
    let E₁ : Fin k → ℝ := fun r ↦ 2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * t r
    let S_rig : Set (Ω N) :=
      {ω | rigidityCutoff N < (hM N hN1 ω).eigenvalues₀ ⟨0, by simp; omega⟩}
    let S_E2 : Set (Ω N) :=
      {ω | I₀ < (normTrace (M N ω) ((edgeWindowCutoff N : ℂ) +
        Complex.I * (edgeUpperEta N : ℂ))).im}
    let S_E1 : Fin k → Set (Ω N) := fun r ↦
      {ω | I₀ < (normTrace (M N ω) ((E₁ r : ℂ) + Complex.I * (edgeUpperEta N : ℂ))).im}
    have hsub : {ω | EdgeSandwichGoodEvent (M N ω) (hM N hN1 ω) hN1
          (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
          (edgeWindowCutoff N) (edgeCmpEta N) ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ ⊆
        S_rig ∪ (S_E2 ∪ ⋃ r ∈ (Finset.univ : Finset (Fin k)), S_E1 r) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, not_or, not_exists, S_rig, S_E2,
        S_E1, Set.mem_ofPred_eq, not_lt, forall_const] at hnot
      obtain ⟨hlam, hIm2, hIm1⟩ := hnot
      have hgood : EdgeSandwichGoodEvent (M N ω) (hM N hN1 ω) hN1 E₁
          (edgeWindowCutoff N) (edgeCmpEta N) l :=
        edgeSandwichGoodEvent_of_upper_eta hN1 (hM N hN1 ω) hηc_pos hl_pos hl_le hI₀_nn
          (hlam.trans hrig_le) hIm1 hIm2 htail_n
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hcast] at hω
      exact hω hgood
    have h1u := measureReal_mono (μ := Q N) hsub
    have h2u := measureReal_union_le (μ := Q N) S_rig
      (S_E2 ∪ ⋃ r ∈ (Finset.univ : Finset (Fin k)), S_E1 r)
    have h3u := measureReal_union_le (μ := Q N) S_E2
      (⋃ r ∈ (Finset.univ : Finset (Fin k)), S_E1 r)
    have h4u := measureReal_biUnion_finset_le (P := Q N) (Finset.univ : Finset (Fin k)) S_E1
    have hE2_bd : (Q N).real S_E2 ≤ (N : ℝ) ^ (-1 : ℝ) := hIm_n (edgeWindowCutoff N) hE2_win
    have hE1_sum : ∑ r ∈ (Finset.univ : Finset (Fin k)), (Q N).real (S_E1 r) ≤
        (k : ℝ) * (N : ℝ) ^ (-1 : ℝ) := by
      calc ∑ r ∈ (Finset.univ : Finset (Fin k)), (Q N).real (S_E1 r)
          ≤ ∑ _r ∈ (Finset.univ : Finset (Fin k)), (N : ℝ) ^ (-1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ hIm_n (E₁ r) (hE1_win r)
        _ = (k : ℝ) * (N : ℝ) ^ (-1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast_k : ((k + 2 : ℕ) : ℝ) * (N : ℝ) ^ (-1 : ℝ) =
        (N : ℝ) ^ (-1 : ℝ) + (N : ℝ) ^ (-1 : ℝ) + (k : ℝ) * (N : ℝ) ^ (-1 : ℝ) := by
      push_cast; ring
    linarith
  have htend : Tendsto (fun n : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop zero_lt_one).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [mul_zero] using h1.const_mul ((k + 2 : ℕ) : ℝ)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound htend

end Helpers

/-- **Vanishing edge sandwich bad-event probability for truncated Wigner matrices**:
for every complex Hermitian standard Wigner ensemble with uniform moments, threshold vector `t`,
and `δ > 0`, the complement of `EdgeSandwichGoodEvent` for `truncWignerMatrix` at scales
`(edgeWindowCutoff, edgeCmpEta, (n + 1)^(-2/3) * δ)` has probability tending to `0`. -/
theorem tendsto_edgeSandwichGoodEvent_compl_trunc
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N))
    (hmom : HasUniformMoments H P μ) {k : ℕ} (t : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (P (n + 1)).real
      {ω | EdgeSandwichGoodEvent
        (truncWignerMatrix (H (n + 1)) (P (n + 1)) (1 / 200) ω)
        (isHermitian_truncWignerMatrix (H (n + 1)) (P (n + 1)) (1 / 200) ω)
        (Nat.succ_pos n)
        (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
        (edgeWindowCutoff (n + 1)) (edgeCmpEta (n + 1))
        ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ) atTop (𝓝 0) := by
  let C_E : ℝ := 1 + ∑ r : Fin k, |t r|
  have hCE : 0 ≤ C_E := by
    have : 0 ≤ ∑ r : Fin k, |t r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [C_E]; linarith
  obtain ⟨N_tr, hNtr1, hc₂, hμ_nn, hnorm, hAmom, hinterp⟩ := truncWigner_package hW hsym hmom
  obtain ⟨N_rig, _, hrig⟩ := prob_truncWigner_eigenvalues₀_zero_gt_le hc₂ hμ_nn 1
  obtain ⟨N_im, _, hIm⟩ := prob_edgeUpper_im_normTrace_gt_le hc₂ hμ_nn hCE 1
  obtain ⟨N_R, _, hN_R⟩ :=
    exists_nat_mul_rpow_le 2 (-(1 / 2 : ℝ) + 1 / 200) (-(1 : ℝ) / 4) (by norm_num)
  refine tendsto_edgeSandwichGoodEvent_compl_of_bounds P
    (fun N ↦ truncWignerMatrix (H N) (P N) (1 / 200))
    (fun N _ ↦ isHermitian_truncWignerMatrix (H N) (P N) (1 / 200)) t hδ ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max N_tr N_rig)] with n hn
    have hN_tr : N_tr ≤ n + 1 := ((le_max_left _ _).trans hn).trans (Nat.le_succ n)
    have hN_rig : N_rig ≤ n + 1 := ((le_max_right _ _).trans hn).trans (Nat.le_succ n)
    exact hrig (n + 1) hN_rig (hnorm (n + 1) hN_tr) (hAmom (n + 1) hN_tr)
  · filter_upwards [Filter.eventually_ge_atTop (max N_tr (max N_im N_R))] with n hn
    intro E hE
    have hN_tr : N_tr ≤ n + 1 := ((le_max_left _ _).trans hn).trans (Nat.le_succ n)
    have hN_im : N_im ≤ n + 1 :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
    have hN_R_le : N_R ≤ n + 1 :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
    let S : Set (Ω (n + 1)) :=
      {ω | 10 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) <
        (normTrace (truncWignerMatrix (H (n + 1)) (P (n + 1)) (1 / 200) ω)
          ((E : ℂ) + Complex.I * (edgeUpperEta (n + 1) : ℂ))).im}
    have hprod_eq : S ×ˢ (Set.univ : Set (Fin (n + 1) × Fin (n + 1) → ℝ)) =
        {p | 10 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) <
          (normTrace (Real.cos 0 • truncWignerMatrix (H (n + 1)) (P (n + 1)) (1 / 200) p.1 +
              Real.sin 0 • gaussianEnsemble 2 (n + 1) p.2)
            ((E : ℂ) + Complex.I * (edgeUpperEta (n + 1) : ℂ))).im} := by
      ext p
      simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq, S,
        Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    have hmeas_eq : (P (n + 1)).real S =
        ((P (n + 1)).prod (gaussianMatrixMeasure (n + 1))).real
          (S ×ˢ (Set.univ : Set (Fin (n + 1) × Fin (n + 1) → ℝ))) := by
      rw [measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
        measure_univ, ENNReal.toReal_one, mul_one]
    rw [hmeas_eq, hprod_eq]
    exact hIm (n + 1) hN_im (hinterp (n + 1) hN_tr 0) (hN_R (n + 1) hN_R_le) E hE

/-- **Vanishing edge sandwich bad-event probability for complex GUE**:
at scales `(edgeWindowCutoff, edgeCmpEta, (n + 1)^(-2/3) * δ)`, the complement of
`EdgeSandwichGoodEvent` for `gaussianEnsemble 2` has probability tending to `0`. -/
theorem tendsto_edgeSandwichGoodEvent_compl_gue
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N))
    (hmom : HasUniformMoments H P μ) {k : ℕ} (t : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (gaussianMatrixMeasure (n + 1)).real
      {g | EdgeSandwichGoodEvent
        (gaussianEnsemble 2 (n + 1) g)
        (isHermitian_gaussianEnsemble 2 (n + 1) g)
        (Nat.succ_pos n)
        (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
        (edgeWindowCutoff (n + 1)) (edgeCmpEta (n + 1))
        ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ) atTop (𝓝 0) := by
  let C_E : ℝ := 1 + ∑ r : Fin k, |t r|
  have hCE : 0 ≤ C_E := by
    have : 0 ≤ ∑ r : Fin k, |t r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [C_E]; linarith
  obtain ⟨N_tr, hNtr1, hc₂, hμ_nn, hnorm, hAmom, hinterp⟩ := truncWigner_package hW hsym hmom
  obtain ⟨N_rig, _, hrig⟩ := prob_gue_eigenvalues₀_zero_gt_le_of_trunc hc₂ hμ_nn 1
  obtain ⟨N_im, _, hIm⟩ := prob_edgeUpper_im_normTrace_gt_le hc₂ hμ_nn hCE 1
  obtain ⟨N_R, _, hN_R⟩ :=
    exists_nat_mul_rpow_le 2 (-(1 / 2 : ℝ) + 1 / 200) (-(1 : ℝ) / 4) (by norm_num)
  refine tendsto_edgeSandwichGoodEvent_compl_of_bounds gaussianMatrixMeasure
    (fun N ↦ gaussianEnsemble 2 N) (fun N _ ↦ isHermitian_gaussianEnsemble 2 N) t hδ ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max N_tr N_rig)] with n hn
    have hN_tr : N_tr ≤ n + 1 := ((le_max_left _ _).trans hn).trans (Nat.le_succ n)
    have hN_rig : N_rig ≤ n + 1 := ((le_max_right _ _).trans hn).trans (Nat.le_succ n)
    exact hrig (n + 1) hN_rig (hnorm (n + 1) hN_tr) (hAmom (n + 1) hN_tr)
  · filter_upwards [Filter.eventually_ge_atTop (max N_tr (max N_im N_R))] with n hn
    intro E hE
    have hN_tr : N_tr ≤ n + 1 := ((le_max_left _ _).trans hn).trans (Nat.le_succ n)
    have hN_im : N_im ≤ n + 1 :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
    have hN_R_le : N_R ≤ n + 1 :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
    let T : Set (Fin (n + 1) × Fin (n + 1) → ℝ) :=
      {g | 10 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) <
        (normTrace (gaussianEnsemble 2 (n + 1) g)
          ((E : ℂ) + Complex.I * (edgeUpperEta (n + 1) : ℂ))).im}
    have hprod_eq : (Set.univ : Set (Ω (n + 1))) ×ˢ T =
        {p | 10 * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) <
          (normTrace (Real.cos (Real.pi / 2) •
              truncWignerMatrix (H (n + 1)) (P (n + 1)) (1 / 200) p.1 +
              Real.sin (Real.pi / 2) • gaussianEnsemble 2 (n + 1) p.2)
            ((E : ℂ) + Complex.I * (edgeUpperEta (n + 1) : ℂ))).im} := by
      ext p
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq, T,
        Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
    have hmeas_eq : (gaussianMatrixMeasure (n + 1)).real T =
        ((P (n + 1)).prod (gaussianMatrixMeasure (n + 1))).real
          ((Set.univ : Set (Ω (n + 1))) ×ˢ T) := by
      rw [measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
        measure_univ, ENNReal.toReal_one, one_mul]
    rw [hmeas_eq, hprod_eq]
    exact hIm (n + 1) hN_im (hinterp (n + 1) hN_tr (Real.pi / 2)) (hN_R (n + 1) hN_R_le) E hE

/-- **Eventual interpolated edge resolvent good-event tail**: for all sufficiently large `N = n + 1`
and all `θ ∈ [0, π / 2]`, the interpolated truncated Wigner--GUE matrix lies outside
`edgeResolventGood N pts (edgeDeltaG N)` with probability at most `(2 * k) * N^(-20)`. -/
theorem eventually_prob_not_mem_edgeResolventGood_interp
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N))
    (hmom : HasUniformMoments H P μ) {k : ℕ} (t : Fin k → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let N := n + 1
      let E₁ : Fin k → ℝ := fun r ↦ 2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * t r
      let E₂ : Fin k → ℝ := fun _ ↦ edgeWindowCutoff N
      let pts : Finset ℂ :=
        Finset.univ.image (fun r : Fin k ↦ (E₁ r : ℂ) + Complex.I * (edgeCmpEta N : ℂ)) ∪
        Finset.univ.image (fun r : Fin k ↦ (E₂ r : ℂ) + Complex.I * (edgeCmpEta N : ℂ))
      ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        ((P N).prod (gaussianMatrixMeasure N)).real
          {p | interpWignerGue (truncWignerMatrix (H N) (P N) (1 / 200)) θ p ∉
            edgeResolventGood N pts (edgeDeltaG N)} ≤
          (2 * (k : ℝ)) * (N : ℝ) ^ (-(20 : ℝ)) := by
  let C_E : ℝ := 1 + ∑ r : Fin k, |t r|
  have hCE : 0 ≤ C_E := by
    have : 0 ≤ ∑ r : Fin k, |t r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [C_E]; linarith
  obtain ⟨N_tr, _, hc₂, hμ_nn, _, _, hinterp⟩ := truncWigner_package hW hsym hmom
  obtain ⟨N_res, _, hres⟩ := prob_not_mem_edgeResolventGood_le hc₂ hμ_nn hCE 20
  obtain ⟨N_R, _, hN_R⟩ :=
    exists_nat_mul_rpow_le 2 (-(1 / 2 : ℝ) + 1 / 200) (-(1 : ℝ) / 4) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop (max N_tr (max N_res N_R))] with n hn
  intro N E₁ E₂ pts θ _
  have hN1 : 1 ≤ N := Nat.succ_pos n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_tr : N_tr ≤ N := ((le_max_left _ _).trans hn).trans (Nat.le_succ n)
  have hN_res : N_res ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
  have hN_R_le : N_R ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
  obtain ⟨hE1_win, hE2_win⟩ := edgeWindow_abs_sub_two_le t hN1
  have hpts : ∀ w ∈ pts, w.im = edgeCmpEta N ∧
      |w.re - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := by
    intro w hw
    simp only [pts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · refine ⟨by simp, ?_⟩
      simpa [E₁, C_E] using hE1_win r
    · refine ⟨by simp, ?_⟩
      simpa [E₂, C_E] using hE2_win
  have hcard : (pts.card : ℝ) ≤ 2 * (k : ℝ) := by
    have hnat : pts.card ≤ 2 * k := by
      calc pts.card
          ≤ (Finset.univ.image (fun r : Fin k ↦ (E₁ r : ℂ) + Complex.I * (edgeCmpEta N : ℂ))).card
            + (Finset.univ.image
                (fun r : Fin k ↦ (E₂ r : ℂ) + Complex.I * (edgeCmpEta N : ℂ))).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin k)).card + (Finset.univ : Finset (Fin k)).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * k := by simp [two_mul]
    exact_mod_cast hnat
  have hset_eq : {p | interpWignerGue (truncWignerMatrix (H N) (P N) (1 / 200)) θ p ∉
        edgeResolventGood N pts (edgeDeltaG N)} =
      {p | Real.cos θ • truncWignerMatrix (H N) (P N) (1 / 200) p.1 +
          Real.sin θ • gaussianEnsemble 2 N p.2 ∉
        edgeResolventGood N pts (edgeDeltaG N)} := by
    ext p; simp only [Set.mem_ofPred_eq, interpWignerGue_eq_real_smul_lse]
  rw [hset_eq]
  exact (hres N hN_res (hinterp N hN_tr θ) (hN_R N hN_R_le) pts hpts).trans
    (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hNpos.le _))

end ProbabilityTheory

end
