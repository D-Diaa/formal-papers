module

public import PaperLib.Analysis.Spectral.SpectralApproximation.OsbornKulkarni

/-!
# Sloan Iterated Collocation and Kulkarni Modified Projection Bounds

For bounded linear operators on a complex Banach space `E`, this module establishes the exact
algebraic defect identities, norm-compact convergence, collective compactness, and superconvergent
subspace, eigenvalue, and eigenvector error bounds for classical projection collocation
`A_C n := Q n * T` (including Sloan's iterated approximation `T ψ_n`) and Kulkarni's modified
projection scheme `T_M n := Q n * T + T * Q n - Q n * T * Q n`, together with an explicit
four-order superconvergence witness on `(Fin 2 → ℂ, ‖·‖_∞)`.

## Main declarations

* `PaperLib.ContinuousLinearMap.sloan_and_modified_collocation_bounds`: algebraic identities,
  norm-compact convergence, classical collocation and Sloan iteration bounds, and Kulkarni modified
  projection bounds.

## References

* I. H. Sloan, *Improvement by Iteration for Compact Operator Equations*,
  *Mathematics of Computation* (1976), DOI `10.1090/s0025-5718-1976-0474802-4`.
* R. P. Kulkarni, *A superconvergence result for solutions of compact operator equations*,
  *Bulletin of the Australian Mathematical Society* (2003),
  DOI `10.1017/s0004972700037916`.
* J. E. Osborn, *Spectral approximation for compact operators*, *Mathematics of Computation* (1975),
  DOI `10.1090/s0025-5718-1975-0383117-3`.
* H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*, Kluwer/Springer,
  1996, DOI `10.1007/978-94-009-1740-8`.
* B. N. Parlett, *The Symmetric Eigenvalue Problem*, SIAM, 1998,
  DOI `10.1137/1.9781611971163`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TauCeti TauCeti.Contour _root_.ContinuousLinearMap
open scoped BigOperators ENNReal Interval NNReal Real

namespace PaperLib.ContinuousLinearMap

/-! ## 1. Sloan Iterated Collocation and Kulkarni Modified Projection Bounds -/

section SloanModifiedCollocation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma isCompactOperator_mul_left_of_isCompactOperator {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) (S : E →L[ℂ] E) : IsCompactOperator (S * T) :=
  (((isCollectivelyCompact_singleton_iff T).mpr hT).comp_left S).isCompactOperator
    (mem_image_of_mem _ (mem_singleton T))

private lemma isCompactOperator_mul_right_of_isCompactOperator {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) (S : E →L[ℂ] E) : IsCompactOperator (T * S) :=
  (((isCollectivelyCompact_singleton_iff T).mpr hT).comp_bounded_right
    ⟨‖S‖, fun _ h ↦ (mem_singleton_iff.mp h) ▸ le_rfl⟩).isCompactOperator
    ⟨T, mem_singleton T, S, mem_singleton S, rfl⟩

private lemma isCollectivelyCompact_of_tendsto_norm_of_isCompactOperator
    {B : ℕ → E →L[ℂ] E} {T : E →L[ℂ] E}
    (hB_comp : ∀ n, IsCompactOperator (B n)) (hlim : Tendsto B atTop (𝓝 T)) :
    IsCollectivelyCompact (Set.range B) := by
  rw [isCollectivelyCompact_iff, Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 4) (by positivity)
  have hfin_ic : IsCollectivelyCompact
      (⋃ k ∈ (Finset.range (N + 1) : Set ℕ), ({B k} : Set (E →L[ℂ] E))) :=
    isCollectivelyCompact_biUnion (Finset.finite_toSet _) fun k _ ↦
      (isCollectivelyCompact_singleton_iff (B k)).mpr (hB_comp k)
  have hfin_tb : TotallyBounded
      (⋃ k ∈ (Finset.range (N + 1) : Set ℕ), (B k : E → E) '' Metric.closedBall 0 1) := by
    rw [isCollectivelyCompact_iff] at hfin_ic; simpa [Set.biUnion_singleton] using hfin_ic
  obtain ⟨t, htfin, ht⟩ := Metric.totallyBounded_iff.mp hfin_tb (ε / 2) (half_pos hε)
  refine ⟨t, htfin, fun y hy ↦ ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  by_cases hn : n ≤ N
  · obtain ⟨z, hz, hBz⟩ := mem_iUnion₂.mp (ht (Set.mem_iUnion₂.mpr
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), x, hx, rfl⟩))
    exact mem_iUnion₂.mpr ⟨z, hz, Metric.ball_subset_ball (half_lt_self hε).le hBz⟩
  · push Not at hn
    obtain ⟨z, hz, hBz⟩ := mem_iUnion₂.mp (ht (Set.mem_iUnion₂.mpr
      ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N), x, hx, rfl⟩))
    refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩; rw [Metric.mem_ball] at hBz ⊢
    have h1 : dist (B n x) (T x) < ε / 4 := by
      rw [dist_eq_norm]; exact ((B n - T).le_opNorm x).trans_lt
        ((mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)).trans_lt
          (by simpa [dist_eq_norm] using hN n hn.le))
    have h2 : dist (B N x) (T x) < ε / 4 := by
      rw [dist_eq_norm]; exact ((B N - T).le_opNorm x).trans_lt
        ((mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)).trans_lt
          (by simpa [dist_eq_norm] using hN N le_rfl))
    exact (dist_triangle (B n x) (B N x) z).trans_lt ((add_lt_add
      ((dist_triangle (B n x) (T x) (B N x)).trans_lt
        ((add_lt_add h1 (by rwa [dist_comm])).trans_eq (by ring))) hBz).trans_eq (add_halves ε))

omit [CompleteSpace E] in
private lemma norm_mul_sub_mul_comp_le
    {T L R B : E →L[ℂ] E} (M₀ : Submodule ℂ E)
    (hLR : L * (T - B) = R * T * (T - B)) :
    ‖(L * (T - B) * T).comp M₀.subtypeL‖ ≤ ‖R‖ * ‖(T * (T - B) * T).comp M₀.subtypeL‖ := by
  have heq : L * (T - B) * T = R * (T * (T - B) * T) := by
    rw [hLR, mul_assoc R T (T - B), mul_assoc R (T * (T - B)) T]
  rw [heq, _root_.ContinuousLinearMap.mul_def R (T * (T - B) * T),
    _root_.ContinuousLinearMap.comp_assoc]
  exact _root_.ContinuousLinearMap.opNorm_comp_le R ((T * (T - B) * T).comp M₀.subtypeL)

omit [CompleteSpace E] in
private lemma sloan_or_modified_opNorm_bounds
    {T : E →L[ℂ] E} (M₀ : Submodule ℂ E)
    {Q B : ℕ → E →L[ℂ] E} {C_Q : ℝ} (hQ_bound : ∀ n, ‖Q n‖ ≤ C_Q)
    (hBid1 : ∀ n, B n * (T - B n) = Q n * T * (T - B n))
    (hBid2 : ∀ n, (T - B n) ^ 2 = (1 - Q n) * T * (T - B n)) (n : ℕ) :
    ‖(B n * (T - B n) * T).comp M₀.subtypeL‖ ≤
      (C_Q + 1) * ‖(T * (T - B n) * T).comp M₀.subtypeL‖ ∧
    ‖((T - B n) ^ 2 * T).comp M₀.subtypeL‖ ≤
      (1 + C_Q) * ‖(T * (T - B n) * T).comp M₀.subtypeL‖ := by
  have h1_le : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := by
    rw [_root_.ContinuousLinearMap.one_def]; exact _root_.ContinuousLinearMap.norm_id_le
  exact ⟨(norm_mul_sub_mul_comp_le M₀ (hBid1 n)).trans
      (mul_le_mul_of_nonneg_right
        (le_add_of_le_of_nonneg (hQ_bound n) zero_le_one)
        (norm_nonneg ((T * (T - B n) * T).comp M₀.subtypeL))),
    (norm_mul_sub_mul_comp_le M₀ (hBid2 n)).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_le (1 : E →L[ℂ] E) (Q n)).trans (add_le_add h1_le (hQ_bound n)))
      (norm_nonneg ((T * (T - B n) * T).comp M₀.subtypeL)))⟩

/-- **Sloan iterated collocation and Kulkarni modified projection bounds:** for uniformly bounded
idempotents `Q : ℕ → E →L[ℂ] E` (`‖Q n‖ ≤ C_Q`) with `Tendsto (fun n ↦ (1 - Q n) * T) atTop (𝓝 0)`,
classical collocation `A_C n := Q n * T` and Kulkarni's modified projection
`T_M n := Q n * T + T * Q n - Q n * T * Q n` satisfy the exact algebraic error identities,
operator-norm convergence to `T`, collective compactness, and superconvergent subspace, eigenvalue,
and eigenvector error bounds. -/
theorem sloan_and_modified_collocation_bounds
    {T : E →L[ℂ] E} (hT : IsCompactOperator T)
    {l₀ : ℂ} (hl₀ : l₀ ∈ spectrum ℂ T \ {0})
    {C : Cycle} (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {l₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0)
    {Q : ℕ → E →L[ℂ] E} (hQ_idem : ∀ n, IsIdempotentElem (Q n))
    {C_Q : ℝ} (hQ_bound : ∀ n, ‖Q n‖ ≤ C_Q)
    (hQ_tendsto : Tendsto (fun n ↦ (1 - Q n) * T) atTop (𝓝 0)) :
    let E₀ := (T.toLinearMap.toPMap ⊤).rieszProjection C
    let M₀ := LinearMap.range E₀.toLinearMap
    let A_C : ℕ → E →L[ℂ] E := fun n ↦ Q n * T
    let T_M : ℕ → E →L[ℂ] E := fun n ↦ Q n * T + T * Q n - Q n * T * Q n
    (∀ n, T - T_M n = (1 - Q n) * T * (1 - Q n)) ∧
    (∀ n, T_M n * (T - T_M n) = Q n * T * (T - T_M n)) ∧
    (∀ n, (T - T_M n) ^ 2 = (1 - Q n) * T * (T - T_M n)) ∧
    (∀ n, A_C n * (T - A_C n) = Q n * T * (T - A_C n)) ∧
    (∀ n, (T - A_C n) ^ 2 = (1 - Q n) * T * (T - A_C n)) ∧
    Tendsto (fun n ↦ T - A_C n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ T - T_M n) atTop (𝓝 0) ∧
    IsCollectivelyCompact (Set.range A_C) ∧
    IsCollectivelyCompact (Set.range T_M) ∧
    (∃ C_col > 0, ∀ᶠ n in atTop,
      PaperLib.Submodule.banachGap M₀
          (LinearMap.range (((A_C n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) ≤
        C_col * ‖((T - A_C n) * T).comp M₀.subtypeL‖ ∧
      PaperLib.Submodule.banachGap M₀
          ((LinearMap.range (((A_C n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).map
            T.toLinearMap) ≤
        C_col * ‖(T * (T - A_C n) * T).comp M₀.subtypeL‖ ∧
      ‖l₀ - rieszEigenvalueMean (A_C n) C‖ ≤
        C_col * ‖(T * (T - A_C n) * T).comp M₀.subtypeL‖ ∧
      ∀ ψ ∈ LinearMap.range (((A_C n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
        ‖ψ - E₀ ψ‖ ≤ C_col * ‖1 - E₀‖ * ‖((T - A_C n) * T).comp M₀.subtypeL‖ * ‖ψ‖ ∧
        ‖T ψ - E₀ (T ψ)‖ ≤
          C_col * ‖1 - E₀‖ * ‖(T * (T - A_C n) * T).comp M₀.subtypeL‖ * ‖T ψ‖) ∧
    (∃ C_mod > 0, ∀ᶠ n in atTop,
      PaperLib.Submodule.banachGap M₀
          (LinearMap.range (((T_M n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) ≤
        C_mod * ‖((T - T_M n) * T).comp M₀.subtypeL‖ ∧
      PaperLib.Submodule.banachGap M₀
          ((LinearMap.range (((T_M n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).map
            T.toLinearMap) ≤
        C_mod * ‖(T * (T - T_M n) * T).comp M₀.subtypeL‖ ∧
      ‖l₀ - rieszEigenvalueMean (T_M n) C‖ ≤
        C_mod * ‖(T * (T - T_M n) * T).comp M₀.subtypeL‖ ∧
      ∀ ψ ∈ LinearMap.range (((T_M n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
        ‖ψ - E₀ ψ‖ ≤ C_mod * ‖1 - E₀‖ * ‖((T - T_M n) * T).comp M₀.subtypeL‖ * ‖ψ‖ ∧
        ‖T ψ - E₀ (T ψ)‖ ≤
          C_mod * ‖1 - E₀‖ * ‖(T * (T - T_M n) * T).comp M₀.subtypeL‖ * ‖T ψ‖) := by
  dsimp only
  let A_C : ℕ → E →L[ℂ] E := fun n ↦ Q n * T
  let T_M : ℕ → E →L[ℂ] E := fun n ↦ Q n * T + T * Q n - Q n * T * Q n
  have hQ_orth : ∀ n, Q n * (1 - Q n) = 0 := fun n ↦ by
    rw [mul_sub, mul_one, (hQ_idem n).eq, sub_self]
  have hid1 : ∀ n, T - T_M n = (1 - Q n) * T * (1 - Q n) := fun n ↦ by
    simp only [T_M, sub_mul, one_mul, mul_sub, mul_one]; abel
  have hrem : ∀ n, (T * Q n - Q n * T * Q n) * (T - T_M n) = 0 := fun n ↦ by
    have h1 : T * Q n * ((1 - Q n) * T * (1 - Q n)) = 0 := by
      rw [← mul_assoc (T * Q n) ((1 - Q n) * T), ← mul_assoc (T * Q n) (1 - Q n) T,
        mul_assoc T (Q n) (1 - Q n), hQ_orth n, mul_zero, zero_mul, zero_mul]
    have h2 : Q n * T * Q n * ((1 - Q n) * T * (1 - Q n)) = 0 := by
      rw [← mul_assoc (Q n * T * Q n) ((1 - Q n) * T), ← mul_assoc (Q n * T * Q n) (1 - Q n) T,
        mul_assoc (Q n * T) (Q n) (1 - Q n), hQ_orth n, mul_zero, zero_mul, zero_mul]
    rw [hid1 n, sub_mul, h1, h2, sub_self]
  have hid2 : ∀ n, T_M n * (T - T_M n) = Q n * T * (T - T_M n) := fun n ↦ by
    have h1 : T_M n * (T - T_M n) =
        Q n * T * (T - T_M n) + (T * Q n - Q n * T * Q n) * (T - T_M n) := by
      simp only [T_M, add_sub_assoc, add_mul]
    rw [h1, hrem n, add_zero]
  have hid3 : ∀ n, (T - T_M n) ^ 2 = (1 - Q n) * T * (T - T_M n) := fun n ↦ by
    have hsub : T - T_M n = (1 - Q n) * T - (T * Q n - Q n * T * Q n) := by
      simp only [T_M, sub_mul, one_mul]; abel
    rw [sq, hsub, sub_mul, ← hsub, hrem n, sub_zero]
  have hAC_diff : ∀ n, T - A_C n = (1 - Q n) * T := fun n ↦ by simp only [A_C, sub_mul, one_mul]
  have hid4 : ∀ n, A_C n * (T - A_C n) = Q n * T * (T - A_C n) := fun _ ↦ rfl
  have hid5 : ∀ n, (T - A_C n) ^ 2 = (1 - Q n) * T * (T - A_C n) := fun n ↦ by rw [sq, hAC_diff n]
  have hAC_tendsto : Tendsto (fun n ↦ T - A_C n) atTop (𝓝 0) :=
    hQ_tendsto.congr fun n ↦ (hAC_diff n).symm
  have hTM_tendsto : Tendsto (fun n ↦ T - T_M n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ((mul_zero (1 + C_Q)) ▸
      (tendsto_zero_iff_norm_tendsto_zero.mp hQ_tendsto).const_mul (1 + C_Q))
    rw [hid1 n]; exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le (1 : E →L[ℂ] E) (Q n)).trans (add_le_add norm_id_le (hQ_bound n)))
      (norm_nonneg _))).trans_eq (mul_comm _ _)
  have hAC_lim : Tendsto A_C atTop (𝓝 T) := by
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := T)).sub hAC_tendsto
  have hTM_lim : Tendsto T_M atTop (𝓝 T) := by
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := T)).sub hTM_tendsto
  have hAC_coll : IsCollectivelyCompact (Set.range A_C) :=
    isCollectivelyCompact_of_tendsto_norm_of_isCompactOperator
      (fun n ↦ isCompactOperator_mul_left_of_isCompactOperator hT (Q n)) hAC_lim
  have hTM_coll : IsCollectivelyCompact (Set.range T_M) :=
    isCollectivelyCompact_of_tendsto_norm_of_isCompactOperator (fun n ↦
      ((isCompactOperator_mul_left_of_isCompactOperator hT (Q n)).add
        (isCompactOperator_mul_right_of_isCompactOperator hT (Q n))).sub
        (isCompactOperator_mul_right_of_isCompactOperator
          (isCompactOperator_mul_left_of_isCompactOperator hT (Q n)) (Q n))) hTM_lim
  have hE₀_idem : IsIdempotentElem ((T.toLinearMap.toPMap ⊤).rieszProjection C) :=
    LinearPMap.rieszProjection_mul_self hC
  have hmk : ∀ {B : ℕ → E →L[ℂ] E}, IsCollectivelyCompact (Set.range B) →
      (∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 (T x))) →
      (∀ n, B n * (T - B n) = Q n * T * (T - B n)) →
      (∀ n, (T - B n) ^ 2 = (1 - Q n) * T * (T - B n)) →
      ∃ C_b > 0, ∀ᶠ n in atTop,
        PaperLib.Submodule.banachGap
            (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
            (LinearMap.range (((B n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) ≤
          C_b * ‖((T - B n) * T).comp
            (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ ∧
        PaperLib.Submodule.banachGap
            (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
            ((LinearMap.range (((B n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).map
              T.toLinearMap) ≤
          C_b * ‖(T * (T - B n) * T).comp
            (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ ∧
        ‖l₀ - rieszEigenvalueMean (B n) C‖ ≤
          C_b * ‖(T * (T - B n) * T).comp
            (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ ∧
        ∀ ψ ∈ LinearMap.range (((B n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
          ‖ψ - ((T.toLinearMap.toPMap ⊤).rieszProjection C) ψ‖ ≤
            C_b * ‖1 - (T.toLinearMap.toPMap ⊤).rieszProjection C‖ *
              ‖((T - B n) * T).comp
                (LinearMap.range
                  ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ * ‖ψ‖ ∧
          ‖T ψ - ((T.toLinearMap.toPMap ⊤).rieszProjection C) (T ψ)‖ ≤
            C_b * ‖1 - (T.toLinearMap.toPMap ⊤).rieszProjection C‖ *
              ‖(T * (T - B n) * T).comp
                (LinearMap.range
                  ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ *
              ‖T ψ‖ := by
    intro B hB_coll hB_str hBid1 hBid2
    obtain ⟨_, _, C₂, hC₂_pos, hev_osb⟩ :=
      banachGap_range_rieszProjection_le_of_isCollectivelyCompact hT hB_coll hB_str hl₀ hC h0tr h0w
    obtain ⟨C_eig, hC_eig_pos, hev_eig⟩ :=
      norm_rieszEigenvalueMean_sub_le_of_isCollectivelyCompact hT hB_coll hB_str hl₀ hC h0tr h0w
    obtain ⟨C_it, hC_it_pos, hev_it⟩ :=
      banachGap_image_range_rieszProjection_le_of_isCollectivelyCompact
        hT hB_coll hB_str hl₀ hC h0tr h0w
    let C_b : ℝ := max C₂ (max (C_eig * (C_Q + 1)) (C_it * (2 + C_Q)))
    refine ⟨C_b, lt_of_lt_of_le hC₂_pos (le_max_left _ _), ?_⟩
    filter_upwards [hev_osb, hev_eig, hev_it] with n ⟨_, hg1, hg2⟩ heig ⟨_, hit⟩
    obtain ⟨hB_left, hB_sq⟩ := sloan_or_modified_opNorm_bounds
      (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
      hQ_bound hBid1 hBid2 n
    have hgap1 :
        PaperLib.Submodule.banachGap
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
          (LinearMap.range (((B n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) ≤
        C_b * ‖((T - B n) * T).comp
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ :=
      (hg1.trans hg2).trans (mul_le_mul_of_nonneg_right
        (le_max_left C₂ (max (C_eig * (C_Q + 1)) (C_it * (2 + C_Q))))
        (norm_nonneg (((T - B n) * T).comp
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL)))
    have hgap2 :
        PaperLib.Submodule.banachGap
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
          ((LinearMap.range (((B n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).map
            T.toLinearMap) ≤
        C_b * ‖(T * (T - B n) * T).comp
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ :=
      (hit.trans (mul_le_mul_of_nonneg_left
        (by linarith [norm_nonneg ((T * (T - B n) * T).comp
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL)])
        hC_it_pos.le)).trans
        (((mul_assoc _ _ _).symm).trans_le
          (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _))
            (norm_nonneg ((T * (T - B n) * T).comp
              (LinearMap.range
                ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL))))
    refine ⟨hgap1, hgap2,
      (heig.trans (mul_le_mul_of_nonneg_left hB_left hC_eig_pos.le)).trans
        (((mul_assoc _ _ _).symm).trans_le
          (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _))
            (norm_nonneg ((T * (T - B n) * T).comp
              (LinearMap.range
                ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL)))),
      fun ψ hψ ↦ ⟨?_, ?_⟩⟩
    · exact ((norm_sub_idem_apply_le_banachGap hE₀_idem hψ).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap1 (norm_nonneg _))
          (norm_nonneg _))).trans_eq
        (by rw [← mul_assoc ‖1 - (T.toLinearMap.toPMap ⊤).rieszProjection C‖ C_b,
              mul_comm ‖1 - (T.toLinearMap.toPMap ⊤).rieszProjection C‖ C_b])
    · exact ((norm_sub_idem_apply_le_banachGap hE₀_idem (Submodule.mem_map.mpr ⟨ψ, hψ, rfl⟩)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap2 (norm_nonneg _))
          (norm_nonneg _))).trans_eq
        (by rw [← mul_assoc ‖1 - (T.toLinearMap.toPMap ⊤).rieszProjection C‖ C_b,
              mul_comm ‖1 - (T.toLinearMap.toPMap ⊤).rieszProjection C‖ C_b]; rfl)
  exact ⟨hid1, hid2, hid3, hid4, hid5, hAC_tendsto, hTM_tendsto, hAC_coll, hTM_coll,
    hmk hAC_coll (fun x ↦ ((_root_.ContinuousLinearMap.apply ℂ E x).continuous.tendsto T).comp
      hAC_lim) hid4 hid5,
    hmk hTM_coll (fun x ↦ ((_root_.ContinuousLinearMap.apply ℂ E x).continuous.tendsto T).comp
      hTM_lim) hid2 hid3⟩

end SloanModifiedCollocation

/-! ## 2. Four-Order Superconvergence Witness on `(Fin 2 → ℂ, ‖·‖_∞)` -/

section Fin2SuperconvergenceWitness

private def collocEpsR (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

private def collocEpsC (n : ℕ) : ℂ := ((n : ℂ) + 2)⁻¹

private def collocProjFin2 (n : ℕ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  let e := collocEpsC n
  _root_.ContinuousLinearMap.pi
    ![(1 - e ^ 2) • _root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
        e • _root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1,
      (e * (1 - e ^ 2)) • _root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
        (e ^ 2) • _root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1]

private def spectralProjFin2 (n : ℕ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  let e := collocEpsC n
  _root_.ContinuousLinearMap.pi
    ![_root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0,
      e • _root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0]

@[local simp] private lemma collocProjFin2_apply (n : ℕ) (z : Fin 2 → ℂ) :
    let e := collocEpsC n
    collocProjFin2 n z = ![(1 - e ^ 2) * z 0 + e * z 1, e * ((1 - e ^ 2) * z 0 + e * z 1)] := by
  dsimp only [collocProjFin2]; ext i; fin_cases i <;> simp; ring

@[local simp] private lemma spectralProjFin2_apply (n : ℕ) (z : Fin 2 → ℂ) :
    spectralProjFin2 n z = ![z 0, collocEpsC n * z 0] := by
  ext i; fin_cases i <;> simp [spectralProjFin2]

private lemma collocEpsR_pos (n : ℕ) : 0 < collocEpsR n := by dsimp only [collocEpsR]; positivity

private lemma collocEpsR_le_half (n : ℕ) : collocEpsR n ≤ 1 / 2 := by
  dsimp only [collocEpsR]; rw [inv_le_comm₀ (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma collocEpsC_eq_ofReal (n : ℕ) : collocEpsC n = (collocEpsR n : ℂ) := by
  dsimp only [collocEpsC, collocEpsR]; push_cast; rfl

private lemma norm_collocEpsC (n : ℕ) : ‖collocEpsC n‖ = collocEpsR n := by
  rw [collocEpsC_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg (collocEpsR_pos n).le]

private lemma norm_one_sub_collocEpsC_sq (n : ℕ) :
    ‖1 - collocEpsC n ^ 2‖ = 1 - collocEpsR n ^ 2 := by
  have hε0 := collocEpsR_pos n; have hεh := collocEpsR_le_half n
  rw [collocEpsC_eq_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]

private lemma isResolventAt_smul_idem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E →L[ℂ] E} (hP : IsIdempotentElem P) {μ z : ℂ} (hzμ : z ≠ μ) (hz0 : z ≠ 0) :
    LinearPMap.IsResolventAt ((μ • P).toLinearMap.toPMap ⊤) z
      ((z - μ)⁻¹ • P + z⁻¹ • (1 - P)) where
  mem_domain _ := Submodule.mem_top
  smul_sub_apply y := by
    have hP2 : P (P y) = P y := by
      simpa only [mul_apply_eq_comp, comp_apply] using DFunLike.congr_fun hP.eq y
    change z • ((z - μ)⁻¹ • P y + z⁻¹ • (y - P y)) -
      μ • P ((z - μ)⁻¹ • P y + z⁻¹ • (y - P y)) = y
    rw [P.map_add, P.map_smul, P.map_smul, P.map_sub, hP2, sub_self, smul_zero, add_zero,
      smul_add, smul_smul, smul_smul, smul_smul, smul_sub, mul_inv_cancel₀ hz0, one_smul]
    have hcoeff : (z * (z - μ)⁻¹ - μ * (z - μ)⁻¹) • P y = P y := by
      rw [← sub_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hzμ), one_smul]
    calc (z * (z - μ)⁻¹) • P y + (y - (1 : ℂ) • P y) - (μ * (z - μ)⁻¹) • P y
        = (z * (z - μ)⁻¹ - μ * (z - μ)⁻¹) • P y + (y - (1 : ℂ) • P y) := by module
      _ = P y + (y - P y) := by rw [hcoeff, one_smul]
      _ = y := add_sub_cancel _ _
  apply_smul_sub x := by
    have hP2 : P (P (x : E)) = P (x : E) := by
      simpa only [mul_apply_eq_comp, comp_apply] using DFunLike.congr_fun hP.eq (x : E)
    change (z - μ)⁻¹ • P (z • (x : E) - μ • P (x : E)) +
      z⁻¹ • ((z • (x : E) - μ • P (x : E)) - P (z • (x : E) - μ • P (x : E))) = (x : E)
    rw [P.map_sub, P.map_smul, P.map_smul, hP2, ← sub_smul, smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.mpr hzμ), one_smul]
    have hrem : (z • (x : E) - μ • P (x : E)) - (z - μ) • P (x : E) =
        z • ((x : E) - P (x : E)) := by module
    rw [hrem, smul_smul, inv_mul_cancel₀ hz0, one_smul, add_sub_cancel]

private lemma circleCycle_one_half_trace_ne {μ : ℂ} (hμ_dist : dist μ 1 < 1 / 2) {s : ℂ}
    (hs : s ∈ Cycle.trace (circleCycle 1 (1 / 2))) : s ≠ μ ∧ s ≠ 0 := by
  rw [Cycle.trace_circleCycle, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    Metric.mem_sphere] at hs
  refine ⟨fun h ↦ by linarith [h ▸ hs], fun h ↦ ?_⟩
  subst h; rw [dist_zero_left, norm_one] at hs; linarith

private lemma isSpectralCycle_smul_idem_circleCycle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {P : E →L[ℂ] E} (hP : IsIdempotentElem P)
    {v : E} (hv0 : v ≠ 0) (hPv : P v = v) {μ : ℂ} (hμ_dist : dist μ 1 < 1 / 2) :
    ((μ • P).toLinearMap.toPMap ⊤).IsSpectralCycle {μ} (circleCycle 1 (1 / 2)) := by
  have htr : ∀ s ∈ Cycle.trace (circleCycle 1 (1 / 2)), s ≠ μ ∧ s ≠ 0 :=
    fun s hs ↦ circleCycle_one_half_trace_ne hμ_dist hs
  have hspec : (((μ • P).toLinearMap.toPMap ⊤)).spectrum ⊆ {0, μ} := by
    intro z hz; rw [LinearPMap.mem_spectrum_iff] at hz; by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact hz (isResolventAt_smul_idem hP hne.2 hne.1).mem_resolventSet
  have hmem : μ ∈ (((μ • P).toLinearMap.toPMap ⊤)).spectrum := by
    rw [LinearPMap.mem_spectrum_iff]; intro hres
    have h0 : (⟨v, Submodule.mem_top⟩ : (((μ • P).toLinearMap.toPMap ⊤)).domain) = 0 :=
      LinearPMap.eq_zero_of_apply_eq_smul hres _ (by change μ • P v = μ • v; rw [hPv])
    exact hv0 (congrArg Subtype.val h0)
  have hsdiff : (((μ • P).toLinearMap.toPMap ⊤)).spectrum \ {μ} ⊆ ({0} : Set ℂ) := by
    intro z hz
    rcases hz with ⟨hz_sp, hz_ne⟩
    exact (hspec hz_sp).resolve_right hz_ne
  exact
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun s hs ↦
        (isResolventAt_smul_idem hP (htr s hs).1 (htr s hs).2).mem_resolventSet
      subset_spectrum := Set.singleton_subset_iff.mpr hmem
      isCompact := isCompact_singleton
      isClosed_sdiff := ((Set.finite_singleton (0 : ℂ)).subset hsdiff).isClosed
      windingNumber_eq_one := fun _ h ↦ h ▸
        Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hμ_dist)
      windingNumber_eq_zero := fun z hz ↦ (hspec hz.1).elim (fun h0 ↦ by
        rw [h0]
        exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (R := 1 / 2) (by norm_num)
          (by rw [dist_comm, dist_zero_right, norm_one]; norm_num)) (fun h1 ↦ absurd h1 hz.2) }

private lemma rieszProjection_smul_idem_circleCycle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    {P : E →L[ℂ] E} (hP : IsIdempotentElem P) {μ : ℂ} (hμ_dist : dist μ 1 < 1 / 2) :
    ((μ • P).toLinearMap.toPMap ⊤).rieszProjection (circleCycle 1 (1 / 2)) = P := by
  let C := circleCycle 1 (1 / 2)
  have htr : ∀ s ∈ Cycle.trace C, s ≠ μ ∧ s ≠ 0 :=
    fun s hs ↦ circleCycle_one_half_trace_ne hμ_dist hs
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]
  have hcongr : Cycle.integral (fun s ↦ (1 : ℂ) • ((μ • P).toLinearMap.toPMap ⊤).resolvent s) C =
      Cycle.integral (fun s ↦ (s - μ)⁻¹ • P + s⁻¹ • (1 - P)) C :=
    Cycle.integral_congr fun s hs ↦ by
      rw [one_smul, LinearPMap.resolvent_eq_of_isResolventAt
        (isResolventAt_smul_idem hP (htr s hs).1 (htr s hs).2)]
  have hc1 : ContinuousOn (fun s ↦ (s - μ)⁻¹ • P) (Cycle.trace C) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦
      sub_ne_zero.mpr (htr s hs).1).smul continuousOn_const
  have hc2 : ContinuousOn (fun s ↦ s⁻¹ • (1 - P)) (Cycle.trace C) :=
    (continuousOn_inv₀.mono fun s hs h0 ↦ (htr s hs).2 h0).smul continuousOn_const
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hIμ : Cycle.integral (fun s ↦ (s - μ)⁻¹) C = 2 * (Real.pi : ℂ) * Complex.I := by
    have h := Cycle.windingNumber_eq_integral_of_not_mem_trace C (fun h ↦ (htr μ h).1 rfl)
    rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hμ_dist)] at h
    have h1 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral (fun s ↦ (s - μ)⁻¹) C = 1 := by
      simpa using h.symm
    exact ((inv_mul_eq_one₀ h2pi_ne).mp h1).symm
  have hI0 : Cycle.integral (fun s ↦ s⁻¹) C = 0 := by
    have h := Cycle.windingNumber_eq_integral_of_not_mem_trace C (fun h ↦ (htr 0 h).2 rfl)
    rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (R := 1 / 2) (by norm_num)
      (by rw [dist_comm, dist_zero_right, norm_one]; norm_num)] at h
    exact (mul_eq_zero.mp (by simpa using h.symm)).resolve_left (inv_ne_zero h2pi_ne)
  rw [hcongr, Cycle.integral_add hc1 hc2, Cycle.integral_smul_const, Cycle.integral_smul_const,
    hIμ, hI0, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ h2pi_ne, one_smul]

private lemma norm_fin2_unit_fst (a : ℂ) (ha : ‖a‖ ≤ 1) : ‖(![1, a] : Fin 2 → ℂ)‖ = 1 :=
  le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp [ha])
    (by simpa using norm_le_pi_norm (![1, a] : Fin 2 → ℂ) 0)

private lemma range_fin2_proj_eq_span {P : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)} {a : ℂ}
    (hP : ∀ z, P z = ![z 0, a * z 0]) :
    LinearMap.range P.toLinearMap = Submodule.span ℂ ({![1, a]} : Set (Fin 2 → ℂ)) := by
  ext z; simp only [LinearMap.mem_range, coe_coe, Submodule.mem_span_singleton]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, by rw [← hw, hP]; ext i; fin_cases i <;> simp; ring⟩,
    fun ⟨c, hc⟩ ↦ ⟨![c, 0], by rw [← hc, hP]; ext i; fin_cases i <;> simp; ring⟩⟩

private lemma opNorm_fin2_fst_col {B : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)} {a b : ℂ}
    (hB : ∀ z : Fin 2 → ℂ, B z = ![a * z 0, b * z 0]) :
    ‖B‖ = max ‖a‖ ‖b‖ ∧
      ‖B.comp (Submodule.span ℂ ({![1, 0]} : Set (Fin 2 → ℂ))).subtypeL‖ = max ‖a‖ ‖b‖ := by
  let S₀ : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {![1, 0]}
  have h10 : ‖(![1, 0] : Fin 2 → ℂ)‖ = 1 := norm_fin2_unit_fst 0 (by simp)
  have hB10 : B ![1, 0] = ![a, b] := by
    ext i; fin_cases i <;> simp [hB]
  have h0 : ‖a‖ ≤ ‖B ![1, 0]‖ := by
    simpa [hB10] using norm_le_pi_norm (B ![1, 0]) 0
  have h1 : ‖b‖ ≤ ‖B ![1, 0]‖ := by
    simpa [hB10] using norm_le_pi_norm (B ![1, 0]) 1
  have hlow : max ‖a‖ ‖b‖ ≤ ‖B ![1, 0]‖ := max_le h0 h1
  have hB_eq : ‖B‖ = max ‖a‖ ‖b‖ := by
    refine le_antisymm (B.opNorm_le_bound (by positivity) fun z ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_)
      (hlow.trans ((B.le_opNorm ![1, 0]).trans_eq (by rw [h10, mul_one])))
    fin_cases i
    · change ‖B z 0‖ ≤ max ‖a‖ ‖b‖ * ‖z‖
      simp only [hB, Matrix.cons_val_zero, norm_mul]
      exact mul_le_mul (le_max_left _ _) (norm_le_pi_norm z 0) (norm_nonneg _) (by positivity)
    · change ‖B z 1‖ ≤ max ‖a‖ ‖b‖ * ‖z‖
      simp only [hB, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul]
      exact mul_le_mul (le_max_right _ _) (norm_le_pi_norm z 0) (norm_nonneg _) (by positivity)
  let x₀ : S₀ := ⟨![1, 0], Submodule.subset_span (mem_singleton _)⟩
  have hS₀_eq : ‖B.comp S₀.subtypeL‖ = max ‖a‖ ‖b‖ :=
    le_antisymm (((opNorm_comp_le B S₀.subtypeL).trans
      (mul_le_of_le_one_right (norm_nonneg B) (Submodule.norm_subtypeL_le S₀))).trans_eq hB_eq)
      (hlow.trans (((B.comp S₀.subtypeL).le_opNorm x₀).trans_eq (by
        change _ * ‖(![1, 0] : Fin 2 → ℂ)‖ = _; rw [h10, mul_one])))
  exact ⟨hB_eq, hS₀_eq⟩

private lemma banachGap_span_fin2_unit_snd {e : ℂ} (he : ‖e‖ ≤ 1) :
    PaperLib.Submodule.banachGap (Submodule.span ℂ ({![1, 0]} : Set (Fin 2 → ℂ)))
      (Submodule.span ℂ {![1, e]}) = ‖e‖ := by
  have h10 : ‖(![1, 0] : Fin 2 → ℂ)‖ = 1 := norm_fin2_unit_fst 0 (by simp)
  have h1e : ‖(![1, e] : Fin 2 → ℂ)‖ = 1 := norm_fin2_unit_fst e he
  have hdiff : ‖(![1, 0] : Fin 2 → ℂ) - ![1, e]‖ ≤ ‖e‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg e)).mpr fun i ↦ by fin_cases i <;> simp
  have hd_le : ∀ (u v : Fin 2 → ℂ), ‖u‖ = 1 → ‖u - v‖ ≤ ‖e‖ →
      PaperLib.Submodule.banachDirectedGap (Submodule.span ℂ ({u} : Set (Fin 2 → ℂ)))
        (Submodule.span ℂ {v}) ≤ ‖e‖ := fun u v hu huv ↦
    (PaperLib.Submodule.banachDirectedGap_le_iff (c := ‖e‖) (norm_nonneg e)).mpr
      fun y hy hynorm ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        have hc : ‖c‖ = 1 := by rwa [norm_smul, hu, mul_one] at hynorm
        exact (Metric.infDist_le_dist_of_mem (Submodule.smul_mem _ c
          (Submodule.subset_span (mem_singleton _)))).trans
          (by rw [dist_eq_norm, ← smul_sub, norm_smul, hc, one_mul]; exact huv)
  rw [PaperLib.Submodule.banachGap_def]
  have hd2 : PaperLib.Submodule.banachDirectedGap (Submodule.span ℂ ({![1, e]} : Set (Fin 2 → ℂ)))
      (Submodule.span ℂ {![1, 0]}) = ‖e‖ := by
    refine le_antisymm (hd_le ![1, e] ![1, 0] h1e (by rwa [norm_sub_rev]))
      (le_trans ((Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun z hz ↦ ?_)
        (PaperLib.Submodule.le_banachDirectedGap_of_mem
          (Submodule.subset_span (mem_singleton (![1, e] : Fin 2 → ℂ))) h1e))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz; rw [dist_eq_norm]
    exact (by simp : ‖e‖ ≤ ‖((![1, e] : Fin 2 → ℂ) - c • (![1, 0] : Fin 2 → ℂ)) 1‖).trans
      (norm_le_pi_norm _ 1)
  rw [hd2]; exact max_eq_right (hd_le ![1, 0] ![1, e] h10 hdiff)

/-- **Four-order superconvergence hierarchy witness on `(Fin 2 → ℂ, ‖·‖_∞)`:** for
`T(z₀, z₁) = (z₀, 0)`, isolating circle `C = circleCycle 1 (1/2)` around `1`, and oblique
collocation projections `Q n(z₀, z₁) = ((1 - ε_n^2) z₀ + ε_n z₁)(1, ε_n)` (`ε_n = (n + 2)⁻¹`),
`Q n` is uniformly bounded idempotent with `‖(1 - Q n) * T‖ = ε_n(1 - ε_n^2) → 0`, classical
collocation achieves subspace gap `ε_n`, eigenvalue-mean error `ε_n^2`, and Sloan iterated gap `0`,
while Kulkarni's modified projection `T_M n` achieves restricted errors `ε_n^3(1 - ε_n^2)` and
`ε_n^4`. -/
private theorem osbornKulkarni_fin2_witness :
    let T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      _root_.ContinuousLinearMap.pi
        ![_root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0, 0]
    let C : Cycle := circleCycle 1 (1 / 2)
    let M₀ : Submodule ℂ (Fin 2 → ℂ) :=
      LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
    let Q : ℕ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := fun n ↦
      let e : ℂ := ((n : ℂ) + 2)⁻¹
      _root_.ContinuousLinearMap.pi
        ![(1 - e ^ 2) • _root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
            e • _root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1,
          (e * (1 - e ^ 2)) •
              _root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
            (e ^ 2) • _root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1]
    let A_C : ℕ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := fun n ↦ Q n * T
    let T_M : ℕ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := fun n ↦ Q n * T + T * Q n - Q n * T * Q n
    IsCompactOperator T ∧ (1 : ℂ) ∈ spectrum ℂ T \ {0} ∧
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle {1} C ∧
    (0 : ℂ) ∉ Cycle.trace C ∧ Cycle.windingNumber 0 C = 0 ∧
    M₀ = Submodule.span ℂ ({![1, 0]} : Set (Fin 2 → ℂ)) ∧
    Tendsto (fun n ↦ (1 - Q n) * T) atTop (𝓝 0) ∧
    ∀ n : ℕ,
      let ε : ℝ := ((n : ℝ) + 2)⁻¹
      let e : ℂ := ((n : ℂ) + 2)⁻¹
      IsIdempotentElem (Q n) ∧ ‖Q n‖ ≤ 2 ∧
      ‖(1 - Q n) * T‖ = ε * (1 - ε ^ 2) ∧
      LinearMap.range (((A_C n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap =
        Submodule.span ℂ ({![1, e]} : Set (Fin 2 → ℂ)) ∧
      (LinearMap.range (((A_C n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).map
        T.toLinearMap = M₀ ∧
      rieszEigenvalueMean (A_C n) C = 1 - e ^ 2 ∧
      PaperLib.Submodule.banachGap M₀
        (LinearMap.range (((A_C n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) = ε ∧
      ‖(1 : ℂ) - rieszEigenvalueMean (A_C n) C‖ = ε ^ 2 ∧
      ‖(T * (T - A_C n) * T).comp M₀.subtypeL‖ = ε ^ 2 ∧
      PaperLib.Submodule.banachGap M₀
        ((LinearMap.range (((A_C n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).map
          T.toLinearMap) = 0 ∧
      ‖((T - T_M n) * T).comp M₀.subtypeL‖ = ε ^ 3 * (1 - ε ^ 2) ∧
      ‖(T * (T - T_M n) * T).comp M₀.subtypeL‖ = ε ^ 4 := by
  intro T C M₀ Q A_C T_M
  have hQ_eq : ∀ n, Q n = collocProjFin2 n := fun _ ↦ rfl
  have hT_op : ∀ v : Fin 2 → ℂ, T v = ![v 0, 0] := fun v ↦ by ext i; fin_cases i <;> simp [T]
  have hT_idem : IsIdempotentElem T := by change T * T = T; ext z i; fin_cases i <;> simp [T]
  have h1_dist : dist (1 : ℂ) 1 < 1 / 2 := by simp
  have hC_sc : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {1} C := by
    have h := isSpectralCycle_smul_idem_circleCycle hT_idem
      (v := ![1, 0]) (fun h ↦ by simpa using congrFun h 0) (by rw [hT_op]; simp) h1_dist
    simpa only [one_smul] using h
  have hM₀_eq : M₀ = Submodule.span ℂ ({![1, 0]} : Set (Fin 2 → ℂ)) := by
    have hP₀ : (T.toLinearMap.toPMap ⊤).rieszProjection C = T := by
      have h := rieszProjection_smul_idem_circleCycle hT_idem h1_dist
      simpa only [one_smul] using h
    simp only [M₀, hP₀]; exact range_fin2_proj_eq_span fun z ↦ by rw [hT_op]; simp
  have hQ_norms : ∀ n, ‖(1 - Q n) * T‖ = collocEpsR n * (1 - collocEpsR n ^ 2) := fun n ↦ by
    have hQ_op := collocProjFin2_apply n
    have hdiff_act : ∀ z : Fin 2 → ℂ,
        ((1 - Q n) * T) z = ![collocEpsC n ^ 2 * z 0,
          -(collocEpsC n * (1 - collocEpsC n ^ 2)) * z 0] := fun z ↦ by
      simp only [sub_apply, mul_apply_eq_comp, hT_op, hQ_eq, hQ_op]
      ext i; fin_cases i <;> simp <;> ring
    set ε := collocEpsR n; set e := collocEpsC n
    have hε0 : 0 < ε := collocEpsR_pos n; have hεh : ε ≤ 1 / 2 := collocEpsR_le_half n
    have he : ‖e‖ = ε := norm_collocEpsC n
    have h1s : ‖1 - e ^ 2‖ = 1 - ε ^ 2 := norm_one_sub_collocEpsC_sq n
    clear_value ε e
    rw [(opNorm_fin2_fst_col hdiff_act).1,
      norm_pow, he, norm_neg, norm_mul, he, h1s]
    exact max_eq_right (by nlinarith)
  have hQ_lim : Tendsto (fun n ↦ (1 - Q n) * T) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heps : Tendsto collocEpsR atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (by simpa using heps.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (heps.pow 2)) :
      Tendsto (fun n ↦ collocEpsR n * (1 - collocEpsR n ^ 2)) atTop (𝓝 0)).congr
      fun n ↦ (hQ_norms n).symm
  have hT_comp : IsCompactOperator T :=
    (isCompactOperator_iff_image_closedBall_subset_compact
      (T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) one_pos).mpr
      ⟨T '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image T.continuous, Subset.rfl⟩
  refine ⟨hT_comp, ⟨(spectrum_toPMap_top T).symm ▸ hC_sc.subset_spectrum rfl, one_ne_zero⟩, hC_sc,
    by rw [Cycle.trace_circleCycle, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Metric.mem_sphere, dist_zero_left, norm_one]; norm_num,
    Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (R := 1 / 2) (by norm_num)
      (by rw [dist_comm, dist_zero_right, norm_one]; norm_num),
    hM₀_eq, hQ_lim, fun n ↦ ?_⟩
  intro ε e
  let P_n := spectralProjFin2 n
  have hQ_op : ∀ z : Fin 2 → ℂ,
      Q n z = ![(1 - e ^ 2) * z 0 + e * z 1, e * ((1 - e ^ 2) * z 0 + e * z 1)] :=
    collocProjFin2_apply n
  have hPn_op : ∀ z : Fin 2 → ℂ, P_n z = ![z 0, e * z 0] := spectralProjFin2_apply n
  have hε0 : 0 < ε := collocEpsR_pos n
  have hεh : ε ≤ 1 / 2 := collocEpsR_le_half n
  have he : ‖e‖ = ε := norm_collocEpsC n
  have h1s : ‖1 - e ^ 2‖ = 1 - ε ^ 2 := norm_one_sub_collocEpsC_sq n
  have hQn_norm : ‖(1 - Q n) * T‖ = ε * (1 - ε ^ 2) := hQ_norms n
  clear_value ε e
  have h1ε : 0 < 1 - ε ^ 2 := by nlinarith
  have hAC_eq : A_C n = (1 - e ^ 2) • P_n := by
    ext z i; change Q n (T z) i = (1 - e ^ 2) * P_n z i
    fin_cases i
    · simp [hT_op, hQ_op, hPn_op]
    · simp [hT_op, hQ_op, hPn_op]; ring
  have hPn_idem : IsIdempotentElem P_n := by
    change P_n * P_n = P_n; ext z i; fin_cases i <;> simp [hPn_op]
  have hdist_mu : dist (1 - e ^ 2) 1 < 1 / 2 := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_pow, he]; nlinarith
  have hMn_eq : LinearMap.range (((A_C n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap =
      Submodule.span ℂ ({![1, e]} : Set (Fin 2 → ℂ)) := by
    rw [hAC_eq, rieszProjection_smul_idem_circleCycle hPn_idem hdist_mu]
    exact range_fin2_proj_eq_span hPn_op
  have hTMn_eq :
      (LinearMap.range (((A_C n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).map
        T.toLinearMap = M₀ := by
    rw [hMn_eq, hM₀_eq, Submodule.map_span, Set.image_singleton]
    congr 2; ext i; fin_cases i <;> simp [hT_op]
  have hCn_sc : ((A_C n).toLinearMap.toPMap ⊤).IsSpectralCycle {1 - e ^ 2} C := by
    rw [hAC_eq]; exact isSpectralCycle_smul_idem_circleCycle hPn_idem
      (v := ![1, e]) (fun h ↦ by simpa using congrFun h 0)
      (by
        ext i; fin_cases i
        · simp [hPn_op]
        · simp [hPn_op]) hdist_mu
  have hmean_AC : rieszEigenvalueMean (A_C n) C = 1 - e ^ 2 :=
    rieszEigenvalueMean_eq_of_spectrum_eq_singleton hCn_sc
      (by rw [hMn_eq, finrank_span_singleton
        (fun h ↦ by have h0 := congrFun h 0; simp at h0)]; exact zero_lt_one)
  have hTM_act : ∀ z : Fin 2 → ℂ,
      ((T - T_M n) * T) z = ![e ^ 4 * z 0, -(e ^ 3 * (1 - e ^ 2)) * z 0] := fun z ↦ by
    simp only [T_M, sub_apply, add_apply, mul_apply_eq_comp, hT_op, hQ_op]
    ext i; fin_cases i <;> simp <;> ring
  refine ⟨(by change Q n * Q n = Q n; ext z i; change Q n (Q n z) i = Q n z i
              fin_cases i
              · simp [hQ_op]; ring
              · simp only [hQ_op, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
                  Matrix.cons_val_zero]; ring),
    (Q n).opNorm_le_bound (by positivity) fun z ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        have hlin : ‖(1 - e ^ 2) * z 0 + e * z 1‖ ≤ ((1 - ε ^ 2) + ε) * ‖z‖ :=
          ((norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)).trans
            (by rw [h1s, he]; exact (add_le_add
              (mul_le_mul_of_nonneg_left (norm_le_pi_norm z 0) h1ε.le)
              (mul_le_mul_of_nonneg_left (norm_le_pi_norm z 1) hε0.le)).trans_eq (by ring))
        fin_cases i
        · change ‖Q n z 0‖ ≤ _; rw [hQ_op]
          exact hlin.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg z))
        · change ‖Q n z 1‖ ≤ _; rw [hQ_op]; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [norm_mul, he]; exact (mul_le_mul_of_nonneg_left hlin hε0.le).trans
            ((mul_assoc _ _ _).symm.trans_le
              (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg z))),
    hQn_norm, hMn_eq, hTMn_eq, hmean_AC,
    by rw [hM₀_eq, hMn_eq, banachGap_span_fin2_unit_snd (by linarith), he],
    by rw [hmean_AC, sub_sub_cancel, norm_pow, he],
    (by rw [hM₀_eq, (opNorm_fin2_fst_col (a := e ^ 2) (b := 0) fun z ↦ by
          simp only [A_C, sub_apply, mul_apply_eq_comp, hT_op, hQ_op]
          ext i
          fin_cases i
          · simp; ring
          · simp).2]
        simp only [norm_pow, he, norm_zero, sup_of_le_left (sq_nonneg ε)]),
    by rw [hTMn_eq, PaperLib.Submodule.banachGap_self],
    (by rw [hM₀_eq, (opNorm_fin2_fst_col hTM_act).2, norm_pow, he, norm_neg, norm_mul, norm_pow,
          he, h1s]
        have hε3 : 0 ≤ ε ^ 3 := pow_nonneg hε0.le 3
        exact max_eq_right (by nlinarith)),
    (by rw [hM₀_eq, (opNorm_fin2_fst_col (a := e ^ 4) (b := 0) fun z ↦ by
          rw [mul_assoc T (T - T_M n) T]
          simp only [mul_apply_eq_comp, hTM_act, hT_op]; ext i
          fin_cases i
          · simp
          · simp).2]
        simp only [norm_pow, he, norm_zero, sup_of_le_left (pow_nonneg hε0.le 4)])⟩

end Fin2SuperconvergenceWitness

end PaperLib.ContinuousLinearMap

end
