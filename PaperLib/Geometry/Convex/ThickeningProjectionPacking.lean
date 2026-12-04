module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Two-Dimensional Greedy Packings and Metric Thickening Projections

This module develops packing and counting estimates for two-dimensional Euclidean sets and
contractive linear projections of three-dimensional metric thickenings.

## Main declarations

- `Convex.exists_greedy_packing_fin2`: finite `r`-separated greedy packing of a bounded set in
  `ℝ²` covering its Lebesgue measure by closed `r`-balls.
- `Convex.exists_thickening_unitBall_packing`: extraction of unit balls inside a closed metric
  thickening in `ℝ³` with `3`-separated projections under a `1`-Lipschitz linear map `ℝ³ →L[ℝ] ℝ²`.
- `Convex.card_filter_dist_le_of_separated_fin2`: quadratic disk-count bound for a `3`-separated
  projected point set in `ℝ²`.
- `Convex.sum_inv_sub_two_pow_three_le_of_separated_fin2`: inverse-cubic annular sum bound for a
  `3`-separated projected point set in `ℝ²`.
- `Convex.exists_thickeningProjectionPacking_witness`: concrete non-vacuity witnesses under
  standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace Convex

/-! ### 1. Two-Dimensional Greedy Packing, Thickening Ball Extraction, and Annular Sums -/

section GreedyAndThickening

private lemma volume_ball_fin2 (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma volume_closedBall_fin2 (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma card_mul_sq_le_of_disjoint_balls_fin2 {α : Type*} (Q : Finset α)
    (f : α → EuclideanSpace ℝ (Fin 2)) {ρ C : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hsep : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → 2 * ρ ≤ dist (f u) (f v))
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hvolT : volume T = ENNReal.ofReal (Real.pi * C))
    (hsub : ∀ u ∈ Q, Metric.ball (f u) ρ ⊆ T) : (Q.card : ℝ) * ρ ^ 2 ≤ C := by
  have hdisj : Set.PairwiseDisjoint (Q : Set α) (fun u ↦ Metric.ball (f u) ρ) :=
    fun u hu v hv hne ↦ Set.disjoint_left.mpr fun z hzu hzv ↦ by
      rw [Metric.mem_ball] at hzu hzv
      linarith [hsep u hu v hv hne, dist_triangle_left (f u) (f v) z]
  have hvol : ∑ u ∈ Q, volume (Metric.ball (f u) ρ) ≤ volume T := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
    exact measure_mono (Set.iUnion₂_subset hsub)
  simp_rw [volume_ball_fin2 _ hρ, Finset.sum_const, nsmul_eq_mul, hvolT] at hvol
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg Real.pi_pos.le hC)] at hvol
  exact le_of_mul_le_mul_left (by nlinarith) Real.pi_pos

/-- Two-dimensional greedy packing: every bounded subset `W ⊆ ℝ²` contains a finite `r`-separated
subset `P ⊆ W` (`r > 0`) satisfying `volume.real W ≤ P.card * (π r²)`. -/
theorem exists_greedy_packing_fin2 {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : Bornology.IsBounded W) {r : ℝ} (hr : 0 < r) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ W ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → r ≤ dist u v) ∧
      volume.real W ≤ (P.card : ℝ) * (Real.pi * r ^ 2) := by
  classical
  obtain ⟨R₀, hR₀⟩ := hW.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hWR : W ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let IsPack : Finset (EuclideanSpace ℝ (Fin 2)) → Prop := fun Q ↦
    (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ W ∧ ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → r ≤ dist u v
  have hcard_le : ∀ Q, IsPack Q → Q.card ≤ Nat.ceil (((2 * R + r) / r) ^ 2) := by
    intro Q ⟨hQW, hQsep⟩
    have h1 := card_mul_sq_le_of_disjoint_balls_fin2 Q (fun x ↦ x)
      (by positivity : (0 : ℝ) ≤ r / 2)
      (sq_nonneg (R + r / 2)) (fun u hu v hv hne ↦ by linarith [hQsep u hu v hv hne])
      (volume_closedBall_fin2 (0 : EuclideanSpace ℝ (Fin 2)) (by positivity))
      fun u hu z hz ↦ by
        have huR : dist u 0 ≤ R := hWR (hQW hu)
        rw [Metric.mem_ball] at hz; rw [Metric.mem_closedBall]
        exact (dist_triangle z u 0).trans (by linarith)
    have hreal : (Q.card : ℝ) ≤ ((2 * R + r) / r) ^ 2 := by
      have heq : ((2 * R + r) / r) ^ 2 * (r / 2) ^ 2 = (R + r / 2) ^ 2 := by
        field_simp [hr.ne']
      nlinarith [show 0 < (r / 2) ^ 2 by positivity]
    exact Nat.cast_le.mp (hreal.trans (Nat.le_ceil _))
  let S : Set ℕ := {n | ∃ Q, IsPack Q ∧ Q.card = n}
  have hS_ne : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨Nat.ceil (((2 * R + r) / r) ^ 2),
    fun _ ⟨Q, hQ, hEq⟩ ↦ hEq ▸ hcard_le Q hQ⟩
  obtain ⟨P, ⟨hPW, hPsep⟩, hPcard⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hcov : W ⊆ ⋃ u ∈ (P : Set (EuclideanSpace ℝ (Fin 2))), Metric.closedBall u r := by
    intro w hw; by_contra hnot
    simp only [Set.mem_iUnion, Metric.mem_closedBall, not_exists] at hnot
    have hwP : w ∉ P := fun h ↦ hnot w h (by simp [hr.le])
    have hP' : IsPack (insert w P) := by
      refine ⟨by rw [Finset.coe_insert]; exact Set.insert_subset hw hPW, fun u hu v hv hne ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact absurd rfl hne
      · exact le_of_lt (not_le.mp (hnot v hv'))
      · rw [dist_comm]; exact le_of_lt (not_le.mp (hnot u hu'))
      · exact hPsep u hu' v hv' hne
    have hle : (insert w P).card ≤ sSup S := le_csSup hS_bdd ⟨insert w P, hP', rfl⟩
    rw [Finset.card_insert_of_notMem hwP, hPcard] at hle; omega
  refine ⟨P, hPW, hPsep, ?_⟩
  have hfin : ∑ u ∈ P, volume (Metric.closedBall u r) ≠ ⊤ := by
    simp only [volume_closedBall_fin2 _ hr.le, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  calc volume.real W ≤ (∑ u ∈ P, volume (Metric.closedBall u r)).toReal :=
        ENNReal.toReal_mono hfin ((measure_mono hcov).trans (measure_biUnion_finset_le P _))
    _ = ∑ u ∈ P, (volume (Metric.closedBall u r)).toReal :=
        ENNReal.toReal_sum fun _ _ ↦ by
          rw [volume_closedBall_fin2 _ hr.le]; exact ENNReal.ofReal_ne_top
    _ = (P.card : ℝ) * (Real.pi * r ^ 2) := by
        simp [volume_closedBall_fin2 _ hr.le,
          ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (sq_nonneg r))]

/-- Unit-ball extraction from a closed metric thickening: given a `1`-Lipschitz linear projection
`π : ℝ³ →L[ℝ] ℝ²`, compact `S' ⊆ ℝ³`, and `d ≥ 1`, extracts a finite set `Sstar ⊆ ℝ³` whose closed
unit balls lie inside `Metric.cthickening d S'`, whose `π`-images (and hence points) are pairwise
`3`-separated, and whose cardinality is at least `volume.real (π '' cthickening d S') / (25 π)`.
-/
theorem exists_thickening_unitBall_packing
    (π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hπ : ‖π‖ ≤ 1)
    {S' : Set (EuclideanSpace ℝ (Fin 3))} (hS' : IsCompact S') {d : ℝ} (hd : 1 ≤ d) :
    ∃ Sstar : Finset (EuclideanSpace ℝ (Fin 3)),
      (∀ x ∈ Sstar, Metric.closedBall x 1 ⊆ Metric.cthickening d S') ∧
      (∀ x ∈ Sstar, ∀ y ∈ Sstar, x ≠ y → 3 ≤ dist (π x) (π y)) ∧
      (∀ x ∈ Sstar, ∀ y ∈ Sstar, x ≠ y → 3 ≤ dist x y) ∧
      volume.real (π '' Metric.cthickening d S') / (25 * Real.pi) ≤ (Sstar.card : ℝ) := by
  classical
  rcases S'.eq_empty_or_nonempty with rfl | hS'_ne
  · exact ⟨∅, by simp, by simp, by simp, by simp [Metric.cthickening_empty]⟩
  have hlip : ∀ a b : EuclideanSpace ℝ (Fin 3), dist (π a) (π b) ≤ dist a b := fun a b ↦ by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (π.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hπ)
  have hS_bdd : Bornology.IsBounded (Metric.cthickening d S') := by
    obtain ⟨R, hR⟩ := hS'.isBounded.subset_closedBall 0
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R + d + 1, fun x hx ↦ ?_⟩
    obtain ⟨s', hs', hdist⟩ := hS'.exists_infDist_eq_dist hS'_ne x
    rw [Metric.mem_cthickening_iff] at hx
    have hinf : Metric.infDist x S' ≤ d :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal (by linarith))
    have hs'R : dist s' 0 ≤ R := hR hs'
    rw [Metric.mem_closedBall]; linarith [dist_triangle x s' 0]
  obtain ⟨P, hPW, hPsep, hPvol⟩ :=
    exists_greedy_packing_fin2 (π.lipschitzWith.isBounded_image hS_bdd) (by norm_num : (0 : ℝ) < 5)
  have hex : ∀ w ∈ P, ∃ x : EuclideanSpace ℝ (Fin 3),
      Metric.closedBall x 1 ⊆ Metric.cthickening d S' ∧ dist (π x) w ≤ 1 := by
    intro w hw; rcases hPW hw with ⟨w', hw', rfl⟩
    obtain ⟨s', hs', hinf_eq⟩ := hS'.exists_infDist_eq_dist hS'_ne w'
    rw [Metric.mem_cthickening_iff] at hw'
    have hws' : dist w' s' ≤ d := hinf_eq ▸
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw').trans_eq
        (ENNReal.toReal_ofReal (by linarith))
    by_cases hle1 : dist w' s' ≤ 1
    · refine ⟨s', fun z hz ↦ ?_, (hlip s' w').trans (by rwa [dist_comm])⟩
      rw [Metric.mem_cthickening_iff]
      exact (Metric.infEDist_le_edist_of_mem hs').trans <| by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (by rw [Metric.mem_closedBall] at hz; linarith)
    · push Not at hle1
      let x : EuclideanSpace ℝ (Fin 3) := w' + (dist w' s')⁻¹ • (s' - w')
      have hxw' : dist x w' = 1 := by
        rw [dist_eq_norm, show x - w' = (dist w' s')⁻¹ • (s' - w') by simp [x], norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), ← dist_eq_norm, dist_comm,
          inv_mul_cancel₀ (by rw [dist_comm]; linarith)]
      have hxs' : dist x s' = dist w' s' - 1 := by
        have heq : x - s' = (1 - (dist w' s')⁻¹) • (w' - s') := by
          dsimp [x]
          rw [sub_smul, one_smul, show s' - w' = -(w' - s') by abel, smul_neg]
          abel
        have hpos : 0 < 1 - (dist w' s')⁻¹ := by
          rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr hle1
        rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, ← dist_eq_norm,
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      refine ⟨x, fun z hz ↦ ?_, (hlip x w').trans_eq hxw'⟩
      rw [Metric.mem_cthickening_iff]
      exact (Metric.infEDist_le_edist_of_mem hs').trans <| by
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by
          rw [Metric.mem_closedBall] at hz; linarith [dist_triangle z x s'])
  choose f hf_ball hf_dist using hex
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun w ↦
    if hw : w ∈ P then f w hw else 0
  have hg_mem : ∀ w (hw : w ∈ P), g w = f w hw := fun w hw ↦ by
    dsimp [g]; split_ifs; rfl
  have hsep_g : ∀ w₁ ∈ P, ∀ w₂ ∈ P, w₁ ≠ w₂ → 3 ≤ dist (π (g w₁)) (π (g w₂)) := by
    intro w₁ h₁ w₂ h₂ hne
    rw [hg_mem w₁ h₁, hg_mem w₂ h₂]
    have htri := dist_triangle4 w₁ (π (f w₁ h₁)) (π (f w₂ h₂)) w₂
    rw [dist_comm w₁ (π (f w₁ h₁))] at htri
    linarith [hPsep w₁ h₁ w₂ h₂ hne, hf_dist w₁ h₁, hf_dist w₂ h₂]
  have hinj : Set.InjOn g (P : Set (EuclideanSpace ℝ (Fin 2))) := fun w₁ h₁ w₂ h₂ hEq ↦ by
    by_contra hne; have h3 := hsep_g w₁ h₁ w₂ h₂ hne; rw [hEq, dist_self] at h3; linarith
  refine ⟨P.image g, fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_, fun x hx y hy hne ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    rw [hg_mem w hw]; exact hf_ball w hw
  · rcases Finset.mem_image.mp hx with ⟨w₁, h₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨w₂, h₂, rfl⟩
    exact hsep_g w₁ h₁ w₂ h₂ (fun h ↦ hne (congrArg g h))
  · rcases Finset.mem_image.mp hx with ⟨w₁, h₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨w₂, h₂, rfl⟩
    exact (hsep_g w₁ h₁ w₂ h₂ (fun h ↦ hne (congrArg g h))).trans (hlip _ _)
  · rw [Finset.card_image_of_injOn hinj, div_le_iff₀ (by positivity)]; linarith

/-- Disk count for a `3`-separated projected point set in `ℝ²`: at most `(r + 1)²` points lie
within projected distance `r ≥ 0` of any center. -/
theorem card_filter_dist_le_of_separated_fin2
    (π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 3)))
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 3 ≤ dist (π x) (π y))
    (z : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    ((F.filter (fun x ↦ dist (π x) (π z) ≤ r)).card : ℝ) ≤ (r + 1) ^ 2 := by
  have h1 := card_mul_sq_le_of_disjoint_balls_fin2 (F.filter (fun x ↦ dist (π x) (π z) ≤ r)) π
    zero_le_one (sq_nonneg (r + 1))
    (fun x hx y hy hne ↦ by
      linarith [hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne])
    (volume_closedBall_fin2 (π z) (by linarith)) fun x hx u hu ↦ by
      rw [Metric.mem_ball] at hu; rw [Metric.mem_closedBall]
      exact (dist_triangle u (π x) (π z)).trans (by linarith [(Finset.mem_filter.mp hx).2])
  simpa using h1

/-- Inverse-cubic annular sum bound for a `3`-separated projected point set in `ℝ²`: for any
`z ∈ ℝ³` and `r ≥ 3`, summing `(dist (π x) (π z) - 2)⁻³` over all `x ∈ F` with
`dist (π x) (π z) > r` is bounded above by `168 / r`. -/
theorem sum_inv_sub_two_pow_three_le_of_separated_fin2
    (π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 3)))
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 3 ≤ dist (π x) (π y))
    (z : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 3 ≤ r) :
    ∑ x ∈ F.filter (fun x ↦ r < dist (π x) (π z)),
        (1 : ℝ) / (dist (π x) (π z) - 2) ^ 3 ≤ 168 / r := by
  classical
  let A := F.filter (fun x ↦ r < dist (π x) (π z))
  let k₀ : ℕ := Nat.floor r
  have hk₀ : 3 ≤ k₀ := Nat.le_floor hr
  let K : ℕ := max k₀ (A.sup (fun x ↦ Nat.floor (dist (π x) (π z))))
  let shell : ℕ → Finset (EuclideanSpace ℝ (Fin 3)) := fun k ↦
    A.filter (fun x ↦ Nat.floor (dist (π x) (π z)) = k)
  have hshell_card : ∀ k : ℕ, 3 ≤ k → ((shell k).card : ℝ) ≤ 6 * (k : ℝ) + 3 := fun k hk ↦ by
    have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsub_ann : Metric.ball (π z) ((k : ℝ) - 1) ⊆ Metric.closedBall (π z) ((k : ℝ) + 2) :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
    have hvol_ann : volume (Metric.closedBall (π z) ((k : ℝ) + 2) \
        Metric.ball (π z) ((k : ℝ) - 1)) = ENNReal.ofReal (Real.pi * (6 * (k : ℝ) + 3)) := by
      rw [measure_sdiff hsub_ann Metric.isOpen_ball.nullMeasurableSet
        (by rw [volume_ball_fin2 _ (by linarith)]; exact ENNReal.ofReal_ne_top),
        volume_closedBall_fin2 _ (by linarith), volume_ball_fin2 _ (by linarith),
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; ring
    have h1 := card_mul_sq_le_of_disjoint_balls_fin2 (shell k) π zero_le_one (by linarith)
      (fun x hx y hy hne ↦ by
        linarith [hsep x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1 hne]) hvol_ann fun x hx u hu ↦ by
        have hfl := (Finset.mem_filter.mp hx).2
        have hlo : (k : ℝ) ≤ dist (π x) (π z) := hfl ▸ Nat.floor_le dist_nonneg
        have hhi : dist (π x) (π z) < (k : ℝ) + 1 := hfl ▸ Nat.lt_floor_add_one _
        rw [Metric.mem_ball] at hu
        exact ⟨by rw [Metric.mem_closedBall]; linarith [dist_triangle u (π x) (π z)],
          by
            rw [Metric.mem_ball, not_lt]
            linarith [dist_triangle (π x) u (π z), dist_comm u (π x)]⟩
    simpa using h1
  have hpart : ∑ x ∈ A, (1 : ℝ) / (dist (π x) (π z) - 2) ^ 3 =
      ∑ k ∈ Finset.Ico k₀ (K + 1), ∑ x ∈ shell k, (1 : ℝ) / (dist (π x) (π z) - 2) ^ 3 := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_Ico, shell, Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨Nat.floor (dist (π x) (π z)),
        ⟨Nat.floor_mono (Finset.mem_filter.mp hx).2.le, Nat.lt_succ_of_le
          ((Finset.le_sup (f := fun x ↦ Nat.floor (dist (π x) (π z))) hx).trans
            (le_max_right _ _))⟩,
        hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hshell_bound : ∀ k ∈ Finset.Ico k₀ (K + 1),
      ∑ x ∈ shell k, (1 : ℝ) / (dist (π x) (π z) - 2) ^ 3 ≤
        42 * (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) := fun k hk ↦ by
    have hk3 : 3 ≤ k := hk₀.trans (Finset.mem_Ico.mp hk).1
    have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have h1 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    calc ∑ x ∈ shell k, (1 : ℝ) / (dist (π x) (π z) - 2) ^ 3
        ≤ ∑ _ ∈ shell k, (1 : ℝ) / ((k : ℝ) - 2) ^ 3 := Finset.sum_le_sum fun x hx ↦
          one_div_le_one_div_of_le (pow_pos h1 3) (pow_le_pow_left₀ h1.le
            (by linarith [(Finset.mem_filter.mp hx).2 ▸ Nat.floor_le dist_nonneg]) 3)
      _ = ((shell k).card : ℝ) / ((k : ℝ) - 2) ^ 3 := by simp [div_eq_mul_inv]
      _ ≤ (6 * (k : ℝ) + 3) / ((k : ℝ) - 2) ^ 3 :=
          div_le_div_of_nonneg_right (hshell_card k hk3) (pow_pos h1 3).le
      _ ≤ 42 * (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) := by
          rw [div_sub_div _ _ h1.ne' h2.ne', mul_div_assoc',
            div_le_div_iff₀ (pow_pos h1 3) (mul_pos h1 h2)]
          have hdeg2 : (6 * (k : ℝ) + 3) * ((k : ℝ) - 1) ≤ 42 * ((k : ℝ) - 2) ^ 2 := by nlinarith
          linarith [mul_le_mul_of_nonneg_left hdeg2 h1.le]
  have htele : ∑ k ∈ Finset.Ico k₀ (K + 1),
      (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) =
        1 / ((k₀ : ℝ) - 2) - 1 / (((K + 1 : ℕ) : ℝ) - 2) := by
    have hK : k₀ ≤ K + 1 := (le_max_left _ _).trans (Nat.le_succ K)
    generalize K + 1 = N at hK ⊢
    induction N, hK using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; push_cast; ring
  have hk₀_r : (3 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀
  have hinv_le : 1 / ((k₀ : ℝ) - 2) ≤ 4 / r := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [Nat.lt_floor_add_one r]
  have hK_nonneg : (0 : ℝ) ≤ 1 / (((K + 1 : ℕ) : ℝ) - 2) := by
    have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk₀.trans (le_max_left _ _)
    exact div_nonneg zero_le_one (by push_cast; linarith)
  calc ∑ x ∈ A, (1 : ℝ) / (dist (π x) (π z) - 2) ^ 3
      ≤ ∑ k ∈ Finset.Ico k₀ (K + 1), 42 * (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) :=
        hpart ▸ Finset.sum_le_sum hshell_bound
    _ = 42 * (1 / ((k₀ : ℝ) - 2) - 1 / (((K + 1 : ℕ) : ℝ) - 2)) := by rw [← Finset.mul_sum, htele]
    _ ≤ 42 * (4 / r) := by nlinarith
    _ = 168 / r := by ring

end GreedyAndThickening

/-! ### 2. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness under standard Lean axioms instantiating the two-dimensional
greedy packing on a closed disk of radius `2`, unit-ball extraction from the closed `1`-thickening
of the origin in `ℝ³`, and the `3`-separated disk-count and inverse-cubic annular bounds. -/
theorem exists_thickeningProjectionPacking_witness :
    (∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 2 ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → 1 ≤ dist u v) ∧
      4 ≤ (P.card : ℝ)) ∧
    (∃ Sstar : Finset (EuclideanSpace ℝ (Fin 3)),
      (∀ x ∈ Sstar, Metric.closedBall x 1 ⊆
        Metric.cthickening 1 {(0 : EuclideanSpace ℝ (Fin 3))}) ∧
      (1 : ℝ) / 25 ≤ (Sstar.card : ℝ)) ∧
    (∃ (π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (F : Finset (EuclideanSpace ℝ (Fin 3))),
      F.card = 2 ∧
      ((F.filter (fun x ↦ dist (π x) (π 0) ≤ 4)).card : ℝ) ≤ 25 ∧
      ∑ x ∈ F.filter (fun x ↦ 3 < dist (π x) (π 0)),
        (1 : ℝ) / (dist (π x) (π 0) - 2) ^ 3 ≤ 56) := by
  obtain ⟨P, hPW, hPsep, hPvol⟩ :=
    exists_greedy_packing_fin2 (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := 2)) (r := 1) zero_lt_one
  have hPcard : (4 : ℝ) ≤ (P.card : ℝ) := by
    have hvol : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) = 4 * Real.pi := by
      rw [measureReal_def, volume_closedBall_fin2 _ (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
      ring
    rw [hvol] at hPvol
    nlinarith [Real.pi_pos]
  let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl }
  have hπ : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound π zero_le_one fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three,
      Real.norm_eq_abs, sq_abs]
    change (x 0) ^ 2 + (x 1) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
    nlinarith [sq_nonneg (x 2)]
  obtain ⟨Sstar, hball, _, _, hcard⟩ :=
    exists_thickening_unitBall_packing π hπ isCompact_singleton (d := 1) le_rfl
  have himg_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      π '' Metric.cthickening 1 {(0 : EuclideanSpace ℝ (Fin 3))} := fun y hy ↦ by
    refine ⟨WithLp.toLp 2 ![y 0, y 1, 0], ?_, by ext i; fin_cases i <;> simp [π]⟩
    rw [Metric.mem_cthickening_iff, Metric.infEDist_singleton, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one]
    have hy2 := (sq_le_sq₀ (norm_nonneg y) zero_le_one).mpr hy
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three,
      Real.norm_eq_abs, sq_abs] at hy2 ⊢
    change (y 0) ^ 2 + (y 1) ^ 2 + 0 ^ 2 ≤ 1 ^ 2; linarith
  have hsub_ball : π '' Metric.cthickening 1 {(0 : EuclideanSpace ℝ (Fin 3))} ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_cthickening_iff, Metric.infEDist_singleton, edist_dist] at hx
    have hx1 : ‖x‖ ≤ 1 := by
      simpa [dist_zero_right] using (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (π.le_opNorm x).trans (by nlinarith [norm_nonneg x])
  have hvol_ge : Real.pi ≤
      volume.real (π '' Metric.cthickening 1 {(0 : EuclideanSpace ℝ (Fin 3))}) := by
    have hfin : volume (π '' Metric.cthickening 1 {(0 : EuclideanSpace ℝ (Fin 3))}) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (by rw [volume_closedBall_fin2 _ zero_le_one]; exact ENNReal.ofReal_ne_top)
        (measure_mono hsub_ball)
    calc Real.pi = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
          rw [volume_closedBall_fin2 _ zero_le_one, ENNReal.toReal_ofReal (by positivity)]; ring
      _ ≤ volume.real (π '' Metric.cthickening 1 {(0 : EuclideanSpace ℝ (Fin 3))}) :=
          ENNReal.toReal_mono hfin (measure_mono himg_ball)
  let p₀ : EuclideanSpace ℝ (Fin 3) := 0
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(4 : ℝ), 0, 0]
  have hp_ne : p₀ ≠ p₁ := by
    intro h
    have h0 : p₀ 0 = p₁ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [p₀, p₁] at h0
  have hdist_π : dist (π p₀) (π p₁) = 4 := by
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num)]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    norm_num [π, p₀, p₁]
  let F : Finset (EuclideanSpace ℝ (Fin 3)) := {p₀, p₁}
  have hF_sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 3 ≤ dist (π x) (π y) := by
    intro x hx y hy hne
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · linarith [hdist_π]
    · rw [dist_comm]; linarith [hdist_π]
    · exact absurd rfl hne
  have hdisk := card_filter_dist_le_of_separated_fin2 π F hF_sep 0 (r := 4) (by norm_num)
  have hsum := sum_inv_sub_two_pow_three_le_of_separated_fin2 π F hF_sep 0 (r := 3) le_rfl
  refine ⟨⟨P, hPW, hPsep, hPcard⟩, ⟨Sstar, hball, ?_⟩, π, F, ?_, ?_, ?_⟩
  · exact (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith :
      (1 : ℝ) / 25 ≤ volume.real (π '' Metric.cthickening 1 {(0 : EuclideanSpace ℝ (Fin 3))}) /
        (25 * Real.pi)).trans hcard
  · exact Finset.card_pair hp_ne
  · simpa [show ((4 : ℝ) + 1) ^ 2 = 25 by norm_num] using hdisk
  · simpa [show (168 : ℝ) / 3 = 56 by norm_num] using hsum

end Witnesses

end Convex
