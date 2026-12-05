module

public import PaperLib.Dynamics.Flow.EquivariantPeriodic.Basic

import PaperLib.Dynamics.Flow.EquivariantPeriodic.Avoidance
import PaperLib.Dynamics.Flow.EquivariantPeriodic.Extension
import PaperLib.Dynamics.Flow.EquivariantPeriodic.Necessity
import PaperLib.Dynamics.Flow.EquivariantPeriodic.PlanarCurve
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Equivariant Periodic Solutions: Curve Construction and the $H/K$ Theorem

This module completes the three-dimensional and higher-dimensional equivariant curve construction
via general-position polygonal avoidance and symmetric corner smoothing, establishes the
sufficiency direction of the Golubitsky--Stewart $H/K$ theorem across all dimension and symmetry
regimes, and combines necessity and sufficiency into the full smooth and locally Lipschitz
iff characterizations, formalized under standard Lean axioms.

## Main declarations

* `PaperLib.Dynamics.exists_equivariant_periodic_curve`: constructs an $H$-equivariant $C^\infty$
  embedded periodic curve in the regular locus $\mathrm{Fix}(K) \setminus L_K$ avoiding all $\Gamma
  \setminus H$-translates across all three dimension and symmetry regimes.
* `PaperLib.Dynamics.hkConditions_sufficient_smooth`,
  `PaperLib.Dynamics.hkConditions_sufficient_locLip`: sufficiency of
  `PaperLib.Dynamics.HKConditions` for $C^\infty$ and locally Lipschitz equivariant periodic ODE
  solutions.
* `PaperLib.Dynamics.hasEquivariantPeriodicSolution_iff_hkConditions`,
  `PaperLib.Dynamics.hasLocLipEquivariantPeriodicSolution_iff_hkConditions`: the full
  Golubitsky--Stewart $H/K$ theorem characterizing subgroup pairs $(K, H)$ realized by smooth or
  locally Lipschitz equivariant periodic ODE solutions.
-/

public section

namespace PaperLib.Dynamics

open scoped ContDiff Topology

section PolygonalSmoothing

private lemma exists_shift_mem_Ico {a T₀ : ℝ} (hT₀ : 0 < T₀) (t : ℝ) :
    ∃ k : ℤ, t - k * T₀ ∈ Set.Ico a (a + T₀) :=
  ⟨⌊(t - a) / T₀⌋, by linarith [(le_div_iff₀ hT₀).mp (Int.floor_le ((t - a) / T₀))],
    by linarith [(div_lt_iff₀ hT₀).mp (Int.lt_floor_add_one ((t - a) / T₀))]⟩

private lemma normalizer_mem_of_normal_subgroupOf {Γ : Type*} [Group Γ] {K H : Subgroup Γ}
    (hKH : K ≤ H) (hnorm : (K.subgroupOf H).Normal) {h : Γ} (hh : h ∈ H) :
    h ∈ Subgroup.normalizer (K : Set Γ) := by
  rw [Subgroup.mem_normalizer_iff]
  intro k
  exact ⟨fun hk ↦ by simpa [Subgroup.mem_subgroupOf] using hnorm.conj_mem ⟨k, hKH hk⟩ hk ⟨h, hh⟩,
    fun hk ↦ by simpa [Subgroup.mem_subgroupOf, mul_assoc] using
      hnorm.conj_mem ⟨h * k * h⁻¹, hKH hk⟩ hk ⟨h⁻¹, H.inv_mem hh⟩⟩

private lemma smoothCorner_sub_contDiff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p u v : W) (δ c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun r ↦ smoothCorner p u v δ (r - c)) :=
  (smoothCorner_contDiff p u v δ).comp (contDiff_id.sub contDiff_const)

private lemma smoothCorner_sub_deriv_ne_zero {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (p : W) {u v : W} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ -v)
    (δ c t : ℝ) :
    deriv (fun r ↦ smoothCorner p u v δ (r - c)) t ≠ 0 := by
  have hsub : HasDerivAt (fun r : ℝ ↦ r - c) 1 t := (hasDerivAt_id t).sub_const c
  have hcomp : HasDerivAt (fun r ↦ smoothCorner p u v δ (r - c))
      ((1 - cornerWeight ((t - c) / δ)) • u + cornerWeight ((t - c) / δ) • v) t := by
    simpa only [Function.comp_def, one_smul] using
      (smoothCorner_hasDerivAt p u v δ (t - c)).scomp t hsub
  rw [hcomp.deriv]
  have hne := smoothCorner_deriv_ne_zero (p := p) hu hv huv δ (t - c)
  rwa [(smoothCorner_hasDerivAt p u v δ (t - c)).deriv] at hne

variable {W : Type*} [NormedAddCommGroup W] {N : ℕ}

private noncomputable def edgeLen (q' : Fin (N + 1) → W) (i : Fin N) : ℝ :=
  ‖q' i.succ - q' i.castSucc‖

private lemma edgeLen_pos {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ) (i : Fin N) : 0 < edgeLen q' i :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (hq'_ne i).symm)

private noncomputable def edgeDir [NormedSpace ℝ W] (q' : Fin (N + 1) → W) (i : Fin N) : W :=
  (edgeLen q' i)⁻¹ • (q' i.succ - q' i.castSucc)

private lemma vertex_succ_eq [NormedSpace ℝ W] {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ) (i : Fin N) :
    q' i.succ = q' i.castSucc + edgeLen q' i • edgeDir q' i := by
  have hu : edgeLen q' i • edgeDir q' i = q' i.succ - q' i.castSucc := by
    dsimp only [edgeDir]; rw [smul_smul, mul_inv_cancel₀ (edgeLen_pos hq'_ne i).ne', one_smul]
  rw [hu]; abel

private lemma norm_edgeDir [NormedSpace ℝ W] {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ) (i : Fin N) : ‖edgeDir q' i‖ = 1 := by
  dsimp only [edgeDir, edgeLen]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hq'_ne i).symm))]

private noncomputable def minEdgeLen (hN : 0 < N) (q' : Fin (N + 1) → W) : ℝ :=
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; Finset.univ.inf' Finset.univ_nonempty (edgeLen q')

private lemma minEdgeLen_pos (hN : 0 < N) {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ) : 0 < minEdgeLen hN q' := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ edgeLen_pos hq'_ne i

private lemma minEdgeLen_le (hN : 0 < N) (q' : Fin (N + 1) → W) (i : Fin N) :
    minEdgeLen hN q' ≤ edgeLen q' i := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; exact Finset.inf'_le (edgeLen q') (Finset.mem_univ i)

private noncomputable def arcTime (q' : Fin (N + 1) → W) (k : Fin (N + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k.1), edgeLen q' i

private lemma arcTime_zero (q' : Fin (N + 1) → W) : arcTime q' 0 = 0 := by simp [arcTime]

private lemma arcTime_succ (q' : Fin (N + 1) → W) (i : Fin N) :
    arcTime q' i.succ = arcTime q' i.castSucc + edgeLen q' i := by
  dsimp only [arcTime]
  have hsplit : Finset.univ.filter (fun j : Fin N ↦ j.1 < i.succ.1) =
      insert i (Finset.univ.filter (fun j : Fin N ↦ j.1 < i.castSucc.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

private lemma arcTime_mono {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ)
    (a b : Fin (N + 1)) (hab : a.1 ≤ b.1) : arcTime q' a ≤ arcTime q' b := by
  dsimp only [arcTime]; exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
    fun j _ _ ↦ (edgeLen_pos hq'_ne j).le

private noncomputable def totalArcLen (q' : Fin (N + 1) → W) : ℝ :=
  arcTime q' ⟨N, Nat.lt_succ_self N⟩

private lemma totalArcLen_pos (hN : 0 < N) {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ) : 0 < totalArcLen q' := by
  have h0 : arcTime q' (⟨0, hN⟩ : Fin N).succ ≤ totalArcLen q' :=
    arcTime_mono hq'_ne (⟨0, hN⟩ : Fin N).succ ⟨N, Nat.lt_succ_self N⟩ (by simp; omega)
  have h00 : (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
  rw [arcTime_succ, h00, arcTime_zero, zero_add] at h0; linarith [edgeLen_pos hq'_ne ⟨0, hN⟩]

variable [InnerProductSpace ℝ W]

private noncomputable def inDir (hN : 0 < N) (res₀ : W ≃ₗᵢ[ℝ] W) (q' : Fin (N + 1) → W)
    (i : Fin N) : W :=
  if i.1 = 0 then res₀.symm (edgeDir q' ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)
  else edgeDir q' ⟨i.1 - 1, by omega⟩

private lemma norm_inDir (hN : 0 < N) (res₀ : W ≃ₗᵢ[ℝ] W) {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ) (i : Fin N) :
    ‖inDir hN res₀ q' i‖ = 1 := by
  dsimp only [inDir]; split_ifs
  · rw [(AddMonoidHomClass.isometry_iff_norm _).mp res₀.symm.isometry]
    exact norm_edgeDir hq'_ne _
  · exact norm_edgeDir hq'_ne _

private noncomputable def polySegCurve (hN : 0 < N) (res₀ : W ≃ₗᵢ[ℝ] W) (q' : Fin (N + 1) → W)
    (δ : ℝ) (i : Fin N) (t : ℝ) : W :=
  if t ≤ arcTime q' i.castSucc + δ / 2 then
    smoothCorner (q' i.castSucc) (inDir hN res₀ q' i) (edgeDir q' i) δ (t - arcTime q' i.castSucc)
  else if t ≤ arcTime q' i.succ - δ / 2 then
    q' i.castSucc + (t - arcTime q' i.castSucc) • edgeDir q' i
  else if h : i.1 + 1 < N then
    smoothCorner (q' i.succ) (inDir hN res₀ q' ⟨i.1 + 1, h⟩) (edgeDir q' ⟨i.1 + 1, h⟩) δ
      (t - arcTime q' i.succ)
  else
    res₀ (smoothCorner (q' 0) (inDir hN res₀ q' ⟨0, hN⟩) (edgeDir q' ⟨0, hN⟩) δ
      (t - totalArcLen q'))

private lemma polySegCurve_left (hN : 0 < N) (res₀ : W ≃ₗᵢ[ℝ] W) (q' : Fin (N + 1) → W) (δ : ℝ)
    (i : Fin N) {t : ℝ} (ht : t ≤ arcTime q' i.castSucc + δ / 2) :
    polySegCurve hN res₀ q' δ i t = smoothCorner (q' i.castSucc) (inDir hN res₀ q' i)
      (edgeDir q' i) δ (t - arcTime q' i.castSucc) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma polySegCurve_left_open (hN : 0 < N) (res₀ : W ≃ₗᵢ[ℝ] W) (q' : Fin (N + 1) → W)
    {δ : ℝ} (hδ_pos : 0 < δ) (i : Fin N) {t : ℝ} (ht : t < arcTime q' i.succ - δ / 2) :
    polySegCurve hN res₀ q' δ i t = smoothCorner (q' i.castSucc) (inDir hN res₀ q' i)
      (edgeDir q' i) δ (t - arcTime q' i.castSucc) := by
  dsimp only [polySegCurve]
  by_cases h1 : t ≤ arcTime q' i.castSucc + δ / 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd ht.le h)]
    exact (smoothCorner_right hδ_pos (by linarith)).symm

private lemma polySegCurve_mid (hN : 0 < N) (res₀ : W ≃ₗᵢ[ℝ] W) (q' : Fin (N + 1) → W)
    {δ : ℝ} (hδ_pos : 0 < δ) (i : Fin N) {t : ℝ} (ht1 : arcTime q' i.castSucc + δ / 2 ≤ t)
    (ht2 : t ≤ arcTime q' i.succ - δ / 2) :
    polySegCurve hN res₀ q' δ i t =
      q' i.castSucc + (t - arcTime q' i.castSucc) • edgeDir q' i := by
  dsimp only [polySegCurve]
  by_cases h1 : t ≤ arcTime q' i.castSucc + δ / 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), smoothCorner_right hδ_pos (by linarith)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd ht2 h)]

private lemma polySegCurve_right_open (hN : 0 < N) {res₀ : W ≃ₗᵢ[ℝ] W} {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ)
    (hres_q0 : res₀ (q' 0) = q' ⟨N, Nat.lt_succ_self N⟩) {δ : ℝ} (hδ_pos : 0 < δ)
    (i : Fin N) {t : ℝ} (ht : arcTime q' i.castSucc + δ / 2 < t) :
    polySegCurve hN res₀ q' δ i t = if h : i.1 + 1 < N then
      smoothCorner (q' i.succ) (inDir hN res₀ q' ⟨i.1 + 1, h⟩) (edgeDir q' ⟨i.1 + 1, h⟩) δ
        (t - arcTime q' i.succ)
    else res₀ (smoothCorner (q' 0) (inDir hN res₀ q' ⟨0, hN⟩) (edgeDir q' ⟨0, hN⟩) δ
        (t - totalArcLen q')) := by
  dsimp only [polySegCurve]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht.not_ge)]
  by_cases h1 : t ≤ arcTime q' i.succ - δ / 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    split_ifs with hn
    · have hvin : inDir hN res₀ q' ⟨i.1 + 1, hn⟩ = edgeDir q' i := by
        dsimp only [inDir]; rw [ite_eq_right_iff.mpr (by omega)]
        exact congrArg (edgeDir q') (Fin.ext (by simp))
      rw [smoothCorner_left hδ_pos (by linarith), hvin, vertex_succ_eq hq'_ne i,
        arcTime_succ q' i]; module
    · have hi_last : i.1 = N - 1 := by have := i.isLt; omega
      have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext hi_last
      have hTN : arcTime q' i.succ = totalArcLen q' :=
        congrArg (arcTime q') (Fin.ext (by simp [hi_last]; omega))
      rw [smoothCorner_left hδ_pos (by linarith [hTN]), map_add, map_smul]
      have hvin0 : inDir hN res₀ q' ⟨0, hN⟩ =
          res₀.symm (edgeDir q' ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by simp [inDir]
      have hres_succ : res₀ (q' 0) = q' i.succ :=
        hres_q0.trans (congrArg q' (Fin.ext (by simp [hi_last]; omega)))
      rw [hvin0, res₀.apply_symm_apply,
        show (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) = i from hi_eq.symm,
        hres_succ, vertex_succ_eq hq'_ne i, ← hTN, arcTime_succ q' i]; module
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]

private lemma polySegCurve_contDiff (hN : 0 < N) {res₀ : W ≃ₗᵢ[ℝ] W} {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ)
    (hres_q0 : res₀ (q' 0) = q' ⟨N, Nat.lt_succ_self N⟩)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt_L : δ < minEdgeLen hN q' / 2) (i : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (polySegCurve hN res₀ q' δ i) := by
  rw [contDiff_iff_contDiffAt]; intro t
  have hL := minEdgeLen_le hN q' i
  have hs_gap : arcTime q' i.castSucc + δ / 2 < arcTime q' i.succ - δ / 2 := by
    rw [arcTime_succ q' i]; linarith
  rcases lt_or_ge t (arcTime q' i.succ - δ / 2) with hlt | hge
  · refine (smoothCorner_sub_contDiff (q' i.castSucc) (inDir hN res₀ q' i) (edgeDir q' i) δ
      (arcTime q' i.castSucc)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with r hr
    exact polySegCurve_left_open hN res₀ q' hδ_pos i hr
  · have hgt : arcTime q' i.castSucc + δ / 2 < t := lt_of_lt_of_le hs_gap hge
    by_cases hn : i.1 + 1 < N
    · refine (smoothCorner_sub_contDiff (q' i.succ) (inDir hN res₀ q' ⟨i.1 + 1, hn⟩)
        (edgeDir q' ⟨i.1 + 1, hn⟩) δ (arcTime q' i.succ)).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with r hr
      rw [polySegCurve_right_open hN hq'_ne hres_q0 hδ_pos i hr,
        dite_eq_left_of_eq_true (eq_true hn)]
    · refine (res₀.toLinearIsometry.toContinuousLinearMap.contDiff.comp
        (smoothCorner_sub_contDiff (q' 0) (inDir hN res₀ q' ⟨0, hN⟩) (edgeDir q' ⟨0, hN⟩) δ
          (totalArcLen q'))).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with r hr
      rw [polySegCurve_right_open hN hq'_ne hres_q0 hδ_pos i hr,
        dite_eq_right_of_eq_false (eq_false hn)]; rfl

private lemma polySegCurve_deriv_ne_zero (hN : 0 < N) {res₀ : W ≃ₗᵢ[ℝ] W} {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ)
    (hres_q0 : res₀ (q' 0) = q' ⟨N, Nat.lt_succ_self N⟩)
    (huv_not_opp : ∀ i : Fin N, inDir hN res₀ q' i ≠ -edgeDir q' i)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt_L : δ < minEdgeLen hN q' / 2) (i : Fin N) (t : ℝ) :
    deriv (polySegCurve hN res₀ q' δ i) t ≠ 0 := by
  have hL := minEdgeLen_le hN q' i
  have hs_gap : arcTime q' i.castSucc + δ / 2 < arcTime q' i.succ - δ / 2 := by
    rw [arcTime_succ q' i]; linarith
  rcases lt_or_ge t (arcTime q' i.succ - δ / 2) with hlt | hge
  · have heq : polySegCurve hN res₀ q' δ i =ᶠ[𝓝 t] fun r ↦
        smoothCorner (q' i.castSucc) (inDir hN res₀ q' i) (edgeDir q' i) δ
          (r - arcTime q' i.castSucc) := by
      filter_upwards [Iio_mem_nhds hlt] with r hr
      exact polySegCurve_left_open hN res₀ q' hδ_pos i hr
    rw [heq.deriv_eq]
    exact smoothCorner_sub_deriv_ne_zero (q' i.castSucc) (norm_inDir hN res₀ hq'_ne i)
      (norm_edgeDir hq'_ne i) (huv_not_opp i) δ (arcTime q' i.castSucc) t
  · have hgt : arcTime q' i.castSucc + δ / 2 < t := lt_of_lt_of_le hs_gap hge
    by_cases hn : i.1 + 1 < N
    · have heq : polySegCurve hN res₀ q' δ i =ᶠ[𝓝 t] fun r ↦
          smoothCorner (q' i.succ) (inDir hN res₀ q' ⟨i.1 + 1, hn⟩)
            (edgeDir q' ⟨i.1 + 1, hn⟩) δ (r - arcTime q' i.succ) := by
        filter_upwards [Ioi_mem_nhds hgt] with r hr
        rw [polySegCurve_right_open hN hq'_ne hres_q0 hδ_pos i hr,
          dite_eq_left_of_eq_true (eq_true hn)]
      rw [heq.deriv_eq]
      exact smoothCorner_sub_deriv_ne_zero (q' i.succ)
        (norm_inDir hN res₀ hq'_ne ⟨i.1 + 1, hn⟩) (norm_edgeDir hq'_ne ⟨i.1 + 1, hn⟩)
        (huv_not_opp ⟨i.1 + 1, hn⟩) δ (arcTime q' i.succ) t
    · have heq : polySegCurve hN res₀ q' δ i =ᶠ[𝓝 t] fun r ↦
          res₀ (smoothCorner (q' 0) (inDir hN res₀ q' ⟨0, hN⟩) (edgeDir q' ⟨0, hN⟩) δ
            (r - totalArcLen q')) := by
        filter_upwards [Ioi_mem_nhds hgt] with r hr
        rw [polySegCurve_right_open hN hq'_ne hres_q0 hδ_pos i hr,
          dite_eq_right_of_eq_false (eq_false hn)]
      rw [heq.deriv_eq]
      let g0 : ℝ → W := fun r ↦
        smoothCorner (q' 0) (inDir hN res₀ q' ⟨0, hN⟩) (edgeDir q' ⟨0, hN⟩) δ
          (r - totalArcLen q')
      have hg0_diff : DifferentiableAt ℝ g0 t :=
        ((smoothCorner_sub_contDiff _ _ _ δ _).differentiable (by simp)) t
      have hcomp := res₀.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        hg0_diff.hasDerivAt
      change deriv (⇑res₀.toLinearIsometry.toContinuousLinearMap ∘ g0) t ≠ 0
      rw [hcomp.deriv]
      exact fun h0 ↦ smoothCorner_sub_deriv_ne_zero (q' 0)
        (norm_inDir hN res₀ hq'_ne ⟨0, hN⟩) (norm_edgeDir hq'_ne ⟨0, hN⟩)
        (huv_not_opp ⟨0, hN⟩) δ (totalArcLen q') t (res₀.map_eq_zero_iff.mp h0)

private noncomputable def polyBaseCurve (hN : 0 < N) (res₀ : W ≃ₗᵢ[ℝ] W) (q' : Fin (N + 1) → W)
    (δ : ℝ) (t : ℝ) : W := by
  classical
  exact if h : ∃ i : Fin N, t ∈ Set.Icc (arcTime q' i.castSucc) (arcTime q' i.succ) then
    polySegCurve hN res₀ q' δ h.choose t
  else 0

omit [InnerProductSpace ℝ W] in
private lemma cover_arcTime_Icc (hN : 0 < N) {q' : Fin (N + 1) → W} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (totalArcLen q')) :
    ∃ i : Fin N, t ∈ Set.Icc (arcTime q' i.castSucc) (arcTime q' i.succ) := by
  classical
  have hmem : ∃ k : ℕ, k < N ∧ t ≤ arcTime q' ⟨min (k + 1) N, by omega⟩ :=
    ⟨N - 1, by omega, by
      have hN_eq : (⟨min (N - 1 + 1) N, by omega⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ :=
        Fin.ext (by simp; omega)
      simpa [totalArcLen, hN_eq] using ht.2⟩
  set k := Nat.find hmem
  have hk_spec := Nat.find_spec hmem; have hk_lt : k < N := hk_spec.1
  have hsucc_eq : (⟨min (k + 1) N, by omega⟩ : Fin (N + 1)) = (⟨k, hk_lt⟩ : Fin N).succ :=
    Fin.ext (by simp; omega)
  refine ⟨⟨k, hk_lt⟩, ?_, hsucc_eq ▸ hk_spec.2⟩
  by_cases hk0 : k = 0
  · simpa [hk0, arcTime_zero] using ht.1
  · have hk_prev := Nat.find_min hmem (show k - 1 < k by omega); push Not at hk_prev
    have heq : (⟨min (k - 1 + 1) N, by omega⟩ : Fin (N + 1)) = (⟨k, hk_lt⟩ : Fin N).castSucc :=
      Fin.ext (by simp; omega)
    exact (heq ▸ hk_prev (by omega)).le

private lemma polyBaseCurve_eq_seg (hN : 0 < N) {res₀ : W ≃ₗᵢ[ℝ] W} {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ)
    (hres_q0 : res₀ (q' 0) = q' ⟨N, Nat.lt_succ_self N⟩)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt_L : δ < minEdgeLen hN q' / 2)
    (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (arcTime q' i.castSucc) (arcTime q' i.succ)) :
    polyBaseCurve hN res₀ q' δ t = polySegCurve hN res₀ q' δ i t := by
  classical
  have hglue : ∀ a b : Fin N, a.1 ≤ b.1 →
      t ∈ Set.Icc (arcTime q' a.castSucc) (arcTime q' a.succ) →
      t ∈ Set.Icc (arcTime q' b.castSucc) (arcTime q' b.succ) →
      polySegCurve hN res₀ q' δ a t = polySegCurve hN res₀ q' δ b t := by
    intro a b hab ha hb
    rcases eq_or_lt_of_le hab with heq_ab | hlt_ab
    · congr 1; exact Fin.ext heq_ab
    · have hb_lt : b.1 < N := b.isLt
      have hge := arcTime_mono hq'_ne a.succ b.castSucc (by simp; omega)
      have ht_eq : t = arcTime q' a.succ := le_antisymm ha.2 (hge.trans hb.1)
      have hb_eq : b.1 = a.1 + 1 := by
        by_contra hne
        have h1 := arcTime_mono hq'_ne (⟨a.1 + 1, by omega⟩ : Fin N).succ b.castSucc
          (by simp; omega)
        have h2 : arcTime q' (⟨a.1 + 1, by omega⟩ : Fin N).castSucc = arcTime q' a.succ := rfl
        rw [arcTime_succ, h2] at h1
        linarith [edgeLen_pos hq'_ne ⟨a.1 + 1, by omega⟩, ha.2, hb.1]
      have ha_lt : a.1 + 1 < N := by omega
      have hL_a := minEdgeLen_le hN q' a
      have hgt_a : arcTime q' a.castSucc + δ / 2 < t := by rw [ht_eq, arcTime_succ q' a]; linarith
      have h1 : polySegCurve hN res₀ q' δ a t = smoothCorner (q' a.succ)
          (inDir hN res₀ q' ⟨a.1 + 1, ha_lt⟩) (edgeDir q' ⟨a.1 + 1, ha_lt⟩) δ 0 := by
        rw [polySegCurve_right_open hN hq'_ne hres_q0 hδ_pos a hgt_a,
          dite_eq_left_of_eq_true (eq_true ha_lt), ht_eq, sub_self]
      have hb_pt : arcTime q' b.castSucc = arcTime q' a.succ :=
        congrArg (arcTime q') (Fin.ext (by simp [hb_eq]))
      have h2 : polySegCurve hN res₀ q' δ b t =
          smoothCorner (q' b.castSucc) (inDir hN res₀ q' b) (edgeDir q' b) δ 0 := by
        rw [polySegCurve_left hN res₀ q' δ b (by linarith [ht_eq, hb_pt]), ht_eq, hb_pt, sub_self]
      have hbq : q' b.castSucc = q' a.succ := congrArg q' (Fin.ext (by simp [hb_eq]))
      have hbu : (⟨a.1 + 1, ha_lt⟩ : Fin N) = b := Fin.ext (by simp [hb_eq])
      rw [h1, h2, hbq, hbu]
  have hex : ∃ j : Fin N, t ∈ Set.Icc (arcTime q' j.castSucc) (arcTime q' j.succ) := ⟨i, ht⟩
  dsimp only [polyBaseCurve]; rw [dite_eq_left_of_eq_true (eq_true hex)]
  rcases le_total hex.choose.1 i.1 with hij | hji
  · exact hglue hex.choose i hij hex.choose_spec ht
  · exact (hglue i hex.choose hji ht hex.choose_spec).symm

private noncomputable def polyQuasiCurve (hN : 0 < N) (res₀ : W ≃ₗᵢ[ℝ] W) (q' : Fin (N + 1) → W)
    (δ : ℝ) (t : ℝ) : W :=
  let k : ℤ := ⌊t / totalArcLen q'⌋
  (res₀ ^ k) (polyBaseCurve hN res₀ q' δ (t - k * totalArcLen q'))

private lemma polyQuasiCurve_zpow (hN : 0 < N) {res₀ : W ≃ₗᵢ[ℝ] W} {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ) (δ : ℝ) (n : ℤ) (t : ℝ) :
    polyQuasiCurve hN res₀ q' δ (t + n * totalArcLen q') =
      (res₀ ^ n) (polyQuasiCurve hN res₀ q' δ t) := by
  have hT₀_pos := totalArcLen_pos hN hq'_ne
  have hγ_step : ∀ r : ℝ, polyQuasiCurve hN res₀ q' δ (r + totalArcLen q') =
      res₀ (polyQuasiCurve hN res₀ q' δ r) := fun r ↦ by
    dsimp only [polyQuasiCurve]
    have hfl : ⌊(r + totalArcLen q') / totalArcLen q'⌋ = 1 + ⌊r / totalArcLen q'⌋ := by
      rw [add_div, div_self hT₀_pos.ne', Int.floor_add_one, add_comm]
    have hsub : r + totalArcLen q' - ((1 + ⌊r / totalArcLen q'⌋ : ℤ) : ℝ) * totalArcLen q' =
        r - (⌊r / totalArcLen q'⌋ : ℝ) * totalArcLen q' := by push_cast; ring
    rw [hfl, hsub, zpow_add res₀ 1, zpow_one, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  induction n using Int.induction_on generalizing t with
  | zero => simp
  | succ m ih =>
    have hcast : t + (((m : ℤ) + 1 : ℤ) : ℝ) * totalArcLen q' =
        (t + ((m : ℤ) : ℝ) * totalArcLen q') + totalArcLen q' := by push_cast; ring
    rw [hcast, hγ_step, ih, show (m : ℤ) + 1 = 1 + (m : ℤ) from add_comm _ 1,
      zpow_add res₀ 1, zpow_one, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  | pred m ih =>
    have h1 := hγ_step (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * totalArcLen q')
    have hcast : t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * totalArcLen q' + totalArcLen q' =
        t + ((-(m : ℤ) : ℤ) : ℝ) * totalArcLen q' := by push_cast; ring
    rw [hcast, ih] at h1; have h2 := congrArg res₀.symm h1
    rw [LinearIsometryEquiv.symm_apply_apply] at h2
    rw [← h2, show (-(m : ℤ) - 1 : ℤ) = (-1 : ℤ) + -(m : ℤ) by ring, zpow_add, zpow_neg_one]; rfl

private lemma polyQuasiCurve_properties (hN : 0 < N) {res₀ : W ≃ₗᵢ[ℝ] W} {q' : Fin (N + 1) → W}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ)
    (hres_q0 : res₀ (q' 0) = q' ⟨N, Nat.lt_succ_self N⟩)
    (huv_not_opp : ∀ i : Fin N, inDir hN res₀ q' i ≠ -edgeDir q' i)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt_L : δ < minEdgeLen hN q' / 2) :
    (∀ (n : ℤ) (t : ℝ),
      polyQuasiCurve hN res₀ q' δ (t + n * totalArcLen q') =
        (res₀ ^ n) (polyQuasiCurve hN res₀ q' δ t)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (polyQuasiCurve hN res₀ q' δ) ∧
    (∀ t : ℝ, deriv (polyQuasiCurve hN res₀ q' δ) t ≠ 0) ∧
    ∀ t ∈ Set.Ico (-δ / 2) (totalArcLen q' - δ / 2),
      (∃ j : Fin N, t ∈ Set.Ico (arcTime q' j.castSucc - δ / 2) (arcTime q' j.castSucc + δ / 2) ∧
        polyQuasiCurve hN res₀ q' δ t =
          smoothCorner (q' j.castSucc) (inDir hN res₀ q' j) (edgeDir q' j) δ
            (t - arcTime q' j.castSucc) ∧
        ‖polyQuasiCurve hN res₀ q' δ t - q' j.castSucc‖ < δ) ∨
      (∃ i : Fin N, t ∈ Set.Ico (arcTime q' i.castSucc + δ / 2) (arcTime q' i.succ - δ / 2) ∧
        polyQuasiCurve hN res₀ q' δ t =
          q' i.castSucc + (t - arcTime q' i.castSucc) • edgeDir q' i ∧
        polyQuasiCurve hN res₀ q' δ t ∈ segment ℝ (q' i.castSucc) (q' i.succ)) := by
  have hT₀_pos := totalArcLen_pos hN hq'_ne
  let γ := polyQuasiCurve hN res₀ q' δ
  have hγ_zpow : ∀ (n : ℤ) (t : ℝ), γ (t + n * totalArcLen q') = (res₀ ^ n) (γ t) :=
    polyQuasiCurve_zpow hN hq'_ne δ
  have hγ_step : ∀ t : ℝ, γ (t + totalArcLen q') = res₀ (γ t) :=
    fun t ↦ by simpa using hγ_zpow 1 t
  have hγ_base : ∀ t ∈ Set.Ico 0 (totalArcLen q'), γ t = polyBaseCurve hN res₀ q' δ t :=
    fun t ht ↦ by
      dsimp only [γ, polyQuasiCurve]
      have hfl : ⌊t / totalArcLen q'⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa only [Int.cast_zero] using div_nonneg ht.1 hT₀_pos.le,
          by simpa using (div_lt_one hT₀_pos).mpr ht.2⟩
      simp [hfl]
  have hγ_near0 : ∀ t ∈ Set.Ico (-δ / 2) (δ / 2),
      γ t = smoothCorner (q' 0) (inDir hN res₀ q' ⟨0, hN⟩) (edgeDir q' ⟨0, hN⟩) δ t :=
    fun t ht ↦ by
      have hL0 := minEdgeLen_le hN q' ⟨0, hN⟩
      have hT0 : edgeLen q' ⟨0, hN⟩ ≤ totalArcLen q' := by
        have h1 := arcTime_mono hq'_ne (⟨0, hN⟩ : Fin N).succ ⟨N, Nat.lt_succ_self N⟩
          (by simp; omega)
        have h00 : (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
        rwa [arcTime_succ, h00, arcTime_zero, zero_add] at h1
      rcases lt_or_ge t 0 with ht0 | ht0
      · have hfl : t + totalArcLen q' ∈ Set.Ico 0 (totalArcLen q') :=
          ⟨by linarith [ht.1], by linarith⟩
        have h1 := hγ_step t; rw [hγ_base (t + totalArcLen q') hfl] at h1
        let i_last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        have hTN : arcTime q' i_last.succ = totalArcLen q' :=
          congrArg (arcTime q') (Fin.ext (by simp [i_last]; omega))
        have hs := arcTime_succ q' i_last; have hL := minEdgeLen_le hN q' i_last; rw [hTN] at hs
        have hgt : arcTime q' i_last.castSucc + δ / 2 < t + totalArcLen q' := by linarith [ht.1]
        have ht_mem : t + totalArcLen q' ∈
            Set.Icc (arcTime q' i_last.castSucc) (arcTime q' i_last.succ) := by
          rw [hTN]; exact ⟨by linarith, by linarith⟩
        have hnot_last : ¬ (i_last.1 + 1 < N) := by simp [i_last]; omega
        rw [polyBaseCurve_eq_seg hN hq'_ne hres_q0 hδ_pos hδ_lt_L i_last ht_mem,
          polySegCurve_right_open hN hq'_ne hres_q0 hδ_pos i_last hgt,
          dite_eq_right_of_eq_false (eq_false hnot_last), add_sub_cancel_right] at h1
        exact (res₀.injective h1).symm
      · have ht_mem : t ∈ Set.Ico 0 (totalArcLen q') := ⟨ht0, by linarith [ht.2]⟩
        have h00 : (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
        have hi_mem : t ∈ Set.Icc (arcTime q' (⟨0, hN⟩ : Fin N).castSucc)
            (arcTime q' (⟨0, hN⟩ : Fin N).succ) := by
          rw [arcTime_succ, h00, arcTime_zero, zero_add]; exact ⟨ht0, by linarith [ht.2]⟩
        rw [hγ_base t ht_mem,
          polyBaseCurve_eq_seg hN hq'_ne hres_q0 hδ_pos hδ_lt_L ⟨0, hN⟩ hi_mem,
          polySegCurve_left hN res₀ q' δ ⟨0, hN⟩ (by rw [h00, arcTime_zero]; linarith [ht.2]),
          h00, arcTime_zero, sub_zero]
  have hγ_Ioo : ∀ i : Fin N, ∀ t ∈ Set.Ioo (arcTime q' i.castSucc) (arcTime q' i.succ),
      γ t = polySegCurve hN res₀ q' δ i t := fun i t ht ↦ by
    have h0 : 0 ≤ arcTime q' i.castSucc := by
      rw [← arcTime_zero q']; exact arcTime_mono hq'_ne 0 i.castSucc (Nat.zero_le _)
    have hT : arcTime q' i.succ ≤ totalArcLen q' :=
      arcTime_mono hq'_ne i.succ ⟨N, Nat.lt_succ_self N⟩ (by simp)
    rw [hγ_base t ⟨(h0.trans_lt ht.1).le, ht.2.trans_le hT⟩,
      polyBaseCurve_eq_seg hN hq'_ne hres_q0 hδ_pos hδ_lt_L i ⟨ht.1.le, ht.2.le⟩]
  have hγ_vtx : ∀ (i : Fin N), 1 ≤ i.1 →
      ∀ t ∈ Set.Icc (arcTime q' i.castSucc - δ / 2) (arcTime q' i.castSucc + δ / 2),
      γ t = smoothCorner (q' i.castSucc) (inDir hN res₀ q' i) (edgeDir q' i) δ
        (t - arcTime q' i.castSucc) := fun i hi1 t ht ↦ by
    let p : Fin N := ⟨i.1 - 1, by omega⟩
    have hp_succ : p.succ = i.castSucc := Fin.ext (by simp [p]; omega)
    have hLp := minEdgeLen_le hN q' p; have hLi := minEdgeLen_le hN q' i
    have hp_step := arcTime_succ q' p; rw [hp_succ] at hp_step
    have ht_Ico : t ∈ Set.Ico 0 (totalArcLen q') := by
      have hp0 : 0 ≤ arcTime q' p.castSucc := by
        rw [← arcTime_zero q']; exact arcTime_mono hq'_ne 0 p.castSucc (Nat.zero_le _)
      have hT : arcTime q' i.succ ≤ totalArcLen q' :=
        arcTime_mono hq'_ne i.succ ⟨N, Nat.lt_succ_self N⟩ (by simp)
      rw [arcTime_succ q' i] at hT; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hγ_base t ht_Ico]
    by_cases hts : arcTime q' i.castSucc ≤ t
    · rw [polyBaseCurve_eq_seg hN hq'_ne hres_q0 hδ_pos hδ_lt_L i
          ⟨hts, by rw [arcTime_succ q' i]; linarith [ht.2]⟩,
        polySegCurve_left hN res₀ q' δ i ht.2]
    · have hp_mem : t ∈ Set.Icc (arcTime q' p.castSucc) (arcTime q' p.succ) := by
        rw [hp_succ]; exact ⟨by linarith [ht.1], (not_le.mp hts).le⟩
      have hp_lt : p.1 + 1 < N := by simp [p]; omega
      have hpi : (⟨p.1 + 1, hp_lt⟩ : Fin N) = i := Fin.ext (by simp [p]; omega)
      rw [polyBaseCurve_eq_seg hN hq'_ne hres_q0 hδ_pos hδ_lt_L p hp_mem,
        polySegCurve_right_open hN hq'_ne hres_q0 hδ_pos p (by linarith [ht.1]),
        dite_eq_left_of_eq_true (eq_true hp_lt), hp_succ, hpi]
  have hvtx_find : ∀ {s : ℝ}, δ / 4 < s → s < totalArcLen q' - δ / 4 →
      (¬ ∃ i : Fin N, s ∈ Set.Ioo (arcTime q' i.castSucc) (arcTime q' i.succ)) →
      ∃ j : Fin N, 1 ≤ j.1 ∧ s = arcTime q' j.castSucc := fun {s} hs_pos hs_ltT hnot ↦ by
    obtain ⟨i, hi⟩ := cover_arcTime_Icc hN ⟨by linarith, by linarith⟩
    have hi_eq : s = arcTime q' i.castSucc ∨ s = arcTime q' i.succ := by
      rcases eq_or_lt_of_le hi.1 with h1 | h1; · exact Or.inl h1.symm
      rcases eq_or_lt_of_le hi.2 with h2 | h2; · exact Or.inr h2
      exact absurd ⟨i, h1, h2⟩ hnot
    rcases hi_eq with h1 | h2
    · have hi0 : i.1 ≠ 0 := fun h0 ↦ by
        have hs0 : arcTime q' i.castSucc = 0 :=
          (congrArg (arcTime q') (Fin.ext (by simp [h0]))).trans (arcTime_zero q')
        linarith
      exact ⟨i, Nat.one_le_iff_ne_zero.mpr hi0, h1⟩
    · have hiN : i.1 + 1 < N := by
        by_contra hge; have hi_last : i.1 = N - 1 := by have := i.isLt; omega
        have hTN : arcTime q' i.succ = totalArcLen q' :=
          congrArg (arcTime q') (Fin.ext (by simp [hi_last]; omega))
        linarith [h2, hTN, hs_ltT]
      exact ⟨⟨i.1 + 1, hiN⟩, by simp, h2⟩
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ := by
    rw [contDiff_iff_contDiffAt]; intro t
    obtain ⟨k, hk⟩ := exists_shift_mem_Ico (a := -δ / 4) hT₀_pos t
    set s : ℝ := t - k * totalArcLen q'
    have hshift : ∀ r : ℝ, γ r = (res₀ ^ k) (γ (r - k * totalArcLen q')) := fun r ↦ by
      have h := hγ_zpow k (r - k * totalArcLen q'); rwa [sub_add_cancel] at h
    suffices hs_diff : ContDiffAt ℝ (⊤ : ℕ∞) γ s by
      have hsub_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ r - k * totalArcLen q') t :=
        contDiffAt_id.sub contDiffAt_const
      have hcomp_s : ContDiffAt ℝ (⊤ : ℕ∞)
          (⇑(res₀ ^ k).toLinearIsometry.toContinuousLinearMap ∘ γ ∘
            fun r : ℝ ↦ r - k * totalArcLen q') t :=
        (res₀ ^ k).toLinearIsometry.toContinuousLinearMap.contDiff.contDiffAt.comp t
          (hs_diff.comp t hsub_at)
      exact hcomp_s.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ hshift r)
    by_cases hs0 : s < δ / 2
    · refine (smoothCorner_contDiff (q' 0) (inDir hN res₀ q' ⟨0, hN⟩)
          (edgeDir q' ⟨0, hN⟩) δ).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show -δ / 2 < s by linarith [hk.1]) hs0] with r hr
      exact hγ_near0 r ⟨hr.1.le, hr.2⟩
    · by_cases hseg : ∃ i : Fin N, s ∈ Set.Ioo (arcTime q' i.castSucc) (arcTime q' i.succ)
      · rcases hseg with ⟨i, hi⟩
        refine (polySegCurve_contDiff hN hq'_ne hres_q0 hδ_pos hδ_lt_L
          i).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hi.1 hi.2] with r hr; exact hγ_Ioo i r hr
      · obtain ⟨j, hj1, hj_eq⟩ := hvtx_find (by linarith [not_lt.mp hs0])
          (by linarith [hk.2]) hseg
        refine (smoothCorner_sub_contDiff (q' j.castSucc) (inDir hN res₀ q' j) (edgeDir q' j) δ
          (arcTime q' j.castSucc)).contDiffAt.congr_of_eventuallyEq ?_
        have hs1 : arcTime q' j.castSucc - δ / 2 < s := by linarith [hj_eq]
        have hs2 : s < arcTime q' j.castSucc + δ / 2 := by linarith [hj_eq]
        filter_upwards [Ioo_mem_nhds hs1 hs2] with r hr; exact hγ_vtx j hj1 r ⟨hr.1.le, hr.2.le⟩
  have hγ_deriv : ∀ t : ℝ, deriv γ t ≠ 0 := fun t ↦ by
    obtain ⟨k, hk⟩ := exists_shift_mem_Ico (a := -δ / 4) hT₀_pos t
    set s : ℝ := t - k * totalArcLen q'
    have hshift : γ = fun r ↦ (res₀ ^ k) (γ (r - k * totalArcLen q')) := funext fun r ↦ by
      have h := hγ_zpow k (r - k * totalArcLen q'); rwa [sub_add_cancel] at h
    have hder : deriv γ t = (res₀ ^ k) (deriv γ s) := by
      have hdiff : DifferentiableAt ℝ γ s := (hγ_cd.differentiable (by simp)) s
      have hsub : HasDerivAt (fun r : ℝ ↦ r - (k : ℝ) * totalArcLen q') 1 t :=
        (hasDerivAt_id t).sub_const ((k : ℝ) * totalArcLen q')
      have hsub_γ : HasDerivAt (fun r ↦ γ (r - (k : ℝ) * totalArcLen q')) (deriv γ s) t := by
        simpa only [Function.comp_def, one_smul] using hdiff.hasDerivAt.scomp t hsub
      have hcomp := (res₀ ^ k).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        t hsub_γ
      have hcomp' : HasDerivAt γ ((res₀ ^ k) (deriv γ s)) t := by
        simpa [Function.comp_def, ← hshift] using hcomp
      exact hcomp'.deriv
    suffices hne : deriv γ s ≠ 0 by
      rw [hder]; exact fun h0 ↦ hne ((res₀ ^ k).map_eq_zero_iff.mp h0)
    by_cases hs0 : s < δ / 2
    · have hev : γ =ᶠ[𝓝 s]
          smoothCorner (q' 0) (inDir hN res₀ q' ⟨0, hN⟩) (edgeDir q' ⟨0, hN⟩) δ := by
        filter_upwards [Ioo_mem_nhds (show -δ / 2 < s by linarith [hk.1]) hs0] with r hr
        exact hγ_near0 r ⟨hr.1.le, hr.2⟩
      rw [hev.deriv_eq]
      exact smoothCorner_deriv_ne_zero (p := q' 0) (norm_inDir hN res₀ hq'_ne ⟨0, hN⟩)
        (norm_edgeDir hq'_ne ⟨0, hN⟩) (huv_not_opp ⟨0, hN⟩) δ s
    · by_cases hseg : ∃ i : Fin N, s ∈ Set.Ioo (arcTime q' i.castSucc) (arcTime q' i.succ)
      · rcases hseg with ⟨i, hi⟩
        have hev : γ =ᶠ[𝓝 s] polySegCurve hN res₀ q' δ i := by
          filter_upwards [Ioo_mem_nhds hi.1 hi.2] with r hr; exact hγ_Ioo i r hr
        rw [hev.deriv_eq]
        exact polySegCurve_deriv_ne_zero hN hq'_ne hres_q0 huv_not_opp hδ_pos hδ_lt_L i s
      · obtain ⟨j, hj1, hj_eq⟩ := hvtx_find (by linarith [not_lt.mp hs0])
          (by linarith [hk.2]) hseg
        have hs1 : arcTime q' j.castSucc - δ / 2 < s := by linarith [hj_eq]
        have hs2 : s < arcTime q' j.castSucc + δ / 2 := by linarith [hj_eq]
        have hev : γ =ᶠ[𝓝 s] fun r ↦ smoothCorner (q' j.castSucc) (inDir hN res₀ q' j)
            (edgeDir q' j) δ (r - arcTime q' j.castSucc) := by
          filter_upwards [Ioo_mem_nhds hs1 hs2] with r hr; exact hγ_vtx j hj1 r ⟨hr.1.le, hr.2.le⟩
        rw [hev.deriv_eq]
        exact smoothCorner_sub_deriv_ne_zero (q' j.castSucc) (norm_inDir hN res₀ hq'_ne j)
          (norm_edgeDir hq'_ne j) (huv_not_opp j) δ (arcTime q' j.castSucc) s
  refine ⟨hγ_zpow, hγ_cd, hγ_deriv, fun t ht ↦ ?_⟩
  by_cases hlt0 : t < δ / 2
  · have hγ_t := hγ_near0 t ⟨ht.1, hlt0⟩
    have h00 : (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
    refine Or.inl ⟨⟨0, hN⟩, ⟨by rw [h00, arcTime_zero]; linarith [ht.1],
      by rw [h00, arcTime_zero, zero_add]; exact hlt0⟩, ?_, ?_⟩
    · rw [h00, arcTime_zero, sub_zero]; exact hγ_t
    · change ‖γ t - q' (⟨0, hN⟩ : Fin N).castSucc‖ < δ; rw [h00, hγ_t]
      exact smoothCorner_norm_sub_lt (norm_inDir hN res₀ hq'_ne ⟨0, hN⟩)
        (norm_edgeDir hq'_ne ⟨0, hN⟩) hδ_pos (by linarith [ht.1]) (by linarith [hlt0])
  · obtain ⟨i, hi⟩ := cover_arcTime_Icc hN ⟨by linarith [not_lt.mp hlt0], by linarith [ht.2]⟩
    have hL := minEdgeLen_le hN q' i
    by_cases hleft : t < arcTime q' i.castSucc + δ / 2
    · have hi0 : i.1 ≠ 0 := fun h0 ↦ by
        have hs0 : arcTime q' i.castSucc = 0 :=
          (congrArg (arcTime q') (Fin.ext (by simp [h0]))).trans (arcTime_zero q')
        linarith [not_lt.mp hlt0]
      have hγ_s := hγ_vtx i (Nat.one_le_iff_ne_zero.mpr hi0) t ⟨by linarith [hi.1], hleft.le⟩
      refine Or.inl ⟨i, ⟨by linarith [hi.1], hleft⟩, hγ_s, ?_⟩
      change ‖γ t - q' i.castSucc‖ < δ; rw [hγ_s]
      exact smoothCorner_norm_sub_lt (norm_inDir hN res₀ hq'_ne i) (norm_edgeDir hq'_ne i) hδ_pos
        (by linarith [hi.1]) (by linarith [hleft])
    · by_cases hright : t < arcTime q' i.succ - δ / 2
      · have hγ_eq : γ t = q' i.castSucc + (t - arcTime q' i.castSucc) • edgeDir q' i := by
          rw [hγ_base t ⟨by linarith [not_lt.mp hlt0], by linarith [ht.2]⟩,
            polyBaseCurve_eq_seg hN hq'_ne hres_q0 hδ_pos hδ_lt_L i hi,
            polySegCurve_mid hN res₀ q' hδ_pos i (not_lt.mp hleft) hright.le]
        refine Or.inr ⟨i, ⟨not_lt.mp hleft, hright⟩, hγ_eq, ?_⟩
        change γ t ∈ segment ℝ (q' i.castSucc) (q' i.succ); rw [hγ_eq, segment_eq_image']
        let c : ℝ := (t - arcTime q' i.castSucc) / edgeLen q' i
        have hc1 : c ≤ 1 := (div_le_one (edgeLen_pos hq'_ne i)).mpr
          (by have := arcTime_succ q' i; linarith [hi.2])
        exact ⟨c, ⟨div_nonneg (sub_nonneg.mpr hi.1) (edgeLen_pos hq'_ne i).le, hc1⟩,
          by dsimp only [edgeDir, c]; rw [smul_smul, div_eq_mul_inv]⟩
      · have hiN : i.1 + 1 < N := by
          by_contra hge; have hi_last : i.1 = N - 1 := by have := i.isLt; omega
          have hTN : arcTime q' i.succ = totalArcLen q' :=
            congrArg (arcTime q') (Fin.ext (by simp [hi_last]; omega))
          linarith [not_lt.mp hright, hTN, ht.2]
        let j : Fin N := ⟨i.1 + 1, hiN⟩
        have hji : j.castSucc = i.succ := Fin.ext rfl
        have hj_int : t ∈ Set.Ico (arcTime q' j.castSucc - δ / 2)
            (arcTime q' j.castSucc + δ / 2) := by
          rw [hji]; exact ⟨not_lt.mp hright, by linarith [hi.2]⟩
        have hγ_j := hγ_vtx j (by simp [j]) t ⟨hj_int.1, hj_int.2.le⟩
        refine Or.inl ⟨j, hj_int, hγ_j, ?_⟩
        change ‖γ t - q' j.castSucc‖ < δ; rw [hγ_j]
        exact smoothCorner_norm_sub_lt (norm_inDir hN res₀ hq'_ne j)
          (norm_edgeDir hq'_ne j) hδ_pos (by linarith [hj_int.1]) (by linarith [hj_int.2])

end PolygonalSmoothing

section DimGeThreeCurve

private lemma affine_comb_mem_span_pair {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (c : ℝ) : (1 - c) • a + c • b ∈ affineSpan ℝ ({a, b} : Set E) := by
  have h : (1 - c) • a + c • b = c • (b -ᵥ a) +ᵥ a := by
    simp only [vsub_eq_sub, vadd_eq_add]; module
  rw [h]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (subset_affineSpan ℝ _ (by simp))
  rw [direction_affineSpan]
  exact Submodule.smul_mem _ c (vsub_mem_vectorSpan ℝ (by simp) (by simp))

variable {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private lemma inDir_ne_neg_edgeDir {ρ : Representation ℝ Γ V}
    (hisom : ∀ γ : Γ, Isometry (ρ γ)) {K : Subgroup Γ} {h₀ : Γ}
    (hh₀_norm : h₀ ∈ Subgroup.normalizer (K : Set Γ)) {N : ℕ} (hN : 0 < N) (hN3 : 3 ≤ N)
    {q' : Fin (N + 1) → fixedSubspace ρ K}
    (hres_q0 : resIsometry hisom hh₀_norm (q' 0) = q' ⟨N, Nat.lt_succ_self N⟩)
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ)
    (hq'_noncol : ∀ i : Fin (N - 1), q' ⟨i.1 + 2, by omega⟩ ∉ affineSpan ℝ
      ({q' ⟨i.1, by omega⟩, q' ⟨i.1 + 1, by omega⟩} : Set (fixedSubspace ρ K)))
    (hq'_last_noncol : q' ⟨N - 1, by omega⟩ ∉ affineSpan ℝ
      (insert (q' ⟨N, Nat.lt_succ_self N⟩)
        (Set.singleton ((fixedSubspace ρ K).orthogonalProjectionOnto
          (ρ h₀ (q' ⟨1, by omega⟩).1))))) :
    ∀ i : Fin N, inDir hN (resIsometry hisom hh₀_norm) q' i ≠ -edgeDir q' i := by
  let W := fixedSubspace ρ K
  let res₀ : W ≃ₗᵢ[ℝ] W := resIsometry hisom hh₀_norm
  intro i heq
  by_cases hi0 : i.1 = 0
  · have hvin : inDir hN res₀ q' i = res₀.symm (edgeDir q' ⟨N - 1, by omega⟩) := by
      dsimp only [inDir]; simp [hi0]
    rw [hvin] at heq
    have h_eq : edgeDir q' ⟨N - 1, by omega⟩ = -res₀ (edgeDir q' i) := by
      simpa [map_neg] using congrArg res₀ heq
    have hqN_sub : q' ⟨N - 1, by omega⟩ = q' ⟨N, Nat.lt_succ_self N⟩ -
        edgeLen q' ⟨N - 1, by omega⟩ • edgeDir q' ⟨N - 1, by omega⟩ := by
      have hu_def := vertex_succ_eq hq'_ne ⟨N - 1, by omega⟩
      have hsucc : (⟨N - 1, by omega⟩ : Fin N).succ = ⟨N, Nat.lt_succ_self N⟩ :=
        Fin.ext (by simp; omega)
      rw [hsucc] at hu_def; change _ = _ at hu_def; rw [hu_def]; abel
    have hres₀_ui : res₀ (edgeDir q' i) =
        (edgeLen q' i)⁻¹ • (res₀ (q' ⟨1, by omega⟩) - q' ⟨N, Nat.lt_succ_self N⟩) := by
      have h1 : i.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hi0])
      have h0 : i.castSucc = 0 := Fin.ext (by simp [hi0])
      dsimp only [edgeDir]; rw [h1, h0, map_smul, map_sub, hres_q0]
    have hproj : W.orthogonalProjectionOnto (ρ h₀ (q' ⟨1, by omega⟩).1) =
        res₀ (q' ⟨1, by omega⟩) := by
      rw [← resIsometry_apply hisom hh₀_norm]
      exact Subtype.ext ((W.coe_orthogonalProjectionOnto_apply _).symm ▸
        W.starProjection_eq_self_iff.mpr (res₀ (q' ⟨1, by omega⟩)).2)
    apply hq'_last_noncol; rw [hproj, hqN_sub, h_eq, hres₀_ui]
    let pA := q' ⟨N, Nat.lt_succ_self N⟩; let pB := res₀ (q' ⟨1, by omega⟩)
    let c : ℝ := edgeLen q' ⟨N - 1, by omega⟩ / edgeLen q' i
    have hcomb : pA - edgeLen q' ⟨N - 1, by omega⟩ • -((edgeLen q' i)⁻¹ • (pB - pA)) =
        (1 - c) • pA + c • pB := by
      simp only [smul_neg, sub_neg_eq_add, smul_smul, c, div_eq_mul_inv]; module
    change _ ∈ affineSpan ℝ ({pA, pB} : Set W)
    rw [show q' ⟨N, Nat.lt_succ_self N⟩ - edgeLen q' ⟨N - 1, by omega⟩ •
        -((edgeLen q' i)⁻¹ • (res₀ (q' ⟨1, by omega⟩) - q' ⟨N, Nat.lt_succ_self N⟩)) =
        (1 - c) • pA + c • pB from hcomb]
    exact affine_comb_mem_span_pair pA pB c
  · have hvin : inDir hN res₀ q' i = edgeDir q' ⟨i.1 - 1, by omega⟩ := by simp [inDir, hi0]
    rw [hvin] at heq
    have hui : edgeDir q' i = -edgeDir q' ⟨i.1 - 1, by omega⟩ := neg_eq_iff_eq_neg.mp heq.symm
    let r : Fin (N - 1) := ⟨i.1 - 1, by omega⟩; apply hq'_noncol r
    have hq_succ : q' ⟨r.1 + 2, by omega⟩ = q' i.castSucc + edgeLen q' i • edgeDir q' i := by
      have h0 : (⟨r.1 + 2, by omega⟩ : Fin (N + 1)) = i.succ := Fin.ext (by simp [r]; omega)
      rw [h0]; exact vertex_succ_eq hq'_ne i
    have hq_prev : edgeDir q' ⟨i.1 - 1, by omega⟩ =
        (edgeLen q' ⟨i.1 - 1, by omega⟩)⁻¹ • (q' i.castSucc - q' ⟨r.1, by omega⟩) := by
      have h1 : (⟨i.1 - 1, by omega⟩ : Fin N).succ = i.castSucc := Fin.ext (by simp; omega)
      have h0 : (⟨i.1 - 1, by omega⟩ : Fin N).castSucc = ⟨r.1, by omega⟩ := Fin.ext (by simp [r])
      dsimp only [edgeDir]; rw [h1, h0]
    have hq_mid : q' ⟨r.1 + 1, by omega⟩ = q' i.castSucc :=
      congrArg q' (Fin.ext (by simp [r]; omega))
    rw [hq_mid, hq_succ, hui, hq_prev]
    let pA := q' ⟨r.1, by omega⟩; let pB := q' i.castSucc
    let c : ℝ := edgeLen q' i / edgeLen q' ⟨i.1 - 1, by omega⟩
    have hcomb : pB + edgeLen q' i • -((edgeLen q' ⟨i.1 - 1, by omega⟩)⁻¹ • (pB - pA)) =
        (1 - (1 - c)) • pA + (1 - c) • pB := by
      simp only [smul_neg, smul_smul, c, div_eq_mul_inv]; module
    change _ ∈ affineSpan ℝ ({pA, pB} : Set W)
    rw [show pB + edgeLen q' i • -((edgeLen q' ⟨i.1 - 1, by omega⟩)⁻¹ • (pB - pA)) =
        (1 - (1 - c)) • pA + (1 - c) • pB from hcomb]
    exact affine_comb_mem_span_pair pA pB (1 - c)

private lemma exists_corner_radius [Finite Γ] {ρ : Representation ℝ Γ V}
    (hisom : ∀ γ : Γ, Isometry (ρ γ)) {K : Subgroup Γ} {N : ℕ} (hN : 0 < N)
    {q' : Fin (N + 1) → fixedSubspace ρ K}
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ)
    (hseg_regW : ∀ i : Fin N,
      segment ℝ (q' i.castSucc) (q' i.succ) ⊆ {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K}) :
    ∃ δ > 0,
      δ < minEdgeLen hN q' / 2 ∧
      (∀ i : Fin N, ∀ x ∈ segment ℝ (q' i.castSucc) (q' i.succ), ∀ w : fixedSubspace ρ K,
        ‖w - x‖ ≤ δ → w.1 ∈ fixedSubspaceSet ρ K \ singularSet ρ K) ∧
      (∀ (j r : Fin N) (g : Γ),
        (q' j.castSucc).1 ∉ ρ g '' (Subtype.val '' segment ℝ (q' r.castSucc) (q' r.succ)) →
        ∀ y ∈ segment ℝ (q' r.castSucc) (q' r.succ),
          δ ≤ ‖(q' j.castSucc).1 - ρ g y.1‖) ∧
      (∀ (j k : Fin N) (g : Γ),
        (q' j.castSucc).1 ≠ ρ g (q' k.castSucc).1 →
        2 * δ < ‖(q' j.castSucc).1 - ρ g (q' k.castSucc).1‖) := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let W := fixedSubspace ρ K
  let segW : Fin N → Set W := fun i ↦ segment ℝ (q' i.castSucc) (q' i.succ)
  let segV : Fin N → Set V := fun i ↦ Subtype.val '' segW i
  have hsegW_comp : ∀ i : Fin N, IsCompact (segW i) := fun i ↦ by
    dsimp only [segW]; rw [segment_eq_image']
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have hsegV_comp : ∀ i : Fin N, IsCompact (segV i) := fun i ↦
    (hsegW_comp i).image continuous_subtype_val
  have hreg_thick : ∃ δ_reg > 0, ∀ i : Fin N, ∀ x ∈ segW i, ∀ w : W,
      ‖w - x‖ ≤ δ_reg → w.1 ∈ fixedSubspaceSet ρ K \ singularSet ρ K := by
    have hU : IsOpen {w : W | w.1 ∉ singularSet ρ K} := isOpen_regW ρ K
    have hall : IsCompact (⋃ i : Fin N, segW i) := isCompact_iUnion hsegW_comp
    have hsub : (⋃ i : Fin N, segW i) ⊆ {w : W | w.1 ∉ singularSet ρ K} :=
      Set.iUnion_subset hseg_regW
    by_cases hne_c : ({w : W | w.1 ∉ singularSet ρ K}ᶜ).Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ := hall.exists_isMinOn ⟨q' 0, Set.mem_iUnion.mpr ⟨⟨0, hN⟩,
        left_mem_segment ℝ _ _⟩⟩ (Metric.continuous_infDist_pt _).continuousOn
      have hd_pos : 0 < Metric.infDist w₀ ({w : W | w.1 ∉ singularSet ρ K}ᶜ) :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hne_c).mp fun hc ↦ hc (hsub hw₀)
      refine ⟨Metric.infDist w₀ ({w : W | w.1 ∉ singularSet ρ K}ᶜ) / 2, half_pos hd_pos,
        fun i x hx w hw ↦ ⟨w.2, ?_⟩⟩
      by_contra hsing
      have htri := Metric.infDist_le_infDist_add_dist
        (x := x) (y := w) (s := {w : W | w.1 ∉ singularSet ρ K}ᶜ)
      have h0 : Metric.infDist w ({w : W | w.1 ∉ singularSet ρ K}ᶜ) = 0 :=
        Metric.infDist_zero_of_mem (Set.mem_compl (by simpa using hsing))
      have hwx : dist w x ≤ Metric.infDist w₀ ({w : W | w.1 ∉ singularSet ρ K}ᶜ) / 2 :=
        dist_eq_norm w x ▸ hw
      have hle : Metric.infDist w₀ ({w : W | w.1 ∉ singularSet ρ K}ᶜ) ≤
          Metric.infDist x ({w : W | w.1 ∉ singularSet ρ K}ᶜ) := hmin (Set.mem_iUnion.mpr ⟨i, hx⟩)
      rw [h0, zero_add, dist_comm x w] at htri; linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne_c
      exact ⟨1, one_pos, fun _ _ _ w _ ↦ ⟨w.2, fun hs ↦
        (hne_c.symm ▸ Set.mem_univ w : w ∈ {w : W | w.1 ∉ singularSet ρ K}) hs⟩⟩
  obtain ⟨δ_reg, hδ_reg_pos, hδ_reg⟩ := hreg_thick
  let d_seg_fn : Fin N × Fin N × Γ → ℝ := fun ⟨j, r, g⟩ ↦
    if (q' j.castSucc).1 ∈ ρ g '' segV r then 1
    else Metric.infDist (q' j.castSucc).1 (ρ g '' segV r)
  have hd_seg_pos : ∀ p, 0 < d_seg_fn p := fun ⟨j, r, g⟩ ↦ by
    dsimp only [d_seg_fn]; split_ifs with h
    · exact one_pos
    · exact (((hsegV_comp r).image (hisom g).continuous).isClosed.notMem_iff_infDist_pos
        ⟨ρ g (q' r.castSucc).1, ⟨(q' r.castSucc).1,
          ⟨q' r.castSucc, left_mem_segment ℝ _ _, rfl⟩, rfl⟩⟩).mp h
  let d_vtx_fn : Fin N × Fin N × Γ → ℝ := fun ⟨j, k, g⟩ ↦
    if (q' j.castSucc).1 = ρ g (q' k.castSucc).1 then 1
    else ‖(q' j.castSucc).1 - ρ g (q' k.castSucc).1‖
  have hd_vtx_pos : ∀ p, 0 < d_vtx_fn p := fun ⟨j, k, g⟩ ↦ by
    dsimp only [d_vtx_fn]; split_ifs with h
    · exact one_pos
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hne_idx : (Finset.univ : Finset (Fin N × Fin N × Γ)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩, 1), Finset.mem_univ _⟩
  let d_seg : ℝ := Finset.univ.inf' hne_idx d_seg_fn
  let d_vtx : ℝ := Finset.univ.inf' hne_idx d_vtx_fn
  have hd_seg_pos' : 0 < d_seg := (Finset.lt_inf'_iff hne_idx).mpr fun p _ ↦ hd_seg_pos p
  have hd_vtx_pos' : 0 < d_vtx := (Finset.lt_inf'_iff hne_idx).mpr fun p _ ↦ hd_vtx_pos p
  have hL_min_pos := minEdgeLen_pos hN hq'_ne
  let δ : ℝ := min (minEdgeLen hN q' / 4) (min (δ_reg / 2) (min (d_seg / 2) (d_vtx / 3)))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hδ_lt_L : δ < minEdgeLen hN q' / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_reg : δ ≤ δ_reg :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  have hδ_le_seg : δ ≤ d_seg :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
  have h2δ_lt_vtx : 2 * δ < d_vtx := by
    have h1 : δ ≤ d_vtx / 3 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  refine ⟨δ, hδ_pos, hδ_lt_L, fun i x hx w hw ↦ hδ_reg i x hx w (hw.trans hδ_le_reg),
    fun j r g hnot y hy ↦ ?_, fun j k g hne ↦ ?_⟩
  · have hle : d_seg ≤ d_seg_fn (j, r, g) := Finset.inf'_le d_seg_fn (Finset.mem_univ (j, r, g))
    have hds : d_seg_fn (j, r, g) = Metric.infDist (q' j.castSucc).1 (ρ g '' segV r) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hinf := Metric.infDist_le_dist_of_mem (x := (q' j.castSucc).1)
      (show ρ g y.1 ∈ ρ g '' segV r from ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩)
    rw [dist_eq_norm] at hinf; linarith
  · have hle : d_vtx ≤ d_vtx_fn (j, k, g) := Finset.inf'_le d_vtx_fn (Finset.mem_univ (j, k, g))
    have hdv : d_vtx_fn (j, k, g) = ‖(q' j.castSucc).1 - ρ g (q' k.castSucc).1‖ :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hne
    linarith

omit [FiniteDimensional ℝ V] in
private lemma polyQuasiCurve_avoid_base {ρ : Representation ℝ Γ V}
    (hisom : ∀ γ : Γ, Isometry (ρ γ)) {K : Subgroup Γ} {h₀ : Γ}
    (hh₀_norm : h₀ ∈ Subgroup.normalizer (K : Set Γ)) (hh₀_not_K : h₀ ∉ K)
    {x₀ : V} (hx₀ : x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K)
    {N : ℕ} (hN : 0 < N) {q' : Fin (N + 1) → fixedSubspace ρ K}
    (hq'0 : q' 0 = ⟨x₀, hx₀.1⟩) (hq'N : (q' ⟨N, Nat.lt_succ_self N⟩).1 = ρ h₀ x₀)
    (hq'_ne : ∀ i : Fin N, q' i.castSucc ≠ q' i.succ)
    (huv_not_opp : ∀ i : Fin N, inDir hN (resIsometry hisom hh₀_norm) q' i ≠ -edgeDir q' i)
    (hq'_avoid : ∀ i r : Fin N, ∀ g : Γ,
      ∀ x ∈ segment ℝ (q' i.castSucc) (q' i.succ),
      ∀ y ∈ segment ℝ (q' r.castSucc) (q' r.succ),
      x.1 = ρ g y.1 →
        (i = r ∧ g ∈ K ∧ x = y) ∨
        (i.1 = r.1 + 1 ∧ g ∈ K ∧ x = q' i.castSucc ∧ y = q' i.castSucc) ∨
        (r.1 = i.1 + 1 ∧ g ∈ K ∧ x = q' r.castSucc ∧ y = q' r.castSucc) ∨
        (i.1 = N - 1 ∧ r.1 = 0 ∧ h₀⁻¹ * g ∈ K ∧
          x = q' ⟨N, Nat.lt_succ_self N⟩ ∧ y = q' 0) ∨
        (i.1 = 0 ∧ r.1 = N - 1 ∧ g * h₀ ∈ K ∧
          x = q' 0 ∧ y = q' ⟨N, Nat.lt_succ_self N⟩))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt_L : δ < minEdgeLen hN q' / 2)
    (hδ_seg : ∀ (j r : Fin N) (g : Γ),
      (q' j.castSucc).1 ∉ ρ g '' (Subtype.val '' segment ℝ (q' r.castSucc) (q' r.succ)) →
      ∀ y ∈ segment ℝ (q' r.castSucc) (q' r.succ),
        δ ≤ ‖(q' j.castSucc).1 - ρ g y.1‖)
    (hδ_vtx : ∀ (j k : Fin N) (g : Γ),
      (q' j.castSucc).1 ≠ ρ g (q' k.castSucc).1 →
      2 * δ < ‖(q' j.castSucc).1 - ρ g (q' k.castSucc).1‖)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ico (-δ / 2) (totalArcLen q' - δ / 2))
    (ht₂ : t₂ ∈ Set.Ico (-δ / 2) (totalArcLen q' - δ / 2)) (g : Γ)
    (heq : (polyQuasiCurve hN (resIsometry hisom hh₀_norm) q' δ t₁).1 =
      ρ g (polyQuasiCurve hN (resIsometry hisom hh₀_norm) q' δ t₂).1) :
    t₁ = t₂ ∧ g ∈ K := by
  let W := fixedSubspace ρ K
  let res₀ : W ≃ₗᵢ[ℝ] W := resIsometry hisom hh₀_norm
  let γ := polyQuasiCurve hN res₀ q' δ
  have hres_q0 : res₀ (q' 0) = q' ⟨N, Nat.lt_succ_self N⟩ :=
    Subtype.ext (by rw [resIsometry_apply, hq'0, hq'N])
  have h_dich := (polyQuasiCurve_properties hN hq'_ne hres_q0 huv_not_opp hδ_pos hδ_lt_L).2.2.2
  have hvtx_avoid : ∀ (a r : Fin N) (g' : Γ) (y : W),
      y ∈ segment ℝ (q' r.castSucc) (q' r.succ) → (q' a.castSucc).1 = ρ g' y.1 →
      (g' ∈ K ∧ y = q' a.castSucc) ∨
      (a.1 = 0 ∧ r.1 = N - 1 ∧ g' * h₀ ∈ K ∧ y = q' ⟨N, Nat.lt_succ_self N⟩) := by
    intro a r g' y hy heq'
    rcases hq'_avoid a r g' (q' a.castSucc) (left_mem_segment ℝ _ _) y hy heq' with
      h1 | h2 | h3 | h4 | h5
    · exact Or.inl ⟨h1.2.1, h1.2.2.symm⟩
    · exact Or.inl ⟨h2.2.1, h2.2.2.2⟩
    · have hs : a.succ = r.castSucc := Fin.ext (by simp [h3.1])
      exact absurd h3.2.2.1 (by rw [← hs]; exact hq'_ne a)
    · have hs : a.succ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by simp [h4.1]; omega)
      exact absurd h4.2.2.2.1 (by rw [← hs]; exact hq'_ne a)
    · exact Or.inr ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.2⟩
  suffices h_corner : ∀ (j : Fin N) (s₁ s₂ : ℝ),
      s₁ ∈ Set.Ico (arcTime q' j.castSucc - δ / 2) (arcTime q' j.castSucc + δ / 2) →
      γ s₁ = smoothCorner (q' j.castSucc) (inDir hN res₀ q' j) (edgeDir q' j) δ
        (s₁ - arcTime q' j.castSucc) →
      ‖γ s₁ - q' j.castSucc‖ < δ →
      s₂ ∈ Set.Ico (-δ / 2) (totalArcLen q' - δ / 2) →
      ∀ g' : Γ, (γ s₁).1 = ρ g' (γ s₂).1 → s₁ = s₂ ∧ g' ∈ K by
    rcases h_dich t₁ ht₁ with ⟨j, hj_mem, hγ₁, hnorm₁⟩ | ⟨i, hi_mem, hγ₁, hseg₁⟩
    · exact h_corner j t₁ t₂ hj_mem hγ₁ hnorm₁ ht₂ g heq
    · rcases h_dich t₂ ht₂ with ⟨k, hk_mem, hγ₂, hnorm₂⟩ | ⟨r, hr_mem, hγ₂, hseg₂⟩
      · have heq_symm : (γ t₂).1 = ρ g⁻¹ (γ t₁).1 := by
          have h1 := congrArg (ρ g⁻¹) heq.symm
          rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
        obtain ⟨ht21, hg_inv⟩ := h_corner k t₂ t₁ hk_mem hγ₂ hnorm₂ ht₁ g⁻¹ heq_symm
        exact ⟨ht21.symm, by simpa using K.inv_mem hg_inv⟩
      · have hdist_end : ∀ (a : Fin N) {s : ℝ},
            s ∈ Set.Ico (arcTime q' a.castSucc + δ / 2) (arcTime q' a.succ - δ / 2) →
            γ s = q' a.castSucc + (s - arcTime q' a.castSucc) • edgeDir q' a →
            δ / 2 ≤ ‖γ s - q' a.castSucc‖ ∧ δ / 2 ≤ ‖γ s - q' a.succ‖ := fun a {s} hs hγs ↦
          ⟨by rw [hγs, add_sub_cancel_left, norm_smul, norm_edgeDir hq'_ne a, mul_one,
                Real.norm_of_nonneg (by linarith [hs.1])]; linarith [hs.1],
           by have hdiff_vec : γ s - q' a.succ = (s - arcTime q' a.succ) • edgeDir q' a := by
                rw [hγs, vertex_succ_eq hq'_ne a, arcTime_succ q' a]; module
              rw [hdiff_vec, norm_smul, norm_edgeDir hq'_ne a, mul_one,
                Real.norm_of_nonpos (by linarith [hs.2])]; linarith [hs.2]⟩
        obtain ⟨hdist1, hdist1'⟩ := hdist_end i hi_mem hγ₁
        obtain ⟨hdist2, hdist2'⟩ := hdist_end r hr_mem hγ₂
        rcases hq'_avoid i r g (γ t₁) hseg₁ (γ t₂) hseg₂ heq with h1 | h2 | h3 | h4 | h5
        · rcases h1 with ⟨hir, hgK, hγ12⟩
          refine ⟨?_, hgK⟩
          have hsub : (t₁ - arcTime q' i.castSucc) • edgeDir q' i =
              (t₂ - arcTime q' i.castSucc) • edgeDir q' i := by
            have h_l : γ t₁ - q' i.castSucc = (t₁ - arcTime q' i.castSucc) • edgeDir q' i := by
              dsimp only [γ]; rw [hγ₁, add_sub_cancel_left]
            have h_r : γ t₂ - q' i.castSucc = (t₂ - arcTime q' i.castSucc) • edgeDir q' i := by
              dsimp only [γ]; rw [hγ₂, hir, add_sub_cancel_left]
            rw [← h_l, ← h_r, hγ12]
          have h0 : ((t₁ - arcTime q' i.castSucc) - (t₂ - arcTime q' i.castSucc)) •
              edgeDir q' i = 0 := by rw [sub_smul, hsub, sub_self]
          have hu_ne : edgeDir q' i ≠ 0 := fun hu0 ↦ by
            have hn := norm_edgeDir hq'_ne i; rw [hu0, norm_zero] at hn; exact one_ne_zero hn.symm
          linarith [sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hu_ne)]
        · rw [← h2.2.2.1, sub_self, norm_zero] at hdist1; linarith
        · rw [← h3.2.2.2, sub_self, norm_zero] at hdist2; linarith
        · have hTi : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = i.succ :=
            Fin.ext (by simp [h4.1]; omega)
          rw [h4.2.2.2.1, ← hTi, sub_self, norm_zero] at hdist1'; linarith
        · have hTr : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = r.succ :=
            Fin.ext (by simp [h5.2.1]; omega)
          rw [h5.2.2.2.2, ← hTr, sub_self, norm_zero] at hdist2'; linarith
  intro j s₁ s₂ hj_mem hγ₁ hnorm₁ hs₂ g' heq'
  rcases h_dich s₂ hs₂ with ⟨k, _, hγ₂, hnorm₂⟩ | ⟨r, hr_mem, hγ₂, hseg₂⟩
  · have hdist_vtx : ‖(q' j.castSucc).1 - ρ g' (q' k.castSucc).1‖ < 2 * δ := by
      have htri : ‖(q' j.castSucc).1 - ρ g' (q' k.castSucc).1‖ ≤
          ‖(q' j.castSucc).1 - (γ s₁).1‖ + ‖ρ g' (γ s₂).1 - ρ g' (q' k.castSucc).1‖ := by
        rw [heq']; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h1 : ‖(q' j.castSucc).1 - (γ s₁).1‖ < δ := by simpa [norm_sub_rev] using hnorm₁
      have h2 : ‖ρ g' (γ s₂).1 - ρ g' (q' k.castSucc).1‖ < δ := by
        rw [← map_sub, (AddMonoidHomClass.isometry_iff_norm (ρ g')).mp (hisom g')]; exact hnorm₂
      linarith
    have heq_vtx : (q' j.castSucc).1 = ρ g' (q' k.castSucc).1 := by
      by_contra hne; linarith [hδ_vtx j k g' hne]
    rcases hvtx_avoid j k g' (q' k.castSucc) (left_mem_segment ℝ _ _) heq_vtx with
      ⟨hgK, hqk⟩ | ⟨_, hrN, _, hqN⟩
    · have hjk : j = k := by
        have h1 : (q' j.castSucc).1 = ρ 1 (q' k.castSucc).1 := by simp [hqk]
        rcases hq'_avoid j k 1 (q' j.castSucc) (left_mem_segment ℝ _ _)
            (q' k.castSucc) (left_mem_segment ℝ _ _) h1 with h1 | h2 | h3 | h4 | h5
        · exact h1.1
        · have hs : k.succ = j.castSucc := Fin.ext (by simp [h2.1])
          exact absurd (by rw [hs, ← hqk]) (hq'_ne k)
        · have hs : j.succ = k.castSucc := Fin.ext (by simp [h3.1])
          exact absurd (by rw [hs, hqk]) (hq'_ne j)
        · exact absurd (by simpa using K.inv_mem h4.2.2.1) hh₀_not_K
        · exact absurd (by simpa using h5.2.2.1) hh₀_not_K
      subst hjk
      have hfix : ρ g' (γ s₂).1 = (γ s₂).1 :=
        (mem_fixedSubspace_iff ρ K _).mp (γ s₂).2 g' hgK
      have hγ_eq : γ s₁ = γ s₂ := Subtype.ext (heq'.trans hfix)
      dsimp only [γ, res₀] at hγ_eq hγ₁
      rw [hγ₁, hγ₂] at hγ_eq
      have ht_eq := smoothCorner_injective (norm_inDir hN res₀ hq'_ne j)
        (norm_edgeDir hq'_ne j) (huv_not_opp j) δ hγ_eq
      exact ⟨by linarith, hgK⟩
    · have hk_eq : k = ⟨N - 1, by omega⟩ := Fin.ext hrN
      have hs : (⟨N - 1, by omega⟩ : Fin N).succ = ⟨N, Nat.lt_succ_self N⟩ :=
        Fin.ext (by simp; omega)
      exact absurd hqN (by rw [hk_eq, ← hs]; exact hq'_ne ⟨N - 1, by omega⟩)
  · have hdist_seg : ‖(q' j.castSucc).1 - ρ g' (γ s₂).1‖ < δ := by
      rw [← heq', norm_sub_rev]; exact hnorm₁
    have hhit : (q' j.castSucc).1 ∈
        ρ g' '' (Subtype.val '' segment ℝ (q' r.castSucc) (q' r.succ)) := by
      by_contra hnot; linarith [hδ_seg j r g' hnot (γ s₂) hseg₂]
    rcases hhit with ⟨_, ⟨y, hy, rfl⟩, hy_eq⟩
    rcases hvtx_avoid j r g' y hy hy_eq.symm with ⟨hgK, hy_q⟩ | ⟨hj0, hrN, hghK, _⟩
    · have hfix : ρ g' (γ s₂).1 = (γ s₂).1 :=
        (mem_fixedSubspace_iff ρ K _).mp (γ s₂).2 g' hgK
      have hγ_eq : γ s₁ = γ s₂ := Subtype.ext (heq'.trans hfix)
      have hr_adj : r = j ∨ j.1 = r.1 + 1 := by
        rcases hq'_avoid j r 1 (q' j.castSucc) (left_mem_segment ℝ _ _) y hy
            (by simpa using hy_q.symm) with h1 | h2 | h3 | h4 | h5
        · exact Or.inl h1.1.symm
        · exact Or.inr h2.1
        · have hs : j.succ = r.castSucc := Fin.ext (by simp [h3.1])
          exact absurd h3.2.2.1 (by rw [← hs]; exact hq'_ne j)
        · have hs : j.succ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by simp [h4.1]; omega)
          exact absurd h4.2.2.2.1 (by rw [← hs]; exact hq'_ne j)
        · have h0N : q' 0 = q' ⟨N, Nat.lt_succ_self N⟩ := by
            have hj0 : j.castSucc = 0 := Fin.ext h5.1
            rw [← hj0, ← hy_q, h5.2.2.2.2]
          have hx0_fix : ρ h₀ x₀ = x₀ := by rw [← hq'N, ← h0N, hq'0]
          exact absurd ((mem_singularSet_iff ρ K x₀).mpr
            ⟨(mem_fixedSubspaceSet_iff ρ K x₀).mp hx₀.1, h₀, hh₀_not_K, hx0_fix⟩) hx₀.2
      rcases hr_adj with rfl | h_prev
      · have hsc : γ s₂ = smoothCorner (q' r.castSucc) (inDir hN res₀ q' r)
            (edgeDir q' r) δ (s₂ - arcTime q' r.castSucc) := by
          dsimp only [γ, res₀]
          rw [hγ₂, smoothCorner_right hδ_pos (by linarith [hr_mem.1])]
        dsimp only [γ, res₀] at hγ_eq hγ₁ hsc; rw [hγ₁, hsc] at hγ_eq
        have ht_eq := smoothCorner_injective (norm_inDir hN res₀ hq'_ne r)
          (norm_edgeDir hq'_ne r) (huv_not_opp r) δ hγ_eq
        exact ⟨by linarith, hgK⟩
      · have hq_succ : q' j.castSucc = q' r.castSucc + edgeLen q' r • edgeDir q' r := by
          have hrs : r.succ = j.castSucc := Fin.ext (by simp [h_prev])
          rw [← hrs]; exact vertex_succ_eq hq'_ne r
        have hs_eq : arcTime q' j.castSucc = arcTime q' r.succ :=
          congrArg (arcTime q') (Fin.ext (by simp [h_prev]))
        have hsub : γ s₂ - q' j.castSucc = (s₂ - arcTime q' j.castSucc) • edgeDir q' r := by
          dsimp only [γ, res₀]; rw [hγ₂, hq_succ, hs_eq, arcTime_succ q' r]; module
        have hvin : inDir hN res₀ q' j = edgeDir q' r := by
          dsimp only [inDir]; rw [ite_eq_right_iff.mpr (by omega)]
          exact congrArg (edgeDir q') (Fin.ext (by simp [h_prev]))
        have hsc : γ s₂ = smoothCorner (q' j.castSucc) (inDir hN res₀ q' j)
            (edgeDir q' j) δ (s₂ - arcTime q' j.castSucc) := by
          rw [smoothCorner_left hδ_pos (by rw [hs_eq]; linarith [hr_mem.2]), hvin, ← hsub]; abel
        dsimp only [γ, res₀] at hγ_eq hγ₁ hsc; rw [hγ₁, hsc] at hγ_eq
        have ht_eq := smoothCorner_injective (norm_inDir hN res₀ hq'_ne j)
          (norm_edgeDir hq'_ne j) (huv_not_opp j) δ hγ_eq
        exact ⟨by linarith, hgK⟩
    · set r_last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      have hj_eq : j = ⟨0, hN⟩ := Fin.ext hj0
      have hr_eq : r = r_last := Fin.ext hrN
      rw [hj_eq] at hj_mem hγ₁; rw [hr_eq] at hr_mem hγ₂
      have hact_y : ρ g' (γ s₂).1 = ρ h₀⁻¹ (γ s₂).1 := by
        have hmemW : ρ h₀⁻¹ (γ s₂).1 ∈ W :=
          rho_mem_fixedSubspaceSet_of_mem_normalizer ρ
            ((Subgroup.normalizer (K : Set Γ)).inv_mem hh₀_norm) (γ s₂).2
        have h1 : g' = (g' * h₀) * h₀⁻¹ := by group
        rw [h1, map_mul, mul_apply_eq_comp]
        exact (mem_fixedSubspace_iff ρ K _).mp hmemW (g' * h₀) hghK
      have hγ_eq : γ s₁ = res₀.symm (γ s₂) := Subtype.ext <|
        heq'.trans (hact_y.trans (resIsometry_symm_apply hisom hh₀_norm (γ s₂)).symm)
      have hTN : arcTime q' r_last.succ = totalArcLen q' :=
        congrArg (arcTime q') (Fin.ext (by simp [r_last]; omega))
      have hq_succ : q' ⟨N, Nat.lt_succ_self N⟩ =
          q' r_last.castSucc + edgeLen q' r_last • edgeDir q' r_last := by
        have hrs : r_last.succ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by simp [r_last]; omega)
        rw [← hrs]; exact vertex_succ_eq hq'_ne r_last
      have hsub : γ s₂ - q' ⟨N, Nat.lt_succ_self N⟩ =
          (s₂ - totalArcLen q') • edgeDir q' r_last := by
        dsimp only [γ, res₀]; rw [hγ₂, hq_succ, ← hTN, arcTime_succ q' r_last]; module
      have hvin0 : inDir hN res₀ q' ⟨0, hN⟩ = res₀.symm (edgeDir q' r_last) := by
        simp [inDir, r_last]
      have hres_qN : res₀.symm (q' ⟨N, Nat.lt_succ_self N⟩) = q' 0 := by
        rw [← hres_q0, res₀.symm_apply_apply]
      have hsc : res₀.symm (γ s₂) = smoothCorner (q' 0) (inDir hN res₀ q' ⟨0, hN⟩)
          (edgeDir q' ⟨0, hN⟩) δ (s₂ - totalArcLen q') := by
        rw [smoothCorner_left hδ_pos (by rw [← hTN]; linarith [hr_mem.2]), hvin0,
          ← map_smul, ← hres_qN, ← map_add, ← hsub]; simp
      rw [show (⟨0, hN⟩ : Fin N).castSucc = 0 from rfl, arcTime_zero, sub_zero] at hγ₁
      rw [show (⟨0, hN⟩ : Fin N).castSucc = 0 from rfl, arcTime_zero] at hj_mem
      dsimp only [γ, res₀] at hγ_eq hγ₁ hsc; rw [hγ₁, hsc] at hγ_eq
      have ht_eq := smoothCorner_injective (norm_inDir hN res₀ hq'_ne ⟨0, hN⟩)
        (norm_edgeDir hq'_ne ⟨0, hN⟩) (huv_not_opp ⟨0, hN⟩) δ hγ_eq
      linarith [hj_mem.1, hr_mem.2, hTN]

private lemma curve_case_dim_ge_three_H_ne_K [Finite Γ] {ρ : Representation ℝ Γ V}
    (hisom : ∀ γ : Γ, Isometry (ρ γ)) {K H : Subgroup Γ} (hKH : K ≤ H)
    (hnorm : (K.subgroupOf H).Normal) (hcyc : IsCyclic (H ⧸ K.subgroupOf H)) (hHK_ne : H ≠ K)
    (hd3 : 3 ≤ Module.finrank ℝ (fixedSubspace ρ K))
    {x₀ : V} (hx₀ : x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K)
    (hx₀H : ∀ h ∈ H, (fun y ↦ ρ h y) ''
      connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ =
      connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀) :
    ∃ (T₀ : ℝ) (x : ℝ → V),
      0 < T₀ ∧ ContDiff ℝ (⊤ : ℕ∞) x ∧ Function.Periodic x T₀ ∧
        (∀ t : ℝ, deriv x t ≠ 0) ∧ Set.InjOn x (Set.Ico 0 T₀) ∧
        (∀ t : ℝ, x t ∈ fixedSubspaceSet ρ K \ singularSet ρ K) ∧
        (∀ h ∈ H, ∃ θ : ℝ, ∀ t : ℝ, ρ h (x t) = x (t + θ)) ∧
        ∀ γ : Γ, γ ∉ H → Disjoint (ρ γ '' Set.range x) (Set.range x) := by
  obtain ⟨m, h₀, hm2, hh₀H, hh₀_not_K, hh₀_pow_m, hh₀_pow_lt, hrep⟩ :=
    cyclic_quotient_generator hKH hnorm hcyc hHK_ne
  have hp₁_mem : ρ h₀ x₀ ∈ connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ := by
    rw [← hx₀H h₀ hh₀H]; exact ⟨x₀, mem_connectedComponentIn hx₀, rfl⟩
  obtain ⟨N, hN3, q', hq'0, hq'N, hq'_ne, hq'_seg, hq'_noncol, hq'_last_noncol, hq'_avoid⟩ :=
    exists_perturbed_polygonal_loop hisom hd3 hx₀ hp₁_mem
  have hN : 0 < N := by omega
  let W := fixedSubspace ρ K
  let hh₀_norm := normalizer_mem_of_normal_subgroupOf hKH hnorm hh₀H
  let res₀ : W ≃ₗᵢ[ℝ] W := resIsometry hisom hh₀_norm
  have hres_q0 : res₀ (q' 0) = q' ⟨N, Nat.lt_succ_self N⟩ :=
    Subtype.ext (by rw [resIsometry_apply, hq'0, hq'N])
  have huv_not_opp :=
    inDir_ne_neg_edgeDir hisom hh₀_norm hN hN3 hres_q0 hq'_ne hq'_noncol hq'_last_noncol
  have hseg_regW : ∀ i : Fin N,
      segment ℝ (q' i.castSucc) (q' i.succ) ⊆ {w : W | w.1 ∉ singularSet ρ K} :=
    fun i ↦ (hq'_seg i).trans (connectedComponentIn_subset _ _)
  obtain ⟨δ, hδ_pos, hδ_lt_L, hδ_reg, hδ_seg, hδ_vtx⟩ :=
    exists_corner_radius hisom hN hq'_ne hseg_regW
  obtain ⟨hγ_zpow, hγ_cd, hγ_deriv, h_dich⟩ :=
    polyQuasiCurve_properties hN hq'_ne hres_q0 huv_not_opp hδ_pos hδ_lt_L
  let T₀ : ℝ := totalArcLen q'
  have hT₀_pos : 0 < T₀ := totalArcLen_pos hN hq'_ne
  let γ : ℝ → W := polyQuasiCurve hN res₀ q' δ
  have hγ_reg_Ico : ∀ t ∈ Set.Ico (-δ / 2) (T₀ - δ / 2),
      (γ t).1 ∈ fixedSubspaceSet ρ K \ singularSet ρ K := fun t ht ↦ by
    rcases h_dich t ht with ⟨j, _, _, hnorm_j⟩ | ⟨i, _, _, hseg_i⟩
    · exact hδ_reg j (q' j.castSucc) (left_mem_segment ℝ _ _) (γ t) hnorm_j.le
    · exact hδ_reg i (γ t) hseg_i (γ t) (by simp [hδ_pos.le])
  have hγ_reg_all : ∀ t : ℝ, (γ t).1 ∈ fixedSubspaceSet ρ K \ singularSet ρ K := fun t ↦ by
    obtain ⟨k, hk⟩ := exists_shift_mem_Ico (a := -δ / 2) hT₀_pos t
    let s : ℝ := t - k * T₀
    have hs_reg := hγ_reg_Ico s ⟨hk.1, by linarith [hk.2]⟩
    have hγ_eq : γ t = (res₀ ^ k) (γ s) := by
      have h := hγ_zpow k s; rwa [sub_add_cancel] at h
    have hact : (γ t).1 = ρ (h₀ ^ k) (γ s).1 :=
      (congrArg Subtype.val hγ_eq).trans (resIsometry_zpow hisom hh₀_norm k (γ s))
    have hnormK := (Subgroup.normalizer (K : Set Γ)).zpow_mem hh₀_norm k
    exact hact ▸ (rho_mem_reg_iff_of_mem_normalizer ρ hnormK (γ s).1).mpr hs_reg
  have hres₀_pow_m : res₀ ^ m = 1 := by
    ext w
    rw [show (res₀ ^ m) w = (res₀ ^ (m : ℤ)) w from rfl,
      resIsometry_zpow hisom hh₀_norm (m : ℤ) w, zpow_natCast]
    exact (mem_fixedSubspace_iff ρ K w.1).mp w.2 (h₀ ^ m) hh₀_pow_m
  let x : ℝ → V := fun t ↦ (γ t).1
  have hx_cd : ContDiff ℝ (⊤ : ℕ∞) x := (Submodule.subtypeL W).contDiff.comp hγ_cd
  have hx_per : Function.Periodic x (m * T₀) := fun t ↦ by
    dsimp only [x, γ]; have h1 := hγ_zpow (m : ℤ) t
    push_cast at h1; rw [h1, zpow_natCast, hres₀_pow_m]; rfl
  have hx_deriv : ∀ t : ℝ, deriv x t ≠ 0 := fun t ↦ by
    have hdiff : DifferentiableAt ℝ γ t := (hγ_cd.differentiable (by simp)) t
    have hcomp := (Submodule.subtypeL W).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
    change deriv (⇑(Submodule.subtypeL W) ∘ γ) t ≠ 0
    rw [hcomp.deriv]; exact fun h0 ↦ hγ_deriv t (Subtype.ext h0)
  have hx_shift_m : ∀ (k : ℤ) (t : ℝ), x (t + k * T₀) = ρ (h₀ ^ k) (x t) := fun k t ↦ by
    dsimp only [x, γ]; rw [hγ_zpow k t]; exact resIsometry_zpow hisom hh₀_norm k _
  have hx_avoid_all : ∀ (t₁ t₂ : ℝ) (g : Γ), x t₁ = ρ g (x t₂) →
      ∃ k₁ k₂ : ℤ, t₁ - k₁ * T₀ = t₂ - k₂ * T₀ ∧ (h₀ ^ k₁)⁻¹ * g * h₀ ^ k₂ ∈ K := by
    intro t₁ t₂ g heq
    obtain ⟨k₁, hk₁⟩ := exists_shift_mem_Ico (a := -δ / 2) hT₀_pos t₁
    obtain ⟨k₂, hk₂⟩ := exists_shift_mem_Ico (a := -δ / 2) hT₀_pos t₂
    let s₁ := t₁ - k₁ * T₀; let s₂ := t₂ - k₂ * T₀
    have h1 : x t₁ = ρ (h₀ ^ k₁) (x s₁) := by
      have hs := hx_shift_m k₁ s₁; rwa [sub_add_cancel] at hs
    have h2 : x t₂ = ρ (h₀ ^ k₂) (x s₂) := by
      have hs := hx_shift_m k₂ s₂; rwa [sub_add_cancel] at hs
    rw [h1, h2] at heq
    have h3 : (γ s₁).1 = ρ ((h₀ ^ k₁)⁻¹ * g * h₀ ^ k₂) (γ s₂).1 := by
      have h := congrArg (ρ (h₀ ^ k₁)⁻¹) heq
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h
      simpa [map_mul, mul_apply_eq_comp] using h
    obtain ⟨hs, hgK⟩ := polyQuasiCurve_avoid_base hisom hh₀_norm hh₀_not_K hx₀ hN hq'0
      hq'N hq'_ne huv_not_opp hq'_avoid hδ_pos hδ_lt_L hδ_seg hδ_vtx
      ⟨hk₁.1, by linarith [hk₁.2]⟩ ⟨hk₂.1, by linarith [hk₂.2]⟩ _ h3
    exact ⟨k₁, k₂, hs, hgK⟩
  have hx_inj : Set.InjOn x (Set.Ico 0 (m * T₀)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨k₁, k₂, hdiff, hkK⟩ := hx_avoid_all t₁ t₂ 1 (by simpa using heq)
    rw [mul_one] at hkK
    have hk_sub : h₀ ^ (k₂ - k₁) ∈ K := by
      simpa [← zpow_neg, ← zpow_add, sub_eq_add_neg, add_comm] using hkK
    have hk_abs : Int.natAbs (k₂ - k₁) < m := by
      have h1 : ((k₂ - k₁ : ℤ) : ℝ) * T₀ = t₂ - t₁ := by push_cast; linarith
      have h2 : |((k₂ - k₁ : ℤ) : ℝ)| * T₀ < m * T₀ := by
        rw [← abs_of_pos hT₀_pos, ← abs_mul, h1, abs_of_pos hT₀_pos, abs_lt]
        exact ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
      have h4 : (Int.natAbs (k₂ - k₁) : ℝ) < m := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact lt_of_mul_lt_mul_right h2 hT₀_pos.le
      exact_mod_cast h4
    have hk_eq0 : k₂ - k₁ = 0 := by
      by_contra hne
      have hpow_nat : h₀ ^ Int.natAbs (k₂ - k₁) ∈ K := by
        rcases Int.natAbs_eq (k₂ - k₁) with h | h
        · rw [h, zpow_natCast] at hk_sub; exact hk_sub
        · rw [h, zpow_neg, zpow_natCast] at hk_sub; simpa using K.inv_mem hk_sub
      exact hh₀_pow_lt _ (Int.natAbs_pos.mpr hne) hk_abs hpow_nat
    have hk12 : k₁ = k₂ := (sub_eq_zero.mp hk_eq0).symm
    subst hk12; linarith
  refine ⟨m * T₀, x, by positivity, hx_cd, hx_per, hx_deriv, hx_inj, hγ_reg_all,
    fun h hh ↦ ?_, fun γ' hγ' ↦ ?_⟩
  · obtain ⟨j, _, k₀, hk₀K, rfl⟩ := hrep h hh
    refine ⟨j * T₀, fun t ↦ ?_⟩
    have hx_fix : ρ k₀ (x t) = x t := (mem_fixedSubspace_iff ρ K _).mp (γ t).2 k₀ hk₀K
    rw [map_mul, mul_apply_eq_comp, hx_fix]
    have h1 := hx_shift_m (j : ℤ) t
    push_cast at h1; rw [zpow_natCast] at h1; exact h1.symm
  · rw [Set.disjoint_left]
    rintro z ⟨_, ⟨t₁, rfl⟩, rfl⟩ ⟨t₂, ht₂⟩
    obtain ⟨k₁, k₂, _, hkK⟩ := hx_avoid_all t₂ t₁ γ' ht₂
    apply hγ'
    have hmul : h₀ ^ k₁ * ((h₀ ^ k₁)⁻¹ * γ' * h₀ ^ k₂) * (h₀ ^ k₂)⁻¹ = γ' := by group
    rw [← hmul]
    exact H.mul_mem (H.mul_mem (H.zpow_mem hh₀H k₁) (hKH hkK)) (H.inv_mem (H.zpow_mem hh₀H k₂))

end DimGeThreeCurve

section HKTheorem

/-- Existence of an $H$-equivariant smooth ($C^\infty$) periodic embedded curve in the regular
locus $\mathrm{Fix}(K) \setminus L_K$ avoiding all $\Gamma \setminus H$-translates, under
`HKConditions ρ K H`. -/
theorem exists_equivariant_periodic_curve {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} {K H : Subgroup Γ} (hHK : HKConditions ρ K H) :
    ∃ (T₀ : ℝ) (x : ℝ → V),
      0 < T₀ ∧ ContDiff ℝ (⊤ : ℕ∞) x ∧ Function.Periodic x T₀ ∧
        (∀ t : ℝ, deriv x t ≠ 0) ∧ Set.InjOn x (Set.Ico 0 T₀) ∧
        (∀ t : ℝ, x t ∈ fixedSubspaceSet ρ K \ singularSet ρ K) ∧
        (∀ h ∈ H, ∃ θ : ℝ, ∀ t : ℝ, ρ h (x t) = x (t + θ)) ∧
        ∀ γ : Γ, γ ∉ H → Disjoint (ρ γ '' Set.range x) (Set.range x) := by
  obtain ⟨m⟩ := exists_equivariantInnerSpace ρ
  have hm_HK : HKConditions m.rep K H := (m.hkConditions_iff K H).mp hHK
  rcases (hkConditions_iff m.rep K H).mp hm_HK with
    ⟨hKH, ⟨hnorm, hcyc⟩, _, hdim, hdim2, x₀, hx₀, hx₀H⟩
  obtain ⟨T₀, y, hT₀, hy_cd, hy_per, hy_deriv, hy_inj, hy_reg, hy_H, hy_notH⟩ :
      ∃ (T₀ : ℝ) (y : ℝ → m.Carrier),
        0 < T₀ ∧ ContDiff ℝ (⊤ : ℕ∞) y ∧ Function.Periodic y T₀ ∧
          (∀ t : ℝ, deriv y t ≠ 0) ∧ Set.InjOn y (Set.Ico 0 T₀) ∧
          (∀ t : ℝ, y t ∈ fixedSubspaceSet m.rep K \ singularSet m.rep K) ∧
          (∀ h ∈ H, ∃ θ : ℝ, ∀ t : ℝ, m.rep h (y t) = y (t + θ)) ∧
          ∀ γ : Γ, γ ∉ H → Disjoint (m.rep γ '' Set.range y) (Set.range y) := by
    by_cases hHK_eq : H = K
    · exact exists_equivariant_periodic_curve_eq m.isometry hHK_eq hdim hx₀
    · by_cases hd2 : Module.finrank ℝ (fixedSubspace m.rep K) = 2
      · have hH_norm : H = Subgroup.normalizer (K : Set Γ) := (hdim2 hd2).resolve_left hHK_eq
        exact exists_equivariant_periodic_curve_dim_two m.isometry hKH hnorm hcyc hHK_eq
          hd2 hH_norm hx₀ hx₀H
      · have hd3 : 3 ≤ Module.finrank ℝ (fixedSubspace m.rep K) := by omega
        exact curve_case_dim_ge_three_H_ne_K m.isometry hKH hnorm hcyc hHK_eq hd3 hx₀ hx₀H
  let x : ℝ → V := fun t ↦ m.equiv.symm (y t)
  have hx_cd : ContDiff ℝ (⊤ : ℕ∞) x := m.equiv.symm.toContinuousLinearMap.contDiff.comp hy_cd
  have hy_diff := hy_cd.differentiable (by simp)
  refine ⟨T₀, x, hT₀, hx_cd, fun t ↦ by simp [x, hy_per t], fun t ↦ ?_,
    fun _ ht₁ _ ht₂ h ↦ hy_inj ht₁ ht₂ (m.equiv.symm.injective h),
    fun t ↦ ?_, fun h hh ↦ ?_, fun γ hγ ↦ ?_⟩
  · have hc := (m.equiv.symm.hasFDerivAt.comp_hasDerivAt t (hy_diff t).hasDerivAt).deriv
    change deriv (⇑m.equiv.symm ∘ y) t ≠ 0
    rw [hc]; exact fun h0 ↦ hy_deriv t (m.equiv.symm.injective (by simpa using h0))
  · have h_mem := hy_reg t
    rw [Set.mem_sdiff, mem_fixedSubspaceSet_iff, mem_singularSet_iff] at h_mem ⊢
    have heq_act : ∀ g : Γ, ρ g (x t) = m.equiv.symm (m.rep g (y t)) := fun g ↦ by
      apply m.equiv.injective; simp [x, m.equiv_apply]
    refine ⟨fun k hk ↦ ?_, fun ⟨_, g, hgK, hgx⟩ ↦ h_mem.2 ⟨h_mem.1, g, hgK, ?_⟩⟩
    · rw [heq_act k, h_mem.1 k hk]
    · apply m.equiv.symm.injective; rw [← heq_act g]; exact hgx
  · obtain ⟨θ, hθ⟩ := hy_H h hh
    refine ⟨θ, fun t ↦ ?_⟩
    apply m.equiv.injective; simp [x, m.equiv_apply, hθ t]
  · rw [Set.disjoint_left]
    rintro z ⟨_, ⟨t₁, rfl⟩, rfl⟩ ⟨t₂, ht₂⟩
    have h_act : m.equiv.symm (m.rep γ (y t₁)) = ρ γ (m.equiv.symm (y t₁)) := by
      apply m.equiv.injective; simp [m.equiv_apply]
    have hy12 : m.rep γ (y t₁) = y t₂ := m.equiv.symm.injective (h_act.trans ht₂.symm)
    exact Set.disjoint_left.mp (hy_notH γ hγ) ⟨y t₁, ⟨t₁, rfl⟩, rfl⟩ ⟨t₂, hy12.symm⟩

/-- Sufficiency direction of the $H/K$ theorem: if `HKConditions ρ K H` holds over a
finite-dimensional real normed vector space with finite symmetry group `Γ`, then there exists a
smooth ($C^\infty$) `ρ`-equivariant vector field admitting a non-constant periodic solution with
spatial symmetry `K` and spatio-temporal symmetry `H`. -/
theorem hkConditions_sufficient_smooth {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} {K H : Subgroup Γ} (hHK : HKConditions ρ K H) :
    HasEquivariantPeriodicSolution ρ K H := by
  obtain ⟨T₀, x, hT₀, hx_cd, hx_per, hx_deriv, hx_inj, hx_reg, hx_H, hx_notH⟩ :=
    exists_equivariant_periodic_curve hHK
  obtain ⟨f, hf_cd, _, hf_eq, hf_xt⟩ :=
    exists_equivariant_tangent_extension hT₀ hx_cd hx_per hx_deriv hx_inj hx_H hx_notH
  have hx_diff := hx_cd.differentiable (by simp)
  have hx_nonconst : ¬ ∀ t : ℝ, x t = x 0 := by
    intro hconst
    have hd0 : deriv x 0 = 0 := by rw [show x = fun _ ↦ x 0 from funext hconst]; simp
    exact hx_deriv 0 hd0
  have hsol : IsPeriodicODESol f x T₀ :=
    (isPeriodicODESol_iff f x T₀).mpr
      ⟨hT₀, fun t ↦ by rw [hf_xt t]; exact (hx_diff t).hasDerivAt, hx_per, hx_nonconst⟩
  have hK : spatialSymmetry ρ x = K := by
    ext γ; rw [mem_spatialSymmetry_iff]; constructor
    · intro hfix; by_contra hgK
      exact (hx_reg 0).2 ((mem_singularSet_iff ρ K _).mpr
        ⟨(mem_fixedSubspaceSet_iff ρ K _).mp (hx_reg 0).1, γ, hgK, hfix 0⟩)
    · intro hγ t; exact (mem_fixedSubspaceSet_iff ρ K _).mp (hx_reg t).1 γ hγ
  have hH : spatioTemporalSymmetry ρ x = H := by
    ext γ; rw [mem_spatioTemporalSymmetry_iff]; constructor
    · rintro ⟨θ, hθ⟩; by_contra hgH
      exact Set.disjoint_left.mp (hx_notH γ hgH)
        ⟨x 0, ⟨0, rfl⟩, rfl⟩ ⟨0 + θ, (hθ 0).symm⟩
    · exact fun hγ ↦ hx_H γ hγ
  exact (hasEquivariantPeriodicSolution_iff ρ K H).mpr ⟨f, x, T₀, hf_cd, hf_eq, hsol, hK, hH⟩

/-- Locally Lipschitz sufficiency direction of the $H/K$ theorem: immediate consequence of
`hkConditions_sufficient_smooth`. -/
theorem hkConditions_sufficient_locLip {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} {K H : Subgroup Γ} (hHK : HKConditions ρ K H) :
    HasLocLipEquivariantPeriodicSolution ρ K H :=
  (hkConditions_sufficient_smooth hHK).toLocLip

/-- **Golubitsky--Stewart $H/K$ theorem** (smooth formulation): for a finite group `Γ` acting
linearly via `ρ` on a finite-dimensional real normed space `V` and subgroups `K H : Subgroup Γ`,
there exists a $C^\infty$ `ρ`-equivariant autonomous vector field admitting a non-constant
periodic solution with spatial symmetry `K` and spatio-temporal symmetry `H` if and only if
`HKConditions ρ K H` holds. -/
theorem hasEquivariantPeriodicSolution_iff_hkConditions {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ Γ V) (K H : Subgroup Γ) :
    HasEquivariantPeriodicSolution ρ K H ↔ HKConditions ρ K H :=
  ⟨HasEquivariantPeriodicSolution.hkConditions, hkConditions_sufficient_smooth⟩

/-- **Golubitsky--Stewart $H/K$ theorem** (locally Lipschitz formulation): for a finite group
`Γ` acting linearly via `ρ` on a finite-dimensional real normed space `V` and subgroups
`K H : Subgroup Γ`, there exists a locally Lipschitz `ρ`-equivariant autonomous vector field
admitting a non-constant periodic solution with spatial symmetry `K` and spatio-temporal symmetry
`H` if and only if `HKConditions ρ K H` holds. -/
theorem hasLocLipEquivariantPeriodicSolution_iff_hkConditions {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ Γ V) (K H : Subgroup Γ) :
    HasLocLipEquivariantPeriodicSolution ρ K H ↔ HKConditions ρ K H :=
  ⟨HasLocLipEquivariantPeriodicSolution.hkConditions, hkConditions_sufficient_locLip⟩

end HKTheorem

end PaperLib.Dynamics
