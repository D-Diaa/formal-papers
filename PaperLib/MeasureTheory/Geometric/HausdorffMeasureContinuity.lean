module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Connected.Clopen

/-!
# Continuity of Lebesgue Measure with Respect to Hausdorff Distance

This module proves that $d$-dimensional Lebesgue measure is continuous on compact subsets of
$\mathbb{R}^d$ ($d > 0$) and $\mathbb{C}$ under simultaneous convergence of the sets and their
frontiers in Hausdorff distance, provided the limit set has a frontier of Hausdorff dimension
strictly less than the ambient dimension.

Because Mathlib's `Metric.hausdorffDist` assigns `hausdorffDist s ∅ = 0` to arbitrary sets `s`,
the primary theorems are stated using the true extended Hausdorff metric `Metric.hausdorffEDist`,
and complementary `Metric.hausdorffDist` theorems are derived under explicit nonemptiness
hypotheses on the limit and approximating sets.

## Main declarations

- `MeasureTheory.volume_frontier_eq_zero_of_dimH_lt`: any subset of
  `EuclideanSpace ℝ (Fin d)` with Hausdorff dimension strictly less than `d` has Lebesgue
  measure zero.
- `MeasureTheory.tendsto_volume_symmDiff_zero_of_tendsto_hausdorffEDist`,
  `MeasureTheory.tendsto_volume_real_of_tendsto_hausdorffEDist`: convergence of symmetric
  difference volume to zero and convergence of `volume.real` under `Metric.hausdorffEDist`
  convergence of compact sets and their frontiers.
- `MeasureTheory.tendsto_volume_symmDiff_zero_of_tendsto_hausdorffDist`,
  `MeasureTheory.tendsto_volume_real_of_tendsto_hausdorffDist`: analogous `Metric.hausdorffDist`
  continuity theorems under explicit nonemptiness hypotheses.
- `Complex.tendsto_volume_symmDiff_zero_of_tendsto_hausdorffEDist`,
  `Complex.tendsto_volume_real_of_tendsto_hausdorffEDist`,
  `Complex.tendsto_volume_symmDiff_zero_of_tendsto_hausdorffDist`,
  `Complex.tendsto_volume_real_of_tendsto_hausdorffDist`: specializations to the complex plane
  `ℂ` via the orthonormal basis `Complex.orthonormalBasisOneI`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- Any subset of `EuclideanSpace ℝ (Fin d)` whose Hausdorff dimension is strictly less than
`d` has zero Lebesgue measure. -/
theorem volume_frontier_eq_zero_of_dimH_lt {d : ℕ}
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : dimH s < (d : ℝ≥0∞)) :
    volume s = 0 := by
  have h0 : μH[(d : ℝ≥0)] s = 0 := hausdorffMeasure_of_dimH_lt (by simpa using hs)
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d,
    Measure.euclideanHausdorffMeasure_def]
  simpa using Or.inr h0

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : 0 < d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ ?_⟩⟩
  have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h
  simp at h0

private lemma nonempty_frontier_of_isCompact {d : ℕ} (hd : 0 < d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hK_ne : K.Nonempty) :
    (frontier K).Nonempty := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  exact nonempty_frontier_iff.mpr ⟨hK_ne, hK.ne_univ⟩

private lemma isCompact_frontier {α : Type*} [TopologicalSpace α] [T2Space α] {s : Set α}
    (hs : IsCompact s) : IsCompact (frontier s) :=
  hs.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans hs.isClosed.closure_subset)

private lemma infEDist_frontier_le_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hK_ne : K.Nonempty) {x : E} (hx : x ∉ K) :
    Metric.infEDist x (frontier K) ≤ Metric.infEDist x K := by
  obtain ⟨y, hyK, hy_eq⟩ := hK.exists_infEDist_eq_edist hK_ne x
  have hxy : x ≠ y := fun h ↦ hx (h ▸ hyK)
  have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
  let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let p : ℕ → E := fun n ↦ (1 - t n) • x + t n • y
  have hp_notMem : ∀ n : ℕ, p n ∈ Kᶜ := by
    intro n hpK
    have ht_nonneg : 0 ≤ t n := by
      dsimp [t]
      have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      linarith
    have ht_lt_one : t n < 1 := by
      dsimp [t]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hdiff : p n - x = t n • (y - x) := by
      dsimp [p]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hdist_p : dist x (p n) = t n * dist x y := by
      rw [dist_eq_norm', hdiff, norm_smul, Real.norm_of_nonneg ht_nonneg, dist_eq_norm']
    have hdist_lt : dist x (p n) < dist x y := by
      rw [hdist_p]
      nlinarith
    have hed_lt : edist x (p n) < edist x y := by
      rwa [edist_dist, edist_dist, ENNReal.ofReal_lt_ofReal_iff hdist_pos]
    exact hed_lt.not_ge (hy_eq ▸ Metric.infEDist_le_edist_of_mem hpK)
  have ht_tend : Tendsto t atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [t] using tendsto_const_nhds.sub hinv
  have hp_tend : Tendsto p atTop (𝓝 y) := by
    have hlim : Tendsto p atTop (𝓝 ((1 - (1 : ℝ)) • x + (1 : ℝ) • y)) :=
      ((tendsto_const_nhds.sub ht_tend).smul tendsto_const_nhds).add
        (ht_tend.smul tendsto_const_nhds)
    simpa using hlim
  have hy_compl : y ∈ closure Kᶜ := mem_closure_of_tendsto hp_tend (Eventually.of_forall hp_notMem)
  have hy_front : y ∈ frontier K := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hyK, hy_compl⟩
  exact (Metric.infEDist_le_edist_of_mem hy_front).trans hy_eq.symm.le

/-- If a sequence of compact sets `(K_n)` converges in extended Hausdorff distance to a compact
set `K ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`) whose frontier has Hausdorff dimension strictly less
than `d`, and the frontiers `frontier (K_n)` converge in extended Hausdorff distance to
`frontier K`, then the Lebesgue measure of the symmetric difference `symmDiff (K_n n) K`
converges to `0`. -/
theorem tendsto_volume_symmDiff_zero_of_tendsto_hausdorffEDist {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hK_dim : dimH (frontier K) < (d : ℝ≥0∞))
    {K_n : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hK_n : ∀ n, IsCompact (K_n n))
    (h_haus : Tendsto (fun n ↦ Metric.hausdorffEDist (K_n n) K) atTop (𝓝 0))
    (h_front : Tendsto (fun n ↦ Metric.hausdorffEDist (frontier (K_n n)) (frontier K))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume (symmDiff (K_n n) K)) atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    filter_upwards [h_haus.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hKn_empty : K_n n = ∅ := by
      by_contra hne
      have hne' : (K_n n).Nonempty := nonempty_iff_ne_empty.mpr hne
      rw [Metric.hausdorffEDist_empty hne'] at hn
      exact not_lt_of_ge le_top hn
    simp [hKn_empty]
  · refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    have hfront_vol : volume (frontier K) = 0 :=
      volume_frontier_eq_zero_of_dimH_lt (frontier K) hK_dim
    obtain ⟨U, hKU, hU_open, hU_vol⟩ :=
      Set.exists_isOpen_lt_of_lt (frontier K) ε (hfront_vol.symm ▸ hε)
    have hfront_c : IsCompact (frontier K) := isCompact_frontier hK
    have hdisj : Disjoint (frontier K) Uᶜ := disjoint_compl_right.mono_left hKU
    obtain ⟨r, hr_pos, hr_dist⟩ :=
      Metric.exists_pos_forall_lt_edist hfront_c hU_open.isClosed_compl hdisj
    have hmem_U : ∀ {z : EuclideanSpace ℝ (Fin d)},
        Metric.infEDist z (frontier K) < (r : ℝ≥0∞) → z ∈ U := by
      intro z hz
      by_contra hzU
      have hr_le : (r : ℝ≥0∞) ≤ Metric.infEDist z (frontier K) := by
        rw [Metric.le_infEDist]
        intro w hw
        exact (hr_dist w hw z hzU).le.trans_eq (edist_comm w z)
      exact hr_le.not_gt hz
    let δ : ℝ≥0∞ := (r : ℝ≥0∞) / 2
    have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hr_pos.ne') (by norm_num)
    have hδ_lt_top : δ < ⊤ :=
      ENNReal.div_lt_top ENNReal.coe_ne_top (by norm_num)
    have hδ_add : δ + δ = (r : ℝ≥0∞) := ENNReal.add_halves (r : ℝ≥0∞)
    have hδ_le_r : δ ≤ (r : ℝ≥0∞) := ENNReal.half_le_self
    filter_upwards [h_haus.eventually (gt_mem_nhds hδ_pos),
      h_front.eventually (gt_mem_nhds hδ_pos)] with n hn_haus hn_front
    have hKn_ne : (K_n n).Nonempty := by
      have hfin : Metric.hausdorffEDist K (K_n n) ≠ ⊤ := by
        rw [Metric.hausdorffEDist_comm]
        exact (hn_haus.trans hδ_lt_top).ne
      exact Metric.nonempty_of_hausdorffEDist_ne_top hK_ne hfin
    have hsub : symmDiff (K_n n) K ⊆ U := by
      intro x hx
      rcases hx with ⟨hxKn, hxK⟩ | ⟨hxK, hxKn⟩
      · refine hmem_U ?_
        calc Metric.infEDist x (frontier K)
            ≤ Metric.infEDist x K := infEDist_frontier_le_of_notMem hK hK_ne hxK
          _ ≤ Metric.hausdorffEDist (K_n n) K := Metric.infEDist_le_hausdorffEDist_of_mem hxKn
          _ < δ := hn_haus
          _ ≤ (r : ℝ≥0∞) := hδ_le_r
      · refine hmem_U ?_
        have h1 : Metric.infEDist x (frontier (K_n n)) < δ := by
          calc Metric.infEDist x (frontier (K_n n))
              ≤ Metric.infEDist x (K_n n) :=
                infEDist_frontier_le_of_notMem (hK_n n) hKn_ne hxKn
            _ ≤ Metric.hausdorffEDist K (K_n n) := Metric.infEDist_le_hausdorffEDist_of_mem hxK
            _ = Metric.hausdorffEDist (K_n n) K := Metric.hausdorffEDist_comm
            _ < δ := hn_haus
        calc Metric.infEDist x (frontier K)
            ≤ Metric.infEDist x (frontier (K_n n)) +
                Metric.hausdorffEDist (frontier (K_n n)) (frontier K) :=
              Metric.infEDist_le_infEDist_add_hausdorffEDist
          _ < δ + δ := ENNReal.add_lt_add h1 hn_front
          _ = (r : ℝ≥0∞) := hδ_add
    exact (measure_mono hsub).trans hU_vol.le

/-- Under the hypotheses of `MeasureTheory.tendsto_volume_symmDiff_zero_of_tendsto_hausdorffEDist`,
the real Lebesgue measure `volume.real (K_n n)` converges to `volume.real K`. -/
theorem tendsto_volume_real_of_tendsto_hausdorffEDist {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hK_dim : dimH (frontier K) < (d : ℝ≥0∞))
    {K_n : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hK_n : ∀ n, IsCompact (K_n n))
    (h_haus : Tendsto (fun n ↦ Metric.hausdorffEDist (K_n n) K) atTop (𝓝 0))
    (h_front : Tendsto (fun n ↦ Metric.hausdorffEDist (frontier (K_n n)) (frontier K))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume.real (K_n n)) atTop (𝓝 (volume.real K)) := by
  have hsymm := tendsto_volume_symmDiff_zero_of_tendsto_hausdorffEDist hK hK_dim hK_n
    h_haus h_front
  have hreal : Tendsto (fun n ↦ volume.real (symmDiff (K_n n) K)) atTop (𝓝 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsymm
  have hbound : ∀ n : ℕ, |volume.real (K_n n) - volume.real K| ≤
      volume.real (symmDiff (K_n n) K) := fun n ↦
    abs_measureReal_sub_le_measureReal_symmDiff' (hK_n n).measurableSet.nullMeasurableSet
      hK.measurableSet.nullMeasurableSet (hK_n n).measure_lt_top.ne hK.measure_lt_top.ne
  have habs : Tendsto (fun n ↦ |volume.real (K_n n) - volume.real K|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
      (fun n ↦ abs_nonneg _) hbound
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

private lemma tendsto_hausdorffEDist_of_tendsto_hausdorffDist {α : Type*} [MetricSpace α]
    {A : ℕ → Set α} {B : Set α}
    (hA_ne : ∀ n, (A n).Nonempty) (hA_bdd : ∀ n, Bornology.IsBounded (A n))
    (hB_ne : B.Nonempty) (hB_bdd : Bornology.IsBounded B)
    (h_dist : Tendsto (fun n ↦ Metric.hausdorffDist (A n) B) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.hausdorffEDist (A n) B) atTop (𝓝 0) := by
  have heq : (fun n ↦ Metric.hausdorffEDist (A n) B) =
      fun n ↦ ENNReal.ofReal (Metric.hausdorffDist (A n) B) := by
    ext n
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hA_ne n) hB_ne
      (hA_bdd n) hB_bdd
    rw [Metric.hausdorffDist, ENNReal.ofReal_toReal hfin]
  rw [heq]
  simpa [ENNReal.ofReal_zero, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 0).comp h_dist

/-- Convergence of symmetric difference Lebesgue measure to `0` under `Metric.hausdorffDist`
convergence of nonempty compact sets and their frontiers in `EuclideanSpace ℝ (Fin d)`. -/
theorem tendsto_volume_symmDiff_zero_of_tendsto_hausdorffDist {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hK_dim : dimH (frontier K) < (d : ℝ≥0∞))
    {K_n : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hK_n : ∀ n, IsCompact (K_n n))
    (hK_n_ne : ∀ n, (K_n n).Nonempty)
    (h_haus : Tendsto (fun n ↦ Metric.hausdorffDist (K_n n) K) atTop (𝓝 0))
    (h_front : Tendsto (fun n ↦ Metric.hausdorffDist (frontier (K_n n)) (frontier K))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume (symmDiff (K_n n) K)) atTop (𝓝 0) := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hK_dim
  have h_haus_e : Tendsto (fun n ↦ Metric.hausdorffEDist (K_n n) K) atTop (𝓝 0) :=
    tendsto_hausdorffEDist_of_tendsto_hausdorffDist hK_n_ne (fun n ↦ (hK_n n).isBounded)
      hK_ne hK.isBounded h_haus
  have h_front_e :
      Tendsto (fun n ↦ Metric.hausdorffEDist (frontier (K_n n)) (frontier K)) atTop (𝓝 0) :=
    tendsto_hausdorffEDist_of_tendsto_hausdorffDist
      (fun n ↦ nonempty_frontier_of_isCompact hd (hK_n n) (hK_n_ne n))
      (fun n ↦ (isCompact_frontier (hK_n n)).isBounded)
      (nonempty_frontier_of_isCompact hd hK hK_ne)
      (isCompact_frontier hK).isBounded
      h_front
  exact tendsto_volume_symmDiff_zero_of_tendsto_hausdorffEDist hK hK_dim hK_n h_haus_e h_front_e

/-- Continuity of real Lebesgue measure `volume.real` under `Metric.hausdorffDist` convergence
of nonempty compact sets and their frontiers in `EuclideanSpace ℝ (Fin d)`. -/
theorem tendsto_volume_real_of_tendsto_hausdorffDist {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hK_dim : dimH (frontier K) < (d : ℝ≥0∞))
    {K_n : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hK_n : ∀ n, IsCompact (K_n n))
    (hK_n_ne : ∀ n, (K_n n).Nonempty)
    (h_haus : Tendsto (fun n ↦ Metric.hausdorffDist (K_n n) K) atTop (𝓝 0))
    (h_front : Tendsto (fun n ↦ Metric.hausdorffDist (frontier (K_n n)) (frontier K))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume.real (K_n n)) atTop (𝓝 (volume.real K)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hK_dim
  have h_haus_e : Tendsto (fun n ↦ Metric.hausdorffEDist (K_n n) K) atTop (𝓝 0) :=
    tendsto_hausdorffEDist_of_tendsto_hausdorffDist hK_n_ne (fun n ↦ (hK_n n).isBounded)
      hK_ne hK.isBounded h_haus
  have h_front_e :
      Tendsto (fun n ↦ Metric.hausdorffEDist (frontier (K_n n)) (frontier K)) atTop (𝓝 0) :=
    tendsto_hausdorffEDist_of_tendsto_hausdorffDist
      (fun n ↦ nonempty_frontier_of_isCompact hd (hK_n n) (hK_n_ne n))
      (fun n ↦ (isCompact_frontier (hK_n n)).isBounded)
      (nonempty_frontier_of_isCompact hd hK hK_ne)
      (isCompact_frontier hK).isBounded
      h_front
  exact tendsto_volume_real_of_tendsto_hausdorffEDist hK hK_dim hK_n h_haus_e h_front_e

end MeasureTheory

namespace Complex

private noncomputable def toEuclidean : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

private lemma frontier_image_toEuclidean (s : Set ℂ) :
    frontier (toEuclidean '' s) = toEuclidean '' frontier s := by
  simpa [toEuclidean, LinearIsometryEquiv.coe_toHomeomorph] using
    (toEuclidean.toHomeomorph.image_frontier s).symm

private lemma volume_image_toEuclidean (s : Set ℂ) :
    volume (toEuclidean '' s) = volume s := by
  have hmp : MeasurePreserving Complex.orthonormalBasisOneI.measurableEquiv volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_measurableEquiv
  have hpre : toEuclidean '' s =
      Complex.orthonormalBasisOneI.measurableEquiv.symm ⁻¹' s :=
    toEuclidean.toEquiv.image_eq_preimage_symm s
  rw [hpre]
  exact hmp.symm.measure_preimage_equiv s

private lemma volume_real_image_toEuclidean (s : Set ℂ) :
    volume.real (toEuclidean '' s) = volume.real s := by
  simp [Measure.real, volume_image_toEuclidean]

/-- Specialization of `MeasureTheory.tendsto_volume_symmDiff_zero_of_tendsto_hausdorffEDist`
to compact subsets of `ℂ`. -/
theorem tendsto_volume_symmDiff_zero_of_tendsto_hausdorffEDist
    {K : Set ℂ} (hK : IsCompact K) (hK_dim : dimH (frontier K) < 2)
    {K_n : ℕ → Set ℂ} (hK_n : ∀ n, IsCompact (K_n n))
    (h_haus : Tendsto (fun n ↦ Metric.hausdorffEDist (K_n n) K) atTop (𝓝 0))
    (h_front : Tendsto (fun n ↦ Metric.hausdorffEDist (frontier (K_n n)) (frontier K))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume (symmDiff (K_n n) K)) atTop (𝓝 0) := by
  have hres := MeasureTheory.tendsto_volume_symmDiff_zero_of_tendsto_hausdorffEDist (d := 2)
    (K := toEuclidean '' K) (hK.image toEuclidean.continuous)
    (by
      rw [frontier_image_toEuclidean, toEuclidean.isometry.dimH_image]
      exact hK_dim)
    (K_n := fun n ↦ toEuclidean '' K_n n) (fun n ↦ (hK_n n).image toEuclidean.continuous)
    (by
      simpa only [Metric.hausdorffEDist_image toEuclidean.isometry] using h_haus)
    (by
      simpa only [frontier_image_toEuclidean,
        Metric.hausdorffEDist_image toEuclidean.isometry] using h_front)
  have heq : (fun n ↦ volume (symmDiff (toEuclidean '' K_n n) (toEuclidean '' K))) =
      fun n ↦ volume (symmDiff (K_n n) K) := by
    ext n
    rw [← Set.image_symmDiff toEuclidean.injective, volume_image_toEuclidean]
  exact heq ▸ hres

/-- Specialization of `MeasureTheory.tendsto_volume_real_of_tendsto_hausdorffEDist`
to compact subsets of `ℂ`. -/
theorem tendsto_volume_real_of_tendsto_hausdorffEDist
    {K : Set ℂ} (hK : IsCompact K) (hK_dim : dimH (frontier K) < 2)
    {K_n : ℕ → Set ℂ} (hK_n : ∀ n, IsCompact (K_n n))
    (h_haus : Tendsto (fun n ↦ Metric.hausdorffEDist (K_n n) K) atTop (𝓝 0))
    (h_front : Tendsto (fun n ↦ Metric.hausdorffEDist (frontier (K_n n)) (frontier K))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume.real (K_n n)) atTop (𝓝 (volume.real K)) := by
  have hres := MeasureTheory.tendsto_volume_real_of_tendsto_hausdorffEDist (d := 2)
    (K := toEuclidean '' K) (hK.image toEuclidean.continuous)
    (by
      rw [frontier_image_toEuclidean, toEuclidean.isometry.dimH_image]
      exact hK_dim)
    (K_n := fun n ↦ toEuclidean '' K_n n) (fun n ↦ (hK_n n).image toEuclidean.continuous)
    (by
      simpa only [Metric.hausdorffEDist_image toEuclidean.isometry] using h_haus)
    (by
      simpa only [frontier_image_toEuclidean,
        Metric.hausdorffEDist_image toEuclidean.isometry] using h_front)
  simpa only [volume_real_image_toEuclidean] using hres

/-- Specialization of `MeasureTheory.tendsto_volume_symmDiff_zero_of_tendsto_hausdorffDist`
to nonempty compact subsets of `ℂ`. -/
theorem tendsto_volume_symmDiff_zero_of_tendsto_hausdorffDist
    {K : Set ℂ} (hK : IsCompact K) (hK_ne : K.Nonempty) (hK_dim : dimH (frontier K) < 2)
    {K_n : ℕ → Set ℂ} (hK_n : ∀ n, IsCompact (K_n n)) (hK_n_ne : ∀ n, (K_n n).Nonempty)
    (h_haus : Tendsto (fun n ↦ Metric.hausdorffDist (K_n n) K) atTop (𝓝 0))
    (h_front : Tendsto (fun n ↦ Metric.hausdorffDist (frontier (K_n n)) (frontier K))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume (symmDiff (K_n n) K)) atTop (𝓝 0) := by
  have hres := MeasureTheory.tendsto_volume_symmDiff_zero_of_tendsto_hausdorffDist (d := 2)
    (K := toEuclidean '' K) (hK.image toEuclidean.continuous)
    (hK_ne.image _)
    (by
      rw [frontier_image_toEuclidean, toEuclidean.isometry.dimH_image]
      exact hK_dim)
    (K_n := fun n ↦ toEuclidean '' K_n n) (fun n ↦ (hK_n n).image toEuclidean.continuous)
    (fun n ↦ (hK_n_ne n).image _)
    (by
      simpa only [Metric.hausdorffDist_image toEuclidean.isometry] using h_haus)
    (by
      simpa only [frontier_image_toEuclidean,
        Metric.hausdorffDist_image toEuclidean.isometry] using h_front)
  have heq : (fun n ↦ volume (symmDiff (toEuclidean '' K_n n) (toEuclidean '' K))) =
      fun n ↦ volume (symmDiff (K_n n) K) := by
    ext n
    rw [← Set.image_symmDiff toEuclidean.injective, volume_image_toEuclidean]
  exact heq ▸ hres

/-- Specialization of `MeasureTheory.tendsto_volume_real_of_tendsto_hausdorffDist`
to nonempty compact subsets of `ℂ`. -/
theorem tendsto_volume_real_of_tendsto_hausdorffDist
    {K : Set ℂ} (hK : IsCompact K) (hK_ne : K.Nonempty) (hK_dim : dimH (frontier K) < 2)
    {K_n : ℕ → Set ℂ} (hK_n : ∀ n, IsCompact (K_n n)) (hK_n_ne : ∀ n, (K_n n).Nonempty)
    (h_haus : Tendsto (fun n ↦ Metric.hausdorffDist (K_n n) K) atTop (𝓝 0))
    (h_front : Tendsto (fun n ↦ Metric.hausdorffDist (frontier (K_n n)) (frontier K))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume.real (K_n n)) atTop (𝓝 (volume.real K)) := by
  have hres := MeasureTheory.tendsto_volume_real_of_tendsto_hausdorffDist (d := 2)
    (K := toEuclidean '' K) (hK.image toEuclidean.continuous)
    (hK_ne.image _)
    (by
      rw [frontier_image_toEuclidean, toEuclidean.isometry.dimH_image]
      exact hK_dim)
    (K_n := fun n ↦ toEuclidean '' K_n n) (fun n ↦ (hK_n n).image toEuclidean.continuous)
    (fun n ↦ (hK_n_ne n).image _)
    (by
      simpa only [Metric.hausdorffDist_image toEuclidean.isometry] using h_haus)
    (by
      simpa only [frontier_image_toEuclidean,
        Metric.hausdorffDist_image toEuclidean.isometry] using h_front)
  simpa only [volume_real_image_toEuclidean] using hres

end Complex
