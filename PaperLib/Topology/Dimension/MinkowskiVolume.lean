module

public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import PaperLib.Topology.MetricSpace.SeparatedSet
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Euclidean Minkowski Volume, Thickening Bounds, and Box-Counting Dimension

This module develops Euclidean $\delta$-thickening geometry, annulus and boundary-shell positivity,
two-sided volume-covering / packing bounds, and exact Minkowski volume characterizations of the
upper and lower box-counting dimensions (`Metric.upperBoxDim` and `Metric.lowerBoxDim`) on
`EuclideanSpace ℝ (Fin n)`.

For a bounded nonempty subset $\omega \subseteq \mathbb{R}^n$, the Lebesgue volume
$\mathcal{L}^n(\omega_r)$ of the open $r$-thickening `Metric.thickening r ω` is sandwiched
between $N_r(\omega) \cdot \mathcal{L}^n(B(0, r / 2))$ and
$N_r(\omega) \cdot \mathcal{L}^n(B(0, 2r))$, where $N_r(\omega)$ is the internal covering number
`Metric.coveringNumber (Real.toNNReal r) ω`. Passing to logarithmic asymptotics yields the
classical Minkowski--Bouligand volume dimension identities
\[
  \overline{\dim}_{\mathrm{B}}(\omega)
  = n - \liminf_{r \to 0^+} \frac{\log \mathcal{L}^n(\omega_r)}{\log r},
  \qquad
  \underline{\dim}_{\mathrm{B}}(\omega)
  = n - \limsup_{r \to 0^+} \frac{\log \mathcal{L}^n(\omega_r)}{\log r},
\]
together with the finite $k$-dimensional upper Minkowski volume criterion and concrete scaling
witnesses on $\mathbb{R}^1$ and $\mathbb{R}^0$.

## Main declarations

- `PaperLib.Metric.coveringNumber_ne_top_of_isBounded`: finiteness of internal covering numbers
  for bounded subsets of proper metric spaces.
- `PaperLib.EuclideanSpace.thickening_sdiff_subset_frontier`: for any subset
  $S$ of a real normed space and $r \in \mathbb{R}$,
  `Metric.thickening r S \ S ⊆ Metric.thickening r (frontier S)`.
- `PaperLib.EuclideanSpace.volume_thickening_pos`,
  `PaperLib.EuclideanSpace.volume_thickening_lt_top`: positivity and finiteness of
  `volume (Metric.thickening r ω)`.
- `PaperLib.EuclideanSpace.volume_thickening_sdiff_thickening_pos`,
  `PaperLib.EuclideanSpace.volume_thickening_sdiff_pos`,
  `PaperLib.EuclideanSpace.volume_thickening_sdiff_lt_top`: strict positivity of annulus and
  shell volumes `volume (Metric.thickening r S \ Metric.thickening ρ S)` ($0 < \rho < r$) and
  `volume (Metric.thickening r S \ S)` ($0 < r$) for $1 \le n$ and bounded nonempty
  $S \subseteq \mathbb{R}^n$, together with finiteness.
- `PaperLib.EuclideanSpace.volume_thickening_le_coveringNumber_mul`,
  `PaperLib.EuclideanSpace.coveringNumber_mul_le_volume_thickening`: two-sided covering/packing
  bounds between `volume (Metric.thickening r ω)` and `Metric.coveringNumber (Real.toNNReal r) ω`.
- `PaperLib.EuclideanSpace.hasBoxScaling_dim_of_isBounded`,
  `PaperLib.EuclideanSpace.upperBoxDim_le_dim`, `PaperLib.EuclideanSpace.lowerBoxDim_le_dim`:
  ambient dimension upper bounds $\underline{\dim}_{\mathrm{B}}(\omega) \le
  \overline{\dim}_{\mathrm{B}}(\omega) \le n$ for bounded $\omega \subseteq \mathbb{R}^n$.
- `PaperLib.EuclideanSpace.upperBoxDim_eq_ofReal_dim_sub_liminf_log_volume`,
  `PaperLib.EuclideanSpace.upperBoxDim_eq_dim_sub_liminf_log_volume`,
  `PaperLib.EuclideanSpace.lowerBoxDim_eq_ofReal_dim_sub_limsup_log_volume`,
  `PaperLib.EuclideanSpace.lowerBoxDim_eq_dim_sub_limsup_log_volume`: exact Minkowski volume
  dimension identities for bounded nonempty $\omega \subseteq \mathbb{R}^n$.
- `PaperLib.EuclideanSpace.hasBoxScaling_of_volume_thickening_le`,
  `PaperLib.EuclideanSpace.upperBoxDim_le_of_finiteDim`,
  `PaperLib.EuclideanSpace.toReal_upperBoxDim_le_of_finiteDim`,
  `PaperLib.EuclideanSpace.upperBoxDim_le_of_limsup_volume_div_rpow_lt_top`,
  `PaperLib.EuclideanSpace.toReal_upperBoxDim_le_of_limsup_volume_div_rpow_lt_top`: finite
  $k$-dimensional upper Minkowski volume criteria.
- `PaperLib.EuclideanSpace.tendsto_log_volume_thickening_div_log_singleton_fin_one`,
  `PaperLib.EuclideanSpace.minkowskiVolumeDim_singleton_fin_one`,
  `PaperLib.EuclideanSpace.volume_thickening_unitInterval_fin_one`,
  `PaperLib.EuclideanSpace.tendsto_log_volume_thickening_div_log_unitInterval_fin_one`,
  `PaperLib.EuclideanSpace.upperBoxDim_unitInterval_fin_one`,
  `PaperLib.EuclideanSpace.lowerBoxDim_unitInterval_fin_one`,
  `PaperLib.EuclideanSpace.volume_thickening_sdiff_unitInterval_fin_one`,
  `PaperLib.EuclideanSpace.upperBoxDim_univ_fin_one`,
  `PaperLib.EuclideanSpace.lowerBoxDim_univ_fin_one`,
  `PaperLib.EuclideanSpace.volume_thickening_univ_fin_one`,
  `PaperLib.EuclideanSpace.volume_thickening_sdiff_singleton_fin_zero`: concrete positive,
  negative, and dimensional sharpness witnesses.
-/

public section

open Bornology Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Covering Number Finiteness on Proper Metric Spaces -/

namespace PaperLib.Metric

/-- Every bounded subset of a proper metric space has finite internal $\varepsilon$-covering number
for every $\varepsilon > 0$. -/
theorem coveringNumber_ne_top_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {ω : Set X} (hω : Bornology.IsBounded ω) {ε : ℝ≥0} (hε : 0 < ε) :
    coveringNumber ε ω ≠ ⊤ := by
  obtain ⟨C, hCω, hC_fin, hC_cov⟩ :=
    exists_finite_isCover_of_isCompact_closure hε.ne' hω.isCompact_closure
  exact ne_top_of_le_ne_top hC_fin.encard_lt_top.ne (hC_cov.coveringNumber_le_encard hCω)

end PaperLib.Metric

namespace PaperLib.EuclideanSpace

/-! ### Thickening Geometry, Frontier Inclusion, and Annulus Positivity -/

section ThickeningGeometry

/-- Every point of the open outer shell `Metric.thickening r S \ S` in a real normed space lies
within distance $r$ of the topological frontier `frontier S`, without requiring $S$ to be
closed. -/
theorem thickening_sdiff_subset_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (r : ℝ) :
    Metric.thickening r S \ S ⊆ Metric.thickening r (frontier S) := by
  intro x ⟨hx_th, hx_not⟩
  obtain ⟨y, hyS, hxy⟩ := Metric.mem_thickening_iff.mp hx_th
  let γ : ℝ → E := fun t ↦ (1 - t) • y + t • x
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ S}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by simp [γ, hyS]⟩
  have hAbdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_ge : 0 ≤ t₀ := le_csSup hAbdd h0A
  have ht₀_le : t₀ ≤ 1 := csSup_le ⟨0, h0A⟩ fun _ ht ↦ ht.1.2
  have ht₀_cl : γ t₀ ∈ closure S := by
    have hmem : t₀ ∈ closure A := csSup_mem_closure ⟨0, h0A⟩ hAbdd
    have himg : γ '' closure A ⊆ closure (γ '' A) := hγ_cont.continuousOn.image_closure
    have hsub : γ '' A ⊆ S := by
      rintro _ ⟨t, htA, rfl⟩
      exact htA.2
    exact (closure_mono hsub) (himg (mem_image_of_mem γ hmem))
  have ht₀_front : γ t₀ ∈ frontier S := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨ht₀_cl, ?_⟩
    rcases eq_or_lt_of_le ht₀_le with ht₁ | ht_lt
    · have hγ₁ : γ t₀ = x := by simp [γ, ht₁]
      exact hγ₁ ▸ subset_closure hx_not
    · have h_ev : ∀ᶠ t in 𝓝[>] t₀, γ t ∈ Sᶜ := by
        filter_upwards [Ioc_mem_nhdsGT ht_lt] with t ht htS
        have htA : t ∈ A := ⟨⟨ht₀_ge.trans ht.1.le, ht.2⟩, htS⟩
        exact ht.1.not_ge (le_csSup hAbdd htA)
      exact mem_closure_of_tendsto hγ_cont.continuousWithinAt h_ev
  have hdiff : x - γ t₀ = (1 - t₀) • (x - y) := by
    dsimp [γ]
    module
  have hdist : dist x (γ t₀) < r := by
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₀_le), ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (by linarith)).trans_lt hxy
  exact Metric.mem_thickening_iff.mpr ⟨γ t₀, ht₀_front, hdist⟩

/-- The open $r$-thickening ($r > 0$) of any nonempty subset of $\mathbb{R}^n$ has strictly positive
Lebesgue volume. -/
theorem volume_thickening_pos {n : ℕ} {ω : Set (EuclideanSpace ℝ (Fin n))}
    (hω : ω.Nonempty) {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.thickening r ω) := by
  obtain ⟨x, hx⟩ := hω
  exact (Metric.measure_ball_pos volume x hr).trans_le
    (measure_mono (Metric.ball_subset_thickening hx r))

/-- The open $r$-thickening of any bounded subset of $\mathbb{R}^n$ has finite Lebesgue volume. -/
theorem volume_thickening_lt_top {n : ℕ} {ω : Set (EuclideanSpace ℝ (Fin n))}
    (hω : Bornology.IsBounded ω) (r : ℝ) :
    volume (Metric.thickening r ω) < ⊤ :=
  hω.thickening.measure_lt_top

/-- For $1 \le n$, every bounded nonempty subset $S \subseteq \mathbb{R}^n$, and all radii
$0 < \rho < r$, the open annulus `Metric.thickening r S \ Metric.thickening ρ S` has strictly
positive Lebesgue volume. -/
theorem volume_thickening_sdiff_thickening_pos {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_bdd : Bornology.IsBounded S)
    (hS_ne : S.Nonempty) {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) :
    0 < volume (Metric.thickening r S \ Metric.thickening ρ S) := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall x₀
  let R' : ℝ := max R 0
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
  have he_norm : ‖e‖ = 1 :=
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩
  let z₀ : EuclideanSpace ℝ (Fin n) := x₀ + (R' + r + 1) • e
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  have hr_pos : 0 < r := hρ.trans hρr
  have hz₀_dist : dist z₀ x₀ = R' + r + 1 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hinf_z₀ : r + 1 ≤ Metric.infDist z₀ S := by
    refine (Metric.le_infDist ⟨x₀, hx₀⟩).mpr fun y hy ↦ ?_
    have hyR : dist y x₀ ≤ R' := (Metric.mem_closedBall.mp (hR hy)).trans (le_max_left R 0)
    have htri := dist_triangle z₀ y x₀
    linarith
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x₀ + t • z₀
  let φ : ℝ → ℝ := fun t ↦ Metric.infDist (γ t) S
  have hφ_cont : Continuous φ :=
    (Metric.continuous_infDist_pt S).comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have hφ0 : φ 0 = 0 := by
    simp only [φ, γ, sub_zero, one_smul, zero_smul, add_zero]
    exact Metric.infDist_zero_of_mem hx₀
  have hφ1 : r + 1 ≤ φ 1 := by
    simpa [φ, γ] using hinf_z₀
  let mid : ℝ := (ρ + r) / 2
  have hmid_lo : φ 0 ≤ mid := by
    rw [hφ0]
    dsimp [mid]
    linarith
  have hmid_hi : mid ≤ φ 1 := by
    have hmid_lt : mid < r + 1 := by dsimp [mid]; linarith
    exact hmid_lt.le.trans hφ1
  obtain ⟨t₀, -, ht₀⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hφ_cont.continuousOn ⟨hmid_lo, hmid_hi⟩
  let w : EuclideanSpace ℝ (Fin n) := γ t₀
  let δ : ℝ := (r - ρ) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hρr)
  have hball_sub : Metric.ball w δ ⊆ Metric.thickening r S \ Metric.thickening ρ S := by
    intro y hy
    have hyw : dist y w < δ := Metric.mem_ball.mp hy
    have hinf_w : Metric.infDist w S = mid := ht₀
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_thickening_iff_infDist_lt ⟨x₀, hx₀⟩]
      have htri := Metric.infDist_le_infDist_add_dist (x := y) (y := w) (s := S)
      dsimp [mid, δ] at hinf_w hδ_pos hyw
      linarith
    · rw [Metric.mem_thickening_iff_infDist_lt ⟨x₀, hx₀⟩, not_lt]
      have htri := Metric.infDist_le_infDist_add_dist (x := w) (y := y) (s := S)
      rw [dist_comm w y] at htri
      dsimp [mid, δ] at hinf_w hyw
      linarith
  exact (Metric.measure_ball_pos volume w hδ_pos).trans_le (measure_mono hball_sub)

/-- For $1 \le n$, every bounded nonempty subset $S \subseteq \mathbb{R}^n$, and $r > 0$, the open
outer shell `Metric.thickening r S \ S` has strictly positive Lebesgue volume. -/
theorem volume_thickening_sdiff_pos {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_bdd : Bornology.IsBounded S)
    (hS_ne : S.Nonempty) {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.thickening r S \ S) := by
  have hsub : Metric.thickening r S \ Metric.thickening (r / 2) S ⊆ Metric.thickening r S \ S :=
    Set.sdiff_subset_sdiff_right (Metric.self_subset_thickening (half_pos hr) S)
  exact (volume_thickening_sdiff_thickening_pos hn hS_bdd hS_ne (half_pos hr)
    (half_lt_self hr)).trans_le (measure_mono hsub)

/-- For any bounded subset $S \subseteq \mathbb{R}^n$ and $r \in \mathbb{R}$, the open outer shell
`Metric.thickening r S \ S` has finite Lebesgue volume. -/
theorem volume_thickening_sdiff_lt_top {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_bdd : Bornology.IsBounded S) (r : ℝ) :
    volume (Metric.thickening r S \ S) < ⊤ :=
  (measure_mono Set.sdiff_subset).trans_lt (volume_thickening_lt_top hS_bdd r)

end ThickeningGeometry

/-! ### Covering and Packing Volume Bounds for Thickenings -/

section VolumeCoveringBounds

/-- Upper covering bound for thickening volume: for any bounded set $\omega \subseteq \mathbb{R}^n$
and $r > 0$,
`volume (Metric.thickening r ω) ≤ coveringNumber (Real.toNNReal r) ω * volume (ball 0 (2 * r))`. -/
theorem volume_thickening_le_coveringNumber_mul {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : Bornology.IsBounded ω)
    {r : ℝ} (hr : 0 < r) :
    volume (Metric.thickening r ω) ≤
      (Metric.coveringNumber (Real.toNNReal r) ω : ℝ≥0∞) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) := by
  have hcov_ne : Metric.coveringNumber (Real.toNNReal r) ω ≠ ⊤ :=
    Metric.coveringNumber_ne_top_of_isBounded hω (Real.toNNReal_pos.mpr hr)
  let C : Set (EuclideanSpace ℝ (Fin n)) := Metric.minimalCover (Real.toNNReal r) ω
  have hC_fin : C.Finite := Metric.finite_minimalCover
  have hC_cov : Metric.IsCover (Real.toNNReal r) ω C := Metric.isCover_minimalCover hcov_ne
  have hC_card : C.encard = Metric.coveringNumber (Real.toNNReal r) ω :=
    Metric.encard_minimalCover hcov_ne
  have hsub : Metric.thickening r ω ⊆ ⋃ c ∈ hC_fin.toFinset, Metric.ball c (2 * r) := by
    intro x hx
    obtain ⟨y, hyω, hxy⟩ := Metric.mem_thickening_iff.mp hx
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hC_cov
    obtain ⟨c, hcC, hyc⟩ := mem_iUnion₂.mp (hC_cov hyω)
    refine mem_iUnion₂.mpr ⟨c, hC_fin.mem_toFinset.mpr hcC, ?_⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal r hr.le] at hyc
    rw [Metric.mem_ball]
    linarith [dist_triangle x y c]
  calc
    volume (Metric.thickening r ω)
      ≤ volume (⋃ c ∈ hC_fin.toFinset, Metric.ball c (2 * r)) := measure_mono hsub
    _ ≤ ∑ c ∈ hC_fin.toFinset, volume (Metric.ball c (2 * r)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _c ∈ hC_fin.toFinset, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) :=
        Finset.sum_congr rfl fun c _ ↦ Measure.addHaar_ball_center volume c (2 * r)
    _ = (hC_fin.toFinset.card : ℝ≥0∞) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) := by
        simp
    _ = (Metric.coveringNumber (Real.toNNReal r) ω : ℝ≥0∞) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) := by
        have henc : ((hC_fin.toFinset.card : ℕ∞) : ℝ≥0∞) =
            (Metric.coveringNumber (Real.toNNReal r) ω : ℝ≥0∞) := by
          rw [← hC_card, hC_fin.encard_eq_coe_toFinset_card]
        simpa using congrArg (· * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))) henc

/-- Lower packing bound for thickening volume: for any bounded set $\omega \subseteq \mathbb{R}^n$
and $r > 0$,
`coveringNumber (Real.toNNReal r) ω * volume (ball 0 (r / 2)) ≤ volume (Metric.thickening r ω)`. -/
theorem coveringNumber_mul_le_volume_thickening {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : Bornology.IsBounded ω)
    {r : ℝ} (hr : 0 < r) :
    (Metric.coveringNumber (Real.toNNReal r) ω : ℝ≥0∞) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2)) ≤
      volume (Metric.thickening r ω) := by
  obtain ⟨Γ, hΓω, hΓ_sep, hΓ_cov, _⟩ := Metric.exists_maximal_isSeparatedBy (C := ω) hr
  have hcov : Metric.IsCover (Real.toNNReal r) ω Γ := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx
    obtain ⟨b, hbΓ, hxb⟩ := mem_iUnion₂.mp (hΓ_cov hx)
    refine mem_iUnion₂.mpr ⟨b, hbΓ, ?_⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal r hr.le]
    exact (Metric.mem_ball.mp hxb).le
  have hcov_le : (Metric.coveringNumber (Real.toNNReal r) ω : ℝ≥0∞) ≤ (Γ.encard : ℝ≥0∞) :=
    ENat.toENNReal_mono (hcov.coveringNumber_le_encard hΓω)
  let v : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2))
  have hv_pos : 0 < v := Metric.measure_ball_pos volume 0 (half_pos hr)
  have hfin_bound : ∀ F : Finset (EuclideanSpace ℝ (Fin n)), (F : Set _) ⊆ Γ →
      (F.card : ℝ≥0∞) * v ≤ volume (Metric.thickening r ω) := fun F hFΓ ↦ by
    have hdisj : (F : Set _).PairwiseDisjoint fun b ↦ Metric.ball b (r / 2) := fun x hx y hy hxy ↦
      hΓ_sep.disjoint_ball (hFΓ hx) (hFΓ hy) hxy (by linarith)
    have hsub : (⋃ b ∈ F, Metric.ball b (r / 2)) ⊆ Metric.thickening r ω := by
      refine iUnion₂_subset fun b hbF ↦ ?_
      exact (Metric.ball_subset_ball (half_lt_self hr).le).trans
        (Metric.ball_subset_thickening (hΓω (hFΓ hbF)) r)
    calc
      (F.card : ℝ≥0∞) * v
        = ∑ _b ∈ F, v := by simp
      _ = ∑ b ∈ F, volume (Metric.ball b (r / 2)) :=
          Finset.sum_congr rfl fun b _ ↦ (Measure.addHaar_ball_center volume b (r / 2)).symm
      _ = volume (⋃ b ∈ F, Metric.ball b (r / 2)) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
      _ ≤ volume (Metric.thickening r ω) := measure_mono hsub
  have hΓ_fin : Γ.Finite := by
    by_contra hΓ_inf
    have hV_lt : volume (Metric.thickening r ω) < ⊤ := volume_thickening_lt_top hω r
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hv_pos.ne' hV_lt.ne
    obtain ⟨F, hFΓ, hF_card⟩ := Set.Infinite.exists_subset_card_eq hΓ_inf N
    have hle := hF_card ▸ hfin_bound F hFΓ
    exact absurd (hle.trans_lt hN) (lt_irrefl _)
  have henc_eq : (Γ.encard : ℝ≥0∞) = (hΓ_fin.toFinset.card : ℝ≥0∞) := by
    rw [hΓ_fin.encard_eq_coe_toFinset_card]
    simp
  have htoFinset_sub : (hΓ_fin.toFinset : Set (EuclideanSpace ℝ (Fin n))) ⊆ Γ := by
    intro b hb
    exact hΓ_fin.mem_toFinset.mp hb
  calc
    (Metric.coveringNumber (Real.toNNReal r) ω : ℝ≥0∞) * v
      ≤ (Γ.encard : ℝ≥0∞) * v := mul_le_mul_of_nonneg_right hcov_le zero_le
    _ = (hΓ_fin.toFinset.card : ℝ≥0∞) * v := by rw [henc_eq]
    _ ≤ volume (Metric.thickening r ω) := hfin_bound hΓ_fin.toFinset htoFinset_sub

/-- Real-valued two-sided sandwich between the covering number and the volume of the
$r$-thickening in $\mathbb{R}^n$, with explicit $r^n$ ball scaling. -/
private lemma real_coveringNumber_sandwich {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : Bornology.IsBounded ω)
    {r : ℝ} (hr : 0 < r) :
    let N : ℕ := (Metric.coveringNumber (Real.toNNReal r) ω).toNat
    let ωn : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
    (N : ℝ) * ((1 / 2 : ℝ) ^ n * ωn * r ^ n) ≤ (volume (Metric.thickening r ω)).toReal ∧
      (volume (Metric.thickening r ω)).toReal ≤ (N : ℝ) * ((2 : ℝ) ^ n * ωn * r ^ n) := by
  intro N ωn
  have hcov_ne : Metric.coveringNumber (Real.toNNReal r) ω ≠ ⊤ :=
    Metric.coveringNumber_ne_top_of_isBounded hω (Real.toNNReal_pos.mpr hr)
  have hN_coe : (N : ℝ≥0∞) = (Metric.coveringNumber (Real.toNNReal r) ω : ℝ≥0∞) := by
    dsimp [N]
    rw [← ENat.toENNReal_coe, ENat.natCast_toNat hcov_ne]
  have hB1_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have hB1_eq : ENNReal.ofReal ωn = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.ofReal_toReal hB1_lt.ne
  have hB_half : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n * ωn * r ^ n) := by
    rw [Measure.addHaar_ball_of_pos volume 0 (half_pos hr), finrank_euclideanSpace_fin, ← hB1_eq,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_eq_mul_inv, one_div, mul_pow]
    ring
  have hB_two : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) =
      ENNReal.ofReal ((2 : ℝ) ^ n * ωn * r ^ n) := by
    rw [Measure.addHaar_ball_of_pos volume 0 (mul_pos two_pos hr), finrank_euclideanSpace_fin,
      ← hB1_eq, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]
    ring
  have hV_lt : volume (Metric.thickening r ω) < ⊤ := volume_thickening_lt_top hω r
  have hlo := coveringNumber_mul_le_volume_thickening hω hr
  have hhi := volume_thickening_le_coveringNumber_mul hω hr
  rw [← hN_coe, hB_half, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)] at hlo
  rw [← hN_coe, hB_two, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)] at hhi
  have hlo_real := ENNReal.toReal_mono hV_lt.ne hlo
  have hhi_real := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hhi
  rw [ENNReal.toReal_ofReal (by positivity)] at hlo_real hhi_real
  exact ⟨hlo_real, hhi_real⟩

end VolumeCoveringBounds

/-! ### Ambient Dimension Bounds and Minkowski Volume Dimension Identities -/

section BoxDimensionFormulas

/-- Every bounded subset $\omega \subseteq \mathbb{R}^n$ satisfies $(C, n)$-box scaling for a
finite constant $C \in \mathbb{R}_{\ge 0}$. -/
theorem hasBoxScaling_dim_of_isBounded {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : Bornology.IsBounded ω) :
    ∃ C : ℝ≥0, Metric.HasBoxScaling C n ω := by
  let ωn : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hωn_pos : 0 < ωn :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  let V₁ : ℝ := (volume (Metric.thickening 1 ω)).toReal
  let C : ℝ≥0 := Real.toNNReal ((2 : ℝ) ^ n * V₁ / ωn)
  refine ⟨C, Metric.hasBoxScaling_iff.mpr ⟨hω, fun ε hε0 hε1 ↦ ?_⟩⟩
  have hε_pos : (0 : ℝ) < ε := hε0
  have hε_le : (ε : ℝ) ≤ 1 := hε1
  have hsand := (real_coveringNumber_sandwich hω hε_pos).1
  have hV_le : (volume (Metric.thickening (ε : ℝ) ω)).toReal ≤ V₁ :=
    ENNReal.toReal_mono (volume_thickening_lt_top hω 1).ne
      (measure_mono (Metric.thickening_mono hε_le ω))
  have hcov_ne : Metric.coveringNumber ε ω ≠ ⊤ :=
    Metric.coveringNumber_ne_top_of_isBounded hω hε0
  have hN_coe : ((Metric.coveringNumber ε ω).toNat : ℝ≥0∞) =
      (Metric.coveringNumber ε ω : ℝ≥0∞) := by
    rw [← ENat.toENNReal_coe, ENat.natCast_toNat hcov_ne]
  have hsand' : ((Metric.coveringNumber ε ω).toNat : ℝ) *
      ((1 / 2 : ℝ) ^ n * ωn * (ε : ℝ) ^ n) ≤ V₁ := by
    simpa [Real.toNNReal_coe] using hsand.trans hV_le
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ n * ωn * (ε : ℝ) ^ n := by positivity
  have hN_le : ((Metric.coveringNumber ε ω).toNat : ℝ) ≤
      (C : ℝ) * (ε : ℝ)⁻¹ ^ (n : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    calc
      ((Metric.coveringNumber ε ω).toNat : ℝ)
        ≤ V₁ / ((1 / 2 : ℝ) ^ n * ωn * (ε : ℝ) ^ n) := (le_div_iff₀ hpow_pos).mpr hsand'
      _ = ((2 : ℝ) ^ n * V₁ / ωn) * (ε : ℝ)⁻¹ ^ (n : ℝ) := by
          rw [Real.rpow_natCast, one_div, inv_pow, inv_pow]
          have hε_ne : (ε : ℝ) ≠ 0 := hε_pos.ne'
          field_simp [hωn_pos.ne', hε_ne]
  rw [← hN_coe, ← ENNReal.ofReal_natCast]
  calc
    ENNReal.ofReal ((Metric.coveringNumber ε ω).toNat : ℝ)
      ≤ ENNReal.ofReal ((C : ℝ) * (ε : ℝ)⁻¹ ^ (n : ℝ)) := ENNReal.ofReal_le_ofReal hN_le
    _ = ↑(C * ε⁻¹ ^ (n : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        push_cast
        rfl

/-- The upper box-counting dimension of any bounded subset $\omega \subseteq \mathbb{R}^n$ is at
most $n$. -/
theorem upperBoxDim_le_dim {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : Bornology.IsBounded ω) :
    Metric.upperBoxDim ω ≤ n := by
  obtain ⟨C, hC⟩ := hasBoxScaling_dim_of_isBounded hω
  simpa only [ENNReal.coe_natCast] using Metric.upperBoxDim_le_of_hasBoxScaling hC

/-- The lower box-counting dimension of any bounded subset $\omega \subseteq \mathbb{R}^n$ is at
most $n$. -/
theorem lowerBoxDim_le_dim {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : Bornology.IsBounded ω) :
    Metric.lowerBoxDim ω ≤ n :=
  (Metric.lowerBoxDim_le_upperBoxDim ω).trans (upperBoxDim_le_dim hω)

/-- Dual of `ENNReal.ofReal_limsup` for `liminf` on nonnegative bounded-above real families. -/
private lemma ofReal_liminf {α : Type*} {f : Filter α} [f.NeBot] {u : α → ℝ}
    (h₁ : ∀ᶠ a in f, 0 ≤ u a) (h₂ : IsBoundedUnder (· ≤ ·) f u) :
    ENNReal.ofReal (liminf u f) = liminf (fun a ↦ ENNReal.ofReal (u a)) f := by
  have hcob_ge : IsCoboundedUnder (· ≥ ·) f u := h₂.isCoboundedUnder_ge
  have hbdd_ge : IsBoundedUnder (· ≥ ·) f u := isBoundedUnder_of_eventually_ge h₁
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    have hb_ne_top : b ≠ ⊤ := lt_top_iff_ne_top.mp (hb.trans_le le_top)
    have hb_toReal : b.toReal < liminf u f := ENNReal.toReal_lt_of_lt_ofReal hb
    have h_ev : ∀ᶠ a in f, b ≤ ENNReal.ofReal (u a) := by
      filter_upwards [eventually_lt_of_lt_liminf hb_toReal hbdd_ge] with a ha
      exact (ENNReal.ofReal_toReal hb_ne_top) ▸ ENNReal.ofReal_le_ofReal ha.le
    change b ≤ liminf (fun a ↦ ENNReal.ofReal (u a)) f
    exact le_liminf_of_le (by isBoundedDefault) h_ev
  · by_contra! hlt
    obtain ⟨b, -, hlim_lt, hb_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    have hlim_lt_b : liminf u f < b := by
      by_contra! hge
      exact hlim_lt.not_ge (ENNReal.ofReal_le_ofReal hge)
    have h_freq : ∃ᶠ a in f, ENNReal.ofReal (u a) ≤ ENNReal.ofReal b :=
      (frequently_lt_of_liminf_lt hcob_ge hlim_lt_b).mono fun a ha ↦
        ENNReal.ofReal_le_ofReal ha.le
    have h_le : liminf (fun a ↦ ENNReal.ofReal (u a)) f ≤ ENNReal.ofReal b :=
      liminf_le_of_frequently_le' h_freq
    exact (h_le.trans_lt hb_lt).false

/-- For any constant $c \in \mathbb{R}$, $c / (-\log r) \to 0$ as $r \to 0^+$. -/
private lemma tendsto_const_div_neg_log (c : ℝ) :
    Tendsto (fun r : ℝ ↦ c / (-Real.log r)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

/-- For any constant $c \in \mathbb{R}$, $c / \log r \to 0$ as $r \to 0^+$. -/
private lemma tendsto_const_div_log (c : ℝ) :
    Tendsto (fun r : ℝ ↦ c / Real.log r) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero

/-- Sandwiching real-valued functions up to vanishing error preserves `limsup` and `liminf`. -/
private lemma limsup_liminf_eq_of_add_tendsto_zero {α : Type*} {F : Filter α} [F.NeBot]
    {f g e₁ e₂ : α → ℝ}
    (hf_le : IsBoundedUnder (· ≤ ·) F f) (hf_ge : IsBoundedUnder (· ≥ ·) F f)
    (hg_le : IsBoundedUnder (· ≤ ·) F g) (hg_ge : IsBoundedUnder (· ≥ ·) F g)
    (he₁ : Tendsto e₁ F (𝓝 0)) (he₂ : Tendsto e₂ F (𝓝 0))
    (hlo : ∀ᶠ x in F, f x + e₁ x ≤ g x) (hhi : ∀ᶠ x in F, g x ≤ f x + e₂ x) :
    limsup g F = limsup f F ∧ liminf g F = liminf f F := by
  have he₁_le : IsBoundedUnder (· ≤ ·) F e₁ := by
    refine isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_
    filter_upwards [he₁.eventually (gt_mem_nhds zero_lt_one)] with x hx using hx.le
  have he₁_ge : IsBoundedUnder (· ≥ ·) F e₁ := by
    refine isBoundedUnder_of_eventually_ge (a := (-1 : ℝ)) ?_
    filter_upwards [he₁.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx using hx.le
  have he₂_le : IsBoundedUnder (· ≤ ·) F e₂ := by
    refine isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_
    filter_upwards [he₂.eventually (gt_mem_nhds zero_lt_one)] with x hx using hx.le
  have he₂_ge : IsBoundedUnder (· ≥ ·) F e₂ := by
    refine isBoundedUnder_of_eventually_ge (a := (-1 : ℝ)) ?_
    filter_upwards [he₂.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx using hx.le
  have hlimsup_hi : limsup g F ≤ limsup f F := by
    have h1 := limsup_le_limsup hhi hg_ge.isCoboundedUnder_le (isBoundedUnder_le_add hf_le he₂_le)
    have h2 := limsup_add_le hf_ge hf_le he₂_ge.isCoboundedUnder_le he₂_le
    have hcongr : limsup (fun x ↦ f x + e₂ x) F = limsup (f + e₂) F := rfl
    rw [he₂.limsup_eq, add_zero] at h2
    exact h1.trans (hcongr.symm ▸ h2)
  have hlimsup_lo : limsup f F ≤ limsup g F := by
    have h1 := le_limsup_add hf_le hf_ge.isCoboundedUnder_le he₁_le he₁_ge
    have h2 := limsup_le_limsup hlo (isBoundedUnder_ge_add hf_ge he₁_ge).isCoboundedUnder_le hg_le
    rw [he₁.liminf_eq, add_zero] at h1
    exact h1.trans h2
  have hliminf_lo : liminf f F ≤ liminf g F := by
    have h1 := le_liminf_add hf_ge hf_le he₁_ge he₁_le.isCoboundedUnder_ge
    have h2 := liminf_le_liminf hlo (isBoundedUnder_ge_add hf_ge he₁_ge) hg_le.isCoboundedUnder_ge
    rw [he₁.liminf_eq, add_zero] at h1
    exact h1.trans h2
  have hliminf_hi : liminf g F ≤ liminf f F := by
    have h1 := liminf_le_liminf hhi hg_ge (isBoundedUnder_le_add hf_le he₂_le).isCoboundedUnder_ge
    have h2 := liminf_add_le he₂_ge he₂_le hf_ge hf_le.isCoboundedUnder_ge
    have hcomm : (fun x ↦ f x + e₂ x) = e₂ + f := funext fun x ↦ add_comm (f x) (e₂ x)
    rw [he₂.limsup_eq, zero_add] at h2
    exact h1.trans (hcomm.symm ▸ h2)
  exact ⟨le_antisymm hlimsup_hi hlimsup_lo, le_antisymm hliminf_hi hliminf_lo⟩

/-- Logarithmic volume ratio bounds on `𝓝[>] 0` for a bounded nonempty subset
$\omega \subseteq \mathbb{R}^n$. -/
private lemma log_volume_thickening_bounds {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω_bdd : Bornology.IsBounded ω)
    (hω_ne : ω.Nonempty) :
    let g : ℝ → ℝ := fun r ↦ Real.log ((volume (Metric.thickening r ω)).toReal) / Real.log r
    let N : ℝ → ℕ := fun r ↦ (Metric.coveringNumber (Real.toNNReal r) ω).toNat
    let h : ℝ → ℝ := fun r ↦ Real.log (N r : ℝ) / (-Real.log r)
    let ωn : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
    (∀ᶠ r in 𝓝[>] 0, h r + Real.log ((1 / 2 : ℝ) ^ n * ωn) / (-Real.log r) ≤ (n : ℝ) - g r) ∧
    (∀ᶠ r in 𝓝[>] 0, (n : ℝ) - g r ≤ h r + Real.log ((2 : ℝ) ^ n * ωn) / (-Real.log r)) ∧
    (∀ᶠ r in 𝓝[>] 0, 0 ≤ h r) ∧
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) h ∧
    IsBoundedUnder (· ≥ ·) (𝓝[>] 0) h ∧
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) g ∧
    IsBoundedUnder (· ≥ ·) (𝓝[>] 0) g := by
  intro g N h ωn
  have hωn_pos : 0 < ωn :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hV1_lt : volume (Metric.thickening 1 ω) < ⊤ := volume_thickening_lt_top hω_bdd 1
  let V₁ : ℝ := (volume (Metric.thickening 1 ω)).toReal
  have hV1_pos : 0 < V₁ :=
    ENNReal.toReal_pos (volume_thickening_pos hω_ne zero_lt_one).ne' hV1_lt.ne
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_ev :
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        h r + Real.log ((1 / 2 : ℝ) ^ n * ωn) / (-Real.log r) ≤ (n : ℝ) - g r ∧
        (n : ℝ) - g r ≤ h r + Real.log ((2 : ℝ) ^ n * ωn) / (-Real.log r) ∧
        0 ≤ h r ∧
        h r ≤ (n : ℝ) +
          (max (Real.log V₁) 0 + max (-Real.log ((1 / 2 : ℝ) ^ n * ωn)) 0) / Real.log 2 ∧
        -max (Real.log V₁) 0 / Real.log 2 ≤ g r ∧
        g r ≤ (n : ℝ) + max (-Real.log ωn) 0 / Real.log 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    have hr0 : 0 < r := hr.1
    have hr_half : r < 1 / 2 := hr.2
    have hr1 : r < 1 := hr_half.trans (by norm_num)
    have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 hr1
    have hneglog_pos : 0 < -Real.log r := neg_pos.mpr hlogr_neg
    have hlog2_le : Real.log 2 ≤ -Real.log r := by
      have hle : (2 : ℝ) ≤ r⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀ hr0).mpr (by linarith)
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) hle
    have hcov_ne : Metric.coveringNumber (Real.toNNReal r) ω ≠ ⊤ :=
      Metric.coveringNumber_ne_top_of_isBounded hω_bdd (Real.toNNReal_pos.mpr hr0)
    have hcov_pos : 0 < Metric.coveringNumber (Real.toNNReal r) ω :=
      Metric.coveringNumber_pos_iff.mpr hω_ne
    have hN_pos : 0 < N r := by
      refine Nat.pos_of_ne_zero fun h0 ↦ hcov_pos.ne' ?_
      have hnat : ((N r : ℕ) : ℕ∞) = Metric.coveringNumber (Real.toNNReal r) ω :=
        ENat.natCast_toNat hcov_ne
      simpa [h0] using hnat.symm
    have hN_ge_one : (1 : ℝ) ≤ (N r : ℝ) := by exact_mod_cast hN_pos
    have hV_pos : 0 < (volume (Metric.thickening r ω)).toReal :=
      ENNReal.toReal_pos (volume_thickening_pos hω_ne hr0).ne'
        (volume_thickening_lt_top hω_bdd r).ne
    have hV_le_V1 : (volume (Metric.thickening r ω)).toReal ≤ V₁ :=
      ENNReal.toReal_mono hV1_lt.ne (measure_mono (Metric.thickening_mono hr1.le ω))
    obtain ⟨hsand_lo, hsand_hi⟩ := real_coveringNumber_sandwich hω_bdd hr0
    have hlo_prod_pos : 0 < (N r : ℝ) * ((1 / 2 : ℝ) ^ n * ωn * r ^ n) := by positivity
    have hlog_lo : Real.log (N r : ℝ) + Real.log ((1 / 2 : ℝ) ^ n * ωn) + (n : ℝ) * Real.log r ≤
        Real.log ((volume (Metric.thickening r ω)).toReal) := by
      have h1 := Real.log_le_log hlo_prod_pos hsand_lo
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (pow_pos hr0 n).ne', Real.log_pow] at h1
      linarith
    have hlog_hi : Real.log ((volume (Metric.thickening r ω)).toReal) ≤
        Real.log (N r : ℝ) + Real.log ((2 : ℝ) ^ n * ωn) + (n : ℝ) * Real.log r := by
      have h1 := Real.log_le_log hV_pos hsand_hi
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (pow_pos hr0 n).ne', Real.log_pow] at h1
      linarith
    have h_ng_eq : (n : ℝ) - g r =
        (Real.log ((volume (Metric.thickening r ω)).toReal) - (n : ℝ) * Real.log r) /
          (-Real.log r) := by
      dsimp [g]
      have hne : Real.log r ≠ 0 := hlogr_neg.ne
      field_simp [hne]
      ring
    have h_div_lo : h r + Real.log ((1 / 2 : ℝ) ^ n * ωn) / (-Real.log r) ≤ (n : ℝ) - g r := by
      dsimp [h]
      rw [← add_div, h_ng_eq]
      exact div_le_div_of_nonneg_right (by linarith) hneglog_pos.le
    have h_div_hi : (n : ℝ) - g r ≤ h r + Real.log ((2 : ℝ) ^ n * ωn) / (-Real.log r) := by
      dsimp [h]
      rw [← add_div, h_ng_eq]
      exact div_le_div_of_nonneg_right (by linarith) hneglog_pos.le
    have hh_nonneg : 0 ≤ h r :=
      div_nonneg (Real.log_nonneg hN_ge_one) hneglog_pos.le
    have hlogV_le : Real.log ((volume (Metric.thickening r ω)).toReal) ≤ Real.log V₁ :=
      Real.log_le_log hV_pos hV_le_V1
    have hg_lo' : Real.log V₁ / Real.log r ≤ g r := by
      dsimp [g]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hlogV_le (inv_nonpos.mpr hlogr_neg.le)
    have hg_lo : -max (Real.log V₁) 0 / Real.log 2 ≤ g r := by
      have h1 : -max (Real.log V₁) 0 / Real.log 2 ≤ -max (Real.log V₁) 0 / (-Real.log r) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (le_max_right _ _) hlog2_pos hlog2_le
      have h2 : -max (Real.log V₁) 0 / (-Real.log r) ≤ Real.log V₁ / Real.log r := by
        rw [neg_div_neg_eq, div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right (le_max_left _ _) (inv_nonpos.mpr hlogr_neg.le)
      exact h1.trans (h2.trans hg_lo')
    have hg_hi' : g r ≤ (n : ℝ) + Real.log ωn / Real.log r := by
      obtain ⟨x₀, hx₀⟩ := hω_ne
      have hBx : volume (Metric.ball x₀ r) ≤ volume (Metric.thickening r ω) :=
        measure_mono (Metric.ball_subset_thickening hx₀ r)
      have hBx_eq : volume (Metric.ball x₀ r) = ENNReal.ofReal (ωn * r ^ n) := by
        rw [Measure.addHaar_ball_of_pos volume x₀ hr0, finrank_euclideanSpace_fin,
          ← ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne,
          ← ENNReal.ofReal_mul (pow_nonneg hr0.le n), mul_comm]
      have hBx_real : ωn * r ^ n ≤ (volume (Metric.thickening r ω)).toReal := by
        have := ENNReal.toReal_mono (volume_thickening_lt_top hω_bdd r).ne (hBx_eq ▸ hBx)
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hlog_Bx : Real.log ωn + (n : ℝ) * Real.log r ≤
          Real.log ((volume (Metric.thickening r ω)).toReal) := by
        have h1 := Real.log_le_log (by positivity) hBx_real
        rw [Real.log_mul hωn_pos.ne' (pow_pos hr0 n).ne', Real.log_pow] at h1
        exact h1
      dsimp [g]
      have hdiv : Real.log ((volume (Metric.thickening r ω)).toReal) / Real.log r ≤
          (Real.log ωn + (n : ℝ) * Real.log r) / Real.log r := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right hlog_Bx (inv_nonpos.mpr hlogr_neg.le)
      have hrw : (Real.log ωn + (n : ℝ) * Real.log r) / Real.log r =
          (n : ℝ) + Real.log ωn / Real.log r := by
        have hne : Real.log r ≠ 0 := hlogr_neg.ne
        field_simp [hne]
        ring
      exact hdiv.trans_eq hrw
    have hg_hi : g r ≤ (n : ℝ) + max (-Real.log ωn) 0 / Real.log 2 := by
      have h1 : Real.log ωn / Real.log r = (-Real.log ωn) / (-Real.log r) := by ring
      have h2 : (-Real.log ωn) / (-Real.log r) ≤ max (-Real.log ωn) 0 / (-Real.log r) :=
        div_le_div_of_nonneg_right (le_max_left _ _) hneglog_pos.le
      have h3 : max (-Real.log ωn) 0 / (-Real.log r) ≤ max (-Real.log ωn) 0 / Real.log 2 :=
        div_le_div_of_nonneg_left (le_max_right _ _) hlog2_pos hlog2_le
      linarith
    have hh_ub : h r ≤ (n : ℝ) +
        (max (Real.log V₁) 0 + max (-Real.log ((1 / 2 : ℝ) ^ n * ωn)) 0) / Real.log 2 := by
      have h1 : h r ≤ (n : ℝ) - g r - Real.log ((1 / 2 : ℝ) ^ n * ωn) / (-Real.log r) := by
        linarith
      rw [neg_div] at hg_lo
      have h2 : (n : ℝ) - g r ≤ (n : ℝ) + max (Real.log V₁) 0 / Real.log 2 := by linarith
      have h3 : -Real.log ((1 / 2 : ℝ) ^ n * ωn) / (-Real.log r) ≤
          max (-Real.log ((1 / 2 : ℝ) ^ n * ωn)) 0 / Real.log 2 :=
        (div_le_div_of_nonneg_right (le_max_left _ _) hneglog_pos.le).trans
          (div_le_div_of_nonneg_left (le_max_right _ _) hlog2_pos hlog2_le)
      have h4 : -(Real.log ((1 / 2 : ℝ) ^ n * ωn) / (-Real.log r)) =
          (-Real.log ((1 / 2 : ℝ) ^ n * ωn)) / (-Real.log r) := by ring
      rw [add_div]
      linarith
    exact ⟨h_div_lo, h_div_hi, hh_nonneg, hh_ub, hg_lo, hg_hi⟩
  refine ⟨h_ev.mono fun _ hx ↦ hx.1, h_ev.mono fun _ hx ↦ hx.2.1,
    h_ev.mono fun _ hx ↦ hx.2.2.1,
    isBoundedUnder_of_eventually_le (h_ev.mono fun _ hx ↦ hx.2.2.2.1),
    isBoundedUnder_of_eventually_ge (h_ev.mono fun _ hx ↦ hx.2.2.1),
    isBoundedUnder_of_eventually_le (h_ev.mono fun _ hx ↦ hx.2.2.2.2.2),
    isBoundedUnder_of_eventually_ge (h_ev.mono fun _ hx ↦ hx.2.2.2.2.1)⟩

/-- Equivalence between the logarithmic covering asymptotics and `(n : ℝ) - liminf/limsup` of the
logarithmic thickening volume ratio on `𝓝[>] 0`. -/
private lemma log_volume_thickening_lim_eq {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω_bdd : Bornology.IsBounded ω)
    (hω_ne : ω.Nonempty) :
    let g : ℝ → ℝ := fun r ↦ Real.log ((volume (Metric.thickening r ω)).toReal) / Real.log r
    let N : ℝ → ℕ := fun r ↦ (Metric.coveringNumber (Real.toNNReal r) ω).toNat
    let h : ℝ → ℝ := fun r ↦ Real.log (N r : ℝ) / (-Real.log r)
    limsup h (𝓝[>] 0) = (n : ℝ) - liminf g (𝓝[>] 0) ∧
    liminf h (𝓝[>] 0) = (n : ℝ) - limsup g (𝓝[>] 0) ∧
    0 ≤ (n : ℝ) - liminf g (𝓝[>] 0) ∧
    0 ≤ (n : ℝ) - limsup g (𝓝[>] 0) ∧
    (∀ᶠ r in 𝓝[>] 0, 0 ≤ h r) ∧
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) h ∧
    IsBoundedUnder (· ≥ ·) (𝓝[>] 0) h := by
  intro g N h
  obtain ⟨hlo, hhi, hh_nn, hh_le, hh_ge, hg_le, hg_ge⟩ :=
    log_volume_thickening_bounds hω_bdd hω_ne
  have hk_le : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun r ↦ (n : ℝ) - g r) := by
    rcases hg_ge with ⟨b, hb⟩
    rw [eventually_map] at hb
    refine ⟨(n : ℝ) - b, ?_⟩
    rw [eventually_map]
    filter_upwards [hb] with r hr
    linarith
  have hk_ge : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (fun r ↦ (n : ℝ) - g r) := by
    rcases hg_le with ⟨b, hb⟩
    rw [eventually_map] at hb
    refine ⟨(n : ℝ) - b, ?_⟩
    rw [eventually_map]
    filter_upwards [hb] with r hr
    change (n : ℝ) - b ≤ (n : ℝ) - g r
    linarith
  obtain ⟨hsup_eq, hinf_eq⟩ := limsup_liminf_eq_of_add_tendsto_zero hh_le hh_ge hk_le hk_ge
    (tendsto_const_div_neg_log _) (tendsto_const_div_neg_log _) hlo hhi
  have hsup_sub : limsup h (𝓝[>] 0) = (n : ℝ) - liminf g (𝓝[>] 0) :=
    hsup_eq.symm.trans (limsup_const_sub (𝓝[>] 0) g (n : ℝ) hg_le.isCoboundedUnder_ge hg_ge)
  have hinf_sub : liminf h (𝓝[>] 0) = (n : ℝ) - limsup g (𝓝[>] 0) :=
    hinf_eq.symm.trans (liminf_const_sub (𝓝[>] 0) g (n : ℝ) hg_le hg_ge.isCoboundedUnder_le)
  have hinf_nn : 0 ≤ (n : ℝ) - limsup g (𝓝[>] 0) := by
    rw [← hinf_sub]
    exact le_liminf_of_le hh_le.isCoboundedUnder_ge hh_nn
  have hsup_nn : 0 ≤ (n : ℝ) - liminf g (𝓝[>] 0) := by
    rw [← hsup_sub]
    exact le_limsup_of_frequently_le hh_nn.frequently hh_le
  exact ⟨hsup_sub, hinf_sub, hsup_nn, hinf_nn, hh_nn, hh_le, hh_ge⟩

/-- Exact Minkowski volume formula for upper box-counting dimension in `[0, ∞]`: for any bounded
nonempty subset $\omega \subseteq \mathbb{R}^n$, `Metric.upperBoxDim ω` equals
`ENNReal.ofReal (n - liminf_{r → 0⁺} log (volume (thickening r ω)).toReal / log r)`. -/
theorem upperBoxDim_eq_ofReal_dim_sub_liminf_log_volume {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω_bdd : Bornology.IsBounded ω)
    (hω_ne : ω.Nonempty) :
    Metric.upperBoxDim ω =
      ENNReal.ofReal ((n : ℝ) -
        Filter.liminf (fun r : ℝ ↦
          Real.log ((volume (Metric.thickening r ω)).toReal) / Real.log r) (𝓝[>] 0)) := by
  let N : ℝ → ℕ := fun r ↦ (Metric.coveringNumber (Real.toNNReal r) ω).toNat
  let h : ℝ → ℝ := fun r ↦ Real.log (N r : ℝ) / (-Real.log r)
  have hup_eq : Metric.upperBoxDim ω =
      limsup (fun r : ℝ ↦ ENNReal.ofReal (h r)) (𝓝[>] 0) := by
    refine Metric.upperBoxDim_eq_limsup_log_div_neg_log hω_bdd one_pos one_pos one_pos
      (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ ?_)
    · have hcov_ne : Metric.coveringNumber (Real.toNNReal ρ) ω ≠ ⊤ :=
        Metric.coveringNumber_ne_top_of_isBounded hω_bdd (Real.toNNReal_pos.mpr hρ.1)
      have hnat : (N ρ : ℕ∞) = Metric.coveringNumber (Real.toNNReal ρ) ω := by
        dsimp [N]
        exact ENat.natCast_toNat hcov_ne
      rw [one_mul]
      exact hnat.ge
    · have hcov_ne : Metric.coveringNumber (Real.toNNReal ρ) ω ≠ ⊤ :=
        Metric.coveringNumber_ne_top_of_isBounded hω_bdd (Real.toNNReal_pos.mpr hρ.1)
      have hnat : (N ρ : ℕ∞) = Metric.coveringNumber (Real.toNNReal ρ) ω := by
        dsimp [N]
        exact ENat.natCast_toNat hcov_ne
      rw [one_mul, hnat]
      exact Metric.coveringNumber_le_packingNumber _ _
  obtain ⟨hsup_sub, _, _, _, _, hh_le, hh_ge⟩ := log_volume_thickening_lim_eq hω_bdd hω_ne
  rw [hup_eq, ← ENNReal.ofReal_limsup hh_ge.isCoboundedUnder_le hh_le, hsup_sub]

/-- Real-valued Minkowski volume formula for upper box-counting dimension: for any bounded nonempty
subset $\omega \subseteq \mathbb{R}^n$, `(Metric.upperBoxDim ω).toReal` equals
`n - liminf_{r → 0⁺} log (volume (thickening r ω)).toReal / log r`. -/
theorem upperBoxDim_eq_dim_sub_liminf_log_volume {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω_bdd : Bornology.IsBounded ω)
    (hω_ne : ω.Nonempty) :
    (Metric.upperBoxDim ω).toReal = (n : ℝ) -
      Filter.liminf (fun r : ℝ ↦
        Real.log ((volume (Metric.thickening r ω)).toReal) / Real.log r) (𝓝[>] 0) := by
  obtain ⟨_, _, hsup_nn, _⟩ := log_volume_thickening_lim_eq hω_bdd hω_ne
  rw [upperBoxDim_eq_ofReal_dim_sub_liminf_log_volume hω_bdd hω_ne, ENNReal.toReal_ofReal hsup_nn]

/-- Exact Minkowski volume formula for lower box-counting dimension in `[0, ∞]`: for any bounded
nonempty subset $\omega \subseteq \mathbb{R}^n$, `Metric.lowerBoxDim ω` equals
`ENNReal.ofReal (n - limsup_{r → 0⁺} log (volume (thickening r ω)).toReal / log r)`. -/
theorem lowerBoxDim_eq_ofReal_dim_sub_limsup_log_volume {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω_bdd : Bornology.IsBounded ω)
    (hω_ne : ω.Nonempty) :
    Metric.lowerBoxDim ω =
      ENNReal.ofReal ((n : ℝ) -
        Filter.limsup (fun r : ℝ ↦
          Real.log ((volume (Metric.thickening r ω)).toReal) / Real.log r) (𝓝[>] 0)) := by
  let N : ℝ → ℕ := fun r ↦ (Metric.coveringNumber (Real.toNNReal r) ω).toNat
  let h : ℝ → ℝ := fun r ↦ Real.log (N r : ℝ) / (-Real.log r)
  have hlow_eq : Metric.lowerBoxDim ω =
      liminf (fun r : ℝ ↦ ENNReal.ofReal (h r)) (𝓝[>] 0) := by
    refine Metric.lowerBoxDim_eq_liminf_log_div_neg_log hω_bdd one_pos one_pos one_pos
      (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ ?_)
    · have hcov_ne : Metric.coveringNumber (Real.toNNReal ρ) ω ≠ ⊤ :=
        Metric.coveringNumber_ne_top_of_isBounded hω_bdd (Real.toNNReal_pos.mpr hρ.1)
      have hnat : (N ρ : ℕ∞) = Metric.coveringNumber (Real.toNNReal ρ) ω := by
        dsimp [N]
        exact ENat.natCast_toNat hcov_ne
      rw [one_mul]
      exact hnat.ge
    · have hcov_ne : Metric.coveringNumber (Real.toNNReal ρ) ω ≠ ⊤ :=
        Metric.coveringNumber_ne_top_of_isBounded hω_bdd (Real.toNNReal_pos.mpr hρ.1)
      have hnat : (N ρ : ℕ∞) = Metric.coveringNumber (Real.toNNReal ρ) ω := by
        dsimp [N]
        exact ENat.natCast_toNat hcov_ne
      rw [one_mul, hnat]
      exact Metric.coveringNumber_le_packingNumber _ _
  obtain ⟨_, hinf_sub, _, _, hh_nn, hh_le, _⟩ := log_volume_thickening_lim_eq hω_bdd hω_ne
  rw [hlow_eq, ← ofReal_liminf hh_nn hh_le, hinf_sub]

/-- Real-valued Minkowski volume formula for lower box-counting dimension: for any bounded nonempty
subset $\omega \subseteq \mathbb{R}^n$, `(Metric.lowerBoxDim ω).toReal` equals
`n - limsup_{r → 0⁺} log (volume (thickening r ω)).toReal / log r`. -/
theorem lowerBoxDim_eq_dim_sub_limsup_log_volume {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω_bdd : Bornology.IsBounded ω)
    (hω_ne : ω.Nonempty) :
    (Metric.lowerBoxDim ω).toReal = (n : ℝ) -
      Filter.limsup (fun r : ℝ ↦
        Real.log ((volume (Metric.thickening r ω)).toReal) / Real.log r) (𝓝[>] 0) := by
  obtain ⟨_, _, _, hinf_nn, _⟩ := log_volume_thickening_lim_eq hω_bdd hω_ne
  rw [lowerBoxDim_eq_ofReal_dim_sub_limsup_log_volume hω_bdd hω_ne, ENNReal.toReal_ofReal hinf_nn]

/-! ### Finite $k$-Dimensional Upper Minkowski Volume Criteria -/

/-- A small-scale upper volume bound `(volume (thickening r ω)).toReal ≤ C * r ^ (n - k)` with
$k \ge 0$ implies `Metric.HasBoxScaling C' (Real.toNNReal k) ω` for a finite prefactor $C'$. -/
theorem hasBoxScaling_of_volume_thickening_le {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : Bornology.IsBounded ω)
    {k C : ℝ} (hk : 0 ≤ k)
    (hC : ∀ᶠ r in 𝓝[>] 0, (volume (Metric.thickening r ω)).toReal ≤ C * r ^ ((n : ℝ) - k)) :
    ∃ C' : ℝ≥0, Metric.HasBoxScaling C' (Real.toNNReal k) ω := by
  rcases (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hC with ⟨r₀, hr₀, hr₀_bound⟩
  let ωn : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hωn_pos : 0 < ωn :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  let δ : ℝ := min r₀ 1
  have hδ_pos : 0 < δ := lt_min hr₀ zero_lt_one
  let ε₀ : ℝ≥0 := Real.toNNReal (δ / 2)
  have hε₀_pos : 0 < ε₀ := Real.toNNReal_pos.mpr (half_pos hδ_pos)
  have hcov_ε₀_ne : Metric.coveringNumber ε₀ ω ≠ ⊤ :=
    Metric.coveringNumber_ne_top_of_isBounded hω hε₀_pos
  let C₁ : ℝ≥0 := Real.toNNReal ((2 : ℝ) ^ n * max C 0 / ωn)
  let C₂ : ℝ≥0 := (Metric.coveringNumber ε₀ ω).toNat
  refine ⟨max C₁ C₂, Metric.hasBoxScaling_iff.mpr ⟨hω, fun ε hε0 hε1 ↦ ?_⟩⟩
  have hcov_ne : Metric.coveringNumber ε ω ≠ ⊤ :=
    Metric.coveringNumber_ne_top_of_isBounded hω hε0
  have hN_coe : ((Metric.coveringNumber ε ω).toNat : ℝ≥0∞) =
      (Metric.coveringNumber ε ω : ℝ≥0∞) := by
    rw [← ENat.toENNReal_coe, ENat.natCast_toNat hcov_ne]
  have hk_coe : (Real.toNNReal k : ℝ) = k := Real.coe_toNNReal k hk
  rw [← hN_coe, ← ENNReal.ofReal_natCast]
  refine (ENNReal.ofReal_le_ofReal (?_ : ((Metric.coveringNumber ε ω).toNat : ℝ) ≤
    ((max C₁ C₂ : ℝ≥0) : ℝ) * (ε : ℝ)⁻¹ ^ k)).trans_eq ?_
  swap
  · conv_lhs => rw [← hk_coe, ← NNReal.coe_inv, ← NNReal.coe_rpow, ← NNReal.coe_mul]
    exact ENNReal.ofReal_coe_nnreal
  by_cases hε_lt : (ε : ℝ) < δ
  · have hε_pos : (0 : ℝ) < ε := hε0
    have hε_r₀ : (ε : ℝ) ∈ Ioo 0 r₀ := ⟨hε_pos, hε_lt.trans_le (min_le_left r₀ 1)⟩
    have hsand := (real_coveringNumber_sandwich hω hε_pos).1
    have hsand' : ((Metric.coveringNumber ε ω).toNat : ℝ) *
        ((1 / 2 : ℝ) ^ n * ωn * (ε : ℝ) ^ n) ≤ (volume (Metric.thickening (ε : ℝ) ω)).toReal := by
      simpa [Real.toNNReal_coe] using hsand
    have hV_le : (volume (Metric.thickening (ε : ℝ) ω)).toReal ≤
        max C 0 * (ε : ℝ) ^ ((n : ℝ) - k) :=
      (hr₀_bound hε_r₀).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hε_pos.le _))
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ n * ωn * (ε : ℝ) ^ n := by positivity
    have h_le_C₁ : ((Metric.coveringNumber ε ω).toNat : ℝ) ≤ (C₁ : ℝ) * (ε : ℝ)⁻¹ ^ k := by
      rw [Real.coe_toNNReal _ (by positivity)]
      calc
        ((Metric.coveringNumber ε ω).toNat : ℝ)
          ≤ max C 0 * (ε : ℝ) ^ ((n : ℝ) - k) / ((1 / 2 : ℝ) ^ n * ωn * (ε : ℝ) ^ n) :=
            (le_div_iff₀ hpow_pos).mpr (hsand'.trans hV_le)
        _ = ((2 : ℝ) ^ n * max C 0 / ωn) * (ε : ℝ)⁻¹ ^ k := by
            rw [Real.rpow_sub hε_pos, Real.rpow_natCast, Real.inv_rpow hε_pos.le, one_div, inv_pow]
            have hε_ne : (ε : ℝ) ^ n ≠ 0 := (pow_pos hε_pos n).ne'
            field_simp [hωn_pos.ne', hε_ne]
    exact h_le_C₁.trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (le_max_left C₁ C₂)) (Real.rpow_nonneg (inv_nonneg.mpr hε_pos.le) k))
  · push Not at hε_lt
    have hε₀_le : ε₀ ≤ ε := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (half_pos hδ_pos).le]
      linarith
    have hcov_mono : (Metric.coveringNumber ε ω).toNat ≤ (Metric.coveringNumber ε₀ ω).toNat :=
      ENat.toNat_le_toNat (Metric.coveringNumber_anti hε₀_le) hcov_ε₀_ne
    have h1_le : (1 : ℝ) ≤ (ε : ℝ)⁻¹ ^ k :=
      Real.one_le_rpow ((one_le_inv₀ (NNReal.coe_pos.mpr hε0)).mpr hε1) hk
    calc
      ((Metric.coveringNumber ε ω).toNat : ℝ)
        ≤ (C₂ : ℝ) := by
          dsimp [C₂]
          exact_mod_cast hcov_mono
      _ ≤ (max C₁ C₂ : ℝ≥0) := NNReal.coe_le_coe.mpr (le_max_right C₁ C₂)
      _ = ((max C₁ C₂ : ℝ≥0) : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((max C₁ C₂ : ℝ≥0) : ℝ) * (ε : ℝ)⁻¹ ^ k :=
          mul_le_mul_of_nonneg_left h1_le (NNReal.coe_nonneg _)

/-- Upper box-counting dimension bound from $k$-dimensional Minkowski volume decay: for any bounded
subset $\omega \subseteq \mathbb{R}^n$ and any $k \in \mathbb{R}$, if
`(volume (Metric.thickening r ω)).toReal ≤ C * r ^ (n - k)` eventually as $r \to 0^+$, then
`Metric.upperBoxDim ω ≤ ENNReal.ofReal k`. -/
theorem upperBoxDim_le_of_finiteDim {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : Bornology.IsBounded ω) {k : ℝ}
    (hC : ∃ C : ℝ, ∀ᶠ r in 𝓝[>] 0,
      (volume (Metric.thickening r ω)).toReal ≤ C * r ^ ((n : ℝ) - k)) :
    Metric.upperBoxDim ω ≤ ENNReal.ofReal k := by
  rcases ω.eq_empty_or_nonempty with rfl | hω_ne
  · simp
  obtain ⟨C, hC_ev⟩ := hC
  have hk_nonneg : 0 ≤ k := by
    by_contra! hk_neg
    have hneg_pos : 0 < -k := neg_pos.mpr hk_neg
    let ωn : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
    have hωn_pos : 0 < ωn :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        Metric.isBounded_ball.measure_lt_top.ne
    obtain ⟨x₀, hx₀⟩ := hω_ne
    have hle_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ωn ≤ C * r ^ (-k) := by
      filter_upwards [hC_ev, self_mem_nhdsWithin] with r hr hrt
      have hr0 : 0 < r := hrt
      have hBx : volume (Metric.ball x₀ r) ≤ volume (Metric.thickening r ω) :=
        measure_mono (Metric.ball_subset_thickening hx₀ r)
      have hBx_eq : volume (Metric.ball x₀ r) = ENNReal.ofReal (ωn * r ^ n) := by
        rw [Measure.addHaar_ball_of_pos volume x₀ hr0, finrank_euclideanSpace_fin,
          ← ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne,
          ← ENNReal.ofReal_mul (pow_nonneg hr0.le n), mul_comm]
      have hBx_real : ωn * r ^ n ≤ (volume (Metric.thickening r ω)).toReal := by
        have := ENNReal.toReal_mono (volume_thickening_lt_top hω r).ne (hBx_eq ▸ hBx)
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hprod := hBx_real.trans hr
      have hrn_pos : 0 < r ^ (n : ℝ) := Real.rpow_pos_of_pos hr0 n
      rw [← Real.rpow_natCast r n, Real.rpow_sub hr0, div_eq_mul_inv, ← Real.rpow_neg hr0.le,
        mul_left_comm, mul_comm (r ^ (n : ℝ)) _] at hprod
      exact le_of_mul_le_mul_right hprod hrn_pos
    have htend : Tendsto (fun r : ℝ ↦ C * r ^ (-k)) (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun r : ℝ ↦ r ^ (-k)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Real.zero_rpow hneg_pos.ne'] using
          (Real.continuousAt_rpow_const 0 (-k) (Or.inr hneg_pos.le)).tendsto.mono_left
            nhdsWithin_le_nhds
      simpa only [mul_zero] using hpow.const_mul C
    exact absurd (ge_of_tendsto htend hle_ev) hωn_pos.not_ge
  obtain ⟨C', hC'⟩ := hasBoxScaling_of_volume_thickening_le hω hk_nonneg hC_ev
  simpa only [ENNReal.ofReal] using Metric.upperBoxDim_le_of_hasBoxScaling hC'

/-- Real-valued upper box-counting dimension bound from $k$-dimensional Minkowski volume decay
when $0 \le k$. -/
theorem toReal_upperBoxDim_le_of_finiteDim {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : Bornology.IsBounded ω) {k : ℝ} (hk : 0 ≤ k)
    (hC : ∃ C : ℝ, ∀ᶠ r in 𝓝[>] 0,
      (volume (Metric.thickening r ω)).toReal ≤ C * r ^ ((n : ℝ) - k)) :
    (Metric.upperBoxDim ω).toReal ≤ k :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (upperBoxDim_le_of_finiteDim hω hC)).trans_eq
    (ENNReal.toReal_ofReal hk)

/-- Upper box-counting dimension bound from finite upper $k$-dimensional Minkowski content
`limsup_{r → 0⁺} ofReal ((volume (thickening r ω)).toReal / r ^ (n - k)) < ⊤`. -/
theorem upperBoxDim_le_of_limsup_volume_div_rpow_lt_top {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : Bornology.IsBounded ω) {k : ℝ}
    (hlim : Filter.limsup (fun r : ℝ ↦
      ENNReal.ofReal ((volume (Metric.thickening r ω)).toReal / r ^ ((n : ℝ) - k)))
        (𝓝[>] 0) < ⊤) :
    Metric.upperBoxDim ω ≤ ENNReal.ofReal k := by
  obtain ⟨b, -, hb, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlim
  have hev := eventually_lt_of_limsup_lt hb (by isBoundedDefault)
  refine upperBoxDim_le_of_finiteDim hω ⟨b, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with r hr hrt
  have hr0 : 0 < r := hrt
  have hrpow_pos : 0 < r ^ ((n : ℝ) - k) := Real.rpow_pos_of_pos hr0 _
  have hle : (volume (Metric.thickening r ω)).toReal / r ^ ((n : ℝ) - k) ≤ b := by
    by_contra! hgt
    exact hr.not_ge (ENNReal.ofReal_le_ofReal hgt.le)
  exact (div_le_iff₀ hrpow_pos).mp hle

/-- Real-valued upper box-counting dimension bound from finite upper $k$-dimensional Minkowski
content when $0 \le k$. -/
theorem toReal_upperBoxDim_le_of_limsup_volume_div_rpow_lt_top {n : ℕ}
    {ω : Set (EuclideanSpace ℝ (Fin n))} (hω : Bornology.IsBounded ω) {k : ℝ} (hk : 0 ≤ k)
    (hlim : Filter.limsup (fun r : ℝ ↦
      ENNReal.ofReal ((volume (Metric.thickening r ω)).toReal / r ^ ((n : ℝ) - k)))
        (𝓝[>] 0) < ⊤) :
    (Metric.upperBoxDim ω).toReal ≤ k :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (upperBoxDim_le_of_limsup_volume_div_rpow_lt_top hω hlim)).trans_eq (ENNReal.toReal_ofReal hk)

end BoxDimensionFormulas

/-! ### Concrete Positive, Negative, and Dimensional Sharpness Witnesses -/

section Witnesses

private lemma volume_ball_fin_one {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r) = ENNReal.ofReal (2 * r) := by
  rw [EuclideanSpace.volume_ball (Fin 1) 0 r, Fintype.card_fin]
  have hgam : Real.Gamma ((1 : ℕ) / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Nat.cast_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hcoef : Real.sqrt Real.pi ^ 1 / Real.Gamma ((1 : ℕ) / 2 + 1) = 2 := by
    rw [pow_one, hgam]
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hpi]
  rw [pow_one, hcoef, ← ENNReal.ofReal_mul hr, mul_comm]

/-- On $\mathbb{R}^1$, the logarithmic volume ratio of the $r$-thickening of `{0}` converges to
$1$ as $r \to 0^+$. -/
theorem tendsto_log_volume_thickening_div_log_singleton_fin_one :
    Tendsto (fun r : ℝ ↦
      Real.log ((volume (Metric.thickening r ({0} : Set (EuclideanSpace ℝ (Fin 1))))).toReal) /
        Real.log r) (𝓝[>] 0) (𝓝 1) := by
  have hcongr : (fun r : ℝ ↦
      Real.log ((volume (Metric.thickening r ({0} : Set (EuclideanSpace ℝ (Fin 1))))).toReal) /
        Real.log r) =ᶠ[𝓝[>] 0] fun r : ℝ ↦ 1 + Real.log 2 / Real.log r := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := hr.2
    have hlogr_ne : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
    have hvol : (volume (Metric.thickening r ({0} : Set (EuclideanSpace ℝ (Fin 1))))).toReal =
        2 * r := by
      rw [Metric.thickening_singleton, volume_ball_fin_one hr0.le,
        ENNReal.toReal_ofReal (by positivity)]
    rw [hvol, Real.log_mul two_ne_zero hr0.ne', add_div, div_self hlogr_ne, add_comm]
  have htend : Tendsto (fun r : ℝ ↦ 1 + Real.log 2 / Real.log r) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_log (Real.log 2))
  exact htend.congr' hcongr.symm

/-- On $\mathbb{R}^1$, the singleton `{0}` has Minkowski volume dimension $1 - 1 = 0$, matching
`Metric.upperBoxDim {0} = 0` and `Metric.lowerBoxDim {0} = 0`, while its outer $r$-shell has
positive volume for every $r > 0$. -/
theorem minkowskiVolumeDim_singleton_fin_one :
    ((1 : ℝ) - Filter.liminf (fun r : ℝ ↦
      Real.log ((volume (Metric.thickening r ({0} : Set (EuclideanSpace ℝ (Fin 1))))).toReal) /
        Real.log r) (𝓝[>] 0) = 0) ∧
    ((1 : ℝ) - Filter.limsup (fun r : ℝ ↦
      Real.log ((volume (Metric.thickening r ({0} : Set (EuclideanSpace ℝ (Fin 1))))).toReal) /
        Real.log r) (𝓝[>] 0) = 0) ∧
    Metric.upperBoxDim ({0} : Set (EuclideanSpace ℝ (Fin 1))) = 0 ∧
    Metric.lowerBoxDim ({0} : Set (EuclideanSpace ℝ (Fin 1))) = 0 ∧
    ∀ r : ℝ, 0 < r →
      0 < volume (Metric.thickening r ({0} : Set (EuclideanSpace ℝ (Fin 1))) \ {0}) := by
  refine ⟨?_, ?_, Metric.upperBoxDim_singleton 0, Metric.lowerBoxDim_singleton 0, fun r hr ↦ ?_⟩
  · rw [tendsto_log_volume_thickening_div_log_singleton_fin_one.liminf_eq, sub_self]
  · rw [tendsto_log_volume_thickening_div_log_singleton_fin_one.limsup_eq, sub_self]
  · exact volume_thickening_sdiff_pos le_rfl isBounded_singleton (singleton_nonempty 0) hr

/-- Exact Lebesgue volume of the $r$-thickening ($r > 0$) of the unit interval
`{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 1}` in $\mathbb{R}^1$. -/
theorem volume_thickening_unitInterval_fin_one {r : ℝ} (hr : 0 < r) :
    volume (Metric.thickening r {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1}) =
      ENNReal.ofReal (1 + 2 * r) := by
  let I₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_apply : ∀ x : EuclideanSpace ℝ (Fin 1), e x = x 0 := fun _ ↦ rfl
  have hthick_eq : Metric.thickening r I₁ = e ⁻¹' Ioo (-r) (1 + r) := by
    ext x
    rw [mem_preimage, he_apply, Metric.mem_thickening_iff]
    have hdist_eq : ∀ y : EuclideanSpace ℝ (Fin 1), dist x y = |x 0 - y 0| := fun y ↦ by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq,
        Real.sqrt_sq (abs_nonneg _)]
    simp_rw [hdist_eq]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp hxy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · intro hx
      let t : ℝ := max 0 (min 1 (x 0))
      let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ t)
      have hy0 : y 0 = t := rfl
      have hyI : y ∈ I₁ := by
        change y 0 ∈ Icc (0 : ℝ) 1
        rw [hy0]
        exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      refine ⟨y, hyI, ?_⟩
      rw [hy0, abs_sub_lt_iff]
      rcases le_total (x 0) 0 with hx0 | hx0
      · have ht0 : t = 0 := max_eq_left (min_le_right 1 (x 0) |>.trans hx0)
        rw [ht0]
        constructor <;> linarith [hx.1, hx.2]
      · rcases le_total (x 0) 1 with hx1 | hx1
        · have ht1 : t = x 0 := by
            dsimp [t]
            rw [min_eq_right hx1, max_eq_right hx0]
          rw [ht1]
          constructor <;> linarith
        · have ht1 : t = 1 := by
            dsimp [t]
            rw [min_eq_left hx1, max_eq_right zero_le_one]
          rw [ht1]
          constructor <;> linarith [hx.1, hx.2]
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  rw [hthick_eq, he_mp.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
  congr 1
  ring

/-- On $\mathbb{R}^1$, the logarithmic volume ratio of the $r$-thickening of `[0, 1]` converges to
$0$ as $r \to 0^+$. -/
theorem tendsto_log_volume_thickening_div_log_unitInterval_fin_one :
    Tendsto (fun r : ℝ ↦
      Real.log ((volume (Metric.thickening r
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1})).toReal) / Real.log r)
      (𝓝[>] 0) (𝓝 0) := by
  have hcongr : (fun r : ℝ ↦
      Real.log ((volume (Metric.thickening r
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1})).toReal) / Real.log r) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ Real.log (1 + 2 * r) / Real.log r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    rw [volume_thickening_unitInterval_fin_one hr0, ENNReal.toReal_ofReal (by positivity)]
  have hnum : Tendsto (fun r : ℝ ↦ Real.log (1 + 2 * r)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ Real.log (1 + 2 * r)) 0 :=
      (Real.continuousAt_log (by norm_num)).comp
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt)
    have htend : Tendsto (fun r : ℝ ↦ Real.log (1 + 2 * r)) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero, add_zero, Real.log_one] using hcont.tendsto
    exact htend.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun r : ℝ ↦ Real.log (1 + 2 * r) / Real.log r) (𝓝[>] 0) (𝓝 0) :=
    hnum.div_atBot Real.tendsto_log_nhdsGT_zero
  exact hdiv.congr' hcongr.symm

private lemma isBounded_unitInterval_fin_one :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
    Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _), abs_le]
  exact ⟨by linarith [hx.1], hx.2⟩

/-- On $\mathbb{R}^1$, the unit interval `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 1}` has
upper box-counting dimension $1$ (computed directly via Minkowski volume). -/
theorem upperBoxDim_unitInterval_fin_one :
    Metric.upperBoxDim {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} = 1 := by
  let I₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
  have hne : I₁.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  rw [upperBoxDim_eq_ofReal_dim_sub_liminf_log_volume isBounded_unitInterval_fin_one hne,
    tendsto_log_volume_thickening_div_log_unitInterval_fin_one.liminf_eq]
  norm_num

/-- On $\mathbb{R}^1$, the unit interval `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 1}` has
lower box-counting dimension $1$ (computed directly via Minkowski volume). -/
theorem lowerBoxDim_unitInterval_fin_one :
    Metric.lowerBoxDim {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} = 1 := by
  let I₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
  have hne : I₁.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  rw [lowerBoxDim_eq_ofReal_dim_sub_limsup_log_volume isBounded_unitInterval_fin_one hne,
    tendsto_log_volume_thickening_div_log_unitInterval_fin_one.limsup_eq]
  norm_num

/-- On $\mathbb{R}^1$, the outer $r$-shell of the unit interval has strictly positive volume for
every $r > 0$. -/
theorem volume_thickening_sdiff_unitInterval_fin_one {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.thickening r {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} \
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1}) :=
  volume_thickening_sdiff_pos le_rfl isBounded_unitInterval_fin_one
    ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hr

/-- Unbounded negative witness on $\mathbb{R}^1$: `Set.univ` has upper box-counting dimension
`⊤`. -/
theorem upperBoxDim_univ_fin_one :
    Metric.upperBoxDim (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ :=
  Metric.upperBoxDim_eq_top_of_not_isBounded
    (NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 1)))

/-- Unbounded negative witness on $\mathbb{R}^1$: `Set.univ` has lower box-counting dimension
`⊤`. -/
theorem lowerBoxDim_univ_fin_one :
    Metric.lowerBoxDim (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ :=
  Metric.lowerBoxDim_eq_top_of_not_isBounded
    (NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 1)))

/-- Unbounded negative witness on $\mathbb{R}^1$: for every $r > 0$, the $r$-thickening of
`Set.univ` has infinite Lebesgue volume. -/
theorem volume_thickening_univ_fin_one {r : ℝ} (hr : 0 < r) :
    volume (Metric.thickening r (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) = ⊤ := by
  have huniv : Metric.thickening r (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = Set.univ :=
    eq_univ_iff_forall.mpr fun x ↦ Metric.self_subset_thickening hr Set.univ (mem_univ x)
  rw [huniv]
  by_contra! hne
  let R : ℝ := (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))).toReal + 1
  have hball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R) ≤
      volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
    measure_mono (subset_univ _)
  rw [volume_ball_fin_one (by positivity), ← ENNReal.ofReal_toReal hne,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hball
  linarith [ENNReal.toReal_nonneg (a := volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1))))]

/-- Dimension sharpness witness for `PaperLib.EuclideanSpace.volume_thickening_sdiff_pos`: when
$n = 0$, `{0}` is compact and nonempty in `EuclideanSpace ℝ (Fin 0)`, yet its outer shell
`Metric.thickening r {0} \ {0}` is empty and hence has volume `0` for all $r \in \mathbb{R}$. -/
theorem volume_thickening_sdiff_singleton_fin_zero (r : ℝ) :
    volume (Metric.thickening r ({0} : Set (EuclideanSpace ℝ (Fin 0))) \ {0}) = 0 := by
  have hemp : Metric.thickening r ({0} : Set (EuclideanSpace ℝ (Fin 0))) \ {0} = ∅ := by
    ext x
    simp [Subsingleton.elim x 0]
  rw [hemp, measure_empty]

end Witnesses

end PaperLib.EuclideanSpace
