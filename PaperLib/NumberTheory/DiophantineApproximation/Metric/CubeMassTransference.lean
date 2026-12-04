module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import PaperLib.MeasureTheory.Integral.PeriodicCube

import Mathlib.Data.Nat.Nth
import PaperLib.MeasureTheory.Geometric.MassTransference

/-!
# Mass Transference on the Euclidean Unit Cube

Specialization of the Beresnevich--Velani Mass Transference Principle (2006) to the canonical
closed unit cube `MeasureTheory.unitCube d = [0, 1]^d` in `EuclideanSpace ℝ (Fin d)` and the
unit interval $[0, 1] \subseteq \mathbb{R}$ for power-law ball dilations $r_n^{\alpha / d}$ and
$r_n^\alpha$ ($0 < \alpha < d$), together with closed-set $\limsup$ containment and a sharpness
counterexample (under standard Lean axioms) at the degenerate endpoint $\alpha = 0$.

## Main results

- `PaperLib.MeasureTheory.dimH_unitCube`: Hausdorff dimension of `MeasureTheory.unitCube d`
  equals $d$.
- `PaperLib.MeasureTheory.limsup_ball_subset_of_isClosed`,
  `PaperLib.MeasureTheory.limsup_ball_subset_unitCube`,
  `PaperLib.MeasureTheory.unitCube_inter_limsup_ball_eq_self`: closed-set $\limsup$ containment
  for shrinking balls.
- `PaperLib.MeasureTheory.beresnevich_velani_unitCube_rpow_div`,
  `PaperLib.MeasureTheory.beresnevich_velani_unitCube_rpow_div_of_volume_eq_one`,
  `PaperLib.MeasureTheory.beresnevich_velani_unitCube_rpow`,
  `PaperLib.MeasureTheory.beresnevich_velani_unitCube_rpow_of_volume_eq_one`,
  `PaperLib.MeasureTheory.beresnevich_velani_Icc_rpow`,
  `PaperLib.MeasureTheory.beresnevich_velani_Icc_rpow_of_volume_eq_one`: Beresnevich--Velani
  mass transference bounds on `[0, 1]^d` and `[0, 1]`.
- `PaperLib.MeasureTheory.exists_ball_seq_Icc_rpow_zero_hausdorffMeasure_ne_top`: endpoint
  counterexample at $\alpha = 0$.

## References

- V. V. Beresnevich and S. L. Velani, *A mass transference principle and the Duffin–Schaeffer
  conjecture for Hausdorff measures*, Ann. of Math. (2) 164 (2006), no. 3, 971–992,
  DOI: `10.4007/annals.2006.164.971`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Stud. Adv. Math.,
  Cambridge University Press, 1995, DOI: `10.1017/cbo9780511623813`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Hausdorff Dimension of the Canonical Unit Cube and Closed-Set Limsup Containment -/

section LimsupContainment

/-- The Hausdorff dimension of the canonical unit cube `MeasureTheory.unitCube d` equals $d$. -/
theorem dimH_unitCube (d : ℕ) : dimH (unitCube d) = d :=
  dimH_euclideanUnitCube d

/-- In any pseudometric space $X$, if $K \subseteq X$ is closed, $x_n \in K$ for all $n$, and
$\rho_n \to 0$, then $\limsup_{n \to \infty} B(x_n, \rho_n) \subseteq K$. -/
theorem limsup_ball_subset_of_isClosed {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : IsClosed K) {x : ℕ → X} (hx : ∀ n, x n ∈ K) {ρ : ℕ → ℝ}
    (hρ : Filter.Tendsto ρ Filter.atTop (𝓝 0)) :
    Filter.limsup (fun n ↦ Metric.ball (x n) (ρ n)) Filter.atTop ⊆ K := by
  intro y hy
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hy
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hy
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hρ.eventually (gt_mem_nhds hε))
  obtain ⟨n, hn, hyn⟩ := hy N
  exact ⟨x n, hx n, (Metric.mem_ball.mp hyn).trans (hN n hn)⟩

/-- Any $\limsup$ of open balls centered in `MeasureTheory.unitCube d` with radii tending
to $0$ is contained in `MeasureTheory.unitCube d`. -/
theorem limsup_ball_subset_unitCube {d : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ n, x n ∈ unitCube d) {ρ : ℕ → ℝ}
    (hρ : Filter.Tendsto ρ Filter.atTop (𝓝 0)) :
    Filter.limsup (fun n ↦ Metric.ball (x n) (ρ n)) Filter.atTop ⊆ unitCube d :=
  limsup_ball_subset_of_isClosed (isClosed_unitCube d) hx hρ

/-- Intersecting `MeasureTheory.unitCube d` with a $\limsup$ of open balls centered in
`MeasureTheory.unitCube d` whose radii tend to $0$ equals that $\limsup$ set. -/
theorem unitCube_inter_limsup_ball_eq_self {d : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ n, x n ∈ unitCube d) {ρ : ℕ → ℝ}
    (hρ : Filter.Tendsto ρ Filter.atTop (𝓝 0)) :
    unitCube d ∩ Filter.limsup (fun n ↦ Metric.ball (x n) (ρ n)) Filter.atTop =
      Filter.limsup (fun n ↦ Metric.ball (x n) (ρ n)) Filter.atTop :=
  Set.inter_eq_right.mpr (limsup_ball_subset_unitCube hx hρ)

end LimsupContainment

/-! ### Auxiliary Subsequence and Restriction Helpers -/

section AuxHelpers

private lemma measurableSet_limsup_openBall {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x : ℕ → X) (ρ : ℕ → ℝ) :
    MeasurableSet (Filter.limsup (fun n ↦ Metric.ball (x n) (ρ n)) Filter.atTop) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet

private lemma infinite_pos_of_measure_inter_limsup_eq_one {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {ν : Measure X} {K : Set X} {x : ℕ → X} {r ρ : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ r n) (hρ0 : ∀ n, r n = 0 → ρ n ≤ 0)
    (hfull : ν (K ∩ Filter.limsup (fun n ↦ Metric.ball (x n) (ρ n)) Filter.atTop) = 1) :
    (Set.ofPred fun n : ℕ ↦ 0 < r n).Infinite := by
  intro hfin
  have hne : (Filter.limsup (fun n ↦ Metric.ball (x n) (ρ n)) Filter.atTop).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.inter_empty, measure_empty] at hfull
    exact zero_ne_one hfull
  obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨y, hy⟩ := hne
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hy
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hy
  obtain ⟨n, hn, hyn⟩ := hy (N + 1)
  have hρ_pos : 0 < ρ n := dist_nonneg.trans_lt (Metric.mem_ball.mp hyn)
  have hr_pos : 0 < r n := (hr n).lt_of_ne' fun h0 ↦ (hρ0 n h0).not_gt hρ_pos
  exact Nat.not_succ_le_self N (hn.trans (hN hr_pos))

private lemma limsup_ball_nth_pos_eq {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {r ρ : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (hρ0 : ∀ n, r n = 0 → ρ n ≤ 0)
    (hinf : (Set.ofPred fun n : ℕ ↦ 0 < r n).Infinite) :
    Filter.limsup (fun i ↦ Metric.ball (x (Nat.nth (fun n ↦ 0 < r n) i))
      (ρ (Nat.nth (fun n ↦ 0 < r n) i))) Filter.atTop =
      Filter.limsup (fun n ↦ Metric.ball (x n) (ρ n)) Filter.atTop := by
  classical
  let φ : ℕ → ℕ := Nat.nth (fun n ↦ 0 < r n)
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat]
  ext y
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
  refine ⟨fun h N ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨i, hi, hyi⟩ := h N
    exact ⟨φ i, hi.trans (hφ_mono.id_le i), hyi⟩
  · obtain ⟨n, hn, hyn⟩ := h (φ M)
    have hρ_pos : 0 < ρ n := dist_nonneg.trans_lt (Metric.mem_ball.mp hyn)
    have hr_pos : 0 < r n := (hr n).lt_of_ne' fun h0 ↦ (hρ0 n h0).not_gt hρ_pos
    let i : ℕ := Nat.count (fun m ↦ 0 < r m) n
    have hφi : Nat.nth (fun m ↦ 0 < r m) i = n := Nat.nth_count hr_pos
    refine ⟨i, hφ_mono.le_iff_le.mp ?_, ?_⟩
    · dsimp only [φ]; rwa [hφi]
    · rwa [hφi]

private lemma restrict_ball_inter_eq_of_measure_inter_eq_one {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {K E : Set X} (hE_meas : MeasurableSet E)
    (hνK : ν K = 1) (hfull : ν (K ∩ E) = 1) (B : Set X) :
    (ν.restrict K) (B ∩ E) = (ν.restrict K) B := by
  have hadd := measure_inter_add_sdiff K hE_meas (μ := ν)
  rw [hfull, hνK] at hadd
  have hdiff : ν (K \ E) = 0 := (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)
  have hcompl : (ν.restrict K) Eᶜ = 0 := by
    rw [Measure.restrict_apply hE_meas.compl, Set.inter_comm]; exact hdiff
  rw [← Set.sdiff_compl, measure_sdiff_null hcompl]

private lemma antitoneOn_rpow_div_rpow {α s : ℝ} (hαs : α < s) :
    AntitoneOn (fun t : ℝ ↦ t ^ α / t ^ s) (Set.Ioi 0) := by
  intro a ha b hb hab
  have heq : ∀ t : ℝ, 0 < t → t ^ α / t ^ s = (t ^ (s - α))⁻¹ := fun t ht ↦ by
    rw [Real.rpow_sub ht, inv_div]
  dsimp only; rw [heq a ha, heq b hb]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _)
    (Real.rpow_le_rpow ha.le hab (sub_nonneg.mpr hαs.le))

private lemma dimH_and_hausdorffMeasure_of_eq_top {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {α : ℝ} (hα0 : 0 < α) {E : Set X} (htop : μH[α] E = ⊤) :
    ENNReal.ofReal α ≤ dimH E ∧ μH[α] E = ⊤ := by
  have htop_nn : μH[(⟨α, hα0.le⟩ : ℝ≥0)] E = ⊤ := by simpa only [NNReal.coe_mk] using htop
  rw [ENNReal.ofReal_eq_coe_nnreal hα0.le]
  exact ⟨le_dimH_of_hausdorffMeasure_eq_top htop_nn, htop⟩

end AuxHelpers

/-! ### Beresnevich--Velani Mass Transference on `[0, 1]^d` (`r_n ^ (α / d)`) -/

section UnitCubeRpowDiv

/-- **Beresnevich--Velani Mass Transference Principle on `[0, 1]^d` (`r_n ^ (α / d)` dilation)**.
For $0 < \alpha < d$, centers $x_n \in [0, 1]^d$, and nonnegative radii $r_n \to 0$, if
$\mathrm{vol}([0, 1]^d \cap \limsup_{n \to \infty} B(x_n, r_n^{\alpha / d})) = 1$, then
$\dim_{\mathrm{H}}(\limsup_{n \to \infty} B(x_n, r_n)) \ge \alpha$ and
$\mu_{\mathrm{H}}^\alpha(\limsup_{n \to \infty} B(x_n, r_n)) = \infty$. -/
theorem beresnevich_velani_unitCube_rpow_div {d : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hαd : α < d) {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ}
    (hx : ∀ n, x n ∈ unitCube d) (hr : ∀ n, 0 ≤ r n)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : volume (unitCube d ∩
      Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ (α / (d : ℝ)))) Filter.atTop) = 1) :
    ENNReal.ofReal α ≤ dimH (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) ∧
      μH[α] (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) = ⊤ := by
  classical
  have hd_pos : (0 : ℝ) < d := hα0.trans hαd
  have hdiv_pos : 0 < α / (d : ℝ) := div_pos hα0 hd_pos
  have hρ0_div : ∀ n, r n = 0 → r n ^ (α / (d : ℝ)) ≤ 0 := fun n h0 ↦ by
    rw [h0, Real.zero_rpow hdiv_pos.ne']
  have hinf : (Set.ofPred fun n : ℕ ↦ 0 < r n).Infinite :=
    infinite_pos_of_measure_inter_limsup_eq_one hr hρ0_div hfull
  let φ : ℕ → ℕ := Nat.nth (fun n ↦ 0 < r n)
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf
  have hrφ_pos : ∀ i, 0 < r (φ i) := Nat.nth_mem_of_infinite hinf
  let K : Set (EuclideanSpace ℝ (Fin d)) := unitCube d
  let Ef : Set (EuclideanSpace ℝ (Fin d)) :=
    Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ (α / (d : ℝ)))) Filter.atTop
  let E : Set (EuclideanSpace ℝ (Fin d)) :=
    Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop
  have hE_eq : Filter.limsup (fun i ↦ Metric.ball (x (φ i)) (r (φ i))) Filter.atTop = E :=
    limsup_ball_nth_pos_eq hr (fun _ h0 ↦ h0.le) hinf
  have hEf_eq : Filter.limsup (fun i ↦ Metric.ball (x (φ i)) ((r (φ i) ^ α) ^ (d : ℝ)⁻¹))
      Filter.atTop = Ef := by
    have hpow : ∀ i, (r (φ i) ^ α) ^ (d : ℝ)⁻¹ = r (φ i) ^ (α / (d : ℝ)) := fun i ↦ by
      rw [← Real.rpow_mul (hrφ_pos i).le, ← div_eq_mul_inv]
    simp_rw [hpow]
    exact limsup_ball_nth_pos_eq hr hρ0_div hinf
  have hK_meas : MeasurableSet K := measurableSet_unitCube d
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict K
  have hreg_vol := isAhlforsRegularUpTo_volume_euclideanUnitCube d
  have hreg : IsAhlforsRegularUpTo μ (d : ℝ) ((Real.sqrt (max (d : ℝ) 1))⁻¹ ^ d)
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) 1 K := by
    refine ⟨hreg_vol.nonneg_dim, hreg_vol.c₁_pos, hreg_vol.c₂_pos, hreg_vol.R₀_pos,
      fun y hy t ht ht1 ↦ ?_⟩
    have hinter : μ (K ∩ Metric.closedBall y t) = volume (K ∩ Metric.closedBall y t) := by
      rw [Measure.restrict_apply' hK_meas, Set.inter_right_comm, Set.inter_self]
    rw [hinter]
    exact ⟨hreg_vol.le_measure_inter_closedBall hy ht ht1,
      hreg_vol.measure_inter_closedBall_le hy ht ht1⟩
  have hK_supp : μ Kᶜ = 0 := by
    rw [Measure.restrict_apply' hK_meas, Set.compl_inter_self, measure_empty]
  have hK_loc : ∀ z ∈ K, ∃ ρ > 0, IsCompact (K ∩ Metric.closedBall z ρ) := fun z _ ↦
    ⟨1, one_pos, (isCompact_unitCube d).inter_right Metric.isClosed_closedBall⟩
  have hEf_meas : MeasurableSet Ef :=
    measurableSet_limsup_openBall x (fun n ↦ r n ^ (α / (d : ℝ)))
  have hmtp := hreg.gaugeHausdorffMeasure_limsup_inter_eq_of_antitoneOn_div hd_pos hK_supp
    (isDimensionFunction_rpow hα0) (antitoneOn_rpow_div_rpow hαd) hK_loc
    (fun i ↦ hx (φ i)) hrφ_pos (hr_tend.comp hφ_mono.tendsto_atTop) fun z _ ρ _ ↦ by
      rw [hEf_eq]
      exact restrict_ball_inter_eq_of_measure_inter_eq_one hEf_meas
        (volume_unitCube d) hfull (Metric.ball z ρ)
  rw [hE_eq, gaugeHausdorffMeasure_rpow hα0] at hmtp
  have hHd_pos : 0 < μH[(d : ℝ)] K :=
    hreg_vol.hausdorffMeasure_pos ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have htop_K : μH[α] K = ⊤ :=
    (Measure.hausdorffMeasure_zero_or_top hαd K).resolve_left hHd_pos.ne'
  have htop_E : μH[α] E = ⊤ :=
    eq_top_iff.mpr ((hmtp.trans htop_K).ge.trans (measure_mono Set.inter_subset_right))
  exact dimH_and_hausdorffMeasure_of_eq_top hα0 htop_E

/-- Variant of `PaperLib.MeasureTheory.beresnevich_velani_unitCube_rpow_div` assuming
$\mathrm{vol}(\limsup_{n \to \infty} B(x_n, r_n^{\alpha / d})) = 1$ directly. -/
theorem beresnevich_velani_unitCube_rpow_div_of_volume_eq_one {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαd : α < d) {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ}
    (hx : ∀ n, x n ∈ unitCube d) (hr : ∀ n, 0 ≤ r n)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : volume
      (Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ (α / (d : ℝ)))) Filter.atTop) = 1) :
    ENNReal.ofReal α ≤ dimH (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) ∧
      μH[α] (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) = ⊤ := by
  have hdiv_pos : 0 < α / (d : ℝ) := div_pos hα0 (hα0.trans hαd)
  have hpow_tend : Filter.Tendsto (fun n ↦ r n ^ (α / (d : ℝ))) Filter.atTop (𝓝 0) := by
    simpa [Real.zero_rpow hdiv_pos.ne'] using hr_tend.rpow_const (Or.inr hdiv_pos.le)
  refine beresnevich_velani_unitCube_rpow_div hα0 hαd hx hr hr_tend ?_
  rwa [unitCube_inter_limsup_ball_eq_self hx hpow_tend]

end UnitCubeRpowDiv

/-! ### Exponent-`α` Ball Dilation (`r_n ^ α`) on `[0, 1]^d` and `[0, 1]` -/

section RpowDilation

/-- **Beresnevich--Velani Mass Transference on `[0, 1]^d` (`r_n ^ α` dilation)**.
For $0 < \alpha < d$, centers $x_n \in [0, 1]^d$, and nonnegative radii $r_n \to 0$, if
$\mathrm{vol}([0, 1]^d \cap \limsup_{n \to \infty} B(x_n, r_n^\alpha)) = 1$, then
$\dim_{\mathrm{H}}(\limsup_{n \to \infty} B(x_n, r_n)) \ge \alpha$ and
$\mu_{\mathrm{H}}^\alpha(\limsup_{n \to \infty} B(x_n, r_n)) = \infty$. -/
theorem beresnevich_velani_unitCube_rpow {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hαd : α < d)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ}
    (hx : ∀ n, x n ∈ unitCube d) (hr : ∀ n, 0 ≤ r n)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : volume (unitCube d ∩
      Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ α)) Filter.atTop) = 1) :
    ENNReal.ofReal α ≤ dimH (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) ∧
      μH[α] (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) = ⊤ := by
  let E : Set (EuclideanSpace ℝ (Fin d)) :=
    Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop
  have hd_pos : (0 : ℝ) < d := hα0.trans hαd
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (by exact_mod_cast hd_pos.ne')
  rcases lt_or_ge α 1 with hα1 | h1α
  · let β : ℝ := (d : ℝ) * α
    have hβ0 : 0 < β := mul_pos hd_pos hα0
    have hβd : β < d := mul_lt_of_lt_one_right hd_pos hα1
    have hβ_div : β / (d : ℝ) = α := mul_div_cancel_left₀ α hd_pos.ne'
    obtain ⟨hβ_dim, hβ_top⟩ := beresnevich_velani_unitCube_rpow_div hβ0 hβd hx hr hr_tend
      (by simpa only [hβ_div] using hfull)
    rcases hd1.eq_or_lt with hd_eq | hd_gt
    · subst hd_eq
      simpa [β] using And.intro hβ_dim hβ_top
    · have hαβ : α < β := lt_mul_of_one_lt_left hα0 (by exact_mod_cast hd_gt)
      have htop_E : μH[α] E = ⊤ :=
        (Measure.hausdorffMeasure_zero_or_top hαβ E).resolve_left (by simp [E, hβ_top])
      exact dimH_and_hausdorffMeasure_of_eq_top hα0 htop_E
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hr_tend.eventually (gt_mem_nhds one_pos))
    have hsub : Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ α)) Filter.atTop ⊆ E := by
      intro y hy
      dsimp only [E]
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hy ⊢
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hy ⊢
      intro M
      obtain ⟨n, hn, hyn⟩ := hy (max M N)
      have hr_le : r n ^ α ≤ r n := by
        rcases (hr n).eq_or_lt with hr0 | hr_pos
        · rw [← hr0, Real.zero_rpow hα0.ne']
        · exact (Real.rpow_le_rpow_of_exponent_ge hr_pos (hN n ((le_max_right M N).trans hn)).le
            h1α).trans_eq (Real.rpow_one _)
      exact ⟨n, (le_max_left M N).trans hn, Metric.ball_subset_ball hr_le hyn⟩
    have hvol_ge : (1 : ℝ≥0∞) ≤ volume E :=
      hfull.symm.trans_le (measure_mono (Set.inter_subset_right.trans hsub))
    have hbound := (isAhlforsRegularUpTo_volume_euclideanSpace d).measure_le_hausdorffMeasure
      (Set.subset_univ E)
    have hpos_prod : (0 : ℝ≥0∞) <
        ENNReal.ofReal (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) *
          μH[(d : ℝ)] E :=
      zero_lt_one.trans_le (hvol_ge.trans hbound)
    have hHd_ne : μH[(d : ℝ)] E ≠ 0 := fun h0 ↦ by simp [h0] at hpos_prod
    have htop_E : μH[α] E = ⊤ :=
      (Measure.hausdorffMeasure_zero_or_top hαd E).resolve_left hHd_ne
    exact dimH_and_hausdorffMeasure_of_eq_top hα0 htop_E

/-- Variant of `PaperLib.MeasureTheory.beresnevich_velani_unitCube_rpow` assuming
$\mathrm{vol}(\limsup_{n \to \infty} B(x_n, r_n^\alpha)) = 1$ directly. -/
theorem beresnevich_velani_unitCube_rpow_of_volume_eq_one {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαd : α < d) {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ}
    (hx : ∀ n, x n ∈ unitCube d) (hr : ∀ n, 0 ≤ r n)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : volume (Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ α)) Filter.atTop) = 1) :
    ENNReal.ofReal α ≤ dimH (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) ∧
      μH[α] (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) = ⊤ := by
  have hpow_tend : Filter.Tendsto (fun n ↦ r n ^ α) Filter.atTop (𝓝 0) := by
    simpa [Real.zero_rpow hα0.ne'] using hr_tend.rpow_const (Or.inr hα0.le)
  refine beresnevich_velani_unitCube_rpow hα0 hαd hx hr hr_tend ?_
  rwa [unitCube_inter_limsup_ball_eq_self hx hpow_tend]

/-- **One-dimensional Beresnevich--Velani Mass Transference on `[0, 1]` (`r_n ^ α` dilation)**.
For $0 < \alpha < 1$, centers $x_n \in [0, 1]$, and nonnegative radii $r_n \to 0$, if
$\mathrm{vol}([0, 1] \cap \limsup_{n \to \infty} B(x_n, r_n^\alpha)) = 1$, then
$\dim_{\mathrm{H}}(\limsup_{n \to \infty} B(x_n, r_n)) \ge \alpha$ and
$\mu_{\mathrm{H}}^\alpha(\limsup_{n \to \infty} B(x_n, r_n)) = \infty$. -/
theorem beresnevich_velani_Icc_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {x r : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ n, 0 ≤ r n)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : volume (Set.Icc (0 : ℝ) 1 ∩
      Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ α)) Filter.atTop) = 1) :
    ENNReal.ofReal α ≤ dimH (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) ∧
      μH[α] (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) = ⊤ := by
  classical
  have hρ0_α : ∀ n, r n = 0 → r n ^ α ≤ 0 := fun n h0 ↦ by rw [h0, Real.zero_rpow hα0.ne']
  have hinf : (Set.ofPred fun n : ℕ ↦ 0 < r n).Infinite :=
    infinite_pos_of_measure_inter_limsup_eq_one hr hρ0_α hfull
  let φ : ℕ → ℕ := Nat.nth (fun n ↦ 0 < r n)
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf
  have hrφ_pos : ∀ i, 0 < r (φ i) := Nat.nth_mem_of_infinite hinf
  let Ef : Set ℝ := Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ α)) Filter.atTop
  let E : Set ℝ := Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop
  have hE_eq : Filter.limsup (fun i ↦ Metric.ball (x (φ i)) (r (φ i))) Filter.atTop = E :=
    limsup_ball_nth_pos_eq hr (fun _ h0 ↦ h0.le) hinf
  have hEf_eq : Filter.limsup (fun i ↦ Metric.ball (x (φ i)) (r (φ i) ^ α)) Filter.atTop = Ef :=
    limsup_ball_nth_pos_eq hr hρ0_α hinf
  have hvol_Icc : volume (Set.Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
  have hEf_meas : MeasurableSet Ef := measurableSet_limsup_openBall x (fun n ↦ r n ^ α)
  have htop_loc := gaugeHausdorffMeasure_inter_limsup_Icc_rpow_eq_top hα0 hα1
    (fun i ↦ hx (φ i)) hrφ_pos (hr_tend.comp hφ_mono.tendsto_atTop)
    (fun z _ ρ _ ↦ by
      rw [hEf_eq]
      exact restrict_ball_inter_eq_of_measure_inter_eq_one hEf_meas hvol_Icc hfull
        (Metric.ball z ρ))
    (z := 0) ⟨le_rfl, zero_le_one⟩ one_pos
  rw [hE_eq, gaugeHausdorffMeasure_rpow hα0] at htop_loc
  have htop_E : μH[α] E = ⊤ :=
    eq_top_iff.mpr (htop_loc.ge.trans (measure_mono Set.inter_subset_right))
  exact dimH_and_hausdorffMeasure_of_eq_top hα0 htop_E

/-- Variant of `PaperLib.MeasureTheory.beresnevich_velani_Icc_rpow` assuming
$\mathrm{vol}(\limsup_{n \to \infty} B(x_n, r_n^\alpha)) = 1$ directly. -/
theorem beresnevich_velani_Icc_rpow_of_volume_eq_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x r : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ n, 0 ≤ r n)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : volume (Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ α)) Filter.atTop) = 1) :
    ENNReal.ofReal α ≤ dimH (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) ∧
      μH[α] (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) = ⊤ := by
  have hpow_tend : Filter.Tendsto (fun n ↦ r n ^ α) Filter.atTop (𝓝 0) := by
    simpa [Real.zero_rpow hα0.ne'] using hr_tend.rpow_const (Or.inr hα0.le)
  have hinter : Set.Icc (0 : ℝ) 1 ∩
      Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ α)) Filter.atTop =
      Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ α)) Filter.atTop :=
    Set.inter_eq_right.mpr (limsup_ball_subset_of_isClosed isClosed_Icc hx hpow_tend)
  exact beresnevich_velani_Icc_rpow hα0 hα1 hx hr hr_tend (hinter.symm ▸ hfull)

end RpowDilation

/-! ### Sharpness of Strict Positivity `0 < α` -/

section Sharpness

/-- **Endpoint failure at `α = 0`**. There exist centers $x_n \in [0, 1]$ and strictly positive
radii $r_n \to 0$ such that $\mathrm{vol}([0, 1] \cap \limsup_{n \to \infty} B(x_n, r_n^0)) = 1$,
yet $\mu_{\mathrm{H}}^0(\limsup_{n \to \infty} B(x_n, r_n)) = 1 \neq \infty$. -/
theorem exists_ball_seq_Icc_rpow_zero_hausdorffMeasure_ne_top :
    ∃ (x r : ℕ → ℝ),
      (∀ n, x n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, 0 < r n) ∧
      Filter.Tendsto r Filter.atTop (𝓝 0) ∧
      volume (Set.Icc (0 : ℝ) 1 ∩
        Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ (0 : ℝ))) Filter.atTop) = 1 ∧
      μH[(0 : ℝ)] (Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop) = 1 := by
  let x : ℕ → ℝ := fun _ ↦ 1 / 2
  let r : ℕ → ℝ := fun n ↦ 1 / (n + 2 : ℝ)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
  have hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨x, r, fun _ ↦ by dsimp [x]; constructor <;> norm_num, hr_pos, hr_tend, ?_, ?_⟩
  · have hinter : Set.Icc (0 : ℝ) 1 ∩
        Filter.limsup (fun n ↦ Metric.ball (x n) (r n ^ (0 : ℝ))) Filter.atTop =
        Set.Icc (0 : ℝ) 1 := by
      refine Set.inter_eq_left.mpr fun y hy ↦ ?_
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
      refine fun N ↦ ⟨N, le_rfl, ?_⟩
      simp only [x, Real.rpow_zero, Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    rw [hinter, Real.volume_Icc]; norm_num
  · have hlim_eq :
        Filter.limsup (fun n ↦ Metric.ball (x n) (r n)) Filter.atTop = {(1 / 2 : ℝ)} := by
      refine Set.Subset.antisymm
        (limsup_ball_subset_of_isClosed isClosed_singleton (fun _ ↦ rfl) hr_tend)
        (Set.singleton_subset_iff.mpr ?_)
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
      exact fun N ↦ ⟨N, le_rfl, Metric.mem_ball_self (hr_pos N)⟩
    rw [hlim_eq]
    exact Measure.hausdorffMeasure_zero_singleton (1 / 2 : ℝ)

end Sharpness

end PaperLib.MeasureTheory
