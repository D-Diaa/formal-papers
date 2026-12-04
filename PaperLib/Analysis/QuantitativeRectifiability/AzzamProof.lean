module

public import PaperLib.Analysis.QuantitativeRectifiability.RadialPatch

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Proof of the David–Semmes Quantitative Big-Pieces Stability Theorem

This module proves `MeasureTheory.davidSemmes_bigPieces_ur_proof`, establishing the David–Semmes
quantitative Big-Pieces stability theorem ($\mathrm{BP}(\mathrm{UR}) = \mathrm{UR}$) in every
codimension-one dimension $n \ge 1$ under standard Lean axioms:

1. **Closed-ball chart shrinking** (`MeasureTheory.exists_closedBall_piece_of_ur`): upgrades the
   open-ball Lipschitz piece in `MeasureTheory.IsUniformlyRectifiableSetWith` to a closed-ball
   compact chart retaining half the Hausdorff measure lower bound.
2. **One-step Vitali–Carleson radial patching upgrade** (`MeasureTheory.ur_one_step_upgrade`):
   given a globally $M$-Lipschitz chart $G$ covering a compact subset $K$ of
   $\Omega \cap B(y_0, R)$,
   extracts a finite Whitney–Vitali family of disjoint balls in the uncovered complement $U$,
   applies a second Vitali selection in the domain $\mathbb{R}^n$ at radii $\rho_j = r_j / M$ with
   an $M$-independent ADR packing bound, and attaches the local UR charts via
   `MeasureTheory.multiBallPatch`, increasing the covered measure inside $\Omega \cap B(y_0, 2R)$
   by an $M$-independent fraction $\eta(n, C_\Omega, \theta_\Omega) \cdot \mathcal{H}^n(U)$.
3. **Finite telescoping iteration and VBPLI upgrade** (`MeasureTheory.ur_very_big_piece`):
   iterating the one-step upgrade $N(n, C_\Omega, \theta_\Omega, \varepsilon)$ times covers
   $\Omega \cap B(y_0, R)$ up to measure $\varepsilon R^n$ by a single Lipschitz image.
4. **Main proof** (`MeasureTheory.davidSemmes_bigPieces_ur_proof`): combines the ADR diameter lower
   bound and pigeonhole grid ball extraction from `RadialPatch` with the VBPLI upgrade to obtain
   uniform quantitative parameters $(\theta', M')$ depending only on
   $(n, C, \delta, C_\Omega, \theta_\Omega, M_\Omega)$.
-/

@[expose] public section

open Set Metric MeasureTheory Measure
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: Closed-ball chart shrinking and step constants -/

section StepSetup

/-- One-step multiplicative Lipschitz factor $\Lambda(M_\Omega) := 16 M_\Omega + 90$. -/
def stepLipFactor (M_Ω : ℝ≥0) : ℝ≥0 :=
  16 * M_Ω + 90

theorem one_le_stepLipFactor (M_Ω : ℝ≥0) : (1 : ℝ≥0) ≤ stepLipFactor M_Ω := by
  dsimp [stepLipFactor]
  exact le_trans (by norm_num : (1 : ℝ≥0) ≤ 90) (le_add_self)

theorem stepLipFactor_pos (M_Ω : ℝ≥0) : 0 < (stepLipFactor M_Ω : ℝ) := by
  have h : (1 : ℝ) ≤ (stepLipFactor M_Ω : ℝ) := NNReal.coe_le_coe.mpr (one_le_stepLipFactor M_Ω)
  linarith

@[simp]
theorem stepLipFactor_ne_zero (M_Ω : ℝ≥0) : stepLipFactor M_Ω ≠ 0 :=
  (NNReal.coe_pos.mp (stepLipFactor_pos M_Ω)).ne'

/-- One-step $M$-independent measure gain constant
$\eta(n, C_\Omega, \theta_\Omega) := \theta_\Omega / (4 \cdot 325^n \cdot C_\Omega^3)$. -/
noncomputable def stepGain (n : ℕ) (C_Ω θ_Ω : ℝ) : ℝ :=
  θ_Ω / (4 * (325 : ℝ) ^ n * C_Ω ^ 3)

theorem stepGain_pos {n : ℕ} {C_Ω θ_Ω : ℝ} (hC_Ω : 0 < C_Ω) (hθ_Ω : 0 < θ_Ω) :
    0 < stepGain n C_Ω θ_Ω := by
  dsimp [stepGain]; positivity

/-- Shrink an open-ball Lipschitz piece of a UR set to a compact closed-ball chart preserving at
least half the measure lower bound. -/
theorem exists_closedBall_piece_of_ur {n : ℕ} {C_Ω θ_Ω : ℝ} {M_Ω : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsUniformlyRectifiableSetWith n C_Ω θ_Ω M_Ω Ω)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ Ω) {r : ℝ} (hr : 0 < r)
    (hr_diam : ENNReal.ofReal r ≤ Metric.ediam Ω) :
    ∃ (s : ℝ) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))),
      0 < s ∧ s < r ∧ LipschitzOnWith M_Ω h (Metric.closedBall 0 s) ∧
      ENNReal.ofReal (θ_Ω / 2 * r ^ n) ≤
        μH[n] (Ω ∩ Metric.ball z r ∩ h '' Metric.closedBall 0 s) := by
  obtain ⟨h, hh, hmeas⟩ := hΩ.exists_lipschitz_piece hz hr hr_diam
  let rad : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2) * r
  have hrad_pos (k : ℕ) : 0 < rad k := by dsimp [rad]; positivity
  have hrad_lt (k : ℕ) : rad k < r := by
    dsimp [rad]
    have hlt : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hrad_mono : Monotone rad := by
    intro a b hab
    dsimp [rad]
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hball_eq : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r =
      ⋃ k : ℕ, Metric.closedBall 0 (rad k) := by
    ext u
    simp only [Metric.mem_ball, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun hu ↦ ?_, fun ⟨k, hk⟩ ↦ hk.trans_lt (hrad_lt k)⟩
    have hden : 0 < r - ‖u‖ := sub_pos.mpr hu
    obtain ⟨k, hk⟩ := exists_nat_gt (r / (r - ‖u‖))
    refine ⟨k, ?_⟩
    dsimp [rad]
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlt : r / (r - ‖u‖) < (k : ℝ) + 2 := hk.trans (by linarith)
    have hmul : r < ((k : ℝ) + 2) * (r - ‖u‖) := (div_lt_iff₀ hden).mp hlt
    rw [div_mul_eq_mul_div, le_div_iff₀ hk2]
    nlinarith
  let A : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun k ↦ Ω ∩ Metric.ball z r ∩ h '' Metric.closedBall 0 (rad k)
  have hA_mono : Monotone A := fun a b hab ↦
    inter_subset_inter_right _ (image_mono (Metric.closedBall_subset_closedBall (hrad_mono hab)))
  have hA_union : ⋃ k : ℕ, A k = Ω ∩ Metric.ball z r ∩ h '' Metric.ball 0 r := by
    rw [hball_eq, Set.image_iUnion, Set.inter_iUnion]
  have hsup : ⨆ k : ℕ, μH[n] (A k) = μH[n] (Ω ∩ Metric.ball z r ∩ h '' Metric.ball 0 r) := by
    rw [← hA_union, hA_mono.measure_iUnion]
  have hlt_sup : ENNReal.ofReal (θ_Ω / 2 * r ^ n) < ⨆ k : ℕ, μH[n] (A k) := by
    rw [hsup]
    refine lt_of_lt_of_le ?_ hmeas
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hΩ.theta_pos (pow_pos hr n))).mpr
      (by nlinarith [hΩ.theta_pos, pow_pos hr n])
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt_sup
  exact ⟨rad k, h, hrad_pos k, hrad_lt k,
    hh.mono (Metric.closedBall_subset_ball (hrad_lt k)), hk.le⟩

end StepSetup

/-! ### Section 2: One-step Vitali–Carleson radial patching upgrade -/

section OneStepUpgrade

/-- One-step covering upgrade on a UR set $\Omega$: given a globally $M$-Lipschitz map $G$ whose
compact image $K = G(\overline{B}(0, R_k))$ meets $B(y_0, R)$, constructs a globally
$(\Lambda(M_\Omega) M)$-Lipschitz map $G'$ whose image $K' = G'(\overline{B}(0, R_k + R/10))$
contains $K$ and increases the covered measure in $\Omega \cap B(y_0, 2R)$ by at least
$\eta(n, C_\Omega, \theta_\Omega) \cdot \mathcal{H}^n((\Omega \cap B(y_0, R)) \setminus K)$. -/
theorem ur_one_step_upgrade {n : ℕ} (hn : 1 ≤ n) {C_Ω θ_Ω : ℝ} {M_Ω M : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsUniformlyRectifiableSetWith n C_Ω θ_Ω M_Ω Ω)
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))} (hy₀ : y₀ ∈ Ω) {R R_k : ℝ}
    (hR : 0 < R) (_hRk : 0 < R_k) (hR_diam : ENNReal.ofReal (10 * R) ≤ Metric.ediam Ω)
    (hM_ge : (1 : ℝ) ≤ (M : ℝ))
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : LipschitzWith M G)
    (hK_hit : (G '' Metric.closedBall 0 R_k ∩ Metric.ball y₀ R).Nonempty) :
    ∃ G' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
      LipschitzWith (stepLipFactor M_Ω * M) G' ∧
      G '' Metric.closedBall 0 R_k ⊆ G' '' Metric.closedBall 0 (R_k + R / 10) ∧
      μH[n] (Ω ∩ Metric.ball y₀ (2 * R) ∩ G '' Metric.closedBall 0 R_k) +
          ENNReal.ofReal (stepGain n C_Ω θ_Ω) *
            μH[n] ((Ω ∩ Metric.ball y₀ R) \ G '' Metric.closedBall 0 R_k) ≤
        μH[n] (Ω ∩ Metric.ball y₀ (2 * R) ∩ G' '' Metric.closedBall 0 (R_k + R / 10)) := by
  classical
  have hC_pos : 0 < C_Ω := hΩ.isADRegularSetWith.pos_constant
  have hθ_pos : 0 < θ_Ω := hΩ.theta_pos
  have hM_pos : 0 < (M : ℝ) := zero_lt_one.trans_le hM_ge
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := G '' Metric.closedBall 0 R_k
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := (Ω ∩ Metric.ball y₀ R) \ K
  by_cases hU_zero : μH[n] U = 0
  · refine ⟨G, hG.weaken (by
        have h1 := one_le_stepLipFactor M_Ω
        calc M = 1 * M := (one_mul M).symm
          _ ≤ stepLipFactor M_Ω * M := mul_le_mul_of_nonneg_right h1 M.coe_nonneg),
      image_mono (Metric.closedBall_subset_closedBall (by linarith)), ?_⟩
    rw [hU_zero, mul_zero, add_zero]
    exact measure_mono (inter_subset_inter_right _ (image_mono
      (Metric.closedBall_subset_closedBall (by linarith))))
  have hU_pos : 0 < μH[n] U := pos_iff_ne_zero.mpr hU_zero
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 R_k).image hG.continuous
  have hK_closed : IsClosed K := hK_cpt.isClosed
  obtain ⟨q₀, hq₀K, hq₀B⟩ := hK_hit
  have hK_ne : K.Nonempty := ⟨q₀, hq₀K⟩
  let r : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ Metric.infDist z K / 20
  have hr_pos (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ U) : 0 < r z := by
    dsimp [r]
    exact div_pos ((hK_closed.notMem_iff_infDist_pos hK_ne).mp hz.2) (by norm_num)
  have hr_lt (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ U) : r z < R / 10 := by
    have hinf : Metric.infDist z K ≤ dist z q₀ := Metric.infDist_le_dist_of_mem hq₀K
    have htri : dist z q₀ < 2 * R := by
      have hzB : dist z y₀ < R := Metric.mem_ball.mp hz.1.2
      have hqB : dist q₀ y₀ < R := Metric.mem_ball.mp hq₀B
      linarith [dist_triangle_right z q₀ y₀]
    dsimp [r]; linarith
  have hball_disj_K (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ U) :
      Disjoint (Metric.ball z (r z)) K := by
    refine disjoint_left.mpr fun w hwB hwK ↦ ?_
    have hinf : Metric.infDist z K ≤ dist z w := Metric.infDist_le_dist_of_mem hwK
    have hlt : dist z w < r z := by simpa [Metric.mem_ball, dist_comm] using hwB
    have hd_pos : 0 < Metric.infDist z K := (hK_closed.notMem_iff_infDist_pos hK_ne).mp hz.2
    dsimp [r] at hlt; linarith
  have hball_sub_2R (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ U) :
      Metric.ball z (r z) ⊆ Metric.ball y₀ (2 * R) := by
    intro w hw
    have hwz : dist w z < r z := Metric.mem_ball.mp hw
    have hzy : dist z y₀ < R := Metric.mem_ball.mp hz.1.2
    have hrz : r z < R / 10 := hr_lt z hz
    exact Metric.mem_ball.mpr (by linarith [dist_triangle w z y₀])
  -- Step 1: Vitali 5r-covering of U in ℝ^(n+1)
  obtain ⟨v, hv_sub, hv_disj, hv_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball U id r (R / 10)
      (fun z hz ↦ (hr_lt z hz).le) 5 (by norm_num)
  have hv_count : v.Countable :=
    hv_disj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
      (fun z hz ↦ ⟨z, Metric.mem_ball_self (hr_pos z (hv_sub hz))⟩)
  have hU_cov_v : U ⊆ ⋃ z ∈ v, Ω ∩ Metric.ball z (5 * r z) := by
    intro z hz
    obtain ⟨w, hwv, hsub⟩ := hv_cov z hz
    exact mem_biUnion hwv ⟨hz.1.1, hsub (Metric.mem_ball_self (hr_pos z hz))⟩
  have hU_le_tsum : μH[n] U ≤ ∑' w : v, ENNReal.ofReal (C_Ω * (5 * r w.1) ^ n) := by
    calc μH[n] U ≤ μH[n] (⋃ w : v, Ω ∩ Metric.ball w.1 (5 * r w.1)) := by
          refine measure_mono ?_
          simpa [iUnion_subtype] using hU_cov_v
      _ ≤ ∑' w : v, μH[n] (Ω ∩ Metric.ball w.1 (5 * r w.1)) := by
          have : Countable v := hv_count.to_subtype
          exact measure_iUnion_le _
      _ ≤ ∑' w : v, ENNReal.ofReal (C_Ω * (5 * r w.1) ^ n) := by
          refine tsum_le_tsum fun w ↦ ?_
          have hwU : w.1 ∈ U := hv_sub w.2
          have h5_pos : 0 < 5 * r w.1 := mul_pos (by norm_num) (hr_pos w.1 hwU)
          have h5_diam : ENNReal.ofReal (5 * r w.1) ≤ Metric.ediam Ω :=
            (ENNReal.ofReal_le_ofReal (by linarith [hr_lt w.1 hwU])).trans hR_diam
          exact hΩ.isADRegularSetWith.upper_bound hwU.1.1 h5_pos h5_diam
  have hU_lt_top : μH[n] U < ⊤ := by
    have hR_le : ENNReal.ofReal R ≤ Metric.ediam Ω :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans hR_diam
    exact ((measure_mono sdiff_subset).trans
      (hΩ.isADRegularSetWith.upper_bound hy₀ hR hR_le)).trans_lt ENNReal.ofReal_lt_top
  have hhalf_lt : μH[n] U / 2 < ∑' w : v, ENNReal.ofReal (C_Ω * (5 * r w.1) ^ n) := by
    refine lt_of_lt_of_le ?_ hU_le_tsum
    exact ENNReal.half_lt_self hU_pos.ne' hU_lt_top.ne
  rw [tsum_eq_iSup_sum] at hhalf_lt
  obtain ⟨F₀, hF₀⟩ := lt_iSup_iff.mp hhalf_lt
  let F : Finset (EuclideanSpace ℝ (Fin (n + 1))) := F₀.map (Function.Embedding.subtype _)
  have hF_sub_v : (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ v := by
    intro z hz
    simp only [F, Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype] at hz
    obtain ⟨⟨w, hwv⟩, -, rfl⟩ := hz
    exact hwv
  have hF_sub_U : ∀ z ∈ F, z ∈ U := fun z hz ↦ hv_sub (hF_sub_v (Finset.mem_coe.mpr hz))
  have hF_disj : (F : Set (EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
      fun z ↦ Metric.ball z (r z) := hv_disj.subset hF_sub_v
  have hF_sum_ge : μH[n] U / 2 ≤ ∑ z ∈ F, ENNReal.ofReal (C_Ω * (5 * r z) ^ n) := by
    refine hF₀.le.trans_eq ?_
    simp [F]
  -- Step 2: Nearest points in K = G(closedBall 0 R_k) and domain Vitali selection
  have hex_u (z : EuclideanSpace ℝ (Fin (n + 1))) :
      ∃ u : EuclideanSpace ℝ (Fin n),
        u ∈ Metric.closedBall 0 R_k ∧ dist z (G u) = Metric.infDist z K := by
    obtain ⟨p, hpK, hdist_p⟩ := hK_cpt.exists_infDist_eq_dist hK_ne z
    obtain ⟨u, hu, rfl⟩ := hpK
    exact ⟨u, hu, hdist_p.symm⟩
  choose u hu_mem hu_dist using hex_u
  let ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ r z / (M : ℝ)
  have hρ_pos (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ F) : 0 < ρ z :=
    div_pos (hr_pos z (hF_sub_U z hz)) hM_pos
  have hρ_lt (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ F) : ρ z < R / 10 := by
    dsimp [ρ]
    calc r z / (M : ℝ) ≤ r z / 1 := div_le_div_of_nonneg_left (hr_pos z (hF_sub_U z hz)).le
          zero_lt_one hM_ge
      _ = r z := div_one _
      _ < R / 10 := hr_lt z (hF_sub_U z hz)
  obtain ⟨S_set, hS_sub_F, hS_disj_set, hS_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun z ↦ Metric.ball (u z) (ρ z)) (F : Set _) r 2 (by norm_num)
      (fun z hz ↦ (hr_pos z (hF_sub_U z (Finset.mem_coe.mp hz))).le) (R / 10)
      (fun z hz ↦ (hr_lt z (hF_sub_U z (Finset.mem_coe.mp hz))).le)
      (fun z hz ↦ ⟨u z, Metric.mem_ball_self (hρ_pos z (Finset.mem_coe.mp hz))⟩)
  let S : Finset (EuclideanSpace ℝ (Fin (n + 1))) := F.filter (· ∈ S_set)
  have hS_coe : (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) = S_set := by
    ext z
    simp only [S, Finset.coe_filter, mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun hz ↦ hS_sub_F hz
  have hS_sub : S ⊆ F := Finset.filter_subset _ F
  have hS_disj : (S : Set (EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
      fun z ↦ Metric.ball (u z) (ρ z) := by
    rw [hS_coe]; exact hS_disj_set
  -- Step 3: M-independent ADR packing bound ∑_{z ∈ F} r z ^ n ≤ C_Ω^2 * 65^n * ∑_{w ∈ S} r w ^ n
  have hex_parent : ∀ z ∈ F, ∃ w ∈ S,
      (Metric.ball (u z) (ρ z) ∩ Metric.ball (u w) (ρ w)).Nonempty ∧ r z ≤ 2 * r w := by
    intro z hz
    obtain ⟨w, hwS, hinter, hle⟩ := hS_cov z (Finset.mem_coe.mpr hz)
    exact ⟨w, by rw [← Finset.mem_coe, hS_coe]; exact hwS, hinter, hle⟩
  let parent : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun z ↦
    if hz : z ∈ F then (hex_parent z hz).choose else z
  have hparent_mem (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ F) : parent z ∈ S := by
    simpa [parent, hz] using (hex_parent z hz).choose_spec.1
  have hparent_ball_sub (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ F) :
      Metric.ball z (r z) ⊆ Metric.ball (parent z) (65 * r (parent z)) := by
    have hspec := (hex_parent z hz).choose_spec
    set w := parent z
    have hw_eq : w = (hex_parent z hz).choose := by simp [w, parent, hz]
    rw [← hw_eq] at hspec
    obtain ⟨⟨v_mid, hvz, hvw⟩, hr_le⟩ := hspec.2
    have hdu : dist (u z) (u w) < ρ z + ρ w := by
      calc dist (u z) (u w) ≤ dist (u z) v_mid + dist v_mid (u w) := dist_triangle _ _ _
        _ = dist v_mid (u z) + dist v_mid (u w) := by rw [dist_comm (u z) v_mid]
        _ < ρ z + ρ w := add_lt_add (Metric.mem_ball.mp hvz) (Metric.mem_ball.mp hvw)
    have hdu_bound : dist (u z) (u w) ≤ 3 * r w / (M : ℝ) := by
      have hsum : ρ z + ρ w ≤ 3 * r w / (M : ℝ) := by
        dsimp [ρ]; rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
      exact hdu.le.trans hsum
    have hdG : dist (G (u z)) (G (u w)) ≤ 3 * r w := by
      calc dist (G (u z)) (G (u w)) ≤ (M : ℝ) * dist (u z) (u w) := hG.dist_le_mul _ _
        _ ≤ (M : ℝ) * (3 * r w / (M : ℝ)) := mul_le_mul_of_nonneg_left hdu_bound M.coe_nonneg
        _ = 3 * r w := by field_simp [hM_pos.ne']
    have hdzG : dist z (G (u z)) = 20 * r z := by rw [hu_dist z]; dsimp [r]; ring
    have hdwG : dist w (G (u w)) = 20 * r w := by rw [hu_dist w]; dsimp [r]; ring
    intro x hx
    have hxz : dist x z < r z := Metric.mem_ball.mp hx
    have hzw : dist z w ≤ 63 * r w := by
      have h1 := dist_triangle z (G (u z)) w
      have h2 := dist_triangle_right (G (u z)) w (G (u w))
      linarith
    exact Metric.mem_ball.mpr (by linarith [dist_triangle x z w])
  have hfiber_sum (w : EuclideanSpace ℝ (Fin (n + 1))) (hw : w ∈ S) :
      ∑ z ∈ F.filter (fun z ↦ parent z = w), r z ^ n ≤ C_Ω ^ 2 * (65 : ℝ) ^ n * r w ^ n := by
    let Fw := F.filter (fun z ↦ parent z = w)
    have hFw_sub : Fw ⊆ F := Finset.filter_subset _ F
    have hdisj_Fw : (Fw : Set _).PairwiseDisjoint fun z ↦ Ω ∩ Metric.ball z (r z) :=
      (hF_disj.subset (by exact_mod_cast hFw_sub)).mono fun _ ↦ inter_subset_right
    have hmeas_Fw (z : EuclideanSpace ℝ (Fin (n + 1))) :
        MeasurableSet (Ω ∩ Metric.ball z (r z)) :=
      hΩ.isADRegularSetWith.isClosed.measurableSet.inter measurableSet_ball
    have hsum_enn : ENNReal.ofReal (C_Ω⁻¹ * ∑ z ∈ Fw, r z ^ n) ≤
        ENNReal.ofReal (C_Ω * (65 * r w) ^ n) := by
      have hLHS_eq : ENNReal.ofReal (C_Ω⁻¹ * ∑ z ∈ Fw, r z ^ n) =
          ∑ z ∈ Fw, ENNReal.ofReal (C_Ω⁻¹ * r z ^ n) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        intro z hz
        exact mul_nonneg (inv_nonneg.mpr hC_pos.le)
          (pow_nonneg (hr_pos z (hF_sub_U z (hFw_sub hz))).le n)
      rw [hLHS_eq]
      calc ∑ z ∈ Fw, ENNReal.ofReal (C_Ω⁻¹ * r z ^ n)
          ≤ ∑ z ∈ Fw, μH[n] (Ω ∩ Metric.ball z (r z)) := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            have hzF := hFw_sub hz
            have hzU := hF_sub_U z hzF
            exact hΩ.isADRegularSetWith.lower_bound hzU.1.1 (hr_pos z hzU)
              ((ENNReal.ofReal_le_ofReal (by linarith [hr_lt z hzU])).trans hR_diam)
        _ = μH[n] (⋃ z ∈ Fw, Ω ∩ Metric.ball z (r z)) :=
            (measure_biUnion_finset hdisj_Fw fun z _ ↦ hmeas_Fw z).symm
        _ ≤ μH[n] (Ω ∩ Metric.ball w (65 * r w)) := by
            refine measure_mono (iUnion₂_subset fun z hz ↦ ?_)
            have hzF := hFw_sub hz
            have hpw : parent z = w := (Finset.mem_filter.mp hz).2
            exact inter_subset_inter_right Ω (hpw ▸ hparent_ball_sub z hzF)
        _ ≤ ENNReal.ofReal (C_Ω * (65 * r w) ^ n) := by
            have hwU := hF_sub_U w (hS_sub hw)
            exact hΩ.isADRegularSetWith.upper_bound hwU.1.1
              (mul_pos (by norm_num) (hr_pos w hwU))
              ((ENNReal.ofReal_le_ofReal (by linarith [hr_lt w hwU])).trans hR_diam)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by
      have := hr_pos w (hF_sub_U w (hS_sub hw)); positivity)).mp hsum_enn
    rw [mul_pow] at hreal
    have hmul := mul_le_mul_of_nonneg_left hreal hC_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at hmul
    linarith
  have hpack_real : ∑ z ∈ F, r z ^ n ≤ C_Ω ^ 2 * (65 : ℝ) ^ n * ∑ w ∈ S, r w ^ n := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := parent) (t := S) hparent_mem, Finset.mul_sum]
    exact Finset.sum_le_sum fun w hw ↦ hfiber_sum w hw
  -- Step 4: Choose compact closed-ball UR charts h_w on each w ∈ S and apply multiBallPatch
  have hex_chart (w : EuclideanSpace ℝ (Fin (n + 1))) :
      ∃ (sw : ℝ) (hw_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))),
        w ∈ S →
          0 < sw ∧ sw < r w ∧ LipschitzOnWith M_Ω hw_map (Metric.closedBall 0 sw) ∧
          ENNReal.ofReal (θ_Ω / 2 * r w ^ n) ≤
            μH[n] (Ω ∩ Metric.ball w (r w) ∩ hw_map '' Metric.closedBall 0 sw) := by
    by_cases hw : w ∈ S
    · have hwU := hF_sub_U w (hS_sub hw)
      obtain ⟨sw, hw_map, h1, h2, h3, h4⟩ := exists_closedBall_piece_of_ur hΩ hwU.1.1
        (hr_pos w hwU) ((ENNReal.ofReal_le_ofReal (by linarith [hr_lt w hwU])).trans hR_diam)
      exact ⟨sw, hw_map, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨1, fun _ ↦ 0, fun h ↦ (hw h).elim⟩
  choose s h hchart using hex_chart
  let B : ℝ := 2 * (M_Ω : ℝ) + 21
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hdist_bound : ∀ w ∈ S, ∀ v' ∈ Metric.closedBall 0 (s w),
      dist (h w v') (G (u w)) ≤ B * r w := by
    intro w hw v' hv'
    obtain ⟨hs_pos, hs_lt, hlip, hmeas_w⟩ := hchart w hw
    have hwU := hF_sub_U w (hS_sub hw)
    have hpos_m : 0 < μH[n] (Ω ∩ Metric.ball w (r w) ∩ h w '' Metric.closedBall 0 (s w)) :=
      (ENNReal.ofReal_pos.mpr (mul_pos (half_pos hθ_pos) (pow_pos (hr_pos w hwU) n))).trans_le
        hmeas_w
    obtain ⟨_, ⟨⟨_, hy_ball⟩, ⟨v₀, hv₀, rfl⟩⟩⟩ := nonempty_of_measure_ne_zero hpos_m.ne'
    have h1 : dist (h w v') (h w v₀) ≤ (M_Ω : ℝ) * dist v' v₀ := hlip.dist_le_mul v' hv' v₀ hv₀
    have hv_dist : dist v' v₀ ≤ 2 * s w := by
      have hv1 : dist v' 0 ≤ s w := Metric.mem_closedBall.mp hv'
      have hv2 : dist v₀ 0 ≤ s w := Metric.mem_closedBall.mp hv₀
      linarith [dist_triangle_right v' v₀ 0]
    have h2 : dist (h w v₀) w < r w := Metric.mem_ball.mp hy_ball
    have h3 : dist w (G (u w)) = 20 * r w := by rw [hu_dist w]; dsimp [r]; ring
    have h4 : dist (h w v') (G (u w)) ≤
        dist (h w v') (h w v₀) + dist (h w v₀) w + dist w (G (u w)) := by
      linarith [dist_triangle (h w v') (h w v₀) w, dist_triangle (h w v') w (G (u w))]
    have hM_mul : (M_Ω : ℝ) * dist v' v₀ ≤ 2 * (M_Ω : ℝ) * r w := by
      calc (M_Ω : ℝ) * dist v' v₀ ≤ (M_Ω : ℝ) * (2 * s w) :=
            mul_le_mul_of_nonneg_left hv_dist M_Ω.coe_nonneg
        _ ≤ (M_Ω : ℝ) * (2 * r w) := by gcongr
        _ = 2 * (M_Ω : ℝ) * r w := by ring
    dsimp [B]; linarith
  let G' := multiBallPatch S G u ρ h s
  have hG'_lip_raw := lipschitzWith_multiBallPatch hS_disj (fun _ _ ↦ rfl) hM_pos
    (fun w hw ↦ hr_pos w (hF_sub_U w (hS_sub hw)))
    (fun w hw ↦ (hchart w hw).1) (fun w hw ↦ (hchart w hw).2.1.le) hB_nn hG
    (fun w hw ↦ (hchart w hw).2.2.1) hdist_bound
  have hlip_eq : Real.toNNReal ((4 * B + 8 * (M_Ω : ℝ) + 6) * (M : ℝ)) =
      stepLipFactor M_Ω * M := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity)]
    simp only [stepLipFactor, B, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat]
    ring
  rw [hlip_eq] at hG'_lip_raw
  have hsub_dom : ∀ w ∈ S, Metric.closedBall (u w) (ρ w) ⊆ Metric.closedBall 0 (R_k + R / 10) := by
    intro w hw x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx1 : dist x (u w) ≤ ρ w := Metric.mem_closedBall.mp hx
    have hu1 : dist (u w) 0 ≤ R_k := Metric.mem_closedBall.mp (hu_mem w)
    have hρ1 : ρ w < R / 10 := hρ_lt w (hS_sub hw)
    have htri := dist_triangle x (u w) 0
    rw [dist_zero_right] at htri
    linarith
  have hK_sub : K ⊆ G' '' Metric.closedBall 0 (R_k + R / 10) :=
    multiBallPatch_surj_old hn (by linarith) hS_disj (fun w hw ↦ hρ_pos w (hS_sub hw)) hsub_dom
  -- Step 5: Measure gain from pairwise-disjoint new pieces in B(y₀, 2R) \ K
  let K' : Set (EuclideanSpace ℝ (Fin (n + 1))) := G' '' Metric.closedBall 0 (R_k + R / 10)
  let Piece : EuclideanSpace ℝ (Fin (n + 1)) → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun w ↦ Ω ∩ Metric.ball w (r w) ∩ h w '' Metric.closedBall 0 (s w)
  have hPiece_meas (w : EuclideanSpace ℝ (Fin (n + 1))) (hw : w ∈ S) : MeasurableSet (Piece w) := by
    have hlip := (hchart w hw).2.2.1
    have hcpt : IsCompact (h w '' Metric.closedBall 0 (s w)) :=
      (isCompact_closedBall 0 (s w)).image_of_continuousOn hlip.continuousOn
    exact (hΩ.isADRegularSetWith.isClosed.measurableSet.inter measurableSet_ball).inter
      hcpt.isClosed.measurableSet
  have hPiece_disj : (S : Set _).PairwiseDisjoint Piece :=
    (hF_disj.subset (by exact_mod_cast hS_sub)).mono fun _ ↦
      inter_subset_left.trans inter_subset_right
  have hOld_disj_New : Disjoint (Ω ∩ Metric.ball y₀ (2 * R) ∩ K) (⋃ w ∈ S, Piece w) := by
    refine disjoint_iUnion₂_right.mpr fun w hw ↦ ?_
    exact (hball_disj_K w (hF_sub_U w (hS_sub hw))).symm.mono inter_subset_right
      (inter_subset_left.trans inter_subset_right)
  have hUnion_sub_K' : (Ω ∩ Metric.ball y₀ (2 * R) ∩ K) ∪ (⋃ w ∈ S, Piece w) ⊆
      Ω ∩ Metric.ball y₀ (2 * R) ∩ K' := by
    refine union_subset (inter_subset_inter_right _ hK_sub) (iUnion₂_subset fun w hw ↦ ?_)
    have hwU := hF_sub_U w (hS_sub hw)
    have hhw_sub : h w '' Metric.closedBall 0 (s w) ⊆ K' :=
      multiBallPatch_surj_new hS_disj (fun j hj ↦ hρ_pos j (hS_sub hj))
        (fun j hj ↦ (hchart j hj).1) hsub_dom hw
    rintro x ⟨⟨hxΩ, hxB⟩, hxH⟩
    exact ⟨⟨hxΩ, hball_sub_2R w hwU hxB⟩, hhw_sub hxH⟩
  have hmeas_add : μH[n] (Ω ∩ Metric.ball y₀ (2 * R) ∩ K) +
      ∑ w ∈ S, ENNReal.ofReal (θ_Ω / 2 * r w ^ n) ≤ μH[n] (Ω ∩ Metric.ball y₀ (2 * R) ∩ K') := by
    calc μH[n] (Ω ∩ Metric.ball y₀ (2 * R) ∩ K) + ∑ w ∈ S, ENNReal.ofReal (θ_Ω / 2 * r w ^ n)
        ≤ μH[n] (Ω ∩ Metric.ball y₀ (2 * R) ∩ K) + ∑ w ∈ S, μH[n] (Piece w) := by
          gcongr with w hw; exact (hchart w hw).2.2.2
      _ = μH[n] (Ω ∩ Metric.ball y₀ (2 * R) ∩ K) + μH[n] (⋃ w ∈ S, Piece w) := by
          rw [measure_biUnion_finset hPiece_disj hPiece_meas]
      _ = μH[n] ((Ω ∩ Metric.ball y₀ (2 * R) ∩ K) ∪ (⋃ w ∈ S, Piece w)) :=
          (measure_union hOld_disj_New (MeasurableSet.biUnion S.countable_toSet hPiece_meas)).symm
      _ ≤ μH[n] (Ω ∩ Metric.ball y₀ (2 * R) ∩ K') := measure_mono hUnion_sub_K'
  have hgain_le : ENNReal.ofReal (stepGain n C_Ω θ_Ω) * μH[n] U ≤
      ∑ w ∈ S, ENNReal.ofReal (θ_Ω / 2 * r w ^ n) := by
    have hU_eq : μH[n] U = ENNReal.ofReal (μH[n] U).toReal :=
      (ENNReal.ofReal_toReal hU_lt_top.ne).symm
    have hF_sum_eq : ∑ z ∈ F, ENNReal.ofReal (C_Ω * (5 * r z) ^ n) =
        ENNReal.ofReal (C_Ω * (5 : ℝ) ^ n * ∑ z ∈ F, r z ^ n) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [mul_pow]; congr 1; ring
      · intro z hz
        have := hr_pos z (hF_sub_U z hz); positivity
    have hS_sum_eq : ∑ w ∈ S, ENNReal.ofReal (θ_Ω / 2 * r w ^ n) =
        ENNReal.ofReal (θ_Ω / 2 * ∑ w ∈ S, r w ^ n) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      intro w hw
      have := hr_pos w (hF_sub_U w (hS_sub hw)); positivity
    have hhalf_real : (μH[n] U).toReal / 2 ≤ C_Ω * (5 : ℝ) ^ n * ∑ z ∈ F, r z ^ n := by
      have h1 : ENNReal.ofReal ((μH[n] U).toReal / 2) ≤
          ENNReal.ofReal (C_Ω * (5 : ℝ) ^ n * ∑ z ∈ F, r z ^ n) := by
        rw [← hF_sum_eq, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ← hU_eq]
        exact hF_sum_ge
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun z hz ↦ pow_nonneg (hr_pos z (hF_sub_U z hz)).le n))).mp h1
    rw [hU_eq, hS_sum_eq, ← ENNReal.ofReal_mul (stepGain_pos hC_pos hθ_pos).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h325 : (325 : ℝ) ^ n = (5 : ℝ) ^ n * (65 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    have hchain : (μH[n] U).toReal / 2 ≤
        C_Ω ^ 3 * (325 : ℝ) ^ n * ∑ w ∈ S, r w ^ n := by
      calc (μH[n] U).toReal / 2
          ≤ C_Ω * (5 : ℝ) ^ n * ∑ z ∈ F, r z ^ n := hhalf_real
        _ ≤ C_Ω * (5 : ℝ) ^ n * (C_Ω ^ 2 * (65 : ℝ) ^ n * ∑ w ∈ S, r w ^ n) := by gcongr
        _ = C_Ω ^ 3 * (325 : ℝ) ^ n * ∑ w ∈ S, r w ^ n := by rw [h325]; ring
    dsimp [stepGain]
    have hden : 0 < 4 * (325 : ℝ) ^ n * C_Ω ^ 3 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  exact ⟨G', hG'_lip_raw, hK_sub, (add_le_add_right hgain_le _).trans hmeas_add⟩

end OneStepUpgrade

/-! ### Section 3: Finite telescoping iteration (VBPLI) and main proof -/

section MainProof

/-- Finite telescoping iteration of `MeasureTheory.ur_one_step_upgrade`: after $k$ steps, the
uncovered measure $b_k := \mathcal{H}^n((\Omega \cap B(y_0, R)) \setminus K_k)$ satisfies
$k \cdot \eta(n, C_\Omega, \theta_\Omega) \cdot b_k \le \mathcal{H}^n(\Omega \cap B(y_0, 2R))$. -/
theorem ur_iterate_upgrade {n : ℕ} (hn : 1 ≤ n) {C_Ω θ_Ω : ℝ} {M_Ω : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsUniformlyRectifiableSetWith n C_Ω θ_Ω M_Ω Ω)
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))} (hy₀ : y₀ ∈ Ω) {R : ℝ} (hR : 0 < R)
    (hR_diam : ENNReal.ofReal (10 * R) ≤ Metric.ediam Ω) :
    ∀ k : ℕ, ∃ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
      LipschitzWith (stepLipFactor M_Ω ^ k * max M_Ω 1) G ∧
      (G '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10)) ∩ Metric.ball y₀ R).Nonempty ∧
      (k : ℝ≥0∞) * ENNReal.ofReal (stepGain n C_Ω θ_Ω) *
          μH[n] ((Ω ∩ Metric.ball y₀ R) \ G '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10))) ≤
        μH[n] (Ω ∩ Metric.ball y₀ (2 * R) ∩ G '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10))) := by
  intro k
  induction k with
  | zero =>
    obtain ⟨s₀, h₀, hs₀_pos, hs₀_lt, hh₀_lip, hh₀_meas⟩ :=
      exists_closedBall_piece_of_ur hΩ hy₀ hR
        ((ENNReal.ofReal_le_ofReal (by linarith)).trans hR_diam)
    let G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun x ↦ h₀ (radialProj s₀ x)
    have hG₀_lip : LipschitzWith (max M_Ω 1) G₀ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have h1 := hh₀_lip.dist_le_mul (radialProj s₀ x) (radialProj_mem_closedBall hs₀_pos.le x)
        (radialProj s₀ y) (radialProj_mem_closedBall hs₀_pos.le y)
      have h2 : dist (radialProj s₀ x) (radialProj s₀ y) ≤ dist x y := by
        simpa using (lipschitzWith_radialProj hs₀_pos.le (n := n)).dist_le_mul x y
      calc dist (G₀ x) (G₀ y) ≤ (M_Ω : ℝ) * dist (radialProj s₀ x) (radialProj s₀ y) := h1
        _ ≤ (M_Ω : ℝ) * dist x y := mul_le_mul_of_nonneg_left h2 M_Ω.coe_nonneg
        _ ≤ ((max M_Ω 1 : ℝ≥0) : ℝ) * dist x y :=
            mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg
    have hG₀_img : G₀ '' Metric.closedBall 0 R = h₀ '' Metric.closedBall 0 s₀ := by
      change (h₀ ∘ radialProj s₀) '' Metric.closedBall 0 R = h₀ '' Metric.closedBall 0 s₀
      rw [Set.image_comp, radialProj_image_closedBall hs₀_pos.le hs₀_lt.le]
    have hhit : (G₀ '' Metric.closedBall 0 (R + ((0 : ℕ) : ℝ) * (R / 10)) ∩
        Metric.ball y₀ R).Nonempty := by
      simp only [Nat.cast_zero, zero_mul, add_zero, hG₀_img]
      have hpos : 0 < μH[n] (Ω ∩ Metric.ball y₀ R ∩ h₀ '' Metric.closedBall 0 s₀) :=
        (ENNReal.ofReal_pos.mpr (mul_pos (half_pos hΩ.theta_pos) (pow_pos hR n))).trans_le hh₀_meas
      obtain ⟨p, ⟨⟨-, hpB⟩, hpH⟩⟩ := nonempty_of_measure_ne_zero hpos.ne'
      exact ⟨p, hpH, hpB⟩
    refine ⟨G₀, by simpa using hG₀_lip, hhit, by simp⟩
  | succ k ih =>
    obtain ⟨G, hG_lip, hG_hit, hG_tele⟩ := ih
    have hMk_ge : (1 : ℝ) ≤ ((stepLipFactor M_Ω ^ k * max M_Ω 1 : ℝ≥0) : ℝ) := by
      have h1 : (1 : ℝ≥0) ≤ stepLipFactor M_Ω ^ k := one_le_pow₀ (one_le_stepLipFactor M_Ω)
      have h2 : (1 : ℝ≥0) ≤ max M_Ω 1 := le_max_right _ _
      have h12 : (1 : ℝ≥0) ≤ stepLipFactor M_Ω ^ k * max M_Ω 1 := by
        simpa using mul_le_mul' h1 h2
      exact_mod_cast h12
    have hRk_pos : 0 < R + (k : ℝ) * (R / 10) := by positivity
    obtain ⟨G', hG'_lip, hK_sub, hgain⟩ :=
      ur_one_step_upgrade hn hΩ hy₀ hR hRk_pos hR_diam hMk_ge hG_lip hG_hit
    have hrad_eq : R + ((k + 1 : ℕ) : ℝ) * (R / 10) = R + (k : ℝ) * (R / 10) + R / 10 := by
      push_cast; ring
    have hlip_eq : stepLipFactor M_Ω * (stepLipFactor M_Ω ^ k * max M_Ω 1) =
        stepLipFactor M_Ω ^ (k + 1) * max M_Ω 1 := by
      rw [pow_succ', mul_assoc]
    rw [hlip_eq] at hG'_lip
    rw [hrad_eq]
    refine ⟨G', hG'_lip, hG_hit.mono (inter_subset_inter_left _ hK_sub), ?_⟩
    have hb_mono :
        μH[n] ((Ω ∩ Metric.ball y₀ R) \
            G' '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10) + R / 10)) ≤
          μH[n] ((Ω ∩ Metric.ball y₀ R) \ G '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10))) :=
      measure_mono (sdiff_subset_sdiff_right hK_sub)
    calc (((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (stepGain n C_Ω θ_Ω)) *
            μH[n] ((Ω ∩ Metric.ball y₀ R) \
              G' '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10) + R / 10))
        = (k : ℝ≥0∞) * ENNReal.ofReal (stepGain n C_Ω θ_Ω) *
            μH[n] ((Ω ∩ Metric.ball y₀ R) \
              G' '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10) + R / 10)) +
          ENNReal.ofReal (stepGain n C_Ω θ_Ω) *
            μH[n] ((Ω ∩ Metric.ball y₀ R) \
              G' '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10) + R / 10)) := by
            push_cast; ring
      _ ≤ (k : ℝ≥0∞) * ENNReal.ofReal (stepGain n C_Ω θ_Ω) *
            μH[n] ((Ω ∩ Metric.ball y₀ R) \ G '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10))) +
          ENNReal.ofReal (stepGain n C_Ω θ_Ω) *
            μH[n] ((Ω ∩ Metric.ball y₀ R) \ G '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10))) := by
            gcongr
      _ ≤ μH[n] (Ω ∩ Metric.ball y₀ (2 * R) ∩ G '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10))) +
          ENNReal.ofReal (stepGain n C_Ω θ_Ω) *
            μH[n] ((Ω ∩ Metric.ball y₀ R) \ G '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10))) :=
            add_le_add_left hG_tele _
      _ ≤ μH[n] (Ω ∩ Metric.ball y₀ (2 * R) ∩
            G' '' Metric.closedBall 0 (R + (k : ℝ) * (R / 10) + R / 10)) := hgain

/-- Explicit iteration count $N(n, C_\Omega, \theta_\Omega, \varepsilon)$ for the VBPLI upgrade. -/
noncomputable def vbSteps (n : ℕ) (C_Ω θ_Ω ε : ℝ) : ℕ :=
  Nat.ceil (C_Ω * (2 : ℝ) ^ n / (stepGain n C_Ω θ_Ω * ε)) + 1

/-- Very Big Pieces of Lipschitz Images (VBPLI) upgrade for uniformly rectifiable sets: for every
$\varepsilon > 0$ and every $y_0 \in \Omega$ with $10 R \le \mathrm{ediam}(\Omega)$, there exists a
globally $M_{\mathrm{VB}}$-Lipschitz map covering $\Omega \cap B(y_0, R)$ up to measure at most
$\varepsilon R^n$, with quantitative constants depending only on
$(n, C_\Omega, \theta_\Omega, M_\Omega, \varepsilon)$. -/
theorem ur_very_big_piece {n : ℕ} (hn : 1 ≤ n) {C_Ω θ_Ω ε : ℝ} {M_Ω : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsUniformlyRectifiableSetWith n C_Ω θ_Ω M_Ω Ω) (hε : 0 < ε)
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))} (hy₀ : y₀ ∈ Ω) {R : ℝ} (hR : 0 < R)
    (hR_diam : ENNReal.ofReal (10 * R) ≤ Metric.ediam Ω) :
    ∃ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
      LipschitzWith (stepLipFactor M_Ω ^ vbSteps n C_Ω θ_Ω ε * max M_Ω 1) G ∧
      μH[n] ((Ω ∩ Metric.ball y₀ R) \
          G '' Metric.closedBall 0 (R + (vbSteps n C_Ω θ_Ω ε : ℝ) * (R / 10))) ≤
        ENNReal.ofReal (ε * R ^ n) := by
  let N : ℕ := vbSteps n C_Ω θ_Ω ε
  have hC_pos : 0 < C_Ω := hΩ.isADRegularSetWith.pos_constant
  have hη_pos : 0 < stepGain n C_Ω θ_Ω := stepGain_pos hC_pos hΩ.theta_pos
  obtain ⟨G, hG_lip, -, htele⟩ := ur_iterate_upgrade hn hΩ hy₀ hR hR_diam N
  refine ⟨G, hG_lip, ?_⟩
  have h2R_diam : ENNReal.ofReal (2 * R) ≤ Metric.ediam Ω :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hR_diam
  have htop_bound : μH[n] (Ω ∩ Metric.ball y₀ (2 * R) ∩
      G '' Metric.closedBall 0 (R + (N : ℝ) * (R / 10))) ≤ ENNReal.ofReal (C_Ω * (2 * R) ^ n) :=
    (measure_mono inter_subset_left).trans
      (hΩ.isADRegularSetWith.upper_bound hy₀ (by positivity) h2R_diam)
  have hprod : ENNReal.ofReal ((N : ℝ) * stepGain n C_Ω θ_Ω) *
      μH[n] ((Ω ∩ Metric.ball y₀ R) \ G '' Metric.closedBall 0 (R + (N : ℝ) * (R / 10))) ≤
      ENNReal.ofReal (C_Ω * (2 * R) ^ n) := by
    have hcast : ENNReal.ofReal ((N : ℝ) * stepGain n C_Ω θ_Ω) =
        (N : ℝ≥0∞) * ENNReal.ofReal (stepGain n C_Ω θ_Ω) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    rw [hcast]
    exact htele.trans htop_bound
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN_ge : C_Ω * (2 : ℝ) ^ n / (stepGain n C_Ω θ_Ω * ε) ≤ (N : ℝ) := by
    have h1 : C_Ω * (2 : ℝ) ^ n / (stepGain n C_Ω θ_Ω * ε) ≤
        (Nat.ceil (C_Ω * (2 : ℝ) ^ n / (stepGain n C_Ω θ_Ω * ε)) : ℝ) := Nat.le_ceil _
    dsimp [N, vbSteps]; push_cast; linarith
  have hfactor_ne_zero : ENNReal.ofReal ((N : ℝ) * stepGain n C_Ω θ_Ω) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hN_pos hη_pos)).ne'
  have hdiv_le : μH[n] ((Ω ∩ Metric.ball y₀ R) \
      G '' Metric.closedBall 0 (R + (N : ℝ) * (R / 10))) ≤
      ENNReal.ofReal (C_Ω * (2 * R) ^ n) / ENNReal.ofReal ((N : ℝ) * stepGain n C_Ω θ_Ω) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hfactor_ne_zero) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by rwa [mul_comm])
  refine hdiv_le.trans ?_
  rw [← ENNReal.ofReal_div_of_pos (mul_pos hN_pos hη_pos)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (mul_pos hN_pos hη_pos), mul_pow]
  have hmul := (div_le_iff₀ (mul_pos hη_pos hε)).mp hN_ge
  have hRn_nn : 0 ≤ R ^ n := pow_nonneg hR.le n
  calc C_Ω * ((2 : ℝ) ^ n * R ^ n) = (C_Ω * (2 : ℝ) ^ n) * R ^ n := by ring
    _ ≤ ((N : ℝ) * (stepGain n C_Ω θ_Ω * ε)) * R ^ n := mul_le_mul_of_nonneg_right hmul hRn_nn
    _ = ε * R ^ n * ((N : ℝ) * stepGain n C_Ω θ_Ω) := by ring

/-- Pure-proof under standard Lean axioms of `MeasureTheory.davidSemmes_bigPieces_ur`. -/
theorem davidSemmes_bigPieces_ur_proof {n : ℕ} (hn : 1 ≤ n) {C δ C_Ω θ_Ω : ℝ} (_hC : 0 < C)
    (hδ : 0 < δ) (hC_Ω : 0 < C_Ω) (_hθ_Ω : 0 < θ_Ω) {M_Ω : ℝ≥0} (_hM_Ω : 0 < (M_Ω : ℝ)) :
    ∃ (θ' : ℝ) (M' : ℝ≥0), 0 < θ' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω E → IsUniformlyRectifiableSetWith n C θ' M' E := by
  let γ : ℝ := min 1 (diamScaleConst n δ C_Ω / 10)
  have hγ_pos : 0 < γ := lt_min zero_lt_one (div_pos (diamScaleConst_pos hδ hC_Ω) (by norm_num))
  have hγ_le_one : γ ≤ 1 := min_le_left _ _
  let δ₁ : ℝ := δ / gridCoverCount n γ
  have hδ₁_pos : 0 < δ₁ := div_pos hδ (gridCoverCount_pos n γ)
  let ε : ℝ := δ₁ / 2
  have hε_pos : 0 < ε := half_pos hδ₁_pos
  let N : ℕ := vbSteps n C_Ω θ_Ω ε
  let c_scale : ℝ≥0 := Real.toNNReal (2 * (1 + (N : ℝ) / 10))
  have hc_pos : 0 < (c_scale : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]; positivity
  let M' : ℝ≥0 := c_scale * (stepLipFactor M_Ω ^ N * max M_Ω 1)
  have hM'_pos : 0 < (M' : ℝ) := by
    have h1 : 0 < ((stepLipFactor M_Ω ^ N * max M_Ω 1 : ℝ≥0) : ℝ) := by
      have hp : (1 : ℝ≥0) ≤ stepLipFactor M_Ω ^ N * max M_Ω 1 := by
        simpa using mul_le_mul' (one_le_pow₀ (one_le_stepLipFactor M_Ω)) (le_max_right M_Ω 1)
      exact zero_lt_one.trans_le (NNReal.coe_le_coe.mpr hp)
    dsimp [M']; push_cast; exact mul_pos hc_pos h1
  refine ⟨ε, M', hε_pos, hM'_pos, fun E hE ↦ ?_⟩
  refine ⟨hE.isADRegularSetWith, hε_pos, hM'_pos, fun x hx r hr hr_diam ↦ ?_⟩
  obtain ⟨Ω, hΩ, hmeas_F⟩ := hE.exists_ur_piece hx hr hr_diam
  let F : Set (EuclideanSpace ℝ (Fin (n + 1))) := E ∩ Metric.ball x r ∩ Ω
  have hdiam_Ω : ENNReal.ofReal (diamScaleConst n δ C_Ω * r) ≤ Metric.ediam Ω :=
    ediam_ge_of_adr_measure_ge hn hΩ.isADRegularSetWith hδ hr inter_subset_right hmeas_F
  let R : ℝ := γ * r
  have hR_pos : 0 < R := mul_pos hγ_pos hr
  have hR_le_r : R ≤ r := by
    dsimp [R]; calc γ * r ≤ 1 * r := mul_le_mul_of_nonneg_right hγ_le_one hr.le
      _ = r := one_mul r
  have h10R_diam : ENNReal.ofReal (10 * R) ≤ Metric.ediam Ω := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hdiam_Ω
    have hγ_le : γ ≤ diamScaleConst n δ C_Ω / 10 := min_le_right _ _
    dsimp [R]
    calc 10 * (γ * r) = (10 * γ) * r := by ring
      _ ≤ diamScaleConst n δ C_Ω * r :=
          mul_le_mul_of_nonneg_right (by linarith) hr.le
  obtain ⟨y₀, hy₀F, hy₀_meas⟩ := exists_ball_measure_ge_of_grid hr hγ_pos hδ
    (inter_subset_left.trans inter_subset_right) hmeas_F
  obtain ⟨G, hG_lip, hG_uncov⟩ := ur_very_big_piece hn hΩ hε_pos hy₀F.2 hR_pos h10R_diam
  let R_N : ℝ := R + (N : ℝ) * (R / 10)
  let g_final : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun v ↦ G ((c_scale : ℝ) • v)
  have hg_lip : LipschitzOnWith M' g_final (Metric.ball 0 r) := by
    have hsmul : LipschitzWith c_scale (fun v : EuclideanSpace ℝ (Fin n) ↦ (c_scale : ℝ) • v) := by
      refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg c_scale.coe_nonneg]
    have hcomp : LipschitzWith ((stepLipFactor M_Ω ^ N * max M_Ω 1) * c_scale) g_final :=
      hG_lip.comp hsmul
    rw [mul_comm] at hcomp
    exact hcomp.lipschitzOnWith
  have hdom_cov : G '' Metric.closedBall 0 R_N ⊆ g_final '' Metric.ball 0 r := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨((c_scale : ℝ)⁻¹) • w, Metric.mem_ball.mpr ?_, ?_⟩
    · rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      have hw_le : ‖w‖ ≤ R_N := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hRN_lt : R_N < (c_scale : ℝ) * r := by
        rw [Real.coe_toNNReal _ (by positivity)]
        have hRN_eq : R_N = (1 + (N : ℝ) / 10) * R := by dsimp [R_N]; ring
        rw [hRN_eq]
        have hpos1 : 0 < 1 + (N : ℝ) / 10 := by positivity
        nlinarith
      rw [inv_mul_lt_iff₀ hc_pos]
      exact hw_le.trans_lt hRN_lt
    · dsimp [g_final]
      rw [smul_inv_smul₀ hc_pos.ne']
  refine ⟨g_final, hg_lip, ?_⟩
  have hF_split : F ∩ Metric.ball y₀ R ⊆
      (F ∩ Metric.ball y₀ R ∩ G '' Metric.closedBall 0 R_N) ∪
        ((Ω ∩ Metric.ball y₀ R) \ G '' Metric.closedBall 0 R_N) := by
    rintro z ⟨hzF, hzB⟩
    by_cases hzG : z ∈ G '' Metric.closedBall 0 R_N
    · exact Or.inl ⟨⟨hzF, hzB⟩, hzG⟩
    · exact Or.inr ⟨⟨hzF.2, hzB⟩, hzG⟩
  have hsubadd : ENNReal.ofReal (δ₁ * r ^ n) ≤
      μH[n] (F ∩ Metric.ball y₀ R ∩ G '' Metric.closedBall 0 R_N) + ENNReal.ofReal (ε * r ^ n) := by
    calc ENNReal.ofReal (δ₁ * r ^ n)
        ≤ μH[n] (F ∩ Metric.ball y₀ R) := hy₀_meas
      _ ≤ μH[n] (F ∩ Metric.ball y₀ R ∩ G '' Metric.closedBall 0 R_N) +
            μH[n] ((Ω ∩ Metric.ball y₀ R) \ G '' Metric.closedBall 0 R_N) :=
          (measure_mono hF_split).trans (measure_union_le _ _)
      _ ≤ μH[n] (F ∩ Metric.ball y₀ R ∩ G '' Metric.closedBall 0 R_N) +
            ENNReal.ofReal (ε * R ^ n) := by
          gcongr
      _ ≤ μH[n] (F ∩ Metric.ball y₀ R ∩ G '' Metric.closedBall 0 R_N) +
            ENNReal.ofReal (ε * r ^ n) := by
          gcongr
  have hε_add : ENNReal.ofReal (ε * r ^ n) + ENNReal.ofReal (ε * r ^ n) =
      ENNReal.ofReal (δ₁ * r ^ n) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp [ε]; ring
  rw [← hε_add] at hsubadd
  have hhit_KN : ENNReal.ofReal (ε * r ^ n) ≤
      μH[n] (F ∩ Metric.ball y₀ R ∩ G '' Metric.closedBall 0 R_N) :=
    (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsubadd
  exact hhit_KN.trans (measure_mono fun z ⟨⟨hzF, _⟩, hzG⟩ ↦ ⟨hzF.1, hdom_cov hzG⟩)

end MainProof

end MeasureTheory
